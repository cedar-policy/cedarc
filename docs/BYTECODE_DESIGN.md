# cedarx: the bytecode and its virtual machines — design

cedarx runs the programs of [`COMPILER_DESIGN.md`](COMPILER_DESIGN.md). It has
two implementations of one bytecode:

- **cedarx-spec**, the *Lean VM*: the library `CedarxSpec` of the Lake package
  `spec/` and the `cedarx-spec` executable. Its semantics are the
  specification the compiler is proved against, and its executable VM is
  proved to implement them.
- **cedarx**, the *Rust VM*: the crates `cedarx` and `cedarx-kernel` in
  `cedarx/`. The kernel is verified with Verus, translated to Lean with
  Aeneas, and proved against the same semantics (`cedarx/verif`).

Both read the same *compiled policy set* ([Definition 7](#def-cepa)), the bytes `cedarc` writes. The symbolic VM,
cedarz, runs the same programs on partial inputs and is described in
[`symbolic-vm-design.md`](symbolic-vm-design.md).

This document describes the bytecode (§2), its semantics (§3), the packed
form and the compiled policy set (§4), the Lean VM (§5) and the Rust VM (§6), what is
proved about them (§7), their modules (§8) and the alternatives not taken (§9). The
shared parts (the top-level theorems, the tests, the performance numbers) are in
[`DESIGN.md`](DESIGN.md), whose §1.5 defines the terms *kernel*, *main crate*, *checked path*, *store* and
*failure* used here. Lean paths are relative to `spec/`, Rust paths to the repository root. Definitions are
numbered through the document.

## Contents

1. [Overview](#1-overview)
2. [The bytecode](#2-the-bytecode)
3. [Semantics](#3-semantics)
4. [Packed programs and the compiled policy set](#4-packed-programs-and-the-compiled-policy-set)
5. [The Lean VM](#5-the-lean-vm)
6. [The Rust VM](#6-the-rust-vm)
7. [Correctness](#7-correctness)
8. [Modules](#8-modules)
9. [Alternatives not taken](#9-alternatives-not-taken)

## 1. Overview

The interface between the compiler and the VMs is a *program* ([Definition 1](#def-program)): a flat list of
instructions with a literal table and a number of result slots (§2). The
compiler emits it as `Instr`, the instruction set with descriptive names whose
meaning is the semantics of §3. Each VM runs a lower form of it: the Lean VM
the packed instructions `PInstr` with a seeded literal arena (§4.1), the Rust
VM the `Op`s its decoder reads from the compiled policy set (§4.2). Neither VM receives
policies, types or the schema.

| layer | definition | its language | proved against |
|---|---|---|---|
| instruction semantics | `CedarxSpec/Semantics/InstrSem.lean` | `Instr`, Cedar values | (the specification) |
| program machine | `CedarxSpec/Semantics/ProgSem.lean` | `Instr`, slots, one handler | (the specification) |
| Lean VM | `CedarxSpec/Exec/VM.lean` (`go`, `runProgFull`) | `PInstr`, packed cells | `ProgSem` (`CedarxSpec/Thm/VM/`) |
| Rust VM | `cedarx/kernel` (`exec_prog`) | `Op`, segmented memory | `ProgSem` (`cedarx/verif/CedarxProofs/ProgRun.lean`) |
| response | `CedarxSpec/Exec/Authorizer.lean`, `cedarx/kernel/src/authz.rs` | result slots | `isAuthorized` (`CedarcSpec/Thm/Authorization/ResponseP.lean`, `CedarxProofs/Authz.lean`) |

A change to a VM loop (a cache, instruction fusion) changes that VM's
simulation proof only. A change of the compiler that keeps to the semantics of
§3 changes no VM proof.

## 2. The bytecode

`Instr` (`CedarxSpec/Exec/Bytecode.lean`, namespace `Cedarx`) is the
compiler's instruction set:

    pushBool b | pushInt i | pushNum k i | pushStr l | pushUid l | pushIp l   -- literals
    loadVar v                                                                 -- principal, action, resource, context
    jmp t | jmpIfFalse t | jmpIfTrue t | jmpAct v tbl d                       -- forward jumps
    not | neg | isEmpty | isType T | like p                                    -- unary operators
    eq | less | lessEq | add | sub | mul                                       -- binary operators
    mem | contains | containsAll | containsAny | hasTag | getTag
    getAttr a h | hasAttr a | hasAttrs a as | mkSet n | mkRecord ks
    ext op                                                                    -- one per extension function
    raise e | dup k | nip | ret                                               -- expressions
    setRes k | setErr k | tryBeg t | tryEnd | pick d | halt                   -- program structure

<a id="def-program"></a>
**Definition 1 (Program).** A *program* (`CompiledProg`) is a triple of an
array of instructions, a *literal table* `lits` of strings, UIDs and IP
addresses (`Lit`), and a number `nres` of *result slots*. A literal
instruction `pushStr l` (`pushUid l`, `pushIp l`) pushes the literal at index
`l` of the table. The result slots are bytes, all `0` at the start of a run.
An *expression program* (`Compiled`) has no slots and ends with `ret`.

<a id="def-kind"></a>
**Definition 2 (Kind of a program).** A *full program* has one result slot per
policy, and ends with slot `k` holding the status of policy `k`: `0` (false),
`1` (true) or `errStatus e` for the Cedar error `e` (2 to 7). A *decision
program* has one result slot, which ends with `1` for allow and `0` for deny.
`Kind` is `.full` or `.decision`.

<a id="def-pcps"></a>
**Definition 3 (In-memory compiled policy set).** An *in-memory compiled policy set*
(`PCompiledPolicySet`, `CedarxSpec/Exec/Authorizer.lean`) is a kind, one
packed program (§4.1) of that kind, and the *header*, the list of the
policies' ids and effects in slot order. The program refers to a policy by
its position only.

The extension functions that are not constructors have one opcode each
(`ExtOp`): decimal comparisons, datetime and duration arithmetic and
conversions, and the IP predicates. Decimal, datetime and duration values are
`Int64`s with tags of their own, so each of these opcodes is integer work on
the payload (§5.4). `getAttr a h` carries an attribute hint `h`
(`AttrHint`): a guess of the position of `a` in the record, which no semantics
reads. `dup k` pushes a copy of the cell `k` below the top, and `nip` drops the
cell under the top; the compiler uses them for shared subexpressions.
`raise e` halts with the error `e`.

## 3. Semantics

| semantics | file | entry points |
|---|---|---|
| Cedar (ground truth) | `Cedar/Spec/Evaluator.lean`, `Authorizer.lean` | `evaluate`, `isAuthorized` |
| one instruction | `CedarxSpec/Semantics/InstrSem.lean` | `exec1`, `run`, `Evaluates`, `erase` |
| program machine | `CedarxSpec/Semantics/ProgSem.lean` | `pstep`, `pexec`, `prun` |
| packed VM in single steps (a proof device) | `CedarxSpec/Semantics/PackedSem.lean` | `stepInstr`, `pstep`, `pexec`, `semRunProg` |
| executable Lean VM | `CedarxSpec/Exec/VM.lean` | `go`, `runProgFull` |

Nothing under `Semantics/` runs. The semantics of the compiler's structured
code (`IRSem`) is in [`COMPILER_DESIGN.md`](COMPILER_DESIGN.md) §5.

### 3.1 One instruction

`InstrSem` is the file to read to know what a compiled expression does. Its
values are Cedar's `Value`s, and its operators are Cedar's own functions.

<a id="def-erase"></a>
**Definition 4 (Erasure).** The *erasure* of a Cedar value (`erase`) is the
value with every set rebuilt by `Set.make`, so that a set is sorted and has no
duplicate, as the VMs' sets are. Every other value is its own erasure.

<a id="def-instrsem"></a>
**Definition 5 (Instruction semantics).** A *state* of `InstrSem` is a program
counter and a stack of Cedar values, top first; the *environment* holds the
program, the literal table, the request and Cedar's `Entities`. `exec1` runs
one instruction: `not`, `neg`, `isEmpty`, `isType` and `like` are Cedar's
`apply₁`; the binary operators are `apply₂`, with the deeper stack value as
the left operand; `getAttr`, `hasAttr` and `hasAttrs` are Cedar's; `mkSet n`
and `mkRecord ks` pop `n` values and build `Set.make` and `Map.make`; an
extension opcode is Cedar's `call` of its function (`extCall`); `loadVar v`
pushes the erasure of the request variable. A *run* (`run fuel`) ends with an
*outcome*: `ok v` at `ret`, `err e` for a Cedar error, `fault` (a wrong
operand shape, a stack underflow, an index out of range, Cedar's
`typeError`, or a program-structure instruction), or `outOfFuel`.

`Equiv` and `Refines` (two runs agree on every outcome other than `fault`;
both preorders) are not used by any top-level theorem.

### 3.2 Programs

<a id="def-progsem"></a>
**Definition 6 (Program machine).** A *state* of `ProgSem` (`PState`) is an
`InstrSem` state with four more parts: the result slots `res`, an optional
*handler* `hnd` (a target and the stack height at which it was installed), and
the status `err` of the last caught error. `pstep` runs the expression
instructions as `exec1`, and:

- `setRes k` pops a boolean into slot `k` (`1` or `0`); `setErr k` writes `err`
  into slot `k`;
- `tryBeg t` installs a handler at `t` at the current height, and `tryEnd`
  removes it; a second `tryBeg` with a handler installed is a fault;
- a Cedar error with a handler installed drops the stack to the handler's
  height, removes the handler, sets `err` to the error's status and resumes
  at `t`; without a handler it ends the run with `err e`;
- `pick d` pushes a copy of the cell at depth `d` from the bottom;
- `halt` ends the run with the slots.

An outcome (`POut`) is `ok`, `done res`, `err`, `fault` or `outOfFuel`. `prun`
runs a program from `pc = 0` with all slots `0`.

The compiled programs never nest handlers, and install every handler at
height 0. A block that tests its leading conjuncts before its handler
(`COMPILER_DESIGN.md` §7, Definition 19a) pops each test with a `jmpfal` before the
`tryBeg`, so the handler is at height 0 there too; the instructions are the same
as those of `Code.guard`, which assembles to `m; jmpfal End; t`.

### 3.3 The packed VM in single steps

`PackedSem` is the executable loop `go` of §5.5 cut into single steps over a
record `PConfig {core, seed, res, hnd, hsp, err}`, calling the same arena and
store functions as `go`. It exists so that the VM can be proved one
instruction at a time; `go_eq_pexec` states that it computes `go`.

## 4. Packed programs and the compiled policy set

### 4.1 Packing for the Lean VM

`toPackedProg` (`CedarxSpec/Exec/Load.lean`) maps each `Instr` to a `PInstr`
(`toPInstr`) and seeds the literal arena (`seedLits`), so that a literal index
becomes a reference into the arena (§5.2). Every packed opcode is a
six-character mnemonic, so an opcode is never confused with an `Instr`, a
Cedar operator or a VM function:

    pshbol b | pshint i | pshnum tag i | pshref tag r   -- literals
    ldvar_ v                                           -- principal, action, resource, context
    jmpalw t | jmpfal t | jmptru t | retval            -- control; retval ends an expression run
    jmpact v tbl d                                     -- jump on the UID of the request's action, principal or resource
    notbol | negint | isempt | istype ety | strlik p
    eqcell | lssint | leqint | addint | subint | mulint
    inuids | setcon | setall | setany                  -- in, contains, containsAll, containsAny
    hastag | gettag | getatr a | hasatr a | hasatc a as
    mkset_ n | mkrec_ keys
    dtoffs | dtsinc | declss | decleq | decgtr | decgeq
    dumsec | dusecs | dumins | duhour | dudays | dttime | dtdate
    ipisv4 | ipisv6 | iploop | ipmcst | iprnge n
    errhlt e                                           -- raise
    dupcel k | nipcel                                  -- dup, nip
    setres k | seterr k | trybeg t | tryend | pickst d | haltpg   -- program structure

Two encodings matter for correctness:

- An entity type is held as one string, `encName` (`CedarxSpec/Exec/Arena.lean`):
  every `:` inside a component is doubled and components are joined with `:/`.
  Cedar's `toString` is not injective on `Name` (`{path := ["A"], id := "B"}`
  and `{path := [], id := "A::B"}` both print `A::B`); `encName` is
  (`encName_inj`). A component without `:` (every Cedar identifier) is kept as
  it is.
- A record literal with a repeated key keeps the first binding, as `Map.make`
  does: `toPInstr` emits `mkrec_ (keepFirst [] keys)`, where a repeated key
  becomes `none` and its cell is dropped after evaluation.

### 4.2 The compiled policy set

<a id="def-cepa"></a>
**Definition 7 (Compiled policy set).** The *compiled policy set* (`.cepa`) of an in-memory
compiled policy set is its byte encoding with metadata, `Wire.encodePolicySet`
(`CedarxSpec/Exec/Wire.lean`), format version 1, all integers little-endian:

    cepa     := "CEPA" metadata  u32 n  n × (str id, u8 effect)  u8 kind  program
    metadata := u32 version  32 × byte  32 × byte  str payload -- version 1; the hash, the schema id
                u32 m  m × section
    section  := u32 id  u32 len  len × byte                    -- ids from 1, increasing
    program  := u32 nres  u32 len  len × byte                  -- the seeded literal arena
                u32 count  count × instr
    kind     := 0 full | 1 decision        effect := 0 permit | 1 forbid
    str      := u32 len, len UTF-8 bytes

An instruction is an opcode byte followed by its operands (`encodeInstr`); §4.4
lists them. Jump targets, counts, slot indices, stack depths and character
codes are `u32`. The literal arena uses the value layout of §5.2. A decoder
rejects an opcode it does not know.

The *metadata* (`Wire.Metadata`) is the format version, the *input hash*, the
*schema id*, a payload string, the argument of `cedarc --payload` (empty
without it), and the *sections*. The input hash is a SHA-256 hash of the input
`cedarc` compiled, as given: of the file of `cedarc --policies <file>` (`.cedar`, `.json` or
`.pb`, so that `sha256sum` of the file gives it); with `--links <links.json>`, of
`u64 len(policies) ‖ policies ‖ u64 len(links) ‖ links`, the lengths
little-endian (`cedarc::input_hash`). The schema file
is not hashed: the schema id ties the compiled policy set to its schema. The hash records
which input the compiled policy set came from; it is not a check of the content of the compiled policy set. The version comes
first, so that a decoder rejects a compiled policy set of a version it does not read
before it reads the rest. No VM reads the metadata: `decode_policy_set`
checks it and returns the version, the payload and the position of each
section in the compiled policy set (the hash is at byte 8, `HASH_AT`, and the schema id
at byte 40, `SCHEMA_ID_AT`); the kernel copies none of them. `PolicySet::metadata` gives them to
the caller (§6.3), for example to tell
which input a compiled policy set was compiled from, or to carry data of the caller's
from compile time to run time. Nothing checks the hash against the policies,
since the runtime does not have the input.

A section is an id and bytes. It is the place for data that a later version
of `cedarc` adds without a new format version (§4.3): a decoder returns the
sections it does not know, and the caller ignores them. An id with the top bit
set (`Wire.sectionCritical`, `0x8000_0000`) marks a section that a decoder must
understand, because ignoring it would change the answers; a decoder rejects an
compiled policy set with a critical section it does not know. Version 1 defines one
critical section, the links section `0x8000_0001` (`Wire.sectionLinks`,
`cepa::SECTION_LINKS`, below), and `decode_policy_set` rejects every other
id with that bit (`CepaError::Critical`). The ids start at 1 and increase
(`CepaError::SectionOrder`), so a section appears at most once.
`Wire.encodePolicySet` fails if a section of the metadata it is given has the
critical bit: it writes the links section itself, from the compiled set.

`cedarc` writes two sections, both only for a set with templates: the link
types section 2 (§4.4) and the links section `0x8000_0001`. The *schema id* is the SHA-256 hash of the tables
of the compiled schema of the schema (`Cedarc.Schema.tablesOf`). The compiled
schema (`.cesc`, version 1, §6.5) holds the same 32 bytes in its header,
after the version. `PolicySet` rejects a policy set and a compiled schema
whose ids differ, or a policy set without one (§6.3), so a pair compiled from
different schemas is detected at load. The Lean `cedarc` computes the ids with
`Cli/Sha256.lean`, which is tested on the FIPS 180-4 vectors and not proved; the
Rust `cedarc`, which the tools run, computes them with the `sha2` crate, which is
trusted, and `cedarx-integration/tests/cli_diff.rs` compares its outputs with the Lean ones
on the 55 benchmark cases. The theorems that use both compiled policy sets take
the same schema as a hypothesis (`end_to_end_checked`, assumption A6 of
[`GUARANTEES.md`](../GUARANTEES.md)); the comparison of the ids is not a proof of it. `cedarc` writes zeros, for no id, only when `tablesOf`
fails on the schema, in which case there is no `.cesc` to pair
with. `cedarc --full` computes the id with `tablesOf`, which builds the tables
without `compileSchema`'s check that the schema is well formed. The tables are
the same when the check passes. The schema id is a field and not a section because every compiled policy set has
one, and because a section costs the load an allocation (the kernel's vector
of sections).

**The links section.** A set with templates (`DESIGN.md` §9) has the section
`0x8000_0001`, and a set without templates does not, so its bytes are those of
a `cedarc` without template support (`compilePolicySetEncodedT_static`, and
`static_bytes_unchanged` in `cedarx-integration/tests/templates.rs`, which compares the bytes with
those of the `cedarc` binary named by `CEDARC_BASELINE`). Its bytes (`Wire.encodeLinks`):

    links    := 32 × byte                                  -- the links digest
                u32 nt  nt × template
                u32 nl  nl × row
                [decision kind only] program               -- the forbids program
    template := str id  u8 effect  u8 ptest  u8 rtest          -- test: 0 none, 1 ==, 2 in
                u32 blen  blen × byte                      -- the block: a program
    row      := str id  u32 template  k × (str type, str eid)
                -- k: the tests of the template that are not 0, principal first;
                -- type in encName

Every `program` of the section has `nres = 1`. A template's program, its
*block*, is the program of the template with its slot tests replaced by
`true` (`trueified`), compiled over the environments in which that form
typechecks; on the full kind it leaves the status of the template in slot 0, on
the decision kind `1` iff it is satisfied. `ptest` and `rtest` are the slot
tests of the principal and resource scopes: `== ?s` is 1, `in ?s` and
`is E in ?s` are 2 (the `is E` is in the block). The forbids program, on the
decision kind only, is the decision program of the static forbids with their
effect set to `permit`: `1` iff a static forbid is satisfied. `blen` is the
length in bytes of the block's program, so that a reader can skip a block
without decoding it; both decoders reject a block whose program does not end at
`blen`.

With the section, the header lists the static policies, then the links in row
order, each with the effect of its template, and the main program is that of
the static policies alone: on the full kind its `nres` is the number of static
policies, `n - nl`. A link's status is its template's block status if its slot
tests hold on the request (`==` is the equality of the request's principal or
resource with the row's uid, `in` is that or the uid among its ancestors), and
`0` otherwise. The block runs at most once per request per template, and only
if some link of the template holds (`Cedarx.Packed.linkStatuses`,
`links::link_statuses`). On the decision kind: if the main program allows,
allow iff no forbid link holds and is satisfied; if it denies, allow iff some
permit link is satisfied, no forbid link is, and the forbids program denies
(`combineDecision`, `authz::decide`). The decision kind computes each of the
three only if the decision still depends on it, and a search of the links of
one effect stops at the first satisfied link (`anyLinkSat`,
`authz::any_link_sat`). In cedarx the search reads only the links of the
request's buckets in an index built at load time (`links::link_index`,
`DESIGN.md` §9.5); the section is read as it is. The full kind loaded with
`from_bytes_with` builds the same index, and `link_statuses` then tests
only those links (§6.8).

Both decoders reject (`CepaError::Links` with the position, `Cli/Decode.lean`
with a message): a section with no template, a test byte above 2, a template
with both tests 0, a template index out of range, a type string that is not an
`encName` image, more rows than header entries, header entries after the static
policies that are not the rows' ids and their templates' effects, a block whose
program does not end at its length, a row whose
uids are beyond the limit of §4.5, and bytes after the section's content. A
template or forbids program whose `nres` is not 1 is `CepaError::Slots`,
and a template effect byte above 1 `CepaError::Effect`. The links section
is not listed in `Metadata::sections` or in Lean's `Metadata.sections`.

**The links digest** is the SHA-256 of `Wire.linksDigestInput` of the rows of
the links section: for each row in row order, `str` id, `str` id of its
template, `u32 k` the number of its uids, then each uid as `str` type
(`encName`) and `str` eid, principal first. Slot ids are not hashed, since a
row's uids are in the order of its template's slots. The digest is computed
from the compiled set (`compilePolicySetEncodedH`), so it is the same function of the
rows whatever produced them. It is input data: no byte of the compiled policy set is
hashed. The input hash of the metadata stays the SHA-256 of the file `cedarc`
read, so the pair (input hash, links digest) identifies the policy set; a
relink (below) recomputes the digest from the new rows and leaves the
input hash. Integrity of the bytes stays with the storage and the transport
(§4.3). The Lean `cedarc` computes the digest with `Cli/Sha256.lean`, tested and
not proved; the Rust `cedarc` computes it with the `sha2` crate, trusted and
compared with the Lean bytes by `cedarx-integration/tests/cli_diff.rs`. No decoder checks it.

**Relinking.** `cedarc relink [--remove <id>]... <input.cepa> <schema.cesc>
<links.pb> <output.cepa>` (`compileRelink`, `CedarcSpec/Exec/Relink.lean`;
`DESIGN.md` §9.2) changes the links of a compiled policy set `cedarc` wrote for a set
with templates. It removes the rows of the ids to remove and appends one row
per added link, after checking it with section 2 and the uid check of the
compiled schema (§6.5). It writes the header, the links section and the links
digest again, and copies the input hash, the schema id, the payload, the other
sections, the policy table of the static policies and every program byte (the
main program, the template blocks, skipped by `blen`, and the forbids
program). Under the conditions of `compileRelink_eq` (`DESIGN.md` §3.1: an input with
templates, metadata with no section, removed ids that are links, added ids
distinct from every id that stays), the result is the compiled policy set a compile of the
relinked set writes, input hash aside: a compile hashes its own input file. A `PolicySet` loads the result with `reload`,
keeping its compiled schema.

### 4.3 Rules of the format

The compiled policy set is the interface between `cedarc` and the runtimes, built and
released apart, so the format must change rarely, and a compiled policy set must keep
loading after the runtime is updated. These rules are for every version from
1 on; they hold for the `.cesc` of the compiled schema (§6.5) too.

- **Versions only add.** A version may add opcodes, operands of new opcodes,
  arena tags (§5.2), schema node codes and sections. It does not change the
  bytes or the meaning of what an older version defines. So a decoder of
  version `N` reads every version from its minimum (`Wire.minVersion`,
  `CEPA_MIN_VERSION`, 1) to `N` (`CepaError::Version` otherwise), and
  a runtime that is updated keeps loading the compiled policy sets it loaded before. A
  change that cannot be made by adding (a new layout of the header, a new
  meaning of an opcode) raises the minimum, and is a new format. The links
  section `0x8000_0001` (§4.2) is defined in version 1 and is its only
  critical section; a decoder of version 1 rejects any other critical id. A later critical section comes with a new version. The length
  prefix of its template blocks and the layout of section 2 (§4.4) are in
  version 1 too.
- **The lowest version that fits.** `cedarc` writes the lowest version whose
  additions the compiled policy set uses, so that the runtimes of the older versions load
  it. Version 1 is the only version.
- **Additions without a version.** A section that a decoder may ignore
  (non-critical) needs no new version. A field whose value no semantics reads,
  as the attribute hint of `getatr`, can take new values without one.
- **One encoding per field.** Every field has one encoding and the decoders
  reject the others: booleans, effects, the kind, the record-key flags and
  the pattern flags are 0 or 1 (a `pshbol` operand above 1 is
  `DecodeError::Bool`), codes are
  in range, strings are UTF-8, a `jmpact` table is sorted (`jmpuid`'s too), the section ids
  increase, and no byte follows the program. A field with two encodings would
  give two compiled policy sets of the same program different hashes, and its second
  encoding could not later be given a meaning of its own. The encoding of a
  program is not unique: unused literals, unreachable code and repeated
  `mkrec_` keys (dropped as `Map.make` drops them) are accepted.
  `cedarx-integration/tests/format.rs` tests the rule and the agreement of the two decoders: on
  the compiled policy sets of the fixtures and mutants of them (one byte replaced, a bit
  flipped, a byte incremented or decremented, a byte inserted, a truncation;
  `FORMAT_MUTANTS` per compiled policy set), the Lean decoder (`Cli/Decode.lean`)
  decodes every mutant the Rust decoder accepts and re-encodes it to the
  same bytes. It also decodes mutants the Rust decoder rejects, since it
  does not verify the program.
- **Unknown means rejected.** A decoder rejects an opcode, a tag, a code or a
  critical section it does not know, at load, with the position. It never
  skips an instruction, since it cannot know its length.

The sizes every runtime must accept are fixed too (§4.5). Two properties of version 1 are choices
that a caller should know:

- *Faults.* On a value of the wrong tag every opcode faults (`VmFailure::Fault`), which the theorems
  exclude by the typing. This is the meaning of the opcode on inputs outside the schema, and it is what a
  caller sees on such an input. Raising `typeError` in the policy instead, as Cedar does, would change the
  meaning of the opcodes of version 1, so it would need new opcodes (the rules above).
- *The integrity of the file.* The hash in the metadata is that of the input, not of the compiled policy set. A bit
  flipped in a `pshint` operand or in a jump target to another instruction of the same height decodes and
  verifies, and changes the answers. Integrity is left to the storage and the transport
  ([`GUARANTEES.md`](../GUARANTEES.md) G13); a checksum can be carried in a section.

### 4.4 Opcodes, tags and sections

The opcodes of version 1 (`Wire.encodeInstr`, `decode::decode_lo` and
`decode_hi`), with their operands:

| opcode | instruction | operands |
|---|---|---|
| 0, 1, 2 | `pshbol`, `pshint`, `pshref` | `u8` 0 or 1; `i64`; `u8` tag, `u32` literal offset |
| 3 | `ldvar_` | `u8` 0 principal, 1 action, 2 resource, 3 context |
| 4, 5, 6 | `jmpalw`, `jmpfal`, `jmptru` | `u32` target |
| 7 to 10 | `retval`, `notbol`, `negint`, `isempt` | |
| 11 | `istype` | `str` entity type (`encName`) |
| 12 | `strlik` | `u32` count, each `u8` 0 (star) or `u8` 1 and a `u32` character |
| 13 to 24 | `eqcell`, `lssint`, `leqint`, `addint`, `subint`, `mulint`, `inuids`, `setcon`, `setall`, `setany`, `hastag`, `gettag` | |
| 25 | `getatr` | `str` attribute, `u32` hint (`2^32 - 1` for none) |
| 26 | `hasatr` | `str` attribute |
| 27 | `hasatc` | `u32` count (at least 1), that many `str` |
| 28 | `mkset_` | `u32` count |
| 29 | `mkrec_` | `u32` count, each `u8` 0 (dropped) or `u8` 1 and a `str` key |
| 30 to 45 | `dtoffs`, `dtsinc`, `declss`, `decleq`, `decgtr`, `decgeq`, `dusecs`, `dumins`, `duhour`, `dudays`, `dttime`, `dtdate`, `ipisv4`, `ipisv6`, `iploop`, `ipmcst` | |
| 46 | `iprnge` | `u32` operand count |
| 47 | `errhlt` | `u8` error code 0 to 5 |
| 48, 49, 50 | `setres`, `seterr`, `trybeg` | `u32` slot, slot, target |
| 51 | `tryend` | |
| 52 | `pickst` | `u32` depth from the bottom |
| 53 | `haltpg` | |
| 54, 55 | `dupcel`, `nipcel` | `u32` depth from the top; none |
| 56 | `jmpact` | `u32` count, that many (`u32` UID literal offset, `u32` target), `u32` default |
| 57 | `pshnum` | `u8` tag 7, 8 or 9, `i64` |
| 58 | `dumsec` | |
| 61 | `jmpuid` | `u8` variable (0 principal or 2 resource), then the operands of `jmpact` |

`jmpact tbl d` jumps on the UID of the request's action, and `jmpuid v tbl d` on
that of the principal or the resource. The instruction of `Instr` and of `PInstr`
is the same, `jmpAct v tbl d`, with `v` any variable; it is encoded as `jmpact`
(56) if `v` is the action and as `jmpuid` (61) if it is the principal or the
resource, and `jmpact` on the context has no encoding (`Wire.encodeInstr`
fails). The decoders reject `jmpuid` of the action or the context, so that a
program has one encoding (§4.3). Number 61 is `jmpuid`, part of
version 1.

The `errhlt` code (0 `entityDoesNotExist` to 5 `extensionError`) is not the
status byte of the same error in a slot (2 to 7, `errStatus`); both are fixed.

The sections of version 1:

| id | name | |
|---|---|---|
| 2 | link types (`Wire.sectionLinkTypes`, `cepa::SECTION_LINK_TYPES`) | not critical; written by `cedarc` iff the set has a template; layout below |
| `0x8000_0001` | links (`Wire.sectionLinks`, `cepa::SECTION_LINKS`) | critical; present iff the set has a template; layout in §4.2 |

The link types section (`Wire.encodeLinkTypes`, `linkTypesSection`) holds, for
each template, its slot ids and the entity types of the slot uids of its valid
links:

    linkTypes := u32 nt  nt × entry          -- nt: the templates, in links-section order
    entry     := k × str slot id             -- k: the tests of the template that are
                 u32 m  m × sig              --    not 0, principal first
    sig       := k × str type                -- encName

The signatures of an entry are in strictly increasing order of their bytes
(`k × str`, compared lexicographically, `Wire.bytesLe`), so each table has one
encoding. A signature is in the table iff a link whose slot uids have those
types passes items 2 and 3 of the link check (`DESIGN.md` §9.3). With item 1,
the validity of each slot uid in the schema, the table decides the link check:
a link's uids are valid and their types are in `linkTypes t schema` iff
`linkValid` holds (`linkTypes_iff`), iff the linked policy passes
`validatePolicy` (`linkTypes_iff_validate`). The VMs do not read the section; a
decoder keeps it in `sections` like any non-critical section. It is there so
that links can be added to a compiled policy set without compiling its templates again.

### 4.5 Limits

A *limit* is a size beyond which a runtime rejects a compiled policy set. The limits
below are part of the format: every runtime must load a compiled policy set within
them, so that a compiled policy set one runtime loads is not rejected by another.
cedarx rejects a compiled policy set beyond them at load, the Lean VM returns
`outOfMemory` on a program beyond them, and the `cedarc` executables do not
write one (see the end of the table below). They are defined in `CedarxSpec/Exec/Limits.lean`. Each program limit applies to
each program of the compiled policy set: the main program, the block of each template
and the forbids program.

The *literal bytes* of a program are the length of its literal arena plus,
for each `mkrec_`, `5 + n` for each of its distinct keys, `n` the length of
the key in UTF-8 (`litBytes`). The Rust decoder appends these keys to the
literal arena as `str` values (`decode::push_keys`), so the literal bytes are
the length of `Program::lits`.

The *uid bytes* of a link are the sum, over its slot uids, of `9` plus the
lengths of the type (`encName`) and of the eid in UTF-8: the size of the uids
in the arena layout (§5.2, `uidsBytes`).

| limit | value | Rust (`cedarx/kernel`) | Lean |
|---|---|---|---|
| literal bytes of a program | at most `2^30` (`SEG_MAX`) | `decode_program`: `DecodeError::LitsTooLarge` | `litMax`: `runProgFull` returns `outOfMemory` (`withinLimits`), `Cli/Decode.lean` rejects |
| instructions of a program | 1 to `2^32 - 2` | `verify`: `VerifyError::Size` | `instrMax`: `runProgFull` returns `outOfMemory` above it, `Cli/Decode.lean` rejects 0 and above it |
| uid bytes of a link | at most `2^30 - 1` | `rd_rows`: `CepaError::Links` | `linkUidsMax`: `Cli/Decode.lean` rejects |
| stack height | below `2^32 - 1` | `heights`: `VerifyError::TooHigh` | follows from the instruction limit: an instruction pushes at most one cell |
| counts and lengths (policies, sections, templates, links, instructions, operands, strings) | `u32`, at most the bytes left | `rd_count`, `rd_word` | `Cli/Decode.lean` fails at the end of the input |

`compilePolicySetEncoded` does not check these limits. `Wire.encodePolicySet` fails only
on what the encoding cannot express: a count or length beyond `u32`, a metadata
section with the critical bit, a hash or schema id that is not 32 bytes, a
`jmpact` on the context, an `errhlt` of a CST error, a link whose template index
is out of range, and a decision set with templates and no forbids program. So
`compilePolicySetEncoded` can return bytes that a runtime rejects, and it can fail on
its own limits; `validated_compiles` (`DESIGN.md` §3.1) is about
`compilePolicySet` and does not say that `compilePolicySetEncoded` returns bytes. The
`cedarc` executables apply the limits after it. The Lean `cedarc` decodes each
compiled policy set it compiles with `Cli/Decode.lean`, and the Rust `cedarc` runs
`check_limits`, which calls the kernel's `decode_policy_set`; neither writes an
compiled policy set that fails.

`cedarx-integration/tests/format.rs` checks that the two decoders give
every program of the compiled policy sets of the bench cases the same instructions and
literal bytes (`decoders_measure_the_same`), and that both accept a program of `2^30` literal bytes, its `mkrec_` keys
included, and reject one of `2^30 + 1` and one with no instruction
(`limits_at_the_boundary`). The limits on instructions and uid bytes are not
tested at the boundary.

The other limits of cedarx are not part of the format. They bound the
inputs of a run and the memory it uses, and another runtime may set them
differently:

| limit | cedarx | Lean VM |
|---|---|---|
| the working arena of a run | `2^30` bytes (`SEG_MAX`, `exec.rs`), else `VmFailure::OutOfMemory` | one arena for the literals, the copies of request and store values and the values built, up to `2^32 - 1` bytes (`Arena.fits`, §5.6), else `outOfMemory` |
| the request and the store | `2^30` bytes each (`pack.rs`, `LayoutError::TooLarge`) | the store arena up to `2^32 - 1` bytes (`Store.ofEntities`) |
| nesting of sets and records in request and entity values | 256 (`MAX_DEPTH`, `pack.rs`, `LayoutError::TooDeep`) | none |
| nesting in the JSON and protobuf entity loaders | 128 (`MAX_NEST`, `src/load.rs`, `kernel/src/proto.rs`) | none |
| the store index | fewer than `2^32 - 1` entities and `2^32 - 2` keys, at most `2^32 - 1` key bytes and ancestor ids (`build_index`, `IndexError::TooLarge`) | none |

The working arena cannot have the same limit in both VMs, since the Lean VM
has one arena and the Rust VM four segments. Both report running out as
`outOfMemory`, which every theorem allows.

A caller that wants smaller limits of its own measures the compiled policy set and
rejects it: the length of the compiled policy set before loading (the counts are checked
against the bytes left, so the length bounds what a load allocates); and,
after `PolicySet::from_bytes`, `policies().len()`, `templates().len()`,
`links().len()`, and for `program()` and each `template_program(t)`,
`ops.len()` (instructions) and `lits.len()` (literal bytes). The forbids
program of a compiled policy set of kind decision with templates is not reachable from the API;
the length of the compiled policy set bounds it. `from_bytes_with` keeps the
number of instructions and the literal arena (§6.8), so the measures are the
same with either constructor.

## 5. The Lean VM

### 5.1 Values

<a id="def-cell"></a>
**Definition 8 (Cell).** A *cell* of the stack is a pair of a tag (`UInt8`)
and a payload (`UInt64`), held in two parallel arrays (`tags : ByteArray`,
`pays : Array UInt64`). A boolean and the numbers are held in the payload: a
boolean as 0 or 1, and a number as its `Int64` bits, with the tags `int` (1),
`decimal` (7, in units of 1/10000), `datetime` (8, milliseconds since the Unix
epoch) and `duration` (9, milliseconds). A string, a UID, a set, a record and
an IP address are held in the arena, and the payload is a reference to it.

The VM checks no type beyond the cell tag. On a well-typed program the tag is
the expected one; that is what the proof shows, under the typing hypotheses.

### 5.2 The arena

<a id="def-arena"></a>
**Definition 9 (Arena).** The *arena* is an append-only `ByteArray` that
holds strings, UIDs, sets, records and IP addresses; a *reference* is the
`UInt32` byte offset of a value in it. The layout is a tag byte, then the
payload, little-endian:

    0 bool : [u8]
    1 int  : [i64]
    2 str  : [u32 len][len bytes]
    3 uid  : [u32 tlen][tlen bytes][u32 elen][elen bytes]
    4 set  : [u32 count][count × u32 elem_ref]
    5 rec  : [u32 count][count × (u32 key_ref, u32 val_ref)]
    6 ip   : [u8 v6][u8 prefix][u64 hi][u64 lo]
    7 decimal, 8 datetime, 9 duration : [i64]

A set is deduplicated when `mkset_` builds it, so it is Cedar's canonical set;
set and record equality does not depend on the order of the elements. An IP
address is a 128-bit `(hi, lo)` pair (IPv4 in the low 32 bits of `lo`), and a
missing prefix is stored as the address width (32 or 128). Cedar's
`IPNetPrefix` is `some p` only for `p` below the width, so this encoding is
injective (`ipFields_inj`) and equality compares the four fields.

<a id="def-seed"></a>
**Definition 10 (Seed arena).** The *seed arena* of a program is the arena
that holds its literals (`seedLits`). A run starts with the seed as its
working arena.

The working arena goes back to the seed when nothing on the stack can refer to
what was appended since: at a `tryend` on an empty stack, and at a catch to a
handler at height 0. Every compiled block with a handler is at height 0, so
the arena is reset after every policy that has a handler, in both kinds of
program. Lean's core library has no in-place truncation of a `ByteArray`, so a
reset drops the arena, and the next append copies the seed.

### 5.3 The entity store

`Store` (`CedarxSpec/Exec/Store.lean`) is built once per set of entities by
`Store.ofEntities es`. Every attribute and tag value is written into the
store's own arena at build time; each entity keeps its type and eid strings
and its list of ancestors, so a lookup compares strings, with no parsing of
`Name`s. `in`, attribute and tag lookups read these tables, and
`getatr`/`gettag` copy the value into the working arena, so that every stack
reference points into one arena. `ofEntities` returns `none` when the store's
arena does not fit `UInt32` offsets.

### 5.4 Extension opcodes

The datetime and duration opcodes compute on the millisecond payload, not by
calls to the spec; each writes the tag of its result. With `D = 86400000`:

| spec | opcode | VM computation |
|---|---|---|
| `offset`, `durationSince` | `dtoffs`, `dtsinc` | checked add, checked sub |
| decimal `<`, `<=`, `>`, `>=` | `declss`, `decleq`, `decgtr`, `decgeq` | integer comparison |
| `toMilliseconds` | `dumsec` | the payload; the tag becomes `int` |
| `toSeconds`/`toMinutes`/`toHours`/`toDays` | `dusecs`/`dumins`/`duhour`/`dudays` | one truncating division by 1000 / 60000 / 3600000 / 86400000 |
| `toTime` | `dttime` | `r := v % D; if r < 0 then r + D else r` |
| `toDate` | `dtdate` | `r := v % D; t := v - r; if r < 0 then t.sub? D else t`, `none` ⇒ `extensionError` |

`CedarxSpec/Thm/VM/ExtOps.lean` proves each equal to the spec function on
every `Int64`, including the collapse of the spec's nested divisions and its
overflow check in `toDate`. The IP predicates are `UInt64` arithmetic:

| spec | opcode | VM computation |
|---|---|---|
| `isIpv4`/`isIpv6` | `ipisv4`/`ipisv6` | read the version byte |
| `isInRange` | `iprnge n` | the target is cell `sp - n`; true if one of the `n - 1` cells above it has the same version and `[lo₁, hi₁] ⊆ [lo₂, hi₂]` on 128-bit pairs |
| `isLoopback` | `iploop` | in range of `127.0.0.0/8` or `::1` |
| `isMulticast` | `ipmcst` | in range of `224.0.0.0/4` or `ff00::/8` |

`ipRangeOf` computes the range of a CIDR by masking: `lo` clears the low
`n - p` bits of the address and `hi` sets them. `CedarxSpec/Thm/VM/IpOps.lean`
proves the opcodes equal to Cedar's `IPNet` functions (`ipInRange_eq` and the
others).

### 5.5 The loop

    go prog req store seed res hnd hsp err fuel pc sp tags pays arena : POutcome × Arena

`go` is a total tail-recursive function, `termination_by fuel`, with the state
passed as separate arguments. A record threaded through a `step` function, or
a `do` block with several `let mut` and an early `return`, allocates on each
iteration; separate arguments keep the scalars unboxed. Each opcode
tail-calls `go` with the updated parts; `tags` and `pays` are held once and
updated in place by `set!`. The program-structure state is `res` (the slots),
`hnd` (`t + 1`, or `0` for no handler), `hsp` (the handler's height) and `err`
(the last caught status). A catch goes through the local macro `throw%`: it
resumes at `t` with the stack at `hsp` and the arena from before the failing
instruction, or the seed if `hsp = 0`.

A branch that does not use the arena from before an instruction must not
refer to it: Lean then passes the arena to the helper as its only reference,
and the helper appends in place; otherwise every append copies the whole
arena. The unreachable failure branches of `ldvar_` and of the store copy in
`getatr`/`gettag` return a fresh arena for that reason.

`runProgFull prog nres req store seed` runs from `pc = 0` with the fuel
`fuelBound = 4·size + 16` and the stack capacity `stackCap = size + 8`. Its
outcome (`POutcome`) is `ok`, `done res`, `err`, `fault`, `outOfFuel` or
`outOfMemory`. `runFull` is the same for one expression (`nres = 0`).

The helpers that recurse on the structure of values in the arena (`refEq`,
`setSubset`, `setMem`, `recSubset`, `copyValue`, `anyInSet`, and the dedup in
`mkset_`) take their own `fuel : Nat`, set by the caller to `arena.size ·
arena.size + 1`; that this suffices is proved (`refEq_vcorr_vmFuel`,
`copyValue_vcorr_sq`). The boolean helpers return `FBool = no | yes |
outOfFuel`, an enum without fields that is passed unboxed, and the copy
helpers return `Option`, so that running out of fuel is never an answer. No
definition is `partial`.

### 5.6 Out of memory

`runProgFull` halts with `outOfMemory` before the loop on a program beyond
the limits of the format (§4.5, `withinLimits`). Arena references are
`UInt32` offsets, so the VM also halts with `outOfMemory` before an arena
reaches `2^32` bytes:

- `runProgFull` checks the seed arena once before the loop, and
  `Store.ofEntities` the store arena at load time;
- `go` checks `Arena.fits` after each instruction that grows the arena:
  `ldvar_`, `setcon`, the store copy in `getatr`/`gettag`, `mkset_` and
  `mkrec_`. The arena only grows, so the other instructions keep it fitting;
- `Arena.fits a := a.size ≤ 4294967295`, not `a.size < UInt32.size`: Lean
  emits a `Nat` literal of `2^32` or more as a string, parsed on every
  evaluation.

Allocation failure of the Lean runtime itself cannot be caught. Reaching the
limit needs a 4 GiB arena and is not tested.

### 5.7 Authorization

`isAuthorizedP cps req store` (`CedarxSpec/Exec/Authorizer.lean`) runs a full
program and builds Cedar's response from the slots and the header
(`responseOf`): the decision (a satisfied forbid denies, otherwise a satisfied
permit allows, otherwise deny), the determining policies (the satisfied
forbids on deny, the satisfied permits on allow) and the erroring policies.
`decideP cps req store` runs a decision program and reads slot 0;
`decideProg p req store` does the same on a program without a header. On a set
of the other kind, `isAuthorizedP` and `decideP` return `wrongKind`. A
`VmFailure` (`outOfFuel`, `outOfMemory`, `fault`, `wrongKind`) is an error,
never a decision, since a forbid policy that failed could have been satisfied.

## 6. The Rust VM

### 6.1 Two crates

- `cedarx/kernel` (`cedarx-kernel`, `#![no_std]` with `alloc`, no
  dependencies, `#![forbid(unsafe_code)]`) holds everything the proofs are
  about: the memory, the program decoder and checker, the VM, the packers, the
  store index, the compiled policy set and schema decoders, the protobuf loader and the
  response. Verus verifies it and Aeneas translates it to Lean
  (`cedarx/verif`). It is written in the subset of Rust both Verus and Charon
  read, so the code cedarx runs is the code Verus verifies and Aeneas
  translates.
- `cedarx` (`cedarx/src`) converts the crate's `Value` and `Entity`, and
  cedar-policy's types (feature `cedar`), into the kernel's arguments
  (`PValue`, `KEntities`), parses Cedar's entity JSON (`load.rs`), builds the
  `Response` from the kernel's result, and holds the API (§6.3). It is not
  translated, and its code is trusted: the theorems name it through the
  `MainCrate*` hypotheses and, for `PolicySet::load`, docstrings (§7.6).

### 6.2 The machine

The Rust VM runs the same programs as the Lean VM, on a different machine.

<a id="def-segment"></a>
**Definition 10a (Segment).** A *segment* is a region of the Rust VM's memory:
the store, the request, the literals or the working arena. An address carries
its segment in its top two bits (`kernel/src/mem.rs`). A segment holds at most
`SEG_MAX` = `2^30` bytes.

<a id="def-decoded-program"></a>
**Definition 10b (Decoded program).** The *decoded program* is the `Program`
(`kernel/src/prog.rs`) that `decode_program` builds from a compiled policy set and
`verify` accepts: the instructions `ops`, the literal segment `lits`, and what
`verify` computed (the stack `heights`, the bound `cap`, and the flags
`find_principal` and `find_resource`).

- *Segmented addresses.* `ldvar_`,
  `pshref` and `getatr`/`gettag` on an entity push the address of the value
  where it is, instead of copying it into the working arena, and the working
  arena starts empty on each run instead of from a copy of the literals. Beyond
  `SEG_MAX` bytes in a segment the VM reports
  `OutOfMemory`, and the decoder rejects a literal arena beyond it (§4.5). The
  layout of a value is the one of §5.2.
- *Load-time checks.* `verify` checks that every jump goes forward, that the
  stack heights are consistent, that `pickst d` and `dupcel k` read below the
  height, and that every `trybeg` is at height 0, and gives every target of a
  `jmpact` or `jmpuid` table its height (`join_extra`). The expression loop has no fuel.
  The program loop (`run_prog`) has the fuel `ops.len()`: a caught error may
  jump back in a hand-written program, and a compiled program halts within as
  many steps as it has instructions. The recursion on values is bounded by
  their nesting depth (the packers reject a depth above 256).
- *Records and sets.* A record is sorted by key, so an attribute lookup is a
  binary search, started at the compiler's attribute hint, and record equality
  compares fields pairwise. A set is deduplicated when it is packed.
- *Tags.* Each instruction checks the tags of its operands; a mismatch is
  `VmFailure::Fault`. With the load-time checks, every address the VM reads
  is the start of a value of the expected tag, so a malformed compiled policy set cannot
  make it read out of bounds.
- *The store index.* `SortedIndex` holds the entity keys sorted, found by
  binary search, with the ancestor sets as sorted runs of ids. `build_index`
  builds it from one `KEntities` (§6.4).
- *Programs only.* The kernel runs a program and reads its result slots; it
  has no notion of policy. A caught error resumes with an empty stack (the
  handler is at height 0) and an empty working arena, so what an erroring
  policy appended is dropped.
- *The dispatch on a UID.* The decoder checks that the entries of a `jmpact`
  or `jmpuid` table are UID literals whose keys are strictly increasing in the
  key order of the store's index (`decode::act_sorted`); `exec::jmp_act` finds
  the request's action in it by bisection. Each entry of the decoded table also
  holds the high 32 bits of its key's fingerprint (`index::uid_fp`), which do not
  decrease along the table since the fingerprint comes first in the key order.
  The bisection compares that number with the request's and reads the entry's
  key from the literal segment only when they are equal. Where many ids of a table share
  their 32 bits (the action ids of `sales_orgs`, 6 of 11, end in `Actions`), the bisection
  falls back to reading the keys. `exec::jmp_uid` (a `jmpuid`) does the same for the
  principal or the resource, whose address it reads in `Vars`. The compiler writes a `jmpuid` for the policies pinned to a UID
  (`COMPILER_DESIGN.md` §6.1). Its `Op` is `JmpUid(Var, tbl, d)`; the decoder
  rejects a variable other than the principal and the resource, so `jmp_uid` on
  the others is not reached.
- *`like`.* It works on UTF-8 bytes, with greedy backtracking and no memo
  (`ext.rs`, `wildcard`, `utf8_at`). It equals Cedar's `wildcardMatch` on
  `List Char` because UTF-8 is self-synchronizing: the encoding of a literal
  character cannot match from inside the encoding of another character
  (`CedarxProofs/Like.lean`).
- *Resolved variables.* On a store of more than 256 entities (`index::LARGE`),
  `exec_prog` looks up the entities of the principal and the resource once,
  before the run, when the program reads entity data and loads them
  (`Program::find_principal`, `find_resource`, computed by `verify`), and runs
  the loop on `exec::Resolved`, which answers a lookup of either address from
  that. Below 256 entities the loop runs on the store itself. The two are two
  copies of the loop, so that `Resolved` does not change the register
  allocation of the copy small stores use.

`exec_prog` sizes the stack, clears the working arena, zeroes the slots and
runs `run_prog`: `prog_step` in a loop. `exec_step` runs an expression
instruction and returns `Next::Prog` for a program-structure instruction,
which `prog_op` runs. `authz::is_authorized` runs a full program and reads the
slots; `authz::decide` runs a decision program.

### 6.3 The API

`src/lib.rs`:

- `UncheckedPolicySet<K>::from_bytes(bytes)` (behind `internals`; the checked
  `PolicySet` below wraps it) decodes and verifies a compiled policy set, and rejects one
  of the other kind. The kind is a type parameter: `UncheckedPolicySet<kind::FullProgram>`
  (the default) has `is_authorized` (Cedar's `Response`, or
  `AuthzError` for a VM failure), and `UncheckedPolicySet<kind::DecisionProgram>` has `decide`;
  `PolicySet<K>` and the sessions have the same split.
  `evaluate` (one policy's status) exists only on `UncheckedPolicySet` and
  `UncheckedSession`, and no theorem names it. A call on the other kind does not
  compile (the doctests of `cedarx::kind` check it). `decode_policy_set`
  checks that `nres` is the number of policies for a full program and 1 for a
  decision program.
- `UncheckedPolicySet<K>::from_bytes_with(bytes, &LoadOptions)` does the same and, if
  `LoadOptions::optimize` is set, then rewrites the program at load (`fuse_program`, §6.8), and on a full set with templates also
  builds the index of the links. The answers are the same; the load is longer
  and each request shorter, so it is the constructor for a set that serves many
  requests (batches, long-lived sessions; `DESIGN.md` §6.1 uses it), and
  `from_bytes` the one for a cold start or a few requests per load. §6.8 gives
  the break-even.
- `PolicySet::metadata` returns that of the compiled policy set `Metadata` (§4.2): `version`,
  `input_hash` (32 bytes), `schema_id` (`None` for zeros), `payload` and
  `sections` (the non-critical sections: from `cedarc`, the link types section
  2 of a set with templates; otherwise a later version's data, which this
  version does not read). The links section is not among them.
- Templates and links (§4.2, `DESIGN.md` §9): `PolicySet::policies` lists the
  static policies, then the links. `PolicySet::templates` returns a
  `TemplateInfo` (`id`, `effect`) per template, `PolicySet::links` a `LinkInfo`
  per link (`policy`, its index in `policies()`; `template`; the `principal`
  and `resource` uids, `None` for a scope without a slot), and
  `template_program(t)` the block of template `t`. Both are empty for a set
  without templates. `is_authorized`, `decide`, the sessions and the checked
  sets run the links as `isAuthorizedP` and `decideP` do; `evaluate(i)` on a
  link of an unchecked set tests its slots and, if they hold, runs its template's
  block. The template blocks and the forbids program are rewritten by
  `fuse_program` under `from_bytes_with`, as the main program is. The links
  of a compiled policy set are changed by `cedarc relink`, which writes a new compiled policy set
  that `reload` loads. cedarz rejects a compiled policy set with the links section
  (`PolicySetLoadError::Templates`).
- `Store::new(&schema, entities)`, `Store::from_json` and `Store::from_protobuf` (§6.4).
- `LoadedRequest::new(&request)`, and `repack`, which reuses the buffers.
- `Vm`, the scratch state of one thread; `Session`, a `Vm` and a request buffer
  bound to a shared `PolicySet` and `Store`, for a service worker.
- `PolicySet` (§6.5, the default checked set; the unchecked one is
  `UncheckedPolicySet`, behind `internals`): `from_bytes(&schema, artifact)` and
  `from_bytes_with(&schema, artifact, &LoadOptions)`, where `schema` is an
  `Arc<CompiledSchema>` loaded once (`CompiledSchema::from_bytes(cesc)?.into_shared()`).
  The set keeps an `Arc::clone`, not a copy of the tables. Both fail with a
  `LoadError` if the schema id of the policy set (`Metadata::schema_id`, §4.2) is
  not that of the compiled schema (`CompiledSchema::schema_id`), or if the set has
  none. `reload(artifact)` and `reload_with(artifact)` load another compiled policy set
  in place of the set, for the same compiled schema, with the same checks; the
  set is unchanged on error, and the stores checked before stay checked. The
  store loaders `Store::from_json(&schema, ..)`, `from_protobuf` and `new` take the
  same `&Arc<CompiledSchema>`, keep an `Arc::clone` of it, check the store against
  the schema with `check_store`, and fail with a `SchemaError`.
  The checked store holds no action entity of the schema: `check_store` drops
  them, and the VM reads every action of the schema, with its ancestors, from the
  action table of the compiled schema; the request check fails with `AuthzError::Invalid`.
  `Session` is the session of a `PolicySet` and a `Store`: it checks each
  request. A `UncheckedSession` (`internals`) does not.
- `MultiPolicySet` (`src/multi.rs`, [`MULTI_POLICY_SET.md`](MULTI_POLICY_SET.md)
  §4): `new(&[&PolicySet])` borrows several full sets and runs them as one set whose
  policies are theirs, in list order. It fails with a `LoadError` if a set has no schema
  id, if two schema ids differ, if a policy id (static or link) is in two sets, or if the
  sets have `2^32` policies or more, or if the list is empty (`UncheckedMultiPolicySet`, behind
  `internals`, accepts the empty list and denies).
  `is_authorized` and `is_authorized_into` return a `Response` whose indices are global, into
  the concatenation of the sets' policy tables; `policy(i)` gives the `PolicyInfo` of index
  `i` and `locate(i)` the pair (set, index in the set). The sets are `PolicySet`s, so they
  hold the compiled schema and check requests as `PolicySet` does; `MultiSession` is its
  session. `UncheckedMultiPolicySet` and `UncheckedMultiSession` (`internals`) do not check.

`Session` takes the same kind parameter as `PolicySet`. `MultiPolicySet` and `MultiSession`
take none: their sets are full programs (`PolicySet<kind::FullProgram>`), since a decision
program's deny does not distinguish a satisfied forbid from no satisfied permit
([`MULTI_POLICY_SET.md`](MULTI_POLICY_SET.md) §1).
The `cedar` feature converts cedar-policy's entities, requests and values,
and runs `cedarc`. `cedarx/README.md` has an example.

### 6.4 Stores and loaders

A store is built by `Store::new` from the crate's `Entity` values (with the
`cedar` feature, `cedar::store` encodes cedar-policy's `Entities` as protobuf and loads them with
`UncheckedStore::from_protobuf`), or
directly from serialized entities by `Store::from_json` (Cedar's entity JSON,
read as cedar-policy reads it with no schema, `src/load.rs`) and
`Store::from_protobuf` (cedar-policy's `Entities` protobuf message). The two
loaders decode each value to the kernel's `PValue` and then pack and index as
`Store::new` does. Both parse the strings of the extension values (`decimal`,
`ip`, `datetime`, `duration`) with the parsers of `cedar-common-kernel`, which
read a byte slice `b[o..q]` in place and are proved equal to Cedar's Lean
parsers (`cedar-common/verif/CommonProofs`); `offset` is an `i64` addition in
`load::ext_call`. `cedar::value` reads the extension values cedar-policy prints
with the same parsers. The tests check that the loaders build the same store as
`cedar::store_direct`, up to the order of set elements (`UncheckedStore::canonical`), on every fixture and task, and
(`cedarx/tests/ext_parsers.rs`) that both loaders accept and reject the same valid,
invalid and edge strings as the parsers, and that `IpNet::parse` and `offset`
agree with cedar-policy. The parsers themselves are not tested against
cedar-policy: their theorems cover that.

All three write the keys of the entities and of their parents into two
buffers (`StoreBuilder`, `src/store.rs`) and pass the kernel's `build_index`
one `KEntities`: the key bytes in one buffer with their offsets, the range of
parent items of each entity, and the attribute and tag addresses. The kernel
does not rely on any of it being well formed: `build_index` finds the distinct
keys with a hash table (`first_items`), sorts only those, computes the
ancestor closure, and then checks the index against its input (`check_ents`,
`check_ids`, `check_parents`). `CedarxProofs/IndexBuild.lean` proves what the
checks give, so the hash table and the sorts need no proof.

The packers remove the duplicates of a set with `mem::dedup_sum`. Up to 8
elements it is `dedup`, which compares each element by `ref_eq` with the
elements kept before it. Above 8 it first reads a number from each element
(`value_sum`): the payload of a number, the length of a string or of a UID key,
the count of a set or record, and for a record with fields that number for the
value of its first field. Equal values have equal numbers, so `ref_eq` runs only
on pairs with equal numbers. The sets of `cbm/oopsla/tinytodo` hold up to 50
records `{id, name, state}` with distinct `id`s, which the sum separates; a set
of more than 8 strings or UIDs of one length gets no gain, since the sum is the length.
`op_mkset` keeps `dedup`, because a set built during a run is small. `dedup_sum_spec` (`Pack.lean`) has
the statement of `dedup_spec`.

The protobuf loader is kernel code, `proto::load_entities`
(`kernel/src/proto.rs`): Verus checks it (no panic, no overflow, termination)
and Aeneas translates it, so that it is proved against a specification of the
format (§7.5). It accepts a subset of what cedar-spec's decoder accepts: it
rejects a singular field that appears twice (where the decoder's merge rules
would apply), an expression that is not a value, a key that appears twice in
an attribute map, a tag map or a record, and the wire types of groups;
cedar-policy's encoder writes none of these. It copies byte ranges with
`extend_from_slice` and takes the input as a slice, since a copy of a large
message (135 KB for `cbm/oopsla/github`) into a `Vec` is a fresh allocation
above the `mmap` threshold.

A store is fixed once built. A caller whose entities are mostly fixed and who needs a few more for one request
does not rebuild the store: `is_authorized_with_entities` and `decide_with_entities` (§6.10) pack the added
entities behind the request and pass the kernel an `Entities` instance, `Overlaid`, that answers for the base and the
added entities. `StoreBuilder` and `build_index` are not run on the base again.

### 6.5 The compiled schema

The kernel's `schema::decode_schema` reads the compiled schema `cedarc
--schema` writes ([`COMPILER_DESIGN.md`](COMPILER_DESIGN.md) §10), and
`schema::check_request` checks the packed request against it, and
`actions::check_store` checks the indexed store (with `schema::check_entities_closed`)
and drops the action entities of the store, by the tags of the values;
the store loaders run `check_store`, and `PolicySet` runs `check_request` before it
authorizes. The decoded tables keep the
input bytes, and a string of them is a span of those bytes, so that an entity
type is the prefix of the keys of its UIDs and an action is its key; equal
types share one node. `check_request` finds the action by bisection on an order
table that the encoder writes (by length, then by bytes). The soundness proof
does not use it; the completeness proof takes it to be `actionOrder` of the
actions (`OrderR`). The Lean counterparts are `checkRequest` and
`checkEntities` (`CedarxSpec/Exec/SchemaTables.lean`), with the tables.

The header of the compiled schema is `"CESC"`, the version (1; the rules of §4.3 hold,
with the minimum `SCHEMA_MIN_VERSION`, 1) and the 32-byte schema id, the
SHA-256 hash of the tables after it, which `cedarc` writes in the compiled policy sets it
compiles for the same schema (§4.2). `decode_schema` skips the id;
`CompiledSchema::schema_id` returns it.

The format has a Lean reference decoder, `Cedarc.Schema.decodeSchema`
(`spec/CedarcSpec/Exec/SchemaDecode.lean`), as the compiled policy set has. It is proved to
invert `encodeSchema` (`decodeSchema_encodeSchema`). It checks the codes, the
encoded names, the order table and that no byte follows, but not the node
indices, which `decode_schema` checks. `cedarc relink` uses it for the uid
validity of the slots of added links: on the decoded tables, `uidValidIn` is
`slotUIDValid` on the schema (`uidValidIn_iff`).

### 6.6 Decisions

**Results and VM failures.** `is_authorized` builds the `Response` from the
result slots as `Authorizer.lean` does: `Set.make` becomes a sort and dedup of
the policy ids by byte order, which is Lean's `String` order. A slot holds a
boolean or a Cedar error; a VM failure (`OutOfFuel`, `OutOfMemory`, `Fault`) is
not a verdict. The theorems rule out the first and the third on valid inputs,
but `OutOfMemory` is possible. The API returns
`Err(AuthzError::Vm(failure))` and does not turn a VM failure into a deny.

**Conformance to the schema.** The unchecked theorems (`end_to_end`, §7.4)
assume that the request and the entities conform ([`DESIGN.md`](DESIGN.md)
Definition 9) to an environment of the schema, and the compiled code depends on
it: a value of the wrong type is detected only where an instruction reads it.
cedarx never has the schema. `PolicySet` runs the compiled schema (§6.5). The
checked theorems (`end_to_end_checked`, §7.4) take the checks returning `true`
in place of conformance. The checks are proved sound from the bytes, and, on
canonical inputs, to accept exactly what Cedar's `validateRequest` and
`entitiesMatchEnvironment` accept (`check_request_iff`, `check_entities_iff`,
§7.4). The decoder is proved to return `Ok` on the bytes of
`compileSchemaEncoded` for a schema with a request environment (`decode_schema_complete`);
it rejects a compiled schema with an eid list that is not strictly increasing; the completeness of
`decode_policy_set` on the bytes of `compilePolicySetEncoded` is proved
(`decode_policy_set_complete`, §7.6). The unchecked path leaves conformance a
precondition.

**Who writes the input bytes.** The theorems are about what the kernel reads,
not about who wrote it. The main crate's packing of the request and the store
is a hypothesis (`MainCrateRequest`, `MainCrateStore`); the protobuf loader is
kernel code, and `end_to_end_proto` and `end_to_end_proto_checked` start from
its bytes. The decoders check
the invariants the proofs need (layout in bounds, valid UTF-8, sorted record
keys, distinct set elements, the order of `jmpact` tables), so malformed bytes
are a load error.

### 6.7 The kernel and the tools

| file | content |
|---|---|
| `mem.rs` | segments, total readers (a read past the end returns 0), `push_u32`/`push_u64` (every writer of bytes uses them), `ref_eq`, `set_has`, `rec_find`, `dedup`, `dedup_sum` |
| `utf8.rs` | `utf8_ok`, the UTF-8 check of both decoders, written as Lean's `ByteArray.validateUTF8` |
| `ext.rs` | datetime, IP, `like` on UTF-8 bytes |
| `prog.rs` | `Op`, `Cell`, `effect`, `verify`; the superinstructions, `fuse` and `fuse_program` (§6.8) |
| `exec.rs` | the `Entities` trait for the store, `exec_step`, `run_loop`, `exec` (one expression); `prog_op`, `prog_step`, `run_prog`, `exec_prog` (a program); `jmp_act`, `jmp_uid`; `Resolved` |
| `decode.rs` | one program of the compiled policy set (literal arena, instructions); its strings are checked with `utf8_ok`; ends by calling `verify` |
| `pack.rs` | `PValue` and the packers of request and store values |
| `index.rs` | `SortedIndex` and its `check` |
| `build_index.rs` | the index from one `KEntities`: hash table of the distinct keys, merge sort of those, duplicate check, ancestor closure by DFS, checks against the input |
| `proto.rs` | `load_entities`, the protobuf loader |
| `cepa.rs` | the metadata, the policy table, the kind byte and the program (`decode_policy_set`, `rd_prog`) |
| `schema.rs` | the compiled schema: `decode_schema`, `check_request`, `check_entities` |
| `authz.rs` | `is_authorized` (the full program, then the slots), `decide` (the decision program) |

The Verus annotations are `#[cfg_attr(verus_keep_ghost, verus_spec(...))]`
attributes, `proof!{}` blocks and `#[cfg(verus_keep_ghost)] verus!{}` spec
blocks. Without Verus, `proof!` expands to nothing (`kernel/src/lib.rs`), so
Cargo and Charon compile plain Rust.

The Aeneas subset shaped the code: `while` loops only, a loop with early
returns alone in its function, no iterators, closures or slice ranges,
segments as `&Vec<u8>` arguments (a struct of borrows behind `&mut` is
rejected), and derives other than `Clone`/`Copy` only outside Verus. Aeneas
runs with `-loops-to-rec`, because its `loop` combinator is not accepted
inside the mutually recursive `ref_eq`/`set_eq`/`set_has`/`rec_eq`. The models
of `Vec::truncate`, `Vec::clear` and `Vec::as_slice` are written by hand
(`verif/CedarxKernel/FunsExternal.lean`) and trusted. Some of the code's shape is
there for the tools or for LLVM:

- `prog_step` and `prog_op` are separate from `exec_step`: Aeneas finds no
  fixed point for the program loop with both steps in one function.
- `decode_instr` calls `decode_lo` (opcodes below 30) or `decode_hi`: one
  `match` over the 60 opcodes makes Lean run out of heartbeats generating its
  equations. `verif/scripts/extract.sh` raises the heartbeats of the loop of
  `prog::heights`, whose translation repeats its body per opcode.
- `prog_step` is `#[inline(always)]` and `jmp_act` and `jmp_uid` `#[inline(never)]`. The
  speed of the dispatch loop of `exec_prog` depends on LLVM's register
  allocation of the whole inlined loop, which is slower with `prog_step` not
  inlined or with `jmp_act` inlined.
- The decoder's `rd_table` (the table of `jmpact` and `jmpuid`) is
  `#[inline(always)]`. With two callers LLVM leaves it out of line, and a call
  in `decode_hi`, which is inlined into the loop of `decode_instrs`, slows
  `decode` on every compiled policy set, with or without a table (`examples/loadsplit.rs`
  times the load).
- `mem::seg` tests the two bits of the segment one at a time (`s & 2`, then
  `s & 1`) instead of comparing `s` with 0, 1 and 2. LLVM compiled the
  comparisons to a jump table, an indirect branch at each of the 68 inlined
  reads of `exec_prog`; the bit tests compile to one branch and a `cmov`.
- `link_statuses` and `any_link_sat` read the type and id lengths of the
  request's principal and resource once per request (`links::var_keys`), and
  `test_holds` takes them instead of calling `uid_key` on the variable for
  each link; `test_holds`, `link_holds_key` and `link_holds_at` are
  `#[inline(always)]`. The lengths are kept as two `u32` and the key length is
  computed in `test_holds` as `8 + tl + el`. With the key length stored as a
  `usize`, LLVM does not know it is at least 8 where it is passed to
  `SortedIndex::find`, and compiled `find`, `words_eq` and `exec_prog`
  differently, which slowed the sets without templates. Reading the lengths
  once per request and inlining the tests remove a `uid_key` call per link.
  The entity of an `in` test is looked up per link.
- `verify.sh` passes `smt.case_split=0` to Z3: with the default, the `match`
  of `exec_step` exceeds the resource limit (each group of arms verifies
  alone; their combination grows superlinearly). The option changes the
  search, not the obligations.

Three fast paths exist for the benchmarks' biggest cases, each with the
function it replaces as its specification:

- `bytes_eq` calls `words_eq` for 16 bytes and more: the last 8-byte word of
  the range first, then the words from the start (`CedarxProofs/Readers.lean`,
  `words_eq_spec`; the 8 bytes of a word are equal iff the two `u64`s are,
  `readU64_eq_iff`). A UID key is 8 bytes plus its type and id, and two UIDs of
  one type differ in their last word. From 8 to 15 bytes, `bytes_eq` compares
  the first and the last word of the range, which overlap, in place
  (`two_words_iff`). This is the UID keys whose type and id have 7 bytes or
  fewer together, and strings of that length. Below 8 bytes the byte loop
  stays: one masked word for 1 to 7 bytes executes more instructions than the
  loop on keys of 2 or 3 bytes. The keys of `rec_eq` go through `key_str_eq` and
  `bytes_eq_short`, copies of `str_eq` and of `bytes_eq` without the two words:
  with the two-word form inlined in `rec_eq`, LLVM spills more registers in its
  loop, and the keys of records are 2 to 5 bytes, below the sizes the two words
  serve.
- `rec_find_at` is `rec_hit` then `rec_loop`. `rec_hit` compares the key of the
  compiler's guess `g` for equality, which is all a correct guess needs
  (`rec_hit_spec`); `rec_loop` is the binary search. They are two
  `#[inline(always)]` functions and not one body with an early return because
  Aeneas copies what follows an early return into each path that reaches
  it, which made three copies of the loop to prove.
- `op_contains` hands a string or UID element to `contains_ref`, whose loop
  calls `ref_eq_fast`: `ref_eq` with the string and UID cases in place and a
  call to `ref_eq` for the rest (`ref_eq_fast_corr`). `ref_eq` is recursive, so
  LLVM does not inline it; `ref_eq_fast` is not, so LLVM hoists the loads of
  the element out of the loop and each comparison reads only the set's
  element.

The release profile uses fat LTO so that the kernel inlines into the main
crate.

**Code placement.** The speed of `exec_prog` also depends on where LLVM places
its code, which no source change controls: a change to a function that a
benchmark does not call, or unrelated code appended to `mem.rs`, can move the
times of that benchmark. `cedarx/.cargo/config.toml` passes
`-align-all-functions=6` and `-align-all-nofallthru-blocks=5` to LLVM, which
puts each function at a multiple of 64 bytes and each block that is not
reached by a fall-through at a multiple of 32, which makes the times less
sensitive to such changes. The
flags change neither the program nor its proofs. Without them the kernel is
correct, and the times of §6 of `DESIGN.md` depend on the placement; a
user of `cedarx-kernel` passes the flags in their own build.

**Tools.** `cedarx/scripts/prof.py <case> [full|decide]` runs one case in a
loop under a `SIGPROF` sampler (`examples/prof.rs`; the timer signal records
the interrupted address, `addr2line` names the line); it needs no `perf`.
`examples/kbench.rs` times `decide` and `is_authorized` on named cases in a few
seconds, and `cedarx/scripts/ab.py A B <cases>` runs two builds of it one after the
other and prints the ratios of the minima, which compares two builds. `examples/counters.rs` reads the hardware
counters of the process (`perf_event_open`, no `perf` binary): cycles,
instructions retired and branch misses per request. The instruction count of a
case does not depend on code placement, so it compares two builds where the
times cannot.

### 6.8 Superinstructions

`prog::fuse` writes a superinstruction over the first instruction of each pair
below, in the decoded program. The second instruction stays where it is,
because a jump may reach it, and the superinstruction continues after it: `t`
is the position of the first instruction plus 2. `cedarc` does not emit
superinstructions and the compiled policy set has no opcode for them, so the interface of
§2 and §4.2 does not change. `fuse_program` keeps the heights, the stack bound
and the lookup flags that `verify` computed: the superinstruction has the effect
of the two instructions and its successor `t` has the height after them, so
`wf` holds again (`lemma_fuse_wf_at`), and `verify` does not run twice.
The rewrites are optional: `PolicySet::from_bytes_with` calls
`fuse_program` after `decode_policy_set` when `LoadOptions::optimize` is set,
and `PolicySet::from_bytes` does not (the end of this section has the
trade-off); cedarz loads the programs of `decode_policy_set`, which have no
superinstructions.

<a id="def-loaded-program"></a>
**Definition 10c (Loaded program).** The *loaded program* of a policy set is
the program its VM runs: the decoded program (Definition 10b) under
`from_bytes`, or its `fuse_program` result under `from_bytes_with`. The
hypothesis `LoadProg kps.prog fp` of the theorems (§7.4) states that `fp` is the
loaded program.

| pair | superinstruction | effect |
|---|---|---|
| `ldvar_ v; getatr a g` | `VarAttr(v, a, g, t)` | `op_get_attr` on the cell of `v` |
| `pshref tag a; eqcell` | `EqLit(tag, a, t)` | `cell_eq` of the top cell and the literal |
| `pshint k; lssint` | `LtInt(k, t)` | `cmps` of the top cell and `k`, then `<` |
| `pshint k; leqint` | `LeInt(k, t)` | the same with `<=` |
| `pshbol b; setres k` | `SetResLit(k, b, t)` | slot `k` := `b` (`prog_op`) |
| `pshbol b; jmpfal t1` | `Jmp(t1)` if `b` is false, `Jmp(t)` if true | a jump |
| `pshbol b; jmptru t1` | `Jmp(t1)` if `b` is true, `Jmp(t)` if false | a jump |
| `ldvar_ v; pshref tag a; eqcell` | `VarEqLit(v, tag, a, t)`, `t` the position + 3 | `cell_eq` of the cell of `v` and the literal |

The last one is written by a second pass, `fuse_var_eq`, over the result of
`fuse`: it replaces a `ldvar_ v` followed by an `EqLit(tag, a, t)` (which `fuse`
wrote over the `pshref`) by `VarEqLit(v, tag, a, t)`. The `EqLit` stays, since
a jump may reach it. Its proof uses only what the first pass established: the
heights of the `ldvar_` and of the `EqLit` give `wf` of `VarEqLit`, and the
pairing of the `EqLit` with its two abstract instructions gives the pairing of
`VarEqLit` with three (§7.4). The `jmpalw` written for `pshbol b; jmpfal t1` is
an ordinary `Jmp`, so the instruction set does not grow for it.

The pairs are among the most frequent sequences in the runs of the benchmarks:
`ldvar_ context; getatr` and `pshint; lssint` in `large_context`, and `pshref uid;
eqcell` and `ldvar_ principal; EqLit` in the policies pinned to a principal, such as those of
`doc_sharing` (a request runs only the blocks of its own principal,
`COMPILER_DESIGN.md` §6.1).

The gain is in the handlers more than in the dispatch, which the CPU predicts
well. With `op_get_attr` and `attr_record` `#[inline(always)]`, the handler of
`VarAttr` is compiled with the tag of its cell known, which lets LLVM drop the
tag test and the call of `attr_record`; `LtInt` has an integer literal, so only
one tag of `cmps` is unknown. `cell_eq` calls `ref_eq_fast`, which compares
strings and UIDs in place, instead of the recursive `ref_eq`.

The cost is at load. Each `VarAttr` holds a copy of its attribute name (one
allocation each); a `VarAttr` that read the name from the `getatr` after it
would not allocate, but would read that instruction on every run.
`fuse_var_eq` reads the whole program a second time. A single pass that also
looks two instructions ahead would not read the program twice; its proof would
have `fuse_at_ok` and `FuseOK` relate three instructions of the input, instead
of composing two proofs of two.

**Optional at load.** The rewrites make the load longer and each request
shorter, so they are for a set that serves many requests (batches, a long-lived
`Session`), not for one cold request. `PolicySet::from_bytes` loads with decode and verify only;
`PolicySet::from_bytes_with` adds `fuse_program`, which does all the
rewrites of this section (`VarAttr`, `EqLit`, `LtInt`, `LeInt`, `SetResLit`,
the `Jmp` for `pshbol; jmpfal`/`jmptru`, and the second pass for `VarEqLit`).
The `resize` of the result slots is in `exec_prog` (§6.9), so both programs get it.
`DESIGN.md` §6 times single requests and the cold start on `from_bytes`, and
§6.1 times the batches on `from_bytes_with`. The kernel, `cedarc` and the
compiled policy set are the same for both; the theorems cover both through `LoadProg`
(§7.4).

On a full set with templates, `from_bytes_with` also builds the index of
the links (`links::link_index`, `DESIGN.md` §9.5), which both constructors
build for the decision kind. `link_statuses` then tests only the links of the
request's buckets and `rest` (`links::mark_index`, as `any_link_sat` reads
them); a link outside them does not hold (`holds_in_index`), so its status is
the 0 that the scan writes. `from_bytes` passes an index without buckets, and
`link_statuses` tests every link as before. The theorem for the full kind with
templates takes the index of either load path (`LinksEnd.LoadIndex`: no bucket,
or `link_index` of the links). The index
lengthens the load of the sets with links under `from_bytes_with`; to
keep that small, `uid_hash` reads the first and the last 8 bytes of the key as
two `u64` (hashing the last 8 bytes one at a time costs a modulo each), and
`link_index` gives each table as many buckets as the links it holds, not as
all the links. `decide` hashes the principal and the resource once per
request, so it gains from the same change. `uid_hash` is `#[inline(never)]`: inlined into
`link_statuses`, it slows the loop over all the links of the `from_bytes` path.

The break-even, in requests per load, of `from_bytes_with` against
`from_bytes` is the difference of the two loads divided by the difference of the
two times per request. It is a few requests for a program whose instructions
the superinstructions fuse often (`large_context`), tens of requests for the
programs with templates, hundreds for `doc_sharing`. Below the break-even `from_bytes` is faster. The
per-case figures are produced by `examples/loadsplit.rs` and `examples/kbench.rs`.

Not fused, and what each would need:

- `dupcel 0; jmpfal` and `nipcel; nipcel`: neither has an operand for the
  handler to specialize on, so a superinstruction would remove only the
  dispatch.
- A comparison followed by `jmpfal`: `pshref tag a; eqcell; jmpfal f` as one
  instruction that jumps to `f` when the operand differs, and the same after a
  `ldvar_`. Its successors are two targets other than `pc + 1`, which
  `successors` and `verify` do not have, and its proof is a fourth abstract
  step after the three of `VarEqLit`.
- `setres k; tryend`, mostly followed by `jmpalw`: instructions of the program
  machine, whose fusion would be a `prog_op` of two or three steps; dispatch
  only.

### 6.9 The fixed cost of a request, and hinted lookups

**Fixed cost.** Four changes reduce what a request does outside the loop of
`exec_prog`:

- `exec_prog` zeroes the result slots with `Vec::resize` (a `memset`) instead of
  one `push` per slot. The full program has one slot per policy (406 on `doc_sharing`).
- `authz::is_authorized` skips eight slots at a time when they read as zero
  (`authz::zero8`, one `rd_u64`; most policies are not satisfied).
- The third pass of `links::link_statuses` (`statuses_end`), which gives each
  link that holds the status of its template's block, skips eight link slots
  at a time when they read as zero, with the same `zero8`: most links do not
  hold, and their status stays 0.
- `Session::is_authorized_into` (and `UncheckedPolicySet::is_authorized_into`) writes the
  response into a `Response` the caller keeps, so that its two vectors are not
  allocated for each request. `is_authorized` allocates the response.

The first three changes are in the kernel and are proved. `exec_prog_correct` takes the result of
`Vec.resize_spec` in place of the loop lemma; the loop of `is_authorized` has one more
case, in which `zero8_spec` gives eight zero bytes (`readU64_bytes8` and `w64_inj`
turn a zero `u64` into eight zero bytes) and `LoopPost.skip8` shows that eight slots of
status 0 add nothing to the three vectors. `zero8` computes `n - i >= 8`, not
`i + 8 <= n`, so that the proof needs no assumption on the width of `usize`. In
`LinksRun.lean`, `loop2_spec` (the third pass of `link_statuses`) has the same extra
case: the eight slots are zero, so the eight links do not hold, and their slots are
already what the pass leaves. The Verus contract of `zero8` does not ask
`n <= u32::MAX`.

**Hinted lookups.** A policy that reads `resource.owner` looks up the same UID, at the same
address, in each policy. `Resolved` (§6.2) answers the principal and the resource from a
lookup before the run, on a store of more than 256 entities. Which programs make many
lookups is not visible in the program: the `jmpact` skips the policies of the other
actions, so a program with many lookup instructions may run none of them.

The hints change nothing in the loop. `SortedIndex::entity_hint(hint, s, o, n)` tries
the entry at position `hint` first (one `cmp_at`) and searches as `entity` does if its key
is not the query's. `cedarx::store::Hinted` is a `Store` with a table of 61 hints per `Vm`
(`Cell`s, indexed by address mod 61, holding the last entity found), which implements
`Entities` and is what `Session::is_authorized` and `decide` pass to the kernel when
the program reads the principal's or the resource's entity (`find_principal` or
`find_resource`) and the store has at least
`HINTED_MIN` = 48 entries, a threshold chosen by measurement. Other cases use the
`Store`. The loop is the same generic code instantiated for another `E`.

`CedarxProofs/Index.lean` proves `find_hint_spec` and `entity_hint_spec` (the
specifications of `find` and `entity`, for any hint), and `entity_hint_eq`: for any
`hint`, `entity_hint` returns what the `Entities` instance's `entity` returns. So the table
is not trusted. What is trusted is that `Hinted::entity` returns what `entity_hint`
returned, the same as for `impl Entities for Store`. The proofs of the loop are those of
the generic loop.

### 6.10 Entities added for one request

`UncheckedPolicySet::is_authorized_with_entities(vm, store, req, added)` (also `_into`, and
`decide_with_entities` on the decision program; `PolicySet` and the sessions have the same methods) runs the request on `store` as if
the entities of `added` (at most 16, `OVERLAY_MAX`) were in it. The design, the rejection rules and the proofs
are in [`ENTITY_OVERLAY_DESIGN.md`](ENTITY_OVERLAY_DESIGN.md). Per call the main crate packs the attributes and
tags of `added` at the end of the request segment (`pack_added`), writes the keys of the entities and of their
direct parents into a `KEntities`, and the kernel's `prepare_overlay` validates them and builds an `Overlay`: a small
index of the added entities with their closed ancestors, whose ids continue after the base's. `Overlaid<E>` is an
`Entities` instance over the base instance `E` (`Hinted` or the plain store) and the `Overlay`: it looks in the
overlay first, then in the base. On the checked path `check_overlay` checks the added entities against the compiled
schema. A drop guard cuts the packed tail from the request buffer when the call ends. An empty `added` is the
existing path.

All the buffers are in the `Vm` (`OvState`), so after warm-up the call allocates nothing (counted by
`examples/overlay_cost.rs` and asserted by `cedarx-integration/tests/overlay.rs`, k = 1 and 2). `prepare_overlay` refuses an input
by nine rules (a UID given twice or already in the store, more than 16 parents, more than 64 ancestors, a UID the base only
names as a parent given parents of its own, an added entity with an added entity among its parents, a size
overflow). Sets with templates are refused.

`examples/overlay_cost.rs` times the call against the existing method and against rebuilding the store
from the base and the added entities for each request; `ENTITY_OVERLAY_DESIGN.md` §11.1 has the table.
Rebuilding clones the base entities for every request and allocates for each of them; the overlay
allocates nothing after warm-up. The cost grows with the number of parents and ancestors of the added
entities, because `prepare_overlay` closes them: at the limit of 16 added entities with 16 parents and
64 ancestors each, the call costs as much as rebuilding the store. The overlay adds a field to `Vm` and
no work to the existing methods, so the tables of `DESIGN.md` §6 do not change for it.

### 6.11 Sliced sets (experimental)

`SlicedPolicySet::from_bytes(&schema, &artifact, &SliceWith::new().principal(uid))` (also `UncheckedSlicedPolicySet`,
`from_bytes_with`, `SlicedSession`) loads a full program for a host that always serves the same principal,
action or resource, and keeps only what a request with those UIDs can run. The design, the theorems and the
numbers are in [`SLICING_DESIGN.md`](SLICING_DESIGN.md). Nothing changes in the
compiled policy set, the compiled schema or `from_bytes`.

The kernel's `slice_program` makes three passes over the decoded program. Pass 1, from the first instruction,
replaces the window `ldvar_ v; pshref uid; eqcell; jmpfal t` on a fixed variable `v` by `jmp t` when the UID
differs from the fixed one, replaces a `jmpact` or `jmpuid` on a fixed variable by a `jmp` to the table's entry
for the fixed UID (or its default), and marks the instructions reachable from the first one. Pass 2 counts the
marked instructions before each position (`newpc`) and the policies whose result slot some marked instruction
writes (`rank`). Pass 3 moves the marked instructions to a new vector, mapping jump targets through `newpc` and
slots through `rank`, with the heights carried over, and checks that the marked set is closed under the successors;
a wrong marking from pass 1 gives `SliceError::Internal`, not a wrong program. The literal arena is kept whole.
A program with a reachable superinstruction is refused (`Fused`), so `from_bytes_with` slices first and
fuses after. A policy that has no marked instruction writing its slot is dropped from the ids and the effects;
its status would have been 0 with no error, as for any unsatisfied policy. The run uses `is_authorized_f` with the
original program's instruction count as the fuel: the sliced program may be shorter, and the bound of the
unsliced run is the one the theorem is stated for. A set with templates is loaded unfiltered. Every run first calls
`slice_matches`, which returns 0 if the request's fixed variables are the set's and 1, 2 or 3 for the first that
differs (principal, action, resource); the main crate maps it to `AuthzError::InvalidForSlice`.

`SliceWithHierarchy` adds a `Pin` argument to `slice_program` (a flag `hier` and, per variable, the addresses in the
fixed request's arena of the pinned ancestor UIDs; `Pin::default()` reproduces the result above). With `hier`
set, pass 1 also handles the window `ldvar_ v; pshref G1 .. pshref Gn [; mkset n]; in; jmpfal t` through
`in_window_at` (the run of `pshref` is read by `ref_run`): it becomes `jmp t` when no `Gi` equals the fixed UID or
is one of its pinned ancestors, by byte comparison in the request arena. `check_pin_list` (with `pin_dup`) refuses
a pin with an address that is not a request UID or with a duplicate (`SliceError::Pin`). Each run first calls
`slice_hier_matches(ix, rq0, pin, rq, vars, fx)` after `slice_matches`: for each fixed variable it finds the entity
in the `SortedIndex`, compares its ancestor count with the pinned count and looks up each pinned ancestor
(`ancs_have`, by `anc_find`); it returns 0 or the first variable that differs, and the main crate maps it to
`AuthzError::InvalidHierarchyForSlice`. `rewrite_at_ok` is `#[verifier::opaque]` and has two new disjuncts, and
`lemma_rewrite_wf_at` requires `wf_at` of every instruction. The Lean side proves `slice_hier_matches_sound`
(result 0 gives `HierAgrees`, equality of the ancestor sets) and extends `end_to_end_sliced` and
`end_to_end_sliced_checked` with the pin; completeness of `slice_hier_matches` is not proved.

`examples/slice_bench.rs` measures the memory and the time of a sliced set on a generated set of
policies, all `principal == User::"..."`; `SLICING_DESIGN.md` §11.1 has the table.
The peak during the load is above the unsliced load's, since the whole program is decoded before it is cut.

## 7. Correctness

All theorems use only the axioms `propext`, `Classical.choice` and
`Quot.sound`; `CedarcSpec/Axioms.lean` and `cedarx/verif/CedarxProofs/Axioms.lean`
check this on every build. The theorems that compose these results with the
compiler are in [`DESIGN.md`](DESIGN.md) §3.

### 7.1 The Lean VM on one instruction

The relations (`CedarxSpec/Thm/VM/SimFrame.lean`):

<a id="def-vcorr"></a>
**Definition 11 (Value correspondence).** `VCorr a v r` (`ValCorr.lean`): the
arena `a` holds the erased value `v` at the reference `r`, by recursion on `v`,
with no decoder and no fuel. `CellCorr` relates a cell to a value: inline for
a boolean or a number, a reference with `VCorr` otherwise.

<a id="def-staterel"></a>
**Definition 12 (State relation).** `StackRel a tags pays vs`: cell `d` holds
the `d`-th value of `vs` from the bottom, and every value is `Canonical`.
`LitsRel a lits refs`: literal `l` is held at `refs[l]!`. `Rel cap lits refs s
cfg`: the same `pc`, `sp` is the stack height, and `StackRel` and `LitsRel`
hold in the current arena. `EnvRel`: the same request, `StoreCorr` between the
store and the entities, and `InputOK` for the context and every attribute and
tag value.

`SimOK i` states that from related states the step of `i` in `InstrSem` and
the packed step of `toPInstr refs i` give related results, unless the
`InstrSem` step faults. There is one `sim_<opcode> : SimOK i` per instruction,
in `SimScalar`, `SimLits`, `SimSets`, `SimAttrs` and `SimIp`, from the
adequacy lemmas in `ValCorrBasic` (`eraseP_corr`), `ValCorrEq`
(`refEq_vcorr_vmFuel`, `setMem`, `setSubset`, `anyInSet`, `recFind`),
`ValCorrCopy` (`copyValue_vcorr_sq`, `mkSet_vcorr`, `mkRec_vcorr`),
`StoreCorr` (lookups against Cedar's `getAttr`, `getTag` and `inₑ`, with the
missing entity, attribute and tag cases; `ofEntities_storeCorr`), `IpOps`,
`ExtOps` and `NameEnc`. Where an operand has the wrong shape, Cedar's operator
returns `typeError`, the `InstrSem` step faults, and nothing is required of
the VM. `stepInstr_fits`: a packed step keeps the arena fitting or halts with
`outOfMemory`, which every relation accepts. `simOK` (`Simulate.lean`)
collects them, and `run_sim_size` (`ProgSim.lean`) is the run of one
expression at `fuelBound` and `stackCap`, with the stack bound discharged since
a step pushes at most one value (`step_stack_le`). `go_eq_pexec`
(`Refines.lean`) equates `go` with `PackedSem`, by induction on fuel and a
case split on each inner match.

### 7.2 The Lean VM on programs

`PRel` (`CedarxSpec/Thm/VM/ProgSim.lean`): the core by `Rel`, equal slots and
error status, the handler (`HndRel`), and `LitsRel` and `UInt32` offsets for
the seed arena. The last two make the arena reset (§5.2) a step of the proof:
on an empty stack, `Rel` holds against the seed because `StackRel` of an empty
stack is trivial and the seed holds the literals. `pstep_sim` reuses `simOK`
for the expression instructions; `catch_fits` and `pstep_fits` keep the arena
fitting through a catch; `pexec_sim` and `prog_sim` compose them.

The top-level theorems (`CedarxSpec/Thm/VM.lean`): for inputs related by
`EnvRel`, if the program machine does not run out of fuel, the executable VM
returns what it returns (`vm_simulates_prog`; related by `POutRel`: a `fault`
of the program machine relates to any result, and any result to
`outOfMemory`), the same for one expression against `InstrSem`
(`vm_simulates_isa`), and `runProgFull = semRunProg`
(`executable_eq_semantics`). `envPP` builds the packed environment, and
`inputs_related` (`CedarcSpec/Thm/Evaluation.lean`) the environment relation
from the input hypotheses.

### 7.3 The Rust kernel: Verus

`kernel/verus/verify.sh` runs Verus twice: on the default build and with the `turbo` feature
(the extra items are those of `kernel/src/turbo/`). Both import the specs of `cedar-common-kernel`,
which `cedar-common/kernel/verus/verify.sh` verifies. `DESIGN.md` §3.6 has the counts.
`VERIFY_TURBO=0` skips the second run.
`slice_program` has `requires wf(&p)` and ensures `wf` of the sliced program, the same arena, and that `keep`
is strictly increasing and indexes the original effects; the rewrite and the compaction keep `wf_at` at every
position.

- Every function: no panic (indexing, arithmetic overflow, division), and
  termination (`decreases` on every loop and recursion; `ref_eq` recurses on
  the address, since elements and fields have smaller addresses; the packers
  on the value).
- `verify` returns `Ok(p)` only if `wf(p)`: every successor is a later
  instruction, the stack heights are consistent and within `cap`, `isInRange`
  has an operand, `mkrec_` has matching key and index lists with indices below
  `n`, `hasatc` has a nonempty chain, `pickst d` and `dupcel k` read below the
  height, and `trybeg` is at height 0 (`prog.rs`, `wf_at`). `decode_program`
  and `decode_policy_set` return `Ok` only with such programs, and effect bytes
  are `0` or `1`.
- A superinstruction's successor is its `t`, as for `jmpalw t` (`succ_ok`).
  `fuse` returns, at each position, the instruction it was given or the
  superinstruction of it and the next one (`fuse_at_ok`); `fuse_var_eq`
  returns the instruction it was given or `VarEqLit` over a `ldvar_` followed
  by an `EqLit` (`fuse_var_eq_ok`). `fuse_program` requires `wf(p)` and ensures
  `wf` of its result with the same heights (`lemma_fuse_wf_at`, then
  `lemma_fuse_var_eq_wf_at` on the result of `fuse`).
- `exec` and `exec_prog` require `wf(p)`; `exec_step` ensures the next `pc` is
  later and the new `sp` is the height `verify` computed for it; `prog_step`
  keeps `pstate_ok` (that, and a handler whose target has height 0), so
  `run_prog` never panics; it terminates by its fuel.
- No structural fault: the checks in `op_mkrec`, `collect_fields` and
  `op_ip_range` are proved unreachable on verified programs.
- A fault only on ill-typed operands: if `exec_step` returns `Fault` then
  `!operands_ok(op, operands, memory)`, the tag requirement of each
  instruction (for `in` on a set, also that every element is a UID).
- Out of memory only for large programs: `exec` does not return
  `OutOfMemory` when `wk_bound(ops, heights) <= SEG_MAX`, where `wk_bound` sums
  `5 + 13n` bytes per `mkset_ n` and `5 + 17k` per `mkrec_` with `k` keys over
  the reachable instructions.
- `is_authorized`: on `Ok(allow)`, `allow` is "no forbid and some permit", and
  every index in `permits` (`forbids`) has the effect byte `PERMIT` (not
  `PERMIT`). Verus does not connect the slots to the runs; the Lean proofs do.

The `Entities` trait has no specification, so these results hold for any
store implementation.

`kernel/src/overlay.rs` (§6.10) has five contracts: `Overlay::find` returns `spec_ov_find` of the key (V1) and
`Overlay::is_ancestor` returns `spec_ov_anc` (V2); `Overlaid::entity`, when `ov_wf(ov)` holds, returns
`Some(nbase + j)` for a `j < k` it found, with `nbase + j < u32::MAX` (V3); `prepare_overlay` has no `requires`, does
not panic or overflow, terminates on every `KEntities` and base, and returns `Ok` only with `ov_wf` of the
overlay (V4); `check_overlay` does not panic (V5). `ov_wf` states the layout: at most 16 entities, sorted
keys with their fingerprints, `anc_start` non-decreasing, ancestor ids below `m` and increasing inside a run,
`has_data[i]` iff `i < k`. Verus does not state what the closure computes or what an error means; Lean does
(`prepare_overlay_spec`, §7.4).

The functions of the entity index (`words_cmp`, `fingerprint`, `SortedIndex::key`, `cmp_at`, `find`,
`find_hint`, `entity_hint`, `anc_find` and the two methods of `impl Entities for SortedIndex`) also
have functional contracts, `spec_*` in `kernel/src/index.rs`: a binary search is
`spec_find_from`, the same recursion as the loop, so the contract of a function is the value the
loop would compute. They exist so that a second implementation can be proved equal to the kernel's
(the `turbo` configuration, §7.6); they add no instruction to the code Charon translates, and the
Lean proofs do not use them.

### 7.4 The Rust kernel: Lean

`cedarx/verif` (`lake build`; `DESIGN.md` §3.6 has the job count) proves the Aeneas translation of
the kernel against `InstrSem` and `ProgSem`, not against the Lean VM: the Rust
VM does not run on the Lean VM's states, so there is no step-for-step
equality. The proof is a simulation of `InstrSem` with a value relation
`OCorr` on the Rust memory, the counterpart of `VCorr`. It reuses the Lean
development's facts about Cedar values (`Canonical`, `erase`, the IP and
datetime lemmas, `compiler_correct`) but none of the `Sim*` proofs of the Lean
VM. The decoders and `end_to_end` assume `System.Platform.numBits = 64`.

- **The VM** (`Final.lean`, `exec_correct`): for a program `verify` accepted,
  under `ProgSim c p la` (the Rust ops pair with the instructions of the
  compiled program), `EnvR` (literals, request variables and context held, by
  `OCorr`) and `StoreR` (the `Entities` instance and the store segment hold
  `es`), if `InstrSem.run fuel c req es = o` with `o` neither a fault nor out
  of fuel, the Aeneas `exec` returns `ok` (no panic, terminates) with the value
  (`CellO`) or the same Cedar error, or runs out of memory.
- **The program loop** (`ProgRun.lean`, `exec_prog_correct`): for a program
  `verify` accepted, under `FProgSim` (`ProgSim` with superinstructions, below;
  `ProgSim.toF`) and `EnvR`/`StoreR` for an empty working
  arena, and a store whose `Entities::large` returns (`hlarge`; `end_to_end`
  proves it for `SortedIndex`), if `ProgSem.pexec` halts with the slots `r`
  within `c.instrs.size` steps, `exec_prog` returns `Ok` with the slots `r`,
  or runs out of memory. `prog_step_sim` is the step: an expression
  instruction is `exec_step`, a caught error resumes with an empty stack and a
  cleared arena (so `EnvR` and `StoreR` hold again), and the program-structure
  instructions are `prog_op`. `PHeight`: along a run, the Rust heights give the
  stack height, and an installed handler is at height 0. `resolved_storeR`:
  `StoreR` of `Resolved` from that of the store, since the request segment
  does not change during a run.
- **Superinstructions** (`Fuse.lean`, `ProgRun.lean`). `FusedRel li la pc i1
  i2 op`: the superinstruction `op` at `pc` stands for `i1` at `pc` and `i2`
  at `pc + 1` and continues at its jump target (`Heights.succN`): `pc + 2`, or
  for the `jmpalw` that replaces `pshbol b; jmpfal t`, `t` or `pc + 2`.
  `Fused3Rel li la pc i1 i2 i3 op`: `op` is `VarEqLit v tag a t`, `i1` is
  `ldvar_ v`, and `i2; i3` is what `EqLit tag a t` stands for at `pc + 1`.
  `FProgSim` allows either where `ProgSim` has `OpRel`. The first instruction
  of each pair pushes a value and does not fail, so `fused_sim` states the
  step from the abstract state `s1` after it: `exec_step` on `op` relates by
  `StepR` to `exec1` of `i2` at `s1`; `fused3_sim` does the same from the
  state `s2` after `ldvar_` and the push of the literal, with the cell of the
  variable in place of the cell `ldvar_` would push. The cases reuse the
  lemmas of the instructions (`op_get_attr_store`, `cell_eq_corr`,
  `var_cell_spec`, `cmps_spec`, `int2Res_corr`). `SetResLit` stands for a
  push and `setres`, which belongs to the program machine, so its step is
  `prog_op` and has its own proof (`prog_step_setResLit`). `prog_step_fused`
  and `prog_step_setResLit`: one `prog_step` simulates two `pstep`s;
  `prog_step_fused3`: three. `run_prog_loop_sim` is proved by strong induction
  on the steps of the program machine, which can fall by two or three while
  the Rust fuel falls by one. The intermediate states are not related to a
  Rust state, so `PHeight` is only required where the Rust loop is
  (`pheight_fused` gives it at the target from `verify`'s height of `t`).
  `fuse_program_correct`: from `WfP p`, `ProgSim c p la` and `fuse_program p =
  q`, `WfP q`, `q.lits = p.lits` and `FProgSim c q la`. It composes the two
  passes: `fuse_wf` and `fuse_correct` (from `WfAt.fused` and `fusedRel_of`)
  give `WfP` and `FProgSim` of the program after `fuse`, and
  `fuse_var_eq_correct` (from `WfAt.varEq`) carries them through
  `fuse_var_eq`, reading the `ldvar_` from `OpRel` and the pair of the
  `EqLit` from `FusedRel` at the next position. `fuse_spec` and
  `fuse_var_eq_spec` say what each pass writes (`FusedAt`, `VarEqOK`).
  `end_to_end` and `end_to_end_decision` take `LoadProg kps.prog fp` and are
  stated on `fp`, the loaded program (Definition 10c): `fp = kps.prog`
  (`PolicySet::from_bytes`) or `fuse_program kps.prog = ok fp`
  (`PolicySet::from_bytes_with`). `loadProg_correct` gives `WfP fp`,
  `fp.lits = kps.prog.lits` and `FProgSim` on both, from `ProgSim.toF` on the
  first and `fuse_program_correct` on the second; `end_to_end_checked`,
  `end_to_end_proto` and `end_to_end_proto_checked` take the same hypothesis.
- **The decoder** (`Decode.lean`, `decode_correct`): `decode_program` on the
  bytes `Wire.encodeProgram` writes, for a program whose literal instructions
  name literals of their kind (`assemble_litKind` for an assembled program),
  if it returns `Ok rp`, gives `WfP rp`, `ProgSim c rp la` and the literal part
  of `EnvR`.
- **The packers** (`Pack.lean`): `pack_value_in_ok` (a packed value holds the
  Cedar value it was built from, `VR`), `request_spec` (the request packing
  calls give `ReqEnvR`), `pack_store_spec` and `storeR_of_pack` (attributes and
  tags held; `StoreR` from an index hypothesis `IndexR`).
- **The index** (`Index.lean`, `storeR_of_check`): `SortedIndex::check`
  returning true gives the invariant `IxOK`, and with `IndexSem` (the index
  holds the entities of `es`) it gives `IndexR`, hence `StoreR`. For the hinted
  lookups of §6.9, `find_hint_spec` and `entity_hint_spec` give
  `SortedIndex::find_hint` and `entity_hint` the specifications of `find` and
  `entity` for any hint, and `entity_hint_eq` states that `entity_hint`
  returns what `Index.EI`'s `entity` returns.
- **The index builder** (`IndexBuild.lean`, `build_index_sem`,
  `storeR_of_build`): `build_index` returning `Ok ix` on a `KEntities` that
  describes `es` (`KRel`) gives `IxOK ix` and `IndexSem`, hence `StoreR`, if
  `es.Transitive` (Cedar's `ancestors` are transitively closed; `Store::new`
  computes the closure, and Cedar's `inₑ` reads `ancestors` directly).
- **Authorization** (`Authz.lean`): `is_authorized_correct`: if `exec_prog`
  returns the statuses of the policies or runs out of memory (`FullProgOK`),
  `authz.is_authorized` returns `ok`, any error is out of memory, and on
  `Ok allow`, `allow` is Cedar's decision and the determining and erroring
  policies are `isAuthorized`'s (as `Set.make` of the ids);
  `is_authorized_ordered`: the vectors are Cedar's lists in order;
  `decide_correct`: the same for the decision program and its one slot.
  The loop skips eight slots that read as zero (§6.9): `zero8_spec` gives eight
  zero bytes from a zero `rd_u64`, and `LoopPost.skip8` shows that eight slots
  of status 0 add nothing to the three vectors.
- **Entities added for one request** (`Overlay.lean`, `OverlayPrep.lean`, `OverlayClose.lean`,
  `OverlayBuild.lean`, `OverlaySpec.lean`, `OverlayEnd.lean`, `OverlayEndToEnd.lean`, `OverlayChecked.lean`,
  `OverlayAgree.lean`; [`ENTITY_OVERLAY_DESIGN.md`](ENTITY_OVERLAY_DESIGN.md) §7). `ov_find_spec` and
  `ov_is_ancestor_spec` give `Overlay::find` and `is_ancestor` the specification of the index's, through `OvSem`
  (the overlay holds the added entities with their ancestor sets). `prepare_overlay_spec`: if `prepare_overlay`
  returns `Ok` on a `KEntities` that holds the added entities with their direct parents (`KRelDirect`) and a base with
  `IxOK` and `IndexSem`, the overlay satisfies `OvSem` for the combined entities, the added keys are disjoint from
  the base's, an entity the base only names has no parents, no added entity has an added parent, and each
  ancestor set has at most 64 members; the proof goes through the validation loops (`validate_spec`), the
  closure (`close_direct_loop_spec`) and the layout `build` writes (`build_spec`). `overlay_transitive`: the combined
  entities are transitive if the base's are. `overlaid_storeR`: `StoreR` for the `Overlaid` instance, which with
  `reqR_extend` (the request segment extended by the tail still holds the request) is what `end_to_end_overlay` and
  `_decision` need; the loop and the `exec_prog` proofs are those of `end_to_end`, with `LinksEnd.progRunG` taking
  any `Entities` instance in place of `Index.EI`. `check_overlay_sound` and `checkEntities_union`: what the overlay check accepts conforms,
  and the union of the base entities (checked at their load) and the added ones passes `checkEntities`, which
  gives `end_to_end_overlay_checked` and `_checked_decision`. `overlay_agrees_with_rebuild` states the overlay's
  result equals that of `end_to_end` on the store `build_index` builds from the combined lists; the four
  `_proto` theorems take the base from the protobuf loader. `SchemaCheck.check_entity_sound_at` is
  `check_entity_sound` for any memory and explicit record addresses (`Index.IxOK0`). Not proved: that every input
  without a violated rule is accepted (the completeness of `prepare_overlay`; [`ENTITY_OVERLAY_DESIGN.md`](ENTITY_OVERLAY_DESIGN.md)
  §7.3) and the completeness half of the overlay check.
- **Sliced sets** (`SliceAbs.lean`, `SliceRust.lean`, `SliceLink.lean`, `SliceEnd.lean`;
  [`SLICING_DESIGN.md`](SLICING_DESIGN.md) §7). `ProgRun.exec_prog_f_correct`
  and `Authz.is_authorized_correct_f` are `exec_prog_correct` and `is_authorized_correct` with the fuel as a
  parameter; the statements without the fuel are their corollaries. `SliceAbs` works on `pexec`: `pexec_mono`, `rewrite_sim`
  (a run that finishes within `n` steps is the run of the rewritten program at the same fuel on a request that
  agrees on the fixed variables) and `compact_sim` (the compaction is a one-step simulation; slots no kept
  instruction writes stay 0). `SliceRust` states what the extracted passes return as partial-correctness facts
  (`slice_program_facts`); `SliceLink` builds the rewritten and compacted abstract programs and proves `slice_run`;
  `SliceEnd` has `isAuthorized_drop` (removing policies of status 0 does not change Cedar's response) and the
  headline theorems `end_to_end_sliced`, `_checked` and `_t`, with `slice_matches_sound` and
  `slice_matches_complete`. Their conclusion is `SlicedAuthzPost` and `SlicedOrdered`: the three id lists are
  Cedar's `filterMap` over all the policies, read through `keep`. The load hypothesis is `LoadSliceProg`: the
  sliced program, or `fuse_program` of it. Each headline theorem has a guard in `Axioms.lean`.
- **The compiled policy set** (`Artifact.lean`, `decode_policy_set_correct`): on the bytes
  `Cedarc.compilePolicySetEncoded ps schema kind md` returns, the input holds the hash
  of `md` at byte 8, and the decoded policy set has the version 1, the payload
  and the sections of `md` (by their positions in the input), the policies' ids
  and effects, the kind byte of `kind`, and a program that
  satisfies the conclusion of `decode_correct` for the assembled plan of
  `kind` with its attribute hints resolved (`resolveHints`, `ArtifactOK`).
- **End to end** (`EndToEnd.lean`, `end_to_end`, `end_to_end_decision`): see
  [`DESIGN.md`](DESIGN.md) §3.1. The runs of the program machine come from
  `FullPath.codeOf_exec`, `DecisionPath.codeOf_exec` and `assemble_correct`
  ([`COMPILER_DESIGN.md`](COMPILER_DESIGN.md) §11).
- **Templates** (`Shift.lean`, `LinksDecode.lean`, `LinksIndex.lean`, `LinksRun.lean`,
  `LinksEnd.lean`, and the `_t` theorems of `EndToEnd.lean`,
  `CheckedEndToEnd.lean`, `ProtoLoad.lean`): `decode_policy_set_correct_t`,
  the decoder on the bytes of `Cedarc.compilePolicySetEncodedT`, links section
  included (each template block and the forbids program decoded as the main
  program is, `ProgFor`); `link_holds_spec`, `link_holds` against the slot
  tests `Cedarc.linkTests` under `StoreR`, reusing the `op_in`
  correspondence; `link_statuses_spec`, the three loops of `link_statuses`
  against `Cedarx.Packed.linkStatuses`; `link_index_spec` and
  `holds_in_index`, the index of the links (`DESIGN.md` §9.5);
  `any_link_sat_spec`, the search of `any_link_sat` for a satisfied link of
  one effect over the buckets of the request; `is_authorized_run_t` and
  `decide_correct_t`, `is_authorized` and `decide` with links. The hypothesis
  `LinksEnd.LoadLinks kps.links flk` stands for `PolicySet::load` on the
  links, as `LoadProg` does for the main program: the same digest and rows,
  each template's effect and tests, and each block and the forbids program
  related by `LoadProg`. `DESIGN.md` §3.1 states `end_to_end_t`.
  On a compiled policy set of `compilePolicySetEncoded`, `decode_policy_set_correct` also states
  that the decoded links are empty.
- **The compiled schema** (`SchemaCheck.lean`, `SchemaDecode.lean`,
  `CheckedEndToEnd.lean`): `check_request_sound` and `check_entities_sound`
  (the kernel checks imply `checkRequest` and `checkEntities` of the values the
  memory holds, through `check_value_sound`: a node accepts only instances of
  the type it denotes), `decode_schema_correct` (on `encodeSchema`'s output,
  the decoded tables are those of `compileSchema`), `decode_schema_complete` and
  `decode_schema_enc_complete` (on the bytes of `compileSchemaEncoded` for a
  schema with a request environment, and of `encodeSchema` for any schema id
  and a compiled schema whose eid lists are strictly increasing,
  `decode_schema` returns `Ok` with tables related to the compiled schema), and `end_to_end_checked`
  and `end_to_end_checked_decision`. `SchemaComplete.lean` proves the
  converses: `check_value_complete`, `check_request_complete` and
  `check_entities_complete`, from the decoded tables (`KSR ks cs`). Each returns
  `true` when the Lean checker accepts, and no function it calls fails on the
  way. Besides the hypotheses of the soundness theorems they take `OrderR ks cs`
  (`ks.order` is `actionOrder cs.acts`, which `check_request` bisects) and
  `KeysUid ix` (the keys of the index entries with data, and of their ancestor
  runs, are keys of UIDs; `build_index_keys` proves it of `build_index`).
  `check_request_iff` states the two directions together, on canonical inputs
  (`Canonical (.record req.context)`). `check_entities_iff` (`StoreCheck.lean`) states them,
  on canonical inputs (`EsCanonical es`), for `check_entities_closed`, the check of the store
  loaders and of `CompiledSchema::check_entities`: it returns `true` iff
  `checkEntities cs (addActions cs es)` holds (`check_entities_closed_sound`,
  `check_entities_closed_complete`).

| file | content |
|---|---|
| `Basic.lean` | facts about the Aeneas translation that are not about the kernel: `Result` binds and the `?` operator (`bind_eq_ok`, `of_spec`, `ok_of_spec`, the `qsimp`/`rsimp` tactics), `Vec` indexing and `push`, the admissibility lemmas `adm_res` to `adm7` for `fixpoint_induct` |
| `Readers.lean` | the byte readers (`rd_u32_spec`, `rd_u64_spec`), `bytes_eq`, `str_eq`, `uid_eq` |
| `Mem.lean`, `Eq.lean` | the memory model, `MCorr`/`OCorr`, `CellO`; `BExt` (a byte array extended by appending) and the `push*` lemmas; `ref_eq` is Cedar equality on canonical values; `set_has`, `cell_eq`, `contains*` |
| `Rec.lean`, `Store.lean` | byte order = `String` order; `rec_find`; attributes on records and entities; `StoreR`; tags; `in` |
| `Build.lean` | writes to the working arena; `MExt` (every segment extended) preserves `OCorr` and `CellO`; `dedup`; `mkset_` is `Set.make`, `mkrec_` is `Map.make` |
| `Like.lean` | `utf8_at` decodes UTF-8; the greedy `wildcard` is Cedar's `wildcardMatch` |
| `Ip.lean`, `Scalar.lean`, `Unary.lean` | integer, datetime, duration, decimal and IP instructions |
| `Step.lean`, `StepMore.lean` | one `exec_step` against one `InstrSem.exec1`, for every instruction |
| `Loop.lean`, `Run.lean`, `Heights.lean`, `Final.lean` | the run of one expression; `verify` establishes `WfP`; `exec_correct` |
| `HeightsBlk.lean`, `HeightsCompile.lean`, `HeightsAsm.lean`, `HeightsGen.lean`, `HeightsReloc.lean`, `HeightsComplete.lean`, `HeightsVerify.lean`, `HeightsFinal.lean` | the converse of `Heights.lean`: the compiler's programs have consistent heights (`decisionCode_assembled`, `fullCode_assembled`, `decisionCodeOf_assembled`, `fullCodeOf_assembled`), and `verify` accepts them (`verify_complete`, `verify_accepts`) |
| `HeightsArity.lean`, `HeightsArityCode.lean`, `HeightsDischarge.lean` | the hypothesis `CodeAr` of the previous row holds for the code built from a successful typing pass (`typeOfCall_arity`, `arityOk_merge`), so the heights of the programs of `compileProg` need only `typePolicies ps schema = .ok ms` (`decisionProg_heights`, `fullProg_heights`, `templateBlock_heights`, `templateDecisionBlock_heights`, `forbidsProg_heights`) |
| `Fuse.lean` | the superinstructions: `FusedRel`, `Fused3Rel`, `FProgSim`, `fused_sim`, `fused3_sim`, `fuse_spec`, `fuse_var_eq_spec`, `fuse_program_correct`, `LoadProg`, `loadProg_correct` |
| `ProgRun.lean` | the program loop against `ProgSem`: `PHeight`, `prog_step_sim`, `prog_step_fused`, `prog_step_fused3`, `prog_step_setResLit`, `exec_prog_correct`, `resolved_storeR` |
| `DecodeInstr.lean`, `DecodeLits.lean`, `Decode.lean` | the decoder inverts `CedarxSpec/Exec/Wire.lean` |
| `DecodeComplete.lean`, `DecodeProgComplete.lean`, `ArtifactComplete.lean`, `JmpActSorted.lean`, `JmpActSortedOK.lean`, `NoJA.lean`, `JmpActAsm.lean` | the converse: each reader returns `Ok` on the bytes of the encoder (`rd_count_complete`, `rd_str_complete`, `rd_table_complete`, `scan_lits_complete`, `decode_instr_complete`), `decode_program_complete`, and `decode_policy_set_complete` on the bytes of `compilePolicySetEncoded`; the `jmpact` tables of the assembled code are in the order the decoder checks (`sortOK_of_assembled`) |
| `Utf8.lean` | `utf8::utf8_ok` returns `validateUTF8` of its bytes (`utf8_ok_eq`); the decoder of the form of the compiled policy set of it and `utf8_ok_enc` (it accepts the bytes of a `String`) |
| `Pack.lean`, `Index.lean` | the request and store hypotheses from the packers and the index; `dedup_sum_spec` (equal values have equal `valueSum`); `find_hint_spec`, `entity_hint_spec`, `entity_hint_eq` |
| `Authz.lean` | `isAuthorized` and the decision from the result slots; `zero8_spec`, `LoopPost.skip8` |
| `Artifact.lean`, `IndexBuild.lean` | the policy set decoder; the index builder |
| `IndexItems.lean`, `IndexFirst.lean`, `IndexSort.lean`, `IndexDedup.lean`, `IndexClosure.lean`, `IndexFlat.lean` | the index builder is complete in parts: `item_cmp`, `item_hash`, `first_items`, the sorts, `dedup`, `closure` and `flat_keys` return `ok` with the specified results (`item_cmp_total_preorder`, `first_items_spec`, `sort_run_spec`, `dedup_spec`, `closure_complete`, `flat_keys_complete`) |
| `IndexKeyIndex.lean`, `IndexCheck.lean`, `IndexChecks.lean`, `IndexBuildComplete.lean`, `IndexClosureFit.lean`, `IndexAncSum.lean` | the rest of the index builder and its composition: `key_index_spec`, `check_complete`, `check_ents_complete`, `check_ids_complete`, `check_parents_complete`, `ixOK_of_parts`, `build_index_complete`, `build_index_complete_sized` |
| `Overlay.lean`, `OverlayPrep.lean`, `OverlayClose.lean`, `OverlayBuild.lean`, `OverlaySpec.lean` | the overlay's lookups and `prepare_overlay_spec`: validation, closure, layout |
| `OverlayEnd.lean`, `OverlayEndToEnd.lean`, `OverlayChecked.lean`, `OverlayAgree.lean` | `overlaid_storeR`, `end_to_end_overlay`, its checked and `_proto` forms, `overlay_agrees_with_rebuild` |
| `SliceAbs.lean`, `SliceRust.lean`, `SliceLink.lean`, `SliceEnd.lean` | `rewrite_sim`, `compact_sim`, `slice_program_facts`, `slice_run`, `isAuthorized_drop`, `end_to_end_sliced` and its checked and `_t` forms, `slice_matches_sound`, `slice_matches_complete` |
| `EndToEnd.lean` | `end_to_end`, `end_to_end_decision` |
| `SchemaCheck.lean`, `SchemaComplete.lean`, `SchemaDecode.lean`, `CheckedEndToEnd.lean` | the compiled schema, its checks sound (`SchemaCheck`) and complete (`SchemaComplete`), and its decoder; `end_to_end_checked` |
| `ProtoWire.lean`, `ProtoUtf8.lean`, `ProtoName.lean`, `ProtoValue.lean`, `ProtoExpr.lean`, `ProtoRec.lean`, `ProtoValues.lean`, `ProtoEntity.lean`, `ProtoLoad.lean` | the protobuf loader against `Cedarx.Proto.entities` (§7.5); `ProtoExpr.ext_agree` and its converse `ext_complete`, from `CommonProofs` |
| `ProtoStrict.lean`, `ProtoStrictWire.lean`, `ProtoStrictName.lean`, `ProtoStrictUid.lean`, `ProtoStrictValue.lean`, `ProtoStrictExt.lean`, `ProtoStrictExtApp.lean`, `ProtoStrictRec.lean`, `ProtoStrictVal.lean` | a Lean model of the fragment that the value layer of `proto.rs` decodes, and the converse for that layer: wherever the model accepts a range of bytes, `value`, `set_value`, `record_value` and `map_entry` return `Ok` (`val_both_complete`) |
| `cedar-common/verif/CommonProofs/{Strings,Decimal,IpAddr,Duration,Datetime,DatetimeFmt}.lean`, `{Total,IpTotal,DurTotal,DatetimeTotal,Complete}.lean` | the parsers of `cedar-common-kernel` against Cedar's `Decimal.parse`, `IPAddr.ip`, `Duration.parse`, `Datetime.parse`, on `b[o..q]` (`decimal_parse_rel`, `ip_rel`, `duration_parse_rel`, `datetime_parse_rel`), and the converse: each parser returns `ok` on every input in range (`decimal_parse_total`, `ip_total`, `datetime_parse_total`, `duration_parse_total`) and Cedar's value wherever Cedar's parser returns one (`decimal_parse_complete`, `ip_complete`, `datetime_parse_complete`, `duration_parse_complete`) |
| `JmpAct.lean` | `jmpact`, `jmpuid`: the bisection (a smaller stored `fpHi` means a smaller key, `kview_lt_of_fpHi`), the decoder's order check, `stepSim_jmpAct`, `stepSim_jmpUid` |
| `Axioms.lean` | `#guard_msgs` on the axioms of the top-level theorems |

### 7.5 The protobuf loader

The specification of the protobuf format is cedar-spec's own decoder,
`CedarProto`. Its value parser (`Cedar.Spec.Expr.parseField` and the parsers
of the expression kinds) and `Cedar.Spec.Value.exprToValue` are `partial def`s,
hence opaque in the logic, so `spec/CedarxProto/Entities.lean` restates the
decoder with them made total (`Cedarx.Proto.entities`: the `mutual` block
copied, with a bound on the nesting of messages; everything else is
`CedarProto`'s and `Protobuf`'s own definitions). We do not prove that the copies of the two
`partial def`s equal their originals, because Lean generates no equations for the originals.
`cedarx-proto-check` runs both decoders on the
encodings of the fixtures, the tasks, 300 random stores and mutations of
those encodings (`cedarx-integration/tests/proto_spec.rs`), and they agree on all. cedar-policy
writes entities, attributes, tags and ancestors in hash-map order, so the test
sorts them in each encoding before it writes and mutates it; the files and the
counts are the same on every run. The same test checks the loader against the
restatement: on every file the loader accepts (mutations included), the
restatement succeeds and the store is the one `Store::new` builds from the
entities it returns, which `cedarx-proto-check --dump` writes in a format of
its own, so names that are not Cedar syntax are compared too.

For the `Request` message, `spec/CedarxProto/Request.lean` uses `CedarProto`'s own type
`Cedar.Spec.Proto.Request`. Its message instance and `toRequest` are copied with two parameters: the
`Message Expr` that parses the context, and the conversion of an expression to a value
(`requestMsgWith`, `requestOf`, `requestWith`). We prove that `CedarProto`'s decoder of requests is
`requestWith` applied to `CedarProto`'s own instance and `exprToValue`
(`spec/CedarxProto/Agree.lean`: `requestMsgWith_cedarProto`, `requestOf_cedarProto`,
`request_cedarProto`), and `Cedarx.Proto.request` is `requestWith` applied to the total copies
(`request_eq_requestWith`). What remains unproved is the equality of the two copies with their
originals, here and for entities. For entities the types and message instances are copies of
`CedarProto`'s, with no such theorem. `cedarx-proto-check --request` compares the two request
decoders on the encodings of the requests of the fixtures, 300 random requests, thirteen hand-made
messages and mutations; the same test checks that, on every request the loader accepts, the packed
request equals `LoadedRequest::new` on the request the restatement returns, except where the context
holds a set of two or more elements, whose order cedar-policy chooses.

The loaders reject the inputs on which `CedarProto`, cedar-policy (`prost`) and our loaders differ,
so the theorems say nothing of what these inputs decode to. We checked each difference by
reading cedar-policy 4.16 (`src/proto/ast.rs`, `entities.rs`), `prost` 0.14 (`encoding.rs`) and
`CedarProto`, and the first four by a case of `proto_spec.rs`:
a missing principal, action, resource or entity UID (cedar-policy returns an error,
`CedarProto` the default UID, the loaders `Missing`); a singular field that appears twice
(cedar-policy and `CedarProto` merge the two messages, the loaders `Repeated`); a key that appears
twice in a map (`prost` keeps the last entry, `CedarProto`'s `mapOfArray` the first, the loaders
`Duplicate`); a map entry with a field other than the key and the value (`prost` skips it,
`CedarProto` and the loaders reject it, `MapField`); entities with the same UID (cedar-policy refuses
two entities that are not identical, `CedarProto` keeps the first, `build_index` refuses both).
cedar-policy also computes the closure of the ancestors when it decodes entities, and `CedarProto`
and the loaders keep them as given (A3). `CedarProto/Data.lean` says that `mapOfArray` and
`setOfArray` are variants of `Map.make` and `Set.make` that are not proved equal to them; we use them as
`CedarProto` does, and prove the facts we need of them (`Thm/Sort.lean`).

`CedarxProofs.ProtoLoad.load_entities_correct`: if `load_entities` returns the
store segment `bf` and the `KEntities` `fe`, and `build_index fe` returns `Ok`,
then `Cedarx.Proto.entities` decodes the same bytes to entities `es`, and `bf`
and `fe` hold `es` in the sense of `MainCrateStore`, the store hypothesis of
`end_to_end`. `ProtoLoad.end_to_end_proto` (and `end_to_end_proto_decision`)
is `end_to_end` (`end_to_end_decision`) with that hypothesis replaced by
`load_entities` and the decoded entities. `build_index` is needed for one
fact: it rejects two entities with the same UID, and with distinct UIDs
`toEntities` (a `mapOfArray`) keeps every entity. The extension strings are
covered by `ProtoExpr.ExtAgree`: when one of the loader's parsers of the
extension strings (`parse_decimal`, `parse_ip`, `parse_datetime`,
`parse_duration`, which call those of `cedar-common-kernel` on `b[o..q]`)
returns a value, Cedar's Lean parser returns the same value on the same string.
It is proved, `ProtoExpr.ext_agree : ExtAgree`, from `CommonProofs`'
`decimal_parse_rel`, `ip_rel` with `ip_fields_rel`, `datetime_parse_rel` and
`duration_parse_rel`, so `load_entities_correct`, `end_to_end_proto`,
`_decision`, `_t`, `_decision_t`, `end_to_end_proto_checked` and its three
variants, and `end_to_end_overlay_proto` and its variants have no `ExtAgree`
hypothesis.
`end_to_end_proto_checked` (and
`end_to_end_proto_checked_decision`) does the same to `end_to_end_checked`
(`end_to_end_checked_decision`): `load_entities_correct` gives `MainCrateStore`,
and the theorem is `end_to_end_checked` on it, so the `check_request` and
`check_store` hypotheses, the well-formedness of the ancestor sets and
`es.Transitive` are those of `end_to_end_checked` (§7.4), and the conclusion is
on `addActions cs es`. The `_t` variants of both exist.

The proof follows the decoder message by message, each loop of
`kernel/src/proto.rs` against the `CedarProto` parser that reads the same
bytes (`Runs`, `spec/CedarxProto/Thm/`): the wire format (`ProtoWire.lean`),
strings with the UTF-8 check (`ProtoUtf8.lean`, on `Utf8.lean`; the Rust check,
`kernel/src/utf8.rs`, which the decoder of the compiled policy set also uses, is written as
Lean's `ByteArray.validateUTF8`, after a loop over an ASCII prefix), `Name` and
`EntityUid` and the store key of a UID (`ProtoName.lean`), `Literal`
(`ProtoValue.lean`), extension calls (`ProtoExpr.lean`), the sorted insertion
of record fields (`ProtoRec.lean`), `Expr`, `Set`, `Record` and map entries
with `exprToValue` (`ProtoValues.lean`), and `Entity`, `Entities` and
`load_entities` (`ProtoEntity.lean`), and `Request` and `load_request` (`ProtoRequest.lean`). The kernel value of an attribute is
related to the erasure of the Cedar value (`Pack.VR`), and every record in it
has strictly sorted keys, which gives the canonicity that `Pack.EntArgs`
requires.

`load_request` packs the request segment directly: `pack_uid` of the principal, the action and the
resource, then `pack_record_in` of the context, in this order whatever the order of the fields, into
a fresh buffer of segment 1, as `LoadedRequest::repack` does. `ProtoRequest.load_request_correct`: if
`load_request` returns the buffer `rq` and the addresses `vars`, then `Cedarx.Proto.request` decodes
the same bytes to a request `req`, and `rq` and `vars` hold `req` in the sense of `MainCrateRequest`,
the request hypothesis of `end_to_end`. `load_request_canonical` states that the context of `req` is
canonical, and `load_request_exists` both. The `_preq` theorems (`end_to_end_proto_checked_preq`,
`end_to_end_checked_preq`, `end_to_end_many_checked_preq`, and their variants) replace `MainCrateRequestP`
by this loader on the request bytes. `load_request` rejects a missing principal, action or resource, a
repeated field, a repeated context key, and a context expression that is not a value; the first
three are not errors for `CedarProto`.

### 7.6 Not proved

The gaps are listed once, with their size and where the detail is, in
[`GUARANTEES.md`](../GUARANTEES.md). This section has the detail for the VMs.

- The main-crate code named by the `MainCrate*` hypotheses of `end_to_end`:
  the conversion of the main crate's `Value`/`Entity` into kernel arguments,
  and building `Response` from the kernel's result. The differential and
  random tests cover it.
- The main-crate code that `end_to_end`'s docstring states as choices of the
  arguments: `PolicySet::load` (`src/authz.rs`) passes the compiled policy set to
  `decode_policy_set`, checks the kind byte, and keeps `kps.prog` as decoded
  (`from_bytes`) or the result of `fuse_program` (`from_bytes_with`),
  which is the hypothesis `Fuse.LoadProg kps.prog fp`, and moves the effect
  bytes; the store's `Entities` instance forwards to `SortedIndex`, or, when
  the program reads the principal's or the resource's entity and the store has
  at least `HINTED_MIN` = 48 entries, it is `store::Hinted`, whose `entity`
  returns what `SortedIndex::entity_hint` returns and whose other methods
  forward. `entity_hint` returns, for every hint, what `Index.EI`'s `entity`
  returns (`CedarxProofs.Index.entity_hint_eq`), so the table of hints is not
  trusted; trusted is that `Hinted::entity` returns what `entity_hint`
  returned. These are linked to the theorems by the docstrings of
  `end_to_end`, `LoadProg`, `PolicySet::load` and `Hinted`, not by a proof,
  since the main crate is not translated.
- The `cedar` feature (`src/cedar.rs`): cedar-policy's protobuf encoder, whose output
  `cedar::store` and `cedar::request_protobuf` pass to the kernel loaders (G25 of
  `GUARANTEES.md`); the conversions `cedar::request` and `cedar::value`, which read datetimes
  and durations by evaluating them with cedar-policy; and the encoding of the
  `ValidationRequest` that `cedar::compile` passes to `cedarc`. Tested by the
  differential tests.
- The `cedarc` executable. The Lean `cedarc` (`spec/Cli/Cedarc.lean`)
  decodes the `ValidationRequest` with cedar-spec's `CedarProto` and runs
  `compilePolicySetEncoded` or `compileSchemaEncoded` on the policies and schema it
  decodes. The theorems are about those decoded values; that they are the
  policies and schema cedar-policy encoded is trusted, as are the Lean
  compiler and runtime that run `cedarc`. The Rust `cedarc` (`cedarc/src`),
  which the tools run, decodes it with cedar-policy and converts it into the
  kernel's types; that conversion is trusted, and the kernel's bytes, when
  it returns bytes, are proved to be those of the Lean functions (`DESIGN.md` §3, §3.5; the theorems are partial refinements, `CEDARC_RUST.md` §1).
- The schema ids (§4.2): the Lean `cedarc` computes them with `Cli/Sha256.lean`
  (tested on the FIPS 180-4 vectors), the Rust `cedarc`, which the tools run,
  with the `sha2` crate (trusted; `cedarx-integration/tests/cli_diff.rs` compares its
  outputs with the Lean ones on the 55 benchmark cases), and `PolicySet::from_bytes` compares
  them in the main crate. The check only rejects: a wrong id can make a pair
  of the same schema rejected, or a pair of different schemas accepted, as
  every pair would be without the check.
- `Store::from_json`: tested against `cedar::store_direct`, not proved; the store it
  builds is then packed and indexed by the proved kernel code.
- Of the protobuf loader, completeness: that it accepts every encoding the
  decoder accepts is false (§6.4), and is not stated for the encodings
  cedar-policy writes. Its four extension-string parsers are proved complete
  (`ProtoExpr.ext_complete`: if Cedar's parser returns a value on `b[o..q]`, the
  loader's returns `ok (some v)` with the same value). The value layer is proved
  complete against a Lean model of the fragment it decodes (`val_both_complete`,
  `ProtoStrictVal.lean`; the model and its hypotheses are in `GUARANTEES.md` G12 (2)), and so
  are `load_entities` and `load_request` against its extension to entities and requests
  (`load_entities_complete`, `load_request_complete`), for inputs `b` with `10 * b.length ≤ 2^30`
  and `13 * b.length + 32 ≤ 2^30`; the limits `MAX_DEPTH` and `SEG_MAX` of `pack_record_in` follow
  from these bounds (`ProtoPackSize.lean`). Not proved: what the loaders return above them. Trusted: that the copies of the expression
  parser and of `exprToValue` in `Cedarx.Proto` equal `CedarProto`'s, and that the entity
  messages of `Cedarx.Proto` agree with `CedarProto`'s (tested, §7.5); the main-crate code of
  `Store::from_protobuf`
  and `Store::from_loaded` (`src/load.rs`, `src/store.rs`), which passes the
  slice to `load_entities` and its result to `build_index`, and of `LoadedRequest::from_protobuf`
  (`src/request.rs`), which moves the segment and the addresses of `load_request` into the packed
  request. The extension-string parsers it
  calls are proved equal to Cedar's (`ext_agree`, §7.5).
- The main-crate code of the entity overlay (`cedarx/src/overlay.rs`, `pack_added`, and the methods of
  `authz.rs`): the hypothesis `MainCrateOverlay` of `end_to_end_overlay` says it packed the added records
  after the request and wrote their keys, direct parents and record addresses into the `KEntities` it passed
  to `prepare_overlay`. Stated by the docstring, tested against the store that holds all the entities
  (`cedarx-integration/tests/overlay.rs`), not proved. The drop guard that cuts the tail is tested; no theorem depends on it. Not proved either: the completeness
  of `prepare_overlay` and of `check_overlay` (that they accept every input no rule refuses; spurious
  refusal never reaches the VM). Not covered: sets with templates (refused), `MultiSession`, `evaluate`,
  `Memoized`.
- The main-crate code of sliced sets (`cedarx/src/slice.rs`): the facts of [`SLICING_DESIGN.md`](SLICING_DESIGN.md) §7.4 are arguments of the
  theorems. It packs the fixed request that `slice_program` reads, passes the sliced program, the filtered ids and
  effects and the original instruction count as the fuel, and calls `slice_matches` before every run. Tested
  against the unsliced set (`cedarx-integration/tests/slice.rs`), not proved. Not proved either: that pass 1's marking is
  complete (a wrong marking returns `Internal`, never a wrong program), the order of the schema check and the
  slice check. Not covered: the decision kind, filtering of template sets (they load unfiltered),
  `MultiSession`, `reload`, the overlay, `evaluate`.
- Completeness of the decoders, the packers and the index builder. The schema checks are proved
  complete from the decoded tables (§7.4), and `decode_schema` is proved to return `Ok` on the
  bytes `encodeSchema` writes. What is not proved is that the decoded `order` is `actionOrder`
  (the completeness of `check_request` takes it as `OrderR`).
  For `decode_policy_set` we prove that it returns `Ok` on the bytes of `compilePolicySetEncoded`
  (`decode_policy_set_complete`), and, under `CodeAr`, that `verify` accepts the compiler's programs
  (`verify_accepts`, `decisionCode_assembled`, `fullCode_assembled`); `CodeAr` itself is proved from
  the typing pass (`typeOfCall_arity`, `decisionProg_heights`, `fullProg_heights`). The hypotheses
  are a 64-bit platform, strictly increasing section ids in the metadata and an input of at most
  `2^30` bytes (`GUARANTEES.md` §3). We do not prove that the readers of the templates, rows,
  forbids and links sections return `Ok` (`rd_templates`, `rd_rows`, `rd_forbids`, `rd_links`).
  For `build_index` we prove that it returns an index or `Err TooLarge` (`build_index_complete`),
  and that it returns an index when the buffer, the item count and the number of ancestor ids are
  within the `u32` limits (`build_index_complete_sized`, on closed entities). We do not prove that
  the loader produces an input for `build_index` that satisfies the hypotheses of these theorems
  (`ValidOff`, the lengths of `pst` and `tags`). The end-to-end theorems assume a
  successful `build_index`. Out of memory is allowed by every theorem; Verus bounds when it can
  happen (§7.3).
- Fault-freedom without the typing: Lean proves it on well-typed programs and
  conforming inputs (`exec_correct`, where `InstrSem` does not fault); Verus
  proves only that a fault means ill-typed operands, since Rust has no schema
  to state the typing condition.
- The round trip of the compiled policy set in `cedarx-spec`: the Lean theorems are about
  what `compilePolicySet` returns in memory; `cedarc` writes it with
  `Wire.encodePolicySet`, and `cedarx-spec` reads it back with
  `Cli/Decode.lean`, which is not proved. The Rust side starts from the bytes.
  The SHA-256 of the metadata is, in the Lean `cedarc`, `Cli/Sha256.lean`,
  tested against the FIPS 180-4 vectors (`Tests/Artifact.lean`) and not proved;
  in the Rust `cedarc`, which the tools run, the `sha2` crate, trusted and
  compared with the Lean hashes by `cedarx-integration/tests/cli_diff.rs` on the 55 benchmark cases.
- The trusted base of the Rust proofs: Charon and Aeneas, the Aeneas models of
  `Vec` and scalars, the three models in `FunsExternal.lean` (`Vec::truncate`, `Vec::clear`, `Vec::as_slice`), Verus and Z3
  (with `smt.case_split=0`), the `proof!` erasure macro, and the untranslated
  main crate (above).
- The `turbo` configuration (the Cargo feature `turbo` of `cedarx-kernel`, forwarded by
  `cedarx`; off by default). It adds `cedarx/kernel/src/turbo/index.rs`: `words_cmp`,
  `cmp_at`, `find`, `find_hint`, `entity_hint`, `entity` and `anc_find` of the entity index,
  which read each key from two subslices taken once (the kernel's `words_cmp` checks the range
  of every word again), and which the `Entities` instances of the main crate
  (`UncheckedStore`, `Hinted`) call instead of the kernel's when the feature is on. Each has in
  Verus the contract of the kernel function it replaces, a total functional specification
  (`spec_words_cmp`, `spec_cmp_at`, `spec_find`, `spec_find_hint`, `spec_entity_hint`,
  `spec_entity`, `spec_anc_find` in `kernel/src/index.rs`), and both are verified against it, so
  the two return the same value on every input, including out-of-range reads (0) and ranges not
  in their segment (not found). The Lean theorems are about the kernel functions as Aeneas
  translates them. They cover the default build and say nothing about `turbo`: a `turbo`
  function is not reachable from the entry points of `extract.sh`, is not translated, and is
  linked to the Lean theorems only by the Verus contracts. What this trusts, beyond Verus and
  Z3: that `spec_*` states what the kernel function does (the kernel functions are verified
  against the same specification, but the Lean proofs are not stated in terms of it), and the
  main crate calling the `turbo` function with the arguments the kernel one would get.
  The configuration adds no model of the standard library: `turbo/std_models.rs`, where every
  `assume_specification` and `external_body` of the crate would be, contains none. Its
  functions use only indexing, `as_slice`, range slicing and integer operations that Verus
  and vstd support.
- The memos of the `turbo` configuration (`cedarx/kernel/src/turbo/memo.rs`). The kernel reads its
  store through `&self` (`Entities`), so a memo cannot be in the store; `Memo` is a `&mut`
  structure that the caller passes: the main crate keeps one in the `Vm`, and
  `Memoized` (`cedarx/src/store.rs`), an `Entities` instance, holds it as a `&mut` in a `Cell` and calls it. The module is compiled and
  verified with `turbo`; the main crate calls it only with the further feature `turbo-memo`, which
  makes `UncheckedPolicySet` and `UncheckedMultiPolicySet` use `Memoized` on a store of fewer than
  `HINTED_MIN` (48) entities and a set whose runs are expected to hit the memos at least
  `MEMO_MIN_HITS` (1) times (`cedarx/src/memo_gate.rs`), and on a store of 48 to 256 entities for a set without templates whose first 64 runs
  averaged at least 3 slot hits per run (`MemoProbe`: those runs go through the memos and count `Memo::hits`;
  then the set keeps the memos or goes back to `Hinted`). A store of more than 256 entries keeps
  `Hinted`: the kernel resolves the principal and the resource once before the run there
  (`Entities::large`), which costs one comparison per site, the memos would have each site pay a
  slot hit, and the ancestor tests against a literal (the bulk of `large_hierarchy`)
  never reach the memos because their key is in the literal segment. A set expected to hit less keeps the plain store.
  The static estimate does not decide the 48 to 256 range: it counts the sites of the whole
  program, and on those stores a run that executes few of them (a program whose sites expect many hits and measure almost none) loses to the hints, which answer a lookup at a fixed address
  across runs. The counter `hits` is read by the main crate only; no proof depends on it. The estimate is made
  in the main crate only (it is not in `prog::verify`, the load is unchanged and the compiled policy set
  too), once per set, by the first run on a store of fewer than 48 entities (the run is
  counted per instruction): the
  lookups of the principal's and the resource's entity in the program (an attribute, a tag or an
  `in` on the variable), minus the distinct targets (the variable, or the pair of variable and
  literal for an `in` against a literal), averaged over the sections of the action table (`jmpact`)
  when the program has one, and 0 for a set with templates. A hit saves a search on such a
  store, and a run through the memo costs a little more than the plain one when it has no hit
  (`Memo::begin`, taking the `&mut Memo` out of its `Cell` and putting it back on each call, the
  miss), so one hit per run is about the break even. Which path runs only affects speed, since both are proved equal to the same
  specification (`tests/turbo_gate.rs` runs every fixture request both ways and compares).
  `turbo-memo` is a separate feature
  because the memo is not part of the Lean-linked default and costs time on the sets the gate
  sends to it wrongly (`cedarx/README.md`, the `turbo` and `turbo-memo` features). It memoizes three things: the entity of a UID by address (64 slots,
  direct-mapped), the ancestor test of an entity and a UID address (64 slots), and the entity of
  the principal and of the resource (one slot each, filled by the first lookup of the run; the
  kernel looks them up before the run only on a store of more than 256 entries). The first 3 lookups of the entity kind and of the ancestor kind in a run go to the
  search without a slot, so that a run with one policy does not pay for misses; the lookups after those are in
  `entity_table` and `anc_table`, out of line (same contracts), so that the first lookups do not save the registers of
  the table code. What is proved
  (`Memo::entity`, `Memo::is_ancestor`, `Memo::begin`, `new_memo`): `entity` returns
  `spec_entity` of the key bytes it is given and `is_ancestor` returns `spec_anc_find`, whether
  the answer comes from a slot or from a search, and `wf` is kept: every slot whose epoch is
  the memo's holds the answer of the lookup on the index and on the store and request segments
  (`spec_ent_at`, `spec_anc_at`), and its address is in the store or the request segment;
  every slot has an epoch not after the memo's, and the memo's epoch is not 0; `begin` starts a
  new epoch, so that no slot is valid (`fresh`) and `wf` holds for any index and segments, and on
  the wrap of the 32-bit epoch it empties the tables. A slot never holds an address of the
  literal or the working segment: the working arena is cleared when an error is caught and its
  addresses are reused, and the literals differ from one program to the next, so a lookup of
  such an address always goes to the search (`call_ok`, `memoable`). What this trusts, beyond
  Verus and Z3: the code of `Memoized`, which (a) calls `begin` once per request, (b) passes
  `entity` an address with the segment it addresses (checked by identity of the `Vec`) and
  the key range that `uid_key` returns for it (the documentation of `Entities::entity`), and
  (c) for `is_ancestor`, which gets no address from the kernel, rebuilds the address from the
  segment, found by identity of the `Vec`, and the offset; and (d) takes the `&mut Memo` out of the
  `Cell` for the duration of one call and puts it back (safe code, no borrow flag; a lookup that finds the `Cell` empty
  does the plain search, which returns the same answer). The record-field memo of turbo
  (`rec_find_at` keyed by record, key and hint) is not proved: the kernel has no contract for
  `rec_find_at` (its loops, `bytes_eq`, `bytes_cmp` and `words_eq`), so a memo of it has no
  statement to prove, and the VM's loop (`exec_step`) calls it directly, not through a trait the main
  crate implements, so the main crate cannot use such a memo without a loop of its own.

## 8. Modules

The library `CedarxSpec` (namespace `Cedarx`; `Cedarx.Packed` for the VM, the
store, loading, authorization and the wire format; `Cedarx.InstrSem` and
`Cedarx.ProgSem` for the semantics) imports nothing from `CedarcSpec`.

    CedarxSpec/
      Exec.lean              -- what runs; how to run a compiled policy set
      Exec/                  -- no theorems; imports nothing from Semantics/ or Thm/
        Bytecode.lean        -- Instr, ExtOp, AttrHint, errStatus, Lit, Compiled, CompiledProg (§2)
        Bytes.lean           -- little-endian readers and writers over ByteArray
        Arena.lean           -- the arena, eraseP, encName, Arena.fits (§5.2)
        Store.lean           -- the entity store, Store.ofEntities (§5.3)
        Limits.lean          -- the limits of the format: litMax, instrMax, linkUidsMax (§4.5)
        VM.lean              -- PInstr, equality, copy, litBytes, withinLimits, go, runProgFull,
                             -- runFull (§5.5)
        Load.lean            -- seedLits, toPInstr, toPackedProg (§4.1)
        Authorizer.lean      -- Kind, PProg, PCompiledPolicySet, isAuthorizedP, decideP, decideProg,
                             -- responseOf (§5.7)
        Wire.lean            -- the compiled policy set, version 1, its metadata and sections (§4.2, §4.3)
        SchemaTables.lean    -- the compiled schema's tables, checkRequest, checkEntities (§6.5)
      Semantics/
        InstrSem.lean        -- exec1, run, Evaluates, erase, Equiv, Refines (§3.1)
        ProgSem.lean         -- pstep, pexec, prun (§3.2)
        PackedSem.lean       -- the packed VM in single steps (§3.3)
      Thm.lean
      Thm/
        VM.lean              -- vm_simulates_prog, vm_simulates_isa, executable_eq_semantics (§7.2)
        VM/                  -- Refines, SimFrame, Sim{Scalar,Lits,Sets,Attrs,Ip}, Simulate, ProgSim,
                             -- ValCorr{,Basic,Eq,Copy}, StoreCorr, NameEnc, IpOps, ExtOps,
                             -- ByteLemmas, ArenaWF, ValEq, StoreWF, SeedWF (§7.1)
        Semantics/           -- Steps (stepsTo, CodeAt), Lift (exec1_frame, lift_*)
    CedarxProto/             -- Entities.lean (Cedarx.Proto.entities, §7.5); Thm/ (Wire, Expr, Entity, Sort)
    Cli/CedarxSpec.lean, Cli/Decode.lean   -- cedarx-spec: run a compiled policy set, compare with the spec
    Cli/Sha256.lean          -- SHA-256, for the input hash cedarc writes in the metadata
    Cli/ProtoCheck.lean      -- cedarx-proto-check: CedarxProto against CedarProto

`CedarxSpec/Thm/VM/ArenaWF.lean` (`ValidAt`, the arena invariant that
references point backwards), `StoreWF.lean` and `SeedWF.lean` feed the value
correspondence proofs. `ValEq.lean` (a fuel-free equality on `ValidAt`
references) is not used by any top-level theorem.

    cedarx/
      kernel/src/            -- the kernel (§6.7)
      kernel/verus/verify.sh -- Verus on the kernel (§7.3)
      src/                   -- the main crate: lib.rs (API, §6.3), authz.rs (PolicySet, Session,
                             -- UncheckedPolicySet and UncheckedSession, behind `internals`), program.rs, vm.rs, request.rs, store.rs,
                             -- load.rs (JSON, §6.4), value.rs, arena.rs, schema.rs (§6.5), wire.rs,
                             -- cedar.rs (feature cedar)
      verif/                 -- the Aeneas translation (CedarxKernel/) and its proofs (CedarxProofs/, §7.4);
                             -- scripts/extract.sh regenerates the translation
      tests/, examples/, scripts/   -- DESIGN.md §5, §6

## 9. Alternatives not taken

None of the items here is in the code. The reason is given with each.

### 9.1 Interpreter techniques

The usual techniques for bytecode interpreters, and what each would take here. The
profiles of the Rust VM (§6.7, `cedarx/scripts/prof.py`) put most of the samples of the large cases
in the handlers (`ref_eq`, `rec_find_at`, the `getatr` arm) and a small share in the
dispatch (`let op = &p.ops[pc]` and the jump).

| technique | idea | here |
|---|---|---|
| Threaded code, replicated dispatch (Ertl and Gregg, [indirect branch prediction](https://www.eecg.utoronto.ca/~steffan/carg/readings/optimizing-indirect-branch-prediction.pdf)) | one indirect jump at the end of each handler, so that the branch predictor sees the history of each instruction | Not used. Rust has no computed `goto`. With tail calls (`become`) each handler saves and restores callee-saved registers. A single `match` in `exec_prog` is predicted well by the CPUs the benchmarks ran on. |
| Superinstructions (Ertl and Gregg, [Gregg and Ertl on superinstructions](http://www.euroforth.org/ef02/gregg02.pdf)) | one instruction for a frequent sequence | Used, at load time (§6.8). The gain comes from the handler knowing the operand of the first instruction, with the helpers inlined, more than from the dispatches removed. |
| Register VM (Shi, Gregg, Beatty and Ertl, [stack versus registers](https://www.usenix.org/legacy/publications/library/proceedings/vee05/full_papers/p153-yunhe.pdf)) | operands name slots, so loads and moves disappear | Not used. It needs a new instruction set and a new compiler back end. The stack is short, so the cells that move are `ldvar_`, `pshint` and `pshref`, which a register operand would fold into their user. The gain is bounded by what the superinstructions already remove. |
| Stack caching (Ertl; the [2024 comparison with a JIT](https://www.complang.tuwien.ac.at/papers/ertl24-interpreter-speed.pdf)) | keep the top cells of the stack in registers | Not used. The cells are in a `Vec<Cell>` that every handler reads and writes, and the loop is verified in that form (`CedarxProofs/Run.lean`). |
| Quickening and inline caches (Brunthaler, [inline caching meets quickening](https://publications.sba-research.org/publications/ecoop10.pdf), [staged interpreter optimization](https://arxiv.org/pdf/1310.2300)) | rewrite an instruction after its first run to a specialized one, and cache the lookup it did | The `getatr` guess is a quickening done by the compiler, from the types. The table of hints of §6.9 is an inline cache of entity lookups, kept outside the dispatch loop. The kernel cannot rewrite `p.ops`, which is `&Program`. |
| Smaller instructions | `Op` is 40 bytes (a `Vec<u8>` per attribute name) | Kept. The time per instruction of `large_context` does not grow with the program size, so execution is not limited by the instruction fetch; the size matters for cold starts only. The two ways of taking the names out of `Op` are in §9.2. |

### 9.2 Attribute names read by offset

The decoder of the compiled policy set allocates one `Vec<u8>` per attribute name of an instruction. Reading
names by offset would remove the allocations and make `Op` 32 bytes instead of 40, with no
change of the format. Two forms are possible and neither is in the code:

- The names appended to the literal segment, as the `mkrec_` keys are. This form is proved,
  but it moves the limit: the literal segment of the Rust VM would then hold the names,
  so it would reject a program whose arena and keys fit in `2^30` bytes and whose names do
  not, which `Exec/Limits.lean` says every runtime accepts (`cedarx-integration/tests/format.rs`,
  `decoders_measure_the_same`, fails). Keeping it needs the names in `litBytes` of the spec.
- The names in a segment of their own (`Program.names`), passed to `op_get_attr`. It
  shortens the load and executes fewer instructions, but the full programs of the templated
  case (`tax_preparer`) run slower in the A/B comparison, and the loop
  of `exec_prog` is sensitive to code placement (§6.7). It is not proved.

### 9.3 Batched authorization

The setting is that of `DESIGN.md` §6.1: the policies and the entities are loaded once and
N requests follow. Two alternatives are rejected.

- **Compile the program to machine code for the batch.** Copy-and-patch
  ([Xu and Kjolstad](https://arxiv.org/pdf/2011.13127)) is the cheapest form to build.
  Three things make it a poor choice here. The dispatch is a small share of the samples
  (§9.1), so the removable share is small compared with the handlers (record searches,
  string compares, entity searches), which the stencils would still call. It needs
  executable memory and `unsafe`, so it would sit outside the verified kernel, and its
  output would have to be trusted or checked by running it against the kernel. And it
  must keep the semantics of the faults, the handler and the fuel of `run_prog`. A
  closure-compiled form of the program removes the same decode and dispatch in safe Rust,
  but is again outside the proofs unless the closures are generated from the verified
  `exec_step` arms.
- **Cache the response of a repeated request.** The response is a function of the packed
  request, the store and the program, so a caller can return a stored response with no
  change to the kernel. It needs no support from cedarx, so cedarx does not provide it.

The lookups shared across the requests of a batch are built: the table of hints of §6.9
lives in `Vm`, which a `Session` keeps between requests, and is not cleared between runs. The
index of the policies by principal and resource is `jmpuid` (§4.4,
`COMPILER_DESIGN.md` §6.1).

### 9.4 The format

Two changes to the format are not made:

- *The superinstructions in the format*, so that `from_bytes` gets them without the cost of
  `fuse_program`. Each would need its semantics in `InstrSem`, the Lean VM and its proofs,
  and the compiler's proofs, and the format would fix the set of pairs, which §6.8 chose
  from the runs of one VM. As rewrites at load they are a detail of the Rust VM.
- *Variable-length integers.* `pshint` takes 9 bytes, and the jumps, the slots and `dupcel`
  have `u32` operands. A LEB128 encoding would make the compiled policy sets smaller and make each
  reader branch on every field, and the proof of each reader would be over a loop. The
  inline attribute names are the larger part of the size, so the gain is small.

Properties of the format against common practice for binary formats:

| property | here |
|---|---|
| magic number, version first | `CEPA`/`CESC`, then the version |
| a decoder reads older versions; versions only add | §4.3 |
| optional data skipped, with a must-understand bit | sections |
| one encoding per field | §4.3; tested on mutants against the Lean decoder (`cedarx-integration/tests/format.rs`) |
| two implementations of the decoder that agree | every compiled policy set the Rust decoder accepts, the Lean decoder decodes to the same bytes (`cedarx-integration/tests/format.rs`); not proved, and the Lean decoder accepts more |
| unknown opcodes and tags rejected at load | yes |
| counts checked against the bytes left before allocating | `rd_count` |
| fixed-width little-endian fields | yes |
| the program verified at load (jumps, heights, literals) | `verify`, `scan_lits` |
| the decoder proved | no panic on any input (Verus); on the encoder's output, what it returns is what was encoded (`decode_policy_set_correct`) |
| a checksum or signature of the compiled policy set | none. Integrity is left to the caller ([`GUARANTEES.md`](../GUARANTEES.md) G13); a section can carry one |
| the binding to what the compiled policy set depends on | the schema id |
| stated limits that every runtime accepts | §4.5; the Lean VM and both decoders enforce them, and `cedarc` does not write a compiled policy set beyond them |
| the opcode table in one place | §4.4 |
| completeness of the decoder: it accepts what the encoder writes | proved for the bytes of `compilePolicySetEncoded` (`decode_policy_set_complete`); not proved for a compiled policy set with templates ([`GUARANTEES.md`](../GUARANTEES.md) G12) |
| the hash algorithm named | not named: SHA-256 is fixed by the version. Another hash can be added as a section without a new version |
