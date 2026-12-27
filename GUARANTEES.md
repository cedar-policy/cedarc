# Guarantees and gaps

This document states the formal guarantees of the repository: what the theorems establish about
each entry point, under which hypotheses, and what is not proved. It is the single list of the
known gaps. Bracketed labels such as [AUTHZ] refer to §7, which names each theorem and the file
that states it. The statements themselves are in [`docs/DESIGN.md`](docs/DESIGN.md) §3, and the
detail of each gap is in the document named in the last column of the tables of §4.

## 1. Proven guarantees

We use the terms *conform*, *canonical*, *closed*, *checked path*, *kernel* and *main crate* as
[`docs/DESIGN.md`](docs/DESIGN.md#15-definitions) §1.5 defines them. We say that a schema is
*non-vacuous* if it has at least one request environment, that is, some action of the schema
applies to some principal type and some resource type (`Cedarc.Schema.NonVacuous`,
`CedarcSpec/Exec/SchemaCheck.lean`). Both compilers reject every other schema (§5), since no
request conforms to it.

**Compiler.** Let `s` be a well-formed, non-vacuous schema and `ps` a policy set. If
cedar-spec's validator accepts `ps` for `s`, the Lean compiler accepts it [COMPILES]. On every
request and every set of entities that conform to `s` and are canonical, the program of the Lean
compiler, run by the Lean VM, returns the response of the Cedar Lean specification's
`isAuthorized` (full program) or its decision (decision program), or runs out of memory [AUTHZ].
The Rust compiler `cedarc` is sound with respect to the Lean one: whenever its kernel returns
bytes, they are the bytes of the Lean function of the same mode [RUST-CEDARC]. It is also
complete with respect to the Lean one, for every mode, under the hypotheses of A7 [RUST-TOTAL],
[TRUSTED-CESC]. In particular, for every policy set that the validator accepts for a
well-formed, non-vacuous schema, for every hash that returns 32 bytes and every metadata with a
hash and a schema id of 32 bytes and no critical section, within the limits of §5 and the size
bounds of G24, the Rust compiler returns bytes, and they are the bytes of the Lean compiler
(`rust_cedarc_accepted_complete`, A7 (4)).

**Runtime.** Let the bytes of a compiled policy set be written by the Lean compiler for `s`, and
let them be loaded by cedarx with the compiled schema `cs` of `s`. Under the assumptions of §2,
on every request and every store of entities `es` that pass the checks of the compiled schema,
the cedarx kernel returns Cedar's response, or the decision, or fails with `OutOfMemory`, for
both load paths [E2E], [E2E-CHECKED]. On the checked path the response is Cedar's on
`addActions cs es`: the entities `es` with the ancestors of each action entity closed over the
schema's action hierarchy, and with every schema action that `es` lacks added. So the store need
not hold the schema's action entities, and two stores that differ only in the action entities
they hold give the same response [ACTIONS]. The theorems of the checked path do not assume that
the inputs are canonical: they prove that canonical Cedar inputs related to the packed ones exist
[E2E-PACKED]. When the request or the entities are given as protobuf bytes, the theorems start
from those bytes [E2E-PROTO], [LOAD-REQ].

**Compiler and runtime together.** We prove that the output of the Rust `cedarc`, run by the
cedarx kernel, computes Cedar's response [E2E-CEDARC]: `cedarc_cedarx_end_to_end` (static
policies, full program), `cedarc_cedarx_end_to_end_decision` (static policies, decision
program), and `cedarc_cedarx_end_to_end_t` and `cedarc_cedarx_end_to_end_decision_t` (templates
and links), in the package `verif/`. Their hypotheses are: the Rust inputs of `cedarc` are related
to those of the Lean `cedarc` (`hinput`, G16); the platform has 64-bit words (`hplat`, A4); the
Rust `cedarc` returns the compiled policy set `r` (`RustCompilePolicySet`) and the compiled schema
`rs` (`RustCompileSchema`); for static policies, the metadata has no section; for templates, the
decoding of `r` (`hdec`); the hypotheses on the main crate of cedarx (A5); canonical inputs (A2);
and closed, well-formed ancestor sets (A3). The conclusion: the cedarx kernel decodes `rs` and
`r`, and on every request and store that pass the checks, `is_authorized` returns Cedar's
response on `addActions cs es`, and `decide` Cedar's decision, or the kernel fails with
`OutOfMemory`. The theorems hold for every hash `H`, and need no hypothesis that the schema is
non-vacuous, since `RustCompileSchema` implies it.

The four theorems with the suffix `_complete` drop the hypotheses that the Rust `cedarc` returns
`r` and `rs`, and `hdec`: for every policy set and schema that satisfy the hypotheses of
`rust_cedarc_accepted_complete` and `rust_cedarc_schema_complete` (A7 (1) and (4)), except the
bound on the number of environments, which follows from `cedarcCompileMeas ≤ Usize.max`, and with
metadata with no section (`hsec`), the Rust `cedarc` returns `rs` and `r` and the conclusion above holds.
Their corollaries with the suffix `_complete_i` bound measures of the input only
(`cedarcCompileMeasB ≤ Usize.max`, `cedarcWireMeasP ≤ 2^30`, `56 + 2 * schemaSize sch ≤ 2^32 - 1`).

**Symbolic VM.** On every concrete input consistent with a partial one, the guard of some leaf of the
symbolic run holds, and every leaf whose guard holds has the outcome of the program [SYM].

**Axioms and trusted constructs.** The axioms of the top-level theorems are checked on every Lean
build (the `Axioms.lean` files) and are `propext`, `Classical.choice` and `Quot.sound` only. The
Lean packages contain no `sorry`, `admit`, `native_decide`, `bv_decide` or `axiom`
(`scripts/check_no_sorry.sh`). The four Rust kernels (`cedar-common-kernel`, `cedarx-kernel`,
`cedarz-kernel` and `cedarc-kernel`) contain no `external_body`, `assume_specification` or
`assume`. The statement of each guarantee of §7, and every definition that it reaches, is
fingerprinted in [`guarantees/`](guarantees/README.md); CI fails when the meaning of one changes.

## 2. Caller assumptions

The theorems take the following hypotheses. Each is defined here once; §3 and §4 refer to them by
number.

**A1, conformance.** The request and the entities conform to the schema for which the policies
were compiled ([`docs/DESIGN.md` Definition 9](docs/DESIGN.md#def-conform)). On the checked path
(`PolicySet`, `Store`, `Session`) the kernel's `check_request` and the closed check of
`check_store` replace this hypothesis. On canonical inputs `check_request` accepts exactly the
requests that Cedar's `validateRequest` accepts, and the closed check accepts the store of `es`
exactly when Cedar's `entitiesMatchEnvironment` accepts `addActions cs es` [CHECK-IFF],
[ACTIONS]. The unchecked types behind the `internals` feature take A1 as a hypothesis.

**A2, canonical inputs.** The sets and maps of the context, of the attributes, of the tags and of
the entity map are sorted and duplicate-free (`InputsCanonical`;
[`docs/DESIGN.md` Definition 10](docs/DESIGN.md#def-canonical)). The theorems of the checked entry
points [E2E-PACKED], [E2E-PROTO] do not take A2. In its place they take `PW`, that the strings,
field names and ids of the packed values are UTF-8, the type bytes of an entity UID encode a
`Name`, and the fields of an IP address are in range, together with A3 stated of the packed
store (`htr`) and A4; `PW` is a property of the main-crate
conversion, which we do not prove. The order of the packed values follows from the packer
returning `Ok` [PACK-EXISTS]. Entities and a request decoded from protobuf bytes are canonical
whenever the loader accepts them [LOAD-CANON], so the theorems that start from protobuf bytes
take no `PW` for those inputs. A2 remains a hypothesis of the unchecked theorems [E2E] (their
hypothesis `hwf` concerns one given Cedar request), of the composed theorems [E2E-CEDARC], of the
overlay and sliced theorems [OVERLAY], [SLICE], and of the theorems of cedarz [SYM-RUST], whose
concrete inputs have no packed counterpart.

**A3, closed ancestors.** The ancestor set of each entity contains the ancestors of its ancestors
(`es.Transitive`; [`docs/DESIGN.md` Definition 11](docs/DESIGN.md#def-closed)). A3 is a hypothesis
of every end-to-end theorem of cedarx, on the checked path as well, which also takes well-formed
ancestor sets (`d.ancestors.WellFormed`). The store loaders compute the closure (`build_index`),
but we prove nothing about entities whose ancestor sets are not closed [INDEX-SEM]. The theorems
of cedarz have no closedness hypothesis.

**A4, 64-bit targets.** The theorems assume `numBits = 64`. The four kernel crates do not compile
when `target_pointer_width` is not 64 (`compile_error!` in each `kernel/src/lib.rs`). The cargo
feature `unverified-32bit` removes the check for the wasm32 crates `cedarx/wasm` and
`cedarc/wasm`; no theorem covers those builds.

**A5, main-crate code.** The theorems take the work of the main crates around the kernel calls as
hypotheses: `MainCrateRequest`, `MainCrateStore`, `LoadProg`, `LoadLinks`, `LoadIndex`,
`MainCrateOverlay`, `MainCrateSliceRequest` and `LoadSliceProg`. The code behind them
(`cedarx/src`) is tested and not translated. `MainCrateStore` states that `Store::new` converted
the main crate's `Entity` and `Value`, which are public types of the main crate, into the inputs
of the kernel packers. `Store::from_protobuf` and, with the `cedar` feature, `Store::from_cedar`
have no `MainCrateStore`: the latter encodes cedar-policy's `Entities` with `Protobuf::encode`,
which is trusted instead (G25). For a request given as protobuf bytes, `MainCrateRequest` is
proved of the request that `proto::load_request` packs [LOAD-REQ]. `cedar::request`,
`cedar::value` and `cedar::entity` are conversions that no theorem covers.

**A6, matching compiled policy set and schema.** The compiled policy set and the `.cesc` come
from the same schema. The loaders check that the schema id in the header of the compiled policy
set is equal to the schema id in the header of the `.cesc`; C2 states what this check does not
cover.

**A7, completeness of the Rust compiler.** We say that the Rust compiler is *complete* for a mode
of `cedarc` if, whenever the Lean function of the mode returns bytes, the kernel returns the same
bytes. We prove it for every mode, on Rust inputs related to Lean ones and, where a hash is
computed, for every hash `H` that returns 32 bytes (`HashOut32`):
1. `cedarc --schema` and `--out-schema`: `rust_cedarc_schema_total`. For every well-formed,
   non-vacuous schema within the nesting limit and the size limit of §5, with at most `Usize.max`
   environments, the Rust `cedarc --schema` returns bytes (`rust_cedarc_schema_complete`;
   `rust_cedarc_schema_complete_s` bounds the size of the input schema instead).
2. `cedarc relink`: `compile_relink_total`, under the bound `hdisz` of §3.
3. The typing pass `type_policies`: `type_policies_total` and `type_policies_complete`
   [TYPING-TOTAL], under `typingMeas ps s ≤ Usize.max`.
4. `cedarc --policies <file> --schema <file>`, `--full` and `--decision`:
   `rust_cedarc_policy_set_encoded_complete`, when the combined measure `cedarcMeas` of the Lean
   inputs is at most `Usize.max`. For a well-formed, non-vacuous schema, static policies that
   validate, templates with a slot and a valid link (`hasSlot`, `hasValidLink`) within the limit
   on slot candidates, linked policies that validate, metadata with a hash and a schema id of 32
   bytes and no critical section, `cedarcCompileMeas ≤ Usize.max` and
   `cedarcFormatMeas ≤ 2^30`, both compilers return bytes and the Rust bytes hold the Lean ones
   (`rust_cedarc_accepted_complete`). The `_i` forms bound `cedarcCompileMeasB` and
   `cedarcWireMeasP` instead.
5. `cedarc --policies <file> --trusted-cesc <file.cesc>`: `decompile_schema` returns a schema
   wherever `decompileSchema` does (`rust_cedarc_decompile_complete`), and
   `rust_cedarc_policy_set_encoded_c_complete` and `rust_cedarc_accepted_c_complete` state item 4
   with the measures on the decompiled schema.

The hypotheses are of four kinds: the relation of the Rust inputs to the Lean ones, which the
main crate of `cedarc` establishes (G16); the 32-byte hash; the limits of §5, which both
compilers check; and the size bounds of G24, which no compiler checks. Where one fails, the Rust
compiler may reject an input that the Lean compiler compiles; it never writes other bytes
[RUST-CEDARC].

Three further conditions are not hypotheses of any theorem. The caller has to ensure them.

**C1, `.cepa` integrity.** The metadata hash is the hash of the input of the compiler, not of the
compiled policy set. The decoder verifies the structure of the programs, but a flipped `pshint`
operand, or a jump target of equal stack height, decodes, verifies and changes decisions.
Compiled policy sets should be loaded from a trusted source, signed, or given a checksum section.

**C2, `.cesc` provenance.** The compiled schema is assumed to come from `cedarc`
(`FromCompileSchema`). The runtime compares the schema ids of the compiled policy set and of the
`.cesc` (A6), which detects files compiled from different schemas, but it does not check the
tables of the `.cesc` against its schema id. Tables that are not those of a well-formed schema
can change decisions. Making sure that the `.cesc` and the compiled policy set are the files that
`cedarc` wrote is the caller's responsibility. The same holds for `cedarc --trusted-cesc`, which
types the policies from a `.cesc` instead of the Cedar schema.

**C3, choice of validator.** [COMPILES] concerns cedar-spec's `validate` and the Lean compiler's
`compilePolicySet`. For templates and links, cedar-policy 4.16 and `validatePolicy` disagree in
both directions. On the 260 links of `cedarx-integration/tests/templates.rs`, `validatePolicy`
accepts 121; 2 links that it rejects are accepted by cedar-policy, and 107 links that it accepts
belong to templates that cedar-policy rejects. `cedarc` follows `validatePolicy`, that is, the
definition for static policies applied to the linked policy.

## 3. Entry points and their theorems

We say that an entry point is *proved* if a theorem states its behavior from the input bytes under
the assumptions listed, *tested* if no theorem covers it and the differential tests check it, and
*experimental* if the API may change and the coverage is partial. We say that a function is
*complete* for a class of inputs if a theorem states that it returns `Ok` on every input of the
class.

### cedarx (`cedarx/src`)

| entry point | theorems | assumptions | status |
|---|---|---|---|
| `CompiledSchema::from_bytes` | [SCHEMA-DEC], [CHECK-IFF]; complete on the bytes of `compileSchemaEncoded` and of `encodeSchema` [SCHEMA-COMPLETE] | A6, C2 | proved |
| `PolicySet::from_bytes`, `from_vec`, `from_bytes_with`, `from_vec_with` | [E2E] (first conjunct), [FUSE]; on the output of the Rust `cedarc`, [E2E-CEDARC]; `prog::verify` accepts the compiler's output [HEIGHTS]; complete on the bytes of `compilePolicySetEncoded` and of `compilePolicySetEncodedT` [DECODE-COMPLETE], and the decoded set is the compiled one [ROUNDTRIP] | A5 | proved; complete within `2^30` bytes (G12) |
| `PolicySet::reload`, `reload_with` | the code path of the loaders | A5 | tested |
| `Store::new`, `Store::from_protobuf` | [E2E-PACKED], [E2E-PROTO]; [INDEX-PARTS], [INDEX-COMPLETE]; [PROTO-COMPLETE] | A3, A5 | proved; complete for inputs `b` with `10 * b.length ≤ 2^30` (G12) |
| `Store::from_cedar` (feature `cedar`) | the theorems of `Store::from_protobuf`, on the bytes of `Protobuf::encode` | A3, G25 | proved from the encoded bytes; the encoder is tested |
| `Store::from_json` | the checks: [E2E-PACKED]; the JSON parser: none | A3 | JSON parsing tested |
| `Session::is_authorized`, `Session::decide` | [E2E-PACKED]; on the output of the Rust `cedarc`, [E2E-CEDARC] | A3, A5, A6 | proved |
| `Session::is_authorized_protobuf`, `is_authorized_protobuf_into`, `decide_protobuf` | [E2E-PROTO], [LOAD-REQ]; complete for inputs `b` with `13 * b.length + 32 ≤ 2^30` [PROTO-COMPLETE] | A3, A5, A6 | proved from the protobuf bytes of the request; the overlay variants have no protobuf form |
| `PolicySet::metadata`, `policies`, `get(i)`, `templates`, `links`, `Response::determining_ids`, `erroring_ids` | the ids are `kps.ids` of [DECODE] | A5 | tested |
| `MultiPolicySet`, `MultiSession` | [MANY] | one schema for every part | proved; full programs only |
| `*_with_entities` (feature `overlay`) | [OVERLAY] | A5 (`MainCrateOverlay`) | experimental |
| `SlicedPolicySet`, `SlicedSession`, `SlicedDecisionSet` (feature `slicing`) | [SLICE] | A5 (`MainCrateSliceRequest`) | experimental |
| `IpNet::parse`, the extension parsers | [EXT] | `o ≤ q ≤ b.length` for completeness and totality | proved in both directions |
| packing of `Value`, `Request`, `Entity` | [PACK-COMPLETE] | A2 (of the value) | the kernel packers are proved; the conversion into their input is main-crate code, tested |

`Session::evaluate` does not exist; `evaluate` exists on `UncheckedPolicySet` and
`UncheckedSession` (behind `internals`), and no theorem covers it. On the checked path the
theorems allow `OutOfMemory` only; `AuthzError::Vm(Fault)` is possible only on the unchecked
path, and `VmFailure::OutOfFuel` only from the fuel-bounded `run_prog`, which no entry point of
the table calls. The checks of a store and of a request return a boolean [CHECK-IFF]; when one
rejects, cedarx runs the kernel's checks again on the parts of the input to name the part that
fails in the `SchemaError`. This naming is tested, not proved, as is the choice of the error of an
overlay on a checked store (`checked_error`, `cedarx/src/overlay.rs`), which only replaces one
error of `prepare_overlay` by another or rejects an added entity that is a schema action. In the
experimental APIs, the sliced decision kind with `Memoized`, `MultiSession`, `reload` and
`evaluate` are not covered.

### cedarc (`cedarc`, `spec/Cli/Cedarc.lean`)

| entry point | theorems | assumptions | status |
|---|---|---|---|
| `cedarc --policies <file> --schema <file>`, full or decision program | [RUST-CEDARC], [AUTHZ] through `compilePolicySetEncodedH`; run by cedarx, [E2E-CEDARC]; the run semantics do not read the links digest [DIGEST]; the optimization passes [STEPS]; totality of functions below `compilePolicySetEncodedH` [TOTAL-PARTS]; totality and completeness of its typing pass [TYPING-TOTAL] | A7 | proved after the conversion of the inputs; complete under the hypotheses of A7 (4) [RUST-TOTAL], [E2E-CEDARC] |
| `cedarc --schema <file> <output.cesc>`, and `--out-schema` | [RUST-CEDARC], [RUST-TOTAL]; decoded by cedarx, [E2E-CEDARC] | A7 | proved after the conversion of the schema; complete under the hypotheses of A7 (1) |
| `cedarc relink` | [RUST-CEDARC], [RELINK], [RUST-TOTAL] | A7 | proved for a compiled policy set with templates whose metadata has no section, when every removed id is a link of the compiled policy set and every added link has a fresh id. The converse holds under the bounds below and does not take these conditions |
| `cedarc --policies <file> --trusted-cesc <file.cesc>` | [TRUSTED-CESC] | C2, A7 | proved after the conversion of the policies; complete under the hypotheses of A7 (5) [TRUSTED-CESC] |
| the reading of the files of `cedarc` (`--policies`, `--schema` in Cedar text, JSON or protobuf), `cedarc::compile` | none: the theorems start after `convert.rs` and `parse_*` | none | tested (differential tests on the benchmark cases) |
| the Lean `cedarc`, `cedarx-spec`, `cedarz-spec` executables | [AUTHZ], [SYM] | the protobuf reader, `Cli/Sha256.lean` and `Cli/Decode.lean` are trusted | reference executables |

For `--schema`, `rust_tables_of_fails` states that `tables_of` returns no bytes where `tablesOf`
fails. It does not state that `tables_of` returns `Err` there rather than diverging.

### cedarz (`cedarz`)

| entry point | theorems | status |
|---|---|---|
| `PolicySet::from_bytes` | [DECODE] | proved |
| `PolicySet::full`, `decide` | [SYM-RUST] | conditional on `run_sym` returning leaves, on `InputR`, `ArenaOK` and `IndexSpec`, and, for the concrete inputs on which the leaves are evaluated, on A1 and A2 |
| `PInput` builders | assumed (`InputR`, `ArenaOK`) | not proved; built by `cedarz/src/input.rs` |
| `PInput::set_schema` | `schema_side`, not composed into [SYM-RUST] | the schema id of the `.cesc` is compared with that of the compiled policy set (`SchemaSetError::SchemaMismatch`); the comparison is tested (G22) |
| `leaf_decision`, `run_decision`, `eval`, `pretty` | none | not proved |

### Hypotheses of the completeness and totality theorems

The completeness and totality theorems take the following hypotheses in addition to A1 to A7.
[INDEX-PARTS], [INDEX-COMPLETE], [DECODE-COMPLETE] and [PROTO-COMPLETE] take
`System.Platform.numBits = 64` (A4), since the code adds and pushes in `usize`. [RUST-TOTAL],
[TOTAL-PARTS] and `val_both_complete` state their size bounds against `Usize.max` instead.

| theorems | hypotheses | reason |
|---|---|---|
| `verify_accepts` | the Rust instructions pair with the instructions of the compiler (`OpRel`), and there are fewer than `NO_HEIGHT` = `2^32 - 1` of them | `prog::verify` rejects a program of `2^32 - 1` instructions or more with `Size` |
| `decisionCode_assembled`, `fullCode_assembled`, `decisionCodeOf_assembled`, `fullCodeOf_assembled` | `CodeAr`: every live call of an extension function has as many arguments as its opcode pops, and at least one for `isInRange` | `compileAtL` emits the call whatever its number of arguments, and a wrong number changes the stack height. The typing pass establishes `CodeAr` [ARITY], so `decisionProg_heights`, `fullProg_heights`, `templateBlock_heights`, `templateDecisionBlock_heights` and `forbidsProg_heights` take the success of `typePolicies` (or of `mergedIn` for a template block) instead |
| `decode_program_complete` | A4; the program is `encodeProgram` of a compiled program `c`; every literal instruction of `c` names a literal of its kind (`LitKind`); `c` has consistent heights (`Closed`, `Hw`); the sorted-table condition for each `jmpact` of `c`, assumed only when the literal bytes number at most `2^30`; the input has at most `2^30` bytes | the kernel returns `LitsTooLarge` when the arena exceeds `SEG_MAX` = `2^30`. The bound on the input bounds the arena, provides the `usize` room of the loops, and implies the bound of `verify_accepts` |
| `decode_policy_set_complete` | A4; the input `v` holds the bytes of `compilePolicySetEncoded ps schema kind md`; the section ids of `md` are strictly increasing (`Incr 0 md.sections`) | `encodePolicySet` does not check the order of the section ids, and the decoder rejects a section id that is not above the previous one. The literal and height conditions of `decode_program_complete` are proved for the programs of `compilePolicySetEncoded` (`sortOK_of_assembled`, `pathOK_heights`), and the bound of `2^30` bytes on `v` follows from `encodePolicySet` (§5) |
| `decode_policy_set_complete_t` | A4; the input `v` holds the bytes of `compilePolicySetEncodedT inp schema kind md ld`; `Incr 0 md.sections` | as for `decode_policy_set_complete`; the readers of the links section need no further hypothesis |
| `rd_chain_complete` | the chain of attribute names is not empty | `rd_chain` returns `EmptyChain` on zero names. The instruction theorems do not take it, since `hasAttrs` has at least one name |
| `scan_lits_complete`, `decode_instr_complete` | `scan_lits_complete`: A4; the literal bytes are the concatenation of `litBytes` of the literals, at most `2^30` of them. `decode_instr_complete`: A4; `MkRecHyp`; `RefOk`, `TagOk` and `JmpOK` for the instruction; `lits.length + (b'.size - b.size) ≤ Usize.max`; `lits.length + v.length * (5 + v.length) ≤ Usize.max` | these readers are composed by `decode_program_complete`, whose proof discharges these hypotheses |
| `val_both_complete`, `value_complete`, `set_value_complete`, `record_value_complete`, `map_entry_complete` | `4 * b.length + 2 ≤ Usize.max` (`2 * b.length + 2` for the layers that do not call `literal`); `s ≤ e ≤ b.length`; the Lean model of the fragment returns `some`; depth at most 128 | `Vec::push` and `extend_from_slice` fail at `Usize.max` in the Aeneas model. `load_entities` rejects an input of `2^32` bytes or more, and `4 * 2^32 + 2 < 2^64`. The model constrains the form of a message, not its content |
| `uid_key_complete`, `name_into_complete`, `uid_parts_complete` | `key.length + 4 * (e - s) + 2^33 ≤ Usize.max` for the first, `out.length + 2 * (e - s) ≤ Usize.max` for the other two; `s ≤ e ≤ b.length` | an escaped name takes at most twice its bytes. The key buffer of the loader stays below `2^32` bytes by the `TooLarge` checks of `entity` |
| `load_entities_complete` | A4; `entitiesS` accepts `b`; `10 * b.length ≤ 2^30` | the two limits of `pack_record_in`, `MAX_DEPTH` (256) and `SEG_MAX` (`2^30`), follow from the bound (G12) |
| `load_request_complete` | A4; `requestS` accepts `b`; `13 * b.length + 32 ≤ 2^30` | as for `load_entities_complete` |
| `load_entities_build_complete` | the hypotheses of `load_entities_complete`; the entities of the decoded message have pairwise different UIDs | `load_entities` accepts two entities with one UID, and `build_index` rejects them |
| `build_index_complete` | A4; `KRel fe es ds addrs us`; `us.Nodup`; `ValidOff fe.buf fe.off (fe.off.length - 1)`; `fe.pst.length = fe.attrs.length + 1`; `fe.tags.length = fe.attrs.length` | an input that violates one of these is rejected (`DuplicateEntity`, `ShortKey`, `Invalid`), and `KRel` does not exclude it. The conclusion is `Ok ix`, or `Err TooLarge` with at least `2^32 - 2` items, a buffer over `2^32 - 1` bytes, or `¬ ClosureFits fe` |
| `build_index_complete_sized` | the hypotheses of `build_index_complete`; `es.Transitive`; `fe.off.length - 1 < 2^32 - 2`; `fe.buf.length ≤ 2^32 - 1`; at most `2^32 - 1` ancestors in all (`hsum`) | these exclude the three sources of `TooLarge`, and `build_index` returns `ok (.Ok ix)` |
| `key_index_spec` | A4; `KeysOK ks`; `ent.length = rep.length`; `tags.length = attrs.length`; every entry of `rep` is below `ni ks`; `rep.length < 2^32 - 1`; `attrs.length < 2^32` | the conclusion is an index that satisfies `KIOut`, or `TooLarge` only if the key size exceeds `2^32 - 1`. The length bounds keep the `u32` and `usize` additions in range |
| `check_complete` | `IxOK ix` | `SortedIndex.check` returns true on an index that satisfies `IxOK` |
| `check_ents_complete` | `IxOK ix`; `ent.length = N ix`; `tags.length = attrs.length`; `attrs.length + 1 < 2^32`; `EntRow ix ent ks attrs tags j` for each `j < N ix` | `EntRow` states that a row of the entity table passes the test of `check_ents`. `build_index_complete` discharges these hypotheses from the construction of the index |
| `check_parents_complete` | `IxOK ix`; `pst.length = ne + 1`; `ne + 1 < 2^32`; every `item_id` entry is below `N ix`; `ParRowC ix ks item_id (item_id k) t` for each `k < ne` and each `t` in the range of `pst` for `k` | `ParRowC` is `ParRow` together with the condition that the key of item `t` lies in the key buffer. `build_index_complete` discharges these hypotheses |
| `item_cmp_total_preorder`, `item_cmp_check`, `item_hash_spec`, `first_items_spec`, `dedup_spec` | `KeysOK`: the items lie in the buffer, have at least 8 bytes, and their fingerprints are stored. `item_cmp_check` also takes an index that satisfies `IxOK`; `dedup_spec` takes the first-occurrence table of `first_items` (`IsFirst`), `ne ≤ ni`, and pairwise distinct entity keys (`hdist`) | `flat_keys_complete` establishes `KeysOK`. Two entities with one key are the rejection `DuplicateEntity` |
| `flat_keys_complete` | the offsets are valid (`ValidOff`) and fewer than `2^32 - 2`, and the buffer has at most `2^32 - 1` bytes | the `u32` fields of the index |
| `closure_complete` | `ent.length < 2^32 - 1`; `ne + 1 < 2^32` | these hold when `flat_keys` succeeds. The conclusion is `Ok`, or `Err TooLarge` only if some state of the loop holds more than `u32::MAX` ancestor ids (`CBig`) |
| `decimal_parse_complete`, `ip_complete`, `datetime_parse_complete`, `duration_parse_complete`, `*_total`, `ext_complete` | `o ≤ q ≤ b.length` | the `requires` clauses of the kernel parsers; `&b[o..q]` fails outside the range. There is no hypothesis on the string |
| `rust_cedarc_schema_total` | `s'.environments.length ≤ Usize.max` for the Lean schema `s'` | `schema_wf` builds the list of environments in a `Vec`, whose length does not appear in the output; the other vectors are bounded by the limit of `2^32 - 1` bytes of `encodeSchema` (§5) |
| `rust_cedarc_schema_complete`, `rust_cedarc_schema_complete_s`, `rust_cedarc_policy_set_encoded_complete`, `rust_cedarc_accepted_complete`, `rust_cedarc_decompile_complete`, their `_c` and `_i` forms, and the `_complete` and `_complete_i` theorems of [E2E-CEDARC] | stated per entry point in A7 and in §1 | the compilers check the limits of §5; G24 lists the hypotheses that no compiler checks |
| `rust_tables_of_total` | `t'.size ≤ Usize.max` for the bytes `t'` of `tablesOf` | a `Vec<u8>` has at most `usize::MAX` bytes, and `tablesOf` has no size check |
| `compile_relink_total` | `hdisz`: the digest input `di` of `relinkStage1` has `di.size ≤ Usize.max` | the digest input repeats the id of a template once per row that uses it, so the size of the bytes of `compileRelink`, at most `2^30` (§5), does not bound it |
| [TYPING-TOTAL] `type_policies_total`, `type_policies_complete` | `typingMeas ps.val s ≤ Usize.max` for the kernel inputs, `TypingFits ps' s'` for the Lean inputs (equal on related inputs, `typingMeas_eq`): the maximum of the number of environments and of the size of the expression of each policy; `type_policies_complete` also takes `RPolicy`/`RSchema` and `typePolicies ps' s' = .ok ms'` | the capability, read and guard lists of a node have at most as many elements as the node, so every `Vec.push` of the walk stays below `Usize.max` (`atype_all_spec`, `atype_all_c_spec`); this needs the skip of the dead branch of an `if` on `tt` or `ff` (`ite_slim_tt`, `ite_slim_ff`) |
| [TOTAL-PARTS] | a bound on the lengths of the arguments: the Lean writer returns at most `Usize.max` bytes; two appended vectors fit (`append_sections_total`); each escaped name fits (`enc_names_total`, `enc_sigs_total`); the arena fits (`seed_lits_total`, `to_packed_prog_total`); `instrs.length < Usize.max` (`prefix_counts_spec`, `drop_nop_jumps_spec`); the key of every UID literal fits, `UidKeysOk` (`sort_tbl_spec`, `canon_tbl_spec`). `clone_loop_total` assumes that the element clone returns each element unchanged | the Lean writers return a `ByteArray` of any length. The bound on `instrs.length` does not follow from the size of the output, since `drop_nop_jumps` removes instructions |

## 4. Known gaps

We say that a gap has size **S** if a failure cannot change a decision or the input is rejected
before use; size **M** if it can change a decision or the compiled bytes, in a small component that
is tested; and size **L** if it can change a decision and the component is large and only tested.

### On the caller's side

| # | gap | size | detail |
|---|---|---|---|
| G11 | Conformance (A1) is a hypothesis of the unchecked path; the checked path replaces it by the kernel checks, which accept exactly the conforming canonical inputs. Canonical inputs (A2) are a hypothesis of the unchecked theorems only; the checked path proves them from `PW`. Closed, well-formed ancestor sets (A3) are a hypothesis of both paths of cedarx | M | `docs/DESIGN.md` §3.1, §4.2 |
| G13 | `.cepa` integrity (C1) | M | `docs/BYTECODE_DESIGN.md` §4.3 |
| G14 | `.cesc` provenance (C2) | M | `docs/DESIGN.md` §4.1 |
| G19 | Validator scope for templates and links (C3) | M | `docs/DESIGN.md` §9.3 |

### cedar-policy and cedar-spec

We trust cedar-policy 4.16 and the pinned cedar-spec where the theorems start after them or
restate them. Two further gaps concern them: G19 (cedar-policy and cedar-spec's `validatePolicy`
disagree on links, and `cedarc` follows `validatePolicy`) and G23 (the Lean `cedarc` reads its
input with cedar-spec's `CedarProto`).

| # | gap | size | detail |
|---|---|---|---|
| G1 | The Cedar specification is pinned at commit `68abdbe136886c14b50596dc57917adf69e08283` of cedar-spec (`spec/lakefile.lean`), the commit with the tag v4.16.0 on `release/4.16.x`, the branch that matches cedar-policy 4.16. The Rust crates depend on cedar-policy `=4.16.0`. cedar-spec's `Error` includes `cstError`, which `evaluate` never raises [AST-ERROR]. That cedar-policy `=4.16.0` agrees with the pinned specification rests on tests | S | `docs/DESIGN.md` §2 |
| G16 | The `cedarc` main crate: protobuf decoding, conversion (`convert.rs`, `input.rs`), metadata, limits check. Differential tests on 55 cases (`EXPECTED_BENCH_CASES`) | M | `docs/DESIGN.md` §3.5 |
| G17 | `CedarxProto` restates cedar-spec's `CedarProto` decoders of entities and requests (see the text below the table) | M | `docs/DESIGN.md` §3.5 |
| G25 | cedar-policy's protobuf encoder (`Protobuf::encode` of `Entities` and `Request`, with `prost`), whose output `Store::from_cedar` and `cedar::request_protobuf` pass to the kernel loaders (see the text below the table) | M | `docs/DESIGN.md` §3.5 |

*G17.* Two parts of `CedarProto` are `partial def`s, for which Lean generates no equations: the
parser of expressions (`Cedar.Spec.Expr.parseField`) and `Cedar.Spec.Value.exprToValue`. We prove
that the request decoder of `CedarProto` and `Cedarx.Proto.request` are the function
`requestWith` applied to the originals and to total copies of them [PROTO-AGREE], and we do not
prove that each copy equals its original. For entities the types and message instances of
`Cedarx.Proto` are copies of those of cedar-spec, and their agreement is tested by
`cedarx-proto-check` (`cedarx-integration/tests/proto_spec.rs`). The loaders reject the inputs on
which `CedarProto`, cedar-policy's decoder and `CedarxProto` disagree, so that no theorem depends
on how such an input is decoded; `docs/BYTECODE_DESIGN.md` §7.5 lists them.

*G25.* The theorems state what the loaders do with the bytes. That the bytes decode to the
entities or the request that were encoded is not proved. The tests compare `Store::from_cedar`
with the direct conversion on the entities of every fixture and task
(`cedarx-integration/src/fixture.rs`), and `LoadedRequest::from_protobuf` with
`LoadedRequest::new` on the generated requests.

### Trusted code and tools

| # | gap | size | detail |
|---|---|---|---|
| G2 | Charon and Aeneas (revision `2e3d4488`) and the Aeneas library models | M | `docs/DESIGN.md` §3.5 |
| G3 | Hand-written library models: 3 in cedarx (`FunsExternal.lean`), 3 in cedarz, 5 in cedarc (`TypesExternal.lean`, `FunsExternal.lean`; `Rc T := T`) | S | `docs/DESIGN.md` §3.5, `docs/CEDARC_RUST.md` §3 |
| G4 | Verus, Z3 4.16.0, the vstd specifications, the `proof!` erasure macros | M | `docs/DESIGN.md` §3.5 |
| G5 | Twelve `cfg(not(verus_keep_ghost))` items exist only in the cargo build and are not checked by Verus. Seven are the empty `proof!` and `proof_decl!` macros of the four kernels (G4). The other five are `Display` for `VmFailure` and `CedarError`, `Error` for `CedarError`, the `impl Program` block with `Program::ops` and `Program::max_stack` (`cedarx/kernel/src/prog.rs`, `exec.rs`), and `Default` for `Memo` (`turbo/memo.rs`). In addition, 45 `cfg_attr(not(verus_keep_ghost), derive(...))` attributes derive `Debug`, `PartialEq`, `Eq`, `Clone`, `Default` or `Hash` on kernel types in the cargo build only (eight in `schema.rs`), one `cfg_attr` adds `non_exhaustive` to `VmFailure`, and four add `allow(unused_variables)` in `turbo/memo.rs`. `guarantees/trusted.lock` counts the lines with `not(verus_keep_ghost)` per file (62 lines) | S | none |
| G9 | The main crate `cedarx/src` (10287 lines) is not translated. The theorems take its work as hypotheses (A5) | L | `docs/DESIGN.md` §3.5 |
| G10 | Plain slice indexing (`d[o]`) in non-test code of `cedarx/src`, `cedarc/src` and `cedarz/src` panics out of range. It occurs mostly in `store.rs`, `load.rs` and `authz.rs`. The layout checks of the decoders and of the packer make an out-of-range index unreachable; this argument is not mechanized. These crates contain no `unwrap`, `expect`, `panic!` or `unreachable!` in non-test code. `tests/malformed_entities.rs` runs 2000 seeded mutations and every truncation of three valid files through `UncheckedStore::from_json` and `from_protobuf`, and neither panics | S | none |
| G15 | SHA-256: `Cli/Sha256.lean` (tested on the FIPS vectors) and the `sha2` crate. With a collision of schema ids, the loaders would accept a compiled policy set and a `.cesc` of different schemas | S | `docs/DESIGN.md` §3.5 |
| G20 | The `turbo` and `turbo-memo` features (off by default) are verified by Verus and not in Lean | M when on | `docs/BYTECODE_DESIGN.md` §7.6, `cedarx/README.md` |
| G21 | Experimental APIs (`SlicedPolicySet`, `*_with_entities`, `MultiPolicySet`): the main-crate facts are hypotheses of the theorems | M | `docs/DESIGN.md` §3.5 |
| G22 | cedarz: `InputR` and `ArenaOK` come from the unverified `input.rs` (507 lines); `IndexSpec` for `FastIndex` rests on an argument with three facts that are not mechanized; the leaves are read by the unverified `eval.rs` and `leaf_decision`; the full program ends at the statuses, not at the decision; the theorem is partial; `set_schema` compares the schema ids, which is tested | L for cedarz | `docs/symbolic-vm-design.md` §12.3, §12.5, `cedarz/README.md` |
| G23 | The reader of the compiled policy set `Cli/Decode.lean` and the protobuf decoding of the Lean `cedarc` are trusted. They belong to the reference executables | S | `docs/DESIGN.md` §3.5 |

### Not proved, and fail-closed

| # | gap | size | detail |
|---|---|---|---|
| G7 | Aeneas `partial_fixpoint`: 8 + 196 + 62 + 576 = 842 definitions in the `Funs.lean` files of cedar-common, cedarx, cedarz and cedarc (see the text below the table) | S for safety, M for availability | `docs/CEDARC_RUST.md` §5 |
| G8 | Every theorem allows `OutOfMemory` | S, fail-closed | `docs/DESIGN.md` §3.1 |
| G12 | Completeness of the decoders and loaders holds for part of the valid inputs, or under hypotheses, so a failure can reject a valid input (see the text below the table) | S | `docs/DESIGN.md` §3.5, §4 |
| G24 | Completeness of the Rust `cedarc` (A7) holds under size hypotheses that no compiler or decoder checks: the `usize` bounds, upper bounds on the `u32` fields and the sizes of the outputs, and, for the composed theorems, no metadata section (see the text below the table) | S | `cedarc/verif/CedarcProofs/Completeness.lean`, `CompletenessBound.lean` |

*G7.* The theorems of the cedarx VM are total. The theorems of cedarc and cedarz, and the theorems
of the loaders and of the checks, are partial: they hold when the function returns `ok`.
Termination rests on Verus, except for the functions of which a theorem of §3 states that they
return `ok`: the extension parsers [EXT]; `prog::verify` on the output of the compiler [HEIGHTS];
`decode_policy_set` on the bytes of the compiler [DECODE-COMPLETE]; `build_index`
[INDEX-COMPLETE]; the protobuf loader within its size bounds [PROTO-COMPLETE]; `check_store` on
the store that `Store::new` packed for closed canonical entities (`check_store_total`); and the
entry points of the cedarc kernel within the bounds of A7 [RUST-TOTAL], [TYPING-TOTAL],
[TOTAL-PARTS].

*G12.* The decoders of the compiled policy set and of the compiled schema are complete on the
bytes of the Lean encoders [DECODE-COMPLETE], [SCHEMA-COMPLETE], and the packers within the limits
of `docs/DESIGN.md` §3.5 [PACK-COMPLETE]; we do not prove completeness on bytes that the encoders
do not write. The protobuf loader is complete against a Lean model of the fragment that
`proto.rs` decodes (`entitiesS`, `requestS`), which constrains the form of a message and not its
content: wherever the model accepts the bytes `b`, on a 64-bit platform, `load_entities` returns
`Ok` when `10 * b.length ≤ 2^30`, and `load_request` when `13 * b.length + 32 ≤ 2^30`
[PROTO-COMPLETE], [PACK-SIZE]. We do not prove what the loaders return above these bounds. That
`load_entities` accepts every entity file that Cedar's decoder accepts is false: `proto.rs`
rejects by design a singular field that occurs twice, the wire types 3, 4, 6 and 7, a length of
`2^31` or more and nesting beyond 128, among other inputs. `build_index` returns an index, or
`TooLarge` only if the item count, the buffer or the number of ancestor ids exceeds its `u32`
limit, and an index within these limits [INDEX-COMPLETE], [LOAD-BUILD]; we do not prove that it
returns `TooLarge` when a limit is exceeded.

*G24.* The completeness theorems of the Rust `cedarc` (A7) and the composed `_complete`
theorems [E2E-CEDARC] take, besides G16, the 32-byte hash and the limits of §5, the hypotheses
below, which no compiler and no decoder checks. Where one fails, the Rust compiler may reject an
input that the Lean compiler compiles, or the decoder of cedarx may reject a compiled policy set
that both compilers write; no hypothesis can change the bytes of a compiled policy set. The
measures are defined in the docstrings of `cedarc/verif/CedarcProofs/Completeness.lean`
(`cedarcMeas`, `cedarcCompileMeas`, `cedarcFormatMeas`), `CompletenessBound.lean`
(`cedarcCompileMeasB`, `cedarcWireMeasP`) and `CompleteSchemaSize.lean` (`schemaSize`).

1. The `usize` bounds (`cedarcMeas`, `cedarcCompileMeas` or `cedarcCompileMeasB` at most
   `Usize.max`, and, for `rust_cedarc_schema_complete` and `rust_cedarc_schema_complete_s`, at
   most `Usize.max` environments). They come from the Aeneas model of
   `Vec::push`, which fails at `Usize.max`; the Rust code has no such check. Every component of
   the measures is linear in the number of policies and in the size of each policy, and we know
   of no input that fits in memory and exceeds the bounds.
2. The bounds on the format measure (`cedarcFormatMeas ≤ 2^30`, or `cedarcWireMeasP ≤ 2^30`) are
   stronger than the checks of §5, since the measures bound every `u32` field and the size of the
   compiled policy set from above: a policy set whose fields and size fit and whose measure does
   not is compiled by both compilers and not covered. In the same way, the `_s` and `_i` forms
   bound the input schema, `56 + 2 * schemaSize ≤ 2^32 - 1`, in place of the size of the compiled
   schema. Computed from the definitions of the measures, for static sets of policies of 10
   nodes, with atoms and key payloads of at most 64 bytes and metadata of wire measure 100,
   `cedarcWireMeasP ≤ 2^30` holds up to 10147 policies over 30 request environments and 3073 over
   100 when every policy is a forbid scoped to all the environments, and up to 397012 policies
   over 30 environments when each policy is scoped to actions with one environment and one
   policy in ten is a forbid. We have not computed the limits for policy sets with templates.
3. The composed theorems take metadata with no section (`hsec`); the theorems of the compiler
   take only that no section is critical. The theorems do not track the order of the sections of
   the metadata relative to the link types section, which the compiler appends with the id 2.
   The main crate of `cedarc` writes no section (G16).

## 5. Rejected inputs

The compilers reject a schema that is not non-vacuous: `Cedarc.Schema.compileSchema` and
`Cedarc.typePolicies` in Lean, and `compile_schema` and `type_policies` of `cedarc-kernel`, return
the error "schema has no request environment: no action applies to a principal type and a
resource type" (`Cedarc.Schema.noEnvironmentError`), for `cedarc --schema` and `cedarc --policies`,
whether the policy set is empty or not. `compileSchema_nonVacuous` and `typePolicies_nonVacuous`
state that a successful compilation implies that the schema is non-vacuous.

We fix the following limits as constraints of the formats and of `cedarc`, chosen conservatively
so that a later version does not have to add a limit that breaks compatibility. The Lean and the
Rust `cedarc` return an error on every input beyond each limit; for the limits of the programs,
through the decoder of cedarx, which both run on their output (`check_limits` in Rust,
`decodeArtifact` in Lean). The completeness theorems (A7) take the limits as hypotheses.

| limit | value | rejected by |
|---|---|---|
| nesting of an attribute, tag or context type of the schema (`SchemaDepthOk`) | at most `maxDepth` = 1000 levels, counting the record and the leaf | `compileType` (Lean) and `compile_type` (Rust), with "schema: type nested too deeply"; for `--trusted-cesc`, `tooDeep` and `too_deep` on the nodes of the `.cesc` |
| counts, lengths and node indices of the `.cesc` | below `2^32` | `wu32` of both writers |
| size of the compiled schema (`schemaMeas ≤ 2^32 - 1`) | at most `schemaMax` = `2^32 - 1` bytes | `checkSchemaSize` in `encodeSchema` (Lean), `check_schema_size` in `encode_schema` (Rust, `SchemaErr::TooLarge`), with "a compiled schema of `n` bytes, above the limit of 4294967295 bytes" |
| counts, lengths, offsets and operands of the compiled policy set | below `2^32` | `Wire.u32` (Lean) and `u32` of `wire.rs` (`NotU32`, `SectionTooLarge`) |
| the limits of the format of the compiled policy set: its size, and the literal bytes, instructions and stack height of a program and the uid bytes of a link | `docs/BYTECODE_DESIGN.md` §4.5 | `checkPolicySetSize` and `check_policy_set_size` for the size; the decoder, through `check_limits` and `decodeArtifact`, for the others |
| links digest, metadata hash and schema id | 32 bytes | `encodeLinks` and `encodeMetadata` (Lean), `DigestSize` and `HashSize` (Rust) |
| metadata section with the critical bit | none | `encodePolicySet` (Lean), `CriticalSection` (Rust) |
| slot candidates of the schema of a template with two slots (`slotCandidatesFit`) | at most `slotCandidatesMax` = 65535 | `compileSetT` (Lean) and `check_templates` (Rust, `TooManyCandidates`), before `hasValidLink`, with "template `id` has two slots and the schema has `n` slot candidates, above the limit of 65535" |

The hypothesis `SchemaDepthOk` is the condition under which `compileType` does not exhaust its
fuel, so the compilers reject exactly the schemas that fail it. The *slot candidates* of a
schema are the uids that `hasValidLink` substitutes for a slot (`slotCandidates`): one per entity
type that is not an enumeration, every member of each enumeration, and every action. For a template
with two slots, `hasValidLink` checks every pair, so the limit bounds the search by `65535^2`
slot environments, which fits in a `usize` on every platform; the hypothesis `hcand` of the
theorems is the limit itself. For the size of the compiled schema the hypothesis is the limit
itself; for the `u32` fields, the hypotheses are bounds on measures that are larger than every
field (G24 (2)). A theorem that starts from bytes that a compiler returned needs no hypothesis on
these sizes.

The loaders reject a compiled policy set or a store that they cannot decode or verify, and they do
not turn a rejection into a decision. `AuthzError::Invalid` states that the request does not
conform to the compiled schema, and `SchemaError` from a store loader that the store does not pass
the checks of the compiled schema. The rejection of a valid input (G12) is a loss of
availability, not of safety.

## 6. Re-checking

```console
$ scripts/verify_all.sh                 # every proof and test check, in order
$ cd spec && lake build                 # the axiom guards are part of this build
$ cd cedarx && kernel/verus/verify.sh   # also cedarz, cedarc and cedar-common
$ scripts/check_guarantees.sh           # every name of this file exists; every theorem has an axiom guard
```

`docs/DESIGN.md` §3.6 lists each check and its result.

## 7. References

Paths are relative to `spec/` for `CedarcSpec`, `CedarxSpec`, `CedarzSpec` and `CedarxProto`, to
`cedarx/verif/CedarxProofs/` for the cedarx kernel, to `cedarc/verif/CedarcProofs/` for the cedarc
kernel, to `cedarz/verif/CedarzProofs/` for the cedarz kernel, to
`cedar-common/verif/CommonProofs/` for the extension parsers, and to `verif/Verif/` for the
theorems that compose the cedarc and the cedarx kernels.

**Compiler (Lean)**
- [COMPILES] `validated_compiles` (`CedarcSpec/Thm/Compilation.lean`): for every well-formed,
  non-vacuous schema and every policy set that validates (cedar-spec's `validate` accepts it for
  the schema), the Lean compiler accepts the policy set.
- [AUTHZ] `authorization_correct`, `decision_correct`, and `authorization_correct_t`,
  `decision_correct_t` for templates and links (`CedarcSpec/Thm/Authorization.lean`).
- [STEPS] the optimization passes. The Lean sequences equal their `Step` lists
  (`fullPolicySteps_run`, `decisionPolicySteps_run`, `decisionItemSteps_run`) and each preserves
  `PolicySim` or `ItemsSim` (`fullPolicySteps_sim`, `decisionPolicySteps_sim`,
  `decisionItemSteps_sim`, `policiesAll_inv`, `decisionCode_ok`; `CedarcSpec/OptPasses.lean`,
  `OptPassesTransfer.lean`). The Rust steps refine them (`dedup_conj_refines`,
  `norm_step_refines`, `drop_dominated_refines`, `full_policy_rel`, `decision_policy_rel`,
  `decision_items_rel`, `full_code_rel_steps`, `decision_code_rel_steps`; cedarc `Steps.lean`).
- [RELINK] `compileRelink_eq` (`CedarcSpec/Thm/Relink.lean`): a relink writes the bytes of a
  compile of the relinked input, with the input hash of the starting compiled policy set.
- [TRUSTED-CESC] `compilePolicySetEncodedHC_eq`, `typePoliciesC_eq` (`CedarcSpec/Thm/SchemaDecompile.lean`),
  `rust_cedarc_policy_set_encoded_c` (cedarc `EndToEnd.lean`), `rust_cedarc_decompile` (cedarc
  `SchemaDecompile.lean`), `rust_cedarc_decompile_complete` (cedarc `CompleteDecompile.lean`),
  `rust_cedarc_policy_set_encoded_c_complete` and `rust_cedarc_accepted_c_complete`
  (cedarc `Completeness.lean`), and `rust_cedarc_policy_set_encoded_c_complete_i` and
  `rust_cedarc_accepted_c_complete_i` (cedarc `CompletenessBound.lean`).
- [ARITY] `typeOfCall_arity` (cedarx `HeightsArity.lean`), `decisionProg_heights`,
  `fullProg_heights`, `templateBlock_heights`, `templateDecisionBlock_heights`,
  `forbidsProg_heights` (`HeightsDischarge.lean`), `sortOK_of_assembled` (`JmpActAsm.lean`),
  `pathOK_heights` (`ArtifactComplete.lean`).
- [AST-ERROR] `evaluate_error_isAst` (`CedarxSpec/Thm/Semantics/AstError.lean`).

**Compiler (Rust)**
- [RUST-CEDARC] `rust_cedarc_policy_set_encoded`, `rust_cedarc_schema`, `rust_cedarc_relink` (cedarc
  `EndToEnd.lean`): soundness of the Rust compiler. For any hash, on inputs related to the Lean
  ones, if `cedarc-kernel` returns bytes, they are the bytes of `compilePolicySetEncodedH`, of
  `compileSchemaEncoded` after `tablesOf`, or of `compileRelink`.
- [E2E-CEDARC] `cedarc_cedarx_end_to_end`, `cedarc_cedarx_end_to_end_decision`, their `_t`
  variants, and the `_complete` and `_complete_i` forms of the four (`EndToEnd.lean` of `verif/`),
  stated in §1.
- [RUST-TOTAL] `rust_cedarc_schema_total`, `rust_tables_of_total`, `rust_tables_of_ok_iff`,
  `rust_tables_of_fails` (cedarc `Totality.lean`), `compile_relink_total` (cedarc
  `TotalRelinkNameEnc.lean`), `rust_cedarc_schema_complete` (cedarc `CompleteSchema.lean`),
  `rust_cedarc_schema_complete_s` (cedarc `CompleteSchemaSize.lean`),
  `rust_cedarc_policy_set_encoded_complete` and `rust_cedarc_accepted_complete`
  (cedarc `Completeness.lean`), `rust_cedarc_policy_set_encoded_complete_i` and
  `rust_cedarc_accepted_complete_i` (cedarc `CompletenessBound.lean`).
- [DIGEST] `isAuthorizedP_linksDigest`, `decideP_linksDigest` (cedarc `Totality.lean`).
- [TYPING-TOTAL] `type_policies_total`, `type_policies_complete` (cedarc `TotalTyping.lean`), with
  `typingMeas_eq` (`TotalTypingBound.lean`), `atype_all_spec` (`TotalAtypeAll.lean`) and
  `atype_all_c_spec` (`TotalWalkC.lean`) for the size bound.
- [TOTAL-PARTS] totality lemmas below `compilePolicySetEncodedH` (cedarc `TotalClone.lean` to
  `TotalCaps.lean`): `clone_*_total`, which state that the clone functions return their argument, and
  `clone_loop_total` (`TotalClone.lean`); `encode_program_total`, `encode_instr_total`
  (`TotalWire.lean`); `encode_policies_total` (`TotalWireSet.lean`); `seed_lits_total`,
  `to_packed_prog_total` (`TotalLoadSeed.lean`); `enc_names_total`, `enc_sigs_total`,
  `append_sections_total` (`TotalArtifactH.lean`); `prefix_counts_spec`, `drop_nop_jumps_spec`
  (`TotalProg.lean`); `sort_tbl_spec`, `canon_tbl_spec` (`TotalAssemble.lean`).

**Runtime (cedarx)**
- [E2E] `end_to_end`, `end_to_end_decision` and their `_t` variants (`EndToEnd.lean`): from the
  bytes of the compiled policy set, when the decoder accepts them, for both load paths (`PolicySet::from_bytes`, and
  `from_bytes_with` with `optimize: true`); `end_to_end_proto` and its `_ctx` variants
  (`ProtoLoad.lean`) for a store from protobuf.
- [FUSE] `Fuse.loadProg_correct` (`Fuse.lean`) and the hypothesis `LoadProg`.
- [E2E-CHECKED] `end_to_end_checked` (`CheckedEndToEnd.lean`), `end_to_end_proto_checked`
  (`ProtoLoad.lean`), and their decision and template variants: conformance replaced by the checks
  of the compiled schema. The hypothesis about the store is one call of the kernel's `check_store`
  on the index that `build_index` returns. The run is on the kernel's `WithActions` over the index
  that `check_store` returns, and the response is Cedar's on `addActions cs es`.
- [E2E-PACKED] `end_to_end_checked_packed`, `end_to_end_checked_decision_packed` and their `_t`
  variants (`CheckedEndToEnd.lean`), `end_to_end_proto_checked_packed` and its variants
  (`ProtoLoad.lean`): there exist a canonical Cedar request and a canonical Cedar store related to
  the packed ones, and the response is Cedar's on them, with the schema's actions as in
  [E2E-CHECKED].
- [E2E-PROTO] `end_to_end_checked_preq`, `end_to_end_checked_decision_preq` and their `_t`
  variants (`CheckedEndToEnd.lean`), `end_to_end_proto_checked_preq`,
  `end_to_end_proto_checked_decision_preq` and their `_t` variants (`ProtoLoad.lean`): the same,
  from the protobuf bytes of the request; `end_to_end_proto_checked_ctx` for the entities that the
  decoder builds.
- [MANY] `end_to_end_many`, `end_to_end_many_union`, `end_to_end_many_checked`,
  `end_to_end_many_checked_packed`, `end_to_end_many_checked_preq` (`ManyEndToEnd.lean`); the
  three checked ones state the responses on `addActions cs es`.
- [OVERLAY] `end_to_end_overlay_checked` and its `_decision` and `_proto` variants
  (`OverlayChecked.lean`, `OverlayAgree.lean`), `overlay_agrees_with_rebuild` (`OverlayAgree.lean`).
  The checked theorems run `prepare_overlay` on the base index that `check_store` returns
  (`OverlayRunChecked`), and state Cedar's response on `addActions cs es`, where `es` is the
  base entities combined with the added ones.
- [SLICE] `end_to_end_sliced` and its `_t` variants, `end_to_end_sliced_checked`,
  `slice_matches_sound`, `slice_matches_complete`, `slice_hier_matches_sound`,
  `slice_hier_matches_complete` (`SliceEnd.lean`), `end_to_end_sliced_decision`
  (`SliceDecision.lean`). `end_to_end_sliced_checked` is the checked sliced theorem on the index
  that `check_store` returns, with the response on `addActions cs es`. `slice_hier_matches_complete`
  is the converse of `slice_hier_matches_sound`: on the index that `build_index` returns for closed
  entities `es`, if the entity of each fixed variable of the request has in `es` exactly the
  pinned ancestors (`HierAgrees`), the per-request check of a sliced set returns 0.
- [SCHEMA-DEC] `decode_schema_correct` (`CheckedEndToEnd.lean`).
- [SCHEMA-COMPLETE] `decode_schema_complete` (`CheckedEndToEnd.lean`), `decode_schema_enc_complete`
  (`SchemaDecode.lean`): `decode_schema` returns `Ok`, with tables related to the compiled schema,
  on the bytes of `compileSchemaEncoded` for a non-vacuous schema, and on the bytes of
  `encodeSchema` for a compiled schema whose eid lists are strictly increasing; the first follows
  from the second by `compileSchema_eids_sorted`.
- [CHECK-IFF] `check_request_iff` (`SchemaComplete.lean`), `check_entities_iff` (`StoreCheck.lean`,
  stated of `check_entities_closed` and `addActions cs es`), with `checkRequest_iff`,
  `checkEntities_iff` (`CedarcSpec/Thm/SchemaCheck.lean`).
- [ACTIONS] the action table of the compiled schema. `check_store_sound` (`StoreCheck.lean`): if
  `check_store` returns `Ok` on the store that `Store::new` packed for closed entities `es`, then
  `checkEntities cs (addActions cs es)` holds, the index it returns holds `dropActions cs es` (the
  entities of `es` that are not schema actions), and its bytes hold the record with no fields.
  `check_store_complete` is the converse, up to the `TooLarge` error of the packer, and
  `check_store_total` states that `check_store` returns `Ok`, `TooLarge` or `Entities` with no
  panic. `check_entities_closed_iff`: the closed check accepts exactly when
  `checkEntities cs (addActions cs es)` holds. `withActions_storeR` (`WithActions.lean`) and
  `insertActions_dropActions`: the run on the kernel's `WithActions` over that index reads the
  entities `addActions cs es`. `insertActions_find?`, `insertActions_eq_cedar`
  (`CedarcSpec/Thm/InsertActions.lean`): a schema action that `es` lacks is the entity that Cedar
  builds from the schema (`actionSchemaEntryToEntityData`). `insertActions_insensitive`,
  `checked_response_insensitive`, `checked_store_insensitive`,
  `checked_store_decision_insensitive` (`CedarcSpec/Thm/Insensitive.lean`): two sets of entities
  that agree on every UID that is not a schema action, and both pass the checks, give the same
  response. `find_action_sorted_ok` (`SchemaCheck.lean`) and `find_action_sorted_true`
  (`SchemaComplete.lean`): the bisection over the action order of the compiled schema returns the
  index of the action with the searched key if there is one, and only then.
  `compileSchema_eids_sorted` (`CedarcSpec/Thm/SchemaSorted.lean`): for a non-vacuous schema,
  every eid list of `compileSchema` is strictly increasing. `checked_hier_matches_sound`
  (`SliceEnd.lean`), `checked_hier_matches_sound_sem`, `checked_hier_matches_complete` and
  `checked_hier_matches_complete_store`: the per-request check of a sliced set on a checked store
  compares the ancestors of a fixed schema action with those of the schema, in both directions.
- [DECODE] `decode_policy_set_correct` (`Artifact.lean`).
- [ROUNDTRIP] `artifact_roundtrip` (`ArtifactComplete.lean`): on the bytes of `compilePolicySetEncoded`,
  under the hypotheses of `decode_policy_set_complete`, `decode_policy_set` returns `Ok` with the
  set that [DECODE] describes (`DecodedArtifact`). `decodeSchema_encodeSchema`
  (`CedarcSpec/Thm/SchemaDecode.lean`) and `decode_schema_enc_complete` state the same of the
  compiled schema (`decode_schema_enc_complete` for a compiled schema whose eid lists are strictly
  increasing), and `decodeLinkTypes_encode` (`CedarcSpec/Thm/Relink/LinkTypes.lean`) of the
  link-types section.
- [HEIGHTS] `verify_complete` (`HeightsComplete.lean`), `verify_accepts` (`HeightsVerify.lean`),
  `decisionCode_assembled`, `fullCode_assembled`, `decisionCodeOf_assembled`,
  `fullCodeOf_assembled` (`HeightsFinal.lean`).
- [DECODE-COMPLETE] `decode_policy_set_complete` (`ArtifactComplete.lean`),
  `decode_policy_set_complete_t` (`LinksComplete.lean`),
  `decode_program_complete` (`DecodeProgComplete.lean`), `decode_instr_complete`,
  `scan_lits_complete`, `rd_table_complete`, `rd_chain_complete` (`DecodeComplete.lean`).
- [EXT] `decimal_parse_rel`, `ip_rel`, `datetime_parse_rel`, `duration_parse_rel`: if the kernel
  parser returns `ok w`, then `w` and Cedar's result are both `none` or the same value.
  `decimal_parse_complete`, `ip_complete`, `datetime_parse_complete`, `duration_parse_complete`
  (`Complete.lean`): if Cedar's parser returns a value, the kernel parser returns `ok (some w)`
  with that value. `decimal_parse_total`, `ip_total`, `datetime_parse_total`,
  `duration_parse_total`: the kernel parser returns `ok` on every input in range. `ext_complete`
  (cedarx `ProtoExpr.lean`) for the wrappers of the protobuf loader.
- [PACK-COMPLETE] `pack_value_complete`, `pack_record_complete`, `pack_str_complete`,
  `pack_uid_complete`, `pack_value_in_complete`, `pack_set_in_complete`, `pack_record_in_complete`
  (`PackComplete.lean`): the kernel packers return `Ok`, with the packed form of the value, on a
  canonical, well-formed value of depth at most 256 whose bytes fit in a segment; the `_in`
  theorems take `st.length + len ≤ Usize.max`.
- [PACK-EXISTS] `request_exists` (`PackExists.lean`), `store_exists` (`StoreExists.lean`): a
  packed request or store that the packers accept, with `PW`, has a canonical Cedar counterpart.
- [LOAD-REQ] `load_request_correct`, `load_request_exists` (`ProtoRequest.lean`).
- [LOAD-CANON] `load_entities_canonical` (`ProtoLoad.lean`), `load_request_canonical`
  (`ProtoRequest.lean`).
- [PROTO-COMPLETE] `val_both_complete`, `value_complete`, `set_value_complete`,
  `record_value_complete`, `map_entry_complete` (`ProtoStrictVal.lean`), with the readers
  `varint_complete`, `tag_complete`, `len_complete`, `sub_complete`, `string_complete`,
  `skip_complete` (`ProtoStrictWire.lean`), `name_into_complete`, `uid_key_complete`,
  `literal_complete`, `lit_str_complete`, `ext_fn_complete`, `ext_both_complete`,
  `insert_field_complete`; `load_entities_complete`, `entity_loop_complete`, `entity_complete`,
  `entities_loop_complete`, `push_shifted_loop_total` (`ProtoStrictEnt.lean`), `uidKey_length`;
  `load_request_complete`, `request_loop_complete`, `request_uid_complete`,
  `request_end_complete`, `reqFits_of` (`ProtoStrictReq.lean`).
- [PACK-SIZE] `value_size`, `set_value_size`, `record_value_size`, `map_entry_size`,
  `literal_size`, `uid_parts_size` (`ProtoPackSize.lean`), `collE_size`, `collE_fit`
  (`ProtoStrictEnt.lean`), `collR_size` (`ProtoStrictReq.lean`).
- [INDEX-SEM] `build_index_sem` (`IndexBuild.lean`).
- [INDEX-PARTS] `item_cmp_eq_one`, `item_cmp_total_preorder`, `item_cmp_check`, `item_hash_spec`,
  `item_hash_eq` (`IndexItems.lean`); `first_items_spec` (`IndexFirst.lean`);
  `merge_sort_spec_key`, `merge_sort_spec_num`, `sort_run_spec` (`IndexSort.lean`); `dedup_spec`
  (`IndexDedup.lean`); `search_spec`, `closure_complete` (`IndexClosure.lean`);
  `flat_keys_complete` (`IndexFlat.lean`); `key_index_spec` (`IndexKeyIndex.lean`);
  `check_complete` (`IndexCheck.lean`); `check_ents_complete`, `check_ids_complete`,
  `check_parents_complete` (`IndexChecks.lean`).
- [INDEX-COMPLETE] `build_index_complete`, `ixOK_of_parts` (`IndexBuildComplete.lean`),
  `build_index_complete_sized` (`IndexAncSum.lean`).
- [LOAD-BUILD] `load_entities_valid`, `load_entities_krel`, `load_entities_build_complete`
  (`ProtoLoadValid.lean`).
- [PROTO-AGREE] `requestMsgWith_cedarProto`, `requestOf_cedarProto`, `request_cedarProto`,
  `request_eq_requestWith` (`CedarxProto/Agree.lean`).
- [SORT] `mem_mapOfArray`, `mapOfArray_wf`, `setOfArray_wf` (`CedarxProto/Thm/Sort.lean`).

**Symbolic VM (cedarz)**
- [SYM] `Cedarz.Thm.runSym_sound` (`CedarzSpec/Thm/Sound.lean`).
- [SYM-RUST] `CedarzProofs.run_sym_full_sound`, `run_sym_decision_sound` (cedarz
  `Artifact.lean`): the statement of [SYM] for `cedarz-kernel`, from the bytes of the compiled policy set, down to
  the statuses of the policies and Cedar's decision, if `run_sym` returns leaves and the partial
  input satisfies `InputR` and `ArenaOK`.
