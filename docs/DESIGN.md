# Cedar Compiled Policies — design

This repository compiles Cedar policy sets to bytecode and runs the bytecode,
with a machine-checked proof that the compiled program returns the response
of the Cedar Lean spec's `isAuthorized`. It has three components:

- **cedarc**, the compiler, with two implementations: cedarc-spec, in Lean
  (the library `CedarcSpec`), about which the compiler's theorems are stated,
  and cedarc, in Rust (`cedarc/`, the `cedarc` executable the tools run),
  whose kernel is proved to return, when it returns, the bytes of cedarc-spec
  (`cedarc/verif`): [`COMPILER_DESIGN.md`](COMPILER_DESIGN.md),
  [`CEDARC_RUST.md`](CEDARC_RUST.md). The Lean `cedarc` executable
  (`spec/Cli/Cedarc.lean`) is the reference of the differential tests.
- **cedarx**, the runtime, with two implementations of one bytecode:
  cedarx-spec, a stack VM in Lean (the library `CedarxSpec`, the `cedarx-spec`
  executable), against whose semantics the compiler is proved, and cedarx, in
  Rust (`cedarx/`), whose kernel is proved against the same semantics
  (`cedarx/verif`): [`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md).
- **cedarz**, a symbolic VM that runs the same programs on a partial input,
  with unknown values, and returns the residual outcomes, in Lean (the library
  `CedarzSpec`) and Rust (`cedarz/`):
  [`symbolic-vm-design.md`](symbolic-vm-design.md), whose §15 compares it with
  Cedar's TPE.

This document holds what the components share: the pipeline and the interface
(§1), the ground truth (§2), the top-level theorems (§3), the checking of
inputs against the schema and the behavior on inputs outside it (§4), the
tests (§5), the performance numbers (§6), the layout of the Lean package (§7),
the pointer to open work (§8) and the design for templates (§9). The
assumptions of the theorems and the gaps in the verification are listed in
[`GUARANTEES.md`](../GUARANTEES.md).

Lean paths are relative to `spec/` (the Lake package that holds the
libraries); other paths are relative to the repository root. "The Lean VM" is
cedarx-spec and "the Rust VM" is cedarx ([Definition 1](#def-components)).
The terms used throughout (kernel, main crate, response, failure, conform,
canonical, closed, checked path, store, assumption, refinement theorem) are
defined in §1.5; each definition is linked where the term is first used.

## 1. Overview

### 1.1 The pipeline

    policy set ps, schema                                        cedarc (COMPILER_DESIGN.md)
      │  typePolicies: one pass, the schema is well formed, entities are declared,
      │  every policy typechecks in every request environment (impossiblePolicy accepted);
      │  one merged typing per policy
      ▼
    items: (position, policy, merged typing)
      │  full path, or decision path
      ▼
    structured code IR.Code
      │  assembler; expressions by compileExpr
      ▼
    bytecode Instr + literal table                               cedarx (BYTECODE_DESIGN.md)
      │  toPackedProg: PInstr + seeded literal arena
      ├──────────────► cedarx-spec, Lean VM `go`                 CedarxSpec/Exec/VM.lean
      │  compileArtifact (format version 1), `cedarc`            CedarxSpec/Exec/Wire.lean
      ├──────────────► cedarx, Rust kernel `exec_prog`           cedarx/kernel
      └──────────────► cedarz, symbolic VM `runSym`/`run_sym`    symbolic-vm-design.md

    schema                                                       cedarc --schema
      │  compileSchema: type nodes, entity and action entries    CedarcSpec/Exec/SchemaCheck.lean
      │  encodeSchema ("CESC", version 1)
      ├──────────────► cedarx, kernel `check_request`,           cedarx/kernel/src/schema.rs
      │                `check_entities` (`PolicySet`, §1.5 Definition 12)
      └──────────────► cedarz, the schema facts of a partial     cedarz/kernel/src/input.rs
                       store (`PInput::set_schema`)

`cedarc` writes two files from a schema and a policy set (in the Rust `cedarc`, in Cedar text,
JSON or protobuf, which cedar-policy converts in the main crate (`cedarc/src`), outside the
[kernel](#def-kernel); the Lean `cedarc` reads only protobuf): an
artifact (`.cepa`, [`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) Definition 7) with one program, the
full program (`cedarc --full`) or the decision program (`cedarc --decision`, the *kind* of the
program, [`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) Definition 2), and the
[compiled schema](#def-cesc) (`.cesc`, `cedarc --schema`). The VMs never read the schema;
everything they use of it is in these files.

A policy set with templates goes through `compileSetT` (§9): the static
policies take the path above unchanged (`compilePolicySet`), each template gets
a block, the program of its `trueified` form compiled for the request environments
where that form typechecks, and the links are rows of the links section of the
artifact, with an entry each in the header after the static policies:

    static policies, templates, links, schema                    compileSetT (§9)
      │  compilePolicySet on the static policies (the path above)
      │  hasValidLink per template, linkValid per link
      │  per template: FullPath.codeOf / DecisionPath.codeOf over envsLive
      ▼
    main program + template blocks + rows                        links section 0x8000_0001
      ├──────────────► cedarx-spec: linkHolds per link, a block   CedarxSpec/Exec/Authorizer.lean
      │                at most once per template
      ├──────────────► cedarx: links::link_statuses               cedarx/kernel/src/links.rs
      └──────────────► cedarz: rejected (ArtifactLoadError::Templates)

### 1.2 Layers

The proofs connect each layer to the next through a semantics, and no proof
mentions the internals of another layer. A compiler optimization is then proved
correct independently of a change to a VM, since the semantics that connects
them does not change. The VMs have no notion of policy: which policies run, in
which order, and what is skipped is fixed by the compilation paths (the full path and the decision
path) and proved there.

| layer | definition | its language | proved against | described in |
|---|---|---|---|---|
| full path | `CedarcSpec/Exec/FullPath.lean` | `IR.Code` | `Code.exec` vs `isAuthorized` | COMPILER_DESIGN.md §7, §11.5 |
| decision path | `CedarcSpec/Exec/DecisionPath.lean` | `IR.Code` | `Code.exec` vs `isAuthorized`'s decision | COMPILER_DESIGN.md §8, §11.6 |
| expression compiler | `CedarcSpec/Exec/Compiler.lean` | `Instr` | `InstrSem` vs `evaluate` | COMPILER_DESIGN.md §4, §11.3 |
| assembler | `CedarcSpec/Exec/Assemble.lean` | `Instr` | `ProgSem.prun` vs `Code.exec` | COMPILER_DESIGN.md §9, §11.4 |
| Lean VM | `CedarxSpec/Exec/VM.lean` | `PInstr` | `ProgSem` | BYTECODE_DESIGN.md §5, §7.1–7.2 |
| Rust VM | `cedarx/kernel` | `Op` | `ProgSem` | BYTECODE_DESIGN.md §6, §7.3–7.4 |
| symbolic VM | `CedarzSpec/Exec/VM.lean`, `cedarz/kernel` | `PInstr`, `Op`, on a partial input | `ProgSem` on every consistent concrete input | symbolic-vm-design.md |
| response | `CedarxSpec/Exec/Authorizer.lean`, `cedarx/kernel/src/authz.rs` | result slots | `isAuthorized` | BYTECODE_DESIGN.md §5.7 |

### 1.3 Interface

The compiler's entry points are in `CedarcSpec/Exec/Authorizer.lean`
(namespace `Cedarc`), the runtime's in `CedarxSpec/Exec/Authorizer.lean` and
`CedarxSpec/Exec/Store.lean` (namespace `Cedarx.Packed`), and the checked
entry points in `CedarcSpec/Exec/Checked.lean` (namespace `Cedarc.Schema`):

```
compilePolicySet ps schema kind (mode := .dispatch) : Except String PCompiledPolicySet
compileDecision ps schema : Except String PProg            -- the decision program alone
compileArtifact ps schema kind md : Except String ByteArray -- compilePolicySet, encoded
compileSetT inp schema kind (mode := .dispatch) : Except String PCompiledPolicySet
                                                            -- with templates and links (§9)
compileArtifactT inp schema kind md ld : Except String ByteArray   -- compileSetT, encoded
compileArtifactH inp schema kind md H : Except String ByteArray    -- with section 2 and the links digest: what `cedarc` writes
compileRelink H art cesc A R : Except String ByteArray             -- `cedarc relink` (§3.1, §9.2)
Store.ofEntities es : Option Store                          -- once per set of entities
isAuthorizedP cps req store : Except VmFailure Response    -- on a full program
decideP cps req store : Except VmFailure Decision          -- on a decision program
decideProg p req store : Except VmFailure Decision
compileSchema schema : Except String CompiledSchema         -- the compiled schema
checkRequest cs req : Bool                                  -- Cedar's validateRequest
checkEntities cs es : Bool                                  -- Cedar's entitiesMatchEnvironment
addActions cs es : Entities                                 -- es with the schema's actions it lacks
checkStore cs es : Except CheckError Store                  -- addActions, checkEntities, Store.ofEntities
isAuthorizedChecked cps cs req store : Except CheckError Response   -- checkRequest, then isAuthorizedP
decideChecked cps cs req store : Except CheckError Decision         -- checkRequest, then decideP
```

A policy set is compiled once per schema to one program of one kind: the full
program, for Cedar's whole [response](#def-response), or the decision program, for the
decision only ([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) Definition 2). The
program is correct for the requests of every request environment of the
schema ([`COMPILER_DESIGN.md`](COMPILER_DESIGN.md) Definition 1). `isAuthorizedP` and `decideP` return `wrongKind` on a set of the other
kind; in Rust the kind is a type parameter, so the call on the wrong kind does
not compile. The Rust counterpart of `isAuthorizedP` is `is_authorized`, and
`is_authorized_into` (on `Session`, and on `UncheckedPolicySet` and
`UncheckedSession` with the `internals` feature) is the same call writing into a `Response` the caller keeps
across requests, so that its vectors are not allocated per request
([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §6.9). `MultiPolicySet` runs several full
policy sets compiled for one schema on one request and returns Cedar's response on the
union of their policies, with global policy indices; it has the same `is_authorized` and
`is_authorized_into`, and `MultiSession` is its session; `UncheckedMultiPolicySet` and
`UncheckedMultiSession` are the forms without the schema checks, behind `internals` ([`MULTI_POLICY_SET.md`](MULTI_POLICY_SET.md)).
A [failure](#def-failure) (`VmFailure`: `outOfFuel`, `outOfMemory`, `fault`, `wrongKind`)
is never turned into a decision, since a forbid policy that failed could have
been satisfied.

### 1.4 Scope

Static policies, templates and links (§9), in cedarx-spec and cedarx; cedarz
rejects an artifact with templates. `cedarc relink` changes the links of an
artifact (§9.2); cedarx cannot. All extensions are
supported: decimal, datetime and duration as `Int64`s with their own tags and
opcodes, IP addresses as arena values with their own tag and opcodes.

### 1.5 Definitions

The definitions below fix the terms the documents use for the central concepts. A term is used with this
meaning only. [`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) and [`COMPILER_DESIGN.md`](COMPILER_DESIGN.md) have their own
numbered definitions, and §9 has Definitions 16 and 17.

<a id="def-components"></a>
**Definition 1 (Components).** *cedarc* is the compiler, *cedarx* the runtime and *cedarz* the symbolic
VM. Each has a Lean implementation, which the theorems are about, and some also a Rust one. cedarc has
*cedarc-spec* (the library `CedarcSpec`) and the Rust compiler `cedarc/`, whose executable is called
`cedarc`; the Lean executable `spec/Cli/Cedarc.lean` is also called `cedarc` and is named "the Lean
`cedarc`" where the two could be mistaken. cedarx has *cedarx-spec* (the library `CedarxSpec`, a stack VM
in Lean), called *the Lean VM*, and cedarx in Rust (`cedarx/`), called *the Rust VM*. cedarz has `CedarzSpec`
and `cedarz/`. "VM" without a qualifier names a Lean or Rust VM when the statement holds of both.

<a id="def-spec"></a>
**Definition 2 (Cedar Lean spec).** The *Cedar Lean spec* is the Lean model of Cedar in the `cedar-lean`
package of cedar-spec, at the commit pinned in `spec/lakefile.lean`: the evaluator `evaluate`, the
authorizer `isAuthorized` and the validator `validate` (§2). It defines what the theorems call Cedar's
behavior. `cedar-spec` names the repository and the pin only.

<a id="def-kernel"></a>
**Definition 3 (Kernel).** A *kernel* is one of the Rust crates `cedar-common-kernel`, `cedarx-kernel`,
`cedarz-kernel` and `cedarc-kernel` (the directories `*/kernel`). A kernel is verified with Verus for
absence of panics and termination, and translated with Charon and Aeneas to the Lean files of the
matching `*/verif` directory, where the theorems about it are proved
([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §6.1, [`CEDARC_RUST.md`](CEDARC_RUST.md) §1).

<a id="def-main-crate"></a>
**Definition 4 (Main crate).** The *main crate* of a component is its Rust crate outside the kernel
(`cedarx/src`, `cedarc/src`, `cedarz/src`). It is not translated to Lean. It converts inputs, builds the
kernel's arguments and calls the kernel. A *main-crate hypothesis* is a hypothesis of a theorem that states
what the main crate does at a kernel call: `MainCrateRequest`, `MainCrateStore`, `MainCrateOverlay`,
`MainCrateSliceRequest`, `LoadProg`, `LoadLinks`, `LoadIndex` and `LoadSliceProg`. Each is a Lean definition
of `cedarx/verif`, and that the main-crate code does what it states is tested, not proved (§3.5, `GUARANTEES.md` A5).

<a id="def-response"></a>
**Definition 5 (Response, decision, status).** A *response* is Cedar's `Response`: the decision, the
determining policies and the erroring policies. The *decision* is `allow` or `deny`. A *status* is the
value of one result slot of a program: `0`, `1` or `errStatus e` for a Cedar error `e`
([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) Definition 2).

<a id="def-failure"></a>
**Definition 6 (Error, failure, rejection).** An *error* is a Cedar evaluation `Error`, which a policy
raises and which `isAuthorized` reports in `erroringPolicies`. A *failure* is a `VmFailure` of a VM run:
`outOfMemory`, `fault`, `outOfFuel` or `wrongKind`. A *rejection* is a loader, a decoder or a check that
returns `Err` or `false` before any program runs, as `AuthzError::Invalid` does for a request that does
not conform. A failure is never turned into a decision (§1.3).

<a id="def-cesc"></a>
**Definition 7 (Compiled schema).** The *compiled schema* is the Lean `CompiledSchema`, the tables that
`compileSchema` builds from a schema: type nodes, and entries for entity types and actions (§4.1). Its
encoding is the file `.cesc` (`encodeSchema`, `cedarc --schema`).

<a id="def-schema-id"></a>
**Definition 8 (Schema id).** The *schema id* is the SHA-256 hash of the encoded tables of a compiled
schema. `cedarc` writes it into the header of the `.cesc` and into a metadata section of the artifact
([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §4.2). The loaders compare the two ids.

<a id="def-conform"></a>
**Definition 9 (Conform).** A request `req` and entities `es` *conform* to a schema when
`env ∈ schema.environments` and `InstanceOfWellFormedEnvironment req es env` hold for some `env`. This is
assumption A1 of [`GUARANTEES.md`](../GUARANTEES.md) and the hypotheses `hmem` and `hwf` of the theorems.

<a id="def-canonical"></a>
**Definition 10 (Canonical).** `req` and `es` are *canonical* when `InputsCanonical req es` holds: the
context, every attribute and tag value and the entity map are built as `Set.make` and `Map.make` build
them, sorted and without duplicates. This is assumption A2 (§3.4), a hypothesis of the unchecked
theorems. The checked theorems prove it (§3.4).

<a id="def-closed"></a>
**Definition 11 (Closed).** The entities `es` are *closed* when `es.Transitive` holds: if an entity `d₁`
of `es` has an ancestor `uid₂` that is an entity `d₂` of `es`, then the ancestors of `d₂` are ancestors of
`d₁`. This is assumption A3. It differs from `d.ancestors.WellFormed`, which says that the ancestor set
`d.ancestors` of an entity `d` is a set in the form `Set.make` produces; a theorem can take one and not the
other (§3.1, §4.2).

<a id="def-checked"></a>
**Definition 12 (Checked path).** The *checked path* is the Rust API of `PolicySet`, `Store` and `Session`
(and `MultiPolicySet`, `MultiSession`): the kernel's `check_request` and `check_entities` run on the decoded
compiled schema before a program runs, and a request or entities that fail them are rejected (§4). The
*unchecked path* is `UncheckedPolicySet`, `UncheckedStore` and `UncheckedSession`, behind the feature
`internals`, which run no check and take conformance as a precondition.

<a id="def-store"></a>
**Definition 13 (Store).** A *store* is the packed form of the entities that a VM reads: `Store` in Lean
(built by `Store.ofEntities es`), and in Rust a `SortedIndex` over a byte buffer, built by `build_index`
([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §5.3, §6.4). The *entities* `es` are Cedar's `Entities` map.

<a id="def-assumption"></a>
**Definition 14 (Assumption, gap, trusted component).** An *assumption* (A1 to A7 of
[`GUARANTEES.md`](../GUARANTEES.md)) is a condition on the inputs or on the main crate that a theorem needs.
In Lean it is a *hypothesis*, an argument of the theorem. A *gap* (G1, G2, …) is something no theorem covers.
A *trusted component* is code or a tool that a theorem relies on without a proof: Lean's type checker,
Aeneas, Verus and Z3, the hand-written models of the Aeneas library, and the main crates.

<a id="def-refinement"></a>
**Definition 15 (Refinement theorem).** A *refinement theorem* states that if a translated Rust kernel
function returns `ok y` on inputs related to the arguments of a Lean function, then `y` is related to the
Lean function's result. It is *partial*: it says nothing when the Rust function does not return. The
`rust_cedarc_*` theorems, the extension parser theorems (`decimal_parse_rel`, `ip_rel`,
`datetime_parse_rel`, `duration_parse_rel`) and the loader and check theorems are refinements
(`CEDARC_RUST.md` §1, §5). *Simulation* is reserved for the Lean-level theorems `PolicySim`, `ItemsSim`,
`ProgSim` and `FProgSim`.

## 2. Ground truth: the Cedar Lean spec

The Cedar Lean spec ([Definition 2](#def-spec)) is pinned in `spec/lakefile.lean` to commit `68abdbe1` of
cedar-spec (`cedar-lean`; toolchain `leanprover/lean4:v4.36.0`, batteries `v4.36.0`), the commit tagged
`v4.16.0` on `release/4.16.x`, the branch that matches cedar-policy 4.16 (`GUARANTEES.md` G1).
The definitions used:

- `Cedar/Spec/Expr.lean`: `Expr = lit | var | ite | and | or | unaryApp |
  binaryApp | getAttr | hasAttr | extHasAttr | set | record | call`; `and`/`or`
  short-circuit and yield a `Bool`.
  `UnaryOp = not | neg | isEmpty | like p | is ety`;
  `BinaryOp = eq | mem | hasTag | getTag | less | lessEq | add | sub | mul |
  contains | containsAll | containsAny`.
- `Cedar/Spec/Value.lean`: `Value = prim (bool|int|string|entityUID) | set |
  record | ext`; `Result α = Except Error α`; six `Error`s raised by `evaluate`, and `cstError`, raised only by the CST semantics of `Cedar.Frontend.Cst` (`evaluate_error_isAst`; the bytecode encoder rejects it); `int` is `Int64`.
- `Cedar/Spec/Evaluator.lean`: `evaluate : Expr → Request → Entities → Result Value`.
- `Cedar/Spec/ExtFun.lean`: `call : ExtFun → List Value → Result Value`;
  decimal, datetime and duration are `Ext` values backed by `Int64`.
- `Cedar/Spec/Entities.lean`: `Entities = Map EntityUID EntityData`,
  `EntityData = { attrs, ancestors, tags }`.
- `Cedar/Spec/Policy.lean`: `Policy.toExpr` lowers a static policy to one `Expr`.
- `Cedar/Spec/Authorizer.lean`: `isAuthorized` (forbid overrides permit, default deny).
- `Cedar/Validation/Validator.lean`: `validate ps schema`, which typechecks each
  policy once per request environment (`typecheckPolicyWithEnvironments`), and
  `Schema.environments`.

## 3. What is proven

The top-level theorems, by group. *Conform* ([Definition 9](#def-conform)) means an instance of an
environment of the schema (`InstanceOfWellFormedEnvironment`), *canonical* ([Definition 10](#def-canonical))
is `InputsCanonical`, and *closed* ([Definition 11](#def-closed)) is `es.Transitive`. The
end-to-end theorems of cedarx take closed entities; those of `CedarcSpec` and cedarz do not (§3.1).
The checked `_packed` and `_ctx` theorems of cedarx do not take `InputsCanonical` (§3.4).

| theorems | file | about | conclusion |
|---|---|---|---|
| `authorization_correct`, `decision_correct`, `decision_only_correct` | `CedarcSpec/Thm/Authorization.lean` | compiler and Lean VM | on conforming, canonical inputs, Cedar's response (or decision), or `outOfMemory` |
| `authorization_correct_t`, `decision_correct_t` | `CedarcSpec/Thm/Authorization.lean` | the same with templates | the same, on the static policies followed by the linked ones |
| `checked_authorization_correct`, `checked_decision_correct` and their `_t` variants | `CedarcSpec/Thm/CheckedAuthorization.lean` | the checked entry points | the same, with `checkRequest` and `checkEntities` in place of conformance |
| `validated_compiles`, `accepted_compiles`, `compiles_accepted`, `compilesT_accepted`, `acceptedT_compiles` | `CedarcSpec/Thm/Compilation.lean` | which sets compile | every set Cedar's validator accepts on a well-formed schema; exactly the sets `validatePolicies` accepts |
| `linkValid_iff`, `hasValidLink_iff`, `hasValidLink_iff_validate` | `CedarcSpec/Thm/Template.lean` | the link check | a link is accepted iff the linked policy passes `validatePolicy` |
| `linkTypes_iff`, `linkTypes_iff_validate` | `CedarcSpec/Thm/Template.lean` | the link types table (section 2) | a link passes the table lookup and the uid check iff it passes `linkValid`, iff the linked policy passes `validatePolicy` |
| `decodeSchema_encodeSchema`, `uidValidIn_iff`, `cesc_uidValid` | `CedarcSpec/Thm/SchemaDecode.lean` | the compiled schema (`.cesc`) | it decodes to the schema id and tables it was written from; the uid check on the tables is the compiler's (`slotUIDValid`) |
| `decompileSchema_compileSchema`, `typePoliciesC_eq`, `compileArtifactHC_eq`, `idIsTablesHash_tablesOf` | `CedarcSpec/Thm/SchemaDecompile.lean` | typing from a compiled schema (`.cesc`) | with `compileSchema schema = .ok cs`, the schema read back from `cs` is `schema`, so typing the policies from `cs` and compiling the artifact from `cs` are `typePolicies` and `compileArtifactH` on `schema`; `FromCompileSchema cs` is the only assumption of the first three, and `IdIsTablesHash` is also taken by the fourth (`CedarcSpec/Exec/Provenance.lean`) |
| `compileRelink_eq`, `relinked_ok_iff`, `compileRelink_compiles`, `compileRelink_unknown`, `compileRelink_collision`, `compileRelink_schemaId`, `compileRelink_noLinkTypes` | `CedarcSpec/Thm/Relink.lean` | `cedarc relink` | on an artifact that `cedarc` wrote for an input with templates and metadata with no section, with removed ids that are links and fresh added ids, relinking returns the bytes a compile of the relinked input writes, for any hash of the links digest; it fails on an unknown removed id, a reused id, another schema, or no section 2 |
| `end_to_end`, `end_to_end_decision` and their `_t` variants | `cedarx/verif/KernelProofs/EndToEnd.lean` | Rust kernel, from the artifact bytes | Cedar's response (or decision), or `OutOfMemory`, for both load paths |
| `end_to_end_checked`, `end_to_end_checked_decision` and their `_t` variants | `cedarx/verif/KernelProofs/CheckedEndToEnd.lean` | Rust kernel with the compiled schema | the same, with the kernel's checks in place of conformance |
| `end_to_end_checked_packed`, `end_to_end_checked_decision_packed` and their `_t` and `_decision_t` variants | `cedarx/verif/KernelProofs/CheckedEndToEnd.lean` | the same, stated from the packed request and store | a canonical request and a canonical store related to the packed ones exist, and the conclusion of `end_to_end_checked` holds for them; the hypotheses are `MainCrateRequestP`, `MainCrateStoreP` and `htr` (§3.4) |
| `end_to_end_proto`, `end_to_end_proto_decision` and their `_t` variants | `cedarx/verif/KernelProofs/ProtoLoad.lean` | Rust kernel with the protobuf store loader | the same, for the entities the protobuf bytes decode to |
| `end_to_end_proto_checked`, `end_to_end_proto_checked_decision` and their `_t` variants | `cedarx/verif/KernelProofs/ProtoLoad.lean` | Rust kernel with the compiled schema and the protobuf store loader | the same as `end_to_end_checked`, for the entities the protobuf bytes decode to |
| `end_to_end_proto_ctx`, `end_to_end_proto_checked_ctx` and their `_decision`, `_t` and `_decision_t` variants | `cedarx/verif/KernelProofs/ProtoLoad.lean` | the same, with the canonicity of the entities proved (`load_entities_canonical`) | the same, with `hctx : Canonical (.record req.context)` as the only canonicity hypothesis |
| `end_to_end_proto_checked_packed` and its `_decision`, `_t` and `_decision_t` variants | `cedarx/verif/KernelProofs/ProtoLoad.lean` | the same, stated from the packed request | a canonical request related to the packed one exists, and the conclusion of `end_to_end_proto_checked` holds for it |
| `end_to_end_proto_checked_preq` and its `_decision`, `_t` and `_decision_t` variants | `cedarx/verif/KernelProofs/ProtoLoad.lean` | the same, with the request from the protobuf loader `load_request` | the request that `Cedarx.Proto.request` decodes from the bytes `load_request` loaded exists, its context is canonical, and the conclusion of `end_to_end_proto_checked` holds for it; neither `MainCrateRequest` nor `MainCrateRequestP` is a hypothesis |
| `end_to_end_checked_preq` and its `_decision`, `_t` and `_decision_t` variants | `cedarx/verif/KernelProofs/CheckedEndToEnd.lean` | the same, with a packed store | as `end_to_end_checked_packed`, with the request that `Cedarx.Proto.request` decodes from the bytes `load_request` loaded in place of `MainCrateRequestP` |
| `end_to_end_overlay`, `end_to_end_overlay_decision` | `cedarx/verif/KernelProofs/OverlayEndToEnd.lean` | Rust kernel with entities added to the store for one request | Cedar's response (or decision), or `OutOfMemory`, for the store of the base plus the added entities with their closed ancestors, when `prepare_overlay` accepts them ([`ENTITY_OVERLAY_DESIGN.md`](ENTITY_OVERLAY_DESIGN.md)) |
| `end_to_end_overlay_checked`, `end_to_end_overlay_checked_decision` | `cedarx/verif/KernelProofs/OverlayChecked.lean` | the same with the compiled schema | the same, with the kernel's request check and `check_overlay` on the added entities in place of conformance |
| `overlay_agrees_with_rebuild`, `overlay_agrees_with_rebuild_decision`, and four `end_to_end_overlay_*proto*` variants | `cedarx/verif/KernelProofs/OverlayAgree.lean` | the overlay against `build_index` of the combined list | the same result as the existing theorems on the store built from the base and the added entities, for combined lists whose parent lists are closed; the `_proto` variants take the base from the protobuf loader |
| `end_to_end_many`, `end_to_end_many_union`, `end_to_end_many_checked`, `end_to_end_many_checked_packed`, `end_to_end_many_checked_preq` | `cedarx/verif/KernelProofs/ManyEndToEnd.lean` | Rust kernel on several full programs compiled for one schema | Cedar's response on the concatenated policy lists (`end_to_end_many`), or the union of the parts' results (`end_to_end_many_union`); with fewer than `2^32` policies in all ([`MULTI_POLICY_SET.md`](MULTI_POLICY_SET.md)) |
| `end_to_end_sliced`, `end_to_end_sliced_checked`, `end_to_end_sliced_t` (experimental) | `cedarx/verif/KernelProofs/SliceEnd.lean` | Rust kernel on a full program sliced to fixed principal, action or resource | for a request that agrees with the fixed UIDs, Cedar's response on all the policies, read through the kept indices ([`SLICING_DESIGN.md`](SLICING_DESIGN.md)) |
| `end_to_end_sliced_decision` (experimental) | `cedarx/verif/KernelProofs/SliceDecision.lean` | Rust kernel on a decision program sliced to fixed principal, action or resource, at `exec_prog_f` with the original fuel and one result slot | for a request that agrees with the fixed UIDs, either the sliced program writes no result slot (`keep` empty) and Cedar's decision is `deny`, or `exec_prog_f` leaves 1 in slot 0 exactly when Cedar allows (or fails with `OutOfMemory`). It ends at `exec_prog_f` and a read of slot 0, not at a kernel `decide` |
| `slice_matches_sound`, `slice_matches_complete` (experimental) | `cedarx/verif/KernelProofs/SliceEnd.lean` | the per-request check of a sliced set | it returns 0 exactly for the requests that agree with the fixed UIDs |
| `rust_cedarc_decompile`, `rust_cedarc_artifact_c` | `cedarc/verif/KernelProofs/SchemaDecompile.lean`, `EndToEnd.lean` | Rust compiler, `--trusted-cesc` | if `decompile_schema` of the tables returns a schema, it is related to the `decompileSchema` of the Lean tables, and the two kernel stages on it write the bytes of `compileArtifactHC`; neither theorem uses `FromCompileSchema` |
| `fullPolicySteps_run`, `decisionPolicySteps_run`, `decisionItemSteps_run`, `fullPolicySteps_sim`, `decisionPolicySteps_sim`, `decisionItemSteps_sim`, `policiesAll_inv`, `decisionCode_ok` | `CedarcSpec/OptPasses.lean`, `Thm/Authorization/StepsP.lean`, `Thm/Authorization/PolicyCorrect.lean` | optimization passes (`COMPILER_PASSES.md` §5) | the fixed sequences of the Lean compiler equal their lists of `Step`s; each sequence keeps the typing invariant and is `PolicySim` (level 0) or `ItemsSim` (level 1) to its input; the decision code of the rewritten items satisfies the same `BranchOK` as that of the original ones |
| `dedup_conj_refines`, `norm_step_refines`, `drop_dominated_refines`, `full_policy_rel`, `decision_policy_rel`, `decision_items_rel`, `full_code_rel_steps`, `decision_code_rel_steps`, `drop_nop_jumps_step_refines`, `prog_code_rel` | `cedarc/verif/KernelProofs/Rewrite.lean`, `Steps.lean` | Rust compiler, optimization passes | each Rust step function, and `steps.rs` called in its fixed order, refines the `run` of the Lean `Step` or of the list in `OptPasses.lean`, if it returns |
| `rust_cedarc_artifact`, `rust_cedarc_schema`, `rust_cedarc_relink` | `cedarc/verif/KernelProofs/EndToEnd.lean` | Rust compiler | for any hash `H`, on inputs related to the Lean ones, the bytes of the Rust kernel, if it returns, are those of `compileArtifactH`, `compileSchemaArtifact` after `tablesOf`, and `compileRelink`; with `H` SHA-256, the bytes the Lean `cedarc` writes, so the theorems above hold of them |
| `rust_cedarc_schema_total`, `rust_tables_of_total`, `compile_relink_total` | `cedarc/verif/KernelProofs/Totality.lean`, `TotalRelinkNameEnc.lean` | Rust compiler, converse | if `tablesOf` followed by `compileSchemaArtifact` (respectively `compileRelink`) returns bytes, the kernel functions return `ok (.Ok _)` with those bytes, under the size bounds of `GUARANTEES.md` §3. The files `TotalClone.lean`, `TotalWire*.lean`, `TotalLoad*.lean`, `TotalProg.lean`, `TotalAssemble.lean`, `TotalCanon.lean`, `TotalEq.lean`, `TotalLub.lean` and `TotalCaps.lean` state the same for single functions below `compileArtifactH`; `compileArtifactH` itself is not proved total |
| `rust_cedarc_accepted`, `rust_cedarc_authorization`, `rust_cedarc_decision`, `rust_cedarc_accepted_compiles` | `cedarc/verif/KernelProofs/EndToEnd.lean` | Rust compiler | `compilesT_accepted`, `authorization_correct_t`, `decision_correct_t` and `acceptedT_compiles` restated of the Rust output |
| `runSym_sound` | `CedarzSpec/Thm/Sound.lean` | Lean symbolic VM | on every concrete input consistent with the partial one, a leaf's guard holds, and each leaf whose guard holds gives the program machine's outcome |
| `run_sym_full_sound`, `run_sym_decision_sound` | `cedarz/verif/CedarzProofs/Artifact.lean` | Rust symbolic VM, from the artifact bytes | for a concrete input that is consistent with the partial one, conforms and is canonical, and when `run_sym` returns leaves, some leaf holds, and every leaf that holds gives the statuses of all the policies (`.full`) or the decision, as slot 0 (`.decision`). The theorems take no hypothesis that the entities are closed, and take the partial input through `InputR`, `ArenaOK` and `IndexSpec` |

§3.1 names the hypotheses; §3.5 lists what is not proven and what is trusted, and
[`GUARANTEES.md`](../GUARANTEES.md) lists the gaps in one place.

All theorems use only the axioms `propext`, `Classical.choice` and
`Quot.sound`. No `sorry`, `native_decide` or `bv_decide` is used. The Aeneas translations define
their recursive functions with `partial_fixpoint`: the theorems about the cedarx VM are total,
and the theorems about cedarc, cedarz and the loaders and checks are partial refinements ("if it
returns `ok`"), so termination of those functions rests on Verus (`GUARANTEES.md` G7), except for the
functions whose theorems of §4 and of `CEDARC_RUST.md` §3 conclude that they return `ok`.
`CedarcSpec/Axioms.lean`, `cedarx/verif/KernelProofs/Axioms.lean` and
`cedarc/verif/KernelProofs/Axioms.lean` check the
axioms of the top-level theorems with `#guard_msgs` on every build, and so do
`CedarzSpec/Axioms.lean` (`Cedarz.Thm.runSym_sound`),
`cedar-common/verif/CommonProofs/Axioms.lean` and
`cedarz/verif/CedarzProofs/Axioms.lean` (`run_sym_full_sound`, `run_sym_decision_sound`,
`schema_side`). §3.6 says how to check all of this.

### 3.1 The top-level theorems

The top-level theorems are stated in full in `CedarcSpec/Thm/` (`Authorization`,
`Evaluation`, `Compiler`, `Compilation`, `MergedTyping`, `SchemaCheck`,
`CheckedAuthorization`, `Size`, `Template`, `SchemaDecode`, `Relink`; index in
`CedarcSpec/Thm.lean`) and
`CedarxSpec/Thm/VM.lean`. Each is proved by citing lemmas of the directories
described in the component documents. The main result
(`CedarcSpec/Thm/Authorization.lean`) mentions only the executable functions
(`compileDecision`, `compilePolicySet`, `compileSetT`, `Store.ofEntities`,
`decideProg`, `isAuthorizedP`, `decideP`) and Cedar's spec.

Fix a policy set `ps`, a schema `schema`, a request `req`, entities `es`, and a
mode. Assume:

1. **Compilation succeeds.** `compileDecision ps schema = .ok p`, or `compilePolicySet ps schema kind
   mode = .ok cps` with `kind` `.full` (`authorization_correct`) or `.decision`
   (`decision_correct`). Each holds for every policy set that
   `validatePolicies` accepts with a well-formed schema
   (`accepted_compiles_decision`, `accepted_compiles`), and only for those
   (`compileDecision_accepted`, `compiles_accepted`). `validatePolicies` is
   Cedar's `validate` with the `impossiblePolicy` error accepted
   (`validatePolicy_iff`), so this includes every set the Cedar validator
   accepts (`validated_compiles_decision`, `validated_compiles`). The compiler
   does not run `validatePolicies`: its one typing pass `typePolicies` accepts
   the same sets (`typePolicies_ok_of_accepted`, `typePolicies_accepted`,
   `Thm/Compilation/Validated.lean`), and `validatePolicies` is defined for the
   statements (`Thm/Compilation/Spec.lean`). The full
   program has no block for a policy typed `false` by a safe typing in every
   environment (`falseEverywhere`, `COMPILER_DESIGN.md` §7); its result slot
   stays `0`. An impossible policy whose `false` typing is not safe keeps its
   block, since it can raise an error: `typeOfAnd` types `a && false` as
   `false` without checking `a`, and
   `permit(principal, action, resource) when { principal.age >= 18 && false }`
   raises `entityDoesNotExist` on a request whose principal is not in the
   entities, which `isAuthorized` reports in `erroringPolicies`.
2. **A1, conformance** ([Definition 9](#def-conform)).
   `env ∈ schema.environments` and `InstanceOfWellFormedEnvironment req es env`:
   Cedar's statement that the request and the entities conform to an
   environment of the schema. The program of `cps` is the same for every
   `env`.
3. **A2, canonical inputs** ([Definition 10](#def-canonical)). `InputsCanonical req es`: the context, every attribute and tag value, and the
   entity map have sorted, duplicate-free sets and maps, the form
   `Set.make`/`Map.make` produce. The theorem is false without it (§3.4).
4. **The store exists.** `Store.ofEntities es = some store` ([Definition 13](#def-store)).

The theorems of this list do not assume that `es` is closed ([Definition 11](#def-closed)): the Lean
`Store.ofEntities` computes no closure. The theorems about the Rust kernel below do (A3). Then:

    decision_only_correct :
      decideProg p req store = .ok (isAuthorized req es ps).decision ∨
      decideProg p req store = .error .outOfMemory
    authorization_correct :
      isAuthorizedP cps req store = .ok (isAuthorized req es ps) ∨
      isAuthorizedP cps req store = .error .outOfMemory
    decision_correct :
      decideP cps req store = .ok (isAuthorized req es ps).decision ∨
      decideP cps req store = .error .outOfMemory

`decision_correct` (on a set of kind `.decision`) and `decision_only_correct`
(on `compileDecision`'s program, the same program without the header) say
nothing about the determining or erroring policies, which the decision program
does not compute. The response of `authorization_correct` (on a set of kind
`.full`) is Cedar's whole response. The VM never runs out of fuel and never
faults on the program of a compiled set; `outOfMemory` happens only when the
working arena reaches `2^32` bytes (in the Lean VM; in the Rust VM a segment
holds at most `SEG_MAX` = 2^30 bytes, `cedarx/kernel/src/mem.rs`), or when a
program is beyond the limits of the format, which the Rust VM rejects at load
([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §4.5). On a set of the other kind,
`isAuthorizedP` and `decideP` return `wrongKind` (`authorization_wrongKind`,
`decision_wrongKind`).

In `cedarx/verif`, with A1 and A2 (§3.4), `es.Transitive` (A3), a successful
`build_index` on entries that describe `es`, `System.Platform.numBits = 64`,
and two [main-crate hypotheses](#def-main-crate) on the packing of the request and the store
(`MainCrateRequest`, `MainCrateStore`): `KernelProofs.EndToEnd.end_to_end`, the
kernel's `is_authorized` on the program that `decode_policy_set` reads from
the bytes of `compileArtifact ps schema .full`, as decoded (`PolicySet::from_bytes`) or with
the superinstructions of `fuse_program` (`PolicySet::from_bytes_with` with `optimize: true`;
[`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §6.8; the hypothesis `LoadProg` covers both), returns
`isAuthorized`'s response (the policy lists in order) or runs out of memory;
and `end_to_end_decision`, `decide` on the program read from the bytes of
`compileArtifact ps schema .decision`, with or without its superinstructions, returns its
decision. Both also state
that the decoded kind byte is the compiled one (`KIND_FULL`, `KIND_DECISION`),
which both constructors check. The constructors and `PolicySet::load` are in
the main crate: that they pass the decoded program, or
`fuse_program`'s result, to the kernel is stated by docstrings (`LoadProg`,
`end_to_end`, `PolicySet::load`), not proved (§3.5).
The two constructors are for different uses. `from_bytes` decodes and verifies
only, for a cold start or a few requests per load. `from_bytes_with` with `optimize: true`
makes the load longer to make each request shorter (the superinstructions, and
on a full set with templates the index of the links), for a set that serves
many requests (batches, long-lived sessions); the number of requests after which the longer load
pays back depends on the set ([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §6.8 gives it per benchmark).
`end_to_end_proto` and `end_to_end_proto_decision` replace `MainCrateStore` by
the kernel's protobuf loader `load_entities` on bytes that `Cedarx.Proto.entities`
decodes to `es` ([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §7.5). The loader's parsers of the
extension strings are those of `cedar-common-kernel`, proved equal to Cedar's, so `ExtAgree` is a
theorem (`KernelProofs.ProtoExpr.ext_agree`) and not a hypothesis. `end_to_end_proto_checked` and
its variants do the same to `end_to_end_checked`: the hypotheses of that theorem, with
`MainCrateStore` replaced as in `end_to_end_proto`. `end_to_end_checked` takes, in place of A1, the
kernel's `check_request` and `check_entities` returning `true` on the decoded compiled schema (§4); it keeps
A2 and A3 and adds that every ancestor set of `es` is well formed (`d.ancestors.WellFormed`). The
`_packed` variants drop A2 (§3.4). The `_preq` variants also replace `MainCrateRequestP` by
the kernel's protobuf loader `load_request` on the bytes of the request: the request is the one
`Cedarx.Proto.request` decodes (`load_request_correct`), and its context is canonical
(`load_request_canonical`).

**With entities added for one request** (`ENTITY_OVERLAY_DESIGN.md`). `UncheckedPolicySet::is_authorized_with_entities`
and `Session::is_authorized_with_entities` (feature `overlay`; and the `_into`, `decide_with_entities` and unchecked session forms) run a
request on a store of `es_b` plus at most 16 added entities `es_a`, packed behind the request, without
rebuilding the store. `KernelProofs.OverlayEndToEnd.end_to_end_overlay` is `end_to_end` for that run: with
A1 and A2 on the combined entities `es`, `es_b.Transitive`, `System.Platform.numBits = 64`, the
hypotheses of `end_to_end` on the request and the base, and `OverlayRun` (the base's `MainCrateStore` and
`build_index`, a successful `prepare_overlay` on the keys and direct parents of the added entities, and
`Overlays es_b es_a es`, which says `es` is the base plus the added entities with their ancestors), the
kernel's `is_authorized` over the overlay returns `isAuthorized`'s response on `es` or runs out of memory.
`prepare_overlay_spec` proves the closure of the ancestors, and `overlay_transitive` that `es` is transitive,
so the closure is not assumed. `end_to_end_overlay_decision`, the `_checked` forms (which add `check_overlay_sound`
and `checkEntities_union`), the `_proto` forms and `overlay_agrees_with_rebuild` (the overlay and `build_index` of the
combined list agree, for closed parent lists) have the same shape. The one new hypothesis is
`MainCrateOverlay`: the main crate packed the added entities' attributes and tags after the request, and wrote
their keys, their direct parents' keys and the record addresses into the `KEntities` it passed to
`prepare_overlay` (§3.5). An added entity may not have an added entity among its direct parents (rule 9); one
that does is refused with `EntitiesError::ParentIsAdded`. Not proved: that every input without a violated rule
is accepted (the completeness of `prepare_overlay` and of the overlay schema check;
[`ENTITY_OVERLAY_DESIGN.md`](ENTITY_OVERLAY_DESIGN.md) §7.3 states the missing lemmas). It concerns spurious refusals, which never reach the VM; the differential tests of
`cedarx-integration/tests/overlay.rs` check it on samples. The overlay methods refuse sets with templates and are not
defined on `MultiSession`, `evaluate` or `Memoized`.

**Sliced to fixed request variables** (experimental, feature `slicing`, `SLICING_DESIGN.md`). `SlicedPolicySet`
(and `UncheckedSlicedPolicySet`) load a full artifact for a host that always serves the same principal, action or
resource: the kernel's `slice_program` rewrites the scope tests on the fixed variables (and a `pshbool; jmpfal`
pair to the jump it takes), drops the instructions no request with those UIDs can reach and the policies whose result
slot is then never written, does not copy a `jmp` that has no copied instruction between it and its target (the `jmp`
that a dropped scope test leaves would otherwise stay, one per dropped policy), and renumbers the rest. `KernelProofs.SliceEnd.end_to_end_sliced` is `end_to_end` for that program, with the fuel of the
original program (`is_authorized_f`): for a request that agrees with the fixed UIDs, the decision, the
determining and the erroring policies are Cedar's on all the policies, read through the kept indices
(`SlicedAuthzPost`, `SlicedOrdered`). `end_to_end_sliced_checked` and `end_to_end_sliced_t` have the same shape.
`slice_matches_sound` and `slice_matches_complete` say that the per-request check returns 0 exactly for the
requests that agree; any other request is refused with `AuthzError::InvalidForSlice` before the VM runs. The
guarantee says nothing about those requests. `SlicedDecisionSet` (and `UncheckedSlicedDecisionSet`) slice a
decision artifact the same way: `slice_program` runs on the decision program with a one-byte effects vector, the
policy table is not filtered, and `decide` runs the sliced program with `exec_prog_f` at the original fuel and
reads result slot 0. `KernelProofs.SliceDecision.end_to_end_sliced_decision` is composed from `slice_run` and the
decision path of `end_to_end_decision`. It is stated at `exec_prog_f` plus the read of slot 0, not at a kernel
`decide`: the kernel has no `decide_f`, and adding one means a Verus run and a new Aeneas extraction. If no permit
survives the slice, the sliced program writes no result slot (the theorem's first case, where Cedar's decision is
`deny`) and the main crate returns `Deny` without running it. A decision set with templates is loaded unfiltered
and runs as `decide` at the program's own length, which is `end_to_end_decision_t`; there is no new theorem for
it. There is no `_checked` variant of the sliced decision theorem. Not proved: filtering of template sets (they
load unfiltered), `MultiPolicySet`, `reload`, the overlay and `evaluate` on a sliced set, and the order of the
schema check and the slice check in the main crate.

**With templates** (§9). The input is a `TInput` `inp` (static policies,
templates, links), and the reference is `isAuthorized` of `inp.statics ++ lps`,
where `inp.linked = .ok lps` are the linked policies of the links. In
`CedarcSpec/Thm/Authorization.lean`, with A1, A2 and the store hypothesis (items 2 to 4 above):

```lean
theorem authorization_correct_t {inp : TInput} {schema : Schema} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (hcps : compileSetT inp schema .full mode = .ok cps) (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    ∃ lps, inp.linked = .ok lps ∧
      (isAuthorizedP cps req store = .ok (isAuthorized req es (inp.statics ++ lps)) ∨
       isAuthorizedP cps req store = .error .outOfMemory)
theorem decision_correct_t {inp : TInput} {schema : Schema} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (hcps : compileSetT inp schema .decision mode = .ok cps) (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    ∃ lps, inp.linked = .ok lps ∧
      (decideP cps req store = .ok (isAuthorized req es (inp.statics ++ lps)).decision ∨
       decideP cps req store = .error .outOfMemory)
```

`checked_authorization_correct_t` and `checked_decision_correct_t`
(`Thm/CheckedAuthorization.lean`) replace A1 by `checkRequest` and
`checkEntities`, as `checked_authorization_correct` does. In
`Thm/Compilation.lean`, the static part is unchanged and the accepted inputs
are characterized:

```lean
theorem compileSetT_static {inp : TInput} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    (ht : inp.templates = []) (hl : inp.links = []) :
    compileSetT inp schema kind mode = compilePolicySet inp.statics schema kind mode
theorem compileArtifactT_static {inp : TInput} {schema : Schema} {kind : Kind}
    {md : Wire.Metadata} {ld : ByteArray} (ht : inp.templates = []) (hl : inp.links = []) :
    compileArtifactT inp schema kind md ld = compileArtifact inp.statics schema kind md
theorem compileSetT_main {inp : TInput} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (h : compileSetT inp schema kind mode = .ok cps) :
    ∃ c lps, compilePolicySet inp.statics schema kind mode = .ok c ∧ inp.linked = .ok lps ∧
      cps.kind = c.kind ∧ cps.prog = c.prog ∧
      cps.policies = c.policies ++ lps.map fun p => (p.id, p.effect)
theorem compilesT_accepted {inp : TInput} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (h : compileSetT inp schema kind mode = .ok cps) :
    schema.validateWellFormed = .ok () ∧ validatePolicies inp.statics schema = .ok () ∧
      (∀ x ∈ inp.templates, hasSlot x.2 = true ∧ hasValidLink x.2 schema = true) ∧
      ∃ lps, inp.linked = .ok lps ∧ ∀ p ∈ lps, validatePolicy p schema = .ok ()
theorem acceptedT_compiles {inp : TInput} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    {lps : Policies} (hw : schema.validateWellFormed = .ok ())
    (hs : validatePolicies inp.statics schema = .ok ())
    (ht : ∀ x ∈ inp.templates, hasSlot x.2 = true ∧ hasValidLink x.2 schema = true)
    (hl : inp.linked = .ok lps) (hv : ∀ p ∈ lps, validatePolicy p schema = .ok ()) :
    ∃ cps, compileSetT inp schema kind mode = .ok cps
```

`compileSetT_main` is the condition on the static program: on a set with
templates it is the program `compilePolicySet` builds from the static policies
alone, with their pruning by environment. `Thm/Template.lean` has the lemmas
the proof adds to the chain of §3.2: `link_stat` (the status of a linked
policy is that of `trueified t` if the slot tests `linkTests t σ req es` hold,
and `0` otherwise, with no typing hypothesis), `live_not_failEnvs` (a valid
link whose tests hold on a request of `env` has `env ∉ failEnvs t schema`), and
`hasValidLink_iff`, `hasValidLink_iff_validate`:

```lean
theorem hasValidLink_iff (t : Template) (schema : Schema) :
    hasValidLink t schema = true ↔ ∃ σ, linkValid t σ schema = true
theorem hasValidLink_iff_validate (t : Template) (schema : Schema) (id : PolicyID) :
    hasValidLink t schema = true ↔
      ∃ σ p, t.link? id σ = .ok p ∧ validatePolicy p schema = .ok ()
```

In `cedarx/verif`, `KernelProofs.EndToEnd.end_to_end_t` and
`end_to_end_decision_t` are `end_to_end` and `end_to_end_decision` on the bytes
of `compileArtifactT`. They add one hypothesis, `LoadLinks` (the counterpart of
`LoadProg`), which relates the links the policy set keeps to the decoded ones,
and conclude, for some `lps` with `inp.linked = .ok lps`, that
`authz.is_authorized` returns the response of `isAuthorized` on
`inp.statics ++ lps` (the permit, forbid and erroring lists by policy id) or
runs out of memory.
`end_to_end_decision_t` has a second hypothesis, `links.link_index flk = .ok
lx` (the index of the links that `PolicySet::load` builds, §9.5), and
concludes, for `authz.decide Index.EI fp flk lx …`, that any error is
`OutOfMemory` and that on `Ok allow`, `allow = true ↔
(isAuthorized req es (inp.statics ++ lps)).decision = .allow`.
`end_to_end_decision` holds for every index, which `decide` does not read on a
set without templates.
`end_to_end_t` has a second hypothesis too, `LinksEnd.LoadIndex flk lx`: the
index of the links is either without buckets (`PolicySet::from_bytes`, with
which `link_statuses` tests every link) or `link_index` of `flk`
(`PolicySet::from_bytes_with` with `optimize: true`, with which it tests the links of the
request's buckets, §9.5). `end_to_end` holds for every index.
`CheckedEndToEnd.end_to_end_checked_t`, `end_to_end_checked_decision_t`,
`ProtoLoad.end_to_end_proto_t`, `end_to_end_proto_decision_t`,
`end_to_end_proto_checked_t` and `end_to_end_proto_checked_decision_t` are the
checked and protobuf variants, with the hypotheses of `end_to_end_checked` and
`end_to_end_proto`. All of these are guarded in `CedarcSpec/Axioms.lean` and
`cedarx/verif/KernelProofs/Axioms.lean`.

**Several programs** ([`MULTI_POLICY_SET.md`](MULTI_POLICY_SET.md)). In
`cedarx/verif`, `KernelProofs.ManyEndToEnd.end_to_end_many` is about
`authz.is_authorized_many`, the kernel function of `MultiPolicySet`, on a `Parts` instance
whose parts `parts` are each loaded from the bytes `cedarc` wrote for one `schema` and a
policy list (`PartFrom schema`: the hypotheses of `end_to_end` or of `end_to_end_t` for that
artifact, by either load path), with fewer than `2^32` policies in all:

```lean
theorem end_to_end_many … (hcount : PI.count s = Result.ok n) (hn : n.val = parts.length)
    (hpart : ∀ (i : Std.Usize) (h : i.val < parts.length), PI.part s i = Result.ok (some parts[i.val]))
    (hfrom : List.Forall₂ (PartFrom schema) parts pss) (htot : pss.flatten.length < 2^32)
    … (the request and store hypotheses of end_to_end) :
    ∀ wk stack refs fields res tres pp pf pe permits forbids erroring,
      authz.is_authorized_many Index.EI PI s bf rq vars ix wk stack refs fields res tres pp pf pe
        permits forbids erroring ⦃ r =>
          Authz.AuthzPost pss.flatten req es (toAuthzOut r) ∧
          Authz.OrderedPost pss.flatten req es (toAuthzOut r) ⦄
```

That is, the response of `isAuthorized req es pss.flatten`, in order, with index `k` the
policy `k` of `pss.flatten`, or `OutOfMemory`. `end_to_end_many_union` states it through
`Cedarc.Thm.isAuthorized_flatten` (`spec/CedarcSpec/Thm/Union.lean`): the decision is allow
iff no part has a satisfied forbid and some part has a satisfied permit, and the
determining and erroring policies are the unions of the parts'. `end_to_end_many_checked`
has the hypotheses of `end_to_end_checked` instead of the instance hypothesis. No
hypothesis says the policy ids are distinct; `MultiPolicySet::new` rejects duplicated ids
anyway. These are guarded in `cedarx/verif/KernelProofs/Axioms.lean`, and the lemmas of
`Thm/Union.lean` in `CedarcSpec/Axioms.lean`.

**Outputs of `cedarc`, and relinking** (§9.2, §9.6). `cedarc` writes
`compileArtifactH inp schema kind md H` (`Exec/Authorizer.lean`): `compileSetT`,
then the bytes with the link types section (section 2, `linkTypesSection`) added to
the metadata and the links digest `H (Wire.linksDigestInput cps)`, where `H` is
SHA-256 in `cedarc`. In `Thm/Compilation.lean`, it is `compileArtifact` without
templates, and `compileArtifactT` with some digest otherwise, so every `_t`
theorem above applies to what `cedarc` writes:

```lean
theorem compileArtifactH_static {inp : TInput} {schema : Schema} {kind : Kind}
    {md : Wire.Metadata} {H : ByteArray → ByteArray} (ht : inp.templates = []) (hl : inp.links = []) :
    compileArtifactH inp schema kind md H = compileArtifact inp.statics schema kind md
theorem compileArtifactH_T {inp : TInput} {schema : Schema} {kind : Kind}
    {md : Wire.Metadata} {H : ByteArray → ByteArray} {b : ByteArray}
    (h : compileArtifactH inp schema kind md H = .ok b) :
    ∃ lt ld, linkTypesSection inp schema = .ok lt ∧
      compileArtifactT inp schema kind { md with sections := md.sections ++ lt } ld = .ok b
```

Section 2 holds, per template, `linkTypes t schema`: the lists of slot types
(principal first) with which a link passes items 2 and 3 of the link check
(§9.3). `linkTypeCheck tys t σ schema` is the check from such a table: the slot
uids are valid (`slotsValid`) and their types are in `tys`. In
`Thm/Template.lean`:

```lean
theorem linkTypes_iff (t : Template) (σ : SlotEnv) (schema : Schema) :
    linkTypeCheck (linkTypes t schema) t σ schema = true ↔ linkValid t σ schema = true
theorem linkTypes_iff_validate {schema : Schema} {t : Template} {id : PolicyID} {σ : SlotEnv}
    {p : Policy} (hp : t.link? id σ = .ok p) :
    linkTypeCheck (linkTypes t schema) t σ schema = true ↔ validatePolicy p schema = .ok ()
```

The validity of a slot uid comes from the compiled schema (`.cesc`, §4).
`Schema.decodeSchema` (`Exec/SchemaDecode.lean`) is its reference decoder, and
`uidValidIn cs u` the uid check on the decoded tables. In
`Thm/SchemaDecode.lean`:

```lean
theorem decodeSchema_encodeSchema {id : ByteArray} {cs : CompiledSchema} {b : ByteArray}
    (h : encodeSchema id cs = .ok b) : decodeSchema b = .ok (id, cs)
theorem uidValidIn_iff {schema : Schema} {cs : CompiledSchema}
    (h : compileSchema schema = .ok cs) (u : EntityUID) :
    uidValidIn cs u = slotUIDValid u schema
```

`compileRelink H art cesc A R` (`Exec/Relink.lean`, `cedarc relink`) takes an
artifact `art`, the compiled schema `cesc` of its schema, links `A` to add and
the ids `R` of links to remove. It removes the links of ids in `R`, checks
each link of `A` with section 2 and `uidValidIn`, appends the rows of `A`, and
writes the links section, the header and the digest again; the policy table,
the main program, the template blocks and the forbids program are copied as
bytes. The relinked input is `I.relinked A R`, `I` with the links
`I.links.filter (fun l => !R.contains l.id) ++ A`. `RemovesLinks I R` says
that every id of `R` is the id of a link of `I`; `FreshIds I R A` that the ids
of `A` are pairwise distinct and none is the id of a static policy, a template
or a kept link of `I`. In `Thm/Relink.lean`:

```lean
theorem compileRelink_eq {I : TInput} {schema : Schema} {kind : Kind} {md : Wire.Metadata}
    {H : ByteArray → ByteArray} {art cesc : ByteArray} {cs : Schema.CompiledSchema}
    {A : TemplateLinkedPolicies} {R : List PolicyID}
    (hmd : md.sections = []) (hc : compileArtifactH I schema kind md H = .ok art)
    (ht : I.templates ≠ [])
    (hcs : Schema.compileSchema schema = .ok cs) (hk : Schema.encodeSchema md.schemaId cs = .ok cesc)
    (hR : RemovesLinks I R) (hA : FreshIds I R A) :
    ∀ out, compileRelink H art cesc A R = .ok out ↔
      compileArtifactH (I.relinked A R) schema kind md H = .ok out
theorem relinked_ok_iff {I : TInput} {schema : Schema} {kind : Kind} {md : Wire.Metadata}
    {H : ByteArray → ByteArray} {art : ByteArray} {A : TemplateLinkedPolicies} {R : List PolicyID}
    (hc : compileArtifactH I schema kind md H = .ok art) :
    (∃ cps, compileSetT (I.relinked A R) schema kind = .ok cps) ↔
      ∀ a ∈ A, LinkAcceptable I schema a
```

`LinkAcceptable I schema a` says that `a` names a template `x` of `I` (the
first of its id), binds the slots of `x` (`link?` succeeds), and passes
`linkValid`. In words, `compileRelink_eq` says that relinking is compiling:
on an artifact `cedarc` wrote for an input with templates and metadata with no section, with removed ids that are links and fresh added
ids, a relink returns exactly the bytes `cedarc` would write for the relinked
input, and it fails exactly when that compile fails. By `relinked_ok_iff`,
the relinked set compiles exactly when every added link is acceptable; the
encoding can still fail apart from that (a hash that is not 32 bytes, or a
count or length that does not fit in a `u32`). The equality holds
for every `H`, so it does not depend on SHA-256. `compileRelink_compiles` then
gives the output as the bytes of `compileArtifactT` on `I.relinked A R`, so
`authorization_correct_t`, `decision_correct_t`, their checked variants and
`end_to_end_t` with its five variants apply to a relinked artifact unchanged.
The other four say that a relink fails on an id to remove that is not a link,
on an added id that is not fresh, on an artifact without section 2, and on a
compiled schema with another schema id. The metadata `md` is the same on both
sides of `compileRelink_eq`: a relink keeps the input hash of `art`, while a
new `cedarc` run hashes its own input file (`BYTECODE_DESIGN.md` §4.2).

What is tested and not proved about templates and relinking: `TInput.ofProto` (the reading
of Cedar's protobuf `PolicySet`), the links digest (`Cli/Sha256.lean` in the Lean `cedarc`, the
`sha2` crate in the Rust one), the
link generation of the Rust tests, the reading of the links file and of the
`--remove` ids by `cedarc relink`, and the agreement of the main crate's
`PolicySet::load` with `LoadLinks` (§3.5). The Rust tests compare cedarx on the
bench case with templates (`tax_preparer`) against cedar-policy, and relinked artifacts
against fresh compiles (§5).

The other top-level theorems:

- `vm_correct` (`CedarcSpec/Thm/Evaluation.lean`): for the program compiled
  from the merged typing of an expression `x` and an environment in which `x`
  typechecks and whose typing of `x` is one of the merged ones, with
  A1, A2 and the store hypothesis, if `evaluate` returns `v` the VM returns a cell holding
  `erase v`, and if `evaluate` returns an error other than `typeError` the VM
  returns that error; in both cases it may instead return `outOfMemory`.
- `compiler_correct` (`CedarcSpec/Thm/Compiler.lean`): the compiled expression,
  run in `InstrSem` for `c.instrs.size` steps, returns `.ok (erase v)`, or
  `.err e` when `evaluate` returns an error `e ≠ typeError`.
- `vm_simulates_prog`, `vm_simulates_isa`, `executable_eq_semantics`
  (`CedarxSpec/Thm/VM.lean`): the Lean VM implements the program machine and
  the instruction semantics ([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §7.2).
- `compile_total`, `validated_compiles`, `validated_compiles_decision`
  (`CedarcSpec/Thm/Compilation.lean`): the validated policy sets compile
  ([`COMPILER_DESIGN.md`](COMPILER_DESIGN.md) §11.2). They are about `compilePolicySet`;
  `compileArtifact` can still fail on the limits of the format ([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §4.5).
- `atype_agrees`, `mergedIn_typechecks` (`CedarcSpec/Thm/MergedTyping.lean`):
  the merged typing computes Cedar's `typeOf` in every environment.
- `atype_congr`, `atypeC_eq`, `mergedInC_eq` (`CedarcSpec/Thm/MergedTyping/Classes.lean`): the typing of
  a node depends on the environment only through the request-type fields its variables name, and the
  typing pass, which types one environment per class of environments, is `mergedIn` over all the
  environments ([`COMPILER_DESIGN.md`](COMPILER_DESIGN.md) §3). `atype_all_c_rel`, `merged_in_all_c_rel`
  and `type_policies_rel` (`cedarc/verif/KernelProofs`) relate the Rust kernel's class walk to it.
- `full_size`, `decision_size`, `environments_le` (`CedarcSpec/Thm/Size.lean`):
  worst-case bounds on the number of instructions, at most linear in the size
  of the policies times the number `E` of request environments, with `E` at
  most quadratic in the schema ([`COMPILER_DESIGN.md`](COMPILER_DESIGN.md)
  §12).
- `checkRequest_iff`, `checkEntities_iff`, `checked_instance`,
  `checked_authorization_correct`, `checked_decision_correct`,
  `checked_store_authorization_correct`, `checked_store_decision_correct`,
  `end_to_end_checked`, `end_to_end_checked_decision`,
  `end_to_end_proto_checked`, `end_to_end_proto_checked_decision`: the checks of the
  inputs against the schema (§4).
- `runSym_sound` (`CedarzSpec/Thm/Sound.lean`) and, for the Rust kernel,
  `CedarzProofs.run_sym_full_sound` and `run_sym_decision_sound`
  (`cedarz/verif`): the symbolic VM on a partial input, against the program
  machine and Cedar on every concrete input consistent with it
  ([`symbolic-vm-design.md`](symbolic-vm-design.md) §10, §12).

### 3.2 The proof chains

    evaluate —compiler_correct→ InstrSem.run —vm_simulates_isa→ runFull
    isAuthorized —responseOf_stat— statuses —FullPath.codeOf_exec→ Code.exec
        —assembleProg_correct→ ProgSem.prun —vm_simulates_prog→ runProgFull
    (isAuthorized …).decision —DecisionPath.codeOf_exec→ Code.exec
        —assembleProg_correct→ ProgSem.prun —vm_simulates_prog→ runProgFull

(`vm_simulates_isa` is proved by `run_sim_size`, `vm_simulates_prog` by
`prog_sim`, through `semRunProg`. `assembleProg_correct` is `assemble_correct`
followed by the level 4 steps, `progCode_ok`, and `IR.prun_fwd`, which brings the
fuel back to the number of instructions: the assembled program only jumps forward,
`IR.assemble_forward`.)

For the Rust VM, `ProgSem.prun —exec_prog_correct→ exec_prog` takes the place
of the last step, `decode_policy_set_correct` connects the bytes of the
artifact to the program, and `loadProg_correct` (`fuse_program_correct` on the path with
the optims) the program to the one that runs ([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §7.4).

### 3.3 From conformance to the VM relation

`envRel_of_instance` (`CedarcSpec/Thm/Evaluation/InputOK.lean`) derives the
VM's input relation `EnvRel` from `InstanceOfWellFormedEnvironment` and
`InputsCanonical`. `inputOK_of_instance`: a `Canonical` value with
`InstanceOfType env v τ` is `InputOK` (`EraseNodup` and `RecSorted`), by
induction on the derivation. The elements of a canonical set are strictly
sorted, hence distinct, and are instances of one type, so `erase_inj` keeps
them distinct after erasure.

### 3.4 `InputsCanonical`: where it is a hypothesis and where we prove it

Cedar's typing says nothing about sortedness or duplicates. `InstanceOfType` on
sets and records is stated through membership and `find?`, so with `a < b` the
contexts `{s: Set.mk [a, b]}` and `{s: Set.mk [b, a]}` are both instances of
the same type. Cedar's `==` is structural (derived `DecidableEq` on `Set`), so
`context.s == [a, b]` is true on the first and false on the second. `erase`
rebuilds sets with `Set.make`, so the VM receives the same context in both
cases and returns `true` for both. The hypothesis holds for any input built
with `Set.make` and `Map.make`.

We prove that on the checked entry points the inputs are canonical, from properties of the packed
inputs. The kernel packer accepts a value only if the fields of each record are strictly increasing in
bytes (`pack_value_in_sorted`, `PackExists.lean`), and the packer's sets are sets of their elements.
From a packed value with the hypothesis `PW` we construct a canonical Cedar value related to it
(`vr_exists`). `PW` says that strings, field names and ids are UTF-8, that the type bytes of an
entity UID encode a `Name`, and that the fields of an IP address are in range. It is a property of the
output of the main-crate conversion that we do not prove. For `MainCrateRequestP` (the packed request
satisfies `PW`) and `MainCrateStoreP` (the store comes from `PackStore`, its records satisfy `PW`, and
the keys of the index are UID keys), `request_exists` and `store_exists` give a canonical request `req`
with `MainCrateRequest` and a canonical entity map `es` with `MainCrateStore`. The
`end_to_end_checked*_packed` theorems and `end_to_end_many_checked_packed` take these two
hypotheses and `htr : ∀ es, MainCrateStore es bf fe → es.Transitive` (A3 for every related store). They conclude
that such `req` and `es` exist, are canonical, and satisfy the conclusion of the unpacked theorem.
On the protobuf path the entities are those of the decoder. We prove `load_entities_canonical`: if
`load_entities` accepts the bytes that `Cedarx.Proto.entities` decodes to `es`, then `es` is canonical
and its ancestor sets are well formed. The `_ctx` theorems use it and take only
`hctx : Canonical (.record req.context)`. The `end_to_end_proto_checked*_packed` theorems obtain the
request from `MainCrateRequestP` as well. The `_preq` theorems obtain it from the bytes of the request:
`load_request_correct` proves `MainCrateRequest` of the request that `proto::load_request` packs, and
`load_request_canonical` that its context is canonical, so `MainCrateRequestP` and its `PW` are not
needed for the request.

A2 stays a hypothesis of the theorems that quantify over Cedar-level inputs. In `end_to_end*` and
`end_to_end_proto*`, `hwf : InstanceOfWellFormedEnvironment req es env` is about one fixed Cedar
request, so the request cannot be existentially quantified. The overlay and sliced theorems
(`experimental`) would need their own existence argument for the combined or sliced store. In
`run_sym_full_sound` and `run_sym_decision_sound` the concrete inputs are arbitrary inputs consistent
with a partial input, with no packed counterpart. The theorems of `CedarcSpec` and `cedarc/verif` are
about Cedar values.

### 3.5 Not proven, and trusted

[`GUARANTEES.md`](../GUARANTEES.md) lists the gaps with their sizes and the assumptions of the
theorems. This section has the detail of what each trusted part does.

- That `InputsCanonical` holds for the inputs of the unchecked theorems and of cedarz (A2).
- Requests in no environment of the schema: the VMs do not check conformance;
  the [checked path](#def-checked) does (§4). Not proved: that the entities are closed
  and that the ancestor sets of a frontend's entities are well formed (A3), and that the artifact and the
  compiled schema come from the same schema (`PolicySet` compares their [schema ids](#def-schema-id),
  hashes that `cedarc` writes, [`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §4.2).
  The kernel's input checks are proved sound and complete from the decoded
  schema tables (§4). `decode_schema` returns `Ok` on what `encodeSchema`
  writes (`decode_schema_complete`, below).
- In Rust: the [main-crate](#def-main-crate) conversions, the JSON entity loader, the
  action entities that the store loaders add (§4.1; the theorems are
  about the store with them, so what is tested is that it is the store
  cedar-policy builds with the schema), the
  completeness of `decode_policy_set` on artifacts with templates, of the entity and request layers of the
  protobuf loader above its size bounds, and of `compileArtifactH` in the kernel of `cedarc`
  (§4, "Completeness not proved"), and the agreement of
  the restated protobuf decoder with cedar-spec's
  ([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §7.6). The extension parsers
  (`decimal`, `ip`, `datetime`, `duration`) are not in this list: every caller,
  the JSON and protobuf loaders, `cedar::value` and `IpNet::parse` in the main
  crate, and `cedarc`, calls the parsers of `cedar-common-kernel`
  (`cedar-common/kernel/src/ext`), each proved equal to Cedar's Lean parser
  (`cedar-common/verif/CommonProofs`: `decimal_parse_rel`, `ip_rel`,
  `datetime_parse_rel`, `duration_parse_rel`). What the main crate adds is the
  dispatch on the function name and `offset`, tested against cedar-policy in
  `cedarx/tests/ext_parsers.rs`. The parsers are proved equal to Cedar's in both directions: on `ok w`, `w` and
  Cedar's result are both `none` or both the same value (`*_rel`); if Cedar's parser returns a value on
  `b[o..q]`, the kernel's returns `ok (some w)` with that value (`decimal_parse_complete`, `ip_complete`,
  `datetime_parse_complete`, `duration_parse_complete`); and each returns `ok` on every input with
  `o ≤ q ≤ b.length` (`decimal_parse_total`, `ip_total`, `datetime_parse_total`, `duration_parse_total`).
- In Lean: the artifact round trip of the `cedarx-spec` executable
  (`Cli/Decode.lean`). The Lean theorems are about what `compilePolicySet`
  returns in memory; the Rust theorems start from the bytes of
  `compileArtifact`.
- Trusted: Lean's type-checking kernel, the definitions of the Cedar Lean spec, and the definitions the
  statements mention (`compilePolicySet`, `Store.ofEntities`, `isAuthorizedP`,
  `decideP`, `runProgFull`), which are the functions the tests and the bench
  run. For Rust, also Charon, Aeneas and its library models (with the models
  of `cedarx/verif/Kernel/FunsExternal.lean` and
  `cedarz/verif/CedarzKernel/FunsExternal.lean`, three each, and the five of
  `cedarc/verif/Kernel/TypesExternal.lean` and `FunsExternal.lean`, among them `Rc T := T`), Verus and Z3, and the `proof!` erasure macro
  ([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §7.6).
- Trusted for Rust: the main crate (`cedarx/src`) is not translated. Its link
  to the theorems is the main-crate hypotheses and docstrings:
  `PolicySet::load` and its two constructors to `Fuse.LoadProg` and the kind
  byte, and the arguments that `end_to_end`'s docstring lists as choices of
  the arguments (the program, the effect bytes, the store segment, the
  `Entities` instance). The instance is `impl Entities for Store`, which
  forwards to `SortedIndex`, or, when the program reads the principal's or the
  resource's entity and the store has at least `HINTED_MIN` = 48 entries,
  `store::Hinted`, whose `entity` returns what `SortedIndex::entity_hint`
  returns and whose other methods forward. `entity_hint` returns, for every
  hint, what `Index.EI`'s `entity` returns
  (`KernelProofs.Index.entity_hint_eq`), so the table of hints is not trusted.
  Trusted is that `Hinted::entity` returns what `entity_hint` returned, which
  its docstring states, since the main crate is not translated; the writes to
  the table through `Cell`s then do not change any answer, and the kernel sees
  an `Entities` instance whose answers depend only on the store. `Store::from_cedar` and `cedar::request_protobuf`
  encode the cedar-policy value with `Protobuf::encode` and the kernel loaders read the bytes, so the
  theorems of the protobuf loaders cover the load and cedar-policy's encoder is trusted (G25). The other
  conversions of the `cedar` feature (`cedar::entity`, `cedar::request`, `cedar::value`, and `ext_value`,
  which reads the printed extension value with the parsers of `cedar-common-kernel`) and its encoding of
  the `ValidationRequest` are tested, not proved.
- Trusted for the entity overlay (`cedarx/src/overlay.rs`, `cedarx/src/authz.rs`): the hypothesis
  `OverlayEndToEnd.MainCrateOverlay`. The main crate packs the attributes and tags of the added entities, in
  the order of the argument slice, behind the request's context (`pack_pfields`, one call per record, depth 0),
  writes the keys of the added entities and of their direct parents, the range of parents of each entity and the
  two record addresses into a `KEntities`, and passes it to `prepare_overlay` with the base's index; that the
  `Overlaid` instance the loop gets is over the base's `Hinted` or plain store; and that a drop guard cuts the
  tail from the request buffer on every exit (this only affects the next call, no theorem depends on it). The
  shape of the `KEntities` is not trusted: phase 0 checks it. The closure, the disjointness of the added and base
  keys, the id range and (checked path) the schema check are kernel code and proved. Tested by
  `cedarx-integration/tests/overlay.rs` against the store that holds all the entities, on the full and decision programs,
  checked and unchecked, and by a mutation of the packing, which the tests detect. The overlay adds no
  model and no `assume_specification`; `Axioms.lean` has a guard for each of its theorems, and each uses only the three axioms.
- Trusted for sliced sets (`cedarx/src/slice.rs`): the main-crate facts of `SLICING_DESIGN.md` §7.4 are
  arguments of the theorems and are not proved. The main crate packs the fixed request that `slice_program`
  reads (the fixed UIDs, and a placeholder UID for a variable that is not fixed), passes the sliced program,
  the filtered ids and effects and the original instruction count as the fuel to `is_authorized_f`, and calls
  `slice_matches` before every run. For a sliced decision set it also passes a one-byte effects vector to
  `slice_program`, returns `Deny` without running the VM when `keep` is empty (the first case of
  `end_to_end_sliced_decision`), and reads `res[0] == 1` after `exec_prog_f`. `from_vec`, `SliceReport`,
  the pinned-ancestor checks and `Store::ancestors` are main-crate code, not translated, and no theorem mentions them.
  Tested by `cedarx-integration/tests/slice.rs` against the unsliced set on grids of
  requests, with and without `jmpuid` dispatch and with templates, and for the decision sets against the
  unsliced decision program, the full program and cedar-policy. The slice adds no model and no
  `assume_specification`; `Axioms.lean` guards each headline theorem.
- Trusted for the `turbo` configuration (the Cargo feature `turbo` of `cedarx` and
  `cedarx-kernel`, off by default): `cedarx/kernel/src/turbo/index.rs` has optimized versions of
  the entity index lookups, which `UncheckedStore` and `Hinted` call instead of the kernel's
  when the feature is on. Each has in Verus the same functional contract as the kernel function
  it replaces, so the two return the same value on every input; the Lean theorems are about the
  kernel's functions and do not cover the `turbo` ones. Trusted, beyond Verus and Z3: the Verus
  specifications `spec_*` of `kernel/src/index.rs` (the kernel's functions are verified against
  them, the Lean proofs are not stated through them) and the main-crate code in `cedarx/src/store.rs` that
  calls the `turbo` function in place of the kernel's. `kernel/src/turbo/memo.rs` has per-run
  memos of the entity lookup, the ancestor test and the entity of the principal and of the
  resource, in a `&mut` structure that the `Vm` keeps (`Memoized`, in `cedarx/src/store.rs`, is
  the `Entities` instance that calls it, with the further feature `turbo-memo`, on the stores and sets that the memo gate selects,
  [`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §6.7); the proof is that every answer, from a slot or from a
  search, is `spec_entity` or `spec_anc_find` of the key bytes, with an invariant on the epoch
  and the slots (BYTECODE_DESIGN.md §7.6), and `Memoized` is trusted to give it the
  segment and the key range of the address. The configuration adds no model of the standard library: `kernel/src/turbo/std_models.rs`, the one file for every
  `assume_specification` and `external_body`, has none. Without the feature the module is not
  compiled, and the Aeneas translation is that of the kernel without it (the `spec_*`
  functions and contracts are erased for Charon; the generated files change only in their
  `Source:` line numbers) ([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §7.6).
- Trusted for the Lean `cedarc` (`spec/Cli/Cedarc.lean`): the decoding of the
  `ValidationRequest` with cedar-spec's `CedarProto` (as `ValidationRequestT`,
  which keeps the templates and links) and the split of its `PolicySet` into
  static policies, templates and links (`TInput.ofProto`), since the theorems
  are about the `TInput` it builds and the schema it decodes, and the Lean
  compiler and runtime that run `compileArtifactH`.
- Trusted for `cedarc relink` (`spec/Cli/Cedarc.lean`): the reading of the
  links file with `CedarProto` (a protobuf `PolicySet`; its links whose id
  differs from their template id become `A`, in message order, and a self-link
  is an error) and of the `--remove` ids into `R`, since the theorems are about
  `compileRelink H art cesc A R` for the `A` and `R` it builds. The Rust
  helper `relink_bytes` of `cedarx-integration` (`cedarx-integration/src/lib.rs`),
  which encodes the cedar-policy set with `PolicySet::encode` and calls
  `cedarc::relink`, is tested (`cedarx-integration/tests/relink.rs`), not proved.
- Trusted for the Rust `cedarc` (`cedarc/src`): the decoding of the
  `ValidationRequest` (cedar-policy's `decode_unchecked`) or the cedar-policy
  values it is given, their conversion into the kernel's `Schema` and
  `TInput` (`convert.rs`, `input.rs`), which the theorems of `cedarc/verif`
  take as the hypotheses `RTInput` and `RSchema`, the metadata it builds
  (`RMetadata`), its SHA-256 (the `sha2` crate), the limits check before
  writing (a load with cedarx's `PolicySet::from_bytes`), and the messages it
  formats from the kernel's error codes. Not proved: that the Rust kernel
  returns bytes on every input where the Lean compiler does (the refinements
  are partial; the converse is proved for `--schema` only,
  [`CEDARC_RUST.md`](CEDARC_RUST.md) §3), and the termination of the recursive kernel functions that
  Verus does not check ([`CEDARC_RUST.md`](CEDARC_RUST.md) §5). The
  differential tests of `cedarx-integration/tests` (`backend_diff`, `cli_diff`) compare the two compilers on the 55
  cases of §6.
- Templates in the main crate: that `PolicySet::load` passes the decoded links
  to the kernel, with each template block and the forbids program as decoded
  or through `fuse_program`, is the hypothesis `LinksEnd.LoadLinks` of the
  `_t` kernel theorems, and that it passes the index of the links that
  `link_index` builds (or, for the full kind under `from_bytes`, one without
  buckets) is `LinksEnd.LoadIndex` and `hlx`, stated by docstrings, as
  `LoadProg` is. `evaluate` on a
  link (on the unchecked types), and the accessors `templates`, `links` and `template_program`, are
  tested only.
- `MultiPolicySet` (`cedarx/src/multi.rs`): that its `impl Parts` returns, for set `i`,
  the program, links, index of the links and effect bytes that `PolicySet::load` built
  (the parts of `end_to_end_many`), stated by the docstring of `end_to_end_many`; that
  equal schema ids mean one schema (hashes, as for `PolicySet`); and the conversion
  of the kernel's global indices into a `Response`, `policy(i)`, `locate(i)` and the checks
  of `MultiPolicySet::new` (no schema id, different ids, duplicated policy ids, `2^32`
  policies or more). These are tested by `cedarx-integration/tests/multi.rs`.
- Trusted for cedarz: the partial input the theorems take (`InputR`,
  `ArenaOK`) is built by `cedarz/src/input.rs`, which is not translated, and
  that `FastIndex` meets `IndexSpec` rests on the argument of
  [`symbolic-vm-design.md`](symbolic-vm-design.md) §12.3; §12.5 lists the rest.
- The links digest: `cedarc` computes it as `H (Wire.linksDigestInput cps)`.
  In the Lean `cedarc`, `H` is the SHA-256 of `Cli/Sha256.lean` (tested on the
  FIPS 180-4 vectors, not proved); in the Rust `cedarc`, which the tools run, it
  is the `sha2` crate (trusted, compared with the Lean hashes by
  `cedarx-integration/tests/cli_diff.rs` on the 55 cases). No decoder checks it. `compileArtifactH`,
  `compileRelink` and the relink theorems take `H` as an argument and hold for
  every `H`; `compileArtifactT` takes the digest as an argument `ld`, and the
  theorems about it say nothing about it.

### 3.6 Checking it

`scripts/verify_all.sh` runs the checks below in order and stops at the first failure.
The tool versions are Lean `v4.36.0`, Aeneas `2e3d4488`, Charon `9e193f03`, Verus
`0.2026.10.18.7d82994` and Z3 4.16.0. The counts in the table are those of one full run of the
script (about 13 minutes with the Lake caches in place) and change with the sources:

| check | command | result |
|---|---|---|
| the Lean libraries of `spec/`, with the axiom guards | `cd spec && lake build` | 827 jobs |
| the executables the Rust tests run | `lake build tests cedarc cedarc-dump cedarx-spec cedarz-spec cedarx-proto-check cedarx-schema-check cedarx-template-check` | 737 jobs |
| the Lean tests | `cd spec && lake exe tests` | 671 of 671 pass |
| the Aeneas translations are current | `scripts/extract.sh` in `cedar-common/verif`, `cedarx/verif`, `cedarz/verif` and `cedarc/verif`, then a diff against the checked-in files | no difference |
| the extension parsers against Cedar's (`cedar-common-kernel`) | `cd cedar-common/verif && lake build` | 3714 jobs |
| the Rust kernel against the Lean spec | `cd cedarx/verif && lake build` | 4483 jobs |
| the symbolic VM kernel against `CedarzSpec` | `cd cedarz/verif && lake build` | 4542 jobs |
| the Rust `cedarc` kernel against the Lean `cedarc` | `cd cedarc/verif && lake build` | 4353 jobs |
| no `sorry`, `admit`, `native_decide` or `axiom` | a search of the sources of the Lean packages, comments excluded | none, in 478 Lean files |
| Verus on the shared parsers, and their Rust tests | `cedar-common/kernel/verus/verify.sh`, `cargo test --release` in `cedar-common/kernel/` | 73 verified, 0 errors; tests pass |
| Verus on the cedarx kernel | `cedarx/kernel/verus/verify.sh` | 765 verified (797 with the `turbo` feature), 0 errors |
| Verus on the cedarz kernel, and its argument checks (`symbolic-vm-design.md` §12.3) | `cedarz/kernel/verus/verify.sh`, `cedarz/kernel/scripts/check.sh` | 305 verified, 0 errors |
| Verus on the cedarc kernel | `cedarc/kernel/verus/verify.sh` | 1609 verified, 0 errors |
| the Rust `cedarc` the tests of the command line run | `cargo build --release` in `cedarc/` | built |
| the Rust tests | `cargo test --release --features cedar,internals,experimental` in `cedarx/`, `cargo test --release --features cedar` in `cedarz/` | 34 tests pass in `cedarx/`, 4 in `cedarz/` |
| the cedarc tests | `cargo test --release --workspace` in `cedarc/` | 142 tests pass |
| the tests that need both cedarc and cedarx, among them the differential tests against the Lean `cedarc` | `cargo test --release --features experimental,turbo-memo` in `cedarx-integration/` | 94 tests pass |
| the demo builds and both runtimes agree with their references on its example | `./demo.sh build`, then `ITERS=10 ./demo.sh all` in `demo/` | ok |

What these checks establish is what §3.1 to §3.5 state, and no more: Lean checks the
theorems and, through the axiom guards, that they use only `propext`, `Classical.choice` and
`Quot.sound`; Verus checks the Rust kernels; the Aeneas check shows that the Lean translation
is of the Rust that is there. The tools themselves (Lean, Charon, Aeneas, Verus, Z3) are trusted
(§3.5). The differential tests of `cedarx-integration` compare the Rust `cedarc` with the Lean one on
the 55 cases of §6; they are tests of the main crate and of the cases where a Rust stage fails, which
the partial refinement of `cedarc/verif` does not cover (§3.5). The `cedarx/verif`,
`cedarz/verif` and `cedarc/verif` jobs include the modules of their dependencies (Mathlib,
Aeneas's Lean library, Cedar's spec), which Lake builds with them.

The script needs `charon` and `aeneas` on `PATH`, or `$AENEAS_DIR` pointing at a build of Aeneas
(`charon` in `$AENEAS_DIR/charon/bin`, `aeneas` in `$AENEAS_DIR/bin`), and refuses revisions other than the ones pinned in `cedarx/verif/lakefile.lean` and `charon-pin`
(`.github/workflows/nightly.yml` builds them). Set `AENEAS_DIR` to the checkout at the pinned
revision.

## 4. Checking inputs against the schema

Every top-level theorem either assumes that the request and the entities conform to
an environment of the schema (A1, [Definition 9](#def-conform)) or takes the checks of this section in its place.
The VMs do not check conformance, since they never receive the schema. `compileSchema`
([`COMPILER_DESIGN.md`](COMPILER_DESIGN.md) §10) compiles the schema to tables,
and `checkRequest` and `checkEntities` (`CedarxSpec/Exec/SchemaTables.lean`)
check a request and a set of entities against them:

- `checkRequest_iff`, `checkEntities_iff`, `checked_instance`
  (`CedarcSpec/Thm/SchemaCheck.lean`): with `compileSchema schema = .ok cs`, on
  a canonical context `checkRequest cs req` is true iff `validateRequest schema
  req = .ok ()`; on entities with canonical attributes and tags,
  `checkEntities cs es` is true iff `entitiesMatchEnvironment env es = .ok ()`
  for any `env ∈ schema.environments`; and with `InputsCanonical req es` the two
  checks give A1 for some `env` (through Cedar's
  `request_and_entities_validate_implies_instance_of_wf_schema`).
  `compileSchema` succeeding implies that the schema is well formed.
- `checked_authorization_correct`, `checked_decision_correct`
  (`CedarcSpec/Thm/CheckedAuthorization.lean`): `authorization_correct` and
  `decision_correct` with `checkRequest cs req = true` and
  `checkEntities cs es = true` in place of A1.
  `checked_store_authorization_correct` and `checked_store_decision_correct`
  state them of the entry points: on a store `checkStore cs es` returned, with
  `InputsCanonical req (addActions cs es)`, `isAuthorizedChecked` returns Cedar's
  response on `addActions cs es`, `outOfMemory`, or `.request` when
  `checkRequest` rejects the request (and `decideChecked` the same for the
  decision).
- `end_to_end_checked`, `end_to_end_checked_decision`
  (`cedarx/verif/KernelProofs/CheckedEndToEnd.lean`): `end_to_end` and
  `end_to_end_decision` with, in place of A1, the bytes of
  `compileSchemaArtifact sid schema` decoded by the kernel's `decode_schema` (for any schema id `sid`), and
  the kernel's `check_request` and `check_entities` returning `true`. It adds
  one hypothesis on the inputs: the ancestor sets of the entities are well
  formed, `d.ancestors.WellFormed` (Cedar compares the ancestors of an action entity with `=` on `Set`).
  The entities are closed (`es.Transitive`, A3) as in `end_to_end`.
- `check_request_iff`, `check_entities_iff`
  (`cedarx/verif/KernelProofs/SchemaComplete.lean`): on canonical inputs (`Canonical` context, `EsCanonical es`), the kernel's
  `check_request` returns `true` iff `checkRequest cs req` holds, and
  `check_entities` iff `checkEntities cs es` holds. The `only if` directions are
  `check_request_sound` and `check_entities_sound`; the `if` directions are
  `check_request_complete` and `check_entities_complete`. All four start from
  the decoded tables, `KSR ks cs` with `compileSchema schema = .ok cs`, not
  from the bytes. Completeness takes two hypotheses that soundness does not.
  `OrderR ks cs`: `ks.order` is `actionOrder cs.acts`, the table `check_request`
  bisects, which `KSR` does not mention. `KeysUid ix`: the key of every index
  entry with entity data, and of every entry in its ancestor run, is the key of
  a UID; `build_index_keys` shows that `build_index` returns such an index.
  `check_request_iff_validate` and `check_entities_iff_env` chain the two
  iffs with `checkRequest_iff` and `checkEntities_iff`, so the kernel's checks
  are Cedar's `validateRequest` and `entitiesMatchEnvironment`.

Both files hold the [schema id](#def-schema-id), which
`cedarc` writes (the `.cepa` in a section of its metadata, the `.cesc` in its
header), and `PolicySet` rejects a pair whose ids differ
([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §4.2); `reload` makes the same
comparison. The theorems that use both
still assume the same schema (A6); that equal ids mean one schema is not proved. §4.1 describes the
compiled schema and how it is tested, §4.2 what the programs do on inputs that nothing
checks, and §4.3 what is open.

### 4.1 The compiled schema

`cedarc --schema <schema> <out.cesc>` (`spec/Cli/Cedarc.lean`) writes the
tables of `compileSchema` (`CedarcSpec/Exec/SchemaCheck.lean`). The kernel
(`cedarx/kernel/src/schema.rs`) decodes and runs them; `CompiledSchema`
(`cedarx/src/schema.rs`) wraps it, and `PolicySet` (`cedarx/src/authz.rs`)
runs the checks before it authorizes. A rejection is returned as an error, not as a deny, as
a VM failure is (`BYTECODE_DESIGN.md` §6.6; [Definition 6](#def-failure)).

**The tables.** There is one list of type nodes: `bool` (any, `true`,
`false`), `long`, `string`, the four extension types, `entity`, `set`,
`record`. Each node refers only to nodes of a smaller index, so a check
terminates. Then there is one entry per entity type (valid eids, attribute
record node, an entity node per allowed ancestor type, tag node) and one
entry per action (ancestors, an entity node per allowed principal and
resource type, context record node). The compiler precomputes what
`instanceOfEntityType` needs: the valid eids of a type are any eid for a
standard type, and otherwise the enum's eids plus the eids of the actions of
that type. Record types are field lists sorted by key, each field with a
required bit. Equal types share one node, and the actions are also listed in
the order of their keys, for the kernel's lookup (`BYTECODE_DESIGN.md` §6.2).
`compileSchema` rejects a record type whose keys are not strictly increasing
(`keysSorted`; `Map.make` always produces sorted keys) and an action whose
ancestors are not a well-formed set, since Cedar compares the ancestors of an
action entity with `=` on `Set`.

**The check.** It walks a value and a node together and reads each part of
the value once. A record is checked by a merge of its sorted fields with the
node's sorted fields. `check_request` looks up the action, tests the principal
and resource against the action's entity nodes, and checks the context. That
is Cedar's `validateRequest`: the request is in some environment of the schema.
`check_entities` checks each entity against its type entry, or, for an action,
checks that it has no attributes and no tags and that its ancestors are the
schema's. It also checks that every action of the schema is present. That is
`entitiesMatchEnvironment`. Every environment of a schema has the schema's own
entity types and actions and differs only in its request type, so
`entitiesMatchEnvironment` gives the same result for all of them, and the
entity check runs once per store, at load.

The kernel's checker runs on the packed request and on the indexed store
(`BYTECODE_DESIGN.md` §6.4), whatever loader built it (`Store::new`,
`Store::from_json`, `Store::from_protobuf`). There every value has its tag, so
`decimal`, `datetime` and `duration` are told from `Long`. The ancestors it
checks are those of the index, the closure of the given parents: for an
entity type each must be of an allowed type, for an action they must be the
schema's ancestors, which is Cedar's check on all ancestors.
`CompiledSchema::check_request` and `check_entities`, on this crate's values,
pack them and run the same checks.

**Adding the action entities.** The store loaders of `PolicySet`'s default API (`Store::new`,
`Store::from_json`, `Store::from_protobuf`) first add
the schema's action entities that the store lacks
(`CompiledSchema::add_actions`, `cedarx/src/schema.rs`), so a store does not
have to list them. For each action of the `.cesc` that is not an entity of the
store, it adds one with no attributes or tags and the schema's ancestors as
parents, and `build_index` builds the index again, so the ancestor sets stay
closed. The result holds the given entities and the added actions. Its layout differs
from the one `Store::new` packs (one shared empty record is appended), and the
two are equal only under `canonical()`, which is tested, not proved. Then `check_entities` runs on that store, as
before: an action entity the store has is kept, and rejected if its closed
ancestors are not the schema's or it has attributes or tags. The kernel is
unchanged. `end_to_end_checked` assumes the layout `Store::new` packs
(`MainCrateStore`), so it covers the store with the added actions through that
tested equality. A store that has every action is
returned as it is, after one index lookup per action. `CompiledSchema::check_entities` does not
add them.

cedarx accepts more stores than cedar-policy does when it reads entities with
a schema. cedar-policy closes the ancestors of the given entities before it
adds the schema's actions, and then requires each given action entity to equal
the schema's. So with the schema `edit in [view]`, `view in [read]`, a store
with only `edit`, with parents `[view]`, is rejected by cedar-policy
(`ActionDeclarationMismatch`) and accepted by cedarx: `view` is added, and the
closure gives `edit` the ancestors `{view, read}`. The extra stores are those
whose action parents are correct but incomplete. On every store either
accepts, the result has the schema's action entities, as cedar-policy's
`Entities` does, so the equivalence on validated inputs is unaffected.

The Lean `checkStore` (`CedarcSpec/Exec/Checked.lean`) follows the same rule,
with `addActions`: for each action of the compiled schema that is not an
entity of `es`, it inserts one with no attributes or tags and the schema's
ancestors, and to the ancestors of each action entity of `es` it adds the
schema's ancestors of its parents. The other entities are kept as they are.
The schema's action hierarchy is transitive, so on the stores that
`checkEntities` then accepts this gives the closure that `build_index`
computes, and the two accept the same action entities. Then `checkStore` runs
`checkEntities` on the result, and the theorems
`checked_store_authorization_correct` and `checked_store_decision_correct` are
about Cedar's answer on `addActions cs es`. `hierTests`
(`spec/Tests/SchemaCheck.lean`) and `check_store_adds_actions`
(`cedarx-integration/tests/schema.rs`) both test the example above.

**The proofs.** `checkRequest_iff` and `checkEntities_iff` (§4) follow the
tables. `Den s ns i t` says node `i` of `ns` checks the type `t`;
`compileType_ok` shows that `compileType` returns a node denoting its type, in
an array that only grows (`Grows`), so the entries of entity types and actions
(`EntryRel`, `ActRel`) still hold in the final array (`compileSchema_ok`).
`checkValue_correct` shows `checkValue ns fuel i v = instanceOfType v t s` when
`Den s ns i t`, `i < fuel` and `v` is canonical, by induction on the fuel; its
record case is the merge (`checkFields_iff`, `instanceOfType_record_iff`). For
the kernel (`cedarx/verif/KernelProofs/SchemaCheck.lean`, `SchemaDecode.lean`,
`CheckedEndToEnd.lean`), `check_value_sound` says that if `check_value`
accepts the value at an address with node `i`, and node `i` denotes `t`, the
Cedar value the memory holds there is an instance of `t`;
`check_request_sound` and `check_entities_sound` lift it to `checkRequest` and
`checkEntities`, and `decode_schema_correct` says that `decode_schema` returns
the tables of `compileSchema schema` on the bytes of
`compileSchemaArtifact sid schema`. These are proofs of partial correctness
(what an accepting check establishes); Verus proves that the checks do not
panic and terminate.

The converses are in `SchemaComplete.lean`: `check_value_complete`,
`check_request_complete` and `check_entities_complete`. Their statements are
`⦃ r => r = true ⦄`, so they also show that each translated function returns,
with no overflow or out-of-range index on the way. `check_value_complete`
reverses `check_value_sound` by induction on the node index: `find_field` finds
the field of the node with a value's key (the keys of a record node are sorted
and distinct, so there is one), and `rec_find` finds each required field.
`check_request_complete` shows that the bisection of `check_request` over
`ks.order` finds the action of the request: the order is sorted by `keyLe`
(`actionOrder` is a `mergeSort` on it), and the keys of the actions are
distinct, which `acts_distinct` derives from `validateWellFormed` in an
environment that the accepted request gives. The kernel runs `check_entity` on
every index entry with data, where the Lean checker looks at the entities of
`es`. `IndexSem` relates an entry to an entity only through the key of a UID,
so `check_entities_complete` takes `KeysUid` (§4): the keys of the entries with
data, and of their ancestor runs, are keys of UIDs. `decode_schema_correct`
does not state `OrderR`, although `rd_word_list_enc` (`SchemaDecode.lean`)
proves the order table the decoder reads is `actionOrder cs.acts`.

**Completeness of the decoders and packers (G12).** Each theorem concludes that the kernel
function returns `Ok`, in the form `∃ x, r = .Ok x ∧ P x` or as a `WP.spec` statement, so it
excludes the `Err` exits as well as panics and non-termination (Aeneas `spec` is total). The
exceptions are `build_index_complete`, `key_index_spec`, `closure_complete` and `search_spec`,
whose conclusions also allow `Err TooLarge`; `build_index_complete` and `key_index_spec` allow it
only if a named size limit is exceeded.

- `decode_schema_enc_complete` (`SchemaDecode.lean`) and `decode_schema_complete`
  (`CheckedEndToEnd.lean`). Valid input: the exact bytes that
  `encodeSchema sid cs` (for the first) or `compileSchemaArtifact sid sch` (for
  the second) writes, given as a `Vec U8` whose elements are those bytes; 64-bit
  platform. Conclusion: `decode_schema` returns `Ok ks` with `KSR ks cs`
  (`ks` related to `compileSchema sch`) and `ks.bytes` equal to the input. The
  proof shows that each reader's checks hold on the encoder's output: the magic,
  version and id, the tag bytes, the trailing check `q = len`, and
  `rd_count`'s test that `n` items fit in the remaining bytes, which holds
  because each item writer emits at least one byte (`count_le`). Limits: the
  input is exactly the encoder's bytes; a different byte string that also
  decodes is not covered.
- `pack_value_complete`, `pack_record_complete`, `pack_value_in_complete`,
  `pack_set_in_complete`, `pack_record_in_complete` (`PackComplete.lean`).
  Valid input: `VR v pv` and `Canonical v` (the hypotheses of
  `pack_value_in_ok`), a measure `Meas v pv nest len` (`nest` the container
  depth, `len` an upper bound of the bytes written; `meas_exists` gives one for
  every `VR`), a segment `seg < 4`, `depth + nest ≤ MAX_DEPTH` (256) unless
  `nest = 0`, and `buf.length + len ≤ SEG_MAX` (2^30). Conclusion: `Ok a` with
  `Packed seg buf buf' v a`. `TooDeep` is excluded by the depth bound,
  `TooLarge` by the size bound, and `Unsorted` by `Canonical` (the record keys
  are strictly increasing in bytes; `key_lt_spec` shows `key_lt` computes that
  order). The three `_in` theorems take one more hypothesis,
  `st.length + len ≤ Usize.max`, because `Vec.push` fails at `Usize.max`
  elements; the top-level `pack_value` and `pack_record` start from an empty
  stack and need none. For a set, `len` counts every element, so it bounds the
  bytes after `dedup_sum` drops duplicates.
- `pack_str_complete` and `pack_uid_complete` (`PackComplete.lean`): with
  `seg < 4` and `buf.length + 5 + |s|` (respectively `9 + |ty| + |eid|`) at most
  `SEG_MAX`, they return `Ok a` with the address and bytes of `pack_str_ok` and
  `pack_uid_ok`.
- `decimal_parse_total`, `ip_total`, `datetime_parse_total`, `duration_parse_total`
  (`cedar-common/verif/CommonProofs`: `Total`, `IpTotal`, `DatetimeTotal`, `DurTotal`): for
  every `b`, `o`, `q` with `o ≤ q ≤ b.length` the kernel parser returns `ok`, whether or not the string is
  accepted. Each is a `WP.spec` statement over the translated code: the slice bounds hold, no integer
  operation overflows and every loop terminates. `decimal_parse_complete`, `ip_complete`,
  `datetime_parse_complete`, `duration_parse_complete` (`Complete.lean`) follow from them and
  from the `*_rel` theorems, which relate every `ok w` to Cedar's result, `none` included: if
  Cedar's parser returns a value on the string whose bytes are `b[o..q]`, the kernel's returns
  `ok (some w)` and `w` is that value (for `ip_complete`, `absIp w = absIP n`). `ext_complete`
  (`ProtoExpr.lean`) is the same statement for `proto::parse_decimal`, `parse_ip`, `parse_datetime`
  and `parse_duration`, the converse of `ExtAgree`. The only hypothesis is the range
  `o ≤ q ≤ b.length`, the `requires` of the kernel parsers.
- `verify_complete` (`HeightsComplete.lean`): `prog::verify ops lits` returns `Ok` when `ops` has a
  consistent partial height assignment `H : Nat → Option Nat`. The assignment is partial because the
  assembler emits `jmp End` after code that ends in `halt`, which `verify` does not visit and
  whose target can be the program length. `verify_accepts` (`HeightsVerify.lean`): `verify` accepts
  Rust instructions that pair (`OpRel`) with a list of `Instr` that has heights from 0, every
  successor in range and no fall-through at the end, when there are fewer than `NO_HEIGHT`
  instructions. `decisionCode_assembled`, `fullCode_assembled`, `decisionCodeOf_assembled` and
  `fullCodeOf_assembled` (`HeightsFinal.lean`) state that the instructions of `compileProg`'s
  programs (`resolveHints` of the assembled code) have those heights and successors. The
  proofs follow the assembler (`HeightsBlk`, `HeightsCompile`, `HeightsAsm`, `HeightsGen`,
  `HeightsReloc`) with the judgments `Cht c k z` (the code `c` enters at height `k` and falls out
  at `z`) and `Nf c` (`c` never falls through). The hypothesis is `CodeAr`: every call of an
  extension function in the code, other than in dead code, has as many arguments as its opcode
  pops. `compileAtL` emits the call whatever the number of arguments, and a call with the wrong
  number changes the height, so two arms of a branch could join at different heights. The link from
  the typings to `CodeAr` is not proved.
- `decode_program_complete` (`DecodeProgComplete.lean`) and `decode_policy_set_complete`
  (`ArtifactComplete.lean`). Valid input: for the first, the bytes of `encodeProgram` of a compiled
  program `c`; for the second, the bytes of `compileArtifact ps schema kind md`, that is, an
  artifact of static policies without templates. Conclusion: `decode_program` returns
  `Ok (rp, q)` with `q` the end of the program; `decode_policy_set` returns `Ok`. Hypotheses:
  a 64-bit platform; for `decode_program_complete`, that every literal instruction of `c` names a
  literal of its kind (`LitKind`), that `c` has consistent heights (`Closed`, `Hw`), that the
  `jmpact` tables are in the order the decoder checks (assumed when the literal bytes number at
  most `2^30`), and that the input has at most `2^30` bytes; for `decode_policy_set_complete`, that
  the section ids of the metadata `md` are strictly increasing (`Incr 0 md.sections`) and that the
  input has at most `2^30` bytes. The bound `2^30` is `SEG_MAX`: the kernel returns `LitsTooLarge`
  when the arena exceeds it, and every byte of the arena is a byte of the input. It also bounds
  the number of instructions below `NO_HEIGHT`, so `verify_accepts` needs no separate
  hypothesis. In `decode_policy_set_complete` the program hypotheses are proved for the output of
  the compiler: `decisionProg_heights` and `fullProg_heights` (`HeightsDischarge.lean`) give the
  heights from the success of `typePolicies`, with `CodeAr` of the code built from the typing
  proved in `HeightsArity.lean` and `HeightsArityCode.lean` (`typeOfCall_arity`, `arityOk_merge`,
  `car_decisionTree`), `LitKind` follows from `assembleProg_litKind`, and the order of the
  `jmpact` tables from `sortOK_of_assembled` (`JmpActAsm.lean`). The proof of
  `decode_program_complete` uses one completeness theorem for each reader of `DecodeComplete.lean`
  (`rd_count_complete`, `rd_str_complete`, `rd_chain_complete`, `rd_table_complete`,
  `scan_lits_complete`, `decode_instr_complete`, `decode_instrs_loop_complete`), and the outer
  readers of `ArtifactComplete.lean` (`rd_sections_loop_complete`, `rd_policies_loop_complete`,
  `rd_prog_complete`, `decode_gen_complete`). `rd_chain_complete` needs a chain that is not empty,
  since `rd_chain` returns `EmptyChain` on zero attributes; an instruction `hasAttrs` always has
  a name. `encodePolicySet` does not check the order of the section ids of the metadata and the
  decoder rejects a section id that is not above the last, so `Incr 0 md.sections` is a
  hypothesis.
- `compile_relink_total` (`TotalRelinkNameEnc.lean`). Valid input: `art` and `cesc` hold the bytes
  `art'` and `cesc'`, `a` and `rm` are the Rust links and removed ids related to the Lean `A` and
  `R`, and `H` is the function that computes the digest. If `compileRelink H art' cesc' A R`
  returns `b`, `b.size ≤ Usize.max`, and the digest input that `relinkStage1` builds has at most
  `Usize.max` bytes (`hdisz`), then `compile_relink_1` returns `ok (.Ok (sp, rows, di))`, and for
  every digest `d` that is `H` of `di`, `compile_relink_2 sp rows d` returns `ok (.Ok r)` with `r`
  the bytes `b`. The relink is split in two functions because the digest is computed between them.
  `hdisz` is a hypothesis because the digest input repeats the id of a template once per row that
  uses it, so a template with a long id and many rows has a digest input much larger than `b`. The
  chain is `compile_relink_total_of_bound` (it takes the bound on the action keys of the schema),
  `compile_relink_total_of_decode` (it takes that `decode_schema` returns), `compile_relink_1_tot`
  and `compile_relink_2_tot`. The bound on the action keys follows from the input size
  (`decodeSchema_acts_bound`), that `decode_schema` returns is `decode_schema_tot`, and the sum
  of the old and added rows is bounded by the size of the result (`new_rows_loop0_ex`,
  `encodeRawLinks_rows_le`), so none is a hypothesis of `compile_relink_total`.
- The totality of single functions below `compileArtifactH` (`cedarc/verif/KernelProofs`, the files
  of `TotalClone.lean` to `TotalCaps.lean` named in §3). Each statement has the form "if the Lean
  counterpart returns bytes, the kernel function returns `ok`", or "the kernel function returns
  `ok`" under a bound on the lengths of its arguments. `clone_loop_total` takes two other
  hypotheses: the element clone returns each element unchanged, and the loop satisfies its
  unfolding equation. The bounds are: the Lean
  writer returns `y` with `y.size ≤ Usize.max` (`encode_program_total`, `encode_instr_total`,
  `encode_policies_total`, the writers of links and of link types); every escaped name fits in a
  `Vec` (`enc_names_total`, `enc_sigs_total`); the sum of the lengths of two vectors that a
  function appends fits (`append_sections_total`, `append_reads_spec`, `caps_union_spec`); the
  arena fits (`seed_lits_total`, `to_packed_prog_total`); the instruction list is shorter than
  `Usize.max` (`prefix_counts_spec`, `drop_nop_jumps_spec`); and the key of every uid literal fits
  (`UidKeysOk` in `sort_tbl_spec` and `canon_tbl_spec`). The bound on the instruction list is not
  a consequence of the output size, since `drop_nop_jumps` removes instructions from the output.
  We do not prove that `UidKeysOk` follows from the arena bound.
- The value layer of the protobuf loader (`ProtoStrict.lean`, `ProtoStrictWire.lean`,
  `ProtoStrictName.lean`, `ProtoStrictUid.lean`, `ProtoStrictValue.lean`, `ProtoStrictExt.lean`,
  `ProtoStrictExtApp.lean`, `ProtoStrictRec.lean`, `ProtoStrictVal.lean`). Each file defines Lean
  functions that return `none` where the Rust function returns `Err`, in the order of `proto.rs`,
  and proves that the Rust function, as translated by Aeneas, returns `ok (.Ok _)` with the same
  positions and values wherever the Lean function returns `some`. We call these functions the
  model of the fragment. The model accepts a message in which each singular field occurs at most
  once, the wire types 0, 1, 2 and 5, lengths below `2^31` that lie inside the message, valid
  UTF-8, a boolean that is 0 or 1, an expression that is a literal or a call of `decimal`, `ip`,
  `datetime`, `duration` or `offset` whose argument parses, a set, a record whose keys are all
  different as bytes, and nesting below `MAX_NEST` = 128. The theorems: `varint_complete`,
  `tag_complete`, `len_complete`, `sub_complete`, `string_complete`, `skip_complete` (the
  readers of `ProtoStrictWire.lean`); `name_into_complete` and `uid_parts_complete` (an escaped
  type name and a UID); `uid_key_complete` (the key bytes `[u32 len][type][u32 len][id]` appended
  to a key buffer); `literal_complete` and `lit_str_complete`; `is_word_iff` and
  `ext_fn_complete` (the five extension function names, and nothing else); `ext_both_complete`
  (`ext_arg` and `ext_app`, for every depth); `insert_field_complete` (a record field inserted
  into a strictly sorted list with a key not in it); `value_complete`, `set_value_complete`,
  `record_value_complete`, `map_entry_complete`, and `val_both_complete`, which states the four
  for every depth of at most 128. Hypotheses: the ranges satisfy `s ≤ e ≤ b.length`;
  `4 * b.length + 2 ≤ Usize.max` for `val_both_complete` (`2 * b.length + 2` for the layers that
  do not call `literal`), because `Vec::push` and `extend_from_slice` fail at `Usize.max` in the
  Aeneas model; the loader rejects inputs of `2^32` bytes or more and `4 * 2^32 + 2 < 2^64`. The
  model does not track the decoded values, and no hypothesis constrains the content of a message.
  The agreement of the loader's result with `Cedarx.Proto.entities` is not part of these
  theorems; `load_entities_correct` relates every `Ok` result to it.
- The entity and request layers of the protobuf loader (`ProtoStrictEnt.lean`,
  `ProtoStrictReq.lean`, `ProtoLoadValid.lean`). `entityS`, `entitiesS` and `requestS` extend the
  model. An entity has its UID once, accepted by `uidKey`, attributes and tags whose map entries
  `mapEntry` accepts at depth 0 with keys that are all different as bytes, parents accepted by
  `uidKey`, and other fields, which are skipped. A request has the principal, the action and the
  resource once each, accepted by `uidParts`, context map entries as for attributes, and other
  fields, which are skipped. `CollE` and `CollR` are inductive relations that follow the Rust
  functions `tag`, `sub`, `skip`, `map_entry` and `insert_field` through a message; they relate a message to the
  fields that the loader collects for an entity or for the context, which `pack_record_in` then
  packs. `ProtoPackSize.lean` bounds what the value layer returns: when `value`, `set_value`,
  `record_value` or `map_entry` returns `Ok` at depth `d` on `b[s..e]`, the kernel value nests at
  most `128 - d` deep, and the bytes `MeasP` bounds for it are at most `10 * (e - s)`, plus 5 for a
  set or a record (`value_size`, `set_value_size`, `record_value_size`, `map_entry_size`; a literal
  packs at most `9 + 3 * (e - s)` bytes, `literal_size`, and an encoded type name has at most two
  bytes per input byte, `uid_parts_size`). From these, the attribute and tag records of an `Entity`
  message `b[s..e]` nest at most 129 deep and pack at most `10 + 10 * (e - s)` bytes (`collE_fit`),
  and the context record of a request at most `5 + 10 * b.length` bytes (`collR_size`), so the
  limits `MAX_DEPTH` (256) and `SEG_MAX` (`2^30`) of the packer follow from the input size.
  `entity_loop_complete`, `entity_complete`, `entities_loop_complete` and `load_entities_complete`
  state that, on a 64-bit platform, for an input `b` with `entitiesS (sBytes b) = some ()` and
  `10 * b.length ≤ 2^30`, `load_entities b` returns `Ok (bf, fe)` with
  `fe.buf.length ≤ 4 * b.length` and `fe.off.length ≤ b.length + 1`. `request_loop_complete` and
  `load_request_complete` state that, for `requestS (sBytes b) = some ()` and
  `13 * b.length + 32 ≤ 2^30`, `load_request b` returns `Ok`; the three packed UIDs take at most
  `27 + 3 * b.length` bytes of the request segment (`reqFits_of`). The bounds also keep the key
  buffers below `2^32` bytes, since the key of a UID message of `n` bytes has at most `8 + 3n`
  bytes (`uidKey_length`), and keep the counts and the offsets in `u32`.
  `load_entities_valid` states that the `KEntities` `fe` of an `Ok` result satisfies
  `ValidOff fe.buf fe.off (fe.off.length - 1)`, `fe.pst.length = fe.attrs.length + 1` and
  `fe.tags.length = fe.attrs.length`. `load_entities_krel` proves `KRel` and `us.Nodup` when the
  entities of the message that `Message.interpret?` decodes with `Cedarx.Proto.entitiesMsg` have
  pairwise different UIDs. `load_entities_build_complete` composes these with
  `build_index_complete`: under the hypotheses of `load_entities_complete` and different UIDs,
  `load_entities` returns `Ok (bf, fe)`, and `build_index fe` returns an index, or `Err TooLarge`
  only if `¬ ClosureFits fe`; the item and buffer limits of `build_index_complete` follow from
  `10 * b.length ≤ 2^30`. The different UIDs are a hypothesis because `load_entities` accepts two
  entities with one UID and `build_index` rejects them (`DuplicateEntity`).
- The index builder (`IndexItems.lean`, `IndexFirst.lean`, `IndexSort.lean`, `IndexDedup.lean`,
  `IndexClosure.lean`, `IndexFlat.lean`). Each loop is a `WP.spec` statement, so each also shows that
  the loop returns `ok`. With `KeysOK ks` (the items lie inside the buffer, have at least 8 bytes, and
  their fingerprints are stored): `item_cmp_eq_one` (`item_cmp` is 1 exactly when the key bytes are
  equal), `item_cmp_total_preorder`, `item_cmp_check` (on the keys of entries `i` and `j` of an
  index with `IxOK`, `item_cmp` is 0, 1 or 2 as `i < j`, `i = j` or `j < i`), `item_hash_spec`
  and `item_hash_eq` (`item_hash` is a function of the key bytes), `first_items_spec` (`first[t]` is
  the least item that has the bytes of item `t`; `probe_spec` is the invariant of the probe),
  `merge_sort_spec_key`, `merge_sort_spec_num` and `sort_run_spec` (a sorted permutation), and
  `dedup_spec` (`rep` lists one item per distinct key, strictly increasing by key, `ent[i]` is
  `rep[i]` if it is an entity and `NONE` otherwise, and `item_id[t]` is the position of `first[t]`
  in `rep`; the entity keys are pairwise distinct, since two entities with one key are the
  rejection `DuplicateEntity`). `search_spec` shows that the ancestor search marks exactly
  the ids of `Reach i`, the ids reached from the parents of the entity of id `i` through the
  parents of the entities reached, without repetition. `closure_complete` shows that `closure`
  returns `Err TooLarge` or `Ok`, that `Err TooLarge` implies that some state of the loop holds
  more than `u32::MAX` ancestor ids (`CBig`), and that the run of ancestors of id `i` is the
  strictly increasing list of `Reach i`. `flat_keys_complete` shows that `flat_keys` accepts offsets that
  delimit keys of at least 8 bytes in order inside the buffer, and gives `KeysOK`.
  `first_items_spec`, `search_spec` and `closure_complete` assume a 64-bit platform, since the code
  adds and pushes in `usize`.
- The composition for `build_index` (`IndexKeyIndex.lean`, `IndexCheck.lean`, `IndexChecks.lean`,
  `IndexBuildComplete.lean`, `IndexClosureFit.lean`, `IndexAncSum.lean`). `key_index_spec` states
  that `key_index` returns an index whose fields are listed by `rep` and `ent`, or `Err TooLarge`
  when the key bytes of the entries exceed `u32::MAX`. `check_complete` states that
  `SortedIndex.check` returns `true` on an index that satisfies `IxOK`, and
  `check_ents_complete`, `check_ids_complete` and `check_parents_complete` that the three checks
  return `true` on the rows that `check_ents_true` and `check_parents_true` extract.
  `ixOK_of_parts` states that the index assembled from `key_index`, `dedup` and `closure`
  satisfies `IxOK`. `build_index_complete` states that, for a `KEntities` `fe` with
  `KRel fe es ds addrs us`, `us.Nodup`, `ValidOff fe.buf fe.off (fe.off.length - 1)`,
  `fe.pst.length = fe.attrs.length + 1` and `fe.tags.length = fe.attrs.length`, on a 64-bit
  platform, `build_index fe` does not panic and returns `Ok ix`, or returns `Err TooLarge` with at
  least one of: `2^32 - 2` or more items, a buffer over `2^32 - 1` bytes, or `¬ ClosureFits fe`
  (the closure needs more than `u32::MAX` ancestor ids). With `build_index_sem` (`IndexBuild.lean`)
  an `Ok ix` satisfies `IxOK` and `IndexSem`. `build_index_complete_sized` removes the third
  alternative on `es.Transitive`: with at most `2^32 - 1` bytes in the buffer, fewer than
  `2^32 - 2` items, and `∑ k, |ds[k].ancestors| ≤ 2^32 - 1`, `build_index fe = ok (.Ok ix)`
  (`reach_sum_le`, `closureFits_of_ancestors`, `build_index_complete_fits`). The hypotheses
  `us.Nodup`, `ValidOff`, and the two length equalities are not consequences of `KRel`:
  `KRel` allows `us[k] = us[k']` for `k ≠ k'`, constrains the offsets of items that are keys of
  entities or parents and not those of other items, and reads `pst` and `tags` through `getD`.
  An input that violates one of them is rejected on purpose (`DuplicateEntity`, `ShortKey` or
  `Invalid`, `check_parents` and `check_ents`). The end-to-end theorems of §3.1 take a
  successful `build_index` as a hypothesis; they do not use `build_index_complete`.

**Completeness not proved.**

- `decode_policy_set` on the bytes of `compileArtifactH` for an artifact with templates: the
  readers of the templates, rows, forbids and links sections (`rd_templates`, `rd_rows`,
  `rd_forbids`, `rd_links`) are not proved to return `Ok`. We do not prove it for bytes that
  `compileArtifact` does not write, or for an artifact over `2^30` bytes. The instantiation of
  `LitKind` and of the heights for the packed program of `compileProg` is given for `compileArtifact`
  by `pathOK_heights` and `assembleProg_litKind`, and for the programs of templates by
  `templateBlock_heights`; it is not composed into a theorem about `decode_policy_set`.
- The protobuf loader above its size bounds. We do not prove what `load_entities` returns on an
  input `b` with `10 * b.length > 2^30`, or `load_request` on one with
  `13 * b.length + 32 > 2^30`. That `load_entities` accepts every entity file that Cedar's decoder
  accepts is false: the header of
  `proto.rs` lists inputs it rejects by design (a singular field that appears twice, an expression
  that is not a value, the wire types 3, 4, 6 and 7, a length of `2^31` or more, nesting beyond
  `MAX_NEST` = 128, an `offset` that overflows, a duplicate attribute name, a namespaced extension
  function name).
- `build_index` returning `TooLarge` when a limit of `build_index_complete_sized` is exceeded.
- `compileArtifactH` in the kernel of `cedarc`: the functions named in §3 are proved total one by
  one. Not covered: `encode_metadata`, `encode_set_body`, `encode_policy_set`, `with_section`,
  `links_digest_input`; `compile_artifact_h_1` and `_2`; the link-type and template functions
  (`link_types_entries_with`, `template_infos_live`, `slot_candidates`, `fresh_eid`, `valid_uids`,
  `candidate_envs`) and the typing pass they call (`check_entities`, `type_in`, `root_types`);
  the expression compiler (`compile_expr_acc`) and the assembler recursion (`asm_*`);
  `steps.rs`, the tree functions, `normalize`, `restrict`, `simplify`, `structure`, `walk`,
  `comb*` and `type_policies`. The theorem that derives `UidKeysOk` and the arena bound from the
  size of the output is not proved either.

**Agreement, tested.**

- Lean (`Tests/SchemaCheck.lean`, in `lake exe tests`): on the sample schema of
  `Tests/Examples.lean`, 14 requests and 10 entity stores, valid ones and ones
  that break one rule each. `checkRequest` agrees with `validateRequest` on all
  of them, and `checkEntities` with `entitiesMatchEnvironment`.
- Rust against cedar-policy (`cedarx-integration/tests/schema.rs`): on the cases of the
  benchmark set (§6), the cases' own requests and entities are accepted. Then inputs are derived from the first 2 requests and first 10
  entities of each case, by changing one thing (their number varies between
  runs, because cedar-policy's `Entities::iter` has no fixed order):
  - a context or entity attribute replaced by a value of each of 11 kinds or
    a UID of each type, removed, or added;
  - the principal, resource or action replaced;
  - a parent or a tag added to an entity, or its type replaced.

  The compiled schema accepts exactly when cedar-policy accepts with the schema
  (`Request::new`, `Entities::from_entities`); the test prints the inputs and
  the mismatches per case. `checked_policy_set` in the same file runs the
  fixtures' 260 requests through `PolicySet` and gets the responses of
  the unchecked set, and `AuthzError::Invalid` for a request with an
  undeclared context attribute. `check_store_adds_actions` checks the added
  action entities on a three-level action hierarchy: a store with none, some
  or all of them gives the store cedar-policy builds with the schema, and an
  action entity with other ancestors or with an attribute is rejected.
  `check_store_without_actions_agrees_with_cedar_policy` takes the action
  entities, or every other one, out of the store of each fixture and task:
  `check_store` gives the store of the fixture's entities, and the checked
  sets answer the requests as cedar-policy does on the fixture's entities.
- Lean against Cedar's Lean validation, on the same inputs: `SCHEMA_DUMP=<dir>
  cargo test --release --features cedar --test schema` writes them as
  `AuthorizationRequest`s, and `cedarx-schema-check <dir>/<case>/input.pb
  <dir>/<case>/requests/*.pb` compares `checkRequest` with `validateRequest`
  and `checkEntities` with `entitiesMatchEnvironment` on each.
- On the probe of §4.2, which prints the compiled schema's answer per case, as
  `PolicySet` gives it (`add_actions`, then the checks): it rejects every
  invalid case, and accepts the valid case, `principal_absent` (Cedar's
  validation does not require the principal entity to exist) and
  `action_entities_absent` (the actions are added). For `ctx_ip_string` and
  `action_entities_absent` the probe reports no reason from cedar-policy,
  because cedar-policy's schema-directed JSON parsing reads `"127.0.0.1"` as an
  `ipaddr` and adds the action entities. The compiled schema rejects
  `ctx_ip_string`, a string where the schema has an `ipaddr`.

**Typing from a compiled schema.** `cedarc --policies <file> --trusted-cesc <file.cesc>`
types the policies without the Cedar schema. The kernel
reads the tables back into a `Schema` (`decompileSchema`,
`CedarcSpec/Exec/SchemaDecompile.lean`; `decompile_schema` in
`cedarc/kernel/src/schema_decompile.rs`) and runs the same typing pass on it, which
includes `schema_wf`. A node is read as the type it stands for, a standard entry gets the
attributes, ancestors and tags of its nodes, and an enum entry its eids. On the tables
of `compileSchema schema` the result is `schema` itself (`decompileSchema_compileSchema`),
so `typePoliciesC_eq` and `compileArtifactHC_eq` reduce typing from the tables to
`typePolicies` and `compileArtifactH` on `schema`, and every theorem about those applies.
Reading the tables back, rather than typing on node indices, leaves `Slim.ty`, `lub`, the `comb*`
functions and their proofs as they are. It gives no speedup in typing.

*Assumption.* The `.cesc` is assumed to come from `compileSchema` (`FromCompileSchema`,
`CedarcSpec/Exec/Provenance.lean`, collected with `IdIsTablesHash` in
`ProvenanceHypotheses`; each is its own definition, and a theorem takes the ones it uses).
`cedarc` does not check this, and the typing pass uses the tables to omit run-time checks,
so tables that are not those of a well-formed schema can change decisions: if the entity
hierarchy is not transitive, `in` can be typed `false` where Cedar says `true`. Whoever
runs `cedarc` or `cedarx` has to check where a `.cesc` comes from and that it is not
corrupted, for example by signing it. The only check `cedarc` makes (`cedarc::schema_of_cesc`) is
that the id in the header is the SHA-256 of the tables. The kernel cannot make it, since it takes the hash function as a parameter. The
Cedar-schema path (`--schema <file>`) types with the converted schema, through
`schema_wf`, and takes none of these assumptions. With a `.cesc` that `cedarc --schema`
wrote, the artifact is byte-identical to that of the Cedar-schema path (checked on the 55
cases of §6 in `cedarx-integration/tests/formats.rs`). The Lean `cedarc` has no
`--trusted-cesc`; `typePoliciesC` and `compileArtifactHC` are its specification.

### 4.2 Inputs outside the schema

`UncheckedPolicySet` (the `internals` feature, the [unchecked path](#def-checked)) does not check its inputs: conformance is a precondition of its
API (`cedarx/src/lib.rs`), and the artifact does not carry the schema.
This section describes what the programs do on requests and entities that do
not conform, when nothing checks them. These are the limits of the
unchecked path; `PolicySet` (the default type) rejects all of these inputs (§4.1),
except absent action entities, which it adds. Entities that are not closed (A3) are a
separate case: every end-to-end theorem of cedarx assumes `es.Transitive`, so none covers them.

**The probe.** `cedarx-integration/examples/invalid_probe.rs` compiles 13 policies, each
with one condition, for a small schema (`User { level: Long, name: String }`,
`Admin`, `Doc`, `Group`; action `view in [readers]` with a context of
`n: Long`, `s: String`, `b: Bool`, `ip: ipaddr`, `dec: decimal`,
`tags: Set<String>`; action `edit` for `Admin`). Each policy gets an artifact
of its own, so that a VM failure on one policy does not hide the others. Each
artifact runs on 23 input cases: one valid case, and 22 that each break the
schema in one way. The probe compares, policy by policy, cedar-policy's
`Authorizer::is_authorized` with no schema against cedarx's
`UncheckedPolicySet::is_authorized` (the full program) and `UncheckedPolicySet::decide` (the
decision program). It also writes the artifacts and the protobuf
`AuthorizationRequest`s, on which `cedarx-spec` compares the Lean VM
(`isAuthorizedP`, `decideP`) with `Cedar.Spec.isAuthorized`:

```console
$ cd cedarx-integration && cargo run --release --example invalid_probe [OUT_DIR]
$ spec/.lake/build/bin/cedarx-spec OUT_DIR/<policy>/full.cepa OUT_DIR/<policy>/requests/*.pb --iters 1
$ spec/.lake/build/bin/cedarx-spec OUT_DIR/<policy>/decision.cepa OUT_DIR/<policy>/requests/*.pb --iters 1
```

Of the 299 pairs of policy and case, the Rust side disagrees with cedar-policy
on 34. None of the 22 invalid inputs is rejected when it is packed, by either
VM. The cases that agree everywhere are an undeclared extra context attribute,
a missing required entity attribute (`attrDoesNotExist` is a dynamic check),
an absent principal entity or one of a wrong type read with `.level`
(`entityDoesNotExist`), a `Set<Long>` where `Set<String>` is declared, with
`contains`, and a request for `edit` with an undeclared context.

The compiled code depends on the schema in the ways below; the counts are of
the 34 disagreements.

**Wrong tags (7): a fault in Rust, a wrong value in Lean.** The Rust kernel
checks the tag of each operand (`operands_ok`, `cedarx/kernel/src/exec.rs`).
On a mismatch it stops with `VmFailure::Fault`, and `is_authorized` returns
`AuthzError::Vm` for the whole set. Cedar instead reports `typeError` for that
one policy and answers. The cases: `context.n = "x"` with `<` (in a permit and
in a forbid), `context.b = 1`, `context.s = 7` with `like`, `context.ip` given
as a string, `context.tags` given as a string, and `principal.level = "high"`
with `>`. The Lean VM (`CedarxSpec/Exec/VM.lean`, `go`) does not test the tag
in most instructions (`lssint`, `leqint`, the arithmetic, `jmpfal`/`jmptru`,
`notbol`, `strlik`, `isempt`, `istype`, `inuids`, the set operations,
`hastag`/`gettag`, the extension opcodes): it reads the payload as the type
the instruction expects, so `context.b = 1` and `level = "high"` give allow
where the Cedar Lean spec denies. Only `getatr` and `hasatr` test the tag, and raise
`typeError` as Cedar does. `InstrSem` maps Cedar's `typeError` to `fault`,
since the only way Cedar's operators raise `typeError` is a wrong operand
shape; the Rust proofs simulate `InstrSem`, so the Rust fault is the specified
behavior, and the Lean VM proofs say nothing about runs that `InstrSem` faults
on.

**Extension values (5).** `decimal`, `datetime` and `duration` have tags of
their own (`BYTECODE_DESIGN.md` §5.1), so `context.n = decimal("0.0003")` or
`datetime("1970-01-01")` with `context.n < 5`, and `context.dec = 5` with
`context.dec.lessThan(decimal("1.0"))`, are faults in Rust, as the wrong tags
above are. The Lean VM's `lssint` and `declss` read the payload without testing
the tag, and give allow where Cedar raises `typeError`.

**Folding by type (5).** The compiler replaces a node whose typing is safe
(`safeT`) and typed `true` or `false` with that boolean
(`CedarcSpec/Exec/Safe.lean`), so the conjuncts the typing decides `true` are not
compiled. The decision path drops policies that are typed `false`
(`Exec/DecisionPath.lean`). These tests then never run on the input:

| policy condition | input | Cedar | both VMs |
|---|---|---|---|
| `context has n` (`n` required) | `n` missing | false | true |
| `principal has secret` (undeclared) | entity with `secret` | true | false |
| `principal in Group::"g"` (no `User` parent declared) | entity with parent `Group::"g"` | true | false |
| scope `principal is User`, action `view` | principal `Admin::"a"` | false | true |
| same | principal `Robot::"r"` (undeclared type) | false | true |

**Action dispatch and the action hierarchy (13).** The paths split the
program into classes of actions. The last class has no test (`dispatchIn`,
`CedarcSpec/Exec/IR.lean`), because a request of an environment of the schema
has one of the schema's actions, and each class is typed with its
environment's action substituted. With `Action::"delete"`, which the schema
does not declare, the request runs the code of the last class, where
`action == Action::"view"` holds: 11 of the 13 policies go from deny under
Cedar to allow in the VMs, and the other two are not satisfied either way.
`action in Action::"readers"` is decided from the schema's hierarchy, not the
store's: Cedar denies when the action entities are absent, or when `view`
lacks its parent, and the VMs allow (2). cedar-policy adds the action entities
itself when entities are built with a schema; the probe builds them with no
schema. Of these mechanisms, this one has the most security impact: an
undeclared action gets the permissions of the default class.

**No error handler where the typing is safe (4).** The compiler gives no handler to a policy
whose typing is safe in every environment of its leaf, in the decision program (`safeItem`) and in the
full program (`block` with `safeAnns`, `Exec/Structure.lean`; `safeT`, Definition 4 of
`COMPILER_DESIGN.md`). A safe expression can read an attribute of `context` or of a record
inside it, which the schema requires but a request that does not conform to it can lack. The
`attrDoesNotExist` is then uncaught, and a program that ends otherwise than with `haltpg` is a
fault (`CedarxSpec/Exec/Authorizer.lean`), so `decide` fails where Cedar denies and
`is_authorized` fails where Cedar reports the error. Such a request is rejected by the checks of
the compiled schema (§4.1) before a program runs, so the behavior of the programs on it is
unspecified, and the theorems cover the requests of the schema's environments only. The same holds
for a policy that needs a handler for a later conjunct: its leading safe conjuncts are tested before the
handler (`COMPILER_DESIGN.md` §7, Definition 19a), so a read of a missing `context` attribute there
is uncaught as well, in both programs.

**Failure reporting.** In Rust, a fault in one policy aborts the
response for the whole set. A caller that treats an error as a deny fails
closed, but the determining and erroring policies of the others are lost.

The probe does not cover: non-canonical inputs (§3.4); entities that are not closed
(its stores come from `cedar::store`, built from cedar-policy's `Entities`, which closes the
ancestors, so `Store::from_json` and `Store::from_protobuf` are not exercised on unclosed ancestors); the `plain` planning
mode (`cedarc` uses `dispatch`); schemas where the last class is another action's; and `true && b` with
a non-boolean `b`, which the compiler lowers to the code of `b` (`Exec/Compiler.lean`).

### 4.3 What the checks do not establish

**`InputsCanonical`.** The checks of the compiled schema do not establish it. On the checked entry
points we derive it from the packer's acceptance and `PW` (§3.4). It stays a hypothesis of the
unchecked theorems and of cedarz (`GUARANTEES.md` A2). The packers keep the
fields of a record sorted by key bytes and reject any other order, and remove the repeated elements
of a set without sorting them (`BYTECODE_DESIGN.md` §6.2).

**Partial checks.** The programs depend on less than full conformance (§4.2 lists what they use). A
checker restricted to that would be cheaper, but its theorem would not be Cedar's
`InstanceOfWellFormedEnvironment`.

**Wrong-tag operands.** An operand with the wrong tag makes the VMs fault, and a fault fails the
whole request, while Cedar raises `typeError` in the policy and keeps the response. The checks of the
compiled schema reject the inputs that produce such operands before a program runs, so the behavior
is unspecified only for inputs outside the schema.

## 5. Testing

The commands, in the order `scripts/verify_all.sh` runs them, are in the README ("Build and
test"). This section describes what each suite checks. The counts of cases and requests are printed by
the suites and are not repeated here, since they change with the fixtures.

**Inputs.** The fixtures are the directories of `benches/` and the use cases of cedar-examples (a
checkout named by `$CEDAR_EXAMPLES`; `hotel_chains` and `sales_orgs` give a static and a templated
case each). The cedar-benchmarking corpus is read from the `corpus/` directory of
cedar-benchmarking (in cedar-spec), found through `$CEDAR_BENCHMARKING_CORPUS`. Both are read in
place and not copied into the repository. The tests that compare `cedarc` with the Lean `cedarc`
(`backend_diff`, `cli_diff`, `formats`, `ir_dump`, in `cedarx-integration`) assert the number of cases of the benchmark set
(`EXPECTED_BENCH_CASES` in `cedarx-integration/src/fixture.rs`), so they fail when cedar-examples or
the corpus is missing. The other tests of `cedarx-integration` and those of `cedarz` skip the cases that are not present.

### Lean (`cd spec && lake exe tests`)

- `Tests/Differential.lean`: most cases compare the compiled programs with `Cedar.Spec.evaluate` and
  `isAuthorized`. Each case first checks that the request and entities conform to an environment of
  the schema (`conformsTo`, using Cedar's `requestMatchesEnvironment` and `entitiesMatchEnvironment`).
  `packedDecisionAgrees` compares `isAuthorizedP` on the full program in both modes, `decideP` on the
  decision program, and `decideProg` on `compileDecision`'s, with `isAuthorized`, and checks that each
  kind returns `wrongKind` on the other entry point.
- Suites named for what they cover: two environments of one compilation (a schema with two actions,
  so the decision program dispatches); `datetime`, `ip` and the extension functions; hand-written
  programs for what compiled code does not produce (a program that ends without `haltpg`, an uncaught
  error, `pickst`); what the decision path removes (a scope-only policy has no handler and reads no
  request variable but the action); classes of actions in the decision path
  (`Tests/DecisionClasses.lean`, which fails when the position is dropped from the class key); shared
  subexpressions; the action hierarchy in the full response and the decision; SHA-256 (the FIPS 180-4
  vectors and messages at the padding boundaries); artifact metadata (the hash, the payload and the
  sections read back by `Cli/Decode.lean`, a hash of the wrong size, sections out of order, an unknown
  critical section rejected); `Tests/Safe.lean` (policies that are safe have no handler, those that are
  not have one, and all agree with Cedar); `Tests/TemplateBlocks.lean` and `Tests/Template.lean`
  (`hasValidLink` against a search over candidate uids, `compileSetT` rejections, both kinds against
  `isAuthorized` of the linked set, the links section decoded and encoded again to the same bytes);
  `Tests/SchemaCheck.lean` (the `.cesc` decoder: the decoded id and tables equal the encoded ones, a
  trailing byte and a truncation are rejected, `uidValidIn` equals `slotUIDValid`);
  `Tests/SinglePass.lean` (what the compiler accepts against `validatePolicies`);
  `Tests/NormalizeTyped.lean` (the typing `normMerged` returns against `mergedIn` of the policy it
  returns); `Tests/AtypeAll.lean` (`atypeAll` against `merge` of `atype`, and its roots against
  `typeOf`).
- Checkers built next to the tests: `cedarx-proto-check` (the Lean restatement of cedar-spec's
  protobuf decoder of entities against cedar-spec's own), `cedarx-schema-check` (the compiled
  schema's checks against Cedar's validation) and `cedarx-template-check` (link validity).

### cedarx (`cd cedarx && cargo test --release --features cedar,internals,experimental,turbo-memo`)

The tests of `cedarx` alone, which need no compiler:

- `tests/api.rs`: hand-written artifacts and the program structure (a second handler, a slot out of
  range, a catch that jumps back and runs out of fuel, a handler above height 0 rejected at load
  time, an artifact of the other kind rejected by `from_bytes`, the metadata read back, a hand-written
  links section). The doctests of `cedarx::kind` check that `is_authorized` on a decision set and
  `decide` on a full set do not compile.
- `tests/ext_parsers.rs`: the extension-value parsers of the loaders (`UncheckedStore::from_json`, `from_protobuf`) against
  Cedar's (`cedar-common/verif/CommonProofs`). `tests/turbo_readers.rs` and `tests/turbo_memo.rs`: the `turbo` lookups and
  memos against the kernel's.

### cedarx-integration (`cd cedarx-integration && cargo test --release --features experimental,turbo-memo`)

The crate for what needs both `cedarc` and `cedarx`: it depends on both, calls the `cedarc` library in process, and neither depends on
it. The tests need `cedarx-spec`, `cedarx-proto-check` and `cedarx-template-check`, and `cli_diff` and `formats`
need the `cedarc` binary (`cargo build --release` in `cedarc/`).

- `tests/differential.rs`: both programs (one artifact of each kind) against cedar-policy's
  authorizer, comparing the whole response on every request, on the fixtures and the
  cedar-benchmarking tasks (`cbm/...`). For a case with templates, links are generated
  (`fixture::with_links`: per template, up to 64 links over the store's entities and a non-entity uid
  per type, kept when `cedarx-template-check` accepts them), and both kinds and both loaders are
  compared with cedar-policy on the linked set. The one such case is `tax_preparer`.
- `tests/random.rs` (`RANDOM_STORES`, 40 by default): random stores for the `ops` schema
  (`benches/ops`).
- `tests/schema.rs`: the compiled schema against cedar-policy's validation with the schema, on the
  fixtures' inputs and on inputs derived from them by changing one thing (§4.1).
- `tests/proto_spec.rs`: the protobuf loader against `cedarx-proto-check`, on cedar-policy's
  encodings of the fixtures and random stores and on mutations of them.
- `tests/format.rs`: the Rust decoder of the artifact against the Lean one (`cedarx-spec --decode`),
  on the fixtures' artifacts and mutations of them (`FORMAT_MUTANTS` per artifact, 200 by default):
  every artifact the Rust decoder accepts is decoded by the Lean decoder and re-encodes to the same
  bytes. With `cedarx-spec --limits`, both measure each program of the benchmark artifacts the same,
  and accept and reject the same programs at the limit on literal bytes
  (`BYTECODE_DESIGN.md` §4.5).
- `tests/templates.rs`: link validity in Lean against `validatePolicy` and against cedar-policy,
  `cedarc` rejecting a template with no valid link and an invalid link, `PolicySet` with links, and
  `static_bytes_unchanged` (with `CEDARC_BASELINE` set to another `cedarc`, every case without
  templates compiles to the same bytes with both, for both kinds).
- `tests/relink.rs`: `relink_bytes` on the cases with templates, both kinds. Random sequences
  of relinks, each byte-identical to a compile of the same links (input hash aside) and loading with
  both loaders; each candidate link of the Lean link check, added alone, accepted iff the check
  accepts it; and the relinks that must fail (a removed id that is not a link, an added id that is a
  static policy, a template or a remaining link, one id added twice, a static policy in the links, an
  unknown template, an artifact without section 2, a compiled schema of another schema, an artifact
  without templates).
- `tests/multi.rs`: `MultiPolicySet` and its session and checked forms: hand-written splits, the sets
  it rejects, and `split_cases`, which splits every fixture and task by policy and by principal and
  resource scope and compares the runner on the subsets with cedar-policy on the whole set and with one
  artifact of the whole set.
- `tests/overlay.rs`, `tests/slice.rs`: the experimental APIs against the store that holds all the
  entities, and against the unsliced set (`ENTITY_OVERLAY_DESIGN.md` §11, `SLICING_DESIGN.md` §9).
- `tests/response_digest.rs` and `cedarx/scripts/turbo_digest_check.sh`: a digest of the responses to every
  fixture request, equal with and without `turbo`. `tests/turbo_gate.rs` (with `turbo-memo`) checks the memo gate's
  estimate on some fixtures, and that forcing the memos on or off gives the same responses.
- `src/fixture.rs` (`cedarx_integration::fixture`), shared by the tests and the examples: the fixtures (`load`, `load_single`,
  `load_named`, `load_tasks`), the cases (`cases`, `bench_cases`) and helpers (`Fixture::artifacts`,
  `Fixture::packed`, `lean_exe`, `Rng`, `time`). The cedarz tests read the same fixtures through it. `src/lib.rs` has
  `compile_bytes`, `compile_schema_bytes`, `relink_bytes` and the loaders on top of them, which call the `cedarc` library;
  `src/cli.rs` runs the binary, for the one benchmark that times it (`examples/relink.rs`).

### cedarc (`cd cedarc && cargo test --release --workspace`)

The tests of the kernel, `tests/input.rs` and `tests/dump.rs` (the Lean `cedarc-dump`, `lake build cedarc-dump` in `spec/`). The tests that
compare the Rust `cedarc` with the Lean one on the benchmark cases use the fixtures of `cedarx` and are in `cedarx-integration`: they need the Lean `cedarc` and
`cedarc-dump` (`lake build cedarc cedarc-dump` in `spec/`) and the two input directories above. They are `backend_diff` (the compiler's stages),
`cli_diff` (the executables, byte for byte), `formats` (the Cedar text, JSON and protobuf inputs give the same bytes as the
`ValidationRequest`) and `ir_dump`, and the tests of one stage (`relink_read`, `relink_write`, `schema_decode`, `schema_decompile`,
`schema_diff`, `static_diff`, `template_diff`, `typing_diff`).
They test the main crate and the cases where a Rust stage fails, which the partial refinement of
`cedarc/verif` does not cover.

### cedarz (`cd cedarz && cargo test --release --features cedar`)

On the same fixtures: a run on the concrete input against cedarx's result slots, runs on random
partial inputs made from it against the concrete answer, and the same leaves on both indexes
(`tests/differential.rs`); the catalog of partial inputs against `catalog/expected.txt`
(`tests/catalog.rs`); the reads the schema's tables answer (`tests/schema_facts.rs`). `cedarz-spec` and
`spec/scripts/cedarz_smoke.sh` test the Lean symbolic VM against the Lean VM
([`symbolic-vm-design.md`](symbolic-vm-design.md) §11).

### The demo

`demo/demo.sh all` compares the Rust VM, the Lean VM, cedar-policy and the Lean spec on the same
artifacts.

### Benchmarks and probes

`cedarx-integration/examples/bench.rs` times single requests (§6), `batch.rs` batches (§6.1), `relink.rs` relinking
(§6.2), `memory.rs` memory (§6.3) and `schema_check.rs` the schema checks. `sizes.rs` writes the sizes
of `figures/bench-size-ranked.png`, and `invalid_probe.rs` is the probe of §4.2. `multi_cost.rs` times
`MultiPolicySet` on a case split into 1 to 32 artifacts. `kbench.rs`, `counters.rs`, `prof.rs` and
`cedarx/scripts/ab.py` are the tools of `BYTECODE_DESIGN.md` §6.7. `examples/walkthrough.rs` is the Rust step
of the README's walkthrough.

## 6. Performance

The tables are generated: `cedarx/scripts/bench_table.py --write-design`
(after `cargo build --release` in `cedarc/` and `lake build cedarx-spec` in `spec/`) runs the Rust bench and the Lean VM on the
same requests and writes them.

The sliced sets of `SLICING_DESIGN.md` (experimental) have their own benchmark,
`cedarx-integration/examples/slice_bench.rs`, and its numbers are in §11.1 of that document; no row of the tables below
uses them.

The Rust benchmarks and examples are those of `cedarx-integration`, which builds `cedarx` with `internals`: the timings of
the VM time `UncheckedPolicySet`, `UncheckedSession` and `UncheckedStore`, which do not check
their inputs, and the validation rows time the checked `PolicySet` and `Store`.

- **Cases.** The tables have 55 cases: 22 fixtures of `benches/`, 7 use cases of cedar-examples and 26
  `cbm/` cases (below). The fixtures of `benches/` are the six synthetic fixtures of `Bench/Main.lean`
  (`scope_eq` to `large_hierarchy`, the directories with a `request.json`), `ops`, seven fixtures
  written by `benches/gen_domains.py` (`bank_transfers`, `clinical_records`, `doc_sharing`, `iot_fleet`,
  `k8s_authz`, `saas_tenants`, `verified_access`; the script describes the deployment that each models), and the
  eight `guard_*` fixtures of the same script (one policy shape each, for the safe conjuncts tested
  before the error handler, `COMPILER_DESIGN.md` Definition 19a; `benches/README.md`), which are in the
  tables between `doc_sharing` and `hotel_chains`. The requests of the fixtures
  other than the six synthetic ones are generated from the schema. The use cases of
  cedar-examples (`$CEDAR_EXAMPLES`, read in place, not copied) are `hotel_chains`,
  `hotel_chains/templated`, `sales_orgs`, `sales_orgs/templated`, `streaming_service`, `tags_n_roles` and
  `tax_preparer`.
  The cedar-benchmarking corpus (`$CEDAR_BENCHMARKING_CORPUS`, the `corpus/` directory of
  cedar-benchmarking in cedar-spec; read in place, not copied) adds the cases named
  `cbm/<task>`, loaded by `fixture::load_tasks`: 22 `cbm/generated/*` cases, `cbm/tinytodo` and
  `cbm/oopsla/{tinytodo,gdrive,github}`. A task has no requests of its own that the bench uses
  (cedar-benchmarking's requests come from `cedar-policy-generators` and are not reproducible
  without that crate), so they are generated as for the differential fixtures
  (`cedarx-integration/src/fixture.rs`): every (principal, action, resource) the schema allows
  over the task's entities (none if the task has no entities file) plus one non-entity UID per
  type, with the empty context and two contexts built from the action's context type (booleans
  `true`, then `false`), keeping those cedar-policy accepts against the schema. A task whose
  policy, schema and entities files have the same bytes as a `benches/` fixture or an earlier
  task is skipped as a duplicate, and a task without a Cedar schema (`clauses-1kb`,
  `clauses-10kb`) is not loaded. The three cases with templates (`tax_preparer` (§5),
  `hotel_chains/templated`, `sales_orgs/templated`) get links generated as in the differential test
  (`fixture::with_links`), and their policies column counts the static policies and the links.
- **Rust.** `UncheckedPolicySet::is_authorized` (the full program, `cedarc --full`) and
  `UncheckedPolicySet::decide` (the decision-only program, `cedarc --decision`) on
  requests packed beforehand, on the sets `UncheckedPolicySet::from_bytes` loads (no
  load-time rewrites; §6.1 has them), and
  `cedar_policy::Authorizer::is_authorized`, which computes the whole
  response on cedar-policy's own data structures.
- **Lean.** `cedarx-spec --summary` on the two artifacts the Rust bench compiled and the
  first 100 of its requests: `isAuthorizedP` (full), `decideP` (decision) and
  `Cedar.Spec.isAuthorized` compiled to native code (spec). It checks that the
  three agree on every request.
- **Loading** (second and third tables), in the same Rust bench, as in
  production: no schema at authorization time and no request validation, on
  either side. The policies are compiled offline to the artifact. The entities
  are loaded from JSON and from protobuf, by cedar-policy and by the VM's own
  loaders (`BYTECODE_DESIGN.md` §6.4); for JSON, the table also has the VM through cedar-policy's
  parse (`cedar::store`). Both encodings
  are written by cedar-policy, which lists every ancestor of an entity, not
  only its parents. The entities of a task without an entities file are the
  schema's action entities.
- Both check the decisions against cedar-policy before timing. The
  differential test (`cedarx-integration/tests/differential.rs`) also runs the tasks,
  comparing the whole response.

The same numbers as charts, from `cedarx/scripts/bench_chart.py` on the rows
of the run, which `bench_table.py --write-design` writes to
`figures/bench-rows.json`, each as PNG and as PDF (vector, the same name). The times of
the cases differ by up to six orders of magnitude, so each category is two figures
with all 55 cases in one panel (the code is in `cedarx/scripts/chart_lib.py`):

- `figures/<name>-ranked.png`: one row per case, from the slowest baseline (at the top)
  to the fastest, with the baseline's value at the right of the row, and one dot per
  system on the ratio of the baseline to the system, log scale. A dot right of the
  grey line (1×) is faster, or smaller, than the baseline. The title has the
  geometric mean of each ratio.
- `figures/<name>-scaling.png`: the value of each system against the baseline's on
  the same case, both log scale, with the lines of the same value and of 10, 100 and
  1000 times smaller. It shows whether the ratio depends on the scale of the case.

The categories (`<name>`) and their baseline are:

- `bench-authz`: authorization per request, mean; cedar-policy is the baseline, and the
  systems are cedarx (full and decision-only programs), cedarx-spec (the same two)
  and the Cedar Lean spec; `bench-authz-pct`: the same at the p50 and the p99 of single
  calls, in two panels;
- `bench-cold`: the cold start, loading the policies and the entities and
  authorizing one request, no schema, timed end to end; the baseline is cedar-policy
  from JSON, and the other paths are cedar-policy from protobuf entities and from
  all protobuf, and cedarx from JSON and from protobuf; `bench-cold-pct`: the p50
  and the p99 of the same runs;
- `bench-validated-cold`: the cold start with the schema, the entities and the
  request validated, everything from protobuf, cedarx against cedar-policy;
- `bench-validated-authz`: one request on a store already loaded and validated,
  the request built with the schema and authorized (cedar-policy, the baseline), or
  packed into a reused buffer, checked and run (cedarx, full and decision-only
  programs), with the same without validation for reference;
- `bench-offline`: the schema parse and `cedarc` against cedar-policy's validator;
- `bench-batch` (§6.1): the time per request of a batch of N requests with the load
  included, for N = 10, 100 and 1000, cedarx against cedar-policy at the same N;
- `bench-memory` (§6.3): the live heap after loading the policies, the entities and
  everything with validation, and the bytes allocated per authorization, four panels,
  cedarx against cedar-policy, drawn by `cedarx/scripts/memory_chart.py` from
  `figures/memory-rows.json`;
- `bench-turbo` and `bench-turbo-optims` (§6.4): the time of the `turbo` and `turbo-memo` builds over the default build's, for
  the decision and the full programs, on sets loaded by `from_bytes` and by `from_bytes_with` with `optimize: true`, drawn by
  `cedarx/scripts/turbo_chart.py` from `figures/turbo-rows.json`;
- `bench-size`: the size of each policy set as cedar-policy's protobuf and as each of the
  two artifacts against its text (`PolicySet::to_string`), and the size of the schema as
  cedar-policy's protobuf (`Schema::encode`) and as the compiled schema (`.cesc`,
  `cedarc --schema`) against its text (`schema.cedarschema`), drawn by
  `cedarx/scripts/size_chart.py` from `figures/size-rows.json`. `figures/bench-size-parts.png`
  has the parts of each artifact as shares of it: the header with the metadata, policy
  table and kind byte; the sections of the metadata, which on a set with templates hold
  the templates and the link rows, and in the decision artifact the forbids program; and
  the literal arena and instructions of its program.

`figures/bench-cold-steps.png` and `figures/bench-validated-steps.png` have the steps
of the cold start, stacked (each step a separate mean), for six cases from the
smallest to the largest. They are drawn from sums of separate means, so they carry no
percentiles; the percentiles of the end-to-end runs are in `bench-cold-pct`.

The `.cesc` is 0.57× (`cbm/generated/deeply_nested`, 1029 B against 1816 B) to
1.85× (`scope_eq`, 161 B against 87 B) the schema text, median 0.84×; it is larger than
the text on 14 of the 55 cases, all with schemas under 2.5 KB, where its fixed part (among
it the 32-byte schema id of the header) weighs most. cedar-policy's protobuf of the schema
is 0.57× (`cbm/tinytodo`) to 1.49× (`clinical_records`) the text. The sizes are in
`figures/size-rows.json`, which
`cargo run --release --example sizes` in `cedarx-integration/` writes without timing
anything but `cedarc` (the Rust `cedarc` library, in process, in its `compile_ms`).

<!-- bench-table:begin -->
Measured 2026-12-12 on one AMD EPYC 9R14, one run, by `cedarx/scripts/bench_table.py`
(Rust: 0.3 s per measurement, at most 10000 requests per case; Lean:
300 ms per measurement, the first 100 of the same requests).

**Authorization**, mean ns per request: each measurement cycles through the
case's requests and divides the elapsed time by the number of calls. "Full"
computes the whole response, "decision" is `compileDecision`'s program;
cedar-policy computes the whole response. The Rust sets are loaded by
`UncheckedPolicySet::from_bytes`, without the load-time rewrites (`BYTECODE_DESIGN.md` §6.8);
§6.1 runs the batches with them.

| case | policies | requests | Lean full | Lean decision | Lean spec | Rust full | Rust decision | full / decision (Rust) | cedar-policy | cedar-policy / Rust full |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 1 | 1 | 629 | 531 | 910 | 56 | 32 | 1.8× | 1073 | 19.2× |
| `hierarchy_in` | 1 | 1 | 668 | 573 | 1062 | 74 | 46 | 1.6× | 1146 | 15.4× |
| `abac_when` | 1 | 1 | 1102 | 965 | 1129 | 92 | 64 | 1.4× | 1321 | 14.3× |
| `acl_scan` | 20 | 1 | 3335 | 3186 | 8206 | 72 | 44 | 1.7× | 7608 | 105.1× |
| `large_context` | 100 | 1 | 12.3 M | 12.3 M | 1.81 M | 59.5 k | 59.6 k | 1.0× | 1.18 M | 19.9× |
| `large_hierarchy` | 100 | 1 | 2.38 M | 2.38 M | 91.6 M | 15.4 k | 14.9 k | 1.0× | 206.0 k | 13.4× |
| `bank_transfers` | 19 | 4114 (100) | 5237 | 4504 | 33.1 k | 385 | 228 | 1.7× | 16.0 k | 41.4× |
| `clinical_records` | 14 | 2772 (100) | 4884 | 4311 | 17.1 k | 356 | 220 | 1.6× | 11.0 k | 31.0× |
| `doc_sharing` | 406 | 6968 (100) | 58.8 k | 37.2 k | 575.5 k | 1345 | 598 | 2.2× | 265.5 k | 197.4× |
| `guard_flag_false` | 20 | 378 (100) | 20.1 k | 18.0 k | 18.1 k | 556 | 486 | 1.1× | 16.4 k | 29.6× |
| `guard_flag_true` | 20 | 378 (100) | 34.7 k | 9187 | 28.2 k | 1065 | 274 | 3.9× | 20.7 k | 19.4× |
| `guard_has_role` | 20 | 378 (100) | 19.0 k | 16.8 k | 37.7 k | 1084 | 984 | 1.1× | 19.9 k | 18.4× |
| `guard_ip_range` | 20 | 378 (100) | 20.7 k | 16.1 k | 153.5 k | 677 | 514 | 1.3× | 24.1 k | 35.5× |
| `guard_middle` | 20 | 378 (100) | 20.9 k | 19.4 k | 19.6 k | 572 | 521 | 1.1× | 17.5 k | 30.6× |
| `guard_or_reads` | 20 | 378 (100) | 34.3 k | 25.5 k | 49.2 k | 2012 | 1494 | 1.3× | 25.4 k | 12.6× |
| `guard_scope_in` | 20 | 378 (100) | 14.3 k | 12.2 k | 23.5 k | 769 | 658 | 1.2× | 15.1 k | 19.6× |
| `guard_three` | 20 | 378 (100) | 34.2 k | 32.4 k | 22.7 k | 877 | 814 | 1.1× | 20.7 k | 23.6× |
| `hotel_chains` | 6 | 201 (100) | 4746 | 4208 | 34.9 k | 252 | 170 | 1.5× | 11.0 k | 43.8× |
| `hotel_chains/templated` | 384 | 201 (100) | 38.3 k | 9906 | 431.0 k | 1882 | 376 | 5.0× | 274.2 k | 145.7× |
| `iot_fleet` | 23 | 4880 (100) | 7280 | 4656 | 23.8 k | 251 | 161 | 1.6× | 14.8 k | 59.2× |
| `k8s_authz` | 24 | 4104 (100) | 12.8 k | 12.5 k | 50.9 k | 555 | 383 | 1.4× | 19.3 k | 34.8× |
| `ops` | 37 | 200 (100) | 12.1 k | 4734 | 75.9 k | 1843 | 114 | 16.1× | 52.1 k | 28.3× |
| `saas_tenants` | 20 | 4488 (100) | 11.4 k | 4154 | 44.1 k | 493 | 145 | 3.4× | 16.5 k | 33.4× |
| `sales_orgs` | 10 | 84 | 4468 | 4043 | 14.3 k | 168 | 114 | 1.5× | 8846 | 52.6× |
| `sales_orgs/templated` | 390 | 84 | 41.8 k | 13.1 k | 276.2 k | 1590 | 263 | 6.0× | 263.4 k | 165.6× |
| `streaming_service` | 6 | 318 (100) | 1694 | 1239 | 7079 | 199 | 130 | 1.5× | 5596 | 28.2× |
| `tags_n_roles` | 2 | 36 | 5671 | 4956 | 5698 | 281 | 231 | 1.2× | 3796 | 13.5× |
| `tax_preparer` | 66 | 45 | 11.7 k | 8464 | 42.4 k | 540 | 386 | 1.4× | 44.1 k | 81.6× |
| `verified_access` | 17 | 540 (100) | 66.3 k | 40.4 k | 85.4 k | 939 | 528 | 1.8× | 16.9 k | 18.0× |
| `cbm/tinytodo` | 4 | 9 | 1552 | 1478 | 7371 | 81 | 49 | 1.6× | 4210 | 52.1× |
| `cbm/oopsla/tinytodo` | 4 | 10000 (100) | 1816 | 1222 | 10.7 k | 176 | 145 | 1.2× | 4541 | 25.8× |
| `cbm/oopsla/gdrive` | 5 | 10000 (100) | 2543 | 2404 | 12.9 k | 258 | 199 | 1.3× | 4536 | 17.6× |
| `cbm/oopsla/github` | 8 | 10000 (100) | 8349 | 7961 | 98.2 k | 467 | 361 | 1.3× | 8721 | 18.7× |
| `cbm/generated/access_control` | 7 | 1024 (100) | 5025 | 2186 | 27.3 k | 242 | 69 | 3.5× | 7114 | 29.4× |
| `cbm/generated/api_gateway` | 7 | 512 (100) | 8402 | 5891 | 23.4 k | 315 | 143 | 2.2× | 7209 | 22.9× |
| `cbm/generated/cdn_edge` | 6 | 1024 (100) | 4811 | 3791 | 28.2 k | 155 | 97 | 1.6× | 6013 | 38.9× |
| `cbm/generated/cicd` | 8 | 1536 (100) | 4232 | 4023 | 8711 | 171 | 99 | 1.7× | 6720 | 39.2× |
| `cbm/generated/cloud_infra` | 7 | 1536 (100) | 3377 | 3161 | 14.6 k | 117 | 91 | 1.3× | 5544 | 47.4× |
| `cbm/generated/data_platform` | 10 | 1536 (100) | 4088 | 2579 | 15.3 k | 213 | 113 | 1.9× | 7459 | 35.0× |
| `cbm/generated/database_acl` | 10 | 2048 (100) | 4123 | 2753 | 17.4 k | 252 | 136 | 1.9× | 7720 | 30.6× |
| `cbm/generated/decimal_simple` | 5 | 1024 (100) | 2436 | 2316 | 8424 | 122 | 96 | 1.3× | 4800 | 39.3× |
| `cbm/generated/deeply_nested` | 8 | 1848 (100) | 15.2 k | 14.9 k | 18.5 k | 322 | 247 | 1.3× | 7426 | 23.1× |
| `cbm/generated/duration_datetime` | 6 | 1024 (100) | 3799 | 2020 | 8681 | 187 | 96 | 1.9× | 5927 | 31.7× |
| `cbm/generated/financial` | 9 | 1536 (100) | 1964 | 1787 | 15.0 k | 171 | 104 | 1.7× | 7560 | 44.1× |
| `cbm/generated/gaming` | 8 | 1536 (100) | 2663 | 2435 | 8093 | 162 | 122 | 1.3× | 6209 | 38.4× |
| `cbm/generated/healthcare` | 9 | 3036 (100) | 6343 | 3443 | 26.6 k | 231 | 77 | 3.0× | 7449 | 32.3× |
| `cbm/generated/iot_platform` | 8 | 1536 (100) | 2112 | 1338 | 12.4 k | 146 | 68 | 2.2× | 6478 | 44.4× |
| `cbm/generated/ip_complex` | 8 | 1024 (100) | 5452 | 2166 | 46.7 k | 178 | 100 | 1.8× | 7572 | 42.5× |
| `cbm/generated/ip_simple` | 5 | 512 (100) | 2720 | 1655 | 35.1 k | 172 | 88 | 2.0× | 5769 | 33.6× |
| `cbm/generated/k8s_policies` | 10 | 2688 (100) | 8134 | 5526 | 16.6 k | 191 | 127 | 1.5× | 7716 | 40.4× |
| `cbm/generated/many_policies` | 50 | 256 (100) | 28.7 k | 4347 | 70.7 k | 2124 | 217 | 9.8× | 44.7 k | 21.0× |
| `cbm/generated/nested_attrs` | 6 | 1024 (100) | 6123 | 5907 | 7369 | 276 | 191 | 1.4× | 5282 | 19.1× |
| `cbm/generated/rbac_deep` | 8 | 1280 (100) | 3054 | 1914 | 9528 | 196 | 87 | 2.2× | 5797 | 29.6× |
| `cbm/generated/trading` | 8 | 1936 (100) | 3016 | 2781 | 18.8 k | 237 | 165 | 1.4× | 7158 | 30.2× |
| `cbm/generated/warehouse` | 10 | 1536 (100) | 2524 | 2320 | 15.3 k | 233 | 127 | 1.8× | 8106 | 34.7× |

**Loading policies and requests**, µs (ms where marked), as in production: no
schema at authorization time and no request validation, on either side. The
policies are Cedar text (cedar-policy, `PolicySet::from_str`), cedar-policy's
protobuf encoding (`PolicySet::decode`, which also checks the decoded set), or
the full artifact (the VM, `UncheckedPolicySet::from_bytes`: decode and verify;
`cedarc --full`). A request is
`Request::new` with no schema (cedar-policy) or `PackedRequest::new` (the
VM), mean over the requests; also `Request::new` with the schema, which
checks the request against it. *Offline* are the schema parse, cedar-policy's
validator, and `cedarc --full` (`cedarc::compile`, called in process: converts, types and compiles).

| case | policies (cedar) | policies, protobuf (cedar) | artifact (VM) | request (cedar) | request with schema (cedar) | pack (VM) | offline: schema | offline: validate | offline: cedarc |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 24.9 | 2.51 | 0.28 | 0.13 | 0.45 | 0.20 | 56.9 | 3.76 | 0.1 ms |
| `hierarchy_in` | 26.0 | 2.49 | 0.28 | 0.13 | 0.45 | 0.21 | 63.4 | 4.05 | 0.1 ms |
| `abac_when` | 34.4 | 3.16 | 0.44 | 0.12 | 0.72 | 0.31 | 65.1 | 4.20 | 0.2 ms |
| `acl_scan` | 113 | 42.2 | 2.40 | 0.13 | 0.45 | 0.21 | 57.2 | 41.8 | 0.4 ms |
| `large_context` | 14.5 ms | 3926 | 248 | 0.12 | 11.7 | 4.35 | 129 | 4477 | 65.7 ms |
| `large_hierarchy` | 2050 | 650 | 52.3 | 0.14 | 0.45 | 0.20 | 77.6 | 894 | 4.5 ms |
| `bank_transfers` | 437 | 114 | 8.75 | 0.12 | 2.71 | 0.86 | 228 | 304 | 1.8 ms |
| `clinical_records` | 284 | 70.6 | 5.42 | 0.12 | 1.47 | 0.50 | 196 | 174 | 1.2 ms |
| `doc_sharing` | 4519 | 1573 | 105 | 0.12 | 0.50 | 0.26 | 166 | 7752 | 32.0 ms |
| `guard_flag_false` | 253 | 75.8 | 5.31 | 0.12 | 1.48 | 0.49 | 100 | 99.4 | 0.6 ms |
| `guard_flag_true` | 304 | 91.2 | 7.95 | 0.13 | 1.46 | 0.49 | 99.3 | 127 | 0.9 ms |
| `guard_has_role` | 292 | 84.1 | 6.77 | 0.12 | 1.47 | 0.48 | 99.6 | 138 | 0.8 ms |
| `guard_ip_range` | 341 | 97.8 | 6.66 | 0.12 | 1.46 | 0.47 | 101 | 153 | 0.8 ms |
| `guard_middle` | 320 | 95.9 | 8.49 | 0.12 | 1.51 | 0.48 | 100.0 | 133 | 0.9 ms |
| `guard_or_reads` | 289 | 79.1 | 6.51 | 0.12 | 1.48 | 0.48 | 99.7 | 108 | 0.8 ms |
| `guard_scope_in` | 324 | 100 | 7.51 | 0.12 | 1.49 | 0.48 | 99.0 | 140 | 0.9 ms |
| `guard_three` | 344 | 97.6 | 8.60 | 0.12 | 1.49 | 0.49 | 100 | 128 | 0.9 ms |
| `hotel_chains` | 163 | 33.1 | 4.91 | 0.12 | 0.44 | 0.24 | 155 | 251 | 1.2 ms |
| `hotel_chains/templated` | 6585 | 661 | 139 | 0.12 | 0.45 | 0.27 | 124 | 1206 | 3.3 ms |
| `iot_fleet` | 440 | 128 | 11.6 | 0.12 | 1.66 | 0.50 | 253 | 675 | 4.3 ms |
| `k8s_authz` | 618 | 170 | 15.5 | 0.13 | 0.50 | 0.27 | 218 | 2100 | 9.5 ms |
| `ops` | 793 | 207 | 21.9 | 0.12 | 1.75 | 0.55 | 173 | 657 | 3.3 ms |
| `saas_tenants` | 304 | 84.4 | 5.65 | 0.12 | 1.10 | 0.48 | 251 | 316 | 1.7 ms |
| `sales_orgs` | 197 | 50.6 | 6.68 | 0.12 | 0.45 | 0.25 | 267 | 252 | 1.6 ms |
| `sales_orgs/templated` | 5789 | 709 | 147 | 0.12 | 0.46 | 0.25 | 250 | 1020 | 4.4 ms |
| `streaming_service` | 166 | 33.6 | 3.95 | 0.12 | 1.62 | 0.43 | 130 | 97.6 | 0.8 ms |
| `tags_n_roles` | 262 | 42.8 | 6.64 | 0.12 | 0.44 | 0.24 | 131 | 156 | 1.3 ms |
| `tax_preparer` | 775 | 141 | 25.9 | 0.12 | 1.73 | 0.57 | 114 | 73.2 | 0.8 ms |
| `verified_access` | 433 | 121 | 10.3 | 0.12 | 5.80 | 1.74 | 167 | 177 | 1.3 ms |
| `cbm/tinytodo` | 78.1 | 13.6 | 1.03 | 0.12 | 0.44 | 0.23 | 159 | 86.9 | 0.6 ms |
| `cbm/oopsla/tinytodo` | 79.0 | 13.2 | 1.04 | 0.12 | 0.44 | 0.26 | 157 | 83.4 | 0.6 ms |
| `cbm/oopsla/gdrive` | 82.9 | 15.1 | 1.40 | 0.12 | 0.44 | 0.26 | 128 | 50.6 | 0.5 ms |
| `cbm/oopsla/github` | 99.9 | 25.3 | 4.13 | 0.12 | 0.44 | 0.26 | 147 | 96.0 | 0.7 ms |
| `cbm/generated/access_control` | 105 | 22.9 | 1.47 | 0.13 | 1.41 | 0.36 | 101 | 43.7 | 0.4 ms |
| `cbm/generated/api_gateway` | 109 | 24.9 | 1.53 | 0.12 | 2.68 | 0.75 | 108 | 37.8 | 0.4 ms |
| `cbm/generated/cdn_edge` | 101 | 21.9 | 1.14 | 0.12 | 1.43 | 0.41 | 117 | 40.6 | 0.4 ms |
| `cbm/generated/cicd` | 134 | 31.6 | 1.74 | 0.12 | 1.27 | 0.38 | 136 | 63.9 | 0.5 ms |
| `cbm/generated/cloud_infra` | 122 | 28.3 | 1.34 | 0.12 | 1.31 | 0.40 | 148 | 56.7 | 0.5 ms |
| `cbm/generated/data_platform` | 149 | 37.6 | 2.09 | 0.12 | 1.50 | 0.45 | 167 | 72.7 | 0.6 ms |
| `cbm/generated/database_acl` | 142 | 36.4 | 2.36 | 0.12 | 1.28 | 0.42 | 150 | 89.6 | 0.6 ms |
| `cbm/generated/decimal_simple` | 87.0 | 17.5 | 0.98 | 0.12 | 1.17 | 0.33 | 91.4 | 32.8 | 0.4 ms |
| `cbm/generated/deeply_nested` | 140 | 34.7 | 2.33 | 0.12 | 1.98 | 0.56 | 163 | 60.9 | 0.6 ms |
| `cbm/generated/duration_datetime` | 206 | 20.1 | 1.31 | 0.12 | 1.33 | 0.37 | 94.1 | 40.0 | 0.4 ms |
| `cbm/generated/financial` | 134 | 33.1 | 1.67 | 0.12 | 1.49 | 0.43 | 131 | 64.4 | 0.5 ms |
| `cbm/generated/gaming` | 125 | 30.7 | 1.94 | 0.12 | 1.15 | 0.36 | 130 | 60.6 | 0.5 ms |
| `cbm/generated/healthcare` | 129 | 31.4 | 1.91 | 0.13 | 1.24 | 0.39 | 153 | 65.9 | 0.5 ms |
| `cbm/generated/iot_platform` | 122 | 29.8 | 1.45 | 0.15 | 1.46 | 0.44 | 142 | 60.2 | 0.5 ms |
| `cbm/generated/ip_complex` | 151 | 34.2 | 1.57 | 0.12 | 1.24 | 0.38 | 111 | 56.6 | 0.5 ms |
| `cbm/generated/ip_simple` | 90.6 | 18.8 | 0.90 | 0.12 | 0.89 | 0.29 | 76.6 | 29.7 | 0.3 ms |
| `cbm/generated/k8s_policies` | 159 | 41.9 | 2.14 | 0.12 | 1.61 | 0.46 | 153 | 77.1 | 0.6 ms |
| `cbm/generated/many_policies` | 470 | 157 | 9.93 | 0.12 | 0.43 | 0.23 | 76.9 | 203 | 1.0 ms |
| `cbm/generated/nested_attrs` | 106 | 23.3 | 1.90 | 0.12 | 1.88 | 0.60 | 153 | 44.1 | 0.5 ms |
| `cbm/generated/rbac_deep` | 99.9 | 24.6 | 1.75 | 0.12 | 0.66 | 0.29 | 121 | 56.5 | 0.5 ms |
| `cbm/generated/trading` | 137 | 32.8 | 1.76 | 0.12 | 1.95 | 0.55 | 131 | 55.7 | 0.5 ms |
| `cbm/generated/warehouse` | 154 | 38.0 | 2.77 | 0.12 | 1.32 | 0.40 | 139 | 78.1 | 0.6 ms |

**Loading entities**, µs (ms where marked). The same entities
in two encodings, both written by cedar-policy from the case's entities (so
they hold the action entities, and every entity lists all its ancestors, not
only its parents): JSON (`Entities::write_to_json`) and protobuf
(`Entities::encode`). JSON: cedar-policy's `Entities::from_json_str` with no
schema, and with the schema (the validated path, which also checks the
entities against it); the VM
through cedar-policy (that parse, then `store`: conversion, packing, index);
the VM's own parser, `UncheckedStore::from_json`. Protobuf: cedar-policy's
`Entities::decode`, which computes and checks the transitive closure, and
`decode_unchecked`, which takes the ancestors as given; the VM's
`UncheckedStore::from_protobuf`. The VM's loaders always compute the closure
(`build_index`). The bench checks that both loaders build the same store as
`store`, byte for byte. *Cold* is loading the policies, the entities and one
request, and authorizing it: cedar-policy against the VM with its own
loader (`authorize`, the full program), for each encoding; *all protobuf* is
cedar-policy with the policies from protobuf too, against the VM from protobuf.

| case | entities | JSON bytes | protobuf bytes | JSON: cedar | JSON with schema: cedar | JSON: VM via cedar | JSON: VM | protobuf: cedar | protobuf: cedar unchecked | protobuf: VM | cold, JSON: cedar | cold, JSON: VM | cedar / VM | cold, protobuf: cedar | cold, protobuf: VM | cedar / VM | cold, all protobuf: cedar | cedar / VM |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 1 | 109 | 20 | 1.81 | 1.86 | 2.49 | 0.75 | 1.16 | 0.52 | 0.53 | 28.0 | 1.28 | 21.9× | 27.3 | 1.06 | 25.7× | 4.86 | 4.6× |
| `hierarchy_in` | 7 | 1052 | 207 | 16.9 | 20.7 | 20.5 | 3.08 | 11.2 | 4.88 | 2.12 | 44.2 | 3.63 | 12.2× | 38.5 | 2.68 | 14.4× | 14.9 | 5.6× |
| `abac_when` | 2 | 236 | 52 | 4.54 | 5.34 | 6.10 | 1.19 | 2.34 | 1.20 | 0.86 | 40.4 | 2.03 | 19.8× | 38.2 | 1.70 | 22.5× | 6.95 | 4.1× |
| `acl_scan` | 1 | 109 | 20 | 1.66 | 1.84 | 2.32 | 0.74 | 1.15 | 0.50 | 0.53 | 122 | 3.42 | 35.7× | 121 | 3.21 | 37.8× | 51.1 | 15.9× |
| `large_context` | 1 | 109 | 20 | 1.67 | 1.85 | 2.33 | 0.72 | 1.17 | 0.52 | 0.51 | 15.7 ms | 313 | 50.3× | 15.7 ms | 312 | 50.4× | 5109 | 16.4× |
| `large_hierarchy` | 6223 | 3833426 | 955823 | 100.8 ms | 118.3 ms | 119.3 ms | 9671 | 72.0 ms | 26.7 ms | 7418 | 103.1 ms | 9739 | 10.6× | 74.3 ms | 7486 | 9.9× | 72.9 ms | 9.7× |
| `bank_transfers` | 52 | 21379 | 8102 | 790 | 861 | 926 | 68.2 | 273 | 194 | 49.2 | 1243 | 78.2 | 15.9× | 727 | 59.2 | 12.3× | 403 | 6.8× |
| `clinical_records` | 49 | 23234 | 8771 | 899 | 934 | 1039 | 77.0 | 273 | 199 | 49.0 | 1194 | 83.2 | 14.3× | 569 | 55.3 | 10.3× | 355 | 6.4× |
| `doc_sharing` | 101 | 37002 | 13184 | 1183 | 1308 | 1359 | 106 | 483 | 302 | 78.1 | 5968 | 213 | 28.0× | 5268 | 185 | 28.5× | 2322 | 12.6× |
| `guard_flag_false` | 19 | 4783 | 1366 | 197 | 200 | 222 | 17.0 | 55.0 | 36.3 | 11.0 | 467 | 23.4 | 20.0× | 325 | 17.4 | 18.7× | 147 | 8.5× |
| `guard_flag_true` | 19 | 4783 | 1366 | 198 | 202 | 223 | 17.0 | 54.9 | 35.6 | 11.1 | 523 | 26.5 | 19.7× | 379 | 20.6 | 18.4× | 167 | 8.1× |
| `guard_has_role` | 19 | 4783 | 1366 | 198 | 200 | 222 | 16.8 | 54.9 | 36.5 | 11.0 | 510 | 25.1 | 20.3× | 367 | 19.4 | 19.0× | 159 | 8.2× |
| `guard_ip_range` | 19 | 4783 | 1366 | 199 | 200 | 223 | 17.0 | 54.9 | 35.8 | 11.0 | 564 | 24.8 | 22.7× | 420 | 18.8 | 22.3× | 177 | 9.4× |
| `guard_middle` | 19 | 4783 | 1366 | 196 | 200 | 221 | 17.1 | 54.9 | 36.4 | 10.9 | 534 | 26.6 | 20.0× | 393 | 20.4 | 19.2× | 168 | 8.2× |
| `guard_or_reads` | 19 | 4783 | 1366 | 195 | 200 | 220 | 16.8 | 55.6 | 36.9 | 10.9 | 510 | 25.8 | 19.8× | 370 | 19.9 | 18.6× | 160 | 8.0× |
| `guard_scope_in` | 19 | 4783 | 1366 | 200 | 198 | 224 | 16.9 | 54.7 | 36.2 | 11.0 | 540 | 25.6 | 21.0× | 394 | 19.8 | 20.0× | 170 | 8.6× |
| `guard_three` | 19 | 4783 | 1366 | 198 | 203 | 223 | 16.8 | 55.2 | 36.5 | 10.9 | 563 | 26.8 | 21.1× | 420 | 20.9 | 20.1× | 174 | 8.3× |
| `hotel_chains` | 22 | 4163 | 1255 | 113 | 148 | 131 | 11.9 | 48.7 | 25.9 | 8.12 | 288 | 17.3 | 16.6× | 223 | 13.5 | 16.5× | 93.0 | 6.9× |
| `hotel_chains/templated` | 22 | 3091 | 737 | 47.6 | 61.4 | 58.0 | 8.03 | 37.5 | 15.2 | 5.09 | 6906 | 150 | 46.1× | 6896 | 147 | 47.0× | 973 | 6.6× |
| `iot_fleet` | 53 | 17365 | 6888 | 651 | 751 | 749 | 55.9 | 235 | 163 | 43.5 | 1106 | 68.2 | 16.2× | 690 | 55.8 | 12.4× | 378 | 6.8× |
| `k8s_authz` | 62 | 13790 | 6240 | 416 | 507 | 490 | 38.5 | 197 | 114 | 31.4 | 1053 | 54.8 | 19.2× | 835 | 47.7 | 17.5× | 387 | 8.1× |
| `ops` | 15 | 7732 | 2822 | 360 | 449 | 433 | 28.8 | 118 | 97.1 | 21.0 | 1206 | 53.2 | 22.7× | 964 | 45.4 | 21.2× | 377 | 8.3× |
| `saas_tenants` | 67 | 28798 | 10495 | 1064 | 1093 | 1185 | 94.6 | 334 | 221 | 59.6 | 1384 | 101 | 13.7× | 654 | 66.2 | 9.9× | 435 | 6.6× |
| `sales_orgs` | 24 | 5670 | 1926 | 117 | 127 | 136 | 15.0 | 61.3 | 27.8 | 9.92 | 323 | 22.1 | 14.6× | 268 | 17.0 | 15.7× | 121 | 7.1× |
| `sales_orgs/templated` | 24 | 5513 | 1877 | 103 | 112 | 123 | 13.8 | 60.2 | 26.8 | 9.22 | 6156 | 163 | 37.9× | 6113 | 158 | 38.7× | 1033 | 6.5× |
| `streaming_service` | 12 | 2289 | 863 | 63.1 | 79.7 | 78.0 | 7.42 | 26.8 | 18.0 | 5.79 | 234 | 12.0 | 19.5× | 198 | 10.4 | 19.1× | 66.2 | 6.4× |
| `tags_n_roles` | 10 | 2505 | 883 | 78.6 | 126 | 94.2 | 7.60 | 32.2 | 21.0 | 6.69 | 345 | 14.8 | 23.3× | 298 | 13.9 | 21.5× | 79.0 | 5.7× |
| `tax_preparer` | 6 | 1520 | 692 | 52.6 | 65.6 | 62.0 | 5.86 | 16.5 | 12.0 | 4.43 | 872 | 32.8 | 26.5× | 836 | 31.4 | 26.6× | 202 | 6.4× |
| `verified_access` | 13 | 1684 | 487 | 37.8 | 46.3 | 45.5 | 4.98 | 21.1 | 11.6 | 3.71 | 487 | 17.9 | 27.2× | 471 | 16.7 | 28.2× | 159 | 9.5× |
| `cbm/tinytodo` | 9 | 1014 | 229 | 15.4 | 16.8 | 19.1 | 2.94 | 11.2 | 4.55 | 1.88 | 97.9 | 4.29 | 22.8× | 93.6 | 3.22 | 29.1× | 29.1 | 9.0× |
| `cbm/oopsla/tinytodo` | 160 | 232203 | 112707 | 10.1 ms | 17.8 ms | 12.5 ms | 857 | 3336 | 2728 | 847 | 10.2 ms | 858 | 11.9× | 3419 | 848 | 4.0× | 3354 | 4.0× |
| `cbm/oopsla/gdrive` | 305 | 337685 | 99765 | 6977 | 8692 | 8307 | 922 | 4264 | 1888 | 722 | 7064 | 924 | 7.6× | 4352 | 724 | 6.0× | 4284 | 5.9× |
| `cbm/oopsla/github` | 605 | 351767 | 135211 | 7278 | 7993 | 8554 | 965 | 3857 | 1776 | 713 | 7387 | 970 | 7.6× | 3965 | 718 | 5.5× | 3891 | 5.4× |
| `cbm/generated/access_control` | 47 | 13924 | 5415 | 463 | 536 | 572 | 43.7 | 167 | 123 | 28.5 | 575 | 45.7 | 12.6× | 279 | 30.5 | 9.1× | 197 | 6.5× |
| `cbm/generated/api_gateway` | 46 | 13610 | 5790 | 486 | 579 | 580 | 40.2 | 166 | 121 | 28.9 | 602 | 42.8 | 14.1× | 283 | 31.5 | 9.0× | 199 | 6.3× |
| `cbm/generated/cdn_edge` | 62 | 27060 | 9319 | 1090 | 1256 | 1332 | 84.8 | 325 | 255 | 47.9 | 1197 | 86.5 | 13.8× | 431 | 49.6 | 8.7× | 353 | 7.1× |
| `cbm/generated/cicd` | 63 | 30462 | 11422 | 1346 | 1779 | 1617 | 91.2 | 372 | 292 | 58.6 | 1487 | 93.5 | 15.9× | 513 | 60.8 | 8.4× | 411 | 6.7× |
| `cbm/generated/cloud_infra` | 108 | 39546 | 13809 | 1175 | 1519 | 1454 | 117 | 487 | 324 | 78.3 | 1303 | 119 | 11.0× | 615 | 80.1 | 7.7× | 521 | 6.5× |
| `cbm/generated/data_platform` | 63 | 35113 | 14598 | 1607 | 2388 | 1948 | 108 | 457 | 382 | 79.8 | 1763 | 111 | 15.9× | 613 | 82.6 | 7.4× | 502 | 6.1× |
| `cbm/generated/database_acl` | 64 | 29091 | 11379 | 1139 | 1320 | 1393 | 91.9 | 362 | 284 | 61.4 | 1289 | 95.0 | 13.6× | 512 | 64.4 | 7.9× | 406 | 6.3× |
| `cbm/generated/decimal_simple` | 47 | 9234 | 3133 | 235 | 273 | 284 | 26.2 | 105 | 61.3 | 16.4 | 326 | 27.6 | 11.8× | 197 | 17.8 | 11.1× | 127 | 7.2× |
| `cbm/generated/deeply_nested` | 60 | 55977 | 19831 | 3367 | 6465 | 3896 | 166 | 656 | 583 | 115 | 3515 | 169 | 20.8× | 803 | 119 | 6.8× | 698 | 5.9× |
| `cbm/generated/duration_datetime` | 47 | 14277 | 4906 | 447 | 508 | 566 | 44.0 | 169 | 125 | 23.3 | 660 | 45.9 | 14.4× | 381 | 25.1 | 15.2× | 195 | 7.8× |
| `cbm/generated/financial` | 63 | 23824 | 8746 | 747 | 870 | 922 | 71.0 | 286 | 196 | 45.6 | 889 | 73.2 | 12.1× | 428 | 47.9 | 8.9× | 327 | 6.8× |
| `cbm/generated/gaming` | 63 | 24039 | 9528 | 939 | 1097 | 1134 | 68.6 | 302 | 223 | 47.5 | 1071 | 71.1 | 15.1× | 434 | 50.0 | 8.7× | 339 | 6.8× |
| `cbm/generated/healthcare` | 83 | 49391 | 21136 | 2152 | 3330 | 2572 | 146 | 609 | 481 | 112 | 2289 | 149 | 15.4× | 746 | 115 | 6.5× | 648 | 5.6× |
| `cbm/generated/iot_platform` | 63 | 28661 | 12165 | 1169 | 1498 | 1406 | 87.2 | 349 | 268 | 62.7 | 1298 | 89.3 | 14.5× | 477 | 64.7 | 7.4× | 385 | 5.9× |
| `cbm/generated/ip_complex` | 62 | 20573 | 7122 | 757 | 902 | 902 | 63.3 | 238 | 161 | 40.6 | 916 | 65.5 | 14.0× | 397 | 42.7 | 9.3× | 280 | 6.6× |
| `cbm/generated/ip_simple` | 46 | 8415 | 2446 | 204 | 245 | 248 | 24.1 | 96.3 | 53.3 | 14.2 | 301 | 25.5 | 11.8× | 193 | 15.6 | 12.4× | 121 | 7.8× |
| `cbm/generated/k8s_policies` | 80 | 45164 | 16828 | 2028 | 2528 | 2438 | 136 | 565 | 445 | 92.7 | 2194 | 139 | 15.8× | 731 | 95.5 | 7.7× | 615 | 6.4× |
| `cbm/generated/many_policies` | 46 | 7014 | 2083 | 152 | 189 | 180 | 18.3 | 85.4 | 42.2 | 12.5 | 667 | 30.6 | 21.8× | 600 | 24.8 | 24.2× | 287 | 11.6× |
| `cbm/generated/nested_attrs` | 62 | 30966 | 12412 | 1476 | 2223 | 1758 | 92.5 | 391 | 313 | 66.9 | 1587 | 95.3 | 16.7× | 503 | 69.6 | 7.2× | 420 | 6.0× |
| `cbm/generated/rbac_deep` | 64 | 15738 | 5249 | 466 | 572 | 543 | 46.0 | 197 | 115 | 32.2 | 572 | 48.2 | 11.9× | 303 | 34.5 | 8.8× | 228 | 6.6× |
| `cbm/generated/trading` | 80 | 37432 | 13995 | 1250 | 1446 | 1572 | 118 | 435 | 334 | 69.7 | 1394 | 121 | 11.6× | 579 | 72.2 | 8.0× | 475 | 6.6× |
| `cbm/generated/warehouse` | 63 | 35910 | 13543 | 1395 | 1647 | 1724 | 112 | 421 | 342 | 70.3 | 1558 | 116 | 13.5× | 583 | 73.7 | 7.9× | 467 | 6.3× |

**Authorization percentiles**, ns per request, p50 / p99: the median and the
99th percentile of single calls, timed one by one (Rust: at least 100 calls
and the time of a measurement, less the median cost of timing an empty
call; Lean: `IO.monoNanosNow` around each call). The calls cycle through the
case's requests, so the spread includes the differences between requests.
Single Rust calls are timed to about 10 ns on this machine, so p50 and p99
below 100 ns are coarse.

| case | Lean full | Lean decision | Lean spec | Rust full | Rust decision | Rust session | cedar-policy |
|---|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 610 / 670 | 530 / 580 | 910 / 1050 | 60 / 80 | 30 / 40 | 100 / 120 | 1070 / 1140 |
| `hierarchy_in` | 650 / 710 | 570 / 620 | 1060 / 1190 | 80 / 90 | 40 / 50 | 120 / 120 | 1160 / 1240 |
| `abac_when` | 1090 / 1190 | 950 / 1040 | 1110 / 1270 | 90 / 110 | 60 / 70 | 160 / 180 | 1320 / 1410 |
| `acl_scan` | 3290 / 3550 | 3180 / 3380 | 8140 / 8660 | 80 / 90 | 40 / 50 | 120 / 130 | 7590 / 8050 |
| `large_context` | 12.2 M / 12.3 M | 12.2 M / 12.3 M | 1.76 M / 1.84 M | 60.6 k / 68.0 k | 59.5 k / 66.8 k | 62.8 k / 70.5 k | 1.18 M / 1.21 M |
| `large_hierarchy` | 2.39 M / 2.44 M | 2.39 M / 2.44 M | 94.5 M / 94.9 M | 14.9 k / 15.8 k | 14.7 k / 16.1 k | 15.0 k / 16.1 k | 205.3 k / 221.7 k |
| `bank_transfers` | 5120 / 6560 | 4550 / 5620 | 32.6 k / 54.3 k | 400 / 720 | 180 / 610 | 620 / 1220 | 15.9 k / 20.1 k |
| `clinical_records` | 4590 / 6690 | 4020 / 6090 | 16.5 k / 26.3 k | 300 / 890 | 170 / 630 | 480 / 1160 | 10.9 k / 13.9 k |
| `doc_sharing` | 58.4 k / 71.9 k | 29.2 k / 62.1 k | 577.8 k / 674.0 k | 930 / 4110 | 220 / 3340 | 1020 / 4160 | 266.4 k / 285.3 k |
| `guard_flag_false` | 20.0 k / 22.2 k | 19.7 k / 21.6 k | 18.0 k / 24.5 k | 560 / 640 | 530 / 580 | 720 / 860 | 16.3 k / 17.6 k |
| `guard_flag_true` | 37.7 k / 54.6 k | 11.3 k / 12.5 k | 28.6 k / 46.0 k | 1170 / 2130 | 340 / 380 | 1330 / 2310 | 20.7 k / 30.7 k |
| `guard_has_role` | 19.1 k / 21.1 k | 18.7 k / 20.5 k | 37.5 k / 49.5 k | 1250 / 1340 | 1210 / 1300 | 1420 / 1600 | 20.9 k / 22.5 k |
| `guard_ip_range` | 21.0 k / 23.3 k | 19.4 k / 22.2 k | 152.8 k / 167.1 k | 700 / 760 | 570 / 700 | 850 / 1000 | 24.0 k / 26.2 k |
| `guard_middle` | 20.7 k / 23.3 k | 20.1 k / 22.2 k | 19.2 k / 26.9 k | 580 / 670 | 560 / 640 | 730 / 880 | 17.4 k / 18.9 k |
| `guard_or_reads` | 36.9 k / 43.9 k | 34.6 k / 41.0 k | 51.1 k / 66.8 k | 2230 / 2540 | 2100 / 2330 | 2410 / 2790 | 25.7 k / 31.0 k |
| `guard_scope_in` | 13.9 k / 18.5 k | 13.5 k / 14.8 k | 23.1 k / 31.9 k | 790 / 1090 | 750 / 840 | 950 / 1290 | 15.2 k / 18.4 k |
| `guard_three` | 34.4 k / 48.1 k | 33.1 k / 47.6 k | 22.4 k / 30.9 k | 900 / 1300 | 840 / 1220 | 1070 / 1500 | 20.7 k / 24.6 k |
| `hotel_chains` | 4800 / 7900 | 3900 / 7220 | 34.5 k / 42.9 k | 220 / 530 | 140 / 450 | 270 / 590 | 10.9 k / 12.8 k |
| `hotel_chains/templated` | 38.7 k / 47.7 k | 9230 / 19.7 k | 442.6 k / 507.3 k | 1960 / 2361 | 370 / 610 | 2020 / 2431 | 275.6 k / 295.9 k |
| `iot_fleet` | 7500 / 8770 | 5240 / 6200 | 23.2 k / 35.2 k | 250 / 510 | 150 / 470 | 420 / 770 | 14.6 k / 17.4 k |
| `k8s_authz` | 12.7 k / 16.1 k | 12.8 k / 15.5 k | 49.7 k / 73.7 k | 540 / 960 | 420 / 760 | 620 / 1080 | 18.9 k / 22.6 k |
| `ops` | 5350 / 65.5 k | 4880 / 5570 | 65.6 k / 169.0 k | 2160 / 4240 | 90 / 400 | 2750 / 4870 | 56.7 k / 76.0 k |
| `saas_tenants` | 11.2 k / 13.9 k | 2520 / 10.3 k | 43.7 k / 72.0 k | 500 / 800 | 100 / 500 | 670 / 1080 | 16.5 k / 19.0 k |
| `sales_orgs` | 4380 / 7430 | 4000 / 7080 | 15.5 k / 20.6 k | 160 / 320 | 100 / 290 | 210 / 380 | 8820 / 9920 |
| `sales_orgs/templated` | 41.6 k / 49.4 k | 14.9 k / 21.7 k | 283.3 k / 362.8 k | 1690 / 1920 | 290 / 470 | 1760 / 2000 | 268.9 k / 286.0 k |
| `streaming_service` | 1710 / 2360 | 1220 / 2010 | 3490 / 47.8 k | 180 / 480 | 110 / 370 | 310 / 620 | 5470 / 9190 |
| `tags_n_roles` | 4440 / 16.9 k | 4270 / 10.9 k | 3660 / 18.5 k | 180 / 960 | 150 / 630 | 240 / 1030 | 2920 / 10.1 k |
| `tax_preparer` | 10.3 k / 15.4 k | 7840 / 12.8 k | 42.4 k / 54.9 k | 470 / 730 | 370 / 640 | 670 / 960 | 43.6 k / 51.0 k |
| `verified_access` | 65.9 k / 112.2 k | 37.1 k / 110.3 k | 82.3 k / 158.9 k | 1100 / 1400 | 400 / 1200 | 2030 / 2670 | 18.2 k / 20.3 k |
| `cbm/tinytodo` | 1770 / 1930 | 1760 / 1920 | 7630 / 8960 | 90 / 110 | 50 / 70 | 140 / 160 | 4290 / 4611 |
| `cbm/oopsla/tinytodo` | 1830 / 2510 | 1240 / 1410 | 12.6 k / 19.7 k | 190 / 280 | 130 / 240 | 240 / 430 | 4560 / 5370 |
| `cbm/oopsla/gdrive` | 2630 / 3610 | 2480 / 3520 | 11.9 k / 20.1 k | 190 / 600 | 140 / 540 | 260 / 650 | 4210 / 6120 |
| `cbm/oopsla/github` | 8040 / 11.9 k | 7770 / 11.5 k | 97.8 k / 159.7 k | 410 / 950 | 300 / 840 | 480 / 1000 | 8060 / 11.4 k |
| `cbm/generated/access_control` | 5110 / 6180 | 2950 / 3650 | 26.0 k / 37.6 k | 250 / 430 | 50 / 210 | 370 / 600 | 7060 / 7920 |
| `cbm/generated/api_gateway` | 8380 / 9760 | 5890 / 6960 | 22.9 k / 32.0 k | 310 / 360 | 140 / 170 | 650 / 880 | 7120 / 7740 |
| `cbm/generated/cdn_edge` | 4850 / 5860 | 3190 / 3900 | 28.1 k / 44.4 k | 180 / 240 | 100 / 150 | 310 / 450 | 6070 / 7410 |
| `cbm/generated/cicd` | 4300 / 5090 | 4120 / 4890 | 8600 / 12.6 k | 160 / 260 | 80 / 210 | 280 / 450 | 6280 / 8010 |
| `cbm/generated/cloud_infra` | 3110 / 4540 | 2960 / 4370 | 13.1 k / 23.6 k | 110 / 190 | 80 / 150 | 230 / 380 | 5370 / 6861 |
| `cbm/generated/data_platform` | 4161 / 5280 | 2780 / 3970 | 15.4 k / 21.4 k | 210 / 310 | 100 / 250 | 350 / 510 | 7450 / 8190 |
| `cbm/generated/database_acl` | 3980 / 5260 | 3420 / 4140 | 17.0 k / 24.3 k | 240 / 390 | 140 / 300 | 380 / 580 | 7520 / 9500 |
| `cbm/generated/decimal_simple` | 2460 / 2990 | 2330 / 2830 | 8380 / 11.1 k | 120 / 190 | 80 / 160 | 220 / 330 | 4800 / 5410 |
| `cbm/generated/deeply_nested` | 15.4 k / 17.7 k | 15.4 k / 17.4 k | 18.1 k / 26.7 k | 320 / 440 | 230 / 380 | 530 / 790 | 7480 / 8310 |
| `cbm/generated/duration_datetime` | 3900 / 4700 | 1530 / 3860 | 8650 / 11.9 k | 190 / 320 | 80 / 230 | 300 / 460 | 6110 / 6890 |
| `cbm/generated/financial` | 1980 / 2300 | 1780 / 2100 | 15.1 k / 19.4 k | 140 / 290 | 80 / 200 | 270 / 490 | 6690 / 8730 |
| `cbm/generated/gaming` | 2631 / 3140 | 2420 / 2900 | 7900 / 10.9 k | 150 / 330 | 100 / 270 | 240 / 470 | 5960 / 8130 |
| `cbm/generated/healthcare` | 6520 / 7770 | 4940 / 6340 | 25.9 k / 41.7 k | 240 / 360 | 50 / 210 | 360 / 550 | 7380 / 8550 |
| `cbm/generated/iot_platform` | 2120 / 2510 | 1350 / 1600 | 12.2 k / 15.4 k | 130 / 230 | 60 / 120 | 260 / 420 | 5910 / 8150 |
| `cbm/generated/ip_complex` | 5391 / 6270 | 2190 / 2690 | 47.6 k / 59.1 k | 190 / 310 | 110 / 160 | 330 / 480 | 7270 / 9550 |
| `cbm/generated/ip_simple` | 2730 / 3020 | 1670 / 1900 | 34.5 k / 41.1 k | 170 / 200 | 90 / 110 | 250 / 290 | 5780 / 6260 |
| `cbm/generated/k8s_policies` | 7910 / 9190 | 5490 / 6570 | 16.3 k / 24.4 k | 160 / 340 | 130 / 220 | 280 / 730 | 7610 / 8850 |
| `cbm/generated/many_policies` | 28.5 k / 32.8 k | 1780 / 20.8 k | 69.0 k / 108.5 k | 2180 / 2310 | 50 / 710 | 2240 / 2420 | 45.0 k / 51.4 k |
| `cbm/generated/nested_attrs` | 6210 / 7380 | 6170 / 7350 | 7310 / 10.7 k | 260 / 470 | 150 / 310 | 520 / 860 | 4530 / 7130 |
| `cbm/generated/rbac_deep` | 3080 / 3830 | 2290 / 3290 | 9270 / 13.1 k | 200 / 260 | 90 / 180 | 270 / 420 | 5770 / 6340 |
| `cbm/generated/trading` | 3000 / 3710 | 2810 / 3480 | 18.2 k / 26.4 k | 260 / 410 | 120 / 350 | 510 / 840 | 6150 / 9220 |
| `cbm/generated/warehouse` | 2530 / 3150 | 2331 / 2900 | 14.9 k / 20.9 k | 200 / 460 | 110 / 310 | 350 / 650 | 7540 / 11.1 k |

**Cold start percentiles**, µs (ms where marked), p50 / p99: load the
policies, the entities and one request, and authorize it, timed end to end
(at least 100 runs), with no schema, on the paths of the cold columns above:
cedar-policy from JSON, from protobuf entities, and with the policies from
protobuf too; the VM from JSON (`UncheckedStore::from_json`) and from protobuf
(`UncheckedStore::from_protobuf`). *Mean* is the mean of the same runs, which is not
the sum of the separate means of the loading table.

| case | cedar JSON | cedar protobuf | cedar all protobuf | VM JSON | VM protobuf | mean, VM JSON | mean, VM protobuf |
|---|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 28.0 / 33.0 | 27.4 / 30.3 | 5.05 / 5.51 | 1.49 / 1.67 | 1.23 / 1.33 | 1.50 | 1.24 |
| `hierarchy_in` | 44.2 / 53.4 | 39.4 / 45.1 | 15.2 / 16.4 | 3.98 / 4.35 | 2.99 / 3.21 | 4.01 | 3.01 |
| `abac_when` | 41.3 / 49.3 | 38.7 / 44.5 | 7.48 / 8.20 | 2.36 / 2.48 | 2.00 / 2.09 | 2.37 | 2.01 |
| `acl_scan` | 122 / 140 | 121 / 137 | 50.1 / 56.8 | 3.96 / 4.34 | 3.65 / 3.94 | 3.99 | 3.67 |
| `large_context` | 15.6 ms / 16.5 ms | 15.8 ms / 16.0 ms | 5219 / 5260 | 322 / 347 | 321 / 342 | 323 | 322 |
| `large_hierarchy` | 103.0 ms / 106.0 ms | 75.5 ms / 76.8 ms | 74.7 ms / 92.7 ms | 9774 / 9943 | 7585 / 7668 | 9778 | 7588 |
| `bank_transfers` | 1284 / 1324 | 753 / 788 | 422 / 449 | 82.7 / 93.1 | 63.6 / 71.2 | 83.0 | 63.7 |
| `clinical_records` | 1231 / 1259 | 597 / 631 | 369 / 394 | 86.4 / 95.8 | 57.4 / 64.9 | 86.8 | 57.6 |
| `doc_sharing` | 6045 / 6150 | 5305 / 5537 | 2364 / 2397 | 224 / 244 | 193 / 209 | 224 | 193 |
| `guard_flag_false` | 471 / 499 | 330 / 355 | 151 / 168 | 24.9 / 27.2 | 18.4 / 19.9 | 25.0 | 18.5 |
| `guard_flag_true` | 517 / 549 | 383 / 411 | 173 / 193 | 27.6 / 32.3 | 21.3 / 23.3 | 27.7 | 21.3 |
| `guard_has_role` | 512 / 540 | 374 / 398 | 166 / 188 | 26.7 / 29.6 | 20.4 / 22.1 | 26.8 | 20.4 |
| `guard_ip_range` | 576 / 610 | 430 / 461 | 182 / 201 | 26.2 / 29.1 | 19.9 / 21.6 | 26.3 | 20.0 |
| `guard_middle` | 544 / 581 | 403 / 441 | 179 / 196 | 28.1 / 31.5 | 21.6 / 23.7 | 28.2 | 21.7 |
| `guard_or_reads` | 516 / 555 | 378 / 405 | 166 / 183 | 27.6 / 30.5 | 21.1 / 22.7 | 27.6 | 21.0 |
| `guard_scope_in` | 544 / 574 | 406 / 435 | 177 / 192 | 27.1 / 30.0 | 20.9 / 22.6 | 27.2 | 21.0 |
| `guard_three` | 569 / 599 | 431 / 458 | 184 / 201 | 28.7 / 31.9 | 22.1 / 24.0 | 28.8 | 22.2 |
| `hotel_chains` | 296 / 330 | 229 / 257 | 96.0 / 114 | 18.1 / 19.6 | 14.2 / 15.3 | 18.2 | 14.2 |
| `hotel_chains/templated` | 6868 / 6966 | 6864 / 7053 | 1006 / 1060 | 160 / 177 | 157 / 173 | 160 | 157 |
| `iot_fleet` | 1147 / 1184 | 722 / 753 | 396 / 423 | 72.0 / 79.5 | 60.3 / 67.5 | 72.2 | 60.4 |
| `k8s_authz` | 1089 / 1140 | 862 / 899 | 407 / 431 | 57.8 / 64.7 | 50.9 / 57.4 | 57.9 | 51.0 |
| `ops` | 1286 / 1407 | 991 / 1074 | 413 / 454 | 58.5 / 66.6 | 50.6 / 59.5 | 57.4 | 50.0 |
| `saas_tenants` | 1438 / 1471 | 679 / 712 | 448 / 473 | 106 / 117 | 71.3 / 79.8 | 106 | 71.4 |
| `sales_orgs` | 343 / 372 | 279 / 306 | 124 / 140 | 23.4 / 25.8 | 18.1 / 19.6 | 23.5 | 18.2 |
| `sales_orgs/templated` | 6263 / 6446 | 6232 / 6368 | 1070 / 1102 | 174 / 193 | 172 / 189 | 175 | 173 |
| `streaming_service` | 251 / 279 | 208 / 230 | 73.5 / 83.8 | 13.2 / 14.4 | 11.5 / 12.4 | 13.3 | 11.6 |
| `tags_n_roles` | 357 / 392 | 304 / 332 | 85.2 / 99.3 | 15.8 / 17.3 | 14.7 / 16.1 | 16.0 | 14.9 |
| `tax_preparer` | 885 / 935 | 838 / 878 | 212 / 234 | 35.8 / 40.6 | 33.2 / 37.7 | 35.9 | 33.5 |
| `verified_access` | 487 / 520 | 464 / 497 | 167 / 184 | 21.1 / 23.5 | 19.5 / 21.3 | 21.1 | 19.5 |
| `cbm/tinytodo` | 102 / 116 | 96.0 / 109 | 30.3 / 34.1 | 5.16 / 5.62 | 3.92 / 4.30 | 5.20 | 3.95 |
| `cbm/oopsla/tinytodo` | 10.2 ms / 10.3 ms | 3483 / 3546 | 3402 / 3460 | 895 / 928 | 875 / 901 | 898 | 877 |
| `cbm/oopsla/gdrive` | 7143 / 7212 | 4386 / 4441 | 4296 / 4355 | 937 / 964 | 736 / 757 | 938 | 737 |
| `cbm/oopsla/github` | 7468 / 7684 | 4008 / 4064 | 3916 / 4000 | 991 / 1016 | 737 / 768 | 992 | 737 |
| `cbm/generated/access_control` | 592 / 621 | 290 / 315 | 201 / 218 | 49.5 / 55.4 | 33.1 / 37.0 | 49.7 | 33.2 |
| `cbm/generated/api_gateway` | 623 / 652 | 295 / 320 | 203 / 221 | 45.7 / 52.2 | 33.1 / 37.1 | 45.9 | 33.2 |
| `cbm/generated/cdn_edge` | 1225 / 1259 | 453 / 480 | 360 / 385 | 90.0 / 99.9 | 53.2 / 59.0 | 90.1 | 53.3 |
| `cbm/generated/cicd` | 1521 / 1576 | 540 / 570 | 421 / 444 | 99.7 / 111 | 63.6 / 71.3 | 100 | 63.8 |
| `cbm/generated/cloud_infra` | 1335 / 1383 | 647 / 676 | 534 / 563 | 121 / 133 | 83.3 / 92.5 | 122 | 83.3 |
| `cbm/generated/data_platform` | 1824 / 1880 | 643 / 680 | 516 / 545 | 119 / 131 | 88.0 / 96.4 | 119 | 88.0 |
| `cbm/generated/database_acl` | 1328 / 1360 | 539 / 568 | 416 / 440 | 99.6 / 110 | 67.0 / 74.5 | 99.7 | 67.0 |
| `cbm/generated/decimal_simple` | 333 / 355 | 202 / 219 | 130 / 143 | 28.7 / 32.0 | 19.3 / 21.5 | 28.8 | 19.4 |
| `cbm/generated/deeply_nested` | 3549 / 3593 | 829 / 864 | 702 / 727 | 172 / 185 | 123 / 135 | 172 | 123 |
| `cbm/generated/duration_datetime` | 562 / 589 | 278 / 300 | 197 / 212 | 53.7 / 61.1 | 27.3 / 30.4 | 53.9 | 27.5 |
| `cbm/generated/financial` | 915 / 949 | 446 / 472 | 333 / 358 | 75.8 / 83.9 | 48.5 / 55.6 | 76.0 | 48.9 |
| `cbm/generated/gaming` | 1101 / 1135 | 455 / 488 | 347 / 372 | 75.2 / 83.9 | 50.9 / 57.7 | 75.4 | 51.1 |
| `cbm/generated/healthcare` | 2429 / 2473 | 771 / 803 | 654 / 685 | 186 / 202 | 132 / 147 | 186 | 132 |
| `cbm/generated/iot_platform` | 1348 / 1391 | 489 / 519 | 384 / 412 | 111 / 125 | 73.3 / 81.7 | 111 | 73.4 |
| `cbm/generated/ip_complex` | 924 / 963 | 400 / 427 | 288 / 310 | 66.8 / 73.8 | 44.5 / 49.7 | 67.2 | 44.7 |
| `cbm/generated/ip_simple` | 311 / 341 | 199 / 223 | 124 / 142 | 26.9 / 30.0 | 16.7 / 18.3 | 27.0 | 16.8 |
| `cbm/generated/k8s_policies` | 2260 / 2299 | 761 / 820 | 626 / 657 | 146 / 161 | 99.6 / 111 | 146 | 99.9 |
| `cbm/generated/many_policies` | 682 / 716 | 612 / 638 | 297 / 320 | 32.2 / 36.2 | 26.3 / 28.8 | 32.3 | 26.4 |
| `cbm/generated/nested_attrs` | 1618 / 1674 | 525 / 552 | 429 / 453 | 97.5 / 108 | 73.9 / 82.7 | 97.7 | 74.1 |
| `cbm/generated/rbac_deep` | 589 / 618 | 316 / 341 | 233 / 252 | 49.0 / 55.4 | 36.3 / 40.5 | 49.2 | 36.4 |
| `cbm/generated/trading` | 1433 / 1466 | 597 / 625 | 479 / 506 | 124 / 137 | 74.5 / 82.3 | 124 | 74.5 |
| `cbm/generated/warehouse` | 1606 / 1654 | 610 / 647 | 479 / 506 | 123 / 137 | 77.1 / 84.8 | 123 | 76.8 |

**With validation**, µs, except the authorization columns in ns per request:
the inputs checked against the schema, from protobuf. cedar-policy parses the
schema from text (`Schema::from_cedarschema_str`) or decodes it from protobuf
(`Schema::decode`), decodes the entities without the closure check and
validates them with the schema (`Entities::from_entities`), and builds each
request with the schema (`Request::new`). cedarx decodes the compiled schema
(`CompiledSchema::from_bytes`, `cedarc --schema`), checks the store once
(`CompiledSchema::check_store`, on a store that has its action entities, so
without `add_actions`, which costs one index lookup per action here) and
each packed request (`check_packed`). *Authorization*
is one request on the loaded, validated store: cedar-policy builds the
request with the schema (validated) or without, then authorizes;
`PolicySet` repacks the request into a reused buffer, checks it and
runs the full (decision) program. *Cold* is the mean of end-to-end runs
(at least 100): the schema (cedar-policy: the faster of text and protobuf;
cedarx: the compiled schema), the policies and the entities from protobuf, one
request, the checks, and authorization (the full program).

| case | schema, text (cedar) | schema, protobuf (cedar) | compiled schema (VM) | entities with schema (cedar) | check store (VM) | check request (VM) | authorization, validated (cedar) | authorization, not validated (cedar) | authorization, checked full (VM) | authorization, checked decision (VM) | cedar validated / VM checked full | cold, validated (cedar) | cold, checked (VM) | cedar / VM |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 57.4 | 5.09 | 0.21 | 1.43 | 0.03 | 0.04 | 1573 | 1219 | 145 | 120 | 10.9× | 11.5 | 1.70 | 6.7× |
| `hierarchy_in` | 63.1 | 6.62 | 0.25 | 15.8 | 0.20 | 0.04 | 1661 | 1311 | 156 | 135 | 10.7× | 27.7 | 3.64 | 7.6× |
| `abac_when` | 65.6 | 5.85 | 0.28 | 3.26 | 0.07 | 0.06 | 2212 | 1483 | 226 | 205 | 9.8× | 15.8 | 2.58 | 6.1× |
| `acl_scan` | 57.4 | 4.91 | 0.21 | 1.44 | 0.03 | 0.04 | 7965 | 7562 | 157 | 131 | 50.7× | 57.0 | 4.30 | 13.2× |
| `large_context` | 130 | 18.4 | 0.51 | 1.44 | 0.03 | 1.41 | 1.20 M | 1.19 M | 63.9 k | 63.5 k | 18.8× | 5171 | 314 | 16.5× |
| `large_hierarchy` | 81.8 | 9.77 | 0.42 | 100.7 ms | 492 | 0.04 | 203.8 k | 203.4 k | 15.3 k | 15.1 k | 13.3× | 103.2 ms | 8064 | 12.8× |
| `bank_transfers` | 225 | 47.6 | 1.20 | 387 | 6.78 | 0.23 | 18.7 k | 15.9 k | 902 | 722 | 20.7× | 611 | 71.5 | 8.6× |
| `clinical_records` | 193 | 49.3 | 1.10 | 395 | 6.67 | 0.13 | 12.9 k | 11.3 k | 660 | 515 | 19.5× | 561 | 69.3 | 8.1× |
| `doc_sharing` | 167 | 43.8 | 0.87 | 672 | 10.3 | 0.05 | 263.3 k | 263.8 k | 1458 | 717 | 180.6× | 2625 | 206 | 12.7× |
| `guard_flag_false` | 100 | 10.3 | 0.42 | 80.4 | 1.70 | 0.13 | 18.4 k | 16.8 k | 892 | 820 | 20.6× | 200 | 20.9 | 9.6× |
| `guard_flag_true` | 99.3 | 10.3 | 0.45 | 80.3 | 1.71 | 0.13 | 22.2 k | 20.6 k | 1387 | 578 | 16.0× | 219 | 24.0 | 9.1× |
| `guard_has_role` | 99.7 | 10.3 | 0.44 | 79.8 | 1.71 | 0.13 | 21.4 k | 19.8 k | 1427 | 1312 | 15.0× | 212 | 23.0 | 9.2× |
| `guard_ip_range` | 99.7 | 10.3 | 0.44 | 80.1 | 1.71 | 0.13 | 25.4 k | 23.8 k | 990 | 815 | 25.7× | 235 | 22.6 | 10.4× |
| `guard_middle` | 100 | 10.4 | 0.46 | 79.4 | 1.70 | 0.13 | 19.6 k | 17.9 k | 891 | 833 | 22.0× | 222 | 24.1 | 9.2× |
| `guard_or_reads` | 99.5 | 10.3 | 0.44 | 80.1 | 1.72 | 0.13 | 27.0 k | 25.1 k | 2349 | 1818 | 11.5× | 213 | 23.7 | 9.0× |
| `guard_scope_in` | 101 | 10.4 | 0.43 | 80.9 | 1.71 | 0.13 | 17.0 k | 15.3 k | 1109 | 986 | 15.3× | 224 | 23.3 | 9.6× |
| `guard_three` | 101 | 10.3 | 0.45 | 80.5 | 1.71 | 0.13 | 21.7 k | 20.1 k | 1210 | 1153 | 18.0× | 227 | 24.7 | 9.2× |
| `hotel_chains` | 157 | 43.5 | 1.31 | 69.2 | 1.23 | 0.04 | 11.5 k | 11.1 k | 358 | 290 | 32.2× | 174 | 18.2 | 9.6× |
| `hotel_chains/templated` | 128 | 39.9 | 1.09 | 51.0 | 0.65 | 0.04 | 285.6 k | 284.9 k | 1947 | 493 | 146.7× | 1063 | 160 | 6.7× |
| `iot_fleet` | 250 | 65.5 | 1.39 | 343 | 6.55 | 0.13 | 16.9 k | 14.9 k | 554 | 446 | 30.4× | 595 | 71.7 | 8.3× |
| `k8s_authz` | 216 | 59.3 | 1.36 | 272 | 4.44 | 0.06 | 19.5 k | 18.9 k | 689 | 512 | 28.3× | 566 | 59.0 | 9.6× |
| `ops` | 174 | 31.3 | 0.90 | 162 | 2.79 | 0.15 | 54.5 k | 52.4 k | 2412 | 526 | 22.6× | 519 | 55.0 | 9.4× |
| `saas_tenants` | 251 | 76.1 | 1.63 | 479 | 7.87 | 0.12 | 18.1 k | 16.9 k | 796 | 428 | 22.7× | 696 | 82.3 | 8.5× |
| `sales_orgs` | 268 | 99.3 | 2.24 | 78.4 | 1.33 | 0.04 | 9488 | 9040 | 273 | 218 | 34.8× | 262 | 23.0 | 11.4× |
| `sales_orgs/templated` | 253 | 96.8 | 1.88 | 77.0 | 1.27 | 0.04 | 269.6 k | 269.4 k | 1703 | 361 | 158.3× | 1190 | 174 | 6.8× |
| `streaming_service` | 132 | 19.7 | 0.71 | 39.9 | 1.05 | 0.12 | 7550 | 5638 | 461 | 392 | 16.4× | 117 | 13.9 | 8.4× |
| `tags_n_roles` | 130 | 24.8 | 0.67 | 46.6 | 0.66 | 0.04 | 4316 | 3902 | 381 | 328 | 11.3× | 137 | 16.8 | 8.2× |
| `tax_preparer` | 115 | 11.5 | 0.43 | 24.3 | 0.65 | 0.13 | 48.3 k | 46.2 k | 914 | 761 | 52.8× | 239 | 38.4 | 6.2× |
| `verified_access` | 168 | 22.8 | 0.68 | 29.5 | 0.46 | 0.61 | 23.3 k | 17.1 k | 2425 | 1958 | 9.6× | 216 | 22.1 | 9.8× |
| `cbm/tinytodo` | 159 | 35.1 | 0.97 | 14.2 | 0.29 | 0.05 | 4692 | 4297 | 191 | 159 | 24.5× | 72.4 | 5.80 | 12.5× |
| `cbm/oopsla/tinytodo` | 156 | 34.9 | 0.98 | 4645 | 116 | 0.06 | 5164 | 4730 | 299 | 266 | 17.3× | 4739 | 1003 | 4.7× |
| `cbm/oopsla/gdrive` | 128 | 24.5 | 0.75 | 5285 | 53.1 | 0.04 | 5125 | 4712 | 364 | 309 | 14.1× | 5378 | 793 | 6.8× |
| `cbm/oopsla/github` | 145 | 39.0 | 0.88 | 5006 | 56.8 | 0.04 | 9305 | 8902 | 581 | 477 | 16.0× | 5109 | 802 | 6.4× |
| `cbm/generated/access_control` | 102 | 13.3 | 0.46 | 228 | 4.26 | 0.09 | 8420 | 6952 | 461 | 280 | 18.3× | 286 | 36.5 | 7.8× |
| `cbm/generated/api_gateway` | 109 | 12.1 | 0.51 | 233 | 4.83 | 0.26 | 10.4 k | 7376 | 895 | 686 | 11.6× | 299 | 39.6 | 7.6× |
| `cbm/generated/cdn_edge` | 114 | 18.3 | 0.57 | 445 | 6.72 | 0.11 | 7383 | 5828 | 396 | 333 | 18.6× | 513 | 59.0 | 8.7× |
| `cbm/generated/cicd` | 134 | 23.1 | 0.79 | 530 | 8.66 | 0.09 | 7968 | 6593 | 388 | 309 | 20.6× | 621 | 72.4 | 8.6× |
| `cbm/generated/cloud_infra` | 149 | 29.2 | 0.93 | 681 | 9.69 | 0.10 | 6943 | 5473 | 355 | 327 | 19.6× | 779 | 93.4 | 8.3× |
| `cbm/generated/data_platform` | 163 | 27.0 | 0.86 | 667 | 12.9 | 0.12 | 9410 | 7859 | 490 | 376 | 19.2× | 775 | 101 | 7.7× |
| `cbm/generated/database_acl` | 148 | 27.3 | 0.85 | 496 | 8.70 | 0.11 | 9338 | 7887 | 516 | 389 | 18.1× | 600 | 76.5 | 7.8× |
| `cbm/generated/decimal_simple` | 89.4 | 11.1 | 0.43 | 146 | 2.40 | 0.07 | 6071 | 4832 | 295 | 271 | 20.6× | 189 | 22.5 | 8.4× |
| `cbm/generated/deeply_nested` | 159 | 23.8 | 0.91 | 1105 | 18.5 | 0.16 | 9804 | 7653 | 686 | 606 | 14.3× | 1207 | 143 | 8.5× |
| `cbm/generated/duration_datetime` | 93.6 | 12.5 | 0.44 | 223 | 3.28 | 0.09 | 7240 | 5772 | 400 | 301 | 18.1× | 278 | 30.4 | 9.1× |
| `cbm/generated/financial` | 129 | 22.3 | 0.74 | 393 | 6.38 | 0.11 | 9086 | 7468 | 426 | 352 | 21.4× | 475 | 57.2 | 8.3× |
| `cbm/generated/gaming` | 131 | 20.9 | 0.76 | 420 | 7.59 | 0.08 | 7522 | 6320 | 354 | 315 | 21.2× | 504 | 61.1 | 8.2× |
| `cbm/generated/healthcare` | 150 | 24.6 | 0.85 | 881 | 16.0 | 0.09 | 8994 | 7638 | 457 | 296 | 19.7× | 987 | 138 | 7.1× |
| `cbm/generated/iot_platform` | 140 | 23.2 | 0.79 | 486 | 8.95 | 0.10 | 8337 | 6718 | 397 | 311 | 21.0× | 582 | 77.8 | 7.5× |
| `cbm/generated/ip_complex` | 112 | 15.5 | 0.54 | 330 | 4.98 | 0.09 | 8910 | 7494 | 388 | 300 | 22.9× | 408 | 50.0 | 8.2× |
| `cbm/generated/ip_simple` | 77.0 | 7.52 | 0.33 | 134 | 1.96 | 0.06 | 7047 | 5994 | 325 | 235 | 21.7× | 176 | 19.1 | 9.2× |
| `cbm/generated/k8s_policies` | 151 | 27.0 | 0.91 | 808 | 13.2 | 0.13 | 9706 | 7975 | 475 | 416 | 20.4× | 925 | 115 | 8.1× |
| `cbm/generated/many_policies` | 76.2 | 6.81 | 0.31 | 120 | 1.88 | 0.04 | 45.1 k | 44.6 k | 2209 | 316 | 20.4× | 348 | 29.4 | 11.8× |
| `cbm/generated/nested_attrs` | 149 | 22.1 | 0.90 | 582 | 10.2 | 0.17 | 7538 | 5533 | 668 | 581 | 11.3× | 664 | 86.1 | 7.7× |
| `cbm/generated/rbac_deep` | 121 | 19.8 | 0.64 | 278 | 4.60 | 0.05 | 6406 | 5746 | 333 | 220 | 19.2× | 347 | 41.7 | 8.3× |
| `cbm/generated/trading` | 126 | 20.9 | 0.72 | 592 | 9.83 | 0.15 | 9657 | 7511 | 586 | 514 | 16.5× | 670 | 88.2 | 7.6× |
| `cbm/generated/warehouse` | 137 | 23.7 | 0.85 | 571 | 9.44 | 0.10 | 9701 | 8221 | 464 | 350 | 20.9× | 682 | 86.2 | 7.9× |
<!-- bench-table:end -->

The tables of §6.1 to §6.4 and `figures/size-rows.json` come from separate runs, dated in each table.

Observations on the tables:

- On the Rust VM, the full program is 12.6× (`guard_or_reads`; 13.4× on `large_hierarchy`, 13.5× on `tags_n_roles`) to 197.4× (`doc_sharing`, 406 policies) faster than cedar-policy, median 31.0×. These sets
  are loaded by `from_bytes`, so the programs run without the load-time
  rewrites; §6.1 runs the batches with them (`BYTECODE_DESIGN.md` §6.8). On the sets
  without templates, the decision-only program is 1.0× (`large_context` and `large_hierarchy`) to 16.1× (`ops`) as fast as the full program.
- The three cases with templates are `tax_preparer` (the policies column counts the static policies and the generated links: 2 +
  64), `hotel_chains/templated` and `sales_orgs/templated`. The full program runs the slot tests of
  every link on every request, and the block of every template some link of
  which holds (§9.2). On `tax_preparer` the Rust full program is 81.6× faster than cedar-policy on the linked
  set (540 against 44.1 k ns). The decision program computes the links only when the decision depends
  on them, stops at the first satisfied link, and in Rust reads only the links
  of the request's buckets (§9.2, §9.5): it is 1.4× faster than the full program on `tax_preparer` (386 against 540 ns), 5.0× on `hotel_chains/templated` (376 against 1882 ns) and 6.0× on `sales_orgs/templated` (263 against 1590 ns). In the Lean VM, which has the early stops
  but no index, the decision program is 1.4× faster than the full
  program on `tax_preparer` (8464 against 11.7 k). Loading the full artifact of `tax_preparer` takes 25.9 µs (the loading table); §6.2 loads
  the relinked artifacts of the three cases in 23.8 to 192 µs. The decision kind also builds the
  index of the links, which these tables do not time.
- The decision-only program is faster where the typing removes work: on
  `scope_eq` and `hierarchy_in` only the principal scope is evaluated, and on
  `ops` and `hotel_chains` most policies are not
  in the request's branch. It gains little where every policy must run:
  `large_context` (conjuncts with arithmetic, neither typed `true` nor safe)
  and `large_hierarchy`, where it is 1.0× and 1.0× as fast as the full program in this run.
  `compileAt` shares a subexpression of the leftmost path of a node that occurs again in it: the conjuncts of
  `large_context` repeat reads of `context` and its attributes, and `resource.owner` is read
  once for the two conjuncts of `large_hierarchy` that use it. `normMerged` nests to the
  right the conjuncts that repeat a read, in both programs, so the full program shares too and
  the decision program has little advantage left on these two cases. In the Lean VM, where each
  `ldvar_ context` erases the 41-field context into the arena again, `large_context` takes 12.3 ms for each of the two programs.
- Policies pinned to a UID (`principal == User::"uN"`, `COMPILER_DESIGN.md`
  §6.1) run through one `jmpact` on the principal, so a request runs the
  policies of its own principal and not all of them. `acl_scan` has 20 permits
  of this kind and `doc_sharing` 400: the Rust full program takes 72 and 1345 ns and is 105.1× and 197.4× faster than cedar-policy; the decision-only program takes 44 and 598 ns. The index applies from 8 pinned policies on, so
  the cases with fewer have no index, and the policies of a
  template are not indexed (§9.5).
- The seven fixtures of `benches/gen_domains.py` that are not `guard_*` check the
  compiler on policy shapes it was not tuned on: scope-less policies over a
  nested context (`verified_access`), several principal and resource types
  (`iot_fleet`, `k8s_authz`), action groups and a tenant-isolation forbid
  (`saas_tenants`), 400 scope-only sharing policies (`doc_sharing`), and
  decimals, datetimes, tags and entity-valued attribute chains
  (`bank_transfers`, `clinical_records`). On them, the Rust full program is 18.0× (`verified_access`) to 197.4× (`doc_sharing`) faster than
  cedar-policy, and the decision-only program 1.4× (`k8s_authz`) to 3.4×
  (`saas_tenants`) faster than the full program, inside the 1.0× to 16.1× of the other cases. The decision-only program has more instructions than
  the full program on six of the seven (`k8s_authz` 1431 against 762, `saas_tenants`
  392 against 295, `doc_sharing` 8723 against 7100, `verified_access` 452 against 427; instruction counts are in `figures/size-rows.json`), and fewer on `iot_fleet` (521 against 575), where it shares the forbids of every class
  (`COMPILER_DESIGN.md` §8).
  `verified_access` is the slowest of the sets of at most 20 policies other than the `guard_*` fixtures
  (939 ns full for 17 policies): every policy reads the context, packing it takes 1.74 µs, and in the Lean VM the full program is only 1.29× faster than the Cedar Lean spec (66.3 k against 85.4 k). On `doc_sharing` the full program takes 1345 ns and the decision-only program 598 ns, and the p99 of the full program is 4.4× its p50 (4110 against 930 ns).
- The eight `guard_*` fixtures have 20 permits each, a cheap check that cannot fail and then an
  entity read (`benches/README.md`). The Rust full program is 12.6× (`guard_or_reads`, whose
  policies are a disjunction of two entity reads and have no safe prefix) to 35.5× (`guard_ip_range`)
  faster than cedar-policy, and the decision-only program 1.1× (`guard_flag_false`, `guard_has_role`, `guard_middle`, `guard_three`) to 1.3× (`guard_or_reads` and `guard_ip_range`) faster than
  the full program, and 3.9× on `guard_flag_true`, whose decision program has 133 instructions against 421. The full program has fewer instructions than the decision program on the other seven (341 against 361 on
  `guard_or_reads`). Where a policy has a safe prefix, the rule that tests it before the handler
  (`peel`, `COMPILER_DESIGN.md` Definition 19a) applies. In the Lean VM the full program is slower than the Cedar Lean spec
  on `guard_flag_false`, `guard_flag_true`, `guard_middle` and `guard_three` (the observation on the Lean VM, below).
- Both programs can hold a policy more than once (`COMPILER_DESIGN.md` §12),
  so either can be larger than the set. Over the 55 cases of the tables (instruction counts in `figures/size-rows.json`), the full program has fewer instructions than the decision-only program on 47,
  among them seven of the `guard_*` fixtures (`guard_has_role` 381 against 401), `tags_n_roles` (384 against 388), `cbm/oopsla/tinytodo` (44 against 81)
  and `verified_access` (427 against 452); the decision-only program has fewer on 4
  (`guard_flag_true` 133 against 421, `streaming_service` 147 against 198, `iot_fleet` 521 against 575 and `cbm/oopsla/github` 211 against 231), and
  four have the same number (`tax_preparer` 39, `hotel_chains/templated` 1, `cbm/generated/healthcare` 95 and `cbm/generated/warehouse` 138). The decision-only program is still the faster on `tags_n_roles` (231 against 281 ns) and
  `cbm/oopsla/tinytodo` (145 against 176 ns): it stops at the first satisfied
  policy of a phase, and does not write a result slot per policy.
- In the Lean VM, the full program is slower than the Cedar Lean spec on `large_context` and on four of the `guard_*` fixtures (`guard_flag_false`, `guard_flag_true`, `guard_middle`, `guard_three`), and the decision-only program on `large_context` and `guard_three`. On `guard_flag_false` the full program takes 20.1 k ns against 18.1 k ns for the spec, 11% more. On `tax_preparer` the full program is 3.6× faster than the Cedar Lean spec (11.7 k against 42.4 k), since the spec evaluates
  the 64 linked policies one by one. `large_context` is slow because each
  `ldvar_ context` erases the 41-field context into the arena again. The Lean VM also copies the
  entity record in `getatr` (`BYTECODE_DESIGN.md` §5.3), which the Rust VM does not, and does not use the
  attribute hints (`COMPILER_DESIGN.md` §4.3).
- Loading the policies: decoding and verifying the full artifact
  (`from_bytes`, without the load-time rewrites of `BYTECODE_DESIGN.md` §6.8) is 24.2× (`cbm/oopsla/github`) to 157.3× (`cbm/generated/duration_datetime`) faster than cedar-policy's parse of the policy text (`hotel_chains` 4.91 against 163 µs). cedar-policy's protobuf decode of the policies
  (`PolicySet::decode`) is 2.7× (`acl_scan`) to 10.9× (`abac_when`) faster than its parse, and 4.8× (`hotel_chains/templated`) to 21.8× (`cbm/generated/ip_complex`) slower than the artifact decode (`hotel_chains` 33.1 µs). Packing a request is slower than cedar-policy's
  `Request::new`, which with no schema only moves its arguments (0.12 to 0.15 µs): packing writes the context into bytes, from 0.20 µs to 4.35 µs for the 41-field context of `large_context`; an `UncheckedSession` repacks into the buffers of
  the previous request instead.
- Loading the entities from JSON: the VM's `UncheckedStore::from_json` is 2.2× (`acl_scan`) to 20.3× (`cbm/generated/deeply_nested`) faster than
  cedar-policy's `Entities::from_json_str`, and 3.1× (`acl_scan`) to 23.5× (`cbm/generated/deeply_nested`) faster than the VM's path through that parse (`large_hierarchy`: 9671 µs against 119.3 ms). That path is 1.11× (`saas_tenants`) to 1.40× (`acl_scan`) slower than
  cedar-policy's parse alone, since it adds the conversion and the store to
  it; the conversion reads extension values with the parsers of `cedar-common-kernel`. Parsing with the schema costs cedar-policy 0.99× (`guard_scope_in`) to 1.92× (`cbm/generated/deeply_nested`) the parse without it, and `Request::new` with the schema 0.43 µs (`cbm/generated/many_policies`) to 11.7 µs (`large_context`) instead of 0.12 to 0.15 µs.
- Loading the entities from protobuf: `UncheckedStore::from_protobuf` is 2.2× (`acl_scan`) to 9.7× (`large_hierarchy`) faster than
  cedar-policy's `Entities::decode`. Against `decode_unchecked`, which skips
  the transitive closure, the ratio of the two times is 0.94× (`acl_scan`) to 5.4× (`cbm/generated/duration_datetime`), so the VM's loader is slower only on `scope_eq` and `acl_scan`; on the three cases with one entity the two are close (`scope_eq` 0.53 against 0.52 µs, `acl_scan` 0.53 against 0.50 µs, `large_context` 0.51 against 0.52 µs), although
  the VM's loaders always compute the closure and build the index. The loader
  is the kernel's `proto::load_entities` (`BYTECODE_DESIGN.md` §6.4). It copies byte ranges with
  `extend_from_slice`, not a loop of `push`, and takes the input as a slice:
  a copy of the 135 KB of `cbm/oopsla/github` into a `Vec` would be a fresh
  allocation above the `mmap` threshold.
- Protobuf against JSON: the protobuf encoding is 2.1× (`cbm/oopsla/tinytodo`)
  to 5.5× (`scope_eq`, `acl_scan`, `large_context`) smaller. It saves more time for
  cedar-policy (up to 5.1×, `cbm/generated/deeply_nested`) than for the VM (at most 1.9×, `cbm/generated/duration_datetime`), whose JSON parser is close to its protobuf decoder: on `cbm/oopsla/tinytodo` they take 857 and 847 µs. There, most
  of the time is the packing of the task records, whose duplicates the packer removes (`mem::dedup_sum`, `BYTECODE_DESIGN.md` §6).
- Cold start (load the policies, the entities and one request, and authorize
  it; the sum of four measurements, each a loop over warm caches, not a process
  start) is faster on the VM in every
  case, with either encoding: 7.6× (`cbm/oopsla/gdrive`, `cbm/oopsla/github`) to 50.3× (`large_context`) from JSON, 4.0× (`cbm/oopsla/tinytodo`) to 50.4× (`large_context`) from protobuf. With the policies from
  protobuf too ("all protobuf"), cedar-policy is 4.0× (`cbm/oopsla/tinytodo`) to 16.4× (`large_context`) slower than the VM from protobuf;
  on the cases whose entities take most of the time
  (`cbm/oopsla/*`, `large_hierarchy`) it changes little. The schema parse is not part of it; it
  is an offline cost, larger than cedar-policy's validator on 34 of the 55 cases.
- `cedarc --full` is the Rust `cedarc` library, called in process (`cedarc::compile`: it converts, types and compiles the full program; the last column of the loading table). It takes 0.1 ms (`scope_eq`) to 65.7 ms (`large_context`: 100 policies with arithmetic over a 41-field context), median 0.6 ms. `doc_sharing` (406 policies) takes 32.0 ms and `k8s_authz` 9.5 ms; the `cbm/` cases take 0.3 ms (`cbm/generated/ip_simple`) to 1.0 ms (`cbm/generated/many_policies`). cedar-policy's validator takes at most 7.75 ms (`doc_sharing`). `tax_preparer`, a case with templates,
  takes 0.8 ms, with `hasValidLink`, the link checks and section 2 included. `cedarc relink` of one link on `tax_preparer` takes 7.56 ms as a process and 0.16 ms in process (§6.2).
- Percentiles of authorization: the p99 of the Rust full program is within
  2× of its p50 on 43 cases, and 2.04× (`iot_fleet`) to 5.3× (`tags_n_roles`: p50 180 ns, p99 960 ns) on the other 12. The calls cycle through the
  requests, so the percentiles mix requests that do different work. cedar-policy is above 2× only on `tags_n_roles` (3.5×). Below 100 ns
  the Rust percentiles are coarse: single calls are timed to about 10 ns.
- Percentiles of the cold start, timed end to end: p99 / p50 is 1.01 (`large_context`, cedar-policy, all protobuf) to 1.24 (`large_hierarchy`, cedar-policy, all protobuf) on every path and case. The faster
  cedar-policy path
  against the faster VM path is 3.7× (`abac_when`) to 16.3× (`large_context`) at the p50 and 3.8× (`cbm/oopsla/tinytodo`) to 15.4× (`large_context`) at the p99.
  The mean of the end-to-end runs is 1.00× (`large_hierarchy`) to 1.25× (`cbm/generated/healthcare`) the sum of the separate means for the VM
  from JSON, and 1.01× (`large_hierarchy`) to 1.23× (`cbm/tinytodo`) from protobuf. Each separate loop runs one step with only its own data in the caches, which the end-to-end run does not.
- The Lean times of `streaming_service` take one of two values from run to
  run, for the full program and for the spec. The bench writes the entities
  and the requests with cedar-policy's protobuf encoding, whose order changes
  between runs, and the Lean measurements depend on that order. This run gave 1694 and 7079 ns. The Rust
  times do not change.
- With validation (the table *With validation*; `bench-validated-cold-*.png`,
  `bench-validated-authz-*.png`): the cold start, timed end to end, is faster on
  cedarx in every case, 4.7× (`cbm/oopsla/tinytodo`) to 16.5× (`large_context`), median 8.4×. The `.cesc` decode is at most 17% of cedarx's cold start
  (`cbm/tinytodo`). Per request on a validated store, cedarx
  with the request check is 9.6× (`verified_access`) to 180.6× (`doc_sharing`) faster than cedar-policy with `Request::new` and the schema, median 19.6×. The
  request check makes packing and authorization 1.00× to 1.24× as long (the
  check, over the pack of the loading table plus the Rust full program of the
  authorization table), median 1.14×; the largest is `cbm/generated/api_gateway` (check 0.26 µs, packing and authorization 1065 ns). For cedar-policy,
  building the request with the schema costs 1.00× (`doc_sharing`) to 1.49× (`abac_when`)
  of the same without it. The store check is 5.7% (`scope_eq`, `acl_scan`) to 18.1% (`streaming_service`) of the time of `UncheckedStore::from_protobuf`, median 14.1%.
- The 22 `cbm/generated/*` cases (5 to 10 policies, `many_policies` 50; 256 to 3036 requests, generated as described under Cases, not cedar-benchmarking's own) are in the tables above. The Rust full program is 19.1× (`nested_attrs`) to 47.4× (`cloud_infra`) faster than cedar-policy, median 34.2×, and the decision-only program 1.3× (`cloud_infra`, `decimal_simple`, `deeply_nested`) to 9.8× (`many_policies`) faster than the full program, median 1.8×. In the Lean VM the full program is 1.2× (`nested_attrs`) to 12.9× (`ip_simple`) faster than the spec, median 4.0×, and slower than it on none. Cold start from JSON is 11.0× (`cloud_infra`) to 21.8× (`many_policies`) faster on the VM, and with validation 7.1× (`healthcare`) to 11.8× (`many_policies`).

### 6.1 Batched authorization

The tables above time one request at a time and the cold start loads for one
request. This section measures the case in between: the policies and the
entities are loaded once and N requests are authorized, N = 10, 100, 1000.
Only cedarx (Rust, the full program) and cedar-policy are compared, each loading
by its fastest path. cedarx loads with `UncheckedPolicySet::from_bytes_with` with `optimize: true`, which
rewrites the program at load (`BYTECODE_DESIGN.md` §6.8): the tables of §6, which
time single requests and the cold start, load with `from_bytes`, without them. The table is generated by `cedarx/scripts/bench_batch.py
--write-design` (the example `cedarx-integration/examples/batch.rs`), and its rows are in
`figures/batch-rows.json`. `cedarx/scripts/batch_chart.py` draws two charts from
those rows, each as PNG and PDF:

- `figures/bench-batch-ranked.png` and `figures/bench-batch-scaling.png`: (load + batch) / N,
  the time per request with the load spread over the batch, for N = 10, 100 and 1000, cedarx
  against cedar-policy at the same N, the ratio of the totals being the same ratio.

<!-- batch-table:begin -->
Measured 2026-12-12 on one AMD EPYC 9R14, one run, by `cedarx/scripts/bench_batch.py`
(0.3 s per measurement, the first N of the case's requests, cycling when
the case has fewer).

**Batched authorization**, µs (ms where marked) per batch: the policies and the
entities are loaded once, then N requests are authorized, each built from its four
parts and its whole response computed. *Load* is the fastest loader of each side:
cedar-policy, `PolicySet::from_str` or `PolicySet::decode` (protobuf), whichever is
faster for the case, and `Entities::decode_unchecked`; cedarx,
`UncheckedPolicySet::from_bytes_with` (the full artifact, with the load-time rewrites of
`BYTECODE_DESIGN.md` §6.8, which the batches run on) and `UncheckedStore::from_protobuf`.
*Total* is the load plus the batch.

| case | policies | entities | load: cedar | load: cedarx | total, 10: cedar | total, 10: cedarx | cedar / cedarx | total, 100: cedar | total, 100: cedarx | cedar / cedarx | total, 1000: cedar | total, 1000: cedarx | cedar / cedarx |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 1 | 1 | 3.10 | 0.86 | 15.6 | 1.83 | 8.5× | 127 | 10.4 | 12.2× | 1247 | 96.1 | 13.0× |
| `hierarchy_in` | 1 | 7 | 7.39 | 2.46 | 20.7 | 3.60 | 5.7× | 139 | 13.7 | 10.2× | 1327 | 114 | 11.6× |
| `abac_when` | 1 | 2 | 4.52 | 1.41 | 19.5 | 3.07 | 6.3× | 154 | 17.7 | 8.7× | 1493 | 164 | 9.1× |
| `acl_scan` | 20 | 1 | 42.4 | 3.26 | 117 | 4.46 | 26.3× | 789 | 15.1 | 52.3× | 7520 | 121 | 62.2× |
| `large_context` | 100 | 1 | 4064 | 363 | 15.8 ms | 897 | 17.6× | 121.6 ms | 5706 | 21.3× | 1179.4 ms | 53.4 ms | 22.1× |
| `large_hierarchy` | 100 | 6223 | 29.8 ms | 7496 | 31.9 ms | 7651 | 4.2× | 50.1 ms | 9048 | 5.5× | 232.3 ms | 23.0 ms | 10.1× |
| `bank_transfers` | 19 | 52 | 301 | 60.7 | 453 | 64.3 | 7.1× | 1857 | 96.3 | 19.3× | 15.9 ms | 467 | 34.1× |
| `clinical_records` | 14 | 49 | 278 | 55.0 | 387 | 58.4 | 6.6× | 1350 | 88.4 | 15.3× | 11.9 ms | 626 | 19.0× |
| `doc_sharing` | 406 | 101 | 1994 | 202 | 4748 | 217 | 21.8× | 29.7 ms | 368 | 80.8× | 282.7 ms | 2062 | 137.2× |
| `guard_flag_false` | 20 | 19 | 114 | 18.0 | 287 | 24.7 | 11.6× | 1829 | 84.8 | 21.6× | 17.3 ms | 700 | 24.7× |
| `guard_flag_true` | 20 | 19 | 131 | 22.0 | 373 | 37.6 | 9.9× | 2242 | 138 | 16.2× | 21.1 ms | 1169 | 18.1× |
| `guard_has_role` | 20 | 19 | 124 | 20.1 | 341 | 33.6 | 10.1× | 2291 | 157 | 14.6× | 20.8 ms | 1252 | 16.6× |
| `guard_ip_range` | 20 | 19 | 138 | 20.4 | 382 | 28.5 | 13.4× | 2577 | 102 | 25.2× | 24.5 ms | 849 | 28.9× |
| `guard_middle` | 20 | 19 | 138 | 22.5 | 322 | 29.5 | 10.9× | 1959 | 91.2 | 21.5× | 18.3 ms | 716 | 25.6× |
| `guard_or_reads` | 20 | 19 | 118 | 19.4 | 401 | 43.9 | 9.1× | 2708 | 233 | 11.6× | 25.7 ms | 2116 | 12.2× |
| `guard_scope_in` | 20 | 19 | 138 | 20.7 | 307 | 31.4 | 9.8× | 1754 | 118 | 14.9× | 16.0 ms | 974 | 16.4× |
| `guard_three` | 20 | 19 | 139 | 23.1 | 351 | 33.0 | 10.6× | 2202 | 117 | 18.9× | 20.7 ms | 960 | 21.6× |
| `hotel_chains` | 6 | 22 | 59.6 | 14.2 | 168 | 16.3 | 10.3× | 1165 | 38.0 | 30.7× | 11.4 ms | 292 | 39.1× |
| `hotel_chains/templated` | 384 | 22 | 706 | 156 | 3468 | 166 | 21.0× | 28.7 ms | 258 | 111.0× | 280.2 ms | 1235 | 226.9× |
| `iot_fleet` | 23 | 53 | 276 | 57.1 | 430 | 60.9 | 7.1× | 1765 | 92.9 | 19.0× | 14.8 ms | 407 | 36.4× |
| `k8s_authz` | 24 | 62 | 294 | 50.4 | 499 | 56.3 | 8.9× | 2287 | 106 | 21.5× | 19.7 ms | 671 | 29.4× |
| `ops` | 37 | 15 | 308 | 47.8 | 674 | 49.4 | 13.7× | 4422 | 106 | 41.9× | 54.0 ms | 2143 | 25.2× |
| `saas_tenants` | 20 | 67 | 314 | 66.3 | 483 | 72.6 | 6.6× | 2074 | 134 | 15.5× | 18.0 ms | 797 | 22.6× |
| `sales_orgs` | 10 | 24 | 76.4 | 18.9 | 170 | 21.0 | 8.1× | 1016 | 39.6 | 25.7× | 9504 | 231 | 41.1× |
| `sales_orgs/templated` | 390 | 24 | 763 | 173 | 3390 | 179 | 19.0× | 26.9 ms | 228 | 117.8× | 261.9 ms | 721 | 363.2× |
| `streaming_service` | 6 | 12 | 53.3 | 10.6 | 93.5 | 12.3 | 7.6× | 464 | 33.6 | 13.8× | 5761 | 328 | 17.6× |
| `tags_n_roles` | 2 | 10 | 65.9 | 14.3 | 108 | 17.9 | 6.1× | 460 | 47.6 | 9.6× | 3992 | 349 | 11.5× |
| `tax_preparer` | 66 | 6 | 158 | 34.3 | 619 | 41.1 | 15.0× | 4721 | 91.1 | 51.8× | 45.7 ms | 589 | 77.5× |
| `verified_access` | 17 | 13 | 135 | 15.8 | 321 | 33.7 | 9.5× | 2008 | 207 | 9.7× | 17.7 ms | 1885 | 9.4× |
| `cbm/tinytodo` | 4 | 9 | 18.6 | 3.10 | 62.5 | 4.40 | 14.2× | 458 | 15.9 | 28.9× | 4413 | 132 | 33.4× |
| `cbm/oopsla/tinytodo` | 4 | 160 | 2761 | 856 | 2807 | 857 | 3.3× | 3220 | 870 | 3.7× | 7747 | 1106 | 7.0× |
| `cbm/oopsla/gdrive` | 5 | 305 | 1953 | 726 | 1995 | 727 | 2.7× | 2379 | 743 | 3.2× | 6223 | 929 | 6.7× |
| `cbm/oopsla/github` | 8 | 605 | 1847 | 713 | 1923 | 715 | 2.7× | 2613 | 737 | 3.5× | 9555 | 1020 | 9.4× |
| `cbm/generated/access_control` | 7 | 47 | 147 | 29.1 | 221 | 33.1 | 6.7× | 887 | 70.3 | 12.6× | 7336 | 381 | 19.2× |
| `cbm/generated/api_gateway` | 7 | 46 | 148 | 30.1 | 223 | 36.0 | 6.2× | 894 | 89.4 | 10.0× | 7618 | 661 | 11.5× |
| `cbm/generated/cdn_edge` | 6 | 62 | 282 | 50.7 | 355 | 54.1 | 6.6× | 1005 | 85.1 | 11.8× | 6590 | 345 | 19.1× |
| `cbm/generated/cicd` | 8 | 63 | 328 | 61.2 | 394 | 63.8 | 6.2× | 984 | 87.7 | 11.2× | 7495 | 383 | 19.6× |
| `cbm/generated/cloud_infra` | 7 | 108 | 362 | 80.0 | 428 | 82.8 | 5.2× | 1011 | 108 | 9.4× | 6296 | 331 | 19.0× |
| `cbm/generated/data_platform` | 10 | 63 | 419 | 85.8 | 498 | 89.1 | 5.6× | 1208 | 119 | 10.1× | 8423 | 435 | 19.4× |
| `cbm/generated/database_acl` | 10 | 64 | 324 | 64.7 | 398 | 67.8 | 5.9× | 1068 | 95.7 | 11.2× | 7779 | 399 | 19.5× |
| `cbm/generated/decimal_simple` | 5 | 47 | 77.4 | 17.5 | 128 | 20.1 | 6.4× | 582 | 43.9 | 13.3× | 4975 | 241 | 20.7× |
| `cbm/generated/deeply_nested` | 8 | 60 | 619 | 118 | 695 | 123 | 5.6× | 1368 | 168 | 8.1× | 8143 | 651 | 12.5× |
| `cbm/generated/duration_datetime` | 6 | 47 | 140 | 25.1 | 195 | 28.3 | 6.9× | 705 | 60.4 | 11.7× | 6189 | 331 | 18.7× |
| `cbm/generated/financial` | 9 | 63 | 229 | 46.9 | 299 | 49.2 | 6.1× | 928 | 69.3 | 13.4× | 7074 | 297 | 23.8× |
| `cbm/generated/gaming` | 8 | 63 | 255 | 49.7 | 318 | 52.0 | 6.1× | 887 | 72.1 | 12.3× | 7111 | 347 | 20.5× |
| `cbm/generated/healthcare` | 9 | 83 | 506 | 122 | 584 | 126 | 4.6× | 1281 | 157 | 8.1× | 8331 | 478 | 17.4× |
| `cbm/generated/iot_platform` | 8 | 63 | 301 | 65.2 | 362 | 67.6 | 5.4× | 914 | 89.5 | 10.2× | 7341 | 363 | 20.2× |
| `cbm/generated/ip_complex` | 8 | 62 | 194 | 41.3 | 285 | 45.3 | 6.3× | 1105 | 81.2 | 13.6× | 7768 | 334 | 23.3× |
| `cbm/generated/ip_simple` | 5 | 46 | 71.4 | 16.2 | 133 | 18.6 | 7.1× | 683 | 40.2 | 17.0× | 6195 | 258 | 24.1× |
| `cbm/generated/k8s_policies` | 10 | 80 | 490 | 94.4 | 576 | 99.5 | 5.8× | 1344 | 145 | 9.3× | 8896 | 585 | 15.2× |
| `cbm/generated/many_policies` | 50 | 46 | 207 | 25.1 | 660 | 45.5 | 14.5× | 4716 | 222 | 21.3× | 45.3 ms | 1975 | 22.9× |
| `cbm/generated/nested_attrs` | 6 | 62 | 339 | 73.1 | 383 | 76.2 | 5.0× | 772 | 105 | 7.3× | 5908 | 577 | 10.2× |
| `cbm/generated/rbac_deep` | 8 | 64 | 136 | 34.1 | 191 | 36.1 | 5.3× | 707 | 55.1 | 12.8× | 6064 | 297 | 20.4× |
| `cbm/generated/trading` | 8 | 80 | 378 | 72.3 | 437 | 74.7 | 5.9× | 973 | 95.8 | 10.2× | 6401 | 329 | 19.4× |
| `cbm/generated/warehouse` | 10 | 63 | 378 | 74.3 | 445 | 76.5 | 5.8× | 1052 | 96.4 | 10.9× | 8847 | 439 | 20.2× |

**The batch alone**, ns per request (the batch time without the load, divided by
N), and cedar-policy's time over cedarx's. The load is also split: cedar-policy's
policies come from protobuf where marked (`pb`) and from text otherwise.

| case | cedar, 10 | cedarx, 10 | cedar / cedarx | cedar, 100 | cedarx, 100 | cedar / cedarx | cedar, 1000 | cedarx, 1000 | cedar / cedarx | policies, cedar | entities, cedar | artifact, cedarx | entities, cedarx |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 1,253 | 97 | 12.9× | 1,242 | 95 | 13.0× | 1,244 | 95 | 13.1× | 2.58 pb | 0.52 | 0.31 | 0.55 |
| `hierarchy_in` | 1,328 | 114 | 11.6× | 1,320 | 112 | 11.8× | 1,320 | 112 | 11.8× | 2.56 pb | 4.83 | 0.29 | 2.17 |
| `abac_when` | 1,496 | 166 | 9.0× | 1,491 | 163 | 9.2× | 1,488 | 162 | 9.2× | 3.25 pb | 1.27 | 0.52 | 0.89 |
| `acl_scan` | 7,475 | 120 | 62.4× | 7,462 | 118 | 63.2× | 7,478 | 118 | 63.5× | 41.8 pb | 0.54 | 2.72 | 0.54 |
| `large_context` | 1,175,626 | 53,412 | 22.0× | 1,175,487 | 53,433 | 22.0× | 1,175,305 | 53,024 | 22.2× | 4064 pb | 0.52 | 362 | 0.55 |
| `large_hierarchy` | 202,869 | 15,473 | 13.1× | 202,551 | 15,517 | 13.1× | 202,460 | 15,534 | 13.0× | 686 pb | 29.1 ms | 67.0 | 7429 |
| `bank_transfers` | 15,252 | 362 | 42.1× | 15,562 | 357 | 43.6× | 15,586 | 406 | 38.4× | 111 pb | 190 | 11.3 | 49.3 |
| `clinical_records` | 10,989 | 339 | 32.4× | 10,724 | 334 | 32.1× | 11,589 | 571 | 20.3× | 71.3 pb | 206 | 6.97 | 48.1 |
| `doc_sharing` | 275,338 | 1,496 | 184.1× | 277,338 | 1,654 | 167.6× | 280,754 | 1,859 | 151.0× | 1676 pb | 318 | 125 | 77.8 |
| `guard_flag_false` | 17,317 | 671 | 25.8× | 17,149 | 668 | 25.7× | 17,159 | 682 | 25.2× | 78.6 pb | 35.4 | 7.11 | 10.9 |
| `guard_flag_true` | 24,195 | 1,559 | 15.5× | 21,103 | 1,164 | 18.1× | 20,964 | 1,147 | 18.3× | 95.6 pb | 35.8 | 10.8 | 11.2 |
| `guard_has_role` | 21,737 | 1,360 | 16.0× | 21,669 | 1,372 | 15.8× | 20,656 | 1,232 | 16.8× | 88.2 pb | 35.6 | 9.06 | 11.0 |
| `guard_ip_range` | 24,361 | 814 | 29.9× | 24,388 | 817 | 29.9× | 24,411 | 829 | 29.5× | 103 pb | 35.5 | 9.39 | 11.0 |
| `guard_middle` | 18,362 | 700 | 26.2× | 18,202 | 687 | 26.5× | 18,171 | 694 | 26.2× | 103 pb | 35.7 | 11.5 | 11.0 |
| `guard_or_reads` | 28,272 | 2,445 | 11.6× | 25,900 | 2,133 | 12.1× | 25,632 | 2,096 | 12.2× | 82.2 pb | 35.7 | 8.53 | 10.9 |
| `guard_scope_in` | 16,931 | 1,066 | 15.9× | 16,166 | 971 | 16.7× | 15,833 | 953 | 16.6× | 102 pb | 35.6 | 9.83 | 10.9 |
| `guard_three` | 21,189 | 990 | 21.4× | 20,636 | 934 | 22.1× | 20,597 | 937 | 22.0× | 104 pb | 35.3 | 12.1 | 11.0 |
| `hotel_chains` | 10,849 | 212 | 51.3× | 11,054 | 238 | 46.4× | 11,369 | 278 | 40.9× | 33.6 pb | 26.0 | 6.12 | 8.06 |
| `hotel_chains/templated` | 276,214 | 967 | 285.7× | 279,637 | 1,023 | 273.3× | 279,465 | 1,079 | 259.0× | 691 pb | 14.5 | 151 | 5.07 |
| `iot_fleet` | 15,336 | 382 | 40.2× | 14,891 | 359 | 41.5× | 14,540 | 350 | 41.6× | 124 pb | 152 | 14.7 | 42.4 |
| `k8s_authz` | 20,518 | 584 | 35.1× | 19,930 | 559 | 35.6× | 19,456 | 621 | 31.3× | 177 pb | 117 | 19.1 | 31.3 |
| `ops` | 36,597 | 160 | 228.2× | 41,136 | 578 | 71.2× | 53,725 | 2,096 | 25.6× | 212 pb | 96.0 | 27.2 | 20.6 |
| `saas_tenants` | 16,829 | 625 | 26.9× | 17,594 | 673 | 26.1× | 17,728 | 731 | 24.3× | 85.9 pb | 229 | 7.18 | 59.2 |
| `sales_orgs` | 9,309 | 209 | 44.6× | 9,395 | 207 | 45.3× | 9,427 | 213 | 44.3× | 49.1 pb | 27.3 | 8.87 | 9.99 |
| `sales_orgs/templated` | 262,624 | 536 | 489.6× | 261,313 | 550 | 475.4× | 261,133 | 548 | 476.8× | 738 pb | 25.4 | 164 | 9.49 |
| `streaming_service` | 4,016 | 169 | 23.7× | 4,109 | 230 | 17.9× | 5,708 | 318 | 18.0× | 35.1 pb | 18.2 | 4.84 | 5.72 |
| `tags_n_roles` | 4,258 | 366 | 11.6× | 3,938 | 334 | 11.8× | 3,926 | 334 | 11.7× | 44.7 pb | 21.2 | 7.63 | 6.64 |
| `tax_preparer` | 46,119 | 684 | 67.4× | 45,634 | 568 | 80.4× | 45,549 | 555 | 82.1× | 145 pb | 12.3 | 29.8 | 4.50 |
| `verified_access` | 18,625 | 1,788 | 10.4× | 18,736 | 1,910 | 9.8× | 17,523 | 1,869 | 9.4× | 123 pb | 11.8 | 12.2 | 3.68 |
| `cbm/tinytodo` | 4,386 | 130 | 33.8× | 4,396 | 128 | 34.4× | 4,394 | 129 | 34.1× | 14.0 pb | 4.64 | 1.23 | 1.87 |
| `cbm/oopsla/tinytodo` | 4,583 | 141 | 32.4× | 4,583 | 140 | 32.7× | 4,986 | 250 | 20.0× | 13.8 pb | 2748 | 1.23 | 855 |
| `cbm/oopsla/gdrive` | 4,258 | 165 | 25.8× | 4,266 | 171 | 24.9× | 4,270 | 203 | 21.0× | 15.8 pb | 1937 | 1.72 | 724 |
| `cbm/oopsla/github` | 7,613 | 237 | 32.1× | 7,661 | 240 | 31.9× | 7,708 | 307 | 25.1× | 25.1 pb | 1822 | 5.41 | 708 |
| `cbm/generated/access_control` | 7,427 | 402 | 18.5× | 7,400 | 412 | 18.0× | 7,190 | 352 | 20.4× | 23.9 pb | 123 | 1.84 | 27.3 |
| `cbm/generated/api_gateway` | 7,465 | 588 | 12.7× | 7,461 | 593 | 12.6× | 7,469 | 631 | 11.8× | 25.6 pb | 123 | 1.86 | 28.2 |
| `cbm/generated/cdn_edge` | 7,280 | 345 | 21.1× | 7,229 | 344 | 21.0× | 6,308 | 294 | 21.5× | 22.2 pb | 260 | 1.38 | 49.3 |
| `cbm/generated/cicd` | 6,565 | 268 | 24.5× | 6,562 | 265 | 24.7× | 7,167 | 322 | 22.3× | 32.1 pb | 296 | 2.23 | 58.9 |
| `cbm/generated/cloud_infra` | 6,657 | 288 | 23.1× | 6,491 | 280 | 23.2× | 5,934 | 252 | 23.6× | 28.0 pb | 334 | 1.66 | 78.3 |
| `cbm/generated/data_platform` | 7,901 | 332 | 23.8× | 7,888 | 334 | 23.6× | 8,004 | 349 | 22.9× | 37.1 pb | 382 | 2.79 | 83.0 |
| `cbm/generated/database_acl` | 7,421 | 309 | 24.0× | 7,436 | 310 | 24.0× | 7,455 | 335 | 22.3× | 36.2 pb | 288 | 3.03 | 61.7 |
| `cbm/generated/decimal_simple` | 5,088 | 267 | 19.1× | 5,048 | 264 | 19.1× | 4,897 | 223 | 22.0× | 17.6 pb | 59.8 | 1.21 | 16.3 |
| `cbm/generated/deeply_nested` | 7,589 | 509 | 14.9× | 7,486 | 501 | 14.9× | 7,524 | 533 | 14.1× | 34.6 pb | 584 | 2.73 | 115 |
| `cbm/generated/duration_datetime` | 5,424 | 330 | 16.5× | 5,646 | 354 | 16.0× | 6,048 | 306 | 19.7× | 20.8 pb | 120 | 1.73 | 23.3 |
| `cbm/generated/financial` | 6,985 | 227 | 30.8× | 6,987 | 224 | 31.2× | 6,845 | 250 | 27.4× | 33.0 pb | 196 | 2.14 | 44.8 |
| `cbm/generated/gaming` | 6,321 | 226 | 28.0× | 6,324 | 224 | 28.2× | 6,856 | 298 | 23.0× | 31.2 pb | 224 | 2.42 | 47.3 |
| `cbm/generated/healthcare` | 7,761 | 353 | 22.0× | 7,744 | 350 | 22.1× | 7,825 | 356 | 22.0× | 30.5 pb | 476 | 2.45 | 120 |
| `cbm/generated/iot_platform` | 6,128 | 244 | 25.1× | 6,129 | 243 | 25.2× | 7,040 | 298 | 23.6× | 29.7 pb | 272 | 1.83 | 63.4 |
| `cbm/generated/ip_complex` | 9,113 | 401 | 22.7× | 9,113 | 399 | 22.8× | 7,574 | 293 | 25.9× | 33.1 pb | 161 | 2.00 | 39.3 |
| `cbm/generated/ip_simple` | 6,123 | 240 | 25.5× | 6,114 | 240 | 25.5× | 6,123 | 241 | 25.4× | 18.7 pb | 52.8 | 1.14 | 15.1 |
| `cbm/generated/k8s_policies` | 8,541 | 501 | 17.1× | 8,537 | 503 | 17.0× | 8,405 | 490 | 17.1× | 42.1 pb | 448 | 2.74 | 91.7 |
| `cbm/generated/many_policies` | 45,278 | 2,036 | 22.2× | 45,087 | 1,965 | 22.9× | 45,098 | 1,950 | 23.1× | 165 pb | 42.0 | 12.5 | 12.7 |
| `cbm/generated/nested_attrs` | 4,362 | 316 | 13.8× | 4,333 | 320 | 13.5× | 5,569 | 504 | 11.1× | 24.1 pb | 315 | 2.51 | 70.6 |
| `cbm/generated/rbac_deep` | 5,548 | 200 | 27.7× | 5,717 | 210 | 27.3× | 5,928 | 263 | 22.5× | 25.2 pb | 110 | 2.24 | 31.9 |
| `cbm/generated/trading` | 5,961 | 234 | 25.4× | 5,950 | 235 | 25.4× | 6,024 | 257 | 23.5× | 32.1 pb | 346 | 2.25 | 70.1 |
| `cbm/generated/warehouse` | 6,751 | 225 | 30.0× | 6,744 | 221 | 30.5× | 8,469 | 364 | 23.2× | 38.1 pb | 340 | 3.66 | 70.6 |
<!-- batch-table:end -->

Observations on the batch tables (55 cases; the first 10, 100 or 1000 requests, so
the per-request means differ between N where the first requests are cheaper or
dearer than the rest, as in `ops`):

- Load plus batch, cedar-policy over cedarx: median 6.7× at N = 10, 13.3× at 100 and 19.6× at 1000. The minimum is `cbm/oopsla/gdrive` at all three (2.7×, 3.2× and 6.7×; `cbm/oopsla/github` is also 2.7× at N = 10), where the entity load dominates both sides (`gdrive`: a load of 1953 µs for cedar-policy, 726 µs for cedarx). The maximum is `acl_scan` at N = 10 (26.3×) and `sales_orgs/templated` at 100 and 1000 (117.8× and 363.2×).
- The batch alone, without the load: 9.0× (`abac_when`) to 489.6× (`sales_orgs/templated`) at N = 10, and 9.2× (`abac_when`) to 476.8× (`sales_orgs/templated`) at 1000; median 24.5× and 22.5×. This
  is the per-request ratio of the first table, on programs with the load-time
  rewrites (which the first table does not have), plus the cost of building the
  request, which is a clone of its four parts and a `Request::new` for
  cedar-policy and a repack into a reused buffer for cedarx. `sales_orgs/templated`, `hotel_chains/templated` and `doc_sharing` have the three largest ratios at N = 1000 (476.8×, 259.0× and 151.0×) and at N = 100 (475.4×, 273.3× and 167.6×, with `tax_preparer` at 80.4×); at N = 10 `sales_orgs/templated` (489.6×), `hotel_chains/templated` (285.7×), `ops` (228.2×) and `doc_sharing` (184.1×) are the four largest. `tax_preparer` is 67.4× at N = 10 and 82.1× at N = 1000 with its 64 links.
- The load is a larger share of cedarx's time than of cedar-policy's. At N = 10
  it is a median 91% of cedarx's total and 61% of cedar-policy's; at 1000, 8.2% and 1.7%. The load is 2.6× (`cbm/oopsla/github`) to 13.0× (`acl_scan`)
  faster on cedarx, median 5.0×; cedarx's load includes `fuse_program`
  (`from_bytes_with` with `optimize: true`, `BYTECODE_DESIGN.md` §6.8), on the template blocks
  too. On the large entity sets (`large_hierarchy`,
  `cbm/oopsla/*`) the entities are most of cedarx's load, so the ratio of
  the totals at N = 10 is set by the entity loads, and approaches the
  per-request ratio as N grows.
- cedar-policy's fastest policy load is the protobuf decode on all 55 cases,
  and its fastest entity load `decode_unchecked`, which trusts the ancestors the
  file lists. The checked `decode` and the JSON parse are slower
  (`Loading entities` above), so this setting favours cedar-policy.
- The batches run on `from_bytes_with` with `optimize: true`, whose rewrites
  (`BYTECODE_DESIGN.md` §6.8) add load time and save time per request. The table gives the sum;
  `BYTECODE_DESIGN.md` §6.8 gives the break-even.

### 6.2 Relinking

This section measures a change of the links (§9.2) on the three bench cases
with templates (`hotel_chains/templated`, `sales_orgs/templated`, `tax_preparer`), the full kind. The base is the case's set with the links of
`fixture::with_links` (the links column), compiled by `cedarc --full` (the library, `cedarc::compile`). Each row
adds N = 1, 10 or 100 links (links of the base under fresh ids, cycling
through them when there are fewer than N) or removes the first 10, and
measures:

- `cedarc relink` on the base artifact, as a process (`cedarx_integration::cli::relink_bytes`),
  against `cedarc --full` of the changed set (`cli::compile_bytes`), each the
  mean of 5 runs. `cedarc` is the Rust `cedarc` (`cedarc/`). Both include the
  start of the process, writing and reading the files, and the protobuf parse
  of the input.
- The same two in one process, `cedarc/examples/relink_bench.rs`:
  `cedarc::relink` against `cedarc::compile_artifact` on the converted input
  (the conversion not timed), which checks that their outputs are equal (input
  hash aside). The Lean `compileRelink` and `compileArtifactH` are timed by
  `cedarc-relink-bench` (`Cli/RelinkBench.lean`); the table does not use it.
- `UncheckedPolicySet::<Full>::from_bytes` of the relinked artifact, with and without
  section 2 (removed from the bytes). The loader copies every non-critical
  section into `Metadata::sections`, so the difference is the load cost of
  section 2 (§9.2).
- cedar-policy: N calls of `PolicySet::link` (or 10 of `unlink`) on a clone of
  the base set, the clone not timed. This is a change of an in-memory set,
  which a cedarx artifact is not; it is listed as the cost of the same change
  for a cedar-policy user.

The table is generated by `cedarx/scripts/bench_relink.py --write-design` (the
example `cedarx-integration/examples/relink.rs`, after `cargo build --release --bin cedarc
--example relink_bench` in `cedarc/`), and its rows are in `figures/relink-rows.json`.

<!-- relink-table:begin -->
Measured 2026-12-12 on one AMD EPYC 9R14, one run, by `cedarx/scripts/bench_relink.py`.
The base is the case's set with its links, compiled by `cedarc --full`; each row
adds N links or removes 10, by `cedarc relink` and by a full `cedarc --full` of
the changed set (both as a process, mean of 5 runs), and in one process
(the Rust `cedarc`'s `cedarc::relink` and `cedarc::compile_artifact`, by
`cedarc/examples/relink_bench.rs`). The loads are
`UncheckedPolicySet::<Full>::from_bytes` of the relinked artifact, with and without
section 2; cedar-policy is N calls of `PolicySet::link` (or `unlink`) on a
clone of the base set.

| case | links | change | cedarc relink (ms) | relink in process (ms) | cedarc --full (ms) | compile in process (ms) | from_bytes (µs) | from_bytes without section 2 (µs) | cedar-policy link/unlink (µs) |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `hotel_chains/templated` | 384 | add 1 | 8.60 | 0.51 | 10.8 | 1.44 | 145 | 145 | 1.22 |
| `hotel_chains/templated` | 384 | add 10 | 8.49 | 0.53 | 10.8 | 1.47 | 150 | 150 | 8.09 |
| `hotel_chains/templated` | 384 | add 100 | 8.86 | 0.68 | 11.2 | 1.55 | 184 | 185 | 103 |
| `hotel_chains/templated` | 384 | remove 10 | 8.85 | 0.59 | 10.6 | 1.52 | 144 | 145 | 3.78 |
| `sales_orgs/templated` | 384 | add 1 | 9.86 | 0.59 | 12.0 | 2.04 | 155 | 154 | 1.25 |
| `sales_orgs/templated` | 384 | add 10 | 8.75 | 0.61 | 11.9 | 2.05 | 161 | 162 | 8.32 |
| `sales_orgs/templated` | 384 | add 100 | 9.15 | 0.77 | 12.4 | 2.16 | 192 | 194 | 102 |
| `sales_orgs/templated` | 384 | remove 10 | 8.88 | 0.59 | 11.9 | 2.01 | 152 | 153 | 3.69 |
| `tax_preparer` | 64 | add 1 | 7.56 | 0.16 | 7.79 | 0.20 | 28.3 | 28.0 | 0.94 |
| `tax_preparer` | 64 | add 10 | 7.66 | 0.17 | 7.83 | 0.20 | 32.2 | 32.1 | 7.66 |
| `tax_preparer` | 64 | add 100 | 8.14 | 0.38 | 8.54 | 0.36 | 70.8 | 70.0 | 80.3 |
| `tax_preparer` | 64 | remove 10 | 7.54 | 0.14 | 7.57 | 0.16 | 23.8 | 23.7 | 2.87 |
<!-- relink-table:end -->

Observations:

- Relink against recompile, as processes: `cedarc relink` takes 7.54 ms (`tax_preparer`, remove 10) to 9.86 ms (`sales_orgs/templated`, add 1), and `cedarc --full` of the changed set 7.57 ms (`tax_preparer`, remove 10) to 12.4 ms (`sales_orgs/templated`, add 100). The relink is faster on all twelve rows, by 0.03 ms (`tax_preparer`, remove 10) to 3.25 ms (`sales_orgs/templated`, add 100). On `tax_preparer` the difference is 0.03 to 0.40 ms, and on the two cases with 384 links 1.75 to 3.25 ms.
- In process, `cedarc::relink` takes 0.14 ms (`tax_preparer`, remove 10) to 0.77 ms
  (`sales_orgs/templated`, add 100), so most of the time of `cedarc relink` is the
  start of the process and the files (on `tax_preparer`, remove 10, 0.14 of 7.54 ms). Against `cedarc::compile_artifact` in process, the relink is 1.14× (`tax_preparer`, remove 10) to 3.46× (`sales_orgs/templated`, add 1) faster
  on eleven rows, and 0.95× on `tax_preparer`, add 100 (0.38 against 0.36 ms), where
  compiling the policies is cheap. A relink decodes the artifact, section 2 and
  the `.cesc` and writes every row again. Adding 100 links instead of 1 adds 0.17 ms (`hotel_chains/templated`) to 0.22 ms (`tax_preparer`)
  to the relink in process.
- The load cost of section 2: `from_bytes` with and without it differ by at most 2 µs, in 23.7 to 194 µs, with no consistent sign (28.3 against 28.0 µs on `tax_preparer`, add 1; 192 against 194 µs on `sales_orgs/templated`, add 100). The sizes of the artifacts with
  and without section 2 are `bytes` and `bytes_nosec2` in
  `figures/relink-rows.json`; the loader copies section 2 once into
  `Metadata::sections`.
- cedar-policy changes an in-memory set: one `PolicySet::link` takes 0.94 µs (`tax_preparer`) to 1.25 µs (`sales_orgs/templated`), 100 take 80.3 to 103 µs, and 10 `unlink` 2.87 to 3.78 µs. An in-process relink of one link takes 170 (`tax_preparer`) to 470 (`sales_orgs/templated`) times as long, and `cedarc relink` of one link as a process 7000 to 8000 times as long. A
  cedarx set is loaded from an artifact and is not changed afterwards, so a change of
  links is a relink that writes a new artifact, which fits changes measured in
  milliseconds.

### 6.3 Memory

The tables are generated: `cedarx/scripts/memory_table.py --write-design`
runs
`cargo run --release --example memory` in `cedarx-integration/` on the 55 cases of §6,
with the same requests, replaces the tables between the `memory-table` markers
and writes the rows to `figures/memory-rows.json`;
`cedarx/scripts/memory_chart.py` draws `figures/bench-memory-ranked.png` and
`figures/bench-memory-scaling.png` (and the `.pdf`s) from that file. Only cedarx (the Rust VM) is measured, and only the default
load path, `UncheckedPolicySet::from_bytes`, not the load-time rewrites of §6.1.

- **Method.** The example has a counting global allocator over `System`, which
  keeps the live heap bytes, their high-water mark, and the number and the
  bytes of the allocations (`alloc`, `alloc_zeroed`, `realloc`; a `realloc` is
  one allocation of its new size). It is the allocator of the `memory` example
  only: the timing bench (`examples/bench.rs`) is another binary and runs on
  `System` with no counting. The *live heap* of a load is the live bytes after
  the load, the loaded structure alive, less the live bytes before it. The
  inputs (the text, the artifact, the JSON or protobuf bytes) are in memory
  before the measurement starts, so they are not counted; their sizes are in
  the rows (`*_bytes`) and the size of the artifacts is in
  `figures/bench-size-ranked.png`. The *high-water mark* of a load is the largest
  live heap during it, above the live bytes before it: it adds what the load
  allocates and frees, such as a parser's temporary structures. Each load is run
  once before the measured one, so that statics initialized on first use are not
  counted.
- **Authorization** is measured in two passes over the case's requests, on the
  loaded policies and store, the requests packed beforehand as in the
  per-request table of §6. The first pass starts from the loaded state and
  creates the per-thread state (a `Vm`, a reused `Response`, an `UncheckedSession`, or
  cedar-policy's `Authorizer`); its high-water mark above the loaded state is
  the *peak*. The second pass is the steady state, over which the allocations
  and the allocated bytes per request are counted.
- **Validation.** `cedarx-integration/examples/validate_memory.rs` (run by `memory_table.py` after the
  `memory` example) measures the heap of checking the policies against the schema, with the same
  counting allocator on both sides in one process. cedar-policy: the live bytes of
  `Validator::new` and the high-water mark of `Validator::validate` in strict mode (the mode of
  cedar-benchmarking). cedarc: the high-water mark of `compile_artifact` for the full program
  (`cedarc` validates, types and compiles the policies in one pass, so this includes work that
  `validate` does not do) and of `decode_pb` and `from_ast` before it, which build cedar-policy's
  schema and policy set from the protobuf and convert them. cedar-benchmarking itself measures time only.
- **Checks.** The example first allocates a 1 MiB `Vec` and an 8000-byte `Box`
  and checks that the counters see exactly these two allocations, their bytes
  and the high-water mark, then a shrinking `realloc`, then that the live heap is
  back to its start after the drop; it stops if not. After every measurement it
  drops what it built and records the difference between the live heap and its
  value before the measurement (`residual` in the rows); `memory_table.py`
  refuses rows where it is not 0, and it is 0 on every case. Before measuring
  authorization, it checks that cedarx's full and decision programs give
  cedar-policy's decision on every request. The live heap of cedarx's store, and of the validated
  cedarx set that holds it, differs between runs: cedar-policy writes the JSON
  and the protobuf of the entities in an order that changes between runs (as
  noted for the Lean times in §6), and the store's layout depends on that
  order. The tables are one run of the 55 cases.
- **RSS** is not reported. The change of `VmRSS` (`/proc/self/status`) across a
  load, after `malloc_trim(0)`, is in the rows (`*_rss_kb`): it is a whole
  number of 4 KB pages, zero on many of the small loads, and on the large loads
  it follows neither the live heap nor the high-water mark closely, since the
  allocator reuses pages that earlier loads freed.

<!-- memory-table:begin -->
Measured 2026-12-12 on one AMD EPYC 9R14, one run, by `cedarx/scripts/memory_table.py` (at most 10000 requests per case). Sizes in bytes, KB and MB of 1000 bytes.

**Live heap after loading**: the live bytes of the loaded structure, the input bytes not counted. Policies: cedar-policy's `PolicySet` from the text (`from_str`) and from protobuf (`decode`), cedarx's `UncheckedPolicySet::from_bytes` on the full and the decision artifact. Entities, with no schema: cedar-policy's `Entities` from JSON (`from_json_str`) and protobuf (`decode`), cedarx's `UncheckedStore` (`UncheckedStore::from_json` and `UncheckedStore::from_protobuf` leave the same live bytes on every case). The schema: cedar-policy's `Schema` from protobuf (`decode`) and cedarx's `CompiledSchema::from_bytes` on the `.cesc`. *With validation*: cedar-policy's `Schema` (`decode`), `PolicySet` (`decode`) and `Entities` validated with the schema (`decode_unchecked`, then `from_entities`), against cedarx's `PolicySet::from_bytes` (full artifact and `.cesc`) and the checked store (`UncheckedStore::from_protobuf`, then `PolicySet::check_store`). For reference, the size of the full artifact and the number of instructions of its program, which cedarx holds as one `Op` of 40 bytes and one `u32` stack height each.

| case | policies | full artifact | instructions (full) | text (cedar) | protobuf (cedar) | full (cedarx) | decision (cedarx) | text / full | entities | JSON (cedar) | protobuf (cedar) | store (cedarx) | protobuf / store | schema (cedar) | compiled schema (cedarx) | validated (cedar) | validated (cedarx) | cedar / cedarx, validated |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 1 | 142 B | 5 | 2.73 KB | 2.57 KB | 342 B | 474 B | 8.0× | 1 | 876 B | 852 B | 67 B | 12.7× | 4.99 KB | 1.07 KB | 8.13 KB | 1.63 KB | 5.0× |
| `hierarchy_in` | 1 | 144 B | 5 | 2.74 KB | 2.57 KB | 344 B | 476 B | 8.0× | 7 | 4.76 KB | 4.47 KB | 536 B | 8.3× | 5.38 KB | 1.12 KB | 13.2 KB | 2.15 KB | 6.1× |
| `abac_when` | 1 | 194 B | 18 | 3.86 KB | 3.66 KB | 904 B | 948 B | 4.3× | 2 | 2.91 KB | 2.86 KB | 157 B | 18.2× | 6.11 KB | 1.46 KB | 12.3 KB | 2.67 KB | 4.6× |
| `acl_scan` | 20 | 1.2 KB | 101 | 31.9 KB | 29.8 KB | 5.87 KB | 8.51 KB | 5.4× | 1 | 876 B | 852 B | 67 B | 12.7× | 4.99 KB | 1.07 KB | 35.3 KB | 7.15 KB | 4.9× |
| `large_context` | 100 | 71.6 KB | 13701 | 4.02 MB | 3.78 MB | 613 KB | 617 KB | 6.6× | 1 | 876 B | 852 B | 67 B | 12.7× | 11.7 KB | 3.25 KB | 3.79 MB | 616 KB | 6.1× |
| `large_hierarchy` | 100 | 19.3 KB | 3401 | 556 KB | 516 KB | 157 KB | 162 KB | 3.5× | 6223 | 24.2 MB | 22.9 MB | 1.53 MB | 14.9× | 8.27 KB | 1.61 KB | 23.4 MB | 1.69 MB | 13.8× |
| `bank_transfers` | 19 | 3.29 KB | 491 | 89.3 KB | 89.7 KB | 23.4 KB | 25.2 KB | 3.8× | 52 | 175 KB | 181 KB | 13.9 KB | 13.0× | 26.5 KB | 5.36 KB | 295 KB | 42.8 KB | 6.9× |
| `clinical_records` | 14 | 2.14 KB | 274 | 60.9 KB | 58.3 KB | 13.4 KB | 14.3 KB | 4.6× | 49 | 146 KB | 153 KB | 12.6 KB | 12.2× | 27.4 KB | 4.98 KB | 237 KB | 31.1 KB | 7.6× |
| `doc_sharing` | 406 | 33.8 KB | 7100 | 1.23 MB | 1.32 MB | 333 KB | 404 KB | 3.7× | 101 | 301 KB | 314 KB | 26.6 KB | 11.8× | 29.5 KB | 3.45 KB | 1.66 MB | 363 KB | 4.6× |
| `guard_flag_false` | 20 | 1.88 KB | 281 | 60.5 KB | 55.7 KB | 13.6 KB | 14.5 KB | 4.4× | 19 | 49.4 KB | 48.4 KB | 2.94 KB | 16.5× | 8.62 KB | 2.18 KB | 112 KB | 18.9 KB | 6.0× |
| `guard_flag_true` | 20 | 2.77 KB | 421 | 75.9 KB | 70.1 KB | 19.9 KB | 6.89 KB | 3.8× | 19 | 49.4 KB | 48.4 KB | 3.32 KB | 14.6× | 8.62 KB | 2.18 KB | 127 KB | 25.6 KB | 5.0× |
| `guard_has_role` | 20 | 2.3 KB | 381 | 70 KB | 64.3 KB | 18 KB | 18.9 KB | 3.9× | 19 | 49.4 KB | 48.4 KB | 2.94 KB | 16.5× | 8.62 KB | 2.18 KB | 121 KB | 23.3 KB | 5.2× |
| `guard_ip_range` | 20 | 3.05 KB | 321 | 73.3 KB | 79.4 KB | 16.1 KB | 17 KB | 4.6× | 19 | 49.4 KB | 48.4 KB | 2.94 KB | 16.5× | 8.62 KB | 2.18 KB | 136 KB | 21.4 KB | 6.4× |
| `guard_middle` | 20 | 3.12 KB | 461 | 82.1 KB | 75.8 KB | 21.9 KB | 22.8 KB | 3.7× | 19 | 49.4 KB | 48.4 KB | 2.94 KB | 16.5× | 8.62 KB | 2.18 KB | 133 KB | 27.2 KB | 4.9× |
| `guard_or_reads` | 20 | 2.24 KB | 341 | 63.8 KB | 58.6 KB | 16.3 KB | 17.2 KB | 3.9× | 19 | 49.4 KB | 48.4 KB | 3.32 KB | 14.6× | 8.62 KB | 2.18 KB | 115 KB | 21.9 KB | 5.3× |
| `guard_scope_in` | 20 | 2.73 KB | 441 | 73.4 KB | 67.4 KB | 20.8 KB | 21.7 KB | 3.5× | 19 | 49.4 KB | 48.4 KB | 3.32 KB | 14.6× | 8.62 KB | 2.18 KB | 124 KB | 26.5 KB | 4.7× |
| `guard_three` | 20 | 2.9 KB | 481 | 84.9 KB | 78.7 KB | 22.5 KB | 23.3 KB | 3.8× | 19 | 49.4 KB | 48.4 KB | 3.32 KB | 14.6× | 8.62 KB | 2.18 KB | 135 KB | 28.1 KB | 4.8× |
| `hotel_chains` | 6 | 2.21 KB | 241 | 30 KB | 25.3 KB | 12 KB | 14.6 KB | 2.5× | 22 | 27.6 KB | 26.7 KB | 2.34 KB | 11.4× | 29.1 KB | 4.27 KB | 77.7 KB | 18.7 KB | 4.1× |
| `hotel_chains/templated` | 384 | 34.1 KB | 1 | 1.57 MB | 732 KB | 124 KB | 138 KB | 12.7× | 22 | 15.3 KB | 14.5 KB | 1.57 KB | 9.3× | 25.9 KB | 3.57 KB | 769 KB | 129 KB | 6.0× |
| `iot_fleet` | 23 | 4.31 KB | 575 | 98 KB | 95.7 KB | 28 KB | 25.5 KB | 3.5× | 53 | 145 KB | 151 KB | 14.4 KB | 10.5× | 37.1 KB | 5.49 KB | 290 KB | 48 KB | 6.0× |
| `k8s_authz` | 24 | 6.07 KB | 762 | 129 KB | 124 KB | 37.7 KB | 70.8 KB | 3.4× | 62 | 148 KB | 152 KB | 13.3 KB | 11.4× | 37.4 KB | 5.88 KB | 311 KB | 57 KB | 5.5× |
| `ops` | 37 | 6.45 KB | 1096 | 145 KB | 153 KB | 52.3 KB | 57.5 KB | 2.8× | 15 | 65 KB | 66.3 KB | 5.05 KB | 13.1× | 18.8 KB | 4.07 KB | 237 KB | 61.6 KB | 3.8× |
| `saas_tenants` | 20 | 2.35 KB | 295 | 71.9 KB | 68.9 KB | 14.7 KB | 19 KB | 4.9× | 67 | 197 KB | 207 KB | 14.7 KB | 14.0× | 47 KB | 6.56 KB | 314 KB | 36.1 KB | 8.7× |
| `sales_orgs` | 10 | 2.59 KB | 364 | 45.4 KB | 43 KB | 17.4 KB | 18.4 KB | 2.6× | 24 | 30.9 KB | 29.6 KB | 3.39 KB | 8.7× | 58.9 KB | 8.77 KB | 123 KB | 29.7 KB | 4.1× |
| `sales_orgs/templated` | 390 | 41.3 KB | 147 | 1.56 MB | 756 KB | 142 KB | 162 KB | 10.9× | 24 | 29.7 KB | 28.5 KB | 2.88 KB | 9.9× | 57.4 KB | 8.44 KB | 833 KB | 154 KB | 5.4× |
| `streaming_service` | 6 | 1.46 KB | 198 | 32 KB | 32.1 KB | 9.42 KB | 7.05 KB | 3.4× | 12 | 25.9 KB | 25.6 KB | 1.59 KB | 16.1× | 15.7 KB | 3.63 KB | 72.5 KB | 14.8 KB | 4.9× |
| `tags_n_roles` | 2 | 2.47 KB | 384 | 44.8 KB | 38.1 KB | 17.7 KB | 17.9 KB | 2.5× | 10 | 28.5 KB | 28.1 KB | 1.72 KB | 16.4× | 19 KB | 3.14 KB | 82.1 KB | 22.7 KB | 3.6× |
| `tax_preparer` | 66 | 8.42 KB | 39 | 210 KB | 144 KB | 27.2 KB | 31.5 KB | 7.7× | 6 | 15.5 KB | 15.7 KB | 1.52 KB | 10.4× | 10.2 KB | 2.55 KB | 169 KB | 31.4 KB | 5.4× |
| `verified_access` | 17 | 3.81 KB | 427 | 93.5 KB | 90.8 KB | 21.7 KB | 22.8 KB | 4.3× | 13 | 20.5 KB | 21 KB | 1.15 KB | 18.3× | 17.8 KB | 3.89 KB | 129 KB | 26.9 KB | 4.8× |
| `cbm/tinytodo` | 4 | 537 B | 44 | 12.2 KB | 10.8 KB | 2.4 KB | 4.05 KB | 5.1× | 9 | 5.18 KB | 4.96 KB | 572 B | 8.7× | 25 KB | 3.98 KB | 38.3 KB | 7.1 KB | 5.4× |
| `cbm/oopsla/tinytodo` | 4 | 537 B | 44 | 12.2 KB | 10.8 KB | 2.4 KB | 4.05 KB | 5.1× | 160 | 1.78 MB | 1.75 MB | 290 KB | 6.0× | 25 KB | 3.98 KB | 1.78 MB | 296 KB | 6.0× |
| `cbm/oopsla/gdrive` | 5 | 658 B | 71 | 13.5 KB | 12 KB | 3.62 KB | 4.01 KB | 3.7× | 305 | 1.54 MB | 1.43 MB | 146 KB | 9.8× | 16 KB | 3.11 KB | 1.46 MB | 152 KB | 9.6× |
| `cbm/oopsla/github` | 8 | 1.48 KB | 231 | 19.5 KB | 19.4 KB | 10.9 KB | 9.98 KB | 1.8× | 605 | 1.36 MB | 1.25 MB | 175 KB | 7.1× | 22.5 KB | 3.75 KB | 1.28 MB | 190 KB | 6.7× |
| `cbm/generated/access_control` | 7 | 617 B | 70 | 18.3 KB | 18.1 KB | 3.54 KB | 3.76 KB | 5.2× | 47 | 96.4 KB | 94.9 KB | 10.8 KB | 8.7× | 9.73 KB | 2.3 KB | 122 KB | 16.8 KB | 7.3× |
| `cbm/generated/api_gateway` | 7 | 679 B | 67 | 19.2 KB | 18.7 KB | 3.48 KB | 3.87 KB | 5.5× | 46 | 106 KB | 104 KB | 11.1 KB | 9.4× | 10.2 KB | 2.56 KB | 133 KB | 17.3 KB | 7.7× |
| `cbm/generated/cdn_edge` | 6 | 544 B | 45 | 16.3 KB | 17.9 KB | 2.44 KB | 2.84 KB | 6.7× | 62 | 184 KB | 181 KB | 11.9 KB | 15.3× | 12.9 KB | 2.66 KB | 211 KB | 17.1 KB | 12.3× |
| `cbm/generated/cicd` | 8 | 840 B | 87 | 23.3 KB | 24.4 KB | 4.47 KB | 4.91 KB | 5.2× | 63 | 209 KB | 206 KB | 21.7 KB | 9.5× | 16.2 KB | 3.81 KB | 245 KB | 30.1 KB | 8.2× |
| `cbm/generated/cloud_infra` | 7 | 656 B | 58 | 20.1 KB | 23 KB | 3.1 KB | 3.76 KB | 6.5× | 108 | 285 KB | 278 KB | 25.7 KB | 10.8× | 17.1 KB | 4.11 KB | 318 KB | 33.1 KB | 9.6× |
| `cbm/generated/data_platform` | 10 | 976 B | 100 | 27.5 KB | 27.5 KB | 5.16 KB | 5.6 KB | 5.3× | 63 | 263 KB | 261 KB | 20.6 KB | 12.6× | 18.8 KB | 4.16 KB | 306 KB | 30.1 KB | 10.2× |
| `cbm/generated/database_acl` | 10 | 983 B | 118 | 27.2 KB | 27 KB | 5.92 KB | 6.09 KB | 4.6× | 64 | 181 KB | 178 KB | 20.8 KB | 8.5× | 19.6 KB | 3.94 KB | 223 KB | 30.9 KB | 7.2× |
| `cbm/generated/decimal_simple` | 5 | 415 B | 37 | 13.4 KB | 14.9 KB | 1.97 KB | 2.23 KB | 6.8× | 47 | 62.5 KB | 60.9 KB | 6.87 KB | 8.9× | 8.53 KB | 2.11 KB | 83.8 KB | 11.1 KB | 7.6× |
| `cbm/generated/deeply_nested` | 8 | 1.03 KB | 101 | 25.2 KB | 26 KB | 5.13 KB | 5.44 KB | 4.9× | 60 | 397 KB | 395 KB | 36.5 KB | 10.8× | 19.1 KB | 4.64 KB | 439 KB | 46.4 KB | 9.5× |
| `cbm/generated/duration_datetime` | 6 | 576 B | 60 | 16.8 KB | 16.3 KB | 3.09 KB | 3.4 KB | 5.4× | 47 | 101 KB | 98.9 KB | 6.84 KB | 14.4× | 9.46 KB | 2.28 KB | 124 KB | 12.4 KB | 10.0× |
| `cbm/generated/financial` | 9 | 731 B | 75 | 23.6 KB | 24.8 KB | 3.91 KB | 4.31 KB | 6.0× | 63 | 163 KB | 159 KB | 14.8 KB | 10.8× | 14.5 KB | 3.52 KB | 198 KB | 22.3 KB | 8.9× |
| `cbm/generated/gaming` | 8 | 816 B | 93 | 22.9 KB | 23.5 KB | 4.67 KB | 4.84 KB | 4.9× | 63 | 167 KB | 164 KB | 12.7 KB | 13.0× | 14.6 KB | 3.62 KB | 202 KB | 21.1 KB | 9.6× |
| `cbm/generated/healthcare` | 9 | 833 B | 95 | 23.7 KB | 23.2 KB | 4.81 KB | 4.8 KB | 4.9× | 83 | 342 KB | 337 KB | 40.4 KB | 8.3× | 17.6 KB | 4.03 KB | 377 KB | 49.4 KB | 7.6× |
| `cbm/generated/iot_platform` | 8 | 683 B | 65 | 21.4 KB | 22.7 KB | 3.43 KB | 3.87 KB | 6.2× | 63 | 200 KB | 197 KB | 21.5 KB | 9.1× | 16 KB | 3.86 KB | 235 KB | 29 KB | 8.1× |
| `cbm/generated/ip_complex` | 8 | 726 B | 73 | 23.8 KB | 27.9 KB | 3.79 KB | 4.46 KB | 6.3× | 62 | 161 KB | 159 KB | 12.5 KB | 12.7× | 11.9 KB | 2.46 KB | 198 KB | 18.9 KB | 10.5× |
| `cbm/generated/ip_simple` | 5 | 454 B | 34 | 14.2 KB | 16.4 KB | 1.89 KB | 2.37 KB | 7.5× | 46 | 62.3 KB | 60.9 KB | 4.57 KB | 13.3× | 6.69 KB | 1.54 KB | 83.7 KB | 8.14 KB | 10.3× |
| `cbm/generated/k8s_policies` | 10 | 962 B | 91 | 28.6 KB | 30.8 KB | 4.77 KB | 5.11 KB | 6.0× | 80 | 290 KB | 285 KB | 23.8 KB | 12.0× | 17.8 KB | 4.11 KB | 333 KB | 32.9 KB | 10.1× |
| `cbm/generated/many_policies` | 50 | 3.29 KB | 468 | 114 KB | 103 KB | 23.2 KB | 23.9 KB | 4.9× | 46 | 57.9 KB | 56.4 KB | 4.63 KB | 12.2× | 6.05 KB | 1.43 KB | 166 KB | 29.4 KB | 5.6× |
| `cbm/generated/nested_attrs` | 6 | 870 B | 78 | 18.5 KB | 17.9 KB | 4.03 KB | 4.16 KB | 4.6× | 62 | 216 KB | 213 KB | 20.5 KB | 10.4× | 17.5 KB | 4.12 KB | 248 KB | 28.8 KB | 8.6× |
| `cbm/generated/rbac_deep` | 8 | 748 B | 89 | 20.3 KB | 18.5 KB | 4.5 KB | 4.58 KB | 4.5× | 64 | 132 KB | 128 KB | 12.3 KB | 10.4× | 15.2 KB | 2.35 KB | 161 KB | 19.3 KB | 8.3× |
| `cbm/generated/trading` | 8 | 774 B | 85 | 23.3 KB | 25 KB | 4.31 KB | 4.53 KB | 5.4× | 80 | 219 KB | 215 KB | 22.1 KB | 9.7× | 13.8 KB | 3.59 KB | 253 KB | 30.1 KB | 8.4× |
| `cbm/generated/warehouse` | 10 | 1.06 KB | 138 | 29.6 KB | 29 KB | 6.79 KB | 6.79 KB | 4.4× | 63 | 211 KB | 208 KB | 20.7 KB | 10.0× | 15.7 KB | 3.81 KB | 251 KB | 31.5 KB | 8.0× |

**High-water mark during loading**: the largest live heap during the load, above the live heap before it (the input not counted), for the loads of the table above.

| case | text (cedar) | protobuf (cedar) | full (cedarx) | decision (cedarx) | text / full | JSON (cedar) | protobuf (cedar) | store, JSON (cedarx) | store, protobuf (cedarx) | protobuf (cedar) / store, protobuf | validated (cedar) | validated (cedarx) | cedar / cedarx, validated |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 63.4 KB | 4.27 KB | 494 B | 634 B | 128.3× | 4.76 KB | 4.74 KB | 265 B | 203 B | 23.3× | 13.1 KB | 1.76 KB | 7.4× |
| `hierarchy_in` | 63.4 KB | 4.27 KB | 500 B | 640 B | 126.7× | 15.2 KB | 14.9 KB | 1.6 KB | 1.29 KB | 11.5× | 26.8 KB | 2.9 KB | 9.2× |
| `abac_when` | 111 KB | 5.1 KB | 1.09 KB | 1.13 KB | 102.2× | 7.3 KB | 7.25 KB | 732 B | 520 B | 13.9× | 19.8 KB | 3.03 KB | 6.5× |
| `acl_scan` | 150 KB | 39.7 KB | 7.22 KB | 10 KB | 20.8× | 4.76 KB | 4.74 KB | 265 B | 203 B | 23.3× | 44.7 KB | 8.44 KB | 5.3× |
| `large_context` | 17.9 MB | 3.82 MB | 684 KB | 688 KB | 26.2× | 4.76 KB | 4.74 KB | 265 B | 203 B | 23.3× | 3.83 MB | 687 KB | 5.6× |
| `large_hierarchy` | 1.92 MB | 564 KB | 178 KB | 182 KB | 10.8× | 33.9 MB | 32.6 MB | 5.11 MB | 3.66 MB | 8.9× | 53.5 MB | 3.82 MB | 14.0× |
| `bank_transfers` | 456 KB | 99.2 KB | 27 KB | 28.7 KB | 16.9× | 247 KB | 253 KB | 26.8 KB | 22.4 KB | 11.3× | 509 KB | 51.3 KB | 9.9× |
| `clinical_records` | 290 KB | 65.3 KB | 15.7 KB | 16.6 KB | 18.5× | 217 KB | 224 KB | 24.8 KB | 20.8 KB | 10.7× | 413 KB | 39.3 KB | 10.5× |
| `doc_sharing` | 4.25 MB | 1.51 MB | 366 KB | 441 KB | 11.6× | 445 KB | 459 KB | 56.2 KB | 44.1 KB | 10.4× | 2.05 MB | 380 KB | 5.4× |
| `guard_flag_false` | 282 KB | 65.6 KB | 15.5 KB | 16.3 KB | 18.2× | 81.2 KB | 80.2 KB | 5.83 KB | 4.66 KB | 17.2× | 182 KB | 20.6 KB | 8.8× |
| `guard_flag_true` | 318 KB | 80 KB | 22.5 KB | 7.79 KB | 14.1× | 81.2 KB | 80.2 KB | 6.52 KB | 5.04 KB | 15.9× | 196 KB | 27.3 KB | 7.2× |
| `guard_has_role` | 310 KB | 74.3 KB | 20.3 KB | 21.2 KB | 15.2× | 81.2 KB | 80.2 KB | 5.81 KB | 4.66 KB | 17.2× | 190 KB | 25 KB | 7.6× |
| `guard_ip_range` | 356 KB | 89.3 KB | 19.4 KB | 20.2 KB | 18.4× | 81.2 KB | 80.2 KB | 5.81 KB | 4.66 KB | 17.2× | 205 KB | 23.1 KB | 8.9× |
| `guard_middle` | 328 KB | 85.8 KB | 25 KB | 25.9 KB | 13.1× | 81.2 KB | 80.2 KB | 5.85 KB | 4.66 KB | 17.2× | 202 KB | 28.9 KB | 7.0× |
| `guard_or_reads` | 319 KB | 68.5 KB | 18.5 KB | 19.4 KB | 17.2× | 81.2 KB | 80.2 KB | 6.72 KB | 5.04 KB | 15.9× | 184 KB | 23.6 KB | 7.8× |
| `guard_scope_in` | 319 KB | 77.3 KB | 23.4 KB | 24.3 KB | 13.6× | 81.2 KB | 80.2 KB | 6.72 KB | 5.04 KB | 15.9× | 193 KB | 28.2 KB | 6.9× |
| `guard_three` | 380 KB | 88.7 KB | 25.3 KB | 26.1 KB | 15.0× | 81.2 KB | 80.2 KB | 6.52 KB | 5.04 KB | 15.9× | 205 KB | 29.8 KB | 6.9× |
| `hotel_chains` | 227 KB | 28.6 KB | 14.4 KB | 17.3 KB | 15.8× | 61.1 KB | 60.2 KB | 6.4 KB | 4.7 KB | 12.8× | 131 KB | 21.1 KB | 6.2× |
| `hotel_chains/templated` | 6.62 MB | 1.13 MB | 124 KB | 138 KB | 53.5× | 48.9 KB | 48.1 KB | 4.79 KB | 4.03 KB | 11.9× | 1.16 MB | 131 KB | 8.8× |
| `iot_fleet` | 441 KB | 107 KB | 32.6 KB | 29.6 KB | 13.5× | 218 KB | 224 KB | 26.3 KB | 22.1 KB | 10.1× | 468 KB | 55.7 KB | 8.4× |
| `k8s_authz` | 505 KB | 136 KB | 44.6 KB | 81.2 KB | 11.3× | 263 KB | 267 KB | 26.7 KB | 20.9 KB | 12.8× | 559 KB | 64.6 KB | 8.7× |
| `ops` | 739 KB | 171 KB | 58.7 KB | 64 KB | 12.6× | 94.3 KB | 95.6 KB | 9.79 KB | 7.84 KB | 12.2× | 298 KB | 64.4 KB | 4.6× |
| `saas_tenants` | 280 KB | 78.8 KB | 17.3 KB | 21.8 KB | 16.2× | 318 KB | 328 KB | 32.4 KB | 25 KB | 13.1× | 595 KB | 46.4 KB | 12.8× |
| `sales_orgs` | 230 KB | 48.2 KB | 20.4 KB | 21.3 KB | 11.3× | 66.2 KB | 64.9 KB | 9.53 KB | 7.25 KB | 9.0× | 192 KB | 33.6 KB | 5.7× |
| `sales_orgs/templated` | 5.13 MB | 1.16 MB | 142 KB | 162 KB | 36.0× | 65 KB | 63.7 KB | 9.01 KB | 6.67 KB | 9.6× | 1.21 MB | 158 KB | 7.7× |
| `streaming_service` | 209 KB | 35.3 KB | 10.9 KB | 8.09 KB | 19.2× | 43.4 KB | 43.1 KB | 3.15 KB | 2.43 KB | 17.7× | 110 KB | 15.6 KB | 7.0× |
| `tags_n_roles` | 322 KB | 39.9 KB | 20.2 KB | 20.4 KB | 15.9× | 45.1 KB | 44.7 KB | 3.83 KB | 3.54 KB | 12.6× | 114 KB | 24.5 KB | 4.7× |
| `tax_preparer` | 720 KB | 212 KB | 27.3 KB | 31.6 KB | 26.3× | 24.5 KB | 24.8 KB | 2.73 KB | 2.05 KB | 12.1× | 222 KB | 32 KB | 7.0× |
| `verified_access` | 462 KB | 99.4 KB | 25.9 KB | 27 KB | 17.9× | 38.6 KB | 39.1 KB | 3.04 KB | 2.28 KB | 17.1× | 167 KB | 29.9 KB | 5.6× |
| `cbm/tinytodo` | 141 KB | 13.2 KB | 3.05 KB | 4.83 KB | 46.3× | 20.8 KB | 20.6 KB | 1.66 KB | 1.34 KB | 15.4× | 61 KB | 7.86 KB | 7.8× |
| `cbm/oopsla/tinytodo` | 141 KB | 13.2 KB | 3.05 KB | 4.83 KB | 46.3× | 2.05 MB | 2.02 MB | 388 KB | 335 KB | 6.0× | 2.4 MB | 341 KB | 7.0× |
| `cbm/oopsla/gdrive` | 147 KB | 14.9 KB | 4.31 KB | 4.7 KB | 34.2× | 2.15 MB | 2.04 MB | 489 KB | 345 KB | 5.9× | 3.19 MB | 352 KB | 9.1× |
| `cbm/oopsla/github` | 158 KB | 23.7 KB | 12.4 KB | 11.2 KB | 12.8× | 2.4 MB | 2.28 MB | 563 KB | 378 KB | 6.0× | 3.35 MB | 393 KB | 8.5× |
| `cbm/generated/access_control` | 159 KB | 21.8 KB | 4.12 KB | 4.33 KB | 38.7× | 165 KB | 163 KB | 17.4 KB | 15.5 KB | 10.5× | 271 KB | 21.5 KB | 12.6× |
| `cbm/generated/api_gateway` | 163 KB | 22.4 KB | 4.18 KB | 4.58 KB | 39.0× | 174 KB | 172 KB | 19.2 KB | 15.7 KB | 11.0× | 280 KB | 21.9 KB | 12.8× |
| `cbm/generated/cdn_edge` | 162 KB | 21.2 KB | 3 KB | 3.4 KB | 54.0× | 299 KB | 297 KB | 20.9 KB | 17.4 KB | 17.0× | 452 KB | 22.7 KB | 19.9× |
| `cbm/generated/cicd` | 205 KB | 28.8 KB | 5.37 KB | 5.8 KB | 38.3× | 324 KB | 321 KB | 32.1 KB | 29.6 KB | 10.9× | 487 KB | 38 KB | 12.8× |
| `cbm/generated/cloud_infra` | 204 KB | 26.8 KB | 3.82 KB | 4.51 KB | 53.5× | 433 KB | 426 KB | 50.1 KB | 42.9 KB | 9.9× | 677 KB | 50.3 KB | 13.5× |
| `cbm/generated/data_platform` | 216 KB | 32.7 KB | 6.18 KB | 6.62 KB | 34.9× | 379 KB | 376 KB | 31.1 KB | 28.3 KB | 13.3× | 548 KB | 37.7 KB | 14.5× |
| `cbm/generated/database_acl` | 188 KB | 32.2 KB | 6.92 KB | 7.06 KB | 27.1× | 296 KB | 294 KB | 33.3 KB | 29 KB | 10.1× | 466 KB | 39 KB | 11.9× |
| `cbm/generated/decimal_simple` | 153 KB | 17.8 KB | 2.37 KB | 2.63 KB | 64.4× | 131 KB | 130 KB | 14.6 KB | 11.5 KB | 11.2× | 207 KB | 15.8 KB | 13.1× |
| `cbm/generated/deeply_nested` | 206 KB | 30.3 KB | 6.18 KB | 6.47 KB | 33.4× | 512 KB | 510 KB | 46 KB | 43.9 KB | 11.6× | 667 KB | 53.8 KB | 12.4× |
| `cbm/generated/duration_datetime` | 153 KB | 19.6 KB | 3.64 KB | 3.94 KB | 42.0× | 169 KB | 167 KB | 14.5 KB | 11.5 KB | 14.6× | 273 KB | 17 KB | 16.0× |
| `cbm/generated/financial` | 185 KB | 29.5 KB | 4.64 KB | 5.02 KB | 39.8× | 279 KB | 276 KB | 27.9 KB | 23.6 KB | 11.7× | 448 KB | 31.2 KB | 14.3× |
| `cbm/generated/gaming` | 177 KB | 27.8 KB | 5.46 KB | 5.61 KB | 32.4× | 283 KB | 280 KB | 24.7 KB | 20.6 KB | 13.6× | 444 KB | 29 KB | 15.3× |
| `cbm/generated/healthcare` | 201 KB | 27.9 KB | 5.67 KB | 5.6 KB | 35.4× | 474 KB | 469 KB | 61.8 KB | 55.2 KB | 8.5× | 687 KB | 64.2 KB | 10.7× |
| `cbm/generated/iot_platform` | 175 KB | 27 KB | 4.14 KB | 4.58 KB | 42.3× | 316 KB | 313 KB | 34.2 KB | 29.4 KB | 10.6× | 476 KB | 36.9 KB | 12.9× |
| `cbm/generated/ip_complex` | 214 KB | 32.2 KB | 4.57 KB | 5.26 KB | 46.9× | 277 KB | 274 KB | 24.2 KB | 20.3 KB | 13.5× | 439 KB | 26.7 KB | 16.4× |
| `cbm/generated/ip_simple` | 156 KB | 19.3 KB | 2.38 KB | 2.88 KB | 65.7× | 130 KB | 129 KB | 11 KB | 9.2 KB | 14.0× | 206 KB | 12.8 KB | 16.1× |
| `cbm/generated/k8s_policies` | 229 KB | 36 KB | 5.78 KB | 6.1 KB | 39.5× | 420 KB | 415 KB | 45.1 KB | 38.5 KB | 10.8× | 600 KB | 47.5 KB | 12.6× |
| `cbm/generated/many_policies` | 449 KB | 127 KB | 26.3 KB | 26.8 KB | 17.1× | 126 KB | 124 KB | 12.1 KB | 9.26 KB | 13.4× | 288 KB | 34 KB | 8.5× |
| `cbm/generated/nested_attrs` | 180 KB | 21.2 KB | 4.92 KB | 5.04 KB | 36.6× | 332 KB | 329 KB | 31.6 KB | 28.4 KB | 11.6× | 464 KB | 36.7 KB | 12.6× |
| `cbm/generated/rbac_deep` | 158 KB | 22.8 KB | 5.24 KB | 5.29 KB | 30.2× | 248 KB | 245 KB | 23.4 KB | 20.8 KB | 11.8× | 386 KB | 27.7 KB | 13.9× |
| `cbm/generated/trading` | 208 KB | 29.4 KB | 5.08 KB | 5.28 KB | 40.9× | 347 KB | 344 KB | 36.9 KB | 32 KB | 10.7× | 542 KB | 40 KB | 13.5× |
| `cbm/generated/warehouse` | 195 KB | 34.2 KB | 7.85 KB | 7.8 KB | 24.8× | 326 KB | 323 KB | 32.9 KB | 28.6 KB | 11.3× | 493 KB | 39.3 KB | 12.5× |

**Per authorization and per request**, on the loaded policies and store, over the requests of the per-request table (each pass cycles once through them). *allocs* and *bytes* are the allocations and the allocated bytes per request in the second pass (a `realloc` is one allocation of its new size); *peak* is the high-water mark of the first pass above the loaded state, which includes the per-thread state the pass creates (cedarx: the `Vm`; the `UncheckedSession` with its `Vm` and packed request). cedar-policy: `Authorizer::is_authorized`; cedarx: `UncheckedPolicySet::is_authorized` (full), `is_authorized_into` with a reused `Response` (into), `UncheckedSession::is_authorized` (packs the request too) and `UncheckedPolicySet::decide` (decision), on requests packed beforehand except for the session. *Request*: the mean live bytes of one request built by `Request::new` with no schema, from clones of its parts (which share their heap parts through `Arc`s), the bytes `Request::new` with the schema allocates, and the live bytes of `PackedRequest::new`.

| case | cedar allocs | cedar bytes | cedar peak | full allocs | full bytes | full peak | into allocs | session allocs | session bytes | session peak | decision allocs | decision peak | request (cedar) | request with schema, allocated (cedar) | packed request (cedarx) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 17.0 | 2.52 KB | 1.15 KB | 1.00 | 16 B | 88 B | 0 | 1.00 | 16 B | 200 B | 0 | 72 B | 408 B | 768 B | 112 B |
| `hierarchy_in` | 18.0 | 2.52 KB | 1.16 KB | 1.00 | 16 B | 88 B | 0 | 1.00 | 16 B | 200 B | 0 | 72 B | 408 B | 768 B | 112 B |
| `abac_when` | 15.0 | 2.23 KB | 864 B | 1.00 | 16 B | 88 B | 0 | 1.00 | 16 B | 573 B | 0 | 72 B | 408 B | 6.02 KB | 485 B |
| `acl_scan` | 94.0 | 16.6 KB | 3.08 KB | 1.00 | 16 B | 100 B | 0 | 1.00 | 16 B | 212 B | 0 | 72 B | 408 B | 768 B | 112 B |
| `large_context` | 816 | 132 KB | 10.9 KB | 1.00 | 16 B | 180 B | 0 | 3.00 | 136 B | 8.05 KB | 0 | 72 B | 408 B | 38.5 KB | 7.87 KB |
| `large_hierarchy` | 1516 | 192 KB | 10.9 KB | 1.00 | 16 B | 180 B | 0 | 1.00 | 16 B | 292 B | 0 | 72 B | 408 B | 768 B | 112 B |
| `bank_transfers` | 234 | 38.3 KB | 4.92 KB | 0.67 | 12 B | 179 B | 0 | 1.22 | 16 B | 2.46 KB | 0 | 120 B | 408 B | 7.09 KB | 1.31 KB |
| `clinical_records` | 147 | 23.8 KB | 4.53 KB | 0.57 | 11 B | 190 B | 0 | 1.57 | 19 B | 1.01 KB | 0 | 120 B | 408 B | 6.42 KB | 712 B |
| `doc_sharing` | 5957 | 883 KB | 43.1 KB | 0.63 | 12 B | 550 B | 0 | 0.63 | 12 B | 750 B | 0 | 72 B | 408 B | 768 B | 188 B |
| `guard_flag_false` | 169 | 27.7 KB | 3.92 KB | 0.24 | 6 B | 116 B | 0 | 0.24 | 6 B | 781 B | 0 | 72 B | 408 B | 6.46 KB | 649 B |
| `guard_flag_true` | 171 | 30 KB | 14.5 KB | 0.71 | 68 B | 340 B | 0 | 0.71 | 68 B | 1 KB | 0 | 72 B | 408 B | 6.46 KB | 649 B |
| `guard_has_role` | 169 | 27.7 KB | 3.92 KB | 0.19 | 5 B | 116 B | 0 | 0.19 | 5 B | 772 B | 0 | 72 B | 408 B | 6.46 KB | 649 B |
| `guard_ip_range` | 311 | 63.4 KB | 4.67 KB | 0.58 | 12 B | 116 B | 0 | 0.58 | 12 B | 781 B | 0 | 72 B | 408 B | 6.46 KB | 649 B |
| `guard_middle` | 169 | 27.7 KB | 3.92 KB | 0.20 | 6 B | 116 B | 0 | 0.20 | 6 B | 781 B | 0 | 72 B | 408 B | 6.46 KB | 649 B |
| `guard_or_reads` | 194 | 31.5 KB | 14.5 KB | 1.33 | 114 B | 340 B | 0 | 1.33 | 114 B | 1 KB | 0 | 72 B | 408 B | 6.46 KB | 649 B |
| `guard_scope_in` | 249 | 36.8 KB | 4.91 KB | 0.38 | 15 B | 148 B | 0 | 0.38 | 15 B | 804 B | 0 | 72 B | 408 B | 6.46 KB | 649 B |
| `guard_three` | 169 | 27.6 KB | 3.92 KB | 0.16 | 4 B | 116 B | 0 | 0.16 | 4 B | 781 B | 0 | 72 B | 408 B | 6.46 KB | 649 B |
| `hotel_chains` | 121 | 26.4 KB | 5 KB | 0.57 | 14 B | 104 B | 0 | 0.57 | 14 B | 320 B | 0 | 72 B | 408 B | 768 B | 186 B |
| `hotel_chains/templated` | 6062 | 1.06 MB | 42.1 KB | 0.93 | 17 B | 494 B | 0 | 0.93 | 17 B | 710 B | 0 | 80 B | 408 B | 768 B | 186 B |
| `iot_fleet` | 246 | 38.6 KB | 4.4 KB | 0.64 | 12 B | 151 B | 0 | 0.64 | 12 B | 926 B | 0 | 72 B | 408 B | 6.75 KB | 691 B |
| `k8s_authz` | 291 | 47.6 KB | 5.37 KB | 0.40 | 8 B | 328 B | 0 | 0.40 | 8 B | 772 B | 0 | 264 B | 408 B | 768 B | 252 B |
| `ops` | 699 | 140 KB | 17.8 KB | 2.46 | 119 B | 1.04 KB | 0 | 6.38 | 234 B | 2.54 KB | 0 | 248 B | 408 B | 7.32 KB | 854 B |
| `saas_tenants` | 227 | 37 KB | 5.62 KB | 1.07 | 19 B | 164 B | 0 | 2.40 | 28 B | 911 B | 0 | 72 B | 408 B | 6.3 KB | 688 B |
| `sales_orgs` | 145 | 25.8 KB | 3.68 KB | 0.88 | 26 B | 106 B | 0 | 0.88 | 26 B | 338 B | 0 | 72 B | 408 B | 768 B | 199 B |
| `sales_orgs/templated` | 6079 | 908 KB | 43.1 KB | 1.49 | 36 B | 516 B | 0 | 1.49 | 36 B | 748 B | 0 | 80 B | 408 B | 768 B | 199 B |
| `streaming_service` | 80.3 | 13.5 KB | 3.78 KB | 0.78 | 19 B | 120 B | 0 | 0.78 | 19 B | 1.08 KB | 0 | 72 B | 408 B | 12 KB | 775 B |
| `tags_n_roles` | 40.0 | 6.49 KB | 3.64 KB | 0.50 | 12 B | 168 B | 0 | 0.50 | 12 B | 375 B | 0 | 136 B | 408 B | 768 B | 192 B |
| `tax_preparer` | 878 | 137 KB | 9.44 KB | 1.56 | 34 B | 267 B | 0 | 2.76 | 42 B | 1.46 KB | 0 | 144 B | 408 B | 12 KB | 1.15 KB |
| `verified_access` | 178 | 28.2 KB | 3.88 KB | 0.86 | 16 B | 273 B | 0 | 3.92 | 73 B | 4.08 KB | 0 | 216 B | 408 B | 33.9 KB | 3.04 KB |
| `cbm/tinytodo` | 57.1 | 11.1 KB | 3.84 KB | 0.56 | 18 B | 104 B | 0 | 0.56 | 18 B | 303 B | 0 | 72 B | 408 B | 768 B | 196 B |
| `cbm/oopsla/tinytodo` | 57.4 | 10.1 KB | 2.98 KB | 0.15 | 3 B | 104 B | 0 | 0.15 | 3 B | 303 B | 0 | 72 B | 408 B | 768 B | 178 B |
| `cbm/oopsla/gdrive` | 57.7 | 9.43 KB | 3.74 KB | 0.29 | 5 B | 120 B | 0 | 0.29 | 5 B | 328 B | 0 | 72 B | 408 B | 768 B | 179 B |
| `cbm/oopsla/github` | 130 | 21.9 KB | 4.93 KB | 0.31 | 6 B | 136 B | 0 | 0.31 | 6 B | 332 B | 0 | 72 B | 408 B | 768 B | 178 B |
| `cbm/generated/access_control` | 83.1 | 13 KB | 4.04 KB | 1.06 | 19 B | 136 B | 0 | 1.06 | 19 B | 780 B | 0 | 72 B | 408 B | 6.72 KB | 577 B |
| `cbm/generated/api_gateway` | 83.1 | 13.8 KB | 3.71 KB | 1.06 | 18 B | 120 B | 0 | 1.06 | 18 B | 1.48 KB | 0 | 72 B | 408 B | 17.4 KB | 1.33 KB |
| `cbm/generated/cdn_edge` | 80.7 | 13.6 KB | 3.84 KB | 1.06 | 18 B | 120 B | 0 | 1.06 | 18 B | 816 B | 0 | 72 B | 408 B | 6.72 KB | 649 B |
| `cbm/generated/cicd` | 87.5 | 14.2 KB | 3.71 KB | 0.88 | 15 B | 120 B | 0 | 0.88 | 15 B | 799 B | 0 | 72 B | 408 B | 6.6 KB | 606 B |
| `cbm/generated/cloud_infra` | 78.7 | 13.2 KB | 3.71 KB | 0.15 | 3 B | 104 B | 0 | 0.15 | 3 B | 788 B | 0 | 72 B | 408 B | 6.61 KB | 640 B |
| `cbm/generated/data_platform` | 101 | 16 KB | 3.71 KB | 1.10 | 19 B | 138 B | 0 | 1.10 | 19 B | 869 B | 0 | 72 B | 408 B | 6.61 KB | 685 B |
| `cbm/generated/database_acl` | 95.6 | 15.8 KB | 4.2 KB | 0.69 | 13 B | 138 B | 0 | 0.69 | 13 B | 831 B | 0 | 72 B | 408 B | 6.47 KB | 643 B |
| `cbm/generated/decimal_simple` | 66.6 | 11.3 KB | 3.2 KB | 0.53 | 9 B | 104 B | 0 | 0.53 | 9 B | 763 B | 0 | 72 B | 408 B | 6.54 KB | 563 B |
| `cbm/generated/deeply_nested` | 91.6 | 15.1 KB | 3.84 KB | 1.01 | 17 B | 136 B | 0 | 1.01 | 17 B | 1.28 KB | 0 | 72 B | 408 B | 12.1 KB | 924 B |
| `cbm/generated/duration_datetime` | 71.3 | 10.9 KB | 3.04 KB | 1.01 | 17 B | 136 B | 0 | 1.01 | 17 B | 796 B | 0 | 72 B | 408 B | 6.72 KB | 635 B |
| `cbm/generated/financial` | 100 | 16.3 KB | 3.84 KB | 1.08 | 18 B | 137 B | 0 | 1.08 | 19 B | 818 B | 0 | 72 B | 408 B | 6.75 KB | 642 B |
| `cbm/generated/gaming` | 83.5 | 13.2 KB | 3.71 KB | 0.71 | 13 B | 120 B | 0 | 0.71 | 13 B | 794 B | 0 | 72 B | 408 B | 6.38 KB | 542 B |
| `cbm/generated/healthcare` | 94.6 | 14.8 KB | 3.71 KB | 0.92 | 16 B | 137 B | 0 | 0.92 | 16 B | 825 B | 0 | 72 B | 408 B | 6.5 KB | 634 B |
| `cbm/generated/iot_platform` | 90.5 | 14.6 KB | 3.84 KB | 0.75 | 13 B | 136 B | 0 | 0.75 | 13 B | 834 B | 0 | 72 B | 408 B | 6.72 KB | 654 B |
| `cbm/generated/ip_complex` | 101 | 18.2 KB | 3.87 KB | 0.50 | 8 B | 104 B | 0 | 0.50 | 8 B | 787 B | 0 | 72 B | 408 B | 6.54 KB | 571 B |
| `cbm/generated/ip_simple` | 83.0 | 15.6 KB | 2.85 KB | 1.00 | 16 B | 88 B | 0 | 1.00 | 16 B | 595 B | 0 | 72 B | 408 B | 6.36 KB | 490 B |
| `cbm/generated/k8s_policies` | 106 | 17.8 KB | 3.87 KB | 0.39 | 7 B | 122 B | 0 | 0.39 | 7 B | 1.11 KB | 0 | 72 B | 408 B | 8.37 KB | 691 B |
| `cbm/generated/many_policies` | 442 | 75.1 KB | 32.5 KB | 3.50 | 235 B | 626 B | 0 | 3.50 | 235 B | 823 B | 0 | 72 B | 408 B | 768 B | 179 B |
| `cbm/generated/nested_attrs` | 64.1 | 10.1 KB | 2.9 KB | 0.56 | 10 B | 120 B | 0 | 0.57 | 10 B | 1.44 KB | 0 | 72 B | 408 B | 14.4 KB | 972 B |
| `cbm/generated/rbac_deep` | 75.2 | 11.5 KB | 3.21 KB | 0.89 | 16 B | 136 B | 0 | 0.90 | 16 B | 779 B | 0 | 72 B | 408 B | 3 KB | 319 B |
| `cbm/generated/trading` | 91.2 | 15.8 KB | 3.84 KB | 0.49 | 9 B | 136 B | 0 | 0.50 | 9 B | 1.4 KB | 0 | 72 B | 408 B | 9.59 KB | 931 B |
| `cbm/generated/warehouse` | 97.8 | 15.7 KB | 4.46 KB | 0.51 | 10 B | 154 B | 0 | 0.51 | 10 B | 813 B | 0 | 72 B | 408 B | 6.61 KB | 603 B |

**Validation (offline)**: the heap bytes of checking the policies against the schema, both sides in one process under the same counting allocator (`cedarx-integration/examples/validate_memory.rs`; every measurement runs once before the measured run and the live heap is checked to return to its start). cedar-policy: `Validator::new` on the parsed schema (live bytes of the `Validator`), then `Validator::validate` in strict mode (high-water mark above the live heap before the call). cedarc: what the `cedarc` tool does at compile time, from the protobuf that `cedarc` reads: `decode_pb` and `from_ast` (cedar-policy's schema and policy set decoded, then converted to the compiler's types; *input*), then `compile_artifact` for the full program on that input (*compile*: it validates, types and compiles the policies, so it does more than `validate`), and the two as one measurement (*total*). *compile / validate* divides the compile high-water mark by the `Validator`'s live bytes plus the `validate` high-water mark, the most cedar-policy holds while it validates. *compiled schema*: the live bytes of `compile_schema`. cedarc runs as a separate process under jemalloc; its resident set is not measured here.

| case | policies | Validator (cedar), live | validate (cedar), peak | input (cedarc), live | input (cedarc), peak | compile (cedarc), peak | total (cedarc), peak | compile / validate | compiled schema (cedarc), live |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 1 | 4.39 KB | 5.83 KB | 3.35 KB | 13.2 KB | 12 KB | 15.4 KB | 1.2× | 256 B |
| `hierarchy_in` | 1 | 4.66 KB | 5.83 KB | 3.55 KB | 13.8 KB | 12.2 KB | 15.8 KB | 1.2× | 256 B |
| `abac_when` | 1 | 4.39 KB | 7.17 KB | 5.09 KB | 17.2 KB | 15.3 KB | 20.4 KB | 1.3× | 256 B |
| `acl_scan` | 20 | 4.39 KB | 33.5 KB | 15.2 KB | 68.8 KB | 159 KB | 174 KB | 4.2× | 256 B |
| `large_context` | 100 | 4.39 KB | 217 KB | 2.27 MB | 6.14 MB | 8.57 MB | 10.8 MB | 38.8× | 1.02 KB |
| `large_hierarchy` | 100 | 6.19 KB | 165 KB | 227 KB | 838 KB | 2.27 MB | 2.5 MB | 13.3× | 512 B |
| `bank_transfers` | 19 | 11.2 KB | 45.8 KB | 55.5 KB | 194 KB | 550 KB | 605 KB | 9.7× | 2.05 KB |
| `clinical_records` | 14 | 11.5 KB | 36.5 KB | 38.5 KB | 136 KB | 344 KB | 382 KB | 7.2× | 2.05 KB |
| `doc_sharing` | 406 | 18 KB | 650 KB | 478 KB | 2.21 MB | 12.9 MB | 13.4 MB | 19.3× | 1.02 KB |
| `guard_flag_false` | 20 | 4.66 KB | 36.9 KB | 37.7 KB | 122 KB | 240 KB | 278 KB | 5.8× | 512 B |
| `guard_flag_true` | 20 | 4.66 KB | 38 KB | 46.8 KB | 146 KB | 349 KB | 396 KB | 8.2× | 512 B |
| `guard_has_role` | 20 | 4.66 KB | 44.5 KB | 43 KB | 136 KB | 338 KB | 381 KB | 6.9× | 512 B |
| `guard_ip_range` | 20 | 4.66 KB | 38.7 KB | 49.9 KB | 158 KB | 324 KB | 374 KB | 7.5× | 512 B |
| `guard_middle` | 20 | 4.66 KB | 38.5 KB | 50.4 KB | 155 KB | 373 KB | 424 KB | 8.6× | 512 B |
| `guard_or_reads` | 20 | 4.66 KB | 37.1 KB | 39.5 KB | 127 KB | 285 KB | 325 KB | 6.8× | 512 B |
| `guard_scope_in` | 20 | 4.66 KB | 38.5 KB | 41.6 KB | 138 KB | 340 KB | 382 KB | 7.9× | 512 B |
| `guard_three` | 20 | 4.66 KB | 38.7 KB | 51.9 KB | 160 KB | 336 KB | 388 KB | 7.8× | 512 B |
| `hotel_chains` | 6 | 20.1 KB | 19.2 KB | 24.6 KB | 86 KB | 351 KB | 375 KB | 8.9× | 2.05 KB |
| `hotel_chains/templated` | 384 | 20.1 KB | 90.7 KB | 224 KB | 1.2 MB | 481 KB | 1.2 MB | 4.3× | 1.02 KB |
| `iot_fleet` | 23 | 15.1 KB | 49 KB | 58.1 KB | 214 KB | 1.25 MB | 1.3 MB | 19.5× | 2.05 KB |
| `k8s_authz` | 24 | 18.2 KB | 57.9 KB | 73.1 KB | 260 KB | 3.82 MB | 3.89 MB | 50.2× | 2.05 KB |
| `ops` | 37 | 6.03 KB | 78.6 KB | 101 KB | 320 KB | 1.26 MB | 1.36 MB | 14.9× | 1.02 KB |
| `saas_tenants` | 20 | 21.2 KB | 38.5 KB | 48.9 KB | 185 KB | 620 KB | 669 KB | 10.4× | 2.05 KB |
| `sales_orgs` | 10 | 36.2 KB | 31.3 KB | 40.5 KB | 151 KB | 463 KB | 504 KB | 6.9× | 4.1 KB |
| `sales_orgs/templated` | 390 | 36.2 KB | 98.8 KB | 252 KB | 1.29 MB | 758 KB | 1.29 MB | 5.6× | 4.1 KB |
| `streaming_service` | 6 | 6.74 KB | 23.4 KB | 20.6 KB | 73.8 KB | 180 KB | 201 KB | 6.0× | 1.02 KB |
| `tags_n_roles` | 2 | 9.79 KB | 60.6 KB | 30.2 KB | 89.5 KB | 469 KB | 500 KB | 6.7× | 1.02 KB |
| `tax_preparer` | 66 | 4.39 KB | 16.5 KB | 58.3 KB | 257 KB | 97.8 KB | 257 KB | 4.7× | 1.02 KB |
| `verified_access` | 17 | 4.94 KB | 38.8 KB | 57.3 KB | 187 KB | 325 KB | 383 KB | 7.4× | 1.02 KB |
| `cbm/tinytodo` | 4 | 18.5 KB | 17.6 KB | 13.6 KB | 52.3 KB | 137 KB | 151 KB | 3.8× | 1.02 KB |
| `cbm/oopsla/tinytodo` | 4 | 18.5 KB | 17.6 KB | 13.6 KB | 52.3 KB | 137 KB | 151 KB | 3.8× | 1.02 KB |
| `cbm/oopsla/gdrive` | 5 | 11.5 KB | 15 KB | 13.2 KB | 46.4 KB | 95.3 KB | 109 KB | 3.6× | 1.02 KB |
| `cbm/oopsla/github` | 8 | 14 KB | 18.5 KB | 17.9 KB | 65.2 KB | 216 KB | 234 KB | 6.6× | 1.02 KB |
| `cbm/generated/access_control` | 7 | 5.22 KB | 16.8 KB | 13.1 KB | 46.6 KB | 86.6 KB | 99.8 KB | 3.9× | 512 B |
| `cbm/generated/api_gateway` | 7 | 4.66 KB | 17.3 KB | 13.9 KB | 49.3 KB | 82.9 KB | 96.9 KB | 3.8× | 1.02 KB |
| `cbm/generated/cdn_edge` | 6 | 6.47 KB | 15.4 KB | 14 KB | 52.2 KB | 82 KB | 96.1 KB | 3.7× | 1.02 KB |
| `cbm/generated/cicd` | 8 | 7.3 KB | 21.3 KB | 18.1 KB | 66.1 KB | 119 KB | 137 KB | 4.2× | 1.02 KB |
| `cbm/generated/cloud_infra` | 7 | 8.11 KB | 19.7 KB | 18.4 KB | 66 KB | 110 KB | 129 KB | 4.0× | 1.02 KB |
| `cbm/generated/data_platform` | 10 | 7.02 KB | 24.4 KB | 24 KB | 81.8 KB | 143 KB | 167 KB | 4.5× | 1.02 KB |
| `cbm/generated/database_acl` | 10 | 10.4 KB | 21.9 KB | 22.7 KB | 80.4 KB | 158 KB | 181 KB | 4.9× | 1.02 KB |
| `cbm/generated/decimal_simple` | 5 | 5.22 KB | 13.7 KB | 11.5 KB | 42.8 KB | 67.9 KB | 79.4 KB | 3.6× | 512 B |
| `cbm/generated/deeply_nested` | 8 | 5.22 KB | 21.8 KB | 21.4 KB | 73.7 KB | 122 KB | 143 KB | 4.5× | 2.05 KB |
| `cbm/generated/duration_datetime` | 6 | 5.22 KB | 15.7 KB | 12.7 KB | 43.7 KB | 79.4 KB | 92.1 KB | 3.8× | 512 B |
| `cbm/generated/financial` | 9 | 7.3 KB | 20.1 KB | 20.4 KB | 71.9 KB | 122 KB | 142 KB | 4.4× | 1.02 KB |
| `cbm/generated/gaming` | 8 | 7.3 KB | 20.6 KB | 17.2 KB | 61.4 KB | 117 KB | 134 KB | 4.2× | 1.02 KB |
| `cbm/generated/healthcare` | 9 | 7.3 KB | 24.9 KB | 21.4 KB | 72.6 KB | 121 KB | 142 KB | 3.8× | 1.02 KB |
| `cbm/generated/iot_platform` | 8 | 7.3 KB | 18.6 KB | 17.1 KB | 63.1 KB | 111 KB | 129 KB | 4.3× | 1.02 KB |
| `cbm/generated/ip_complex` | 8 | 6.74 KB | 21.3 KB | 17.7 KB | 65 KB | 118 KB | 136 KB | 4.2× | 1.02 KB |
| `cbm/generated/ip_simple` | 5 | 4.66 KB | 16.2 KB | 11.5 KB | 41.8 KB | 65.2 KB | 76.8 KB | 3.1× | 512 B |
| `cbm/generated/k8s_policies` | 10 | 7.3 KB | 24.4 KB | 24.9 KB | 86.5 KB | 147 KB | 172 KB | 4.6× | 1.02 KB |
| `cbm/generated/many_policies` | 50 | 4.66 KB | 82.7 KB | 60.9 KB | 213 KB | 450 KB | 511 KB | 5.1× | 256 B |
| `cbm/generated/nested_attrs` | 6 | 6.74 KB | 17.3 KB | 16.9 KB | 58.2 KB | 88.1 KB | 105 KB | 3.7× | 1.02 KB |
| `cbm/generated/rbac_deep` | 8 | 10.6 KB | 18.4 KB | 13.7 KB | 52.5 KB | 112 KB | 126 KB | 3.9× | 1.02 KB |
| `cbm/generated/trading` | 8 | 6.74 KB | 21.3 KB | 17.5 KB | 63.4 KB | 110 KB | 127 KB | 3.9× | 1.02 KB |
| `cbm/generated/warehouse` | 10 | 7.3 KB | 22.8 KB | 23.4 KB | 79.6 KB | 157 KB | 180 KB | 5.2× | 1.02 KB |
<!-- memory-table:end -->

Observations on the tables (`figures/bench-memory-ranked.png` draws the live heap of
the first table and the bytes allocated per authorization; the high-water marks are only in the
tables):

- Policies: the set `UncheckedPolicySet::from_bytes` loads from the full artifact has a
  live heap 1.8× (`cbm/oopsla/github`, 10.9 KB against 19.5 KB) to 12.7×
  (`hotel_chains/templated`, 124 KB against 1.57 MB) smaller than
  cedar-policy's set parsed from the text, median 4.9×; `scope_eq` is 8.0× (342 B against 2.73 KB). cedar-policy's set from
  protobuf is 0.47× (`hotel_chains/templated`) to 1.17× (`cbm/generated/ip_complex`) the size of the set from the text; it is below 0.7× on the three cases with templates.
- cedarx's live heap is larger than its artifact, up to 9.9× on
  `doc_sharing` (333 KB against 33.8 KB): the loader decodes each instruction
  into an `Op` of 40 bytes and a stack height of 4 bytes, so the 7100
  instructions of `doc_sharing` take 312 KB of its 333 KB, and the 13701 of `large_context`
  603 KB of its 613 KB. The artifact encodes an instruction in a few bytes. On
  `tax_preparer` the 39 instructions take 1.72 KB of its 27.2 KB.
- The decision kind is larger than the full kind on 49 cases, smaller on
  5 and the same on one (`cbm/generated/warehouse`). It is largest relative to the full kind on `k8s_authz` (70.8 KB against 37.7 KB, 1.9×) and smallest on `guard_flag_true` (0.35×); the other smaller cases are `iot_fleet`, `streaming_service`, `cbm/oopsla/github` and `cbm/generated/healthcare`.
- The high-water mark of loading the policies: cedar-policy's parse of the text
  reaches 10.8× (`large_hierarchy`, 1.92 MB against 178 KB) to 128× (`scope_eq`,
  63.4 KB for one policy against 494 B) the high-water mark of the cedarx load,
  median 27.2×; `large_context` reaches 17.9 MB to keep 4.02 MB. cedarx's load
  reaches at most 1.45× its live heap (`hierarchy_in`, 500 B
  against 344 B), median 1.18×.
- Entities, with no schema: the store is 6.0× (`cbm/oopsla/tinytodo`, 290 KB
  against 1.75 MB) to 18.3× (`verified_access`) smaller than cedar-policy's
  `Entities` from protobuf, median 12.0×; on `large_hierarchy` (6223 entities)
  1.53 MB against 22.9 MB. `UncheckedStore::from_json` and `UncheckedStore::from_protobuf` build
  the same store, so the same live bytes. During the load, cedar-policy from
  protobuf reaches 5.9× (`cbm/oopsla/gdrive`) to 23.3× (`scope_eq`) the
  high-water mark of `UncheckedStore::from_protobuf`, median 12.1×; `large_hierarchy`
  32.6 MB against 3.66 MB. cedarx from JSON reaches more than from protobuf
  on every case (`cbm/oopsla/gdrive` 489 KB against 345 KB), since it parses the
  text first.
- With validation, cedarx holds 3.6× (`tags_n_roles`) to 13.8× (`large_hierarchy`, where the entities are most of it) less than cedar-policy, median
  6.4×. cedar-policy's `Schema` is 3.6× (`large_context`, 11.7 KB against 3.25 KB) to 8.6×
  (`doc_sharing`, 29.5 KB against 3.45 KB) the compiled schema.
- Authorization, steady state: cedar-policy's `is_authorized` makes 15
  (`abac_when`) to 5957 (`doc_sharing`) allocations per request, median 100,
  of 2.23 KB to 883 KB (median 16.3 KB), and reaches 864 B to 43.1 KB above the loaded state.
  cedarx's `is_authorized` makes 0.15 (`cbm/generated/cloud_infra`) to 3.50 (`cbm/generated/many_policies`)
  allocations per request, 3 B to 235 B: the vectors of the `Response`, which
  are empty and do not allocate when no policy is determining or erroring.
  `is_authorized_into` with a reused `Response` and `decide` make none on every
  case. The first pass, which creates the `Vm` and grows its buffers, reaches
  88 B (`scope_eq`) to 1.04 KB (`ops`) above the loaded state.
- An `UncheckedSession` allocates more per request than `is_authorized` on packed
  requests on 10 cases (`ops` 6.38 against 2.46; `verified_access` 3.92 against
  0.86; `large_context` 3.00 against 1.00; `bank_transfers`, `clinical_records`, `saas_tenants` and `tax_preparer`; and by 0.01
  allocations per request on `cbm/generated/nested_attrs`, `rbac_deep` and `trading`). The cause is the repack, which converts the context into
  scratch records it keeps (`fill_record`, `cedarx/src/value.rs`), which it
  truncates to the request's context and fills again: a field dropped by a
  smaller context is allocated again by the next larger one, and a field whose
  value changes kind is allocated again. Its first pass reaches 8.05 KB on
  `large_context`, the packed 41-field context and its scratch.
- Requests: `Request::new` with no schema allocates 408 B on every case; the
  clones of its parts share their heap parts with the originals through `Arc`s,
  so this is not the size of the request. With the schema it allocates 768 B to
  38.5 KB (`large_context`). A packed request has 112 B (`scope_eq`) to 7.87 KB
  (`large_context`) live, median 642 B, more than the 408 B of `Request::new` on
  38 cases; the two do not count the same thing, since the packed request owns
  every byte of its context.
- Validation (offline), on the 55 cases: cedar-policy's `Validator::new` holds 4.39 KB (`abac_when`) to 36.2 KB (`sales_orgs`) live, median 6.74 KB, and `Validator::validate` in strict mode reaches 5.83 KB (`scope_eq`) to 650 KB (`doc_sharing`) above that, median 23.4 KB. The `cedarc` library's `compile_artifact` for the full program reaches 12.0 KB (`scope_eq`) to 12.9 MB (`doc_sharing`), median 158 KB, which is 1.2× (`hierarchy_in`) to 50.2× (`k8s_authz`) the `Validator`'s live bytes plus the `validate` peak, median 4.7×; it is above 20× on two cases (`large_context` 38.8×, `k8s_authz` 50.2×) and below 2× on three (`scope_eq`, `hierarchy_in`, `abac_when`); on the 22 `cbm/generated` cases it is 3.1× to 5.2×. These ratios compare different work: `compile_artifact` also types the policies and compiles them, which `validate` does not, and `cedarc` has no entry point that only validates, so the ratio is not the cost of validation alone. Including the decoding of cedar-policy's schema and policy set that `cedarc` does first (*input*, 13.2 KB to 6.14 MB, median 80.4 KB), the total peak is 1.51× to 51.1× the same base.
- In every pair of the tables, cedarx uses less memory than cedar-policy, with
  two exceptions, and neither is a per-request cost. The first pass of a
  `UncheckedSession` on `verified_access` reaches 4.08 KB against 3.88 KB for
  cedar-policy; that peak is mostly the state the `UncheckedSession` creates once and keeps
  across requests (its `Vm` and scratch records), not a cost per request. The other is the request, where the two columns
  do not measure the same thing. The chart draws the live heap after loading and
  the bytes allocated per authorization in the second pass, so neither
  exception appears in it.

### 6.4 The `turbo` and `turbo-memo` builds

The tables above are of the default build, the verified kernel. The Cargo features `turbo` and
`turbo-memo` of `cedarx` (`cedarx/README.md`; `BYTECODE_DESIGN.md` §7.6 for what is proved and
what is trusted) replace the entity index lookups by versions verified in Verus against the same
specification, and `turbo-memo` adds per-run memos of the lookups on the stores where its gate
expects them to pay. The tables compare the three builds on the 55 cases. It is generated by
`cedarx/scripts/turbo_table.py --write-design`, which builds `examples/kbench.rs` for each, runs
the three binaries alternately pinned to core 31, and writes the rows to `figures/turbo-rows.json`;
`cedarx/scripts/turbo_chart.py` draws, for each loader, `figures/bench-turbo-ranked.png` and
`figures/bench-turbo-scaling.png` (`bench-turbo-optims-*` for `from_bytes_with`), each as
PNG and PDF, from those rows. The times are not the same run as the table of §6 (`kbench` is the
minimum of rounds, `bench` the mean of one measurement), so the default column differs from the
Rust columns of §6, and the full columns run `is_authorized_into`, which reuses the response. A ratio within 3% of 1 is not distinguishable from the placement
of code (`BYTECODE_DESIGN.md` §6.7).

<!-- turbo-table:begin -->
Measured 2026-12-12 on one AMD EPYC 9R14, by `cedarx/scripts/turbo_table.py`: 4 invocations
of `examples/kbench.rs` per build, alternating the builds, each the minimum over 10 rounds of
100 ms, pinned to core 31. The builds are the default kernel, `turbo`
and `turbo-memo` (which includes `turbo`). Mean ns per request on the same requests as the
authorization table above; the ratio is the build's time over the default build's, so a
ratio below 1 is faster than the default build. The decision columns run `decide` on the
decision program, the full columns `is_authorized_into` on the full program.

Sets loaded by `from_bytes`:

| case | entities | policies | decision: default | turbo | turbo / default | turbo-memo | turbo-memo / default | turbo-memo / turbo | full: default | turbo | turbo / default | turbo-memo | turbo-memo / default | turbo-memo / turbo |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 1 | 1 | 28.4 | 28.4 | 1.000 | 29.0 | 1.021 | 1.021 | 35.5 | 35.6 | 1.003 | 35.5 | 1.000 | 0.997 |
| `hierarchy_in` | 7 | 1 | 41.7 | 38.2 | 0.916 | 38.9 | 0.933 | 1.018 | 48.5 | 45.4 | 0.936 | 45.7 | 0.942 | 1.007 |
| `abac_when` | 2 | 1 | 61.4 | 61.2 | 0.997 | 61.2 | 0.997 | 1.000 | 70.8 | 70.9 | 1.001 | 69.7 | 0.984 | 0.983 |
| `acl_scan` | 1 | 20 | 41.2 | 41.2 | 1.000 | 41.8 | 1.015 | 1.015 | 51.8 | 51.7 | 0.998 | 52.1 | 1.006 | 1.008 |
| `large_context` | 1 | 100 | 58001.3 | 56621.7 | 0.976 | 56616.1 | 0.976 | 1.000 | 60161.1 | 58970.2 | 0.980 | 58045.3 | 0.965 | 0.984 |
| `large_hierarchy` | 6223 | 100 | 15065.9 | 14482.3 | 0.961 | 14464.9 | 0.960 | 0.999 | 15128.2 | 14794.8 | 0.978 | 14723.6 | 0.973 | 0.995 |
| `bank_transfers` | 52 | 19 | 226.0 | 218.4 | 0.966 | 221.5 | 0.980 | 1.014 | 372.0 | 359.4 | 0.966 | 363.4 | 0.977 | 1.011 |
| `clinical_records` | 49 | 14 | 217.5 | 202.4 | 0.931 | 205.8 | 0.946 | 1.017 | 341.3 | 324.3 | 0.950 | 322.3 | 0.944 | 0.994 |
| `doc_sharing` | 101 | 406 | 586.0 | 553.6 | 0.945 | 537.4 | 0.917 | 0.971 | 1312.0 | 1252.8 | 0.955 | 1201.6 | 0.916 | 0.959 |
| `guard_flag_false` | 19 | 20 | 468.6 | 475.7 | 1.015 | 454.2 | 0.969 | 0.955 | 522.4 | 539.3 | 1.032 | 513.5 | 0.983 | 0.952 |
| `guard_flag_true` | 19 | 20 | 275.8 | 268.2 | 0.972 | 244.7 | 0.887 | 0.912 | 1043.8 | 1028.4 | 0.985 | 927.5 | 0.889 | 0.902 |
| `guard_has_role` | 19 | 20 | 951.8 | 920.0 | 0.967 | 799.2 | 0.840 | 0.869 | 1042.3 | 1010.5 | 0.969 | 879.4 | 0.844 | 0.870 |
| `guard_ip_range` | 19 | 20 | 486.9 | 491.6 | 1.010 | 478.4 | 0.983 | 0.973 | 639.1 | 640.7 | 1.003 | 625.6 | 0.979 | 0.976 |
| `guard_middle` | 19 | 20 | 501.3 | 498.9 | 0.995 | 479.8 | 0.957 | 0.962 | 544.1 | 546.5 | 1.004 | 523.9 | 0.963 | 0.959 |
| `guard_or_reads` | 19 | 20 | 1447.5 | 1381.9 | 0.955 | 1274.2 | 0.880 | 0.922 | 1903.6 | 1821.9 | 0.957 | 1658.0 | 0.871 | 0.910 |
| `guard_scope_in` | 19 | 20 | 654.5 | 619.3 | 0.946 | 550.0 | 0.840 | 0.888 | 755.3 | 714.8 | 0.946 | 643.1 | 0.851 | 0.900 |
| `guard_three` | 19 | 20 | 811.0 | 792.0 | 0.977 | 767.4 | 0.946 | 0.969 | 873.0 | 844.9 | 0.968 | 829.3 | 0.950 | 0.982 |
| `hotel_chains` | 22 | 6 | 159.1 | 156.2 | 0.982 | 141.2 | 0.887 | 0.904 | 227.9 | 224.4 | 0.985 | 193.7 | 0.850 | 0.863 |
| `hotel_chains/templated` | 22 | 384 | 361.1 | 355.6 | 0.985 | 355.3 | 0.984 | 0.999 | 1796.3 | 1772.0 | 0.986 | 1727.7 | 0.962 | 0.975 |
| `iot_fleet` | 53 | 23 | 160.2 | 151.6 | 0.946 | 154.7 | 0.966 | 1.020 | 240.8 | 234.8 | 0.975 | 238.5 | 0.990 | 1.016 |
| `k8s_authz` | 62 | 24 | 372.3 | 344.3 | 0.925 | 319.8 | 0.859 | 0.929 | 522.7 | 499.0 | 0.955 | 470.9 | 0.901 | 0.944 |
| `ops` | 15 | 37 | 106.0 | 102.6 | 0.968 | 105.4 | 0.994 | 1.027 | 1689.6 | 1692.5 | 1.002 | 1503.8 | 0.890 | 0.889 |
| `saas_tenants` | 67 | 20 | 142.4 | 131.4 | 0.923 | 133.6 | 0.938 | 1.017 | 476.6 | 449.2 | 0.943 | 421.9 | 0.885 | 0.939 |
| `sales_orgs` | 24 | 10 | 109.9 | 105.6 | 0.961 | 107.0 | 0.974 | 1.013 | 150.4 | 144.4 | 0.960 | 137.6 | 0.915 | 0.953 |
| `sales_orgs/templated` | 24 | 390 | 251.4 | 249.4 | 0.992 | 251.3 | 1.000 | 1.008 | 1512.3 | 1519.1 | 1.004 | 1498.8 | 0.991 | 0.987 |
| `streaming_service` | 12 | 6 | 124.7 | 123.1 | 0.987 | 123.0 | 0.986 | 0.999 | 177.8 | 178.8 | 1.006 | 169.0 | 0.951 | 0.945 |
| `tags_n_roles` | 10 | 2 | 218.4 | 212.5 | 0.973 | 210.4 | 0.963 | 0.990 | 259.3 | 253.3 | 0.977 | 246.7 | 0.951 | 0.974 |
| `tax_preparer` | 6 | 66 | 363.4 | 347.6 | 0.957 | 346.3 | 0.953 | 0.996 | 473.5 | 466.7 | 0.986 | 463.1 | 0.978 | 0.992 |
| `verified_access` | 13 | 17 | 508.5 | 501.4 | 0.986 | 472.8 | 0.930 | 0.943 | 901.6 | 895.9 | 0.994 | 829.3 | 0.920 | 0.926 |
| `cbm/tinytodo` | 9 | 4 | 46.8 | 46.3 | 0.989 | 47.2 | 1.009 | 1.019 | 65.9 | 65.0 | 0.986 | 68.6 | 1.041 | 1.055 |
| `cbm/oopsla/tinytodo` | 160 | 4 | 139.9 | 134.8 | 0.964 | 135.2 | 0.966 | 1.003 | 165.3 | 157.8 | 0.955 | 158.8 | 0.961 | 1.006 |
| `cbm/oopsla/gdrive` | 305 | 5 | 199.1 | 193.7 | 0.973 | 192.5 | 0.967 | 0.994 | 247.7 | 240.7 | 0.972 | 244.0 | 0.985 | 1.014 |
| `cbm/oopsla/github` | 605 | 8 | 360.5 | 339.1 | 0.941 | 345.6 | 0.959 | 1.019 | 459.1 | 434.1 | 0.946 | 442.5 | 0.964 | 1.019 |
| `cbm/generated/access_control` | 47 | 7 | 65.9 | 63.1 | 0.958 | 66.9 | 1.015 | 1.060 | 218.6 | 209.7 | 0.959 | 194.1 | 0.888 | 0.926 |
| `cbm/generated/api_gateway` | 46 | 7 | 135.1 | 135.8 | 1.005 | 136.3 | 1.009 | 1.004 | 271.2 | 282.8 | 1.043 | 246.7 | 0.910 | 0.872 |
| `cbm/generated/cdn_edge` | 62 | 6 | 96.1 | 95.0 | 0.989 | 95.1 | 0.990 | 1.001 | 137.9 | 137.2 | 0.995 | 133.4 | 0.967 | 0.972 |
| `cbm/generated/cicd` | 63 | 8 | 98.6 | 95.6 | 0.970 | 95.4 | 0.968 | 0.998 | 155.3 | 151.1 | 0.973 | 149.0 | 0.959 | 0.986 |
| `cbm/generated/cloud_infra` | 108 | 7 | 90.7 | 90.6 | 0.999 | 90.6 | 0.999 | 1.000 | 110.0 | 111.8 | 1.016 | 110.1 | 1.001 | 0.985 |
| `cbm/generated/data_platform` | 63 | 10 | 110.0 | 106.1 | 0.965 | 106.1 | 0.965 | 1.000 | 193.3 | 189.2 | 0.979 | 188.9 | 0.977 | 0.998 |
| `cbm/generated/database_acl` | 64 | 10 | 132.4 | 127.7 | 0.965 | 127.4 | 0.962 | 0.998 | 239.5 | 233.6 | 0.975 | 231.0 | 0.965 | 0.989 |
| `cbm/generated/decimal_simple` | 47 | 5 | 92.9 | 89.4 | 0.962 | 90.4 | 0.973 | 1.011 | 107.1 | 102.3 | 0.955 | 104.9 | 0.979 | 1.025 |
| `cbm/generated/deeply_nested` | 60 | 8 | 253.9 | 239.9 | 0.945 | 241.2 | 0.950 | 1.005 | 311.3 | 295.8 | 0.950 | 295.1 | 0.948 | 0.998 |
| `cbm/generated/duration_datetime` | 47 | 6 | 91.8 | 89.0 | 0.969 | 90.8 | 0.989 | 1.020 | 159.2 | 155.4 | 0.976 | 151.6 | 0.952 | 0.976 |
| `cbm/generated/financial` | 63 | 9 | 103.3 | 99.8 | 0.966 | 99.6 | 0.964 | 0.998 | 152.3 | 145.5 | 0.955 | 147.6 | 0.969 | 1.014 |
| `cbm/generated/gaming` | 63 | 8 | 120.7 | 114.2 | 0.946 | 115.5 | 0.957 | 1.011 | 145.9 | 139.5 | 0.956 | 139.1 | 0.953 | 0.997 |
| `cbm/generated/healthcare` | 83 | 9 | 78.6 | 74.9 | 0.953 | 75.5 | 0.961 | 1.008 | 222.1 | 209.5 | 0.943 | 216.0 | 0.973 | 1.031 |
| `cbm/generated/iot_platform` | 63 | 8 | 67.9 | 67.2 | 0.990 | 67.2 | 0.990 | 1.000 | 131.6 | 126.0 | 0.957 | 128.3 | 0.975 | 1.018 |
| `cbm/generated/ip_complex` | 62 | 8 | 96.4 | 95.7 | 0.993 | 95.9 | 0.995 | 1.002 | 164.9 | 163.3 | 0.990 | 162.5 | 0.985 | 0.995 |
| `cbm/generated/ip_simple` | 46 | 5 | 83.7 | 84.4 | 1.008 | 84.8 | 1.013 | 1.005 | 147.8 | 148.8 | 1.007 | 147.8 | 1.000 | 0.993 |
| `cbm/generated/k8s_policies` | 80 | 10 | 126.8 | 126.4 | 0.997 | 126.1 | 0.994 | 0.998 | 182.5 | 176.3 | 0.966 | 179.1 | 0.981 | 1.016 |
| `cbm/generated/many_policies` | 46 | 50 | 210.2 | 207.1 | 0.985 | 167.4 | 0.796 | 0.808 | 1957.1 | 1951.5 | 0.997 | 1589.5 | 0.812 | 0.815 |
| `cbm/generated/nested_attrs` | 62 | 6 | 189.4 | 178.9 | 0.945 | 176.5 | 0.932 | 0.987 | 262.8 | 255.6 | 0.973 | 253.0 | 0.963 | 0.990 |
| `cbm/generated/rbac_deep` | 64 | 8 | 83.3 | 77.5 | 0.930 | 77.8 | 0.934 | 1.004 | 176.0 | 163.0 | 0.926 | 161.8 | 0.919 | 0.993 |
| `cbm/generated/trading` | 80 | 8 | 166.4 | 160.0 | 0.962 | 160.9 | 0.967 | 1.006 | 226.2 | 218.9 | 0.968 | 216.8 | 0.958 | 0.990 |
| `cbm/generated/warehouse` | 63 | 10 | 126.1 | 120.3 | 0.954 | 119.9 | 0.951 | 0.997 | 222.6 | 208.4 | 0.936 | 213.9 | 0.961 | 1.026 |

Summary over the 55 cases, ratio over the default build; *faster* and *slower* are more than 3% below and above 1 (the last two rows are the ratio over `turbo`, not over the default build):

| build and program | geometric mean | faster | within 3% | slower |
|---|---:|---:|---:|---:|
| turbo, decision | 0.969 | 30 | 25 | 0 |
| turbo, full | 0.975 | 24 | 29 | 2 |
| turbo-memo, decision | 0.956 | 33 | 22 | 0 |
| turbo-memo, full | 0.947 | 35 | 19 | 1 |
| turbo-memo over turbo, decision | 0.986 | 11 | 43 | 1 |
| turbo-memo over turbo, full | 0.971 | 17 | 36 | 2 |

Sets loaded by `from_bytes_with`:

| case | entities | policies | decision: default | turbo | turbo / default | turbo-memo | turbo-memo / default | turbo-memo / turbo | full: default | turbo | turbo / default | turbo-memo | turbo-memo / default | turbo-memo / turbo |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 1 | 1 | 24.6 | 24.9 | 1.012 | 25.3 | 1.028 | 1.016 | 32.9 | 33.0 | 1.003 | 33.0 | 1.003 | 1.000 |
| `hierarchy_in` | 7 | 1 | 40.5 | 36.5 | 0.901 | 37.8 | 0.933 | 1.036 | 49.5 | 45.0 | 0.909 | 45.7 | 0.923 | 1.016 |
| `abac_when` | 2 | 1 | 53.5 | 52.2 | 0.976 | 53.0 | 0.991 | 1.015 | 63.7 | 62.5 | 0.981 | 63.0 | 0.989 | 1.008 |
| `acl_scan` | 1 | 20 | 36.8 | 37.1 | 1.008 | 37.7 | 1.024 | 1.016 | 49.3 | 49.4 | 1.002 | 49.5 | 1.004 | 1.002 |
| `large_context` | 1 | 100 | 49404.2 | 49902.6 | 1.010 | 49480.2 | 1.002 | 0.992 | 50006.3 | 50956.8 | 1.019 | 50439.2 | 1.009 | 0.990 |
| `large_hierarchy` | 6223 | 100 | 14169.5 | 13600.3 | 0.960 | 13395.5 | 0.945 | 0.985 | 14263.6 | 13863.4 | 0.972 | 13663.5 | 0.958 | 0.986 |
| `bank_transfers` | 52 | 19 | 213.0 | 210.9 | 0.990 | 206.7 | 0.970 | 0.980 | 350.7 | 343.9 | 0.981 | 344.9 | 0.983 | 1.003 |
| `clinical_records` | 49 | 14 | 203.6 | 189.1 | 0.929 | 188.2 | 0.924 | 0.995 | 322.4 | 299.9 | 0.930 | 303.6 | 0.942 | 1.012 |
| `doc_sharing` | 101 | 406 | 555.4 | 513.5 | 0.925 | 496.8 | 0.894 | 0.967 | 1218.2 | 1177.1 | 0.966 | 1111.1 | 0.912 | 0.944 |
| `guard_flag_false` | 19 | 20 | 411.5 | 411.4 | 1.000 | 401.3 | 0.975 | 0.975 | 463.7 | 465.2 | 1.003 | 452.6 | 0.976 | 0.973 |
| `guard_flag_true` | 19 | 20 | 235.5 | 230.4 | 0.978 | 219.4 | 0.932 | 0.952 | 912.6 | 892.6 | 0.978 | 826.9 | 0.906 | 0.926 |
| `guard_has_role` | 19 | 20 | 898.6 | 866.1 | 0.964 | 745.0 | 0.829 | 0.860 | 986.6 | 948.2 | 0.961 | 821.2 | 0.832 | 0.866 |
| `guard_ip_range` | 19 | 20 | 463.5 | 459.5 | 0.991 | 447.8 | 0.966 | 0.975 | 599.7 | 601.5 | 1.003 | 589.3 | 0.983 | 0.980 |
| `guard_middle` | 19 | 20 | 431.0 | 425.9 | 0.988 | 417.6 | 0.969 | 0.981 | 471.1 | 473.1 | 1.004 | 459.3 | 0.975 | 0.971 |
| `guard_or_reads` | 19 | 20 | 1392.8 | 1329.8 | 0.955 | 1225.1 | 0.880 | 0.921 | 1828.6 | 1743.0 | 0.953 | 1598.8 | 0.874 | 0.917 |
| `guard_scope_in` | 19 | 20 | 629.0 | 592.3 | 0.942 | 515.3 | 0.819 | 0.870 | 726.1 | 697.6 | 0.961 | 606.4 | 0.835 | 0.869 |
| `guard_three` | 19 | 20 | 679.9 | 676.0 | 0.994 | 651.3 | 0.958 | 0.963 | 726.9 | 727.5 | 1.001 | 701.7 | 0.965 | 0.965 |
| `hotel_chains` | 22 | 6 | 149.5 | 144.8 | 0.969 | 134.9 | 0.902 | 0.932 | 215.9 | 211.9 | 0.981 | 185.0 | 0.857 | 0.873 |
| `hotel_chains/templated` | 22 | 384 | 361.6 | 356.3 | 0.985 | 352.5 | 0.975 | 0.989 | 941.6 | 879.7 | 0.934 | 897.2 | 0.953 | 1.020 |
| `iot_fleet` | 53 | 23 | 153.0 | 143.0 | 0.935 | 143.5 | 0.938 | 1.003 | 225.8 | 216.7 | 0.960 | 220.4 | 0.976 | 1.017 |
| `k8s_authz` | 62 | 24 | 351.4 | 322.1 | 0.917 | 299.5 | 0.852 | 0.930 | 510.5 | 468.9 | 0.919 | 440.9 | 0.864 | 0.940 |
| `ops` | 15 | 37 | 99.2 | 96.3 | 0.971 | 96.7 | 0.975 | 1.004 | 1583.4 | 1579.5 | 0.998 | 1429.3 | 0.903 | 0.905 |
| `saas_tenants` | 67 | 20 | 135.0 | 124.6 | 0.923 | 126.5 | 0.937 | 1.015 | 446.0 | 423.6 | 0.950 | 405.7 | 0.910 | 0.958 |
| `sales_orgs` | 24 | 10 | 100.9 | 98.3 | 0.974 | 98.1 | 0.972 | 0.998 | 137.2 | 136.8 | 0.997 | 129.8 | 0.946 | 0.949 |
| `sales_orgs/templated` | 24 | 390 | 249.1 | 248.1 | 0.996 | 248.7 | 0.998 | 1.002 | 438.2 | 439.4 | 1.003 | 442.1 | 1.009 | 1.006 |
| `streaming_service` | 12 | 6 | 116.6 | 115.3 | 0.989 | 114.5 | 0.982 | 0.993 | 167.7 | 170.4 | 1.016 | 162.8 | 0.971 | 0.955 |
| `tags_n_roles` | 10 | 2 | 213.4 | 210.7 | 0.987 | 204.1 | 0.956 | 0.969 | 252.9 | 250.8 | 0.992 | 241.6 | 0.955 | 0.963 |
| `tax_preparer` | 6 | 66 | 343.4 | 331.1 | 0.964 | 331.1 | 0.964 | 1.000 | 305.7 | 296.3 | 0.969 | 295.5 | 0.967 | 0.997 |
| `verified_access` | 13 | 17 | 465.0 | 460.3 | 0.990 | 433.2 | 0.932 | 0.941 | 826.8 | 813.4 | 0.984 | 757.5 | 0.916 | 0.931 |
| `cbm/tinytodo` | 9 | 4 | 43.7 | 43.0 | 0.984 | 44.0 | 1.007 | 1.023 | 60.3 | 59.8 | 0.992 | 62.7 | 1.040 | 1.048 |
| `cbm/oopsla/tinytodo` | 160 | 4 | 137.5 | 129.2 | 0.940 | 131.7 | 0.958 | 1.019 | 160.8 | 155.7 | 0.968 | 156.9 | 0.976 | 1.008 |
| `cbm/oopsla/gdrive` | 305 | 5 | 193.3 | 188.8 | 0.977 | 187.0 | 0.967 | 0.990 | 241.0 | 237.5 | 0.985 | 238.1 | 0.988 | 1.003 |
| `cbm/oopsla/github` | 605 | 8 | 349.9 | 328.7 | 0.939 | 332.3 | 0.950 | 1.011 | 439.1 | 423.2 | 0.964 | 421.4 | 0.960 | 0.996 |
| `cbm/generated/access_control` | 47 | 7 | 61.3 | 59.3 | 0.967 | 63.7 | 1.039 | 1.074 | 196.2 | 187.7 | 0.957 | 180.1 | 0.918 | 0.960 |
| `cbm/generated/api_gateway` | 46 | 7 | 118.7 | 118.9 | 1.002 | 119.0 | 1.003 | 1.001 | 242.0 | 243.2 | 1.005 | 226.8 | 0.937 | 0.933 |
| `cbm/generated/cdn_edge` | 62 | 6 | 89.2 | 89.5 | 1.003 | 89.6 | 1.004 | 1.001 | 127.9 | 129.7 | 1.014 | 126.5 | 0.989 | 0.975 |
| `cbm/generated/cicd` | 63 | 8 | 91.4 | 88.7 | 0.970 | 89.0 | 0.974 | 1.003 | 144.0 | 140.8 | 0.978 | 138.1 | 0.959 | 0.981 |
| `cbm/generated/cloud_infra` | 108 | 7 | 84.6 | 85.8 | 1.014 | 85.2 | 1.007 | 0.993 | 104.3 | 100.1 | 0.960 | 104.2 | 0.999 | 1.041 |
| `cbm/generated/data_platform` | 63 | 10 | 101.7 | 99.4 | 0.977 | 98.3 | 0.967 | 0.989 | 177.3 | 177.4 | 1.001 | 171.3 | 0.966 | 0.966 |
| `cbm/generated/database_acl` | 64 | 10 | 119.0 | 114.6 | 0.963 | 114.1 | 0.959 | 0.996 | 212.4 | 207.6 | 0.977 | 205.6 | 0.968 | 0.990 |
| `cbm/generated/decimal_simple` | 47 | 5 | 86.4 | 83.7 | 0.969 | 84.7 | 0.980 | 1.012 | 100.2 | 97.7 | 0.975 | 97.7 | 0.975 | 1.000 |
| `cbm/generated/deeply_nested` | 60 | 8 | 230.1 | 223.8 | 0.973 | 225.6 | 0.980 | 1.008 | 288.9 | 280.8 | 0.972 | 279.2 | 0.966 | 0.994 |
| `cbm/generated/duration_datetime` | 47 | 6 | 85.2 | 84.0 | 0.986 | 85.4 | 1.002 | 1.017 | 149.7 | 147.9 | 0.988 | 145.1 | 0.969 | 0.981 |
| `cbm/generated/financial` | 63 | 9 | 95.4 | 93.6 | 0.981 | 93.5 | 0.980 | 0.999 | 139.8 | 136.0 | 0.973 | 137.4 | 0.983 | 1.010 |
| `cbm/generated/gaming` | 63 | 8 | 110.6 | 104.8 | 0.948 | 104.0 | 0.940 | 0.992 | 135.0 | 127.6 | 0.945 | 127.7 | 0.946 | 1.001 |
| `cbm/generated/healthcare` | 83 | 9 | 72.7 | 69.6 | 0.957 | 69.3 | 0.953 | 0.996 | 201.9 | 196.1 | 0.971 | 191.5 | 0.948 | 0.977 |
| `cbm/generated/iot_platform` | 63 | 8 | 64.2 | 64.4 | 1.003 | 64.4 | 1.003 | 1.000 | 121.7 | 122.4 | 1.006 | 118.4 | 0.973 | 0.967 |
| `cbm/generated/ip_complex` | 62 | 8 | 92.4 | 92.8 | 1.004 | 92.5 | 1.001 | 0.997 | 154.5 | 155.0 | 1.003 | 153.8 | 0.995 | 0.992 |
| `cbm/generated/ip_simple` | 46 | 5 | 78.1 | 78.0 | 0.999 | 78.9 | 1.010 | 1.012 | 140.0 | 140.1 | 1.001 | 140.4 | 1.003 | 1.002 |
| `cbm/generated/k8s_policies` | 80 | 10 | 117.7 | 116.4 | 0.989 | 115.9 | 0.985 | 0.996 | 168.5 | 166.0 | 0.985 | 165.6 | 0.983 | 0.998 |
| `cbm/generated/many_policies` | 46 | 50 | 195.8 | 180.9 | 0.924 | 152.5 | 0.779 | 0.843 | 1822.8 | 1703.3 | 0.934 | 1355.9 | 0.744 | 0.796 |
| `cbm/generated/nested_attrs` | 62 | 6 | 167.0 | 162.3 | 0.972 | 161.3 | 0.966 | 0.994 | 242.0 | 233.2 | 0.964 | 229.0 | 0.946 | 0.982 |
| `cbm/generated/rbac_deep` | 64 | 8 | 79.3 | 73.7 | 0.929 | 74.6 | 0.941 | 1.012 | 159.8 | 151.3 | 0.947 | 145.9 | 0.913 | 0.964 |
| `cbm/generated/trading` | 80 | 8 | 154.2 | 149.2 | 0.968 | 149.8 | 0.971 | 1.004 | 207.8 | 206.8 | 0.995 | 205.6 | 0.989 | 0.994 |
| `cbm/generated/warehouse` | 63 | 10 | 114.4 | 109.0 | 0.953 | 108.6 | 0.949 | 0.996 | 201.0 | 189.2 | 0.941 | 189.0 | 0.940 | 0.999 |

Summary over the 55 cases, ratio over the default build; *faster* and *slower* are more than 3% below and above 1 (the last two rows are the ratio over `turbo`, not over the default build):

| build and program | geometric mean | faster | within 3% | slower |
|---|---:|---:|---:|---:|
| turbo, decision | 0.971 | 23 | 32 | 0 |
| turbo, full | 0.977 | 20 | 35 | 0 |
| turbo-memo, decision | 0.957 | 29 | 25 | 1 |
| turbo-memo, full | 0.949 | 32 | 22 | 1 |
| turbo-memo over turbo, decision | 0.986 | 11 | 42 | 2 |
| turbo-memo over turbo, full | 0.972 | 20 | 33 | 2 |
<!-- turbo-table:end -->

Observations:

- Geometric mean over the 55 cases is in the summary under each table. On sets loaded by `from_bytes`, `turbo`
  takes 0.969 of the default build's time on the decision programs and 0.975 on the full programs, and `turbo-memo`
  0.956 and 0.947. With the load-time rewrites (`from_bytes_with` with `optimize: true`) the means are 0.971 and 0.977 for `turbo`,
  0.957 and 0.949 for `turbo-memo`. So `turbo-memo` saves about 4% to 5% on average, and `turbo`
  alone 2% to 3%.
- The gains are on the cases that look up entities. With `from_bytes`, `turbo-memo` takes 0.80 (`cbm/generated/many_policies`; 0.84 on `guard_has_role` and `guard_scope_in`) of the default build's time on the decision programs and 0.81 (`cbm/generated/many_policies`; 0.84 on `guard_has_role`, 0.85 on `hotel_chains`) on the full programs. With the rewrites it takes 0.78 (decision) and 0.74 (full) on `cbm/generated/many_policies`, and 0.82 and 0.83 on `guard_scope_in` and `guard_has_role` (decision). `hierarchy_in` is 0.92 (decision) and 0.94 (full) with `turbo` alone on `from_bytes`. The cases with 1 or 2 entities (`scope_eq`,
  `acl_scan`, `abac_when`) and the programs that run for most of their time in the dispatch loop
  (`large_context`) are within 3% of the default build.
- Rows above 1.03 over the default build: with `from_bytes`, `turbo` full on `guard_flag_false` (1.032) and `cbm/generated/api_gateway` (1.043) and `turbo-memo` full on `cbm/tinytodo` (1.041); with the rewrites, `turbo-memo` decision on `cbm/generated/access_control` (1.039) and `turbo-memo` full on `cbm/tinytodo` (1.040). No row is slower than
  1.05 on either loader.
- `turbo-memo` against `turbo` (the last column of each half): 0.80 (`cbm/generated/many_policies`, full, with the rewrites) to 1.07
  (`cbm/generated/access_control`, decision, with the rewrites). It is within 3% of 1 on 43 of the 55 cases for the decision programs and 36 for the full programs on `from_bytes` (summary table).
- The Lean theorems cover the default build, not the `turbo` builds. Each `turbo` lookup returns the same value as the kernel
  function it replaces, by the Verus contracts of `BYTECODE_DESIGN.md` §7.6, which add no model of the standard library; the
  main-crate code that calls the `turbo` functions is trusted. `cedarx/scripts/turbo_digest_check.sh`
  checks that the digest of the responses to every fixture request is equal with and without them.

## 7. Module layout

One Lake package, `spec/`, with four libraries of definitions and theorems (and the libraries `Tests`, `Bench` and `Cli` of its executables). Three are laid out like Cedar's
(`Cedar/Spec`, `Cedar/Validation`, `Cedar/Thm`): `CedarxSpec`, the bytecode,
its semantics and the Lean VM, which imports nothing from `CedarcSpec`
([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §8); `CedarcSpec`, the compiler and
the theorems about it, down to the VM
([`COMPILER_DESIGN.md`](COMPILER_DESIGN.md) §13); and `CedarzSpec`, the
symbolic VM on the programs of `CedarxSpec`, which imports nothing from
`CedarcSpec` either. The fourth, `CedarxProto`, restates cedar-spec's protobuf
decoder of entities; it is not a `module` library, since `CedarProto` is not
one. In each of the first three, the directories `Exec`, `Semantics` (not in `CedarzSpec`) and `Thm` have a root file
of the same name that imports the directory and describes its contents.
`Exec/` holds what runs and no theorem, and imports nothing from `Semantics/`
or `Thm/`.

These files are not `module`s: `CedarcSpec/Axioms.lean`, `CedarzSpec/Axioms.lean`, `CedarcSpec/OptPasses.lean` and
its four companions (`OptPassesBytecode`, `OptPassesFacts`, `OptPassesTransfer`, `OptPassesTree`), `CedarxSpec/Thm.lean`
and `CedarxSpec/Thm/VM.lean`, and in `CedarcSpec/Thm/`: `Thm.lean`, the top-level files (`Authorization`,
`CheckedAuthorization`, `Compilation`, `Compiler`, `Evaluation`, `MergedTyping`, `Relink`, `SchemaCheck`,
`SchemaDecode`, `SchemaDecompile`, `Size`, `Template`), `Authorization/{Normalize,PolicyCorrect,StepsP,TemplateCorrect}`,
`Compilation/*`, `Compiler/{CompileCorrect,EraseTyped,Safe,SafeGuard}`, `Evaluation/*`, `MergedTyping/Agree`, `Pass/*`,
`Program/Forward`, `Relink/Compile`, `SchemaDecompile/Decompile` and `Template/{Blocks,Compile,HasValidLink,Link,LinkTypes}`.
Most of them use Cedar's non-module theorems (`InstanceOfType`, `well_typed_is_sound`,
`typecheck_policy_is_sound`) or import a file that does. All other files of the three libraries,
including everything under `Exec/` and `Semantics/`, are `module`s.

The namespaces are `Cedarx` (`Cedarx.Packed`: the VM, the store, loading,
authorization, the wire format; `Cedarx.InstrSem`, `Cedarx.ProgSem`: the
semantics; `Cedarx.Simulate`: the VM proof; `Cedarx.Thm`), `Cedarc`
(`Cedarc.compilePolicySet` and the other entry points; `Cedarc.Merged`,
`Cedarc.Compiler`, `Cedarc.IR`, `Cedarc.Pass`, `Cedarc.FullPath`, `Cedarc.DecisionPath`; `Cedarc.Schema`,
the compiled schema; `Cedarc.Proof`, the lemmas; `Cedarc.Thm`, the top-level
theorems), `Cedarz` (the symbolic VM; `Cedarz.Thm`, its theorems) and
`Cedarx.Proto`.

    spec/
      README.md
      lakefile.lean            -- dep on Cedar; release build (-O3); libs CedarxSpec, CedarcSpec,
                               -- CedarxProto, CedarzSpec, Tests, Bench, Cli; exes cedarc, cedarc-dump,
                               -- cedarx-spec, cedarx-proto-check, cedarx-schema-check,
                               -- cedarx-template-check, cedarc-relink-bench, cedarc-factor-stats,
                               -- cedarc-merge-stats, cedarc-guard-stats, cedarz-spec, tests, bench
      lean-toolchain           -- leanprover/lean4:v4.36.0
      CedarxSpec.lean, CedarxSpec/   -- BYTECODE_DESIGN.md §8
      CedarcSpec.lean, CedarcSpec/   -- COMPILER_DESIGN.md §13
      CedarxProto.lean, CedarxProto/ -- BYTECODE_DESIGN.md §7.5
      CedarzSpec.lean, CedarzSpec/   -- README.md; symbolic-vm-design.md
      Cli/                     -- Cedarc.lean and Sha256.lean (cedarc), CedarxSpec.lean and Decode.lean (cedarx-spec:
                               -- run an artifact, compare with the spec), SchemaCheck.lean
                               -- (cedarx-schema-check: checkRequest/checkEntities against Cedar's
                               -- validation), ProtoCheck.lean (cedarx-proto-check), CedarzSpec.lean
                               -- (cedarz-spec: the symbolic VM against the VM)
                               -- CedarcDump.lean (cedarc-dump: the intermediate results of the Lean
                               -- cedarc, for the differential tests of the Rust cedarc),
                               -- FactorStats.lean, MergeStats.lean, GuardStats.lean (measurements
                               -- for COMPILER_PASSES.md §3)
                               -- RelinkBench.lean (cedarc-relink-bench: compileRelink against
                               -- compileArtifactH in one process; §6.2 times the Rust
                               -- cedarc's instead, cedarc/examples/relink_bench.rs)
      Tests/                   -- the test modules that Main.lean imports (Examples, ExtAndMore,
                               -- SchemaCheck, Artifact, Safe, Template, TemplateBlocks, ...), Differential
                               -- and Util (§5)
      Bench/Main.lean          -- native benchmark of the Lean VM
      scripts/cedarz_smoke.sh  -- cedarz-spec on four benchmark cases

    cedar-common/kernel/       -- crate cedar-common-kernel: Cedar's decimal, ip, datetime and duration
                               -- parsers on byte slices (src/ext), used by cedarc-kernel, cedarx-kernel
                               -- and the cedarx main crate; verus/verify.sh
    cedar-common/verif/        -- Lake package CedarCommonVerif: CommonKernel (the Aeneas translation)
                               -- and CommonProofs (each parser equal to Cedar's), required by
                               -- cedarc/verif, cedarx/verif and cedarz/verif
    cedarx/                    -- BYTECODE_DESIGN.md §8
    cedarz/                    -- symbolic-vm-design.md
    benches/                   -- the fixtures of §6; gen_domains.py, gen_large.py
    demo/                      -- demo.sh: the Rust VM, the Lean VM, cedar-policy and the Lean spec

## 8. Open work

Open work is tracked in the GitHub issues of the repository. A change touches one layer of §1.2 and its proof.

## 9. Templates

`cedarc` compiles each template to a block and writes the links of its input
in the links section of the artifact (`BYTECODE_DESIGN.md` §4.2), with the
link types section (section 2, `BYTECODE_DESIGN.md` §4.4); cedarx-spec and
cedarx run them, and the theorems of §3.1 cover them. A template with no slot
or no valid link is rejected at compile time (`hasSlot`, `hasValidLink`).
`cedarc relink` changes the links of an artifact without compiling the
policies again. `compileRelink_eq` (§3.1) says that its output is the artifact
a compile of the relinked input writes, when the artifact comes from an input
with templates and metadata with no section, every removed id is a link and
every added id is fresh. cedarz rejects an artifact with templates.

### 9.1 What a link is

<a id="def-link"></a>
**Definition 16 (Template and link).** A *template* (`Cedar.Spec.Template`) is
a policy whose principal scope or resource scope may name a slot: `== ?s`,
`in ?s`, or `is T in ?s`. The action scope and the condition cannot name a slot.
A *link* (`TemplateLinkedPolicy`) is a policy id, a template id and a slot
environment `SlotEnv`, a map from slots to entity uids. `Template.link?` writes
the policy of a link by replacing each slot in the two scopes by its uid.

The Cedar Lean spec defines authorization and validation on policies only. A template
is used there only for parsing, and Cedar's Lean package has no template
validator: `validate` takes static policies. The reference semantics of a
policy set with templates is therefore `isAuthorized` of the static policies
followed by the `link?` of each link, and a link is *valid* when the policy it
links to passes `validatePolicy` (`Exec/Policy.lean`): Cedar's
`typecheckPolicyWithEnvironments` with the `impossiblePolicy` error accepted,
the check `cedarc` makes on a static policy (§3.1). `validatePolicy` checks
each policy on its own, so the validity of a link does not depend on the other
policies of the set. A template is not rejected because it fails to typecheck
in some environments (`failEnvs`, §9.3); it is rejected only if it has no valid
link (`hasValidLink`, §9.4), and otherwise only its links are checked. Both
definitions are ours; the Cedar Lean spec does not state them.

Consequence of [Definition 16](#def-link): the typing of the condition, the action scope, the
classes of actions (§7 of `COMPILER_DESIGN.md`) and every typing decision about
the condition are the same for all links of a template. Only the tests of the
principal and resource scopes depend on the slot values, and, through the
entity type of the uid, the decision that a scope is dead in an environment
(`scopeFF`, `COMPILER_DESIGN.md` Definition 24).

### 9.2 The design: one block per template

The artifact holds the static program, one block per template, and a *links
section*: a table with one row per link, the link's policy id, its template,
and its slot uids. The links section is the critical section `0x8000_0001`
([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §4.2, §4.4), so a decoder that does
not know it rejects the artifact instead of dropping the links. Every template
of the input has a block, linked or not, so that a link added later has a
block to run. The header (the ids and effects of the policies) lists the links
after the static policies, the effect of a link being that of its template.

**The block and the slot tests.** The block of a template `t` is the program of
`trueified t` ([Definition 17](#def-failenvs): the slot tests replaced by `true`), compiled over
the environments outside `failEnvs t` (`envsLive`, `COMPILER_DESIGN.md` §1.4).
It does not depend on the slot values. For each link, cedarx-spec and cedarx evaluate the
link's slot tests on the request and the store: `principal == u`,
`principal in u` (equality, or `u` an ancestor of the principal), and the same
for the resource (`Cedarx.Packed.linkHolds`; in Rust `links::link_holds`, with
the kernel's `uid_eq` and the ancestor lookup of `op_in`). A link's status is
the block's status if every test holds, and `0` otherwise. The block runs at
most once per request per template, and only if some link of the template
holds. Every scope evaluates to a boolean without an error
(`scope_eval` for the principal and the resource scope, `action_bool` for the action scope), so the status of a
linked policy is that of `trueified t` when its tests hold and `0` otherwise,
with no typing (`link_stat`). The VM, the ISA, the decoder's `verify` and
cedarz's VM do not change. A link costs one comparison or one ancestor
lookup per request; on the decision kind cedarx reads only the links of the
buckets of the request (§9.5).

The static policies keep their per-environment pruning: their program is the
one `compilePolicySet` builds from them alone (`compileSetT_main`), and an
input without templates and links gives the bytes of `compileArtifact`
(`compileArtifactT_static`).

**The decision kind.** The decision program of the static policies has one
result slot, which does not say whether a static forbid holds. A decision
artifact with templates keeps that program as its main program, and its links
section adds the *forbids program*: `DecisionPath.codeOf` over every environment of the
static forbids with their effect set to `permit`, with the typings of `typePolicies`, `1` iff one of them is
satisfied. The block of a template is `DecisionPath.codeOf` over `envsLive` of
`trueified t` with effect `permit`, `1` iff it is satisfied. The VMs
(`combineDecision`, `authz::decide`) combine them: if the main program allows, allow iff no
forbid link is satisfied; if it denies, allow iff some permit link is
satisfied, no forbid link is, and the forbids program denies. Each of the
three is computed only if the decision still depends on it, in that order.
A search for a satisfied link of one effect (`anyLinkSat`,
`authz::any_link_sat`) skips the links of templates of the other effect, runs
a block only for a link that holds, runs each block at most once, and stops at
the first block that returns `1`; in cedarx it reads only the links of the
request's buckets (§9.5). The paths do not change, and
`DecisionPath.codeOf_exec` gives the three programs.

**Changing the links.** `cedarc relink` is the way to change the links of
an artifact:

    cedarc relink [--remove <id>]... <input.cepa> <schema.cesc> <links.pb> <output.cepa>

`<input.cepa>` is an artifact `cedarc` wrote, `<schema.cesc>` the compiled schema
of its schema (`cedarc --schema`), and `<links.pb>` a protobuf `PolicySet`
(what `cedar_policy::PolicySet::encode` writes) whose links are added, in
message order, after the kept ones; its templates are ignored, since a link
names a template of the artifact by id. From Rust, `cedarc::relink` takes the artifact, the compiled schema, the
links as the bytes of a protobuf `PolicySet` and the ids to remove
(`cedarx_integration::relink_bytes` encodes a `cedar_policy::PolicySet` for it). A relink removes the rows of the removed ids, checks
each added link with section 2 and the uid check of the `.cesc`, appends its
row, and writes the header, the links section and the links digest again. It
copies the policy table of the static policies, the main program, the
template blocks and the forbids program as bytes, and keeps the input hash and
the schema id of the metadata. It rejects a removed id that is not a link, an
added id that is already in the set or added twice, a self-link, an artifact
without section 2, and a compiled schema whose schema id is not the artifact's. Under the
hypotheses of `compileRelink_eq` (§3.1: an input with templates, metadata with
no section, removed ids that are links, fresh added ids), the
output is the artifact a compile of the static policies, the templates and
the new links writes, so the theorems of §3.1
cover it (`compileRelink_compiles`). Its cost is in §6.2.

**The identity of the set.** The hash in the metadata stays the SHA-256 of the
file `cedarc` compiled ([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §4.2). The
links section starts with the *links digest*, the SHA-256 of a canonical
encoding of the compiled rows (`Wire.linksDigestInput`: per row its id, its
template id, the number of uids and the uids, principal first). A relink and a
compile of the same links compute it from the same rows. Both are hashes of input data; no byte of the artifact
is hashed. The pair identifies the policy set, and a link change changes the
digest. The integrity of the bytes is left to the storage and the transport
(`BYTECODE_DESIGN.md` §4.3, "The integrity of the file").

**Known links.** `cedarc` accepts an input only if `linkValid` accepts every
link, which by `linkValid_iff` (§9.3) means that `validatePolicy` accepts the
linked policy, and only if every template has a slot (`hasSlot`) and a valid
link (`hasValidLink`).
`compilesT_accepted` and `acceptedT_compiles` (§3.1) state the accepted
inputs. `cedarc` reads Cedar's protobuf `PolicySet` with its own split
(`TInput.ofProto`): a link whose id equals its template id is a static policy
(Cedar's convention for a static policy in that message), every other template
is a template, and the other links are links. A link whose template is
missing or with an unbound slot is a compile error.

### 9.3 Typing a template, and the link check

A link is valid exactly when its linked policy passes `validatePolicy`. This
section gives a check for that which does most of its work once per template,
from data the compiler already computes for a static policy, and states what
is proved and tested about it.

The environments are the request environments of the schema
(`COMPILER_DESIGN.md` Definition 1). After linking, a slot in a scope gives a
*slot test* (`slotTest`): `v == u`, `v in u`, or the `v in u` of
`v is E && v in u` (`Scope.toExpr`), where `v` is `principal` or `resource`
and `u` is the slot's uid. In an environment where `v` has entity type `V`,
and for a valid `u` of type `T`, Cedar types `v == u` as `false` if `V ≠ T`
and as a boolean otherwise (`typeOfEq`), and `v in u` as `false` if `V` is not
a descendant type of `T` and as a boolean otherwise (`typeOfInₑ`). Neither
raises an error or adds a capability, so the type of a slot test depends only
on the environment and `T`.

<a id="def-failenvs"></a>
**Definition 17 (trueified, slotFF, failEnvs, envsLive).** The *trueified*
template `trueified id t` is the static policy with each slot test replaced by
`true` (`trueifyScope`): `== ?s` and `in ?s` become the unconstrained scope,
and `is E in ?s` becomes `is E`. For a link of `t` with slot environment `σ`,
`slotFF env t σ` holds when the principal's slot test is typed `false` in
`env`, or the resource's is and the principal scope and the action scope of
`trueified t` are typed as booleans in `env`. `failEnvs t schema` is the list
of environments of the schema in which `typecheckPolicy (trueified default t)` fails
(`failEnvs_spec`), and `envsLive t schema` the list of the others, in which it
succeeds (`envsLive_mem_iff_not_failEnvs`); the block of a template is built over `envsLive` (§9.4).

`Policy.toExpr` is `principal && (action && (resource && condition))`, and
`typeOfAnd` stops at a conjunct typed `false` on its left. So in an
environment where `slotFF env t σ` holds the linked policy is typed `false`,
and in the others it typechecks iff `trueified t` does (`typecheck_link`). The
second disjunct of `slotFF` needs the side condition because a `false`
resource test does not hide an error in front of it:
`permit(principal, action in [], resource == ?resource)` fails to typecheck in
every environment (`action in []` is `emptySetErr`), whatever the resource
slot. Writing out `typecheckPolicyWithEnvironments` on the linked policy gives
the check `linkValid t σ schema` (`linkValidWith (templateInfo t schema)`): the
link is valid iff

1. every slot of `t` is bound in `σ` to a uid that is valid in the schema
   (`slotsValid`, `slotUIDValid`): an action uid, or a uid of a declared entity
   type that is one of its members if the type is an enumeration;
2. `Cedar.Validation.checkEntities` accepts `trueified t`
   (`TemplateInfo.entitiesOk`);
3. `slotFF env t σ` holds for every `env` in `failEnvs t`.

Items 1 and 2 are `checkEntities` on the linked policy, split between the slot
uids and the rest. Item 3 is the typing in each environment. A link typed
`false` in every environment is accepted, as `validatePolicy` accepts an
impossible static policy. Item 2 and `failEnvs t` depend on the template only
and are computed once per template (`templateInfo`); item 1 and the `slotFF`
tests depend on the link, and `slotFF` on the slot uids through their entity
types only.

`failEnvs t` is read off the typing trees `policyTypings (trueified default
t)` (`failEnvsOf`), the trees `mergedIn` merges for a static policy, so
the cost is one typing per template, not one per link. The same trees give the
typing of the block (§9.4).

**Proved properties.** In `Thm/Template.lean` (namespace `Cedarc.Thm`), each
guarded in `Axioms.lean`, with the lemmas in `Thm/Template/LinkScopes.lean`
(the shapes of a linked scope) and `Thm/Template/Link.lean`:

```lean
theorem failEnvs_spec (t : Template) (schema : Schema) (env : TypeEnv) :
    env ∈ failEnvs t schema ↔
      env ∈ schema.environments ∧ ¬ ∃ tx, typecheckPolicy (trueified default t) env = .ok tx
theorem typecheck_link {schema : Schema} {t : Template} {id : PolicyID} {σ : SlotEnv}
    {p : Policy} {env : TypeEnv} (hp : t.link? id σ = .ok p) (hmem : env ∈ schema.environments)
    (hσ : slotsValid t σ schema = true) :
    (∃ tx, typecheckPolicy p env = .ok tx) ↔
      (∃ tx, typecheckPolicy (trueified default t) env = .ok tx) ∨ slotFF env t σ = true
theorem linkValid_iff {schema : Schema} {t : Template} {id : PolicyID} {σ : SlotEnv}
    {p : Policy} (hp : t.link? id σ = .ok p) :
    linkValid t σ schema = true ↔ validatePolicy p schema = .ok ()
theorem linkValid_iff_validate {schema : Schema} {t : Template} {id : PolicyID}
    {σ : SlotEnv} {p : Policy} (hp : t.link? id σ = .ok p) :
    linkValid t σ schema = true ↔
      validate [p] schema = .ok () ∨ validate [p] schema = .error (.impossiblePolicy p.id)
```

None has a hypothesis on the template. Since validity depends on a slot uid
through its validity and its entity type only, one candidate uid per entity
type is enough to test it.

**Tested properties.**

- `Tests/Template.lean` (five suites of `lake exe tests`), on a
  small schema and eight hand-written templates T1 to T8: `failEnvs` equals
  the filter of the environments by `typecheckPolicy` on each template, and
  `linkValid` equals `validatePolicy` on each link to the 10 candidate uids
  (100 links for the two templates with two slots). A third suite has the cases of the comparison with
  cedar-policy 4.16 below, a fourth the `action in []` case above (a ninth template, T9), and a fifth checks that
  `linkTypeCheck (linkTypes t schema)` equals `linkValid` on every link.
- `cedarx-template-check`, driven by `lean_link_check` in
  `cedarx-integration/tests/templates.rs`: on the cases of the benchmark set (§6), templates made from the static policies by replacing the uid of a
  `==`, `in` or `is … in` scope by a slot, each linked to one uid per entity
  type (for an enumeration, a member and a non-member), every action, and a
  uid of an undeclared type. It reports the number of templates and links, and
  the test asserts 0 differences between `linkValid` and `validatePolicy`. Only the cases
  with such a scope contribute templates.

`cedarc` checks the links of its input (§9.2) with `linkValidWith`, from one
`templateInfo` per template, instead of typing each linked policy.

**Templates and links accepted by cedar-policy.** cedar-policy 4.16, the Rust library cedarx
tests against, validates templates and links by its own rule. In
`cedar-policy-core-4.16.0`:

- `Validator::validate` (`src/validator.rs:121`) typechecks every template,
  linked or not. `Typechecker::typecheck_policy`
  (`src/validator/typecheck.rs:92`) types it in each environment and, within
  each, once per slot type that can make the scope true
  (`possible_slot_links`, `:278`): for `== ?s` the type `V` of the scope
  variable, for `in ?s` and `is E in ?s` the type `V` and each entity type
  that has `V` as a descendant. A failure in any of them is an error on the
  template.
- A template typed `false` in every environment gets the `impossiblePolicy`
  warning (`typecheck.rs:126`), not an error.
- On a link it checks only that the entity type of each slot uid is declared
  and, for an enumeration, that the uid is one of its members
  (`validate_slots`, `src/validator.rs:241`, and
  `validate_entity_types_in_slots`, `src/validator/rbac.rs:112`). It does not
  check the action ids, and it does not type the linked policy.

Since `V` is among the slot types tried, cedar-policy accepts a template iff
the entity checks pass on it and `failEnvs t` is empty, and then accepts every
link whose slot entity types are declared and whose slot uids of an enumeration
type are members. This is argued from the Rust
source, not proved.

`cedar_policy_templates` in `cedarx-integration/tests/templates.rs` runs cedar-policy and
`validatePolicy` on T1 to T8 and their 260 links (the schema written there:
`User` and `Admin` are the principal types of `read`, only `Admin` has `level`,
and `Color` is an enumeration of `"red"` and `"blue"`), and the two differ in
both directions. cedar-policy accepts the
links of `permit(principal is User in ?principal, action, resource) when {
true };` and `permit(principal, action, resource == ?resource) when { false };`
to `Action::"nope"` (not an action), whose linked policies `checkEntities`
rejects. Both reject the links of these templates to `Color::"green"` (not a
member of the enumeration `Color`). It rejects `permit(principal == ?principal, action == Action::"read",
resource) when { principal.level > 1 };`, where `read` has the principal types
`User` and `Admin` and only `Admin` has `level`, though its link to
`Admin::"a"` is a static policy that `validatePolicy` accepts: its scope
`principal == Admin::"a"` is typed `false` in the environments whose principal
is a `User`, and the condition is not typed there. On these
260 links, `validatePolicy` accepts 121. cedar-policy accepts 2 of the 8
templates (T4, T5) and 16 of their 20 links, 2 of which `validatePolicy`
rejects; the other 107 links that `validatePolicy` accepts are links of
templates cedar-policy rejects. The test prints these counts per template.

The reference is [Definition 16](#def-link), and not cedar-policy's rule or the
intersection of the two, so that `cedarc` and cedarx accept a link exactly
when they would accept the static policy it stands for; the correctness
theorems do not use validation, and the choice decides only which inputs are
accepted.

A check of a link outside the compile needs the data of items 1 and 3:
which uids are valid, and for each template the slot types it accepts. Item 2
is a property of the template and is checked by the compiler. `cedarc` writes
the accepted slot-type signatures of each template in section 2 (`linkTypes`,
`BYTECODE_DESIGN.md` §4.4), and `linkTypes_iff` (§3.1) proves that the table
plus item 1 is `linkValid`. The uid validity comes from the compiled schema:
`decodeSchema` reads the `.cesc` back, and `uidValidIn` on its tables is
`slotUIDValid` (`uidValidIn_iff`). `cedarc relink` uses both (§9.2).

### 9.4 Compiling a template, and the theorem

`compileSetT` (`COMPILER_DESIGN.md` §1.4) compiles the block of a template from
`trueified id t`, a static policy, so the leaves of the structured code stay
Cedar expressions and the expression compiler, the paths and the assembler
are used as they are. The block is compiled over `envsLive t schema`, the
environments of the schema in which `trueified default t` typechecks, from the
typing trees of §9.3; on `.full` with `FullPath.codeOf` and the merged typing
`mergedIn` over those environments, on `.decision` with `DecisionPath.codeOf`. Both
paths are proved for any list of environments (`FullPath.codeOf_exec`,
`DecisionPath.codeOf_exec`).

On a request of an environment of `failEnvs t`, the block never runs for a
valid link whose tests hold, since there are none: `slotFF` holds there (item
3 of §9.3), so a slot test in front of the condition is typed `false`, and a
test typed `false` is false on conforming inputs (`ff_unsat`). This is
`live_not_failEnvs`. So for a link whose tests hold, the request is in an
environment of `envsLive`, and the block computes the status of `trueified t`;
for a link whose tests do not hold, the linked policy's status is `0`
(`link_stat`).

`hasValidLink` (`Exec/Template.lean`) rejects a template with no valid link at
compile time, since such a template would sit in the set with no link ever
accepted. It tries `linkValidWith` on every slot environment over the
candidates `slotCandidates schema`: one uid per entity type that is not an
enumeration (with an eid used nowhere in the schema), every member of each
enumeration and every action; `hasValidLink_iff` proves that this finds a valid
link iff one exists.

The theorem is `authorization_correct_t` of §3.1: if `compileSetT` accepts the input `inp`
(its static policies `inp.statics`, its templates and its valid links, whose linked
policies are `lps`), then on a request and entities that conform to an environment of the schema
([Definition 9](#def-conform)) and are canonical ([Definition 10](#def-canonical)), with
`Store.ofEntities es = some store`, `isAuthorizedP` returns the response `isAuthorized` gives
on `inp.statics ++ lps`, or the VM runs out of memory. The proof (`Thm/Authorization/TemplateCorrect.lean`)
takes the main program from `compileSetT_main` and the proof of
`authorization_correct`; each block from `FullPath.codeOf_exec` (or `DecisionPath.codeOf_exec`) over
`envsLive`, the typing of `trueified t` from `mergedIn`, then
`assemble_correct` and the VM simulation as for the static program; the
statuses from `link_stat` and the bridge `linkHolds_iff` from `linkHolds` on
`Store.ofEntities es` to `linkTests`; and the response from `responseOf` on the
header and the concatenated statuses. On `.decision`, `DecisionPath.codeOf_exec` on the
forbids program and `combineDecision_correct`. In `cedarx/verif`, the same
chain runs through `link_statuses_spec` and `decode_policy_set_correct_t`
([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §7.4).

Besides the theorems, `Tests/TemplateBlocks.lean` compares the compiled set
with the static set `inp.statics ++ lps` compiled by `compilePolicySet` (the
linked set compiled as static policies), and the
Rust differential test compares cedarx with cedar-policy on the linked sets of
the three bench cases with templates (§5, §6).

### 9.5 Indexing the links

The paths index the policies pinned to a literal UID (`COMPILER_DESIGN.md`
§6.1, `jmpuid`); the links of a template are not, since the slot of a link is
not a literal of the artifact.

For `principal == ?s` and `principal in ?s`, a link applies to a request only
if `?s` is the request's principal or one of its ancestors; the same holds for
the resource. The decision kind of cedarx, and the full kind loaded with
`from_bytes_with` with `optimize: true`, read only the links that can hold for the `==`
tests; the full kind loaded with `from_bytes` and cedarx-spec still read every
link.

**The index** (`links::KLinkIndex`, built by `links::link_index` when
`PolicySet::load` decodes a decision set with templates, or a full set with
templates under `from_bytes_with` with `optimize: true`; the artifact does not change).
`uid_hash` hashes the bytes `mem::uid_eq` compares: their first and their last
8 bytes (the type length and the start of the type, and the end of the entity
id), each read as a `u64` and reduced modulo `HASH_MOD`; a key of fewer than 8 bytes hashes to its length. A link whose template tests
`principal == ?s` and `resource == ?r` is in the bucket of `pair_hash` of the
two slot hashes in the table `bb`; one that tests `principal == ?s` only is in
the bucket of its principal hash in `pb`; one that tests `resource == ?r` only
is in `rb`; every other link (both tests `in` or absent) is in `rest`. Each
table has as many buckets as the links it holds (one if none). `authz::decide`
hashes the request's principal and resource once (`var_hash`), and each search
(`any_link_sat`, §9.2) reads the bucket of the request in each table and
`rest` (`sat_in`), with the slot tests of each link it reads. On the full kind,
`link_statuses` runs the slot tests on the same lists (`mark_index`), and the
links it does not read keep status `0`. Links that share
a bucket without holding cost a slot test each, not a wrong answer.

**The proof** (`cedarx/verif/KernelProofs/LinksIndex.lean`). A `==` test that
holds has called `uid_eq` with `true`, and two UIDs equal by `uid_eq` have the
same `uid_hash` (`uid_eq_hash`, `test_holds_hash`, `link_holds_at_hash`).
`link_index_spec` proves that `link_index` places every link (`IndexOK`), so
a link that holds is in a list the search reads (`holds_in_index`), and
`any_link_sat_spec` concludes that the search over those lists answers as the
search over every link would; `mark_index_spec` concludes the same for the first
pass of `link_statuses`, which then leaves the slots the scan of every link
leaves. The index enters the end-to-end theorems as the hypothesis
`links.link_index flk = .ok lx` (decision) and `LinksEnd.LoadIndex flk lx`
(full, §3.1).

**Not indexed.** `in` tests: a link `principal in ?s` can hold for any
ancestor of the principal, and the index does not look up the ancestors; it
would need lookups of the request's ancestors in the index. The full program
loaded with `from_bytes`: the index is not built, to keep that load to decode
and verify, so `link_statuses` reads every link.

### 9.6 Decisions

- **Templates with no valid link** are rejected at compile time
  (`hasValidLink`, §9.4), since such a template would stay in the set with no
  link ever accepted. T6 of `Tests/Template.lean` is one (its trueified form
  fails `checkEntities`); `cedarc_rejects` in `cedarx-integration/tests/templates.rs`
  checks the error.
- **Execution of a block per link.** The block of `trueified t` over `envsLive`,
  with the slot tests of each link outside the VM (§9.2). The static
  compilation does not change (`compileSetT_main`, `compileArtifactT_static`).
- **The environments of `failEnvs`.** No block is compiled for them; it is not
  needed there (`live_not_failEnvs`).
- **The decision kind.** The main program unchanged, a forbids program, and
  the combination of §9.2.
- **The decision kind without running every block.** `decideP` and
  `authz::decide` compute the forbid links, the permit links and the forbids
  program only when the decision depends on them, and each search of the links
  stops at the first satisfied one (§9.2; `combineDecision_correct`,
  `any_link_sat_spec`).
- **The link types and the uid check.** Section 2 holds the accepted slot-type
  signatures of each template (`linkTypes`, `BYTECODE_DESIGN.md` §4.4), and
  adding a link requires the compiled schema (`.cesc`) for the uid validity.
  `cedarc` writes section 2 for every set with templates, and `cedarc
  --relink` reads it (§9.2).
- **The links section and version 1.** The links section is part of version
  1 (`BYTECODE_DESIGN.md` §4.3).
- **The artifact hash.** The artifact bytes are not hashed; the integrity of
  the file is the transport's role. The metadata hash stays a hash of the
  compiler's input, and the links section starts with the links digest, a
  hash of the input's links (§9.2, `BYTECODE_DESIGN.md` §4.2).
- **The links section and the checks of a change.** The layout is fixed
  (`BYTECODE_DESIGN.md` §4.2). In the input, a missing template or an unbound
  slot is a compile error. There is no rule on duplicate policy ids.
- **The same slot in both scopes.** The rows hold one uid per scope, so a
  template with one slot id in both scopes has two uids in its row, both
  those of the slot.
- **cedarz** rejects an artifact with the links section
  (`ArtifactLoadError::Templates`).
- **Relinking in `cedarc`** (`cedarc relink`, §9.2). The uid validity of
  added links comes from the `.cesc`, which has a Lean decoder
  (`decodeSchema`) proved against `encodeSchema`, and a `.cesc` of another
  schema id is rejected. In Rust, `cedarc::relink`
  runs it. The links digest hashes each row's id, template id, uid count and
  uids; section 2 stores each template's slot ids; and each template block of
  the links section has a length prefix, so a relink skips blocks by length.
  The loader copies section 2 into `Metadata::sections`; §6.2 measures that
  copy.
- **Static validation.** `cedarc` makes one check of the policies of a set, `typePolicies`
  (`Exec/Policy.lean`), and no copy of Cedar's validator is in `Exec/`. The pass checks that the
  schema is well formed (`Schema.validateWellFormed`), that every policy passes `checkEntities`, and
  that `mergedIn p schema.environments` succeeds for every policy, which is `typecheckPolicy` in
  every environment; it returns the merged typings that the full path, the decision path and the
  forbids program use. `typePolicies` accepts a set exactly when the schema is well formed and
  `validatePolicies` accepts it (`typePolicies_ok_of_accepted`, `typePolicies_accepted`), by
  `validatePolicy_ok_iff_typechecks` and `checkTyping_ok_iff`. The top-level statements speak about
  `validatePolicies`, defined in `Thm/Compilation/Spec.lean`. The templates use the same typing on
  the trueified form (`failEnvs`, `envsLive`), which is not the same pass: a template that fails in
  some environment is valid, and its block is built over the others.
- **No retyping after the typing pass.** `normMerged`, which re-associates `&&` in the conditions
  of a policy (`rassocPolicy`, `splitPolicy`), rewrites the typing along with the policy
  (`rassocPolicyM`, `splitPolicyM`, `Exec/Normalize.lean`), and `mergedIn_typed`
  (`Thm/Authorization/NormalizeTyped.lean`) proves that the result is the merged typing of the
  rewritten policy, so `normMerged` calls no `mergedIn` and has no fallback
  ([`COMPILER_PASSES.md`](COMPILER_PASSES.md) §2.1).
