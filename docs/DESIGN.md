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
checkStore cs es : Except CheckError Store                  -- checkEntities on addActions; store of closeActions with the action table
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

The Cedar Lean spec ([Definition 2](#def-spec)) is pinned in `spec/lakefile.lean` to commit `b182068f` of
cedar-spec's `main` (`cedar-lean`; toolchain `leanprover/lean4:v4.36.0`, batteries `v4.36.0`).
`GUARANTEES.md` G1 says how the pin differs from `release/4.15.x`, the branch that matches cedar-policy 4.15.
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
| `end_to_end_checked`, `end_to_end_checked_decision` and their `_t` variants | `cedarx/verif/KernelProofs/CheckedEndToEnd.lean` | Rust kernel with the compiled schema | the same, with the kernel's checks in place of conformance, for the run on `WithActions` over the store, on the entities of the store with the schema's actions added (`insertActions cs es`) |
| `end_to_end_checked_loaded`, and the `_loaded` form of every other checked theorem that takes `MainCrateEmpty`: the decision, template, `_packed` and `_preq` variants of `end_to_end_checked` and of `end_to_end_proto_checked`, the `_ctx` variants of `end_to_end_proto_checked`, the three checked `end_to_end_many` theorems, the four checked `end_to_end_overlay` theorems and `end_to_end_sliced_checked` | `CheckedEndToEnd.lean`, `ProtoLoad.lean`, `ManyEndToEnd.lean`, `OverlayChecked.lean`, `OverlayAgree.lean`, `SliceEnd.lean` in `cedarx/verif/KernelProofs` | the store `Store::check` builds (§4.1) | the conclusion of the theorem without `_loaded`, for the store after the kernel's `add_parent_actions`, on `addActions cs es` (the entities of `checked_store_authorization_correct`) in place of `insertActions cs es`; `MainCrateEmpty` is not a hypothesis |
| `withActions_storeR`, `insertActions_find?`, `insertActions_eq_cedar`, `insertActions_insensitive`, `checked_response_insensitive`, `checked_store_insensitive`, `checked_store_decision_insensitive` | `cedarx/verif/KernelProofs/WithActions.lean`, `CedarcSpec/Thm/InsertActions.lean`, `CedarcSpec/Thm/Insensitive.lean` | the action table of the compiled schema (§4.1) | the kernel's `WithActions` over a store of the entities `es` is related to `insertActions cs es`, which returns the entity of `es` for a UID that `es` holds and otherwise the schema's action, the entity Cedar builds from the schema; two sets of entities that differ only in the action entities they hold and both pass the checks give the same response |
| `end_to_end_checked_packed`, `end_to_end_checked_decision_packed` and their `_t` and `_decision_t` variants | `cedarx/verif/KernelProofs/CheckedEndToEnd.lean` | the same, stated from the packed request and store | a canonical request and a canonical store related to the packed ones exist, and the conclusion of `end_to_end_checked` (of `end_to_end_checked_loaded` for the `_loaded` forms) holds for them; the hypotheses are `MainCrateRequestP`, `MainCrateStoreP` and `htr` (§3.4) |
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
`0.2026.10.18.7d82994` and Z3 4.16.0. The counts in the table are those of one run of these
commands (about 13 minutes with the Lake and Cargo caches in place) and change with the sources:

| check | command | result |
|---|---|---|
| the Lean libraries of `spec/`, with the axiom guards | `cd spec && lake build` | 835 jobs |
| the executables the Rust tests run | `lake build tests cedarc cedarc-dump cedarx-spec cedarz-spec cedarx-proto-check cedarx-schema-check cedarx-template-check` | 737 jobs |
| the Lean tests | `cd spec && lake exe tests` | 709 of 709 pass |
| the Aeneas translations are current | `scripts/extract.sh` in `cedar-common/verif`, `cedarx/verif`, `cedarz/verif` and `cedarc/verif`, then a diff against the checked-in files | no difference |
| the extension parsers against Cedar's (`cedar-common-kernel`) | `cd cedar-common/verif && lake build` | 3716 jobs |
| the Rust kernel against the Lean spec | `cd cedarx/verif && lake build` | 4515 jobs |
| the symbolic VM kernel against `CedarzSpec` | `cd cedarz/verif && lake build` | 4594 jobs |
| the Rust `cedarc` kernel against the Lean `cedarc` | `cd cedarc/verif && lake build` | 4395 jobs |
| no `sorry`, `admit`, `native_decide` or `axiom` | a search of the sources of the Lean packages, comments excluded | none, in 500 Lean files |
| Verus on the shared parsers, and their Rust tests | `cedar-common/kernel/verus/verify.sh`, `cargo test --release` in `cedar-common/kernel/` | 73 verified, 0 errors; tests pass |
| Verus on the cedarx kernel | `cedarx/kernel/verus/verify.sh` | 796 verified (828 with the `turbo` feature), 0 errors |
| Verus on the cedarz kernel, and its argument checks (`symbolic-vm-design.md` §12.3) | `cedarz/kernel/verus/verify.sh`, `cedarz/kernel/scripts/check.sh` | 305 verified, 0 errors |
| Verus on the cedarc kernel | `cedarc/kernel/verus/verify.sh` | 1650 verified, 0 errors |
| the Rust `cedarc` the tests of the command line run | `cargo build --release` in `cedarc/` | built |
| the Rust tests | `cargo test --release --features cedar,internals,experimental` in `cedarx/`, `cargo test --release --features cedar` in `cedarz/` | 39 tests pass in `cedarx/`, 4 in `cedarz/` |
| the cedarc tests | `cargo test --release --workspace` in `cedarc/` | 148 tests pass |
| the tests that need both cedarc and cedarx, among them the differential tests against the Lean `cedarc` | `cargo test --release --features experimental,turbo-memo` in `cedarx-integration/` | 101 tests pass |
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
  the kernel's `check_request` and `check_entities` returning `true`. The run is on
  `WithActions` over the store, and the response is Cedar's on `insertActions cs es`. It adds
  one hypothesis on the inputs: the ancestor sets of the entities are well
  formed, `d.ancestors.WellFormed` (Cedar compares the ancestors of an action entity with `=` on `Set`).
  The entities are closed (`es.Transitive`, A3) as in `end_to_end`.
- `check_request_iff`, `check_entities_iff`
  (`cedarx/verif/KernelProofs/SchemaComplete.lean`): on canonical inputs (`Canonical` context, `EsCanonical es`), the kernel's
  `check_request` returns `true` iff `checkRequest cs req` holds, and, for an
  `env ∈ schema.environments`, `check_entities` iff
  `checkEntities cs (insertActions cs es)` holds. The `only if` directions are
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
schema's. That is `entitiesMatchEnvironment` on the store with the schema's
actions added where it lacks them (`insertActions`): the kernel does not check
that every action of the schema is in the store, and a checked run reads the
actions the store lacks from the compiled schema (below). The eids of an enum
type are sorted in the tables `compileSchema` writes (`compileSchema_eids_sorted`),
and the kernel searches such a list by bisection (`eid_in_sorted`); a list that is
not sorted decodes as `SEids::Unsorted` and is searched linearly, and
`decode_schema_sorted` states that the bytes of `compileSchemaArtifact` have none. Every environment of a schema has the schema's own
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

**The action entities.** The store loaders of `PolicySet`'s default API (`Store::new`,
`Store::from_json`, `Store::from_protobuf`) do not add the schema's action entities, so a
store does not have to list them and its size does not depend on the number of actions. The
store keeps the given entities. `Store::check` calls the kernel's `add_parent_actions`
(`cedarx/kernel/src/actions.rs`), which packs a record with no fields and adds the schema
actions that the entities name as parents and that the store does not hold, each with no
attributes or tags and the schema's ancestors as parents; it then calls `build_index` again,
so the ancestor sets stay closed. Nothing is added, and the index is not built again, when no
entity names such an action as a parent. `add_parent_actions_storeR` proves that the index it
returns holds the transitive closure of the store with the added actions, and
`add_parent_actions_total` that it returns `Ok` or a `TooLarge` error. Then `check_entities` runs on that
store: an action entity the store has is rejected if its closed ancestors are not the schema's
or it has attributes or tags. `check_entities` does not require every action of the schema
in the store. A checked run reads an entity that is missing from the store from the compiled schema's
action table: the kernel's `WithActions` (`cedarx/kernel/src/actions.rs`) wraps the store's
`Entities` instance and, on a miss, finds the UID among the schema's actions by bisection
over `KSchema::order` and answers as an entity with an empty attribute record, an empty tag
record and the schema's ancestors. The VM therefore sees the store with every schema action
added: `withActions_storeR` proves that `WithActions` over a store of `es` is a store of
`insertActions cs es`, and `end_to_end_checked` and the other checked theorems state Cedar's
response on `insertActions cs es` for the run on `WithActions`. The empty record that the table
answers for an action's attributes and tags is the one `add_parent_actions` packs.
`end_to_end_checked` takes it as the hypothesis `MainCrateEmpty`; `end_to_end_checked_loaded` and
the other `_loaded` theorems start from the call of `add_parent_actions` and state Cedar's
response on `addActions cs es`, which is `insertActions cs` of that closure when the schema check
passes (`parentClosure_insertActions`). On two stores that pass the checks and differ only in the action entities
they hold, the response is the same (`checked_response_insensitive`). An overlay on a checked store gives the
errors it has over the store with every action, whether or not the store holds them: an added
entity whose UID is a schema action is `InStore` (rule 5 of
`docs/ENTITY_OVERLAY_DESIGN.md` §4.5, after the errors of earlier positions and rules 2 to 4 of
its own), and an added entity with a schema action as a parent, which is not an action entity
and fails the schema check, is refused with the schema error also where the closure over the
store with every action exceeds rule 7 or 8 (`TooManyAncestors`, `TooLarge`).

cedarx accepts more stores than cedar-policy does when it reads entities with
a schema. cedar-policy closes the ancestors of the given entities before it
adds the schema's actions, and then requires each given action entity to equal
the schema's. So with the schema `edit in [view]`, `view in [read]`, a store
with only `edit`, with parents `[view]`, is rejected by cedar-policy
(`ActionDeclarationMismatch`) and accepted by cedarx: `view` is added, and the
closure gives `edit` the ancestors `{view, read}`. The extra stores are those
whose action parents are correct but incomplete. On every store either
accepts, the entities a checked run sees are the store's and the schema's action entities, as
cedar-policy's `Entities` holds them, so the equivalence on validated inputs is unaffected.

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
environment that the accepted request gives. `find_action_sorted_true` states
this bisection once; `check_request` and `check_entity` both use it. The kernel runs `check_entity` on
every index entry with data, where the Lean checker looks at the entities of
`es`. `IndexSem` relates an entry to an entity only through the key of a UID,
so `check_entities_complete` takes `KeysUid` (§4): the keys of the entries with
data, and of their ancestor runs, are keys of UIDs. `decode_schema_correct`
does not state `OrderR`; `decode_schema_full` (`WithActions.lean`) does, from
`decode_schema_enc_order` (`SchemaDecode.lean`).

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
  the `Store` loaders give it: it rejects every
  invalid case, and accepts the valid case, `principal_absent` (Cedar's
  validation does not require the principal entity to exist) and
  `action_entities_absent` (the store need not hold the actions). For `ctx_ip_string` and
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
Measured 2026-12-22 on one AMD EPYC 9R14, one run, by `cedarx/scripts/bench_table.py`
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
| `scope_eq` | 1 | 1 | 597 | 504 | 912 | 59 | 32 | 1.9× | 1079 | 18.2× |
| `hierarchy_in` | 1 | 1 | 635 | 554 | 1069 | 73 | 45 | 1.6× | 1176 | 16.2× |
| `abac_when` | 1 | 1 | 1077 | 938 | 1139 | 94 | 65 | 1.4× | 1355 | 14.5× |
| `acl_scan` | 20 | 1 | 3246 | 3045 | 7923 | 76 | 44 | 1.7× | 7418 | 97.9× |
| `large_context` | 100 | 1 | 12.4 M | 12.4 M | 1.84 M | 60.2 k | 60.0 k | 1.0× | 1.19 M | 19.8× |
| `large_hierarchy` | 100 | 1 | 3.49 M | 3.49 M | 92.4 M | 14.9 k | 14.8 k | 1.0× | 209.8 k | 14.0× |
| `bank_transfers` | 19 | 4114 (100) | 5322 | 4561 | 32.4 k | 392 | 225 | 1.7× | 16.5 k | 42.1× |
| `clinical_records` | 14 | 2772 (100) | 4864 | 4330 | 17.3 k | 360 | 224 | 1.6× | 11.1 k | 30.7× |
| `doc_sharing` | 406 | 6968 (100) | 60.5 k | 37.5 k | 561.3 k | 1332 | 590 | 2.3× | 275.7 k | 207.0× |
| `guard_flag_false` | 20 | 378 (100) | 20.6 k | 18.5 k | 19.1 k | 553 | 489 | 1.1× | 17.1 k | 31.0× |
| `guard_flag_true` | 20 | 378 (100) | 35.2 k | 9312 | 27.3 k | 1097 | 276 | 4.0× | 20.7 k | 18.9× |
| `guard_has_role` | 20 | 378 (100) | 20.7 k | 18.4 k | 37.9 k | 1090 | 981 | 1.1× | 20.9 k | 19.1× |
| `guard_ip_range` | 20 | 378 (100) | 20.6 k | 15.9 k | 147.6 k | 684 | 512 | 1.3× | 24.2 k | 35.3× |
| `guard_middle` | 20 | 378 (100) | 21.3 k | 19.8 k | 20.1 k | 573 | 527 | 1.1× | 17.8 k | 31.0× |
| `guard_or_reads` | 20 | 378 (100) | 37.0 k | 27.6 k | 50.2 k | 2000 | 1486 | 1.3× | 26.5 k | 13.2× |
| `guard_scope_in` | 20 | 378 (100) | 14.0 k | 12.0 k | 23.3 k | 772 | 646 | 1.2× | 15.3 k | 19.9× |
| `guard_three` | 20 | 378 (100) | 35.5 k | 33.7 k | 23.3 k | 888 | 817 | 1.1× | 21.5 k | 24.2× |
| `hotel_chains` | 6 | 201 (100) | 4681 | 4147 | 33.8 k | 252 | 167 | 1.5× | 11.1 k | 44.3× |
| `hotel_chains/templated` | 384 | 201 (100) | 38.5 k | 9774 | 451.0 k | 1886 | 366 | 5.1× | 280.9 k | 149.0× |
| `iot_fleet` | 23 | 4880 (100) | 7208 | 4618 | 23.6 k | 253 | 160 | 1.6× | 15.3 k | 60.3× |
| `k8s_authz` | 24 | 4104 (100) | 13.1 k | 12.8 k | 50.5 k | 570 | 391 | 1.5× | 18.6 k | 32.7× |
| `ops` | 37 | 200 (100) | 12.1 k | 4509 | 75.3 k | 1917 | 114 | 16.8× | 53.6 k | 28.0× |
| `saas_tenants` | 20 | 4488 (100) | 12.4 k | 4358 | 46.1 k | 496 | 144 | 3.4× | 16.8 k | 33.8× |
| `sales_orgs` | 10 | 84 | 4569 | 4098 | 14.4 k | 170 | 113 | 1.5× | 9548 | 56.1× |
| `sales_orgs/templated` | 390 | 84 | 41.5 k | 13.1 k | 279.3 k | 1598 | 264 | 6.1× | 271.6 k | 170.0× |
| `streaming_service` | 6 | 318 (100) | 1685 | 1197 | 7170 | 199 | 128 | 1.6× | 5849 | 29.4× |
| `tags_n_roles` | 2 | 36 | 5582 | 4919 | 5477 | 288 | 232 | 1.2× | 3799 | 13.2× |
| `tax_preparer` | 66 | 45 | 11.8 k | 8718 | 41.2 k | 538 | 391 | 1.4× | 44.6 k | 83.0× |
| `verified_access` | 17 | 540 (100) | 66.6 k | 40.4 k | 86.8 k | 947 | 522 | 1.8× | 17.1 k | 18.0× |
| `cbm/tinytodo` | 4 | 9 | 1550 | 1394 | 7490 | 86 | 49 | 1.7× | 4278 | 49.6× |
| `cbm/oopsla/tinytodo` | 4 | 10000 (100) | 1794 | 1178 | 10.6 k | 176 | 142 | 1.2× | 4850 | 27.6× |
| `cbm/oopsla/gdrive` | 5 | 10000 (100) | 2717 | 2581 | 12.8 k | 256 | 198 | 1.3× | 4478 | 17.5× |
| `cbm/oopsla/github` | 8 | 10000 (100) | 10.2 k | 9892 | 98.0 k | 470 | 359 | 1.3× | 9050 | 19.3× |
| `cbm/generated/access_control` | 7 | 1024 (100) | 5090 | 2151 | 25.3 k | 250 | 68 | 3.7× | 7071 | 28.3× |
| `cbm/generated/api_gateway` | 7 | 512 (100) | 8365 | 5697 | 22.1 k | 315 | 143 | 2.2× | 7348 | 23.3× |
| `cbm/generated/cdn_edge` | 6 | 1024 (100) | 6958 | 4904 | 30.9 k | 155 | 97 | 1.6× | 6105 | 39.4× |
| `cbm/generated/cicd` | 8 | 1536 (100) | 4364 | 4105 | 8913 | 170 | 99 | 1.7× | 6806 | 40.0× |
| `cbm/generated/cloud_infra` | 7 | 1536 (100) | 3566 | 3362 | 13.9 k | 114 | 90 | 1.3× | 5351 | 46.9× |
| `cbm/generated/data_platform` | 10 | 1536 (100) | 4218 | 2639 | 15.3 k | 215 | 111 | 1.9× | 7550 | 35.1× |
| `cbm/generated/database_acl` | 10 | 2048 (100) | 4378 | 2939 | 17.4 k | 253 | 134 | 1.9× | 7648 | 30.2× |
| `cbm/generated/decimal_simple` | 5 | 1024 (100) | 2593 | 2428 | 8413 | 126 | 96 | 1.3× | 4872 | 38.7× |
| `cbm/generated/deeply_nested` | 8 | 1848 (100) | 15.7 k | 15.4 k | 18.4 k | 316 | 243 | 1.3× | 7436 | 23.6× |
| `cbm/generated/duration_datetime` | 6 | 1024 (100) | 4028 | 2119 | 8777 | 190 | 96 | 2.0× | 5928 | 31.3× |
| `cbm/generated/financial` | 9 | 1536 (100) | 1982 | 1760 | 14.9 k | 172 | 103 | 1.7× | 7173 | 41.7× |
| `cbm/generated/gaming` | 8 | 1536 (100) | 2733 | 2440 | 8159 | 161 | 121 | 1.3× | 6511 | 40.5× |
| `cbm/generated/healthcare` | 9 | 3036 (100) | 6506 | 3546 | 26.5 k | 232 | 77 | 3.0× | 7519 | 32.4× |
| `cbm/generated/iot_platform` | 8 | 1536 (100) | 2165 | 1287 | 12.4 k | 146 | 67 | 2.2× | 6561 | 45.0× |
| `cbm/generated/ip_complex` | 8 | 1024 (100) | 5560 | 2177 | 46.3 k | 177 | 103 | 1.7× | 7533 | 42.5× |
| `cbm/generated/ip_simple` | 5 | 512 (100) | 2765 | 1674 | 34.0 k | 176 | 90 | 2.0× | 5848 | 33.2× |
| `cbm/generated/k8s_policies` | 10 | 2688 (100) | 8171 | 5600 | 16.7 k | 189 | 127 | 1.5× | 7772 | 41.1× |
| `cbm/generated/many_policies` | 50 | 256 (100) | 32.1 k | 4469 | 72.5 k | 2142 | 215 | 9.9× | 45.2 k | 21.1× |
| `cbm/generated/nested_attrs` | 6 | 1024 (100) | 6154 | 5930 | 7436 | 271 | 187 | 1.4× | 5336 | 19.7× |
| `cbm/generated/rbac_deep` | 8 | 1280 (100) | 3381 | 2133 | 9512 | 200 | 88 | 2.3× | 5815 | 29.1× |
| `cbm/generated/trading` | 8 | 1936 (100) | 3107 | 2880 | 18.4 k | 240 | 167 | 1.4× | 7125 | 29.7× |
| `cbm/generated/warehouse` | 10 | 1536 (100) | 2592 | 2356 | 15.2 k | 236 | 125 | 1.9× | 8002 | 33.9× |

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
| `scope_eq` | 25.0 | 2.47 | 0.28 | 0.12 | 0.44 | 0.21 | 57.3 | 3.80 | 0.1 ms |
| `hierarchy_in` | 26.2 | 2.55 | 0.28 | 0.12 | 0.44 | 0.20 | 62.7 | 4.18 | 0.1 ms |
| `abac_when` | 34.3 | 3.14 | 0.45 | 0.13 | 0.73 | 0.31 | 65.2 | 4.23 | 0.1 ms |
| `acl_scan` | 112 | 41.6 | 2.45 | 0.12 | 0.44 | 0.20 | 56.9 | 41.3 | 0.3 ms |
| `large_context` | 14.1 ms | 3956 | 257 | 0.12 | 11.9 | 4.73 | 127 | 4460 | 32.4 ms |
| `large_hierarchy` | 2001 | 656 | 54.3 | 0.12 | 0.44 | 0.20 | 76.8 | 902 | 3.7 ms |
| `bank_transfers` | 431 | 114 | 8.87 | 0.12 | 2.53 | 0.87 | 228 | 303 | 1.1 ms |
| `clinical_records` | 285 | 70.7 | 5.52 | 0.12 | 1.53 | 0.52 | 193 | 171 | 1.0 ms |
| `doc_sharing` | 4433 | 1586 | 109 | 0.12 | 0.48 | 0.26 | 164 | 7679 | 13.5 ms |
| `guard_flag_false` | 250 | 74.4 | 5.37 | 0.12 | 1.51 | 0.51 | 99.1 | 100.0 | 0.5 ms |
| `guard_flag_true` | 300 | 90.5 | 8.27 | 0.12 | 1.55 | 0.51 | 97.7 | 126 | 0.7 ms |
| `guard_has_role` | 291 | 83.8 | 7.06 | 0.12 | 1.55 | 0.51 | 98.8 | 142 | 0.7 ms |
| `guard_ip_range` | 345 | 98.9 | 6.82 | 0.12 | 1.54 | 0.50 | 99.8 | 154 | 0.7 ms |
| `guard_middle` | 319 | 95.6 | 8.75 | 0.12 | 1.59 | 0.51 | 99.2 | 136 | 0.8 ms |
| `guard_or_reads` | 286 | 79.1 | 6.50 | 0.12 | 1.53 | 0.50 | 99.7 | 109 | 0.6 ms |
| `guard_scope_in` | 325 | 101 | 7.92 | 0.12 | 1.55 | 0.50 | 101 | 141 | 0.7 ms |
| `guard_three` | 344 | 96.3 | 8.83 | 0.12 | 1.55 | 0.52 | 98.9 | 128 | 0.7 ms |
| `hotel_chains` | 165 | 31.7 | 5.08 | 0.12 | 0.44 | 0.24 | 154 | 248 | 0.8 ms |
| `hotel_chains/templated` | 6613 | 656 | 143 | 0.12 | 0.44 | 0.28 | 123 | 1242 | 2.4 ms |
| `iot_fleet` | 438 | 127 | 12.0 | 0.12 | 1.75 | 0.55 | 248 | 666 | 1.8 ms |
| `k8s_authz` | 599 | 171 | 15.9 | 0.12 | 0.49 | 0.27 | 214 | 2123 | 2.8 ms |
| `ops` | 779 | 206 | 22.5 | 0.12 | 1.81 | 0.58 | 172 | 652 | 1.9 ms |
| `saas_tenants` | 301 | 84.3 | 5.82 | 0.13 | 1.13 | 0.52 | 249 | 313 | 1.1 ms |
| `sales_orgs` | 195 | 50.0 | 6.85 | 0.12 | 0.46 | 0.24 | 262 | 246 | 1.1 ms |
| `sales_orgs/templated` | 5670 | 705 | 160 | 0.12 | 0.50 | 0.26 | 243 | 1035 | 3.2 ms |
| `streaming_service` | 165 | 34.1 | 4.07 | 0.13 | 1.69 | 0.48 | 128 | 95.5 | 0.6 ms |
| `tags_n_roles` | 261 | 43.4 | 7.31 | 0.11 | 0.44 | 0.24 | 131 | 160 | 0.9 ms |
| `tax_preparer` | 766 | 141 | 25.9 | 0.12 | 1.76 | 0.60 | 115 | 73.4 | 0.6 ms |
| `verified_access` | 419 | 121 | 10.3 | 0.12 | 5.91 | 1.98 | 166 | 180 | 1.0 ms |
| `cbm/tinytodo` | 79.2 | 13.5 | 1.06 | 0.12 | 0.44 | 0.23 | 157 | 87.6 | 0.4 ms |
| `cbm/oopsla/tinytodo` | 79.0 | 13.3 | 1.05 | 0.12 | 0.44 | 0.26 | 157 | 82.7 | 0.4 ms |
| `cbm/oopsla/gdrive` | 83.9 | 15.4 | 1.43 | 0.13 | 0.44 | 0.26 | 127 | 51.9 | 0.4 ms |
| `cbm/oopsla/github` | 101 | 25.4 | 4.19 | 0.12 | 0.44 | 0.26 | 147 | 96.3 | 0.5 ms |
| `cbm/generated/access_control` | 105 | 22.7 | 1.51 | 0.12 | 1.39 | 0.38 | 100 | 44.5 | 0.4 ms |
| `cbm/generated/api_gateway` | 108 | 25.0 | 1.48 | 0.13 | 2.83 | 0.81 | 108 | 38.1 | 0.4 ms |
| `cbm/generated/cdn_edge` | 101 | 22.0 | 1.18 | 0.12 | 1.51 | 0.44 | 115 | 41.1 | 0.4 ms |
| `cbm/generated/cicd` | 133 | 31.8 | 1.82 | 0.12 | 1.29 | 0.39 | 132 | 63.8 | 0.5 ms |
| `cbm/generated/cloud_infra` | 124 | 28.9 | 1.37 | 0.12 | 1.38 | 0.43 | 149 | 56.7 | 0.4 ms |
| `cbm/generated/data_platform` | 149 | 37.3 | 2.20 | 0.12 | 1.51 | 0.47 | 161 | 72.4 | 0.5 ms |
| `cbm/generated/database_acl` | 143 | 35.8 | 2.40 | 0.12 | 1.31 | 0.44 | 150 | 89.3 | 0.6 ms |
| `cbm/generated/decimal_simple` | 85.7 | 17.3 | 1.00 | 0.12 | 1.17 | 0.34 | 88.7 | 33.1 | 0.3 ms |
| `cbm/generated/deeply_nested` | 148 | 34.5 | 2.36 | 0.12 | 1.92 | 0.59 | 160 | 60.4 | 0.5 ms |
| `cbm/generated/duration_datetime` | 94.8 | 20.1 | 1.36 | 0.12 | 1.38 | 0.38 | 92.5 | 39.8 | 0.4 ms |
| `cbm/generated/financial` | 133 | 33.3 | 1.72 | 0.12 | 1.50 | 0.44 | 128 | 64.7 | 0.5 ms |
| `cbm/generated/gaming` | 126 | 30.6 | 2.01 | 0.12 | 1.09 | 0.38 | 130 | 61.1 | 0.5 ms |
| `cbm/generated/healthcare` | 132 | 31.7 | 2.01 | 0.12 | 1.25 | 0.41 | 152 | 65.6 | 0.5 ms |
| `cbm/generated/iot_platform` | 123 | 29.3 | 1.53 | 0.12 | 1.51 | 0.46 | 140 | 60.3 | 0.5 ms |
| `cbm/generated/ip_complex` | 143 | 34.2 | 1.65 | 0.12 | 1.28 | 0.39 | 111 | 56.4 | 0.4 ms |
| `cbm/generated/ip_simple` | 90.0 | 19.1 | 0.91 | 0.12 | 0.90 | 0.30 | 77.1 | 29.9 | 0.3 ms |
| `cbm/generated/k8s_policies` | 159 | 41.4 | 2.18 | 0.12 | 1.67 | 0.48 | 151 | 77.7 | 0.5 ms |
| `cbm/generated/many_policies` | 466 | 159 | 9.99 | 0.12 | 0.43 | 0.23 | 76.0 | 203 | 0.9 ms |
| `cbm/generated/nested_attrs` | 107 | 23.1 | 2.09 | 0.12 | 1.86 | 0.63 | 149 | 44.4 | 0.4 ms |
| `cbm/generated/rbac_deep` | 100 | 24.6 | 1.80 | 0.12 | 0.66 | 0.31 | 119 | 56.4 | 0.4 ms |
| `cbm/generated/trading` | 136 | 32.8 | 1.82 | 0.12 | 2.08 | 0.58 | 130 | 56.2 | 0.4 ms |
| `cbm/generated/warehouse` | 153 | 38.3 | 2.96 | 0.12 | 1.38 | 0.40 | 138 | 78.4 | 0.6 ms |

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
| `scope_eq` | 1 | 109 | 20 | 1.78 | 1.88 | 2.49 | 0.75 | 1.15 | 0.52 | 0.54 | 28.0 | 1.30 | 21.5× | 27.3 | 1.08 | 25.2× | 4.82 | 4.4× |
| `hierarchy_in` | 7 | 1052 | 207 | 16.0 | 20.9 | 20.1 | 3.18 | 11.2 | 5.03 | 2.23 | 43.5 | 3.74 | 11.6× | 38.7 | 2.78 | 13.9× | 15.1 | 5.4× |
| `abac_when` | 2 | 236 | 52 | 4.67 | 5.47 | 6.13 | 1.20 | 2.41 | 1.28 | 0.90 | 40.5 | 2.07 | 19.6× | 38.2 | 1.77 | 21.7× | 7.04 | 4.0× |
| `acl_scan` | 1 | 109 | 20 | 1.75 | 1.89 | 2.45 | 0.75 | 1.13 | 0.51 | 0.54 | 121 | 3.48 | 34.8× | 120 | 3.27 | 36.9× | 50.2 | 15.4× |
| `large_context` | 1 | 109 | 20 | 1.73 | 1.89 | 2.43 | 0.74 | 1.14 | 0.52 | 0.53 | 15.3 ms | 323 | 47.4× | 15.3 ms | 322 | 47.5× | 5147 | 16.0× |
| `large_hierarchy` | 6223 | 3833426 | 955823 | 98.5 ms | 116.5 ms | 118.6 ms | 9668 | 69.9 ms | 26.7 ms | 7454 | 100.7 ms | 9738 | 10.3× | 72.1 ms | 7524 | 9.6× | 70.8 ms | 9.4× |
| `bank_transfers` | 52 | 21379 | 8102 | 798 | 868 | 937 | 68.8 | 274 | 194 | 48.7 | 1245 | 79.0 | 15.8× | 722 | 58.8 | 12.3× | 405 | 6.9× |
| `clinical_records` | 49 | 23234 | 8771 | 899 | 940 | 1035 | 77.0 | 276 | 201 | 49.0 | 1195 | 83.4 | 14.3× | 572 | 55.4 | 10.3× | 358 | 6.4× |
| `doc_sharing` | 101 | 37002 | 13184 | 1192 | 1327 | 1402 | 108 | 488 | 307 | 80.2 | 5901 | 218 | 27.0× | 5197 | 191 | 27.3× | 2350 | 12.3× |
| `guard_flag_false` | 19 | 4783 | 1366 | 195 | 200 | 224 | 17.2 | 56.0 | 37.1 | 11.4 | 463 | 23.6 | 19.6× | 324 | 17.8 | 18.2× | 148 | 8.3× |
| `guard_flag_true` | 19 | 4783 | 1366 | 198 | 204 | 227 | 17.2 | 56.1 | 37.2 | 11.4 | 519 | 27.1 | 19.1× | 377 | 21.3 | 17.7× | 167 | 7.9× |
| `guard_has_role` | 19 | 4783 | 1366 | 198 | 205 | 226 | 17.2 | 55.9 | 37.0 | 11.3 | 509 | 25.8 | 19.7× | 368 | 20.0 | 18.4× | 161 | 8.0× |
| `guard_ip_range` | 19 | 4783 | 1366 | 200 | 202 | 228 | 17.1 | 56.2 | 37.4 | 11.3 | 569 | 25.1 | 22.7× | 425 | 19.3 | 22.0× | 179 | 9.3× |
| `guard_middle` | 19 | 4783 | 1366 | 198 | 204 | 226 | 16.9 | 56.4 | 37.4 | 11.3 | 534 | 26.7 | 20.0× | 393 | 21.1 | 18.6× | 170 | 8.1× |
| `guard_or_reads` | 19 | 4783 | 1366 | 197 | 201 | 225 | 17.1 | 56.7 | 37.2 | 11.4 | 510 | 26.1 | 19.5× | 369 | 20.4 | 18.1× | 162 | 8.0× |
| `guard_scope_in` | 19 | 4783 | 1366 | 202 | 204 | 230 | 17.1 | 56.4 | 37.0 | 11.3 | 542 | 26.3 | 20.6× | 397 | 20.5 | 19.4× | 172 | 8.4× |
| `guard_three` | 19 | 4783 | 1366 | 196 | 203 | 224 | 17.2 | 57.1 | 37.8 | 11.6 | 561 | 27.4 | 20.5× | 422 | 21.8 | 19.4× | 175 | 8.0× |
| `hotel_chains` | 22 | 4163 | 1255 | 112 | 147 | 129 | 12.1 | 49.2 | 26.4 | 8.33 | 288 | 17.7 | 16.2× | 225 | 13.9 | 16.2× | 92.1 | 6.6× |
| `hotel_chains/templated` | 22 | 3091 | 737 | 48.3 | 61.8 | 57.9 | 8.50 | 37.8 | 15.7 | 5.36 | 6942 | 153 | 45.2× | 6932 | 150 | 46.1× | 974 | 6.5× |
| `iot_fleet` | 53 | 17365 | 6888 | 655 | 759 | 778 | 56.1 | 238 | 165 | 44.1 | 1108 | 69.0 | 16.1× | 692 | 56.9 | 12.1× | 381 | 6.7× |
| `k8s_authz` | 62 | 13790 | 6240 | 421 | 507 | 504 | 38.1 | 200 | 116 | 32.1 | 1039 | 54.8 | 19.0× | 818 | 48.8 | 16.7× | 389 | 8.0× |
| `ops` | 15 | 7732 | 2822 | 364 | 452 | 429 | 29.3 | 118 | 97.8 | 21.6 | 1197 | 54.3 | 22.1× | 952 | 46.6 | 20.4× | 378 | 8.1× |
| `saas_tenants` | 67 | 28798 | 10495 | 1080 | 1107 | 1239 | 96.1 | 340 | 226 | 60.5 | 1398 | 103 | 13.6× | 658 | 67.4 | 9.8× | 441 | 6.6× |
| `sales_orgs` | 24 | 5670 | 1926 | 116 | 127 | 135 | 15.5 | 62.4 | 29.0 | 10.1 | 320 | 22.7 | 14.1× | 267 | 17.3 | 15.4× | 122 | 7.0× |
| `sales_orgs/templated` | 24 | 5513 | 1877 | 105 | 114 | 124 | 14.3 | 61.6 | 27.9 | 9.54 | 6046 | 176 | 34.4× | 6003 | 171 | 35.1× | 1038 | 6.1× |
| `streaming_service` | 12 | 2289 | 863 | 64.1 | 79.6 | 78.5 | 7.42 | 27.7 | 18.7 | 5.96 | 235 | 12.2 | 19.3× | 199 | 10.7 | 18.6× | 67.8 | 6.3× |
| `tags_n_roles` | 10 | 2505 | 883 | 77.6 | 127 | 93.3 | 7.64 | 32.7 | 21.6 | 6.53 | 342 | 15.5 | 22.1× | 297 | 14.4 | 20.7× | 80.1 | 5.6× |
| `tax_preparer` | 6 | 1520 | 692 | 52.6 | 66.2 | 63.5 | 5.93 | 16.7 | 12.2 | 4.61 | 863 | 32.9 | 26.2× | 827 | 31.6 | 26.2× | 202 | 6.4× |
| `verified_access` | 13 | 1684 | 487 | 39.2 | 47.1 | 47.9 | 5.00 | 21.4 | 11.8 | 3.83 | 476 | 18.2 | 26.1× | 458 | 17.0 | 26.9× | 160 | 9.4× |
| `cbm/tinytodo` | 9 | 1014 | 229 | 15.4 | 16.9 | 18.8 | 3.02 | 11.1 | 4.69 | 1.96 | 98.9 | 4.40 | 22.5× | 94.7 | 3.35 | 28.3× | 29.0 | 8.7× |
| `cbm/oopsla/tinytodo` | 160 | 232203 | 112707 | 9906 | 17.7 ms | 12.4 ms | 874 | 3360 | 2768 | 851 | 9990 | 876 | 11.4× | 3444 | 853 | 4.0× | 3378 | 4.0× |
| `cbm/oopsla/gdrive` | 305 | 337685 | 99765 | 6987 | 8678 | 8346 | 933 | 4265 | 1920 | 733 | 7076 | 935 | 7.6× | 4353 | 735 | 5.9× | 4284 | 5.8× |
| `cbm/oopsla/github` | 605 | 351767 | 135211 | 7404 | 8058 | 8690 | 979 | 3895 | 1815 | 725 | 7513 | 984 | 7.6× | 4005 | 730 | 5.5× | 3930 | 5.4× |
| `cbm/generated/access_control` | 47 | 13924 | 5415 | 474 | 549 | 554 | 44.7 | 169 | 124 | 28.9 | 586 | 46.9 | 12.5× | 282 | 31.0 | 9.1× | 199 | 6.4× |
| `cbm/generated/api_gateway` | 46 | 13610 | 5790 | 490 | 582 | 573 | 39.9 | 168 | 122 | 29.0 | 606 | 42.5 | 14.3× | 283 | 31.6 | 9.0× | 200 | 6.3× |
| `cbm/generated/cdn_edge` | 62 | 27060 | 9319 | 1109 | 1275 | 1265 | 88.3 | 332 | 260 | 49.4 | 1216 | 90.1 | 13.5× | 439 | 51.2 | 8.6× | 360 | 7.0× |
| `cbm/generated/cicd` | 63 | 30462 | 11422 | 1346 | 1783 | 1533 | 92.4 | 375 | 296 | 59.1 | 1486 | 94.8 | 15.7× | 515 | 61.5 | 8.4× | 414 | 6.7× |
| `cbm/generated/cloud_infra` | 108 | 39546 | 13809 | 1188 | 1550 | 1392 | 122 | 493 | 329 | 79.5 | 1317 | 124 | 10.6× | 622 | 81.4 | 7.6× | 527 | 6.5× |
| `cbm/generated/data_platform` | 63 | 35113 | 14598 | 1607 | 2409 | 1873 | 109 | 458 | 382 | 81.1 | 1764 | 112 | 15.7× | 615 | 83.9 | 7.3× | 503 | 6.0× |
| `cbm/generated/database_acl` | 64 | 29091 | 11379 | 1142 | 1329 | 1327 | 93.5 | 366 | 287 | 62.5 | 1293 | 96.6 | 13.4× | 517 | 65.6 | 7.9× | 409 | 6.2× |
| `cbm/generated/decimal_simple` | 47 | 9234 | 3133 | 234 | 273 | 276 | 26.6 | 106 | 62.8 | 16.9 | 325 | 28.1 | 11.6× | 197 | 18.3 | 10.8× | 129 | 7.0× |
| `cbm/generated/deeply_nested` | 60 | 55977 | 19831 | 3386 | 6424 | 3817 | 161 | 654 | 583 | 114 | 3542 | 164 | 21.5× | 810 | 117 | 6.9× | 696 | 5.9× |
| `cbm/generated/duration_datetime` | 47 | 14277 | 4906 | 451 | 510 | 517 | 43.4 | 171 | 126 | 23.4 | 551 | 45.4 | 12.2× | 272 | 25.3 | 10.8× | 197 | 7.8× |
| `cbm/generated/financial` | 63 | 23824 | 8746 | 757 | 876 | 886 | 71.7 | 288 | 196 | 46.6 | 898 | 74.0 | 12.1× | 429 | 48.9 | 8.8× | 329 | 6.7× |
| `cbm/generated/gaming` | 63 | 24039 | 9528 | 960 | 1125 | 1103 | 70.7 | 305 | 227 | 48.3 | 1092 | 73.2 | 14.9× | 438 | 50.8 | 8.6× | 343 | 6.7× |
| `cbm/generated/healthcare` | 83 | 49391 | 21136 | 2159 | 3341 | 2497 | 148 | 616 | 490 | 112 | 2298 | 150 | 15.3× | 755 | 115 | 6.6× | 655 | 5.7× |
| `cbm/generated/iot_platform` | 63 | 28661 | 12165 | 1180 | 1515 | 1367 | 90.1 | 353 | 272 | 62.9 | 1310 | 92.2 | 14.2× | 483 | 65.0 | 7.4× | 389 | 6.0× |
| `cbm/generated/ip_complex` | 62 | 20573 | 7122 | 765 | 919 | 875 | 63.8 | 242 | 164 | 40.2 | 916 | 66.0 | 13.9× | 393 | 42.4 | 9.3× | 284 | 6.7× |
| `cbm/generated/ip_simple` | 46 | 8415 | 2446 | 208 | 248 | 243 | 24.6 | 97.7 | 55.3 | 14.8 | 304 | 26.0 | 11.7× | 194 | 16.1 | 12.0× | 123 | 7.6× |
| `cbm/generated/k8s_policies` | 80 | 45164 | 16828 | 2039 | 2548 | 2335 | 142 | 567 | 449 | 93.6 | 2206 | 145 | 15.2× | 735 | 96.4 | 7.6× | 617 | 6.4× |
| `cbm/generated/many_policies` | 46 | 7014 | 2083 | 154 | 191 | 183 | 18.6 | 87.2 | 43.5 | 13.0 | 665 | 31.0 | 21.5× | 599 | 25.4 | 23.6× | 291 | 11.5× |
| `cbm/generated/nested_attrs` | 62 | 30966 | 12412 | 1480 | 2253 | 1699 | 94.2 | 393 | 314 | 67.8 | 1592 | 97.2 | 16.4× | 505 | 70.8 | 7.1× | 421 | 5.9× |
| `cbm/generated/rbac_deep` | 64 | 15738 | 5249 | 471 | 578 | 552 | 45.2 | 200 | 118 | 32.8 | 577 | 47.5 | 12.1× | 306 | 35.1 | 8.7× | 230 | 6.6× |
| `cbm/generated/trading` | 80 | 37432 | 13995 | 1275 | 1466 | 1485 | 120 | 439 | 337 | 72.8 | 1418 | 122 | 11.6× | 582 | 75.5 | 7.7× | 479 | 6.3× |
| `cbm/generated/warehouse` | 63 | 35910 | 13543 | 1411 | 1656 | 1631 | 114 | 426 | 346 | 70.3 | 1572 | 118 | 13.3× | 587 | 73.9 | 7.9× | 473 | 6.4× |

**Authorization percentiles**, ns per request, p50 / p99: the median and the
99th percentile of single calls, timed one by one (Rust: at least 100 calls
and the time of a measurement, less the median cost of timing an empty
call; Lean: `IO.monoNanosNow` around each call). The calls cycle through the
case's requests, so the spread includes the differences between requests.
Single Rust calls are timed to about 10 ns on this machine, so p50 and p99
below 100 ns are coarse.

| case | Lean full | Lean decision | Lean spec | Rust full | Rust decision | Rust session | cedar-policy |
|---|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 570 / 640 | 490 / 550 | 900 / 1040 | 60 / 70 | 30 / 40 | 110 / 130 | 1080 / 1160 |
| `hierarchy_in` | 620 / 690 | 530 / 600 | 1060 / 1210 | 80 / 80 | 40 / 50 | 120 / 140 | 1170 / 1250 |
| `abac_when` | 1060 / 1160 | 920 / 1020 | 1130 / 1270 | 100 / 110 | 60 / 70 | 170 / 180 | 1350 / 1440 |
| `acl_scan` | 3240 / 3380 | 3080 / 3220 | 7880 / 8401 | 80 / 90 | 40 / 50 | 130 / 150 | 7401 / 7800 |
| `large_context` | 12.2 M / 12.3 M | 12.3 M / 12.3 M | 1.77 M / 1.84 M | 61.3 k / 68.1 k | 61.0 k / 68.0 k | 63.1 k / 70.5 k | 1.19 M / 1.21 M |
| `large_hierarchy` | 3.53 M / 3.58 M | 3.52 M / 3.57 M | 92.7 M / 93.1 M | 14.9 k / 15.6 k | 14.8 k / 15.6 k | 14.9 k / 15.7 k | 209.2 k / 227.4 k |
| `bank_transfers` | 5250 / 6670 | 4540 / 5510 | 32.1 k / 51.4 k | 410 / 750 | 180 / 610 | 630 / 1270 | 15.9 k / 20.2 k |
| `clinical_records` | 4560 / 6841 | 4040 / 6310 | 16.4 k / 26.1 k | 300 / 910 | 180 / 640 | 500 / 1190 | 11.0 k / 14.1 k |
| `doc_sharing` | 59.5 k / 70.7 k | 29.4 k / 62.8 k | 557.0 k / 651.1 k | 930 / 4060 | 220 / 3190 | 970 / 4110 | 277.9 k / 298.6 k |
| `guard_flag_false` | 20.7 k / 23.0 k | 20.3 k / 22.2 k | 18.7 k / 25.2 k | 570 / 640 | 530 / 570 | 730 / 870 | 17.1 k / 18.6 k |
| `guard_flag_true` | 38.0 k / 55.4 k | 11.3 k / 12.6 k | 28.1 k / 45.3 k | 1210 / 2140 | 340 / 390 | 1380 / 2340 | 20.9 k / 31.1 k |
| `guard_has_role` | 20.6 k / 22.6 k | 20.2 k / 22.2 k | 37.7 k / 48.8 k | 1250 / 1350 | 1210 / 1320 | 1430 / 1610 | 22.0 k / 23.4 k |
| `guard_ip_range` | 20.8 k / 23.0 k | 19.0 k / 21.7 k | 146.6 k / 161.7 k | 700 / 780 | 570 / 730 | 870 / 1010 | 24.1 k / 26.1 k |
| `guard_middle` | 21.2 k / 23.7 k | 20.8 k / 23.0 k | 19.8 k / 28.1 k | 580 / 680 | 550 / 640 | 740 / 880 | 17.7 k / 19.1 k |
| `guard_or_reads` | 40.3 k / 46.8 k | 37.6 k / 43.5 k | 52.4 k / 67.2 k | 2220 / 2550 | 2100 / 2310 | 2440 / 2830 | 26.9 k / 32.2 k |
| `guard_scope_in` | 14.0 k / 18.7 k | 13.5 k / 14.7 k | 23.1 k / 31.1 k | 800 / 1100 | 750 / 830 | 970 / 1310 | 15.4 k / 18.7 k |
| `guard_three` | 35.5 k / 50.1 k | 34.0 k / 49.1 k | 23.2 k / 31.6 k | 900 / 1310 | 850 / 1240 | 1080 / 1500 | 21.5 k / 25.5 k |
| `hotel_chains` | 4760 / 7820 | 3840 / 7160 | 33.8 k / 41.8 k | 220 / 520 | 140 / 460 | 280 / 590 | 11.0 k / 13.1 k |
| `hotel_chains/templated` | 38.2 k / 47.8 k | 9160 / 19.5 k | 447.0 k / 520.6 k | 1950 / 2360 | 370 / 600 | 2040 / 2460 | 280.4 k / 298.9 k |
| `iot_fleet` | 7570 / 8860 | 5380 / 6300 | 23.2 k / 36.3 k | 250 / 530 | 150 / 470 | 430 / 790 | 15.2 k / 18.1 k |
| `k8s_authz` | 13.2 k / 17.0 k | 13.1 k / 16.2 k | 49.8 k / 72.8 k | 560 / 1000 | 430 / 780 | 620 / 1090 | 18.4 k / 22.1 k |
| `ops` | 5170 / 66.6 k | 4670 / 5350 | 64.3 k / 168.7 k | 2240 / 4420 | 90 / 401 | 2900 / 5150 | 58.3 k / 77.3 k |
| `saas_tenants` | 12.2 k / 15.0 k | 2570 / 11.1 k | 45.6 k / 71.5 k | 500 / 820 | 90 / 510 | 680 / 1110 | 16.8 k / 19.3 k |
| `sales_orgs` | 4400 / 7610 | 4100 / 7380 | 14.9 k / 19.4 k | 170 / 320 | 100 / 260 | 210 / 380 | 9550 / 10.7 k |
| `sales_orgs/templated` | 41.3 k / 49.2 k | 14.9 k / 21.6 k | 284.6 k / 364.8 k | 1720 / 1970 | 290 / 470 | 1800 / 2050 | 277.0 k / 295.5 k |
| `streaming_service` | 1720 / 2430 | 1200 / 2030 | 3540 / 47.3 k | 190 / 480 | 110 / 370 | 320 / 630 | 5860 / 9770 |
| `tags_n_roles` | 4420 / 16.7 k | 4250 / 10.7 k | 3560 / 17.4 k | 190 / 980 | 150 / 630 | 240 / 1050 | 2930 / 10.3 k |
| `tax_preparer` | 10.3 k / 15.8 k | 8150 / 13.4 k | 41.1 k / 52.4 k | 480 / 740 | 370 / 640 | 720 / 1020 | 44.3 k / 49.9 k |
| `verified_access` | 65.9 k / 111.3 k | 35.6 k / 110.0 k | 84.6 k / 165.6 k | 1110 / 1430 | 400 / 1200 | 2060 / 2730 | 18.5 k / 20.6 k |
| `cbm/tinytodo` | 1780 / 1930 | 1680 / 1820 | 7680 / 9011 | 90 / 110 | 50 / 60 | 140 / 170 | 4190 / 4490 |
| `cbm/oopsla/tinytodo` | 1830 / 2460 | 1190 / 1360 | 12.4 k / 19.5 k | 190 / 280 | 140 / 250 | 240 / 430 | 4860 / 5710 |
| `cbm/oopsla/gdrive` | 2810 / 3800 | 2650 / 3690 | 11.8 k / 20.1 k | 190 / 600 | 140 / 520 | 260 / 650 | 4130 / 6110 |
| `cbm/oopsla/github` | 10.0 k / 14.1 k | 9710 / 13.6 k | 95.4 k / 157.0 k | 410 / 960 | 300 / 830 | 480 / 1000 | 8380 / 11.7 k |
| `cbm/generated/access_control` | 5140 / 6150 | 2990 / 3600 | 25.3 k / 37.5 k | 250 / 450 | 50 / 200 | 370 / 620 | 7040 / 7920 |
| `cbm/generated/api_gateway` | 8350 / 9700 | 5700 / 6740 | 21.7 k / 30.2 k | 320 / 370 | 140 / 170 | 660 / 890 | 7160 / 7660 |
| `cbm/generated/cdn_edge` | 7110 / 8320 | 3240 / 3880 | 28.2 k / 42.7 k | 180 / 240 | 100 / 150 | 310 / 450 | 6150 / 7570 |
| `cbm/generated/cicd` | 4430 / 5180 | 4190 / 4900 | 8760 / 12.7 k | 160 / 270 | 80 / 210 | 290 / 450 | 6170 / 7900 |
| `cbm/generated/cloud_infra` | 3330 / 4760 | 3130 / 4530 | 12.5 k / 22.6 k | 110 / 180 | 80 / 140 | 240 / 390 | 5190 / 6710 |
| `cbm/generated/data_platform` | 4240 / 5460 | 2800 / 4020 | 15.4 k / 21.3 k | 210 / 310 | 100 / 240 | 360 / 510 | 7550 / 8220 |
| `cbm/generated/database_acl` | 4250 / 5560 | 3690 / 4430 | 17.1 k / 23.5 k | 250 / 400 | 140 / 300 | 380 / 580 | 7420 / 9420 |
| `cbm/generated/decimal_simple` | 2630 / 3140 | 2470 / 2970 | 8420 / 11.0 k | 120 / 190 | 80 / 160 | 220 / 340 | 4840 / 5450 |
| `cbm/generated/deeply_nested` | 15.9 k / 17.9 k | 15.7 k / 17.6 k | 18.0 k / 25.3 k | 320 / 430 | 230 / 370 | 530 / 790 | 7490 / 8360 |
| `cbm/generated/duration_datetime` | 4100 / 4910 | 1600 / 4050 | 8850 / 12.0 k | 190 / 320 | 90 / 230 | 310 / 460 | 6150 / 6810 |
| `cbm/generated/financial` | 2000 / 2290 | 1780 / 2070 | 14.6 k / 18.9 k | 140 / 290 | 80 / 190 | 280 / 500 | 6720 / 8830 |
| `cbm/generated/gaming` | 2720 / 3180 | 2480 / 2900 | 8140 / 11.0 k | 140 / 330 | 100 / 270 | 230 / 480 | 6000 / 8210 |
| `cbm/generated/healthcare` | 6671 / 7910 | 5070 / 6471 | 25.8 k / 41.5 k | 250 / 370 | 50 / 210 | 370 / 550 | 7410 / 8590 |
| `cbm/generated/iot_platform` | 2170 / 2570 | 1300 / 1510 | 12.2 k / 15.2 k | 130 / 240 | 60 / 120 | 280 / 430 | 5970 / 8260 |
| `cbm/generated/ip_complex` | 5610 / 6480 | 2210 / 2730 | 47.1 k / 58.4 k | 190 / 300 | 120 / 160 | 340 / 500 | 7310 / 9580 |
| `cbm/generated/ip_simple` | 2820 / 3070 | 1690 / 1900 | 35.2 k / 41.8 k | 180 / 200 | 90 / 110 | 260 / 310 | 5840 / 6230 |
| `cbm/generated/k8s_policies` | 8120 / 9460 | 5610 / 6710 | 16.3 k / 24.2 k | 160 / 330 | 130 / 220 | 290 / 730 | 7680 / 8830 |
| `cbm/generated/many_policies` | 32.1 k / 38.8 k | 1790 / 19.6 k | 71.0 k / 108.5 k | 2180 / 2300 | 50 / 680 | 2260 / 2430 | 45.5 k / 50.2 k |
| `cbm/generated/nested_attrs` | 6320 / 7500 | 6160 / 7360 | 7360 / 10.7 k | 260 / 460 | 150 / 300 | 530 / 870 | 4700 / 7250 |
| `cbm/generated/rbac_deep` | 3420 / 4140 | 2540 / 3590 | 9280 / 13.2 k | 210 / 270 | 90 / 190 | 280 / 420 | 5820 / 6340 |
| `cbm/generated/trading` | 3130 / 3810 | 2880 / 3510 | 17.9 k / 24.8 k | 260 / 420 | 120 / 350 | 510 / 850 | 6040 / 9180 |
| `cbm/generated/warehouse` | 2610 / 3210 | 2390 / 2960 | 14.7 k / 20.3 k | 210 / 460 | 110 / 300 | 350 / 650 | 7430 / 11.0 k |

**Cold start percentiles**, µs (ms where marked), p50 / p99: load the
policies, the entities and one request, and authorize it, timed end to end
(at least 100 runs), with no schema, on the paths of the cold columns above:
cedar-policy from JSON, from protobuf entities, and with the policies from
protobuf too; the VM from JSON (`UncheckedStore::from_json`) and from protobuf
(`UncheckedStore::from_protobuf`). *Mean* is the mean of the same runs, which is not
the sum of the separate means of the loading table.

| case | cedar JSON | cedar protobuf | cedar all protobuf | VM JSON | VM protobuf | mean, VM JSON | mean, VM protobuf |
|---|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 28.3 / 33.1 | 27.7 / 30.1 | 5.06 / 5.49 | 1.52 / 1.70 | 1.25 / 1.37 | 1.53 | 1.26 |
| `hierarchy_in` | 44.8 / 53.1 | 40.0 / 44.9 | 15.6 / 16.8 | 4.03 / 4.36 | 3.07 / 3.29 | 4.06 | 3.08 |
| `abac_when` | 41.5 / 55.3 | 39.0 / 45.2 | 7.65 / 8.30 | 2.39 / 2.51 | 2.04 / 2.13 | 2.40 | 2.05 |
| `acl_scan` | 123 / 141 | 125 / 140 | 49.8 / 56.3 | 4.09 / 4.45 | 3.75 / 4.04 | 4.12 | 3.78 |
| `large_context` | 15.6 ms / 15.8 ms | 15.7 ms / 15.9 ms | 5218 / 5263 | 336 / 357 | 337 / 357 | 336 | 338 |
| `large_hierarchy` | 101.3 ms / 105.3 ms | 75.1 ms / 92.9 ms | 73.6 ms / 78.4 ms | 9923 / 10.3 ms | 7599 / 7689 | 9923 | 7598 |
| `bank_transfers` | 1294 / 1331 | 763 / 798 | 426 / 455 | 82.7 / 91.3 | 61.9 / 69.4 | 82.8 | 62.1 |
| `clinical_records` | 1235 / 1279 | 608 / 645 | 374 / 400 | 84.5 / 93.7 | 56.9 / 63.2 | 84.8 | 57.0 |
| `doc_sharing` | 5986 / 6122 | 5364 / 5453 | 2394 / 2433 | 224 / 243 | 195 / 212 | 224 | 195 |
| `guard_flag_false` | 470 / 497 | 337 / 362 | 153 / 170 | 25.2 / 27.4 | 18.6 / 20.0 | 25.4 | 18.7 |
| `guard_flag_true` | 523 / 551 | 391 / 423 | 175 / 198 | 28.3 / 31.5 | 21.9 / 24.0 | 28.4 | 22.0 |
| `guard_has_role` | 514 / 540 | 381 / 407 | 167 / 184 | 27.4 / 30.2 | 20.9 / 22.4 | 27.4 | 20.8 |
| `guard_ip_range` | 575 / 603 | 439 / 466 | 184 / 201 | 26.9 / 29.8 | 20.4 / 21.8 | 27.0 | 20.5 |
| `guard_middle` | 544 / 577 | 410 / 434 | 181 / 199 | 28.4 / 31.3 | 22.2 / 24.0 | 28.5 | 22.3 |
| `guard_or_reads` | 520 / 557 | 387 / 415 | 168 / 185 | 27.8 / 30.8 | 21.6 / 23.1 | 27.7 | 21.4 |
| `guard_scope_in` | 546 / 575 | 409 / 436 | 177 / 194 | 28.3 / 31.5 | 21.5 / 22.9 | 28.4 | 21.6 |
| `guard_three` | 567 / 604 | 437 / 472 | 185 / 204 | 29.4 / 32.9 | 23.1 / 24.8 | 29.5 | 23.2 |
| `hotel_chains` | 296 / 322 | 235 / 256 | 97.6 / 111 | 18.5 / 19.9 | 14.6 / 15.6 | 18.6 | 14.7 |
| `hotel_chains/templated` | 6863 / 7098 | 6982 / 7108 | 999 / 1032 | 161 / 179 | 158 / 173 | 162 | 158 |
| `iot_fleet` | 1154 / 1197 | 736 / 770 | 402 / 427 | 73.0 / 80.8 | 61.9 / 68.2 | 73.1 | 62.0 |
| `k8s_authz` | 1089 / 1137 | 878 / 909 | 413 / 442 | 58.7 / 65.9 | 52.7 / 59.5 | 58.9 | 52.8 |
| `ops` | 1279 / 1333 | 1004 / 1074 | 416 / 457 | 60.4 / 67.9 | 52.3 / 59.6 | 59.2 | 51.5 |
| `saas_tenants` | 1443 / 1486 | 694 / 726 | 459 / 487 | 106 / 118 | 71.6 / 79.5 | 106 | 71.8 |
| `sales_orgs` | 343 / 370 | 281 / 306 | 125 / 140 | 23.9 / 26.0 | 18.4 / 19.8 | 24.0 | 18.5 |
| `sales_orgs/templated` | 6081 / 6174 | 6111 / 6244 | 1072 / 1118 | 179 / 194 | 181 / 198 | 179 | 181 |
| `streaming_service` | 252 / 276 | 211 / 233 | 73.9 / 83.7 | 13.4 / 14.6 | 11.8 / 12.8 | 13.5 | 11.9 |
| `tags_n_roles` | 362 / 393 | 314 / 342 | 86.4 / 99.3 | 16.3 / 17.7 | 15.2 / 16.6 | 16.5 | 15.3 |
| `tax_preparer` | 882 / 915 | 855 / 899 | 211 / 232 | 35.9 / 40.3 | 34.6 / 38.9 | 36.0 | 34.7 |
| `verified_access` | 490 / 523 | 473 / 504 | 169 / 189 | 21.9 / 24.4 | 20.5 / 22.3 | 21.9 | 20.4 |
| `cbm/tinytodo` | 103 / 118 | 97.6 / 112 | 30.6 / 34.2 | 5.33 / 5.79 | 4.08 / 4.46 | 5.36 | 4.11 |
| `cbm/oopsla/tinytodo` | 10.2 ms / 10.3 ms | 3500 / 3561 | 3414 / 3481 | 902 / 927 | 881 / 907 | 904 | 882 |
| `cbm/oopsla/gdrive` | 7204 / 7274 | 4459 / 4515 | 4372 / 4483 | 949 / 980 | 744 / 770 | 951 | 744 |
| `cbm/oopsla/github` | 7449 / 7512 | 4076 / 4120 | 3985 / 4022 | 1008 / 1042 | 737 / 770 | 1009 | 739 |
| `cbm/generated/access_control` | 598 / 626 | 295 / 321 | 204 / 225 | 49.8 / 55.8 | 32.6 / 36.7 | 50.0 | 32.8 |
| `cbm/generated/api_gateway` | 632 / 657 | 300 / 323 | 206 / 224 | 45.5 / 50.7 | 32.7 / 36.4 | 45.7 | 32.9 |
| `cbm/generated/cdn_edge` | 1243 / 1272 | 458 / 482 | 366 / 387 | 94.2 / 104 | 56.0 / 66.6 | 94.3 | 56.1 |
| `cbm/generated/cicd` | 1513 / 1539 | 547 / 574 | 428 / 453 | 99.8 / 111 | 64.8 / 72.6 | 100 | 64.8 |
| `cbm/generated/cloud_infra` | 1349 / 1384 | 654 / 685 | 541 / 566 | 126 / 140 | 86.8 / 97.6 | 127 | 86.9 |
| `cbm/generated/data_platform` | 1821 / 1852 | 646 / 678 | 518 / 546 | 119 / 131 | 87.4 / 97.3 | 119 | 87.5 |
| `cbm/generated/database_acl` | 1336 / 1368 | 542 / 571 | 422 / 446 | 102 / 114 | 66.7 / 74.9 | 102 | 66.8 |
| `cbm/generated/decimal_simple` | 337 / 361 | 205 / 226 | 133 / 148 | 29.4 / 32.5 | 20.1 / 21.7 | 29.5 | 20.2 |
| `cbm/generated/deeply_nested` | 3553 / 3590 | 838 / 874 | 711 / 740 | 170 / 186 | 120 / 134 | 171 | 120 |
| `cbm/generated/duration_datetime` | 566 / 593 | 282 / 305 | 199 / 218 | 56.0 / 62.6 | 28.8 / 32.0 | 56.2 | 28.9 |
| `cbm/generated/financial` | 921 / 953 | 452 / 477 | 336 / 357 | 77.1 / 85.4 | 51.0 / 57.2 | 77.3 | 51.1 |
| `cbm/generated/gaming` | 1115 / 1146 | 461 / 486 | 353 / 375 | 79.3 / 88.6 | 51.0 / 56.4 | 79.5 | 51.1 |
| `cbm/generated/healthcare` | 2422 / 2456 | 780 / 812 | 661 / 690 | 184 / 202 | 131 / 146 | 185 | 131 |
| `cbm/generated/iot_platform` | 1364 / 1395 | 498 / 526 | 391 / 415 | 111 / 123 | 74.5 / 83.2 | 111 | 74.6 |
| `cbm/generated/ip_complex` | 941 / 980 | 402 / 430 | 289 / 313 | 69.0 / 76.4 | 43.9 / 48.8 | 69.2 | 44.0 |
| `cbm/generated/ip_simple` | 312 / 337 | 203 / 223 | 126 / 140 | 26.7 / 29.4 | 16.5 / 17.8 | 26.8 | 16.6 |
| `cbm/generated/k8s_policies` | 2234 / 2266 | 769 / 804 | 632 / 665 | 152 / 167 | 101 / 112 | 153 | 101 |
| `cbm/generated/many_policies` | 682 / 714 | 622 / 650 | 301 / 322 | 32.6 / 36.3 | 26.5 / 28.5 | 32.7 | 26.6 |
| `cbm/generated/nested_attrs` | 1650 / 1687 | 532 / 562 | 435 / 459 | 102 / 115 | 74.9 / 83.2 | 102 | 75.1 |
| `cbm/generated/rbac_deep` | 595 / 621 | 322 / 345 | 238 / 258 | 49.9 / 57.2 | 35.7 / 40.5 | 50.1 | 35.8 |
| `cbm/generated/trading` | 1437 / 1463 | 600 / 630 | 485 / 511 | 126 / 139 | 76.2 / 85.4 | 127 | 76.2 |
| `cbm/generated/warehouse` | 1607 / 1642 | 607 / 640 | 477 / 505 | 136 / 150 | 82.5 / 92.9 | 136 | 82.5 |

**With validation**, µs, except the authorization columns in ns per request:
the inputs checked against the schema, from protobuf. cedar-policy parses the
schema from text (`Schema::from_cedarschema_str`) or decodes it from protobuf
(`Schema::decode`), decodes the entities without the closure check and
validates them with the schema (`Entities::from_entities`), and builds each
request with the schema (`Request::new`). cedarx decodes the compiled schema
(`CompiledSchema::from_bytes`, `cedarc --schema`), checks the store once
(`CompiledSchema::check_store`) and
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
| `scope_eq` | 57.5 | 5.10 | 0.23 | 1.46 | 0.02 | 0.04 | 1654 | 1278 | 152 | 124 | 10.9× | 11.5 | 1.86 | 6.2× |
| `hierarchy_in` | 63.3 | 6.64 | 0.27 | 16.1 | 0.21 | 0.04 | 1748 | 1363 | 166 | 138 | 10.5× | 28.2 | 3.91 | 7.2× |
| `abac_when` | 65.3 | 5.82 | 0.31 | 3.32 | 0.07 | 0.06 | 2227 | 1556 | 236 | 210 | 9.4× | 16.0 | 2.78 | 5.8× |
| `acl_scan` | 57.4 | 5.02 | 0.23 | 1.46 | 0.02 | 0.04 | 8302 | 7884 | 170 | 137 | 48.9× | 57.2 | 4.46 | 12.8× |
| `large_context` | 130 | 18.3 | 0.56 | 1.44 | 0.02 | 1.54 | 1.20 M | 1.18 M | 63.8 k | 65.6 k | 18.8× | 5175 | 323 | 16.0× |
| `large_hierarchy` | 80.4 | 9.70 | 0.43 | 100.1 ms | 604 | 0.04 | 207.8 k | 207.2 k | 15.9 k | 15.6 k | 13.1× | 100.9 ms | 8222 | 12.3× |
| `bank_transfers` | 228 | 48.0 | 1.21 | 391 | 7.16 | 0.24 | 19.9 k | 17.2 k | 957 | 752 | 20.9× | 614 | 73.5 | 8.4× |
| `clinical_records` | 193 | 49.4 | 1.15 | 397 | 7.06 | 0.13 | 13.7 k | 12.0 k | 708 | 575 | 19.3× | 566 | 68.5 | 8.3× |
| `doc_sharing` | 163 | 43.6 | 0.95 | 682 | 10.9 | 0.05 | 291.6 k | 291.0 k | 1543 | 758 | 189.0× | 2633 | 211 | 12.5× |
| `guard_flag_false` | 99.3 | 10.4 | 0.48 | 82.2 | 1.76 | 0.14 | 19.4 k | 17.7 k | 889 | 815 | 21.8× | 201 | 21.4 | 9.4× |
| `guard_flag_true` | 98.9 | 10.4 | 0.48 | 82.1 | 1.76 | 0.14 | 24.1 k | 22.4 k | 1431 | 592 | 16.8× | 221 | 25.2 | 8.8× |
| `guard_has_role` | 99.3 | 10.2 | 0.46 | 82.2 | 1.75 | 0.14 | 23.6 k | 21.9 k | 1470 | 1355 | 16.1× | 213 | 24.0 | 8.9× |
| `guard_ip_range` | 101 | 10.4 | 0.48 | 81.8 | 1.75 | 0.14 | 26.7 k | 25.1 k | 987 | 825 | 27.1× | 236 | 23.1 | 10.3× |
| `guard_middle` | 98.9 | 10.4 | 0.47 | 81.3 | 1.80 | 0.14 | 20.3 k | 18.6 k | 913 | 856 | 22.2× | 224 | 24.8 | 9.0× |
| `guard_or_reads` | 98.8 | 10.4 | 0.47 | 82.2 | 1.76 | 0.14 | 28.3 k | 26.6 k | 2446 | 1891 | 11.6× | 215 | 24.5 | 8.8× |
| `guard_scope_in` | 99.0 | 10.4 | 0.45 | 81.4 | 1.75 | 0.14 | 18.5 k | 16.8 k | 1156 | 1017 | 16.0× | 226 | 24.3 | 9.3× |
| `guard_three` | 98.8 | 10.3 | 0.47 | 81.6 | 1.76 | 0.14 | 23.5 k | 21.7 k | 1224 | 1139 | 19.2× | 230 | 25.4 | 9.0× |
| `hotel_chains` | 156 | 43.5 | 1.38 | 70.8 | 1.30 | 0.05 | 12.1 k | 11.7 k | 378 | 295 | 32.1× | 176 | 18.5 | 9.5× |
| `hotel_chains/templated` | 128 | 39.4 | 1.12 | 51.2 | 0.67 | 0.05 | 296.5 k | 295.7 k | 2135 | 546 | 138.9× | 1062 | 161 | 6.6× |
| `iot_fleet` | 251 | 66.6 | 1.45 | 346 | 6.73 | 0.14 | 18.0 k | 16.1 k | 592 | 474 | 30.3× | 599 | 71.9 | 8.3× |
| `k8s_authz` | 214 | 59.3 | 1.47 | 276 | 4.48 | 0.07 | 20.9 k | 20.4 k | 744 | 540 | 28.1× | 571 | 59.3 | 9.6× |
| `ops` | 176 | 31.0 | 0.92 | 167 | 2.90 | 0.15 | 57.7 k | 55.7 k | 2508 | 575 | 23.0× | 522 | 55.7 | 9.4× |
| `saas_tenants` | 248 | 76.3 | 1.56 | 486 | 8.52 | 0.12 | 19.3 k | 17.9 k | 857 | 448 | 22.5× | 705 | 83.4 | 8.5× |
| `sales_orgs` | 265 | 98.9 | 2.29 | 79.1 | 1.25 | 0.05 | 10.2 k | 9714 | 297 | 238 | 34.3× | 263 | 23.3 | 11.3× |
| `sales_orgs/templated` | 251 | 96.7 | 1.96 | 78.1 | 1.19 | 0.05 | 290.9 k | 290.4 k | 1902 | 376 | 153.0× | 1187 | 179 | 6.6× |
| `streaming_service` | 131 | 19.8 | 0.76 | 40.5 | 1.05 | 0.13 | 8023 | 6051 | 490 | 406 | 16.4× | 118 | 14.6 | 8.1× |
| `tags_n_roles` | 132 | 24.7 | 0.73 | 47.4 | 0.65 | 0.04 | 4381 | 3980 | 406 | 343 | 10.8× | 138 | 17.5 | 7.9× |
| `tax_preparer` | 115 | 11.3 | 0.50 | 24.7 | 0.64 | 0.14 | 50.5 k | 48.4 k | 993 | 822 | 50.9× | 238 | 38.7 | 6.1× |
| `verified_access` | 166 | 22.6 | 0.74 | 29.9 | 0.46 | 0.63 | 24.6 k | 18.4 k | 2491 | 2016 | 9.9× | 216 | 23.1 | 9.4× |
| `cbm/tinytodo` | 160 | 35.0 | 1.04 | 14.1 | 0.34 | 0.06 | 5019 | 4581 | 214 | 175 | 23.4× | 72.5 | 6.07 | 12.0× |
| `cbm/oopsla/tinytodo` | 155 | 35.1 | 1.08 | 4691 | 124 | 0.06 | 5395 | 4973 | 316 | 280 | 17.1× | 4807 | 1010 | 4.8× |
| `cbm/oopsla/gdrive` | 127 | 24.4 | 0.83 | 5368 | 73.4 | 0.05 | 5531 | 5116 | 389 | 325 | 14.2× | 5419 | 828 | 6.5× |
| `cbm/oopsla/github` | 144 | 39.2 | 0.94 | 5054 | 75.2 | 0.05 | 10.2 k | 9737 | 606 | 494 | 16.8× | 5160 | 825 | 6.3× |
| `cbm/generated/access_control` | 102 | 13.2 | 0.48 | 230 | 4.34 | 0.09 | 8866 | 7364 | 478 | 295 | 18.6× | 288 | 37.5 | 7.7× |
| `cbm/generated/api_gateway` | 108 | 12.2 | 0.52 | 237 | 5.06 | 0.27 | 11.1 k | 8042 | 909 | 707 | 12.2× | 302 | 39.9 | 7.6× |
| `cbm/generated/cdn_edge` | 115 | 18.1 | 0.62 | 454 | 6.79 | 0.11 | 7942 | 6329 | 422 | 359 | 18.8× | 521 | 60.3 | 8.6× |
| `cbm/generated/cicd` | 131 | 22.9 | 0.87 | 535 | 8.85 | 0.10 | 8526 | 7156 | 412 | 328 | 20.7× | 627 | 73.1 | 8.6× |
| `cbm/generated/cloud_infra` | 148 | 29.3 | 1.00 | 691 | 10.5 | 0.11 | 7472 | 5919 | 380 | 351 | 19.6× | 784 | 95.1 | 8.2× |
| `cbm/generated/data_platform` | 164 | 27.0 | 0.93 | 673 | 13.2 | 0.12 | 9978 | 8360 | 510 | 396 | 19.5× | 779 | 102 | 7.6× |
| `cbm/generated/database_acl` | 150 | 27.6 | 0.88 | 501 | 9.06 | 0.12 | 9904 | 8400 | 542 | 415 | 18.3× | 603 | 78.7 | 7.7× |
| `cbm/generated/decimal_simple` | 89.4 | 11.2 | 0.46 | 148 | 2.40 | 0.08 | 6440 | 5124 | 313 | 283 | 20.6× | 192 | 22.6 | 8.5× |
| `cbm/generated/deeply_nested` | 157 | 23.7 | 0.97 | 1112 | 19.0 | 0.17 | 10.4 k | 8145 | 713 | 630 | 14.5× | 1224 | 144 | 8.5× |
| `cbm/generated/duration_datetime` | 93.5 | 12.5 | 0.48 | 227 | 3.28 | 0.10 | 7795 | 6178 | 411 | 307 | 19.0× | 280 | 32.1 | 8.7× |
| `cbm/generated/financial` | 129 | 22.7 | 0.83 | 397 | 6.72 | 0.11 | 9743 | 8138 | 445 | 372 | 21.9× | 480 | 58.2 | 8.2× |
| `cbm/generated/gaming` | 132 | 21.0 | 0.80 | 426 | 7.79 | 0.09 | 8002 | 6758 | 378 | 339 | 21.2× | 509 | 61.6 | 8.3× |
| `cbm/generated/healthcare` | 149 | 24.6 | 0.90 | 893 | 16.7 | 0.10 | 9531 | 8134 | 492 | 306 | 19.4× | 992 | 140 | 7.1× |
| `cbm/generated/iot_platform` | 137 | 23.1 | 0.87 | 492 | 9.20 | 0.11 | 9046 | 7372 | 421 | 331 | 21.5× | 589 | 79.0 | 7.5× |
| `cbm/generated/ip_complex` | 112 | 15.7 | 0.57 | 336 | 5.21 | 0.09 | 9334 | 7940 | 410 | 327 | 22.7× | 410 | 50.4 | 8.1× |
| `cbm/generated/ip_simple` | 77.1 | 7.63 | 0.37 | 135 | 1.94 | 0.07 | 7378 | 6326 | 339 | 249 | 21.8× | 178 | 20.4 | 8.7× |
| `cbm/generated/k8s_policies` | 150 | 27.1 | 0.97 | 817 | 14.0 | 0.13 | 10.4 k | 8554 | 499 | 431 | 20.8× | 933 | 117 | 8.0× |
| `cbm/generated/many_policies` | 76.6 | 6.77 | 0.34 | 122 | 1.94 | 0.04 | 47.6 k | 47.2 k | 2228 | 333 | 21.4× | 350 | 30.2 | 11.6× |
| `cbm/generated/nested_attrs` | 150 | 22.4 | 0.93 | 590 | 10.4 | 0.18 | 7973 | 5822 | 700 | 600 | 11.4× | 667 | 87.7 | 7.6× |
| `cbm/generated/rbac_deep` | 119 | 19.8 | 0.66 | 284 | 4.81 | 0.06 | 6924 | 6233 | 355 | 236 | 19.5× | 350 | 43.0 | 8.1× |
| `cbm/generated/trading` | 125 | 20.9 | 0.75 | 591 | 10.2 | 0.16 | 10.1 k | 7961 | 631 | 541 | 16.1× | 678 | 88.7 | 7.6× |
| `cbm/generated/warehouse` | 134 | 23.5 | 0.94 | 580 | 9.80 | 0.10 | 10.3 k | 8760 | 491 | 375 | 20.9× | 685 | 86.6 | 7.9× |
<!-- bench-table:end -->

The tables of §6.1 to §6.4 and `figures/size-rows.json` come from separate runs, dated in each table.

Observations on the tables:

- On the Rust VM, the full program is 13.2× (`guard_or_reads` and `tags_n_roles`; 14.0× on `large_hierarchy`) to 207.0× (`doc_sharing`, 406 policies) faster than cedar-policy, median 31.0×. These sets
  are loaded by `from_bytes`, so the programs run without the load-time
  rewrites; §6.1 runs the batches with them (`BYTECODE_DESIGN.md` §6.8). On the sets
  without templates, the decision-only program is 1.0× (`large_context` and `large_hierarchy`) to 16.8× (`ops`) as fast as the full program.
- The three cases with templates are `tax_preparer` (the policies column counts the static policies and the generated links: 2 +
  64), `hotel_chains/templated` and `sales_orgs/templated`. The full program runs the slot tests of
  every link on every request, and the block of every template some link of
  which holds (§9.2). On `tax_preparer` the Rust full program is 83.0× faster than cedar-policy on the linked
  set (538 against 44.6 k ns). The decision program computes the links only when the decision depends
  on them, stops at the first satisfied link, and in Rust reads only the links
  of the request's buckets (§9.2, §9.5): it is 1.4× faster than the full program on `tax_preparer` (391 against 538 ns), 5.1× on `hotel_chains/templated` (366 against 1886 ns) and 6.1× on `sales_orgs/templated` (264 against 1598 ns). In the Lean VM, which has the early stops
  but no index, the decision program is 1.3× faster than the full
  program on `tax_preparer` (8718 against 11.8 k). Loading the full artifact of `tax_preparer` takes 25.9 µs (the loading table); §6.2 loads
  the relinked artifacts of the three cases in 22.8 to 189 µs. The decision kind also builds the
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
  `ldvar_ context` erases the 41-field context into the arena again, `large_context` takes 12.4 ms for each of the two programs.
- Policies pinned to a UID (`principal == User::"uN"`, `COMPILER_DESIGN.md`
  §6.1) run through one `jmpact` on the principal, so a request runs the
  policies of its own principal and not all of them. `acl_scan` has 20 permits
  of this kind and `doc_sharing` 400: the Rust full program takes 76 and 1332 ns and is 97.9× and 207.0× faster than cedar-policy; the decision-only program takes 44 and 590 ns. The index applies from 8 pinned policies on, so
  the cases with fewer have no index, and the policies of a
  template are not indexed (§9.5).
- The seven fixtures of `benches/gen_domains.py` that are not `guard_*` check the
  compiler on policy shapes it was not tuned on: scope-less policies over a
  nested context (`verified_access`), several principal and resource types
  (`iot_fleet`, `k8s_authz`), action groups and a tenant-isolation forbid
  (`saas_tenants`), 400 scope-only sharing policies (`doc_sharing`), and
  decimals, datetimes, tags and entity-valued attribute chains
  (`bank_transfers`, `clinical_records`). On them, the Rust full program is 18.0× (`verified_access`) to 207.0× (`doc_sharing`) faster than
  cedar-policy, and the decision-only program 1.5× (`k8s_authz`) to 3.4×
  (`saas_tenants`) faster than the full program, inside the 1.0× to 16.8× of the other cases. The decision-only program has more instructions than
  the full program on six of the seven (`k8s_authz` 1431 against 762, `saas_tenants`
  392 against 295, `doc_sharing` 8723 against 7100, `verified_access` 452 against 427; instruction counts are in `figures/size-rows.json`), and fewer on `iot_fleet` (521 against 575), where it shares the forbids of every class
  (`COMPILER_DESIGN.md` §8).
  `verified_access` is the slowest of the sets of at most 20 policies other than the `guard_*` fixtures
  (947 ns full for 17 policies): every policy reads the context, packing it takes 1.98 µs, and in the Lean VM the full program is only 1.30× faster than the Cedar Lean spec (66.6 k against 86.8 k). On `doc_sharing` the full program takes 1332 ns and the decision-only program 590 ns, and the p99 of the full program is 4.4× its p50 (4060 against 930 ns).
- The eight `guard_*` fixtures have 20 permits each, a cheap check that cannot fail and then an
  entity read (`benches/README.md`). The Rust full program is 13.2× (`guard_or_reads`, whose
  policies are a disjunction of two entity reads and have no safe prefix) to 35.3× (`guard_ip_range`)
  faster than cedar-policy, and the decision-only program 1.1× (`guard_flag_false`, `guard_has_role`, `guard_middle`, `guard_three`) to 1.3× (`guard_or_reads` and `guard_ip_range`) faster than
  the full program, and 4.0× on `guard_flag_true`, whose decision program has 133 instructions against 421. The full program has fewer instructions than the decision program on the other seven (341 against 361 on
  `guard_or_reads`). Where a policy has a safe prefix, the rule that tests it before the handler
  (`peel`, `COMPILER_DESIGN.md` Definition 19a) applies. In the Lean VM the full program is slower than the Cedar Lean spec
  on `guard_flag_false`, `guard_flag_true`, `guard_middle` and `guard_three` (the observation on the Lean VM, below).
- Both programs can hold a policy more than once (`COMPILER_DESIGN.md` §12),
  so either can be larger than the set. Over the 55 cases of the tables (instruction counts in `figures/size-rows.json`), the full program has fewer instructions than the decision-only program on 47,
  among them seven of the `guard_*` fixtures (`guard_has_role` 381 against 401), `tags_n_roles` (384 against 388), `cbm/oopsla/tinytodo` (44 against 81)
  and `verified_access` (427 against 452); the decision-only program has fewer on 4
  (`guard_flag_true` 133 against 421, `streaming_service` 147 against 198, `iot_fleet` 521 against 575 and `cbm/oopsla/github` 211 against 231), and
  four have the same number (`tax_preparer` 39, `hotel_chains/templated` 1, `cbm/generated/healthcare` 95 and `cbm/generated/warehouse` 138). The decision-only program is still the faster on `tags_n_roles` (232 against 288 ns) and
  `cbm/oopsla/tinytodo` (142 against 176 ns): it stops at the first satisfied
  policy of a phase, and does not write a result slot per policy.
- In the Lean VM, the full program is slower than the Cedar Lean spec on `large_context`, on `tags_n_roles` (5582 against 5477 ns, 2% more) and on four of the `guard_*` fixtures (`guard_flag_false`, `guard_flag_true`, `guard_middle`, `guard_three`), and the decision-only program on `large_context` and `guard_three`. On `guard_flag_false` the full program takes 20.6 k ns against 19.1 k ns for the spec, 8% more. On `tax_preparer` the full program is 3.5× faster than the Cedar Lean spec (11.8 k against 41.2 k), since the spec evaluates
  the 64 linked policies one by one. `large_context` is slow because each
  `ldvar_ context` erases the 41-field context into the arena again. The Lean VM also copies the
  entity record in `getatr` (`BYTECODE_DESIGN.md` §5.3), which the Rust VM does not, and does not use the
  attribute hints (`COMPILER_DESIGN.md` §4.3).
- Loading the policies: decoding and verifying the full artifact
  (`from_bytes`, without the load-time rewrites of `BYTECODE_DESIGN.md` §6.8) is 24.0× (`cbm/oopsla/github`) to 99.0× (`cbm/generated/ip_simple`) faster than cedar-policy's parse of the policy text (`hotel_chains` 5.08 against 165 µs). cedar-policy's protobuf decode of the policies
  (`PolicySet::decode`) is 2.7× (`acl_scan`) to 10.9× (`abac_when`) faster than its parse, and 4.4× (`sales_orgs/templated`) to 21.1× (`cbm/generated/cloud_infra`) slower than the artifact decode (`hotel_chains` 31.7 µs). Packing a request is slower than cedar-policy's
  `Request::new`, which with no schema only moves its arguments (0.11 to 0.13 µs): packing writes the context into bytes, from 0.20 µs to 4.73 µs for the 41-field context of `large_context`; an `UncheckedSession` repacks into the buffers of
  the previous request instead.
- Loading the entities from JSON: the VM's `UncheckedStore::from_json` is 2.3× (`acl_scan`, `large_context`) to 21.0× (`cbm/generated/deeply_nested`) faster than
  cedar-policy's `Entities::from_json_str`, and 3.3× (`acl_scan`, `large_context`, `scope_eq`) to 23.7× (`cbm/generated/deeply_nested`) faster than the VM's path through that parse (`large_hierarchy`: 9668 µs against 118.6 ms). That path is 1.13× (`cbm/generated/deeply_nested`) to 1.40× (`acl_scan`, `large_context`, `scope_eq`) slower than
  cedar-policy's parse alone, since it adds the conversion and the store to
  it; the conversion reads extension values with the parsers of `cedar-common-kernel`. Parsing with the schema costs cedar-policy 1.01× (`guard_scope_in`, `guard_ip_range`) to 1.90× (`cbm/generated/deeply_nested`) the parse without it, and `Request::new` with the schema 0.43 µs (`cbm/generated/many_policies`) to 11.9 µs (`large_context`) instead of 0.11 to 0.13 µs.
- Loading the entities from protobuf: `UncheckedStore::from_protobuf` is 2.1× (`acl_scan`, `scope_eq`) to 9.4× (`large_hierarchy`) faster than
  cedar-policy's `Entities::decode`. Against `decode_unchecked`, which skips
  the transitive closure, the ratio of the two times is 0.95× (`acl_scan`) to 5.4× (`cbm/generated/duration_datetime`), so the VM's loader is slower only on the three cases with one entity, where the two are close (`scope_eq` 0.54 against 0.52 µs, `acl_scan` 0.54 against 0.51 µs, `large_context` 0.53 against 0.52 µs), although
  the VM's loaders always compute the closure and build the index. The loader
  is the kernel's `proto::load_entities` (`BYTECODE_DESIGN.md` §6.4). It copies byte ranges with
  `extend_from_slice`, not a loop of `push`, and takes the input as a slice:
  a copy of the 135 KB of `cbm/oopsla/github` into a `Vec` would be a fresh
  allocation above the `mmap` threshold.
- Protobuf against JSON: the protobuf encoding is 2.1× (`cbm/oopsla/tinytodo`)
  to 5.5× (`scope_eq`, `acl_scan`, `large_context`) smaller. It saves more time for
  cedar-policy (up to 5.2×, `cbm/generated/deeply_nested`) than for the VM (at most 1.9×, `cbm/generated/duration_datetime`), whose JSON parser is close to its protobuf decoder: on `cbm/oopsla/tinytodo` they take 874 and 851 µs. There, most
  of the time is the packing of the task records, whose duplicates the packer removes (`mem::dedup_sum`, `BYTECODE_DESIGN.md` §6).
- Cold start (load the policies, the entities and one request, and authorize
  it; the sum of four measurements, each a loop over warm caches, not a process
  start) is faster on the VM in every
  case, with either encoding: 7.6× (`cbm/oopsla/gdrive`, `cbm/oopsla/github`) to 47.4× (`large_context`) from JSON, 4.0× (`cbm/oopsla/tinytodo`) to 47.5× (`large_context`) from protobuf. With the policies from
  protobuf too ("all protobuf"), cedar-policy is 4.0× (`cbm/oopsla/tinytodo`, `abac_when`) to 16.0× (`large_context`) slower than the VM from protobuf;
  on the cases whose entities take most of the time
  (`cbm/oopsla/*`, `large_hierarchy`) it changes little. The schema parse is not part of it; it
  is an offline cost, larger than cedar-policy's validator on 34 of the 55 cases.
- `cedarc --full` is the Rust `cedarc` library, called in process (`cedarc::compile`: it converts, types and compiles the full program; the last column of the loading table). It takes 0.1 ms (`scope_eq`) to 65.7 ms (`large_context`: 100 policies with arithmetic over a 41-field context), median 0.6 ms. `doc_sharing` (406 policies) takes 32.0 ms and `k8s_authz` 9.5 ms; the `cbm/` cases take 0.3 ms (`cbm/generated/ip_simple`) to 1.0 ms (`cbm/generated/many_policies`). cedar-policy's validator takes at most 7.75 ms (`doc_sharing`). `tax_preparer`, a case with templates,
  takes 0.8 ms, with `hasValidLink`, the link checks and section 2 included. `cedarc relink` of one link on `tax_preparer` takes 7.56 ms as a process and 0.16 ms in process (§6.2).
- Percentiles of authorization: the p99 of the Rust full program is within
  2× of its p50 on 43 cases, and 2.06× (`cbm/generated/k8s_policies`) to 5.2× (`tags_n_roles`: p50 190 ns, p99 980 ns) on the other 12. The calls cycle through the
  requests, so the percentiles mix requests that do different work. cedar-policy is above 2× only on `tags_n_roles` (3.5×). Below 100 ns
  the Rust percentiles are coarse: single calls are timed to about 10 ns.
- Percentiles of the cold start, timed end to end: p99 / p50 is 1.01 (`cbm/oopsla/github`, cedar-policy, JSON) to 1.33 (`abac_when`, cedar-policy, JSON) on every path and case. The faster
  cedar-policy path
  against the faster VM path is 3.8× (`abac_when`) to 15.5× (`large_context`) at the p50 and 3.8× (`cbm/oopsla/tinytodo`) to 14.7× (`large_context`) at the p99.
  The mean of the end-to-end runs is 1.02× (`clinical_records`, `large_hierarchy` and four other cases) to 1.24× (`cbm/generated/duration_datetime`) the sum of the separate means for the VM
  from JSON, and 1.01× (`cbm/generated/gaming`, `large_hierarchy` and three other cases) to 1.23× (`cbm/tinytodo`) from protobuf. Each separate loop runs one step with only its own data in the caches, which the end-to-end run does not.
- The Lean times of `streaming_service` take one of two values from run to
  run, for the full program and for the spec. The bench writes the entities
  and the requests with cedar-policy's protobuf encoding, whose order changes
  between runs, and the Lean measurements depend on that order. This run gave 1685 and 7170 ns. The Rust
  times do not change.
- With validation (the table *With validation*; `bench-validated-cold-*.png`,
  `bench-validated-authz-*.png`): the cold start, timed end to end, is faster on
  cedarx in every case, 4.8× (`cbm/oopsla/tinytodo`) to 16.0× (`large_context`), median 8.3×. The `.cesc` decode is at most 17% of cedarx's cold start
  (`cbm/tinytodo`). Per request on a validated store, cedarx
  with the request check is 9.4× (`abac_when`) to 189.0× (`doc_sharing`) faster than cedar-policy with `Request::new` and the schema, median 19.5×. The
  request check makes packing and authorization 1.00× to 1.24× as long (the
  check, over the pack plus the Rust full program of the same run), median 1.15×; the largest is
  `cbm/generated/api_gateway` (check 0.27 µs, packing and authorization 1129 ns). For cedar-policy,
  building the request with the schema costs 1.00× (`doc_sharing`) to 1.43× (`abac_when`)
  of the same without it. The store check is 3.8% (`scope_eq`) to 17.7% (`streaming_service`) of the time of `UncheckedStore::from_protobuf`, median 14.4%.
- The 22 `cbm/generated/*` cases (5 to 10 policies, `many_policies` 50; 256 to 3036 requests, generated as described under Cases, not cedar-benchmarking's own) are in the tables above. The Rust full program is 19.7× (`nested_attrs`) to 46.9× (`cloud_infra`) faster than cedar-policy, median 33.6×, and the decision-only program 1.3× (`cloud_infra`, `decimal_simple`, `deeply_nested`, `gaming`) to 9.9× (`many_policies`) faster than the full program, median 1.8×. In the Lean VM the full program is 1.2× (`nested_attrs`, `deeply_nested`) to 12.3× (`ip_simple`) faster than the spec, median 3.8×, and slower than it on none. Cold start from JSON is 10.6× (`cloud_infra`) to 21.5× (`many_policies`, `deeply_nested`) faster on the VM, and with validation 7.1× (`healthcare`) to 11.6× (`many_policies`).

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
Measured 2026-12-22 on one AMD EPYC 9R14, one run, by `cedarx/scripts/bench_batch.py`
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
| `scope_eq` | 1 | 1 | 3.01 | 0.89 | 15.3 | 1.87 | 8.2× | 126 | 10.5 | 12.0× | 1231 | 97.2 | 12.7× |
| `hierarchy_in` | 1 | 7 | 7.40 | 2.52 | 20.5 | 3.68 | 5.6× | 138 | 14.0 | 9.9× | 1312 | 116 | 11.3× |
| `abac_when` | 1 | 2 | 4.46 | 1.46 | 19.1 | 3.00 | 6.4× | 150 | 16.6 | 9.0× | 1461 | 152 | 9.6× |
| `acl_scan` | 20 | 1 | 41.1 | 3.29 | 116 | 4.46 | 26.0× | 787 | 14.8 | 53.3× | 7496 | 118 | 63.6× |
| `large_context` | 100 | 1 | 4016 | 357 | 15.8 ms | 880 | 18.0× | 122.4 ms | 5589 | 21.9× | 1186.3 ms | 52.7 ms | 22.5× |
| `large_hierarchy` | 100 | 6223 | 27.4 ms | 7458 | 29.4 ms | 7603 | 3.9× | 47.1 ms | 8920 | 5.3× | 224.0 ms | 22.1 ms | 10.1× |
| `bank_transfers` | 19 | 52 | 290 | 60.8 | 438 | 64.2 | 6.8× | 1790 | 94.4 | 19.0× | 15.3 ms | 462 | 33.2× |
| `clinical_records` | 14 | 49 | 269 | 55.6 | 375 | 58.9 | 6.4× | 1317 | 88.3 | 14.9× | 11.6 ms | 611 | 19.0× |
| `doc_sharing` | 406 | 101 | 1921 | 203 | 4575 | 218 | 21.0× | 28.5 ms | 375 | 75.9× | 270.4 ms | 2062 | 131.1× |
| `guard_flag_false` | 20 | 19 | 110 | 18.1 | 275 | 24.5 | 11.2× | 1745 | 81.7 | 21.4× | 16.5 ms | 660 | 25.0× |
| `guard_flag_true` | 20 | 19 | 128 | 21.7 | 360 | 37.1 | 9.7× | 2144 | 135 | 15.9× | 20.2 ms | 1126 | 17.9× |
| `guard_has_role` | 20 | 19 | 120 | 20.1 | 325 | 33.7 | 9.7× | 2156 | 157 | 13.7× | 19.5 ms | 1253 | 15.6× |
| `guard_ip_range` | 20 | 19 | 134 | 21.0 | 370 | 28.7 | 12.9× | 2485 | 98.3 | 25.3× | 23.7 ms | 806 | 29.4× |
| `guard_middle` | 20 | 19 | 135 | 22.3 | 308 | 28.8 | 10.7× | 1851 | 85.9 | 21.6× | 17.3 ms | 665 | 26.0× |
| `guard_or_reads` | 20 | 19 | 115 | 19.8 | 391 | 44.1 | 8.9× | 2654 | 232 | 11.5× | 25.3 ms | 2098 | 12.0× |
| `guard_scope_in` | 20 | 19 | 134 | 21.1 | 303 | 31.4 | 9.7× | 1725 | 115 | 15.1× | 15.7 ms | 944 | 16.6× |
| `guard_three` | 20 | 19 | 136 | 23.5 | 341 | 33.2 | 10.3× | 2130 | 116 | 18.4× | 20.0 ms | 945 | 21.2× |
| `hotel_chains` | 6 | 22 | 58.3 | 14.5 | 163 | 16.7 | 9.8× | 1131 | 38.8 | 29.1× | 11.1 ms | 310 | 35.9× |
| `hotel_chains/templated` | 384 | 22 | 694 | 160 | 3450 | 170 | 20.3× | 28.0 ms | 261 | 107.1× | 272.9 ms | 1231 | 221.7× |
| `iot_fleet` | 23 | 53 | 272 | 59.9 | 421 | 63.8 | 6.6× | 1709 | 96.0 | 17.8× | 14.3 ms | 407 | 35.2× |
| `k8s_authz` | 24 | 62 | 287 | 49.8 | 486 | 55.8 | 8.7× | 2241 | 106 | 21.2× | 19.4 ms | 674 | 28.8× |
| `ops` | 37 | 15 | 300 | 48.3 | 654 | 49.9 | 13.1× | 4273 | 107 | 40.0× | 52.4 ms | 2184 | 24.0× |
| `saas_tenants` | 20 | 67 | 305 | 66.8 | 465 | 72.8 | 6.4× | 1988 | 130 | 15.3× | 17.3 ms | 785 | 22.0× |
| `sales_orgs` | 10 | 24 | 76.2 | 19.0 | 166 | 21.0 | 7.9× | 976 | 39.8 | 24.5× | 9102 | 231 | 39.5× |
| `sales_orgs/templated` | 390 | 24 | 757 | 168 | 3395 | 174 | 19.5× | 27.0 ms | 221 | 121.8× | 262.6 ms | 708 | 371.0× |
| `streaming_service` | 6 | 12 | 52.1 | 10.7 | 92.1 | 12.3 | 7.5× | 464 | 32.6 | 14.3× | 5742 | 324 | 17.7× |
| `tags_n_roles` | 2 | 10 | 64.6 | 14.3 | 108 | 17.9 | 6.0× | 463 | 47.2 | 9.8× | 4034 | 338 | 11.9× |
| `tax_preparer` | 66 | 6 | 155 | 34.2 | 600 | 40.8 | 14.7× | 4659 | 88.8 | 52.5× | 45.2 ms | 572 | 79.0× |
| `verified_access` | 17 | 13 | 137 | 16.1 | 319 | 33.2 | 9.6× | 1988 | 202 | 9.8× | 17.5 ms | 1826 | 9.6× |
| `cbm/tinytodo` | 4 | 9 | 18.1 | 3.14 | 60.9 | 4.46 | 13.6× | 446 | 16.1 | 27.7× | 4299 | 132 | 32.4× |
| `cbm/oopsla/tinytodo` | 4 | 160 | 2801 | 856 | 2844 | 857 | 3.3× | 3231 | 869 | 3.7× | 7533 | 1109 | 6.8× |
| `cbm/oopsla/gdrive` | 5 | 305 | 1929 | 707 | 1969 | 709 | 2.8× | 2326 | 726 | 3.2× | 5904 | 917 | 6.4× |
| `cbm/oopsla/github` | 8 | 605 | 1828 | 708 | 1903 | 710 | 2.7× | 2577 | 732 | 3.5× | 9353 | 1021 | 9.2× |
| `cbm/generated/access_control` | 7 | 47 | 143 | 29.9 | 214 | 33.8 | 6.3× | 851 | 70.2 | 12.1× | 7024 | 371 | 19.0× |
| `cbm/generated/api_gateway` | 7 | 46 | 146 | 30.3 | 217 | 35.8 | 6.1× | 866 | 85.2 | 10.2× | 7358 | 618 | 11.9× |
| `cbm/generated/cdn_edge` | 6 | 62 | 275 | 49.2 | 346 | 52.5 | 6.6× | 974 | 82.5 | 11.8× | 6361 | 335 | 19.0× |
| `cbm/generated/cicd` | 8 | 63 | 323 | 61.2 | 387 | 63.8 | 6.1× | 961 | 87.1 | 11.0× | 7273 | 372 | 19.6× |
| `cbm/generated/cloud_infra` | 7 | 108 | 356 | 78.8 | 420 | 81.7 | 5.1× | 983 | 107 | 9.2× | 6101 | 339 | 18.0× |
| `cbm/generated/data_platform` | 10 | 63 | 413 | 83.7 | 487 | 87.0 | 5.6× | 1155 | 117 | 9.8× | 7936 | 427 | 18.6× |
| `cbm/generated/database_acl` | 10 | 64 | 317 | 63.2 | 388 | 66.4 | 5.9× | 1031 | 95.0 | 10.9× | 7478 | 391 | 19.1× |
| `cbm/generated/decimal_simple` | 5 | 47 | 76.6 | 17.7 | 126 | 20.0 | 6.3× | 563 | 40.8 | 13.8× | 4801 | 219 | 21.9× |
| `cbm/generated/deeply_nested` | 8 | 60 | 605 | 119 | 678 | 124 | 5.5× | 1326 | 168 | 7.9× | 7870 | 643 | 12.2× |
| `cbm/generated/duration_datetime` | 6 | 47 | 138 | 25.2 | 191 | 28.3 | 6.8× | 693 | 58.1 | 11.9× | 6184 | 310 | 20.0× |
| `cbm/generated/financial` | 9 | 63 | 227 | 47.7 | 297 | 50.0 | 6.0× | 933 | 70.0 | 13.3× | 7113 | 298 | 23.9× |
| `cbm/generated/gaming` | 8 | 63 | 251 | 50.2 | 313 | 52.5 | 6.0× | 874 | 72.0 | 12.1× | 7022 | 339 | 20.7× |
| `cbm/generated/healthcare` | 9 | 83 | 499 | 124 | 574 | 128 | 4.5× | 1245 | 158 | 7.9× | 8034 | 469 | 17.1× |
| `cbm/generated/iot_platform` | 8 | 63 | 297 | 65.6 | 359 | 68.0 | 5.3× | 917 | 89.7 | 10.2× | 7402 | 357 | 20.7× |
| `cbm/generated/ip_complex` | 8 | 62 | 192 | 41.3 | 282 | 45.3 | 6.2× | 1100 | 80.8 | 13.6× | 7757 | 332 | 23.3× |
| `cbm/generated/ip_simple` | 5 | 46 | 70.4 | 15.6 | 130 | 18.1 | 7.2× | 666 | 40.1 | 16.6× | 6025 | 261 | 23.1× |
| `cbm/generated/k8s_policies` | 10 | 80 | 484 | 97.1 | 565 | 102 | 5.5× | 1300 | 145 | 8.9× | 8511 | 570 | 14.9× |
| `cbm/generated/many_policies` | 50 | 46 | 202 | 25.1 | 634 | 45.5 | 13.9× | 4541 | 223 | 20.4× | 43.6 ms | 1998 | 21.8× |
| `cbm/generated/nested_attrs` | 6 | 62 | 333 | 72.0 | 375 | 75.1 | 5.0× | 748 | 103 | 7.3× | 5715 | 558 | 10.2× |
| `cbm/generated/rbac_deep` | 8 | 64 | 134 | 34.0 | 187 | 36.0 | 5.2× | 683 | 54.7 | 12.5× | 5807 | 290 | 20.0× |
| `cbm/generated/trading` | 8 | 80 | 370 | 72.7 | 429 | 75.1 | 5.7× | 961 | 96.3 | 10.0× | 6362 | 328 | 19.4× |
| `cbm/generated/warehouse` | 10 | 63 | 371 | 73.1 | 436 | 75.2 | 5.8× | 1019 | 94.7 | 10.8× | 8488 | 426 | 19.9× |

**The batch alone**, ns per request (the batch time without the load, divided by
N), and cedar-policy's time over cedarx's. The load is also split: cedar-policy's
policies come from protobuf where marked (`pb`) and from text otherwise.

| case | cedar, 10 | cedarx, 10 | cedar / cedarx | cedar, 100 | cedarx, 100 | cedar / cedarx | cedar, 1000 | cedarx, 1000 | cedar / cedarx | policies, cedar | entities, cedar | artifact, cedarx | entities, cedarx |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 1,233 | 98 | 12.6× | 1,230 | 96 | 12.8× | 1,228 | 96 | 12.8× | 2.46 pb | 0.55 | 0.30 | 0.58 |
| `hierarchy_in` | 1,313 | 116 | 11.3× | 1,305 | 114 | 11.4× | 1,304 | 114 | 11.5× | 2.48 pb | 4.92 | 0.30 | 2.22 |
| `abac_when` | 1,464 | 154 | 9.5× | 1,456 | 151 | 9.6× | 1,456 | 151 | 9.7× | 3.19 pb | 1.26 | 0.52 | 0.94 |
| `acl_scan` | 7,461 | 116 | 64.2× | 7,462 | 115 | 65.0× | 7,455 | 115 | 65.1× | 40.6 pb | 0.55 | 2.71 | 0.58 |
| `large_context` | 1,181,517 | 52,310 | 22.6× | 1,183,607 | 52,320 | 22.6× | 1,182,258 | 52,312 | 22.6× | 4016 pb | 0.56 | 357 | 0.58 |
| `large_hierarchy` | 196,547 | 14,556 | 13.5× | 196,628 | 14,617 | 13.5× | 196,605 | 14,670 | 13.4× | 662 pb | 26.7 ms | 66.6 | 7391 |
| `bank_transfers` | 14,854 | 340 | 43.7× | 15,002 | 336 | 44.7× | 15,037 | 401 | 37.5× | 107 pb | 183 | 11.3 | 49.6 |
| `clinical_records` | 10,694 | 332 | 32.2× | 10,485 | 327 | 32.1× | 11,317 | 555 | 20.4× | 69.2 pb | 199 | 6.98 | 48.6 |
| `doc_sharing` | 265,409 | 1,484 | 178.9× | 265,414 | 1,717 | 154.5× | 268,488 | 1,859 | 144.4× | 1610 pb | 312 | 125 | 78.4 |
| `guard_flag_false` | 16,477 | 641 | 25.7× | 16,355 | 636 | 25.7× | 16,348 | 641 | 25.5× | 75.0 pb | 34.8 | 7.06 | 11.1 |
| `guard_flag_true` | 23,158 | 1,538 | 15.1× | 20,155 | 1,128 | 17.9× | 20,029 | 1,105 | 18.1× | 93.0 pb | 35.2 | 10.6 | 11.1 |
| `guard_has_role` | 20,465 | 1,358 | 15.1× | 20,360 | 1,373 | 14.8× | 19,369 | 1,233 | 15.7× | 85.7 pb | 34.7 | 8.96 | 11.1 |
| `guard_ip_range` | 23,560 | 772 | 30.5× | 23,506 | 773 | 30.4× | 23,525 | 785 | 30.0× | 99.1 pb | 35.2 | 9.84 | 11.2 |
| `guard_middle` | 17,325 | 646 | 26.8× | 17,157 | 635 | 27.0× | 17,142 | 643 | 26.7× | 100.0 pb | 35.2 | 11.3 | 11.1 |
| `guard_or_reads` | 27,610 | 2,429 | 11.4× | 25,392 | 2,118 | 12.0× | 25,141 | 2,078 | 12.1× | 80.2 pb | 34.8 | 8.54 | 11.3 |
| `guard_scope_in` | 16,908 | 1,029 | 16.4× | 15,909 | 935 | 17.0× | 15,575 | 923 | 16.9× | 99.2 pb | 35.1 | 9.87 | 11.2 |
| `guard_three` | 20,458 | 976 | 21.0× | 19,932 | 925 | 21.5× | 19,869 | 921 | 21.6× | 101 pb | 35.5 | 12.1 | 11.4 |
| `hotel_chains` | 10,500 | 216 | 48.6× | 10,725 | 243 | 44.2× | 11,081 | 296 | 37.5× | 32.2 pb | 26.0 | 6.14 | 8.41 |
| `hotel_chains/templated` | 275,608 | 949 | 290.3× | 273,007 | 1,013 | 269.6× | 272,188 | 1,071 | 254.2× | 679 pb | 14.7 | 155 | 5.19 |
| `iot_fleet` | 14,899 | 382 | 39.0× | 14,367 | 361 | 39.9× | 14,069 | 347 | 40.5× | 121 pb | 151 | 14.4 | 45.5 |
| `k8s_authz` | 19,969 | 592 | 33.7× | 19,547 | 559 | 35.0× | 19,114 | 624 | 30.6× | 172 pb | 114 | 19.1 | 30.7 |
| `ops` | 35,443 | 162 | 218.1× | 39,730 | 584 | 68.0× | 52,056 | 2,136 | 24.4× | 206 pb | 94.0 | 27.4 | 20.9 |
| `saas_tenants` | 16,069 | 605 | 26.6× | 16,833 | 628 | 26.8× | 16,990 | 718 | 23.6× | 82.8 pb | 222 | 7.09 | 59.7 |
| `sales_orgs` | 9,024 | 205 | 44.1× | 8,998 | 208 | 43.2× | 9,026 | 212 | 42.6× | 48.9 pb | 27.3 | 8.86 | 10.1 |
| `sales_orgs/templated` | 263,737 | 530 | 497.3× | 262,046 | 529 | 495.6× | 261,816 | 539 | 485.5× | 732 pb | 25.4 | 159 | 9.27 |
| `streaming_service` | 3,999 | 164 | 24.4× | 4,123 | 219 | 18.8× | 5,690 | 313 | 18.2× | 34.1 pb | 18.0 | 4.85 | 5.81 |
| `tags_n_roles` | 4,306 | 354 | 12.2× | 3,989 | 328 | 12.2× | 3,969 | 323 | 12.3× | 43.8 pb | 20.7 | 7.62 | 6.71 |
| `tax_preparer` | 44,489 | 666 | 66.8× | 45,044 | 546 | 82.5× | 45,037 | 538 | 83.8× | 143 pb | 12.2 | 29.7 | 4.46 |
| `verified_access` | 18,254 | 1,713 | 10.7× | 18,515 | 1,859 | 10.0× | 17,322 | 1,810 | 9.6× | 125 pb | 11.5 | 12.4 | 3.74 |
| `cbm/tinytodo` | 4,273 | 132 | 32.4× | 4,279 | 129 | 33.1× | 4,281 | 129 | 33.1× | 13.3 pb | 4.81 | 1.22 | 1.92 |
| `cbm/oopsla/tinytodo` | 4,309 | 140 | 30.7× | 4,301 | 138 | 31.3× | 4,732 | 254 | 18.6× | 13.1 pb | 2788 | 1.21 | 854 |
| `cbm/oopsla/gdrive` | 3,956 | 177 | 22.4× | 3,965 | 183 | 21.6× | 3,974 | 210 | 18.9× | 14.8 pb | 1915 | 1.71 | 706 |
| `cbm/oopsla/github` | 7,444 | 238 | 31.3× | 7,488 | 244 | 30.6× | 7,525 | 313 | 24.0× | 25.0 pb | 1803 | 5.33 | 702 |
| `cbm/generated/access_control` | 7,109 | 388 | 18.3× | 7,089 | 403 | 17.6× | 6,881 | 341 | 20.2× | 23.3 pb | 119 | 1.85 | 28.1 |
| `cbm/generated/api_gateway` | 7,198 | 551 | 13.1× | 7,203 | 549 | 13.1× | 7,212 | 588 | 12.3× | 25.2 pb | 120 | 1.85 | 28.5 |
| `cbm/generated/cdn_edge` | 7,021 | 330 | 21.3× | 6,986 | 333 | 21.0× | 6,086 | 286 | 21.3× | 21.4 pb | 254 | 1.36 | 47.9 |
| `cbm/generated/cicd` | 6,402 | 263 | 24.3× | 6,381 | 259 | 24.7× | 6,950 | 311 | 22.4× | 31.5 pb | 292 | 2.21 | 59.0 |
| `cbm/generated/cloud_infra` | 6,433 | 284 | 22.7× | 6,270 | 279 | 22.5× | 5,746 | 260 | 22.1× | 27.3 pb | 328 | 1.62 | 77.2 |
| `cbm/generated/data_platform` | 7,420 | 334 | 22.2× | 7,421 | 336 | 22.1× | 7,523 | 344 | 21.9× | 36.7 pb | 377 | 2.71 | 81.0 |
| `cbm/generated/database_acl` | 7,111 | 314 | 22.7× | 7,135 | 318 | 22.5× | 7,160 | 327 | 21.9× | 35.1 pb | 282 | 2.98 | 60.3 |
| `cbm/generated/decimal_simple` | 4,917 | 234 | 21.0× | 4,860 | 231 | 21.1× | 4,724 | 201 | 23.5× | 17.5 pb | 59.0 | 1.19 | 16.5 |
| `cbm/generated/deeply_nested` | 7,311 | 502 | 14.6× | 7,212 | 494 | 14.6× | 7,265 | 524 | 13.9× | 34.2 pb | 570 | 2.81 | 116 |
| `cbm/generated/duration_datetime` | 5,323 | 312 | 17.1× | 5,552 | 329 | 16.9× | 6,047 | 285 | 21.2× | 20.0 pb | 118 | 1.69 | 23.5 |
| `cbm/generated/financial` | 7,064 | 226 | 31.2× | 7,057 | 223 | 31.7× | 6,886 | 250 | 27.5× | 32.2 pb | 195 | 2.12 | 45.6 |
| `cbm/generated/gaming` | 6,188 | 221 | 28.0× | 6,232 | 217 | 28.7× | 6,771 | 289 | 23.4× | 30.5 pb | 221 | 2.42 | 47.8 |
| `cbm/generated/healthcare` | 7,471 | 340 | 22.0× | 7,456 | 338 | 22.1× | 7,535 | 345 | 21.8× | 29.6 pb | 469 | 2.39 | 122 |
| `cbm/generated/iot_platform` | 6,187 | 243 | 25.4× | 6,197 | 242 | 25.6× | 7,105 | 292 | 24.3× | 28.8 pb | 268 | 1.80 | 63.8 |
| `cbm/generated/ip_complex` | 9,092 | 397 | 22.9× | 9,082 | 395 | 23.0× | 7,566 | 291 | 26.0× | 32.8 pb | 159 | 2.00 | 39.3 |
| `cbm/generated/ip_simple` | 5,959 | 246 | 24.3× | 5,958 | 245 | 24.3× | 5,955 | 245 | 24.3× | 18.4 pb | 52.0 | 1.15 | 14.5 |
| `cbm/generated/k8s_policies` | 8,165 | 482 | 16.9× | 8,165 | 482 | 16.9× | 8,028 | 473 | 17.0× | 41.1 pb | 443 | 2.73 | 94.4 |
| `cbm/generated/many_policies` | 43,228 | 2,044 | 21.1× | 43,397 | 1,979 | 21.9× | 43,385 | 1,973 | 22.0× | 160 pb | 41.1 | 12.3 | 12.8 |
| `cbm/generated/nested_attrs` | 4,157 | 308 | 13.5× | 4,148 | 307 | 13.5× | 5,381 | 486 | 11.1× | 23.5 pb | 310 | 2.41 | 69.6 |
| `cbm/generated/rbac_deep` | 5,321 | 199 | 26.7× | 5,490 | 207 | 26.5× | 5,673 | 256 | 22.1× | 24.4 pb | 109 | 2.22 | 31.8 |
| `cbm/generated/trading` | 5,916 | 236 | 25.0× | 5,914 | 236 | 25.1× | 5,993 | 255 | 23.5× | 31.5 pb | 338 | 2.26 | 70.5 |
| `cbm/generated/warehouse` | 6,481 | 216 | 29.9× | 6,478 | 216 | 30.0× | 8,117 | 353 | 23.0× | 36.7 pb | 334 | 3.54 | 69.5 |
<!-- batch-table:end -->

Observations on the batch tables (55 cases; the first 10, 100 or 1000 requests, so
the per-request means differ between N where the first requests are cheaper or
dearer than the rest, as in `ops`):

- Load plus batch, cedar-policy over cedarx: median 6.6× at N = 10, 13.3× at 100 and 19.9× at 1000. The minimum is `cbm/oopsla/github` at N = 10 (2.7×; `cbm/oopsla/gdrive` 2.8×) and `cbm/oopsla/gdrive` at 100 and 1000 (3.2× and 6.4×), where the entity load dominates both sides (`gdrive`: a load of 1929 µs for cedar-policy, 707 µs for cedarx). The maximum is `acl_scan` at N = 10 (26.0×) and `sales_orgs/templated` at 100 and 1000 (121.8× and 371.0×).
- The batch alone, without the load: 9.5× (`abac_when`) to 497.3× (`sales_orgs/templated`) at N = 10, and 9.6× (`verified_access`) to 485.5× (`sales_orgs/templated`) at 1000; median 24.3× and 22.1×. This
  is the per-request ratio of the first table, on programs with the load-time
  rewrites (which the first table does not have), plus the cost of building the
  request, which is a clone of its four parts and a `Request::new` for
  cedar-policy and a repack into a reused buffer for cedarx. `sales_orgs/templated`, `hotel_chains/templated` and `doc_sharing` have the three largest ratios at N = 1000 (485.5×, 254.2× and 144.4×) and at N = 100 (495.6×, 269.6× and 154.5×, with `tax_preparer` at 82.5×); at N = 10 `sales_orgs/templated` (497.3×), `hotel_chains/templated` (290.3×), `ops` (218.1×) and `doc_sharing` (178.9×) are the four largest. `tax_preparer` is 66.8× at N = 10 and 83.8× at N = 1000 with its 64 links.
- The load is a larger share of cedarx's time than of cedar-policy's. At N = 10
  it is a median 91% of cedarx's total and 61% of cedar-policy's; at 1000, 8.2% and 1.6%. The load is 2.6× (`cbm/oopsla/github`) to 12.5× (`acl_scan`)
  faster on cedarx, median 4.8×; cedarx's load includes `fuse_program`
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
Measured 2026-12-22 on one AMD EPYC 9R14, one run, by `cedarx/scripts/bench_relink.py`.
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
| `hotel_chains/templated` | 384 | add 1 | 9.47 | 0.49 | 10.6 | 0.85 | 140 | 142 | 1.19 |
| `hotel_chains/templated` | 384 | add 10 | 9.45 | 0.51 | 10.8 | 0.86 | 146 | 146 | 8.18 |
| `hotel_chains/templated` | 384 | add 100 | 9.68 | 0.64 | 11.1 | 0.93 | 181 | 179 | 103 |
| `hotel_chains/templated` | 384 | remove 10 | 9.41 | 0.49 | 10.5 | 0.84 | 141 | 141 | 3.71 |
| `sales_orgs/templated` | 384 | add 1 | 9.54 | 0.57 | 11.5 | 1.25 | 150 | 149 | 1.25 |
| `sales_orgs/templated` | 384 | add 10 | 9.56 | 0.59 | 11.7 | 1.29 | 167 | 166 | 8.34 |
| `sales_orgs/templated` | 384 | add 100 | 9.90 | 0.73 | 12.3 | 1.34 | 189 | 192 | 103 |
| `sales_orgs/templated` | 384 | remove 10 | 9.71 | 0.57 | 11.6 | 1.25 | 154 | 153 | 3.65 |
| `tax_preparer` | 64 | add 1 | 8.35 | 0.14 | 8.24 | 0.12 | 26.9 | 26.7 | 0.92 |
| `tax_preparer` | 64 | add 10 | 8.34 | 0.15 | 8.24 | 0.13 | 30.7 | 30.3 | 7.65 |
| `tax_preparer` | 64 | add 100 | 8.77 | 0.33 | 9.04 | 0.24 | 68.7 | 68.2 | 79.9 |
| `tax_preparer` | 64 | remove 10 | 8.25 | 0.13 | 8.20 | 0.11 | 22.8 | 22.6 | 2.84 |
<!-- relink-table:end -->

Observations:

- Relink against recompile, as processes: `cedarc relink` takes 7.54 ms (`tax_preparer`, remove 10) to 9.86 ms (`sales_orgs/templated`, add 1), and `cedarc --full` of the changed set 7.57 ms (`tax_preparer`, remove 10) to 12.4 ms (`sales_orgs/templated`, add 100). The relink is faster on all twelve rows, by 0.03 ms (`tax_preparer`, remove 10) to 3.25 ms (`sales_orgs/templated`, add 100). On `tax_preparer` the difference is 0.03 to 0.40 ms, and on the two cases with 384 links 1.75 to 3.25 ms.
- In process, `cedarc::relink` takes 0.14 ms (`tax_preparer`, remove 10) to 0.77 ms
  (`sales_orgs/templated`, add 100), so most of the time of `cedarc relink` is the
  start of the process and the files (on `tax_preparer`, remove 10, 0.14 of 7.54 ms). Against `cedarc::compile_artifact` in process, the relink is 1.14× (`tax_preparer`, remove 10) to 3.46× (`sales_orgs/templated`, add 1) faster
  on eleven rows, and 0.95× on `tax_preparer`, add 100 (0.38 against 0.36 ms), where
  compiling the policies is cheap. A relink decodes the artifact, section 2 and
  the `.cesc` and writes every row again. Adding 100 links instead of 1 adds 0.15 ms (`hotel_chains/templated`) to 0.19 ms (`tax_preparer`)
  to the relink in process.
- The load cost of section 2: `from_bytes` with and without it differ by at most 3.5 µs, in 22.6 to 192 µs, with no consistent sign (26.9 against 26.7 µs on `tax_preparer`, add 1; 189 against 192 µs on `sales_orgs/templated`, add 100). The sizes of the artifacts with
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
Measured 2026-12-22 on one AMD EPYC 9R14, one run, by `cedarx/scripts/memory_table.py` (at most 10000 requests per case). Sizes in bytes, KB and MB of 1000 bytes.

**Live heap after loading**: the live bytes of the loaded structure, the input bytes not counted. Policies: cedar-policy's `PolicySet` from the text (`from_str`) and from protobuf (`decode`), cedarx's `UncheckedPolicySet::from_bytes` on the full and the decision artifact. Entities, with no schema: cedar-policy's `Entities` from JSON (`from_json_str`) and protobuf (`decode`), cedarx's `UncheckedStore` (`UncheckedStore::from_json` and `UncheckedStore::from_protobuf` leave the same live bytes on every case). The schema: cedar-policy's `Schema` from protobuf (`decode`) and cedarx's `CompiledSchema::from_bytes` on the `.cesc`. *With validation*: cedar-policy's `Schema` (`decode`), `PolicySet` (`decode`) and `Entities` validated with the schema (`decode_unchecked`, then `from_entities`), against cedarx's `PolicySet::from_bytes` (full artifact and `.cesc`) and the checked store (`UncheckedStore::from_protobuf`, then `PolicySet::check_store`). For reference, the size of the full artifact and the number of instructions of its program, which cedarx holds as one `Op` of 40 bytes and one `u32` stack height each.

| case | policies | full artifact | instructions (full) | text (cedar) | protobuf (cedar) | full (cedarx) | decision (cedarx) | text / full | entities | JSON (cedar) | protobuf (cedar) | store (cedarx) | protobuf / store | schema (cedar) | compiled schema (cedarx) | validated (cedar) | validated (cedarx) | cedar / cedarx, validated |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 1 | 142 B | 5 | 2.73 KB | 2.57 KB | 342 B | 474 B | 8.0× | 1 | 876 B | 852 B | 67 B | 12.7× | 4.99 KB | 1.27 KB | 8.13 KB | 1.71 KB | 4.7× |
| `hierarchy_in` | 1 | 144 B | 5 | 2.74 KB | 2.57 KB | 344 B | 476 B | 8.0× | 7 | 4.76 KB | 4.47 KB | 536 B | 8.3× | 5.38 KB | 1.32 KB | 13.2 KB | 2.23 KB | 5.9× |
| `abac_when` | 1 | 194 B | 18 | 3.86 KB | 3.66 KB | 904 B | 948 B | 4.3× | 2 | 2.91 KB | 2.86 KB | 157 B | 18.2× | 6.11 KB | 1.69 KB | 12.3 KB | 2.79 KB | 4.4× |
| `acl_scan` | 20 | 1.2 KB | 101 | 31.9 KB | 29.8 KB | 5.87 KB | 8.51 KB | 5.4× | 1 | 876 B | 852 B | 67 B | 12.7× | 4.99 KB | 1.27 KB | 35.3 KB | 7.24 KB | 4.9× |
| `large_context` | 100 | 71.6 KB | 13701 | 4.02 MB | 3.78 MB | 613 KB | 617 KB | 6.6× | 1 | 876 B | 852 B | 67 B | 12.7× | 11.7 KB | 3.49 KB | 3.79 MB | 616 KB | 6.1× |
| `large_hierarchy` | 100 | 19.3 KB | 3401 | 556 KB | 516 KB | 157 KB | 162 KB | 3.5× | 6223 | 24.2 MB | 22.9 MB | 1.53 MB | 14.9× | 8.27 KB | 1.84 KB | 23.4 MB | 1.69 MB | 13.8× |
| `bank_transfers` | 19 | 3.29 KB | 491 | 89.3 KB | 89.7 KB | 23.4 KB | 25.2 KB | 3.8× | 52 | 175 KB | 181 KB | 13.9 KB | 13.0× | 26.5 KB | 5.81 KB | 295 KB | 43.2 KB | 6.8× |
| `clinical_records` | 14 | 2.14 KB | 274 | 60.9 KB | 58.3 KB | 13.4 KB | 14.3 KB | 4.6× | 49 | 146 KB | 153 KB | 12.8 KB | 11.9× | 27.4 KB | 5.43 KB | 237 KB | 31.7 KB | 7.5× |
| `doc_sharing` | 406 | 33.8 KB | 7100 | 1.23 MB | 1.32 MB | 333 KB | 404 KB | 3.7× | 101 | 301 KB | 314 KB | 26.6 KB | 11.8× | 29.5 KB | 3.75 KB | 1.66 MB | 363 KB | 4.6× |
| `guard_flag_false` | 20 | 1.88 KB | 281 | 60.5 KB | 55.7 KB | 13.6 KB | 14.5 KB | 4.4× | 19 | 49.4 KB | 48.4 KB | 3.32 KB | 14.6× | 8.62 KB | 2.48 KB | 112 KB | 19.4 KB | 5.8× |
| `guard_flag_true` | 20 | 2.77 KB | 421 | 75.9 KB | 70.1 KB | 19.9 KB | 6.89 KB | 3.8× | 19 | 49.4 KB | 48.4 KB | 3.32 KB | 14.6× | 8.62 KB | 2.48 KB | 127 KB | 25.8 KB | 4.9× |
| `guard_has_role` | 20 | 2.3 KB | 381 | 70 KB | 64.3 KB | 18 KB | 18.9 KB | 3.9× | 19 | 49.4 KB | 48.4 KB | 2.94 KB | 16.5× | 8.62 KB | 2.48 KB | 121 KB | 23.5 KB | 5.2× |
| `guard_ip_range` | 20 | 3.05 KB | 321 | 73.3 KB | 79.4 KB | 16.1 KB | 17 KB | 4.6× | 19 | 49.4 KB | 48.4 KB | 2.94 KB | 16.5× | 8.62 KB | 2.48 KB | 136 KB | 21.5 KB | 6.3× |
| `guard_middle` | 20 | 3.12 KB | 461 | 82.1 KB | 75.8 KB | 21.9 KB | 22.8 KB | 3.7× | 19 | 49.4 KB | 48.4 KB | 2.94 KB | 16.5× | 8.62 KB | 2.48 KB | 133 KB | 27.4 KB | 4.8× |
| `guard_or_reads` | 20 | 2.24 KB | 341 | 63.8 KB | 58.6 KB | 16.3 KB | 17.2 KB | 3.9× | 19 | 49.4 KB | 48.4 KB | 3.32 KB | 14.6× | 8.62 KB | 2.48 KB | 115 KB | 22.1 KB | 5.2× |
| `guard_scope_in` | 20 | 2.73 KB | 441 | 73.4 KB | 67.4 KB | 20.8 KB | 21.7 KB | 3.5× | 19 | 49.4 KB | 48.4 KB | 3.32 KB | 14.6× | 8.62 KB | 2.48 KB | 124 KB | 26.6 KB | 4.7× |
| `guard_three` | 20 | 2.9 KB | 481 | 84.9 KB | 78.7 KB | 22.5 KB | 23.3 KB | 3.8× | 19 | 49.4 KB | 48.4 KB | 2.94 KB | 16.5× | 8.62 KB | 2.48 KB | 135 KB | 27.9 KB | 4.9× |
| `hotel_chains` | 6 | 2.21 KB | 241 | 30 KB | 25.3 KB | 12 KB | 14.6 KB | 2.5× | 22 | 27.6 KB | 26.7 KB | 2.34 KB | 11.4× | 29.1 KB | 4.56 KB | 77.7 KB | 18.9 KB | 4.1× |
| `hotel_chains/templated` | 384 | 34.1 KB | 1 | 1.57 MB | 732 KB | 124 KB | 138 KB | 12.7× | 22 | 15.3 KB | 14.5 KB | 1.57 KB | 9.3× | 25.9 KB | 3.8 KB | 769 KB | 129 KB | 6.0× |
| `iot_fleet` | 23 | 4.31 KB | 575 | 98 KB | 95.7 KB | 28 KB | 25.5 KB | 3.5× | 53 | 145 KB | 151 KB | 12.3 KB | 12.2× | 37.1 KB | 5.95 KB | 290 KB | 46.3 KB | 6.3× |
| `k8s_authz` | 24 | 6.07 KB | 762 | 129 KB | 124 KB | 37.7 KB | 70.8 KB | 3.4× | 62 | 148 KB | 152 KB | 13.3 KB | 11.4× | 37.4 KB | 6.33 KB | 311 KB | 57.3 KB | 5.4× |
| `ops` | 37 | 6.45 KB | 1096 | 145 KB | 153 KB | 52.3 KB | 57.5 KB | 2.8× | 15 | 65 KB | 66.3 KB | 5.05 KB | 13.1× | 18.8 KB | 4.49 KB | 237 KB | 61.9 KB | 3.8× |
| `saas_tenants` | 20 | 2.35 KB | 295 | 71.9 KB | 68.9 KB | 14.7 KB | 19 KB | 4.9× | 67 | 197 KB | 207 KB | 14.7 KB | 14.0× | 47 KB | 7.01 KB | 314 KB | 36.5 KB | 8.6× |
| `sales_orgs` | 10 | 2.59 KB | 364 | 45.4 KB | 43 KB | 17.4 KB | 18.4 KB | 2.6× | 24 | 30.9 KB | 29.6 KB | 3.39 KB | 8.7× | 58.9 KB | 9.1 KB | 123 KB | 30 KB | 4.1× |
| `sales_orgs/templated` | 390 | 41.3 KB | 147 | 1.56 MB | 756 KB | 142 KB | 162 KB | 10.9× | 24 | 29.7 KB | 28.5 KB | 2.88 KB | 9.9× | 57.4 KB | 8.77 KB | 833 KB | 154 KB | 5.4× |
| `streaming_service` | 6 | 1.46 KB | 198 | 32 KB | 32.1 KB | 9.42 KB | 7.05 KB | 3.4× | 12 | 25.9 KB | 25.6 KB | 1.59 KB | 16.1× | 15.7 KB | 4.05 KB | 72.5 KB | 15.1 KB | 4.8× |
| `tags_n_roles` | 2 | 2.47 KB | 384 | 44.8 KB | 38.1 KB | 17.7 KB | 17.9 KB | 2.5× | 10 | 28.5 KB | 28.1 KB | 1.72 KB | 16.4× | 19 KB | 3.43 KB | 82.1 KB | 22.9 KB | 3.6× |
| `tax_preparer` | 66 | 8.42 KB | 39 | 210 KB | 144 KB | 27.2 KB | 31.5 KB | 7.7× | 6 | 15.5 KB | 15.7 KB | 1.46 KB | 10.8× | 10.2 KB | 2.84 KB | 169 KB | 31.6 KB | 5.4× |
| `verified_access` | 17 | 3.81 KB | 427 | 93.5 KB | 90.8 KB | 21.7 KB | 22.8 KB | 4.3× | 13 | 20.5 KB | 21 KB | 1.15 KB | 18.3× | 17.8 KB | 4.31 KB | 129 KB | 27.2 KB | 4.7× |
| `cbm/tinytodo` | 4 | 537 B | 44 | 12.2 KB | 10.8 KB | 2.4 KB | 4.05 KB | 5.1× | 9 | 5.18 KB | 4.96 KB | 572 B | 8.7× | 25 KB | 4.28 KB | 38.3 KB | 7.28 KB | 5.3× |
| `cbm/oopsla/tinytodo` | 4 | 537 B | 44 | 12.2 KB | 10.8 KB | 2.4 KB | 4.05 KB | 5.1× | 160 | 1.78 MB | 1.75 MB | 290 KB | 6.0× | 25 KB | 4.28 KB | 1.78 MB | 297 KB | 6.0× |
| `cbm/oopsla/gdrive` | 5 | 658 B | 71 | 13.5 KB | 12 KB | 3.62 KB | 4.01 KB | 3.7× | 305 | 1.54 MB | 1.43 MB | 146 KB | 9.8× | 16 KB | 3.44 KB | 1.46 MB | 153 KB | 9.5× |
| `cbm/oopsla/github` | 8 | 1.48 KB | 231 | 19.5 KB | 19.4 KB | 10.9 KB | 9.98 KB | 1.8× | 605 | 1.36 MB | 1.25 MB | 175 KB | 7.1× | 22.5 KB | 4.08 KB | 1.28 MB | 190 KB | 6.7× |
| `cbm/generated/access_control` | 7 | 617 B | 70 | 18.3 KB | 18.1 KB | 3.54 KB | 3.76 KB | 5.2× | 47 | 96.4 KB | 94.9 KB | 10.8 KB | 8.7× | 9.73 KB | 2.6 KB | 122 KB | 17 KB | 7.2× |
| `cbm/generated/api_gateway` | 7 | 679 B | 67 | 19.2 KB | 18.7 KB | 3.48 KB | 3.87 KB | 5.5× | 46 | 106 KB | 104 KB | 12.1 KB | 8.6× | 10.2 KB | 2.85 KB | 133 KB | 18.5 KB | 7.2× |
| `cbm/generated/cdn_edge` | 6 | 544 B | 45 | 16.3 KB | 17.9 KB | 2.44 KB | 2.84 KB | 6.7× | 62 | 184 KB | 181 KB | 12.4 KB | 14.6× | 12.9 KB | 2.96 KB | 211 KB | 17.8 KB | 11.9× |
| `cbm/generated/cicd` | 8 | 840 B | 87 | 23.3 KB | 24.4 KB | 4.47 KB | 4.91 KB | 5.2× | 63 | 209 KB | 206 KB | 20.7 KB | 9.9× | 16.2 KB | 4.23 KB | 245 KB | 29.4 KB | 8.3× |
| `cbm/generated/cloud_infra` | 7 | 656 B | 58 | 20.1 KB | 23 KB | 3.1 KB | 3.76 KB | 6.5× | 108 | 285 KB | 278 KB | 27.8 KB | 10.0× | 17.1 KB | 4.57 KB | 318 KB | 35.5 KB | 9.0× |
| `cbm/generated/data_platform` | 10 | 976 B | 100 | 27.5 KB | 27.5 KB | 5.16 KB | 5.6 KB | 5.3× | 63 | 263 KB | 261 KB | 20.6 KB | 12.6× | 18.8 KB | 4.58 KB | 306 KB | 30.4 KB | 10.1× |
| `cbm/generated/database_acl` | 10 | 983 B | 118 | 27.2 KB | 27 KB | 5.92 KB | 6.09 KB | 4.6× | 64 | 181 KB | 178 KB | 20.8 KB | 8.5× | 19.6 KB | 4.37 KB | 223 KB | 31.2 KB | 7.2× |
| `cbm/generated/decimal_simple` | 5 | 415 B | 37 | 13.4 KB | 14.9 KB | 1.97 KB | 2.23 KB | 6.8× | 47 | 62.5 KB | 60.9 KB | 6.87 KB | 8.9× | 8.53 KB | 2.41 KB | 83.8 KB | 11.3 KB | 7.4× |
| `cbm/generated/deeply_nested` | 8 | 1.03 KB | 101 | 25.2 KB | 26 KB | 5.13 KB | 5.44 KB | 4.9× | 60 | 397 KB | 395 KB | 36.5 KB | 10.8× | 19.1 KB | 5.07 KB | 439 KB | 46.7 KB | 9.4× |
| `cbm/generated/duration_datetime` | 6 | 576 B | 60 | 16.8 KB | 16.3 KB | 3.09 KB | 3.4 KB | 5.4× | 47 | 101 KB | 98.9 KB | 6.84 KB | 14.4× | 9.46 KB | 2.58 KB | 124 KB | 12.5 KB | 9.9× |
| `cbm/generated/financial` | 9 | 731 B | 75 | 23.6 KB | 24.8 KB | 3.91 KB | 4.31 KB | 6.0× | 63 | 163 KB | 159 KB | 13.2 KB | 12.1× | 14.5 KB | 3.95 KB | 198 KB | 21.1 KB | 9.4× |
| `cbm/generated/gaming` | 8 | 816 B | 93 | 22.9 KB | 23.5 KB | 4.67 KB | 4.84 KB | 4.9× | 63 | 167 KB | 164 KB | 12.7 KB | 13.0× | 14.6 KB | 4.04 KB | 202 KB | 21.4 KB | 9.4× |
| `cbm/generated/healthcare` | 9 | 833 B | 95 | 23.7 KB | 23.2 KB | 4.81 KB | 4.8 KB | 4.9× | 83 | 342 KB | 337 KB | 27.1 KB | 12.4× | 17.6 KB | 4.46 KB | 377 KB | 36.4 KB | 10.4× |
| `cbm/generated/iot_platform` | 8 | 683 B | 65 | 21.4 KB | 22.7 KB | 3.43 KB | 3.87 KB | 6.2× | 63 | 200 KB | 197 KB | 21.5 KB | 9.1× | 16 KB | 4.28 KB | 235 KB | 29.3 KB | 8.0× |
| `cbm/generated/ip_complex` | 8 | 726 B | 73 | 23.8 KB | 27.9 KB | 3.79 KB | 4.46 KB | 6.3× | 62 | 161 KB | 159 KB | 12.5 KB | 12.7× | 11.9 KB | 2.76 KB | 198 KB | 19.1 KB | 10.4× |
| `cbm/generated/ip_simple` | 5 | 454 B | 34 | 14.2 KB | 16.4 KB | 1.89 KB | 2.37 KB | 7.5× | 46 | 62.3 KB | 60.9 KB | 4.57 KB | 13.3× | 6.69 KB | 1.77 KB | 83.7 KB | 8.26 KB | 10.1× |
| `cbm/generated/k8s_policies` | 10 | 962 B | 91 | 28.6 KB | 30.8 KB | 4.77 KB | 5.11 KB | 6.0× | 80 | 290 KB | 285 KB | 23.8 KB | 12.0× | 17.8 KB | 4.53 KB | 333 KB | 33.2 KB | 10.0× |
| `cbm/generated/many_policies` | 50 | 3.29 KB | 468 | 114 KB | 103 KB | 23.2 KB | 23.9 KB | 4.9× | 46 | 57.9 KB | 56.4 KB | 4.63 KB | 12.2× | 6.05 KB | 1.66 KB | 166 KB | 29.5 KB | 5.6× |
| `cbm/generated/nested_attrs` | 6 | 870 B | 78 | 18.5 KB | 17.9 KB | 4.03 KB | 4.16 KB | 4.6× | 62 | 216 KB | 213 KB | 20.5 KB | 10.4× | 17.5 KB | 4.55 KB | 248 KB | 29.1 KB | 8.5× |
| `cbm/generated/rbac_deep` | 8 | 748 B | 89 | 20.3 KB | 18.5 KB | 4.5 KB | 4.58 KB | 4.5× | 64 | 132 KB | 128 KB | 12.3 KB | 10.4× | 15.2 KB | 2.65 KB | 161 KB | 19.5 KB | 8.2× |
| `cbm/generated/trading` | 8 | 774 B | 85 | 23.3 KB | 25 KB | 4.31 KB | 4.53 KB | 5.4× | 80 | 219 KB | 215 KB | 22.1 KB | 9.7× | 13.8 KB | 4.02 KB | 253 KB | 30.5 KB | 8.3× |
| `cbm/generated/warehouse` | 10 | 1.06 KB | 138 | 29.6 KB | 29 KB | 6.79 KB | 6.79 KB | 4.4× | 63 | 211 KB | 208 KB | 20.7 KB | 10.0× | 15.7 KB | 4.24 KB | 251 KB | 31.8 KB | 7.9× |

**High-water mark during loading**: the largest live heap during the load, above the live heap before it (the input not counted), for the loads of the table above.

| case | text (cedar) | protobuf (cedar) | full (cedarx) | decision (cedarx) | text / full | JSON (cedar) | protobuf (cedar) | store, JSON (cedarx) | store, protobuf (cedarx) | protobuf (cedar) / store, protobuf | validated (cedar) | validated (cedarx) | cedar / cedarx, validated |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 63.4 KB | 4.27 KB | 494 B | 634 B | 128.3× | 4.76 KB | 4.74 KB | 265 B | 203 B | 23.3× | 13.1 KB | 1.85 KB | 7.1× |
| `hierarchy_in` | 63.4 KB | 4.27 KB | 500 B | 640 B | 126.7× | 15.2 KB | 14.9 KB | 1.6 KB | 1.29 KB | 11.5× | 26.8 KB | 2.99 KB | 9.0× |
| `abac_when` | 111 KB | 5.1 KB | 1.09 KB | 1.13 KB | 102.2× | 7.3 KB | 7.25 KB | 740 B | 523 B | 13.9× | 19.8 KB | 3.15 KB | 6.3× |
| `acl_scan` | 150 KB | 39.7 KB | 7.22 KB | 10 KB | 20.8× | 4.76 KB | 4.74 KB | 265 B | 203 B | 23.3× | 44.7 KB | 8.53 KB | 5.2× |
| `large_context` | 17.9 MB | 3.82 MB | 684 KB | 688 KB | 26.2× | 4.76 KB | 4.74 KB | 265 B | 203 B | 23.3× | 3.83 MB | 687 KB | 5.6× |
| `large_hierarchy` | 1.92 MB | 564 KB | 178 KB | 182 KB | 10.8× | 33.9 MB | 32.6 MB | 5.11 MB | 3.66 MB | 8.9× | 53.5 MB | 3.82 MB | 14.0× |
| `bank_transfers` | 456 KB | 99.2 KB | 27 KB | 28.7 KB | 16.9× | 247 KB | 253 KB | 27 KB | 22.4 KB | 11.3× | 509 KB | 51.6 KB | 9.9× |
| `clinical_records` | 290 KB | 65.3 KB | 15.7 KB | 16.6 KB | 18.5× | 217 KB | 224 KB | 24.9 KB | 21.1 KB | 10.6× | 413 KB | 39.9 KB | 10.3× |
| `doc_sharing` | 4.25 MB | 1.51 MB | 366 KB | 441 KB | 11.6× | 445 KB | 459 KB | 56.3 KB | 44.6 KB | 10.3× | 2.05 MB | 381 KB | 5.4× |
| `guard_flag_false` | 282 KB | 65.6 KB | 15.5 KB | 16.3 KB | 18.2× | 81.2 KB | 80.2 KB | 6.23 KB | 5.04 KB | 15.9× | 182 KB | 21.2 KB | 8.6× |
| `guard_flag_true` | 318 KB | 80 KB | 22.5 KB | 7.79 KB | 14.1× | 81.2 KB | 80.2 KB | 6.19 KB | 5.04 KB | 15.9× | 196 KB | 27.5 KB | 7.1× |
| `guard_has_role` | 310 KB | 74.3 KB | 20.3 KB | 21.2 KB | 15.2× | 81.2 KB | 80.2 KB | 6.34 KB | 4.66 KB | 17.2× | 190 KB | 25.2 KB | 7.5× |
| `guard_ip_range` | 356 KB | 89.3 KB | 19.4 KB | 20.2 KB | 18.4× | 81.2 KB | 80.2 KB | 5.85 KB | 4.66 KB | 17.2× | 205 KB | 23.3 KB | 8.8× |
| `guard_middle` | 328 KB | 85.8 KB | 25 KB | 25.9 KB | 13.1× | 81.2 KB | 80.2 KB | 5.81 KB | 4.66 KB | 17.2× | 202 KB | 29.1 KB | 6.9× |
| `guard_or_reads` | 319 KB | 68.5 KB | 18.5 KB | 19.4 KB | 17.2× | 81.2 KB | 80.2 KB | 6.52 KB | 5.04 KB | 15.9× | 184 KB | 23.8 KB | 7.7× |
| `guard_scope_in` | 319 KB | 77.3 KB | 23.4 KB | 24.3 KB | 13.6× | 81.2 KB | 80.2 KB | 6.52 KB | 5.04 KB | 15.9× | 193 KB | 28.4 KB | 6.8× |
| `guard_three` | 380 KB | 88.7 KB | 25.3 KB | 26.1 KB | 15.0× | 81.2 KB | 80.2 KB | 5.85 KB | 4.66 KB | 17.2× | 205 KB | 29.6 KB | 6.9× |
| `hotel_chains` | 227 KB | 28.6 KB | 14.4 KB | 17.3 KB | 15.8× | 61.1 KB | 60.2 KB | 6.35 KB | 4.67 KB | 12.9× | 131 KB | 21.2 KB | 6.2× |
| `hotel_chains/templated` | 6.62 MB | 1.13 MB | 124 KB | 138 KB | 53.5× | 48.9 KB | 48.1 KB | 5.24 KB | 3.9 KB | 12.3× | 1.16 MB | 131 KB | 8.8× |
| `iot_fleet` | 441 KB | 107 KB | 32.6 KB | 29.6 KB | 13.5× | 218 KB | 224 KB | 24.6 KB | 20 KB | 11.2× | 468 KB | 54 KB | 8.7× |
| `k8s_authz` | 505 KB | 136 KB | 44.6 KB | 81.2 KB | 11.3× | 263 KB | 267 KB | 27.8 KB | 21.3 KB | 12.5× | 559 KB | 65.3 KB | 8.6× |
| `ops` | 739 KB | 171 KB | 58.7 KB | 64 KB | 12.6× | 94.3 KB | 95.6 KB | 9.8 KB | 7.84 KB | 12.2× | 298 KB | 64.7 KB | 4.6× |
| `saas_tenants` | 280 KB | 78.8 KB | 17.3 KB | 21.8 KB | 16.2× | 318 KB | 328 KB | 32.5 KB | 25 KB | 13.1× | 595 KB | 46.7 KB | 12.7× |
| `sales_orgs` | 230 KB | 48.2 KB | 20.4 KB | 21.3 KB | 11.3× | 66.2 KB | 64.9 KB | 9.75 KB | 7.37 KB | 8.8× | 192 KB | 33.9 KB | 5.7× |
| `sales_orgs/templated` | 5.13 MB | 1.16 MB | 142 KB | 162 KB | 36.0× | 65 KB | 63.7 KB | 8.97 KB | 6.67 KB | 9.6× | 1.21 MB | 158 KB | 7.7× |
| `streaming_service` | 209 KB | 35.3 KB | 10.9 KB | 8.09 KB | 19.2× | 43.4 KB | 43.1 KB | 3.15 KB | 2.43 KB | 17.7× | 110 KB | 15.9 KB | 6.9× |
| `tags_n_roles` | 322 KB | 39.9 KB | 20.2 KB | 20.4 KB | 15.9× | 45.1 KB | 44.7 KB | 4.22 KB | 4.18 KB | 10.7× | 114 KB | 25.3 KB | 4.5× |
| `tax_preparer` | 720 KB | 212 KB | 27.3 KB | 31.6 KB | 26.3× | 24.5 KB | 24.8 KB | 2.66 KB | 2.12 KB | 11.7× | 222 KB | 32.2 KB | 6.9× |
| `verified_access` | 462 KB | 99.4 KB | 25.9 KB | 27 KB | 17.9× | 38.6 KB | 39.1 KB | 3.05 KB | 2.28 KB | 17.1× | 167 KB | 30.2 KB | 5.5× |
| `cbm/tinytodo` | 141 KB | 13.2 KB | 3.05 KB | 4.83 KB | 46.3× | 20.8 KB | 20.6 KB | 1.66 KB | 1.34 KB | 15.4× | 61 KB | 8.04 KB | 7.6× |
| `cbm/oopsla/tinytodo` | 141 KB | 13.2 KB | 3.05 KB | 4.83 KB | 46.3× | 2.05 MB | 2.02 MB | 378 KB | 335 KB | 6.0× | 2.4 MB | 341 KB | 7.0× |
| `cbm/oopsla/gdrive` | 147 KB | 14.9 KB | 4.31 KB | 4.7 KB | 34.2× | 2.15 MB | 2.04 MB | 489 KB | 345 KB | 5.9× | 3.19 MB | 352 KB | 9.0× |
| `cbm/oopsla/github` | 158 KB | 23.7 KB | 12.4 KB | 11.2 KB | 12.8× | 2.39 MB | 2.28 MB | 563 KB | 378 KB | 6.0× | 3.35 MB | 393 KB | 8.5× |
| `cbm/generated/access_control` | 159 KB | 21.8 KB | 4.12 KB | 4.33 KB | 38.7× | 165 KB | 163 KB | 17.4 KB | 15.5 KB | 10.5× | 271 KB | 21.7 KB | 12.5× |
| `cbm/generated/api_gateway` | 163 KB | 22.4 KB | 4.18 KB | 4.58 KB | 39.0× | 174 KB | 172 KB | 20 KB | 16.7 KB | 10.3× | 280 KB | 23.1 KB | 12.1× |
| `cbm/generated/cdn_edge` | 162 KB | 21.2 KB | 3 KB | 3.4 KB | 54.0× | 299 KB | 297 KB | 21.5 KB | 18 KB | 16.5× | 452 KB | 23.4 KB | 19.3× |
| `cbm/generated/cicd` | 205 KB | 28.8 KB | 5.37 KB | 5.8 KB | 38.3× | 325 KB | 321 KB | 32.1 KB | 28.6 KB | 11.3× | 487 KB | 37.3 KB | 13.1× |
| `cbm/generated/cloud_infra` | 204 KB | 26.8 KB | 3.82 KB | 4.51 KB | 53.5× | 433 KB | 426 KB | 52.2 KB | 45 KB | 9.5× | 677 KB | 52.7 KB | 12.8× |
| `cbm/generated/data_platform` | 216 KB | 32.7 KB | 6.18 KB | 6.62 KB | 34.9× | 379 KB | 376 KB | 31.1 KB | 28.3 KB | 13.3× | 548 KB | 38.1 KB | 14.4× |
| `cbm/generated/database_acl` | 188 KB | 32.2 KB | 6.92 KB | 7.06 KB | 27.1× | 296 KB | 294 KB | 33.4 KB | 29 KB | 10.1× | 466 KB | 39.3 KB | 11.8× |
| `cbm/generated/decimal_simple` | 153 KB | 17.8 KB | 2.37 KB | 2.63 KB | 64.4× | 131 KB | 129 KB | 14.6 KB | 11.5 KB | 11.2× | 207 KB | 15.9 KB | 13.0× |
| `cbm/generated/deeply_nested` | 206 KB | 30.3 KB | 6.18 KB | 6.47 KB | 33.4× | 512 KB | 510 KB | 46 KB | 43.9 KB | 11.6× | 667 KB | 54.1 KB | 12.3× |
| `cbm/generated/duration_datetime` | 153 KB | 19.6 KB | 3.64 KB | 3.94 KB | 42.0× | 169 KB | 167 KB | 14.6 KB | 11.5 KB | 14.6× | 273 KB | 17.2 KB | 15.9× |
| `cbm/generated/financial` | 185 KB | 29.5 KB | 4.64 KB | 5.02 KB | 39.8× | 279 KB | 276 KB | 26.3 KB | 22.1 KB | 12.5× | 448 KB | 30 KB | 14.9× |
| `cbm/generated/gaming` | 177 KB | 27.8 KB | 5.46 KB | 5.61 KB | 32.4× | 283 KB | 280 KB | 24.7 KB | 20.6 KB | 13.6× | 444 KB | 29.3 KB | 15.1× |
| `cbm/generated/healthcare` | 201 KB | 27.9 KB | 5.67 KB | 5.6 KB | 35.4× | 474 KB | 469 KB | 48.5 KB | 41.9 KB | 11.2× | 687 KB | 51.2 KB | 13.4× |
| `cbm/generated/iot_platform` | 175 KB | 27 KB | 4.14 KB | 4.58 KB | 42.3× | 316 KB | 313 KB | 34.6 KB | 29.4 KB | 10.6× | 476 KB | 37.2 KB | 12.8× |
| `cbm/generated/ip_complex` | 214 KB | 32.2 KB | 4.57 KB | 5.26 KB | 46.9× | 277 KB | 274 KB | 24.2 KB | 20.3 KB | 13.5× | 439 KB | 26.9 KB | 16.3× |
| `cbm/generated/ip_simple` | 156 KB | 19.3 KB | 2.38 KB | 2.88 KB | 65.7× | 130 KB | 129 KB | 11 KB | 9.2 KB | 14.0× | 206 KB | 12.9 KB | 16.0× |
| `cbm/generated/k8s_policies` | 229 KB | 36 KB | 5.78 KB | 6.1 KB | 39.5× | 420 KB | 415 KB | 45.1 KB | 38.5 KB | 10.8× | 600 KB | 47.8 KB | 12.5× |
| `cbm/generated/many_policies` | 449 KB | 127 KB | 26.3 KB | 26.8 KB | 17.1× | 126 KB | 124 KB | 12.1 KB | 9.26 KB | 13.4× | 288 KB | 34.1 KB | 8.4× |
| `cbm/generated/nested_attrs` | 180 KB | 21.2 KB | 4.92 KB | 5.04 KB | 36.6× | 332 KB | 329 KB | 30.8 KB | 28.4 KB | 11.6× | 464 KB | 37 KB | 12.5× |
| `cbm/generated/rbac_deep` | 158 KB | 22.8 KB | 5.24 KB | 5.29 KB | 30.2× | 248 KB | 245 KB | 23.4 KB | 20.8 KB | 11.8× | 386 KB | 27.9 KB | 13.8× |
| `cbm/generated/trading` | 208 KB | 29.4 KB | 5.08 KB | 5.28 KB | 40.9× | 347 KB | 344 KB | 36.9 KB | 32 KB | 10.7× | 542 KB | 40.3 KB | 13.4× |
| `cbm/generated/warehouse` | 195 KB | 34.2 KB | 7.85 KB | 7.8 KB | 24.8× | 326 KB | 323 KB | 32.5 KB | 28.6 KB | 11.3× | 493 KB | 39.7 KB | 12.4× |

**Per authorization and per request**, on the loaded policies and store, over the requests of the per-request table (each pass cycles once through them). *allocs* and *bytes* are the allocations and the allocated bytes per request in the second pass (a `realloc` is one allocation of its new size); *peak* is the high-water mark of the first pass above the loaded state, which includes the per-thread state the pass creates (cedarx: the `Vm`; the `UncheckedSession` with its `Vm` and packed request). cedar-policy: `Authorizer::is_authorized`; cedarx: `UncheckedPolicySet::is_authorized` (full), `is_authorized_into` with a reused `Response` (into), `UncheckedSession::is_authorized` (packs the request too) and `UncheckedPolicySet::decide` (decision), on requests packed beforehand except for the session. *Request*: the mean live bytes of one request built by `Request::new` with no schema, from clones of its parts (which share their heap parts through `Arc`s), the bytes `Request::new` with the schema allocates, and the live bytes of `PackedRequest::new`.

| case | cedar allocs | cedar bytes | cedar peak | full allocs | full bytes | full peak | into allocs | session allocs | session bytes | session peak | decision allocs | decision peak | request (cedar) | request with schema, allocated (cedar) | packed request (cedarx) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 17.0 | 2.52 KB | 1.15 KB | 1.00 | 16 B | 88 B | 0 | 1.00 | 16 B | 200 B | 0 | 72 B | 408 B | 768 B | 112 B |
| `hierarchy_in` | 18.0 | 2.52 KB | 1.16 KB | 1.00 | 16 B | 88 B | 0 | 1.00 | 16 B | 200 B | 0 | 72 B | 408 B | 768 B | 112 B |
| `abac_when` | 15.0 | 2.23 KB | 864 B | 1.00 | 16 B | 88 B | 0 | 1.00 | 16 B | 573 B | 0 | 72 B | 408 B | 6.02 KB | 485 B |
| `acl_scan` | 94.0 | 16.6 KB | 3.08 KB | 1.00 | 16 B | 100 B | 0 | 1.00 | 16 B | 212 B | 0 | 72 B | 408 B | 768 B | 112 B |
| `large_context` | 816 | 132 KB | 10.9 KB | 1.00 | 16 B | 180 B | 0 | 3.00 | 136 B | 8.34 KB | 0 | 72 B | 408 B | 38.5 KB | 8.16 KB |
| `large_hierarchy` | 1516 | 192 KB | 10.9 KB | 1.00 | 16 B | 180 B | 0 | 1.00 | 16 B | 292 B | 0 | 72 B | 408 B | 768 B | 112 B |
| `bank_transfers` | 234 | 38.3 KB | 4.92 KB | 0.67 | 12 B | 179 B | 0 | 1.22 | 16 B | 2.46 KB | 0 | 120 B | 408 B | 7.09 KB | 1.34 KB |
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
| `ops` | 699 | 140 KB | 17.8 KB | 2.46 | 119 B | 1.04 KB | 0 | 6.38 | 367 B | 3 KB | 0 | 248 B | 408 B | 7.32 KB | 988 B |
| `saas_tenants` | 227 | 37 KB | 5.62 KB | 1.07 | 19 B | 164 B | 0 | 2.40 | 28 B | 1.05 KB | 0 | 72 B | 408 B | 6.3 KB | 784 B |
| `sales_orgs` | 145 | 25.8 KB | 3.68 KB | 0.88 | 26 B | 106 B | 0 | 0.88 | 26 B | 338 B | 0 | 72 B | 408 B | 768 B | 199 B |
| `sales_orgs/templated` | 6079 | 908 KB | 43.1 KB | 1.49 | 36 B | 516 B | 0 | 1.49 | 36 B | 748 B | 0 | 80 B | 408 B | 768 B | 199 B |
| `streaming_service` | 80.3 | 13.5 KB | 3.78 KB | 0.78 | 19 B | 120 B | 0 | 0.78 | 19 B | 1.08 KB | 0 | 72 B | 408 B | 12 KB | 924 B |
| `tags_n_roles` | 40.0 | 6.49 KB | 3.64 KB | 0.50 | 12 B | 168 B | 0 | 0.50 | 12 B | 375 B | 0 | 136 B | 408 B | 768 B | 192 B |
| `tax_preparer` | 878 | 137 KB | 9.44 KB | 1.56 | 34 B | 267 B | 0 | 2.76 | 42 B | 1.7 KB | 0 | 144 B | 408 B | 12 KB | 1.4 KB |
| `verified_access` | 178 | 28.2 KB | 3.88 KB | 0.86 | 16 B | 273 B | 0 | 3.92 | 112 B | 4.66 KB | 0 | 216 B | 408 B | 33.9 KB | 3.53 KB |
| `cbm/tinytodo` | 57.1 | 11.1 KB | 3.84 KB | 0.56 | 18 B | 104 B | 0 | 0.56 | 18 B | 303 B | 0 | 72 B | 408 B | 768 B | 196 B |
| `cbm/oopsla/tinytodo` | 57.4 | 10.1 KB | 2.98 KB | 0.15 | 3 B | 104 B | 0 | 0.15 | 3 B | 303 B | 0 | 72 B | 408 B | 768 B | 178 B |
| `cbm/oopsla/gdrive` | 57.7 | 9.43 KB | 3.74 KB | 0.29 | 5 B | 120 B | 0 | 0.29 | 5 B | 328 B | 0 | 72 B | 408 B | 768 B | 179 B |
| `cbm/oopsla/github` | 130 | 21.9 KB | 4.93 KB | 0.31 | 6 B | 136 B | 0 | 0.31 | 6 B | 332 B | 0 | 72 B | 408 B | 768 B | 178 B |
| `cbm/generated/access_control` | 83.1 | 13 KB | 4.04 KB | 1.06 | 19 B | 136 B | 0 | 1.06 | 19 B | 780 B | 0 | 72 B | 408 B | 6.72 KB | 577 B |
| `cbm/generated/api_gateway` | 83.1 | 13.8 KB | 3.71 KB | 1.06 | 18 B | 120 B | 0 | 1.06 | 18 B | 1.7 KB | 0 | 72 B | 408 B | 17.4 KB | 1.54 KB |
| `cbm/generated/cdn_edge` | 80.7 | 13.6 KB | 3.84 KB | 1.06 | 18 B | 120 B | 0 | 1.06 | 18 B | 816 B | 0 | 72 B | 408 B | 6.72 KB | 649 B |
| `cbm/generated/cicd` | 87.5 | 14.2 KB | 3.71 KB | 0.88 | 15 B | 120 B | 0 | 0.88 | 15 B | 799 B | 0 | 72 B | 408 B | 6.6 KB | 606 B |
| `cbm/generated/cloud_infra` | 78.7 | 13.2 KB | 3.71 KB | 0.15 | 3 B | 104 B | 0 | 0.15 | 3 B | 788 B | 0 | 72 B | 408 B | 6.61 KB | 640 B |
| `cbm/generated/data_platform` | 101 | 16 KB | 3.71 KB | 1.10 | 19 B | 138 B | 0 | 1.10 | 19 B | 869 B | 0 | 72 B | 408 B | 6.61 KB | 685 B |
| `cbm/generated/database_acl` | 95.6 | 15.8 KB | 4.2 KB | 0.69 | 13 B | 138 B | 0 | 0.69 | 13 B | 831 B | 0 | 72 B | 408 B | 6.47 KB | 643 B |
| `cbm/generated/decimal_simple` | 66.6 | 11.3 KB | 3.2 KB | 0.53 | 9 B | 104 B | 0 | 0.53 | 9 B | 763 B | 0 | 72 B | 408 B | 6.54 KB | 563 B |
| `cbm/generated/deeply_nested` | 91.6 | 15.1 KB | 3.84 KB | 1.01 | 17 B | 136 B | 0 | 1.01 | 17 B | 1.13 KB | 0 | 72 B | 408 B | 12.1 KB | 960 B |
| `cbm/generated/duration_datetime` | 71.3 | 10.9 KB | 3.04 KB | 1.01 | 17 B | 136 B | 0 | 1.01 | 17 B | 796 B | 0 | 72 B | 408 B | 6.72 KB | 635 B |
| `cbm/generated/financial` | 100 | 16.3 KB | 3.84 KB | 1.08 | 18 B | 137 B | 0 | 1.08 | 19 B | 818 B | 0 | 72 B | 408 B | 6.75 KB | 642 B |
| `cbm/generated/gaming` | 83.5 | 13.2 KB | 3.71 KB | 0.71 | 13 B | 120 B | 0 | 0.71 | 13 B | 794 B | 0 | 72 B | 408 B | 6.38 KB | 542 B |
| `cbm/generated/healthcare` | 94.6 | 14.8 KB | 3.71 KB | 0.92 | 16 B | 137 B | 0 | 0.92 | 16 B | 825 B | 0 | 72 B | 408 B | 6.5 KB | 634 B |
| `cbm/generated/iot_platform` | 90.5 | 14.6 KB | 3.84 KB | 0.75 | 13 B | 136 B | 0 | 0.75 | 13 B | 834 B | 0 | 72 B | 408 B | 6.72 KB | 654 B |
| `cbm/generated/ip_complex` | 101 | 18.2 KB | 3.87 KB | 0.50 | 8 B | 104 B | 0 | 0.50 | 8 B | 787 B | 0 | 72 B | 408 B | 6.54 KB | 571 B |
| `cbm/generated/ip_simple` | 83.0 | 15.6 KB | 2.85 KB | 1.00 | 16 B | 88 B | 0 | 1.00 | 16 B | 595 B | 0 | 72 B | 408 B | 6.36 KB | 490 B |
| `cbm/generated/k8s_policies` | 106 | 17.8 KB | 3.87 KB | 0.39 | 7 B | 122 B | 0 | 0.39 | 7 B | 1.18 KB | 0 | 72 B | 408 B | 8.37 KB | 714 B |
| `cbm/generated/many_policies` | 442 | 75.1 KB | 32.5 KB | 3.50 | 235 B | 626 B | 0 | 3.50 | 235 B | 823 B | 0 | 72 B | 408 B | 768 B | 179 B |
| `cbm/generated/nested_attrs` | 64.1 | 10.1 KB | 2.9 KB | 0.56 | 10 B | 120 B | 0 | 0.57 | 10 B | 1.66 KB | 0 | 72 B | 408 B | 14.4 KB | 1.12 KB |
| `cbm/generated/rbac_deep` | 75.2 | 11.5 KB | 3.21 KB | 0.89 | 16 B | 136 B | 0 | 0.90 | 16 B | 779 B | 0 | 72 B | 408 B | 3 KB | 319 B |
| `cbm/generated/trading` | 91.2 | 15.8 KB | 3.84 KB | 0.49 | 9 B | 136 B | 0 | 0.50 | 9 B | 1.4 KB | 0 | 72 B | 408 B | 9.59 KB | 931 B |
| `cbm/generated/warehouse` | 97.8 | 15.7 KB | 4.46 KB | 0.51 | 10 B | 154 B | 0 | 0.51 | 10 B | 813 B | 0 | 72 B | 408 B | 6.61 KB | 603 B |

**Validation (offline)**: the heap bytes of checking the policies against the schema, both sides in one process under the same counting allocator (`cedarx-integration/examples/validate_memory.rs`; every measurement runs once before the measured run and the live heap is checked to return to its start). cedar-policy: `Validator::new` on the parsed schema (live bytes of the `Validator`), then `Validator::validate` in strict mode (high-water mark above the live heap before the call). cedarc: what the `cedarc` tool does at compile time, from the protobuf that `cedarc` reads: `decode_pb` and `from_ast` (cedar-policy's schema and policy set decoded, then converted to the compiler's types; *input*), then `compile_artifact` for the full program on that input (*compile*: it validates, types and compiles the policies, so it does more than `validate`), and the two as one measurement (*total*). *compile / validate* divides the compile high-water mark by the `Validator`'s live bytes plus the `validate` high-water mark, the most cedar-policy holds while it validates. *compiled schema*: the live bytes of `compile_schema`. cedarc runs as a separate process under jemalloc; its resident set is not measured here.

| case | policies | Validator (cedar), live | validate (cedar), peak | input (cedarc), live | input (cedarc), peak | compile (cedarc), peak | total (cedarc), peak | compile / validate | compiled schema (cedarc), live |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 1 | 4.39 KB | 5.83 KB | 2.49 KB | 11.5 KB | 6.38 KB | 11.5 KB | 0.6× | 256 B |
| `hierarchy_in` | 1 | 4.66 KB | 5.83 KB | 2.73 KB | 12.1 KB | 6.44 KB | 12.1 KB | 0.6× | 256 B |
| `abac_when` | 1 | 4.39 KB | 7.17 KB | 3.6 KB | 14.8 KB | 10.6 KB | 14.8 KB | 0.9× | 256 B |
| `acl_scan` | 20 | 4.39 KB | 33.5 KB | 10.5 KB | 57 KB | 62.1 KB | 72.7 KB | 1.6× | 256 B |
| `large_context` | 100 | 4.39 KB | 217 KB | 1.93 MB | 5.77 MB | 4.97 MB | 6.9 MB | 22.5× | 1.02 KB |
| `large_hierarchy` | 100 | 6.19 KB | 165 KB | 216 KB | 795 KB | 1.33 MB | 1.55 MB | 7.8× | 512 B |
| `bank_transfers` | 19 | 11.2 KB | 45.8 KB | 44.2 KB | 173 KB | 274 KB | 318 KB | 4.8× | 2.05 KB |
| `clinical_records` | 14 | 11.5 KB | 36.5 KB | 31.3 KB | 124 KB | 183 KB | 214 KB | 3.8× | 2.05 KB |
| `doc_sharing` | 406 | 18 KB | 650 KB | 347 KB | 1.9 MB | 5.33 MB | 5.68 MB | 8.0× | 1.02 KB |
| `guard_flag_false` | 20 | 4.66 KB | 36.9 KB | 29.7 KB | 107 KB | 145 KB | 174 KB | 3.5× | 512 B |
| `guard_flag_true` | 20 | 4.66 KB | 38 KB | 36.4 KB | 128 KB | 215 KB | 251 KB | 5.0× | 512 B |
| `guard_has_role` | 20 | 4.66 KB | 44.5 KB | 34.1 KB | 120 KB | 214 KB | 248 KB | 4.3× | 512 B |
| `guard_ip_range` | 20 | 4.66 KB | 38.7 KB | 39.4 KB | 140 KB | 179 KB | 218 KB | 4.1× | 512 B |
| `guard_middle` | 20 | 4.66 KB | 38.5 KB | 40.2 KB | 138 KB | 227 KB | 267 KB | 5.2× | 512 B |
| `guard_or_reads` | 20 | 4.66 KB | 37.1 KB | 31.2 KB | 111 KB | 174 KB | 205 KB | 4.2× | 512 B |
| `guard_scope_in` | 20 | 4.66 KB | 38.5 KB | 36.2 KB | 125 KB | 204 KB | 240 KB | 4.7× | 512 B |
| `guard_three` | 20 | 4.66 KB | 38.7 KB | 41.4 KB | 142 KB | 192 KB | 233 KB | 4.4× | 512 B |
| `hotel_chains` | 6 | 20.1 KB | 19.2 KB | 22.6 KB | 80.6 KB | 169 KB | 191 KB | 4.3× | 2.05 KB |
| `hotel_chains/templated` | 384 | 20.1 KB | 90.7 KB | 242 KB | 1.13 MB | 232 KB | 1.13 MB | 2.1× | 1.02 KB |
| `iot_fleet` | 23 | 15.1 KB | 49 KB | 48.2 KB | 194 KB | 611 KB | 659 KB | 9.5× | 2.05 KB |
| `k8s_authz` | 24 | 18.2 KB | 57.9 KB | 63.6 KB | 239 KB | 1.39 MB | 1.45 MB | 18.3× | 2.05 KB |
| `ops` | 37 | 6.03 KB | 78.6 KB | 74.9 KB | 273 KB | 522 KB | 597 KB | 6.2× | 1.02 KB |
| `saas_tenants` | 20 | 21.2 KB | 38.5 KB | 37.5 KB | 165 KB | 300 KB | 338 KB | 5.0× | 2.05 KB |
| `sales_orgs` | 10 | 36.2 KB | 31.3 KB | 33.3 KB | 140 KB | 232 KB | 266 KB | 3.4× | 4.1 KB |
| `sales_orgs/templated` | 390 | 36.2 KB | 98.8 KB | 263 KB | 1.2 MB | 391 KB | 1.2 MB | 2.9× | 4.1 KB |
| `streaming_service` | 6 | 6.74 KB | 23.4 KB | 17.8 KB | 69 KB | 105 KB | 123 KB | 3.5× | 1.02 KB |
| `tags_n_roles` | 2 | 9.79 KB | 60.6 KB | 25 KB | 83.2 KB | 250 KB | 275 KB | 3.6× | 1.02 KB |
| `tax_preparer` | 66 | 4.39 KB | 16.5 KB | 49.4 KB | 228 KB | 53.8 KB | 228 KB | 2.6× | 1.02 KB |
| `verified_access` | 17 | 4.94 KB | 38.8 KB | 45 KB | 166 KB | 176 KB | 221 KB | 4.0× | 1.02 KB |
| `cbm/tinytodo` | 4 | 18.5 KB | 17.6 KB | 12.3 KB | 49.7 KB | 68.2 KB | 80.6 KB | 1.9× | 1.02 KB |
| `cbm/oopsla/tinytodo` | 4 | 18.5 KB | 17.6 KB | 12.3 KB | 49.7 KB | 68.2 KB | 80.6 KB | 1.9× | 1.02 KB |
| `cbm/oopsla/gdrive` | 5 | 11.5 KB | 15 KB | 11.2 KB | 42.3 KB | 54.1 KB | 65.3 KB | 2.0× | 1.02 KB |
| `cbm/oopsla/github` | 8 | 14 KB | 18.5 KB | 15 KB | 60.1 KB | 104 KB | 119 KB | 3.2× | 1.02 KB |
| `cbm/generated/access_control` | 7 | 5.22 KB | 16.8 KB | 10.5 KB | 42 KB | 51.2 KB | 61.8 KB | 2.3× | 512 B |
| `cbm/generated/api_gateway` | 7 | 4.66 KB | 17.3 KB | 11.3 KB | 44.5 KB | 45.8 KB | 57.2 KB | 2.1× | 1.02 KB |
| `cbm/generated/cdn_edge` | 6 | 6.47 KB | 15.4 KB | 11.3 KB | 47 KB | 44.3 KB | 55.6 KB | 2.0× | 1.02 KB |
| `cbm/generated/cicd` | 8 | 7.3 KB | 21.3 KB | 15.1 KB | 60.7 KB | 70.6 KB | 85.7 KB | 2.5× | 1.02 KB |
| `cbm/generated/cloud_infra` | 7 | 8.37 KB | 19.7 KB | 15.6 KB | 60.7 KB | 60 KB | 75.7 KB | 2.1× | 1.02 KB |
| `cbm/generated/data_platform` | 10 | 7.02 KB | 24.4 KB | 18.7 KB | 72.4 KB | 84.7 KB | 103 KB | 2.7× | 1.02 KB |
| `cbm/generated/database_acl` | 10 | 10.4 KB | 21.9 KB | 17.8 KB | 71.5 KB | 96.4 KB | 114 KB | 3.0× | 1.02 KB |
| `cbm/generated/decimal_simple` | 5 | 5.22 KB | 13.7 KB | 9.09 KB | 37.9 KB | 36.8 KB | 45.9 KB | 1.9× | 512 B |
| `cbm/generated/deeply_nested` | 8 | 5.22 KB | 21.8 KB | 17.2 KB | 67.2 KB | 69.4 KB | 86.7 KB | 2.6× | 2.05 KB |
| `cbm/generated/duration_datetime` | 6 | 5.22 KB | 15.7 KB | 10.2 KB | 39.3 KB | 45.1 KB | 55.3 KB | 2.2× | 512 B |
| `cbm/generated/financial` | 9 | 7.3 KB | 20.1 KB | 15.9 KB | 63.2 KB | 70.9 KB | 86.9 KB | 2.6× | 1.02 KB |
| `cbm/generated/gaming` | 8 | 7.3 KB | 20.6 KB | 14.3 KB | 56.4 KB | 71.8 KB | 86.1 KB | 2.6× | 1.02 KB |
| `cbm/generated/healthcare` | 9 | 7.3 KB | 24.9 KB | 16.6 KB | 64 KB | 76.4 KB | 93 KB | 2.4× | 1.02 KB |
| `cbm/generated/iot_platform` | 8 | 7.3 KB | 18.6 KB | 14.2 KB | 57.7 KB | 65.3 KB | 79.5 KB | 2.5× | 1.02 KB |
| `cbm/generated/ip_complex` | 8 | 6.74 KB | 21.3 KB | 14.6 KB | 59.5 KB | 60.8 KB | 75.4 KB | 2.2× | 1.02 KB |
| `cbm/generated/ip_simple` | 5 | 4.66 KB | 16.2 KB | 9.06 KB | 37 KB | 33.9 KB | 43 KB | 1.6× | 512 B |
| `cbm/generated/k8s_policies` | 10 | 7.56 KB | 24.4 KB | 19.7 KB | 76.8 KB | 82.9 KB | 103 KB | 2.6× | 1.02 KB |
| `cbm/generated/many_policies` | 50 | 4.66 KB | 82.7 KB | 47.6 KB | 184 KB | 277 KB | 324 KB | 3.2× | 256 B |
| `cbm/generated/nested_attrs` | 6 | 6.74 KB | 17.3 KB | 13.6 KB | 52.9 KB | 53.1 KB | 66.8 KB | 2.2× | 1.02 KB |
| `cbm/generated/rbac_deep` | 8 | 10.4 KB | 18.4 KB | 11.5 KB | 48.4 KB | 71 KB | 82.6 KB | 2.5× | 1.02 KB |
| `cbm/generated/trading` | 8 | 6.74 KB | 21.3 KB | 14.3 KB | 57.9 KB | 60.4 KB | 74.8 KB | 2.2× | 1.02 KB |
| `cbm/generated/warehouse` | 10 | 7.3 KB | 22.8 KB | 18.5 KB | 70.6 KB | 96.5 KB | 115 KB | 3.2× | 1.02 KB |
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
  median 27.1×; `large_context` reaches 17.9 MB to keep 4.02 MB. cedarx's load
  reaches at most 1.45× its live heap (`hierarchy_in`, 500 B
  against 344 B), median 1.18×.
- Entities, with no schema: the store is 6.0× (`cbm/oopsla/tinytodo`, 290 KB
  against 1.75 MB) to 18.3× (`verified_access`) smaller than cedar-policy's
  `Entities` from protobuf, median 12.2×; on `large_hierarchy` (6223 entities)
  1.53 MB against 22.9 MB. `UncheckedStore::from_json` and `UncheckedStore::from_protobuf` build
  the same store, so the same live bytes. During the load, cedar-policy from
  protobuf reaches 5.9× (`cbm/oopsla/gdrive`) to 23.3× (`scope_eq`) the
  high-water mark of `UncheckedStore::from_protobuf`, median 12.2×; `large_hierarchy`
  32.6 MB against 3.66 MB. cedarx from JSON reaches more than from protobuf
  on every case (`cbm/oopsla/gdrive` 489 KB against 345 KB), since it parses the
  text first.
- With validation, cedarx holds 3.6× (`tags_n_roles`) to 13.8× (`large_hierarchy`, where the entities are most of it) less than cedar-policy, median
  6.3×. cedar-policy's `Schema` is 3.4× (`large_context`, 11.7 KB against 3.49 KB) to 7.9×
  (`doc_sharing`, 29.5 KB against 3.75 KB) the compiled schema.
- Authorization, steady state: cedar-policy's `is_authorized` makes 15
  (`abac_when`) to 6079 (`sales_orgs/templated`) allocations per request, median 101,
  of 2.23 KB to 1.06 MB (median 16.6 KB), and reaches 864 B to 43.1 KB above the loaded state.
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
  value changes kind is allocated again. Its first pass reaches 8.34 KB on
  `large_context`, the packed 41-field context and its scratch.
- Requests: `Request::new` with no schema allocates 408 B on every case; the
  clones of its parts share their heap parts with the originals through `Arc`s,
  so this is not the size of the request. With the schema it allocates 768 B to
  38.5 KB (`large_context`). A packed request has 112 B (`scope_eq`) to 8.16 KB
  (`large_context`) live, median 640 B, more than the 408 B of `Request::new` on
  38 cases; the two do not count the same thing, since the packed request owns
  every byte of its context.
- Validation (offline), on the 55 cases: cedar-policy's `Validator::new` holds 4.39 KB (`abac_when`) to 36.2 KB (`sales_orgs`) live, median 6.74 KB, and `Validator::validate` in strict mode reaches 5.83 KB (`scope_eq`) to 650 KB (`doc_sharing`) above that, median 23.4 KB. The `cedarc` library's `compile_artifact` for the full program reaches 6.38 KB (`scope_eq`) to 5.33 MB (`doc_sharing`), median 96.4 KB, which is 0.61× (`hierarchy_in`) to 22.5× (`large_context`) the `Validator`'s live bytes plus the `validate` peak, median 2.7×; it is above 10× on two cases (`large_context` 22.5×, `k8s_authz` 18.3×), below 1× on three (`hierarchy_in`, `scope_eq`, `abac_when`) and below 2× on five more; on the 22 `cbm/generated` cases it is 1.6× to 3.2×. These ratios compare different work: `compile_artifact` also types the policies and compiles them, which `validate` does not, and `cedarc` has no entry point that only validates, so the ratio is not the cost of validation alone. Including the decoding of cedar-policy's schema and policy set that `cedarc` does first (*input*, 11.5 KB to 5.77 MB, median 71.5 KB), the total peak is 1.12× to 31.2× the same base.
- In every pair of the tables, cedarx uses less memory than cedar-policy, with
  two exceptions, and neither is a per-request cost. The first pass of a
  `UncheckedSession` on `verified_access` reaches 4.66 KB against 3.88 KB for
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
Measured 2026-12-22 on one AMD EPYC 9R14, by `cedarx/scripts/turbo_table.py`: 4 invocations
of `examples/kbench.rs` per build, alternating the builds, each the minimum over 10 rounds of
100 ms, pinned to core 31. The builds are the default kernel, `turbo`
and `turbo-memo` (which includes `turbo`). Mean ns per request on the same requests as the
authorization table above; the ratio is the build's time over the default build's, so a
ratio below 1 is faster than the default build. The decision columns run `decide` on the
decision program, the full columns `is_authorized_into` on the full program.

Sets loaded by `from_bytes`:

| case | entities | policies | decision: default | turbo | turbo / default | turbo-memo | turbo-memo / default | turbo-memo / turbo | full: default | turbo | turbo / default | turbo-memo | turbo-memo / default | turbo-memo / turbo |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 1 | 1 | 28.0 | 28.0 | 1.000 | 28.5 | 1.018 | 1.018 | 35.6 | 35.5 | 0.997 | 35.8 | 1.006 | 1.008 |
| `hierarchy_in` | 7 | 1 | 41.8 | 38.3 | 0.916 | 39.3 | 0.940 | 1.026 | 49.2 | 45.6 | 0.927 | 45.8 | 0.931 | 1.004 |
| `abac_when` | 2 | 1 | 60.5 | 58.7 | 0.970 | 60.6 | 1.002 | 1.032 | 70.1 | 68.7 | 0.980 | 69.4 | 0.990 | 1.010 |
| `acl_scan` | 1 | 20 | 40.8 | 40.6 | 0.995 | 41.4 | 1.015 | 1.020 | 51.1 | 51.0 | 0.998 | 51.9 | 1.016 | 1.018 |
| `large_context` | 1 | 100 | 57005.4 | 55763.0 | 0.978 | 57568.7 | 1.010 | 1.032 | 58929.4 | 57090.1 | 0.969 | 59471.2 | 1.009 | 1.042 |
| `large_hierarchy` | 6223 | 100 | 14926.6 | 14264.0 | 0.956 | 14475.0 | 0.970 | 1.015 | 15040.5 | 14459.5 | 0.961 | 14707.7 | 0.978 | 1.017 |
| `bank_transfers` | 52 | 19 | 217.6 | 219.3 | 1.008 | 220.7 | 1.014 | 1.006 | 359.6 | 366.5 | 1.019 | 358.9 | 0.998 | 0.979 |
| `clinical_records` | 49 | 14 | 215.1 | 202.5 | 0.941 | 204.5 | 0.951 | 1.010 | 334.4 | 323.7 | 0.968 | 321.2 | 0.961 | 0.992 |
| `doc_sharing` | 101 | 406 | 575.8 | 554.9 | 0.964 | 535.5 | 0.930 | 0.965 | 1289.7 | 1218.1 | 0.944 | 1201.3 | 0.931 | 0.986 |
| `guard_flag_false` | 19 | 20 | 462.9 | 467.0 | 1.009 | 450.3 | 0.973 | 0.964 | 529.9 | 527.1 | 0.995 | 513.6 | 0.969 | 0.974 |
| `guard_flag_true` | 19 | 20 | 266.2 | 266.3 | 1.000 | 253.3 | 0.952 | 0.951 | 1020.6 | 1008.3 | 0.988 | 932.0 | 0.913 | 0.924 |
| `guard_has_role` | 19 | 20 | 972.5 | 932.8 | 0.959 | 813.9 | 0.837 | 0.873 | 1061.6 | 1025.3 | 0.966 | 894.5 | 0.843 | 0.872 |
| `guard_ip_range` | 19 | 20 | 490.9 | 488.5 | 0.995 | 482.6 | 0.983 | 0.988 | 639.2 | 639.1 | 1.000 | 627.3 | 0.981 | 0.982 |
| `guard_middle` | 19 | 20 | 500.3 | 494.3 | 0.988 | 477.2 | 0.954 | 0.965 | 547.4 | 544.0 | 0.994 | 530.2 | 0.969 | 0.975 |
| `guard_or_reads` | 19 | 20 | 1432.4 | 1414.1 | 0.987 | 1274.7 | 0.890 | 0.901 | 1874.3 | 1879.0 | 1.003 | 1659.7 | 0.886 | 0.883 |
| `guard_scope_in` | 19 | 20 | 641.6 | 616.4 | 0.961 | 547.3 | 0.853 | 0.888 | 736.4 | 713.9 | 0.969 | 632.6 | 0.859 | 0.886 |
| `guard_three` | 19 | 20 | 782.0 | 783.0 | 1.001 | 779.0 | 0.996 | 0.995 | 839.7 | 838.0 | 0.998 | 831.2 | 0.990 | 0.992 |
| `hotel_chains` | 22 | 6 | 155.3 | 154.3 | 0.994 | 140.6 | 0.905 | 0.911 | 229.3 | 222.2 | 0.969 | 195.3 | 0.852 | 0.879 |
| `hotel_chains/templated` | 22 | 384 | 362.4 | 353.9 | 0.977 | 353.7 | 0.976 | 0.999 | 1779.5 | 1733.7 | 0.974 | 1730.9 | 0.973 | 0.998 |
| `iot_fleet` | 53 | 23 | 152.6 | 153.3 | 1.005 | 155.0 | 1.016 | 1.011 | 223.9 | 237.5 | 1.061 | 236.8 | 1.058 | 0.997 |
| `k8s_authz` | 62 | 24 | 369.1 | 351.5 | 0.952 | 319.6 | 0.866 | 0.909 | 517.9 | 508.2 | 0.981 | 469.7 | 0.907 | 0.924 |
| `ops` | 15 | 37 | 105.9 | 104.6 | 0.988 | 106.0 | 1.001 | 1.013 | 1692.0 | 1678.4 | 0.992 | 1503.3 | 0.888 | 0.896 |
| `saas_tenants` | 67 | 20 | 137.6 | 132.2 | 0.961 | 134.2 | 0.975 | 1.015 | 463.1 | 452.0 | 0.976 | 439.4 | 0.949 | 0.972 |
| `sales_orgs` | 24 | 10 | 108.7 | 105.7 | 0.972 | 108.0 | 0.994 | 1.022 | 146.8 | 143.6 | 0.978 | 141.0 | 0.960 | 0.982 |
| `sales_orgs/templated` | 24 | 390 | 251.3 | 249.7 | 0.994 | 250.4 | 0.996 | 1.003 | 1488.9 | 1478.7 | 0.993 | 1485.8 | 0.998 | 1.005 |
| `streaming_service` | 12 | 6 | 123.1 | 119.4 | 0.970 | 122.7 | 0.997 | 1.028 | 174.4 | 172.4 | 0.989 | 171.7 | 0.985 | 0.996 |
| `tags_n_roles` | 10 | 2 | 218.9 | 215.7 | 0.985 | 210.0 | 0.959 | 0.974 | 258.5 | 255.5 | 0.988 | 250.7 | 0.970 | 0.981 |
| `tax_preparer` | 6 | 66 | 362.5 | 344.5 | 0.950 | 349.8 | 0.965 | 1.015 | 477.9 | 463.7 | 0.970 | 468.7 | 0.981 | 1.011 |
| `verified_access` | 13 | 17 | 502.5 | 493.4 | 0.982 | 477.7 | 0.951 | 0.968 | 875.5 | 873.5 | 0.998 | 855.3 | 0.977 | 0.979 |
| `cbm/tinytodo` | 9 | 4 | 46.6 | 45.9 | 0.985 | 47.6 | 1.021 | 1.037 | 66.0 | 63.9 | 0.968 | 68.7 | 1.041 | 1.075 |
| `cbm/oopsla/tinytodo` | 160 | 4 | 141.3 | 134.6 | 0.953 | 136.2 | 0.964 | 1.012 | 166.2 | 158.9 | 0.956 | 160.5 | 0.966 | 1.010 |
| `cbm/oopsla/gdrive` | 305 | 5 | 197.1 | 192.2 | 0.975 | 193.5 | 0.982 | 1.007 | 246.1 | 241.5 | 0.981 | 246.0 | 1.000 | 1.019 |
| `cbm/oopsla/github` | 605 | 8 | 357.4 | 344.2 | 0.963 | 341.7 | 0.956 | 0.993 | 454.4 | 438.3 | 0.965 | 438.0 | 0.964 | 0.999 |
| `cbm/generated/access_control` | 47 | 7 | 64.5 | 62.7 | 0.972 | 66.9 | 1.037 | 1.067 | 215.4 | 210.4 | 0.977 | 194.7 | 0.904 | 0.925 |
| `cbm/generated/api_gateway` | 46 | 7 | 133.9 | 133.9 | 1.000 | 132.5 | 0.990 | 0.990 | 285.2 | 276.3 | 0.969 | 252.3 | 0.885 | 0.913 |
| `cbm/generated/cdn_edge` | 62 | 6 | 95.9 | 94.3 | 0.983 | 96.1 | 1.002 | 1.019 | 133.6 | 131.8 | 0.987 | 135.0 | 1.010 | 1.024 |
| `cbm/generated/cicd` | 63 | 8 | 98.0 | 94.0 | 0.959 | 95.2 | 0.971 | 1.013 | 150.6 | 147.6 | 0.980 | 149.5 | 0.993 | 1.013 |
| `cbm/generated/cloud_infra` | 108 | 7 | 90.0 | 89.2 | 0.991 | 90.8 | 1.009 | 1.018 | 107.9 | 109.2 | 1.012 | 107.4 | 0.995 | 0.984 |
| `cbm/generated/data_platform` | 63 | 10 | 109.2 | 105.2 | 0.963 | 106.6 | 0.976 | 1.013 | 189.4 | 187.4 | 0.989 | 190.1 | 1.004 | 1.014 |
| `cbm/generated/database_acl` | 64 | 10 | 128.5 | 125.4 | 0.976 | 127.8 | 0.995 | 1.019 | 232.0 | 228.2 | 0.984 | 233.9 | 1.008 | 1.025 |
| `cbm/generated/decimal_simple` | 47 | 5 | 91.9 | 89.5 | 0.974 | 89.9 | 0.978 | 1.004 | 105.1 | 102.8 | 0.978 | 103.9 | 0.989 | 1.011 |
| `cbm/generated/deeply_nested` | 60 | 8 | 249.3 | 238.0 | 0.955 | 240.4 | 0.964 | 1.010 | 303.6 | 292.5 | 0.963 | 294.9 | 0.971 | 1.008 |
| `cbm/generated/duration_datetime` | 47 | 6 | 90.5 | 89.1 | 0.985 | 90.5 | 1.000 | 1.016 | 161.8 | 156.3 | 0.966 | 155.7 | 0.962 | 0.996 |
| `cbm/generated/financial` | 63 | 9 | 102.3 | 98.4 | 0.962 | 99.9 | 0.977 | 1.015 | 150.0 | 144.9 | 0.966 | 146.3 | 0.975 | 1.010 |
| `cbm/generated/gaming` | 63 | 8 | 118.9 | 112.9 | 0.950 | 114.0 | 0.959 | 1.010 | 143.6 | 137.0 | 0.954 | 136.8 | 0.953 | 0.999 |
| `cbm/generated/healthcare` | 83 | 9 | 77.3 | 74.7 | 0.966 | 75.5 | 0.977 | 1.011 | 211.6 | 209.0 | 0.988 | 213.4 | 1.009 | 1.021 |
| `cbm/generated/iot_platform` | 63 | 8 | 67.0 | 66.4 | 0.991 | 67.5 | 1.007 | 1.017 | 128.8 | 124.6 | 0.967 | 129.2 | 1.003 | 1.037 |
| `cbm/generated/ip_complex` | 62 | 8 | 96.2 | 95.0 | 0.988 | 96.7 | 1.005 | 1.018 | 161.9 | 161.6 | 0.998 | 162.9 | 1.006 | 1.008 |
| `cbm/generated/ip_simple` | 46 | 5 | 84.9 | 84.1 | 0.991 | 84.8 | 0.999 | 1.008 | 148.4 | 149.0 | 1.004 | 148.5 | 1.001 | 0.997 |
| `cbm/generated/k8s_policies` | 80 | 10 | 125.1 | 124.5 | 0.995 | 126.0 | 1.007 | 1.012 | 176.9 | 175.5 | 0.992 | 178.1 | 1.007 | 1.015 |
| `cbm/generated/many_policies` | 46 | 50 | 218.7 | 203.0 | 0.928 | 170.1 | 0.778 | 0.838 | 2034.4 | 1953.5 | 0.960 | 1627.4 | 0.800 | 0.833 |
| `cbm/generated/nested_attrs` | 62 | 6 | 185.4 | 175.5 | 0.947 | 178.3 | 0.962 | 1.016 | 257.7 | 248.9 | 0.966 | 254.7 | 0.988 | 1.023 |
| `cbm/generated/rbac_deep` | 64 | 8 | 82.5 | 78.4 | 0.950 | 78.0 | 0.945 | 0.995 | 170.4 | 157.3 | 0.923 | 170.5 | 1.001 | 1.084 |
| `cbm/generated/trading` | 80 | 8 | 163.5 | 158.8 | 0.971 | 160.2 | 0.980 | 1.009 | 223.0 | 216.2 | 0.970 | 216.3 | 0.970 | 1.000 |
| `cbm/generated/warehouse` | 63 | 10 | 122.3 | 118.2 | 0.966 | 119.1 | 0.974 | 1.008 | 214.9 | 210.0 | 0.977 | 213.7 | 0.994 | 1.018 |

Summary over the 55 cases, ratio over the default build; *faster* and *slower* are more than 3% below and above 1 (the last two rows are the ratio over `turbo`, not over the default build):

| build and program | geometric mean | faster | within 3% | slower |
|---|---:|---:|---:|---:|
| turbo, decision | 0.974 | 22 | 33 | 0 |
| turbo, full | 0.980 | 21 | 33 | 1 |
| turbo-memo, decision | 0.968 | 21 | 33 | 1 |
| turbo-memo, full | 0.964 | 23 | 30 | 2 |
| turbo-memo over turbo, decision | 0.993 | 11 | 40 | 4 |
| turbo-memo over turbo, full | 0.985 | 10 | 41 | 4 |

Sets loaded by `from_bytes_with`:

| case | entities | policies | decision: default | turbo | turbo / default | turbo-memo | turbo-memo / default | turbo-memo / turbo | full: default | turbo | turbo / default | turbo-memo | turbo-memo / default | turbo-memo / turbo |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `scope_eq` | 1 | 1 | 24.5 | 24.6 | 1.004 | 25.2 | 1.029 | 1.024 | 32.7 | 32.6 | 0.997 | 33.0 | 1.009 | 1.012 |
| `hierarchy_in` | 7 | 1 | 40.3 | 36.6 | 0.908 | 37.9 | 0.940 | 1.036 | 49.0 | 45.6 | 0.931 | 46.3 | 0.945 | 1.015 |
| `abac_when` | 2 | 1 | 54.1 | 52.7 | 0.974 | 53.7 | 0.993 | 1.019 | 64.7 | 62.8 | 0.971 | 63.1 | 0.975 | 1.005 |
| `acl_scan` | 1 | 20 | 36.6 | 36.4 | 0.995 | 37.5 | 1.025 | 1.030 | 49.0 | 48.6 | 0.992 | 49.7 | 1.014 | 1.023 |
| `large_context` | 1 | 100 | 49857.4 | 49395.1 | 0.991 | 49681.3 | 0.996 | 1.006 | 50678.0 | 49499.0 | 0.977 | 50504.6 | 0.997 | 1.020 |
| `large_hierarchy` | 6223 | 100 | 14091.9 | 13519.7 | 0.959 | 13550.0 | 0.962 | 1.002 | 14177.6 | 13669.0 | 0.964 | 13786.2 | 0.972 | 1.009 |
| `bank_transfers` | 52 | 19 | 207.0 | 204.8 | 0.989 | 208.6 | 1.008 | 1.019 | 340.8 | 343.8 | 1.009 | 339.9 | 0.997 | 0.989 |
| `clinical_records` | 49 | 14 | 203.6 | 187.6 | 0.921 | 190.5 | 0.936 | 1.015 | 318.6 | 302.5 | 0.949 | 304.7 | 0.956 | 1.007 |
| `doc_sharing` | 101 | 406 | 545.3 | 514.9 | 0.944 | 495.0 | 0.908 | 0.961 | 1209.0 | 1182.1 | 0.978 | 1113.8 | 0.921 | 0.942 |
| `guard_flag_false` | 19 | 20 | 402.4 | 400.4 | 0.995 | 402.0 | 0.999 | 1.004 | 452.2 | 450.6 | 0.996 | 453.5 | 1.003 | 1.006 |
| `guard_flag_true` | 19 | 20 | 233.8 | 232.2 | 0.993 | 221.3 | 0.947 | 0.953 | 910.2 | 901.7 | 0.991 | 840.0 | 0.923 | 0.932 |
| `guard_has_role` | 19 | 20 | 929.6 | 877.6 | 0.944 | 761.3 | 0.819 | 0.867 | 1022.4 | 962.0 | 0.941 | 836.9 | 0.819 | 0.870 |
| `guard_ip_range` | 19 | 20 | 463.0 | 463.9 | 1.002 | 451.2 | 0.975 | 0.973 | 606.0 | 602.0 | 0.993 | 593.1 | 0.979 | 0.985 |
| `guard_middle` | 19 | 20 | 421.7 | 417.3 | 0.990 | 416.9 | 0.989 | 0.999 | 462.8 | 460.0 | 0.994 | 458.1 | 0.990 | 0.996 |
| `guard_or_reads` | 19 | 20 | 1382.6 | 1340.2 | 0.969 | 1224.4 | 0.886 | 0.914 | 1821.1 | 1777.5 | 0.976 | 1597.7 | 0.877 | 0.899 |
| `guard_scope_in` | 19 | 20 | 615.0 | 592.6 | 0.964 | 514.5 | 0.837 | 0.868 | 712.3 | 690.5 | 0.969 | 605.8 | 0.850 | 0.877 |
| `guard_three` | 19 | 20 | 681.8 | 677.0 | 0.993 | 660.1 | 0.968 | 0.975 | 732.5 | 725.0 | 0.990 | 705.9 | 0.964 | 0.974 |
| `hotel_chains` | 22 | 6 | 148.9 | 142.7 | 0.958 | 134.4 | 0.903 | 0.942 | 218.0 | 210.4 | 0.965 | 185.9 | 0.853 | 0.884 |
| `hotel_chains/templated` | 22 | 384 | 358.2 | 352.8 | 0.985 | 351.1 | 0.980 | 0.995 | 933.2 | 889.2 | 0.953 | 890.8 | 0.955 | 1.002 |
| `iot_fleet` | 53 | 23 | 143.0 | 142.8 | 0.999 | 142.8 | 0.999 | 1.000 | 215.7 | 223.3 | 1.035 | 219.7 | 1.019 | 0.984 |
| `k8s_authz` | 62 | 24 | 344.9 | 329.2 | 0.954 | 303.3 | 0.879 | 0.921 | 494.9 | 481.2 | 0.972 | 445.9 | 0.901 | 0.927 |
| `ops` | 15 | 37 | 99.1 | 97.6 | 0.985 | 97.6 | 0.985 | 1.000 | 1562.7 | 1565.3 | 1.002 | 1434.7 | 0.918 | 0.917 |
| `saas_tenants` | 67 | 20 | 132.1 | 124.1 | 0.939 | 127.2 | 0.963 | 1.025 | 439.8 | 419.0 | 0.953 | 419.7 | 0.954 | 1.002 |
| `sales_orgs` | 24 | 10 | 100.6 | 97.5 | 0.969 | 98.8 | 0.982 | 1.013 | 138.6 | 136.2 | 0.983 | 135.7 | 0.979 | 0.996 |
| `sales_orgs/templated` | 24 | 390 | 248.7 | 247.5 | 0.995 | 248.0 | 0.997 | 1.002 | 443.0 | 438.5 | 0.990 | 442.9 | 1.000 | 1.010 |
| `streaming_service` | 12 | 6 | 115.3 | 113.3 | 0.983 | 115.1 | 0.998 | 1.016 | 167.1 | 163.1 | 0.976 | 164.3 | 0.983 | 1.007 |
| `tags_n_roles` | 10 | 2 | 216.5 | 211.6 | 0.977 | 206.1 | 0.952 | 0.974 | 256.0 | 249.5 | 0.975 | 245.6 | 0.959 | 0.984 |
| `tax_preparer` | 6 | 66 | 347.4 | 330.9 | 0.953 | 330.9 | 0.953 | 1.000 | 311.4 | 296.2 | 0.951 | 295.1 | 0.948 | 0.996 |
| `verified_access` | 13 | 17 | 457.6 | 453.7 | 0.991 | 440.3 | 0.962 | 0.970 | 814.3 | 800.8 | 0.983 | 766.9 | 0.942 | 0.958 |
| `cbm/tinytodo` | 9 | 4 | 43.3 | 43.0 | 0.993 | 43.7 | 1.009 | 1.016 | 59.9 | 59.9 | 1.000 | 63.1 | 1.053 | 1.053 |
| `cbm/oopsla/tinytodo` | 160 | 4 | 137.2 | 131.9 | 0.961 | 133.4 | 0.972 | 1.011 | 163.3 | 156.6 | 0.959 | 159.4 | 0.976 | 1.018 |
| `cbm/oopsla/gdrive` | 305 | 5 | 192.2 | 186.9 | 0.972 | 187.8 | 0.977 | 1.005 | 240.3 | 238.4 | 0.992 | 240.1 | 0.999 | 1.007 |
| `cbm/oopsla/github` | 605 | 8 | 344.8 | 326.3 | 0.946 | 333.4 | 0.967 | 1.022 | 437.7 | 419.6 | 0.959 | 426.3 | 0.974 | 1.016 |
| `cbm/generated/access_control` | 47 | 7 | 60.9 | 58.9 | 0.967 | 63.6 | 1.044 | 1.080 | 192.2 | 196.3 | 1.021 | 180.8 | 0.941 | 0.921 |
| `cbm/generated/api_gateway` | 46 | 7 | 118.6 | 118.7 | 1.001 | 118.4 | 0.998 | 0.997 | 243.0 | 241.7 | 0.995 | 229.6 | 0.945 | 0.950 |
| `cbm/generated/cdn_edge` | 62 | 6 | 88.8 | 88.1 | 0.992 | 88.8 | 1.000 | 1.008 | 125.2 | 126.1 | 1.007 | 126.8 | 1.013 | 1.006 |
| `cbm/generated/cicd` | 63 | 8 | 91.2 | 87.5 | 0.959 | 88.2 | 0.967 | 1.008 | 142.3 | 137.5 | 0.966 | 139.4 | 0.980 | 1.014 |
| `cbm/generated/cloud_infra` | 108 | 7 | 84.9 | 83.8 | 0.987 | 84.7 | 0.998 | 1.011 | 102.9 | 102.0 | 0.991 | 104.1 | 1.012 | 1.021 |
| `cbm/generated/data_platform` | 63 | 10 | 101.3 | 97.5 | 0.962 | 98.3 | 0.970 | 1.008 | 176.5 | 170.2 | 0.964 | 173.3 | 0.982 | 1.018 |
| `cbm/generated/database_acl` | 64 | 10 | 118.0 | 113.1 | 0.958 | 114.1 | 0.967 | 1.009 | 215.2 | 204.4 | 0.950 | 208.1 | 0.967 | 1.018 |
| `cbm/generated/decimal_simple` | 47 | 5 | 86.3 | 83.5 | 0.968 | 84.0 | 0.973 | 1.006 | 99.9 | 96.8 | 0.969 | 97.5 | 0.976 | 1.007 |
| `cbm/generated/deeply_nested` | 60 | 8 | 229.1 | 220.7 | 0.963 | 222.4 | 0.971 | 1.008 | 285.6 | 275.3 | 0.964 | 279.0 | 0.977 | 1.013 |
| `cbm/generated/duration_datetime` | 47 | 6 | 84.1 | 83.8 | 0.996 | 84.1 | 1.000 | 1.004 | 146.7 | 147.4 | 1.005 | 147.3 | 1.004 | 0.999 |
| `cbm/generated/financial` | 63 | 9 | 95.2 | 92.1 | 0.967 | 92.2 | 0.968 | 1.001 | 139.2 | 135.2 | 0.971 | 135.8 | 0.976 | 1.004 |
| `cbm/generated/gaming` | 63 | 8 | 110.4 | 103.0 | 0.933 | 104.2 | 0.944 | 1.012 | 134.6 | 127.5 | 0.947 | 128.5 | 0.955 | 1.008 |
| `cbm/generated/healthcare` | 83 | 9 | 72.5 | 69.1 | 0.953 | 69.9 | 0.964 | 1.012 | 197.5 | 191.8 | 0.971 | 195.1 | 0.988 | 1.017 |
| `cbm/generated/iot_platform` | 63 | 8 | 63.7 | 63.7 | 1.000 | 64.1 | 1.006 | 1.006 | 121.7 | 119.5 | 0.982 | 122.9 | 1.010 | 1.028 |
| `cbm/generated/ip_complex` | 62 | 8 | 92.7 | 92.0 | 0.992 | 92.9 | 1.002 | 1.010 | 154.1 | 153.6 | 0.997 | 153.8 | 0.998 | 1.001 |
| `cbm/generated/ip_simple` | 46 | 5 | 78.7 | 78.4 | 0.996 | 79.4 | 1.009 | 1.013 | 140.8 | 140.6 | 0.999 | 140.8 | 1.000 | 1.001 |
| `cbm/generated/k8s_policies` | 80 | 10 | 115.7 | 115.4 | 0.997 | 116.5 | 1.007 | 1.010 | 167.2 | 164.5 | 0.984 | 169.2 | 1.012 | 1.029 |
| `cbm/generated/many_policies` | 46 | 50 | 191.1 | 182.3 | 0.954 | 152.3 | 0.797 | 0.835 | 1806.3 | 1721.5 | 0.953 | 1413.7 | 0.783 | 0.821 |
| `cbm/generated/nested_attrs` | 62 | 6 | 166.8 | 164.1 | 0.984 | 160.5 | 0.962 | 0.978 | 241.7 | 232.4 | 0.962 | 231.5 | 0.958 | 0.996 |
| `cbm/generated/rbac_deep` | 64 | 8 | 78.3 | 73.3 | 0.936 | 73.2 | 0.935 | 0.999 | 159.3 | 146.2 | 0.918 | 148.7 | 0.933 | 1.017 |
| `cbm/generated/trading` | 80 | 8 | 153.8 | 147.6 | 0.960 | 148.5 | 0.966 | 1.006 | 207.7 | 203.7 | 0.981 | 206.1 | 0.992 | 1.012 |
| `cbm/generated/warehouse` | 63 | 10 | 113.9 | 107.1 | 0.940 | 107.2 | 0.941 | 1.001 | 197.5 | 186.4 | 0.944 | 190.0 | 0.962 | 1.019 |

Summary over the 55 cases, ratio over the default build; *faster* and *slower* are more than 3% below and above 1 (the last two rows are the ratio over `turbo`, not over the default build):

| build and program | geometric mean | faster | within 3% | slower |
|---|---:|---:|---:|---:|
| turbo, decision | 0.972 | 27 | 28 | 0 |
| turbo, full | 0.976 | 21 | 33 | 1 |
| turbo-memo, decision | 0.964 | 26 | 28 | 1 |
| turbo-memo, full | 0.962 | 24 | 30 | 1 |
| turbo-memo over turbo, decision | 0.992 | 8 | 44 | 3 |
| turbo-memo over turbo, full | 0.985 | 12 | 42 | 1 |
<!-- turbo-table:end -->

Observations:

- Geometric mean over the 55 cases is in the summary under each table. On sets loaded by `from_bytes`, `turbo`
  takes 0.974 of the default build's time on the decision programs and 0.980 on the full programs, and `turbo-memo`
  0.968 and 0.964. With the load-time rewrites (`from_bytes_with` with `optimize: true`) the means are 0.972 and 0.976 for `turbo`,
  0.964 and 0.962 for `turbo-memo`. So `turbo-memo` saves about 3% to 4% on average, and `turbo`
  alone 2% to 3%.
- The gains are on the cases that look up entities. With `from_bytes`, `turbo-memo` takes 0.78 (`cbm/generated/many_policies`; 0.84 on `guard_has_role`, 0.85 on `guard_scope_in`) of the default build's time on the decision programs and 0.80 (`cbm/generated/many_policies`; 0.84 on `guard_has_role`, 0.85 on `hotel_chains`) on the full programs. With the rewrites it takes 0.80 (decision) and 0.78 (full) on `cbm/generated/many_policies`, and 0.82 and 0.84 on `guard_has_role` and `guard_scope_in` (decision). `hierarchy_in` is 0.92 (decision) and 0.93 (full) with `turbo` alone on `from_bytes`. The cases with 1 or 2 entities (`scope_eq`,
  `acl_scan`, `abac_when`) and the programs that run for most of their time in the dispatch loop
  (`large_context`) are within 3% of the default build.
- Rows above 1.03 over the default build: with `from_bytes`, `turbo` full on `iot_fleet` (1.061), `turbo-memo` decision on `cbm/generated/access_control` (1.037) and `turbo-memo` full on `cbm/tinytodo` (1.041) and `iot_fleet` (1.058); with the rewrites, `turbo` full on `iot_fleet` (1.035), `turbo-memo` decision on `cbm/generated/access_control` (1.044) and `turbo-memo` full on `cbm/tinytodo` (1.053). Three rows are above
  1.05: `iot_fleet` full (`turbo` and `turbo-memo`) on `from_bytes` and `cbm/tinytodo` full (`turbo-memo`) with the rewrites.
- `turbo-memo` against `turbo` (the last column of each half): 0.82 (`cbm/generated/many_policies`, full, with the rewrites) to 1.08
  (`cbm/generated/rbac_deep`, full, on `from_bytes`, and `cbm/generated/access_control`, decision, with the rewrites). It is within 3% of 1 on 40 of the 55 cases for the decision programs and 41 for the full programs on `from_bytes` (summary table).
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
  (100 links for the two templates with two slots). A third suite has the differences with
  cedar-policy 4.15 below, a fourth the `action in []` case above (a ninth template, T9), and a fifth checks that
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

**Templates and links accepted by cedar-policy.** cedar-policy 4.15, the Rust library cedarx
tests against, validates templates and links by its own rule. In
`cedar-policy-core-4.15.0`:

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
  (`validate_slots`, `src/validator.rs:241`). It does not check the members of
  an enumeration or the action ids, and it does not type the linked policy.

Since `V` is among the slot types tried, cedar-policy accepts a template iff
the entity checks pass on it and `failEnvs t` is empty, and then accepts every
link whose slot entity types are declared. This is argued from the Rust
source, not proved.

`cedar_policy_templates` in `cedarx-integration/tests/templates.rs` runs cedar-policy and
`validatePolicy` on T1 to T8 and their 260 links (the schema written there:
`User` and `Admin` are the principal types of `read`, only `Admin` has `level`,
and `Color` is an enumeration of `"red"` and `"blue"`), and the two differ in
both directions. cedar-policy accepts the
links of `permit(principal is User in ?principal, action, resource) when {
true };` and `permit(principal, action, resource == ?resource) when { false };`
to `Color::"green"` (not a member of the enumeration `Color`) and to
`Action::"nope"` (not an action), whose linked policies `checkEntities`
rejects. It rejects `permit(principal == ?principal, action == Action::"read",
resource) when { principal.level > 1 };`, where `read` has the principal types
`User` and `Admin` and only `Admin` has `level`, though its link to
`Admin::"a"` is a static policy that `validatePolicy` accepts: its scope
`principal == Admin::"a"` is typed `false` in the environments whose principal
is a `User`, and the condition is not typed there. On these
260 links, `validatePolicy` accepts 121. cedar-policy accepts 2 of the 8
templates (T4, T5) and 18 of their 20 links, 4 of which `validatePolicy`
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
