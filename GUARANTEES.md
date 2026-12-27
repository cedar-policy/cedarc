# Guarantees and gaps

This document states the formal guarantees of the repository: what the theorems establish about
each entry point, under which hypotheses, and what is not proved. It is the single list of the
known gaps. Bracketed labels such as [AUTHZ] refer to §7, which names each theorem and the file
that states it. The statements themselves are in [`docs/DESIGN.md`](docs/DESIGN.md) §3, and the
detail of each gap is in the document named in the last column of the tables of §4.

## 1. Proven guarantees

We use the terms *conform*, *canonical*, *closed*, *checked path*, *kernel* and *main crate* as
[`docs/DESIGN.md`](docs/DESIGN.md#15-definitions) §1.5 defines them.

**Compiler.** We say that a schema is *non-vacuous* if it has at least one request environment,
that is, some action of the schema applies to some principal type and some resource type
(`Cedarc.Schema.NonVacuous`, `CedarcSpec/Exec/SchemaCheck.lean`). The Lean and the Rust compilers
reject a schema that is not non-vacuous, for the schema alone and for a policy set (§5): no request
conforms to such a schema, so the checks of cedarx would reject every request. Let `ps` be a policy
set and `s` a well-formed, non-vacuous schema. If cedar-spec's validator accepts `ps` for `s`, the
Lean compiler accepts it [COMPILES]. On every request and every set of
entities that conform to `s` and are canonical, the program of the Lean compiler, run by the Lean
VM, returns the response of the Cedar Lean specification's `isAuthorized` (full program) or its
decision (decision program), or runs out of memory [AUTHZ]. The Rust compiler `cedarc` refines the
Lean one: whenever its kernel returns bytes, they are the bytes of the Lean function of the same
mode [RUST-CEDARC]. This is soundness with respect to the Lean compiler. We also prove the
converse, completeness with respect to the Lean compiler, for every mode of `cedarc` under the
hypotheses of A7 (§2) [RUST-TOTAL], [TRUSTED-CESC]. Composed with [COMPILES], for every policy
set that the validator accepts for a well-formed, non-vacuous schema, with metadata of the form
that `cedarc` writes, within the limits of §5 and the size bounds of G24, the Rust compiler
returns bytes, and they are the bytes of the Lean compiler (`rust_cedarc_accepted_complete`).

**Runtime.** Let the bytes of a compiled policy set be written by the Lean compiler for `s`, and
let them be loaded by cedarx (the Rust runtime) with the compiled schema of `s`. By [RUST-CEDARC], the bytes
written by the Rust `cedarc` are such bytes, whenever its kernel returns. Under the assumptions of §2, on
every request and every store that pass the checks of the compiled schema, the cedarx kernel
returns Cedar's response, or the decision, or fails with `OutOfMemory`, for both load paths [E2E],
[E2E-CHECKED]. On the checked path the store does not have to hold the schema's action entities,
and an action entity that it holds does not have to list all of its schema ancestors. The store
loaders call the kernel's `check_store`, which runs the *closed check* on every entity of the
store: an entity of a type of the schema passes `check_entity`, the per-entity check of
`check_entities`, and an entity that
is a schema action has no attributes and no tags, its parents are schema ancestors of the action,
and each schema ancestor of the action is a parent or a schema ancestor of a parent. When the check
passes, `check_store` removes the data of the action entities from the index, and the kernel reads
every schema action from the action table of the compiled schema. Let `es` be the entities of the
store and `cs` the compiled schema. The theorems state Cedar's response on `addActions cs es`: the
entities `es` with the ancestors of each action entity closed over the schema's action hierarchy,
and with every schema action that `es` lacks added. These are the entities of the Lean model's
`checked_store_authorization_correct` [E2E-CHECKED], [ACTIONS]. On two stores that pass the checks
and differ only in the action entities they hold, the response is the same [ACTIONS]. The theorems
of the checked path do not assume that the inputs are canonical: they prove that a canonical Cedar
request and a canonical Cedar store are related to the packed ones, and the response is Cedar's on
them [E2E-PACKED]. When the request or the entities are given as protobuf bytes, the kernel decodes
and packs them, and the theorems start from those bytes [E2E-PROTO], [LOAD-REQ].

**Compiler and runtime together.** Four theorems state that the output of the Rust `cedarc`, run
by the cedarx kernel, computes Cedar's response [E2E-CEDARC]: `cedarc_cedarx_end_to_end` (static
policies, full program), `cedarc_cedarx_end_to_end_decision` (static policies, decision program),
and `cedarc_cedarx_end_to_end_t` and `cedarc_cedarx_end_to_end_decision_t` (templates and links).
They are stated in the package `verif/`, which requires `cedarc/verif` and `cedarx/verif`. Each
takes the following hypotheses: the Rust inputs of `cedarc` (the policies, the schema and the
metadata) are related to those that the Lean `cedarc` reads (`hinput`, G16); the platform has
64-bit words (`hplat`, A4); the Rust `cedarc` returns the bytes `r` of a compiled policy set of the given kind
(`RustCompilePolicySet`) and the bytes `rs` of the compiled schema (`RustCompileSchema`). For
static policies, the input has no templates and no links, the metadata has no sections, and `r`
has at most `2^30` bytes, the bound of the completeness of the decoder. For templates and links,
the decoding of `r` by `decode_policy_set` is a hypothesis (`hdec`), which the `_complete`
theorems below prove. The conclusion: the
cedarx kernel decodes `rs`, and for static policies `r`; `compileSchema` returns the compiled
schema `cs`; and on every request and store that pass the checks of the compiled schema, under
the hypotheses on the main crate of cedarx (`hload`, `hreq`, `hstore` and, for templates,
`hlinks` and `hlx`; A5) and closed ancestors (`htr`, A3), `is_authorized` returns Cedar's response on
the policies and `addActions cs es`, and `decide` Cedar's decision, or the kernel fails with
`OutOfMemory`. The schema need not be assumed non-vacuous: `RustCompileSchema` implies it, since
the compilation of the schema rejects a schema with no request environment. The theorems hold for
every hash `H`; there is no hypothesis on `H` (the Rust `cedarc` uses SHA-256). Each theorem composes
`rust_cedarc_policy_set_encoded` and `rust_cedarc_schema` [RUST-CEDARC], `compilePolicySetEncodedH_static`
or `compilePolicySetEncodedH_T` (`CedarcSpec/Thm/Compilation.lean`), `artifact_roundtrip`
[ROUNDTRIP] for static policies, `decode_schema_complete` [SCHEMA-COMPLETE] and
`end_to_end_checked` or its variant [E2E-CHECKED].

Four more theorems, with the suffix `_complete`, drop the hypotheses that the Rust `cedarc`
returns `r` and `rs` and, for templates, the hypothesis `hdec` [E2E-CEDARC]:
`cedarc_cedarx_end_to_end_complete`, `cedarc_cedarx_end_to_end_decision_complete`,
`cedarc_cedarx_end_to_end_t_complete` and `cedarc_cedarx_end_to_end_decision_t_complete`. For every
policy set and schema that satisfy the hypotheses of `rust_cedarc_accepted_complete` and
`rust_cedarc_schema_complete` (A7 (1) and (4)), with metadata with no section (`hsec`) and with at
most `2^30` bytes in the output of the Lean compiler (`hout`), the bound of the completeness of the
decoder, they conclude that the Rust `cedarc` returns the compiled schema `rs` and the compiled
policy set `r`, that the cedarx kernel decodes both, and the conclusion of the theorem of the same
name without `_complete`. Each has a corollary with the suffix `_complete_i`, whose size
hypotheses are on measures of the input only: `cedarcCompileMeasB ≤ Usize.max`,
`cedarcWireMeasP ≤ 2^30` and `56 + 2 * schemaSize sch ≤ 2^32 - 1`. G24 lists the hypotheses that
no compiler checks.

**Symbolic VM.** On every concrete input consistent with a partial one, the guard of some leaf of the
symbolic run holds, and every leaf whose guard holds has the outcome of the program [SYM].

**Axioms and trusted constructs.** `scripts/verify_all.sh` runs every check. The axioms of the
top-level theorems are checked on every Lean build (the `Axioms.lean` files) and are
`propext`, `Classical.choice` and `Quot.sound` only. The Lean packages contain no `sorry`,
`admit`, `native_decide`, `bv_decide` or `axiom` (`scripts/check_no_sorry.sh`). The four Rust
kernels (`cedar-common-kernel`, which holds the shared parsers, `cedarx-kernel`, `cedarz-kernel`
and `cedarc-kernel`) contain no `external_body`, `assume_specification` or `assume`.
The statement of each guarantee of §7, and every definition that it reaches, is fingerprinted in
[`guarantees/`](guarantees/README.md); CI fails when the meaning of one changes.

## 2. Caller assumptions

The theorems take the following hypotheses. Each is defined here once; §3 and §4 refer to them by
number.

**A1, conformance.** The request and the entities conform to the schema for which the policies
were compiled, that is, they are an instance of one request environment of the schema
([`docs/DESIGN.md` Definition 9](docs/DESIGN.md#def-conform)). On the checked path (`PolicySet`,
`Store`, `Session`) the kernel's `check_request` and the closed check of `check_store` on the
decoded compiled schema replace this hypothesis. On canonical inputs `check_request` accepts
exactly the requests that Cedar's `validateRequest` accepts [CHECK-IFF]. The closed check accepts
the store of `es` exactly when `checkEntities cs (addActions cs es)` holds
(`check_entities_closed_iff` [ACTIONS], `check_entities_iff` [CHECK-IFF]), and `checkEntities` accepts exactly the entities that
Cedar's `entitiesMatchEnvironment` accepts [CHECK-IFF]. The unchecked types
behind the `internals` feature take A1 as a hypothesis.

**A2, canonical inputs.** The sets and maps of the context, of the attributes, of the tags and of
the entity map are sorted and duplicate-free (`InputsCanonical`;
[`docs/DESIGN.md` Definition 10](docs/DESIGN.md#def-canonical)). The checks of the compiled schema
do not establish A2.

A2 is not a hypothesis of the theorems of the checked entry points [E2E-PACKED], [E2E-PROTO]. In
their place these theorems take three hypotheses:
1. `PW` on the packed values: the strings, field names and ids are UTF-8, the type bytes of an
   entity UID encode a `Name`, and the fields of an IP address are in range. `PW` is a property of
   the output of the main-crate conversion of `Value`, `Request` and `Entity`, which we do not
   prove. That the packed values are sorted follows from the packer returning `Ok`, since the
   packer checks the order (`LayoutError::Unsorted`) [PACK-EXISTS].
2. `htr`, A3 stated of the packed store: every Cedar store related to the packed one is closed.
3. A 64-bit platform (A4).

When the entities are given as protobuf bytes, the entities that `Cedarx.Proto.entities` decodes
are canonical whenever the loader accepts the bytes; when the request is, its context is canonical
whenever `load_request` accepts them [LOAD-CANON]. The theorems that start from the protobuf bytes
of the request take neither `MainCrateRequest` nor `MainCrateRequestP`, and no `PW` for the request
[E2E-PROTO]. Those whose store comes from the main crate take `MainCrateStoreP`, and with it `PW`
for the store.

A2 remains a hypothesis of three groups of theorems, for the reasons given:
1. the unchecked theorems [E2E], whose hypothesis `hwf` concerns one given Cedar request, so that
   the request cannot be existentially quantified. The `_ctx` variants of the protobuf theorems
   assume A2 of the context only;
2. the overlay and sliced theorems [OVERLAY], [SLICE], which would need an existence argument of
   their own for the combined or the sliced store;
3. the theorems of cedarz [SYM-RUST], whose concrete inputs have no packed counterpart.

**A3, closed ancestors.** The entities are closed: the ancestor set of each entity contains the
ancestors of its ancestors (`es.Transitive`;
[`docs/DESIGN.md` Definition 11](docs/DESIGN.md#def-closed)). A3 is a hypothesis of every
end-to-end theorem of cedarx, on the checked path as well, and of `build_index_sem` [INDEX-SEM]. On
the checked path the ancestor sets must also be well formed (`d.ancestors.WellFormed`, a different
property). The store loaders compute the closure (`build_index`), as cedar-policy's `Entities`
does, but we prove nothing about entities whose ancestor sets are not closed: on such entities the
index can hold more ancestors than the entities list [INDEX-SEM]. `authorization_correct` reads
the entities with `Store.ofEntities`, which builds no closure. The theorems of cedarz have no
closedness hypothesis.

**A4, 64-bit targets.** The theorems assume `numBits = 64`. The four kernel crates do not compile
when `target_pointer_width` is not 64 (`compile_error!` in each `kernel/src/lib.rs`), so `cedarx`,
`cedarz` and `cedarc` do not build on other targets. The exception is the cargo feature
`unverified-32bit` of the cedar-common, cedarx and cedarc kernels, which removes the check for the
wasm32 crates `cedarx/wasm` and `cedarc/wasm`. No theorem covers those builds.

**A5, main-crate code.** The theorems take the work of the main crates around the kernel calls as
hypotheses: `MainCrateRequest`, `MainCrateStore`, `LoadProg`, `LoadLinks`, `LoadIndex`,
`MainCrateOverlay`, `MainCrateSliceRequest` and `LoadSliceProg`. The code behind them
(`cedarx/src`) is tested and not translated. The record with no fields, which the kernel reads as
the attributes and the tags of a schema action, is packed by the kernel's `check_store`, and
`check_store_sound` proves that the bytes it writes hold that record; no hypothesis of the checked
theorems concerns it. `MainCrateStore` states that `Store::new` converted the
main crate's `Entity` and `Value` (`cedarx/src/value.rs`, built on `String`, `Vec` and
`BTreeMap`) into the inputs of the kernel packers. Those types are the public API of the main
crate, not kernel types, and moving the conversion into the kernel means moving them there.
`Store::from_protobuf` and `Store::from_cedar` have no `MainCrateStore` [E2E-PROTO]. Three entry
points remove some of these hypotheses:
1. For a request given as protobuf bytes, `MainCrateRequest` is proved of the request that
   `proto::load_request` packs [LOAD-REQ]. What the main crate does around that call
   (`LoadedRequest::from_protobuf`, which moves the segment and the four addresses of
   `load_request` into the `LoadedRequest`) is tested.
2. With the `cedar` feature, `Store::from_cedar` encodes cedar-policy's `Entities` with
   `Protobuf::encode` and loads the bytes with the kernel, so `MainCrateStore` is not a hypothesis
   for it; the encoder is trusted instead (G25). The same holds of `cedar::request_protobuf` and
   `MainCrateRequest`.
3. `cedar::request`, which returns a `Request` value for `Session::is_authorized` and
   `LoadedRequest::new`, and `cedar::value` and `cedar::entity` are conversions that no theorem
   covers; `MainCrateRequest` and `MainCrateStore` remain hypotheses for the values they produce.

**A6, matching compiled policy set and schema.** The compiled policy set and the `.cesc` come from the same schema. The
loaders check that the schema id in the header of the compiled policy set is equal to the schema id in the
header of the `.cesc`. The ids are hashes that `cedarc` writes, and the comparison detects an
compiled policy set and a `.cesc` compiled from different schemas. Making sure that the files are not corrupted
is the caller's responsibility.

**A7, refinement of the Rust compiler and its converse.** The refinement theorems of the Rust
compiler [RUST-CEDARC] are partial: they hold when `cedarc-kernel` returns bytes. We say that the
Rust compiler is *complete* for a mode of `cedarc` if, whenever the Lean function of the mode
returns bytes, the kernel returns the same bytes. We prove it for every mode [RUST-TOTAL],
[TRUSTED-CESC], on Rust inputs related to Lean ones and, where a hash is computed, for every hash
`H` that returns 32 bytes (`HashOut32`), as SHA-256 does:
1. `cedarc --schema` and `--out-schema`: `rust_cedarc_schema_total` when the bytes fit in a `Vec`.
   For every well-formed, non-vacuous schema within the nesting limit of §5, with a compiled schema
   of fewer than `2^32` bytes and at most `Usize.max` environments, the Rust `cedarc --schema`
   returns bytes (`rust_cedarc_schema_complete`; `rust_cedarc_schema_complete_s` bounds the size
   of the input schema instead, `56 + 2 * schemaSize s ≤ 2^32 - 1`).
2. `cedarc relink`: if `compileRelink` returns bytes `b` and the bounds of §3 hold, then
   `compile_relink_1` returns `ok (.Ok (sp, rows, di))`, and for every digest `d` that is the
   image under `H` of `di`, `compile_relink_2` returns `ok (.Ok r)` with `r` related to `b`
   (`compile_relink_total`).
3. The typing pass `type_policies`: on every input with `typingMeas ps s ≤ Usize.max`, the larger
   of the number of environments and the size of the expression of each policy, it returns `ok`
   (`type_policies_total`) and accepts every related input that `typePolicies` accepts
   (`type_policies_complete`) [TYPING-TOTAL].
4. `cedarc --policies <file> --schema <file>`, `--full` and `--decision`: complete when the
   combined measure `cedarcMeas` of the Lean inputs is at most `Usize.max`
   (`rust_cedarc_policy_set_encoded_complete`). Let the schema be well formed and non-vacuous,
   the static policies validate, every template have a slot and a link that validates (`hasSlot`,
   `hasValidLink`), and every linked policy validate. If the metadata has a hash and a schema id
   of 32 bytes and no critical section (§5), `cedarcCompileMeas ≤ Usize.max` and
   `cedarcFormatMeas ≤ 2^32 - 1`, then both compilers return bytes and the Rust bytes hold the Lean
   ones (`rust_cedarc_accepted_complete`). The `_i` forms bound two measures of the input instead,
   `cedarcCompileMeasB ≤ Usize.max` and `cedarcWireMeasP ≤ 2^32 - 1`.
5. `cedarc --policies <file> --trusted-cesc <file.cesc>`: `decompile_schema` returns a schema
   wherever `decompileSchema` does, with no size hypothesis (`rust_cedarc_decompile_complete`).
   `rust_cedarc_policy_set_encoded_c_complete` states item 4 with the measures on the decompiled
   schema (`cedarcMeasC`; `cedarcCompileMeasBC` and `cedarcWireMeasPC` in the `_i` form), and
   `rust_cedarc_accepted_c_complete` the accepted case for tables that `compileSchema s'` wrote.

The hypotheses are of four kinds: the relation of the Rust inputs to the Lean ones, which the
main crate of `cedarc` establishes (G16); the 32-byte hash; the limits of §5, which both
compilers check; and the size bounds of G24, which no compiler checks. Where one fails, the Rust
compiler may reject an input that the Lean compiler compiles; it never writes other bytes
[RUST-CEDARC].

Three further conditions are not hypotheses of any theorem. The caller has to ensure them.

**C1, `.cepa` integrity.** The metadata hash is the hash of the input of the compiler, not of the
compiled policy set. The decoder verifies the structure of the programs, but a flipped `pshint` operand, or a
jump target of equal stack height, decodes, verifies and changes decisions. Compiled policy sets should be
loaded from a trusted source, signed, or given a checksum section.

**C2, `.cesc` provenance.** The compiled schema is assumed to come from `cedarc`
(`FromCompileSchema`). When the runtime loads a compiled policy set with a `.cesc`, it checks that the
schema id in the header of the compiled policy set is equal to the schema id in the header of the `.cesc`.
This detects a compiled policy set and a `.cesc` compiled from different schemas. The runtime does not check
the tables of the `.cesc` against its schema id. Making sure that the `.cesc` and the compiled policy set are
the files `cedarc` wrote, not corrupted or changed, is the caller's responsibility, for example by
loading them from a trusted source or checking a signature. Tables that are not those
of a well-formed schema can change decisions. The same holds for `cedarc --trusted-cesc`,
which types the policies from a `.cesc` instead of the Cedar schema.

**C3, choice of validator.** The statement "the compiler accepts, for every well-formed,
non-vacuous schema, every policy set that validates" concerns cedar-spec's `validate` and the Lean
compiler's `compilePolicySet` [COMPILES].
Writing the compiled policy set fails on an input beyond the limits of §5. For templates and links, cedar-policy 4.16 and
`validatePolicy` disagree in both directions. On the 260 links of
`cedarx-integration/tests/templates.rs`, `validatePolicy` accepts 121; 2 links that it rejects are
accepted by cedar-policy, and 107 links that it accepts belong to templates that cedar-policy
rejects. `cedarc` follows `validatePolicy`, that is, the definition for static policies applied to
the linked policy.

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
| `PolicySet::from_bytes`, `from_vec`, `from_bytes_with`, `from_vec_with` | [E2E] (first conjunct), [FUSE]; on the output of the Rust `cedarc`, [E2E-CEDARC]; `prog::verify` accepts the compiler's output [HEIGHTS]; complete on the bytes of `compilePolicySetEncoded` and of `compilePolicySetEncodedT` [DECODE-COMPLETE], and the decoded set is the compiled one [ROUNDTRIP] | A5 | proved; complete within `2^30` bytes (G12 (1)) |
| `PolicySet::reload`, `reload_with` | the code path of the loaders | A5 | tested |
| `Store::new`, `Store::from_protobuf` | [E2E-PACKED], [E2E-PROTO]; [INDEX-PARTS], [INDEX-COMPLETE]; [PROTO-COMPLETE] | A3, A5 | proved; complete for inputs `b` with `10 * b.length ≤ 2^30` (G12 (2)) |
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

`Session::evaluate` does not exist. `evaluate` exists on `UncheckedPolicySet` and
`UncheckedSession` (behind `internals`), and no theorem covers it. `AuthzError::Vm(Fault)` is
possible only on the unchecked path; on the checked path the theorems allow `OutOfMemory` only.
`VmFailure::OutOfFuel` comes only from the fuel-bounded `run_prog` of the kernel, which no entry
point of the table calls. The checks of a store and of a request return a boolean [CHECK-IFF]. When one rejects, cedarx runs
the kernel's checks again on the parts of the input to name, in the `SchemaError`, the action, the
principal, the resource, the context or the entity that fails. This naming is tested, not proved;
the rejection itself is the kernel's. The store loaders call the kernel's `check_store`, which
packs the record with no fields, runs the closed check on every entry of the index, and clears the
data of each entry whose key is a schema action. The theorems of the checked path start from the
store the main crate packed and conclude Cedar's response on `addActions cs es` [ACTIONS]. On a request with added entities, the main crate chooses the error of an overlay on a
checked store (`checked_error`, `cedarx/src/overlay.rs`). It only replaces an error of
`prepare_overlay` by another, or rejects an overlay that the kernel accepted (an added entity that
is a schema action), so no theorem's conclusion depends on it. Proving that it names the error
`prepare_overlay` gives on the store with every schema action needs a specification of the errors
of `prepare_overlay` on two base stores, and the kernel proofs specify `prepare_overlay` on
accepted inputs only (`OverlaySpec.prepare_overlay_spec`). It is tested, not proved, as the
naming of the `SchemaError` and `EntitiesError` values is.
In the experimental APIs, the sliced decision kind with `Memoized`, `MultiSession`, `reload` and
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
| `decode_policy_set_complete` | A4; the input `v` holds the bytes of `compilePolicySetEncoded ps schema kind md`; the section ids of `md` are strictly increasing (`Incr 0 md.sections`); `v` has at most `2^30` bytes | `encodePolicySet` does not check the order of the section ids, and the decoder rejects a section id that is not above the previous one. The literal and height conditions of `decode_program_complete` are proved for the programs of `compilePolicySetEncoded` (`sortOK_of_assembled`, `pathOK_heights`) |
| `decode_policy_set_complete_t` | A4; the input `v` holds the bytes of `compilePolicySetEncodedT inp schema kind md ld`; `Incr 0 md.sections`; `v` has at most `2^30` bytes | as for `decode_policy_set_complete`. The links section needs no further hypothesis: the type names of the rows pass `enc_name_ok` because `encName` escapes `:`, every template has a slot test (`compileSetT` rejects a template without one), and the programs of the templates and the forbids program have heights (`templateBlock_heights`, `templateDecisionBlock_heights`, `forbidsProg_heights`) |
| `rd_chain_complete` | the chain of attribute names is not empty | `rd_chain` returns `EmptyChain` on zero names. The instruction theorems do not take it, since `hasAttrs` has at least one name |
| `scan_lits_complete`, `decode_instr_complete` | `scan_lits_complete`: A4; the literal bytes are the concatenation of `litBytes` of the literals, at most `2^30` of them. `decode_instr_complete`: A4; `MkRecHyp`; `RefOk`, `TagOk` and `JmpOK` for the instruction; `lits.length + (b'.size - b.size) ≤ Usize.max`; `lits.length + v.length * (5 + v.length) ≤ Usize.max` | these readers are composed by `decode_program_complete`, whose proof discharges these hypotheses |
| `val_both_complete`, `value_complete`, `set_value_complete`, `record_value_complete`, `map_entry_complete` | `4 * b.length + 2 ≤ Usize.max` (`2 * b.length + 2` for the layers that do not call `literal`); `s ≤ e ≤ b.length`; the Lean model of the fragment returns `some`; depth at most 128 | `Vec::push` and `extend_from_slice` fail at `Usize.max` in the Aeneas model. `load_entities` rejects an input of `2^32` bytes or more, and `4 * 2^32 + 2 < 2^64`. The model constrains the form of a message, not its content |
| `uid_key_complete`, `name_into_complete`, `uid_parts_complete` | `key.length + 4 * (e - s) + 2^33 ≤ Usize.max` for the first, `out.length + 2 * (e - s) ≤ Usize.max` for the other two; `s ≤ e ≤ b.length` | an escaped name takes at most twice its bytes. The key buffer of the loader stays below `2^32` bytes by the `TooLarge` checks of `entity` |
| `load_entities_complete` | A4; `entitiesS` accepts `b`; `10 * b.length ≤ 2^30` | the two limits of `pack_record_in`, `MAX_DEPTH` (256) and `SEG_MAX` (`2^30`), follow from the bound (G12 (2)) |
| `load_request_complete` | A4; `requestS` accepts `b`; `13 * b.length + 32 ≤ 2^30` | as for `load_entities_complete` |
| `load_entities_build_complete` | the hypotheses of `load_entities_complete`; the entities of the decoded message have pairwise different UIDs | `load_entities` accepts two entities with one UID, and `build_index` rejects them |
| `build_index_complete` | A4; `KRel fe es ds addrs us`; `us.Nodup`; `ValidOff fe.buf fe.off (fe.off.length - 1)`; `fe.pst.length = fe.attrs.length + 1`; `fe.tags.length = fe.attrs.length` | `KRel` does not exclude two entities with one key, which are the rejection `DuplicateEntity`. `KRel` constrains the offsets of the items that are keys of entities or parents and not those of other items, which are the rejections `ShortKey` and `Invalid`. `KRel` reads `pst` and `tags` through `getD`, and `check_parents` and `check_ents` reject other lengths. The conclusion is `Ok ix`, or `Err TooLarge` with at least `2^32 - 2` items, or a buffer over `2^32 - 1` bytes, or `¬ ClosureFits fe` |
| `build_index_complete_sized` | the hypotheses of `build_index_complete`; `es.Transitive`; `fe.off.length - 1 < 2^32 - 2`; `fe.buf.length ≤ 2^32 - 1`; at most `2^32 - 1` ancestors in all (`hsum`) | these exclude the three sources of `TooLarge`, and `build_index` returns `ok (.Ok ix)` |
| `key_index_spec` | A4; `KeysOK ks`; `ent.length = rep.length`; `tags.length = attrs.length`; every entry of `rep` is below `ni ks`; `rep.length < 2^32 - 1`; `attrs.length < 2^32` | the conclusion is an index that satisfies `KIOut`, or `TooLarge` only if the key size exceeds `2^32 - 1`. The length bounds keep the `u32` and `usize` additions in range |
| `check_complete` | `IxOK ix` | `SortedIndex.check` returns true on an index that satisfies `IxOK` |
| `check_ents_complete` | `IxOK ix`; `ent.length = N ix`; `tags.length = attrs.length`; `attrs.length + 1 < 2^32`; `EntRow ix ent ks attrs tags j` for each `j < N ix` | `EntRow` states that a row of the entity table passes the test of `check_ents`. `build_index_complete` discharges these hypotheses from the construction of the index |
| `check_parents_complete` | `IxOK ix`; `pst.length = ne + 1`; `ne + 1 < 2^32`; every `item_id` entry is below `N ix`; `ParRowC ix ks item_id (item_id k) t` for each `k < ne` and each `t` in the range of `pst` for `k` | `ParRowC` is `ParRow` together with the condition that the key of item `t` lies in the key buffer. `build_index_complete` discharges these hypotheses |
| `item_cmp_total_preorder`, `item_cmp_check`, `item_hash_spec`, `first_items_spec`, `dedup_spec` | `KeysOK`: the items lie in the buffer, have at least 8 bytes, and their fingerprints are stored. `item_cmp_check` also takes an index that satisfies `IxOK`; `dedup_spec` takes the first-occurrence table of `first_items` (`IsFirst`), `ne ≤ ni`, and pairwise distinct entity keys (`hdist`) | `flat_keys_complete` establishes `KeysOK`. Two entities with one key are the rejection `DuplicateEntity` |
| `flat_keys_complete` | the offsets are valid (`ValidOff`) and fewer than `2^32 - 2`, and the buffer has at most `2^32 - 1` bytes | the `u32` fields of the index |
| `closure_complete` | `ent.length < 2^32 - 1`; `ne + 1 < 2^32` | these hold when `flat_keys` succeeds. The conclusion is `Ok`, or `Err TooLarge` only if some state of the loop holds more than `u32::MAX` ancestor ids (`CBig`), the limit that `build_index.rs` documents. `build_index_complete_sized` states a bound on the ancestors that excludes it |
| `decimal_parse_complete`, `ip_complete`, `datetime_parse_complete`, `duration_parse_complete`, `*_total`, `ext_complete` | `o ≤ q ≤ b.length` | the `requires` clauses of the kernel parsers; `&b[o..q]` fails outside the range. There is no hypothesis on the string |
| `rust_cedarc_schema_total` | the bytes `b` of the compiled schema satisfy `b.size ≤ Usize.max`; `s'.environments.length ≤ Usize.max` for the Lean schema `s'` | a `Vec<u8>` has at most `usize::MAX` bytes, and a Lean `ByteArray` has no bound. The bounds of the intermediate vectors follow from the first hypothesis. `schema_wf` builds the list of environments in a `Vec`, whose length does not appear in the output bytes |
| `rust_cedarc_schema_complete`, `rust_cedarc_schema_complete_s`, `rust_cedarc_policy_set_encoded_complete`, `rust_cedarc_accepted_complete`, `rust_cedarc_decompile_complete`, their `_c` and `_i` forms, and the `_complete` and `_complete_i` theorems of [E2E-CEDARC] | stated per entry point in A7 and in §1 | the compilers check the limits of §5; G24 lists the hypotheses that no compiler checks |
| `rust_tables_of_total` | `t'.size ≤ Usize.max` for the bytes `t'` of `tablesOf` | as for `rust_cedarc_schema_total` |
| `compile_relink_total` | `b.size ≤ Usize.max` for the bytes `b` of `compileRelink`; `hdisz`: the digest input `di` of `relinkStage1` has `di.size ≤ Usize.max` | the digest input repeats the id of a template once per row that uses it, so `b.size` does not bound it, and we do not prove that `hdisz` follows from the first bound. The theorem has no hypothesis on the old rows, the added rows or the sizes of the action keys of the schema (`new_rows_tot'`, `decodeSchema_acts_bound`) |
| [TYPING-TOTAL] `type_policies_total`, `type_policies_complete` | `typingMeas ps.val s ≤ Usize.max` for the kernel inputs, `TypingFits ps' s'` for the Lean inputs (`typingMeas_eq`: they are the same number on related inputs). The number is the maximum of `envCount s.acts.val` (the number of environments) and of `polMeas p` over the policies. `polMeas p` is the size `xsz` of the expression of `p`: the number of nodes of the condition tree, with one more per attribute of an `ExtHasAttr` path. `type_policies_complete` also takes `RPolicy`/`RSchema` on the inputs and `typePolicies ps' s' = .ok ms'` | the capability, read and guard lists of a node have at most `xsz` of the node elements, so every `Vec.push` of the walk stays below `Usize.max` (`atype_all_spec`, `atype_all_c_spec`). This needs the skip of the dead branch of an `if` whose condition has type `tt` or `ff` (`ite_slim_tt`, `ite_slim_ff`): it does not read that branch. There is no hypothesis on the schema (`schema_wf_total` has none) or on the policies, and none on the class table of `group_first_fit`, whose postcondition gives the indices that `walk_c` uses. `type_policies_total` concludes only that the kernel returns `ok`; `type_policies_complete` adds that the result is `Ok` and related, through `type_policies_rel` |
| [TOTAL-PARTS] | `clone_loop_total`: the element clone returns each element unchanged (`hg`), and the loop satisfies its unfolding equation (`hL`). The other lemmas: the Lean writer returns bytes `y` with `y.size ≤ Usize.max`; the lengths of two appended vectors sum to at most `Usize.max` (`append_sections_total`); each escaped name fits in a `Vec` (`enc_names_total`, `enc_sigs_total`, `to_packed_prog_total`); `(seedLits lits).1.data.size ≤ Usize.max` (`seed_lits_total`, `to_packed_prog_total`); `instrs.length < Usize.max` (`prefix_counts_spec`, `drop_nop_jumps_spec`); `UidKeysOk lits`, the key of every UID literal fits in a `Vec` (`sort_tbl_spec`, `canon_tbl_spec`) | the Lean writers return a `ByteArray` of any length. The bound on `instrs.length` does not follow from the size of the output, since `drop_nop_jumps` removes instructions. We do not prove `UidKeysOk` from the bound on the arena. `prefix_counts_spec`, `drop_nop_jumps_spec`, `sort_tbl_spec` and `canon_tbl_spec` conclude only that the kernel function returns `ok`, and do not mention a Lean result |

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
parser of expressions (`Cedar.Spec.Expr.parseField`, with the parsers of the expression kinds)
and `Cedar.Spec.Value.exprToValue`. We prove that the request decoder of `CedarProto` is the
function `requestWith` applied to the parser and the conversion of `CedarProto`, and that
`Cedarx.Proto.request` is `requestWith` applied to total copies of both [PROTO-AGREE]. We do not
prove that each copy (`exprField n`, `Cedarx.Proto.exprToValue`) equals its original. For entities
we prove no such statement: the types and message instances of `Cedarx.Proto.Entity` and
`Entities` are copies of those of cedar-spec, and their agreement is checked by
`cedarx-proto-check`, which runs both decoders on cedar-policy's encodings of the entities and
requests of the fixtures and on mutations of them (`cedarx-integration/tests/proto_spec.rs`).

The loaders reject the inputs on which `CedarProto` and cedar-policy's decoder (with `prost`)
disagree with each other or with `CedarxProto`, so that no theorem depends on how such an input is
decoded:
1. a request or an entity without principal, action, resource or UID: cedar-policy rejects it,
   `CedarProto` returns the default UID, and the loaders return `Missing`;
2. a singular field that occurs twice: cedar-policy and `CedarProto` merge the messages, and the
   loaders return `Repeated`;
3. a key that occurs twice in the attributes, the tags, the context or a record: `prost` keeps the
   last entry, `CedarProto` the first, and the loaders return `Duplicate`;
4. a map entry with a field other than the key and the value: `prost` skips it, and `CedarProto`
   and the loaders reject it (`MapField`);
5. two entities with the same UID: cedar-policy accepts identical ones and rejects the others,
   `CedarProto` keeps the first, and `build_index` rejects both.

cedar-policy computes the closure of the ancestors when it decodes entities; `CedarProto` and the
loaders keep the ancestors as given, and the theorems take A3. `CedarProto/Data.lean` describes
`mapOfArray` and `setOfArray` as variants of `Map.make` and `Set.make` that it does not prove
equal to them. `CedarxProto` uses them as `CedarProto` does, and we prove the properties that the
theorems use [SORT].

*G25.* The theorems state what the loaders do with the bytes (`Cedarx.Proto.entities`,
`Cedarx.Proto.request`). That the bytes decode to the entities or the request that were encoded is
not proved. If the loaders accept a wrong encoding, the answer concerns other entities or another
request than the caller's; if they reject it, the result is an error. The tests compare
`Store::from_cedar` with the direct conversion on the entities of every fixture and task
(`cedarx-integration/src/fixture.rs`), and `LoadedRequest::from_protobuf` with `LoadedRequest::new`
on the generated requests.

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
| G24 | Completeness of the Rust `cedarc` (A7) holds under size hypotheses that no compiler or decoder checks: the `usize` bounds, a compiled policy set of at most `2^30` bytes, a compiled schema below 4 GiB, upper bounds on the `u32` fields, and, for the composed theorems, no metadata section (see the text below the table) | S | `cedarc/verif/CedarcProofs/Completeness.lean`, `CompletenessBound.lean` |

*G7.* The theorems of the cedarx VM are total. The theorems of cedarc and cedarz, and the theorems
of the loaders and of the checks, are partial: they hold when the function returns `ok`.
Termination rests on Verus, except for the functions of which a theorem of §3 states that they
return `ok`: the four extension parsers [EXT]; `prog::verify` on the output of the compiler
[HEIGHTS]; `decode_policy_set` on the bytes of `compilePolicySetEncoded` and `compilePolicySetEncodedT` [DECODE-COMPLETE]; the functions
of `build_index` [INDEX-COMPLETE]; the value, entity and request layers of the protobuf loader
within the size bounds of §3 [PROTO-COMPLETE]; `compile_policy_set_encoded_h_1` and
`compile_policy_set_encoded_h_2` within the bound of G24, `compile_relink_1` and `compile_relink_2`, `tables_of`
and `compile_schema_encoded` [RUST-TOTAL]; `check_store` on the store that `Store::new` packed
for transitively closed canonical entities (`check_store_total` [ACTIONS]); the byte reader `read.rs` of the cedarc kernel and the
functions of `compilePolicySetEncodedH` named in [TOTAL-PARTS]; and `type_policies`, the typing pass of
`compilePolicySetEncodedH`, within the bound `typingMeas ps s ≤ Usize.max` [TYPING-TOTAL].

*G12.* We do not prove two statements: that the entity and request layers of the protobuf loader
are complete on inputs above the size bounds of §3, and that `build_index` returns `TooLarge`
exactly when a limit is exceeded. The decoder of the compiled policy set is complete on the bytes
of the encoder within `2^30` bytes. The three components stand as follows.

1. `decode_policy_set`. It is complete for the bytes of `compilePolicySetEncoded`, a compiled
   policy set of static policies, for each kind, under the hypotheses of §3 [DECODE-COMPLETE].
   The proof composes the readers of the header, the sections, the policy table, the kind byte
   and the programs, and the call of `verify` [HEIGHTS]. The arity condition `CodeAr` and the
   sorted `jmpact` tables hold for the output of the compiler [ARITY]. It is also complete for the
   bytes of `compilePolicySetEncodedT`, a compiled policy set with templates and links
   (`decode_policy_set_complete_t`, `LinksComplete.lean`): the readers of the templates, the rows
   and the forbids program (`rd_templates`, `rd_rows`, `rd_forbids`, `rd_links`) return `Ok` on
   the bytes of `encodeLinks`, with no hypothesis beyond those of the static case. We do not
   prove it for bytes that the encoder does not write, or for a compiled policy set over `2^30`
   bytes.
2. The protobuf loader. Its four extension-string parsers return a value wherever Cedar's parser
   does [EXT]. We describe in Lean the fragment that the value layer of `proto.rs` decodes: a
   message in which each singular field occurs at most once, the wire types 0, 1, 2 and 5, lengths
   below `2^31` and inside the message, valid UTF-8, a boolean 0 or 1, an expression that is a
   literal or a call of one of the five extension functions whose argument parses, a set or a
   record whose keys differ as bytes, and nesting below 128. The model extends to entities
   (`entitiesS`: an entity has its UID once, attributes and tags whose map entries the value
   layer accepts, with keys that differ as bytes, and parents) and to requests (`requestS`: the
   principal, the action and the resource once each, and context map entries with keys that
   differ as bytes). The model constrains the form of the messages and does not track the decoded
   values. Wherever the model accepts the bytes, on a 64-bit platform, the value layer returns
   `Ok`; `load_entities` returns `Ok` on an input `b` with `10 * b.length ≤ 2^30`; and
   `load_request` returns `Ok` on an input `b` with `13 * b.length + 32 ≤ 2^30`
   [PROTO-COMPLETE]. The two limits of `pack_record_in`, `MAX_DEPTH` (256) and `SEG_MAX`
   (`2^30`), follow from these bounds: a value that the value layer returns at depth `d` from
   `b[s..e]` nests at most `128 - d` deep and packs at most `10 * (e - s)` bytes, plus 5 for a set
   or a record [PACK-SIZE]. Within the bounds, the key buffers of the loader stay below `2^32`
   bytes and the counts and offsets fit in `u32`, so the loaders return neither `TooLarge` nor
   `Err (Pack _ _)`. We do not prove what the loaders return on an input above the bounds. We do
   not prove that `load_entities` accepts every entity file that Cedar's decoder accepts, and that
   statement is false: `proto.rs` rejects by design a singular field that occurs twice, the wire
   types 3, 4, 6 and 7, a length of `2^31` or more and nesting beyond 128, among other inputs.
3. `build_index`. We prove the facts of its parts [INDEX-PARTS] and their composition
   [INDEX-COMPLETE]: `build_index` returns an index, or `TooLarge`, and `TooLarge` only if the
   item count, the buffer or the number of ancestor ids exceeds its `u32` limit. For entities
   related by `KRel` and closed, with a buffer of at most `2^32 - 1` bytes, fewer than `2^32 - 2`
   items and at most `2^32 - 1` ancestors in all, `build_index` returns an index. The
   `KEntities` of `load_entities` satisfies `ValidOff` and the length equalities of `pst` and
   `tags`, and `KRel` with distinct UIDs when the entities of the decoded message have pairwise
   different UIDs; these are the hypotheses of `build_index_complete`. Composed: under the
   hypotheses of `load_entities_complete` and different UIDs, `load_entities` returns a store and
   `build_index` returns an index, or `TooLarge` only if the ancestor runs do not fit in `u32`
   (`ClosureFits`) [LOAD-BUILD]. We do not prove that `build_index` returns `TooLarge` when one
   of the limits is exceeded.

The decoder of the compiled schema and the packers are complete within the limits of
`docs/DESIGN.md` §3.5 [SCHEMA-COMPLETE], [PACK-COMPLETE].

*G24.* The completeness theorems of the Rust `cedarc` (A7) and the composed `_complete`
theorems [E2E-CEDARC] take, besides G16, the 32-byte hash and the limits of §5, the hypotheses
below, which no compiler and no decoder checks. Where one fails, the Rust compiler may reject an
input that the Lean compiler compiles, or the decoder of cedarx may reject a compiled policy set
that both compilers write. No hypothesis can change the bytes of a compiled policy set, which
[RUST-CEDARC] fixes. The measures that the hypotheses bound are defined, with their components,
in the docstrings of `cedarc/verif/CedarcProofs/Completeness.lean` (`cedarcMeas`,
`cedarcCompileMeas`, `cedarcFormatMeas`), `CompletenessInput.lean` and `CompletenessBound.lean`
(`cedarcCompileMeasB`, `cedarcWireMeasP`), and `CompleteSchemaSize.lean` (`schemaSize`).

1. The `usize` bounds: `cedarcMeas ≤ Usize.max`, `cedarcCompileMeas ≤ Usize.max` (`hfit`), or
   `cedarcCompileMeasB ≤ Usize.max` in the `_i` forms, and at most `Usize.max` environments for
   `rust_cedarc_schema_complete`. They come from the Aeneas model of `Vec::push`, which fails at
   `Usize.max`; the Rust code has no such check. Every component of the measures is linear in the
   number of policies and in the size of each policy, except one: for a template with two slots,
   `slot_envs2` (`cedarc/kernel/src/template.rs`) collects one environment per pair of slot
   candidates in one `Vec`, so on a 64-bit platform the bound limits the schema of such a policy
   set to at most `2^32 - 1` slot candidates. Removing the square needs a change of `slot_envs2`
   that enumerates the pairs without collecting them. We know of no other input that fits in
   memory and exceeds the bounds.
2. The compiled policy set has at most `2^30` bytes (`hout`, or `hwire : cedarcWireMeasP ≤ 2^30`
   in the `_complete_i` forms), the hypothesis of the completeness of the decoder of cedarx
   (`decode_policy_set_complete`, G12 (1)). The limits of the format in §5 are per program and per
   link. Neither the compilers nor the decoder check the size of the whole file, so a compiled
   policy set of more than `2^30` bytes whose programs are within the limits is written and
   decoded, and no completeness theorem covers it.
3. The compiled schema has fewer than `2^32` bytes (`schemaMeas ≤ 2^32 - 1`, or
   `56 + 2 * schemaSize ≤ 2^32 - 1` in the `_s` and `_i` forms, by `schemaMeas_le_schemaSize`).
   The writers check each `u32` field of the `.cesc` (§5), not the total size, so both write a
   `.cesc` of 4 GiB or more whose fields fit.
4. The bound `2^32 - 1` on the format measure (`hfmt : cedarcFormatMeas ≤ 2^32 - 1`, or
   `cedarcWireMeasP ≤ 2^32 - 1` in the `_i` forms) is stronger than the check of §5, since the
   measures bound every `u32` field from above: a policy set whose fields fit and whose measure
   does not is compiled by both compilers and not covered. The same holds of `hwire` against the
   size of the output in (2). The limits of the bounds are computed from the definitions of the
   measures, not measured. For static sets of policies of 10 nodes, with atoms and key payloads
   of at most 64 bytes and metadata of wire measure 100, `cedarcWireMeasP ≤ 2^30` holds up to
   10147 policies over 30 request environments and 3073 over 100 when every policy is a forbid
   scoped to all the environments, and up to 397012 policies over 30 environments when each
   policy is scoped to actions with one environment and one policy in ten is a forbid. We have
   not computed the limits for policy sets with templates.
5. The composed theorems take metadata with no section (`hsec`); the theorems of the compiler
   take only that no section is critical. The format allows sections with increasing ids, and
   the decoder rejects ids that do not increase; the theorems do not track the order of the
   sections of the metadata relative to the link types section, which the compiler appends with
   the id 2. The main crate of `cedarc` writes no section (G16).

## 5. Rejected inputs

The compilers reject a schema that is not non-vacuous (§1): `Cedarc.Schema.compileSchema` and
`Cedarc.typePolicies` in Lean, and `compile_schema` and `type_policies` of `cedarc-kernel`, return
the error "schema has no request environment: no action applies to a principal type and a
resource type" (`Cedarc.Schema.noEnvironmentError`). So `cedarc --schema` and `cedarc --policies`
reject such a schema, whether the policy set is empty or not. `compileSchema_nonVacuous` and
`typePolicies_nonVacuous` state that a successful compilation implies that the schema is
non-vacuous, which is how the theorems of [E2E-CEDARC] obtain a request environment without a
hypothesis.

We fix the following limits as constraints of the formats and of `cedarc`, chosen conservatively
so that a later version does not have to add a limit that breaks compatibility. The Lean and the
Rust `cedarc` return an error on every input beyond each limit; for the limits of the programs,
through the decoder of cedarx, which both run on their output (`check_limits` in Rust,
`decodeArtifact` in Lean). The completeness theorems (A7) take the limits as hypotheses.

| limit | value | rejected by |
|---|---|---|
| nesting of an attribute, tag or context type of the schema (`SchemaDepthOk`) | at most `maxDepth` = 1000 levels, counting the record and the leaf | `compileType` (Lean) and `compile_type` (Rust), with "schema: type nested too deeply"; for `--trusted-cesc`, `tooDeep` and `too_deep` on the nodes of the `.cesc` |
| counts, lengths and node indices of the `.cesc` | below `2^32` | `wu32` of both writers |
| counts, lengths, offsets and operands of the compiled policy set | below `2^32` | `Wire.u32` (Lean) and `u32` of `wire.rs` (`NotU32`, `SectionTooLarge`) |
| literal bytes and instructions of a program, uid bytes of a link, stack height | `litMax` = `2^30`, `instrMax` = `2^32 - 2`, `linkUidsMax` = `2^30 - 1`, below `2^32 - 1` (`docs/BYTECODE_DESIGN.md` §4.5) | the decoder (`LitsTooLarge`, `verify`), so `check_limits` and `decodeArtifact` |
| links digest, metadata hash and schema id | 32 bytes | `encodeLinks` and `encodeMetadata` (Lean), `DigestSize` and `HashSize` (Rust) |
| metadata section with the critical bit | none | `encodePolicySet` (Lean), `CriticalSection` (Rust) |

For the nesting limit, the hypothesis `SchemaDepthOk` is the condition under which `compileType`
does not exhaust its fuel, so the compilers reject exactly the schemas that fail it. For the
`u32` fields, the hypotheses of the theorems are bounds on measures that are larger than every
field (G24 (4)). Two size bounds of the theorems are not limits of this list, since no compiler
and no decoder checks them: a compiled policy set of at most `2^30` bytes and a compiled schema
below 4 GiB (G24 (2), (3)).

The loaders reject a compiled policy set or a store that they cannot decode or verify, and they do
not turn a rejection into a decision. `AuthzError::Invalid` states that the request does not
conform to the compiled schema. `SchemaError` from a store loader states that the store does not
pass the checks of the compiled schema, and names an entity that fails them (tested, not proved).
The rejection of a valid input (the completeness gaps of G12) is a loss of availability, not of
safety.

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
- [E2E-CEDARC] `cedarc_cedarx_end_to_end`, `cedarc_cedarx_end_to_end_decision` and their `_t`
  variants (`EndToEnd.lean` of `verif/`): for the compiled policy set and the compiled schema that
  the Rust `cedarc` writes (`RustCompilePolicySet`, `RustCompileSchema`), on inputs related to the
  Lean ones, the cedarx kernel decodes both (for a policy set with templates, the decoding of the
  compiled policy set is a hypothesis), and on every request and store that pass the checks of
  the compiled schema it returns Cedar's response on `addActions cs es`, or fails with
  `OutOfMemory`. The `_complete` and `_complete_i` variants (same file) replace the hypothesis on
  the output of the Rust `cedarc` by an accepted policy set (§1).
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
  on the bytes of `compileSchemaEncoded` for a schema with a request environment, and on the
  bytes of `encodeSchema` for any schema id and a compiled schema whose eid lists (those of the
  entity nodes and of the entity type entries) are strictly increasing. `decode_schema` rejects a
  `.cesc` with an eid list that is not strictly increasing (`SchemaError::Unsorted`);
  `compileSchema_eids_sorted` (`CedarcSpec/Thm/SchemaSorted.lean`) states that `compileSchema`
  writes none for a schema with a request environment, which is how `decode_schema_complete`
  follows from `decode_schema_enc_complete`.
- [CHECK-IFF] `check_request_iff` (`SchemaComplete.lean`), `check_entities_iff` (`StoreCheck.lean`),
  with `checkRequest_iff`, `checkEntities_iff` (`CedarcSpec/Thm/SchemaCheck.lean`).
  `check_entities_iff` is stated of the kernel's `check_entities_closed`, the check that
  `CompiledSchema::check_entities` and the store loaders run, and of `addActions cs es`, and takes
  a request environment of the schema.
- [ACTIONS] `withActions_storeR` (`WithActions.lean`): the kernel's `WithActions` over a store of
  `es` is a store of `insertActions cs es`. `insertActions_find?`, `insertActions_eq_cedar`
  (`CedarcSpec/Thm/InsertActions.lean`): `insertActions cs es` returns the entity of `es` for a UID that `es` holds, and
  otherwise the schema's action, which is the entity that Cedar builds for the action from the
  schema (`actionSchemaEntryToEntityData`). `insertActions_insensitive`,
  `checked_response_insensitive`, `checked_store_insensitive`,
  `checked_store_decision_insensitive` (`CedarcSpec/Thm/Insensitive.lean`): two sets of entities
  that agree on every UID that is not a schema action, and both pass `checkEntities` with the
  actions added, give the same entities after `insertActions`, and so the same response.
  `find_action_sorted_ok` (`SchemaCheck.lean`), `find_action_sorted_true` (`SchemaComplete.lean`):
  the bisection over the action order of the compiled schema finds the action whose key is
  searched, and only it. `compileSchema_eids_sorted` (`CedarcSpec/Thm/SchemaSorted.lean`): for a
  schema with a request environment, every list of entity ids of `compileSchema` is strictly
  increasing; `decode_schema_complete` ([SCHEMA-COMPLETE]) uses it to show that `decode_schema`
  accepts the bytes of `compileSchemaEncoded`, and the kernel's entity checks
  (`check_entities` and `check_entities_closed`, through `key_ok`) search each list by bisection.
  `checked_hier_matches_sound` (`SliceEnd.lean`): the per-request check of a sliced set on a
  checked store compares the ancestors of a fixed UID that is a schema action with those of the
  schema. `checked_hier_matches_sound_sem` states it of any index that holds the entities
  (`IndexSem`), and `checked_hier_matches_complete` states the converse: when the ancestors agree
  and every ancestor run of the index holds UID keys (`RunKeys`), the check returns 0.
  `checked_hier_matches_complete_store` states the converse on the index that `check_store`
  returns, without the hypothesis `RunKeys`, with the ancestors of `addActions cs es`.
  `check_entities_closed_iff` (`StoreCheck.lean`): on canonical entities `es` with well-formed
  ancestor sets, held by an index whose keys are UIDs, the kernel's `check_entities_closed`
  returns true exactly when `checkEntities cs (addActions cs es)` holds. `check_store_sound`: if
  `check_store` returns `Ok` on the store that `Store::new` packed for transitively closed
  entities `es`, then `checkEntities cs (addActions cs es)` holds, the index it returns holds the
  entities `dropActions cs es` (those of `es` that are not schema actions), and the bytes it
  returns hold the record with no fields. `insertActions_dropActions`: on such entities,
  `insertActions cs (dropActions cs es)` is `addActions cs es`, so `withActions_storeR` gives
  Cedar's entities `addActions cs es` for the run. `check_store_complete`: under the same
  hypotheses, if `checkEntities cs (addActions cs es)` holds, `check_store` returns `Ok` or the
  `TooLarge` error of the packer. `check_store_total`: on the store that `Store::new` packed for
  transitively closed canonical entities, `check_store` returns `Ok`, the `TooLarge` error of the
  packer, or the `Entities` error with the index unchanged, with no panic.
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
