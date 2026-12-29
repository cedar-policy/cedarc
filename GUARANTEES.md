# Guarantees and gaps

This document states the formal guarantees of the repository: what the theorems establish about
each entry point, under which hypotheses, and what is not proved. It is the single list of the
known gaps. Bracketed labels such as [AUTHZ] refer to §7, which names each theorem and the file
that states it. The statements as Lean prints them are in
[`guarantees/statements/`](guarantees/statements), and the detail of each gap is in the document
named in the last column of the tables of §4.

## 1. Proven guarantees

We use the terms *conform*, *canonical*, *closed*, *checked path*, *kernel* and *main crate* as
[`docs/DESIGN.md`](docs/DESIGN.md#15-definitions) §1.5 defines them. We say that a schema is
*non-vacuous* if it has at least one request environment, that is, some action of the schema
applies to some principal type and some resource type (`Cedarc.Schema.NonVacuous`,
`CedarcSpec/Exec/SchemaCheck.lean`). Both compilers reject every other schema (§5), since no
request conforms to it. We say that the Rust inputs of `cedarc` (an input, a schema, a compiled
schema, metadata) are *related* to Lean ones if `RTInput`, `RSchema`, `RCompiledSchema` and
`RMetadata` hold of them, and that Rust bytes *hold* Lean bytes if `RBytes` holds; the main crate
of `cedarc` builds the Rust inputs (G16). We say that a hash `H` *returns 32 bytes* if it returns
32 bytes on every input (`HashOut32`).

**Definition (complete for an encoder).** Let `e` be an encoder that returns bytes and `d` a
decoder of the same format. We say that `d` is *complete for `e`* if, for every input on which `e`
returns bytes `b`, under the hypotheses of the theorem, `d` returns `Ok` on `b`. Every
completeness theorem of a decoder in this repository is of this form: no theorem states what a
decoder returns on bytes that no encoder writes. This holds of every decoder: the `.cepa` decoder
`decode_policy_set`, and the `.cesc` decoders `decode_schema` of the cedarx kernel and
`decodeSchema` of the Lean specification.

**Definition (complete for a class of inputs).** We say that a function is *complete* for a class
of inputs if a theorem states that it returns `Ok` on every input of the class. The protobuf
loaders `load_entities` and `load_request` of the cedarx kernel are complete for the class of the
byte strings `b` that the Lean models `entitiesS` and `requestS` accept, within a bound on
`b.length`. The models describe the fragment of protobuf that `proto.rs` decodes; they constrain
the form of a message and not its content.

Each paragraph below states the guarantee of one entry point: the hypotheses, then the
conclusion, then the theorems and the tag of §7. The end-to-end theorems of cedarx and cedarz,
the completeness theorems of the decoders and the loaders of the cedarx kernel, and the
completeness theorems of the four modes of the Rust `cedarc` (A7), except
`rust_tables_of_total`, `rust_tables_of_ok_iff` and `rust_cedarc_decompile_complete`, take
`System.Platform.numBits = 64` (A4).

**`cedarc --policies <file> --schema <file>`, full and decision programs.** For every
well-formed, non-vacuous schema `s` and every static policy set `ps` that cedar-spec's `validate`
accepts for `s`, the Lean compiler `compilePolicySet` returns a compiled policy set
(`validated_compiles`, [COMPILES]). For every compiled policy set `cps` of the Lean compiler,
every request environment of `s`, and every request `req` and entities `es` that are an instance
of it and are canonical, with a store `Store.ofEntities es`, the Lean VM returns on `cps` Cedar's
response `isAuthorized req es ps` (full program) or its decision (decision program), or
`outOfMemory`; for templates and links, the response on the static policies followed by the
linked ones (`authorization_correct`, `decision_correct` and their `_t` forms, [AUTHZ]). The
Rust `cedarc` is sound with respect to the Lean one: for related inputs, every mode and every hash
`H`, if `cedarc-kernel` returns bytes (`RustCompilePolicySet`), `compilePolicySetEncodedH` returns
bytes on the Lean inputs, and the Rust bytes hold them (`rust_cedarc_policy_set_encoded`,
[RUST-CEDARC]). It is complete with respect to the Lean one: on a 64-bit platform, for related
inputs and every hash that returns 32 bytes, if `compilePolicySetEncodedH` returns bytes `b`, the
kernel returns bytes that hold `b` (`rust_cedarc_policy_set_encoded_complete`). This theorem has
no hypothesis on the size of the input: the Lean compiler returns bytes only on inputs within the
limits of §5, and these limits and the size of `b`, at most `2^30` bytes, bound every vector
that the kernel builds below `Usize.max`. In particular, if moreover the Lean input is *accepted*
for the schema (`Cedarc.Thm.AcceptedInput`: the schema is well formed and non-vacuous,
`validatePolicies` accepts the static policies, every template has a slot and a valid link and,
if it has two slots, at most 65535 slot candidates, and every link gives a policy that
`validatePolicy` accepts), the metadata is *well formed* (`MetadataOk`: no section is critical,
the section ids are strictly increasing from 1, no section has the id 2 of the link types
section, and the hash and the schema id have 32 bytes), and the compilation *fits*
(`CompileFits`: the input is within the limits of §5, `Cedarc.Limits.withinLimits`, and the
format measure `cedarcFormatMeas` is at most `2^30`), then both compilers return bytes and the
Rust bytes hold the Lean ones (`rust_cedarc_accepted_complete`;
`rust_cedarc_accepted_complete_wire` takes `CompileFitsI`, the same with the measure
`cedarcWireMeasP` of the input in place of `cedarcFormatMeas`) [RUST-TOTAL]. The format measure
is an upper bound of every `u32` field of the compiled policy set and of its size; its bound is
the hypothesis under which the Lean compiler returns bytes on an accepted input
(`compilePolicySetEncodedH_ok`), not a condition on the Rust arithmetic (G24). These theorems
cover the typing pass `type_policies`. The run semantics do not read the links digest [DIGEST].

**`cedarc --schema <file> <output.cesc>` and `--out-schema`.** For a related schema and every
hash `H`, if the kernel returns bytes (`RustCompileSchema`), they hold the bytes of
`compileSchemaEncoded` with the schema id `H t`, where `t` is the result of `tablesOf`
(`rust_cedarc_schema`, [RUST-CEDARC]). Conversely, for every related schema `s'` that is well
formed, non-vacuous and *fits* (`SchOk.SchemaFits`: its types are nested at most `maxDepth` levels
deep and `schemaMeas s' ≤ 2^32 - 1`), and every hash that returns 32 bytes, the kernel returns
bytes, which hold the Lean bytes by `rust_cedarc_schema` (`rust_cedarc_schema_complete`;
`rust_cedarc_schema_complete_size` takes `SchOk.SchemaFitsS`, `56 + 2 * schemaSize s' ≤ 2^32 - 1`,
in place of the bound on `schemaMeas`). Whenever the Lean function returns bytes, the two kernel
stages `tables_of` and `compile_schema_encoded` return bytes that hold them
(`rust_cedarc_schema_total`). The kernel function `schema_wf` collects the environments of the
schema in a `Vec`; their number is at most the square of the size of the compiled schema
(`Cedarc.Thm.environments_le` and `applies_le_encoded`), so it is at most `Usize.max` on a 64-bit
platform (`environments_le_usize`). `rust_tables_of_total` and `rust_tables_of_ok_iff` state that
`tables_of` returns the bytes of `tablesOf` when these have at most `Usize.max` bytes, and returns
no bytes where `tablesOf` fails; they do not state that `tables_of` returns `Err` there rather than
diverging [RUST-TOTAL].

**`cedarc relink`.** Let `art` be the bytes that `compilePolicySetEncodedH` writes for an input
`I` with at least one template and metadata `md` with no section, and `cesc` the bytes that
`encodeSchema` writes for the compiled schema of the same schema with the schema id of `md`. If
every removed id is the id of a link of `I` (`RemovesLinks`) and the added links have pairwise
distinct ids that are not ids of a static policy, a template or a kept link of `I` (`FreshIds`),
then `compileRelink` on `art` and `cesc` returns bytes exactly when the compile of the relinked
input `I.relinked A R` does, and they are the same bytes (`compileRelink_eq`, [RELINK]). The
Rust kernel is sound with respect to `compileRelink` for related inputs and every hash
(`rust_cedarc_relink`, [RUST-CEDARC]). It is complete on 64-bit platforms: for related inputs and
every hash `H`, if `compileRelink` returns bytes `b`, the first kernel stage returns the digest
input `di`, and for every digest that holds `H` of `di`, the second stage returns `b`
(`compile_relink_total`, [RUST-TOTAL]). The digest input repeats the id of a template once per row
that uses it, so it can be longer than `b`; it has at most `b.size + b.size * (b.size + 4)` bytes
(`relinkStage1_input_le`), which is below `Usize.max` since `b` has at most `2^30` bytes.
Completeness takes neither `RemovesLinks` nor `FreshIds`.

**`cedarc --policies <file> --trusted-cesc <file.cesc>`.** The compiler reads a compiled schema
`cs` in place of the Cedar schema. If `cs` is the compiled schema of a schema `s`,
`compilePolicySetEncodedHC` on `cs` is `compilePolicySetEncodedH` on `s`
(`compilePolicySetEncodedHC_eq`). The Rust `decompile_schema` is sound and complete with respect
to `decompileSchema` on related compiled schemas (`rust_cedarc_decompile`,
`rust_cedarc_decompile_complete`), and the kernel is sound with respect to
`compilePolicySetEncodedHC` (`rust_cedarc_policy_set_encoded_c`). On a 64-bit platform, for
related inputs and a hash that returns 32 bytes, the kernel returns the bytes of
`compilePolicySetEncodedHC` whenever that function returns bytes, with no hypothesis on the size
of the input (`rust_cedarc_policy_set_encoded_c_complete`). If moreover `cs` is the compiled
schema of a schema `s'` for which the input is accepted, the metadata is well formed and the
compilation fits (`CompileFits`), both compilers return bytes and the Rust bytes hold the Lean
ones (`rust_cedarc_accepted_c_complete`, and its `_wire` form with `CompileFitsI`)
[TRUSTED-CESC]. The compilers check the limits of §5 on the schema that `decompile_schema`
returns. That `cs` comes from `cedarc` is the caller's responsibility (C2).

**`PolicySet::from_bytes`, `from_vec`, `from_bytes_with`, `from_vec_with`.** On the bytes `v`
of `compilePolicySetEncoded ps schema kind md`, if `decode_policy_set` returns a decoded policy
set `kps`, the header of `kps` holds the hash, the schema id, the payload and the sections of
`md`, its ids and effects are those of `ps`, its kind is `kind`, its program is related to the
code that the Lean compiler emits for `ps` and `kind` (`ArtifactOK`), and it has no templates
and no links (`decode_policy_set_correct`,
[DECODE]). `decode_policy_set` is complete for `compilePolicySetEncoded` when the section ids of
`md` are strictly increasing (`Incr 0 md.sections`), and the decoded set is the one that [DECODE]
describes (`artifact_roundtrip`, [ROUNDTRIP]); it is complete for `compilePolicySetEncodedT`
under the same hypothesis (`decode_policy_set_complete_t`, [DECODE-COMPLETE]). The hypothesis on
the section ids is needed because `encodePolicySet` does not check their order and the decoder
rejects a section id that is not above the previous one. No hypothesis bounds the size of the
bytes: the decoder rejects more than `2^30` bytes, and so does `encodePolicySet` (§5). The
end-to-end theorems hold for the fused program that `from_bytes_with` builds with `optimize: true`
as well as for the decoded program: their hypothesis `LoadProg` admits both [E2E].

**`CompiledSchema::from_bytes`.** On the bytes of `compileSchemaEncoded sid sch`, if
`decode_schema` returns tables `ks`, then `compileSchema sch` returns a compiled schema `cs` and
`ks` is related to `cs` (`decode_schema_correct`, [SCHEMA-DEC]). `decode_schema` is complete for
`compileSchemaEncoded` on non-vacuous schemas (`decode_schema_complete`), and for `encodeSchema`
on compiled schemas whose eid lists are strictly increasing (`decode_schema_enc_complete`), with
tables related to the compiled schema [SCHEMA-COMPLETE]. The Lean `decodeSchema` is complete for
`encodeSchema` and returns the schema id and the compiled schema that were encoded
(`decodeSchema_encodeSchema`, [ROUNDTRIP]). On canonical inputs, the kernel's `check_request`
accepts exactly the requests that Cedar's `validateRequest` accepts, and the closed check of
`check_store` accepts the store of `es` exactly when Cedar's `entitiesMatchEnvironment` accepts
`addActions cs es` [CHECK-IFF].

**`Store::new`, `Store::from_protobuf`, `Store::from_cedar`.** The kernel packers return `Ok`,
with the packed form of the value, on every canonical, well-formed value of depth at most 256
whose bytes fit in a segment [PACK-COMPLETE]. The end-to-end theorems take the index that
`build_index` returns and state their conclusion on the Cedar entities related to the packed store
[E2E], [E2E-CHECKED]. Under the hypotheses of `build_index_complete` on the packed
entities, `build_index` returns an index, or `TooLarge` with at least `2^32 - 2` items, a buffer of
more than `2^32 - 1` bytes, or ancestor ids that do not fit (`¬ ClosureFits`). For closed entities
with fewer than `2^32 - 2` items, a buffer of at most `2^32 - 1` bytes and at most `2^32 - 1`
ancestors in all (`hsum`), it returns an index (`build_index_complete_sized`) [INDEX-COMPLETE].
`check_store` on the store of closed entities `es` returns `Ok` only if
`checkEntities cs (addActions cs es)` holds, and then its index holds the entities of `es` that
are not schema actions (`check_store_sound`); it returns `Ok` when the check holds, up to the
`TooLarge` of the packer (`check_store_complete`), and it returns `Ok`, `TooLarge` or `Entities`
(`check_store_total`) [ACTIONS]. For `Store::from_protobuf`, `load_entities` is complete for
`entitiesS` within `10 * b.length ≤ 2^30` [PROTO-COMPLETE], which implies the limits
`MAX_DEPTH` (256) and `SEG_MAX` (`2^30`) of the packer. If moreover the decoded entities have
pairwise different UIDs, `build_index` then returns an index or `TooLarge` with `¬ ClosureFits`
[LOAD-BUILD]; `load_entities` accepts two entities with one UID, and `build_index` rejects them.
The entities that `load_entities` accepts are canonical and well formed, with well-formed ancestor
sets (`load_entities_canonical`, `cedarx/verif/CedarxProofs/ProtoLoad.lean`), so the theorems for
a store of `Store::from_protobuf` take A2 only for the context of the request
(`end_to_end_proto_ctx`, [E2E]; `end_to_end_proto_checked_ctx`, [E2E-PROTO]). `Store::from_cedar`
passes the bytes of cedar-policy's `Protobuf::encode` to `load_entities`, so the theorems of
`Store::from_protobuf` apply to these bytes; the encoder is trusted (G25).

**`Session::is_authorized`, `Session::decide` and their protobuf forms.** Let the compiled policy
set be the bytes of `compilePolicySetEncoded ps sch .full md` (`.decision` for `decide`) and the
compiled schema the bytes of `compileSchemaEncoded sid sch`, both decoded by the kernel, with
`compileSchema sch = cs` and a loaded program related to the decoded one (`LoadProg`, A5). Let the
packed request and store satisfy the property `PW` of the packed values (A2), let every set of
entities related to the packed store be closed (A3), let `build_index` return an index,
`check_store` return `Ok` with the index `ix`, `check_request` return `true`, and let the first id
of the schema actions be at least the number of entries of `ix` and leave room for one id per
action. Then there are a canonical Cedar request `req` and canonical entities `es` related to the
packed ones, and the result of `is_authorized` is Cedar's full response on `ps`, `req` and
`addActions cs es` (`FullPost`), and that of `decide` Cedar's decision (`DecisionPost`); the only VM
failure is `OutOfMemory` (`end_to_end_checked_packed`, `end_to_end_checked_decision_packed`,
[E2E-PACKED]; `end_to_end_checked` states it from Cedar inputs with A2, [E2E-CHECKED], and
`end_to_end_proto_checked_ctx` for a store from protobuf, with A2 for the context of the request
only, [E2E-PROTO]). Here `addActions cs es` is the entities `es` with the ancestors of each action
entity closed over the schema's action hierarchy, and with every schema action that `es` lacks
added; so the store need not hold the schema's action entities, and two stores that differ only in
the action entities they hold give the same response [ACTIONS]. When the request is given as
protobuf bytes `b` that `load_request` accepts, the request is the one that `Cedarx.Proto.request`
decodes from `b`, and `MainCrateRequest` and `PW` of the request are not hypotheses
(`end_to_end_checked_preq`, `end_to_end_proto_checked_preq` and their decision forms, [E2E-PROTO];
`load_request_exists`, [LOAD-REQ]). `load_request` is complete for `requestS` within
`13 * b.length + 32 ≤ 2^30` [PROTO-COMPLETE].

**The unchecked path.** For the bytes of `compilePolicySetEncoded ps schema .full md` (or
`.decision`), decoded by
the kernel, and every request and entities that conform to `schema`, are canonical and closed,
and are laid out by the main crate (`MainCrateRequest`, `MainCrateStore`, A5) with an index from
`build_index`, `is_authorized` returns Cedar's response on `ps`, `req` and `es`, with the satisfied
and erroring policies in Cedar's order, and `decide` Cedar's decision, or fails with
`OutOfMemory`, for both load paths (`end_to_end`, `end_to_end_decision`; for a store from
protobuf, `end_to_end_proto_ctx`, which takes A2 only for the context of the request) [E2E].

**`cedarc` and cedarx together.** For Rust inputs of `cedarc` related to Lean ones
(`CedarcInput`), every hash `H`, and bytes `r` and `rs` that the Rust `cedarc` returns for the
policy set and the schema (`RustCompilePolicySet`, `RustCompileSchema`), the cedarx kernel
decodes `r` and `rs`, `compileSchema` returns a compiled schema `cs`, and the decoded set *runs
as* the policies (`Verif.RunsFull`, `RunsDecision`, `RunsFullT`, `RunsDecisionT`): on every
request and store that are canonical (A2), closed with well-formed ancestor sets (A3), laid out by
the main crate (A5) and pass the checks of the kernel, `is_authorized` returns Cedar's full
response on `addActions cs es`, and `decide` Cedar's decision, or the kernel fails with
`OutOfMemory`. The theorems take a 64-bit platform (A4). For static policies they take that the
Lean input has no templates and no links (`cedarc_cedarx_end_to_end`,
`cedarc_cedarx_end_to_end_decision`); for templates and links they take no further hypothesis
and conclude in addition that `decode_policy_set` returns on `r` (`cedarc_cedarx_end_to_end_t`,
`cedarc_cedarx_end_to_end_decision_t`). No theorem takes a hypothesis on the sections of the
metadata: the compilers reject metadata whose section ids are not strictly increasing from 1 or
that has a section with the id 2 (§5), and they insert the link types section at the position of
its id, so the section ids of `r` are strictly increasing, as the decoder requires. The
`_complete` forms replace the hypotheses on `r`, `rs` and the decoding by the following ones on
the Lean inputs: the metadata is well formed (`MetadataOk`), the input is accepted for the
schema, `H` returns 32 bytes, the compilation of the full or decision program fits
(`CompileFits`) and the schema fits (`SchOk.SchemaFits`); they conclude that the Rust `cedarc`
returns `rs` and `r` and the conclusion above. The `_complete_wire` forms take
`CompileFitsI` and `SchOk.SchemaFitsS` instead [E2E-CEDARC]. The four theorems without
`_complete` take no hypothesis that the schema is non-vacuous, since `RustCompileSchema` implies
it; the `_complete` and `_complete_wire` forms take it as a conjunct of `AcceptedInput`.

**Extension parsers.** If a kernel parser of `decimal`, `ip`, `datetime` or `duration` returns
`ok w`, then `w` and Cedar's result are both `none` or the same value. For every range of the
input with `o ≤ q ≤ b.length`, the kernel parser returns `ok`, and if Cedar's parser returns a
value, the kernel parser returns `ok (some w)` with that value. There is no hypothesis on the
string [EXT].

**cedarz.** For the bytes of `compilePolicySetEncoded ps schema .full md` (or `.decision`),
decoded by the kernel,
a partial input whose arena and index satisfy `ArenaOK`, `InputR` and `IndexSpec`, and leaves
returned by `run_sym`, on every concrete input that is consistent with the partial one, conforms
to `schema` and is canonical, some leaf holds, and every leaf that holds has the outcome of the
program: the statuses of all the policies (full program) or Cedar's decision (decision program)
(`run_sym_full_sound`, `run_sym_decision_sound`, [SYM-RUST]). The Lean symbolic VM satisfies the
same property against the program semantics (`runSym_sound`, [SYM]).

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
`check_store` replace this hypothesis; §1 states which inputs they accept [CHECK-IFF]. The
unchecked types behind the `internals` feature take A1 as a hypothesis.

**A2, canonical inputs.** The sets and maps of the context, of the attributes, of the tags and of
the entity map are sorted and duplicate-free (`InputsCanonical`;
[`docs/DESIGN.md` Definition 10](docs/DESIGN.md#def-canonical)). The theorems of the checked entry
points [E2E-PACKED], [E2E-PROTO] do not take A2. In its place they take `PW`, that the strings,
field names and ids of the packed values are UTF-8, the type bytes of an entity UID encode a
`Name`, and the fields of an IP address are in range, together with A3 stated of the packed
store (`htr`) and A4; `PW` is a property of the main-crate
conversion, which we do not prove. The order of the packed values follows from the packer
returning `Ok` [E2E-PACKED]. Entities and a request decoded from protobuf bytes are canonical
whenever the loader accepts them, so the theorems that start from protobuf bytes take no `PW` for
those inputs [E2E-PROTO], [LOAD-REQ]. A2 remains a hypothesis of the unchecked theorems [E2E] (their
hypothesis `hwf` concerns one given Cedar request), of the composed theorems [E2E-CEDARC], of the
overlay and sliced theorems [OVERLAY], [SLICE], and of the theorems of cedarz [SYM-RUST], whose
concrete inputs have no packed counterpart.

**A3, closed ancestors.** The ancestor set of each entity contains the ancestors of its ancestors
(`es.Transitive`; [`docs/DESIGN.md` Definition 11](docs/DESIGN.md#def-closed)). A3 is a hypothesis
of every end-to-end theorem of cedarx, on the checked path as well, which also takes well-formed
ancestor sets (`d.ancestors.WellFormed`). The store loaders compute the closure (`build_index`),
but we prove nothing about entities whose ancestor sets are not closed. The theorems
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
proved of the request that `proto::load_request` packs (`load_request_exists`, [LOAD-REQ]).
`cedar::request`, `cedar::value` and `cedar::entity` are conversions that no theorem covers.

**A6, matching compiled policy set and schema.** The compiled policy set and the `.cesc` come
from the same schema. The loaders check that the schema id in the header of the compiled policy
set is equal to the schema id in the header of the `.cesc`; C2 states what this check does not
cover.

**A7, completeness of the Rust compiler.** We say that the Rust compiler is *complete* for a mode
of `cedarc` if, whenever the Lean function of the mode returns bytes, the kernel returns the same
bytes. We prove it for every mode, on Rust inputs related to Lean ones and, where a hash is
computed, for every hash `H` that returns 32 bytes; §1 states each theorem with its hypotheses:
1. `cedarc --schema` and `--out-schema`: `rust_cedarc_schema_total`, `rust_cedarc_schema_complete`
   and `rust_cedarc_schema_complete_size`.
2. `cedarc relink`: `compile_relink_total`, on 64-bit platforms (A4).
3. The typing pass `type_policies` is part of (4).
4. `cedarc --policies <file> --schema <file>`, `--full` and `--decision`:
   `rust_cedarc_policy_set_encoded_complete`, `rust_cedarc_accepted_complete` and
   `rust_cedarc_accepted_complete_wire`.
5. `cedarc --policies <file> --trusted-cesc <file.cesc>`: `rust_cedarc_decompile_complete`,
   `rust_cedarc_policy_set_encoded_c_complete`, `rust_cedarc_accepted_c_complete` and
   `rust_cedarc_accepted_c_complete_wire`.

The hypotheses are of five kinds: the relation of the Rust inputs to the Lean ones, which the
main crate of `cedarc` establishes (G16); the 32-byte hash; the 64-bit platform (A4); the limits
of §5, which both compilers check, as conjuncts of `CompileFits`, `CompileFitsI` and
`SchOk.SchemaFits` in the theorems on accepted inputs; and, in the same theorems, the bounds on
the format measures and on the size of the schema of G24, which no compiler checks. The theorems
that start from the bytes of the Lean compiler (`rust_cedarc_policy_set_encoded_complete`,
`rust_cedarc_policy_set_encoded_c_complete`, `rust_cedarc_schema_total`,
`compile_relink_total`) take only the first three kinds. Where a hypothesis fails, the Rust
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
*experimental* if the API may change and the coverage is partial. §1 states the theorems of each
proved entry point; the tables below give their tags, the assumptions of §2 that they take, and
the status.

### cedarx (`cedarx/src`)

| entry point | theorems | assumptions | status |
|---|---|---|---|
| `CompiledSchema::from_bytes` | [SCHEMA-DEC], [SCHEMA-COMPLETE], [ROUNDTRIP], [CHECK-IFF] | A6, C2 | proved; complete for `compileSchemaEncoded` and `encodeSchema` |
| `PolicySet::from_bytes`, `from_vec`, `from_bytes_with`, `from_vec_with` | [DECODE], [ROUNDTRIP], [DECODE-COMPLETE]; for the fused program, [E2E]; on the output of the Rust `cedarc`, [E2E-CEDARC] | A5 | proved; complete for `compilePolicySetEncoded` and `compilePolicySetEncodedT` |
| `PolicySet::reload`, `reload_with` | the code path of the loaders | A5 | tested |
| `Store::new`, `Store::from_protobuf` | [E2E-PACKED], [E2E-PROTO]; [PACK-COMPLETE], [INDEX-COMPLETE], [ACTIONS]; [PROTO-COMPLETE], [LOAD-BUILD] | A3, A5 | proved; `load_entities` complete for `entitiesS` within a size bound (G12) |
| `Store::from_cedar` (feature `cedar`) | the theorems of `Store::from_protobuf`, on the bytes of `Protobuf::encode` | A3, G25 | proved from the encoded bytes; the encoder is tested |
| `Store::from_json` | the checks: [E2E-PACKED]; the JSON parser: none | A3 | JSON parsing tested |
| `Session::is_authorized`, `Session::decide` | [E2E-PACKED], [E2E-CHECKED]; on the output of the Rust `cedarc`, [E2E-CEDARC] | A3, A5, A6 | proved |
| `Session::is_authorized_protobuf`, `is_authorized_protobuf_into`, `decide_protobuf` | [E2E-PROTO], [LOAD-REQ], [PROTO-COMPLETE] | A3, A5, A6 | proved from the protobuf bytes of the request; `load_request` complete for `requestS` within a size bound (G12); the overlay variants have no protobuf form |
| `PolicySet::metadata`, `policies`, `get(i)`, `templates`, `links`, `Response::determining_ids`, `erroring_ids` | the ids are `kps.ids` of [DECODE] | A5 | tested |
| `UncheckedPolicySet`, `UncheckedSession` (feature `internals`) | [E2E] | A1, A2, A3, A5 | proved |
| `MultiPolicySet`, `MultiSession` | [MANY] | one schema for every part | proved; full programs only |
| `*_with_entities` (feature `overlay`) | [OVERLAY] | A5 (`MainCrateOverlay`) | experimental |
| `SlicedPolicySet`, `SlicedSession`, `SlicedDecisionSet` (feature `slicing`) | [SLICE] | A5 (`MainCrateSliceRequest`) | experimental |
| `IpNet::parse`, the extension parsers | [EXT] | none | proved in both directions |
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
| `cedarc --policies <file> --schema <file>`, full or decision program | [COMPILES], [AUTHZ], [RUST-CEDARC], [RUST-TOTAL], [DIGEST]; run by cedarx, [E2E-CEDARC] | A7 | proved after the conversion of the inputs; complete (A7 (4)) |
| `cedarc --schema <file> <output.cesc>`, and `--out-schema` | [RUST-CEDARC], [RUST-TOTAL]; decoded by cedarx, [E2E-CEDARC] | A7 | proved after the conversion of the schema; complete (A7 (1)) |
| `cedarc relink` | [RELINK], [RUST-CEDARC], [RUST-TOTAL] | A7 | proved for a compiled policy set with templates whose metadata has no section, under `RemovesLinks` and `FreshIds`; complete (A7 (2)) |
| `cedarc --policies <file> --trusted-cesc <file.cesc>` | [TRUSTED-CESC] | C2, A7 | proved after the conversion of the policies; complete (A7 (5)) |
| the reading of the files of `cedarc` (`--policies`, `--schema` in Cedar text, JSON or protobuf), `cedarc::compile` | none: the theorems start after `convert.rs` and `parse_*` | none | tested (differential tests on the benchmark cases) |
| the Lean `cedarc`, `cedarx-spec`, `cedarz-spec` executables | [AUTHZ], [SYM] | the protobuf reader, `Cli/Sha256.lean` and `Cli/Decode.lean` are trusted | reference executables |

### cedarz (`cedarz`)

| entry point | theorems | status |
|---|---|---|
| `PolicySet::from_bytes` | [DECODE] | proved |
| `PolicySet::full`, `decide` | [SYM-RUST] | conditional on `run_sym` returning leaves, on `InputR`, `ArenaOK` and `IndexSpec`, and, for the concrete inputs on which the leaves are evaluated, on A1 and A2 |
| `PInput` builders | assumed (`InputR`, `ArenaOK`) | not proved; built by `cedarz/src/input.rs` |
| `PInput::set_schema` | `schema_side`, not composed into [SYM-RUST] | the schema id of the `.cesc` is compared with that of the compiled policy set (`SchemaSetError::SchemaMismatch`); the comparison is tested (G22) |
| `leaf_decision`, `run_decision`, `eval`, `pretty` | none | not proved |

### Hypotheses of the completeness theorems not stated in §1

| theorems | hypotheses | reason |
|---|---|---|
| `build_index_complete` | A4; `KRel fe es ds addrs us`; `us.Nodup`; `ValidOff fe.buf fe.off (fe.off.length - 1)`; `fe.pst.length = fe.attrs.length + 1`; `fe.tags.length = fe.attrs.length` | an input that violates one of these is rejected (`DuplicateEntity`, `ShortKey`, `Invalid`), and `KRel` does not exclude it |
| `build_index_complete_sized` | the hypotheses of `build_index_complete`; `es.Transitive`; `fe.off.length - 1 < 2^32 - 2`; `fe.buf.length ≤ 2^32 - 1`; at most `2^32 - 1` ancestors in all (`hsum`) | these exclude the three sources of `TooLarge`, and `build_index` returns `ok (.Ok ix)` |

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
| G12 | The protobuf loaders are complete only within size bounds, `proto.rs` rejects some inputs that Cedar's decoder accepts, and the `TooLarge` of `build_index` is not proved necessary, so a failure can reject a valid input (see the text below the table) | S | `docs/DESIGN.md` §3.5, §4 |
| G24 | The theorems on accepted inputs of the Rust `cedarc` (A7) take an upper bound of the written `u32` fields and of the size of the output as the condition under which the Lean compiler returns bytes, and `rust_cedarc_schema_complete_size` and the composed `_complete_wire` theorems bound the size of the input schema (`SchOk.SchemaFitsS`); no compiler or decoder checks these bounds (see the text below the table) | S | `cedarc/verif/CedarcProofs/RustCompilerCompleteness.lean`, `RustCompilerCompletenessWire.lean` |

*G7.* The theorems of the cedarx VM are total. The theorems of cedarc and cedarz, and the theorems
of the loaders and of the checks, are partial: they hold when the function returns `ok`.
Termination rests on Verus, except for the functions of which a theorem of §3 states that they
return `ok`: the extension parsers [EXT]; `decode_policy_set`, and the `prog::verify` that it
runs, on the bytes of the compiler [ROUNDTRIP], [DECODE-COMPLETE]; `build_index`
[INDEX-COMPLETE]; the protobuf loader within its size bounds [PROTO-COMPLETE]; `check_store` on
the store that `Store::new` packed for closed canonical entities (`check_store_total`); and the
entry points of the cedarc kernel within the bounds of A7 [RUST-TOTAL].

*G12.* The decoders are complete for the encoders (§1), and the packers within the limits of
`docs/DESIGN.md` §3.5 [PACK-COMPLETE]. The remaining gaps concern the store and request loaders.
First, the protobuf loaders are complete for `entitiesS` and `requestS` within the bounds
`10 * b.length ≤ 2^30` and `13 * b.length + 32 ≤ 2^30` [PROTO-COMPLETE]; we do not
prove what they return above these bounds. Second, that `load_entities` accepts every entity file
that Cedar's decoder accepts is false: `proto.rs` rejects by design a singular field that occurs
twice, the wire types 3, 4, 6 and 7, a length of `2^31` or more and nesting beyond 128, among
other inputs. Third, `build_index` returns `TooLarge` only if the item count, the buffer or the
number of ancestor ids exceeds its `u32` limit [INDEX-COMPLETE], [LOAD-BUILD]; we do not prove
that it returns `TooLarge` when a limit is exceeded.

*G24.* The theorems that start from the bytes of the Lean compiler
(`rust_cedarc_policy_set_encoded_complete`, `rust_cedarc_policy_set_encoded_c_complete`,
`rust_cedarc_schema_total`, `compile_relink_total`) take no hypothesis on sizes. The theorems on
accepted policy sets, `rust_cedarc_accepted_complete`, `rust_cedarc_accepted_c_complete`, their
`_wire` forms and the composed `_complete` and `_complete_wire` theorems [E2E-CEDARC], conclude
that the Lean compiler returns bytes, which requires every written `u32` field and the size of the
output to be within their limits. They take as hypothesis that the format measure
`cedarcFormatMeas` (in `CompileFits`) or its bound `cedarcWireMeasP` on the input (in
`CompileFitsI`) is at most `2^30`. The measures are upper bounds of every `u32` field of the
compiled policy set and of its size, so the hypothesis is stronger than the checks of §5: a policy
set whose fields and size fit and whose measure does not is compiled by both compilers and not
covered by these theorems; it is covered by `rust_cedarc_policy_set_encoded_complete`. In the same
way, `rust_cedarc_schema_complete_size` and the composed `_complete_wire` theorems bound the input
schema, `56 + 2 * schemaSize ≤ 2^32 - 1` (`SchOk.SchemaFitsS`), in place of the size of the
compiled schema. No hypothesis can change the bytes of a compiled policy set. The measures are
defined in the docstrings of `cedarc/verif/CedarcProofs/Complete/PolicySet.lean`
(`cedarcFormatMeas`), `Size/Wire/Pay.lean` (`cedarcWireMeasP`) and
`RustCompilerCompletenessSchemaSize.lean` (`schemaSize`). The docstring of `cedarcWireMeasP` gives
the numbers of policies of some static policy sets for which `cedarcWireMeasP ≤ 2^30` holds. We
have not computed them for policy sets with templates.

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
`decodeArtifact` in Lean). The completeness theorems that start from the bytes of the Lean
compiler need no hypothesis on the limits; the theorems on accepted inputs (A7) take the limits on
the input as hypotheses.

We define the *size of the input* of `cedarc --policies` once, as `Cedarc.Limits.inputSize inp s`
(`CedarcSpec/Exec/Limits.lean`): the sum of the sizes of the static policies, of the templates and
of the schema. The size of an expression (`exprSize`) is 1 per node, the UTF-8 bytes of every
string literal and attribute name, the bytes of the encoded entity type (`encName`) and of the eid
of every uid literal with 8 more, the size of every `like` pattern, the bytes of the encoded type
of every `is`, 40 per call of `ip`, and 1 per element of every list. The size of a static policy
(`policySize`) is the bytes of its id and the size of its expression; the size of a template
(`templateSize`) is the bytes of its id, 3, and the size of the expression of the template with
its slot tests replaced by `true`. The size of the schema (`schemaSize`) is the bytes of its
names, eids and types and a constant per entity type, action, attribute and list element; it is
equal to the measure `SchOk.schemaSize` of `rust_cedarc_schema_complete_size`
(`SzLim.schemaSize_eq_limits`). The *number of request environments* (`environmentCount s`) is
the sum over the actions of the number of principal types times the number of resource types;
it is the length of `s.environments` (`Cedarc.Proof.environmentCount_eq`). The links are not
counted: every link id and slot uid is written to the compiled policy set, whose size is at most
`2^30` bytes, and a relink keeps the static policies, the templates and the schema, so the
relinked input has the size of the input. The Rust kernel computes both numbers with additions
capped at the limit plus 1 (`cedarc/kernel/src/limits.rs`), so the messages contain no number.
For example, a schema with one action that applies to 1025 principal types and 1025 resource
types has 1050625 request environments and is rejected with the message of the limit on the
number of request environments.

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
| size of the input of `cedarc --policies` (`inputSize`) | at most `inputSizeMax` (Lean) = `INPUT_SIZE_MAX` (Rust) = `2^30` = 1073741824 | `compilePolicySetEncodedH` (Lean) and `compile_policy_set_encoded_h_1` (Rust, `input_size`, `SetTErr::InputTooLarge`), first, with "the size of the policies, templates and schema is above the limit of 1073741824" |
| request environments of the schema of `cedarc --policies` (`environmentCount`) | at most `environmentsMax` (Lean) = `ENVIRONMENTS_MAX` (Rust) = `2^20` = 1048576 | the same functions (`env_count`, `SetTErr::TooManyEnvironments`), second, with "the number of request environments of the schema is above the limit of 1048576" |
| order of the sections of the metadata (`sectionsIncreasing`) | ids strictly increasing from 1 | the same functions (`sections_increasing`, `SetTErr::SectionOrder`), third, with "the section ids of the metadata are not increasing from 1" |
| a section of the metadata with the id 2 of the link types section | none | the same functions (`has_link_types_section`, `SetTErr::SectionLinkTypes`), fourth, with "a section of the metadata has the id 2 of the link types section" |

The hypothesis `SchemaDepthOk` is the condition under which `compileType` does not exhaust its fuel,
so the compilers reject exactly the schemas that fail it. The *slot candidates* of a schema are the
uids that `hasValidLink` substitutes for a slot (`slotCandidates`): one per entity type that is not
an enumeration, every member of each enumeration, and every action. For a template with two slots,
`hasValidLink` checks every pair, so the limit bounds the search by `65535^2` slot environments,
which fits in a `usize` on every platform; the conjunct `slotCandidatesFit` of `AcceptedInput` is
the limit itself. For the size of the compiled schema the hypothesis is the limit itself; for the
`u32` fields and the size of the compiled policy set, the hypothesis of the theorems on accepted
inputs is a bound on a measure that is larger than every field (G24). A theorem that starts from
bytes that a compiler returned needs no hypothesis on these sizes.

The four checks on the input of `cedarc --policies` run in the order of the table, before
`compileSetT`, and depend on the input only; `--trusted-cesc` runs them on the schema that
`decompileSchema` returns. On a set with templates the compilers insert the link types section
into the sections of the metadata after the sections with an id below 2 and before the others
(`withLinkTypes` in Lean, `insert_sections` in Rust; `docs/BYTECODE_DESIGN.md` §4.4). With the
third and the fourth check, the section ids of every compiled policy set that `cedarc` writes are
strictly increasing, which is the condition of the decoder of cedarx (`Incr 0`, [ROUNDTRIP]).

*Arithmetic of the writers.* The Rust compiler computes every intermediate count, offset and size
as a `usize`, which has 64 bits under A4, and writes a `u32` field only through a checked
conversion: `wire::u32` and `entries` return `WireErr::NotU32`, and `sections_body` returns
`WireErr::SectionTooLarge`, when the value is above `2^32 - 1` (`cedarc/kernel/src/wire.rs`). The
kernel contains no addition, subtraction or multiplication on `u32` values. Three kinds of `u32`
values are produced without this check. The first two are produced by a cast that truncates,
`as u32` in Rust and `Nat.toUInt32` in Lean, in the same places in both compilers, so the bytes of
the two agree even where a cast truncates. No written value is truncated:
1. the offsets of literals in the arena and the length prefixes of the strings and uids in it
   (`push_str`, `push_uid`, `push_ip`, `cedarc/kernel/src/arena.rs`), written as operands of the
   program. Each is at most the length of the arena, which `encode_program` writes with
   `wire::u32`; when the compiled policy set is written, the arena has fewer than `2^32` bytes and
   no offset or prefix is truncated;
2. the length prefixes of the uid keys (`uid_key`, `cedarc/kernel/src/assemble.rs`; `uidKey` in
   Lean). The keys order the entries of the table of a `jmpact` and the actions of a schema; they
   are compared and never written. Within the limit on the size of the input, every type name and
   eid has at most `2^30` bytes, so no prefix is truncated;
3. the attribute hint word, the operand of `getatr` (`attr_hint_word`,
   `cedarc/kernel/src/load.rs`; `AttrHint.word` in Lean), which is the position of the attribute
   when it is below `2^32 - 1` and `2^32 - 1` otherwise, in both compilers; it saturates and is
   never truncated.

The Lean writer `Wire.u32` fails on the same values as the checked conversions. For a 64-bit
platform (A4), a hash that returns 32 bytes on every input, and Rust inputs that are related to
the Lean inputs, the Rust compiler returns bytes exactly when the Lean compiler does:
`rust_cedarc_policy_set_encoded` states that the Rust compiler returns bytes only where the Lean
compiler returns the same bytes, and `rust_cedarc_policy_set_encoded_complete` that it returns
bytes wherever the Lean compiler does. In particular, every input on which the Rust compiler
returns `NotU32` or `SectionTooLarge` is an input on which the Lean compiler fails. The converse,
that the Rust compiler returns an error on every input on which the Lean compiler fails, is not
stated by these theorems: it needs the termination of the Rust compiler, which rests on Verus
(G7), and the error may be `OutOfMemory` (G8). The theorems do not relate the kind of the Rust
error to the Lean message.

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
- [RELINK] `compileRelink_eq` (`CedarcSpec/Thm/Relink.lean`): a relink writes the bytes of a
  compile of the relinked input, with the input hash of the starting compiled policy set.
- [TRUSTED-CESC] `compilePolicySetEncodedHC_eq` (`CedarcSpec/Thm/SchemaDecompile.lean`),
  `rust_cedarc_policy_set_encoded_c` (cedarc `RustCompilerSoundness.lean`), `rust_cedarc_decompile`
  (cedarc `SchemaDecompile.lean`), `rust_cedarc_decompile_complete` (cedarc
  `CompleteDecompile.lean`), `rust_cedarc_policy_set_encoded_c_complete` and
  `rust_cedarc_accepted_c_complete` (cedarc `RustCompilerCompleteness.lean`), and
  `rust_cedarc_accepted_c_complete_wire` (cedarc `RustCompilerCompletenessWire.lean`).
- [AST-ERROR] `evaluate_error_isAst` (`CedarxSpec/Thm/Semantics/AstError.lean`).

**Compiler (Rust)**
- [RUST-CEDARC] `rust_cedarc_policy_set_encoded`, `rust_cedarc_schema`, `rust_cedarc_relink` (cedarc
  `RustCompilerSoundness.lean`): soundness of the Rust compiler. For any hash, on inputs related to
  the Lean ones, if `cedarc-kernel` returns bytes, they are the bytes of `compilePolicySetEncodedH`,
  of `compileSchemaEncoded` after `tablesOf`, or of `compileRelink`.
- [E2E-CEDARC] `cedarc_cedarx_end_to_end`, `cedarc_cedarx_end_to_end_decision`, their `_t`
  variants, and the `_complete` and `_complete_wire` forms of the four
  (`CompilerRuntimeComposition.lean` of `verif/`), stated in §1.
- [RUST-TOTAL] `rust_cedarc_schema_total`, `rust_tables_of_total`, `rust_tables_of_ok_iff` (cedarc
  `RustCompilerTotalitySchema.lean`), `compile_relink_total` (cedarc
  `TotalRelinkNameEnc.lean`), `rust_cedarc_schema_complete` (cedarc
  `RustCompilerCompletenessSchema.lean`), `rust_cedarc_schema_complete_size` (cedarc
  `RustCompilerCompletenessSchemaSize.lean`), `rust_cedarc_policy_set_encoded_complete` and
  `rust_cedarc_accepted_complete` (cedarc `RustCompilerCompleteness.lean`),
  `rust_cedarc_accepted_complete_wire` (cedarc `RustCompilerCompletenessWire.lean`).
- [DIGEST] `isAuthorizedP_linksDigest`, `decideP_linksDigest` (cedarc
  `RustCompilerTotalitySchema.lean`).

**Runtime (cedarx)**
- [E2E] `end_to_end`, `end_to_end_decision` (`CorrectOnBytes.lean`): from the bytes of the compiled
  policy set, when the decoder accepts them, for both load paths (`PolicySet::from_bytes`, and
  `from_bytes_with` with `optimize: true`); `end_to_end_proto_ctx` (`ProtoLoad.lean`) for a store
  from protobuf. The hypothesis `LoadProg kps.prog fp` (`Fuse.lean`) states that the loaded
  program `fp` is the decoded program or the result of `fuse_program` on it.
- [E2E-CHECKED] `end_to_end_checked` (`CorrectOnBytesChecked.lean`): conformance replaced by the
  checks of the compiled schema. The hypothesis about the store is one call of the kernel's
  `check_store` on the index that `build_index` returns. The run is on the kernel's `WithActions`
  over the index that `check_store` returns, and the response is Cedar's on `addActions cs es`.
- [E2E-PACKED] `end_to_end_checked_packed`, `end_to_end_checked_decision_packed`
  (`CorrectOnBytesChecked.lean`), `end_to_end_proto_checked_packed` (`ProtoLoad.lean`): there exist
  a canonical Cedar request and a canonical Cedar store related to the packed ones, and the
  response is Cedar's on them, with the schema's actions as in [E2E-CHECKED].
- [E2E-PROTO] `end_to_end_checked_preq`, `end_to_end_checked_decision_preq`
  (`CorrectOnBytesChecked.lean`), `end_to_end_proto_checked_preq`,
  `end_to_end_proto_checked_decision_preq` (`ProtoLoad.lean`): the same,
  from the protobuf bytes of the request; `end_to_end_proto_checked_ctx` for the entities that the
  decoder builds.
- [MANY] `end_to_end_many`, `end_to_end_many_union`, `end_to_end_many_checked`,
  `end_to_end_many_checked_packed`, `end_to_end_many_checked_preq` (`CorrectOnBytesMany.lean`); the
  three checked ones state the responses on `addActions cs es`.
- [OVERLAY] `end_to_end_overlay_checked` (`OverlayChecked.lean`), `overlay_agrees_with_rebuild`
  (`OverlayAgree.lean`).
  The checked theorems run `prepare_overlay` on the base index that `check_store` returns
  (`OverlayRunChecked`), and state Cedar's response on `addActions cs es`, where `es` is the
  base entities combined with the added ones.
- [SLICE] `end_to_end_sliced`, `end_to_end_sliced_checked`,
  `slice_matches_sound`, `slice_matches_complete`, `slice_hier_matches_sound`,
  `slice_hier_matches_complete` (`SliceEnd.lean`), `end_to_end_sliced_decision`
  (`SliceDecision.lean`). `end_to_end_sliced_checked` is the checked sliced theorem on the index
  that `check_store` returns, with the response on `addActions cs es`. `slice_hier_matches_complete`
  is the converse of `slice_hier_matches_sound`: on the index that `build_index` returns for closed
  entities `es`, if the entity of each fixed variable of the request has in `es` exactly the
  pinned ancestors (`HierAgrees`), the per-request check of a sliced set returns 0.
- [SCHEMA-DEC] `decode_schema_correct` (`CorrectOnBytesChecked.lean`).
- [SCHEMA-COMPLETE] `decode_schema_complete` (`CorrectOnBytesChecked.lean`),
  `decode_schema_enc_complete` (`SchemaDecode.lean`): `decode_schema` returns `Ok`, with tables
  related to the compiled schema, on the bytes of `compileSchemaEncoded` for a non-vacuous schema,
  and on the bytes of `encodeSchema` for a compiled schema whose eid lists are strictly increasing;
  the first follows from the second, since every eid list of `compileSchema` is strictly increasing
  for a non-vacuous schema.
- [CHECK-IFF] `check_request_iff` (`SchemaComplete.lean`), `check_entities_iff` (`StoreCheck.lean`,
  stated of `check_entities_closed` and `addActions cs es`), with `checkRequest_iff`,
  `checkEntities_iff` (`CedarcSpec/Thm/SchemaCheck.lean`).
- [ACTIONS] the action table of the compiled schema. `check_store_sound` (`StoreCheck.lean`): if
  `check_store` returns `Ok` on the store that `Store::new` packed for closed entities `es`, then
  `checkEntities cs (addActions cs es)` holds, the index it returns holds `dropActions cs es` (the
  entities of `es` that are not schema actions), and its bytes hold the record with no fields.
  `check_store_complete` is the converse, up to the `TooLarge` error of the packer, and
  `check_store_total` states that `check_store` returns `Ok`, `TooLarge` or `Entities` with no
  panic. `insertActions_find?`, `insertActions_eq_cedar`
  (`CedarcSpec/Thm/InsertActions.lean`): a schema action that `es` lacks is the entity that Cedar
  builds from the schema (`actionSchemaEntryToEntityData`). `insertActions_insensitive`,
  `checked_store_insensitive`,
  `checked_store_decision_insensitive` (`CedarcSpec/Thm/Insensitive.lean`): two sets of entities
  that agree on every UID that is not a schema action, and both pass the checks, give the same
  response. `find_action_sorted_ok` (`SchemaCheck.lean`) and `find_action_sorted_true`
  (`SchemaComplete.lean`): the bisection over the action order of the compiled schema returns the
  index of the action with the searched key if there is one, and only then.
  `checked_hier_matches_sound` (`SliceEnd.lean`), `checked_hier_matches_sound_sem`,
  `checked_hier_matches_complete` and `checked_hier_matches_complete_store`: the per-request
  check of a sliced set on a checked store compares the ancestors of a fixed schema action with
  those of the schema, in both directions.
- [DECODE] `decode_policy_set_correct` (`Artifact.lean`).
- [ROUNDTRIP] `artifact_roundtrip` (`ArtifactComplete.lean`): on the bytes of
  `compilePolicySetEncoded`, on a 64-bit platform and when the section ids of the metadata are
  strictly increasing, `decode_policy_set` returns `Ok` with the set that [DECODE] describes
  (`DecodedArtifact`). `decodeSchema_encodeSchema` (`CedarcSpec/Thm/SchemaDecode.lean`) states the
  same of the Lean decoder of the compiled schema; [SCHEMA-COMPLETE] states it of the kernel's.
- [DECODE-COMPLETE] `decode_policy_set_complete_t` (`LinksComplete.lean`): on the bytes of
  `compilePolicySetEncodedT`, under the hypotheses of `artifact_roundtrip`, `decode_policy_set`
  returns `Ok`.
- [EXT] `decimal_parse_rel`, `ip_rel`, `datetime_parse_rel`, `duration_parse_rel` (`Decimal.lean`,
  `IpAddr.lean`, `DatetimeFmt.lean`, `Duration.lean`): if the kernel
  parser returns `ok w`, then `w` and Cedar's result are both `none` or the same value.
  `decimal_parse_complete`, `ip_complete`, `datetime_parse_complete`, `duration_parse_complete`
  (`Complete.lean`): if Cedar's parser returns a value, the kernel parser returns `ok (some w)`
  with that value. `decimal_parse_total`, `ip_total`, `datetime_parse_total`,
  `duration_parse_total` (`Total.lean`, `IpTotal.lean`, `DatetimeTotal.lean`, `DurTotal.lean`):
  the kernel parser returns `ok` on every input in range.
- [PACK-COMPLETE] `pack_value_complete`, `pack_record_complete`, `pack_str_complete`,
  `pack_uid_complete`, `pack_record_in_complete` (`PackComplete.lean`): the kernel packers return
  `Ok`, with the packed form of the value, on a canonical, well-formed value of depth at most 256
  whose bytes fit in a segment; `pack_record_in_complete` takes `st.length + len ≤ Usize.max`.
- [LOAD-REQ] `load_request_exists` (`ProtoRequest.lean`): if `load_request` returns a request,
  `Cedarx.Proto.request` decodes the same bytes to a request with a canonical context that is
  related to it by `MainCrateRequest`.
- [PROTO-COMPLETE] `load_entities_complete` (`ProtoStrictEnt.lean`), `load_request_complete`
  (`ProtoStrictReq.lean`).
- [INDEX-COMPLETE] `build_index_complete` (`IndexBuildComplete.lean`),
  `build_index_complete_sized` (`IndexAncSum.lean`).
- [LOAD-BUILD] `load_entities_build_complete` (`ProtoLoadValid.lean`).
- [PROTO-AGREE] `requestMsgWith_cedarProto`, `requestOf_cedarProto`, `request_cedarProto`,
  `request_eq_requestWith` (`CedarxProto/Agree.lean`).

**Symbolic VM (cedarz)**
- [SYM] `Cedarz.Thm.runSym_sound` (`CedarzSpec/Thm/Sound.lean`).
- [SYM-RUST] `CedarzProofs.run_sym_full_sound`, `run_sym_decision_sound` (cedarz
  `Artifact.lean`): the statement of [SYM] for `cedarz-kernel`, from the bytes of the compiled policy set, down to
  the statuses of the policies and Cedar's decision, if `run_sym` returns leaves and the partial
  input satisfies `InputR` and `ArenaOK`.
