# Guarantees and gaps

This page states what the theorems say about each entry point, what a caller has to ensure for
them to apply, and what is not proved. It is the one place where the gaps are listed. The
statements of the theorems are in [`docs/DESIGN.md`](docs/DESIGN.md) §3, and the details of each
gap are in the document named in the last column of §4.

## 1. Proven guarantees

We prove that an artifact that the Lean compiler writes, run by cedarx (the Rust VM), returns
Cedar's response, or the decision, of the Cedar Lean spec's `isAuthorized`, or fails with
`OutOfMemory`. We prove this from the bytes of the artifact, for requests and entities that
satisfy the assumptions of §2, through the checks of the compiled schema (`PolicySet`, `Store`,
`Session`). We state the compiler theorems about the Lean compiler (`spec/CedarcSpec`), and we
prove that the Rust `cedarc`, when it returns bytes, writes the bytes of the Lean function of the
same mode. We define the terms conform, canonical, closed, checked path, kernel and main crate in
[`docs/DESIGN.md`](docs/DESIGN.md#15-definitions) §1.5.

The script `scripts/verify_all.sh` runs every check. It checks that:
- the axioms of the top-level theorems on every Lean build (the `Axioms.lean` files) are only
 `propext`, `Classical.choice` and `Quot.sound` only.
- the Lean packages contain no `sorry`, `admit`, `native_decide`, `bv_decide` or `axiom` (`scripts/check_no_sorry.sh`),
- and the four Rust kernels (`cedar-common-kernel`, which holds the shared parsers, `cedarx-kernel`,
 `cedarz-kernel` and `cedarc-kernel`) have no `external_body`, `assume_specification` or `assume`.

## 2. Caller assumptions

We assume the following. We define each assumption here once, and the tables below refer to it
by number.

- **A1, conformance.** We assume that the request and the entities *conform* to the schema the
  policies were compiled for: they are an instance of one request environment of the schema
  ([`docs/DESIGN.md` Definition 9](docs/DESIGN.md#def-conform)). The checked path (`PolicySet`, `Store`,
  `Session`) replaces this assumption by the kernel's `check_request` and `check_entities` on the
  decoded compiled schema. On canonical inputs these accept exactly what Cedar's
  `validateRequest` and `entitiesMatchEnvironment` accept (`check_request_iff`,
  `check_entities_iff`, with `checkRequest_iff` and `checkEntities_iff` of
  `spec/CedarcSpec/Thm/SchemaCheck.lean`). The unchecked types behind `internals` take A1 as a
  hypothesis.
- **A2, canonical inputs.** We assume that the sets and maps of the context, the attributes, the tags and the
  entity map are sorted and duplicate-free (`InputsCanonical`,
  `spec/CedarcSpec/Thm/Compiler/EraseOps.lean`;
  [`docs/DESIGN.md` Definition 10](docs/DESIGN.md#def-canonical)).

  *A2 is not a hypothesis of the theorems of the checked entry points*: `end_to_end_checked*_packed`, `end_to_end_many_checked_packed` and
  `end_to_end_proto_checked*_packed` state that there is a canonical Cedar request and a canonical
  Cedar store related to the packed ones, and that the result is Cedar's on them. This means when you
  use the checked, public API, you don't have to ensure your input is canonical!
  These theorems take three other hypotheses:
  - `PW` (`cedarx/verif/KernelProofs/PackExists.lean`) on the packed values: strings, field names
    and ids are UTF-8, the type bytes of an entity UID encode a `Name`, and the fields of an IP
    address are in range. `PW` is a property of the output of the main-crate conversion of
    `Value`, `Request` and `Entity`, which is outside of the proven kernel.
    We prove that the packed values are sorted from the packer returning `Ok`
    (it checks the order, `PackError::Unsorted`).
  - `htr`, A3 on the packed store: every Cedar store related to the packed one is closed.
  - A 64-bit platform.

  On the protobuf path, we prove that the entities that `Cedarx.Proto.entities` decodes are
  canonical when the loader accepts the bytes (`load_entities_canonical`).

  A2 remains a hypothesis of the theorems that quantify over Cedar-level inputs:
  - the unchecked `end_to_end*` and `end_to_end_proto*` theorems (the `_ctx` variants of the latter
    assume it only of the context, `hctx`). Their hypothesis `hwf` is about one given Cedar
    request, so the request cannot be existentially quantified;
  - the overlay and sliced theorems (`end_to_end_overlay*`, `end_to_end_sliced*`), which would need
    an existence argument of their own for the combined or sliced store;
  - the cedarz theorems `run_sym_full_sound` and `run_sym_decision_sound`, whose concrete inputs
    have no packed counterpart.

  The checks of the compiled schema do not establish A2.
- **A3, ancestors.** We assume that the entities are *closed*: the ancestor set of each entity contains the
  ancestors of its ancestors (`es.Transitive`,
  [`docs/DESIGN.md` Definition 11](docs/DESIGN.md#def-closed)). `es.Transitive` is a hypothesis of
  every end-to-end theorem of cedarx (`end_to_end*`), on the checked path too, and of
  `build_index_sem`. On the checked path the ancestor sets must also be well formed
  (`d.ancestors.WellFormed`, a different property). The store loaders compute the closure
  (`build_index`), as cedar-policy's `Entities` does, but we prove nothing about entities whose ancestor
  sets are not closed: on them the index can hold more ancestors than the entities give
  (`build_index_sem`, `cedarx/verif/KernelProofs/IndexBuild.lean`). `authorization_correct`
  reads the entities with `Store.ofEntities`, which builds no closure, and the theorems of cedarz
  (`run_sym_full_sound`, `run_sym_decision_sound`) have no closedness hypothesis.
- **A4, 64-bit targets.** The theorems assume `numBits = 64`. The four kernel crates fail to
  compile when `target_pointer_width` is not 64 (`compile_error!` in each `kernel/src/lib.rs`), so
  `cedarx`, `cedarz` and `cedarc` do not build on other targets. The exception is the cargo
  feature `unverified-32bit` of the cedar-common, cedarx and cedarc kernels, which lifts the check
  for the wasm32 crates `cedarx/wasm` and `cedarc/wasm`; no theorem covers those builds.
- **A5, main-crate code.** We take the main crates' work around the kernel calls as hypotheses
  of the theorems: `MainCrateRequest`, `MainCrateStore`, `LoadProg`, `LoadLinks`, `LoadIndex`,
  `MainCrateOverlay`, `MainCrateSliceRequest`, `LoadSliceProg`. The code behind them (`cedarx/src`)
  is tested and not translated.
- **A6, matching artifact and schema.** We assume that the artifact and the `.cesc` come from the
  same schema.
  The loaders compare the schema ids of the two files. The ids are hashes written by `cedarc`;
  the check detects a mismatched pair and a corrupted file.
- **A7, the bytes come from `cedarc`.** The `rust_cedarc_*` theorems are partial refinements: if
  `cedarc-kernel` returns bytes, they are the Lean compiler's. We prove the converse for two modes.
  For `--schema`: if `tablesOf` followed by `compileSchemaArtifact` returns bytes, then `tables_of` and
  `compile_schema_artifact` return `ok (.Ok _)` with those bytes (`rust_cedarc_schema_total`,
  `rust_tables_of_total`). For `--relink`: if `compileRelink` returns bytes `b` and the further
  bounds of §3 hold, then `compile_relink_1` returns `ok (.Ok (sp, rows, di))`, and for every
  digest `d` that is `H` of `di`, `compile_relink_2` returns `ok (.Ok r)` with `r` related to `b`
  (`compile_relink_total`). We do not prove it for the policy compile path
  (`compileArtifactH`: `--full`, `--decision`, `--trusted-cesc`). We prove the totality of some
  functions that `compileArtifactH` calls (§3, `cedarc --full`); we do not prove that
  `compileArtifactH` is total.

Three further conditions are not hypotheses of the theorems and are the caller's responsibility:

- **`.cepa` integrity.** The metadata hash is the hash of the compiler's input, not of the
  artifact. The decoder verifies the program structure, but a flipped `pshint` operand, or a jump
  target of equal stack height, decodes, verifies and changes answers. Load artifacts from a
  trusted source, or sign them or add a checksum section.
- **`.cesc` provenance.** The compiled schema is assumed to come from `cedarc --schema`
  (`FromCompileSchema`). The runtime checks the id in the header against the tables, which catches
  a corrupted file and not a forged one, and tables that are not those of a well-formed schema
  can change decisions. The same holds for `cedarc compile --trusted-cesc`, which types policies from
  a `.cesc` instead of the Cedar schema.
- **Which validator.** When we say that the compiler accepts every set that Cedar's validator
  accepts, we mean cedar-spec's `validate` and the Lean compiler's `compilePolicySet`
  (`validated_compiles`).
  We do not prove that writing the artifact succeeds: `compileArtifact` fails, for example, on a
  count, a length or an operand of `2^32` or more, which the `u32` fields of the format cannot
  hold, and the `cedarc` executables reject an artifact over the limits of
  `docs/BYTECODE_DESIGN.md` §4.5, which also lists every case of the first kind. For templates and links, cedar-policy 4.15 and
  `validatePolicy` disagree in both directions: on the 260 links of `cedarx-integration/tests/templates.rs`,
  `validatePolicy` accepts 121; 4 links it rejects are accepted by cedar-policy, and 107 links it
  accepts belong to templates cedar-policy rejects. `cedarc` follows `validatePolicy`, that is, the
  static-policy definition applied to the linked policy.

## 3. Entry points and their theorems

We say that an entry point is *proved* if the named theorem states its behavior from the artifact
bytes under the assumptions listed, *tested* if no theorem names it and the differential tests
check it, and *experimental* if the API may change and the coverage is partial.

### cedarx (`cedarx/src`)

| entry point | theorem | assumptions | status |
|---|---|---|---|
| `CompiledSchema::from_bytes` | `decode_schema_correct`, `check_request_iff`, `check_entities_iff`; completeness: `decode_schema_complete` (`CheckedEndToEnd.lean`), `decode_schema_enc_complete` (`SchemaDecode.lean`) | A6; `.cesc` provenance | proved; completeness: on the bytes of `compileSchemaArtifact` (`decode_schema_complete`), and on the bytes of `encodeSchema` for any schema id (`decode_schema_enc_complete`), `decode_schema` returns `Ok` with tables related to the compiled schema |
| `PolicySet::from_bytes`, `from_vec`, `from_bytes_with`, `from_vec_with` | first conjunct of `end_to_end`; `LoadProg`, `Fuse.loadProg_correct`. Completeness of `prog::verify` on the compiler's output: `verify_complete`, `verify_accepts`, `decisionCode_assembled`, `fullCode_assembled`, `decisionCodeOf_assembled`, `fullCodeOf_assembled`, and without `CodeAr`: `decisionProg_heights`, `fullProg_heights`. Completeness of the decoder: `decode_policy_set_complete`, `decode_program_complete` | A5; the hypotheses of §3 | proved. Completeness of `decode_policy_set`: `decode_policy_set_complete` states that it returns `Ok` on the bytes of `compileArtifact` (static policies, no templates). That it returns `Ok` on the bytes of `compileArtifactH` for an artifact with templates is not proved (G12 (1)) |
| `PolicySet::reload`, `reload_with` | same code path as the loaders | A5 | tested |
| `Store::new`, `Store::from_protobuf` | `end_to_end_checked_packed`, `end_to_end_proto_checked_packed` (+ `_decision`, `_t`, `_decision_t`), and `end_to_end_proto_checked_ctx` for the entities the decoder builds. Index builder, the parts of `build_index`: `item_cmp_total_preorder`, `item_cmp_check`, `first_items_spec`, `sort_run_spec`, `dedup_spec`, `closure_complete`, `flat_keys_complete`. Completeness of `build_index`: `build_index_complete`, `build_index_complete_sized`. Completeness of the value layer of the protobuf loader: `val_both_complete` | A3, A5 | proved. That `load_entities` accepts every input of the fragment it decodes is not proved (G12 (2)) |
| `Store::from_cedar` (feature `cedar`) | the checks of `Store::new`: `end_to_end_checked_packed`. The conversion from cedar-policy's `Entities`: none | A3 | conversion tested |
| `Store::from_json` | the checks: `end_to_end_checked_packed`. The JSON parser: none | A3 | JSON parsing tested |
| `Session::is_authorized`, `Session::decide` | `end_to_end_checked_packed`, `end_to_end_checked_decision_packed` (+ `_t`, `_decision_t`) | A3, A5, A6 | proved |
| `PolicySet::metadata`, `policies`, `get(i)`, `templates`, `links`, `Response::determining_ids`, `erroring_ids` | ids are `kps.ids` of `decode_policy_set_correct` | A5 | tested |
| `MultiPolicySet`, `MultiSession` | `end_to_end_many`, `end_to_end_many_union`, `end_to_end_many_checked`, `end_to_end_many_checked_packed` | one schema for every part | proved; full programs only |
| `*_with_entities` (entity overlay, feature `overlay`) | `end_to_end_overlay_checked` (+ `_decision`, `_proto`), `overlay_agrees_with_rebuild` | A5 (`MainCrateOverlay`) | experimental |
| `SlicedPolicySet`, `SlicedSession` (feature `slicing`) | `end_to_end_sliced`, `_checked`, `_t`, `slice_matches_sound`, `slice_matches_complete`, `slice_hier_matches_sound` | A5 (`MainCrateSliceRequest`) | experimental |
| `SlicedDecisionSet` (feature `slicing`) | `end_to_end_sliced_decision` | A5 | experimental |
| `IpNet::parse`, the extension parsers | `decimal_parse_rel`, `ip_rel`, `datetime_parse_rel`, `duration_parse_rel`; `decimal_parse_complete`, `ip_complete`, `datetime_parse_complete`, `duration_parse_complete`; `decimal_parse_total`, `ip_total`, `datetime_parse_total`, `duration_parse_total`; `ext_complete` for the wrappers of the protobuf loader | `o ≤ q ≤ b.length` for the last three groups | proved in both directions. If the kernel's parser returns `ok w`, then `w` and Cedar's result are both `none` or both the same value (`*_rel`). If Cedar's parser returns a value, the kernel's returns `ok (some w)` with that value (`*_complete`). On every input in range the kernel's parser returns `ok` (`*_total`) |
| `Value`, `Request`, `Entity` packing | the kernel packers: `pack_value_complete`, `pack_record_complete`, `pack_str_complete`, `pack_uid_complete`, and `pack_value_in_complete`, `pack_set_in_complete`, `pack_record_in_complete` for values inside a field stack (`cedarx/verif/KernelProofs/PackComplete.lean`) | A2 (canonical value) | the kernel packers return `Ok`, with the packed form of the value, on a canonical, well-formed value of depth at most 256 whose bytes fit in a segment; the three `_in` theorems need `st.length + len ≤ Usize.max`. The conversion of `Value`, `Request` and `Entity` into the kernel's input is main-crate code: tested |

`Session::evaluate` does not exist. `evaluate` exists on `UncheckedPolicySet` and
`UncheckedSession` (behind `internals`), and no theorem names it. `AuthzError::Vm(Fault)` is
possible only on the unchecked path; on the checked path the theorems allow `OutOfMemory` only.
`VmFailure::OutOfFuel` comes only from the kernel's fuel-bounded `run_prog`, which no entry point of the table calls.
The kernel's checks of a store and of a request answer yes or no (`check_entities_iff`, `check_request_iff`), so
`SchemaError::Entities` and `SchemaError::Request` do not name the entity or the field that fails.
In an experimental API, not covered are: the sliced decision kind with `Memoized`, `MultiSession`,
`reload`, and `evaluate`.

### cedarc (`cedarc`, `spec/Cli/Cedarc.lean`)

| entry point | theorem | assumptions | status |
|---|---|---|---|
| `cedarc --full`, `--decision` | `rust_cedarc_artifact`; `authorization_correct_t`, `decision_correct_t` through `compileArtifactH`; `isAuthorizedP_linksDigest`, `decideP_linksDigest`: `isAuthorizedP` and `decideP` do not read the links digest of the compiled set | A7 | proved after the conversion of the inputs. We do not prove that `compileArtifactH` is total, or that the kernel returns bytes where it does. The lemmas for functions below it have three forms. The clone functions return `ok` with no hypothesis on their arguments (`clone_*_total`; `clone_loop_total` takes two hypotheses: the element clone returns each element unchanged (`hg`), and the loop satisfies its unfolding equation (`hL`)). The byte writers of the artifact (`encode_program_total`, `encode_instr_total`, `encode_policies_total`), the arena and program translation (`seed_lits_total`, `to_packed_prog_total`) and the section functions (`enc_names_total`, `enc_sigs_total`, `append_sections_total`) return `ok` when their Lean counterparts return, under the bounds of §3. `prefix_counts_spec`, `drop_nop_jumps_spec`, `sort_tbl_spec` and `canon_tbl_spec` conclude only that the kernel function returns `ok`, under a bound on a length or on `UidKeysOk`, and do not mention a Lean result |
| `cedarc --full`, `--decision`, the fixed sequence of optimization passes | the Lean sequences equal their `Step` lists (`fullPolicySteps_run`, `decisionPolicySteps_run`, `decisionItemSteps_run`), and each keeps `PolicySim` or `ItemsSim` (`fullPolicySteps_sim`, `decisionPolicySteps_sim`, `decisionItemSteps_sim`, `policiesAll_inv`, `decisionCode_ok`); the Rust steps refine them (`dedup_conj_refines`, `norm_step_refines`, `drop_dominated_refines`, `full_policy_rel`, `decision_policy_rel`, `decision_items_rel`, `full_code_rel_steps`, `decision_code_rel_steps`) | A7 | proved |
| `cedarc --schema` | `rust_cedarc_schema`; the converse `rust_cedarc_schema_total`, with `rust_tables_of_total`, `rust_tables_of_ok_iff`, `rust_tables_of_fails` | A7 | proved. The converse holds when the bytes of the Lean functions and the number of environments of the schema fit the bounds of §3. `rust_tables_of_fails` shows that `tables_of` returns no bytes where `tablesOf` fails; it does not show that `tables_of` returns `Err` there |
| `cedarc --relink` | `rust_cedarc_relink`, `compileRelink_eq`; the converse `compile_relink_total` | A7 | proved, for an artifact with templates whose metadata has no section, when every removed id is a link of the artifact and every added link has a fresh id. The converse holds under the two size bounds of §3: if `compileRelink` returns bytes, `compile_relink_1` returns `ok (.Ok _)`, and `compile_relink_2` returns `ok (.Ok _)` with those bytes for every digest `d` that is the image under `H` of the digest input `di`. The converse does not take the conditions on removed and added ids |
| `cedarc compile --trusted-cesc` | `rust_cedarc_artifact_c`, `rust_cedarc_decompile`, `compileArtifactHC_eq`, `typePoliciesC_eq` | `.cesc` provenance | proved |
| `cedarc compile`, `cedarc schema` (`--policies`, `--schema` in Cedar text, JSON or protobuf), `cedarc::compile` | none; the theorems start after `convert.rs` and `parse_*` | none | tested (differential tests on the benchmark cases) |
| the Lean `cedarc`, `cedarx-spec`, `cedarz-spec` executables | `authorization_correct_t`, `authorization_correct`, `runSym_sound` | the protobuf reader, `Cli/Sha256.lean` and `Cli/Decode.lean` are trusted | reference executables |

### cedarz (`cedarz`)

| entry point | theorem | status |
|---|---|---|
| `PolicySet::from_bytes` | `decode_policy_set_correct` | proved |
| `PolicySet::full`, `decide` | `run_sym_full_sound`, `run_sym_decision_sound` (`cedarz/verif/CedarzProofs/Artifact.lean`) | conditional on `run_sym` returning leaves, on `InputR`, `ArenaOK` and `IndexSpec`, and, for the concrete inputs the leaves are evaluated on, on A1 and A2 (§2); the concrete inputs have no packed counterpart from which to prove A2 |
| `PInput` builders | assumed (`InputR`, `ArenaOK`) | not proved; built by `cedarz/src/input.rs` |
| `PInput::set_schema` | `schema_side`, not composed into `run_sym_*_sound` | the schema id of the `.cesc` is compared with the artifact's (`SchemaSetError::SchemaMismatch`); the comparison is tested, not proved (G22) |
| `leaf_decision`, `run_decision`, `eval`, `pretty` | none | not proved |

### Hypotheses of the completeness and totality theorems

The completeness and totality theorems of this section take the following hypotheses in addition to
A1 to A7. The theorems `first_items_spec`,
`search_spec`, `closure_complete`, `key_index_spec`, `build_index_complete`,
`build_index_complete_sized`, `decode_program_complete` and `decode_policy_set_complete` take
`System.Platform.numBits = 64` (A4), since the code adds and pushes in `usize`. The totality theorems of `cedarc` and `val_both_complete`
state their size bounds against `Usize.max` instead.

| theorems | hypotheses | reason |
|---|---|---|
| `verify_accepts` | the Rust instructions pair with the compiler's instructions (`OpRel`), and there are fewer than `NO_HEIGHT` = `2^32 - 1` of them | `prog::verify` rejects a program of `2^32 - 1` instructions or more with `Size` |
| `decisionCode_assembled`, `fullCode_assembled`, `decisionCodeOf_assembled`, `fullCodeOf_assembled` | `CodeAr`: every call of an extension function that is not dead has as many arguments as its opcode pops (at least one for `isInRange`) | `compileAtL` emits the call whatever the number of arguments, and a call with the wrong number changes the stack height. We prove that the typing pass establishes `CodeAr` (`typeOfCall_arity`), and `decisionProg_heights`, `fullProg_heights`, `templateBlock_heights`, `templateDecisionBlock_heights`, `forbidsProg_heights` take the success of `typePolicies` (or of `mergedIn` for a template block) in its place |
| `decode_program_complete` | A4; the encoded program is `encodeProgram` of a compiled program `c`; every literal instruction of `c` names a literal of its kind (`LitKind`); `c` has consistent heights (`Closed`, `Hw`); the sorted-table condition for each `jmpact` of `c`, which is assumed only when the literal bytes number at most `2^30`; the input has at most `2^30` bytes | the kernel returns `LitsTooLarge` when the arena exceeds `SEG_MAX` = `2^30`. A bound on the input bounds the arena, gives the `usize` room of the loops and implies the bound of fewer than `NO_HEIGHT` instructions that `verify_accepts` takes |
| `decode_policy_set_complete` | A4; the input `v` holds the bytes of `compileArtifact ps schema kind md`; the section ids of `md` are strictly increasing (`Incr 0 md.sections`); `v` has at most `2^30` bytes | `encodePolicySet` does not check the order of the section ids and the decoder rejects a section that is not above the last. The literal and height conditions of `decode_program_complete` are proved for the programs of `compileArtifact` (`sortOK_of_assembled`, `pathOK_heights`) and are not hypotheses. The theorem covers an artifact without templates |
| `rd_chain_complete` | the chain of attribute names is not empty | `rd_chain` returns `EmptyChain` on zero attributes. The instruction theorems do not take it, since `hasAttrs` has at least one name |
| `val_both_complete`, `value_complete`, `set_value_complete`, `record_value_complete`, `map_entry_complete` | `4 * b.length + 2 ≤ Usize.max` (`2 * b.length + 2` for the layers that do not call `literal`); `s ≤ e ≤ b.length`; the Lean model of the fragment returns `some`; depth at most 128 | `Vec::push` and `extend_from_slice` fail at `Usize.max` in the Aeneas model. `load_entities` rejects an input of `2^32` bytes or more, and `4 * 2^32 + 2 < 2^64` on a 64-bit platform. The model has no hypothesis on the content of a message |
| `uid_key_complete`, `name_into_complete`, `uid_parts_complete` | `key.length + 4 * (e - s) + 2^33 ≤ Usize.max` for the first, `out.length + 2 * (e - s) ≤ Usize.max` for the other two; `s ≤ e ≤ b.length` | an escaped name takes at most twice its bytes. The key buffer of the loader stays below `2^32` bytes by the `TooLarge` checks of `entity` |
| `build_index_complete` | A4; `KRel fe es ds addrs us`; `us.Nodup`; `ValidOff fe.buf fe.off (fe.off.length - 1)`; `fe.pst.length = fe.attrs.length + 1`; `fe.tags.length = fe.attrs.length` | `KRel` does not exclude two entities with one key, which are the rejection `DuplicateEntity`. `KRel` constrains the offsets of the items that are keys of entities or parents and not those of other items, which are the rejection `ShortKey` or `Invalid`. `KRel` reads `pst` and `tags` through `getD`, and `check_parents` and `check_ents` reject other lengths. The conclusion is `Ok ix` or `Err TooLarge` with the item count at least `2^32 - 2`, or the buffer over `2^32 - 1` bytes, or `¬ ClosureFits fe` |
| `build_index_complete_sized` | the hypotheses of `build_index_complete`; `es.Transitive`; `fe.off.length - 1 < 2^32 - 2`; `fe.buf.length ≤ 2^32 - 1`; the entities have at most `2^32 - 1` ancestors in all (`hsum`) | these are the three sources of `TooLarge`. With them `build_index` returns `ok (.Ok ix)` |
| `key_index_spec` | A4; `KeysOK ks`; `ent.length = rep.length`; `tags.length = attrs.length`; every entry of `rep` is below `ni ks`; `rep.length < 2^32 - 1`; `attrs.length < 2^32` | the theorem states that `key_index` returns an index that satisfies `KIOut`, or `TooLarge`, and `TooLarge` only if the key size exceeds `2^32 - 1`. The length bounds keep the `u32` and `usize` additions of the kernel in range |
| `check_complete` | `IxOK ix` | `SortedIndex.check` returns true on an index that satisfies `IxOK` |
| `check_ents_complete` | `IxOK ix`; `ent.length = N ix`; `tags.length = attrs.length`; `attrs.length + 1 < 2^32`; for each `j < N ix`, `EntRow ix ent ks attrs tags j` | `EntRow` is the predicate that one row of the entity table passes the test of `check_ents`; the theorem states that `check_ents` returns true when every row satisfies it. `build_index_complete` discharges these hypotheses from the construction of the index |
| `check_parents_complete` | `IxOK ix`; `pst.length = ne + 1`; `ne + 1 < 2^32`; every `item_id` entry is below `N ix`; for each `k < ne` and each `t` in the range of `pst` for `k`, `ParRowC ix ks item_id (item_id k) t` | `ParRowC` is `ParRow` together with the condition that the key of item `t` lies inside the key buffer; the theorem states that `check_parents` returns true when every parent row satisfies it. `build_index_complete` discharges these hypotheses from the construction of the index |
| `scan_lits_complete`, `decode_instr_complete` | `scan_lits_complete`: A4; the literal bytes are the concatenation of `litBytes` of the literals, and there are at most `2^30` of them. `decode_instr_complete`: A4; `MkRecHyp`; `RefOk`, `TagOk` and `JmpOK` for the instruction; `lits.length + (b'.size - b.size) ≤ Usize.max`; `lits.length + v.length * (5 + v.length) ≤ Usize.max` | these are the readers that `decode_program_complete` composes. the hypotheses on `MkRecHyp`, `RefOk`, `TagOk`, `JmpOK` and the two room bounds are discharged inside the proof of `decode_program_complete`, so the composed theorem does not take them |
| `compile_relink_total` | `b.size ≤ Usize.max` for the bytes `b` of `compileRelink`; `hdisz`: the digest input `di` that `relinkStage1` builds has `di.size ≤ Usize.max` | a `Vec<u8>` has length at most `usize::MAX`. The digest input repeats the id of a template once per row that uses it, so `b.size` does not bound it. We do not prove that `hdisz` follows from the first bound. The theorem has no hypothesis on the old rows, the added rows or the sizes of the action keys of the schema (`new_rows_tot'`, `decodeSchema_acts_bound`) |
| the totality theorems of `compileArtifactH` below it (`clone_loop_total`, `encode_program_total`, `encode_instr_total`, `encode_policies_total`) | for `clone_loop_total`: the element clone returns each element unchanged (`hg`), and the loop satisfies its unfolding equation (`hL`); for the others: the Lean writer returns bytes `y` with `y.size ≤ Usize.max`; the sum of the lengths of two vectors that a function appends is at most `Usize.max` (`append_sections_total`); each escaped name fits in a `Vec` (`enc_names_total`, `enc_sigs_total`, `to_packed_prog_total`); `(seedLits lits).1.data.size ≤ Usize.max` (`seed_lits_total`, `to_packed_prog_total`); `instrs.length < Usize.max` (`prefix_counts_spec`, `drop_nop_jumps_spec`); `UidKeysOk lits`, the key of every uid literal fits in a `Vec` (`sort_tbl_spec`, `canon_tbl_spec`) | the Lean writers return a `ByteArray` of any length. The bound on `instrs.length` is not a consequence of the output size, since `drop_nop_jumps` removes instructions from the output. We do not prove `UidKeysOk` from the arena bound |
| `decimal_parse_complete`, `ip_complete`, `datetime_parse_complete`, `duration_parse_complete`, `*_total`, `ext_complete` | `o ≤ q ≤ b.length` | the `requires` clauses of the kernel parsers: `&b[o..q]` fails outside the range. There is no hypothesis on the string |
| `item_cmp_total_preorder`, `item_cmp_check`, `item_hash_spec`, `first_items_spec`, `dedup_spec` | `KeysOK`: the items lie inside the buffer, have at least 8 bytes, and their fingerprints are stored. `item_cmp_check` also takes an index that satisfies `IxOK`. `dedup_spec` also takes the first-occurrence table of `first_items` (`IsFirst`) and `ne ≤ ni` | `flat_keys_complete` produces `KeysOK`, so it is not a hypothesis on the input |
| `dedup_spec` | the keys of the entities are pairwise distinct (`hdist`) | two entities with one key are the rejection `DuplicateEntity` |
| `flat_keys_complete` | the offsets are valid (`ValidOff`) and strictly fewer than `2^32 - 2` in number, and the buffer has at most `2^32 - 1` bytes | the `u32` fields of the index |
| `closure_complete` | `ent.length < 2^32 - 1` and `ne + 1 < 2^32` | these hold when `flat_keys` succeeds. The conclusion is `Err TooLarge` or `Ok`, and `Err TooLarge` only if some state of the loop holds more than `u32::MAX` ancestor ids (`CBig`), the limit `build_index.rs` documents. `build_index_complete_sized` states a bound on the ancestors under which it does not happen |
| `rust_cedarc_schema_total` | the artifact bytes `b` satisfy `b.size ≤ Usize.max`, and `s'.environments.length ≤ Usize.max` for the Lean schema `s'` | a `Vec<u8>` has length at most `usize::MAX`, and a Lean `ByteArray` has no bound. The bounds on the intermediate vectors follow from the first. `schema_wf` builds the list of environments in a `Vec`, and its length is not in the output bytes |
| `rust_tables_of_total` | `t'.size ≤ Usize.max` for the bytes `t'` of `tablesOf` | the same |

## 4. Known gaps

We say that a gap has size **S** if a failure cannot change a decision, or the input is rejected
before use; size **M** if it can change a decision or the compiled bytes, in a small component that
is tested; and size **L** if it can change a decision and the component is large and only tested.

### On the caller's side

| # | gap | size | detail |
|---|---|---|---|
| G11 | Conformance (A1) is an assumption of the unchecked path; the checked path replaces it by the kernel checks, which accept exactly the conforming canonical inputs. Canonical inputs (A2) are an assumption of the unchecked theorems only; the checked path proves them from `PW`. Closed, well-formed ancestor sets (A3) are an assumption of both paths of cedarx | M | `docs/DESIGN.md` §3.1, §4.2 |
| G13 | `.cepa` integrity (§2) | M | `docs/BYTECODE_DESIGN.md` §4.3 |
| G14 | `.cesc` provenance (§2) | M | `docs/DESIGN.md` §4.1 |
| G19 | Validator scope for templates and links (§2) | M | `docs/DESIGN.md` §9.3 |

### Trusted code and tools

| # | gap | size | detail |
|---|---|---|---|
| G1 | The Cedar spec is pinned at commit `b182068fb59ab06789b565e177156b7abceeafce` of cedar-spec's `main` (`spec/lakefile.lean`), which is ahead of `release/4.15.x`, the branch that matches cedar-policy 4.15. This is temporary: the spec will be pinned to a release branch of cedar-spec and the Rust crates to the matching cedar-policy release. Between `release/4.15.x` and the pin, the definitions this repository uses differ in `Error`, which gains `cstError` (never raised by `evaluate`: `evaluate_error_isAst`), and in the protobuf schema decoder (`CedarProto/Schema.lean`, `CedarProto/Type.lean`), which the Lean `cedarc` reads its input with. That cedar-policy `=4.15.0` agrees with the pinned spec rests on tests | S | `docs/DESIGN.md` §2 |
| G2 | Charon and Aeneas (revision `2e3d4488`) and the Aeneas library models | M | `docs/DESIGN.md` §3.5 |
| G3 | Hand-written library models: 3 in cedarx (`FunsExternal.lean`), 3 in cedarz, 5 in cedarc (`TypesExternal.lean`, `FunsExternal.lean`; `Rc T := T`) | S | `docs/DESIGN.md` §3.5, `docs/CEDARC_RUST.md` §3 |
| G4 | Verus, Z3 4.16.0, the vstd specs, the `proof!` erasure macros | M | `docs/DESIGN.md` §3.5 |
| G5 | Five `cfg(not(verus_keep_ghost))` items exist only in the cargo build, and Verus does not check them: `Display` for `VmFailure` and `CedarError`, `Error` for `CedarError`, `Program::ops` and `Program::max_stack` (`cedarx/kernel/src/prog.rs`, `exec.rs`), and `Default` for `Memo` (`turbo/memo.rs`) | S | none |
| G9 | The main crate `cedarx/src` (9009 lines) is not translated. The theorems take its work as hypotheses (A5) | L | `docs/DESIGN.md` §3.5 |
| G10 | 11 `unwrap`, `expect`, `panic!` or `unreachable!` sites remain in non-test code of `cedarx/src`, `cedarc/src`, `cedarz/src` and `cedar-common`: slice indexing of the artifact tables (`sections_end`, `link_uid`, `link_uid_utf8`), of store keys (`key_display`, `ancestors`), two in `canonical` (for tests), two in `disasm` (behind the feature `internals`), `PackError::Unsorted` (`arena.rs`) and `At::child` (`cedarz/src/tpe.rs`). Their arguments for unreachability are the decoder's layout and the callers' order, not mechanized. Plain slice indexing (`d[o]`) in the same crates also panics out of range and is not counted. `tests/malformed_entities.rs` runs 2000 seeded mutations and every truncation of three valid files through `UncheckedStore::from_json` and `from_protobuf`; neither panics | S | none |
| G15 | SHA-256: `Cli/Sha256.lean` (tested on the FIPS vectors) and the `sha2` crate. A collision would accept a mismatched pair | S | `docs/DESIGN.md` §3.5 |
| G16 | `cedarc` main crate: protobuf decode, conversion (`convert.rs`, `input.rs`), metadata, limits check. Differential tests on 55 cases (`EXPECTED_BENCH_CASES`) | M | `docs/DESIGN.md` §3.5 |
| G17 | `CedarxProto` restates cedar-spec's `CedarProto`; agreement is checked by `cedarx-proto-check` on fixtures | M | `docs/DESIGN.md` §3.5 |
| G20 | The `turbo` and `turbo-memo` features (off by default) are verified by Verus and not in Lean | M when on | `docs/BYTECODE_DESIGN.md` §7.6, `cedarx/README.md` |
| G21 | Experimental APIs (`SlicedPolicySet`, `*_with_entities`, `MultiPolicySet`): the main-crate facts are theorem arguments | M | `docs/DESIGN.md` §3.5 |
| G22 | `cedarz`: `InputR` and `ArenaOK` come from the unverified `input.rs` (507 lines); `IndexSpec` for `FastIndex` rests on an argument with three unmechanized facts; leaves are read by the unverified `eval.rs` and `leaf_decision`; the full program ends at statuses, not at the decision; the theorem is partial; `set_schema` compares schema ids, tested and not proved | L for cedarz | `docs/symbolic-vm-design.md` §12.3, §12.5, `cedarz/README.md` |
| G23 | The artifact reader `Cli/Decode.lean` and the Lean `cedarc` protobuf decode are trusted. They belong to reference executables | S | `docs/DESIGN.md` §3.5 |

### Not proved, and fail-closed

| # | gap | size | detail |
|---|---|---|---|
| G7 | Aeneas `partial_fixpoint`: 8 + 189 + 62 + 541 = 800 definitions in the four `Funs.lean` files. The cedarx VM theorems are total. The theorems of cedarc, cedarz, and the loader and check theorems are partial: "if it returns `ok`". Termination rests on Verus, except for the functions that a theorem of §3 concludes return `ok`: the four extension parsers, `prog::verify` on the compiler's output, `decode_policy_set` on the bytes of `compileArtifact` and the functions of `build_index` (G12 (1), (3)), the value layer of the protobuf loader (G12 (2)), `compile_relink_1` and `compile_relink_2`, the functions of `compileArtifactH` named in §3, and `tables_of`, `compile_schema_artifact` and the byte reader `read.rs` of the cedarc kernel | S for safety, M for availability | `docs/CEDARC_RUST.md` §5 |
| G8 | `OutOfMemory` is allowed by every theorem | S, fail-closed | `docs/DESIGN.md` §3.1 |
| G12 | For three components, we prove completeness only for part of the valid inputs or under hypotheses, so a failure can reject a valid input. We do not prove: completeness of `decode_policy_set` for artifacts with templates; completeness of the entity layer of the protobuf loader; and that `build_index` returns `TooLarge` exactly when a limit is exceeded. We say that a component is complete for an input class if the theorem states that it returns `Ok` on every input of the class. (1) `decode_policy_set`. We prove that it is complete for the bytes of `compileArtifact`, that is, for an artifact of static policies without templates and for each kind (`decode_policy_set_complete`), under the hypotheses of §3. The proof composes the readers of the header, the sections, the policy table, the kind byte, the programs (`decode_program_complete`, with `decode_instr_complete`, `scan_lits_complete`, `rd_table_complete`) and the call of `verify` (`verify_accepts`). The conditions `CodeAr` and the sorted `jmpact` tables hold for the compiler's output, and we prove it (`typeOfCall_arity`, `decisionProg_heights`, `fullProg_heights`, `sortOK_of_assembled`). We do not prove that `decode_policy_set` returns `Ok` on the bytes of `compileArtifactH` for an artifact with templates: the readers of the templates, rows, forbids and links sections (`rd_templates`, `rd_rows`, `rd_forbids`, `rd_links`) are not covered. We do not prove it for bytes that the encoder does not write. We do not prove it for an artifact over `2^30` bytes. (2) The protobuf loader. We prove that its four extension-string parsers return a value wherever Cedar's parser does (`ext_complete`). We describe in Lean the fragment that the value layer of `proto.rs` decodes: a message with each singular field at most once, the wire types 0, 1, 2 and 5, lengths below `2^31` and inside the message, valid UTF-8, a boolean 0 or 1, an expression that is a literal or a call of one of the five extension functions whose argument parses, a set or a record whose keys differ as bytes, and nesting below 128. We prove that, whenever the model accepts a range of bytes, the kernel functions `value`, `set_value`, `record_value` and `map_entry` return `Ok` (`val_both_complete`, with the readers below them: `varint_complete`, `tag_complete`, `len_complete`, `sub_complete`, `string_complete`, `skip_complete`, `name_into_complete`, `uid_key_complete`, `literal_complete`, `lit_str_complete`, `ext_fn_complete`, `ext_both_complete`, `insert_field_complete`). The model does not track the decoded values. We do not prove that `entity_loop`, `entities` and `load_entities` return `Ok` on any input. The two calls of `pack_record_in` at the end of `entity_loop` return `Err` when the packed record is deeper than `MAX_DEPTH` (256) or longer than `SEG_MAX`, and the model does not bound either. We do not prove that `load_entities` accepts every entity file that Cedar's decoder accepts. That statement is false: `proto.rs` rejects by design a singular field that appears twice, the wire types 3, 4, 6 and 7, a length of `2^31` or more and nesting beyond 128, among other inputs. (3) `build_index`. We prove that `item_cmp` is 1 exactly on equal key bytes (`item_cmp_eq_one`) and is a total preorder that agrees with `SortedIndex.check` (`item_cmp_total_preorder`, `item_cmp_check`); that `item_hash` depends only on the key bytes (`item_hash_spec`, `item_hash_eq`); the invariant of the linear probing of `first_items` (`first_items_spec`); that `merge_sort` and `sort_run` return sorted permutations (`merge_sort_spec_key`, `merge_sort_spec_num`, `sort_run_spec`); the id and entity bijection of `dedup` (`dedup_spec`); that `closure` returns the whole ancestor set or `TooLarge` (`search_spec`, `closure_complete`); that `flat_keys` accepts valid offsets (`flat_keys_complete`); the specification of `key_index` (`key_index_spec`); that `SortedIndex.check`, `check_ents`, `check_ids` and `check_parents` return true on the index built (`check_complete`, `check_ents_complete`, `check_ids_complete`, `check_parents_complete`); and the composition: `build_index` returns an index, or `TooLarge`, and `TooLarge` only if the item count, the buffer or the number of ancestor ids is over its `u32` limit (`build_index_complete`, `ixOK_of_parts`). `build_index_complete_sized` states the limits on `KRel` entities with `es.Transitive`: if the buffer has at most `2^32 - 1` bytes, there are fewer than `2^32 - 2` items and the entities have at most `2^32 - 1` ancestors in all, then `build_index` returns an index. We do not prove that `build_index` returns `TooLarge` when one of the limits is exceeded. We do not prove that the loader produces a `KEntities` that satisfies `ValidOff`, and the length equalities of `pst` and `tags`; these are hypotheses of `build_index_complete`. Proved elsewhere: `decode_schema_complete`, `decode_schema_enc_complete` and the packers (`pack_value_complete`, `pack_record_complete`, `pack_str_complete`, `pack_uid_complete`, `pack_value_in_complete`, `pack_set_in_complete`, `pack_record_in_complete`), within the limits in `docs/DESIGN.md` §3.5. The hypotheses are in §3 | S | `docs/DESIGN.md` §3.5, §4 |
| G24 | Two `partial def`s that are not theorem statements: `spec/Cli/CedarcDump.lean` and `spec/Tests/NormalizeTyped.lean` | S | none |

## 5. What a rejected input means

The loaders reject an artifact or store they cannot decode or verify, and they do not turn a
rejection into a decision. `AuthzError::Invalid` means the request does not conform to the
compiled schema. `SchemaError` from a store loader means the store does not pass the checks of the
compiled schema; it names no entity. A rejection of an input that is valid (the completeness gap of G12) is a loss of availability, not of safety.

## 6. Re-checking

```console
$ scripts/verify_all.sh                 # every proof and test check, in order
$ cd spec && lake build                 # the axiom guards are part of this build
$ cd cedarx && kernel/verus/verify.sh   # also cedarz, cedarc and cedar-common
$ scripts/check_guarantees.sh           # every name above exists; every theorem has an axiom guard
```

`docs/DESIGN.md` §3.6 lists each check and its result.
