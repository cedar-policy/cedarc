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

`scripts/verify_all.sh` runs every check. We check the axioms of the top-level theorems on
every Lean build (the `Axioms.lean` files): they use `propext`, `Classical.choice` and
`Quot.sound` only. The Lean packages contain no `sorry`, `admit`, `native_decide`, `bv_decide` or
`axiom` (`scripts/check_no_sorry.sh`), and the four Rust kernels (`cedar-common-kernel`, which
holds the shared parsers, `cedarx-kernel`, `cedarz-kernel` and `cedarc-kernel`) no `external_body`,
`assume_specification` or `assume`.

## 2. Assumptions the caller has to meet

We assume the following. We define each assumption here once, and the tables below refer to it
by number.

- **A1, conformance.** We assume that the request and the entities *conform* to the schema the
  policies were compiled for: they are an instance of one request environment of the schema
  ([`docs/DESIGN.md` Definition 9](docs/DESIGN.md#def-conform)). The checked path (`PolicySet`, `Store`,
  `Session`) replaces this assumption by the kernel's `check_request` and `check_entities` on the
  decoded compiled schema. On canonical inputs (A2) these accept exactly what Cedar's
  `validateRequest` and `entitiesMatchEnvironment` accept (`check_request_iff`,
  `check_entities_iff`, with `checkRequest_iff` and `checkEntities_iff` of
  `spec/CedarcSpec/Thm/SchemaCheck.lean`). The unchecked types behind `internals` take A1 as a
  hypothesis.
- **A2, canonical inputs.** We assume that the sets and maps of the context, the attributes, the tags and the
  entity map are sorted and duplicate-free (`InputsCanonical`,
  `spec/CedarcSpec/Thm/Compiler/EraseOps.lean`;
  [`docs/DESIGN.md` Definition 10](docs/DESIGN.md#def-canonical)). The checks of the compiled schema do not
  establish it. The packers rebuild sets and records sorted and deduplicated; we do not prove
  that this discharges A2 for `cedarx::Value`.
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
  `cedarc-kernel` returns bytes, they are the Lean compiler's. We do not prove that `cedarc-kernel`
  returns bytes on every set the Lean compiler accepts.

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
| `PolicySet::from_bytes`, `from_vec`, `from_bytes_with`, `from_vec_with` | first conjunct of `end_to_end`; `LoadProg`, `Fuse.loadProg_correct` | A5 | proved |
| `PolicySet::reload`, `reload_with` | same code path as the loaders | A5 | tested |
| `Store::new`, `Store::from_protobuf` | `end_to_end_checked`, `end_to_end_proto_checked` (+ `_decision`, `_t`) | A2, A3, A5 | proved |
| `Store::from_cedar` (feature `cedar`) | the checks of `Store::new`: `end_to_end_checked`. The conversion from cedar-policy's `Entities`: none | A2, A3 | conversion tested |
| `Store::from_json` | the checks: `end_to_end_checked`. The JSON parser: none | A2, A3 | JSON parsing tested |
| `Session::is_authorized`, `Session::decide` | `end_to_end_checked`, `end_to_end_checked_decision` (+ `_t`) | A2, A3, A5, A6 | proved |
| `PolicySet::metadata`, `policies`, `get(i)`, `templates`, `links`, `Response::determining_ids`, `erroring_ids` | ids are `kps.ids` of `decode_policy_set_correct` | A5 | tested |
| `MultiPolicySet`, `MultiSession` | `end_to_end_many`, `end_to_end_many_union`, `end_to_end_many_checked` | one schema for every part | proved; full programs only |
| `*_with_entities` (entity overlay, feature `overlay`) | `end_to_end_overlay_checked` (+ `_decision`, `_proto`), `overlay_agrees_with_rebuild` | A5 (`MainCrateOverlay`) | experimental |
| `SlicedPolicySet`, `SlicedSession` (feature `slicing`) | `end_to_end_sliced`, `_checked`, `_t`, `slice_matches_sound`, `slice_matches_complete`, `slice_hier_matches_sound` | A5 (`MainCrateSliceRequest`) | experimental |
| `SlicedDecisionSet` (feature `slicing`) | `end_to_end_sliced_decision` | A5 | experimental |
| `IpNet::parse`, the extension parsers | `decimal_parse_rel`, `ip_rel`, `datetime_parse_rel`, `duration_parse_rel` | none | proved equal to Cedar's whenever the kernel's parser returns (§4, G18) |
| `Value`, `Request`, `Entity` packing | the kernel packers: `pack_value_complete`, `pack_record_complete`, `pack_str_complete`, `pack_uid_complete`, and `pack_value_in_complete`, `pack_set_in_complete`, `pack_record_in_complete` for values inside a field stack (`cedarx/verif/KernelProofs/PackComplete.lean`) | A2 | the kernel packers return `Ok`, with the packed form of the value, on a canonical, well-formed value of depth at most 256 whose bytes fit in a segment; the three `_in` theorems need `st.length + len ≤ Usize.max`. The conversion of `Value`, `Request` and `Entity` into the kernel's input is main-crate code: tested |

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
| `cedarc --full`, `--decision` | `rust_cedarc_artifact`; `authorization_correct_t`, `decision_correct_t` through `compileArtifactH` | A7 | proved after the conversion of the inputs |
| `cedarc --full`, `--decision`, the fixed sequence of optimization passes | the Lean sequences equal their `Step` lists (`fullPolicySteps_run`, `decisionPolicySteps_run`, `decisionItemSteps_run`), and each keeps `PolicySim` or `ItemsSim` (`fullPolicySteps_sim`, `decisionPolicySteps_sim`, `decisionItemSteps_sim`, `policiesAll_inv`, `decisionCode_ok`); the Rust steps refine them (`dedup_conj_refines`, `norm_step_refines`, `drop_dominated_refines`, `full_policy_rel`, `decision_policy_rel`, `decision_items_rel`, `full_code_rel_steps`, `decision_code_rel_steps`) | A7 | proved |
| `cedarc --schema` | `rust_cedarc_schema` | A7 | proved |
| `cedarc --relink` | `rust_cedarc_relink`, `compileRelink_eq` | A7 | proved, for an artifact with templates whose metadata has no section, when every removed id is a link of the artifact and every added link has a fresh id |
| `cedarc compile --trusted-cesc` | `rust_cedarc_artifact_c`, `rust_cedarc_decompile`, `compileArtifactHC_eq`, `typePoliciesC_eq` | `.cesc` provenance | proved |
| `cedarc compile`, `cedarc schema` (`--policies`, `--schema` in Cedar text, JSON or protobuf), `cedarc::compile` | none; the theorems start after `convert.rs` and `parse_*` | none | tested (differential tests on the benchmark cases) |
| the Lean `cedarc`, `cedarx-spec`, `cedarz-spec` executables | `authorization_correct_t`, `authorization_correct`, `runSym_sound` | the protobuf reader, `Cli/Sha256.lean` and `Cli/Decode.lean` are trusted | reference executables |

### cedarz (`cedarz`)

| entry point | theorem | status |
|---|---|---|
| `PolicySet::from_bytes` | `decode_policy_set_correct` | proved |
| `PolicySet::full`, `decide` | `run_sym_full_sound`, `run_sym_decision_sound` (`cedarz/verif/CedarzProofs/Artifact.lean`) | conditional on `run_sym` returning leaves, on `InputR`, `ArenaOK` and `IndexSpec`, and, for the concrete inputs the leaves are evaluated on, on A1 and A2 |
| `PInput` builders | assumed (`InputR`, `ArenaOK`) | not proved; built by `cedarz/src/input.rs` |
| `PInput::set_schema` | `schema_side`, not composed into `run_sym_*_sound` | the schema id of the `.cesc` is compared with the artifact's (`SchemaSetError::SchemaMismatch`); the comparison is tested, not proved (G22) |
| `leaf_decision`, `run_decision`, `eval`, `pretty` | none | not proved |

## 4. Known gaps

We say that a gap has size **S** if a failure cannot change a decision, or the input is rejected
before use; size **M** if it can change a decision or the compiled bytes, in a small component that
is tested; and size **L** if it can change a decision and the component is large and only tested.

### On the caller's side

| # | gap | size | detail |
|---|---|---|---|
| G11 | Conformance (A1) is an assumption of the unchecked path; the checked path replaces it by the kernel checks, which accept exactly the conforming canonical inputs. Canonical inputs (A2) and closed, well-formed ancestor sets (A3) are assumptions of both paths of cedarx | M | `docs/DESIGN.md` §3.1, §4.2 |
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
| G7 | Aeneas `partial_fixpoint`: 8 + 189 + 62 + 541 = 800 definitions in the four `Funs.lean` files. The cedarx VM theorems are total. The theorems of cedarc, cedarz, and the loader and check theorems are partial: "if it returns `ok`". Termination rests on Verus | S for safety, M for availability | `docs/CEDARC_RUST.md` §5 |
| G8 | `OutOfMemory` is allowed by every theorem | S, fail-closed | `docs/DESIGN.md` §3.1 |
| G12 | We do not prove completeness for three components, so a failure can reject a valid input. (1) `decode_policy_set`: it ends in `prog::verify`, which rejects a program whose stack height is negative, above `NO_HEIGHT`, or different at a join. Nothing in `CedarcSpec/Exec` states that the compiler's output has consistent heights; `Heights.lean` proves only that an accepted program is well formed. Stating the theorem with "`verify` accepts" as a hypothesis would assume the step that can fail. (2) The protobuf loader: it parses extension values with `decimal::parse`, `ip`, `datetime::parse` and `duration_parse`, each proved equal to Cedar's parser whenever it returns (G18); that they return is checked by Verus and not in Lean, so a `decimal("...")`, `ip("...")`, `datetime("...")` or `duration("...")` attribute that Cedar accepts cannot be shown in Lean to load. (3) `build_index`: it has no completeness theorem. The first missing lemma is `first_items` (`build_index.rs:243`), since the repo has no lemma that `item_cmp` equal to 1 means equal key bytes, that `item_hash` depends only on the key bytes, or an invariant of the linear probing. Also missing: a sorted-permutation lemma for `merge_sort` and `sort_run`, that `item_cmp` is a total preorder agreeing with `SortedIndex.check`, the id and entity bijection of `dedup`, and that `closure` finds the whole ancestor set. `IndexBuild.lean` proves soundness only. Proved: `decode_schema_complete`, `decode_schema_enc_complete` and the packers (`pack_value_complete`, `pack_record_complete`, `pack_str_complete`, `pack_uid_complete`, `pack_value_in_complete`, `pack_set_in_complete`, `pack_record_in_complete`), within the limits in `docs/DESIGN.md` §3.5 | S | `docs/DESIGN.md` §3.5 |
| G18 | We prove the extension parsers equal to Cedar's whenever the kernel's parser returns: if it returns `ok w`, then `w` and Cedar's result are both `none` or both the same value. That the kernel's parser returns (no panic, termination) is checked by Verus and not in Lean (G7) | S | `docs/DESIGN.md` §3.5 |
| G24 | Two `partial def`s that are not theorem statements: `spec/Cli/CedarcDump.lean` and `spec/Tests/NormalizeTyped.lean` | S | none |

## 5. What a rejected input means

The loaders reject an artifact or store they cannot decode or verify, and they do not turn a
rejection into a decision. `AuthzError::Invalid` means the request does not conform to the
compiled schema. `SchemaError` from a store loader means the store does not pass the checks of the
compiled schema; it names no entity. A rejection of an input that is valid (the completeness gap for the three components of
G12) is a loss of availability, not of safety.

## 6. Re-checking

```console
$ scripts/verify_all.sh                 # every proof and test check, in order
$ cd spec && lake build                 # the axiom guards are part of this build
$ cd cedarx && kernel/verus/verify.sh   # also cedarz, cedarc and cedar-common
$ scripts/check_guarantees.sh           # every name above exists; every theorem has an axiom guard
```

`docs/DESIGN.md` §3.6 lists each check and its result.
