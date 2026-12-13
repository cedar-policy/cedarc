# cedarz

cedarz, the symbolic VM: it runs the artifacts of `cedarc` that cedarx runs,
except those with templates (`PolicySet::from_bytes` rejects them with
`ArtifactLoadError::Templates`), on a partial input, where any part of the request or of the entity store may
be unknown, and ends with leaves: a guard and an outcome, terms over the
unknowns. `../docs/symbolic-vm-design.md` is the design; §12 is the
verification.

What is proved (`CedarzProofs.run_sym_full_sound`, `run_sym_decision_sound`),
for an artifact without templates: if `run_sym` returns leaves, then on every concrete request and entities that
conform to the schema, are canonical and are consistent with the partial input,
some leaf's guard holds and every leaf whose guard holds gives the policies'
statuses (full program) or Cedar's decision (decision program). The partial
input built by `src/input.rs` (`InputR`, `ArenaOK`) and `IndexSpec` for
`FastIndex` are assumed (§12.3). The concrete request and entities are assumed to
conform and to be canonical; unlike the theorems of cedarx, these do not assume that the
entities are closed. Users read leaves through `leaf_decision`, `run_decision`, `eval.rs` and
`pretty`, which are not verified, and the full program ends at the policies' statuses and not at the
determining and erroring lists. §12.5 lists the gaps, and `../GUARANTEES.md` (G22) puts them with the
others.

- `kernel/` (`cedarz_kernel`): the VM, the Rust counterpart of the Lean VM
  `../spec/CedarzSpec/Exec` (`runSym`), with the same functions and cases. It is
  written in the Rust subset of the cedarx kernel and is generic over
  `index::Index`, a multimap from hashes to ids, with two instances:
  `SimpleIndex` (an association list, the one the Lean proofs check) and
  `FastIndex` (a `HashMap`, the one the API runs).
  - `src/term.rs`: operators (`SOp`), nodes (`Node`), the arena (`intern`),
    hashing.
  - `src/reduce.rs`: the reducer: the builders (`mk_and`, `mk_or`, …) and
    their rules, guards (`facts_and`), rewriting under facts (`norm`).
  - `src/fold.rs`: an operator on literal cells, with the kernel's code.
  - `src/input.rs`: the partial store and request, and the reads of a UID.
  - `src/vm.rs`: the machine (`run_sym`): steps, forks, error branches,
    merging, the worklist.
  - `verus/verify.sh`: Verus on the crate (no panic, no overflow, termination,
    the two instances against the spec of `Index`).
  - `scripts/check.sh` (in `kernel/`): the checks of `../docs/symbolic-vm-design.md` §12.3.
- `verif/`: the Lean side. `scripts/extract.sh` translates the kernel with
  Charon and Aeneas into `CedarzKernel/`; `CedarzProofs/` has the proofs.
- `tests/`: the catalog (`catalog.rs`), the differential test against cedarx
  (`differential.rs`) and the schema reads (`schema_facts.rs`), with what
  they share in `tests/common/mod.rs`.
- `src/`: building partial inputs (`input.rs`), converting TPE's partial
  inputs (`tpe.rs`, feature `cedar`), reading cells (`term.rs`), terms as
  Cedar-like text (`pretty.rs`), evaluating terms on a concrete input
  (`eval.rs`), and the API (`lib.rs`).
  It has no run loop of its own.

## Use

```rust
// an artifact of `cedarc --decision`; `PolicySet` (`kind::FullProgram`) loads one of `--full`
let set = cedarz::PolicySet::<cedarx::kind::DecisionProgram>::from_bytes(&std::fs::read("decision.cepa")?)?;
let (mut input, _) = cedarz::PInput::<cedarz::FastIndex>::concrete(&entities, &request)?;
let context = input.hole();
input.request_mut().context = context;               // the context unknown
input.set_schema(&set, &std::fs::read("schema.cesc")?)?;   // optional: `cedarc --schema`
let run = set.decide(&input);                        // set.full(&input) on a full set
for leaf in run.leaves.as_ref().unwrap() {
    println!("{} => {:?}", set.guard_text(&run, &input, leaf), cedarz::leaf_decision(&run, leaf));
}
println!("decided: {:?}", cedarz::run_decision(&run));   // the same known decision in every leaf
```

With the compiled schema's tables (`set_schema`), the VM answers what holds of
every entity of a type where the store does not: required and undeclared
attributes, tags, allowed ancestor types (`../docs/symbolic-vm-design.md` §2.1). The runs are
then sound for the concrete stores that pass the checks of that compiled
schema (`cedarx::CompiledSchema`). The `.cesc` has to be the one of the artifact's
schema: `set_schema` compares the schema id in the header of the `.cesc` with the one in the header of
the artifact and returns `SchemaSetError::SchemaMismatch` when they differ. The comparison is tested
(`tests/schema_facts.rs`), not proved. The builders of `PInput` are public, its fields are read through
accessors (`segment`, `terms`, `store`, `request`, `holes`), and the example above is the shortest
sequence of calls; no theorem says which sequences produce an input that meets `InputR`. Unknowns print
as `?0`, `?1`, in the order they were made; `cedarz::pretty::Pretty` takes names for them.

## Test and verify

```console
$ cargo test --release --features cedar            # compiles with the cedarc library, through ../cedarx-integration
$ cargo run --release --features cedar --example partial
$ cargo run --release --features cedar --example tpe   # cedarz against TPE
$ VERUS_Z3_PATH=... kernel/verus/verify.sh         # Verus, see `../docs/symbolic-vm-design.md` §12.2 (default: the `z3` on PATH)
$ kernel/scripts/check.sh
$ verif/scripts/extract.sh && (cd verif && lake build)   # Aeneas from $AENEAS_DIR
$ ../scripts/verify_all.sh                         # all the checks of the repository, in order
```

`verif` builds with the packages of `../cedarx/verif/.lake` (Mathlib, Aeneas's library, Cedar's spec),
so `../cedarx/verif` has to be built first; `../README.md`, "Build and test", says what to delete if
Lake reports an incompatible `.olean` header.

`tests/differential.rs` runs the fixtures of `cedarx-integration/tests/differential.rs`
(a fixture with templates, such as `tax_preparer`, is checked to be
rejected with `ArtifactLoadError::Templates` and skipped):
on the concrete input, one leaf with cedarx's result slots; on random partial
inputs made from it (`CEDARZ_TRIALS`, `CEDARZ_P`), the invariant of
`../docs/symbolic-vm-design.md` §10 evaluated on the concrete input; and every run on both indexes, with the
same leaves. `examples/partial.rs` times fixed partial inputs on the six
fixtures of the Lean benchmark. `examples/tpe.rs` runs TPE and cedarz on the
same TPE inputs and compares decisions and times
(`../docs/symbolic-vm-design.md` §15.3).

`tests/schema_facts.rs` checks the reads the schema's tables answer, on a
schema with two principal types so that `cedarc` cannot decide them from the
types: each concrete principal as a UID of unknown eid, and unlisted in an
open store, against cedarx.

`tests/catalog.rs` runs the example catalog `catalog/`: one schema, one policy
set, one concrete store, and cases, each an explicit partial request and
partial entities in the JSON format of cedar-policy/cedar#2581, with
extensions (`catalog/README.md`). The leaves of both programs are written as
Cedar-like text (`cedarz::pretty`) to a report that must equal
`catalog/expected.txt`; `CEDARZ_BLESS=1` rewrites it. Each case is checked
against a concrete input it is consistent with, as in the differential test.
