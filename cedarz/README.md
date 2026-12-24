# cedarz

cedarz is a symbolic VM for the compiled policy sets of `cedarc`. It runs the programs that cedarx runs on a
partial input, in which any part of the request or of the entity store may be unknown. A run ends
with leaves; each leaf is a guard and an outcome, both terms over the unknowns. Compiled policy sets with
templates are not supported: `PolicySet::from_bytes` rejects them with
`PolicySetLoadError::Templates`. The design is in `../docs/symbolic-vm-design.md`, and its
verification in §12 of that document.

**Guarantees.** The soundness theorems are `CedarzProofs.run_sym_full_sound` and
`run_sym_decision_sound`. For a compiled policy set without templates: if `run_sym` returns leaves, then on every concrete request and entities that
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

- `kernel/` (`cedarz_kernel`): the VM. It has the same functions and cases as the Lean VM
  `runSym` (`../spec/CedarzSpec/Exec`). It is written in the Rust subset of the cedarx kernel and
  is generic over `index::Index`, a multimap from hashes to ids, with two instances: `SimpleIndex`
  (an association list, the instance checked by the Lean proofs) and `FastIndex` (a `HashMap`, the
  instance used by the API).
  - `kernel/src/term.rs`: operators (`SOp`), nodes (`Node`), the arena (`intern`), hashing.
  - `kernel/src/reduce.rs`: the reducer: the builders (`mk_and`, `mk_or`, …) and their rules,
    guards (`facts_and`), rewriting under facts (`norm`).
  - `kernel/src/fold.rs`: the evaluation of an operator on literal cells, with the code of the
    cedarx kernel.
  - `kernel/src/input.rs`: the partial store and request, and the reads of a UID.
  - `kernel/src/vm.rs`: the machine (`run_sym`): steps, forks, error branches, merging, the
    worklist.
  - `verus/verify.sh`: Verus on the crate (no panic, no overflow, termination,
    the two instances against the spec of `Index`).
  - `scripts/check.sh` (in `kernel/`): the checks of `../docs/symbolic-vm-design.md` §12.3.
- `verif/`: the Lean side. `scripts/extract.sh` translates the kernel with Charon and Aeneas into
  `CedarzKernel/`, and `CedarzProofs/` holds the proofs.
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
// a compiled policy set of `cedarc --decision`; `PolicySet` (`kind::FullProgram`) loads one of `--full`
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

With the tables of the compiled schema (`set_schema`), the VM uses the facts that hold of every
entity of a type where the store leaves a table open: the required and the undeclared attributes,
the tags, and the allowed ancestor types (`../docs/symbolic-vm-design.md` §2.1). The runs are then
sound for the concrete stores that pass the checks of that compiled schema
(`cedarx::CompiledSchema`). The `.cesc` has to be the one of the schema of the compiled policy
set: `set_schema` compares the schema id in the header of the `.cesc` with the one in the header of
the compiled policy set and returns `SchemaSetError::SchemaMismatch` when they differ. The comparison is tested
(`tests/schema_facts.rs`), not proved. The builders of `PInput` are public, its fields are read through
accessors (`segment`, `terms`, `store`, `request`, `holes`), and the example above is the shortest
sequence of calls; no theorem states which sequences produce an input that meets `InputR`. Unknowns
are printed as `?0`, `?1`, in the order in which they were created; `cedarz::pretty::Pretty` takes
names for them.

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
so `../cedarx/verif` has to be built first. Section "Build and test" of `../README.md` lists what to
delete if Lake reports an incompatible `.olean` header.

`tests/differential.rs` runs the fixtures of `cedarx-integration/tests/differential.rs`. A fixture
with templates, such as `tax_preparer`, is checked to be rejected with
`PolicySetLoadError::Templates` and is skipped. On each other fixture, the test checks three things:
on the concrete input, the run has one leaf, with the result slots of cedarx; on random partial
inputs made from it (`CEDARZ_TRIALS`, `CEDARZ_P`), the invariant of
`../docs/symbolic-vm-design.md` §10 holds on the concrete input; and the runs on the two indexes have
the same leaves. `examples/partial.rs` times fixed partial inputs on the six
fixtures of the Lean benchmark. `examples/tpe.rs` runs TPE and cedarz on the
same TPE inputs and compares decisions and times
(`../docs/symbolic-vm-design.md` §15.3).

`tests/schema_facts.rs` tests the reads that the tables of the compiled schema decide, on a schema
with two principal types, so that `cedarc` cannot decide them from the types alone. Each concrete
principal is given as a UID with an unknown eid that is not listed in an open store, and the leaves
are compared with the result of cedarx.

`tests/catalog.rs` runs the example catalog `catalog/`: one schema, one policy
set, one concrete store, and cases, each an explicit partial request and
partial entities in the JSON format of cedar-policy/cedar#2581, with
extensions (`catalog/README.md`). The leaves of both programs are written as
Cedar-like text (`cedarz::pretty`) to a report that must equal
`catalog/expected.txt`; `CEDARZ_BLESS=1` rewrites it. Each case is checked
against a concrete input it is consistent with, as in the differential test.
