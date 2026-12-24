# cedarz: the symbolic VM

`CedarzSpec` runs the packed programs of a `cedarc` compiled policy set on a partial
input, where any part of the request or the entity store may be unknown
(`../../docs/symbolic-vm-design.md`). It does not import `CedarcSpec`.

- `Exec/Term.lean` — the terms and their evaluation `Term.eval` on a concrete
  input.
- `Exec/Reduce.lean` — the reducer: the builders of the connectives and their
  rules, guards (`guardOf`), rewriting under facts (`norm`). Its lemmas are in
  `Thm/Reduce.lean`.
- `Exec/Input.lean` — the partial store (`PStore`) and request (`PRequest`).
- `Exec/VM.lean` — the symbolic step, the pc-ordered worklist and merging;
  `runSym` is the entry point.

Soundness is proved in `CedarzSpec/Thm` (`runSym_sound`), with non-vacuity
(`concrete_consistent`, `abstracts_consistent`). §10 of `../../docs/symbolic-vm-design.md` lists
what is proved and how this departs from the design (values not packed cells,
trees not an arena, no budget).

## Testing

`cedarz-spec` (`Cli/CedarzSpec.lean`) runs the symbolic VM on a `.cepa`
compiled policy set and partial inputs made from request files, and checks each run
against the verified Lean VM (`CedarxSpec`). The soundness proof makes the
agreement check redundant for runs that finish; the executable still tests the
unproved path from the `.cepa` file through the decoder and the
partial-input generator, catches runs that exhaust fuel, and measures time.

`spec/scripts/cedarz_smoke.sh [<dump-dir>]` runs four small cases and fails on a mismatch, a
fuel exhaustion or a timeout. `<dump-dir>` is a `BENCH_DUMP` directory of the
Rust bench (per case, `<case>/full.cepa`, `<case>/decision.cepa` and
`<case>/requests/*.pb`); it runs `cedarz-spec` on both compiled policy sets.
`large_context` and `large_hierarchy` are left out: their expressions are long
conjunctions, and the tree terms make a partial run time out (`../../docs/symbolic-vm-design.md`, introduction and §3); the Rust
VM, whose terms are hash-consed in an arena, runs them (§11 there).
