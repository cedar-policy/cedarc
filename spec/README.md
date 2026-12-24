# spec: cedarc-spec, cedarx-spec and cedarz-spec

The Lean side of Cedar Compiled Policies, one Lake package with four
libraries:

- `CedarxSpec` (cedarx-spec): the bytecode, its semantics, a packed stack VM
  that runs it, and the proof that the VM implements the semantics. It is the
  specification the Rust runtime (`../cedarx`) is proved against, and it runs:
  the `cedarx-spec` executable.
- `CedarcSpec` (cedarc-spec): the compiler from Cedar policy sets to that
  bytecode, a full or a decision program per set, with the proof that the
  programs, run on the VM of `CedarxSpec`, give the response of the Cedar Lean
  spec's `isAuthorized` (the decision, the determining policies and the
  erroring policies) and its decision, or run out of memory, on requests and
  entities that are an instance of an environment of the schema and canonical
  (sets and maps sorted and duplicate-free; `authorization_correct`,
  `decision_correct`, `CedarcSpec/Thm/Authorization.lean`; `CedarcSpec/Thm.lean`
  lists all top-level theorems). The `cedarc` executable
  is this compiler. It is the specification of the Rust `cedarc` (`../cedarc`),
  which the tools run, and the reference of its differential tests.
- `CedarzSpec` (cedarz-spec): the symbolic VM, which runs the same programs on
  a partial input and returns leaves (a guard and an outcome, terms over the
  unknowns), with the proof that every leaf whose guard holds on a consistent
  concrete input gives the program machine's outcome (`runSym_sound`). It is
  the specification the Rust symbolic VM (`../cedarz`) is proved against; the
  `cedarz-spec` executable runs it. `CedarzSpec/README.md` and
  `../docs/symbolic-vm-design.md` describe it.
- `CedarxProto`: cedar-spec's protobuf decoder of entities, restated with
  total functions, the specification of the Rust protobuf loader.

`CedarxSpec` and `CedarzSpec` do not import `CedarcSpec`. `../docs/DESIGN.md`
describes what the components share and the top-level theorems,
`../docs/COMPILER_DESIGN.md` the compiler (`CedarcSpec`), and
`../docs/BYTECODE_DESIGN.md` the bytecode and the VMs (`CedarxSpec`).

## Layout

Each library is laid out like Cedar's (`Cedar/Spec`, `Cedar/Validation`,
`Cedar/Thm`). Each directory has a root file of the same name that imports it
and describes it.

| directory | contents |
|---|---|
| `CedarxSpec/Exec/` | what runs: the bytecode `Instr` and the compiler's output `Compiled`/`CompiledProg` (`Bytecode.lean`), the byte arena and the entity store, the VM (`VM.lean`), loading a program (`Load.lean`), authorization (`Authorizer.lean`), the format of the compiled policy set (`Wire.lean`). No theorems. |
| `CedarxSpec/Semantics/` | `InstrSem` (one instruction), `ProgSem` (a program: result slots, error handler), and `PackedSem` (a proof device). Nothing here runs. |
| `CedarxSpec/Thm/` | `Thm/VM.lean`: the VM implements `ProgSem` and `InstrSem`; lemmas in `Thm/VM/` and `Thm/Semantics/`. |
| `CedarcSpec/Exec/` | the compiler: the typing pass (`typePolicies`, `Policy.lean`) and the merged typing, expression compiler, structured code, the two compilation paths, assembler, `compilePolicySet`; templates and links (`Template.lean`, `TInput.lean`), relinking (`Relink.lean`, with the reader `Read.lean`) and the `.cesc` decoder (`SchemaDecode.lean`). No theorems. |
| `CedarcSpec/Semantics/` | `IRSem`, the semantics of structured code. |
| `CedarcSpec/Thm/` | the top-level theorems, one file per topic, with their lemmas in `Thm/<topic>/`, down to the VM of `CedarxSpec`. `Thm/Compilation/Spec.lean` defines Cedar's validator as the statements use it (`validatePolicy`, `validatePolicies`); the compiler does not run it. |
| `CedarzSpec/` | `Exec/`: the terms, the reducer, the partial input and the symbolic VM (`runSym`). `Thm/`: `runSym_sound` (`Thm/Sound.lean`) and its lemmas, and non-vacuity (`Thm/NonVacuous.lean`). |
| `CedarxProto/` | `Entities.lean`: cedar-spec's protobuf decoder of entities (`CedarProto`), restated with its `partial` value parser made total, the specification of the Rust loader `proto::load_entities`. `Thm/Wire.lean`: what its wire-format parsers return. `TInput.lean`: `ValidationRequestT` and `TInput.ofProto`, the input of `cedarc` with templates and links. A separate library, not a `module`, since `CedarProto` is not one. |
| `Cli/` | the executables `cedarc` (`Cedarc.lean`, and `Sha256.lean` for the input hash), `cedarx-spec` (`CedarxSpec.lean`, `Decode.lean`), `cedarx-proto-check` (`ProtoCheck.lean`, `CedarxProto` against `CedarProto`), `cedarx-schema-check` (`SchemaCheck.lean`, the compiled schema against Cedar's validation), `cedarx-template-check` (`TemplateCheck.lean`, link validity against `validatePolicy` on the linked policies), `cedarc-relink-bench` (`RelinkBench.lean`), the statistics executables `cedarc-factor-stats`, `cedarc-merge-stats` and `cedarc-guard-stats` (`FactorStats.lean`, `MergeStats.lean`, `GuardStats.lean`) and `cedarz-spec` (`CedarzSpec.lean`, the symbolic VM against the VM). |
| `Tests/` | the tests of `lake exe tests`, most of them differential against `Cedar.Spec.evaluate`/`isAuthorized`; `TemplateBlocks.lean` on templates compiled to blocks (`../docs/DESIGN.md` §5). |
| `Bench/` | native benchmark of the Lean VM. |
| `scripts/` | `cedarz_smoke.sh`: `cedarz-spec` on four benchmark cases. |

Namespaces: `Cedarx` (`Cedarx.Packed`, the VM and the store; `Cedarx.InstrSem`,
`Cedarx.ProgSem`, the semantics; `Cedarx.Simulate`, the VM proof) and `Cedarc`
(`Cedarc.compilePolicySet` and the other entry points; `Cedarc.Compiler`,
`Cedarc.Merged`, `Cedarc.IR`, `Cedarc.Pass` (the passes both paths use), `Cedarc.FullPath`, `Cedarc.DecisionPath`; `Cedarc.Thm`,
the top-level theorems), `Cedarz` (the symbolic VM; `Cedarz.Thm`, its
theorems) and `Cedarx.Proto`.

## Compiling and running a policy

The entry points are listed in `../docs/DESIGN.md` §1.3, and described in
`CedarcSpec/Exec.lean` and `CedarxSpec/Exec.lean`. The command line of `cedarc`
(`--schema`, `--policies`, `relink`) is described in
`Cli/Cedarc.lean` and in `../README.md`, which compiles, runs and relinks a
policy set step by step. `cedarx-spec <artifact.cepa> <request.pb>...` runs an
compiled policy set on the Lean VM and compares each response (or decision) with
`Cedar.Spec.isAuthorized` (`Cli/CedarxSpec.lean`).

## Correctness

Read `CedarcSpec/Thm.lean`, then the files it lists; each states its theorems
in full and proves them by citing lemmas. `../docs/DESIGN.md` §3 states the
top-level theorems and their hypotheses, and what is not proven; `../GUARANTEES.md` lists the
assumptions and the gaps.

## Understanding the VM and the bytecode

- A policy set is first written as structured code (`IR.Code`,
  `CedarcSpec/Exec/IR.lean`) by a compilation path (`CedarcSpec/Exec/FullPath.lean`, `CedarcSpec/Exec/DecisionPath.lean`),
  then assembled to the bytecode `Instr` (`CedarxSpec/Exec/Bytecode.lean`,
  `CedarcSpec/Exec/Assemble.lean`); expressions are compiled by
  `CedarcSpec/Exec/Compiler.lean`.
- The meaning of one instruction is `CedarxSpec/Semantics/InstrSem.lean`: a
  program counter and a stack of Cedar values, one case of `exec1` per
  instruction, each applying Cedar's own operator. The meaning of a program is
  `CedarxSpec/Semantics/ProgSem.lean`: result slots, one error handler, `pick`,
  `halt`. The meaning of structured code is `CedarcSpec/Semantics/IRSem.lean`.
- The VM that runs it is `CedarxSpec/Exec/VM.lean` (packed instructions
  `PInstr`, the loop `go`, `runProgFull`), over the byte arena of
  `CedarxSpec/Exec/Arena.lean` and the entity store of
  `CedarxSpec/Exec/Store.lean`. `CedarxSpec/Exec/Load.lean` translates `Instr`
  to `PInstr`.

## Build, test, benchmark

Requires the [Cedar Lean spec](../docs/DESIGN.md#def-spec) from cedar-spec, at the commit pinned in
`lakefile.lean`. Toolchain `leanprover/lean4:v4.36.0`, matching the spec.

```console
$ lake build                     # the four libraries: executable code, semantics and all proofs, and the axiom guards
$ lake build CedarxSpec          # cedarx-spec only
$ lake exe tests                 # exit code = failing cases
$ lake exe bench                 # 100000 iterations per fixture, fewer for large ones; `lake exe bench N`
$ lake build cedarc cedarx-spec cedarx-proto-check cedarx-schema-check cedarx-template-check cedarz-spec cedarc-relink-bench
                                 # the executables, in .lake/build/bin
$ scripts/cedarz_smoke.sh        # cedarz-spec against the Lean VM on four cases
```
