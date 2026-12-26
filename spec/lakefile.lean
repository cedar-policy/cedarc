/-
 Copyright Cedar Contributors

 Licensed under the Apache License, Version 2.0 (the "License");
 you may not use this file except in compliance with the License.
 You may obtain a copy of the License at

      https://www.apache.org/licenses/LICENSE-2.0

 Unless required by applicable law or agreed to in writing, software
 distributed under the License is distributed on an "AS IS" BASIS,
 WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 See the License for the specific language governing permissions and
 limitations under the License.
-/

import Lake
open Lake DSL

-- The Cedar Lean spec, pinned to the commit tagged v4.16.0 on `release/4.16.x` of
-- cedar-spec. The spec is the ground truth for the evaluator semantics the bytecode VM
-- is proved against.
require Cedar from git "https://github.com/cedar-policy/cedar-spec"
  @ "68abdbe136886c14b50596dc57917adf69e08283" / "cedar-lean"

package spec where
  -- Release build for the benchmark: optimize the emitted C.
  buildType := .release
  moreLeancArgs := #["-O3"]

-- `CedarxSpec`, `CedarcSpec` and `CedarzSpec` are laid out like Cedar's: `Exec/` (what
-- runs), `Semantics/` (specifications of the machine), `Thm/` (top-level theorems, lemmas
-- in `Thm/<topic>/`; `CedarzSpec` has no `Semantics/`). Every file under each directory
-- is built.

-- cedarx-spec: the bytecode, its semantics, the packed VM and the proof that the
-- VM implements the semantics. It does not import `CedarcSpec`.
@[default_target]
lean_lib CedarxSpec where
  globs := #[.andSubmodules `CedarxSpec]

-- cedarc-spec: the compiler from Cedar policy sets to that bytecode, and its
-- correctness, down to the VM of `CedarxSpec`.
@[default_target]
lean_lib CedarcSpec where
  globs := #[.andSubmodules `CedarcSpec]

-- The protobuf `Entities` message decoded as cedar-spec's `CedarProto` decodes
-- it, by total functions (`CedarProto`'s value parser is `partial`). Not a
-- `module` library: `CedarProto` is not one.
@[default_target]
lean_lib CedarxProto where
  globs := #[.andSubmodules `CedarxProto]

-- cedarz-spec: the symbolic VM, on the programs of `CedarxSpec` and a partial
-- input (docs/symbolic-vm-design.md). It does not import `CedarcSpec`.
@[default_target]
lean_lib CedarzSpec where
  globs := #[.andSubmodules `CedarzSpec]

-- Tests use the cedar-lean `UnitTest` harness in legacy (non-module) mode, like
-- the spec's own tests. The lib is not a default target (so `lake build` skips
-- it); build and run via `lake exe tests`.
lean_lib Tests

lean_exe tests where
  root := `Tests.Main

-- Execution-time benchmark, built as a native executable: `lake exe bench`.
lean_lib Bench

lean_exe bench where
  root := `Bench.Main

-- The command-line tools (`Cli/`).
lean_lib Cli

-- `cedarc`: reads a protobuf `Schema` and `PolicySet`, writes the compiled policy set
-- in the byte format of `CedarxSpec/Exec/Wire.lean`. `lake build cedarc`.
lean_exe cedarc where
  root := `Cli.Cedarc

-- `cedarc-dump`: prints intermediate results of `cedarc` for the differential tests of
-- the Rust port (`--typing`: `typePolicies`; `--ir`: the code given to `compileProg`;
-- `--schema-id`: the schema id of the metadata). `lake build cedarc-dump`.
lean_exe «cedarc-dump» where
  root := `Cli.CedarcDump

-- `cedarx-spec`: runs the Lean VM on a `cedarc` compiled policy set and checks it against
-- the Cedar Lean spec. `lake build cedarx-spec`.
lean_exe «cedarx-spec» where
  root := `Cli.CedarxSpec

-- `cedarx-proto-check`: compares `CedarxProto`'s decoder of entities with
-- `CedarProto`'s on protobuf files. `lake build cedarx-proto-check`.
lean_exe «cedarx-proto-check» where
  root := `Cli.ProtoCheck

-- `cedarx-schema-check`: compares the compiled schema
-- (`CedarcSpec/Exec/SchemaCheck.lean`) with Cedar's request and entity validation.
lean_exe «cedarx-schema-check» where
  root := `Cli.SchemaCheck

-- `cedarx-template-check`: compares link validity (`CedarcSpec/Exec/Template.lean`)
-- with `validatePolicy` on the linked policies. `lake build cedarx-template-check`.
lean_exe «cedarx-template-check» where
  root := `Cli.TemplateCheck

-- `cedarc-relink-bench`: times `cedarc relink` against a compile of the relinked
-- set (internal, for `cedarx/scripts/bench_relink.py`). `lake build cedarc-relink-bench`.
lean_exe «cedarc-relink-bench» where
  root := `Cli.RelinkBench

-- `cedarc-factor-stats`: counts the items the classes of the decision program's dispatch
-- share (internal, `docs/COMPILER_PASSES.md` §3). `lake build cedarc-factor-stats`.
lean_exe «cedarc-factor-stats» where
  root := `Cli.FactorStats

-- `cedarc-merge-stats`: internal measurement (`docs/COMPILER_PASSES.md` §3).
lean_exe «cedarc-merge-stats» where
  root := `Cli.MergeStats

-- `cedarc-guard-stats`: internal measurement (`docs/COMPILER_PASSES.md` §3).
lean_exe «cedarc-guard-stats» where
  root := `Cli.GuardStats

-- `cedarz-spec`: runs the symbolic VM on a `cedarc` compiled policy set and partial inputs
-- made from requests, and checks it against the Lean VM. `lake build cedarz-spec`.
lean_exe «cedarz-spec» where
  root := `Cli.CedarzSpec

-- `guarantee-lock`: fingerprints the statements of the top-level guarantees
-- (`guarantees/README.md`). It only imports Lean, and is run inside the Lake workspace of each
-- package whose theorems it reads. `lake build guarantee-lock`.
lean_lib Tools

lean_exe «guarantee-lock» where
  root := `Tools.GuaranteeLock
  supportInterpreter := true
