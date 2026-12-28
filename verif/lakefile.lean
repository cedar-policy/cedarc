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

/-- The composition of the proofs about the Rust cedarc (`../cedarc/verif`) and the proofs about
the Rust cedarx kernel (`../cedarx/verif`): for the bytes that the Rust `cedarc` writes, the cedarx
kernel returns Cedar's response (`Verif/CompilerRuntimeComposition.lean`). A separate package, so
that neither of the two requires the other.

The packages (Aeneas, Mathlib, …) are those of `../cedarx/verif`, which pins the same revisions;
sharing its directory avoids a second build of Mathlib. -/
package «Verif» where
  packagesDir := "../cedarx/verif/.lake/packages"
  leanOptions := #[
    ⟨`weak.linter.unusedVariables, false⟩,
    ⟨`weak.linter.dupNamespace, false⟩
  ]

require CedarcVerif from ".." / "cedarc" / "verif"

require CedarxVerif from ".." / "cedarx" / "verif"

-- The revision of `../cedarx/verif/lakefile.lean`.
require aeneas from git
  "https://github.com/AeneasVerif/aeneas" @
  "2e3d4488280bb8a95411db81019a7854a784861f" / "backends" / "lean"

/-- The theorems that compose the two packages. -/
@[default_target]
lean_lib «Verif» where
  roots := #[`Verif]
