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

/-- Proofs that the Rust kernel of cedarz (`../kernel`), the symbolic VM generic over its
index, simulates `runSym`, the Lean symbolic VM of cedarz-spec (`spec/`, library
`CedarzSpec`), for every index that meets the spec of `index::Index`
(docs/symbolic-vm-design.md §12).

The Rust is translated to Lean by Charon and Aeneas (`scripts/extract.sh`); the translation is
checked in, so building this package needs neither tool. The translation calls the cedarx kernel
(`cedarx_kernel::*`), whose translation and proofs are those of `../../cedarx/verif`.

The packages (Aeneas, Mathlib, …) are those of `../../cedarx/verif`, which pins the same
revisions; sharing its directory avoids a second build of Mathlib. -/
package «CedarzVerif» where
  packagesDir := "../../cedarx/verif/.lake/packages"
  leanOptions := #[
    ⟨`weak.linter.unusedVariables, false⟩,
    ⟨`weak.linter.dupNamespace, false⟩
  ]

require CedarxVerif from ".." / ".." / "cedarx" / "verif"

-- The revision of `../../cedarx/verif/lakefile.lean`.
require aeneas from git
  "https://github.com/AeneasVerif/aeneas" @
  "2e3d4488280bb8a95411db81019a7854a784861f" / "backends" / "lean"

/-- The Aeneas translation of `cedarz-kernel`. -/
@[default_target]
lean_lib «CedarzKernel» where
  roots := #[`CedarzKernel]

/-- The proofs about the translation. -/
@[default_target]
lean_lib «CedarzProofs» where
  roots := #[`CedarzProofs]
