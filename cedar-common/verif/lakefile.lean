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

/-- Proofs that the Rust parsers of the extension types (`../kernel`, crate
`cedar-common-kernel`: `decimal`, `ip`, `datetime`, `duration`) compute what Cedar's Lean
parsers (`Cedar.Spec.Ext`) compute: on related strings, when the translated Rust returns `ok`,
its result is related to the Lean result. The crate is used by `cedarc-kernel` and by
`cedarx-kernel`, whose packages (`../../cedarc/verif`, `../../cedarx/verif`) require this one.

The Rust is translated to Lean by Charon and Aeneas (`scripts/extract.sh`); the translation is
checked in, so building this package needs neither tool.

The packages (Aeneas, Mathlib, …) are those of `../../cedarx/verif`, which pins the same
revisions; sharing its directory avoids a second build of Mathlib. -/
package «CedarCommonVerif» where
  packagesDir := "../../cedarx/verif/.lake/packages"
  leanOptions := #[
    ⟨`weak.linter.unusedVariables, false⟩,
    ⟨`weak.linter.dupNamespace, false⟩
  ]

require spec from ".." / ".." / "spec"

-- The revision of `../../cedarx/verif/lakefile.lean`; it matches the Charon that
-- `scripts/extract.sh` expects.
require aeneas from git
  "https://github.com/AeneasVerif/aeneas" @
  "2e3d4488280bb8a95411db81019a7854a784861f" / "backends" / "lean"

/-- The Aeneas translation of `cedar-common-kernel`. -/
@[default_target]
lean_lib «CommonKernel» where
  roots := #[`CommonKernel]

/-- The proofs about the translation. -/
@[default_target]
lean_lib «CommonProofs» where
  roots := #[`CommonProofs]
