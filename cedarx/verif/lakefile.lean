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

/-- Proofs that the Rust kernel of cedarx (`../kernel`) agrees with cedarx-spec, the
Lean semantics of compiled programs (`spec/`, library `CedarxSpec`), and, with
cedarc-spec (`CedarcSpec`), with Cedar's authorizer.

A separate package from `spec` because it needs Aeneas, and
through it Mathlib. The Rust is translated to Lean by Charon and Aeneas
(`scripts/extract.sh`); the translation is checked in, so building this package
needs neither tool. -/
package «CedarxVerif» where
  leanOptions := #[
    ⟨`weak.linter.unusedVariables, false⟩,
    ⟨`weak.linter.dupNamespace, false⟩
  ]

require spec from ".." / ".." / "spec"

-- The extension parsers and their proofs (`../../cedar-common`).
require CedarCommonVerif from ".." / ".." / "cedar-common" / "verif"

-- The revision matches the Charon pin that `scripts/extract.sh` expects
-- expects.
require aeneas from git
  "https://github.com/AeneasVerif/aeneas" @
  "2e3d4488280bb8a95411db81019a7854a784861f" / "backends" / "lean"

/-- The Aeneas translation of `cedarx-kernel`. -/
@[default_target]
lean_lib «CedarxKernel» where
  roots := #[`CedarxKernel]

/-- The proofs about the translation. -/
@[default_target]
lean_lib «CedarxProofs» where
  roots := #[`CedarxProofs]
