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
import CedarcProofs.Complete.Defs
import CedarcProofs.Complete.Decision.Total
import CedarcProofs.Complete.Decision.Defs
import CedarcProofs.Complete.Decision.Loops
import CedarcProofs.Complete.Decision.Profile
import CedarcProofs.Complete.Decision.Pays
import CedarcProofs.Complete.Decision.Sort
import CedarcProofs.Complete.Decision.Tree
import CedarcProofs.Complete.Decision.Lower
import CedarcProofs.Complete.Decision.Index
import CedarcProofs.Complete.Decision.IndexTree
import CedarcProofs.Complete.Decision.Split
import CedarcProofs.Complete.Decision.Classes
import CedarcProofs.Complete.Decision.TreeTop
import CedarcProofs.Complete.Decision.Top
import CedarcProofs.Complete.Decision.Merge
import CedarcProofs.Complete.Decision.Helpers
import CedarcProofs.Complete.Decision.SplitTree
import CedarcProofs.Complete.Decision.Block
import CedarcProofs.Complete.Decision.Main
import CedarcProofs.Complete.Decision.Dedup

/-!
# Completeness of the decision path

The modules of `Complete/Decision/` prove that the Rust `decision_path.code_of` (the decision
program of a template block) and `steps.decision_code` (the decision program of the static
policies) return `Ok` on related Lean inputs whose typings are compilable, when the measures of
these inputs are at most `Usize.max` (`decision_path_code_of_complete` and
`decision_code_complete`, in `Main.lean`). This module imports them.
-/
