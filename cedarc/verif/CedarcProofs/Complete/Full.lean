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
import CedarcProofs.Complete.Full.Tree
import CedarcProofs.Complete.Full.Main
import CedarcProofs.Complete.Full.Rewrite

/-!
# Completeness of the full path

The modules of `Complete/Full/` prove that the Rust `full_path.code_of`, `steps.full_code`,
`normalize.norm_merged` and `steps.norm_step` return `Ok` on every input related to a Lean input
whose measure is at most `Usize.max` (`full_path_code_of_complete`, `full_code_complete`,
`norm_merged_complete` and `norm_step_complete`, in `Main.lean`), and that the functions of the
tree engine `tree.rs` do (`Tree.lean`). This module imports them.
-/
