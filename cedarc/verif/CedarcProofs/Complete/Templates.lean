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
import CedarcProofs.Complete.Templates.Total
import CedarcProofs.Complete.Templates.Set
import CedarcProofs.Complete.Templates.LinkTypes
import CedarcProofs.Complete.Templates.Err

/-!
# Completeness of the templates part

The modules of `Complete/Templates/` prove that the Rust `compile_set_t_i` and
`link_types_section_with` return `Ok` on inputs related to Lean inputs on which `compileSetT`
and `linkTypesSection` succeed, when the measures of these inputs are at most `Usize.max`
(`compile_set_t_i_complete` in `Set.lean`, `link_types_section_with_complete` in
`LinkTypes.lean`), and that every error of `compile_set_t_i` other than a `Compile` error is also
an error of `compileSetT` (`compile_set_t_i_err_rel`, in `Err.lean`). This module imports them.
-/
