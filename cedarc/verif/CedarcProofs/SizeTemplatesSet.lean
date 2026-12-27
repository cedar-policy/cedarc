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
import CedarcProofs.SizeTemplatesBasic

/-!
# The template components of `setTMeas`

`setTMeas_tpl_le` replaces, in the bound `setTMeas` of the compilation of a set with templates,
the components that come from the templates and the header (the sizes of the trueified
templates, the length of `freshEid s`, the number of `slotCandidates s` and of the
`candidateEnvs` of each template, and the header count) by one function of the input,
`setTplBound`. The other components of `setTMeas` are kept as they are.
-/

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarx.Packed Cedarc

namespace CedarcProofs

open SzT

/-- Returns the bound of the template components and of the header count of `setTMeas` on the
    input `inp` and the schema `s`: the largest `templateSize` of a template; with templates,
    `schemaSize s + 1` and `max 1 (C * C)` with `C = (slotCandidates s).length`; and the number of
    static policies plus the number of links. -/
def setTplBound (inp : TInput) (s : Schema) : Nat :=
  max (inp.templates.foldr (fun p n => max (templateSize p.2) n) 0)
    (max (if inp.templates = [] then 0 else
        max (SchOk.schemaSize s + 1) (max 1 ((slotCandidates s).length * (slotCandidates s).length)))
      (inp.statics.length + inp.links.length))

/-- For all stage measures `M`, inputs `inp`, schema `s`, kind and mode, `setTMeas M inp s kind
    mode` is at most the maximum of the typing measure of the static policies, `setTplBound inp
    s`, and, when the static policies type with the typings `ms`, the stage measure of
    `compileTyped`, the stage measures of the template blocks and, on `.decision`, those of the
    forbids program. -/
theorem setTMeas_tpl_le (M : StageMeas) (inp : TInput) (s : Schema) (kind : Kind)
    (mode : FullPath.Mode) :
    setTMeas M inp s kind mode ≤
      max (typingMeasL inp.statics s) (max (setTplBound inp s)
        (match typePolicies inp.statics s with
         | .ok ms =>
           max (M.typed inp.statics ms s kind mode)
             (max (inp.templates.foldr (fun p n => max (blockMeas M s kind mode p.1 p.2) n) 0)
               (match kind with
                | .decision => forbidsMeas M inp.statics ms s
                | .full => 0))
         | .error _ => 0)) := by
  unfold setTMeas setTplBound
  have h1 := foldr_max_mono (fun p : TemplateID × Template => trueified_size default p.2) inp.templates
  have h2 : (if inp.templates = [] then 0 else
      max (freshEid s).length (max (slotCandidates s).length
        (inp.templates.foldr (fun p n => max (candidateEnvs p.2 (slotCandidates s)).length n) 0))) ≤
      (if inp.templates = [] then 0 else
        max (SchOk.schemaSize s + 1) (max 1 ((slotCandidates s).length * (slotCandidates s).length))) := by
    split
    · exact Nat.le_refl _
    · have := freshEid_length_le s
      have := slotCandidates_length_le s
      have : inp.templates.foldr (fun p n => max (candidateEnvs p.2 (slotCandidates s)).length n) 0 ≤
          max 1 ((slotCandidates s).length * (slotCandidates s).length) :=
        (foldr_max_le _ _ _).2 (fun p _ => candidateEnvs_length_le p.2 (slotCandidates s))
      omega
  cases hty : typePolicies inp.statics s with
  | error e => simp only; omega
  | ok ms =>
    cases kind <;> by_cases ht : inp.templates = [] <;> simp only [ht, ↓reduceIte] at h1 h2 ⊢ <;>
      split
    all_goals first
      | (rename_i c hc; have := compileTyped_policies_length hc; omega)
      | omega

/-! ### Atoms of a schema -/

namespace SzT

end SzT

end CedarcProofs
