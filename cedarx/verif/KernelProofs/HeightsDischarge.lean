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
import KernelProofs.HeightsFinal
import KernelProofs.HeightsArityCode

/-!
# The heights of every program the compiler assembles, without `CodeAr`

`HeightsFinal.lean` proves that the instructions of an assembled program have a consistent height
assignment under `CodeAr` of its code. `HeightsArity.lean` and `HeightsArityCode.lean` prove
`CodeAr` of the code that the compiler builds from the output of the typing pass (`typePolicies`,
or `mergedIn` for the template blocks). Here the two are combined: the hypothesis `CodeAr` is
replaced by the typing pass succeeding.

* `HeightsAssembled ets cp`: the instructions of `resolveHints ets cp` have heights from 0 and
  nothing falls through past their end.
* `decisionProg_heights`, `fullProg_heights`: the programs of `decisionProg` and `fullProg`.
* `templateBlock_heights`, `templateDecisionBlock_heights`, `forbidsProg_heights`: the programs
  of the template blocks and of the forbids program.
-/

open Cedarx Cedarc Cedarc.IR
open KernelProofs.HBlk KernelProofs.HAsm KernelProofs.HCompile

namespace KernelProofs.HDischarge

/-- The instructions of `resolveHints ets cp` have heights from 0, every successor in range, and
    no fall-through at the end. -/
def HeightsAssembled (ets : Cedar.Validation.EntitySchema) (cp : CompiledProg) : Prop :=
  Closed 0 (resolveHints ets cp).instrs.toList (0 + (resolveHints ets cp).instrs.size)
      (fun _ => False) ∧ Hw 0 (resolveHints ets cp).instrs.toList (some 0) none

theorem forall₂_right {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : ∀ y ∈ l₂, ∃ x ∈ l₁, R x y := by
  induction h with
  | nil => intro y hy; cases hy
  | cons hab _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨x, hx, hxy⟩ := ih y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

/-- The typing of a policy set is well formed in its calls. -/
theorem typePolicies_ar {ps : Cedar.Spec.Policies} {schema : Cedar.Validation.Schema}
    {ms : List Merged.MTypedExpr} (h : typePolicies ps schema = .ok ms) :
    ∀ m ∈ ms, ArityOk m := by
  intro m hm
  obtain ⟨p, -, hp⟩ := forall₂_right (Cedarc.Proof.typePolicies_inv h).2.2 m hm
  exact HArity.arityOk_mergedIn hp

theorem decisionProg_heights {ps : Cedar.Spec.Policies} {schema : Cedar.Validation.Schema}
    {ms : List Merged.MTypedExpr} {cp : CompiledProg} (hms : typePolicies ps schema = .ok ms)
    (h : assembleProg 1 (Steps.decisionCode schema.environments ps ms) = .ok cp) :
    HeightsAssembled schema.ets cp :=
  HFinal.decisionCode_assembled (HArityCode.decisionCode_ar _ _ (typePolicies_ar hms)) h

theorem fullProg_heights {ps : Cedar.Spec.Policies} {schema : Cedar.Validation.Schema}
    {ms : List Merged.MTypedExpr} {mode : FullPath.Mode} {cp : CompiledProg}
    (hms : typePolicies ps schema = .ok ms)
    (h : assembleProg ps.length (Steps.fullCode schema.environments mode ps ms) = .ok cp) :
    HeightsAssembled schema.ets cp :=
  HFinal.fullCode_assembled (HArityCode.fullCode_ar _ _ _ (typePolicies_ar hms)) h

theorem templateBlock_heights {p : Cedar.Spec.Policy} {envs : List Cedar.Validation.TypeEnv}
    {m : Merged.MTypedExpr} {mode : FullPath.Mode} {ets : Cedar.Validation.EntitySchema}
    {cp : CompiledProg} (hm : mergedIn p envs = .ok m)
    (h : assembleProg 1 (FullPath.codeOf envs mode [Normalize.normMerged p m]) = .ok cp) :
    HeightsAssembled ets cp :=
  HFinal.fullCodeOf_assembled (HArityCode.fullCodeOf_ar _ _ (fun q hq => by
    obtain rfl := List.mem_singleton.1 hq
    exact HArity.normMerged_ar _ (HArity.arityOk_mergedIn hm))) h

theorem templateDecisionBlock_heights {p : Cedar.Spec.Policy} {envs : List Cedar.Validation.TypeEnv}
    {m : Merged.MTypedExpr} {ets : Cedar.Validation.EntitySchema} {cp : CompiledProg}
    (hm : mergedIn p envs = .ok m)
    (h : assembleProg 1 (DecisionPath.codeOf envs [Normalize.normMerged p m]) = .ok cp) :
    HeightsAssembled ets cp :=
  HFinal.decisionCodeOf_assembled (HArityCode.decisionCodeOf_ar _ (fun q hq => by
    obtain rfl := List.mem_singleton.1 hq
    exact HArity.normMerged_ar _ (HArity.arityOk_mergedIn hm))) h

theorem forbidsProg_heights {ps : Cedar.Spec.Policies} {schema : Cedar.Validation.Schema}
    {ms : List Merged.MTypedExpr} {cp : CompiledProg} (hms : typePolicies ps schema = .ok ms)
    (h : assembleProg 1 (DecisionPath.codeOf schema.environments
      (((ps.zip ms).filter (·.1.effect == .forbid)).map fun (p, m) =>
        ({ p with effect := .permit }, m))) = .ok cp) :
    HeightsAssembled schema.ets cp :=
  HFinal.decisionCodeOf_assembled (HArityCode.decisionCodeOf_ar _ (fun q hq => by
    obtain ⟨⟨p, m⟩, hpm, rfl⟩ := List.mem_map.1 hq
    exact typePolicies_ar hms _ (List.of_mem_zip (List.mem_filter.1 hpm).1).2)) h

end KernelProofs.HDischarge
