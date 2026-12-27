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
import CedarcProofs.SizeDefs
import CedarcSpec.Thm.Pass.Size

/-!
# Sizes of the code of the decision path: the instruction bound

We bound `IR.bound` of the four codes of the decision path by the sizes of the policies: the
block of an item (`DecisionPath.block`), the code of `Steps.decisionCode` (the decision program
of a policy set), the code of the decision block of a template (`DecisionPath.codeOf envs [pm]`)
and the code of the forbids program (`DecisionPath.codeOf envs (forbidsAsPermits ps ms)`). The
bounds follow `DecisionPath.codeOfItems_bound` of the spec: each environment of `envs` has a
branch, which has every policy at most once.
-/

open Cedar.Spec Cedar.Validation
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler Cedarc.Merged

namespace CedarcProofs.SzD

/-- For all lists of policies `ps` and `qs` such that each policy of `qs` is related by
    `PolicySim o envs` to the policy of `ps` at its position, `dsize qs` is at most `dsize ps`. -/
theorem dsize_le_sim {o : OptPasses.Obs} {envs : List TypeEnv} {ps qs : Policies}
    (h : List.Forall₂ (OptPasses.PolicySim o envs) ps qs) : dsize qs ≤ dsize ps := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hpq _ ih =>
    simp only [dsize, List.map_cons, List.sum_cons] at ih ⊢
    have := hpq.2.2.1
    omega

/-- For all environments `envs`, policies `ps` and typings `ms` such that `mergedIn p envs`
    returns the typing at the position of each policy `p`, the code `Steps.decisionCode envs ps
    ms` has `IR.bound` at most `envs.length * (dsize ps + 11) + 1`.

    The proof is that of `compilePolicySet_decision_size` of the spec, without the assembler. -/
theorem decisionCode_bound_le {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    bound (Steps.decisionCode envs ps ms) ≤ envs.length * (dsize ps + 11) + 1 := by
  obtain ⟨h1, h2, h3⟩ := OptPasses.policiesAll_inv OptPasses.decisionPolicySteps
    (fun envs a => (congrFun (congrFun OptPasses.decisionPolicySteps_run envs) a).symm) hT
  have e : Steps.decisionCode envs ps ms = DecisionPath.codeOfItems envs
      (Steps.decisionItems envs (index 0 (Steps.policiesAll Steps.decisionPolicy envs ps ms))) := rfl
  rw [e, h3]
  generalize (Steps.policiesAll Steps.decisionPolicy envs ps ms).map Prod.fst = qs at h1 h2
  generalize (Steps.policiesAll Steps.decisionPolicy envs ps ms).map Prod.snd = ms' at h1 h2
  have hsub : (Steps.decisionItems envs (index 0 (qs.zip ms'))).Sublist (index 0 (qs.zip ms')) :=
    OptPasses.dropDom_sublist _ _
  have hsum := sublist_sum_le (fun it : Item => 5 * mnodes it.2.2 + 12) hsub
  have hdq := dsize_le_sim h1
  exact DecisionPath.codeOfItems_bound
    (Nat.le_trans (Nat.le_trans hsum (Nat.le_of_eq (zip_dsize h2))) hdq)

/-- For every policy `p`, environments `envs` and typing `m` such that `mergedIn p envs` returns
    `m`, the code `DecisionPath.codeOf envs [Normalize.normMerged p m]` of the decision block of
    a template has `IR.bound` at most `envs.length * (5 * exprNodes p.toExpr + 23) + 1`. -/
theorem blockCode_bound_le {p : Policy} {envs : List TypeEnv} {m : MTypedExpr}
    (hm : mergedIn p envs = .ok m) :
    bound (DecisionPath.codeOf envs [Normalize.normMerged p m]) ≤
      envs.length * (5 * exprNodes p.toExpr + 23) + 1 := by
  obtain ⟨hN, hq⟩ := Proof.normMerged_inv hm
  have e : [Normalize.normMerged p m] =
      [(Normalize.normMerged p m).1].zip [(Normalize.normMerged p m).2] := rfl
  rw [e]
  have h := DecisionPath.codeOf_bound (envs := envs) (.cons hq .nil)
  have hn := hN.nodes
  simp only [dsize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [hn] at h
  exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)

end CedarcProofs.SzD
