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
import CedarcProofs.Size.Defs
import CedarcSpec.Thm.Pass.Size

/-!
# Sizes of the code of the full path: the measure of level 0 and the number of instructions

We bound two measures of the full path by sizes of the input policies.

* `fullMeasS_le`: the measure `fullMeasS` of `steps::full_code` is at most a maximum over the
  policies of a linear function of `exprMeas`, five times the number of policies, and three
  times the number of environments.
* `fullTemplateCode_bound_le`: the number of instructions `IR.bound` of the code of the full
  program of one policy with the typing that `Normalize.normMerged` returns, which is the code of
  a template block, is at most `(E + 1) * (5 * N + 19) + 1`, where `E` is the number of
  environments and `N` the number of nodes of the policy.
-/

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler

namespace CedarcProofs

namespace SzF

theorem foldr_map_max_mono {α : Type} {f g : α → Nat} (hfg : ∀ x, f x ≤ g x) :
    ∀ l : List α, (l.map f).foldr max 0 ≤ (l.map g).foldr max 0
  | [] => by simp
  | x :: l => by
    have := foldr_map_max_mono hfg l
    have := hfg x
    simp only [List.map_cons, List.foldr_cons]
    omega

/-- The policies and typings of `Steps.policiesAll Steps.fullPolicy envs ps ms` are related to
    `ps` by `PolicySim .status envs`, and each typing is the merged typing of its policy, given
    that `ms` are the merged typings of `ps`. -/
theorem fullPolicies_inv {envs : List TypeEnv} {ps : Policies} {ms : List Merged.MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    List.Forall₂ (OptPasses.PolicySim .status envs) ps
        ((Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.fst) ∧
      List.Forall₂ (fun q m => mergedIn q envs = .ok m)
        ((Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.fst)
        ((Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.snd) ∧
      Steps.policiesAll Steps.fullPolicy envs ps ms =
        ((Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.fst).zip
          ((Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.snd) :=
  OptPasses.policiesAll_inv OptPasses.fullPolicySteps
    (fun envs a => (congrFun (congrFun OptPasses.fullPolicySteps_run envs) a).symm) hT

end SzF

open SzF

/-- **Measure of level 0 of the full path.** For all environments `envs`, modes, policies `ps`
    and typings `ms`, the measure `fullMeasS envs mode ps ms` is at most the largest of
    `5 * ps.length`, `3 * envs.length` and `12 * exprMeas p.toExpr + 4` over the policies `p` of
    `ps`. The bound does not depend on the typings. -/
theorem fullMeasS_le (envs : List TypeEnv) (mode : FullPath.Mode) (ps : List Policy)
    (ms : List Merged.MTypedExpr) :
    fullMeasS envs mode ps ms ≤
      max (5 * ps.length)
        (max (3 * envs.length) ((ps.map fun p => 12 * exprMeas p.toExpr + 4).foldr max 0)) := by
  unfold fullMeasS fullCodeOfMeas
  have h1 := foldr_map_max_mono
    (f := fun p : Policy => max (CF.dedupMeas p) (12 * exprMeas p.toExpr + 4))
    (g := fun p => 12 * exprMeas p.toExpr + 4) (fun p => by unfold CF.dedupMeas; omega) ps
  have h2 : ((ps.zip ms).map (OptPasses.fullPolicySteps.run envs)).length ≤ ps.length := by
    simp only [List.length_map, List.length_zip]; omega
  omega

/-- **Number of instructions of the full program of a template block.** For all environments
    `envs`, modes, policies `p` and typings `m` such that `mergedIn p envs` returns `m`, the code
    `FullPath.codeOf envs mode [Normalize.normMerged p m]` has `IR.bound` at most
    `(envs.length + 1) * (5 * exprNodes p.toExpr + 19) + 1`. -/
theorem fullTemplateCode_bound_le {envs : List TypeEnv} (mode : FullPath.Mode) {p : Policy}
    {m : Merged.MTypedExpr} (h : mergedIn p envs = .ok m) :
    IR.bound (FullPath.codeOf envs mode [Normalize.normMerged p m]) ≤
      (envs.length + 1) * (5 * exprNodes p.toExpr + 19) + 1 := by
  obtain ⟨hN, hq⟩ := Proof.normMerged_inv h
  have hnodes := Proof.Normed.nodes hN
  have hb := FullPath.codeOf_bound envs mode [Normalize.normMerged p m] (fun pm hpm => by
    simp only [List.mem_singleton] at hpm
    subst hpm
    exact Nat.le_of_eq (mergedIn_nodes hq))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hb
  rw [hnodes] at hb
  omega

end CedarcProofs
