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

/-
  CedarcSpec.Thm.Authorization.StepsP — what the programs of the compiler are built from: the
  policies and the items that the fixed sequences of optimization passes (`Exec/Steps.lean`) return.

  A step of level 0 keeps `PolicySim` to the policy it is given and returns the merged typing of
  the policy it returns (`OptPasses.lean`, `policiesAll_inv`), so `fullProg` and `decisionProg`
  build the code of policies that are `PolicySim` to the policies given, with their merged
  typings. `Thm/Authorization/PolicyCorrect.lean` and `Thm/Pass/Size.lean` use them.

  Not a `module`: `OptPasses.lean` is not one (Cedar's typing theorems are in non-module files).
-/
import CedarcSpec.OptPasses
import CedarcSpec.Thm.Authorization.PolicyP

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation Cedar.Thm
open Cedarx.Packed

theorem simLength {R : Policy → Policy → Prop} :
    ∀ {ps qs : Policies}, List.Forall₂ R ps qs → ps.length = qs.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [simLength h]

/-- `decisionProg` succeeds only by building the code of the policies that the fixed sequence of
    level 0 steps returns (`Exec/Steps.lean`: `PolicySim .decision` to the policies given, with
    their merged typings), through the sequence of level 1 steps on the items, given the merged
    typings `ms` of `ps` (`typePolicies_inv`). -/
theorem decisionProg_inv {ps : Policies} {ms : List Merged.MTypedExpr} {schema : Schema}
    {p : PProg}
    (hF : List.Forall₂ (fun p m => mergedIn p schema.environments = .ok m) ps ms)
    (h : decisionProg ps ms schema = .ok p) :
    ∃ qs ms', List.Forall₂ (OptPasses.PolicySim .decision schema.environments) ps qs ∧
      List.Forall₂ (fun q m => mergedIn q schema.environments = .ok m) qs ms' ∧
      compileProg schema.ets 1 (DecisionPath.codeOfItems schema.environments
        (Steps.decisionItems schema.environments (Pass.index 0 (qs.zip ms')))) = .ok p := by
  unfold decisionProg Steps.decisionCode at h
  obtain ⟨h1, h2, h3⟩ := OptPasses.policiesAll_inv OptPasses.decisionPolicySteps
    (fun envs a => (congrFun (congrFun OptPasses.decisionPolicySteps_run envs) a).symm) hF
  rw [h3] at h
  exact ⟨_, _, h1, h2, h⟩

/-- `fullProg` succeeds only by building the code of the policies that the fixed sequence of level 0
    steps returns (`Exec/Steps.lean`: `PolicySim .status` to the policies given, with their merged
    typings), given the merged typings `ms` of `ps` (`typePolicies_inv`). -/
theorem fullProg_inv {ps : Policies} {ms : List Merged.MTypedExpr} {schema : Schema}
    {mode : FullPath.Mode} {p : PProg}
    (hF : List.Forall₂ (fun p m => mergedIn p schema.environments = .ok m) ps ms)
    (h : fullProg ps ms schema mode = .ok p) :
    ∃ qs ms', List.Forall₂ (OptPasses.PolicySim .status schema.environments) ps qs ∧
      List.Forall₂ (fun q m => mergedIn q schema.environments = .ok m) qs ms' ∧
      compileProg schema.ets qs.length
        (FullPath.codeOf schema.environments mode (qs.zip ms')) = .ok p := by
  unfold fullProg Steps.fullCode at h
  obtain ⟨h1, h2, h3⟩ := OptPasses.policiesAll_inv OptPasses.fullPolicySteps
    (fun envs a => (congrFun (congrFun OptPasses.fullPolicySteps_run envs) a).symm) hF
  rw [h3] at h
  rw [simLength h1] at h
  exact ⟨_, _, h1, h2, h⟩

/-- `fullProg` is the assembly of the code of the fixed sequence of steps on the policies with
    their typings. -/
theorem fullProg_det {ps : Policies} {ms : List Merged.MTypedExpr} {schema : Schema}
    {mode : FullPath.Mode} {p : PProg} (h : fullProg ps ms schema mode = .ok p) :
    compileProg schema.ets ps.length (Steps.fullCode schema.environments mode ps ms) = .ok p :=
  h

/-- `decisionProg` is the assembly of the code of the fixed sequence of steps on the policies
    with their typings. -/
theorem decisionProg_det {ps : Policies} {ms : List Merged.MTypedExpr} {schema : Schema}
    {p : PProg} (h : decisionProg ps ms schema = .ok p) :
    compileProg schema.ets 1 (Steps.decisionCode schema.environments ps ms) = .ok p :=
  h

/-- A full set: the policies compiled, their merged typings and its program. -/
theorem compilePolicySet_full_inv {ps : Policies} {schema : Schema} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (h : compilePolicySet ps schema .full mode = .ok cps) :
    cps.kind = .full ∧ cps.policies = (ps.map fun p => (p.id, p.effect)) ∧
    ∃ qs ms, List.Forall₂ (OptPasses.PolicySim .status schema.environments) ps qs ∧
      List.Forall₂ (fun q m => mergedIn q schema.environments = .ok m) qs ms ∧
      compileProg schema.ets qs.length
        (FullPath.codeOf schema.environments mode (qs.zip ms)) = .ok cps.prog := by
  obtain ⟨hk, hpol, ms₀, hms₀, hp⟩ := compilePolicySet_inv h
  exact ⟨hk, hpol, fullProg_inv (typePolicies_inv hms₀).2.2 hp⟩

/-! ### The policies the compiler uses authorize as the ones it is given

`Normalize.lean` shows this for `Normed` policies (`isAuthorized_normed`). The sequence of steps
gives `PolicySim .status`, which holds on the requests of the environments of the schema, so
the statements take such a request. -/

theorem policies_sim {o : OptPasses.Obs} {envs : List TypeEnv} {ps qs : Policies}
    (h : List.Forall₂ (OptPasses.PolicySim o envs) ps qs) :
    qs.map (fun p => (p.id, p.effect)) = ps.map (fun p => (p.id, p.effect)) := by
  induction h with
  | nil => rfl
  | cons hpq _ ih => simp only [List.map_cons, hpq.1, hpq.2.1, ih]

theorem stats_sim {envs : List TypeEnv} {ps qs : Policies}
    (h : List.Forall₂ (OptPasses.PolicySim .status envs) ps qs) {req : Request} {es : Entities}
    {env : TypeEnv} (henv : InstanceOfWellFormedEnvironment req es env) (hmem : env ∈ envs) :
    qs.map (fun p => IR.stat p.toExpr req es) = ps.map (fun p => IR.stat p.toExpr req es) := by
  induction h with
  | nil => rfl
  | cons hpq _ ih =>
    simp only [List.map_cons, ih]
    congr 1
    exact hpq.2.2.2 henv hmem

/-- The policies the compiler uses have the authorization of the policies it is given, on the
    requests of the environments. -/
theorem isAuthorized_sim {envs : List TypeEnv} {ps qs : Policies}
    (h : List.Forall₂ (OptPasses.PolicySim .status envs) ps qs) {req : Request} {es : Entities}
    {env : TypeEnv} (henv : InstanceOfWellFormedEnvironment req es env) (hmem : env ∈ envs) :
    isAuthorized req es qs = isAuthorized req es ps := by
  rw [← responseOf_stat req es qs, ← responseOf_stat req es ps, policies_sim h, stats_sim h henv hmem]

/-- The nodes of the policies the compiler uses are at most those of the policies it is given. -/
theorem policyNodes_le_sim {o : OptPasses.Obs} {envs : List TypeEnv} {ps qs : Policies}
    (h : List.Forall₂ (OptPasses.PolicySim o envs) ps qs) :
    (qs.map fun p => Compiler.exprNodes p.toExpr).sum ≤ (ps.map fun p => Compiler.exprNodes p.toExpr).sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hpq _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add hpq.2.2.1 ih

end Cedarc.Proof
