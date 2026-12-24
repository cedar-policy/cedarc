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
  CedarcSpec.Thm.Authorization.PolicyP — unfolding facts about the policy-level
  executable functions in `Exec/Policy.lean` and `Exec/Authorizer.lean`
  (`typePolicies`, `compilePolicySet`), which are not exposed outside their
  module.
  `Thm/Authorization/PolicyCorrect.lean` uses them.
-/
module

public import CedarcSpec.Exec.Policy
public import CedarxSpec.Exec.Load
public import CedarcSpec.Exec.Authorizer
public import CedarxSpec.Exec.Authorizer
import all CedarcSpec.Exec.Policy
import CedarcSpec.Thm.MergedTyping.All
import CedarcSpec.Thm.MergedTyping.Classes
public import CedarcSpec.Thm.Authorization.NormalizeP
import all CedarxSpec.Exec.Load
import all CedarcSpec.Exec.Authorizer
import all CedarcSpec.Exec.Steps
import all CedarxSpec.Exec.Authorizer
import Cedar.Thm.Data.List.Lemmas
import all CedarxSpec.Exec.VM
import all CedarcSpec.Exec.Assemble

open Cedarx

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation
open Cedarx.Packed

/-- `mergedIn` succeeds only by merging the typings of the policy over the
    environments. -/
public theorem mergedIn_inv {p : Policy} {envs : List TypeEnv} {m : Merged.MTypedExpr}
    (h : mergedIn p envs = .ok m) :
    m = Merged.merge p.toExpr (envs.map fun env => Merged.atype env p.toExpr ∅) := by
  rw [Cedarc.Proof.mergedIn_eq] at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · cases h; rfl

theorem forM_mem_ok {α ε : Type} {f : α → Except ε Unit} :
    ∀ {xs : List α}, xs.forM f = .ok () → ∀ x ∈ xs, f x = .ok ()
  | [], _, _, hx => by cases hx
  | y :: ys, h, x, hx => by
    unfold List.forM at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i u hy
      cases hx with
      | head => cases u; exact hy
      | tail _ hx => exact forM_mem_ok h x hx

/-- `typePolicies` succeeds only if the schema is well formed, every policy names only declared
    entity types and actions, and each policy has the merged typing over the environments of the
    schema that the list returned has at its position. -/
public theorem typePolicies_inv {ps : Policies} {schema : Schema} {ms : List Merged.MTypedExpr}
    (h : typePolicies ps schema = .ok ms) :
    schema.validateWellFormed = .ok () ∧
      (∀ p ∈ ps, Cedar.Validation.checkEntities schema p.toExpr = .ok ()) ∧
      List.Forall₂ (fun p m => mergedIn p schema.environments = .ok m) ps ms := by
  rw [typePolicies_eq_ref] at h
  simp only [bind, Except.bind] at h
  cases hw : schema.validateWellFormed with
  | error e => simp [hw, Except.mapError] at h
  | ok u =>
    cases u
    simp only [hw, Except.mapError] at h
    cases he : ps.forM (checkNames schema) with
    | error e => rw [he] at h; cases h
    | ok u =>
      rw [he] at h
      by_cases hne : schema.environments.isEmpty
      · simp [hne, throw, throwThe, MonadExceptOf.throw] at h
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      refine ⟨rfl, fun p hp => ?_, List.mapM_ok_iff_forall₂.1 h⟩
      have hp' := forM_mem_ok he p hp
      unfold checkNames at hp'
      cases hc : Cedar.Validation.checkEntities schema p.toExpr with
      | error e => simp [hc, Except.mapError] at hp'
      | ok u => cases u; rfl

/-- **A schema that types a policy set is non-vacuous.** If `typePolicies ps schema = .ok ms`,
    then `schema` is non-vacuous. -/
public theorem typePolicies_nonVacuous {ps : Policies} {schema : Schema}
    {ms : List Merged.MTypedExpr} (h : typePolicies ps schema = .ok ms) :
    Cedarc.Schema.NonVacuous schema := by
  show schema.environments ≠ []
  intro hnil
  rw [typePolicies_eq_ref] at h
  simp only [bind, Except.bind] at h
  cases hw : schema.validateWellFormed with
  | error e => simp [hw, Except.mapError] at h
  | ok u =>
    simp only [hw, Except.mapError] at h
    cases he : ps.forM (checkNames schema) with
    | error e => rw [he] at h; cases h
    | ok u => simp [he, hnil, throw, throwThe, MonadExceptOf.throw] at h

/-- `compileProg` succeeds only by assembling the code, running the level 4 steps
    (`assembleProg`) and packing it. -/
public theorem compileProg_inv {ets : Cedar.Validation.EntitySchema} {nres : Nat} {c : IR.Code}
    {p : PProg} (h : compileProg ets nres c = .ok p) :
    ∃ cp, assembleProg nres c = .ok cp ∧ cp.nres = nres ∧
      p = { prog := (toPackedProg (resolveHints ets cp)).1,
            arena := (toPackedProg (resolveHints ets cp)).2, nres } := by
  unfold compileProg at h
  simp only [bind, Except.bind] at h
  cases ha : assembleProg nres c with
  | error e => rw [ha] at h; cases h
  | ok cp =>
    rw [ha] at h
    simp only [Except.ok.injEq] at h
    refine ⟨cp, rfl, ?_, h.symm⟩
    unfold assembleProg at ha
    simp only [bind, Except.bind] at ha
    cases hb : IR.assemble nres c with
    | error e => rw [hb] at ha; cases ha
    | ok cp₀ =>
      rw [hb] at ha
      cases ha
      unfold IR.assemble at hb
      simp only [bind, Except.bind] at hb
      split at hb
      · cases hb
      · cases hb; rfl

/-- `compileDecision` succeeds only by typing the policies and building the decision program from
    their typings. -/
public theorem compileDecision_inv {ps : Policies} {schema : Schema} {p : PProg}
    (h : compileDecision ps schema = .ok p) :
    ∃ ms, typePolicies ps schema = .ok ms ∧ decisionProg ps ms schema = .ok p := by
  unfold compileDecision at h
  simp only [bind, Except.bind] at h
  cases hm : typePolicies ps schema with
  | error e => rw [hm] at h; cases h
  | ok ms => rw [hm] at h; exact ⟨ms, rfl, h⟩

/-- `compilePolicySet` succeeds only by typing the policies and compiling the program
    of its kind from their typings; the set has that kind and the header of `ps`. -/
public theorem compilePolicySet_inv {ps : Policies} {schema : Schema} {kind : Kind}
    {mode : FullPath.Mode} {cps : PCompiledPolicySet}
    (h : compilePolicySet ps schema kind mode = .ok cps) :
    cps.kind = kind ∧ cps.policies = (ps.map fun p => (p.id, p.effect)) ∧
      ∃ ms, typePolicies ps schema = .ok ms ∧
        (match kind with
         | .full => fullProg ps ms schema mode
         | .decision => decisionProg ps ms schema) = .ok cps.prog := by
  unfold compilePolicySet at h
  simp only [bind, Except.bind] at h
  cases hm : typePolicies ps schema with
  | error e => rw [hm] at h; cases h
  | ok ms =>
    rw [hm] at h
    unfold compileTyped at h
    simp only [bind, Except.bind] at h
    cases kind with
    | full =>
      simp only at h ⊢
      cases hp : fullProg ps ms schema mode with
      | error e => rw [hp] at h; cases h
      | ok prog =>
        rw [hp] at h
        simp only [Except.ok.injEq] at h
        subst h
        exact ⟨rfl, rfl, ms, rfl, hp⟩
    | decision =>
      simp only at h ⊢
      cases hp : decisionProg ps ms schema with
      | error e => rw [hp] at h; cases h
      | ok prog =>
        rw [hp] at h
        simp only [Except.ok.injEq] at h
        subst h
        exact ⟨rfl, rfl, ms, rfl, hp⟩

/-- A set compiled by `compilePolicySet` has no templates. -/
public theorem compilePolicySet_templates {ps : Policies} {schema : Schema} {kind : Kind}
    {mode : FullPath.Mode} {cps : PCompiledPolicySet}
    (h : compilePolicySet ps schema kind mode = .ok cps) : cps.templates = [] := by
  unfold compilePolicySet at h
  simp only [bind, Except.bind] at h
  cases hm : typePolicies ps schema with
  | error e => rw [hm] at h; cases h
  | ok ms =>
    rw [hm] at h
    unfold compileTyped at h
    simp only [bind, Except.bind] at h
    cases kind with
    | full =>
      simp only at h
      cases hp : fullProg ps ms schema mode with
      | error e => rw [hp] at h; cases h
      | ok prog => rw [hp] at h; simp only [Except.ok.injEq] at h; subst h; rfl
    | decision =>
      simp only at h
      cases hp : decisionProg ps ms schema with
      | error e => rw [hp] at h; cases h
      | ok prog => rw [hp] at h; simp only [Except.ok.injEq] at h; subst h; rfl

/-- A decision set: its program is `decisionProg`'s, from the typing of the policies. -/
public theorem compilePolicySet_decision_inv {ps : Policies} {schema : Schema} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (h : compilePolicySet ps schema .decision mode = .ok cps) :
    cps.kind = .decision ∧ cps.policies = (ps.map fun p => (p.id, p.effect)) ∧
      ∃ ms, typePolicies ps schema = .ok ms ∧ decisionProg ps ms schema = .ok cps.prog :=
  compilePolicySet_inv h

end Cedarc.Proof
