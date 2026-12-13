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

import KernelProofs.NormalizeM
import KernelProofs.CombSet
import CedarcSpec.Exec.ActionHolds

/-!
# Action scopes

Refinement of `kernel/src/action_holds.rs` against `CedarcSpec/Exec/ActionHolds.lean`:
`scopeHolds`, `actionHolds`, `mayHold` and `mustHold`. The Rust `may_hold` and `must_hold` take
the item's policy, the only part of the `Item` the Lean functions read (`it.2.1`).

`has_action` is `envs.any (·.reqty.action == a)`. When every environment has the actions `A`
(`SharedActs`), `mayHold envs a it` is that test and `actionHolds A a` (`mayHold_shared`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace KernelProofs

open Cedarc Cedarc.Pass

theorem scope_holds_rel {acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {acts' : ActionSchema}
    (ha : RActs acts acts') {a : cedarc_kernel.types.Uid} {a' : EntityUID} (hu : RUid a a')
    {s : cedarc_kernel.types.Scope} {s' : Scope} (hs : RScope s s') {r : Bool}
    (h : cedarc_kernel.action_holds.scope_holds acts a s = ok r) : r = scopeHolds acts' a' s' := by
  unfold cedarc_kernel.action_holds.scope_holds at h
  cases s <;> cases s' <;> simp only [RScope] at hs <;> simp only [scopeHolds]
  · simpa using h.symm
  · rw [uid_eq_rel hu hs h, beq_eq_decide]
  · exact act_descendent_of_rel ha hu hs h
  · rw [name_eq_rel hs hu.1 h, beq_eq_decide]
  · obtain ⟨b, hb, h1⟩ := bind_eq_ok h
    rw [name_eq_rel hs.1 hu.1 hb] at h1
    rw [beq_eq_decide]
    split at h1
    · rename_i hb'; rw [hb', Bool.true_and]; exact act_descendent_of_rel ha hu hs.2 h1
    · rename_i hb'; simp only [Result.ok.injEq] at h1; subst h1; simp_all

theorem action_holds_rel {acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {acts' : ActionSchema}
    (ha : RActs acts acts') {a : cedarc_kernel.types.Uid} {a' : EntityUID} (hu : RUid a a')
    {s : cedarc_kernel.types.ActionScope} {s' : ActionScope} (hs : RActionScope s s') {r : Bool}
    (h : cedarc_kernel.action_holds.action_holds acts a s = ok r) : r = actionHolds acts' a' s' := by
  unfold cedarc_kernel.action_holds.action_holds at h
  cases s <;> cases s' <;> simp only [RActionScope] at hs <;> simp only [actionHolds]
  · exact scope_holds_rel ha hu hs h
  · exact any_act_descendent_of_rel ha hu hs h

theorem may_hold_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {a : cedarc_kernel.types.Uid} {a' : EntityUID}
    (hu : RUid a a') {p : cedarc_kernel.types.Policy} (it : Item) (hp : RPolicy p it.2.1) {r : Bool}
    (h : cedarc_kernel.action_holds.may_hold envs a p = ok r) : r = mayHold envs' a' it := by
  unfold mayHold
  refine any_rel envs' _ (cedarc_kernel.action_holds.may_hold_loop envs a p) (fun i r h => ?_) h
  have hll := he.length_eq
  rw [cedarc_kernel.action_holds.may_hold_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < envs'.length := by omega
    obtain ⟨e, he1, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok he1
    have ee := he.get hi hil
    simp only [List.get_eq_getElem] at ee
    simp only [deref_bind] at h1
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have eb := uid_eq_rel ee.2.2.2.1 hu hb
    refine Or.inl ⟨hil, ?_⟩
    split at h2
    · rename_i hbt
      obtain ⟨b1, hb1, h3⟩ := bind_eq_ok h2
      have eb1 := action_holds_rel ee.2.1 hu hp.2.2.2.1 hb1
      split at h3
      · simp only [Result.ok.injEq] at h3; subst h3
        exact Or.inl ⟨by simp_all [beq_eq_decide], rfl⟩
      · obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        exact Or.inr ⟨by simp_all [beq_eq_decide], i1, add1_eq_ok hi1, h4⟩
    · rename_i hbt
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      exact Or.inr ⟨by simp_all [beq_eq_decide], i1, add1_eq_ok hi1, h3⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem has_action_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {a : cedarc_kernel.types.Uid} {a' : EntityUID}
    (hu : RUid a a') {r : Bool} (h : cedarc_kernel.action_holds.has_action envs a = ok r) :
    r = envs'.any fun e => e.reqty.action == a' := by
  refine any_rel envs' _ (cedarc_kernel.action_holds.has_action_loop envs a) (fun i r h => ?_) h
  have hll := he.length_eq
  rw [cedarc_kernel.action_holds.has_action_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < envs'.length := by omega
    obtain ⟨e, he1, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok he1
    have ee := he.get hi hil
    simp only [List.get_eq_getElem] at ee
    simp only [deref_bind] at h1
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have eb := uid_eq_rel ee.2.2.2.1 hu hb
    refine Or.inl ⟨hil, ?_⟩
    split at h2
    · simp only [Result.ok.injEq] at h2; subst h2
      exact Or.inl ⟨by simp_all, rfl⟩
    · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      exact Or.inr ⟨by simp_all [beq_eq_decide], i1, add1_eq_ok hi1, h3⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-- `sa = some A`: every environment of `envs'` has the actions of `A`. -/
def SharedActs (sa : Option (alloc.vec.Vec cedarc_kernel.types.ActsEntry)) (envs' : List TypeEnv) :
    Prop :=
  ∀ A, sa = some A → ∃ A', RActs A A' ∧ ∀ e ∈ envs', e.acts = A'

theorem sharedActs_none (envs' : List TypeEnv) : SharedActs none envs' := fun _ h => by cases h

theorem mayHold_shared {envs : List TypeEnv} {A : ActionSchema} (hA : ∀ e ∈ envs, e.acts = A)
    (a : EntityUID) (it : Item) :
    mayHold envs a it =
      ((envs.any fun e => e.reqty.action == a) && actionHolds A a it.2.1.actionScope) := by
  unfold mayHold
  induction envs with
  | nil => simp
  | cons e es ih =>
    simp only [List.any_cons]
    rw [hA e List.mem_cons_self, ih (fun x hx => hA x (List.mem_cons_of_mem _ hx))]
    cases (e.reqty.action == a) <;> cases (actionHolds A a it.2.1.actionScope) <;> simp

theorem must_hold_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {a : cedarc_kernel.types.Uid} {a' : EntityUID}
    (hu : RUid a a') {p : cedarc_kernel.types.Policy} (it : Item) (hp : RPolicy p it.2.1) {r : Bool}
    (h : cedarc_kernel.action_holds.must_hold envs a p = ok r) : r = mustHold envs' a' it := by
  unfold mustHold
  refine all_rel envs' _ (cedarc_kernel.action_holds.must_hold_loop envs a p) (fun i r h => ?_) h
  have hll := he.length_eq
  rw [cedarc_kernel.action_holds.must_hold_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < envs'.length := by omega
    obtain ⟨e, he1, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok he1
    have ee := he.get hi hil
    simp only [List.get_eq_getElem] at ee
    simp only [deref_bind] at h1
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have eb := uid_eq_rel ee.2.2.2.1 hu hb
    refine Or.inl ⟨hil, ?_⟩
    split at h2
    · rename_i hbt
      obtain ⟨b1, hb1, h3⟩ := bind_eq_ok h2
      have eb1 := action_holds_rel ee.2.1 hu hp.2.2.2.1 hb1
      split at h3
      · obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        exact Or.inr ⟨by simp_all [bne_iff_ne], i1, add1_eq_ok hi1, h4⟩
      · simp only [Result.ok.injEq] at h3; subst h3
        exact Or.inl ⟨by simp_all [bne_iff_ne], rfl⟩
    · rename_i hbt
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      exact Or.inr ⟨by simp_all [bne_iff_ne], i1, add1_eq_ok hi1, h3⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

end KernelProofs
