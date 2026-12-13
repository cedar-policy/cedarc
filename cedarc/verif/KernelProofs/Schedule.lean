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

import KernelProofs.Tree
import CedarcSpec.Exec.Schedule
import CedarcSpec.Thm.Pass.Tree

/-!
# The schedule of the leaves and the items the decision program runs

Refinement of `kernel/src/schedule.rs` against `CedarcSpec/Exec/Schedule.lean:49-101`.
`map_leaves` (the Rust `mapLeaves scheduleLeaf`) returns the tree, and `mapLeaves scheduleLeaf`
is the identity on the Lean side (`mapLeaves_id`, `Thm/Pass/Tree.lean:117`). `cut`, `runForbids`
and `runPermits` are stated for any `Phase` instance whose methods compute `allow` and `stops`
on related items (`PhaseRel`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace KernelProofs

open Cedarc Cedarc.IR Cedarc.Pass

/-! ### `mapLeaves scheduleLeaf` and `schedule` -/

theorem map_leaves_ok_n : ∀ (n : Nat) (t : cedarc_kernel.tree.Tree), trsz t < n →
    ∀ r, cedarc_kernel.schedule.map_leaves t = ok r → r = t := by
  intro _ t _ r h
  unfold cedarc_kernel.schedule.map_leaves at h
  simp only [Result.ok.injEq] at h; exact h.symm

/-- `map_leaves` refines `mapLeaves scheduleLeaf`. -/
theorem map_leaves_rel {t t'} (ht : RTree t t') {r} (h : cedarc_kernel.schedule.map_leaves t = ok r) :
    RTree r (mapLeaves scheduleLeaf t') := by
  rw [map_leaves_ok_n (trsz t + 1) t (by omega) r h, mapLeaves_id scheduleLeaf (fun _ _ => rfl) t']
  exact ht

/-- `schedule` refines `schedule`. -/
theorem schedule_rel {t t'} (ht : RTree t t') {r} (h : cedarc_kernel.schedule.schedule t = ok r) :
    RTree r (schedule t') := by
  unfold cedarc_kernel.schedule.schedule at h
  rw [map_leaves_ok_n (trsz t + 1) t (by omega) r h, schedule_id]
  exact ht

/-! ### `cut`, `runForbids`, `runPermits` -/

section
variable {P : Type} (PI : cedarc_kernel.schedule.Phase P) (p : P) (allow stops : Pass.Item → Bool)

/-- The Rust `allow` and `stops` compute `allow` and `stops` on related items. -/
def PhaseRel : Prop :=
  (∀ it it' b, RItem it it' → PI.allow p it = ok b → b = allow it') ∧
  (∀ it it' b, RItem it it' → PI.stops p it = ok b → b = stops it')

variable {PI p allow stops}

theorem cut_loop_rel (hP : PhaseRel PI p allow stops) {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Pass.Item} (hl : List.Forall₂ RItem l.val l') :
    ∀ out i r, cedarc_kernel.schedule.cut_loop PI p l out i = ok r →
      ∃ ys, r.val = out.val ++ ys ∧ List.Forall₂ RItem ys (DecisionPath.cut stops (l'.drop i.val)) := by
  have hn := hl.length_eq
  intro out i r h
  induction hm : l.val.length - i.val generalizing out i with
  | zero =>
    rw [cedarc_kernel.schedule.cut_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h; subst h
      exact ⟨[], by simp, by rw [List.drop_eq_nil_of_le (by omega)]; simp [DecisionPath.cut]⟩
  | succ m ih =>
    rw [cedarc_kernel.schedule.cut_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨hxl, rfl⟩ := index_eq_ok hx
      obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
      obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
      obtain ⟨b, hb, h4⟩ := bind_eq_ok h3
      rw [clone_item_ok _ hy] at ho1
      have e := hl.get hxl (by omega)
      simp only [List.get_eq_getElem] at e
      have eb := hP.2 _ _ _ e hb
      rw [List.drop_eq_getElem_cons (by omega), DecisionPath.cut]
      split at h4
      · rename_i hbt
        simp only [Result.ok.injEq] at h4; subst h4
        rw [if_pos (by rw [← eb]; exact hbt)]
        exact ⟨[l.val[i.val]], push_eq_ok ho1, .cons e .nil⟩
      · rename_i hbt
        rw [if_neg (by rw [← eb]; simpa using hbt)]
        obtain ⟨i4, hi4, h5⟩ := bind_eq_ok h4
        obtain ⟨ys, hr, hf⟩ := ih out1 i4 h5 (by have := add1_eq_ok hi4; omega)
        refine ⟨l.val[i.val] :: ys, by rw [hr, push_eq_ok ho1]; simp, ?_⟩
        rw [add1_eq_ok hi4] at hf
        exact .cons e hf
    · rename_i hi; rw [usize_lt_len] at hi; omega

/-- `cut` refines `DecisionPath.cut stops`. -/
theorem cut_rel (hP : PhaseRel PI p allow stops) {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Pass.Item} (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.schedule.cut PI p l = ok r) :
    List.Forall₂ RItem r.val (DecisionPath.cut stops l') := by
  obtain ⟨ys, hr, hf⟩ := cut_loop_rel hP hl _ _ r h
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append,
    show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hr hf
  rw [hr]; exact hf

theorem with_effect_rel (hP : PhaseRel PI p allow stops) (a : Bool)
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Pass.Item}
    (hl : List.Forall₂ RItem l.val l') {r} (h : cedarc_kernel.schedule.with_effect PI p a l = ok r) :
    List.Forall₂ RItem r.val (l'.filter fun x => allow x == a) := by
  have hn := hl.length_eq
  have := fm_loop RItem l' (fun x => if allow x == a then some x else none)
    (fun out i => cedarc_kernel.schedule.with_effect_loop PI p a l out i) (fun out i r h => ?_) _
    0#usize r [] (by simp) h
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
      filterMap_ite] at this
    exact this
  rw [cedarc_kernel.schedule.with_effect_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
    have e := hl.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    have eb := hP.1 _ _ _ e hb
    refine Or.inl ⟨by omega, i3, add1_eq_ok hi3, ?_⟩
    split at ho1
    · rename_i hbt
      obtain ⟨y, hy, h5⟩ := bind_eq_ok ho1
      rw [clone_item_ok _ hy] at h5
      refine Or.inr ⟨_, _, out1, ?_, e, push_eq_ok h5, h4⟩
      rw [if_pos (by rw [← eb, hbt]; simp)]
    · rename_i hbt
      simp only [Result.ok.injEq] at ho1; subst ho1
      refine Or.inl ⟨?_, h4⟩
      rw [if_neg (by rw [← eb]; simpa using hbt)]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-- `run_forbids` refines `runForbids allow stops`. -/
theorem run_forbids_rel (hP : PhaseRel PI p allow stops) {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Pass.Item} (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.schedule.run_forbids PI p l = ok r) :
    List.Forall₂ RItem r.val (DecisionPath.runForbids allow stops l') := by
  unfold cedarc_kernel.schedule.run_forbids at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  have ev := with_effect_rel hP false hl hv
  rw [List.filter_congr (q := fun x => !allow x) (fun x _ => by cases allow x <;> rfl)] at ev
  exact cut_rel hP ev h1

/-- `run_permits` refines `runPermits allow stops`. -/
theorem run_permits_rel (hP : PhaseRel PI p allow stops) {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Pass.Item} (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.schedule.run_permits PI p l = ok r) :
    List.Forall₂ RItem r.val (DecisionPath.runPermits allow stops l') := by
  unfold cedarc_kernel.schedule.run_permits at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  have ev := with_effect_rel hP true hl hv
  rw [List.filter_congr (q := allow) (fun x _ => by cases allow x <;> rfl)] at ev
  exact cut_rel hP ev h1

end

end KernelProofs
