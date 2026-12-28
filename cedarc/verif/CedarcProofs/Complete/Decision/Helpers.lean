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
import CedarcProofs.Complete.Decision.Classes

/-!
# Totality of `group_by_key` and `largest_last` at the instances of `classList`

`irhelp.group_by_key` and `irhelp.largest_last` (helpers of the full part) return on every
argument when the methods of their instance do: `group_by_key` builds at most one group per
element and pushes each element into one group, and `largest_last` pushes one element per
element. At the instances `ActionKeyClass` and `ActionClassSize` of `classList` the methods
return (`class_helpers`), so `ClassHelpers` holds.
-/

open Aeneas Aeneas.Std Result
open cedarc_kernel

namespace CedarcProofs.Dec
open CedarcProofs

section
variable {K A C : Type} (CI : irhelp.Class C K A) (c : C)
  (hk : ∀ a b, ∃ r, CI.key_eq c a b = ok r)

include hk in
theorem find_class_loop_spec (k : K) (gs : alloc.vec.Vec (K × alloc.vec.Vec A)) (j : Usize) :
    irhelp.find_class_loop CI c k gs j ⦃ r => ∀ x, r = some x → x.val < gs.val.length ⦄ := by
  have := vec_len_le gs
  induction hm : gs.val.length - j.val generalizing j with
  | zero =>
    rw [irhelp.find_class_loop.eq_1]
    have : ¬ j < alloc.vec.Vec.len gs := by rw [usize_lt_len]; omega
    rw [ite_eq_right this]; simp
  | succ n ih =>
    rw [irhelp.find_class_loop.eq_1]
    have hlt : j < alloc.vec.Vec.len gs := by rw [usize_lt_len]; omega
    rw [ite_eq_left hlt]
    have hlt' : j.val < gs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    rw [index_ok _ _ hlt', Std.bind_ok]
    generalize gs.val[j.val] = q
    obtain ⟨t, _⟩ := q
    simp only [Aeneas.Std.uncurry]
    obtain ⟨b, hb⟩ := hk t k
    rw [hb, Std.bind_ok]
    split
    · simp only [WP.spec_ok]; intro x hx; cases hx; exact hlt'
    · obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
      rw [hj1, Std.bind_ok]; exact ih j1 (by omega)

include hk in
theorem add_to_class_complete (k : K) (x : A) (gs : alloc.vec.Vec (K × alloc.vec.Vec A)) (B : Nat)
    (hB : B < Usize.max) (hgs : gs.val.length ≤ B) (hg : ∀ g ∈ gs.val, g.2.val.length ≤ B) :
    ∃ r, irhelp.add_to_class CI c k x gs = ok r ∧ r.val.length ≤ B + 1 ∧
      ∀ g ∈ r.val, g.2.val.length ≤ B + 1 := by
  unfold irhelp.add_to_class irhelp.find_class
  obtain ⟨o, ho, eo⟩ := spec_ok_exists (find_class_loop_spec CI c hk k gs 0#usize)
  rw [ho, Std.bind_ok]
  cases o with
  | none =>
    dsimp only
    obtain ⟨w, hw, ew⟩ := push_ok (alloc.vec.Vec.new A) x (by simp; omega)
    obtain ⟨w1, hw1, ew1⟩ := push_ok gs (k, w) (by omega)
    rw [hw, Std.bind_ok, hw1]
    refine ⟨w1, rfl, by rw [ew1]; simp; omega, fun g hgm => ?_⟩
    rw [ew1] at hgm
    rcases List.mem_append.1 hgm with h | h
    · have := hg g h; omega
    · simp at h; subst h; rw [ew]; simp
  | some j =>
    dsimp only
    have hj := eo j rfl
    obtain ⟨q, hq, eq⟩ := spec_ok_exists (alloc.vec.Vec.index_mut_usize_spec gs j hj)
    rw [alloc.vec.Vec.index_mut_slice_index, hq, Std.bind_ok]
    obtain ⟨⟨t, v⟩, back⟩ := q
    simp only [Aeneas.Std.uncurry]
    obtain ⟨hpq, hback⟩ := eq
    have hv : v.val.length ≤ B := by
      have := hg gs.val[j.val] (List.getElem_mem _)
      rw [← hpq] at this; simpa using this
    obtain ⟨v1, hv1, ev1⟩ := push_ok v x (by omega)
    rw [hv1, Std.bind_ok]
    refine ⟨_, rfl, by rw [hback]; simp; omega, fun g hgm => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq] at hgm
    rcases List.mem_or_eq_of_mem_set hgm with h | h
    · have := hg g h; omega
    · subst h; rw [ev1]; simp; omega

variable (hd : ∀ a, ∃ r, CI.dup c a = ok r) (hdk : ∀ a, ∃ r, CI.dup_key c a = ok r)
include hk hd hdk

theorem group_by_key_total (keys : alloc.vec.Vec K) (xs : alloc.vec.Vec A) :
    ∃ r, irhelp.group_by_key CI c keys xs = ok r := by
  unfold irhelp.group_by_key
  have hxl := vec_len_le xs
  have key : ∀ (gs : alloc.vec.Vec (K × alloc.vec.Vec A)) (i : Usize), gs.val.length ≤ i.val →
      (∀ g ∈ gs.val, g.2.val.length ≤ i.val) →
      ∃ r, irhelp.group_by_key_loop CI c keys xs gs i = ok r := by
    intro gs i hgs hg
    induction hm : xs.val.length - i.val generalizing gs i with
    | zero =>
      rw [irhelp.group_by_key_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ n ih =>
      rw [irhelp.group_by_key_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
      rw [ite_eq_left hlt]
      have hlt' : i.val < xs.val.length := by rw [usize_lt_len] at hlt; exact hlt
      dsimp only
      split
      · rename_i hk2
        have hk2' : i.val < keys.val.length := by rw [usize_lt_len] at hk2; exact hk2
        rw [index_ok _ _ hk2', Std.bind_ok]
        obtain ⟨t1, ht1⟩ := hdk keys.val[i.val]
        rw [ht1, Std.bind_ok, index_ok _ _ hlt', Std.bind_ok]
        obtain ⟨t3, ht3⟩ := hd xs.val[i.val]
        rw [ht3, Std.bind_ok]
        obtain ⟨gs1, hgs1, egs1, egs2⟩ := add_to_class_complete CI c hk t1 t3 gs i.val (by omega)
          hgs hg
        obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by omega)
        rw [hgs1, Std.bind_ok, hi3, Std.bind_ok]
        exact ih gs1 i3 (by omega) (fun g hgm => by have := egs2 g hgm; omega) (by omega)
      · exact ⟨_, rfl⟩
  exact key _ _ (by simp) (by simp)

end

section
variable {T S : Type} (SI : irhelp.SizeOf S T) (s : S)
  (hsz : ∀ a, ∃ r, SI.size s a = ok r) (hd : ∀ a, ∃ r, SI.dup s a = ok r)
include hsz hd

theorem largest_last_total (xs : alloc.vec.Vec T) :
    ∃ r, irhelp.largest_last SI s xs = ok r := by
  unfold irhelp.largest_last
  have hxl := vec_len_le xs
  dsimp only
  by_cases h0 : alloc.vec.Vec.len xs = 0#usize
  · simp only [h0, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [h0, ↓reduceIte]
    have h0' : 0 < xs.val.length := by
      have : (alloc.vec.Vec.len xs).val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      rw [len_val] at this; omega
    have key : ∀ (out : alloc.vec.Vec T) (cur j : Usize), 1 ≤ j.val → j.val ≤ xs.val.length →
        out.val.length + 1 = j.val → cur.val < j.val →
        ∃ out' cur', irhelp.largest_last_loop SI s xs out cur j = ok (out', cur') ∧
          out'.val.length + 1 = xs.val.length ∧ cur'.val < xs.val.length := by
      intro out cur j hj1 hj ho hc
      induction hm : xs.val.length - j.val generalizing out cur j with
      | zero =>
        rw [irhelp.largest_last_loop.eq_1]
        have : ¬ j < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
        rw [ite_eq_right this]; exact ⟨_, _, rfl, by omega, by omega⟩
      | succ n ih =>
        rw [irhelp.largest_last_loop.eq_1]
        have hlt : j < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
        rw [ite_eq_left hlt]
        have hlt' : j.val < xs.val.length := by rw [usize_lt_len] at hlt; exact hlt
        rw [index_ok _ _ hlt', Std.bind_ok]
        obtain ⟨i1, hi1⟩ := hsz xs.val[j.val]
        rw [hi1, Std.bind_ok, index_ok _ _ (by omega : cur.val < xs.val.length), Std.bind_ok]
        obtain ⟨i2, hi2⟩ := hsz xs.val[cur.val]
        rw [hi2, Std.bind_ok]
        obtain ⟨j1, hj1', ej1⟩ := add1_ok j (by omega)
        split
        · obtain ⟨t2, ht2⟩ := hd xs.val[j.val]
          obtain ⟨o2, ho2, eo2⟩ := push_ok out t2 (by omega)
          rw [ht2, Std.bind_ok, ho2, Std.bind_ok]
          simp only [Std.bind_ok, Aeneas.Std.uncurry]
          rw [hj1', Std.bind_ok]
          exact ih o2 cur j1 (by omega) (by omega) (by rw [eo2]; simp; omega) (by omega) (by omega)
        · obtain ⟨t2, ht2⟩ := hd xs.val[cur.val]
          obtain ⟨o2, ho2, eo2⟩ := push_ok out t2 (by omega)
          rw [ht2, Std.bind_ok, ho2, Std.bind_ok]
          simp only [Std.bind_ok, Aeneas.Std.uncurry]
          rw [hj1', Std.bind_ok]
          exact ih o2 j j1 (by omega) (by omega) (by rw [eo2]; simp; omega) (by omega) (by omega)
    obtain ⟨out, cur, hoc, eo, ec⟩ := key (alloc.vec.Vec.new T) 0#usize 1#usize (by simp) (by simp; omega)
      (by simp) (by simp)
    rw [hoc, Std.bind_ok]
    simp only [Aeneas.Std.uncurry]
    rw [index_ok _ _ ec, Std.bind_ok]
    obtain ⟨t1, ht1⟩ := hd xs.val[cur.val]
    obtain ⟨w, hw, -⟩ := push_ok out t1 (by omega)
    rw [ht1, Std.bind_ok, hw]; exact ⟨_, rfl⟩

end

/-- `ClassHelpers` holds: the methods of `ActionKeyClass` and `ActionClassSize` return. -/
theorem class_helpers : ClassHelpers := by
  refine ⟨fun keys pa => group_by_key_total _ () (fun a b => ?_) (fun a => ?_) (fun a => ?_) keys pa,
    fun gs => largest_last_total _ () (fun a => ?_) (fun a => ?_) gs⟩
  · obtain ⟨r, hr, -⟩ := spec_ok_exists (class_key_eq_spec a b)
    exact ⟨r, hr⟩
  · obtain ⟨r, hr, -⟩ := spec_ok_exists (clone_action_items_spec a)
    exact ⟨r, hr⟩
  · obtain ⟨r, hr, -⟩ := spec_ok_exists (clone_class_key_spec a)
    exact ⟨r, hr⟩
  · obtain ⟨_, _⟩ := a; exact ⟨_, rfl⟩
  · obtain ⟨v, v1⟩ := a
    obtain ⟨r, hr, -⟩ := spec_ok_exists (clone_class_key_spec v)
    obtain ⟨r1, hr1, -⟩ := spec_ok_exists (clone_action_class_spec v1)
    exact ⟨_, by
      show decision_path.ActionClassSize.Insts.Cedarc_kernelIrhelpSizeOfPairVecTupleUsizeBoolVecTupleBoolBoolBoolVecPairUidVecItem.dup () (v, v1) = _
      unfold decision_path.ActionClassSize.Insts.Cedarc_kernelIrhelpSizeOfPairVecTupleUsizeBoolVecTupleBoolBoolBoolVecPairUidVecItem.dup
      simp only [Aeneas.Std.uncurry]
      rw [hr, Std.bind_ok, hr1, Std.bind_ok]⟩

end CedarcProofs.Dec
