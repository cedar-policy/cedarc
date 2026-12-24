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

import CedarcProofs.Basic
import CedarcProofs.Eq

/-!
# The merge sort

`cedarc_kernel.sort.merge_sort` (`kernel/src/sort.rs`) against `List.mergeSort` of core Lean
(`Init/Data/List/Sort/Basic.lean`). The Rust sort splits and merges as the Lean one does, so
the refinement holds for any comparator `f` that the Rust comparator computes on related
elements (`LeRel`); no property of `f` (total, transitive) is needed. The split is related
through `List.mergeSort_append`.
-/

open Aeneas Aeneas.Std Result

namespace CedarcProofs

section
variable {T U L : Type} (LeInst : cedarc_kernel.sort.Le L T) (le : L)
  (R : T → U → Prop) (f : U → U → Bool)

/-- The Rust comparator `le` computes `f` on related elements, and `dup` keeps the
relation. -/
def LeRel : Prop :=
  (∀ x' y' x y b, R x' x → R y' y → LeInst.le le x' y' = ok b → b = f x y) ∧
  (∀ x' x z, R x' x → LeInst.dup le x' = ok z → R z x)

variable {LeInst le R f}

theorem merge_loop1_rel (h : LeRel LeInst le R f) {xs : alloc.vec.Vec T} {xl : List U}
    (hx : List.Forall₂ R xs.val xl) :
    ∀ (n : Nat) (out : alloc.vec.Vec T) (acc : List U) (i : Usize) o,
      xs.val.length - i.val = n → List.Forall₂ R out.val acc →
      cedarc_kernel.sort.merge_loop1 LeInst le xs out i = ok o →
      List.Forall₂ R o.val (acc ++ xl.drop i.val) := by
  have hlen := hx.length_eq
  intro n
  induction n with
  | zero =>
    intro out acc i o hm ho hl
    rw [cedarc_kernel.sort.merge_loop1.eq_1] at hl
    split at hl
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at hl; subst hl
      rw [List.drop_eq_nil_of_le (by omega)]; simpa
  | succ m ih =>
    intro out acc i o hm ho hl
    rw [cedarc_kernel.sort.merge_loop1.eq_1] at hl
    split at hl
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨t, ht, h1⟩ := bind_eq_ok hl
      obtain ⟨t1, ht1, h2⟩ := bind_eq_ok h1
      obtain ⟨out1, hout1, h3⟩ := bind_eq_ok h2
      obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
      obtain ⟨_, rfl⟩ := index_eq_ok ht
      have e := hx.get hi (by omega)
      simp only [List.get_eq_getElem] at e
      have r1 := h.2 _ _ _ e ht1
      have hi2' := add1_eq_ok hi2
      have := ih out1 (acc ++ [xl[i.val]]) i2 _ (by omega)
        (by rw [push_eq_ok hout1]; exact List.rel_append ho (List.Forall₂.cons r1 .nil)) h4
      rw [hi2', List.append_assoc] at this
      rwa [List.drop_eq_getElem_cons (by omega)]
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem merge_loop2_rel (h : LeRel LeInst le R f) {ys : alloc.vec.Vec T} {yl : List U}
    (hy : List.Forall₂ R ys.val yl) :
    ∀ (n : Nat) (out : alloc.vec.Vec T) (acc : List U) (j : Usize) o,
      ys.val.length - j.val = n → List.Forall₂ R out.val acc →
      cedarc_kernel.sort.merge_loop2 LeInst le ys out j = ok o →
      List.Forall₂ R o.val (acc ++ yl.drop j.val) := by
  have hlen := hy.length_eq
  intro n
  induction n with
  | zero =>
    intro out acc j o hm ho hl
    rw [cedarc_kernel.sort.merge_loop2.eq_1] at hl
    split at hl
    · rename_i hj; rw [usize_lt_len] at hj; omega
    · simp only [Result.ok.injEq] at hl; subst hl
      rw [List.drop_eq_nil_of_le (by omega)]; simpa
  | succ m ih =>
    intro out acc j o hm ho hl
    rw [cedarc_kernel.sort.merge_loop2.eq_1] at hl
    split at hl
    · rename_i hj; rw [usize_lt_len] at hj
      obtain ⟨t, ht, h1⟩ := bind_eq_ok hl
      obtain ⟨t1, ht1, h2⟩ := bind_eq_ok h1
      obtain ⟨out1, hout1, h3⟩ := bind_eq_ok h2
      obtain ⟨j1, hj1, h4⟩ := bind_eq_ok h3
      obtain ⟨_, rfl⟩ := index_eq_ok ht
      have e := hy.get hj (by omega)
      simp only [List.get_eq_getElem] at e
      have r1 := h.2 _ _ _ e ht1
      have hj1' := add1_eq_ok hj1
      have := ih out1 (acc ++ [yl[j.val]]) j1 _ (by omega)
        (by rw [push_eq_ok hout1]; exact List.rel_append ho (List.Forall₂.cons r1 .nil)) h4
      rw [hj1', List.append_assoc] at this
      rwa [List.drop_eq_getElem_cons (by omega)]
    · rename_i hj; rw [usize_lt_len] at hj; omega

/-- The first loop of `merge` takes the head of `merge` while both lists are not empty. -/
theorem merge_loop0_rel (h : LeRel LeInst le R f) {xs ys : alloc.vec.Vec T} {xl yl : List U}
    (hx : List.Forall₂ R xs.val xl) (hy : List.Forall₂ R ys.val yl) :
    ∀ (n : Nat) (out : alloc.vec.Vec T) (acc : List U) (i j : Usize) res,
      (xs.val.length - i.val) + (ys.val.length - j.val) = n → List.Forall₂ R out.val acc →
      cedarc_kernel.sort.merge_loop0 LeInst le xs ys out i j = ok res →
      ∃ acc', List.Forall₂ R res.1.val acc' ∧
        acc ++ List.merge (xl.drop i.val) (yl.drop j.val) f =
          acc' ++ List.merge (xl.drop res.2.1.val) (yl.drop res.2.2.val) f ∧
        (xl.length ≤ res.2.1.val ∨ yl.length ≤ res.2.2.val) := by
  have hxl := hx.length_eq
  have hyl := hy.length_eq
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro out acc i j res hm ho hl
  rw [cedarc_kernel.sort.merge_loop0.eq_1] at hl
  split at hl
  · rename_i hi; rw [usize_lt_len] at hi
    dsimp only at hl
    split at hl
    · rename_i hj; rw [usize_lt_len] at hj
      obtain ⟨t, ht, h1⟩ := bind_eq_ok hl
      obtain ⟨t1, ht1, h2⟩ := bind_eq_ok h1
      obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
      obtain ⟨_, rfl⟩ := index_eq_ok ht
      obtain ⟨_, rfl⟩ := index_eq_ok ht1
      have ex := hx.get hi (by omega)
      have ey := hy.get hj (by omega)
      simp only [List.get_eq_getElem] at ex ey
      have eb := h.1 _ _ _ _ _ ex ey hb
      have dx : xl.drop i.val = xl[i.val] :: xl.drop (i.val + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have dy : yl.drop j.val = yl[j.val] :: yl.drop (j.val + 1) :=
        List.drop_eq_getElem_cons (by omega)
      split at h3
      · rename_i hbt
        obtain ⟨t2, ht2, h4⟩ := bind_eq_ok h3
        obtain ⟨out1, hout1, h5⟩ := bind_eq_ok h4
        obtain ⟨i3, hi3, h6⟩ := bind_eq_ok h5
        have r1 := h.2 _ _ _ ex ht2
        have hi3' := add1_eq_ok hi3
        obtain ⟨acc', h7, h8, h9⟩ := ih _ (by omega) out1 (acc ++ [xl[i.val]]) i3 j res rfl
          (by rw [push_eq_ok hout1]; exact List.rel_append ho (List.Forall₂.cons r1 .nil)) h6
        refine ⟨acc', h7, ?_, h9⟩
        rw [← h8, hi3']
        have : List.merge (xl.drop i.val) (yl.drop j.val) f =
            xl[i.val] :: List.merge (xl.drop (i.val + 1)) (yl.drop j.val) f := by
          rw [dx, dy, List.cons_merge_cons_pos _ _ _ (by rw [← eb]; exact hbt)]
        rw [this]; simp
      · rename_i hbt
        obtain ⟨t2, ht2, h4⟩ := bind_eq_ok h3
        obtain ⟨out1, hout1, h5⟩ := bind_eq_ok h4
        obtain ⟨j1, hj1, h6⟩ := bind_eq_ok h5
        have r1 := h.2 _ _ _ ey ht2
        have hj1' := add1_eq_ok hj1
        obtain ⟨acc', h7, h8, h9⟩ := ih _ (by omega) out1 (acc ++ [yl[j.val]]) i j1 res rfl
          (by rw [push_eq_ok hout1]; exact List.rel_append ho (List.Forall₂.cons r1 .nil)) h6
        refine ⟨acc', h7, ?_, h9⟩
        rw [← h8, hj1']
        have : List.merge (xl.drop i.val) (yl.drop j.val) f =
            yl[j.val] :: List.merge (xl.drop i.val) (yl.drop (j.val + 1)) f := by
          rw [dx, dy, List.cons_merge_cons_neg _ _ _ (by rw [← eb]; exact hbt)]
        rw [this]; simp
    · rename_i hj; rw [usize_lt_len] at hj
      simp only [Result.ok.injEq] at hl; subst hl
      exact ⟨acc, ho, rfl, Or.inr (by dsimp only; omega)⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at hl; subst hl
    exact ⟨acc, ho, rfl, Or.inl (by dsimp only; omega)⟩

/-- `merge xs ys` is `List.merge`. -/
theorem merge_rel (h : LeRel LeInst le R f) {xs ys : alloc.vec.Vec T} {xl yl : List U}
    (hx : List.Forall₂ R xs.val xl) (hy : List.Forall₂ R ys.val yl) {r : alloc.vec.Vec T}
    (hr : cedarc_kernel.sort.merge LeInst le xs ys = ok r) :
    List.Forall₂ R r.val (List.merge xl yl f) := by
  have hxl := hx.length_eq
  have hyl := hy.length_eq
  unfold cedarc_kernel.sort.merge at hr
  obtain ⟨⟨out, i, j⟩, h0, h1⟩ := bind_eq_ok hr
  obtain ⟨out1, h2, h3⟩ := bind_eq_ok h1
  obtain ⟨acc', e1, e2, e3⟩ := merge_loop0_rel h hx hy _ (alloc.vec.Vec.new T) [] 0#usize 0#usize _
    rfl (by simp) h0
  have e4 := merge_loop1_rel h hx _ out acc' i out1 rfl e1 h2
  have e5 := merge_loop2_rel h hy _ out1 _ j r rfl e4 h3
  have z : ((0#usize : Usize).val) = 0 := rfl
  simp only [List.nil_append, z, List.drop_zero] at e2
  rw [e2]
  rcases e3 with e3 | e3
  · rw [List.drop_eq_nil_of_le e3] at e5 ⊢; simpa using e5
  · rw [List.drop_eq_nil_of_le e3] at e5 ⊢; simpa using e5

/-- `sort_range xs lo hi` is `List.mergeSort` of `xs[lo..hi]`. -/
theorem sort_range_rel (h : LeRel LeInst le R f) {xs : alloc.vec.Vec T} {xl : List U}
    (hx : List.Forall₂ R xs.val xl) :
    ∀ (n : Nat) (lo hi : Usize) r, hi.val - lo.val = n → lo.val ≤ hi.val →
      hi.val ≤ xs.val.length →
      cedarc_kernel.sort.sort_range LeInst le xs lo hi = ok r →
      List.Forall₂ R r.val (((xl.drop lo.val).take (hi.val - lo.val)).mergeSort f) := by
  have hxl := hx.length_eq
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro lo hi r hm hlo hhi hr
  rw [cedarc_kernel.sort.sort_range.eq_1] at hr
  obtain ⟨d, hd, h1⟩ := bind_eq_ok hr
  have ed := UScalar.sub_equiv hi lo
  rw [hd] at ed
  obtain ⟨-, ed, -⟩ := ed
  split at h1
  · rename_i hc
    have hc' : d.val ≤ 1 := by simpa using hc
    split at h1
    · rename_i hlt
      have hlt' : lo.val < hi.val := by simpa using hlt
      obtain ⟨t, ht, h2⟩ := bind_eq_ok h1
      obtain ⟨t1, ht1, h3⟩ := bind_eq_ok h2
      obtain ⟨_, rfl⟩ := index_eq_ok ht
      have e := hx.get (show lo.val < xs.val.length by omega) (by omega)
      simp only [List.get_eq_getElem] at e
      have r1 := h.2 _ _ _ e ht1
      have hs : (xl.drop lo.val).take (hi.val - lo.val) = [xl[lo.val]'(by omega)] := by
        rw [show hi.val - lo.val = 1 by omega,
          List.drop_eq_getElem_cons (show lo.val < xl.length by omega)]
        rfl
      rw [push_eq_ok h3, hs, List.mergeSort_singleton]
      simpa using r1
    · rename_i hlt
      have hlt' : ¬ lo.val < hi.val := by simpa using hlt
      simp only [Result.ok.injEq] at h1; subst h1
      rw [show hi.val - lo.val = 0 by omega]; simp
  · rename_i hc
    have hc' : ¬ d.val ≤ 1 := by simpa using hc
    obtain ⟨d1, hd1, h2⟩ := bind_eq_ok h1
    obtain ⟨d2, hd2, h3⟩ := bind_eq_ok h2
    obtain ⟨mid, hmid, h4⟩ := bind_eq_ok h3
    obtain ⟨l, hl, h5⟩ := bind_eq_ok h4
    obtain ⟨rr, hrr, h6⟩ := bind_eq_ok h5
    obtain ⟨z, hz, ez⟩ := UScalar.div_spec d (y := 2#usize) (by simp)
    rw [hz, Result.ok.injEq] at hd1; subst hd1
    have ed2 := UScalar.sub_equiv d z
    rw [hd2] at ed2
    obtain ⟨-, ed2, -⟩ := ed2
    have emid := UScalar.add_equiv lo d2
    rw [hmid] at emid
    obtain ⟨-, emid, -⟩ := emid
    have z2 : ((2#usize : Usize).val) = 2 := rfl
    rw [z2] at ez
    have el := ih (mid.val - lo.val) (by omega) lo mid l rfl (by omega) (by omega) hl
    have er := ih (hi.val - mid.val) (by omega) mid hi rr rfl (by omega) (by omega) hrr
    have em := merge_rel h el er h6
    have hs : (xl.drop lo.val).take (hi.val - lo.val) =
        (xl.drop lo.val).take (mid.val - lo.val) ++ (xl.drop mid.val).take (hi.val - mid.val) := by
      rw [show hi.val - lo.val = (mid.val - lo.val) + (hi.val - mid.val) by omega, List.take_add,
        List.drop_drop, show lo.val + (mid.val - lo.val) = mid.val by omega]
    rw [hs, List.mergeSort_append _ _ (by simp; omega) (by simp; omega)]
    exact em

/-- `merge_sort xs` is `List.mergeSort` of the list `xs` is related to. -/
theorem merge_sort_rel (h : LeRel LeInst le R f) {xs : alloc.vec.Vec T} {xl : List U}
    (hx : List.Forall₂ R xs.val xl) {r : alloc.vec.Vec T}
    (hr : cedarc_kernel.sort.merge_sort LeInst le xs = ok r) :
    List.Forall₂ R r.val (xl.mergeSort f) := by
  unfold cedarc_kernel.sort.merge_sort at hr
  have hxl := hx.length_eq
  have := sort_range_rel h hx _ 0#usize (alloc.vec.Vec.len xs) r rfl (by simp)
    (by simp [alloc.vec.Vec.len]) hr
  simpa [alloc.vec.Vec.len, hxl] using this

end

end CedarcProofs
