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

import KernelProofs.IndexItems

/-!
# `merge_sort` and `sort_run`

`merge_sort v ks by_key` returns a permutation of `v` that is sorted by `before ks by_key`
(`merge_sort_spec_key`, `merge_sort_spec_num`), and `sort_run v ks` a sorted permutation of `v`
(`sort_run_spec`).

The proof of `merge_sort` models the three nested loops by functions on lists: the innermost loop
appends `List.merge` of two runs of `src`, a pass (`mpass`) merges the pairs of runs of width `w`,
and a list is `SortedChunks κ w` when each of its consecutive chunks of `w` elements is sorted. A
pass turns chunks of width `w` into sorted chunks of width `2 * w`, and the loop stops when `w`
covers the list. The order is `κ a < κ b` for a function `κ` into lists of naturals, so that it is a
total preorder.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel

namespace KernelProofs.IndexBuild

open KernelProofs.Index

/-- `a` may come before `b`: `κ b < κ a` does not hold. -/
def leB (κ : Std.U32 → List Nat) (x y : Std.U32) : Bool := !decide (κ y < κ x)

theorem leB_trans (κ : Std.U32 → List Nat) (a b c : Std.U32) (h1 : leB κ a b = true)
    (h2 : leB κ b c = true) : leB κ a c = true := by
  simp only [leB, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at *
  exact le_trans h1 h2

theorem leB_total (κ : Std.U32 → List Nat) (a b : Std.U32) : (leB κ a b || leB κ b a) = true := by
  simp only [leB, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  exact le_total _ _

/-- The elements `a..b` of `l`. -/
def seg {α : Type} (l : List α) (a b : Nat) : List α := (l.drop a).take (b - a)

theorem seg_nil {α : Type} (l : List α) {a b : Nat} (h : b ≤ a) : seg l a b = [] := by
  simp [seg, Nat.sub_eq_zero_of_le h]

theorem seg_length {α : Type} (l : List α) {a b : Nat} (h : b ≤ l.length) :
    (seg l a b).length = b - a := by
  simp only [seg, List.length_take, List.length_drop]; omega

theorem seg_cons {α : Type} (l : List α) {a b : Nat} (h : a < b) (hb : b ≤ l.length) :
    seg l a b = l[a]'(by omega) :: seg l (a + 1) b := by
  simp only [seg]
  rw [List.drop_eq_getElem_cons (by omega)]
  rw [show b - a = (b - (a + 1)) + 1 by omega, List.take_succ_cons]

/-- The innermost loop of `merge_sort` appends the merge of the two runs. -/
theorem merge_inner_spec (ks : build_index.Keys) (by_key : Bool) (κ : Std.U32 → List Nat)
    (D : Std.U32 → Prop)
    (hb : ∀ a b, D a → D b → build_index.before ks by_key a b = ok (decide (κ a < κ b)))
    (src : alloc.vec.Vec Std.U32) (hD : ∀ x ∈ src.val, D x) (hsm : src.length ≤ Std.Usize.max)
    (mid hi : Std.Usize) (hmid : mid.val ≤ src.length) (hhi : hi.val ≤ src.length)
    (dst : alloc.vec.Vec Std.U32) (i j : Std.Usize) (hi' : i.val ≤ mid.val) (hj : j.val ≤ hi.val)
    (hdst : dst.length + (mid.val - i.val) + (hi.val - j.val) ≤ src.length) :
    build_index.merge_sort_loop0_loop0_loop0 ks by_key src dst mid hi i j ⦃ r =>
      r.val = dst.val ++ List.merge (seg src.val i.val mid.val) (seg src.val j.val hi.val) (leB κ) ⦄ := by
  rw [build_index.merge_sort_loop0_loop0_loop0.eq_1]
  have hsl : src.length = src.val.length := rfl
  have hdl : dst.length = dst.val.length := rfl
  -- take the left element
  have left : ∀ _hlt : i.val < mid.val,
      (do let dst1 ← dst.push (src.val[i.val]'(by omega))
          let i2 ← i + 1#usize
          build_index.merge_sort_loop0_loop0_loop0 ks by_key src dst1 mid hi i2 j) ⦃ r =>
        r.val = dst.val ++ src.val[i.val]'(by omega) :: List.merge (seg src.val (i.val + 1) mid.val)
          (seg src.val j.val hi.val) (leB κ) ⦄ := by
    intro hlt
    have hdm : dst.val.length < Std.Usize.max := by
      have := hdst; omega
    obtain ⟨dst1, hp, hpv⟩ := of_spec (alloc.vec.Vec.push_spec dst src.val[i.val] hdm)
    obtain ⟨i2, hi2, hi2v⟩ := of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hp, bind_ok, hi2, bind_ok]
    apply WP.spec_mono (merge_inner_spec ks by_key κ D hb src hD hsm mid hi hmid hhi dst1 i2 j
      (by scalar_tac) hj (by simp only [alloc.vec.Vec.length, hpv, List.length_append, List.length_singleton] at *; scalar_tac))
    intro r hr
    rw [hr, hpv, show i2.val = i.val + 1 by scalar_tac, List.append_assoc, List.singleton_append]
  have right : ∀ _hlt : j.val < hi.val,
      (do let dst1 ← dst.push (src.val[j.val]'(by omega))
          let j1 ← j + 1#usize
          build_index.merge_sort_loop0_loop0_loop0 ks by_key src dst1 mid hi i j1) ⦃ r =>
        r.val = dst.val ++ src.val[j.val]'(by omega) :: List.merge (seg src.val i.val mid.val)
          (seg src.val (j.val + 1) hi.val) (leB κ) ⦄ := by
    intro hlt
    have hdm : dst.val.length < Std.Usize.max := by
      have := hdst; omega
    obtain ⟨dst1, hp, hpv⟩ := of_spec (alloc.vec.Vec.push_spec dst src.val[j.val] hdm)
    obtain ⟨j2, hj2, hj2v⟩ := of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
    rw [hp, bind_ok, hj2, bind_ok]
    apply WP.spec_mono (merge_inner_spec ks by_key κ D hb src hD hsm mid hi hmid hhi dst1 i j2
      hi' (by scalar_tac) (by simp only [alloc.vec.Vec.length, hpv, List.length_append, List.length_singleton] at *; scalar_tac))
    intro r hr
    rw [hr, hpv, show j2.val = j.val + 1 by scalar_tac, List.append_assoc, List.singleton_append]
  have hmem : ∀ k (hk : k < src.val.length), D (src.val[k]) := fun k hk => hD _ (List.getElem_mem hk)
  split
  · rename_i hlt
    have hlt' : i.val < mid.val := by scalar_tac
    rw [ite_eq_right (by scalar_tac)]
    split
    · rename_i hj2
      have hj2' : hi.val ≤ j.val := by scalar_tac
      have e2 := idx_some (v := src) (i := i) (List.getElem?_eq_getElem (by omega : i.val < src.val.length))
      rw [e2]
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_mono (left hlt')
      intro r hr
      rw [hr, seg_cons src.val hlt' (by omega), seg_nil src.val hj2']
      simp
    · rename_i hj2
      have hj2' : j.val < hi.val := by scalar_tac
      obtain ⟨c, hc, hcv⟩ : ∃ c, build_index.before ks by_key src.val[j.val] src.val[i.val] = ok c ∧
          c = decide (κ src.val[j.val] < κ src.val[i.val]) :=
        ⟨_, hb _ _ (hmem _ (by omega)) (hmem _ (by omega)), rfl⟩
      have e1 := idx_some (v := src) (i := j) (List.getElem?_eq_getElem (by omega : j.val < src.val.length))
      have e2 := idx_some (v := src) (i := i) (List.getElem?_eq_getElem (by omega : i.val < src.val.length))
      rw [e1, bind_ok, e2, bind_ok, hc, bind_ok]
      simp only [bind_ok]
      split
      · rename_i hr
        rw [hcv] at hr
        refine WP.spec_mono (right hj2') (fun r hr' => ?_)
        rw [hr', seg_cons src.val hlt' (by omega), seg_cons src.val hj2' (by omega)]
        rw [List.cons_merge_cons]
        have : leB κ src.val[i.val] src.val[j.val] = false := by
          simp only [leB]; simp at hr; simp [hr]
        rw [this]; simp
      · rename_i hr
        rw [hcv] at hr
        refine WP.spec_mono (left hlt') (fun r hr' => ?_)
        rw [hr', seg_cons src.val hlt' (by omega), seg_cons src.val hj2' (by omega)]
        rw [List.cons_merge_cons]
        have : leB κ src.val[i.val] src.val[j.val] = true := by
          simp only [leB]; simp at hr; simp [hr]
        rw [this]; simp
  · rename_i hlt
    have hlt' : mid.val ≤ i.val := by scalar_tac
    have hie : i.val = mid.val := by omega
    split
    · rename_i hj2
      have hj2' : j.val < hi.val := by scalar_tac
      rw [ite_eq_left (by scalar_tac)]
      have e1 := idx_some (v := src) (i := j) (List.getElem?_eq_getElem (by omega : j.val < src.val.length))
      rw [e1]
      simp only [bind_ok, ↓reduceIte]
      apply WP.spec_mono (right hj2')
      intro r hr
      rw [hr, seg_nil src.val (by omega : mid.val ≤ i.val), seg_cons src.val hj2' (by omega)]
      simp
    · rename_i hj2
      have hj2' : hi.val ≤ j.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [seg_nil src.val (by omega : mid.val ≤ i.val), seg_nil src.val hj2']
      simp
termination_by (mid.val - i.val) + (hi.val - j.val)
decreasing_by all_goals scalar_decr_tac

/-! ### The passes as functions on lists -/

/-- One pass of `merge_sort` with width `w`: the merges of the consecutive pairs of chunks of `w`
    elements. -/
def mpass (κ : Std.U32 → List Nat) (w : Nat) (L : List Std.U32) : List Std.U32 :=
  if h : L = [] ∨ w = 0 then [] else
    List.merge (L.take w) ((L.drop w).take w) (leB κ) ++ mpass κ w (L.drop (2 * w))
termination_by L.length
decreasing_by
  simp only [not_or] at h
  have := List.length_pos_of_ne_nil h.1
  simp only [List.length_drop]; omega

/-- Every chunk of `w` consecutive elements of `L` is sorted (the last one may be shorter). -/
def SortedChunks (κ : Std.U32 → List Nat) (w : Nat) (L : List Std.U32) : Prop :=
  if h : L = [] ∨ w = 0 then True else
    List.Pairwise (fun a b => leB κ a b = true) (L.take w) ∧ SortedChunks κ w (L.drop w)
termination_by L.length
decreasing_by
  simp only [not_or] at h
  have := List.length_pos_of_ne_nil h.1
  simp only [List.length_drop]; omega

theorem mpass_nil (κ) (w : Nat) : mpass κ w [] = [] := by
  rw [mpass]; simp

theorem mpass_cons (κ) {w : Nat} (hw : 1 ≤ w) {L : List Std.U32} (hL : L ≠ []) :
    mpass κ w L = List.merge (L.take w) ((L.drop w).take w) (leB κ) ++ mpass κ w (L.drop (2 * w)) := by
  rw [mpass]; simp [hL, show w ≠ 0 by omega]

theorem sc_nil (κ) (w : Nat) : SortedChunks κ w [] := by
  rw [SortedChunks]; simp

theorem sc_cons (κ) {w : Nat} (hw : 1 ≤ w) {L : List Std.U32} (hL : L ≠ []) :
    SortedChunks κ w L ↔ List.Pairwise (fun a b => leB κ a b = true) (L.take w) ∧
      SortedChunks κ w (L.drop w) := by
  rw [SortedChunks]; simp [hL, show w ≠ 0 by omega]

theorem mpass_length (κ) {w : Nat} (hw : 1 ≤ w) :
    ∀ (n : Nat) (L : List Std.U32), L.length = n → (mpass κ w L).length = L.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hL
  by_cases h : L = []
  · subst h; simp [mpass_nil]
  · rw [mpass_cons κ hw h, List.length_append, List.length_merge,
      ih (L.drop (2 * w)).length (by simp only [List.length_drop]; have := List.length_pos_of_ne_nil h; omega) _ rfl]
    simp only [List.length_take, List.length_drop]
    omega

theorem mpass_perm (κ) {w : Nat} (hw : 1 ≤ w) :
    ∀ (n : Nat) (L : List Std.U32), L.length = n → (mpass κ w L).Perm L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hL
  by_cases h : L = []
  · subst h; simp [mpass_nil]
  · rw [mpass_cons κ hw h]
    have h1 := ih (L.drop (2 * w)).length (by simp only [List.length_drop]; have := List.length_pos_of_ne_nil h; omega) _ rfl
    have h3 : L.drop (2 * w) = (L.drop w).drop w := by rw [List.drop_drop]; congr 1; omega
    have h2 : (L.take w ++ (L.drop w).take w ++ L.drop (2 * w)) = L := by
      rw [List.append_assoc, h3, List.take_append_drop, List.take_append_drop]
    exact ((List.merge_perm_append (le := leB κ)).append h1).trans (List.Perm.of_eq h2)

theorem sc_one (κ) : ∀ (n : Nat) (L : List Std.U32), L.length = n → SortedChunks κ 1 L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hL
  by_cases h : L = []
  · subst h; exact sc_nil κ 1
  · rw [sc_cons κ (le_refl 1) h]
    refine ⟨?_, ih (L.drop 1).length (by simp only [List.length_drop]; have := List.length_pos_of_ne_nil h; omega) _ rfl⟩
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h
    simp

theorem sc_whole (κ) {w : Nat} (hw : 1 ≤ w) {L : List Std.U32} (hL : L.length ≤ w) :
    SortedChunks κ w L ↔ List.Pairwise (fun a b => leB κ a b = true) L := by
  by_cases h : L = []
  · subst h; simp [sc_nil]
  · rw [sc_cons κ hw h, List.take_of_length_le hL, List.drop_of_length_le hL]
    simp [sc_nil]

theorem sc_drop (κ) {w : Nat} (hw : 1 ≤ w) {L : List Std.U32} (h : SortedChunks κ w L) :
    SortedChunks κ w (L.drop w) := by
  by_cases hL : L = []
  · subst hL; simpa using sc_nil κ w
  · exact ((sc_cons κ hw hL).mp h).2

theorem sc_first (κ) {w : Nat} (hw : 1 ≤ w) {L : List Std.U32} (h : SortedChunks κ w L) :
    List.Pairwise (fun a b => leB κ a b = true) (L.take w) := by
  by_cases hL : L = []
  · subst hL; simp
  · exact ((sc_cons κ hw hL).mp h).1

theorem sc_mpass (κ) {w : Nat} (hw : 1 ≤ w) :
    ∀ (n : Nat) (L : List Std.U32), L.length = n → SortedChunks κ w L →
      SortedChunks κ (2 * w) (mpass κ w L) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hL hs
  by_cases h : L = []
  · subst h; rw [mpass_nil]; exact sc_nil κ _
  · rw [mpass_cons κ hw h]
    have hLpos := List.length_pos_of_ne_nil h
    have hs2 := sc_drop κ hw hs
    have ha := sc_first κ hw hs
    have hb := sc_first κ hw hs2
    have hm : List.Pairwise (fun a b => leB κ a b = true)
        (List.merge (L.take w) ((L.drop w).take w) (leB κ)) :=
      List.pairwise_merge (leB_trans κ) (leB_total κ) _ _ ha hb
    have hlen : (List.merge (L.take w) ((L.drop w).take w) (leB κ)).length =
        min w L.length + min w (L.length - w) := by
      rw [List.length_merge]; simp only [List.length_take, List.length_drop]
    set M := List.merge (L.take w) ((L.drop w).take w) (leB κ) with hMdef
    by_cases hbig : L.length ≤ 2 * w
    · have hT : L.drop (2 * w) = [] := List.drop_of_length_le hbig
      have hM : M.length ≤ 2 * w := by rw [hlen]; omega
      rw [hT, mpass_nil, List.append_nil, sc_whole κ (by omega) hM]
      exact hm
    · have hT := sc_drop κ hw hs2
      have hT' : SortedChunks κ w (L.drop (2 * w)) := by
        rw [show 2 * w = w + w by omega, ← List.drop_drop]; exact hT
      have ih' := ih (L.drop (2 * w)).length (by simp only [List.length_drop]; omega) _ rfl hT'
      have hM : M.length = 2 * w := by
        rw [hlen]; omega
      have hne : M ++ mpass κ w (L.drop (2 * w)) ≠ [] := by
        intro hc
        have := congrArg List.length hc
        simp only [List.length_append, List.length_nil] at this
        omega
      have e1 : (M ++ mpass κ w (L.drop (2 * w))).take (2 * w) = M := by
        rw [List.take_append_of_le_length (by omega)]; exact List.take_of_length_le (by omega)
      have e2 : (M ++ mpass κ w (L.drop (2 * w))).drop (2 * w) = mpass κ w (L.drop (2 * w)) := by
        rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
      rw [sc_cons κ (by omega) hne, e1, e2]
      exact ⟨hm, ih'⟩

theorem mpass_step (κ) {w : Nat} (hw : 1 ≤ w) (L : List Std.U32) {lo mid hi : Nat}
    (hlo : lo < L.length) (hmid : mid = min (lo + w) L.length) (hhi : hi = min (mid + w) L.length) :
    mpass κ w (L.drop lo) =
      List.merge (seg L lo mid) (seg L mid hi) (leB κ) ++ mpass κ w (L.drop hi) := by
  have hne : L.drop lo ≠ [] := by
    intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
  rw [mpass_cons κ hw hne]
  have e1 : (L.drop lo).take w = seg L lo mid := by
    simp only [seg]
    by_cases hc : lo + w ≤ L.length
    · rw [show mid = lo + w by omega, show lo + w - lo = w by omega]
    · rw [show mid = L.length by omega, List.take_of_length_le (by simp only [List.length_drop]; omega),
        List.take_of_length_le (by simp only [List.length_drop]; omega)]
  have e2 : ((L.drop lo).drop w).take w = seg L mid hi := by
    simp only [seg]
    rw [List.drop_drop]
    by_cases hc : lo + w ≤ L.length
    · rw [show mid = lo + w by omega]
      by_cases hc2 : lo + w + w ≤ L.length
      · rw [show hi = lo + w + w by omega, show lo + w + w - (lo + w) = w by omega]
      · rw [show hi = L.length by omega, List.take_of_length_le (by simp only [List.length_drop]; omega),
          List.take_of_length_le (by simp only [List.length_drop]; omega)]
    · rw [List.drop_of_length_le (by omega), show mid = L.length by omega,
        List.drop_of_length_le (by omega)]
      simp
  have e3 : (L.drop lo).drop (2 * w) = L.drop hi := by
    rw [List.drop_drop]
    by_cases hc : lo + w + w ≤ L.length
    · rw [show hi = lo + w + w by omega, show lo + 2 * w = lo + w + w by omega]
    · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
  rw [e1, e2, e3]

/-- The middle loop of `merge_sort` appends the merges of the pairs of chunks from `lo` on. -/
theorem merge_mid_spec (ks : build_index.Keys) (by_key : Bool) (κ : Std.U32 → List Nat)
    (D : Std.U32 → Prop)
    (hb : ∀ a b, D a → D b → build_index.before ks by_key a b = ok (decide (κ a < κ b)))
    (src : alloc.vec.Vec Std.U32) (hD : ∀ x ∈ src.val, D x) (hsm : src.length ≤ Std.Usize.max)
    (n w : Std.Usize) (hn : n.val = src.length) (hw : 1 ≤ w.val)
    (dst : alloc.vec.Vec Std.U32) (lo : Std.Usize) (hlo : lo.val ≤ n.val) (hdst : dst.length ≤ lo.val) :
    build_index.merge_sort_loop0_loop0 ks by_key n src w dst lo ⦃ r =>
      r.val = dst.val ++ mpass κ w.val (src.val.drop lo.val) ⦄ := by
  rw [build_index.merge_sort_loop0_loop0.eq_1]
  have hsl : src.length = src.val.length := rfl
  split
  · rename_i hlt
    have hlt' : lo.val < n.val := by scalar_tac
    obtain ⟨i, hi, hiv⟩ := of_spec (Usize.sub_spec (x := n) (y := lo) (by scalar_tac))
    rw [hi, bind_ok]
    obtain ⟨mid, hmid, hmidv⟩ : ∃ mid : Std.Usize, (if w < i then lo + w else ok n) = ok mid ∧
        mid.val = min (lo.val + w.val) n.val := by
      split
      · rename_i hc
        obtain ⟨m, hm, hmv⟩ := of_spec (Usize.add_spec (x := lo) (y := w) (by scalar_tac))
        exact ⟨m, hm, by scalar_tac⟩
      · exact ⟨n, rfl, by scalar_tac⟩
    rw [hmid, bind_ok]
    obtain ⟨i1, hi1, hi1v⟩ := of_spec (Usize.sub_spec (x := n) (y := mid) (by scalar_tac))
    rw [hi1, bind_ok]
    obtain ⟨hh, hhe, hhv⟩ : ∃ hh : Std.Usize, (if w < i1 then mid + w else ok n) = ok hh ∧
        hh.val = min (mid.val + w.val) n.val := by
      split
      · rename_i hc
        obtain ⟨m, hm, hmv⟩ := of_spec (Usize.add_spec (x := mid) (y := w) (by scalar_tac))
        exact ⟨m, hm, by scalar_tac⟩
      · exact ⟨n, rfl, by scalar_tac⟩
    rw [hhe, bind_ok]
    have hmidn : mid.val ≤ n.val := by omega
    have hhin : hh.val ≤ n.val := by omega
    have hmh : mid.val ≤ hh.val := by omega
    obtain ⟨dst1, hd1, hd1v⟩ := of_spec (merge_inner_spec ks by_key κ D hb src hD hsm mid hh (by omega) (by omega)
      dst lo mid (by omega) hmh (by simp only [hsl] at *; omega))
    rw [hd1, bind_ok]
    have hnv : n.val = src.val.length := hn
    have hlen1 : dst1.val.length = dst.val.length + (hh.val - lo.val) := by
      rw [hd1v, List.length_append, List.length_merge, seg_length _ (by omega), seg_length _ (by omega)]
      omega
    have hrec := merge_mid_spec ks by_key κ D hb src hD hsm n w hn hw dst1 hh hhin
      (by simp only [alloc.vec.Vec.length] at *; omega)
    apply WP.spec_mono hrec
    intro r hr
    rw [hr, hd1v, List.append_assoc, mpass_step κ hw src.val (lo := lo.val) (mid := mid.val) (hi := hh.val) (by omega) (by rw [← hnv]; exact hmidv)
      (by rw [← hnv]; exact hhv)]
  · rename_i hlt
    simp only [WP.spec_ok]
    have : lo.val = src.val.length := by scalar_tac
    rw [this, List.drop_length, mpass_nil, List.append_nil]
termination_by n.val - lo.val
decreasing_by all_goals omega

/-- The outer loop of `merge_sort`: from chunks of width `w` sorted, it returns a permutation that
    is sorted. -/
theorem merge_outer_spec (ks : build_index.Keys) (by_key : Bool) (κ : Std.U32 → List Nat)
    (D : Std.U32 → Prop)
    (hb : ∀ a b, D a → D b → build_index.before ks by_key a b = ok (decide (κ a < κ b)))
    (n : Std.Usize) (hnm : n.val ≤ Std.Usize.max) (orig : List Std.U32) (hD : ∀ x ∈ orig, D x)
    (src : alloc.vec.Vec Std.U32) (w : Std.Usize) (hn : n.val = src.length) (hw : 1 ≤ w.val)
    (hperm : src.val.Perm orig) (hsc : SortedChunks κ w.val src.val) :
    build_index.merge_sort_loop0 ks by_key n src w ⦃ r =>
      r.val.Perm orig ∧ List.Pairwise (fun a b => leB κ a b = true) r.val ⦄ := by
  rw [build_index.merge_sort_loop0.eq_1]
  have hsl : src.length = src.val.length := rfl
  have hsD : ∀ x ∈ src.val, D x := fun x hx => hD x (hperm.subset hx)
  split
  · rename_i hlt
    have hlt' : w.val < n.val := by scalar_tac
    simp only [with_capacity_eq_new]
    have hmid := merge_mid_spec ks by_key κ D hb src hsD (by omega) n w hn hw
      (alloc.vec.Vec.new Std.U32) 0#usize (by simp) (by simp [alloc.vec.Vec.new, alloc.vec.Vec.length])
    obtain ⟨dst1, hd1, hd1v⟩ := of_spec hmid
    rw [hd1, bind_ok]
    have hnew : (alloc.vec.Vec.new Std.U32).val = [] := rfl
    have h0 : (0#usize).val = 0 := rfl
    rw [hnew, h0, List.drop_zero, List.nil_append] at hd1v
    have hlen1 : dst1.val.length = n.val := by
      rw [hd1v, mpass_length κ hw _ _ rfl]; omega
    have hperm1 : dst1.val.Perm orig := by
      rw [hd1v]; exact (mpass_perm κ hw _ _ rfl).trans hperm
    have hsc1 : SortedChunks κ (2 * w.val) dst1.val := by
      rw [hd1v]; exact sc_mpass κ hw _ _ rfl hsc
    obtain ⟨i, hi, hiv⟩ := of_spec (Usize.sub_spec (x := n) (y := w) (by scalar_tac))
    rw [hi, bind_ok]
    split
    · rename_i hc
      obtain ⟨w1, hw1, hw1v⟩ := of_spec (Usize.add_spec (x := w) (y := w) (by scalar_tac))
      rw [hw1, bind_ok]
      exact merge_outer_spec ks by_key κ D hb n hnm orig hD dst1 w1 (by simp only [alloc.vec.Vec.length]; omega)
        (by omega) hperm1 (by rw [show w1.val = 2 * w.val by omega]; exact hsc1)
    · rename_i hc
      exact merge_outer_spec ks by_key κ D hb n hnm orig hD dst1 n (by simp only [alloc.vec.Vec.length]; omega)
        (by omega) hperm1 (by
          have h2 : dst1.val.length ≤ 2 * w.val := by scalar_tac
          have h3 := (sc_whole κ (by omega) h2).mp hsc1
          exact (sc_whole κ (by omega) (by omega)).mpr h3)
  · rename_i hlt
    simp only [WP.spec_ok]
    refine ⟨hperm, (sc_whole κ hw (by scalar_tac)).mp hsc⟩
termination_by n.val - w.val
decreasing_by all_goals scalar_decr_tac

/-- `merge_sort` returns a permutation of its input sorted by `leB κ`, when `before` agrees with
    `κ a < κ b` on the elements. -/
theorem merge_sort_spec (ks : build_index.Keys) (by_key : Bool) (κ : Std.U32 → List Nat)
    (D : Std.U32 → Prop)
    (hb : ∀ a b, D a → D b → build_index.before ks by_key a b = ok (decide (κ a < κ b)))
    (v : alloc.vec.Vec Std.U32) (hD : ∀ x ∈ v.val, D x) :
    build_index.merge_sort v ks by_key ⦃ r =>
      r.val.Perm v.val ∧ List.Pairwise (fun a b => leB κ a b = true) r.val ⦄ := by
  unfold build_index.merge_sort
  have hlen : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
  have hm : v.val.length ≤ Std.Usize.max := by
    have := v.property; scalar_tac
  refine merge_outer_spec ks by_key κ D hb _ (by rw [hlen]; exact hm) v.val hD v 1#usize
    hlen (by simp) (List.Perm.refl _) (sc_one κ _ _ rfl)

/-- `merge_sort` by key bytes: the result is a permutation of the input, in the order of the key
    views, for items of a `KeysOK` set. -/
theorem merge_sort_spec_key {ks : build_index.Keys} (h : KeysOK ks) (v : alloc.vec.Vec Std.U32)
    (hv : ∀ x ∈ v.val, x.val < ni ks) :
    build_index.merge_sort v ks true ⦃ r => r.val.Perm v.val ∧
      List.Pairwise (fun a b => ¬ kview (ib ks.buf ks.off b.val) < kview (ib ks.buf ks.off a.val)) r.val ⦄ := by
  have hb : ∀ a b : Std.U32, a.val < ni ks → b.val < ni ks → build_index.before ks true a b =
      ok (decide (kview (ib ks.buf ks.off a.val) < kview (ib ks.buf ks.off b.val))) := by
    intro a b ha hb
    obtain ⟨r, hr, hrp⟩ := of_spec (item_cmp_spec h a b ha hb)
    unfold build_index.before
    simp only [ite_true, hr, bind_ok]
    congr 1
    apply decide_eq_decide.mpr
    rw [← cmpN_eq_zero, ← hrp]
    constructor
    · intro e; rw [e]; rfl
    · intro e; exact UScalar.eq_of_val_eq e
  apply WP.spec_mono (merge_sort_spec ks true (fun x => kview (ib ks.buf ks.off x.val))
    (fun x => x.val < ni ks) hb v hv)
  intro r ⟨hp, hs⟩
  refine ⟨hp, hs.imp (fun {a b} hab => ?_)⟩
  simpa [leB] using hab

/-- `merge_sort` by number: the result is a permutation of the input in increasing order. -/
theorem merge_sort_spec_num (ks : build_index.Keys) (v : alloc.vec.Vec Std.U32) :
    build_index.merge_sort v ks false ⦃ r => r.val.Perm v.val ∧
      List.Pairwise (fun a b => a.val ≤ b.val) r.val ⦄ := by
  have hb : ∀ a b : Std.U32, True → True → build_index.before ks false a b =
      ok (decide ([a.val] < [b.val])) := by
    intro a b _ _
    unfold build_index.before
    simp only [Bool.false_eq_true, ite_false, ok.injEq]
    simp [UScalar.lt_equiv, List.cons_lt_cons_iff]
  apply WP.spec_mono (merge_sort_spec ks false (fun x => [x.val]) (fun _ => True) hb v (fun _ _ => trivial))
  intro r ⟨hp, hs⟩
  refine ⟨hp, hs.imp (fun {a b} hab => ?_)⟩
  simp only [leB, Bool.not_eq_true', decide_eq_false_iff_not, List.cons_lt_cons_iff] at hab
  simp at hab
  omega

/-! ### `sort_run` -/

theorem set_mid {α : Type} (T : List α) (s a : α) (U : List α) :
    (T ++ s :: U).set T.length a = T ++ a :: U := by
  induction T with
  | nil => simp
  | cons t T ih => simp [ih]

theorem set_mid' {α : Type} (T : List α) (s a : α) (U : List α) (j : Nat) (hj : T.length = j) :
    (T ++ s :: U).set j a = T ++ a :: U := by
  subst hj; exact set_mid T s a U

theorem shift_eq {α : Type} (A R : List α) (j k : Nat) (hk : k < A.length) (hj : j = k + 1)
    (hj1 : j - 1 < A.length) :
    A.take j ++ A[j - 1] :: (A.drop j ++ R) = A.take k ++ A[k] :: (A.drop k ++ R) := by
  subst hj
  have e1 : A.take (k + 1) = A.take k ++ [A[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
  have e2 : A.drop k = A[k] :: A.drop (k + 1) := List.drop_eq_getElem_cons hk
  have e3 : A[k + 1 - 1]'hj1 = A[k] := by simp
  rw [e3, e1, e2]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- The inner loop of the insertion sort of `sort_run` shifts the elements of `A` above `x` one
    place up, from position `j` down; the vector is `A.take j ++ s :: (A.drop j ++ R)`. -/
theorem sort_inner_spec (A R : List Std.U32) (x : Std.U32) (j : Std.Usize)
    (v : alloc.vec.Vec Std.U32) (s : Std.U32) (hjl : j.val ≤ A.length)
    (hv : v.val = A.take j.val ++ s :: (A.drop j.val ++ R)) :
    build_index.sort_run_loop0_loop0 v x j ⦃ r =>
      ∃ (j' : Nat) (s' : Std.U32), j' ≤ j.val ∧ r.2.val = j' ∧
        r.1.val = A.take j' ++ s' :: (A.drop j' ++ R) ∧
        (0 < j' → ∀ h : j' - 1 < A.length, A[j' - 1] ≤ x) ∧
        ∀ k (hk : k < A.length), j' ≤ k → k < j.val → x < A[k] ⦄ := by
  rw [build_index.sort_run_loop0_loop0.eq_1]
  have hvl : v.val.length = A.length + 1 + R.length := by
    rw [hv]; simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]; omega
  split
  · rename_i hj0
    have hj0' : 0 < j.val := by scalar_tac
    obtain ⟨i, hi, hiv⟩ := of_spec (Usize.sub_spec (x := j) (y := 1#usize) (by scalar_tac))
    rw [hi, bind_ok]
    have hij : i.val = j.val - 1 := by scalar_tac
    have hge : v.val[i.val]'(by omega) = A[j.val - 1]'(by omega) := by
      have : v.val[i.val]'(by omega) = (A.take j.val)[i.val]'(by simp; omega) := by
        simp only [hv]; rw [List.getElem_append_left]
      rw [this, List.getElem_take]; congr 1
    rw [idx_some (List.getElem?_eq_getElem (by omega))]
    simp only [bind_ok]
    split
    · rename_i hgt
      have hgt' : x < A[j.val - 1]'(by omega) := by
        rw [← hge]; scalar_tac
      rw [idx_mut_of (by have : v.length = v.val.length := rfl; omega)]
      simp only [bind_ok]
      show WP.spec (build_index.sort_run_loop0_loop0 (alloc.vec.Vec.set v j (v.val[i.val]'(by omega))) x i) _
      have hjA : (A.take j.val).length = j.val := by simp; omega
      have hset : (alloc.vec.Vec.set v j (v.val[i.val]'(by omega))).val =
          A.take i.val ++ A[i.val]'(by omega) :: (A.drop i.val ++ R) := by
        rw [alloc.vec.Vec.set_val_eq, hge, hv, set_mid' _ _ _ _ _ hjA]
        exact shift_eq A R j.val i.val (by omega) (by omega) (by omega)
      refine WP.spec_mono (sort_inner_spec A R x i _ A[i.val] (by omega) hset) (fun r hr => ?_)
      obtain ⟨j', s', hj', hr2, hr1, hx1, hx2⟩ := hr
      refine ⟨j', s', by omega, hr2, hr1, hx1, fun k hk hk1 hk2 => ?_⟩
      rcases Nat.lt_or_ge k i.val with h | h
      · exact hx2 k hk hk1 h
      · have : k = j.val - 1 := by omega
        subst this; exact hgt'
    · rename_i hgt
      simp only [WP.spec_ok]
      refine ⟨j.val, s, le_refl _, rfl, hv, fun h hh => ?_, fun k hk h1 h2 => by omega⟩
      have h2 : v.val[i.val]'(by omega) ≤ x := by simpa using hgt
      rw [hge] at h2; exact h2
  · rename_i hj0
    simp only [WP.spec_ok]
    refine ⟨j.val, s, le_refl _, rfl, hv, fun h => ?_, fun k hk h1 h2 => by omega⟩
    exfalso; scalar_tac
termination_by j.val
decreasing_by all_goals scalar_decr_tac

theorem insert_sorted (S : List Std.U32) (x : Std.U32) (j : Nat)
    (hS : List.Pairwise (fun a b => a.val ≤ b.val) S) (hj : j ≤ S.length)
    (h1 : 0 < j → ∀ h : j - 1 < S.length, S[j - 1] ≤ x)
    (h2 : ∀ k (hk : k < S.length), j ≤ k → x < S[k]) :
    List.Pairwise (fun a b => a.val ≤ b.val) (S.take j ++ x :: S.drop j) := by
  have hS' := hS
  rw [← List.take_append_drop j S, List.pairwise_append] at hS'
  obtain ⟨ht, hd, hcross⟩ := hS'
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨ht, ⟨fun b hb => ?_, hd⟩, fun a ha b hb => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
    simp only [List.length_drop] at hk
    have := h2 (j + k) (by omega) (by omega)
    have e : (S.drop j)[k] = S[j + k] := List.getElem_drop ..
    rw [e]
    scalar_tac
  · rcases List.mem_cons.mp hb with rfl | hb
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
      simp only [List.length_take] at hk
      have hj : 0 < j := by omega
      have hjl : j - 1 < S.length := by omega
      have h3 := h1 hj hjl
      have h4 : (S.take j)[k].val ≤ S[j - 1].val := by
        rcases Nat.lt_or_ge k (j - 1) with h | h
        · have := List.pairwise_iff_getElem.mp (List.Pairwise.sublist (List.take_sublist j S) hS)
          have h5 := this k (j - 1) (by simp only [List.length_take]; omega) (by simp only [List.length_take]; omega) (by omega)
          simpa [List.getElem_take] using h5
        · have : k = j - 1 := by omega
          subst this; simp
      scalar_tac
    · exact hcross a ha b hb

theorem usize_succ_le (n i : Std.Usize) (h : i.val < n.val) :
    i.val + (1#usize).val ≤ Std.Usize.max := by scalar_tac

theorem vec_set_length (v : alloc.vec.Vec Std.U32) (i : Std.Usize) (x : Std.U32) :
    (alloc.vec.Vec.set v i x).length = v.length := by
  simp [alloc.vec.Vec.length, alloc.vec.Vec.set_val_eq]

theorem sort_outer_spec (n : Std.Usize) (i : Std.Usize) (v : alloc.vec.Vec Std.U32)
    (hn : n.val = v.length) (S R : List Std.U32) (hv : v.val = S ++ R)
    (hS : List.Pairwise (fun a b => a.val ≤ b.val) S) (hlen : S.length = min i.val n.val) :
    build_index.sort_run_loop0 n v i ⦃ r =>
      r.val.Perm v.val ∧ List.Pairwise (fun a b => a.val ≤ b.val) r.val ⦄ := by
  rw [build_index.sort_run_loop0.eq_1]
  have hvl : v.length = v.val.length := rfl
  split
  · rename_i hlt
    have hlt' : i.val < n.val := by simpa [UScalar.lt_equiv] using hlt
    have himax := usize_succ_le n i hlt'
    have hSl : S.length = i.val := by omega
    obtain ⟨x', R', rfl⟩ : ∃ x' R', R = x' :: R' := by
      cases R with
      | nil => simp only [hv, List.append_nil] at hvl; omega
      | cons a b => exact ⟨a, b, rfl⟩
    have hx : v.val[i.val]'(by omega) = x' := by
      simp only [hv]; rw [List.getElem_append_right (by omega)]; simp [hSl]
    rw [idx_some (List.getElem?_eq_getElem (by omega))]
    simp only [bind_ok]
    have hvi : v.val = S.take i.val ++ x' :: (S.drop i.val ++ R') := by
      rw [hv, ← hSl, List.take_length, List.drop_length]; simp
    rw [hx] at *
    obtain ⟨⟨v1, jj⟩, hrun, j', s', hj', hr2, hr1, hx1, hx2⟩ :=
      of_spec (sort_inner_spec S R' x' i v x' (by omega) hvi)
    simp only [hrun, bind_ok]
    show WP.spec (do
      let (_, index_mut_back) ← alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 jj
      let i1 ← i + 1#usize
      build_index.sort_run_loop0 n (index_mut_back x') i1) _
    have hv1l : v1.length = v.length := by
      simp only [alloc.vec.Vec.length, hr1, hv, List.length_append, List.length_take, List.length_cons,
        List.length_drop]; omega
    have hjj : jj.val = j' := hr2
    rw [idx_mut_of (by omega)]
    simp only [bind_ok]
    show WP.spec (do
      let i1 ← i + 1#usize
      build_index.sort_run_loop0 n (alloc.vec.Vec.set v1 jj x') i1) _
    obtain ⟨i1, hi1, hi1v⟩ := of_spec (Usize.add_spec (x := i) (y := 1#usize) himax)
    rw [hi1, bind_ok]
    have hsetv : (alloc.vec.Vec.set v1 jj x').val = (S.take j' ++ x' :: S.drop j') ++ R' := by
      rw [alloc.vec.Vec.set_val_eq]
      have hT : (S.take j').length = jj.val := by simp [hjj]; omega
      have hr1' : v1.val = S.take j' ++ s' :: (S.drop j' ++ R') := hr1
      rw [hr1', set_mid' _ _ _ _ _ hT]
      simp
    have hsorted := insert_sorted S x' j' hS (by omega) hx1 (fun k hk h1 => hx2 k hk h1 (by omega))
    have hperm1 : ((S.take j' ++ x' :: S.drop j') ++ R').Perm v.val := by
      rw [hv]
      have : (S.take j' ++ x' :: S.drop j').Perm (x' :: S) := by
        refine List.perm_middle.trans ?_
        rw [List.take_append_drop]
      exact (this.append_right R').trans List.perm_middle.symm
    have hi1v' : i1.val = i.val + 1 := by rw [hi1v]; rfl
    refine WP.spec_mono (sort_outer_spec n i1 (alloc.vec.Vec.set v1 jj x') (by rw [hn, vec_set_length, hv1l])
      (S.take j' ++ x' :: S.drop j') R' hsetv hsorted ?_) (fun r hr => ⟨hr.1.trans ?_, hr.2⟩)
    · simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
      omega
    · rw [hsetv]; exact hperm1
  · rename_i hlt
    simp only [WP.spec_ok]
    refine ⟨List.Perm.refl _, ?_⟩
    have : R = [] := by
      have : v.val.length = S.length + R.length := by rw [hv]; simp
      have hh : R.length = 0 := by
        have hlt2 : ¬ i.val < n.val := fun h => hlt ((UScalar.lt_equiv i n).mpr h)
        have := hvl; omega
      exact List.length_eq_zero_iff.mp hh
    subst this; simpa [hv] using hS

/-- `sort_run` returns a permutation of the run sorted by increasing id. -/
theorem sort_run_spec (v : alloc.vec.Vec Std.U32) (ks : build_index.Keys) :
    build_index.sort_run v ks ⦃ r => r.val.Perm v.val ∧
      List.Pairwise (fun a b => a.val ≤ b.val) r.val ⦄ := by
  unfold build_index.sort_run
  have hlen : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
  dsimp only
  split
  · exact merge_sort_spec_num ks v
  · rename_i hn
    have hn' : (alloc.vec.Vec.len v).val = v.length := hlen
    refine sort_outer_spec _ 1#usize v hn' (v.val.take 1) (v.val.drop 1) (List.take_append_drop 1 v.val).symm
      ?_ ?_
    · cases hv : v.val with
      | nil => simp
      | cons a b => simp
    · simp only [List.length_take]
      have : (1#usize).val = 1 := rfl
      omega

end KernelProofs.IndexBuild
