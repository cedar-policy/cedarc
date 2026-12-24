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

import CedarxProofs.IndexDedup

/-!
# `closure` finds the whole ancestor set

`closure ent item_id pst ne ks` computes, for each id `i` of an entity, the ids reachable from the
parents of that entity through the parents of the entities of the ids reached. This file proves
that the run it stores for `i` is exactly that set, sorted, and that it does not fail except for the
size limit `TooLarge`.

* `Reach i x`: `x` is an id below `n` reached from `i`.
* `visit_loop_spec`: `visit_parents` marks every parent id below `mark.len` and pushes each newly
  marked id on `stack` and `anc`.
* `search_spec`: when the search returns `true`, the ids marked by `me` are exactly `Reach i`, and
  they are the elements of `anc`, without repetition.
* `closure_complete`: `closure` returns the runs, or `TooLarge`.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed

namespace CedarxProofs.IndexBuild

open CedarxProofs.Index

theorem lt_usize_max64 (hplat : System.Platform.numBits = 64) (x : Nat) (h : x < 2^63) :
    x < Std.Usize.max := by
  rw [usize_max_of_64 hplat]; omega

/-- One step of `visit_parents_loop`: the parent `q` is marked by `me` if it is below `mark.len`;
    `new` holds `q` (as a `u32`) if it was not marked before. -/
theorem visit_one (hplat : System.Platform.numBits = 64) (me : Std.U32) (mark stack anc : alloc.vec.Vec Std.U32) (q : Std.Usize)
    (hstack : stack.length < 2^62) (hanc : anc.length < 2^62) (hq : q.val < 2^32) :
    (do
      if q < alloc.vec.Vec.len mark then
        do
        let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) mark q
        if i2 != me then
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) mark q
          let anc2 ← alloc.vec.Vec.push anc (UScalar.cast .U32 q)
          let stack2 ← alloc.vec.Vec.push stack (UScalar.cast .U32 q)
          ok (index_mut_back me, stack2, anc2)
        else ok (mark, stack, anc)
      else ok (mark, stack, anc)) ⦃ r =>
      ∃ new : List Std.U32, r.2.2.val = anc.val ++ new ∧ r.2.1.val = stack.val ++ new ∧
        r.1.length = mark.length ∧
        (∀ y, y ≠ q.val → gv r.1 y = gv mark y) ∧
        (q.val < mark.length → gv r.1 q.val = me.val) ∧
        (∀ x, new = [x] → x.val = q.val) ∧ new.length ≤ 1 ∧
        (new = [] ↔ ¬ (q.val < mark.length ∧ gv mark q.val ≠ me.val)) ⦄ := by
  have hml : mark.length = mark.val.length := rfl
  have hcq : (UScalar.cast .U32 q).val = q.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt hq
  by_cases h1 : q.val < mark.length
  · have h1' : q < alloc.vec.Vec.len mark := by
      rw [UScalar.lt_equiv]; simpa [alloc.vec.Vec.len] using h1
    rw [ite_eq_left h1']
    have hqm : q.val < mark.val.length := by omega
    rw [idx_some (List.getElem?_eq_getElem hqm)]
    simp only [bind_ok]
    have hev : (mark.val[q.val]'hqm).val = gv mark q.val := (gv_eq_getElem mark _ hqm).symm
    by_cases h2 : mark.val[q.val]'hqm = me
    · have h2' : ¬ (mark.val[q.val]'hqm != me) = true := by simp [h2]
      rw [ite_eq_right h2']
      simp only [WP.spec_ok]
      refine ⟨[], by simp, by simp, trivial, fun y _ => trivial, fun _ => ?_, by simp, by simp, ?_⟩
      · rw [← hev, h2]
      · simp only [true_iff, not_and, not_not]; intro _; rw [← hev, h2]
    · have h2' : (mark.val[q.val]'hqm != me) = true := by simpa using h2
      rw [ite_eq_left h2']
      rw [idx_mut_of (by omega)]
      simp only [bind_ok]
      show WP.spec (do
        let anc2 ← anc.push (UScalar.cast .U32 q)
        let stack2 ← stack.push (UScalar.cast .U32 q)
        ok (alloc.vec.Vec.set mark q me, stack2, anc2)) _
      obtain ⟨anc2, hp1, hp1v⟩ := of_spec (alloc.vec.Vec.push_spec anc (UScalar.cast .U32 q)
        (lt_usize_max64 hplat _ (by have : anc.length = anc.val.length := rfl; omega)))
      obtain ⟨stack2, hp2, hp2v⟩ := of_spec (alloc.vec.Vec.push_spec stack (UScalar.cast .U32 q)
        (lt_usize_max64 hplat _ (by have : stack.length = stack.val.length := rfl; omega)))
      rw [hp1, bind_ok, hp2, bind_ok]
      simp only [WP.spec_ok]
      refine ⟨[UScalar.cast .U32 q], hp1v, hp2v, vec_set_length _ _ _, fun y hy => ?_, fun _ => ?_,
        fun x hx => by simp only [List.cons.injEq, and_true] at hx; rw [← hx]; exact hcq, by simp,
        ⟨fun h => by simp at h, fun h => absurd ⟨h1, by rw [← hev]; exact fun e => h2 (UScalar.eq_of_val_eq e)⟩ h⟩⟩
      · rw [gv_set, ite_eq_right (fun h => hy h.1)]
      · rw [gv_set, ite_eq_left ⟨rfl, h1⟩]
  · have h1' : ¬ q < alloc.vec.Vec.len mark := by
      rw [UScalar.lt_equiv]; simpa [alloc.vec.Vec.len] using h1
    rw [ite_eq_right h1']
    simp only [WP.spec_ok]
    exact ⟨[], by simp, by simp, trivial, fun y _ => trivial, fun h => absurd h h1, by simp, by simp,
      by simp [h1]⟩

/-- `visit_parents_loop`: the ids of the parents `t..hi` below `mark.len` are marked by `me`. The
    ones not marked before are appended to `anc` and `stack`, in the same order, without
    repetition. -/
theorem visit_loop_spec (hplat : System.Platform.numBits = 64) (item_id : alloc.vec.Vec Std.U32) (me : Std.U32) (hi : Std.Usize)
    (hhi : hi.val < 2^32) :
    ∀ (k : Nat) (t : Std.Usize) (mark stack anc : alloc.vec.Vec Std.U32), hi.val - t.val = k →
      anc.length + (hi.val - t.val) < 2^62 → stack.length + (hi.val - t.val) < 2^62 →
      mark.length < 2^32 →
      build_index.visit_parents_loop mark stack anc item_id me hi t ⦃ r =>
        ∃ new : List Std.U32, r.2.2.val = anc.val ++ new ∧ r.2.1.val = stack.val ++ new ∧
          r.1.length = mark.length ∧ new.Nodup ∧
          (∀ x ∈ new, x.val < mark.length ∧ gv mark x.val ≠ me.val ∧ gv r.1 x.val = me.val) ∧
          (∀ y < mark.length, gv r.1 y = gv mark y ∨ y ∈ new.map (·.val)) ∧
          (∀ y < mark.length, gv mark y = me.val → gv r.1 y = me.val) ∧
          (∀ t', t.val ≤ t' → t' < hi.val → gv item_id t' < mark.length →
            gv r.1 (gv item_id t') = me.val) ∧
          (∀ x ∈ new, ∃ t', t.val ≤ t' ∧ t' < hi.val ∧ gv item_id t' = x.val) ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t mark stack anc hk hanc hstack hmark
  rw [build_index.visit_parents_loop.eq_1]
  split
  · rename_i hlt
    have hlt' : t.val < hi.val := by simpa [UScalar.lt_equiv] using hlt
    obtain ⟨iv, hiv, hivv⟩ := of_spec (rd_at_spec item_id t)
    rw [hiv, bind_ok]
    simp only [lift, bind_ok]
    have hqv : (UScalar.cast .Usize iv).val = gv item_id t.val := by
      simp only [U32.cast_Usize_val_eq, hivv]; rfl
    obtain ⟨⟨m1, s1, a1⟩, hone, new1, ha1, hs1, hl1, hp3, hp2, hp4, hp5, hp6⟩ :=
      of_spec (visit_one hplat me mark stack anc (UScalar.cast .Usize iv) (by omega) (by omega)
        (by have := toU32_lt iv; simpa using this))
    rw [hone]
    simp only [bind_ok]
    show WP.spec (do
      let t1 ← t + 1#usize
      build_index.visit_parents_loop m1 s1 a1 item_id me hi t1) _
    obtain ⟨t1, ht1, ht1v⟩ := of_spec (Usize.add_spec (x := t) (y := 1#usize) (lt_usize_max64 hplat _ (by omega)))
    rw [ht1, bind_ok]
    have ht1' : t1.val = t.val + 1 := by rw [ht1v]; rfl
    simp only at ha1 hs1 hl1
    have hla1 : a1.length ≤ anc.length + 1 := by
      have : a1.length = a1.val.length := rfl
      have h2 : anc.length = anc.val.length := rfl
      rw [this, ha1, List.length_append]; omega
    have hls1 : s1.length ≤ stack.length + 1 := by
      have : s1.length = s1.val.length := rfl
      have h2 : stack.length = stack.val.length := rfl
      rw [this, hs1, List.length_append]; omega
    refine WP.spec_mono (ih (hi.val - t1.val) (by omega) t1 m1 s1 a1 rfl (by omega) (by omega)
      (by omega)) (fun r hr => ?_)
    obtain ⟨new2, hra, hrs, hrl, hnd2, hmem2, hmono2, hkeep2, hall2, hsrc2⟩ := hr
    have hq : (UScalar.cast .Usize iv).val = gv item_id t.val := hqv
    have hqq : (UScalar.cast .Usize iv).val = gv item_id t.val := hqv
    set q := (UScalar.cast .Usize iv).val with hqdef
    have hcases : new1 = [] ∨ ∃ x, new1 = [x] := by
      cases new1 with
      | nil => exact Or.inl rfl
      | cons a l =>
        right; refine ⟨a, ?_⟩
        have : l.length = 0 := by simp only [List.length_cons] at hp5; omega
        simp [List.length_eq_zero_iff.mp this]
    have hz : ∀ z ∈ new2, z.val ≠ q ∨ ¬ q < mark.length := by
      intro z hz
      by_cases hqm : q < mark.length
      · left; intro e
        have := (hmem2 z hz).2.1
        rw [e, hp2 hqm] at this; exact this rfl
      · right; exact hqm
    have hnew1 : ∀ x ∈ new1, x.val = q ∧ q < mark.length ∧ gv mark q ≠ me.val := by
      intro x hx
      obtain ⟨y, hy⟩ : ∃ y, new1 = [y] := by
        rcases hcases with h | h
        · rw [h] at hx; simp at hx
        · exact h
      have hxy : x = y := by rw [hy] at hx; simpa using hx
      have hne : new1 ≠ [] := by rw [hy]; simp
      have := (not_not.mp (fun h => hne (hp6.mpr h)))
      exact ⟨by rw [hxy]; exact hp4 y hy, this.1, this.2⟩
    have hmark1 : gv m1 q = me.val ∨ ¬ q < mark.length := by
      by_cases hqm : q < mark.length
      · exact Or.inl (hp2 hqm)
      · exact Or.inr hqm
    refine ⟨new1 ++ new2, by rw [hra, ha1, List.append_assoc], by rw [hrs, hs1, List.append_assoc],
      by rw [hrl, hl1], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨?_, hnd2, ?_⟩
      · rcases hcases with h | ⟨x, h⟩
        · rw [h]; exact List.nodup_nil
        · rw [h]; exact List.nodup_singleton x
      · intro x hx z hz' e
        obtain ⟨hx1, hx2, hx3⟩ := hnew1 x hx
        have := hz z hz'
        rw [← e] at this
        rcases this with h | h
        · exact h hx1
        · exact h hx2
    · intro z hz'
      rcases List.mem_append.mp hz' with h | h
      · obtain ⟨h1, h2, h3⟩ := hnew1 z h
        refine ⟨by rw [h1]; exact h2, by rw [h1]; exact h3, ?_⟩
        rw [h1]
        exact hkeep2 q (by rw [hl1]; exact h2) (hp2 h2)
      · obtain ⟨h1, h2, h3⟩ := hmem2 z h
        have hzq : z.val ≠ q ∨ ¬ q < mark.length := hz z h
        have hz1 : z.val < mark.length := by rw [← hl1]; exact h1
        have hzq' : z.val ≠ q := by
          rcases hzq with h | h
          · exact h
          · intro e; exact h (by rw [← e]; exact hz1)
        exact ⟨hz1, by rw [← hp3 z.val hzq']; exact h2, h3⟩
    · intro y hy
      rcases hmono2 y (by rw [hl1]; exact hy) with h | h
      · by_cases hyq : y = q
        · have hq' : q < mark.length := hyq ▸ hy
          rcases hcases with hc | ⟨x, hc⟩
          · left
            have : ¬ (q < mark.length ∧ gv mark q ≠ me.val) := hp6.mp hc
            have hm : gv mark q = me.val := by
              by_contra hh; exact this ⟨hq', hh⟩
            rw [h, hyq, hp2 hq', hm]
          · right
            have := hnew1 x (by rw [hc]; simp)
            exact List.mem_map.mpr ⟨x, List.mem_append_left _ (by rw [hc]; simp), by rw [this.1, hyq]⟩
        · left; rw [h, hp3 y hyq]
      · right; exact List.mem_map.mpr (by
          obtain ⟨x, hx, hxy⟩ := List.mem_map.mp h
          exact ⟨x, List.mem_append_right _ hx, hxy⟩)
    · intro y hy hme
      apply hkeep2 y (by rw [hl1]; exact hy)
      by_cases hyq : y = q
      · rw [hyq]; exact hp2 (hyq ▸ hy)
      · rw [hp3 y hyq]; exact hme
    · intro t' h1 h2 h3
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · subst e
        rw [← hqq] at h3 ⊢
        exact hkeep2 _ (by rw [hl1]; exact h3) (hp2 h3)
      · exact hall2 t' (by rw [ht1']; omega) h2 (by rw [hl1]; exact h3)
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact ⟨t.val, le_refl _, hlt', by rw [← hqq, (hnew1 x h).1]⟩
      · obtain ⟨t', h1, h2, h3⟩ := hsrc2 x h
        exact ⟨t', by omega, h2, h3⟩
  · rename_i hlt
    have : ¬ t.val < hi.val := fun h => hlt ((UScalar.lt_equiv t hi).mpr h)
    simp only [WP.spec_ok]
    refine ⟨[], ?_⟩
    simp
    intro t' h1 h2
    omega

/-! ### The search -/

/-- `x` is an id below `n` reached from the entity of id `i`: a parent of that entity, or a parent
    of the entity of an id reached. -/
inductive Reach (ent item_id pst : alloc.vec.Vec Std.U32) (ne n : Nat) : Nat → Nat → Prop
  | base {i t : Nat} : gv ent i < ne → gv pst (gv ent i) ≤ t → t < gv pst (gv ent i + 1) →
      gv item_id t < n → Reach ent item_id pst ne n i (gv item_id t)
  | step {i y t : Nat} : Reach ent item_id pst ne n i y → gv ent y < ne → gv pst (gv ent y) ≤ t →
      t < gv pst (gv ent y + 1) → gv item_id t < n → Reach ent item_id pst ne n i (gv item_id t)

/-- The state of the search for the ids reached from `i`, marked by `me`. -/
structure SInv (ent item_id pst : alloc.vec.Vec Std.U32) (ne n i : Nat) (me : Std.U32)
    (mark0 mark stack anc : alloc.vec.Vec Std.U32) : Prop where
  mlen : mark.length = n
  chg : ∀ y < n, gv mark y = gv mark0 y ∨ gv mark y = me.val
  nd : anc.val.Nodup
  anc_ok : ∀ x ∈ anc.val, x.val < n ∧ gv mark x.val = me.val ∧ Reach ent item_id pst ne n i x.val
  marked : ∀ y < n, gv mark y = me.val → ∃ x ∈ anc.val, x.val = y
  stk : ∀ x ∈ stack.val, x ∈ anc.val
  expanded : ∀ x ∈ anc.val, x ∉ stack.val → ∀ t, gv ent x.val < ne → gv pst (gv ent x.val) ≤ t →
    t < gv pst (gv ent x.val + 1) → gv item_id t < n → gv mark (gv item_id t) = me.val

theorem SInv.anc_len {ent item_id pst : alloc.vec.Vec Std.U32} {ne n i : Nat} {me : Std.U32}
    {mark0 mark stack anc : alloc.vec.Vec Std.U32} (I : SInv ent item_id pst ne n i me mark0 mark stack anc) :
    anc.length ≤ n := by
  have hinj : Set.InjOn (fun x : Std.U32 => x.val) (anc.val.toFinset : Set Std.U32) := by
    intro a _ b _ e; exact UScalar.eq_of_val_eq e
  have h1 : (anc.val.toFinset.image (fun x : Std.U32 => x.val)).card = anc.val.toFinset.card :=
    Finset.card_image_of_injOn hinj
  have h2 : anc.val.toFinset.image (fun x : Std.U32 => x.val) ⊆ Finset.range n := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (I.anc_ok x (List.mem_toFinset.mp hx)).1
  have h3 := Finset.card_le_card h2
  rw [h1, Finset.card_range, List.toFinset_card_of_nodup I.nd] at h3
  exact h3

/-- `visit_parents` for entity `e`: the loop over `pst[e]..pst[e+1]`. -/
theorem visit_parents_spec (hplat : System.Platform.numBits = 64)
    (mark stack anc item_id pst : alloc.vec.Vec Std.U32) (e : Std.Usize) (me : Std.U32)
    (he : e.val + 1 < 2^32) (hmark : mark.length < 2^32) (hanc : anc.length < 2^32)
    (hstack : stack.length < 2^32) :
    build_index.visit_parents mark stack anc item_id pst e me ⦃ r =>
        ∃ new : List Std.U32, r.2.2.val = anc.val ++ new ∧ r.2.1.val = stack.val ++ new ∧
          r.1.length = mark.length ∧ new.Nodup ∧
          (∀ x ∈ new, x.val < mark.length ∧ gv mark x.val ≠ me.val ∧ gv r.1 x.val = me.val) ∧
          (∀ y < mark.length, gv r.1 y = gv mark y ∨ y ∈ new.map (·.val)) ∧
          (∀ y < mark.length, gv mark y = me.val → gv r.1 y = me.val) ∧
          (∀ t', gv pst e.val ≤ t' → t' < gv pst (e.val + 1) → gv item_id t' < mark.length →
            gv r.1 (gv item_id t') = me.val) ∧
          (∀ x ∈ new, ∃ t', gv pst e.val ≤ t' ∧ t' < gv pst (e.val + 1) ∧ gv item_id t' = x.val) ⦄ := by
  unfold build_index.visit_parents
  obtain ⟨i, hi, hiv⟩ := of_spec (rd_at_spec pst e)
  rw [hi, bind_ok]
  simp only [lift, bind_ok]
  obtain ⟨e1, he1, he1v⟩ := of_spec (Usize.add_spec (x := e) (y := 1#usize) (lt_usize_max64 hplat _ (by omega)))
  rw [he1, bind_ok]
  obtain ⟨i2, hi2, hi2v⟩ := of_spec (rd_at_spec pst e1)
  rw [hi2, bind_ok]
  have he1' : e1.val = e.val + 1 := by rw [he1v]; rfl
  have hlo : (UScalar.cast .Usize i).val = gv pst e.val := by simp only [U32.cast_Usize_val_eq, hiv]; rfl
  have hhi : (UScalar.cast .Usize i2).val = gv pst (e.val + 1) := by
    simp only [U32.cast_Usize_val_eq, hi2v, he1']; rfl
  have hhi32 : (UScalar.cast .Usize i2).val < 2^32 := by rw [hhi]; exact toU32_lt _
  have hsub : (UScalar.cast .Usize i2).val - (UScalar.cast .Usize i).val < 2^32 := by omega
  refine WP.spec_mono (visit_loop_spec hplat item_id me _ hhi32 _ _ mark stack anc rfl (by omega) (by omega) hmark)
    (fun r hr => ?_)
  obtain ⟨new, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hr
  refine ⟨new, h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
  · intro t' ht1 ht2 ht3; rw [hlo] at *; rw [hhi] at *; exact h8 t' (by rw [hlo]; exact ht1) (by rw [hhi]; exact ht2) ht3
  · intro x hx; obtain ⟨t', a1, a2, a3⟩ := h9 x hx; exact ⟨t', by rw [← hlo]; exact a1, by rw [← hhi]; exact a2, a3⟩

/-- The state after popping `p` (the top of `stack`) and visiting the parents of its entity. -/
theorem SInv.visit_step {ent item_id pst : alloc.vec.Vec Std.U32} {ne n i : Nat} {me : Std.U32}
    {mark0 mark stack anc stack1 m1 s2 a1 : alloc.vec.Vec Std.U32} {p : Std.U32} {new : List Std.U32}
    (I : SInv ent item_id pst ne n i me mark0 mark stack anc) (hst : stack.val = stack1.val ++ [p])
    (hpe : gv ent p.val < ne)
    (ha1 : a1.val = anc.val ++ new) (hs2 : s2.val = stack1.val ++ new)
    (hl1 : m1.length = mark.length) (hnd : new.Nodup)
    (hmem : ∀ x ∈ new, x.val < mark.length ∧ gv mark x.val ≠ me.val ∧ gv m1 x.val = me.val)
    (hmono : ∀ y < mark.length, gv m1 y = gv mark y ∨ y ∈ new.map (·.val))
    (hkeep : ∀ y < mark.length, gv mark y = me.val → gv m1 y = me.val)
    (hall : ∀ t', gv pst (gv ent p.val) ≤ t' → t' < gv pst (gv ent p.val + 1) →
      gv item_id t' < mark.length → gv m1 (gv item_id t') = me.val)
    (hsrc : ∀ x ∈ new, ∃ t', gv pst (gv ent p.val) ≤ t' ∧ t' < gv pst (gv ent p.val + 1) ∧
      gv item_id t' = x.val) :
    SInv ent item_id pst ne n i me mark0 m1 s2 a1 := by
  have hmn := I.mlen
  have hpin : p ∈ anc.val := I.stk p (by rw [hst]; simp)
  obtain ⟨hpn, hpmark, hpreach⟩ := I.anc_ok p hpin
  refine ⟨by rw [hl1, hmn], fun y hy => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hmono y (by rw [hmn]; exact hy) with h | h
    · rw [h]; exact I.chg y hy
    · obtain ⟨x, hx, hxy⟩ := List.mem_map.mp h
      right; rw [← hxy]; exact (hmem x hx).2.2
  · rw [ha1, List.nodup_append]
    refine ⟨I.nd, hnd, fun x hx z hz e => ?_⟩
    have h1 := (I.anc_ok x hx).2.1
    have h2 := (hmem z hz).2.1
    rw [← e] at h2; exact h2 h1
  · intro x hx
    rw [ha1] at hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨a, b, c⟩ := I.anc_ok x h
      exact ⟨a, hkeep x.val (by rw [hmn]; exact a) b, c⟩
    · obtain ⟨a, b, c⟩ := hmem x h
      obtain ⟨t', h1, h2, h3⟩ := hsrc x h
      refine ⟨by rw [← hmn]; exact a, c, ?_⟩
      rw [← h3]
      exact Reach.step hpreach hpe h1 h2 (by rw [h3]; omega)
  · intro y hy hm
    rw [ha1]
    rcases hmono y (by rw [hmn]; exact hy) with h | h
    · obtain ⟨x, hx, hxy⟩ := I.marked y hy (by rw [← h]; exact hm)
      exact ⟨x, List.mem_append_left _ hx, hxy⟩
    · obtain ⟨x, hx, hxy⟩ := List.mem_map.mp h
      exact ⟨x, List.mem_append_right _ hx, hxy⟩
  · intro x hx
    rw [hs2] at hx; rw [ha1]
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_append_left _ (I.stk x (by rw [hst]; exact List.mem_append_left _ h))
    · exact List.mem_append_right _ h
  · intro x hx hxs t hte ht1 ht2 ht3
    rw [ha1] at hx
    rw [hs2] at hxs
    have hxnew : x ∉ new := fun h => hxs (List.mem_append_right _ h)
    have hx' : x ∈ anc.val := by
      rcases List.mem_append.mp hx with h | h
      · exact h
      · exact absurd h hxnew
    have hxs1 : x ∉ stack1.val := fun h => hxs (List.mem_append_left _ h)
    by_cases hxp : x = p
    · subst hxp
      exact hall t ht1 ht2 (by rw [hmn]; exact ht3)
    · have hxs' : x ∉ stack.val := by
        rw [hst]; simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hxs1, hxp⟩
      have := I.expanded x hx' hxs' t hte ht1 ht2 ht3
      exact hkeep _ (by rw [hmn]; exact ht3) this

/-- The state after popping `p` when its entity is not below `ne`: nothing is visited. -/
theorem SInv.skip_step {ent item_id pst : alloc.vec.Vec Std.U32} {ne n i : Nat} {me : Std.U32}
    {mark0 mark stack anc stack1 : alloc.vec.Vec Std.U32} {p : Std.U32}
    (I : SInv ent item_id pst ne n i me mark0 mark stack anc) (hst : stack.val = stack1.val ++ [p])
    (hpe : ¬ gv ent p.val < ne) : SInv ent item_id pst ne n i me mark0 mark stack1 anc := by
  refine ⟨I.mlen, I.chg, I.nd, I.anc_ok, I.marked, fun x hx => I.stk x (by rw [hst]; exact List.mem_append_left _ hx), ?_⟩
  intro x hx hxs t hte ht1 ht2 ht3
  by_cases hxp : x = p
  · subst hxp; exact absurd hte hpe
  · have hxs' : x ∉ stack.val := by
      rw [hst]; simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hxs, hxp⟩
    exact I.expanded x hx hxs' t hte ht1 ht2 ht3

/-- The loop of `search`: it pops an id, marks the parents of its entity and pushes the ones not
    marked. At the end the stack is empty, and the ids marked are closed under the parents. -/
theorem search_loop_spec (hplat : System.Platform.numBits = 64)
    (ent item_id pst mark0 : alloc.vec.Vec Std.U32) (ne n i : Nat) (me : Std.U32) (ne' : Std.Usize)
    (hn : n < 2^32) (hne : ne + 1 < 2^32) (hne' : ne'.val = ne) :
    ∀ (k : Nat) (mark stack anc : alloc.vec.Vec Std.U32) (fuel : Std.Usize), fuel.val = k →
      fuel.val ≤ n → ent.length = n → SInv ent item_id pst ne n i me mark0 mark stack anc →
      anc.length + fuel.val = stack.length + n →
      build_index.search_loop mark stack anc ent item_id pst ne' me fuel ⦃ r =>
        SInv ent item_id pst ne n i me mark0 r.1 r.2.1 r.2.2 ∧ r.2.1.length = 0 ∧
          ∃ ext : List Std.U32, r.2.2.val = anc.val ++ ext ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro mark stack anc fuel hk hfuel hent I hcount
  rw [build_index.search_loop.eq_1]
  have hanc := I.anc_len
  have hsl : stack.length = stack.val.length := rfl
  split
  · rename_i hpos
    have hpos' : 0 < stack.val.length := by
      have : 0 < stack.length := by simpa [UScalar.lt_equiv, alloc.vec.Vec.len] using hpos
      omega
    split
    · rename_i hf
      have hf' : 0 < fuel.val := by simpa [UScalar.lt_equiv] using hf
      obtain ⟨fuel1, hfe, hfv⟩ := of_spec (Usize.sub_spec (x := fuel) (y := 1#usize) (by scalar_tac))
      rw [hfe, bind_ok]
      dsimp only
      have hfuel1 : fuel1.val = fuel.val - 1 := by rw [hfv.1]; rfl
      obtain ⟨top, hte, htv⟩ := of_spec (Usize.sub_spec (x := alloc.vec.Vec.len stack) (y := 1#usize)
        (by simp [alloc.vec.Vec.len]; omega))
      rw [hte, bind_ok]
      have htop : top.val = stack.val.length - 1 := by
        rw [htv.1]; simp [alloc.vec.Vec.len]
      have hsl' : stack.val.length = top.val + 1 := by omega
      rw [idx_some (List.getElem?_eq_getElem (by omega))]
      simp only [bind_ok]
      set p := stack.val[top.val]'(by omega) with hpdef
      obtain ⟨stack1, hst1, hst1v⟩ := of_spec (alloc.vec.Vec.truncate_spec alloc.alloc.Global stack top)
      rw [hst1, bind_ok]
      have hstack_eq : stack.val = stack1.val ++ [p] := by
        have hd : stack.val.drop top.val = [p] := by
          rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
        rw [hst1v]
        conv_lhs => rw [← List.take_append_drop top.val stack.val]
        rw [hd]
      have hpin : p ∈ anc.val := I.stk p (List.getElem_mem _)
      obtain ⟨hpn, hpmark, hpreach⟩ := I.anc_ok p hpin
      have hcp : (UScalar.cast .Usize p).val = p.val := by simp only [U32.cast_Usize_val_eq]
      simp only [lift, bind_ok]
      obtain ⟨i3, hi3, hi3v⟩ := of_spec (rd_at_spec ent (UScalar.cast .Usize p))
      rw [hi3, bind_ok]
      have hfv' : (UScalar.cast .Usize i3).val = gv ent p.val := by
        simp only [U32.cast_Usize_val_eq, hi3v, hcp]; rfl
      have hs1l : stack1.val.length + 1 = stack.val.length := by rw [hstack_eq]; simp
      have hstl : stack.length = stack1.val.length + 1 := by rw [hsl]; omega
      have hal : anc.length = anc.val.length := rfl
      have hcount' : anc.val.length + fuel.val = stack1.val.length + 1 + n := by omega
      have hs1len : stack1.length = stack1.val.length := rfl
      split
      · rename_i hfne
        have hfne' : gv ent p.val < ne := by
          rw [← hfv', ← hne']; simpa [UScalar.lt_equiv] using hfne
        obtain ⟨⟨m1, s2, a1⟩, hv, new, ha1, hs2, hl1, hnd, hmem, hmono, hkeep, hall, hsrc⟩ :=
          of_spec (visit_parents_spec hplat mark stack1 anc item_id pst (UScalar.cast .Usize i3) me
            (by rw [hfv']; omega) (by rw [I.mlen]; exact hn) (by omega) (by omega))
        rw [hfv'] at hall hsrc
        rw [hv]
        simp only [bind_ok]
        show WP.spec (build_index.search_loop m1 s2 a1 ent item_id pst ne' me fuel1) _
        have hI1 := I.visit_step hstack_eq hfne' ha1 hs2 hl1 hnd hmem hmono hkeep hall hsrc
        have hlen2 : a1.val.length = anc.val.length + new.length := by rw [ha1]; simp
        have hlen3 : s2.val.length = stack1.val.length + new.length := by rw [hs2]; simp
        have hcnt : a1.length + fuel1.val = s2.length + n := by
          have e1 : a1.length = a1.val.length := rfl
          have e2 : s2.length = s2.val.length := rfl
          omega
        refine WP.spec_mono (ih fuel1.val (by omega) m1 s2 a1 fuel1 rfl (by omega) hent hI1 hcnt)
          (fun r ⟨h1, h2, ext, h3⟩ => ⟨h1, h2, new ++ ext, by rw [h3, ha1, List.append_assoc]⟩)
      · rename_i hfne
        have hfne' : ¬ gv ent p.val < ne := by
          rw [← hfv', ← hne']; simpa [UScalar.lt_equiv] using hfne
        have hI1 := I.skip_step hstack_eq hfne'
        exact ih fuel1.val (by omega) mark stack1 anc fuel1 rfl (by omega) hent hI1 (by omega)
    · rename_i hf
      have hf' : fuel.val = 0 := by
        have : ¬ 0 < fuel.val := fun h => hf ((UScalar.lt_equiv _ _).mpr h)
        omega
      simp only [WP.spec_ok]
      refine ⟨I, ?_, [], by simp⟩
      omega
  · rename_i hpos
    simp only [WP.spec_ok]
    refine ⟨I, ?_, [], by simp⟩
    have : ¬ 0 < stack.length := fun h => hpos (by simpa [UScalar.lt_equiv, alloc.vec.Vec.len] using h)
    omega

/-- `search` from the entity of id `i`, with no id marked by `me`: it returns `true`, the ids marked
    by `me` are the elements of `anc`, without repetition, and they are exactly the ids reached
    from `i` (`Reach`). -/
theorem search_spec (hplat : System.Platform.numBits = 64)
    (mark stack anc ent item_id pst : alloc.vec.Vec Std.U32) (ne n i : Nat) (me : Std.U32)
    (ne' e' : Std.Usize) (hn : n < 2^32) (hne : ne + 1 < 2^32) (hne' : ne'.val = ne)
    (hent : ent.length = n) (hmark : mark.length = n) (hanc : anc.val = [])
    (hfresh : ∀ y < n, gv mark y ≠ me.val) (he : e'.val = gv ent i) (hei : gv ent i < ne) :
    build_index.search mark stack anc ent item_id pst ne' e' me ⦃ r =>
      r.1 = true ∧ SInv ent item_id pst ne n i me mark r.2.1 r.2.2.1 r.2.2.2 ∧
      r.2.2.1.length = 0 ∧ ∀ x, Reach ent item_id pst ne n i x → ∃ y ∈ r.2.2.2.val, y.val = x ⦄ := by
  unfold build_index.search
  have hcl : alloc.vec.Vec.clear alloc.alloc.Global stack = ok (alloc.vec.Vec.from [] (by simp)) := rfl
  rw [hcl, bind_ok]
  have hancl : anc.length = 0 := by
    have : anc.length = anc.val.length := rfl
    rw [hanc] at this; simpa using this
  obtain ⟨⟨m1, s2, a1⟩, hv, new, ha1, hs2, hl1, hnd, hmem, hmono, hkeep, hall, hsrc⟩ :=
    of_spec (visit_parents_spec hplat mark (alloc.vec.Vec.from [] (by simp)) anc item_id pst e' me
      (by rw [he]; omega) (by omega) (by omega) (by simp))
  have hl1 : m1.length = mark.length := hl1
  have ha1 : a1.val = anc.val ++ new := ha1
  have hs2 : s2.val = (alloc.vec.Vec.from ([] : List Std.U32) (by simp)).val ++ new := hs2
  simp only [hv, bind_ok]
  show WP.spec (do
    let (mark2, stack3, anc2) ← build_index.search_loop m1 s2 a1 ent item_id pst ne' me m1.len
    ok (decide (stack3.len = 0#usize), mark2, stack3, anc2)) _
  have hnewv : ∀ x ∈ new, x.val < n ∧ gv m1 x.val = me.val := fun x hx =>
    ⟨by have := (hmem x hx).1; omega, (hmem x hx).2.2⟩
  have hfrom : (alloc.vec.Vec.from ([] : List Std.U32) (by simp)).val = [] := rfl
  have ha1' : a1.val = new := by rw [ha1, hanc]; simp
  have hs2' : s2.val = new := by rw [hs2, hfrom]; simp
  have hI0 : SInv ent item_id pst ne n i me mark m1 s2 a1 := by
    refine ⟨by omega, fun y hy => ?_, by rw [ha1']; exact hnd, fun x hx => ?_, fun y hy hm => ?_,
      fun x hx => ?_, fun x hx hxs => ?_⟩
    · rcases hmono y (by omega) with h | h
      · exact Or.inl h
      · obtain ⟨x, hx, hxy⟩ := List.mem_map.mp h
        right; rw [← hxy]; exact (hmem x hx).2.2
    · rw [ha1'] at hx
      obtain ⟨a, b⟩ := hnewv x hx
      refine ⟨a, b, ?_⟩
      obtain ⟨t', h1, h2, h3⟩ := hsrc x hx
      rw [he] at h1 h2
      rw [← h3]
      exact Reach.base hei h1 h2 (by rw [h3]; exact a)
    · rcases hmono y (by omega) with h | h
      · exact absurd (by rw [← h]; exact hm) (hfresh y hy)
      · obtain ⟨x, hx, hxy⟩ := List.mem_map.mp h
        exact ⟨x, by rw [ha1']; exact hx, hxy⟩
    · rw [hs2'] at hx; rw [ha1']; exact hx
    · exfalso; rw [ha1'] at hx; exact hxs (by rw [hs2']; exact hx)
  have hm1 : m1.length = m1.val.length := rfl
  have hlenv : m1.len.val = m1.length := by simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
  have hmax : m1.len.val ≤ n := by omega
  obtain ⟨⟨mark2, stack3, anc2⟩, hrun, hI, hz, ext, hext⟩ := of_spec
    (search_loop_spec hplat ent item_id pst mark ne n i me ne' hn hne hne' _ m1 s2 a1 m1.len rfl hmax hent hI0
      (by have e1 : a1.length = a1.val.length := rfl
          have e2 : s2.length = s2.val.length := rfl
          rw [ha1'] at e1; rw [hs2'] at e2; omega))
  rw [hrun, bind_ok]
  show WP.spec (ok (decide (stack3.len = 0#usize), mark2, stack3, anc2)) _
  simp only [WP.spec_ok]
  have hsl : stack3.len = 0#usize := by
    apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len]; simpa [alloc.vec.Vec.length] using hz
  refine ⟨by simp [hsl], hI, hz, ?_⟩
  have hanc2 : anc2.val = new ++ ext := by rw [hext, ha1']
  have hnone : ∀ x, ¬ x ∈ stack3.val := by
    intro x hx
    have : stack3.val.length = 0 := hz
    rw [List.length_eq_zero_iff.mp this] at hx; simp at hx
  intro x hx
  induction hx with
  | base hi1 h1 h2 h3 =>
    rename_i t
    have hmark1 := hall t (by rw [he]; exact h1) (by rw [he]; exact h2) (by omega)
    rcases hmono (gv item_id t) (by omega) with h | h
    · exact absurd (by rw [← h]; exact hmark1) (hfresh _ h3)
    · obtain ⟨y, hy, hyv⟩ := List.mem_map.mp h
      exact ⟨y, by rw [hanc2]; exact List.mem_append_left _ hy, hyv⟩
  | step hy hi1 h1 h2 h3 ih =>
    rename_i y t
    obtain ⟨z, hz1, hz2⟩ := ih
    have hmark2 := hI.expanded z hz1 (hnone z) t (by rw [hz2]; exact hi1) (by rw [hz2]; exact h1)
      (by rw [hz2]; exact h2) h3
    exact hI.marked _ h3 hmark2

/-! ### `append_run` -/

/-- `append_run_loop` appends the rest of `run` to `ancs` when its ids are all below `mark.len`
    and marked by `me`. -/
theorem append_loop_spec (hplat : System.Platform.numBits = 64) (run mark : alloc.vec.Vec Std.U32)
    (me : Std.U32) (m : Std.Usize) (hm : m.val = run.length) (hmsm : m.val < 2^32)
    (hrun : ∀ x ∈ run.val, x.val < mark.length ∧ gv mark x.val = me.val) :
    ∀ (k : Nat) (ancs : alloc.vec.Vec Std.U32) (j : Std.Usize), m.val - j.val = k →
      j.val ≤ m.val → ancs.length + (m.val - j.val) < 2^62 →
      build_index.append_run_loop ancs run mark me m true j ⦃ r =>
        r.1 = true ∧ r.2.val = ancs.val ++ run.val.drop j.val ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro ancs j hk hj hb
  rw [build_index.append_run_loop.eq_1]
  have hrl : run.length = run.val.length := rfl
  split
  · rename_i hlt
    have hlt' : j.val < m.val := by simpa [UScalar.lt_equiv] using hlt
    rw [ite_eq_left rfl]
    have hjr : j.val < run.val.length := by omega
    rw [idx_some (List.getElem?_eq_getElem hjr)]
    simp only [lift, bind_ok]
    set x := run.val[j.val]'hjr with hx
    obtain ⟨hx1, hx2⟩ := hrun x (List.getElem_mem hjr)
    have hcx : (UScalar.cast .Usize x).val = x.val := by simp only [U32.cast_Usize_val_eq]
    have hlt1 : UScalar.cast .Usize x < alloc.vec.Vec.len mark := by
      rw [UScalar.lt_equiv]; simp only [hcx, alloc.vec.Vec.len]; simpa using hx1
    rw [ite_eq_left hlt1]
    have hmq : x.val < mark.val.length := hx1
    rw [idx_some (List.getElem?_eq_getElem (by rw [hcx]; exact hmq))]
    have hmv : mark.val[(UScalar.cast .Usize x).val]'(by rw [hcx]; exact hmq) = me := by
      have : gv mark x.val = (mark.val[x.val]'hmq).val := gv_eq_getElem mark _ hmq
      apply UScalar.eq_of_val_eq
      simp only [hcx]; rw [← this]; exact hx2
    simp only [bind_ok]
    rw [ite_eq_left (by simpa using hmv)]
    have hal : ancs.length = ancs.val.length := rfl
    obtain ⟨ancs2, hp, hpv⟩ := of_spec (alloc.vec.Vec.push_spec ancs x (lt_usize_max64 hplat _ (by omega)))
    obtain ⟨j1, hj1, hj1v⟩ := of_spec (Usize.add_spec (x := j) (y := 1#usize) (lt_usize_max64 hplat _ (by omega)))
    rw [hp, bind_ok, hj1, bind_ok]
    have hj1' : j1.val = j.val + 1 := by rw [hj1v]; rfl
    show WP.spec (do let j1' ← ok j1; build_index.append_run_loop ancs2 run mark me m true j1') _
    rw [bind_ok]
    refine WP.spec_mono (ih (m.val - j1.val) (by omega) ancs2 j1 rfl (by omega) ?_) (fun r hr => ?_)
    · have e3 : ancs2.length = ancs.length + 1 := by
        have := congrArg List.length hpv; simpa [alloc.vec.Vec.length] using this
      omega
    · refine ⟨hr.1, ?_⟩
      rw [hr.2, hpv, hj1', List.append_assoc]
      congr 1
      rw [List.drop_eq_getElem_cons hjr]; rfl
  · rename_i hlt
    have : ¬ j.val < m.val := fun h => hlt ((UScalar.lt_equiv j m).mpr h)
    simp only [WP.spec_ok]
    refine ⟨by simp, ?_⟩
    rw [List.drop_of_length_le (by omega), List.append_nil]

/-! ### The runs -/

/-- The ancestor run `ancs[s..e)` of id `j`: strictly increasing ids below `n`, exactly the ids
    reached from `j`, and empty when `j` has no entity. -/
def RunP (ent item_id pst : alloc.vec.Vec Std.U32) (ne n : Nat) (ancs : alloc.vec.Vec Std.U32)
    (j s e : Nat) : Prop :=
  s ≤ e ∧ e ≤ ancs.length ∧ (∀ k, s ≤ k → k < e → gv ancs k < n) ∧
  (∀ k, s ≤ k → k + 1 < e → gv ancs k < gv ancs (k + 1)) ∧
  (∀ x, (∃ k, s ≤ k ∧ k < e ∧ gv ancs k = x) ↔ (gv ent j < ne ∧ Reach ent item_id pst ne n j x))

theorem RunP.append {ent item_id pst : alloc.vec.Vec Std.U32} {ne n : Nat} {ancs ancs' : alloc.vec.Vec Std.U32}
    {j s e : Nat} (h : RunP ent item_id pst ne n ancs j s e) (ext : List Std.U32)
    (hv : ancs'.val = ancs.val ++ ext) : RunP ent item_id pst ne n ancs' j s e := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hg : ∀ k, k < e → gv ancs' k = gv ancs k := fun k hk =>
    gv_append ancs ancs' ext hv k (by omega)
  have hl : ancs'.length = ancs.length + ext.length := by
    simp only [alloc.vec.Vec.length, hv, List.length_append]
  refine ⟨h1, by omega, fun k a b => by rw [hg k b]; exact h3 k a b,
    fun k a b => by rw [hg k (by omega), hg (k + 1) b]; exact h4 k a b, fun x => ?_⟩
  rw [← h5 x]
  constructor
  · rintro ⟨k, a, b, c⟩; exact ⟨k, a, b, by rw [← hg k b]; exact c⟩
  · rintro ⟨k, a, b, c⟩; exact ⟨k, a, b, by rw [hg k b]; exact c⟩

/-- The state of `closure_loop` before id `i`: the starts of the runs of the ids below `i` and the
    runs themselves. -/
structure CInv (ent item_id pst : alloc.vec.Vec Std.U32) (ne n i : Nat)
    (anc_start ancs mark : alloc.vec.Vec Std.U32) : Prop where
  as_len : anc_start.length = i
  mark_len : mark.length = n
  marks : ∀ y < n, gv mark y = 2^32 - 1 ∨ gv mark y < i
  anc_small : ancs.length < 2^33
  starts_small : ∀ j < i, gv anc_start j < 2^32
  starts_mono : ∀ j, j + 1 < i → gv anc_start j ≤ gv anc_start (j + 1)
  starts_last : 0 < i → gv anc_start (i - 1) ≤ ancs.length
  runs : ∀ j < i, RunP ent item_id pst ne n ancs j (gv anc_start j)
    (if j + 1 < i then gv anc_start (j + 1) else ancs.length)
  anc0 : i = 0 → ancs.length = 0
  start0 : 0 < i → gv anc_start 0 = 0

/-- Some state of `closure_loop` has more than `u32::MAX` ancestor ids. -/
def CBig (ent item_id pst : alloc.vec.Vec Std.U32) (ne n : Nat) : Prop :=
  ∃ (i : Nat) (anc_start ancs mark : alloc.vec.Vec Std.U32), i ≤ n ∧
    CInv ent item_id pst ne n i anc_start ancs mark ∧ 2^32 - 1 < ancs.length

theorem closure_loop_big (ent item_id pst : alloc.vec.Vec Std.U32) (ne' : Std.Usize) (ks : build_index.Keys)
    (n : Std.Usize) (anc_start ancs mark stack : alloc.vec.Vec Std.U32) (i : Std.Usize) :
    build_index.closure_loop ent item_id pst ne' ks n anc_start ancs mark stack true true i =
      ok (anc_start, ancs, true, true) := by
  rw [build_index.closure_loop.eq_1]
  split <;> simp

/-- The three calls of `closure_loop` for an id `i` whose entity is below `ne`: `search`,
    `sort_run`, `append_run`. The run appended to `ancs` is strictly increasing, below `n`, and
    holds exactly the ids reached from `i`. -/
theorem closure_entity_spec (hplat : System.Platform.numBits = 64)
    (mark stack ancs ent item_id pst : alloc.vec.Vec Std.U32) (ks : build_index.Keys)
    (ne n i : Nat) (ne' e' : Std.Usize) (me : Std.U32)
    (hn : n < 2^32 - 1) (hne : ne + 1 < 2^32) (hne' : ne'.val = ne)
    (hent : ent.length = n) (hmark : mark.length = n) (hancs : ancs.length < 2^33)
    (hfresh : ∀ y < n, gv mark y ≠ me.val) (he : e'.val = gv ent i) (hei : gv ent i < ne) :
    (do
      let (b1, mark2, stack2, anc) ←
        build_index.search mark stack (alloc.vec.Vec.new Std.U32) ent item_id pst ne' e' me
      let (v3, b2) ←
        if b1 = true then
          do
          let run ← build_index.sort_run anc ks
          let (ok3, ancs2) ← build_index.append_run ancs run mark2 me
          ok (ancs2, ok3)
        else ok (ancs, false)
      ok (v3, mark2, stack2, b2)) ⦃ r =>
      r.2.2.2 = true ∧ r.2.1.length = n ∧ (∀ y < n, gv r.2.1 y = gv mark y ∨ gv r.2.1 y = me.val) ∧
      ∃ ext : List Std.U32, r.1.val = ancs.val ++ ext ∧ List.Pairwise (fun a b => a.val < b.val) ext ∧
        (∀ x ∈ ext, x.val < n) ∧ ∀ x, (∃ y ∈ ext, y.val = x) ↔ Reach ent item_id pst ne n i x ⦄ := by
  obtain ⟨⟨b1, m2, s2, a2⟩, hs, hb1, hS, hz, hreach⟩ := of_spec
    (search_spec hplat mark stack (alloc.vec.Vec.new Std.U32) ent item_id pst ne n i me ne' e' (by omega)
      (by omega) hne' hent hmark rfl hfresh he hei)
  have hb1 : b1 = true := hb1
  rw [hs, bind_ok]
  show WP.spec (do
    let (v3, b2) ←
      if b1 = true then
        do
        let run ← build_index.sort_run a2 ks
        let (ok3, ancs2) ← build_index.append_run ancs run m2 me
        ok (ancs2, ok3)
      else ok (ancs, false)
    ok (v3, m2, s2, b2)) _
  rw [ite_eq_left hb1]
  have hS : SInv ent item_id pst ne n i me mark m2 s2 a2 := hS
  obtain ⟨run, hrun, hrp, hrs⟩ := of_spec (sort_run_spec a2 ks)
  rw [hrun, bind_ok]
  unfold build_index.append_run
  dsimp only
  have hrunmem : ∀ x ∈ run.val, x.val < m2.length ∧ gv m2 x.val = me.val := by
    intro x hx
    obtain ⟨h1, h2, -⟩ := hS.anc_ok x (hrp.subset hx)
    exact ⟨by rw [hS.mlen]; exact h1, h2⟩
  have hrl : run.length = a2.length := by
    have := hrp.length_eq; simpa [alloc.vec.Vec.length] using this
  have hal := hS.anc_len
  have hm : (alloc.vec.Vec.len run).val = run.length := by simp [alloc.vec.Vec.len]
  obtain ⟨⟨ok3, ancs2⟩, hap, hok3, hancs2⟩ := of_spec (append_loop_spec hplat run m2 me (alloc.vec.Vec.len run)
    hm (by rw [hm, hrl]; omega) hrunmem _ ancs 0#usize rfl (by simp) (by
      have h0 : (0#usize).val = 0 := rfl
      rw [h0, hm, hrl]; omega))
  rw [hap, bind_ok]
  show WP.spec (do let (v3, b2) ← ok (ancs2, ok3); ok (v3, m2, s2, b2)) _
  rw [bind_ok]
  show WP.spec (ok (ancs2, m2, s2, ok3)) _
  simp only [WP.spec_ok]
  have h0 : (0#usize).val = 0 := rfl
  have hok : ok3 = true := hok3
  rw [h0, List.drop_zero] at hancs2
  have hn2 : m2.length = n := by rw [hS.mlen]
  have hnd := hS.nd
  have hrnd : run.val.Nodup := hrp.nodup_iff.mpr hnd
  refine ⟨hok, hn2, hS.chg, run.val, hancs2, ?_, ?_, ?_⟩
  · have := List.nodup_iff_pairwise_ne.mp hrnd
    exact (this.and hrs).imp (fun {a b} ⟨h1, h2⟩ => by
      have h3 : a.val ≠ b.val := fun e => h1 (UScalar.eq_of_val_eq e)
      omega)
  · intro x hx
    have := (hS.anc_ok x (hrp.subset hx)).1
    exact this
  · intro x
    constructor
    · rintro ⟨y, hy, hyx⟩
      have := (hS.anc_ok y (hrp.subset hy)).2.2
      rw [hyx] at this; exact this
    · intro hx
      obtain ⟨y, hy, hyx⟩ := hreach x hx
      exact ⟨y, hrp.symm.subset hy, hyx⟩

theorem RunP.of_ext {ent item_id pst : alloc.vec.Vec Std.U32} {ne n : Nat}
    {ancs ancs' : alloc.vec.Vec Std.U32} {j : Nat} (ext : List Std.U32)
    (hv : ancs'.val = ancs.val ++ ext) (hp : List.Pairwise (fun a b => a.val < b.val) ext)
    (hlt : ∀ x ∈ ext, x.val < n)
    (hiff : ∀ x, (∃ y ∈ ext, y.val = x) ↔ (gv ent j < ne ∧ Reach ent item_id pst ne n j x)) :
    RunP ent item_id pst ne n ancs' j ancs.length ancs'.length := by
  have hl : ancs'.length = ancs.length + ext.length := by
    simp only [alloc.vec.Vec.length, hv, List.length_append]
  have hg : ∀ k, ancs.length ≤ k → k < ancs'.length → ∃ h : k - ancs.length < ext.length,
      gv ancs' k = (ext[k - ancs.length]'h).val := by
    intro k h1 h2
    have h3 : k - ancs.length < ext.length := by omega
    refine ⟨h3, ?_⟩
    simp only [gv, hv, List.getD_eq_getElem?_getD]
    have : (ancs.val ++ ext)[k]? = ext[k - ancs.length]? := List.getElem?_append_right (by
      have : ancs.length = ancs.val.length := rfl
      omega)
    rw [this, List.getElem?_eq_getElem h3]; rfl
  refine ⟨by omega, le_refl _, fun k h1 h2 => ?_, fun k h1 h2 => ?_, fun x => ?_⟩
  · obtain ⟨h3, h4⟩ := hg k h1 h2
    rw [h4]; exact hlt _ (List.getElem_mem h3)
  · obtain ⟨h3, h4⟩ := hg k h1 (by omega)
    obtain ⟨h5, h6⟩ := hg (k + 1) (by omega) h2
    rw [h4, h6]
    have := List.pairwise_iff_getElem.mp hp (k - ancs.length) (k + 1 - ancs.length) h3 h5 (by omega)
    exact this
  · rw [← hiff x]
    constructor
    · rintro ⟨k, h1, h2, h3⟩
      obtain ⟨h4, h5⟩ := hg k h1 h2
      exact ⟨_, List.getElem_mem h4, by rw [← h3, h5]⟩
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨idx, hidx, hyi⟩ := List.mem_iff_getElem.mp hy
      refine ⟨ancs.length + idx, by omega, by omega, ?_⟩
      obtain ⟨h4, h5⟩ := hg (ancs.length + idx) (by omega) (by omega)
      rw [h5, ← hyx]
      simp only [Nat.add_sub_cancel_left]
      rw [hyi]

/-- One more id in `closure_loop`: its start is pushed on `anc_start`, `ext` is appended to `ancs`. -/
theorem CInv.step {ent item_id pst : alloc.vec.Vec Std.U32} {ne n i : Nat}
    {anc_start ancs mark anc_start2 ancs2 mark2 : alloc.vec.Vec Std.U32}
    (I : CInv ent item_id pst ne n i anc_start ancs mark) (hi : i < n) (hn : n < 2^32)
    (hbig : ancs.length ≤ 2^32 - 1) (x : Std.U32) (hx : x.val = ancs.length)
    (has : anc_start2.val = anc_start.val ++ [x]) (ext : List Std.U32) (hext : ext.length ≤ n)
    (hanc2 : ancs2.val = ancs.val ++ ext) (hp : List.Pairwise (fun a b => a.val < b.val) ext)
    (hlt : ∀ y ∈ ext, y.val < n)
    (hiff : ∀ y, (∃ z ∈ ext, z.val = y) ↔ (gv ent i < ne ∧ Reach ent item_id pst ne n i y))
    (hm2 : mark2.length = n) (hchg : ∀ y < n, gv mark2 y = gv mark y ∨ gv mark2 y = i) :
    CInv ent item_id pst ne n (i + 1) anc_start2 ancs2 mark2 := by
  have hl : ancs2.length = ancs.length + ext.length := by
    simp only [alloc.vec.Vec.length, hanc2, List.length_append]
  have hasl : anc_start2.length = i + 1 := by
    have := I.as_len
    simp only [alloc.vec.Vec.length, has, List.length_append, List.length_singleton] at this ⊢
    omega
  have hg : ∀ j, j < i → gv anc_start2 j = gv anc_start j := fun j hj =>
    gv_append anc_start anc_start2 [x] has j (by rw [I.as_len]; exact hj)
  have hgi : gv anc_start2 i = ancs.length := by
    obtain ⟨y, hy, e⟩ := gv_append_mem anc_start anc_start2 [x] has i (by rw [I.as_len]) (by rw [hasl]; omega)
    simp only [List.mem_singleton] at hy
    rw [e, hy, hx]
  refine ⟨hasl, hm2, fun y hy => ?_, by omega, fun j hj => ?_, fun j hj => ?_, fun _ => ?_, fun j hj => ?_,
    fun h => by omega, fun _ => ?_⟩
  · rcases hchg y hy with h | h
    · rcases I.marks y hy with h' | h'
      · left; rw [h]; exact h'
      · right; omega
    · right; omega
  · rcases Nat.lt_or_ge j i with h | h
    · rw [hg j h]; exact I.starts_small j h
    · have : j = i := by omega
      subst this; rw [hgi]; omega
  · rcases Nat.lt_or_ge (j + 1) i with h | h
    · rw [hg j (by omega), hg (j + 1) h]; exact I.starts_mono j h
    · have : j + 1 = i := by omega
      rw [hg j (by omega), this, hgi]
      have := I.starts_last (by omega)
      rw [show i - 1 = j by omega] at this
      exact this
  · rw [show i + 1 - 1 = i by omega, hgi]; omega
  · rcases Nat.lt_or_ge (j + 1) i with h | h
    · have := I.runs j (by omega)
      rw [ite_eq_left h] at this
      rw [ite_eq_left (by omega), hg j (by omega), hg (j + 1) h]
      exact this.append ext hanc2
    · rcases Nat.lt_or_ge j i with h2 | h2
      · have hji : j + 1 = i := by omega
        have := I.runs j h2
        rw [ite_eq_right (by omega)] at this
        rw [ite_eq_left (by omega), hg j h2, hji, hgi]
        exact this.append ext hanc2
      · have : j = i := by omega
        subst this
        rw [ite_eq_right (by omega), hgi]
        exact RunP.of_ext ext hanc2 hp hlt hiff
  · rcases Nat.eq_zero_or_pos i with h0 | h0
    · have := I.anc0 h0
      rw [h0] at hgi
      rw [hgi]; exact this
    · rw [hg 0 h0]; exact I.start0 h0

theorem pairwise_lt_length (ext : List Std.U32) (n : Nat) (hp : List.Pairwise (fun a b => a.val < b.val) ext)
    (hlt : ∀ x ∈ ext, x.val < n) : ext.length ≤ n := by
  have hnd : ext.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact hp.imp (fun {a b} h e => absurd (congrArg UScalar.val e) (by omega))
  have hinj : Set.InjOn (fun x : Std.U32 => x.val) (ext.toFinset : Set Std.U32) := by
    intro a _ b _ e; exact UScalar.eq_of_val_eq e
  have h1 : (ext.toFinset.image (fun x : Std.U32 => x.val)).card = ext.toFinset.card :=
    Finset.card_image_of_injOn hinj
  have h2 : ext.toFinset.image (fun x : Std.U32 => x.val) ⊆ Finset.range n := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  have h3 := Finset.card_le_card h2
  rw [h1, Finset.card_range, List.toFinset_card_of_nodup hnd] at h3
  exact h3

theorem closure_loop_spec (hplat : System.Platform.numBits = 64)
    (ent item_id pst : alloc.vec.Vec Std.U32) (ks : build_index.Keys) (ne n : Nat)
    (ne' n' : Std.Usize) (hn : n < 2^32 - 1) (hne : ne + 1 < 2^32) (hne' : ne'.val = ne)
    (hn' : n'.val = n) (hent : ent.length = n) :
    ∀ (k : Nat) (i : Std.Usize) (anc_start ancs mark stack : alloc.vec.Vec Std.U32),
      n - i.val = k → i.val ≤ n → CInv ent item_id pst ne n i.val anc_start ancs mark →
      build_index.closure_loop ent item_id pst ne' ks n' anc_start ancs mark stack true false i ⦃ r =>
        (r.2.2.2 = true ∧ CBig ent item_id pst ne n) ∨ (r.2.2.2 = false ∧ r.2.2.1 = true ∧
          ∃ mark', CInv ent item_id pst ne n n r.1 r.2.1 mark') ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i anc_start ancs mark stack hk hi I
  rw [build_index.closure_loop.eq_1]
  split
  · rename_i hlt
    have hlt' : i.val < n := by rw [← hn']; simpa [UScalar.lt_equiv] using hlt
    simp only [ite_true, Bool.false_eq_true, ite_false]
    split
    · rename_i hbig
      simp only [bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := of_spec (Usize.add_spec (x := i) (y := 1#usize) (lt_usize_max64 hplat _ (by omega)))
      rw [hi2]
      simp only [bind_ok]
      have hb := closure_loop_big ent item_id pst ne' ks n' anc_start ancs mark stack i2
      show WP.spec (build_index.closure_loop ent item_id pst ne' ks n' anc_start ancs mark stack true true i2) _
      rw [hb]; simp only [WP.spec_ok]
      refine Or.inl ⟨trivial, i.val, anc_start, ancs, mark, hi, I, ?_⟩
      simpa [build_index.U32MAX, alloc.vec.Vec.len, UScalar.lt_equiv] using hbig
    · rename_i hbig
      have hbig' : ancs.length ≤ 2^32 - 1 := by
        have : ¬ 2^32 - 1 < ancs.length := fun h => hbig (by
          simp only [build_index.U32MAX, alloc.vec.Vec.len, UScalar.lt_equiv]; simpa using h)
        omega
      simp only [lift, bind_ok]
      have hal : ancs.length = ancs.val.length := rfl
      have hcl : (UScalar.cast .U32 ancs.len).val = ancs.length := by
        simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, alloc.vec.Vec.len]
        exact Nat.mod_eq_of_lt (by simp; omega)
      obtain ⟨as2, hp, hpv⟩ := of_spec (alloc.vec.Vec.push_spec anc_start (UScalar.cast .U32 ancs.len)
        (lt_usize_max64 hplat _ (by have := I.as_len; have h2 : anc_start.length = anc_start.val.length := rfl; omega)))
      rw [hp, bind_ok]
      have hie : i.val < ent.val.length := by have : ent.length = ent.val.length := rfl; omega
      rw [idx_some (List.getElem?_eq_getElem hie)]
      simp only [bind_ok]
      have hev : (ent.val[i.val]'hie).val = gv ent i.val := (gv_eq_getElem ent _ hie).symm
      have hce : (UScalar.cast .Usize (ent.val[i.val]'hie)).val = gv ent i.val := by
        simp only [U32.cast_Usize_val_eq]; exact hev
      have hcm : (UScalar.cast .U32 i).val = i.val := by
        simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨i2, hi2, hi2v⟩ := of_spec (Usize.add_spec (x := i) (y := 1#usize) (lt_usize_max64 hplat _ (by omega)))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      split
      · rename_i hlt2
        have hlt2' : gv ent i.val < ne := by
          rw [← hce, ← hne']; simpa [UScalar.lt_equiv] using hlt2
        obtain ⟨⟨ancs', mark', stack', ok'⟩, hblk, hok', hm', hchg, ext, hext, hpw, hlt3, hiff⟩ := of_spec
          (closure_entity_spec hplat mark stack ancs ent item_id pst ks ne n i.val ne'
            (UScalar.cast .Usize (ent.val[i.val]'hie)) (UScalar.cast .U32 i) hn hne hne' hent I.mark_len
            (by have := I.anc_small; omega)
            (fun y hy => by
              rw [hcm]
              rcases I.marks y hy with h | h <;> omega)
            hce hlt2')
        rw [hblk, bind_ok]
        show WP.spec (do
          let (anc_start1, ancs1, mark1, stack1, ok2, big1) ← ok (as2, ancs', mark', stack', ok', false)
          let i2 ← i + 1#usize
          build_index.closure_loop ent item_id pst ne' ks n' anc_start1 ancs1 mark1 stack1 ok2 big1 i2) _
        rw [bind_ok]
        show WP.spec (do
          let i2 ← i + 1#usize
          build_index.closure_loop ent item_id pst ne' ks n' as2 ancs' mark' stack' ok' false i2) _
        rw [hi2, bind_ok]
        have hok : ok' = true := hok'
        subst hok
        have hI2 := I.step hlt' (by omega) hbig' (UScalar.cast .U32 ancs.len) hcl hpv ext
          (pairwise_lt_length ext n hpw hlt3) hext hpw hlt3
          (fun y => ⟨fun h => ⟨hlt2', (hiff y).mp h⟩, fun h => (hiff y).mpr h.2⟩) hm'
          (fun y hy => by rw [← hcm]; exact hchg y hy)
        exact ih (n - i2.val) (by omega) i2 as2 ancs' mark' stack' rfl (by omega) (by rw [hi2']; exact hI2)
      · rename_i hlt2
        have hlt2' : ¬ gv ent i.val < ne := by
          rw [← hce, ← hne']; simpa [UScalar.lt_equiv] using hlt2
        rw [bind_ok]
        show WP.spec (do
          let (anc_start1, ancs1, mark1, stack1, ok2, big1) ← ok (as2, ancs, mark, stack, true, false)
          let i2 ← i + 1#usize
          build_index.closure_loop ent item_id pst ne' ks n' anc_start1 ancs1 mark1 stack1 ok2 big1 i2) _
        rw [bind_ok]
        show WP.spec (do
          let i2 ← i + 1#usize
          build_index.closure_loop ent item_id pst ne' ks n' as2 ancs mark stack true false i2) _
        rw [hi2, bind_ok]
        have hI2 := I.step (ancs2 := ancs) (mark2 := mark) hlt' (by omega) hbig' (UScalar.cast .U32 ancs.len) hcl hpv [] (by simp)
          (by simp) List.Pairwise.nil (by simp)
          (fun y => ⟨fun h => by simp at h, fun h => absurd h.1 hlt2'⟩) I.mark_len
          (fun y hy => Or.inl rfl)
        exact ih (n - i2.val) (by omega) i2 as2 ancs mark stack rfl (by omega) (by rw [hi2']; exact hI2)
  · rename_i hlt
    have : i.val = n := by
      have : ¬ i.val < n'.val := fun h => hlt ((UScalar.lt_equiv i n').mpr h)
      omega
    simp only [WP.spec_ok]
    rw [this] at I
    exact Or.inr ⟨trivial, trivial, mark, I⟩

/-- What `closure` returns. -/
structure ClosureFacts (ent item_id pst : alloc.vec.Vec Std.U32) (ne n : Nat)
    (anc_start ancs : alloc.vec.Vec Std.U32) : Prop where
  len : anc_start.length = n + 1
  small : ancs.length ≤ 2^32 - 1
  last : gv anc_start n = ancs.length
  mono : ∀ i < n, gv anc_start i ≤ gv anc_start (i + 1)
  runs : ∀ i < n, RunP ent item_id pst ne n ancs i (gv anc_start i) (gv anc_start (i + 1))
  start0 : gv anc_start 0 = 0

/-- `closure` returns the runs of the ancestors, or fails with `TooLarge` (more than `u32::MAX`
    ancestor ids in all). The run of id `i` is the strictly increasing list of the ids reached from
    the parents of the entity of `i` (`Reach`), and it is empty when `i` has no entity. -/
theorem closure_complete (hplat : System.Platform.numBits = 64)
    (ent item_id pst : alloc.vec.Vec Std.U32) (ks : build_index.Keys) (ne : Std.Usize)
    (hn : ent.length < 2^32 - 1) (hne : ne.val + 1 < 2^32) :
    build_index.closure ent item_id pst ne ks ⦃ r =>
      (r = .Err build_index.IndexError.TooLarge ∧ CBig ent item_id pst ne.val ent.length) ∨
      ∃ anc_start ancs, r = .Ok (anc_start, ancs) ∧
        ClosureFacts ent item_id pst ne.val ent.length anc_start ancs ⦄ := by
  unfold build_index.closure
  have hlen : (alloc.vec.Vec.len ent).val = ent.length := by simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
  have hnlt : ¬ (alloc.vec.Vec.len ent ≥ build_index.U32MAX) := by
    intro h
    have := (UScalar.le_equiv _ _).mp h
    have h2 : build_index.U32MAX.val = 2^32 - 1 := by simp [build_index.U32MAX]
    omega
  rw [ite_eq_right hnlt]
  obtain ⟨i1, hi1, hi1v⟩ := of_spec (Usize.add_spec (x := alloc.vec.Vec.len ent) (y := 1#usize)
    (lt_usize_max64 hplat _ (by have : (1#usize).val = 1 := rfl; omega)))
  rw [hi1, bind_ok]
  obtain ⟨mark, hm, hmv, hml⟩ := of_spec (alloc.vec.from_elem_spec core.clone.CloneU32 build_index.NONE
    (alloc.vec.Vec.len ent) rfl)
  rw [hm, bind_ok]
  have hlen' : (alloc.vec.Vec.len ent).val = ent.val.length := hlen
  have hmv' : ∀ y, gv mark y = if y < ent.val.length then 2^32 - 1 else 0 := by
    intro y
    simp only [gv, hmv, List.getD_eq_getElem?_getD, List.getElem?_replicate, hlen']
    by_cases hy : y < ent.val.length
    · simp [hy, build_index.NONE]
    · simp [hy]
  have hI0 : CInv ent item_id pst ne.val ent.length 0 (alloc.vec.Vec.with_capacity Std.U32 i1) (alloc.vec.Vec.new Std.U32) mark := by
    refine ⟨rfl, by rw [← hlen]; exact hml, fun y hy => Or.inl (by rw [hmv', ite_eq_left (by have : ent.length = ent.val.length := rfl; omega)]), by
      simp [alloc.vec.Vec.new, alloc.vec.Vec.length], fun j hj => by omega, fun j hj => by omega,
      fun h => by omega, fun j hj => by omega, fun _ => by simp [alloc.vec.Vec.new, alloc.vec.Vec.length],
      fun h => by omega⟩
  obtain ⟨⟨as1, ancs, ok1, big⟩, hrun, hres⟩ := of_spec (closure_loop_spec hplat ent item_id pst ks ne.val
    ent.length ne (alloc.vec.Vec.len ent) hn hne rfl hlen rfl ent.length 0#usize
    (alloc.vec.Vec.with_capacity Std.U32 i1) (alloc.vec.Vec.new Std.U32) mark (alloc.vec.Vec.new Std.U32)
    (by simp) (by simp) hI0)
  rw [hrun, bind_ok]
  rcases hres with hbig | ⟨hbig, hok, mark', I⟩
  · have hbig' : big = true := hbig.1
    subst hbig'
    show WP.spec (ok (core.result.Result.Err build_index.IndexError.TooLarge)) _
    simp only [WP.spec_ok]
    exact Or.inl ⟨trivial, hbig.2⟩
  · have hbig' : big = false := hbig
    have hok' : ok1 = true := hok
    subst hbig' hok'
    have I' : CInv ent item_id pst ne.val ent.length ent.length as1 ancs mark' := I
    by_cases hbg : ancs.len > build_index.U32MAX
    · show WP.spec (if ancs.len > build_index.U32MAX then ok (core.result.Result.Err build_index.IndexError.TooLarge) else _) _
      rw [ite_eq_left hbg]
      simp only [WP.spec_ok]
      refine Or.inl ⟨trivial, ent.length, as1, ancs, mark', le_refl _, I', ?_⟩
      simpa [build_index.U32MAX, alloc.vec.Vec.len, UScalar.lt_equiv] using hbg
    · have hbg' : ancs.length ≤ 2^32 - 1 := by
        have : ¬ 2^32 - 1 < ancs.length := fun h => hbg (by
          simp only [build_index.U32MAX, alloc.vec.Vec.len, UScalar.lt_equiv]; simpa using h)
        omega
      show WP.spec (if ancs.len > build_index.U32MAX then ok (core.result.Result.Err build_index.IndexError.TooLarge) else
        (do let i3 ← lift (UScalar.cast .U32 ancs.len)
            let anc_start2 ← as1.push i3
            ok (core.result.Result.Ok (anc_start2, ancs)))) _
      rw [ite_eq_right hbg]
      simp only [lift, bind_ok]
      have hal : ancs.length = ancs.val.length := rfl
      have hcl : (UScalar.cast .U32 ancs.len).val = ancs.length := by
        simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, alloc.vec.Vec.len]
        exact Nat.mod_eq_of_lt (by simp; omega)
      obtain ⟨as2, hp, hpv⟩ := of_spec (alloc.vec.Vec.push_spec as1 (UScalar.cast .U32 ancs.len)
        (lt_usize_max64 hplat _ (by have := I'.as_len; have h2 : as1.length = as1.val.length := rfl; omega)))
      rw [hp, bind_ok]
      simp only [WP.spec_ok]
      right
      refine ⟨as2, ancs, rfl, ?_, hbg', ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩
      · have := I'.as_len
        simp only [alloc.vec.Vec.length, hpv, List.length_append, List.length_singleton] at this ⊢
        omega
      · obtain ⟨y, hy, e⟩ := gv_append_mem as1 as2 [UScalar.cast .U32 ancs.len] hpv ent.length
          (by rw [I'.as_len]) (by
            have := I'.as_len
            simp only [alloc.vec.Vec.length, hpv, List.length_append, List.length_singleton] at this ⊢
            omega)
        simp only [List.mem_singleton] at hy
        rw [e, hy, hcl]
      · have hg : ∀ j, j < ent.length → gv as2 j = gv as1 j := fun j hj =>
          gv_append as1 as2 _ hpv j (by rw [I'.as_len]; exact hj)
        have hgn : gv as2 ent.length = ancs.length := by
          obtain ⟨y, hy, e⟩ := gv_append_mem as1 as2 [UScalar.cast .U32 ancs.len] hpv ent.length
            (by rw [I'.as_len]) (by
              have := I'.as_len
              simp only [alloc.vec.Vec.length, hpv, List.length_append, List.length_singleton] at this ⊢
              omega)
          simp only [List.mem_singleton] at hy
          rw [e, hy, hcl]
        rcases Nat.lt_or_ge (i + 1) ent.length with h | h
        · rw [hg i hi, hg (i + 1) h]; exact I'.starts_mono i h
        · have : i + 1 = ent.length := by omega
          rw [hg i hi, this, hgn]
          have := I'.starts_last (by omega)
          rw [show ent.length - 1 = i by omega] at this
          exact this
      · have hg : ∀ j, j < ent.length → gv as2 j = gv as1 j := fun j hj =>
          gv_append as1 as2 _ hpv j (by rw [I'.as_len]; exact hj)
        have hgn : gv as2 ent.length = ancs.length := by
          obtain ⟨y, hy, e⟩ := gv_append_mem as1 as2 [UScalar.cast .U32 ancs.len] hpv ent.length
            (by rw [I'.as_len]) (by
              have := I'.as_len
              simp only [alloc.vec.Vec.length, hpv, List.length_append, List.length_singleton] at this ⊢
              omega)
          simp only [List.mem_singleton] at hy
          rw [e, hy, hcl]
        have := I'.runs i hi
        rw [hg i hi]
        rcases Nat.lt_or_ge (i + 1) ent.length with h | h
        · rw [ite_eq_left h] at this; rw [hg (i + 1) h]; exact this
        · have h2 : i + 1 = ent.length := by omega
          rw [ite_eq_right (by omega)] at this
          rw [h2, hgn]; exact this
      · rcases Nat.eq_zero_or_pos ent.length with h0 | h0
        · have h0' : ent.length = 0 := h0
          obtain ⟨y, hy, e⟩ := gv_append_mem as1 as2 [UScalar.cast .U32 ancs.len] hpv 0
            (by rw [I'.as_len]; omega) (by
              have := I'.as_len
              simp only [alloc.vec.Vec.length, hpv, List.length_append, List.length_singleton] at this ⊢
              omega)
          simp only [List.mem_singleton] at hy
          rw [e, hy, hcl]
          exact I'.anc0 h0'
        · rw [gv_append as1 as2 _ hpv 0 (by rw [I'.as_len]; exact h0)]
          exact I'.start0 h0

end CedarxProofs.IndexBuild
