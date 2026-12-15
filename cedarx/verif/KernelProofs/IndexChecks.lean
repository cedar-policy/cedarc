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

import KernelProofs.IndexBuild
import KernelProofs.IndexFlat
import KernelProofs.IndexCheck

/-!
# The checks of `build_index` accept the index built

The converses of `check_ents_true`, `check_ids_true` and `check_parents_true`: when the rows
that they extract from a `true` result hold, the functions return `true`
(`check_ents_complete`, `check_ids_complete`, `check_parents_complete`).
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed

namespace KernelProofs.IndexBuild

open KernelProofs.Index

theorem usize_max_ge : 2^32 - 1 ≤ Std.Usize.max := by
  rcases Std.Usize.bounds_eq with h | h <;> rw [h] <;> simp [Std.U32.max, Std.U64.max, Std.UScalar.max, Std.U32.numBits, Std.U64.numBits]

@[step]
theorem item_off_spec (ks : build_index.Keys) (t : Std.U32) :
    build_index.item_off ks t ⦃ o => o.val = gv ks.off t.val ⦄ := by
  unfold build_index.item_off
  step*
  simp [i1_post, i_post, gv, U32.cast_Usize_val_eq]

@[step]
theorem item_len_spec (ks : build_index.Keys) (t : Std.U32) (ht : t.val + 1 < 2^32) :
    build_index.item_len ks t ⦃ m => m.val = il ks.off t.val ⦄ := by
  unfold build_index.item_len
  step*
  all_goals (
    have ea : a.val = gv ks.off t.val := by
      simp [a_post, i1_post, i_post, gv, U32.cast_Usize_val_eq]
    have eb : b.val = gv ks.off (t.val + 1) := by
      have : i3.val = t.val + 1 := by rw [i3_post, i2_post]; simp [U32.cast_Usize_val_eq]
      simp [b_post, i4_post, this, gv, U32.cast_Usize_val_eq]
    simp only [il]; scalar_tac)

theorem ent_ok_complete {ix : index.SortedIndex} (h : IxOK ix) {i : Std.Usize} (hi : i.val < N ix)
    {ks : build_index.Keys} {e a g : Std.U32} (he : e.val + 1 < 2^32)
    (E : EntOK ix i.val ks e.val a g) :
    build_index.ent_ok ix i ks e a g ⦃ b => b = true ⦄ := by
  unfold build_index.ent_ok
  step as ⟨o, ho⟩
  step as ⟨m, hm⟩
  have hsm := h.small
  have hmax := usize_max_ge
  have h8 : 8 ≤ m.val := by rw [hm]; exact E.key8
  have hob : o.val + m.val ≤ ks.buf.length := by rw [ho, hm]; exact E.inb
  split
  · rename_i h8'
    split
    · rename_i hlt
      split
      · rename_i hle
        step as ⟨i3, hi3⟩
        split
        · rename_i hmi
          step with fingerprint_spec ks.buf o m hob as ⟨q, hq⟩
          have hkb : kb ix i.val = vbytes ks.buf o.val m.val := by
            rw [E.key]; show vbytes ks.buf (gv ks.off e.val) (il ks.off e.val) = _; rw [ho, hm]
          step with cmp_at_spec ix i q ks.buf o m (by omega) (h.key_in hi)
            (h.fp_ok _ hi) hob h8 hq as ⟨c, hc⟩
          split
          · rename_i hc1
            step as ⟨b, hb⟩
            split
            · rename_i hbt
              step as ⟨i6, hi6⟩
              split
              · rename_i hae
                step as ⟨i7, hi7⟩
                simp only [WP.spec_ok, decide_eq_true_eq]
                rw [hi7]; exact E.tags
              · rename_i hae; exfalso; apply hae; rw [hi6]; exact E.attrs
            · rename_i hbt; exfalso; apply hbt; rw [hb]; exact E.data
          · rename_i hc1
            exfalso
            apply hc1
            apply UScalar.eq_of_val_eq
            rw [hc, ← hkb, cmpN_eq_one.mpr rfl]; rfl
        · rename_i hmi; exfalso; apply hmi; scalar_tac
      · rename_i hle; exfalso; apply hle; scalar_tac
    · rename_i hlt; exfalso; apply hlt; scalar_tac
  · rename_i h8'; exfalso; apply h8'; scalar_tac

theorem no_data_complete {ix : index.SortedIndex} (i : Std.Usize) (hd : hasData ix i.val = false) :
    build_index.no_data ix i ⦃ b => b = true ⦄ := by
  unfold build_index.no_data
  step as ⟨b, hb⟩
  simp only [hasData] at hd
  rw [hd] at hb
  simp [hb]

theorem check_ents_loop_complete {ix : index.SortedIndex} (h : IxOK ix)
    (ent : alloc.vec.Vec Std.U32) (ks : build_index.Keys) (attrs tags : alloc.vec.Vec Std.U32)
    (n ne : Std.Usize) (hn : n.val = N ix) (hne : ne.val = attrs.length)
    (htl : tags.length = attrs.length) (hent : ent.length = N ix)
    (hat : attrs.length + 1 < 2^32)
    (hrows : ∀ j < N ix, EntRow ix ent ks attrs tags j) :
    ∀ k (i : Std.Usize), n.val - i.val = k → i.val ≤ n.val →
      build_index.check_ents_loop ix.keys ix.starts ix.fps ix.has_data ix.attrs ix.tags
        ix.anc_start ix.ancs ent ks attrs tags n ne true i ⦃ b => b = true ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i hk hi
  rw [build_index.check_ents_loop.eq_1]
  split
  · rename_i hlt
    have hiN : i.val < N ix := by scalar_tac
    have hrow := hrows i.val hiN
    rw [ite_eq_left rfl]
    have hil : i.val < ent.val.length := by have : ent.length = ent.val.length := rfl; omega
    step as ⟨i1, hi1⟩
    have hgv : i1.val = gv ent i.val := by rw [hi1]; exact (gv_eq_getElem _ _ _).symm
    try simp only [lift, bind_ok]
    have hcast : (UScalar.cast .Usize i1 : Std.Usize).val = i1.val := by simp [U32.cast_Usize_val_eq]
    have hcont : ∀ ok2 : Bool, ok2 = true →
        (do let i2 ← i + 1#usize
            build_index.check_ents_loop ix.keys ix.starts ix.fps ix.has_data ix.attrs ix.tags
              ix.anc_start ix.ancs ent ks attrs tags n ne ok2 i2) ⦃ b => b = true ⦄ := by
      intro ok2 hok2
      subst hok2
      step as ⟨i2, hi2⟩
      exact ih (n.val - i2.val) (by scalar_tac) i2 rfl (by scalar_tac)
    split
    · rename_i hlt2
      have hel : gv ent i.val < attrs.length := by
        rw [← hgv, ← hcast, ← hne]; simpa [UScalar.lt_equiv] using hlt2
      have hE := hrow.1 hel
      simp only [Aeneas.Std.bind_assoc]
      have hv1 : (UScalar.cast .U32 (UScalar.cast .Usize i1 : Std.Usize) : Std.U32).val = gv ent i.val := by
        simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, hcast, hgv]
        exact Nat.mod_eq_of_lt (by have := toU32_lt (ent.val.getD i.val 0#u32); simp only [gv]; omega)
      have hec : (UScalar.cast .Usize i1 : Std.Usize).val = gv ent i.val := by rw [hcast, hgv]
      have hea1 : (UScalar.cast .Usize i1 : Std.Usize).val < attrs.val.length := by
        rw [hec]; exact hel
      have hea2 : (UScalar.cast .Usize i1 : Std.Usize).val < tags.val.length := by
        rw [hec]; have : tags.length = tags.val.length := rfl; omega
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      have hE' : EntOK ix i.val ks (UScalar.cast .U32 (UScalar.cast .Usize i1 : Std.Usize) : Std.U32).val i3 i4 := by
        rw [hv1]
        have e3 : i3 = attrs.val[gv ent i.val]'(by simpa using hel) := by
          rw [hi3]; simp only [hec]
        have e4 : i4 = tags.val.getD (gv ent i.val) 0#u32 := by
          rw [hi4, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
            have : tags.length = tags.val.length := rfl; omega)]
          simp only [Option.getD_some, hec]
        rw [e3, e4]; exact hE
      step with ent_ok_complete h hiN (by rw [hv1]; omega) hE' as ⟨ok2, hok2⟩
      exact hcont ok2 hok2
    · rename_i hlt2
      have hge : attrs.length ≤ gv ent i.val := by
        rw [← hgv, ← hcast, ← hne]; simpa [UScalar.lt_equiv] using hlt2
      have hd := hrow.2 hge
      step with no_data_complete i hd as ⟨ok2, hok2⟩
      exact hcont ok2 hok2
  · rename_i hge
    simp only [WP.spec_ok]

/-- `check_ents` returns `true` when `ent` has one element per entry, `tags` one per entity and
    every entry satisfies `EntRow`. -/
theorem check_ents_complete {ix : index.SortedIndex} (h : IxOK ix) {ent : alloc.vec.Vec Std.U32}
    {ks : build_index.Keys} {attrs tags : alloc.vec.Vec Std.U32}
    (hent : ent.length = N ix) (htl : tags.length = attrs.length) (hat : attrs.length + 1 < 2^32)
    (hrows : ∀ j < N ix, EntRow ix ent ks attrs tags j) :
    build_index.check_ents ix ent ks attrs tags ⦃ b => b = true ⦄ := by
  unfold build_index.check_ents
  dsimp only
  have e1 : (alloc.vec.Vec.len ent).val = ent.length := by simp [alloc.vec.Vec.len]
  have e2 : (alloc.vec.Vec.len ix.has_data).val = N ix := by simp [alloc.vec.Vec.len, N]
  have e3 : (alloc.vec.Vec.len tags).val = tags.length := by simp [alloc.vec.Vec.len]
  have e4 : (alloc.vec.Vec.len attrs).val = attrs.length := by simp [alloc.vec.Vec.len]
  split
  · rename_i hne
    exfalso; simp only [bne_iff_ne, ne_eq] at hne
    apply hne; apply UScalar.eq_of_val_eq; omega
  split
  · rename_i hne
    exfalso; simp only [bne_iff_ne, ne_eq] at hne
    apply hne; apply UScalar.eq_of_val_eq; omega
  exact check_ents_loop_complete h ent ks attrs tags _ _ e2 e4 htl hent hat hrows _ 0#usize rfl
    (by simp)

theorem check_ids_loop_complete (ent item_id : alloc.vec.Vec Std.U32) (ne n : Std.Usize)
    (hne : ne.val + 1 < 2^32)
    (h : ∀ j < ne.val, gv item_id j < n.val ∧ gv ent (gv item_id j) = j) :
    ∀ k (i : Std.Usize), ne.val - i.val = k → i.val ≤ ne.val →
      build_index.check_ids_loop ent item_id ne n i ⦃ b => b = true ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i hk hi
  rw [build_index.check_ids_loop.eq_1]
  split
  · rename_i hlt
    have hlt' : i.val < ne.val := by simpa [UScalar.lt_equiv] using hlt
    have hj := h i.val hlt'
    step as ⟨i0, hi0⟩
    try simp only [lift, bind_ok]
    have e1 : (UScalar.cast .Usize i0 : Std.Usize).val = gv item_id i.val := by
      rw [U32.cast_Usize_val_eq, hi0]; rfl
    split
    · rename_i hge; exfalso; scalar_tac
    · rename_i hge
      step as ⟨i2, hi2⟩
      have e2 : (UScalar.cast .Usize i2 : Std.Usize).val = i.val := by
        rw [U32.cast_Usize_val_eq, hi2, e1]; exact hj.2
      split
      · rename_i hne'
        exfalso; simp only [bne_iff_ne, ne_eq] at hne'
        apply hne'; apply UScalar.eq_of_val_eq; omega
      · step as ⟨k1, hk1⟩
        exact ih (ne.val - k1.val) (by omega) k1 rfl (by omega)
  · simp only [WP.spec_ok]

theorem check_ids_complete {ix : index.SortedIndex} {ent item_id : alloc.vec.Vec Std.U32}
    {ne : Std.Usize} (hne : ne.val + 1 < 2^32)
    (h : ∀ k < ne.val, gv item_id k < N ix ∧ gv ent (gv item_id k) = k) :
    build_index.check_ids ix ent item_id ne ⦃ b => b = true ⦄ := by
  unfold build_index.check_ids
  dsimp only
  have e2 : (alloc.vec.Vec.len ix.has_data).val = N ix := by simp [alloc.vec.Vec.len, N]
  exact check_ids_loop_complete ent item_id ne _ hne (by rw [e2]; exact h) _ 0#usize rfl (by simp)

/-- `ParRow` with the key of item `t` inside the buffer. -/
def ParRowC (ix : index.SortedIndex) (ks : build_index.Keys) (item_id : alloc.vec.Vec Std.U32)
    (id t : Nat) : Prop :=
  ParRow ix ks item_id id t ∧ gv ks.off t + il ks.off t ≤ ks.buf.length

theorem anc_find_spec {ix : index.SortedIndex} (h : IxOK ix) {id : Std.U32} (hid : id.val < N ix)
    {s : alloc.vec.Vec Std.U8} {o n : Std.Usize} (hq : o.val + n.val ≤ s.length) (hq8 : 8 ≤ n.val) :
    index.SortedIndex.anc_find ix id s o n ⦃ b => b = true ↔
      ∃ j, ast ix id.val ≤ j ∧ j < ast ix (id.val + 1) ∧ kb ix (anc ix j) = vbytes s o.val n.val ⦄ :=
  is_ancestor_spec ix h id hid s o n hq hq8

theorem par_ok_complete {ix : index.SortedIndex} (h : IxOK ix) {ks : build_index.Keys}
    {item_id : alloc.vec.Vec Std.U32} {t id : Std.U32} (hid : id.val < N ix) (ht : t.val + 1 < 2^32)
    (P : ParRowC ix ks item_id id.val t.val) :
    build_index.par_ok ix ks item_id t id ⦃ b => b = true ⦄ := by
  obtain ⟨⟨h8, hq, hkb, j', hj1, hj2, hj3⟩, hin⟩ := P
  unfold build_index.par_ok
  have hsm := h.small
  have hmax := usize_max_ge
  step as ⟨o, ho⟩
  step as ⟨m, hm⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨q, hq'⟩
  have hqv : q.val = gv item_id t.val := by
    rw [hq', U32.cast_Usize_val_eq, hi1, hi]; simp [U32.cast_Usize_val_eq, gv]
  have h8' : 8 ≤ m.val := by rw [hm]; exact h8
  have hob : o.val + m.val ≤ ks.buf.length := by rw [ho, hm]; exact hin
  split
  · rename_i h8''
    split
    · rename_i hle
      step as ⟨i4, hi4⟩
      split
      · rename_i hmi
        split
        · rename_i hqn
          step with fingerprint_spec ks.buf o m hob as ⟨f, hf⟩
          have hqN : q.val < N ix := by rw [hqv]; exact hq
          have hkb' : kb ix q.val = vbytes ks.buf o.val m.val := by
            rw [hqv, hkb]; show vbytes ks.buf (gv ks.off t.val) (il ks.off t.val) = _; rw [ho, hm]
          step with cmp_at_spec ix q f ks.buf o m (by omega) (h.key_in hqN)
            (h.fp_ok _ hqN) hob h8' hf as ⟨c, hc⟩
          split
          · rename_i hc1
            step with anc_find_spec h hid hob h8' as ⟨b, hb⟩
            apply hb.mpr
            exact ⟨j', hj1, hj2, by rw [hj3]; show vbytes ks.buf (gv ks.off t.val) (il ks.off t.val) = _; rw [ho, hm]⟩
          · rename_i hc1
            exfalso; apply hc1; apply UScalar.eq_of_val_eq
            rw [hc, ← hkb', cmpN_eq_one.mpr rfl]; rfl
        · rename_i hqn; exfalso; apply hqn
          have : ((alloc.vec.Vec.len ix.has_data) : Std.Usize).val = N ix := by simp [alloc.vec.Vec.len, N]
          simp only [UScalar.lt_equiv]; omega
      · rename_i hmi; exfalso; apply hmi; scalar_tac
    · rename_i hle; exfalso; apply hle; scalar_tac
  · rename_i h8''; exfalso; apply h8''; scalar_tac

theorem parents_ok_loop_complete {ix : index.SortedIndex} (h : IxOK ix) (ks : build_index.Keys)
    (item_id : alloc.vec.Vec Std.U32) (hi : Std.Usize) (id : Std.U32) (hid : id.val < N ix)
    (hhi : hi.val < 2^32) :
    ∀ k (t : Std.Usize), hi.val - t.val = k →
      (∀ t', t.val ≤ t' → t' < hi.val → ParRowC ix ks item_id id.val t') →
      build_index.parents_ok_loop ix ks item_id hi id true t ⦃ b => b = true ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t hk hrows
  rw [build_index.parents_ok_loop.eq_1]
  split
  · rename_i hlt
    have hlt' : t.val < hi.val := by simpa [UScalar.lt_equiv] using hlt
    rw [ite_eq_left rfl]
    step as ⟨i, hi'⟩
    have ev : i.val = t.val := by
      rw [hi']; simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
      exact Nat.mod_eq_of_lt (by omega)
    step with par_ok_complete h (t := i) hid (by omega) (by rw [ev]; exact hrows t.val (le_refl _) hlt')
      as ⟨ok2, hok2⟩
    subst hok2
    step as ⟨t1, ht1⟩
    exact ih (hi.val - t1.val) (by scalar_tac) t1 rfl
      (fun t' h1 h2 => hrows t' (by scalar_tac) h2)
  · simp only [WP.spec_ok]

theorem parents_ok_complete {ix : index.SortedIndex} (h : IxOK ix) {ks : build_index.Keys}
    {item_id : alloc.vec.Vec Std.U32} {lo hi : Std.Usize} {id : Std.U32} (hid : id.val < N ix)
    (hhi : hi.val < 2^32)
    (hrows : ∀ t, lo.val ≤ t → t < hi.val → ParRowC ix ks item_id id.val t) :
    build_index.parents_ok ix ks item_id lo hi id ⦃ b => b = true ⦄ := by
  unfold build_index.parents_ok
  split
  · rename_i hgt
    exfalso
    have := u32max_val
    simp only [gt_iff_lt, UScalar.lt_equiv] at hgt
    omega
  · exact parents_ok_loop_complete h ks item_id hi id hid hhi _ lo rfl hrows

theorem check_parents_loop_complete {ix : index.SortedIndex} (h : IxOK ix) (ks : build_index.Keys)
    (item_id pst : alloc.vec.Vec Std.U32) (ne : Std.Usize) (hpl : pst.length = ne.val + 1)
    (hne : ne.val + 1 < 2^32) (hids : ∀ k < ne.val, gv item_id k < N ix)
    (hrows : ∀ k < ne.val, ∀ t, gv pst k ≤ t → t < gv pst (k + 1) →
      ParRowC ix ks item_id (gv item_id k) t) :
    ∀ n (k : Std.Usize), ne.val - k.val = n →
      build_index.check_parents_loop ix ks item_id pst ne true k ⦃ b => b = true ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k hk
  rw [build_index.check_parents_loop.eq_1]
  split
  · rename_i hlt
    have hlt' : k.val < ne.val := by simpa [UScalar.lt_equiv] using hlt
    rw [ite_eq_left rfl]
    have hil : k.val < pst.val.length := by have : pst.length = pst.val.length := rfl; omega
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hil2 : i2.val < pst.val.length := by
      have : pst.length = pst.val.length := rfl; scalar_tac
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have e1 : i1.val = gv pst k.val := by
      rw [hi1, U32.cast_Usize_val_eq, hi]; exact (gv_eq_getElem _ _ _).symm
    have e4 : i4.val = gv pst (k.val + 1) := by
      rw [hi4, U32.cast_Usize_val_eq, hi3]
      have : i2.val = k.val + 1 := by scalar_tac
      simp only [this]; exact (gv_eq_getElem _ _ _).symm
    have e5 : i5.val = gv item_id k.val := by rw [hi5]; rfl
    have hid : i5.val < N ix := by rw [e5]; exact hids _ hlt'
    have hhi : i4.val < 2^32 := by
      rw [hi4, U32.cast_Usize_val_eq]; exact toU32_lt _
    step with parents_ok_complete h hid hhi (by
      intro t h1 h2
      rw [e1] at h1; rw [e4] at h2; rw [e5]
      exact hrows k.val hlt' t h1 h2) as ⟨ok2, hok2⟩
    subst hok2
    exact ih (ne.val - i2.val) (by scalar_tac) i2 rfl
  · simp only [WP.spec_ok]

theorem check_parents_complete {ix : index.SortedIndex} (h : IxOK ix) {ks : build_index.Keys}
    {item_id pst : alloc.vec.Vec Std.U32} {ne : Std.Usize} (hpl : pst.length = ne.val + 1)
    (hne : ne.val + 1 < 2^32) (hids : ∀ k < ne.val, gv item_id k < N ix)
    (hrows : ∀ k < ne.val, ∀ t, gv pst k ≤ t → t < gv pst (k + 1) →
      ParRowC ix ks item_id (gv item_id k) t) :
    build_index.check_parents ix ks item_id pst ne ⦃ b => b = true ⦄ := by
  unfold build_index.check_parents
  dsimp only
  have e1 : (alloc.vec.Vec.len pst).val = pst.length := by simp [alloc.vec.Vec.len]
  split
  · rename_i h0; exfalso
    have := congrArg UScalar.val h0; rw [e1] at this
    have z : (0#usize).val = 0 := rfl
    omega
  · step as ⟨i2, hi2⟩
    split
    · rename_i hne'
      exfalso; simp only [bne_iff_ne, ne_eq] at hne'
      apply hne'; apply UScalar.eq_of_val_eq; scalar_tac
    · exact check_parents_loop_complete h ks item_id pst ne hpl hne hids hrows _ 0#usize rfl

end KernelProofs.IndexBuild
