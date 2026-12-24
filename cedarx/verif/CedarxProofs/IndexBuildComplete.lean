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

import CedarxProofs.IndexKeyIndex
import CedarxProofs.IndexChecks
import CedarxProofs.IndexClosureFit

/-!
# `build_index` is complete

On the output of `dedup`, `key_index` and `closure`, the index satisfies `IxOK`
(`ixOK_of_parts`) and the rows that `check_ents`, `check_ids` and `check_parents` check hold.
`build_index_complete` composes these with `check_complete`, `check_ents_complete`,
`check_ids_complete` and `check_parents_complete`.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace CedarxProofs.IndexBuild

open CedarxProofs.Index

/-- The sum of the lengths of `f 0 .. f (j - 1)`. -/
def psum {α : Type} (f : Nat → List α) (j : Nat) : Nat :=
  ((List.range j).map (fun k => (f k).length)).sum

theorem psum_succ {α : Type} (f : Nat → List α) (j : Nat) : psum f (j + 1) = psum f j + (f j).length := by
  simp [psum, List.range_succ]

theorem psum_mono {α : Type} (f : Nat → List α) {j n : Nat} (h : j ≤ n) : psum f j ≤ psum f n := by
  induction n with
  | zero => have : j = 0 := by omega
            subst this; exact le_refl _
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h) with h' | rfl
    · rw [psum_succ]; have := ih (by omega); omega
    · exact le_refl _

theorem flat_length' {α : Type} (f : Nat → List α) (n : Nat) :
    ((List.range n).flatMap f).length = psum f n := by
  simp [List.length_flatMap, psum]

theorem flat_drop_take {α : Type} (f : Nat → List α) (j n : Nat) (hj : j < n) :
    (((List.range n).flatMap f).drop (psum f j)).take (f j).length = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    have hlen := flat_length' f n
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjn | rfl
    · have hP := psum_mono f (show j + 1 ≤ n by omega)
      rw [psum_succ] at hP
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length
        (by simp only [List.length_drop]; omega)]
      exact ih hjn
    · rw [← hlen, List.drop_left]; simp

theorem getD32 {v : List Std.U32} {f : Nat → Nat} {n : Nat}
    (h : v.map (·.val) = (List.range n).map f) {i : Nat} (hi : i < n) : (v.getD i 0#u32).val = f i := by
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_range, hi, if_true] at this
  rw [List.getD_eq_getElem?_getD]
  cases hv : v[i]? with
  | none => simp [hv] at this
  | some x => simp [hv] at this ⊢; exact this

theorem getD64 {v : List Std.U64} {f : Nat → Nat} {n : Nat}
    (h : v.map (·.val) = (List.range n).map f) {i : Nat} (hi : i < n) : (v.getD i 0#u64).val = f i := by
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_range, hi, if_true] at this
  rw [List.getD_eq_getElem?_getD]
  cases hv : v[i]? with
  | none => simp [hv] at this
  | some x => simp [hv] at this ⊢; exact this

theorem getDb {v : List Bool} {f : Nat → Bool} {n : Nat}
    (h : v = (List.range n).map f) {i : Nat} (hi : i < n) : v.getD i false = f i := by
  subst h; simp [List.getD_eq_getElem?_getD, hi]

section KIOutFacts

variable {ks : build_index.Keys} {attrs tags rep ent : alloc.vec.Vec Std.U32} {ne n : Nat}
  {ix : index.SortedIndex}

theorem KIFields.N_eq (K : KIFields ks attrs tags rep ent ne n ix) : N ix = n := by
  obtain ⟨w4, x, hk, -, -⟩ := K
  have := congrArg List.length hk.hd
  simpa [N, alloc.vec.Vec.length] using this

theorem kst_eq_psum (h : KeysOK ks) {j : Nat} (hr : ∀ k < j, gv rep k < ni ks) :
    kst ks rep j = psum (rawk ks rep) j := by
  unfold kst psum
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [rawk_length h (hr k (List.mem_range.mp hk))]

theorem KIFields.st_eq (h : KeysOK ks) (hr : ∀ j < n, gv rep j < ni ks)
    (K : KIFields ks attrs tags rep ent ne n ix) {i : Nat} (hi : i ≤ n) : st ix i = kst ks rep i := by
  obtain ⟨w4, x, hk, hs, hx⟩ := K
  have hl4 := congrArg List.length hk.starts
  simp only [List.length_map, List.length_range] at hl4
  simp only [st, hs]
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · rw [List.getD_append _ _ _ _ (by omega)]
    exact getD32 hk.starts hlt
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have : i - w4.val.length = 0 := by omega
    rw [this]; simp only [List.getD_cons_zero]
    have : ix.keys.length = ix.keys.val.length := rfl
    rw [hx, this, hk.keys, flat_length h hr]

theorem KIFields.kb_eq (h : KeysOK ks) (hr : ∀ j < n, gv rep j < ni ks)
    (K : KIFields ks attrs tags rep ent ne n ix) {i : Nat} (hi : i < n) :
    kb ix i = ib ks.buf ks.off (gv rep i) := by
  have e1 := K.st_eq h hr (le_of_lt hi)
  have e2 := K.st_eq h hr (show i + 1 ≤ n by omega)
  obtain ⟨w4, x, hk, -, -⟩ := K
  have hrl := rawk_length h (hr i hi)
  have hr' : ∀ k < i, gv rep k < ni ks := fun k hk => hr k (by omega)
  have hr'' : ∀ k < i + 1, gv rep k < ni ks := fun k hk => hr k (by omega)
  rw [kst_eq_psum h hr'] at e1
  rw [kst_eq_psum h hr''] at e2
  have hkl : klen ix i = (rawk ks rep i).length := by
    simp only [klen, e1, e2, psum_succ]
    omega
  simp only [kb, hkl, e1, vbytes, hk.keys]
  rw [flat_drop_take (rawk ks rep) i n hi]
  rfl

theorem KIFields.fp_eq (h : KeysOK ks) (K : KIFields ks attrs tags rep ent ne n ix) {i : Nat} (hi : i < n) :
    fp ix i = (ks.fp.val.getD (gv rep i) 0#u64).val := by
  obtain ⟨w4, x, hk, -, -⟩ := K
  exact getD64 hk.fps hi

theorem KIFields.hasData_eq (K : KIFields ks attrs tags rep ent ne n ix) {i : Nat} (hi : i < n) :
    hasData ix i = decide (gv ent i < ne) := by
  obtain ⟨w4, x, hk, -, -⟩ := K
  exact getDb hk.hd hi

theorem KIFields.attrs_eq (K : KIFields ks attrs tags rep ent ne n ix) {i : Nat} (hi : i < n) :
    (ix.attrs.val.getD i 0#u32).val = if gv ent i < ne then gv attrs (gv ent i) else 0 := by
  obtain ⟨w4, x, hk, -, -⟩ := K
  exact getD32 hk.ats hi

theorem KIFields.tags_eq (K : KIFields ks attrs tags rep ent ne n ix) {i : Nat} (hi : i < n) :
    (ix.tags.val.getD i 0#u32).val = if gv ent i < ne then gv tags (gv ent i) else 0 := by
  obtain ⟨w4, x, hk, -, -⟩ := K
  exact getD32 hk.tgs hi

theorem KIFields.klen_eq (h : KeysOK ks) (hr : ∀ j < n, gv rep j < ni ks)
    (K : KIFields ks attrs tags rep ent ne n ix) {i : Nat} (hi : i < n) :
    klen ix i = il ks.off (gv rep i) := by
  have e1 := K.st_eq h hr (le_of_lt hi)
  have e2 := K.st_eq h hr (show i + 1 ≤ n by omega)
  have hrl := rawk_length h (hr i hi)
  have hr' : ∀ k < i, gv rep k < ni ks := fun k hk => hr k (by omega)
  have hr'' : ∀ k < i + 1, gv rep k < ni ks := fun k hk => hr k (by omega)
  rw [kst_eq_psum h hr'] at e1
  rw [kst_eq_psum h hr''] at e2
  simp only [klen, e1, e2, psum_succ]
  omega

end KIOutFacts

/-- The index of the parts `key_index` and `closure` produce satisfies `IxOK`. -/
theorem ixOK_of_parts {ks : build_index.Keys} (h : KeysOK ks) {first : alloc.vec.Vec Std.U32}
    {ne : Nat} {item_id rep ent pst attrs tags : alloc.vec.Vec Std.U32}
    (D : DedupFacts ks first ne item_id rep ent) {ix : index.SortedIndex}
    (K : KIFields ks attrs tags rep ent ne rep.length ix)
    (C : ClosureFacts ent item_id pst ne ent.length ix.anc_start ix.ancs) : IxOK ix := by
  have hn : ent.length = rep.length := D.ent_len
  have hr : ∀ j < rep.length, gv rep j < ni ks := fun j hj => (D.rep_mem j hj).1
  have hsm := h.small
  have hrl := D.rep_len
  have hNe := K.N_eq
  obtain ⟨w4, x, hk, hs, hx⟩ := K
  have K' : KIFields ks attrs tags rep ent ne rep.length ix := ⟨w4, x, hk, hs, hx⟩
  have hl4 := congrArg List.length hk.starts
  have hl5 := congrArg List.length hk.fps
  have hl7 := congrArg List.length hk.ats
  have hl8 := congrArg List.length hk.tgs
  simp only [List.length_map, List.length_range] at hl4 hl5 hl7 hl8
  have hstm : ∀ i < rep.length, st ix i ≤ st ix (i + 1) := by
    intro i hi
    rw [K'.st_eq h hr (by omega), K'.st_eq h hr (by omega),
      kst_eq_psum h (fun k hk => hr k (by omega)), kst_eq_psum h (fun k hk => hr k (by omega)),
      psum_succ]
    omega
  refine
    { small := by rw [hNe]; omega
      fps_len := by rw [hNe]; simpa [alloc.vec.Vec.length] using hl5
      attrs_len := by rw [hNe]; simpa [alloc.vec.Vec.length] using hl7
      tags_len := by rw [hNe]; simpa [alloc.vec.Vec.length] using hl8
      starts_len := by
        rw [hNe]
        have : ix.starts.length = ix.starts.val.length := rfl
        rw [this, hs]; simp [hl4]
      starts_mono := by rw [hNe]; exact hstm
      starts_end := by
        rw [hNe, K'.st_eq h hr (le_refl _), kst_eq_psum h hr]
        have : ix.keys.length = ix.keys.val.length := rfl
        rw [this, hk.keys, flat_length' (rawk ks rep)]
      ast_len := by rw [hNe, ← hn]; exact C.len
      ast_mono := by rw [hNe, ← hn]; exact C.mono
      ast_end := by rw [hNe, ← hn]; exact C.last.le
      key8 := by
        rw [hNe]; intro i hi
        rw [K'.klen_eq h hr hi]; exact h.key8 _ (hr i hi)
      fp_ok := by
        rw [hNe]; intro i hi
        rw [K'.fp_eq h hi, K'.kb_eq h hr hi]
        exact h.fp_ok _ (hr i hi)
      sorted := by
        rw [hNe]; intro i h0 hi
        rw [K'.kb_eq h hr hi, K'.kb_eq h hr (by omega)]
        exact D.rep_sorted (i - 1) i (by omega) hi
      ancs_ok := by
        rw [hNe]; intro i hi j hj1 hj2
        obtain ⟨-, hend, hlt, hinc, -⟩ := C.runs i (by omega)
        refine ⟨by rw [← hn]; exact hlt j hj1 hj2, fun hij => ?_⟩
        have e1 : ast ix i = gv ix.anc_start i := rfl
        have e2 : ast ix (i + 1) = gv ix.anc_start (i + 1) := rfl
        have := hinc (j - 1) (by omega) (by omega)
        have e3 : j - 1 + 1 = j := by omega
        rw [e3] at this
        exact this }

theorem ent_rows_of_parts {ks : build_index.Keys} (h : KeysOK ks) {first : alloc.vec.Vec Std.U32}
    {item_id rep ent attrs tags : alloc.vec.Vec Std.U32}
    (D : DedupFacts ks first attrs.length item_id rep ent) (hne : attrs.length ≤ ni ks)
    {ix : index.SortedIndex} (K : KIFields ks attrs tags rep ent attrs.length rep.length ix)
    {j : Nat} (hj : j < rep.length) : EntRow ix ent ks attrs tags j := by
  have hr : ∀ j < rep.length, gv rep j < ni ks := fun j hj => (D.rep_mem j hj).1
  have hev := D.ent_val j hj
  have hsm := h.small
  refine ⟨fun he => ?_, fun hge => ?_⟩
  · have h1 : gv rep j < attrs.length := by
      by_contra hc; rw [if_neg hc] at hev; omega
    rw [if_pos h1] at hev
    have hlt : gv ent j < ni ks := by omega
    refine ⟨h.key8 _ hlt, h.range hlt, ?_, ?_, ?_, ?_⟩
    · rw [hev]; exact K.kb_eq h hr hj
    · rw [K.hasData_eq hj]; simpa using he
    · apply UScalar.eq_of_val_eq
      have := K.attrs_eq hj
      rw [if_pos he] at this
      rw [this, gv_eq_getElem _ _ (by scalar_tac)]
    · apply UScalar.eq_of_val_eq
      have := K.tags_eq hj
      rw [if_pos he] at this
      rw [this]; rfl
  · rw [K.hasData_eq hj]; simp only [decide_eq_false_iff_not, not_lt]; simpa using hge

theorem ids_of_parts {ks : build_index.Keys} (h : KeysOK ks) {first : alloc.vec.Vec Std.U32}
    (hf : IsFirst ks first) {item_id rep ent attrs : alloc.vec.Vec Std.U32}
    (D : DedupFacts ks first attrs.length item_id rep ent) (hne : attrs.length ≤ ni ks)
    (hdist : ∀ s t, s < attrs.length → t < attrs.length →
      ib ks.buf ks.off s = ib ks.buf ks.off t → s = t)
    {k : Nat} (hk : k < attrs.length) :
    gv item_id k < rep.length ∧ gv ent (gv item_id k) = k := by
  have hkn : k < ni ks := by omega
  have ⟨h1, h2⟩ := D.id_val k hkn
  have hfk : gv first k = k := by
    have a1 := hf.le k hkn
    have a2 := hf.key k hkn
    exact hdist _ _ (by omega) hk a2
  rw [hfk] at h2
  refine ⟨h1, ?_⟩
  rw [D.ent_val _ h1, h2, if_pos hk]

theorem par_rows_of_parts {ks : build_index.Keys} (h : KeysOK ks) {first : alloc.vec.Vec Std.U32}
    (hf : IsFirst ks first) {item_id rep ent attrs tags pst : alloc.vec.Vec Std.U32}
    (D : DedupFacts ks first attrs.length item_id rep ent) (hne : attrs.length ≤ ni ks)
    (hdist : ∀ s t, s < attrs.length → t < attrs.length →
      ib ks.buf ks.off s = ib ks.buf ks.off t → s = t)
    {ix : index.SortedIndex} (K : KIFields ks attrs tags rep ent attrs.length rep.length ix)
    (C : ClosureFacts ent item_id pst attrs.length ent.length ix.anc_start ix.ancs)
    {k : Nat} (hk : k < attrs.length) {t : Nat} (ht1 : gv pst k ≤ t) (ht2 : t < gv pst (k + 1))
    (htn : t < ni ks) : ParRowC ix ks item_id (gv item_id k) t := by
  have hr : ∀ j < rep.length, gv rep j < ni ks := fun j hj => (D.rep_mem j hj).1
  have hid := ids_of_parts h hf D hne hdist hk
  have hT := D.id_val t htn
  have hkbt : kb ix (gv item_id t) = ib ks.buf ks.off t := by
    rw [K.kb_eq h hr hT.1, hT.2, hf.key t htn]
  have hn : ent.length = rep.length := D.ent_len
  have hreach : Reach ent item_id pst attrs.length ent.length (gv item_id k) (gv item_id t) := by
    have := Reach.base (ent := ent) (item_id := item_id) (pst := pst) (ne := attrs.length)
      (n := ent.length) (i := gv item_id k) (t := t) (by rw [hid.2]; exact hk)
      (by rw [hid.2]; exact ht1) (by rw [hid.2]; exact ht2) (by rw [hn]; exact hT.1)
    exact this
  have hrun := (C.runs (gv item_id k) (by rw [hn]; exact hid.1)).2.2.2.2 (gv item_id t)
  obtain ⟨j', hj1, hj2, hj3⟩ := hrun.mpr ⟨by rw [hid.2]; exact hk, hreach⟩
  refine ⟨⟨h.key8 t htn, by rw [K.N_eq]; exact hT.1, hkbt, j', hj1, hj2, ?_⟩, h.range htn⟩
  have : anc ix j' = gv item_id t := by
    show gv ix.ancs j' = _
    exact hj3
  rw [this, hkbt]

theorem sum_il {ks : build_index.Keys} (h : KeysOK ks) :
    ∀ m ≤ ni ks, (Finset.range m).sum (fun t => il ks.off t) + gv ks.off 0 = gv ks.off m := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ, add_right_comm, ih (by omega)]
    have := h.mono m (by omega)
    simp only [il]; omega

theorem sum_il_le {ks : build_index.Keys} (h : KeysOK ks) :
    (Finset.range (ni ks)).sum (fun t => il ks.off t) ≤ ks.buf.length := by
  have := sum_il h (ni ks) (le_refl _)
  by_cases h0 : ni ks = 0
  · rw [h0]; simp
  · have := h.in_buf (ni ks - 1) (by omega)
    have e : ni ks - 1 + 1 = ni ks := by omega
    rw [e] at this
    omega

/-- The key bytes of distinct items are at most the bytes of the buffer. -/
theorem kst_le_buf {ks : build_index.Keys} (h : KeysOK ks) {rep : alloc.vec.Vec Std.U32} {n : Nat}
    (hr : ∀ j < n, gv rep j < ni ks)
    (hinj : ∀ i j, i < n → j < n → gv rep i = gv rep j → i = j) : kst ks rep n ≤ ks.buf.length := by
  have hnd : ((List.range n).map (gv rep)).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_range)]
    intro i hi j hj hij
    exact hinj i j (List.mem_range.mp hi) (List.mem_range.mp hj) hij
  have e1 : kst ks rep n = (((List.range n).map (gv rep)).map (fun t => il ks.off t)).sum := by
    simp [kst, List.map_map, Function.comp_def]
  rw [e1, ← List.sum_toFinset _ hnd]
  refine le_trans (Finset.sum_le_sum_of_subset ?_) (sum_il_le h)
  intro t ht
  simp only [List.mem_toFinset, List.mem_map, List.mem_range] at ht
  obtain ⟨j, hj, rfl⟩ := ht
  exact Finset.mem_range.mpr (hr j hj)

theorem rep_inj {ks : build_index.Keys} {first : alloc.vec.Vec Std.U32} {ne : Nat}
    {item_id rep ent : alloc.vec.Vec Std.U32} (D : DedupFacts ks first ne item_id rep ent)
    (i j : Nat) (hi : i < rep.length) (hj : j < rep.length) (h : gv rep i = gv rep j) : i = j := by
  rcases Nat.lt_trichotomy i j with hl | rfl | hl
  · have := D.rep_sorted i j hl hj
    rw [h] at this; exact absurd this (lt_irrefl _)
  · rfl
  · have := D.rep_sorted j i hl hi
    rw [h] at this; exact absurd this (lt_irrefl _)

theorem ib_item_lt {buf : alloc.vec.Vec Std.U8} {off : alloc.vec.Vec Std.U32} {t : Nat}
    (h8 : 8 ≤ (ib buf off t).length) : t + 1 < off.length := by
  by_contra hc
  have h0 : gv off (t + 1) = 0 := by
    simp only [gv]
    rw [List.getD_eq_default]
    · rfl
    · have : off.length = off.val.length := rfl
      omega
  have hl : (ib buf off t).length ≤ gv off (t + 1) - gv off t := by
    simp [ib, vbytes]
  omega

theorem ib_length_lt {buf : alloc.vec.Vec Std.U8} {off : alloc.vec.Vec Std.U32} {t : Nat} :
    (ib buf off t).length < 2^32 := by
  have h1 : (ib buf off t).length ≤ gv off (t + 1) - gv off t := by simp [ib, vbytes]
  have h2 : gv off (t + 1) < 2^32 := toU32_lt _
  omega

theorem flat_keys_dich (buf : alloc.vec.Vec Std.U8) (off : alloc.vec.Vec Std.U32)
    (hpos : 0 < off.length) (hv : ValidOff buf off (off.length - 1)) :
    build_index.flat_keys buf off ⦃ r =>
      (r = .Err build_index.IndexError.TooLarge ∧
        ¬ (off.length - 1 < 2^32 - 2 ∧ buf.length ≤ 2^32 - 1)) ∨
      ∃ ks : build_index.Keys, r = .Ok ks ∧ ks.buf = buf ∧ ks.off = off ∧ KeysOK ks ∧
        (off.length - 1 < 2^32 - 2 ∧ buf.length ≤ 2^32 - 1) ⦄ := by
  by_cases hbig : off.length - 1 < 2^32 - 2 ∧ buf.length ≤ 2^32 - 1
  · apply WP.spec_mono (flat_keys_complete buf off hpos hv hbig.1 hbig.2)
    intro r ⟨ks, hr, h1, h2, h3⟩
    exact Or.inr ⟨ks, hr, h1, h2, h3, hbig⟩
  · unfold build_index.flat_keys
    dsimp only
    have hol : (alloc.vec.Vec.len off).val = off.length := by simp [alloc.vec.Vec.len]
    have hbl : (alloc.vec.Vec.len buf).val = buf.length := by simp [alloc.vec.Vec.len]
    have hu : build_index.U32MAX.val = 2^32 - 1 := by simp [build_index.U32MAX]
    have hgt : alloc.vec.Vec.len off > 0#usize := by
      rw [gt_iff_lt, UScalar.lt_equiv]; simp only [hol]; exact hpos
    rw [ite_eq_left hgt]
    obtain ⟨nI, hni1, hniv⟩ := of_spec (Usize.sub_spec (x := alloc.vec.Vec.len off) (y := 1#usize)
      (by have : (1#usize).val = 1 := rfl; omega))
    rw [hni1]
    simp only [bind_ok]
    have hnv : nI.val = off.length - 1 := by rw [hniv.1, hol]; rfl
    have hne0 : ¬ alloc.vec.Vec.len off = 0#usize := fun h => by
      have := congrArg UScalar.val h; rw [hol] at this
      have h0 : (0#usize).val = 0 := rfl
      omega
    rw [ite_eq_right (by simpa using hne0)]
    obtain ⟨i2, hi2, hi2v⟩ := of_spec (Usize.sub_spec (x := build_index.U32MAX) (y := 1#usize)
      (by have : (1#usize).val = 1 := rfl; omega))
    rw [hi2, bind_ok]
    have hc : (nI ≥ i2 ∨ alloc.vec.Vec.len buf > build_index.U32MAX) := by
      by_cases h1 : off.length - 1 < 2^32 - 2
      · right
        have : ¬ buf.length ≤ 2^32 - 1 := fun h2 => hbig ⟨h1, h2⟩
        simp only [gt_iff_lt, UScalar.lt_equiv, hu, hbl]; omega
      · left
        simp only [ge_iff_le, UScalar.le_equiv]
        have : (1#usize).val = 1 := rfl
        omega
    rcases hc with hc | hc
    · rw [ite_eq_left hc]; simp only [WP.spec_ok]; exact Or.inl ⟨trivial, hbig⟩
    · by_cases hc' : nI ≥ i2
      · rw [ite_eq_left hc']; simp only [WP.spec_ok]; exact Or.inl ⟨trivial, hbig⟩
      · rw [ite_eq_right hc', ite_eq_left hc]; simp only [WP.spec_ok]; exact Or.inl ⟨trivial, hbig⟩

/-- The ancestor runs that `closure` computes for the keys of `fe` fit in `u32` (at most
    `u32::MAX` ancestor ids in all). -/
def ClosureFits (fe : build_index.KEntities) : Prop :=
  ∀ (ks : build_index.Keys) (first item_id rep ent : alloc.vec.Vec Std.U32),
    ks.buf = fe.buf → ks.off = fe.off → KeysOK ks → IsFirst ks first →
    DedupFacts ks first fe.attrs.length item_id rep ent →
    ∃ sa an, ClosureFacts ent item_id fe.pst fe.attrs.length ent.length sa an

/-- On a `KEntities` that holds the Cedar entities `es` (`KRel`), whose entities have different
    keys, whose offsets delimit keys in the buffer, and with `pst` and `tags` of the right length,
    `build_index` returns an index. It returns `TooLarge` only when the buffer has more than
    `u32::MAX` bytes or there are `u32::MAX - 1` items or more, or the ancestor runs do not fit in
    `u32` (`ClosureFits`). -/
theorem build_index_complete (hplat : System.Platform.numBits = 64)
    {fe : build_index.KEntities} {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID}
    (hrel : KRel fe es ds addrs us) (hnd : us.Nodup)
    (hv : ValidOff fe.buf fe.off (fe.off.length - 1))
    (hpst : fe.pst.length = fe.attrs.length + 1) (htl : fe.tags.length = fe.attrs.length) :
    build_index.build_index fe ⦃ r =>
      (r = .Err build_index.IndexError.TooLarge ∧
        (¬ (fe.off.length - 1 < 2^32 - 2 ∧ fe.buf.length ≤ 2^32 - 1) ∨ ¬ ClosureFits fe)) ∨
      ∃ ix, r = .Ok ix ⦄ := by
  obtain ⟨buf, off, pst, attrs, tags⟩ := fe
  dsimp only at *
  have hpos : 0 < off.length := by have := hv.len; omega
  unfold build_index.build_index
  dsimp only
  have hne_eq : (alloc.vec.Vec.len attrs).val = attrs.length := by simp [alloc.vec.Vec.len]
  step with flat_keys_dich buf off hpos hv as ⟨r, hr⟩
  rcases hr with ⟨rfl, hnb⟩ | ⟨⟨kbuf, koff, kfp⟩, rfl, hkbuf, hkoff, hKO, hsz⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    have e1 : off.length = off.val.length := rfl
    have e2 : buf.length = buf.val.length := rfl
    refine Or.inl fun h => ?_
    by_contra hc
    omega
  dsimp only at hkbuf hkoff
  subst hkbuf hkoff
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hnioff : ni { buf := kbuf, off := koff, fp := kfp } = koff.length - 1 := by
    have := hKO.off_len; simp only [ni] at this ⊢; omega
  have hkeyl : ∀ k (hk : k < attrs.length), 8 ≤ (ib kbuf koff k).length := by
    intro k hk
    have := hrel.key k hk
    rw [this]; exact ukb_length _
  have hne : attrs.length ≤ ni { buf := kbuf, off := koff, fp := kfp } := by
    by_cases h0 : attrs.length = 0
    · omega
    · have := ib_item_lt (hkeyl (attrs.length - 1) (by omega))
      omega
  have hdist : ∀ s t, s < attrs.length → t < attrs.length → ib kbuf koff s = ib kbuf koff t → s = t := by
    intro s t hs ht hst
    have e1 := hrel.key s hs
    have e2 := hrel.key t ht
    have hu : us[s]'(by rw [hrel.len_us]; exact hs) = us[t]'(by rw [hrel.len_us]; exact ht) := by
      apply ukb_inj (by rw [← e2]; exact ib_length_lt)
      rw [← e1, ← e2]; exact hst
    exact (List.Nodup.getElem_inj_iff hnd).mp hu
  have hnig : ¬ (alloc.vec.Vec.len attrs > alloc.vec.Vec.len kfp) := by
    simp only [gt_iff_lt, UScalar.lt_equiv, hne_eq, not_lt]
    have : (alloc.vec.Vec.len kfp).val = kfp.length := by simp [alloc.vec.Vec.len]
    rw [this]; exact hne
  rw [ite_eq_right hnig]
  step with first_items_spec hplat hKO as ⟨first, hfl, hfh⟩
  have hf : IsFirst { buf := kbuf, off := koff, fp := kfp } first :=
    ⟨hfl, fun t ht => (hfh t ht).1, fun t ht => (hfh t ht).2.1, fun t ht s hs => (hfh t ht).2.2 s hs⟩
  step with dedup_spec hKO hf (alloc.vec.Vec.len attrs) (by rw [hne_eq]; exact hne)
    (by rw [hne_eq]; exact hdist) as ⟨r1, item_id, rep, ent, hr1, D⟩
  subst hr1
  rw [hne_eq] at D
  simp only [bind_ok]
  have hrl : rep.length ≤ ni { buf := kbuf, off := koff, fp := kfp } := D.rep_len
  have hsm := hKO.small
  step with key_index_spec hplat hKO attrs tags rep ent D.ent_len htl
    (fun j hj => (D.rep_mem j hj).1) (by omega) (by omega) as ⟨r2, hr2⟩
  rcases hr2 with ⟨rfl, hgt⟩ | ⟨ix2, rfl, K2⟩
  · exfalso
    have := kst_le_buf hKO (fun j hj => (D.rep_mem j hj).1) (rep_inj D)
    have hs := hsz.2
    simp only at this
    omega
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hnl : D.ent_len = D.ent_len := rfl
  step with closure_complete hplat ent item_id pst { buf := kbuf, off := koff, fp := kfp }
    (alloc.vec.Vec.len attrs) (by rw [D.ent_len]; omega) (by rw [hne_eq]; omega) as ⟨r3, hr3⟩
  rcases hr3 with ⟨rfl, hbigc⟩ | ⟨sa, an, rfl, C⟩
  · by_cases hfit : ClosureFits { buf := kbuf, off := koff, pst := pst, attrs := attrs, tags := tags }
    · exfalso
      obtain ⟨sa, an, F⟩ := hfit _ first item_id rep ent rfl rfl hKO hf D
      obtain ⟨i, as1, ancs, mark, hi, I, hbig⟩ := hbigc
      have h1 := I.len_le hi (by simpa [hne_eq] using F)
      have h2 := (show ClosureFacts ent item_id pst attrs.length ent.length sa an by simpa using F).le_last hi
      have h3 := F.small
      omega
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, hfit]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [hne_eq] at C
  have K2f : KIFields { buf := kbuf, off := koff, fp := kfp } attrs tags rep ent attrs.length rep.length
      ({ ix2 with anc_start := sa, ancs := an } : index.SortedIndex) := K2.fields
  have hix : IxOK ({ ix2 with anc_start := sa, ancs := an } : index.SortedIndex) :=
    ixOK_of_parts hKO D K2f C
  have hNe : N ({ ix2 with anc_start := sa, ancs := an } : index.SortedIndex) = rep.length :=
    KIFields.N_eq K2f
  have hrows : ∀ j < N ({ ix2 with anc_start := sa, ancs := an } : index.SortedIndex),
      EntRow ({ ix2 with anc_start := sa, ancs := an } : index.SortedIndex) ent
        { buf := kbuf, off := koff, fp := kfp } attrs tags j := by
    intro j hj; rw [hNe] at hj; exact ent_rows_of_parts hKO D hne K2f hj
  have hids := fun k (hk : k < attrs.length) => ids_of_parts hKO hf D hne hdist hk
  step with check_complete _ hix as ⟨b, hb⟩
  subst hb
  rw [ite_eq_left rfl]
  step with check_ents_complete hix (by rw [hNe]; exact D.ent_len) htl (by omega) hrows as ⟨b1, hb1⟩
  subst hb1
  rw [ite_eq_left rfl]
  step with check_ids_complete (by rw [hne_eq]; omega) (by
    intro k hk; rw [hne_eq] at hk; rw [hNe]; exact hids k hk) as ⟨b2, hb2⟩
  subst hb2
  rw [ite_eq_left rfl]
  step with check_parents_complete hix (by rw [hne_eq]; exact hpst) (by rw [hne_eq]; omega)
    (by intro k hk; rw [hne_eq] at hk; rw [hNe]; exact (hids k hk).1) (by
    intro k hk t h1 h2
    rw [hne_eq] at hk
    obtain ⟨u, -, hu⟩ := hrel.par_anc k hk t h1 h2
    have h8 : 8 ≤ (ib kbuf koff t).length := by rw [hu]; exact ukb_length _
    have := ib_item_lt h8
    exact par_rows_of_parts hKO hf D hne hdist K2f C hk h1 h2 (by omega)) as ⟨b3, hb3⟩
  subst hb3
  rw [ite_eq_left rfl]
  simp only [WP.spec_ok]
  exact Or.inr ⟨_, rfl⟩

/-- `build_index_complete` as an equation: the result of `build_index` is `Ok ix`, or `TooLarge`
    with a size limit exceeded; never a panic or another error. -/
theorem build_index_complete_ok (hplat : System.Platform.numBits = 64)
    {fe : build_index.KEntities} {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID}
    (hrel : KRel fe es ds addrs us) (hnd : us.Nodup)
    (hv : ValidOff fe.buf fe.off (fe.off.length - 1))
    (hpst : fe.pst.length = fe.attrs.length + 1) (htl : fe.tags.length = fe.attrs.length) :
    (∃ ix, build_index.build_index fe = ok (.Ok ix)) ∨
      (build_index.build_index fe = ok (.Err build_index.IndexError.TooLarge) ∧
        (¬ (fe.off.length - 1 < 2^32 - 2 ∧ fe.buf.length ≤ 2^32 - 1) ∨ ¬ ClosureFits fe)) := by
  obtain ⟨r, hr, hP⟩ := of_spec (build_index_complete hplat hrel hnd hv hpst htl)
  rcases hP with ⟨rfl, hq⟩ | ⟨ix, rfl⟩
  · exact Or.inr ⟨hr, hq⟩
  · exact Or.inl ⟨ix, hr⟩

/-- When the buffer has at most `u32::MAX` bytes, there are fewer than `u32::MAX - 1` items and the
    ancestor runs fit in `u32`, `build_index` returns an index. -/
theorem build_index_complete_fits (hplat : System.Platform.numBits = 64)
    {fe : build_index.KEntities} {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID}
    (hrel : KRel fe es ds addrs us) (hnd : us.Nodup)
    (hv : ValidOff fe.buf fe.off (fe.off.length - 1))
    (hpst : fe.pst.length = fe.attrs.length + 1) (htl : fe.tags.length = fe.attrs.length)
    (hni : fe.off.length - 1 < 2^32 - 2) (hbuf : fe.buf.length ≤ 2^32 - 1)
    (hfit : ClosureFits fe) : ∃ ix, build_index.build_index fe = ok (.Ok ix) := by
  rcases build_index_complete_ok hplat hrel hnd hv hpst htl with h | ⟨-, h | h⟩
  · exact h
  · exact absurd ⟨hni, hbuf⟩ h
  · exact absurd hfit h

end CedarxProofs.IndexBuild
