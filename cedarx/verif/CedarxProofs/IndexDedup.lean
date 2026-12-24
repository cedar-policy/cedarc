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

import CedarxProofs.IndexFirst
import CedarxProofs.IndexSort

/-!
# `dedup`

`dedup ks first ne` returns `(item_id, rep, ent)` when no two entities have the same key:

* `rep` lists the items `s` with `first[s] = s` (one item per distinct key) sorted by key, so a
  position in `rep` is an id,
* `item_id[t]` is the id of the key of item `t`, the position of `first[t]` in `rep`, and
* `ent[i]` is `rep[i]` if that item is an entity (`< ne`) and `NONE` otherwise.

`dedup_spec` states these facts and, with `first_items_spec`, gives the bijection between the ids
and the distinct keys, and between the entities and the ids that have an entity.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed

namespace CedarxProofs.IndexBuild

open CedarxProofs.Index

/-- `first[t]` is the least item with the key bytes of item `t` (`first_items_spec`). -/
structure IsFirst (ks : build_index.Keys) (first : alloc.vec.Vec Std.U32) : Prop where
  len : first.length = ni ks
  le : ∀ t < ni ks, gv first t ≤ t
  key : ∀ t < ni ks, ib ks.buf ks.off (gv first t) = ib ks.buf ks.off t
  min : ∀ t < ni ks, ∀ s ≤ t, ib ks.buf ks.off s = ib ks.buf ks.off t → gv first t ≤ s

theorem gv_eq_getElem (v : alloc.vec.Vec Std.U32) (k : Nat) (hk : k < v.val.length) :
    gv v k = (v.val[k]'hk).val := by
  simp [gv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

theorem set_at_ok (v : alloc.vec.Vec Std.U32) (i : Std.Usize) (x : Std.U32) (h : i.val < v.length) :
    build_index.set_at v i x = ok (alloc.vec.Vec.set v i x) := by
  unfold build_index.set_at
  have : i < alloc.vec.Vec.len v := by simp [UScalar.lt_equiv, alloc.vec.Vec.len]; exact h
  rw [ite_eq_left this, idx_mut_of h]
  simp only [bind_ok]
  rfl

theorem gv_rep_inj {rep : alloc.vec.Vec Std.U32} (hnd : rep.val.Nodup) {a b : Nat}
    (ha : a < rep.val.length) (hb : b < rep.val.length) (e : gv rep a = gv rep b) : a = b := by
  rw [gv_eq_getElem rep a ha, gv_eq_getElem rep b hb] at e
  exact (List.Nodup.getElem_inj_iff hnd).mp (UScalar.eq_of_val_eq e)

/-- The loop of `dedup` that fills `pos` and `ent` from `rep`. -/
theorem dedup_fill_spec (ne nr : Std.Usize) (rep : alloc.vec.Vec Std.U32) (hnr : nr.val = rep.length)
    (hnrs : nr.val < 2^32) (hnd : rep.val.Nodup) :
    ∀ (k : Nat) (i : Std.Usize) (pos ent : alloc.vec.Vec Std.U32), nr.val - i.val = k →
      i.val ≤ nr.val → (∀ x ∈ rep.val, x.val < pos.length) → ent.length = i.val →
      (∀ k' < i.val, gv pos (gv rep k') = k' ∧
        gv ent k' = if gv rep k' < ne.val then gv rep k' else 2^32 - 1) →
      build_index.dedup_loop0_loop0 ne rep nr pos ent i ⦃ r =>
        r.1.length = pos.length ∧ r.2.length = nr.val ∧
        ∀ k' < nr.val, gv r.1 (gv rep k') = k' ∧
          gv r.2 k' = if gv rep k' < ne.val then gv rep k' else 2^32 - 1 ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i pos ent hk hi hrep hent hfill
  rw [build_index.dedup_loop0_loop0.eq_1]
  have hrl : rep.length = rep.val.length := rfl
  split
  · rename_i hlt
    have hlt' : i.val < nr.val := by simpa [UScalar.lt_equiv] using hlt
    have hir : i.val < rep.val.length := by omega
    rw [idx_some (List.getElem?_eq_getElem hir)]
    simp only [lift, bind_ok]
    set r := rep.val[i.val]'hir with hr
    have hrv : gv rep i.val = r.val := gv_eq_getElem rep _ hir
    have hrpos : r.val < pos.length := hrep r (List.getElem_mem hir)
    have hcr : (UScalar.cast .Usize r).val = r.val := by simp only [U32.cast_Usize_val_eq]
    have hci : (UScalar.cast .U32 i).val = i.val := by
      simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
    rw [set_at_ok pos _ _ (by rw [hcr]; exact hrpos)]
    simp only [bind_ok]
    set pos1 := alloc.vec.Vec.set pos (UScalar.cast .Usize r) (UScalar.cast .U32 i) with hpos1
    have hpos1l : pos1.length = pos.length := vec_set_length _ _ _
    have hpos1v : ∀ y, gv pos1 y = if y = r.val then i.val else gv pos y := by
      intro y
      rw [hpos1, gv_set, hcr, hci]
      by_cases hy : y = r.val
      · simp [hy, hrpos]
      · simp [hy]
    have hcont : ∀ x : Std.U32, x.val = (if r.val < ne.val then r.val else 2^32 - 1) →
        (do let ent1 ← ent.push x
            let i4 ← i + 1#usize
            build_index.dedup_loop0_loop0 ne rep nr pos1 ent1 i4) ⦃ res =>
          res.1.length = pos.length ∧ res.2.length = nr.val ∧
          ∀ k' < nr.val, gv res.1 (gv rep k') = k' ∧
            gv res.2 k' = if gv rep k' < ne.val then gv rep k' else 2^32 - 1 ⦄ := by
      intro x hx
      have hel : ent.val.length < Std.Usize.max := by
        have : ent.length = ent.val.length := rfl
        have := hnrs; scalar_tac
      obtain ⟨ent1, hp, hpv⟩ := of_spec (alloc.vec.Vec.push_spec ent x hel)
      obtain ⟨i4, hi4, hi4v⟩ := of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      rw [hp, bind_ok, hi4, bind_ok]
      have hi4' : i4.val = i.val + 1 := by rw [hi4v]; rfl
      have hent1 : ent1.length = i4.val := by
        have : ent1.length = ent1.val.length := rfl
        rw [this, hpv, List.length_append, List.length_singleton, hi4']
        have : ent.length = ent.val.length := rfl
        omega
      have hent1v : ∀ y, gv ent1 y = if y < i.val then gv ent y else if y = i.val then x.val else 0 := by
        intro y
        rw [gv_push ent ent1 x hpv y, hent]
      refine WP.spec_mono (ih (nr.val - i4.val) (by omega) i4 pos1 ent1 rfl (by omega)
        (fun y hy => by rw [hpos1l]; exact hrep y hy) hent1 ?_) (fun res hres => ?_)
      · intro k' hk'
        rw [hi4'] at hk'
        by_cases hkk : k' < i.val
        · have hne' : gv rep k' ≠ r.val := by
            intro e
            have := gv_rep_inj hnd (by omega) hir (e.trans hrv.symm)
            omega
          obtain ⟨h1, h2⟩ := hfill k' hkk
          refine ⟨?_, ?_⟩
          · rw [hpos1v, ite_eq_right hne']; exact h1
          · rw [hent1v, ite_eq_left hkk]; exact h2
        · have : k' = i.val := by omega
          subst this
          refine ⟨?_, ?_⟩
          · rw [hrv, hpos1v, ite_eq_left rfl]
          · rw [hent1v, ite_eq_right (lt_irrefl _), ite_eq_left rfl, hrv, hx]
      · obtain ⟨a1, a2, a3⟩ := hres
        exact ⟨by rw [a1, hpos1l], a2, a3⟩
    split
    · rename_i hc
      have hc' : r.val < ne.val := by
        have := (UScalar.lt_equiv _ _).mp hc
        rw [hcr] at this; exact this
      exact hcont r (by rw [ite_eq_left hc'])
    · rename_i hc
      have hc' : ¬ r.val < ne.val := fun h => hc ((UScalar.lt_equiv _ _).mpr (by rw [hcr]; exact h))
      exact hcont build_index.NONE (by rw [ite_eq_right hc', none_val])
  · rename_i hlt
    have : i.val = nr.val := by
      have : ¬ i.val < nr.val := fun h => hlt ((UScalar.lt_equiv i nr).mpr h)
      omega
    simp only [WP.spec_ok]
    refine ⟨trivial, by rw [hent, this], fun k' hk' => ?_⟩
    exact hfill k' (by omega)

/-- The loop of `dedup` that computes the id of each item. -/
theorem dedup_ids_spec (first : alloc.vec.Vec Std.U32) (ni : Std.Usize) (hn : ni.val = first.length)
    (hns : ni.val < 2^32) (pos : alloc.vec.Vec Std.U32) :
    ∀ (k : Nat) (t : Std.Usize) (item_id : alloc.vec.Vec Std.U32), ni.val - t.val = k →
      t.val ≤ ni.val → item_id.length = t.val →
      (∀ s < t.val, gv item_id s = gv pos (gv first s)) →
      build_index.dedup_loop0_loop1 first ni t pos item_id ⦃ r =>
        r.length = ni.val ∧ ∀ s < ni.val, gv r s = gv pos (gv first s) ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t item_id hk ht hl hv
  rw [build_index.dedup_loop0_loop1.eq_1]
  have hfl : first.length = first.val.length := rfl
  split
  · rename_i hlt
    have hlt' : t.val < ni.val := by simpa [UScalar.lt_equiv] using hlt
    have hir : t.val < first.val.length := by omega
    rw [idx_some (List.getElem?_eq_getElem hir)]
    simp only [lift, bind_ok]
    set f := first.val[t.val]'hir with hf
    have hfv : gv first t.val = f.val := gv_eq_getElem first _ hir
    have hcr : (UScalar.cast .Usize f).val = f.val := by simp only [U32.cast_Usize_val_eq]
    obtain ⟨i2, hi2, hi2v⟩ := of_spec (rd_at_spec pos (UScalar.cast .Usize f))
    rw [hi2, bind_ok]
    have hel : item_id.val.length < Std.Usize.max := by
      have : item_id.length = item_id.val.length := rfl
      have := hns; scalar_tac
    obtain ⟨item_id1, hp, hpv⟩ := of_spec (alloc.vec.Vec.push_spec item_id i2 hel)
    obtain ⟨t1, ht1, ht1v⟩ := of_spec (Usize.add_spec (x := t) (y := 1#usize) (by scalar_tac))
    rw [hp, bind_ok, ht1, bind_ok]
    have ht1' : t1.val = t.val + 1 := by rw [ht1v]; rfl
    have hl1 : item_id1.length = t1.val := by
      have : item_id1.length = item_id1.val.length := rfl
      have h2 : item_id.length = item_id.val.length := rfl
      rw [this, hpv, List.length_append, List.length_singleton, ht1']; omega
    refine ih (ni.val - t1.val) (by omega) t1 item_id1 rfl (by omega) hl1 (fun s hs => ?_)
    rw [gv_push item_id item_id1 i2 hpv s, hl]
    by_cases hst : s < t.val
    · rw [ite_eq_left hst]; exact hv s hst
    · have : s = t.val := by omega
      subst this
      rw [ite_eq_right hst, ite_eq_left rfl, hi2v, hfv]
      simp [gv, hcr]
  · rename_i hlt
    have : t.val = ni.val := by
      have : ¬ t.val < ni.val := fun h => hlt ((UScalar.lt_equiv t ni).mpr h)
      omega
    simp only [WP.spec_ok]
    exact ⟨by rw [hl, this], fun s hs => hv s (by omega)⟩

/-- The items `s < t` of `first` that are their own first item. -/
def repNats (first : alloc.vec.Vec Std.U32) (t : Nat) : List Nat :=
  (List.range t).filter (fun s => gv first s = s)

/-- What `dedup` returns. -/
structure DedupFacts (ks : build_index.Keys) (first : alloc.vec.Vec Std.U32) (ne : Nat)
    (item_id rep ent : alloc.vec.Vec Std.U32) : Prop where
  rep_len : rep.length ≤ ni ks
  rep_mem : ∀ i < rep.length, gv rep i < ni ks ∧ gv first (gv rep i) = gv rep i
  rep_cover : ∀ t < ni ks, ∃ i < rep.length, gv rep i = gv first t
  rep_sorted : ∀ i j, i < j → j < rep.length →
    kview (ib ks.buf ks.off (gv rep i)) < kview (ib ks.buf ks.off (gv rep j))
  ent_len : ent.length = rep.length
  ent_val : ∀ i < rep.length, gv ent i = if gv rep i < ne then gv rep i else 2^32 - 1
  id_len : item_id.length = ni ks
  id_val : ∀ t < ni ks, gv item_id t < rep.length ∧ gv rep (gv item_id t) = gv first t

theorem IsFirst.rep_self {ks : build_index.Keys} {first : alloc.vec.Vec Std.U32} (hf : IsFirst ks first)
    {t : Nat} (ht : t < ni ks) : gv first (gv first t) = gv first t := by
  have h1 := hf.le t ht
  have h2 := hf.key t ht
  have h3 := hf.le (gv first t) (by omega)
  have h4 := hf.key (gv first t) (by omega)
  have h5 := hf.min t ht (gv first (gv first t)) (by omega) (h4.trans h2)
  omega

/-- Two different representatives have different key bytes. -/
theorem IsFirst.rep_key_ne {ks : build_index.Keys} {first : alloc.vec.Vec Std.U32}
    (hf : IsFirst ks first) {a b : Nat} (ha : a < ni ks) (hb : b < ni ks) (hfa : gv first a = a)
    (hfb : gv first b = b) (hab : a < b) : ib ks.buf ks.off a ≠ ib ks.buf ks.off b := by
  intro e
  have := hf.min b hb a (by omega) e
  omega

theorem repNats_succ (first : alloc.vec.Vec Std.U32) (t : Nat) :
    repNats first (t + 1) = repNats first t ++ (if gv first t = t then [t] else []) := by
  simp only [repNats, List.range_succ, List.filter_append]
  by_cases h : gv first t = t <;> simp [h]

/-- The part of `dedup` after the scan: sort the representatives and number them. -/
theorem dedup_tail_spec {ks : build_index.Keys} (h : KeysOK ks) {first : alloc.vec.Vec Std.U32}
    (hf : IsFirst ks first) (ne nI : Std.Usize) (hni : nI.val = ni ks) (hne : ne.val ≤ ni ks)
    (hmax : nI.val < 2^32) (reps : alloc.vec.Vec Std.U32)
    (hreps : reps.val.map (·.val) = repNats first (ni ks)) :
    (do
      let rep ← build_index.merge_sort reps ks true
      let nr := alloc.vec.Vec.len rep
      let pos ← alloc.vec.from_elem core.clone.CloneU32 0#u32 nI
      let ent := alloc.vec.Vec.with_capacity Std.U32 nr
      let (pos1, ent1) ← build_index.dedup_loop0_loop0 ne rep nr pos ent 0#usize
      let item_id := alloc.vec.Vec.with_capacity Std.U32 nI
      let item_id1 ← build_index.dedup_loop0_loop1 first nI 0#usize pos1 item_id
      ok (core.result.Result.Ok (item_id1, rep, ent1) :
        core.result.Result (alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32)
          build_index.IndexError)) ⦃ r =>
      ∃ item_id rep ent, r = .Ok (item_id, rep, ent) ∧ DedupFacts ks first ne.val item_id rep ent ⦄ := by
  have hmem : ∀ x ∈ reps.val, x.val < ni ks ∧ gv first x.val = x.val := by
    intro x hx
    have : x.val ∈ reps.val.map (·.val) := List.mem_map_of_mem hx
    rw [hreps, repNats, List.mem_filter, List.mem_range] at this
    simpa using this
  have hnd : reps.val.Nodup := by
    have : (reps.val.map (·.val)).Nodup := by
      rw [hreps, repNats]; exact (List.nodup_range).filter _
    exact List.Nodup.of_map _ this
  obtain ⟨rep, hr, hrp, hrs⟩ := of_spec (merge_sort_spec_key h reps (fun x hx => (hmem x hx).1))
  rw [hr, bind_ok]
  have hrl : rep.length = reps.length := by
    have := hrp.length_eq; simpa [alloc.vec.Vec.length] using this
  have hrepl : reps.length ≤ ni ks := by
    have h1 : reps.val.length = (repNats first (ni ks)).length := by rw [← hreps]; simp
    have h2 : (repNats first (ni ks)).length ≤ ni ks := by
      simp only [repNats]; exact (List.length_filter_le _ _).trans (by simp)
    have : reps.length = reps.val.length := rfl
    omega
  have hrnd : rep.val.Nodup := hrp.nodup_iff.mpr hnd
  have hrmem : ∀ x ∈ rep.val, x.val < ni ks ∧ gv first x.val = x.val := fun x hx => hmem x (hrp.subset hx)
  have hnr : (alloc.vec.Vec.len rep).val = rep.length := by simp [alloc.vec.Vec.len]
  have hnrs : (alloc.vec.Vec.len rep).val < 2^32 := by have := h.small; omega
  simp only []
  obtain ⟨pos, hpos, hposv, hposl⟩ := of_spec (alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 nI rfl)
  rw [hpos, bind_ok]
  have hnew : (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len rep)).length = (0#usize).val := rfl
  obtain ⟨⟨pos1, ent1⟩, hfill, hf1, hf2, hf3⟩ := of_spec (dedup_fill_spec ne (alloc.vec.Vec.len rep) rep hnr hnrs
    hrnd _ 0#usize pos (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len rep)) rfl (by simp)
    (fun x hx => by rw [hposl, hni]; exact (hrmem x hx).1) hnew (fun k hk => by simp at hk))
  simp only [hfill, bind_ok]
  show WP.spec (do
    let item_id1 ← build_index.dedup_loop0_loop1 first nI 0#usize pos1
      (alloc.vec.Vec.with_capacity Std.U32 nI)
    ok (core.result.Result.Ok (item_id1, rep, ent1))) _
  have hfl : first.length = nI.val := by rw [hf.len, hni]
  obtain ⟨item_id, hit, hi1, hi2⟩ := of_spec (dedup_ids_spec first nI hfl.symm hmax pos1 _ 0#usize
    (alloc.vec.Vec.with_capacity Std.U32 nI) rfl (by simp) rfl (fun s hs => by simp at hs))
  rw [hit, bind_ok]
  simp only [WP.spec_ok]
  refine ⟨item_id, rep, ent1, rfl, ?_⟩
  have hrl' : rep.length = rep.val.length := rfl
  have hcover : ∀ t < ni ks, ∃ i < rep.length, gv rep i = gv first t := by
    intro t ht
    have hs : gv first t ∈ repNats first (ni ks) := by
      simp only [repNats, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by have := hf.le t ht; omega, hf.rep_self ht⟩
    rw [← hreps] at hs
    obtain ⟨x, hx, hxv⟩ := List.mem_map.mp hs
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp (hrp.symm.subset hx)
    exact ⟨i, by omega, by rw [gv_eq_getElem rep i hi, hix, hxv]⟩
  refine ⟨by omega, fun i hi => ?_, hcover, fun i j hij hj => ?_, by rw [hf2, hnr], fun i hi => ?_,
    by rw [hi1, hni], fun t ht => ?_⟩
  · have hi' : i < rep.val.length := by omega
    rw [gv_eq_getElem rep i hi']
    exact hrmem _ (List.getElem_mem hi')
  · have hi' : i < rep.val.length := by omega
    have hj' : j < rep.val.length := by omega
    have hp := List.pairwise_iff_getElem.mp hrs i j hi' hj' hij
    obtain ⟨hmi, hfi⟩ := hrmem _ (List.getElem_mem hi')
    obtain ⟨hmj, hfj⟩ := hrmem _ (List.getElem_mem hj')
    have hne : rep.val[i] ≠ rep.val[j] := fun e =>
      absurd ((List.Nodup.getElem_inj_iff hrnd).mp e) (by omega)
    have hne' : (rep.val[i]).val ≠ (rep.val[j]).val := fun e => hne (UScalar.eq_of_val_eq e)
    have hkey : ib ks.buf ks.off (rep.val[i]).val ≠ ib ks.buf ks.off (rep.val[j]).val := by
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
      · exact hf.rep_key_ne hmi hmj hfi hfj hlt
      · exact (hf.rep_key_ne hmj hmi hfj hfi hlt).symm
    rw [gv_eq_getElem rep i hi', gv_eq_getElem rep j hj']
    rcases lt_trichotomy (kview (ib ks.buf ks.off (rep.val[i]).val))
      (kview (ib ks.buf ks.off (rep.val[j]).val)) with h1 | h1 | h1
    · exact h1
    · exact absurd (kview_inj (by rw [h.ib_length hmi]; exact h.key8 _ hmi) h1) hkey
    · exact absurd h1 hp
  · exact (hf3 i (by omega)).2
  · obtain ⟨i, hi, hiv⟩ := hcover t ht
    have : gv item_id t = i := by
      rw [hi2 t (by omega), ← hiv]; exact (hf3 i (by omega)).1
    rw [this]; exact ⟨hi, hiv⟩

theorem lt_usize_max (x : Nat) (h : x < 2^32 - 1) : x < Std.Usize.max := by scalar_tac

/-- The scan of `dedup` collects the representatives, and it does not report a duplicate entity
    when the keys of the entities are pairwise different. -/
theorem dedup_scan_spec {ks : build_index.Keys} (h : KeysOK ks) {first : alloc.vec.Vec Std.U32}
    (hf : IsFirst ks first) (ne nI : Std.Usize) (hni : nI.val = ni ks) (hne : ne.val ≤ ni ks)
    (hmax : nI.val < 2^32)
    (hdist : ∀ s t, s < ne.val → t < ne.val → ib ks.buf ks.off s = ib ks.buf ks.off t → s = t) :
    ∀ (k : Nat) (t : Std.Usize) (reps : alloc.vec.Vec Std.U32), nI.val - t.val = k →
      t.val ≤ nI.val → reps.val.map (·.val) = repNats first t.val →
      build_index.dedup_loop0 ks first ne nI reps t ⦃ r =>
        ∃ item_id rep ent, r = .Ok (item_id, rep, ent) ∧ DedupFacts ks first ne.val item_id rep ent ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t reps hk ht hreps
  rw [build_index.dedup_loop0.eq_1]
  have hfl : first.length = first.val.length := rfl
  split
  · rename_i hlt
    have hlt' : t.val < nI.val := by simpa [UScalar.lt_equiv] using hlt
    have hir : t.val < first.val.length := by rw [← hfl, hf.len]; omega
    rw [idx_some (List.getElem?_eq_getElem hir)]
    simp only [lift, bind_ok]
    set fi := first.val[t.val]'hir with hfi
    have hfv : gv first t.val = fi.val := gv_eq_getElem first _ hir
    have hcr : (UScalar.cast .Usize fi).val = fi.val := by simp only [U32.cast_Usize_val_eq]
    have htni : t.val < ni ks := by omega
    have hce : (UScalar.cast .U32 t).val = t.val := by
      simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨t1, ht1, ht1v⟩ := of_spec (Usize.add_spec (x := t) (y := 1#usize) (by scalar_tac))
    have ht1' : t1.val = t.val + 1 := by rw [ht1v]; rfl
    split
    · rename_i heq
      have hself : gv first t.val = t.val := by
        rw [hfv, ← hcr]; exact congrArg UScalar.val heq
      have hel : reps.val.length < Std.Usize.max := by
        have : reps.length = reps.val.length := rfl
        have h2 : reps.val.length = (repNats first t.val).length := by
          rw [← hreps]; simp
        have h3 : (repNats first t.val).length ≤ t.val := by
          simp only [repNats]; exact (List.length_filter_le _ _).trans (by simp)
        exact lt_usize_max _ (by omega)
      obtain ⟨reps1, hp, hpv⟩ := of_spec (alloc.vec.Vec.push_spec reps (UScalar.cast .U32 t) hel)
      rw [hp, bind_ok, ht1, bind_ok]
      refine ih (nI.val - t1.val) (by omega) t1 reps1 rfl (by omega) ?_
      rw [hpv, List.map_append, hreps, ht1', repNats_succ, ite_eq_left hself]
      simp [hce]
    · rename_i hneq
      have hnself : gv first t.val ≠ t.val := by
        intro e; apply hneq; apply UScalar.eq_of_val_eq; rw [hcr, ← hfv]; exact e
      split
      · rename_i htne
        exfalso
        have htne' : t.val < ne.val := by simpa [UScalar.lt_equiv] using htne
        have h1 := hf.le t.val htni
        have h2 := hf.key t.val htni
        have := hdist (gv first t.val) t.val (by omega) htne' h2
        exact hnself this
      · rename_i htne
        rw [ht1, bind_ok]
        refine ih (nI.val - t1.val) (by omega) t1 reps rfl (by omega) ?_
        rw [hreps, ht1', repNats_succ, ite_eq_right hnself, List.append_nil]
  · rename_i hlt
    have : t.val = nI.val := by
      have : ¬ t.val < nI.val := fun h => hlt ((UScalar.lt_equiv t nI).mpr h)
      omega
    rw [this, hni] at hreps
    exact dedup_tail_spec h hf ne nI hni hne hmax reps hreps

/-- `dedup` on the first items of a `KeysOK` set whose entity keys are pairwise different. -/
theorem dedup_spec {ks : build_index.Keys} (h : KeysOK ks) {first : alloc.vec.Vec Std.U32}
    (hf : IsFirst ks first) (ne : Std.Usize) (hne : ne.val ≤ ni ks)
    (hdist : ∀ s t, s < ne.val → t < ne.val → ib ks.buf ks.off s = ib ks.buf ks.off t → s = t) :
    build_index.dedup ks first ne ⦃ r =>
      ∃ item_id rep ent, r = .Ok (item_id, rep, ent) ∧ DedupFacts ks first ne.val item_id rep ent ⦄ := by
  unfold build_index.dedup
  have hlen : (alloc.vec.Vec.len first).val = ni ks := by simp [alloc.vec.Vec.len, ← hf.len, alloc.vec.Vec.length]
  have hs := h.small
  dsimp only
  exact dedup_scan_spec h hf ne _ hlen hne (by omega) hdist _ 0#usize (alloc.vec.Vec.new Std.U32) rfl
    (by simp) (by simp [repNats, alloc.vec.Vec.new])

end CedarxProofs.IndexBuild
