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

import CedarxProofs.IndexBuildComplete

/-!
# The ancestor ids of `closure` against the ancestors of the entities

On a `KEntities` that holds the transitively closed entities `es` (`KRel`), the ids reached from the
entity of key `us[k]` have at most as many elements as `ds[k].ancestors` (`reachSet_card_le`), so the
ids reached from all ids are at most the sum of the sizes of the ancestor sets
(`reach_sum_le`). `closureFits_of_ancestors` states `ClosureFits` for that sum at most `u32::MAX`.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace CedarxProofs.IndexBuild

open CedarxProofs.Index

section Sum

variable {fe : build_index.KEntities} {es : Entities} {ds : List EntityData}
  {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID}
  {ks : build_index.Keys} {first item_id rep ent : alloc.vec.Vec Std.U32}

/-- The keys of the ids reached from an entity are the keys of its ancestors. -/
theorem reach_keys (hrel : KRel fe es ds addrs us) (htr : es.Transitive)
    (hbuf : ks.buf = fe.buf) (hoff : ks.off = fe.off) (h : KeysOK ks) (hf : IsFirst ks first)
    (D : DedupFacts ks first fe.attrs.length item_id rep ent) (hne : fe.attrs.length ≤ ni ks) {i x : Nat}
    (hR : Reach ent item_id fe.pst fe.attrs.length ent.length i x) :
    ∀ k (hk : k < fe.attrs.length), gv ent i = k →
      ∃ u ∈ (ds[k]'(by rw [hrel.len_ds]; exact hk)).ancestors, ib ks.buf ks.off (gv rep x) = ukb u := by
  have hkey : ∀ t, t < ni ks → ib ks.buf ks.off (gv rep (gv item_id t)) = ib ks.buf ks.off t := by
    intro t ht
    obtain ⟨-, h2⟩ := D.id_val t ht
    rw [h2, hf.key t ht]
  have hpar : ∀ k (hk : k < fe.attrs.length) t, gv fe.pst k ≤ t → t < gv fe.pst (k + 1) →
      t < ni ks ∧ ∃ u ∈ (ds[k]'(by rw [hrel.len_ds]; exact hk)).ancestors,
        ib ks.buf ks.off (gv rep (gv item_id t)) = ukb u := by
    intro k hk t h1 h2
    obtain ⟨u, hu, hub⟩ := hrel.par_anc k hk t h1 h2
    rw [← hbuf, ← hoff] at hub
    have h8 : 8 ≤ (ib ks.buf ks.off t).length := by rw [hub]; exact ukb_length _
    have := ib_item_lt h8
    have htn : t < ni ks := by have := h.off_len; omega
    exact ⟨htn, u, hu, by rw [hkey t htn, hub]⟩
  have hlt : ∀ i x, Reach ent item_id fe.pst fe.attrs.length ent.length i x → x < ent.length := by
    intro i x hR; cases hR <;> assumption
  induction hR with
  | @base t h1 h2 h3 h4 =>
    intro k hk hik
    subst hik
    exact (hpar _ hk t h2 h3).2
  | @step y t hR' h1 h2 h3 h4 ih =>
    intro k hk hik
    obtain ⟨u, hu, huy⟩ := ih k hk hik
    have hyl := hlt _ _ hR'
    have hy := D.ent_val y (by rw [← D.ent_len]; exact hyl)
    have hk'rep : gv rep y < fe.attrs.length := by
      by_contra hc; rw [ite_eq_right hc] at hy
      have := h.small; omega
    rw [ite_eq_left hk'rep] at hy
    have hk' : gv ent y < fe.attrs.length := h1
    have hentk : gv ent y = gv rep y := hy
    have hkey' : ib ks.buf ks.off (gv rep y) = ukb (us[gv ent y]'(by rw [hrel.len_us]; exact hk')) := by
      rw [hbuf, hoff, ← hentk]; exact hrel.key (gv ent y) hk'
    have hu' : u = us[gv ent y]'(by rw [hrel.len_us]; exact hk') := by
      apply ukb_inj (by rw [← hkey']; exact ib_length_lt)
      rw [← huy, hkey']
    have hmem : us[gv ent y]'(by rw [hrel.len_us]; exact hk') ∈
        (ds[k]'(by rw [hrel.len_ds]; exact hk)).ancestors := by rw [← hu']; exact hu
    have hsub := htr _ _ _ _ (hrel.find k hk) (hrel.find (gv ent y) hk') hmem
    obtain ⟨htn, v, hv, hvb⟩ := hpar (gv ent y) hk' t h2 h3
    exact ⟨v, Cedar.Data.Set.mem_subset_mem hv hsub, hvb⟩


open Classical in
/-- The ids reached from the entity `k` are at most as many as the ancestors of `ds[k]`. -/
theorem reachSet_card_le (hrel : KRel fe es ds addrs us) (htr : es.Transitive)
    (hbuf : ks.buf = fe.buf) (hoff : ks.off = fe.off) (h : KeysOK ks) (hf : IsFirst ks first)
    (D : DedupFacts ks first fe.attrs.length item_id rep ent) (hne : fe.attrs.length ≤ ni ks)
    (hdist : ∀ s t, s < fe.attrs.length → t < fe.attrs.length →
      ib ks.buf ks.off s = ib ks.buf ks.off t → s = t)
    {k : Nat} (hk : k < fe.attrs.length) :
    (reachSet ent item_id fe.pst fe.attrs.length ent.length (gv item_id k)).card ≤
      (ds[k]'(by rw [hrel.len_ds]; exact hk)).ancestors.size := by
  have hid := ids_of_parts h hf D hne hdist hk
  have hn : ent.length = rep.length := D.ent_len
  refine le_trans (Finset.card_le_card_of_injOn (fun x => ib ks.buf ks.off (gv rep x))
    (t := (((ds[k]'(by rw [hrel.len_ds]; exact hk)).ancestors.elts).map ukb).toFinset) ?_ ?_) ?_
  · intro x hx
    simp only [reachSet, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    obtain ⟨-, -, hR⟩ := hx
    obtain ⟨u, hu, hub⟩ := reach_keys hrel htr hbuf hoff h hf D hne hR k hk hid.2
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨u, hu, hub.symm⟩
  · intro x hx y hy hxy
    simp only [reachSet, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hy
    have hx' : x < rep.length := by rw [← hn]; exact hx.1
    have hy' : y < rep.length := by rw [← hn]; exact hy.1
    simp only at hxy
    rcases Nat.lt_trichotomy x y with hl | hl | hl
    · exact absurd hxy (kview_ne (D.rep_sorted x y hl hy'))
    · exact hl
    · exact absurd hxy.symm (kview_ne (D.rep_sorted y x hl hx'))
  · refine le_trans (List.toFinset_card_le _) ?_
    simp [Cedar.Data.Set.size]

open Classical in
/-- The ids reached from all ids are at most as many as the ancestors of all entities. -/
theorem reach_sum_le (hrel : KRel fe es ds addrs us) (htr : es.Transitive)
    (hbuf : ks.buf = fe.buf) (hoff : ks.off = fe.off) (h : KeysOK ks) (hf : IsFirst ks first)
    (D : DedupFacts ks first fe.attrs.length item_id rep ent) (hne : fe.attrs.length ≤ ni ks)
    (hdist : ∀ s t, s < fe.attrs.length → t < fe.attrs.length →
      ib ks.buf ks.off s = ib ks.buf ks.off t → s = t) :
    (Finset.range ent.length).sum
        (fun j => (reachSet ent item_id fe.pst fe.attrs.length ent.length j).card) ≤
      (Finset.range fe.attrs.length).sum
        (fun k => ((ds[k]?).map (fun d => d.ancestors.size)).getD 0) := by
  have hn : ent.length = rep.length := D.ent_len
  have hsm := h.small
  have hid := fun k (hk : k < fe.attrs.length) => ids_of_parts h hf D hne hdist hk
  have hentk : ∀ j, j < rep.length → gv ent j < fe.attrs.length → gv ent j = gv rep j := by
    intro j hj hlt
    have := D.ent_val j hj
    by_cases hc : gv rep j < fe.attrs.length
    · rw [ite_eq_left hc] at this; exact this
    · rw [ite_eq_right hc] at this; omega
  have hfilter : (Finset.range ent.length).filter (fun j => gv ent j < fe.attrs.length) =
      (Finset.range fe.attrs.length).image (gv item_id) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, hlt⟩
      refine ⟨gv ent j, hlt, ?_⟩
      have h1 := hid _ hlt
      have e1 := hentk j (by omega) hlt
      have e2 := hentk _ h1.1 (by rw [h1.2]; exact hlt)
      exact rep_inj D _ _ h1.1 (by omega) (by rw [← e2, h1.2, e1])
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by rw [hn]; exact (hid k hk).1, by rw [(hid k hk).2]; exact hk⟩
  have hsum1 : (Finset.range ent.length).sum
        (fun j => (reachSet ent item_id fe.pst fe.attrs.length ent.length j).card) =
      ((Finset.range ent.length).filter (fun j => gv ent j < fe.attrs.length)).sum
        (fun j => (reachSet ent item_id fe.pst fe.attrs.length ent.length j).card) := by
    symm
    apply Finset.sum_filter_of_ne
    intro j _ hj
    by_contra hc
    apply hj
    simp [reachSet, hc]
  rw [hsum1, hfilter, Finset.sum_image (by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have := (hid a ha).2
    rw [hab] at this
    rw [(hid b hb).2] at this
    exact this.symm)]
  apply Finset.sum_le_sum
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hkd : k < ds.length := by rw [hrel.len_ds]; exact hk'
  have := reachSet_card_le hrel htr hbuf hoff h hf D hne hdist hk'
  simp only [List.getElem?_eq_getElem hkd, Option.map_some, Option.getD_some]
  exact this

theorem krel_ne_le (hrel : KRel fe es ds addrs us) (hbuf : ks.buf = fe.buf) (hoff : ks.off = fe.off)
    (h : KeysOK ks) : fe.attrs.length ≤ ni ks := by
  by_cases h0 : fe.attrs.length = 0
  · omega
  · have hk : fe.attrs.length - 1 < fe.attrs.length := by omega
    have h8 : 8 ≤ (ib ks.buf ks.off (fe.attrs.length - 1)).length := by
      rw [hbuf, hoff, hrel.key _ hk]; exact ukb_length _
    have := ib_item_lt h8
    have := h.off_len
    omega

theorem krel_hdist (hrel : KRel fe es ds addrs us) (hnd : us.Nodup) (hbuf : ks.buf = fe.buf)
    (hoff : ks.off = fe.off) : ∀ s t, s < fe.attrs.length → t < fe.attrs.length →
      ib ks.buf ks.off s = ib ks.buf ks.off t → s = t := by
  intro s t hs ht hst
  have e1 := hrel.key s hs
  have e2 := hrel.key t ht
  rw [← hbuf, ← hoff] at e1 e2
  have hu : us[s]'(by rw [hrel.len_us]; exact hs) = us[t]'(by rw [hrel.len_us]; exact ht) := by
    apply ukb_inj (by rw [← e2]; exact ib_length_lt)
    rw [← e1, ← e2]; exact hst
  exact (List.Nodup.getElem_inj_iff hnd).mp hu

/-- The ancestor runs fit in `u32` when the entities have at most `u32::MAX` ancestors in all. -/
theorem closureFits_of_ancestors (hplat : System.Platform.numBits = 64)
    (hrel : KRel fe es ds addrs us) (htr : es.Transitive) (hnd : us.Nodup)
    (hsum : (Finset.range fe.attrs.length).sum
      (fun k => ((ds[k]?).map (fun d => d.ancestors.size)).getD 0) ≤ 2^32 - 1) :
    ClosureFits fe := by
  intro ks first item_id rep ent hbuf hoff h hf D
  have hne := krel_ne_le hrel hbuf hoff h
  have hdist := krel_hdist hrel hnd hbuf hoff
  have hsm := h.small
  have hrl : rep.length ≤ ni ks := D.rep_len
  have hn : ent.length = rep.length := D.ent_len
  have hsum' := le_trans (reach_sum_le hrel htr hbuf hoff h hf D hne hdist) hsum
  have e1 : fe.attrs.length = fe.attrs.val.length := rfl
  obtain ⟨r, hr, sa, an, rfl, F⟩ := of_spec (closure_fits_of_sum hplat ent item_id fe.pst ks
    (alloc.vec.Vec.len fe.attrs) (by omega) (by simp [alloc.vec.Vec.len]; omega)
    (by simpa [alloc.vec.Vec.len] using hsum'))
  exact ⟨sa, an, by simpa [alloc.vec.Vec.len] using F⟩

/-- On a `KEntities` that holds the transitively closed entities `es` (`KRel`), `build_index` returns
    an index unless a `u32` limit is exceeded: the buffer has at most `u32::MAX` bytes, there are
    fewer than `u32::MAX - 1` items, and the entities have at most `u32::MAX` ancestors in all. -/
theorem build_index_complete_sized (hplat : System.Platform.numBits = 64)
    (hrel : KRel fe es ds addrs us) (htr : es.Transitive) (hnd : us.Nodup)
    (hv : ValidOff fe.buf fe.off (fe.off.length - 1))
    (hpst : fe.pst.length = fe.attrs.length + 1) (htl : fe.tags.length = fe.attrs.length)
    (hni : fe.off.length - 1 < 2^32 - 2) (hbuf : fe.buf.length ≤ 2^32 - 1)
    (hsum : (Finset.range fe.attrs.length).sum
      (fun k => ((ds[k]?).map (fun d => d.ancestors.size)).getD 0) ≤ 2^32 - 1) :
    ∃ ix, build_index.build_index fe = ok (.Ok ix) :=
  build_index_complete_fits hplat hrel hnd hv hpst htl hni hbuf
    (closureFits_of_ancestors hplat hrel htr hnd hsum)

end Sum

end CedarxProofs.IndexBuild
