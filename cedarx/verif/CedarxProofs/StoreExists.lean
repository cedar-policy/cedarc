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

import CedarxProofs.PackExists
import CedarxProofs.IndexBuild
import CedarxProto.Thm.Sort

/-!
# Cedar entities for a packed store

`MainCrateStoreP bf fe` is `MainCrateStore` with the packer arguments stated on the bytes the
main crate builds, not on Cedar entities: the attribute and tag fields of every entity are `PW`
records, and `fe` has the shape that `IndexBuild.KRel` reads, with a Cedar UID behind every key
of an entity and of a parent. `store_exists` builds, from the packer calls that returned `Ok`
and a successful `build_index`, entities `es` that are canonical, with a well-formed map and
well-formed ancestor sets, and for which `MainCrateStore es bf fe` holds.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace CedarxProofs.CorrectOnBytes

open CedarxProofs
open CedarxProofs.Pack
open CedarxProofs.Index (ukb)
open CedarxProofs.IndexBuild (gv ib KRel)

/-- `MainCrateStore` with the packer arguments stated on bytes. `fe` holds, for `n =
    fe.attrs.length` entities, the attribute addresses `addrs.map (·.1)` and the tag addresses
    `addrs[k].2`, and a key of the bytes of a UID `ib fe.buf fe.off t = ukb u` for every entity
    `t < n` and every parent `t` in `gv fe.pst k .. gv fe.pst (k + 1)`. -/
structure MainCrateStoreP (bf : alloc.vec.Vec Std.U8) (fe : build_index.KEntities) : Prop where
  pack : ∃ (st stf : alloc.vec.Vec Std.U32)
      (items : List (alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue) ×
        alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)))
      (addrs : List (Std.U32 × Std.U32)),
    Pack.PackStore 0#u32 (alloc.vec.Vec.new Std.U8) st items bf stf addrs ∧
    (∀ it ∈ items, PW (.Record it.1) ∧ PW (.Record it.2)) ∧
    fe.attrs.val = addrs.map (·.1) ∧
    (∀ k (hk : k < addrs.length), fe.tags.val.getD k 0#u32 = (addrs[k]'hk).2) ∧
    (∀ k, k < fe.attrs.length → ∃ u : EntityUID, ib fe.buf fe.off k = ukb u) ∧
    (∀ k, k < fe.attrs.length → ∀ t, gv fe.pst k ≤ t → t < gv fe.pst (k + 1) →
      ∃ u : EntityUID, ib fe.buf fe.off t = ukb u)

theorem packStore_length' {seg : Std.U32} {buf : alloc.vec.Vec Std.U8}
    {st : alloc.vec.Vec Std.U32} {items bf stf addrs}
    (h : PackStore seg buf st items bf stf addrs) : items.length = addrs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

/-- Every field list of an entity the packer accepted is sorted. -/
theorem packStore_sorted {seg : Std.U32} {buf : alloc.vec.Vec Std.U8}
    {st : alloc.vec.Vec Std.U32} {items bf stf addrs}
    (h : PackStore seg buf st items bf stf addrs) :
    (∀ it ∈ items, PW (.Record it.1) ∧ PW (.Record it.2)) →
    ∀ it ∈ items, PSorted (.Record it.1) ∧ PSorted (.Record it.2) := by
  induction h with
  | nil => intro _ it hit; exact absurd hit List.not_mem_nil
  | @cons buf st fa ft rest a1 b1 st1 a2 b2 st2 bf stf addrs h1 h2 _ ih =>
    intro hw it hit
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨pack_value_in_sorted (hw _ (by simp)).1 buf seg 0#u32 st a1 b1 st1
          (by rw [pack.pack_value_in]; exact h1),
        pack_value_in_sorted (hw _ (by simp)).2 b1 seg 0#u32 st1 a2 b2 st2
          (by rw [pack.pack_value_in]; exact h2)⟩
    · exact ih (fun it' h' => hw it' (List.mem_cons_of_mem _ h')) it hit

/-- Entity data with the given ancestors whose attribute and tag records are related to the packed
    field lists `it`. -/
theorem entdata_exists
    (it : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue) ×
      alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue))
    (hw : PW (.Record it.1) ∧ PW (.Record it.2))
    (hs : PSorted (.Record it.1) ∧ PSorted (.Record it.2)) (anc : Cedar.Data.Set EntityUID) :
    ∃ d : EntityData, Pack.EntArgs it d ∧ Canonical (.record d.attrs) ∧
      Canonical (.record d.tags) ∧ d.ancestors = anc := by
  obtain ⟨v1, hv1, hc1, he1⟩ := vr_exists hw.1 hs.1
  obtain ⟨v2, hv2, hc2, he2⟩ := vr_exists hw.2 hs.2
  obtain ⟨k1, rfl⟩ := VR.record_inv hv1
  obtain ⟨k2, rfl⟩ := VR.record_inv hv2
  refine ⟨⟨.mk k1, anc, .mk k2⟩, ⟨?_, ?_, ?_, ?_⟩, hc1, hc2, rfl⟩
  · show VR (Cedarx.InstrSem.erase (.record (.mk k1))) _
    rw [he1]; exact hv1
  · show Canonical (Cedarx.InstrSem.erase (.record (.mk k1)))
    rw [he1]; exact hc1
  · show VR (Cedarx.InstrSem.erase (.record (.mk k2))) _
    rw [he2]; exact hv2
  · show Canonical (Cedarx.InstrSem.erase (.record (.mk k2)))
    rw [he2]; exact hc2

/-- A well-formed set whose members are, up to `P`, exactly the indices in `a .. b`. -/
theorem anc_exists (a b : Nat) (P : Nat → EntityUID → Prop)
    (h : ∀ t, a ≤ t → t < b → ∃ u, P t u) :
    ∃ s : Cedar.Data.Set EntityUID, s.WellFormed ∧ (∀ t, a ≤ t → t < b → ∃ u ∈ s, P t u) ∧
      (∀ u ∈ s, ∃ t, a ≤ t ∧ t < b ∧ P t u) := by
  obtain ⟨l, hl, hq⟩ := exists_list_of_forall (b - a) (fun j u => P (a + j) u)
    (fun j hj => h (a + j) (by omega) (by omega))
  refine ⟨Set.make l, Set.make_wf l, fun t h1 h2 => ?_, fun u hu => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, t = a + j := ⟨t - a, by omega⟩
    have hj : j < l.length := by omega
    exact ⟨l[j], (Set.mem_make _ _).mpr (List.getElem_mem hj), hq j hj⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((Set.mem_make _ _).mp hu)
    exact ⟨a + j, by omega, by omega, hq j hj⟩

theorem forall₂_of_getElem {α β : Type} {R : α → β → Prop} :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      (∀ i (h1 : i < l1.length) (h2 : i < l2.length), R l1[i] l2[i]) → List.Forall₂ R l1 l2
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => absurd h (by simp)
  | _ :: _, [], h, _ => absurd h (by simp)
  | a :: l1, b :: l2, h, hr =>
    .cons (hr 0 (by simp) (by simp))
      (forall₂_of_getElem l1 l2 (by simpa using h) (fun i h1 h2 => hr (i + 1) (by simp; omega)
        (by simp; omega)))

/-- The keys of the entities a successful `build_index` saw are distinct. -/
theorem uids_distinct' {fe : build_index.KEntities} {ix : index.SortedIndex} {us : List EntityUID}
    (hix : build_index.build_index fe = ok (.Ok ix)) (hlen : us.length = fe.attrs.length)
    (hkey : ∀ k (hk : k < us.length), ib fe.buf fe.off k = ukb us[k]) :
    ∀ i j (hi : i < us.length) (hj : j < us.length), us[i] = us[j] → i = j := by
  obtain ⟨ks, ent, item_id, F⟩ := IndexBuild.build_index_ok hix
  have hk : ∀ k (hk : k < us.length), Index.kb ix (gv item_id k) = ukb us[k] := by
    intro k hk
    obtain ⟨hlt, hent⟩ := F.ids k (by omega)
    have E := (F.ents _ hlt).ok hent (by omega)
    rw [E.key, F.buf, F.off, hkey k hk]
  intro i j hi hj e
  have h1 := hk i hi
  have h2 := hk j hj
  rw [e] at h1
  have := IndexBuild.kb_inj F.ixok (F.ids i (by omega)).1 (F.ids j (by omega)).1 (h1.trans h2.symm)
  have hi' := (F.ids i (by omega)).2
  have hj' := (F.ids j (by omega)).2
  rw [this] at hi'
  omega

/-- With distinct UIDs, `find?` on `mapOfArray` returns the data paired with the UID. -/
theorem find_mapOfArray {ps : List (EntityUID × EntityData)}
    (hd : ps.Pairwise (fun a b => a.1 ≠ b.1)) (u : EntityUID) (d : EntityData) :
    (Cedar.Data.mapOfArray ps.toArray).find? u = some d ↔ (u, d) ∈ ps := by
  obtain ⟨l, hl, hp, hs⟩ := Cedarx.Proto.Thm.mapOfArray_of_distinct
    Cedar.Thm.EntityUID.strictLT.asymmetric
    (fun a b h1 h2 => by
      by_contra hne; rcases Cedar.Thm.EntityUID.strictLT.connected a b hne with h | h <;> contradiction)
    Cedar.Thm.EntityUID.strictLT.transitive ps.toArray (by simpa using hd)
  rw [hl]
  have wf : (Cedar.Data.Map.mk l).WellFormed :=
    Cedar.Data.Map.wf_iff_sorted.mpr (Cedarx.Proto.Thm.sortedBy_of_pairwise_gen Prod.fst hs)
  rw [← Cedar.Data.Map.in_list_iff_find?_some wf]
  simp only [Cedar.Data.Map.toList]
  rw [hp.mem_iff]

/-- Entities exist for a packed store: they are canonical, with a well-formed map and
    well-formed ancestor sets, and `MainCrateStore` holds for them. -/
theorem store_exists {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (h : MainCrateStoreP bf fe) :
    ∃ es : Entities, Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
      (∀ u d, es.find? u = some d → d.ancestors.WellFormed) ∧ MainCrateStore es bf fe := by
  obtain ⟨st, stf, items, addrs, hpk, hW, hat, htg, hkeys, hpars⟩ := h.pack
  have hS := packStore_sorted hpk hW
  have hlI : items.length = addrs.length := packStore_length' hpk
  have hlA : addrs.length = fe.attrs.length := by
    have := congrArg List.length hat; simp only [List.length_map] at this; exact this.symm
  have hlN : items.length = fe.attrs.length := by omega
  -- the keys of the entities
  obtain ⟨us, hlU, hq⟩ := exists_list_of_forall fe.attrs.length
    (fun k (u : EntityUID) => ib fe.buf fe.off k = ukb u) (fun k hk => hkeys k hk)
  have hkey : ∀ k (hk : k < us.length), ib fe.buf fe.off k = ukb us[k] := fun k hk => hq k hk
  -- the entity data
  obtain ⟨ds, hlD, hqd⟩ := exists_list_of_forall fe.attrs.length
    (fun k (d : EntityData) => ∃ hk : k < items.length,
      Pack.EntArgs (items[k]'hk) d ∧ Canonical (.record d.attrs) ∧ Canonical (.record d.tags) ∧
      d.ancestors.WellFormed ∧
      (∀ t, gv fe.pst k ≤ t → t < gv fe.pst (k + 1) →
        ∃ u ∈ d.ancestors, ib fe.buf fe.off t = ukb u) ∧
      (∀ u ∈ d.ancestors, ∃ t, gv fe.pst k ≤ t ∧ t < gv fe.pst (k + 1) ∧
        ib fe.buf fe.off t = ukb u))
    (fun k hk => by
      have hk' : k < items.length := by omega
      obtain ⟨s, hsw, hs1, hs2⟩ := anc_exists (gv fe.pst k) (gv fe.pst (k + 1))
        (fun t u => ib fe.buf fe.off t = ukb u) (hpars k hk)
      obtain ⟨d, hd1, hd2, hd3, hd4⟩ := entdata_exists (items[k]'hk')
        (hW _ (List.getElem_mem hk')) (hS _ (List.getElem_mem hk')) s
      exact ⟨d, hk', hd1, hd2, hd3, by rw [hd4]; exact hsw, by rw [hd4]; exact hs1,
        by rw [hd4]; exact hs2⟩)
  have hlDs : ds.length = fe.attrs.length := hlD
  have hargs : List.Forall₂ Pack.EntArgs items ds :=
    forall₂_of_getElem items ds (by omega) (fun i h1 h2 => by
      obtain ⟨_, h, -⟩ := hqd i h2
      exact h)
  -- the entity map
  have hdist := uids_distinct' hix hlU hkey
  have hlZ : (us.zip ds).length = fe.attrs.length := by rw [List.length_zip, hlU, hlD]; exact Nat.min_self _
  have hpd : (us.zip ds).Pairwise (fun a b => a.1 ≠ b.1) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij e
    simp only [List.getElem_zip] at e
    have := hdist i j (by omega) (by omega) e
    omega
  have hfind : ∀ u d, (Cedar.Data.mapOfArray (us.zip ds).toArray).find? u = some d ↔
      (u, d) ∈ us.zip ds := fun u d => find_mapOfArray hpd u d
  have hmem : ∀ u d, (u, d) ∈ us.zip ds → ∃ i, ∃ (hi : i < ds.length), ds[i] = d := by
    intro u d hm
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    simp only [List.getElem_zip, Prod.mk.injEq] at he
    exact ⟨i, by omega, he.2⟩
  refine ⟨Cedar.Data.mapOfArray (us.zip ds).toArray, ?_, Cedarx.Proto.Thm.mapOfArray_wf_uid _, ?_,
    ⟨⟨st, stf, items, addrs, ds, us, hpk, hargs, ?_⟩⟩⟩
  · intro u d hf
    obtain ⟨i, hi, rfl⟩ := hmem u d ((hfind u d).mp hf)
    obtain ⟨_, -, hc1, hc2, -⟩ := hqd i hi
    exact ⟨hc1, hc2⟩
  · intro u d hf
    obtain ⟨i, hi, rfl⟩ := hmem u d ((hfind u d).mp hf)
    obtain ⟨_, -, -, -, hw, -⟩ := hqd i hi
    exact hw
  · exact {
      len_ds := hlDs
      len_addrs := by omega
      len_us := hlU
      key := fun k hk => hkey k (by omega)
      find := fun k hk => by
        rw [hfind]
        exact List.mem_iff_getElem.mpr ⟨k, by omega, by simp only [List.getElem_zip]⟩
      all := fun u d hf => by
        exact (List.of_mem_zip ((hfind u d).mp hf)).1
      attrs := fun k hk => by
        have := congrArg (·[k]?) hat
        simp only [List.getElem?_map] at this
        rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega)] at this
        simp only [Option.map_some, Option.some.injEq] at this
        exact this
      tags := fun k hk => htg k (by omega)
      par_anc := fun k hk t h1 h2 => by
        obtain ⟨_, -, -, -, -, hp, -⟩ := hqd k (by omega)
        exact hp t h1 h2
      anc_par := fun k hk u hu => by
        obtain ⟨_, -, -, -, -, -, ha⟩ := hqd k (by omega)
        exact ha u hu }

end CedarxProofs.CorrectOnBytes
