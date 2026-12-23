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
import KernelProofs.IndexClosure

/-!
# `build_index` on entities whose ancestor sets are not closed

`build_index` closes the ancestor sets it is given: the run of an entity holds every UID reached
from its parents through the parents of the entities reached. `IndexBuild.build_index_sem` states
the result for transitively closed entities; this file states it for any entities.

* `Reach es u w`: `w` is reached from `u` through the ancestor sets of `es` (one step or more).
* `ClosureOf es es'`: `es'` is a well-formed map with the UIDs, attributes and tags of `es`, and
  the ancestors of `u` in `es'` are the UIDs reached from `u` in `es`. `closureOf_exists` builds
  one, `closureOf_unique` shows there is only one, `closureOf_transitive` shows it is
  transitively closed, and `closureOf_self` shows that a transitively closed `es` with
  well-formed ancestor sets is its own closure.
* `IndexBuild.build_index_reach`: on a `KEntities` that holds the Cedar entities `es` (`KRel`),
  the index `build_index` returns satisfies `IxOK` and holds the closure `es'` of `es`
  (`IndexSem`), with the attribute and tag addresses of `es`; every entry with data has the key of
  a UID of `es'` and every id of its ancestor run has the key of a UID (`IndexKeyed`).
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace KernelProofs.IndexReach

/-- One step of the ancestor relation of `es`: `y` is an ancestor of the entity `x`. -/
def Step (es : Entities) (x y : EntityUID) : Prop :=
  ∃ d, es.find? x = some d ∧ y ∈ d.ancestors

/-- `w` is reached from `u` through the ancestor sets of `es`, in one step or more. -/
def Reach (es : Entities) : EntityUID → EntityUID → Prop := Relation.TransGen (Step es)

/-- `es'` is the transitive closure of `es`: a well-formed map with the UIDs, the attributes and
    the tags of `es`, in which the ancestors of `u` are the UIDs reached from `u` in `es`, as a
    well-formed set. -/
structure ClosureOf (es es' : Entities) : Prop where
  wf : Map.WellFormed es'
  of_es : ∀ u d, es.find? u = some d →
    ∃ d', es'.find? u = some d' ∧ d'.attrs = d.attrs ∧ d'.tags = d.tags
  to_es : ∀ u d', es'.find? u = some d' →
    ∃ d, es.find? u = some d ∧ d'.attrs = d.attrs ∧ d'.tags = d.tags ∧
      d'.ancestors.WellFormed ∧ ∀ w, w ∈ d'.ancestors ↔ Reach es u w

/-- The ancestors of some entity of `es`. -/
def ancUids (es : Entities) : List EntityUID := es.toList.flatMap (fun p => p.2.ancestors.toList)

/-- The entity `d` of `u` with the UIDs reached from `u` as ancestors. -/
noncomputable def closeData (es : Entities) (u : EntityUID) (d : EntityData) : EntityData :=
  { d with ancestors := Set.make ((ancUids es).filter
      (fun w => @decide (Reach es u w) (Classical.propDecidable _))) }

/-- The transitive closure of `es`. -/
noncomputable def closure (es : Entities) : Entities :=
  Map.mk (es.toList.map fun p => (p.1, closeData es p.1 p.2))

theorem reach_mem_ancUids {es : Entities} {u w : EntityUID} (h : Reach es u w) :
    w ∈ ancUids es := by
  have hlast : ∃ x, Step es x w := by
    induction h with
    | single h => exact ⟨_, h⟩
    | tail _ h _ => exact ⟨_, h⟩
  obtain ⟨x, d, hf, hw⟩ := hlast
  simp only [ancUids, List.mem_flatMap]
  exact ⟨(x, d), Map.find?_mem_toList hf, (Set.mem_elts_iff_mem_set _ _).mpr hw⟩

theorem closure_find? (es : Entities) (u : EntityUID) :
    (closure es).find? u = (es.find? u).map (closeData es u) := by
  rw [Map.find?_eq_toList_find?, Map.find?_eq_toList_find?]
  simp only [closure, Map.toList_mk_id, List.find?_map]
  have : ((fun x : EntityUID × EntityData => x.fst == u) ∘
      fun p : EntityUID × EntityData => (p.1, closeData es p.1 p.2)) = (·.fst == u) := by
    funext p; rfl
  rw [this]
  cases hf : es.toList.find? (·.fst == u) with
  | none => rfl
  | some p =>
    have hp : p.1 = u := by simpa using List.find?_some hf
    simp [hp]

theorem closure_wf {es : Entities} (hwf : Map.WellFormed es) : Map.WellFormed (closure es) := by
  rw [Map.wf_iff_sorted] at hwf ⊢
  simp only [closure, Map.toList_mk_id]
  refine (List.map_eq_implies_sortedBy ?_).mp hwf
  simp [List.map_map, Function.comp_def]

/-- **The closure exists.** -/
theorem closureOf_exists {es : Entities} (hwf : Map.WellFormed es) : ∃ es', ClosureOf es es' := by
  refine ⟨closure es, closure_wf hwf, fun u d hf => ?_, fun u d' hf => ?_⟩
  · refine ⟨closeData es u d, by rw [closure_find?, hf]; rfl, rfl, rfl⟩
  · rw [closure_find?] at hf
    cases hfe : es.find? u with
    | none => rw [hfe] at hf; cases hf
    | some d =>
      rw [hfe] at hf
      simp only [Option.map_some, Option.some.injEq] at hf
      subst hf
      refine ⟨d, rfl, rfl, rfl, Set.make_wf _, fun w => ?_⟩
      simp only [closeData, Set.mem_make, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨reach_mem_ancUids h, h⟩⟩

theorem set_eq_of_mem {s₁ s₂ : Cedar.Data.Set EntityUID} (h₁ : s₁.WellFormed) (h₂ : s₂.WellFormed)
    (h : ∀ w, w ∈ s₁ ↔ w ∈ s₂) : s₁ = s₂ :=
  (Cedar.Data.Set.subset_iff_eq h₁ h₂).mp
    ⟨Cedar.Data.Set.subset_def.mpr fun a ha => (h a).mp ha, Cedar.Data.Set.subset_def.mpr fun a ha => (h a).mpr ha⟩

theorem entityData_eq {d d' : EntityData} (ha : d.attrs = d'.attrs) (hn : d.ancestors = d'.ancestors)
    (ht : d.tags = d'.tags) : d = d' := by
  cases d; cases d'; simp_all

/-- **The closure is unique.** -/
theorem closureOf_unique {es e1 e2 : Entities} (h1 : ClosureOf es e1) (h2 : ClosureOf es e2) :
    e1 = e2 := by
  apply Map.find?_ext h1.wf h2.wf
  intro u
  cases hf1 : e1.find? u with
  | none =>
    cases hf2 : e2.find? u with
    | none => rfl
    | some d2 =>
      obtain ⟨d, hd, -⟩ := h2.to_es u d2 hf2
      obtain ⟨d1, hd1, -⟩ := h1.of_es u d hd
      rw [hf1] at hd1; cases hd1
  | some d1 =>
    obtain ⟨d, hd, ha1, ht1, hw1, hm1⟩ := h1.to_es u d1 hf1
    obtain ⟨d2, hd2, -⟩ := h2.of_es u d hd
    obtain ⟨d', hd', ha2, ht2, hw2, hm2⟩ := h2.to_es u d2 hd2
    rw [hd] at hd'; cases hd'
    rw [hd2]
    exact congrArg some (entityData_eq (ha1.trans ha2.symm)
      (set_eq_of_mem hw1 hw2 fun w => (hm1 w).trans (hm2 w).symm) (ht1.trans ht2.symm))

/-- **The closure is transitively closed.** -/
theorem closureOf_transitive {es es' : Entities} (h : ClosureOf es es') : es'.Transitive := by
  intro u1 d1 u2 d2 hf1 hf2 hu2
  obtain ⟨-, -, -, -, -, hm1⟩ := h.to_es u1 d1 hf1
  obtain ⟨-, -, -, -, -, hm2⟩ := h.to_es u2 d2 hf2
  rw [Cedar.Data.Set.subset_def]
  intro w hw
  exact (hm1 w).mpr (Relation.TransGen.trans ((hm1 u2).mp hu2) ((hm2 w).mp hw))

/-- On transitively closed `es`, the UIDs reached from `u` are the ancestors of `u`. -/
theorem reach_iff_of_transitive {es : Entities} (htr : es.Transitive) {u : EntityUID}
    {d : EntityData} (hf : es.find? u = some d) (w : EntityUID) : Reach es u w ↔ w ∈ d.ancestors := by
  constructor
  · intro h
    induction h with
    | single hs =>
      obtain ⟨d', hd', hw⟩ := hs
      rw [hf] at hd'; cases hd'; exact hw
    | tail _ hs ih =>
      obtain ⟨d', hd', hw⟩ := hs
      exact Set.mem_subset_mem hw (htr _ _ _ _ hf hd' ih)
  · intro h; exact Relation.TransGen.single ⟨d, hf, h⟩

/-- **A transitively closed `es` is its own closure**, when it is well formed and its ancestor sets
    are well formed. -/
theorem closureOf_self {es : Entities} (hwf : Map.WellFormed es) (htr : es.Transitive)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) : ClosureOf es es := by
  refine ⟨hwf, fun u d hf => ⟨d, hf, rfl, rfl⟩, fun u d hf => ⟨d, hf, rfl, rfl, hanc u d hf,
    fun w => (reach_iff_of_transitive htr hf w).symm⟩⟩

theorem closureOf_eq_self {es es' : Entities} (h : ClosureOf es es') (hwf : Map.WellFormed es)
    (htr : es.Transitive) (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) :
    es' = es :=
  closureOf_unique h (closureOf_self hwf htr hanc)

end KernelProofs.IndexReach

namespace KernelProofs.IndexBuild

open KernelProofs.Index

/-- Every entry with data has the key of a UID of `es`, and every id of its ancestor run has the
    key of a UID. -/
structure IndexKeyed (ix : index.SortedIndex) (es : Entities) : Prop where
  ent : ∀ i < N ix, hasData ix i = true → ∃ u d, kb ix i = ukb u ∧ es.find? u = some d
  run : ∀ i < N ix, hasData ix i = true → ∀ j, ast ix i ≤ j → j < ast ix (i + 1) →
    ∃ u, kb ix (anc ix j) = ukb u

/-- `build_index_ok`, and the runs are exactly those `closure` computes (`ClosureFacts`). -/
theorem build_index_ok_runs (hplat : System.Platform.numBits = 64) {fe : build_index.KEntities}
    {ix : index.SortedIndex} (h : build_index.build_index fe = ok (.Ok ix)) :
    ∃ ks ent item_id, BuildFacts fe ix ks ent item_id ∧
      ClosureFacts ent item_id fe.pst fe.attrs.length ent.length ix.anc_start ix.ancs := by
  unfold build_index.build_index at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok.mp h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    obtain rfl := ok_inj hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  | Ok ks =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  obtain rfl := ok_inj hcf
  obtain ⟨hbuf, hoff⟩ := flat_keys_ok hr
  dsimp only at h
  split at h
  · simp at h
  obtain ⟨first, -, h⟩ := bind_eq_ok.mp h
  obtain ⟨r1, -, h⟩ := bind_eq_ok.mp h
  obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok.mp h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
    obtain rfl := ok_inj hcf1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  | Ok val1 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
  obtain rfl := ok_inj hcf1
  obtain ⟨item_id, rep, ent⟩ := val1
  dsimp only at h
  obtain ⟨r2, -, h⟩ := bind_eq_ok.mp h
  obtain ⟨cf2, hcf2, h⟩ := bind_eq_ok.mp h
  cases r2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
    obtain rfl := ok_inj hcf2
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  | Ok val2 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
  obtain rfl := ok_inj hcf2
  dsimp only at h
  obtain ⟨r3, hr3, h⟩ := bind_eq_ok.mp h
  obtain ⟨cf3, hcf3, h⟩ := bind_eq_ok.mp h
  cases r3 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
    obtain rfl := ok_inj hcf3
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  | Ok val3 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
  obtain rfl := ok_inj hcf3
  obtain ⟨sa, an⟩ := val3
  dsimp only at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
  split at h
  case isFalse => simp at h
  rename_i hbt
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
  split at h
  case isFalse => simp at h
  rename_i hb1t
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok.mp h
  split at h
  case isFalse => simp at h
  rename_i hb2t
  obtain ⟨b3, hb3, h⟩ := bind_eq_ok.mp h
  split at h
  case isFalse => simp at h
  rename_i hb3t
  have hix := ok_inj h
  simp only [core.result.Result.Ok.injEq] at hix
  subst hix hbt hb1t hb2t hb3t
  have hok := ixOK_of_check hb
  obtain ⟨hel, htl, hents⟩ := check_ents_true hok hb1
  have hids := check_ids_true hb2
  have hne : (alloc.vec.Vec.len fe.attrs).val = fe.attrs.length := by simp
  rw [hne] at hids
  obtain ⟨hpl, hpars⟩ := check_parents_true hok (fun k hk => (hids k (by rw [hne] at hk; exact hk)).1)
    hb3
  rw [hne] at hpl hpars
  refine ⟨ks, ent, item_id, ⟨hbuf, hoff, hok, hel, htl, hents, hids, hpl, hpars, ?_⟩, ?_⟩
  · intro Gd hh1 hh2 i hi j hj1 hj2
    rw [← hne] at hh1 hh2
    have hc := (closure_ok Gd hr3 hh1 hh2).2 i (by rw [hel]; exact hi) j hj1 hj2
    rw [hne] at hc
    exact hc
  · -- the entities are at most the entries: `item_id` is injective on them
    have hle : fe.attrs.length ≤ ent.length := by
      have hinj : _root_.Set.InjOn (fun k => gv item_id k) (↑(Finset.range fe.attrs.length) : _root_.Set Nat) := by
        intro a ha b hb e
        have h1 := (hids a (Finset.mem_range.mp ha)).2
        have h2 := (hids b (Finset.mem_range.mp hb)).2
        simp only at e
        rw [← h1, ← h2, e]
      have hsub : (Finset.range fe.attrs.length).image (fun k => gv item_id k) ⊆
          Finset.range ent.length := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
        rw [hel]; exact Finset.mem_range.mpr (hids k (Finset.mem_range.mp hk)).1
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_range] at this
      exact this
    have hsm := hok.small
    have hC := closure_complete hplat ent item_id fe.pst ks (alloc.vec.Vec.len fe.attrs)
      (by rw [hel]; omega) (by rw [hne]; omega)
    rw [hr3, WP.spec_ok] at hC
    rcases hC with ⟨hc, -⟩ | ⟨sa', an', hc, C⟩
    · cases hc
    · simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      rw [hne] at C
      exact C

section Reach
variable {fe : build_index.KEntities} {ix : index.SortedIndex} {ks : build_index.Keys}
  {ent item_id : alloc.vec.Vec Std.U32} {es : Entities} {ds : List EntityData}
  {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID}

/-- An id reached in the item graph from the entry `i` of entity `e` is the key of a UID reached
    from `us[e]` in `es`. -/
theorem reach_sound (F : BuildFacts fe ix ks ent item_id) (hrel : KRel fe es ds addrs us)
    {i x : Nat} (hR : IndexBuild.Reach ent item_id fe.pst fe.attrs.length (N ix) i x) :
    ∃ (he : gv ent i < us.length), ∃ u, IndexReach.Reach es (us[gv ent i]'he) u ∧ kb ix x = ukb u ∧
      x < N ix := by
  have hib : ∀ t, ib ks.buf ks.off t = ib fe.buf fe.off t := by intro t; rw [F.buf, F.off]
  induction hR with
  | @base t he ht1 ht2 hx =>
    obtain ⟨-, -, hkb, -⟩ := F.pars _ he t ht1 ht2
    obtain ⟨v, hv, hvk⟩ := hrel.par_anc _ he t ht1 ht2
    refine ⟨by rw [hrel.len_us]; exact he, v, Relation.TransGen.single
      ⟨_, hrel.find _ he, hv⟩, hkb.trans ((hib t).trans hvk), hx⟩
  | @step y t _ hy ht1 ht2 hx ih =>
    obtain ⟨he, v, hv, hkv, hyN⟩ := ih
    have hE := (F.ents y hyN).ok rfl hy
    have hkf : kb ix y = ukb (us[gv ent y]'(by rw [hrel.len_us]; exact hy)) :=
      hE.key.trans ((hib _).trans (hrel.key _ hy))
    have hvu : v = us[gv ent y]'(by rw [hrel.len_us]; exact hy) :=
      ukb_inj (by rw [← hkf]; exact kb_length_lt ix y) (hkv.symm.trans hkf)
    obtain ⟨-, -, hkb, -⟩ := F.pars _ hy t ht1 ht2
    obtain ⟨w, hw, hwk⟩ := hrel.par_anc _ hy t ht1 ht2
    refine ⟨he, w, Relation.TransGen.tail hv ⟨_, by rw [hvu]; exact hrel.find _ hy, hw⟩,
      hkb.trans ((hib t).trans hwk), hx⟩

/-- A UID reached in `es` from the entity `us[gv ent i]` has the key of an id reached in the item
    graph from the entry `i`. -/
theorem reach_complete (F : BuildFacts fe ix ks ent item_id) (hrel : KRel fe es ds addrs us)
    {i : Nat} (hi : gv ent i < fe.attrs.length) {w : EntityUID}
    (hR : IndexReach.Reach es (us[gv ent i]'(by rw [hrel.len_us]; exact hi)) w) :
    ∃ x, IndexBuild.Reach ent item_id fe.pst fe.attrs.length (N ix) i x ∧ kb ix x = ukb w := by
  have hib : ∀ t, ib ks.buf ks.off t = ib fe.buf fe.off t := by intro t; rw [F.buf, F.off]
  induction hR with
  | @single w hs =>
    obtain ⟨d, hd, hw⟩ := hs
    rw [hrel.find _ hi] at hd
    cases hd
    obtain ⟨t, ht1, ht2, hkt⟩ := hrel.anc_par _ hi w hw
    obtain ⟨-, hlt, hkb, -⟩ := F.pars _ hi t ht1 ht2
    exact ⟨_, .base hi ht1 ht2 hlt, hkb.trans ((hib t).trans hkt)⟩
  | @tail v w' _ hs ih =>
    obtain ⟨x, hx, hkx⟩ := ih
    obtain ⟨d, hd, hw⟩ := hs
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hrel.all _ _ hd)
    have hk' : k < fe.attrs.length := by rw [← hrel.len_us]; exact hk
    obtain ⟨hidk, hentk⟩ := F.ids k hk'
    have hE := (F.ents _ hidk).ok hentk hk'
    have hkey : kb ix (gv item_id k) = ukb us[k] := hE.key.trans ((hib _).trans (hrel.key k hk'))
    obtain ⟨-, -, -, -, hxN⟩ := reach_sound F hrel hx
    have hxe : x = gv item_id k := kb_inj F.ixok hxN hidk (hkx.trans hkey.symm)
    subst hxe
    rw [hrel.find k hk'] at hd
    cases hd
    obtain ⟨t, ht1, ht2, hkt⟩ := hrel.anc_par k hk' w' hw
    obtain ⟨-, hlt, hkb, -⟩ := F.pars k hk' t ht1 ht2
    refine ⟨_, .step hx (by rw [hentk]; exact hk') (by rw [hentk]; exact ht1)
      (by rw [hentk]; exact ht2) hlt, hkb.trans ((hib t).trans hkt)⟩

end Reach

/-- **`build_index` builds the index of the transitive closure.** On a `KEntities` that holds the
    Cedar entities `es` (`KRel`, with the entity data `ds` and the addresses `addrs`), the index
    `build_index` returns satisfies `IxOK` and holds the closure `es'` of `es` (`IndexSem`), with
    entity data `ds'` that have the attributes and tags of `ds` and the same addresses; every entry
    with data has the key of a UID of `es'`, and every id of its ancestor run the key of a UID
    (`IndexKeyed`). No transitivity of `es` is assumed. -/
theorem build_index_reach (hplat : System.Platform.numBits = 64) {fe : build_index.KEntities}
    {ix : index.SortedIndex} {es es' : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID}
    (h : build_index.build_index fe = ok (.Ok ix)) (hrel : KRel fe es ds addrs us)
    (hc : IndexReach.ClosureOf es es') :
    IxOK ix ∧ ∃ ds', List.Forall₂ (fun d d' => d'.attrs = d.attrs ∧ d'.tags = d.tags) ds ds' ∧
      IndexSem ix es' ds' addrs ∧ IndexKeyed ix es' := by
  obtain ⟨ks, ent, item_id, F, C⟩ := build_index_ok_runs hplat h
  have hok := F.ixok
  have hib : ∀ t, ib ks.buf ks.off t = ib fe.buf fe.off t := by intro t; rw [F.buf, F.off]
  have hNe : ent.length = N ix := F.ent_len
  rw [hNe] at C
  -- the closed entity data, in the order of `us`
  let dflt : EntityData := ⟨Map.empty, Set.empty, Map.empty⟩
  let ds' : List EntityData := us.map fun u => (es'.find? u).getD dflt
  have hlds : ds'.length = us.length := by simp [ds']
  have hds' : ∀ k (hk : k < us.length), ∃ d', es'.find? us[k] = some d' ∧
      ds'[k]'(by rw [hlds]; exact hk) = d' ∧
      d'.attrs = (ds[k]'(by rw [hrel.len_ds, ← hrel.len_us]; exact hk)).attrs ∧
      d'.tags = (ds[k]'(by rw [hrel.len_ds, ← hrel.len_us]; exact hk)).tags ∧
      ∀ w, w ∈ d'.ancestors ↔ IndexReach.Reach es us[k] w := by
    intro k hk
    have hk' : k < fe.attrs.length := by rw [← hrel.len_us]; exact hk
    obtain ⟨d', hf', ha, ht⟩ := hc.of_es _ _ (hrel.find k hk')
    obtain ⟨d0, hd0, -, -, -, hm⟩ := hc.to_es _ _ hf'
    refine ⟨d', hf', by simp [ds', hf'], ha, ht, hm⟩
  -- the entry of every entity
  have hent_of : ∀ i < N ix, hasData ix i = true → gv ent i < fe.attrs.length := by
    intro i hi hd
    by_contra hcn
    rw [(F.ents i hi).2 (by omega)] at hd; exact absurd hd (by simp)
  refine ⟨hok, ds', ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- attributes and tags are kept
    apply List.forall₂_iff_get.mpr
    refine ⟨by rw [hlds, hrel.len_ds, hrel.len_us], fun k h1 h2 => ?_⟩
    obtain ⟨d', -, e, ha, ht, -⟩ := hds' k (by rw [← hlds]; exact h2)
    simp only [List.get_eq_getElem]
    rw [e]; exact ⟨ha, ht⟩
  · -- every entity of `es'` has an entry with data and its key
    intro u d' hf'
    obtain ⟨d, hf, -⟩ := hc.to_es u d' hf'
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hrel.all _ d hf)
    have hk' : k < fe.attrs.length := by rw [← hrel.len_us]; exact hk
    obtain ⟨hi, he⟩ := F.ids k hk'
    have hE := (F.ents _ hi).ok he hk'
    exact ⟨gv item_id k, hi, hE.key.trans ((hib k).trans (hrel.key k hk')), hE.data⟩
  · -- an entry with data is the closed entity of its key
    intro i hi hd u hku
    have hkl := hent_of i hi hd
    have hE := (F.ents i hi).ok rfl hkl
    have hkey : kb ix i = ukb (us[gv ent i]'(by rw [hrel.len_us]; exact hkl)) :=
      hE.key.trans ((hib _).trans (hrel.key _ hkl))
    have hu : u = us[gv ent i]'(by rw [hrel.len_us]; exact hkl) :=
      ukb_inj (by rw [← hkey]; exact kb_length_lt ix i) (hku.symm.trans hkey)
    subst hu
    have hkus : gv ent i < us.length := by rw [hrel.len_us]; exact hkl
    obtain ⟨d', hf', e, -, -, hm⟩ := hds' _ hkus
    refine ⟨gv ent i, by rw [hlds]; exact hkus, by rw [hrel.len_addrs]; exact hkl,
      by rw [e]; exact hf', hE.attrs.trans (hrel.attrs _ hkl), hE.tags.trans (hrel.tags _ hkl), ?_⟩
    intro u'
    rw [e, hm u']
    constructor
    · intro hR
      obtain ⟨x, hx, hkx⟩ := reach_complete F hrel hkl hR
      obtain ⟨j, hj1, hj2, hjx⟩ := ((C.runs i (by rw [← hNe] at hi ⊢; exact hi)).2.2.2.2 x).mpr
        ⟨hkl, hx⟩
      exact ⟨j, hj1, hj2, by show kb ix (gv ix.ancs j) = _; rw [hjx]; exact hkx⟩
    · rintro ⟨j, hj1, hj2, hj3⟩
      obtain ⟨-, hx⟩ := ((C.runs i hi).2.2.2.2 (gv ix.ancs j)).mp ⟨j, hj1, hj2, rfl⟩
      obtain ⟨he, v, hv, hkv, -⟩ := reach_sound F hrel hx
      have : u' = v := ukb_inj (by rw [← hkv]; exact kb_length_lt ix _) (hj3.symm.trans hkv)
      subst this; exact hv
  · -- every entry with data has the key of a UID of `es'`
    intro i hi hd
    have hkl := hent_of i hi hd
    have hE := (F.ents i hi).ok rfl hkl
    have hkus : gv ent i < us.length := by rw [hrel.len_us]; exact hkl
    obtain ⟨d', hf', -⟩ := hds' _ hkus
    exact ⟨_, d', hE.key.trans ((hib _).trans (hrel.key _ hkl)), hf'⟩
  · -- every id of a run has the key of a UID
    intro i hi hd j hj1 hj2
    obtain ⟨-, hx⟩ := ((C.runs i hi).2.2.2.2 (gv ix.ancs j)).mp ⟨j, hj1, hj2, rfl⟩
    obtain ⟨-, v, -, hkv, -⟩ := reach_sound F hrel hx
    exact ⟨v, hkv⟩

end KernelProofs.IndexBuild
