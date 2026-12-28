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

import CedarxProofs.CorrectOnBytesOverlay
import CedarxProofs.CorrectOnBytesChecked
import CedarxProofs.WithActions

/-!
# The entity overlay: the checked path

* `check_overlay_sound`: `check_overlay` returning `true` makes every added entity pass the Lean
  checker `checkEntity`. It is `check_entity_sound_at` on each of the first `k` entries of the
  overlay, whose records are in the request segment.
* `checkEntities_union`: a checked base and checked added entities make a checked combined map.
* `overlay_checked_facts`: on the checked base store that `check_store` returns
  (`OverlayRunChecked`), `Overlaid` is a store of entities that, with the schema's actions, are
  `addActions cs es`.
* `end_to_end_overlay_checked`, `end_to_end_overlay_checked_decision`: `end_to_end_overlay` with the
  schema checks in place of `InstanceOfWellFormedEnvironment`, on the checked base store:
  `WithActions` over `Overlaid` with `nbase` at least `ov.nbase + ov.k`, as `Session` passes, and
  Cedar's response on `addActions cs es`, the combined entities with the schema's actions.

Only the soundness direction of the overlay check is proved here. That a conforming added entity
is never rejected (the converse) is not a theorem yet; the differential test checks it.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Thm
open Cedar.Data
open Cedarc.Schema

namespace CedarxProofs.Overlay

open CedarxProofs CedarxProofs.Index CedarxProofs.IndexBuild CedarxProofs.CorrectOnBytes
open CedarxProofs.SchemaCheck

theorem check_overlay_loop_true {ks : schema.KSchema} {st rq : alloc.vec.Vec Std.U8}
    {si : index.SortedIndex} {li wk : alloc.vec.Vec Std.U8} {k : Std.Usize} :
    ∀ (d : Nat) (j : Std.Usize), k.val - j.val = d →
      overlay.check_overlay_loop ks st rq si li wk k j = Result.ok true →
      ∀ i : Std.Usize, j.val ≤ i.val → i.val < k.val →
        schema.check_entity ks st rq li wk si i = Result.ok true := by
  intro d
  induction d with
  | zero =>
    intro j hd h i h1 h2; omega
  | succ d ih =>
    intro j hd h i h1 h2
    rw [overlay.check_overlay_loop.eq_1] at h
    have hlt : j < k := by scalar_tac
    rw [ite_eq_left hlt] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    by_cases hbt : b = true
    · rw [ite_eq_left hbt] at h
      obtain ⟨j1, hj1, h⟩ := bind_eq_ok.mp h
      have ej1 : j1.val = j.val + 1 := by have := add_ok hj1; simpa using this
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · have : i = j := by apply UScalar.eq_of_val_eq; omega
        rw [this, hb, hbt]
      · exact ih j1 (by omega) h i (by omega) h2
    · rw [ite_eq_right hbt] at h; exact absurd (ok_inj h) (by simp)

/-- **The overlay check is sound.** If `check_overlay` accepts the overlay that holds the added
    entities `us ↦ ds` (`OvSem`), with their records in the request buffer `rq`, the Lean
    checker accepts each added entity. -/
theorem check_overlay_sound (hplat : System.Platform.numBits = 64) {s : Schema}
    {cs : CompiledSchema} (hcs : compileSchema s = .ok cs) {ks : schema.KSchema} (hK : KSR ks cs)
    {ov : overlay.Overlay} {es_a : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID} (hov : OvSem ov es_a ds addrs us)
    {bf rq : alloc.vec.Vec Std.U8}
    (hrecs : List.Forall₂ (Pack.EntAt 1 (toBytes rq)) addrs ds)
    (hcan : ∀ d ∈ ds, Canonical (.record d.attrs) ∧ Canonical (.record d.tags))
    (hanc : ∀ d ∈ ds, d.ancestors.WellFormed) (hdist : ActsDistinct cs)
    (h : overlay.check_overlay ks bf rq ov = Result.ok true) :
    ∀ j (hj : j < us.length), Cedarc.Schema.checkEntity cs us[j] (ds[j]'(by have := hov.lens.1; omega)) = true := by
  intro j hj
  have hlens := hov.lens
  unfold overlay.check_overlay at h
  obtain ⟨k, hk, h⟩ := bind_eq_ok.mp h
  have ek : k.val = us.length := by
    have := lift_eq hk; rw [this]; simp only [U32.cast_Usize_val_eq]; exact hov.kk
  have hjb : j < 2^UScalarTy.Usize.numBits := by
    have hk64 : k.val ≤ Usize.max := by scalar_tac
    rw [usize_max_of hplat] at hk64
    simp only [UScalarTy.numBits, hplat]; omega
  let ju : Std.Usize := UScalar.ofNatCore j hjb
  have hju : ju.val = j := UScalar.ofNatCore_val_eq hjb
  have hce := check_overlay_loop_true (k.val - (0#usize).val) 0#usize rfl h ju (by simp)
    (by rw [hju, ek]; exact hj)
  have hjd : j < ds.length := by omega
  have hja : j < addrs.length := by omega
  have hmem : ds[j] ∈ ds := List.getElem_mem _
  obtain ⟨hca, hct⟩ := hcan _ hmem
  have hEk := Forall₂.getElem' hrecs j hja hjd
  let li := alloc.vec.Vec.new Std.U8
  let wk := alloc.vec.Vec.new Std.U8
  have hA : OCorr (Mem.ofVecs bf rq li wk) (.record ds[j].attrs) (toU32 addrs[j].1) := by
    have := hEk.1 _ (Pack.segIs_rq bf rq li wk); rwa [erase_of_canonical _ hca] at this
  have hT : OCorr (Mem.ofVecs bf rq li wk) (.record ds[j].tags) (toU32 addrs[j].2) := by
    have := hEk.2 _ (Pack.segIs_rq bf rq li wk); rwa [erase_of_canonical _ hct] at this
  have hN : ju.val < N ov.ix := by rw [hju]; have := hov.k_le; omega
  exact check_entity_sound_at hplat hcs hK hov.ixok hN (by rw [hju]; exact hov.key j hj)
    (hanc _ hmem) ⟨hca, hct⟩ (by rw [hju]; exact hov.attrs j hj) (by rw [hju]; exact hov.tags j hj)
    hA hT (by rw [hju]; exact hov.anc j hj) hdist hce

/-- A checked base and checked added entities make a checked combined map. -/
theorem checkEntities_union {cs : CompiledSchema} {es_b es_a es : Entities}
    (hcomb : Overlays es_b es_a es)
    (hb : Cedarc.Schema.checkEntities cs es_b = true)
    (ha : ∀ u d, es_a.find? u = some d → Cedarc.Schema.checkEntity cs u d = true) :
    Cedarc.Schema.checkEntities cs es = true := by
  simp only [Cedarc.Schema.checkEntities, Bool.and_eq_true, List.all_eq_true] at hb ⊢
  obtain ⟨hb1, hb2⟩ := hb
  refine ⟨fun p hp => ?_, fun a ha => ?_⟩
  · rcases (hcomb.2.2.2.2 p).mp hp with h | ⟨h, -⟩
    · exact ha p.1 p.2 ((Map.in_list_iff_find?_some hcomb.2.1).mp h)
    · exact hb1 p h
  · have hc := hb2 a ha
    obtain ⟨d, hd⟩ := Map.contains_iff_some_find?.mp hc
    rw [Map.contains_iff_some_find?, find_comb hcomb]
    cases es_a.find? a.uid with
    | some d' => exact ⟨d', rfl⟩
    | none => exact ⟨d, hd⟩

/-! ### The checked base store

`end_to_end_overlay_checked` is `end_to_end_overlay` on the base store that a `Session` reads over
a checked store: the packed store `bf` of `es_b`, indexed into `ix0`, then `check_store ks bf ix0`,
which returns the buffer `bf'` and the index `ix` (`OverlayRunChecked`). `ix` holds the entities
of `es_b` that are not actions of the schema (`dropActions cs es_b`), and `prepare_overlay` closes
the ancestors of each added entity over them. On a run that the checks accept, these are the
ancestors of the added entity in `es_a`, and the entities of the run with the schema's actions are
`addActions cs es`. -/

/-- The run of `OverlayRun` on the checked base store: the base `es_b` packed into `bf` and
    indexed into `ix0`, `check_store ks bf ix0` returned `empty`, `bf'` and `ix`, and
    `prepare_overlay` ran on `ix`. The added entities and the combined map are as in
    `OverlayRun`: the ancestors of an added entity are its direct parents and their ancestors in
    `es_b`. -/
structure OverlayRunChecked (req : Request) (es_b es_a es : Entities) (ks : schema.KSchema)
    (bf bf' rq0 rq : alloc.vec.Vec Std.U8) (vars : exec.Vars)
    (ix : index.SortedIndex) (empty : Std.U32) (ov : overlay.Overlay) : Prop where
  request : MainCrateRequest req rq0 vars
  base : ∃ fe ix0, MainCrateStore es_b bf fe ∧ build_index.build_index fe = Result.ok (.Ok ix0) ∧
    actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix)
  added : ∃ (fe0 : build_index.KEntities) (ds : List EntityData) (addrs : List (Std.U32 × Std.U32))
      (us : List EntityUID) (pps : List (List EntityUID)) (sc0 sc : build_index.KEntities)
      (ov0 : overlay.Overlay),
    MainCrateOverlay es_a rq0 rq fe0 ds addrs us pps ∧
    (∀ j (hj : j < us.length) w, w ∈ (ds[j]!).ancestors ↔ OvAnc es_b us pps j w) ∧
    overlay.prepare_overlay ix fe0 sc0 ov0 = Result.ok (.Ok (), sc, ov)
  comb : Overlays es_b es_a es

/-- The ancestors of `p` in `es`, as a list. -/
def ancList (es : Entities) (p : EntityUID) : List EntityUID :=
  ((es.find? p).map (fun d => d.ancestors.toList)).getD []

/-- `d` with the ancestors `ps` and the ancestors in `es` of each member of `ps`. -/
def closeDirect (es : Entities) (ps : List EntityUID) (d : EntityData) : EntityData :=
  { d with ancestors := Set.make (ps ++ ps.flatMap (ancList es)) }

theorem closeDirect_mem (es : Entities) (ps : List EntityUID) (d : EntityData) (w : EntityUID) :
    w ∈ (closeDirect es ps d).ancestors ↔
      w ∈ ps ∨ ∃ q ∈ ps, ∃ dq, es.find? q = some dq ∧ w ∈ dq.ancestors := by
  simp only [closeDirect]
  rw [Set.mem_make, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | ⟨q, hq, hw⟩)
    · exact Or.inl h
    · refine Or.inr ⟨q, hq, ?_⟩
      simp only [ancList] at hw
      cases hf : es.find? q with
      | none => rw [hf] at hw; simp at hw
      | some dq =>
        rw [hf] at hw
        exact ⟨dq, rfl, (Set.mem_elts_iff_mem_set _ _).mp hw⟩
  · rintro (h | ⟨q, hq, dq, hf, hw⟩)
    · exact Or.inl h
    · refine Or.inr ⟨q, hq, ?_⟩
      simp only [ancList, hf, Option.map_some, Option.getD_some]
      exact (Set.mem_elts_iff_mem_set _ _).mpr hw

/-- **`closeActions` keeps an accepted entity.** Let `cs` be the compiled schema of `sch`, with an
    environment `env`. If `checkEntity` accepts `u` with the data `d` (`h`) and the ancestor set
    of `d` is well formed (`hwf`), then the data that `closeActions` gives `d` is `d`. -/
theorem closeFn_eq_of_checkEntity {sch : Schema} {cs : CompiledSchema}
    (hcs : compileSchema sch = .ok cs) {env : TypeEnv} (henv : env ∈ sch.environments)
    {u : EntityUID} {d : EntityData} (h : checkEntity cs u d = true)
    (hwf : d.ancestors.WellFormed) : StoreCheck.closeFn cs u d = d := by
  by_cases hany : cs.acts.any (·.uid == u) = true
  · obtain ⟨b, hb, hbu⟩ := List.any_eq_true.mp hany
    have hbu' : b.uid = u := by simpa using hbu
    have hno : cs.ets.find? (·.ety == u.ty) = none := by
      have := (Cedarc.Schema.Thm.env_action_facts hcs henv hb).1
      rwa [hbu'] at this
    obtain ⟨-, -, a, ha, htl⟩ := StoreCheck.check_act h hno
    have hamem := Cedarc.Schema.Thm.find?_mem ha
    have hmemA : ∀ w, w ∈ d.ancestors ↔ w ∈ a.ancestors := fun w => by
      rw [← htl]; exact (Set.mem_elts_iff_mem_set _ _).symm
    refine StoreCheck.entityData_eq (StoreCheck.closeFn_attrs cs u d) ?_
      (StoreCheck.closeFn_tags cs u d)
    apply SchemaCheck.set_eq_of_mem
      (by simp only [StoreCheck.closeFn, hany, ↓reduceIte]; exact Set.make_wf _) hwf
    intro w
    rw [StoreCheck.closeFn_mem hany]
    constructor
    · rintro (hw | ⟨p, hp, hw⟩)
      · exact hw
      · cases hfp : cs.acts.find? (·.uid == p) with
        | none => simp [StoreCheck.closeAnc, hfp] at hw
        | some c =>
          rw [StoreCheck.closeAnc_of_find? hfp] at hw
          have hcp : c.uid = p := by simpa using List.find?_some hfp
          exact (hmemA w).mpr (StoreCheck.act_anc_trans hcs henv hamem
            (Cedarc.Schema.Thm.find?_mem hfp) (by rw [hcp]; exact (hmemA p).mp hp) hw)
    · exact Or.inl
  · exact StoreCheck.closeFn_off (by simpa using hany) d

/-- When `prepare_overlay` returns `Ok`, the added UIDs `us` are distinct (rule 3). -/
theorem prepare_overlay_nodup (hplat : System.Platform.numBits = 64)
    {ix : index.SortedIndex} (hixok : IxOK ix) {fe0 : build_index.KEntities}
    {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID} {ps : List (List EntityUID)}
    (hd : KDirect fe0 addrs us ps) {sc0 : build_index.KEntities} {ov0 : overlay.Overlay}
    {sc : build_index.KEntities} {ov : overlay.Overlay}
    (hprep : overlay.prepare_overlay ix fe0 sc0 ov0 = Result.ok (.Ok (), sc, ov)) : us.Nodup := by
  have H := prepare_overlay_facts hplat ix hixok fe0 sc0 ov0
  rw [hprep, WP.spec_ok] at H
  obtain ⟨-, -, hval, -⟩ := H rfl
  have hus := hd.len_us
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij he
  apply (hval j (by omega)).dup i hij
  rw [hd.key i (by omega), hd.key j (by omega), he]

/-- **The facts of a checked run with added entities.** Let `cs` be the compiled schema of `sch`,
    with an environment `env`, and `ks` its kernel tables (`hK`) in the order that `cedarc` writes
    (`hO`). Let the run `hrun` be on the checked base store, with canonical inputs (`hin`), the
    ancestor sets of the combined entities well formed (`hanc_wf`) and a transitively closed base
    (`htr_b`). If `check_overlay` returns `true` on the overlay (`hco`), then there are entities
    `es'` (the entities of `es_b` that are not actions of `cs`, and the added entities) such that
    `Overlaid` over `ix` is a store of `es'` whose ids are below `ov.nbase + ov.k`, `bf'` holds the
    record with no fields at `empty`, the inputs are canonical on `es'`, `checkEntities` accepts
    `insertActions cs es'`, and `insertActions cs es'` is `addActions cs es`. -/
theorem overlay_checked_facts (hplat : System.Platform.numBits = 64)
    {sch : Schema} {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {env : TypeEnv} (henv : env ∈ sch.environments) {ks : schema.KSchema} (hK : KSR ks cs)
    (hO : SchemaComplete.OrderR ks cs)
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {bf bf' rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {empty : Std.U32} {ov : overlay.Overlay}
    (hrun : OverlayRunChecked req es_b es_a es ks bf bf' rq0 rq vars ix empty ov)
    (hco : overlay.check_overlay ks bf' rq ov = Result.ok true) :
    ∃ es', Pack.ReqR rq req vars ∧
      (∀ li wk, StoreR (Mem.ofVecs bf' rq li wk) (OvI Index.EI) ⟨ix, ov⟩ es') ∧
      (∀ a u s o n id, KeyAt s o n u → (OvI Index.EI).entity ⟨ix, ov⟩ a s o n = Result.ok (some id) →
        id.val < ov.nbase.val + ov.k.val) ∧
      Pack.Holds 0 (toBytes bf') (.record Map.empty) (toU32 empty) ∧
      Cedarc.Compiler.InputsCanonical req es' ∧
      checkEntities cs (insertActions cs es') = true ∧
      insertActions cs es' = addActions cs es := by
  have hdist := acts_distinct_env hcs henv
  have hcomb := hrun.comb
  obtain ⟨fe, ix0, hstore, hix0, hchk⟩ := hrun.base
  obtain ⟨fe0, ds, addrs, us, pps, sc0, sc, ov0, hmc, hclos, hprep⟩ := hrun.added
  have hd := hmc.direct
  have hlds := hd.len_ds
  have hlus := hd.len_us
  have hwfb : Map.WellFormed es_b := hcomb.1
  have hwfa : Map.WellFormed es_a := hcomb.2.1
  have hwfd : Map.WellFormed (StoreCheck.dropActions cs es_b) := StoreCheck.dropActions_wf cs hwfb
  -- the checked base: `ix` holds the entities of `es_b` that are not actions
  obtain ⟨hce, hextb, hhold, hdrop⟩ := StoreCheck.check_store_run hplat hchk
  obtain ⟨dsb, addrsb, hok0, hS0, -, hmemb⟩ := StoreCheck.store_facts hplat hstore hix0 htr_b
  obtain ⟨hEb, hatb⟩ := hmemb bf' hextb
  have hD := StoreCheck.drop_actions_sem hK hO hdist hok0 hS0
  rw [hdrop, WP.spec_ok] at hD
  obtain ⟨-, -, hixok, hsem, -, -⟩ := hD
  -- the closed check of a base entity that no added entity shadows
  have hbchk : ∀ u db, es_b.find? u = some db → es_a.find? u = none →
      checkEntity cs u (StoreCheck.closeFn cs u db) = true := by
    intro u db hf ha
    have hfe : es.find? u = some db := by rw [find_base hcomb ha, hf]
    unfold schema.check_entities_closed schema.entries_closed_ok at hce
    have hEnt := StoreCheck.entries_closed_ok_loop_ok 0#usize hce
    have hsmall := hok0.small
    obtain ⟨i, hi, hki, hdi⟩ := hS0.complete u db hf
    have hib : i < 2^UScalarTy.Usize.numBits := by
      simp only [UScalarTy.numBits, hplat]; omega
    let iu : Std.Usize := UScalar.ofNatCore i hib
    have hiu : iu.val = i := UScalar.ofNatCore_val_eq hib
    have hce1 := hEnt iu (Nat.zero_le _) (by rw [hiu]; simp [N] at hi ⊢; exact hi)
      (by rw [hiu]; exact hdi)
    exact StoreCheck.check_entity_closed_sound_of_canonical hplat hcs henv hK hok0 hS0 hEb
      (by rw [hiu]; exact hi) (by rw [hiu]; exact hdi) (by rw [hiu]; exact hki) hf
      (hin.2.1 u db hfe) (hanc_wf u db hfe) hce1
  -- the added entities as `prepare_overlay` closes them over the entities of `ix`
  have hnd : us.Nodup := prepare_overlay_nodup hplat hixok hd.toKDirect hprep
  have hidx : ∀ j (hj : j < us.length), us.idxOf us[j] = j := fun j hj =>
    List.Nodup.idxOf_getElem hnd j hj
  have hclosB : ∀ j (hj : j < us.length) w,
      w ∈ (ds[j]'(by omega)).ancestors ↔ OvAnc es_b us pps j w := by
    intro j hj w
    rw [← getElem!_pos ds j (by omega)]
    exact hclos j hj w
  obtain ⟨ds', hlen', hget'⟩ : ∃ ds' : List EntityData, ds'.length = ds.length ∧
      ∀ j (h1 : j < ds'.length) (h2 : j < ds.length),
        ds'[j] = closeDirect (StoreCheck.dropActions cs es_b) pps[j]! ds[j] :=
    ⟨ds.mapIdx (fun j d => closeDirect (StoreCheck.dropActions cs es_b) pps[j]! d), by simp,
      fun j h1 h2 => by simp⟩
  obtain ⟨es_a', hwfa', hfa'⟩ : ∃ m : Entities, Map.WellFormed m ∧ ∀ u,
      m.find? u = (es_a.find? u).map (closeDirect (StoreCheck.dropActions cs es_b) pps[us.idxOf u]!) := by
    refine ⟨Map.mk (es_a.toList.map fun p =>
      (p.1, closeDirect (StoreCheck.dropActions cs es_b) pps[us.idxOf p.1]! p.2)), ?_, ?_⟩
    · rw [Map.wf_iff_sorted] at hwfa ⊢
      simp only [Map.toList_mk_id]
      refine (List.map_eq_implies_sortedBy ?_).mp hwfa
      simp only [List.map_map]
      apply List.map_congr_left
      intro ⟨a, b⟩ _; rfl
    · intro u
      rw [StoreCheck.mk_map_find? (f := fun p =>
        (p.1, closeDirect (StoreCheck.dropActions cs es_b) pps[us.idxOf p.1]! p.2)) (fun _ => rfl),
        Map.find?_eq_toList_find?, Option.map_map]
      cases hf : es_a.toList.find? (·.fst == u) with
      | none => rfl
      | some p =>
        obtain ⟨a, b⟩ := p
        have hp : a = u := by simpa using List.find?_some hf
        subst hp
        rfl
  have hd' : KRelDirect fe0 es_a' ds' addrs us pps :=
    { hd.toKDirect with
      len_ds := by rw [hlen']; exact hd.len_ds
      find := fun k hk => by
        rw [hfa', hd.find k hk, Option.map_some, hidx k (by omega), hget' k (by omega) (by omega)]
      all := fun u d h => by
        rw [hfa'] at h
        obtain ⟨d0, h0, -⟩ := Option.map_eq_some_iff.mp h
        exact hd.all u d0 h0 }
  have hclos1 : ∀ j (hj : j < us.length) w,
      w ∈ (ds'[j]'(by omega)).ancestors ↔ OvAnc (StoreCheck.dropActions cs es_b) us pps j w := by
    intro j hj w
    rw [hget' j (by omega) (by omega), closeDirect_mem]
    exact ⟨fun h => ⟨hj, h⟩, fun ⟨_, h⟩ => h⟩
  obtain ⟨hov, hnb, hdisj1, -, hnoadd, -⟩ := prepare_overlay_spec hplat hixok hsem hd' hclos1 hprep
  -- the records of the added entities
  obtain ⟨stk, stk2, items', hpk', hargs'⟩ := hmc.pack
  have hs1 : (1#u32 : Std.U32).val < 4 := by decide
  obtain ⟨hext, -, hrecs⟩ := Pack.pack_store_spec hplat hs1 hpk' hargs'
  have hs1' : (1#u32 : Std.U32).val = 1 := by decide
  rw [hs1'] at hrecs
  have hlad := hrecs.length_eq
  have hrecs' : List.Forall₂ (Pack.EntAt 1 (toBytes rq)) addrs ds' :=
    StoreCheck.forall₂_of_getElem (by omega) fun k h1 h2 => by
      rw [hget' k h2 (by omega)]
      exact StoreCheck.entAt_congr rfl rfl (Forall₂.getElem' hrecs k h1 (by omega))
  have hcanA : ∀ k (hk : k < ds.length),
      Canonical (.record ds[k].attrs) ∧ Canonical (.record ds[k].tags) := fun k hk =>
    hin.2.1 _ _ (find_added hcomb (hd.find k (by omega)))
  have hmemds' : ∀ d ∈ ds', ∃ k, ∃ hk : k < ds.length,
      d = closeDirect (StoreCheck.dropActions cs es_b) pps[k]! ds[k] := by
    intro d hd''
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd''
    exact ⟨k, by omega, hget' k hk (by omega)⟩
  have hco' := check_overlay_sound hplat hcs hK hov hrecs'
    (fun d hd'' => by obtain ⟨k, hk, rfl⟩ := hmemds' d hd''; exact hcanA k hk)
    (fun d hd'' => by obtain ⟨k, hk, rfl⟩ := hmemds' d hd''; exact Set.make_wf _)
    hdist hco
  -- on a run that the checks accept, the closure over `ix` is the closure over `es_b`
  have hsame : ∀ j (hj : j < us.length), ds'[j]'(by omega) = ds[j]'(by omega) := by
    intro j hj
    have hc := hco' j hj
    have hfa : es_a.find? us[j] = some ds[j] := hd.find j (by omega)
    have hwfd' := hanc_wf _ _ (find_added hcomb hfa)
    rw [hget' j (by omega) (by omega)] at hc ⊢
    refine StoreCheck.entityData_eq rfl ?_ rfl
    apply SchemaCheck.set_eq_of_mem (Set.make_wf _) hwfd'
    intro w
    show w ∈ (closeDirect _ pps[j]! ds[j]).ancestors ↔ _
    constructor
    · intro h
      rcases (closeDirect_mem _ _ _ w).mp h with h | ⟨q, hq, dq, hfq, hw⟩
      · exact (hclosB j hj w).mpr ⟨hj, Or.inl h⟩
      · rw [StoreCheck.dropActions_find?] at hfq
        split at hfq
        · cases hfq
        · exact (hclosB j hj w).mpr ⟨hj, Or.inr ⟨q, hq, dq, hfq, hw⟩⟩
    · intro h
      rcases (hclosB j hj w).mp h with ⟨-, h | ⟨q, hq, dq, hfq, hw⟩⟩
      · exact (closeDirect_mem _ _ _ w).mpr (Or.inl h)
      · by_cases hqa : cs.acts.any (·.uid == q) = true
        · -- `q` is an action, so `us[j]` is an action, and `w` is one of its schema ancestors
          have hqD : q ∈ (closeDirect (StoreCheck.dropActions cs es_b) pps[j]! ds[j]).ancestors :=
            (closeDirect_mem _ _ _ q).mpr (Or.inl hq)
          obtain ⟨b, hb, hbq⟩ := List.any_eq_true.mp hqa
          have hbq' : b.uid = q := by simpa using hbq
          cases hx : cs.ets.find? (·.ety == us[j].ty) with
          | some x =>
            obtain ⟨y, hy, hyt⟩ := StoreCheck.ets_anc_ty hcs henv
              (Cedarc.Schema.Thm.find?_mem hx) (StoreCheck.check_ets hc hx q hqD)
            exact absurd (by rw [hyt, hbq']) (StoreCheck.act_no_ets hcs henv hb hy)
          | none =>
            obtain ⟨-, -, a, ha, htl⟩ := StoreCheck.check_act hc hx
            have hmemA : ∀ w, w ∈ (closeDirect (StoreCheck.dropActions cs es_b) pps[j]!
                ds[j]).ancestors ↔ w ∈ a.ancestors := fun w => by
              rw [← htl]; exact (Set.mem_elts_iff_mem_set _ _).symm
            have hqn : es_a.find? q = none := by
              cases hq' : es_a.find? q with
              | none => rfl
              | some dq' => exact absurd (hd.all q dq' hq') (hnoadd j hj q hq)
            have hcq := hbchk q dq hfq hqn
            have hnoq : cs.ets.find? (·.ety == q.ty) = none := by
              have := (Cedarc.Schema.Thm.env_action_facts hcs henv hb).1
              rwa [hbq'] at this
            obtain ⟨c, hc', -, -, hinq, -⟩ := StoreCheck.closeFn_act_of_checkEntity hnoq hcq
            have hcu : c.uid = q := by simpa using List.find?_some hc'
            exact (hmemA w).mpr (StoreCheck.act_anc_trans hcs henv
              (Cedarc.Schema.Thm.find?_mem ha) (Cedarc.Schema.Thm.find?_mem hc')
              (by rw [hcu]; exact (hmemA q).mp hqD) (hinq w hw))
        · refine (closeDirect_mem _ _ _ w).mpr (Or.inr ⟨q, hq, dq, ?_, hw⟩)
          rw [StoreCheck.dropActions_find?, ite_eq_right_of_eq_false _ _ (eq_false hqa)]
          exact hfq
  have hds : ds' = ds := List.ext_getElem (by omega) fun j h1 h2 => hsame j (by omega)
  have hes : es_a' = es_a := by
    apply Map.find?_ext hwfa' hwfa
    intro u
    rw [hfa']
    cases hu : es_a.find? u with
    | none => rfl
    | some d =>
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hd.all u d hu)
      rw [hd.find j (by omega)] at hu
      obtain rfl := Option.some_inj.mp hu
      simp only [Option.map_some, hidx j hj]
      rw [← hget' j (by omega) (by omega), hsame j hj]
  rw [hds, hes] at hov
  rw [hes] at hdisj1
  rw [hds] at hrecs'
  have hentA : ∀ u d, es_a.find? u = some d → checkEntity cs u d = true := by
    intro u d hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hd.all u d hu)
    rw [hd.find j (by omega)] at hu
    obtain rfl := Option.some_inj.mp hu
    rw [← hsame j hj]
    exact hco' j hj
  have hcan' : ∀ d ∈ ds, Canonical (Cedarx.InstrSem.erase (.record d.attrs)) ∧
      Canonical (Cedarx.InstrSem.erase (.record d.tags)) := by
    intro d hd''
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd''
    obtain ⟨-, h1, -, h2⟩ := Forall₂.getElem' hargs' k (by rw [hargs'.length_eq]; exact hk) hk
    exact ⟨h1, h2⟩
  -- the combined map
  let es' : Entities := Map.make (es_a.toList ++ (StoreCheck.dropActions cs es_b).toList)
  have hwf' : Map.WellFormed es' := Map.make_wf _
  have hfind' : ∀ u, es'.find? u =
      (match es_a.find? u with | some d => some d | none => (StoreCheck.dropActions cs es_b).find? u) := by
    intro u
    simp only [es']
    rw [Map.make_find?_eq_list_find?, List.find?_append, Map.find?_eq_toList_find? es_a,
      Map.find?_eq_toList_find? (StoreCheck.dropActions cs es_b)]
    cases es_a.toList.find? (fun x => x.fst == u) <;> rfl
  have hcomb' : Overlays (StoreCheck.dropActions cs es_b) es_a es' := by
    refine ⟨hwfd, hwfa, hwf', hfind', ?_⟩
    rintro ⟨k, v⟩
    rw [Map.in_list_iff_find?_some hwf', Map.in_list_iff_find?_some hwfa,
      Map.in_list_iff_find?_some hwfd, hfind']
    cases es_a.find? k <;> simp
  have hb : ∀ li wk, StoreR (Mem.ofVecs bf' rq li wk) Index.EI ix
      (StoreCheck.dropActions cs es_b) := fun li wk =>
    StoreCheck.storeR_of_sem_at hixok hsem hatb rq li wk
  have hbid : ∀ a u s o n id, KeyAt s o n u → Index.EI.entity ix a s o n = Result.ok (some id) →
      id.val < ov.nbase.val := by
    intro a u s o n id hk he
    rw [hnb]; exact indexEI_entity_lt hixok hk he
  have hsto := overlaid_storeR Index.EI ix hb hbid hov hrecs' hcan' hdisj1 hcomb'
  have hbid' : ∀ a u s o n id, KeyAt s o n u →
      (OvI Index.EI).entity ⟨ix, ov⟩ a s o n = Result.ok (some id) →
      id.val < ov.nbase.val + ov.k.val := by
    intro a u s o n id hk he
    obtain ⟨hq, hq8⟩ := keyAt_bounds hk
    obtain ⟨r1, hf1, hp1⟩ := of_spec (ov_find_spec hov s o n hq hq8)
    have he' : overlay.Overlaid.Insts.Cedarx_kernelExecEntities.entity Index.EI ⟨ix, ov⟩ a s o n =
        Result.ok (some id) := he
    unfold overlay.Overlaid.Insts.Cedarx_kernelExecEntities.entity at he'
    rw [hf1] at he'
    simp only [bind_ok] at he'
    cases r1 with
    | none => have := hbid a u s o n id hk he'; omega
    | some j =>
      obtain ⟨hj, -⟩ := hp1
      simp only [lift, bind_ok, Result.ok.injEq, Option.some.injEq] at he'
      subst he'
      have hsmall := hov.small
      have hkk := hov.kk
      have hsz : UScalar.size .U32 = 2^32 := by simp [U32.size, U32.numBits]
      rw [core.num.U32.wrapping_add_val_eq, Nat.mod_eq_of_lt (by rw [hsz]; omega)]
      omega
  -- the checks on `es'`
  have hent : checkEntities cs (insertActions cs es') = true := by
    apply Cedarc.Schema.Thm.checkEntities_insertActions hcs henv hwf'
    intro p hp
    rcases (hcomb'.2.2.2.2 p).mp hp with h | ⟨h, hna⟩
    · exact hentA p.1 p.2 ((Map.in_list_iff_find?_some hwfa).mp h)
    · have hf := (Map.in_list_iff_find?_some hwfd).mp h
      rw [StoreCheck.dropActions_find?] at hf
      split at hf
      · cases hf
      · rename_i hqa
        have := hbchk p.1 p.2 hf hna
        rwa [StoreCheck.closeFn_off (by simpa using hqa)] at this
  have hcanE : Cedarc.Compiler.EsCanonical es' := by
    intro u d hf
    rw [hfind'] at hf
    cases hau : es_a.find? u with
    | some d0 =>
      rw [hau] at hf
      cases hf
      exact hin.2.1 u _ (find_added hcomb hau)
    | none =>
      rw [hau] at hf
      simp only at hf
      rw [StoreCheck.dropActions_find?] at hf
      split at hf
      · cases hf
      · exact hin.2.1 u d (by rw [find_base hcomb hau]; exact hf)
  refine ⟨es', reqR_extend (request_facts hplat hrun.request) hext, hsto, hbid', hhold,
    ⟨hin.1, hcanE, hwf'⟩, hent, ?_⟩
  -- the entities of the run with the schema's actions
  apply Map.find?_ext (Cedarc.Schema.Thm.insertActions_wf cs hwf')
    (Cedarc.Schema.Thm.insertActions_wf cs (StoreCheck.closeActions_wf cs hcomb.2.2.1))
  intro u
  simp only [Cedarc.Schema.Thm.insertActions_find?, StoreCheck.closeActions_find?]
  rw [hfind', find_comb hcomb u]
  cases hau : es_a.find? u with
  | some d =>
    simp only [Option.map_some, Option.some_or]
    rw [closeFn_eq_of_checkEntity hcs henv (hentA u d hau) (hanc_wf u d (find_added hcomb hau))]
  | none =>
    simp only
    rw [StoreCheck.dropActions_find?]
    by_cases hua : cs.acts.any (·.uid == u) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hua)]
      cases hfb : es_b.find? u with
      | none => rfl
      | some db =>
        have hc := hbchk u db hfb hau
        obtain ⟨b, hb, hbu⟩ := List.any_eq_true.mp hua
        have hbu' : b.uid = u := by simpa using hbu
        have hno : cs.ets.find? (·.ety == u.ty) = none := by
          rw [← hbu']; exact (Cedarc.Schema.Thm.env_action_facts hcs henv hb).1
        obtain ⟨hae, hte, a, ha, htl⟩ := StoreCheck.check_act hc hno
        have hak := (Cedarc.Schema.Thm.env_action_facts hcs henv
          (Cedarc.Schema.Thm.find?_mem ha)).2
        simp only [Option.map_some, Option.some_or, Option.none_or, ha, Option.some.injEq]
        refine StoreCheck.entityData_eq hae.symm ?_ hte.symm
        simp only [Cedarc.Schema.actionData]
        exact ((Cedarc.Schema.Thm.set_toList_inj).mp (htl.trans hak.symm)).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hua)]
      have hua' : cs.acts.any (·.uid == u) = false := by simpa using hua
      cases es_b.find? u <;> simp [StoreCheck.closeFn_off hua']

/-- **End to end with added entities, checked.** Let the compiled policies `kps` and the program
    `fp` come from `bytes` (`hc`, `hdec`, `hload`), and the kernel tables `ks` from the compiled
    schema `sbytes` of `sch` (`hsc`, `hsdec`, `hcs`). Let the run `hrun` be on the checked base
    store (`OverlayRunChecked`): `check_store` on the packed base returned the buffer `bf'` and the
    index `ix`, and `prepare_overlay` ran on `ix`. Let the inputs be canonical (`hin`), the
    ancestor sets of the combined entities well formed (`hanc_wf`) and the base transitively
    closed (`htr_b`). If `check_request` accepts the request without the added records (`hcr`)
    and `check_overlay` accepts the added entities (`hco`), and `nbase` is at least
    `ov.nbase + ov.k` (`hnb`, as `Session` passes), then `is_authorized` over `WithActions` on the
    overlaid store returns Cedar's response on `addActions cs es`, the combined entities with the
    schema's actions. -/
theorem end_to_end_overlay_checked (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps_ sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {bf bf' rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {empty : Std.U32} {ov : overlay.Overlay}
    (hrun : OverlayRunChecked req es_b es_a es ks bf bf' rq0 rq vars ix empty ov)
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq0 e2 e3 vars = Result.ok true)
    (hco : overlay.check_overlay ks bf' rq ov = Result.ok true)
    {nbase : Std.U32} (hnb : ov.nbase.val + ov.k.val ≤ nbase.val)
    (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = cepa.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI (OvI Index.EI)) fp kps.links lx kps.effects bf' rq vars
        ⟨⟨ix, ov⟩, ks, nbase, empty⟩ wk stack
        refs fields res tres permits forbids erroring ⦃ r => Authz.AuthzPost ps_ req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) =
              ps_.filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) =
              ps_.filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps_[x.1.val]!.id) =
              ps_.filterMap (errored · req (Cedarc.Schema.addActions cs es)) ⦄) := by
  obtain ⟨cs', hcs', hK, hO, hE⟩ := WithActions.decode_schema_full hplat hsc sv hsv hsdec
  rw [hcs] at hcs'
  cases hcs'
  have hR0 := request_facts hplat hrun.request
  have hreqOK := check_request_sound e1 rq0 e2 e3 hplat hcs hK hR0 hin.1 hcr
  obtain ⟨env0, henv0⟩ := env_of_checkRequest hcs hin.1 hreqOK
  have hdist := acts_distinct_env hcs henv0
  have hlK := hK.2.2.length_eq
  obtain ⟨es', hR, hsto0, hbid, hhold, hin', hent, heq⟩ := overlay_checked_facts hplat hcs henv0
    hK hO hin hanc_wf htr_b hrun hco
  have hin1 : Cedarc.Compiler.InputsCanonical req (insertActions cs es') :=
    ⟨hin'.1, Cedarc.Schema.Thm.insertActions_esCanonical cs hin'.2.1,
      Cedarc.Schema.Thm.insertActions_wf cs hin'.2.2⟩
  obtain ⟨env, hmem, hwf⟩ := Cedarc.Schema.Thm.checked_instance hcs hreqOK hent hin1
  have hsto : ∀ li wk, StoreR (Mem.ofVecs bf' rq li wk) (WithActions.WAI (OvI Index.EI))
      ⟨⟨ix, ov⟩, ks, nbase, empty⟩ (insertActions cs es') := fun li wk =>
    WithActions.withActions_storeR (OvI Index.EI) ⟨ix, ov⟩ (hsto0 li wk) hK hO hdist hE
      (fun a u s o n id hk he => by have := hbid a u s o n id hk he; omega) (by omega)
      (hhold _ (Pack.segIs_st bf' rq li wk))
  rw [← heq]
  exact WithActions.end_to_end_on hplat hc v hv hdec hload hmem hwf hin1 hR
    (WithActions.WAI (OvI Index.EI)) _ (WithActions.waI_large _ _ (ovI_large ix ov)) hsto

/-- **End to end with added entities, checked, decision program.** As
    `end_to_end_overlay_checked`, for a decision program: `decide` returns Cedar's decision on
    `addActions cs es`. -/
theorem end_to_end_overlay_checked_decision (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps_ sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {bf bf' rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {empty : Std.U32} {ov : overlay.Overlay}
    (hrun : OverlayRunChecked req es_b es_a es ks bf bf' rq0 rq vars ix empty ov)
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq0 e2 e3 vars = Result.ok true)
    (hco : overlay.check_overlay ks bf' rq ov = Result.ok true)
    {nbase : Std.U32} (hnb : ov.nbase.val + ov.k.val ≤ nbase.val)
    (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = cepa.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI (OvI Index.EI)) fp kps.links lx bf' rq vars
        ⟨⟨ix, ov⟩, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) ps_).decision = .allow)) ⦄) := by
  obtain ⟨cs', hcs', hK, hO, hE⟩ := WithActions.decode_schema_full hplat hsc sv hsv hsdec
  rw [hcs] at hcs'
  cases hcs'
  have hR0 := request_facts hplat hrun.request
  have hreqOK := check_request_sound e1 rq0 e2 e3 hplat hcs hK hR0 hin.1 hcr
  obtain ⟨env0, henv0⟩ := env_of_checkRequest hcs hin.1 hreqOK
  have hdist := acts_distinct_env hcs henv0
  have hlK := hK.2.2.length_eq
  obtain ⟨es', hR, hsto0, hbid, hhold, hin', hent, heq⟩ := overlay_checked_facts hplat hcs henv0
    hK hO hin hanc_wf htr_b hrun hco
  have hin1 : Cedarc.Compiler.InputsCanonical req (insertActions cs es') :=
    ⟨hin'.1, Cedarc.Schema.Thm.insertActions_esCanonical cs hin'.2.1,
      Cedarc.Schema.Thm.insertActions_wf cs hin'.2.2⟩
  obtain ⟨env, hmem, hwf⟩ := Cedarc.Schema.Thm.checked_instance hcs hreqOK hent hin1
  have hsto : ∀ li wk, StoreR (Mem.ofVecs bf' rq li wk) (WithActions.WAI (OvI Index.EI))
      ⟨⟨ix, ov⟩, ks, nbase, empty⟩ (insertActions cs es') := fun li wk =>
    WithActions.withActions_storeR (OvI Index.EI) ⟨ix, ov⟩ (hsto0 li wk) hK hO hdist hE
      (fun a u s o n id hk he => by have := hbid a u s o n id hk he; omega) (by omega)
      (hhold _ (Pack.segIs_st bf' rq li wk))
  rw [← heq]
  exact WithActions.end_to_end_decision_on hplat hc v hv hdec hload hmem hwf hin1 hR
    (WithActions.WAI (OvI Index.EI)) _ (WithActions.waI_large _ _ (ovI_large ix ov)) hsto

end CedarxProofs.Overlay
