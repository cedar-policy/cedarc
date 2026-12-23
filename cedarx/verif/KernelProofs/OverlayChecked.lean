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

import KernelProofs.OverlayEndToEnd
import KernelProofs.CheckedEndToEnd
import KernelProofs.WithActions

/-!
# The entity overlay: the checked path

* `check_overlay_sound`: `check_overlay` returning `true` makes every added entity pass the Lean
  checker `checkEntity`. It is `check_entity_sound_at` on each of the first `k` entries of the
  overlay, whose records are in the request segment.
* `checkEntities_union`: a checked base and checked added entities make a checked combined map.
* `end_to_end_overlay_checked`, `end_to_end_overlay_checked_decision`: `end_to_end_overlay` with the
  schema checks in place of `InstanceOfWellFormedEnvironment`, on the checked store: `WithActions`
  over `Overlaid` with `nbase` at least `ov.nbase + ov.k`, as `Session` passes, and Cedar's response
  on `insertActions cs es`, the combined entities with the schema's actions they lack.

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

namespace KernelProofs.Overlay

open KernelProofs KernelProofs.Index KernelProofs.IndexBuild KernelProofs.EndToEnd
open KernelProofs.SchemaCheck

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
    rw [if_pos hlt] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    by_cases hbt : b = true
    · rw [if_pos hbt] at h
      obtain ⟨j1, hj1, h⟩ := bind_eq_ok.mp h
      have ej1 : j1.val = j.val + 1 := by have := add_ok hj1; simpa using this
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · have : i = j := by apply UScalar.eq_of_val_eq; omega
        rw [this, hb, hbt]
      · exact ih j1 (by omega) h i (by omega) h2
    · rw [if_neg hbt] at h; exact absurd (ok_inj h) (by simp)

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

/-- The store relation of a run with added entities on a store buffer `bf'` that extends the
    base store's (`WithActions.MainCrateEmpty`), and the ids `Overlaid` returns: below
    `ov.nbase + ov.k`. -/
theorem overlayRun_ext (hplat : System.Platform.numBits = 64)
    {req : Request} {es_b es_a es : Entities} (htr_b : es_b.Transitive)
    {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRun req es_b es_a es bf rq0 rq vars ix ov)
    {bf' : alloc.vec.Vec Std.U8} (hext : BExt (toBytes bf) (toBytes bf')) :
    (∀ li wk, StoreR (Mem.ofVecs bf' rq li wk) (OvI Index.EI) ⟨ix, ov⟩ es) ∧
    (∀ a u s o n id, KeyAt s o n u → (OvI Index.EI).entity ⟨ix, ov⟩ a s o n = Result.ok (some id) →
      id.val < ov.nbase.val + ov.k.val) := by
  obtain ⟨fe, hstore, hix⟩ := hrun.base
  obtain ⟨st, stf, items, addrsb, dsb, usb, hpk, hargs, hrel⟩ := hstore.pack
  obtain ⟨hixok, hsem⟩ := build_index_sem hix hrel htr_b
  obtain ⟨fe0, ds, addrs, us, pps, sc0, sc, ov0, hmc, hclos, hprep⟩ := hrun.added
  have hd := hmc.direct
  have hclos' : ∀ j (hj : j < us.length) w,
      w ∈ (ds[j]'(by have := hd.len_ds; have := hd.len_us; omega)).ancestors ↔ OvAnc es_b us pps j w := by
    intro j hj w
    rw [← getElem!_pos ds j (by have := hd.len_ds; have := hd.len_us; omega)]
    exact hclos j hj w
  obtain ⟨hov, hnb, hdisj, -, -, -⟩ := prepare_overlay_spec hplat hixok hsem hd hclos' hprep
  obtain ⟨stk, stk2, items', hpk', hargs'⟩ := hmc.pack
  have hs1 : (1#u32 : Std.U32).val < 4 := by decide
  obtain ⟨-, -, hrecs⟩ := Pack.pack_store_spec hplat hs1 hpk' hargs'
  have hs1' : (1#u32 : Std.U32).val = 1 := by decide
  rw [hs1'] at hrecs
  have hcan : ∀ d ∈ ds, Canonical (Cedarx.InstrSem.erase (.record d.attrs)) ∧
      Canonical (Cedarx.InstrSem.erase (.record d.tags)) := by
    intro d hd'
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd'
    obtain ⟨-, h1, -, h2⟩ := Forall₂.getElem' hargs' k (by rw [hargs'.length_eq]; exact hk) hk
    exact ⟨h1, h2⟩
  have hb : ∀ li wk, StoreR (Mem.ofVecs bf' rq li wk) Index.EI ix es_b :=
    fun li wk => WithActions.storeR_of_build_ext hplat hpk hargs hix hrel htr_b hext rq li wk
  have hbid : ∀ a u s o n id, KeyAt s o n u → Index.EI.entity ix a s o n = Result.ok (some id) →
      id.val < ov.nbase.val := by
    intro a u s o n id hk he
    rw [hnb]; exact indexEI_entity_lt hixok hk he
  refine ⟨overlaid_storeR Index.EI ix hb hbid hov hrecs hcan hdisj hrun.comb, ?_⟩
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

/-- The checks on a run with added entities make the inputs an instance of an environment of the
    schema: `check_request` on the request without the added records (`rq0`), `check_entities` on
    the base, `check_overlay` on the added entities. -/
theorem overlay_checked_instance (hplat : System.Platform.numBits = 64)
    {sch : Schema} {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRun req es_b es_a es bf rq0 rq vars ix ov)
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq0 e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bs : alloc.vec.Vec Std.U8} (hco : overlay.check_overlay ks bs rq ov = Result.ok true) :
    ∃ env ∈ sch.environments, InstanceOfWellFormedEnvironment req (Cedarc.Schema.insertActions cs es) env := by
  obtain ⟨cs', hcs', hK⟩ := CheckedEndToEnd.decode_schema_correct hplat hsc sv hsv hsdec
  rw [hcs] at hcs'
  cases hcs'
  have hR0 := request_facts hplat hrun.request
  have hreqOK := check_request_sound e1 rq0 e2 e3 hplat hcs hK hR0 hin.1 hcr
  obtain ⟨-, -, hdisj, -, ⟨fe, hstore, hix⟩, ds, addrs, us, hov, hrecs, -⟩ :=
    overlayRun_facts hplat htr_b hrun
  have hcomb := hrun.comb
  obtain ⟨hinb, hcana⟩ := canonical_split hcomb hdisj hin
  -- the base
  obtain ⟨st, stf, items, addrsb, dsb, usb, hpk, hargs, hrel⟩ := hstore.pack
  obtain ⟨hixok, hsem⟩ := build_index_sem hix hrel htr_b
  have hs0 : (0#u32 : Std.U32).val < 4 := by decide
  obtain ⟨-, -, hall⟩ := Pack.pack_store_spec hplat hs0 hpk hargs
  obtain ⟨env0, henv0⟩ := env_of_checkRequest hcs hin.1 hreqOK
  have hentB := check_entities_sound hplat hcs hK hixok hsem hall hinb.2.1 hinb.2.2
    (fun u d h => hanc_wf u d (find_base' hcomb hdisj h)) henv0 hce
  -- the added entities
  have hlens := hov.lens
  have hdsa : ∀ d ∈ ds, ∃ u, es_a.find? u = some d := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    exact ⟨us[j]'(by omega), hov.find j (by omega)⟩
  have hco' := check_overlay_sound hplat hcs hK hov hrecs
    (fun d hd => by obtain ⟨u, hu⟩ := hdsa d hd; exact hcana u d hu)
    (fun d hd => by obtain ⟨u, hu⟩ := hdsa d hd; exact hanc_wf u d (find_added hcomb hu))
    (acts_distinct_env hcs henv0) hco
  have hentA : ∀ u d, es_a.find? u = some d → Cedarc.Schema.checkEntity cs u d = true := by
    intro u d hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hov.all u d hu)
    have := hov.find j hj
    rw [hu] at this
    obtain rfl := Option.some_inj.mp this
    exact hco' j hj
  have hwfb : Map.WellFormed es_b := hinb.2.2
  have hent : checkEntities cs (insertActions cs es) = true := by
    apply Cedarc.Schema.Thm.checkEntities_insertActions hcs henv0 hin.2.2
    intro p hp
    rcases (hrun.comb.2.2.2.2 p).mp hp with h | ⟨h, -⟩
    · exact hentA p.1 p.2 ((Map.in_list_iff_find?_some hrun.comb.2.1).mp h)
    · exact Cedarc.Schema.Thm.checkEntity_of_insertActions hwfb hentB p h
  exact Cedarc.Schema.Thm.checked_instance hcs hreqOK hent
    ⟨hin.1, Cedarc.Schema.Thm.insertActions_esCanonical cs hin.2.1,
      Cedarc.Schema.Thm.insertActions_wf cs hin.2.2⟩

/-- **End to end with added entities, checked.** `end_to_end_overlay` with, in place of
    `env ∈ sch.environments` and `InstanceOfWellFormedEnvironment req es env`: the compiled
    schema `ks`, and `check_request` on the request (without the added records), `check_entities`
    on the base store and `check_overlay` on the overlay returning `true`. -/
theorem end_to_end_overlay_checked (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps_ sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRun req es_b es_a es bf rq0 rq vars ix ov)
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq0 e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    (hco : overlay.check_overlay ks bf' rq ov = Result.ok true)
    {nbase : Std.U32} (hnb : ov.nbase.val + ov.k.val ≤ nbase.val)
    (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI (OvI Index.EI)) fp kps.links lx kps.effects bf' rq vars
        ⟨⟨ix, ov⟩, ks, nbase, empty⟩ wk stack
        refs fields res tres permits forbids erroring ⦃ r => Authz.AuthzPost ps_ req (Cedarc.Schema.insertActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) =
              ps_.filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) =
              ps_.filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps_[x.1.val]!.id) =
              ps_.filterMap (errored · req (Cedarc.Schema.insertActions cs es)) ⦄) := by
  obtain ⟨cs', hcs', hK, hO, hE⟩ := WithActions.decode_schema_full hplat hsc sv hsv hsdec
  rw [hcs] at hcs'
  cases hcs'
  obtain ⟨env, hmem, hwf⟩ := overlay_checked_instance hplat hsc sv hsv hsdec hcs hin hanc_wf htr_b hrun
    e1 e2 e3 hcr hce hco
  have hdist := acts_distinct_env hcs hmem
  have hlK := hK.2.2.length_eq
  obtain ⟨hext, hhold⟩ := WithActions.mainCrateEmpty_facts hplat hemp
  obtain ⟨hsto0, hbid⟩ := overlayRun_ext hplat htr_b hrun hext
  have hR := (overlayRun_facts hplat htr_b hrun).1
  have hsto : ∀ li wk, StoreR (Mem.ofVecs bf' rq li wk) (WithActions.WAI (OvI Index.EI))
      ⟨⟨ix, ov⟩, ks, nbase, empty⟩ (insertActions cs es) := fun li wk =>
    WithActions.withActions_storeR (OvI Index.EI) ⟨ix, ov⟩ (hsto0 li wk) hK hO hdist hE
      (fun a u s o n id hk he => by have := hbid a u s o n id hk he; omega) (by omega)
      (hhold _ (Pack.segIs_st bf' rq li wk))
  exact WithActions.end_to_end_on hplat hc v hv hdec hload hmem hwf
    ⟨hin.1, Cedarc.Schema.Thm.insertActions_esCanonical cs hin.2.1,
      Cedarc.Schema.Thm.insertActions_wf cs hin.2.2⟩ hR
    (WithActions.WAI (OvI Index.EI)) _ (WithActions.waI_large _ _ (ovI_large ix ov)) hsto

/-- **End to end with added entities, checked, decision program.** -/
theorem end_to_end_overlay_checked_decision (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps_ sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRun req es_b es_a es bf rq0 rq vars ix ov)
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq0 e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    (hco : overlay.check_overlay ks bf' rq ov = Result.ok true)
    {nbase : Std.U32} (hnb : ov.nbase.val + ov.k.val ≤ nbase.val)
    (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI (OvI Index.EI)) fp kps.links lx bf' rq vars
        ⟨⟨ix, ov⟩, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.insertActions cs es) ps_).decision = .allow)) ⦄) := by
  obtain ⟨cs', hcs', hK, hO, hE⟩ := WithActions.decode_schema_full hplat hsc sv hsv hsdec
  rw [hcs] at hcs'
  cases hcs'
  obtain ⟨env, hmem, hwf⟩ := overlay_checked_instance hplat hsc sv hsv hsdec hcs hin hanc_wf htr_b hrun
    e1 e2 e3 hcr hce hco
  have hdist := acts_distinct_env hcs hmem
  have hlK := hK.2.2.length_eq
  obtain ⟨hext, hhold⟩ := WithActions.mainCrateEmpty_facts hplat hemp
  obtain ⟨hsto0, hbid⟩ := overlayRun_ext hplat htr_b hrun hext
  have hR := (overlayRun_facts hplat htr_b hrun).1
  have hsto : ∀ li wk, StoreR (Mem.ofVecs bf' rq li wk) (WithActions.WAI (OvI Index.EI))
      ⟨⟨ix, ov⟩, ks, nbase, empty⟩ (insertActions cs es) := fun li wk =>
    WithActions.withActions_storeR (OvI Index.EI) ⟨ix, ov⟩ (hsto0 li wk) hK hO hdist hE
      (fun a u s o n id hk he => by have := hbid a u s o n id hk he; omega) (by omega)
      (hhold _ (Pack.segIs_st bf' rq li wk))
  exact WithActions.end_to_end_decision_on hplat hc v hv hdec hload hmem hwf
    ⟨hin.1, Cedarc.Schema.Thm.insertActions_esCanonical cs hin.2.1,
      Cedarc.Schema.Thm.insertActions_wf cs hin.2.2⟩ hR
    (WithActions.WAI (OvI Index.EI)) _ (WithActions.waI_large _ _ (ovI_large ix ov)) hsto

/-! ### From the loaded base store

`end_to_end_overlay_checked_loaded` is `end_to_end_overlay_checked` on the base store a `Session`
reads over a checked store: the packed store `bf` of `es_b`, indexed into `ix0`, then
`add_parent_actions ks bf ix0`, which returns the index `ix` and the buffer `bf'`
(`OverlayRunLoaded`). `ix` holds the closure `es1` of `es_b` with the parent actions, and
`prepare_overlay` closes the ancestors of each added entity over `es1`: the entity it holds for an
added entity `d` is `closeOver es1 d`. With the checks, the entities of the run with the schema's
actions are `addActions cs es`. -/

/-- The run of `OverlayRun` on the loaded base store: the base `es_b` packed into `bf` and indexed
    into `ix0`, `add_parent_actions ks bf ix0` returned `ix`, `empty` and `bf'`, and
    `prepare_overlay` ran on `ix`. The added entities and the combined map are as in
    `OverlayRun`: the ancestors of an added entity are its direct parents and their ancestors in
    `es_b`. -/
structure OverlayRunLoaded (req : Request) (es_b es_a es : Entities) (ks : schema.KSchema)
    (bf bf' rq0 rq : alloc.vec.Vec Std.U8) (vars : exec.Vars)
    (ix : index.SortedIndex) (empty : Std.U32) (ov : overlay.Overlay) : Prop where
  request : MainCrateRequest req rq0 vars
  base : ∃ fe ix0, MainCrateStore es_b bf fe ∧ build_index.build_index fe = Result.ok (.Ok ix0) ∧
    actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf')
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

/-- `d` with the ancestors in `es` of each of its ancestors. -/
def closeOver (es : Entities) (d : EntityData) : EntityData :=
  { d with ancestors := Set.make (d.ancestors.toList ++ d.ancestors.toList.flatMap (ancList es)) }

theorem closeOver_mem (es : Entities) (d : EntityData) (w : EntityUID) :
    w ∈ (closeOver es d).ancestors ↔
      w ∈ d.ancestors ∨ ∃ q ∈ d.ancestors, ∃ dq, es.find? q = some dq ∧ w ∈ dq.ancestors := by
  simp only [closeOver]
  rw [Set.mem_make, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | ⟨q, hq, hw⟩)
    · exact Or.inl ((Set.mem_elts_iff_mem_set _ _).mp h)
    · refine Or.inr ⟨q, (Set.mem_elts_iff_mem_set _ _).mp hq, ?_⟩
      simp only [ancList] at hw
      cases hf : es.find? q with
      | none => rw [hf] at hw; simp at hw
      | some dq =>
        rw [hf] at hw
        exact ⟨dq, rfl, (Set.mem_elts_iff_mem_set _ _).mp hw⟩
  · rintro (h | ⟨q, hq, dq, hf, hw⟩)
    · exact Or.inl ((Set.mem_elts_iff_mem_set _ _).mpr h)
    · refine Or.inr ⟨q, (Set.mem_elts_iff_mem_set _ _).mpr hq, ?_⟩
      simp only [ancList, hf, Option.map_some, Option.getD_some]
      exact (Set.mem_elts_iff_mem_set _ _).mpr hw

/-- An entity of the base keeps its ancestors in the closure with the parent actions. -/
theorem closureOf_anc_sub {P : List ActionEntry} {es_b es1 : Entities}
    (hcl : IndexReach.ClosureOf (ParentActions.withActs P es_b) es1) {p : EntityUID}
    {db : EntityData} (hp : es_b.find? p = some db) :
    ∃ d1, es1.find? p = some d1 ∧ ∀ w ∈ db.ancestors, w ∈ d1.ancestors := by
  have hW : (ParentActions.withActs P es_b).find? p = some db := by
    rw [ParentActions.withActs_find?, hp]; rfl
  obtain ⟨d1, hf1, -, -⟩ := hcl.of_es p db hW
  obtain ⟨d0, hd0, -, -, -, hm⟩ := hcl.to_es p d1 hf1
  rw [hW] at hd0
  cases hd0
  exact ⟨d1, hf1, fun w hw => (hm w).mpr (Relation.TransGen.single ⟨_, hW, hw⟩)⟩

/-- The ancestors of a schema action include those of each action among its ancestors (cedar-spec's
    `TransitiveActionHierarchy`). -/
theorem act_anc_trans {sch : Schema} {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {env : TypeEnv} (henv : env ∈ sch.environments) {a c : ActionEntry} (ha : a ∈ cs.acts)
    (hc : c ∈ cs.acts) (hca : c.uid ∈ a.ancestors) {w : EntityUID} (hw : w ∈ c.ancestors) :
    w ∈ a.ancestors := by
  obtain ⟨-, -, hA⟩ := Cedarc.Schema.Thm.compileSchema_ok hcs
  obtain ⟨hwfE, -, hacts⟩ := ParentActions.env_wf hcs henv
  obtain ⟨p, hmem, hu, hanc, -⟩ := Cedarc.Schema.Thm.forall₂_mem hA ha
  obtain ⟨q, hmemq, huq, hancq, -⟩ := Cedarc.Schema.Thm.forall₂_mem hA hc
  have hfp : env.acts.find? p.1 = some p.2 := by
    rw [hacts]; exact (Map.in_list_iff_find?_some (hacts ▸ hwfE.2.1.1)).mp hmem
  have hfq : env.acts.find? q.1 = some q.2 := by
    rw [hacts]; exact (Map.in_list_iff_find?_some (hacts ▸ hwfE.2.1.1)).mp hmemq
  have hqa : q.1 ∈ p.2.ancestors := by
    rw [← huq]; rw [hanc] at hca; exact (Set.mem_elts_iff_mem_set _ _).mp hca
  have hsub := hwfE.2.1.2.2.2.2 p.1 p.2 q.1 q.2 hfp hfq hqa
  rw [hancq] at hw
  rw [hanc]
  exact (Set.mem_elts_iff_mem_set _ _).mpr
    (Set.mem_subset_mem ((Set.mem_elts_iff_mem_set _ _).mp hw) hsub)

/-- The facts the loaded overlay theorem uses: there are entities `es'`, the closure of the base
    with the parent actions and the added entities closed over it, such that `Overlaid` over the
    loaded index is a store of `es'`, the checks accept `insertActions cs es'`, and
    `insertActions cs es'` is `addActions cs es`. -/
theorem overlay_loaded_facts (hplat : System.Platform.numBits = 64)
    {sch : Schema} {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {env : TypeEnv} (henv : env ∈ sch.environments) {ks : schema.KSchema} (hK : KSR ks cs)
    (hO : SchemaComplete.OrderR ks cs)
    (hE : ∀ a ∈ cs.acts, ∀ w ∈ a.ancestors, (utf8 w.eid).length < 2^32)
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed)
    (hanc_b : ∀ u d, es_b.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {bf bf' rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {empty : Std.U32} {ov : overlay.Overlay}
    (hrun : OverlayRunLoaded req es_b es_a es ks bf bf' rq0 rq vars ix empty ov)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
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
  obtain ⟨fe, ix0, hstore, hix0, hadd⟩ := hrun.base
  obtain ⟨fe0, ds, addrs, us, pps, sc0, sc, ov0, hmc, hclos, hprep⟩ := hrun.added
  have hd := hmc.direct
  have hwfb : Map.WellFormed es_b := hcomb.1
  have hwfa : Map.WellFormed es_a := hcomb.2.1
  -- the loaded base
  obtain ⟨P, es1, hP, hcl, htr1, hwf1, hixok, ⟨dsb1, addrsb1, hsem1, hallb⟩, hsto1, -, hhold, -⟩ :=
    ParentActions.add_parent_actions_storeR hplat hK hO hdist hE hstore hix0 hwfb htr_b hanc_b hadd
  have hpc : ParentActions.ParentClosure cs es_b es1 := ⟨P, hP, hcl⟩
  -- the added entities as `prepare_overlay` closes them over `es1`
  let ds' := ds.map (closeOver es1)
  let es_a' := es_a.mapOnValues (closeOver es1)
  have hwfa' : Map.WellFormed es_a' := Map.mapOnValues_wf.mp hwfa
  have hfa' : ∀ u, es_a'.find? u = (es_a.find? u).map (closeOver es1) := fun u =>
    Map.find?_mapOnValues _ _ _
  have hlen : ds.length = us.length := by have := hd.len_ds; have := hd.len_us; omega
  have hclosB : ∀ j (hj : j < us.length) w,
      w ∈ (ds[j]'(by omega)).ancestors ↔ OvAnc es_b us pps j w := by
    intro j hj w
    rw [← getElem!_pos ds j (by omega)]
    exact hclos j hj w
  have hd' : KRelDirect fe0 es_a' ds' addrs us pps :=
    { hd.toKDirect with
      len_ds := by simp only [ds', List.length_map]; exact hd.len_ds
      find := fun k hk => by
        simp only [ds', List.getElem_map]
        rw [hfa', hd.find k hk]; rfl
      all := fun u d h => by
        rw [hfa'] at h
        obtain ⟨d0, h0, -⟩ := Option.map_eq_some_iff.mp h
        exact hd.all u d0 h0 }
  have hclos1 : ∀ j (hj : j < us.length) w,
      w ∈ (ds'[j]'(by simp only [ds', List.length_map]; omega)).ancestors ↔
        OvAnc es1 us pps j w := by
    intro j hj w
    simp only [ds', List.getElem_map]
    rw [closeOver_mem, hclosB j hj]
    constructor
    · rintro (⟨-, hw | ⟨p, hp, db, hfb, hw⟩⟩ | ⟨q, hq, dq, hfq, hw⟩)
      · exact ⟨hj, Or.inl hw⟩
      · obtain ⟨d1, hf1, hsub⟩ := closureOf_anc_sub hcl hfb
        exact ⟨hj, Or.inr ⟨p, hp, d1, hf1, hsub w hw⟩⟩
      · rcases (hclosB j hj q).mp hq with ⟨-, hq' | ⟨p, hp, db, hfb, hqb⟩⟩
        · exact ⟨hj, Or.inr ⟨q, hq', dq, hfq, hw⟩⟩
        · obtain ⟨d1, hf1, hsub⟩ := closureOf_anc_sub hcl hfb
          exact ⟨hj, Or.inr ⟨p, hp, d1, hf1,
            Set.mem_subset_mem hw (htr1 p d1 q dq hf1 hfq (hsub q hqb))⟩⟩
    · rintro ⟨-, hw | ⟨p, hp, d, hf, hw⟩⟩
      · exact Or.inl ⟨hj, Or.inl hw⟩
      · exact Or.inr ⟨p, (hclosB j hj p).mpr ⟨hj, Or.inl hp⟩, d, hf, hw⟩
  have hmc' : MainCrateOverlay es_a' rq0 rq fe0 ds' addrs us pps := by
    obtain ⟨stk, stk2, items, hpk, hargs⟩ := hmc.pack
    exact ⟨⟨stk, stk2, items, hpk, List.forall₂_map_right_iff.mpr (hargs.imp fun _ _ h => h)⟩, hd'⟩
  obtain ⟨hov, hnb, hdisj1, -, -, -⟩ := prepare_overlay_spec hplat hixok hsem1 hd' hclos1 hprep
  -- the base and the added entities are disjoint
  have hdisj : Disjoint es_b es_a := by
    intro u d hu
    have h1 := hdisj1 u _ (by rw [hfa', hu]; rfl)
    cases hfb : es_b.find? u with
    | none => rfl
    | some db =>
      obtain ⟨d1, hf1, -⟩ := closureOf_anc_sub hcl hfb
      rw [hf1] at h1; cases h1
  obtain ⟨hinb, hcana⟩ := canonical_split hcomb hdisj hin
  have hcan1 := ParentActions.parentClosure_esCanonical hinb.2.1 hpc
  have hanc1 : ∀ u d, es1.find? u = some d → d.ancestors.WellFormed := fun u d hf => by
    obtain ⟨_, _, _, _, h, _⟩ := hcl.to_es u d hf
    exact h
  have hentB := check_entities_sound hplat hcs hK hixok hsem1 hallb hcan1 hwf1 hanc1 henv hce
  have heqb := ParentActions.parentClosure_insertActions hcs henv hwfb htr_b hanc_b hpc hentB
  have hchk1 : ∀ q dq, es1.find? q = some dq → checkEntity cs q dq = true := fun q dq hf =>
    Cedarc.Schema.Thm.checkEntity_of_insertActions hwf1 hentB (q, dq) (Map.find?_mem_toList hf)
  -- the records of the added entities
  obtain ⟨stk, stk2, items', hpk', hargs'⟩ := hmc'.pack
  have hs1 : (1#u32 : Std.U32).val < 4 := by decide
  obtain ⟨hext, -, hrecs⟩ := Pack.pack_store_spec hplat hs1 hpk' hargs'
  have hs1' : (1#u32 : Std.U32).val = 1 := by decide
  rw [hs1'] at hrecs
  have hcan' : ∀ d ∈ ds', Canonical (Cedarx.InstrSem.erase (.record d.attrs)) ∧
      Canonical (Cedarx.InstrSem.erase (.record d.tags)) := by
    intro d hd''
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd''
    obtain ⟨-, h1, -, h2⟩ := Forall₂.getElem' hargs' k (by rw [hargs'.length_eq]; exact hk) hk
    exact ⟨h1, h2⟩
  -- the combined map
  let es' : Entities := Map.make (es_a'.toList ++ es1.toList)
  have hwf' : Map.WellFormed es' := Map.make_wf _
  have hfind' : ∀ u, es'.find? u =
      (match es_a'.find? u with | some d => some d | none => es1.find? u) := by
    intro u
    simp only [es']
    rw [Map.make_find?_eq_list_find?, List.find?_append, Map.find?_eq_toList_find? es_a',
      Map.find?_eq_toList_find? es1]
    cases es_a'.toList.find? (fun x => x.fst == u) <;> rfl
  have hcomb' : Overlays es1 es_a' es' := by
    refine ⟨hwf1, hwfa', hwf', hfind', ?_⟩
    rintro ⟨k, v⟩
    rw [Map.in_list_iff_find?_some hwf', Map.in_list_iff_find?_some hwfa',
      Map.in_list_iff_find?_some hwf1, hfind']
    cases es_a'.find? k <;> simp
  have hb : ∀ li wk, StoreR (Mem.ofVecs bf' rq li wk) Index.EI ix es1 := fun li wk => hsto1 rq li wk
  have hbid : ∀ a u s o n id, KeyAt s o n u → Index.EI.entity ix a s o n = Result.ok (some id) →
      id.val < ov.nbase.val := by
    intro a u s o n id hk he
    rw [hnb]; exact indexEI_entity_lt hixok hk he
  have hsto := overlaid_storeR Index.EI ix hb hbid hov hrecs hcan' hdisj1 hcomb'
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
  -- the checks on the added entities
  have hco' := check_overlay_sound hplat hcs hK hov hrecs
    (fun d hd'' => by
      obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hd''
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd0
      have := hcana _ _ (hd.find k (by have := hd.len_ds; omega))
      exact this)
    (fun d hd'' => by
      obtain ⟨d0, -, rfl⟩ := List.mem_map.mp hd''
      exact Set.make_wf _)
    hdist hco
  have hentA : ∀ u d, es_a'.find? u = some d → checkEntity cs u d = true := by
    intro u d hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hov.all u d hu)
    have := hov.find j hj
    rw [hu] at this
    obtain rfl := Option.some_inj.mp this
    exact hco' j hj
  have hent : checkEntities cs (insertActions cs es') = true := by
    apply Cedarc.Schema.Thm.checkEntities_insertActions hcs henv hwf'
    intro p hp
    rcases (hcomb'.2.2.2.2 p).mp hp with h | ⟨h, -⟩
    · exact hentA p.1 p.2 ((Map.in_list_iff_find?_some hwfa').mp h)
    · exact hchk1 p.1 p.2 ((Map.in_list_iff_find?_some hwf1).mp h)
  have hcanE : Cedarc.Compiler.EsCanonical es' := by
    intro u d hf
    rw [hfind', hfa'] at hf
    cases hau : es_a.find? u with
    | some d0 =>
      rw [hau] at hf
      simp only [Option.map_some, Option.some.injEq] at hf
      subst hf
      exact hcana u d0 hau
    | none =>
      rw [hau] at hf
      exact hcan1 u d hf
  -- an ancestor in the base of an ancestor of an added entity is one of its ancestors
  have hbase_closed : ∀ u d, es_a.find? u = some d → ∀ q ∈ d.ancestors, ∀ dq,
      es_b.find? q = some dq → ∀ w ∈ dq.ancestors, w ∈ d.ancestors := by
    intro u d hu q hq dq hfq w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hd.all u d hu)
    have hjk : j < fe0.attrs.length := by have := hd.len_us; omega
    have h1 := hd.find j hjk
    rw [hu] at h1
    obtain rfl := Option.some_inj.mp h1
    rcases (hclosB j hj q).mp hq with ⟨-, hq' | ⟨p, hp, dp, hfp, hqp⟩⟩
    · exact (hclosB j hj w).mpr ⟨hj, Or.inr ⟨q, hq', dq, hfq, hw⟩⟩
    · exact (hclosB j hj w).mpr ⟨hj, Or.inr ⟨p, hp, dp, hfp,
        Set.mem_subset_mem hw (htr_b p dp q dq hfp hfq hqp)⟩⟩
  -- `closeOver es1` is `closeActions` on a checked added entity
  have hclose : ∀ u d, es_a.find? u = some d → closeOver es1 d = ParentActions.closeFn cs u d := by
    intro u d hu
    have hchkA : checkEntity cs u (closeOver es1 d) = true := hentA u _ (by rw [hfa', hu]; rfl)
    by_cases hua : cs.acts.any (·.uid == u) = true
    · obtain ⟨b, hb, hbu⟩ := List.any_eq_true.mp hua
      have hbu' : b.uid = u := by simpa using hbu
      have hno : cs.ets.find? (·.ety == u.ty) = none := by
        have := (Cedarc.Schema.Thm.env_action_facts hcs henv hb).1
        rwa [hbu'] at this
      obtain ⟨-, -, a, ha, htl⟩ := ParentActions.check_act hchkA hno
      have hamem := Cedarc.Schema.Thm.find?_mem ha
      have hmemA : ∀ w, w ∈ (closeOver es1 d).ancestors ↔ w ∈ a.ancestors := fun w => by
        rw [← htl]; exact (Set.mem_elts_iff_mem_set _ _).symm
      simp only [ParentActions.closeFn]
      rw [ite_eq_left hua]
      refine IndexReach.entityData_eq rfl ?_ rfl
      apply IndexReach.set_eq_of_mem (Set.make_wf _) (Set.make_wf _)
      intro w
      show w ∈ (closeOver es1 d).ancestors ↔ _
      rw [hmemA w, Set.mem_make, List.mem_append, List.mem_flatMap]
      constructor
      · intro hw
        rcases (closeOver_mem es1 d w).mp ((hmemA w).mpr hw) with h | ⟨q, hq, dq, hfq, hwq⟩
        · exact Or.inl ((Set.mem_elts_iff_mem_set _ _).mpr h)
        · have hqa : q ∈ a.ancestors := (hmemA q).mp ((closeOver_mem es1 d q).mpr (Or.inl hq))
          obtain ⟨c, hc, hcq⟩ := ParentActions.act_anc_act hcs henv hamem hqa
          have hnoq : cs.ets.find? (·.ety == q.ty) = none := by
            have := (Cedarc.Schema.Thm.env_action_facts hcs henv hc).1
            rwa [hcq] at this
          obtain ⟨-, -, c', hc', htlq⟩ := ParentActions.check_act (hchk1 q dq hfq) hnoq
          refine Or.inr ⟨q, (Set.mem_elts_iff_mem_set _ _).mpr hq, ?_⟩
          simp only [ParentActions.closeAnc, hc']
          rw [← htlq]
          exact (Set.mem_elts_iff_mem_set _ _).mpr hwq
      · rintro (hw | ⟨q, hq, hw⟩)
        · exact (hmemA w).mp ((closeOver_mem es1 d w).mpr
            (Or.inl ((Set.mem_elts_iff_mem_set _ _).mp hw)))
        · have hq' := (Set.mem_elts_iff_mem_set _ _).mp hq
          have hqa : q ∈ a.ancestors := (hmemA q).mp ((closeOver_mem es1 d q).mpr (Or.inl hq'))
          cases hfa : cs.acts.find? (·.uid == q) with
          | none => simp [ParentActions.closeAnc, hfa] at hw
          | some c =>
            have hcq : c.uid = q := by simpa using List.find?_some hfa
            have hc := Cedarc.Schema.Thm.find?_mem hfa
            simp only [ParentActions.closeAnc, hfa] at hw
            exact act_anc_trans hcs henv hamem hc (by rw [hcq]; exact hqa) hw
    · simp only [ParentActions.closeFn]
      rw [ite_eq_right hua]
      refine IndexReach.entityData_eq rfl ?_ rfl
      apply IndexReach.set_eq_of_mem (Set.make_wf _) (hanc_wf u d (find_added hcomb hu))
      intro w
      show w ∈ (closeOver es1 d).ancestors ↔ _
      rw [closeOver_mem]
      constructor
      · rintro (h | ⟨q, hq, dq, hfq, hw⟩)
        · exact h
        · cases hx : cs.ets.find? (·.ety == u.ty) with
          | none =>
            obtain ⟨-, -, a, ha, -⟩ := ParentActions.check_act hchkA hx
            exact absurd (List.any_eq_true.mpr ⟨a, Cedarc.Schema.Thm.find?_mem ha,
              by simpa using List.find?_some ha⟩) hua
          | some xe =>
            obtain ⟨ye, hye, hyt⟩ := ParentActions.ets_anc_ty hcs henv
              (Cedarc.Schema.Thm.find?_mem hx)
              (ParentActions.check_ets hchkA hx q ((closeOver_mem es1 d q).mpr (Or.inl hq)))
            -- `q` has an entity type, so it is not a schema action
            have hqna : ∀ c ∈ cs.acts, c.uid ≠ q := fun c hc hcq =>
              ParentActions.act_no_ets hcs henv hc hye (by rw [hyt, hcq])
            have hbq := congrArg (fun m => m.find? q) heqb
            simp only [Cedarc.Schema.addActions, Cedarc.Schema.Thm.insertActions_find?,
              ParentActions.closeActions_find?, hfq, Option.some_or] at hbq
            cases hfbq : es_b.find? q with
            | some dbq =>
              rw [hfbq] at hbq
              simp only [Option.map_some, Option.some_or, Option.some.injEq] at hbq
              have hnq : ¬ cs.acts.any (·.uid == q) = true := by
                intro h
                obtain ⟨c, hc, hcq⟩ := List.any_eq_true.mp h
                exact hqna c hc (by simpa using hcq)
              simp only [ParentActions.closeFn] at hbq
              rw [ite_eq_right hnq] at hbq
              subst hbq
              exact hbase_closed u d hu q hq dq hfbq w hw
            | none =>
              rw [hfbq] at hbq
              simp only [Option.map_none, Option.none_or] at hbq
              obtain ⟨c, hcf, -⟩ := Option.map_eq_some_iff.mp hbq.symm
              exact absurd (by simpa using List.find?_some hcf)
                (hqna c (Cedarc.Schema.Thm.find?_mem hcf))
      · exact Or.inl
  refine ⟨es', reqR_extend (request_facts hplat hrun.request) hext, hsto, hbid', hhold,
    ⟨hin.1, hcanE, hwf'⟩, hent, ?_⟩
  -- the entities of the run with the schema's actions
  apply Map.find?_ext (Cedarc.Schema.Thm.insertActions_wf cs hwf')
    (Cedarc.Schema.Thm.insertActions_wf cs (ParentActions.closeActions_wf cs hcomb.2.2.1))
  intro u
  have hbu := congrArg (fun m => m.find? u) heqb
  simp only [Cedarc.Schema.addActions, Cedarc.Schema.Thm.insertActions_find?,
    ParentActions.closeActions_find?] at hbu ⊢
  rw [hfind', find_comb hcomb u, hfa']
  cases hau : es_a.find? u with
  | none => exact hbu
  | some d =>
    simp only [Option.map_some, Option.some_or]
    rw [hclose u d hau]

/-- **End to end with added entities, checked, from the loaded base store.** As
    `end_to_end_overlay_checked`, on the base store `add_parent_actions` returns
    (`OverlayRunLoaded`): `check_entities` runs on the index `ix` and the buffer `bf'` it returns,
    `prepare_overlay` on `ix`, and the response is Cedar's on `addActions cs es`, the combined
    entities with the schema's actions. `hanc_b` asks the ancestor sets of the base entities to be
    well formed, as `hanc_wf` asks of the combined ones. -/
theorem end_to_end_overlay_checked_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps_ sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed)
    (hanc_b : ∀ u d, es_b.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {bf bf' rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {empty : Std.U32} {ov : overlay.Overlay}
    (hrun : OverlayRunLoaded req es_b es_a es ks bf bf' rq0 rq vars ix empty ov)
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq0 e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    (hco : overlay.check_overlay ks bf' rq ov = Result.ok true)
    {nbase : Std.U32} (hnb : ov.nbase.val + ov.k.val ≤ nbase.val)
    (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_FULL ∧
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
  obtain ⟨es', hR, hsto0, hbid, hhold, hin', hent, heq⟩ := overlay_loaded_facts hplat hcs henv0 hK hO
    hE hin hanc_wf hanc_b htr_b hrun hce hco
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


/-- **End to end with added entities, checked, decision program, from the loaded base store.**
    As `end_to_end_overlay_checked_decision`, on the base store `add_parent_actions` returns
    (`OverlayRunLoaded`, as in `end_to_end_overlay_checked_loaded`). The decision is Cedar's on
    `addActions cs es`. -/
theorem end_to_end_overlay_checked_decision_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps_ sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed)
    (hanc_b : ∀ u d, es_b.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {bf bf' rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {empty : Std.U32} {ov : overlay.Overlay}
    (hrun : OverlayRunLoaded req es_b es_a es ks bf bf' rq0 rq vars ix empty ov)
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq0 e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    (hco : overlay.check_overlay ks bf' rq ov = Result.ok true)
    {nbase : Std.U32} (hnb : ov.nbase.val + ov.k.val ≤ nbase.val)
    (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_DECISION ∧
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
  obtain ⟨es', hR, hsto0, hbid, hhold, hin', hent, heq⟩ := overlay_loaded_facts hplat hcs henv0 hK hO
    hE hin hanc_wf hanc_b htr_b hrun hce hco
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

end KernelProofs.Overlay
