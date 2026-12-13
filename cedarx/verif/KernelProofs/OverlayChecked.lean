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

/-!
# The entity overlay: the checked path

* `check_overlay_sound`: `check_overlay` returning `true` makes every added entity pass the Lean
  checker `checkEntity`. It is `check_entity_sound_at` on each of the first `k` entries of the
  overlay, whose records are in the request segment.
* `checkEntities_union`: a checked base and checked added entities make a checked combined map.
* `end_to_end_overlay_checked`, `end_to_end_overlay_checked_decision`: `end_to_end_overlay` with the
  schema checks in place of `InstanceOfWellFormedEnvironment`.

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
    (hanc : ∀ d ∈ ds, d.ancestors.WellFormed)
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
    hA hT (by rw [hju]; exact hov.anc j hj) hce

/-- A checked base and checked added entities make a checked combined map. -/
theorem checkEntities_union {cs : CompiledSchema} {es_b es_a es : Entities}
    (hcomb : Overlays es_b es_a es)
    (hb : Cedarc.Schema.checkEntities cs es_b = true)
    (ha : ∀ u d, es_a.find? u = some d → Cedarc.Schema.checkEntity cs u d = true) :
    Cedarc.Schema.checkEntities cs es = true := by
  simp only [Cedarc.Schema.checkEntities, Bool.and_eq_true, List.all_eq_true] at hb ⊢
  obtain ⟨hb1, hb2⟩ := hb
  refine ⟨fun p hp => ?_, fun a hacts => ?_⟩
  · rcases (hcomb.2.2.2.2 p).mp hp with h | ⟨h, -⟩
    · exact ha p.1 p.2 ((Map.in_list_iff_find?_some hcomb.2.1).mp h)
    · exact hb1 p h
  · have hc := hb2 a hacts
    obtain ⟨d, hd⟩ := Map.contains_iff_some_find?.mp hc
    rw [Map.contains_iff_some_find?, find_comb hcomb]
    cases es_a.find? a.uid with
    | some d' => exact ⟨d', rfl⟩
    | none => exact ⟨d, hd⟩

/-- The checks on a run with added entities make the inputs an instance of an environment of the
    schema: `check_request` on the request without the added records (`rq0`), `check_entities` on
    the base, `check_overlay` on the added entities. -/
theorem overlay_checked_instance (hplat : System.Platform.numBits = 64)
    {sch : Schema} {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRun req es_b es_a es bf rq0 rq vars ix ov)
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq0 e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    (hco : overlay.check_overlay ks bf rq ov = Result.ok true) :
    ∃ env ∈ sch.environments, InstanceOfWellFormedEnvironment req es env := by
  obtain ⟨cs, hcs, hK⟩ := CheckedEndToEnd.decode_schema_correct hplat hsc sv hsv hsdec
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
  have hentB := check_entities_sound hplat hcs hK hixok hsem hall hinb.2.1 hinb.2.2
    (fun u d h => hanc_wf u d (find_base' hcomb hdisj h)) hce
  -- the added entities
  have hlens := hov.lens
  have hdsa : ∀ d ∈ ds, ∃ u, es_a.find? u = some d := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    exact ⟨us[j]'(by omega), hov.find j (by omega)⟩
  have hco' := check_overlay_sound hplat hcs hK hov hrecs
    (fun d hd => by obtain ⟨u, hu⟩ := hdsa d hd; exact hcana u d hu)
    (fun d hd => by obtain ⟨u, hu⟩ := hdsa d hd; exact hanc_wf u d (find_added hcomb hu)) hco
  have hentA : ∀ u d, es_a.find? u = some d → Cedarc.Schema.checkEntity cs u d = true := by
    intro u d hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hov.all u d hu)
    have := hov.find j hj
    rw [hu] at this
    obtain rfl := Option.some_inj.mp this
    exact hco' j hj
  have hent := checkEntities_union hcomb hentB hentA
  exact Cedarc.Schema.Thm.checked_instance hcs hreqOK hent hin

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
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRun req es_b es_a es bf rq0 rq vars ix ov)
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq0 e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    (hco : overlay.check_overlay ks bf rq ov = Result.ok true) :
    kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (OvI Index.EI) fp kps.links lx kps.effects bf rq vars ⟨ix, ov⟩ wk stack
        refs fields res tres permits forbids erroring ⦃ r => Authz.AuthzPost ps_ req es r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) =
              ps_.filterMap (satisfiedWithEffect .permit · req es) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) =
              ps_.filterMap (satisfiedWithEffect .forbid · req es) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps_[x.1.val]!.id) =
              ps_.filterMap (errored · req es) ⦄) := by
  obtain ⟨env, hmem, hwf⟩ := overlay_checked_instance hplat hsc sv hsv hsdec hin hanc_wf htr_b hrun
    e1 e2 e3 hcr hce hco
  exact end_to_end_overlay hplat hc v hv hdec hload hmem hwf hin htr_b hrun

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
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRun req es_b es_a es bf rq0 rq vars ix ov)
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq0 e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    (hco : overlay.check_overlay ks bf rq ov = Result.ok true) :
    kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (OvI Index.EI) fp kps.links lx bf rq vars ⟨ix, ov⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es ps_).decision = .allow)) ⦄) := by
  obtain ⟨env, hmem, hwf⟩ := overlay_checked_instance hplat hsc sv hsv hsdec hin hanc_wf htr_b hrun
    e1 e2 e3 hcr hce hco
  exact end_to_end_overlay_decision hplat hc v hv hdec hload hmem hwf hin htr_b hrun

end KernelProofs.Overlay
