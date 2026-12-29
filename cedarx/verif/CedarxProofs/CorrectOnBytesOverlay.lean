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

import CedarxProofs.OverlayEnd

/-!
# Correctness on the bytes with the entity overlay, unchecked path

`MainCrateOverlay` is the one new hypothesis on the main crate (`src/overlay.rs`, `pack_added`):
it packed the records of the added entities into the request buffer after the request, and wrote
their keys and direct parents into `fe0`. `OverlayRun` is the run of the main crate and the kernel
up to the program: the request, the base store, the added entities, `prepare_overlay`, and the
spec map `es` that the base and the added entities make together (`Overlays`).

`end_to_end_overlay` and `end_to_end_overlay_decision` are `CorrectOnBytes.end_to_end` and
`end_to_end_decision` for the instance `OvI Index.EI` on `⟨ix, ov⟩`, against `isAuthorized req es`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Thm
open Cedar.Data

namespace CedarxProofs.Overlay

open CedarxProofs CedarxProofs.Index CedarxProofs.IndexBuild CedarxProofs.CorrectOnBytes
open CedarxProofs.Artifact (effNat)

/-- `pack_added` (`src/overlay.rs`) up to the call of `prepare_overlay`: from the request buffer
    `rq0` that `repack` made, `fill_record` and `pack_pfields` packed the attributes and then the
    tags of each added entity with `pack_record_in` at depth 0 into segment 1, each call returning
    `Ok` (`Pack.PackStore`), on fields related to the entity data `ds` (`Pack.EntArgs`); `rq` is
    the final buffer; and `fe0` holds the added entities with their direct parents
    (`KRelDirect`). -/
structure MainCrateOverlay (es_a : Entities) (rq0 rq : alloc.vec.Vec Std.U8)
    (fe0 : build_index.KEntities) (ds : List EntityData) (addrs : List (Std.U32 × Std.U32))
    (us : List EntityUID) (ps : List (List EntityUID)) : Prop where
  pack : ∃ (stk stk2 : alloc.vec.Vec Std.U32)
      (items : List (alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue) ×
        alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue))),
    Pack.PackStore 1#u32 rq0 stk items rq stk2 addrs ∧ List.Forall₂ Pack.EntArgs items ds
  direct : KRelDirect fe0 es_a ds addrs us ps

/-- The run of the main crate and the kernel on a request with added entities, up to the program:
    the request (`rq0`, `vars`), the base store (`bf`, `ix`), the added entities (`MainCrateOverlay`,
    their ancestors are the closure of their direct parents, `prepare_overlay` returned `ov`), and
    the combined spec map `es`. -/
structure OverlayRun (req : Request) (es_b es_a es : Entities)
    (bf rq0 rq : alloc.vec.Vec Std.U8) (vars : exec.Vars)
    (ix : index.SortedIndex) (ov : overlay.Overlay) : Prop where
  request : MainCrateRequest req rq0 vars
  base : ∃ fe, MainCrateStore es_b bf fe ∧ build_index.build_index fe = Result.ok (.Ok ix)
  added : ∃ (fe0 : build_index.KEntities) (ds : List EntityData) (addrs : List (Std.U32 × Std.U32))
      (us : List EntityUID) (pps : List (List EntityUID)) (sc0 sc : build_index.KEntities)
      (ov0 : overlay.Overlay),
    MainCrateOverlay es_a rq0 rq fe0 ds addrs us pps ∧
    (∀ j (hj : j < us.length) w, w ∈ (ds[j]!).ancestors ↔ OvAnc es_b us pps j w) ∧
    overlay.prepare_overlay ix fe0 sc0 ov0 = Result.ok (.Ok (), sc, ov)
  comb : Overlays es_b es_a es

/-- What a run gives: the packed request with the added records, the store relation of the
    overlay for the combined map, and the facts about the base and the added entities that the
    checked path uses. -/
theorem overlayRun_facts (hplat : System.Platform.numBits = 64)
    {req : Request} {es_b es_a es : Entities} (htr_b : es_b.Transitive)
    {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRun req es_b es_a es bf rq0 rq vars ix ov) :
    Pack.ReqR rq req vars ∧
    (∀ li wk, StoreR (Mem.ofVecs bf rq li wk) (OvI Index.EI) ⟨ix, ov⟩ es) ∧
    Disjoint es_b es_a ∧ es.Transitive ∧
    (∃ fe, MainCrateStore es_b bf fe ∧ build_index.build_index fe = Result.ok (.Ok ix)) ∧
    ∃ (ds : List EntityData) (addrs : List (Std.U32 × Std.U32)) (us : List EntityUID),
      OvSem ov es_a ds addrs us ∧ List.Forall₂ (Pack.EntAt 1 (toBytes rq)) addrs ds ∧
      (∀ d ∈ ds, Canonical (Cedarx.InstrSem.erase (.record d.attrs)) ∧
        Canonical (Cedarx.InstrSem.erase (.record d.tags))) := by
  obtain ⟨fe, hstore, hix⟩ := hrun.base
  obtain ⟨st, stf, items, addrsb, dsb, usb, hpk, hargs, hrel⟩ := hstore.pack
  obtain ⟨hixok, hsem⟩ := build_index_sem hix hrel htr_b
  obtain ⟨fe0, ds, addrs, us, pps, sc0, sc, ov0, hmc, hclos, hprep⟩ := hrun.added
  have hd := hmc.direct
  have hlen : ds.length = us.length := by have := hd.len_ds; have := hd.len_us; omega
  have hclos' : ∀ j (hj : j < us.length) w,
      w ∈ (ds[j]'(by have := hd.len_ds; have := hd.len_us; omega)).ancestors ↔ OvAnc es_b us pps j w := by
    intro j hj w
    rw [← getElem!_pos ds j (by omega)]
    exact hclos j hj w
  obtain ⟨hov, hnb, hdisj, hnamed, hnoadd, -⟩ := prepare_overlay_spec hplat hixok hsem hd hclos' hprep
  obtain ⟨stk, stk2, items', hpk', hargs'⟩ := hmc.pack
  have hs1 : (1#u32 : Std.U32).val < 4 := by decide
  obtain ⟨hext, -, hrecs⟩ := Pack.pack_store_spec hplat hs1 hpk' hargs'
  have hs1' : (1#u32 : Std.U32).val = 1 := by decide
  rw [hs1'] at hrecs
  have hcan : ∀ d ∈ ds, Canonical (Cedarx.InstrSem.erase (.record d.attrs)) ∧
      Canonical (Cedarx.InstrSem.erase (.record d.tags)) := by
    intro d hd'
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd'
    obtain ⟨-, h1, -, h2⟩ := Forall₂.getElem' hargs' k (by rw [hargs'.length_eq]; exact hk) hk
    exact ⟨h1, h2⟩
  have hR := reqR_extend (request_facts hplat hrun.request) hext
  have hb : ∀ li wk, StoreR (Mem.ofVecs bf rq li wk) Index.EI ix es_b :=
    fun li wk => storeR_of_build hplat hpk hargs hix hrel htr_b rq li wk
  have hbid : ∀ a u s o n id, KeyAt s o n u → Index.EI.entity ix a s o n = Result.ok (some id) →
      id.val < ov.nbase.val := by
    intro a u s o n id hk he
    rw [hnb]; exact indexEI_entity_lt hixok hk he
  have htr : es.Transitive := overlay_transitive htr_b hlen hclos'
    (fun j hj => hd.find j (by have := hd.len_us; omega)) hd.all hrun.comb hdisj hnamed hnoadd
  exact ⟨hR, overlaid_storeR Index.EI ix hb hbid hov hrecs hcan hdisj hrun.comb, hdisj, htr,
    ⟨fe, hstore, hix⟩, ds, addrs, us, hov, hrecs, hcan⟩

theorem ovI_large (ix : index.SortedIndex) (ov : overlay.Overlay) :
    (OvI Index.EI).large ⟨ix, ov⟩ ⦃ _ => True ⦄ := by
  show overlay.Overlaid.Insts.Cedarx_kernelExecEntities.large Index.EI ⟨ix, ov⟩ ⦃ _ => True ⦄
  simp [overlay.Overlaid.Insts.Cedarx_kernelExecEntities.large,
    index.SortedIndex.Insts.Cedarx_kernelExecEntities.large]

/-- **End to end with added entities, full program.** As `CorrectOnBytes.end_to_end`, for a request
    with added entities: the main crate ran `OverlayRun` (the base store `ix`, the added entities
    packed into the request buffer `rq`, `prepare_overlay` returned `ov`), and `es` is the base
    `es_b` with the added entities `es_a`, whose ancestors are the closure of their direct parents.
    `authz.is_authorized` on the instance `OvI Index.EI` on `⟨ix, ov⟩` (the kernel's `Overlaid`
    over the base store) satisfies `AuthzPost ps_ req es`, and its three vectors are Cedar's lists
    for `es`. Compared with `end_to_end`, the transitivity hypothesis is on the base `es_b` only;
    that of `es` is proved (`overlay_transitive`). -/
theorem end_to_end_overlay (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps_ schema .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {req : Request} {es_b es_a es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env)
    (hin : Cedarc.Compiler.InputsCanonical req es) (htr_b : es_b.Transitive)
    {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRun req es_b es_a es bf rq0 rq vars ix ov) :
    kps.kind = cepa.KIND_FULL ∧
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
  have H := Artifact.decode_policy_set_correct hplat hc v hv
  rw [hdec, WP.spec_ok] at H
  obtain ⟨-, -, -, -, -, -, heffs, hkind, ⟨cpF, hpath, hfull⟩, hlt, hll⟩ := H kps rfl
  obtain ⟨helen, heff0⟩ := effects_of heffs
  have hpermit : authz.PERMIT = 0#u8 := by simp [authz.PERMIT]
  have heff : ∀ (k : Nat) (h : k < ps_.length),
      (kps.effects.val[k]! = authz.PERMIT ↔ ps_[k].effect = .permit) :=
    fun k h => by rw [hpermit]; exact heff0 k h
  have hmax : ps_.length < 2^32 := (Artifact.compilePolicySetEncoded_ok hc).choose_spec.choose_spec.2.1
  obtain ⟨hR, hsto, -⟩ := overlayRun_facts hplat htr_b hrun
  obtain ⟨hrunP, hn⟩ := LinksEnd.mainFull_prun hpath hmem hwf hin
  have hFull : Authz.FullProgOK (OvI Index.EI) fp bf rq vars ⟨ix, ov⟩ (alloc.vec.Vec.len kps.effects)
      (ps_.map fun q => IR.stat q.toExpr req es).toArray :=
    LinksEnd.progRunG hplat schema.ets hfull hload hR (OvI Index.EI) ⟨ix, ov⟩ (ovI_large ix ov) hsto
      hrunP _ (by rw [alloc.vec.Vec.len_val, hn]; exact helen)
  refine ⟨?_, fun lx wk stack refs fields res tres permits forbids erroring => ?_⟩
  · apply UScalar.eq_of_val_eq; rw [hkind]; unfold cepa.KIND_FULL; rfl
  have h1 := Authz.is_authorized_correct (OvI Index.EI) ps_ kps.links lx hlt hll kps.effects hFull helen
    hmax heff wk stack refs fields res tres permits forbids erroring
  have h2 := Authz.is_authorized_ordered (OvI Index.EI) ps_ kps.links lx hlt hll kps.effects hFull helen
    hmax heff wk stack refs fields res tres permits forbids erroring
  obtain ⟨x, hx, hx1⟩ := of_spec h1
  rw [hx, WP.spec_ok] at h2
  rw [hx, WP.spec_ok]
  exact ⟨hx1, h2⟩

/-- **End to end with added entities, decision program.** As `CorrectOnBytes.end_to_end_decision`,
    for a request with added entities (`OverlayRun`), against `isAuthorized req es`. -/
theorem end_to_end_overlay_decision (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps_ schema .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {req : Request} {es_b es_a es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env)
    (hin : Cedarc.Compiler.InputsCanonical req es) (htr_b : es_b.Transitive)
    {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRun req es_b es_a es bf rq0 rq vars ix ov) :
    kps.kind = cepa.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (OvI Index.EI) fp kps.links lx bf rq vars ⟨ix, ov⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es ps_).decision = .allow)) ⦄) := by
  have H := Artifact.decode_policy_set_correct hplat hc v hv
  rw [hdec, WP.spec_ok] at H
  obtain ⟨-, -, -, -, -, -, -, hkind, ⟨cpD, hpath, hdecp⟩, hlt, -⟩ := H kps rfl
  obtain ⟨hR, hsto, -⟩ := overlayRun_facts hplat htr_b hrun
  obtain ⟨hrunP, hn⟩ := LinksEnd.mainDecision_prun hpath hmem hwf hin
  have hDec : Authz.FullProgOK (OvI Index.EI) fp bf rq vars ⟨ix, ov⟩ 1#usize
      #[if (isAuthorized req es ps_).decision = .allow then 1 else 0] :=
    LinksEnd.progRunG hplat schema.ets hdecp hload hR (OvI Index.EI) ⟨ix, ov⟩ (ovI_large ix ov) hsto
      hrunP 1#usize (by rw [hn]; rfl)
  refine ⟨?_, fun lx wk stack refs fields res tres =>
    Authz.decide_correct (OvI Index.EI) ps_ kps.links lx hlt hDec wk stack refs fields res tres⟩
  apply UScalar.eq_of_val_eq; rw [hkind]; unfold cepa.KIND_DECISION; rfl

end CedarxProofs.Overlay
