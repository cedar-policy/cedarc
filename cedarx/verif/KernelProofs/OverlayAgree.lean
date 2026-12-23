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

import KernelProofs.OverlayChecked
import KernelProofs.ProtoLoad

/-!
# The entity overlay: agreement with a rebuilt store, and protobuf bases

* `overlay_agrees_with_rebuild`, `overlay_agrees_with_rebuild_decision`: a run with the overlay
  and a run on a store built from all the entities (`RebuildRun`, the existing `end_to_end` path)
  give the same decision and the same policy lists, when both return an answer. Both are
  corollaries of `end_to_end_overlay` and `end_to_end`: the two runs compute
  `isAuthorized req es ps_` for the same `es`.
* `end_to_end_overlay_proto` and its three siblings: the base loaded by `load_entities`
  (`Store::from_protobuf`); they reduce to the main theorems with `load_entities_correct`.
* `end_to_end_overlay_checked_proto_loaded`, `end_to_end_overlay_checked_decision_proto_loaded`:
  the same on the base store `add_parent_actions` returns (`OverlayRunProtoLoaded`); they reduce
  to `end_to_end_overlay_checked_loaded` and `end_to_end_overlay_checked_decision_loaded`.

`RebuildRun` needs the lists handed to `build_index` to be the ancestor sets of `es`
(`MainCrateStore`), as `end_to_end` does.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Thm
open Cedar.Data

namespace KernelProofs.Overlay

open KernelProofs KernelProofs.Index KernelProofs.IndexBuild KernelProofs.EndToEnd

/-- The run on a store built from all the entities `es`, as `end_to_end` has it. -/
structure RebuildRun (req : Request) (es : Entities) (bf' rq' : alloc.vec.Vec Std.U8)
    (vars' : exec.Vars) (ix' : index.SortedIndex) : Prop where
  request : MainCrateRequest req rq' vars'
  store : ∃ fe', MainCrateStore es bf' fe' ∧ build_index.build_index fe' = Result.ok (.Ok ix')

theorem post_of {α : Type} {m : Std.Result α} {P : α → Prop} {x : α} (h : m ⦃ r => P r ⦄)
    (he : m = Result.ok x) : P x := by
  rw [he, WP.spec_ok] at h; exact h

/-- **Agreement with a rebuilt store, full program.** The overlay run and the run on a store
    built from all the entities give the same decision and the same permit, forbid and erroring
    lists (as policy ids, in order), when both return an answer. -/
theorem overlay_agrees_with_rebuild (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps_ schema .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {req : Request} {es_b es_a es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env)
    (hin : Cedarc.Compiler.InputsCanonical req es) (htr_b : es_b.Transitive)
    {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRun req es_b es_a es bf rq0 rq vars ix ov)
    {bf' rq' : alloc.vec.Vec Std.U8} {vars' : exec.Vars} {ix' : index.SortedIndex}
    (hreb : RebuildRun req es bf' rq' vars' ix') :
    ∀ lx wk stack refs fields res tres permits forbids erroring
      lx' wk' stack' refs' fields' res' tres' permits' forbids' erroring' r1 r2,
      authz.is_authorized (OvI Index.EI) fp kps.links lx kps.effects bf rq vars ⟨ix, ov⟩ wk stack
        refs fields res tres permits forbids erroring = Result.ok r1 →
      authz.is_authorized Index.EI fp kps.links lx' kps.effects bf' rq' vars' ix' wk' stack'
        refs' fields' res' tres' permits' forbids' erroring' = Result.ok r2 →
      ∀ a1 a2, r1.1 = .Ok a1 → r2.1 = .Ok a2 →
        a1 = a2 ∧
        r1.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) =
          r2.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) ∧
        r1.2.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) =
          r2.2.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) ∧
        r1.2.2.2.2.2.2.2.2.2.val.map (fun x => ps_[x.1.val]!.id) =
          r2.2.2.2.2.2.2.2.2.2.val.map (fun x => ps_[x.1.val]!.id) := by
  intro lx wk stack refs fields res tres permits forbids erroring
    lx' wk' stack' refs' fields' res' tres' permits' forbids' erroring' r1 r2 h1 h2 a1 a2 ha1 ha2
  have htr : es.Transitive := (overlayRun_facts hplat htr_b hrun).2.2.2.1
  obtain ⟨fe', hstore', hix'⟩ := hreb.store
  have P1 := post_of ((end_to_end_overlay hplat hc v hv hdec hload hmem hwf hin htr_b hrun).2
    lx wk stack refs fields res tres permits forbids erroring) h1
  have P2 := post_of ((end_to_end hplat hc v hv hdec hload hmem hwf hin htr hreb.request hstore'
    hix').2 lx' wk' stack' refs' fields' res' tres' permits' forbids' erroring') h2
  obtain ⟨⟨-, Q1⟩, L1⟩ := P1
  obtain ⟨⟨-, Q2⟩, L2⟩ := P2
  obtain ⟨p1, f1, e1⟩ := L1 a1 ha1
  obtain ⟨p2, f2, e2⟩ := L2 a2 ha2
  have d1 := (Q1 a1 ha1).1
  have d2 := (Q2 a2 ha2).1
  refine ⟨?_, p1.trans p2.symm, f1.trans f2.symm, e1.trans e2.symm⟩
  cases a1 <;> cases a2 <;> simp_all

/-- **Agreement with a rebuilt store, decision program.** -/
theorem overlay_agrees_with_rebuild_decision (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps_ schema .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {req : Request} {es_b es_a es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env)
    (hin : Cedarc.Compiler.InputsCanonical req es) (htr_b : es_b.Transitive)
    {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRun req es_b es_a es bf rq0 rq vars ix ov)
    {bf' rq' : alloc.vec.Vec Std.U8} {vars' : exec.Vars} {ix' : index.SortedIndex}
    (hreb : RebuildRun req es bf' rq' vars' ix') :
    ∀ lx wk stack refs fields res tres lx' wk' stack' refs' fields' res' tres' r1 r2,
      authz.decide (OvI Index.EI) fp kps.links lx bf rq vars ⟨ix, ov⟩ wk stack refs fields res tres
        = Result.ok r1 →
      authz.decide Index.EI fp kps.links lx' bf' rq' vars' ix' wk' stack' refs' fields' res' tres'
        = Result.ok r2 →
      ∀ a1 a2, r1.1 = .Ok a1 → r2.1 = .Ok a2 → a1 = a2 := by
  intro lx wk stack refs fields res tres lx' wk' stack' refs' fields' res' tres' r1 r2 h1 h2 a1 a2
    ha1 ha2
  have htr : es.Transitive := (overlayRun_facts hplat htr_b hrun).2.2.2.1
  obtain ⟨fe', hstore', hix'⟩ := hreb.store
  have P1 := post_of ((end_to_end_overlay_decision hplat hc v hv hdec hload hmem hwf hin htr_b
    hrun).2 lx wk stack refs fields res tres) h1
  have P2 := post_of ((end_to_end_decision hplat hc v hv hdec hload hmem hwf hin htr hreb.request
    hstore' hix').2 lx' wk' stack' refs' fields' res' tres') h2
  have d1 := P1.2 a1 ha1
  have d2 := P2.2 a2 ha2
  cases a1 <;> cases a2 <;> simp_all

/-! ### Protobuf bases -/

/-- `OverlayRun` with the base loaded by `load_entities` (`Store::from_protobuf`) from the bytes
    `b`, which `Cedarx.Proto.entities` decodes into `es_b`. -/
structure OverlayRunProto (req : Request) (es_b es_a es : Entities) (b : Slice Std.U8)
    (bf rq0 rq : alloc.vec.Vec Std.U8) (vars : exec.Vars)
    (ix : index.SortedIndex) (ov : overlay.Overlay) : Prop where
  request : MainCrateRequest req rq0 vars
  base : ∃ fe, proto.load_entities b = Result.ok (.Ok (bf, fe)) ∧
    build_index.build_index fe = Result.ok (.Ok ix) ∧ Cedarx.Proto.entities (sBytes b) = .ok es_b
  added : ∃ (fe0 : build_index.KEntities) (ds : List EntityData) (addrs : List (Std.U32 × Std.U32))
      (us : List EntityUID) (pps : List (List EntityUID)) (sc0 sc : build_index.KEntities)
      (ov0 : overlay.Overlay),
    MainCrateOverlay es_a rq0 rq fe0 ds addrs us pps ∧
    (∀ j (hj : j < us.length) w, w ∈ (ds[j]!).ancestors ↔ OvAnc es_b us pps j w) ∧
    overlay.prepare_overlay ix fe0 sc0 ov0 = Result.ok (.Ok (), sc, ov)
  comb : Overlays es_b es_a es

theorem OverlayRunProto.run {req : Request} {es_b es_a es : Entities}
    {b : Slice Std.U8} {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (h : OverlayRunProto req es_b es_a es b bf rq0 rq vars ix ov) :
    OverlayRun req es_b es_a es bf rq0 rq vars ix ov := by
  obtain ⟨fe, hload, hix, hes⟩ := h.base
  obtain ⟨es', hes', hstore⟩ := ProtoLoad.load_entities_correct b hload hix
  rw [hes] at hes'
  cases hes'
  exact ⟨h.request, ⟨fe, hstore, hix⟩, h.added, h.comb⟩

/-- `end_to_end_overlay` with the base from protobuf. -/
theorem end_to_end_overlay_proto (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps_ schema .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {req : Request} {es_b es_a es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env)
    (hin : Cedarc.Compiler.InputsCanonical req es) (htr_b : es_b.Transitive)
    {b : Slice Std.U8} {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRunProto req es_b es_a es b bf rq0 rq vars ix ov) :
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
              ps_.filterMap (errored · req es) ⦄) :=
  end_to_end_overlay hplat hc v hv hdec hload hmem hwf hin htr_b hrun.run

/-- `end_to_end_overlay_decision` with the base from protobuf. -/
theorem end_to_end_overlay_proto_decision (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps_ schema .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {req : Request} {es_b es_a es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env)
    (hin : Cedarc.Compiler.InputsCanonical req es) (htr_b : es_b.Transitive)
    {b : Slice Std.U8} {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRunProto req es_b es_a es b bf rq0 rq vars ix ov) :
    kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (OvI Index.EI) fp kps.links lx bf rq vars ⟨ix, ov⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es ps_).decision = .allow)) ⦄) :=
  end_to_end_overlay_decision hplat hc v hv hdec hload hmem hwf hin htr_b hrun.run

/-- `end_to_end_overlay_checked` with the base from protobuf. -/
theorem end_to_end_overlay_checked_proto (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps_ sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {b : Slice Std.U8} {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRunProto req es_b es_a es b bf rq0 rq vars ix ov)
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
              ps_.filterMap (errored · req (Cedarc.Schema.insertActions cs es)) ⦄) :=
  end_to_end_overlay_checked hplat hc v hv hdec hload hsc sv hsv hsdec hcs hin hanc_wf htr_b hrun.run
    e1 e2 e3 hcr hce hemp hco hnb hlen

/-- `end_to_end_overlay_checked_decision` with the base from protobuf. -/
theorem end_to_end_overlay_checked_decision_proto (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps_ sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {b : Slice Std.U8} {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRunProto req es_b es_a es b bf rq0 rq vars ix ov)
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
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.insertActions cs es) ps_).decision = .allow)) ⦄) :=
  end_to_end_overlay_checked_decision hplat hc v hv hdec hload hsc sv hsv hsdec hcs hin hanc_wf htr_b
    hrun.run e1 e2 e3 hcr hce hemp hco hnb hlen


/-! ### Protobuf bases, from the loaded base store -/

/-- The run of `OverlayRunProto` on the loaded base store: `load_entities` loaded `bf` from `b`,
    `build_index` indexed it into `ix0`, `add_parent_actions ks bf ix0` returned `ix`, `empty` and
    `bf'`, and `prepare_overlay` ran on `ix`. The added entities and the combined map are as in
    `OverlayRunProto`. -/
structure OverlayRunProtoLoaded (req : Request) (es_b es_a es : Entities) (ks : schema.KSchema)
    (b : Slice Std.U8) (bf bf' rq0 rq : alloc.vec.Vec Std.U8) (vars : exec.Vars)
    (ix : index.SortedIndex) (empty : Std.U32) (ov : overlay.Overlay) : Prop where
  request : MainCrateRequest req rq0 vars
  base : ∃ fe ix0, proto.load_entities b = Result.ok (.Ok (bf, fe)) ∧
    build_index.build_index fe = Result.ok (.Ok ix0) ∧
    actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf') ∧
    Cedarx.Proto.entities (sBytes b) = .ok es_b
  added : ∃ (fe0 : build_index.KEntities) (ds : List EntityData) (addrs : List (Std.U32 × Std.U32))
      (us : List EntityUID) (pps : List (List EntityUID)) (sc0 sc : build_index.KEntities)
      (ov0 : overlay.Overlay),
    MainCrateOverlay es_a rq0 rq fe0 ds addrs us pps ∧
    (∀ j (hj : j < us.length) w, w ∈ (ds[j]!).ancestors ↔ OvAnc es_b us pps j w) ∧
    overlay.prepare_overlay ix fe0 sc0 ov0 = Result.ok (.Ok (), sc, ov)
  comb : Overlays es_b es_a es

/-- A run of `OverlayRunProtoLoaded` is a run of `OverlayRunLoaded`: the store `load_entities`
    loads is a store of the entities `Cedarx.Proto.entities` decodes (`load_entities_correct`). -/
theorem OverlayRunProtoLoaded.run {req : Request} {es_b es_a es : Entities} {ks : schema.KSchema}
    {b : Slice Std.U8} {bf bf' rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {empty : Std.U32} {ov : overlay.Overlay}
    (h : OverlayRunProtoLoaded req es_b es_a es ks b bf bf' rq0 rq vars ix empty ov) :
    OverlayRunLoaded req es_b es_a es ks bf bf' rq0 rq vars ix empty ov := by
  obtain ⟨fe, ix0, hload, hix0, hadd, hes⟩ := h.base
  obtain ⟨es', hes', hstore⟩ := ProtoLoad.load_entities_correct b hload hix0
  rw [hes] at hes'
  cases hes'
  exact ⟨h.request, ⟨fe, ix0, hstore, hix0, hadd⟩, h.added, h.comb⟩

/-- `end_to_end_overlay_checked_loaded` with the base from protobuf. The ancestor sets of the base
    are well formed by `load_entities_canonical`, so the hypothesis `hanc_b` of
    `end_to_end_overlay_checked_loaded` is not needed. -/
theorem end_to_end_overlay_checked_proto_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps_ sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {b : Slice Std.U8} {bf bf' rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {empty : Std.U32} {ov : overlay.Overlay}
    (hrun : OverlayRunProtoLoaded req es_b es_a es ks b bf bf' rq0 rq vars ix empty ov)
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
  obtain ⟨fe, ix0, hle, -, -, hes⟩ := hrun.base
  exact end_to_end_overlay_checked_loaded hplat hc v hv hdec hload hsc sv hsv hsdec hcs hin hanc_wf
    (ProtoLoad.load_entities_canonical b hle hes).2.2 htr_b hrun.run e1 e2 e3 hcr hce hco hnb hlen

/-- `end_to_end_overlay_checked_decision_loaded` with the base from protobuf, as
    `end_to_end_overlay_checked_proto_loaded`. -/
theorem end_to_end_overlay_checked_decision_proto_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps_ sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {b : Slice Std.U8} {bf bf' rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {empty : Std.U32} {ov : overlay.Overlay}
    (hrun : OverlayRunProtoLoaded req es_b es_a es ks b bf bf' rq0 rq vars ix empty ov)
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
  obtain ⟨fe, ix0, hle, -, -, hes⟩ := hrun.base
  exact end_to_end_overlay_checked_decision_loaded hplat hc v hv hdec hload hsc sv hsv hsdec hcs hin hanc_wf
    (ProtoLoad.load_entities_canonical b hle hes).2.2 htr_b hrun.run e1 e2 e3 hcr hce hco hnb hlen

end KernelProofs.Overlay
