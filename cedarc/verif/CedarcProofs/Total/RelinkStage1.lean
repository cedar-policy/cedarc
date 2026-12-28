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

import CedarcProofs.Total.RelinkWire

/-!
# Totality of the first stage of `compileRelink`

When the steps of `compileRelink` up to the links digest input succeed in Lean, `compile_relink_1`
returns `Ok`. The decoder of the compiled schema (`decode_schema`) is a hypothesis of
`compile_relink_rows_tot` and `compile_relink_1_tot`.
-/
open Aeneas Aeneas.Std Result
open CommonProofs (usub_ok uadd_ok)
open Cedarx.Packed
open Cedarc Cedarc.Read Cedarc.Proof Cedarc.Schema
open cedarc_kernel

namespace CedarcProofs

theorem find_section_loop_spec (ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)) (id : Std.U32)
    (i : Usize) : relink.find_section_loop ss id i ⦃ _ => True ⦄ := by
  have := vec_len_le ss
  induction hm : ss.val.length - i.val generalizing i with
  | zero => rw [relink.find_section_loop.eq_1]; tot
  | succ n ih => rw [relink.find_section_loop.eq_1]; tot
attribute [step] find_section_loop_spec

@[step] theorem find_section_spec (ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)) (id : Std.U32) :
    relink.find_section ss id ⦃ _ => True ⦄ := by
  unfold relink.find_section; tot

theorem vec_eq_of_rbytes {a c : alloc.vec.Vec Std.U8} {y : ByteArray} (ha : RBytes a y) (hc : RBytes c y) :
    a.val = c.val := by
  have e : a.val.map toU8 = c.val.map toU8 := by rw [ha, hc]
  exact List.map_injective_iff.mpr toU8_inj e

theorem compile_relink_rows_tot {sp : relink.Split} {sp' : Split} (hs : RSplit sp sp')
    {lt : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8) × alloc.vec.Vec (alloc.vec.Vec types.Name))}
    {lt' : List (List Cedar.Spec.SlotID × List (List Cedar.Spec.EntityType))}
    (hlt : List.Forall₂ RTypesEntry lt.val lt')
    {cesc : alloc.vec.Vec Std.U8} {cesc' : ByteArray} (hc : RBytes cesc cesc')
    {a : alloc.vec.Vec tinput.TemplateLinkedPolicy} {A : Cedar.Spec.TemplateLinkedPolicies}
    (ha : List.Forall₂ RLink a.val A) {rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {R : List String} (hR : List.Forall₂ RStr rm.val R)
    (hdec : ∃ x, schema_decode.decode_schema cesc = ok (.Ok x))
    {sid' : ByteArray} {cs' : Cedarc.Schema.CompiledSchema} {added' : List PLink}
    {drows' : List (String × String × List Cedar.Spec.EntityUID)} {di' : ByteArray}
    (hds : decodeSchema cesc' = .ok (sid', cs'))
    (hsid : (sid'.data == sp'.md.schemaId.data) = true)
    (hchk : relinkCheck sp' A R = .ok ())
    (hadd : A.mapM (addedRow sp'.links.templates lt' cs') = .ok added')
    (hdr : (sp'.links.rows.filter (fun x => !R.contains x.id) ++ added').mapM
      (digestRowOk sp'.links.templates) = .ok drows')
    (hdi : Wire.linksDigestInputRows drows' = .ok di') (hdisz : di'.size ≤ Usize.max)
    (hsum : (sp'.links.rows.filter (fun x => !R.contains x.id)).length + added'.length ≤ Usize.max) :
    ∃ rows di, relink.compile_relink_rows sp lt cesc a rm = ok (.Ok (rows, di)) := by
  have ht := hs.2.2.2.2.2.1
  have hrows := hs.2.2.2.2.2.2.1
  obtain ⟨⟨sid, cs⟩, hdx⟩ := hdec
  obtain ⟨sid2, cs2, hds2, esid, ecs⟩ := decode_schema_rel hc hdx
  rw [hds] at hds2
  simp only [Except.ok.injEq, Prod.mk.injEq] at hds2
  obtain ⟨rfl, rfl⟩ := hds2
  have hbeq : eq.bytes_eq sid sp.md.schema_id = ok true := by
    apply bytes_eq_true
    have e1 : sp.md.schema_id.val.map toU8 = sid'.data.toList := by
      have := hs.1.2.1
      have h2 : sid'.data = sp'.md.schemaId.data := by simpa using hsid
      rw [h2]; exact this
    exact vec_eq_of_rbytes esid e1
  have hchk' := relink_check_tot hs ha hR hchk
  obtain ⟨added, hadd_r⟩ := added_rows_tot ht hlt ecs ha hadd
  obtain ⟨ys, hys, eadd⟩ := added_rows_rel ht hlt ecs ha hadd_r
  rw [hadd] at hys
  simp only [Except.ok.injEq] at hys
  subst hys
  obtain ⟨nr, hnr⟩ := new_rows_tot' sp.links.rows rm added hrows hR (by rw [eadd.length_eq]; exact hsum)
  have enr := new_rows_rel hrows hR eadd hnr
  have hall : ∀ x ∈ sp'.links.rows.filter (fun x => !R.contains x.id) ++ added', x.tpl < sp'.links.templates.length := by
    intro x hx
    obtain ⟨y, hy⟩ := mapM_ok_mem _ _ drows' hdr x hx
    simp only [digestRowOk] at hy
    cases hq : sp'.links.templates[x.tpl]? with
    | none => rw [hq] at hy; cases hy
    | some t => exact (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨dr, hdr_r⟩ := relink_digest_rows_tot ht enr hall
  obtain ⟨ys2, hys2, erow⟩ := relink_digest_rows_ok ht enr hdr_r
  rw [hdr] at hys2
  simp only [Except.ok.injEq] at hys2
  subst hys2
  obtain ⟨di, hdi_r, edi⟩ := links_digest_input_rows_total_w erow hdi hdisz
  refine ⟨nr, di, ?_⟩
  unfold relink.compile_relink_rows
  simp only [hdx, Std.bind_ok, Std.uncurry_apply_pair, hbeq, ↓reduceIte,
    hchk', hadd_r, hnr, hdr_r, hdi_r]

theorem compile_relink_1_tot {art cesc : alloc.vec.Vec Std.U8} {art' cesc' : ByteArray}
    (hart : RBytes art art') (hc : RBytes cesc cesc')
    {a : alloc.vec.Vec tinput.TemplateLinkedPolicy} {A : Cedar.Spec.TemplateLinkedPolicies}
    (ha : List.Forall₂ RLink a.val A) {rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {R : List String} (hR : List.Forall₂ RStr rm.val R)
    (hdec : ∃ x, schema_decode.decode_schema cesc = ok (.Ok x))
    {sp' : Split} {sec : UInt32 × ByteArray}
    {lt' : List (List Cedar.Spec.SlotID × List (List Cedar.Spec.EntityType))}
    {sid' : ByteArray} {cs' : Cedarc.Schema.CompiledSchema} {added' : List PLink}
    {drows' : List (String × String × List Cedar.Spec.EntityUID)} {di' : ByteArray}
    (hsp : splitPolicySet art' = .ok sp')
    (hsec : sp'.md.sections.find? (·.1 == Wire.sectionLinkTypes) = some sec)
    (hlt : decodeLinkTypes sec.2 sp'.links.templates = .ok lt')
    (hds : decodeSchema cesc' = .ok (sid', cs'))
    (hsid : (sid'.data == sp'.md.schemaId.data) = true)
    (hchk : relinkCheck sp' A R = .ok ())
    (hadd : A.mapM (addedRow sp'.links.templates lt' cs') = .ok added')
    (hdr : (sp'.links.rows.filter (fun x => !R.contains x.id) ++ added').mapM
      (digestRowOk sp'.links.templates) = .ok drows')
    (hdi : Wire.linksDigestInputRows drows' = .ok di') (hdisz : di'.size ≤ Usize.max)
    (hsum : (sp'.links.rows.filter (fun x => !R.contains x.id)).length + added'.length ≤ Usize.max) :
    ∃ sp rows di, relink.compile_relink_1 art cesc a rm = ok (.Ok (sp, rows, di)) := by
  obtain ⟨sp, hsp_r, hrs⟩ := split_policy_set_tot hart hsp
  obtain ⟨o, ho, -⟩ := spec_ok_exists (find_section_spec sp.md.sections wire.SECTION_LINK_TYPES)
  have eo := find_section_rel hrs.1.2.2.2 (id' := Wire.sectionLinkTypes)
    (by simp [cedarc_kernel.wire.SECTION_LINK_TYPES, Wire.sectionLinkTypes]) ho
  rw [hsec] at eo
  cases o with
  | none => exact absurd eo id
  | some k =>
  obtain ⟨hk, hk2⟩ := eo
  have hsecb : RBytes (sp.md.sections.val[k.val]'hk).2 sec.2 := hk2.2
  obtain ⟨lt, hlt_r, elt⟩ := decode_link_types_tot hsecb hrs.2.2.2.2.2.1 hlt
  obtain ⟨rows, di, hrd⟩ := compile_relink_rows_tot hrs elt hc ha hR hdec hds hsid hchk hadd hdr hdi hdisz hsum
  refine ⟨sp, rows, di, ?_⟩
  unfold relink.compile_relink_1
  have hkl : k.val < sp.md.sections.val.length := hk
  obtain ⟨⟨kid, kb⟩, hkx⟩ : ∃ x, sp.md.sections.val[k.val]'hk = x := ⟨_, rfl⟩
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) sp.md.sections k = ok (kid, kb) := by
    rw [index_ok sp.md.sections k hk]; exact congrArg ok hkx
  rw [hkx] at hlt_r hsecb
  simp only [hsp_r, Std.bind_ok, Std.uncurry_apply_pair, ho, hidx, hlt_r, hrd]

end CedarcProofs
