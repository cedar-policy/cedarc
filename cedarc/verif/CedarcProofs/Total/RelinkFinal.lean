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
import CedarcProofs.Total.RelinkStage2

/-!
# Totality of `compileRelink`

`compile_relink_2` returns the bytes of the second stage of `compileRelink`
(`compile_relink_2_tot`). The kernel stages `compile_relink_1` and `compile_relink_2` together
return the bytes of `compileRelink` when they fit in a `Vec`.
-/
open Aeneas Aeneas.Std Result
open CommonProofs (usub_ok uadd_ok)
open Cedarx.Packed
open Cedarc Cedarc.Read Cedarc.Proof Cedarc.Schema
open cedarc_kernel

namespace CedarcProofs

theorem encode_header_grows {b : ByteArray} {ps : List (Cedar.Spec.PolicyID × Cedar.Spec.Effect)}
    {z : ByteArray} (h : (rl% encodeHeader) b ps = .ok z) : b.size ≤ z.size := by
  rl_unfold_at encodeHeader at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_ex h
  rw [foldlM_foldE] at h
  have g1 := foldE_grows polStep polStep_grows _ _ _ h
  have := u32_grows _ _ _ hb1
  omega

theorem compile_relink_2_tot {sp : relink.Split} {sp' : Split} (hs : RSplit sp sp')
    {rows : alloc.vec.Vec bytecode.PLink} {rl : List PLink}
    (hr : List.Forall₂ RPLink rows.val rl) {d : alloc.vec.Vec Std.U8} {d' : ByteArray}
    (hd : RBytes d d') {y y1 y2 : ByteArray}
    (hy : (rl% encodeRawLinks) d' sp'.links.templates rl sp'.links.forbids = .ok y)
    (hy1 : Wire.encodeMetadata "CEPA".toUTF8
      { sp'.md with sections := sp'.md.sections ++ [(Wire.sectionLinks, y)] } = .ok y1)
    (hy2 : (rl% encodeHeader) y1 (sp'.policies.take (sp'.policies.length - sp'.links.rows.length) ++
      rl.map fun x => (x.id, (rl% rowEffect) sp'.links.templates x)) = .ok y2)
    (hz : (pushBytes (pushU8 y2 (Wire.kindCode sp'.kind)) sp'.prog).size ≤ policySetMax) :
    ∃ r, relink.compile_relink_2 sp rows d = ok (.Ok r) ∧
      RBytes r (pushBytes (pushU8 y2 (Wire.kindCode sp'.kind)) sp'.prog) := by
  obtain ⟨hmd, hpol, hkind, hprog, hdig, hts, hrows, hforb⟩ := hs
  have hz2 : y2.size + 1 + sp'.prog.size ≤ Usize.max := by
    have : policySetMax ≤ Usize.max := by unfold policySetMax; scalar_tac
    simpa [size_pushBytes, size_pushU8] using le_trans hz this
  have hge2 := encode_header_ge hy2
  obtain ⟨hs1, hs2⟩ := encodeMetadata_sections_le hy1
  have hyle : y.size ≤ y1.size := hs2 (Wire.sectionLinks, y) (by simp)
  have hg1 : y1.size ≤ y2.size := encode_header_grows hy2
  obtain ⟨links, hl, el⟩ := encode_raw_links_total_w hd hts hr hforb hy (by omega)
  obtain ⟨m, hm⟩ := cepa_magic_ex
  have hm' : RBytes m "CEPA".toUTF8 := cepa_magic_ok hm
  obtain ⟨ns, hns, hnsv⟩ := nat_sub_ex (alloc.vec.Vec.len sp.policies) (alloc.vec.Vec.len sp.links.rows)
  have hsl : sp.md.sections.val.length + 1 ≤ Usize.max := by
    have := hmd.2.2.2.length_eq
    simp at hs1; omega
  obtain ⟨md2, hmd2⟩ := with_section_ex sp.md wire.SECTION_LINKS links hsl
  have emd := with_section_rel hmd (id' := Wire.sectionLinks)
    (by simp [cedarc_kernel.wire.SECTION_LINKS, Wire.sectionLinks]) el hmd2
  obtain ⟨b, hb, eb⟩ := encode_metadata_total_w hm' emd hy1 (by omega)
  have ens : ns.val = sp'.policies.length - sp'.links.rows.length := by
    rw [hnsv]
    simp [alloc.vec.Vec.len, hpol.length_eq, hrows.length_eq]
  have hhl : min ns.val sp.policies.val.length + rows.val.length ≤ Usize.max := by
    simp [List.length_append, List.length_take, hr.length_eq, hpol.length_eq, ens] at hge2 ⊢
    omega
  obtain ⟨header, hh⟩ := relink_header_total sp.policies ns sp.links.templates rows hhl
  have eh := relink_header_rel hpol ns hts hr hh
  rw [ens] at eh
  obtain ⟨b1, hb1, e1⟩ := encode_header_total_w eb eh hy2 (by omega)
  obtain ⟨c, hc⟩ := kind_code_ex sp.kind
  obtain ⟨v1, hv1, ev1⟩ := spec_ok_exists (push_u8_spec b1 c (by have := rbytes_size e1; omega))
  obtain ⟨v2, hv2, ev2⟩ := spec_ok_exists (push_bytes_spec v1 sp.prog (by
    have := rbytes_size e1; have := rbytes_size hprog; omega))
  have ev2 : RBytes v2 (pushBytes (pushU8 y2 (Wire.kindCode sp'.kind)) sp'.prog) := by
    rw [← hkind]
    exact rbytes_push_bytes (push_u8_lit e1 hv1 _ (kind_code_rel hc)) hprog hv2
  have hck := check_policy_set_size_ok (b := v2) (by rw [← rbytes_size ev2]; exact hz)
  refine ⟨v2, ?_, ev2⟩
  unfold relink.compile_relink_2
  simp only [hl, Std.bind_ok, hns, hh, hmd2, hm, hb, hb1, hc, hv1, hv2, hck]

end CedarcProofs

/-!
## Composition of the two stages

`relinkStage1` is the part of `compileRelink` up to the input of `H`.
-/
open Aeneas Aeneas.Std Result
open CommonProofs (usub_ok uadd_ok)
open Cedarx.Packed
open Cedarc Cedarc.Read Cedarc.Proof Cedarc.Schema
open cedarc_kernel

namespace CedarcProofs

/-- The split compiled policy set, the new rows and the input of `H` of `compileRelink`
(`Relink.lean`). -/
def relinkStage1 (art cesc : ByteArray) (A : Cedar.Spec.TemplateLinkedPolicies)
    (R : List Cedar.Spec.PolicyID) : Except String (Split × List PLink × ByteArray) := do
  let sp ← splitPolicySet art
  let some (_, lts) := sp.md.sections.find? (·.1 == Wire.sectionLinkTypes)
    | throw "no linkTypes section: the compiled policy set cannot be relinked"
  let lt ← decodeLinkTypes lts sp.links.templates
  let (sid, cs) ← Schema.decodeSchema cesc
  unless sid.data == sp.md.schemaId.data do throw "the compiled schema is for another schema"
  relinkCheck sp A R
  let added ← A.mapM (addedRow sp.links.templates lt cs)
  let rows := sp.links.rows.filter (fun r => !R.contains r.id) ++ added
  let di ← Wire.linksDigestInputRows (← rows.mapM fun r => match sp.links.templates[r.tpl]? with
    | some t => .ok (r.id, t.id, r.uids)
    | none => .error s!"link {r.id}: template index {r.tpl} out of range")
  .ok (sp, rows, di)

theorem mapM_length_ok {α β : Type} {F : α → Except String β} :
    ∀ {l : List α} {ys : List β}, l.mapM F = .ok ys → ys.length = l.length
  | [], ys, h => by
    have h' : (Except.ok [] : Except String (List β)) = .ok ys := h
    cases h'; rfl
  | x :: l, ys, h => by
    rw [List.mapM_cons] at h
    cases e : F x with
    | error e' => rw [e] at h; simp [Bind.bind, Except.bind] at h
    | ok y =>
      rw [e] at h
      simp only [Bind.bind, Except.bind] at h
      cases e2 : l.mapM F with
      | error e' => rw [e2] at h; simp at h
      | ok zs =>
        rw [e2] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp [mapM_length_ok e2]

/-- The intermediate values of `relinkStage1`. -/
theorem relinkStage1_inv {art cesc : ByteArray} {A : Cedar.Spec.TemplateLinkedPolicies}
    {R : List Cedar.Spec.PolicyID} {sp1 : Split} {rows : List PLink} {di : ByteArray}
    (h : relinkStage1 art cesc A R = .ok (sp1, rows, di)) :
    ∃ sec lt sid cs added drows, splitPolicySet art = .ok sp1 ∧
      sp1.md.sections.find? (·.1 == Wire.sectionLinkTypes) = some sec ∧
      decodeLinkTypes sec.2 sp1.links.templates = .ok lt ∧ decodeSchema cesc = .ok (sid, cs) ∧
      (sid.data == sp1.md.schemaId.data) = true ∧ relinkCheck sp1 A R = .ok () ∧
      A.mapM (addedRow sp1.links.templates lt cs) = .ok added ∧
      rows = sp1.links.rows.filter (fun x => !R.contains x.id) ++ added ∧
      rows.mapM (digestRowOk sp1.links.templates) = .ok drows ∧
      Wire.linksDigestInputRows drows = .ok di := by
  have h0 := h
  unfold relinkStage1 at h
  dsimp only [Bind.bind, Except.bind] at h
  split at h
  next e => simp at h
  next sp hsp =>
  rcases hq : sp.md.sections.find? (·.1 == Wire.sectionLinkTypes) with _ | ⟨i, lts⟩
  · rw [hq] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
  rw [hq] at h
  dsimp only at h
  rcases hlt : decodeLinkTypes lts sp.links.templates with _ | lt
  · rw [hlt] at h; simp at h
  rw [hlt] at h
  dsimp only at h
  rcases hds : decodeSchema cesc with _ | ⟨sid, cs⟩
  · rw [hds] at h; simp at h
  rw [hds] at h
  dsimp only at h
  by_cases hsid : (sid.data == sp.md.schemaId.data) = true
  swap
  · rw [ite_eq_right hsid] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_left hsid] at h
  rcases hchk : relinkCheck sp A R with _ | u
  · rw [hchk] at h; simp at h
  rw [hchk] at h
  dsimp only at h
  rcases hadd : A.mapM (addedRow sp.links.templates lt cs) with _ | added
  · rw [hadd] at h; simp at h
  rw [hadd] at h
  dsimp only at h
  split at h
  next e => simp at h
  next drows hdr =>
  split at h
  next e => simp at h
  next di hdi =>
  have hdr' : (List.filter (fun r => !R.contains r.id) sp.links.rows ++ added).mapM (digestRowOk sp.links.templates) = .ok drows := by
    refine mapM_agree hdr ?_
    intro x y e
    simp only [digestRowOk]
    split at e
    · rename_i t hx; simp only [Except.ok.injEq] at e; subst e; simp [hx]
    · cases e
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨(i, lts), lt, sid, cs, added, drows, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | assumption | rfl

theorem encodeRawLinks_rows_le {d : ByteArray} {tl : List RawTemplate} {rl : List PLink} {f z : ByteArray}
    (h : (rl% encodeRawLinks) d tl rl f = .ok z) : rl.length ≤ z.size := by
  rl_unfold_at encodeRawLinks at h
  split at h
  · exfalso
    revert h
    simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
  obtain ⟨b1, hb1, h⟩ := bind_ok_ex h
  obtain ⟨b2, hb2, h⟩ := bind_ok_ex h
  obtain ⟨b3, hb3, h⟩ := bind_ok_ex h
  obtain ⟨b4, hb4, h⟩ := bind_ok_ex h
  simp only [Except.ok.injEq] at h; subst h
  have hb4' : foldE linkStep b3 rl = .ok b4 := by
    rw [← foldlM_foldE]
    rw [show (rl% encRow) = linkStep from funext fun b => funext fun l => encRow_eq b l] at hb4
    exact hb4
  have := foldE_len_le linkStep (fun b y z h => by have := linkStep_ge b y z h; omega) _ _ _ hb4'
  have hs : (pushBytes b4 f).size = b4.size + f.size := size_pushBytes _ _
  omega

/-- `compileRelink` returns bytes only when `relinkStage1` and the writers of the second stage
do, with the intermediate bytes `y`, `y1` and `y2`, and the bytes have at most `policySetMax`
bytes. -/
theorem compileRelink_ok_inv {H : ByteArray → ByteArray} {art cesc : ByteArray}
    {A : Cedar.Spec.TemplateLinkedPolicies} {R : List Cedar.Spec.PolicyID} {b : ByteArray}
    (h : compileRelink H art cesc A R = .ok b) :
    ∃ sp rows di y y1 y2, relinkStage1 art cesc A R = .ok (sp, rows, di) ∧
      (rl% encodeRawLinks) (H di) sp.links.templates rows sp.links.forbids = .ok y ∧
      Wire.encodeMetadata "CEPA".toUTF8
        { sp.md with sections := sp.md.sections ++ [(Wire.sectionLinks, y)] } = .ok y1 ∧
      (rl% encodeHeader) y1 (sp.policies.take (sp.policies.length - sp.links.rows.length) ++
        rows.map fun x => (x.id, (rl% rowEffect) sp.links.templates x)) = .ok y2 ∧
      b = pushBytes (pushU8 y2 (Wire.kindCode sp.kind)) sp.prog ∧ b.size ≤ policySetMax := by
  unfold compileRelink at h
  dsimp only [Bind.bind, Except.bind] at h
  split at h
  next e => simp at h
  next sp hsp =>
  rcases hq : sp.md.sections.find? (·.1 == Wire.sectionLinkTypes) with _ | ⟨i, lts⟩
  · rw [hq] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
  rw [hq] at h
  dsimp only at h
  rcases hlt : decodeLinkTypes lts sp.links.templates with _ | lt
  · rw [hlt] at h; simp at h
  rw [hlt] at h
  dsimp only at h
  rcases hds : decodeSchema cesc with _ | ⟨sid, cs⟩
  · rw [hds] at h; simp at h
  rw [hds] at h
  dsimp only at h
  by_cases hsid : (sid.data == sp.md.schemaId.data) = true
  swap
  · rw [ite_eq_right hsid] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_left hsid] at h
  rcases hchk : relinkCheck sp A R with _ | u
  · rw [hchk] at h; simp at h
  rw [hchk] at h
  dsimp only at h
  rcases hadd : A.mapM (addedRow sp.links.templates lt cs) with _ | added
  · rw [hadd] at h; simp at h
  rw [hadd] at h
  dsimp only at h
  split at h
  next e => simp at h
  next drows hdr =>
  split at h
  next e => simp at h
  next di hdi =>
  split at h
  next e => simp at h
  next y hy =>
  split at h
  next e => simp at h
  next y1 hy1 =>
  split at h
  next e => simp at h
  next y2 hy2 =>
  obtain ⟨rfl, hs⟩ := checkPolicySetSize_ok.1 h
  refine ⟨sp, _, di, y, y1, y2, ?_, hy, hy1, hy2, rfl, hs⟩
  simp only [relinkStage1, Bind.bind, Except.bind, hsp, hq, hlt, hds, hsid, ↓reduceIte, hchk, hadd]
  erw [hdr]
  dsimp only
  rw [hdi]

/-- When `compileRelink` returns `b`, `compile_relink_1` returns the split compiled policy set, the
rows and the input `di` of `H`, and for every digest `d` that holds `H` of the bytes of `di`,
`compile_relink_2` returns the bytes `b`.

Hypotheses: `decode_schema` returns `ok` on the compiled schema (its totality is not proved here),
and the input of `H` fits in a `Vec`. -/
theorem compile_relink_total_of_decode {art cesc : alloc.vec.Vec Std.U8} {art' cesc' : ByteArray}
    (hart : RBytes art art') (hc : RBytes cesc cesc')
    {a : alloc.vec.Vec tinput.TemplateLinkedPolicy} {A : Cedar.Spec.TemplateLinkedPolicies}
    (ha : List.Forall₂ RLink a.val A) {rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {R : List String} (hR : List.Forall₂ RStr rm.val R) (H : ByteArray → ByteArray)
    {b : ByteArray} (hb : compileRelink H art' cesc' A R = .ok b)
    (hdec : ∃ x, schema_decode.decode_schema cesc = ok (.Ok x))
    (hdisz : ∀ x, relinkStage1 art' cesc' A R = .ok x → x.2.2.size ≤ Usize.max) :
    ∃ sp rows di, relink.compile_relink_1 art cesc a rm = ok (.Ok (sp, rows, di)) ∧
      ∀ d : alloc.vec.Vec Std.U8, (∀ y, RBytes di y → RBytes d (H y)) →
        ∃ r, relink.compile_relink_2 sp rows d = ok (.Ok r) ∧ RBytes r b := by
  obtain ⟨sp', rows', di', y, y1, y2, h1, hy, hy1, hy2, hbe, hbmax⟩ := compileRelink_ok_inv hb
  have hbsz : b.size ≤ Usize.max :=
    le_trans hbmax (by unfold policySetMax; scalar_tac)
  obtain ⟨sec, lt, sid, cs, added, drows, hsp, hsec, hlt, hds, hsid, hchk, hadd, hrows, hdr, hdi⟩ :=
    relinkStage1_inv h1
  subst hrows
  have hdis := hdisz _ h1
  have hrl := encodeRawLinks_rows_le hy
  have hy1' := (encodeMetadata_sections_le hy1).2 (Wire.sectionLinks, y) (by simp)
  have hg2 := encode_header_grows hy2
  have hg1 : y1.size ≤ y2.size := hg2
  have hbs : y2.size ≤ b.size := by
    rw [hbe, size_pushBytes, size_pushU8]; omega
  have hsm : (List.filter (fun x => !R.contains x.id) sp'.links.rows).length + added.length ≤ Usize.max := by
    simp only [List.length_append] at hrl
    simp only at hy1'
    omega
  have hal : added.length = A.length := mapM_length_ok hadd
  obtain ⟨sp, rows, di, h1r⟩ := compile_relink_1_tot hart hc ha hR hdec hsp hsec hlt hds hsid hchk hadd
    hdr hdi hdis hsm
  refine ⟨sp, rows, di, h1r, fun d hd => ?_⟩
  obtain ⟨sp2, sec2, lt2, sid2, cs2, added2, drows2, di2, hsp2, hrs, hsec2, hlt2, hds2, hsid2, hchk2,
    hadd2, erows, hdr2, hdi2, edi⟩ := compile_relink_1_ok hart hc ha hR h1r
  rw [hsp] at hsp2
  simp only [Except.ok.injEq] at hsp2
  subst hsp2
  rw [hsec] at hsec2
  simp only [Option.some.injEq] at hsec2
  subst hsec2
  rw [hlt] at hlt2
  simp only [Except.ok.injEq] at hlt2
  subst hlt2
  rw [hds] at hds2
  simp only [Except.ok.injEq, Prod.mk.injEq] at hds2
  obtain ⟨rfl, rfl⟩ := hds2
  rw [hadd] at hadd2
  simp only [Except.ok.injEq] at hadd2
  subst hadd2
  have hdd : drows2 = drows := by
    rw [hdr] at hdr2
    simpa using hdr2.symm
  subst hdd
  rw [hdi] at hdi2
  simp only [Except.ok.injEq] at hdi2
  subst hdi2
  have hz : (pushBytes (pushU8 y2 (Wire.kindCode sp'.kind)) sp'.prog).size ≤ policySetMax := by
    rw [← hbe]; exact hbmax
  obtain ⟨r, h2r, er⟩ := compile_relink_2_tot hrs erows (hd _ edi) hy hy1 hy2 hz
  exact ⟨r, h2r, hbe ▸ er⟩

end CedarcProofs
