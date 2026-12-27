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


import CedarcProofs.TotalRelinkStage2

/-!
# Totality of `compileRelink`

`compile_relink_2` returns the bytes of the second stage of `compileRelink`, and with
`compile_relink_1` the kernel returns the bytes of `compileRelink` when they fit in a `Vec`.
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
