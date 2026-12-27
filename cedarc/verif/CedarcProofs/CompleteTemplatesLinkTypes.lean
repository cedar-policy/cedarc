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
import CedarcProofs.CompleteTemplatesSet

/-!
# Completeness of the Rust `link_types_section_with`

`link_types_section_with_complete`: on a Rust input and schema related to Lean ones on which
`linkTypesSection` returns a section, with the `templateInfo` of each template, the Rust
`link_types_section_with` returns `Ok`, when the measure `linkTypesMeas` of the Lean input is at
most `Usize.max`. The encoder of the section (`encode_link_types`) shares its `u32` limits with
the Lean `encodeLinkTypes`; its other limit is the size of the encoded bytes.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc

namespace CedarcProofs

/-- The bound of `link_types_section_with` on the Lean input `inp` and schema `s`: `0` without
    templates; with templates, the maximum of the size of the expression of each trueified
    template, the length of `freshEid s`, the number of `slotCandidates s`, for each template the
    number of its `candidateEnvs` over `typeCandidates s` (the slot environments that `linkTypes`
    tries), the size of the
    UTF-8 encoding of each entity type name of each `linkTypes` entry, and the size of the bytes
    of the encoded section. -/
def linkTypesMeas (inp : Cedarc.TInput) (s : Schema) : Nat :=
  if inp.templates = [] then 0 else
  max (inp.templates.foldr (fun p n => max (exprMeas (trueified default p.2).toExpr) n) 0)
  (max (freshEid s).length
  (max (slotCandidates s).length
  (max (inp.templates.foldr (fun p n => max (candidateEnvs p.2 (typeCandidates s)).length n) 0)
  (max (inp.templates.foldr (fun p n => max ((linkTypes p.2 s).foldr (fun l n =>
      max (l.foldr (fun e n => max (encName e).toUTF8.size n) 0) n) 0) n) 0)
  (match Wire.encodeLinkTypes (linkTypesEntries inp.templates s) with
   | .ok y => y.size
   | .error _ => 0)))))

open TplC in
theorem link_types_entries_with_loop_s
    {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {infos : alloc.vec.Vec cedarc_kernel.template.TemplateInfo}
    (hinf : List.Forall₂ RTemplateInfo infos.val (ts'.map fun p => templateInfo p.2 s'))
    (hf : (freshEid s').length ≤ Usize.max) (hc : (slotCandidates s').length ≤ Usize.max)
    (hce : ∀ p ∈ ts', (candidateEnvs p.2 (typeCandidates s')).length ≤ Usize.max)
    (htp : ∀ j (hj : j < ts.val.length), tpolMeas ts.val[j].2 ≤ Usize.max)
    (hn : ∀ p ∈ ts', ∀ l ∈ linkTypes p.2 s', ∀ e ∈ l, (encName e).toUTF8.size ≤ Usize.max) :
    ∀ out (i : Usize), out.val.length ≤ i.val →
      cedarc_kernel.authorizer.link_types_entries_with_loop ts infos s out i ⦃ _ => True ⦄ := by
  have hlen := hts.length_eq
  have hli : infos.val.length = ts'.length := by simpa using hinf.length_eq
  have hl := vec_len_le ts
  intro out i ho
  induction hm : ts.val.length - i.val generalizing out i with
  | zero =>
    rw [cedarc_kernel.authorizer.link_types_entries_with_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len ts := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [cedarc_kernel.authorizer.link_types_entries_with_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len ts := by rw [usize_lt_len]; omega
    have hlt' : i.val < ts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    have hj : i < alloc.vec.Vec.len infos := by rw [usize_lt_len]; omega
    have hj' : i.val < infos.val.length := by omega
    have hil : i.val < ts'.length := by omega
    simp only [hlt, hj, ↓reduceIte]
    rw [index_ok ts i hlt', Std.bind_ok]
    simp only [Std.uncurry]
    obtain ⟨v, hv, -⟩ := spec_ok_exists (slot_ids_s ts.val[i.val].2)
    rw [hv, Std.bind_ok, index_ok infos i hj', Std.bind_ok]
    obtain ⟨v1, hv1, -⟩ := spec_ok_exists
      (link_types_with_s infos.val[i.val] (forall₂_get hts i.val hlt' hil).2 hs hf hc
        (hce _ (List.getElem_mem hil)) (htp _ hlt'))
    have ec := forall₂_get hts i.val hlt' hil
    have ei := forall₂_get hinf i.val hj' (by simpa using hil)
    rw [List.getElem_map] at ei
    have el := link_types_with_rel ei ec.2 hs hv1
    obtain ⟨v2, hv2⟩ := enc_sigs_total el (hn _ (List.getElem_mem hil))
    obtain ⟨o1, ho1, eo1⟩ := push_ok out (v, v2) (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rw [hv1, Std.bind_ok, hv2, Std.bind_ok, ho1, Std.bind_ok, hi1, Std.bind_ok]
    exact ih o1 i1 (by rw [eo1]; simp; omega) (by omega)

open TplC in
/-- **Completeness of the Rust `link_types_section_with`.** Let the Rust input `inp` and schema
    `s` be related to the Lean `inp'` and `s'`, and `infos` to the `templateInfo` of each
    template. If `linkTypesSection inp' s'` returns a section and `linkTypesMeas inp' s'` is at
    most `Usize.max`, then `link_types_section_with inp infos s` returns `Ok`. -/
theorem link_types_section_with_complete {inp : cedarc_kernel.tinput.TInput}
    {inp' : Cedarc.TInput} (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema}
    (hs : RSchema s s') {infos : alloc.vec.Vec cedarc_kernel.template.TemplateInfo}
    (hinf : List.Forall₂ RTemplateInfo infos.val (inp'.templates.map fun p => templateInfo p.2 s'))
    (hL : ∃ lt, linkTypesSection inp' s' = .ok lt) (hfit : linkTypesMeas inp' s' ≤ Usize.max) :
    ∃ r, cedarc_kernel.authorizer.link_types_section_with inp infos s = ok (.Ok r) := by
  have hts := hi.2.1
  have hlen := hts.length_eq
  unfold cedarc_kernel.authorizer.link_types_section_with
  dsimp only
  by_cases h0 : alloc.vec.Vec.len inp.templates = 0#usize
  · simp [h0]
  simp only [h0, ↓reduceIte]
  have hT : inp'.templates ≠ [] := by
    intro e
    apply h0
    apply (UScalar.eq_equiv _ _).mpr
    simp [alloc.vec.Vec.len, hlen, e]
  obtain ⟨lt, hlt⟩ := hL
  unfold linkTypesSection at hlt
  simp only [hT, ↓reduceIte] at hlt
  obtain ⟨y, hy, -⟩ := bind_ok_ex hlt
  have hy' : Wire.encodeLinkTypes (linkTypesEntries inp'.templates s') = .ok y := hy
  unfold linkTypesMeas at hfit
  simp only [hT, ↓reduceIte, hy'] at hfit
  have h1 := le_of_max_le_left' hfit
  have h2 := le_of_max_le_left' (le_of_max_le_right' hfit)
  have h3 := le_of_max_le_left' (le_of_max_le_right' (le_of_max_le_right' hfit))
  have h4 := le_of_max_le_left' (le_of_max_le_right' (le_of_max_le_right' (le_of_max_le_right' hfit)))
  have h5 := le_of_max_le_right' (le_of_max_le_right' (le_of_max_le_right' (le_of_max_le_right' hfit)))
  have h6 := le_of_max_le_left' h5
  have h7 := le_of_max_le_right' h5
  have htp := tpolMeas_le_foldr hts h1
  have hce : ∀ p ∈ inp'.templates, (candidateEnvs p.2 (typeCandidates s')).length ≤ Usize.max :=
    foldr_max_mem _ h4
  have hn : ∀ p ∈ inp'.templates, ∀ l ∈ linkTypes p.2 s', ∀ e ∈ l,
      (encName e).toUTF8.size ≤ Usize.max := by
    intro p hp l hl e he
    have := foldr_max_mem _ h6 p hp
    have := foldr_max_mem _ this l hl
    exact foldr_max_mem _ this e he
  obtain ⟨v, hv, -⟩ := spec_ok_exists
    (link_types_entries_with_loop_s hts hs hinf h2 h3 hce htp hn (alloc.vec.Vec.new _) 0#usize (by simp))
  have ev := link_types_entries_with_rel hts hs hinf hv
  obtain ⟨b, hb⟩ := encode_link_types_total ev hy' h7
  obtain ⟨o, ho, -⟩ := push_ok (alloc.vec.Vec.new (Std.U32 × alloc.vec.Vec Std.U8))
    (cedarc_kernel.wire.SECTION_LINK_TYPES, b) (by simp; scalar_tac)
  exact ⟨o, by
    rw [show cedarc_kernel.authorizer.link_types_entries_with inp.templates infos s = ok v from hv,
      Std.bind_ok, hb, Std.bind_ok]
    simp [ho]⟩

end CedarcProofs
