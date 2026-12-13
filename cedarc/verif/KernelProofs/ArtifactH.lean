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

import KernelProofs.WireLinks

/-!
# What `cedarc` writes

Refinement of `enc_names`, `enc_sigs`, `link_types_entries`, `link_types_entries_with`,
`link_types_section`, `link_types_section_with`, `append_sections`, `compile_artifact_h_1` and `compile_artifact_h_2`
(`kernel/src/authorizer.rs`) against `CedarcSpec/Exec/Authorizer.lean:272-289`
(`linkTypesSection`, `compileArtifactH`).

`compileArtifactH` takes the hash `H` of the links digest as a parameter. The kernel splits it
in two stages around the hash, which the glue computes (`cedarc/src/lib.rs`,
`compile_artifact_h`, SHA-256). `compile_artifact_h_rel` holds for any `H`: if the digest `d`
the glue passes to stage 2 holds the bytes of `H` of the bytes stage 1 returned, the bytes of
stage 2 are those of `compileArtifactH inp' s' kind md' H`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc

namespace KernelProofs

theorem enc_names_rel {ns : alloc.vec.Vec cedarc_kernel.types.Name} {ns' : List Name}
    (hn : List.Forall₂ RName ns.val ns') {r} (h : cedarc_kernel.authorizer.enc_names ns = ok r) :
    List.Forall₂ RStr r.val (ns'.map encName) := by
  have hlen := hn.length_eq
  generalize hL : ns'.map encName = L
  have hLl : L.length = ns'.length := by rw [← hL]; simp
  obtain ⟨ys, hys, hq⟩ := map_loop ns.val.length
    (fun j y => ∃ h : j < L.length, RStr y L[j])
    (fun o i => cedarc_kernel.authorizer.enc_names_loop ns o i) (by
      intro out i r h
      rw [cedarc_kernel.authorizer.enc_names_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        have hx := hn.get hi (by omega)
        simp only [List.get_eq_getElem] at hx
        refine Or.inl ⟨hi, _, out1, i1, ⟨by omega, ?_⟩, push_eq_ok ho, add1_eq_ok hi1, h4⟩
        subst hL
        simp only [List.getElem_map]
        exact enc_name_rel hx hv
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  simp only [alloc.vec.Vec.new] at hys
  rw [hys]
  rw [show ns.val.length = L.length by omega] at hq
  exact map_loop_forall₂ (by simpa using hq) (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; exact hy)

theorem enc_sigs_rel {sigs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Name)}
    {sigs' : List (List Name)}
    (hs : List.Forall₂ (fun (v : alloc.vec.Vec cedarc_kernel.types.Name) l => List.Forall₂ RName v.val l)
      sigs.val sigs') {r} (h : cedarc_kernel.authorizer.enc_sigs sigs = ok r) :
    List.Forall₂ (fun (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) l => List.Forall₂ RStr v.val l)
      r.val (sigs'.map (·.map encName)) := by
  have hlen := hs.length_eq
  generalize hL : sigs'.map (·.map encName) = L
  have hLl : L.length = sigs'.length := by rw [← hL]; simp
  obtain ⟨ys, hys, hq⟩ := map_loop sigs.val.length
    (fun j (y : alloc.vec.Vec (alloc.vec.Vec Std.U8)) => ∃ h : j < L.length, List.Forall₂ RStr y.val L[j])
    (fun o i => cedarc_kernel.authorizer.enc_sigs_loop sigs o i) (by
      intro out i r h
      rw [cedarc_kernel.authorizer.enc_sigs_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        have hx := hs.get hi (by omega)
        simp only [List.get_eq_getElem] at hx
        refine Or.inl ⟨hi, _, out1, i1, ⟨by omega, ?_⟩, push_eq_ok ho, add1_eq_ok hi1, h4⟩
        subst hL
        simp only [List.getElem_map]
        exact enc_names_rel hx hv
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  simp only [alloc.vec.Vec.new] at hys
  rw [hys]
  rw [show sigs.val.length = L.length by omega] at hq
  exact map_loop_forall₂ (by simpa using hq) (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; exact hy)

/-- The entries `linkTypesSection` passes to `encodeLinkTypes` (`Authorizer.lean:277-278`). -/
def linkTypesEntries (ts : List (TemplateID × Template)) (s : Schema) :
    List (List String × List (List String)) :=
  ts.map fun (_, t) => (slotIds t, (linkTypes t s).map (·.map encName))

theorem link_types_entries_with_rel
    {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (ht : RTemplates ts ts')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {infos : alloc.vec.Vec cedarc_kernel.template.TemplateInfo}
    (hinf : List.Forall₂ RTemplateInfo infos.val (ts'.map fun p => templateInfo p.2 s')) {r}
    (h : cedarc_kernel.authorizer.link_types_entries_with ts infos s = ok r) :
    List.Forall₂ RLTEntry r.val (linkTypesEntries ts' s') := by
  have hlen := ht.length_eq
  have hil : infos.val.length = ts'.length := by simpa using hinf.length_eq
  generalize hL : linkTypesEntries ts' s' = L
  have hLl : L.length = ts'.length := by rw [← hL]; simp [linkTypesEntries]
  obtain ⟨ys, hys, hq⟩ := map_loop ts.val.length
    (fun j y => ∃ h : j < L.length, RLTEntry y L[j])
    (fun o i => cedarc_kernel.authorizer.link_types_entries_with_loop ts infos s o i) (by
      intro out i r h
      rw [cedarc_kernel.authorizer.link_types_entries_with_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        dsimp only at h
        split at h
        · rename_i hj; rw [usize_lt_len] at hj
          obtain ⟨⟨x0, t⟩, hx, h1⟩ := bind_eq_ok h
          obtain ⟨_, hxe⟩ := index_eq_ok hx
          obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
          obtain ⟨ti, hti, h2⟩ := bind_eq_ok h2
          obtain ⟨_, htie⟩ := index_eq_ok hti
          obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
          obtain ⟨v2, hv2, h4⟩ := bind_eq_ok h3
          obtain ⟨out1, ho, h5⟩ := bind_eq_ok h4
          obtain ⟨i1, hi1, h6⟩ := bind_eq_ok h5
          have hx := ht.get hi (by omega)
          simp only [List.get_eq_getElem, ← hxe] at hx
          have einf := forall₂_get hinf i.val hj (by simp; omega)
          simp only [← htie, List.getElem_map] at einf
          refine Or.inl ⟨hi, _, out1, i1, ⟨by omega, ?_⟩, push_eq_ok ho, add1_eq_ok hi1, h6⟩
          subst hL
          simp only [linkTypesEntries, List.getElem_map]
          exact ⟨slot_ids_rel hx.2 hv, enc_sigs_rel (link_types_with_rel einf hx.2 hs hv1) hv2⟩
        · rename_i hj; rw [usize_lt_len] at hj
          simp only [Result.ok.injEq] at h
          exact Or.inr ⟨by omega, h.symm⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  simp only [alloc.vec.Vec.new] at hys
  rw [hys]
  rw [show ts.val.length = L.length by omega] at hq
  exact map_loop_forall₂ (by simpa using hq) (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; exact hy)

theorem link_types_entries_rel
    {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (ht : RTemplates ts ts')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.authorizer.link_types_entries ts s = ok r) :
    List.Forall₂ RLTEntry r.val (linkTypesEntries ts' s') := by
  unfold cedarc_kernel.authorizer.link_types_entries at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  exact link_types_entries_with_rel ht hs (template_infos_rel ht hs hv) h1

/-- `link_types_section_with` on the `templateInfo` of each template is `linkTypesSection`. -/
theorem link_types_section_with_rel {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput}
    (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {infos : alloc.vec.Vec cedarc_kernel.template.TemplateInfo}
    (hinf : List.Forall₂ RTemplateInfo infos.val (inp'.templates.map fun p => templateInfo p.2 s'))
    {r} (h : cedarc_kernel.authorizer.link_types_section_with inp infos s = ok (.Ok r)) :
    ∃ lt, linkTypesSection inp' s' = .ok lt ∧ List.Forall₂ RSection r.val lt := by
  have ht := hi.2.1
  have hlen := ht.length_eq
  unfold cedarc_kernel.authorizer.link_types_section_with at h
  dsimp only at h
  unfold linkTypesSection
  split at h
  · rename_i h0
    have := congrArg (·.val) h0
    simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq] at this
    have hT : inp'.templates = [] := by
      simp at this
      rw [this] at hlen
      exact List.eq_nil_of_length_eq_zero hlen.symm
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
    simp only [hT, ↓reduceIte]
    exact ⟨[], rfl, by simp [alloc.vec.Vec.new]⟩
  · rename_i h0
    have hT : inp'.templates ≠ [] := by
      intro e
      rw [e] at hlen
      apply h0
      apply (UScalar.eq_equiv _ _).mpr
      simp [alloc.vec.Vec.len, hlen]
    simp only [hT, ↓reduceIte]
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    wok h1 bytes hbytes
    obtain ⟨out, ho, h2⟩ := bind_eq_ok h1
    have := okOk_inj h2; subst this
    obtain ⟨y, hy, e⟩ := encode_link_types_wrel (link_types_entries_with_rel ht hs hinf hv) hbytes
    have hy' : Wire.encodeLinkTypes (inp'.templates.map fun (_, t) =>
        (slotIds t, (linkTypes t s').map (·.map encName))) = .ok y := hy
    simp only [Bind.bind, hy', Except.bind]
    refine ⟨_, rfl, ?_⟩
    rw [push_eq_ok ho]
    simp only [alloc.vec.Vec.new]
    exact List.Forall₂.cons ⟨by simp [cedarc_kernel.wire.SECTION_LINK_TYPES, Wire.sectionLinkTypes],
      e⟩ List.Forall₂.nil

/-- `link_types_section` is `linkTypesSection` (`Authorizer.lean:272`). -/
theorem link_types_section_rel {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput}
    (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {r} (h : cedarc_kernel.authorizer.link_types_section inp s = ok (.Ok r)) :
    ∃ lt, linkTypesSection inp' s' = .ok lt ∧ List.Forall₂ RSection r.val lt := by
  unfold cedarc_kernel.authorizer.link_types_section at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  exact link_types_section_with_rel hi hs (template_infos_rel hi.2.1 hs hv) h1

theorem append_sections_ok {ss xs : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)} {r}
    (h : cedarc_kernel.authorizer.append_sections ss xs = ok r) : r.val = ss.val ++ xs.val := by
  have := push_loop xs.val (fun x => [x])
    (fun o i => cedarc_kernel.authorizer.append_sections_loop xs o i) (by
      intro out i r h
      rw [cedarc_kernel.authorizer.append_sections_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨⟨x1, v⟩, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, hxe⟩ := index_eq_ok hx
        obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        rw [clone_bytes_ok _ _ hv1] at ho
        refine Or.inl ⟨hi, out1, i1, ?_, add1_eq_ok hi1, h4⟩
        rw [push_eq_ok ho, hxe]
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ ss 0#usize r rfl h
  rw [flatMap_one_map] at this
  simpa using this

/-- What `cedarc` writes, for any hash `H` of the links digest: if stage 1
    (`compile_artifact_h_1`) returns the set `cps`, the metadata `md2` and the digest input
    `di`, the digest `d` holds the bytes of `H` of the bytes of `di`, and stage 2
    (`compile_artifact_h_2`) writes `r`, then `compileArtifactH` (`Authorizer.lean:283`)
    returns the bytes of `r`. -/
theorem compile_artifact_h_rel {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput}
    (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray)
    {cps : cedarc_kernel.bytecode.PCompiledPolicySet} {md2 : cedarc_kernel.bytecode.Metadata}
    {di d r : alloc.vec.Vec Std.U8}
    (h1 : cedarc_kernel.authorizer.compile_artifact_h_1 inp s kind md = ok (.Ok (cps, md2, di)))
    (hd : ∀ y, RBytes di y → RBytes d (H y))
    (h2 : cedarc_kernel.authorizer.compile_artifact_h_2 cps md2 d = ok (.Ok r)) :
    WRel r (compileArtifactH inp' s' (absProgKind kind) md' H) := by
  unfold cedarc_kernel.authorizer.compile_artifact_h_1 at h1
  obtain ⟨g0, hg0, h1⟩ := bind_eq_ok h1
  cases g0 with
  | Err _ => simp at h1
  | Ok c =>
  obtain ⟨c, infos⟩ := c
  dsimp only at h1
  obtain ⟨g1, hg1, h1⟩ := bind_eq_ok h1
  cases g1 with
  | Err _ => simp at h1
  | Ok lt =>
  dsimp only at h1
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h1
  obtain ⟨q, hq, hc, einf⟩ := compile_set_t_i_rel hi hs kind .Dispatch hg0
  change RPCompiledPolicySet c q at hc
  obtain ⟨lt', hlt', elt⟩ := link_types_section_with_rel hi hs einf hg1
  have hmd2 : RMetadata { md with sections := v } { md' with sections := md'.sections ++ lt' } := by
    refine ⟨hmd.1, hmd.2.1, hmd.2.2.1, ?_⟩
    dsimp only
    rw [append_sections_ok hv]
    exact List.rel_append hmd.2.2.2 elt
  have ht := hc.2.2.2.1
  unfold compileArtifactH
  simp only [absMode] at hq
  simp only [Bind.bind, Except.bind, hq, hlt']
  unfold cedarc_kernel.authorizer.compile_artifact_h_2 at h2
  dsimp only at h2
  split at h1
  · rename_i h0
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    have := congrArg (·.val) h0
    simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq] at this
    have hT : q.templates = [] := by
      have hl := ht.length_eq
      simp at this
      rw [this] at hl
      exact List.eq_nil_of_length_eq_zero hl.symm
    simp only [hT, List.isEmpty_nil, ↓reduceIte]
    have hne : ¬ (alloc.vec.Vec.len c.templates != 0#usize) = true := by simp [h0]
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h2
    obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h2
    simp only [Result.ok.injEq] at hv1; subst hv1
    obtain ⟨g3, hb, h2⟩ := bind_eq_ok h2
    cases g3 with
    | Err _ => simp at h2
    | Ok b =>
    have := okOk_inj h2; subst this
    exact encode_policy_set_t_rel hmd2 hc hb
  · rename_i h0
    obtain ⟨g2, hdi0, h1⟩ := bind_eq_ok h1
    cases g2 with
    | Err _ => simp at h1
    | Ok di0 =>
    dsimp only at h1
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    have hT : q.templates.isEmpty = false := by
      cases hT : q.templates with
      | nil =>
        rw [hT] at ht
        have := List.forall₂_nil_right_iff.mp ht
        exact absurd ((UScalar.eq_equiv _ _).mpr (by simp [alloc.vec.Vec.len, this])) h0
      | cons _ _ => rfl
    simp only [hT, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨y, hy, e⟩ := links_digest_input_rel hc hdi0
    rw [hy]
    have hne : (alloc.vec.Vec.len c.templates != 0#usize) = true := by
      simpa using h0
    simp only [hne, ↓reduceIte] at h2
    obtain ⟨d1, hd1, h2⟩ := bind_eq_ok h2
    rw [clone_bytes_ok _ _ hd1] at h2
    obtain ⟨g3, hb, h2⟩ := bind_eq_ok h2
    cases g3 with
    | Err _ => simp at h2
    | Ok b =>
    have := okOk_inj h2; subst this
    obtain ⟨hk, hp, hps, ht', hl, hf, -⟩ := hc
    exact encode_policy_set_t_rel (cps := { c with links_digest := d })
      (cps' := { q with linksDigest := H y }) hmd2
      ⟨hk, hp, hps, ht', hl, hf, hd y e⟩ hb

end KernelProofs
