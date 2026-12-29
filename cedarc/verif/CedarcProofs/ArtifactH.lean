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

import CedarcProofs.WireLinks
import CedarcProofs.Limits

/-!
# Outputs of `cedarc`

Refinement of `enc_names`, `enc_sigs`, `link_types_entries_with`, `link_types_section_with`,
`sections_increasing`, `has_link_types_section`, `insert_sections`,
`compile_policy_set_encoded_h_1` and `compile_policy_set_encoded_h_2` (`kernel/src/authorizer.rs`)
against `CedarcSpec/Exec/Authorizer.lean` (`linkTypesSection`, `sectionsIncreasing`,
`withLinkTypes`, `compilePolicySetEncodedH`).

`compilePolicySetEncodedH` takes the hash `H` of the links digest as a parameter. The kernel splits
it in two stages around the hash, which the glue computes (`cedarc/src/lib.rs`,
`compile_policy_set_encoded_h`, SHA-256). `compile_policy_set_encoded_h_rel` holds for any `H`: if
the digest `d` the glue passes to stage 2 holds the bytes of `H` of the bytes stage 1 returned, the
bytes of stage 2 are those of `compilePolicySetEncodedH inp' s' kind md' H`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc

namespace CedarcProofs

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

/-- The entries `linkTypesSection` passes to `encodeLinkTypes` (`Authorizer.lean`). -/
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

/-! ### The sections of the metadata -/

theorem rsection_id {p : Std.U32 × alloc.vec.Vec Std.U8} {q : UInt32 × ByteArray}
    (h : RSection p q) : p.1.val = q.1.toNat := by
  have := congrArg BitVec.toNat h.1
  simpa using this

theorem sectionsIncreasingFrom_cons (last : Nat) (p : UInt32 × ByteArray)
    (ss : List (UInt32 × ByteArray)) :
    sectionsIncreasingFrom last (p :: ss) =
      (decide (last < p.1.toNat) && sectionsIncreasingFrom p.1.toNat ss) := by
  obtain ⟨_, _⟩ := p; rfl

/-- `sections_increasing ss` returns `sectionsIncreasing` of the sections related to `ss`. -/
theorem sections_increasing_ok {ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)}
    {ss' : List (UInt32 × ByteArray)} (hs : List.Forall₂ RSection ss.val ss') {b : Bool}
    (h : cedarc_kernel.authorizer.sections_increasing ss = ok b) : b = sectionsIncreasing ss' := by
  have hlen := hs.length_eq
  have key : ∀ n (i : Usize) (last : Std.U32) b, ss.val.length - i.val = n →
      cedarc_kernel.authorizer.sections_increasing_loop ss last i = ok b →
      b = sectionsIncreasingFrom last.val (ss'.drop i.val) := by
    intro n
    induction n with
    | zero =>
      intro i last b hn h
      rw [cedarc_kernel.authorizer.sections_increasing_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi; omega
      · simp only [Result.ok.injEq] at h
        subst h
        rw [List.drop_eq_nil_of_le (by omega)]; rfl
    | succ n ih =>
      intro i last b hn h
      rw [cedarc_kernel.authorizer.sections_increasing_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨⟨x1, v⟩, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, hxe⟩ := index_eq_ok hx
        have hr := hs.get hi (by omega)
        simp only [List.get_eq_getElem] at hr
        have hid := rsection_id hr
        rw [← hxe] at hid
        dsimp only at hid
        rw [List.drop_eq_getElem_cons (by omega), sectionsIncreasingFrom_cons]
        change (if x1 ≤ last then _ else _) = _ at h1
        split at h1
        · rename_i hle
          simp only [Result.ok.injEq] at h1; subst h1
          rw [UScalar.le_equiv] at hle
          have : ¬ last.val < (ss'[i.val]'(by omega)).1.toNat := by omega
          simp [this]
        · rename_i hle
          rw [UScalar.le_equiv] at hle
          obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
          have e1 := add1_eq_ok hi1
          rw [ih i1 x1 b (by omega) h2, e1, hid]
          have : last.val < (ss'[i.val]'(by omega)).1.toNat := by omega
          simp [this]
      · rename_i hi; rw [usize_lt_len] at hi; omega
  unfold cedarc_kernel.authorizer.sections_increasing at h
  exact key _ 0#usize 0#u32 b rfl h

/-- `has_link_types_section ss` returns whether a section related to `ss` has the id of the
    link types section. -/
theorem has_link_types_section_ok {ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)}
    {ss' : List (UInt32 × ByteArray)} (hs : List.Forall₂ RSection ss.val ss') {b : Bool}
    (h : cedarc_kernel.authorizer.has_link_types_section ss = ok b) :
    b = ss'.any (·.1 == Wire.sectionLinkTypes) := by
  have hlen := hs.length_eq
  have hS : cedarc_kernel.wire.SECTION_LINK_TYPES.val = 2 := by
    simp [cedarc_kernel.wire.SECTION_LINK_TYPES]
  have key : ∀ n (i : Usize) b, ss.val.length - i.val = n →
      cedarc_kernel.authorizer.has_link_types_section_loop ss i = ok b →
      b = (ss'.drop i.val).any (·.1 == Wire.sectionLinkTypes) := by
    intro n
    induction n with
    | zero =>
      intro i b hn h
      rw [cedarc_kernel.authorizer.has_link_types_section_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi; omega
      · simp only [Result.ok.injEq] at h
        subst h
        rw [List.drop_eq_nil_of_le (by omega)]; rfl
    | succ n ih =>
      intro i b hn h
      rw [cedarc_kernel.authorizer.has_link_types_section_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨⟨x1, v⟩, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, hxe⟩ := index_eq_ok hx
        have hr := hs.get hi (by omega)
        simp only [List.get_eq_getElem] at hr
        have hid := rsection_id hr
        rw [← hxe] at hid
        dsimp only at hid
        rw [List.drop_eq_getElem_cons (by omega), List.any_cons]
        have e2 : ((ss'[i.val]'(by omega)).1 == Wire.sectionLinkTypes) =
            decide (x1.val = 2) := by
          rw [hid, Bool.eq_iff_iff]
          simp only [beq_iff_eq, decide_eq_true_eq, Wire.sectionLinkTypes]
          exact ⟨fun h => by rw [h]; rfl, fun h => UInt32.toNat_inj.1 h⟩
        rw [e2]
        change (if x1 = cedarc_kernel.wire.SECTION_LINK_TYPES then _ else _) = _ at h1
        split at h1
        · rename_i he
          simp only [Result.ok.injEq] at h1; subst h1
          have : x1.val = 2 := by rw [he, hS]
          simp [this]
        · rename_i he
          obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
          have e1 := add1_eq_ok hi1
          rw [ih i1 b (by omega) h2, e1]
          have : ¬ x1.val = 2 := by
            intro h0; apply he
            exact (UScalar.eq_equiv _ _).mpr (by rw [h0, hS])
          simp [this]
      · rename_i hi; rw [usize_lt_len] at hi; omega
  unfold cedarc_kernel.authorizer.has_link_types_section at h
  exact key _ 0#usize b rfl h

theorem forall₂_takeWhile {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, R a b → p a = q b) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
      List.Forall₂ R (l.takeWhile p) (l'.takeWhile q)
  | [], [], .nil => .nil
  | a :: l, b :: l', .cons hab h => by
    simp only [List.takeWhile_cons, hpq a b hab]
    split
    · exact .cons hab (forall₂_takeWhile hpq h)
    · exact .nil

theorem forall₂_dropWhile {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, R a b → p a = q b) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
      List.Forall₂ R (l.dropWhile p) (l'.dropWhile q)
  | [], [], .nil => .nil
  | a :: l, b :: l', .cons hab h => by
    simp only [List.dropWhile_cons, hpq a b hab]
    split
    · exact forall₂_dropWhile hpq h
    · exact .cons hab h

theorem drop_takeWhile_length {α : Type} (p : α → Bool) :
    ∀ l : List α, l.drop (l.takeWhile p).length = l.dropWhile p
  | [] => rfl
  | a :: l => by
    simp only [List.takeWhile_cons, List.dropWhile_cons]
    split
    · simp [drop_takeWhile_length p l]
    · rfl

/-- The prefix test of `insert_sections`: the id is below `SECTION_LINK_TYPES`. -/
abbrev belowLinkTypes (x : Std.U32 × alloc.vec.Vec Std.U8) : Bool :=
  decide (x.1 < cedarc_kernel.wire.SECTION_LINK_TYPES)

/-- The first loop of `insert_sections` copies the longest prefix of `ss` from `i` whose ids are
    below `SECTION_LINK_TYPES` and returns the index after it. -/
theorem insert_sections_loop0_val (ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)) :
    ∀ n out (i : Usize) o (j : Usize), ss.val.length - i.val = n →
      cedarc_kernel.authorizer.insert_sections_loop0 ss out i = ok (o, j) →
      o.val = out.val ++ (ss.val.drop i.val).takeWhile belowLinkTypes ∧
        j.val = i.val + ((ss.val.drop i.val).takeWhile belowLinkTypes).length := by
  intro n
  induction n with
  | zero =>
    intro out i o j hn h
    rw [cedarc_kernel.authorizer.insert_sections_loop0.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ n ih =>
    intro out i o j hn h
    rw [cedarc_kernel.authorizer.insert_sections_loop0.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨⟨x1, v⟩, hx, h1⟩ := bind_eq_ok h
      obtain ⟨_, hxe⟩ := index_eq_ok hx
      rw [List.drop_eq_getElem_cons hi, List.takeWhile_cons, ← hxe]
      change (if x1 < cedarc_kernel.wire.SECTION_LINK_TYPES then _ else _) = _ at h1
      split at h1
      · rename_i hlt
        have hP : belowLinkTypes (x1, v) = true := by simpa using hlt
        rw [hP]
        obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        rw [clone_bytes_ok _ _ hv1] at ho
        have e1 := add1_eq_ok hi1
        obtain ⟨ih1, ih2⟩ := ih out1 i1 o j (by omega) h4
        rw [e1] at ih1 ih2
        refine ⟨?_, ?_⟩
        · rw [ih1, push_eq_ok ho]; simp
        · rw [ih2]; simp; omega
      · rename_i hlt
        have hP : belowLinkTypes (x1, v) = false := by simpa using hlt
        rw [hP]
        simp only [Result.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simp
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [List.drop_eq_nil_of_le (by omega)]; simp

/-- A loop that copies the sections of `a` from `i` to the end of `out`. -/
theorem copy_sections_loop_val (a : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8))
    (L : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8) → Usize →
      Std.Result (alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)))
    (hL : ∀ out i, L out i = (do
      let i1 := alloc.vec.Vec.len a
      if i < i1 then do
        let (i2, v) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
          (alloc.vec.Vec Std.U8))) a i
        let v1 ← cedarc_kernel.clone.clone_bytes v
        let out1 ← alloc.vec.Vec.push out (i2, v1)
        let i3 ← i + 1#usize
        L out1 i3
      else ok out)) :
    ∀ out (i : Usize) r, L out i = ok r → r.val = out.val ++ a.val.drop i.val := by
  intro out i r h
  have := push_loop a.val (fun x => [x]) L (by
    intro out i r h
    rw [hL] at h
    dsimp only at h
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
      exact Or.inr ⟨by omega, h.symm⟩) _ out i r rfl h
  rw [flatMap_one_map] at this
  simpa using this

theorem insert_sections_val {ss xs : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)} {r}
    (h : cedarc_kernel.authorizer.insert_sections ss xs = ok r) :
    r.val = ss.val.takeWhile belowLinkTypes ++ xs.val ++ ss.val.dropWhile belowLinkTypes := by
  unfold cedarc_kernel.authorizer.insert_sections at h
  obtain ⟨⟨o0, j⟩, h0, h1⟩ := bind_eq_ok h
  obtain ⟨o1, h1', h2⟩ := bind_eq_ok h1
  obtain ⟨e0, ej⟩ := insert_sections_loop0_val ss _ _ 0#usize o0 j rfl h0
  have e1 := copy_sections_loop_val xs (cedarc_kernel.authorizer.insert_sections_loop1 xs)
    (fun out i => by rw [cedarc_kernel.authorizer.insert_sections_loop1.eq_1]) o0 0#usize o1 h1'
  have e2 := copy_sections_loop_val ss (cedarc_kernel.authorizer.insert_sections_loop2 ss)
    (fun out i => by rw [cedarc_kernel.authorizer.insert_sections_loop2.eq_1]) o1 j r h2
  rw [e2, e1, e0, ej]
  show [] ++ List.takeWhile belowLinkTypes (List.drop 0 ss.val) ++ List.drop 0 xs.val ++
    List.drop (0 + (List.takeWhile belowLinkTypes (List.drop 0 ss.val)).length) ss.val = _
  simp only [List.drop_zero, List.nil_append, Nat.zero_add, drop_takeWhile_length]

/-- `insert_sections ss xs` returns the sections related to `withLinkTypes ss' xs'`, for sections
    `ss'` related to `ss` and `xs'` related to `xs`. -/
theorem insert_sections_ok {ss xs : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)}
    {ss' xs' : List (UInt32 × ByteArray)} (hs : List.Forall₂ RSection ss.val ss')
    (hx : List.Forall₂ RSection xs.val xs') {r}
    (h : cedarc_kernel.authorizer.insert_sections ss xs = ok r) :
    List.Forall₂ RSection r.val (withLinkTypes ss' xs') := by
  have hpq : ∀ a b, RSection a b → belowLinkTypes a = decide (b.1 < Wire.sectionLinkTypes) := by
    intro a b hab
    have hid := rsection_id hab
    simp only [belowLinkTypes, decide_eq_decide, UScalar.lt_equiv, cedarc_kernel.wire.SECTION_LINK_TYPES,
      Wire.sectionLinkTypes, UInt32.lt_iff_toNat_lt, hid]
    rfl
  rw [insert_sections_val h]
  unfold withLinkTypes
  exact List.rel_append (List.rel_append (forall₂_takeWhile hpq hs) hx) (forall₂_dropWhile hpq hs)

/-- The output of `cedarc`, for any hash `H` of the links digest: if stage 1
    (`compile_policy_set_encoded_h_1`) returns the set `cps`, the metadata `md2` and the digest
    input `di`, the digest `d` holds the bytes of `H` of the bytes of `di`, and stage 2
    (`compile_policy_set_encoded_h_2`) writes `r`, then `compilePolicySetEncodedH`
    (`Authorizer.lean`) returns the bytes of `r`. -/
theorem compile_policy_set_encoded_h_rel {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput}
    (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray)
    {cps : cedarc_kernel.bytecode.PCompiledPolicySet} {md2 : cedarc_kernel.bytecode.Metadata}
    {di d r : alloc.vec.Vec Std.U8}
    (h1 : cedarc_kernel.authorizer.compile_policy_set_encoded_h_1 inp s kind md = ok (.Ok (cps, md2, di)))
    (hd : ∀ y, RBytes di y → RBytes d (H y))
    (h2 : cedarc_kernel.authorizer.compile_policy_set_encoded_h_2 cps md2 d = ok (.Ok r)) :
    WRel r (compilePolicySetEncodedH inp' s' (absProgKind kind) md' H) := by
  unfold cedarc_kernel.authorizer.compile_policy_set_encoded_h_1 at h1
  obtain ⟨ni, hni, h1⟩ := bind_eq_ok h1
  have eni := input_size_gt_iff hi hs hni
  by_cases gi : ni > cedarc_kernel.limits.INPUT_SIZE_MAX
  · simp [gi] at h1
  simp only [gi, ↓reduceIte] at h1
  obtain ⟨ne, hne, h1⟩ := bind_eq_ok h1
  have ene := env_count_gt_iff hs hne
  by_cases ge : ne > cedarc_kernel.limits.ENVIRONMENTS_MAX
  · simp [ge] at h1
  simp only [ge, ↓reduceIte] at h1
  have gi' : ¬ Cedarc.Limits.inputSize inp' s' > Cedarc.Limits.inputSizeMax := fun h => gi (eni.2 h)
  have ge' : ¬ Cedarc.Limits.environmentCount s' > Cedarc.Limits.environmentsMax :=
    fun h => ge (ene.2 h)
  obtain ⟨bi, hbi, h1⟩ := bind_eq_ok h1
  have ebi := sections_increasing_ok hmd.2.2.2 hbi
  cases bi with
  | false => simp at h1
  | true =>
  simp only [↓reduceIte] at h1
  obtain ⟨bl, hbl, h1⟩ := bind_eq_ok h1
  have ebl := has_link_types_section_ok hmd.2.2.2 hbl
  cases bl with
  | true => simp at h1
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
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
  have hmd2 : RMetadata { md with sections := v }
      { md' with sections := withLinkTypes md'.sections lt' } :=
    ⟨hmd.1, hmd.2.1, hmd.2.2.1, insert_sections_ok hmd.2.2.2 elt hv⟩
  have ht := hc.2.2.2.1
  unfold compilePolicySetEncodedH
  simp only [gi', ge', ← ebi, ← ebl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [absMode] at hq
  simp only [Bind.bind, Except.bind, hq, hlt']
  unfold cedarc_kernel.authorizer.compile_policy_set_encoded_h_2 at h2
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

end CedarcProofs
