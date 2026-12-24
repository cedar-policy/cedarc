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

import CedarzProofs.Reduce
import CedarxProofs.SchemaCheck
import CedarxProofs.SchemaDecode
import CedarzSpec.Thm.Schema

/-!
# The partial store and its reads

`PStoreR` relates the kernel's partial store (`input.PStore`, an entity vector and an index over
the hashes of their keys) to the Lean one (`Cedarz.PStore`, a map from UIDs): each Rust entity
is the Lean entity of the UID whose key bytes it has, its values are ids that decode to the Lean
terms, and the index has every entity in the bucket of its key's hash. The keys are distinct,
as `add_entity` builds them from a map.

`find_spec` says that `find` on the key bytes of `u` finds the entity of `u`, for every index
that meets `IndexSpec`. The reads (`exists_t`, `has_attr_t`, `attr_t`, `has_tag_t`, `tag_t`,
`in_t`) build the Lean terms of `existsT`, `hasAttrT`, `attrT`, `hasTagT`, `tagT`, `inT`, and
`in_k` is `(inT u v).asBool?`.

The store's schema tables are related by `KSR` (`CedarxProofs.SchemaCheck`), what
`decode_schema_correct` gives on the bytes `cedarc --schema` writes; `attr_by`, `tag_by` and
`anc_by` compute `attrBy`, `tagBy` and `ancBy` on them.
-/

open Aeneas Aeneas.Std Result
open cedarz_kernel cedarx_kernel
open Cedar.Spec Cedar.Data
open Cedarz (Term)
open Cedarx Cedarx.Packed
open CedarxProofs

namespace CedarzProofs

variable {I : Type} {inst : index.Index I} {view : I → Std.U64 → List Std.U32}

theorem ok_inj' {α : Type} {a b : α} (h : (ok a : Std.Result α) = ok b) : a = b := by
  simpa using h

/-! ### `copy_bytes` -/

theorem copy_bytes_ok {s : alloc.vec.Vec Std.U8} {o n : Std.Usize} {r : alloc.vec.Vec Std.U8}
    (hn : o.val + n.val ≤ s.val.length) (h : input.copy_bytes s o n = ok r) :
    r.val = (s.val.drop o.val).take n.val := by
  have hmax : s.val.length ≤ Usize.max := s.property
  unfold input.copy_bytes at h
  have := SchemaCheck.ok_spec (DecodeInstr.push_bytes_spec _ s o n hn (by simp; omega)) h
  simpa [alloc.vec.Vec.new] using this

/-! ### The store relation -/

/-- What an entity says of its existence: `EX_NO`, `EX_YES`, or unknown. -/
def ExR : Std.U8 → Option Bool → Prop
  | x, some false => x = input.EX_NO
  | x, some true => x = input.EX_YES
  | x, none => x ≠ input.EX_NO ∧ x ≠ input.EX_YES

/-- The key bytes of a UID. -/
def KeyR (bs : alloc.vec.Vec Std.U8) (u : EntityUID) : Prop :=
  bs.val.map toU8 = uidKeyBytes (encName u.ty) u.eid ∧ (utf8 (encName u.ty)).length < 2^32

/-- A Rust entity is the Lean entity `e` of the UID `u`; its values decode in `nodes`. -/
structure EntR (M : CedarxProofs.Mem) (nodes : List term.Node) (p : input.PEntity) (u : EntityUID)
    (e : Cedarz.PEntity) : Prop where
  key : KeyR p.key u
  ex : ExR p.exists e.exists?
  attrs : FieldsR (TR M nodes) p.attrs.val e.attrs
  attrsOpen : p.attrs_open = e.attrsOpen
  tags : FieldsR (TR M nodes) p.tags.val e.tags
  tagsOpen : p.tags_open = e.tagsOpen
  anc : List.Forall₂ KeyR p.ancestors.val e.ancestors
  ancOpen : p.anc_open = e.ancOpen

/-- The schema tables of a kernel store and of the Lean one. -/
def SchemaR : Option cedarx_kernel.schema.KSchema → Option Cedarc.Schema.CompiledSchema → Prop
  | none, none => True
  | some ks, some cs => SchemaCheck.KSR ks cs
  | _, _ => False

/-- The Rust partial store `st` is the Lean one `S`, with the index `view`. -/
structure PStoreR (view : I → Std.U64 → List Std.U32) (M : CedarxProofs.Mem)
    (nodes : List term.Node) (st : input.PStore I) (S : Cedarz.PStore) : Prop where
  isOpen : st.is_open = S.isOpen
  schema : SchemaR st.schema S.schema
  hashed : ∀ j (hj : j < st.ents.val.length) h, input.key_hash (st.ents.val[j]).key = ok h →
    ∃ c : Std.U32, c.val = j ∧ c ∈ view st.idx h
  distinct : ∀ i j (hi : i < st.ents.val.length) (hj : j < st.ents.val.length),
    (st.ents.val[i]).key = (st.ents.val[j]).key → i = j
  rust : ∀ j (hj : j < st.ents.val.length), ∃ u e, S.ents.find? u = some e ∧
    EntR M nodes st.ents.val[j] u e
  lean : ∀ u e, S.ents.find? u = some e → ∃ j, ∃ hj : j < st.ents.val.length,
    (st.ents.val[j]).key.val.map toU8 = uidKeyBytes (encName u.ty) u.eid

theorem EntR.mono {M M' : CedarxProofs.Mem} {nodes nodes' : List term.Node} {p : input.PEntity}
    {u : EntityUID} {e : Cedarz.PEntity} (hT : ∀ i t, TR M nodes i t → TR M' nodes' i t)
    (h : EntR M nodes p u e) : EntR M' nodes' p u e :=
  { h with
    attrs := h.attrs.imp fun _ _ hf => ⟨hf.1, hT _ _ hf.2⟩
    tags := h.tags.imp fun _ _ hf => ⟨hf.1, hT _ _ hf.2⟩ }

theorem PStoreR.mono {M M' : CedarxProofs.Mem} {nodes nodes' : List term.Node}
    {st : input.PStore I} {S : Cedarz.PStore} (hT : ∀ i t, TR M nodes i t → TR M' nodes' i t)
    (h : PStoreR view M nodes st S) : PStoreR view M' nodes' st S :=
  { h with
    rust := fun j hj => by
      obtain ⟨u, e, h1, h2⟩ := h.rust j hj
      exact ⟨u, e, h1, h2.mono hT⟩ }

theorem vec_eq_of_val {a b : alloc.vec.Vec Std.U8} (h : a.val = b.val) : a = b := alloc.vec.Vec.ext _ _ h

/-- Key bytes determine the UID. -/
theorem KeyR.det {bs : alloc.vec.Vec Std.U8} {u v : EntityUID} (hu : KeyR bs u) (hv : KeyR bs v) :
    u = v := by
  obtain ⟨e1, e2⟩ := uidKeyBytes_inj hu.2 hv.2 (hu.1.symm.trans hv.1)
  have := Cedarx.Packed.encName_inj e1
  cases u; cases v; simp_all

/-- Two key vectors of the same UID are equal. -/
theorem KeyR.eq {a b : alloc.vec.Vec Std.U8} {u : EntityUID} (ha : KeyR a u) (hb : KeyR b u) :
    a = b :=
  vec_eq_of_val (map_toU8_inj (ha.1.trans hb.1.symm))

/-! ### What the schema tables say of a type -/

section Schema
open CedarxProofs.SchemaCheck (KSR EntryR FieldR NodeR NodesR SpR find?_of_first find?_none_of
  find_entry_loop_ok key_starts_uid key_starts_eq key_is_eq)

/-- The whole of a key, as the range `0..len` the schema searches read. -/
theorem KeyR.vbytes {k : alloc.vec.Vec Std.U8} {u : EntityUID} (hk : KeyR k u) :
    CedarxProofs.vbytes k (0#usize).val (alloc.vec.Vec.len k).val = Index.ukb u := by
  simp only [CedarxProofs.vbytes, UScalar.ofNatCore_val_eq, List.drop_zero, alloc.vec.Vec.len_val,
    alloc.vec.Vec.length]
  rw [List.take_of_length_le (le_refl _)]
  exact hk.1

theorem ok_true_iff {m : Std.Result Bool} {b : Bool} (hb : m = ok b) : m = ok true ↔ b = true := by
  subst hb; simp

/-- `key_is` with the key of a field decides that the field is named `an`. -/
theorem key_is_field {bf a : alloc.vec.Vec Std.U8} {f : cedarx_kernel.schema.SField}
    {g : Attr × Bool × Nat} (hr : FieldR bf f g) {an : String} (ha : BytesR a an) {b : Bool}
    (h : cedarx_kernel.schema.key_is a 0#usize (alloc.vec.Vec.len a) bf f.key = ok b) :
    b = true ↔ g.1 = an := by
  obtain ⟨b', hb', hP⟩ := key_is_eq a 0#usize (alloc.vec.Vec.len a) bf f.key
  rw [h] at hb'; simp only [ok.injEq] at hb'; subst hb'
  have hall : CedarxProofs.vbytes a 0 a.length = utf8 an := by
    rw [← ha]; simp [CedarxProofs.vbytes, alloc.vec.Vec.length]
  simp only [UScalar.ofNatCore_val_eq, alloc.vec.Vec.len_val, Nat.zero_add] at hP
  rw [hP, hall, hr.1.2]
  constructor
  · rintro ⟨-, -, -, e⟩; exact (utf8_inj e).symm
  · intro e; subst e
    refine ⟨?_, le_refl _, hr.1.1, rfl⟩
    rw [hr.1.len, ← ha]; simp [alloc.vec.Vec.length]

theorem find_sfield_loop_ok {fs : alloc.vec.Vec cedarx_kernel.schema.SField}
    {bf a : alloc.vec.Vec Std.U8} (i : Std.Usize) {r : Option Std.Usize}
    (h : input.find_sfield_loop fs bf a i = ok r) :
    let P := fun f : cedarx_kernel.schema.SField =>
      cedarx_kernel.schema.key_is a 0#usize (alloc.vec.Vec.len a) bf f.key = ok true
    (∀ y, r = some y → i.val ≤ y.val ∧ ∃ (hy : y.val < fs.val.length), P fs.val[y.val] ∧
      ∀ z (hz : z < y.val), i.val ≤ z → ¬ P fs.val[z]) ∧
    (r = none → ∀ z (hz : z < fs.val.length), i.val ≤ z → ¬ P fs.val[z]) := by
  intro P
  unfold input.find_sfield_loop at h
  dsimp only at h
  split at h
  · rename_i hlt
    have hlt' : i.val < fs.val.length := by simpa [UScalar.lt_equiv] using hlt
    rw [index_ok _ _ hlt', bind_ok] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    have hP : P fs.val[i.val] ↔ b = true := ok_true_iff hb
    split at h
    · rename_i hbt
      simp only [ok.injEq] at h; subst h
      refine ⟨fun y hy => ?_, fun hn => by simp at hn⟩
      simp only [Option.some.injEq] at hy; subst hy
      exact ⟨le_refl _, hlt', hP.mpr hbt, fun z hz h1 => by omega⟩
    · rename_i hbf
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
      have e1 : i1.val = i.val + 1 := by have := add_ok hi1; simpa using this
      obtain ⟨ih1, ih2⟩ := find_sfield_loop_ok i1 h
      have hne : ¬ P fs.val[i.val] := fun e => hbf (hP.mp e)
      refine ⟨fun y hy => ?_, fun hn z hz h1 => ?_⟩
      · obtain ⟨h1, hy, hk, hbef⟩ := ih1 y hy
        refine ⟨by omega, hy, hk, fun z hz hz1 => ?_⟩
        rcases Nat.eq_or_lt_of_le hz1 with q | q
        · subst q; exact hne
        · exact hbef z hz (by omega)
      · rcases Nat.eq_or_lt_of_le h1 with q | q
        · subst q; exact hne
        · exact ih2 hn z hz (by omega)
  · rename_i hge
    simp only [ok.injEq] at h; subst h
    refine ⟨fun y hy => by simp at hy, fun _ z hz h1 => ?_⟩
    have : ¬ i.val < fs.val.length := by simpa [UScalar.lt_equiv] using hge
    omega
termination_by fs.val.length - i.val
decreasing_by
  have := add_ok ‹i + 1#usize = Result.ok _›
  simp at this; scalar_tac

/-- `find_sfield` on the fields of a record node is `find?` on the Lean fields. -/
theorem find_sfield_spec {bf : alloc.vec.Vec Std.U8} {fs : alloc.vec.Vec cedarx_kernel.schema.SField}
    {gs : List (Attr × Bool × Nat)} (hfs : List.Forall₂ (FieldR bf) fs.val gs)
    {a : alloc.vec.Vec Std.U8} {an : String} (ha : BytesR a an) {r : Option Std.Usize}
    (h : input.find_sfield fs bf a = ok r) :
    match r with
    | some j => ∃ (hj : j.val < fs.val.length) (hj' : j.val < gs.length),
        gs.find? (·.1 == an) = some gs[j.val] ∧ FieldR bf fs.val[j.val] gs[j.val]
    | none => gs.find? (·.1 == an) = none := by
  unfold input.find_sfield at h
  obtain ⟨h1, h2⟩ := find_sfield_loop_ok 0#usize h
  have hpq : ∀ (f : cedarx_kernel.schema.SField) (g : Attr × Bool × Nat), FieldR bf f g →
      (cedarx_kernel.schema.key_is a 0#usize (alloc.vec.Vec.len a) bf f.key = ok true ↔
        (g.1 == an) = true) := by
    intro f g hr
    obtain ⟨b, hb, -⟩ := key_is_eq a 0#usize (alloc.vec.Vec.len a) bf f.key
    rw [ok_true_iff hb, key_is_field hr ha hb, beq_iff_eq]
  cases r with
  | some j =>
    obtain ⟨-, hj, hk, hbef⟩ := h1 j rfl
    obtain ⟨hj', hfind, hR⟩ := find?_of_first hfs hpq hj hk
      (fun z hz => hbef z hz (Nat.zero_le _))
    exact ⟨hj, hj', hfind, hR⟩
  | none =>
    exact find?_none_of hfs hpq (fun z hz => h2 rfl z hz (Nat.zero_le _))

/-- `find_entry` on the key of `u` finds the entry of `u.ty` (`tyEntry`). -/
theorem find_entry_spec {bf : alloc.vec.Vec Std.U8} {ets : alloc.vec.Vec cedarx_kernel.schema.SEntry}
    {es : List Cedarc.Schema.EntityEntry} (hE : List.Forall₂ (EntryR bf) ets.val es)
    {k : alloc.vec.Vec Std.U8} {u : EntityUID} (hk : KeyR k u) {r : Option Std.Usize}
    (h : cedarx_kernel.schema.find_entry ets bf k 0#usize (alloc.vec.Vec.len k) = ok r) :
    match r with
    | some x => ∃ (hx : x.val < ets.val.length) (hx' : x.val < es.length),
        es.find? (fun e : Cedarc.Schema.EntityEntry => e.ety == u.ty) = some es[x.val] ∧
          EntryR bf ets.val[x.val] es[x.val]
    | none => es.find? (fun e : Cedarc.Schema.EntityEntry => e.ety == u.ty) = none := by
  unfold cedarx_kernel.schema.find_entry at h
  obtain ⟨h1, h2⟩ := find_entry_loop_ok 0#usize h
  have hin : (0#usize).val + (alloc.vec.Vec.len k).val ≤ k.length := by simp
  have hpq : ∀ (en : cedarx_kernel.schema.SEntry) (e : Cedarc.Schema.EntityEntry), EntryR bf en e →
      (cedarx_kernel.schema.key_starts k 0#usize (alloc.vec.Vec.len k) bf en.tyk = ok true ↔
        (e.ety == u.ty) = true) := by
    intro en e hr
    obtain ⟨b, hb, -⟩ := key_starts_eq k 0#usize (alloc.vec.Vec.len k) bf en.tyk
    rw [ok_true_iff hb, key_starts_uid hr.1 hr.2.1 hk.2 hin hk.vbytes hb, beq_iff_eq]
    exact eq_comm
  cases r with
  | some x =>
    obtain ⟨-, en, hen, hks, hbef⟩ := h1 x rfl
    have hxl : x.val < ets.val.length := (List.getElem?_eq_some_iff.mp hen).1
    have hene : ets.val[x.val] = en := (List.getElem?_eq_some_iff.mp hen).2
    obtain ⟨hxl', hfind, hER⟩ := find?_of_first hE hpq hxl (by rw [hene]; exact hks)
      (fun z hz hP => by
        have := hbef z (ets.val[z]'(by omega)) (Nat.zero_le _) hz (List.getElem?_eq_getElem _)
        rw [this] at hP; simp at hP)
    exact ⟨hxl, hxl', hfind, hER⟩
  | none =>
    refine find?_none_of hE hpq (fun z hz hP => ?_)
    have := h2 rfl z (ets.val[z]) (Nat.zero_le _) (List.getElem?_eq_getElem _)
    rw [this] at hP; simp at hP

theorem tyEntry_eq {cs : Cedarc.Schema.CompiledSchema} {ty : EntityType} :
    Cedarz.tyEntry cs ty = cs.ets.find? (fun e : Cedarc.Schema.EntityEntry => e.ety == ty) := rfl

/-- `attr_by` is `attrBy`. -/
theorem attr_by_spec {ks : cedarx_kernel.schema.KSchema} {cs : Cedarc.Schema.CompiledSchema}
    (hK : KSR ks cs) {k : alloc.vec.Vec Std.U8} {u : EntityUID} (hk : KeyR k u)
    {a : alloc.vec.Vec Std.U8} {an : String} (ha : BytesR a an) {r : Option Bool}
    (h : input.attr_by ks k a = ok r) : r = Cedarz.attrBy cs u.ty an := by
  unfold input.attr_by at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have hf := find_entry_spec hK.2.1 hk ho
  unfold Cedarz.attrBy
  rw [tyEntry_eq]
  cases o with
  | none =>
    simp only at hf h; rw [hf]; simp only [ok.injEq] at h; exact h.symm
  | some x =>
    simp only at hf h
    obtain ⟨hx, hx', hfind, hER⟩ := hf
    rw [hfind]; simp only
    rw [index_ok _ _ hx, bind_ok] at h
    simp only [lift, bind_ok] at h
    obtain ⟨-, -, -, hattrs, -, -⟩ := hER
    have hc : (UScalar.cast .Usize (ks.ets.val[x.val]).attrs).val = (ks.ets.val[x.val]).attrs.val :=
      cast_u32_usize _
    split at h
    · rename_i hlt
      have hlt' : (ks.ets.val[x.val]).attrs.val < ks.nodes.val.length := by
        rw [UScalar.lt_equiv, hc] at hlt; simpa using hlt
      rw [index_ok _ _ (by rw [hc]; exact hlt'), bind_ok] at h
      have e : ks.nodes.val[(UScalar.cast .Usize (ks.ets.val[x.val]).attrs).val]'(by rw [hc]; exact hlt')
          = ks.nodes.val[(ks.ets.val[x.val]).attrs.val]'hlt' := by simp only [hc]
      rw [e] at h
      obtain ⟨y, hy, hNR⟩ := hK.1.get (List.getElem?_eq_getElem hlt')
      rw [hattrs] at hy
      rw [hy]
      generalize ks.nodes.val[(ks.ets.val[x.val]).attrs.val] = n at h hNR
      cases n <;> cases y
      all_goals first
        | exact (hNR : False).elim
        | (simp only [ok.injEq] at h; exact h.symm)
        | skip
      rename_i fs gs
      obtain ⟨o1, ho1, h⟩ := bind_eq_ok.mp h
      have hs := find_sfield_spec hNR ha ho1
      simp only
      cases o1 with
      | none => simp only at hs h; rw [hs]; simp only [ok.injEq] at h; exact h.symm
      | some j =>
        simp only at hs h
        obtain ⟨hj, hj', hfd, hFR⟩ := hs
        rw [hfd]; simp only
        rw [index_ok _ _ hj, bind_ok] at h
        obtain ⟨-, hreq, -⟩ := hFR
        rw [← hreq]
        split at h <;> simp_all
    · rename_i hge
      simp only [ok.injEq] at h; subst h
      have hge' : ¬ (ks.ets.val[x.val]).attrs.val < ks.nodes.val.length := by
        rw [UScalar.lt_equiv, hc] at hge; simpa using hge
      have hl := hK.1.length_eq
      have : cs.nodes[(cs.ets[x.val]).attrs]? = none := by
        rw [← hattrs]; apply Array.getElem?_eq_none; simp at hl; omega
      rw [this]
/-- `tag_by` is `tagBy`. -/
theorem tag_by_spec {ks : cedarx_kernel.schema.KSchema} {cs : Cedarc.Schema.CompiledSchema}
    (hK : KSR ks cs) {k : alloc.vec.Vec Std.U8} {u : EntityUID} (hk : KeyR k u) {r : Option Bool}
    (h : input.tag_by ks k = ok r) : r = Cedarz.tagBy cs u.ty := by
  unfold input.tag_by at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have hf := find_entry_spec hK.2.1 hk ho
  unfold Cedarz.tagBy
  rw [tyEntry_eq]
  cases o with
  | none => simp only at hf h; rw [hf]; simp only [ok.injEq] at h; exact h.symm
  | some x =>
    simp only at hf h
    obtain ⟨hx, hx', hfind, hER⟩ := hf
    rw [hfind]; simp only
    rw [index_ok _ _ hx, bind_ok] at h
    obtain ⟨-, -, -, -, -, htags⟩ := hER
    rw [← htags]
    cases hts : (ks.ets.val[x.val]).tags with
    | none => rw [hts] at h; simp only [ok.injEq] at h; simp [← h]
    | some _ => rw [hts] at h; simp only [ok.injEq] at h; simp [← h]

theorem anc_allowed_loop_ok {bf : alloc.vec.Vec Std.U8} {nodes : alloc.vec.Vec cedarx_kernel.schema.SNode}
    {ns : Array Cedarc.Schema.Node} (hN : NodesR bf nodes ns) {is : alloc.vec.Vec Std.U32}
    {kv : alloc.vec.Vec Std.U8} {v : EntityUID} (hkv : KeyR kv v) (j : Std.Usize) {b : Bool}
    (h : input.anc_allowed_loop bf nodes is kv j = ok b) :
    b = ((is.val.drop j.val).map (·.val)).any (Cedarz.ancHit ns v.ty) := by
  unfold input.anc_allowed_loop at h
  dsimp only at h
  split at h
  · rename_i hlt
    have hlt' : j.val < is.val.length := by simpa [UScalar.lt_equiv] using hlt
    rw [index_ok _ _ hlt', bind_ok] at h
    simp only [lift, bind_ok] at h
    have hc := cast_u32_usize (is.val[j.val])
    rw [List.drop_eq_getElem_cons hlt', List.map_cons, List.any_cons]
    split at h
    · rename_i hi
      have hi' : (is.val[j.val]).val < nodes.val.length := by
        rw [UScalar.lt_equiv, hc] at hi; simpa using hi
      rw [index_ok _ _ (by rw [hc]; exact hi'), bind_ok] at h
      have e : nodes.val[(UScalar.cast .Usize (is.val[j.val])).val]'(by rw [hc]; exact hi')
          = nodes.val[(is.val[j.val]).val]'hi' := by simp only [hc]
      rw [e] at h
      obtain ⟨y, hy, hNR⟩ := hN.get (List.getElem?_eq_getElem hi')
      have hhit : Cedarz.ancHit ns v.ty (is.val[j.val]).val =
          match (generalizing := false) y with
          | .entity t _ => t == v.ty
          | _ => false := by
        simp only [Cedarz.ancHit, hy]; cases y <;> rfl
      rw [hhit]
      split at h
      all_goals rename_i hn
      all_goals rw [hn] at hNR
      all_goals cases y
      all_goals first
        | exact (hNR : False).elim
        | (obtain ⟨j1, hj1, h⟩ := bind_eq_ok.mp h
           have e1 : j1.val = j.val + 1 := by have := add_ok hj1; simpa using this
           rw [anc_allowed_loop_ok hN hkv j1 h, e1]; simp)
        | skip
      rename_i tyk eids ety eids'
      obtain ⟨hlen, htyk, -⟩ := hNR
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
      have hin : (0#usize).val + (alloc.vec.Vec.len kv).val ≤ kv.length := by simp
      have hiff := key_starts_uid hlen htyk hkv.2 hin hkv.vbytes hb1
      split at h
      · rename_i hbt
        simp only [ok.injEq] at h; subst h
        have := hiff.mp hbt
        simp [this]
      · rename_i hbf
        obtain ⟨j1, hj1, h⟩ := bind_eq_ok.mp h
        have e1 : j1.val = j.val + 1 := by have := add_ok hj1; simpa using this
        rw [anc_allowed_loop_ok hN hkv j1 h, e1]
        have : (ety == v.ty) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro e; exact hbf (hiff.mpr e.symm)
        simp [this]
    · rename_i hge
      have hge' : ¬ (is.val[j.val]).val < nodes.val.length := by
        rw [UScalar.lt_equiv, hc] at hge; simpa using hge
      have hl := hN.length_eq
      have hnone : Cedarz.ancHit ns v.ty (is.val[j.val]).val = false := by
        unfold Cedarz.ancHit
        rw [Array.getElem?_eq_none (by simp at hl; omega)]
      rw [hnone]
      obtain ⟨j1, hj1, h⟩ := bind_eq_ok.mp h
      have e1 : j1.val = j.val + 1 := by have := add_ok hj1; simpa using this
      rw [anc_allowed_loop_ok hN hkv j1 h, e1]; simp
  · rename_i hge
    simp only [ok.injEq] at h; subst h
    have : ¬ j.val < is.val.length := by simpa [UScalar.lt_equiv] using hge
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
termination_by is.val.length - j.val
decreasing_by
  all_goals (have := add_ok ‹j + 1#usize = Result.ok _›; simp at this; scalar_tac)

/-- `anc_by` is `ancBy`. -/
theorem anc_by_spec {ks : cedarx_kernel.schema.KSchema} {cs : Cedarc.Schema.CompiledSchema}
    (hK : KSR ks cs) {k : alloc.vec.Vec Std.U8} {u : EntityUID} (hk : KeyR k u)
    {kv : alloc.vec.Vec Std.U8} {v : EntityUID} (hkv : KeyR kv v) {r : Option Bool}
    (h : input.anc_by ks k kv = ok r) : r = Cedarz.ancBy cs u.ty v.ty := by
  unfold input.anc_by at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have hf := find_entry_spec hK.2.1 hk ho
  unfold Cedarz.ancBy
  rw [tyEntry_eq]
  cases o with
  | none => simp only at hf h; rw [hf]; simp only [ok.injEq] at h; exact h.symm
  | some x =>
    simp only at hf h
    obtain ⟨hx, hx', hfind, hER⟩ := hf
    rw [hfind]; simp only
    rw [index_ok _ _ hx, bind_ok] at h
    obtain ⟨-, -, -, -, hancs, -⟩ := hER
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    have := anc_allowed_loop_ok hK.1 hkv 0#usize hb
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero, hancs] at this
    rw [← this]
    split at h <;> simp_all

/-- The read `by_schema` makes of the tables `ks`. -/
def tblRead (ks : cedarx_kernel.schema.KSchema) (k : alloc.vec.Vec Std.U8) :
    input.Table → alloc.vec.Vec Std.U8 → Std.Result (Option Bool)
  | .Attrs, nm => input.attr_by ks k nm
  | .Tags, _ => input.tag_by ks k
  | .Anc, nm => input.anc_by ks k nm

/-- `by_schema` is `S.schema.bind f`, given that on tables `ks` related to `cs` the kernel's
    read is `f cs`. -/
theorem by_schema_of {st : input.PStore I} {S : Cedarz.PStore} (hR : SchemaR st.schema S.schema)
    {k : alloc.vec.Vec Std.U8} {tb : input.Table} {nm : alloc.vec.Vec Std.U8}
    {f : Cedarc.Schema.CompiledSchema → Option Bool}
    (hsome : ∀ ks cs, KSR ks cs → ∀ r, tblRead ks k tb nm = ok r → r = f cs)
    {r : Option Bool} (h : input.by_schema st k tb nm = ok r) : r = S.schema.bind f := by
  unfold input.by_schema at h
  revert hR h
  cases st.schema <;> cases S.schema <;> simp only [SchemaR, false_imp_iff, imp_self, true_imp_iff]
  · intro h; simp only [ok.injEq] at h; exact h.symm
  · intro hK h; exact hsome _ _ hK _ (by cases tb <;> exact h)

theorem by_schema_attrs {st : input.PStore I} {S : Cedarz.PStore} (hR : SchemaR st.schema S.schema)
    {k : alloc.vec.Vec Std.U8} {u : EntityUID} (hk : KeyR k u) {a : alloc.vec.Vec Std.U8}
    {an : String} (ha : BytesR a an) {r : Option Bool}
    (h : input.by_schema st k .Attrs a = ok r) : r = S.schema.bind (Cedarz.attrBy · u.ty an) :=
  by_schema_of (k := k) (tb := .Attrs) (nm := a) hR (fun _ _ hK _ h => attr_by_spec hK hk ha h) h

theorem by_schema_tags {st : input.PStore I} {S : Cedarz.PStore} (hR : SchemaR st.schema S.schema)
    {k : alloc.vec.Vec Std.U8} {u : EntityUID} (hk : KeyR k u) {a : alloc.vec.Vec Std.U8}
    {r : Option Bool} (h : input.by_schema st k .Tags a = ok r) :
    r = S.schema.bind (Cedarz.tagBy · u.ty) :=
  by_schema_of (k := k) (tb := .Tags) (nm := a) hR (fun _ _ hK _ h => tag_by_spec hK hk h) h

theorem by_schema_anc {st : input.PStore I} {S : Cedarz.PStore} (hR : SchemaR st.schema S.schema)
    {k : alloc.vec.Vec Std.U8} {u : EntityUID} (hk : KeyR k u) {kv : alloc.vec.Vec Std.U8}
    {v : EntityUID} (hkv : KeyR kv v) {r : Option Bool}
    (h : input.by_schema st k .Anc kv = ok r) : r = S.schema.bind (Cedarz.ancBy · u.ty v.ty) :=
  by_schema_of (k := k) (tb := .Anc) (nm := kv) hR (fun _ _ hK _ h => anc_by_spec hK hk hkv h) h

/-! The reads of a `uidh`: the key of its type (`ty_key`), and what the schema says of it. -/

/-- No entry has a type of `2^32` bytes or more. -/
theorem tyEntry_long {ks : cedarx_kernel.schema.KSchema} {cs : Cedarc.Schema.CompiledSchema}
    (hK : KSR ks cs) {T : EntityType} (hT : 2^32 ≤ (utf8 (encName T)).length) :
    Cedarz.tyEntry cs T = none := by
  rw [tyEntry_eq, List.find?_eq_none]
  intro e he hq
  simp only [beq_iff_eq] at hq; subst hq
  obtain ⟨z, hz, rfl⟩ := List.getElem_of_mem he
  have hl := hK.2.1.length_eq
  have hr : EntryR ks.bytes ks.ets.val[z] cs.ets[z] := by
    simpa using (List.forall₂_iff_get.mp hK.2.1).2 z (by omega) hz
  exact absurd hr.1 (by omega)

/-- `ty_key` is the key of the UID of the type with the empty eid. -/
theorem ty_key_spec (hplat : System.Platform.numBits = 64) {ty : alloc.vec.Vec Std.U8}
    {T : EntityType} (hb : BytesR ty (encName T)) {r : Option (alloc.vec.Vec Std.U8)}
    (h : input.ty_key ty = ok r) :
    match r with
    | some k => KeyR k { ty := T, eid := "" }
    | none => 2^32 ≤ (utf8 (encName T)).length := by
  have hm := CedarxProofs.usize_max_of hplat
  have hlen : ty.val.length = (utf8 (encName T)).length := by
    rw [← hb]; simp
  unfold input.ty_key at h
  simp only [lift, bind_ok] at h
  have hmax : (UScalar.cast .Usize core.num.U32.MAX).val = 2^32 - 1 := by
    rw [U32.cast_Usize_val_eq]; rfl
  split at h
  · rename_i hle
    have hle' : ty.val.length < 2^32 := by
      rw [UScalar.le_equiv, hmax] at hle; simp at hle; omega
    have hc : toU32 (UScalar.cast .U32 (alloc.vec.Vec.len ty)) = ty.length.toUInt32 := by
      apply UInt32.toNat_inj.mp
      rw [toU32_toNat, UScalar.cast_val_eq]
      simp [UScalarTy.numBits, alloc.vec.Vec.length]
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok.mp h
    obtain ⟨xs1, e1, l1⟩ := SchemaCheck.ok_spec (CedarxProofs.push_u32_spec _ _ (by simp; omega)) hv1
    have hl1 : xs1.length = 4 := by have := congrArg List.length l1; simpa [le32] using this
    obtain ⟨v2, hv2, h⟩ := bind_eq_ok.mp h
    have e2 := SchemaCheck.ok_spec (DecodeInstr.push_bytes_spec v1 ty 0#usize _ (by simp)
      (by simp [alloc.vec.Vec.length, e1, hl1]; omega)) hv2
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero, alloc.vec.Vec.len_val, alloc.vec.Vec.length,
      List.take_length] at e2
    obtain ⟨v3, hv3, h⟩ := bind_eq_ok.mp h
    have hl2 : v2.length = 4 + ty.length := by
      simp [alloc.vec.Vec.length, e2, e1, hl1]
    obtain ⟨xs3, e3, l3⟩ := SchemaCheck.ok_spec
      (CedarxProofs.push_u32_spec _ _ (by rw [hl2]; simp [alloc.vec.Vec.length]; omega)) hv3
    simp only [ok.injEq] at h; subst h
    refine ⟨?_, show (utf8 (encName T)).length < 2^32 by omega⟩
    have hb' : ty.val.map toU8 = utf8 (encName T) := hb
    have h0 : toU32 0#u32 = 0 := rfl
    have hl : ty.length = (utf8 (encName T)).length := hlen
    rw [e3, e2, e1]
    simp only [List.map_append, l3, l1, hc, hb', h0, hl]
    simp [uidKeyBytes, alloc.vec.Vec.new, utf8]
  · rename_i hgt
    simp only [ok.injEq] at h; subst h
    show 2^32 ≤ (utf8 (encName T)).length
    rw [UScalar.le_equiv, hmax] at hgt; simp at hgt; omega

/-- `ty_by` is `S.schema.bind f`, given that `by_schema` on the key of the type is, and that
    `f` says nothing of a type without an entry. -/
theorem ty_by_of (hplat : System.Platform.numBits = 64) {st : input.PStore I} {S : Cedarz.PStore}
    (hR : SchemaR st.schema S.schema) {ty : alloc.vec.Vec Std.U8} {T : EntityType}
    (hb : BytesR ty (encName T)) {tb : input.Table} {nm : alloc.vec.Vec Std.U8}
    {f : Cedarc.Schema.CompiledSchema → Option Bool}
    (hlong : ∀ cs, Cedarz.tyEntry cs T = none → f cs = none)
    (hkey : ∀ k, KeyR k { ty := T, eid := "" } → ∀ r, input.by_schema st k tb nm = ok r →
      r = S.schema.bind f)
    {r : Option Bool} (h : input.ty_by st ty tb nm = ok r) : r = S.schema.bind f := by
  unfold input.ty_by at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have hk := ty_key_spec hplat hb ho
  cases o with
  | some k => exact hkey k hk r h
  | none =>
    simp only [ok.injEq] at h hk; subst h
    revert hR
    cases st.schema <;> cases S.schema <;> simp only [SchemaR, false_imp_iff, true_imp_iff]
    · rfl
    · intro hK; simp [hlong _ (tyEntry_long hK hk)]

theorem ty_by_attrs (hplat : System.Platform.numBits = 64) {st : input.PStore I} {S : Cedarz.PStore}
    (hR : SchemaR st.schema S.schema) {ty : alloc.vec.Vec Std.U8} {T : EntityType}
    (hb : BytesR ty (encName T)) {a : alloc.vec.Vec Std.U8} {an : String} (ha : BytesR a an)
    {r : Option Bool} (h : input.ty_by st ty .Attrs a = ok r) :
    r = S.schema.bind (Cedarz.attrBy · T an) :=
  ty_by_of hplat hR hb (fun _ he => by unfold Cedarz.attrBy; rw [he])
    (fun _ hk _ h => by_schema_attrs hR hk ha h) h

theorem ty_by_tags (hplat : System.Platform.numBits = 64) {st : input.PStore I} {S : Cedarz.PStore}
    (hR : SchemaR st.schema S.schema) {ty : alloc.vec.Vec Std.U8} {T : EntityType}
    (hb : BytesR ty (encName T)) {nm : alloc.vec.Vec Std.U8}
    {r : Option Bool} (h : input.ty_by st ty .Tags nm = ok r) :
    r = S.schema.bind (Cedarz.tagBy · T) :=
  ty_by_of hplat hR hb (fun _ he => by unfold Cedarz.tagBy; rw [he])
    (fun _ hk _ h => by_schema_tags hR hk h) h

theorem ty_by_anc (hplat : System.Platform.numBits = 64) {st : input.PStore I} {S : Cedarz.PStore}
    (hR : SchemaR st.schema S.schema) {ty : alloc.vec.Vec Std.U8} {T : EntityType}
    (hb : BytesR ty (encName T)) {kv : alloc.vec.Vec Std.U8} {v : EntityUID} (hkv : KeyR kv v)
    {r : Option Bool} (h : input.ty_by st ty .Anc kv = ok r) :
    r = S.schema.bind (Cedarz.ancBy · T v.ty) :=
  ty_by_of hplat hR hb (fun _ he => by unfold Cedarz.ancBy; rw [he])
    (fun _ hk _ h => by_schema_anc hR hk hkv h) h

end Schema

/-! ### `find` -/

theorem find_key_loop_ok (ents : alloc.vec.Vec input.PEntity) (cands : alloc.vec.Vec Std.U32)
    (k : alloc.vec.Vec Std.U8) :
    ∀ (n : Nat) (i : Std.Usize) {r}, cands.val.length - i.val = n →
      input.find_key_loop ents cands k i = ok r →
      match r with
      | some j => ∃ hj : j.val < ents.val.length, (ents.val[j.val]).key = k
      | none => ∀ c ∈ cands.val.drop i.val, ∀ hc : c.val < ents.val.length,
          (ents.val[c.val]).key ≠ k := by
  have hc : cands.val.length ≤ Usize.max := cands.property
  intro n
  induction n with
  | zero =>
    intro i r hn h
    rw [input.find_key_loop] at h
    have : ¬ i < alloc.vec.Vec.len cands := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    intro c hc
    rw [List.drop_eq_nil_of_le (by omega)] at hc; simp at hc
  | succ n ih =>
    intro i r hn h
    rw [input.find_key_loop] at h
    have hlt' : i.val < cands.val.length := by omega
    have hlt : i < alloc.vec.Vec.len cands := (lt_len _ _).mpr hlt'
    simp only [hlt, ↓reduceIte, index_ok cands i hlt', bind_ok, lift] at h
    have hdrop : cands.val.drop i.val = cands.val[i.val] :: cands.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt'
    generalize hkk : cands.val[i.val] = kk at hdrop h
    have hcast := cast_u32_usize kk
    obtain ⟨i4, hi4, hiv⟩ := usize_succ i (by omega)
    have hrec : ∀ {r}, input.find_key_loop ents cands k i4 = ok r →
        match r with
        | some j => ∃ hj : j.val < ents.val.length, (ents.val[j.val]).key = k
        | none => ∀ c ∈ cands.val.drop (i.val + 1), ∀ hc : c.val < ents.val.length,
            (ents.val[c.val]).key ≠ k := by
      intro r h; have := ih i4 (by omega) h; rw [hiv] at this; exact this
    split at h
    · rename_i hin
      have hin' : kk.val < ents.val.length := by rw [← hcast]; exact (lt_len _ _).mp hin
      rw [index_ok ents _ (by rw [hcast]; exact hin'), bind_ok] at h
      obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
      have hbv := spec_ok_imp (vbytes_eq_spec _ _) hb
      have e1 : ents.val[(UScalar.cast .Usize kk).val]'(by rw [hcast]; exact hin') =
          ents.val[kk.val] := by simp only [hcast]
      rw [e1] at hbv
      split at h
      · rename_i hbt
        simp only [ok.injEq] at h; subst h
        refine ⟨by rw [hcast]; exact hin', ?_⟩
        simp only [hcast]; exact hbv.mp hbt
      · rename_i hbf
        rw [hi4, bind_ok] at h
        have := hrec h
        split at this
        · exact this
        · intro c hc' hcl
          rw [hdrop] at hc'
          rcases List.mem_cons.mp hc' with rfl | hc'
          · intro e; exact hbf (hbv.mpr e)
          · exact this c hc' hcl
    · rename_i hout
      rw [hi4, bind_ok] at h
      have := hrec h
      split at this
      · exact this
      · intro c hc' hcl
        rw [hdrop] at hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact absurd ((lt_len _ _).mpr (by rw [hcast]; exact hcl)) hout
        · exact this c hc' hcl

/-- `find` on the key bytes of `u` finds the entity of `u`, for every index that meets
    `IndexSpec`. -/
theorem find_spec (hS : IndexSpec inst view) {M : CedarxProofs.Mem} {nodes : List term.Node}
    {st : input.PStore I} {S : Cedarz.PStore} (hR : PStoreR view M nodes st S)
    {k : alloc.vec.Vec Std.U8} {u : EntityUID} (hk : KeyR k u) {r : Option Std.Usize}
    (h : input.find inst st k = ok r) :
    match r with
    | some j => ∃ hj : j.val < st.ents.val.length, ∃ e, S.ents.find? u = some e ∧
        EntR M nodes st.ents.val[j.val] u e
    | none => S.ents.find? u = none := by
  unfold input.find at h
  obtain ⟨h0, hh0, h⟩ := bind_eq_ok.mp h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have hfind := hS.find _ _ _ ho
  cases r with
  | some j =>
    cases o with
    | none => simp at h
    | some c =>
      simp only at h
      have := find_key_loop_ok st.ents c k _ 0#usize rfl h
      obtain ⟨hj, hkey⟩ := this
      obtain ⟨u', e, hfe, hE⟩ := hR.rust j.val hj
      have hku : KeyR (st.ents.val[j.val]).key u := by rw [hkey]; exact hk
      have := KeyR.det hE.key hku
      subst this
      exact ⟨hj, e, hfe, hE⟩
  | none =>
    cases hfu : S.ents.find? u with
    | none => rfl
    | some e =>
      exfalso
      obtain ⟨j, hj, hkb⟩ := hR.lean u e hfu
      have hkj : (st.ents.val[j]).key = k := KeyR.eq ⟨hkb, hk.2⟩ hk
      obtain ⟨c, hcj, hcm⟩ := hR.hashed j hj h0 (by rw [hkj]; exact hh0)
      cases o with
      | none =>
        simp only at hfind; rw [hfind] at hcm; simp at hcm
      | some v =>
        simp only at h hfind
        have := find_key_loop_ok st.ents v k _ 0#usize rfl h
        simp only at this
        rw [← hfind.1] at hcm
        exact this c (by simpa using hcm) (by omega) (by simp only [hcj]; exact hkj)

/-! ### Reading a literal UID or string -/

theorem lift_cast_u32 {x : Std.U64} (h : x.val < 2^32) :
    ∃ a : Std.U32, lift (UScalar.cast .U32 x) = ok a ∧ a.val = x.val := by
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega

theorem toU32_of_val {a : Std.U32} {n : Nat} (h : a.val = n) : toU32 a = n.toUInt32 := by
  rw [← h, toU32_eq_toUInt32]

/-- `uid_cell_key` on the cell of a UID is its key. -/
theorem uid_cell_key_spec (hplat : System.Platform.numBits = 64) {m : term.Mem}
    {wk : alloc.vec.Vec Std.U8} {w : EntityUID} {c : prog.Cell}
    (h : CellO (memOf m wk) (.prim (.entityUID w)) c) {k : alloc.vec.Vec Std.U8}
    (hk : input.uid_cell_key m wk c = ok k) : KeyR k w := by
  unfold input.uid_cell_key at hk
  rw [cellO_ref (by simp only [valTag]; decide) (by simp only [valTag]; decide)] at h
  obtain ⟨hp, -, ho⟩ := h
  obtain ⟨a, ha, hav⟩ := lift_cast_u32 hp
  rw [ha, bind_ok] at hk
  obtain ⟨s, hs, hk⟩ := bind_eq_ok.mp hk
  have hs' := spec_ok_imp (seg_spec _ _ _ _ a) hs
  obtain ⟨o, hoo, hk⟩ := bind_eq_ok.mp hk
  have ho' := spec_ok_imp (off_spec a) hoo
  obtain ⟨⟨o1, n⟩, hkk, hk⟩ := bind_eq_ok.mp hk
  have hm : MCorr (memOf m wk) (.prim (.entityUID w)) (toU32 a) := by
    rw [toU32_of_val hav]; exact ho.mcorr
  subst hs'
  have hK := spec_ok_imp (uid_key_at m.st m.rq m.li wk hplat a o w ho' hm) hkk
  simp only [WP.uncurry'] at hK
  obtain ⟨hl, hb⟩ := hK
  have hcv := copy_bytes_ok hl hk
  exact ⟨by rw [hcv]; exact hb, JmpAct.mcorr_uid_tl hm⟩

/-- `entity_of` on an id that decodes to `t`: the key bytes of `u` if `t` is the UID literal
    `u` (`entityOf?`). -/
theorem entity_of_spec (hplat : System.Platform.numBits = 64) {m : term.Mem}
    {wk : alloc.vec.Vec Std.U8} {t : term.Terms I} {x : Std.U32} {u : Term}
    (hx : TR (memOf m wk) t.nodes.val x.val u) {r : Option (alloc.vec.Vec Std.U8)}
    (h : input.entity_of m wk t x = ok r) :
    match r with
    | some k => ∃ uid, u = .lit (.prim (.entityUID uid)) ∧ KeyR k uid
    | none => Cedarz.entityOf? u = none := by
  unfold input.entity_of at h
  rw [as_lit_some hx, bind_ok] at h
  have hn := hx.node
  generalize t.nodes.val[x.val]'hx.lt = nd at hn h
  cases hn
  case lit c v h1 h2 =>
    simp only at h
    by_cases ht : c.tag = mem.TAG_UID
    · have hv : valTag v = TAG_UID := by rw [← h1.tag, ht, toU8_TAG_UID]
      obtain ⟨uid, rfl⟩ := valTag_uid hv
      simp only [ht, ↓reduceIte] at h
      obtain ⟨k, hk, h⟩ := bind_eq_ok.mp h
      simp only [ok.injEq] at h; subst h
      exact ⟨uid, rfl, uid_cell_key_spec hplat h1 hk⟩
    · simp only [ht, ↓reduceIte] at h
      simp only [ok.injEq] at h; subst h
      simp only [Cedarz.entityOf?]
      split
      · rename_i w hw
        cases hw
        exact absurd (toU8_inj (h1.tag.trans (by simp [valTag]; exact toU8_TAG_UID.symm))) ht
      · rfl
  all_goals (simp only [ok.injEq] at h; subst h; rfl)

/-- `str_of` on an id that decodes to `t`: the bytes of `s` if `t` is the string literal `s`
    (`strOf?`). -/
theorem str_of_spec {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I} {x : Std.U32}
    {u : Term} (hx : TR (memOf m wk) t.nodes.val x.val u) {r : Option (alloc.vec.Vec Std.U8)}
    (h : input.str_of m wk t x = ok r) :
    match r with
    | some k => ∃ s, u = .lit (.prim (.string s)) ∧ BytesR k s
    | none => Cedarz.strOf? u = none := by
  unfold input.str_of at h
  rw [as_lit_some hx, bind_ok] at h
  have hn := hx.node
  generalize t.nodes.val[x.val]'hx.lt = nd at hn h
  cases hn
  case lit c v h1 h2 =>
    simp only at h
    by_cases ht : c.tag = mem.TAG_STR
    · have hv : valTag v = TAG_STR := by rw [← h1.tag, ht, toU8_TAG_STR]
      obtain ⟨str, rfl⟩ := valTag_str hv
      rw [cellO_ref (by simp only [valTag]; decide) (by simp only [valTag]; decide)] at h1
      obtain ⟨hp, -, ho⟩ := h1
      simp only [ht, ↓reduceIte] at h
      obtain ⟨a, ha, hav⟩ := lift_cast_u32 hp
      rw [ha, bind_ok] at h
      obtain ⟨s, hs, h⟩ := bind_eq_ok.mp h
      have hs' := spec_ok_imp (seg_spec _ _ _ _ a) hs
      obtain ⟨o, hoo, h⟩ := bind_eq_ok.mp h
      have ho' := spec_ok_imp (off_spec a) hoo
      obtain ⟨⟨o1, n⟩, hk, h⟩ := bind_eq_ok.mp h
      obtain ⟨v, hcp, h⟩ := bind_eq_ok.mp h
      simp only [ok.injEq] at h; subst h
      have hm : MCorr (memOf m wk) (.prim (.string str)) (toU32 a) := by
        rw [toU32_of_val hav]; exact ho.mcorr
      subst hs'
      simp only [MCorr, MStrAt, Mem.strLen, seg_ofVecs, off_toU32, size_ofVecs,
        bytesAt_toBytes] at hm
      obtain ⟨-, hl, hb⟩ := hm
      have hSl : alloc.vec.Vec.length (segOf m.st m.rq m.li wk a) =
          (segOf m.st m.rq m.li wk a).val.length := rfl
      have h30 : o.val < 2^30 := by rw [ho']; omega
      have hsv := spec_ok_imp (str_view_spec _ o h30) hk
      simp only [WP.uncurry'] at hsv
      obtain ⟨hp1, hn1⟩ := hsv
      rw [← ho'] at hl hb
      have hn1 := hn1 (by omega)
      have hcv := copy_bytes_ok (by rw [hp1, hn1]; omega) hcp
      refine ⟨str, rfl, ?_⟩
      simp only [BytesR, hcv, hp1, hn1]
      exact hb
    · simp only [ht, ↓reduceIte] at h
      simp only [ok.injEq] at h; subst h
      simp only [Cedarz.strOf?]
      split
      · rename_i w hw
        cases hw
        exact absurd (toU8_inj (h1.tag.trans (by simp [valTag]; exact toU8_TAG_STR.symm))) ht
      · rfl
  all_goals (simp only [ok.injEq] at h; subst h; rfl)

/-! ### Fields, keys and the entity tables -/

theorem KeyR.eq_iff {a b : alloc.vec.Vec Std.U8} {u v : EntityUID} (ha : KeyR a u)
    (hb : KeyR b v) : a = b ↔ u = v := by
  constructor
  · rintro rfl; exact ha.det hb
  · rintro rfl; exact ha.eq hb

/-- What `find_field` gives on fields that decode to `lfs`, for the name `s`. -/
def FieldFound (C : Nat → Term → Prop) (lfs : List (String × Term)) (s : String) :
    Option Std.U32 → Prop
  | some v => ∃ t, (lfs.find? (·.1 == s)).map (·.2) = some t ∧ C v.val t
  | none => lfs.find? (·.1 == s) = none

theorem find_field_loop_ok {C : Nat → Term → Prop}
    (fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Std.U32)) (a : alloc.vec.Vec Std.U8) (s : String)
    (ha : BytesR a s) {lfs : List (String × Term)} (hf : FieldsR C fs.val lfs) :
    ∀ (n : Nat) (i : Std.Usize) {r}, fs.val.length - i.val = n → i.val ≤ fs.val.length →
      input.find_field_loop fs a i = ok r → FieldFound C (lfs.drop i.val) s r := by
  have hc : fs.val.length ≤ Usize.max := fs.property
  have hlen := hf.length_eq
  intro n
  induction n with
  | zero =>
    intro i r hn hi h
    rw [input.find_field_loop] at h
    have : ¬ i < alloc.vec.Vec.len fs := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ n ih =>
    intro i r hn hi h
    rw [input.find_field_loop] at h
    have hlt' : i.val < fs.val.length := by omega
    have hlt : i < alloc.vec.Vec.len fs := (lt_len _ _).mpr hlt'
    simp only [hlt, ↓reduceIte, index_ok fs i hlt', bind_ok] at h
    have hx := hf.get hlt' (by omega)
    simp only [List.get_eq_getElem] at hx
    have hdrop : lfs.drop i.val = lfs[i.val] :: lfs.drop (i.val + 1) :=
      List.drop_eq_getElem_cons (by omega)
    generalize hkk : fs.val[i.val] = kk at hx h
    obtain ⟨kb, kv⟩ := kk
    simp only [uncurry_apply_pair] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    have hbv := spec_ok_imp (vbytes_eq_spec _ _) hb
    have hiff := BytesR.eq_iff hx.1 ha
    rw [hdrop]
    split at h
    · rename_i hbt
      simp only [ok.injEq] at h; subst h
      have : lfs[i.val].1 = s := hiff.mp (hbv.mp hbt)
      have e : (lfs[i.val].1 == s) = true := by simp [this]
      exact ⟨lfs[i.val].2, by simp only [List.find?_cons, e]; rfl, hx.2⟩
    · rename_i hbf
      have hne : ¬ lfs[i.val].1 = s := fun e => hbf (hbv.mpr (hiff.mpr e))
      obtain ⟨i4, hi4, hiv⟩ := usize_succ i (by omega)
      rw [hi4, bind_ok] at h
      have := ih i4 (by omega) (by omega) h
      rw [hiv] at this
      have e : (lfs[i.val].1 == s) = false := by simp [hne]
      cases r <;> simp only [FieldFound, List.find?_cons, e] at this ⊢ <;> exact this

theorem find_field_ok {C : Nat → Term → Prop} {fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Std.U32)}
    {a : alloc.vec.Vec Std.U8} {s : String} (ha : BytesR a s) {lfs : List (String × Term)}
    (hf : FieldsR C fs.val lfs) {r} (h : input.find_field fs a = ok r) : FieldFound C lfs s r := by
  have := find_field_loop_ok fs a s ha hf _ 0#usize rfl (by simp) h
  simpa using this

theorem has_field_ok {C : Nat → Term → Prop} {fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Std.U32)}
    {a : alloc.vec.Vec Std.U8} {s : String} (ha : BytesR a s) {lfs : List (String × Term)}
    (hf : FieldsR C fs.val lfs) {b} (h : input.has_field fs a = ok b) :
    b = lfs.any (·.1 == s) := by
  unfold input.has_field at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have := find_field_ok ha hf ho
  cases o with
  | none =>
    simp only [ok.injEq] at h; subst h
    simp only [FieldFound] at this
    symm; rw [Bool.eq_false_iff]; intro hany
    obtain ⟨x, hx, hxs⟩ := List.any_eq_true.mp hany
    have := List.find?_eq_none.mp this x hx
    exact this hxs
  | some v =>
    simp only [ok.injEq] at h; subst h
    obtain ⟨t, ht, -⟩ := this
    obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.mp ht
    symm; exact List.any_eq_true.mpr ⟨x, List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx⟩

theorem has_key_loop_ok (ks : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (k : alloc.vec.Vec Std.U8)
    (v : EntityUID) (hk : KeyR k v) {vs : List EntityUID} (hf : List.Forall₂ KeyR ks.val vs) :
    ∀ (n : Nat) (i : Std.Usize) {r}, ks.val.length - i.val = n → i.val ≤ ks.val.length →
      input.has_key_loop ks k i = ok r → r = (vs.drop i.val).contains v := by
  have hc : ks.val.length ≤ Usize.max := ks.property
  have hlen := hf.length_eq
  intro n
  induction n with
  | zero =>
    intro i r hn hi h
    rw [input.has_key_loop] at h
    have : ¬ i < alloc.vec.Vec.len ks := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ n ih =>
    intro i r hn hi h
    rw [input.has_key_loop] at h
    have hlt' : i.val < ks.val.length := by omega
    have hlt : i < alloc.vec.Vec.len ks := (lt_len _ _).mpr hlt'
    simp only [hlt, ↓reduceIte, index_ok ks i hlt', bind_ok] at h
    have hx := hf.get hlt' (by omega)
    simp only [List.get_eq_getElem] at hx
    have hdrop : vs.drop i.val = vs[i.val] :: vs.drop (i.val + 1) :=
      List.drop_eq_getElem_cons (by omega)
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    have hbv := spec_ok_imp (vbytes_eq_spec _ _) hb
    have hiff := KeyR.eq_iff hx hk
    rw [hdrop, List.contains_cons]
    split at h
    · rename_i hbt
      simp only [ok.injEq] at h; subst h
      have := hiff.mp (hbv.mp hbt)
      simp [this]
    · rename_i hbf
      have hne : ¬ vs[i.val] = v := fun e => hbf (hbv.mpr (hiff.mpr e))
      obtain ⟨i4, hi4, hiv⟩ := usize_succ i (by omega)
      rw [hi4, bind_ok] at h
      have := ih i4 (by omega) (by omega) h
      rw [hiv] at this
      rw [this]
      have : (v == vs[i.val]) = false := by simp; exact fun e => hne e.symm
      simp [this]

theorem has_key_ok {ks : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {k : alloc.vec.Vec Std.U8}
    {v : EntityUID} (hk : KeyR k v) {vs : List EntityUID} (hf : List.Forall₂ KeyR ks.val vs) {r}
    (h : input.has_key ks k = ok r) : r = vs.contains v :=
  has_key_loop_ok ks k v hk hf _ 0#usize rfl (by simp) h

theorem ExR.no {x : Std.U8} {o : Option Bool} (h : ExR x o) : x = input.EX_NO ↔ o = some false := by
  cases o with
  | none => simp only [ExR] at h; simp [h.1]
  | some b => cases b <;> simp only [ExR] at h <;> subst h <;> simp [input.EX_NO, input.EX_YES]

theorem ExR.yes {x : Std.U8} {o : Option Bool} (h : ExR x o) : x = input.EX_YES ↔ o = some true := by
  cases o with
  | none => simp only [ExR] at h; simp [h.2]
  | some b => cases b <;> simp only [ExR] at h <;> subst h <;> simp [input.EX_NO, input.EX_YES]

/-! ### Building `app` nodes -/

theorem vec1_ok {α : Type} {a : α} {v : alloc.vec.Vec α}
    (h : alloc.vec.Vec.push (alloc.vec.Vec.new α) a = ok v) : v.val = [a] := by
  rw [push_ok h]; rfl

theorem one_ok {a : Std.U32} {v : alloc.vec.Vec Std.U32} (h : term.one a = ok v) : v.val = [a] :=
  vec1_ok h

theorem two_ok {a b : Std.U32} {w : alloc.vec.Vec Std.U32} (h : term.two a b = ok w) :
    w.val = [a, b] := by
  unfold term.two at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
  rw [push_ok h, vec1_ok hv]; rfl

variable (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)

include hplat hS in
theorem app1_spec {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I} {o : term.SOp}
    {lo : Cedarz.Op} (ho : OpR o lo) {a : Std.U32} {ta : Term} (hA : ArenaOK inst view m wk t)
    (ha : TR (memOf m wk) t.nodes.val a.val ta) {r : Std.U32} {t' : term.Terms I}
    (h : input.app1 inst m wk t o a = ok (r, t')) : Built inst view m wk t t' r (.app lo [ta]) := by
  unfold input.app1 at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
  exact hA.intern hplat hS (.app o lo v [ta] ho (by rw [one_ok hv]; exact .cons ha .nil)) h

include hplat hS in
theorem app2_spec {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I} {o : term.SOp}
    {lo : Cedarz.Op} (ho : OpR o lo) {a b : Std.U32} {ta tb : Term} (hA : ArenaOK inst view m wk t)
    (ha : TR (memOf m wk) t.nodes.val a.val ta) (hb : TR (memOf m wk) t.nodes.val b.val tb)
    {r : Std.U32} {t' : term.Terms I}
    (h : input.app2 inst m wk t o a b = ok (r, t')) :
    Built inst view m wk t t' r (.app lo [ta, tb]) := by
  unfold input.app2 at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
  exact hA.intern hplat hS (.app o lo v [ta, tb] ho
    (by rw [two_ok hv]; exact .cons ha (.cons hb .nil))) h

/-! ### The reads -/

section Reads
variable {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I} {st : input.PStore I}
  {S : Cedarz.PStore}

include hplat hS in
theorem exists_t_spec (hA : ArenaOK inst view m wk t)
    (hR : PStoreR view (memOf m wk) t.nodes.val st S) {k : alloc.vec.Vec Std.U8} {u : EntityUID}
    (hk : KeyR k u) {ut : Std.U32} (hut : TR (memOf m wk) t.nodes.val ut.val (Cedarz.PStore.uidT u))
    {r : Std.U32} {t' : term.Terms I} (h : input.exists_t inst m wk t st k ut = ok (r, t')) :
    Built inst view m wk t t' r (S.existsT u) := by
  unfold input.exists_t at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have hf := find_spec hS hR hk ho
  unfold Cedarz.PStore.existsT
  cases o with
  | none =>
    simp only at hf h
    rw [hf]; simp only
    rw [← hR.isOpen]
    split at h
    · rename_i hop; simp only [hop, ↓reduceIte]; exact app1_spec hplat hS .exists_ hA hut h
    · rename_i hop; simp only [hop, Bool.false_eq_true, ↓reduceIte]
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact Built.refl hA hA.false'
  | some j =>
    simp only at hf h
    obtain ⟨hj, e, hfe, hE⟩ := hf
    rw [hfe]; simp only
    rw [index_ok _ _ hj, bind_ok] at h
    have hno := hE.ex.no
    have hyes := hE.ex.yes
    split at h
    · rename_i hx
      rw [hno.mp hx]; simp only
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact Built.refl hA hA.false'
    · rename_i hx
      split at h
      · rename_i hy
        rw [hyes.mp hy]; simp only
        simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact Built.refl hA hA.true'
      · rename_i hy
        have : e.exists? = none := by
          rcases he : e.exists? with _ | _ | _
          · rfl
          · exact absurd (hno.mpr he) hx
          · exact absurd (hyes.mpr he) hy
        rw [this]; simp only
        exact app1_spec hplat hS .exists_ hA hut h

theorem clone_u8_ok {v w : alloc.vec.Vec Std.U8}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok w) : w = v := by
  unfold alloc.vec.CloneVec.clone Slice.clone at h
  obtain ⟨l, hl, hP⟩ := spec_exists
    (List.clone_spec (clone := core.clone.CloneU8.clone) (l := v.slice.val) (fun x _ => rfl))
  simp [hl] at h
  subst h
  apply vec_eq_of_val
  simp [hP.1]

include hplat hS in
/-- `open_t` is `openT`, given that `by_schema` is what the Lean schema says (`byTy`). -/
theorem open_t_spec (hA : ArenaOK inst view m wk t)
    (hR : PStoreR view (memOf m wk) t.nodes.val st S) {k : alloc.vec.Vec Std.U8} {u : EntityUID}
    (hk : KeyR k u) {ut : Std.U32} (hut : TR (memOf m wk) t.nodes.val ut.val (Cedarz.PStore.uidT u))
    {tb : input.Table} {fld : alloc.vec.Vec Std.U8} {byTy : Option Bool}
    (hby : ∀ o, input.by_schema st k tb fld = ok o → o = byTy)
    {lop : Cedarz.Op} {args : List Term} {app : term.Node}
    (happ : NodeR (memOf m wk) (TR (memOf m wk) t.nodes.val) app (.app lop args))
    {r : Std.U32} {t' : term.Terms I}
    (h : input.open_t inst m wk t st k ut tb fld app = ok (r, t')) :
    Built inst view m wk t t' r (S.openT u byTy lop args) := by
  unfold input.open_t at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have e := hby o ho; subst e
  unfold Cedarz.PStore.openT
  cases o with
  | none => simp only at h ⊢; exact hA.intern hplat hS happ h
  | some b =>
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      exact Built.refl hA hA.false'
    · simp only [↓reduceIte] at h ⊢
      exact exists_t_spec hplat hS hA hR hk hut h

include hplat hS in
/-- `entry_t` is `entryT`, given that `listed` and `tbl_open` on the entity of `u` are the Lean
    `listed` and `isOpen`, `by_schema` is `byTy`, and `app` is the term of the read. -/
theorem entry_t_spec (hA : ArenaOK inst view m wk t)
    (hR : PStoreR view (memOf m wk) t.nodes.val st S) {k : alloc.vec.Vec Std.U8} {u : EntityUID}
    (hk : KeyR k u) {ut : Std.U32} (hut : TR (memOf m wk) t.nodes.val ut.val (Cedarz.PStore.uidT u))
    {tb : input.Table} {fld : alloc.vec.Vec Std.U8} {listed isOpen : Cedarz.PEntity → Bool}
    {byTy : Option Bool} {lop : Cedarz.Op} {args : List Term} {app : term.Node}
    (hl : ∀ p e, EntR (memOf m wk) t.nodes.val p u e → ∀ b, input.listed p tb fld = ok b →
      b = listed e)
    (ho : ∀ p e, EntR (memOf m wk) t.nodes.val p u e → ∀ b, input.tbl_open p tb = ok b →
      b = isOpen e)
    (hby : ∀ o, input.by_schema st k tb fld = ok o → o = byTy)
    (happ : NodeR (memOf m wk) (TR (memOf m wk) t.nodes.val) app (.app lop args))
    {r : Std.U32} {t' : term.Terms I}
    (h : input.entry_t inst m wk t st k ut tb fld app = ok (r, t')) :
    Built inst view m wk t t' r (S.entryT u listed isOpen byTy lop args) := by
  unfold input.entry_t at h
  obtain ⟨⟨found, ex, l, o⟩, hef, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  unfold input.entry_facts at hef
  obtain ⟨oj, hoj, hef⟩ := bind_eq_ok.mp hef
  have hf := find_spec hS hR hk hoj
  unfold Cedarz.PStore.entryT
  cases oj with
  | none =>
    simp only at hf hef
    simp only [ok.injEq, Prod.mk.injEq] at hef
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hef
    rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [← hR.isOpen]
    split at h
    · rename_i hop; simp only [hop, ↓reduceIte]
      exact open_t_spec hplat hS hA hR hk hut hby happ h
    · rename_i hop; simp only [hop, Bool.false_eq_true, ↓reduceIte]
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact Built.refl hA hA.false'
  | some j =>
    simp only at hf hef
    obtain ⟨hj, e, hfe, hE⟩ := hf
    rw [index_ok _ _ hj, bind_ok] at hef
    obtain ⟨b1, hb1, hef⟩ := bind_eq_ok.mp hef
    obtain ⟨b2, hb2, hef⟩ := bind_eq_ok.mp hef
    simp only [ok.injEq, Prod.mk.injEq] at hef
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hef
    have el := hl _ _ hE _ hb1
    have eo := ho _ _ hE _ hb2
    rw [hfe]; simp only [↓reduceIte] at h ⊢
    have hno := hE.ex.no
    by_cases hx : (st.ents.val[j.val]).exists = input.EX_NO
    · simp only [hx, ↓reduceIte] at h
      have : (e.exists? == some false) = true := by simp [hno.mp hx]
      simp only [this, ↓reduceIte]
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact Built.refl hA hA.false'
    · simp only [hx, ↓reduceIte] at h
      have : (e.exists? == some false) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact fun e' => hx (hno.mpr e')
      simp only [this, Bool.false_eq_true, ↓reduceIte, ← el, ← eo]
      split at h
      · rename_i hl1; simp only [hl1, ↓reduceIte]
        exact exists_t_spec hplat hS hA hR hk hut h
      · rename_i hl1; simp only [hl1, Bool.false_eq_true, ↓reduceIte]
        split at h
        · rename_i ho1; simp only [ho1, ↓reduceIte]
          exact open_t_spec hplat hS hA hR hk hut hby happ h
        · rename_i ho1; simp only [ho1, Bool.false_eq_true, ↓reduceIte]
          simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact Built.refl hA hA.false'

include hplat hS in
theorem has_attr_t_spec (hA : ArenaOK inst view m wk t)
    (hR : PStoreR view (memOf m wk) t.nodes.val st S) {k : alloc.vec.Vec Std.U8} {u : EntityUID}
    (hk : KeyR k u) {ut : Std.U32} (hut : TR (memOf m wk) t.nodes.val ut.val (Cedarz.PStore.uidT u))
    {a : alloc.vec.Vec Std.U8} {an : String} (ha : BytesR a an) {r : Std.U32} {t' : term.Terms I}
    (h : input.has_attr_t inst m wk t st k ut a = ok (r, t')) :
    Built inst view m wk t t' r (S.hasAttrT u an) := by
  unfold input.has_attr_t at h
  obtain ⟨a', ha', h⟩ := bind_eq_ok.mp h
  have e := clone_u8_ok ha'; subst e
  obtain ⟨v, hv, h2⟩ := bind_eq_ok.mp h
  refine entry_t_spec hplat hS hA hR hk hut ?_ ?_ (fun o ho => by_schema_attrs hR.schema hk ha ho)
    (.app _ _ v [_] (.hasAttr _ an ha) (by rw [one_ok hv]; exact .cons hut .nil)) h2
  · intro p e hE b hb
    simp only [input.listed] at hb
    exact has_field_ok ha hE.attrs hb
  · intro p e hE b hb
    simp only [input.tbl_open, ok.injEq] at hb; rw [← hb]; exact hE.attrsOpen

include hplat hS in
theorem has_tag_t_spec (hA : ArenaOK inst view m wk t)
    (hR : PStoreR view (memOf m wk) t.nodes.val st S) {k : alloc.vec.Vec Std.U8} {u : EntityUID}
    (hk : KeyR k u) {ut : Std.U32} (hut : TR (memOf m wk) t.nodes.val ut.val (Cedarz.PStore.uidT u))
    {s : alloc.vec.Vec Std.U8} {sn : String} (hs : BytesR s sn) {kt : Std.U32}
    (hkt : TR (memOf m wk) t.nodes.val kt.val (.lit (.prim (.string sn))))
    {r : Std.U32} {t' : term.Terms I}
    (h : input.has_tag_t inst m wk t st k ut s kt = ok (r, t')) :
    Built inst view m wk t t' r (S.hasTagT u sn) := by
  unfold input.has_tag_t at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
  refine entry_t_spec hplat hS hA hR hk hut ?_ ?_ (fun o ho => by_schema_tags hR.schema hk ho)
    (.app _ _ v [_, _] .hasTag (by rw [two_ok hv]; exact .cons hut (.cons hkt .nil))) h
  · intro p e hE b hb
    simp only [input.listed] at hb
    exact has_field_ok hs hE.tags hb
  · intro p e hE b hb
    simp only [input.tbl_open, ok.injEq] at hb; rw [← hb]; exact hE.tagsOpen

include hplat hS in
theorem in_t_spec (hA : ArenaOK inst view m wk t)
    (hR : PStoreR view (memOf m wk) t.nodes.val st S) {k : alloc.vec.Vec Std.U8} {u : EntityUID}
    (hk : KeyR k u) {ut : Std.U32} (hut : TR (memOf m wk) t.nodes.val ut.val (Cedarz.PStore.uidT u))
    {kv : alloc.vec.Vec Std.U8} {v : EntityUID} (hkv : KeyR kv v) {vt : Std.U32}
    (hvt : TR (memOf m wk) t.nodes.val vt.val (Cedarz.PStore.uidT v))
    {r : Std.U32} {t' : term.Terms I}
    (h : input.in_t inst m wk t st k ut kv vt = ok (r, t')) :
    Built inst view m wk t t' r (S.inT u v) := by
  unfold input.in_t at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
  have hbv := spec_ok_imp (vbytes_eq_spec _ _) hb
  have hiff := KeyR.eq_iff hk hkv
  unfold Cedarz.PStore.inT
  split at h
  · rename_i hbt
    have : (u == v) = true := by simp [hiff.mp (hbv.mp hbt)]
    simp only [this, ↓reduceIte]
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact Built.refl hA hA.true'
  · rename_i hbf
    have : (u == v) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; exact fun e => hbf (hbv.mpr (hiff.mpr e))
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨w, hw, h⟩ := bind_eq_ok.mp h
    refine entry_t_spec hplat hS hA hR hk hut ?_ ?_ (fun o ho => by_schema_anc hR.schema hk hkv ho)
      (.app _ _ w [_, _] .mem (by rw [two_ok hw]; exact .cons hut (.cons hvt .nil))) h
    · intro p e hE b hb
      simp only [input.listed] at hb
      exact has_key_ok hkv hE.anc hb
    · intro p e hE b hb
      simp only [input.tbl_open, ok.injEq] at hb; rw [← hb]; exact hE.ancOpen

include hS in
/-- `entry_val` on the attributes or the tags of `u`. -/
theorem entry_val_spec (hR : PStoreR view (memOf m wk) t.nodes.val st S) {k : alloc.vec.Vec Std.U8}
    {u : EntityUID} (hk : KeyR k u) {fld : alloc.vec.Vec Std.U8} {nm : String} (hn : BytesR fld nm)
    {tags : Bool} {r : Option Std.U32}
    (h : input.entry_val inst st k (if tags then .Tags else .Attrs) fld = ok r) :
    match r with
    | some x => ∃ tm, (S.ents.find? u).bind (fun e =>
        ((if tags then e.tags else e.attrs).find? (·.1 == nm)).map (·.2)) = some tm ∧
        TR (memOf m wk) t.nodes.val x.val tm
    | none => (S.ents.find? u).bind (fun e =>
        ((if tags then e.tags else e.attrs).find? (·.1 == nm)).map (·.2)) = none := by
  unfold input.entry_val at h
  obtain ⟨oj, hoj, h⟩ := bind_eq_ok.mp h
  have hf := find_spec hS hR hk hoj
  cases oj with
  | none =>
    simp only [ok.injEq] at h; subst h
    simp only at hf; simp [hf]
  | some j =>
    simp only at hf h
    obtain ⟨hj, e, hfe, hE⟩ := hf
    rw [hfe]; simp only [Option.bind_some]
    cases tags
    · simp only [Bool.false_eq_true, ↓reduceIte, index_ok _ _ hj, bind_ok] at h ⊢
      have := find_field_ok hn hE.attrs h
      cases r <;> simpa [FieldFound] using this
    · simp only [↓reduceIte, index_ok _ _ hj, bind_ok] at h ⊢
      have := find_field_ok hn hE.tags h
      cases r <;> simpa [FieldFound] using this

include hplat hS in
theorem attr_t_spec (hA : ArenaOK inst view m wk t)
    (hR : PStoreR view (memOf m wk) t.nodes.val st S) {k : alloc.vec.Vec Std.U8} {u : EntityUID}
    (hk : KeyR k u) {ut : Std.U32} (hut : TR (memOf m wk) t.nodes.val ut.val (Cedarz.PStore.uidT u))
    {a : alloc.vec.Vec Std.U8} {an : String} (ha : BytesR a an) {r : Std.U32} {t' : term.Terms I}
    (h : input.attr_t inst m wk t st k ut a = ok (r, t')) :
    Built inst view m wk t t' r (S.attrT u an) := by
  unfold input.attr_t at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have hv := entry_val_spec (tags := false) hS hR hk ha ho
  unfold Cedarz.PStore.attrT
  cases o with
  | none =>
    simp only at hv h
    simp only [Bool.false_eq_true, ↓reduceIte] at hv
    rw [hv]; simp only
    obtain ⟨a', ha', h2⟩ := bind_eq_ok.mp h
    have e := clone_u8_ok ha'; subst e
    exact app1_spec hplat hS (.getAttr _ an ha) hA hut h2
  | some x =>
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨tm, htm, hx⟩ := hv
    simp only [Bool.false_eq_true, ↓reduceIte] at htm
    rw [htm]
    exact Built.refl hA hx

include hplat hS in
theorem tag_t_spec (hA : ArenaOK inst view m wk t)
    (hR : PStoreR view (memOf m wk) t.nodes.val st S) {k : alloc.vec.Vec Std.U8} {u : EntityUID}
    (hk : KeyR k u) {ut : Std.U32} (hut : TR (memOf m wk) t.nodes.val ut.val (Cedarz.PStore.uidT u))
    {s : alloc.vec.Vec Std.U8} {sn : String} (hs : BytesR s sn) {kt : Std.U32}
    (hkt : TR (memOf m wk) t.nodes.val kt.val (.lit (.prim (.string sn))))
    {r : Std.U32} {t' : term.Terms I}
    (h : input.tag_t inst m wk t st k ut s kt = ok (r, t')) :
    Built inst view m wk t t' r (S.tagT u sn) := by
  unfold input.tag_t at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have hv := entry_val_spec (tags := true) hS hR hk hs ho
  unfold Cedarz.PStore.tagT
  cases o with
  | none =>
    simp only at hv h
    simp only [↓reduceIte] at hv
    rw [hv]; simp only
    exact app2_spec hplat hS .getTag hA hut hkt h
  | some x =>
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨tm, htm, hx⟩ := hv
    simp only [↓reduceIte] at htm
    rw [htm]
    exact Built.refl hA hx

include hS in
/-- `open_k` is what `open_t` builds for an ancestor, read as a boolean: the schema never says
    that a UID is an ancestor (`ancBy_ne_true`). -/
theorem open_k_spec (hR : PStoreR view (memOf m wk) t.nodes.val st S) {k : alloc.vec.Vec Std.U8}
    {u : EntityUID} (hk : KeyR k u) {kv : alloc.vec.Vec Std.U8} {v : EntityUID} (hkv : KeyR kv v)
    {args : List Term} {r : Option Bool} (h : input.open_k inst st k kv = ok r) :
    r = (S.openT u (S.schema.bind (Cedarz.ancBy · u.ty v.ty)) .inuids args).asBool? := by
  unfold input.open_k at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have e := by_schema_anc hR.schema hk hkv ho
  unfold Cedarz.PStore.openT
  rw [← e]
  cases o with
  | none => simp only [ok.injEq] at h; subst h; rfl
  | some b =>
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; rfl
    · exfalso
      cases hs : S.schema with
      | none => rw [hs] at e; simp at e
      | some cs =>
        rw [hs] at e
        exact Cedarz.Thm.ancBy_ne_true (by simpa using e.symm)

include hS in
/-- `in_k` is what `in_t` builds, read as a boolean. -/
theorem in_k_spec (hR : PStoreR view (memOf m wk) t.nodes.val st S) {k : alloc.vec.Vec Std.U8}
    {u : EntityUID} (hk : KeyR k u) {kv : alloc.vec.Vec Std.U8} {v : EntityUID} (hkv : KeyR kv v)
    {r : Option Bool} (h : input.in_k inst st k kv = ok r) : r = (S.inT u v).asBool? := by
  unfold input.in_k at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
  have hbv := spec_ok_imp (vbytes_eq_spec _ _) hb
  have hiff := KeyR.eq_iff hk hkv
  unfold Cedarz.PStore.inT
  split at h
  · rename_i hbt
    have : (u == v) = true := by simp [hiff.mp (hbv.mp hbt)]
    simp only [this, ↓reduceIte]
    simp only [ok.injEq] at h; subst h; rfl
  · rename_i hbf
    have : (u == v) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; exact fun e => hbf (hbv.mpr (hiff.mpr e))
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨⟨found, ex, l, o⟩, hef, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    unfold input.entry_facts at hef
    obtain ⟨oj, hoj, hef⟩ := bind_eq_ok.mp hef
    have hf := find_spec (nodes := t.nodes.val) (M := memOf m wk) hS hR hk hoj
    unfold Cedarz.PStore.entryT
    cases oj with
    | none =>
      simp only at hf hef
      simp only [ok.injEq, Prod.mk.injEq] at hef
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hef
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [← hR.isOpen]
      split at h
      · rename_i hop; simp only [hop, ↓reduceIte]; exact open_k_spec hS hR hk hkv h
      · rename_i hop; simp only [hop, Bool.false_eq_true, ↓reduceIte]
        simp only [ok.injEq] at h; subst h; rfl
    | some j =>
      simp only at hf hef
      obtain ⟨hj, e, hfe, hE⟩ := hf
      rw [index_ok _ _ hj, bind_ok] at hef
      obtain ⟨b1, hb1, hef⟩ := bind_eq_ok.mp hef
      obtain ⟨b2, hb2, hef⟩ := bind_eq_ok.mp hef
      simp only [ok.injEq, Prod.mk.injEq] at hef
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hef
      simp only [input.listed] at hb1
      have el := has_key_ok hkv hE.anc hb1
      simp only [input.tbl_open, ok.injEq] at hb2
      rw [hfe]; simp only [↓reduceIte] at h ⊢
      have hno := hE.ex.no
      have hyes := hE.ex.yes
      by_cases hx : (st.ents.val[j.val]).exists = input.EX_NO
      · simp only [hx, ↓reduceIte] at h
        have : (e.exists? == some false) = true := by simp [hno.mp hx]
        simp only [this, ↓reduceIte]
        simp only [ok.injEq] at h; subst h; rfl
      · simp only [hx, ↓reduceIte] at h
        have : (e.exists? == some false) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; exact fun e' => hx (hno.mpr e')
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        subst el
        split at h
        · rename_i hl1
          simp only [hl1, ↓reduceIte]
          unfold Cedarz.PStore.existsT
          rw [hfe]; simp only
          split at h
          · rename_i hy
            rw [hyes.mp hy]; simp only [ok.injEq] at h; subst h; rfl
          · rename_i hy
            have : e.exists? = none := by
              rcases he : e.exists? with _ | _ | _
              · rfl
              · exact absurd (hno.mpr he) hx
              · exact absurd (hyes.mpr he) hy
            rw [this]; simp only [ok.injEq] at h; subst h; rfl
        · rename_i hl1
          simp only [hl1, Bool.false_eq_true, ↓reduceIte]
          rw [← hb2, hE.ancOpen] at h
          split at h
          · rename_i ho1; simp only [ho1, ↓reduceIte]; exact open_k_spec hS hR hk hkv h
          · rename_i ho1; simp only [ho1, Bool.false_eq_true, ↓reduceIte]
            simp only [ok.injEq] at h; subst h; rfl

end Reads

end CedarzProofs
