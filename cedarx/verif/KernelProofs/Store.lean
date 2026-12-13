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

import KernelProofs.Rec

/-!
# The entity store of the Rust VM

The Rust VM reads the entity store through the trait `exec.Entities` (`exec.rs`): `entity`
looks up a UID by its key bytes `s[o..o+n]` (`mem::uid_key`), given the address `a` the UID was
read from, and returns an id, `attrs` and
`tags` give the addresses of the attribute and tag records of an id, and `is_ancestor` decides
whether the UID with some key bytes is an ancestor of an id. The Aeneas translation turns the
trait into a structure of Lean functions returning `Result`.

`StoreR m EI ents es` is the hypothesis that the instance `EI` with the store `ents` agrees with
the Cedar entities `es`: on an address of `m` that holds a UID `u` and the key bytes of `u`,
`entity` returns an id when `es` has
`u`, and `none` when it does not; the records of the id hold the erased attributes and tags of
the entity (`OCorr`), and `is_ancestor` decides membership in its ancestors. The function
calls are required to return `ok` only on the key bytes of a UID: the Rust calls them on no
other bytes.

From `StoreR`, `attr_record_uid` proves what `attr_record` returns on a UID
(`AttrR`, Rec.lean), and the attribute instructions follow from the theorems of Rec.lean. The
tag instruction `op_tag` is Cedar's `hasTag`/`getTag` and `op_in` is Cedar's `in` (`inₑ` and
`inₛ`).

`inₛ` returns `typeError` when an element of the set is not a UID, wherever it is; the Rust loop
faults at the first element that is not a UID, and returns `true` at the first element the UID
is in, without looking at the rest. `HasR` relates `typeError` to any result, so the theorem
about `op_in` constrains the Rust only on sets of UIDs.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed
open Cedarx.InstrSem Cedarc.Compiler
open Cedar.Spec
open Cedar.Data

namespace KernelProofs

/-! ### The store hypothesis -/

/-- The bytes `s[o..o+n]` are the key bytes of the UID `u` (`uid_key`):
    `[u32 |ty|][ty][u32 |eid|][eid]` with `ty` the UTF-8 bytes of `encName u.ty`. -/
def KeyAt (s : alloc.vec.Vec Std.U8) (o n : Std.Usize) (u : EntityUID) : Prop :=
  o.val + n.val ≤ s.length ∧ vbytes s o.val n.val = uidKeyBytes (encName u.ty) u.eid

/-- The id `id` of the store is the entity `d`: its attribute and tag records hold the erased
    attributes and tags of `d`, and `is_ancestor` decides the ancestors of `d`. The erased
    records are canonical: their keys are sorted, so `rec_find` can search them. -/
structure EntR (m : Mem) {E : Type} (EI : exec.Entities E) (ents : E) (id : Std.U32)
    (d : EntityData) : Prop where
  attrs : ∃ a, EI.attrs ents id = ok a ∧ Canonical (erase (.record d.attrs)) ∧
    OCorr m (erase (.record d.attrs)) (toU32 a)
  tags : ∃ a, EI.tags ents id = ok a ∧ Canonical (erase (.record d.tags)) ∧
    OCorr m (erase (.record d.tags)) (toU32 a)
  ancestor : ∀ u s o n, KeyAt s o n u →
    ∃ b, EI.is_ancestor ents id s o n = ok b ∧ (b = true ↔ u ∈ d.ancestors)

/-- What `entity` returned for a UID `u`: `none` when `es` does not have `u`, the id of the
    entity of `u` otherwise. -/
def EntOpt (m : Mem) {E : Type} (EI : exec.Entities E) (ents : E) (es : Entities)
    (u : EntityUID) : Option Std.U32 → Prop
  | none => es.find? u = none
  | some id => ∃ d, es.find? u = some d ∧ EntR m EI ents id d

/-- The store `ents`, read through `EI`, is the Cedar entities `es`: on the address `a` of
    a UID `u` in `m` and the key bytes of `u`, `entity` returns `ok (some id)` when
    `es.find? u = some d`, with `id` the entity `d` (`EntR`), and `ok none` when
    `es.find? u = none`. The index ignores the address; `exec.Resolved` answers from it. -/
def StoreR (m : Mem) {E : Type} (EI : exec.Entities E) (ents : E) (es : Entities) : Prop :=
  ∀ (a : Std.U32) u s o n, MCorr m (.prim (.entityUID u)) (toU32 a) → KeyAt s o n u →
    ∃ r, EI.entity ents a s o n = ok r ∧ EntOpt m EI ents es u r

/-! ### The key bytes of a UID in memory -/

section Keys
variable (st rq li wk : alloc.vec.Vec Std.U8)

/-- `uid_key` on the UID `u` held at `x` gives the key bytes of `u`. -/
theorem uid_key_at (hplat : System.Platform.numBits = 64) (x : Std.U32) (o : Std.Usize)
    (u : EntityUID) (ho : o.val = x.val % 2^30)
    (h : MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) (toU32 x)) :
    mem.uid_key (segOf st rq li wk x) o ⦃ p n => KeyAt (segOf st rq li wk x) p n u ⦄ := by
  have hb : o.val < 2^30 := by rw [ho]; exact mod_lt30 x
  simp only [MCorr, MUidAt, Mem.uidKeyLen, Mem.uidTl, Mem.uidEl, seg_ofVecs, off_toU32,
    size_ofVecs, ← ho, bytesAt_toBytes] at h
  obtain ⟨-, r, -, -, e⟩ := h
  apply WP.spec_mono (uid_key_spec hplat _ o hb)
  rintro ⟨p, n⟩ h
  simp only [WP.uncurry'] at h ⊢
  obtain ⟨hp, hn⟩ := h
  have hn' := hn (by simp only [uidTl]; omega)
  simp only [uidTl, uidEl] at hn'
  refine ⟨by rw [hp, hn']; omega, ?_⟩
  simp only [vbytes, hp, hn']
  exact e

end Keys

/-! ### `attr_record` on a UID -/

section AttrUid
variable (st rq li wk : alloc.vec.Vec Std.U8)

/-- `attr_record` on a UID returns the address of the attribute record of
    its entity, or `none` when the store does not have it. -/
theorem attr_record_uid (hplat : System.Platform.numBits = 64) {E : Type}
    (EI : exec.Entities E) (ents : E) (es : Entities)
    (hS : StoreR (Mem.ofVecs st rq li wk) EI ents es)
    (u : EntityUID) (t : Std.U8) (a : Std.U32)
    (hr : RepR (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) t a) :
    exec.attr_record EI st rq li wk ents t a ⦃ r =>
      AttrR (Mem.ofVecs st rq li wk) es (.prim (.entityUID u)) r ⦄ := by
  obtain ⟨ht, ho⟩ := hr
  have hv : valTag (.prim (.entityUID u)) = TAG_UID := rfl
  have hnr : ¬ t = mem.TAG_REC := by
    rw [tag_rec_iff ht, hv]; decide
  have htu : t = mem.TAG_UID := (tag_uid_iff ht).mpr hv
  have ho := ho (.inr hv)
  unfold exec.attr_record
  simp only [hnr, ↓reduceIte]
  simp only [htu, ↓reduceIte]
  step as ⟨s, hs⟩
  step as ⟨i, hi⟩
  subst hs
  step with uid_key_at st rq li wk hplat a i u hi ho as ⟨k, n, hk⟩
  obtain ⟨r, hent, hr⟩ := hS a u _ k n ho hk
  rw [hent]
  simp only [bind_ok]
  cases r with
  | none => simp only [WP.spec_ok]; exact ⟨u, rfl, hr⟩
  | some id =>
    obtain ⟨d, hd, he⟩ := hr
    obtain ⟨ar, har, hc, hoa⟩ := he.attrs
    simp only [har, bind_ok, WP.spec_ok]
    exact ⟨d.attrs, .inr ⟨u, d, rfl, hd, rfl⟩, hc, hoa⟩

/-- With the store, `attr_record` returns `AttrR` on every value. -/
theorem attr_record_store (hplat : System.Platform.numBits = 64) {E : Type}
    (EI : exec.Entities E) (ents : E) (es : Entities)
    (hS : StoreR (Mem.ofVecs st rq li wk) EI ents es) :
    AttrRecOK st rq li wk EI ents es := by
  intro w t a hc hr
  by_cases hu : valTag w = TAG_UID
  · obtain ⟨u, rfl⟩ := valTag_uid hu
    exact attr_record_uid st rq li wk hplat EI ents es hS u t a hr
  · exact attr_record_nonuid st rq li wk EI ents es w t a hc hu hr

end AttrUid

/-! ### The attribute instructions on any cell -/

section Attrs
variable (st rq li wk : alloc.vec.Vec Std.U8)

/-- `attr_record` on a cell. -/
theorem attr_record_cell (hplat : System.Platform.numBits = 64) {E : Type}
    (EI : exec.Entities E) (ents : E) (es : Entities)
    (hS : StoreR (Mem.ofVecs st rq li wk) EI ents es)
    (c : prog.Cell) (v : Value) (hv : Canonical v) (hc : CellO (Mem.ofVecs st rq li wk) v c) :
    exec.attr_record EI st rq li wk ents c.tag (UScalar.cast .U32 c.pay) ⦃ r =>
      AttrR (Mem.ofVecs st rq li wk) es v r ⦄ :=
  attr_record_store st rq li wk hplat EI ents es hS v _ _ hv hc.repR

/-- `op_get_attr` is Cedar's `getAttr`. -/
theorem op_get_attr_store (hplat : System.Platform.numBits = 64) {E : Type}
    (EI : exec.Entities E) (ents : E) (es : Entities)
    (hS : StoreR (Mem.ofVecs st rq li wk) EI ents es)
    (c : prog.Cell) (v : Value) (attr : alloc.vec.Vec Std.U8) (g : Std.U32) (a : Attr)
    (hv : Canonical v) (hc : CellO (Mem.ofVecs st rq li wk) v c)
    (hattr : attr.val.map toU8 = utf8 a) :
    exec.op_get_attr EI st rq li wk ents c attr g ⦃ r =>
      GetR (Mem.ofVecs st rq li wk) (getAttr v a es) r ⦄ :=
  op_get_attr_of st rq li wk hplat EI ents es c v attr g a
    (attr_record_cell st rq li wk hplat EI ents es hS c v hv hc) hattr

/-- `op_has_attr` is Cedar's `hasAttr`. -/
theorem op_has_attr_store (hplat : System.Platform.numBits = 64) {E : Type}
    (EI : exec.Entities E) (ents : E) (es : Entities)
    (hS : StoreR (Mem.ofVecs st rq li wk) EI ents es)
    (c : prog.Cell) (v : Value) (attr : alloc.vec.Vec Std.U8) (a : Attr)
    (hv : Canonical v) (hc : CellO (Mem.ofVecs st rq li wk) v c)
    (hattr : attr.val.map toU8 = utf8 a) :
    exec.op_has_attr EI st rq li wk ents c attr ⦃ r => HasR (hasAttr v a es) r ⦄ :=
  op_has_attr_of st rq li wk hplat EI ents es c v attr a
    (attr_record_cell st rq li wk hplat EI ents es hS c v hv hc) hattr

/-- `op_has_attrs` is Cedar's `hasAttrs`. -/
theorem op_has_attrs_store (hplat : System.Platform.numBits = 64) {E : Type}
    (EI : exec.Entities E) (ents : E) (es : Entities)
    (hS : StoreR (Mem.ofVecs st rq li wk) EI ents es)
    (c : prog.Cell) (v : Value) (hv : Canonical v) (hc : CellO (Mem.ofVecs st rq li wk) v c)
    (chain : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a : Attr) (rest : List Attr)
    (hch : chain.val.map (fun x => x.val.map toU8) = (a :: rest).map utf8) :
    exec.op_has_attrs EI st rq li wk ents c chain ⦃ r =>
      HasR (Cedar.Spec.hasAttrs v a rest es) r ⦄ :=
  op_has_attrs_of st rq li wk hplat EI ents es
    (attr_record_store st rq li wk hplat EI ents es hS) c v hv hc chain a rest hch

end Attrs

/-! ### Tags -/

theorem apply₂_tag_other {op : BinaryOp} (hop : op = .hasTag ∨ op = .getTag) {v1 v2 : Value}
    (h : valTag v1 ≠ TAG_UID ∨ valTag v2 ≠ TAG_STR) (es : Entities) :
    apply₂ op v1 v2 es = .error .typeError := by
  rcases hop with rfl | rfl <;>
  rcases v1 with ⟨p1⟩ | _ | _ | _ <;> rcases v2 with ⟨p2⟩ | _ | _ | _ <;>
  (try cases p1) <;> (try cases p2) <;> simp_all [apply₂, valTag]

theorem cbool_corrO (m : Mem) (b : Bool) :
    exec.cbool b ⦃ c => CellO m (erase (.prim (.bool b))) c ⦄ := by
  unfold exec.cbool
  cases b <;> simp [CellO, CellR, erase, mem.TAG_BOOL]

theorem tag_str_iff {t : Std.U8} {v : Value} (h : toU8 t = valTag v) :
    t = mem.TAG_STR ↔ valTag v = TAG_STR := by
  rw [← h]
  constructor
  · rintro rfl; exact toU8_TAG_STR
  · intro e; exact toU8_inj (e.trans toU8_TAG_STR.symm)

theorem fault_bind {T U : Type} (f : core.result.Result T exec.Stop → Aeneas.Std.Result U) :
    (do let r ← exec.fault T; f r) = f (.Err (.Vm .Fault)) := by simp [exec.fault]

section Tags
variable (st rq li wk : alloc.vec.Vec Std.U8)

/-- `op_tag` with `get` is Cedar's `getTag`, without it Cedar's `hasTag`. -/
theorem op_tag_corr (hplat : System.Platform.numBits = 64) {E : Type}
    (EI : exec.Entities E) (ents : E) (es : Entities)
    (hS : StoreR (Mem.ofVecs st rq li wk) EI ents es)
    {v1 v2 : Value} {c1 c2 : prog.Cell}
    (h1 : CellO (Mem.ofVecs st rq li wk) v1 c1) (h2 : CellO (Mem.ofVecs st rq li wk) v2 c2)
    (get : Bool) :
    exec.op_tag EI st rq li wk ents c1 c2 get ⦃ r =>
      GetR (Mem.ofVecs st rq li wk) (apply₂ (if get then .getTag else .hasTag) v1 v2 es) r ⦄ := by
  have hop : (if get then BinaryOp.getTag else .hasTag) = .hasTag ∨
      (if get then BinaryOp.getTag else .hasTag) = .getTag := by cases get <;> simp
  unfold exec.op_tag exec.need
  by_cases hu : valTag v1 = TAG_UID
  case neg =>
    have : ¬ c1.tag = mem.TAG_UID := fun e => hu ((tag_uid_iff h1.tag).mp e)
    simp only [this, ↓reduceIte, fault_bind, branch_err, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rw [apply₂_tag_other hop (.inl hu)]
    simp [GetR]
  by_cases hs : valTag v2 = TAG_STR
  case neg =>
    have hc1 : c1.tag = mem.TAG_UID := (tag_uid_iff h1.tag).mpr hu
    have : ¬ c2.tag = mem.TAG_STR := fun e => hs ((tag_str_iff h2.tag).mp e)
    simp only [hc1, this, ↓reduceIte, fault_bind, branch_ok, branch_err, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rw [apply₂_tag_other hop (.inr hs)]
    simp [GetR]
  have hc1 : c1.tag = mem.TAG_UID := (tag_uid_iff h1.tag).mpr hu
  have hc2 : c2.tag = mem.TAG_STR := (tag_str_iff h2.tag).mpr hs
  obtain ⟨u, rfl⟩ := valTag_uid hu
  obtain ⟨tg, rfl⟩ := valTag_str hs
  obtain ⟨hp1, hv1⟩ := h1.ref (by simp only [valTag]; decide) (by simp only [valTag]; decide)
  obtain ⟨hp2, hv2⟩ := h2.ref (by simp only [valTag]; decide) (by simp only [valTag]; decide)
  simp only [hc1, hc2, ↓reduceIte, branch_ok, bind_ok, exec.addr_of]
  rw [← toU32_addr hp1] at hv1
  rw [← toU32_addr hp2] at hv2
  generalize UScalar.cast UScalarTy.U32 c1.pay = a1 at hv1 ⊢
  generalize UScalar.cast UScalarTy.U32 c2.pay = a2 at hv2 ⊢
  simp only [OCorr] at hv1 hv2
  have hstr := hv2.2
  simp only [MStrAt, Mem.strLen, seg_ofVecs, off_toU32, size_ofVecs] at hstr
  obtain ⟨hsr, hsb⟩ := hstr
  step as ⟨s1, hs1⟩
  step as ⟨i, hi⟩
  subst hs1
  step with uid_key_at st rq li wk hplat a1 i u hi hv1 as ⟨k1, n1, hk1⟩
  step as ⟨s2, hs2⟩
  step as ⟨i1, hi1⟩
  subst hs2
  have hi1' : i1.val < 2^30 := by rw [hi1]; exact mod_lt30 a2
  step with str_view_spec _ i1 hi1' as ⟨ko, kl, hko, hkl⟩
  have hkl' := hkl (by rw [hi1]; omega)
  have hk : ko.val + kl.val ≤ (segOf st rq li wk a2).length := by rw [hko, hkl', hi1]; omega
  have hkb : vbytes (segOf st rq li wk a2) ko.val kl.val = utf8 tg := by
    rw [vbytes_eq_bytesAt, hko, hkl', hi1, hsb]
  obtain ⟨r, hent, hr⟩ := hS a1 u _ k1 n1 hv1 hk1
  rw [hent]
  simp only [bind_ok]
  cases r with
  | none =>
    simp only [EntOpt] at hr
    cases get
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step with cbool_corrO (Mem.ofVecs st rq li wk) false as ⟨c, hc⟩
      simpa [GetR, apply₂, hasTag, Entities.tagsOrEmpty, hr, Map.contains, find?_empty, erase,
        Canonical] using hc
    · simp [GetR, apply₂, getTag, Entities.tags, Map.findOrErr, hr]
  | some id =>
    obtain ⟨d, hd, he⟩ := hr
    obtain ⟨ta, hta, hct, hot⟩ := he.tags
    dsimp only
    rw [hta]
    simp only [bind_ok]
    step with rec_find_erased_at st rq li wk hplat _ ko kl tg hct hot hk hkb as ⟨o, ho⟩
    cases o with
    | none =>
      cases get
      · simp only [Bool.false_eq_true, ↓reduceIte]
        step with cbool_corrO (Mem.ofVecs st rq li wk) false as ⟨c, hc⟩
        simpa [GetR, apply₂, hasTag, Entities.tagsOrEmpty, hd, Map.contains, ho, erase,
          Canonical] using hc
      · simp [GetR, apply₂, getTag, Entities.tags, Map.findOrErr, hd, ho]
    | some x =>
      obtain ⟨w, hw, hcw, how⟩ := ho
      cases get
      · simp only [Bool.false_eq_true, ↓reduceIte]
        step with cbool_corrO (Mem.ofVecs st rq li wk) true as ⟨c, hc⟩
        simpa [GetR, apply₂, hasTag, Entities.tagsOrEmpty, hd, Map.contains, hw, erase,
          Canonical] using hc
      · simp only [↓reduceIte]
        step with cell_from_ocorr st rq li wk x (erase w) how as ⟨c, hc⟩
        simpa [GetR, apply₂, getTag, Entities.tags, Map.findOrErr, hd, hw, hcw] using hc

end Tags

/-! ### `in` -/

/-- `inₛ` on a set of UIDs. -/
theorem inₛ_uids {u : EntityUID} {vs : List Value} {es : Entities}
    (hall : ∀ x ∈ vs, ∃ u', x = .prim (.entityUID u')) :
    ∃ b, inₛ u (Set.mk vs) es = .ok (.prim (.bool b)) ∧
      (b = true ↔ ∃ u', .prim (.entityUID u') ∈ vs ∧ inₑ u u' es = true) := by
  obtain ⟨us, hus⟩ := List.all_ok_implies_mapM_ok (f := Value.asEntityUID) (xs := vs)
    (fun x hx => by obtain ⟨u', rfl⟩ := hall x hx; exact ⟨u', rfl⟩)
  refine ⟨us.any (inₑ u · es), ?_, ?_⟩
  · simp [inₛ, Set.mapOrErr, Set.elts, hus, Set.any_make]
  · rw [List.any_eq_true]
    constructor
    · rintro ⟨y, hy, hin⟩
      obtain ⟨x, hx, hxy⟩ := List.mapM_ok_implies_all_from_ok hus y hy
      obtain ⟨u', rfl⟩ := hall x hx
      simp only [Value.asEntityUID, Except.ok.injEq] at hxy
      subst hxy
      exact ⟨u', hx, hin⟩
    · rintro ⟨u', hx, hin⟩
      obtain ⟨y, hy, hxy⟩ := List.mapM_ok_implies_all_ok hus _ hx
      simp only [Value.asEntityUID, Except.ok.injEq] at hxy
      subst hxy
      exact ⟨u', hy, hin⟩

/-- `inₛ` on a set with an element that is not a UID is a type error. -/
theorem inₛ_nonuids {u : EntityUID} {vs : List Value} {es : Entities}
    (hn : ¬ ∀ x ∈ vs, ∃ u', x = .prim (.entityUID u')) :
    inₛ u (Set.mk vs) es = .error .typeError := by
  cases hm : vs.mapM Value.asEntityUID with
  | error e => simp [inₛ, Set.mapOrErr, Set.elts, hm]
  | ok us =>
    exfalso; apply hn
    intro x hx
    obtain ⟨y, -, hxy⟩ := List.mapM_ok_implies_all_ok hm x hx
    rcases x with ⟨p⟩ | _ | _ | _
    · cases p <;> simp_all [Value.asEntityUID]
    all_goals simp [Value.asEntityUID] at hxy

theorem apply₂_mem_nonuid {v1 : Value} (h : valTag v1 ≠ TAG_UID) (v2 : Value) (es : Entities) :
    apply₂ .mem v1 v2 es = .error .typeError := by
  rcases v1 with ⟨p1⟩ | _ | _ | _ <;> (try cases p1) <;> simp_all [apply₂, valTag]

theorem apply₂_mem_other {u : EntityUID} {v2 : Value} (h1 : valTag v2 ≠ TAG_UID)
    (h2 : valTag v2 ≠ TAG_SET) (es : Entities) :
    apply₂ .mem (.prim (.entityUID u)) v2 es = .error .typeError := by
  rcases v2 with ⟨p2⟩ | _ | _ | _ <;> (try cases p2) <;> simp_all [apply₂, valTag]

theorem inₑ_false_none {u u' : EntityUID} {es : Entities} (hne : u ≠ u')
    (hn : es.find? u = none) : inₑ u u' es = false := by
  simp [inₑ, hne, Entities.ancestorsOrEmpty, hn, Set.contains, Set.empty, Set.elts]

theorem inₑ_some {u u' : EntityUID} {es : Entities} {d : EntityData} (hne : u ≠ u')
    (hd : es.find? u = some d) : inₑ u u' es = d.ancestors.contains u' := by
  simp [inₑ, hne, Entities.ancestorsOrEmpty, hd]

theorem uid_canonical (u : EntityUID) : Canonical (.prim (.entityUID u)) := by
  simp [Canonical]

section In
variable (st rq li wk : alloc.vec.Vec Std.U8)

/-- `op_in_loop` from `j`: on a set of UIDs, it finds an index `j' ≥ j` whose UID the UID `u`
    is `in`. -/
theorem op_in_loop_spec (hplat : System.Platform.numBits = 64) {E : Type}
    (EI : exec.Entities E) (ents : E) (es : Entities)
    (u : EntityUID) (a1 : Std.U32)
    (hv1 : MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) (toU32 a1))
    (ent : Option Std.U32) (hent : EntOpt (Mem.ofVecs st rq li wk) EI ents es u ent)
    (vs : List Value) (a2 : Std.U32) (o2 : Std.Usize) (n : Std.U32)
    (ho2 : o2.val = a2.val % 2^30)
    (hb : o2.val + 5 + 4 * n.val ≤ (segOf st rq li wk a2).length)
    (hn : n.val = (Mem.ofVecs st rq li wk).count (toU32 a2))
    (hin : ∀ e ∈ (Mem.ofVecs st rq li wk).setElems (toU32 a2),
      OInVals (Mem.ofVecs st rq li wk) vs e)
    (j : Std.U32) :
    exec.op_in_loop EI st rq li wk ents a1 (segOf st rq li wk a1) ent (segOf st rq li wk a2)
      o2 n j ⦃ r => (∀ x ∈ vs, ∃ u', x = .prim (.entityUID u')) →
        ∃ b, r = .Ok b ∧ (b = true ↔ ∃ j', j.val ≤ j' ∧ j' < n.val ∧ ∃ u',
          OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u'))
            ((Mem.ofVecs st rq li wk).setElem (toU32 a2) j') ∧ inₑ u u' es = true) ⦄ := by
  rw [exec.op_in_loop.eq_1]
  split
  · rename_i hjn
    have ho2' : o2.val < 2^30 := by rw [ho2]; exact mod_lt30 a2
    step with set_elem_spec hplat _ o2 j ho2' as ⟨e, he⟩
    have he' : toU32 e = (Mem.ofVecs st rq li wk).setElem (toU32 a2) j.val := by
      rw [setElem_ofVecs, ← ho2]; exact he (by scalar_tac)
    have hmem : (Mem.ofVecs st rq li wk).setElem (toU32 a2) j.val ∈
        (Mem.ofVecs st rq li wk).setElems (toU32 a2) :=
      mem_setElems.mpr ⟨j.val, by scalar_tac, rfl⟩
    obtain ⟨x, hx, hxe⟩ := OInVals_iff.mp (hin _ hmem)
    rw [← he'] at hxe
    step as ⟨se, hse⟩
    step as ⟨oe, hoe⟩
    subst hse
    step as ⟨t, ht, _⟩
    have htx : toU8 t = valTag x := by rw [ht, hoe, ← tag_ofVecs, hxe.tag]
    by_cases hxu : valTag x = TAG_UID
    case neg =>
      have htn : (t != mem.TAG_UID) = true :=
        bne_iff_ne.mpr (fun e => hxu ((tag_uid_iff htx).mp e))
      rw [ite_eq_left htn]
      unfold exec.fault
      simp only [WP.spec_ok]
      intro hall'
      obtain ⟨u', rfl⟩ := hall' x hx
      exact absurd rfl hxu
    have htt : t = mem.TAG_UID := (tag_uid_iff htx).mpr hxu
    obtain ⟨u', rfl⟩ := valTag_uid hxu
    simp only [htt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hxe' : MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u')) (toU32 e) := hxe
    step as ⟨i1, hi1⟩
    step with uid_eq_mcorr hplat st rq li wk a1 e i1 oe u u' hi1 hoe hv1 hxe' as ⟨b, hbe⟩
    have hQj : ∀ u'', OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u''))
        ((Mem.ofVecs st rq li wk).setElem (toU32 a2) j.val) → u'' = u' := by
      intro u'' h''
      rw [← he'] at h''
      have := OCorr.unique (uid_canonical u'') (uid_canonical u') h'' hxe
      simpa using this
    split
    · rename_i hbt
      simp only [WP.spec_ok]
      intro _
      refine ⟨true, rfl, ?_⟩
      simp only [true_iff]
      refine ⟨j.val, le_refl _, by scalar_tac, u', he' ▸ hxe, ?_⟩
      have : u = u' := by simpa using hbe.mp hbt
      simp [inₑ, this]
    rename_i hbf
    have hne : u ≠ u' := fun e => hbf (hbe.mpr (by rw [e]))
    -- the step to `j + 1`, given that `u` is not `in` the UID at `j`
    have hnext : ∀ (ent' : Option Std.U32), EntOpt (Mem.ofVecs st rq li wk) EI ents es u ent' →
        inₑ u u' es = false → ∀ j1 : Std.U32, j1.val = j.val + 1 →
        exec.op_in_loop EI st rq li wk ents a1 (segOf st rq li wk a1) ent' (segOf st rq li wk a2)
          o2 n j1 ⦃ r => (∀ x ∈ vs, ∃ u', x = .prim (.entityUID u')) →
            ∃ b, r = .Ok b ∧ (b = true ↔ ∃ j', j.val ≤ j' ∧ j' < n.val ∧ ∃ u',
              OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u'))
                ((Mem.ofVecs st rq li wk).setElem (toU32 a2) j') ∧ inₑ u u' es = true) ⦄ := by
      intro ent' hent' hinf j1 hj1
      apply WP.spec_mono (op_in_loop_spec hplat EI ents es u a1 hv1 ent' hent' vs a2 o2 n ho2
        hb hn hin j1)
      intro r hr hall
      obtain ⟨b', hr', hb'⟩ := hr hall
      refine ⟨b', hr', ?_⟩
      rw [hb']
      constructor
      · rintro ⟨j', h1, h2, h3⟩; exact ⟨j', by omega, h2, h3⟩
      · rintro ⟨j', h1, h2, u'', h3, h4⟩
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h
          rw [hQj u'' h3, hinf] at h4
          exact absurd h4 (by simp)
        · exact ⟨j', by omega, h2, u'', h3, h4⟩
    cases ent with
    | none =>
      simp only [EntOpt] at hent
      step as ⟨j1, hj1⟩
      exact hnext none hent (inₑ_false_none hne hent) j1 hj1
    | some id =>
      obtain ⟨d, hd, hed⟩ := hent
      have hoe' : oe.val = e.val % 2^30 := hoe
      step with uid_key_at st rq li wk hplat e oe u' hoe' hxe' as ⟨k2, n2, hk2⟩
      obtain ⟨b1, hanc, hb1⟩ := hed.ancestor u' _ k2 n2 hk2
      rw [hanc]
      simp only [bind_ok]
      split
      · rename_i hb1t
        simp only [WP.spec_ok]
        intro _
        refine ⟨true, rfl, ?_⟩
        simp only [true_iff]
        refine ⟨j.val, le_refl _, by scalar_tac, u', he' ▸ hxe, ?_⟩
        rw [inₑ_some hne hd, Set.contains_prop_bool_equiv]
        exact hb1.mp hb1t
      · rename_i hb1f
        step as ⟨j1, hj1⟩
        have hinf : inₑ u u' es = false := by
          rw [inₑ_some hne hd]
          cases hc : d.ancestors.contains u'
          · rfl
          · exact absurd (hb1.mpr (Set.contains_prop_bool_equiv.mp hc)) hb1f
        exact hnext (some id) ⟨d, hd, hed⟩ hinf j1 hj1
  · simp only [WP.spec_ok]
    intro _
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j' h1 h2; scalar_tac
termination_by n.val - j.val
decreasing_by all_goals scalar_decr_tac

/-- `op_in` is Cedar's `in` (`inₑ` on two UIDs, `inₛ` on a UID and a set). -/
theorem op_in_corr (hplat : System.Platform.numBits = 64) {E : Type}
    (EI : exec.Entities E) (ents : E) (es : Entities)
    (hS : StoreR (Mem.ofVecs st rq li wk) EI ents es)
    {v1 v2 : Value} {c1 c2 : prog.Cell} (hcv2 : Canonical v2)
    (h1 : CellO (Mem.ofVecs st rq li wk) v1 c1) (h2 : CellO (Mem.ofVecs st rq li wk) v2 c2) :
    exec.op_in EI st rq li wk ents c1 c2 ⦃ r => HasR (apply₂ .mem v1 v2 es) r ⦄ := by
  unfold exec.op_in exec.need
  by_cases hu : valTag v1 = TAG_UID
  case neg =>
    have : ¬ c1.tag = mem.TAG_UID := fun e => hu ((tag_uid_iff h1.tag).mp e)
    simp only [this, ↓reduceIte, fault_bind, branch_err, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rw [apply₂_mem_nonuid hu]
    simp [HasR]
  have hc1 : c1.tag = mem.TAG_UID := (tag_uid_iff h1.tag).mpr hu
  obtain ⟨u, rfl⟩ := valTag_uid hu
  obtain ⟨hp1, hv1⟩ := h1.ref (by simp only [valTag]; decide) (by simp only [valTag]; decide)
  simp only [hc1, ↓reduceIte, branch_ok, bind_ok, exec.addr_of]
  rw [← toU32_addr hp1] at hv1
  generalize UScalar.cast UScalarTy.U32 c1.pay = a1 at hv1 ⊢
  have hv1' : MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) (toU32 a1) := hv1
  step as ⟨s1, hs1⟩
  step as ⟨i, hi⟩
  subst hs1
  step with uid_key_at st rq li wk hplat a1 i u hi hv1' as ⟨k1, n1, hk1⟩
  obtain ⟨r, hent, hr⟩ := hS a1 u _ k1 n1 hv1' hk1
  by_cases hu2 : valTag v2 = TAG_UID
  · have hc2 : c2.tag = mem.TAG_UID := (tag_uid_iff h2.tag).mpr hu2
    obtain ⟨u2, rfl⟩ := valTag_uid hu2
    obtain ⟨hp2, hv2⟩ := h2.ref (by simp only [valTag]; decide) (by simp only [valTag]; decide)
    simp only [hc2, ↓reduceIte]
    rw [← toU32_addr hp2] at hv2
    generalize UScalar.cast UScalarTy.U32 c2.pay = a2 at hv2 ⊢
    have hv2' : MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u2)) (toU32 a2) := hv2
    step as ⟨s2, hs2⟩
    step as ⟨i1, hi1⟩
    subst hs2
    step with uid_eq_mcorr hplat st rq li wk a1 a2 i i1 u u2 hi hi1 hv1' hv2' as ⟨b, hb⟩
    split
    · rename_i hbt
      have : u = u2 := by simpa using hb.mp hbt
      simp [HasR, apply₂, inₑ, this]
    rename_i hbf
    have hne : u ≠ u2 := fun e => hbf (hb.mpr (by rw [e]))
    rw [hent]
    simp only [bind_ok]
    cases r with
    | none =>
      simp only [EntOpt] at hr
      simp [HasR, apply₂, inₑ_false_none hne hr]
    | some id =>
      obtain ⟨d, hd, hed⟩ := hr
      dsimp only
      step with uid_key_at st rq li wk hplat a2 i1 u2 hi1 hv2' as ⟨k2, n2, hk2⟩
      obtain ⟨b1, hanc, hb1⟩ := hed.ancestor u2 _ k2 n2 hk2
      rw [hanc]
      simp only [bind_ok, WP.spec_ok, HasR, apply₂, inₑ_some hne hd, Value.prim.injEq,
        Prim.bool.injEq]
      apply Bool.eq_iff_iff.mpr
      rw [Set.contains_prop_bool_equiv, hb1]
  have hnu : ¬ c2.tag = mem.TAG_UID := fun e => hu2 ((tag_uid_iff h2.tag).mp e)
  by_cases hs2 : valTag v2 = TAG_SET
  case neg =>
    have hns : ¬ c2.tag = mem.TAG_SET := fun e => hs2 ((tag_set_iff h2).mp e)
    simp only [hnu, hns, ↓reduceIte, exec.fault, WP.spec_ok]
    rw [apply₂_mem_other hu2 hs2]
    simp [HasR]
  have hc2 : c2.tag = mem.TAG_SET := (tag_set_iff h2).mpr hs2
  obtain ⟨vs, rfl⟩ := valTag_set hs2
  obtain ⟨hp2, hv2⟩ := h2.ref (by simp only [valTag]; decide) (by simp only [valTag]; decide)
  rw [ite_eq_right hnu]
  simp only [hc2, ↓reduceIte]
  rw [hent]
  simp only [bind_ok]
  rw [← toU32_addr hp2] at hv2
  generalize UScalar.cast UScalarTy.U32 c2.pay = a2 at hv2 ⊢
  have hv2' := hv2
  simp only [OCorr] at hv2'
  obtain ⟨-, hb, hcnt, -, hall, hin⟩ := hv2'
  rw [size_ofVecs, off_toU32] at hb
  simp only [Canonical] at hcv2
  have hcvs := CanonicalList_iff.mp hcv2.2
  step as ⟨s2, hs2'⟩
  step as ⟨o2, ho2⟩
  subst hs2'
  have ho2' : o2.val < 2^30 := by rw [ho2]; exact mod_lt30 a2
  step as ⟨n, hn⟩
  have e1 : n.val = (Mem.ofVecs st rq li wk).count (toU32 a2) := by
    rw [← toU32_toNat, hn (by omega), ho2]
    simp only [Mem.count, seg_ofVecs, off_toU32]
  apply WP.spec_mono (op_in_loop_spec st rq li wk hplat EI ents es u a1 hv1' r hr vs a2 o2 n ho2
    (by rw [ho2, e1]; omega) e1 hin 0#u32)
  intro res hres
  simp only [apply₂]
  by_cases hallu : ∀ x ∈ vs, ∃ u', x = .prim (.entityUID u')
  · obtain ⟨b', hres', hb'⟩ := hres hallu
    obtain ⟨b, hin', hb⟩ := inₛ_uids (es := es) (u := u) hallu
    rw [hin', hres']
    simp only [HasR, Value.prim.injEq, Prim.bool.injEq]
    apply Bool.eq_iff_iff.mpr
    rw [hb, hb']
    constructor
    · rintro ⟨u', hx, hin2⟩
      obtain ⟨e, he, hxe⟩ := OAllIn_iff.mp hall _ hx
      obtain ⟨j, hj, rfl⟩ := mem_setElems.mp he
      exact ⟨j, Nat.zero_le _, by rw [e1]; exact hj, u', hxe, hin2⟩
    · rintro ⟨j, -, hj, u', hxe, hin2⟩
      obtain ⟨x, hx, hxv⟩ := OInVals_iff.mp
        (hin _ (mem_setElems.mpr ⟨j, by rw [← e1]; exact hj, rfl⟩))
      have := OCorr.unique (hcvs x hx) (uid_canonical u') hxv hxe
      subst this
      exact ⟨u', hx, hin2⟩
  · rw [inₛ_nonuids hallu]
    simp [HasR]

end In

end KernelProofs
