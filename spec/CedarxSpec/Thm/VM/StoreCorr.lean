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

/-
  CedarxSpec.Thm.VM.StoreCorr — the packed store holds the Cedar
  entities.

  `StoreCorr s es`: for every `EntityUID u`, the store entry found under
  `(encName u.ty, u.eid)` and the spec entity data `es.find? u` are both absent or
  both present, and when present they agree (`EntryCorr`): the ancestor pairs are
  the encoded ancestors, and the attr/tag tables answer every key lookup (first
  match, as `attrRef?`/`tagRef?` do) exactly when the spec map does, with a ref
  that holds the erased spec value (`VCorr s.arena (erase v) r`).

  The query lemmas (`exists?_eq`, `memUid_eq`, `hasAttr_eq`, `hasTag_eq`,
  `attrRef?_some`, `attrRef?_none`, `tagRef?_some`, `tagRef?_none`,
  `getAttr_missing`, `getTag_missing`) use only `StoreCorr`.

  `ofEntities_corr`: `Store.ofEntities es = some s` gives `StoreCorr s es`,
  parametric in the per-value erasure fact (`herase`) and the arena-extension
  lemma for `VCorr` (`hext`). `ofEntities_storeCorr` instantiates it with
  `eraseP_corr` and `VCorr.extend` (Thm/VM/ValCorrBasic.lean); its hypotheses are
  `EraseNodup` for every attribute and tag value of `es` and the `UInt32` offset
  bound on the final arena. No well-formedness of `es` (or of the attr/tag
  maps) is needed: `Map.find?` is a first-match `List.find?` on `toList`, and
  `ofEntities` keeps the order of `toList` for entities, attrs and tags, so the
  store's first-match lookups hit the same element as the spec's even when a key
  is duplicated.
-/
module

public import CedarxSpec.Exec.Store
public import CedarxSpec.Thm.VM.ValCorrBasic
public import CedarxSpec.Semantics.InstrSem
public import Cedar.Spec.Evaluator
import all CedarxSpec.Exec.Store
import all Cedar.Spec.Evaluator
import all Cedar.Spec.Entities
import all Cedar.Data.Map
import all Cedar.Data.Set
import all CedarxSpec.Thm.VM.ValCorrBasic
import CedarxSpec.Thm.VM.NameEnc
import CedarxSpec.Thm.VM.StoreWF

namespace Cedarx.Packed

open Cedar.Spec
open Cedar.Data
open Cedarx.InstrSem (erase)

/-! ### Definitions -/

/-- First-match lookup of key `k` in a `(key, ref)` table, as in `attrRef?` and
    `tagRef?`. -/
@[expose] public def kvFind (kr : Array (String × Ref)) (k : String) : Option Ref :=
  (kr.find? (fun p => p.1 == k)).map Prod.snd

/-- The `(key, ref)` table `kr` answers every key lookup as the spec map `m`
    does, with a ref holding the erased value. -/
@[expose] public def KVCorr (a : Arena) (kr : Array (String × Ref))
    (m : Map String Value) : Prop :=
  ∀ k, match kvFind kr k, m.find? k with
    | some r, some v => VCorr a (erase v) r
    | none,   none   => True
    | _,      _      => False

/-- A store entry holds the spec entity data. -/
@[expose] public def EntryCorr (a : Arena) (e : EntityEntry) (d : EntityData) : Prop :=
  (∀ u : EntityUID, (encName u.ty, u.eid) ∈ e.ancestors ↔ u ∈ d.ancestors) ∧
  KVCorr a e.attrs d.attrs ∧ KVCorr a e.tags d.tags

/-- The store holds the spec entities. -/
@[expose] public def StoreCorr (s : Store) (es : Entities) : Prop :=
  ∀ u : EntityUID, match s.find? (encName u.ty) u.eid, es.find? u with
    | some e, some d => EntryCorr s.arena e d
    | none,   none   => True
    | _,      _      => False

/-! ### Eliminators -/

public theorem KVCorr.cases {a : Arena} {kr : Array (String × Ref)} {m : Map String Value}
    (h : KVCorr a kr m) (k : String) :
    (kvFind kr k = none ∧ m.find? k = none) ∨
    ∃ r v, kvFind kr k = some r ∧ m.find? k = some v ∧ VCorr a (erase v) r := by
  have hk := h k
  revert hk
  cases kvFind kr k <;> cases m.find? k <;> simp

public theorem StoreCorr.cases {s : Store} {es : Entities} (h : StoreCorr s es) (u : EntityUID) :
    (s.find? (encName u.ty) u.eid = none ∧ es.find? u = none) ∨
    ∃ e d, s.find? (encName u.ty) u.eid = some e ∧ es.find? u = some d ∧
      EntryCorr s.arena e d := by
  have hu := h u
  revert hu
  cases s.find? (encName u.ty) u.eid <;> cases es.find? u <;> simp

/-! ### Query lemmas -/

theorem uid_beq_enc (u₁ u₂ : EntityUID) :
    (encName u₁.ty == encName u₂.ty && u₁.eid == u₂.eid) = (u₁ == u₂) := by
  cases u₁; cases u₂
  apply Bool.eq_iff_iff.mpr
  simp [encName_eq_iff]

theorem kvFind_isSome (kr : Array (String × Ref)) (k : String) :
    (kvFind kr k).isSome = kr.any (fun (k', _) => k' == k) := by
  unfold kvFind
  rw [Option.isSome_map]
  apply Bool.eq_iff_iff.mpr
  rw [Array.find?_isSome, Array.any_eq_true']

theorem map_contains_eq (m : Map String Value) (k : String) :
    m.contains k = (m.find? k).isSome := rfl

public theorem exists?_eq {s : Store} {es : Entities} (h : StoreCorr s es) (u : EntityUID) :
    s.exists? (encName u.ty) u.eid = (es.find? u).isSome := by
  unfold Store.exists?
  rcases h.cases u with ⟨h1, h2⟩ | ⟨e, d, h1, h2, _⟩ <;> simp [h1, h2]

public theorem memUid_eq {s : Store} {es : Entities} (h : StoreCorr s es) (u₁ u₂ : EntityUID) :
    s.memUid (encName u₁.ty) u₁.eid (encName u₂.ty) u₂.eid = inₑ u₁ u₂ es := by
  unfold Store.memUid inₑ Entities.ancestorsOrEmpty
  rw [uid_beq_enc]
  congr 1
  rcases h.cases u₁ with ⟨h1, h2⟩ | ⟨e, d, h1, h2, hc⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    simp only
    apply Bool.eq_iff_iff.mpr
    rw [Array.any_eq_true', Set.contains, List.elem_iff]
    have hanc := hc.1 u₂
    constructor
    · rintro ⟨⟨t, i⟩, hm, hp⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact hanc.mp hm
    · intro hm
      exact ⟨_, hanc.mpr hm, by simp⟩

public theorem hasAttr_eq {s : Store} {es : Entities} (h : StoreCorr s es) (u : EntityUID)
    (a : Attr) :
    s.hasAttr (encName u.ty) u.eid a = (es.attrsOrEmpty u).contains a := by
  unfold Store.hasAttr Entities.attrsOrEmpty
  rcases h.cases u with ⟨h1, h2⟩ | ⟨e, d, h1, h2, hc⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    simp only
    rw [← kvFind_isSome, map_contains_eq]
    rcases hc.2.1.cases a with ⟨k1, k2⟩ | ⟨r, v, k1, k2, _⟩ <;> rw [k1, k2] <;> rfl

public theorem hasTag_eq {s : Store} {es : Entities} (h : StoreCorr s es) (u : EntityUID)
    (t : Tag) :
    s.hasTag (encName u.ty) u.eid t = (es.tagsOrEmpty u).contains t := by
  unfold Store.hasTag Entities.tagsOrEmpty
  rcases h.cases u with ⟨h1, h2⟩ | ⟨e, d, h1, h2, hc⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    simp only
    rw [← kvFind_isSome, map_contains_eq]
    rcases hc.2.2.cases t with ⟨k1, k2⟩ | ⟨r, v, k1, k2, _⟩ <;> rw [k1, k2] <;> rfl

theorem attrRef?_eq_kvFind {s : Store} {ty eid : String} {e : EntityEntry}
    (hf : s.find? ty eid = some e) (a : String) : s.attrRef? ty eid a = kvFind e.attrs a := by
  unfold Store.attrRef?; rw [hf]; rfl

theorem tagRef?_eq_kvFind {s : Store} {ty eid : String} {e : EntityEntry}
    (hf : s.find? ty eid = some e) (t : String) : s.tagRef? ty eid t = kvFind e.tags t := by
  unfold Store.tagRef?; rw [hf]; rfl

theorem getAttr_uid (u : EntityUID) (a : Attr) (es : Entities) :
    getAttr (.prim (.entityUID u)) a es =
      (match es.find? u with
       | some d => d.attrs.findOrErr a .attrDoesNotExist
       | none   => .error .entityDoesNotExist) := by
  cases h : es.find? u <;> simp [getAttr, attrsOf, Entities.attrs, Map.findOrErr, h] <;> rfl

theorem getTag_eq (u : EntityUID) (t : Tag) (es : Entities) :
    getTag u t es =
      (match es.find? u with
       | some d => d.tags.findOrErr t .tagDoesNotExist
       | none   => .error .entityDoesNotExist) := by
  unfold getTag Entities.tags Map.findOrErr
  cases es.find? u <;> rfl

/-- A found attribute ref holds the erased value Cedar's `getAttr` returns. -/
public theorem attrRef?_some {s : Store} {es : Entities} (h : StoreCorr s es) {u : EntityUID}
    {a : Attr} {r : Ref} (hr : s.attrRef? (encName u.ty) u.eid a = some r) :
    ∃ v, getAttr (.prim (.entityUID u)) a es = .ok v ∧ VCorr s.arena (erase v) r := by
  rw [getAttr_uid]
  rcases h.cases u with ⟨h1, _⟩ | ⟨e, d, h1, h2, hc⟩
  · unfold Store.attrRef? at hr; rw [h1] at hr; cases hr
  · rw [attrRef?_eq_kvFind h1] at hr
    rw [h2]
    rcases hc.2.1.cases a with ⟨k1, _⟩ | ⟨r', v, k1, k2, hv⟩
    · rw [k1] at hr; cases hr
    · rw [k1] at hr; cases hr
      exact ⟨v, by simp [Map.findOrErr, k2], hv⟩

/-- An existing entity without the attribute: Cedar raises `attrDoesNotExist`. -/
public theorem attrRef?_none {s : Store} {es : Entities} (h : StoreCorr s es) {u : EntityUID}
    {a : Attr} (hex : s.exists? (encName u.ty) u.eid = true)
    (hr : s.attrRef? (encName u.ty) u.eid a = none) :
    getAttr (.prim (.entityUID u)) a es = .error .attrDoesNotExist := by
  rw [getAttr_uid]
  rcases h.cases u with ⟨h1, _⟩ | ⟨e, d, h1, h2, hc⟩
  · unfold Store.exists? at hex; rw [h1] at hex; cases hex
  · rw [attrRef?_eq_kvFind h1] at hr
    rw [h2]
    rcases hc.2.1.cases a with ⟨_, k2⟩ | ⟨r', v, k1, _, _⟩
    · simp [Map.findOrErr, k2]
    · rw [k1] at hr; cases hr

/-- A found tag ref holds the erased value Cedar's `getTag` returns. -/
public theorem tagRef?_some {s : Store} {es : Entities} (h : StoreCorr s es) {u : EntityUID}
    {t : Tag} {r : Ref} (hr : s.tagRef? (encName u.ty) u.eid t = some r) :
    ∃ v, getTag u t es = .ok v ∧ VCorr s.arena (erase v) r := by
  rw [getTag_eq]
  rcases h.cases u with ⟨h1, _⟩ | ⟨e, d, h1, h2, hc⟩
  · unfold Store.tagRef? at hr; rw [h1] at hr; cases hr
  · rw [tagRef?_eq_kvFind h1] at hr
    rw [h2]
    rcases hc.2.2.cases t with ⟨k1, _⟩ | ⟨r', v, k1, k2, hv⟩
    · rw [k1] at hr; cases hr
    · rw [k1] at hr; cases hr
      exact ⟨v, by simp [Map.findOrErr, k2], hv⟩

/-- An existing entity without the tag: Cedar raises `tagDoesNotExist`. -/
public theorem tagRef?_none {s : Store} {es : Entities} (h : StoreCorr s es) {u : EntityUID}
    {t : Tag} (hex : s.exists? (encName u.ty) u.eid = true)
    (hr : s.tagRef? (encName u.ty) u.eid t = none) :
    getTag u t es = .error .tagDoesNotExist := by
  rw [getTag_eq]
  rcases h.cases u with ⟨h1, _⟩ | ⟨e, d, h1, h2, hc⟩
  · unfold Store.exists? at hex; rw [h1] at hex; cases hex
  · rw [tagRef?_eq_kvFind h1] at hr
    rw [h2]
    rcases hc.2.2.cases t with ⟨_, k2⟩ | ⟨r', v, k1, _, _⟩
    · simp [Map.findOrErr, k2]
    · rw [k1] at hr; cases hr

/-- A missing entity: Cedar's `getAttr` raises `entityDoesNotExist`. -/
public theorem getAttr_missing {s : Store} {es : Entities} (h : StoreCorr s es) {u : EntityUID}
    (hex : s.exists? (encName u.ty) u.eid = false) (a : Attr) :
    getAttr (.prim (.entityUID u)) a es = .error .entityDoesNotExist := by
  rw [exists?_eq h, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hex
  rw [getAttr_uid, hex]

/-- A missing entity: Cedar's `getTag` raises `entityDoesNotExist`. -/
public theorem getTag_missing {s : Store} {es : Entities} (h : StoreCorr s es) {u : EntityUID}
    (hex : s.exists? (encName u.ty) u.eid = false) (t : Tag) :
    getTag u t es = .error .entityDoesNotExist := by
  rw [exists?_eq h, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hex
  rw [getTag_eq, hex]

/-! ### `ofEntities` establishes `StoreCorr` -/

/-- First matches of related lists under predicates that agree on related
    elements are related. -/
theorem ListRel.find? {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ x y, R x y → p x = q y) :
    ∀ {l₁ : List α} {l₂ : List β}, ListRel R l₁ l₂ →
      (l₁.find? p = none ∧ l₂.find? q = none) ∨
      ∃ x y, l₁.find? p = some x ∧ l₂.find? q = some y ∧ R x y
  | [], [], _ => .inl ⟨rfl, rfl⟩
  | x :: xs, y :: ys, hr => by
    simp only [ListRel] at hr
    rw [List.find?_cons, List.find?_cons, hpq x y hr.1]
    cases q y
    · exact ListRel.find? hpq hr.2
    · exact .inr ⟨x, y, rfl, rfl, hr.1⟩
  | [], _ :: _, hr => by simp only [ListRel] at hr
  | _ :: _, [], hr => by simp only [ListRel] at hr

/-- A `(key, ref)` pair holds a `(key, value)` pair. -/
@[expose] public def KVRel (a : Arena) (kr : String × Ref) (kv : String × Value) : Prop :=
  kr.1 = kv.1 ∧ VCorr a (erase kv.2) kr.2

theorem kvCorr_of_forall2 {a : Arena} {krs : List (String × Ref)} {m : Map String Value}
    (h : ListRel (KVRel a) krs m.toList) : KVCorr a krs.toArray m := by
  intro k
  unfold kvFind Map.find?
  rw [List.find?_toArray]
  rcases ListRel.find? (p := fun p => p.1 == k) (q := fun p => match p with | (k', _) => k' == k)
      (fun x y hxy => by rw [hxy.1]) h with ⟨h1, h2⟩ | ⟨x, y, h1, h2, hxy⟩
  · rw [h1, h2]; trivial
  · rw [h1, h2]; exact hxy.2

/-- A store entry holds an `(uid, data)` pair, in the form `ofEntities` builds. -/
def EntryRel (a : Arena) (e : EntityEntry) (ud : EntityUID × EntityData) : Prop :=
  e.ty = encName ud.1.ty ∧ e.eid = ud.1.eid ∧
  e.ancestors = (ud.2.ancestors.toList.map (fun a => (encName a.ty, a.eid))).toArray ∧
  ListRel (KVRel a) e.attrs.toList ud.2.attrs.toList ∧
  ListRel (KVRel a) e.tags.toList ud.2.tags.toList

theorem entryRel_extend
    (hext : ∀ a a' v r, Extends a a' → VCorr a v r → VCorr a' v r) {a a' : Arena} (hx : Extends a a') {e : EntityEntry}
    {ud : EntityUID × EntityData} (h : EntryRel a e ud) : EntryRel a' e ud :=
  have hkv : ∀ x y, KVRel a x y → KVRel a' x y :=
    fun _ _ hxy => ⟨hxy.1, hext _ _ _ _ hx hxy.2⟩
  ⟨h.1, h.2.1, h.2.2.1, ListRel.imp hkv h.2.2.2.1, ListRel.imp hkv h.2.2.2.2⟩

section Build

variable (B : Arena → Prop) (P : Value → Prop)
  (hB : ∀ a a', Extends a a' → B a' → B a)
  (herase : ∀ a v a' r, P v → B a' → eraseP a v = some (a', r) →
    Extends a a' ∧ VCorr a' (erase v) r)
  (hext : ∀ a a' v r, Extends a a' → VCorr a v r → VCorr a' v r)
include hB herase hext

theorem eraseKVs_corr : ∀ (a : Arena) (kvs : List (String × Value)) {a' : Arena}
    {krs : List (String × Ref)}, Store.eraseKVs a kvs = some (a', krs) →
    (∀ kv ∈ kvs, P kv.2) → B a' → ListRel (KVRel a') krs kvs
  | a, [], a', krs, he, _, _ => by
    unfold Store.eraseKVs at he
    cases he; trivial
  | a, (k, v) :: kvs, a', krs, he, hP, hb => by
    unfold Store.eraseKVs at he
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at he
    obtain ⟨a1, r, hev, a2, rest, her, heq⟩ := he
    cases heq
    have hx1 : Extends a1 a' := Store.eraseKVs_extends a1 kvs her
    have hv := herase a v a1 r (hP (k, v) List.mem_cons_self) (hB _ _ hx1 hb) hev
    exact ⟨⟨rfl, hext _ _ _ _ hx1 hv.2⟩,
      eraseKVs_corr a1 kvs her (fun kv hm => hP kv (List.mem_cons_of_mem _ hm)) hb⟩

theorem ofEntitiesList_corr : ∀ (a : Arena) (index : Array EntityEntry)
    (pre es : List (EntityUID × EntityData)) {s : Store},
    Store.ofEntitiesList a index es = some s →
    ListRel (EntryRel a) index.toList pre →
    (∀ ud ∈ es, (∀ kv ∈ ud.2.attrs.toList, P kv.2) ∧ (∀ kv ∈ ud.2.tags.toList, P kv.2)) →
    B s.arena →
    ListRel (EntryRel s.arena) s.index.toList (pre ++ es)
  | a, index, pre, [], s, h, hidx, _, _ => by
    unfold Store.ofEntitiesList at h
    cases h
    simpa using hidx
  | a, index, pre, (uid, d) :: es, s, h, hidx, hP, hb => by
    unfold Store.ofEntitiesList at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨a1, attrs, ha, a2, tags, ht, hrec⟩ := h
    have hxR : Extends a2 s.arena := Store.ofEntitiesList_extends a2 _ es hrec
    have hxT : Extends a1 a2 := Store.eraseKVs_extends a1 d.tags.toList ht
    have hxA : Extends a a1 := Store.eraseKVs_extends a d.attrs.toList ha
    have hb2 : B a2 := hB _ _ hxR hb
    have hb1 : B a1 := hB _ _ hxT hb2
    have hPd := hP (uid, d) List.mem_cons_self
    have hA := eraseKVs_corr B P hB herase hext a d.attrs.toList ha hPd.1 hb1
    have hT := eraseKVs_corr B P hB herase hext a1 d.tags.toList ht hPd.2 hb2
    have hnew : EntryRel a2 ⟨encName uid.ty, uid.eid,
        (d.ancestors.toList.map (fun a => (encName a.ty, a.eid))).toArray,
        attrs.toArray, tags.toArray⟩ (uid, d) :=
      ⟨rfl, rfl, rfl,
        ListRel.imp (fun (x : String × Ref) (y : String × Value) (hxy : KVRel a1 x y) =>
          (⟨hxy.1, hext _ _ _ _ hxT hxy.2⟩ : KVRel a2 x y)) (by simpa using hA),
        by simpa using hT⟩
    have hidx2 := ListRel.append
      (ListRel.imp (fun _ _ hr => entryRel_extend hext (Extends.trans hxA hxT) hr) hidx)
      (show ListRel (EntryRel a2) [_] [(uid, d)] from ⟨hnew, trivial⟩)
    rw [← Array.toList_push] at hidx2
    have := ofEntitiesList_corr a2 _ (pre ++ [(uid, d)]) es hrec hidx2
      (fun ud hm => hP ud (List.mem_cons_of_mem _ hm)) hb
    simpa using this

end Build

theorem ofEntitiesList_acts : ∀ (a : Arena) (index : Array EntityEntry)
    (es : List (EntityUID × EntityData)) {s : Store},
    Store.ofEntitiesList a index es = some s → s.acts = #[]
  | a, index, [], s, h => by
    unfold Store.ofEntitiesList at h
    cases h; rfl
  | a, index, (uid, d) :: es, s, h => by
    unfold Store.ofEntitiesList at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨_, _, _, _, _, _, hrec⟩ := h
    exact ofEntitiesList_acts _ _ es hrec

theorem entryCorr_of_rel {a : Arena} {e : EntityEntry} {ud : EntityUID × EntityData}
    (h : EntryRel a e ud) : EntryCorr a e ud.2 := by
  obtain ⟨_, _, hanc, hA, hT⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro u
    rw [hanc, List.mem_toArray, List.mem_map]
    show _ ↔ u ∈ ud.2.ancestors.elts
    unfold Set.toList
    constructor
    · rintro ⟨w, hw, heq⟩
      simp only [Prod.mk.injEq, encName_eq_iff] at heq
      have : w = u := by cases w; cases u; simp_all
      exact this ▸ hw
    · intro hu; exact ⟨u, hu, rfl⟩
  · have := kvCorr_of_forall2 hA; simpa using this
  · have := kvCorr_of_forall2 hT; simpa using this

/-- With an empty action table, `find?` is the lookup in the index. -/
theorem find?_of_acts_empty {s : Store} (h : s.acts = #[]) (ty eid : String) :
    s.find? ty eid = s.index.find? (fun e => e.ty == ty && e.eid == eid) := by
  unfold Store.find?
  rw [h]
  cases s.index.find? (fun e => e.ty == ty && e.eid == eid) <;> simp

theorem storeCorr_of_rel {s : Store} {es : Entities} (hacts : s.acts = #[])
    (h : ListRel (EntryRel s.arena) s.index.toList es.toList) : StoreCorr s es := by
  intro u
  rw [find?_of_acts_empty hacts]
  unfold Map.find?
  rw [← Array.find?_toList]
  rcases ListRel.find? (p := fun e => e.ty == encName u.ty && e.eid == u.eid)
      (q := fun p => match p with | (k', _) => k' == u)
      (fun x y hxy => by
        simp only; rw [hxy.1, hxy.2.1]; exact uid_beq_enc y.1 u) h
    with ⟨h1, h2⟩ | ⟨x, y, h1, h2, hxy⟩
  · rw [h1, h2]; trivial
  · rw [h1, h2]; exact entryCorr_of_rel hxy

/-- `ofEntities` builds a store that holds the entities.

    `B` is a side condition on arenas closed under taking prefixes (`hB`), e.g.
    `True` or the `UInt32` offset bound `a.data.size < UInt32.size`, required of
    the final arena (`hs`) and available to `herase` at each step's result arena.
    `P` is a side condition on values, required of every attribute and tag value
    of `es` (`hP`). -/
public theorem ofEntities_corr (B : Arena → Prop) (P : Value → Prop)
    (hB : ∀ a a', Extends a a' → B a' → B a)
    (herase : ∀ a v a' r, P v → B a' → eraseP a v = some (a', r) →
      Extends a a' ∧ VCorr a' (erase v) r)
    (hext : ∀ a a' v r, Extends a a' → VCorr a v r → VCorr a' v r)
    {es : Entities} {s : Store}
    (hP : ∀ ud ∈ es.toList,
      (∀ kv ∈ ud.2.attrs.toList, P kv.2) ∧ (∀ kv ∈ ud.2.tags.toList, P kv.2))
    (h : Store.ofEntities es = some s) (hs : B s.arena) : StoreCorr s es := by
  replace h := (Store.ofEntities_some h).1
  apply storeCorr_of_rel (ofEntitiesList_acts {} #[] es.toList h)
  have := ofEntitiesList_corr B P hB herase hext {} #[] [] es.toList h trivial hP hs
  simpa using this

/-- `ofEntities_corr` with `eraseP_corr` for `herase` and `VCorr.extend` for
    `hext`: the store built from `es` holds `es`, if the erased elements inside
    every set of every attribute and tag value are distinct (`EraseNodup`).
    `ofEntities` only succeeds when the final arena fits `UInt32` offsets (the
    bound `eraseP_corr` needs). -/
public theorem ofEntities_storeCorr {es : Entities} {s : Store}
    (hn : ∀ ud ∈ es.toList,
      (∀ kv ∈ ud.2.attrs.toList, EraseNodup kv.2) ∧ (∀ kv ∈ ud.2.tags.toList, EraseNodup kv.2))
    (h : Store.ofEntities es = some s) :
    StoreCorr s es :=
  ofEntities_corr (fun a => a.data.size < UInt32.size) EraseNodup
    (fun _ _ he hb => Nat.lt_of_le_of_lt he.size_le hb)
    (fun _ _ _ _ hp hb he => eraseP_corr hp he hb)
    (fun _ _ v r he hv => VCorr.extend he v r hv) hn h (Store.ofEntities_some h).2

/-- `ofEntities` builds a store with an empty action table. -/
public theorem ofEntities_acts {es : Entities} {s : Store} (h : Store.ofEntities es = some s) :
    s.acts = #[] :=
  ofEntitiesList_acts {} #[] es.toList (Store.ofEntities_some h).1

/-- A store that holds `es` and has an empty action table, given the action table of the
    `(uid, ancestors)` pairs `l`, holds the entities `es'` that answer a UID as `es` does, and
    a UID `es` lacks as the first pair of `l` for it does: the entity with these ancestors and
    no attributes or tags. -/
public theorem storeCorr_withActs {s : Store} {es es' : Entities}
    (l : List (EntityUID × Set EntityUID)) (hs : StoreCorr s es) (hs0 : s.acts = #[])
    (hf : ∀ u, es'.find? u = (es.find? u).or
      ((l.find? (·.1 == u)).map fun p => ⟨Map.empty, p.2, Map.empty⟩)) :
    StoreCorr { s with acts := (l.map fun p => Store.actEntry p.1 p.2).toArray } es' := by
  intro u
  have hu := hs u
  rw [find?_of_acts_empty hs0] at hu
  rw [hf u]
  unfold Store.find?
  simp only
  revert hu
  cases s.index.find? (fun e => e.ty == encName u.ty && e.eid == u.eid) <;>
    cases es.find? u <;> simp only [Option.some_or, Option.none_or, imp_self, false_implies]
  rw [← Array.find?_toList, List.find?_map]
  have hp : ((fun e : EntityEntry => e.ty == encName u.ty && e.eid == u.eid) ∘
      fun p : EntityUID × Set EntityUID => Store.actEntry p.1 p.2) = (·.1 == u) := by
    funext p
    simp only [Function.comp, Store.actEntry]
    exact uid_beq_enc p.1 u
  rw [hp]
  intro _
  cases l.find? (·.1 == u) with
  | none => trivial
  | some p =>
    simp only [Option.map_some]
    refine ⟨?_, ?_, ?_⟩
    · intro v
      simp only [Store.actEntry, List.mem_toArray, List.mem_map]
      show _ ↔ v ∈ p.2.elts
      unfold Set.toList
      constructor
      · rintro ⟨w, hw, heq⟩
        simp only [Prod.mk.injEq, encName_eq_iff] at heq
        have : w = v := by cases w; cases v; simp_all
        exact this ▸ hw
      · intro hv; exact ⟨v, hv, rfl⟩
    · intro k; simp [Store.actEntry, kvFind, Map.empty, Map.find?]
    · intro k; simp [Store.actEntry, kvFind, Map.empty, Map.find?]

end Cedarx.Packed
