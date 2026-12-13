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
  CedarxSpec.Thm.VM.StoreWF — well-formedness of the packed store.

  The store's arena is built once by `ofEntities`, which erases every attribute
  and tag value into it with `eraseP`. `eraseP` produces `ValidAt` refs
  (`ArenaWF.eraseP_validAt`), so every ref recorded in the index is `ValidAt` the
  store's arena. `Store.WF` packages that fact; the accessor lemmas below give,
  from `Store.WF`, the `ValidAt` proof the VM needs to copy a store value with
  the total `copyValueWF`.
-/
module

public import CedarxSpec.Exec.Store
public import CedarxSpec.Thm.VM.ArenaWF
import all CedarxSpec.Exec.Store

namespace Cedarx.Packed

open Cedar.Spec

namespace Store

/-- Every attribute and tag ref recorded in the index is a valid value start in
    the store's arena. -/
public def WF (s : Store) : Prop :=
  ∀ e ∈ s.index,
    (∀ kr ∈ e.attrs, ValidAt s.arena kr.2) ∧
    (∀ kr ∈ e.tags,  ValidAt s.arena kr.2)

/-- From `Store.WF`, an attribute ref produced by `attrRef?` is `ValidAt`. -/
public theorem attrRef?_validAt {s : Store} (h : s.WF) {ty eid attr : String} {r : Ref}
    (hr : s.attrRef? ty eid attr = some r) : ValidAt s.arena r := by
  unfold Store.attrRef? at hr
  cases hfind : s.find? ty eid with
  | none => rw [hfind] at hr; simp at hr
  | some e =>
    rw [hfind] at hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨kr, hkr, hsnd⟩ := hr
    -- e ∈ s.index
    have hmem : e ∈ s.index := by
      unfold Store.find? at hfind
      exact Array.mem_of_find?_eq_some hfind
    -- kr ∈ e.attrs
    have hkrmem : kr ∈ e.attrs := Array.mem_of_find?_eq_some hkr
    have := (h e hmem).1 kr hkrmem
    rw [← hsnd]; exact this

/-- From `Store.WF`, a tag ref produced by `tagRef?` is `ValidAt`. -/
public theorem tagRef?_validAt {s : Store} (h : s.WF) {ty eid tag : String} {r : Ref}
    (hr : s.tagRef? ty eid tag = some r) : ValidAt s.arena r := by
  unfold Store.tagRef? at hr
  cases hfind : s.find? ty eid with
  | none => rw [hfind] at hr; simp at hr
  | some e =>
    rw [hfind] at hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨kr, hkr, hsnd⟩ := hr
    have hmem : e ∈ s.index := by
      unfold Store.find? at hfind
      exact Array.mem_of_find?_eq_some hfind
    have hkrmem : kr ∈ e.tags := Array.mem_of_find?_eq_some hkr
    have := (h e hmem).2 kr hkrmem
    rw [← hsnd]; exact this

/-! ### `ofEntities` establishes `Store.WF`

`ofEntities` erases every entity's attrs then tags into one arena via `eraseKVs`,
threading the arena. `eraseP_validAt` (in `ArenaWF`) says each produced ref is
`ValidAt` at the arena it erased into, and `ValidAt.extend` lifts that along any
later extension. `eraseKVs_validAt` packages this per `(key, value)` list;
`ofEntitiesList_extends` records that building the index only grows the arena;
`ofEntitiesList_wf` carries the index-validity invariant through the fold. -/

/-- Erasing a `(key, value)` list extends the arena, unconditionally. -/
public theorem eraseKVs_extends (a : Arena) (kvs : List (String × Value))
    {a' : Arena} {krs : List (String × Ref)}
    (he : Store.eraseKVs a kvs = some (a', krs)) : Extends a a' := by
  induction kvs generalizing a a' krs with
  | nil =>
    unfold Store.eraseKVs at he
    rw [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨ha, _⟩ := he
    rw [ha]; exact Extends.refl a'
  | cons kv kvs ih =>
    obtain ⟨k, v⟩ := kv
    unfold Store.eraseKVs at he
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at he
    obtain ⟨a1, r, hev, a2, rest, her, heq⟩ := he
    rw [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨ha2, _⟩ := heq
    subst ha2
    exact Extends.trans (eraseP_extends a v hev) (ih a1 her)

/-- Erasing a `(key, value)` list extends the arena and makes every produced
    value ref `ValidAt` the result arena. Mirrors `eraseFieldsP_validAt`, but the
    keys are strings (not erased) so only the value ref carries a `ValidAt`. -/
public theorem eraseKVs_validAt (a : Arena) (kvs : List (String × Value))
    {a' : Arena} {krs : List (String × Ref)}
    (he : Store.eraseKVs a kvs = some (a', krs)) (hbound : a'.data.size < UInt32.size) :
    Extends a a' ∧ ∀ kr ∈ krs, ValidAt a' kr.2 := by
  induction kvs generalizing a a' krs with
  | nil =>
    unfold Store.eraseKVs at he
    rw [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨ha, hk⟩ := he
    subst hk
    rw [ha]
    exact ⟨Extends.refl a', by intro kr hkr; simp at hkr⟩
  | cons kv kvs ih =>
    obtain ⟨k, v⟩ := kv
    unfold Store.eraseKVs at he
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at he
    obtain ⟨a1, r, hev, a2, rest, her, heq⟩ := he
    rw [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨ha2, hkrs⟩ := heq
    subst a2; subst krs
    -- a2 is a' ; krs = (k, r) :: rest
    have hirest := ih a1 her hbound
    obtain ⟨hext_rest, hvrest⟩ := hirest
    have hbound1 : a1.data.size < UInt32.size :=
      Nat.lt_of_le_of_lt (Extends.size_le hext_rest) hbound
    have hihead := eraseP_validAt a v hev hbound1
    obtain ⟨hext_head, _, hvalid_head⟩ := hihead
    refine ⟨Extends.trans hext_head hext_rest, ?_⟩
    intro kr hkr
    simp only [List.mem_cons] at hkr
    cases hkr with
    | inl heqkr =>
      subst heqkr
      -- kr = (k, r); ValidAt a1 r, lift to a'
      exact ValidAt.extend hext_rest r hvalid_head
    | inr hmem =>
      exact hvrest kr hmem

/-- Building the index only extends the arena. -/
public theorem ofEntitiesList_extends (a : Arena) (index : Array EntityEntry)
    (es : List (EntityUID × EntityData)) {s : Store}
    (h : Store.ofEntitiesList a index es = some s) : Extends a s.arena := by
  induction es generalizing a index with
  | nil =>
    unfold Store.ofEntitiesList at h
    rw [Option.some.injEq] at h
    subst h
    exact Extends.refl a
  | cons ue es ih =>
    obtain ⟨uid, d⟩ := ue
    unfold Store.ofEntitiesList at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨a1, attrs, ha, a2, tags, ht, hrec⟩ := h
    have hextA : Extends a a1 := eraseKVs_extends a d.attrs.toList ha
    have hextT : Extends a1 a2 := eraseKVs_extends a1 d.tags.toList ht
    have hextRest := ih a2 _ hrec
    exact Extends.trans hextA (Extends.trans hextT hextRest)

/-- Carry index validity through the fold: if every ref already in `index` is
    `ValidAt a`, and the fold from `(a, index)` over `es` returns `s`, then
    `s.WF`. New entries' refs come from `eraseKVs_validAt`; old entries lift via
    `ValidAt.extend` along the arena growth. -/
public theorem ofEntitiesList_wf (a : Arena) (index : Array EntityEntry)
    (es : List (EntityUID × EntityData)) {s : Store}
    (hidx : ∀ e ∈ index,
      (∀ kr ∈ e.attrs, ValidAt a kr.2) ∧ (∀ kr ∈ e.tags, ValidAt a kr.2))
    (h : Store.ofEntitiesList a index es = some s)
    (hsz : s.arena.data.size < UInt32.size) : s.WF := by
  induction es generalizing a index with
  | nil =>
    unfold Store.ofEntitiesList at h
    rw [Option.some.injEq] at h
    subst h
    intro e he
    exact hidx e he
  | cons ue es ih =>
    obtain ⟨uid, d⟩ := ue
    unfold Store.ofEntitiesList at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨a1, attrs, ha, a2, tags, ht, hrec⟩ := h
    -- name the pushed entry and keep its defining equation
    generalize hentry : (⟨encName uid.ty, uid.eid,
        (d.ancestors.toList.map (fun a => (encName a.ty, a.eid))).toArray,
        attrs.toArray, tags.toArray⟩ : EntityEntry) = entry at hrec
    -- the final arena extends a2, so a2 is in range
    have hextRest : Extends a2 s.arena := ofEntitiesList_extends a2 (index.push entry) es hrec
    have hbound2 : a2.data.size < UInt32.size :=
      Nat.lt_of_le_of_lt (Extends.size_le hextRest) hsz
    have hvA := eraseKVs_validAt a d.attrs.toList ha
      (Nat.lt_of_le_of_lt (Extends.size_le (eraseKVs_extends a1 d.tags.toList ht)) hbound2)
    have hextA : Extends a a1 := hvA.1
    have hvT := eraseKVs_validAt a1 d.tags.toList ht hbound2
    have hextT : Extends a1 a2 := hvT.1
    have hextA2 : Extends a a2 := Extends.trans hextA hextT
    -- establish the invariant for (a2, index.push entry)
    have hidx2 : ∀ e ∈ index.push entry,
        (∀ kr ∈ e.attrs, ValidAt a2 kr.2) ∧ (∀ kr ∈ e.tags, ValidAt a2 kr.2) := by
      intro e he
      rw [Array.mem_push] at he
      cases he with
      | inl hold =>
        -- old entry: lift from a to a2
        refine ⟨?_, ?_⟩
        · intro kr hkr; exact ValidAt.extend hextA2 kr.2 ((hidx e hold).1 kr hkr)
        · intro kr hkr; exact ValidAt.extend hextA2 kr.2 ((hidx e hold).2 kr hkr)
      | inr hnew =>
        subst hnew
        refine ⟨?_, ?_⟩
        · intro kr hkr
          rw [← hentry] at hkr
          have hmem : kr ∈ attrs := (List.mem_toArray).mp hkr
          -- ValidAt a1 kr.2, lift to a2
          exact ValidAt.extend hextT kr.2 (hvA.2 kr hmem)
        · intro kr hkr
          rw [← hentry] at hkr
          have hmem : kr ∈ tags := (List.mem_toArray).mp hkr
          exact hvT.2 kr hmem
    exact ih a2 (index.push entry) hidx2 hrec

/-- `ofEntities` establishes `Store.WF`: every attr/tag ref recorded in the index
    is `ValidAt` the store's arena, provided the final arena fits in a `UInt32`
    offset (so each erasure step's size bound holds, since every intermediate
    arena is a prefix of the final one). -/
public theorem ofEntities_some {es : Entities} {s : Store} (h : Store.ofEntities es = some s) :
    ofEntitiesList {} #[] es.toList = some s ∧ s.arena.data.size < UInt32.size := by
  unfold Store.ofEntities at h
  split at h
  · next s' hs' =>
    split at h
    · next hf => cases h; exact ⟨hs', Arena.fits_lt hf⟩
    · cases h
  · cases h

public theorem ofEntities_wf (es : Entities) (s : Store)
    (h : Store.ofEntities es = some s) : s.WF := by
  obtain ⟨h, hsz⟩ := ofEntities_some h
  refine ofEntitiesList_wf {} #[] es.toList ?_ h hsz
  intro e he; simp at he

end Store

end Cedarx.Packed
