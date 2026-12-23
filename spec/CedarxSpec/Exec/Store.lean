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
  CedarxSpec.Exec.Store — monomorphic packed entity store.

  Built once from a spec `Entities` map. All attribute, tag, and ancestor values
  are pre-erased into one packed `Arena` (byte buffer, integer offsets); the
  index holds, per entity, the already-split type/eid strings (so lookup is a
  direct `String ==` with no `Name` re-parsing) and arena refs for its data.

  This removes the two per-call costs of the inductive-arena store: it never
  re-erases values at authorization time, and it never calls `String.splitOn`
  to rebuild an `EntityUID`. The hot operations — ancestor membership for `in`,
  attribute and tag lookup — read pre-built tables.
-/
module

public import CedarxSpec.Exec.Arena
public import Cedar.Spec.Entities

namespace Cedarx.Packed

open Cedar.Spec
open Cedar.Data

/-- One entity's pre-erased data. `ty`/`eid` are the split UID strings. -/
public structure EntityEntry where
  ty        : String
  eid       : String
  ancestors : Array (String × String)       -- (type, eid) of each ancestor
  attrs     : Array (String × Ref)           -- attr name → packed value ref
  tags      : Array (String × Ref)           -- tag name → packed value ref
deriving Inhabited

/-- The packed store: the value heap, the entity index, and the action table. `acts` holds
    action entities with no attributes or tags; a UID the index lacks is looked up there. -/
public structure Store where
  arena   : Arena
  index   : Array EntityEntry
  acts    : Array EntityEntry := #[]
deriving Inhabited

namespace Store

/-- Erase a list of `(key, value)` pairs into the arena, left to right, pairing
    each key with the ref its value erased to. Returns the extended arena and the
    in-order `(key, ref)` list, or `none` on the first value that fails to erase.
    This is the structurally-recursive form of the per-entity attr/tag do-loops
    in `ofEntities`: `push`-ing left to right onto an array yields the same array
    as building this list front to back and calling `.toArray`. -/
public def eraseKVs (a : Arena) : List (String × Value) → Option (Arena × List (String × Ref))
  | []          => some (a, [])
  | (k, v) :: kvs => do
      let (a, r)    ← eraseP a v
      let (a, rest) ← eraseKVs a kvs
      some (a, (k, r) :: rest)

/-- Fold over the entity list, erasing each entity's attrs then tags into the
    arena (threaded) and pushing one `EntityEntry`. The `index` accumulator holds
    the entries built so far, in order. Short-circuits to `none` if any value
    fails to erase. -/
public def ofEntitiesList (a : Arena) (index : Array EntityEntry) :
    List (EntityUID × EntityData) → Option Store
  | []            => some { arena := a, index := index }
  | (uid, d) :: es => do
      let (a, attrs) ← eraseKVs a d.attrs.toList
      let (a, tags)  ← eraseKVs a d.tags.toList
      let ancestors := (d.ancestors.toList.map (fun a => (encName a.ty, a.eid))).toArray
      let entry : EntityEntry := {
        ty := encName uid.ty, eid := uid.eid,
        ancestors := ancestors, attrs := attrs.toArray, tags := tags.toArray
      }
      ofEntitiesList a (index.push entry) es

/-- Build the packed store from a spec entity map, erasing every attr/tag value
    into the arena up front. Ancestors are stored as split (type, eid) strings. The
    action table is empty. Returns `none` if any value fails to erase (`eraseP` currently erases every
    value, so this does not happen) or if the arena does not fit `UInt32`
    offsets (`Arena.fits`): the store is then too large to load. -/
public def ofEntities (es : Entities) : Option Store :=
  match ofEntitiesList {} #[] es.toList with
  | some s => if s.arena.fits then some s else none
  | none => none

/-- The entry of an action entity with no attributes or tags, in the form `ofEntities` builds
    for an entity with these ancestors. -/
public def actEntry (uid : EntityUID) (ancestors : Set EntityUID) : EntityEntry :=
  { ty := encName uid.ty, eid := uid.eid,
    ancestors := (ancestors.toList.map (fun a => (encName a.ty, a.eid))).toArray,
    attrs := #[], tags := #[] }

/-- Find an entity's entry by split type/eid in the index, else in the action table. Linear
    scan (entity counts are small). -/
@[inline] public def find? (s : Store) (ty eid : String) : Option EntityEntry :=
  match s.index.find? (fun e => e.ty == ty && e.eid == eid) with
  | some e => some e
  | none => s.acts.find? (fun e => e.ty == ty && e.eid == eid)

/-- `in` membership (reflexive-or-ancestor), matching `Cedar.Spec.inₑ`:
    `(ty,eid)` is in `(aty,aeid)` iff equal, or `aty/aeid` is in its ancestors.
    Missing entity ⇒ no ancestors (ancestorsOrEmpty). -/
@[inline] public def memUid (s : Store) (ty eid aty aeid : String) : Bool :=
  (ty == aty && eid == aeid) ||
  match s.find? ty eid with
  | some e => e.ancestors.any (fun (t, i) => t == aty && i == aeid)
  | none   => false

/-- Attribute ref, or `none` if the entity or attr is absent. -/
@[inline] public def attrRef? (s : Store) (ty eid attr : String) : Option Ref :=
  match s.find? ty eid with
  | some e => (e.attrs.find? (fun (k, _) => k == attr)).map Prod.snd
  | none   => none

/-- Does the entity exist (needed to distinguish attrDoesNotExist from
    entityDoesNotExist in `getAttr`). -/
@[inline] public def exists? (s : Store) (ty eid : String) : Bool :=
  (s.find? ty eid).isSome

/-- `hasAttr` on an entity: uses attrsOrEmpty semantics (missing entity ⇒ no
    attrs ⇒ false), matching the spec. -/
@[inline] public def hasAttr (s : Store) (ty eid attr : String) : Bool :=
  match s.find? ty eid with
  | some e => e.attrs.any (fun (k, _) => k == attr)
  | none   => false

/-- `hasTag`. -/
@[inline] public def hasTag (s : Store) (ty eid tag : String) : Bool :=
  match s.find? ty eid with
  | some e => e.tags.any (fun (k, _) => k == tag)
  | none   => false

/-- Tag ref, or `none`. -/
@[inline] public def tagRef? (s : Store) (ty eid tag : String) : Option Ref :=
  match s.find? ty eid with
  | some e => (e.tags.find? (fun (k, _) => k == tag)).map Prod.snd
  | none   => none

end Store

end Cedarx.Packed
