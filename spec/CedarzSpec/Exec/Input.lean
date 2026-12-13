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
  CedarzSpec.Exec.Input — the partial store and request
  (docs/symbolic-vm-design.md §2.1).

  The concrete store (`CedarxSpec/Exec/Store.lean`) with unknowns: its values
  are terms, which may be holes, and each table of an entity has an open
  flag. A concrete store is a partial store whose values are literals and
  whose flags are unset.

  First version: the values are Cedar values (erased) in terms, not packed
  into an arena with hole tags.

  The store may carry the tables of a compiled schema
  (`CedarxSpec/Exec/SchemaTables.lean`). Where a table is open, they answer
  what holds of every entity of a type: a required attribute is there, an
  attribute the type does not declare is not, a type without tags has none,
  and an ancestor has one of the allowed types (`attrBy`, `tagBy`, `ancBy`).
-/
module

public import CedarzSpec.Exec.Term
public import CedarxSpec.Exec.SchemaTables

namespace Cedarz

open Cedar.Spec Cedar.Data
open Cedarx Cedarx.Packed

/-! ### What a compiled schema says of an entity type

Each answer holds of every entity of the type in a store that passes
`checkEntities`: `some b` is the answer, `none` is no answer. -/

/-- The entry of an entity type, as `checkEntity` finds it. -/
public def tyEntry (cs : Cedarc.Schema.CompiledSchema) (ty : EntityType) :
    Option Cedarc.Schema.EntityEntry :=
  cs.ets.find? (·.ety == ty)

/-- `u has a` for an entity `u` of type `ty` that exists: `true` if `a` is
    required, `false` if the type does not declare it. -/
public def attrBy (cs : Cedarc.Schema.CompiledSchema) (ty : EntityType) (a : Attr) : Option Bool :=
  match tyEntry cs ty with
  | some e =>
    match cs.nodes[e.attrs]? with
    | some (Cedarc.Schema.Node.record fs) =>
      match fs.find? (·.1 == a) with
      | some (_, req, _) => if req then some true else none
      | none => some false
    | _ => none
  | none => none

/-- `u.hasTag k` for an entity `u` of type `ty` that exists: `false` if the
    type has no tags. -/
public def tagBy (cs : Cedarc.Schema.CompiledSchema) (ty : EntityType) : Option Bool :=
  match tyEntry cs ty with
  | some e => if e.tags.isNone then some false else none
  | none => none

/-- Node `i` is an entity node of type `vty`. -/
public def ancHit (ns : Array Cedarc.Schema.Node) (vty : EntityType) (i : Nat) : Bool :=
  match ns[i]? with
  | some (Cedarc.Schema.Node.entity t _) => t == vty
  | _ => false

/-- Is a UID of type `vty` among the ancestors of an entity of type `ty`:
    `false` if `vty` is not an allowed ancestor type. -/
public def ancBy (cs : Cedarc.Schema.CompiledSchema) (ty vty : EntityType) : Option Bool :=
  match tyEntry cs ty with
  | some e => if e.ancestors.any (ancHit cs.nodes vty) then none else some false
  | none => none

/-- One entity of the partial store. `attrs`, `tags` and `ancestors` are the
    listed entries; with the table's open flag, the entity may have others. The
    listed entries hold if the entity exists. -/
public structure PEntity where
  /-- `some true`: the entity exists; `none`: unknown. -/
  exists? : Option Bool := some true
  attrs : List (Attr × Term) := []
  attrsOpen : Bool := false
  tags : List (Tag × Term) := []
  tagsOpen : Bool := false
  ancestors : List EntityUID := []
  ancOpen : Bool := false
deriving Inhabited

/-- The partial store. Without `isOpen`, an entity it does not list does not
    exist; with it, every fact about that entity is unknown, but what
    `schema` says of its type. -/
public structure PStore where
  ents : Map EntityUID PEntity := Map.empty
  isOpen : Bool := false
  schema : Option Cedarc.Schema.CompiledSchema := none
deriving Inhabited

/-- The partial request: each variable is a term. -/
public structure PRequest where
  principal : Term
  action : Term
  resource : Term
  context : Term
deriving Inhabited

public def PRequest.var (r : PRequest) : Var → Term
  | .principal => r.principal
  | .action => r.action
  | .resource => r.resource
  | .context => r.context

/-- The concrete input as a partial one: no hole, no open flag. -/
public def PStore.ofEntities (es : Entities) : PStore :=
  let entry (d : EntityData) : PEntity :=
    { attrs := d.attrs.toList.map (fun (k, v) => (k, .lit (InstrSem.erase v))),
      tags := d.tags.toList.map (fun (k, v) => (k, .lit (InstrSem.erase v))),
      ancestors := d.ancestors.toList }
  { ents := Map.make (es.toList.map fun (uid, d) => (uid, entry d)) }

public def PRequest.ofRequest (req : Request) : PRequest :=
  { principal := .lit (.prim (.entityUID req.principal)),
    action := .lit (.prim (.entityUID req.action)),
    resource := .lit (.prim (.entityUID req.resource)),
    context := .lit (InstrSem.erase (.record req.context)) }

/-! ### Reads of a concrete UID

Each read returns a term: a literal when the store answers it, else the
operator applied to the UID, whose value is the read on the concrete input. -/

namespace PStore

@[inline] public def uidT (u : EntityUID) : Term := .lit (.prim (.entityUID u))

/-- Does `u` exist. -/
public def existsT (s : PStore) (u : EntityUID) : Term :=
  match s.ents.find? u with
  | some e =>
    match e.exists? with
    | some b => Term.bool b
    | none => .app .exists_ [uidT u]
  | none => if s.isOpen then .app .exists_ [uidT u] else Term.bool false

/-- An entry the store does not list, in an open table: what the schema says
    (`byTy`), else the read `op`. `some true` is "there if the entity
    exists". -/
public def openT (s : PStore) (u : EntityUID) (byTy : Option Bool) (op : Op) (args : List Term) :
    Term :=
  match byTy with
  | some true => s.existsT u
  | some false => Term.bool false
  | none => .app op args

/-- A listed entry holds if the entity exists; an unlisted one is absent in a
    closed table, and in an open one what the schema says (`openT`). `op` is
    the read of the entry. -/
public def entryT (s : PStore) (u : EntityUID) (listed : PEntity → Bool) (isOpen : PEntity → Bool)
    (byTy : Option Bool) (op : Op) (args : List Term) : Term :=
  match s.ents.find? u with
  | some e =>
    if e.exists? == some false then Term.bool false
    else if listed e then s.existsT u
    else if isOpen e then s.openT u byTy op args
    else Term.bool false
  | none => if s.isOpen then s.openT u byTy op args else Term.bool false

/-- `u has a`: Cedar's `hasAttr` on an entity (`attrsOrEmpty`). -/
public def hasAttrT (s : PStore) (u : EntityUID) (a : Attr) : Term :=
  s.entryT u (fun e => e.attrs.any (·.1 == a)) (·.attrsOpen) (s.schema.bind (attrBy · u.ty a))
    (.hasatr a) [uidT u]

/-- The value of `u.a`, read where `u` exists and has `a`. -/
public def attrT (s : PStore) (u : EntityUID) (a : Attr) : Term :=
  match (s.ents.find? u).bind (fun e => (e.attrs.find? (·.1 == a)).map (·.2)) with
  | some t => t
  | none => .app (.getatr a) [uidT u]

public def hasTagT (s : PStore) (u : EntityUID) (t : Tag) : Term :=
  s.entryT u (fun e => e.tags.any (·.1 == t)) (·.tagsOpen) (s.schema.bind (tagBy · u.ty)) .hastag
    [uidT u, .lit (.prim (.string t))]

public def tagT (s : PStore) (u : EntityUID) (t : Tag) : Term :=
  match (s.ents.find? u).bind (fun e => (e.tags.find? (·.1 == t)).map (·.2)) with
  | some v => v
  | none => .app .gettag [uidT u, .lit (.prim (.string t))]

/-- `u in v`: Cedar's `inₑ`. -/
public def inT (s : PStore) (u v : EntityUID) : Term :=
  if u == v then Term.bool true
  else s.entryT u (fun e => e.ancestors.contains v) (·.ancOpen) (s.schema.bind (ancBy · u.ty v.ty))
    .inuids [uidT u, uidT v]

end PStore

end Cedarz
