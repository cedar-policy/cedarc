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
  CedarxSpec.Exec.SchemaTables — the tables of a compiled schema and the checks
  that run on them (`docs/DESIGN.md` §4.1). The compiler of the tables,
  `compileSchema`, and their encoding are in `CedarcSpec/Exec/SchemaCheck.lean`;
  the tables are here because the runtimes read them: the cedarx kernel checks
  inputs with them, and the symbolic VM (`CedarzSpec`) reads the facts they
  state about entity types.
-/
module

public import Cedar.Spec.Value
public import Cedar.Spec.Entities
public import Cedar.Spec.Request

namespace Cedarc.Schema
open Cedar.Spec Cedar.Data

/-- The eids that make a valid UID of an entity type. -/
public inductive Eids where
  | any
  | oneOf (eids : List String)
deriving Repr, Inhabited, DecidableEq

public inductive Node where
  | boolAny | boolTrue | boolFalse
  | long | string
  /-- A UID of type `ety` with a valid eid (`instanceOfEntityType`). -/
  | entity (ety : EntityType) (eids : Eids)
  | set (elem : Nat)
  /-- Fields sorted by key: key, required, node. -/
  | record (fields : List (Attr × Bool × Nat))
  | decimal | datetime | duration | ipaddr
deriving Repr, Inhabited, DecidableEq

/-- An entity type of `ets`. -/
public structure EntityEntry where
  ety : EntityType
  /-- `isValidEntityEID`: any for a standard type, the eids of an enum. -/
  eids : Eids
  /-- A record node. -/
  attrs : Nat
  /-- An entity node for each allowed ancestor type. -/
  ancestors : List Nat
  tags : Option Nat
deriving Repr, Inhabited

public structure ActionEntry where
  uid : EntityUID
  ancestors : List EntityUID
  /-- An entity node for each allowed principal type. -/
  principals : List Nat
  resources : List Nat
  /-- A record node. -/
  context : Nat
deriving Repr, Inhabited

public structure CompiledSchema where
  nodes : Array Node
  ets : List EntityEntry
  acts : List ActionEntry
deriving Repr, Inhabited

/-! ### Checking -/

public def eidOk : Eids → String → Bool
  | .any, _ => true
  | .oneOf es, e => es.contains e

/-- The fields of a record value, sorted by key, against the fields of a
    record node, sorted by key; `chk i v` checks a field value. -/
public def checkFields (chk : Nat → Value → Bool) :
    List (Attr × Bool × Nat) → List (Attr × Value) → Bool
  | fs, [] => fs.all fun (_, req, _) => !req
  | [], _ :: _ => false
  | (f, req, i) :: fs, (k, v) :: rs =>
    if k == f then chk i v && checkFields chk fs rs
    else if f < k then !req && checkFields chk fs ((k, v) :: rs)
    else false

/-- Is `v` an instance of node `i`? Children have smaller indices than their
    parent, so `fuel = nodes.size` is enough. -/
public def checkValue (ns : Array Node) : Nat → Nat → Value → Bool
  | 0, _, _ => false
  | fuel + 1, i, v =>
    match ns[i]?, v with
    | some .boolAny, .prim (.bool _) => true
    | some .boolTrue, .prim (.bool b) => b
    | some .boolFalse, .prim (.bool b) => !b
    | some .long, .prim (.int _) => true
    | some .string, .prim (.string _) => true
    | some (.entity ety eids), .prim (.entityUID u) => u.ty == ety && eidOk eids u.eid
    | some (.set j), .set s => s.toList.all (checkValue ns fuel j)
    | some (.record fs), .record r => checkFields (checkValue ns fuel) fs r.toList
    | some .decimal, .ext (.decimal _) => true
    | some .datetime, .ext (.datetime _) => true
    | some .duration, .ext (.duration _) => true
    | some .ipaddr, .ext (.ipaddr _) => true
    | _, _ => false

public def chk (cs : CompiledSchema) (i : Nat) (v : Value) : Bool :=
  checkValue cs.nodes cs.nodes.size i v

/-- The request is in an environment of the schema. -/
public def checkRequest (cs : CompiledSchema) (req : Request) : Bool :=
  cs.acts.any fun a =>
    a.uid == req.action &&
    a.principals.any (chk cs · (.prim (.entityUID req.principal))) &&
    a.resources.any (chk cs · (.prim (.entityUID req.resource))) &&
    chk cs a.context (.record req.context)

/-- One entity against its entity type, or against its action. -/
public def checkEntity (cs : CompiledSchema) (uid : EntityUID) (d : EntityData) : Bool :=
  match cs.ets.find? (·.ety == uid.ty) with
  | some e =>
    eidOk e.eids uid.eid &&
    chk cs e.attrs (.record d.attrs) &&
    d.ancestors.toList.all (fun a => e.ancestors.any (chk cs · (.prim (.entityUID a)))) &&
    match e.tags with
    | some t => d.tags.toList.all fun (_, v) => chk cs t v
    | none => d.tags.toList.isEmpty
  | none =>
    d.attrs.toList.isEmpty && d.tags.toList.isEmpty &&
    match cs.acts.find? (·.uid == uid) with
    | some a => d.ancestors.toList == a.ancestors
    | none => false

/-- Every entity conforms, and every action of the schema is an entity. -/
public def checkEntities (cs : CompiledSchema) (es : Entities) : Bool :=
  es.toList.all (fun (u, d) => checkEntity cs u d) && cs.acts.all (es.contains ·.uid)

end Cedarc.Schema
