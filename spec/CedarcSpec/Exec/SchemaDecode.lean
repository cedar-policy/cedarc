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
  CedarcSpec.Exec.SchemaDecode — the reference decoder of the compiled schema
  (`.cesc`), the format `encodeSchema` writes (`Exec/SchemaCheck.lean`).

  `decodeSchema b` returns the schema id and the tables. It reads the layout of
  the header comment of `Exec/SchemaCheck.lean` and checks that the magic is
  `CESC`, that the version is `version`, that each entity type is an encoded
  name (`decName`), that the codes of nodes, eids, required bits and tags are
  the ones the writers use, that the order list is `actionOrder` of the
  actions, and that no byte follows. It is structural: it does not check that
  a node index is in range or below its parent (the kernel's `decode_schema`
  does). It inverts `encodeSchema` (`decodeSchema_encodeSchema`,
  `Thm/SchemaDecode.lean`).

  `uidValidIn cs u` is the validity of a slot uid on the tables: `u` has an
  entity type of `cs.ets` and an eid valid for it, or it is an action of
  `cs.acts`. On the tables of a schema it is `slotUIDValid` (`uidValidIn_iff`).
-/
module

public import CedarcSpec.Exec.Read
public import CedarcSpec.Exec.SchemaCheck

namespace Cedarc.Schema
open Cedar.Spec Cedarx.Packed Cedarc.Read

/-- An entity type: a string that is an encoded name. -/
def rdName (b : ByteArray) : R Name := do
  let p ← get
  let s ← str b
  match decName s with
  | some n => pure n
  | none => throw s!"entity type {s} at byte {p} is not an encoded name"

def rdEids (b : ByteArray) : R Eids := do
  match ← u8 b with
  | 0 => pure .any
  | 1 => return .oneOf (← list b (str b))
  | t => throw s!"eids code {t}"

def rdField (b : ByteArray) : R (Attr × Bool × Nat) := do
  let k ← str b
  let r ← match ← u8 b with
    | 0 => pure false
    | 1 => pure true
    | t => throw s!"required bit {t}"
  let i ← u32 b
  pure (k, r, i)

def rdNode (b : ByteArray) : R Node := do
  match ← u8 b with
  | 0 => pure .boolAny
  | 1 => pure .boolTrue
  | 2 => pure .boolFalse
  | 3 => pure .long
  | 4 => pure .string
  | 5 => do let t ← rdName b; return .entity t (← rdEids b)
  | 6 => return .set (← u32 b)
  | 7 => return .record (← list b (rdField b))
  | 8 => pure .decimal
  | 9 => pure .datetime
  | 10 => pure .duration
  | 11 => pure .ipaddr
  | c => throw s!"node code {c}"

def rdEntry (b : ByteArray) : R EntityEntry := do
  let ety ← rdName b
  let eids ← rdEids b
  let attrs ← u32 b
  let ancestors ← list b (u32 b)
  let tags ← match ← u8 b with
    | 0 => pure none
    | 1 => pure (some (← u32 b))
    | t => throw s!"tags code {t}"
  pure { ety, eids, attrs, ancestors, tags }

def rdUid (b : ByteArray) : R EntityUID := do
  let ty ← rdName b
  let eid ← str b
  pure { ty, eid }

def rdAction (b : ByteArray) : R ActionEntry := do
  let uid ← rdUid b
  let ancestors ← list b (rdUid b)
  let principals ← list b (u32 b)
  let resources ← list b (u32 b)
  let context ← u32 b
  pure { uid, ancestors, principals, resources, context }

def rdSchema (b : ByteArray) : R (ByteArray × CompiledSchema) := do
  let m ← bytes b 4
  unless m.data == "CESC".toUTF8.data do throw "not a compiled schema: bad magic"
  let v ← u32 b
  unless v == version do throw s!"compiled schema version {v}, expected {version}"
  let id ← bytes b idSize
  let nodes ← list b (rdNode b)
  let ets ← list b (rdEntry b)
  let acts ← list b (rdAction b)
  let order ← list b (u32 b)
  unless order == actionOrder acts do throw "the action order is not that of the actions"
  atEnd b
  pure (id, { nodes := nodes.toArray, ets, acts })

/-- The schema id and the tables of a `.cesc`. -/
public def decodeSchema (b : ByteArray) : Except String (ByteArray × CompiledSchema) :=
  (rdSchema b).run' 0

/-- Is `u` a valid slot uid for the tables `cs`: an eid of its entity type, or
    an action? -/
public def uidValidIn (cs : CompiledSchema) (u : EntityUID) : Bool :=
  (match cs.ets.find? (·.ety == u.ty) with
   | some e => eidOk e.eids u.eid
   | none => false) ||
  cs.acts.any (·.uid == u)

end Cedarc.Schema
