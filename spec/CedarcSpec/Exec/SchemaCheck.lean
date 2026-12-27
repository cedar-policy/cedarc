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
  CedarcSpec.Exec.SchemaCheck — a schema compiled to tables that check
  requests and entities (`docs/DESIGN.md` §4.1). Prototype.

  `compileSchema schema` turns the types of the schema into a table of type
  nodes (`Node`), children before parents, and the entity types and actions
  into entries that refer to the nodes. Equal types share one node (`intern`);
  without that, a type used in many places, such as a common type, is written
  once per use. The checks then walk a value and a node
  at the same time, so each value is read once:

  * `checkRequest cs req` is meant to be `validateRequest schema req = .ok ()`:
    the request is in some environment of the schema
    (`requestMatchesEnvironment`);
  * `checkEntities cs es` is meant to be `instanceOfSchema es env = .ok ()`
    for an environment `env` of the schema (`entitiesMatchEnvironment`). Every
    environment of a schema has the schema's `ets` and `acts`
    (`Schema.environments`), so the result does not depend on which.

  What is computed at compile time: the valid eids of each entity type
  (`instanceOfEntityType`: any eid for a standard type, else the enum's eids
  and the eids of the actions of that type), the record types as sorted field
  lists with a required bit, and per action the allowed principal and resource
  types and the context type.

  Records are checked by a merge of the value's fields and the type's fields,
  both sorted by key. That agrees with Cedar's `instanceOfType` on records
  whose keys are sorted and distinct (`Map.WellFormed`), which is part of
  `InputsCanonical`; `compileSchema` checks the record types' keys are
  (`keysSorted`). Correctness: `Thm/SchemaCheck.lean` (`checkRequest_iff`,
  `checkEntities_iff`). The kernel's checker (`cedarx/kernel/src/schema.rs`)
  is proved sound against this one (`cedarx/verif`, `CedarxProofs/SchemaCheck.lean`)
  and tested against cedar-policy (`cedarx/tests/schema.rs`).

  `encodeSchema` writes the tables in the format the kernel's `decode_schema`
  reads (`cedarx/kernel/src/schema.rs`):

      cesc   := "CESC" [u32 version = 1] [32 bytes schema id]
                [u32 n] n × node  [u32 n] n × entityEntry  [u32 n] n × action
                [u32 n] n × u32                                   -- actionOrder
      node   := u8 code, operands:
                  0 bool  1 true  2 false  3 long  4 string
                  5 entity: str type, eids
                  6 set: u32 elem
                  7 record: [u32 n] n × (str key, u8 required, u32 node)
                  8 decimal  9 datetime  10 duration  11 ipaddr
      eids   := u8 0 (any) | u8 1 [u32 n] n × str
      entityEntry := str type, eids, u32 attrs, [u32 n] n × u32 node,
                     u8 0 | u8 1 u32 node                          -- tags
      action := str type, str eid, [u32 n] n × (str type, str eid),
                [u32 n] n × u32 node, [u32 n] n × u32 node, u32 context

  Entity types are written as `encName`; a node refers only to nodes of a
  smaller index. The last list is the positions of the actions sorted by their
  keys, by length then bytes (`actionOrder`), which the kernel searches by bisection
  for the action of a request; the checks of this file do not use it. A compiled schema has at
  most `schemaMax` (`2^32 - 1`) bytes: `encodeSchema` fails on a larger result.

  The tables (`CompiledSchema`) and the checks are in
  `CedarxSpec/Exec/SchemaTables.lean`, which the runtimes import.
-/
module

public import Cedar.Validation.Types
public import Cedar.Validation.EnvironmentValidator
public import CedarxSpec.Exec.Arena
public import CedarxSpec.Exec.SchemaTables
public import CedarxSpec.Exec.Wire
public import Std.Data.HashMap

namespace Cedarc.Schema
open Cedar.Spec Cedar.Validation Cedar.Data

public def Eids.hash : Eids → UInt64
  | .any => 0
  | .oneOf es => mixHash 1 (Hashable.hash es)

public def hashEty (t : EntityType) : UInt64 := mixHash (Hashable.hash t.id) (Hashable.hash t.path)

public def Node.hash : Node → UInt64
  | .boolAny => 0 | .boolTrue => 1 | .boolFalse => 2 | .long => 3 | .string => 4
  | .entity t e => mixHash 5 (mixHash (hashEty t) e.hash)
  | .set i => mixHash 6 (Hashable.hash i)
  | .record fs => fs.foldl (fun h (k, r, i) => mixHash h (mixHash (Hashable.hash k)
      (mixHash (Hashable.hash r) (Hashable.hash i)))) 7
  | .decimal => 8 | .datetime => 9 | .duration => 10 | .ipaddr => 11

public instance : Hashable Node := ⟨Node.hash⟩

/-! ### Compilation -/

/-- The valid eids of a UID of type `ety` (`instanceOfEntityType`). -/
public def eidsOf (s : Schema) (ety : EntityType) : Eids :=
  match s.ets.find? ety with
  | some (.standard _) => .any
  | e =>
    let enum := match e with | some (.enum es) => es.toList | _ => []
    .oneOf (enum ++ s.acts.toList.filterMap fun (u, _) => if u.ty == ety then some u.eid else none)

/-- The node table being built, and the position of each node in it. The
    positions are only a hint: `intern` checks them. -/
public structure Tbl where
  nodes : Array Node := #[]
  idx : Std.HashMap Node Nat := {}

/-- The children of `n` have smaller indices than `i`. -/
public def Node.below (i : Nat) : Node → Bool
  | .set j => j < i
  | .record fs => fs.all (·.2.2 < i)
  | _ => true

/-- Append `n`. -/
public def push (t : Tbl) (n : Node) : Tbl × Nat :=
  ({ nodes := t.nodes.push n, idx := t.idx.insert n t.nodes.size }, t.nodes.size)

/-- The index of `n`: that of an equal node already in the table, if its
    children are below it, else a new one. Equal types share their nodes. -/
public def intern (t : Tbl) (n : Node) : Tbl × Nat :=
  match t.idx[n]? with
  | some j => if t.nodes[j]? == some n && n.below j then (t, j) else push t n
  | none => push t n

/-- Are the keys strictly increasing? -/
public def keysSorted {β} : List (Attr × β) → Bool
  | (k₁, _) :: (k₂, b) :: rest => decide (k₁ < k₂) && keysSorted ((k₂, b) :: rest)
  | _ => true

/-- Maximum nesting of a type. -/
public def maxDepth : Nat := 1000

mutual
/-- The node of a type, appended after the nodes of its parts. -/
public def compileType (s : Schema) (ns : Tbl) : Nat → CedarType → Except String (Tbl × Nat)
  | 0, _ => .error "schema: type nested too deeply"
  | _ + 1, .bool .anyBool => .ok (intern ns .boolAny)
  | _ + 1, .bool .tt => .ok (intern ns .boolTrue)
  | _ + 1, .bool .ff => .ok (intern ns .boolFalse)
  | _ + 1, .int => .ok (intern ns .long)
  | _ + 1, .string => .ok (intern ns .string)
  | _ + 1, .entity ety => .ok (intern ns (.entity ety (eidsOf s ety)))
  | _ + 1, .ext .decimal => .ok (intern ns .decimal)
  | _ + 1, .ext .datetime => .ok (intern ns .datetime)
  | _ + 1, .ext .duration => .ok (intern ns .duration)
  | _ + 1, .ext .ipAddr => .ok (intern ns .ipaddr)
  | d + 1, .set t => do
    let (ns, i) ← compileType s ns d t
    .ok (intern ns (.set i))
  | d + 1, .record rty =>
    if keysSorted rty.toList then do
      let (ns, fs) ← compileFields s ns d rty.toList
      .ok (intern ns (.record fs))
    else .error "schema: record type with unsorted keys"

public def compileFields (s : Schema) (ns : Tbl) (d : Nat) :
    List (Attr × QualifiedType) → Except String (Tbl × List (Attr × Bool × Nat))
  | [] => .ok (ns, [])
  | (k, q) :: rest => do
    let (ns, i) ← compileType s ns d q.getType
    let (ns, fs) ← compileFields s ns d rest
    .ok (ns, (k, q.isRequired, i) :: fs)
end

/-- An entity node for each type of `tys`. -/
public def entityNodes (s : Schema) (ns : Tbl) : List EntityType → Tbl × List Nat
  | [] => (ns, [])
  | t :: ts =>
    let (ns, i) := intern ns (.entity t (eidsOf s t))
    let (ns, is) := entityNodes s ns ts
    (ns, i :: is)

/-- The node of the tag type, if any. -/
public def compileTags (s : Schema) (ns : Tbl) :
    Option CedarType → Except String (Tbl × Option Nat)
  | some t => do let (ns, i) ← compileType s ns maxDepth t; pure (ns, some i)
  | none => pure (ns, none)

public def compileEntry (s : Schema) (ns : Tbl) (ety : EntityType) (e : EntitySchemaEntry) :
    Except String (Tbl × EntityEntry) := do
  let (ns, attrs) ← compileType s ns maxDepth (.record e.attrs)
  let (ns, ancestors) := entityNodes s ns e.ancestors.toList
  let (ns, tags) ← compileTags s ns e.tags?
  let eids := match e with | .standard _ => .any | .enum es => .oneOf es.toList
  .ok (ns, { ety, eids, attrs, ancestors, tags })

public def compileAction (s : Schema) (ns : Tbl) (uid : EntityUID) (a : ActionSchemaEntry) :
    Except String (Tbl × ActionEntry) := do
  let (ns, principals) := entityNodes s ns a.appliesToPrincipal.toList
  let (ns, resources) := entityNodes s ns a.appliesToResource.toList
  let (ns, context) ← compileType s ns maxDepth (.record a.context)
  if a.ancestors.wellFormed then
    .ok (ns, { uid, ancestors := a.ancestors.toList, principals, resources, context })
  else .error "schema: the ancestors of an action are not a well-formed set"

public def compileEntries (s : Schema) (ns : Tbl) :
    List (EntityType × EntitySchemaEntry) → Except String (Tbl × List EntityEntry)
  | [] => .ok (ns, [])
  | (ety, e) :: rest => do
    let (ns, x) ← compileEntry s ns ety e
    let (ns, xs) ← compileEntries s ns rest
    .ok (ns, x :: xs)

public def compileActions (s : Schema) (ns : Tbl) :
    List (EntityUID × ActionSchemaEntry) → Except String (Tbl × List ActionEntry)
  | [] => .ok (ns, [])
  | (u, a) :: rest => do
    let (ns, x) ← compileAction s ns u a
    let (ns, xs) ← compileActions s ns rest
    .ok (ns, x :: xs)

/-- The tables of `s`, without the check that `s` is well formed. -/
public def compileTables (s : Schema) : Except String CompiledSchema := do
  let (ns, ets) ← compileEntries s {} s.ets.toList
  let (ns, acts) ← compileActions s ns s.acts.toList
  .ok { nodes := ns.nodes, ets, acts }

/-- A schema is *non-vacuous* when it has at least one request environment: some action of the
    schema applies to some principal type and some resource type. `compileSchema` and the policy
    compilers reject a schema that is not non-vacuous. -/
@[expose] public def NonVacuous (s : Schema) : Prop := s.environments ≠ []

/-- The message of the rejection of a schema with no request environment. -/
public def noEnvironmentError : String :=
  "schema has no request environment: no action applies to a principal type and a resource type"

/-- Compiles a well-formed, non-vacuous schema to its checking tables. -/
public def compileSchema (s : Schema) : Except String CompiledSchema := do
  s.validateWellFormed.mapError (s!"schema is not well formed: {·}")
  if s.environments.isEmpty then throw noEnvironmentError
  compileTables s

/-! ### The schema's action entities

The store a checked run reads need not hold the schema's action entities: the runtime answers a
lookup of an action the store lacks from the action table. `insertActions cs es` is the
entities that run sees: `es`, with the action entity of each action of `cs` that `es` lacks. -/

/-- The action entity of the schema's action `a`: the schema's ancestors, no attributes, no
    tags (cedar-spec's `actionSchemaEntryToEntityData`, `insertActions_eq_cedar`). -/
public def actionData (a : ActionEntry) : EntityData :=
  ⟨Map.empty, Set.make a.ancestors, Map.empty⟩

/-- Insert into `es` the action entity (`actionData`) of each action of `cs` that `es` does not
    contain, at its place in the key order of a well-formed `es` (`List.insertCanonical`). -/
public def insertActions (cs : CompiledSchema) (es : Entities) : Entities :=
  cs.acts.foldl (fun es a =>
    if es.contains a.uid then es
    else Map.mk (es.toList.insertCanonical Prod.fst (a.uid, actionData a)))
    es

/-- Add to the parents of each entity of `es` that is an action of `cs` the schema's ancestors
    of each of them; the attributes, the tags and the other entities are kept. -/
public def closeActions (cs : CompiledSchema) (es : Entities) : Entities :=
  let anc (u : EntityUID) : List EntityUID :=
    match cs.acts.find? (·.uid == u) with
    | some a => a.ancestors
    | none => []
  let close (u : EntityUID) (d : EntityData) : EntityData :=
    if cs.acts.any (·.uid == u) then
      let ps := d.ancestors.toList
      { d with ancestors := Set.make (ps ++ ps.flatMap anc) }
    else d
  Map.mk (es.toList.map fun (u, d) => (u, close u d))

/-! ### Encoding

The writers are those of the compiled policy set (`CedarxSpec/Exec/Wire.lean`): a length or an index
that does not fit in a `u32` is an error, not truncated. -/

open Cedarx.Packed

public def wu32 (b : ByteArray) (n : Nat) : Except String ByteArray :=
  if n < 4294967296 then .ok (pushU32 b n.toUInt32)
  else .error s!"value {n} does not fit in u32"

public def wstr (b : ByteArray) (s : String) : Except String ByteArray := do
  let bs := s.toUTF8
  let b ← wu32 b bs.size
  .ok (pushBytes b bs)

/-- The items of a list, without their count. -/
public def witems {α} (f : ByteArray → α → Except String ByteArray) :
    ByteArray → List α → Except String ByteArray
  | b, [] => .ok b
  | b, x :: xs => do let b ← f b x; witems f b xs

/-- A list: its count, then its items. -/
public def wlist {α} (b : ByteArray) (xs : List α) (f : ByteArray → α → Except String ByteArray) :
    Except String ByteArray := do
  let b ← wu32 b xs.length
  witems f b xs

public def weids (b : ByteArray) : Eids → Except String ByteArray
  | .any => .ok (pushU8 b 0)
  | .oneOf es => wlist (pushU8 b 1) es wstr

public def wfield (b : ByteArray) (f : Attr × Bool × Nat) : Except String ByteArray := do
  let b ← wstr b f.1
  wu32 (pushU8 b (if f.2.1 then 1 else 0)) f.2.2

public def wnode (b : ByteArray) : Node → Except String ByteArray
  | .boolAny => .ok (pushU8 b 0)
  | .boolTrue => .ok (pushU8 b 1)
  | .boolFalse => .ok (pushU8 b 2)
  | .long => .ok (pushU8 b 3)
  | .string => .ok (pushU8 b 4)
  | .entity t e => do let b ← wstr (pushU8 b 5) (encName t); weids b e
  | .set i => wu32 (pushU8 b 6) i
  | .record fs => wlist (pushU8 b 7) fs wfield
  | .decimal => .ok (pushU8 b 8)
  | .datetime => .ok (pushU8 b 9)
  | .duration => .ok (pushU8 b 10)
  | .ipaddr => .ok (pushU8 b 11)

public def wentry (b : ByteArray) (e : EntityEntry) : Except String ByteArray := do
  let b ← wstr b (encName e.ety)
  let b ← weids b e.eids
  let b ← wu32 b e.attrs
  let b ← wlist b e.ancestors wu32
  match e.tags with
  | some t => wu32 (pushU8 b 1) t
  | none => .ok (pushU8 b 0)

public def wuid (b : ByteArray) (u : EntityUID) : Except String ByteArray := do
  let b ← wstr b (encName u.ty)
  wstr b u.eid

public def waction (b : ByteArray) (a : ActionEntry) : Except String ByteArray := do
  let b ← wuid b a.uid
  let b ← wlist b a.ancestors wuid
  let b ← wlist b a.principals wu32
  let b ← wlist b a.resources wu32
  wu32 b a.context

public def version : Nat := 1

/-- The size in bytes of the schema id in the header. -/
public def idSize : Nat := 32

/-- The largest size in bytes of a compiled schema, `2^32 - 1`. -/
public def schemaMax : Nat := 4294967295

/-- Returns the compiled schema `b` if it has at most `schemaMax` bytes, and an error
    otherwise. -/
public def checkSchemaSize (b : ByteArray) : Except String ByteArray :=
  if b.size ≤ schemaMax then .ok b
  else .error s!"a compiled schema of {b.size} bytes, above the limit of {schemaMax} bytes"

/-- If `x` followed by `checkSchemaSize` returns `b`, then `x` returns `b` and `b` has at most
    `schemaMax` bytes. -/
public theorem checkSchemaSize_bind {x : Except String ByteArray} {b : ByteArray}
    (h : (x >>= checkSchemaSize) = .ok b) : x = .ok b ∧ b.size ≤ schemaMax := by
  cases x with
  | error e => cases h
  | ok c =>
    simp only [bind, Except.bind, checkSchemaSize] at h
    split at h
    · rename_i hc; cases h; exact ⟨rfl, hc⟩
    · cases h

/-- `checkSchemaSize` returns its argument `b` when `b` has at most `schemaMax` bytes. -/
public theorem checkSchemaSize_of_le {b : ByteArray} (h : b.size ≤ schemaMax) :
    checkSchemaSize b = .ok b := by
  simp [checkSchemaSize, h]

/-- The key bytes of `u` in the kernel: `[u32 tlen][type][u32 elen][eid]`, as
    `wuid` writes them. -/
public def uidKey (u : EntityUID) : List UInt8 :=
  let t := (encName u.ty).toUTF8
  let e := u.eid.toUTF8
  (pushBytes (pushU32 (pushBytes (pushU32 .empty t.size.toUInt32) t) e.size.toUInt32) e).data.toList

/-- Keys by length, then by bytes: most keys of a schema's actions start with
    the same type, and differ in length, so the kernel decides most
    comparisons without reading them. -/
public def keyLe (a b : List UInt8) : Bool :=
  a.length < b.length || (a.length == b.length && Cedarx.Packed.Wire.bytesLe a b)

/-- The positions of the actions, sorted by their keys (`keyLe`). -/
public def actionOrder (acts : List ActionEntry) : List Nat :=
  let ks := (acts.map (uidKey ·.uid)).toArray
  (List.range acts.length).mergeSort (fun i j => keyLe ks[i]! ks[j]!)

/-- Append the tables: the nodes, the entity entries, the actions and the
    order of the actions. -/
public def encodeTables (b : ByteArray) (cs : CompiledSchema) : Except String ByteArray := do
  let b ← wlist b cs.nodes.toList wnode
  let b ← wlist b cs.ets wentry
  let b ← wlist b cs.acts waction
  wlist b (actionOrder cs.acts) wu32

/-- The compiled schema the Rust kernel reads (`decode_schema` in `cedarx/kernel/src/schema.rs`):
    the header, with the schema id `id`, then the tables. `cedarc` writes as `id` the
    SHA-256 hash of `encodeTables .empty cs` (`tablesOf`), and the same id in the
    metadata of the compiled policy sets it compiles for the schema (`Wire.Metadata.schemaId`);
    no decoder checks the hash. Fails if `id` is not `idSize` bytes, if a count, an index or a
    string length does not fit in `u32`, or if the result has more than `schemaMax` bytes
    (`checkSchemaSize`). -/
public def encodeSchema (id : ByteArray) (cs : CompiledSchema) : Except String ByteArray := do
  if id.size = idSize then
    let b ← wu32 "CESC".toUTF8 version
    encodeTables (pushBytes b id) cs >>= checkSchemaSize
  else .error s!"a schema id of {id.size} bytes, expected {idSize}"

/-- Every compiled schema that `encodeSchema` returns has at most `schemaMax` bytes. -/
public theorem encodeSchema_size_le {id : ByteArray} {cs : CompiledSchema} {b : ByteArray}
    (h : encodeSchema id cs = .ok b) : b.size ≤ schemaMax := by
  simp only [encodeSchema] at h
  split at h
  · cases hw : wu32 "CESC".toUTF8 version with
    | error e => simp only [hw, bind, Except.bind] at h; cases h
    | ok c =>
      simp only [hw, bind, Except.bind] at h
      exact (checkSchemaSize_bind h).2
  · cases h

/-- `compileSchema`, then `encodeSchema id`: what `cedarc --schema` writes. -/
public def compileSchemaEncoded (id : ByteArray) (s : Schema) : Except String ByteArray :=
  compileSchema s >>= encodeSchema id

/-- Every compiled schema that `compileSchemaEncoded` returns has at most `schemaMax` bytes. -/
public theorem compileSchemaEncoded_size_le {id : ByteArray} {s : Schema} {b : ByteArray}
    (h : compileSchemaEncoded id s = .ok b) : b.size ≤ schemaMax := by
  simp only [compileSchemaEncoded] at h
  cases hc : compileSchema s with
  | error e => simp only [hc, bind, Except.bind] at h; cases h
  | ok cs => simp only [hc, bind, Except.bind] at h; exact encodeSchema_size_le h

/-- The tables of the compiled schema of `s` alone, the bytes whose hash `cedarc` writes as the
    schema id: those `compileSchemaEncoded` writes after the header when `s` is well
    formed. The check of well-formedness (`Schema.validateWellFormed`) is not repeated
    here: it is most of the time of `compileSchema` on large schemas, and
    `cedarc --full` runs Cedar's validator on the schema already. -/
public def tablesOf (s : Schema) : Except String ByteArray :=
  compileTables s >>= encodeTables .empty

end Cedarc.Schema
