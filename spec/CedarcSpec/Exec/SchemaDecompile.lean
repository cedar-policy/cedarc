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
  CedarcSpec.Exec.SchemaDecompile — a schema (`Cedar.Validation.Schema`) from the tables
  of a compiled schema (`CompiledSchema`, `Exec/SchemaCheck.lean`).

  `decompileSchema cs` reads each node as the type it stands for, each entity entry as a
  standard or an enum entry, and each action entry as an action schema entry. On the
  tables of `compileSchema s` it returns `s` (`decompileSchema_compileSchema`,
  `Thm/SchemaDecompile.lean`). It is what lets the typing pass of `cedarc` start from a
  `.cesc` (`typePoliciesC`, `compilePolicySetEncodedHC`): the typer is `typePolicies` on the
  decompiled schema, which is then well formed.

  A node refers only to nodes of a smaller index (`Node.below`); the reader checks it, so
  the recursion is on the index, with the index plus one as fuel. A standard entry has the
  attributes of the record type of its `attrs` node. An enum entry has its eids; its
  `attrs`, `ancestors` and `tags` are not read, since `Schema` has none for an enum.

  The result is meaningful for the tables of `compileSchema` only (`Exec/Provenance.lean`).
  On other tables the function is total and gives some schema, or an error when an index
  is out of range, a child is not below its parent, or a node is not of the kind its use
  requires.
-/
module

public import CedarcSpec.Exec.Policy
public import CedarcSpec.Exec.Authorizer
public import CedarcSpec.Exec.SchemaCheck

namespace Cedarc.Schema
open Cedar.Spec Cedar.Validation Cedar.Data Cedarx Cedarx.Packed Cedarc

/-- The message of every failure of `decompileSchema`. -/
public def decompileError : String :=
  "compiled schema: an index or a node is not that of a schema"

/-- The entity type of an entity node. -/
public def entityOf (ns : Array Node) (i : Nat) : Except String EntityType :=
  match ns[i]? with
  | some (.entity t _) => .ok t
  | _ => .error decompileError

mutual
/-- The type of node `i`, with `fuel` the number of nodes that may still be entered. -/
public def decType (ns : Array Node) : Nat → Nat → Except String CedarType
  | 0, _ => .error decompileError
  | d + 1, i =>
    match ns[i]? with
    | none => .error decompileError
    | some .boolAny => .ok (.bool .anyBool)
    | some .boolTrue => .ok (.bool .tt)
    | some .boolFalse => .ok (.bool .ff)
    | some .long => .ok .int
    | some .string => .ok .string
    | some (.entity t _) => .ok (.entity t)
    | some .decimal => .ok (.ext .decimal)
    | some .datetime => .ok (.ext .datetime)
    | some .duration => .ok (.ext .duration)
    | some .ipaddr => .ok (.ext .ipAddr)
    | some (.set j) =>
      if j < i then do
        let t ← decType ns d j
        .ok (.set t)
      else .error decompileError
    | some (.record fs) => do
      let rs ← decFields ns d i fs
      .ok (.record (Map.mk rs))

/-- The fields of a record node `i`: each field's node is below `i`. -/
public def decFields (ns : Array Node) (d i : Nat) :
    List (Attr × Bool × Nat) → Except String (List (Attr × QualifiedType))
  | [] => .ok []
  | (k, r, j) :: rest =>
    if j < i then do
      let t ← decType ns d j
      let rs ← decFields ns d i rest
      .ok ((k, if r then .required t else .optional t) :: rs)
    else .error decompileError
end

/-- The type of node `i`. -/
public def decompileType (ns : Array Node) (i : Nat) : Except String CedarType :=
  decType ns (i + 1) i

/-- The record type of node `i`. -/
public def decRecord (ns : Array Node) (i : Nat) : Except String RecordType :=
  match decompileType ns i with
  | .ok (.record rty) => .ok rty
  | _ => .error decompileError

public def entitiesOf (ns : Array Node) : List Nat → Except String (List EntityType)
  | [] => .ok []
  | i :: is => do
    let t ← entityOf ns i
    let ts ← entitiesOf ns is
    .ok (t :: ts)

public def decTags (ns : Array Node) : Option Nat → Except String (Option CedarType)
  | none => .ok none
  | some i => do
    let t ← decompileType ns i
    .ok (some t)

public def decEntry (ns : Array Node) (x : EntityEntry) :
    Except String (EntityType × EntitySchemaEntry) :=
  match x.eids with
  | .oneOf es => .ok (x.ety, .enum (Set.mk es))
  | .any => do
    let attrs ← decRecord ns x.attrs
    let ancestors ← entitiesOf ns x.ancestors
    let tags ← decTags ns x.tags
    .ok (x.ety, .standard { ancestors := Set.mk ancestors, attrs, tags })

public def decAction (ns : Array Node) (x : ActionEntry) :
    Except String (EntityUID × ActionSchemaEntry) := do
  let principals ← entitiesOf ns x.principals
  let resources ← entitiesOf ns x.resources
  let context ← decRecord ns x.context
  .ok (x.uid, { appliesToPrincipal := Set.mk principals, appliesToResource := Set.mk resources,
                ancestors := Set.mk x.ancestors, context })

/-- The schema whose tables are `cs`, when `cs` are the tables of a schema. -/
public def decompileSchema (cs : CompiledSchema) : Except String Cedar.Validation.Schema := do
  let ets ← cs.ets.mapM (decEntry cs.nodes)
  let acts ← cs.acts.mapM (decAction cs.nodes)
  .ok { ets := Map.mk ets, acts := Map.mk acts }

/-- `typePolicies` on the schema of the tables `cs`. -/
public def typePoliciesC (ps : Policies) (cs : CompiledSchema) :
    Except String (List Merged.MTypedExpr) := do
  typePolicies ps (← decompileSchema cs)

/-- `compilePolicySetEncodedH` on the schema of the tables `cs`. -/
public def compilePolicySetEncodedHC (inp : TInput) (cs : CompiledSchema) (kind : Kind)
    (md : Wire.Metadata) (H : ByteArray → ByteArray) : Except String ByteArray := do
  compilePolicySetEncodedH inp (← decompileSchema cs) kind md H

end Cedarc.Schema
