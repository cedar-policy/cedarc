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
  CedarcSpec.Exec.Checked — the entry points that check the inputs against the
  schema before they authorize: the Lean counterpart of `PolicySet`
  (`cedarx/src/authz.rs`).

      addActions cs es : Entities
      checkStore cs es : Except CheckError Store                  -- once per entity store
      isAuthorizedChecked cps cs req store : Except CheckError Response
      decideChecked cps cs req store : Except CheckError Decision

  `cs` is the compiled schema (`compileSchema`, the second artifact of `cedarc`),
  `cps` the compiled policy set. `addActions` adds the schema's action entities
  that `es` lacks and closes the ancestors of the action entities it has, as
  `CompiledSchema::add_actions` does. `checkStore` runs `checkEntities` on
  `addActions cs es` and builds its store, as the store loaders of `PolicySet`
  do; the other two run `checkRequest`, then `isAuthorizedP` or `decideP`.
  Their theorems are `checked_store_authorization_correct` and
  `checked_store_decision_correct` (`Thm/CheckedAuthorization.lean`).
-/
module

public import CedarcSpec.Exec.SchemaCheck
public import CedarxSpec.Exec.Authorizer
public import CedarxSpec.Exec.Store

namespace Cedarc.Schema
open Cedar.Spec Cedarx.Packed

/-- Why a checked entry point did not authorize. None is a decision. -/
public inductive CheckError where
  /-- The request is in no environment of the schema. -/
  | request
  /-- The entities do not match the schema. -/
  | entities
  /-- `Store.ofEntities` failed (an arena past `2^32` bytes). -/
  | store
  /-- The VM failed. -/
  | vm (f : VmFailure)
deriving Repr, DecidableEq

/-- Add to `es` the action entities of the schema it lacks, and close the ancestors of
    the action entities it has over the schema's action hierarchy, as
    `CompiledSchema::add_actions` does (`cedarx/src/schema.rs`).

    For each action of the schema that is not an entity of `es`, the action entity with
    the schema's ancestors as parents and no attributes or tags is inserted (with
    `List.insertCanonical`, at its place in the key order of a well-formed `es`). An
    entity of `es` that is an action of the schema gets, besides its parents, the
    schema's ancestors of each of them; its attributes and tags are kept, and the other
    entities are kept as they are. The schema's action hierarchy is transitive, so this
    is the closure that `add_actions` rebuilds over the store, on every store
    `checkEntities` then accepts. A store with every action, each with the schema's
    ancestors, is returned as it is. -/
public def addActions (cs : CompiledSchema) (es : Entities) : Entities :=
  let anc (u : EntityUID) : List EntityUID :=
    match cs.acts.find? (·.uid == u) with
    | some a => a.ancestors
    | none => []
  let close (u : EntityUID) (d : EntityData) : EntityData :=
    if cs.acts.any (·.uid == u) then
      let ps := d.ancestors.toList
      { d with ancestors := Cedar.Data.Set.make (ps ++ ps.flatMap anc) }
    else d
  let es : Entities := Cedar.Data.Map.mk (es.toList.map fun (u, d) => (u, close u d))
  cs.acts.foldl (fun es a =>
    if es.contains a.uid then es
    else
      let d : EntityData := ⟨Cedar.Data.Map.empty, Cedar.Data.Set.make a.ancestors, Cedar.Data.Map.empty⟩
      Cedar.Data.Map.mk (es.toList.insertCanonical Prod.fst (a.uid, d)))
    es

/-- Add the schema's action entities that `es` lacks (`addActions`), check the result
    against the schema, then build its store. -/
public def checkStore (cs : CompiledSchema) (es : Entities) : Except CheckError Store :=
  let es := addActions cs es
  if checkEntities cs es then
    match Store.ofEntities es with
    | some store => .ok store
    | none => .error .store
  else .error .entities

/-- Check the request against the schema, then `isAuthorizedP`. -/
public def isAuthorizedChecked (cps : PCompiledPolicySet) (cs : CompiledSchema) (req : Request)
    (store : Store) : Except CheckError Response :=
  if checkRequest cs req then (isAuthorizedP cps req store).mapError .vm
  else .error .request

/-- Check the request against the schema, then `decideP`. -/
public def decideChecked (cps : PCompiledPolicySet) (cs : CompiledSchema) (req : Request)
    (store : Store) : Except CheckError Decision :=
  if checkRequest cs req then (decideP cps req store).mapError .vm
  else .error .request

end Cedarc.Schema
