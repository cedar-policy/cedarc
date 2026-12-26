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

  `cs` is the compiled schema (`compileSchema`, the second compiled policy set of `cedarc`),
  `cps` the compiled policy set. `addActions` closes the ancestors of the action
  entities `es` has (`closeActions`), then adds the schema's action entities that
  `es` lacks (`insertActions`). The entities of a checked run are `addActions cs es`.
  `checkStore` runs `checkEntities` on `addActions cs es` and builds a store that holds
  `closeActions cs es` and the action table; a lookup of a schema action that the store
  does not hold reads the action table. The other two run `checkRequest`, then
  `isAuthorizedP` or `decideP`.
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

/-- Close the ancestors of the action entities of `es` over the schema's action hierarchy
    (`closeActions`), then add the action entities of the schema it lacks (`insertActions`).

    An entity of `es` that is an action of the schema gets, besides its parents, the
    schema's ancestors of each of them; its attributes and tags are kept, and the other
    entities are kept as they are. For each action of the schema that is not an entity of
    `es`, the action entity with the schema's ancestors as parents and no attributes or
    tags is inserted. The schema's action hierarchy is transitive, so this is the closure
    of the store, on every store `checkEntities` then accepts. A store with every action,
    each with the schema's ancestors, is returned as it is. -/
public def addActions (cs : CompiledSchema) (es : Entities) : Entities :=
  insertActions cs (closeActions cs es)

/-- The action table of the schema: one entry per action, with the schema's ancestors and no
    attributes or tags (the entity `actionData` gives). -/
public def actionTable (cs : CompiledSchema) : Array Cedarx.Packed.EntityEntry :=
  (cs.acts.map fun a => Store.actEntry a.uid (Cedar.Data.Set.make a.ancestors)).toArray

/-- Check `addActions cs es` against the schema, then build the store of `closeActions cs es`
    with the schema's action table (`actionTable`). A lookup of an action that
    `closeActions cs es` does not contain reads the table. -/
public def checkStore (cs : CompiledSchema) (es : Entities) : Except CheckError Store :=
  if checkEntities cs (addActions cs es) then
    match Store.ofEntities (closeActions cs es) with
    | some store => .ok { store with acts := actionTable cs }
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
