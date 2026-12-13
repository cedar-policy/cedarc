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
  Builders for Cedar entities, requests and schemas, shared by the tests.
-/

import Cedar.Spec
import Cedar.Validation

namespace Tests.Util

open Cedar.Spec
open Cedar.Data
open Cedar.Validation

/-- An entity type from a single identifier (no path). -/
def ety (s : String) : EntityType := { id := s, path := [] }

/-- An entity UID, e.g. `uid "User" "alice"` = `User::"alice"`. -/
def uid (ty eid : String) : EntityUID := { ty := ety ty, eid := eid }

def eInt (i : Int64) : Expr := .lit (.int i)
def eStr (s : String) : Expr := .lit (.string s)
def eBool (b : Bool) : Expr := .lit (.bool b)
def eUid (ty eid : String) : Expr := .lit (.entityUID (uid ty eid))

/-- Build an entity-store entry. -/
def entity (ty eid : String) (ancestors : List EntityUID)
    (attrs : List (Attr × Value)) (tags : List (Tag × Value)) : EntityUID × EntityData :=
  (uid ty eid,
   { attrs := Map.make attrs, ancestors := Set.make ancestors, tags := Map.make tags })

def mkEntities (es : List (EntityUID × EntityData)) : Entities := Map.make es

def mkRequest (p a r : EntityUID) (ctx : List (Attr × Value) := []) : Request :=
  { principal := p, action := a, resource := r, context := Map.make ctx }

/-- A standard entity-type entry: ancestor types, attribute types, tag type. -/
def stdEntry (ancestors : List String) (attrs : List (Attr × QualifiedType))
    (tags : Option CedarType := none) : EntitySchemaEntry :=
  .standard { ancestors := Set.make (ancestors.map ety), attrs := Map.make attrs, tags := tags }

/-- A request environment over the given entity types and actions (actions have
    no ancestors), for requests of shape `p`/`a`/`r` with context type `ctx`. -/
def mkEnv (ets : List (String × EntitySchemaEntry)) (acts : List EntityUID)
    (p : String) (a : EntityUID) (r : String) (ctx : List (Attr × QualifiedType) := []) : TypeEnv :=
  let ctxTy : RecordType := Map.make ctx
  { ets := Map.make (ets.map fun (n, entry) => (ety n, entry)),
    acts := Map.make (acts.map fun act =>
      (act, { appliesToPrincipal := Set.singleton (ety p), appliesToResource := Set.singleton (ety r),
              ancestors := Set.empty, context := ctxTy })),
    reqty := { principal := ety p, action := a, resource := ety r, context := ctxTy } }

end Tests.Util
