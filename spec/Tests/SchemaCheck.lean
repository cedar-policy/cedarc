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
  Tests of the compiled schema (`CedarcSpec/Exec/SchemaCheck.lean`):
  on the sample schema of `Tests/Examples.lean`, `checkRequest` must agree with
  Cedar's `validateRequest`, and `checkEntities` with
  `entitiesMatchEnvironment`, on valid inputs and on inputs that break the
  schema in one place each. The larger differential test is
  `cedarx-schema-check` on the inputs `cedarx/tests/schema.rs` writes.

  The reference decoder of the `.cesc` (`CedarcSpec/Exec/SchemaDecode.lean`), on
  this schema and on the schema of `Tests/Template.lean`: `decodeSchema` returns
  the schema id and the tables that `compileSchema` computes, rejects a trailing
  byte and a truncated file, and `uidValidIn` on the decoded tables agrees with
  `slotUIDValid` on the slot candidates of the schema, an undeclared uid, an
  undeclared action and a non-member of an enumeration.
-/
import Tests.Examples
import CedarcSpec.Exec.SchemaCheck
import CedarcSpec.Exec.Checked
import CedarcSpec.Exec.Authorizer
import CedarcSpec.Exec.SchemaDecode
import CedarcSpec.Exec.Template
import Tests.Template
import UnitTest.Run

namespace Tests.SchemaCheck

open Cedar.Spec Cedar.Data Cedar.Validation
open Tests.Examples
open UnitTest
open Tests.Util

/-- The sample schema, with a context type on `read`. -/
def env : TypeEnv :=
  readEnv [("n", .required .int), ("tags", .optional (.set .string)),
           ("ip", .required (.ext .ipAddr)), ("r", .required (.record (Map.make [("b", .required (.bool .anyBool))])))]

def schema : Schema := { ets := env.ets, acts := env.acts }

def ctx : List (Attr × Value) :=
  [("n", .prim (.int 1)), ("ip", .ext (.ipaddr (Cedar.Spec.Ext.IPAddr.ip "127.0.0.1").get!)),
   ("r", .record (Map.make [("b", .prim (.bool true))]))]

def set (k : Attr) (v : Value) (c : List (Attr × Value)) : List (Attr × Value) :=
  (k, v) :: c.filter (·.1 != k)

def drop (k : Attr) (c : List (Attr × Value)) : List (Attr × Value) := c.filter (·.1 != k)

def requests : List (String × Request) := [
  ("valid", mkRequest alice readAct doc ctx),
  ("valid with optional", mkRequest alice readAct doc (set "tags" (.set (Set.make [.prim (.string "a")])) ctx)),
  ("n is a string", mkRequest alice readAct doc (set "n" (.prim (.string "x")) ctx)),
  ("n is a decimal", mkRequest alice readAct doc (set "n" (.ext (.decimal 3)) ctx)),
  ("n missing", mkRequest alice readAct doc (drop "n" ctx)),
  ("extra attribute", mkRequest alice readAct doc (set "zz" (.prim (.int 1)) ctx)),
  ("tags of longs", mkRequest alice readAct doc (set "tags" (.set (Set.make [.prim (.int 1)])) ctx)),
  ("nested record wrong", mkRequest alice readAct doc (set "r" (.record (Map.make [("b", .prim (.int 1))])) ctx)),
  ("nested record extra", mkRequest alice readAct doc
    (set "r" (.record (Map.make [("b", .prim (.bool true)), ("c", .prim (.int 1))])) ctx)),
  ("principal a Group", mkRequest admins readAct doc ctx),
  ("resource undeclared type", mkRequest alice readAct (uid "Zz" "q") ctx),
  ("undeclared action", mkRequest alice (uid "Action" "delete") doc ctx),
  ("write with read's context", mkRequest alice writeAct doc ctx),
  ("write", mkRequest alice writeAct doc)
]

def entitySets : List (String × Entities) := [
  ("valid", sampleEntities),
  ("missing action", mkEntities [entity "User" "alice" [] [("age", .prim (.int 30))] [],
                                 entity "Action" "read" [] [] []]),
  ("age is a string", mkEntities [entity "User" "alice" [] [("age", .prim (.string "x"))] [],
                                  entity "Action" "read" [] [] [], entity "Action" "write" [] [] []]),
  ("age missing", mkEntities [entity "User" "alice" [] [] [],
                              entity "Action" "read" [] [] [], entity "Action" "write" [] [] []]),
  ("user in a doc", mkEntities [entity "User" "alice" [doc] [("age", .prim (.int 30))] [],
                                entity "Action" "read" [] [] [], entity "Action" "write" [] [] []]),
  ("user with a tag", mkEntities [entity "User" "alice" [] [("age", .prim (.int 30))] [("t", .prim (.int 1))],
                                  entity "Action" "read" [] [] [], entity "Action" "write" [] [] []]),
  ("doc tag not a bool", mkEntities [entity "Doc" "d" [] [("owner", .prim (.entityUID alice))] [("t", .prim (.int 1))],
                                     entity "Action" "read" [] [] [], entity "Action" "write" [] [] []]),
  ("undeclared entity type", mkEntities [entity "Zz" "z" [] [] [],
                                         entity "Action" "read" [] [] [], entity "Action" "write" [] [] []]),
  ("action with a parent", mkEntities [entity "Action" "read" [writeAct] [] [], entity "Action" "write" [] [] []]),
  ("action with an attribute", mkEntities [entity "Action" "read" [] [("a", .prim (.int 1))] [],
                                           entity "Action" "write" [] [] []])
]

/-- `sampleEntities` without some of its action entities. `checkStore` adds the missing
    ones (`addActions`), keeps the existing ones, and accepts all of these. -/
def actionStores : List (String × Entities) := [
  ("without action entities", sampleEntities.filter fun u _ => u != readAct && u != writeAct),
  ("with read only", sampleEntities.filter fun u _ => u != writeAct),
  ("with every action", sampleEntities)
]

/-- What a checked entry point returned, as a string. -/
def showChecked {α} (f : α → String) : Except Cedarc.Schema.CheckError α → String
  | .ok r => s!"ok {f r}"
  | .error e => s!"error {repr e}"

def showResponse (r : Response) : String :=
  s!"{repr r.decision} {r.determiningPolicies.toList} {r.erroringPolicies.toList}"

/-- `checkStore`, `isAuthorizedChecked` and `decideChecked`: Cedar's answer on the inputs the
    checker accepts, `.request` or `.entities` on the others. `checkStore` agrees with
    `entitiesMatchEnvironment` on the entities with the missing actions added
    (`addActions`), and on the stores of `actionStores` it authorizes as on
    `sampleEntities`. -/
def checkedTests (cs : Cedarc.Schema.CompiledSchema) : TestSuite IO :=
  let ps := [readAdults, writeOrOld]
  let es := sampleEntities
  suite "checked entry points" (match Cedarc.compilePolicySet ps schema .full,
      Cedarc.compilePolicySet ps schema .decision with
    | .error e, _ | _, .error e => [test "compiles" ⟨fun _ => checkEq e ""⟩]
    | .ok cps, .ok dps =>
      (requests.map fun (n, r) =>
        test s!"request: {n}" ⟨fun _ =>
          let want := if Cedarc.Schema.checkRequest cs r then
            s!"ok {showResponse (Cedar.Spec.isAuthorized r es ps)}" else "error Cedarc.Schema.CheckError.request"
          checkEq (match Cedarc.Schema.checkStore cs es with
            | .ok store => showChecked showResponse (Cedarc.Schema.isAuthorizedChecked cps cs r store)
            | .error e => s!"store {repr e}") want⟩) ++
      (requests.map fun (n, r) =>
        test s!"decision: {n}" ⟨fun _ =>
          let want := if Cedarc.Schema.checkRequest cs r then
            s!"ok {repr (Cedar.Spec.isAuthorized r es ps).decision}" else "error Cedarc.Schema.CheckError.request"
          checkEq (match Cedarc.Schema.checkStore cs es with
            | .ok store => showChecked (fun d => s!"{repr d}") (Cedarc.Schema.decideChecked dps cs r store)
            | .error e => s!"store {repr e}") want⟩) ++
      (entitySets.map fun (n, es') =>
        test s!"store: {n}" ⟨fun _ =>
          checkEq (match Cedarc.Schema.checkStore cs es' with
            | .ok _ => "ok" | .error e => s!"{repr e}")
            (if (entitiesMatchEnvironment env (Cedarc.Schema.addActions cs es')).isOk then "ok"
             else "Cedarc.Schema.CheckError.entities")⟩) ++
      (actionStores.map fun (n, es') =>
        test s!"addActions: {n} gives the store with the actions" ⟨fun _ =>
          checkEq (Cedarc.Schema.addActions cs es' == es) true⟩) ++
      (actionStores.flatMap fun (n, es') => requests.map fun (rn, r) =>
        test s!"store {n}, request {rn}: authorizes as with the actions" ⟨fun _ =>
          let want := if Cedarc.Schema.checkRequest cs r then
            s!"ok {showResponse (Cedar.Spec.isAuthorized r es ps)}" else "error Cedarc.Schema.CheckError.request"
          checkEq (match Cedarc.Schema.checkStore cs es' with
            | .ok store => showChecked showResponse (Cedarc.Schema.isAuthorizedChecked cps cs r store)
            | .error e => s!"store {repr e}") want⟩))

/-- A schema with an action hierarchy: `view in [read]`, `edit in [view]` (so `edit` has
    the ancestors `view` and `read`), on the entity types of the sample schema. -/
def viewAct : EntityUID := uid "Action" "view"
def editAct : EntityUID := uid "Action" "edit"

def hierSchema : Schema :=
  let entry (anc : List EntityUID) : ActionSchemaEntry :=
    { appliesToPrincipal := Set.singleton (ety "User"), appliesToResource := Set.singleton (ety "Doc"),
      ancestors := Set.make anc, context := Map.empty }
  { ets := env.ets,
    acts := Map.make [(readAct, entry []), (viewAct, entry [readAct]), (editAct, entry [viewAct, readAct])] }

def hierEnv : TypeEnv := { ets := hierSchema.ets, acts := hierSchema.acts, reqty := default }

/-- The entities of `sampleEntities` that are not actions, with `acts`. -/
def hierStore (acts : List (EntityUID × EntityData)) : Entities :=
  mkEntities ((sampleEntities.toList.filter fun (u, _) => u != readAct && u != writeAct) ++ acts)

def hierComplete : Entities :=
  hierStore [entity "Action" "read" [] [] [], entity "Action" "view" [readAct] [] [],
             entity "Action" "edit" [viewAct, readAct] [] []]

/-- Stores `checkStore` accepts on `hierSchema`, as the store loaders of `PolicySet` do:
    with none, some or all of the actions, and with action parents that are correct but
    not closed. cedar-policy rejects "edit in view only", since it closes the given
    entities before it adds the schema's actions. -/
def hierAccepted : List (String × Entities) := [
  ("complete", hierComplete),
  ("no actions", hierStore []),
  ("edit in view only", hierStore [entity "Action" "edit" [viewAct] [] []]),
  ("edit in view, view in read", hierStore [entity "Action" "edit" [viewAct] [] [],
                                            entity "Action" "view" [readAct] [] []]),
  ("view only", hierStore [entity "Action" "view" [readAct] [] []])
]

/-- Stores it rejects: an action whose parents do not reach the schema's ancestors, that
    has a parent the schema does not give it, or an attribute. -/
def hierRejected : List (String × Entities) := [
  ("view without parents", hierStore [entity "Action" "view" [] [] []]),
  ("edit in read only", hierStore [entity "Action" "edit" [readAct] [] []]),
  ("read in view", hierStore [entity "Action" "read" [viewAct] [] []]),
  ("edit in view and a doc", hierStore [entity "Action" "edit" [viewAct, doc] [] []]),
  ("edit in view with an attribute", hierStore [entity "Action" "edit" [viewAct] [("a", .prim (.int 1))] []])
]

/-- `permit(principal, action in Action::"view", resource)`, and
    `permit(principal == User::"bob", action, resource) when { Action::"edit" in Action::"read" }`. -/
def hierPolicies : Policies := [
  { whenPolicy "in-view" (.lit (.bool true)) with actionScope := .actionScope (.mem viewAct) },
  whenPolicy "bob-edit-in-read" (.and (.binaryApp .eq (.var .principal) (.lit (.entityUID bob)))
    (.binaryApp .mem (.lit (.entityUID editAct)) (.lit (.entityUID readAct))))
]

def hierRequests : List Request :=
  [alice, bob].flatMap fun p => [readAct, viewAct, editAct].map fun a => mkRequest p a doc

/-- `checkStore` on `hierSchema`: `addActions` gives the complete store on every accepted
    store, which `entitiesMatchEnvironment` accepts, and the checked entry point answers as
    Cedar on the complete store; the rejected stores are `.entities`. -/
def hierTests : TestSuite IO :=
  match Cedarc.Schema.compileSchema hierSchema, Cedarc.compilePolicySet hierPolicies hierSchema .full with
  | .error e, _ | _, .error e => suite "checkStore on an action hierarchy" [test "compiles" ⟨fun _ => checkEq e ""⟩]
  | .ok cs, .ok cps => suite "checkStore on an action hierarchy" (
    (hierAccepted.map fun (n, es) =>
      test s!"{n}: addActions gives the complete store" ⟨fun _ =>
        checkEq (Cedarc.Schema.addActions cs es == hierComplete) true⟩) ++
    (hierAccepted.map fun (n, es) =>
      test s!"{n}: entitiesMatchEnvironment accepts addActions" ⟨fun _ =>
        checkEq (entitiesMatchEnvironment hierEnv (Cedarc.Schema.addActions cs es)).isOk true⟩) ++
    (hierAccepted.flatMap fun (n, es) => hierRequests.map fun r =>
      test s!"{n}: {r.principal.eid} {r.action.eid} authorizes as on the complete store" ⟨fun _ =>
        checkEq (match Cedarc.Schema.checkStore cs es with
          | .ok store => showChecked showResponse (Cedarc.Schema.isAuthorizedChecked cps cs r store)
          | .error e => s!"store {repr e}")
          s!"ok {showResponse (Cedar.Spec.isAuthorized r hierComplete hierPolicies)}"⟩) ++
    (hierRejected.map fun (n, es) =>
      test s!"{n}: rejected" ⟨fun _ =>
        checkEq (match Cedarc.Schema.checkStore cs es with
          | .ok _ => "ok" | .error e => s!"{repr e}") "Cedarc.Schema.CheckError.entities"⟩))

/-- `decodeSchema` of the `.cesc` of `s`, and `uidValidIn` on the decoded tables. -/
def decodeTests (name : String) (s : Schema) (extra : List EntityUID) : TestSuite IO :=
  let id := ByteArray.mk (Array.replicate 32 7)
  let isErr : Except String (ByteArray × Cedarc.Schema.CompiledSchema) → Bool
    | .ok _ => false | .error _ => true
  match Cedarc.Schema.compileSchema s, Cedarc.Schema.compileSchemaArtifact id s with
  | .error e, _ | _, .error e => suite name [test "compiles" ⟨fun _ => checkEq e ""⟩]
  | .ok cs, .ok b =>
    match Cedarc.Schema.decodeSchema b with
    | .error e => suite name [test "decodes" ⟨fun _ => checkEq e ""⟩]
    | .ok (id', cs') => suite name ([
        test "schema id" ⟨fun _ => checkEq id'.data id.data⟩,
        test "nodes" ⟨fun _ => checkEq cs'.nodes cs.nodes⟩,
        test "entity types" ⟨fun _ => checkEq (toString (repr cs'.ets)) (toString (repr cs.ets))⟩,
        test "actions" ⟨fun _ => checkEq (toString (repr cs'.acts)) (toString (repr cs.acts))⟩,
        test "a trailing byte is rejected" ⟨fun _ =>
          checkEq (isErr (Cedarc.Schema.decodeSchema (b.push 0))) true⟩,
        test "a truncated file is rejected" ⟨fun _ =>
          checkEq (isErr (Cedarc.Schema.decodeSchema (b.extract 0 (b.size - 1)))) true⟩] ++
      ((Cedarc.slotCandidates s ++ extra).map fun u =>
        test s!"uidValidIn {u.ty}::{u.eid}" ⟨fun _ =>
          checkEq (Cedarc.Schema.uidValidIn cs' u) (Cedarc.slotUIDValid u s)⟩))

def tests : List (TestSuite IO) :=
  [decodeTests "compiled schema: decodeSchema, sample schema" schema
     [uid "Zz" "q", uid "Action" "delete"],
   decodeTests "compiled schema: decodeSchema, template schema" Tests.Template.schema
     [uid "Bogus" "x", uid "Action" "nope", uid "Color" "green"]] ++
  match Cedarc.Schema.compileSchema schema with
  | .error e => [suite "compiled schema" [test "compiles" ⟨fun _ => checkEq e ""⟩]]
  | .ok cs => [
    suite "compiled schema: requests ≡ validateRequest" (requests.map fun (n, r) =>
      test n ⟨fun _ => checkEq (Cedarc.Schema.checkRequest cs r) (validateRequest schema r).isOk⟩),
    suite "compiled schema: entities ≡ entitiesMatchEnvironment" (entitySets.map fun (n, es) =>
      test n ⟨fun _ => checkEq (Cedarc.Schema.checkEntities cs es) (entitiesMatchEnvironment env es).isOk⟩),
    checkedTests cs,
    hierTests,
    suite "compiled schema: tables" [
      test "no two nodes are equal" ⟨fun _ =>
        checkEq cs.nodes.toList.eraseDups.length cs.nodes.size⟩,
      test "a type used twice has one node" ⟨fun _ =>
        let t : CedarType := .record (Map.make [("b", .required (.bool .anyBool))])
        let r := do
          let (ns, i) ← Cedarc.Schema.compileType schema {} 10 t
          let (ns, j) ← Cedarc.Schema.compileType schema ns 10 (.set t)
          let (ns, k) ← Cedarc.Schema.compileType schema ns 10 t
          pure (ns.nodes.size, i == k, j != i)
        checkEq (match r with | .ok x => s!"{x}" | .error e => e) "(3, (true, true))"⟩,
      test "actionOrder sorts the actions by key" ⟨fun _ =>
        let o := Cedarc.Schema.actionOrder cs.acts
        let ks := o.map fun i => Cedarc.Schema.uidKey cs.acts[i]!.uid
        checkEq (o.mergeSort (· ≤ ·) == List.range cs.acts.length &&
          (ks.zip ks.tail).all fun (a, b) => Cedarc.Schema.keyLe a b) true⟩]
  ]

end Tests.SchemaCheck
