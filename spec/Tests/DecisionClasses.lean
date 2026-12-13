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
  Tests of the classes of actions of the decision program (`CedarcSpec/Exec/DecisionPath.lean`),
  on sets of permits with no condition, no principal and no
  resource scope, whose action scopes are disjoint lists of actions
  (`action in [a1, a2, a3]`, `action in [a4, a5]`, `action in [a6]`), over a schema with
  two more actions that no policy names.

  * the class key (`DecisionPath.classKey`) of an action is the same for the actions of one list
    and for the two actions no policy names, and differs between the lists, so the classes
    of the dispatch are the lists and the rest. With the position of the policy dropped
    from the key (`(0, ...)` for `(it.1, ...)`), the three lists have the same key, the
    program has three `mkset` and the dispatch has two entries (tried when the test was
    written);
  * the decision program has no `mkset`: in the class of a list, the action scope holds
    for every action of the class and the typing decides it, so the block of the policy is
    `stop` (the program that keyed the classes without positions merged the lists, and
    each block tested `action in [...]` on a set built on every request);
  * the decision program has no test of the action besides the table of the dispatch,
    and the program agrees with `isAuthorized` on a request of each action.
-/
import Tests.Differential
import Tests.Util
import CedarcSpec.Exec.Authorizer
import CedarxSpec.Exec.Authorizer
import Cedar.Spec
import UnitTest.Run

namespace Tests.DecisionClasses

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarx Cedarx.Packed Cedarc
open UnitTest
open Tests.Util

def act (n : Nat) : EntityUID := uid "Action" s!"a{n}"

def actions : List EntityUID := (List.range 8).map fun n => act (n + 1)

def schema : Schema :=
  { ets := Map.make [(ety "User", stdEntry [] []), (ety "Doc", stdEntry [] [])],
    acts := Map.make (actions.map fun a =>
      (a, { appliesToPrincipal := Set.make [ety "User"], appliesToResource := Set.make [ety "Doc"],
            ancestors := Set.empty, context := Map.empty })) }

def permitIn (id : String) (as : List EntityUID) : Policy :=
  { id, effect := .permit, principalScope := .principalScope .any,
    actionScope := .actionInAny as, resourceScope := .resourceScope .any, condition := [] }

/-- The three lists; `a7` and `a8` are in none. -/
def policies : Policies :=
  [permitIn "p1" [act 1, act 2], permitIn "p2" [act 3, act 4], permitIn "p3" [act 5, act 6]]

/-- The class key of each action. -/
def keys : Except String (List (EntityUID × List (Nat × Bool × List (Bool × Bool × Bool)))) := do
  let envs := schema.environments
  let ms ← policies.mapM (mergedIn · envs)
  let all := Pass.index 0 (policies.zip ms)
  .ok ((DecisionPath.perAction envs all).map fun (a, L) => (a, DecisionPath.classKey L))

def keyOf (a : EntityUID) : Option (List (Nat × Bool × List (Bool × Bool × Bool))) :=
  match keys with
  | .ok ks => (ks.find? (·.1 == a)).map (·.2)
  | .error _ => none

/-- `none` if the keys of the actions in each list are equal and those of different lists
    differ, otherwise the reason. -/
def keyCheck : Option String :=
  let lists := [[act 1, act 2], [act 3, act 4], [act 5, act 6], [act 7, act 8]]
  let same := lists.all fun l => l.all fun a => keyOf a == keyOf l.head!
  let differ := lists.all fun l => lists.all fun l' => l == l' || keyOf l.head! != keyOf l'.head!
  if (keyOf (act 1)).isNone then some "no key"
  else if !same then some "two actions of a list have different keys"
  else if !differ then some "two lists have the same key"
  else none

/-- The instructions of the decision program. -/
def instrs : Except String (Array Instr) := do
  let ms ← policies.mapM (mergedIn · schema.environments)
  let cp ← IR.assemble 1 (DecisionPath.codeOf schema.environments (policies.zip ms))
  .ok cp.instrs

def mksets : Option Nat :=
  match instrs with
  | .ok is => some (is.filter fun | .mkSet _ => true | _ => false).size
  | .error _ => none

def dispatchEntries : Option Nat :=
  match instrs with
  | .ok is => some (is.foldl (fun n i => match i with | .jmpAct .action tbl _ => max n tbl.length | _ => n) 0)
  | .error _ => none

def entities : Entities :=
  mkEntities ([entity "User" "u" [] [] [], entity "Doc" "d" [] [] []] ++
    actions.map fun a => entity a.ty.id a.eid [] [] [])

def requests : List Request := actions.map fun a => mkRequest (uid "User" "u") a (uid "Doc" "d")

def mismatches : Except String (List String) := do
  let dec ← compilePolicySet policies schema .decision
  let some store := Store.ofEntities entities | .error "store"
  .ok (requests.filterMap fun r =>
    if decideP dec r store == .ok (isAuthorized r entities policies).decision then none
    else some r.action.eid)

def tests : List (TestSuite IO) := [
  suite "classes of actions of the decision program" [
    test "the class key separates the lists and groups the actions of a list" ⟨fun _ =>
      checkEq keyCheck none⟩,
    test "the decision program builds no set" ⟨fun _ => checkEq mksets (some 0)⟩,
    test "the dispatch table has an entry for each action outside the last class" ⟨fun _ =>
      checkEq dispatchEntries (some 6)⟩,
    test "the decision program agrees with isAuthorized on each action" ⟨fun _ =>
      checkEq mismatches (.ok [])⟩
  ]
]

end Tests.DecisionClasses
