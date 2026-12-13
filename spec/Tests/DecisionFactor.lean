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
  Tests of the items the classes of actions of the decision program share
  (`CedarcSpec/Exec/DecisionPath.lean`, `sharedPositions`, `factoredTree`).

  Three actions, each with a policy of its own, and two policies for every action: a permit
  and a forbid with a condition on the principal, which the typing does not decide.

  * `sharedPositions` picks the shared forbid and not the shared permit (a permit run after
    the permits of the class loses their early exit), and the tree is the forbids of the
    shared policies, the dispatch, then their permits (none), then `halt` (`factoredTree`);
  * the classes have no item of the shared policies (`leafItems`), so the code of those
    policies is in the program once;
  * the instructions of the shared forbid come before the dispatch (`jmpAct` on the action),
    and the last instruction is `halt`;
  * the program agrees with `isAuthorized` on a request of each principal and action,
    including the principal the shared forbid denies, with the permit of the action that
    would allow it: the shared forbid runs before every permit.
-/
import Tests.Differential
import Tests.Util
import CedarcSpec.Exec.Authorizer
import CedarxSpec.Exec.Authorizer
import Cedar.Spec
import UnitTest.Run

namespace Tests.DecisionFactor

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarx Cedarx.Packed Cedarc
open UnitTest
open Tests.Util

def act (n : Nat) : EntityUID := uid "Action" s!"a{n}"

def actions : List EntityUID := (List.range 3).map fun n => act (n + 1)

def schema : Schema :=
  { ets := Map.make [(ety "User", stdEntry [] []), (ety "Doc", stdEntry [] [])],
    acts := Map.make (actions.map fun a =>
      (a, { appliesToPrincipal := Set.make [ety "User"], appliesToResource := Set.make [ety "Doc"],
            ancestors := Set.empty, context := Map.empty })) }

def isUser (names : List String) : Expr :=
  match names with
  | [] => eBool false
  | n :: ns => ns.foldl (fun e m => .or e (.binaryApp .eq (.var .principal) (eUid "User" m)))
      (.binaryApp .eq (.var .principal) (eUid "User" n))

def forAction (id : String) (effect : Effect) (a : Option EntityUID) (names : List String) : Policy :=
  { id, effect, principalScope := .principalScope .any,
    actionScope := match a with | some a => .actionScope (.eq a) | none => .actionScope .any,
    resourceScope := .resourceScope .any,
    condition := [{ kind := .when, body := isUser names }] }

/-- Positions 0 (a permit) and 1 (a forbid) are for every action, 2 to 4 for one each. -/
def policies : Policies :=
  [forAction "shared_permit" .permit none ["u", "v", "w"],
   forAction "shared_forbid" .forbid none ["bad", "worse"],
   forAction "p1" .permit (some (act 1)) ["bad", "x"],
   forAction "p2" .permit (some (act 2)) ["y", "z"],
   forAction "p3" .forbid (some (act 3)) ["q", "r"]]

/-- The items, the classes, and the positions the compiler shares. -/
def shape : Except String (List Nat × Bool × Bool) := do
  let envs := schema.environments
  let ms ← policies.mapM (mergedIn · envs)
  let all := Pass.index 0 (policies.zip ms)
  let cs := DecisionPath.classList envs all
  let S := DecisionPath.sharedPositions envs all cs
  let t := DecisionPath.decisionTree envs all
  let isFactored := match t with
    | .seq _ (.seq (.action _) (.seq _ .halt)) => true
    | _ => false
  let noCopies := match t with
    | .seq _ (.seq a _) => (Pass.leafItems a).all fun l => l.all fun it => !S.contains it.1
    | _ => false
  .ok (S, isFactored, noCopies)

/-- The instructions of the decision program. -/
def instrs : Except String (Array Instr) := do
  let ms ← policies.mapM (mergedIn · schema.environments)
  let cp ← IR.assemble 1 (DecisionPath.codeOf schema.environments (policies.zip ms))
  .ok cp.instrs

/-- The shared forbid is run before the dispatch, and the program ends with `halt`. -/
def order : Option Bool :=
  match instrs with
  | .ok is =>
    let first := is.findIdx? fun | .jmpAct .action _ _ => true | _ => false
    let ret := is.back? == some .halt
    some (first.any (· > 0) && ret)
  | .error _ => none

/-- The shared permit is after the permits of the actions by position, as in `github`:
    run after them it keeps its place, so it is shared (`hoistableLast`). -/
def policiesLast : Policies :=
  [forAction "p1" .permit (some (act 1)) ["bad", "x"],
   forAction "p2" .permit (some (act 2)) ["y", "z"],
   forAction "p3" .forbid (some (act 3)) ["q", "r"],
   forAction "shared_last" .permit none ["u", "v", "w"]]

def sharedLast : Except String (List Nat) := do
  let envs := schema.environments
  let ms ← policiesLast.mapM (mergedIn · envs)
  let all := Pass.index 0 (policiesLast.zip ms)
  .ok (DecisionPath.sharedPositions envs all (DecisionPath.classList envs all))

def entities : Entities :=
  mkEntities ([entity "User" "u" [] [] [], entity "User" "bad" [] [] [], entity "User" "v" [] [] [],
    entity "User" "x" [] [] [], entity "User" "other" [] [] [], entity "Doc" "d" [] [] []] ++
    actions.map fun a => entity a.ty.id a.eid [] [] [])

def requests : List Request :=
  ["u", "bad", "v", "x", "other"].flatMap fun p =>
    actions.map fun a => mkRequest (uid "User" p) a (uid "Doc" "d")

def mismatches : Except String (List String) := do
  let dec ← compilePolicySet policies schema .decision
  let some store := Store.ofEntities entities | .error "store"
  .ok (requests.filterMap fun r =>
    if decideP dec r store == .ok (isAuthorized r entities policies).decision then none
    else some s!"{r.principal.eid} {r.action.eid}")

def mismatchesLast : Except String (List String) := do
  let dec ← compilePolicySet policiesLast schema .decision
  let some store := Store.ofEntities entities | .error "store"
  .ok (requests.filterMap fun r =>
    if decideP dec r store == .ok (isAuthorized r entities policiesLast).decision then none
    else some s!"{r.principal.eid} {r.action.eid}")

def tests : List (TestSuite IO) := [
  suite "items the classes of the decision program share" [
    test "the shared forbid is at position 1, and the shared permit is not hoisted" ⟨fun _ =>
      checkEq (shape.map (·.1)) (.ok [1])⟩,
    test "the tree is the shared forbids, the dispatch, the shared permits, then halt" ⟨fun _ =>
      checkEq (shape.map (·.2.1)) (.ok true)⟩,
    test "no leaf of the dispatch has an item of the shared forbid" ⟨fun _ =>
      checkEq (shape.map (·.2.2)) (.ok true)⟩,
    test "the shared items are before the dispatch and the program ends with halt" ⟨fun _ =>
      checkEq order (some true)⟩,
    test "the decision program agrees with isAuthorized" ⟨fun _ =>
      checkEq mismatches (.ok [])⟩,
    test "a shared permit after the other permits by position is shared" ⟨fun _ =>
      checkEq sharedLast (.ok [3])⟩,
    test "the program with that shared permit agrees with isAuthorized" ⟨fun _ =>
      checkEq mismatchesLast (.ok [])⟩
  ]
]

end Tests.DecisionFactor
