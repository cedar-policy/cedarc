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
  Tests of the order of the items of a branch of the decision program
  (`CedarcSpec/Exec/DecisionPath.lean`, `sortByCost`).

  Three permits for every action, with conditions on the principal of 3, 1 and 2 disjuncts, and a
  forbid with 2 disjuncts, in that order of position.

  * `sortByCost` gives the items by the instructions of their blocks, the cheapest first (the forbid
    goes before the permit with the same number of disjuncts: its block is shorter);
  * the program agrees with `isAuthorized` on a request of each principal and action, including
    the principals of the later and of the earlier policy: the order of the items of a branch
    does not change the decision.
-/
import Tests.Differential
import Tests.DecisionFactor
import Tests.Util
import CedarcSpec.Exec.Authorizer
import CedarxSpec.Exec.Authorizer
import Cedar.Spec
import UnitTest.Run

namespace Tests.DecisionOrder

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarx Cedarx.Packed Cedarc
open UnitTest
open Tests.Util
open Tests.DecisionFactor (schema forAction requests entities)

def policies : Policies :=
  [forAction "p0" .permit none ["u", "v", "w"],
   forAction "p1" .permit none ["x"],
   forAction "p2" .permit none ["bad", "other"],
   forAction "f3" .forbid none ["bad", "worse"]]

def items : Except String (List Pass.Item) := do
  let envs := schema.environments
  let ms ← policies.mapM (mergedIn · envs)
  .ok (Pass.index 0 (policies.zip ms))

/-- The positions of the items before and after `sortByCost`, and their costs after it. -/
def order : Except String (List Nat × List Nat × List Nat) := do
  let L ← items
  let S := DecisionPath.sortByCost L
  .ok (L.map (·.1), S.map (·.1), S.map DecisionPath.blockCost)

def sortedByCost : Except String Bool := do
  let L ← items
  let cs := (DecisionPath.sortByCost L).map DecisionPath.blockCost
  .ok ((cs.zip cs.tail).all fun (a, b) => decide (a ≤ b))

def mismatches : Except String (List String) := do
  let dec ← compilePolicySet policies schema .decision
  let some store := Store.ofEntities entities | .error "store"
  .ok (requests.filterMap fun r =>
    if decideP dec r store == .ok (isAuthorized r entities policies).decision then none
    else some s!"{r.principal.eid} {r.action.eid}")

def tests : List (TestSuite IO) := [
  suite "order of the items of a branch of the decision program" [
    test "the items are sorted by the instructions of their blocks" ⟨fun _ =>
      checkEq sortedByCost (.ok true)⟩,
    test "the item with the shortest block goes first, the one with the 3-disjunct condition last" ⟨fun _ =>
      checkEq (order.map (·.2.1)) (.ok [1, 3, 2, 0])⟩,
    test "the order before sortByCost is the order of the positions" ⟨fun _ =>
      checkEq (order.map (·.1)) (.ok [0, 1, 2, 3])⟩,
    test "the decision program agrees with isAuthorized" ⟨fun _ =>
      checkEq mismatches (.ok [])⟩
  ]
]

end Tests.DecisionOrder
