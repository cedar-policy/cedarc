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
  Tests of the merge of the classes of actions with equal code in the decision program
  (`CedarcSpec/Exec/Simplify.lean`, `mergeAction`), on the shape of
  `Tests/DecisionClasses.lean`: three permits whose action scopes are disjoint lists of
  actions, and two actions no policy names.

  * the classes of the three lists have different keys (their policies differ) and the same
    code, `stop true`. The program of the dispatch tree has a body for each of them and the
    decision program has one: it has fewer `halt` instructions and fewer instructions, and the
    entries of the three lists of the `jmpAct` have one target;
  * `mergeAction` on chains built by hand: classes of equal code that are disjoint are merged
    (in the place of the first), a class whose code is that of the last class is dropped, a
    class whose code differs is kept, a chain whose classes share an action is not changed, and
    an expression is not equal to any code;
  * the program agrees with `isAuthorized` on a request of each action
    (`Tests.DecisionClasses`).
-/
import Tests.DecisionClasses
import Tests.Util
import CedarcSpec.Exec.Authorizer
import CedarcSpec.Exec.Simplify
import Cedar.Spec
import UnitTest.Run

namespace Tests.DecisionMerge

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarx Cedarx.Packed Cedarc Cedarc.IR
open UnitTest
open Tests.Util
open Tests.DecisionClasses (schema policies act mismatches)

/-- The instructions of the decision program before the merge: the code of the tree. -/
def unmerged : Except String (Array Instr) := do
  let envs := schema.environments
  let ms ← policies.mapM (mergedIn · envs)
  let c := Pass.lowerTree (fun _ => DecisionPath.block) DecisionPath.block
    (DecisionPath.decisionTree envs (Pass.index 0 (policies.zip ms)))
  let cp ← IR.assemble 1 c
  .ok cp.instrs

def halts (is : Array Instr) : Nat := (is.filter fun | .halt => true | _ => false).size

/-- The distinct targets of the `jmpAct` of the program. -/
def targets (is : Array Instr) : Nat :=
  is.foldl (fun n i => match i with
    | .jmpAct .action tbl _ => (tbl.map (·.2)).eraseDups.length + n
    | _ => n) 0

def shape : Except String (Nat × Nat × Nat × Nat × Nat × Nat) := do
  let a ← unmerged
  let b ← DecisionClasses.instrs
  .ok (a.size, b.size, halts a, halts b, targets a, targets b)

/-- Codes of three classes, `stop true`, a different code and `deny`. -/
def stopT : Code := DecisionPath.stop true
def other : Code := .seq (.lit false) (.seq (.setRes 0) .halt)

def u (n : Nat) : EntityUID := act n

def sameChain (c d : Code) : Bool := c.same d

/-- `chainBuild bs f` after `mergeAction`, as the classes and the last code. -/
def merged (bs : List (List EntityUID × Code)) (f : Code) : List (List EntityUID × Code) × Code :=
  chainOf (mergeAction (chainBuild bs f))

def mergeChecks : List (String × Bool) :=
  let m1 := merged [([u 1], stopT), ([u 2], stopT), ([u 3], stopT)] .halt
  let m2 := merged [([u 1], stopT), ([u 2], other), ([u 3], stopT)] .halt
  let m3 := merged [([u 1], stopT), ([u 2], stopT)] stopT
  let m4 := merged [([u 1], stopT), ([u 1, u 2], stopT)] .halt
  let m5 := merged [([u 1], .expr (.lit (.bool true) [])), ([u 2], .expr (.lit (.bool true) []))] .halt
  [("equal disjoint classes are one class with the UIDs of both",
      m1.1.length == 1 && (m1.1.map (·.1)) == [[u 1, u 2, u 3]]),
   ("a class with different code is kept, in order",
      (m2.1.map (·.1)) == [[u 1, u 3], [u 2]]),
   ("classes with the code of the last class are dropped", m3.1.isEmpty && sameChain m3.2 stopT),
   ("a chain whose classes share an action is not changed", m4.1.length == 2),
   ("an expression is not equal to any code", m5.1.length == 2)]

def tests : List (TestSuite IO) := [
  suite "merge of classes with equal code, decision only" [
    test "the merged program has fewer instructions and one body for the three lists" ⟨fun _ =>
      match shape with
      | .ok (n0, n1, h0, h1, t0, t1) =>
        checkEq (decide (n1 < n0), h0, h1, t0, t1) (true, 7, 3, 3, 1)
      | .error e => checkEq e ""⟩,
    test "mergeAction on chains built by hand" ⟨fun _ =>
      checkEq (mergeChecks.filterMap fun (n, ok) => if ok then none else some n) []⟩,
    test "the program agrees with isAuthorized on each action" ⟨fun _ =>
      checkEq mismatches (.ok [])⟩
  ]
]

end Tests.DecisionMerge
