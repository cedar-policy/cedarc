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
  CedarcSpec.Exec.Cost — the cost model of the split of the full path, on the
  lists of items at a leaf of the dispatch tree (`Exec/Tree.lean`).

  In a class of actions, a policy whose principal or resource scope is typed
  `false` in every environment of a group (`principal is Subscriber` where the
  principal is a `FreeMember`) evaluates to `false` there, without an error: the
  scopes come first in `Policy.toExpr`, and a scope never errs. Its status is
  `0`, which its slot already holds, so the code of the group does not run it
  (`liveFor`). Splitting the items on the type of a request variable pays when,
  in every group, the blocks skipped take at least the steps of the tests the
  request runs before its group (`paysFull`). The full program runs every block of
  its class, so this holds on every request.

  The number of steps of the tests of a type chain is `IR.testCost`, and the
  condition for indexing pinned items on a UID is `IR.paysPinned`, both in
  `Exec/IR.lean` because the decision path uses them too (`Exec/DecisionPath.lean`). The
  decision path's estimate of a split (`DecisionPath.pays`, `DecisionPath.saving`) is another
  function: it asks that the savings cover the tests at every point where a request can
  leave the branch, since a satisfied item ends the run, while `paysFull` sums the blocks a
  group skips, since the full program runs every block of its class. One function would
  change the output of one of the two paths.
-/
module

public import CedarcSpec.Exec.Tree
public import CedarcSpec.Exec.Structure
public import CedarcSpec.Exec.MergedTyping

namespace Cedarc.Pass
open Cedar.Spec Cedar.Validation
open Cedarc.IR

/-- The principal or the resource scope of `p` is typed `false` in `env`. -/
public def scopeFF (env : TypeEnv) (p : Policy) : Bool :=
  Merged.isFF (Merged.typeIn env p.principalScope.toExpr) ||
    Merged.isFF (Merged.typeIn env p.resourceScope.toExpr)

/-- The item may be satisfied or raise an error in some environment of `envs`. -/
public def liveFor (envs : List TypeEnv) (it : Item) : Bool :=
  !(envs.all (scopeFF · it.2.1))

/-- The fewest steps the full block of an item takes: two (an expression of one
    instruction, `setRes`) with no error handler, five with one (`tryBeg`,
    `tryEnd`, `jmp`). The handler is that of `fullBlock` (`needsHandler false` and the
    typing of the item over all the environments not safe, `Exec/Structure.lean`). The block of
    the item in a class of actions has the typing restricted to the class, which may be safe
    where this one is not, so this is an estimate and not a lower bound: the choice of a split
    depends on it and its correctness does not. -/
public def blockMin (it : Item) : Nat :=
  if needsHandler false it.2.1 && !safeAnns it.2.2 then 5 else 2

/-- Splitting the items `L` into the groups `gs` pays: in every group, the
    blocks skipped take at least the steps of the tests. The full program runs
    every block of its class, so this holds on every request. -/
public def paysFull (L : List Item) (gs : List (EntityType × List TypeEnv)) : Bool :=
  gs.zipIdx.all fun (g, k) =>
    testCost k gs.length ≤ ((L.filter fun it => !liveFor g.2 it).map blockMin).sum

end Cedarc.Pass
