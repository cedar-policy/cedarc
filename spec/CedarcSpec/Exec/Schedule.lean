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
  CedarcSpec.Exec.Schedule — the order of the items of each leaf of a dispatch
  tree (P3 `schedule`, `docs/COMPILER_PASSES.md` §2.6).

  `schedule` runs between the construction of the tree (`Exec/FullPath.lean`) and the
  structuring of its items into blocks (`Exec/Structure.lean`). It decides the
  order of the items of a leaf and keeps the rest of the tree. In the full program
  every block runs and each writes its own result slot, so the order does not
  change a result; `scheduleLeaf` is the identity, and the items of a leaf stay in
  the order of the policies (`schedule_id`, `Thm/Pass/Tree.lean`). A pass that reorders
  them replaces `scheduleLeaf` and shows that its order is a permutation, for which
  `blocks_perm` (`Thm/Pass/Full.lean`) gives the same result slots.

  The decision program (`Exec/DecisionPath.lean`) schedules by `runForbids` and `runPermits`:
  the forbids of a leaf, then its permits, each up to the first item that is always
  satisfied (`cut`), because a satisfied item ends the run. The order and the cut are
  part of the leaf the dispatch indexes, so the decision program applies them where it
  builds the leaf (`branchTree`), and not in this file. The cost estimates `paysPinned`
  and `pays` read the leaf, so moving them changes the compiled policy sets. The meaning of the tree
  does not depend on them: it has no early exit (`Semantics/TreeSem.lean`), and the order
  of the forbids before the permits, and the `cut`, matter only to the code
  (`Thm/Pass/DecisionTree.lean`, `branchTree_exec`; `cut_sat` for the `cut`).
-/
module

public import CedarcSpec.Exec.Tree

namespace Cedarc.Pass
open Cedar.Spec Cedar.Validation

/-- The order of the items of a leaf with environments `envs`. The identity: the
    order of the policies. -/
public def scheduleLeaf (_envs : List TypeEnv) (items : List Item) : List Item := items

mutual
/-- The tree with `f` applied to the items of each leaf. -/
public def mapLeaves {α : Type} (f : List TypeEnv → List α → List α) : Tree α → Tree α
  | .leaf envs items => .leaf envs (f envs items)
  | .action cs => .action (mapClasses f cs)
  | .typeIs v cs => .typeIs v (mapCases f cs)
  | .uid v gs rest => .uid v (mapGroups f gs) (mapLeaves f rest)
  | .seq a b => .seq (mapLeaves f a) (mapLeaves f b)
  | .halt => .halt

/-- `mapLeaves` on the classes of an `action` node. -/
public def mapClasses {α : Type} (f : List TypeEnv → List α → List α) :
    List (List EntityUID × Tree α) → List (List EntityUID × Tree α)
  | [] => []
  | (us, t) :: cs => (us, mapLeaves f t) :: mapClasses f cs

/-- `mapLeaves` on the cases of a `typeIs` node. -/
public def mapCases {α : Type} (f : List TypeEnv → List α → List α) :
    List (EntityType × Tree α) → List (EntityType × Tree α)
  | [] => []
  | (t, c) :: cs => (t, mapLeaves f c) :: mapCases f cs

/-- `mapLeaves` on the groups of a `uid` node. -/
public def mapGroups {α : Type} (f : List TypeEnv → List α → List α) :
    List (EntityUID × Tree α) → List (EntityUID × Tree α)
  | [] => []
  | (u, c) :: gs => (u, mapLeaves f c) :: mapGroups f gs
end

/-- The tree with the items of each leaf in the order `scheduleLeaf` gives. -/
public def schedule (t : Tree Item) : Tree Item := mapLeaves scheduleLeaf t

end Cedarc.Pass

namespace Cedarc.DecisionPath

/-- The items up to the first that always holds (`stops`), which decides its phase:
    the ones after it do not run. -/
public def cut {α : Type} (stops : α → Bool) : List α → List α
  | [] => []
  | it :: its => if stops it then [it] else it :: cut stops its

/-- The items of a leaf the decision program runs first: its forbids (`allow` is
    `false`), up to the first that always holds. -/
public def runForbids {α : Type} (allow stops : α → Bool) (L : List α) : List α :=
  cut stops (L.filter (!allow ·))

/-- The items of a leaf it runs after them: its permits, up to the first that always
    holds. -/
public def runPermits {α : Type} (allow stops : α → Bool) (L : List α) : List α :=
  cut stops (L.filter allow)

end Cedarc.DecisionPath
