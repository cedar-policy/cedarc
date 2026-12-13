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
  CedarcSpec.Exec.Tree — the dispatch tree of a policy set, and its
  lowering to structured code (`Exec/IR.lean`).

  A policy set is a list of items. The full program (`Exec/FullPath.lean`) has `Item`s
  (a policy, its position and its merged typing); the decision program
  (`Exec/DecisionPath.lean`) has its own items. A `Tree α` says how a program selects
  the items a request needs to run: its nodes are the tests the VM has, and its
  leaves are lists of items, for the request environments the leaf is correct for.
  Both programs build their trees with `indexTree` and `splitTree` below.

  * `leaf envs items`: the code of `items`, in order.
  * `action classes`: the tree of the class of actions that holds the request's
    action; the last class has no test (`dispatchIn`).
  * `typeIs v cases`: the tree of the case whose entity type is that of the
    request's variable `v`; the last case has no test (`typeChain`).
  * `uid v groups rest`: `rest`, then the tree of the group whose UID is that of
    the request's variable `v`, if there is one (`uidChain`).
  * `seq a b`: `a`, then `b`.
  * `halt`: end the program with the result slots (the decision program ends each
    of its leaves so).

  `lowerTree` gives the code. Its meaning is that of the code (`Code.exec`,
  `Semantics/IRSem.lean`): the lemmas on `dispatchIn`, `typeChain` and
  `uidChain` (`Thm/Pass/Blocks.lean`, `Thm/Pass/Pinned.lean`) are the lemmas of
  the nodes (`lowerTree_action`, `lowerTree_typeIs`, `lowerTree_uid`).

  The tree has a meaning of its own, with no early exit (`holds`,
  `Semantics/TreeSem.lean`): a leaf means that some of its items has a property, the
  nodes select a child by the request, and `seq` and the `rest` of `uid` are an OR. The
  `halt` node is only in the code. `Thm/Pass/Order.lean` proves that the code of a tree
  of one phase ends the run when that meaning holds.

  The code of an item is a parameter of the lowering, and the tree does not look
  inside it: `code` for the leaves outside any class, and `codeIn us` for the
  leaves under the class `us`. It is the block that P4 makes of the item
  (`Exec/Structure.lean`, `fullBlock` and `classBlock`), and the order of the
  items of a leaf is that of P3 (`Exec/Schedule.lean`). The tree has the
  dispatch only: no item, handler or result slot is built here.
-/
module

public import CedarcSpec.Exec.IR
public import CedarcSpec.Exec.MergedTyping
public import Cedar.Spec.Policy
public import Cedar.Validation.Types

namespace Cedarc.Pass
open Cedar.Spec Cedar.Validation
open Cedarc.IR

/-- A policy with its position (its result slot in the full program) and its
    merged typing. -/
public abbrev Item := Nat × Policy × Merged.MTypedExpr

/-- The policies with their positions, from `k`. -/
public def index (k : Nat) : List (Policy × Merged.MTypedExpr) → List Item
  | [] => []
  | (p, m) :: ps => (k, p, m) :: index (k + 1) ps

/-- A dispatch tree whose leaves hold items of type `α`. -/
public inductive Tree (α : Type) where
  /-- The items to run, for requests of the environments `envs`. -/
  | leaf (envs : List TypeEnv) (items : List α)
  /-- The tree of the first class that holds the request's action; the last
      class has no test. -/
  | action (classes : List (List EntityUID × Tree α))
  /-- The tree of the first case whose type is that of `v`; the last case has no
      test. -/
  | typeIs (v : Var) (cases : List (EntityType × Tree α))
  /-- `rest`, then the tree of the group whose UID is the request's `v`, if any. -/
  | uid (v : Var) (groups : List (EntityUID × Tree α)) (rest : Tree α)
  /-- `a`, then `b`. -/
  | seq (a b : Tree α)
  /-- End the program. -/
  | halt

mutual
/-- The code of a tree. `code` is the code of an item at this point, and `codeIn us`
    is the code of an item under the class of actions `us`. -/
public def lowerTree {α : Type} (codeIn : List EntityUID → α → Code) (code : α → Code) : Tree α → Code
  | .leaf _ items => seqs (items.map code)
  | .action cs => dispatchIn (lowerClasses codeIn cs)
  | .typeIs v cs => typeChain v (lowerCases codeIn code cs)
  | .uid v gs rest => .seq (lowerTree codeIn code rest) (uidChain v (lowerGroups codeIn code gs))
  | .seq a b => .seq (lowerTree codeIn code a) (lowerTree codeIn code b)
  | .halt => .halt

/-- The code of the classes of an `action` node. -/
public def lowerClasses {α : Type} (codeIn : List EntityUID → α → Code) :
    List (List EntityUID × Tree α) → List (List EntityUID × Code)
  | [] => []
  | (us, t) :: cs => (us, lowerTree codeIn (codeIn us) t) :: lowerClasses codeIn cs

/-- The code of the cases of a `typeIs` node. -/
public def lowerCases {α : Type} (codeIn : List EntityUID → α → Code) (code : α → Code) :
    List (EntityType × Tree α) → List (EntityType × Code)
  | [] => []
  | (t, c) :: cs => (t, lowerTree codeIn code c) :: lowerCases codeIn code cs

/-- The code of the groups of a `uid` node. -/
public def lowerGroups {α : Type} (codeIn : List EntityUID → α → Code) (code : α → Code) :
    List (EntityUID × Tree α) → List (EntityUID × Code)
  | [] => []
  | (u, c) :: gs => (u, lowerTree codeIn code c) :: lowerGroups codeIn code gs
end

mutual
/-- The items of each leaf of a tree, in order. -/
public def leafItems {α : Type} : Tree α → List (List α)
  | .leaf _ items => [items]
  | .action cs => leafItemsClasses cs
  | .typeIs _ cs => leafItemsCases cs
  | .uid _ gs rest => leafItems rest ++ leafItemsGroups gs
  | .seq a b => leafItems a ++ leafItems b
  | .halt => []

/-- `leafItems` on the classes of an `action` node. -/
public def leafItemsClasses {α : Type} : List (List EntityUID × Tree α) → List (List α)
  | [] => []
  | (_, t) :: cs => leafItems t ++ leafItemsClasses cs

/-- `leafItems` on the cases of a `typeIs` node. -/
public def leafItemsCases {α : Type} : List (EntityType × Tree α) → List (List α)
  | [] => []
  | (_, t) :: cs => leafItems t ++ leafItemsCases cs

/-- `leafItems` on the groups of a `uid` node. -/
public def leafItemsGroups {α : Type} : List (EntityUID × Tree α) → List (List α)
  | [] => []
  | (_, t) :: gs => leafItems t ++ leafItemsGroups gs
end

/-! ### The trees both programs build

The index of the items pinned to a UID and the split on the type of a request
variable are the same recursion in the full and the decision program. What differs
is the item (`pol` gives its policy), the leaf under the splits (`base`), how an
item is specialized to a group of environments (`refine`: `none` if the group drops
it) and the estimate of whether a split pays (`pays`, on the items of the branch
and, for each group, what `refine` made of each of them). -/

/-- The tree of the items `L`: for each variable of `vs` in turn, a `uid` node
    whose `rest` has the items not pinned on it, and whose groups have the pinned
    items, if indexing pays (`paysPinned`). -/
public def indexTree {α : Type} (pol : α → Policy) (envs : List TypeEnv) :
    List Var → List α → Tree α
  | [], L => .leaf envs L
  | v :: vs, L =>
    let gs := pinnedGroups (fun it => pinOf v (pol it)) L
    if paysPinned gs then
      .uid v (gs.map fun g => (g.1, .leaf envs g.2))
        (indexTree pol envs vs (L.filter fun it => (pinOf v (pol it)).isNone))
    else indexTree pol envs vs L

/-- The tree of the items `L` on the environments `envs`, split on the type of each
    variable of `vs` in turn where `pays` says so. A group is a type of `v`, its
    environments, and for each item of `L` what `refine` makes of it there; the
    subtree of a group has the items it keeps. `refine keep genvs` has `keep`, which
    of the environments of the branch the group has, and `genvs`, the group's. -/
public def splitTree {α : Type} (base : List TypeEnv → List α → Tree α)
    (refine : List Bool → List TypeEnv → α → Option α)
    (pays : List α → List ((EntityType × List TypeEnv) × List (Option α)) → Bool) :
    List Var → List TypeEnv → List α → Tree α
  | [], envs, L => base envs L
  | v :: vs, envs, L =>
    let gs := groupsOf v envs
    if gs.length ≤ 1 then splitTree base refine pays vs envs L else
    let grp := gs.map fun g => (g, L.map (refine (envs.map (varType v · == g.1)) g.2))
    if pays L grp then
      .typeIs v (grp.map fun x => (x.1.1, splitTree base refine pays vs x.1.2 (x.2.filterMap id)))
    else splitTree base refine pays vs envs L

/-! ### The level 2 pass on the phases

The trees `indexTree` builds are the phases of a leaf of the decision program (`Exec/DecisionPath.lean`).
The fixed level 2 sequence has one pass, `dropEmpty`, applied to each phase where it is built. -/

/-- An empty leaf next to a tree is dropped: nothing in it holds. -/
public def dropEmptyLeaf {α : Type} : Tree α → Tree α
  | .seq (.leaf _ []) b => b
  | .seq a (.leaf _ []) => a
  | t => t

mutual
/-- The tree with the empty leaves next to other trees dropped, in every `seq`, children first. -/
public def dropEmpty {α : Type} : Tree α → Tree α
  | .leaf envs items => .leaf envs items
  | .action cs => .action (dropEmptyClasses cs)
  | .typeIs v cs => .typeIs v (dropEmptyCases cs)
  | .uid v gs rest => .uid v (dropEmptyGroups gs) (dropEmpty rest)
  | .seq a b => dropEmptyLeaf (.seq (dropEmpty a) (dropEmpty b))
  | .halt => .halt

/-- `dropEmpty` on the classes of an `action` node. -/
public def dropEmptyClasses {α : Type} :
    List (List EntityUID × Tree α) → List (List EntityUID × Tree α)
  | [] => []
  | (us, t) :: cs => (us, dropEmpty t) :: dropEmptyClasses cs

/-- `dropEmpty` on the cases of a `typeIs` node. -/
public def dropEmptyCases {α : Type} :
    List (EntityType × Tree α) → List (EntityType × Tree α)
  | [] => []
  | (t, c) :: cs => (t, dropEmpty c) :: dropEmptyCases cs

/-- `dropEmpty` on the groups of a `uid` node. -/
public def dropEmptyGroups {α : Type} :
    List (EntityUID × Tree α) → List (EntityUID × Tree α)
  | [] => []
  | (u, c) :: gs => (u, dropEmpty c) :: dropEmptyGroups gs
end

/-- The phase of the items `L`: `indexTree`, then the level 2 sequence (`dropEmpty`). -/
public def phaseTree {α : Type} (pol : α → Policy) (envs : List TypeEnv) (vs : List Var)
    (L : List α) : Tree α :=
  dropEmpty (indexTree pol envs vs L)

end Cedarc.Pass
