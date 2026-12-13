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
  CedarcSpec.Exec.FullPath — the full program: a policy set as structured
  code (`Exec/IR.lean`), through a dispatch tree (`Exec/Tree.lean`).

  This is where the compiler decides how a policy set is evaluated for Cedar's
  whole response. The full program (`codeOf`) leaves in result slot `k` the
  status of policy `k` (`stat`: `1` satisfied, `0` not, `errStatus e` for an
  error), from which the authorizer builds the response. The decision program
  is built separately (`Exec/DecisionPath.lean`).

  Modes:

  * `plain`: every policy, in order.
  * `dispatch`: the action scope of a policy is decided at compile time for
    each action of the schema, from the schema's action hierarchy
    (`actionHolds`): on a request of an environment, the action entity's
    ancestors are the schema's (`InstanceOfActionSchemaEntry`). The actions
    are grouped by the policies whose scope may hold for them, and a request
    runs only the policies of its action's class (an `action` node of the tree,
    lowered to `dispatchIn`, `Exec/IR.lean`); a policy that does not run is not
    satisfied and has status `0`, which the slot already holds. The policies
    scoped to every action (`action`, `anyAction`) run after the dispatch,
    outside it, so that they are not copied into every class. The tree of a
    class is split by the type of the principal, then of the resource
    (`splitFull`, `typeIs` nodes), where the policies whose scopes are typed
    `false` in a group pay for the tests (`Exec/Cost.lean`). Policies pinned to a
    UID are indexed on it (`indexTree`, `uid` nodes).

  `fullTree` builds the tree, `schedule` (`Exec/Schedule.lean`) orders the items of
  its leaves, and `lowerTree` (`Exec/Tree.lean`) lowers it to code with the blocks
  of `Exec/Structure.lean`. This file decides which items run for a request and
  does not build a block or decide an error handler.

  Correctness: `Thm/Pass/`. Nothing here depends on the bytecode.
-/
module

public import CedarcSpec.Exec.IR
public import CedarcSpec.Exec.Tree
public import CedarcSpec.Exec.Schedule
public import CedarcSpec.Exec.ActionHolds
public import CedarcSpec.Exec.Structure
public import CedarcSpec.Exec.Cost
public import CedarcSpec.Exec.Compiler
public import Cedar.Spec.Policy
public import Cedar.Validation.Types

namespace Cedarc.FullPath
open Cedar.Spec Cedar.Validation
open Cedarc.IR Cedarc.Pass

/-- How the policies of a set are arranged. -/
public inductive Mode where
  | plain
  | dispatch
deriving Repr, DecidableEq, Inhabited

/-- A policy scoped to every action. -/
public def anyAction (p : Policy) : Bool :=
  match p.actionScope with
  | .actionScope .any => true
  | _ => false

/-- The classes of the actions of `envs` under equal sets of items that may
    hold, the class of the most actions last (it has no test). -/
public def actionClasses (envs : List TypeEnv) (items : List Item) : List (List EntityUID) :=
  (largestLast (·.2.length)
    (groupByKey (fun a => (items.filter (mayHold envs a)).map (·.1)) (envActions envs))).map (·.2)

/-- The items that may hold for some action of `us`. -/
public def liveIn (envs : List TypeEnv) (us : List EntityUID) (items : List Item) : List Item :=
  items.filter fun it => us.any (mayHold envs · it)

/-! ### Groups of environments by type

In a class of actions, a policy whose principal or resource scope is typed
`false` in every environment of a group (`principal is Subscriber` where the
principal is a `FreeMember`) evaluates to `false` there, without an error
(`Exec/Cost.lean`). Its status is `0`, which its slot already holds, so the code of
the group does not run it. `splitFull` splits a class on the principal's type, then
the resource's (`typeIs`), where the policies skipped pay for the tests. -/

/-! ### Policies pinned to a principal or a resource

A policy scoped to `principal == u` is satisfied only by the requests of the
principal `u`, and raises no error on the others (`pinOf`): its status stays `0`,
which its slot already holds. The full program runs every block of its class, in
any order, so the blocks of the policies pinned to a UID can follow the other
blocks and run only on the requests with that UID (`uid` node, `uidChain`, one
`jmpAct`). The index is one step and a `jmp` on every request, and it skips the
blocks of the other UIDs, which pays when every group is small against the rest
(`paysPinned`). -/

/-- The items `it` keeps in a group of environments `genvs`: those that may be
    satisfied or raise an error there (`liveFor`), unchanged. -/
public def liveRefine (_keep : List Bool) (genvs : List TypeEnv) (it : Item) : Option Item :=
  if liveFor genvs it then some it else none

/-- The tree of the items `L` on the environments `envs`, split on the type of each
    variable of `vs` in turn where the items skipped pay for the tests (`paysFull`),
    each leaf indexed on the pinned UIDs. -/
public abbrev splitFull : List Var → List TypeEnv → List Item → Tree Item :=
  splitTree (fun envs L => indexTree (fun it : Item => it.2.1) envs pinVars L) liveRefine
    (fun L grp => paysFull L (grp.map Prod.fst))

/-- The tree of the class `us`: its live items, split by type. -/
public def classTree (envs : List TypeEnv) (us : List EntityUID) (items : List Item) : Tree Item :=
  splitFull splitVars (envsOf envs us) (liveIn envs us items)

/-- The dispatch of `items` over the classes of actions: a leaf if there are no
    classes. -/
public def dispatchTree (envs : List TypeEnv) (items : List Item) : Tree Item :=
  match actionClasses envs items with
  | [] => .leaf envs items
  | cs => .action (cs.map fun us => (us, classTree envs us items))

/-- The tree of `items` by `mode`, for the environments `envs`: in `dispatch`, the
    dispatch of the policies scoped to some action, then the index of those
    scoped to every action. -/
public def fullTree (envs : List TypeEnv) (mode : Mode) (items : List Item) : Tree Item :=
  match mode with
  | .plain => .leaf envs items
  | .dispatch =>
    .seq (dispatchTree envs (items.filter (!anyAction ·.2.1)))
      (indexTree (fun it : Item => it.2.1) envs pinVars (items.filter (anyAction ·.2.1)))

/-- The code of `items` by `mode`, for the environments `envs`: the tree, with the
    order of the items of its leaves (`schedule`), lowered with the blocks of
    `Exec/Structure.lean`. `blk` is the block of an item outside any class and
    `blkIn us` is the block of an item in the class of actions `us`. -/
public def arrange (envs : List TypeEnv) (mode : Mode) (blk : Item → Code)
    (blkIn : List EntityUID → Item → Code) (items : List Item) : Code :=
  lowerTree blkIn blk (schedule (fullTree envs mode items))

/-- The policy is typed `false` by a safe typing (`Compiler.annIs false`) in every
    environment: it evaluates to `false` with no error on every request of the schema, so
    its result slot keeps the `0` it starts with and the full program has no block for it.
    Cedar's validator calls it `impossiblePolicy`; the converse does not hold, since
    `a && false` is typed `false` even when `a` can fail. -/
public def falseEverywhere (it : Item) : Bool := it.2.2.anns.all (Compiler.annIs false)

/-- The full program of a policy set: one result slot per policy, and a block
    for each policy that is not `falseEverywhere`. -/
public def codeOf (envs : List TypeEnv) (mode : Mode) (ps : List (Policy × Merged.MTypedExpr)) : Code :=
  .seq (arrange envs mode fullBlock (classBlock envs)
    ((index 0 ps).filter (!falseEverywhere ·))) .halt

end Cedarc.FullPath