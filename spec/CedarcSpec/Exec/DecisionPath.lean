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
  CedarcSpec.Exec.DecisionPath — the decision-only program: a policy set as structured
  code (`Exec/IR.lean`) that computes Cedar's decision and nothing else.

  Only the decision matters here, so an erroring policy is the same as an
  unsatisfied one, and the program uses Cedar's typing per request environment
  to remove work. It is built as the full program is (`Exec/FullPath.lean`): the items
  are the policies with their positions and their typing over all the environments
  (`Pass.Item`), a dispatch tree (`Exec/Tree.lean`) selects the items a request runs,
  and its leaves are lowered with the blocks of `Exec/Structure.lean` in the order
  of `Exec/Schedule.lean`. The typing of a policy is not computed again: the typing
  of an item over the environments of a class or of a group is the typing over all
  of them with the other environments' annotations filtered out (`Merged.restrict`),
  and the analyses are read from the annotations (`dropped`, `stops`, `safeItem`).

  * The tree has an `action` node: one branch per class of actions, each correct for
    the environments of its actions. The actions whose items are the same policies
    (by position), with the same safety and typings of the same profile, form one
    class (`classKey`), compiled once over all their environments; the class with the
    most actions is last and has no test (a request of an environment of the
    schema has one of the actions), so a schema with one action, or whose actions all
    get the same code, has no dispatch.
  * In a branch, an item typed `false` in every environment of the branch is
    dropped: it is never satisfied there (`type_of_is_sound`). This covers
    policies scoped to another action, to another principal or resource type,
    and conditions the typing decides.
  * What a conjunct of the policy (its principal, action and resource scopes, and
    the conjuncts of its condition) the typing decides `true` and safe in every
    environment of the branch compiles to is nothing: `compileAt` folds it.
  * A branch is split by the type of the principal, then of the resource
    (`splitTree`, `typeIs` nodes), and each group built over its environments,
    where the estimated steps saved cover the tests on every request (`pays`).
    The items pinned to a UID are indexed on it (`branchTree`, `uid` nodes).
  * A leaf means whether some forbid of its items is satisfied and whether some permit is,
    and the decision is no forbid and some permit (`Semantics/TreeSem.lean`). Its code runs
    its forbids, then its permits, then ends with the decision `deny`
    (`branchTree`, `Exec/Schedule.lean`). A policy whose typing is safe has no error
    handler. A policy the typing decides `true` is its decision itself, and the
    blocks after it in its phase are not emitted (`cut`).

  Correctness: `Thm/Pass/Decision.lean`: the meaning of the tree is Cedar's decision
  (`decisionTree_decides`), and the code computes it with the early exit (`codeOf_ok`).
-/
module

public import CedarcSpec.Exec.Policy
public import CedarxSpec.Exec.Load
public import CedarcSpec.Exec.IR
public import CedarcSpec.Exec.Tree
public import CedarcSpec.Exec.Structure
public import CedarcSpec.Exec.Schedule
public import CedarcSpec.Exec.Simplify
public import CedarcSpec.Exec.Safe
public import CedarcSpec.Exec.Assemble

open Cedarx

namespace Cedarc.DecisionPath
open Cedar.Spec Cedar.Validation
open Cedarc.IR Cedarc.Pass

/-! ### Specializing an item to some of the environments -/

/-- The item over the environments of `keep`, which are positions among those of its
    typing: its typing restricted to them (`Merged.restrict`), or `none` if the policy
    is typed `false` in all of them (`dropped`). Whether it is dropped is read from the
    annotations of the root, so the typing of a dropped policy is not copied. -/
public def restrictItem (keep : List Bool) (it : Item) : Option Item :=
  if (Merged.pick keep it.2.2.anns).all annFF then none
  else some (it.1, it.2.1, Merged.restrict keep it.2.2)

/-- What a group of environments makes of an item of its branch. `keep` has the group's
    environments among those of the branch. -/
public def refineItem (keep : List Bool) (_genvs : List TypeEnv) (it : Item) : Option Item :=
  restrictItem keep it

/-- What the code compiled from a node's typing depends on, besides its
    expression: whether it is dead everywhere and whether every environment
    types it `true`, or `false` (`Compiler.foldB`). -/
public def nodeProfile (m : Merged.MTypedExpr) : Bool × Bool × Bool :=
  (m.deadEverywhere, m.anns.all (Compiler.annIs true), m.anns.all (Compiler.annIs false))

mutual
/-- The profiles of the nodes of `m`. Two typings of an expression with the
    same profile, over two sets of environments, merge into a typing over both
    with that profile: the compiler folds and kills the same nodes in it. -/
public def profile : Merged.MTypedExpr → List (Bool × Bool × Bool)
  | m@(.lit _ _) | m@(.var _ _) => [nodeProfile m]
  | m@(.ite a b c _) => nodeProfile m :: (profile a ++ profile b ++ profile c)
  | m@(.and a b _) | m@(.or a b _) | m@(.binaryApp _ a b _) =>
    nodeProfile m :: (profile a ++ profile b)
  | m@(.unaryApp _ a _) | m@(.getAttr a _ _) | m@(.hasAttr a _ _) | m@(.extHasAttr a _ _ _) =>
    nodeProfile m :: profile a
  | m@(.set xs _) | m@(.call _ xs _) => nodeProfile m :: profileList xs
  | m@(.record axs _) => nodeProfile m :: profileRec axs

public def profileList : List Merged.MTypedExpr → List (Bool × Bool × Bool)
  | [] => []
  | x :: xs => profile x ++ profileList xs

public def profileRec : List (Attr × Merged.MTypedExpr) → List (Bool × Bool × Bool)
  | [] => []
  | (_, x) :: axs => profile x ++ profileRec axs
end

/-- The key of an action's items: the actions with the same key form a class. The items
    must be those of the same policies (their positions), with the same safety, and
    typings of the same profile: then the items over the environments of both have the
    code of the item of each, up to the attribute hints
    (`Thm/Pass/Merge.lean`, `profile_restrict_union`). A typing that differs (`resource is
    Property`, decided per action but not over both) puts the actions in different
    classes, and so does a policy that one action drops and the other keeps. -/
public def classKey (its : List Item) : List (Nat × Bool × List (Bool × Bool × Bool)) :=
  its.map fun it => (it.1, safeItem it, profile it.2.2)

/-! ### Branches on the principal's and the resource's type

An action can apply to several principal and resource types, and then its
branch serves several environments. Built for the environments of one type
only, a branch can drop more: the policies scoped to another type (`principal
is Subscriber`) and the scope tests that hold for every request of that type.
`splitTree` splits a branch on the type of the principal, then of the
resource (`typeIs`), when the estimate says it pays. -/

/-- The conjuncts of a typing of `a && b && ...`, left to right. -/
public def mflat : Merged.MTypedExpr → List Merged.MTypedExpr
  | .and a b _ => mflat a ++ mflat b
  | m => [m]

/-- The typings of the conjuncts of the typing of a policy's expression (`Policy.toExpr`):
    the principal, action and resource scopes, and the conjuncts of the condition. -/
public def conjunctsM : Merged.MTypedExpr → List Merged.MTypedExpr
  | .and p (.and a (.and r c _) _) _ => p :: a :: r :: mflat c
  | _ => []

/-- For each conjunct of the item's policy, whether it is kept: whether the typing does not
    decide it `true`, safely, in every environment of the item's typing. -/
public def keptConj (it : Item) : List Bool :=
  (conjunctsM it.2.2).map fun m => !m.anns.all (Compiler.annIs true)

/-- The conjuncts that `ko` keeps before the first that `ks` keeps: the tests that the
    item `ks` is of saves over the item `ko` is of, in each of which the request is
    sure to run. -/
public def saved (ko ks : List Bool) : Nat :=
  (((ko.zip ks).takeWhile fun x => !x.2).filter fun x => x.1).length

/-- The steps a policy's item in a group (`s`) saves over its item in the branch it
    replaces (`o`), as estimated: three for each conjunct `o` keeps that runs before the
    first conjunct `s` keeps, which is the cost of a scope test, and three for a policy
    the group drops. Conjuncts dropped after the first one `s` keeps may not run, and
    are not counted. -/
public def saving : Option Item → Option Item → Nat
  | some _, none => 3
  | some o, some s => 3 * saved (keptConj o) (keptConj s)
  | none, _ => 0

/-- The items of the branch `L` with what a group makes of each, in the order a branch
    runs them: the forbids, then the permits. -/
public def execOrder (L : List Item) (l : List (Option Item)) :
    List (Option Item × Option Item) :=
  let z := L.zip l
  (z.filter (!allowOf ·.1) ++ z.filter (allowOf ·.1)).map fun x => (some x.1, x.2)

/-- The savings cover the cost `tc` of the tests at every point a request can
    leave the branch: after each policy it runs (if that policy is satisfied),
    and at its end. -/
public def covers (tc : Nat) : List (Option Item × Option Item) → Nat → Bool
  | [], acc => tc ≤ acc
  | (o, s) :: r, acc =>
    let acc := acc + saving o s
    (o.isNone || tc ≤ acc) && covers tc r acc

/-- Splitting the branch of the items `L` into the groups `grp` pays: in every group,
    on every request, the estimated steps saved are at least the steps of the tests. -/
public def pays (L : List Item)
    (grp : List ((EntityType × List TypeEnv) × List (Option Item))) : Bool :=
  grp.zipIdx.all fun (g, k) => covers (testCost k grp.length) (execOrder L g.2) 0

/-- The instructions of the block of an item. -/
public def blockCost (it : Item) : Nat :=
  match IR.asm #[] 0 (block it) with
  | .ok (_, is) => is.length
  | .error _ => 0

/-- The items by the instructions of their blocks, the cheapest first, and in the order they
    had among equal ones. A request leaves a phase at the first item it satisfies, and the
    meaning of the leaf does not depend on the order (`Semantics/TreeSem.lean`): this runs the
    cheaper items first. The always-true item that ends its phase (`cut`) is usually the
    cheapest, so the items after it, which are not emitted, are more often those of the
    others. -/
@[expose] public def sortByCost (L : List Item) : List Item :=
  L.mergeSort (fun a b => blockCost a ≤ blockCost b)

/-- The leaf of the decision program for the items `L` of a branch: the forbids, then
    the permits (`Exec/Schedule.lean`), each indexed on the principal's and the
    resource's UID, then `deny`. `allow` is the effect of an item and `stops` whether
    it is always satisfied. -/
public def branchTree {α : Type} (pol : α → Policy) (allow stops : α → Bool)
    (envs : List TypeEnv) (L : List α) : Tree α :=
  .seq (phaseTree pol envs pinVars (runForbids allow stops L))
    (.seq (phaseTree pol envs pinVars (runPermits allow stops L)) .halt)

/-- The leaf without its `deny`: the forbids, then the permits. Where a branch is
    followed by the permits that every branch shares (`factored`), it falls through to
    them. -/
public def branchFall {α : Type} (pol : α → Policy) (allow stops : α → Bool)
    (envs : List TypeEnv) (L : List α) : Tree α :=
  .seq (phaseTree pol envs pinVars (runForbids allow stops L))
    (phaseTree pol envs pinVars (runPermits allow stops L))

/-- The tree of the items of a branch over `envs`, split by type where it pays. -/
public abbrev splitBranch : List Var → List TypeEnv → List Item → Tree Item :=
  splitTree (fun envs L => branchTree (fun it : Item => it.2.1) allowOf stops envs (sortByCost L))
    refineItem pays

/-- The items of each action of `envs`, over its own environments, from the items `all`
    over all of them. -/
public def perAction (envs : List TypeEnv) (all : List Item) :
    List (EntityUID × List Item) :=
  (envActions envs).map fun a =>
    (a, all.filterMap (restrictItem (envs.map fun env => [a].contains env.reqty.action)))

/-- The items of a class of actions, given those of each of its actions: a class of one
    action reuses them, a larger one is restricted to the environments of all its
    actions. -/
public def classItems (envs : List TypeEnv) (all : List Item) :
    List (EntityUID × List Item) → List Item
  | [(_, L)] => L
  | g => all.filterMap (restrictItem (envs.map fun env => (g.map Prod.fst).contains env.reqty.action))

/-- The classes of actions, each with the items of its actions, the class with the most
    actions last. -/
public def classList (envs : List TypeEnv) (all : List Item) :
    List (List (EntityUID × List Item)) :=
  (largestLast (·.2.length) (groupByKey (fun p => classKey p.2) (perAction envs all))).map (·.2)

/-! ### The items every class shares

A policy that every class of actions runs, with the same code in each, is copied into
every class. `factoredTree` runs the items at some positions once, outside the dispatch: their
forbids before the dispatch and their permits after it, and the classes fall through to
those instead of ending with `deny`, so the forbids still run before the permits. Which positions `decisionTree` hoists (`sharedPositions`) is a
choice for the size and the time of the program: the tree computes Cedar's decision for any
list of positions (`Thm/Pass/Decision.lean`, `factoredTree_ok`), permits included, and
`sharedPositions` picks the forbids (`hoistable`) and the permits that come after the other
permits of every leaf (`hoistableLast`). -/

/-- A forbid typed other than `false` in every environment, and not always satisfied, so that
    no `cut` depends on it.

    Only forbids are hoisted. A forbid is run on every request that no forbid before it
    satisfies, wherever it is, so running it before the dispatch does not change the time of
    the requests that are not denied. A permit is run until one is satisfied, and run last
    (after the permits of the class) it loses the early exit of the requests that it allows:
    hoisting the shared permits made `ops` and `tags_n_roles` 11% and 8% slower
    per request (`docs/COMPILER_PASSES.md` §3). A permit that comes after the other
    permits of every leaf by position loses nothing (`hoistableLast`). -/
public def hoistable (it : Item) : Bool :=
  it.2.2.anns.all (fun a => !annFF a) && !stops it && !allowOf it

/-- A permit typed other than `false` in every environment, and not always satisfied, that
    comes after every other permit of the leaves `leaves` by position. Run after the permits of
    the class, as `factoredTree` runs the shared permits, it comes where it did: it loses no early
    exit (`hoistable`). -/
public def hoistableLast (leaves : List (List Item)) (it : Item) : Bool :=
  it.2.2.anns.all (fun a => !annFF a) && !stops it && allowOf it &&
    leaves.all fun l => l.all fun o => !allowOf o || o.1 ≤ it.1

/-- What the code of an item depends on, besides its policy: its safety and the profile
    of its typing. -/
public def codeKey (it : Item) : Bool × List (Bool × Bool × Bool) :=
  (safeItem it, profile it.2.2)

/-- The tree of a class split by type, with the items of its leaves as they are. -/
public abbrev rawBranch : List Var → List TypeEnv → List Item → Tree Item :=
  splitTree (fun envs L => .leaf envs L) refineItem pays

/-- The positions of the policies whose item is in every leaf of every class, with the
    code of the item over all the environments (`codeKey`). With fewer than two classes
    there is no dispatch and none is shared. -/
public def sharedPositions (envs : List TypeEnv) (all : List Item)
    (cs : List (List (EntityUID × List Item))) : List Nat :=
  if cs.length < 2 then [] else
  let leaves := (cs.map fun g =>
    rawBranch splitVars (envsOf envs (g.map Prod.fst)) (classItems envs all g)).flatMap leafItems
  (all.filter fun a => (hoistable a || hoistableLast leaves a) &&
    leaves.all fun l => l.any fun it => it.1 == a.1 && codeKey it == codeKey a).map (·.1)

/-- The tree of a class split by type, without the items at the positions `S`. -/
public abbrev splitFall (S : List Nat) : List Var → List TypeEnv → List Item → Tree Item :=
  splitTree (fun envs L => branchFall (fun it : Item => it.2.1) allowOf stops envs
    (sortByCost (L.filter fun it => !S.contains it.1))) refineItem pays

/-- The dispatch tree with the items at the positions `S` run once: their forbids, the
    dispatch on the classes `cs`, whose branches fall through, then their permits, then
    `deny`. -/
public def factoredTree (envs : List TypeEnv) (all : List Item) (S : List Nat)
    (cs : List (List (EntityUID × List Item))) : Tree Item :=
  let H := all.filter fun it => S.contains it.1
  .seq (phaseTree (fun it : Item => it.2.1) envs pinVars (runForbids allowOf stops H))
    (.seq (.action (cs.map fun g => (g.map Prod.fst,
        splitFall S splitVars (envsOf envs (g.map Prod.fst)) (classItems envs all g))))
      (.seq (phaseTree (fun it : Item => it.2.1) envs pinVars (runPermits allowOf stops H))
        .halt))

/-- The dispatch tree of the decision program for the environments `envs`, from the items
    `all` of the policies over all of them: one branch per class of actions, or, if the
    classes share items (`sharedPositions`), `factoredTree`. -/
public def decisionTree (envs : List TypeEnv) (all : List Item) : Tree Item :=
  let cs := classList envs all
  let S := sharedPositions envs all cs
  if S.isEmpty then
    .action (cs.map fun g => (g.map Prod.fst,
      splitBranch splitVars (envsOf envs (g.map Prod.fst)) (classItems envs all g)))
  else factoredTree envs all S cs

/-- The code of the dispatch tree of the items `its`, before any level 3 step. -/
public def lowerItems (envs : List TypeEnv) (its : List Item) : Code :=
  lowerTree (fun _ => block) block (decisionTree envs its)

/-- The decision program of the items `its`: the code of the dispatch tree, with the classes of
    actions that have equal code merged (`mergeAction`, `Exec/Simplify.lean`). The template
    blocks and `forbidsProg` use this; `Steps.decisionCode` runs `lowerItems` and the
    level 3 sequence `Steps.decisionCode3`. -/
public def codeOfItems (envs : List TypeEnv) (its : List Item) : Code :=
  mergeAction (lowerItems envs its)

/-- The decision program of the policies with their merged typings over `envs` (from
    `typePolicies`, or `mergedIn` for a template block): the code of the
    dispatch tree, with the classes of actions that have equal code merged (`mergeAction`,
    `Exec/Simplify.lean`). -/
public def codeOf (envs : List TypeEnv) (pm : List (Policy × Merged.MTypedExpr)) : Code :=
  codeOfItems envs (index 0 pm)

end Cedarc.DecisionPath
