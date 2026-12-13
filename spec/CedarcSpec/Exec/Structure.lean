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
  CedarcSpec.Exec.Structure — the code of an item: its block, with the store of
  its result slot and, if it needs one, an error handler (P4 `structure`,
  `docs/COMPILER_PASSES.md` §2.6).

  The full program leaves in result slot `k` the status of policy `k`. The block of
  the item `(k, p, m)` evaluates `p` with its typing `m` and stores the status in
  slot `k` (`setRes`); under an error handler that stores the error status
  (`setErr`) if `p` can raise an error. `needsHandler` (the policy is not its scope) and
  `safeAnns` (the typing `m` is not safe) decide whether it can. The dispatch tree (`Exec/Tree.lean`, `Exec/FullPath.lean`) takes the
  blocks as they are and does not look inside them.

  * `fullBlock`: the block of an item outside any class of actions.
  * `classBlock envs us`: the block of an item in the class `us`. If the action
    scope holds for every action of the class (`mustHold`), the dispatch has decided
    it, and the block has the typing over the class's environments (`classTyping`),
    where the scope is typed `true` and `compileAt` does not compile it
    (`Compiler.annIs`).

  The decision program (`Exec/DecisionPath.lean`) has its own blocks (`DecisionPath.block`) for the
  same items: the decision of a satisfied item ends the run, and an item whose typing
  is safe in every environment of the leaf (`safeItem`) has no handler; one whose
  typing decides it `true` there (`stops`) is only the decision. Both are read from the
  annotations of the item's typing (`Merged.MTypedExpr`), which is the typing of the policy
  over the leaf's environments (`Merged.restrict`), so nothing is typed again.

  Correctness of the blocks: `Thm/Pass/Blocks.lean`, `Thm/Pass/Full.lean`,
  `Thm/Pass/Decision.lean`.
-/
module

public import CedarcSpec.Exec.IR
public import CedarcSpec.Exec.Tree
public import CedarcSpec.Exec.ActionHolds
public import CedarcSpec.Exec.MergedTyping
public import CedarcSpec.Exec.Compiler
public import CedarcSpec.Exec.Safe
public import Cedar.Spec.Policy
public import Cedar.Validation.Types

namespace Cedarc.Pass
open Cedar.Spec Cedar.Validation
open Cedarc.IR

/-- A policy whose expression is its scope (no `when`/`unless` condition), with
    an action scope other than `action in [...]`. It evaluates to a boolean,
    never to an error (`Thm/Pass/Blocks.lean`, `scopeOnly_bool`). -/
public def scopeOnly (p : Policy) : Bool :=
  p.condition.isEmpty && match p.actionScope with
    | .actionScope _ => true
    | .actionInAny _ => false

/-- The policy with its action scope replaced by `action`. Where the scope
    holds, it evaluates as the policy (`Thm/Pass/Blocks.lean`,
    `toExpr_dropAction`). -/
public def dropAction (p : Policy) : Policy := { p with actionScope := .actionScope .any }

/-- Whether the policy `p` may need an error handler, from the policy alone. `decided` is
    whether the dispatch has decided the action scope for the request: the scope
    does not raise an error where it holds, so the decision is on the policy without
    it (`dropAction`). The policy needs no handler if it is its scope (`scopeOnly`),
    which evaluates to a boolean (`needsHandler_bool`). The block also has none if the
    typing of the policy is safe (`safeAnns`, `block`). -/
public def needsHandler (decided : Bool) (p : Policy) : Bool :=
  !scopeOnly (if decided then dropAction p else p)

/-- The annotation is dead, or its typed expression raises none of the errors the typing
    allows, with the entity reads that an earlier conjunct guards counted as safe: it has no
    unguarded entity read (`readsT`; this is `safeTC [] tx`). -/
public def annSafe : Merged.Ann → Bool
  | none => true
  | some (.ok s) =>
    match s.reads with
    | some [] => true
    | _ => false
  | some (.error _) => false

/-- The typing `m` is safe in every environment: the policy raises none of the errors the
    typing allows, so on a request of one of the environments it evaluates to a boolean
    (`itemSafe_of_merged`, `Thm/Authorization/PolicyCorrect.lean`). -/
public def safeAnns (m : Merged.MTypedExpr) : Bool := m.anns.all annSafe

/-- The code of the policy expression `m.untyped` with the typing `m`, from its leading conjuncts. The
    conjuncts of the expression in order are the scopes and then the conditions (`Policy.toExpr`). A
    leading conjunct the typing decides `true` is not compiled (`Compiler.isTrue`). A leading
    conjunct whose typing is safe (`safeAnns`) cannot raise an error: it is evaluated outside the
    error handler, and the code of the rest runs only where it is `true` (`Code.guard`). The first
    conjunct that is not safe, and everything after it, is `tail`, which holds the handler. Where
    a safe conjunct is `false` the policy is `false`, and the handler is not entered
    (`Thm/Pass/Peel.lean`). -/
public def peel (tail : Merged.MTypedExpr → Code) : Merged.MTypedExpr → Code
  | m@(.and ml mr _) =>
    if Compiler.isTrue ml then peel tail mr
    else if safeAnns ml then .guard ml (peel tail mr)
    else tail m
  | m => tail m

/-- The code that stores the status of the policy expression `m.untyped` in slot `k`
    under an error handler that stores the error status. -/
public def handledRes (k : Nat) (m : Merged.MTypedExpr) : Code :=
  .handle (.seq (.expr m) (.setRes k)) (.setErr k)

/-- The block of an item with the typing `m` for its policy: the status of the policy
    into its slot, under an error handler if `needsHandler decided` and the typing `m`
    is not safe (`safeAnns`). The handler covers the policy from its first conjunct that is
    not safe (`peel`). -/
public def block (decided : Bool) (it : Item) (m : Merged.MTypedExpr) : Code :=
  if needsHandler decided it.2.1 && !safeAnns m then peel (handledRes it.1) m
  else .seq (.expr m) (.setRes it.1)

/-- Full program: the status of the policy into its slot. -/
public def fullBlock (it : Item) : Code := block false it it.2.2

/-- The typing of an item over the environments of the actions of `us`: the typing
    over `envs` with the annotations of the other environments filtered out
    (`Merged.restrict`). `typeOf` does not run again. -/
public def classTyping (envs : List TypeEnv) (us : List EntityUID) (m : Merged.MTypedExpr) : Merged.MTypedExpr :=
  Merged.restrict (envs.map fun env => us.contains env.reqty.action) m

/-- The full block of an item in the class `us`: if the action scope holds for
    every action of the class, the dispatch has decided it, and the block has the
    policy's typing over the class's environments (`classTyping`) and the handler
    decision of `needsHandler true`. Otherwise it is `fullBlock`. -/
public def classBlock (envs : List TypeEnv) (us : List EntityUID) (it : Item) : Code :=
  if us.all (mustHold envs · it) then block true it (classTyping envs us it.2.2)
  else fullBlock it

end Cedarc.Pass

namespace Cedarc.DecisionPath
open Cedar.Spec Cedar.Validation
open Cedarc.IR Cedarc.Pass

/-- The annotation is typed `false`, by a typing that may raise errors. -/
public def annFF : Merged.Ann → Bool
  | some (.ok s) => match s.ty with
    | .bool .ff => true
    | _ => false
  | _ => false

/-- The item is typed `false` in every environment of its typing: it is never satisfied
    there, an error counting as not satisfied. -/
public def dropped (it : Item) : Bool := it.2.2.anns.all annFF

/-- The item's typing is safe in every environment: the policy raises none of the errors
    the typing allows, so its block needs no handler. -/
public def safeItem (it : Item) : Bool := safeAnns it.2.2

/-- The item's typing decides it `true`, safely, in every environment: its block is the
    decision itself, and the blocks after it in its phase are not emitted (`cut`). -/
public def stops (it : Item) : Bool := it.2.2.anns.all (Compiler.annIs true)

/-- The effect of the item: `true` for a permit. -/
public def allowOf (it : Item) : Bool := it.2.1.effect == .permit

/-- End the run with the decision of a satisfied policy. -/
public def stop (allow : Bool) : Code :=
  if allow then .seq (.lit true) (.seq (.setRes 0) .halt) else .halt

/-- The code that ends the run with the decision of the policy expression `m.untyped` if
    it is satisfied, under an error handler: an error counts as not satisfied. -/
public def handledStop (allow : Bool) (m : Merged.MTypedExpr) : Code :=
  .handle (.seq (.expr m) (.cond (stop allow) .skip)) .skip

/-- The block of an item: end with its decision if it is satisfied. The expression is the
    policy's, compiled from the item's typing, which folds what the typing decides
    (`Compiler.compileAt`). If the typing is not safe, the error handler covers the policy
    from its first conjunct that is not safe (`Pass.peel`). -/
public def block (it : Item) : Code :=
  if stops it then stop (allowOf it) else
  if safeItem it then .seq (.expr it.2.2) (.cond (stop (allowOf it)) .skip)
  else peel (handledStop (allowOf it)) it.2.2

end Cedarc.DecisionPath
