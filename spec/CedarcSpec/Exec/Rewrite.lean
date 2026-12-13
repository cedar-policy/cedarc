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
  CedarcSpec.Exec.Rewrite — the rewrites of the optimization passes `dedupConj` (level 0) and
  `dropDominated` (level 1), as plain functions (`OptPasses.lean` states and proves them as
  `Step`s; `Exec/Steps.lean` fixes their order).

  * `dedupPolicy` deletes the conjuncts of the `when` bodies of a policy that repeat an earlier
    conjunct: one of the scopes, an earlier condition, or an earlier conjunct of the same body.
    Reaching the later one means the earlier one was `true`.
  * `retypeWith` types the rewritten policy again (`mergedIn`) and keeps the input if nothing
    was deleted or the result does not type.
  * `dropDom` deletes an item that an earlier item of the leaf dominates (`dominates`): same
    effect and scopes, and each condition of the earlier item is a condition of the later one.
-/
module

public import CedarcSpec.Exec.Policy
public import CedarcSpec.Exec.Normalize
public import CedarcSpec.Exec.Tree

namespace Cedarc.Rewrite
open Cedar.Spec Cedarc Cedarc.Pass

/-- The conjuncts of `xs` that are not in `seen` or earlier in `xs`. -/
public def dedupList (seen : List Expr) : List Expr → List Expr
  | [] => []
  | x :: xs => if x ∈ seen then dedupList seen xs else x :: dedupList (x :: seen) xs

/-- The conjuncts of the body of a condition, in order. -/
public def spineList (b : Expr) : List Expr := (Normalize.spineE b).1 :: (Normalize.spineE b).2

/-- `foldAnd`, with `true` for no conjunct. -/
public def foldL : List Expr → Expr
  | [] => .lit (.bool true)
  | h :: t => Normalize.foldAnd h t

/-- The body with the conjuncts that are in `seen` or earlier in it deleted. -/
public def dedupBody (seen : List Expr) (b : Expr) : Expr := foldL (dedupList seen (spineList b))

/-- What is true once the condition `c` has been passed: it, and the conjuncts of its body. -/
public def condSeen (c : Condition) : List Expr :=
  c.toExpr :: match c.kind with
    | .when => spineList c.body
    | .unless => []

/-- The condition with the conjuncts of its body that are in `seen` deleted (`unless` is kept). -/
public def dedupCond (seen : List Expr) (c : Condition) : Condition :=
  match c.kind with
  | .when => { c with body := dedupBody seen c.body }
  | .unless => c

public def dedupConds (seen : List Expr) : Conditions → Conditions
  | [] => []
  | c :: cs => dedupCond seen c :: dedupConds (condSeen c ++ seen) cs

/-- The policy with the repeated conjuncts of its `when` bodies deleted. -/
public def dedupPolicy (p : Policy) : Policy :=
  { p with condition :=
      dedupConds [p.principalScope.toExpr, p.actionScope.toExpr, p.resourceScope.toExpr] p.condition }

/-- `dedupPolicy`, with the typing of the result computed again (`mergedIn`). The input is kept
    if no conjunct was deleted (then its typing is the input's) or if the result does not
    type. -/
public def retypeWith (envs : List Cedar.Validation.TypeEnv) (a : Policy × Merged.MTypedExpr) :
    Policy × Merged.MTypedExpr :=
  if (dedupPolicy a.1).condition = a.1.condition then a
  else match mergedIn (dedupPolicy a.1) envs with
    | .ok n => (dedupPolicy a.1, n)
    | .error _ => a

/-- `Q` has the effect and the scopes of `P`, and each condition of `Q` is a condition of `P`:
    if `P` is satisfied, `Q` is. -/
public def dominates (Q P : Policy) : Bool :=
  decide (Q.effect = P.effect) && decide (Q.principalScope = P.principalScope) &&
    decide (Q.actionScope = P.actionScope) && decide (Q.resourceScope = P.resourceScope) &&
    Q.condition.all fun c => decide (c ∈ P.condition)

/-- The items of `rest` that no item of `before` (the items before them in the original list)
    dominates. -/
public def dropDom : List Item → List Item → List Item
  | _, [] => []
  | before, it :: rest =>
    (if before.any (fun q => dominates q.2.1 it.2.1) then [] else [it]) ++
      dropDom (it :: before) rest

end Cedarc.Rewrite
