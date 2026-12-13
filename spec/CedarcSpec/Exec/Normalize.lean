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
  CedarcSpec.Exec.Normalize — the conjuncts of a condition that repeat a subexpression
  are nested to the right (`docs/COMPILER_PASSES.md` §3).

  `compileAt` shares a subexpression of the leftmost path of a node that occurs again in
  it (`Exec/Compiler.lean`, `cands`). A condition `c₀ && c₁ && ... && cₙ` is nested to the
  left, so the root shares only what the leftmost conjunct `c₀` evaluates first, and each
  other conjunct is compiled alone: a read that `cᵢ` and a later conjunct both make is made
  twice. Nested to the right, `c₀ && (c₁ && (... && cₙ))`, the node that holds `cᵢ` and the
  conjuncts after it shares what `cᵢ` evaluates first and the later conjuncts repeat.
  `&&` is associative in Cedar's evaluator, so the two forms evaluate to the same
  result (`Thm/Authorization/Normalize.lean`, `evaluate_conjAny`).

  `rassocBody` nests to the right the conjuncts of a body from the first one that has a
  node of its leftmost path (`candE`) that a later conjunct contains, and leaves the
  conjuncts before it nested to the left, where their jumping code is flat. `normMerged` takes
  the policy with its typing from the typing pass (`typePolicies`) and returns the rewritten
  policy with the typing rewritten along with it (`rassocPolicyM`, `splitPolicyM`): it does not
  type the policy again. Only the `&&` nodes of the re-associated spine and the `&&` and `!`
  nodes above it get new annotations, which `andM` and `notM` compute from those of their
  children with the slim forms of Cedar's combinators (`Merged.andSlim` for `typeOfAnd`,
  `Merged.notSlim` for `typeOfUnaryApp .not`), as `Merged.atype` does with the full ones.
  The conjuncts keep their typings: each one is typed under the same capabilities in the two
  forms, because `∪` on capabilities is associative. That the result is the merged typing of the
  rewritten policy is `Thm/Authorization/NormalizeTyped.lean`, `mergedIn_typed`.
-/
module

public import CedarcSpec.Exec.Policy
public import CedarcSpec.Exec.Compiler
public import CedarcSpec.Exec.Structure
public import Cedar.Spec.Policy
public import Cedar.Validation.Types

namespace Cedarc.Normalize
open Cedar.Spec Cedar.Validation

/-- The nodes `x` evaluates first, from its first child down (`Compiler.leftPath` on the
    expression). -/
public def leftPathE : Expr → List Expr
  | .ite a _ _ | .and a _ | .or a _ | .unaryApp _ a | .binaryApp _ a _
  | .getAttr a _ | .hasAttr a _ | .extHasAttr a _ _ => a :: leftPathE a
  | .set (a :: _) | .call _ (a :: _) => a :: leftPathE a
  | .record ((_, a) :: _) => a :: leftPathE a
  | _ => []

/-- A node worth sharing (`Compiler.worth`). -/
public def worthE : Expr → Bool
  | .lit _ | .var _ | .and _ _ | .or _ _ | .ite _ _ _ => false
  | _ => true

mutual
/-- What it costs to evaluate `x`, in the units of one instruction on a variable or a literal:
    a read of an attribute of the principal or the resource is an entity lookup and counts
    five, one of an attribute of a record (`context`) counts three, `has` counts three. -/
public def costE : Expr → Nat
  | .lit _ | .var _ => 1
  | .getAttr (.var .context) _ => 3
  | .getAttr a _ => costE a + 4
  | .hasAttr a _ | .extHasAttr a _ _ => costE a + 2
  | .ite a b c => 1 + costE a + costE b + costE c
  | .and a b | .or a b | .binaryApp _ a b => 1 + costE a + costE b
  | .unaryApp _ a => 1 + costE a
  | .set xs | .call _ xs => 1 + costEList xs
  | .record axs => 1 + costERec axs

public def costEList : List Expr → Nat
  | [] => 0
  | x :: xs => costE x + costEList xs

public def costERec : List (Attr × Expr) → Nat
  | [] => 0
  | (_, x) :: axs => costE x + costERec axs
end

/-- The conjunct `y` has a node worth sharing, `y` itself or on its leftmost path, that
    some later conjunct `ys` contains. -/
public def candE (y : Expr) (ys : List Expr) : Bool :=
  (y :: leftPathE y).any fun s => worthE s && 5 ≤ costE s && ys.any fun z => 0 < Compiler.occE s z

/-- The index of the first conjunct of `ys` with a node that a later one contains. -/
public def shareIdx : List Expr → Option Nat
  | [] => none
  | y :: ys => if candE y ys then some 0 else (shareIdx ys).map (· + 1)

/-- The first conjunct of `b` and the others, in order: `b` is `foldAnd h t`. -/
public def spineE : Expr → Expr × List Expr
  | .and a b => ((spineE a).1, (spineE a).2 ++ [b])
  | e => (e, [])

/-- `((h && t₀) && t₁) && ...`. -/
public def foldAnd : Expr → List Expr → Expr
  | a, [] => a
  | a, r :: R => foldAnd (.and a r) R

/-- `h && (t₀ && (t₁ && ...))`. -/
public def conjAny : Expr → List Expr → Expr
  | y, [] => y
  | y, z :: zs => .and y (conjAny z zs)

/-- The body with the conjuncts from the `i`-th nested to the right, those before it nested to the
    left. -/
public def rassocAt (i : Nat) (b : Expr) : Expr :=
  let L := (spineE b).1 :: (spineE b).2
  match L.drop i with
  | [] => b
  | s :: S =>
    match L.take i with
    | [] => conjAny s S
    | h :: t => .and (foldAnd h t) (conjAny s S)

/-- The body with the conjuncts from the first that shares a node with a later one nested to
    the right, those before it nested to the left. -/
public def rassocBody (b : Expr) : Expr :=
  match shareIdx ((spineE b).1 :: (spineE b).2) with
  | none => b
  | some i => rassocAt i b

/-- The policy with the bodies of its conditions rewritten (`rassocBody`). -/
public def rassocPolicy (p : Policy) : Policy :=
  { p with condition := p.condition.map fun c => { c with body := rassocBody c.body } }

/-! ### The typing of the rewritten policy -/

/-- The result of a node from its annotation (`Merged.ATree.res`). -/
public def annRes : Merged.Ann → Except Unit Merged.Slim
  | some r => r
  | none => .error ()

/-- The annotation of `x && y` in one environment from those of `x` and `y`, as `Merged.atype`
    computes it: dead if `x` is, the error of `x` if it has one, `typeOfAnd` otherwise
    (`Merged.andSlim`). -/
public def andAnn : Merged.Ann → Merged.Ann → Merged.Ann
  | none, _ => none
  | some (.error ()), _ => some (.error ())
  | some (.ok s), a => some (Merged.andSlim s (annRes a))

/-- The annotation of `!x` in one environment from that of `x`, as `Merged.atype` computes it
    (`Merged.notSlim`). -/
public def notAnn : Merged.Ann → Merged.Ann
  | none => none
  | some r => some (Merged.notSlim r)

/-- The typing of `a && b` from the typings of `a` and `b`. -/
public def andM (a b : Merged.MTypedExpr) : Merged.MTypedExpr := .and a b (List.zipWith andAnn a.anns b.anns)

/-- The typing of `!a` from the typing of `a`. -/
public def notM (a : Merged.MTypedExpr) : Merged.MTypedExpr := .unaryApp .not a (a.anns.map notAnn)

/-- The typing of an `&&` node with `f` and `g` applied to the typings of its operands. -/
public def andR (f g : Merged.MTypedExpr → Merged.MTypedExpr) : Merged.MTypedExpr → Merged.MTypedExpr
  | .and a b _ => andM (f a) (g b)
  | m => m

/-- The typing of a `!` node with `f` applied to the typing of its operand. -/
public def notR (f : Merged.MTypedExpr → Merged.MTypedExpr) : Merged.MTypedExpr → Merged.MTypedExpr
  | .unaryApp .not a _ => notM (f a)
  | m => m

/-- The typing of `(a && b) && c` turned into that of `a && (b && c)`. -/
public def rotR : Merged.MTypedExpr → Merged.MTypedExpr
  | .and (.and a b _) c _ => andM a (andM b c)
  | m => m

/-- `rotR` `n` times. -/
public def rotN : Nat → Merged.MTypedExpr → Merged.MTypedExpr
  | 0, m => m
  | n + 1, m => rotR (rotN n m)

/-- How many times `rassocAt i b` turns `(a && b) && c` into `a && (b && c)` at the root of `b`:
    `foldAnd A (s :: S)` becomes `A && conjAny s S` in `S.length` turns. -/
public def rassocCount (i : Nat) (b : Expr) : Nat :=
  let L := (spineE b).1 :: (spineE b).2
  match L.drop i with
  | [] => 0
  | _ :: S =>
    match L.take i with
    | [] => S.length - 1
    | _ :: _ => S.length

/-- The typing of `rassocAt i b` from the typing of `b`. `rassocBody` and `splitPolicy` both use it. -/
public def rassocAtM (i : Nat) (b : Expr) : Merged.MTypedExpr → Merged.MTypedExpr :=
  rotN (rassocCount i b)

/-- The typing of `rassocBody b` from the typing of `b`. -/
public def rassocBodyM (b : Expr) : Merged.MTypedExpr → Merged.MTypedExpr :=
  match shareIdx ((spineE b).1 :: (spineE b).2) with
  | none => id
  | some i => rassocAtM i b

/-- The typing of a condition of kind `k` with `f` applied to the typing of its body. -/
public def condM : ConditionKind → (Merged.MTypedExpr → Merged.MTypedExpr) → Merged.MTypedExpr → Merged.MTypedExpr
  | .when, f => f
  | .unless, f => notR f

/-- The typing of `Conditions.toExpr` with the `i`-th function applied to the typing of the
    `i`-th condition. -/
public def condsM : List (Merged.MTypedExpr → Merged.MTypedExpr) → Merged.MTypedExpr → Merged.MTypedExpr
  | [] => id
  | [f] => f
  | f :: g :: gs => andR f (condsM (g :: gs))

/-- The typing of `principal && (action && (resource && conditions))` with `f` applied to the
    typing of the conditions. -/
public def policyM (f : Merged.MTypedExpr → Merged.MTypedExpr) : Merged.MTypedExpr → Merged.MTypedExpr :=
  andR id (andR id (andR id f))

/-- The typing of `rassocPolicy p` from the typing of `p`. -/
public def rassocPolicyM (p : Policy) : Merged.MTypedExpr → Merged.MTypedExpr :=
  policyM (condsM (p.condition.map fun c => condM c.kind (rassocBodyM c.body)))

/-- The policy for the compiler and its merged typing, from `p` and its merged typing `m` (the
    typing pass, `typePolicies`): `rassocPolicy p` and its typing, rewritten from `m`. -/
public def normMergedShare (p : Policy) (m : Merged.MTypedExpr) : Policy × Merged.MTypedExpr :=
  (rassocPolicy p, rassocPolicyM p m)

/-- The number of conjuncts of the left spine of a typing (the spine `spineE` takes apart), and the
    longest prefix of them that is safe (`Pass.safeAnns`). The prefix of the first `n` conjuncts is
    the left operand of the `n`-th `&&` node, and a safe prefix has only safe prefixes. -/
public def spineSafe : Merged.MTypedExpr → Nat × Nat
  | .and a b anns =>
    let r := spineSafe a
    if Pass.safeAnns (.and a b anns) then (r.1 + 1, r.1 + 1) else (r.1 + 1, r.2)
  | m => (1, if Pass.safeAnns m then 1 else 0)

/-- Where to cut the body of a condition from its typing: after the longest safe prefix of its
    conjuncts, if it is not empty and at least two conjuncts follow it. If one follows, the
    prefix is already the left operand of the body and the body needs no rewrite. -/
public def cutIdx (m : Merged.MTypedExpr) : Option Nat :=
  let r := spineSafe m
  if 1 ≤ r.2 && r.2 + 2 ≤ r.1 then some r.2 else none

/-- The typing of the body of the first condition, from the typing of the policy
    `principal && (action && (resource && conditions))`. -/
public def firstBodyM (p : Policy) : Merged.MTypedExpr → Option Merged.MTypedExpr
  | .and _ (.and _ (.and _ mc _) _) _ =>
    match p.condition with
    | [_] => some mc
    | _ :: _ :: _ => match mc with | .and a _ _ => some a | _ => none
    | [] => none
  | _ => none

/-- The index to cut the first condition at, if it is a `when` (an `unless` body is under a `!`). -/
public def policyCut (p : Policy) (m : Merged.MTypedExpr) : Option Nat :=
  match p.condition with
  | c :: _ =>
    match c.kind with
    | .when => (firstBodyM p m).bind cutIdx
    | .unless => none
  | [] => none

/-- The policy with the body of its first condition cut at `k` (`rassocAt`). -/
public def splitPolicy (k : Nat) (p : Policy) : Policy :=
  match p.condition with
  | c :: cs => { p with condition := { c with body := rassocAt k c.body } :: cs }
  | [] => p

/-- The typing of `splitPolicy k p` from the typing of `p`. -/
public def splitPolicyM (k : Nat) (p : Policy) : Merged.MTypedExpr → Merged.MTypedExpr :=
  match p.condition with
  | [c] => policyM (condM c.kind (rassocAtM k c.body))
  | c :: _ :: _ => policyM (andR (condM c.kind (rassocAtM k c.body)) id)
  | [] => id

/-- The policy for the compiler and its merged typing, from `p` and its merged typing `m`:
    `normMergedShare`, then cut after the leading safe conjuncts of its first condition
    (`splitPolicy`) if there is a cut (`policyCut`). The typing is rewritten with the policy. -/
public def normMerged (p : Policy) (m : Merged.MTypedExpr) : Policy × Merged.MTypedExpr :=
  let (q, m) := normMergedShare p m
  match policyCut q m with
  | none => (q, m)
  | some k => (splitPolicy k q, splitPolicyM k q m)

/-- `normMerged` on each policy with its typing. -/
public def normAll (ps : Policies) (ms : List Merged.MTypedExpr) : List (Policy × Merged.MTypedExpr) :=
  (ps.zip ms).map fun (p, m) => normMerged p m

end Cedarc.Normalize
