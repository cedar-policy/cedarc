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
  CedarcSpec.Exec.MergedTyping — typing a policy under every request
  environment of a schema at once (`docs/COMPILER_DESIGN.md` §3).

  Cedar's validator typechecks a policy once per request environment
  (`typecheckPolicyWithEnvironments`), each time on the policy with that
  environment's action substituted for `action` (`typecheckPolicy`). The typed
  results differ in shape from `p.toExpr` and from each other: `typeOfAnd`
  returns only the typed left operand when it has type `ff`, `typeOfOr` when it
  has type `tt`, and `typeOfIf` copies the live branch over the dead one. So they
  cannot be merged after the fact.

  Instead, `atype env x c` walks `x` itself and, at every node, records what
  `typeOf` computes there, calling the same combinators (`typeOfIf`,
  `typeOfAnd`, …) on its children's results. A child that `typeOf` does not
  consult in `env` (the right operand of a `&&` whose left operand has type
  `ff`, the dead branch of an `if`, …) is recorded as dead (`ann = none`). The
  walk never fails: errors are recorded too, so the root's annotation is
  exactly `typeOf (substituteAction env.reqty.action x) c env`
  (`Thm/MergedTyping.lean`, `atype_agrees`).

  `merge x ts` puts the trees of all environments together: an `MTypedExpr` has the
  shape of `x` and, at each node, the list of that node's annotations, one per
  environment. A node whose annotations are all `none` is evaluated by no
  request of the schema. The `MTypedExpr` keeps only what the later passes read of
  each result (`Slim`): the type, the safety of the typed expression, its
  unguarded entity reads and its `has` tests, or that it is an error.
-/
module

public import Cedar.Validation.Typechecker
public import Cedar.Validation.Validator
public import CedarcSpec.Exec.Safe

namespace Cedarc.Merged
open Cedar.Spec
open Cedar.Validation

/-! ### One environment -/

/-- `x` as `typecheckPolicy` types it under `env`: `env`'s action substituted
    for the `action` variable. -/
public def subst (env : TypeEnv) (x : Expr) : Expr :=
  substituteAction env.reqty.action x

/-- The typing of one node in one environment. `ann` is `none` if the node is
    dead in that environment (`typeOf` does not consult it), otherwise what
    `typeOf` returns for it. `kids` are the children in the order of `Expr`'s
    constructor arguments; a dead node has no children recorded. -/
public inductive ATree where
  | node (ann : Option ResultType) (kids : List ATree)

namespace ATree

public instance : Inhabited ATree := ⟨.node none []⟩

/-- The tree of a dead node. -/
public def dead : ATree := .node none []

public def ann : ATree → Option ResultType
  | .node a _ => a

public def kids : ATree → List ATree
  | .node _ ks => ks

/-- Child `i`; a missing child is dead. -/
public def kid (t : ATree) (i : Nat) : ATree := t.kids.getD i dead

/-- The result of a node as a combinator argument. A dead node's result is
    never consulted by the combinator of its parent (`atype_agrees`); the error
    here is a placeholder. -/
public def res (t : ATree) : ResultType :=
  match t.ann with
  | some r => r
  | none   => .error .emptySetErr

end ATree

open ATree in
mutual

/-- The typing tree of `x` under `env` with capabilities `c`, as `typeOf`
    computes it on `subst env x`. -/
public def atype (env : TypeEnv) : Expr → Capabilities → ATree
  | .lit p, _ => .node (some (typeOfLit p env)) []
  | .var .action, _ => .node (some (typeOfLit (.entityUID env.reqty.action) env)) []
  | .var v, _ => .node (some (typeOfVar v env)) []
  | .ite x₁ x₂ x₃, c =>
    let t₁ := atype env x₁ c
    match t₁.res with
    | .error e => .node (some (.error e)) [t₁, dead, dead]
    | .ok (ty₁, c₁) =>
      let t₂ := match ty₁.typeOf with
        | .bool .ff => dead
        | _ => atype env x₂ (c ∪ c₁)
      let t₃ := match ty₁.typeOf with
        | .bool .tt => dead
        | _ => atype env x₃ c
      .node (some (typeOfIf (ty₁, c₁) t₂.res t₃.res)) [t₁, t₂, t₃]
  | .and x₁ x₂, c =>
    let t₁ := atype env x₁ c
    match t₁.res with
    | .error e => .node (some (.error e)) [t₁, dead]
    | .ok (ty₁, c₁) =>
      let t₂ := match ty₁.typeOf with
        | .bool .ff => dead
        | _ => atype env x₂ (c ∪ c₁)
      .node (some (typeOfAnd (ty₁, c₁) t₂.res)) [t₁, t₂]
  | .or x₁ x₂, c =>
    let t₁ := atype env x₁ c
    match t₁.res with
    | .error e => .node (some (.error e)) [t₁, dead]
    | .ok (ty₁, c₁) =>
      let t₂ := match ty₁.typeOf with
        | .bool .tt => dead
        | _ => atype env x₂ c
      .node (some (typeOfOr (ty₁, c₁) t₂.res)) [t₁, t₂]
  | .unaryApp op₁ x₁, c =>
    let t₁ := atype env x₁ c
    .node (some (do let (ty₁, _) ← t₁.res; typeOfUnaryApp op₁ ty₁)) [t₁]
  | .binaryApp op₂ x₁ x₂, c =>
    let t₁ := atype env x₁ c
    let t₂ := atype env x₂ c
    .node (some (do
      let (ty₁, _) ← t₁.res
      let (ty₂, _) ← t₂.res
      typeOfBinaryApp op₂ ty₁ ty₂ (subst env x₁) (subst env x₂) c env)) [t₁, t₂]
  | .hasAttr x₁ a, c =>
    let t₁ := atype env x₁ c
    .node (some (do let (ty₁, _) ← t₁.res; typeOfHasAttr ty₁ (subst env x₁) a c env)) [t₁]
  | .extHasAttr x₁ a as, c =>
    let t₁ := atype env x₁ c
    .node (some (do
      let (ty₁, _) ← t₁.res
      let (bty, c') ← typeOfExtHasAttr ty₁ (subst env x₁) (a :: as) c env
      ok (TypedExpr.extHasAttr ty₁ a as (.bool bty)) c')) [t₁]
  | .getAttr x₁ a, c =>
    let t₁ := atype env x₁ c
    .node (some (do let (ty₁, _) ← t₁.res; typeOfGetAttr ty₁ (subst env x₁) a c env)) [t₁]
  | .set xs, c =>
    let ts := atypeList env xs c
    .node (some (do
      let tys ← ts.mapM fun t => justType t.res
      typeOfSet tys)) ts
  | .record axs, c =>
    let ats := atypeRec env axs c
    .node (some (do
      let atys ← ats.mapM fun (a₁, t) => t.res.map fun (ty, _) => (a₁, ty)
      ok (.record atys (.record (Cedar.Data.Map.make
        (atys.map fun (a, ty) => (a, .required ty.typeOf))))))) (ats.map Prod.snd)
  | .call xfn xs, c =>
    let ts := atypeList env xs c
    .node (some (do
      let tys ← ts.mapM fun t => justType t.res
      typeOfCall xfn tys (xs.map (subst env)))) ts

/-- `atype` on each element. -/
public def atypeList (env : TypeEnv) : List Expr → Capabilities → List ATree
  | [], _ => []
  | x :: xs, c => atype env x c :: atypeList env xs c

/-- `atype` on each field value. -/
public def atypeRec (env : TypeEnv) : List (Attr × Expr) → Capabilities → List (Attr × ATree)
  | [], _ => []
  | (a, x) :: axs, c => (a, atype env x c) :: atypeRec env axs c

end

/-! ### Slim annotations

What the passes after the typing read of a node typed `tx` in one environment: its type, whether
it is safe (`safeT`, for `Compiler.annIs`), its unguarded entity reads (`readsT`; `safeTC [] tx`
is `readsT tx = some []`, for `Pass.annSafe`) and its `has` tests (`guardsT`). The reads and the
tests give the annotation of a new `&&` node from those of its operands (`andSlim`), which
`Normalize` needs. The capabilities are left out: no pass reads them. `Compiler.annIs`,
`Pass.annSafe`, `DecisionPath.annFF` and `Compiler.attrHint` read this form; that they give the
answers they gave on the full annotation is in `Thm/MergedTyping/Slim.lean`. -/

public structure Slim where
  ty : CedarType
  safe : Bool
  reads : Option (List (Expr × Attr))
  guards : List (Expr × Attr)
deriving DecidableEq, Repr

/-- A slim annotation: `none` if the node is dead, `.error ()` for a type error. -/
public abbrev Ann := Option (Except Unit Slim)

public def slimT (tx : TypedExpr) : Slim := ⟨tx.typeOf, safeT tx, readsT tx, guardsT tx⟩

public def slimRes : ResultType → Except Unit Slim
  | .ok (tx, _) => .ok (slimT tx)
  | .error _ => .error ()

public def slimAnn : Option ResultType → Ann := Option.map slimRes

/-- `typeOfAnd` on slim annotations: the left operand if it is typed `ff`, otherwise the
    conjunction of both if both are booleans, otherwise an error. -/
public def andSlim (s₁ : Slim) (r₂ : Except Unit Slim) : Except Unit Slim :=
  match s₁.ty with
  | .bool .ff => .ok s₁
  | .bool ty₁ =>
    match r₂ with
    | .error () => .error ()
    | .ok s₂ =>
      let mk (ty : BoolType) : Except Unit Slim :=
        .ok { ty := .bool ty, safe := s₁.safe && s₂.safe,
              reads := andReads s₁.reads s₂.reads s₁.guards, guards := s₁.guards ++ s₂.guards }
      match s₂.ty with
      | .bool .ff => mk .ff
      | .bool .tt => mk ty₁
      | .bool _ => mk .anyBool
      | _ => .error ()
  | _ => .error ()

/-- `typeOfUnaryApp .not` on slim annotations. -/
public def notSlim : Except Unit Slim → Except Unit Slim
  | .ok s =>
    match s.ty with
    | .bool b => .ok { ty := .bool b.not, safe := s.safe, reads := s.reads, guards := [] }
    | _ => .error ()
  | .error () => .error ()

/-- The type of a node that is typed (what `Compiler.attrHint` reads). -/
public def annTy : Ann → Option CedarType
  | some (.ok s) => some s.ty
  | _ => none

/-- The slim annotation of a typing tree's node. -/
public def ATree.sann (t : ATree) : Ann := slimAnn t.ann

/-! ### All environments -/

/-- A typed expression for all environments of a schema at once: the shape of
    the policy's expression, and at each node one slim annotation per environment
    (`none`: dead in that environment). -/
public inductive MTypedExpr where
  | lit (p : Prim) (anns : List Ann)
  | var (v : Var) (anns : List Ann)
  | ite (cond thenExpr elseExpr : MTypedExpr) (anns : List Ann)
  | and (a b : MTypedExpr) (anns : List Ann)
  | or (a b : MTypedExpr) (anns : List Ann)
  | unaryApp (op : UnaryOp) (expr : MTypedExpr) (anns : List Ann)
  | binaryApp (op : BinaryOp) (a b : MTypedExpr) (anns : List Ann)
  | getAttr (expr : MTypedExpr) (attr : Attr) (anns : List Ann)
  | hasAttr (expr : MTypedExpr) (attr : Attr) (anns : List Ann)
  | extHasAttr (expr : MTypedExpr) (attr : Attr) (attrs : List Attr) (anns : List Ann)
  | set (ls : List MTypedExpr) (anns : List Ann)
  | record (map : List (Attr × MTypedExpr)) (anns : List Ann)
  | call (xfn : ExtFun) (args : List MTypedExpr) (anns : List Ann)

namespace MTypedExpr

public instance : Inhabited MTypedExpr := ⟨.lit (.bool false) []⟩

public def anns : MTypedExpr → List Ann
  | .lit _ a | .var _ a | .ite _ _ _ a | .and _ _ a | .or _ _ a | .unaryApp _ _ a
  | .binaryApp _ _ _ a | .getAttr _ _ a | .hasAttr _ _ a | .extHasAttr _ _ _ a
  | .set _ a | .record _ a | .call _ _ a => a

/-- No request of any environment evaluates this node. -/
public def deadEverywhere (m : MTypedExpr) : Bool := m.anns.all Option.isNone

end MTypedExpr

mutual

/-- Merge the typing trees `ts` (one per environment) of `x` into one `MTypedExpr`. -/
public def merge : Expr → List ATree → MTypedExpr
  | .lit p, ts => .lit p (ts.map ATree.sann)
  | .var v, ts => .var v (ts.map ATree.sann)
  | .ite x₁ x₂ x₃, ts =>
    .ite (merge x₁ (ts.map (·.kid 0))) (merge x₂ (ts.map (·.kid 1))) (merge x₃ (ts.map (·.kid 2)))
      (ts.map ATree.sann)
  | .and x₁ x₂, ts => .and (merge x₁ (ts.map (·.kid 0))) (merge x₂ (ts.map (·.kid 1))) (ts.map ATree.sann)
  | .or x₁ x₂, ts => .or (merge x₁ (ts.map (·.kid 0))) (merge x₂ (ts.map (·.kid 1))) (ts.map ATree.sann)
  | .unaryApp op x₁, ts => .unaryApp op (merge x₁ (ts.map (·.kid 0))) (ts.map ATree.sann)
  | .binaryApp op x₁ x₂, ts =>
    .binaryApp op (merge x₁ (ts.map (·.kid 0))) (merge x₂ (ts.map (·.kid 1))) (ts.map ATree.sann)
  | .getAttr x₁ a, ts => .getAttr (merge x₁ (ts.map (·.kid 0))) a (ts.map ATree.sann)
  | .hasAttr x₁ a, ts => .hasAttr (merge x₁ (ts.map (·.kid 0))) a (ts.map ATree.sann)
  | .extHasAttr x₁ a as, ts => .extHasAttr (merge x₁ (ts.map (·.kid 0))) a as (ts.map ATree.sann)
  | .set xs, ts => .set (mergeList xs ts 0) (ts.map ATree.sann)
  | .record axs, ts => .record (mergeRec axs ts 0) (ts.map ATree.sann)
  | .call xfn xs, ts => .call xfn (mergeList xs ts 0) (ts.map ATree.sann)

/-- `merge` on the elements, the first being child `i` of the trees `ts`. -/
public def mergeList : List Expr → List ATree → Nat → List MTypedExpr
  | [], _, _ => []
  | x :: xs, ts, i => merge x (ts.map (·.kid i)) :: mergeList xs ts (i + 1)

/-- `merge` on the field values, the first being child `i` of the trees `ts`. -/
public def mergeRec : List (Attr × Expr) → List ATree → Nat → List (Attr × MTypedExpr)
  | [], _, _ => []
  | (a, x) :: axs, ts, i => (a, merge x (ts.map (·.kid i))) :: mergeRec axs ts (i + 1)

end

/-! ### One walk for all environments

`atypeAll x sts` types `x` in all environments at once and builds the `MTypedExpr` directly, without
a typing tree per environment. `sts` holds, per environment, `none` if `x` is dead there,
otherwise `x` with the environment's action substituted and the capabilities. The walk returns
the `MTypedExpr` and, per environment, the full result of the node (`none` where dead), which the
parent's combinator consumes. It equals `merge` of the per-environment `atype`
(`Thm/MergedTyping/All.lean`, `atypeAll_merge`). It is the reference walk (`typeAllIn` in
`Exec/Policy.lean`); the typing pass runs `atypeC` below, which is equal to it over the environments
of a schema (`Thm/MergedTyping/Classes.lean`, `typeAllC_eq`). -/

/-- One environment at a node: `none` if the node is dead there, otherwise the node's
    expression with the action substituted, and the capabilities. -/
public abbrev AIn (α : Type) := TypeEnv × Option (α × Capabilities)

/-- The result of a node as a combinator argument (as `ATree.res`). -/
public def resOf : Option ResultType → ResultType
  | some r => r
  | none   => .error .emptySetErr

/-- The first child of a substituted expression (the expression itself on a leaf, never used). -/
public def kid0E : Expr → Expr
  | .ite x _ _ | .and x _ | .or x _ | .unaryApp _ x | .binaryApp _ x _ | .getAttr x _
  | .hasAttr x _ | .extHasAttr x _ _ => x
  | x => x

/-- The second child of a substituted expression. -/
public def kid1E : Expr → Expr
  | .ite _ x _ | .and _ x | .or _ x | .binaryApp _ _ x => x
  | x => x

/-- The third child of a substituted `if`. -/
public def kid2E : Expr → Expr
  | .ite _ _ x => x
  | x => x

/-- The elements of a substituted set or the arguments of a call. -/
public def elemsE : Expr → List Expr
  | .set xs | .call _ xs => xs
  | _ => []

/-- The fields of a substituted record. -/
public def fieldsE : Expr → List (Attr × Expr)
  | .record axs => axs
  | _ => []

public def headE : List Expr → Expr
  | x :: _ => x
  | [] => .lit (.bool false)

public def headRE : List (Attr × Expr) → Expr
  | (_, x) :: _ => x
  | [] => .lit (.bool false)

/-- The inputs of a child: each live environment's expression replaced by `f` of it. -/
public def downE {α β : Type} (f : α → β) (sts : List (AIn α)) : List (AIn β) :=
  sts.map fun (env, i) => (env, i.map fun (y, c) => (f y, c))

/-- The input of the right operand of `&&` or the then-branch of `if`: dead where the first
    operand is an error or typed `ff`, otherwise under the capabilities `c ∪ c₁`. -/
public def ffIn (f : Expr → Expr) : AIn Expr → Option ResultType → AIn Expr
  | (env, none), _ => (env, none)
  | (env, some (y, c)), r₁ => (env, match resOf r₁ with
    | .error _ => none
    | .ok (ty₁, c₁) => match ty₁.typeOf with
      | .bool .ff => none
      | _ => some (f y, c ∪ c₁))

/-- The input of the right operand of `||` or the else-branch of `if`: dead where the first
    operand is an error or typed `tt`, otherwise under the capabilities `c`. -/
public def ttIn (f : Expr → Expr) : AIn Expr → Option ResultType → AIn Expr
  | (env, none), _ => (env, none)
  | (env, some (y, c)), r₁ => (env, match resOf r₁ with
    | .error _ => none
    | .ok (ty₁, _) => match ty₁.typeOf with
      | .bool .tt => none
      | _ => some (f y, c))

/-- A leaf's result in one environment. -/
public def leafOut (f : TypeEnv → ResultType) : AIn Expr → Option ResultType
  | (env, i) => i.map fun _ => f env

public def iteOut : AIn Expr → Option ResultType → Option ResultType → Option ResultType →
    Option ResultType
  | (_, none), _, _, _ => none
  | (_, some _), r₁, r₂, r₃ => some (match resOf r₁ with
    | .error e => .error e
    | .ok (ty₁, c₁) => typeOfIf (ty₁, c₁) (resOf r₂) (resOf r₃))

public def andOut : AIn Expr → Option ResultType → Option ResultType → Option ResultType
  | (_, none), _, _ => none
  | (_, some _), r₁, r₂ => some (match resOf r₁ with
    | .error e => .error e
    | .ok (ty₁, c₁) => typeOfAnd (ty₁, c₁) (resOf r₂))

public def orOut : AIn Expr → Option ResultType → Option ResultType → Option ResultType
  | (_, none), _, _ => none
  | (_, some _), r₁, r₂ => some (match resOf r₁ with
    | .error e => .error e
    | .ok (ty₁, c₁) => typeOfOr (ty₁, c₁) (resOf r₂))

public def unaryOut (op : UnaryOp) : AIn Expr → Option ResultType → Option ResultType
  | (_, none), _ => none
  | (_, some _), r₁ => some (do let (ty₁, _) ← resOf r₁; typeOfUnaryApp op ty₁)

public def binaryOut (op : BinaryOp) : AIn Expr → Option ResultType → Option ResultType →
    Option ResultType
  | (_, none), _, _ => none
  | (env, some (y, c)), r₁, r₂ => some (do
    let (ty₁, _) ← resOf r₁
    let (ty₂, _) ← resOf r₂
    typeOfBinaryApp op ty₁ ty₂ (kid0E y) (kid1E y) c env)

public def hasAttrOut (a : Attr) : AIn Expr → Option ResultType → Option ResultType
  | (_, none), _ => none
  | (env, some (y, c)), r₁ => some (do let (ty₁, _) ← resOf r₁; typeOfHasAttr ty₁ (kid0E y) a c env)

public def extHasAttrOut (a : Attr) (as : List Attr) : AIn Expr → Option ResultType →
    Option ResultType
  | (_, none), _ => none
  | (env, some (y, c)), r₁ => some (do
    let (ty₁, _) ← resOf r₁
    let (bty, c') ← typeOfExtHasAttr ty₁ (kid0E y) (a :: as) c env
    ok (TypedExpr.extHasAttr ty₁ a as (.bool bty)) c')

public def getAttrOut (a : Attr) : AIn Expr → Option ResultType → Option ResultType
  | (_, none), _ => none
  | (env, some (y, c)), r₁ => some (do let (ty₁, _) ← resOf r₁; typeOfGetAttr ty₁ (kid0E y) a c env)

public def setOut : Option (List ResultType) → Option ResultType :=
  Option.map fun rs => do
    let tys ← rs.mapM justType
    typeOfSet tys

public def recordOut : Option (List (Attr × ResultType)) → Option ResultType :=
  Option.map fun ars => do
    let atys ← ars.mapM fun (a₁, r) => r.map fun (ty, _) => (a₁, ty)
    ok (.record atys (.record (Cedar.Data.Map.make
      (atys.map fun (a, ty) => (a, .required ty.typeOf)))))

public def callOut (xfn : ExtFun) : AIn Expr → Option (List ResultType) → Option ResultType
  | (_, some (y, _)), some rs => some (do
    let tys ← rs.mapM justType
    typeOfCall xfn tys (elemsE y))
  | _, _ => none

mutual

/-- The typing of `x` in all environments of `sts` at once: the `MTypedExpr` and the result of the
    root per environment. -/
public def atypeAll : Expr → List (AIn Expr) → MTypedExpr × List (Option ResultType)
  | .lit p, sts =>
    let rs := sts.map (leafOut (typeOfLit p))
    (.lit p (rs.map slimAnn), rs)
  | .var .action, sts =>
    let rs := sts.map (leafOut fun env => typeOfLit (.entityUID env.reqty.action) env)
    (.var .action (rs.map slimAnn), rs)
  | .var v, sts =>
    let rs := sts.map (leafOut (typeOfVar v))
    (.var v (rs.map slimAnn), rs)
  | .ite x₁ x₂ x₃, sts =>
    let (m₁, rs₁) := atypeAll x₁ (downE kid0E sts)
    let (m₂, rs₂) := atypeAll x₂ (List.zipWith (ffIn kid1E) sts rs₁)
    let (m₃, rs₃) := atypeAll x₃ (List.zipWith (ttIn kid2E) sts rs₁)
    let rs := List.zipWith (fun ((s, r₁), r₂) r₃ => iteOut s r₁ r₂ r₃) ((sts.zip rs₁).zip rs₂) rs₃
    (.ite m₁ m₂ m₃ (rs.map slimAnn), rs)
  | .and x₁ x₂, sts =>
    let (m₁, rs₁) := atypeAll x₁ (downE kid0E sts)
    let (m₂, rs₂) := atypeAll x₂ (List.zipWith (ffIn kid1E) sts rs₁)
    let rs := List.zipWith (fun (s, r₁) r₂ => andOut s r₁ r₂) (sts.zip rs₁) rs₂
    (.and m₁ m₂ (rs.map slimAnn), rs)
  | .or x₁ x₂, sts =>
    let (m₁, rs₁) := atypeAll x₁ (downE kid0E sts)
    let (m₂, rs₂) := atypeAll x₂ (List.zipWith (ttIn kid1E) sts rs₁)
    let rs := List.zipWith (fun (s, r₁) r₂ => orOut s r₁ r₂) (sts.zip rs₁) rs₂
    (.or m₁ m₂ (rs.map slimAnn), rs)
  | .unaryApp op x₁, sts =>
    let (m₁, rs₁) := atypeAll x₁ (downE kid0E sts)
    let rs := List.zipWith (unaryOut op) sts rs₁
    (.unaryApp op m₁ (rs.map slimAnn), rs)
  | .binaryApp op x₁ x₂, sts =>
    let (m₁, rs₁) := atypeAll x₁ (downE kid0E sts)
    let (m₂, rs₂) := atypeAll x₂ (downE kid1E sts)
    let rs := List.zipWith (fun (s, r₁) r₂ => binaryOut op s r₁ r₂) (sts.zip rs₁) rs₂
    (.binaryApp op m₁ m₂ (rs.map slimAnn), rs)
  | .hasAttr x₁ a, sts =>
    let (m₁, rs₁) := atypeAll x₁ (downE kid0E sts)
    let rs := List.zipWith (hasAttrOut a) sts rs₁
    (.hasAttr m₁ a (rs.map slimAnn), rs)
  | .extHasAttr x₁ a as, sts =>
    let (m₁, rs₁) := atypeAll x₁ (downE kid0E sts)
    let rs := List.zipWith (extHasAttrOut a as) sts rs₁
    (.extHasAttr m₁ a as (rs.map slimAnn), rs)
  | .getAttr x₁ a, sts =>
    let (m₁, rs₁) := atypeAll x₁ (downE kid0E sts)
    let rs := List.zipWith (getAttrOut a) sts rs₁
    (.getAttr m₁ a (rs.map slimAnn), rs)
  | .set xs, sts =>
    let (ms, rss) := atypeAllList xs (downE elemsE sts)
    let rs := rss.map setOut
    (.set ms (rs.map slimAnn), rs)
  | .record axs, sts =>
    let (ms, rss) := atypeAllRec axs (downE fieldsE sts)
    let rs := rss.map recordOut
    (.record ms (rs.map slimAnn), rs)
  | .call xfn xs, sts =>
    let (ms, rss) := atypeAllList xs (downE elemsE sts)
    let rs := List.zipWith (callOut xfn) sts rss
    (.call xfn ms (rs.map slimAnn), rs)

/-- `atypeAll` on each element; per environment, the list of the elements' results. -/
public def atypeAllList : List Expr → List (AIn (List Expr)) →
    List MTypedExpr × List (Option (List ResultType))
  | [], sts => ([], sts.map fun s => s.2.map fun _ => [])
  | x :: xs, sts =>
    let (m, rs) := atypeAll x (downE headE sts)
    let (ms, rss) := atypeAllList xs (downE List.tail sts)
    (m :: ms, List.zipWith (fun r rs => rs.map (resOf r :: ·)) rs rss)

/-- `atypeAll` on each field value; per environment, the list of the fields' results. -/
public def atypeAllRec : List (Attr × Expr) → List (AIn (List (Attr × Expr))) →
    List (Attr × MTypedExpr) × List (Option (List (Attr × ResultType)))
  | [], sts => ([], sts.map fun s => s.2.map fun _ => [])
  | (a, x) :: axs, sts =>
    let (m, rs) := atypeAll x (downE headRE sts)
    let (ms, rss) := atypeAllRec axs (downE List.tail sts)
    ((a, m) :: ms, List.zipWith (fun r rs => rs.map ((a, resOf r) :: ·)) rs rss)

end

/-! ### Classes of environments

Two request environments of a schema have the same `ets` and `acts`, and differ only in the four
fields of `reqty`. The typing of a node reads of `reqty` only the fields that the variables of
the node's subtree name (`varsOf`; `Thm/MergedTyping/Classes.lean`, `atype_congr`). So at each node
the entries of the parent are grouped by the projection of their environment onto `varsOf x`, by
their liveness and by their capabilities. The node is typed once per group, and its result is
copied to the group's members.

`canonTab envs` gives, for each of the 16 sets of fields and each environment, the least
position of an environment with the same projection; the projections agree iff the entries
have equal numbers (`canonTab_iff`). `groupFirstFit` assigns every entry to the class of the first
entry with an equal key. `atypeC` is `atypeAll` over the classes of each node. `mem` maps each
environment to its entry of the table, and each node expands its annotations by `mem` once. -/

/-- A subset of the four fields of a request type. -/
public structure VarSet where
  principal : Bool
  action : Bool
  resource : Bool
  context : Bool
deriving DecidableEq, Repr

namespace VarSet

public def empty : VarSet := ⟨false, false, false, false⟩

public def union (a b : VarSet) : VarSet :=
  ⟨a.principal || b.principal, a.action || b.action, a.resource || b.resource,
    a.context || b.context⟩

/-- The position of `v` in `canonTab`. -/
public def code (v : VarSet) : Nat :=
  (if v.principal then 1 else 0) + (if v.action then 2 else 0) +
    (if v.resource then 4 else 0) + (if v.context then 8 else 0)

public def ofCode (n : Nat) : VarSet :=
  ⟨n % 2 == 1, n / 2 % 2 == 1, n / 4 % 2 == 1, n / 8 % 2 == 1⟩

end VarSet

mutual

/-- The fields of the request type that the variables of `x` name. -/
public def varsOf : Expr → VarSet
  | .lit _ => .empty
  | .var .principal => ⟨true, false, false, false⟩
  | .var .action => ⟨false, true, false, false⟩
  | .var .resource => ⟨false, false, true, false⟩
  | .var .context => ⟨false, false, false, true⟩
  | .ite x₁ x₂ x₃ => ((varsOf x₁).union (varsOf x₂)).union (varsOf x₃)
  | .and x₁ x₂ | .or x₁ x₂ | .binaryApp _ x₁ x₂ => (varsOf x₁).union (varsOf x₂)
  | .unaryApp _ x₁ | .hasAttr x₁ _ | .extHasAttr x₁ _ _ | .getAttr x₁ _ => varsOf x₁
  | .set xs | .call _ xs => varsOfList xs
  | .record axs => varsOfRec axs

public def varsOfList : List Expr → VarSet
  | [] => .empty
  | x :: xs => (varsOf x).union (varsOfList xs)

public def varsOfRec : List (Attr × Expr) → VarSet
  | [] => .empty
  | (_, x) :: axs => (varsOf x).union (varsOfRec axs)

end

/-- The two environments have equal values for the fields named by `vs`. -/
public def projAgree (vs : VarSet) (env env' : TypeEnv) : Bool :=
  (!vs.principal || env.reqty.principal == env'.reqty.principal) &&
  (!vs.action || env.reqty.action == env'.reqty.action) &&
  (!vs.resource || env.reqty.resource == env'.reqty.resource) &&
  (!vs.context || env.reqty.context == env'.reqty.context)

/-- For each set of fields (by `VarSet.code`) and each environment of `envs`, the position of the
    first environment of `envs` that agrees with it on those fields. -/
public def canonTab (envs : List TypeEnv) : List (List Nat) :=
  (List.range 16).map fun c =>
    envs.map fun env => envs.findIdx (projAgree (VarSet.ofCode c) env)

/-- The row of `canonTab` for `vs`. -/
public def canonRow (canon : List (List Nat)) (vs : VarSet) : List Nat :=
  canon.getD vs.code []

public def capsEq (c c' : Capabilities) : Bool := c == c'

/-- What distinguishes an entry of a node from another: nothing for a dead entry, the number of
    its environment's projection and its capabilities for a live one. -/
public abbrev CKey := Option (Nat × Capabilities)

public def ckeyEq : CKey → CKey → Bool
  | none, none => true
  | some (n, c), some (n', c') => n == n' && capsEq c c'
  | _, _ => false

/-- For each entry, the position of the first entry with an equal key. -/
public def firstOcc (keys : List CKey) : List Nat :=
  keys.map fun k => keys.findIdx (ckeyEq k)

/-- The positions `i` with `first[i] = i`, in order. -/
public def repsOf (first : List Nat) : List Nat :=
  (List.range first.length).filter fun i => first.getD i 0 == i

/-- The entries that are the first of their key, in order. -/
public def firstReps (keys : List CKey) : List Nat := repsOf (firstOcc keys)

/-- First fit: the representatives `reps` (`firstReps`), and for each entry the position in `reps`
    of the first entry with an equal key. -/
public def groupFirstFit (keys : List CKey) : List Nat × List Nat :=
  let first := firstOcc keys
  let reps := repsOf first
  (reps, first.map fun f => reps.findIdx (· == f))

/-- The keys of the entries `sts`, whose environments are the environments of `envs` at `idx`
    (`row` is a row of `canonTab envs`). -/
public def keysOf (row : List Nat) (sts : List (AIn Expr)) (idx : List Nat) : List CKey :=
  (sts.zip idx).map fun (s, i) => s.2.map fun (_, c) => (row.getD i 0, c)

/-- The entries of a node after grouping: the representatives `sts` (and their positions `idx` in
    the environments), the map `mem` from the environments to the representatives, and `own`,
    the map from the entries before grouping. -/
public structure Grouped where
  sts : List (AIn Expr)
  idx : List Nat
  mem : List Nat
  own : List Nat

public def group (vs : VarSet) (canon : List (List Nat)) (sts : List (AIn Expr))
    (idx mem : List Nat) : Grouped :=
  let g := groupFirstFit (keysOf (canonRow canon vs) sts idx)
  { sts := g.1.map fun r => sts.getD r default
    idx := g.1.map fun r => idx.getD r 0
    mem := mem.map fun k => g.2.getD k 0
    own := g.2 }

/-- The slim annotations of the environments, from the results of the entries. -/
public def classAnns (mem : List Nat) (rs : List (Option ResultType)) : List Ann :=
  mem.map fun k => slimAnn (rs.getD k none)

/-- The result of each entry before grouping, from the results of the representatives. -/
public def classRes {β : Type} (own : List Nat) (rs : List (Option β)) : List (Option β) :=
  own.map fun k => rs.getD k none

mutual

/-- `atypeAll` over the classes of environments of each node: `sts` are the entries of the
    node's parent, one per class, `idx` the position in the environments of each entry's
    environment, and `mem` maps each environment to its entry. It returns the `MTypedExpr` for all
    environments and the result of the node per entry of `sts`. -/
public def atypeC (canon : List (List Nat)) :
    Expr → List (AIn Expr) → List Nat → List Nat → MTypedExpr × List (Option ResultType)
  | .lit p, sts, idx, mem =>
    let g := group (varsOf (.lit p)) canon sts idx mem
    let rs := g.sts.map (leafOut (typeOfLit p))
    (.lit p (classAnns g.mem rs), classRes g.own rs)
  | .var .action, sts, idx, mem =>
    let g := group (varsOf (.var .action)) canon sts idx mem
    let rs := g.sts.map (leafOut fun env => typeOfLit (.entityUID env.reqty.action) env)
    (.var .action (classAnns g.mem rs), classRes g.own rs)
  | .var v, sts, idx, mem =>
    let g := group (varsOf (.var v)) canon sts idx mem
    let rs := g.sts.map (leafOut (typeOfVar v))
    (.var v (classAnns g.mem rs), classRes g.own rs)
  | .ite x₁ x₂ x₃, sts, idx, mem =>
    let g := group (varsOf (.ite x₁ x₂ x₃)) canon sts idx mem
    let (m₁, rs₁) := atypeC canon x₁ (downE kid0E g.sts) g.idx g.mem
    let (m₂, rs₂) := atypeC canon x₂ (List.zipWith (ffIn kid1E) g.sts rs₁) g.idx g.mem
    let (m₃, rs₃) := atypeC canon x₃ (List.zipWith (ttIn kid2E) g.sts rs₁) g.idx g.mem
    let rs := List.zipWith (fun ((s, r₁), r₂) r₃ => iteOut s r₁ r₂ r₃)
      ((g.sts.zip rs₁).zip rs₂) rs₃
    (.ite m₁ m₂ m₃ (classAnns g.mem rs), classRes g.own rs)
  | .and x₁ x₂, sts, idx, mem =>
    let g := group (varsOf (.and x₁ x₂)) canon sts idx mem
    let (m₁, rs₁) := atypeC canon x₁ (downE kid0E g.sts) g.idx g.mem
    let (m₂, rs₂) := atypeC canon x₂ (List.zipWith (ffIn kid1E) g.sts rs₁) g.idx g.mem
    let rs := List.zipWith (fun (s, r₁) r₂ => andOut s r₁ r₂) (g.sts.zip rs₁) rs₂
    (.and m₁ m₂ (classAnns g.mem rs), classRes g.own rs)
  | .or x₁ x₂, sts, idx, mem =>
    let g := group (varsOf (.or x₁ x₂)) canon sts idx mem
    let (m₁, rs₁) := atypeC canon x₁ (downE kid0E g.sts) g.idx g.mem
    let (m₂, rs₂) := atypeC canon x₂ (List.zipWith (ttIn kid1E) g.sts rs₁) g.idx g.mem
    let rs := List.zipWith (fun (s, r₁) r₂ => orOut s r₁ r₂) (g.sts.zip rs₁) rs₂
    (.or m₁ m₂ (classAnns g.mem rs), classRes g.own rs)
  | .unaryApp op x₁, sts, idx, mem =>
    let g := group (varsOf (.unaryApp op x₁)) canon sts idx mem
    let (m₁, rs₁) := atypeC canon x₁ (downE kid0E g.sts) g.idx g.mem
    let rs := List.zipWith (unaryOut op) g.sts rs₁
    (.unaryApp op m₁ (classAnns g.mem rs), classRes g.own rs)
  | .binaryApp op x₁ x₂, sts, idx, mem =>
    let g := group (varsOf (.binaryApp op x₁ x₂)) canon sts idx mem
    let (m₁, rs₁) := atypeC canon x₁ (downE kid0E g.sts) g.idx g.mem
    let (m₂, rs₂) := atypeC canon x₂ (downE kid1E g.sts) g.idx g.mem
    let rs := List.zipWith (fun (s, r₁) r₂ => binaryOut op s r₁ r₂) (g.sts.zip rs₁) rs₂
    (.binaryApp op m₁ m₂ (classAnns g.mem rs), classRes g.own rs)
  | .hasAttr x₁ a, sts, idx, mem =>
    let g := group (varsOf (.hasAttr x₁ a)) canon sts idx mem
    let (m₁, rs₁) := atypeC canon x₁ (downE kid0E g.sts) g.idx g.mem
    let rs := List.zipWith (hasAttrOut a) g.sts rs₁
    (.hasAttr m₁ a (classAnns g.mem rs), classRes g.own rs)
  | .extHasAttr x₁ a as, sts, idx, mem =>
    let g := group (varsOf (.extHasAttr x₁ a as)) canon sts idx mem
    let (m₁, rs₁) := atypeC canon x₁ (downE kid0E g.sts) g.idx g.mem
    let rs := List.zipWith (extHasAttrOut a as) g.sts rs₁
    (.extHasAttr m₁ a as (classAnns g.mem rs), classRes g.own rs)
  | .getAttr x₁ a, sts, idx, mem =>
    let g := group (varsOf (.getAttr x₁ a)) canon sts idx mem
    let (m₁, rs₁) := atypeC canon x₁ (downE kid0E g.sts) g.idx g.mem
    let rs := List.zipWith (getAttrOut a) g.sts rs₁
    (.getAttr m₁ a (classAnns g.mem rs), classRes g.own rs)
  | .set xs, sts, idx, mem =>
    let g := group (varsOf (.set xs)) canon sts idx mem
    let (ms, rss) := atypeCList canon xs (downE elemsE g.sts) g.idx g.mem
    let rs := rss.map setOut
    (.set ms (classAnns g.mem rs), classRes g.own rs)
  | .record axs, sts, idx, mem =>
    let g := group (varsOf (.record axs)) canon sts idx mem
    let (ms, rss) := atypeCRec canon axs (downE fieldsE g.sts) g.idx g.mem
    let rs := rss.map recordOut
    (.record ms (classAnns g.mem rs), classRes g.own rs)
  | .call xfn xs, sts, idx, mem =>
    let g := group (varsOf (.call xfn xs)) canon sts idx mem
    let (ms, rss) := atypeCList canon xs (downE elemsE g.sts) g.idx g.mem
    let rs := List.zipWith (callOut xfn) g.sts rss
    (.call xfn ms (classAnns g.mem rs), classRes g.own rs)

/-- `atypeC` on each element; per entry, the list of the elements' results. -/
public def atypeCList (canon : List (List Nat)) : List Expr → List (AIn (List Expr)) →
    List Nat → List Nat → List MTypedExpr × List (Option (List ResultType))
  | [], sts, _, _ => ([], sts.map fun s => s.2.map fun _ => [])
  | x :: xs, sts, idx, mem =>
    let (m, rs) := atypeC canon x (downE headE sts) idx mem
    let (ms, rss) := atypeCList canon xs (downE List.tail sts) idx mem
    (m :: ms, List.zipWith (fun r rs => rs.map (resOf r :: ·)) rs rss)

/-- `atypeC` on each field value; per entry, the list of the fields' results. -/
public def atypeCRec (canon : List (List Nat)) : List (Attr × Expr) →
    List (AIn (List (Attr × Expr))) → List Nat → List Nat →
    List (Attr × MTypedExpr) × List (Option (List (Attr × ResultType)))
  | [], sts, _, _ => ([], sts.map fun s => s.2.map fun _ => [])
  | (a, x) :: axs, sts, idx, mem =>
    let (m, rs) := atypeC canon x (downE headRE sts) idx mem
    let (ms, rss) := atypeCRec canon axs (downE List.tail sts) idx mem
    ((a, m) :: ms, List.zipWith (fun r rs => rs.map ((a, resOf r) :: ·)) rs rss)

end

/-- The typing of `x` in all of `envs` from empty capabilities, by classes (`canon` is
    `canonTab envs`, computed once for all policies). The environments are
    grouped by `varsOf x` first, and `x` is substituted once per class. It returns the
    `MTypedExpr` and the root result in each environment. -/
public def typeAllC (canon : List (List Nat)) (envs : List TypeEnv) (x : Expr) :
    MTypedExpr × List ResultType :=
  let n := envs.length
  let g := group (varsOf x) canon (envs.map fun env => (env, some (x, ∅))) (List.range n) (List.range n)
  let sts := g.sts.map fun (env, _) => (env, some (subst env x, ∅))
  let r := atypeC canon x sts g.idx g.mem
  (r.1, g.mem.map fun k => resOf (r.2.getD k none))

/-! ### The typing over some of the environments -/

/-- The elements of `l` at the positions where `keep` is `true`. -/
public def pick {α : Type} (keep : List Bool) (l : List α) : List α :=
  (keep.zip l).filterMap fun (b, a) => if b then some a else none

mutual

/-- The typing over some of the environments: every annotation list keeps the
    entries at the positions where `keep` is `true`. A typing over `envs` is
    then a typing over the sublist of `envs` of those positions, in order,
    without running `typeOf` again (`Thm/MergedTyping/Agree.lean`, `restrict_merge`). -/
public def restrict (keep : List Bool) : MTypedExpr → MTypedExpr
  | .lit p a => .lit p (pick keep a)
  | .var v a => .var v (pick keep a)
  | .ite x y z a => .ite (restrict keep x) (restrict keep y) (restrict keep z) (pick keep a)
  | .and x y a => .and (restrict keep x) (restrict keep y) (pick keep a)
  | .or x y a => .or (restrict keep x) (restrict keep y) (pick keep a)
  | .unaryApp op x a => .unaryApp op (restrict keep x) (pick keep a)
  | .binaryApp op x y a => .binaryApp op (restrict keep x) (restrict keep y) (pick keep a)
  | .getAttr x at' a => .getAttr (restrict keep x) at' (pick keep a)
  | .hasAttr x at' a => .hasAttr (restrict keep x) at' (pick keep a)
  | .extHasAttr x at' as a => .extHasAttr (restrict keep x) at' as (pick keep a)
  | .set xs a => .set (restrictList keep xs) (pick keep a)
  | .record axs a => .record (restrictRec keep axs) (pick keep a)
  | .call f xs a => .call f (restrictList keep xs) (pick keep a)

public def restrictList (keep : List Bool) : List MTypedExpr → List MTypedExpr
  | [] => []
  | x :: xs => restrict keep x :: restrictList keep xs

public def restrictRec (keep : List Bool) : List (Attr × MTypedExpr) → List (Attr × MTypedExpr)
  | [] => []
  | (a, x) :: axs => (a, restrict keep x) :: restrictRec keep axs

end

mutual

/-- The expression a merged typing is of (`Thm/MergedTyping`, `untyped_merge`). -/
public def MTypedExpr.untyped : MTypedExpr → Expr
  | .lit p _ => .lit p
  | .var v _ => .var v
  | .ite a b c _ => .ite (MTypedExpr.untyped a) (MTypedExpr.untyped b) (MTypedExpr.untyped c)
  | .and a b _ => .and (MTypedExpr.untyped a) (MTypedExpr.untyped b)
  | .or a b _ => .or (MTypedExpr.untyped a) (MTypedExpr.untyped b)
  | .unaryApp op e _ => .unaryApp op (MTypedExpr.untyped e)
  | .binaryApp op a b _ => .binaryApp op (MTypedExpr.untyped a) (MTypedExpr.untyped b)
  | .getAttr e a _ => .getAttr (MTypedExpr.untyped e) a
  | .hasAttr e a _ => .hasAttr (MTypedExpr.untyped e) a
  | .extHasAttr e a as _ => .extHasAttr (MTypedExpr.untyped e) a as
  | .set xs _ => .set (MTypedExpr.untypedList xs)
  | .record axs _ => .record (MTypedExpr.untypedRec axs)
  | .call f xs _ => .call f (MTypedExpr.untypedList xs)

public def MTypedExpr.untypedList : List MTypedExpr → List Expr
  | [] => []
  | x :: xs => MTypedExpr.untyped x :: MTypedExpr.untypedList xs

public def MTypedExpr.untypedRec : List (Attr × MTypedExpr) → List (Attr × Expr)
  | [] => []
  | (a, x) :: axs => (a, MTypedExpr.untyped x) :: MTypedExpr.untypedRec axs

end

/-! ### The type of an expression in an environment -/

/-- The type of `x` in `env` with `env`'s action substituted and no capabilities, as
    `typecheckPolicy` does for a policy: the root of `atypeAll` on the one environment. It is
    the type `typeOf` gives (`Proof.Merged.typeIn_eq`). -/
public def typeIn (env : TypeEnv) (x : Expr) : Option CedarType :=
  match (atypeAll x [(env, some (subst env x, ∅))]).2 with
  | [some (.ok (tx, _))] => some tx.typeOf
  | _ => none

/-- The type is the boolean `true`. -/
public def isTT : Option CedarType → Bool
  | some (.bool .tt) => true
  | _ => false

/-- The type is the boolean `false`. -/
public def isFF : Option CedarType → Bool
  | some (.bool .ff) => true
  | _ => false

/-- The type is a boolean type. -/
public def isBool : Option CedarType → Bool
  | some ty => ty ⊑ .bool .anyBool
  | none => false

/-- The typing of `x` in every environment of `schema`, from empty
    capabilities, merged. Environment `k`'s root annotation is the slim form of
    `typeOf (subst env_k x) ∅ env_k`, what `typecheckPolicy` checks. -/
public def mtypeOf (schema : Schema) (x : Expr) : MTypedExpr :=
  (atypeAll x (schema.environments.map fun env => (env, some (subst env x, ∅)))).1

end Cedarc.Merged