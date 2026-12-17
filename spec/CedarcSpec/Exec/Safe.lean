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
  CedarcSpec.Exec.Safe — typed expressions that raise none of the errors
  Cedar's typing allows (`safeT`). The compiler (`Exec/Compiler.lean`) compiles
  a node that is safe and typed `true` or `false` to that boolean. The blocks of both
  programs (`Exec/Structure.lean`) have no error handler where the typing of the policy is
  safe under the reads that an earlier conjunct guards (`safeTC`, `safeAnns`, `safeItem`).
  `readsT` lists the entity reads `safeTC` needs guarded, for the slim annotations of
  `Exec/MergedTyping.lean`.
  Correctness: `Thm/Compiler/Safe.lean`, `Thm/Compiler/SafeGuard.lean`,
  `Thm/MergedTyping/Slim.lean` (`safeTC_reads`).
-/
module

public import Cedar.Spec.Expr
public import Cedar.Validation.TypedExpr

namespace Cedarc
open Cedar.Spec Cedar.Validation

public def safeOp₁ : UnaryOp → Bool
  | .neg => false
  | _ => true

public def safeOp₂ : BinaryOp → Bool
  | .add | .sub | .mul | .getTag => false
  | _ => true

/-- A record type. -/
public def isRecordTy : CedarType → Bool
  | .record _ => true
  | _ => false

/-- The calls that raise no error besides `typeError`: the comparisons of
    decimals, the tests of IP addresses, the conversions of durations, and the
    constructors on a string literal that they accept (`ip("10.0.0.0/8")`; the
    typechecker accepts only such calls). `offset`, `durationSince` and
    `toDate` can overflow. -/
public def litStr : List TypedExpr → Option String
  | [.lit (.string s) _] => some s
  | _ => none

public def safeCall (f : ExtFun) (xs : List TypedExpr) : Bool :=
  match f with
  | .decimal => (litStr xs).any fun s => (Ext.Decimal.parse s).isSome
  | .ip => (litStr xs).any fun s => (Ext.IPAddr.ip s).isSome
  | .datetime => (litStr xs).any fun s => (Ext.Datetime.parse s).isSome
  | .duration => (litStr xs).any fun s => (Ext.Datetime.Duration.parse s).isSome
  | .lessThan | .lessThanOrEqual | .greaterThan | .greaterThanOrEqual
  | .isIpv4 | .isIpv6 | .isLoopback | .isMulticast | .isInRange
  | .toTime | .toMilliseconds | .toSeconds | .toMinutes | .toHours | .toDays => true
  | .offset | .durationSince | .toDate => false

mutual
/-- Typed expressions that raise none of the errors Cedar's typing allows
    (`entityDoesNotExist`, `extensionError`, `arithBoundsError`): no
    arithmetic, no tag read, no extension call that can fail (`safeCall`), and
    attributes read from records only, not from entities. Their other errors
    (`typeError`, a missing attribute of a record) are ruled out by the typing,
    so a well-typed one evaluates to a value (`Thm/Compiler/Safe.lean`,
    `safeT_noErr`). -/
public def safeT : TypedExpr → Bool
  | .lit _ _ | .var _ _ => true
  | .ite c t e _ => safeT c && safeT t && safeT e
  | .and a b _ | .or a b _ => safeT a && safeT b
  | .unaryApp op x _ => safeOp₁ op && safeT x
  | .binaryApp op a b _ => safeOp₂ op && safeT a && safeT b
  | .getAttr x _ _ => isRecordTy x.typeOf && safeT x
  | .hasAttr x _ _ => safeT x
  | .extHasAttr x _ _ _ => safeT x
  | .set xs _ => safeTs xs
  | .record axs _ => safeTr axs
  | .call f xs _ => safeCall f xs && safeTs xs

public def safeTs : List TypedExpr → Bool
  | [] => true
  | x :: xs => safeT x && safeTs xs

public def safeTr : List (Attr × TypedExpr) → Bool
  | [] => true
  | (_, x) :: axs => safeT x && safeTr axs
end

mutual
/-- `safeT`, where a read of an attribute of an entity is also safe if the pair of the entity
    expression and the attribute is in `caps`, the reads that an earlier conjunct guards with a
    `has` of the same expression (`guardsT`): in `x has a && x.a == 1`, the read runs only if
    `x` is an entity in the store that has `a`. The right operand of `&&` and the `then` branch
    of `if` are checked under the `has` tests of the left operand and of the condition. A read of a
    record is safe as before. `safeTC [] t` is `safeT t` with these extra reads
    (`Thm/Compiler/SafeGuard.lean`, `safeTC_noErr`).

    An `if` whose condition has type `tt` (`ff`) is checked on the condition and the `then`
    (`else`) branch only. The other branch is the copy that cedar's `typeOfIf` puts there, and
    it never runs: checking it would double the work for each nested constant condition. -/
public def safeTC (caps : List (Expr × Attr)) : TypedExpr → Bool
  | .lit _ _ | .var _ _ => true
  | .ite c t e _ =>
    match c.typeOf with
    | .bool .tt => safeTC caps c && safeTC (caps ++ guardsT c) t
    | .bool .ff => safeTC caps c && safeTC caps e
    | _ => safeTC caps c && safeTC (caps ++ guardsT c) t && safeTC caps e
  | .and a b _ => safeTC caps a && safeTC (caps ++ guardsT a) b
  | .or a b _ => safeTC caps a && safeTC caps b
  | .unaryApp op x _ => safeOp₁ op && safeTC caps x
  | .binaryApp op a b _ => safeOp₂ op && safeTC caps a && safeTC caps b
  | .getAttr x a _ => (isRecordTy x.typeOf || caps.contains (x.toExpr, a)) && safeTC caps x
  | .hasAttr x _ _ => safeTC caps x
  | .extHasAttr x _ _ _ => safeTC caps x
  | .set xs _ => safeTsC caps xs
  | .record axs _ => safeTrC caps axs
  | .call f xs _ => safeCall f xs && safeTsC caps xs

public def safeTsC (caps : List (Expr × Attr)) : List TypedExpr → Bool
  | [] => true
  | x :: xs => safeTC caps x && safeTsC caps xs

public def safeTrC (caps : List (Expr × Attr)) : List (Attr × TypedExpr) → Bool
  | [] => true
  | (_, x) :: axs => safeTC caps x && safeTrC caps axs

/-- The `has` tests that hold if `t` evaluates to `true`: `t` is one, or a conjunction of them. -/
public def guardsT : TypedExpr → List (Expr × Attr)
  | .hasAttr x a _ => [(x.toExpr, a)]
  | .and a b _ => guardsT a ++ guardsT b
  | _ => []
end

/-- The reads of `r` that are not in `g`. -/
public def unguarded (g r : List (Expr × Attr)) : List (Expr × Attr) :=
  r.filter fun p => !g.contains p

/-- The reads of both, if both are defined. -/
public def catReads (r₁ r₂ : Option (List (Expr × Attr))) : Option (List (Expr × Attr)) :=
  match r₁, r₂ with
  | some a, some b => some (a ++ b)
  | _, _ => none

/-- The reads of `a && b` from those of `a` and `b` and the `has` tests `g` of `a`. -/
public def andReads (r₁ r₂ : Option (List (Expr × Attr))) (g : List (Expr × Attr)) :
    Option (List (Expr × Attr)) :=
  catReads r₁ (r₂.map (unguarded g))

mutual
/-- The entity attribute reads that `safeTC` needs in its `caps`: `none` if `t` is not safe for
    another reason (`safeOp₁`, `safeOp₂`, `safeCall`), otherwise the reads of an attribute of an
    entity that no `has` test of an earlier conjunct or condition inside `t` guards. `safeTC caps t`
    holds exactly when all of them are in `caps` (`Thm/MergedTyping/Slim.lean`, `safeTC_reads`).
    The skipped branch of an `if` with a `tt` or `ff` condition contributes nothing, as in
    `safeTC`. -/
public def readsT : TypedExpr → Option (List (Expr × Attr))
  | .lit _ _ | .var _ _ => some []
  | .ite c t e _ =>
    match c.typeOf with
    | .bool .tt => andReads (readsT c) (readsT t) (guardsT c)
    | .bool .ff => catReads (readsT c) (readsT e)
    | _ => catReads (andReads (readsT c) (readsT t) (guardsT c)) (readsT e)
  | .and a b _ => andReads (readsT a) (readsT b) (guardsT a)
  | .or a b _ => catReads (readsT a) (readsT b)
  | .unaryApp op x _ => if safeOp₁ op then readsT x else none
  | .binaryApp op a b _ => if safeOp₂ op then catReads (readsT a) (readsT b) else none
  | .getAttr x a _ => (readsT x).map fun r => if isRecordTy x.typeOf then r else (x.toExpr, a) :: r
  | .hasAttr x _ _ => readsT x
  | .extHasAttr x _ _ _ => readsT x
  | .set xs _ => readsTs xs
  | .record axs _ => readsTr axs
  | .call f xs _ => if safeCall f xs then readsTs xs else none

public def readsTs : List TypedExpr → Option (List (Expr × Attr))
  | [] => some []
  | x :: xs => catReads (readsT x) (readsTs xs)

public def readsTr : List (Attr × TypedExpr) → Option (List (Expr × Attr))
  | [] => some []
  | (_, x) :: axs => catReads (readsT x) (readsTr axs)
end

end Cedarc
