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
  CedarcSpec.Thm.MergedTyping.Slim — the slim annotation (`Merged.Slim`) of a typed node gives the
  answers the passes after the typing get from the full one.

  `safeTC caps t` holds exactly when the unguarded entity reads of `t` (`readsT`) are all in `caps`
  (`safeTC_reads`), so `safeTC [] t` is `readsT t = some []`. `slimRes` commutes with `typeOfAnd`
  and with `typeOfUnaryApp .not` (`slimRes_typeOfAnd`, `slimRes_not`), the two combinators
  `Normalize` applies to build new nodes. The consumers of the annotations (`Compiler.annIs`,
  `Pass.annSafe`, `DecisionPath.annFF`, the type `Compiler.attrHint` reads) give on `slimAnn a`
  the answer their forms on the full annotation (`annIsR`, `annSafeR`, `annFFR`, `annTyR`) give
  on `a`.
-/
module

public import CedarcSpec.Exec.Structure
import all CedarcSpec.Exec.Safe
import all CedarcSpec.Exec.MergedTyping
import all CedarcSpec.Exec.Compiler
import all CedarcSpec.Exec.Structure
import all Cedar.Validation.Typechecker
import all Cedar.Validation.TypedExpr

namespace Cedarc.Proof.Merged
open Cedar.Spec Cedar.Validation
open Cedarc Cedarc.Merged

/-! ### `safeTC` from the reads -/

public theorem all_unguarded (caps g r : List (Expr × Attr)) :
    (unguarded g r).all caps.contains = r.all (caps ++ g).contains := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    simp only [unguarded, List.filter_cons] at ih ⊢
    rw [List.all_cons, List.contains_append, ← ih]
    cases g.contains p <;> simp

public theorem any_catReads (f : List (Expr × Attr) → Bool) (hf : ∀ a b, f (a ++ b) = (f a && f b))
    (r₁ r₂ : Option (List (Expr × Attr))) :
    (catReads r₁ r₂).any f = (r₁.any f && r₂.any f) := by
  rcases r₁ with _ | a <;> rcases r₂ with _ | b <;> simp [catReads, hf]

public theorem any_all_catReads (caps : List (Expr × Attr)) (r₁ r₂ : Option (List (Expr × Attr))) :
    (catReads r₁ r₂).any (·.all caps.contains) =
      (r₁.any (·.all caps.contains) && r₂.any (·.all caps.contains)) :=
  any_catReads _ (fun _ _ => List.all_append) r₁ r₂

public theorem any_all_andReads (caps g : List (Expr × Attr)) (r₁ r₂ : Option (List (Expr × Attr))) :
    (andReads r₁ r₂ g).any (·.all caps.contains) =
      (r₁.any (·.all caps.contains) && r₂.any (·.all (caps ++ g).contains)) := by
  rw [andReads, any_all_catReads]
  rcases r₂ with _ | b <;> simp [all_unguarded]

mutual
/-- `safeTC caps t` holds exactly when every unguarded entity read of `t` is in `caps`. -/
public theorem safeTC_reads (caps : List (Expr × Attr)) :
    ∀ t : TypedExpr, safeTC caps t = (readsT t).any (·.all caps.contains)
  | .lit _ _ | .var _ _ => by simp [safeTC, readsT]
  | .ite c t e _ => by
    rw [safeTC, readsT]
    split
    · rw [any_all_andReads, safeTC_reads caps c, safeTC_reads (caps ++ guardsT c) t]
    · rw [any_all_catReads, safeTC_reads caps c, safeTC_reads caps e]
    · rw [any_all_catReads, any_all_andReads, safeTC_reads caps c,
        safeTC_reads (caps ++ guardsT c) t, safeTC_reads caps e]
  | .and a b _ => by
    rw [safeTC, readsT, any_all_andReads, safeTC_reads caps a, safeTC_reads (caps ++ guardsT a) b]
  | .or a b _ => by
    rw [safeTC, readsT, any_all_catReads, safeTC_reads caps a, safeTC_reads caps b]
  | .unaryApp op x _ => by
    rw [safeTC, readsT, safeTC_reads caps x]
    cases safeOp₁ op <;> rfl
  | .binaryApp op a b _ => by
    rw [safeTC, readsT, safeTC_reads caps a, safeTC_reads caps b]
    cases safeOp₂ op
    · rfl
    · simp only [ite_true, Bool.true_and, any_all_catReads]
  | .getAttr x a _ => by
    rw [safeTC, readsT, safeTC_reads caps x]
    rcases readsT x with _ | r
    · simp
    · cases isRecordTy x.typeOf <;> simp
  | .hasAttr x _ _ => by rw [safeTC, readsT, safeTC_reads caps x]
  | .extHasAttr x _ _ _ => by rw [safeTC, readsT, safeTC_reads caps x]
  | .set xs _ => by rw [safeTC, readsT, safeTsC_reads caps xs]
  | .record axs _ => by rw [safeTC, readsT, safeTrC_reads caps axs]
  | .call f xs _ => by
    rw [safeTC, readsT, safeTsC_reads caps xs]
    cases safeCall f xs <;> rfl

public theorem safeTsC_reads (caps : List (Expr × Attr)) :
    ∀ ts : List TypedExpr, safeTsC caps ts = (readsTs ts).any (·.all caps.contains)
  | [] => by simp [safeTsC, readsTs]
  | x :: xs => by
    rw [safeTsC, readsTs, any_all_catReads, safeTC_reads caps x, safeTsC_reads caps xs]

public theorem safeTrC_reads (caps : List (Expr × Attr)) :
    ∀ axs : List (Attr × TypedExpr), safeTrC caps axs = (readsTr axs).any (·.all caps.contains)
  | [] => by simp [safeTrC, readsTr]
  | (_, x) :: axs => by
    rw [safeTrC, readsTr, any_all_catReads, safeTC_reads caps x, safeTrC_reads caps axs]
end

/-- `safeTC []` is the absence of unguarded entity reads. -/
public theorem safeTC_nil (t : TypedExpr) :
    safeTC [] t = (match readsT t with | some [] => true | _ => false) := by
  rw [safeTC_reads]
  rcases readsT t with _ | _ | _ <;> simp

/-! ### The combinators `Normalize` applies -/

public theorem slimRes_typeOfAnd (tx : TypedExpr) (c : Capabilities) (a : ResultType) :
    slimRes (typeOfAnd (tx, c) a) = andSlim (slimT tx) (slimRes a) := by
  unfold typeOfAnd andSlim
  rcases a with e | ⟨tx₂, c₂⟩ <;>
  rcases hty : tx.typeOf with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;>
  simp only [slimRes, slimT, ok, err, hty, bind, Except.bind] <;>
  rcases hty₂ : tx₂.typeOf with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;>
  simp [TypedExpr.typeOf, safeT, readsT, guardsT]

public theorem slimRes_not (r : ResultType) :
    slimRes (do let (ty, _) ← r; typeOfUnaryApp .not ty) = notSlim (slimRes r) := by
  rcases r with e | ⟨tx, c⟩
  · rfl
  · simp only [slimRes, notSlim, slimT, typeOfUnaryApp, bind, Except.bind]
    rcases hty : tx.typeOf with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;>
      simp [ok, err, TypedExpr.typeOf, safeT, readsT, guardsT, safeOp₁]

/-! ### The consumers -/

/-! ### The consumers

The consumers of the annotations as they were on the full annotation (`Option ResultType`),
before the `MTypedExpr` held the slim form. They are the specification the slim consumers agree
with. -/

/-- `Compiler.annIs` on the full annotation. -/
public def annIsR (b : Bool) : Option ResultType → Bool
  | none => true
  | some (.ok (tx, _)) =>
    safeT tx &&
    match tx.typeOf, b with
    | .bool .tt, true => true
    | .bool .ff, false => true
    | _, _ => false
  | some (.error _) => false

/-- `Pass.annSafe` on the full annotation. -/
public def annSafeR : Option ResultType → Bool
  | none => true
  | some (.ok (tx, _)) => safeTC [] tx
  | some (.error _) => false

/-- `DecisionPath.annFF` on the full annotation. -/
public def annFFR : Option ResultType → Bool
  | some (.ok (tx, _)) => match tx.typeOf with
    | .bool .ff => true
    | _ => false
  | _ => false

/-- The type `Compiler.attrHint` read of a full annotation. -/
public def annTyR : Option ResultType → Option CedarType
  | some (.ok (tx, _)) => some tx.typeOf
  | _ => none

public theorem annIs_slimAnn (b : Bool) (a : Option ResultType) :
    Compiler.annIs b (slimAnn a) = annIsR b a := by
  rcases a with _ | _ | ⟨tx, c⟩ <;> rfl

public theorem annSafe_slimAnn (a : Option ResultType) : Pass.annSafe (slimAnn a) = annSafeR a := by
  rcases a with _ | _ | ⟨tx, c⟩
  · rfl
  · rfl
  · simp only [slimAnn, Option.map, slimRes, slimT, Pass.annSafe, annSafeR, safeTC_nil]
    rcases readsT tx with _ | _ | ⟨_, _⟩ <;> rfl

/-- `Pass.annSafe` of a typed node is `safeTC []` of its typed expression. -/
public theorem annSafe_ok (tx : TypedExpr) (c : Capabilities) :
    Pass.annSafe (slimAnn (some (.ok (tx, c)))) = safeTC [] tx :=
  annSafe_slimAnn _

public theorem annFF_slimAnn (a : Option ResultType) : DecisionPath.annFF (slimAnn a) = annFFR a := by
  rcases a with _ | _ | ⟨tx, c⟩ <;> rfl

public theorem annTy_slimAnn (a : Option ResultType) : annTy (slimAnn a) = annTyR a := by
  rcases a with _ | _ | ⟨tx, c⟩ <;> rfl

/-- The type `Compiler.attrHint` takes from a list of annotations is the one it took from their
    full forms. -/
public theorem findSome_annTy (anns : List (Option ResultType)) :
    (anns.map slimAnn).findSome? annTy = anns.findSome? annTyR := by
  rw [List.findSome?_map]
  congr 1
  funext a
  exact annTy_slimAnn a

end Cedarc.Proof.Merged
