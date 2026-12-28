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
import CedarcProofs.Complete.Full
import CedarcProofs.Complete.Decision
import CedarcProofs.Complete.Templates
import CedarcSpec.Thm.MergedTyping.All

/-!
# Sizes of the typings of the typing pass

The measure of `normalize::norm_merged` (`normMergedBound`, `Complete/Full/NormM.lean`) contains the
width `andW m` and the count `andN m` of the typing `m` given to it. This file bounds both by the
size of the expression of the policy, when `m` is the typing that `mergedIn` computes.

The width rests on one fact about the typed expressions of Cedar's typechecker: for every
expression `x`, every environment and capabilities, if the node of `x` in the typing tree
`atype env x c` has the typed expression `tx`, then the unguarded reads of `tx` (`readsT`) and its
`has` tests (`guardsT`) number at most `exprMeas x` (`atype_rg`). Each `getAttr` node adds at most
one read and each `hasAttr` node at most one test, and each combinator of the typechecker
(`typeOfIf`, `typeOfAnd`, ...) builds its typed expression from those of the children of the node
(or returns the typed left operand, for `&&` and `||`), so neither list grows faster than the
expression. `typeOfIf` copies the typed live branch over the dead one; `readsT` reads only the
live branch, so the copy does not count twice.
-/

open Cedar.Spec Cedar.Data
open Cedar.Validation
open Cedarc Cedarc.Merged

namespace CedarcProofs.CF

/-! ### The reads and the tests of a typed expression -/

/-- The length of a list of reads, `0` for `none`. -/
def rlen : Option (List (Expr × Attr)) → Nat
  | some l => l.length
  | none => 0

/-- The reads and the tests of `tx` number at most `n`. -/
def RG (tx : TypedExpr) (n : Nat) : Prop := rlen (readsT tx) ≤ n ∧ (guardsT tx).length ≤ n

theorem rlen_catReads (r₁ r₂ : Option (List (Expr × Attr))) :
    rlen (catReads r₁ r₂) ≤ rlen r₁ + rlen r₂ := by
  unfold catReads; split <;> simp [rlen]

theorem rlen_andReads (r₁ r₂ : Option (List (Expr × Attr))) (g : List (Expr × Attr)) :
    rlen (andReads r₁ r₂ g) ≤ rlen r₁ + rlen r₂ := by
  unfold andReads
  refine le_trans (rlen_catReads _ _) ?_
  cases r₂ with
  | none => simp [rlen]
  | some l => simp only [Option.map_some, rlen, unguarded]; have := List.length_filter_le
                (fun p => !g.contains p) l; omega

@[simp] theorem rlen_none : rlen none = 0 := rfl

theorem RG.mono {tx : TypedExpr} {n m : Nat} (h : RG tx n) (hnm : n ≤ m) : RG tx m :=
  ⟨le_trans h.1 hnm, le_trans h.2 hnm⟩

/-! ### The shapes of the typed expressions of the combinators -/

theorem typeOfLit_shape {p : Prim} {env : TypeEnv} {tx : TypedExpr} {c : Capabilities}
    (h : typeOfLit p env = .ok (tx, c)) : ∃ ty, tx = .lit p ty := by
  unfold typeOfLit at h
  split at h <;> (try split at h) <;> simp_all [ok, err] <;> exact ⟨_, h.1.symm⟩

theorem typeOfVar_shape {v : Var} {env : TypeEnv} {tx : TypedExpr} {c : Capabilities}
    (h : typeOfVar v env = .ok (tx, c)) : ∃ ty, tx = .var v ty := by
  unfold typeOfVar at h
  split at h <;> simp_all [ok] <;> exact ⟨_, h.1.symm⟩

theorem typeOfUnaryApp_shape {op : UnaryOp} {t₁ tx : TypedExpr} {c : Capabilities}
    (h : typeOfUnaryApp op t₁ = .ok (tx, c)) : ∃ ty, tx = .unaryApp op t₁ ty := by
  unfold typeOfUnaryApp at h
  split at h <;> simp_all [ok, err] <;> exact ⟨_, h.1.symm⟩

theorem typeOfBinaryApp_shape {op : BinaryOp} {t₁ t₂ tx : TypedExpr} {x₁ x₂ : Expr}
    {c c' : Capabilities} {env : TypeEnv}
    (h : typeOfBinaryApp op t₁ t₂ x₁ x₂ c env = .ok (tx, c')) :
    ∃ ty, tx = .binaryApp op t₁ t₂ ty := by
  unfold typeOfBinaryApp at h
  split at h
  · unfold typeOfEq at h
    split at h
    · split at h <;> simp_all [ok] <;> exact ⟨_, h.1.symm⟩
    · split at h
      · simp_all [ok]; exact ⟨_, h.1.symm⟩
      · split at h <;> simp_all [ok, err]; exact ⟨_, h.1.symm⟩
  all_goals first
    | (simp_all [ok, err]; exact ⟨_, h.1.symm⟩)
    | (simp only [ok, err, bind, Except.bind] at h; split at h <;> simp_all; exact ⟨_, h.1.symm⟩)
    | simp_all [err]

theorem typeOfHasAttr_shape {t₁ tx : TypedExpr} {x : Expr} {a : Attr} {c c' : Capabilities}
    {env : TypeEnv} (h : typeOfHasAttr t₁ x a c env = .ok (tx, c')) :
    ∃ ty, tx = .hasAttr t₁ a ty := by
  unfold typeOfHasAttr at h
  split at h
  · simp only [ok, bind, Except.bind] at h; split at h <;> simp_all; exact ⟨_, h.1.symm⟩
  · split at h
    · simp only [ok, bind, Except.bind] at h; split at h <;> simp_all; exact ⟨_, h.1.symm⟩
    · split at h <;> simp_all [ok, err]; exact ⟨_, h.1.symm⟩
  · simp_all [err]

theorem typeOfGetAttr_shape {t₁ tx : TypedExpr} {x : Expr} {a : Attr} {c c' : Capabilities}
    {env : TypeEnv} (h : typeOfGetAttr t₁ x a c env = .ok (tx, c')) :
    ∃ ty, tx = .getAttr t₁ a ty := by
  unfold typeOfGetAttr at h
  split at h
  · simp only [ok, bind, Except.bind] at h; split at h <;> simp_all; exact ⟨_, h.1.symm⟩
  · split at h
    · simp only [ok, bind, Except.bind] at h; split at h <;> simp_all; exact ⟨_, h.1.symm⟩
    · simp_all [err]
  · simp_all [err]

theorem typeOfSet_shape {tys : List TypedExpr} {tx : TypedExpr} {c : Capabilities}
    (h : typeOfSet tys = .ok (tx, c)) : ∃ ty, tx = .set tys ty := by
  unfold typeOfSet at h
  split at h
  · simp_all [err]
  · split at h <;> simp_all [ok, err]; exact ⟨_, h.1.symm⟩

theorem typeOfCall_shape {xfn : ExtFun} {tys : List TypedExpr} {xs : List Expr} {tx : TypedExpr}
    {c : Capabilities} (h : typeOfCall xfn tys xs = .ok (tx, c)) : ∃ ty, tx = .call xfn tys ty := by
  unfold typeOfCall at h
  split at h
  all_goals first
    | (simp_all [ok, err]; exact ⟨_, h.1.symm⟩)
    | (simp only [ok, bind, Except.bind] at h; split at h <;> simp_all; exact ⟨_, h.1.symm⟩)
    | (unfold typeOfIsInRange at h; split at h
       · split at h <;> simp_all [ok, err]; exact ⟨_, h.1.symm⟩
       · simp_all [err])
    | simp_all [err]

/-! ### The bounds at the combinators of `&&`, `||` and `if` -/

theorem typeOfIf_rg {t₁ tx : TypedExpr} {c₁ c : Capabilities} {r₂ r₃ : ResultType}
    {n₁ n₂ n₃ : Nat} (h : typeOfIf (t₁, c₁) r₂ r₃ = .ok (tx, c)) (h₁ : RG t₁ n₁)
    (h₂ : ∀ t c, r₂ = .ok (t, c) → RG t n₂) (h₃ : ∀ t c, r₃ = .ok (t, c) → RG t n₃) :
    RG tx (n₁ + n₂ + n₃ + 1) := by
  unfold typeOfIf at h
  split at h
  · rename_i heq
    cases e2 : r₂ with
    | error => simp [e2, bind, Except.bind] at h
    | ok v =>
      obtain ⟨t, c'⟩ := v
      simp only [e2, ok, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have := h₂ t c' e2
      have := rlen_andReads (readsT t₁) (readsT t) (guardsT t₁)
      refine ⟨?_, by simp [guardsT]⟩
      simp only [readsT, heq]
      simp only [RG] at *; omega
  · rename_i heq
    cases e3 : r₃ with
    | error => simp [e3, bind, Except.bind] at h
    | ok v =>
      obtain ⟨t, c'⟩ := v
      simp only [e3, ok, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have := h₃ t c' e3
      have := rlen_catReads (readsT t₁) (readsT t)
      refine ⟨?_, by simp [guardsT]⟩
      simp only [readsT, heq]
      simp only [RG] at *; omega
  · rename_i heq
    cases e2 : r₂ with
    | error => simp [e2, bind, Except.bind] at h
    | ok v =>
    cases e3 : r₃ with
    | error => simp [e2, e3, bind, Except.bind] at h
    | ok w =>
      obtain ⟨t, c'⟩ := v
      obtain ⟨u, c''⟩ := w
      simp only [e2, e3, bind, Except.bind] at h
      split at h
      · simp only [ok, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        have := h₂ t c' e2
        have := h₃ u c'' e3
        have := rlen_andReads (readsT t₁) (readsT t) (guardsT t₁)
        have := rlen_catReads (andReads (readsT t₁) (readsT t) (guardsT t₁)) (readsT u)
        refine ⟨?_, by simp [guardsT]⟩
        simp only [readsT, heq]
        simp only [RG] at *; omega
      · simp [err] at h
  · simp [err] at h

theorem typeOfAnd_rg {t₁ tx : TypedExpr} {c₁ c : Capabilities} {r₂ : ResultType}
    {n₁ n₂ : Nat} (h : typeOfAnd (t₁, c₁) r₂ = .ok (tx, c)) (h₁ : RG t₁ n₁)
    (h₂ : ∀ t c, r₂ = .ok (t, c) → RG t n₂) : RG tx (n₁ + n₂ + 1) := by
  unfold typeOfAnd at h
  split at h
  · simp only [ok, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact h₁.mono (by omega)
  · cases e2 : r₂ with
    | error => simp [e2, bind, Except.bind] at h
    | ok v =>
      obtain ⟨t, c'⟩ := v
      simp only [e2, bind, Except.bind] at h
      have ht := h₂ t c' e2
      have := rlen_andReads (readsT t₁) (readsT t) (guardsT t₁)
      split at h <;> (simp [err] at h) <;>
      (simp only [ok, Except.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, -⟩ := h
       refine ⟨?_, ?_⟩ <;> simp only [readsT, guardsT, List.length_append] <;>
         simp only [RG] at * <;> omega)
  · simp [err] at h

theorem typeOfOr_rg {t₁ tx : TypedExpr} {c₁ c : Capabilities} {r₂ : ResultType}
    {n₁ n₂ : Nat} (h : typeOfOr (t₁, c₁) r₂ = .ok (tx, c)) (h₁ : RG t₁ n₁)
    (h₂ : ∀ t c, r₂ = .ok (t, c) → RG t n₂) : RG tx (n₁ + n₂ + 1) := by
  have key : ∀ t c', r₂ = .ok (t, c') → ∀ ty, RG (.or t₁ t ty) (n₁ + n₂ + 1) := by
    intro t c' e2 ty
    have ht := h₂ t c' e2
    have := rlen_catReads (readsT t₁) (readsT t)
    refine ⟨?_, ?_⟩ <;> simp only [readsT, guardsT, List.length_nil] <;>
      simp only [RG] at * <;> omega
  unfold typeOfOr at h
  split at h
  · simp only [ok, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact h₁.mono (by omega)
  · cases e2 : r₂ with
    | error => simp [e2, bind, Except.bind] at h
    | ok v =>
      obtain ⟨t, c'⟩ := v
      simp only [e2, bind, Except.bind] at h
      split at h
      · simp only [ok, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact key t c' e2 _
      · simp [err] at h
  · cases e2 : r₂ with
    | error => simp [e2, bind, Except.bind] at h
    | ok v =>
      obtain ⟨t, c'⟩ := v
      simp only [e2, bind, Except.bind] at h
      split at h
      all_goals first
        | (simp only [ok, Except.ok.injEq, Prod.mk.injEq] at h
           obtain ⟨rfl, -⟩ := h
           exact key t c' e2 _)
        | simp [err] at h
  · simp [err] at h

/-! ### The typing trees -/

theorem rlen_readsTs_cons (x : TypedExpr) (xs : List TypedExpr) :
    rlen (readsTs (x :: xs)) ≤ rlen (readsT x) + rlen (readsTs xs) := by
  simp only [readsTs]; exact rlen_catReads _ _

theorem rlen_readsTr_cons (a : Attr) (x : TypedExpr) (axs : List (Attr × TypedExpr)) :
    rlen (readsTr ((a, x) :: axs)) ≤ rlen (readsT x) + rlen (readsTr axs) := by
  simp only [readsTr]; exact rlen_catReads _ _

theorem mapM_ok_f2 {α β γ : Type} {f : α → Except γ β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → List.Forall₂ (fun a b => f a = .ok b) xs ys
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact .nil
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases e1 : f x with
    | error => simp [e1] at h
    | ok y =>
    cases e2 : xs.mapM f with
    | error => simp [e1, e2] at h
    | ok zs =>
      simp only [e1, e2, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact .cons e1 (mapM_ok_f2 e2)

theorem dead_res_ne {tx : TypedExpr} {c : Capabilities} : ATree.dead.res ≠ .ok (tx, c) := by
  simp [ATree.dead, ATree.res, ATree.ann]

mutual

/-- For every environment `env`, expression `x` and capabilities `c`: if the root of the typing
    tree `atype env x c` has the typed expression `tx`, then the reads and the `has` tests of `tx`
    number at most `exprMeas x`. -/
theorem atype_rg (env : TypeEnv) : ∀ (x : Expr) (c : Capabilities) (tx : TypedExpr)
    (c' : Capabilities), (atype env x c).res = .ok (tx, c') → RG tx (exprMeas x)
  | .lit p, c, tx, c', h => by
    simp only [atype, ATree.res, ATree.ann] at h
    obtain ⟨ty, rfl⟩ := typeOfLit_shape h
    simp [RG, readsT, guardsT, rlen]
  | .var .action, c, tx, c', h => by
    simp only [atype, ATree.res, ATree.ann] at h
    obtain ⟨ty, rfl⟩ := typeOfLit_shape h
    simp [RG, readsT, guardsT, rlen]
  | .var .principal, c, tx, c', h | .var .resource, c, tx, c', h
  | .var .context, c, tx, c', h => by
    simp only [atype, ATree.res, ATree.ann] at h
    obtain ⟨ty, rfl⟩ := typeOfVar_shape h
    simp [RG, readsT, guardsT, rlen]
  | .ite x₁ x₂ x₃, c, tx, c', h => by
    rw [atype] at h
    cases ht : atype env x₁ c with
    | node a1 k1 =>
    rw [ht] at h
    cases a1 with
    | none => simp [ATree.res, ATree.ann] at h
    | some r =>
    cases r with
    | error e => simp [ATree.res, ATree.ann] at h
    | ok v =>
      obtain ⟨ty₁, c₁⟩ := v
      simp only at h
      have ih1 := atype_rg env x₁ c ty₁ c₁ (by rw [ht]; rfl)
      change typeOfIf (ty₁, c₁) _ _ = .ok (tx, c') at h
      refine (typeOfIf_rg (n₂ := exprMeas x₂) (n₃ := exprMeas x₃) h ih1 ?_ ?_).mono
        (by simp only [exprMeas]; omega)
      · intro t c2 h2
        have h2' : (match ty₁.typeOf with | .bool .ff => ATree.dead | _ => atype env x₂ (c ∪ c₁)).res =
          .ok (t, c2) := h2
        split at h2'
        · exact absurd h2' dead_res_ne
        · exact atype_rg env x₂ _ t c2 h2'
      · intro t c2 h2
        have h2' : (match ty₁.typeOf with | .bool .tt => ATree.dead | _ => atype env x₃ c).res =
          .ok (t, c2) := h2
        split at h2'
        · exact absurd h2' dead_res_ne
        · exact atype_rg env x₃ _ t c2 h2'
  | .and x₁ x₂, c, tx, c', h => by
    rw [atype] at h
    cases ht : atype env x₁ c with
    | node a1 k1 =>
    rw [ht] at h
    cases a1 with
    | none => simp [ATree.res, ATree.ann] at h
    | some r =>
    cases r with
    | error e => simp [ATree.res, ATree.ann] at h
    | ok v =>
      obtain ⟨ty₁, c₁⟩ := v
      simp only at h
      have ih1 := atype_rg env x₁ c ty₁ c₁ (by rw [ht]; rfl)
      change typeOfAnd (ty₁, c₁) _ = .ok (tx, c') at h
      refine (typeOfAnd_rg (n₂ := exprMeas x₂) h ih1 ?_).mono (by simp only [exprMeas]; omega)
      intro t c2 h2
      have h2' : (match ty₁.typeOf with | .bool .ff => ATree.dead | _ => atype env x₂ (c ∪ c₁)).res =
        .ok (t, c2) := h2
      split at h2'
      · exact absurd h2' dead_res_ne
      · exact atype_rg env x₂ _ t c2 h2'
  | .or x₁ x₂, c, tx, c', h => by
    rw [atype] at h
    cases ht : atype env x₁ c with
    | node a1 k1 =>
    rw [ht] at h
    cases a1 with
    | none => simp [ATree.res, ATree.ann] at h
    | some r =>
    cases r with
    | error e => simp [ATree.res, ATree.ann] at h
    | ok v =>
      obtain ⟨ty₁, c₁⟩ := v
      simp only at h
      have ih1 := atype_rg env x₁ c ty₁ c₁ (by rw [ht]; rfl)
      change typeOfOr (ty₁, c₁) _ = .ok (tx, c') at h
      refine (typeOfOr_rg (n₂ := exprMeas x₂) h ih1 ?_).mono (by simp only [exprMeas]; omega)
      intro t c2 h2
      have h2' : (match ty₁.typeOf with | .bool .tt => ATree.dead | _ => atype env x₂ c).res =
        .ok (t, c2) := h2
      split at h2'
      · exact absurd h2' dead_res_ne
      · exact atype_rg env x₂ _ t c2 h2'
  | .unaryApp op x₁, c, tx, c', h => by
    rw [atype] at h
    cases e1 : (atype env x₁ c).res with
    | error e => rw [e1] at h; simp [ATree.res, ATree.ann, bind, Except.bind] at h
    | ok v =>
      obtain ⟨ty₁, c₁⟩ := v
      rw [e1] at h
      simp only [ATree.res, ATree.ann, bind, Except.bind] at h
      obtain ⟨ty, rfl⟩ := typeOfUnaryApp_shape h
      have := atype_rg env x₁ c ty₁ c₁ e1
      simp only [RG, readsT, guardsT, exprMeas] at this ⊢
      refine ⟨?_, by simp⟩
      split <;> (try simp only [rlen_none]) <;> omega
  | .binaryApp op x₁ x₂, c, tx, c', h => by
    rw [atype] at h
    cases e1 : (atype env x₁ c).res with
    | error e => rw [e1] at h; simp [ATree.res, ATree.ann, bind, Except.bind] at h
    | ok v =>
    cases e2 : (atype env x₂ c).res with
    | error e => rw [e1, e2] at h; simp [ATree.res, ATree.ann, bind, Except.bind] at h
    | ok w =>
      obtain ⟨ty₁, c₁⟩ := v
      obtain ⟨ty₂, c₂⟩ := w
      rw [e1, e2] at h
      simp only [ATree.res, ATree.ann, bind, Except.bind] at h
      obtain ⟨ty, rfl⟩ := typeOfBinaryApp_shape h
      have h1 := atype_rg env x₁ c ty₁ c₁ e1
      have h2 := atype_rg env x₂ c ty₂ c₂ e2
      have := rlen_catReads (readsT ty₁) (readsT ty₂)
      simp only [RG, readsT, guardsT, exprMeas] at h1 h2 ⊢
      refine ⟨?_, by simp⟩
      split <;> (try simp only [rlen_none]) <;> omega
  | .hasAttr x₁ a, c, tx, c', h => by
    rw [atype] at h
    cases e1 : (atype env x₁ c).res with
    | error e => rw [e1] at h; simp [ATree.res, ATree.ann, bind, Except.bind] at h
    | ok v =>
      obtain ⟨ty₁, c₁⟩ := v
      rw [e1] at h
      simp only [ATree.res, ATree.ann, bind, Except.bind] at h
      obtain ⟨ty, rfl⟩ := typeOfHasAttr_shape h
      have := atype_rg env x₁ c ty₁ c₁ e1
      simp only [RG, readsT, guardsT, exprMeas, List.length_singleton] at this ⊢
      omega
  | .extHasAttr x₁ a l, c, tx, c', h => by
    rw [atype] at h
    cases e1 : (atype env x₁ c).res with
    | error e => rw [e1] at h; simp [ATree.res, ATree.ann, bind, Except.bind] at h
    | ok v =>
      obtain ⟨ty₁, c₁⟩ := v
      rw [e1] at h
      simp only [ATree.res, ATree.ann, bind, Except.bind] at h
      split at h
      · simp at h
      · simp only [ok, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        have := atype_rg env x₁ c ty₁ c₁ e1
        simp only [RG, readsT, guardsT, exprMeas, List.length_nil] at this ⊢
        omega
  | .getAttr x₁ a, c, tx, c', h => by
    rw [atype] at h
    cases e1 : (atype env x₁ c).res with
    | error e => rw [e1] at h; simp [ATree.res, ATree.ann, bind, Except.bind] at h
    | ok v =>
      obtain ⟨ty₁, c₁⟩ := v
      rw [e1] at h
      simp only [ATree.res, ATree.ann, bind, Except.bind] at h
      obtain ⟨ty, rfl⟩ := typeOfGetAttr_shape h
      have := atype_rg env x₁ c ty₁ c₁ e1
      simp only [RG, readsT, guardsT, exprMeas, List.length_nil] at this ⊢
      refine ⟨?_, by omega⟩
      cases e : readsT ty₁ <;> simp only [rlen, e, Option.map_none, Option.map_some] at this ⊢
      · omega
      · split <;> (try simp only [List.length_cons]) <;> omega
  | .set xs, c, tx, c', h => by
    simp only [atype, ATree.res, ATree.ann, bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i tys e1
      obtain ⟨ty, rfl⟩ := typeOfSet_shape h
      have := atypeList_rg env xs c tys (mapM_ok_f2 e1)
      simp only [RG, readsT, guardsT, exprMeas, List.length_nil] at this ⊢
      omega
  | .call xfn xs, c, tx, c', h => by
    simp only [atype, ATree.res, ATree.ann, bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i tys e1
      obtain ⟨ty, rfl⟩ := typeOfCall_shape h
      have := atypeList_rg env xs c tys (mapM_ok_f2 e1)
      simp only [RG, readsT, guardsT, exprMeas, List.length_nil] at this ⊢
      refine ⟨?_, by simp⟩
      split <;> (try simp only [rlen_none]) <;> omega
  | .record axs, c, tx, c', h => by
    simp only [atype, ATree.res, ATree.ann, bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i atys e1
      simp only [ok, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have := atypeRec_rg env axs c atys ((mapM_ok_f2 e1).imp fun {u v} huv => by
        obtain ⟨a₁, t⟩ := u
        have huv' : Except.map (fun x => (a₁, x.1)) t.res = .ok v := huv
        cases e : t.res with
        | error => rw [e] at huv'; simp [Except.map] at huv'
        | ok w =>
          rw [e] at huv'
          simp only [Except.map, Except.ok.injEq] at huv'
          subst huv'
          exact ⟨rfl, w.2, rfl⟩)
      simp only [RG, readsT, guardsT, exprMeas, List.length_nil] at this ⊢
      omega

/-- `atype_rg` on the elements of a set or the arguments of a call. -/
theorem atypeList_rg (env : TypeEnv) : ∀ (xs : List Expr) (c : Capabilities)
    (tys : List TypedExpr),
    List.Forall₂ (fun t ty => justType t.res = .ok ty) (atypeList env xs c) tys →
    rlen (readsTs tys) ≤ exprsMeas xs
  | [], c, tys, h => by
    simp only [atypeList] at h
    cases h; simp [readsTs, rlen]
  | x :: xs, c, tys, h => by
    simp only [atypeList] at h
    cases h with
    | cons e1 h2 =>
      rename_i t ts
      have h1 : RG t (exprMeas x) := by
        unfold justType at e1
        cases e : (atype env x c).res with
        | error => simp [e, Except.map] at e1
        | ok v =>
          simp [e, Except.map] at e1
          subst e1
          exact atype_rg env x c v.1 v.2 e
      have h2 := atypeList_rg env xs c ts h2
      have := rlen_readsTs_cons t ts
      simp only [RG, exprsMeas] at h1 ⊢
      omega

/-- `atype_rg` on the values of a record. -/
theorem atypeRec_rg (env : TypeEnv) : ∀ (axs : List (Attr × Expr)) (c : Capabilities)
    (atys : List (Attr × TypedExpr)),
    List.Forall₂ (fun (u : Attr × ATree) (v : Attr × TypedExpr) =>
      u.1 = v.1 ∧ ∃ c', u.2.res = .ok (v.2, c')) (atypeRec env axs c) atys →
    rlen (readsTr atys) ≤ attrsMeas axs
  | [], c, atys, h => by
    simp only [atypeRec] at h
    cases h; simp [readsTr, rlen]
  | (a, x) :: axs, c, atys, h => by
    simp only [atypeRec] at h
    cases h with
    | cons e1 h2 =>
      rename_i v ts
      obtain ⟨a', t⟩ := v
      obtain ⟨-, c', e⟩ := e1
      have h1 := atype_rg env x c t c' e
      have h2 := atypeRec_rg env axs c ts h2
      have := rlen_readsTr_cons a' t ts
      simp only [RG, attrsMeas] at h1 ⊢
      omega

end

/-! ### The merged typing -/

/-- `t` is a typing tree of `x`: a dead tree or `atype env x c` for some environment and
    capabilities. -/
def TreeOf (x : Expr) (t : ATree) : Prop := t = ATree.dead ∨ ∃ env c, t = atype env x c

theorem annW_sann {x : Expr} {t : ATree} (h : TreeOf x t) : annW t.sann ≤ exprMeas x := by
  rcases h with rfl | ⟨env, c, rfl⟩
  · simp [ATree.dead, ATree.sann, ATree.ann, slimAnn, annW]
  · cases e : (atype env x c).ann with
    | none => simp [ATree.sann, e, slimAnn, annW]
    | some r =>
      cases r with
      | error => simp [ATree.sann, e, slimAnn, slimRes, annW]
      | ok v =>
        obtain ⟨tx, c'⟩ := v
        have := atype_rg env x c tx c' (by simp [ATree.res, e])
        simp only [ATree.sann, e, slimAnn, Option.map_some, slimRes, annW, slimW, slimT]
        simp only [RG] at this
        cases hr : readsT tx <;> simp only [hr, rlen] at this ⊢ <;> omega

theorem annsW_map_le {x : Expr} : ∀ {ts : List ATree}, (∀ t ∈ ts, TreeOf x t) →
    annsW (ts.map ATree.sann) ≤ exprMeas x
  | [], _ => by simp [annsW]
  | t :: ts, h => by
    have h1 := annW_sann (h t (by simp))
    have h2 := annsW_map_le (ts := ts) (fun u hu => h u (by simp [hu]))
    simp only [annsW, List.map_cons, List.foldr_cons] at h2 ⊢
    omega

theorem treeOf_and {x₁ x₂ : Expr} {t : ATree} (h : TreeOf (.and x₁ x₂) t) :
    TreeOf x₁ (t.kid 0) ∧ TreeOf x₂ (t.kid 1) := by
  rcases h with rfl | ⟨env, c, rfl⟩
  · simp [TreeOf, ATree.dead, ATree.kid, ATree.kids]
  · rw [atype]
    cases e1 : (atype env x₁ c).res with
    | error =>
      simp only [ATree.kid, ATree.kids, List.getD_cons_zero, List.getD_cons_succ]
      exact ⟨.inr ⟨env, c, rfl⟩, .inl rfl⟩
    | ok v =>
      obtain ⟨ty₁, c₁⟩ := v
      simp only [ATree.kid, ATree.kids, List.getD_cons_zero, List.getD_cons_succ]
      refine ⟨.inr ⟨env, c, rfl⟩, ?_⟩
      split
      · exact .inl rfl
      · exact .inr ⟨env, _, rfl⟩

theorem treeOf_unary {op : UnaryOp} {x₁ : Expr} {t : ATree} (h : TreeOf (.unaryApp op x₁) t) :
    TreeOf x₁ (t.kid 0) := by
  rcases h with rfl | ⟨env, c, rfl⟩
  · simp [TreeOf, ATree.dead, ATree.kid, ATree.kids]
  · rw [atype]
    simp only [ATree.kid, ATree.kids, List.getD_cons_zero]
    exact .inr ⟨env, c, rfl⟩

/-- For every expression `x` and list `ts` of typing trees of `x`, the width of `merge x ts` is
    at most `exprMeas x`. -/
theorem andW_merge : ∀ (x : Expr) (ts : List ATree), (∀ t ∈ ts, TreeOf x t) →
    andW (merge x ts) ≤ exprMeas x
  | .and x₁ x₂, ts, h => by
    have h1 := andW_merge x₁ (ts.map (·.kid 0)) (by
      intro u hu; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu; exact (treeOf_and (h t ht)).1)
    have h2 := andW_merge x₂ (ts.map (·.kid 1)) (by
      intro u hu; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu; exact (treeOf_and (h t ht)).2)
    have h0 := annsW_map_le h
    simp only [merge, andW, exprMeas] at h0 h1 h2 ⊢
    omega
  | .unaryApp op x₁, ts, h => by
    have h1 := andW_merge x₁ (ts.map (·.kid 0)) (by
      intro u hu; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu; exact treeOf_unary (h t ht))
    have h0 := annsW_map_le h
    cases op <;> simp only [merge, andW, exprMeas, MTypedExpr.anns] at h0 h1 ⊢ <;> omega
  | .lit _, ts, h | .var _, ts, h | .ite _ _ _, ts, h | .or _ _, ts, h
  | .binaryApp _ _ _, ts, h | .getAttr _ _, ts, h | .hasAttr _ _, ts, h
  | .extHasAttr _ _ _, ts, h | .set _, ts, h | .record _, ts, h | .call _ _, ts, h => by
    have h0 := annsW_map_le h
    simp only [merge, andW, MTypedExpr.anns]
    omega

/-- For every expression `x` and list `ts` of trees, the number of `&&` nodes of `merge x ts`
    above its leaves is at most `exprMeas x`. -/
theorem andN_merge : ∀ (x : Expr) (ts : List ATree), andN (merge x ts) ≤ exprMeas x
  | .and x₁ x₂, ts => by
    have h1 := andN_merge x₁ (ts.map (·.kid 0))
    have h2 := andN_merge x₂ (ts.map (·.kid 1))
    simp only [merge, andN, exprMeas] at h1 h2 ⊢
    omega
  | .unaryApp op x₁, ts => by
    have h1 := andN_merge x₁ (ts.map (·.kid 0))
    cases op <;> simp only [merge, andN, exprMeas] at h1 ⊢ <;> omega
  | .lit _, ts | .var _, ts | .ite _ _ _, ts | .or _ _, ts
  | .binaryApp _ _ _, ts | .getAttr _ _, ts | .hasAttr _ _, ts
  | .extHasAttr _ _ _, ts | .set _, ts | .record _, ts | .call _ _, ts => by
    simp only [merge, andN]
    omega

/-- **The width and the `&&` count of a merged typing.** For every policy `p`, list of
    environments `envs` and typing `m`: if `mergedIn p envs` returns `m`, then `andW m` and
    `andN m` are at most `exprMeas p.toExpr`. -/
theorem mergedIn_andW {p : Policy} {envs : List TypeEnv} {m : MTypedExpr}
    (h : mergedIn p envs = .ok m) : andW m ≤ exprMeas p.toExpr ∧ andN m ≤ exprMeas p.toExpr := by
  rw [Cedarc.Proof.mergedIn_eq] at h
  simp only [bind, Except.bind] at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    subst h
    refine ⟨andW_merge _ _ fun t ht => ?_, andN_merge _ _⟩
    obtain ⟨env, -, rfl⟩ := List.mem_map.1 ht
    exact .inr ⟨env, _, rfl⟩

/-- **The measure of normalisation on a merged typing.** For every policy `p`, list of
    environments `envs` and typing `m`: if `mergedIn p envs` returns `m`, then
    `normMergedBound p m` is `12 * exprMeas p.toExpr + 4`. -/
theorem normMergedBound_mergedIn {p : Policy} {envs : List TypeEnv} {m : MTypedExpr}
    (h : mergedIn p envs = .ok m) : normMergedBound p m ≤ 12 * exprMeas p.toExpr + 4 := by
  obtain ⟨h1, h2⟩ := mergedIn_andW h
  unfold normMergedBound
  omega

/-- **The measure of normalisation after `retypeWith`.** For every policy `p`, list of
    environments `envs` and typing `m`: if `mergedIn p envs` returns `m`, then the measure
    `normMergedBound` of the pair that `Rewrite.retypeWith envs (p, m)` returns is at most
    `12 * exprMeas p.toExpr + 4`. -/
theorem normMergedBound_retypeWith {p : Policy} {envs : List TypeEnv} {m : MTypedExpr}
    (h : mergedIn p envs = .ok m) :
    normMergedBound (Rewrite.retypeWith envs (p, m)).1 (Rewrite.retypeWith envs (p, m)).2 ≤
      12 * exprMeas p.toExpr + 4 := by
  unfold Rewrite.retypeWith
  split
  · exact normMergedBound_mergedIn h
  · split
    · rename_i n hn
      have h1 := normMergedBound_mergedIn hn
      have h2 := dedupPolicy_size p
      dsimp only at h1 ⊢
      omega
    · exact normMergedBound_mergedIn h

end CedarcProofs.CF

/-! ### Measures without the typings -/

namespace CedarcProofs
open CF Dec Cedarx.Packed Cedarc.IR Cedarc.Pass Cedarc.DecisionPath

theorem foldr_zip_le {α β : Type} {R : α → β → Prop} {f : α × β → Nat} {g : α → Nat}
    (hfg : ∀ p m, R p m → f (p, m) ≤ g p) :
    ∀ {ps : List α} {ms : List β}, List.Forall₂ R ps ms →
      ((ps.zip ms).map f).foldr max 0 ≤ (ps.map g).foldr max 0
  | [], [], .nil => by simp
  | p :: ps, m :: ms, .cons h hs => by
    have := foldr_zip_le hfg hs
    have := hfg p m h
    simp only [List.zip_cons_cons, List.map_cons, List.foldr_cons]
    omega

theorem foldr_max_mono {α : Type} {f g : α → Nat} (hfg : ∀ x, f x ≤ g x) :
    ∀ l : List α, l.foldr (fun p n => max (f p) n) 0 ≤ l.foldr (fun p n => max (g p) n) 0
  | [] => by simp
  | x :: l => by
    have := foldr_max_mono hfg l
    have := hfg x
    simp only [List.foldr_cons]
    omega

/-- Returns the measure of `steps::full_code` on the Lean environments `envs`, mode, policies
    `ps` and typings `ms` without the components that `fullMeas` takes on the typings: the
    measure of `full_path::code_of` (`fullCodeOfMeas`, which depends on the number of policies
    only), and for each policy `p` the measure of `dedup_conj` (`CF.dedupMeas p`) and
    `12 * exprMeas p.toExpr + 4`. -/
def fullMeasS (envs : List TypeEnv) (mode : FullPath.Mode) (ps : List Policy)
    (ms : List Merged.MTypedExpr) : Nat :=
  max (fullCodeOfMeas envs mode ((ps.zip ms).map (OptPasses.fullPolicySteps.run envs)))
    ((ps.map fun p => max (CF.dedupMeas p) (12 * exprMeas p.toExpr + 4)).foldr max 0)

/-- For all environments `envs`, policies `ps` and typings `ms` such that `mergedIn p envs`
    returns the typing at the position of `p`, `fullMeas` is at most `fullMeasS`. -/
theorem fullMeas_le_fullMeasS {envs : List TypeEnv} (mode : FullPath.Mode) {ps : List Policy}
    {ms : List Merged.MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    fullMeas envs mode ps ms ≤ fullMeasS envs mode ps ms := by
  unfold fullMeas fullMeasS
  have := foldr_zip_le (f := policyMeas envs)
    (g := fun p => max (CF.dedupMeas p) (12 * exprMeas p.toExpr + 4)) (fun p m h => by
      have := normMergedBound_retypeWith h
      unfold policyMeas
      dsimp only
      omega) hT
  omega

/-- Returns the measure of `steps::decision_code` on the Lean environments, policies `ps` and
    typings `ms` without the components that `decisionMeas` takes on the typings: for each
    policy `p`, `12 * exprMeas p.toExpr + 4` in place of the measures of `dedup_conj` and of
    `norm_step`; the measures of the decision tree and of the merge of the items are those of
    `decisionMeas`. -/
def decisionMeasS (M : IRMeas) (envs : List TypeEnv) (ps : List Policy)
    (ms : List Merged.MTypedExpr) : Nat :=
  let pm := (ps.zip ms).map (Steps.decisionPolicy envs)
  let its := Steps.decisionItems envs (Pass.index 0 pm)
  lmax [lmax (ps.map fun p => 12 * exprMeas p.toExpr + 4),
    decisionTreeMeas M envs its, mergeMeas (lowerItems envs its)]

/-- For all environments `envs`, policies `ps` and typings `ms` such that `mergedIn p envs`
    returns the typing at the position of `p`, and every `M` whose measure of `norm_step` is
    `normStepMeas`, `decisionMeas M Dec.dedupMeas` is at most `decisionMeasS M`. -/
theorem decisionMeas_le_decisionMeasS (M : IRMeas) (hM : M.normStep = normStepMeas)
    {envs : List TypeEnv} {ps : List Policy} {ms : List Merged.MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    decisionMeas M Dec.dedupMeas envs ps ms ≤ decisionMeasS M envs ps ms := by
  unfold decisionMeas decisionMeasS
  dsimp only
  have h1 := foldr_zip_le (f := Dec.dedupMeas envs) (g := fun p => 12 * exprMeas p.toExpr + 4)
    (fun p m _ => by
      have := dedupPolicy_size p
      unfold Dec.dedupMeas
      dsimp only
      omega) hT
  have h2 := foldr_zip_le (f := fun a => M.normStep (Rewrite.retypeWith envs a))
    (g := fun p => 12 * exprMeas p.toExpr + 4) (fun p m h => by
      have := normMergedBound_retypeWith h
      simp only [hM, normStepMeas, normMergedMeas]
      omega) hT
  simp only [lmax, List.foldr_cons, List.foldr_nil] at h1 h2 ⊢
  omega

theorem blockMeas_mono (M : StageMeas)
    (T : List Policy → List Merged.MTypedExpr → Schema → Kind → FullPath.Mode → Nat)
    (N : Policy → Merged.MTypedExpr → Nat)
    (hN : ∀ p envs m, mergedIn p envs = .ok m → M.normMerged p m ≤ N p m)
    (s : Schema) (kind : Kind) (mode : FullPath.Mode) (id : TemplateID) (t : Template) :
    blockMeas M s kind mode id t ≤ blockMeas { M with typed := T, normMerged := N } s kind mode id t := by
  unfold blockMeas
  cases kind <;> dsimp only <;> split <;> (try exact le_rfl) <;>
    (rename_i m hm; have := hN _ _ _ hm; omega)

/-- **Monotonicity of `setTMeas` in the measures of the typing pass and of normalisation.** For
    every stage measure `M`, measures `T` and `N`, input `inp`, schema `s`, kind and mode: if
    `T` is at least `M.typed` on the typings that `typePolicies` returns, and `N` is at least
    `M.normMerged` on the typings that `mergedIn` returns, then `setTMeas M` is at most
    `setTMeas` of `M` with `T` and `N` in place of these two measures. -/
theorem setTMeas_mono (M : StageMeas)
    (T : List Policy → List Merged.MTypedExpr → Schema → Kind → FullPath.Mode → Nat)
    (N : Policy → Merged.MTypedExpr → Nat) (inp : Cedarc.TInput) (s : Schema) (kind : Kind)
    (mode : FullPath.Mode)
    (hT : ∀ ms, typePolicies inp.statics s = .ok ms →
      M.typed inp.statics ms s kind mode ≤ T inp.statics ms s kind mode)
    (hN : ∀ p envs m, mergedIn p envs = .ok m → M.normMerged p m ≤ N p m) :
    setTMeas M inp s kind mode ≤ setTMeas { M with typed := T, normMerged := N } inp s kind mode := by
  unfold setTMeas
  cases e : typePolicies inp.statics s with
  | error => exact le_rfl
  | ok ms =>
    dsimp only
    have h1 := hT ms e
    have h2 := foldr_max_mono (f := fun p : TemplateID × Template => blockMeas M s kind mode p.1 p.2)
      (g := fun p => blockMeas { M with typed := T, normMerged := N } s kind mode p.1 p.2)
      (fun p => blockMeas_mono M T N hN s kind mode p.1 p.2) inp.templates
    have h3 : forbidsMeas { M with typed := T, normMerged := N } inp.statics ms s =
      forbidsMeas M inp.statics ms s := rfl
    rw [h3]
    omega

end CedarcProofs
