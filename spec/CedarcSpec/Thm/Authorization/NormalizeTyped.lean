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
  CedarcSpec.Thm.Authorization.NormalizeTyped — the typing `normMerged` rewrites along with the
  policy (`Exec/Normalize.lean`, `rassocPolicyM`, `splitPolicyM`) is the merged typing of the
  rewritten policy (`mergedIn_typed`).

  The proof is per environment, on `T env x p`, the typing tree of `x` at a position with
  capabilities `p` (`none`: a dead position, where `Merged.atype` records `dead`), and on
  `S env x p`, the type and capabilities of its result (`ResultType.typeOf`). `Typed x x' R`
  states that `x'` has the same result type and capabilities as `x` at every position, and that
  where `x` has no type error, `R` turns the merged typing of `x` into that of `x'`. It holds for
  `(a && b) && c` and `a && (b && c)` with `rotR` (`typed_rot`): `c` is typed under the same
  capabilities in the two forms, as `∪` on capabilities is associative (`union_assoc`), and the
  result types are those of the three-valued `&&` on `ff`, `tt` and `anyBool` (`andS_assoc`). It
  is preserved by `&&` and `!` (`Typed.and`, `Typed.not`) and by composition (`Typed.trans`),
  which gives `rassocAt` (`typed_rassocAt`), `rassocPolicy` and `splitPolicy`.
-/
module

public import CedarcSpec.Exec.Normalize
import all CedarcSpec.Exec.Normalize
import all CedarcSpec.Exec.MergedTyping
import all CedarcSpec.Exec.Policy
import all Cedar.Validation.Typechecker
import all Cedar.Spec.Policy
import all Cedar.Validation.TypedExpr
import Batteries.Data.List.Lemmas
import CedarcSpec.Thm.MergedTyping.Slim
import CedarcSpec.Thm.MergedTyping.All

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation Cedarc Cedarc.Normalize Cedarc.Merged

/-! ### Capabilities -/

theorem insert_union {α : Type} [BEq α] [LawfulBEq α] (x : α) (l c : List α) :
    (l.insert x) ∪ c = (l ∪ c).insert x := by
  by_cases h : x ∈ l
  · rw [List.insert_of_mem h, List.insert_of_mem (List.mem_union_iff.mpr (.inl h))]
  · rw [List.insert_of_not_mem h, List.cons_union]

/-- `∪` on lists is associative, as lists (not only as sets). -/
public theorem union_assoc {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (a b c : List α), (a ∪ b) ∪ c = a ∪ (b ∪ c)
  | [], b, c => by simp only [List.nil_union]
  | x :: a, b, c => by rw [List.cons_union, List.cons_union, insert_union, union_assoc a b c]

/-! ### `&&` and `!` on result types -/

/-- The type and capabilities of a result. -/
public abbrev Summ := Except TypeError (CedarType × Capabilities)

/-- The type and capabilities of `x && y` from those of `x` and `y` (`typeOfAnd`). -/
@[expose] public def andS : Summ → Summ → Summ
  | .error e, _ => .error e
  | .ok (ty₁, c₁), r₂ =>
    match ty₁ with
    | .bool .ff => .ok (.bool .ff, ∅)
    | .bool b₁ =>
      match r₂ with
      | .error e => .error e
      | .ok (ty₂, c₂) =>
        match ty₂ with
        | .bool .ff => .ok (.bool .ff, ∅)
        | .bool .tt => .ok (.bool b₁, c₁ ∪ c₂)
        | .bool _ => .ok (.bool .anyBool, c₁ ∪ c₂)
        | _ => .error (.unexpectedType ty₂)
    | _ => .error (.unexpectedType ty₁)

/-- The type and capabilities of `!x` from those of `x` (`typeOfUnaryApp`). -/
@[expose] public def notS : Summ → Summ
  | .error e => .error e
  | .ok (ty, _) =>
    match ty with
    | .bool b => .ok (.bool b.not, ∅)
    | _ => .error (.unexpectedType ty)

/-- The capabilities the right operand of `x && y` is typed under, from the position of the node
    and the result of `x`: none (dead) if the node is dead, `x` has an error or is typed `ff`. -/
@[expose] public def nx : Option Capabilities → Summ → Option Capabilities
  | some c, .ok (ty, c₁) =>
    match ty with
    | .bool .ff => none
    | _ => some (c ∪ c₁)
  | _, _ => none

theorem typeOfAnd_typeOf (tx : TypedExpr) (c₁ : Capabilities) (r₂ : ResultType) :
    (typeOfAnd (tx, c₁) r₂).typeOf = andS (.ok (tx.typeOf, c₁)) r₂.typeOf := by
  unfold typeOfAnd andS
  rcases r₂ with e | ⟨tx₂, c₂⟩ <;>
  rcases hty : tx.typeOf with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;>
  simp only [ResultType.typeOf, Except.map, ok, err, hty, bind, Except.bind] <;>
  rcases hty₂ : tx₂.typeOf with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;>
  simp only [TypedExpr.typeOf]

theorem notS_typeOf (r : ResultType) :
    ResultType.typeOf (do let (ty, _) ← r; typeOfUnaryApp .not ty) = notS r.typeOf := by
  rcases r with e | ⟨tx, c⟩
  · rfl
  · simp only [ResultType.typeOf, Except.map, notS, typeOfUnaryApp, bind, Except.bind]
    rcases hty : tx.typeOf with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;>
      simp only [ok, err, Function.comp_def, TypedExpr.typeOf]

theorem andS_ok_left {s₁ s₂ : Summ} {r} (h : andS s₁ s₂ = .ok r) : ∃ r₁, s₁ = .ok r₁ := by
  rcases s₁ with e | r₁
  · cases h
  · exact ⟨r₁, rfl⟩

theorem andS_ok_right {p : Option Capabilities} {s₁ s₂ : Summ} {r} (h : andS s₁ s₂ = .ok r) :
    nx p s₁ = none ∨ ∃ r₂, s₂ = .ok r₂ := by
  rcases s₂ with e | r₂
  · left
    rcases p with _ | c
    · rfl
    rcases s₁ with e₁ | ⟨ty₁, c₁⟩
    · rfl
    rcases ty₁ with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | cases h
  · exact .inr ⟨r₂, rfl⟩

theorem notS_ok {s : Summ} {r} (h : notS s = .ok r) : ∃ r₁, s = .ok r₁ := by
  rcases s with e | r₁
  · cases h
  · exact ⟨r₁, rfl⟩

/-- The right operand of `c` in `(a && b) && c` and `a && (b && c)` is typed under the same
    capabilities, where `a && b` has no type error. -/
theorem nx_assoc (p : Option Capabilities) (sa sb : Summ)
    (h : p = none ∨ ∃ r, andS sa sb = .ok r) :
    nx (nx p sa) sb = nx p (andS sa sb) := by
  rcases p with _ | c
  · rfl
  rcases h with h | ⟨r, h⟩
  · cases h
  rcases sa with e | ⟨ty₁, c₁⟩
  · rfl
  rcases ty₁ with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;> try rfl
  all_goals first
    | cases h
    | (rcases sb with e | ⟨ty₂, c₂⟩
       · rfl
       rcases ty₂ with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;>
         first | rfl | (simp only [nx, andS, union_assoc]; done) | cases h)

/-- `&&` on result types is associative, the right operand of the last conjunct being typed
    under the capabilities of its position in each form. -/
theorem andS_assoc (p : Option Capabilities) (sa sb : Summ) (f : Option Capabilities → Summ) :
    andS sa (andS sb (f (nx (nx p sa) sb))) = andS (andS sa sb) (f (nx p (andS sa sb))) := by
  rcases sa with e | ⟨ty₁, c₁⟩
  · rfl
  rcases ty₁ with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;> try rfl
  all_goals
    rcases sb with e | ⟨ty₂, c₂⟩
    · rfl
    rcases ty₂ with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;> try rfl
  all_goals
    rw [nx_assoc p _ _ (by rcases p with _ | c <;> simp [andS])]
    generalize f _ = sc
    rcases sc with e | ⟨ty₃, c₃⟩
    · rfl
    rcases ty₃ with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;> simp only [andS, union_assoc]

/-! ### The typing tree at a position -/

/-- `Normalize.annRes` on the full annotation (`Merged.ATree.res`). -/
@[expose] public def annResR : Option ResultType → ResultType
  | some r => r
  | none => .error .emptySetErr

/-- `Normalize.andAnn` on the full annotation: what `Merged.atype` records at `x && y`. -/
@[expose] public def andAnnR : Option ResultType → Option ResultType → Option ResultType
  | none, _ => none
  | some (.error e), _ => some (.error e)
  | some (.ok r), a => some (typeOfAnd r (annResR a))

/-- `Normalize.notAnn` on the full annotation: what `Merged.atype` records at `!x`. -/
@[expose] public def notAnnR : Option ResultType → Option ResultType
  | none => none
  | some r => some (do let (ty, _) ← r; typeOfUnaryApp .not ty)

theorem slimAnn_andAnnR (a b : Option ResultType) :
    slimAnn (andAnnR a b) = andAnn (slimAnn a) (slimAnn b) := by
  rcases a with _ | _ | ⟨tx, c⟩
  · rfl
  · rfl
  · show some (slimRes (typeOfAnd (tx, c) (annResR b))) = some (andSlim (slimT tx) (annRes (slimAnn b)))
    rw [Merged.slimRes_typeOfAnd]
    rcases b with _ | _ | _ <;> rfl

theorem slimAnn_notAnnR (a : Option ResultType) : slimAnn (notAnnR a) = notAnn (slimAnn a) := by
  rcases a with _ | r
  · rfl
  · show some (slimRes (do let (ty, _) ← r; typeOfUnaryApp .not ty)) = some (notSlim (slimRes r))
    rw [Merged.slimRes_not]

/-- The typing tree of `x` in `env` at a position with capabilities `p`; `dead` at a dead one. -/
@[expose] public def T (env : TypeEnv) (x : Expr) : Option Capabilities → ATree
  | none => ATree.dead
  | some c => atype env x c

/-- The result type and capabilities of `x` in `env` at the position `p`. -/
@[expose] public def S (env : TypeEnv) (x : Expr) (p : Option Capabilities) : Summ :=
  (T env x p).res.typeOf

theorem atype_ann_res (env : TypeEnv) (x : Expr) (c : Capabilities) :
    (atype env x c).ann = some (atype env x c).res := by
  cases x with
  | var v => cases v <;> rfl
  | ite x₁ x₂ x₃ => unfold atype; dsimp only; split <;> rfl
  | and x₁ x₂ => unfold atype; dsimp only; split <;> rfl
  | or x₁ x₂ => unfold atype; dsimp only; split <;> rfl
  | _ => rfl

theorem atype_and (env : TypeEnv) (x y : Expr) (c : Capabilities) :
    atype env (.and x y) c =
      match (atype env x c).res with
      | .error e => .node (some (.error e)) [atype env x c, ATree.dead]
      | .ok (ty₁, c₁) =>
        let t₂ := match ty₁.typeOf with
          | .bool .ff => ATree.dead
          | _ => atype env y (c ∪ c₁)
        .node (some (typeOfAnd (ty₁, c₁) t₂.res)) [atype env x c, t₂] := by
  rw [atype]; rfl

theorem T_and_ann (env : TypeEnv) (x y : Expr) (p : Option Capabilities) :
    (T env (.and x y) p).ann = andAnnR (T env x p).ann (T env y (nx p (S env x p))).ann := by
  rcases p with _ | c
  · rfl
  simp only [T, S]
  rw [atype_ann_res env x c, atype_and]
  generalize (atype env x c).res = r
  rcases r with e | ⟨ty₁, c₁⟩
  · rfl
  · simp only [ResultType.typeOf, Except.map, andAnnR, nx, ATree.ann]
    congr 2
    generalize ty₁.typeOf = ty
    rcases ty with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;> rfl

theorem T_and_kid0 (env : TypeEnv) (x y : Expr) (p : Option Capabilities) :
    (T env (.and x y) p).kid 0 = T env x p := by
  rcases p with _ | c
  · rfl
  simp only [T]
  rw [atype_and]
  split <;> rfl

theorem T_and_kid1 (env : TypeEnv) (x y : Expr) (p : Option Capabilities) :
    (T env (.and x y) p).kid 1 = T env y (nx p (S env x p)) := by
  rcases p with _ | c
  · rfl
  simp only [T, S]
  rw [atype_and]
  generalize (atype env x c).res = r
  rcases r with e | ⟨ty₁, c₁⟩
  · rfl
  · simp only [ResultType.typeOf, Except.map, nx, ATree.kid, ATree.kids]
    generalize ty₁.typeOf = ty
    rcases ty with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;> rfl

theorem S_and (env : TypeEnv) (x y : Expr) (p : Option Capabilities) :
    S env (.and x y) p = andS (S env x p) (S env y (nx p (S env x p))) := by
  rcases p with _ | c
  · rfl
  have hk := T_and_kid1 env x y (some c)
  simp only [T, S] at hk ⊢
  rw [← hk, atype_and]
  generalize (atype env x c).res = r
  rcases r with e | ⟨ty₁, c₁⟩
  · rfl
  · simp only [ATree.res, ATree.ann, ATree.kid, ATree.kids]
    exact typeOfAnd_typeOf ty₁ c₁ _

theorem T_not_ann (env : TypeEnv) (x : Expr) (p : Option Capabilities) :
    (T env (.unaryApp .not x) p).ann = notAnnR (T env x p).ann := by
  rcases p with _ | c
  · rfl
  simp only [T]
  rw [atype_ann_res env x c]
  rfl

theorem T_not_kid0 (env : TypeEnv) (x : Expr) (p : Option Capabilities) :
    (T env (.unaryApp .not x) p).kid 0 = T env x p := by
  rcases p with _ | c <;> rfl

theorem S_not (env : TypeEnv) (x : Expr) (p : Option Capabilities) :
    S env (.unaryApp .not x) p = notS (S env x p) := by
  rcases p with _ | c
  · rfl
  exact notS_typeOf _

/-! ### Merging -/

theorem anns_merge : ∀ (x : Expr) (ts : List ATree), (merge x ts).anns = ts.map ATree.sann := by
  intro x ts
  cases x <;> rfl

theorem zipWith_map_map {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (h : α → γ) :
    ∀ l : List α, List.zipWith f (l.map g) (l.map h) = l.map fun a => f (g a) (h a)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.zipWith_cons_cons, zipWith_map_map f g h l]

theorem merge_and_T (x y : Expr) (envs : List TypeEnv) (P : TypeEnv → Option Capabilities) :
    merge (.and x y) (envs.map fun e => T e (.and x y) (P e)) =
      andM (merge x (envs.map fun e => T e x (P e)))
        (merge y (envs.map fun e => T e y (nx (P e) (S e x (P e))))) := by
  simp only [merge, Normalize.andM, anns_merge, List.map_map, Function.comp_def, T_and_kid0, T_and_kid1,
    ATree.sann, T_and_ann, slimAnn_andAnnR, zipWith_map_map]

theorem merge_not_T (x : Expr) (envs : List TypeEnv) (P : TypeEnv → Option Capabilities) :
    merge (.unaryApp .not x) (envs.map fun e => T e (.unaryApp .not x) (P e)) =
      notM (merge x (envs.map fun e => T e x (P e))) := by
  simp only [merge, Normalize.notM, anns_merge, List.map_map, Function.comp_def, T_not_kid0, ATree.sann,
    T_not_ann, slimAnn_notAnnR]

/-! ### Rewrites with their typings -/

/-- `x` has no type error at the position `p`, or `p` is dead. -/
@[expose] public def OK (env : TypeEnv) (x : Expr) (p : Option Capabilities) : Prop :=
  p = none ∨ ∃ r, S env x p = .ok r

/-- `x'` has the result type and capabilities of `x` at every position, and `R` turns the merged
    typing of `x` into that of `x'` where `x` has no type error. -/
public structure Typed (x x' : Expr) (R : MTypedExpr → MTypedExpr) : Prop where
  summ : ∀ env p, S env x' p = S env x p
  tree : ∀ (envs : List TypeEnv) (P : TypeEnv → Option Capabilities), (∀ e ∈ envs, OK e x (P e)) →
    merge x' (envs.map fun e => T e x' (P e)) = R (merge x (envs.map fun e => T e x (P e)))

theorem Typed.refl (x : Expr) : Typed x x id :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem Typed.trans {x y z : Expr} {R₁ R₂ : MTypedExpr → MTypedExpr} (h₁ : Typed x y R₁) (h₂ : Typed y z R₂) :
    Typed x z (fun m => R₂ (R₁ m)) := by
  refine ⟨fun env p => (h₂.summ env p).trans (h₁.summ env p), fun envs P hok => ?_⟩
  rw [h₂.tree envs P (fun e he => by
    rcases hok e he with h | h
    · exact .inl h
    · exact .inr (by rw [h₁.summ]; exact h)), h₁.tree envs P hok]

theorem Typed.and {x x' y y' : Expr} {R₁ R₂ : MTypedExpr → MTypedExpr} (h₁ : Typed x x' R₁) (h₂ : Typed y y' R₂) :
    Typed (.and x y) (.and x' y') (andR R₁ R₂) := by
  refine ⟨fun env p => ?_, fun envs P hok => ?_⟩
  · rw [S_and, S_and, h₁.summ, h₂.summ]
  · rw [merge_and_T, merge_and_T]
    simp only [h₁.summ]
    rw [h₁.tree envs P ?_, h₂.tree envs _ ?_]
    · rfl
    · intro e he
      rcases hok e he with h | ⟨r, h⟩
      · left; rw [h]; rfl
      · rw [S_and] at h
        rcases andS_ok_right (p := P e) h with h' | h'
        · exact .inl h'
        · exact .inr h'
    · intro e he
      rcases hok e he with h | ⟨r, h⟩
      · exact .inl h
      · rw [S_and] at h
        exact .inr (andS_ok_left h)

theorem Typed.not {x x' : Expr} {R : MTypedExpr → MTypedExpr} (h : Typed x x' R) :
    Typed (.unaryApp .not x) (.unaryApp .not x') (notR R) := by
  refine ⟨fun env p => ?_, fun envs P hok => ?_⟩
  · rw [S_not, S_not, h.summ]
  · rw [merge_not_T, merge_not_T, h.tree envs P ?_]
    · rfl
    · intro e he
      rcases hok e he with h' | ⟨r, h'⟩
      · exact .inl h'
      · rw [S_not] at h'
        exact .inr (notS_ok h')

/-- `(a && b) && c` and `a && (b && c)`, with `rotR`. -/
theorem typed_rot (a b c : Expr) : Typed (.and (.and a b) c) (.and a (.and b c)) rotR := by
  refine ⟨fun env p => ?_, fun envs P hok => ?_⟩
  · rw [S_and, S_and, S_and, S_and]
    exact andS_assoc p _ _ (S env c)
  · rw [merge_and_T, merge_and_T, merge_and_T, merge_and_T]
    simp only [S_and]
    have hc : (envs.map fun e => T e c (nx (nx (P e) (S e a (P e))) (S e b (nx (P e) (S e a (P e)))))) =
        envs.map fun e => T e c (nx (P e) (andS (S e a (P e)) (S e b (nx (P e) (S e a (P e)))))) := by
      refine List.map_congr_left fun e he => ?_
      rw [nx_assoc]
      rcases hok e he with h | ⟨r, h⟩
      · exact .inl h
      · rw [S_and, S_and] at h
        exact .inr (andS_ok_left h)
    rw [hc]
    rfl

/-- `foldAnd A (s :: S)` and `A && conjAny s S`, with `S.length` turns. -/
theorem typed_foldAnd (A s : Expr) (S : List Expr) :
    Typed (foldAnd A (s :: S)) (.and A (conjAny s S)) (rotN S.length) := by
  induction S generalizing A s with
  | nil => exact Typed.refl _
  | cons z zs ih => exact (ih (.and A s) z).trans (typed_rot A s (conjAny z zs))

public theorem foldAnd_append (a : Expr) (l : List Expr) (r : Expr) :
    foldAnd a (l ++ [r]) = .and (foldAnd a l) r := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp [foldAnd, ih]

public theorem foldAnd_foldAnd (a : Expr) (l₁ l₂ : List Expr) :
    foldAnd (foldAnd a l₁) l₂ = foldAnd a (l₁ ++ l₂) := by
  induction l₁ generalizing a with
  | nil => rfl
  | cons x l ih => simp [foldAnd, ih]

public theorem foldAnd_spineE : ∀ b : Expr, foldAnd (spineE b).1 (spineE b).2 = b
  | .and a b' => by
    have ih := foldAnd_spineE a
    simp only [spineE]
    rw [foldAnd_append, ih]
  | .lit _ => rfl
  | .var _ => rfl
  | .ite _ _ _ => rfl
  | .or _ _ => rfl
  | .unaryApp _ _ => rfl
  | .binaryApp _ _ _ => rfl
  | .getAttr _ _ => rfl
  | .hasAttr _ _ => rfl
  | .extHasAttr _ _ _ => rfl
  | .set _ => rfl
  | .record _ => rfl
  | .call _ _ => rfl
termination_by b => sizeOf b
decreasing_by simp_wf; omega

/-- `rassocAt i b` with its typing `rassocAtM i b`. -/
theorem typed_rassocAt (i : Nat) (b : Expr) : Typed b (rassocAt i b) (rassocAtM i b) := by
  have hb := foldAnd_spineE b
  unfold rassocAt rassocAtM rassocCount
  generalize hs : spineE b = st at hb ⊢
  obtain ⟨h, t⟩ := st
  simp only at hb ⊢
  subst hb
  cases hd : (h :: t).drop i with
  | nil => exact Typed.refl _
  | cons s S =>
    simp only
    have hsplit := List.take_append_drop i (h :: t)
    rw [hd] at hsplit
    cases ht : (h :: t).take i with
    | nil =>
      simp only
      rw [ht] at hsplit
      simp only [List.nil_append, List.cons.injEq] at hsplit
      obtain ⟨rfl, rfl⟩ := hsplit
      cases S with
      | nil => exact Typed.refl _
      | cons z zs =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        exact typed_foldAnd s z zs
    | cons h' t' =>
      simp only
      rw [ht] at hsplit
      simp only [List.cons_append, List.cons.injEq] at hsplit
      obtain ⟨rfl, hrest⟩ := hsplit
      rw [← hrest, ← foldAnd_foldAnd]
      exact typed_foldAnd _ s S

theorem typed_rassocBody (b : Expr) : Typed b (rassocBody b) (rassocBodyM b) := by
  unfold rassocBody rassocBodyM
  cases shareIdx ((spineE b).1 :: (spineE b).2) with
  | none => exact Typed.refl b
  | some i => exact typed_rassocAt i b

theorem typed_condition (c : Condition) (f : Expr → Expr) (R : MTypedExpr → MTypedExpr)
    (h : Typed c.body (f c.body) R) :
    Typed c.toExpr ({ c with body := f c.body } : Condition).toExpr (condM c.kind R) := by
  obtain ⟨kind, body⟩ := c
  cases kind
  · exact h
  · exact h.not

public theorem toExpr_cons_cons (c d : Condition) (cs : Conditions) :
    Conditions.toExpr (c :: d :: cs) = .and c.toExpr (Conditions.toExpr (d :: cs)) := by
  obtain ⟨e, es, hR⟩ : ∃ e es, (d :: cs).reverse = e :: es := by
    cases h : (d :: cs).reverse with
    | nil => simp at h
    | cons e es => exact ⟨e, es, rfl⟩
  have h1 : (c :: d :: cs).reverse = e :: (es ++ [c]) := by
    rw [List.reverse_cons, hR]; rfl
  unfold Conditions.toExpr
  rw [h1, hR]
  simp [List.foldl_append]

public theorem toExpr_single (c : Condition) : Conditions.toExpr [c] = c.toExpr := by
  simp [Conditions.toExpr]

theorem typed_conditions (g : Condition → Condition) (R : Condition → MTypedExpr → MTypedExpr)
    (h : ∀ c, Typed c.toExpr (g c).toExpr (R c)) :
    ∀ cs : Conditions, Typed (Conditions.toExpr cs) (Conditions.toExpr (cs.map g)) (condsM (cs.map R))
  | [] => Typed.refl _
  | [c] => h c
  | c :: d :: cs => by
    simp only [List.map_cons]
    rw [toExpr_cons_cons, toExpr_cons_cons]
    exact (h c).and (by simpa using typed_conditions g R h (d :: cs))

theorem typed_policy (p q : Policy) (R : MTypedExpr → MTypedExpr)
    (hp : q.principalScope = p.principalScope) (ha : q.actionScope = p.actionScope)
    (hr : q.resourceScope = p.resourceScope)
    (h : Typed (Conditions.toExpr p.condition) (Conditions.toExpr q.condition) R) :
    Typed p.toExpr q.toExpr (policyM R) := by
  simp only [Policy.toExpr, hp, ha, hr]
  exact (Typed.refl _).and ((Typed.refl _).and ((Typed.refl _).and h))

theorem typed_rassocPolicy (p : Policy) :
    Typed p.toExpr (rassocPolicy p).toExpr (rassocPolicyM p) :=
  typed_policy p _ _ rfl rfl rfl
    (typed_conditions _ _ (fun c => typed_condition c rassocBody _ (typed_rassocBody c.body)) _)

theorem typed_splitPolicy (k : Nat) (p : Policy) :
    Typed p.toExpr (splitPolicy k p).toExpr (splitPolicyM k p) := by
  unfold splitPolicy splitPolicyM
  cases hc : p.condition with
  | nil => exact Typed.refl _
  | cons c cs =>
    have h := typed_condition c (rassocAt k) _ (typed_rassocAt k c.body)
    cases cs with
    | nil =>
      refine typed_policy p _ _ rfl rfl rfl ?_
      rw [hc]
      exact h
    | cons d cs =>
      refine typed_policy p _ _ rfl rfl rfl ?_
      rw [hc, toExpr_cons_cons, toExpr_cons_cons]
      exact h.and (Typed.refl _)

/-! ### The merged typing -/

theorem checkTyping_of_summ {p q : Policy} {env : TypeEnv} {t t' : ATree}
    (h : checkTyping p env t = .ok ()) (hs : t'.res.typeOf = t.res.typeOf) :
    checkTyping q env t' = .ok () := by
  unfold checkTyping checkRoot at h ⊢
  rcases ht : t.res with e | ⟨tx, c⟩ <;> rw [ht] at h hs
  · cases h
  · rcases ht' : t'.res with e' | ⟨tx', c'⟩ <;> rw [ht'] at hs
    · cases hs
    · simp only [ResultType.typeOf, Except.map, Except.ok.injEq, Prod.mk.injEq] at hs
      obtain ⟨h1, -⟩ := hs
      simp only at h ⊢
      rw [h1]
      by_cases hb : (tx.typeOf ⊑ .bool .anyBool) = true
      · simp [hb]
      · simp [hb] at h

theorem forM_zip_map {α β : Type} (f : α → β) (g : α × β → Except String Unit) :
    ∀ l : List α, (l.zip (l.map f)).forM g = l.forM fun a => g (a, f a)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.zip_cons_cons, List.forM, forM_zip_map f g l]

theorem forM_ok_of {α : Type} {g₁ g₂ : α → Except String Unit} :
    ∀ {l : List α}, l.forM g₁ = .ok () → (∀ a ∈ l, g₁ a = .ok () → g₂ a = .ok ()) →
      l.forM g₂ = .ok () ∧ ∀ a ∈ l, g₁ a = .ok ()
  | [], _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | a :: l, h, hg => by
    unfold List.forM at h ⊢
    simp only [bind, Except.bind] at h ⊢
    cases ha : g₁ a with
    | error e => rw [ha] at h; cases h
    | ok u =>
      rw [ha] at h
      cases u
      obtain ⟨h1, h2⟩ := forM_ok_of (l := l) h (fun b hb => hg b (.tail _ hb))
      rw [hg a (.head _) ha]
      refine ⟨h1, fun b hb => ?_⟩
      cases hb with
      | head => exact ha
      | tail _ hb => exact h2 b hb

/-- The typing `R m` is the merged typing of `q`, if `m` is that of `p` and `R` rewrites the
    typing of `p` into that of `q`. -/
public theorem mergedIn_typed {p q : Policy} {envs : List TypeEnv} {m : MTypedExpr} {R : MTypedExpr → MTypedExpr}
    (ht : Typed p.toExpr q.toExpr R) (hm : mergedIn p envs = .ok m) :
    mergedIn q envs = .ok (R m) := by
  rw [Cedarc.Proof.mergedIn_eq] at hm ⊢
  simp only [bind, Except.bind, forM_zip_map] at hm ⊢
  cases hf : envs.forM (fun env => checkTyping p env (atype env p.toExpr ∅)) with
  | error e => rw [hf] at hm; cases hm
  | ok u =>
    rw [hf] at hm
    cases u
    cases hm
    have hsum : ∀ env, (atype env q.toExpr ∅).res.typeOf = (atype env p.toExpr ∅).res.typeOf :=
      fun env => ht.summ env (some ∅)
    obtain ⟨hq, hall⟩ := forM_ok_of (g₂ := fun env => checkTyping q env (atype env q.toExpr ∅)) hf
      (fun env _ h => checkTyping_of_summ h (hsum env))
    rw [hq]
    simp only [Except.ok.injEq]
    have := ht.tree envs (fun _ => some ∅) (fun env henv => by
      have h := hall env henv
      unfold checkTyping checkRoot at h
      refine .inr ?_
      simp only [S, T]
      revert h
      rcases (atype env p.toExpr ∅).res with e | r
      · intro h; cases h
      · intro _; exact ⟨_, rfl⟩)
    exact this

/-- `normMergedShare` returns `rassocPolicy p` and its merged typing, if `m` is that of `p`. -/
public theorem normMergedShare_typed {envs : List TypeEnv} {p : Policy} {m : MTypedExpr}
    (hm : mergedIn p envs = .ok m) :
    (normMergedShare p m).1 = rassocPolicy p ∧
      mergedIn (normMergedShare p m).1 envs = .ok (normMergedShare p m).2 :=
  ⟨rfl, mergedIn_typed (typed_rassocPolicy p) hm⟩

/-- The typing `normMerged` returns is the merged typing of the policy it returns, if `m` is
    that of `p`. -/
public theorem normMerged_typed {envs : List TypeEnv} {p : Policy} {m : MTypedExpr}
    (hm : mergedIn p envs = .ok m) :
    mergedIn (normMerged p m).1 envs = .ok (normMerged p m).2 := by
  obtain ⟨-, h₀⟩ := normMergedShare_typed hm
  unfold normMerged
  generalize normMergedShare p m = s at h₀
  obtain ⟨q, m₀⟩ := s
  dsimp only at h₀ ⊢
  cases policyCut q m₀ with
  | none => exact h₀
  | some k => exact mergedIn_typed (typed_splitPolicy k q) h₀

end Cedarc.Proof
