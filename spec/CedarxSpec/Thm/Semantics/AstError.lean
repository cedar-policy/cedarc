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
  AstError — `evaluate` on an `Expr` never raises `Error.cstError`, which only the CST
  semantics of `Cedar.Frontend.Cst` raises (`evaluate_error_isAst`).
-/
module

public import Cedar.Spec.Evaluator
public import CedarxSpec.Exec.Bytecode
import Cedar.Thm.Data.List.Lemmas
import all Cedar.Data.Map
import all Cedar.Data.Set

namespace Cedarx

open Cedar.Spec Cedar.Data

private theorem findOrErr_err {α β} [BEq α] {m : Map α β} {k : α} {err e : Error}
    (h : m.findOrErr k err = .error e) : e = err := by
  unfold Map.findOrErr at h; split at h <;> cases h; rfl

private theorem mapOrErr_err {α β} [DecidableEq β] [LT β] [DecidableRel (α := β) (· < ·)]
    {f : α → Result β} {s : Set α} {err e : Error}
    (h : s.mapOrErr f err = .error e) : e = err := by
  unfold Set.mapOrErr at h; split at h <;> cases h; rfl

private theorem mapM_ast {α β} {f : α → Result β} {xs : List α} {e : Error}
    (hf : ∀ x ∈ xs, ∀ e, f x = .error e → isAstError e) (h : xs.mapM f = .error e) :
    isAstError e := by
  obtain ⟨x, hx, he⟩ := List.mapM_error_implies_exists_error h
  exact hf x hx e he

private theorem intOrErr_ast {o : Option Int64} {e : Error} (h : intOrErr o = .error e) :
    isAstError e := by
  unfold intOrErr at h; split at h <;> cases h; rfl

private theorem apply₁_ast {op : UnaryOp} {v : Value} {e : Error} (h : apply₁ op v = .error e) :
    isAstError e := by
  unfold apply₁ at h; split at h <;> first | (cases h <;> rfl) | exact intOrErr_ast h

private theorem entities_attrs_ast {es : Entities} {uid : EntityUID} {e : Error}
    (h : es.attrs uid = .error e) : isAstError e := by
  simp only [Entities.attrs, bind, Except.bind] at h
  split at h
  · rename_i hf; cases h; rw [findOrErr_err hf]; rfl
  · cases h

private theorem entities_tags_ast {es : Entities} {uid : EntityUID} {e : Error}
    (h : es.tags uid = .error e) : isAstError e := by
  simp only [Entities.tags, bind, Except.bind] at h
  split at h
  · rename_i hf; cases h; rw [findOrErr_err hf]; rfl
  · cases h

private theorem apply₂_ast {op : BinaryOp} {v₁ v₂ : Value} {es : Entities} {e : Error}
    (h : apply₂ op v₁ v₂ es = .error e) : isAstError e := by
  unfold apply₂ at h
  split at h
  all_goals first
    | (cases h <;> rfl)
    | exact intOrErr_ast h
    | skip
  · -- inₛ
    simp only [inₛ, bind, Except.bind] at h
    split at h
    · rename_i hf; cases h; rw [mapOrErr_err hf]; rfl
    · cases h
  · -- getTag
    unfold getTag at h
    cases ht : es.tags _ with
    | error e' => rw [ht] at h; cases h; exact entities_tags_ast ht
    | ok m =>
      rw [ht] at h
      simp only [bind, Except.bind] at h
      rw [findOrErr_err h]; rfl

private theorem attrsOf_ast {v : Value} {lookup : EntityUID → Result (Map Attr Value)} {e : Error}
    (hl : ∀ uid e, lookup uid = .error e → isAstError e) (h : attrsOf v lookup = .error e) :
    isAstError e := by
  unfold attrsOf at h; split at h
  · cases h
  · exact hl _ _ h
  · cases h; rfl

private theorem hasAttr_ast {v : Value} {a : Attr} {es : Entities} {e : Error}
    (h : hasAttr v a es = .error e) : isAstError e := by
  unfold hasAttr at h
  cases hr : attrsOf v (fun uid => .ok (es.attrsOrEmpty uid)) with
  | error e' =>
    rw [hr] at h; cases h
    exact attrsOf_ast (fun _ _ h => by cases h) hr
  | ok r => rw [hr] at h; cases h

private theorem getAttr_ast {v : Value} {a : Attr} {es : Entities} {e : Error}
    (h : getAttr v a es = .error e) : isAstError e := by
  unfold getAttr at h
  cases hr : attrsOf v es.attrs with
  | error e' =>
    rw [hr] at h; cases h
    exact attrsOf_ast (fun _ _ h => entities_attrs_ast h) hr
  | ok r =>
    rw [hr] at h
    simp only [bind, Except.bind] at h
    rw [findOrErr_err h]; rfl

private theorem hasAttrs_loop_ast {v : Value} {as : List Attr} {es : Entities} {e : Error}
    (h : hasAttrs.loop v as es = .error e) : isAstError e := by
  induction as generalizing v with
  | nil => simp [hasAttrs.loop] at h
  | cons a as ih =>
    unfold hasAttrs.loop at h
    split at h
    · split at h
      · exact ih h
      · cases h
    · cases h; rfl

private theorem res_ast {α} [Coe α Ext] {o : Option α} {e : Error} (h : res o = .error e) :
    isAstError e := by
  unfold res at h; split at h <;> cases h; rfl

private theorem call_ast {f : ExtFun} {vs : List Value} {e : Error} (h : call f vs = .error e) :
    isAstError e := by
  unfold call at h
  split at h
  all_goals first
    | (cases h <;> rfl)
    | exact res_ast h
    | skip
  -- isInRange
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (cases h <;> rfl)
    | skip
  rename_i hr
  cases h
  refine mapM_ast ?_ hr
  intro x _ e hx
  split at hx <;> (cases hx; try rfl)

private theorem as_bool_ast {r : Result Value} {e : Error}
    (hr : ∀ e, r = .error e → isAstError e) (h : r.as Bool = .error e) : isAstError e := by
  cases r with
  | error e' => cases h; exact hr _ rfl
  | ok v =>
    simp only [Result.as, Coe.coe, Value.asBool] at h
    split at h <;> (cases h; try rfl)

/-- Every error `evaluate` raises is one of the six of the AST semantics. -/
public theorem evaluate_error_isAst (x : Expr) (req : Request) (es : Entities) (e : Error)
    (h : evaluate x req es = .error e) : isAstError e := by
  match x with
  | .lit _ => simp [evaluate] at h
  | .var v => cases v <;> simp [evaluate] at h
  | .ite x₁ x₂ x₃ =>
    simp only [evaluate, bind, Except.bind] at h
    split at h
    · cases h; exact as_bool_ast (evaluate_error_isAst x₁ req es) (by assumption)
    · split at h
      · exact evaluate_error_isAst x₂ req es e h
      · exact evaluate_error_isAst x₃ req es e h
  | .and x₁ x₂ =>
    simp only [evaluate, bind, Except.bind] at h
    split at h
    · cases h; exact as_bool_ast (evaluate_error_isAst x₁ req es) (by assumption)
    · split at h
      · cases h
      · split at h
        · cases h; exact as_bool_ast (evaluate_error_isAst x₂ req es) (by assumption)
        · cases h
  | .or x₁ x₂ =>
    simp only [evaluate, bind, Except.bind] at h
    split at h
    · cases h; exact as_bool_ast (evaluate_error_isAst x₁ req es) (by assumption)
    · split at h
      · cases h
      · split at h
        · cases h; exact as_bool_ast (evaluate_error_isAst x₂ req es) (by assumption)
        · cases h
  | .unaryApp op x₁ =>
    simp only [evaluate, bind, Except.bind] at h
    split at h
    · cases h; exact evaluate_error_isAst x₁ req es _ (by assumption)
    · exact apply₁_ast h
  | .binaryApp op x₁ x₂ =>
    simp only [evaluate, bind, Except.bind] at h
    split at h
    · cases h; exact evaluate_error_isAst x₁ req es _ (by assumption)
    · split at h
      · cases h; exact evaluate_error_isAst x₂ req es _ (by assumption)
      · exact apply₂_ast h
  | .hasAttr x₁ a =>
    simp only [evaluate, bind, Except.bind] at h
    split at h
    · cases h; exact evaluate_error_isAst x₁ req es _ (by assumption)
    · exact hasAttr_ast h
  | .extHasAttr x₁ a l =>
    simp only [evaluate, bind, Except.bind] at h
    split at h
    · cases h; exact evaluate_error_isAst x₁ req es _ (by assumption)
    · exact hasAttrs_loop_ast h
  | .getAttr x₁ a =>
    simp only [evaluate, bind, Except.bind] at h
    split at h
    · cases h; exact evaluate_error_isAst x₁ req es _ (by assumption)
    · exact getAttr_ast h
  | .set xs =>
    simp only [evaluate, bind, Except.bind] at h
    split at h
    · rename_i hm; cases h
      rw [List.mapM₁_eq_mapM (evaluate · req es)] at hm
      obtain ⟨x₁, hx, he⟩ := List.mapM_error_implies_exists_error hm
      have : sizeOf x₁ < 1 + sizeOf xs := by have := List.sizeOf_lt_of_mem hx; omega
      exact evaluate_error_isAst x₁ req es _ he
    · cases h
  | .record axs =>
    simp only [evaluate, bind, Except.bind] at h
    split at h
    · rename_i hm; cases h
      rw [List.mapM₂_eq_mapM (fun ax : Attr × Expr => bindAttr ax.1 (evaluate ax.2 req es))] at hm
      obtain ⟨ax, hx, he⟩ := List.mapM_error_implies_exists_error hm
      simp only [bindAttr, bind, Except.bind] at he
      split at he
      · cases he
        have : sizeOf ax.2 < 1 + sizeOf axs := by
          have h1 := List.sizeOf_lt_of_mem hx
          have h2 : sizeOf ax.2 < sizeOf ax := by cases ax; simp; omega
          omega
        exact evaluate_error_isAst ax.2 req es _ (by assumption)
      · cases he
    · cases h
  | .call xfn xs =>
    simp only [evaluate, bind, Except.bind] at h
    split at h
    · rename_i hm; cases h
      rw [List.mapM₁_eq_mapM (evaluate · req es)] at hm
      obtain ⟨x₁, hx, he⟩ := List.mapM_error_implies_exists_error hm
      have : sizeOf x₁ < 1 + sizeOf xs := by have := List.sizeOf_lt_of_mem hx; omega
      exact evaluate_error_isAst x₁ req es _ he
    · exact call_ast h
termination_by sizeOf x
decreasing_by all_goals (simp_wf; try omega)

end Cedarx
