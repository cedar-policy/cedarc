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
  CedarcSpec.Thm.MergedTyping.Agree — the merged-typing walk
  computes `typeOf`.

  `atype env x c` records at its root exactly what `typeOf` returns on `x` with
  `env`'s action substituted (`atype_ann`). The proof follows `atype`'s mutual
  structural recursion; each case unfolds one `typeOf` case and uses the
  combinator `typeOf` uses. The cases with a dead child (`&&`, `||`, `if`) use
  that the combinator does not consult that child's result.
-/
import CedarcSpec.Exec.MergedTyping
import CedarcSpec.Thm.MergedTyping.Slim
import CedarcSpec.Thm.MergedTyping.Subst
import CedarcSpec.Thm.MergedTyping.All
import CedarcSpec.Exec.Policy
import CedarxSpec.Exec.Load
import Cedar.Thm.Data.List

open Cedarx

namespace Cedarc.Proof.Merged
open Cedar.Spec Cedar.Validation
open Cedarc.Merged

/-! ### The walk -/

theorem res_of_ann {t : ATree} {r : ResultType} (h : t.ann = some r) : t.res = r := by
  simp [ATree.res, h]

theorem mapM_map {α β γ ε : Type} (f : α → β) (g : β → Except ε γ) :
    ∀ (xs : List α), (xs.map f).mapM g = xs.mapM (g ∘ f)
  | [] => rfl
  | x :: xs => by simp [List.mapM_cons, mapM_map f g xs]

mutual

/-- The root annotation of `atype env x c` is `typeOf` on `x` with `env`'s action
    substituted. -/
theorem atype_ann (env : TypeEnv) : ∀ (x : Expr) (c : Capabilities),
    (atype env x c).ann = some (typeOf (subst env x) c env)
  | .lit p, c => by
    rw [atype, subst_lit, typeOf]; rfl
  | .var .action, c => by
    rw [atype, subst_action, typeOf]; rfl
  | .var .principal, c => by
    rw [atype, subst_var env _ (by intro h; cases h), typeOf] <;> first | rfl | (intro h; cases h)
  | .var .resource, c => by
    rw [atype, subst_var env _ (by intro h; cases h), typeOf] <;> first | rfl | (intro h; cases h)
  | .var .context, c => by
    rw [atype, subst_var env _ (by intro h; cases h), typeOf] <;> first | rfl | (intro h; cases h)
  | .ite x₁ x₂ x₃, c => by
    rw [atype, subst_ite, typeOf]
    have h₁ := res_of_ann (atype_ann env x₁ c)
    simp only [h₁]
    cases hr : typeOf (subst env x₁) c env with
    | error e => rfl
    | ok r =>
      obtain ⟨ty₁, c₁⟩ := r
      simp only [ATree.ann, Except.bind_ok]
      congr 1
      cases hty : ty₁.typeOf with
      | bool b =>
        cases b <;>
          simp [typeOfIf, hty, res_of_ann (atype_ann env x₂ _), res_of_ann (atype_ann env x₃ _)]
      | _ => simp [typeOfIf, hty]
  | .and x₁ x₂, c => by
    rw [atype, subst_and, typeOf]
    have h₁ := res_of_ann (atype_ann env x₁ c)
    simp only [h₁]
    cases hr : typeOf (subst env x₁) c env with
    | error e => rfl
    | ok r =>
      obtain ⟨ty₁, c₁⟩ := r
      simp only [ATree.ann, Except.bind_ok]
      congr 1
      cases hty : ty₁.typeOf with
      | bool b =>
        cases b <;> simp [typeOfAnd, hty, res_of_ann (atype_ann env x₂ _)]
      | _ => simp [typeOfAnd, hty]
  | .or x₁ x₂, c => by
    rw [atype, subst_or, typeOf]
    have h₁ := res_of_ann (atype_ann env x₁ c)
    simp only [h₁]
    cases hr : typeOf (subst env x₁) c env with
    | error e => rfl
    | ok r =>
      obtain ⟨ty₁, c₁⟩ := r
      simp only [ATree.ann, Except.bind_ok]
      congr 1
      cases hty : ty₁.typeOf with
      | bool b =>
        cases b <;> simp [typeOfOr, hty, res_of_ann (atype_ann env x₂ _)]
      | _ => simp [typeOfOr, hty]
  | .unaryApp op x₁, c => by
    rw [atype, subst_unaryApp, typeOf]
    simp only [ATree.ann, res_of_ann (atype_ann env x₁ c)]
  | .binaryApp op x₁ x₂, c => by
    rw [atype, subst_binaryApp, typeOf]
    simp only [ATree.ann, res_of_ann (atype_ann env x₁ c), res_of_ann (atype_ann env x₂ c)]
  | .hasAttr x₁ a, c => by
    rw [atype, subst_hasAttr, typeOf]
    simp only [ATree.ann, res_of_ann (atype_ann env x₁ c)]
  | .extHasAttr x₁ a as, c => by
    rw [atype, subst_extHasAttr, typeOf]
    simp only [ATree.ann, res_of_ann (atype_ann env x₁ c)]
  | .getAttr x₁ a, c => by
    rw [atype, subst_getAttr, typeOf]
    simp only [ATree.ann, res_of_ann (atype_ann env x₁ c)]
  | .set xs, c => by
    rw [atype, subst_set, typeOf]
    simp only [ATree.ann, atypeList_res env xs c]
    rw [List.mapM₁_eq_mapM (fun x => justType (typeOf x c env)), mapM_map]
    rfl
  | .call xfn xs, c => by
    rw [atype, subst_call, typeOf]
    simp only [ATree.ann, atypeList_res env xs c]
    rw [List.mapM₁_eq_mapM (fun x => justType (typeOf x c env)), mapM_map]
    rfl
  | .record axs, c => by
    rw [atype, subst_record, typeOf]
    simp only [ATree.ann, atypeRec_res env axs c]
    rw [List.mapM₂_eq_mapM (fun (ax : Attr × Expr) =>
      Except.map (fun r => (ax.1, r.1)) (typeOf ax.2 c env)), mapM_map]
    rfl

theorem atypeList_res (env : TypeEnv) : ∀ (xs : List Expr) (c : Capabilities),
    (atypeList env xs c).mapM (fun t => justType t.res) =
      xs.mapM (fun x => justType (typeOf (subst env x) c env))
  | [], _ => rfl
  | x :: xs, c => by
    simp only [atypeList, List.mapM_cons, res_of_ann (atype_ann env x c), atypeList_res env xs c]

theorem atypeRec_res (env : TypeEnv) : ∀ (axs : List (Attr × Expr)) (c : Capabilities),
    (atypeRec env axs c).mapM (fun (a₁, t) => t.res.map fun (ty, _) => (a₁, ty)) =
      axs.mapM (fun (ax : Attr × Expr) => (typeOf (subst env ax.2) c env).map fun (ty, _) => (ax.1, ty))
  | [], _ => rfl
  | (a, x) :: axs, c => by
    simp only [atypeRec, List.mapM_cons, res_of_ann (atype_ann env x c), atypeRec_res env axs c]

end

end Cedarc.Proof.Merged
namespace Cedarc.Proof.Merged
open Cedar.Spec Cedar.Validation
open Cedarc.Merged Cedarx.Packed

/-! ### Merging and the policy-level check -/

theorem merge_anns : ∀ (x : Expr) (ts : List ATree), (merge x ts).anns = ts.map ATree.sann := by
  intro x ts
  cases x <;> rfl

/-- The slim annotation of the typing tree's root is that of `typeOf` with the action
    substituted. -/
theorem atype_sann (env : TypeEnv) (x : Expr) (c : Capabilities) :
    (atype env x c).sann = slimAnn (some (typeOf (subst env x) c env)) := by
  rw [ATree.sann, atype_ann]

/-- The slim annotation of environment `k`'s typing of a node is in the node's annotations. -/
theorem sann_mem_merge {x : Expr} {ts : List ATree} {t : ATree} {r : ResultType}
    (ht : t ∈ ts) (h : t.ann = some r) : slimAnn (some r) ∈ (merge x ts).anns := by
  rw [merge_anns]
  exact List.mem_map.2 ⟨t, ht, by rw [ATree.sann, h]⟩

/-- The typing tree's root result is `typeOf` with the action substituted. -/
theorem atype_res (env : TypeEnv) (x : Expr) (c : Capabilities) :
    (atype env x c).res = typeOf (subst env x) c env :=
  res_of_ann (atype_ann env x c)

/-- `typeIn`, the root of `atypeAll` on one environment, is the type `typeOf` gives. -/
theorem typeIn_eq (env : TypeEnv) (x : Expr) :
    typeIn env x = match typeOf (subst env x) ∅ env with
      | .ok (tx, _) => some tx.typeOf
      | .error _ => none := by
  have h := atypeAll_root [env] x ∅
  simp only [List.map_cons, List.map_nil] at h
  unfold typeIn
  rw [h, atype_ann]
  rcases typeOf (subst env x) ∅ env with _ | ⟨tx, c⟩ <;> rfl

/-- `checkTyping` on `p`'s typing tree in `env` succeeds iff `typecheckPolicy`
    does. -/
theorem checkTyping_ok_iff (p : Policy) (env : TypeEnv) :
    checkTyping p env (atype env p.toExpr ∅) = .ok () ↔ ∃ tx, typecheckPolicy p env = .ok tx := by
  unfold checkTyping checkRoot typecheckPolicy
  rw [atype_res]
  simp only [subst]
  cases typeOf (substituteAction env.reqty.action p.toExpr) ∅ env with
  | error e => simp
  | ok r =>
    obtain ⟨tx, c⟩ := r
    simp only
    split <;> simp

theorem forM_ok_mem {α ε : Type} {f : α → Except ε Unit} :
    ∀ {xs : List α}, xs.forM f = .ok () → ∀ x ∈ xs, f x = .ok ()
  | [], _, _, hx => by cases hx
  | y :: ys, h, x, hx => by
    unfold List.forM at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i u hy
      cases hx with
      | head => cases u; exact hy
      | tail _ hx => exact forM_ok_mem h x hx

theorem mem_zip_map {α β : Type} (f : α → β) :
    ∀ {xs : List α} {x : α}, x ∈ xs → (x, f x) ∈ xs.zip (xs.map f)
  | y :: ys, x, hx => by
    cases hx with
    | head => simp
    | tail _ hx => exact List.mem_cons_of_mem _ (mem_zip_map f hx)

/-- If `mergedIn` merges the typings of `p` over `envs`, then `p` typechecks in
    every environment of `envs`. -/
theorem mergedIn_typechecks {p : Policy} {envs : List TypeEnv} {m : MTypedExpr}
    (h : mergedIn p envs = .ok m) :
    ∀ env ∈ envs, ∃ tx, typecheckPolicy p env = .ok tx := by
  intro env henv
  rw [Cedarc.Proof.mergedIn_eq] at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i u hfor
    have hall := forM_ok_mem hfor _ (mem_zip_map (fun env => atype env p.toExpr ∅) henv)
    exact (checkTyping_ok_iff p env).mp hall

/-! ### Restricting a merged typing to some of the environments -/

theorem pick_nil_left {α : Type} (l : List α) : pick [] l = [] := by simp [pick]

theorem pick_nil_right {α : Type} (keep : List Bool) : pick keep ([] : List α) = [] := by
  simp [pick]

theorem pick_true {α : Type} (keep : List Bool) (a : α) (l : List α) :
    pick (true :: keep) (a :: l) = a :: pick keep l := by
  simp [pick]

theorem pick_false {α : Type} (keep : List Bool) (a : α) (l : List α) :
    pick (false :: keep) (a :: l) = pick keep l := by
  simp [pick]

/-- `pick` commutes with `map`. -/
theorem pick_map {α β : Type} (g : α → β) :
    ∀ (keep : List Bool) (l : List α), pick keep (l.map g) = (pick keep l).map g
  | [], l => by simp [pick_nil_left]
  | _ :: _, [] => by simp [pick_nil_right]
  | true :: keep, a :: l => by simp [pick_true, pick_map g keep l]
  | false :: keep, a :: l => by simp [pick_false, pick_map g keep l]

/-- Keeping the environments of `envs` that satisfy `k` is `pick` with the
    mask of `k`. -/
theorem pick_mask {α β : Type} (k : α → Bool) (f : α → β) :
    ∀ l : List α, pick (l.map k) (l.map f) = (l.filter k).map f
  | [] => by simp [pick_nil_left]
  | a :: l => by
    cases hk : k a
    · simp [hk, pick_false, pick_mask k f l]
    · simp [hk, pick_true, pick_mask k f l]

mutual
/-- Restricting the merged typing of `x` over `ts` is the merged typing of `x`
    over the trees at the kept positions: `restrict` does not run `typeOf`. -/
theorem restrict_merge (keep : List Bool) :
    ∀ (x : Expr) (ts : List ATree), restrict keep (merge x ts) = merge x (pick keep ts)
  | .lit _, ts | .var _, ts => by simp [merge, restrict, pick_map]
  | .ite a b c, ts => by
    simp [merge, restrict, pick_map, restrict_merge keep a, restrict_merge keep b,
      restrict_merge keep c]
  | .and a b, ts | .or a b, ts | .binaryApp _ a b, ts => by
    simp [merge, restrict, pick_map, restrict_merge keep a, restrict_merge keep b]
  | .unaryApp _ a, ts | .getAttr a _, ts | .hasAttr a _, ts | .extHasAttr a _ _, ts => by
    simp [merge, restrict, pick_map, restrict_merge keep a]
  | .set xs, ts | .call _ xs, ts => by
    simp [merge, restrict, pick_map, restrictList_merge keep xs ts 0]
  | .record axs, ts => by
    simp [merge, restrict, pick_map, restrictRec_merge keep axs ts 0]

theorem restrictList_merge (keep : List Bool) :
    ∀ (xs : List Expr) (ts : List ATree) (i : Nat),
      restrictList keep (mergeList xs ts i) = mergeList xs (pick keep ts) i
  | [], _, _ => by simp [mergeList, restrictList]
  | x :: xs, ts, i => by
    simp [mergeList, restrictList, pick_map, restrict_merge keep x, restrictList_merge keep xs ts (i + 1)]

theorem restrictRec_merge (keep : List Bool) :
    ∀ (axs : List (Attr × Expr)) (ts : List ATree) (i : Nat),
      restrictRec keep (mergeRec axs ts i) = mergeRec axs (pick keep ts) i
  | [], _, _ => by simp [mergeRec, restrictRec]
  | (a, x) :: axs, ts, i => by
    simp [mergeRec, restrictRec, pick_map, restrict_merge keep x, restrictRec_merge keep axs ts (i + 1)]
end

/-- The typing of `x` over the environments of `envs` that satisfy `k`, from
    the typing over all of `envs`. -/
theorem restrict_merge_filter (envs : List TypeEnv) (k : TypeEnv → Bool) (f : TypeEnv → ATree)
    (x : Expr) :
    restrict (envs.map k) (merge x (envs.map f)) = merge x ((envs.filter k).map f) := by
  rw [restrict_merge, pick_mask]

mutual
/-- `restrict` keeps the expression. -/
theorem untyped_restrict (keep : List Bool) : ∀ m : MTypedExpr, MTypedExpr.untyped (restrict keep m) = MTypedExpr.untyped m
  | .lit _ _ | .var _ _ => by simp [restrict, MTypedExpr.untyped]
  | .ite a b c _ => by
    simp [restrict, MTypedExpr.untyped, untyped_restrict keep a, untyped_restrict keep b, untyped_restrict keep c]
  | .and a b _ | .or a b _ | .binaryApp _ a b _ => by
    simp [restrict, MTypedExpr.untyped, untyped_restrict keep a, untyped_restrict keep b]
  | .unaryApp _ a _ | .getAttr a _ _ | .hasAttr a _ _ | .extHasAttr a _ _ _ => by
    simp [restrict, MTypedExpr.untyped, untyped_restrict keep a]
  | .set xs _ | .call _ xs _ => by simp [restrict, MTypedExpr.untyped, untypedList_restrict keep xs]
  | .record axs _ => by simp [restrict, MTypedExpr.untyped, untypedRec_restrict keep axs]

theorem untypedList_restrict (keep : List Bool) :
    ∀ xs : List MTypedExpr, MTypedExpr.untypedList (restrictList keep xs) = MTypedExpr.untypedList xs
  | [] => by simp [restrictList, MTypedExpr.untypedList]
  | x :: xs => by
    simp [restrictList, MTypedExpr.untypedList, untyped_restrict keep x, untypedList_restrict keep xs]

theorem untypedRec_restrict (keep : List Bool) :
    ∀ axs : List (Attr × MTypedExpr), MTypedExpr.untypedRec (restrictRec keep axs) = MTypedExpr.untypedRec axs
  | [] => by simp [restrictRec, MTypedExpr.untypedRec]
  | (a, x) :: axs => by
    simp [restrictRec, MTypedExpr.untypedRec, untyped_restrict keep x, untypedRec_restrict keep axs]
end

end Cedarc.Proof.Merged