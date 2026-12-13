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

import KernelProofs.Eq
import Cedar.Thm.Data.List.Lemmas

/-!
# `Policy.toExpr`, `substituteAction`, `Merged.subst` and the kid accessors

`policy_to_expr_rel`: the kernel's `policy_to_expr` is `Policy.toExpr`
(`Cedar/Spec/Policy.lean:126`); `conditions_to_expr` folds from the last condition to the
first, as `Conditions.toExpr` folds over `cs.reverse`. `substitute_action_rel`: the kernel's
`substitute_action` is `substituteAction` (`Cedar/Validation/Validator.lean:193`), `mapOnVars`
with `f` written out (`substF`). `subst_rel` is `Merged.subst`, and `elems_e_rel`,
`fields_e_rel`, `head_e_rel`, `head_re_rel` are `elemsE`, `fieldsE`, `headE`, `headRE`
(`spec/CedarcSpec/Exec/MergedTyping.lean:350-368`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open cedarc_kernel.clone cedarc_kernel.policy cedarc_kernel.subst cedarc_kernel.walk

namespace KernelProofs

/-- A loop that pushes, for each index `j` of `xs`, an element related to `l[j]`. -/
theorem rel_loop {α β γ : Type} (xs : alloc.vec.Vec α) (l : List γ) (hl : xs.val.length = l.length)
    (R : β → γ → Prop) (L : alloc.vec.Vec β → Usize → Aeneas.Std.Result (alloc.vec.Vec β))
    (step : ∀ out i r, L out i = ok r →
      (∃ hi : i.val < xs.val.length, ∃ y out1 i1, R y (l[i.val]'(by omega)) ∧
          out1.val = out.val ++ [y] ∧ i1.val = i.val + 1 ∧ L out1 i1 = ok r) ∨
      (xs.val.length ≤ i.val ∧ r = out)) :
    ∀ r, L (alloc.vec.Vec.new β) 0#usize = ok r → List.Forall₂ R r.val l := by
  intro r h
  obtain ⟨ys, hr, hf⟩ := map_loop xs.val.length (fun j y => ∃ hj : j < l.length, R y l[j]) L (by
    intro out i r h
    rcases step out i r h with ⟨hi, y, out1, i1, hR, ho, hi1, h1⟩ | hs
    · exact Or.inl ⟨hi, y, out1, i1, ⟨by omega, hR⟩, ho, hi1, h1⟩
    · exact Or.inr hs) _ _ r h
  have h0 : (0#usize).val = 0 := rfl
  rw [h0, hl] at hf
  simp only [alloc.vec.Vec.new] at hr
  rw [hr]
  exact map_loop_forall₂ (by simpa using hf) (fun j hj y hq => by obtain ⟨_, h⟩ := hq; exact h)

theorem clone_exprs_ok (xs : alloc.vec.Vec cedarc_kernel.types.Expr) (r) (h : clone_exprs xs = ok r) :
    r = xs := by
  have h' : clone_expr (.Set xs) = ok (.Set r) := by
    rw [clone_expr.eq_def]; dsimp only; rw [h]; simp
  have := clone_expr_ok _ _ h'
  simpa using this

theorem clone_attr_exprs_ok (xs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr)) (r)
    (h : clone_attr_exprs xs = ok r) : r = xs := by
  have h' : clone_expr (.Record xs) = ok (.Record r) := by
    rw [clone_expr.eq_def]; dsimp only; rw [h]; simp
  have := clone_expr_ok _ _ h'
  simpa using this

/-! ## `Policy.toExpr` -/

theorem var_eq_entity_uid_rel {v : cedarc_kernel.types.Var} {uid : cedarc_kernel.types.Uid} {u : EntityUID}
    (hu : RUid uid u) {e} (h : var_eq_entity_uid v uid = ok e) : RExpr e ((absVar v).eqEntityUID u) := by
  unfold var_eq_entity_uid at h
  try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
  obtain ⟨v1, hv, h1⟩ := bind_eq_ok h
  obtain ⟨u1, hu1, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq] at h2; subst h2
  rw [clone_var_ok _ _ hv, clone_uid_ok _ _ hu1]
  simp [RExpr, RPrim, Var.eqEntityUID, absBinOp, hu]

theorem var_in_entity_uid_rel {v : cedarc_kernel.types.Var} {uid : cedarc_kernel.types.Uid} {u : EntityUID}
    (hu : RUid uid u) {e} (h : var_in_entity_uid v uid = ok e) : RExpr e ((absVar v).inEntityUID u) := by
  unfold var_in_entity_uid at h
  try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
  obtain ⟨v1, hv, h1⟩ := bind_eq_ok h
  obtain ⟨u1, hu1, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq] at h2; subst h2
  rw [clone_var_ok _ _ hv, clone_uid_ok _ _ hu1]
  simp [RExpr, RPrim, Var.inEntityUID, absBinOp, hu]

theorem var_is_entity_type_rel {v : cedarc_kernel.types.Var} {n : cedarc_kernel.types.Name} {n' : Name}
    (hn : RName n n') {e} (h : var_is_entity_type v n = ok e) : RExpr e ((absVar v).isEntityType n') := by
  unfold var_is_entity_type at h
  try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
  obtain ⟨n1, hn1, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq] at h2; subst h2
  rw [clone_var_ok _ _ hv, clone_name_ok _ _ hn1]
  simp [RExpr, RUnaryOp, Var.isEntityType, hn]

theorem scope_to_expr_rel {s : cedarc_kernel.types.Scope} {s' : Scope} (hs : RScope s s')
    (v : cedarc_kernel.types.Var) {e} (h : scope_to_expr s v = ok e) : RExpr e (s'.toExpr (absVar v)) := by
  unfold scope_to_expr at h
  cases s <;> cases s' <;> simp only [RScope] at hs
  · simp only [Result.ok.injEq] at h; subst h; simp [RExpr, RPrim, Scope.toExpr]
  · simpa [Scope.toExpr] using var_eq_entity_uid_rel hs h
  · simpa [Scope.toExpr] using var_in_entity_uid_rel hs h
  · simpa [Scope.toExpr] using var_is_entity_type_rel hs h
  · try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
    obtain ⟨e1, he1, h1⟩ := bind_eq_ok h
    obtain ⟨e2, he2, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    exact ⟨var_is_entity_type_rel hs.1 he1, var_in_entity_uid_rel hs.2 he2⟩

theorem uid_lits_rel {es : alloc.vec.Vec cedarc_kernel.types.Uid} {us : List EntityUID}
    (hes : List.Forall₂ RUid es.val us) {r} (h : uid_lits es = ok r) :
    RExprs r.val (us.map fun e => .lit (.entityUID e)) := by
  rw [RExprs_iff]
  refine rel_loop es (us.map fun e => Expr.lit (.entityUID e)) (by simp [hes.length_eq]) RExpr (uid_lits_loop es) ?_ r h
  intro out i r h
  rw [uid_lits_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨u, hu, h1⟩ := bind_eq_ok h
    obtain ⟨u1, hu1, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
    obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
    obtain ⟨_, rfl⟩ := index_eq_ok hu
    rw [clone_uid_ok _ _ hu1] at ho
    refine Or.inl ⟨hi, _, out1, i1, ?_, push_eq_ok ho, add1_eq_ok hi1, h4⟩
    have := hes.get hi (by rw [← hes.length_eq]; exact hi)
    simpa [RExpr, RPrim] using this
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem action_scope_to_expr_rel {s : cedarc_kernel.types.ActionScope} {s' : ActionScope}
    (hs : RActionScope s s') {e} (h : action_scope_to_expr s = ok e) : RExpr e s'.toExpr := by
  unfold action_scope_to_expr at h
  cases s <;> cases s' <;> simp only [RActionScope] at hs
  · simpa [ActionScope.toExpr, absVar] using scope_to_expr_rel hs _ h
  · try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    simp only [ActionScope.toExpr, RExpr, absBinOp, absVar, true_and]
    exact uid_lits_rel hs hv

theorem condition_to_expr_rel {c : cedarc_kernel.types.Condition} {c' : Condition} (hc : RCondition c c')
    {e} (h : condition_to_expr c = ok e) : RExpr e c'.toExpr := by
  obtain ⟨hk, hb⟩ := hc
  unfold condition_to_expr at h
  unfold Condition.toExpr
  cases hck : c.kind <;> rw [hck] at h hk <;> simp only [absKind] at hk <;> rw [← hk]
  · rw [clone_expr_ok _ _ h]; exact hb
  · try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
    obtain ⟨e1, he1, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    rw [clone_expr_ok _ _ he1]; exact ⟨trivial, hb⟩

/-- The step of `Conditions.toExpr`'s fold. -/
def condF (expr : Expr) (c : Condition) : Expr := .and c.toExpr expr

theorem take_succ_reverse {α} (l : List α) (k : Nat) (hk : k < l.length) :
    (l.take (k + 1)).reverse = l[k] :: (l.take k).reverse := by
  rw [List.take_succ_eq_append_getElem hk, List.reverse_append]; rfl

theorem conditions_to_expr_loop_rel {cs : alloc.vec.Vec cedarc_kernel.types.Condition} {cs' : List Condition}
    (hcs : List.Forall₂ RCondition cs.val cs') :
    ∀ (acc : cedarc_kernel.types.Expr) (A : Expr) (i : Usize) r,
      conditions_to_expr_loop cs acc i = ok r → i.val ≤ cs.val.length → RExpr acc A →
      RExpr r ((cs'.take i.val).reverse.foldl condF A) := by
  intro acc A i r h hi hA
  induction hm : i.val generalizing acc A i with
  | zero =>
    rw [conditions_to_expr_loop.eq_1] at h
    split at h
    · rename_i hi0; rw [gt_iff_lt, UScalar.lt_equiv] at hi0; simp at hi0; omega
    · simp only [Result.ok.injEq] at h; subst h; simpa using hA
  | succ m ih =>
    rw [conditions_to_expr_loop.eq_1] at h
    split at h
    · try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
      obtain ⟨i1, hi1, h1⟩ := bind_eq_ok h
      have hi1' : i.val = i1.val + 1 := by
        have := UScalar.sub_equiv (x := i) (y := 1#usize); rw [hi1] at this; simpa using this.2.1
      obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
      obtain ⟨e, he, h3⟩ := bind_eq_ok h2
      try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h3
      obtain ⟨hlt, rfl⟩ := index_eq_ok hc
      have hlt' : i1.val < cs'.length := by rw [← hcs.length_eq]; exact hlt
      have hR := hcs.get hlt hlt'
      have := ih _ (condF A cs'[i1.val]) i1 h3 (by omega)
        ⟨condition_to_expr_rel (by simpa using hR) he, hA⟩ (by omega)
      obtain rfl : m = i1.val := by omega
      rw [take_succ_reverse _ _ hlt', List.foldl_cons]
      exact this
    · rename_i hi0; rw [gt_iff_lt, UScalar.lt_equiv] at hi0; simp at hi0; omega

theorem conditions_to_expr_rel {cs : alloc.vec.Vec cedarc_kernel.types.Condition} {cs' : List Condition}
    (hcs : List.Forall₂ RCondition cs.val cs') {e} (h : conditions_to_expr cs = ok e) :
    RExpr e (Conditions.toExpr cs') := by
  have hlen := hcs.length_eq
  unfold conditions_to_expr at h
  unfold Conditions.toExpr
  dsimp only at h
  split at h
  · rename_i h0
    have : cs.val.length = 0 := by
      have := congrArg UScalar.val h0; simpa [alloc.vec.Vec.len] using this
    have : cs' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp only [Result.ok.injEq] at h; subst h; simp [RExpr, RPrim]
  · rename_i h0
    have hn : cs.val.length ≠ 0 := by
      intro hc; apply h0; apply UScalar.eq_of_val_eq; simpa [alloc.vec.Vec.len] using hc
    obtain ⟨i2, hi2, h1⟩ := bind_eq_ok h
    have hi2' : i2.val = cs.val.length - 1 := by
      have := UScalar.sub_equiv (x := alloc.vec.Vec.len cs) (y := 1#usize); rw [hi2] at this
      simp [alloc.vec.Vec.len] at this; omega
    obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
    obtain ⟨acc, ha, h3⟩ := bind_eq_ok h2
    obtain ⟨i4, hi4, h4⟩ := bind_eq_ok h3
    have hi4' : i4.val = cs.val.length - 1 := by
      have := UScalar.sub_equiv (x := alloc.vec.Vec.len cs) (y := 1#usize); rw [hi4] at this
      simp [alloc.vec.Vec.len] at this; omega
    obtain ⟨hlt, rfl⟩ := index_eq_ok hc
    have hlt' : i2.val < cs'.length := by omega
    have hR := hcs.get hlt hlt'
    have hrev : cs'.reverse = cs'[i2.val] :: (cs'.take i2.val).reverse := by
      rw [← take_succ_reverse _ _ hlt', show i2.val + 1 = cs'.length by omega, List.take_length]
    rw [hrev]
    have := conditions_to_expr_loop_rel hcs acc _ i4 e h4 (by omega)
      (condition_to_expr_rel (by simpa using hR) ha)
    rw [hi4', ← hi2'] at this
    exact this

theorem principalScope_toExpr (ps : PrincipalScope) : ps.toExpr = ps.scope.toExpr .principal := by
  cases ps; rfl

theorem resourceScope_toExpr (rs : ResourceScope) : rs.toExpr = rs.scope.toExpr .resource := by
  cases rs; rfl

theorem policy_to_expr_rel {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p') {e}
    (h : policy_to_expr p = ok e) : RExpr e p'.toExpr := by
  obtain ⟨_, _, hps, has, hrs, hcs⟩ := hp
  unfold policy_to_expr at h
  try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
  obtain ⟨e0, he0, h1⟩ := bind_eq_ok h
  obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
  obtain ⟨e2, he2, h3⟩ := bind_eq_ok h2
  obtain ⟨e3, he3, h4⟩ := bind_eq_ok h3
  simp only [Result.ok.injEq] at h4; subst h4
  simp only [Policy.toExpr, principalScope_toExpr, resourceScope_toExpr, RExpr]
  exact ⟨by simpa [absVar] using scope_to_expr_rel hps _ he0, action_scope_to_expr_rel has he1,
    by simpa [absVar] using scope_to_expr_rel hrs _ he2, conditions_to_expr_rel hcs he3⟩

/-! ## `substituteAction` -/

/-- The `f` of `substituteAction uid` (`Validator.lean:194-197`). -/
def substF (u : EntityUID) (var : Var) : Expr :=
  match var with
  | .action => .lit (.entityUID u)
  | _ => .var var

theorem substituteAction_eq (u : EntityUID) (x : Expr) : substituteAction u x = mapOnVars (substF u) x := by
  unfold substituteAction; rfl

theorem subst_var_rel {uid : cedarc_kernel.types.Uid} {u : EntityUID} (hu : RUid uid u)
    (v : cedarc_kernel.types.Var) {e} (h : subst_var uid v = ok e) : RExpr e (substF u (absVar v)) := by
  unfold subst_var at h
  cases v <;> (obtain ⟨w, hw, h1⟩ := bind_eq_ok h; simp only [Result.ok.injEq] at h1; subst h1)
  · rw [clone_var_ok _ _ hw]; simp [RExpr, substF, absVar]
  · rw [clone_uid_ok _ _ hw]; simp [RExpr, RPrim, substF, absVar, hu]
  · rw [clone_var_ok _ _ hw]; simp [RExpr, substF, absVar]
  · rw [clone_var_ok _ _ hw]; simp [RExpr, substF, absVar]

theorem substitute_action_list_rel {uid : cedarc_kernel.types.Uid} {u : EntityUID} (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' →
      ∀ r, substitute_action uid x = ok r → RExpr r (mapOnVars (substF u) x'))
    (xs : alloc.vec.Vec cedarc_kernel.types.Expr) (hn : evsz xs < n) {xs' : List Expr}
    (hx : RExprs xs.val xs') (r) (h : substitute_action_list uid xs = ok r) :
    RExprs r.val (xs'.map (mapOnVars (substF u))) := by
  rw [RExprs_iff] at hx ⊢
  rw [substitute_action_list.eq_1] at h
  refine rel_loop xs (xs'.map (mapOnVars (substF u))) (by simp [hx.length_eq]) RExpr (substitute_action_list_loop uid xs) ?_ r h
  intro out i r h
  rw [substitute_action_list_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨e, he, h1⟩ := bind_eq_ok h
    obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
    obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
    obtain ⟨_, rfl⟩ := index_eq_ok he
    refine Or.inl ⟨hi, e1, out1, i1, ?_, push_eq_ok ho, add1_eq_ok hi1, h4⟩
    have hlt' : i.val < xs'.length := by rw [← hx.length_eq]; exact hi
    simp only [List.getElem_map]
    exact ih xs.val[i.val] (by have := evsz_get xs i.val hi; omega)
      (by simpa using hx.get hi hlt') _ he1
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩
theorem substitute_action_rec_rel {uid : cedarc_kernel.types.Uid} {u : EntityUID} (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' →
      ∀ r, substitute_action uid x = ok r → RExpr r (mapOnVars (substF u) x'))
    (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr)) (hn : avsz axs < n)
    {axs' : List (Attr × Expr)} (hx : RAttrExprs axs.val axs') (r) (h : substitute_action_rec uid axs = ok r) :
    RAttrExprs r.val (axs'.map fun (a, x) => (a, mapOnVars (substF u) x)) := by
  rw [RAttrExprs_iff] at hx ⊢
  rw [substitute_action_rec.eq_1] at h
  refine rel_loop axs (axs'.map fun (a, x) => (a, mapOnVars (substF u) x)) (by simp [hx.length_eq]) RAttrExpr (substitute_action_rec_loop uid axs) ?_ r h
  intro out i r h
  rw [substitute_action_rec_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨p, hp, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hp
    obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
    obtain ⟨e1, he1, h3⟩ := bind_eq_ok h2
    obtain ⟨out1, ho, h4⟩ := bind_eq_ok h3
    obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
    refine Or.inl ⟨hi, _, out1, i1, ?_, push_eq_ok ho, add1_eq_ok hi1, h5⟩
    have hlt' : i.val < axs'.length := by rw [← hx.length_eq]; exact hi
    have hR := hx.get hi hlt'
    simp only [List.getElem_map]
    rw [clone_bytes_ok _ _ hv1]
    simp only [List.get_eq_getElem] at hR
    exact ⟨hR.1, ih axs.val[i.val].2 (by have := avsz_get axs i.val hi; omega)
      hR.2 _ he1⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem substitute_action_rel_n {uid : cedarc_kernel.types.Uid} {u : EntityUID} (hu : RUid uid u) :
    ∀ (n : Nat) (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' →
      ∀ r, substitute_action uid x = ok r → RExpr r (mapOnVars (substF u) x')
  | 0, _, h, _, _, _, _ => by omega
  | n + 1, x, hn, x', hx, r, h => by
    rw [substitute_action.eq_def] at h
    cases x <;> cases x' <;> simp only [RExpr] at hx <;> simp only [esz] at hn
    case Lit.lit p p' =>
      obtain ⟨p1, hp, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1
      rw [clone_prim_ok _ _ hp]; simpa [mapOnVars, RExpr] using hx
    case Var.var v v' =>
      rw [mapOnVars, ← hx]; exact subst_var_rel hu v h
    case Ite.ite a b c a' b' c' =>
      try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
      obtain ⟨e2, he2, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      simp only [mapOnVars, RExpr]
      exact ⟨substitute_action_rel_n hu n a (by omega) hx.1 _ he,
        substitute_action_rel_n hu n b (by omega) hx.2.1 _ he1,
        substitute_action_rel_n hu n c (by omega) hx.2.2 _ he2⟩
    case And.and a b a' b' =>
      try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      simp only [mapOnVars, RExpr]
      exact ⟨substitute_action_rel_n hu n a (by omega) hx.1 _ he,
        substitute_action_rel_n hu n b (by omega) hx.2 _ he1⟩
    case Or.or a b a' b' =>
      try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      simp only [mapOnVars, RExpr]
      exact ⟨substitute_action_rel_n hu n a (by omega) hx.1 _ he,
        substitute_action_rel_n hu n b (by omega) hx.2 _ he1⟩
    case UnaryApp.unaryApp o a o' a' =>
      try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
      obtain ⟨o1, ho, h1⟩ := bind_eq_ok h
      obtain ⟨e, he, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_unary_op_ok _ _ ho]
      simp only [mapOnVars, RExpr]
      exact ⟨hx.1, substitute_action_rel_n hu n a (by omega) hx.2 _ he⟩
    case BinaryApp.binaryApp o a b o' a' b' =>
      try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
      obtain ⟨o1, ho, h1⟩ := bind_eq_ok h
      obtain ⟨e, he, h2⟩ := bind_eq_ok h1
      obtain ⟨e1, he1, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      rw [clone_binary_op_ok _ _ ho]
      simp only [mapOnVars, RExpr]
      exact ⟨hx.1, substitute_action_rel_n hu n a (by omega) hx.2.1 _ he,
        substitute_action_rel_n hu n b (by omega) hx.2.2 _ he1⟩
    case GetAttr.getAttr a s a' s' =>
      try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_bytes_ok _ _ hv]
      simp only [mapOnVars, RExpr]
      exact ⟨substitute_action_rel_n hu n a (by omega) hx.1 _ he, hx.2⟩
    case HasAttr.hasAttr a s a' s' =>
      try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_bytes_ok _ _ hv]
      simp only [mapOnVars, RExpr]
      exact ⟨substitute_action_rel_n hu n a (by omega) hx.1 _ he, hx.2⟩
    case ExtHasAttr.extHasAttr a s l a' s' l' =>
      try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      rw [clone_bytes_ok _ _ hv, clone_path_ok _ _ hv1]
      simp only [mapOnVars, RExpr]
      exact ⟨substitute_action_rel_n hu n a (by omega) hx.1 _ he, hx.2.1, hx.2.2⟩
    case Set.set xs xs' =>
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1
      simp only [mapOnVars, List.map₁_eq_map (mapOnVars (substF u)), RExpr]
      exact substitute_action_list_rel n (substitute_action_rel_n hu n) xs (by omega) hx v hv
    case Record.record axs axs' =>
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1
      simp only [mapOnVars, List.map₂_eq_map_snd (mapOnVars (substF u)), RExpr]
      exact substitute_action_rec_rel n (substitute_action_rel_n hu n) axs (by omega) hx v hv
    case Call.call f xs f' xs' =>
      obtain ⟨f1, hf, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_ext_fun_ok _ _ hf]
      simp only [mapOnVars, List.map₁_eq_map (mapOnVars (substF u)), RExpr]
      exact ⟨hx.1, substitute_action_list_rel n (substitute_action_rel_n hu n) xs (by omega) hx.2 v hv⟩

theorem substitute_action_rel {uid : cedarc_kernel.types.Uid} {u : EntityUID} (hu : RUid uid u)
    {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {r} (h : substitute_action uid x = ok r) :
    RExpr r (substituteAction u x') := by
  rw [substituteAction_eq]
  exact substitute_action_rel_n hu (esz x + 1) x (by omega) hx r h

theorem subst_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env')
    {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {r} (h : subst env x = ok r) :
    RExpr r (Cedarc.Merged.subst env' x') := by
  unfold subst at h
  simp only [deref_bind] at h
  exact substitute_action_rel he.2.2.2.1 hx h

/-! ## The kid accessors -/

theorem elems_e_rel {y : cedarc_kernel.types.Expr} {y' : Expr} (hy : RExpr y y') {r}
    (h : elems_e y = ok r) : RExprs r.val (Cedarc.Merged.elemsE y') := by
  unfold elems_e at h
  cases y <;> cases y' <;> simp only [RExpr] at hy <;>
    first
    | (simp only [Result.ok.injEq] at h; subst h; simp [Cedarc.Merged.elemsE, RExprs, alloc.vec.Vec.new])
    | (rw [clone_exprs_ok _ _ h]; simp only [Cedarc.Merged.elemsE]; first | exact hy | exact hy.2)

theorem fields_e_rel {y : cedarc_kernel.types.Expr} {y' : Expr} (hy : RExpr y y') {r}
    (h : fields_e y = ok r) : RAttrExprs r.val (Cedarc.Merged.fieldsE y') := by
  unfold fields_e at h
  cases y <;> cases y' <;> simp only [RExpr] at hy <;>
    first
    | (simp only [Result.ok.injEq] at h; subst h; simp [Cedarc.Merged.fieldsE, RAttrExprs, alloc.vec.Vec.new])
    | (rw [clone_attr_exprs_ok _ _ h]; simp only [Cedarc.Merged.fieldsE]; exact hy)

theorem head_e_rel {xs : alloc.vec.Vec cedarc_kernel.types.Expr} {l : List Expr} (hl : RExprs xs.val l) {r}
    (h : head_e xs = ok r) : RExpr r (Cedarc.Merged.headE l) := by
  rw [RExprs_iff] at hl
  unfold head_e at h
  dsimp only at h
  split at h
  · rename_i h0
    have : xs.val.length = 0 := by
      have := congrArg UScalar.val h0; simpa [alloc.vec.Vec.len] using this
    have : l = [] := List.eq_nil_of_length_eq_zero (by rw [← hl.length_eq]; exact this)
    subst this
    simp only [Result.ok.injEq] at h; subst h; simp [RExpr, RPrim, Cedarc.Merged.headE]
  · try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
    obtain ⟨e, he, h1⟩ := bind_eq_ok h
    obtain ⟨hlt, rfl⟩ := index_eq_ok he
    rw [clone_expr_ok _ _ h1]
    have hlt0 : 0 < xs.val.length := hlt
    have hlt' : 0 < l.length := by rw [← hl.length_eq]; exact hlt0
    have hR := hl.get hlt0 hlt'
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_length_pos hlt'
    simpa [Cedarc.Merged.headE] using hR

theorem head_re_rel {axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr)}
    {l : List (Attr × Expr)} (hl : RAttrExprs axs.val l) {r}
    (h : head_re axs = ok r) : RExpr r (Cedarc.Merged.headRE l) := by
  rw [RAttrExprs_iff] at hl
  unfold head_re at h
  dsimp only at h
  split at h
  · rename_i h0
    have : axs.val.length = 0 := by
      have := congrArg UScalar.val h0; simpa [alloc.vec.Vec.len] using this
    have : l = [] := List.eq_nil_of_length_eq_zero (by rw [← hl.length_eq]; exact this)
    subst this
    simp only [Result.ok.injEq] at h; subst h; simp [RExpr, RPrim, Cedarc.Merged.headRE]
  · try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
    obtain ⟨p, hp, h1⟩ := bind_eq_ok h
    obtain ⟨hlt, rfl⟩ := index_eq_ok hp
    have hlt0 : 0 < axs.val.length := hlt
    have hlt' : 0 < l.length := by rw [← hl.length_eq]; exact hlt0
    have hR := hl.get hlt0 hlt'
    simp only [List.get_eq_getElem] at hR
    have h0 : (0#usize).val = 0 := rfl
    simp only [h0] at h1
    generalize axs.val[0] = p0 at h1 hR
    obtain ⟨a0, x0⟩ := p0
    rw [clone_expr_ok _ _ h1]
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_length_pos hlt'
    simpa [Cedarc.Merged.headRE] using hR.2

end KernelProofs
