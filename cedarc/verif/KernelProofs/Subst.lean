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

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} {x : α} {y : β}
    (h : List.Forall₂ R a b) (hxy : R x y) : List.Forall₂ R (a ++ [x]) (b ++ [y]) :=
  List.rel_append h (.cons hxy .nil)

/-- A loop that pushes, for each index `j` of `xs`, an element `y` related to `l[j]` and
    records in a flag whether some `y` differs from `xs[j]`; if the flag stays unset, the
    result is `xs`. -/
theorem ch_loop {α β : Type} (xs : alloc.vec.Vec α) (l : List β) (hl : xs.val.length = l.length)
    (R : α → β → Prop)
    (L : alloc.vec.Vec α → Bool → Usize → Aeneas.Std.Result (alloc.vec.Vec α × Bool))
    (step : ∀ out any i r, L out any i = ok r →
      (∃ hi : i.val < xs.val.length, ∃ y ch out1 i1, R y (l[i.val]'(by omega)) ∧
          (ch = false → y = xs.val[i.val]) ∧ out1.val = out.val ++ [y] ∧ i1.val = i.val + 1 ∧
          L out1 (any || ch) i1 = ok r) ∨
      (xs.val.length ≤ i.val ∧ r = (out, any))) (c : Usize) :
    ∀ r, L (alloc.vec.Vec.with_capacity α c) false 0#usize = ok r →
      List.Forall₂ R r.1.val l ∧ (r.2 = false → r.1 = xs) := by
  intro r h
  have key : ∀ k (out : alloc.vec.Vec α) (any : Bool) (i : Usize) r, xs.val.length - i.val = k →
      i.val ≤ xs.val.length → List.Forall₂ R out.val (l.take i.val) →
      (any = false → out.val = xs.val.take i.val) → L out any i = ok r →
      List.Forall₂ R r.1.val l ∧ (r.2 = false → r.1.val = xs.val) := by
    intro k
    induction k with
    | zero =>
      intro out any i r hk hi hF hA h
      rcases step out any i r h with ⟨hlt, _⟩ | ⟨_, rfl⟩
      · omega
      · have hil : i.val = l.length := by omega
        rw [hil, List.take_length] at hF
        refine ⟨hF, fun ha => ?_⟩
        have := hA ha
        rwa [hil, ← hl, List.take_length] at this
    | succ k ih =>
      intro out any i r hk hi hF hA h
      rcases step out any i r h with ⟨hlt, y, ch, out1, i1, hR, hch, ho, hi1, h1⟩ | ⟨hge, _⟩
      · refine ih out1 (any || ch) i1 r (by omega) (by omega) ?_ ?_ h1
        · rw [ho, hi1, List.take_succ_eq_append_getElem (by omega : i.val < l.length)]
          exact forall₂_snoc hF hR
        · intro hany
          rw [Bool.or_eq_false_iff] at hany
          rw [ho, hi1, hA hany.1, hch hany.2,
            List.take_succ_eq_append_getElem (by omega : i.val < xs.val.length)]
      · omega
  have hnew : (alloc.vec.Vec.with_capacity α c).val = [] := rfl
  obtain ⟨hF, hA⟩ := key _ _ false 0#usize r rfl (by simp) (by rw [hnew]; simp) (by rw [hnew]; simp) h
  exact ⟨hF, fun ha => by apply alloc.vec.Vec.ext; exact hA ha⟩

theorem sub_action_list_rel {uid : cedarc_kernel.types.Uid} {u : EntityUID} (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' →
      ∀ o, sub_action uid x = ok o → RExpr (o.getD x) (mapOnVars (substF u) x'))
    (xs : alloc.vec.Vec cedarc_kernel.types.Expr) (hn : evsz xs < n) {xs' : List Expr}
    (hx : RExprs xs.val xs') (o) (h : sub_action_list uid xs = ok o) :
    RExprs (o.getD xs).val (xs'.map (mapOnVars (substF u))) := by
  rw [RExprs_iff] at hx ⊢
  rw [sub_action_list.eq_1] at h
  obtain ⟨⟨out1, any⟩, hl, h1⟩ := bind_eq_ok h
  obtain ⟨hF, hA⟩ := ch_loop xs (xs'.map (mapOnVars (substF u))) (by simp [hx.length_eq])
    RExpr (sub_action_list_loop uid xs) (by
    intro out any i r h
    rw [sub_action_list_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
      obtain ⟨⟨out2, any2⟩, hm, h3⟩ := bind_eq_ok h2
      obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
      obtain ⟨_, rfl⟩ := index_eq_ok he
      have hlt' : i.val < xs'.length := by rw [← hx.length_eq]; exact hi
      have hmain := ih xs.val[i.val] (by have := evsz_get xs i.val hi; omega)
        (by simpa using hx.get hi hlt') o ho
      refine Or.inl ⟨hi, ?_⟩
      cases o with
      | none =>
        simp only at hm
        obtain ⟨e1, he1, hm2⟩ := bind_eq_ok hm
        obtain ⟨out3, ho3, hm3⟩ := bind_eq_ok hm2
        simp only [Result.ok.injEq, Prod.mk.injEq] at hm3
        obtain ⟨rfl, rfl⟩ := hm3
        obtain rfl := clone_expr_ok _ _ he1
        refine ⟨_, false, out3, i2, ?_, fun _ => rfl, push_eq_ok ho3, add1_eq_ok hi2, ?_⟩
        · simpa using hmain
        · simpa using h4
      | some e1 =>
        simp only [Result.ok.injEq, Prod.mk.injEq] at hm
        obtain ⟨out3, ho3, hm3⟩ := bind_eq_ok hm
        simp only [Result.ok.injEq, Prod.mk.injEq] at hm3
        obtain ⟨rfl, rfl⟩ := hm3
        refine ⟨e1, true, out3, i2, ?_, fun h => by simp at h, push_eq_ok ho3, add1_eq_ok hi2, ?_⟩
        · simpa using hmain
        · simpa using h4
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ _ hl
  simp only at hF hA
  change (if any = true then ok (some out1) else ok none) = ok _ at h1
  by_cases hany : any = true
  · rw [if_pos hany] at h1
    simp only [Result.ok.injEq] at h1; subst h1
    exact hF
  · rw [if_neg hany] at h1
    simp only [Result.ok.injEq] at h1; subst h1
    obtain rfl : out1 = xs := hA (by simpa using hany)
    exact hF

theorem sub_action_rec_rel {uid : cedarc_kernel.types.Uid} {u : EntityUID} (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' →
      ∀ o, sub_action uid x = ok o → RExpr (o.getD x) (mapOnVars (substF u) x'))
    (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr)) (hn : avsz axs < n)
    {axs' : List (Attr × Expr)} (hx : RAttrExprs axs.val axs') (o)
    (h : sub_action_rec uid axs = ok o) :
    RAttrExprs (o.getD axs).val (axs'.map fun (a, x) => (a, mapOnVars (substF u) x)) := by
  rw [RAttrExprs_iff] at hx ⊢
  rw [sub_action_rec.eq_1] at h
  obtain ⟨⟨out1, any⟩, hl, h1⟩ := bind_eq_ok h
  obtain ⟨hF, hA⟩ := ch_loop axs (axs'.map fun (a, x) => (a, mapOnVars (substF u) x))
    (by simp [hx.length_eq]) RAttrExpr (sub_action_rec_loop uid axs) (by
    intro out any i r h
    rw [sub_action_rec_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨p, hp, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hp
      obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
      obtain ⟨⟨out2, any2⟩, hm, h3⟩ := bind_eq_ok h2
      obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
      have hlt' : i.val < axs'.length := by rw [← hx.length_eq]; exact hi
      have hR := hx.get hi hlt'
      simp only [List.get_eq_getElem] at hR
      have hmain := ih axs.val[i.val].2 (by have := avsz_get axs i.val hi; omega) hR.2 o ho
      refine Or.inl ⟨hi, ?_⟩
      cases o with
      | none =>
        simp only at hm
        obtain ⟨v1, hv1, hm2⟩ := bind_eq_ok hm
        obtain ⟨e1, he1, hm3⟩ := bind_eq_ok hm2
        obtain ⟨out3, ho3, hm4⟩ := bind_eq_ok hm3
        simp only [Result.ok.injEq, Prod.mk.injEq] at hm4
        obtain ⟨rfl, rfl⟩ := hm4
        obtain rfl := clone_bytes_ok _ _ hv1
        obtain rfl := clone_expr_ok _ _ he1
        refine ⟨_, false, out3, i2, ?_, fun _ => rfl, push_eq_ok ho3, add1_eq_ok hi2, ?_⟩
        · simp only [List.getElem_map]; exact ⟨hR.1, by simpa using hmain⟩
        · simpa using h4
      | some e1 =>
        simp only at hm
        obtain ⟨v1, hv1, hm2⟩ := bind_eq_ok hm
        obtain ⟨out3, ho3, hm3⟩ := bind_eq_ok hm2
        simp only [Result.ok.injEq, Prod.mk.injEq] at hm3
        obtain ⟨rfl, rfl⟩ := hm3
        obtain rfl := clone_bytes_ok _ _ hv1
        refine ⟨_, true, out3, i2, ?_, fun h => by simp at h, push_eq_ok ho3, add1_eq_ok hi2, ?_⟩
        · simp only [List.getElem_map]; exact ⟨hR.1, by simpa using hmain⟩
        · simpa using h4
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ _ hl
  simp only at hF hA
  change (if any = true then ok (some out1) else ok none) = ok _ at h1
  by_cases hany : any = true
  · rw [if_pos hany] at h1
    simp only [Result.ok.injEq] at h1; subst h1
    exact hF
  · rw [if_neg hany] at h1
    simp only [Result.ok.injEq] at h1; subst h1
    obtain rfl : out1 = axs := hA (by simpa using hany)
    exact hF

theorem changed_ok (o : Option cedarc_kernel.types.Expr) :
    changed o = ok (o.isSome) := by
  cases o <;> rfl

theorem rc_or_ok (o : Option cedarc_kernel.types.Expr) (a : cedarc_kernel.types.Expr) :
    rc_or o a = ok (o.getD a) := by
  cases o <;> simp [rc_or]

theorem rc2_ok (ra rb : Option cedarc_kernel.types.Expr) (a b : cedarc_kernel.types.Expr) :
    rc2 ra rb a b =
      ok (if ra.isSome || rb.isSome then some (ra.getD a, rb.getD b) else none) := by
  unfold rc2
  simp only [changed_ok, rc_or_ok, Std.bind_ok]
  split <;> simp_all

theorem rc3_ok (ra rb rc : Option cedarc_kernel.types.Expr) (a b c : cedarc_kernel.types.Expr) :
    rc3 ra rb rc a b c =
      ok (if ra.isSome || rb.isSome || rc.isSome then some (ra.getD a, rb.getD b, rc.getD c)
        else none) := by
  unfold rc3
  simp only [changed_ok, rc_or_ok, Std.bind_ok]
  split <;> simp_all

theorem rc2_spec {ra rb : Option cedarc_kernel.types.Expr} {a b : cedarc_kernel.types.Expr} {t}
    (h : rc2 ra rb a b = ok t) :
    (t = none → ra = none ∧ rb = none) ∧ ∀ p, t = some p → p = (ra.getD a, rb.getD b) := by
  rw [rc2_ok] at h
  simp only [Result.ok.injEq] at h; subst h
  cases ra <;> cases rb <;> simp

theorem rc3_spec {ra rb rc : Option cedarc_kernel.types.Expr} {a b c : cedarc_kernel.types.Expr} {t}
    (h : rc3 ra rb rc a b c = ok t) :
    (t = none → ra = none ∧ rb = none ∧ rc = none) ∧
      ∀ p, t = some p → p = (ra.getD a, rb.getD b, rc.getD c) := by
  rw [rc3_ok] at h
  simp only [Result.ok.injEq] at h; subst h
  cases ra <;> cases rb <;> cases rc <;> simp

theorem sub_action_rel_n {uid : cedarc_kernel.types.Uid} {u : EntityUID} (hu : RUid uid u) :
    ∀ (n : Nat) (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' →
      ∀ o, sub_action uid x = ok o → RExpr (o.getD x) (mapOnVars (substF u) x')
  | 0, _, h, _, _, _, _ => by omega
  | n + 1, x, hn, x', hx, o, h => by
    rw [sub_action.eq_def] at h
    cases x <;> cases x' <;> simp only [RExpr] at hx <;> simp only [esz] at hn
    case Lit.lit p p' =>
      simp only [Result.ok.injEq] at h; subst h
      simpa [mapOnVars, RExpr] using hx
    case Var.var v v' =>
      subst hx
      cases v
      · simp only [Result.ok.injEq] at h; subst h; simp [mapOnVars, substF, absVar, RExpr]
      · obtain ⟨e, he, h1⟩ := bind_eq_ok h
        simp only [Result.ok.injEq] at h1; subst h1
        simpa [mapOnVars] using subst_var_rel hu _ he
      · simp only [Result.ok.injEq] at h; subst h; simp [mapOnVars, substF, absVar, RExpr]
      · simp only [Result.ok.injEq] at h; subst h; simp [mapOnVars, substF, absVar, RExpr]
    case Ite.ite a b c a' b' c' =>
      simp only [deref_bind] at h
      obtain ⟨ra, hra, h1⟩ := bind_eq_ok h
      obtain ⟨rb, hrb, h2⟩ := bind_eq_ok h1
      obtain ⟨rc, hrc, h3⟩ := bind_eq_ok h2
      obtain ⟨t, ht, h4⟩ := bind_eq_ok h3
      obtain ⟨hn0, hs⟩ := rc3_spec ht
      have ea := sub_action_rel_n hu n a (by omega) hx.1 _ hra
      have eb := sub_action_rel_n hu n b (by omega) hx.2.1 _ hrb
      have ec := sub_action_rel_n hu n c (by omega) hx.2.2 _ hrc
      cases t with
      | none =>
        obtain ⟨rfl, rfl, rfl⟩ := hn0 rfl
        simp only [Result.ok.injEq] at h4; subst h4
        simp only [Option.getD_none, mapOnVars, RExpr] at ea eb ec ⊢
        exact ⟨ea, eb, ec⟩
      | some p =>
        obtain ⟨a1, b1, c1⟩ := p
        have e := hs _ rfl
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        simp at h4; subst h4
        simp only [Option.getD_some, mapOnVars, RExpr]
        exact ⟨ea, eb, ec⟩
    case And.and a b a' b' =>
      simp only [deref_bind] at h
      obtain ⟨ra, hra, h1⟩ := bind_eq_ok h
      obtain ⟨rb, hrb, h2⟩ := bind_eq_ok h1
      obtain ⟨t, ht, h3⟩ := bind_eq_ok h2
      obtain ⟨hn0, hs⟩ := rc2_spec ht
      have ea := sub_action_rel_n hu n a (by omega) hx.1 _ hra
      have eb := sub_action_rel_n hu n b (by omega) hx.2 _ hrb
      cases t with
      | none =>
        obtain ⟨rfl, rfl⟩ := hn0 rfl
        simp only [Result.ok.injEq] at h3; subst h3
        simp only [Option.getD_none, mapOnVars, RExpr] at ea eb ⊢
        exact ⟨ea, eb⟩
      | some p =>
        obtain ⟨a1, b1⟩ := p
        have e := hs _ rfl
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp at h3; subst h3
        simp only [Option.getD_some, mapOnVars, RExpr]
        exact ⟨ea, eb⟩
    case Or.or a b a' b' =>
      simp only [deref_bind] at h
      obtain ⟨ra, hra, h1⟩ := bind_eq_ok h
      obtain ⟨rb, hrb, h2⟩ := bind_eq_ok h1
      obtain ⟨t, ht, h3⟩ := bind_eq_ok h2
      obtain ⟨hn0, hs⟩ := rc2_spec ht
      have ea := sub_action_rel_n hu n a (by omega) hx.1 _ hra
      have eb := sub_action_rel_n hu n b (by omega) hx.2 _ hrb
      cases t with
      | none =>
        obtain ⟨rfl, rfl⟩ := hn0 rfl
        simp only [Result.ok.injEq] at h3; subst h3
        simp only [Option.getD_none, mapOnVars, RExpr] at ea eb ⊢
        exact ⟨ea, eb⟩
      | some p =>
        obtain ⟨a1, b1⟩ := p
        have e := hs _ rfl
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp at h3; subst h3
        simp only [Option.getD_some, mapOnVars, RExpr]
        exact ⟨ea, eb⟩
    case UnaryApp.unaryApp o' a o'' a' =>
      simp only [deref_bind] at h
      obtain ⟨ra, hra, h1⟩ := bind_eq_ok h
      have ea := sub_action_rel_n hu n a (by omega) hx.2 _ hra
      simp only [mapOnVars, RExpr]
      cases ra with
      | none =>
        simp only [Result.ok.injEq] at h1; subst h1; exact ⟨hx.1, ea⟩
      | some e1 =>
        simp only [rc_new_bind] at h1
        obtain ⟨uo, huo, h2⟩ := bind_eq_ok h1
        simp only [Result.ok.injEq] at h2; subst h2
        rw [clone_unary_op_ok _ _ huo]; exact ⟨hx.1, ea⟩
    case BinaryApp.binaryApp o' a b o'' a' b' =>
      simp only [deref_bind] at h
      obtain ⟨ra, hra, h1⟩ := bind_eq_ok h
      obtain ⟨rb, hrb, h2⟩ := bind_eq_ok h1
      obtain ⟨t, ht, h3⟩ := bind_eq_ok h2
      obtain ⟨hn0, hs⟩ := rc2_spec ht
      have ea := sub_action_rel_n hu n a (by omega) hx.2.1 _ hra
      have eb := sub_action_rel_n hu n b (by omega) hx.2.2 _ hrb
      cases t with
      | none =>
        obtain ⟨rfl, rfl⟩ := hn0 rfl
        simp only [Result.ok.injEq] at h3; subst h3
        simp only [Option.getD_none, mapOnVars, RExpr] at ea eb ⊢
        exact ⟨hx.1, ea, eb⟩
      | some p =>
        obtain ⟨a1, b1⟩ := p
        have e := hs _ rfl
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp only at h3
        obtain ⟨bo, hbo, h4⟩ := bind_eq_ok h3
        simp only [Result.ok.injEq] at h4; subst h4
        rw [clone_binary_op_ok _ _ hbo]
        simp only [Option.getD_some, mapOnVars, RExpr]
        exact ⟨hx.1, ea, eb⟩
    case GetAttr.getAttr a s a' s' =>
      simp only [deref_bind] at h
      obtain ⟨ra, hra, h1⟩ := bind_eq_ok h
      have ea := sub_action_rel_n hu n a (by omega) hx.1 _ hra
      simp only [mapOnVars, RExpr]
      cases ra with
      | none => simp only [Result.ok.injEq] at h1; subst h1; exact ⟨ea, hx.2⟩
      | some e1 =>
        simp only [rc_new_bind] at h1
        obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
        simp only [Result.ok.injEq] at h2; subst h2
        rw [clone_bytes_ok _ _ hv]; exact ⟨ea, hx.2⟩
    case HasAttr.hasAttr a s a' s' =>
      simp only [deref_bind] at h
      obtain ⟨ra, hra, h1⟩ := bind_eq_ok h
      have ea := sub_action_rel_n hu n a (by omega) hx.1 _ hra
      simp only [mapOnVars, RExpr]
      cases ra with
      | none => simp only [Result.ok.injEq] at h1; subst h1; exact ⟨ea, hx.2⟩
      | some e1 =>
        simp only [rc_new_bind] at h1
        obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
        simp only [Result.ok.injEq] at h2; subst h2
        rw [clone_bytes_ok _ _ hv]; exact ⟨ea, hx.2⟩
    case ExtHasAttr.extHasAttr a s l a' s' l' =>
      simp only [deref_bind] at h
      obtain ⟨ra, hra, h1⟩ := bind_eq_ok h
      have ea := sub_action_rel_n hu n a (by omega) hx.1 _ hra
      simp only [mapOnVars, RExpr]
      cases ra with
      | none => simp only [Result.ok.injEq] at h1; subst h1; exact ⟨ea, hx.2.1, hx.2.2⟩
      | some e1 =>
        simp only [rc_new_bind] at h1
        obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
        obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
        simp only [Result.ok.injEq] at h3; subst h3
        rw [clone_bytes_ok _ _ hv, clone_path_ok _ _ hv1]; exact ⟨ea, hx.2.1, hx.2.2⟩
    case Set.set xs xs' =>
      obtain ⟨ro, hro, h1⟩ := bind_eq_ok h
      have el := sub_action_list_rel n (sub_action_rel_n hu n) xs (by omega) hx ro hro
      simp only [mapOnVars, List.map₁_eq_map (mapOnVars (substF u)), RExpr]
      cases ro with
      | none => simp only [Result.ok.injEq] at h1; subst h1; exact el
      | some v => simp only [Result.ok.injEq] at h1; subst h1; exact el
    case Record.record axs axs' =>
      obtain ⟨ro, hro, h1⟩ := bind_eq_ok h
      have el := sub_action_rec_rel n (sub_action_rel_n hu n) axs (by omega) hx ro hro
      simp only [mapOnVars, List.map₂_eq_map_snd (mapOnVars (substF u)), RExpr]
      cases ro with
      | none => simp only [Result.ok.injEq] at h1; subst h1; exact el
      | some v => simp only [Result.ok.injEq] at h1; subst h1; exact el
    case Call.call f xs f' xs' =>
      obtain ⟨ro, hro, h1⟩ := bind_eq_ok h
      have el := sub_action_list_rel n (sub_action_rel_n hu n) xs (by omega) hx.2 ro hro
      simp only [mapOnVars, List.map₁_eq_map (mapOnVars (substF u)), RExpr]
      cases ro with
      | none => simp only [Result.ok.injEq] at h1; subst h1; exact ⟨hx.1, el⟩
      | some v =>
        obtain ⟨ef, hef, h2⟩ := bind_eq_ok h1
        simp only [Result.ok.injEq] at h2; subst h2
        rw [clone_ext_fun_ok _ _ hef]; exact ⟨hx.1, el⟩

theorem substitute_action_rel {uid : cedarc_kernel.types.Uid} {u : EntityUID} (hu : RUid uid u)
    {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {r} (h : substitute_action uid x = ok r) :
    RExpr r (substituteAction u x') := by
  rw [substituteAction_eq]
  unfold substitute_action at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  have := sub_action_rel_n hu (esz x + 1) x (by omega) hx o ho
  cases o with
  | none =>
    obtain rfl := clone_expr_ok _ _ h1
    exact this
  | some e => simp only [Result.ok.injEq] at h1; subst h1; exact this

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
