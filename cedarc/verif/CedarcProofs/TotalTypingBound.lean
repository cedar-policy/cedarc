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
import CedarcProofs.TotalCaps
import CedarcProofs.TotalLoad
import CedarcProofs.Typing

/-!
# The size bound of the typing pass

The typing pass `type_policies` returns `ok` on every input, as long as two kinds of vectors stay
below `Usize.max` entries: the list of environments of the schema, and the capability, read and
guard lists that the typing of a policy builds. The lists of the second kind are built from the
lists of the sub-expressions, so their length is bounded by the size of the expression of the
policy. This file defines that size and the one number that bounds both kinds.

- `xsz x` is the size of a kernel `Expr`. It has the shape of `esz` (`Clone.lean`) and adds the
  length of the attribute list of `ExtHasAttr`, which `type_of_ext_has_attr` walks one attribute
  at a time. `esz x ≤ xsz x`.
- `polMeas p` is the `xsz` of `policy_to_expr p`, computed from the fields of `p`
  (`policy_to_expr_size`).
- `typingMeas ps s` is the maximum of `envCount s.acts` and of the `polMeas` of the policies.
  There is no additive slack: the bound is `typingMeas ps s ≤ Usize.max`.
- `exprMeas` is the same size on the Lean `Expr`. `xsz_rel`: related expressions have equal
  sizes. `typingMeas_eq`: on related inputs, `typingMeas` is the Lean measure `typingMeasL`.
- `TypingFits ps' s'` is the hypothesis stated on the Lean inputs.
-/
open Aeneas Aeneas.Std Result
namespace CedarcProofs
open cedarc_kernel

/-! ## Size of a kernel `Expr` -/

mutual
def xsz : types.Expr → Nat
  | .Lit _ | .Var _ => 0
  | .Ite a b c => xsz a + xsz b + xsz c + 1
  | .And a b | .Or a b | .BinaryApp _ a b => xsz a + xsz b + 1
  | .UnaryApp _ a | .GetAttr a _ | .HasAttr a _ => xsz a + 1
  | .ExtHasAttr a _ l => xsz a + l.val.length + 1
  | .Set xs | .Call _ xs => xvsz xs + 1
  | .Record axs => xavsz axs + 1
def xvsz : alloc.vec.Vec types.Expr → Nat
  | ⟨s⟩ => xssz s
def xssz : Slice types.Expr → Nat
  | ⟨_, l, _⟩ => xlsz l
def xlsz : {n : Nat} → Aeneas.Data.ListN.ListN types.Expr n → Nat
  | _, .nil => 0
  | _, .cons x l => xsz x + xlsz l + 1
def xavsz : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Expr) → Nat
  | ⟨s⟩ => xassz s
def xassz : Slice (alloc.vec.Vec Std.U8 × types.Expr) → Nat
  | ⟨_, l, _⟩ => xalsz l
def xalsz : {n : Nat} → Aeneas.Data.ListN.ListN (alloc.vec.Vec Std.U8 × types.Expr) n → Nat
  | _, .nil => 0
  | _, .cons (_, x) l => xsz x + xalsz l + 1
end

/-- The sum of `xsz x + 1` over a list of expressions. -/
def xsum : List types.Expr → Nat
  | [] => 0
  | x :: xs => xsz x + xsum xs + 1

/-- The sum of `xsz x + 1` over the expressions of a list of attributes. -/
def xasum : List (alloc.vec.Vec Std.U8 × types.Expr) → Nat
  | [] => 0
  | (_, x) :: xs => xsz x + xasum xs + 1

theorem xlsz_eq : ∀ {n} (l : Aeneas.Data.ListN.ListN types.Expr n), xlsz l = xsum l.toList
  | _, .nil => rfl
  | _, .cons x l => by simp [xlsz, xsum, Aeneas.Data.ListN.ListN.toList, xlsz_eq l]

theorem xalsz_eq : ∀ {n} (l : Aeneas.Data.ListN.ListN (alloc.vec.Vec Std.U8 × types.Expr) n),
    xalsz l = xasum l.toList
  | _, .nil => rfl
  | _, .cons (a, x) l => by simp [xalsz, xasum, Aeneas.Data.ListN.ListN.toList, xalsz_eq l]

theorem xvsz_eq (xs : alloc.vec.Vec types.Expr) : xvsz xs = xsum xs.val := by
  obtain ⟨⟨n, l, b⟩⟩ := xs
  exact xlsz_eq l

theorem xavsz_eq (xs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Expr)) :
    xavsz xs = xasum xs.val := by
  obtain ⟨⟨n, l, b⟩⟩ := xs
  exact xalsz_eq l

theorem xsum_lt : ∀ {xs : List types.Expr} {x}, x ∈ xs → xsz x < xsum xs
  | _ :: _, _, .head _ => by simp [xsum]
  | y :: ys, _, .tail _ h => by have := xsum_lt h; simp [xsum]; omega

theorem xasum_lt : ∀ {xs : List (alloc.vec.Vec Std.U8 × types.Expr)} {a x}, (a, x) ∈ xs → xsz x < xasum xs
  | _ :: _, _, _, .head _ => by simp [xasum]
  | (b, y) :: ys, _, _, .tail _ h => by have := xasum_lt h; simp [xasum]; omega

theorem elsz_le_xlsz : ∀ {n} (l : Aeneas.Data.ListN.ListN types.Expr n),
    (∀ y ∈ l.toList, esz y ≤ xsz y) → elsz l ≤ xlsz l
  | _, .nil, _ => by simp [elsz, xlsz]
  | _, .cons y l, h => by
    have h1 := h y (by simp [Aeneas.Data.ListN.ListN.toList])
    have h2 := elsz_le_xlsz l (fun z hz => h z (by simp [Aeneas.Data.ListN.ListN.toList, hz]))
    simp only [elsz, xlsz]; omega

theorem alsz_le_xalsz : ∀ {n} (l : Aeneas.Data.ListN.ListN (alloc.vec.Vec Std.U8 × types.Expr) n),
    (∀ a y, (a, y) ∈ l.toList → esz y ≤ xsz y) → alsz l ≤ xalsz l
  | _, .nil, _ => by simp [alsz, xalsz]
  | _, .cons (a, y) l, h => by
    have h1 := h a y (by simp [Aeneas.Data.ListN.ListN.toList])
    have h2 := alsz_le_xalsz l (fun b z hz => h b z (by simp [Aeneas.Data.ListN.ListN.toList, hz]))
    simp only [alsz, xalsz]; omega

/-- `esz` is below `xsz`. The two agree except on `ExtHasAttr`, where `xsz` also counts the
attribute list. -/
theorem esz_le_xsz_n : ∀ (n : Nat) (x : types.Expr), xsz x < n → esz x ≤ xsz x
  | 0, _, h => by omega
  | n + 1, x, hn => by
    have key : ∀ (xs : alloc.vec.Vec types.Expr), xvsz xs < n + 1 → evsz xs ≤ xvsz xs := by
      intro xs hxs
      obtain ⟨⟨k, l, b⟩⟩ := xs
      exact elsz_le_xlsz l (fun y hy => esz_le_xsz_n n y (by
        have := xsum_lt hy
        have e := xlsz_eq l
        simp only [xvsz, xssz] at hxs
        omega))
    have keya : ∀ (xs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Expr)), xavsz xs < n + 1 →
        avsz xs ≤ xavsz xs := by
      intro xs hxs
      obtain ⟨⟨k, l, b⟩⟩ := xs
      exact alsz_le_xalsz l (fun a y hy => esz_le_xsz_n n y (by
        have := xasum_lt hy
        have e := xalsz_eq l
        simp only [xavsz, xassz] at hxs
        omega))
    cases x with
    | Lit _ | Var _ => simp [esz, xsz]
    | Ite a b c =>
      simp only [esz, xsz] at hn ⊢
      have := esz_le_xsz_n n a (by omega); have := esz_le_xsz_n n b (by omega)
      have := esz_le_xsz_n n c (by omega); omega
    | And a b | Or a b | BinaryApp _ a b =>
      simp only [esz, xsz] at hn ⊢
      have := esz_le_xsz_n n a (by omega); have := esz_le_xsz_n n b (by omega); omega
    | UnaryApp _ a | GetAttr a _ | HasAttr a _ =>
      simp only [esz, xsz] at hn ⊢
      have := esz_le_xsz_n n a (by omega); omega
    | ExtHasAttr a _ l =>
      simp only [esz, xsz] at hn ⊢
      have := esz_le_xsz_n n a (by omega); omega
    | Set xs | Call _ xs =>
      simp only [esz, xsz] at hn ⊢
      have := key xs (by omega); omega
    | Record axs =>
      simp only [esz, xsz] at hn ⊢
      have := keya axs (by omega); omega

theorem esz_le_xsz (x : types.Expr) : esz x ≤ xsz x := esz_le_xsz_n (xsz x + 1) x (by omega)

/-! ## `step` bridges of the clones

The clones are identities (`TotalClone.lean`). The loops `clone_*_loop` are covered through
their callers: `clone_loop_total` proves the loop from its initial state. -/

theorem clone_exprs_total (xs : alloc.vec.Vec types.Expr) : clone.clone_exprs xs = ok xs := by
  rw [clone.clone_exprs.eq_1]
  exact clone_loop_total xs clone.clone_expr (fun _ _ => clone_expr_total _) (clone.clone_exprs_loop xs)
    (fun out i => by rw [clone.clone_exprs_loop.eq_1])

theorem clone_attr_exprs_total (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Expr)) :
    clone.clone_attr_exprs axs = ok axs := by
  rw [clone.clone_attr_exprs.eq_1]
  exact clone_loop_total axs
    (fun p => do
      let v1 ← clone.clone_bytes p.1
      let e1 ← clone.clone_expr p.2
      ok (v1, e1))
    (fun j _ => by simp only [clone_bytes_total, clone_expr_total, Std.bind_ok])
    (clone.clone_attr_exprs_loop axs)
    (fun out i => by
      rw [clone.clone_attr_exprs_loop.eq_1]
      split
      · congr 1; funext p; obtain ⟨_, _⟩ := p; simp
      · rfl)

@[step] theorem clone_attr_exprs_spec (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Expr)) :
    clone.clone_attr_exprs axs ⦃ r => r = axs ⦄ := by
  rw [clone_attr_exprs_total, WP.spec_ok]

@[step] theorem clone_expr_spec (x : types.Expr) : clone.clone_expr x ⦃ r => r = x ⦄ := by
  rw [clone_expr_total, WP.spec_ok]
@[step] theorem clone_exprs_spec (xs : alloc.vec.Vec types.Expr) :
    clone.clone_exprs xs ⦃ r => r = xs ⦄ := by
  rw [clone_exprs_total, WP.spec_ok]
@[step] theorem clone_unary_op_spec (o : types.UnaryOp) : clone.clone_unary_op o ⦃ r => r = o ⦄ := by
  rw [clone_unary_op_total, WP.spec_ok]
@[step] theorem clone_binary_op_spec (o : types.BinaryOp) :
    clone.clone_binary_op o ⦃ r => r = o ⦄ := by
  rw [clone_binary_op_total, WP.spec_ok]
@[step] theorem clone_ext_fun_spec (o : types.ExtFun) : clone.clone_ext_fun o ⦃ r => r = o ⦄ := by
  rw [clone_ext_fun_total, WP.spec_ok]
@[step] theorem clone_prim_spec (o : types.Prim) : clone.clone_prim o ⦃ r => r = o ⦄ := by
  rw [clone_prim_total, WP.spec_ok]
@[step] theorem clone_bt_spec (o : types.BoolType) : clone.clone_bt o ⦃ r => r = o ⦄ := by
  rw [clone_bt_total, WP.spec_ok]
@[step] theorem clone_ext_spec (o : types.ExtType) : clone.clone_ext o ⦃ r => r = o ⦄ := by
  rw [clone_ext_total, WP.spec_ok]
@[step] theorem clone_key_spec (o : types.Key) : clone.clone_key o ⦃ r => r = o ⦄ := by
  rw [clone_key_total, WP.spec_ok]
@[step] theorem clone_caps_spec (o : alloc.vec.Vec types.Cap) : clone.clone_caps o ⦃ r => r = o ⦄ := by
  rw [clone_caps_total, WP.spec_ok]
@[step] theorem clone_reads_spec (o : alloc.vec.Vec types.Read) :
    clone.clone_reads o ⦃ r => r = o ⦄ := by
  rw [clone_reads_total, WP.spec_ok]
@[step] theorem clone_reads_opt_spec (o : Option (alloc.vec.Vec types.Read)) :
    clone.clone_reads_opt o ⦃ r => r = o ⦄ := by
  rw [clone_reads_opt_total, WP.spec_ok]
@[step] theorem clone_cty_opt_spec (o : Option types.CedarType) :
    clone.clone_cty_opt o ⦃ r => r = o ⦄ := by
  rw [clone_cty_opt_total, WP.spec_ok]
@[step] theorem clone_env_spec (o : types.Env) : clone.clone_env o ⦃ r => r = o ⦄ := by
  rw [clone_env_total, WP.spec_ok]
@[step] theorem clone_pat_elem_spec (o : types.LikePatElem) : clone.clone_pat_elem o ⦃ r => r = o ⦄ := by
  rw [clone_pat_elem_total, WP.spec_ok]

/-! ## Size of a Lean `Expr` -/

open Cedar.Spec in
mutual
def exprMeas : Expr → Nat
  | .lit _ | .var _ => 0
  | .ite a b c => exprMeas a + exprMeas b + exprMeas c + 1
  | .and a b | .or a b | .binaryApp _ a b => exprMeas a + exprMeas b + 1
  | .unaryApp _ a | .getAttr a _ | .hasAttr a _ => exprMeas a + 1
  | .extHasAttr a _ l => exprMeas a + l.length + 1
  | .set xs | .call _ xs => exprsMeas xs + 1
  | .record axs => attrsMeas axs + 1
def exprsMeas : List Expr → Nat
  | [] => 0
  | x :: xs => exprMeas x + exprsMeas xs + 1
def attrsMeas : List (Attr × Expr) → Nat
  | [] => 0
  | (_, x) :: xs => exprMeas x + attrsMeas xs + 1
end

theorem xsum_rel (n : Nat) (IH : ∀ x x', xsz x < n → RExpr x x' → xsz x = exprMeas x') :
    ∀ (xs : List types.Expr) (xs' : List Cedar.Spec.Expr), (∀ x ∈ xs, xsz x < n) → RExprs xs xs' →
      xsum xs = exprsMeas xs'
  | [], [], _, _ => rfl
  | x :: xs, x' :: xs', hl, h => by
    simp only [RExprs] at h
    simp only [xsum, exprsMeas]
    rw [IH x x' (hl x (by simp)) h.1, xsum_rel n IH xs xs' (fun y hy => hl y (by simp [hy])) h.2]
  | [], _ :: _, _, h => by simp [RExprs] at h
  | _ :: _, [], _, h => by simp [RExprs] at h

theorem xasum_rel (n : Nat) (IH : ∀ x x', xsz x < n → RExpr x x' → xsz x = exprMeas x') :
    ∀ (xs : List (alloc.vec.Vec Std.U8 × types.Expr)) (xs' : List (Cedar.Spec.Attr × Cedar.Spec.Expr)),
      (∀ a x, (a, x) ∈ xs → xsz x < n) → RAttrExprs xs xs' → xasum xs = attrsMeas xs'
  | [], [], _, _ => rfl
  | (a, x) :: xs, (a', x') :: xs', hl, h => by
    simp only [RAttrExprs] at h
    simp only [xasum, attrsMeas]
    rw [IH x x' (hl a x (by simp)) h.2.1,
      xasum_rel n IH xs xs' (fun b y hy => hl b y (by simp [hy])) h.2.2]
  | [], _ :: _, _, h => by simp [RAttrExprs] at h
  | _ :: _, [], _, h => by simp [RAttrExprs] at h

/-- Related expressions have the same size. -/
theorem xsz_rel_n : ∀ (n : Nat) (x : types.Expr) (x' : Cedar.Spec.Expr), xsz x < n → RExpr x x' →
    xsz x = exprMeas x'
  | 0, _, _, h, _ => by omega
  | n + 1, x, x', hn, h => by
    have IH : ∀ y y', xsz y < n → RExpr y y' → xsz y = exprMeas y' := fun y y' => xsz_rel_n n y y'
    cases x with
    | Lit p => cases x' <;> simp only [RExpr] at h <;> rfl
    | Var v => cases x' <;> simp only [RExpr] at h <;> rfl
    | Ite a b c =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz, exprMeas] at hn ⊢
      rw [IH a _ (by omega) h.1, IH b _ (by omega) h.2.1, IH c _ (by omega) h.2.2]
    | And a b =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz, exprMeas] at hn ⊢
      rw [IH a _ (by omega) h.1, IH b _ (by omega) h.2]
    | Or a b =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz, exprMeas] at hn ⊢
      rw [IH a _ (by omega) h.1, IH b _ (by omega) h.2]
    | UnaryApp o a =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz, exprMeas] at hn ⊢
      rw [IH a _ (by omega) h.2]
    | BinaryApp o a b =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz, exprMeas] at hn ⊢
      rw [IH a _ (by omega) h.2.1, IH b _ (by omega) h.2.2]
    | GetAttr a s =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz, exprMeas] at hn ⊢
      rw [IH a _ (by omega) h.1]
    | HasAttr a s =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz, exprMeas] at hn ⊢
      rw [IH a _ (by omega) h.1]
    | ExtHasAttr a s l =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz, exprMeas] at hn ⊢
      rw [IH a _ (by omega) h.1, h.2.2.length_eq]
    | Set xs =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz, exprMeas] at hn ⊢
      rw [xvsz_eq] at hn ⊢
      rw [xsum_rel n IH xs.val _ (fun y hy => by have := xsum_lt hy; omega) h]
    | Call f xs =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz, exprMeas] at hn ⊢
      rw [xvsz_eq] at hn ⊢
      rw [xsum_rel n IH xs.val _ (fun y hy => by have := xsum_lt hy; omega) h.2]
    | Record axs =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz, exprMeas] at hn ⊢
      rw [xavsz_eq] at hn ⊢
      rw [xasum_rel n IH axs.val _ (fun a y hy => by have := xasum_lt hy; omega) h]

theorem xsz_rel {x : types.Expr} {x' : Cedar.Spec.Expr} (h : RExpr x x') : xsz x = exprMeas x' :=
  xsz_rel_n (xsz x + 1) x x' (by omega) h

/-! ## Size of the expression of a policy -/

/-- The `xsz` of `scope_to_expr s v`. -/
def scopeSz : types.Scope → Nat
  | .Any => 0
  | .Eq _ | .Mem _ | .Is _ => 1
  | .IsMem _ _ => 3

/-- The `xsz` of `action_scope_to_expr s`: `ActionInAny es` is `action in [uid literals]`. -/
def actionSz : types.ActionScope → Nat
  | .ActionScope s => scopeSz s
  | .ActionInAny es => es.val.length + 2

/-- The `xsz` of `condition_to_expr c`: `unless` adds a `!`. -/
def condSz (c : types.Condition) : Nat :=
  match c.kind with
  | .When => xsz c.body
  | .Unless => xsz c.body + 1

/-- The sum of `condSz c + 1`. -/
def csum : List types.Condition → Nat
  | [] => 0
  | c :: cs => condSz c + csum cs + 1

/-- The `xsz` of `conditions_to_expr cs`: the `&&` of the conditions, `true` for none. -/
def condsSz (cs : List types.Condition) : Nat := csum cs - 1

/-- The `xsz` of `policy_to_expr p`, from the fields of `p`. -/
def polMeas (p : types.Policy) : Nat :=
  scopeSz p.principal_scope +
    (actionSz p.action_scope + (scopeSz p.resource_scope + condsSz p.condition.val + 1) + 1) + 1

@[step] theorem var_eq_entity_uid_spec (v : types.RequestVar) (u : types.Uid) :
    policy.var_eq_entity_uid v u ⦃ r => xsz r = 1 ⦄ := by
  unfold policy.var_eq_entity_uid; step*; simp [xsz, *]

@[step] theorem var_in_entity_uid_spec (v : types.RequestVar) (u : types.Uid) :
    policy.var_in_entity_uid v u ⦃ r => xsz r = 1 ⦄ := by
  unfold policy.var_in_entity_uid; step*; simp [xsz, *]

@[step] theorem var_is_entity_type_spec (v : types.RequestVar) (n : types.Name) :
    policy.var_is_entity_type v n ⦃ r => xsz r = 1 ⦄ := by
  unfold policy.var_is_entity_type; step*; simp [xsz, *]

@[step] theorem scope_to_expr_spec (s : types.Scope) (v : types.RequestVar) :
    policy.scope_to_expr s v ⦃ r => xsz r = scopeSz s ⦄ := by
  unfold policy.scope_to_expr
  cases s <;> simp only [scopeSz] <;> step* <;> simp [xsz, *]

@[step] theorem principal_scope_to_expr_spec (s : types.Scope) :
    policy.principal_scope_to_expr s ⦃ r => xsz r = scopeSz s ⦄ := by
  unfold policy.principal_scope_to_expr; step*

@[step] theorem resource_scope_to_expr_spec (s : types.Scope) :
    policy.resource_scope_to_expr s ⦃ r => xsz r = scopeSz s ⦄ := by
  unfold policy.resource_scope_to_expr; step*

theorem xsum_append (a b : List types.Expr) : xsum (a ++ b) = xsum a + xsum b := by
  induction a with
  | nil => simp [xsum]
  | cons x a ih => simp [xsum, ih]; omega

/-- Every item of the result is a literal; the loop pushes one literal per uid. -/
theorem uid_lits_loop_spec (es : alloc.vec.Vec types.Uid) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Expr) (i : Usize), es.val.length - i.val = n →
      i.val ≤ es.val.length → out.val.length = i.val → xsum out.val = out.val.length →
      policy.uid_lits_loop es out i ⦃ r =>
        r.val.length = es.val.length ∧ xsum r.val = r.val.length ⦄ := by
  have := vec_len_le es
  clear uid_lits_loop_spec
  intro n
  induction n with
  | zero =>
    intro out i hn hi ho hx
    rw [policy.uid_lits_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len es := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]; omega
  | succ n ih =>
    intro out i hn hi ho hx
    rw [policy.uid_lits_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len es := by rw [usize_lt_len]; omega
    have hlt' : i.val < es.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok, clone_uid_total, Std.bind_ok]
    obtain ⟨o1, ho1, eo1⟩ := push_ok out (types.Expr.Lit (types.Prim.Uid es.val[i.val])) (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rw [ho1, Std.bind_ok, hi1, Std.bind_ok]
    refine ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega) ?_
    rw [eo1, xsum_append]; simp [xsum, xsz]; omega

@[step] theorem uid_lits_spec (es : alloc.vec.Vec types.Uid) :
    policy.uid_lits es ⦃ r => r.val.length = es.val.length ∧ xsum r.val = r.val.length ⦄ := by
  unfold policy.uid_lits
  exact uid_lits_loop_spec es _ _ 0#usize rfl (by simp) (by simp) (by simp [xsum])

@[step] theorem action_scope_to_expr_spec (s : types.ActionScope) :
    policy.action_scope_to_expr s ⦃ r => xsz r = actionSz s ⦄ := by
  unfold policy.action_scope_to_expr
  cases s with
  | ActionScope s1 => simp only [actionSz]; step*
  | ActionInAny es =>
    simp only [actionSz]
    step*
    rename_i hl hx
    simp [xsz, xvsz_eq, *]

@[step] theorem condition_to_expr_spec (c : types.Condition) :
    policy.condition_to_expr c ⦃ r => xsz r = condSz c ⦄ := by
  unfold policy.condition_to_expr condSz
  cases c.kind <;> step* <;> simp [xsz, *]

theorem csum_append_last (cs : List types.Condition) (c : types.Condition) :
    csum (cs ++ [c]) = csum cs + condSz c + 1 := by
  induction cs with
  | nil => simp [csum]
  | cons d cs ih => simp [csum, ih]; omega

theorem conditions_to_expr_loop_spec (cs : alloc.vec.Vec types.Condition) :
    ∀ (n : Nat) (acc : types.Expr) (i : Usize), i.val = n → i.val < cs.val.length →
      policy.conditions_to_expr_loop cs acc i ⦃ r =>
        xsz r = xsz acc + csum (cs.val.take i.val) ⦄ := by
  have := vec_len_le cs
  clear conditions_to_expr_loop_spec
  intro n
  induction n with
  | zero =>
    intro acc i hn hi
    rw [policy.conditions_to_expr_loop.eq_1]
    have : ¬ i > 0#usize := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : i.val = 0 := hn
    simp [this, csum]
  | succ n ih =>
    intro acc i hn hi
    rw [policy.conditions_to_expr_loop.eq_1]
    have hgt : i > 0#usize := by scalar_tac
    simp only [hgt, ↓reduceIte]
    obtain ⟨i1, hi1, ei1⟩ : ∃ j, i - 1#usize = ok j ∧ j.val = i.val - 1 :=
      spec_ok_exists (UScalar.sub_spec (x := i) (y := 1#usize) (by scalar_tac)) |>.imp
        fun j ⟨h, e⟩ => ⟨h, by simp at e; omega⟩
    have hlt : i1.val < cs.val.length := by omega
    rw [hi1, Std.bind_ok, index_ok _ _ hlt, Std.bind_ok]
    obtain ⟨e, he, ee⟩ := spec_ok_exists (condition_to_expr_spec cs.val[i1.val])
    rw [he, Std.bind_ok, rc_new_bind, rc_new_bind]
    refine WP.spec_mono (ih _ i1 (by omega) hlt) ?_
    intro r hr
    rw [hr]
    have : cs.val.take i.val = cs.val.take i1.val ++ [cs.val[i1.val]] := by
      rw [show i.val = i1.val + 1 by omega, List.take_add_one]; simp [hlt]
    rw [this, csum_append_last]
    simp only [xsz]; omega

@[step] theorem conditions_to_expr_spec (cs : alloc.vec.Vec types.Condition) :
    policy.conditions_to_expr cs ⦃ r => xsz r = condsSz cs.val ⦄ := by
  unfold policy.conditions_to_expr
  have := vec_len_le cs
  by_cases h0 : alloc.vec.Vec.len cs = 0#usize
  · simp only [h0, ↓reduceIte]
    have : cs.val = [] := by
      have : cs.val.length = 0 := by
        have := congrArg (fun x : Usize => x.val) h0; simpa [alloc.vec.Vec.len] using this
      exact List.length_eq_zero_iff.mp this
    rw [WP.spec_ok]; simp [xsz, condsSz, csum, this]
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < cs.val.length := by
      by_contra hc
      apply h0; apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len]; exact List.length_eq_zero_iff.mp (by omega)
    obtain ⟨i2, hi2, ei2⟩ : ∃ j, alloc.vec.Vec.len cs - 1#usize = ok j ∧ j.val = cs.val.length - 1 :=
      spec_ok_exists (UScalar.sub_spec (x := alloc.vec.Vec.len cs) (y := 1#usize)
        (by simp [alloc.vec.Vec.len]; omega)) |>.imp fun j ⟨h, e⟩ => ⟨h, by simp [alloc.vec.Vec.len] at e; omega⟩
    have hlt : i2.val < cs.val.length := by omega
    rw [hi2, Std.bind_ok, index_ok _ _ hlt, Std.bind_ok]
    obtain ⟨e, he, ee⟩ := spec_ok_exists (condition_to_expr_spec cs.val[i2.val])
    rw [he, Std.bind_ok, Std.bind_ok]
    refine WP.spec_mono (conditions_to_expr_loop_spec cs _ _ i2 rfl hlt) ?_
    intro r hr
    rw [hr, ee]
    have : cs.val = cs.val.take i2.val ++ [cs.val[i2.val]] := by
      conv_lhs => rw [← List.take_length (l := cs.val)]
      rw [show cs.val.length = i2.val + 1 by omega, List.take_add_one]; simp [hlt]
    rw [condsSz]
    conv_rhs => rw [this, csum_append_last]
    omega

/-- The expression of a policy has the size `polMeas p`, which is computed from the fields. -/
@[step] theorem policy_to_expr_size (p : types.Policy) :
    policy.policy_to_expr p ⦃ x => xsz x = polMeas p ⦄ := by
  unfold policy.policy_to_expr
  step*
  simp [xsz, polMeas, *]

/-! ## The measure -/

/-- The number that the typing pass needs to stay below `Usize.max`: the number of environments
of the schema, and the size of the expression of each policy. -/
def typingMeas (ps : List types.Policy) (s : types.Schema) : Nat :=
  max (envCount s.acts.val) (ps.foldr (fun p m => max (polMeas p) m) 0)

/-- The same number on the Lean inputs. -/
def typingMeasL (ps : List Cedar.Spec.Policy) (s : Cedar.Validation.Schema) : Nat :=
  max s.environments.length (ps.foldr (fun p m => max (exprMeas p.toExpr) m) 0)

/-- The hypothesis of the typing theorems, on the Lean inputs. -/
abbrev TypingFits (ps : List Cedar.Spec.Policy) (s : Cedar.Validation.Schema) : Prop :=
  typingMeasL ps s ≤ Usize.max

theorem foldr_max_eq {α β : Type} (R : α → β → Prop) (f : α → Nat) (g : β → Nat)
    (hfg : ∀ a b, R a b → f a = g b) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
      l.foldr (fun p m => max (f p) m) 0 = l'.foldr (fun p m => max (g p) m) 0
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [List.foldr_cons, hfg _ _ h, foldr_max_eq R f g hfg hs]

theorem foldr_max_le {α : Type} (f : α → Nat) (B : Nat) (l : List α) :
    l.foldr (fun p m => max (f p) m) 0 ≤ B ↔ ∀ p ∈ l, f p ≤ B := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih]

/-- On related inputs the two measures agree. -/
theorem typingMeas_eq {ps : List types.Policy} {ps' : List Cedar.Spec.Policy}
    (hp : List.Forall₂ RPolicy ps ps') {s : types.Schema} {s' : Cedar.Validation.Schema}
    (hs : RSchema s s') : typingMeas ps s = typingMeasL ps' s' := by
  unfold typingMeas typingMeasL
  rw [envCount_eq hs, foldr_max_eq RPolicy polMeas (fun p' => exprMeas p'.toExpr) ?_ hp]
  intro p p' h
  obtain ⟨e, he, hx⟩ := spec_ok_exists (policy_to_expr_size p)
  rw [← hx]; exact xsz_rel (policy_to_expr_rel h he)

end CedarcProofs
