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
import CedarcProofs.Total.Prog
import CedarcProofs.Clone

/-!
# Totality of the equality functions

`eq.rs`: every equality function returns, with no bound: they compare, and the loops only read.
The functions on expressions and types recurse on the first argument, by the sizes `esz` and
`tsz` of `Clone.lean`.
-/
open Aeneas Aeneas.Std Result
open Aeneas.Data.ListN
namespace CedarcProofs
open cedarc_kernel

theorem uids_eq_loop_tot (a b : alloc.vec.Vec types.Uid) (hl : a.val.length = b.val.length) :
    ∀ (n : Nat) (i : Usize), a.val.length - i.val = n → eq.uids_eq_loop a b i ⦃ _ => True ⦄ := by
  have := vec_len_le a
  clear uids_eq_loop_tot
  intro n
  induction n with
  | zero => intro i hn; rw [eq.uids_eq_loop.eq_1]; tot3
  | succ n ih => intro i hn; rw [eq.uids_eq_loop.eq_1]; tot3

@[step] theorem uids_eq_spec (a b : alloc.vec.Vec types.Uid) : eq.uids_eq a b ⦃ _ => True ⦄ := by
  unfold eq.uids_eq
  by_cases h : alloc.vec.Vec.len a != alloc.vec.Vec.len b
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have : a.val.length = b.val.length := by
      simp [alloc.vec.Vec.len] at h; exact h
    exact uids_eq_loop_tot a b this _ 0#usize rfl

@[step] theorem prim_eq_spec (a b : types.Prim) : eq.prim_eq a b ⦃ _ => True ⦄ := by
  unfold eq.prim_eq; cases a <;> cases b <;> tot2

@[step] theorem var_eq_spec (a b : types.RequestVar) : eq.var_eq a b ⦃ _ => True ⦄ := by
  unfold eq.var_eq; cases a <;> cases b <;> simp

@[step] theorem pat_elem_eq_spec (a b : types.LikePatElem) : eq.pat_elem_eq a b ⦃ _ => True ⦄ := by
  unfold eq.pat_elem_eq; cases a <;> cases b <;> simp

@[step] theorem bt_eq_spec (a b : types.BoolType) : eq.bt_eq a b ⦃ _ => True ⦄ := by
  unfold eq.bt_eq; cases a <;> cases b <;> simp

@[step] theorem ext_eq_spec (a b : types.ExtType) : eq.ext_eq a b ⦃ _ => True ⦄ := by
  unfold eq.ext_eq; cases a <;> cases b <;> simp

@[step] theorem opt_u8_eq_spec (a b : Option Std.U8) : eq.opt_u8_eq a b ⦃ _ => True ⦄ := by
  unfold eq.opt_u8_eq; cases a <;> cases b <;> simp

theorem names_eq_loop_tot (a b : alloc.vec.Vec types.Name) (hl : a.val.length = b.val.length) :
    ∀ (n : Nat) (i : Usize), a.val.length - i.val = n → eq.names_eq_loop a b i ⦃ _ => True ⦄ := by
  have := vec_len_le a
  clear names_eq_loop_tot
  intro n
  induction n with
  | zero => intro i hn; rw [eq.names_eq_loop.eq_1]; tot3
  | succ n ih => intro i hn; rw [eq.names_eq_loop.eq_1]; tot3

@[step] theorem names_eq_spec_art (a b : alloc.vec.Vec types.Name) : eq.names_eq a b ⦃ _ => True ⦄ := by
  unfold eq.names_eq
  by_cases h : alloc.vec.Vec.len a != alloc.vec.Vec.len b
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have : a.val.length = b.val.length := by
      simp [alloc.vec.Vec.len] at h; exact h
    exact names_eq_loop_tot a b this _ 0#usize rfl

theorem pattern_eq_loop_tot (a b : alloc.vec.Vec types.LikePatElem) (hl : a.val.length = b.val.length) :
    ∀ (n : Nat) (i : Usize), a.val.length - i.val = n → eq.pattern_eq_loop a b i ⦃ _ => True ⦄ := by
  have := vec_len_le a
  clear pattern_eq_loop_tot
  intro n
  induction n with
  | zero => intro i hn; rw [eq.pattern_eq_loop.eq_1]; tot3
  | succ n ih => intro i hn; rw [eq.pattern_eq_loop.eq_1]; tot3

@[step] theorem pattern_eq_spec (a b : alloc.vec.Vec types.LikePatElem) : eq.pattern_eq a b ⦃ _ => True ⦄ := by
  unfold eq.pattern_eq
  by_cases h : alloc.vec.Vec.len a != alloc.vec.Vec.len b
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have : a.val.length = b.val.length := by
      simp [alloc.vec.Vec.len] at h; exact h
    exact pattern_eq_loop_tot a b this _ 0#usize rfl

@[step] theorem unary_op_eq_spec (a b : types.UnaryOp) : eq.unary_op_eq a b ⦃ _ => True ⦄ := by
  unfold eq.unary_op_eq; cases a <;> cases b <;> tot2

@[step] theorem binary_op_eq_spec (a b : types.BinaryOp) : eq.binary_op_eq a b ⦃ _ => True ⦄ := by
  unfold eq.binary_op_eq; cases a <;> cases b <;> simp

@[step] theorem ext_fun_eq_spec (a b : types.ExtFun) : eq.ext_fun_eq a b ⦃ _ => True ⦄ := by
  unfold eq.ext_fun_eq; cases a <;> cases b <;> simp

@[step] theorem ip_net_eq_spec (a b : cedar_common_kernel.ext.ipaddr.IpNet) :
    eq.ip_net_eq a b ⦃ _ => True ⦄ := by
  unfold eq.ip_net_eq; cases a <;> cases b <;> tot2

@[step] theorem lit_eq_spec (a b : bytecode.Lit) : eq.lit_eq a b ⦃ _ => True ⦄ := by
  unfold eq.lit_eq; cases a <;> cases b <;> tot2

section
variable (n : Nat) (ih : ∀ a b : types.Expr, esz a < n → eq.expr_eq a b ⦃ _ => True ⦄)
include ih

theorem exprs_eq_loop_tot (a b : alloc.vec.Vec types.Expr) (hl : a.val.length = b.val.length)
    (hx : ∀ j (hj : j < a.val.length), esz a.val[j] < n) :
    ∀ (m : Nat) (i : Usize), a.val.length - i.val = m → eq.exprs_eq_loop a b i ⦃ _ => True ⦄ := by
  have := vec_len_le a
  clear exprs_eq_loop_tot
  intro m
  induction m with
  | zero =>
    intro i hm
    rw [eq.exprs_eq_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len a := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ m ihm =>
    intro i hm
    rw [eq.exprs_eq_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len a := by rw [usize_lt_len]; omega
    have hlt' : i.val < a.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok, index_ok _ _ (by omega), Std.bind_ok]
    obtain ⟨b1, hb1, -⟩ := spec_ok_exists (ih a.val[i.val] b.val[i.val] (hx i.val hlt'))
    rw [hb1, Std.bind_ok]
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    · simp only [↓reduceIte]
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      rw [hi1, Std.bind_ok]
      exact ihm i1 (by omega)

theorem exprs_eq_tot (a b : alloc.vec.Vec types.Expr)
    (hx : ∀ j (hj : j < a.val.length), esz a.val[j] < n) : eq.exprs_eq a b ⦃ _ => True ⦄ := by
  unfold eq.exprs_eq
  by_cases h : alloc.vec.Vec.len a != alloc.vec.Vec.len b
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hl : a.val.length = b.val.length := by
      simp [alloc.vec.Vec.len] at h; exact h
    exact exprs_eq_loop_tot n ih a b hl hx _ 0#usize rfl

theorem attr_exprs_eq_loop_tot (a b : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Expr))
    (hl : a.val.length = b.val.length) (hx : ∀ j (hj : j < a.val.length), esz a.val[j].2 < n) :
    ∀ (m : Nat) (i : Usize), a.val.length - i.val = m →
      eq.attr_exprs_eq_loop a b i ⦃ _ => True ⦄ := by
  have := vec_len_le a
  clear attr_exprs_eq_loop_tot
  intro m
  induction m with
  | zero =>
    intro i hm
    rw [eq.attr_exprs_eq_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len a := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ m ihm =>
    intro i hm
    rw [eq.attr_exprs_eq_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len a := by rw [usize_lt_len]; omega
    have hlt' : i.val < a.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok, index_ok _ _ (by omega), Std.bind_ok]
    have hxi := hx i.val hlt'
    generalize a.val[i.val] = p at hxi ⊢
    generalize b.val[i.val] = q
    obtain ⟨pv, pe⟩ := p
    obtain ⟨qv, qe⟩ := q
    show (do
      let b1 ← eq.attr_expr_eq (pv, pe) (qv, qe)
      if b1 then
        let i2 ← i + 1#usize
        eq.attr_exprs_eq_loop a b i2
      else ok false) ⦃ _ ⦄
    have hp : eq.attr_expr_eq (pv, pe) (qv, qe) ⦃ _ => True ⦄ := by
      unfold eq.attr_expr_eq
      obtain ⟨c, hc, -⟩ := spec_ok_exists (bytes_eq_spec pv qv)
      show (do let b ← eq.bytes_eq pv qv; if b then eq.expr_eq pe qe else ok false) ⦃ _ ⦄
      rw [hc, Std.bind_ok]
      cases c
      · simp
      · simp only [↓reduceIte]; exact ih pe qe hxi
    obtain ⟨b1, hb1, -⟩ := spec_ok_exists hp
    rw [hb1, Std.bind_ok]
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    · simp only [↓reduceIte]
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      rw [hi1, Std.bind_ok]
      exact ihm i1 (by omega)

theorem attr_exprs_eq_tot (a b : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Expr))
    (hx : ∀ j (hj : j < a.val.length), esz a.val[j].2 < n) :
    eq.attr_exprs_eq a b ⦃ _ => True ⦄ := by
  unfold eq.attr_exprs_eq
  by_cases h : alloc.vec.Vec.len a != alloc.vec.Vec.len b
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hl : a.val.length = b.val.length := by
      simp [alloc.vec.Vec.len] at h; exact h
    exact attr_exprs_eq_loop_tot n ih a b hl hx _ 0#usize rfl

end

theorem rc_deref_eq {T : Type} (A : Type) (x : alloc.rc.Rc T) :
    alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref A x = ok x := by
  simp [alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref]

theorem expr_eq_tot (n : Nat) : ∀ (a b : types.Expr), esz a < n → eq.expr_eq a b ⦃ _ => True ⦄ := by
  clear expr_eq_tot
  induction n with
  | zero => intro a b h; omega
  | succ n ih =>
    intro a b hn
    rw [eq.expr_eq.eq_def]
    cases a <;> cases b <;> try (simp; done)
    case Lit.Lit x y => dsimp only; exact prim_eq_spec x y
    case Var.Var x y => dsimp only; exact var_eq_spec x y
    case Set.Set xs ys =>
      dsimp only
      exact exprs_eq_tot n ih xs ys (fun j hj => by have := evsz_get xs j hj; simp only [esz] at hn; omega)
    case Record.Record xs ys =>
      dsimp only
      exact attr_exprs_eq_tot n ih xs ys (fun j hj => by have := avsz_get xs j hj; simp only [esz] at hn; omega)
    case Call.Call f xs g ys =>
      dsimp only
      simp only [esz] at hn
      obtain ⟨c, hc, -⟩ := spec_ok_exists (ext_fun_eq_spec f g)
      rw [hc, Std.bind_ok]
      cases c
      · simp
      · simp only [↓reduceIte]
        exact exprs_eq_tot n ih xs ys (fun j hj => by have := evsz_get xs j hj; omega)
    all_goals (dsimp only; simp only [esz] at hn; simp only [rc_deref_eq, Std.bind_ok]; tot2)

@[step] theorem expr_eq_spec (a b : types.Expr) : eq.expr_eq a b ⦃ _ => True ⦄ :=
  expr_eq_tot (esz a + 1) a b (by omega)

@[step] theorem key_eq_spec (a b : types.Key) : eq.key_eq a b ⦃ _ => True ⦄ := by
  unfold eq.key_eq; cases a <;> cases b <;> tot2

@[step] theorem cap_eq_spec (a b : types.Cap) : eq.cap_eq a b ⦃ _ => True ⦄ := by
  unfold eq.cap_eq; tot2

@[step] theorem read_eq_spec (a b : types.Read) : eq.read_eq a b ⦃ _ => True ⦄ := by
  unfold eq.read_eq; tot2

end CedarcProofs
