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

import KernelProofs.Restrict
import KernelProofs.Validate
import CedarcSpec.Exec.Normalize

/-!
# The re-association of conditions

Refinement of `kernel/src/normalize.rs` against `CedarcSpec/Exec/Normalize.lean`, the part on
expressions (40-121): `costE`, `worthE`, `leftPathE`, `candE`, `shareIdx`, `spineE`, `foldAnd`,
`conjAny`, `rassocAt`, `rassocBody` and `rassocPolicy`. A list of conjuncts
`(spineE b).1 :: (spineE b).2` is one Rust vector (`spine_list`); a suffix of it is the vector
and the index it starts at, and is related to `L.drop i`. A function that returns
`Err Overflow` (a cost sum that does not fit in a `usize`) is outside these statements, which
all start from `= ok (.Ok r)`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open cedarc_kernel.normalize

namespace KernelProofs

open Cedarc

theorem usize_val_1 : (1#usize : Usize).val = 1 := rfl
theorem usize_val_2 : (2#usize : Usize).val = 2 := rfl
theorem usize_val_3 : (3#usize : Usize).val = 3 := rfl
theorem usize_val_4 : (4#usize : Usize).val = 4 := rfl

/-! ### `costE` -/

theorem cost_e_rel_n : ∀ (n : Nat) (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr},
    RExpr x x' → ∀ {k}, cost_e x = ok (.Ok k) → k.val = Normalize.costE x'
  | 0, _, h, _, _, _, _ => by omega
  | n + 1, x, hn, x', hx, k, h => by
    have h1 : ∀ (m : Usize) (a : cedarc_kernel.types.Expr) (a' : Expr), esz a < n → RExpr a a' →
        ∀ {r}, cost_plus m a = ok (.Ok r) → r.val = m.val + Normalize.costE a' := by
      intro m a a' hs ha r h
      rw [cost_plus.eq_def] at h
      obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h
      cases r0 with
      | Ok k' =>
        rcases add_nat_ok h2 with ⟨m1, hm, hmv⟩ | hm
        · simp only [core.result.Result.Ok.injEq] at hm; subst hm
          rw [hmv, cost_e_rel_n n a hs ha hr0]
        · cases hm
      | Err _ => simp at h2
    have h2 : ∀ (m : Usize) (a b : cedarc_kernel.types.Expr) (a' b' : Expr), esz a < n → esz b < n →
        RExpr a a' → RExpr b b' → ∀ {r}, cost_plus2 m a b = ok (.Ok r) →
        r.val = m.val + Normalize.costE a' + Normalize.costE b' := by
      intro m a b a' b' hsa hsb ha hb r h
      rw [cost_plus2.eq_def] at h
      obtain ⟨r0, hr0, h3⟩ := bind_eq_ok h
      cases r0 with
      | Ok k' => rw [h1 _ b b' hsb hb h3, h1 m a a' hsa ha hr0]
      | Err _ => simp at h3
    have hga : ∀ (a : cedarc_kernel.types.Expr) (a' : Expr) (s' : Attr), esz a < n → RExpr a a' →
        ∀ {r}, cost_get_attr a = ok (.Ok r) → r.val = Normalize.costE (.getAttr a' s') := by
      intro a a' s' hs ha r h
      rw [cost_get_attr.eq_def] at h
      cases a with
      | Var v =>
        cases a' <;> simp only [RExpr] at ha
        subst ha
        cases v with
        | Context =>
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
          simp [absVar, Normalize.costE]
        | Principal =>
          rw [h1 _ _ (.var .principal) hs (by simp [RExpr, absVar]) h]
          simp [absVar, Normalize.costE]
        | Action =>
          rw [h1 _ _ (.var .action) hs (by simp [RExpr, absVar]) h]
          simp [absVar, Normalize.costE]
        | Resource =>
          rw [h1 _ _ (.var .resource) hs (by simp [RExpr, absVar]) h]
          simp [absVar, Normalize.costE]
      | _ =>
        rw [h1 _ _ _ hs ha h]
        cases a' <;> simp only [RExpr] at ha <;> simp [Normalize.costE] <;> omega
    have hlist : ∀ (xs : alloc.vec.Vec cedarc_kernel.types.Expr) (xs' : List Expr),
        evsz xs < n → RExprs xs.val xs' → ∀ {r}, cost_e_list xs = ok (.Ok r) →
        r.val = Normalize.costEList xs' := by
      intro xs xs' hs hxs r h
      rw [RExprs_iff] at hxs
      have hlen := hxs.length_eq
      have key : ∀ (m : Nat) (acc i : Usize) {r}, xs.val.length - i.val = m →
          cost_e_list_loop xs acc i = ok (.Ok r) →
          r.val = acc.val + Normalize.costEList (xs'.drop i.val) := by
        intro m
        induction m with
        | zero =>
          intro acc i r hm h
          rw [cost_e_list_loop.eq_1] at h
          split at h
          · rename_i hi; rw [usize_lt_len] at hi; omega
          · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
            rw [List.drop_eq_nil_of_le (by omega)]; simp [Normalize.costEList]
        | succ m ih =>
          intro acc i r hm h
          rw [cost_e_list_loop.eq_1] at h
          split at h
          · rename_i hi; rw [usize_lt_len] at hi
            obtain ⟨y, hy, h2⟩ := bind_eq_ok h
            obtain ⟨_, rfl⟩ := index_eq_ok hy
            obtain ⟨r1, hr1, h3⟩ := bind_eq_ok h2
            have hil : i.val < xs'.length := by omega
            cases r1 with
            | Ok k =>
              obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
              have ec := hxs.get hi hil
              simp only [List.get_eq_getElem] at ec
              have e1 := h1 acc _ _ (by have := evsz_get xs i.val hi; omega) ec hr1
              have e2 := ih k i1 (by have := add1_eq_ok hi1; omega) h4
              rw [add1_eq_ok hi1] at e2
              rw [e2, e1, List.drop_eq_getElem_cons hil]
              simp only [Normalize.costEList]; omega
            | Err _ => simp at h3
          · rename_i hi; rw [usize_lt_len] at hi; omega
      rw [cost_e_list.eq_1] at h
      simpa using key _ 0#usize 0#usize rfl h
    have hrec : ∀ (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr))
        (axs' : List (Attr × Expr)), avsz axs < n → RAttrExprs axs.val axs' → ∀ {r},
        cost_e_rec axs = ok (.Ok r) → r.val = Normalize.costERec axs' := by
      intro xs xs' hs hxs r h
      rw [RAttrExprs_iff] at hxs
      have hlen := hxs.length_eq
      have key : ∀ (m : Nat) (acc i : Usize) {r}, xs.val.length - i.val = m →
          cost_e_rec_loop xs acc i = ok (.Ok r) →
          r.val = acc.val + Normalize.costERec (xs'.drop i.val) := by
        intro m
        induction m with
        | zero =>
          intro acc i r hm h
          rw [cost_e_rec_loop.eq_1] at h
          split at h
          · rename_i hi; rw [usize_lt_len] at hi; omega
          · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
            rw [List.drop_eq_nil_of_le (by omega)]; simp [Normalize.costERec]
        | succ m ih =>
          intro acc i r hm h
          rw [cost_e_rec_loop.eq_1] at h
          split at h
          · rename_i hi; rw [usize_lt_len] at hi
            obtain ⟨y, hy, h2⟩ := bind_eq_ok h
            obtain ⟨_, rfl⟩ := index_eq_ok hy
            obtain ⟨r1, hr1, h3⟩ := bind_eq_ok h2
            have hil : i.val < xs'.length := by omega
            cases r1 with
            | Ok k =>
              obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
              have ec := hxs.get hi hil
              simp only [List.get_eq_getElem] at ec
              have e1 := h1 acc _ _ (by have := avsz_get xs i.val hi; omega) ec.2 hr1
              have e2 := ih k i1 (by have := add1_eq_ok hi1; omega) h4
              rw [add1_eq_ok hi1] at e2
              rw [e2, e1, List.drop_eq_getElem_cons hil]
              simp only [Normalize.costERec]; omega
            | Err _ => simp at h3
          · rename_i hi; rw [usize_lt_len] at hi; omega
      rw [cost_e_rec.eq_1] at h
      simpa using key _ 0#usize 0#usize rfl h
    rw [cost_e.eq_def] at h
    cases x with
    | Lit p =>
      cases x' <;> simp only [RExpr] at hx
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      simp [Normalize.costE]
    | Var v =>
      cases x' <;> simp only [RExpr] at hx
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      simp [Normalize.costE]
    | Ite a b c =>
      cases x' <;> simp only [RExpr] at hx
      try simp only [deref_bind] at h
      simp only [esz] at hn
      obtain ⟨r1, hr1, h4⟩ := bind_eq_ok h
      cases r1 with
      | Ok k1 =>
        rw [h1 _ _ _ (by omega) hx.2.2 h4, h2 _ _ _ _ _ (by omega) (by omega) hx.1 hx.2.1 hr1]
        simp only [Normalize.costE, usize_val_1]
      | Err _ => simp at h4
    | And a b =>
      cases x' <;> simp only [RExpr] at hx
      try simp only [deref_bind] at h
      simp only [esz] at hn
      rw [h2 _ _ _ _ _ (by omega) (by omega) hx.1 hx.2 h]
      simp only [Normalize.costE, usize_val_1]
    | Or a b =>
      cases x' <;> simp only [RExpr] at hx
      try simp only [deref_bind] at h
      simp only [esz] at hn
      rw [h2 _ _ _ _ _ (by omega) (by omega) hx.1 hx.2 h]
      simp only [Normalize.costE, usize_val_1]
    | BinaryApp o a b =>
      cases x' <;> simp only [RExpr] at hx
      try simp only [deref_bind] at h
      simp only [esz] at hn
      rw [h2 _ _ _ _ _ (by omega) (by omega) hx.2.1 hx.2.2 h]
      simp only [Normalize.costE, usize_val_1]
    | UnaryApp o a =>
      cases x' <;> simp only [RExpr] at hx
      try simp only [deref_bind] at h
      simp only [esz] at hn
      rw [h1 _ _ _ (by omega) hx.2 h]
      simp only [Normalize.costE, usize_val_1]
    | GetAttr a s =>
      cases x' <;> simp only [RExpr] at hx
      try simp only [deref_bind] at h
      simp only [esz] at hn
      exact hga _ _ _ (by omega) hx.1 h
    | HasAttr a s =>
      cases x' <;> simp only [RExpr] at hx
      try simp only [deref_bind] at h
      simp only [esz] at hn
      rw [h1 _ _ _ (by omega) hx.1 h]
      simp only [Normalize.costE, usize_val_2]; omega
    | ExtHasAttr a s l =>
      cases x' <;> simp only [RExpr] at hx
      try simp only [deref_bind] at h
      simp only [esz] at hn
      rw [h1 _ _ _ (by omega) hx.1 h]
      simp only [Normalize.costE, usize_val_2]; omega
    | Set xs =>
      cases x' <;> simp only [RExpr] at hx
      simp only [esz] at hn
      obtain ⟨r1, hr1, h4⟩ := bind_eq_ok h
      cases r1 with
      | Ok k1 =>
        rcases add_nat_ok h4 with ⟨m, hm, hmv⟩ | hm
        · simp only [core.result.Result.Ok.injEq] at hm; subst hm
          rw [hmv, hlist _ _ (by omega) hx hr1]; simp only [Normalize.costE, usize_val_1]
        · cases hm
      | Err _ => simp at h4
    | Call f xs =>
      cases x' <;> simp only [RExpr] at hx
      simp only [esz] at hn
      obtain ⟨r1, hr1, h4⟩ := bind_eq_ok h
      cases r1 with
      | Ok k1 =>
        rcases add_nat_ok h4 with ⟨m, hm, hmv⟩ | hm
        · simp only [core.result.Result.Ok.injEq] at hm; subst hm
          rw [hmv, hlist _ _ (by omega) hx.2 hr1]; simp only [Normalize.costE, usize_val_1]
        · cases hm
      | Err _ => simp at h4
    | Record axs =>
      cases x' <;> simp only [RExpr] at hx
      simp only [esz] at hn
      obtain ⟨r1, hr1, h4⟩ := bind_eq_ok h
      cases r1 with
      | Ok k1 =>
        rcases add_nat_ok h4 with ⟨m, hm, hmv⟩ | hm
        · simp only [core.result.Result.Ok.injEq] at hm; subst hm
          rw [hmv, hrec _ _ (by omega) hx hr1]; simp only [Normalize.costE, usize_val_1]
        · cases hm
      | Err _ => simp at h4

theorem cost_e_rel {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {k}
    (h : cost_e x = ok (.Ok k)) : k.val = Normalize.costE x' :=
  cost_e_rel_n (esz x + 1) x (by omega) hx h

/-! ### `worthE` and the leftmost path -/

theorem worth_e_rel {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {b}
    (h : worth_e x = ok b) : b = Normalize.worthE x' := by
  unfold worth_e at h
  cases x <;> cases x' <;> simp only [RExpr] at hx <;>
    simp only [Result.ok.injEq] at h <;> subst h <;> simp [Normalize.worthE]

theorem left_child_e_rel {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {o}
    (h : left_child_e x = ok o) :
    (o = none ∧ Normalize.leftPathE x' = []) ∨
    (∃ a a', o = some a ∧ esz a < esz x ∧ RExpr a a' ∧
      Normalize.leftPathE x' = a' :: Normalize.leftPathE a') := by
  cases x with
  | Lit p =>
    dsimp only [left_child_e] at h
    try simp only [deref_bind, rc_clone_bind, rc_new_bind] at h
    cases x' <;> simp only [RExpr] at hx
    simp only [Result.ok.injEq] at h; subst h; left; exact ⟨rfl, by simp [Normalize.leftPathE]⟩
  | Var v =>
    dsimp only [left_child_e] at h
    try simp only [deref_bind, rc_clone_bind, rc_new_bind] at h
    cases x' <;> simp only [RExpr] at hx
    simp only [Result.ok.injEq] at h; subst h; left; exact ⟨rfl, by simp [Normalize.leftPathE]⟩
  | Ite a b c =>
    dsimp only [left_child_e] at h
    try simp only [deref_bind, rc_clone_bind, rc_new_bind] at h
    cases x' <;> simp only [RExpr] at hx
    simp only [Result.ok.injEq] at h; subst h
    right; exact ⟨_, _, rfl, by simp only [esz]; omega, hx.1, by simp [Normalize.leftPathE]⟩
  | And a b =>
    dsimp only [left_child_e] at h
    try simp only [deref_bind, rc_clone_bind, rc_new_bind] at h
    cases x' <;> simp only [RExpr] at hx
    simp only [Result.ok.injEq] at h; subst h
    right; exact ⟨_, _, rfl, by simp only [esz]; omega, hx.1, by simp [Normalize.leftPathE]⟩
  | Or a b =>
    dsimp only [left_child_e] at h
    try simp only [deref_bind, rc_clone_bind, rc_new_bind] at h
    cases x' <;> simp only [RExpr] at hx
    simp only [Result.ok.injEq] at h; subst h
    right; exact ⟨_, _, rfl, by simp only [esz]; omega, hx.1, by simp [Normalize.leftPathE]⟩
  | UnaryApp o a =>
    dsimp only [left_child_e] at h
    try simp only [deref_bind, rc_clone_bind, rc_new_bind] at h
    cases x' <;> simp only [RExpr] at hx
    simp only [Result.ok.injEq] at h; subst h
    right; exact ⟨_, _, rfl, by simp only [esz]; omega, hx.2, by simp [Normalize.leftPathE]⟩
  | BinaryApp o a b =>
    dsimp only [left_child_e] at h
    try simp only [deref_bind, rc_clone_bind, rc_new_bind] at h
    cases x' <;> simp only [RExpr] at hx
    simp only [Result.ok.injEq] at h; subst h
    right; exact ⟨_, _, rfl, by simp only [esz]; omega, hx.2.1, by simp [Normalize.leftPathE]⟩
  | GetAttr a s =>
    dsimp only [left_child_e] at h
    try simp only [deref_bind, rc_clone_bind, rc_new_bind] at h
    cases x' <;> simp only [RExpr] at hx
    simp only [Result.ok.injEq] at h; subst h
    right; exact ⟨_, _, rfl, by simp only [esz]; omega, hx.1, by simp [Normalize.leftPathE]⟩
  | HasAttr a s =>
    dsimp only [left_child_e] at h
    try simp only [deref_bind, rc_clone_bind, rc_new_bind] at h
    cases x' <;> simp only [RExpr] at hx
    simp only [Result.ok.injEq] at h; subst h
    right; exact ⟨_, _, rfl, by simp only [esz]; omega, hx.1, by simp [Normalize.leftPathE]⟩
  | ExtHasAttr a s l =>
    dsimp only [left_child_e] at h
    try simp only [deref_bind, rc_clone_bind, rc_new_bind] at h
    cases x' <;> simp only [RExpr] at hx
    simp only [Result.ok.injEq] at h; subst h
    right; exact ⟨_, _, rfl, by simp only [esz]; omega, hx.1, by simp [Normalize.leftPathE]⟩
  | Set xs =>
    dsimp only [left_child_e] at h
    try simp only [deref_bind, rc_clone_bind, rc_new_bind] at h
    cases x' <;> simp only [RExpr] at hx
    rename_i xs'
    have hx := (RExprs_iff _ _).mp hx
    split at h
    · rename_i hi
      obtain ⟨y, hy, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1
      have hi' : 0 < xs.val.length := (usize_lt_len 0#usize xs).mp hi
      obtain ⟨_, rfl⟩ := index_eq_ok hy
      cases xs' with
      | nil => have := hx.length_eq; simp only [List.length_nil] at this; omega
      | cons x' xs' =>
        right
        refine ⟨_, x', rfl, ?_, ?_, by simp [Normalize.leftPathE]⟩
        · have := evsz_get xs (0#usize).val hi'; simp only [esz]; omega
        · have := hx.get hi' (by simp); simpa using this
    · rename_i hi
      simp only [Result.ok.injEq] at h; subst h
      have : xs.val.length = 0 := by
        by_contra hc; exact hi ((usize_lt_len 0#usize xs).mpr (by show 0 < _; omega))
      cases xs' with
      | nil => left; exact ⟨rfl, by simp [Normalize.leftPathE]⟩
      | cons => have := hx.length_eq; simp at this; omega
  | Call f xs =>
    dsimp only [left_child_e] at h
    try simp only [deref_bind, rc_clone_bind, rc_new_bind] at h
    cases x' <;> simp only [RExpr] at hx
    rename_i f' xs'
    have hx := (RExprs_iff _ _).mp hx.2
    split at h
    · rename_i hi
      obtain ⟨y, hy, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1
      have hi' : 0 < xs.val.length := (usize_lt_len 0#usize xs).mp hi
      obtain ⟨_, rfl⟩ := index_eq_ok hy
      cases xs' with
      | nil => have := hx.length_eq; simp only [List.length_nil] at this; omega
      | cons x' xs' =>
        right
        refine ⟨_, x', rfl, ?_, ?_, by simp [Normalize.leftPathE]⟩
        · have := evsz_get xs (0#usize).val hi'; simp only [esz]; omega
        · have := hx.get hi' (by simp); simpa using this
    · rename_i hi
      simp only [Result.ok.injEq] at h; subst h
      have : xs.val.length = 0 := by
        by_contra hc; exact hi ((usize_lt_len 0#usize xs).mpr (by show 0 < _; omega))
      cases xs' with
      | nil => left; exact ⟨rfl, by simp [Normalize.leftPathE]⟩
      | cons => have := hx.length_eq; simp at this; omega
  | Record xs =>
    dsimp only [left_child_e] at h
    try simp only [deref_bind, rc_clone_bind, rc_new_bind] at h
    cases x' <;> simp only [RExpr] at hx
    rename_i xs'
    have hx := (RAttrExprs_iff _ _).mp hx
    split at h
    · rename_i hi
      obtain ⟨y, hy, h1⟩ := bind_eq_ok h
      have hi' : 0 < xs.val.length := (usize_lt_len 0#usize xs).mp hi
      obtain ⟨_, hyeq⟩ := index_eq_ok hy
      cases xs' with
      | nil => have := hx.length_eq; simp only [List.length_nil] at this; omega
      | cons x' xs' =>
        right
        obtain ⟨k, v⟩ := x'
        have ec := hx.get hi' (by simp)
        simp only [List.get_eq_getElem] at ec
        obtain ⟨s, y⟩ := y
        have hyeq' : (s, y) = xs.val[0] := hyeq
        have hsz := avsz_get xs _ hi'
        rw [← hyeq'] at ec hsz
        dsimp only at hsz
        simp at h1; subst h1
        exact ⟨_, v, rfl, by simp only [esz]; omega, ec.2, by simp [Normalize.leftPathE]⟩
    · rename_i hi
      simp only [Result.ok.injEq] at h; subst h
      have : xs.val.length = 0 := by
        by_contra hc; exact hi ((usize_lt_len 0#usize xs).mpr (by show 0 < _; omega))
      cases xs' with
      | nil => left; exact ⟨rfl, by simp [Normalize.leftPathE]⟩
      | cons => have := hx.length_eq; simp at this; omega

/-! ### `candE` and `shareIdx` -/

/-- The test `candE` makes on one node `s` against the later conjuncts `ys`. -/
def candP (ys : List Expr) (s : Expr) : Bool :=
  Normalize.worthE s && 5 ≤ Normalize.costE s && ys.any fun z => 0 < Compiler.occE s z

theorem candE_eq (y : Expr) (ys : List Expr) :
    Normalize.candE y ys = (y :: Normalize.leftPathE y).any (candP ys) := rfl

theorem occurs_later_rel {s : cedarc_kernel.types.Expr} {s' : Expr} (hs : RExpr s s')
    {l : alloc.vec.Vec cedarc_kernel.types.Expr} {L : List Expr} (hl : List.Forall₂ RExpr l.val L) :
    ∀ (i : Usize) {b}, occurs_later_loop s l i = ok (.Ok b) →
      b = (L.drop i.val).any fun z => 0 < Compiler.occE s' z := by
  have hlen := hl.length_eq
  intro i b h
  induction hm : l.val.length - i.val generalizing i with
  | zero =>
    rw [occurs_later_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ m ih =>
    rw [occurs_later_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨y, hy, h2⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hy
      obtain ⟨r1, hr1, h3⟩ := bind_eq_ok h2
      have hil : i.val < L.length := by omega
      have ec := hl.get hi hil
      simp only [List.get_eq_getElem] at ec
      rw [List.drop_eq_getElem_cons hil, List.any_cons]
      cases r1 with
      | Ok k =>
        have e1 := occ_e_rel hs ec hr1
        dsimp only at h3
        split at h3
        · rename_i hk
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
          have : 0 < k.val := (UScalar.lt_equiv 0#usize k).mp hk
          simp; omega
        · rename_i hk
          have : ¬ 0 < k.val := fun h' => hk ((UScalar.lt_equiv 0#usize k).mpr h')
          obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
          have hi1' := add1_eq_ok hi1
          rw [ih i1 h4 (by omega), hi1']
          simp; omega
      | Err _ => simp at h3
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem cand_here_rel {s : cedarc_kernel.types.Expr} {s' : Expr} (hs : RExpr s s')
    {l : alloc.vec.Vec cedarc_kernel.types.Expr} {L : List Expr} (hl : List.Forall₂ RExpr l.val L)
    (i : Usize) {b} (h : cand_here s l i = ok (.Ok b)) : b = candP (L.drop i.val) s' := by
  unfold cand_here at h
  obtain ⟨w, hw, h1⟩ := bind_eq_ok h
  rw [worth_e_rel hs hw] at h1
  unfold candP
  split at h1
  · rename_i hwt
    obtain ⟨r, hr, h2⟩ := bind_eq_ok h1
    cases r with
    | Ok c =>
      have ec := cost_e_rel hs hr
      dsimp only at h2
      split at h2
      · rename_i hc
        have : 5 ≤ c.val := (UScalar.le_equiv 5#usize c).mp hc
        rw [hwt, occurs_later_rel hs hl i h2]
        simp; omega
      · rename_i hc
        have : ¬ 5 ≤ c.val := fun h' => hc ((UScalar.le_equiv 5#usize c).mpr h')
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
        rw [hwt]; simp; omega
    | Err _ => simp at h2
  · rename_i hwt
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
    simp at hwt; simp [hwt]

theorem cand_e_rel {l : alloc.vec.Vec cedarc_kernel.types.Expr} {L : List Expr}
    (hl : List.Forall₂ RExpr l.val L) (i : Usize) :
    ∀ (n : Nat) (y : cedarc_kernel.types.Expr), esz y < n → ∀ {y' : Expr}, RExpr y y' →
      ∀ {b}, cand_e y l i = ok (.Ok b) → b = Normalize.candE y' (L.drop i.val)
  | 0, _, h, _, _, _, _ => by omega
  | n + 1, y, hn, y', hy, b, h => by
    rw [cand_e.eq_def] at h
    obtain ⟨r, hr, h1⟩ := bind_eq_ok h
    rw [candE_eq, List.any_cons]
    cases r with
    | Ok c =>
      have ec := cand_here_rel hy hl i hr
      dsimp only at h1
      split at h1
      · rename_i hc
        simp only [Result.ok.injEq] at h1; cases h1
        rw [← ec, hc]; rfl
      · rename_i hc
        simp only [Bool.not_eq_true] at hc
        obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
        rw [← ec, hc, Bool.false_or]
        rcases left_child_e_rel hy ho with ⟨rfl, hp⟩ | ⟨a, a', rfl, hsz, ha, hp⟩
        · simp only [Result.ok.injEq] at h2; cases h2
          simp [hp, hc]
        · rw [hp, ← candE_eq]
          exact cand_e_rel hl i n a (by omega) ha h2
    | Err _ => simp at h1

theorem share_idx_loop_rel {l : alloc.vec.Vec cedarc_kernel.types.Expr} {L : List Expr}
    (hl : List.Forall₂ RExpr l.val L) :
    ∀ (i : Usize) {o}, share_idx_loop l i = ok (.Ok o) →
      o.map (·.val) = (Normalize.shareIdx (L.drop i.val)).map (· + i.val) := by
  have hlen := hl.length_eq
  intro i o h
  induction hm : l.val.length - i.val generalizing i with
  | zero =>
    rw [share_idx_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ m ih =>
    rw [share_idx_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨y, hy, h2⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hy
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      have hi1' := add1_eq_ok hi1
      obtain ⟨r1, hr1, h4⟩ := bind_eq_ok h3
      have hil : i.val < L.length := by omega
      have ec := hl.get hi hil
      simp only [List.get_eq_getElem] at ec
      rw [List.drop_eq_getElem_cons hil, Normalize.shareIdx]
      cases r1 with
      | Ok c =>
        have e1 := cand_e_rel hl i1 (esz l.val[i.val] + 1) _ (by omega) ec hr1
        rw [hi1'] at e1
        dsimp only at h4
        split at h4
        · rename_i hc
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h4; subst h4
          rw [← e1, hc]; simp
        · rename_i hc
          simp only [Bool.not_eq_true] at hc
          rw [← e1, hc, ih i1 h4 (by omega), hi1']
          simp only [Bool.false_eq_true, ↓reduceIte, Option.map_map]
          congr 1; funext x; simp; omega
      | Err _ => simp at h4
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem share_idx_rel {l : alloc.vec.Vec cedarc_kernel.types.Expr} {L : List Expr}
    (hl : List.Forall₂ RExpr l.val L) {o} (h : share_idx l = ok (.Ok o)) :
    o.map (·.val) = Normalize.shareIdx L := by
  have := share_idx_loop_rel hl 0#usize h
  simpa using this

/-! ### The conjuncts of a body -/

/-- The conjuncts of the left spine of `b`. -/
def spineL (b : Expr) : List Expr := (Normalize.spineE b).1 :: (Normalize.spineE b).2

theorem spine_list_rel : ∀ (n : Nat) (b : cedarc_kernel.types.Expr), esz b < n → ∀ {b' : Expr},
    RExpr b b' → ∀ {v}, spine_list b = ok v → List.Forall₂ RExpr v.val (spineL b')
  | 0, _, h, _, _, _, _ => by omega
  | n + 1, b, hn, b', hb, v, h => by
    rw [spine_list.eq_def] at h
    cases b with
    | And a c =>
      cases b' <;> simp only [RExpr] at hb
      simp only [esz] at hn
      try simp only [deref_bind, rc_clone_bind, rc_new_bind] at h
      obtain ⟨l, hl, h1⟩ := bind_eq_ok h
      obtain ⟨e, he, h2⟩ := bind_eq_ok h1
      rw [push_eq_ok h2, clone_expr_ok _ _ he]
      have := spine_list_rel n a (by omega) hb.1 hl
      simp only [spineL, Normalize.spineE] at this ⊢
      rw [← List.cons_append]
      exact List.rel_append this (List.Forall₂.cons hb.2 List.Forall₂.nil)
    | _ =>
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      rw [push_eq_ok h1, clone_expr_ok _ _ he]
      cases b' <;> simp only [RExpr] at hb <;>
        simp only [spineL, Normalize.spineE, alloc.vec.Vec.new] <;>
        exact List.Forall₂.cons (by simp only [RExpr]; exact hb) List.Forall₂.nil

theorem spine_list_rel' {b : cedarc_kernel.types.Expr} {b' : Expr} (hb : RExpr b b') {v}
    (h : spine_list b = ok v) : List.Forall₂ RExpr v.val (spineL b') :=
  spine_list_rel (esz b + 1) b (by omega) hb h

theorem spineL_ne_nil (b : Expr) : spineL b ≠ [] := by simp [spineL]

theorem fold_and_loop_rel {l : alloc.vec.Vec cedarc_kernel.types.Expr} {L : List Expr}
    (hl : List.Forall₂ RExpr l.val L) (hi : Usize) (hhi : hi.val ≤ L.length) :
    ∀ (j : Usize) (acc : cedarc_kernel.types.Expr) (A : Expr), RExpr acc A → ∀ {e},
      fold_and_loop l hi acc j = ok e → RExpr e (Normalize.foldAnd A ((L.take hi.val).drop j.val)) := by
  have hlen := hl.length_eq
  intro j acc A hA e h
  induction hm : hi.val - j.val generalizing j acc A with
  | zero =>
    rw [fold_and_loop.eq_1] at h
    split at h
    · rename_i hj; have := (UScalar.lt_equiv j hi).mp hj; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by simp; omega)]; exact hA
  | succ m ih =>
    rw [fold_and_loop.eq_1] at h
    split at h
    · rename_i hj; have hj' := (UScalar.lt_equiv j hi).mp hj
      try simp only [deref_bind, rc_clone_bind, rc_new_bind] at h
      obtain ⟨y, hy, h2⟩ := bind_eq_ok h
      obtain ⟨hyl, rfl⟩ := index_eq_ok hy
      obtain ⟨e1, he1, h3⟩ := bind_eq_ok h2
      obtain ⟨j1, hj1, h4⟩ := bind_eq_ok h3
      have hj1' := add1_eq_ok hj1
      rw [clone_expr_ok _ _ he1] at h4
      have hil : j.val < L.length := by omega
      have ec := hl.get hyl hil
      simp only [List.get_eq_getElem] at ec
      have := ih j1 _ (.and A L[j.val]) (by simp only [RExpr]; exact ⟨hA, ec⟩) h4 (by omega)
      rw [hj1'] at this
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simpa [Normalize.foldAnd] using this
    · rename_i hj; exact absurd ((UScalar.lt_equiv j hi).mpr (by omega)) hj

theorem fold_and_rel {l : alloc.vec.Vec cedarc_kernel.types.Expr} {L : List Expr}
    (hl : List.Forall₂ RExpr l.val L) (hi : Usize) (h1 : 1 ≤ hi.val) (hhi : hi.val ≤ L.length) {e}
    (h : fold_and l hi = ok e) :
    ∃ (hL : 0 < L.length), RExpr e (Normalize.foldAnd L[0] ((L.take hi.val).drop 1)) := by
  unfold fold_and at h
  obtain ⟨y, hy, h2⟩ := bind_eq_ok h
  obtain ⟨hyl, rfl⟩ := index_eq_ok hy
  obtain ⟨a, ha, h3⟩ := bind_eq_ok h2
  rw [clone_expr_ok _ _ ha] at h3
  have hL : 0 < L.length := by omega
  have ec := hl.get hyl hL
  simp only [List.get_eq_getElem] at ec
  exact ⟨hL, fold_and_loop_rel hl hi hhi 1#usize _ _ ec h3⟩

theorem conj_any_loop_rel {l : alloc.vec.Vec cedarc_kernel.types.Expr} {L : List Expr}
    (hl : List.Forall₂ RExpr l.val L) (lo : Usize) :
    ∀ (j : Usize) (hj : j.val < L.length) (acc : cedarc_kernel.types.Expr), lo.val ≤ j.val →
      RExpr acc (Normalize.conjAny L[j.val] (L.drop (j.val + 1))) → ∀ {e},
      conj_any_loop l lo j acc = ok e →
      ∃ (hlo : lo.val < L.length), RExpr e (Normalize.conjAny L[lo.val] (L.drop (lo.val + 1))) := by
  have hlen := hl.length_eq
  intro j hj acc hlj hA e h
  induction hm : j.val - lo.val generalizing j acc with
  | zero =>
    rw [conj_any_loop.eq_1] at h
    split at h
    · rename_i hg; have := (UScalar.lt_equiv lo j).mp hg; omega
    · simp only [Result.ok.injEq] at h; subst h
      have hje : j.val = lo.val := by omega
      refine ⟨by omega, ?_⟩
      have : L[j.val] = L[lo.val] := by simp [hje]
      rw [← this, ← hje]; exact hA
  | succ m ih =>
    rw [conj_any_loop.eq_1] at h
    split at h
    · obtain ⟨j1, hj1, h2⟩ := bind_eq_ok h
      have hj1' : j1.val = j.val - 1 := by
        have := UScalar.sub_equiv (x := j) (y := 1#usize)
        rw [hj1] at this; have h' := this.2.1; simp at h'; omega
      obtain ⟨y, hy, h3⟩ := bind_eq_ok h2
      obtain ⟨hyl, rfl⟩ := index_eq_ok hy
      try simp only [deref_bind, rc_clone_bind, rc_new_bind] at h3
      obtain ⟨e1, he1, h4⟩ := bind_eq_ok h3
      rw [clone_expr_ok _ _ he1] at h4
      have hil : j1.val < L.length := by omega
      have ec := hl.get hyl hil
      simp only [List.get_eq_getElem] at ec
      refine ih j1 hil _ (by omega) ?_ h4 (by omega)
      have hd : L.drop (j1.val + 1) = L[j.val] :: L.drop (j.val + 1) := by
        rw [show j1.val + 1 = j.val by omega]; exact List.drop_eq_getElem_cons hj
      rw [hd]; simp only [Normalize.conjAny, RExpr]; exact ⟨ec, hA⟩
    · rename_i hg; exact absurd ((UScalar.lt_equiv lo j).mpr (by omega)) hg

theorem conj_any_rel {l : alloc.vec.Vec cedarc_kernel.types.Expr} {L : List Expr}
    (hl : List.Forall₂ RExpr l.val L) (lo : Usize) (hlo : lo.val < L.length) {e}
    (h : conj_any l lo = ok e) : RExpr e (Normalize.conjAny L[lo.val] (L.drop (lo.val + 1))) := by
  have hlen := hl.length_eq
  unfold conj_any at h
  obtain ⟨j, hj, h1⟩ := bind_eq_ok h
  have hj' : j.val = L.length - 1 := by
    have := UScalar.sub_equiv (x := alloc.vec.Vec.len l) (y := 1#usize)
    rw [hj] at this; simp [alloc.vec.Vec.len] at this; omega
  obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
  obtain ⟨hyl, rfl⟩ := index_eq_ok hy
  obtain ⟨a, ha, h3⟩ := bind_eq_ok h2
  rw [clone_expr_ok _ _ ha] at h3
  have hjl : j.val < L.length := by omega
  have ec := hl.get hyl hjl
  simp only [List.get_eq_getElem] at ec
  obtain ⟨_, r⟩ := conj_any_loop_rel hl lo j hjl _ (by omega)
    (by rw [List.drop_eq_nil_of_le (by omega)]; simpa [Normalize.conjAny] using ec) h3
  exact r

theorem rassoc_at_rel {b : cedarc_kernel.types.Expr} {b' : Expr} (hb : RExpr b b') (i : Usize) {e}
    (h : rassoc_at i b = ok e) : RExpr e (Normalize.rassocAt i.val b') := by
  unfold rassoc_at at h
  obtain ⟨l, hl, h1⟩ := bind_eq_ok h
  have hL := spine_list_rel' hb hl
  have hlen := hL.length_eq
  unfold Normalize.rassocAt
  rw [show (Normalize.spineE b').1 :: (Normalize.spineE b').2 = spineL b' from rfl]
  dsimp only
  dsimp only at h1
  split at h1
  · rename_i hi; rw [usize_lt_len] at hi
    rw [List.drop_eq_getElem_cons (by omega)]
    split at h1
    · rename_i hi0; subst hi0
      have := conj_any_rel hL 0#usize (by omega) h1
      simpa using this
    · rename_i hi0
      have hi0' : i.val ≠ 0 := fun h' => hi0 (UScalar.eq_of_val_eq (by simpa using h'))
      try simp only [deref_bind, rc_clone_bind, rc_new_bind] at h1
      obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
      obtain ⟨e2, he2, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      obtain ⟨hL0, ef⟩ := fold_and_rel hL i (by omega) (by omega) he1
      have ec := conj_any_rel hL i (by omega) he2
      have ht : (spineL b').take i.val = (spineL b')[0] :: ((spineL b').take i.val).drop 1 := by
        obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
        rw [hk]; simp [spineL]
      rw [ht]
      simp only [RExpr]; exact ⟨ef, ec⟩
  · rename_i hi; rw [usize_lt_len] at hi
    rw [List.drop_eq_nil_of_le (by omega)]
    exact (clone_expr_ok _ _ h1) ▸ hb

theorem rassoc_body_rel {b : cedarc_kernel.types.Expr} {b' : Expr} (hb : RExpr b b') {e}
    (h : rassoc_body b = ok (.Ok e)) : RExpr e (Normalize.rassocBody b') := by
  unfold rassoc_body at h
  obtain ⟨l, hl, h1⟩ := bind_eq_ok h
  have hL := spine_list_rel' hb hl
  obtain ⟨r, hr, h2⟩ := bind_eq_ok h1
  unfold Normalize.rassocBody
  rw [show (Normalize.spineE b').1 :: (Normalize.spineE b').2 = spineL b' from rfl]
  cases r with
  | Ok o =>
    have es := share_idx_rel hL hr
    cases o with
    | none =>
      obtain ⟨e1, he1, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
      rw [← es]; simp only [Option.map_none]
      exact (clone_expr_ok _ _ he1) ▸ hb
    | some i =>
      obtain ⟨e1, he1, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
      rw [← es]; simp only [Option.map_some]
      exact rassoc_at_rel hb i he1
  | Err _ => simp at h2

/-! ### `rassocPolicy` -/

theorem clone_condition_kind_ok (k : cedarc_kernel.types.ConditionKind) (r)
    (h : cedarc_kernel.clone.clone_condition_kind k = ok r) : r = k := by
  unfold cedarc_kernel.clone.clone_condition_kind at h; cases k <;> simpa using h.symm

theorem clone_effect_ok (k : cedarc_kernel.types.Effect) (r)
    (h : cedarc_kernel.clone.clone_effect k = ok r) : r = k := by
  unfold cedarc_kernel.clone.clone_effect at h; cases k <;> simpa using h.symm

theorem clone_scope_ok (s : cedarc_kernel.types.Scope) (r)
    (h : cedarc_kernel.clone.clone_scope s = ok r) : r = s := by
  unfold cedarc_kernel.clone.clone_scope at h
  cases s with
  | Any => simpa using h.symm
  | Eq u =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_uid_ok _ _ hv]
  | Mem u =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_uid_ok _ _ hv]
  | Is n =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_name_ok _ _ hv]
  | IsMem n u =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    obtain ⟨w, hw, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2; rw [clone_name_ok _ _ hv, clone_uid_ok _ _ hw]

theorem clone_action_scope_ok (s : cedarc_kernel.types.ActionScope) (r)
    (h : cedarc_kernel.clone.clone_action_scope s = ok r) : r = s := by
  unfold cedarc_kernel.clone.clone_action_scope at h
  cases s with
  | ActionScope sc =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_scope_ok _ _ hv]
  | ActionInAny us =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_uids_ok _ _ hv]

/-- `with_conditions p cs` is `p` with the conditions `cs`. -/
theorem with_conditions_rel {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p')
    {cs : alloc.vec.Vec cedarc_kernel.types.Condition} {cs' : List Condition}
    (hc : List.Forall₂ RCondition cs.val cs') {q}
    (h : cedarc_kernel.clone.with_conditions p cs = ok q) :
    RPolicy q { p' with condition := cs' } := by
  unfold cedarc_kernel.clone.with_conditions at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨e, he, h2⟩ := bind_eq_ok h1
  obtain ⟨s, hs, h3⟩ := bind_eq_ok h2
  obtain ⟨a, ha, h4⟩ := bind_eq_ok h3
  obtain ⟨s1, hs1, h5⟩ := bind_eq_ok h4
  simp only [Result.ok.injEq] at h5; subst h5
  rw [clone_bytes_ok _ _ hv, clone_effect_ok _ _ he, clone_scope_ok _ _ hs,
    clone_action_scope_ok _ _ ha, clone_scope_ok _ _ hs1]
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hc⟩

theorem rassoc_conditions_rel {cs : alloc.vec.Vec cedarc_kernel.types.Condition}
    {cs' : List Condition} (hc : List.Forall₂ RCondition cs.val cs') {v}
    (h : rassoc_conditions cs = ok (.Ok v)) :
    List.Forall₂ RCondition v.val
      (cs'.map fun c => { c with body := Normalize.rassocBody c.body }) := by
  have hlen := hc.length_eq
  have key : ∀ (m : Nat) (out : alloc.vec.Vec cedarc_kernel.types.Condition) (i : Usize) {r},
      cs.val.length - i.val = m → rassoc_conditions_loop cs out i = ok (.Ok r) →
      ∃ ys, r.val = out.val ++ ys ∧ List.Forall₂ RCondition ys
        ((cs'.drop i.val).map fun c => { c with body := Normalize.rassocBody c.body }) := by
    intro m
    induction m with
    | zero =>
      intro out i r hm h
      rw [rassoc_conditions_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi; omega
      · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
        refine ⟨[], by simp, ?_⟩
        rw [List.drop_eq_nil_of_le (by omega)]; exact List.Forall₂.nil
    | succ m ih =>
      intro out i r hm h
      rw [rassoc_conditions_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨c, hcx, h2⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hcx
        obtain ⟨r1, hr1, h3⟩ := bind_eq_ok h2
        have hil : i.val < cs'.length := by omega
        have ec := hc.get hi hil
        simp only [List.get_eq_getElem] at ec
        cases r1 with
        | Ok b =>
          obtain ⟨ck, hck, h4⟩ := bind_eq_ok h3
          obtain ⟨out1, ho, h5⟩ := bind_eq_ok h4
          obtain ⟨i1, hi1, h6⟩ := bind_eq_ok h5
          obtain ⟨ys, hr, hf⟩ := ih out1 i1 (by have := add1_eq_ok hi1; omega) h6
          rw [add1_eq_ok hi1] at hf
          rw [clone_condition_kind_ok _ _ hck] at ho
          refine ⟨{ kind := cs.val[i.val].kind, body := b } :: ys, by rw [hr, push_eq_ok ho]; simp, ?_⟩
          rw [List.drop_eq_getElem_cons hil, List.map_cons]
          exact List.Forall₂.cons ⟨ec.1, rassoc_body_rel ec.2 hr1⟩ hf
        | Err _ => simp at h3
      · rename_i hi; rw [usize_lt_len] at hi; omega
  obtain ⟨ys, hr, hf⟩ := key _ _ 0#usize rfl h
  simp only [alloc.vec.Vec.new] at hr
  rw [hr]; simpa using hf

/-- `rassoc_policy` refines `Normalize.rassocPolicy`. -/
theorem rassoc_policy_rel {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p') {q}
    (h : rassoc_policy p = ok (.Ok q)) : RPolicy q (Normalize.rassocPolicy p') := by
  unfold rassoc_policy at h
  obtain ⟨r, hr, h1⟩ := bind_eq_ok h
  cases r with
  | Ok cs =>
    obtain ⟨q1, hq1, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
    exact with_conditions_rel hp (rassoc_conditions_rel hp.2.2.2.2.2 hr) hq1
  | Err _ => simp at h1

end KernelProofs
