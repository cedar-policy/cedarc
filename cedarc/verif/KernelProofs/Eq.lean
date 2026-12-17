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

import KernelProofs.Clone
import KernelProofs.Rel

/-!
# The equality tests decide Lean equality

Under the relations of `Rel.lean`, each `x_eq` of the kernel returns `true` exactly when the
related Lean values are equal. For strings this is the injectivity of `String.toUTF8`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace KernelProofs

theorem RStr_eq {a b : alloc.vec.Vec Std.U8} {s t : String} (ha : RStr a s) (hb : RStr b t) :
    a.val = b.val ↔ s = t := by
  constructor
  · intro h
    have : s.toUTF8.data.toList = t.toUTF8.data.toList := by rw [← ha, ← hb, h]
    have h1 : s.toUTF8.data = t.toUTF8.data := Array.toList_inj.mp this
    have e : s.toUTF8 = t.toUTF8 := by
      revert h1; cases s.toUTF8; cases t.toUTF8; intro h1; simp_all
    exact String.toByteArray_inj.mp e
  · rintro rfl
    exact (List.map_injective_iff.mpr toU8_inj) (ha.trans hb.symm)

/-- `RStr` determines the string. -/
theorem RStr_fun {a : alloc.vec.Vec Std.U8} {s t : String} (hs : RStr a s) (ht : RStr a t) : s = t :=
  (RStr_eq hs ht).mp rfl

theorem usize_ne_len {α β} (a : alloc.vec.Vec α) (b : alloc.vec.Vec β) :
    (alloc.vec.Vec.len a != alloc.vec.Vec.len b) = true ↔ a.val.length ≠ b.val.length := by
  simp only [bne_iff_ne, ne_eq, alloc.vec.Vec.len]
  constructor
  · intro h h'; apply h; apply UScalar.eq_of_val_eq; simpa using h'
  · intro h h'; apply h; have := congrArg UScalar.val h'; simpa using this

/-- Two lists are equal when they have the same length and agree at every index. -/
theorem list_eq_iff {β} (a b : List β) :
    a = b ↔ a.length = b.length ∧ ∀ j, j < a.length → a[j]? = b[j]? := by
  constructor
  · rintro rfl; exact ⟨rfl, fun _ _ => rfl⟩
  · rintro ⟨hl, h⟩
    apply List.ext_getElem? ; intro j
    rcases Nat.lt_or_ge j a.length with hj | hj
    · exact h j hj
    · rw [List.getElem?_eq_none hj, List.getElem?_eq_none (by omega)]

theorem bytes_eq_ok (a b : alloc.vec.Vec Std.U8) (r : Bool) (h : cedarc_kernel.eq.bytes_eq a b = ok r) :
    r = true ↔ a.val = b.val := by
  unfold cedarc_kernel.eq.bytes_eq at h
  dsimp only at h
  split at h
  · rename_i hne
    simp only [Result.ok.injEq] at h; subst h
    rw [usize_ne_len] at hne
    simp only [Bool.false_eq_true, false_iff]; intro h; exact hne (by rw [h])
  · rename_i hne
    have hl : a.val.length = b.val.length := by
      by_contra hc; exact hne ((usize_ne_len a b).mpr hc)
    have := all_loop a.val.length (fun j => a.val[j]? = b.val[j]?) (cedarc_kernel.eq.bytes_eq_loop a b)
      (by
        intro i r h
        rw [cedarc_kernel.eq.bytes_eq_loop.eq_1] at h
        split at h
        · rename_i hi; rw [usize_lt_len] at hi
          obtain ⟨x, hx, h1⟩ := bind_eq_ok h
          obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
          obtain ⟨_, rfl⟩ := index_eq_ok hx
          obtain ⟨hlt', rfl⟩ := index_eq_ok hy
          refine Or.inl ⟨hi, ?_⟩
          split at h2
          · rename_i hne'
            simp only [Result.ok.injEq] at h2; subst h2
            refine Or.inl ⟨?_, rfl⟩
            rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt']
            intro e; simp only [Option.some.injEq] at e; simp [e] at hne'
          · rename_i hne'
            obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
            refine Or.inr ⟨?_, i1, add1_eq_ok hi1, h3⟩
            rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt']
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne'
            simp [hne']
        · rename_i hi; rw [usize_lt_len] at hi
          simp only [Result.ok.injEq] at h
          exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
    rw [this, list_eq_iff]
    simp [hl]

theorem bytes_eq_rel {a b : alloc.vec.Vec Std.U8} {s t : String} (ha : RStr a s) (hb : RStr b t)
    {r : Bool} (h : cedarc_kernel.eq.bytes_eq a b = ok r) : r = decide (s = t) := by
  have := bytes_eq_ok a b r h
  rw [RStr_eq ha hb] at this
  cases r <;> simp_all

/-- `Forall₂ R` lists of the same Rust list agree at every index. -/
theorem forall₂_getElem? {α β} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') (j : Nat) :
    (l[j]? = none ∧ l'[j]? = none) ∨ (∃ x y, l[j]? = some x ∧ l'[j]? = some y ∧ R x y) := by
  induction h generalizing j with
  | nil => simp
  | cons hr _ ih =>
    cases j with
    | zero => exact Or.inr ⟨_, _, rfl, rfl, hr⟩
    | succ j => simpa using ih j

theorem path_eq_rel {a b : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {s t : List String}
    (ha : List.Forall₂ RStr a.val s) (hb : List.Forall₂ RStr b.val t)
    {r : Bool} (h : cedarc_kernel.eq.path_eq a b = ok r) : r = decide (s = t) := by
  have hla := ha.length_eq
  have hlb := hb.length_eq
  unfold cedarc_kernel.eq.path_eq at h
  dsimp only at h
  split at h
  · rename_i hne
    simp only [Result.ok.injEq] at h; subst h
    rw [usize_ne_len] at hne
    simp only [false_eq_decide_iff]; intro h; subst h; exact hne (by omega)
  · rename_i hne
    have hl : a.val.length = b.val.length := by
      by_contra hc; exact hne ((usize_ne_len a b).mpr hc)
    have := all_loop a.val.length (fun j => s[j]? = t[j]?) (cedarc_kernel.eq.path_eq_loop a b)
      (by
        intro i r h
        rw [cedarc_kernel.eq.path_eq_loop.eq_1] at h
        split at h
        · rename_i hi; rw [usize_lt_len] at hi
          obtain ⟨x, hx, h1⟩ := bind_eq_ok h
          obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
          obtain ⟨b1, hb1, h3⟩ := bind_eq_ok h2
          obtain ⟨_, rfl⟩ := index_eq_ok hx
          obtain ⟨hlt', rfl⟩ := index_eq_ok hy
          have ea := ha.get hi (by omega)
          have eb := hb.get hlt' (by omega)
          have hd := bytes_eq_rel ea eb hb1
          rw [List.getElem?_eq_getElem (by omega : i.val < s.length),
            List.getElem?_eq_getElem (by omega : i.val < t.length)]
          refine Or.inl ⟨hi, ?_⟩
          split at h3
          · rename_i hb2
            obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
            refine Or.inr ⟨?_, i1, add1_eq_ok hi1, h4⟩
            subst hd; simpa using hb2
          · rename_i hb2
            simp only [Result.ok.injEq] at h3; subst h3
            refine Or.inl ⟨?_, rfl⟩
            subst hd; simpa using hb2
        · rename_i hi; rw [usize_lt_len] at hi
          simp only [Result.ok.injEq] at h
          exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
    have : r = true ↔ s = t := by
      rw [this, list_eq_iff s t]; simp [← hla, ← hlb, hl]
    cases r <;> simp_all

theorem name_eq_rel {a b : cedarc_kernel.types.Name} {a' b' : Name} (ha : RName a a') (hb : RName b b')
    {r : Bool} (h : cedarc_kernel.eq.name_eq a b = ok r) : r = decide (a' = b') := by
  unfold cedarc_kernel.eq.name_eq at h
  simp only [deref_bind] at h
  obtain ⟨b1, hb1, h1⟩ := bind_eq_ok h
  have e1 := bytes_eq_rel ha.1 hb.1 hb1
  split at h1
  · have e2 := path_eq_rel ha.2 hb.2 h1
    subst e1 e2
    rename_i hid
    cases a'; cases b'; simp_all
  · simp only [Result.ok.injEq] at h1; subst h1 e1
    rename_i hid
    cases a'; cases b'; simp_all

theorem uid_eq_rel {a b : cedarc_kernel.types.Uid} {a' b' : EntityUID} (ha : RUid a a') (hb : RUid b b')
    {r : Bool} (h : cedarc_kernel.eq.uid_eq a b = ok r) : r = decide (a' = b') := by
  unfold cedarc_kernel.eq.uid_eq at h
  simp only [deref_bind] at h
  obtain ⟨b1, hb1, h1⟩ := bind_eq_ok h
  have e1 := name_eq_rel ha.1 hb.1 hb1
  split at h1
  · have e2 := bytes_eq_rel ha.2 hb.2 h1
    subst e1 e2
    cases a'; cases b'; simp_all
  · simp only [Result.ok.injEq] at h1; subst h1 e1
    cases a'; cases b'; simp_all

theorem prim_eq_rel {a b : cedarc_kernel.types.Prim} {a' b' : Prim} (ha : RPrim a a') (hb : RPrim b b')
    {r : Bool} (h : cedarc_kernel.eq.prim_eq a b = ok r) : r = decide (a' = b') := by
  unfold cedarc_kernel.eq.prim_eq at h
  cases a <;> cases b <;> cases a' <;> simp only [RPrim] at ha <;> cases b' <;>
    simp only [RPrim] at hb <;> dsimp only at h
  all_goals try (simp only [Result.ok.injEq] at h; subst h; exact (decide_eq_false (by intro e; cases e)).symm)
  · simp only [Result.ok.injEq] at h; subst h ha hb; simp
  · simp only [Result.ok.injEq] at h; subst h
    rename_i x y i j
    have : (x = y) ↔ (i = j) := by
      rw [← Int64.toBitVec_inj, ← ha, ← hb, IScalar.eq_equiv_bv_eq]
    simp [this]
  · simp only [deref_bind] at h; rw [bytes_eq_rel ha hb h]; simp
  · rw [uid_eq_rel ha hb h]; simp

theorem var_eq_ok (a b : cedarc_kernel.types.Var) {r : Bool} (h : cedarc_kernel.eq.var_eq a b = ok r) :
    r = decide (absVar a = absVar b) := by
  unfold cedarc_kernel.eq.var_eq at h
  cases a <;> cases b <;> simp only [Result.ok.injEq] at h <;> subst h <;> simp [absVar]

/-- `l[j]? = m[j]?` at an index of both lists. -/
theorem getElem?_eq_iff {β} {l m : List β} {j : Nat} (hj : j < l.length) (hj' : j < m.length) :
    l[j]? = m[j]? ↔ l[j] = m[j] := by
  rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj', Option.some.injEq]

/-- The equality of two vectors element by element (a length test, then a loop that stops at
    the first unequal pair), under a relation `R` to Lean lists, given the element test `t`. -/
theorem vec_eq_rel {α β : Type} [DecidableEq β] {R : α → β → Prop} {a b : alloc.vec.Vec α} {l m : List β}
    (ha : List.Forall₂ R a.val l) (hb : List.Forall₂ R b.val m)
    (t : α → α → Aeneas.Std.Result Bool)
    (ht : ∀ j (hj : j < a.val.length) (hj' : j < b.val.length) c, t a.val[j] b.val[j] = ok c →
      (c = true ↔ l[j]? = m[j]?))
    (L : Usize → Aeneas.Std.Result Bool)
    (hL : ∀ i, L i = if i < alloc.vec.Vec.len a then (do
        let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) a i
        let y ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) b i
        let c ← t x y
        if c then (do let i1 ← i + 1#usize; L i1) else ok false) else ok true)
    {r : Bool}
    (h : (if (alloc.vec.Vec.len a != alloc.vec.Vec.len b) = true then ok false else L 0#usize) = ok r) :
    r = decide (l = m) := by
  have hla := ha.length_eq
  have hlb := hb.length_eq
  split at h
  · rename_i hne
    simp only [Result.ok.injEq] at h; subst h
    rw [usize_ne_len] at hne
    simp only [false_eq_decide_iff]; intro e; subst e; exact hne (by omega)
  · rename_i hne
    have hl : a.val.length = b.val.length := by
      by_contra hc; exact hne ((usize_ne_len a b).mpr hc)
    have := all_loop a.val.length (fun j => l[j]? = m[j]?) L (by
      intro i r h
      rw [hL] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
        obtain ⟨c, hc, h3⟩ := bind_eq_ok h2
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨hlt', rfl⟩ := index_eq_ok hy
        have e := ht _ hi hlt' c hc
        refine Or.inl ⟨hi, ?_⟩
        split at h3
        · rename_i hc'
          obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
          exact Or.inr ⟨e.mp hc', i1, add1_eq_ok hi1, h4⟩
        · rename_i hc'
          simp only [Result.ok.injEq] at h3; subst h3
          exact Or.inl ⟨fun h => hc' (e.mpr h), rfl⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
    have : r = true ↔ l = m := by
      rw [this, list_eq_iff l m]; simp [← hla, ← hlb, hl]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact this

theorem pat_elem_eq_rel {a b : cedarc_kernel.types.PatElem} {a' b' : PatElem} (ha : RPatElem a a')
    (hb : RPatElem b b') {r : Bool} (h : cedarc_kernel.eq.pat_elem_eq a b = ok r) : r = decide (a' = b') := by
  unfold cedarc_kernel.eq.pat_elem_eq at h
  cases a <;> cases b <;> cases a' <;> simp only [RPatElem] at ha <;> cases b' <;>
    simp only [RPatElem] at hb <;> dsimp only at h <;> simp only [Result.ok.injEq] at h <;> subst h
  all_goals simp
  rename_i x y c d
  have : (x = y) ↔ (c = d) := by
    rw [U32.eq_equiv_bv_eq]
    constructor
    · intro e; exact Char.ext (UInt32.toBitVec_inj.mp (ha.symm.trans (e.trans hb)))
    · rintro rfl; exact ha.trans hb.symm
  simp [this]

theorem pattern_eq_rel {a b : alloc.vec.Vec cedarc_kernel.types.PatElem} {a' b' : Pattern}
    (ha : RPattern a a') (hb : RPattern b b') {r : Bool} (h : cedarc_kernel.eq.pattern_eq a b = ok r) :
    r = decide (a' = b') := by
  unfold cedarc_kernel.eq.pattern_eq at h
  refine vec_eq_rel ha hb cedarc_kernel.eq.pat_elem_eq (fun j hj hj' c hc => ?_)
    (cedarc_kernel.eq.pattern_eq_loop a b) (fun i => by rw [cedarc_kernel.eq.pattern_eq_loop.eq_1]) h
  have hj1 : j < a'.length := ha.length_eq ▸ hj
  have hj2 : j < b'.length := hb.length_eq ▸ hj'
  have ea := ha.get hj hj1
  have eb := hb.get hj' hj2
  simp only [List.get_eq_getElem] at ea eb
  rw [pat_elem_eq_rel ea eb hc, getElem?_eq_iff hj1 hj2]; simp

theorem unary_op_eq_rel {a b : cedarc_kernel.types.UnaryOp} {a' b' : UnaryOp} (ha : RUnaryOp a a')
    (hb : RUnaryOp b b') {r : Bool} (h : cedarc_kernel.eq.unary_op_eq a b = ok r) : r = decide (a' = b') := by
  unfold cedarc_kernel.eq.unary_op_eq at h
  cases a <;> cases b <;> cases a' <;> simp only [RUnaryOp] at ha <;> cases b' <;>
    simp only [RUnaryOp] at hb <;> dsimp only at h <;> (try simp only [Result.ok.injEq] at h) <;>
    subst_vars <;> simp
  · rw [pattern_eq_rel ha hb h]
  · rw [name_eq_rel ha hb h]

theorem binary_op_eq_ok (a b : cedarc_kernel.types.BinaryOp) {r : Bool}
    (h : cedarc_kernel.eq.binary_op_eq a b = ok r) : r = decide (absBinOp a = absBinOp b) := by
  unfold cedarc_kernel.eq.binary_op_eq at h
  cases a <;> cases b <;> simp only [Result.ok.injEq] at h <;> subst h <;> simp [absBinOp]

theorem ext_fun_eq_ok (a b : cedarc_kernel.types.ExtFun) {r : Bool}
    (h : cedarc_kernel.eq.ext_fun_eq a b = ok r) : r = decide (absExtFun a = absExtFun b) := by
  unfold cedarc_kernel.eq.ext_fun_eq at h
  cases a <;> cases b <;> simp only [Result.ok.injEq] at h <;> subst h <;> simp [absExtFun]

theorem RExprs_iff : ∀ (l : List cedarc_kernel.types.Expr) (l' : List Expr),
    RExprs l l' ↔ List.Forall₂ RExpr l l'
  | [], [] => by simp [RExprs]
  | [], _ :: _ => by simp [RExprs]
  | _ :: _, [] => by simp [RExprs]
  | x :: xs, x' :: xs' => by simp only [RExprs, List.forall₂_cons, RExprs_iff xs xs']

def RAttrExpr (p : alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr) (p' : Attr × Expr) : Prop :=
  RStr p.1 p'.1 ∧ RExpr p.2 p'.2

theorem RAttrExprs_iff : ∀ (l : List (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr))
    (l' : List (Attr × Expr)), RAttrExprs l l' ↔ List.Forall₂ RAttrExpr l l'
  | [], [] => by simp [RAttrExprs]
  | [], _ :: _ => by simp [RAttrExprs]
  | _ :: _, [] => by simp [RAttrExprs]
  | (a, x) :: xs, (a', x') :: xs' => by
    simp only [RAttrExprs, List.forall₂_cons, RAttrExpr, RAttrExprs_iff xs xs', and_assoc]

/-- The constructor of an expression, as a number, for the unequal-constructor cases. -/
def ectorR : cedarc_kernel.types.Expr → Nat
  | .Lit _ => 0 | .Var _ => 1 | .Ite .. => 2 | .And .. => 3 | .Or .. => 4 | .UnaryApp .. => 5
  | .BinaryApp .. => 6 | .GetAttr .. => 7 | .HasAttr .. => 8 | .ExtHasAttr .. => 9 | .Set _ => 10
  | .Record _ => 11 | .Call .. => 12

def ectorL : Expr → Nat
  | .lit _ => 0 | .var _ => 1 | .ite .. => 2 | .and .. => 3 | .or .. => 4 | .unaryApp .. => 5
  | .binaryApp .. => 6 | .getAttr .. => 7 | .hasAttr .. => 8 | .extHasAttr .. => 9 | .set _ => 10
  | .record _ => 11 | .call .. => 12

theorem RExpr_ector {a : cedarc_kernel.types.Expr} {a' : Expr} (h : RExpr a a') : ectorR a = ectorL a' := by
  cases a <;> cases a' <;> first | rfl | (simp [RExpr] at h)

theorem expr_ne_of_ector {a b : cedarc_kernel.types.Expr} {a' b' : Expr} (ha : RExpr a a') (hb : RExpr b b')
    (hne : ectorR a ≠ ectorR b) : false = decide (a' = b') := by
  rw [RExpr_ector ha, RExpr_ector hb] at hne
  exact (decide_eq_false (fun e => hne (by rw [e]))).symm

theorem expr_eq_rel_n : ∀ (n : Nat) (a : cedarc_kernel.types.Expr), esz a < n →
    ∀ (b : cedarc_kernel.types.Expr) (a' b' : Expr), RExpr a a' → RExpr b b' →
    ∀ r, cedarc_kernel.eq.expr_eq a b = ok r → r = decide (a' = b')
  | 0, _, h, _, _, _, _, _, _, _ => by omega
  | n + 1, a, hn, b, a', b', ha, hb, r, h => by
    rw [cedarc_kernel.eq.expr_eq.eq_def] at h
    cases a <;> cases b <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; exact expr_ne_of_ector ha hb (by simp [ectorR])))
    all_goals (cases a' <;> simp only [RExpr] at ha)
    all_goals (cases b' <;> simp only [RExpr] at hb)
    all_goals simp only [esz] at hn
    all_goals (try simp only [deref_bind] at h)
    · rw [prim_eq_rel ha hb h]; simp
    · rw [var_eq_ok _ _ h, ha, hb]; simp
    · rename_i a1 a2 a3 b1 b2 b3 _ _ _ _ _ _
      obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := expr_eq_rel_n n a1 (by omega) b1 _ _ ha.1 hb.1 c1 hc1
      split at h1
      · obtain ⟨c2, hc2, h2⟩ := bind_eq_ok h1
        have e2 := expr_eq_rel_n n a2 (by omega) b2 _ _ ha.2.1 hb.2.1 c2 hc2
        split at h2
        · have e3 := expr_eq_rel_n n a3 (by omega) b3 _ _ ha.2.2 hb.2.2 r h2
          subst e1 e2 e3; simp_all
        · simp only [Result.ok.injEq] at h2; subst h2 e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · rename_i a1 a2 b1 b2 _ _ _ _
      obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := expr_eq_rel_n n a1 (by omega) b1 _ _ ha.1 hb.1 c1 hc1
      split at h1
      · have e2 := expr_eq_rel_n n a2 (by omega) b2 _ _ ha.2 hb.2 r h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · rename_i a1 a2 b1 b2 _ _ _ _
      obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := expr_eq_rel_n n a1 (by omega) b1 _ _ ha.1 hb.1 c1 hc1
      split at h1
      · have e2 := expr_eq_rel_n n a2 (by omega) b2 _ _ ha.2 hb.2 r h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · rename_i o a1 p b1 _ _ _ _
      obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := unary_op_eq_rel ha.1 hb.1 hc1
      split at h1
      · have e2 := expr_eq_rel_n n a1 (by omega) b1 _ _ ha.2 hb.2 r h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · rename_i o a1 a2 p b1 b2 _ _ _ _ _ _
      obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := binary_op_eq_ok o p hc1
      rw [ha.1, hb.1] at e1
      split at h1
      · obtain ⟨c2, hc2, h2⟩ := bind_eq_ok h1
        have e2 := expr_eq_rel_n n a1 (by omega) b1 _ _ ha.2.1 hb.2.1 c2 hc2
        split at h2
        · have e3 := expr_eq_rel_n n a2 (by omega) b2 _ _ ha.2.2 hb.2.2 r h2
          subst e1 e2 e3; simp_all
        · simp only [Result.ok.injEq] at h2; subst h2 e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · rename_i a1 s b1 t _ _ _ _
      obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := expr_eq_rel_n n a1 (by omega) b1 _ _ ha.1 hb.1 c1 hc1
      split at h1
      · have e2 := bytes_eq_rel ha.2 hb.2 h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · rename_i a1 s b1 t _ _ _ _
      obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := expr_eq_rel_n n a1 (by omega) b1 _ _ ha.1 hb.1 c1 hc1
      split at h1
      · have e2 := bytes_eq_rel ha.2 hb.2 h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · rename_i a1 s l b1 t m _ _ _ _ _ _
      obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := expr_eq_rel_n n a1 (by omega) b1 _ _ ha.1 hb.1 c1 hc1
      split at h1
      · obtain ⟨c2, hc2, h2⟩ := bind_eq_ok h1
        have e2 := bytes_eq_rel ha.2.1 hb.2.1 hc2
        split at h2
        · have e3 := path_eq_rel ha.2.2 hb.2.2 h2
          subst e1 e2 e3; simp_all
        · simp only [Result.ok.injEq] at h2; subst h2 e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · rename_i xs ys xs' ys'
      rw [RExprs_iff] at ha hb
      rw [cedarc_kernel.eq.exprs_eq.eq_1] at h
      have := vec_eq_rel ha hb cedarc_kernel.eq.expr_eq (fun j hj hj' c hc => by
          have hj1 : j < xs'.length := ha.length_eq ▸ hj
          have hj2 : j < ys'.length := hb.length_eq ▸ hj'
          have ea := ha.get hj hj1
          have eb := hb.get hj' hj2
          simp only [List.get_eq_getElem] at ea eb
          have := evsz_get xs j hj
          rw [expr_eq_rel_n n _ (by omega) _ _ _ ea eb c hc, getElem?_eq_iff hj1 hj2]; simp)
        (cedarc_kernel.eq.exprs_eq_loop xs ys) (fun i => by rw [cedarc_kernel.eq.exprs_eq_loop.eq_1]) h
      rw [this]; simp
    · rename_i xs ys xs' ys'
      rw [RAttrExprs_iff] at ha hb
      rw [cedarc_kernel.eq.attr_exprs_eq.eq_1] at h
      have := vec_eq_rel ha hb cedarc_kernel.eq.attr_expr_eq (fun j hj hj' c hc => by
          have hj1 : j < xs'.length := ha.length_eq ▸ hj
          have hj2 : j < ys'.length := hb.length_eq ▸ hj'
          have ea := ha.get hj hj1
          have eb := hb.get hj' hj2
          simp only [List.get_eq_getElem] at ea eb
          have := avsz_get xs j hj
          rw [getElem?_eq_iff hj1 hj2]
          revert ea eb hc this
          generalize xs.val[j] = p; generalize ys.val[j] = q
          generalize xs'[j] = p'; generalize ys'[j] = q'
          obtain ⟨v, e⟩ := p; obtain ⟨w, f⟩ := q; obtain ⟨v', e'⟩ := p'; obtain ⟨w', f'⟩ := q'
          intro hc ea eb hsz
          rw [cedarc_kernel.eq.attr_expr_eq.eq_1] at hc
          obtain ⟨c1, hc1, h1⟩ := bind_eq_ok hc
          have e1 := bytes_eq_rel ea.1 eb.1 hc1
          split at h1
          · have e2 := expr_eq_rel_n n _ (by omega) _ _ _ ea.2 eb.2 c h1
            subst e1 e2; simp_all
          · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all)
        (cedarc_kernel.eq.attr_exprs_eq_loop xs ys)
        (fun i => by rw [cedarc_kernel.eq.attr_exprs_eq_loop.eq_1]) h
      rw [this]; simp
    · rename_i f xs g ys _ xs' _ ys'
      obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := ext_fun_eq_ok f g hc1
      rw [ha.1, hb.1] at e1
      split at h1
      · have hxs := (RExprs_iff _ _).mp ha.2
        have hys := (RExprs_iff _ _).mp hb.2
        rw [cedarc_kernel.eq.exprs_eq.eq_1] at h1
        have e2 := vec_eq_rel hxs hys cedarc_kernel.eq.expr_eq (fun j hj hj' c hc => by
            have hj1 : j < xs'.length := hxs.length_eq ▸ hj
            have hj2 : j < ys'.length := hys.length_eq ▸ hj'
            have ea := hxs.get hj hj1
            have eb := hys.get hj' hj2
            simp only [List.get_eq_getElem] at ea eb
            have := evsz_get xs j hj
            rw [expr_eq_rel_n n _ (by omega) _ _ _ ea eb c hc, getElem?_eq_iff hj1 hj2]; simp)
          (cedarc_kernel.eq.exprs_eq_loop xs ys) (fun i => by rw [cedarc_kernel.eq.exprs_eq_loop.eq_1]) h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all

theorem expr_eq_rel (a b : cedarc_kernel.types.Expr) (a' b' : Expr) (ha : RExpr a a') (hb : RExpr b b')
    (r : Bool) (h : cedarc_kernel.eq.expr_eq a b = ok r) : r = decide (a' = b') :=
  expr_eq_rel_n (esz a + 1) a (by omega) b a' b' ha hb r h

end KernelProofs
