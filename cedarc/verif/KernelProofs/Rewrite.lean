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

import KernelProofs.Typing
import KernelProofs.NormalizeM
import KernelProofs.Tree
import KernelProofs.Lists
import KernelProofs.Simplify
import CedarcSpec.OptPasses

/-!
# The rewrites of the optimization passes

Refinement of `kernel/src/rewrite.rs` and the single steps of `kernel/src/steps.rs` against
`CedarcSpec/Exec/Rewrite.lean` and the `run` of the `Step`s of `CedarcSpec/OptPasses.lean`:

* `dedup_conj_rel`: `dedup_conj` against `(dedupConj o).run`, for either observation `o`
  (the `run` is `retypeWith` for both);
* `norm_step_rel`: `norm_step` against `(normStep o).run`;
* `drop_dominated_rel`: `drop_dominated` against `dropDominated.run`.

They have the form of the other refinement theorems: if the Rust function returns `ok (Ok y)` on
inputs related to the Lean ones, `y` is related to what the Lean `run` returns. A Rust `seen`
vector is related to a Lean `seen` list by membership (`SeenRel`): the Lean functions only ask
whether an expression is in the list.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace KernelProofs

open Cedarc

/-! ### Membership and equality tests -/

theorem mem_expr_rel {l : alloc.vec.Vec cedarc_kernel.types.Expr} {L : List Expr}
    (hl : List.Forall₂ RExpr l.val L) {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x')
    {r : Bool} (h : cedarc_kernel.rewrite.mem_expr x l = ok r) : r = decide (x' ∈ L) := by
  have hll := hl.length_eq
  have := any_loop l.val.length (fun j => L[j]? = some x') (cedarc_kernel.rewrite.mem_expr_loop x l) (by
    intro i r h
    rw [cedarc_kernel.rewrite.mem_expr_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok he
      have ec := hl.get hi (by omega)
      simp only [List.get_eq_getElem] at ec
      have e := expr_eq_rel _ _ _ _ hx ec b hb
      rw [List.getElem?_eq_getElem (by omega : i.val < L.length), Option.some.injEq]
      refine Or.inl ⟨hi, ?_⟩
      split at h2
      · simp only [Result.ok.injEq] at h2; subst h2
        exact Or.inl ⟨by simpa [e, eq_comm] using ‹b = true›, rfl⟩
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inr ⟨by simpa [e, eq_comm] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
  have e := exists_idx_iff_mem_drop L x' 0
  have h0 : (0#usize : Usize).val = 0 := rfl
  rw [hll, h0] at this
  rw [List.drop_zero] at e
  rw [Bool.eq_iff_iff, decide_eq_true_iff, this]
  exact e

theorem cond_eq_rel {a b : cedarc_kernel.types.Condition} {a' b' : Condition}
    (ha : RCondition a a') (hb : RCondition b b') {r : Bool}
    (h : cedarc_kernel.rewrite.cond_eq a b = ok r) : r = decide (a' = b') := by
  unfold cedarc_kernel.rewrite.cond_eq at h
  obtain ⟨k, hk, h1⟩ := bind_eq_ok h
  obtain ⟨hka, hba⟩ := ha
  obtain ⟨hkb, hbb⟩ := hb
  obtain ⟨ka', ba'⟩ := a'
  obtain ⟨kb', bb'⟩ := b'
  simp only at hka hkb hba hbb
  have ek : k = decide (ka' = kb') := by
    unfold cedarc_kernel.rewrite.kind_eq at hk
    cases ha : a.kind <;> cases hb : b.kind <;> rw [ha, hb] at hk <;>
      simp only [Result.ok.injEq] at hk <;> subst hk <;>
      (rw [ha] at hka; rw [hb] at hkb; subst hka hkb; simp [absKind])
  split at h1
  · rename_i hk'
    rw [expr_eq_rel _ _ _ _ hba hbb r h1]
    rw [ek] at hk'
    have := of_decide_eq_true hk'
    subst this
    simp
  · rename_i hk'
    simp only [Result.ok.injEq] at h1; subst h1
    rw [ek] at hk'
    simp only [decide_eq_true_eq] at hk'
    simp [hk']

theorem mem_cond_rel {l : alloc.vec.Vec cedarc_kernel.types.Condition} {L : List Condition}
    (hl : List.Forall₂ RCondition l.val L) {x : cedarc_kernel.types.Condition} {x' : Condition}
    (hx : RCondition x x') {r : Bool} (h : cedarc_kernel.rewrite.mem_cond x l = ok r) :
    r = decide (x' ∈ L) := by
  have hll := hl.length_eq
  have := any_loop l.val.length (fun j => L[j]? = some x') (cedarc_kernel.rewrite.mem_cond_loop x l) (by
    intro i r h
    rw [cedarc_kernel.rewrite.mem_cond_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok he
      have ec := hl.get hi (by omega)
      simp only [List.get_eq_getElem] at ec
      have e := cond_eq_rel hx ec hb
      rw [List.getElem?_eq_getElem (by omega : i.val < L.length), Option.some.injEq]
      refine Or.inl ⟨hi, ?_⟩
      split at h2
      · simp only [Result.ok.injEq] at h2; subst h2
        exact Or.inl ⟨by simpa [e, eq_comm] using ‹b = true›, rfl⟩
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inr ⟨by simpa [e, eq_comm] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
  have e := exists_idx_iff_mem_drop L x' 0
  have h0 : (0#usize : Usize).val = 0 := rfl
  rw [hll, h0] at this
  rw [List.drop_zero] at e
  rw [Bool.eq_iff_iff, decide_eq_true_iff, this]
  exact e

/-- `conds_sub q p` is `q.all fun c => decide (c ∈ p)`. -/
theorem conds_sub_rel {q p : alloc.vec.Vec cedarc_kernel.types.Condition} {Q P : List Condition}
    (hq : List.Forall₂ RCondition q.val Q) (hp : List.Forall₂ RCondition p.val P) {r : Bool}
    (h : cedarc_kernel.rewrite.conds_sub q p = ok r) : r = Q.all fun c => decide (c ∈ P) := by
  have hqq := hq.length_eq
  unfold cedarc_kernel.rewrite.conds_sub at h
  refine all_rel Q (fun c => decide (c ∈ P)) (cedarc_kernel.rewrite.conds_sub_loop q p) ?_ h
  intro i r h
  rw [cedarc_kernel.rewrite.conds_sub_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨e, he, h1⟩ := bind_eq_ok h
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    obtain ⟨_, rfl⟩ := index_eq_ok he
    have ec := hq.get hi (by omega)
    simp only [List.get_eq_getElem] at ec
    have e := mem_cond_rel hp ec hb
    refine Or.inl ⟨by omega, ?_⟩
    split at h2
    · rename_i hb'
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      refine Or.inr ⟨by simpa [e] using hb', i1, add1_eq_ok hi1, h3⟩
    · rename_i hb'
      simp only [Result.ok.injEq] at h2; subst h2
      exact Or.inl ⟨by simpa [e] using hb', rfl⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem conds_eq_rel {a b : alloc.vec.Vec cedarc_kernel.types.Condition} {A B : List Condition}
    (ha : List.Forall₂ RCondition a.val A) (hb : List.Forall₂ RCondition b.val B) {r : Bool}
    (h : cedarc_kernel.rewrite.conds_eq a b = ok r) : r = decide (A = B) := by
  unfold cedarc_kernel.rewrite.conds_eq at h
  refine vec_eq_rel ha hb cedarc_kernel.rewrite.cond_eq ?_
    (cedarc_kernel.rewrite.conds_eq_loop a b) ?_ (r := r) ?_
  · intro j hj hj' c hc
    have ea := ha.get hj (by have := ha.length_eq; omega)
    have eb := hb.get hj' (by have := hb.length_eq; omega)
    simp only [List.get_eq_getElem] at ea eb
    rw [cond_eq_rel ea eb hc]
    have := ha.length_eq; have := hb.length_eq
    simp [List.getElem?_eq_getElem (by omega : j < A.length),
      List.getElem?_eq_getElem (by omega : j < B.length)]
  · intro i
    rw [cedarc_kernel.rewrite.conds_eq_loop.eq_1]
  · simpa using h

/-! ### `dedupList` and its callers -/

/-- The Rust vector `seen` holds the expressions of the Lean list `S`, in some order and with
    some repetition. -/
def SeenRel (seen : alloc.vec.Vec cedarc_kernel.types.Expr) (S : List Expr) : Prop :=
  ∃ S', List.Forall₂ RExpr seen.val S' ∧ ∀ y, y ∈ S' ↔ y ∈ S

theorem seen_mem {seen : alloc.vec.Vec cedarc_kernel.types.Expr} {S : List Expr}
    (hs : SeenRel seen S) {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {r : Bool}
    (h : cedarc_kernel.rewrite.mem_expr x seen = ok r) : r = decide (x' ∈ S) := by
  obtain ⟨S', h1, h2⟩ := hs
  rw [mem_expr_rel h1 hx h]
  simp [h2]

theorem dedup_list_rel {seen xs : alloc.vec.Vec cedarc_kernel.types.Expr} {S L : List Expr}
    (hs : SeenRel seen S) (hl : List.Forall₂ RExpr xs.val L) {r}
    (h : cedarc_kernel.rewrite.dedup_list seen xs = ok r) :
    List.Forall₂ RExpr r.val (Rewrite.dedupList S L) := by
  have hll := hl.length_eq
  have key : ∀ (k : Nat) (K : List Expr) (out : alloc.vec.Vec cedarc_kernel.types.Expr)
      (i : Usize) {r}, L.length - i.val = k → List.Forall₂ RExpr out.val K → i.val ≤ L.length →
      cedarc_kernel.rewrite.dedup_list_loop seen xs out i = ok r →
      List.Forall₂ RExpr r.val (K ++ Rewrite.dedupList (K.reverse ++ S) (L.drop i.val)) := by
    intro k
    induction k with
    | zero =>
      intro K out i r hk hK hi h
      rw [cedarc_kernel.rewrite.dedup_list_loop.eq_1] at h
      split at h
      · rename_i hi2; rw [usize_lt_len] at hi2; omega
      · simp only [Result.ok.injEq] at h; subst h
        rw [List.drop_eq_nil_of_le (by omega)]
        simpa [Rewrite.dedupList] using hK
    | succ k ih =>
      intro K out i r hk hK hi h
      rw [cedarc_kernel.rewrite.dedup_list_loop.eq_1] at h
      split at h
      · rename_i hi2; rw [usize_lt_len] at hi2
        obtain ⟨e, he, h1⟩ := bind_eq_ok h
        obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
        obtain ⟨_, rfl⟩ := index_eq_ok he
        have ec := hl.get hi2 (by omega)
        simp only [List.get_eq_getElem] at ec
        have eb := seen_mem hs ec hb
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i2, hi2', h4⟩ := bind_eq_ok h3
        have hi2v := add1_eq_ok hi2'
        have hdrop : L.drop i.val = L[i.val] :: L.drop (i.val + 1) := by
          rw [List.drop_eq_getElem_cons (by omega)]
        rw [hdrop]
        -- the cases of the two tests
        by_cases hS : L[i.val] ∈ S
        · have hb' : b = true := by rw [eb]; simpa using hS
          rw [hb'] at ho; simp only [↓reduceIte, Result.ok.injEq] at ho; subst ho
          have := ih K out i2 (by omega) hK (by omega) h4
          rw [hi2v] at this
          have hm : L[i.val] ∈ K.reverse ++ S := by simp [hS]
          simp only [Rewrite.dedupList, hm, ↓reduceIte]
          exact this
        · have hb' : b = false := by rw [eb]; simpa using hS
          rw [hb'] at ho
          simp only [Bool.false_eq_true, ↓reduceIte] at ho
          obtain ⟨b1, hb1, ho1⟩ := bind_eq_ok ho
          have eb1 := mem_expr_rel hK ec hb1
          by_cases hK' : L[i.val] ∈ K
          · have hb1' : b1 = true := by rw [eb1]; simpa using hK'
            rw [hb1'] at ho1; simp only [↓reduceIte, Result.ok.injEq] at ho1; subst ho1
            have := ih K out i2 (by omega) hK (by omega) h4
            rw [hi2v] at this
            have hm : L[i.val] ∈ K.reverse ++ S := by simp [hK']
            simp only [Rewrite.dedupList, hm, ↓reduceIte]
            exact this
          · have hb1' : b1 = false := by rw [eb1]; simpa using hK'
            rw [hb1'] at ho1
            simp only [Bool.false_eq_true, ↓reduceIte] at ho1
            obtain ⟨e1, he1, ho2⟩ := bind_eq_ok ho1
            rw [clone_expr_ok _ _ he1] at ho2
            have hv := push_eq_ok ho2
            have hK2 : List.Forall₂ RExpr out1.val (K ++ [L[i.val]]) := by
              rw [hv]
              exact List.rel_append hK (List.Forall₂.cons ec List.Forall₂.nil)
            have := ih (K ++ [L[i.val]]) out1 i2 (by omega) hK2 (by omega) h4
            rw [hi2v] at this
            have hm : L[i.val] ∉ K.reverse ++ S := by simp [hS, hK']
            simp only [Rewrite.dedupList, hm, ↓reduceIte]
            simpa [List.reverse_append, List.append_assoc] using this
      · rename_i hi2; rw [usize_lt_len] at hi2; omega
  have := key _ [] (alloc.vec.Vec.new _) 0#usize rfl List.Forall₂.nil (by simp) (by
    unfold cedarc_kernel.rewrite.dedup_list at h; exact h)
  simpa using this

theorem fold_l_rel {l : alloc.vec.Vec cedarc_kernel.types.Expr} {L : List Expr}
    (hl : List.Forall₂ RExpr l.val L) {e} (h : cedarc_kernel.rewrite.fold_l l = ok e) :
    RExpr e (Rewrite.foldL L) := by
  unfold cedarc_kernel.rewrite.fold_l at h
  dsimp only at h
  split at h
  · rename_i h0
    simp only [Result.ok.injEq] at h; subst h
    have : l.val.length = 0 := by
      have := congrArg UScalar.val h0
      simpa [alloc.vec.Vec.len] using this
    have hl0 := hl.length_eq
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    simp [Rewrite.foldL, RExpr, RPrim]
  · rename_i h0
    have hlen : l.val.length ≠ 0 := by
      intro hz; apply h0; apply UScalar.eq_of_val_eq; simpa [alloc.vec.Vec.len] using hz
    have hl0 := hl.length_eq
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < L.length)
    have hv : (alloc.vec.Vec.len l).val = l.val.length := by simp [alloc.vec.Vec.len]
    simp only [List.length_cons] at hl0
    obtain ⟨hL, ef⟩ := fold_and_rel hl (alloc.vec.Vec.len l) (by rw [hv]; omega)
      (by rw [hv]; simp only [List.length_cons]; omega) h
    rw [hv, hl0] at ef
    simpa [Rewrite.foldL] using ef

theorem dedup_body_rel {seen : alloc.vec.Vec cedarc_kernel.types.Expr} {S : List Expr}
    (hs : SeenRel seen S) {b : cedarc_kernel.types.Expr} {b' : Expr} (hb : RExpr b b') {e}
    (h : cedarc_kernel.rewrite.dedup_body seen b = ok e) : RExpr e (Rewrite.dedupBody S b') := by
  unfold cedarc_kernel.rewrite.dedup_body at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  exact fold_l_rel (dedup_list_rel hs (spine_list_rel' hb hv) hv1) h2

theorem cond_seen_rel {c : cedarc_kernel.types.Condition} {c' : Condition} (hc : RCondition c c') {r}
    (h : cedarc_kernel.rewrite.cond_seen c = ok r) :
    List.Forall₂ RExpr r.val (Rewrite.condSeen c') := by
  unfold cedarc_kernel.rewrite.cond_seen at h
  obtain ⟨e, he, h1⟩ := bind_eq_ok h
  obtain ⟨out, ho, h2⟩ := bind_eq_ok h1
  have e0 := condition_to_expr_rel hc he
  have hov := push_eq_ok ho
  obtain ⟨hk, hb⟩ := hc
  unfold Rewrite.condSeen
  cases hck : c.kind <;> rw [hck] at h2 hk <;> simp only [absKind] at hk <;> rw [← hk]
  · obtain ⟨sp, hsp, h3⟩ := bind_eq_ok h2
    obtain ⟨⟨out1, o2⟩, ho1, h4⟩ := bind_eq_ok h3
    simp at h4; subst h4
    obtain ⟨hv1, _⟩ := append_eq_ok ho1
    have := spine_list_rel' hb hsp
    rw [hv1, hov]
    simp only [alloc.vec.Vec.new, List.nil_append]
    exact List.Forall₂.cons e0 this
  · simp only [Result.ok.injEq] at h2; subst h2
    rw [hov]
    simp only [alloc.vec.Vec.new, List.nil_append]
    exact List.Forall₂.cons e0 List.Forall₂.nil

theorem dedup_cond_rel {seen : alloc.vec.Vec cedarc_kernel.types.Expr} {S : List Expr}
    (hs : SeenRel seen S) {c : cedarc_kernel.types.Condition} {c' : Condition} (hc : RCondition c c')
    {r} (h : cedarc_kernel.rewrite.dedup_cond seen c = ok r) :
    RCondition r (Rewrite.dedupCond S c') := by
  unfold cedarc_kernel.rewrite.dedup_cond at h
  obtain ⟨hk, hb⟩ := hc
  unfold Rewrite.dedupCond
  cases hck : c.kind <;> rw [hck] at h hk <;> simp only [absKind] at hk <;> rw [← hk]
  · obtain ⟨e, he, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    exact ⟨rfl, dedup_body_rel hs hb he⟩
  · have := clone_condition_ok _ _ h
    subst this
    exact ⟨by rw [hck]; exact hk, hb⟩

theorem dedup_conds_rel {seen : alloc.vec.Vec cedarc_kernel.types.Expr} {S : List Expr}
    (hs : SeenRel seen S) {cs : alloc.vec.Vec cedarc_kernel.types.Condition} {C : List Condition}
    (hc : List.Forall₂ RCondition cs.val C) {r}
    (h : cedarc_kernel.rewrite.dedup_conds seen cs = ok r) :
    List.Forall₂ RCondition r.val (Rewrite.dedupConds S C) := by
  have hcl := hc.length_eq
  have key : ∀ (k : Nat) (seen : alloc.vec.Vec cedarc_kernel.types.Expr) (S : List Expr)
      (O : List Condition) (out : alloc.vec.Vec cedarc_kernel.types.Condition)
      (i : Usize) {r}, C.length - i.val = k → SeenRel seen S →
      List.Forall₂ RCondition out.val O → i.val ≤ C.length →
      cedarc_kernel.rewrite.dedup_conds_loop seen cs out i = ok r →
      List.Forall₂ RCondition r.val (O ++ Rewrite.dedupConds S (C.drop i.val)) := by
    intro k
    induction k with
    | zero =>
      intro seen S O out i r hk hs hO hi h
      rw [cedarc_kernel.rewrite.dedup_conds_loop.eq_1] at h
      split at h
      · rename_i hi2; rw [usize_lt_len] at hi2; omega
      · simp only [Result.ok.injEq] at h; subst h
        rw [List.drop_eq_nil_of_le (by omega)]
        simpa [Rewrite.dedupConds] using hO
    | succ k ih =>
      intro seen S O out i r hk hs hO hi h
      rw [cedarc_kernel.rewrite.dedup_conds_loop.eq_1] at h
      split at h
      · rename_i hi2; rw [usize_lt_len] at hi2
        obtain ⟨c, hcx, h1⟩ := bind_eq_ok h
        obtain ⟨c1, hc1, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨sv, hsv, h4⟩ := bind_eq_ok h3
        obtain ⟨⟨seen1, o2⟩, hap, h5⟩ := bind_eq_ok h4
        obtain ⟨i2, hi2', h6⟩ := bind_eq_ok h5
        obtain ⟨_, rfl⟩ := index_eq_ok hcx
        have ec := hc.get hi2 (by omega)
        simp only [List.get_eq_getElem] at ec
        have ed := dedup_cond_rel hs ec hc1
        have es := cond_seen_rel ec hsv
        obtain ⟨hav, _⟩ := append_eq_ok hap
        have hi2v := add1_eq_ok hi2'
        have hseen : SeenRel seen1 (Rewrite.condSeen C[i.val] ++ S) := by
          obtain ⟨S', hS1, hS2⟩ := hs
          refine ⟨S' ++ Rewrite.condSeen C[i.val], ?_, ?_⟩
          · rw [hav]; exact List.rel_append hS1 es
          · intro y; simp [hS2, or_comm]
        have hO2 : List.Forall₂ RCondition out1.val (O ++ [Rewrite.dedupCond S C[i.val]]) := by
          rw [push_eq_ok ho]; exact List.rel_append hO (List.Forall₂.cons ed List.Forall₂.nil)
        have := ih seen1 _ _ out1 i2 (by omega) hseen hO2 (by omega) h6
        rw [hi2v] at this
        rw [List.drop_eq_getElem_cons (by omega), Rewrite.dedupConds]
        simpa [List.append_assoc] using this
      · rename_i hi2; rw [usize_lt_len] at hi2; omega
  have := key _ seen S [] (alloc.vec.Vec.new _) 0#usize rfl hs List.Forall₂.nil (by simp) (by
    unfold cedarc_kernel.rewrite.dedup_conds at h; exact h)
  simpa using this

theorem dedup_policy_rel {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p') {r}
    (h : cedarc_kernel.rewrite.dedup_policy p = ok r) : RPolicy r (Rewrite.dedupPolicy p') := by
  unfold cedarc_kernel.rewrite.dedup_policy at h
  obtain ⟨e, he, h1⟩ := bind_eq_ok h
  obtain ⟨seen, hs, h2⟩ := bind_eq_ok h1
  obtain ⟨e1, he1, h3⟩ := bind_eq_ok h2
  obtain ⟨seen1, hs1, h4⟩ := bind_eq_ok h3
  obtain ⟨e2, he2, h5⟩ := bind_eq_ok h4
  obtain ⟨seen2, hs2, h6⟩ := bind_eq_ok h5
  obtain ⟨v, hv, h7⟩ := bind_eq_ok h6
  obtain ⟨_, _, hps, has, hrs, hcs⟩ := hp
  have r0 : RExpr e (p'.principalScope.toExpr) := by
    unfold cedarc_kernel.policy.principal_scope_to_expr at he
    simpa [principalScope_toExpr, absVar] using scope_to_expr_rel hps _ he
  have r1 : RExpr e1 (p'.actionScope.toExpr) := action_scope_to_expr_rel has he1
  have r2 : RExpr e2 (p'.resourceScope.toExpr) := by
    unfold cedarc_kernel.policy.resource_scope_to_expr at he2
    simpa [resourceScope_toExpr, absVar] using scope_to_expr_rel hrs _ he2
  have hsr : SeenRel seen2 [p'.principalScope.toExpr, p'.actionScope.toExpr, p'.resourceScope.toExpr] := by
    refine ⟨_, ?_, fun y => Iff.rfl⟩
    rw [push_eq_ok hs2, push_eq_ok hs1, push_eq_ok hs]
    simp only [alloc.vec.Vec.new, List.nil_append]
    exact List.Forall₂.cons r0 (List.Forall₂.cons r1 (List.Forall₂.cons r2 List.Forall₂.nil))
  exact with_conditions_rel ⟨‹_›, ‹_›, hps, has, hrs, hcs⟩ (dedup_conds_rel hsr hcs hv) h7

/-! ### `dominates` and `dropDom` -/

theorem ps_eq_iff (a b : PrincipalScope) : a = b ↔ a.scope = b.scope := by
  cases a; cases b; simp [PrincipalScope.scope]

theorem rs_eq_iff (a b : ResourceScope) : a = b ↔ a.scope = b.scope := by
  cases a; cases b; simp [ResourceScope.scope]

theorem scope_eq_rel {a b : cedarc_kernel.types.Scope} {a' b' : Scope} (ha : RScope a a')
    (hb : RScope b b') {r : Bool} (h : cedarc_kernel.rewrite.scope_eq a b = ok r) :
    r = decide (a' = b') := by
  unfold cedarc_kernel.rewrite.scope_eq at h
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp only [RScope] at ha hb <;>
    first | exact ha.elim | exact hb.elim | skip
  all_goals first
    | (simp only [Result.ok.injEq] at h; subst h; simp)
    | (rw [uid_eq_rel ha hb h]; simp)
    | (rw [name_eq_rel ha hb h]; simp)
    | (obtain ⟨b1, hb1, h1⟩ := bind_eq_ok h
       have e1 := name_eq_rel ha.1 hb.1 hb1
       split at h1
       · rename_i hbt
         rw [uid_eq_rel ha.2 hb.2 h1]
         rw [e1] at hbt
         have := of_decide_eq_true hbt
         subst this
         simp
       · rename_i hbt
         simp only [Result.ok.injEq] at h1; subst h1
         rw [e1] at hbt
         simp only [decide_eq_true_eq] at hbt
         simp [hbt])

theorem action_scope_eq_rel {a b : cedarc_kernel.types.ActionScope} {a' b' : ActionScope}
    (ha : RActionScope a a') (hb : RActionScope b b') {r : Bool}
    (h : cedarc_kernel.rewrite.action_scope_eq a b = ok r) : r = decide (a' = b') := by
  unfold cedarc_kernel.rewrite.action_scope_eq at h
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp only [RActionScope] at ha hb <;>
    first | exact ha.elim | exact hb.elim | skip
  · rw [scope_eq_rel ha hb h]; simp
  · simp only [Result.ok.injEq] at h; subst h; simp
  · simp only [Result.ok.injEq] at h; subst h; simp
  · rw [uids_eq_rel ha hb h]; simp

theorem effect_eq_rel {a b : cedarc_kernel.types.Effect} {r : Bool}
    (h : cedarc_kernel.rewrite.effect_eq a b = ok r) : r = decide (absEffect a = absEffect b) := by
  unfold cedarc_kernel.rewrite.effect_eq at h
  cases a <;> cases b <;> simp only [Result.ok.injEq] at h <;> subst h <;> simp [absEffect]

theorem dominates_rel {q p : cedarc_kernel.types.Policy} {q' p' : Policy} (hq : RPolicy q q')
    (hp : RPolicy p p') {r : Bool} (h : cedarc_kernel.rewrite.dominates q p = ok r) :
    r = Rewrite.dominates q' p' := by
  unfold cedarc_kernel.rewrite.dominates at h
  obtain ⟨_, hqe, hqp, hqa, hqr, hqc⟩ := hq
  obtain ⟨_, hpe, hpp, hpa, hpr, hpc⟩ := hp
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  have e0 := effect_eq_rel hb
  rw [hqe, hpe] at e0
  simp only [Rewrite.dominates, ps_eq_iff, rs_eq_iff]
  split at h1
  · rename_i c0
    rw [e0] at c0; simp only [decide_eq_true_eq] at c0
    obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
    have e1 := scope_eq_rel hqp hpp hb1
    split at h2
    · rename_i c1
      rw [e1] at c1; simp only [decide_eq_true_eq] at c1
      obtain ⟨b2, hb2, h3⟩ := bind_eq_ok h2
      have e2 := action_scope_eq_rel hqa hpa hb2
      split at h3
      · rename_i c2
        rw [e2] at c2; simp only [decide_eq_true_eq] at c2
        obtain ⟨b3, hb3, h4⟩ := bind_eq_ok h3
        have e3 := scope_eq_rel hqr hpr hb3
        split at h4
        · rename_i c3
          rw [e3] at c3; simp only [decide_eq_true_eq] at c3
          rw [conds_sub_rel hqc hpc h4]
          simp [c0, c1, c2, c3]
        · rename_i c3
          rw [e3] at c3; simp only [decide_eq_true_eq] at c3
          simp only [Result.ok.injEq] at h4; subst h4
          simp [c3]
      · rename_i c2
        rw [e2] at c2; simp only [decide_eq_true_eq] at c2
        simp only [Result.ok.injEq] at h3; subst h3
        simp [c2]
    · rename_i c1
      rw [e1] at c1; simp only [decide_eq_true_eq] at c1
      simp only [Result.ok.injEq] at h2; subst h2
      simp [c1]
  · rename_i c0
    rw [e0] at c0; simp only [decide_eq_true_eq] at c0
    simp only [Result.ok.injEq] at h1; subst h1
    simp [c0]

theorem dominated_before_rel {its : alloc.vec.Vec cedarc_kernel.tree.Item} {L : List Pass.Item}
    (hl : List.Forall₂ RItem its.val L) (i : Usize) (hi : i.val < L.length) {r : Bool}
    (h : cedarc_kernel.rewrite.dominated_before its i = ok r) :
    r = (L.take i.val).reverse.any (fun q => Rewrite.dominates q.2.1 L[i.val].2.1) := by
  have hll := hl.length_eq
  have := any_loop i.val (fun j => ∃ hj : j < L.length, Rewrite.dominates L[j].2.1 L[i.val].2.1 = true)
    (cedarc_kernel.rewrite.dominated_before_loop its i) (by
      intro j r h
      rw [cedarc_kernel.rewrite.dominated_before_loop.eq_1] at h
      split at h
      · rename_i hj; rw [UScalar.lt_equiv] at hj
        simp only [deref_bind] at h
        obtain ⟨i1, hi1, h1⟩ := bind_eq_ok h
        obtain ⟨i2, hi2, h2⟩ := bind_eq_ok h1
        obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
        obtain ⟨hj1, rfl⟩ := index_eq_ok hi1
        obtain ⟨hj2, rfl⟩ := index_eq_ok hi2
        have e1 := hl.get hj1 (by omega)
        have e2 := hl.get hj2 (by omega)
        simp only [List.get_eq_getElem] at e1 e2
        have e := dominates_rel e1.2.1 e2.2.1 hb
        refine Or.inl ⟨hj, ?_⟩
        split at h3
        · rename_i hb'
          simp only [Result.ok.injEq] at h3; subst h3
          exact Or.inl ⟨⟨by omega, by rw [← e]; exact hb'⟩, rfl⟩
        · rename_i hb'
          obtain ⟨j1, hj1', h4⟩ := bind_eq_ok h3
          refine Or.inr ⟨fun ⟨_, hh⟩ => hb' (by rw [e]; exact hh), j1, add1_eq_ok hj1', h4⟩
      · rename_i hj; rw [UScalar.lt_equiv] at hj
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
  rw [Bool.eq_iff_iff, List.any_eq_true, this]
  constructor
  · rintro ⟨j, _, hj, hjl, hd⟩
    exact ⟨L[j], by
      rw [List.mem_reverse]
      exact List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩, hd⟩
  · rintro ⟨x, hx, hd⟩
    rw [List.mem_reverse] at hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_take] at hj
    refine ⟨j, Nat.zero_le _, by omega, by omega, ?_⟩
    simpa using hd

theorem drop_dom_rel {its : alloc.vec.Vec cedarc_kernel.tree.Item} {L : List Pass.Item}
    (hl : List.Forall₂ RItem its.val L) {r}
    (h : cedarc_kernel.rewrite.drop_dom its = ok r) :
    List.Forall₂ RItem r.val (Rewrite.dropDom [] L) := by
  have hll := hl.length_eq
  have key : ∀ (k : Nat) (O : List Pass.Item) (out : alloc.vec.Vec cedarc_kernel.tree.Item)
      (i : Usize) {r}, L.length - i.val = k → List.Forall₂ RItem out.val O → i.val ≤ L.length →
      cedarc_kernel.rewrite.drop_dom_loop its out i = ok r →
      List.Forall₂ RItem r.val (O ++ Rewrite.dropDom (L.take i.val).reverse (L.drop i.val)) := by
    intro k
    induction k with
    | zero =>
      intro O out i r hk hO hi h
      rw [cedarc_kernel.rewrite.drop_dom_loop.eq_1] at h
      split at h
      · rename_i hi2; rw [usize_lt_len] at hi2; omega
      · simp only [Result.ok.injEq] at h; subst h
        rw [List.drop_eq_nil_of_le (by omega)]
        simpa [Rewrite.dropDom] using hO
    | succ k ih =>
      intro O out i r hk hO hi h
      rw [cedarc_kernel.rewrite.drop_dom_loop.eq_1] at h
      split at h
      · rename_i hi2; rw [usize_lt_len] at hi2
        obtain ⟨b, hb, h1⟩ := bind_eq_ok h
        obtain ⟨out1, ho, h2⟩ := bind_eq_ok h1
        obtain ⟨i2, hi2', h3⟩ := bind_eq_ok h2
        have eb := dominated_before_rel hl i (by omega) hb
        have hi2v := add1_eq_ok hi2'
        have ec := hl.get hi2 (by omega)
        simp only [List.get_eq_getElem] at ec
        have hT : (L.take (i.val + 1)).reverse = L[i.val] :: (L.take i.val).reverse := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
        have hdrop : L.drop i.val = L[i.val] :: L.drop (i.val + 1) := by
          rw [List.drop_eq_getElem_cons (by omega)]
        rw [hdrop, Rewrite.dropDom]
        cases hbb : b
        · rw [hbb] at ho
          simp only [Bool.false_eq_true, ↓reduceIte] at ho
          obtain ⟨i3, hi3, ho1⟩ := bind_eq_ok ho
          obtain ⟨i4, hi4, ho2⟩ := bind_eq_ok ho1
          obtain ⟨_, rfl⟩ := index_eq_ok hi3
          rw [clone_item_ok _ hi4] at ho2
          have hO2 : List.Forall₂ RItem out1.val (O ++ [L[i.val]]) := by
            rw [push_eq_ok ho2]; exact List.rel_append hO (List.Forall₂.cons ec List.Forall₂.nil)
          have := ih _ out1 i2 (by omega) hO2 (by omega) h3
          rw [hi2v, hT] at this
          have hnd : (L.take i.val).reverse.any (fun q => Rewrite.dominates q.2.1 L[i.val].2.1) = false := by
            rw [← eb, hbb]
          simp only [hnd, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
          simpa [List.append_assoc] using this
        · rw [hbb] at ho
          simp only [↓reduceIte, Result.ok.injEq] at ho; subst ho
          have := ih _ out i2 (by omega) hO (by omega) h3
          rw [hi2v, hT] at this
          have hd : (L.take i.val).reverse.any (fun q => Rewrite.dominates q.2.1 L[i.val].2.1) = true := by
            rw [← eb, hbb]
          simp only [hd, ↓reduceIte, List.nil_append]
          exact this
      · rename_i hi2; rw [usize_lt_len] at hi2; omega
  have := key _ [] (alloc.vec.Vec.new _) 0#usize rfl List.Forall₂.nil (by simp) (by
    unfold cedarc_kernel.rewrite.drop_dom at h; exact h)
  simpa using this

theorem norm_step_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    {a : cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr}
    {a' : Policy × Merged.MTypedExpr} (ha : RPM a a') (o : OptPasses.Obs) {y}
    (h : cedarc_kernel.steps.norm_step envs a = ok (.Ok y)) :
    RPM y ((OptPasses.normStep o).run envs' a') := by
  obtain ⟨p, m⟩ := a
  obtain ⟨p', m'⟩ := a'
  unfold cedarc_kernel.steps.norm_step at h
  exact norm_merged_rel ha.1 ha.2 h

theorem drop_dominated_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    {its : alloc.vec.Vec cedarc_kernel.tree.Item} {L : List Pass.Item}
    (hl : List.Forall₂ RItem its.val L) {y}
    (h : cedarc_kernel.steps.drop_dominated envs its = ok (.Ok y)) :
    List.Forall₂ RItem y.val (OptPasses.dropDominated.run envs' L) := by
  unfold cedarc_kernel.steps.drop_dominated at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  have := okOk_inj h1; subst this
  exact drop_dom_rel hl hv

/-! ### The steps -/

/-- `dedup_conj` is the `run` of `dedupConj o` (`retypeWith`), for either observation. -/
theorem dedup_conj_rel (o : OptPasses.Obs) {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs')
    {a : cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr}
    {a' : Policy × Merged.MTypedExpr} (ha : RPM a a') {y}
    (h : cedarc_kernel.rewrite.dedup_conj envs a = ok (.Ok y)) :
    RPM y ((OptPasses.dedupConj o).run envs' a') := by
  obtain ⟨p, m⟩ := a
  obtain ⟨p', m'⟩ := a'
  obtain ⟨hp, hm⟩ := ha
  unfold cedarc_kernel.rewrite.dedup_conj at h
  obtain ⟨q, hq, h1⟩ := bind_eq_ok h
  obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
  have eq := dedup_policy_rel hp hq
  have eb := conds_eq_rel eq.2.2.2.2.2 hp.2.2.2.2.2 hb
  show RPM y (Rewrite.retypeWith envs' (p', m'))
  unfold Rewrite.retypeWith
  split at h2
  · rename_i hb'
    have hc : (Rewrite.dedupPolicy p').condition = p'.condition :=
      of_decide_eq_true (by rw [← eb, hb'])
    have hy := okOk_inj h2
    simp only [hc, ↓reduceIte]
    rw [← hy]; exact ⟨hp, hm⟩
  · rename_i hb'
    have hc : ¬ ((Rewrite.dedupPolicy p').condition = p'.condition) := fun hc =>
      hb' (by rw [eb]; exact decide_eq_true hc)
    simp only [hc, ↓reduceIte]
    obtain ⟨r, hr, h3⟩ := bind_eq_ok h2
    have em := merged_in_rel eq he hr
    cases hmi : mergedIn (Rewrite.dedupPolicy p') envs' with
    | ok n' =>
      rw [hmi] at em
      cases r with
      | Ok n =>
        have hy := okOk_inj h3
        rw [← hy]; exact ⟨eq, em⟩
      | Err _ => simp [RExc] at em
    | error _ =>
      rw [hmi] at em
      cases r with
      | Ok n => simp [RExc] at em
      | Err _ =>
        have hy := okOk_inj h3
        rw [← hy]; exact ⟨hp, hm⟩

end KernelProofs
