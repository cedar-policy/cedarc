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

import CedarcProofs.Types

/-!
# Capability and read lists

`caps_union`, `caps_inter`, `caps_has_attr` are `List.union`, `List.inter` and membership on
`Capabilities` (a `List (Expr × Key)`); `reads_contains`, `unguarded`, `append_reads`,
`cat_reads`, `and_reads` are their Lean namesakes on `List (Expr × Attr)`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc

namespace CedarcProofs

/-! ### List facts -/

theorem exists_idx_iff_mem_drop {α} (l : List α) (x : α) (i : Nat) :
    (∃ j, i ≤ j ∧ j < l.length ∧ l[j]? = some x) ↔ x ∈ l.drop i := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, h1, _, h3⟩; exact ⟨j - i, by rw [List.getElem?_drop]; rw [Nat.add_sub_cancel' h1]; exact h3⟩
  · rintro ⟨k, hk⟩
    rw [List.getElem?_drop] at hk
    have : i + k < l.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hk; simp at hk
    exact ⟨i + k, by omega, this, hk⟩

theorem forall₂_filterMap {β γ : Type} {R : β → γ → Prop} (l : List γ) :
    ∀ {js : List Nat} {ys : List β},
      List.Forall₂ (fun j y => ∃ x, l[j]? = some x ∧ R y x) js ys →
      List.Forall₂ R ys (js.filterMap (l[·]?))
  | [], [], .nil => .nil
  | j :: js, y :: ys, .cons ⟨x, hx, hr⟩ hf => by
    simp only [List.filterMap_cons, hx]
    exact .cons hr (forall₂_filterMap l hf)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem filterMap_range' {α} (l : List α) :
    ∀ i, (List.range' i (l.length - i)).filterMap (l[·]?) = l.drop i := by
  intro i
  induction hm : l.length - i generalizing i with
  | zero => simp [List.drop_eq_nil_of_le (by omega : l.length ≤ i)]
  | succ m ih =>
    rw [List.range'_succ, List.filterMap_cons, List.getElem?_eq_getElem (by omega),
      List.drop_eq_getElem_cons (by omega), ih (i + 1) (by omega)]

/-- A map loop's elements, against the Lean list they are related to. -/
theorem forall₂_of_range {β γ : Type} {R : β → γ → Prop} (l : List γ) {ys : List β}
    (h : List.Forall₂ (fun j y => ∃ x, l[j]? = some x ∧ R y x) (List.range' 0 (l.length - 0)) ys) :
    List.Forall₂ R ys l := by
  have := forall₂_filterMap l h
  rwa [filterMap_range', List.drop_zero] at this

/-! ### `List.union` by indices -/

def unionKeep {α} [BEq α] (l1 l2 : List α) (j : Nat) : Bool :=
  match l1[j]? with
  | some x => !(l1.drop (j + 1)).elem x && !l2.elem x
  | none => false

theorem union_idx {α} [BEq α] [LawfulBEq α] (l1 l2 : List α) :
    ∀ i, ((List.range' i (l1.length - i)).filter (unionKeep l1 l2)).filterMap (l1[·]?) ++ l2 =
      l1.drop i ∪ l2 := by
  intro i
  induction hm : l1.length - i generalizing i with
  | zero => simp [List.drop_eq_nil_of_le (by omega : l1.length ≤ i)]
  | succ m ih =>
    rw [List.range'_succ, List.filter_cons, List.drop_eq_getElem_cons (by omega), List.cons_union,
      ← ih (i + 1) (by omega)]
    have hk : unionKeep l1 l2 i = (!(l1.drop (i + 1)).elem l1[i] && !l2.elem l1[i]) := by
      simp [unionKeep, List.getElem?_eq_getElem (show i < l1.length by omega)]
    rw [hk, List.insert]
    have hc : (List.filterMap (l1[·]?) (List.filter (unionKeep l1 l2) (List.range' (i + 1) m)) ++
        l2).contains l1[i] = ((l1.drop (i + 1)).elem l1[i] || l2.elem l1[i]) := by
      rw [ih (i + 1) (by omega)]
      simp only [List.contains_eq_mem, List.mem_union_iff, List.elem_eq_mem, Bool.decide_or]
    rw [hc]
    cases (l1.drop (i + 1)).elem l1[i] <;> cases l2.elem l1[i] <;>
      simp [List.getElem?_eq_getElem (show i < l1.length by omega)]

theorem union_range (l1 l2 : Capabilities) :
    ((List.range' 0 (l1.length - 0)).filter (unionKeep l1 l2)).filterMap (l1[·]?) ++ l2 = l1 ∪ l2 := by
  rw [union_idx]; simp

/-! ### Capabilities -/

theorem key_eq_rel {a b : cedarc_kernel.types.Key} {a' b' : Key} (ha : RKey a a') (hb : RKey b b')
    {r : Bool} (h : cedarc_kernel.eq.key_eq a b = ok r) : r = decide (a' = b') := by
  unfold cedarc_kernel.eq.key_eq at h
  cases a <;> cases a' <;> simp only [RKey] at ha <;> cases b <;> cases b' <;> simp only [RKey] at hb <;>
    dsimp only at h
  all_goals try (simp only [Result.ok.injEq] at h; subst h; exact (decide_eq_false (by intro e; cases e)).symm)
  · rw [bytes_eq_rel ha hb h]; simp
  · rw [expr_eq_rel _ _ _ _ ha hb r h]; simp

theorem cap_eq_rel {a b : cedarc_kernel.types.Cap} {a' b' : Expr × Key} (ha : RCap a a') (hb : RCap b b')
    {r : Bool} (h : cedarc_kernel.eq.cap_eq a b = ok r) : r = decide (a' = b') := by
  unfold cedarc_kernel.eq.cap_eq at h
  obtain ⟨b1, hb1, h1⟩ := bind_eq_ok h
  have e1 := expr_eq_rel _ _ _ _ ha.1 hb.1 b1 hb1
  split at h1
  · have e2 := key_eq_rel ha.2 hb.2 h1
    subst e1 e2; obtain ⟨_, _⟩ := a'; obtain ⟨_, _⟩ := b'; simp_all
  · simp only [Result.ok.injEq] at h1; subst h1 e1
    obtain ⟨_, _⟩ := a'; obtain ⟨_, _⟩ := b'; simp_all

theorem cap_mem_from_rel {cs : alloc.vec.Vec cedarc_kernel.types.Cap} {l : Capabilities}
    (hl : List.Forall₂ RCap cs.val l) {x : cedarc_kernel.types.Cap} {x' : Expr × Key} (hx : RCap x x')
    (i : Usize) {r : Bool} (h : cedarc_kernel.caps.cap_mem_from cs x i = ok r) :
    r = decide (x' ∈ l.drop i.val) := by
  have hll := hl.length_eq
  have := any_loop cs.val.length (fun j => l[j]? = some x') (cedarc_kernel.caps.cap_mem_from_loop cs x) (by
    intro i r h
    rw [cedarc_kernel.caps.cap_mem_from_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨c, hc, h1⟩ := bind_eq_ok h
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hc
      have ec := hl.get hi (by omega)
      simp only [List.get_eq_getElem] at ec
      have e := cap_eq_rel ec hx hb
      rw [List.getElem?_eq_getElem (by omega : i.val < l.length), Option.some.injEq]
      refine Or.inl ⟨hi, ?_⟩
      split at h2
      · simp only [Result.ok.injEq] at h2; subst h2
        exact Or.inl ⟨by simpa [e] using ‹b = true›, rfl⟩
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inr ⟨by simpa [e] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) i r h
  rw [hll, exists_idx_iff_mem_drop] at this
  cases r <;> simp_all

theorem caps_union_rel {c1 c2 : alloc.vec.Vec cedarc_kernel.types.Cap} {l1 l2 : Capabilities}
    (h1 : RCaps c1 l1) (h2 : RCaps c2 l2) {r} (h : cedarc_kernel.caps.caps_union c1 c2 = ok r) :
    RCaps r (l1 ∪ l2) := by
  have hl1 := h1.length_eq
  have hl2 := h2.length_eq
  unfold cedarc_kernel.caps.caps_union at h
  obtain ⟨out, ho, h3⟩ := bind_eq_ok h
  obtain ⟨ys, hys, hf⟩ := filter_loop c1.val.length (unionKeep l1 l2)
    (fun j y => ∃ x, l1[j]? = some x ∧ RCap y x) (cedarc_kernel.caps.caps_union_loop0 c1 c2) (by
      intro out i r h
      rw [cedarc_kernel.caps.caps_union_loop0.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨c, hc, h4⟩ := bind_eq_ok h
        obtain ⟨i2, hi2, h5⟩ := bind_eq_ok h4
        obtain ⟨b, hb, h6⟩ := bind_eq_ok h5
        obtain ⟨out1, ho1, h7⟩ := bind_eq_ok h6
        obtain ⟨_, rfl⟩ := index_eq_ok hc
        have ec := h1.get hi (by omega)
        simp only [List.get_eq_getElem] at ec
        have hi2' := add1_eq_ok hi2
        have eb := cap_mem_from_rel h1 ec i2 hb
        rw [hi2'] at eb
        have hk : unionKeep l1 l2 i.val =
            (!decide (l1[i.val] ∈ l1.drop (i.val + 1)) && !decide (l1[i.val] ∈ l2)) := by
          simp [unionKeep, List.getElem?_eq_getElem (show i.val < l1.length by omega), List.elem_eq_mem]
        refine Or.inl ⟨hi, ?_⟩
        split at ho1
        · simp only [Result.ok.injEq] at ho1; subst ho1
          exact Or.inr ⟨by rw [hk]; simp_all, i2, hi2', h7⟩
        · obtain ⟨b1, hb1, h8⟩ := bind_eq_ok ho1
          have eb1 := cap_mem_from_rel h2 ec 0#usize hb1
          simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at eb1
          split at h8
          · simp only [Result.ok.injEq] at h8; subst h8
            exact Or.inr ⟨by rw [hk]; simp_all, i2, hi2', h7⟩
          · obtain ⟨c3, hc3, h9⟩ := bind_eq_ok h8
            rw [clone_cap_ok _ _ hc3] at h9
            exact Or.inl ⟨by rw [hk]; simp_all, _, out1, i2,
              ⟨l1[i.val], List.getElem?_eq_getElem (by omega), ec⟩, push_eq_ok h9, hi2', h7⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ out ho
  obtain ⟨zs, hzs, hg⟩ := map_loop c2.val.length (fun j y => ∃ x, l2[j]? = some x ∧ RCap y x)
    (cedarc_kernel.caps.caps_union_loop1 c2) (by
      intro out i r h
      rw [cedarc_kernel.caps.caps_union_loop1.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨c, hc, h4⟩ := bind_eq_ok h
        obtain ⟨c1', hc1, h5⟩ := bind_eq_ok h4
        obtain ⟨out1, ho1, h6⟩ := bind_eq_ok h5
        obtain ⟨i1, hi1, h7⟩ := bind_eq_ok h6
        obtain ⟨_, rfl⟩ := index_eq_ok hc
        rw [clone_cap_ok _ _ hc1] at ho1
        have ec := h2.get hi (by omega)
        simp only [List.get_eq_getElem] at ec
        exact Or.inl ⟨hi, _, out1, i1, ⟨l2[i.val], List.getElem?_eq_getElem (by omega), ec⟩,
          push_eq_ok ho1, add1_eq_ok hi1, h7⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ r h3
  have e1 := forall₂_filterMap l1 hf
  have e2 := forall₂_of_range l2 (by simpa [show (0#usize : Usize).val = 0 from rfl, hl2] using hg)
  unfold RCaps
  rw [hzs, hys, ← union_range l1 l2]
  simp only [List.nil_append, show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at e1 ⊢
  rw [← hl1]
  exact List.rel_append e1 e2


/-! ### Filters by indices -/

def idxKeep {α} (l : List α) (p : α → Bool) (j : Nat) : Bool :=
  match l[j]? with
  | some x => p x
  | none => false

theorem filter_idx {α} (l : List α) (p : α → Bool) :
    ∀ i, ((List.range' i (l.length - i)).filter (idxKeep l p)).filterMap (l[·]?) = (l.drop i).filter p := by
  intro i
  induction hm : l.length - i generalizing i with
  | zero => simp [List.drop_eq_nil_of_le (by omega : l.length ≤ i)]
  | succ m ih =>
    rw [List.range'_succ, List.filter_cons, List.drop_eq_getElem_cons (by omega), List.filter_cons,
      ← ih (i + 1) (by omega)]
    have hk : idxKeep l p i = p l[i] := by
      simp [idxKeep, List.getElem?_eq_getElem (show i < l.length by omega)]
    rw [hk]
    cases p l[i] <;> simp [List.getElem?_eq_getElem (show i < l.length by omega)]

/-- The step of a filter loop over `cs` whose decision is `dec` and whose pushed element is a
    clone of `cs[i]`. -/
theorem forall₂_filter_idx {β γ : Type} {R : β → γ → Prop} (l : List γ) (p : γ → Bool) {ys : List β}
    (h : List.Forall₂ (fun j y => ∃ x, l[j]? = some x ∧ R y x)
      ((List.range' 0 (l.length - 0)).filter (idxKeep l p)) ys) :
    List.Forall₂ R ys (l.filter p) := by
  have := forall₂_filterMap l h
  rwa [filter_idx, List.drop_zero] at this

theorem caps_inter_rel {c1 c2 : alloc.vec.Vec cedarc_kernel.types.Cap} {l1 l2 : Capabilities}
    (h1 : RCaps c1 l1) (h2 : RCaps c2 l2) {r} (h : cedarc_kernel.caps.caps_inter c1 c2 = ok r) :
    RCaps r (l1 ∩ l2) := by
  have hl1 := h1.length_eq
  obtain ⟨ys, hys, hf⟩ := filter_loop c1.val.length (idxKeep l1 (fun x => l2.elem x))
    (fun j y => ∃ x, l1[j]? = some x ∧ RCap y x) (cedarc_kernel.caps.caps_inter_loop c1 c2) (by
      intro out i r h
      rw [cedarc_kernel.caps.caps_inter_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨c, hc, h4⟩ := bind_eq_ok h
        obtain ⟨b, hb, h5⟩ := bind_eq_ok h4
        obtain ⟨out1, ho1, h6⟩ := bind_eq_ok h5
        obtain ⟨i2, hi2, h7⟩ := bind_eq_ok h6
        obtain ⟨_, rfl⟩ := index_eq_ok hc
        have ec := h1.get hi (by omega)
        simp only [List.get_eq_getElem] at ec
        have eb := cap_mem_from_rel h2 ec 0#usize hb
        simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at eb
        have hk : idxKeep l1 (fun x => l2.elem x) i.val = decide (l1[i.val] ∈ l2) := by
          simp [idxKeep, List.getElem?_eq_getElem (show i.val < l1.length by omega)]
        refine Or.inl ⟨hi, ?_⟩
        split at ho1
        · obtain ⟨c3, hc3, h9⟩ := bind_eq_ok ho1
          rw [clone_cap_ok _ _ hc3] at h9
          exact Or.inl ⟨by rw [hk]; simp_all, _, out1, i2,
            ⟨l1[i.val], List.getElem?_eq_getElem (by omega), ec⟩, push_eq_ok h9, add1_eq_ok hi2, h7⟩
        · simp only [Result.ok.injEq] at ho1; subst ho1
          exact Or.inr ⟨by rw [hk]; simp_all, i2, add1_eq_ok hi2, h7⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ r h
  have := forall₂_filter_idx (R := RCap) l1 (fun x => l2.elem x)
    (by simpa [show (0#usize : Usize).val = 0 from rfl, hl1] using hf)
  unfold RCaps
  rw [hys, show l1 ∩ l2 = List.inter l1 l2 from rfl, List.inter]
  simpa [List.elem_eq_mem] using this

theorem cap_is_attr_rel {c : cedarc_kernel.types.Cap} {c' : Expr × Key} (hc : RCap c c')
    {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {a : alloc.vec.Vec Std.U8} {a' : Attr}
    (ha : RStr a a') {r : Bool} (h : cedarc_kernel.caps.cap_is_attr c x a = ok r) :
    r = decide (c' = (x', .attr a')) := by
  obtain ⟨ce, ck⟩ := c
  obtain ⟨ce', ck'⟩ := c'
  obtain ⟨he, hk⟩ := hc
  simp only at he hk
  unfold cedarc_kernel.caps.cap_is_attr at h
  cases ck <;> cases ck' <;> simp only [RKey] at hk <;> dsimp only at h
  · obtain ⟨b1, hb1, h1⟩ := bind_eq_ok h
    have e1 := expr_eq_rel _ _ _ _ he hx b1 hb1
    split at h1
    · have e2 := bytes_eq_rel hk ha h1
      subst e1 e2; simp_all
    · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
  all_goals (simp only [Result.ok.injEq] at h; subst h; simp)

theorem caps_has_attr_rel {cs : alloc.vec.Vec cedarc_kernel.types.Cap} {l : Capabilities} (hl : RCaps cs l)
    {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {a : alloc.vec.Vec Std.U8} {a' : Attr}
    (ha : RStr a a') {r : Bool} (h : cedarc_kernel.caps.caps_has_attr cs x a = ok r) :
    r = decide ((x', Key.attr a') ∈ l) := by
  have hll := hl.length_eq
  have := any_loop cs.val.length (fun j => l[j]? = some (x', .attr a'))
    (cedarc_kernel.caps.caps_has_attr_loop cs x a) (by
    intro i r h
    rw [cedarc_kernel.caps.caps_has_attr_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨c, hc, h1⟩ := bind_eq_ok h
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hc
      have ec := hl.get hi (by omega)
      simp only [List.get_eq_getElem] at ec
      have e := cap_is_attr_rel ec hx ha hb
      rw [List.getElem?_eq_getElem (by omega : i.val < l.length), Option.some.injEq]
      refine Or.inl ⟨hi, ?_⟩
      split at h2
      · simp only [Result.ok.injEq] at h2; subst h2
        exact Or.inl ⟨by simpa [e] using ‹b = true›, rfl⟩
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inr ⟨by simpa [e] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
  rw [hll, show (0#usize : Usize).val = 0 from rfl, exists_idx_iff_mem_drop, List.drop_zero] at this
  cases r <;> simp_all

/-! ### Reads -/

theorem read_eq_rel {a b : cedarc_kernel.types.Read} {a' b' : Expr × Attr} (ha : RRead a a') (hb : RRead b b')
    {r : Bool} (h : cedarc_kernel.eq.read_eq a b = ok r) : r = decide (a' = b') := by
  unfold cedarc_kernel.eq.read_eq at h
  obtain ⟨b1, hb1, h1⟩ := bind_eq_ok h
  have e1 := expr_eq_rel _ _ _ _ ha.1 hb.1 b1 hb1
  split at h1
  · have e2 := bytes_eq_rel ha.2 hb.2 h1
    subst e1 e2; obtain ⟨_, _⟩ := a'; obtain ⟨_, _⟩ := b'; simp_all
  · simp only [Result.ok.injEq] at h1; subst h1 e1
    obtain ⟨_, _⟩ := a'; obtain ⟨_, _⟩ := b'; simp_all

theorem reads_contains_rel {g : alloc.vec.Vec cedarc_kernel.types.Read} {l : List (Expr × Attr)}
    (hl : RReads g l) {p : cedarc_kernel.types.Read} {p' : Expr × Attr} (hp : RRead p p')
    {r : Bool} (h : cedarc_kernel.caps.reads_contains g p = ok r) : r = l.contains p' := by
  have hll := hl.length_eq
  have := any_loop g.val.length (fun j => l[j]? = some p') (cedarc_kernel.caps.reads_contains_loop g p) (by
    intro i r h
    rw [cedarc_kernel.caps.reads_contains_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨c, hc, h1⟩ := bind_eq_ok h
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hc
      have ec := hl.get hi (by omega)
      simp only [List.get_eq_getElem] at ec
      have e := read_eq_rel ec hp hb
      rw [List.getElem?_eq_getElem (by omega : i.val < l.length), Option.some.injEq]
      refine Or.inl ⟨hi, ?_⟩
      split at h2
      · simp only [Result.ok.injEq] at h2; subst h2
        exact Or.inl ⟨by simpa [e] using ‹b = true›, rfl⟩
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inr ⟨by simpa [e] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
  rw [hll, show (0#usize : Usize).val = 0 from rfl, exists_idx_iff_mem_drop, List.drop_zero] at this
  rw [List.contains_eq_mem]
  cases r <;> simp_all

theorem unguarded_rel {g r : alloc.vec.Vec cedarc_kernel.types.Read} {g' r' : List (Expr × Attr)}
    (hg : RReads g g') (hr : RReads r r') {o} (h : cedarc_kernel.caps.unguarded g r = ok o) :
    RReads o (unguarded g' r') := by
  have hl := hr.length_eq
  obtain ⟨ys, hys, hf⟩ := filter_loop r.val.length (idxKeep r' (fun p => !g'.contains p))
    (fun j y => ∃ x, r'[j]? = some x ∧ RRead y x) (cedarc_kernel.caps.unguarded_loop g r) (by
      intro out i o h
      rw [cedarc_kernel.caps.unguarded_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨c, hc, h4⟩ := bind_eq_ok h
        obtain ⟨b, hb, h5⟩ := bind_eq_ok h4
        obtain ⟨out1, ho1, h6⟩ := bind_eq_ok h5
        obtain ⟨i2, hi2, h7⟩ := bind_eq_ok h6
        obtain ⟨_, rfl⟩ := index_eq_ok hc
        have ec := hr.get hi (by omega)
        simp only [List.get_eq_getElem] at ec
        have eb := reads_contains_rel hg ec hb
        have hk : idxKeep r' (fun p => !g'.contains p) i.val = !g'.contains r'[i.val] := by
          simp [idxKeep, List.getElem?_eq_getElem (show i.val < r'.length by omega)]
        refine Or.inl ⟨hi, ?_⟩
        split at ho1
        · simp only [Result.ok.injEq] at ho1; subst ho1
          exact Or.inr ⟨by rw [hk]; simp_all, i2, add1_eq_ok hi2, h7⟩
        · obtain ⟨c3, hc3, h9⟩ := bind_eq_ok ho1
          rw [clone_read_ok _ _ hc3] at h9
          exact Or.inl ⟨by rw [hk]; simp_all, _, out1, i2,
            ⟨r'[i.val], List.getElem?_eq_getElem (by omega), ec⟩, push_eq_ok h9, add1_eq_ok hi2, h7⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ o h
  have := forall₂_filter_idx (R := RRead) r' (fun p => !g'.contains p)
    (by simpa [show (0#usize : Usize).val = 0 from rfl, hl] using hf)
  unfold RReads
  rw [hys]
  simpa [unguarded] using this

theorem append_reads_rel {a b : alloc.vec.Vec cedarc_kernel.types.Read} {a' b' : List (Expr × Attr)}
    (ha : RReads a a') (hb : RReads b b') {o} (h : cedarc_kernel.caps.append_reads a b = ok o) :
    RReads o (a' ++ b') := by
  have hl := hb.length_eq
  unfold cedarc_kernel.caps.append_reads at h
  obtain ⟨out, ho, h1⟩ := bind_eq_ok h
  rw [clone_reads_ok _ _ ho] at h1
  obtain ⟨zs, hzs, hg⟩ := map_loop b.val.length (fun j y => ∃ x, b'[j]? = some x ∧ RRead y x)
    (cedarc_kernel.caps.append_reads_loop b) (by
      intro out i r h
      rw [cedarc_kernel.caps.append_reads_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨c, hc, h4⟩ := bind_eq_ok h
        obtain ⟨c1', hc1, h5⟩ := bind_eq_ok h4
        obtain ⟨out1, ho1, h6⟩ := bind_eq_ok h5
        obtain ⟨i1, hi1, h7⟩ := bind_eq_ok h6
        obtain ⟨_, rfl⟩ := index_eq_ok hc
        rw [clone_read_ok _ _ hc1] at ho1
        have ec := hb.get hi (by omega)
        simp only [List.get_eq_getElem] at ec
        exact Or.inl ⟨hi, _, out1, i1, ⟨b'[i.val], List.getElem?_eq_getElem (by omega), ec⟩,
          push_eq_ok ho1, add1_eq_ok hi1, h7⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ o h1
  have e2 := forall₂_of_range b' (by simpa [show (0#usize : Usize).val = 0 from rfl, hl] using hg)
  unfold RReads
  rw [hzs]
  exact List.rel_append ha e2

theorem cat_reads_rel {a b : Option (alloc.vec.Vec cedarc_kernel.types.Read)}
    {a' b' : Option (List (Expr × Attr))} (ha : ROptReads a a') (hb : ROptReads b b') {o}
    (h : cedarc_kernel.caps.cat_reads a b = ok o) : ROptReads o (catReads a' b') := by
  unfold cedarc_kernel.caps.cat_reads at h
  cases a <;> cases a' <;> simp only [ROptReads] at ha <;> cases b <;> cases b' <;>
    simp only [ROptReads] at hb <;> dsimp only at h
  all_goals try (simp only [Result.ok.injEq] at h; subst h; simp [catReads, ROptReads])
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  simp only [Result.ok.injEq] at h1; subst h1
  exact append_reads_rel ha hb hv

theorem and_reads_rel {a b : Option (alloc.vec.Vec cedarc_kernel.types.Read)}
    {a' b' : Option (List (Expr × Attr))} (ha : ROptReads a a') (hb : ROptReads b b')
    {g : alloc.vec.Vec cedarc_kernel.types.Read} {g' : List (Expr × Attr)} (hg : RReads g g') {o}
    (h : cedarc_kernel.caps.and_reads a b g = ok o) : ROptReads o (andReads a' b' g') := by
  unfold cedarc_kernel.caps.and_reads at h
  cases b <;> cases b' <;> simp only [ROptReads] at hb <;> dsimp only at h
  · simp only [Result.ok.injEq] at h; subst h
    cases a' <;> simp [andReads, catReads, ROptReads]
  · obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    have := unguarded_rel hg hb hv
    exact cat_reads_rel ha (b' := some _) (show ROptReads (some v) (some _) from this) h1

end CedarcProofs
