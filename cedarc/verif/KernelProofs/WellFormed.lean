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

import KernelProofs.Validate
import KernelProofs.Order
import KernelProofs.CombSet
import Cedar.Validation.EnvironmentValidator

/-!
# Schema well-formedness

`schema_wf_rel`: the kernel's `schema_wf` (`cedarc/kernel/src/wellformed.rs`) refines
`Schema.validateWellFormed` (`Cedar/Validation/EnvironmentValidator.lean:216`). `RWf` relates
`Ok ()` to `.ok ()` and `Err _` to `.error _`; the `WfErr` code is not related to the message
(the glue formats it). The sortedness loops are `List.isSortedBy` and `List.isSorted`
(`sorted_rel`) under `name_lt` and `uid_lt`, which decide `<` on `Name` and `EntityUID`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace KernelProofs

/-! ### Results -/

def RWf : core.result.Result Unit cedarc_kernel.err.WfErr → EnvironmentValidationResult → Prop
  | .Ok _, .ok _ => True
  | .Err _, .error _ => True
  | _, _ => False

theorem wf_ok {u : Unit} {e1 : EnvironmentValidationResult} (h : RWf (.Ok u) e1)
    (g : Unit → EnvironmentValidationResult) : (e1 >>= g) = g () := by
  cases e1 with
  | error e => simp [RWf] at h
  | ok _ => rfl

theorem wf_err {x : cedarc_kernel.err.WfErr} {e1 : EnvironmentValidationResult} (h : RWf (.Err x) e1)
    (g : Unit → EnvironmentValidationResult) : RWf (.Err x) (e1 >>= g) := by
  cases e1 with
  | ok _ => simp [RWf] at h
  | error e => exact h

/-- The Rust `match r { Ok(()) => k, Err(e) => Err(e) }` against `e1 >>= g`. -/
theorem wf_then {r0 : core.result.Result Unit cedarc_kernel.err.WfErr} {e1 : EnvironmentValidationResult}
    (h0 : RWf r0 e1) {g : Unit → EnvironmentValidationResult} {r}
    (hk : ∀ u, r0 = .Ok u → RWf r (g ())) (he : ∀ x, r0 = .Err x → r = r0) : RWf r (e1 >>= g) := by
  rcases r0 with u | x
  · rw [wf_ok h0]; exact hk u rfl
  · rw [he x rfl]; exact wf_err h0 g

theorem wf_bind_unit {r} {e1 : EnvironmentValidationResult} :
    RWf r (e1 >>= fun _ => Except.ok ()) ↔ RWf r e1 := by
  cases e1 <;> rfl

theorem ok_bind (g : Unit → EnvironmentValidationResult) : (Except.ok () >>= g) = g () := rfl

/-- A loop over `l` that stops at the first `Err` and runs `K` at the end, as
    `(l.drop i).forM f >>= fun _ => K`. -/
theorem wf_loop_k {γ : Type} (l : List γ) (f : γ → EnvironmentValidationResult)
    (K : EnvironmentValidationResult)
    (L : Usize → Aeneas.Std.Result (core.result.Result Unit cedarc_kernel.err.WfErr))
    (step : ∀ i r, L i = ok r →
      (∃ h : i.val < l.length, ∃ r0, RWf r0 (f l[i.val]) ∧
        ((∃ x, r0 = .Err x ∧ r = r0) ∨
         (∃ u, r0 = .Ok u ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ L i1 = ok r))) ∨
      (l.length ≤ i.val ∧ RWf r K)) :
    ∀ i r, L i = ok r → RWf r ((l.drop i.val).forM f >>= fun _ => K) := by
  intro i r h
  induction hm : l.length - i.val generalizing i with
  | zero =>
    rcases step i r h with ⟨hi, _⟩ | ⟨hi, hk⟩
    · omega
    · rw [List.drop_eq_nil_of_le hi]; exact hk
  | succ m ih =>
    rcases step i r h with ⟨hi, r0, hr0, ⟨x, rfl, rfl⟩ | ⟨u, rfl, i1, hi1, h1⟩⟩ | ⟨hi, _⟩
    · rw [List.drop_eq_getElem_cons hi]; simp only [List.forM, bind_assoc]
      exact wf_err hr0 _
    · rw [List.drop_eq_getElem_cons hi]; simp only [List.forM, bind_assoc]; rw [wf_ok hr0, ← hi1]
      exact ih i1 h1 (by omega)
    · omega

/-- A loop over `l` that stops at the first `Err`, as `(l.drop i).forM f`. -/
theorem wf_loop {γ : Type} (l : List γ) (f : γ → EnvironmentValidationResult)
    (L : Usize → Aeneas.Std.Result (core.result.Result Unit cedarc_kernel.err.WfErr))
    (step : ∀ i r, L i = ok r →
      (∃ h : i.val < l.length, ∃ r0, RWf r0 (f l[i.val]) ∧
        ((∃ x, r0 = .Err x ∧ r = r0) ∨
         (∃ u, r0 = .Ok u ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ L i1 = ok r))) ∨
      (l.length ≤ i.val ∧ r = .Ok ())) :
    ∀ i r, L i = ok r → RWf r ((l.drop i.val).forM f) := by
  intro i r h
  have := wf_loop_k l f (.ok ()) L (fun i r h => by
    rcases step i r h with h | ⟨hi, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨hi, trivial⟩) i r h
  exact wf_bind_unit.mp this

/-- `wf_loop` from index 0. -/
theorem wf_loop0 {γ : Type} (l : List γ) (f : γ → EnvironmentValidationResult)
    (L : Usize → Aeneas.Std.Result (core.result.Result Unit cedarc_kernel.err.WfErr))
    (step : ∀ i r, L i = ok r →
      (∃ h : i.val < l.length, ∃ r0, RWf r0 (f l[i.val]) ∧
        ((∃ x, r0 = .Err x ∧ r = r0) ∨
         (∃ u, r0 = .Ok u ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ L i1 = ok r))) ∨
      (l.length ≤ i.val ∧ r = .Ok ()))
    {r} (h : L 0#usize = ok r) : RWf r (l.forM f) := by
  have := wf_loop l f L step 0#usize r h
  simpa using this

/-! ### Sortedness -/

theorem isSortedBy_drop {α β : Type} [LT β] [DecidableLT β] (l : List α) (g : α → β) (j : Nat)
    (hj : j + 1 < l.length) :
    (l.drop j).isSortedBy g =
      if g l[j] < g l[j + 1] then (l.drop (j + 1)).isSortedBy g else false := by
  rw [List.drop_eq_getElem_cons (by omega : j < l.length),
    List.drop_eq_getElem_cons (by omega : j + 1 < l.length)]
  rfl

theorem isSortedBy_last {α β : Type} [LT β] [DecidableLT β] (l : List α) (g : α → β) (j : Nat)
    (hj : j + 1 = l.length) : (l.drop j).isSortedBy g = true := by
  rw [List.drop_eq_getElem_cons (by omega : j < l.length), List.drop_eq_nil_of_le (by omega)]
  rfl

theorem isSorted_eq {α : Type} [LT α] [DecidableLT α] : ∀ l : List α, l.isSorted = l.isSortedBy id
  | [] => rfl
  | [_] => rfl
  | x₁ :: x₂ :: xs => by
    simp only [List.isSorted, List.isSortedBy, id]
    rw [isSorted_eq (x₂ :: xs)]

/-- The loop of a `*_sorted` function: from index `i ≥ 1` it compares `l[i-1]` with `l[i]`. -/
theorem sorted_loop {α β : Type} [LT β] [DecidableLT β] (l : List α) (g : α → β)
    (L : Usize → Aeneas.Std.Result Bool)
    (step : ∀ i r, 1 ≤ i.val → L i = ok r →
      (∃ h : i.val < l.length, ∃ b : Bool, b = decide (g l[i.val - 1] < g l[i.val]) ∧
        ((b = false ∧ r = false) ∨ (b = true ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ L i1 = ok r))) ∨
      (l.length ≤ i.val ∧ r = true)) :
    ∀ i r, 1 ≤ i.val → i.val ≤ l.length → L i = ok r → r = (l.drop (i.val - 1)).isSortedBy g := by
  intro i r h1 hl h
  induction hm : l.length - i.val generalizing i with
  | zero =>
    rcases step i r h1 h with ⟨hi, _⟩ | ⟨hi, rfl⟩
    · omega
    · rw [isSortedBy_last l g _ (by omega)]
  | succ m ih =>
    rcases step i r h1 h with ⟨hi, b, hb, ⟨rfl, rfl⟩ | ⟨rfl, i1, hi1, h2⟩⟩ | ⟨hi, _⟩
    · rw [isSortedBy_drop l g _ (by omega)]
      have e : i.val - 1 + 1 = i.val := by omega
      simp only [e]
      have hc : ¬ (g l[i.val - 1] < g l[i.val]) := by simpa using hb.symm
      simp only [hc, ↓reduceIte]
    · rw [isSortedBy_drop l g _ (by omega)]
      have e : i.val - 1 + 1 = i.val := by omega
      simp only [e]
      have hc : g l[i.val - 1] < g l[i.val] := by simpa using hb.symm
      simp only [hc, ↓reduceIte]
      rw [ih i1 (by omega) (by omega) h2 (by omega), hi1]
      rfl
    · omega

theorem len_eq_zero {α} (a : alloc.vec.Vec α) :
    (alloc.vec.Vec.len a = 0#usize) ↔ a.val.length = 0 := by
  simp only [alloc.vec.Vec.len]
  constructor
  · intro h; have := congrArg UScalar.val h; simpa using this
  · intro h; apply UScalar.eq_of_val_eq; simpa using h

/-- A `*_sorted` function: `true` on an empty vector, else the loop from index 1. -/
theorem sorted_rel {α γ β : Type} [LT β] [DecidableLT β] (v : alloc.vec.Vec γ) (l : List α) (g : α → β)
    (hl : v.val.length = l.length) (L : Usize → Aeneas.Std.Result Bool)
    (step : ∀ i r, 1 ≤ i.val → L i = ok r →
      (∃ h : i.val < l.length, ∃ b : Bool, b = decide (g l[i.val - 1] < g l[i.val]) ∧
        ((b = false ∧ r = false) ∨ (b = true ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ L i1 = ok r))) ∨
      (l.length ≤ i.val ∧ r = true))
    {r} (h : (if alloc.vec.Vec.len v = 0#usize then ok true else L 1#usize) = ok r) :
    r = l.isSortedBy g := by
  split at h
  · rename_i h0; rw [len_eq_zero] at h0
    simp only [Result.ok.injEq] at h; subst h
    rw [List.eq_nil_of_length_eq_zero (by omega : l.length = 0)]; rfl
  · rename_i h0; rw [len_eq_zero] at h0
    have := sorted_loop l g L step 1#usize r (by simp) (by simp; omega) h
    simpa using this

/-! ### `<` on paths, names and UIDs -/

theorem usize_ge_len {α} (i : Usize) (a : alloc.vec.Vec α) :
    (i ≥ alloc.vec.Vec.len a) ↔ a.val.length ≤ i.val := by
  simp only [alloc.vec.Vec.len, ge_iff_le]
  rw [UScalar.le_equiv]; simp

theorem nil_lt_iff {α} [LT α] (l : List α) : ([] : List α) < l ↔ l ≠ [] := by
  cases l with
  | nil => simp [List.not_lt_nil]
  | cons x l => simp [List.nil_lt_cons]

theorem path_lt_loop_rel {a b : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {a' b' : List String}
    (ha : List.Forall₂ RStr a.val a') (hb : List.Forall₂ RStr b.val b') :
    ∀ i r, cedarc_kernel.wellformed.path_lt_loop a b i = ok r →
      r = decide (a'.drop i.val < b'.drop i.val) := by
  have hla := ha.length_eq
  have hlb := hb.length_eq
  intro i r h
  induction hm : a.val.length - i.val generalizing i with
  | zero =>
    rw [cedarc_kernel.wellformed.path_lt_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega : a'.length ≤ i.val)]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, decide_eq_true_iff, usize_lt_len, nil_lt_iff, ne_eq,
        List.drop_eq_nil_iff]
      omega
  | succ m ih =>
    rw [cedarc_kernel.wellformed.path_lt_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      dsimp only at h
      split at h
      · rename_i hge; rw [usize_ge_len] at hge
        simp only [Result.ok.injEq] at h; subst h
        rw [List.drop_eq_nil_of_le (by omega : b'.length ≤ i.val)]
        simp [List.not_lt_nil]
      · rename_i hge; rw [usize_ge_len] at hge
        obtain ⟨v, hv, h1⟩ := bind_eq_ok h
        obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
        obtain ⟨b1, hb1, h3⟩ := bind_eq_ok h2
        obtain ⟨_, rfl⟩ := index_eq_ok hv
        obtain ⟨_, rfl⟩ := index_eq_ok hv1
        have ea := ha.get hi (by omega)
        have eb := hb.get (by omega) (by omega)
        simp only [List.get_eq_getElem] at ea eb
        have e1 := bytes_lt_rel ea eb hb1
        rw [List.drop_eq_getElem_cons (by omega : i.val < a'.length),
          List.drop_eq_getElem_cons (by omega : i.val < b'.length)]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_iff, List.cons_lt_cons_iff]
        split at h3
        · rename_i hb1t
          simp only [Result.ok.injEq] at h3; subst h3
          rw [e1] at hb1t
          simp only [decide_eq_true_eq] at hb1t
          simp [hb1t]
        · rename_i hb1t
          rw [e1] at hb1t
          simp only [decide_eq_true_eq] at hb1t
          obtain ⟨b2, hb2, h4⟩ := bind_eq_ok h3
          have e2 := bytes_eq_rel ea eb hb2
          split at h4
          · rename_i hb2t
            rw [e2] at hb2t
            simp only [decide_eq_true_eq] at hb2t
            obtain ⟨i3, hi3, h5⟩ := bind_eq_ok h4
            have hi3' := add1_eq_ok hi3
            rw [ih i3 h5 (by omega), hi3']
            rw [hb2t] at hb1t ⊢
            simp [hb1t]
          · rename_i hb2t
            rw [e2] at hb2t
            simp only [decide_eq_true_eq] at hb2t
            simp only [Result.ok.injEq] at h4; subst h4
            simp [hb1t, hb2t]
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem path_lt_rel {a b : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {a' b' : List String}
    (ha : List.Forall₂ RStr a.val a') (hb : List.Forall₂ RStr b.val b') {r : Bool}
    (h : cedarc_kernel.wellformed.path_lt a b = ok r) : r = decide (a' < b') := by
  have := path_lt_loop_rel ha hb 0#usize r h
  simpa using this

theorem name_lt_iff (a b : Name) :
    a < b ↔ a.id < b.id ∨ a.id = b.id ∧ a.path < b.path := by
  show Name.lt a b = true ↔ _
  unfold Name.lt
  rw [decide_eq_true_iff, List.cons_lt_cons_iff]

theorem name_lt_rel {a b : cedarc_kernel.types.Name} {a' b' : Name} (ha : RName a a') (hb : RName b b')
    {r : Bool} (h : cedarc_kernel.wellformed.name_lt a b = ok r) : r = decide (a' < b') := by
  unfold cedarc_kernel.wellformed.name_lt at h
  simp only [deref_bind] at h
  obtain ⟨b1, hb1, h1⟩ := bind_eq_ok h
  have e1 := bytes_lt_rel ha.1 hb.1 hb1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, name_lt_iff]
  split at h1
  · rename_i ht; rw [e1] at ht; simp only [decide_eq_true_eq] at ht
    simp only [Result.ok.injEq] at h1; subst h1
    simp [ht]
  · rename_i ht; rw [e1] at ht; simp only [decide_eq_true_eq] at ht
    obtain ⟨b2, hb2, h2⟩ := bind_eq_ok h1
    have e2 := bytes_eq_rel ha.1 hb.1 hb2
    split at h2
    · rename_i ht2; rw [e2] at ht2; simp only [decide_eq_true_eq] at ht2
      rw [path_lt_rel ha.2 hb.2 h2]
      rw [ht2] at ht ⊢
      simp [ht]
    · rename_i ht2; rw [e2] at ht2; simp only [decide_eq_true_eq] at ht2
      simp only [Result.ok.injEq] at h2; subst h2
      simp [ht, ht2]

theorem uid_lt_rel {a b : cedarc_kernel.types.Uid} {a' b' : EntityUID} (ha : RUid a a') (hb : RUid b b')
    {r : Bool} (h : cedarc_kernel.wellformed.uid_lt a b = ok r) : r = decide (a' < b') := by
  unfold cedarc_kernel.wellformed.uid_lt at h
  simp only [deref_bind] at h
  obtain ⟨b1, hb1, h1⟩ := bind_eq_ok h
  have e1 := name_lt_rel ha.1 hb.1 hb1
  have key : a' < b' ↔ a'.ty < b'.ty ∨ a'.ty = b'.ty ∧ a'.eid < b'.eid := by
    show EntityUID.lt a' b' = true ↔ _
    unfold EntityUID.lt
    simp
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, key]
  split at h1
  · rename_i ht; rw [e1] at ht; simp only [decide_eq_true_eq] at ht
    simp only [Result.ok.injEq] at h1; subst h1
    simp [ht]
  · rename_i ht; rw [e1] at ht; simp only [decide_eq_true_eq] at ht
    obtain ⟨b2, hb2, h2⟩ := bind_eq_ok h1
    have e2 := name_eq_rel ha.1 hb.1 hb2
    split at h2
    · rename_i ht2; rw [e2] at ht2; simp only [decide_eq_true_eq] at ht2
      rw [bytes_lt_rel ha.2 hb.2 h2]
      rw [ht2] at ht ⊢
      simp [ht]
    · rename_i ht2; rw [e2] at ht2; simp only [decide_eq_true_eq] at ht2
      simp only [Result.ok.injEq] at h2; subst h2
      simp [ht, ht2]

/-- A `*_sorted` loop over `v`, comparing neighbours with `cmp`, which decides `<` on `g` of the
    related Lean elements. -/
theorem sorted_vec_rel {γ α β : Type} [LT β] [DecidableLT β] (v : alloc.vec.Vec γ) (l : List α)
    (R : γ → α → Prop) (hR : List.Forall₂ R v.val l) (g : α → β)
    (cmp : γ → γ → Aeneas.Std.Result Bool)
    (hcmp : ∀ x y x' y', R x x' → R y y' → ∀ b, cmp x y = ok b → b = decide (g x' < g y'))
    (L : Usize → Aeneas.Std.Result Bool)
    (hL : ∀ i, L i = if i < alloc.vec.Vec.len v then do
        let i2 ← i - 1#usize
        let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice γ) v i2
        let y ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice γ) v i
        let b ← cmp x y
        if b then do let i3 ← i + 1#usize; L i3 else ok false
      else ok true)
    {r} (h : (if alloc.vec.Vec.len v = 0#usize then ok true else L 1#usize) = ok r) :
    r = l.isSortedBy g := by
  have hl := hR.length_eq
  refine sorted_rel v l g hl L (fun i r h1 h => ?_) h
  rw [hL] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨i2, hi2, h2⟩ := bind_eq_ok h
    have hi2' : i2.val = i.val - 1 := by
      have := UScalar.sub_equiv (x := i) (y := 1#usize); rw [hi2] at this
      have : i.val = i2.val + 1 := by simpa using this.2.1
      omega
    obtain ⟨x, hx, h3⟩ := bind_eq_ok h2
    obtain ⟨y, hy, h4⟩ := bind_eq_ok h3
    obtain ⟨b, hb, h5⟩ := bind_eq_ok h4
    obtain ⟨_, rfl⟩ := index_eq_ok hx
    obtain ⟨_, rfl⟩ := index_eq_ok hy
    have ex := hR.get (by omega) (by omega : i2.val < l.length)
    have ey := hR.get hi (by omega : i.val < l.length)
    simp only [List.get_eq_getElem] at ex ey
    have e := hcmp _ _ _ _ ex ey b hb
    simp only [hi2'] at e
    refine Or.inl ⟨by omega, b, e, ?_⟩
    split at h5
    · rename_i hbt
      obtain ⟨i3, hi3, h6⟩ := bind_eq_ok h5
      exact Or.inr ⟨hbt, i3, add1_eq_ok hi3, h6⟩
    · rename_i hbt
      simp only [Result.ok.injEq] at h5
      exact Or.inl ⟨by simpa using hbt, h5.symm⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem fields_sorted_rel {fs : alloc.vec.Vec cedarc_kernel.types.Field} {m : RecordType}
    (hf : RFields fs.val m.toList) {r : Bool}
    (h : cedarc_kernel.wellformed.fields_sorted fs = ok r) : r = m.wellFormed := by
  unfold cedarc_kernel.wellformed.fields_sorted at h
  exact sorted_vec_rel fs m.toList RFieldP ((RFields_iff _ _).mp hf) Prod.fst
    (fun f f1 => cedarc_kernel.canon.bytes_lt f.attr f1.attr)
    (fun _ _ _ _ ex ey b hb => bytes_lt_rel ex.1 ey.1 hb)
    (cedarc_kernel.wellformed.fields_sorted_loop fs)
    (fun i => by rw [cedarc_kernel.wellformed.fields_sorted_loop.eq_1]) h

theorem names_sorted_rel {ns : alloc.vec.Vec cedarc_kernel.types.Name} {s : Cedar.Data.Set Name}
    (hn : List.Forall₂ RName ns.val s.elts) {r : Bool}
    (h : cedarc_kernel.wellformed.names_sorted ns = ok r) : r = s.wellFormed := by
  unfold cedarc_kernel.wellformed.names_sorted at h
  unfold Cedar.Data.Set.wellFormed; rw [isSorted_eq]
  exact sorted_vec_rel ns s.elts RName hn id cedarc_kernel.wellformed.name_lt
    (fun _ _ _ _ ex ey b hb => name_lt_rel ex ey hb)
    (cedarc_kernel.wellformed.names_sorted_loop ns)
    (fun i => by rw [cedarc_kernel.wellformed.names_sorted_loop.eq_1]) h

theorem uids_sorted_rel {us : alloc.vec.Vec cedarc_kernel.types.Uid} {s : Cedar.Data.Set EntityUID}
    (hu : List.Forall₂ RUid us.val s.elts) {r : Bool}
    (h : cedarc_kernel.wellformed.uids_sorted us = ok r) : r = s.wellFormed := by
  unfold cedarc_kernel.wellformed.uids_sorted at h
  unfold Cedar.Data.Set.wellFormed; rw [isSorted_eq]
  exact sorted_vec_rel us s.elts RUid hu id cedarc_kernel.wellformed.uid_lt
    (fun _ _ _ _ ex ey b hb => uid_lt_rel ex ey hb)
    (cedarc_kernel.wellformed.uids_sorted_loop us)
    (fun i => by rw [cedarc_kernel.wellformed.uids_sorted_loop.eq_1]) h

theorem eids_sorted_rel {es : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {s : Cedar.Data.Set String}
    (he : List.Forall₂ RStr es.val s.elts) {r : Bool}
    (h : cedarc_kernel.wellformed.eids_sorted es = ok r) : r = s.wellFormed := by
  unfold cedarc_kernel.wellformed.eids_sorted at h
  unfold Cedar.Data.Set.wellFormed; rw [isSorted_eq]
  exact sorted_vec_rel es s.elts RStr he id cedarc_kernel.canon.bytes_lt
    (fun _ _ _ _ ex ey b hb => bytes_lt_rel ex ey hb)
    (cedarc_kernel.wellformed.eids_sorted_loop es)
    (fun i => by rw [cedarc_kernel.wellformed.eids_sorted_loop.eq_1]) h

theorem ets_sorted_rel {ets : alloc.vec.Vec cedarc_kernel.types.EtsEntry} {ets' : EntitySchema}
    (he : REts ets ets') {r : Bool}
    (h : cedarc_kernel.wellformed.ets_sorted ets = ok r) : r = Map.wellFormed ets' := by
  unfold cedarc_kernel.wellformed.ets_sorted at h
  exact sorted_vec_rel ets ets'.toList _ he Prod.fst
    (fun e e1 => cedarc_kernel.wellformed.name_lt e.ty e1.ty)
    (fun _ _ _ _ ex ey b hb => name_lt_rel ex.1 ey.1 hb)
    (cedarc_kernel.wellformed.ets_sorted_loop ets)
    (fun i => by rw [cedarc_kernel.wellformed.ets_sorted_loop.eq_1]) h

theorem acts_sorted_rel {acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {acts' : ActionSchema}
    (ha : RActs acts acts') {r : Bool}
    (h : cedarc_kernel.wellformed.acts_sorted acts = ok r) : r = Map.wellFormed acts' := by
  unfold cedarc_kernel.wellformed.acts_sorted at h
  exact sorted_vec_rel acts acts'.toList _ ha Prod.fst
    (fun e e1 => cedarc_kernel.wellformed.uid_lt e.uid e1.uid)
    (fun _ _ _ _ ex ey b hb => uid_lt_rel ex.1 ey.1 hb)
    (cedarc_kernel.wellformed.acts_sorted_loop acts)
    (fun i => by rw [cedarc_kernel.wellformed.acts_sorted_loop.eq_1]) h

/-! ### Types -/

theorem actionType?_eq (acts : ActionSchema) (n : Name) :
    acts.actionType? n = acts.toList.any (fun (uid, _) => uid.ty == n) := by
  unfold ActionSchema.actionType? Map.keys Cedar.Data.Set.any
  show (List.map Prod.fst acts.toList).any _ = _
  rw [List.any_map]; rfl

/-- The part of `REnv` that the entity and action schema checks read: they do not read
    `reqty`, so one kernel environment relates to every environment of a schema. -/
def REnvS (e : cedarc_kernel.types.Env) (env : TypeEnv) : Prop :=
  REts e.ets env.ets ∧ RActs e.acts env.acts

theorem entity_type_wf_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnvS env env')
    {n : cedarc_kernel.types.Name} {n' : Name} (hn : RName n n') {r}
    (h : cedarc_kernel.wellformed.entity_type_wf env n = ok r) :
    RWf r (EntityType.validateWellFormed env' n') := by
  unfold cedarc_kernel.wellformed.entity_type_wf at h
  unfold EntityType.validateWellFormed
  simp only [deref_bind] at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [ets_contain_rel he.1 hn hb] at h1
  split at h1
  · rename_i hc; simp only [Result.ok.injEq] at h1; subst h1; simp [hc, RWf]
  · rename_i hc
    obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
    rw [action_type_rel he.2 hn hb1, actionType?_eq] at h2
    split at h2
    · rename_i hc1; simp only [Result.ok.injEq] at h2; subst h2; simp [hc, hc1, RWf]
    · rename_i hc1
      obtain ⟨m, hm, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      simp [hc, hc1, RWf]

theorem attrs_eq (env : TypeEnv) : ∀ l : List (Attr × QualifiedType),
    validateAttrsWellFormed env l = l.forM (fun p => (qty p.2).validateWellFormed env)
  | [] => by rw [validateAttrsWellFormed.eq_def]; rfl
  | (a, q) :: rest => by
    rw [validateAttrsWellFormed.eq_def]
    simp only [List.forM]
    rw [attrs_eq env rest]
    cases q <;> rw [QualifiedType.validateWellFormed.eq_def] <;> rfl

theorem cedar_type_wf_rel_n : ∀ (n : Nat) (t : cedarc_kernel.types.CedarType), tsz t < n →
    ∀ (t' : CedarType) {env : cedarc_kernel.types.Env} {env' : TypeEnv}, REnvS env env' → RTy t t' →
    ∀ r, cedarc_kernel.wellformed.cedar_type_wf env t = ok r → RWf r (t'.validateWellFormed env')
  | 0, _, h, _, _, _, _, _, _, _ => by omega
  | n + 1, t, hn, t', env, env', he, ht, r, h => by
    rw [cedarc_kernel.wellformed.cedar_type_wf.eq_def] at h
    rw [CedarType.validateWellFormed.eq_def]
    cases t with
    | Bool b =>
      cases t' <;> simp only [RTy] at ht
      simp only [Result.ok.injEq] at h; subst h; trivial
    | Int =>
      cases t' <;> simp only [RTy] at ht
      simp only [Result.ok.injEq] at h; subst h; trivial
    | Str =>
      cases t' <;> simp only [RTy] at ht
      simp only [Result.ok.injEq] at h; subst h; trivial
    | Ext e =>
      cases t' <;> simp only [RTy] at ht
      simp only [Result.ok.injEq] at h; subst h; trivial
    | Entity ety =>
      cases t' <;> simp only [RTy] at ht
      exact entity_type_wf_rel he ht h
    | Set t1 =>
      cases t' <;> simp only [RTy] at ht
      simp only [tsz] at hn
      exact cedar_type_wf_rel_n n t1 (by omega) _ he ht r h
    | Record fs =>
      cases t' <;> simp only [RTy] at ht
      rename_i m
      dsimp only at h
      simp only [deref_bind] at h
      unfold cedarc_kernel.wellformed.record_wf at h
      obtain ⟨b, hb, h1⟩ := bind_eq_ok h
      rw [fields_sorted_rel ht hb] at h1
      split at h1
      · rename_i hc
        dsimp only
        simp only [hc, ↓reduceIte]
        rw [ok_bind, attrs_eq]
        unfold cedarc_kernel.wellformed.attrs_wf at h1
        have hf := (RFields_iff _ _).mp ht
        have hl := hf.length_eq
        have := wf_loop m.toList (fun p => (qty p.2).validateWellFormed env')
          (cedarc_kernel.wellformed.attrs_wf_loop env fs) (fun i r h => by
            rw [cedarc_kernel.wellformed.attrs_wf_loop.eq_1] at h
            split at h
            · rename_i hi; rw [usize_lt_len] at hi
              obtain ⟨f, hf1, h1⟩ := bind_eq_ok h
              obtain ⟨_, rfl⟩ := index_eq_ok hf1
              obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
              have hil : i.val < m.toList.length := by omega
              have ea := hf.get hi hil
              simp only [List.get_eq_getElem] at ea
              have e0 := cedar_type_wf_rel_n n _ (by have := tsz_get fs i.val hi; omega)
                _ he (RQual_iff.mp ea.2).1 r0 hr0
              refine Or.inl ⟨hil, r0, e0, ?_⟩
              rcases r0 with u | x
              · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
                exact Or.inr ⟨u, rfl, i1, add1_eq_ok hi1, h3⟩
              · simp only [Result.ok.injEq] at h2; exact Or.inl ⟨x, rfl, h2.symm⟩
            · rename_i hi; rw [usize_lt_len] at hi
              simp only [Result.ok.injEq] at h
              exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h1
        simpa using this
      · rename_i hc
        simp only [Result.ok.injEq] at h1; subst h1
        dsimp only
        simp only [hc, ↓reduceIte, Bool.false_eq_true]
        trivial

theorem cedar_type_wf_rel {t : cedarc_kernel.types.CedarType} {t' : CedarType}
    {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnvS env env') (ht : RTy t t') {r}
    (h : cedarc_kernel.wellformed.cedar_type_wf env t = ok r) : RWf r (t'.validateWellFormed env') :=
  cedar_type_wf_rel_n (tsz t + 1) t (by omega) t' he ht r h

theorem cedar_type_lifted_rel_n : ∀ (n : Nat) (t : cedarc_kernel.types.CedarType), tsz t < n →
    ∀ (t' : CedarType), RTy t t' →
    ∀ r, cedarc_kernel.wellformed.cedar_type_lifted t = ok r → RWf r t'.validateLifted
  | 0, _, h, _, _, _, _ => by omega
  | n + 1, t, hn, t', ht, r, h => by
    rw [cedarc_kernel.wellformed.cedar_type_lifted.eq_def] at h
    rw [CedarType.validateLifted.eq_def]
    cases t with
    | Bool b =>
      cases t' <;> simp only [RTy] at ht
      subst ht
      cases b <;> simp only [Result.ok.injEq] at h <;> subst h <;> trivial
    | Int =>
      cases t' <;> simp only [RTy] at ht
      simp only [Result.ok.injEq] at h; subst h; trivial
    | Str =>
      cases t' <;> simp only [RTy] at ht
      simp only [Result.ok.injEq] at h; subst h; trivial
    | Ext e =>
      cases t' <;> simp only [RTy] at ht
      simp only [Result.ok.injEq] at h; subst h; trivial
    | Entity ety =>
      cases t' <;> simp only [RTy] at ht
      simp only [Result.ok.injEq] at h; subst h; trivial
    | Set t1 =>
      cases t' <;> simp only [RTy] at ht
      simp only [tsz] at hn
      exact cedar_type_lifted_rel_n n t1 (by omega) _ ht r h
    | Record fs =>
      cases t' <;> simp only [RTy] at ht
      rename_i m
      dsimp only at h
      simp only [deref_bind] at h
      unfold cedarc_kernel.wellformed.fields_lifted at h
      have hf := (RFields_iff _ _).mp ht
      have hl := hf.length_eq
      refine wf_loop0 m.toList.attach _ (cedarc_kernel.wellformed.fields_lifted_loop fs) (fun i r h => ?_) h
      rw [cedarc_kernel.wellformed.fields_lifted_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨f, hf1, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hf1
        obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
        have hil : i.val < m.toList.length := by omega
        have ea := hf.get hi hil
        simp only [List.get_eq_getElem] at ea
        have e0 := cedar_type_lifted_rel_n n _ (by have := tsz_get fs i.val hi; omega)
          _ (RQual_iff.mp ea.2).1 r0 hr0
        have hil' : i.val < m.toList.attach.length := by simpa using hil
        refine Or.inl ⟨hil', r0, ?_, ?_⟩
        · have hv : (m.toList.attach[i.val]).val = m.toList[i.val] := by simp
          revert hv e0
          generalize m.toList.attach[i.val] = x
          rcases x with ⟨⟨a, q⟩, hm⟩
          intro e0 hv
          rw [← hv] at e0
          cases q <;> exact e0
        · rcases r0 with u | x
          · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
            exact Or.inr ⟨u, rfl, i1, add1_eq_ok hi1, h3⟩
          · simp only [Result.ok.injEq] at h2; exact Or.inl ⟨x, rfl, h2.symm⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by simp; omega, h.symm⟩

theorem cedar_type_lifted_rel {t : cedarc_kernel.types.CedarType} {t' : CedarType} (ht : RTy t t') {r}
    (h : cedarc_kernel.wellformed.cedar_type_lifted t = ok r) : RWf r t'.validateLifted :=
  cedar_type_lifted_rel_n (tsz t + 1) t (by omega) t' ht r h

/-! ### Entries -/

theorem cedar_type_wf_record {env : cedarc_kernel.types.Env} {fs : alloc.vec.Vec cedarc_kernel.types.Field} :
    cedarc_kernel.wellformed.cedar_type_wf env (.Record fs) = cedarc_kernel.wellformed.record_wf env fs := by
  rw [cedarc_kernel.wellformed.cedar_type_wf.eq_def]; simp only [deref_bind]

theorem cedar_type_lifted_record {fs : alloc.vec.Vec cedarc_kernel.types.Field} :
    cedarc_kernel.wellformed.cedar_type_lifted (.Record fs) = cedarc_kernel.wellformed.fields_lifted fs := by
  rw [cedarc_kernel.wellformed.cedar_type_lifted.eq_def]; simp only [deref_bind]

/-- `record_wf_lifted` against the attribute or context checks of the two entry validators. -/
theorem record_wf_lifted_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnvS env env')
    {fs : alloc.vec.Vec cedarc_kernel.types.Field} {m : RecordType} (hf : RFields fs.val m.toList)
    {r} (h : cedarc_kernel.wellformed.record_wf_lifted env fs = ok r) :
    RWf r ((CedarType.record m).validateWellFormed env' >>= fun _ => (CedarType.record m).validateLifted) := by
  unfold cedarc_kernel.wellformed.record_wf_lifted at h
  obtain ⟨r2, hr2, h2⟩ := bind_eq_ok h
  rw [← cedar_type_wf_record] at hr2
  have e2 := cedar_type_wf_rel he (show RTy (.Record fs) (.record m) from hf) hr2
  rcases r2 with u | x
  · rw [wf_ok e2]
    dsimp only at h2
    rw [← cedar_type_lifted_record] at h2
    exact cedar_type_lifted_rel (show RTy (.Record fs) (.record m) from hf) h2
  · simp only [Result.ok.injEq] at h2; subst h2
    exact wf_err e2 _

/-- `wf_then` for a result related to two checks in a row. -/
theorem wf_then2 {r0 : core.result.Result Unit cedarc_kernel.err.WfErr} {e1 e2 : EnvironmentValidationResult}
    (h0 : RWf r0 (e1 >>= fun _ => e2)) {g : Unit → EnvironmentValidationResult} {r}
    (hk : ∀ u, r0 = .Ok u → RWf r (g ())) (he : ∀ x, r0 = .Err x → r = r0) :
    RWf r (e1 >>= fun _ => e2 >>= g) := by
  cases e1 with
  | error e =>
    rcases r0 with u | x
    · exact absurd h0 id
    · rw [he x rfl]; trivial
  | ok _ =>
    exact wf_then h0 hk he

/-- A loop over `xs` that fails at the first element where `test` is false, against `l.forM f`
    where `f` succeeds exactly on the related elements where `p` holds. -/
theorem test_loop {γ δ : Type} (xs : alloc.vec.Vec γ) (l : List δ) (R : γ → δ → Prop)
    (hR : List.Forall₂ R xs.val l) (p : δ → Bool) (f : δ → EnvironmentValidationResult)
    (hf : ∀ x, (p x = true → f x = .ok ()) ∧ (p x = false → ∃ m, f x = .error m))
    (test : γ → Aeneas.Std.Result Bool) (htest : ∀ x x', R x x' → ∀ b, test x = ok b → b = p x')
    (E : γ → Aeneas.Std.Result (core.result.Result Unit cedarc_kernel.err.WfErr))
    (hE : ∀ x r, E x = ok r → ∃ e, r = .Err e)
    (L : Usize → Aeneas.Std.Result (core.result.Result Unit cedarc_kernel.err.WfErr))
    (hL : ∀ i, L i = if i < alloc.vec.Vec.len xs then do
        let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice γ) xs i
        let b ← test x
        if b then do let i2 ← i + 1#usize; L i2 else E x
      else ok (.Ok ()))
    {r} (h : L 0#usize = ok r) : RWf r (l.forM f) := by
  have hl := hR.length_eq
  refine wf_loop0 l f L (fun i r h => ?_) h
  rw [hL] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hx
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have hil : i.val < l.length := by omega
    have ex := hR.get hi hil
    simp only [List.get_eq_getElem] at ex
    have eb := htest _ _ ex b hb
    split at h2
    · rename_i hbt
      obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
      refine Or.inl ⟨hil, core.result.Result.Ok (), ?_, Or.inr ⟨(), rfl, i2, add1_eq_ok hi2, h3⟩⟩
      rw [(hf _).1 (by rw [← eb]; exact hbt)]; trivial
    · rename_i hbt
      obtain ⟨e, rfl⟩ := hE _ _ h2
      obtain ⟨m, hm⟩ := (hf _).2 (by rw [← eb]; simpa using hbt)
      refine Or.inl ⟨hil, core.result.Result.Err e, ?_, Or.inl ⟨e, rfl, rfl⟩⟩
      rw [hm]; trivial
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem ets_contains_find {ets : EntitySchema} {x : EntityType} :
    ets.contains x = (ets.find? x).isSome := rfl

theorem standard_entry_wf_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnvS env env')
    {e : cedarc_kernel.types.StdEntry} {e' : StandardSchemaEntry} (hs : RStdEntry e e') {r}
    (h : cedarc_kernel.wellformed.standard_entry_wf env e = ok r) : RWf r (e'.validateWellFormed env') := by
  unfold cedarc_kernel.wellformed.standard_entry_wf at h
  unfold StandardSchemaEntry.validateWellFormed
  dsimp only
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [names_sorted_rel hs.1 hb] at h1
  split at h1
  · rename_i hc
    simp only [hc, ↓reduceIte, ok_bind]
    obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
    unfold cedarc_kernel.wellformed.ancestors_declared at hr1
    refine wf_then (r0 := r1) ?_ (fun u hu => ?_) (fun x hx => ?_)
    · refine test_loop e.ancestors e'.ancestors.toList RName hs.1 env'.ets.contains _ ?_
        (cedarc_kernel.validate.ets_contain env.ets) (fun x x' hx b hb => ets_contain_rel he.1 hx hb)
        (fun n => do
          let n1 ← cedarc_kernel.clone.clone_name n
          ok (core.result.Result.Err (cedarc_kernel.err.WfErr.UndefinedAncestor n1)))
        (fun x r h => by obtain ⟨_, _, h1⟩ := bind_eq_ok h; simp only [Result.ok.injEq] at h1; exact ⟨_, h1.symm⟩)
        (cedarc_kernel.wellformed.ancestors_declared_loop env e.ancestors)
        (fun i => by rw [cedarc_kernel.wellformed.ancestors_declared_loop.eq_1]; simp only [deref_bind]) hr1
      intro x
      rw [ets_contains_find]
      cases hx : env'.ets.find? x <;> simp
    · subst hu
      dsimp only at h2
      obtain ⟨r2, hr2, h3⟩ := bind_eq_ok h2
      refine wf_then2 (record_wf_lifted_rel he hs.2.1 hr2) (fun u hu => ?_) (fun x hx => ?_)
      swap
      · subst hx; simp only [Result.ok.injEq] at h3; exact h3.symm
      subst hu
      dsimp only at h3
      have ht := hs.2.2
      revert ht h3
      cases e.tags <;> cases e'.tags <;> intro hk ht <;> simp only [ROptTy] at ht
      · simp only [Result.ok.injEq] at hk; subst hk; trivial
      · rename_i t t'
        dsimp only at hk
        obtain ⟨r3, hr3, h4⟩ := bind_eq_ok hk
        have e3 := cedar_type_wf_rel he ht hr3
        refine wf_then e3 (fun u hu => ?_) (fun x hx => ?_)
        · subst hu; dsimp only at h4; exact cedar_type_lifted_rel ht h4
        · subst hx; simp only [Result.ok.injEq] at h4; exact h4.symm
    · subst hx; simp only [Result.ok.injEq] at h2; exact h2.symm
  · rename_i hc
    simp only [Result.ok.injEq] at h1; subst h1
    simp only [hc, ↓reduceIte, Bool.false_eq_true]
    trivial

theorem set_isEmpty_iff {α} [DecidableEq α] (s : Cedar.Data.Set α) : s.isEmpty = true ↔ s.elts = [] := by
  cases s; simp [Cedar.Data.Set.isEmpty, Cedar.Data.Set.empty]

theorem entry_wf_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnvS env env')
    {e : cedarc_kernel.types.Entry} {e' : EntitySchemaEntry} (hs : REntry e e') {r}
    (h : cedarc_kernel.wellformed.entry_wf env e = ok r) : RWf r (e'.validateWellFormed env') := by
  unfold cedarc_kernel.wellformed.entry_wf at h
  unfold EntitySchemaEntry.validateWellFormed
  cases e <;> cases e' <;> simp only [REntry] at hs
  · exact standard_entry_wf_rel he hs h
  · rename_i es es'
    dsimp only at h ⊢
    obtain ⟨b, hb, h1⟩ := bind_eq_ok h
    rw [eids_sorted_rel hs hb] at h1
    split at h1
    · rename_i hc
      simp only [hc, ↓reduceIte, ok_bind]
      have hl := hs.length_eq
      split at h1
      · rename_i h0; rw [len_eq_zero] at h0
        simp only [Result.ok.injEq] at h1; subst h1
        have : es'.isEmpty = true := by
          rw [set_isEmpty_iff]; exact List.eq_nil_of_length_eq_zero (by omega)
        simp only [this, ↓reduceIte]; trivial
      · rename_i h0; rw [len_eq_zero] at h0
        simp only [Result.ok.injEq] at h1; subst h1
        have : es'.isEmpty = false := by
          cases h' : es'.isEmpty
          · rfl
          · rw [set_isEmpty_iff] at h'; rw [h', List.length_nil] at hl; omega
        simp only [this, Bool.false_eq_true, ↓reduceIte]; trivial
    · rename_i hc
      simp only [Result.ok.injEq] at h1; subst h1
      simp only [hc, ↓reduceIte, Bool.false_eq_true]
      trivial

theorem entity_schema_wf_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnvS env env')
    {ets : alloc.vec.Vec cedarc_kernel.types.EtsEntry} {ets' : EntitySchema} (hs : REts ets ets') {r}
    (h : cedarc_kernel.wellformed.entity_schema_wf env ets = ok r) : RWf r (ets'.validateWellFormed env') := by
  unfold cedarc_kernel.wellformed.entity_schema_wf at h
  unfold EntitySchema.validateWellFormed
  dsimp only
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [ets_sorted_rel hs hb] at h1
  split at h1
  · rename_i hc
    simp only [hc, ↓reduceIte, ok_bind]
    have hl := hs.length_eq
    refine wf_loop0 _ _ (cedarc_kernel.wellformed.entity_schema_wf_loop env ets) (fun i r h => ?_) h1
    rw [cedarc_kernel.wellformed.entity_schema_wf_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hx
      obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
      have hil : i.val < ets'.toList.length := by omega
      have ea := hs.get hi hil
      simp only [List.get_eq_getElem] at ea
      refine Or.inl ⟨hil, r0, entry_wf_rel he ea.2 hr0, ?_⟩
      rcases r0 with u | x
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inr ⟨u, rfl, i1, add1_eq_ok hi1, h3⟩
      · simp only [Result.ok.injEq] at h2; exact Or.inl ⟨x, rfl, h2.symm⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩
  · rename_i hc
    simp only [Result.ok.injEq] at h1; subst h1
    simp only [hc, ↓reduceIte, Bool.false_eq_true]
    trivial

theorem entity_types_wf_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnvS env env')
    {ns : alloc.vec.Vec cedarc_kernel.types.Name} {l : List Name} (hn : List.Forall₂ RName ns.val l) {r}
    (h : cedarc_kernel.wellformed.entity_types_wf env ns = ok r) :
    RWf r (l.forM (EntityType.validateWellFormed env')) := by
  have hl := hn.length_eq
  refine wf_loop0 _ _ (cedarc_kernel.wellformed.entity_types_wf_loop env ns) (fun i r h => ?_) h
  rw [cedarc_kernel.wellformed.entity_types_wf_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hx
    obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
    have hil : i.val < l.length := by omega
    have ea := hn.get hi hil
    simp only [List.get_eq_getElem] at ea
    refine Or.inl ⟨hil, r0, entity_type_wf_rel he ea hr0, ?_⟩
    rcases r0 with u | x
    · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      exact Or.inr ⟨u, rfl, i1, add1_eq_ok hi1, h3⟩
    · simp only [Result.ok.injEq] at h2; exact Or.inl ⟨x, rfl, h2.symm⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem action_entry_wf_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnvS env env')
    {e : cedarc_kernel.types.ActEntry} {e' : ActionSchemaEntry} (hs : RActEntry e e') {r}
    (h : cedarc_kernel.wellformed.action_entry_wf env e = ok r) : RWf r (e'.validateWellFormed env') := by
  unfold cedarc_kernel.wellformed.action_entry_wf at h
  unfold ActionSchemaEntry.validateWellFormed
  dsimp only
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [names_sorted_rel hs.1 hb] at h1
  split at h1
  swap
  · rename_i hc
    simp only [Result.ok.injEq] at h1; subst h1
    simp only [hc, ↓reduceIte, Bool.false_eq_true]
    trivial
  rename_i hc
  simp only [hc, ↓reduceIte, ok_bind]
  obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
  rw [names_sorted_rel hs.2.1 hb1] at h2
  split at h2
  swap
  · rename_i hc1
    simp only [Result.ok.injEq] at h2; subst h2
    simp only [hc1, ↓reduceIte, Bool.false_eq_true]
    trivial
  rename_i hc1
  simp only [hc1, ↓reduceIte]
  obtain ⟨b2, hb2, h3⟩ := bind_eq_ok h2
  rw [uids_sorted_rel hs.2.2.1 hb2] at h3
  split at h3
  swap
  · rename_i hc2
    simp only [Result.ok.injEq] at h3; subst h3
    simp only [hc2, ↓reduceIte, Bool.false_eq_true]
    trivial
  rename_i hc2
  simp only [hc2, ↓reduceIte]
  obtain ⟨r1, hr1, h4⟩ := bind_eq_ok h3
  refine wf_then (entity_types_wf_rel he hs.1 hr1) (fun u hu => ?_) (fun x hx => ?_)
  swap
  · subst hx; simp only [Result.ok.injEq] at h4; exact h4.symm
  subst hu; dsimp only at h4
  obtain ⟨r2, hr2, h5⟩ := bind_eq_ok h4
  refine wf_then (entity_types_wf_rel he hs.2.1 hr2) (fun u hu => ?_) (fun x hx => ?_)
  swap
  · subst hx; simp only [Result.ok.injEq] at h5; exact h5.symm
  subst hu; dsimp only at h5
  obtain ⟨r3, hr3, h6⟩ := bind_eq_ok h5
  unfold cedarc_kernel.wellformed.ancestors_actions at hr3
  refine wf_then (r0 := r3) ?_ (fun u hu => ?_) (fun x hx => ?_)
  · refine test_loop e.ancestors e'.ancestors.toList RUid hs.2.2.1 env'.acts.contains _ ?_
      (cedarc_kernel.lookup.acts_contain env.acts) (fun x x' hx b hb => acts_contain_rel he.2 hx hb)
      (fun u => do
        let u1 ← cedarc_kernel.clone.clone_uid u
        ok (core.result.Result.Err (cedarc_kernel.err.WfErr.NonActionAncestor u1)))
      (fun x r h => by obtain ⟨_, _, h1⟩ := bind_eq_ok h; simp only [Result.ok.injEq] at h1; exact ⟨_, h1.symm⟩)
      (cedarc_kernel.wellformed.ancestors_actions_loop env e.ancestors)
      (fun i => by rw [cedarc_kernel.wellformed.ancestors_actions_loop.eq_1]; simp only [deref_bind]) hr3
    intro x
    cases hx : env'.acts.contains x <;> simp
  · subst hu; dsimp only at h6
    exact record_wf_lifted_rel he hs.2.2.2 h6
  · subst hx; simp only [Result.ok.injEq] at h6; exact h6.symm

theorem acyclic_rel {acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {acts' : ActionSchema}
    (ha : RActs acts acts') {r}
    (h : cedarc_kernel.wellformed.acyclic_action_hierarchy acts = ok r) :
    RWf r acts'.validateAcyclicActionHierarchy := by
  unfold cedarc_kernel.wellformed.acyclic_action_hierarchy at h
  unfold ActionSchema.validateAcyclicActionHierarchy
  dsimp only
  have hl := ha.length_eq
  refine wf_loop0 _ _ (cedarc_kernel.wellformed.acyclic_action_hierarchy_loop acts) (fun i r h => ?_) h
  rw [cedarc_kernel.wellformed.acyclic_action_hierarchy_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hx
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have hil : i.val < acts'.toList.length := by omega
    have ea := ha.get hi hil
    simp only [List.get_eq_getElem] at ea
    have eb := uids_contain_rel ea.2.2.2.1 ea.1 hb
    split at h2
    · rename_i hbt
      obtain ⟨u, _, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      refine Or.inl ⟨hil, _, ?_, Or.inl ⟨_, rfl, rfl⟩⟩
      have : acts'.toList[i.val].2.ancestors.contains acts'.toList[i.val].1 = true := by
        rw [← hbt, eb]; rfl
      simp only [this, ↓reduceIte]; trivial
    · rename_i hbt
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      refine Or.inl ⟨hil, core.result.Result.Ok (), ?_, Or.inr ⟨(), rfl, i1, add1_eq_ok hi1, h3⟩⟩
      have : acts'.toList[i.val].2.ancestors.contains acts'.toList[i.val].1 = false := by
        simp only [Bool.not_eq_true] at hbt; rw [← hbt, eb]; rfl
      simp only [this, ↓reduceIte, Bool.false_eq_true]; trivial
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem uids_subset_rel {a b : alloc.vec.Vec cedarc_kernel.types.Uid} {s1 s2 : Cedar.Data.Set EntityUID}
    (ha : List.Forall₂ RUid a.val s1.elts) (hb : List.Forall₂ RUid b.val s2.elts) {r : Bool}
    (h : cedarc_kernel.wellformed.uids_subset a b = ok r) : r = s1.subset s2 := by
  have hl := ha.length_eq
  unfold Cedar.Data.Set.subset
  refine all_rel s1.elts s2.contains (cedarc_kernel.wellformed.uids_subset_loop a b) (fun i r h => ?_) h
  rw [cedarc_kernel.wellformed.uids_subset_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hx
    obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
    have hil : i.val < s1.elts.length := by omega
    have ea := ha.get hi hil
    simp only [List.get_eq_getElem] at ea
    have eb := uids_contain_rel hb ea hb1
    refine Or.inl ⟨hil, ?_⟩
    split at h2
    · rename_i hbt
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      exact Or.inr ⟨by rw [← hbt, eb]; rfl, i1, add1_eq_ok hi1, h3⟩
    · rename_i hbt
      simp only [Result.ok.injEq] at h2
      exact Or.inl ⟨by simp only [Bool.not_eq_true] at hbt; rw [← hbt, eb]; rfl, h2.symm⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-- The inner loop of the transitivity check, for the entry at index `i`, against `l.forM F`
    where `F y` fails exactly when `y` is an ancestor of `x` whose ancestors are not all
    ancestors of `x`. -/
theorem transitive_from_rel {acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {acts' : ActionSchema}
    (ha : RActs acts acts') {i : Usize} (hi : i.val < acts'.toList.length)
    (F : EntityUID × ActionSchemaEntry → EnvironmentValidationResult)
    (hF : ∀ y, (acts'.toList[i.val].2.ancestors.contains y.1 = true →
        y.2.ancestors.subset acts'.toList[i.val].2.ancestors = false → ∃ m, F y = .error m) ∧
      ((acts'.toList[i.val].2.ancestors.contains y.1 = true →
        y.2.ancestors.subset acts'.toList[i.val].2.ancestors = true) → F y = .ok ()))
    {r} (h : cedarc_kernel.wellformed.transitive_from acts i = ok r) : RWf r (acts'.toList.forM F) := by
  have hl := ha.length_eq
  have ex := ha.get (by omega) hi
  simp only [List.get_eq_getElem] at ex
  unfold cedarc_kernel.wellformed.transitive_from at h
  refine wf_loop0 _ _ (cedarc_kernel.wellformed.transitive_from_loop acts i) (fun j r h => ?_) h
  rw [cedarc_kernel.wellformed.transitive_from_loop.eq_1] at h
  split at h
  · rename_i hj; rw [usize_lt_len] at hj
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hx
    obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
    obtain ⟨_, rfl⟩ := index_eq_ok hy
    obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
    have hjl : j.val < acts'.toList.length := by omega
    have ey := ha.get hj hjl
    simp only [List.get_eq_getElem] at ey
    have eb := uids_contain_rel ex.2.2.2.1 ey.1 hb
    have ebt : acts'.toList[i.val].2.ancestors.contains acts'.toList[j.val].1 = b := by
      rw [eb]; rfl
    refine Or.inl ⟨hjl, ?_⟩
    split at h3
    · rename_i hbt
      obtain ⟨b1, hb1, h4⟩ := bind_eq_ok h3
      have es := uids_subset_rel ey.2.2.2.1 ex.2.2.2.1 hb1
      split at h4
      · rename_i hbt1
        obtain ⟨j1, hj1, h5⟩ := bind_eq_ok h4
        refine ⟨core.result.Result.Ok (), ?_, Or.inr ⟨(), rfl, j1, add1_eq_ok hj1, h5⟩⟩
        rw [(hF _).2 (fun _ => by rw [← es]; exact hbt1)]; trivial
      · rename_i hbt1
        obtain ⟨u, _, h5⟩ := bind_eq_ok h4
        obtain ⟨u1, _, h6⟩ := bind_eq_ok h5
        simp only [Result.ok.injEq] at h6; subst h6
        obtain ⟨m, hm⟩ := (hF _).1 (by rw [ebt]; exact hbt) (by rw [← es]; simpa using hbt1)
        refine ⟨_, ?_, Or.inl ⟨_, rfl, rfl⟩⟩
        rw [hm]; trivial
    · rename_i hbt
      obtain ⟨j1, hj1, h4⟩ := bind_eq_ok h3
      refine ⟨core.result.Result.Ok (), ?_, Or.inr ⟨(), rfl, j1, add1_eq_ok hj1, h4⟩⟩
      rw [(hF _).2 (fun hc => by rw [ebt] at hc; exact absurd hc hbt)]; trivial
  · rename_i hj; rw [usize_lt_len] at hj
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem transitive_rel {acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {acts' : ActionSchema}
    (ha : RActs acts acts') {r}
    (h : cedarc_kernel.wellformed.transitive_action_hierarchy acts = ok r) :
    RWf r acts'.validateTransitiveActionHierarchy := by
  unfold cedarc_kernel.wellformed.transitive_action_hierarchy at h
  unfold ActionSchema.validateTransitiveActionHierarchy
  dsimp only
  have hl := ha.length_eq
  refine wf_loop0 _ _ (cedarc_kernel.wellformed.transitive_action_hierarchy_loop acts) (fun i r h => ?_) h
  rw [cedarc_kernel.wellformed.transitive_action_hierarchy_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨r0, hr0, h1⟩ := bind_eq_ok h
    have hil : i.val < acts'.toList.length := by omega
    refine Or.inl ⟨hil, r0, ?_, ?_⟩
    · refine transitive_from_rel ha hil _ (fun y => ⟨fun h1 h2 => ?_, fun h1 => ?_⟩) hr0
      · simp [h1, h2]
      · cases hc : acts'.toList[i.val].2.ancestors.contains y.1
        · simp
        · simp [h1 hc]
    · rcases r0 with u | x
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h1
        exact Or.inr ⟨u, rfl, i1, add1_eq_ok hi1, h3⟩
      · simp only [Result.ok.injEq] at h1; exact Or.inl ⟨x, rfl, h1.symm⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-- `wf_loop_k` from index 0. -/
theorem wf_loop_k0 {γ : Type} (l : List γ) (f : γ → EnvironmentValidationResult)
    (K : EnvironmentValidationResult)
    (L : Usize → Aeneas.Std.Result (core.result.Result Unit cedarc_kernel.err.WfErr))
    (step : ∀ i r, L i = ok r →
      (∃ h : i.val < l.length, ∃ r0, RWf r0 (f l[i.val]) ∧
        ((∃ x, r0 = .Err x ∧ r = r0) ∨
         (∃ u, r0 = .Ok u ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ L i1 = ok r))) ∨
      (l.length ≤ i.val ∧ RWf r K))
    {r} (h : L 0#usize = ok r) : RWf r (l.forM f >>= fun _ => K) := by
  have := wf_loop_k l f K L step 0#usize r h
  simpa using this

theorem action_schema_wf_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnvS env env')
    {acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {acts' : ActionSchema} (ha : RActs acts acts') {r}
    (h : cedarc_kernel.wellformed.action_schema_wf env acts = ok r) :
    RWf r (acts'.validateWellFormed env') := by
  unfold cedarc_kernel.wellformed.action_schema_wf at h
  unfold ActionSchema.validateWellFormed
  dsimp only
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [acts_sorted_rel ha hb] at h1
  split at h1
  swap
  · rename_i hc
    simp only [Result.ok.injEq] at h1; subst h1
    simp only [hc, ↓reduceIte, Bool.false_eq_true]
    trivial
  rename_i hc
  simp only [hc, ↓reduceIte, ok_bind]
  have hl := ha.length_eq
  refine wf_loop_k0 _ _ _ (cedarc_kernel.wellformed.action_schema_wf_loop env acts) (fun i r h => ?_) h1
  rw [cedarc_kernel.wellformed.action_schema_wf_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [deref_bind] at h
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hx
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have hil : i.val < acts'.toList.length := by omega
    have ea := ha.get hi hil
    simp only [List.get_eq_getElem] at ea
    have eb := ets_contain_rel he.1 ea.1.1 hb
    refine Or.inl ⟨hil, ?_⟩
    split at h2
    · rename_i hbt
      obtain ⟨n, _, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      refine ⟨_, ?_, Or.inl ⟨_, rfl, rfl⟩⟩
      rw [← eb, hbt]; simp only [↓reduceIte]; trivial
    · rename_i hbt
      obtain ⟨r0, hr0, h3⟩ := bind_eq_ok h2
      refine ⟨r0, ?_, ?_⟩
      · simp only [Bool.not_eq_true] at hbt
        rw [← eb, hbt]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact action_entry_wf_rel he ea.2 hr0
      · rcases r0 with u | x
        · obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
          exact Or.inr ⟨u, rfl, i1, add1_eq_ok hi1, h4⟩
        · simp only [Result.ok.injEq] at h3; exact Or.inl ⟨x, rfl, h3.symm⟩
  · rename_i hi; rw [usize_lt_len] at hi
    refine Or.inr ⟨by omega, ?_⟩
    obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
    refine wf_then (acyclic_rel ha hr1) (fun u hu => ?_) (fun x hx => ?_)
    · subst hu; dsimp only at h1; exact transitive_rel ha h1
    · subst hx; simp only [Result.ok.injEq] at h1; exact h1.symm

theorem fields_eq_rel {a b : alloc.vec.Vec cedarc_kernel.types.Field} {m1 m2 : RecordType}
    (ha : RFields a.val m1.toList) (hb : RFields b.val m2.toList) {r : Bool}
    (h : cedarc_kernel.eq.fields_eq a b = ok r) : r = (m1 == m2) := by
  have h' : cedarc_kernel.eq.cty_eq (.Record a) (.Record b) = ok r := by
    rw [cedarc_kernel.eq.cty_eq.eq_def]; simpa only [deref_bind] using h
  rw [cty_eq_rel' (show RTy (.Record a) (.record m1) from ha) (show RTy (.Record b) (.record m2) from hb) h']
  simp only [CedarType.record.injEq]
  rfl

theorem request_type_wf_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env')
    {rt : cedarc_kernel.types.RequestType} {rt' : RequestType} (hr : RReqTy rt rt') {r}
    (h : cedarc_kernel.wellformed.request_type_wf env rt = ok r) : RWf r (rt'.validateWellFormed env') := by
  unfold cedarc_kernel.wellformed.request_type_wf at h
  unfold RequestType.validateWellFormed
  rw [map_find?_eq]
  simp only [deref_bind] at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  rcases find_acts_rel he.2.1 hr.2.1 ho with ⟨rfl, hn⟩ | ⟨i, rfl, hi, hs⟩
  · rw [hn]
    obtain ⟨u, _, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    trivial
  · rw [hs, Option.map_some]
    dsimp only at h1 ⊢
    obtain ⟨ae, hae, h2⟩ := bind_eq_ok h1
    obtain ⟨hi', rfl⟩ := index_eq_ok hae
    have ea := he.2.1.get hi' hi
    simp only [List.get_eq_getElem] at ea
    obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
    have eb := names_contain_rel ea.2.1 hr.1 hb
    split at h3
    swap
    · rename_i hbt
      obtain ⟨u, _, h4⟩ := bind_eq_ok h3
      obtain ⟨n, _, h5⟩ := bind_eq_ok h4
      simp only [Result.ok.injEq] at h5; subst h5
      have : (env'.acts.toList[i.val].2.appliesToPrincipal.contains rt'.principal) = false := by
        simp only [Bool.not_eq_true] at hbt; rw [← hbt, eb]; rfl
      simp only [this, Bool.false_eq_true, ↓reduceIte]; trivial
    rename_i hbt
    have : (env'.acts.toList[i.val].2.appliesToPrincipal.contains rt'.principal) = true := by
      rw [← hbt, eb]; rfl
    simp only [this, ↓reduceIte, ok_bind]
    obtain ⟨b1, hb1, h4⟩ := bind_eq_ok h3
    have eb1 := names_contain_rel ea.2.2.1 hr.2.2.1 hb1
    split at h4
    swap
    · rename_i hbt1
      obtain ⟨u, _, h5⟩ := bind_eq_ok h4
      obtain ⟨n, _, h6⟩ := bind_eq_ok h5
      simp only [Result.ok.injEq] at h6; subst h6
      have : (env'.acts.toList[i.val].2.appliesToResource.contains rt'.resource) = false := by
        simp only [Bool.not_eq_true] at hbt1; rw [← hbt1, eb1]; rfl
      simp only [this, Bool.false_eq_true, ↓reduceIte]; trivial
    rename_i hbt1
    have : (env'.acts.toList[i.val].2.appliesToResource.contains rt'.resource) = true := by
      rw [← hbt1, eb1]; rfl
    simp only [this, ↓reduceIte]
    obtain ⟨b2, hb2, h5⟩ := bind_eq_ok h4
    have eb2 := fields_eq_rel hr.2.2.2 ea.2.2.2.2 hb2
    split at h5
    · rename_i hbt2
      simp only [Result.ok.injEq] at h5; subst h5
      rw [eb2] at hbt2
      simp only [hbt2, ↓reduceIte]; trivial
    · rename_i hbt2
      obtain ⟨u, _, h6⟩ := bind_eq_ok h5
      simp only [Result.ok.injEq] at h6; subst h6
      simp only [Bool.not_eq_true] at hbt2
      rw [eb2] at hbt2
      simp only [hbt2, Bool.false_eq_true, ↓reduceIte]; trivial

theorem type_env_wf_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env') {r}
    (h : cedarc_kernel.wellformed.type_env_wf env = ok r) : RWf r env'.validateWellFormed := by
  unfold cedarc_kernel.wellformed.type_env_wf at h
  unfold TypeEnv.validateWellFormed
  simp only [deref_bind] at h
  obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
  refine wf_then (entity_schema_wf_rel ⟨he.1, he.2.1⟩ he.1 hr1) (fun u hu => ?_) (fun x hx => ?_)
  swap
  · subst hx; simp only [Result.ok.injEq] at h1; exact h1.symm
  subst hu; dsimp only at h1
  obtain ⟨r2, hr2, h2⟩ := bind_eq_ok h1
  refine wf_then (action_schema_wf_rel ⟨he.1, he.2.1⟩ he.2.1 hr2) (fun u hu => ?_) (fun x hx => ?_)
  · subst hu; dsimp only at h2; exact request_type_wf_rel he he.2.2 h2
  · subst hx; simp only [Result.ok.injEq] at h2; exact h2.symm

theorem environments_schema (s' : Schema) {e : TypeEnv} (h : e ∈ s'.environments) :
    e.ets = s'.ets ∧ e.acts = s'.acts := by
  rw [environments_eq] at h
  simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem wf_ok_eq {u : Unit} {e : EnvironmentValidationResult} (h : RWf (.Ok u) e) : e = .ok () := by
  cases e with
  | error _ => simp [RWf] at h
  | ok v => rfl

/-- Once the entity and action schema checks hold in every environment, the checks of the
    environments are those of their request types. -/
theorem forM_type_env_wf (l : List TypeEnv)
    (h : ∀ e ∈ l, e.ets.validateWellFormed e = .ok () ∧ e.acts.validateWellFormed e = .ok ()) :
    l.forM TypeEnv.validateWellFormed = l.forM (fun e => e.reqty.validateWellFormed e) := by
  have hf : ∀ e ∈ l, TypeEnv.validateWellFormed e = e.reqty.validateWellFormed e := fun e he => by
    obtain ⟨h1, h2⟩ := h e he
    unfold TypeEnv.validateWellFormed
    rw [h1, ok_bind, h2, ok_bind]
  generalize TypeEnv.validateWellFormed = f at hf ⊢
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.forM]
    rw [hf e List.mem_cons_self, ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
      (fun e' he' => hf e' (List.mem_cons_of_mem _ he'))]

theorem forM_head_err {l : List TypeEnv} (h0 : 0 < l.length) {x}
    (h : RWf (.Err x) (TypeEnv.validateWellFormed l[0])) :
    RWf (.Err x) (l.forM TypeEnv.validateWellFormed) := by
  cases l with
  | nil => simp at h0
  | cons e l => simp only [List.forM]; exact wf_err h _

/-- `schema_wf` refines `Schema.validateWellFormed`: `Ok ()` when Lean returns `.ok ()`, `Err _`
    when Lean returns an error. The kernel checks the entity and action schemas once, on the
    first environment; `REnvS` relates that environment to every other. -/
theorem schema_wf_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.wellformed.schema_wf s = ok r) : RWf r s'.validateWellFormed := by
  unfold cedarc_kernel.wellformed.schema_wf at h
  obtain ⟨envs, henvs, h1⟩ := bind_eq_ok h
  have hr := environments_rel hs henvs
  have hl := hr.length_eq
  unfold Schema.validateWellFormed
  dsimp only at h1
  split at h1
  · rename_i h0; rw [len_eq_zero] at h0
    simp only [Result.ok.injEq] at h1; subst h1
    rw [List.length_eq_zero_iff.mp (by omega : s'.environments.length = 0)]; trivial
  rename_i h0; rw [len_eq_zero] at h0
  have hl0 : 0 < s'.environments.length := by omega
  obtain ⟨e, he, h2⟩ := bind_eq_ok h1
  obtain ⟨hi0, rfl⟩ := index_eq_ok he
  have ea := hr.get hi0 hl0
  simp only [List.get_eq_getElem] at ea
  have hm0 := environments_schema s' (List.getElem_mem hl0)
  have hS : ∀ e' ∈ s'.environments, REnvS envs.val[0] e' := fun e' h' => by
    obtain ⟨h1, h2⟩ := environments_schema s' h'
    exact ⟨by rw [h1, ← hm0.1]; exact ea.1, by rw [h2, ← hm0.2]; exact ea.2.1⟩
  simp only [deref_bind] at h2
  obtain ⟨r1, hr1, h3⟩ := bind_eq_ok h2
  have e1 : ∀ e' ∈ s'.environments, RWf r1 (e'.ets.validateWellFormed e') := fun e' h' =>
    entity_schema_wf_rel (hS e' h') (hS e' h').1 hr1
  rcases r1 with u | x
  swap
  · simp only [Result.ok.injEq] at h3; subst h3
    refine forM_head_err hl0 ?_
    unfold TypeEnv.validateWellFormed
    exact wf_err (e1 _ (List.getElem_mem hl0)) _
  dsimp only at h3
  obtain ⟨r2, hr2, h4⟩ := bind_eq_ok h3
  have e2 : ∀ e' ∈ s'.environments, RWf r2 (e'.acts.validateWellFormed e') := fun e' h' =>
    action_schema_wf_rel (hS e' h') (hS e' h').2 hr2
  rcases r2 with u2 | x
  swap
  · simp only [Result.ok.injEq] at h4; subst h4
    refine forM_head_err hl0 ?_
    unfold TypeEnv.validateWellFormed
    rw [wf_ok (e1 _ (List.getElem_mem hl0))]
    exact wf_err (e2 _ (List.getElem_mem hl0)) _
  dsimp only at h4
  rw [forM_type_env_wf _ (fun e' h' => ⟨wf_ok_eq (e1 e' h'), wf_ok_eq (e2 e' h')⟩)]
  refine wf_loop0 _ _ (cedarc_kernel.wellformed.schema_wf_loop envs) (fun i r h => ?_) h4
  rw [cedarc_kernel.wellformed.schema_wf_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hx
    simp only [deref_bind] at h1
    obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
    have hil : i.val < s'.environments.length := by omega
    have ea := hr.get hi hil
    simp only [List.get_eq_getElem] at ea
    refine Or.inl ⟨hil, r0, request_type_wf_rel ea ea.2.2 hr0, ?_⟩
    rcases r0 with u | x
    · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      exact Or.inr ⟨u, rfl, i1, add1_eq_ok hi1, h3⟩
    · simp only [Result.ok.injEq] at h2; exact Or.inl ⟨x, rfl, h2.symm⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

end KernelProofs
