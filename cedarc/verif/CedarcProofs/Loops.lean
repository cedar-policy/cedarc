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

import CedarcProofs.Basic

/-!
# Generic lemmas for the loops of the kernel

Aeneas translates each `while i < n` loop to a recursive function of the loop variables
(`-loops-to-rec`). These lemmas take as hypothesis what one unfolding of such a function does
(`step`) and conclude what the whole loop does, by induction on `n - i`. Each concrete loop then
only proves its `step` by unfolding its definition once.
-/

open Aeneas Aeneas.Std Result

namespace CedarcProofs

/-- A loop that pushes one element per index `j` for which `K j` holds. -/
theorem filter_loop {β : Type} (n : Nat) (K : Nat → Bool) (Q : Nat → β → Prop)
    (L : alloc.vec.Vec β → Usize → Result (alloc.vec.Vec β))
    (step : ∀ out i r, L out i = ok r →
      (i.val < n ∧
        ((K i.val = true ∧ ∃ y out1 i1, Q i.val y ∧ out1.val = out.val ++ [y] ∧
            i1.val = i.val + 1 ∧ L out1 i1 = ok r) ∨
         (K i.val = false ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ L out i1 = ok r))) ∨
      (n ≤ i.val ∧ r = out)) :
    ∀ out i r, L out i = ok r →
      ∃ ys, r.val = out.val ++ ys ∧ List.Forall₂ Q ((List.range' i.val (n - i.val)).filter K) ys := by
  intro out i r h
  induction hm : n - i.val generalizing out i with
  | zero =>
    rcases step out i r h with ⟨hi, _⟩ | ⟨_, rfl⟩
    · omega
    · exact ⟨[], by simp, by simp⟩
  | succ m ih =>
    rcases step out i r h with ⟨hi, ⟨hk, y, out1, i1, hq, ho, hi1, h1⟩ | ⟨hk, i1, hi1, h1⟩⟩ | ⟨hi, rfl⟩
    · obtain ⟨ys, hr, hf⟩ := ih out1 i1 h1 (by omega)
      refine ⟨y :: ys, by simp [hr, ho], ?_⟩
      rw [List.range'_succ, List.filter_cons, hk, show i.val + 1 = i1.val from hi1.symm]
      exact List.Forall₂.cons hq hf
    · obtain ⟨ys, hr, hf⟩ := ih out i1 h1 (by omega)
      refine ⟨ys, hr, ?_⟩
      rw [List.range'_succ, List.filter_cons, hk, show i.val + 1 = i1.val from hi1.symm]
      simpa using hf
    · omega

/-- A loop that pushes one element per index. -/
theorem map_loop {β : Type} (n : Nat) (Q : Nat → β → Prop)
    (L : alloc.vec.Vec β → Usize → Result (alloc.vec.Vec β))
    (step : ∀ out i r, L out i = ok r →
      (i.val < n ∧ ∃ y out1 i1, Q i.val y ∧ out1.val = out.val ++ [y] ∧
            i1.val = i.val + 1 ∧ L out1 i1 = ok r) ∨
      (n ≤ i.val ∧ r = out)) :
    ∀ out i r, L out i = ok r →
      ∃ ys, r.val = out.val ++ ys ∧ List.Forall₂ Q (List.range' i.val (n - i.val)) ys := by
  intro out i r h
  have := filter_loop n (fun _ => true) Q L (by
    intro out i r h
    rcases step out i r h with ⟨hi, hs⟩ | hs
    · exact Or.inl ⟨hi, Or.inl ⟨rfl, hs⟩⟩
    · exact Or.inr hs) out i r h
  simpa using this

/-- A loop that returns `true` at the first index `j` where `P j` holds, `false` at the end. -/
theorem any_loop (n : Nat) (P : Nat → Prop) (L : Usize → Result Bool)
    (step : ∀ i r, L i = ok r →
      (i.val < n ∧ ((P i.val ∧ r = true) ∨
        (¬ P i.val ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ L i1 = ok r))) ∨
      (n ≤ i.val ∧ r = false)) :
    ∀ i r, L i = ok r → (r = true ↔ ∃ j, i.val ≤ j ∧ j < n ∧ P j) := by
  intro i r h
  induction hm : n - i.val generalizing i with
  | zero =>
    rcases step i r h with ⟨hi, _⟩ | ⟨hi, rfl⟩
    · omega
    · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]; intro j h1 h2; omega
  | succ m ih =>
    rcases step i r h with ⟨hi, ⟨hp, rfl⟩ | ⟨hp, i1, hi1, h1⟩⟩ | ⟨hi, rfl⟩
    · simp only [true_iff]; exact ⟨i.val, Nat.le_refl _, hi, hp⟩
    · rw [ih i1 h1 (by omega)]
      constructor
      · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, by omega, h2, h3⟩
      · rintro ⟨j, h1, h2, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h; exact absurd h3 hp
        · exact ⟨j, by omega, h2, h3⟩
    · omega

/-- A loop that returns `false` at the first index `j` where `P j` fails, `true` at the end. -/
theorem all_loop (n : Nat) (P : Nat → Prop) (L : Usize → Result Bool)
    (step : ∀ i r, L i = ok r →
      (i.val < n ∧ ((¬ P i.val ∧ r = false) ∨
        (P i.val ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ L i1 = ok r))) ∨
      (n ≤ i.val ∧ r = true)) :
    ∀ i r, L i = ok r → (r = true ↔ ∀ j, i.val ≤ j → j < n → P j) := by
  intro i r h
  induction hm : n - i.val generalizing i with
  | zero =>
    rcases step i r h with ⟨hi, _⟩ | ⟨hi, rfl⟩
    · omega
    · simp only [true_iff]; intro j h1 h2; omega
  | succ m ih =>
    rcases step i r h with ⟨hi, ⟨hp, rfl⟩ | ⟨hp, i1, hi1, h1⟩⟩ | ⟨hi, rfl⟩
    · simp only [Bool.false_eq_true, false_iff, Classical.not_forall]
      exact ⟨i.val, Nat.le_refl _, hi, hp⟩
    · rw [ih i1 h1 (by omega)]
      constructor
      · intro hall j h1 h2
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h; exact hp
        · exact hall j (by omega) h2
      · intro hall j h1 h2; exact hall j (by omega) h2
    · omega

/-- A loop that returns `some j` at the first index `j` where `P j` holds, `none` at the end. -/
theorem find_loop (n : Nat) (P : Nat → Prop) (L : Usize → Result (Option Usize))
    (step : ∀ i r, L i = ok r →
      (i.val < n ∧ ((P i.val ∧ r = some i) ∨
        (¬ P i.val ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ L i1 = ok r))) ∨
      (n ≤ i.val ∧ r = none)) :
    ∀ i r, L i = ok r →
      (r = none → ∀ j, i.val ≤ j → j < n → ¬ P j) ∧
      (∀ k : Usize, r = some k → i.val ≤ k.val ∧ k.val < n ∧ P k.val ∧
        ∀ j, i.val ≤ j → j < k.val → ¬ P j) := by
  intro i r h
  induction hm : n - i.val generalizing i with
  | zero =>
    rcases step i r h with ⟨hi, _⟩ | ⟨hi, rfl⟩
    · omega
    · exact ⟨fun _ j h1 h2 => by omega, fun k hk => by simp at hk⟩
  | succ m ih =>
    rcases step i r h with ⟨hi, ⟨hp, rfl⟩ | ⟨hp, i1, hi1, h1⟩⟩ | ⟨hi, rfl⟩
    · refine ⟨fun h => by simp at h, fun k hk => ?_⟩
      simp only [Option.some.injEq] at hk; subst hk
      exact ⟨Nat.le_refl _, hi, hp, fun j h1 h2 => by omega⟩
    · obtain ⟨ih1, ih2⟩ := ih i1 h1 (by omega)
      refine ⟨fun hr j h1 h2 => ?_, fun k hk => ?_⟩
      · rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h; exact hp
        · exact ih1 hr j (by omega) h2
      · obtain ⟨a, b, c, d⟩ := ih2 k hk
        refine ⟨by omega, b, c, fun j h1 h2 => ?_⟩
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h; exact hp
        · exact d j (by omega) h2
    · omega

/-- `Forall₂` over the indices `i, …, i+k-1`. -/
theorem forall₂_range' {β : Type} {Q : Nat → β → Prop} :
    ∀ {i k : Nat} {ys : List β}, List.Forall₂ Q (List.range' i k) ys →
      ys.length = k ∧ ∀ j (hj : j < ys.length), Q (i + j) ys[j]
  | _, 0, ys, h => by cases h; simp
  | i, k + 1, ys, h => by
    rw [List.range'_succ] at h
    cases h with
    | cons hq hf =>
      obtain ⟨hl, hq'⟩ := forall₂_range' hf
      refine ⟨by simp [hl], fun j hj => ?_⟩
      cases j with
      | zero => simpa using hq
      | succ j => simpa [Nat.add_assoc, Nat.add_comm 1 j] using hq' j (by simpa using hj)

/-- A map loop from index 0 over `n` elements, as `Forall₂` against a Lean list. -/
theorem map_loop_forall₂ {β γ : Type} {Q : Nat → β → Prop} {R : β → γ → Prop} {l : List γ}
    {ys : List β} (h : List.Forall₂ Q (List.range' 0 l.length) ys)
    (hR : ∀ j (hj : j < l.length) y, Q j y → R y l[j]) : List.Forall₂ R ys l := by
  obtain ⟨hl, hq⟩ := forall₂_range' h
  rw [List.forall₂_iff_get]
  refine ⟨hl, fun j h1 h2 => ?_⟩
  have := hq j h1
  simp only [Nat.zero_add] at this
  exact hR j h2 _ this

/-- A loop that pushes, at each index `i`, an element related to `l[i]`. -/
theorem imap_loop {β γ : Type} (n : Nat) (l : List γ) (hn : n = l.length) (R : β → γ → Prop)
    (L : alloc.vec.Vec β → Usize → Aeneas.Std.Result (alloc.vec.Vec β))
    (step : ∀ out i r, L out i = ok r →
      (i.val < n ∧ ∃ y out1 i1, (∃ h : i.val < l.length, R y l[i.val]) ∧ out1.val = out.val ++ [y] ∧
            i1.val = i.val + 1 ∧ L out1 i1 = ok r) ∨
      (n ≤ i.val ∧ r = out)) :
    ∀ r, L (alloc.vec.Vec.new β) 0#usize = ok r → List.Forall₂ R r.val l := by
  intro r h
  obtain ⟨ys, hr, hf⟩ := map_loop n (fun j y => ∃ h : j < l.length, R y l[j]) L step _ _ r h
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append,
    show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at hr hf
  rw [hr]; subst hn
  exact map_loop_forall₂ hf (fun j hj y ⟨_, hy⟩ => hy)

/-- `imap_loop` for a loop that also carries a state `s`, with an invariant `I` on it. -/
theorem imap_loop_st {β γ σ : Type} (n : Nat) (l : List γ) (hn : n = l.length) (R : β → γ → Prop)
    (I : Nat → σ → Prop) (L : σ → alloc.vec.Vec β → Usize → Aeneas.Std.Result (alloc.vec.Vec β))
    (step : ∀ s out i r, I i.val s → L s out i = ok r →
      (i.val < n ∧ ∃ y s1 out1 i1, (∃ h : i.val < l.length, R y l[i.val]) ∧ out1.val = out.val ++ [y] ∧
            i1.val = i.val + 1 ∧ I i1.val s1 ∧ L s1 out1 i1 = ok r) ∨
      (n ≤ i.val ∧ r = out)) :
    ∀ s r, I 0 s → L s (alloc.vec.Vec.new β) 0#usize = ok r → List.Forall₂ R r.val l := by
  have H : ∀ s out (i : Usize) r, I i.val s → L s out i = ok r →
      ∃ ys, r.val = out.val ++ ys ∧
        List.Forall₂ (fun j y => ∃ h : j < l.length, R y l[j]) (List.range' i.val (n - i.val)) ys := by
    intro s out i r hI h
    induction hm : n - i.val generalizing s out i with
    | zero =>
      rcases step s out i r hI h with ⟨hi, _⟩ | ⟨_, rfl⟩
      · omega
      · exact ⟨[], by simp, by simp⟩
    | succ m ih =>
      rcases step s out i r hI h with ⟨hi, y, s1, out1, i1, hq, ho, hi1, hI1, h1⟩ | ⟨hi, rfl⟩
      · obtain ⟨ys, hr, hf⟩ := ih s1 out1 i1 hI1 h1 (by omega)
        refine ⟨y :: ys, by simp [hr, ho], ?_⟩
        rw [List.range'_succ, show i.val + 1 = i1.val from hi1.symm]
        exact List.Forall₂.cons hq hf
      · omega
  intro s r hI h
  obtain ⟨ys, hr, hf⟩ := H s _ 0#usize r hI h
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append,
    show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at hr hf
  rw [hr]; subst hn
  exact map_loop_forall₂ hf (fun j hj y ⟨_, hy⟩ => hy)

/-- `imap_loop_st` for a loop that also returns its state. -/
theorem imap_loop_st2 {β γ σ : Type} (n : Nat) (l : List γ) (hn : n = l.length) (R : β → γ → Prop)
    (I : Nat → σ → Prop) (L : σ → alloc.vec.Vec β → Usize → Aeneas.Std.Result (alloc.vec.Vec β × σ))
    (step : ∀ s out i r, I i.val s → L s out i = ok r →
      (i.val < n ∧ ∃ y s1 out1 i1, (∃ h : i.val < l.length, R y l[i.val]) ∧ out1.val = out.val ++ [y] ∧
            i1.val = i.val + 1 ∧ I i1.val s1 ∧ L s1 out1 i1 = ok r) ∨
      (n ≤ i.val ∧ r = (out, s))) :
    ∀ s r, I 0 s → L s (alloc.vec.Vec.new β) 0#usize = ok r →
      List.Forall₂ R r.1.val l ∧ ∃ j, n ≤ j ∧ I j r.2 := by
  have H : ∀ s out (i : Usize) r, I i.val s → L s out i = ok r →
      (∃ ys, r.1.val = out.val ++ ys ∧
        List.Forall₂ (fun j y => ∃ h : j < l.length, R y l[j]) (List.range' i.val (n - i.val)) ys) ∧
      ∃ j, n ≤ j ∧ I j r.2 := by
    intro s out i r hI h
    induction hm : n - i.val generalizing s out i with
    | zero =>
      rcases step s out i r hI h with ⟨hi, _⟩ | ⟨hi, rfl⟩
      · omega
      · exact ⟨⟨[], by simp, by simp⟩, i.val, hi, hI⟩
    | succ m ih =>
      rcases step s out i r hI h with ⟨hi, y, s1, out1, i1, hq, ho, hi1, hI1, h1⟩ | ⟨hi, rfl⟩
      · obtain ⟨⟨ys, hr, hf⟩, hj⟩ := ih s1 out1 i1 hI1 h1 (by omega)
        refine ⟨⟨y :: ys, by simp [hr, ho], ?_⟩, hj⟩
        rw [List.range'_succ, show i.val + 1 = i1.val from hi1.symm]
        exact List.Forall₂.cons hq hf
      · omega
  intro s r hI h
  obtain ⟨⟨ys, hr, hf⟩, hj⟩ := H s _ 0#usize r hI h
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append,
    show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at hr hf
  refine ⟨?_, hj⟩
  rw [hr]; subst hn
  exact map_loop_forall₂ hf (fun j hj y ⟨_, hy⟩ => hy)

/-- `a` agrees with `b` from index `j` on: the results of a loop that moves `b[i]` out at
    step `i` (`take_out`). -/
def RFrom {α : Type} (j : Nat) (a b : alloc.vec.Vec α) : Prop :=
  a.val.length = b.val.length ∧ a.val.drop j = b.val.drop j

theorem RFrom.refl {α : Type} (b : alloc.vec.Vec α) : RFrom 0 b b := ⟨rfl, rfl⟩

theorem RFrom.succ {α : Type} {j : Nat} {a b : alloc.vec.Vec α} (h : RFrom j a b) : RFrom (j + 1) a b :=
  ⟨h.1, by rw [← List.drop_drop, h.2, List.drop_drop]⟩

/-- Moving `a[i]` out of `a` through `index_mut`, leaving `d` in its place. -/
theorem index_mut_from {α : Type} {a b : alloc.vec.Vec α} {i : Usize} {p : α} {back : α → alloc.vec.Vec α}
    (hab : RFrom i.val a b)
    (hm : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) a i = ok (p, back)) (d : α) :
    ∃ hi : i.val < b.val.length, p = b.val[i.val] ∧ RFrom (i.val + 1) (back d) b := by
  obtain ⟨hi, rfl, hback⟩ := index_mut_eq_ok hm
  have hb : i.val < b.val.length := hab.1 ▸ hi
  have e := hab.2
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hb] at e
  obtain ⟨e1, e2⟩ := List.cons.inj e
  refine ⟨hb, e1, ⟨by rw [hback]; simp [hab.1], ?_⟩⟩
  rw [hback, List.drop_set_of_lt (by omega)]
  exact e2

theorem take_out_from' {a b : alloc.vec.Vec cedarc_kernel.types.Out} {i : Usize} {o a'}
    (hab : RFrom i.val a b) (h : cedarc_kernel.walk.take_out a i = ok (o, a')) :
    ∃ hi : i.val < b.val.length, o = b.val[i.val] ∧ RFrom (i.val + 1) a' b := by
  unfold cedarc_kernel.walk.take_out at h
  obtain ⟨⟨p, back⟩, hm, h1⟩ := bind_eq_ok h
  simp only [core.mem.swap] at h1
  change ok (p, back .Dead) = ok (o, a') at h1
  simp only [Result.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact index_mut_from hab hm _

theorem take_out_from {a b : alloc.vec.Vec cedarc_kernel.types.Out} {i : Usize} {o a'}
    (hab : RFrom i.val a b) (h : cedarc_kernel.walk.take_out a i = ok (o, a')) :
    ∃ hi : i.val < b.val.length, o = b.val[i.val] ∧ ∀ i1 : Usize, i1.val = i.val + 1 → RFrom i1.val a' b := by
  obtain ⟨hb, e, g⟩ := take_out_from' hab h
  exact ⟨hb, e, fun i1 hi1 => hi1 ▸ g⟩

theorem take_opt_outs_from {a b : alloc.vec.Vec (Option (alloc.vec.Vec cedarc_kernel.types.Out))}
    {i : Usize} {o a'} (hab : RFrom i.val a b) (h : cedarc_kernel.walk.take_opt_outs a i = ok (o, a')) :
    ∃ hi : i.val < b.val.length, o = b.val[i.val] ∧ RFrom (i.val + 1) a' b := by
  unfold cedarc_kernel.walk.take_opt_outs at h
  obtain ⟨⟨p, back⟩, hm, h1⟩ := bind_eq_ok h
  simp only [core.mem.swap] at h1
  change ok (p, back none) = ok (o, a') at h1
  simp only [Result.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact index_mut_from hab hm _

/-- Every column of `a` agrees with the same column of `b` from index `j` on. -/
def RCols (j : Nat) (a b : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Out)) : Prop :=
  a.val.length = b.val.length ∧ ∀ q (h1 : q < a.val.length) (h2 : q < b.val.length), RFrom j a.val[q] b.val[q]

theorem RCols.refl (b : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Out)) : RCols 0 b b :=
  ⟨rfl, fun _ _ _ => RFrom.refl _⟩

theorem RCols.succ {j : Nat} {a b : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Out)} (h : RCols j a b) :
    RCols (j + 1) a b :=
  ⟨h.1, fun q h1 h2 => (h.2 q h1 h2).succ⟩

end CedarcProofs
