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

import CommonProofs.Total
import CommonProofs.Duration

/-!
# The kernel's `duration` parser returns

`datetime::duration_parse` returns `ok` for every `b[o..q]` in range. The digit accumulator is
saturated at `durSat`, each unit's value is at most `2^90` in absolute value, and the sum of
five of them fits in `I128`.
-/
open Aeneas Aeneas.Std Result
namespace CommonProofs

/-- The byte length of the suffix of a unit. -/
def ulen : cedar_common_kernel.ext.datetime.Unit → Nat
  | .Ms => 2
  | _ => 1

theorem ulen_le (u : cedar_common_kernel.ext.datetime.Unit) : ulen u ≤ 2 := by
  cases u <;> simp [ulen]

@[step]
theorem is_digit_total (c : Std.U8) :
    cedar_common_kernel.ext.datetime.is_digit c ⦃ r => r = true ↔ 48 ≤ c.val ∧ c.val ≤ 57 ⦄ := by
  unfold cedar_common_kernel.ext.datetime.is_digit
  step*

@[step]
theorem unit_len_total (u : cedar_common_kernel.ext.datetime.Unit) :
    cedar_common_kernel.ext.datetime.unit_len u ⦃ r => r.val = ulen u ⦄ := by
  unfold cedar_common_kernel.ext.datetime.unit_len
  cases u <;> step* <;> simp [ulen]

@[step]
theorem ends_with_unit_total (s : Slice Std.U8) (u : cedar_common_kernel.ext.datetime.Unit) :
    cedar_common_kernel.ext.datetime.ends_with_unit s u ⦃ r => r = true → ulen u ≤ s.len.val ⦄ := by
  unfold cedar_common_kernel.ext.datetime.ends_with_unit
  cases u <;> step* <;> simp [ulen] <;> scalar_tac

@[step]
theorem mul_unit_total (i : Std.I128) (u : cedar_common_kernel.ext.datetime.Unit)
    (h : -(2 ^ 63 : Int) ≤ i.val ∧ i.val ≤ 2 ^ 63) :
    cedar_common_kernel.ext.datetime.mul_unit i u ⦃ r =>
      -(2 ^ 90 : Int) ≤ r.val ∧ r.val ≤ 2 ^ 90 ⦄ := by
  unfold cedar_common_kernel.ext.datetime.mul_unit
  cases u <;> step* <;> omega

@[step]
theorem dur_step_total (acc : Std.U64) (d : Std.U8) (hd : d.val ≤ 9) :
    cedar_common_kernel.ext.datetime.dur_step acc d ⦃ r => r.val ≤ durSat ⦄ := by
  unfold cedar_common_kernel.ext.datetime.dur_step
  step*
  rw [DUR_SAT_val]

theorem dur_nat_loop_total (s : Slice Std.U8) (hi : Usize) (hh : hi.val ≤ s.val.length) :
    ∀ (m : Nat) (acc : Std.U64) (i : Usize), hi.val - i.val = m → acc.val ≤ durSat →
      cedar_common_kernel.ext.datetime.dur_nat_loop s hi acc i ⦃ r => r.val ≤ durSat ⦄ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro acc i hm ha
  rw [cedar_common_kernel.ext.datetime.dur_nat_loop.eq_1]
  split
  · rename_i hlt; rw [UScalar.lt_equiv] at hlt
    step as ⟨c, hc⟩
    step as ⟨b, hb⟩
    split
    · rename_i hbt
      have hbt' := hb.1 hbt
      step as ⟨d, hd⟩
      step as ⟨acc1, hacc1⟩
      step as ⟨i2, hi2⟩
      step with ih (hi.val - i2.val) (by omega) acc1 i2 rfl hacc1
      assumption
    · step as ⟨i2, hi2⟩
      step with ih (hi.val - i2.val) (by omega) acc i2 rfl ha
      assumption
  · simpa using ha

theorem trailing_digits_loop_total (s : Slice Std.U8) (e : Usize) (he : e.val ≤ s.val.length) :
    ∀ (m : Nat) (k : Usize), e.val - k.val = m → k.val ≤ e.val →
      cedar_common_kernel.ext.datetime.trailing_digits_loop s e k ⦃ r =>
        k.val ≤ r.val ∧ r.val ≤ e.val ⦄ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro k hm hk
  rw [cedar_common_kernel.ext.datetime.trailing_digits_loop.eq_1]
  split
  · rename_i hlt; rw [UScalar.lt_equiv] at hlt
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨c, hc⟩
    step as ⟨b, hb⟩
    split
    · step as ⟨k1, hk1⟩
      step with ih (e.val - k1.val) (by omega) k1 rfl (by omega)
      omega
    · simp; omega
  · simp; omega

@[step]
theorem trailing_digits_total (s : Slice Std.U8) (e : Usize) (he : e.val ≤ s.val.length) :
    cedar_common_kernel.ext.datetime.trailing_digits s e ⦃ r => r.val ≤ e.val ⦄ := by
  have := trailing_digits_loop_total s e he _ 0#usize rfl (by simp)
  exact WP.spec_mono this (fun r hr => hr.2)

@[step]
theorem dur_nat_total (s : Slice Std.U8) (lo hi : Usize) (hh : hi.val ≤ s.val.length) :
    cedar_common_kernel.ext.datetime.dur_nat s lo hi ⦃ r => r.val ≤ durSat ⦄ :=
  dur_nat_loop_total s hi hh _ 0#u64 lo rfl (by simp)

theorem hcast_i128 (m : Std.U64) : (UScalar.hcast IScalarTy.I128 m).val = (m.val : Int) := by
  have := m.hBounds
  simp at this
  rw [UScalar.hcast_val_eq, Int.bmod_eq_of_le]
  all_goals simp [IScalarTy.numBits]
  omega

@[step]
theorem duration_units_total (neg : Bool) (m : Std.U64) (u : cedar_common_kernel.ext.datetime.Unit) :
    cedar_common_kernel.ext.datetime.duration_units neg m u ⦃ r =>
      ∀ v, r = some v → -(2 ^ 90 : Int) ≤ v.val ∧ v.val ≤ 2 ^ 90 ⦄ := by
  unfold cedar_common_kernel.ext.datetime.duration_units
  step*
  all_goals subst_vars
  all_goals simp only [hcast_i128, UScalar.le_equiv, UScalar.lt_equiv] at *
  all_goals simp at *
  all_goals first | omega | simp [I128.max, I128.numBits]

@[step]
theorem parse_unit_total (neg : Bool) (s : Slice Std.U8) (u : cedar_common_kernel.ext.datetime.Unit) :
    cedar_common_kernel.ext.datetime.parse_unit neg s u ⦃ r =>
      ∀ v, r = some v → -(2 ^ 90 : Int) ≤ v.1.val ∧ v.1.val ≤ 2 ^ 90 ∧ v.2.val ≤ s.len.val ⦄ := by
  unfold cedar_common_kernel.ext.datetime.parse_unit
  step*

@[step]
theorem duration_of_total (v : Std.I128) :
    cedar_common_kernel.ext.datetime.duration_of v ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.datetime.duration_of
  step*

@[step]
theorem parse_duration_total (neg : Bool) (s : Slice Std.U8) :
    cedar_common_kernel.ext.datetime.parse_duration neg s ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.datetime.parse_duration
  step*
  obtain ⟨i1, i2⟩ := ms
  have h1 := o_post _ ‹_›
  simp only at h1 ⊢
  step*
  obtain ⟨i3, i4⟩ := sec
  have h2 := o1_post _ ‹_›
  simp only at h2 ⊢
  step*
  obtain ⟨i5, i6⟩ := min
  have h3 := o2_post _ ‹_›
  simp only at h3 ⊢
  step*
  obtain ⟨i7, i8⟩ := h
  have h4 := o3_post _ ‹_›
  simp only at h4 ⊢
  step*
  obtain ⟨i9, i10⟩ := d
  have h5 := o4_post _ ‹_›
  simp only at h5 ⊢
  step*

theorem duration_parse_total (b : Slice Std.U8) (o q : Usize) (h1 : o.val ≤ q.val)
    (h2 : q.val ≤ b.val.length) :
    cedar_common_kernel.ext.datetime.duration_parse b o q ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.datetime.duration_parse
  step*

end CommonProofs
