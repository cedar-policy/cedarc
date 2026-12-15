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

import CommonProofs.Strings

/-!
# The kernel's string and decimal parsers return

`find`, `find_dcolon`, `to_nat`, `to_int` and `decimal::parse` return `ok` on every input in range:
the slice bounds hold and no arithmetic overflows. Each lemma is a `⦃ ⦄` spec, so `step*` uses it
in the proofs of the other parsers. `Complete.lean` combines these with the `*_rel` theorems.
-/
open Aeneas Aeneas.Std Result
namespace CommonProofs

theorem find_loop_total (s : Slice Std.U8) (c : Std.U8) :
    ∀ (n : Nat) (j : Usize), s.val.length - j.val = n → j.val ≤ s.val.length →
      cedar_common_kernel.ext.util.find_loop s c j ⦃ r => j.val ≤ r.val ∧ r.val ≤ s.val.length ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j hn hj
  rw [cedar_common_kernel.ext.util.find_loop.eq_1]
  split
  · rename_i hlt; rw [susize_lt_len] at hlt
    step as ⟨x, hx⟩
    split
    · simp [hj]
    · step as ⟨j1, hj1⟩
      step with ih (s.val.length - j1.val) (by omega) j1 rfl (by omega)
      omega
  · rename_i hlt; rw [susize_lt_len] at hlt
    simp [hj]

@[step]
theorem find_total (s : Slice Std.U8) (i : Usize) (c : Std.U8) (hi : i.val ≤ s.val.length) :
    cedar_common_kernel.ext.util.find s i c ⦃ r => i.val ≤ r.val ∧ r.val ≤ s.val.length ⦄ :=
  find_loop_total s c _ i rfl hi

theorem find_dcolon_loop_total (s : Slice Std.U8) :
    ∀ (n : Nat) (j : Usize), s.val.length - j.val = n → j.val ≤ s.val.length →
      cedar_common_kernel.ext.util.find_dcolon_loop s j ⦃ r =>
        j.val ≤ r.val ∧ r.val ≤ s.val.length ∧ (r.val < s.val.length → r.val + 1 < s.val.length) ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j hn hj
  rw [cedar_common_kernel.ext.util.find_dcolon_loop.eq_1]
  split
  · rename_i hlt; rw [susize_lt_len] at hlt
    step as ⟨x, hx⟩
    split
    · step as ⟨i2, hi2⟩
      split
      · rename_i hlt2; rw [susize_lt_len] at hlt2
        step as ⟨x4, hx4⟩
        split
        · simp; omega
        · step with ih (s.val.length - i2.val) (by omega) i2 rfl (by omega)
          omega
      · rename_i hlt2; rw [susize_lt_len] at hlt2
        step with ih (s.val.length - i2.val) (by omega) i2 rfl (by omega)
        omega
    · step as ⟨j1, hj1⟩
      step with ih (s.val.length - j1.val) (by omega) j1 rfl (by omega)
      omega
  · simp; omega

@[step]
theorem find_dcolon_total (s : Slice Std.U8) (i : Usize) (hi : i.val ≤ s.val.length) :
    cedar_common_kernel.ext.util.find_dcolon s i ⦃ r =>
      i.val ≤ r.val ∧ r.val ≤ s.val.length ∧ (r.val < s.val.length → r.val + 1 < s.val.length) ⦄ :=
  find_dcolon_loop_total s _ i rfl hi

@[step]
theorem starts_with_total (s : Slice Std.U8) (c : Std.U8) :
    cedar_common_kernel.ext.util.starts_with s c ⦃ r => r = true → 0 < s.val.length ⦄ := by
  unfold cedar_common_kernel.ext.util.starts_with
  step*

@[step]
theorem nat_step_total (acc : Std.U64) (d : Std.U8) (h1 : acc.val ≤ natSat) (h2 : d.val ≤ 9) :
    cedar_common_kernel.ext.util.nat_step acc d ⦃ r => r.val ≤ natSat ⦄ := by
  unfold cedar_common_kernel.ext.util.nat_step
  step*
  · rw [UScalar.lt_equiv, NAT_SAT_val] at *; omega
  · rw [NAT_SAT_val]

theorem to_nat_loop_total (s : Slice Std.U8) :
    ∀ (n : Nat) (acc : Std.U64) (i : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      acc.val ≤ natSat →
      cedar_common_kernel.ext.util.to_nat_loop s acc i ⦃ o => ∀ v, o = some v → v.val ≤ natSat ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro acc i hn hi ha
  rw [cedar_common_kernel.ext.util.to_nat_loop.eq_1]
  split
  · rename_i hlt; rw [susize_lt_len] at hlt
    step as ⟨c, hc⟩
    split
    · simp
    · split
      · simp
      · step as ⟨d, hd⟩
        step as ⟨acc1, hacc1⟩
        step as ⟨i3, hi3⟩
        step with ih (s.val.length - i3.val) (by omega) acc1 i3 rfl (by omega) hacc1
        exact o_post v o_post1
  · simpa using ha

@[step]
theorem to_nat_total (s : Slice Std.U8) :
    cedar_common_kernel.ext.util.to_nat s ⦃ o => ∀ v, o = some v → v.val ≤ natSat ⦄ := by
  unfold cedar_common_kernel.ext.util.to_nat
  step*
  exact to_nat_loop_total s _ 0#u64 0#usize rfl (by simp) (by simp)

@[step]
theorem to_int_total (s : Slice Std.U8) :
    cedar_common_kernel.ext.util.to_int s ⦃ o => ∀ v, o = some v → v.2.val ≤ natSat ⦄ := by
  unfold cedar_common_kernel.ext.util.to_int
  step*

@[step]
theorem frac_part_total (r : Std.U64) (rlen : Usize) (h : r.val ≤ natSat) :
    cedar_common_kernel.ext.decimal.frac_part r rlen ⦃ f => f.val ≤ 100000000000000000000 ⦄ := by
  unfold cedar_common_kernel.ext.decimal.frac_part
  step*

@[step]
theorem is_minus_total (s : Slice Std.U8) :
    cedar_common_kernel.ext.decimal.is_minus s ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.decimal.is_minus
  step*

@[step]
theorem decimal_of_total (neg : Bool) (l r : Std.U64) (rlen : Usize) (hl : l.val ≤ natSat)
    (hr : r.val ≤ natSat) :
    cedar_common_kernel.ext.decimal.decimal_of neg l r rlen ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.decimal.decimal_of
  step*
  case hmax =>
    subst i3_post
    rw [UScalar.lt_equiv] at *
    simp only [UScalar.hcast_val_eq] at *
    rw [Int.bmod_eq_of_le] <;> simp [I64.max] <;> simp at * <;> (try simp [I64.numBits]) <;> omega

/-- The kernel's `decimal::parse` returns on every `b[o..q]` in range. -/
theorem decimal_parse_total (b : Slice Std.U8) (o q : Usize) (h1 : o.val ≤ q.val)
    (h2 : q.val ≤ b.val.length) :
    cedar_common_kernel.ext.decimal.parse b o q ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.decimal.parse
  step*
  obtain ⟨_, i5⟩ := lv
  have := o1_post _ ‹_›
  have := o2_post _ ‹_›
  exact decimal_of_total _ _ _ _ (by simpa using o1_post _ ‹_›) (o2_post _ ‹_›)

end CommonProofs
