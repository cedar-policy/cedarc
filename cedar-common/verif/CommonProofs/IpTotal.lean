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

/-!
# The kernel's `ip` parser returns

`ipaddr::ip` returns `ok` for every `b[o..q]` in range. The IPv6 segment accumulator `acc` holds
`k` segments and stays below `2^(16 k)` while `k ≤ 7` (`AccB`), which bounds the multiplications by
`2^16` in `parse_num_segs_v6` and `pad_segs`.
-/
open Aeneas Aeneas.Std Result
namespace CommonProofs

@[step]
theorem prefix_of_nat_total (n size : Std.U64) :
    cedar_common_kernel.ext.ipaddr.prefix_of_nat n size ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.ipaddr.prefix_of_nat
  step*

@[step]
theorem is_zero_total (s : Slice Std.U8) :
    cedar_common_kernel.ext.ipaddr.is_zero s ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.ipaddr.is_zero
  step*

@[step]
theorem parse_prefix_nat_total (s : Slice Std.U8) (digits : Usize) (size : Std.U64) :
    cedar_common_kernel.ext.ipaddr.parse_prefix_nat s digits size ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.ipaddr.parse_prefix_nat
  step*

@[step]
theorem parse_num_v4_total (s : Slice Std.U8) :
    cedar_common_kernel.ext.ipaddr.parse_num_v4 s ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.ipaddr.parse_num_v4
  step*

@[step]
theorem ipv4_mk_total (a0 a1 a2 a3 : Std.U8) :
    cedar_common_kernel.ext.ipaddr.ipv4_mk a0 a1 a2 a3 ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.ipaddr.ipv4_mk
  step*

@[step]
theorem parse_segs_v4_total (s : Slice Std.U8) :
    cedar_common_kernel.ext.ipaddr.parse_segs_v4 s ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.ipaddr.parse_segs_v4
  step*

@[step]
theorem net_prefix_total (s : Slice Std.U8) (j digits : Usize) (size : Std.U64)
    (hj : j.val ≤ s.val.length) :
    cedar_common_kernel.ext.ipaddr.net_prefix s j digits size ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.ipaddr.net_prefix
  step*

@[step]
theorem parse_ipv4_net_total (s : Slice Std.U8) (j : Usize) (hj : j.val ≤ s.val.length) :
    cedar_common_kernel.ext.ipaddr.parse_ipv4_net s j ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.ipaddr.parse_ipv4_net
  step*

/-- The value of a hex digit byte, 16 for any other byte. -/
def hexv (c : Nat) : Nat :=
  if 48 ≤ c ∧ c ≤ 57 then c - 48 else if 97 ≤ c ∧ c ≤ 102 then c - 87
  else if 65 ≤ c ∧ c ≤ 70 then c - 55 else 16

theorem hexv_le (c : Nat) : hexv c ≤ 16 := by unfold hexv; split <;> (try split) <;> (try split) <;> omega

@[step]
theorem hex_val_total (c : Std.U8) :
    cedar_common_kernel.ext.ipaddr.hex_val c ⦃ r => r.val = hexv c.val ⦄ := by
  unfold cedar_common_kernel.ext.ipaddr.hex_val hexv
  step*

theorem seg_digits_total (s : Slice Std.U8) (i : Usize) :
    ∀ (m : Nat) (j : Usize) (n : Std.U32), s.val.length - j.val = m → i.val ≤ j.val →
      j.val ≤ s.val.length → j.val - i.val ≤ 5 → n.val < 16 ^ (j.val - i.val) →
      cedar_common_kernel.ext.ipaddr.parse_num_segs_v6_loop0_loop0 s i j n ⦃ r =>
        j.val ≤ r.1.val ∧ r.1.val ≤ s.val.length ∧ r.1.val - i.val ≤ 5 ∧
          r.2.val < 16 ^ (r.1.val - i.val) ⦄ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro j n hm hij hj hd hn
  rw [cedar_common_kernel.ext.ipaddr.parse_num_segs_v6_loop0_loop0.eq_1]
  split
  · rename_i hlt; rw [susize_lt_len] at hlt
    step as ⟨i2, hi2⟩
    split
    · rename_i hlt2
      rw [UScalar.lt_equiv] at hlt2
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      split
      · rename_i hlt3
        rw [UScalar.lt_equiv] at hlt3
        have hh := hexv_le s.val[j.val].val
        have hd4 : j.val - i.val ≤ 4 := by simp at hlt2; omega
        have hp : 16 ^ (j.val - i.val) ≤ 16 ^ 4 := Nat.pow_le_pow_right (by omega) hd4
        step as ⟨i5, hi5⟩
        step as ⟨i6, hi6⟩
        step as ⟨n1, hn1⟩
        step as ⟨j1, hj1⟩
        have e : 16 ^ (j1.val - i.val) = 16 * 16 ^ (j.val - i.val) := by
          rw [show j1.val - i.val = (j.val - i.val) + 1 by omega, Nat.pow_succ]; omega
        step with ih (s.val.length - j1.val) (by omega) j1 n1 rfl (by omega) (by omega) (by omega) (by
          rw [e]; simp at hlt3 hi4 hi6; omega)
        omega
      · simp; omega
    · simp; omega
  · simp; omega

/-- The size of `k` base-`2^16` digits. -/
def lim (k : Nat) : Nat := 2 ^ (16 * k)

theorem lim_succ (k : Nat) : lim (k + 1) = lim k * 65536 := by
  unfold lim; rw [show 16 * (k + 1) = 16 * k + 16 by omega, Nat.pow_add]

theorem lim_le (k : Nat) (hk : k ≤ 7) : lim k ≤ 2 ^ 112 := by
  unfold lim; exact Nat.pow_le_pow_right (by omega) (by omega)

/-- `acc` holds `k` segments: at most 8, and below `2^(16 k)` unless there are 8. -/
def AccB (acc k : Nat) : Prop := k ≤ 8 ∧ (k ≤ 7 → acc < lim k)

theorem parse_num_segs_loop_total (s : Slice Std.U8) :
    ∀ (m : Nat) (acc : Std.U128) (k i : Usize) (done : Bool),
      (if done then 0 else s.val.length - i.val + 1) = m → i.val ≤ s.val.length →
      AccB acc.val k.val →
      cedar_common_kernel.ext.ipaddr.parse_num_segs_v6_loop0 s acc k i done ⦃ r =>
        ∀ v, r = some v → AccB v.1.val v.2.val ⦄ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro acc k i done hm hi ha
  rw [cedar_common_kernel.ext.ipaddr.parse_num_segs_v6_loop0.eq_1]
  split
  · simpa using ha
  · rename_i hdn
    have hdn' : done = false := by simpa using hdn
    subst hdn'
    simp only [Bool.false_eq_true, ite_false] at hm
    have tailA : ∀ (j : Usize) (n : Std.U32), i.val < j.val → j.val < s.val.length →
        j.val - i.val ≤ 4 → n.val < 65536 → k.val < 8 →
        (do
          let i4 ← acc * 65536#u128
          let i5 ← lift (UScalar.cast .U128 n)
          let acc1 ← i4 + i5
          let k1 ← k + 1#usize
          let i7 ← j + 1#usize
          cedar_common_kernel.ext.ipaddr.parse_num_segs_v6_loop0 s acc1 k1 i7 false) ⦃ r =>
            ∀ v, r = some v → AccB v.1.val v.2.val ⦄ := by
      intro j n hij hj h4 hn hk
      have hl := lim_succ k.val
      have hle := lim_le k.val (by omega)
      have hb : acc.val < lim k.val := ha.2 (by omega)
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨acc1, hacc1⟩
      step as ⟨k1, hk1⟩
      have hA : AccB acc1.val k1.val := by
        refine ⟨by omega, fun _ => ?_⟩
        have : i5.val < 65536 := by rw [hi5, UScalar.cast_val_eq]; simp; omega
        have hl1 : lim k1.val = lim k.val * 65536 := by rw [hk1, hl]
        omega
      step as ⟨i7, hi7⟩
      step with ih (s.val.length - i7.val + 1) (by omega) acc1 k1 i7 false (by simp) (by omega) hA
      exact r_post v r_post1
    have tailB : ∀ (j : Usize) (n : Std.U32), i.val < j.val → j.val = s.val.length →
        j.val - i.val ≤ 4 → n.val < 65536 → k.val < 8 →
        (do
          let i4 ← acc * 65536#u128
          let i5 ← lift (UScalar.cast .U128 n)
          let acc1 ← i4 + i5
          let k1 ← k + 1#usize
          cedar_common_kernel.ext.ipaddr.parse_num_segs_v6_loop0 s acc1 k1 i true) ⦃ r =>
            ∀ v, r = some v → AccB v.1.val v.2.val ⦄ := by
      intro j n hij hj h4 hn hk
      have hl := lim_succ k.val
      have hle := lim_le k.val (by omega)
      have hb : acc.val < lim k.val := ha.2 (by omega)
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨acc1, hacc1⟩
      step as ⟨k1, hk1⟩
      have hA : AccB acc1.val k1.val := by
        refine ⟨by omega, fun _ => ?_⟩
        have : i5.val < 65536 := by rw [hi5, UScalar.cast_val_eq]; simp; omega
        have hl1 : lim k1.val = lim k.val * 65536 := by rw [hk1, hl]
        omega
      step with ih 0 (by omega) acc1 k1 i true (by simp) hi hA
      exact r_post v r_post1
    step with seg_digits_total s i _ i 0#u32 rfl (le_refl _) hi (by simp) (by simp) as ⟨j, n, hj1, hj2, hj3, hj4⟩
    split
    · simp
    · rename_i hne
      have hne' : j.val ≠ i.val := fun e => hne (UScalar.eq_of_val_eq e)
      step as ⟨i1, hi1⟩
      split
      · simp
      · rename_i hgt
        rw [gt_iff_lt, UScalar.lt_equiv] at hgt
        have h4 : j.val - i.val ≤ 4 := by simp at hgt; omega
        have hp : 16 ^ (j.val - i.val) ≤ 16 ^ 4 := Nat.pow_le_pow_right (by omega) h4
        have hn : n.val < 65536 := by simp at hj4 hp; omega
        split
        · rename_i hlt; rw [susize_lt_len] at hlt
          step as ⟨i3, hi3⟩
          split
          · simp
          · rename_i hne58
            split
            · simp
            · rename_i hk
              rw [ge_iff_le, UScalar.le_equiv] at hk
              exact tailA j n (by omega) (by omega) h4 hn (by have h8 : (8#usize).val = 8 := rfl; simp only [not_le] at hk; omega)
        · rename_i hlt; rw [susize_lt_len] at hlt
          split
          · simp
          · rename_i hk
            rw [ge_iff_le, UScalar.le_equiv] at hk
            exact tailB j n (by omega) (by omega) h4 hn (by have h8 : (8#usize).val = 8 := rfl; simp only [not_le] at hk; omega)

theorem AccB_zero : AccB 0 0 := ⟨by omega, fun _ => by unfold lim; simp⟩

@[step]
theorem parse_num_segs_v6_total (s : Slice Std.U8) (acc : Std.U128) (k : Usize)
    (ha : AccB acc.val k.val) :
    cedar_common_kernel.ext.ipaddr.parse_num_segs_v6 s acc k ⦃ r =>
      ∀ v, r = some v → AccB v.1.val v.2.val ⦄ := by
  unfold cedar_common_kernel.ext.ipaddr.parse_num_segs_v6
  step*
  exact parse_num_segs_loop_total s (s.val.length - 0 + 1) acc k 0#usize false (by simp) (by simp) ha

theorem pad_segs_loop_total (z : Usize) (k : Nat) (hkz : k + z.val ≤ 8) :
    ∀ (m : Nat) (a : Std.U128) (i : Usize), z.val - i.val = m → i.val ≤ z.val →
      AccB a.val (k + i.val) →
      cedar_common_kernel.ext.ipaddr.pad_segs_loop z a i ⦃ r => AccB r.val (k + z.val) ⦄ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a i hm hi ha
  rw [cedar_common_kernel.ext.ipaddr.pad_segs_loop.eq_1]
  split
  · rename_i hlt; rw [UScalar.lt_equiv] at hlt
    have hl := lim_succ (k + i.val)
    have hle := lim_le (k + i.val) (by omega)
    have hb : a.val < lim (k + i.val) := ha.2 (by omega)
    step as ⟨a1, ha1⟩
    step as ⟨i1, hi1⟩
    step with ih (z.val - i1.val) (by omega) a1 i1 rfl (by omega) (by
      refine ⟨by omega, fun _ => ?_⟩
      rw [hi1, show k + (i.val + 1) = (k + i.val) + 1 by omega, hl]
      omega)
    exact r_post
  · rename_i hlt; rw [UScalar.lt_equiv] at hlt
    have : i.val = z.val := by omega
    rw [this] at ha
    simpa using ha

@[step]
theorem pad_segs_total (acc : Std.U128) (k z : Usize) (hkz : k.val + z.val ≤ 8)
    (ha : AccB acc.val k.val) :
    cedar_common_kernel.ext.ipaddr.pad_segs acc k z ⦃ r =>
      AccB r.1.val r.2.val ⦄ := by
  unfold cedar_common_kernel.ext.ipaddr.pad_segs
  step with pad_segs_loop_total z k.val hkz _ acc 0#usize rfl (by simp) (by simpa using ha) as ⟨a, ha1⟩
  step as ⟨i, hi⟩
  simp only [hi]
  exact ha1

@[step]
theorem parse_segs_v6_total (s : Slice Std.U8) :
    cedar_common_kernel.ext.ipaddr.parse_segs_v6 s ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.ipaddr.parse_segs_v6
  step*
  all_goals try exact AccB_zero
  · obtain ⟨a1, a2⟩ := r
    show (if a2 = 8#usize then ok (some a1) else ok none) ⦃ _ => True ⦄
    split <;> simp
  · obtain ⟨a1, a2⟩ := r1
    obtain ⟨c1, c2⟩ := r2
    have h1 := o_post _ ‹_›
    have h2 := o1_post _ ‹_›
    simp only at h1 h2 ⊢
    step*
    obtain ⟨i13, _⟩ := r
    simp

@[step]
theorem parse_ipv6_net_total (s : Slice Std.U8) (j : Usize) (hj : j.val ≤ s.val.length) :
    cedar_common_kernel.ext.ipaddr.parse_ipv6_net s j ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.ipaddr.parse_ipv6_net
  step*

theorem ip_total (b : Slice Std.U8) (o q : Usize) (h1 : o.val ≤ q.val) (h2 : q.val ≤ b.val.length) :
    cedar_common_kernel.ext.ipaddr.ip b o q ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.ipaddr.ip
  step*

@[step]
theorem prefix_to_u8_total (p : Option Std.U8) (w : Std.U8) :
    cedar_common_kernel.ext.ipaddr.prefix_to_u8 p w ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.ipaddr.prefix_to_u8
  cases p <;> step*

theorem ip_fields_total (n : cedar_common_kernel.ext.ipaddr.IpNet) :
    cedar_common_kernel.ext.ipaddr.ip_fields n ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.ipaddr.ip_fields
  cases n <;> step*

end CommonProofs
