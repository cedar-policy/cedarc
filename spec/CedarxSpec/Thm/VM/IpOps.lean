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

/-
  CedarxSpec.Thm.VM.IpOps — the packed VM's IP address opcodes
  (`ipisv4`, `ipisv6`, `iploop`, `ipmcst`, `iprnge`) compute the Cedar spec
  functions (`Cedar/Spec/Ext/IPAddr.lean`) on the packed fields `ipFields ip`.

  The VM keeps an IP value as `(v6, prefix, hi, lo)` and computes ranges on
  `(hi, lo)` word pairs with masks (`ipLowMask`, `ipRangeOf`, `u128Le`). The spec
  computes `CIDR.range` on `BitVec 32` / `BitVec 128` with shifts and modular
  `+`/`-`. Both sides are taken to `Nat`: with `s = n - pre` the subnet width,
  `lo = X / 2^s * 2^s` and `hi = lo + 2^s - 1` (`ipRangeOf_nat`, `range_toNat`),
  where `X = hi * 2^64 + lo` (`n128`) is the address.

  Main results: `ipInRangeOf_ipFields`, `ipFields_inj`, and the arena corollaries
  `ipisv4_eq`, `ipisv6_eq`, `ipInRange_eq`, `ipIsLoopback_eq`, `ipIsMulticast_eq`,
  whose hypothesis is the IP clause of `VCorr`.
-/
module

public import CedarxSpec.Exec.VM
public import Cedar.Spec.Ext.IPAddr
import all CedarxSpec.Exec.VM
import all CedarxSpec.Exec.Arena
import all Cedar.Spec.Ext.IPAddr

namespace Cedarx.Packed.IpOps

open Cedar.Spec
open Cedar.Spec.Ext.IPAddr

/-! ### Nat and UInt64 bit lemmas -/

/-- `x &&& (2^64 - 2^k)` clears the low `k` bits. -/
theorem nat_and_high (x k : Nat) (hx : x < 2^64) (hk : k ≤ 64) :
    x &&& (2^64 - 1 - (2^k - 1)) = x / 2^k * 2^k := by
  have e : 2^64 - 1 - (2^k - 1) = (2^(64-k) - 1) * 2^k := by
    have h1 : 2^64 = 2^(64-k) * 2^k := by rw [← Nat.pow_add]; congr 1; omega
    have h2 : 0 < 2^k := Nat.two_pow_pos k
    rw [h1, Nat.sub_mul, Nat.one_mul]; omega
  rw [e]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases hj : k ≤ j
  · have : j - k + k = j := by omega
    rw [this]
    by_cases hj2 : j < 64
    · simp [hj, show j - k < 64 - k by omega]
    · have : x.testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]
  · simp [hj]

theorem two_pow_sub_one_toNat (k : UInt64) (hk : k.toNat < 64) :
    ((1 : UInt64) <<< k - 1).toNat = 2^k.toNat - 1 := by
  have hp : 2^k.toNat < 2^64 := Nat.pow_lt_pow_right (by omega) hk
  have h0 : 0 < 2^k.toNat := Nat.two_pow_pos _
  rw [UInt64.toNat_sub, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hk]
  simp only [UInt64.toNat_one, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hp]
  rw [show 2^64 - 1 + 2^k.toNat = (2^k.toNat - 1) + 2^64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- Clearing the low `k < 64` bits of a word. -/
theorem and_not_mask (x k : UInt64) (hk : k.toNat < 64) :
    (x &&& ~~~((1 : UInt64) <<< k - 1)).toNat = x.toNat / 2^k.toNat * 2^k.toNat := by
  rw [UInt64.toNat_and, UInt64.toNat_not, two_pow_sub_one_toNat k hk]
  exact nat_and_high _ _ x.toNat_lt (by omega)

/-- Setting the low `k < 64` bits of a word whose low `k` bits are clear. -/
theorem or_mask (y k : UInt64) (hk : k.toNat < 64) (hy : y.toNat % 2^k.toNat = 0) :
    (y ||| ((1 : UInt64) <<< k - 1)).toNat = y.toNat + 2^k.toNat - 1 := by
  rw [UInt64.toNat_or, two_pow_sub_one_toNat k hk]
  have h0 : 0 < 2^k.toNat := Nat.two_pow_pos _
  have hq : y.toNat = 2^k.toNat * (y.toNat / 2^k.toNat) := by
    have := Nat.div_add_mod y.toNat (2^k.toNat); omega
  rw [hq, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  rw [← hq]; omega

theorem and_not_ones (x : UInt64) : x &&& ~~~0xFFFFFFFFFFFFFFFF = 0 := by
  apply UInt64.toNat_inj.mp; simp [UInt64.toNat_and, UInt64.toNat_not]

theorem or_ones (x : UInt64) : x ||| 0xFFFFFFFFFFFFFFFF = 0xFFFFFFFFFFFFFFFF := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_or]
  exact BitVec.or_allOnes

/-! ### 128-bit values as `(hi, lo)` word pairs -/

/-- The natural number denoted by a `(hi, lo)` pair. -/
@[expose] public def n128 (h l : UInt64) : Nat := h.toNat * 2^64 + l.toNat

theorem u128Le_eq (ah al bh bl : UInt64) :
    u128Le ah al bh bl = decide (n128 ah al ≤ n128 bh bl) := by
  have := al.toNat_lt; have := bl.toNat_lt
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [u128Le, n128, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  rcases Nat.lt_trichotomy ah.toNat bh.toNat with h | h | h
  · have : ah.toNat * 2^64 + 2^64 ≤ bh.toNat * 2^64 := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
    constructor <;> intro <;> omega
  · constructor <;> intro <;> omega
  · have : bh.toNat * 2^64 + 2^64 ≤ ah.toNat * 2^64 := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
    constructor
    · rintro (h' | ⟨h', _⟩)
      · exact absurd h' (Nat.lt_asymm h)
      · exact absurd h' (Nat.ne_of_gt h)
    · intro h'; exfalso; omega

/-- The range of `ipLowMask w`, in `Nat`: `lo` clears the low `w` bits of the
    128-bit value and `hi = lo + 2^w - 1`. -/
theorem ipLowMask_range (w ah al : UInt64) (hw : w.toNat ≤ 128) :
    n128 (ah &&& ~~~(ipLowMask w).1) (al &&& ~~~(ipLowMask w).2)
      = n128 ah al / 2^w.toNat * 2^w.toNat ∧
    n128 ((ah &&& ~~~(ipLowMask w).1) ||| (ipLowMask w).1)
         ((al &&& ~~~(ipLowMask w).2) ||| (ipLowMask w).2)
      = n128 ah al / 2^w.toNat * 2^w.toNat + 2^w.toNat - 1 := by
  have hah := ah.toNat_lt; have hal := al.toNat_lt
  have hQ : (0 : Nat) < 2^64 := Nat.two_pow_pos 64
  unfold ipLowMask
  by_cases h128 : w ≥ 128
  · have hw' : w.toNat = 128 := by
      have := UInt64.le_iff_toNat_le.mp h128; simp at this; omega
    simp only [h128, ite_true, and_not_ones, or_ones, n128, hw']
    have hX : ah.toNat * 2^64 + al.toNat < 2^128 := by
      have : ah.toNat * 2^64 + 2^64 ≤ 2^64 * 2^64 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hah
      have e : (2:Nat)^128 = 2^64 * 2^64 := by rw [← Nat.pow_add]
      omega
    rw [Nat.div_eq_of_lt hX]
    simp
  · simp only [h128, ite_false]
    by_cases h64 : w ≥ 64
    · have hw64 : 64 ≤ w.toNat := by
        have := UInt64.le_iff_toNat_le.mp h64; simpa using this
      have hlt : w.toNat < 128 := by
        have : ¬ (128 ≤ w.toNat) := fun h => h128 (UInt64.le_iff_toNat_le.mpr (by simpa using h))
        omega
      simp only [h64, ite_true]
      have hk : (w - 64).toNat = w.toNat - 64 := by
        rw [UInt64.toNat_sub_of_le _ _ h64]; rfl
      have hk' : (w - 64).toNat < 64 := by omega
      rw [and_not_ones, or_ones]
      have hlh := and_not_mask ah (w - 64) hk'
      have hor := or_mask (ah &&& ~~~((1 : UInt64) <<< (w - 64) - 1)) (w - 64) hk'
        (by rw [hlh]; exact Nat.mul_mod_left _ _)
      rw [hk] at hlh hor
      simp only [n128, hlh, hor]
      -- `2^w = 2^k * 2^64` and `(ah * 2^64 + al) / 2^w = ah / 2^k`.
      have ew : 2^w.toNat = 2^64 * 2^(w.toNat - 64) := by rw [← Nat.pow_add]; congr 1; omega
      have ed : (ah.toNat * 2^64 + al.toNat) / 2^w.toNat = ah.toNat / 2^(w.toNat - 64) := by
        rw [ew, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ hQ,
          Nat.div_eq_of_lt hal, Nat.zero_add]
      rw [ed, ew]
      have hP : 0 < 2^(w.toNat - 64) := Nat.two_pow_pos _
      generalize ah.toNat / 2^(w.toNat - 64) = q at *
      generalize 2^(w.toNat - 64) = P at *
      simp only [UInt64.toNat_ofNat]
      have h1 : q * P * 2^64 = q * (2^64 * P) := by
        rw [Nat.mul_comm (2^64) P, Nat.mul_assoc]
      have h2 : (q * P + P - 1) * 2^64 = q * P * 2^64 + P * 2^64 - 2^64 := by
        rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul]
      have h3 : 2^64 ≤ P * 2^64 := Nat.le_mul_of_pos_left _ hP
      have h4 : q * (2^64 * P) + 2^64 * P = q * P * 2^64 + P * 2^64 := by
        rw [h1, Nat.mul_comm (2^64) P]
      have : (18446744073709551615 : Nat) % 2^64 = 2^64 - 1 := by decide
      omega
    · have hw64 : w.toNat < 64 := by
        have : ¬ (64 ≤ w.toNat) := fun h => h64 (UInt64.le_iff_toNat_le.mpr (by simpa using h))
        omega
      simp only [h64, ite_false]
      have hll := and_not_mask al w hw64
      have hor := or_mask (al &&& ~~~((1 : UInt64) <<< w - 1)) w hw64
        (by rw [hll]; exact Nat.mul_mod_left _ _)
      have e0 : ah &&& ~~~(0 : UInt64) = ah := by simp
      simp only [n128, e0, UInt64.or_zero, hll, hor]
      have ew : 2^64 = 2^(64 - w.toNat) * 2^w.toNat := by rw [← Nat.pow_add]; congr 1; omega
      have hP : 0 < 2^w.toNat := Nat.two_pow_pos _
      have ed : (ah.toNat * 2^64 + al.toNat) / 2^w.toNat * 2^w.toNat
          = ah.toNat * 2^64 + al.toNat / 2^w.toNat * 2^w.toNat := by
        rw [ew, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.add_mul,
          Nat.add_comm]
      rw [ed]
      have : 0 < 2^w.toNat := hP
      omega

/-- Width in bits of the address space of an IP value: 128 or 32. -/
@[expose] public def ipBits (v6 : Bool) : Nat := if v6 then 128 else 32

/-- `ipRangeOf` in `Nat`: `lo` clears the low `w = n - pre` bits, `hi = lo + 2^w - 1`. -/
theorem ipRangeOf_nat (v6 : Bool) (pre : UInt8) (ah al : UInt64)
    (hp : pre.toNat ≤ ipBits v6) :
    n128 (ipRangeOf v6 pre ah al).1 (ipRangeOf v6 pre ah al).2.1
      = n128 ah al / 2^(ipBits v6 - pre.toNat) * 2^(ipBits v6 - pre.toNat) ∧
    n128 (ipRangeOf v6 pre ah al).2.2.1 (ipRangeOf v6 pre ah al).2.2.2
      = n128 ah al / 2^(ipBits v6 - pre.toNat) * 2^(ipBits v6 - pre.toNat)
        + 2^(ipBits v6 - pre.toNat) - 1 := by
  have hw : ((if v6 then (128 : UInt64) else 32) - pre.toUInt64).toNat = ipBits v6 - pre.toNat := by
    cases v6 <;> simp only [ipBits, Bool.false_eq_true, ite_false, ite_true] at hp ⊢ <;>
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hp))] <;> simp
  have := ipLowMask_range ((if v6 then (128 : UInt64) else 32) - pre.toUInt64) ah al
    (by rw [hw]; simp only [ipBits]; split <;> omega)
  rw [hw] at this
  exact this

/-- `ipInRangeOf` in `Nat`. -/
theorem ipInRangeOf_nat (v₁ : Bool) (p₁ : UInt8) (h₁ l₁ : UInt64)
    (v₂ : Bool) (p₂ : UInt8) (h₂ l₂ : UInt64)
    (hp₁ : p₁.toNat ≤ ipBits v₁) (hp₂ : p₂.toNat ≤ ipBits v₂) :
    ipInRangeOf v₁ p₁ h₁ l₁ v₂ p₂ h₂ l₂ =
      (v₁ == v₂ &&
       decide (n128 h₁ l₁ / 2^(ipBits v₁ - p₁.toNat) * 2^(ipBits v₁ - p₁.toNat)
                 + 2^(ipBits v₁ - p₁.toNat) - 1 ≤
               n128 h₂ l₂ / 2^(ipBits v₂ - p₂.toNat) * 2^(ipBits v₂ - p₂.toNat)
                 + 2^(ipBits v₂ - p₂.toNat) - 1) &&
       decide (n128 h₂ l₂ / 2^(ipBits v₂ - p₂.toNat) * 2^(ipBits v₂ - p₂.toNat) ≤
               n128 h₁ l₁ / 2^(ipBits v₁ - p₁.toNat) * 2^(ipBits v₁ - p₁.toNat))) := by
  obtain ⟨e₁, f₁⟩ := ipRangeOf_nat v₁ p₁ h₁ l₁ hp₁
  obtain ⟨e₂, f₂⟩ := ipRangeOf_nat v₂ p₂ h₂ l₂ hp₂
  unfold ipInRangeOf
  generalize ipRangeOf v₁ p₁ h₁ l₁ = r₁ at *
  generalize ipRangeOf v₂ p₂ h₂ l₂ = r₂ at *
  obtain ⟨a₁, b₁, c₁, d₁⟩ := r₁
  obtain ⟨a₂, b₂, c₂, d₂⟩ := r₂
  simp only at e₁ f₁ e₂ f₂ ⊢
  rw [u128Le_eq, u128Le_eq, e₁, f₁, e₂, f₂, Bool.and_assoc]

/-! ### The spec side: `CIDR.range` in `Nat` -/

theorem prefix_toNat_le {w : Nat} (p : IPNetPrefix w) : p.toNat ≤ ADDR_SIZE w := by
  cases p with
  | none => simp [IPNetPrefix.toNat]
  | some q => simp only [IPNetPrefix.toNat]; exact Nat.le_of_lt q.isLt

theorem subnetWidth_toNat {w : Nat} (c : CIDR w) :
    c.subnetWidth.toNat = ADDR_SIZE w - c.pre.toNat := by
  unfold CIDR.subnetWidth
  have hn : ADDR_SIZE w < 2 ^ ADDR_SIZE w := Nat.lt_two_pow_self
  cases h : c.pre with
  | none => simp [IPNetPrefix.toNat]
  | some q =>
    simp only [IPNetPrefix.toNat]
    have hq : q.toNat < ADDR_SIZE w := q.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (a := q.toNat) (by omega),
      BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := ADDR_SIZE w) hn]
    rw [show 2 ^ ADDR_SIZE w - q.toNat + ADDR_SIZE w = (ADDR_SIZE w - q.toNat) + 2 ^ ADDR_SIZE w
      by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `X / 2^s * 2^s + 2^s ≤ 2^n` for `X < 2^n`, `s ≤ n`. -/
theorem floor_add_le (X s n : Nat) (hX : X < 2^n) (hs : s ≤ n) :
    X / 2^s * 2^s + 2^s ≤ 2^n := by
  have hP : 0 < 2^s := Nat.two_pow_pos s
  have e : 2^n = 2^(n-s) * 2^s := by rw [← Nat.pow_add]; congr 1; omega
  have : X / 2^s < 2^(n-s) := (Nat.div_lt_iff_lt_mul hP).mpr (e ▸ hX)
  rw [e, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ this

theorem sub_one_add_mod (T M : Nat) (h1 : 1 ≤ T) (h2 : T ≤ M) :
    (M - 1 + T % M) % M = T - 1 := by
  rcases Nat.lt_or_eq_of_le h2 with h | h
  · rw [Nat.mod_eq_of_lt h, show M - 1 + T = (T - 1) + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · subst h; rw [Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]

/-- Spec `CIDR.range` in `Nat`, with `s = n - pre` the subnet width. -/
theorem range_toNat {w : Nat} (c : CIDR w) :
    c.range.1.toNat = c.addr.toNat / 2^(ADDR_SIZE w - c.pre.toNat) * 2^(ADDR_SIZE w - c.pre.toNat) ∧
    c.range.2.toNat = c.addr.toNat / 2^(ADDR_SIZE w - c.pre.toNat) * 2^(ADDR_SIZE w - c.pre.toNat)
      + 2^(ADDR_SIZE w - c.pre.toNat) - 1 := by
  have hs := subnetWidth_toNat c
  have hle := prefix_toNat_le c.pre
  generalize hsdef : ADDR_SIZE w - c.pre.toNat = s at hs
  have hsn : s ≤ ADDR_SIZE w := by omega
  unfold CIDR.range
  simp only
  generalize c.subnetWidth = sw at hs
  have hX := c.addr.isLt
  have hP : 0 < 2^s := Nat.two_pow_pos s
  have hlo : ((c.addr >>> sw) <<< sw).toNat = c.addr.toNat / 2^s * 2^s := by
    rw [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', hs, BitVec.toNat_shiftLeft,
      BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hX)
  refine ⟨hlo, ?_⟩
  have hb := floor_add_le c.addr.toNat s (ADDR_SIZE w) hX hsn
  generalize (c.addr >>> sw) <<< sw = lo at hlo
  have h1 : 1 % 2 ^ ADDR_SIZE w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by simp [ADDR_SIZE]))
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.shiftLeft_eq', hs, BitVec.toNat_shiftLeft,
    hlo, BitVec.toNat_ofNat, Nat.shiftLeft_eq, h1, Nat.one_mul]
  generalize c.addr.toNat / 2^s * 2^s = L at *
  rcases Nat.lt_or_eq_of_le hsn with hlt | heq
  · have : 2^s < 2^ADDR_SIZE w := Nat.pow_lt_pow_right (by omega) hlt
    rw [Nat.mod_eq_of_lt this]
    exact sub_one_add_mod _ _ (by omega) hb
  · subst heq
    have hL : L = 0 := by omega
    subst hL
    rw [Nat.mod_self, Nat.add_zero, Nat.zero_mod, Nat.add_zero,
      Nat.mod_eq_of_lt (by omega)]
    simp

theorem CIDR.inRange_nat {w : Nat} (c₁ c₂ : CIDR w) :
    c₁.inRange c₂ =
      (decide (c₁.addr.toNat / 2^(ADDR_SIZE w - c₁.pre.toNat) * 2^(ADDR_SIZE w - c₁.pre.toNat)
                 + 2^(ADDR_SIZE w - c₁.pre.toNat) - 1 ≤
               c₂.addr.toNat / 2^(ADDR_SIZE w - c₂.pre.toNat) * 2^(ADDR_SIZE w - c₂.pre.toNat)
                 + 2^(ADDR_SIZE w - c₂.pre.toNat) - 1) &&
       decide (c₂.addr.toNat / 2^(ADDR_SIZE w - c₂.pre.toNat) * 2^(ADDR_SIZE w - c₂.pre.toNat) ≤
               c₁.addr.toNat / 2^(ADDR_SIZE w - c₁.pre.toNat) * 2^(ADDR_SIZE w - c₁.pre.toNat))) := by
  obtain ⟨e₁, f₁⟩ := range_toNat c₁
  obtain ⟨e₂, f₂⟩ := range_toNat c₂
  unfold CIDR.inRange
  simp only [ge_iff_le, BitVec.le_def, e₁, f₁, e₂, f₂]

/-! ### `ipFields` -/

theorem pre_toUInt8_toNat {w : Nat} (p : IPNetPrefix w) (h : ADDR_SIZE w < 256) :
    p.toNat.toUInt8.toNat = p.toNat := by
  have := prefix_toNat_le p
  simp only [Nat.toUInt8_eq]
  exact Nat.mod_eq_of_lt (by omega)

theorem n128_V4 (c : CIDR V4_WIDTH) : n128 0 c.addr.toNat.toUInt64 = c.addr.toNat := by
  have : c.addr.toNat < 2^32 := c.addr.isLt
  simp only [n128, UInt64.toNat_zero, Nat.zero_mul, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    Nat.zero_add]
  exact Nat.mod_eq_of_lt (by omega)

theorem n128_V6 (c : CIDR V6_WIDTH) :
    n128 (c.addr.toNat >>> 64).toUInt64 c.addr.toNat.toUInt64 = c.addr.toNat := by
  have hX : c.addr.toNat < 2^64 * 2^64 := by
    rw [← Nat.pow_add]; exact c.addr.isLt
  have : c.addr.toNat / 2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr hX
  simp only [n128, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt this]
  have := Nat.div_add_mod c.addr.toNat (2^64)
  rw [Nat.mul_comm] at this
  exact this

public theorem ipFields_pre_le (ip : IPAddr) : (ipFields ip).2.1.toNat ≤ ipBits (ipFields ip).1 := by
  cases ip with
  | V4 c =>
    simp only [ipFields, ipBits, Bool.false_eq_true, ite_false]
    rw [pre_toUInt8_toNat _ (by decide)]; exact prefix_toNat_le c.pre
  | V6 c =>
    simp only [ipFields, ipBits, ite_true]
    rw [pre_toUInt8_toNat _ (by decide)]; exact prefix_toNat_le c.pre

/-- `ipInRangeOf` on the packed fields of two spec IP values is `IPNet.inRange`. -/
public theorem ipInRangeOf_ipFields (ip ip' : IPAddr) :
    ipInRangeOf (ipFields ip).1 (ipFields ip).2.1 (ipFields ip).2.2.1 (ipFields ip).2.2.2
                (ipFields ip').1 (ipFields ip').2.1 (ipFields ip').2.2.1 (ipFields ip').2.2.2
      = ip.inRange ip' := by
  rw [ipInRangeOf_nat _ _ _ _ _ _ _ _ (ipFields_pre_le ip) (ipFields_pre_le ip')]
  cases ip with
  | V4 c =>
    cases ip' with
    | V4 c' =>
      simp only [ipFields, IPNet.inRange, n128_V4, pre_toUInt8_toNat _ (by decide : ADDR_SIZE V4_WIDTH < 256),
        CIDR.inRange_nat, ipBits, Bool.false_eq_true, ite_false, BEq.rfl, Bool.true_and]
      rfl
    | V6 c' => simp [ipFields, IPNet.inRange]
  | V6 c =>
    cases ip' with
    | V4 c' => simp [ipFields, IPNet.inRange]
    | V6 c' =>
      simp only [ipFields, IPNet.inRange, n128_V6, pre_toUInt8_toNat _ (by decide : ADDR_SIZE V6_WIDTH < 256),
        CIDR.inRange_nat, ipBits, ite_true, BEq.rfl, Bool.true_and]
      rfl

/-- `ipFields` is injective, so the VM's field-wise IP equality is spec `==`. -/
public theorem ipFields_inj {ip ip' : IPAddr} (h : ipFields ip = ipFields ip') : ip = ip' := by
  have prefix_inj : ∀ {w : Nat} (p q : IPNetPrefix w), ADDR_SIZE w < 256 →
      p.toNat.toUInt8 = q.toNat.toUInt8 → p = q := by
    intro w p q hw hpq
    have e : p.toNat = q.toNat := by
      have := congrArg UInt8.toNat hpq
      rwa [pre_toUInt8_toNat _ hw, pre_toUInt8_toNat _ hw] at this
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some q => simp only [IPNetPrefix.toNat] at e; have := q.isLt; simp [ADDR_SIZE] at e; omega
    | some p =>
      cases q with
      | none => simp only [IPNetPrefix.toNat] at e; have := p.isLt; simp [ADDR_SIZE] at e; omega
      | some q => simp only [IPNetPrefix.toNat] at e; rw [BitVec.eq_of_toNat_eq e]
  cases ip with
  | V4 c =>
    cases ip' with
    | V4 c' =>
      simp only [ipFields, Prod.mk.injEq, true_and] at h
      obtain ⟨hp, ha⟩ := h
      have ea : c.addr = c'.addr := by
        apply BitVec.eq_of_toNat_eq
        rw [← n128_V4 c, ← n128_V4 c', ha]
      have ep := prefix_inj c.pre c'.pre (by decide) hp
      cases c; cases c'; simp_all
    | V6 c' => simp [ipFields] at h
  | V6 c =>
    cases ip' with
    | V4 c' => simp [ipFields] at h
    | V6 c' =>
      simp only [ipFields, Prod.mk.injEq, true_and] at h
      obtain ⟨hp, hh, hl⟩ := h
      have ea : c.addr = c'.addr := by
        apply BitVec.eq_of_toNat_eq
        rw [← n128_V6 c, ← n128_V6 c', hh, hl]
      have ep := prefix_inj c.pre c'.pre (by decide) hp
      cases c; cases c'; simp_all

public theorem ipFields_loopback_v4 : ipFields (.V4 LOOP_BACK_CIDR_V4) = (false, 8, 0, 0x7F000000) := by
  decide
public theorem ipFields_loopback_v6 : ipFields (.V6 LOOP_BACK_CIDR_V6) = (true, 128, 0, 1) := by
  decide
public theorem ipFields_multicast_v4 : ipFields (.V4 MULTICAST_CIDR_V4) = (false, 4, 0, 0xE0000000) := by
  decide
public theorem ipFields_multicast_v6 :
    ipFields (.V6 MULTICAST_CIDR_V6) = (true, 8, 0xFF00000000000000, 0) := by
  decide

/-! ### Arena corollaries

`h` is the IP clause of `VCorr`: the four fields read at `r` are `ipFields ip`. -/

section Arena
variable {a : Arena} {r r' : Ref} {ip ip' : IPAddr}

theorem fields_eq {a : Arena} {r : Ref} {f : Bool × UInt8 × UInt64 × UInt64}
    (h : (a.ipIsV6 r, a.ipPre r, a.ipHi r, a.ipLo r) = f) :
    a.ipIsV6 r = f.1 ∧ a.ipPre r = f.2.1 ∧ a.ipHi r = f.2.2.1 ∧ a.ipLo r = f.2.2.2 := by
  subst h; exact ⟨rfl, rfl, rfl, rfl⟩

public theorem ipisv4_eq (h : (a.ipIsV6 r, a.ipPre r, a.ipHi r, a.ipLo r) = ipFields ip) :
    (!a.ipIsV6 r) = ip.isV4 := by
  have := congrArg Prod.fst h
  simp only at this
  rw [this]; cases ip <;> rfl

public theorem ipisv6_eq (h : (a.ipIsV6 r, a.ipPre r, a.ipHi r, a.ipLo r) = ipFields ip) :
    a.ipIsV6 r = ip.isV6 := by
  have := congrArg Prod.fst h
  simp only at this
  rw [this]; cases ip <;> rfl

public theorem ipInRange_eq (h : (a.ipIsV6 r, a.ipPre r, a.ipHi r, a.ipLo r) = ipFields ip)
    (h' : (a.ipIsV6 r', a.ipPre r', a.ipHi r', a.ipLo r') = ipFields ip') :
    ipInRange a r r' = ip.inRange ip' := by
  unfold ipInRange
  obtain ⟨h1, h2, h3, h4⟩ := fields_eq h
  obtain ⟨h1', h2', h3', h4'⟩ := fields_eq h'
  rw [h1, h2, h3, h4, h1', h2', h3', h4']
  exact ipInRangeOf_ipFields ip ip'

public theorem ipIsLoopback_eq (h : (a.ipIsV6 r, a.ipPre r, a.ipHi r, a.ipLo r) = ipFields ip) :
    ipIsLoopback a r = ip.isLoopback := by
  unfold ipIsLoopback
  obtain ⟨h1, h2, h3, h4⟩ := fields_eq h
  simp only [h1, h2, h3, h4]
  cases ip with
  | V4 c =>
    have := ipInRangeOf_ipFields (.V4 c) (.V4 LOOP_BACK_CIDR_V4)
    rw [ipFields_loopback_v4] at this
    exact this
  | V6 c =>
    have := ipInRangeOf_ipFields (.V6 c) (.V6 LOOP_BACK_CIDR_V6)
    rw [ipFields_loopback_v6] at this
    exact this

public theorem ipIsMulticast_eq (h : (a.ipIsV6 r, a.ipPre r, a.ipHi r, a.ipLo r) = ipFields ip) :
    ipIsMulticast a r = ip.isMulticast := by
  unfold ipIsMulticast
  obtain ⟨h1, h2, h3, h4⟩ := fields_eq h
  simp only [h1, h2, h3, h4]
  cases ip with
  | V4 c =>
    have := ipInRangeOf_ipFields (.V4 c) (.V4 MULTICAST_CIDR_V4)
    rw [ipFields_multicast_v4] at this
    exact this
  | V6 c =>
    have := ipInRangeOf_ipFields (.V6 c) (.V6 MULTICAST_CIDR_V6)
    rw [ipFields_multicast_v6] at this
    exact this

end Arena

end Cedarx.Packed.IpOps
