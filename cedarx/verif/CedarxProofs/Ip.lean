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

import CedarxProofs.Readers
import CedarxSpec.Thm.VM.IpOps

/-!
# The IP helpers of the Rust VM against those of the Lean VM

`ext.rs` computes `isInRange`, `isLoopback` and `isMulticast` with the same algorithm as
`CedarxSpec/Exec/VM.lean` (`ipLowMask`, `ipRangeOf`, `u128Le`, `ipInRangeOf`), on Aeneas `U64`/`U8`
instead of `UInt64`/`UInt8`. The one difference is in `ip_range_of`, which clamps the mask
width to `0` when the prefix exceeds the address width where the Lean VM wraps around; the
two agree on the fields of a spec IP value, whose prefix is at most the width (`PreOK`).
`ip_in_range_const` then reuses `IpOps.ipInRangeOf_ipFields` to get `IPNet.inRange`.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec Cedar.Spec.Ext.IPAddr

namespace CedarxProofs

open Cedarx.Packed.IpOps (ipFields_pre_le ipFields_loopback_v4 ipFields_loopback_v6
  ipFields_multicast_v4 ipFields_multicast_v6)

theorem toU64_and (x y : Std.U64) : toU64 (x &&& y) = toU64 x &&& toU64 y := by
  apply UInt64.toBitVec_inj.mp; simp [toU64, UScalar.bv_and]
theorem toU64_or (x y : Std.U64) : toU64 (x ||| y) = toU64 x ||| toU64 y := by
  apply UInt64.toBitVec_inj.mp; simp [toU64, UScalar.bv_or]
theorem toU64_not (x : Std.U64) : toU64 (~~~x) = ~~~toU64 x := by
  apply UInt64.toBitVec_inj.mp; simp [toU64, UScalar.bv_not]

theorem u128_le_corr (ah al bh bl : Std.U64) :
    ext.u128_le ah al bh bl ⦃ b => b = u128Le (toU64 ah) (toU64 al) (toU64 bh) (toU64 bl) ⦄ := by
  unfold ext.u128_le
  have e1 : (toU64 ah < toU64 bh) ↔ ah.val < bh.val := by
    rw [UInt64.lt_iff_toNat_lt, toU64_toNat, toU64_toNat]
  have e2 : (toU64 ah == toU64 bh) = true ↔ ah.val = bh.val := by
    rw [beq_iff_eq, ← UInt64.toNat_inj, toU64_toNat, toU64_toNat]
  have e3 : (toU64 al ≤ toU64 bl) ↔ al.val ≤ bl.val := by
    rw [UInt64.le_iff_toNat_le, toU64_toNat, toU64_toNat]
  simp only [u128Le]
  by_cases h1 : ah < bh
  · have : ah.val < bh.val := h1
    simp [h1, e1.mpr this]
  · have h1' : ¬ ah.val < bh.val := h1
    simp only [h1, ↓reduceIte]
    by_cases h2 : ah = bh
    · subst h2
      simp only [↓reduceIte, WP.spec_ok]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, e3, e1,
        beq_self_eq_true, true_and]
      show al.val ≤ bl.val ↔ _
      omega
    · have : ¬ ah.val = bh.val := fun e => h2 ((UScalar.eq_equiv _ _).mpr e)
      simp only [h2, ↓reduceIte, WP.spec_ok]
      symm
      rw [Bool.eq_false_iff]
      simp only [ne_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, e1, e2, e3]
      omega

theorem toU64_MAX : toU64 core.num.U64.MAX = 0xFFFFFFFFFFFFFFFF := by
  apply UInt64.toNat_inj.mp; rw [toU64_toNat]; simp [core.num.U64.MAX, U64.rMax]

theorem shl_one_toNat (k : UInt64) (hk : k.toNat < 64) :
    ((1 : UInt64) <<< k).toNat = 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_one, Nat.mod_eq_of_lt hk, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)

theorem pow_lt64 (k : Nat) (hk : k < 64) : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk

theorem ip_low_mask_corr (w : Std.U64) :
    ext.ip_low_mask w ⦃ r => (toU64 r.1, toU64 r.2) = ipLowMask (toU64 w) ⦄ := by
  unfold ext.ip_low_mask
  have hw := toU64_toNat w
  simp only [ipLowMask]
  by_cases h1 : w ≥ 128#u64
  · have : toU64 w ≥ 128 := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le, hw]; have : (128#u64).val ≤ w.val := h1; simpa using this
    simp only [h1, ↓reduceIte, this, WP.spec_ok, toU64_MAX]
  · have hn : ¬ toU64 w ≥ 128 := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le, hw]; have : ¬ (128#u64).val ≤ w.val := h1; simpa using this
    have hw128 : w.val < 128 := by have : ¬ (128#u64).val ≤ w.val := h1; simp at this; omega
    simp only [h1, hn, ↓reduceIte]
    by_cases h2 : w ≥ 64#u64
    · have h2' : 64 ≤ w.val := by have : (64#u64).val ≤ w.val := h2; simpa using this
      have : toU64 w ≥ 64 := by
        rw [ge_iff_le, UInt64.le_iff_toNat_le, hw]; simpa using h2'
      simp only [h2, this, ↓reduceIte]
      step as ⟨i, hi⟩
      have hi64 : i.val < 64 := by scalar_tac
      step as ⟨i1, hi1, _⟩
      have hi1' : i1.val = 2 ^ i.val := by
        rw [hi1, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by have := pow_lt64 _ hi64; simpa [U64.size, U64.numBits] using this)
      step as ⟨i2, hi2, _⟩
      · rw [hi1']; simp
      simp only [toU64_MAX, and_true]
      have hk : (toU64 w - 64).toNat = i.val := by
        rw [UInt64.toNat_sub_of_le _ _ this, hw, hi]; rfl
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le, shl_one_toNat _ (by rw [hk]; exact hi64), hk, toU64_toNat, hi2, hi1']
      · rfl
      · rw [UInt64.le_iff_toNat_le, shl_one_toNat _ (by rw [hk]; exact hi64)]
        simp
    · have h2' : w.val < 64 := by have : ¬ (64#u64).val ≤ w.val := h2; simp at this; omega
      have : ¬ toU64 w ≥ 64 := by
        rw [ge_iff_le, UInt64.le_iff_toNat_le, hw]; simpa using h2'
      simp only [h2, this, ↓reduceIte]
      step as ⟨i, hi, _⟩
      have hi' : i.val = 2 ^ w.val := by
        rw [hi, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by have := pow_lt64 _ h2'; simpa [U64.size, U64.numBits] using this)
      step as ⟨i1, hi1, _⟩
      · rw [hi']; simp
      refine ⟨by apply UInt64.toNat_inj.mp; rw [toU64_toNat]; simp, ?_⟩
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le, shl_one_toNat _ (by rw [hw]; exact h2'), hw, toU64_toNat, hi1, hi']
      · rfl
      · rw [UInt64.le_iff_toNat_le, shl_one_toNat _ (by rw [hw]; exact h2')]
        simp

theorem toU8_toUInt64_toNat (p : Std.U8) : (toU8 p).toUInt64.toNat = p.val := by
  simp [UInt8.toNat_toUInt64, toU8_toNat]

theorem ip_range_of_corr (v6 : Bool) (pre : Std.U8) (ah al : Std.U64)
    (hp : pre.val ≤ if v6 then 128 else 32) :
    ext.ip_range_of v6 pre ah al ⦃ r =>
      (toU64 r.1, toU64 r.2.1, toU64 r.2.2.1, toU64 r.2.2.2) =
        ipRangeOf v6 (toU8 pre) (toU64 ah) (toU64 al) ⦄ := by
  unfold ext.ip_range_of
  have key : ∀ (n : Std.U64) (n' : UInt64), n'.toNat = n.val → pre.val ≤ n.val →
      (do
        let i ← lift (UScalar.cast .U64 pre)
        let w ← if i <= n then do
            let i1 ← lift (UScalar.cast .U64 pre)
            n - i1
          else ok 0#u64
        let (mh, ml) ← ext.ip_low_mask w
        let i1 ← lift (~~~ mh)
        let lh ← lift (ah &&& i1)
        let i2 ← lift (~~~ ml)
        let ll ← lift (al &&& i2)
        let i3 ← lift (lh ||| mh)
        let i4 ← lift (ll ||| ml)
        ok (lh, ll, i3, i4)) ⦃ r =>
        (toU64 r.1, toU64 r.2.1, toU64 r.2.2.1, toU64 r.2.2.2) =
          (let (mh, ml) := ipLowMask (n' - (toU8 pre).toUInt64)
           let lh := toU64 ah &&& ~~~mh; let ll := toU64 al &&& ~~~ml
           (lh, ll, lh ||| mh, ll ||| ml)) ⦄ := by
    intro n n' hn hle
    have hc : (UScalar.cast .U64 pre).val = pre.val := by simp
    have hle' : UScalar.cast .U64 pre <= n := by show (UScalar.cast .U64 pre).val ≤ n.val; omega
    simp only [lift, bind_ok, hle', ↓reduceIte]
    step as ⟨w, hw⟩
    have hw' : toU64 w = n' - (toU8 pre).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [toU64_toNat, UInt64.toNat_sub_of_le, hn, toU8_toUInt64_toNat, hw, hc]
      rw [UInt64.le_iff_toNat_le, hn, toU8_toUInt64_toNat]; exact hle
    refine WP.spec_bind (ip_low_mask_corr w) ?_
    rintro ⟨mh, ml⟩ hm
    simp only [Std.uncurry_apply_pair, WP.spec_ok]
    rw [← hw', ← hm]
    simp only [toU64_and, toU64_or, toU64_not, and_self]
  cases v6
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hp ⊢
    exact key 32#u64 32 (by simp) (by simpa using hp)
  · simp only [↓reduceIte, bind_ok] at hp ⊢
    exact key 128#u64 128 (by simp) (by simpa using hp)

/-- The fields `(v6, prefix, hi, lo)` of the Rust as the Lean VM's. -/
def fieldsL (f : Bool × Std.U8 × Std.U64 × Std.U64) : Bool × UInt8 × UInt64 × UInt64 :=
  (f.1, toU8 f.2.1, toU64 f.2.2.1, toU64 f.2.2.2)

/-- The prefix of IP fields is at most the address width. -/
def PreOK (f : Bool × Std.U8 × Std.U64 × Std.U64) : Prop := f.2.1.val ≤ if f.1 then 128 else 32

theorem ip_in_range_corr (f g : Bool × Std.U8 × Std.U64 × Std.U64) (hf : PreOK f) (hg : PreOK g) :
    ext.ip_in_range f g ⦃ b => b = ipInRangeOf (fieldsL f).1 (fieldsL f).2.1 (fieldsL f).2.2.1
      (fieldsL f).2.2.2 (fieldsL g).1 (fieldsL g).2.1 (fieldsL g).2.2.1 (fieldsL g).2.2.2 ⦄ := by
  obtain ⟨b1, p1, h1, l1⟩ := f
  obtain ⟨b2, p2, h2, l2⟩ := g
  unfold ext.ip_in_range
  simp only [fieldsL, ipInRangeOf]
  simp only [Std.uncurry_apply_pair]
  by_cases hb : b1 = b2
  · subst hb
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
    refine WP.spec_bind (ip_range_of_corr b1 p1 h1 l1 hf) ?_
    rintro ⟨lh1, ll1, hh1, hl1⟩ e1
    simp only [Std.uncurry_apply_pair]
    refine WP.spec_bind (ip_range_of_corr b1 p2 h2 l2 hg) ?_
    rintro ⟨lh2, ll2, hh2, hl2⟩ e2
    simp only [Std.uncurry_apply_pair]
    simp only at e1 e2
    rw [← e1, ← e2]
    refine WP.spec_bind (u128_le_corr hh1 hl1 hh2 hl2) ?_
    intro b3 hb3
    cases b3
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; rw [← hb3]; rfl
    · simp only [↓reduceIte]
      refine WP.spec_mono (u128_le_corr lh2 ll2 lh1 ll1) ?_
      intro b hb; rw [hb, ← hb3]; rfl
  · have : (b1 != b2) = true := by simp [hb]
    simp only [this, ↓reduceIte, WP.spec_ok]
    simp [hb]

theorem ipFields_pre_le' (ip : IPAddr) :
    (ipFields ip).2.1.toNat ≤ if (ipFields ip).1 then 128 else 32 := by
  simpa [Cedarx.Packed.IpOps.ipBits] using ipFields_pre_le ip

theorem PreOK.of_fields {f : Bool × Std.U8 × Std.U64 × Std.U64} {ip : IPAddr}
    (h : fieldsL f = ipFields ip) : PreOK f := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun x => x.2.1.toNat) h
  simp only [fieldsL, toU8_toNat] at h1 h2
  unfold PreOK; rw [h1, h2]; exact ipFields_pre_le' ip

theorem fieldsL_const (b : Bool) (p : Std.U8) (h l : Std.U64) (p' : UInt8) (h' l' : UInt64)
    (hp : p.val = p'.toNat) (hh : h.val = h'.toNat) (hl : l.val = l'.toNat) :
    fieldsL (b, p, h, l) = (b, p', h', l') := by
  simp only [fieldsL, Prod.mk.injEq, true_and]
  refine ⟨UInt8.toNat_inj.mp (by rw [toU8_toNat, hp]), UInt64.toNat_inj.mp (by rw [toU64_toNat, hh]),
    UInt64.toNat_inj.mp (by rw [toU64_toNat, hl])⟩

/-- `ip_in_range` against a constant range given by spec IP value `c`. -/
theorem ip_in_range_const (f g : Bool × Std.U8 × Std.U64 × Std.U64) (ip c : IPAddr)
    (hf : fieldsL f = ipFields ip) (hg : fieldsL g = ipFields c) :
    ext.ip_in_range f g ⦃ b => b = ip.inRange c ⦄ := by
  refine WP.spec_mono (ip_in_range_corr f g (PreOK.of_fields hf) (PreOK.of_fields hg)) ?_
  intro b hb
  rw [hb, hf, hg, Cedarx.Packed.IpOps.ipInRangeOf_ipFields]

theorem ip_is_loopback_corr (f : Bool × Std.U8 × Std.U64 × Std.U64) (ip : IPAddr)
    (hf : fieldsL f = ipFields ip) :
    ext.ip_is_loopback f ⦃ b => b = ip.isLoopback ⦄ := by
  obtain ⟨b, p, h, l⟩ := f
  have hb := congrArg Prod.fst hf
  simp only [fieldsL] at hb
  unfold ext.ip_is_loopback
  simp only [Std.uncurry_apply_pair]
  cases ip with
  | V4 c =>
    simp only [ipFields] at hb; subst hb
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hg : fieldsL (false, 8#u8, 0#u64, 2130706432#u64) = ipFields (.V4 LOOP_BACK_CIDR_V4) := by
      rw [ipFields_loopback_v4]; exact fieldsL_const _ _ _ _ _ _ _ (by simp) (by simp) (by simp)
    refine WP.spec_mono (ip_in_range_const _ _ _ _ hf hg) ?_
    intro r hr; rw [hr]; rfl
  | V6 c =>
    simp only [ipFields] at hb; subst hb
    simp only [↓reduceIte]
    have hg : fieldsL (true, 128#u8, 0#u64, 1#u64) = ipFields (.V6 LOOP_BACK_CIDR_V6) := by
      rw [ipFields_loopback_v6]; exact fieldsL_const _ _ _ _ _ _ _ (by simp) (by simp) (by simp)
    refine WP.spec_mono (ip_in_range_const _ _ _ _ hf hg) ?_
    intro r hr; rw [hr]; rfl

theorem ip_is_multicast_corr (f : Bool × Std.U8 × Std.U64 × Std.U64) (ip : IPAddr)
    (hf : fieldsL f = ipFields ip) :
    ext.ip_is_multicast f ⦃ b => b = ip.isMulticast ⦄ := by
  obtain ⟨b, p, h, l⟩ := f
  have hb := congrArg Prod.fst hf
  simp only [fieldsL] at hb
  unfold ext.ip_is_multicast
  simp only [Std.uncurry_apply_pair]
  cases ip with
  | V4 c =>
    simp only [ipFields] at hb; subst hb
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hg : fieldsL (false, 4#u8, 0#u64, 3758096384#u64) = ipFields (.V4 MULTICAST_CIDR_V4) := by
      rw [ipFields_multicast_v4]; exact fieldsL_const _ _ _ _ _ _ _ (by simp) (by simp) (by simp)
    refine WP.spec_mono (ip_in_range_const _ _ _ _ hf hg) ?_
    intro r hr; rw [hr]; rfl
  | V6 c =>
    simp only [ipFields] at hb; subst hb
    simp only [↓reduceIte]
    have hg : fieldsL (true, 8#u8, 18374686479671623680#u64, 0#u64) = ipFields (.V6 MULTICAST_CIDR_V6) := by
      rw [ipFields_multicast_v6]; exact fieldsL_const _ _ _ _ _ _ _ (by simp) (by simp) (by simp)
    refine WP.spec_mono (ip_in_range_const _ _ _ _ hf hg) ?_
    intro r hr; rw [hr]; rfl

end CedarxProofs
