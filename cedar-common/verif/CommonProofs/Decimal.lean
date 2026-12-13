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
import Cedar.Spec.Ext.Decimal

/-!
# The kernel's `decimal` parser is Cedar's

`decimal_parse_rel`: when the bytes of `b[o..q]` are those of `str` and the kernel's
`decimal::parse b o q` (`kernel/src/ext/decimal.rs`) returns `ok w`, the value of `w` is the value of
`Decimal.parse str` (`Cedar/Spec/Ext/Decimal.lean:48`). `decimal_parse_eq` first states
`Decimal.parse` on the character list (`decL`); the proof then follows the kernel through
`find_split`, `to_int_rel` and `to_nat_rel` (`Strings.lean`).

The kernel tests the byte length of the right part where Lean counts characters. When the
right part is a nonempty list of digits the two are equal (`enc_digits`); otherwise
`toNat?'` fails and both sides return `none`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec.Ext

namespace CommonProofs

/-- `Int64.ofInt?` on the value. -/
def decInt (i : Int) : Option Int := if Int64.MIN ≤ i ∧ i ≤ Int64.MAX then some i else none

theorem ofInt?_map (i : Int) : (Int64.ofInt? i).map Int64.toInt = decInt i := by
  unfold decInt
  split
  · rename_i h
    rw [Int64.ofInt?_some_iff.1 h, Option.map_some, Int64.toInt_ofInt]
    congr 1
    simp only [Int64.MIN, Int64.MAX] at h
    rw [Int.bmod_eq_of_le] <;> simp [Int64.size] <;> omega
  · rename_i h
    rw [(Int64.ofInt?_none_iff).1 (by simp only [Int64.MIN, Int64.MAX] at h ⊢; omega)]
    rfl

/-- `Decimal.parse` on the character list. -/
def decL (cs : List Char) : Option Int :=
  match List.splitOnP (fun c => decide (c = '.')) cs with
  | [l, r] =>
    if l = ['-'] then none
    else if 0 < r.length ∧ r.length ≤ 4 then
      match intL l, natL r with
      | some a, some b =>
        decInt (if l.head? = some '-' then a * 10 ^ 4 - b * 10 ^ (4 - r.length)
          else a * 10 ^ 4 + b * 10 ^ (4 - r.length))
      | _, _ => none
    else none
  | _ => none

theorem ofList_eq_minus (l : List Char) : String.ofList l = "-" ↔ l = ['-'] := by
  constructor
  · intro h; have := congrArg String.toList h; simpa using this
  · rintro rfl; rfl

theorem decimal_parse_eq (str : String) : (Decimal.parse str).map Int64.toInt = decL str.toList := by
  unfold Decimal.parse decL
  rw [String.splitToList_of_valid]
  generalize List.splitOnP (fun c => decide (c = '.')) str.toList = L
  rcases L with _ | ⟨l, _ | ⟨r, _ | ⟨x, t⟩⟩⟩
  · rfl
  · simp only [List.map_cons, List.map_nil]
    split <;> simp_all
  · simp only [List.map_cons, List.map_nil]
    by_cases hm : l = ['-']
    · subst hm; rfl
    · rw [ite_eq_right hm]
      split
      · rename_i h; exact absurd ((ofList_eq_minus l).1 (by simp at h; exact h.1)) hm
      · rename_i left right hne heq
        simp only [List.cons.injEq, and_true] at heq
        obtain ⟨rfl, rfl⟩ := heq
        simp only [String.length_ofList, DECIMAL_DIGITS, toInt?'_eq, toNat?'_eq,
          String.toList_ofList]
        split
        · split
          · rename_i a b ha hb
            rw [ha, hb]
            simp only [Decimal.decimal?, ofInt?_map]
            have hp : (String.ofList l).startsWith "-" = decide (l.head? = some '-') := by
              rw [Bool.eq_iff_iff, String.startsWith_string_iff, decide_eq_true_iff]
              simp only [String.toList_ofList]
              cases l <;> simp [eq_comm]
            rw [hp]
            congr 1
            by_cases hh : l.head? = some '-' <;> simp [hh, Int.pow_eq]
          · rename_i hn
            split
            · rename_i a b ha hb; exact absurd hb (hn a b ha)
            · rfl
        · rfl
      · rename_i h; simp at h
  · simp only [List.map_cons]
    split <;> simp_all

/-! ### The kernel side -/

theorem is_minus_ok {v : Slice Std.U8} {b : Bool}
    (h : cedar_common_kernel.ext.decimal.is_minus v = ok b) : b = decide (bs v = [45]) := by
  unfold cedar_common_kernel.ext.decimal.is_minus at h
  dsimp only at h
  split at h
  · rename_i hl
    have hl' : v.val.length = 1 := by have := congrArg UScalar.val hl; simpa using this
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hi, rfl⟩ := sindex_eq_ok hx
    simp only [Result.ok.injEq] at h1; subst h1
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 hl'
    simp only [hy, bs, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    show decide (y = 45#u8) = decide (toU8 y = toU8 45#u8)
    rw [decide_eq_decide]; exact ⟨congrArg toU8, fun e => toU8_inj e⟩
  · rename_i hl
    simp only [Result.ok.injEq] at h; subst h
    have hl' : v.val.length ≠ 1 := fun e => hl (UScalar.eq_of_val_eq (by simpa using e))
    symm; rw [decide_eq_false_iff_not]
    intro e; apply hl'; simpa [bs] using congrArg List.length e

theorem frac_part_ok {r : Std.U64} {rlen : Usize} {f : Std.U128} (h1 : 1 ≤ rlen.val)
    (h4 : rlen.val ≤ 4) (h : cedar_common_kernel.ext.decimal.frac_part r rlen = ok f) :
    f.val = r.val * 10 ^ (4 - rlen.val) := by
  unfold cedar_common_kernel.ext.decimal.frac_part at h
  split at h
  · rename_i e; have := congrArg UScalar.val e; simp at this
    obtain ⟨i, hi, h2⟩ := bind_eq_ok h
    simp only [lift, Result.ok.injEq] at hi; subst hi
    rw [umul_ok h2, this]; simp
  · rename_i e1
    split at h
    · rename_i e; have := congrArg UScalar.val e; simp at this
      obtain ⟨i, hi, h2⟩ := bind_eq_ok h
      simp only [lift, Result.ok.injEq] at hi; subst hi
      rw [umul_ok h2, this]; simp
    · rename_i e2
      split at h
      · rename_i e; have := congrArg UScalar.val e; simp at this
        obtain ⟨i, hi, h2⟩ := bind_eq_ok h
        simp only [lift, Result.ok.injEq] at hi; subst hi
        rw [umul_ok h2, this]; simp
      · rename_i e3
        simp only [Result.ok.injEq] at h; subst h
        have n1 : rlen.val ≠ 1 := fun e => e1 (UScalar.eq_of_val_eq (by simpa using e))
        have n2 : rlen.val ≠ 2 := fun e => e2 (UScalar.eq_of_val_eq (by simpa using e))
        have n3 : rlen.val ≠ 3 := fun e => e3 (UScalar.eq_of_val_eq (by simpa using e))
        have : rlen.val = 4 := by omega
        rw [this]; simp

/-- The sign applied to the magnitude, then `decInt`. -/
def decSigned (neg : Bool) (m : Nat) : Option Int := decInt (if neg then -(m : Int) else m)

theorem decimal_of_ok {neg : Bool} {l r : Std.U64} {rlen : Usize} {o : Option Std.I64}
    (h1 : 1 ≤ rlen.val) (h4 : rlen.val ≤ 4)
    (h : cedar_common_kernel.ext.decimal.decimal_of neg l r rlen = ok o) :
    o.map (·.val) = decSigned neg (l.val * 10 ^ 4 + r.val * 10 ^ (4 - rlen.val)) := by
  unfold cedar_common_kernel.ext.decimal.decimal_of at h
  obtain ⟨i, hi, h2⟩ := bind_eq_ok h
  simp only [lift, Result.ok.injEq] at hi; subst hi
  obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
  obtain ⟨i2, hi2, h5⟩ := bind_eq_ok h3
  obtain ⟨m, hm, h6⟩ := bind_eq_ok h5
  have em : m.val = l.val * 10 ^ 4 + r.val * 10 ^ (4 - rlen.val) := by
    rw [uadd_ok hm, umul_ok hi1, frac_part_ok h1 h4 hi2]; simp
  rw [← em]
  unfold decSigned decInt
  simp only [Int64.MIN, Int64.MAX]
  cases neg
  · simp only [Bool.false_eq_true, ite_false] at h6 ⊢
    split at h6
    · rename_i hle; rw [UScalar.le_equiv] at hle; simp at hle
      obtain ⟨i3, hi3, h7⟩ := bind_eq_ok h6
      simp only [lift, Result.ok.injEq] at hi3 h7; subst hi3 h7
      rw [ite_eq_left (by omega)]
      simp only [Option.map_some]
      rw [UScalar.hcast_val_eq, Int.bmod_eq_of_le] <;> simp; omega
    · rename_i hle; rw [UScalar.le_equiv] at hle; simp at hle
      simp only [Result.ok.injEq] at h6; subst h6
      rw [ite_eq_right (by omega)]; rfl
  · simp only [ite_true] at h6 ⊢
    split at h6
    · rename_i hlt; rw [UScalar.lt_equiv] at hlt; simp at hlt
      obtain ⟨i3, hi3, h7⟩ := bind_eq_ok h6
      simp only [lift, Result.ok.injEq] at hi3; subst hi3
      obtain ⟨i4, hi4, h8⟩ := bind_eq_ok h7
      simp only [Result.ok.injEq] at h8; subst h8
      rw [ite_eq_left (by omega)]
      simp only [Option.map_some, Option.some.injEq]
      rw [isub_ok hi4, UScalar.hcast_val_eq, Int.bmod_eq_of_le] <;> simp; omega
    · rename_i hlt; rw [UScalar.lt_equiv] at hlt; simp at hlt
      split at h6
      · rename_i heq; have := congrArg UScalar.val heq; simp at this
        obtain ⟨i3, hi3, h7⟩ := bind_eq_ok h6
        simp only [Result.ok.injEq] at h7; subst h7
        rw [ite_eq_left (by omega)]
        simp only [Option.map_some, Option.some.injEq]
        rw [isub_ok hi3]; simp; omega
      · rename_i heq
        have : m.val ≠ 9223372036854775808 := fun e => heq (UScalar.eq_of_val_eq (by simpa using e))
        simp only [Result.ok.injEq] at h6; subst h6
        rw [ite_eq_right (by omega)]; rfl

/-- Saturating the left part at `natSat` does not change the result: a saturated left part
is out of range, as the exact one is. -/
theorem decSigned_sat (neg : Bool) (n f : Nat) (hf : f < 10 ^ 4) :
    decSigned neg (min n natSat * 10 ^ 4 + f) = decSigned neg (n * 10 ^ 4 + f) := by
  rcases Nat.le_total n natSat with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h]
    have hs : natSat = 100000000000000000 := rfl
    unfold decSigned decInt
    simp only [Int64.MIN, Int64.MAX]
    cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem enc_minus {l : List Char} : enc l = [45] ↔ l = ['-'] := by
  constructor
  · intro h; exact enc_inj (h.trans rfl)
  · rintro rfl; rfl

/-- `natL` on a part that `decL` reads, as the kernel sees it. -/
theorem natL_bytes {r : List Char} {b : Nat} (h : natL r = some b) :
    (enc r).length = r.length ∧ b < 10 ^ r.length := by
  obtain ⟨-, hd, rfl⟩ := natL_some h
  refine ⟨by rw [enc_digits hd, List.length_map], ?_⟩
  simpa using ofDigitChars_lt r hd 0

/-- The kernel's `decimal::parse` of `b[o..q]` is `Decimal.parse` (`Decimal.lean:48`) on the
value, when the bytes of `b[o..q]` are those of `str`. -/
theorem decimal_parse_rel {b : Slice Std.U8} {o q : Usize} {str : String}
    (hv : (b.val.slice o.val q.val).map toU8 = str.toUTF8.data.toList)
    {w : Option Std.I64} (h : cedar_common_kernel.ext.decimal.parse b o q = ok w) :
    w.map (·.val) = (Decimal.parse str).map Int64.toInt := by
  rw [decimal_parse_eq]
  unfold cedar_common_kernel.ext.decimal.parse at h
  obtain ⟨s, hsl, h0⟩ := bind_eq_ok h
  clear h
  have hs := entry_rel hv hsl
  generalize str.toList = cs at hs
  have ep : List.splitOnP (· == toU8 46#u8) (bs s) =
      (List.splitOnP (fun c => decide (c = '.')) cs).map enc := by
    rw [hs]; exact splitOnP_enc_ascii '.' _ (by decide) rfl cs
  obtain ⟨d, hd, h1⟩ := bind_eq_ok h0
  obtain ⟨-, hdl, ed⟩ := find_split (by simp) hd
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at ed
  rw [ed] at ep
  unfold decL
  generalize List.splitOnP (fun c => decide (c = '.')) cs = L at ep
  clear h0 hd
  dsimp only at h1
  split at h1
  · rename_i hdeq
    have : d.val = s.val.length := by have := congrArg UScalar.val hdeq; simpa using this
    simp only [Result.ok.injEq] at h1; subst h1
    rw [ite_eq_right (by omega)] at ep
    rcases L with _ | ⟨l, _ | ⟨x, t⟩⟩ <;> simp_all
  rename_i hdne
  have hdlt : d.val < s.val.length := by
    have : d.val ≠ s.val.length := fun e => hdne (UScalar.eq_of_val_eq (by simpa using e))
    omega
  rw [ite_eq_left hdlt] at ep
  obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
  have e1 := add1_eq_ok hi1
  obtain ⟨e, he, h3⟩ := bind_eq_ok h2
  obtain ⟨-, hel, ee⟩ := find_split (by omega) he
  rw [e1] at ee
  rw [ee] at ep
  split at h3
  · rename_i hne
    simp only [Result.ok.injEq] at h3; subst h3
    have helt : e.val < s.val.length := by
      have : e.val ≠ s.val.length := fun x => (bne_iff_ne).1 hne (UScalar.eq_of_val_eq (by simpa using x))
      omega
    rw [ite_eq_left helt] at ep
    have hne' := List.splitOnP_ne_nil (· == toU8 46#u8) ((bs s).drop (e.val + 1))
    rcases L with _ | ⟨l, _ | ⟨x, _ | ⟨y, t⟩⟩⟩
    · simp at ep
    · simp at ep
    · simp only [List.map_cons, List.map_nil, List.cons.injEq] at ep; exact absurd ep.2.2.symm (Ne.symm hne')
    · rfl
  rename_i heq
  have heq' : e.val = s.val.length := by simpa using heq
  rw [ite_eq_right (by omega)] at ep
  obtain ⟨L', hL', h4⟩ := bind_eq_ok h3
  obtain ⟨R', hR', h5⟩ := bind_eq_ok h4
  have bL := (bs_sub hL').2.2
  have bR := (bs_sub hR').2.2
  rw [e1] at bR
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, Slice.len_val] at bL bR
  rcases L with _ | ⟨l, _ | ⟨r, _ | ⟨x, t⟩⟩⟩
  · simp at ep
  · simp at ep
  swap; · simp at ep
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ep
  have eL : bs L' = enc l := by rw [bL, ep.1]
  have eR : bs R' = enc r := by
    rw [bR, ← ep.2, heq', List.take_of_length_le (by simp [bs])]
  simp only
  clear h1 h2 h3 h4 ed ee hL' hR' hsl hv
  obtain ⟨b, hb, h4⟩ := bind_eq_ok h5
  have eb := is_minus_ok hb
  simp only [eL, enc_minus] at eb
  split at h4
  · rename_i hbt
    simp only [Result.ok.injEq] at h4; subst h4
    rw [hbt] at eb
    rw [ite_eq_left (of_decide_eq_true eb.symm)]; rfl
  · rename_i hbt
    have hm : ¬ l = ['-'] := fun e => by simp [e] at eb; simp [eb] at hbt
    rw [ite_eq_right hm]
    have h5 := h4
    have hrl : R'.val.length = (enc r).length := by simpa [bs] using congrArg List.length eR
    have hlenR : (Slice.len R').val = R'.val.length := by simp
    have hDD : cedar_common_kernel.ext.decimal.DECIMAL_DIGITS.val = 4 := by
      unfold cedar_common_kernel.ext.decimal.DECIMAL_DIGITS; rfl
    cases hn : natL r with
    | none =>
      suffices ho : w = none by
        subst ho; split <;> (try split) <;> simp_all
      split at h5
      · simp only [Result.ok.injEq] at h5; subst h5; rfl
      split at h5
      · simp only [Result.ok.injEq] at h5; subst h5; rfl
      obtain ⟨oi, hoi, h6⟩ := bind_eq_ok h5
      split at h6
      · simp only [Result.ok.injEq] at h6; subst h6; rfl
      obtain ⟨o1, ho1, h7⟩ := bind_eq_ok h6
      have := to_nat_rel eR ho1
      rw [hn] at this
      split at h7
      · simp only [Result.ok.injEq] at h7; subst h7; rfl
      · simp at this
    | some b =>
      obtain ⟨hrb, hb4⟩ := natL_bytes hn
      have hS : natSat = 100000000000000000 := rfl
      split at h5
      · rename_i h0
        simp only [Result.ok.injEq] at h5; subst h5
        have : R'.val.length = 0 := by rw [← hlenR, h0]; rfl
        rw [ite_eq_right (by omega)]; rfl
      rename_i h0
      split at h5
      · rename_i hgt
        simp only [Result.ok.injEq] at h5; subst h5
        rw [gt_iff_lt, UScalar.lt_equiv, hDD, hlenR] at hgt
        rw [ite_eq_right (by omega)]; rfl
      rename_i hgt
      rw [gt_iff_lt, UScalar.lt_equiv, hDD, hlenR] at hgt
      have h0' : R'.val.length ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      rw [ite_eq_left (by omega)]
      obtain ⟨oi, hoi, h6⟩ := bind_eq_ok h5
      have ti := to_int_rel eL hoi
      split at h6
      · simp only [Result.ok.injEq] at h6; subst h6
        have : intL l = none := by
          unfold intL
          by_cases hh : l.head? = some '-' <;> simp_all
        rw [this]; rfl
      rename_i p
      obtain ⟨o1, ho1, h7⟩ := bind_eq_ok h6
      have tn := to_nat_rel eR ho1
      rw [hn] at tn
      split at h7
      · simp at tn
      rename_i rn
      have hrn : rn.val = b := by
        simp only [Option.map_some, Option.some.injEq] at tn
        rw [tn, Nat.min_eq_left]
        have : 10 ^ r.length ≤ 10 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      obtain ⟨b1, hb1, h8⟩ := bind_eq_ok h7
      have eb1 := starts_with_ok hb1
      rw [toU8_45, eL] at eb1
      have hmin : (enc l).head? = some 45 ↔ l.head? = some '-' := enc_head (by decide) rfl
      rcases p with ⟨sg, m⟩
      have hR : (Slice.len R').val = r.length := by rw [hlenR, hrl, hrb]
      have d := decimal_of_ok (by omega) (by omega) h8
      rw [hR, hrn] at d
      have hf : b * 10 ^ (4 - r.length) < 10 ^ 4 := by
        have e : 10 ^ 4 = 10 ^ r.length * 10 ^ (4 - r.length) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [e]; exact Nat.mul_lt_mul_of_pos_right hb4 (Nat.pow_pos (by decide))
      by_cases hh : l.head? = some '-'
      · rw [ite_eq_left hh] at ti
        cases hnt : natL l.tail with
        | none => simp [hnt] at ti
        | some n =>
          simp only [hnt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ti
          obtain ⟨rfl, hmv⟩ := ti
          have hb1' : b1 = true := by rw [eb1]; simpa using hmin.2 hh
          rw [hb1', hmv, decSigned_sat _ _ _ hf] at d
          have hi : intL l = some (-(n : Int)) := by
            unfold intL; rw [ite_eq_left hh, hnt]; rfl
          rw [hi, d]
          simp only [ite_eq_left hh]
          unfold decSigned
          simp only [ite_true]
          congr 1; push_cast; ring
      · rw [ite_eq_right hh] at ti
        cases hnt : natL l with
        | none => simp [hnt] at ti
        | some n =>
          simp only [hnt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ti
          obtain ⟨rfl, hmv⟩ := ti
          have hb1' : b1 = false := by
            rw [eb1]; simpa using fun e => hh (hmin.1 e)
          rw [hb1', hmv, decSigned_sat _ _ _ hf] at d
          have hi : intL l = some (n : Int) := by
            unfold intL; rw [ite_eq_right hh, hnt]; rfl
          rw [hi, d]
          simp only [ite_eq_right hh]
          unfold decSigned
          simp only [Bool.false_eq_true, ite_false]
          push_cast; rfl

end CommonProofs
