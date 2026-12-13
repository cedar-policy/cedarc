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

import Kernel
import KernelProofs.Readers
import KernelProofs.Mem

/-!
# UTF-8 validation

`utf8::utf8_ok` (`kernel/src/utf8.rs`) is written as Lean's `ByteArray.validateUTF8`
(`parseFirstByte`, `verify₂` to `verify₄`). `utf8_ok_eq`: on `b[o..q]` it returns
`validateUTF8` of those bytes. The artifact decoder (`decode::utf8_ok`, on a `Vec`) and the
protobuf loader (`proto::string`) both call it: `decode_utf8_ok_eq` and `utf8_ok_enc` (it
accepts the bytes of a `String`) here, `ProtoUtf8.string_ok` for the loader.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open ByteArray.utf8DecodeChar?

namespace KernelProofs

theorem utf8_length (s : String) : (utf8 s).length = s.toUTF8.size := by
  simp only [utf8, ByteArray.size, Array.length_toList]

/-- The bytes of a slice. -/
def sBytes (s : Slice Std.U8) : ByteArray := ⟨(s.val.map toU8).toArray⟩

theorem sBytes_size (s : Slice Std.U8) : (sBytes s).size = s.length := by
  simp [sBytes, ByteArray.size, Slice.length]

theorem sBytes_getElem (s : Slice Std.U8) (i : Nat) (h : i < s.length) :
    (sBytes s)[i]'(by rw [sBytes_size]; exact h) = toU8 s.val[i] := by
  simp only [sBytes, ByteArray.getElem_eq_getElem_data, List.getElem_toArray, List.getElem_map]

namespace Utf8

theorem bad_cont_eq (y : Std.U8) :
    utf8.bad_cont y = ok (!(toU8 y).isUTF8ContinuationByte) := by
  unfold utf8.bad_cont
  simp only [lift, Std.bind_ok, UInt8.isUTF8ContinuationByte]
  congr 1

theorem le_u32 (a r : Std.U32) : (a ≤ r) ↔ toU32 a ≤ toU32 r := by
  rw [UScalar.le_equiv]; rfl

theorem verify2_eq (w x : Std.U8) : utf8.verify2 w x = ok (verify₂ (toU8 w) (toU8 x)) := by
  unfold utf8.verify2
  rw [bad_cont_eq]
  simp only [Std.bind_ok, verify₂]
  split
  · rfl
  · simp only [lift, Std.bind_ok, HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar,
      UScalar.shiftLeft]
    have h1 : ((6#i32 : Std.I32).val ≥ 0) = True := by simp
    have h2 : ((6#i32 : Std.I32).toNat < UScalarTy.U32.numBits) = True := by simp
    simp only [h1, h2, ↓reduceIte, Std.bind_ok]
    congr 1

theorem shl_ok (x : Std.U32) (k : Std.I32) (h0 : k.val ≥ 0) (h1 : k.toNat < 32) :
    (x <<< k : Result Std.U32) = ok ⟨x.bv.shiftLeft k.toNat⟩ := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft, h0,
    show k.toNat < UScalarTy.U32.numBits from h1, ↓reduceIte]

theorem lt_u32 (a r : Std.U32) : (a < r) ↔ toU32 a < toU32 r := by
  rw [UScalar.lt_equiv]; rfl

theorem asm3_eq (w x y : Std.U8) :
    toU32 ((⟨(UScalar.cast .U32 (w &&& 15#u8)).bv.shiftLeft (12#i32 : Std.I32).toNat⟩ : Std.U32) |||
      ⟨(UScalar.cast .U32 (x &&& 63#u8)).bv.shiftLeft (6#i32 : Std.I32).toNat⟩ |||
      UScalar.cast .U32 (y &&& 63#u8)) = assemble₃Unchecked (toU8 w) (toU8 x) (toU8 y) := rfl

theorem verify3_eq (w x y : Std.U8) :
    utf8.verify3 w x y = ok (verify₃ (toU8 w) (toU8 x) (toU8 y)) := by
  unfold utf8.verify3
  rw [bad_cont_eq, bad_cont_eq]
  simp only [Std.bind_ok, verify₃, Bool.or_eq_true]
  by_cases hx : (!(toU8 x).isUTF8ContinuationByte) = true
  · simp [hx]
  · by_cases hy : (!(toU8 y).isUTF8ContinuationByte) = true
    · simp [hy]
    · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, or_self, lift, Std.bind_ok,
        shl_ok _ 12#i32 (by decide) (by decide), shl_ok _ 6#i32 (by decide) (by decide)]
      have c1 : toU32 2048#u32 = 2048 := rfl
      have c2 : toU32 55296#u32 = 55296 := rfl
      have c3 : toU32 57343#u32 = 57343 := rfl
      simp only [le_u32, lt_u32, asm3_eq, c1, c2, c3]
      split <;> (try split) <;> simp_all

theorem asm4_eq (w x y z : Std.U8) :
    toU32 ((⟨(UScalar.cast .U32 (w &&& 7#u8)).bv.shiftLeft (18#i32 : Std.I32).toNat⟩ : Std.U32) |||
      ⟨(UScalar.cast .U32 (x &&& 63#u8)).bv.shiftLeft (12#i32 : Std.I32).toNat⟩ |||
      ⟨(UScalar.cast .U32 (y &&& 63#u8)).bv.shiftLeft (6#i32 : Std.I32).toNat⟩ |||
      UScalar.cast .U32 (z &&& 63#u8)) = assemble₄Unchecked (toU8 w) (toU8 x) (toU8 y) (toU8 z) :=
  rfl

theorem verify4_eq (w x y z : Std.U8) :
    utf8.verify4 w x y z = ok (verify₄ (toU8 w) (toU8 x) (toU8 y) (toU8 z)) := by
  unfold utf8.verify4
  rw [bad_cont_eq, bad_cont_eq, bad_cont_eq]
  simp only [Std.bind_ok, verify₄, Bool.or_eq_true]
  by_cases hx : (!(toU8 x).isUTF8ContinuationByte) = true
  · simp [hx]
  · by_cases hy : (!(toU8 y).isUTF8ContinuationByte) = true
    · simp [hy]
    · by_cases hz : (!(toU8 z).isUTF8ContinuationByte) = true
      · simp [hz]
      · simp only [hx, hy, hz, Bool.false_eq_true, ↓reduceIte, or_self, lift, Std.bind_ok,
          shl_ok _ 18#i32 (by decide) (by decide), shl_ok _ 12#i32 (by decide) (by decide),
          shl_ok _ 6#i32 (by decide) (by decide)]
        have c1 : toU32 65536#u32 = 65536 := rfl
        have c2 : toU32 1114111#u32 = 1114111 := rfl
        simp only [le_u32, asm4_eq, c1, c2]
        split <;> simp_all

theorem toU8_iff {x y : Std.U8} : toU8 x = toU8 y ↔ x = y :=
  ⟨KernelProofs.toU8_inj, fun h => h ▸ rfl⟩

theorem toU8_and' (x c : Std.U8) : toU8 (x &&& c) = toU8 x &&& toU8 c := rfl

/-- The bytes `b[o..q]` as a `ByteArray`. -/
def ex (b : Slice Std.U8) (o q : Nat) : ByteArray := (sBytes b).extract o q

theorem ex_size {b : Slice Std.U8} {o q : Nat} (h : o ≤ q) (hq : q ≤ b.length) :
    (ex b o q).size = q - o := by
  simp only [ex, ByteArray.size_extract, sBytes_size]; omega

theorem ex_getElem {b : Slice Std.U8} {o q j : Nat} (h : o ≤ q) (hq : q ≤ b.length)
    (hj : j < q - o) :
    (ex b o q)[j]'(by rw [ex_size h hq]; exact hj) =
      toU8 (b.val[o + j]'(by have : b.length = b.val.length := rfl; omega)) := by
  simp only [ex, ByteArray.getElem_extract]
  rw [sBytes_getElem b (o + j) (by omega)]

section VAt
variable {d : ByteArray} {j : Nat} (hj : j < d.size)
include hj

theorem vat_one (h : d[j] &&& 0x80 = 0) :
    ∃ hv : d.validateUTF8At j = true,
      (d[j]'(ByteArray.lt_size_of_validateUTF8At hv)).utf8ByteSize
        (ByteArray.isUTF8FirstByte_of_validateUTF8At hv) = 1 := by
  have hp : parseFirstByte d[j] = .done := by simp [parseFirstByte, h]
  have hv : d.validateUTF8At j = true := by
    unfold ByteArray.validateUTF8At; simp only [hj, ↓reduceDIte]
    split <;> rename_i heq <;> rw [hp] at heq <;> first | rfl | cases heq
  exact ⟨hv, by simp [UInt8.utf8ByteSize, h]⟩

theorem vat_two (h1 : ¬ d[j] &&& 0x80 = 0) (h2 : d[j] &&& 0xe0 = 0xc0) (hj1 : j + 1 < d.size)
    (hv2 : verify₂ d[j] d[j + 1] = true) :
    ∃ hv : d.validateUTF8At j = true,
      (d[j]'(ByteArray.lt_size_of_validateUTF8At hv)).utf8ByteSize
        (ByteArray.isUTF8FirstByte_of_validateUTF8At hv) = 2 := by
  have hp : parseFirstByte d[j] = .oneMore := by simp [parseFirstByte, h1, h2]
  have hv : d.validateUTF8At j = true := by
    unfold ByteArray.validateUTF8At; simp only [hj, ↓reduceDIte]
    split <;> rename_i heq <;> rw [hp] at heq <;> first | (simp only [hj1, ↓reduceDIte, hv2]) | cases heq
  exact ⟨hv, by simp [UInt8.utf8ByteSize, h1, h2]⟩

theorem vat_three (h1 : ¬ d[j] &&& 0x80 = 0) (h2 : ¬ d[j] &&& 0xe0 = 0xc0)
    (h3 : d[j] &&& 0xf0 = 0xe0) (hj2 : j + 2 < d.size)
    (hv3 : verify₃ d[j] d[j + 1] d[j + 2] = true) :
    ∃ hv : d.validateUTF8At j = true,
      (d[j]'(ByteArray.lt_size_of_validateUTF8At hv)).utf8ByteSize
        (ByteArray.isUTF8FirstByte_of_validateUTF8At hv) = 3 := by
  have hp : parseFirstByte d[j] = .twoMore := by simp [parseFirstByte, h1, h2, h3]
  have hv : d.validateUTF8At j = true := by
    unfold ByteArray.validateUTF8At; simp only [hj, ↓reduceDIte]
    split <;> rename_i heq <;> rw [hp] at heq <;> first | (simp only [hj2, ↓reduceDIte, hv3]) | cases heq
  exact ⟨hv, by simp [UInt8.utf8ByteSize, h1, h2, h3]⟩

theorem vat_four (h1 : ¬ d[j] &&& 0x80 = 0) (h2 : ¬ d[j] &&& 0xe0 = 0xc0)
    (h3 : ¬ d[j] &&& 0xf0 = 0xe0) (h4 : d[j] &&& 0xf8 = 0xf0) (hj3 : j + 3 < d.size)
    (hv4 : verify₄ d[j] d[j + 1] d[j + 2] d[j + 3] = true) :
    ∃ hv : d.validateUTF8At j = true,
      (d[j]'(ByteArray.lt_size_of_validateUTF8At hv)).utf8ByteSize
        (ByteArray.isUTF8FirstByte_of_validateUTF8At hv) = 4 := by
  have hp : parseFirstByte d[j] = .threeMore := by simp [parseFirstByte, h1, h2, h3, h4]
  have hv : d.validateUTF8At j = true := by
    unfold ByteArray.validateUTF8At; simp only [hj, ↓reduceDIte]
    split <;> rename_i heq <;> rw [hp] at heq <;> first | (simp only [hj3, ↓reduceDIte, hv4]) | cases heq
  exact ⟨hv, by simp [UInt8.utf8ByteSize, h1, h2, h3]⟩

end VAt

section VAtF
variable {d : ByteArray} {j : Nat} (hj : j < d.size)
include hj

theorem vat_none (h1 : ¬ d[j] &&& 0x80 = 0) (h2 : ¬ d[j] &&& 0xe0 = 0xc0)
    (h3 : ¬ d[j] &&& 0xf0 = 0xe0) (h4 : ¬ d[j] &&& 0xf8 = 0xf0) : d.validateUTF8At j = false := by
  have hp : parseFirstByte d[j] = .invalid := by simp [parseFirstByte, h1, h2, h3, h4]
  unfold ByteArray.validateUTF8At; simp only [hj, ↓reduceDIte]
  split <;> rename_i heq <;> rw [hp] at heq <;> cases heq

theorem vat_two_false (h1 : ¬ d[j] &&& 0x80 = 0) (h2 : d[j] &&& 0xe0 = 0xc0)
    (hf : ∀ hj1 : j + 1 < d.size, verify₂ d[j] d[j + 1] = false) : d.validateUTF8At j = false := by
  have hp : parseFirstByte d[j] = .oneMore := by simp [parseFirstByte, h1, h2]
  unfold ByteArray.validateUTF8At; simp only [hj, ↓reduceDIte]
  split <;> rename_i heq <;> rw [hp] at heq <;> first | (cases heq; done) | (split <;> first | rfl | exact hf _)

theorem vat_three_false (h1 : ¬ d[j] &&& 0x80 = 0) (h2 : ¬ d[j] &&& 0xe0 = 0xc0)
    (h3 : d[j] &&& 0xf0 = 0xe0)
    (hf : ∀ hj2 : j + 2 < d.size, verify₃ d[j] d[j + 1] d[j + 2] = false) :
    d.validateUTF8At j = false := by
  have hp : parseFirstByte d[j] = .twoMore := by simp [parseFirstByte, h1, h2, h3]
  unfold ByteArray.validateUTF8At; simp only [hj, ↓reduceDIte]
  split <;> rename_i heq <;> rw [hp] at heq <;> first | (cases heq; done) | (split <;> first | rfl | exact hf _)

theorem vat_four_false (h1 : ¬ d[j] &&& 0x80 = 0) (h2 : ¬ d[j] &&& 0xe0 = 0xc0)
    (h3 : ¬ d[j] &&& 0xf0 = 0xe0) (h4 : d[j] &&& 0xf8 = 0xf0)
    (hf : ∀ hj3 : j + 3 < d.size, verify₄ d[j] d[j + 1] d[j + 2] d[j + 3] = false) :
    d.validateUTF8At j = false := by
  have hp : parseFirstByte d[j] = .threeMore := by simp [parseFirstByte, h1, h2, h3, h4]
  unfold ByteArray.validateUTF8At; simp only [hj, ↓reduceDIte]
  split <;> rename_i heq <;> rw [hp] at heq <;> first | (cases heq; done) | (split <;> first | rfl | exact hf _)

end VAtF

theorem ex_get {b : Slice Std.U8} {o q j k : Nat} (h : o ≤ q) (hq : q ≤ b.length)
    (hj : j < (ex b o q).size) (hk : o + j = k) (hk' : k < b.val.length) :
    (ex b o q)[j] = toU8 b.val[k] := by
  rw [ex_size h hq] at hj
  rw [ex_getElem h hq hj]; congr 2

theorem mask_eq {w m c i : Std.U8} (h : i = c) (hp : i.val = (w &&& m).val) :
    toU8 w &&& toU8 m = toU8 c := by
  rw [← toU8_and', toU8_iff, ← h]; exact (UScalar.eq_of_val_eq hp).symm

theorem mask_ne {w m c i : Std.U8} (h : ¬ i = c) (hp : i.val = (w &&& m).val) :
    ¬ toU8 w &&& toU8 m = toU8 c := by
  rw [← toU8_and', toU8_iff]; intro e; exact h (by rw [← e]; exact UScalar.eq_of_val_eq hp)

theorem utf8_at_spec (b : Slice Std.U8) (o q i : Std.Usize) (hoi : o.val ≤ i.val)
    (hiq : i.val < q.val) (hq : q.val ≤ b.length) :
    utf8.utf8_at b q i ⦃ k => k.val ≠ 0 → k.val ≤ q.val - i.val ∧
      ∃ h : (ex b o.val q.val).validateUTF8At (i.val - o.val) = true,
        k.val = ((ex b o.val q.val)[i.val - o.val]'(ByteArray.lt_size_of_validateUTF8At h)).utf8ByteSize
          (ByteArray.isUTF8FirstByte_of_validateUTF8At h) ⦄ := by
  have hsz := ex_size (b := b) (by omega : o.val ≤ q.val) hq
  have hj : i.val - o.val < (ex b o.val q.val).size := by omega
  have hw := ex_getElem (b := b) (by omega : o.val ≤ q.val) hq (show i.val - o.val < q.val - o.val by omega)
  unfold utf8.utf8_at
  simp only [verify2_eq, verify3_eq, verify4_eq]
  have hbl : b.length = b.val.length := rfl
  step*
  all_goals intro _
  all_goals have hW : (ex b o.val q.val)[i.val - o.val] = toU8 w :=
    (by rw [w_post]; exact ex_get (by omega) hq hj (by omega) (by omega))
  · obtain ⟨hv, hs⟩ := vat_one hj (d := ex b o.val q.val)
      (by rw [hW]; exact mask_eq ‹_› i1_post)
    exact ⟨by scalar_tac, hv, by rw [hs]; rfl⟩
  · have hj1 : i.val - o.val + 1 < (ex b o.val q.val).size := by scalar_tac
    have hW1 : (ex b o.val q.val)[i.val - o.val + 1] = toU8 i5 := by
      rw [i5_post]; exact ex_get (by omega) hq hj1 (by scalar_tac) (by scalar_tac)
    obtain ⟨hv, hs⟩ := vat_two hj (d := ex b o.val q.val)
      (by rw [hW]; exact mask_ne ‹_› i1_post) (by rw [hW]; exact mask_eq ‹_› i2_post) hj1
      (by rwa [hW, hW1])
    exact ⟨by scalar_tac, hv, by rw [hs]; rfl⟩
  · have hj1 : i.val - o.val + 1 < (ex b o.val q.val).size := by scalar_tac
    have hj2 : i.val - o.val + 2 < (ex b o.val q.val).size := by scalar_tac
    have hW1 : (ex b o.val q.val)[i.val - o.val + 1] = toU8 i6 := by
      rw [i6_post]; exact ex_get (by omega) hq hj1 (by scalar_tac) (by scalar_tac)
    have hW2 : (ex b o.val q.val)[i.val - o.val + 2] = toU8 i8 := by
      rw [i8_post]; exact ex_get (by omega) hq hj2 (by scalar_tac) (by scalar_tac)
    obtain ⟨hv, hs⟩ := vat_three hj (d := ex b o.val q.val)
      (by rw [hW]; exact mask_ne ‹_› i1_post) (by rw [hW]; exact mask_ne ‹_› i2_post)
      (by rw [hW]; exact mask_eq ‹_› i3_post) hj2
      (by rwa [hW, hW1, hW2])
    exact ⟨by scalar_tac, hv, by rw [hs]; rfl⟩
  · have hj1 : i.val - o.val + 1 < (ex b o.val q.val).size := by scalar_tac
    have hj2 : i.val - o.val + 2 < (ex b o.val q.val).size := by scalar_tac
    have hj3 : i.val - o.val + 3 < (ex b o.val q.val).size := by scalar_tac
    have hW1 : (ex b o.val q.val)[i.val - o.val + 1] = toU8 i7 := by
      rw [i7_post]; exact ex_get (by omega) hq hj1 (by scalar_tac) (by scalar_tac)
    have hW2 : (ex b o.val q.val)[i.val - o.val + 2] = toU8 i9 := by
      rw [i9_post]; exact ex_get (by omega) hq hj2 (by scalar_tac) (by scalar_tac)
    have hW3 : (ex b o.val q.val)[i.val - o.val + 3] = toU8 i11 := by
      rw [i11_post]; exact ex_get (by omega) hq hj3 (by scalar_tac) (by scalar_tac)
    obtain ⟨hv, hs⟩ := vat_four hj (d := ex b o.val q.val)
      (by rw [hW]; exact mask_ne ‹_› i1_post) (by rw [hW]; exact mask_ne ‹_› i2_post)
      (by rw [hW]; exact mask_ne ‹_› i3_post) (by rw [hW]; exact mask_eq ‹_› i4_post) hj3
      (by rwa [hW, hW1, hW2, hW3])
    exact ⟨by scalar_tac, hv, by rw [hs]; rfl⟩

theorem utf8_at_zero (b : Slice Std.U8) (o q i : Std.Usize) (hoi : o.val ≤ i.val)
    (hiq : i.val < q.val) (hq : q.val ≤ b.length) :
    utf8.utf8_at b q i ⦃ k => k.val = 0 →
      (ex b o.val q.val).validateUTF8At (i.val - o.val) = false ⦄ := by
  have hsz := ex_size (b := b) (by omega : o.val ≤ q.val) hq
  have hj : i.val - o.val < (ex b o.val q.val).size := by omega
  unfold utf8.utf8_at
  simp only [verify2_eq, verify3_eq, verify4_eq]
  have hbl : b.length = b.val.length := rfl
  step*
  all_goals intro _
  all_goals have hW : (ex b o.val q.val)[i.val - o.val] = toU8 w :=
    (by rw [w_post]; exact ex_get (by omega) hq hj (by omega) (by omega))
  · have hj1 : i.val - o.val + 1 < (ex b o.val q.val).size := by scalar_tac
    have hW1 : (ex b o.val q.val)[i.val - o.val + 1] = toU8 i5 := by
      rw [i5_post]; exact ex_get (by omega) hq hj1 (by scalar_tac) (by scalar_tac)
    exact vat_two_false hj (by rw [hW]; exact mask_ne (hp := i1_post) ‹_›)
      (by rw [hW]; exact mask_eq (hp := i2_post) ‹_›)
      (fun _ => by rw [hW, hW1]; simpa using ‹¬ verify₂ _ _ = true›)
  · exact vat_two_false hj (by rw [hW]; exact mask_ne (hp := i1_post) ‹_›)
      (by rw [hW]; exact mask_eq (hp := i2_post) ‹_›) (fun _ => by exfalso; scalar_tac)
  · have hj1 : i.val - o.val + 1 < (ex b o.val q.val).size := by scalar_tac
    have hj2 : i.val - o.val + 2 < (ex b o.val q.val).size := by scalar_tac
    have hW1 : (ex b o.val q.val)[i.val - o.val + 1] = toU8 i6 := by
      rw [i6_post]; exact ex_get (by omega) hq hj1 (by scalar_tac) (by scalar_tac)
    have hW2 : (ex b o.val q.val)[i.val - o.val + 2] = toU8 i8 := by
      rw [i8_post]; exact ex_get (by omega) hq hj2 (by scalar_tac) (by scalar_tac)
    exact vat_three_false hj (by rw [hW]; exact mask_ne (hp := i1_post) ‹_›)
      (by rw [hW]; exact mask_ne (hp := i2_post) ‹_›) (by rw [hW]; exact mask_eq (hp := i3_post) ‹_›)
      (fun _ => by rw [hW, hW1, hW2]; simpa using ‹¬ verify₃ _ _ _ = true›)
  · exact vat_three_false hj (by rw [hW]; exact mask_ne (hp := i1_post) ‹_›)
      (by rw [hW]; exact mask_ne (hp := i2_post) ‹_›) (by rw [hW]; exact mask_eq (hp := i3_post) ‹_›)
      (fun _ => by exfalso; scalar_tac)
  · have hj1 : i.val - o.val + 1 < (ex b o.val q.val).size := by scalar_tac
    have hj2 : i.val - o.val + 2 < (ex b o.val q.val).size := by scalar_tac
    have hj3 : i.val - o.val + 3 < (ex b o.val q.val).size := by scalar_tac
    have hW1 : (ex b o.val q.val)[i.val - o.val + 1] = toU8 i7 := by
      rw [i7_post]; exact ex_get (by omega) hq hj1 (by scalar_tac) (by scalar_tac)
    have hW2 : (ex b o.val q.val)[i.val - o.val + 2] = toU8 i9 := by
      rw [i9_post]; exact ex_get (by omega) hq hj2 (by scalar_tac) (by scalar_tac)
    have hW3 : (ex b o.val q.val)[i.val - o.val + 3] = toU8 i11 := by
      rw [i11_post]; exact ex_get (by omega) hq hj3 (by scalar_tac) (by scalar_tac)
    exact vat_four_false hj (by rw [hW]; exact mask_ne (hp := i1_post) ‹_›)
      (by rw [hW]; exact mask_ne (hp := i2_post) ‹_›) (by rw [hW]; exact mask_ne (hp := i3_post) ‹_›)
      (by rw [hW]; exact mask_eq (hp := i4_post) ‹_›)
      (fun _ => by rw [hW, hW1, hW2, hW3]; simpa using ‹¬ verify₄ _ _ _ _ = true›)
  · exact vat_four_false hj (by rw [hW]; exact mask_ne (hp := i1_post) ‹_›)
      (by rw [hW]; exact mask_ne (hp := i2_post) ‹_›) (by rw [hW]; exact mask_ne (hp := i3_post) ‹_›)
      (by rw [hW]; exact mask_eq (hp := i4_post) ‹_›) (fun _ => by exfalso; scalar_tac)
  · exact vat_none hj (by rw [hW]; exact mask_ne (hp := i1_post) ‹_›)
      (by rw [hW]; exact mask_ne (hp := i2_post) ‹_›) (by rw [hW]; exact mask_ne (hp := i3_post) ‹_›)
      (by rw [hW]; exact mask_ne (hp := i4_post) ‹_›)

theorem go_step_eq {d : ByteArray} {j k : Nat} (hj : j < d.size) (hv : d.validateUTF8At j = true)
    (hk : k = (d[j]'hj).utf8ByteSize (ByteArray.isUTF8FirstByte_of_validateUTF8At hv))
    (hjk : j + k ≤ d.size) (hj' : j ≤ d.size) :
    ByteArray.validateUTF8.go d j hj' = ByteArray.validateUTF8.go d (j + k) hjk := by
  rw [ByteArray.validateUTF8.go]
  simp only [hj, ↓reduceDIte]
  split
  · rename_i heq; rw [hv] at heq; cases heq
  · subst hk; rfl

theorem go_bad {d : ByteArray} {j : Nat} (hj : j < d.size) (hv : d.validateUTF8At j = false)
    (hj' : j ≤ d.size) : ByteArray.validateUTF8.go d j hj' = false := by
  rw [ByteArray.validateUTF8.go]
  simp only [hj, ↓reduceDIte]
  split
  · rfl
  · rename_i heq; rw [hv] at heq; cases heq

theorem go_end {d : ByteArray} {j : Nat} (hj : ¬ j < d.size) (hj' : j ≤ d.size) :
    ByteArray.validateUTF8.go d j hj' = true := by
  rw [ByteArray.validateUTF8.go]; simp only [hj, ↓reduceDIte]

/-- `validateUTF8.go` skips a run of ASCII bytes. -/
theorem go_ascii {d : ByteArray} : ∀ (n j : Nat) (hjn : j + n ≤ d.size),
    (∀ k (hk : k < d.size), j ≤ k → k < j + n → d[k] < 128) →
    ∀ h, ByteArray.validateUTF8.go d j h = ByteArray.validateUTF8.go d (j + n) hjn
  | 0, j, _, _, h => rfl
  | n + 1, j, hjn, hb, h => by
    have hj : j < d.size := by omega
    have h80 : d[j] &&& 0x80 = 0 := by
      have := hb j hj (le_refl _) (by omega)
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_and]; simp only [UInt8.reduceToNat]
      have hl : (d[j]).toNat < 2 ^ 7 := this
      show (d[j]).toNat &&& 2 ^ 7 = 0
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hi : i = 7
      · subst hi; simp [Nat.testBit_lt_two_pow hl]
      · simp [Ne.symm hi]
    obtain ⟨hv, hs⟩ := vat_one hj h80
    rw [go_step_eq hj hv hs.symm (by omega) h]
    have := go_ascii n (j + 1) (by omega) (fun k hk h1 h2 => hb k hk (by omega) (by omega)) (by omega)
    rw [this]
    simp only [Nat.add_right_comm, Nat.add_assoc]

theorem utf8_ok_loop0_spec (b : Slice Std.U8) (q : Std.Usize) (hq : q.val ≤ b.length) :
    ∀ (i : Std.Usize), i.val ≤ q.val → utf8.utf8_ok_loop0 b q i ⦃ r =>
      i.val ≤ r.val ∧ r.val ≤ q.val ∧
      ∀ j (hj : j < b.val.length), i.val ≤ j → j < r.val → (b.val[j]).val < 128 ⦄ := by
  intro i hiq
  unfold utf8.utf8_ok_loop0
  split
  · step as ⟨x, hx⟩
    split
    · step as ⟨i2, hi2⟩
      apply WP.spec_mono (utf8_ok_loop0_spec b q hq i2 (by scalar_tac))
      rintro r ⟨h1, h2, h3⟩
      refine ⟨by scalar_tac, h2, fun j hj hij hjr => ?_⟩
      by_cases e : j = i.val
      · subst e; rw [← hx]; scalar_tac
      · exact h3 j hj (by scalar_tac) hjr
    · simp only [WP.spec_ok]
      exact ⟨le_refl _, hiq, fun j _ h1 h2 => absurd h2 (by omega)⟩
  · simp only [WP.spec_ok]
    exact ⟨le_refl _, hiq, fun j _ h1 h2 => absurd h2 (by omega)⟩
termination_by i => q.val - i.val
decreasing_by scalar_tac

theorem utf8_ok_loop1_eq (b : Slice Std.U8) (o q : Std.Usize) (hoq : o.val ≤ q.val)
    (hq : q.val ≤ b.length) :
    ∀ (i : Std.Usize) (ok1 : Bool), o.val ≤ i.val → i.val ≤ q.val →
      utf8.utf8_ok_loop1 b q i ok1 ⦃ r => ∀ h,
        r = (ok1 && ByteArray.validateUTF8.go (ex b o.val q.val) (i.val - o.val) h) ⦄ := by
  intro i ok1 hoi hiq
  have hsz := ex_size (b := b) hoq hq
  unfold utf8.utf8_ok_loop1
  split
  · apply WP.spec_bind (WP.spec_and (utf8_at_spec b o q i hoi (by scalar_tac) hq)
      (utf8_at_zero b o q i hoi (by scalar_tac) hq))
    rintro k ⟨hk, hk0⟩
    have hj : i.val - o.val < (ex b o.val q.val).size := by scalar_tac
    split
    · apply WP.spec_mono (utf8_ok_loop1_eq b o q hoq hq q false hoq (le_refl _))
      intro r hr h
      rw [hr (by omega), go_bad hj (hk0 (by scalar_tac)) h]; simp
    · obtain ⟨hkq, hv, hkv⟩ := hk (by scalar_tac)
      have hle : i.val - o.val + k.val ≤ (ex b o.val q.val).size := by omega
      step as ⟨i1, i1_post⟩
      apply WP.spec_mono (utf8_ok_loop1_eq b o q hoq hq i1 ok1 (by scalar_tac) (by scalar_tac))
      intro r hr h
      have e : i1.val - o.val = i.val - o.val + k.val := by scalar_tac
      have h2 := hr (by omega)
      simp only [e] at h2
      rw [h2, go_step_eq hj hv hkv hle h]
  · simp only [WP.spec_ok]
    intro h
    rw [go_end (by scalar_tac) h]; simp
termination_by i => q.val - i.val
decreasing_by all_goals scalar_tac

/-- `utf8_ok` returns `validateUTF8` of `b[o..q]`. -/
theorem utf8_ok_eq (b : Slice Std.U8) (q o : Std.Usize) (hoq : o.val ≤ q.val)
    (hq : q.val ≤ b.length) :
    utf8.utf8_ok b q o ⦃ r => r = (ex b o.val q.val).validateUTF8 ⦄ := by
  unfold utf8.utf8_ok
  apply WP.spec_bind (utf8_ok_loop0_spec b q hq o hoq)
  rintro i ⟨hoi, hiq, hasc⟩
  apply WP.spec_mono (utf8_ok_loop1_eq b o q hoq hq i true hoi hiq)
  intro r hr
  have hsz := ex_size (b := b) hoq hq
  rw [hr (by omega), Bool.true_and, ByteArray.validateUTF8]
  have := go_ascii (d := ex b o.val q.val) (i.val - o.val) 0 (by omega) (fun k hk h1 h2 => by
      rw [ex_get hoq hq hk (show o.val + k = o.val + k from rfl) (by scalar_tac)]
      exact hasc (o.val + k) (by scalar_tac) (by omega) (by omega)) (by simp)
  simp only [Nat.zero_add] at this
  exact this.symm

end Utf8

open Utf8 in
/-- `decode::utf8_ok` is `utf8_ok` on the slice of the vector. -/
theorem decode_utf8_ok_eq (s : alloc.vec.Vec Std.U8) (o n : Std.Usize)
    (h : o.val + n.val ≤ s.length) :
    decode.utf8_ok s o n ⦃ r => r = ((toBytes s).extract o.val (o.val + n.val)).validateUTF8 ⦄ := by
  unfold decode.utf8_ok
  step as ⟨sl, hsl⟩
  step as ⟨e, he⟩
  have hl : sl.length = s.length := by simp [Slice.length, alloc.vec.Vec.length, hsl]
  apply WP.spec_mono (utf8_ok_eq sl e o (by scalar_tac) (by scalar_tac))
  intro r hr
  rw [hr, ex, he]
  congr 2
  simp [sBytes, toBytes, hsl]

@[step]
theorem utf8_ok_spec (s : alloc.vec.Vec Std.U8) (o n : Std.Usize)
    (h : o.val + n.val ≤ s.length) : decode.utf8_ok s o n ⦃ _ => True ⦄ :=
  WP.spec_mono (decode_utf8_ok_eq s o n h) (fun _ _ => trivial)

/-- `decode::utf8_ok` accepts the bytes of a `String`. -/
theorem utf8_ok_enc (v : alloc.vec.Vec Std.U8) (o n : Std.Usize) (str : String)
    (h : ((v.val.drop o.val).take n.val).map toU8 = utf8 str) (hl : o.val + n.val ≤ v.length) :
    decode.utf8_ok v o n ⦃ r => r = true ⦄ := by
  apply WP.spec_mono (decode_utf8_ok_eq v o n hl)
  intro r hr
  have e : (toBytes v).extract o.val (o.val + n.val) = str.toUTF8 := by
    have h2 : ((toBytes v).extract o.val (o.val + n.val)).data.toList = str.toUTF8.data.toList := by
      rw [← utf8.eq_def, ← h]
      simp [toBytes, ByteArray.data_extract, List.map_drop, List.map_take]
    cases h3 : (toBytes v).extract o.val (o.val + n.val); cases h4 : str.toUTF8
    rw [h3, h4] at h2; simp only at h2; congr; exact Array.ext' h2
  rw [hr, e, ByteArray.validateUTF8_eq_true_iff]
  exact str.isValidUTF8

end KernelProofs
