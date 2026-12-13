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
  CedarxSpec.Thm.VM.ByteLemmas — read-preservation lemmas for the
  writers in `Bytes.lean`. Pushing a byte or appending bytes only adds data at
  index ≥ old size, so any read at an offset strictly below the old size is
  unchanged. Every multi-byte reader (`readU32`, `readU64`) is an OR of
  single-byte `get!` reads, so once each underlying `get!` is rewritten the OR
  expression is syntactically identical.

  The second part is read-after-write at the old end of the buffer:
  `readU32_pushU32_at`/`readU64_pushU64_at` read back the word just pushed. The
  little-endian reassembly identities (`le_roundtrip_UInt32/64`) are proved
  bit by bit on `BitVec.getLsbD` rather than by bit-blasting with native
  evaluation, so they depend only on `propext`, `Classical.choice` and
  `Quot.sound`. The size lemmas `size_pushU8/U32/U64/Bytes` are here too.
-/
module

public import CedarxSpec.Exec.Bytes
import all CedarxSpec.Exec.Bytes

namespace Cedarx.Packed

/-! ### Single-byte building blocks -/

/-- `ByteArray.get!` agrees with the `[·]!` getElem notation. -/
private theorem get!_eq_getElem! (b : ByteArray) (i : Nat) : b.get! i = b[i]! := by
  by_cases h : i < b.size
  · rw [getElem!_pos b i h]
    simp only [ByteArray.get!]
    rw [getElem!_pos b.data i h]
    rfl
  · rw [getElem!_neg b i h]
    simp only [ByteArray.get!]
    rw [getElem!_neg b.data i h]

/-- Reading below the old size is unchanged after a `push`. -/
public theorem getElem!_push_lt (b : ByteArray) (v : UInt8) (i : Nat) (h : i < b.size) :
    (b.push v).get! i = b.get! i := by
  rw [get!_eq_getElem!, get!_eq_getElem!]
  exact ByteArray.getElem!_push_lt b v i h

/-- Reading below the size of the left operand is unchanged after `++`. -/
public theorem getElem!_append_lt (a c : ByteArray) (i : Nat) (h : i < a.size) :
    (a ++ c).get! i = a.get! i := by
  rw [get!_eq_getElem!, get!_eq_getElem!]
  have hi' : i < (a ++ c).size := by rw [ByteArray.size_append]; omega
  rw [getElem!_pos (a ++ c) i hi', getElem!_pos a i h]
  exact ByteArray.getElem_append_left h

/-! ### `readU8` (definitionally `get!`) -/

public theorem readU8_push_lt (b : ByteArray) (v : UInt8) (i : Nat) (h : i < b.size) :
    readU8 (pushU8 b v) i = readU8 b i := by
  simp only [readU8, pushU8]
  exact getElem!_push_lt b v i h

/-! ### `readU32` -/

/-- A single `pushU8` adds one byte; a `readU32` wholly inside the old size is
    unchanged. Reads land at `off .. off+3`, all `< b.size` since
    `off + 4 ≤ b.size`. -/
public theorem readU32_push_lt (b : ByteArray) (v : UInt8) (off : Nat) (h : off + 4 ≤ b.size) :
    readU32 (pushU8 b v) off = readU32 b off := by
  simp only [readU32, pushU8]
  rw [getElem!_push_lt b v off (by omega),
      getElem!_push_lt b v (off + 1) (by omega),
      getElem!_push_lt b v (off + 2) (by omega),
      getElem!_push_lt b v (off + 3) (by omega)]

public theorem readU32_append_lt (a c : ByteArray) (off : Nat) (h : off + 4 ≤ a.size) :
    readU32 (a ++ c) off = readU32 a off := by
  simp only [readU32]
  rw [getElem!_append_lt a c off (by omega),
      getElem!_append_lt a c (off + 1) (by omega),
      getElem!_append_lt a c (off + 2) (by omega),
      getElem!_append_lt a c (off + 3) (by omega)]

/-! ### `readU64` -/

public theorem readU64_push_lt (b : ByteArray) (v : UInt8) (off : Nat) (h : off + 8 ≤ b.size) :
    readU64 (pushU8 b v) off = readU64 b off := by
  simp only [readU64, pushU8]
  rw [getElem!_push_lt b v off (by omega),
      getElem!_push_lt b v (off + 1) (by omega),
      getElem!_push_lt b v (off + 2) (by omega),
      getElem!_push_lt b v (off + 3) (by omega),
      getElem!_push_lt b v (off + 4) (by omega),
      getElem!_push_lt b v (off + 5) (by omega),
      getElem!_push_lt b v (off + 6) (by omega),
      getElem!_push_lt b v (off + 7) (by omega)]

public theorem readU64_append_lt (a c : ByteArray) (off : Nat) (h : off + 8 ≤ a.size) :
    readU64 (a ++ c) off = readU64 a off := by
  simp only [readU64]
  rw [getElem!_append_lt a c off (by omega),
      getElem!_append_lt a c (off + 1) (by omega),
      getElem!_append_lt a c (off + 2) (by omega),
      getElem!_append_lt a c (off + 3) (by omega),
      getElem!_append_lt a c (off + 4) (by omega),
      getElem!_append_lt a c (off + 5) (by omega),
      getElem!_append_lt a c (off + 6) (by omega),
      getElem!_append_lt a c (off + 7) (by omega)]

/-! ### Chained writers

    `pushU32`/`pushU64` are several chained `push`es. Each `push` only grows the
    size, so an offset range inside the original size stays inside every
    intermediate buffer. Composing the single-byte `getElem!_push_lt` over each
    intermediate buffer keeps every read unchanged. -/

/-- Size only grows under `push`. -/
private theorem le_size_push (b : ByteArray) (v : UInt8) : b.size ≤ (b.push v).size := by
  rw [ByteArray.size_push]; omega

public theorem readU8_pushU32_lt (b : ByteArray) (w : UInt32) (i : Nat) (h : i < b.size) :
    readU8 (pushU32 b w) i = readU8 b i := by
  simp only [readU8, pushU32]
  -- pushU32 b w = ((((b.push _).push _).push _).push _); apply push_lt at each layer.
  rw [getElem!_push_lt _ _ i (by
        have := le_size_push b w.toUInt8
        have := le_size_push (b.push w.toUInt8) (w >>> 8).toUInt8
        have := le_size_push ((b.push w.toUInt8).push (w >>> 8).toUInt8) (w >>> 16).toUInt8
        omega),
      getElem!_push_lt _ _ i (by
        have := le_size_push b w.toUInt8
        have := le_size_push (b.push w.toUInt8) (w >>> 8).toUInt8
        omega),
      getElem!_push_lt _ _ i (by
        have := le_size_push b w.toUInt8
        omega),
      getElem!_push_lt _ _ i h]

public theorem readU8_pushU64_lt (b : ByteArray) (w : UInt64) (i : Nat) (h : i < b.size) :
    readU8 (pushU64 b w) i = readU8 b i := by
  simp only [readU8, pushU64]
  rw [getElem!_push_lt _ _ i (by
        have h0 := le_size_push b w.toUInt8
        have h1 := le_size_push (b.push w.toUInt8) (w >>> 8).toUInt8
        have h2 := le_size_push ((b.push w.toUInt8).push (w >>> 8).toUInt8) (w >>> 16).toUInt8
        have h3 := le_size_push (((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8) (w >>> 24).toUInt8
        have h4 := le_size_push ((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8) (w >>> 32).toUInt8
        have h5 := le_size_push (((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8).push (w >>> 32).toUInt8) (w >>> 40).toUInt8
        have h6 := le_size_push ((((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8) (w >>> 48).toUInt8
        omega),
      getElem!_push_lt _ _ i (by
        have h0 := le_size_push b w.toUInt8
        have h1 := le_size_push (b.push w.toUInt8) (w >>> 8).toUInt8
        have h2 := le_size_push ((b.push w.toUInt8).push (w >>> 8).toUInt8) (w >>> 16).toUInt8
        have h3 := le_size_push (((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8) (w >>> 24).toUInt8
        have h4 := le_size_push ((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8) (w >>> 32).toUInt8
        have h5 := le_size_push (((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8).push (w >>> 32).toUInt8) (w >>> 40).toUInt8
        omega),
      getElem!_push_lt _ _ i (by
        have h0 := le_size_push b w.toUInt8
        have h1 := le_size_push (b.push w.toUInt8) (w >>> 8).toUInt8
        have h2 := le_size_push ((b.push w.toUInt8).push (w >>> 8).toUInt8) (w >>> 16).toUInt8
        have h3 := le_size_push (((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8) (w >>> 24).toUInt8
        have h4 := le_size_push ((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8) (w >>> 32).toUInt8
        omega),
      getElem!_push_lt _ _ i (by
        have h0 := le_size_push b w.toUInt8
        have h1 := le_size_push (b.push w.toUInt8) (w >>> 8).toUInt8
        have h2 := le_size_push ((b.push w.toUInt8).push (w >>> 8).toUInt8) (w >>> 16).toUInt8
        have h3 := le_size_push (((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8) (w >>> 24).toUInt8
        omega),
      getElem!_push_lt _ _ i (by
        have h0 := le_size_push b w.toUInt8
        have h1 := le_size_push (b.push w.toUInt8) (w >>> 8).toUInt8
        have h2 := le_size_push ((b.push w.toUInt8).push (w >>> 8).toUInt8) (w >>> 16).toUInt8
        omega),
      getElem!_push_lt _ _ i (by
        have h0 := le_size_push b w.toUInt8
        have h1 := le_size_push (b.push w.toUInt8) (w >>> 8).toUInt8
        omega),
      getElem!_push_lt _ _ i (by
        have h0 := le_size_push b w.toUInt8
        omega),
      getElem!_push_lt _ _ i h]

public theorem readU8_pushBytes_lt (a c : ByteArray) (i : Nat) (h : i < a.size) :
    readU8 (pushBytes a c) i = readU8 a i := by
  simp only [readU8, pushBytes]
  exact getElem!_append_lt a c i h

/-- `readU32` is invariant under `pushU32` (four chained pushes). Each read at
    `off .. off+3` is below the original size, which every intermediate buffer
    preserves. -/
public theorem readU32_pushU32_lt (b : ByteArray) (w : UInt32) (off : Nat) (h : off + 4 ≤ b.size) :
    readU32 (pushU32 b w) off = readU32 b off := by
  simp only [readU32]
  rw [readU8_pushU32_bytes b w off (by omega),
      readU8_pushU32_bytes b w (off + 1) (by omega),
      readU8_pushU32_bytes b w (off + 2) (by omega),
      readU8_pushU32_bytes b w (off + 3) (by omega)]
where
  /-- Local restatement of `readU8_pushU32_lt` on the raw `get!` form that
      `simp only [readU32]` leaves behind. -/
  readU8_pushU32_bytes (b : ByteArray) (w : UInt32) (i : Nat) (hi : i < b.size) :
      (pushU32 b w).get! i = b.get! i := by
    have := readU8_pushU32_lt b w i hi
    simpa only [readU8] using this

public theorem readU32_pushBytes_lt (a c : ByteArray) (off : Nat) (h : off + 4 ≤ a.size) :
    readU32 (pushBytes a c) off = readU32 a off := by
  simp only [pushBytes]
  exact readU32_append_lt a c off h

public theorem readU64_pushU64_lt (b : ByteArray) (w : UInt64) (off : Nat) (h : off + 8 ≤ b.size) :
    readU64 (pushU64 b w) off = readU64 b off := by
  simp only [readU64]
  rw [readU8_pushU64_bytes b w off (by omega),
      readU8_pushU64_bytes b w (off + 1) (by omega),
      readU8_pushU64_bytes b w (off + 2) (by omega),
      readU8_pushU64_bytes b w (off + 3) (by omega),
      readU8_pushU64_bytes b w (off + 4) (by omega),
      readU8_pushU64_bytes b w (off + 5) (by omega),
      readU8_pushU64_bytes b w (off + 6) (by omega),
      readU8_pushU64_bytes b w (off + 7) (by omega)]
where
  readU8_pushU64_bytes (b : ByteArray) (w : UInt64) (i : Nat) (hi : i < b.size) :
      (pushU64 b w).get! i = b.get! i := by
    have := readU8_pushU64_lt b w i hi
    simpa only [readU8] using this

public theorem readU64_pushBytes_lt (a c : ByteArray) (off : Nat) (h : off + 8 ≤ a.size) :
    readU64 (pushBytes a c) off = readU64 a off := by
  simp only [pushBytes]
  exact readU64_append_lt a c off h

/-! ### Read-after-write at the end of the buffer -/

/-- Reading the just-pushed byte back at the old size. -/
public theorem readU8_push_at (b : ByteArray) (v : UInt8) :
    readU8 (pushU8 b v) b.size = v := by
  simp only [readU8, pushU8]
  simp only [ByteArray.get!, ByteArray.push]
  simp [Array.getElem_push]

public theorem get!_push_at (b : ByteArray) (v : UInt8) {i : Nat} (h : i = b.size) :
    (b.push v).get! i = v := by
  subst h; simpa only [readU8, pushU8] using readU8_push_at b v

/-- Decide the `if i = b.size` conditions `get!_push_ite` leaves, all of the form
    `n + j = n + k` for numerals `j`, `k`. -/
macro "push_ofs" : tactic => `(tactic| (
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  simp only [Nat.add_left_cancel_iff, Nat.left_eq_add, Nat.add_eq_left, Nat.reduceEqDiff,
    ↓reduceIte, Nat.add_zero] at *))

/-- `push` read at any index: the new byte at the old size, the old byte elsewhere
    (both sides are `default` past the end). -/
public theorem get!_push_ite (b : ByteArray) (v : UInt8) (i : Nat) :
    (b.push v).get! i = if i = b.size then v else b.get! i := by
  by_cases h : i = b.size
  · simp only [h, ↓reduceIte]; exact get!_push_at _ _ rfl
  · simp only [h, ↓reduceIte]
    by_cases hl : i < b.size
    · exact getElem!_push_lt b v i hl
    · rw [get!_eq_getElem!, get!_eq_getElem!,
        getElem!_neg (b.push v) i (by simp only [ByteArray.size_push]; omega), getElem!_neg b i hl]

/-- Little-endian reassembly of the four bytes of a `UInt32`. Proved bitwise,
    (bit-blasting would add a native-evaluation axiom). -/
public theorem le_roundtrip_UInt32 (w : UInt32) :
    w.toUInt8.toUInt32 ||| ((w >>> 8).toUInt8.toUInt32 <<< 8) ||| ((w >>> 16).toUInt8.toUInt32 <<< 16) ||| ((w >>> 24).toUInt8.toUInt32 <<< 24) = w := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8,
    UInt32.toBitVec_shiftRight, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  by_cases h0 : i < 8
  · simp [hi, show i < 8 by omega, show i < 16 by omega, show i < 24 by omega]
  by_cases h1 : i < 16
  · simp [hi, show ¬ i < 8 by omega, show i < 16 by omega, show i < 24 by omega, show 8 + (i - 8) = i by omega, show i - 8 < 32 by omega, show i - 8 < 8 by omega]
  by_cases h2 : i < 24
  · simp [hi, show ¬ i < 8 by omega, show ¬ i < 16 by omega, show i < 24 by omega, show 8 + (i - 8) = i by omega, show i - 8 < 32 by omega, show ¬ i - 8 < 8 by omega, show 16 + (i - 16) = i by omega, show i - 16 < 32 by omega, show i - 16 < 8 by omega]
  · simp [hi, show ¬ i < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega, show 8 + (i - 8) = i by omega, show i - 8 < 32 by omega, show ¬ i - 8 < 8 by omega, show 16 + (i - 16) = i by omega, show i - 16 < 32 by omega, show ¬ i - 16 < 8 by omega, show 24 + (i - 24) = i by omega, show i - 24 < 32 by omega, show i - 24 < 8 by omega]

/-- Little-endian reassembly of the eight bytes of a `UInt64`. -/
public theorem le_roundtrip_UInt64 (w : UInt64) :
    w.toUInt8.toUInt64 ||| ((w >>> 8).toUInt8.toUInt64 <<< 8) ||| ((w >>> 16).toUInt8.toUInt64 <<< 16) ||| ((w >>> 24).toUInt8.toUInt64 <<< 24) ||| ((w >>> 32).toUInt8.toUInt64 <<< 32) ||| ((w >>> 40).toUInt8.toUInt64 <<< 40) ||| ((w >>> 48).toUInt8.toUInt64 <<< 48) ||| ((w >>> 56).toUInt8.toUInt64 <<< 56) = w := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8,
    UInt64.toBitVec_shiftRight, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  by_cases h0 : i < 8
  · simp [hi, show i < 8 by omega, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  by_cases h1 : i < 16
  · simp [hi, show ¬ i < 8 by omega, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega, show 8 + (i - 8) = i by omega, show i - 8 < 64 by omega, show i - 8 < 8 by omega]
  by_cases h2 : i < 24
  · simp [hi, show ¬ i < 8 by omega, show ¬ i < 16 by omega, show i < 24 by omega, show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega, show 8 + (i - 8) = i by omega, show i - 8 < 64 by omega, show ¬ i - 8 < 8 by omega, show 16 + (i - 16) = i by omega, show i - 16 < 64 by omega, show i - 16 < 8 by omega]
  by_cases h3 : i < 32
  · simp [hi, show ¬ i < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega, show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega, show 8 + (i - 8) = i by omega, show i - 8 < 64 by omega, show ¬ i - 8 < 8 by omega, show 16 + (i - 16) = i by omega, show i - 16 < 64 by omega, show ¬ i - 16 < 8 by omega, show 24 + (i - 24) = i by omega, show i - 24 < 64 by omega, show i - 24 < 8 by omega]
  by_cases h4 : i < 40
  · simp [hi, show ¬ i < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega, show ¬ i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega, show 8 + (i - 8) = i by omega, show i - 8 < 64 by omega, show ¬ i - 8 < 8 by omega, show 16 + (i - 16) = i by omega, show i - 16 < 64 by omega, show ¬ i - 16 < 8 by omega, show 24 + (i - 24) = i by omega, show i - 24 < 64 by omega, show ¬ i - 24 < 8 by omega, show 32 + (i - 32) = i by omega, show i - 32 < 64 by omega, show i - 32 < 8 by omega]
  by_cases h5 : i < 48
  · simp [hi, show ¬ i < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega, show ¬ i < 32 by omega, show ¬ i < 40 by omega, show i < 48 by omega, show i < 56 by omega, show 8 + (i - 8) = i by omega, show i - 8 < 64 by omega, show ¬ i - 8 < 8 by omega, show 16 + (i - 16) = i by omega, show i - 16 < 64 by omega, show ¬ i - 16 < 8 by omega, show 24 + (i - 24) = i by omega, show i - 24 < 64 by omega, show ¬ i - 24 < 8 by omega, show 32 + (i - 32) = i by omega, show i - 32 < 64 by omega, show ¬ i - 32 < 8 by omega, show 40 + (i - 40) = i by omega, show i - 40 < 64 by omega, show i - 40 < 8 by omega]
  by_cases h6 : i < 56
  · simp [hi, show ¬ i < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega, show ¬ i < 32 by omega, show ¬ i < 40 by omega, show ¬ i < 48 by omega, show i < 56 by omega, show 8 + (i - 8) = i by omega, show i - 8 < 64 by omega, show ¬ i - 8 < 8 by omega, show 16 + (i - 16) = i by omega, show i - 16 < 64 by omega, show ¬ i - 16 < 8 by omega, show 24 + (i - 24) = i by omega, show i - 24 < 64 by omega, show ¬ i - 24 < 8 by omega, show 32 + (i - 32) = i by omega, show i - 32 < 64 by omega, show ¬ i - 32 < 8 by omega, show 40 + (i - 40) = i by omega, show i - 40 < 64 by omega, show ¬ i - 40 < 8 by omega, show 48 + (i - 48) = i by omega, show i - 48 < 64 by omega, show i - 48 < 8 by omega]
  · simp [hi, show ¬ i < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega, show ¬ i < 32 by omega, show ¬ i < 40 by omega, show ¬ i < 48 by omega, show ¬ i < 56 by omega, show 8 + (i - 8) = i by omega, show i - 8 < 64 by omega, show ¬ i - 8 < 8 by omega, show 16 + (i - 16) = i by omega, show i - 16 < 64 by omega, show ¬ i - 16 < 8 by omega, show 24 + (i - 24) = i by omega, show i - 24 < 64 by omega, show ¬ i - 24 < 8 by omega, show 32 + (i - 32) = i by omega, show i - 32 < 64 by omega, show ¬ i - 32 < 8 by omega, show 40 + (i - 40) = i by omega, show i - 40 < 64 by omega, show ¬ i - 40 < 8 by omega, show 48 + (i - 48) = i by omega, show i - 48 < 64 by omega, show ¬ i - 48 < 8 by omega, show 56 + (i - 56) = i by omega, show i - 56 < 64 by omega, show i - 56 < 8 by omega]

public theorem readU32_pushU32_at (b : ByteArray) (w : UInt32) {i : Nat} (h : i = b.size) :
    readU32 (pushU32 b w) i = w := by
  subst h
  simp only [readU32, pushU32, get!_push_ite, ByteArray.size_push]
  push_ofs
  exact le_roundtrip_UInt32 w

public theorem readU64_pushU64_at (b : ByteArray) (w : UInt64) {i : Nat} (h : i = b.size) :
    readU64 (pushU64 b w) i = w := by
  subst h
  simp only [readU64, pushU64, get!_push_ite, ByteArray.size_push]
  push_ofs
  exact le_roundtrip_UInt64 w

public theorem size_pushU32 (b : ByteArray) (w : UInt32) : (pushU32 b w).size = b.size + 4 := by
  simp only [pushU32, ByteArray.size_push]

public theorem size_pushU8 (b : ByteArray) (v : UInt8) : (pushU8 b v).size = b.size + 1 := by
  simp only [pushU8, ByteArray.size_push]

public theorem size_pushU64 (b : ByteArray) (w : UInt64) : (pushU64 b w).size = b.size + 8 := by
  simp only [pushU64, ByteArray.size_push]

public theorem size_pushBytes (b c : ByteArray) : (pushBytes b c).size = b.size + c.size := by
  simp only [pushBytes, ByteArray.size_append]

end Cedarx.Packed
