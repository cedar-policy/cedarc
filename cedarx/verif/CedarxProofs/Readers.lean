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

import CedarxKernel
import CedarxProofs.Basic
import CedarxSpec.Exec.Bytes

/-!
# The readers of the memory

`toU8`, `toU32`, `toU64` and `toBytes` relate the Aeneas scalars and byte vectors to Lean's.
The `@[step]` specs of the readers of `mem.rs` (`rd_u8`, `rd_u32`, `rd_u64`, `off`, `seg`,
`tag_at`, `count`, `uid_key`, ...) state what they read against `readU8`/`readU32`/`readU64`
of `CedarxSpec/Exec/Bytes.lean`; `bytes_eq`, `str_eq` and `uid_eq` compare byte ranges.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed

namespace CedarxProofs

def toU8 (x : Std.U8) : UInt8 := ⟨x.bv⟩
def toU32 (x : Std.U32) : UInt32 := ⟨x.bv⟩
def toU64 (x : Std.U64) : UInt64 := ⟨x.bv⟩

def toBytes (s : alloc.vec.Vec Std.U8) : ByteArray := ⟨(s.val.map toU8).toArray⟩

theorem toBytes_size (s : alloc.vec.Vec Std.U8) : (toBytes s).size = s.length := by
  simp [toBytes, ByteArray.size]

theorem toBytes_get! (s : alloc.vec.Vec Std.U8) (i : Nat) (h : i < s.length) :
    (toBytes s).get! i = toU8 s.val[i] := by
  simp [toBytes, ByteArray.get!, h]

theorem toBytes_get!_ge (s : alloc.vec.Vec Std.U8) (i : Nat) (h : s.length ≤ i) :
    (toBytes s).get! i = 0 := by
  simp [toBytes, ByteArray.get!, List.getElem?_eq_none_iff.mpr h]
  rfl

@[step]
theorem rd_u8_spec (s : alloc.vec.Vec Std.U8) (o : Std.Usize) :
    mem.rd_u8 s o ⦃ r => toU8 r = readU8 (toBytes s) o.val ∧ (s.length ≤ o.val → r.val = 0) ⦄ := by
  unfold mem.rd_u8
  step*
  · rw [readU8, toBytes_get! _ _ (by scalar_tac), r_post]; simp only [true_and]; intro; scalar_tac
  · rw [readU8, toBytes_get!_ge _ _ (by scalar_tac)]; simp; rfl

/-- The elements of the slice `mem.rd_u64` takes with `s[o..o + n]`. -/
theorem slice_eq_ofFn (s : List Std.U8) (o n : Nat) (h : o + n ≤ s.length) :
    List.slice o (o + n) s = List.ofFn (fun k : Fin n => s[o + k.val]'(by omega)) := by
  apply List.ext_getElem
  · simp [List.slice, List.length_ofFn]; omega
  · intro k hk1 hk2
    simp [List.slice]

@[step]
theorem rd_u32_spec (s : alloc.vec.Vec Std.U8) (o : Std.Usize) :
    mem.rd_u32 s o ⦃ r => (o.val + 4 ≤ s.length → toU32 r = readU32 (toBytes s) o.val) ∧
      (s.length < o.val + 4 → r.val = 0) ⦄ := by
  unfold mem.rd_u32
  step*
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e0 := toBytes_get! s o.val (by omega)
    have e1 := toBytes_get! s (o.val+1) (by omega)
    have e2 := toBytes_get! s (o.val+2) (by omega)
    have e3 := toBytes_get! s (o.val+3) (by omega)
    apply UInt32.toBitVec_inj.mp
    simp only [readU32, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, e0, e1, e2, e3]
    simp only [toU32, toU8, UScalar.bv_or, i14_post1, i18_post1, i9_post1, i8_post1, i13_post1, i4_post, i7_post, i12_post, i17_post, i3_post, i6_post, i11_post, i16_post, i5_post, i10_post, i15_post, UScalar.cast]
    rfl
  · scalar_tac

@[step]
theorem rd_u64_spec (s : alloc.vec.Vec Std.U8) (o : Std.Usize) :
    mem.rd_u64 s o ⦃ r => (o.val + 8 ≤ s.length → toU64 r = readU64 (toBytes s) o.val) ∧
      (s.length < o.val + 8 → r.val = 0) ⦄ := by
  unfold mem.rd_u64
  step*
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hl : s.val.length = s.length := rfl
    have ht : t.val = [s.val[o.val]'(by omega), s.val[o.val+1]'(by omega),
        s.val[o.val+2]'(by omega), s.val[o.val+3]'(by omega), s.val[o.val+4]'(by omega),
        s.val[o.val+5]'(by omega), s.val[o.val+6]'(by omega), s.val[o.val+7]'(by omega)] := by
      rw [t_post, s1_post, i3_post]
      have := slice_eq_ofFn s.val o.val 8 (by omega)
      rw [this]; rfl
    simp only [ht] at i4_post i6_post i10_post i14_post i18_post i22_post i26_post i30_post
    have e0 := toBytes_get! s o.val (by omega)
    have e1 := toBytes_get! s (o.val+1) (by omega)
    have e2 := toBytes_get! s (o.val+2) (by omega)
    have e3 := toBytes_get! s (o.val+3) (by omega)
    have e4 := toBytes_get! s (o.val+4) (by omega)
    have e5 := toBytes_get! s (o.val+5) (by omega)
    have e6 := toBytes_get! s (o.val+6) (by omega)
    have e7 := toBytes_get! s (o.val+7) (by omega)
    apply UInt64.toBitVec_inj.mp
    simp only [readU64, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
      e0, e1, e2, e3, e4, e5, e6, e7]
    simp only [toU64, toU8, UScalar.bv_or, *, UScalar.cast]
    rfl
  · scalar_tac

def toI64 (x : Std.I64) : Int64 := Int64.ofBitVec x.bv

/-- The segment `mem.seg` selects: the top two bits of the address. -/
def segOf (st rq li wk : alloc.vec.Vec Std.U8) (a : Std.U32) : alloc.vec.Vec Std.U8 :=
  if a.val / 2^30 = 0 then st else if a.val / 2^30 = 1 then rq
  else if a.val / 2^30 = 2 then li else wk

@[step]
theorem off_spec (a : Std.U32) : mem.off a ⦃ r => r.val = a.val % 2^30 ⦄ := by
  have : (mem.OFF_MASK).val = 2^30 - 1 := by simp [mem.OFF_MASK]
  simp only [mem.off, lift, bind_ok, WP.spec_ok]
  rw [U32.cast_Usize_val_eq, UScalar.val_and, this, Nat.and_two_pow_sub_one_eq_mod]

@[step]
theorem seg_spec (st rq li wk : alloc.vec.Vec Std.U8) (a : Std.U32) :
    mem.seg st rq li wk a ⦃ r => r = segOf st rq li wk a ⦄ := by
  unfold mem.seg
  have h30 : (mem.SEG_SHIFT).val = 30 := by simp [mem.SEG_SHIFT]
  step*
  all_goals
    have hk : s.val = a.val / 2^30 := by rw [s_post, h30, Nat.shiftRight_eq_div_pow]
    have hlt : a.val / 2^30 < 4 := by
      have : a.val < 2^32 := by scalar_tac
      omega
    rw [UScalar.val_and] at i_post i1_post
    simp only [UScalar.eq_equiv] at *
    simp only [segOf]
    generalize a.val / 2^30 = k at *
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simp_all

theorem off_eq (a : Std.U32) : ∃ o, mem.off a = ok o ∧ o.val = a.val % 2^30 :=
  of_spec (off_spec a)

theorem off_lt {a : Std.U32} {o : Std.Usize} (h : mem.off a = ok o) : o.val < 2^30 := by
  obtain ⟨o', h', ho'⟩ := off_eq a
  rw [h] at h'; rw [Result.ok_injective h', ho']; omega

theorem toU8_toNat (x : Std.U8) : (toU8 x).toNat = x.val := rfl
theorem toU32_toNat (x : Std.U32) : (toU32 x).toNat = x.val := rfl
theorem toU64_toNat (x : Std.U64) : (toU64 x).toNat = x.val := rfl

theorem toU8_bne (x : Std.U8) : (x != 0#u8) = (toU8 x != 0) := by
  rcases x with ⟨b⟩
  simp only [toU8, bne]
  congr 1

@[step]
theorem tag_at_spec (s : alloc.vec.Vec Std.U8) (o : Std.Usize) :
    mem.tag_at s o ⦃ r => toU8 r = readU8 (toBytes s) o.val ∧ (s.length ≤ o.val → r.val = 0) ⦄ := by
  unfold mem.tag_at
  step*

@[step]
theorem read_bool_spec (s : alloc.vec.Vec Std.U8) (o : Std.Usize) (h : o.val < 2^30) :
    mem.read_bool s o ⦃ r => r = (readU8 (toBytes s) (o.val + 1) != 0) ⦄ := by
  unfold mem.read_bool
  step*
  rw [toU8_bne, i1_post, i_post]

@[step]
theorem read_int_spec (s : alloc.vec.Vec Std.U8) (o : Std.Usize) (h : o.val < 2^30) :
    mem.read_int s o ⦃ r => o.val + 9 ≤ s.length → toI64 r = readI64 (toBytes s) (o.val + 1) ⦄ := by
  unfold mem.read_int
  step*
  intro h9
  rw [readI64, ← i_post, ← i1_post (by omega)]
  rfl

theorem usize_max_of (hplat : System.Platform.numBits = 64) : Usize.max = 2^64 - 1 := by
  simp [Usize.max, Usize.numBits, UScalarTy.numBits, hplat]

@[step]
theorem count_spec (s : alloc.vec.Vec Std.U8) (o : Std.Usize) (h : o.val < 2^30) :
    mem.count s o ⦃ r => o.val + 5 ≤ s.length → toU32 r = readU32 (toBytes s) (o.val + 1) ⦄ := by
  unfold mem.count
  step*

@[step]
theorem str_view_spec (s : alloc.vec.Vec Std.U8) (o : Std.Usize) (h : o.val < 2^30) :
    mem.str_view s o ⦃ p n => p.val = o.val + 5 ∧
      (o.val + 5 ≤ s.length → n.val = (readU32 (toBytes s) (o.val + 1)).toNat) ⦄ := by
  unfold mem.str_view
  step*
  refine ⟨i_post, fun h5 => ?_⟩
  rw [i3_post, U32.cast_Usize_val_eq, ← i1_post, ← i2_post (by omega)]
  rfl

@[step]
theorem set_elem_spec (hplat : System.Platform.numBits = 64) (s : alloc.vec.Vec Std.U8)
    (o : Std.Usize) (i : Std.U32) (h : o.val < 2^30) :
    mem.set_elem s o i ⦃ r => o.val + 5 + i.val * 4 + 4 ≤ s.length →
      toU32 r = readU32 (toBytes s) (o.val + 5 + i.val * 4) ⦄ := by
  unfold mem.set_elem
  step*

@[step]
theorem rec_field_spec (hplat : System.Platform.numBits = 64) (s : alloc.vec.Vec Std.U8)
    (o : Std.Usize) (i : Std.U32) (h : o.val < 2^30) :
    mem.rec_field s o i ⦃ k v => o.val + 5 + i.val * 8 + 8 ≤ s.length →
      toU32 k = readU32 (toBytes s) (o.val + 5 + i.val * 8) ∧
      toU32 v = readU32 (toBytes s) (o.val + 5 + i.val * 8 + 4) ⦄ := by
  unfold mem.rec_field
  have hm := usize_max_of hplat
  step*

@[step]
theorem ip_fields_spec (s : alloc.vec.Vec Std.U8) (o : Std.Usize) (h : o.val < 2^30) :
    mem.ip_fields s o ⦃ r => o.val + 19 ≤ s.length →
      r.1 = (readU8 (toBytes s) (o.val + 1) != 0) ∧ toU8 r.2.1 = readU8 (toBytes s) (o.val + 2) ∧
      toU64 r.2.2.1 = readU64 (toBytes s) (o.val + 3) ∧
      toU64 r.2.2.2 = readU64 (toBytes s) (o.val + 11) ⦄ := by
  unfold mem.ip_fields
  step*
  intro h19
  refine ⟨by rw [toU8_bne, i1_post, i_post], by rw [i3_post, i2_post],
    by rw [i5_post (by omega), i4_post], by rw [i7_post (by omega), i6_post]⟩

/-- The type length and eid length of the UID at `o`, as `uid_key` reads them. -/
def uidTl (s : alloc.vec.Vec Std.U8) (o : Nat) : Nat := (readU32 (toBytes s) (o + 1)).toNat
def uidEl (s : alloc.vec.Vec Std.U8) (o : Nat) : Nat :=
  (readU32 (toBytes s) (o + 5 + uidTl s o)).toNat

@[step]
theorem uid_key_spec (hplat : System.Platform.numBits = 64) (s : alloc.vec.Vec Std.U8)
    (o : Std.Usize) (h : o.val < 2^30) :
    mem.uid_key s o ⦃ p n => p.val = o.val + 1 ∧
      (o.val + 9 + uidTl s o.val ≤ s.length → n.val = 8 + uidTl s o.val + uidEl s o.val) ⦄ := by
  unfold mem.uid_key
  have hm := usize_max_of hplat
  step*
  refine ⟨i_post, fun hr => ?_⟩
  have htl : tl.val = uidTl s o.val := by
    simp only [uidTl]
    rw [← i_post, ← i1_post (by omega), toU32_toNat, tl_post, U32.cast_Usize_val_eq]
  have hel : el.val = uidEl s o.val := by
    simp only [uidEl]
    rw [← htl, ← i2_post, ← i3_post, ← i4_post (by omega), toU32_toNat, el_post,
      U32.cast_Usize_val_eq]
  omega

/-- The little-endian `u64` of the first 8 bytes of `l` (`mem::rd_u64`). -/
def w64 (l : List UInt8) : UInt64 := readU64 ⟨l.toArray⟩ 0

theorem bget_toArray (l : List UInt8) (k : Nat) :
    (⟨l.toArray⟩ : ByteArray).get! k = l[k]?.getD 0 := by
  simp [ByteArray.get!]
  rfl

theorem w64_inj : ∀ {l l' : List UInt8}, l.length = 8 → l'.length = 8 → w64 l = w64 l' → l = l'
  | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7], _, _, h => by
    simp only [w64, readU64, bget_toArray] at h
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      Nat.zero_add] at h
    have := congrArg UInt64.toBitVec h
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64] at this
    have h0 : a0.toBitVec = b0.toBitVec := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have e := congrArg (fun x => x.getLsbD (0 + i)) this
      have : i < 8 := by omega
      have : i < 16 := by omega
      have : i < 24 := by omega
      have : i < 32 := by omega
      have : i < 40 := by omega
      have : i < 48 := by omega
      have : i < 56 := by omega
      simpa (disch := omega) [*] using e
    have h1 : a1.toBitVec = b1.toBitVec := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have e := congrArg (fun x => x.getLsbD (8 + i)) this
      have : 8 + i < 16 := by omega
      have : 8 + i < 24 := by omega
      have : 8 + i < 32 := by omega
      have : 8 + i < 40 := by omega
      have : 8 + i < 48 := by omega
      have : 8 + i < 56 := by omega
      simpa (disch := omega) [*] using e
    have h2 : a2.toBitVec = b2.toBitVec := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have e := congrArg (fun x => x.getLsbD (16 + i)) this
      have : 16 + i < 24 := by omega
      have : 16 + i < 32 := by omega
      have : 16 + i < 40 := by omega
      have : 16 + i < 48 := by omega
      have : 16 + i < 56 := by omega
      simpa (disch := omega) [*] using e
    have h3 : a3.toBitVec = b3.toBitVec := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have e := congrArg (fun x => x.getLsbD (24 + i)) this
      have : 24 + i < 32 := by omega
      have : 24 + i < 40 := by omega
      have : 24 + i < 48 := by omega
      have : 24 + i < 56 := by omega
      simpa (disch := omega) [*] using e
    have h4 : a4.toBitVec = b4.toBitVec := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have e := congrArg (fun x => x.getLsbD (32 + i)) this
      have : 32 + i < 40 := by omega
      have : 32 + i < 48 := by omega
      have : 32 + i < 56 := by omega
      simpa (disch := omega) [*] using e
    have h5 : a5.toBitVec = b5.toBitVec := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have e := congrArg (fun x => x.getLsbD (40 + i)) this
      have : 40 + i < 48 := by omega
      have : 40 + i < 56 := by omega
      simpa (disch := omega) [*] using e
    have h6 : a6.toBitVec = b6.toBitVec := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have e := congrArg (fun x => x.getLsbD (48 + i)) this
      have : 48 + i < 56 := by omega
      simpa (disch := omega) [*] using e
    have h7 : a7.toBitVec = b7.toBitVec := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have e := congrArg (fun x => x.getLsbD (56 + i)) this
      simpa (disch := omega) [*] using e
    simp only [UInt8.toBitVec_inj] at h0 h1 h2 h3 h4 h5 h6 h7
    subst h0 h1 h2 h3 h4 h5 h6 h7
    rfl

theorem toU8_inj' {x y : Std.U8} (h : toU8 x = toU8 y) : x = y := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  simp only [toU8] at h
  cases h; rfl

/-- The 8 bytes of `s` from `p`, as a list. -/
def bytes8 (s : alloc.vec.Vec Std.U8) (p : Nat) : List UInt8 :=
  (List.range 8).map (fun k => toU8 s.val[p + k]!)

theorem readU64_bytes8 (s : alloc.vec.Vec Std.U8) (p : Nat) (h : p + 8 ≤ s.length) :
    readU64 (toBytes s) p = w64 (bytes8 s p) := by
  have e : ∀ k, k < 8 → (toBytes s).get! (p + k) = (bytes8 s p)[k]?.getD 0 := by
    intro k hk
    rw [toBytes_get! s (p + k) (by omega)]
    simp only [bytes8, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
    rw [getElem!_pos s.val (p + k) (by scalar_tac)]
  simp only [w64, readU64, bget_toArray]
  rw [← e 0 (by omega), ← e 1 (by omega), ← e 2 (by omega), ← e 3 (by omega), ← e 4 (by omega),
    ← e 5 (by omega), ← e 6 (by omega), ← e 7 (by omega), Nat.add_zero]
  rfl

/-- Two 8-byte words read from two vectors are equal iff their bytes are. -/
theorem readU64_eq_iff (s1 s2 : alloc.vec.Vec Std.U8) (p q : Nat)
    (h1 : p + 8 ≤ s1.length) (h2 : q + 8 ≤ s2.length) :
    readU64 (toBytes s1) p = readU64 (toBytes s2) q ↔
      ∀ k, k < 8 → s1.val[p + k]! = s2.val[q + k]! := by
  rw [readU64_bytes8 s1 p h1, readU64_bytes8 s2 q h2]
  constructor
  · intro h k hk
    have hl := w64_inj (by simp [bytes8]) (by simp [bytes8]) h
    have := congrArg (fun l => l[k]?) hl
    simp only [bytes8, List.getElem?_map, List.getElem?_range hk, Option.map_some,
      Option.some.injEq] at this
    exact toU8_inj' this
  · intro h
    have : bytes8 s1 p = bytes8 s2 q := by
      simp only [bytes8]
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      rw [h k hk]
    rw [this]

theorem toU64_inj' {x y : Std.U64} (h : toU64 x = toU64 y) : x = y := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  simp only [toU64] at h
  cases h; rfl

/-- The loop of `words_eq` compares the words at `i`, `i + 8`, ... while more than 8 bytes
    remain, so it covers the bytes from `i` up to `i + 8 * ((n - i - 1) / 8)`. -/
theorem words_eq_loop_spec (s1 : alloc.vec.Vec Std.U8) (o1 : Std.Usize)
    (s2 : alloc.vec.Vec Std.U8) (o2 n i : Std.Usize)
    (h1 : o1.val + n.val ≤ s1.length) (h2 : o2.val + n.val ≤ s2.length) (hi : i.val ≤ n.val) :
    mem.words_eq_loop s1 o1 s2 o2 n i ⦃ b => (b = true ↔
      ∀ k, i.val ≤ k → k < i.val + 8 * ((n.val - i.val - 1) / 8) →
        s1.val[o1.val + k]! = s2.val[o2.val + k]!) ⦄ := by
  rw [mem.words_eq_loop.eq_1]
  step as ⟨d, hd⟩
  split
  · rename_i h8
    step as ⟨j1, hj1⟩
    step as ⟨x, hx, _⟩
    step as ⟨j2, hj2⟩
    step as ⟨y, hy, _⟩
    have hw := readU64_eq_iff s1 s2 j1.val j2.val (by scalar_tac) (by scalar_tac)
    rw [← hx (by scalar_tac), ← hy (by scalar_tac)] at hw
    split
    · rename_i hne
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      intro hall
      have hxy : x = y := by
        apply toU64_inj'
        apply hw.mpr
        intro k hk
        have := hall (i.val + k) (by omega) (by scalar_tac)
        rw [show j1.val + k = o1.val + (i.val + k) by omega,
          show j2.val + k = o2.val + (i.val + k) by omega]
        exact this
      subst hxy
      simp at hne
    · rename_i heq
      have hxy : x = y := (UScalar.eq_equiv _ _).mpr (by simpa using heq)
      subst hxy
      step as ⟨i6, hi6⟩
      apply WP.spec_mono (words_eq_loop_spec s1 o1 s2 o2 n i6 h1 h2 (by scalar_tac))
      intro r hr
      rw [hr]
      have e6 : i6.val = i.val + 8 := by scalar_tac
      have hdiv : (n.val - i6.val - 1) / 8 + 1 = (n.val - i.val - 1) / 8 := by
        have : 8 < n.val - i.val := by scalar_tac
        omega
      constructor
      · intro hall k hk1 hk2
        by_cases hk : k < i.val + 8
        · have := hw.mp rfl (k - i.val) (by omega)
          rw [show j1.val + (k - i.val) = o1.val + k by omega,
            show j2.val + (k - i.val) = o2.val + k by omega] at this
          exact this
        · exact hall k (by omega) (by omega)
      · intro hall k hk1 hk2
        exact hall k (by omega) (by omega)
  · rename_i h8
    simp only [WP.spec_ok, true_iff]
    intro k hk1 hk2
    exfalso
    have hd8 : d.val ≤ 8 := by scalar_tac
    have : (n.val - i.val - 1) / 8 = 0 := by omega
    omega
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- `words_eq` on `n ≥ 8` bytes in range decides the equality of the bytes. -/
theorem words_eq_spec (s1 : alloc.vec.Vec Std.U8) (o1 : Std.Usize)
    (s2 : alloc.vec.Vec Std.U8) (o2 n : Std.Usize)
    (h1 : o1.val + n.val ≤ s1.length) (h2 : o2.val + n.val ≤ s2.length) (h8 : 8 ≤ n.val) :
    mem.words_eq s1 o1 s2 o2 n ⦃ b => (b = true ↔
      ∀ k, k < n.val → s1.val[o1.val + k]! = s2.val[o2.val + k]!) ⦄ := by
  unfold mem.words_eq
  step as ⟨j, hj⟩
  step as ⟨j1, hj1⟩
  step as ⟨x, hx, _⟩
  step as ⟨j2, hj2⟩
  step as ⟨j3, hj3⟩
  step as ⟨y, hy, _⟩
  have hw := readU64_eq_iff s1 s2 j1.val j3.val (by scalar_tac) (by scalar_tac)
  rw [← hx (by scalar_tac), ← hy (by scalar_tac)] at hw
  split
  · rename_i hne
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro hall
    have hxy : x = y := by
      apply toU64_inj'
      apply hw.mpr
      intro k hk
      have := hall (n.val - 8 + k) (by omega)
      rw [show j1.val + k = o1.val + (n.val - 8 + k) by omega,
        show j3.val + k = o2.val + (n.val - 8 + k) by omega]
      exact this
    subst hxy
    simp at hne
  · rename_i heq
    have hxy : x = y := (UScalar.eq_equiv _ _).mpr (by simpa using heq)
    subst hxy
    apply WP.spec_mono (words_eq_loop_spec s1 o1 s2 o2 n 0#usize h1 h2 (by scalar_tac))
    intro r hr
    rw [hr]
    constructor
    · intro hall k hk
      by_cases hk' : k < 8 * ((n.val - 1) / 8)
      · exact hall k (by scalar_tac) (by scalar_tac)
      · have := hw.mp rfl (k - (n.val - 8)) (by omega)
        rw [show j1.val + (k - (n.val - 8)) = o1.val + k by omega,
          show j3.val + (k - (n.val - 8)) = o2.val + k by omega] at this
        exact this
    · intro hall k _ _
      exact hall k (by omega)

@[step]
theorem bytes_eq_loop_spec (s1 : alloc.vec.Vec Std.U8) (o1 : Std.Usize)
    (s2 : alloc.vec.Vec Std.U8) (o2 : Std.Usize) (n i : Std.Usize)
    (h1 : o1.val + n.val ≤ s1.length) (h2 : o2.val + n.val ≤ s2.length) (hi : i.val ≤ n.val) :
    mem.bytes_eq_loop s1 o1 s2 o2 n i ⦃ b => (b = true ↔
      ∀ k, i.val ≤ k → k < n.val → s1.val[o1.val + k]! = s2.val[o2.val + k]!) ⦄ := by
  unfold mem.bytes_eq_loop
  step*
  · rename_i hne
    have e1 : s1.val[o1.val + i.val]! = i2 := by
      rw [i2_post, ← i1_post]; exact getElem!_pos s1.val _ (by scalar_tac)
    have e2 : s2.val[o2.val + i.val]! = i4 := by
      rw [i4_post, ← i3_post]; exact getElem!_pos s2.val _ (by scalar_tac)
    simp only [Bool.false_eq_true, false_iff]
    intro hk
    have := hk i.val (Nat.le_refl _) (by scalar_tac)
    rw [e1, e2] at this
    simp [this] at hne
  · have e1 : s1.val[o1.val + i.val]! = i2 := by
      rw [i2_post, ← i1_post]; exact getElem!_pos s1.val _ (by scalar_tac)
    have e2 : s2.val[o2.val + i.val]! = i4 := by
      rw [i4_post, ← i3_post]; exact getElem!_pos s2.val _ (by scalar_tac)
    have heq : i2 = i4 := by
      have := ‹¬(i2 != i4) = true›; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this; exact this
    rw [b_post]
    constructor
    · intro hk k hik hkn
      rcases Nat.eq_or_lt_of_le hik with h | h
      · subst h; rw [e1, e2, heq]
      · exact hk k (by omega) hkn
    · intro hk k hik hkn; exact hk k (by omega) hkn
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- `n` bytes of `l1` from `o1` and of `l2` from `o2`, in range, are equal pointwise iff
    they are equal as lists. -/
theorem range_eq_iff {α} [Inhabited α] (l1 l2 : List α) (o1 o2 n : Nat)
    (h1 : o1 + n ≤ l1.length) (h2 : o2 + n ≤ l2.length) :
    (∀ k, 0 ≤ k → k < n → l1[o1 + k]! = l2[o2 + k]!) ↔
      (l1.drop o1).take n = (l2.drop o2).take n := by
  constructor
  · intro hk
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      simp only [List.length_take, List.length_drop] at hk1 hk2
      simp only [List.getElem_take, List.getElem_drop]
      have := hk k (Nat.zero_le _) (by omega)
      rwa [getElem!_pos l1 _ (by omega), getElem!_pos l2 _ (by omega)] at this
  · intro he k _ hk
    have := congrArg (fun l => l[k]?) he
    simp only [List.getElem?_take, List.getElem?_drop, hk, ↓reduceIte] at this
    rw [getElem!_pos l1 _ (by omega), getElem!_pos l2 _ (by omega)]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this

/-- For `8 ≤ n < 16` bytes in range, the first and the last word of the two ranges (which
    overlap) are equal iff the bytes are (`mem::bytes_eq`). -/
theorem two_words_iff (s1 s2 : alloc.vec.Vec Std.U8) (o1 o2 n : Nat)
    (h1 : o1 + n ≤ s1.length) (h2 : o2 + n ≤ s2.length) (h8 : 8 ≤ n) (h16 : n < 16) :
    (readU64 (toBytes s1) o1 = readU64 (toBytes s2) o2 ∧
      readU64 (toBytes s1) (o1 + n - 8) = readU64 (toBytes s2) (o2 + n - 8)) ↔
    ∀ k, k < n → s1.val[o1 + k]! = s2.val[o2 + k]! := by
  rw [readU64_eq_iff s1 s2 o1 o2 (by omega) (by omega),
    readU64_eq_iff s1 s2 (o1 + n - 8) (o2 + n - 8) (by omega) (by omega)]
  constructor
  · rintro ⟨ha, hb⟩ k hk
    by_cases hk8 : k < 8
    · exact ha k hk8
    · have := hb (k - (n - 8)) (by omega)
      rwa [show o1 + n - 8 + (k - (n - 8)) = o1 + k by omega,
        show o2 + n - 8 + (k - (n - 8)) = o2 + k by omega] at this
  · intro h
    refine ⟨fun k hk => h k (by omega), fun k hk => ?_⟩
    have := h (n - 8 + k) (by omega)
    rwa [show o1 + (n - 8 + k) = o1 + n - 8 + k by omega,
      show o2 + (n - 8 + k) = o2 + n - 8 + k by omega] at this

@[step]
theorem bytes_eq_spec (s1 : alloc.vec.Vec Std.U8) (o1 : Std.Usize)
    (s2 : alloc.vec.Vec Std.U8) (o2 : Std.Usize) (n : Std.Usize) :
    mem.bytes_eq s1 o1 s2 o2 n ⦃ b => (b = true ↔
      (o1.val + n.val ≤ s1.length ∧ o2.val + n.val ≤ s2.length ∧
        (s1.val.drop o1.val).take n.val = (s2.val.drop o2.val).take n.val)) ⦄ := by
  unfold mem.bytes_eq
  step*
  · rename_i hge
    have hr1 : o1.val + n.val ≤ s1.length := by scalar_tac
    have hr2 : o2.val + n.val ≤ s2.length := by scalar_tac
    apply WP.spec_mono (words_eq_spec s1 o1 s2 o2 n hr1 hr2 (by scalar_tac))
    intro b hb
    have h := range_eq_iff s1.val s2.val o1.val o2.val n.val hr1 hr2
    simp only [Nat.zero_le, true_implies] at h
    rw [hb, h]
    simp [hr1, hr2]
  · have hr1 : o1.val + n.val ≤ s1.length := by scalar_tac
    have hr2 : o2.val + n.val ≤ s2.length := by scalar_tac
    have hw := two_words_iff s1 s2 o1.val o2.val n.val hr1 hr2 (by scalar_tac) (by scalar_tac)
    have h := range_eq_iff s1.val s2.val o1.val o2.val n.val hr1 hr2
    simp only [Nat.zero_le, true_implies] at h
    have e9 : i9.val = o1.val + n.val - 8 := by scalar_tac
    have e12 : i12.val = o2.val + n.val - 8 := by scalar_tac
    rw [← i6_post (by scalar_tac), ← i7_post (by scalar_tac), ← e9, ← e12,
      ← i10_post (by scalar_tac), ← i13_post (by scalar_tac), h] at hw
    rw [← hw]
    simp only [hr1, hr2, true_and, ‹i6 = i7›, decide_eq_true_eq]
    exact ⟨fun he => by rw [he], toU64_inj'⟩
  · have hr1 : o1.val + n.val ≤ s1.length := by scalar_tac
    have hr2 : o2.val + n.val ≤ s2.length := by scalar_tac
    have hw := two_words_iff s1 s2 o1.val o2.val n.val hr1 hr2 (by scalar_tac) (by scalar_tac)
    have h := range_eq_iff s1.val s2.val o1.val o2.val n.val hr1 hr2
    simp only [Nat.zero_le, true_implies] at h
    rw [← i6_post (by scalar_tac), ← i7_post (by scalar_tac), h] at hw
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro _ _ he
    exact ‹¬i6 = i7› (toU64_inj' (hw.mpr he).1)
  · have hr1 : o1.val + n.val ≤ s1.length := by scalar_tac
    have hr2 : o2.val + n.val ≤ s2.length := by scalar_tac
    rw [b_post, range_eq_iff _ _ _ _ _ hr1 hr2]
    simp [hr1, hr2]

/-- `bytes_eq_short` is `bytes_eq` without the two-word case: the same proof as before
    that case. -/
@[step]
theorem bytes_eq_short_loop_spec (s1 : alloc.vec.Vec Std.U8) (o1 : Std.Usize)
    (s2 : alloc.vec.Vec Std.U8) (o2 : Std.Usize) (n i : Std.Usize)
    (h1 : o1.val + n.val ≤ s1.length) (h2 : o2.val + n.val ≤ s2.length) (hi : i.val ≤ n.val) :
    mem.bytes_eq_short_loop s1 o1 s2 o2 n i ⦃ b => (b = true ↔
      ∀ k, i.val ≤ k → k < n.val → s1.val[o1.val + k]! = s2.val[o2.val + k]!) ⦄ := by
  unfold mem.bytes_eq_short_loop
  step*
  · rename_i hne
    have e1 : s1.val[o1.val + i.val]! = i2 := by
      rw [i2_post, ← i1_post]; exact getElem!_pos s1.val _ (by scalar_tac)
    have e2 : s2.val[o2.val + i.val]! = i4 := by
      rw [i4_post, ← i3_post]; exact getElem!_pos s2.val _ (by scalar_tac)
    simp only [Bool.false_eq_true, false_iff]
    intro hk
    have := hk i.val (Nat.le_refl _) (by scalar_tac)
    rw [e1, e2] at this
    simp [this] at hne
  · have e1 : s1.val[o1.val + i.val]! = i2 := by
      rw [i2_post, ← i1_post]; exact getElem!_pos s1.val _ (by scalar_tac)
    have e2 : s2.val[o2.val + i.val]! = i4 := by
      rw [i4_post, ← i3_post]; exact getElem!_pos s2.val _ (by scalar_tac)
    have heq : i2 = i4 := by
      have := ‹¬(i2 != i4) = true›; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this; exact this
    rw [b_post]
    constructor
    · intro hk k hik hkn
      rcases Nat.eq_or_lt_of_le hik with h | h
      · subst h; rw [e1, e2, heq]
      · exact hk k (by omega) hkn
    · intro hk k hik hkn; exact hk k (by omega) hkn
termination_by n.val - i.val
decreasing_by scalar_decr_tac

@[step]
theorem bytes_eq_short_spec (s1 : alloc.vec.Vec Std.U8) (o1 : Std.Usize)
    (s2 : alloc.vec.Vec Std.U8) (o2 : Std.Usize) (n : Std.Usize) :
    mem.bytes_eq_short s1 o1 s2 o2 n ⦃ b => (b = true ↔
      (o1.val + n.val ≤ s1.length ∧ o2.val + n.val ≤ s2.length ∧
        (s1.val.drop o1.val).take n.val = (s2.val.drop o2.val).take n.val)) ⦄ := by
  unfold mem.bytes_eq_short
  step*
  · rename_i hge
    have hr1 : o1.val + n.val ≤ s1.length := by scalar_tac
    have hr2 : o2.val + n.val ≤ s2.length := by scalar_tac
    apply WP.spec_mono (words_eq_spec s1 o1 s2 o2 n hr1 hr2 (by scalar_tac))
    intro b hb
    have h := range_eq_iff s1.val s2.val o1.val o2.val n.val hr1 hr2
    simp only [Nat.zero_le, true_implies] at h
    rw [hb, h]
    simp [hr1, hr2]
  · have hr1 : o1.val + n.val ≤ s1.length := by scalar_tac
    have hr2 : o2.val + n.val ≤ s2.length := by scalar_tac
    rw [b_post, range_eq_iff _ _ _ _ _ hr1 hr2]
    simp [hr1, hr2]

/-- The length, and the bytes, of the string at `o` (`str_view`). -/
def strLen (s : alloc.vec.Vec Std.U8) (o : Nat) : Nat := (readU32 (toBytes s) (o + 1)).toNat
def strBytes (s : alloc.vec.Vec Std.U8) (o : Nat) : List Std.U8 :=
  (s.val.drop (o + 5)).take (strLen s o)

@[step]
theorem str_eq_spec (sa : alloc.vec.Vec Std.U8) (oa : Std.Usize) (sb : alloc.vec.Vec Std.U8)
    (ob : Std.Usize) (ha : oa.val < 2^30) (hb : ob.val < 2^30) :
    mem.str_eq sa oa sb ob ⦃ b => oa.val + 5 ≤ sa.length → ob.val + 5 ≤ sb.length →
      (b = true ↔ (strLen sa oa.val = strLen sb ob.val ∧
        oa.val + 5 + strLen sa oa.val ≤ sa.length ∧ ob.val + 5 + strLen sb ob.val ≤ sb.length ∧
        strBytes sa oa.val = strBytes sb ob.val)) ⦄ := by
  unfold mem.str_eq
  step*
  · have hna : na.val = strLen sa oa.val := pa_post1 b_post1
    have hnb : nb.val = strLen sb ob.val := pb_post1 b_post2
    have hv : na.val = nb.val := by rw [‹na = nb›]
    rw [b_post, pa_post, pb_post]
    simp only [strBytes, ← hna, ← hnb, hv, true_and]
  · intro h1 h2
    have hna : na.val = strLen sa oa.val := pa_post1 h1
    have hnb : nb.val = strLen sb ob.val := pb_post1 h2
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hl
    exact absurd ((UScalar.eq_equiv _ _).mpr (by rw [hna, hnb]; exact hl)) ‹¬na = nb›

/-- `key_str_eq` (the keys of `rec_eq`) is `str_eq` with `bytes_eq_short`. -/
@[step]
theorem key_str_eq_spec (sa : alloc.vec.Vec Std.U8) (oa : Std.Usize) (sb : alloc.vec.Vec Std.U8)
    (ob : Std.Usize) (ha : oa.val < 2^30) (hb : ob.val < 2^30) :
    mem.key_str_eq sa oa sb ob ⦃ b => oa.val + 5 ≤ sa.length → ob.val + 5 ≤ sb.length →
      (b = true ↔ (strLen sa oa.val = strLen sb ob.val ∧
        oa.val + 5 + strLen sa oa.val ≤ sa.length ∧ ob.val + 5 + strLen sb ob.val ≤ sb.length ∧
        strBytes sa oa.val = strBytes sb ob.val)) ⦄ := by
  unfold mem.key_str_eq
  step*
  · have hna : na.val = strLen sa oa.val := pa_post1 b_post1
    have hnb : nb.val = strLen sb ob.val := pb_post1 b_post2
    have hv : na.val = nb.val := by rw [‹na = nb›]
    rw [b_post, pa_post, pb_post]
    simp only [strBytes, ← hna, ← hnb, hv, true_and]
  · intro h1 h2
    have hna : na.val = strLen sa oa.val := pa_post1 h1
    have hnb : nb.val = strLen sb ob.val := pb_post1 h2
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hl
    exact absurd ((UScalar.eq_equiv _ _).mpr (by rw [hna, hnb]; exact hl)) ‹¬na = nb›

/-- The key length (`uid_key`) and key bytes of the UID at `o`. -/
def uidKeyLen (s : alloc.vec.Vec Std.U8) (o : Nat) : Nat := 8 + uidTl s o + uidEl s o
def uidKey (s : alloc.vec.Vec Std.U8) (o : Nat) : List Std.U8 :=
  (s.val.drop (o + 1)).take (uidKeyLen s o)

@[step]
theorem uid_eq_spec (hplat : System.Platform.numBits = 64) (sa : alloc.vec.Vec Std.U8)
    (oa : Std.Usize) (sb : alloc.vec.Vec Std.U8) (ob : Std.Usize)
    (ha : oa.val < 2^30) (hb : ob.val < 2^30) :
    mem.uid_eq sa oa sb ob ⦃ b => oa.val + 9 + uidTl sa oa.val ≤ sa.length →
      ob.val + 9 + uidTl sb ob.val ≤ sb.length →
      (b = true ↔ (uidKeyLen sa oa.val = uidKeyLen sb ob.val ∧
        oa.val + 1 + uidKeyLen sa oa.val ≤ sa.length ∧
        ob.val + 1 + uidKeyLen sb ob.val ≤ sb.length ∧
        uidKey sa oa.val = uidKey sb ob.val)) ⦄ := by
  unfold mem.uid_eq
  step*
  · have hna : na.val = uidKeyLen sa oa.val := pa_post1 b_post1
    have hnb : nb.val = uidKeyLen sb ob.val := pb_post1 b_post2
    have hv : na.val = nb.val := by rw [‹na = nb›]
    rw [b_post, pa_post, pb_post]
    simp only [uidKey, ← hna, ← hnb, hv, true_and]
  · intro h1 h2
    have hna : na.val = uidKeyLen sa oa.val := pa_post1 h1
    have hnb : nb.val = uidKeyLen sb ob.val := pb_post1 h2
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hl
    exact absurd ((UScalar.eq_equiv _ _).mpr (by rw [hna, hnb]; exact hl)) ‹¬na = nb›

end CedarxProofs
