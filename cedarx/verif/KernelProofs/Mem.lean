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

import KernelProofs.Readers
import CedarxSpec.Thm.VM.ValCorrBasic
import CedarxSpec.Thm.VM.ValCorrEq
import CedarxSpec.Thm.VM.NameEnc
import CedarxSpec.Thm.VM.ByteLemmas

/-!
# The memory of the Rust VM, and the values it holds

`Mem` is the four segments of the Rust VM (store, request, literals, work) as `ByteArray`s.
An address is a `UInt32`: its top two bits select the segment and its low 30 bits are the
byte offset (`mem.rs`). `MCorr m v a` says the memory holds the erased Cedar value `v` at
address `a`; it follows `VCorr` (`CedarxSpec/Thm/VM/ValCorr.lean`) clause by clause, with two changes:

* the elements of a set and the fields of a record are full (segmented) addresses, read from
  the segment of the container; the values (not the keys) must have a smaller address than
  the container, which is the check `ref_eq`/`set_eq`/`rec_eq` make;
* strings and UIDs are described by their bytes (`MStrAt`, `MUidAt`), not by
  `String.fromUTF8!` of them, because the Rust compares bytes: two invalid byte strings
  would both read as `""`.

`CellR m v c` says the stack cell `c` holds `v`: booleans and numbers (integers, decimals,
datetimes and durations) inline, other values by address, with the value's tag.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace KernelProofs

/-! ### Memory -/

structure Mem where
  st : ByteArray
  rq : ByteArray
  li : ByteArray
  wk : ByteArray

/-- The segment of an address: its top two bits. -/
def Mem.seg (m : Mem) (a : UInt32) : ByteArray :=
  if a.toNat / 2^30 = 0 then m.st else if a.toNat / 2^30 = 1 then m.rq
  else if a.toNat / 2^30 = 2 then m.li else m.wk

/-- The byte offset of an address in its segment: its low 30 bits. -/
def Mem.off (a : UInt32) : Nat := a.toNat % 2^30

/-- The memory of the four Rust segments. -/
def Mem.ofVecs (st rq li wk : alloc.vec.Vec Std.U8) : Mem :=
  ⟨toBytes st, toBytes rq, toBytes li, toBytes wk⟩

/-- `n` bytes of `b` from `p`. -/
def bytesAt (b : ByteArray) (p n : Nat) : List UInt8 := (b.data.toList.drop p).take n

/-- The bytes of a string. -/
def utf8 (s : String) : List UInt8 := s.toUTF8.data.toList

/-! #### Readers at an address (the readers of `Arena`, in the segment of the address) -/

namespace Mem
variable (m : Mem) (a : UInt32)

def tag : UInt8 := readU8 (m.seg a) (off a)
def readBool : Bool := readU8 (m.seg a) (off a + 1) != 0
def readInt : Int64 := readI64 (m.seg a) (off a + 1)
def ipIsV6 : Bool := readU8 (m.seg a) (off a + 1) != 0
def ipPre : UInt8 := readU8 (m.seg a) (off a + 2)
def ipHi : UInt64 := readU64 (m.seg a) (off a + 3)
def ipLo : UInt64 := readU64 (m.seg a) (off a + 11)
/-- The length of the string at `a`. -/
def strLen : Nat := (readU32 (m.seg a) (off a + 1)).toNat
/-- The type length and the eid length of the UID at `a`. -/
def uidTl : Nat := (readU32 (m.seg a) (off a + 1)).toNat
def uidEl : Nat := (readU32 (m.seg a) (off a + 5 + m.uidTl a)).toNat
/-- The key length of the UID at `a` (`uid_key`). -/
def uidKeyLen : Nat := 8 + m.uidTl a + m.uidEl a
/-- The element count of a set, or the field count of a record. -/
def count : Nat := (readU32 (m.seg a) (off a + 1)).toNat
def setElem (i : Nat) : UInt32 := readU32 (m.seg a) (off a + 5 + i * 4)
def setElems : List UInt32 := (List.range (m.count a)).map (m.setElem a)
def recField (i : Nat) : UInt32 × UInt32 :=
  (readU32 (m.seg a) (off a + 5 + i * 8), readU32 (m.seg a) (off a + 5 + i * 8 + 4))
def recFields : List (UInt32 × UInt32) := (List.range (m.count a)).map (m.recField a)
def size : Nat := (m.seg a).size

end Mem

/-! ### Appending to a segment -/

/-- `b'` is `b` followed by more bytes. -/
def BExt (b b' : ByteArray) : Prop := b.data.toList <+: b'.data.toList

theorem BExt.size_le {b b' : ByteArray} (h : BExt b b') : b.size ≤ b'.size := by
  have := h.length_le
  simp only [Array.length_toList] at this
  exact this

theorem BExt.get! {b b' : ByteArray} (h : BExt b b') {i : Nat} (hi : i < b.size) :
    b'.get! i = b.get! i := by
  have hs : b.data.size = b.size := rfl
  have hl := h.length_le
  simp only [Array.length_toList] at hl
  rcases b with ⟨d⟩; rcases b' with ⟨d'⟩
  simp only at hs hl h ⊢
  show d'[i]! = d[i]!
  rw [getElem!_pos d' i (by omega), getElem!_pos d i (by omega)]
  rw [← Array.getElem_toList, ← Array.getElem_toList]
  exact (h.getElem (by simp; omega)).symm

theorem BExt.readU8 {b b' : ByteArray} (h : BExt b b') {o : Nat} (ho : o < b.size) :
    readU8 b' o = readU8 b o := h.get! ho

theorem BExt.readU32 {b b' : ByteArray} (h : BExt b b') {o : Nat} (ho : o + 4 ≤ b.size) :
    readU32 b' o = readU32 b o := by
  simp only [Cedarx.Packed.readU32, h.get! (show o < b.size by omega), h.get! (show o + 1 < b.size by omega),
    h.get! (show o + 2 < b.size by omega), h.get! (show o + 3 < b.size by omega)]

theorem BExt.readU64 {b b' : ByteArray} (h : BExt b b') {o : Nat} (ho : o + 8 ≤ b.size) :
    readU64 b' o = readU64 b o := by
  simp only [Cedarx.Packed.readU64, h.get! (show o < b.size by omega), h.get! (show o + 1 < b.size by omega),
    h.get! (show o + 2 < b.size by omega), h.get! (show o + 3 < b.size by omega),
    h.get! (show o + 4 < b.size by omega), h.get! (show o + 5 < b.size by omega),
    h.get! (show o + 6 < b.size by omega), h.get! (show o + 7 < b.size by omega)]

theorem BExt.bytesAt {b b' : ByteArray} (h : BExt b b') {p n : Nat} (hp : p + n ≤ b.size) :
    KernelProofs.bytesAt b' p n = KernelProofs.bytesAt b p n := by
  obtain ⟨ys, hys⟩ := h
  have hs : b.data.size = b.size := rfl
  simp only [KernelProofs.bytesAt, ← hys, List.drop_append]
  have : p - b.data.toList.length = p - b.size := by simp [hs]
  rw [List.take_append_of_le_length (by simp; omega)]

theorem BExt.refl (b : ByteArray) : BExt b b := List.prefix_refl _
theorem BExt.trans {a b c : ByteArray} (h1 : BExt a b) (h2 : BExt b c) : BExt a c := List.IsPrefix.trans h1 h2
theorem BExt.push (b : ByteArray) (x : UInt8) : BExt b (b.push x) := by
  simp only [BExt, ByteArray.data_push, Array.toList_push]; exact List.prefix_append _ _
theorem BExt.pushU8 (b : ByteArray) (x : UInt8) : BExt b (pushU8 b x) := BExt.push b x
theorem BExt.pushU32 (b : ByteArray) (x : UInt32) : BExt b (pushU32 b x) := by
  simp only [Cedarx.Packed.pushU32]
  exact ((((BExt.push _ _).trans (BExt.push _ _)).trans (BExt.push _ _)).trans (BExt.push _ _))
theorem BExt.pushU64 (b : ByteArray) (x : UInt64) : BExt b (pushU64 b x) := by
  simp only [Cedarx.Packed.pushU64]
  exact (((((((BExt.push _ _).trans (BExt.push _ _)).trans (BExt.push _ _)).trans (BExt.push _ _)).trans
    (BExt.push _ _)).trans (BExt.push _ _)).trans (BExt.push _ _)).trans (BExt.push _ _)
theorem BExt.pushBytes (b c : ByteArray) : BExt b (pushBytes b c) := by
  simp only [BExt, Cedarx.Packed.pushBytes, ByteArray.data_append, Array.toList_append]
  exact List.prefix_append _ _

theorem BExt.pushU8_of {b c : ByteArray} {x : UInt8} (h : BExt b c) : BExt b (Cedarx.Packed.pushU8 c x) :=
  h.trans (BExt.pushU8 _ _)
theorem BExt.pushU32_of {b c : ByteArray} {x : UInt32} (h : BExt b c) : BExt b (Cedarx.Packed.pushU32 c x) :=
  h.trans (BExt.pushU32 _ _)
theorem BExt.pushI64_of {b c : ByteArray} {x : Int64} (h : BExt b c) : BExt b (Cedarx.Packed.pushI64 c x) :=
  h.trans (BExt.pushU64 _ _)

theorem BExt.of_append {b b' : ByteArray} {xs : List UInt8}
    (h : b'.data.toList = b.data.toList ++ xs) : BExt b b' := ⟨xs, h.symm⟩

/-! #### Strings and UIDs by their bytes -/

/-- The four little-endian bytes of `w` (`pushU32`). -/
def le32 (w : UInt32) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

theorem le32_length (w : UInt32) : (le32 w).length = 4 := rfl

theorem push_toList (b : ByteArray) (v : UInt8) :
    (b.push v).data.toList = b.data.toList ++ [v] := by
  simp [ByteArray.push]

theorem pushU32_toList (b : ByteArray) (w : UInt32) :
    (pushU32 b w).data.toList = b.data.toList ++ le32 w := by
  simp only [pushU32, push_toList, le32, List.append_assoc, List.cons_append, List.nil_append]

theorem pushBytes_toList (b c : ByteArray) :
    (pushBytes b c).data.toList = b.data.toList ++ c.data.toList := by
  simp only [pushBytes, ByteArray.data_append, Array.toList_append]

/-- The key bytes of a UID (`uid_key`): `[u32 tlen][ty][u32 elen][eid]`. -/
def uidKeyBytes (ty eid : String) : List UInt8 :=
  le32 (utf8 ty).length.toUInt32 ++ utf8 ty ++ le32 (utf8 eid).length.toUInt32 ++ utf8 eid

/-- The string at `a` is in range and its bytes are those of `s`. -/
def MStrAt (m : Mem) (a : UInt32) (s : String) : Prop :=
  Mem.off a + 5 + m.strLen a ≤ m.size a ∧ bytesAt (m.seg a) (Mem.off a + 5) (m.strLen a) = utf8 s

/-- The UID at `a` is in range, its two lengths are those of `ty` and `eid`, and its key bytes
    are those of `(ty, eid)`. -/
def MUidAt (m : Mem) (a : UInt32) (ty eid : String) : Prop :=
  Mem.off a + 1 + m.uidKeyLen a ≤ m.size a ∧ m.uidTl a = (utf8 ty).length ∧
  m.uidEl a = (utf8 eid).length ∧
  bytesAt (m.seg a) (Mem.off a + 1) (m.uidKeyLen a) = uidKeyBytes ty eid

/-! ### The value relation -/

mutual
/-- The memory `m` holds the Cedar value `v` at address `a`. -/
def MCorr (m : Mem) : Value → UInt32 → Prop
  | .prim (.bool b), a =>
    m.tag a = TAG_BOOL ∧ Mem.off a + 2 ≤ m.size a ∧ m.readBool a = b
  | .prim (.int i), a =>
    m.tag a = TAG_INT ∧ Mem.off a + 9 ≤ m.size a ∧ m.readInt a = i
  | .prim (.string s), a =>
    m.tag a = TAG_STR ∧ MStrAt m a s
  | .prim (.entityUID u), a =>
    m.tag a = TAG_UID ∧ MUidAt m a (encName u.ty) u.eid
  | .ext (.ipaddr ip), a =>
    m.tag a = TAG_IP ∧ Mem.off a + 19 ≤ m.size a ∧
    (m.ipIsV6 a, m.ipPre a, m.ipHi a, m.ipLo a) = ipFields ip
  | .ext (.decimal d), a =>
    m.tag a = TAG_DEC ∧ Mem.off a + 9 ≤ m.size a ∧ m.readInt a = d
  | .ext (.datetime d), a =>
    m.tag a = TAG_DT ∧ Mem.off a + 9 ≤ m.size a ∧ m.readInt a = d.val
  | .ext (.duration d), a =>
    m.tag a = TAG_DUR ∧ Mem.off a + 9 ≤ m.size a ∧ m.readInt a = d.val
  | .set (.mk vs), a =>
    m.tag a = TAG_SET ∧ Mem.off a + 5 + 4 * m.count a ≤ m.size a ∧
    m.count a = vs.length ∧ (∀ e ∈ m.setElems a, e < a) ∧
    MAllIn m vs (m.setElems a) ∧ (∀ e ∈ m.setElems a, MInVals m vs e)
  | .record (.mk kvs), a =>
    m.tag a = TAG_REC ∧ Mem.off a + 5 + 8 * m.count a ≤ m.size a ∧
    m.count a = kvs.length ∧ (∀ f ∈ m.recFields a, f.2 < a) ∧
    MFieldsIn m kvs (m.recFields a) ∧ (∀ f ∈ m.recFields a, MInFields m kvs f)

/-- Every value of the list is held by some address of `refs`. -/
def MAllIn (m : Mem) : List Value → List UInt32 → Prop
  | [], _ => True
  | v :: vs, refs => (∃ e ∈ refs, MCorr m v e) ∧ MAllIn m vs refs

/-- The address `e` holds some value of the list. -/
def MInVals (m : Mem) : List Value → UInt32 → Prop
  | [], _ => False
  | v :: vs, e => MCorr m v e ∨ MInVals m vs e

/-- Every field of the list is held by some field of `fs`. -/
def MFieldsIn (m : Mem) : List (Attr × Value) → List (UInt32 × UInt32) → Prop
  | [], _ => True
  | (k, v) :: kvs, fs => (∃ f ∈ fs, MStrAt m f.1 k ∧ MCorr m v f.2) ∧ MFieldsIn m kvs fs

/-- The field `f` holds some field of the list. -/
def MInFields (m : Mem) : List (Attr × Value) → UInt32 × UInt32 → Prop
  | [], _ => False
  | (k, v) :: kvs, f => (MStrAt m f.1 k ∧ MCorr m v f.2) ∨ MInFields m kvs f
end

/-- The stack cell `c` holds `v`: a boolean as tag 0 and payload 0/1, a number as its tag
    (1, 7, 8 or 9) and the two's complement bits of its `Int64`, any other value as its tag
    and its address. -/
def CellR (m : Mem) : Value → prog.Cell → Prop
  | .prim (.bool b), c => c.tag.val = 0 ∧ c.pay.val = (if b then 1 else 0)
  | .prim (.int i), c => c.tag.val = 1 ∧ toU64 c.pay = i.toUInt64
  | .ext (.decimal d), c => c.tag.val = 7 ∧ toU64 c.pay = d.toUInt64
  | .ext (.datetime d), c => c.tag.val = 8 ∧ toU64 c.pay = d.val.toUInt64
  | .ext (.duration d), c => c.tag.val = 9 ∧ toU64 c.pay = d.val.toUInt64
  | v, c => c.pay.val < 2^32 ∧ toU8 c.tag = valTag v ∧ MCorr m v c.pay.val.toUInt32

/-! ### The memory of the Rust segments -/

section Bridge
variable (st rq li wk : alloc.vec.Vec Std.U8)

theorem seg_ofVecs (x : Std.U32) :
    (Mem.ofVecs st rq li wk).seg (toU32 x) = toBytes (segOf st rq li wk x) := by
  simp only [Mem.seg, Mem.ofVecs, segOf, toU32_toNat]
  by_cases h0 : x.val / 2^30 = 0 <;> by_cases h1 : x.val / 2^30 = 1 <;>
    by_cases h2 : x.val / 2^30 = 2 <;> simp only [h0, h1, h2, ↓reduceIte] <;> simp

theorem off_toU32 (x : Std.U32) : Mem.off (toU32 x) = x.val % 2^30 := rfl

theorem size_ofVecs (x : Std.U32) :
    (Mem.ofVecs st rq li wk).size (toU32 x) = (segOf st rq li wk x).length := by
  simp only [Mem.size, seg_ofVecs, toBytes_size]

end Bridge

theorem bytesAt_toBytes (v : alloc.vec.Vec Std.U8) (p n : Nat) :
    bytesAt (toBytes v) p n = ((v.val.drop p).take n).map toU8 := by
  simp [bytesAt, toBytes, List.map_drop, List.map_take]

theorem toU8_inj {x y : Std.U8} (h : toU8 x = toU8 y) : x = y := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  simp only [toU8] at h
  cases h; rfl

theorem map_toU8_inj {l1 l2 : List Std.U8} (h : l1.map toU8 = l2.map toU8) : l1 = l2 :=
  List.map_injective_iff.mpr (fun _ _ => toU8_inj) h

theorem utf8_inj {s1 s2 : String} (h : utf8 s1 = utf8 s2) : s1 = s2 := by
  have : s1.toUTF8 = s2.toUTF8 := by
    apply ByteArray.ext; apply Array.toList_inj.mp; exact h
  rw [← fromUTF8!_toUTF8 s1, ← fromUTF8!_toUTF8 s2, this]

theorem length_take_drop {α} (l : List α) (p n : Nat) (h : p + n ≤ l.length) :
    ((l.drop p).take n).length = n := by
  simp only [List.length_take, List.length_drop]; omega

/-! ### Equality of strings and UIDs -/

/-- `str_eq` on two addresses holding strings decides their equality. -/
theorem str_eq_corr (st rq li wk : alloc.vec.Vec Std.U8) (x1 x2 : Std.U32) (o1 o2 : Std.Usize)
    (s1 s2 : String) (ho1 : o1.val = x1.val % 2^30) (ho2 : o2.val = x2.val % 2^30)
    (h1 : MStrAt (Mem.ofVecs st rq li wk) (toU32 x1) s1)
    (h2 : MStrAt (Mem.ofVecs st rq li wk) (toU32 x2) s2) :
    mem.str_eq (segOf st rq li wk x1) o1 (segOf st rq li wk x2) o2 ⦃ b => (b = true ↔ s1 = s2) ⦄ := by
  have hb1 : o1.val < 2^30 := by rw [ho1]; exact Nat.mod_lt _ (by decide)
  have hb2 : o2.val < 2^30 := by rw [ho2]; exact Nat.mod_lt _ (by decide)
  apply WP.spec_mono (str_eq_spec _ _ _ _ hb1 hb2)
  intro b hb
  simp only [MStrAt, Mem.strLen, seg_ofVecs, off_toU32, size_ofVecs, ← ho1, ← ho2,
    bytesAt_toBytes] at h1 h2
  obtain ⟨r1, e1⟩ := h1
  obtain ⟨r2, e2⟩ := h2
  rw [hb (by omega) (by omega)]
  simp only [strLen, strBytes]
  constructor
  · rintro ⟨_, _, _, he⟩
    apply utf8_inj
    rw [← e1, ← e2, he]
  · rintro rfl
    have l1 := congrArg List.length e1
    have l2 := congrArg List.length e2
    rw [List.length_map, length_take_drop _ _ _ (by omega)] at l1 l2
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact map_toU8_inj (e1.trans e2.symm)

theorem le32_inj {w1 w2 : UInt32} (h : le32 w1 = le32 w2) : w1 = w2 := by
  rw [← le_roundtrip_UInt32 w1, ← le_roundtrip_UInt32 w2]
  simp only [le32, List.cons.injEq, and_true] at h
  obtain ⟨a, b, c, d⟩ := h
  rw [a, b, c, d]

theorem toUInt32_inj {n1 n2 : Nat} (h1 : n1 < 2^32) (h2 : n2 < 2^32)
    (h : n1.toUInt32 = n2.toUInt32) : n1 = n2 := by
  have := congrArg UInt32.toNat h
  simp only [Nat.toUInt32_eq] at this
  rwa [UInt32.toNat_ofNat_of_lt' h1, UInt32.toNat_ofNat_of_lt' h2] at this

theorem uidKeyBytes_inj {ty1 eid1 ty2 eid2 : String}
    (ht1 : (utf8 ty1).length < 2^32) (ht2 : (utf8 ty2).length < 2^32)
    (h : uidKeyBytes ty1 eid1 = uidKeyBytes ty2 eid2) : ty1 = ty2 ∧ eid1 = eid2 := by
  simp only [uidKeyBytes, List.append_assoc] at h
  obtain ⟨a1, h⟩ := List.append_inj h (by simp [le32])
  have la := toUInt32_inj ht1 ht2 (le32_inj a1)
  obtain ⟨a2, h⟩ := List.append_inj h la
  obtain ⟨a3, h⟩ := List.append_inj h (by simp [le32])
  exact ⟨utf8_inj a2, utf8_inj h⟩

theorem readU32_toNat_lt (b : ByteArray) (o : Nat) : (readU32 b o).toNat < 2^32 :=
  UInt32.toNat_lt _

/-- `key_str_eq` (`str_eq` for the keys of `rec_eq`) on two addresses holding strings
    decides their equality. -/
theorem key_str_eq_corr (st rq li wk : alloc.vec.Vec Std.U8) (x1 x2 : Std.U32) (o1 o2 : Std.Usize)
    (s1 s2 : String) (ho1 : o1.val = x1.val % 2^30) (ho2 : o2.val = x2.val % 2^30)
    (h1 : MStrAt (Mem.ofVecs st rq li wk) (toU32 x1) s1)
    (h2 : MStrAt (Mem.ofVecs st rq li wk) (toU32 x2) s2) :
    mem.key_str_eq (segOf st rq li wk x1) o1 (segOf st rq li wk x2) o2 ⦃ b => (b = true ↔ s1 = s2) ⦄ := by
  have hb1 : o1.val < 2^30 := by rw [ho1]; exact Nat.mod_lt _ (by decide)
  have hb2 : o2.val < 2^30 := by rw [ho2]; exact Nat.mod_lt _ (by decide)
  apply WP.spec_mono (key_str_eq_spec _ _ _ _ hb1 hb2)
  intro b hb
  simp only [MStrAt, Mem.strLen, seg_ofVecs, off_toU32, size_ofVecs, ← ho1, ← ho2,
    bytesAt_toBytes] at h1 h2
  obtain ⟨r1, e1⟩ := h1
  obtain ⟨r2, e2⟩ := h2
  rw [hb (by omega) (by omega)]
  simp only [strLen, strBytes]
  constructor
  · rintro ⟨_, _, _, he⟩
    apply utf8_inj
    rw [← e1, ← e2, he]
  · rintro rfl
    have l1 := congrArg List.length e1
    have l2 := congrArg List.length e2
    rw [List.length_map, length_take_drop _ _ _ (by omega)] at l1 l2
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact map_toU8_inj (e1.trans e2.symm)

/-- `uid_eq` on two addresses holding UIDs decides the equality of their type strings and
    eids. -/
theorem uid_eq_corr (hplat : System.Platform.numBits = 64) (st rq li wk : alloc.vec.Vec Std.U8)
    (x1 x2 : Std.U32) (o1 o2 : Std.Usize) (ty1 eid1 ty2 eid2 : String)
    (ho1 : o1.val = x1.val % 2^30) (ho2 : o2.val = x2.val % 2^30)
    (h1 : MUidAt (Mem.ofVecs st rq li wk) (toU32 x1) ty1 eid1)
    (h2 : MUidAt (Mem.ofVecs st rq li wk) (toU32 x2) ty2 eid2) :
    mem.uid_eq (segOf st rq li wk x1) o1 (segOf st rq li wk x2) o2 ⦃ b =>
      (b = true ↔ ty1 = ty2 ∧ eid1 = eid2) ⦄ := by
  have hb1 : o1.val < 2^30 := by rw [ho1]; exact Nat.mod_lt _ (by decide)
  have hb2 : o2.val < 2^30 := by rw [ho2]; exact Nat.mod_lt _ (by decide)
  apply WP.spec_mono (uid_eq_spec hplat _ _ _ _ hb1 hb2)
  intro b hb
  simp only [MUidAt, Mem.uidKeyLen, Mem.uidTl, Mem.uidEl, seg_ofVecs, off_toU32, size_ofVecs,
    ← ho1, ← ho2, bytesAt_toBytes] at h1 h2
  obtain ⟨r1, t1, el1, e1⟩ := h1
  obtain ⟨r2, t2, el2, e2⟩ := h2
  have hk1 : uidKeyLen (segOf st rq li wk x1) o1.val =
      8 + uidTl (segOf st rq li wk x1) o1.val + uidEl (segOf st rq li wk x1) o1.val := rfl
  have hk2 : uidKeyLen (segOf st rq li wk x2) o2.val =
      8 + uidTl (segOf st rq li wk x2) o2.val + uidEl (segOf st rq li wk x2) o2.val := rfl
  have q1 := readU32_toNat_lt (toBytes (segOf st rq li wk x1)) (o1.val + 1)
  have q2 := readU32_toNat_lt (toBytes (segOf st rq li wk x2)) (o2.val + 1)
  have q3 := readU32_toNat_lt (toBytes (segOf st rq li wk x1))
    (o1.val + 5 + uidTl (segOf st rq li wk x1) o1.val)
  have q4 := readU32_toNat_lt (toBytes (segOf st rq li wk x2))
    (o2.val + 5 + uidTl (segOf st rq li wk x2) o2.val)
  simp only [uidTl, uidEl] at hk1 hk2 q3 q4
  rw [hb (by simp only [uidTl]; omega) (by simp only [uidTl]; omega)]
  simp only [uidKey]
  constructor
  · rintro ⟨_, _, _, he⟩
    apply uidKeyBytes_inj (by omega) (by omega)
    rw [← e1, ← e2, ← hk1, ← hk2, he]
  · rintro ⟨rfl, rfl⟩
    have l1 := congrArg List.length e1
    have l2 := congrArg List.length e2
    rw [List.length_map, length_take_drop _ _ _ (by omega)] at l1 l2
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hk1, hk2]
    exact map_toU8_inj (e1.trans e2.symm)

theorem str_eq_mcorr (st rq li wk : alloc.vec.Vec Std.U8) (x1 x2 : Std.U32) (o1 o2 : Std.Usize)
    (s1 s2 : String) (ho1 : o1.val = x1.val % 2^30) (ho2 : o2.val = x2.val % 2^30)
    (h1 : MCorr (Mem.ofVecs st rq li wk) (.prim (.string s1)) (toU32 x1))
    (h2 : MCorr (Mem.ofVecs st rq li wk) (.prim (.string s2)) (toU32 x2)) :
    mem.str_eq (segOf st rq li wk x1) o1 (segOf st rq li wk x2) o2 ⦃ b =>
      (b = true ↔ (Value.prim (.string s1)) = .prim (.string s2)) ⦄ := by
  simp only [MCorr] at h1 h2
  apply WP.spec_mono (str_eq_corr st rq li wk x1 x2 o1 o2 s1 s2 ho1 ho2 h1.2 h2.2)
  intro b hb
  rw [hb]; simp

theorem uid_eq_mcorr (hplat : System.Platform.numBits = 64) (st rq li wk : alloc.vec.Vec Std.U8)
    (x1 x2 : Std.U32) (o1 o2 : Std.Usize) (u1 u2 : EntityUID)
    (ho1 : o1.val = x1.val % 2^30) (ho2 : o2.val = x2.val % 2^30)
    (h1 : MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u1)) (toU32 x1))
    (h2 : MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u2)) (toU32 x2)) :
    mem.uid_eq (segOf st rq li wk x1) o1 (segOf st rq li wk x2) o2 ⦃ b =>
      (b = true ↔ (Value.prim (.entityUID u1)) = .prim (.entityUID u2)) ⦄ := by
  simp only [MCorr] at h1 h2
  apply WP.spec_mono (uid_eq_corr hplat st rq li wk x1 x2 o1 o2 _ _ _ _ ho1 ho2 h1.2 h2.2)
  intro b hb
  rw [hb, encName_eq_iff]
  rcases u1 with ⟨t1, e1⟩
  rcases u2 with ⟨t2, e2⟩
  simp

/-! ### Tags -/

/-- The tag at an address holding a value. -/
theorem MCorr.tag {m : Mem} : ∀ {v : Value} {a : UInt32}, MCorr m v a → m.tag a = valTag v
  | .prim (.bool _), _, h => by simp only [MCorr] at h; exact h.1
  | .prim (.int _), _, h => by simp only [MCorr] at h; exact h.1
  | .prim (.string _), _, h => by simp only [MCorr] at h; exact h.1
  | .prim (.entityUID _), _, h => by simp only [MCorr] at h; exact h.1
  | .ext (.ipaddr _), _, h => by simp only [MCorr] at h; exact h.1
  | .ext (.decimal _), _, h => by simp only [MCorr] at h; exact h.1
  | .ext (.datetime _), _, h => by simp only [MCorr] at h; exact h.1
  | .ext (.duration _), _, h => by simp only [MCorr] at h; exact h.1
  | .set (.mk _), _, h => by simp only [MCorr] at h; exact h.1
  | .record (.mk _), _, h => by simp only [MCorr] at h; exact h.1

theorem tag_ofVecs (st rq li wk : alloc.vec.Vec Std.U8) (x : Std.U32) :
    (Mem.ofVecs st rq li wk).tag (toU32 x) = readU8 (toBytes (segOf st rq li wk x)) (x.val % 2^30) := by
  simp only [Mem.tag, seg_ofVecs, off_toU32]

theorem valTag_bool {v : Value} (h : valTag v = 0) : ∃ b, v = .prim (.bool b) := by
  rcases v with ⟨p⟩ | _ | _ | ⟨x⟩
  · cases p
    · exact ⟨_, rfl⟩
    all_goals (simp only [valTag] at h; exact absurd h (by decide))
  · simp only [valTag] at h; exact absurd h (by decide)
  · simp only [valTag] at h; exact absurd h (by decide)
  · cases x <;> (simp only [valTag] at h; exact absurd h (by decide))

theorem valTag_int {v : Value} (h : valTag v = 1) : ∃ i, v = .prim (.int i) := by
  rcases v with ⟨p⟩ | _ | _ | ⟨x⟩
  · cases p
    · simp only [valTag] at h; exact absurd h (by decide)
    · exact ⟨_, rfl⟩
    all_goals (simp only [valTag] at h; exact absurd h (by decide))
  · simp only [valTag] at h; exact absurd h (by decide)
  · simp only [valTag] at h; exact absurd h (by decide)
  · cases x <;> (simp only [valTag] at h; exact absurd h (by decide))

/-- An address holding a number reads back its `Int64`. -/
theorem MCorr.num {m : Mem} {v : Value} {a : UInt32} {i : Int64} (h : MCorr m v a)
    (hi : numOf v = some i) : Mem.off a + 9 ≤ m.size a ∧ m.readInt a = i := by
  rcases v with ⟨q⟩ | _ | _ | ⟨x⟩
  all_goals (try cases q) <;> (try cases x)
  all_goals simp [numOf] at hi
  all_goals (subst hi; simp only [MCorr] at h; exact h.2)

/-- A number cell: its tag and the bits of its `Int64`. -/
theorem cellR_num {m : Mem} {v : Value} {c : prog.Cell} {i : Int64} (hi : numOf v = some i)
    (ht : toU8 c.tag = valTag v) (hp : toU64 c.pay = i.toUInt64) : CellR m v c := by
  have htv : c.tag.val = (valTag v).toNat := by rw [← ht]; rfl
  rcases v with ⟨q⟩ | _ | _ | ⟨x⟩
  all_goals (try cases q) <;> (try cases x)
  all_goals simp [numOf] at hi
  all_goals (subst hi; simp only [CellR]; exact ⟨htv, hp⟩)

/-- A cell holding a number. -/
theorem CellR.num {m : Mem} {v : Value} {c : prog.Cell} {i : Int64} (h : CellR m v c)
    (hi : numOf v = some i) : toU8 c.tag = valTag v ∧ toU64 c.pay = i.toUInt64 := by
  rcases v with ⟨q⟩ | _ | _ | ⟨x⟩
  all_goals (try cases q) <;> (try cases x)
  all_goals simp [numOf] at hi
  all_goals (subst hi; simp only [CellR] at h
             refine ⟨?_, h.2⟩
             apply UInt8.toNat_inj.mp
             simp only [valTag]; exact h.1)

/-- A cell holding a value other than a boolean or a number. -/
theorem cellR_ref {m : Mem} {v : Value} {c : prog.Cell} (hb : valTag v ≠ 0)
    (hi : isNum (valTag v) = false) :
    CellR m v c ↔ (c.pay.val < 2^32 ∧ toU8 c.tag = valTag v ∧ MCorr m v c.pay.val.toUInt32) := by
  rcases v with ⟨p⟩ | _ | _ | ⟨x⟩
  · cases p <;> simp_all [valTag, CellR]
  · simp [CellR]
  · simp [CellR]
  · cases x <;> simp_all [valTag, CellR]

theorem toU32_eq_toUInt32 (x : Std.U32) : x.val.toUInt32 = toU32 x := by
  apply UInt32.toNat_inj.mp
  rw [toU32_toNat, UInt32.toNat_ofNat_of_lt' (by simp only [UInt32.size]; scalar_tac)]

theorem toU64_hcast (i : Std.I64) : toU64 (IScalar.hcast .U64 i) = (toI64 i).toUInt64 := by
  simp only [toU64, toI64, IScalar.hcast]
  have : BitVec.signExtend UScalarTy.U64.numBits i.bv = i.bv := BitVec.signExtend_eq _
  rw [this]
  rfl

theorem toU8_TAG_BOOL : toU8 mem.TAG_BOOL = 0 := by simp [mem.TAG_BOOL]; rfl
theorem toU8_TAG_INT : toU8 mem.TAG_INT = 1 := by simp [mem.TAG_INT]; rfl

theorem toU8_TAG_DEC : toU8 mem.TAG_DEC = 7 := by simp [mem.TAG_DEC]; rfl
theorem toU8_TAG_DT : toU8 mem.TAG_DT = 8 := by simp [mem.TAG_DT]; rfl
theorem toU8_TAG_DUR : toU8 mem.TAG_DUR = 9 := by simp [mem.TAG_DUR]; rfl

/-- `mem.is_num` is `isNum`. -/
theorem is_num_eq (t : Std.U8) : mem.is_num t = ok (isNum (toU8 t)) := by
  unfold mem.is_num
  have e : ∀ c : Std.U8, (t = c) ↔ (toU8 t = toU8 c) := fun c => ⟨fun h => h ▸ rfl, toU8_inj⟩
  simp only [e, toU8_TAG_INT, toU8_TAG_DEC, toU8_TAG_DT, toU8_TAG_DUR, isNum, TAG_INT, TAG_DEC,
    TAG_DT, TAG_DUR]
  generalize toU8 t = u
  by_cases a : u = 1 <;> by_cases b : u = 7 <;> by_cases c : u = 8 <;> simp_all [beq_eq_decide]

/-! ### Reading a cell from memory -/

theorem cell_from_corr (st rq li wk : alloc.vec.Vec Std.U8) (x : Std.U32) (v : Value)
    (h : MCorr (Mem.ofVecs st rq li wk) v (toU32 x)) :
    exec.cell_from st rq li wk x ⦃ c => CellR (Mem.ofVecs st rq li wk) v c ⦄ := by
  have ht := h.tag
  rw [tag_ofVecs] at ht
  unfold exec.cell_from
  simp only [is_num_eq]
  step*
  · have htv : valTag v = 0 := by
      rw [← ht, ← o_post, ← s_post, ← t_post, ‹t = mem.TAG_BOOL›, toU8_TAG_BOOL]
    obtain ⟨b', rfl⟩ := valTag_bool htv
    have hb : b = b' := by
      simp only [MCorr, Mem.readBool, seg_ofVecs, off_toU32] at h
      rw [b_post, s_post, o_post]; exact h.2.2
    subst hb
    unfold exec.cbool
    cases b <;> simp [CellR, mem.TAG_BOOL]
  · have htv : toU8 t = valTag v := by rw [← ht, ← o_post, ← s_post, ← t_post]
    obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp (isNum_valTag.mp (htv ▸ ‹isNum (toU8 t) = true›))
    obtain ⟨hsz, hrd⟩ := h.num hi'
    simp only [Mem.readInt, seg_ofVecs, off_toU32, size_ofVecs] at hsz hrd
    have hi : toI64 i = i' := by
      rw [i_post (by rw [s_post, o_post]; exact hsz), s_post, o_post]; exact hrd
    unfold exec.cnum
    step*
    exact cellR_num hi' htv (by rw [← hi, i1_post, toU64_hcast])
  · have htv : toU8 t = valTag v := by rw [← ht, ← o_post, ← s_post, ← t_post]
    have h0 : valTag v ≠ 0 := by
      rw [← htv, ← toU8_TAG_BOOL]; intro e; exact ‹¬t = mem.TAG_BOOL› (toU8_inj e)
    have h1 : isNum (valTag v) = false := by
      rw [← htv]; simpa using ‹¬isNum (toU8 t) = true›
    unfold exec.cref
    step*
    rw [cellR_ref h0 h1]
    simp only [i_post, U32.cast_U64_val_eq, toU32_eq_toUInt32]
    exact ⟨by scalar_tac, htv, h⟩

end KernelProofs
