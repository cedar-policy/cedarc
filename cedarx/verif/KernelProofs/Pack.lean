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
import KernelProofs.Eq
import KernelProofs.Build
import KernelProofs.Step
import KernelProofs.Store

/-!
# The value packers write the Cedar values

`kernel/src/pack.rs` writes Cedar values into one segment (`pack_value_in`, `pack_set_in`,
`pack_record_in`, `pack_str`, `pack_uid`); `src/request.rs` and `src/store.rs` call them to
build the request segment and the store segment.

* `VR v pv` relates an erased Cedar value `v` (`InstrSem.erase`) to the packer argument `pv`,
  and `RR kvs fs` the fields of a record (`VR.record_iff`).
* `Holds seg b v a`: `a` holds `v` (`OCorr`) in every memory whose segment `seg` is `b`. The
  packers only know their own segment; `Holds` is the statement that does not depend on the
  other three. `Holds.extend`: appending to the segment keeps it. `pack_set_in` runs `dedup_sum` on
  the memory with `buf` as all four segments, which is one instance.
* `Packed seg buf buf' v a`: `buf'` is `buf` followed by more bytes, `a` is
  `seg * 2^30 + o` with `buf.length ≤ o < buf'.length`, `buf'.length ≤ 2^30`, and
  `Holds seg buf' v a`. For a scalar `o = buf.length`; a set or a record is written after its
  elements or fields, so its offset is the length after them, not `buf.length`.
* `pack_value_in_ok`: on `ok (.Ok a, buf', st')`, `st' = st` and `Packed seg buf buf' v a`, for
  `VR v pv` and `Canonical v`. By induction on `VR`, with the unfolding equations of the
  `partial_fixpoint` definitions; the loops by induction on the remaining iterations. These are
  partial-correctness statements: they say nothing when the packer fails or returns `Err`.
* `request_spec`: the four calls of `PackedRequest::repack` give `ReqR`, the request fields of
  `EnvR` (`envR_of_reqR` adds the literal clause).
* `pack_store_spec`, `storeR_of_pack`: the calls of `Store::new` give the attribute and tag
  part of `StoreR`; the index part (`entity`, `attrs`, `tags`, `is_ancestor`) is the
  hypothesis `IndexR`, which Index.lean proves for the kernel's `SortedIndex`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace KernelProofs.Pack

/-- `omega`, after unfolding `Vec.length`. -/
macro "vomega" : tactic => `(tactic| (try simp only [alloc.vec.Vec.length] at *) <;> omega)

/-! ### Results -/

theorem mul_ok {ty} {x y z : UScalar ty} (h : x * y = ok z) : z.val = x.val * y.val := by
  have := UScalar.mul_equiv x y
  have e : x * y = UScalar.mul x y := rfl
  rw [← e, h] at this; simp at this; exact this.2.1

theorem seg_max_eq : mem.SEG_MAX = ok 1073741824#usize := by
  obtain ⟨x, hx, hv⟩ := of_spec seg_max_spec
  rw [hx]; congr 1; apply UScalar.eq_of_val_eq; rw [hv]; rfl

/-! ### Segments -/

/-- `m` with segment `s` replaced by `b`. -/
def _root_.KernelProofs.Mem.put (m : Mem) (s : Nat) (b : ByteArray) : Mem :=
  if s = 0 then { m with st := b } else if s = 1 then { m with rq := b }
  else if s = 2 then { m with li := b } else { m with wk := b }

/-- Segment `s` of `m` is `b`. -/
def SegIs (m : Mem) (s : Nat) (b : ByteArray) : Prop :=
  ∀ x : UInt32, x.toNat / 2^30 = s → m.seg x = b

theorem div30_lt (x : UInt32) : x.toNat / 2^30 < 4 := by
  have := x.toNat_lt; omega

theorem seg_put (m : Mem) {s : Nat} (b : ByteArray) (hs : s < 4) (x : UInt32) :
    (m.put s b).seg x = if x.toNat / 2^30 = s then b else m.seg x := by
  have := div30_lt x
  unfold Mem.put Mem.seg
  generalize x.toNat / 2^30 = k at this ⊢
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> simp

theorem segIs_put (m : Mem) {s : Nat} (b : ByteArray) (hs : s < 4) : SegIs (m.put s b) s b := by
  intro x hx; simp only [seg_put _ _ hs, hx, ↓reduceIte]

/-- The value `v` is held at `a` in every memory whose segment `s` is `b`. -/
def Holds (s : Nat) (b : ByteArray) (v : Value) (a : UInt32) : Prop :=
  ∀ m, SegIs m s b → OCorr m v a

/-- Appending to the segment keeps `Holds`. -/
theorem Holds.extend {s : Nat} {b b' : ByteArray} {v : Value} {a : UInt32} (hs : s < 4)
    (h : Holds s b v a) (he : BExt b b') : Holds s b' v a := by
  intro m hm
  apply (h (m.put s b) (segIs_put m b hs)).extend
  intro x
  rw [seg_put _ _ hs]
  split
  · rename_i hx; rw [hm x hx]; exact he
  · exact List.prefix_refl _

theorem bext_toBytes {b b' : alloc.vec.Vec Std.U8} {xs : List Std.U8} (h : b'.val = b.val ++ xs) :
    BExt (toBytes b) (toBytes b') :=
  ⟨xs.map toU8, by simp [toBytes, h]⟩

theorem Holds.app {s : Nat} {b b' : alloc.vec.Vec Std.U8} {xs : List Std.U8} {v : Value}
    {a : UInt32} (hs : s < 4) (h : Holds s (toBytes b) v a) (he : b'.val = b.val ++ xs) :
    Holds s (toBytes b') v a :=
  h.extend hs (bext_toBytes he)

/-- The segment, the offset and the size at an address `s * 2^30 + o`. -/
theorem at_addr {m : Mem} {s o : Nat} {b : alloc.vec.Vec Std.U8} {a : Std.U32}
    (hm : SegIs m s (toBytes b)) (ha : a.val = s * 2^30 + o) (ho : o < 2^30) :
    m.seg (toU32 a) = toBytes b ∧ Mem.off (toU32 a) = o ∧ m.size (toU32 a) = b.length := by
  have hd : (toU32 a).toNat / 2^30 = s := by rw [toU32_toNat, ha]; omega
  have hseg := hm _ hd
  refine ⟨hseg, ?_, ?_⟩
  · rw [off_toU32, ha]; omega
  · simp only [Mem.size, hseg, toBytes_size]

/-! ### `room` and `next_addr` -/

theorem room_true {buf : alloc.vec.Vec Std.U8} {n : Std.Usize} (h : pack.room buf n = ok true) :
    buf.length + n.val ≤ 2^30 := by
  unfold pack.room at h
  rw [seg_max_eq] at h
  simp only [bind_ok] at h
  split at h
  · rename_i hle
    obtain ⟨i3, h3, h⟩ := bind_eq_ok.mp h
    have := sub_ok h3
    have := ok_inj h
    simp at this hle
    simp at *
    omega
  · simp at h

theorem shl_spec (seg : Std.U32) (hs : seg.val < 4) :
    seg <<< mem.SEG_SHIFT ⦃ r => r.val = seg.val * 2^30 ⦄ := by
  simp only [mem.SEG_SHIFT]
  step*

theorem next_addr_ok {buf : alloc.vec.Vec Std.U8} {seg a : Std.U32} (hs : seg.val < 4)
    (hl : buf.length < 2^30) (h : pack.next_addr buf seg = ok a) :
    a.val = seg.val * 2^30 + buf.length := by
  refine ok_of_spec (P := fun r : Std.U32 => r.val = seg.val * 2^30 + buf.length) ?_ h
  unfold pack.next_addr
  step with shl_spec seg hs as ⟨i, hi⟩
  step*
  rw [UScalar.val_or, hi, i2_post, UScalar.cast_val_eq]
  simp only [alloc.vec.Vec.len_val, UScalarTy.numBits]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hl]

/-! ### Appending bytes -/

theorem extend_spec (v s : alloc.vec.Vec Std.U8) (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v (alloc.vec.Vec.deref s) ⦃ v' =>
      v'.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left_of_eq_true (eq_true (by simpa [alloc.vec.Vec.deref] using h))]
  apply WP.spec_bind (List.clone_spec (fun x _ => rfl))
  rintro l ⟨hl, -⟩
  simp [hl, alloc.vec.Vec.deref]

theorem push_lstr_spec (buf s : alloc.vec.Vec Std.U8) (hs : s.length < 2^32)
    (h : buf.length + 4 + s.length ≤ Usize.max) :
    pack.push_lstr buf s ⦃ buf' => ∃ ys w, buf'.val = buf.val ++ ys ++ s.val ∧
      ys.map toU8 = le32 w ∧ w.toNat = s.length ⦄ := by
  unfold pack.push_lstr
  step as ⟨i1, hi1⟩
  step with push_u32_spec buf i1 (by omega) as ⟨buf1, ys, h1, hy⟩
  have hyl : ys.length = 4 := by
    have := congrArg List.length hy; simpa [le32] using this
  step with extend_spec buf1 s (by simp only [alloc.vec.Vec.length, h1, List.length_append] at h ⊢; omega) as ⟨buf2, h2⟩
  refine ⟨ys, toU32 i1, by rw [h2, h1], hy, ?_⟩
  rw [hi1, toU32_cast_len (by simpa using hs)]
  simp

/-! ### Strings and UIDs -/

theorem pack_str_ok (hplat : System.Platform.numBits = 64) {buf s buf' : alloc.vec.Vec Std.U8}
    {seg a : Std.U32} (hs : seg.val < 4)
    (h : pack.pack_str buf seg s = ok (.Ok a, buf')) :
    a.val = seg.val * 2^30 + buf.length ∧ buf.length + 5 + s.length ≤ 2^30 ∧
    ∃ ys w, buf'.val = buf.val ++ (mem.TAG_STR :: (ys ++ s.val)) ∧ ys.map toU8 = le32 w ∧
      w.toNat = s.length := by
  have hU := usize_max_ge hplat
  unfold pack.pack_str at h
  rw [seg_max_eq] at h
  simp only [bind_ok] at h
  split at h
  · simp at h
  rename_i hle
  obtain ⟨i3, h3, h⟩ := bind_eq_ok.mp h
  have e3 := add_ok h3
  obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
  split at h
  swap
  · simp at h
  subst b
  have hr := room_true hb
  rw [e3] at hr
  simp only [alloc.vec.Vec.len_val, UScalar.ofNatCore_val_eq] at hr hle
  obtain ⟨a', ha, h⟩ := bind_eq_ok.mp h
  have ha' := next_addr_ok hs (by vomega) ha
  obtain ⟨buf1, hb1, h⟩ := bind_eq_ok.mp h
  have h1 := push_ok hb1
  obtain ⟨buf2, hb2, h⟩ := bind_eq_ok.mp h
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hl1 : buf1.length = buf.length + 1 := by
    simp only [alloc.vec.Vec.length, h1, List.length_append, List.length_singleton]
  have := ok_of_spec (push_lstr_spec buf1 s (by omega) (by omega)) hb2
  obtain ⟨ys, w, e, hy, hw⟩ := this
  refine ⟨ha', by omega, ys, w, by rw [e, h1]; simp, hy, hw⟩

theorem pack_uid_ok (hplat : System.Platform.numBits = 64) {buf ty eid buf' : alloc.vec.Vec Std.U8}
    {seg a : Std.U32} (hs : seg.val < 4)
    (h : pack.pack_uid buf seg ty eid = ok (.Ok a, buf')) :
    a.val = seg.val * 2^30 + buf.length ∧ buf.length + 9 + ty.length + eid.length ≤ 2^30 ∧
    ∃ ys1 w1 ys2 w2, buf'.val = buf.val ++ (mem.TAG_UID :: (ys1 ++ ty.val ++ ys2 ++ eid.val)) ∧
      ys1.map toU8 = le32 w1 ∧ w1.toNat = ty.length ∧
      ys2.map toU8 = le32 w2 ∧ w2.toNat = eid.length := by
  have hU := usize_max_ge hplat
  unfold pack.pack_uid at h
  rw [seg_max_eq] at h
  simp only [bind_ok] at h
  split at h
  · simp at h
  rename_i hle1
  split at h
  · simp at h
  rename_i hle2
  obtain ⟨i4, h4, h⟩ := bind_eq_ok.mp h
  have e4 := add_ok h4
  obtain ⟨i6, h6, h⟩ := bind_eq_ok.mp h
  have e6 := add_ok h6
  obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
  split at h
  swap
  · simp at h
  subst b
  have hr := room_true hb
  rw [e6, e4] at hr
  simp only [alloc.vec.Vec.len_val, UScalar.ofNatCore_val_eq] at hr hle1 hle2
  obtain ⟨a', ha, h⟩ := bind_eq_ok.mp h
  have ha' := next_addr_ok hs (by vomega) ha
  obtain ⟨buf1, hb1, h⟩ := bind_eq_ok.mp h
  have h1 := push_ok hb1
  obtain ⟨buf2, hb2, h⟩ := bind_eq_ok.mp h
  obtain ⟨buf3, hb3, h⟩ := bind_eq_ok.mp h
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hl1 : buf1.length = buf.length + 1 := by
    simp only [alloc.vec.Vec.length, h1, List.length_append, List.length_singleton]
  obtain ⟨ys1, w1, e2, hy1, hw1⟩ := ok_of_spec (push_lstr_spec buf1 ty (by omega) (by omega)) hb2
  have hy1l : ys1.length = 4 := by
    have := congrArg List.length hy1; simpa [le32] using this
  have hl2 : buf2.length = buf.length + 5 + ty.length := by
    simp only [alloc.vec.Vec.length, e2, List.length_append] at hl1 ⊢; rw [hy1l]; omega
  obtain ⟨ys2, w2, e3, hy2, hw2⟩ := ok_of_spec (push_lstr_spec buf2 eid (by omega) (by omega)) hb3
  refine ⟨ha', by omega, ys1, w1, ys2, w2, by rw [e3, e2, h1]; simp, hy1, hw1, hy2, hw2⟩

/-! ### Reading what was appended -/

section Read
variable {buf buf' : alloc.vec.Vec Std.U8} {xs : List Std.U8} (h : buf'.val = buf.val ++ xs)
include h

theorem bytesAt_app (j n : Nat) :
    bytesAt (toBytes buf') (buf.length + j) n = ((xs.map toU8).drop j).take n := by
  rw [bytesAt_toBytes, h, List.drop_append, List.drop_of_length_le (by simp)]
  simp [List.map_drop, List.map_take]

theorem get!_app {j : Nat} (hj : j < xs.length) :
    (toBytes buf').get! (buf.length + j) = (xs.map toU8)[j]! :=
  get!_toBytes_append' h hj

theorem readU8_app {j : Nat} (hj : j < xs.length) :
    readU8 (toBytes buf') (buf.length + j) = (xs.map toU8)[j]! :=
  get!_toBytes_append' h hj

theorem readU32_app {j : Nat} {w : UInt32} (hj : j + 4 ≤ xs.length)
    (hw : ((xs.map toU8).drop j).take 4 = le32 w) :
    readU32 (toBytes buf') (buf.length + j) = w := by
  apply readU32_of_get!
  intro k hk
  rw [Nat.add_assoc, get!_app h (by omega), ← hw]
  rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)]
  simp

theorem readU64_app {j : Nat} {w : UInt64} (hj : j + 8 ≤ xs.length)
    (hw : ((xs.map toU8).drop j).take 8 = le64 w) :
    readU64 (toBytes buf') (buf.length + j) = w := by
  apply readU64_of_get!
  intro k hk
  rw [Nat.add_assoc, get!_app h (by omega), ← hw]
  rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)]
  simp

theorem length_app : buf'.length = buf.length + xs.length := by
  simp [alloc.vec.Vec.length, h]

theorem readU8_app0 (hj : 0 < xs.length) :
    readU8 (toBytes buf') buf.length = (xs.map toU8)[0]! := readU8_app h (j := 0) hj

end Read

theorem drop_cons_append {α} (x : α) (l1 l2 : List α) (n : Nat) (hn : n = 1 + l1.length) :
    (x :: (l1 ++ l2)).drop n = l2 := by
  subst hn; rw [Nat.add_comm]; simp

theorem toUInt32_of_toNat {w : UInt32} {n : Nat} (h : n = w.toNat) : n.toUInt32 = w := by
  subst h; simp

/-! ### Strings and UIDs in memory -/

theorem holds_str {buf buf' s : alloc.vec.Vec Std.U8} {ys : List Std.U8} {w : UInt32} {seg : Nat}
    {a : Std.U32} {str : String} (ha : a.val = seg * 2^30 + buf.length) (hl : buf.length < 2^30)
    (h : buf'.val = buf.val ++ (mem.TAG_STR :: (ys ++ s.val))) (hy : ys.map toU8 = le32 w)
    (hw : w.toNat = s.length) (hs : s.val.map toU8 = utf8 str) :
    Holds seg (toBytes buf') (.prim (.string str)) (toU32 a) := by
  intro m hm
  obtain ⟨hg, ho, hz⟩ := at_addr hm ha hl
  have hsl : (utf8 str).length = s.length := by rw [← hs]; simp
  have hlen := length_app h
  have hL : (mem.TAG_STR :: (ys ++ s.val)).map toU8 = toU8 mem.TAG_STR :: (le32 w ++ utf8 str) := by
    simp [hy, hs]
  have hyl : ys.length = 4 := by
    have := congrArg List.length hy; simpa [le32] using this
  have hr : readU32 (toBytes buf') (buf.length + 1) = w :=
    readU32_app h (by simp; omega) (by rw [hL]; exact List.take_left' (le32_length w))
  simp only [OCorr, MCorr, MStrAt, Mem.tag, Mem.strLen]
  rw [hg, ho, hz, hr]
  refine ⟨?_, ?_, ?_⟩
  · rw [readU8_app0 h (by simp), hL]; exact toU8_TAG_STR
  · simp only [List.length_cons, List.length_append, hyl] at hlen; rw [hlen, hw]; vomega
  · rw [bytesAt_app h, hL, hw, ← hsl, List.drop_succ_cons, List.drop_left' (le32_length w)]
    exact List.take_length

theorem holds_uid {buf buf' ty eid : alloc.vec.Vec Std.U8} {ys1 ys2 : List Std.U8} {w1 w2 : UInt32}
    {seg : Nat} {a : Std.U32} {u : EntityUID} (ha : a.val = seg * 2^30 + buf.length)
    (hl : buf.length < 2^30)
    (h : buf'.val = buf.val ++ (mem.TAG_UID :: (ys1 ++ ty.val ++ ys2 ++ eid.val)))
    (hy1 : ys1.map toU8 = le32 w1) (hw1 : w1.toNat = ty.length)
    (hy2 : ys2.map toU8 = le32 w2) (hw2 : w2.toNat = eid.length)
    (ht : ty.val.map toU8 = utf8 (encName u.ty)) (he : eid.val.map toU8 = utf8 u.eid) :
    Holds seg (toBytes buf') (.prim (.entityUID u)) (toU32 a) := by
  intro m hm
  obtain ⟨hg, ho, hz⟩ := at_addr hm ha hl
  have htl : (utf8 (encName u.ty)).length = ty.length := by rw [← ht]; simp
  have hel : (utf8 u.eid).length = eid.length := by rw [← he]; simp
  have hlen := length_app h
  have hy1l : ys1.length = 4 := by
    have := congrArg List.length hy1; simpa [le32] using this
  have hy2l : ys2.length = 4 := by
    have := congrArg List.length hy2; simpa [le32] using this
  have hK : (ys1 ++ ty.val ++ ys2 ++ eid.val).map toU8 = uidKeyBytes (encName u.ty) u.eid := by
    simp only [List.map_append, hy1, hy2, ht, he, uidKeyBytes]
    rw [toUInt32_of_toNat (htl.trans hw1.symm), toUInt32_of_toNat (hel.trans hw2.symm)]
  have hL : (mem.TAG_UID :: (ys1 ++ ty.val ++ ys2 ++ eid.val)).map toU8 =
      toU8 mem.TAG_UID :: uidKeyBytes (encName u.ty) u.eid := by
    rw [List.map_cons, hK]
  have hkl : (uidKeyBytes (encName u.ty) u.eid).length = 8 + ty.length + eid.length := by
    simp [uidKeyBytes, le32_length, htl, hel]; omega
  have hr1 : readU32 (toBytes buf') (buf.length + 1) = w1 :=
    readU32_app h (by simp; omega) (by
      rw [hL, List.drop_succ_cons, List.drop_zero, uidKeyBytes, List.append_assoc, List.append_assoc,
        toUInt32_of_toNat (htl.trans hw1.symm)]
      exact List.take_left' (le32_length w1))
  have hr2 : readU32 (toBytes buf') (buf.length + 5 + ty.length) = w2 := by
    rw [Nat.add_assoc]
    refine readU32_app h (by simp; omega) ?_
    rw [hL, uidKeyBytes, show ∀ (A B C D : List UInt8), A ++ B ++ C ++ D = (A ++ B) ++ (C ++ D)
      by intros; simp, drop_cons_append _ _ _ _ (by simp [le32_length, htl]; omega),
      toUInt32_of_toNat (hel.trans hw2.symm)]
    exact List.take_left' (le32_length w2)
  simp only [OCorr, MCorr, MUidAt, Mem.tag, Mem.uidKeyLen, Mem.uidTl, Mem.uidEl]
  rw [hg, ho, hz, hr1, hw1, hr2, hw2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [readU8_app0 h (by simp), hL]; exact toU8_TAG_UID
  · simp only [List.length_cons, List.length_append, hy1l, hy2l] at hlen; rw [hlen]; vomega
  · exact htl.symm
  · exact hel.symm
  · rw [bytesAt_app h, hL, List.drop_succ_cons, List.drop_zero, ← hkl]
    exact List.take_length

/-! ### Overwriting bytes -/

theorem wr_u32_spec (buf : alloc.vec.Vec Std.U8) (o : Std.Usize) (x : Std.U32) {P Z Q : List Std.U8}
    (hb : buf.val = P ++ Z ++ Q) (hP : P.length = o.val) (hZ : Z.length = 4) :
    pack.wr_u32 buf o x ⦃ buf' => ∃ ys, buf'.val = P ++ ys ++ Q ∧ ys.map toU8 = le32 (toU32 x) ⦄ := by
  have hl : buf.length = o.val + 4 + Q.length := by simp [alloc.vec.Vec.length, hb, hP, hZ]; omega
  have hmx : o.val + 4 ≤ Usize.max := by have := buf.len_ineq; simp [alloc.vec.Vec.length] at hl; omega
  unfold pack.wr_u32
  step as ⟨i, _, hi⟩
  step as ⟨_, bk0, _, hbk0⟩
  subst hbk0
  step as ⟨i1, hi1⟩
  step as ⟨i2, _, hi2⟩
  step as ⟨i3, _, hi3⟩
  step as ⟨o1, ho1⟩
  step as ⟨_, bk1, _, hbk1⟩
  subst hbk1
  step as ⟨i5, hi5⟩
  step as ⟨i6, _, hi6⟩
  step as ⟨i7, _, hi7⟩
  step as ⟨o2, ho2⟩
  step as ⟨_, bk2, _, hbk2⟩
  subst hbk2
  step as ⟨i9, hi9⟩
  step as ⟨i10, _, hi10⟩
  step as ⟨i11, _, hi11⟩
  step as ⟨o3, ho3⟩
  step as ⟨_, bk3, _, hbk3⟩
  subst hbk3
  step as ⟨i13, hi13⟩
  refine ⟨[i1, i5, i9, i13], ?_, ?_⟩
  · simp only [alloc.vec.Vec.set_val_eq, hb, ho1, ho2, ho3, ← hP]
    match Z, hZ with
    | [z0, z1, z2, z3], _ =>
      simp [List.append_assoc]
  · simp only [List.map, le32, List.cons.injEq, and_true]
    have e1 : i1.bv = i.bv.setWidth 8 := by rw [hi1]; rfl
    have e5 : i5.bv = i3.bv.setWidth 8 := by rw [hi5]; rfl
    have e9 : i9.bv = i7.bv.setWidth 8 := by rw [hi9]; rfl
    have e13 : i13.bv = i11.bv.setWidth 8 := by rw [hi13]; rfl
    have c : (255#u32 : Std.U32).bv = 255#32 := rfl
    rw [c] at hi hi3 hi7 hi11
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toBitVec_inj.mp <;>
      simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight] <;>
      show _ = BitVec.setWidth 8 _
    · show i1.bv = x.bv.setWidth 8
      exact (e1.trans (congrArg _ hi)).trans (by byte_eq)
    · show i5.bv = (x.bv >>> (8 % 32)).setWidth 8
      exact (e5.trans (congrArg _ (hi3.trans (congrArg (· &&& 255#32) hi2)))).trans (by byte_eq)
    · show i9.bv = (x.bv >>> (16 % 32)).setWidth 8
      exact (e9.trans (congrArg _ (hi7.trans (congrArg (· &&& 255#32) hi6)))).trans (by byte_eq)
    · show i13.bv = (x.bv >>> (24 % 32)).setWidth 8
      exact (e13.trans (congrArg _ (hi11.trans (congrArg (· &&& 255#32) hi10)))).trans
        (by byte_eq)

theorem length_flatMap_le32 (l : List Std.U32) :
    (l.flatMap (fun w => le32 (toU32 w))).length = 4 * l.length :=
  length_flatMap_block _ 4 (fun _ => rfl) l

theorem wr_words_loop_spec (o : Std.Usize) (ws : alloc.vec.Vec Std.U32) (b n : Std.Usize)
    (hbn : b.val + n.val ≤ ws.length) :
    ∀ (i : Std.Usize) (buf : alloc.vec.Vec Std.U8) (P W R : List Std.U8), i.val ≤ n.val →
      buf.val = P ++ W ++ R → P.length = o.val →
      W.map toU8 = ((ws.val.drop b.val).take i.val).flatMap (fun w => le32 (toU32 w)) →
      4 * (n.val - i.val) ≤ R.length →
      pack.wr_words_loop buf o ws b n i ⦃ buf' => ∃ W', buf'.val = P ++ W' ++ R.drop (4 * (n.val - i.val)) ∧
        W'.map toU8 = ((ws.val.drop b.val).take n.val).flatMap (fun w => le32 (toU32 w)) ⦄ := by
  intro i
  induction hk : n.val - i.val generalizing i with
  | zero =>
    intro buf P W R hi hb hP hW hR
    rw [pack.wr_words_loop]
    have : ¬ (i < n) := by scalar_tac
    simp only [this, ite_false, WP.spec_ok]
    have hin : i.val = n.val := by omega
    exact ⟨W, by simp [hb], by rw [hW, hin]⟩
  | succ k ih =>
    intro buf P W R hi hb hP hW hR
    rw [pack.wr_words_loop]
    have hlt : i < n := by scalar_tac
    simp only [hlt, ite_true]
    have hWl : W.length = 4 * i.val := by
      have := congrArg List.length hW
      rw [List.length_map, length_flatMap_le32, List.length_take, List.length_drop] at this
      simp only [alloc.vec.Vec.length] at hbn; rw [this]; congr 1; omega
    have hbl : buf.length = o.val + 4 * i.val + R.length := by
      simp [alloc.vec.Vec.length, hb, hP, hWl]; omega
    have hmx := buf.len_ineq
    simp only [alloc.vec.Vec.length] at hbl
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨w, hw⟩
    obtain ⟨Z, R', hR'⟩ : ∃ Z R', R = Z ++ R' ∧ Z.length = 4 :=
      ⟨R.take 4, R.drop 4, (List.take_append_drop _ _).symm, by simp; omega⟩
    obtain ⟨rfl, hZ⟩ := hR'
    step with wr_u32_spec buf i2 w (P := P ++ W) (Z := Z) (Q := R') (by rw [hb]; simp)
      (by simp [hP, hWl, hi2, hi1]) hZ as ⟨buf1, ys, hb1, hys⟩
    step as ⟨i5, hi5⟩
    have hys_l : ys.length = 4 := by
      have := congrArg List.length hys; simpa [le32] using this
    apply WP.spec_mono (ih i5 (by omega) buf1 P (W ++ ys) R' (by omega) (by rw [hb1]; simp) hP ?_
      (by simp at hR; omega))
    · rintro buf2 ⟨W', h2, h2'⟩
      refine ⟨W', ?_, h2'⟩
      rw [h2, List.drop_append, List.drop_of_length_le (show Z.length ≤ 4 * (k + 1) by omega),
        List.nil_append, hZ, show 4 * (k + 1) - 4 = 4 * k by omega]
    · rw [List.map_append, hW, hys, hi5, List.take_add_one, List.flatMap_append]
      congr 1
      rw [List.getElem?_drop, List.getElem?_eq_getElem (by simp only [alloc.vec.Vec.length] at hbn; omega)]
      simp [hw, hi3]

theorem wr_words_spec (buf : alloc.vec.Vec Std.U8) (o : Std.Usize) (ws : alloc.vec.Vec Std.U32)
    (b n : Std.Usize) (hbn : b.val + n.val ≤ ws.length) {P R : List Std.U8}
    (hb : buf.val = P ++ R) (hP : P.length = o.val) (hR : 4 * n.val ≤ R.length) :
    pack.wr_words buf o ws b n ⦃ buf' => ∃ W', buf'.val = P ++ W' ++ R.drop (4 * n.val) ∧
      W'.map toU8 = ((ws.val.drop b.val).take n.val).flatMap (fun w => le32 (toU32 w)) ⦄ := by
  unfold pack.wr_words
  have := wr_words_loop_spec o ws b n hbn 0#usize buf P [] R (by simp) (by simp [hb]) hP (by simp)
    (by simpa using hR)
  simpa using this

theorem grow_spec (buf : alloc.vec.Vec Std.U8) (n : Std.Usize) (h : buf.length + n.val ≤ Usize.max) :
    pack.grow buf n ⦃ o buf1 => o.val = buf.length ∧
      buf1.val = buf.val ++ List.replicate n.val 0#u8 ⦄ := by
  unfold pack.grow
  step as ⟨i, hi⟩
  step with alloc.vec.Vec.resize_spec core.clone.CloneU8 buf i 0#u8 rfl as ⟨buf1, hb1⟩
  refine ⟨by simp, ?_⟩
  rw [hb1, List.resize]
  simp only [ge_iff_le, Nat.zero_le, ↓reduceIte, alloc.vec.Vec.len_val] at hi ⊢
  rw [List.take_of_length_le (by simp only [alloc.vec.Vec.length] at hi; omega), hi]
  congr 2; simp [alloc.vec.Vec.length]

/-! ### `dedup` keeps elements of its input -/

theorem dedup_loop_sub (st rq li wk : alloc.vec.Vec Std.U8) (orig : List Std.U32) (n : Std.Usize) :
    ∀ (i : Std.Usize) (refs : alloc.vec.Vec Std.U32) (kept : Std.Usize) refs' kept',
      (∀ x ∈ refs.val, x ∈ orig) →
      mem.dedup_loop st rq li wk refs n kept i = ok (refs', kept') → ∀ x ∈ refs'.val, x ∈ orig := by
  intro i
  induction hk : n.val - i.val generalizing i with
  | zero =>
    intro refs kept refs' kept' hs h
    rw [mem.dedup_loop] at h
    have : ¬ (i < n) := by scalar_tac
    simp only [this, ite_false] at h
    cases ok_inj h; exact hs
  | succ k ih =>
    intro refs kept refs' kept' hs h
    rw [mem.dedup_loop] at h
    have hlt : i < n := by scalar_tac
    simp only [hlt, ite_true] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    have hrm : r ∈ refs.val := List.mem_of_getElem? (idx_ok hr)
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨refs1, kept1⟩, h1, h⟩ := bind_eq_ok.mp h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
    have e1 := add_ok hi1
    refine ih i1 (by simp at e1; omega) refs1 kept1 refs' kept' ?_ h
    split at h1
    · cases ok_inj h1; exact hs
    · obtain ⟨⟨y, back⟩, hy, h1⟩ := bind_eq_ok.mp h1
      obtain ⟨kept2, -, h1⟩ := bind_eq_ok.mp h1
      cases ok_inj h1
      obtain ⟨-, hback⟩ := idx_mut_ok hy
      simp only at hback
      subst hback
      intro x hx
      simp only [alloc.vec.Vec.set_val_eq] at hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hs x hx
      · exact hs x hrm

theorem dedup_sub (st rq li wk : alloc.vec.Vec Std.U8) {refs refs' : alloc.vec.Vec Std.U32}
    (h : mem.dedup st rq li wk refs = ok refs') : ∀ x ∈ refs'.val, x ∈ refs.val := by
  unfold mem.dedup at h
  obtain ⟨⟨refs1, kept⟩, h1, h⟩ := bind_eq_ok.mp h
  have hs := dedup_loop_sub st rq li wk refs.val _ 0#usize refs 0#usize refs1 kept (fun _ hx => hx) h1
  have := ok_of_spec (alloc.vec.Vec.truncate_spec alloc.alloc.Global refs1 kept) h
  intro x hx
  rw [this] at hx
  exact hs x (List.mem_of_mem_take hx)

/-! ### `dedup_sum`: `dedup` that compares only values with the same number

`mem.value_sum` reads a number from a value (`valueSum`) that equal values share, so
`seen_sum` skips the `ref_eq` of two values whose numbers differ. `dedup_sum_spec` has the
statement of `dedup_spec`. -/

/-- The number `mem.scalar_sum` reads at an address holding `v`. -/
def scalarSum : Value → UInt64
  | .prim (.int i) => i.toUInt64
  | .ext (.decimal d) => d.toUInt64
  | .ext (.datetime d) => d.val.toUInt64
  | .ext (.duration d) => d.val.toUInt64
  | .prim (.string s) => (utf8 s).length.toUInt64
  | .prim (.entityUID u) => (8 + (utf8 (encName u.ty)).length + (utf8 u.eid).length).toUInt64
  | .set (.mk vs) => vs.length.toUInt64
  | .record (.mk kvs) => kvs.length.toUInt64
  | _ => 0

/-- The number `mem.value_sum` reads at an address holding `v`: `scalarSum` of the value of
    the first field of a record with fields, `scalarSum v` otherwise. -/
def valueSum : Value → UInt64
  | .record (.mk ((_, v) :: _)) => scalarSum v
  | v => scalarSum v

theorem toU64_of_val {x : Std.U64} {n : Nat} (h : x.val = n) : toU64 x = n.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have hx : x.val < 2^64 := by scalar_tac
  have hs : UInt64.size = 2^64 := rfl
  rw [toU64_toNat, h, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by omega)]

theorem length_bytesAt {b : ByteArray} {p n : Nat} (h : p + n ≤ b.size) :
    (bytesAt b p n).length = n := by
  simp only [bytesAt, List.length_take, List.length_drop, Array.length_toList,
    ByteArray.size] at h ⊢
  omega

theorem scalarSum_num {v : Value} {i : Int64} (hi : numOf v = some i) :
    scalarSum v = i.toUInt64 := by
  rcases v with ⟨q⟩ | _ | _ | ⟨x⟩
  all_goals (try cases q) <;> (try cases x)
  all_goals simp [numOf] at hi
  all_goals (subst hi; rfl)

theorem valueSum_of_ne {v : Value} (h : valTag v ≠ TAG_REC) : valueSum v = scalarSum v := by
  rcases v with ⟨q⟩ | _ | ⟨⟨kvs⟩⟩ | ⟨x⟩
  · rfl
  · rfl
  · exact absurd rfl h
  · rfl

section DedupSum
variable (st rq li wk : alloc.vec.Vec Std.U8)

theorem scalar_sum_corr (hplat : System.Platform.numBits = 64) {v : Value} {a : Std.U32}
    {o : Std.Usize} (ho : o.val = a.val % 2^30)
    (hv : OCorr (Mem.ofVecs st rq li wk) v (toU32 a)) :
    mem.scalar_sum (segOf st rq li wk a) o ⦃ h => toU64 h = scalarSum v ⦄ := by
  have ht := hv.tag
  rw [tag_ofVecs] at ht
  have hm := hv.mcorr
  have ho30 : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
  unfold mem.scalar_sum
  step as ⟨t, htt, _⟩
  have htv : toU8 t = valTag v := by rw [htt, ho]; exact ht
  simp only [is_num_eq, bind_ok]
  rw [htv]
  by_cases hnum : isNum (valTag v) = true
  · rw [ite_eq_left hnum]
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (isNum_valTag.mp hnum)
    obtain ⟨hsz, hrd⟩ := hm.num hi
    simp only [Mem.readInt, seg_ofVecs, off_toU32, size_ofVecs, readI64] at hsz hrd
    step as ⟨p, hp⟩
    step as ⟨r, hr, _⟩
    have e := hr (by omega)
    rw [e, hp, ho, scalarSum_num hi, ← hrd]
    rfl
  rw [ite_eq_right hnum]
  rcases v with ⟨⟨b1⟩ | ⟨i1⟩ | ⟨s1⟩ | ⟨u1⟩⟩ | ⟨⟨vs⟩⟩ | ⟨⟨kvs⟩⟩ | ⟨x⟩
  · -- booleans
    have e : t = mem.TAG_BOOL := toU8_inj (htv.trans toU8_TAG_BOOL.symm)
    subst e
    simp [mem.TAG_BOOL, mem.TAG_UID, mem.TAG_STR, mem.TAG_SET, mem.TAG_REC, scalarSum]
    rfl
  · simp [valTag, isNum, TAG_INT] at hnum
  · -- strings: the length
    have e : t = mem.TAG_STR := toU8_inj (htv.trans toU8_TAG_STR.symm)
    subst e
    rw [ite_eq_right (by simp [mem.TAG_STR, mem.TAG_UID]), ite_eq_left rfl]
    simp only [MCorr, MStrAt, Mem.strLen, seg_ofVecs, off_toU32, size_ofVecs] at hm
    obtain ⟨-, hsz, hb⟩ := hm
    step as ⟨n, hn⟩
    have e1 := hn (by rw [ho]; omega)
    have hl := length_bytesAt (by rw [toBytes_size]; exact hsz)
    rw [hb] at hl
    simp only [scalarSum]
    apply toU64_of_val
    rw [U32.cast_U64_val_eq, ← toU32_toNat, e1, ho, hl]
  · -- entity UIDs: the key length
    have e : t = mem.TAG_UID := toU8_inj (htv.trans toU8_TAG_UID.symm)
    subst e
    rw [ite_eq_left rfl]
    simp only [MCorr, MUidAt, Mem.uidKeyLen, Mem.uidTl, Mem.uidEl, seg_ofVecs, off_toU32,
      size_ofVecs] at hm
    obtain ⟨-, hsz, htl, hel, -⟩ := hm
    step as ⟨p, n, _, hn⟩
    have e1 := hn (by simp only [uidTl]; rw [ho]; omega)
    simp only [scalarSum]
    apply toU64_of_val
    have hn64 : n.val < 2^64 := by have := usize_max_of hplat; scalar_tac
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega), e1]
    simp only [uidTl, uidEl, ho]
    rw [hel, htl]
  · -- sets: the count
    have e : t = mem.TAG_SET := toU8_inj (htv.trans toU8_TAG_SET.symm)
    subst e
    rw [ite_eq_right (by simp [mem.TAG_SET, mem.TAG_UID]), ite_eq_right (by simp [mem.TAG_SET, mem.TAG_STR]),
      ite_eq_left rfl]
    simp only [OCorr, Mem.count, seg_ofVecs, off_toU32, size_ofVecs] at hv
    obtain ⟨-, hsz, hc, -⟩ := hv
    step as ⟨n, hn⟩
    have e1 := hn (by rw [ho]; omega)
    simp only [scalarSum]
    apply toU64_of_val
    rw [U32.cast_U64_val_eq, ← toU32_toNat, e1, ho, hc]
  · -- records: the count
    have e : t = mem.TAG_REC := toU8_inj (htv.trans toU8_TAG_REC.symm)
    subst e
    rw [ite_eq_right (by simp [mem.TAG_REC, mem.TAG_UID]), ite_eq_right (by simp [mem.TAG_REC, mem.TAG_STR]),
      ite_eq_right (by simp [mem.TAG_REC, mem.TAG_SET]), ite_eq_left rfl]
    simp only [OCorr, Mem.count, seg_ofVecs, off_toU32, size_ofVecs] at hv
    obtain ⟨-, hsz, hc, -⟩ := hv
    step as ⟨n, hn⟩
    have e1 := hn (by rw [ho]; omega)
    simp only [scalarSum]
    apply toU64_of_val
    rw [U32.cast_U64_val_eq, ← toU32_toNat, e1, ho, hc]
  · rcases x with d | ip | d | d
    · simp [valTag, isNum, TAG_DEC] at hnum
    · have e : t = mem.TAG_IP := toU8_inj (htv.trans toU8_TAG_IP.symm)
      subst e
      simp [mem.TAG_IP, mem.TAG_UID, mem.TAG_STR, mem.TAG_SET, mem.TAG_REC, scalarSum]
      rfl
    all_goals simp [valTag, isNum, TAG_DT, TAG_DUR] at hnum

theorem value_sum_corr (hplat : System.Platform.numBits = 64) {v : Value} {a : Std.U32}
    (hv : OCorr (Mem.ofVecs st rq li wk) v (toU32 a)) :
    mem.value_sum st rq li wk a ⦃ h => toU64 h = valueSum v ⦄ := by
  have ht := hv.tag
  rw [tag_ofVecs] at ht
  unfold mem.value_sum
  step as ⟨s, hs⟩
  step as ⟨o, ho⟩
  subst hs
  have ho30 : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
  step as ⟨t, htt, _⟩
  have htv : toU8 t = valTag v := by rw [htt, ho]; exact ht
  by_cases hr : t = mem.TAG_REC
  · rw [ite_eq_left hr]
    subst hr
    obtain ⟨kvs, rfl⟩ := valTag_rec (htv.symm.trans toU8_TAG_REC)
    have hv' := hv
    simp only [OCorr] at hv'
    obtain ⟨-, hsz, hc, -, hf⟩ := hv'
    have e3 := size_ofVecs st rq li wk a
    have e4 := off_toU32 a
    have hcnt : (readU32 (toBytes (segOf st rq li wk a)) (a.val % 2^30 + 1)).toNat = kvs.length := by
      rw [← hc]; simp only [Mem.count, seg_ofVecs, off_toU32]
    step as ⟨n, hn⟩
    have e1 := hn (by rw [ho]; omega)
    have hnv : n.val = kvs.length := by rw [← toU32_toNat, e1, ho, hcnt]
    by_cases hpos : n > 0#u32
    · rw [ite_eq_left hpos]
      obtain ⟨⟨k0, v0⟩, rest, rfl⟩ : ∃ kv rest, kvs = kv :: rest := by
        rcases kvs with _ | ⟨kv, rest⟩
        · simp at hnv; scalar_tac
        · exact ⟨kv, rest, rfl⟩
      obtain ⟨hfl, hfi⟩ := OFields_iff.mp hf
      have h0 := (hfi 0 (by simp)).2
      have hl0 : 0 < (Mem.ofVecs st rq li wk |>.recFields (toU32 a)).length := by
        rw [hfl]; simp
      rw [getElem_recFields _ _ 0 hl0] at h0
      step as ⟨k, f, hkf⟩
      have e2 := (hkf (by simp at hnv; omega)).2
      step as ⟨s1, hs1⟩
      step as ⟨o1, ho1⟩
      subst hs1
      have hf0 : (Mem.ofVecs st rq li wk |>.recField (toU32 a) 0).2 = toU32 f := by
        simp only [Mem.recField, seg_ofVecs, off_toU32]
        rw [e2, ho]
      rw [hf0] at h0
      apply WP.spec_mono (scalar_sum_corr st rq li wk hplat ho1 h0)
      intro h hh
      rw [hh]; rfl
    · rw [ite_eq_right hpos]
      have hk : kvs = [] := by
        rcases kvs with _ | ⟨kv, rest⟩
        · rfl
        · simp at hnv; scalar_tac
      subst hk
      apply WP.spec_mono (scalar_sum_corr st rq li wk hplat ho hv)
      intro h hh
      rw [hh]; rfl
  · rw [ite_eq_right hr]
    have hne : valTag v ≠ TAG_REC := by
      intro e; apply hr; exact toU8_inj (htv.trans (e.trans toU8_TAG_REC.symm))
    apply WP.spec_mono (scalar_sum_corr st rq li wk hplat ho hv)
    intro h hh
    rw [hh, valueSum_of_ne hne]

/-- The numbers `hs` are the `valueSum`s of the values `ks`, in order. -/
abbrev SumsAll (ks : List Value) (hs : List Std.U64) : Prop :=
  List.Forall₂ (fun v x => toU64 x = valueSum v) ks hs

/-- `seen_sum_loop` from `k` finds the value held at `r` among the kept values from `k`. -/
theorem seen_sum_loop_spec (hplat : System.Platform.numBits = 64) (refs : alloc.vec.Vec Std.U32)
    (hs : alloc.vec.Vec Std.U64) (kept : Std.Usize) (r : Std.U32) (h : Std.U64)
    {ks : List Value} {w : Value}
    (hk : kept.val ≤ refs.length)
    (hrel : HoldsAll (Mem.ofVecs st rq li wk) ks (refs.val.take kept.val))
    (hsum : SumsAll ks hs.val)
    (hc : ∀ v ∈ ks, Canonical v) (hcw : Canonical w)
    (hw : OCorr (Mem.ofVecs st rq li wk) w (toU32 r)) (hh : toU64 h = valueSum w) :
    ∀ k : Std.Usize, k.val ≤ kept.val →
      mem.seen_sum_loop st rq li wk refs hs kept r h k ⦃ b => (b = true ↔ w ∈ ks.drop k.val) ⦄ := by
  have hkl : ks.length = kept.val := by
    rw [hrel.length_eq, List.length_take]; simp only [alloc.vec.Vec.length] at hk; omega
  have hsl : hs.val.length = kept.val := by rw [← hsum.length_eq, hkl]
  intro k
  induction hn : kept.val - k.val generalizing k with
  | zero =>
    intro hkk
    rw [mem.seen_sum_loop]
    have : ¬ (k < kept) := by scalar_tac
    simp only [this, ite_false, WP.spec_ok, Bool.false_eq_true, false_iff]
    rw [List.drop_of_length_le (by omega)]; simp
  | succ n ih =>
    intro hkk
    rw [mem.seen_sum_loop]
    have hlt : k < kept := by scalar_tac
    simp only [hlt, ite_true]
    have hks : k.val < ks.length := by omega
    have hkh : k.val < hs.val.length := by omega
    have hkr : k.val < refs.val.length := by simp only [alloc.vec.Vec.length] at hk; scalar_tac
    have hd : ks.drop k.val = ks[k.val] :: ks.drop (k.val + 1) := List.drop_eq_getElem_cons hks
    step as ⟨y, hy⟩
    have hyv : toU64 y = valueSum ks[k.val] := by
      rw [hy]
      exact (List.forall₂_iff_get.mp hsum).2 k.val hks hkh
    split
    · step as ⟨x, hx⟩
      have hkt : k.val < (refs.val.take kept.val).length := by simp; omega
      have hxv : OCorr (Mem.ofVecs st rq li wk) ks[k.val] (toU32 x) := by
        have := Forall₂.getElem' hrel k.val hks hkt
        rw [List.getElem_take] at this
        rw [hx]; simpa [getElem!_pos refs.val k.val hkr] using this
      step with ref_eq_corr st rq li wk hplat (hc _ (List.getElem_mem hks)) hcw hxv hw as ⟨b, hb⟩
      split
      · simp only [WP.spec_ok, true_iff]
        rw [hd, ← hb.mp ‹_›]; exact List.mem_cons_self
      · step as ⟨k1, hk1⟩
        apply WP.spec_mono (ih k1 (by omega) (by omega))
        intro b' hb'
        rw [hb', hk1, hd, List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (e | e)
          · exact absurd (hb.mpr e.symm) ‹_›
          · exact e
    · rename_i hne
      step as ⟨k1, hk1⟩
      apply WP.spec_mono (ih k1 (by omega) (by omega))
      intro b' hb'
      rw [hb', hk1, hd, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (e | e)
        · exfalso; apply hne
          apply toU64_inj
          rw [hyv, hh, e]
        · exact e

theorem seen_sum_spec (hplat : System.Platform.numBits = 64) (refs : alloc.vec.Vec Std.U32)
    (hs : alloc.vec.Vec Std.U64) (kept : Std.Usize) (r : Std.U32) (h : Std.U64)
    {ks : List Value} {w : Value}
    (hk : kept.val ≤ refs.length)
    (hrel : HoldsAll (Mem.ofVecs st rq li wk) ks (refs.val.take kept.val))
    (hsum : SumsAll ks hs.val)
    (hc : ∀ v ∈ ks, Canonical v) (hcw : Canonical w)
    (hw : OCorr (Mem.ofVecs st rq li wk) w (toU32 r)) (hh : toU64 h = valueSum w) :
    mem.seen_sum st rq li wk refs hs kept r h ⦃ b => (b = true ↔ w ∈ ks) ⦄ := by
  unfold mem.seen_sum
  apply WP.spec_mono (seen_sum_loop_spec st rq li wk hplat refs hs kept r h hk hrel hsum hc hcw hw hh
    0#usize (by simp))
  intro b hb; simpa using hb

/-- `dedup_sum_loop_loop` from `i` with `kept` refs kept: `dedup_loop_spec`, with the numbers
    of the kept values in `hs`. -/
theorem dedup_sum_loop_loop_spec (hplat : System.Platform.numBits = 64) {orig : List Std.U32}
    {vs : List Value} (hrel : HoldsAll (Mem.ofVecs st rq li wk) vs orig)
    (hc : ∀ v ∈ vs, Canonical v) (n : Std.Usize) (hn : n.val = orig.length) :
    ∀ (refs : alloc.vec.Vec Std.U32) (hs : alloc.vec.Vec Std.U64) (kept i : Std.Usize),
      refs.length = orig.length →
      kept.val ≤ i.val → i.val ≤ n.val → refs.val.drop i.val = orig.drop i.val →
      HoldsAll (Mem.ofVecs st rq li wk) (firstOccs (vs.take i.val)) (refs.val.take kept.val) →
      SumsAll (firstOccs (vs.take i.val)) hs.val →
      mem.dedup_sum_loop_loop st rq li wk refs hs n kept i ⦃ refs' _hs' kept' =>
        HoldsAll (Mem.ofVecs st rq li wk) (firstOccs vs) (refs'.val.take kept'.val) ⦄ := by
  have hvl := hrel.length_eq
  intro refs hs kept i
  induction hm : n.val - i.val generalizing refs hs kept i with
  | zero =>
    intro hl hki hin hd hk hsum
    rw [mem.dedup_sum_loop_loop]
    have : ¬ (i < n) := by scalar_tac
    simp only [this, ite_false, WP.spec_ok, WP.uncurry'_pair]
    rwa [List.take_of_length_le (by omega)] at hk
  | succ m ih =>
    intro hl hki hin hd hk hsum
    rw [mem.dedup_sum_loop_loop]
    have hlt : i < n := by scalar_tac
    simp only [hlt, ite_true]
    have hir : i.val < refs.val.length := by simp only [alloc.vec.Vec.length] at hl; omega
    step as ⟨r, hr⟩
    have hro : r = orig[i.val]'(by omega) := by
      rw [hr]
      have := congrArg (fun l => l[0]?) hd
      simp only [List.getElem?_drop, Nat.add_zero] at this
      rw [List.getElem?_eq_getElem hir, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have hiv : i.val < vs.length := by omega
    have hrv : OCorr (Mem.ofVecs st rq li wk) vs[i.val] (toU32 r) := by
      rw [hro]; exact Forall₂.getElem' hrel i.val hiv _
    have htk : (firstOccs (vs.take i.val)).length = kept.val := by
      rw [hk.length_eq, List.length_take]; omega
    have hcf : ∀ v ∈ firstOccs (vs.take i.val), Canonical v := fun v hv =>
      hc v (List.mem_of_mem_take ((mem_firstOccs _ v).mp hv))
    have hkl : kept.val ≤ refs.length := by simp only [alloc.vec.Vec.length] at hl ⊢; omega
    step with value_sum_corr st rq li wk hplat hrv as ⟨h, hh⟩
    step with seen_sum_spec st rq li wk hplat refs hs kept r h hkl hk hsum hcf
      (hc _ (List.getElem_mem hiv)) hrv hh as ⟨b, hb⟩
    have htake : vs.take (i.val + 1) = vs.take i.val ++ [vs[i.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hiv]; rfl
    split
    · rename_i hbt
      simp only [bind_ok]
      step as ⟨i1, hi1⟩
      apply ih refs hs kept i1 (by omega) hl (by omega) (by omega)
      · rw [hi1, ← List.drop_drop, hd, List.drop_drop]
      · rw [hi1, htake, firstOccs_append_singleton, keepNew]; simp only [hb.mp hbt, ↓reduceIte]; exact hk
      · rw [hi1, htake, firstOccs_append_singleton, keepNew]; simp only [hb.mp hbt, ↓reduceIte]; exact hsum
    · rename_i hbf
      have hkr : kept.val < refs.val.length := by omega
      have hsl : hs.val.length = kept.val := by rw [← hsum.length_eq, htk]
      step with alloc.vec.Vec.index_mut_usize_spec refs kept hkr as ⟨y, back, hyb⟩
      rcases y with ⟨y1, bk⟩
      subst hyb
      have hsm : hs.val.length < Usize.max := by
        have := usize_max_of hplat; scalar_tac
      step with alloc.vec.Vec.push_spec hs h hsm as ⟨hs2, hhs2⟩
      step as ⟨k2, hk2⟩
      step as ⟨i1, hi1⟩
      have hnot : vs[i.val] ∉ firstOccs (List.take i.val vs) := fun e => hbf (hb.mpr e)
      apply ih (refs.set kept r) hs2 k2 i1 (by omega) (by simp [hl]) (by omega) (by omega)
      · rw [hi1, alloc.vec.Vec.set_val_eq, List.drop_set_of_lt (by omega), ← List.drop_drop, hd,
          List.drop_drop]
      · rw [hi1, hk2, htake, firstOccs_append_singleton, keepNew]
        simp only [hnot, ↓reduceIte]
        rw [alloc.vec.Vec.set_val_eq, take_succ_set _ _ _ hkr]
        exact List.rel_append hk (List.Forall₂.cons hrv List.Forall₂.nil)
      · rw [hi1, htake, firstOccs_append_singleton, keepNew]
        simp only [hnot, ↓reduceIte]
        rw [hhs2]
        exact List.rel_append hsum (List.Forall₂.cons hh List.Forall₂.nil)

/-- `dedup_sum` keeps the first occurrence of each value, in order: the statement of
    `dedup_spec`. -/
theorem dedup_sum_spec (hplat : System.Platform.numBits = 64) (refs : alloc.vec.Vec Std.U32)
    {vs : List Value} (hrel : HoldsAll (Mem.ofVecs st rq li wk) vs refs.val)
    (hc : ∀ v ∈ vs, Canonical v) :
    mem.dedup_sum st rq li wk refs ⦃ refs' =>
      HoldsAll (Mem.ofVecs st rq li wk) (firstOccs vs) refs'.val ⦄ := by
  unfold mem.dedup_sum
  dsimp only
  split
  · exact dedup_spec st rq li wk hplat refs hrel hc
  · simp only [with_capacity_eq_new]
    unfold mem.dedup_sum_loop
    obtain ⟨⟨refs1, hs1, kept⟩, hr, h⟩ := of_spec (dedup_sum_loop_loop_spec st rq li wk hplat hrel hc
      (alloc.vec.Vec.len refs) (by simp) refs (alloc.vec.Vec.new Std.U64) 0#usize 0#usize rfl
      (by simp) (by simp) (by simp) (by simp [firstOccs]) (by simp [firstOccs, alloc.vec.Vec.new]))
    simp only [WP.uncurry'_pair] at h
    simp only [hr, bind_ok]
    step as ⟨refs2, h2⟩
    rw [h2]; exact h

end DedupSum

theorem dedup_sum_loop_loop_sub (st rq li wk : alloc.vec.Vec Std.U8) (orig : List Std.U32)
    (n : Std.Usize) :
    ∀ (i : Std.Usize) (refs : alloc.vec.Vec Std.U32) (hs : alloc.vec.Vec Std.U64) (kept : Std.Usize)
      refs' hs' kept',
      (∀ x ∈ refs.val, x ∈ orig) →
      mem.dedup_sum_loop_loop st rq li wk refs hs n kept i = ok (refs', hs', kept') →
      ∀ x ∈ refs'.val, x ∈ orig := by
  intro i
  induction hk : n.val - i.val generalizing i with
  | zero =>
    intro refs hs kept refs' hs' kept' hsub h
    rw [mem.dedup_sum_loop_loop] at h
    have : ¬ (i < n) := by scalar_tac
    simp only [this, ite_false] at h
    cases ok_inj h; exact hsub
  | succ k ih =>
    intro refs hs kept refs' hs' kept' hsub h
    rw [mem.dedup_sum_loop_loop] at h
    have hlt : i < n := by scalar_tac
    simp only [hlt, ite_true] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    have hrm : r ∈ refs.val := List.mem_of_getElem? (idx_ok hr)
    obtain ⟨hv, -, h⟩ := bind_eq_ok.mp h
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨refs1, hs1, kept1⟩, h1, h⟩ := bind_eq_ok.mp h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
    have e1 := add_ok hi1
    refine ih i1 (by simp at e1; omega) refs1 hs1 kept1 refs' hs' kept' ?_ h
    split at h1
    · cases ok_inj h1; exact hsub
    · obtain ⟨⟨y, back⟩, hy, h1⟩ := bind_eq_ok.mp h1
      obtain ⟨hs2, -, h1⟩ := bind_eq_ok.mp h1
      obtain ⟨kept2, -, h1⟩ := bind_eq_ok.mp h1
      cases ok_inj h1
      obtain ⟨-, hback⟩ := idx_mut_ok hy
      simp only at hback
      subst hback
      intro x hx
      simp only [alloc.vec.Vec.set_val_eq] at hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hsub x hx
      · exact hsub x hrm

theorem dedup_sum_sub (st rq li wk : alloc.vec.Vec Std.U8) {refs refs' : alloc.vec.Vec Std.U32}
    (h : mem.dedup_sum st rq li wk refs = ok refs') : ∀ x ∈ refs'.val, x ∈ refs.val := by
  unfold mem.dedup_sum at h
  dsimp only at h
  split at h
  · exact dedup_sub st rq li wk h
  · simp only [with_capacity_eq_new] at h
    obtain ⟨⟨refs1, hs1⟩, h1, h⟩ := bind_eq_ok.mp h
    cases ok_inj h
    unfold mem.dedup_sum_loop at h1
    obtain ⟨⟨refs2, hs2, kept⟩, h2, h1⟩ := bind_eq_ok.mp h1
    have hsub := dedup_sum_loop_loop_sub st rq li wk refs.val _ 0#usize refs _ 0#usize refs2 hs2 kept
      (fun _ hx => hx) h2
    obtain ⟨refs3, h3, h1⟩ := bind_eq_ok.mp h1
    cases ok_inj h1
    have := ok_of_spec (alloc.vec.Vec.truncate_spec alloc.alloc.Global refs2 kept) h3
    intro x hx
    rw [this] at hx
    exact hsub x (List.mem_of_mem_take hx)

/-! ### The value relation -/

/-- `VR v pv`: the packer argument `pv` stands for the erased Cedar value `v`
    (`InstrSem.erase`: decimals, datetimes and durations are integers). Booleans and integers
    are the same; strings, UID types (`encName`) and UID ids are their UTF-8 bytes; an IP value
    is `ipFields`. A set is a list of packed values `es` related index by index to a list `ws`
    of Cedar values with the same members as the set (in any order, with repetitions: the packer
    removes them). A record is its fields in the order of the Cedar map. -/
inductive VR : Value → pack.PValue → Prop
  | bool (b : Bool) : VR (.prim (.bool b)) (.Bool b)
  | long (i : Std.I64) : VR (.prim (.int (toI64 i))) (.Long i)
  | dec (i : Std.I64) : VR (.ext (.decimal (toI64 i))) (.Decimal i)
  | dt (i : Std.I64) : VR (.ext (.datetime ⟨toI64 i⟩)) (.Datetime i)
  | dur (i : Std.I64) : VR (.ext (.duration ⟨toI64 i⟩)) (.Duration i)
  | str (s : String) (bs : alloc.vec.Vec Std.U8) (h : bs.val.map toU8 = utf8 s) :
      VR (.prim (.string s)) (.Str bs)
  | uid (u : EntityUID) (ty eid : alloc.vec.Vec Std.U8) (ht : ty.val.map toU8 = utf8 (encName u.ty))
      (he : eid.val.map toU8 = utf8 u.eid) : VR (.prim (.entityUID u)) (.Uid ty eid)
  | ip (ip : IPAddr) (v6 : Bool) (pre : Std.U8) (hi lo : Std.U64)
      (h : ipFields ip = (v6, toU8 pre, toU64 hi, toU64 lo)) : VR (.ext (.ipaddr ip)) (.Ip v6 pre hi lo)
  | set (vs ws : List Value) (es : alloc.vec.Vec pack.PValue) (hl : ws.length = es.length)
      (he : ∀ i (h1 : i < ws.length) (h2 : i < es.length), VR ws[i] es.val[i])
      (hm : ∀ x, x ∈ ws ↔ x ∈ vs) : VR (.set (.mk vs)) (.Set es)
  | record (kvs : List (Attr × Value)) (fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue))
      (hl : fs.length = kvs.length)
      (hk : ∀ i (h1 : i < fs.length) (h2 : i < kvs.length), fs.val[i].1.val.map toU8 = utf8 kvs[i].1)
      (hv : ∀ i (h1 : i < fs.length) (h2 : i < kvs.length), VR kvs[i].2 fs.val[i].2) :
      VR (.record (.mk kvs)) (.Record fs)

/-- The packer fields `fs` stand for the record fields `kvs`, in order. -/
def RR (kvs : List (Attr × Value)) (fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)) : Prop :=
  fs.length = kvs.length ∧
  (∀ i (h1 : i < fs.length) (h2 : i < kvs.length), fs.val[i].1.val.map toU8 = utf8 kvs[i].1) ∧
  (∀ i (h1 : i < fs.length) (h2 : i < kvs.length), VR kvs[i].2 fs.val[i].2)

theorem VR.record_iff {kvs : List (Attr × Value)} {fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)} :
    VR (.record (.mk kvs)) (.Record fs) ↔ RR kvs fs := by
  constructor
  · intro h; cases h with
    | record _ _ hl hk hv => exact ⟨hl, hk, hv⟩
  · rintro ⟨hl, hk, hv⟩; exact .record kvs fs hl hk hv

/-! ### What a packer establishes -/

/-- A packer that returned `a` and the segment `buf'` from `buf` appended to `buf`, returned an
    address of segment `seg` at an offset inside what it appended, kept the segment within
    `SEG_MAX` bytes, and the address holds `v` in every memory whose segment `seg` is `buf'`. -/
structure Packed (seg : Std.U32) (buf buf' : alloc.vec.Vec Std.U8) (v : Value) (a : Std.U32) : Prop where
  ext : ∃ xs, buf'.val = buf.val ++ xs
  addr : ∃ o, a.val = seg.val * 2^30 + o ∧ buf.length ≤ o ∧ o < buf'.length
  le : buf'.length ≤ 2^30
  holds : Holds seg.val (toBytes buf') v (toU32 a)

/-- The spec of `pack_value_in` on `pv`, for the value `v`. -/
def PackOK (v : Value) (pv : pack.PValue) : Prop :=
  ∀ (buf : alloc.vec.Vec Std.U8) (seg depth : Std.U32) (st : alloc.vec.Vec Std.U32) (a : Std.U32)
    (buf' : alloc.vec.Vec Std.U8) (st' : alloc.vec.Vec Std.U32), seg.val < 4 →
    pack.pack_value_in buf seg pv depth st = ok (.Ok a, buf', st') → st' = st ∧ Packed seg buf buf' v a

/-! ### Scalars -/

theorem holds_bool {buf buf' : alloc.vec.Vec Std.U8} {seg : Nat} {a : Std.U32} {x : Std.U8}
    (ha : a.val = seg * 2^30 + buf.length) (hl : buf.length < 2^30)
    (h : buf'.val = buf.val ++ [mem.TAG_BOOL, x]) :
    Holds seg (toBytes buf') (.prim (.bool (toU8 x != 0))) (toU32 a) := by
  intro m hm
  obtain ⟨hg, ho, hz⟩ := at_addr hm ha hl
  have hlen := length_app h
  simp only [OCorr, MCorr, Mem.tag, Mem.readBool]
  rw [hg, ho, hz]
  refine ⟨?_, ?_, ?_⟩
  · rw [readU8_app0 h (by simp)]; exact toU8_TAG_BOOL
  · rw [hlen]; simp
  · rw [readU8_app h (j := 1) (by simp)]; rfl

theorem holds_num {buf buf' : alloc.vec.Vec Std.U8} {seg : Nat} {a : Std.U32} {ys : List Std.U8}
    {w : UInt64} {t : Std.U8} {v : Value} (hv : numOf v = some w.toInt64) (htv : toU8 t = valTag v)
    (ha : a.val = seg * 2^30 + buf.length) (hl : buf.length < 2^30)
    (h : buf'.val = buf.val ++ t :: ys) (hy : ys.map toU8 = le64 w) :
    Holds seg (toBytes buf') v (toU32 a) := by
  intro m hm
  obtain ⟨hg, ho, hz⟩ := at_addr hm ha hl
  have hyl : ys.length = 8 := by
    have := congrArg List.length hy; simpa [le64] using this
  have hlen := length_app h
  rw [ocorr_num_iff hv]
  simp only [Mem.tag, Mem.readInt, readI64]
  rw [hg, ho, hz]
  refine ⟨?_, ?_, ?_⟩
  · rw [readU8_app0 h (by simp)]; exact htv
  · rw [hlen]; simp [hyl]
  · rw [readU64_app h (j := 1) (w := w) (by simp [hyl]) (by
      rw [List.map_cons, hy, List.drop_succ_cons, List.drop_zero]
      exact List.take_of_length_le (by simp [le64]))]

theorem holds_ip {buf buf' : alloc.vec.Vec Std.U8} {seg : Nat} {a : Std.U32} {x pre : Std.U8}
    {ys1 ys2 : List Std.U8} {ip : IPAddr} {v6 : Bool} {hi lo : UInt64}
    (ha : a.val = seg * 2^30 + buf.length) (hl : buf.length < 2^30)
    (h : buf'.val = buf.val ++ mem.TAG_IP :: x :: pre :: (ys1 ++ ys2))
    (hx : toU8 x = if v6 then 1 else 0) (hy1 : ys1.map toU8 = le64 hi) (hy2 : ys2.map toU8 = le64 lo)
    (hip : ipFields ip = (v6, toU8 pre, hi, lo)) :
    Holds seg (toBytes buf') (.ext (.ipaddr ip)) (toU32 a) := by
  intro m hm
  obtain ⟨hg, ho, hz⟩ := at_addr hm ha hl
  have hyl1 : ys1.length = 8 := by
    have := congrArg List.length hy1; simpa [le64] using this
  have hyl2 : ys2.length = 8 := by
    have := congrArg List.length hy2; simpa [le64] using this
  have hlen := length_app h
  simp only [OCorr, Mem.tag]
  rw [hg, ho, hz]
  refine ⟨?_, ?_, ?_⟩
  · rw [readU8_app0 h (by simp)]; exact toU8_TAG_IP
  · rw [hlen]; simp [hyl1, hyl2]
  · rw [bytesAt_app h, ipBytes, hip]
    simp only [List.map_cons, List.map_append, hx, hy1, hy2, List.drop_succ_cons, List.drop_zero]
    exact List.take_of_length_le (by simp [le64])

theorem toI64_hcast (i : Std.I64) : (toU64 (IScalar.hcast .U64 i)).toInt64 = toI64 i := by
  have : (IScalar.hcast .U64 i).bv = i.bv := BitVec.signExtend_eq _
  simp only [toU64, toI64, this]; rfl

theorem packed_scalar {seg : Std.U32} {buf buf' : alloc.vec.Vec Std.U8} {v : Value} {a : Std.U32}
    {xs : List Std.U8} (h : buf'.val = buf.val ++ xs) (hx : 0 < xs.length)
    (ha : a.val = seg.val * 2^30 + buf.length) (hle : buf'.length ≤ 2^30)
    (hv : Holds seg.val (toBytes buf') v (toU32 a)) : Packed seg buf buf' v a :=
  ⟨⟨xs, h⟩, ⟨buf.length, ha, le_refl _, by rw [length_app h]; omega⟩, hle, hv⟩

theorem pack_bool_ok (b : Bool) : PackOK (.prim (.bool b)) (.Bool b) := by
  intro buf seg depth st a buf' st' hs h
  rw [pack.pack_value_in] at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
  split at h
  swap
  · simp at h
  subst b1
  have hr := room_true hb1
  simp only [UScalar.ofNatCore_val_eq] at hr
  obtain ⟨a', ha, h⟩ := bind_eq_ok.mp h
  have ha' := next_addr_ok hs (by vomega) ha
  obtain ⟨buf1, hb1, h⟩ := bind_eq_ok.mp h
  have h1 := push_ok hb1
  cases b
  all_goals
    try simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨buf2, hb2, h⟩ := bind_eq_ok.mp h
    have h2 := push_ok hb2
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [h1] at h2
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h2
    refine ⟨rfl, packed_scalar h2 (by simp) ha' (by rw [length_app h2]; simp; vomega) ?_⟩
    exact holds_bool ha' (by vomega) h2

/-- `pack_num` with tag `t` writes the number `v` of that tag. -/
theorem pack_num_ok (hplat : System.Platform.numBits = 64) (i : Std.I64) (t : Std.U8) (v : Value)
    (hv : numOf v = some (toI64 i)) (htv : toU8 t = valTag v) :
    ∀ (buf : alloc.vec.Vec Std.U8) (seg : Std.U32) (a : Std.U32) (buf' : alloc.vec.Vec Std.U8),
      seg.val < 4 → pack.pack_num buf seg t i = ok (.Ok a, buf') → Packed seg buf buf' v a := by
  have hU := usize_max_ge hplat
  intro buf seg a buf' hs h
  rw [pack.pack_num] at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
  split at h
  swap
  · simp at h
  subst b1
  have hr := room_true hb1
  simp only [UScalar.ofNatCore_val_eq] at hr
  obtain ⟨a', ha, h⟩ := bind_eq_ok.mp h
  have ha' := next_addr_ok hs (by vomega) ha
  obtain ⟨buf1, hb1, h⟩ := bind_eq_ok.mp h
  have h1 := push_ok hb1
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
  simp only [lift, ok.injEq] at hi1
  obtain ⟨buf2, hb2, h⟩ := bind_eq_ok.mp h
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hl1 : buf1.length = buf.length + 1 := by simp [alloc.vec.Vec.length, h1]
  obtain ⟨ys, e2, hy⟩ := ok_of_spec (push_u64_spec buf1 i1 (by vomega)) hb2
  have hyl : ys.length = 8 := by
    have := congrArg List.length hy; simpa [le64] using this
  rw [h1] at e2
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e2
  refine packed_scalar e2 (by simp) ha' (by rw [length_app e2]; simp [hyl]; vomega) ?_
  have hv' : numOf v = some (toU64 i1).toInt64 := by rw [← hi1, toI64_hcast]; exact hv
  exact holds_num hv' htv ha' (by vomega) e2 hy

theorem pack_num_val_ok (hplat : System.Platform.numBits = 64) (i : Std.I64) (t : Std.U8)
    (v : Value) (hv : numOf v = some (toI64 i)) (htv : toU8 t = valTag v) (pv : pack.PValue)
    (hpv : ∀ buf seg st depth, pack.pack_value_in buf seg pv depth st = do
      let (r, buf1) ← pack.pack_num buf seg t i
      ok (r, buf1, st)) :
    PackOK v pv := by
  intro buf seg depth st a buf' st' hs h
  rw [hpv] at h
  obtain ⟨⟨r, b1⟩, hb1, h⟩ := bind_eq_ok.mp h
  have e := ok_inj h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨rfl, pack_num_ok hplat i t v hv htv buf seg a b1 hs hb1⟩

theorem pack_long_ok (hplat : System.Platform.numBits = 64) (i : Std.I64) :
    PackOK (.prim (.int (toI64 i))) (.Long i) :=
  pack_num_val_ok hplat i _ _ (by simp [numOf]) (by rw [toU8_TAG_INT]; rfl) _
    (fun _ _ _ _ => by rw [pack.pack_value_in])

theorem pack_dec_ok (hplat : System.Platform.numBits = 64) (i : Std.I64) :
    PackOK (.ext (.decimal (toI64 i))) (.Decimal i) :=
  pack_num_val_ok hplat i _ _ (by simp [numOf]) (by rw [toU8_TAG_DEC]; rfl) _
    (fun _ _ _ _ => by rw [pack.pack_value_in])

theorem pack_dt_ok (hplat : System.Platform.numBits = 64) (i : Std.I64) :
    PackOK (.ext (.datetime ⟨toI64 i⟩)) (.Datetime i) :=
  pack_num_val_ok hplat i _ _ (by simp [numOf]) (by rw [toU8_TAG_DT]; rfl) _
    (fun _ _ _ _ => by rw [pack.pack_value_in])

theorem pack_dur_ok (hplat : System.Platform.numBits = 64) (i : Std.I64) :
    PackOK (.ext (.duration ⟨toI64 i⟩)) (.Duration i) :=
  pack_num_val_ok hplat i _ _ (by simp [numOf]) (by rw [toU8_TAG_DUR]; rfl) _
    (fun _ _ _ _ => by rw [pack.pack_value_in])

theorem pack_ip_ok (hplat : System.Platform.numBits = 64) (ip : IPAddr) (v6 : Bool) (pre : Std.U8)
    (hi lo : Std.U64) (hf : ipFields ip = (v6, toU8 pre, toU64 hi, toU64 lo)) :
    PackOK (.ext (.ipaddr ip)) (.Ip v6 pre hi lo) := by
  have hU := usize_max_ge hplat
  intro buf seg depth st a buf' st' hs h
  rw [pack.pack_value_in] at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
  split at h
  swap
  · simp at h
  subst b1
  have hr := room_true hb1
  simp only [UScalar.ofNatCore_val_eq] at hr
  obtain ⟨a', ha, h⟩ := bind_eq_ok.mp h
  have ha' := next_addr_ok hs (by vomega) ha
  obtain ⟨buf1, hb1, h⟩ := bind_eq_ok.mp h
  have h1 := push_ok hb1
  cases v6
  all_goals
    try simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨buf2, hb2, h⟩ := bind_eq_ok.mp h
    have h2 := push_ok hb2
    obtain ⟨buf3, hb3, h⟩ := bind_eq_ok.mp h
    have h3 := push_ok hb3
    obtain ⟨buf4, hb4, h⟩ := bind_eq_ok.mp h
    obtain ⟨buf5, hb5, h⟩ := bind_eq_ok.mp h
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hl3 : buf3.length = buf.length + 3 := by simp [alloc.vec.Vec.length, h3, h2, h1]
    obtain ⟨ys1, e4, hy1⟩ := ok_of_spec (push_u64_spec buf3 hi (by vomega)) hb4
    have hyl1 : ys1.length = 8 := by
      have := congrArg List.length hy1; simpa [le64] using this
    obtain ⟨ys2, e5, hy2⟩ := ok_of_spec (push_u64_spec buf4 lo (by
      have := length_app e4; vomega)) hb5
    have hyl2 : ys2.length = 8 := by
      have := congrArg List.length hy2; simpa [le64] using this
    rw [e4, h3, h2, h1] at e5
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e5
    refine ⟨rfl, packed_scalar e5 (by simp) ha' (by rw [length_app e5]; simp [hyl1, hyl2]; vomega) ?_⟩
    exact holds_ip ha' (by vomega) e5 (by rfl) hy1 hy2 hf

theorem pack_str_val_ok (hplat : System.Platform.numBits = 64) (str : String) (bs : alloc.vec.Vec Std.U8)
    (hb : bs.val.map toU8 = utf8 str) : PackOK (.prim (.string str)) (.Str bs) := by
  intro buf seg depth st a buf' st' hs h
  rw [pack.pack_value_in] at h
  obtain ⟨⟨r, buf1⟩, h1, h⟩ := bind_eq_ok.mp h
  obtain ⟨rfl, rfl, rfl⟩ : r = .Ok a ∧ buf1 = buf' ∧ st = st' := by simpa using h
  obtain ⟨ha, hle, ys, w, e, hy, hw⟩ := pack_str_ok hplat hs h1
  have hyl : ys.length = 4 := by
    have := congrArg List.length hy; simpa [le32] using this
  refine ⟨rfl, packed_scalar e (by simp) ha (by rw [length_app e]; simp [hyl]; vomega)
    (holds_str ha (by omega) e hy hw hb)⟩

theorem pack_uid_val_ok (hplat : System.Platform.numBits = 64) (u : EntityUID)
    (ty eid : alloc.vec.Vec Std.U8) (ht : ty.val.map toU8 = utf8 (encName u.ty))
    (he : eid.val.map toU8 = utf8 u.eid) : PackOK (.prim (.entityUID u)) (.Uid ty eid) := by
  intro buf seg depth st a buf' st' hs h
  rw [pack.pack_value_in] at h
  obtain ⟨⟨r, buf1⟩, h1, h⟩ := bind_eq_ok.mp h
  obtain ⟨rfl, rfl, rfl⟩ : r = .Ok a ∧ buf1 = buf' ∧ st = st' := by simpa using h
  obtain ⟨ha, hle, ys1, w1, ys2, w2, e, hy1, hw1, hy2, hw2⟩ := pack_uid_ok hplat hs h1
  have hyl1 : ys1.length = 4 := by
    have := congrArg List.length hy1; simpa [le32] using this
  have hyl2 : ys2.length = 4 := by
    have := congrArg List.length hy2; simpa [le32] using this
  refine ⟨rfl, packed_scalar e (by simp) ha (by rw [length_app e]; simp [hyl1, hyl2]; vomega)
    (holds_uid ha (by omega) e hy1 hw1 hy2 hw2 ht he)⟩

/-! ### Sets and records in memory -/

theorem drop_flatMap_block {α β} (g : α → List β) (n : Nat) (hg : ∀ x, (g x).length = n) :
    ∀ (l : List α) (i : Nat), (l.flatMap g).drop (n * i) = (l.drop i).flatMap g
  | [], i => by simp
  | x :: l, 0 => by simp
  | x :: l, i + 1 => by
    rw [List.flatMap_cons, List.drop_append, List.drop_of_length_le (by rw [hg]; rw [Nat.mul_succ]; omega),
      List.nil_append, hg, show n * (i + 1) - n = n * i by rw [Nat.mul_succ]; omega,
      drop_flatMap_block g n hg l i]
    simp

theorem flatMap_le32_pair (ps : List (Std.U32 × Std.U32)) :
    (ps.flatMap (fun p => [p.1, p.2])).flatMap (fun x => le32 (toU32 x)) =
      ps.flatMap (fun p => le32 (toU32 p.1) ++ le32 (toU32 p.2)) := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [List.flatMap_cons, ih]

/-- A record written at the end of `buf`: the tag, the count `kvs.length`, then the key and the
    value address of each field. The fields hold the bindings of `kvs` in order, at addresses
    below the record. -/
theorem holds_rec {buf buf' : alloc.vec.Vec Std.U8} {seg : Nat} {a : Std.U32} {ys W : List Std.U8}
    {w : UInt32} {ps : List (Std.U32 × Std.U32)} {kvs : List (Attr × Value)} (hs : seg < 4)
    (ha : a.val = seg * 2^30 + buf.length) (hl : buf.length < 2^30)
    (h : buf'.val = buf.val ++ mem.TAG_REC :: (ys ++ W))
    (hy : ys.map toU8 = le32 w) (hw : w.toNat = kvs.length)
    (hW : W.map toU8 = (ps.flatMap (fun p => [p.1, p.2])).flatMap (fun x => le32 (toU32 x)))
    (hpl : ps.length = kvs.length)
    (hf : ∀ k (h1 : k < ps.length) (h2 : k < kvs.length),
      Holds seg (toBytes buf) (.prim (.string kvs[k].1)) (toU32 ps[k].1) ∧
      Holds seg (toBytes buf) kvs[k].2 (toU32 ps[k].2) ∧ ps[k].2.val < a.val) :
    Holds seg (toBytes buf') (.record (.mk kvs)) (toU32 a) := by
  intro m hm
  obtain ⟨hg, ho, hz⟩ := at_addr hm ha hl
  have hyl : ys.length = 4 := by
    have := congrArg List.length hy; simpa [le32] using this
  rw [flatMap_le32_pair] at hW
  have hWl : W.length = 8 * ps.length := by
    have := congrArg List.length hW
    rw [List.length_map] at this
    rw [this, length_flatMap_block _ 8 (fun _ => rfl)]
  have hlen := length_app h
  have hL : (mem.TAG_REC :: (ys ++ W)).map toU8 = toU8 mem.TAG_REC :: (le32 w ++
      ps.flatMap (fun p => le32 (toU32 p.1) ++ le32 (toU32 p.2))) := by
    simp only [List.map_cons, List.map_append, hy, hW]
  have hc : readU32 (toBytes buf') (buf.length + 1) = w :=
    readU32_app h (by simp; omega) (by
      rw [hL, List.drop_succ_cons, List.drop_zero]; exact List.take_left' (le32_length w))
  have hcount : m.count (toU32 a) = kvs.length := by
    simp only [Mem.count]; rw [hg, ho, hc, hw]
  have hdrop : ∀ k, k < ps.length → ((mem.TAG_REC :: (ys ++ W)).map toU8).drop (5 + 8 * k) =
      le32 (toU32 ps[k]!.1) ++ le32 (toU32 ps[k]!.2) ++
        (ps.drop (k + 1)).flatMap (fun p => le32 (toU32 p.1) ++ le32 (toU32 p.2)) := by
    intro k hk
    rw [hL, ← List.drop_drop, show (5:Nat) = 1 + 4 from rfl, ← List.drop_drop, List.drop_one,
      List.tail_cons, List.drop_left' (le32_length w),
      drop_flatMap_block _ 8 (fun _ => rfl), List.drop_eq_getElem_cons hk, List.flatMap_cons,
      getElem!_pos ps k hk]
  have hfield : ∀ k, k < ps.length → m.recField (toU32 a) k = (toU32 ps[k]!.1, toU32 ps[k]!.2) := by
    intro k hk
    simp only [Mem.recField]
    rw [hg, ho, Nat.add_assoc, Nat.add_assoc, Nat.mul_comm k 8]
    have hd := hdrop k hk
    congr 1
    · refine readU32_app h (by simp; omega) ?_
      rw [hd, List.append_assoc]; exact List.take_left' (le32_length _)
    · refine readU32_app h (by simp; omega) ?_
      rw [← List.drop_drop, hd, List.append_assoc, List.drop_left' (le32_length _)]
      exact List.take_left' (le32_length _)
  have hfields : m.recFields (toU32 a) = ps.map (fun p => (toU32 p.1, toU32 p.2)) := by
    apply List.ext_getElem
    · simp [Mem.recFields, hcount, hpl]
    · intro k h1 h2
      simp only [Mem.recFields, List.getElem_map, List.getElem_range]
      rw [hfield k (by simpa using h2), getElem!_pos ps k (by simpa using h2)]
  have hb' : BExt (toBytes buf) (toBytes buf') := bext_toBytes h
  simp only [OCorr, Mem.tag]
  rw [hcount, hfields]
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · rw [hg, ho, readU8_app0 h (by simp), hL]; exact toU8_TAG_REC
  · rw [ho, hz, hlen]; simp [hyl, hWl, hpl]; omega
  · intro f hf'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    rw [toU32_lt_iff]
    exact (hf k hk (by omega)).2.2
  · refine OFields_iff.mpr ⟨by simp [hpl], fun k hk => ?_⟩
    have hk' : k < ps.length := by omega
    obtain ⟨h1, h2, -⟩ := hf k hk' hk
    simp only [List.getElem_map]
    refine ⟨?_, (h2.extend hs hb') m hm⟩
    have := (h1.extend hs hb') m hm
    simp only [OCorr, MCorr] at this
    exact this.2

/-! ### Records -/

theorem div_ok {ty} {x y z : UScalar ty} (hy : y.val ≠ 0) (h : x / y = ok z) : z.val = x.val / y.val := by
  obtain ⟨z', hz', hv⟩ := UScalar.div_spec x hy
  rw [hz'] at h; cases ok_inj h; exact hv

/-- The fields of a record packed so far: `ps[k]` holds the key and the value of field `k`. -/
def FieldsAt (seg : Nat) (b : ByteArray) (top : Nat) (kvs : List (Attr × Value))
    (ps : List (Std.U32 × Std.U32)) : Prop :=
  ∀ k (h1 : k < ps.length) (h2 : k < kvs.length),
    Holds seg b (.prim (.string kvs[k].1)) (toU32 ps[k].1) ∧ Holds seg b kvs[k].2 (toU32 ps[k].2) ∧
    ps[k].2.val < top

theorem pack_record_loop_ok (hplat : System.Platform.numBits = 64) {kvs : List (Attr × Value)}
    {fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)} (hl : fs.length = kvs.length)
    (hk : ∀ i (h1 : i < fs.length) (h2 : i < kvs.length), fs.val[i].1.val.map toU8 = utf8 kvs[i].1)
    (hv : ∀ i (h1 : i < fs.length) (h2 : i < kvs.length), PackOK kvs[i].2 fs.val[i].2)
    {seg : Std.U32} (depth : Std.U32) (hs : seg.val < 4) (buf0 : alloc.vec.Vec Std.U8)
    (st0 : alloc.vec.Vec Std.U32) (base n : Std.Usize) (hbase : base.val = st0.length)
    (hn : n.val = fs.length) :
    ∀ (i : Std.Usize) (buf : alloc.vec.Vec Std.U8) (st : alloc.vec.Vec Std.U32)
      (ps : List (Std.U32 × Std.U32)) (a : Std.U32) (buf' : alloc.vec.Vec Std.U8)
      (st' : alloc.vec.Vec Std.U32),
      i.val ≤ n.val → (∃ xs, buf.val = buf0.val ++ xs) →
      st.val = st0.val ++ ps.flatMap (fun p => [p.1, p.2]) → ps.length = i.val →
      FieldsAt seg.val (toBytes buf) (seg.val * 2^30 + buf.length) kvs ps →
      pack.pack_record_in_loop buf seg fs depth st base n i = ok (.Ok a, buf', st') →
      st' = st0 ∧ Packed seg buf0 buf' (.record (.mk kvs)) a := by
  have hU := usize_max_ge hplat
  intro i
  induction hkk : n.val - i.val generalizing i with
  | zero =>
    intro buf st ps a buf' st' hi hb hst hpl hf h
    rw [pack.pack_record_in_loop] at h
    have : ¬ (i < n) := by scalar_tac
    simp only [this, ite_false] at h
    have hin : i.val = n.val := by omega
    have hpl' : ps.length = kvs.length := by omega
    have hstl : st.length = base.val + 2 * ps.length := by
      have : (ps.flatMap (fun p : Std.U32 × Std.U32 => [p.1, p.2])).length = 2 * ps.length :=
        length_flatMap_block _ 2 (fun _ => rfl) ps
      simp only [alloc.vec.Vec.length, hst, List.length_append, this, hbase]
    obtain ⟨m, hm, h⟩ := bind_eq_ok.mp h
    have em := sub_ok hm
    simp only [alloc.vec.Vec.len_val] at em
    rw [seg_max_eq] at h
    simp only [bind_ok] at h
    obtain ⟨i3, h3, h⟩ := bind_eq_ok.mp h
    have e3 := div_ok (by decide) h3
    simp only [UScalar.ofNatCore_val_eq] at e3
    split at h
    · simp at h
    rename_i hm4
    obtain ⟨i4, h4, h⟩ := bind_eq_ok.mp h
    have e4 := mul_ok h4
    obtain ⟨i5, h5, h⟩ := bind_eq_ok.mp h
    have e5 := add_ok h5
    obtain ⟨b, hb', h⟩ := bind_eq_ok.mp h
    split at h
    swap
    · simp at h
    subst b
    have hr := room_true hb'
    simp only [UScalar.ofNatCore_val_eq] at e4 e5
    rw [e5, e4] at hr
    have hmv : m.val = 2 * ps.length := by vomega
    obtain ⟨a', ha, h⟩ := bind_eq_ok.mp h
    have ha' := next_addr_ok hs (by vomega) ha
    obtain ⟨i6, h6, h⟩ := bind_eq_ok.mp h
    have e6 := add_ok h6
    obtain ⟨⟨o, buf1⟩, hg, h⟩ := bind_eq_ok.mp h
    obtain ⟨ho, hb1⟩ := ok_of_spec (grow_spec buf i6 (by simp at e6; vomega)) hg
    obtain ⟨⟨y, back⟩, hy, h⟩ := bind_eq_ok.mp h
    obtain ⟨-, hback⟩ := idx_mut_ok hy
    simp only at hback
    subst hback
    obtain ⟨i7, h7, h⟩ := bind_eq_ok.mp h
    have e7 := add_ok h7
    obtain ⟨i8, h8, h⟩ := bind_eq_ok.mp h
    have e8 := div_ok (by decide) h8
    obtain ⟨i9, h9, h⟩ := bind_eq_ok.mp h
    simp only [lift, ok.injEq] at h9
    obtain ⟨buf3, hb3, h⟩ := bind_eq_ok.mp h
    obtain ⟨i10, h10, h⟩ := bind_eq_ok.mp h
    have e10 := add_ok h10
    obtain ⟨buf4, hb4, h⟩ := bind_eq_ok.mp h
    obtain ⟨st1, hst1, h⟩ := bind_eq_ok.mp h
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [UScalar.ofNatCore_val_eq] at e6 e7 e8 e10
    rw [e4] at e6
    have hb2 : (buf1.set o mem.TAG_REC).val =
        (buf.val ++ [mem.TAG_REC]) ++ List.replicate 4 0#u8 ++ List.replicate (4 * m.val) 0#u8 := by
      rw [alloc.vec.Vec.set_val_eq, hb1, e6, ho]
      rw [show 5 + 4 * m.val = 1 + (4 + 4 * m.val) by omega, List.replicate_add,
        List.set_append_right _ _ (by simp [alloc.vec.Vec.length]), List.replicate_add 4]
      simp [alloc.vec.Vec.length]
    obtain ⟨ys, e3', hys⟩ := ok_of_spec (wr_u32_spec _ i7 i9 hb2 (by simp [e7, ho]) (by simp)) hb3
    have hysl : ys.length = 4 := by
      have := congrArg List.length hys; simpa [le32] using this
    have hflat : (ps.flatMap (fun p : Std.U32 × Std.U32 => [p.1, p.2])).length = 2 * ps.length :=
      length_flatMap_block _ 2 (fun _ => rfl) ps
    obtain ⟨W, e4', hW⟩ := ok_of_spec (wr_words_spec buf3 i10 st base m (by vomega)
      (P := buf.val ++ [mem.TAG_REC] ++ ys) (R := List.replicate (4 * m.val) 0#u8) e3'
      (by simp [e10, ho, hysl]) (by simp)) hb4
    have hst1 := ok_of_spec (alloc.vec.Vec.truncate_spec alloc.alloc.Global st base) hst1
    have hwords : (st.val.drop base.val).take m.val = ps.flatMap (fun p => [p.1, p.2]) := by
      rw [hst, hbase, List.drop_left' (by simp [alloc.vec.Vec.length]), hmv,
        List.take_of_length_le (by omega)]
    rw [hwords] at hW
    simp only [List.drop_eq_nil_of_le, List.length_replicate, le_refl, List.append_nil] at e4'
    have e4'' : buf4.val = buf.val ++ mem.TAG_REC :: (ys ++ W) := by
      rw [e4']; simp
    obtain ⟨xs, hxs⟩ := hb
    refine ⟨?_, ⟨⟨xs ++ mem.TAG_REC :: (ys ++ W), by rw [e4'', hxs]; simp⟩,
      ⟨buf.length, ha', by rw [length_app hxs]; omega, by rw [length_app e4'']; simp⟩, ?_, ?_⟩⟩
    · apply alloc.vec.Vec.ext
      rw [hst1, hst, hbase]; simp [alloc.vec.Vec.length]
    · rw [length_app e4'']; simp [hysl]
      have := congrArg List.length hW
      simp only [List.length_map] at this
      rw [this, length_flatMap_le32, hflat]; vomega
    · refine holds_rec hs ha' (by vomega) e4'' hys ?_ hW hpl' (fun k h1 h2 => ?_)
      · rw [← h9, toU32_cast_len (by omega), e8]; omega
      · obtain ⟨x1, x2, x3⟩ := hf k h1 h2
        exact ⟨x1, x2, by rw [ha']; exact x3⟩
  | succ kk ih =>
    intro buf st ps a buf' st' hi hb hst hpl hf h
    rw [pack.pack_record_in_loop] at h
    have hlt : i < n := by scalar_tac
    simp only [hlt, ite_true] at h
    obtain ⟨⟨k, p⟩, hkp, h⟩ := bind_eq_ok.mp h
    have hkp' := idx_ok hkp
    have hif : i.val < fs.length := by omega
    have hik : i.val < kvs.length := by omega
    rw [List.getElem?_eq_getElem hif, Option.some.injEq] at hkp'
    split at h
    case' isTrue =>
      obtain ⟨i1, -, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨p1, _⟩, -, h⟩ := bind_eq_ok.mp h
      obtain ⟨b, -, h⟩ := bind_eq_ok.mp h
      split at h
      case' isFalse => simp at h
    all_goals
      obtain ⟨⟨r, buf1⟩, hr, h⟩ := bind_eq_ok.mp h
      rcases r with ka | e
      swap
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok.mp h
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
      rw [← hcf] at h
      obtain ⟨i2, -, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨r1, buf2, st1⟩, hr1, h⟩ := bind_eq_ok.mp h
      rcases r1 with va | e
      swap
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok.mp h
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
      rw [← hcf] at h
      obtain ⟨st2, hst2, h⟩ := bind_eq_ok.mp h
      obtain ⟨st3, hst3, h⟩ := bind_eq_ok.mp h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
      have ei3 := add_ok hi3
      simp only [UScalar.ofNatCore_val_eq] at ei3
      obtain ⟨hka, hkl, ys, w, e1, hys, hw⟩ := pack_str_ok hplat hs hr
      have hk' : k.val.map toU8 = utf8 kvs[i.val].1 := by
        have := hk i.val hif hik; rw [hkp'] at this; exact this
      have hv' : PackOK kvs[i.val].2 p := by
        have := hv i.val hif hik; rw [hkp'] at this; exact this
      obtain ⟨hst1e, ⟨xs2, e2⟩, ⟨o2, ho2, ho2', ho2''⟩, hle2, hh2⟩ := hv' _ _ _ _ _ _ _ hs hr1
      rw [hst1e] at hst2
      have hkey := holds_str hka (by vomega) e1 hys hw hk'
      have hysl : ys.length = 4 := by
        have := congrArg List.length hys; simpa [le32] using this
      have hl1 := length_app e1
      have hl2 := length_app e2
      simp only [List.length_cons, List.length_append, hysl] at hl1
      have e12 : buf2.val = buf.val ++ ((mem.TAG_STR :: (ys ++ k.val)) ++ xs2) := by
        rw [e2, e1]; simp
      have h2 := push_ok hst2
      have h3 := push_ok hst3
      obtain ⟨xs, hxs⟩ := hb
      refine ih i3 (by omega) buf2 st3 (ps ++ [(ka, va)]) a buf' st' (by omega)
        ⟨xs ++ ((mem.TAG_STR :: (ys ++ k.val)) ++ xs2), by rw [e12, hxs]; simp⟩
        (by rw [h3, h2, hst]; simp) (by simp [hpl, ei3]) ?_ h
      intro j hj1 hj2
      simp only [List.length_append, List.length_singleton] at hj1
      by_cases hj : j < ps.length
      · rw [List.getElem_append_left hj]
        obtain ⟨x1, x2, x3⟩ := hf j hj hj2
        exact ⟨x1.app hs e12, x2.app hs e12, by rw [hl2, hl1]; omega⟩
      · have hji : j = ps.length := by omega
        subst hji
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
        have key : ∀ j (hj : j = i.val) (h2 : j < kvs.length),
            Holds seg.val (toBytes buf2) (.prim (.string kvs[j].1)) (toU32 ka) ∧
            Holds seg.val (toBytes buf2) kvs[j].2 (toU32 va) ∧ va.val < seg.val * 2^30 + buf2.length := by
          intro j hj h2; subst hj
          exact ⟨hkey.app hs e2, hh2, by rw [ho2]; omega⟩
        exact key _ hpl hj2

/-- `pack_record_in` on fields related to `kvs` writes the record `kvs` and leaves `st` as it
    was. -/
theorem pack_record_in_ok (hplat : System.Platform.numBits = 64) {kvs : List (Attr × Value)}
    {fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)} (hl : fs.length = kvs.length)
    (hk : ∀ i (h1 : i < fs.length) (h2 : i < kvs.length), fs.val[i].1.val.map toU8 = utf8 kvs[i].1)
    (hv : ∀ i (h1 : i < fs.length) (h2 : i < kvs.length), PackOK kvs[i].2 fs.val[i].2)
    {buf buf' : alloc.vec.Vec Std.U8} {seg depth a : Std.U32} {st st' : alloc.vec.Vec Std.U32}
    (hs : seg.val < 4) (h : pack.pack_record_in buf seg fs depth st = ok (.Ok a, buf', st')) :
    st' = st ∧ Packed seg buf buf' (.record (.mk kvs)) a := by
  rw [pack.pack_record_in] at h
  split at h
  · simp at h
  exact pack_record_loop_ok hplat hl hk hv depth hs buf st _ _ (by simp) (by simp) 0#usize buf st []
    a buf' st' (by simp) ⟨[], by simp⟩ (by simp) (by simp) (fun k h1 => by simp at h1) h

/-! ### Sets -/

/-- A set written at the end of `buf`: the tag, the count `vs.length`, then the addresses
    `refs`. Every member of `vs` is held by some address, every address holds a member of `vs`
    and is below the set. -/
theorem holds_set {buf buf' : alloc.vec.Vec Std.U8} {seg : Nat} {a : Std.U32} {ys W : List Std.U8}
    {w : UInt32} {refs : List Std.U32} {vs : List Value} (hs : seg < 4)
    (ha : a.val = seg * 2^30 + buf.length) (hl : buf.length < 2^30)
    (h : buf'.val = buf.val ++ mem.TAG_SET :: (ys ++ W))
    (hy : ys.map toU8 = le32 w) (hw : w.toNat = vs.length)
    (hW : W.map toU8 = refs.flatMap (fun x => le32 (toU32 x))) (hrl : refs.length = vs.length)
    (hall : ∀ v ∈ vs, ∃ e ∈ refs, Holds seg (toBytes buf) v (toU32 e))
    (hin : ∀ e ∈ refs, (∃ v ∈ vs, Holds seg (toBytes buf) v (toU32 e)) ∧ e.val < a.val) :
    Holds seg (toBytes buf') (.set (.mk vs)) (toU32 a) := by
  intro m hm
  obtain ⟨hg, ho, hz⟩ := at_addr hm ha hl
  have hyl : ys.length = 4 := by
    have := congrArg List.length hy; simpa [le32] using this
  have hWl : W.length = 4 * refs.length := by
    have := congrArg List.length hW
    rw [List.length_map] at this
    rw [this, length_flatMap_le32]
  have hlen := length_app h
  have hL : (mem.TAG_SET :: (ys ++ W)).map toU8 = toU8 mem.TAG_SET :: (le32 w ++
      refs.flatMap (fun x => le32 (toU32 x))) := by
    simp only [List.map_cons, List.map_append, hy, hW]
  have hc : readU32 (toBytes buf') (buf.length + 1) = w :=
    readU32_app h (by simp; omega) (by
      rw [hL, List.drop_succ_cons, List.drop_zero]; exact List.take_left' (le32_length w))
  have hcount : m.count (toU32 a) = vs.length := by
    simp only [Mem.count]; rw [hg, ho, hc, hw]
  have helem : ∀ k, k < refs.length → m.setElem (toU32 a) k = toU32 refs[k]! := by
    intro k hk
    simp only [Mem.setElem]
    rw [hg, ho, Nat.add_assoc, Nat.mul_comm k 4]
    refine readU32_app h (by simp; omega) ?_
    rw [hL, ← List.drop_drop, show (5:Nat) = 1 + 4 from rfl, ← List.drop_drop, List.drop_one,
      List.tail_cons, List.drop_left' (le32_length w), drop_flatMap_block _ 4 (fun _ => rfl),
      List.drop_eq_getElem_cons hk, List.flatMap_cons, getElem!_pos refs k hk]
    exact List.take_left' (le32_length _)
  have helems : m.setElems (toU32 a) = refs.map toU32 := by
    apply List.ext_getElem
    · simp [Mem.setElems, hcount, hrl]
    · intro k h1 h2
      simp only [Mem.setElems, List.getElem_map, List.getElem_range]
      rw [helem k (by simpa using h2), getElem!_pos refs k (by simpa using h2)]
  have hb' : BExt (toBytes buf) (toBytes buf') := bext_toBytes h
  simp only [OCorr, Mem.tag]
  rw [hcount, helems]
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [hg, ho, readU8_app0 h (by simp), hL]; exact toU8_TAG_SET
  · rw [ho, hz, hlen]; simp [hyl, hWl, hrl]; omega
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    rw [toU32_lt_iff]; exact (hin x hx).2
  · refine OAllIn_iff.mpr (fun v hv => ?_)
    obtain ⟨e, he, hh⟩ := hall v hv
    exact ⟨_, List.mem_map_of_mem he, (hh.extend hs hb') m hm⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    obtain ⟨v, hv, hh⟩ := (hin x hx).1
    exact OInVals_iff.mpr ⟨v, hv, (hh.extend hs hb') m hm⟩

theorem segIs_ofVecs4 (b : alloc.vec.Vec Std.U8) (s : Nat) :
    SegIs (Mem.ofVecs b b b b) s (toBytes b) := by
  intro x _
  simp only [Mem.seg, Mem.ofVecs]
  split_ifs <;> rfl

/-- The elements of a set packed so far: `refs[k]` holds `ws[k]`, below `top`. -/
def ElemsAt (seg : Nat) (b : ByteArray) (top : Nat) (ws : List Value) (refs : List Std.U32) : Prop :=
  ∀ k (h1 : k < refs.length) (h2 : k < ws.length), Holds seg b ws[k] (toU32 refs[k]) ∧ refs[k].val < top

theorem nodup_of_wf {vs : List Value} (h : (Set.mk vs).WellFormed) : vs.Nodup :=
  nodup_of_sortedBy ((Set.wf_iff_sorted _).mp h)

theorem pack_set_loop_ok (hplat : System.Platform.numBits = 64) {vs ws : List Value}
    {es : alloc.vec.Vec pack.PValue} (hl : ws.length = es.length)
    (hv : ∀ i (h1 : i < ws.length) (h2 : i < es.length), PackOK ws[i] es.val[i])
    (hm : ∀ x, x ∈ ws ↔ x ∈ vs) (hc : Canonical (.set (.mk vs)))
    {seg : Std.U32} (depth : Std.U32) (hs : seg.val < 4) (buf0 : alloc.vec.Vec Std.U8)
    (st : alloc.vec.Vec Std.U32) (n : Std.Usize) (hn : n.val = es.length) :
    ∀ (i : Std.Usize) (buf : alloc.vec.Vec Std.U8) (refs : alloc.vec.Vec Std.U32) (a : Std.U32)
      (buf' : alloc.vec.Vec Std.U8) (st' : alloc.vec.Vec Std.U32),
      i.val ≤ n.val → (∃ xs, buf.val = buf0.val ++ xs) → refs.length = i.val →
      ElemsAt seg.val (toBytes buf) (seg.val * 2^30 + buf.length) ws refs.val →
      pack.pack_set_in_loop buf seg es depth st n refs i = ok (.Ok a, buf', st') →
      st' = st ∧ Packed seg buf0 buf' (.set (.mk vs)) a := by
  have hU := usize_max_ge hplat
  intro i
  induction hkk : n.val - i.val generalizing i with
  | zero =>
    intro buf refs a buf' st' hi hb hrl hf h
    rw [pack.pack_set_in_loop] at h
    have : ¬ (i < n) := by scalar_tac
    simp only [this, ite_false] at h
    have hin : i.val = n.val := by omega
    have hrw : refs.length = ws.length := by omega
    -- `dedup`, reading the elements from `buf`
    obtain ⟨refs1, hd, h⟩ := bind_eq_ok.mp h
    have hcw : ∀ v ∈ ws, Canonical v := by
      intro v hv
      simp only [Canonical] at hc
      exact CanonicalList_iff.mp hc.2 v ((hm v).mp hv)
    have hB : ∀ k (h1 : k < refs.length) (h2 : k < ws.length),
        OCorr (Mem.ofVecs buf buf buf buf) ws[k] (toU32 refs.val[k]) :=
      fun k h1 h2 => (hf k h1 h2).1 _ (segIs_ofVecs4 buf _)
    have hrel : HoldsAll (Mem.ofVecs buf buf buf buf) ws refs.val := by
      refine List.forall₂_iff_get.mpr ⟨by simp [alloc.vec.Vec.length] at hrw; omega, fun k h1 h2 => ?_⟩
      exact hB k h2 h1
    have hd1 := ok_of_spec (dedup_sum_spec buf buf buf buf hplat refs hrel hcw) hd
    have hd2 := dedup_sum_sub buf buf buf buf hd
    have hnd : vs.Nodup := by simp only [Canonical] at hc; exact nodup_of_wf hc.1
    have hr1l : refs1.length = vs.length := by
      have h1 := hd1.length_eq
      have hp : (firstOccs ws).Perm vs := (List.perm_ext_iff_of_nodup (nodup_firstOccs ws) hnd).mpr
        (fun x => by rw [mem_firstOccs]; exact hm x)
      simp only [alloc.vec.Vec.length]; rw [← h1, hp.length_eq]
    -- an address of `refs1` is one of `refs`
    have hsub : ∀ e ∈ refs1.val, ∃ k, ∃ (h1 : k < refs.length) (h2 : k < ws.length),
        refs.val[k] = e := by
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hd2 e he)
      exact ⟨k, hk, by vomega, rfl⟩
    rw [seg_max_eq] at h
    simp only [bind_ok] at h
    obtain ⟨i3, h3, h⟩ := bind_eq_ok.mp h
    have e3 := div_ok (by decide) h3
    simp only [UScalar.ofNatCore_val_eq] at e3
    split at h
    · simp at h
    rename_i hm4
    obtain ⟨i5, h5, h⟩ := bind_eq_ok.mp h
    have e5 := mul_ok h5
    obtain ⟨i6, h6, h⟩ := bind_eq_ok.mp h
    have e6 := add_ok h6
    obtain ⟨b, hb', h⟩ := bind_eq_ok.mp h
    split at h
    swap
    · simp at h
    subst b
    have hr := room_true hb'
    simp only [UScalar.ofNatCore_val_eq, alloc.vec.Vec.len_val] at e5 e6
    rw [e6, e5] at hr
    obtain ⟨a', ha, h⟩ := bind_eq_ok.mp h
    have ha' := next_addr_ok hs (by vomega) ha
    obtain ⟨i8, h8, h⟩ := bind_eq_ok.mp h
    have e8 := mul_ok h8
    obtain ⟨i9, h9, h⟩ := bind_eq_ok.mp h
    have e9 := add_ok h9
    simp only [UScalar.ofNatCore_val_eq, alloc.vec.Vec.len_val] at e8 e9
    obtain ⟨⟨o, buf1⟩, hg, h⟩ := bind_eq_ok.mp h
    obtain ⟨ho, hb1⟩ := ok_of_spec (grow_spec buf i9 (by vomega)) hg
    obtain ⟨⟨y, back⟩, hy, h⟩ := bind_eq_ok.mp h
    obtain ⟨-, hback⟩ := idx_mut_ok hy
    simp only at hback
    subst hback
    obtain ⟨i10, h10, h⟩ := bind_eq_ok.mp h
    have e10 := add_ok h10
    obtain ⟨i12, h12, h⟩ := bind_eq_ok.mp h
    simp only [lift, ok.injEq] at h12
    obtain ⟨buf3, hb3, h⟩ := bind_eq_ok.mp h
    obtain ⟨i13, h13, h⟩ := bind_eq_ok.mp h
    have e13 := add_ok h13
    obtain ⟨buf4, hb4, h⟩ := bind_eq_ok.mp h
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [UScalar.ofNatCore_val_eq] at e10 e13
    rw [e8] at e9
    have hb2 : (buf1.set o mem.TAG_SET).val =
        (buf.val ++ [mem.TAG_SET]) ++ List.replicate 4 0#u8 ++ List.replicate (4 * refs1.length) 0#u8 := by
      rw [alloc.vec.Vec.set_val_eq, hb1, e9, ho]
      rw [show 5 + 4 * refs1.length = 1 + (4 + 4 * refs1.length) by omega, List.replicate_add,
        List.set_append_right _ _ (by simp [alloc.vec.Vec.length]), List.replicate_add 4]
      simp [alloc.vec.Vec.length]
    obtain ⟨ys, e3', hys⟩ := ok_of_spec (wr_u32_spec _ i10 i12 hb2 (by simp [e10, ho]) (by simp)) hb3
    have hysl : ys.length = 4 := by
      have := congrArg List.length hys; simpa [le32] using this
    obtain ⟨W, e4', hW⟩ := ok_of_spec (wr_words_spec buf3 i13 refs1 0#usize (alloc.vec.Vec.len refs1)
      (by simp) (P := buf.val ++ [mem.TAG_SET] ++ ys) (R := List.replicate (4 * refs1.length) 0#u8) e3'
      (by simp [e13, ho, hysl]) (by simp)) hb4
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero, alloc.vec.Vec.len_val] at hW e4'
    rw [List.take_of_length_le (by simp)] at hW
    have e4'' : buf4.val = buf.val ++ mem.TAG_SET :: (ys ++ W) := by
      rw [e4']; simp
    obtain ⟨xs, hxs⟩ := hb
    refine ⟨rfl, ⟨⟨xs ++ mem.TAG_SET :: (ys ++ W), by rw [e4'', hxs]; simp⟩,
      ⟨buf.length, ha', by rw [length_app hxs]; omega, by rw [length_app e4'']; simp⟩, ?_, ?_⟩⟩
    · rw [length_app e4'']; simp [hysl]
      have := congrArg List.length hW
      simp only [List.length_map] at this
      rw [this, length_flatMap_le32]; vomega
    · refine holds_set hs ha' (by vomega) e4'' hys ?_ hW hr1l ?_ ?_
      · rw [← h12, toU32_cast_len (by simp; vomega)]; simpa using hr1l
      · -- every member of `vs` is held by an address of `refs1`
        intro v hv
        have hv' : v ∈ firstOccs ws := (mem_firstOccs ws v).mpr ((hm v).mpr hv)
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv'
        have hj' : j < refs1.val.length := by rw [← hd1.length_eq]; exact hj
        have hoc := Forall₂.getElem' hd1 j hj hj'
        obtain ⟨k, hk1, hk2, hk⟩ := hsub _ (List.getElem_mem hj')
        refine ⟨_, List.getElem_mem hj', ?_⟩
        have hwk : ws[k] = (firstOccs ws)[j] :=
          OCorr.unique (hcw _ (List.getElem_mem hk2))
            (hcw _ ((mem_firstOccs ws _).mp (List.getElem_mem hj))) (hk ▸ hB k hk1 hk2) hoc
        rw [← hwk, ← hk]
        exact (hf k hk1 hk2).1
      · intro e he
        obtain ⟨k, hk1, hk2, rfl⟩ := hsub e he
        obtain ⟨x1, x2⟩ := hf k hk1 hk2
        exact ⟨⟨ws[k], (hm _).mp (List.getElem_mem hk2), x1⟩, by rw [ha']; exact x2⟩
  | succ kk ih =>
    intro buf refs a buf' st' hi hb hrl hf h
    rw [pack.pack_set_in_loop] at h
    have hlt : i < n := by scalar_tac
    simp only [hlt, ite_true] at h
    obtain ⟨p, hp, h⟩ := bind_eq_ok.mp h
    have hp' := idx_ok hp
    have hie : i.val < es.length := by omega
    have hiw : i.val < ws.length := by omega
    rw [List.getElem?_eq_getElem hie, Option.some.injEq] at hp'
    obtain ⟨i1, -, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨r, buf1, st1⟩, hr, h⟩ := bind_eq_ok.mp h
    rcases r with e | err
    swap
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok.mp h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    rw [← hcf] at h
    obtain ⟨refs1, hrefs1, h⟩ := bind_eq_ok.mp h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
    have ei2 := add_ok hi2
    simp only [UScalar.ofNatCore_val_eq] at ei2
    have hv' : PackOK ws[i.val] p := by
      have := hv i.val hiw hie; rw [hp'] at this; exact this
    obtain ⟨hst1e, ⟨xs1, e1⟩, ⟨o1, ho1, ho1', ho1''⟩, hle1, hh1⟩ := hv' _ _ _ _ _ _ _ hs hr
    rw [hst1e] at h
    have h1 := push_ok hrefs1
    obtain ⟨xs, hxs⟩ := hb
    have hl1 := length_app e1
    refine ih i2 (by omega) buf1 refs1 a buf' st' (by omega)
      ⟨xs ++ xs1, by rw [e1, hxs]; simp⟩ (by simp [alloc.vec.Vec.length, h1] at hrl ⊢; omega) ?_ h
    intro j hj1 hj2
    simp only [h1, List.length_append, List.length_singleton] at hj1
    by_cases hj : j < refs.length
    · simp only [h1, List.getElem_append_left hj]
      obtain ⟨x1, x2⟩ := hf j hj hj2
      exact ⟨x1.app hs e1, by omega⟩
    · have hji : j = refs.length := by vomega
      subst hji
      simp only [h1, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      have key : ∀ j (hj : j = i.val) (h2 : j < ws.length),
          Holds seg.val (toBytes buf1) ws[j] (toU32 e) ∧ e.val < seg.val * 2^30 + buf1.length := by
        intro j hj h2; subst hj
        exact ⟨hh1, by rw [ho1]; omega⟩
      exact key _ hrl hj2

/-- `pack_set_in` on elements related to `ws` writes the set `vs` (`ws` has the members of
    `vs`) and leaves `st` as it was. -/
theorem pack_set_in_ok (hplat : System.Platform.numBits = 64) {vs ws : List Value}
    {es : alloc.vec.Vec pack.PValue} (hl : ws.length = es.length)
    (hv : ∀ i (h1 : i < ws.length) (h2 : i < es.length), PackOK ws[i] es.val[i])
    (hm : ∀ x, x ∈ ws ↔ x ∈ vs) (hc : Canonical (.set (.mk vs)))
    {buf buf' : alloc.vec.Vec Std.U8} {seg depth a : Std.U32} {st st' : alloc.vec.Vec Std.U32}
    (hs : seg.val < 4) (h : pack.pack_set_in buf seg es depth st = ok (.Ok a, buf', st')) :
    st' = st ∧ Packed seg buf buf' (.set (.mk vs)) a := by
  rw [pack.pack_set_in] at h
  split at h
  · simp at h
  exact pack_set_loop_ok hplat hl hv hm hc depth hs buf st _ (by simp) 0#usize buf _ a buf' st'
    (by simp) ⟨[], by simp⟩ (by simp [alloc.vec.Vec.with_capacity]) (fun k h1 => by
      simp [alloc.vec.Vec.with_capacity] at h1) h

/-! ### The spec of the packers -/

/-- `pack_value_in` on `pv` related to the canonical value `v` writes `v`: on `Ok a`, the
    segment was appended to, `st` is unchanged, `a` is an address of segment `seg` at an offset
    inside the appended bytes, and `a` holds `v` in every memory whose segment `seg` is the new
    buffer. -/
theorem pack_value_in_ok (hplat : System.Platform.numBits = 64) :
    ∀ {v : Value} {pv : pack.PValue}, VR v pv → Canonical v → PackOK v pv := by
  intro v pv h
  induction h with
  | bool b => exact fun _ => pack_bool_ok b
  | long i => exact fun _ => pack_long_ok hplat i
  | dec i => exact fun _ => pack_dec_ok hplat i
  | dt i => exact fun _ => pack_dt_ok hplat i
  | dur i => exact fun _ => pack_dur_ok hplat i
  | str s bs hb => exact fun _ => pack_str_val_ok hplat s bs hb
  | uid u ty eid ht he => exact fun _ => pack_uid_val_ok hplat u ty eid ht he
  | ip ip v6 pre hi lo hf => exact fun _ => pack_ip_ok hplat ip v6 pre hi lo hf
  | set vs ws es hl he hm ih =>
    intro hc buf seg depth st a buf' st' hs h
    rw [pack.pack_value_in] at h
    have hcw : ∀ v ∈ ws, Canonical v := by
      intro v hv
      simp only [Canonical] at hc
      exact CanonicalList_iff.mp hc.2 v ((hm v).mp hv)
    exact pack_set_in_ok hplat hl (fun i h1 h2 => ih i h1 h2 (hcw _ (List.getElem_mem h1))) hm hc hs h
  | record kvs fs hl hk hv ih =>
    intro hc buf seg depth st a buf' st' hs h
    rw [pack.pack_value_in] at h
    have hcf : ∀ kv ∈ kvs, Canonical kv.2 := by
      simp only [Canonical] at hc
      exact CanonicalFields_iff.mp hc.2
    exact pack_record_in_ok hplat hl hk (fun i h1 h2 => ih i h1 h2 (hcf _ (List.getElem_mem h2))) hs h

/-- `pack_record_in` on fields related to the canonical record `kvs`. -/
theorem pack_record_in_spec (hplat : System.Platform.numBits = 64) {kvs : List (Attr × Value)}
    {fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)} (hr : RR kvs fs)
    (hc : Canonical (.record (.mk kvs)))
    {buf buf' : alloc.vec.Vec Std.U8} {seg depth a : Std.U32} {st st' : alloc.vec.Vec Std.U32}
    (hs : seg.val < 4) (h : pack.pack_record_in buf seg fs depth st = ok (.Ok a, buf', st')) :
    st' = st ∧ Packed seg buf buf' (.record (.mk kvs)) a := by
  have hv := pack_value_in_ok hplat (VR.record_iff.mpr hr) hc
  refine hv buf seg depth st a buf' st' hs ?_
  rw [pack.pack_value_in]; exact h

/-- `pack_set_in` on elements related to the canonical set `vs`. -/
theorem pack_set_in_spec (hplat : System.Platform.numBits = 64) {vs : List Value}
    {es : alloc.vec.Vec pack.PValue} (hr : VR (.set (.mk vs)) (.Set es))
    (hc : Canonical (.set (.mk vs)))
    {buf buf' : alloc.vec.Vec Std.U8} {seg depth a : Std.U32} {st st' : alloc.vec.Vec Std.U32}
    (hs : seg.val < 4) (h : pack.pack_set_in buf seg es depth st = ok (.Ok a, buf', st')) :
    st' = st ∧ Packed seg buf buf' (.set (.mk vs)) a := by
  have hv := pack_value_in_ok hplat hr hc
  refine hv buf seg depth st a buf' st' hs ?_
  rw [pack.pack_value_in]; exact h

/-- `pack_value` (a fresh field stack). -/
theorem pack_value_spec (hplat : System.Platform.numBits = 64) {v : Value} {pv : pack.PValue}
    (hr : VR v pv) (hc : Canonical v) {buf buf' : alloc.vec.Vec Std.U8} {seg depth a : Std.U32}
    (hs : seg.val < 4) (h : pack.pack_value buf seg pv depth = ok (.Ok a, buf')) :
    Packed seg buf buf' v a := by
  unfold pack.pack_value at h
  obtain ⟨⟨r, buf1, st1⟩, h1, h⟩ := bind_eq_ok.mp h
  obtain ⟨rfl, rfl⟩ : r = .Ok a ∧ buf1 = buf' := by simpa using h
  exact (pack_value_in_ok hplat hr hc _ _ _ _ _ _ _ hs h1).2

/-- `pack_uid` (the request's principal, action and resource). -/
theorem pack_uid_spec (hplat : System.Platform.numBits = 64) {u : EntityUID}
    {ty eid buf buf' : alloc.vec.Vec Std.U8} (ht : ty.val.map toU8 = utf8 (encName u.ty))
    (he : eid.val.map toU8 = utf8 u.eid) {seg a : Std.U32} (hs : seg.val < 4)
    (h : pack.pack_uid buf seg ty eid = ok (.Ok a, buf')) :
    Packed seg buf buf' (.prim (.entityUID u)) a ∧ a.val = seg.val * 2^30 + buf.length := by
  have hv := pack_uid_val_ok hplat u ty eid ht he buf seg 0#u32 (alloc.vec.Vec.new _) a buf'
    (alloc.vec.Vec.new _) hs (by rw [pack.pack_value_in]; simp [h])
  exact ⟨hv.2, (pack_uid_ok hplat hs h).1⟩

/-- `pack_record_in` on fields related to a canonical value `v`; `v` is then a record. -/
theorem pack_record_in_value (hplat : System.Platform.numBits = 64) {v : Value}
    {fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)} (hr : VR v (.Record fs))
    (hc : Canonical v) {buf buf' : alloc.vec.Vec Std.U8} {seg depth a : Std.U32}
    {st st' : alloc.vec.Vec Std.U32} (hs : seg.val < 4)
    (h : pack.pack_record_in buf seg fs depth st = ok (.Ok a, buf', st')) :
    st' = st ∧ Packed seg buf buf' v a := by
  have hv := pack_value_in_ok hplat hr hc
  refine hv buf seg depth st a buf' st' hs ?_
  rw [pack.pack_value_in]; exact h

theorem Packed.bext {seg : Std.U32} {buf buf' : alloc.vec.Vec Std.U8} {v : Value} {a : Std.U32}
    (h : Packed seg buf buf' v a) : BExt (toBytes buf) (toBytes buf') := by
  obtain ⟨xs, hx⟩ := h.ext; exact bext_toBytes hx

theorem bext_trans {a b c : ByteArray} (h1 : BExt a b) (h2 : BExt b c) : BExt a c :=
  List.IsPrefix.trans h1 h2

/-! ### The request -/

theorem segIs_rq (st rq li wk : alloc.vec.Vec Std.U8) : SegIs (Mem.ofVecs st rq li wk) 1 (toBytes rq) := by
  intro x hx
  simp only [Mem.seg, Mem.ofVecs, hx]
  simp

theorem segIs_st (st rq li wk : alloc.vec.Vec Std.U8) : SegIs (Mem.ofVecs st rq li wk) 0 (toBytes st) := by
  intro x hx
  simp only [Mem.seg, Mem.ofVecs, hx]
  simp

/-- The request fields of `EnvR` (`Step.lean`), for the request segment `rq`: the four addresses
    of `vars` hold the principal, the action, the resource and the erased context, whatever the
    other segments. -/
structure ReqR (rq : alloc.vec.Vec Std.U8) (req : Request) (vars : exec.Vars) : Prop where
  principal : ∀ st li wk, OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID req.principal))
    (toU32 vars.principal)
  action : ∀ st li wk, OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID req.action))
    (toU32 vars.action)
  resource : ∀ st li wk, OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID req.resource))
    (toU32 vars.resource)
  context : ∀ st li wk, OCorr (Mem.ofVecs st rq li wk)
    (Cedarx.InstrSem.erase (.record req.context)) (toU32 vars.context)
  ctxCanon : Canonical (Cedarx.InstrSem.erase (.record req.context))

/-- The packer arguments of a request: the type bytes and the id bytes of the principal, the
    action and the resource, and the context fields. -/
structure ReqArgs (req : Request) (pt pe at' ae rt re : alloc.vec.Vec Std.U8)
    (ctx : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)) : Prop where
  pt : pt.val.map toU8 = utf8 (encName req.principal.ty)
  pe : pe.val.map toU8 = utf8 req.principal.eid
  at' : at'.val.map toU8 = utf8 (encName req.action.ty)
  ae : ae.val.map toU8 = utf8 req.action.eid
  rt : rt.val.map toU8 = utf8 (encName req.resource.ty)
  re : re.val.map toU8 = utf8 req.resource.eid
  ctx : VR (Cedarx.InstrSem.erase (.record req.context)) (.Record ctx)
  canon : Canonical (Cedarx.InstrSem.erase (.record req.context))

/-- `PackedRequest::repack` (`src/request.rs`): `pack_uid` of the principal, the action and the
    resource, then `pack_record_in` of the context, into one buffer of segment 1 (`SEG_REQUEST`)
    from empty. The four returned addresses hold the request. -/
theorem request_spec (hplat : System.Platform.numBits = 64) {req : Request}
    {pt pe at' ae rt re : alloc.vec.Vec Std.U8} {ctx : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)}
    (hargs : ReqArgs req pt pe at' ae rt re ctx)
    {b1 b2 b3 rq : alloc.vec.Vec Std.U8} {st st' : alloc.vec.Vec Std.U32} {depth ap aa ar ac : Std.U32}
    (h1 : pack.pack_uid (alloc.vec.Vec.new Std.U8) 1#u32 pt pe = ok (.Ok ap, b1))
    (h2 : pack.pack_uid b1 1#u32 at' ae = ok (.Ok aa, b2))
    (h3 : pack.pack_uid b2 1#u32 rt re = ok (.Ok ar, b3))
    (h4 : pack.pack_record_in b3 1#u32 ctx depth st = ok (.Ok ac, rq, st')) :
    ReqR rq req ⟨ap, aa, ar, ac⟩ ∧ st' = st := by
  have hs : (1#u32 : Std.U32).val < 4 := by decide
  obtain ⟨p1, -⟩ := pack_uid_spec hplat hargs.pt hargs.pe hs h1
  obtain ⟨p2, -⟩ := pack_uid_spec hplat hargs.at' hargs.ae hs h2
  obtain ⟨p3, -⟩ := pack_uid_spec hplat hargs.rt hargs.re hs h3
  obtain ⟨hst, p4⟩ := pack_record_in_value hplat hargs.ctx hargs.canon hs h4
  have e34 := p4.bext
  have e24 := bext_trans p3.bext e34
  have e14 := bext_trans p2.bext e24
  have hs' : (1#u32 : Std.U32).val = 1 := by decide
  refine ⟨⟨fun st li wk => ?_, fun st li wk => ?_, fun st li wk => ?_, fun st li wk => ?_,
    hargs.canon⟩, hst⟩
  · have := (p1.holds.extend hs e14) (Mem.ofVecs st rq li wk)
    rw [hs'] at this; exact this (segIs_rq st rq li wk)
  · have := (p2.holds.extend hs e24) (Mem.ofVecs st rq li wk)
    rw [hs'] at this; exact this (segIs_rq st rq li wk)
  · have := (p3.holds.extend hs e34) (Mem.ofVecs st rq li wk)
    rw [hs'] at this; exact this (segIs_rq st rq li wk)
  · have := p4.holds (Mem.ofVecs st rq li wk)
    rw [hs'] at this; exact this (segIs_rq st rq li wk)

/-- With the literal clause, `ReqR` is `EnvR`. -/
theorem envR_of_reqR {E : Type} {st rq li wk : alloc.vec.Vec Std.U8}
    {env : Cedarx.InstrSem.Env} {la : Array UInt32} {EI : exec.Entities E}
    {vars : exec.Vars} {ents : E} (hr : ReqR rq env.req vars)
    (hlits : ∀ (l : Nat) (lit : Cedarx.Lit), env.lits[l]? = some lit →
      ∃ a, la[l]? = some a ∧
        OCorr (Mem.ofVecs st rq li wk) (Cedarx.Simulate.litValue lit) a) :
    EnvR (Mem.ofVecs st rq li wk) env la EI vars ents :=
  ⟨hlits, hr.principal st li wk, hr.action st li wk, hr.resource st li wk, hr.context st li wk,
    hr.ctxCanon⟩

/-! ### The store -/

/-- `Store::new` (`src/store.rs`): for each entity, `pack_record_in` of its attributes then of
    its tags, at depth 0, into one buffer of segment `seg`, with one field stack threaded through.
    `PackStore seg buf st items buf' st' addrs`: from `buf` and `st`, packing the field lists
    `items` (attributes, tags) returned the addresses `addrs` (attributes, tags) and left `buf'`
    and `st'`. -/
inductive PackStore (seg : Std.U32) :
    alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U32 →
    List (alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue) ×
      alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)) →
    alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U32 → List (Std.U32 × Std.U32) → Prop
  | nil (buf st) : PackStore seg buf st [] buf st []
  | cons {buf st fa ft rest a1 b1 st1 a2 b2 st2 bf stf addrs} :
      pack.pack_record_in buf seg fa 0#u32 st = ok (.Ok a1, b1, st1) →
      pack.pack_record_in b1 seg ft 0#u32 st1 = ok (.Ok a2, b2, st2) →
      PackStore seg b2 st2 rest bf stf addrs →
      PackStore seg buf st ((fa, ft) :: rest) bf stf ((a1, a2) :: addrs)

/-- The packer arguments of an entity: its attribute and tag fields, for the erased attributes
    and tags, which are canonical. -/
def EntArgs (it : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue) ×
    alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)) (d : EntityData) : Prop :=
  VR (Cedarx.InstrSem.erase (.record d.attrs)) (.Record it.1) ∧
  Canonical (Cedarx.InstrSem.erase (.record d.attrs)) ∧
  VR (Cedarx.InstrSem.erase (.record d.tags)) (.Record it.2) ∧
  Canonical (Cedarx.InstrSem.erase (.record d.tags))

/-- The addresses of an entity hold its erased attributes and tags in segment `seg` of `b`. -/
def EntAt (seg : Nat) (b : ByteArray) (ad : Std.U32 × Std.U32) (d : EntityData) : Prop :=
  Holds seg b (Cedarx.InstrSem.erase (.record d.attrs)) (toU32 ad.1) ∧
  Holds seg b (Cedarx.InstrSem.erase (.record d.tags)) (toU32 ad.2)

theorem EntAt.extend {seg : Nat} {b b' : ByteArray} {ad : Std.U32 × Std.U32} {d : EntityData}
    (hs : seg < 4) (h : EntAt seg b ad d) (he : BExt b b') : EntAt seg b' ad d :=
  ⟨h.1.extend hs he, h.2.extend hs he⟩

/-- The addresses returned by a sequence of packings hold, in the final buffer, the erased
    attributes and tags of the entities; the field stack is unchanged. -/
theorem pack_store_spec (hplat : System.Platform.numBits = 64) {seg : Std.U32} (hs : seg.val < 4)
    {buf : alloc.vec.Vec Std.U8} {st : alloc.vec.Vec Std.U32} {items} {bf stf addrs}
    (h : PackStore seg buf st items bf stf addrs) :
    ∀ {ds : List EntityData}, List.Forall₂ EntArgs items ds →
      BExt (toBytes buf) (toBytes bf) ∧ stf = st ∧ List.Forall₂ (EntAt seg.val (toBytes bf)) addrs ds := by
  induction h with
  | nil buf st =>
    intro ds hd
    cases hd
    exact ⟨List.prefix_refl _, rfl, .nil⟩
  | cons h1 h2 _ ih =>
    intro ds hd
    cases hd with
    | cons hx hrest =>
      obtain ⟨hva, hca, hvt, hct⟩ := hx
      obtain ⟨rfl, p1⟩ := pack_record_in_value hplat hva hca hs h1
      obtain ⟨rfl, p2⟩ := pack_record_in_value hplat hvt hct hs h2
      obtain ⟨hb, rfl, hall⟩ := ih hrest
      refine ⟨bext_trans p1.bext (bext_trans p2.bext hb), rfl, .cons ?_ hall⟩
      exact ⟨p1.holds.extend hs (bext_trans p2.bext hb), p2.holds.extend hs hb⟩

/-- The index part of the store (`entity`, `attrs`, `tags`, `is_ancestor` of the `Entities`
    instance; Index.lean proves it for `SortedIndex`), which this file does not prove: on the key bytes of every UID
    `u`, `entity` returns `none` when `es` does not have `u`, and otherwise an id whose `attrs`
    and `tags` are the addresses `addrs[k]` returned when packing the entity `ds[k] = es[u]`, and
    whose `is_ancestor` decides the ancestors of `ds[k]`. -/
def IndexR {E : Type} (EI : exec.Entities E) (ents : E) (es : Entities) (ds : List EntityData)
    (addrs : List (Std.U32 × Std.U32)) : Prop :=
  ∀ u s o n, KeyAt s o n u → ∃ r, (∀ a, EI.entity ents a s o n = ok r) ∧
    match r with
    | none => es.find? u = none
    | some id => ∃ k, ∃ (hk : k < ds.length) (hk' : k < addrs.length), es.find? u = some ds[k] ∧
        EI.attrs ents id = ok addrs[k].1 ∧ EI.tags ents id = ok addrs[k].2 ∧
        ∀ u' s o n, KeyAt s o n u' →
          ∃ b, EI.is_ancestor ents id s o n = ok b ∧ (b = true ↔ u' ∈ ds[k].ancestors)

/-- `Store::new` from an empty buffer in segment 0 (`SEG_STORE`), with the index hypothesis,
    gives `StoreR` for the final buffer as the store segment. -/
theorem storeR_of_pack (hplat : System.Platform.numBits = 64) {E : Type} {EI : exec.Entities E}
    {ents : E} {es : Entities} {ds : List EntityData} {st : alloc.vec.Vec Std.U32} {items}
    {bf stf addrs} (h : PackStore 0#u32 (alloc.vec.Vec.new Std.U8) st items bf stf addrs)
    (hargs : List.Forall₂ EntArgs items ds) (hidx : IndexR EI ents es ds addrs)
    (rq li wk : alloc.vec.Vec Std.U8) :
    StoreR (Mem.ofVecs bf rq li wk) EI ents es := by
  have hs : (0#u32 : Std.U32).val < 4 := by decide
  obtain ⟨-, -, hall⟩ := pack_store_spec hplat hs h hargs
  have hs0 : (0#u32 : Std.U32).val = 0 := by decide
  rw [hs0] at hall
  intro a u s o n _ hk
  obtain ⟨r, hr, hm⟩ := hidx u s o n hk
  refine ⟨r, hr a, ?_⟩
  cases r with
  | none => exact hm
  | some id =>
    obtain ⟨k, hk1, hk2, hf, ha, ht, hanc⟩ := hm
    obtain ⟨h1, h2⟩ := Forall₂.getElem' hall k hk2 hk1
    obtain ⟨-, hca, -, hct⟩ := Forall₂.getElem' hargs k (by rw [hargs.length_eq]; exact hk1) hk1
    exact ⟨ds[k], hf, ⟨⟨_, ha, hca, h1 _ (segIs_st bf rq li wk)⟩, ⟨_, ht, hct, h2 _ (segIs_st bf rq li wk)⟩,
      hanc⟩⟩

end KernelProofs.Pack
