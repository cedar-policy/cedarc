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
import CedarxProofs.Readers
import CedarxProofs.Mem
import CedarxProofs.Eq

/-!
# Building sets and records in the working arena

The Rust instructions `MkSet` and `MkRec` (`exec::op_mkset`, `exec::op_mkrec`) are the only
ones that write: they append the cells they need by address (`ensure_ref`), then the container
(`push_set`, `push_rec`), to the working segment `wk`.

* Appending to `wk` keeps every value relation (`OCorr.extend`, `CellO.extend`): every reader
  `OCorr` uses at an address is in range of the segment of the address.
* `next_addr`, `push_u32`, `push_u64`, `ensure_ref`, `push_set`, `push_rec`: the bytes they
  append, and the value relation at the address they return.
* `mem.dedup` keeps the first occurrence of each value (`firstOccs`), deciding equality of
  values with `ref_eq` (`ref_eq_corr`).
* `op_mkset` builds `.set (Set.make vs)` and `op_mkrec` builds `.record (Map.make (ks.zip vs))`,
  the values `InstrSem.exec1` pushes for `.mkSet n` and `.mkRecord ks`.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace CedarxProofs

/-- Every segment of `m'` is the segment of `m` followed by more bytes. -/
def MExt (m m' : Mem) : Prop := ∀ a, BExt (m.seg a) (m'.seg a)

section Extend
variable {m m' : Mem} (he : MExt m m')
include he

theorem MExt.size_le (a : UInt32) : m.size a ≤ m'.size a := (he a).size_le

theorem MExt.strLen {a : UInt32} (h : Mem.off a + 5 ≤ m.size a) : m'.strLen a = m.strLen a := by
  simp only [Mem.strLen, (he a).readU32 (show Mem.off a + 1 + 4 ≤ (m.seg a).size from by
    simp only [Mem.size] at h; omega)]

theorem MExt.count {a : UInt32} (h : Mem.off a + 5 ≤ m.size a) : m'.count a = m.count a := by
  simp only [Mem.count, (he a).readU32 (show Mem.off a + 1 + 4 ≤ (m.seg a).size from by
    simp only [Mem.size] at h; omega)]

theorem MExt.tag {a : UInt32} (h : Mem.off a + 1 ≤ m.size a) : m'.tag a = m.tag a := by
  simp only [Mem.tag, (he a).readU8 (show Mem.off a < (m.seg a).size from by
    simp only [Mem.size] at h; omega)]

theorem MStrAt.extend {a : UInt32} {s : String} (h : MStrAt m a s) : MStrAt m' a s := by
  obtain ⟨h1, h2⟩ := h
  have hl := he.strLen (a := a) (by omega)
  have hs := he.size_le a
  refine ⟨by omega, ?_⟩
  rw [hl, (he a).bytesAt (by simp only [Mem.size] at h1; omega)]
  exact h2

theorem MUidAt.extend {a : UInt32} {ty eid : String} (h : MUidAt m a ty eid) :
    MUidAt m' a ty eid := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hs := he.size_le a
  simp only [Mem.uidKeyLen] at h1 h4
  have ht : m'.uidTl a = m.uidTl a := by
    simp only [Mem.uidTl, (he a).readU32 (show Mem.off a + 1 + 4 ≤ (m.seg a).size from by
      simp only [Mem.size] at h1; omega)]
  have hel : m'.uidEl a = m.uidEl a := by
    simp only [Mem.uidEl, ht, (he a).readU32 (show Mem.off a + 5 + m.uidTl a + 4 ≤ (m.seg a).size
      from by simp only [Mem.size] at h1; omega)]
  have hk : m'.uidKeyLen a = m.uidKeyLen a := by simp only [Mem.uidKeyLen, ht, hel]
  refine ⟨by rw [hk, Mem.uidKeyLen]; omega, by rw [ht]; exact h2, by rw [hel]; exact h3, ?_⟩
  rw [hk, (he a).bytesAt (by simp only [Mem.size, Mem.uidKeyLen] at h1 ⊢; omega)]
  exact h4

theorem MExt.setElems {a : UInt32} (h : Mem.off a + 5 + 4 * m.count a ≤ m.size a) :
    m'.setElems a = m.setElems a := by
  have hc := he.count (a := a) (by omega)
  simp only [Mem.setElems, hc]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  simp only [Mem.setElem, (he a).readU32 (show Mem.off a + 5 + i * 4 + 4 ≤ (m.seg a).size from by
    simp only [Mem.size] at h
    have : i * 4 + 4 ≤ 4 * m.count a := by rw [Nat.mul_comm]; omega
    omega)]

theorem MExt.recFields {a : UInt32} (h : Mem.off a + 5 + 8 * m.count a ≤ m.size a) :
    m'.recFields a = m.recFields a := by
  have hc := he.count (a := a) (by omega)
  simp only [Mem.recFields, hc]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  have : i * 8 + 8 ≤ 8 * m.count a := by rw [Nat.mul_comm]; omega
  simp only [Mem.size] at h
  simp only [Mem.recField, (he a).readU32 (show Mem.off a + 5 + i * 8 + 4 ≤ (m.seg a).size from by
    omega), (he a).readU32 (show Mem.off a + 5 + i * 8 + 4 + 4 ≤ (m.seg a).size from by omega)]

theorem MCorr.extend_prim {p : Prim} {a : UInt32} (h : MCorr m (.prim p) a) :
    MCorr m' (.prim p) a := by
  have hs := he.size_le a
  rcases p with b | i | s | u <;> simp only [MCorr] at h ⊢
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨by rw [he.tag (by omega)]; exact h1, by omega, ?_⟩
    simp only [Mem.readBool] at h3 ⊢
    rw [(he a).readU8 (by simp only [Mem.size] at h2; omega)]; exact h3
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨by rw [he.tag (by omega)]; exact h1, by omega, ?_⟩
    simp only [Mem.readInt, readI64] at h3 ⊢
    rw [(he a).readU64 (by simp only [Mem.size] at h2; omega)]; exact h3
  · obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [he.tag (by have := h2.1; omega)]; exact h1, h2.extend he⟩
  · obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [he.tag (by have := h2.1; omega)]; exact h1, h2.extend he⟩

theorem OCorr.extend_aux :
    ∀ n (v : Value), sizeOf v < n → ∀ a, OCorr m v a → OCorr m' v a := by
  intro n
  induction n with
  | zero => intro v h; omega
  | succ n ih =>
  intro v hs a h
  have hsz := he.size_le a
  rcases v with ⟨p⟩ | ⟨⟨vs⟩⟩ | ⟨⟨kvs⟩⟩ | ⟨x⟩
  · simp only [OCorr] at h ⊢; exact h.extend_prim he
  · simp only [OCorr] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have hc := he.count (a := a) (by omega)
    have he' := he.setElems h2
    rw [hc, he', he.tag (by omega)]
    refine ⟨h1, by omega, h3, h4, OAllIn_iff.mpr ?_, fun e hm => OInVals_iff.mpr ?_⟩
    · intro v hv
      obtain ⟨e, hm, hve⟩ := OAllIn_iff.mp h5 v hv
      exact ⟨e, hm, ih v (by have := sizeOf_lt_set hv; omega) e hve⟩
    · obtain ⟨v, hv, hve⟩ := OInVals_iff.mp (h6 e hm)
      exact ⟨v, hv, ih v (by have := sizeOf_lt_set hv; omega) e hve⟩
  · simp only [OCorr] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have hc := he.count (a := a) (by omega)
    have he' := he.recFields h2
    rw [hc, he', he.tag (by omega)]
    refine ⟨h1, by omega, h3, h4, ?_⟩
    obtain ⟨hl, hf⟩ := OFields_iff.mp h5
    refine OFields_iff.mpr ⟨hl, fun i hi => ?_⟩
    obtain ⟨hk, hv⟩ := hf i hi
    have hmem : kvs[i] ∈ kvs := List.getElem_mem _
    exact ⟨hk.extend he, ih _ (by have := sizeOf_lt_rec hmem; omega) _ hv⟩
  · rcases x with _ | ip | _ | _ <;> simp only [OCorr, MCorr] at h ⊢
    case ipaddr =>
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨by rw [he.tag (by omega)]; exact h1, by omega, ?_⟩
      rw [(he a).bytesAt (by simp only [Mem.size] at h2; omega)]; exact h3
    all_goals
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨by rw [he.tag (by omega)]; exact h1, by omega, ?_⟩
      simp only [Mem.readInt, readI64] at h3 ⊢
      rw [(he a).readU64 (by simp only [Mem.size] at h2; omega)]; exact h3

theorem OCorr.extend {v : Value} {a : UInt32} (h : OCorr m v a) : OCorr m' v a :=
  OCorr.extend_aux he (sizeOf v + 1) v (by omega) a h

theorem CellO.extend {v : Value} {c : prog.Cell} (h : CellO m v c) : CellO m' v c := by
  rcases v with ⟨⟨b⟩ | ⟨i⟩ | _ | _⟩ | _ | _ | ⟨_ | _ | _ | _⟩
  all_goals (try exact h)
  all_goals (simp only [CellO] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.extend he⟩)

end Extend

/-! #### Appending to the working segment -/

theorem MExt.ofVecs {st rq li wk wk' : alloc.vec.Vec Std.U8} {xs : List Std.U8}
    (h : wk'.val = wk.val ++ xs) : MExt (Mem.ofVecs st rq li wk) (Mem.ofVecs st rq li wk') := by
  intro a
  simp only [Mem.seg, Mem.ofVecs]
  split_ifs
  all_goals (try exact List.prefix_refl _)
  exact ⟨xs.map toU8, by simp [toBytes, h]⟩

/-- Appending to the working segment keeps `OCorr`. -/
theorem OCorr.push_wk {st rq li wk wk' : alloc.vec.Vec Std.U8} {xs : List Std.U8} {v : Value}
    {a : UInt32} (h : OCorr (Mem.ofVecs st rq li wk) v a) (hw : wk'.val = wk.val ++ xs) :
    OCorr (Mem.ofVecs st rq li wk') v a :=
  h.extend (MExt.ofVecs hw)

/-- Appending to the working segment keeps `CellO`. -/
theorem CellO.push_wk {st rq li wk wk' : alloc.vec.Vec Std.U8} {xs : List Std.U8} {v : Value}
    {c : prog.Cell} (h : CellO (Mem.ofVecs st rq li wk) v c) (hw : wk'.val = wk.val ++ xs) :
    CellO (Mem.ofVecs st rq li wk') v c :=
  h.extend (MExt.ofVecs hw)

/-! ### Writing scalars -/

@[step]
theorem seg_max_spec : mem.SEG_MAX ⦃ r => r.val = 2^30 ⦄ := by
  unfold mem.SEG_MAX
  have : (30#i32 : Std.I32).val < System.Platform.numBits := by
    have := System.Platform.numBits_eq; simp; omega
  step*
  rw [r_post, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)]; rfl

@[step]
theorem seg_work_spec : mem.SEG_WORK <<< mem.SEG_SHIFT ⦃ r => r.val = 3 * 2^30 ⦄ := by
  simp only [mem.SEG_WORK, mem.SEG_SHIFT]
  step*

/-- The result of `next_addr`: the address of the end of `wk`, or out of memory. -/
def NextAddrR (wk : alloc.vec.Vec Std.U8) (r : core.result.Result Std.U32 exec.Stop) : Prop :=
  (wk.length < 2^30 ∧ ∃ a : Std.U32, r = .Ok a ∧ a.val = 3 * 2^30 + wk.length) ∨
  (2^30 ≤ wk.length ∧ r = .Err (.Vm .OutOfMemory))

theorem next_addr_spec (wk : alloc.vec.Vec Std.U8) :
    exec.next_addr wk ⦃ r => NextAddrR wk r ⦄ := by
  unfold exec.next_addr
  step*
  · left
    refine ⟨by scalar_tac, i5, rfl, ?_⟩
    rw [i5_post, UScalar.val_or, i2_post, i4_post, UScalar.cast_val_eq]
    have hl : wk.length < 2^30 := by scalar_tac
    simp only [alloc.vec.Vec.len_val, UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (by omega), show 3 * 2^30 = 2^30 * 3 by rfl,
      Nat.two_pow_add_eq_or_of_lt hl]
  · right; exact ⟨by scalar_tac, rfl⟩

/-- An address of the working segment at offset `n`. -/
theorem wk_addr {st rq li wk : alloc.vec.Vec Std.U8} {a : Std.U32} {n : Nat}
    (ha : a.val = 3 * 2^30 + n) (hn : n < 2^30) :
    (Mem.ofVecs st rq li wk).seg (toU32 a) = toBytes wk ∧ Mem.off (toU32 a) = n := by
  rw [seg_ofVecs, off_toU32, ha]
  refine ⟨?_, by omega⟩
  simp only [segOf, ha]
  split_ifs <;> first | rfl | omega
theorem allOnes_8 : (255#8) = BitVec.allOnes 8 := rfl
theorem allOnes_32 : (4294967295#32) = BitVec.allOnes 32 := rfl

/-- An equation between bytes of a bit vector (`setWidth 8` of masks and shifts), bit by bit. -/
macro "byte_eq" : tactic => `(tactic| (ext i hi; rcases i with _|_|_|_|_|_|_|_|i <;>
  first | omega | simp [allOnes_8, allOnes_32]))

theorem push_u32_spec (wk : alloc.vec.Vec Std.U8) (v : Std.U32) (h : wk.length + 4 ≤ Usize.max) :
    mem.push_u32 wk v ⦃ wk' => ∃ xs, wk'.val = wk.val ++ xs ∧ xs.map toU8 = le32 (toU32 v) ⦄ := by
  unfold mem.push_u32
  step*
  all_goals try (simp only [List.length_append, List.length_singleton, *]; scalar_tac)
  refine ⟨[i1, i4, i7, i10], by simp [*], ?_⟩
  simp only [List.map, le32, List.cons.injEq, and_true]
  have e1 : i1.bv = i.bv.setWidth 8 := by rw [i1_post]; rfl
  have e4 : i4.bv = i3.bv.setWidth 8 := by rw [i4_post]; rfl
  have e7 : i7.bv = i6.bv.setWidth 8 := by rw [i7_post]; rfl
  have e10 : i10.bv = i9.bv.setWidth 8 := by rw [i10_post]; rfl
  have c : (255#u32 : Std.U32).bv = 255#32 := rfl
  rw [c] at i_post1 i3_post1 i6_post1 i9_post1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toBitVec_inj.mp <;>
    simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight] <;> show _ = BitVec.setWidth 8 _
  · show i1.bv = v.bv.setWidth 8
    exact (e1.trans (congrArg _ i_post1)).trans (by byte_eq)
  · show i4.bv = (v.bv >>> (8 % 32)).setWidth 8
    exact (e4.trans (congrArg _ (i3_post1.trans (congrArg (· &&& 255#32) i2_post1)))).trans
      (by byte_eq)
  · show i7.bv = (v.bv >>> (16 % 32)).setWidth 8
    exact (e7.trans (congrArg _ (i6_post1.trans (congrArg (· &&& 255#32) i5_post1)))).trans
      (by byte_eq)
  · show i10.bv = (v.bv >>> (24 % 32)).setWidth 8
    exact (e10.trans (congrArg _ (i9_post1.trans (congrArg (· &&& 255#32) i8_post1)))).trans
      (by byte_eq)
theorem toU64_toBitVec (v : Std.U64) : (toU64 v).toBitVec = v.bv := rfl
theorem push_u64_spec (wk : alloc.vec.Vec Std.U8) (v : Std.U64) (h : wk.length + 8 ≤ Usize.max) :
    mem.push_u64 wk v ⦃ wk' => ∃ xs, wk'.val = wk.val ++ xs ∧ xs.map toU8 = le64 (toU64 v) ⦄ := by
  unfold mem.push_u64
  step as ⟨i, i_post, i_post1⟩
  step as ⟨i1, i1_post⟩
  step with push_u32_spec wk i1 (by omega) as ⟨wk1, xs1, h1, b1⟩
  step as ⟨i2, i2_post, i2_post1⟩
  step as ⟨i3, i3_post⟩
  step with push_u32_spec wk1 i3 (by have := congrArg List.length b1; simp only [List.length_map, le32, List.length_cons, List.length_nil] at this; simp only [alloc.vec.Vec.length, h1, List.length_append] at h ⊢; omega) as ⟨wk2, xs2, h2, b2⟩
  refine ⟨xs1 ++ xs2, by rw [h2, h1, List.append_assoc], ?_⟩
  rw [List.map_append, b1, b2]
  have e1 : (toU32 i1).toBitVec = (v.bv &&& 4294967295#64).setWidth 32 := by
    show i1.bv = _; rw [i1_post]; show i.bv.setWidth 32 = _; exact congrArg (BitVec.setWidth 32) i_post1
  have e3 : (toU32 i3).toBitVec = (v.bv >>> 32).setWidth 32 := by
    show i3.bv = _; rw [i3_post]; show i2.bv.setWidth 32 = _; exact congrArg (BitVec.setWidth 32) i2_post1
  simp only [le32, le64, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toBitVec_inj.mp <;>
    simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, UInt64.toBitVec_toUInt8,
      UInt64.toBitVec_shiftRight, e1, e3, toU64_toBitVec] <;> byte_eq
/-! ### Materializing a cell -/

theorem push_u32_ok {wk wk' : alloc.vec.Vec Std.U8} {v : Std.U32} (h : mem.push_u32 wk v = ok wk') :
    ∃ xs, wk'.val = wk.val ++ xs ∧ xs.map toU8 = le32 (toU32 v) := by
  -- the length bound, from the last push
  have hb : wk.length + 4 ≤ Usize.max := by
    unfold mem.push_u32 at h
    simp only [lift, Std.bind_ok] at h
    obtain ⟨w1, h1, h⟩ := bind_eq_ok.mp h
    obtain ⟨i2, -, h⟩ := bind_eq_ok.mp h
    obtain ⟨w2, h2, h⟩ := bind_eq_ok.mp h
    obtain ⟨i5, -, h⟩ := bind_eq_ok.mp h
    obtain ⟨w3, h3, h⟩ := bind_eq_ok.mp h
    obtain ⟨i8, -, h⟩ := bind_eq_ok.mp h
    obtain ⟨e1, -⟩ := push_ok_len h1
    obtain ⟨e2, -⟩ := push_ok_len h2
    obtain ⟨e3, -⟩ := push_ok_len h3
    obtain ⟨-, e4⟩ := push_ok_len h
    simp only [alloc.vec.Vec.length, e1, e2, e3, List.length_append, List.length_singleton] at e4 ⊢
    omega
  obtain ⟨w, hw, hw'⟩ := of_spec (push_u32_spec wk v hb)
  rw [h] at hw; obtain rfl := ok_inj hw
  exact hw'

theorem get!_toBytes_append {w w' : alloc.vec.Vec Std.U8} {xs : List Std.U8}
    (h : w'.val = w.val ++ xs) {i : Nat} (hi : i < xs.length) :
    (toBytes w').get! (w.length + i) = toU8 xs[i] := by
  rw [toBytes_get! _ _ (by simp only [alloc.vec.Vec.length, h, List.length_append]; omega)]
  congr 1
  simp only [h, alloc.vec.Vec.length]
  rw [List.getElem_append_right (by omega)]
  simp

theorem size_wk_addr {st rq li wk : alloc.vec.Vec Std.U8} {a : Std.U32}
    (ha : a.val = 3 * 2^30 + wk.length) (hl : wk.length < 2^30) {wk' : alloc.vec.Vec Std.U8} :
    (Mem.ofVecs st rq li wk').size (toU32 a) = wk'.length ∧
    (Mem.ofVecs st rq li wk').seg (toU32 a) = toBytes wk' ∧ Mem.off (toU32 a) = wk.length := by
  obtain ⟨h1, h2⟩ := wk_addr (st := st) (rq := rq) (li := li) (wk := wk') ha hl
  refine ⟨?_, h1, h2⟩
  simp only [Mem.size, h1, toBytes_size]

/-- A boolean written at the end of `wk`. -/
theorem ocorr_bool_push {st rq li wk wk' : alloc.vec.Vec Std.U8} {a : Std.U32} {x : Std.U8}
    (ha : a.val = 3 * 2^30 + wk.length) (hl : wk.length < 2^30)
    (hw : wk'.val = wk.val ++ [mem.TAG_BOOL, x]) :
    OCorr (Mem.ofVecs st rq li wk') (.prim (.bool (toU8 x != 0))) (toU32 a) := by
  obtain ⟨hs, hg, ho⟩ := size_wk_addr (st := st) (rq := rq) (li := li) (wk' := wk') ha hl
  have hlen : wk'.length = wk.length + 2 := by
    simp only [alloc.vec.Vec.length, hw, List.length_append, List.length_cons, List.length_nil]
  simp only [OCorr, MCorr, Mem.tag, Mem.readBool, hs, hg, ho, readU8]
  refine ⟨?_, by omega, ?_⟩
  · have := get!_toBytes_append hw (i := 0) (by simp)
    simp only [Nat.add_zero] at this
    rw [this]; exact toU8_TAG_BOOL
  · rw [get!_toBytes_append hw (i := 1) (by simp)]; rfl

theorem ocorr_num_push {st rq li wk wk' : alloc.vec.Vec Std.U8} {a : Std.U32} {ys : List Std.U8}
    {w : UInt64} {t : Std.U8} {v : Value} (hv : numOf v = some w.toInt64) (htv : toU8 t = valTag v)
    (ha : a.val = 3 * 2^30 + wk.length) (hl : wk.length < 2^30)
    (hw : wk'.val = wk.val ++ t :: ys) (hy : ys.map toU8 = le64 w) :
    OCorr (Mem.ofVecs st rq li wk') v (toU32 a) := by
  obtain ⟨hs, hg, ho⟩ := size_wk_addr (st := st) (rq := rq) (li := li) (wk' := wk') ha hl
  have hyl : ys.length = 8 := by
    have := congrArg List.length hy; simpa [le64] using this
  have hlen : wk'.length = wk.length + 9 := by
    simp only [alloc.vec.Vec.length, hw, List.length_append, List.length_cons]; rw [hyl]
  rw [ocorr_num_iff hv]
  simp only [Mem.tag, Mem.readInt, hs, hg, ho, readU8, readI64]
  refine ⟨?_, by omega, ?_⟩
  · have := get!_toBytes_append hw (i := 0) (by simp)
    simp only [Nat.add_zero] at this
    rw [this]; exact htv
  · congr 1
    apply readU64_of_get!
    intro k hk
    rw [show wk.length + 1 + k = wk.length + (k + 1) by omega,
      get!_toBytes_append hw (i := k + 1) (by simp; omega)]
    simp only [List.getElem_cons_succ]
    rw [← hy, getElem!_pos _ _ (by simp; omega)]
    simp

/-- The result of materializing a cell at an address: on `Ok a`, `a` holds `v` in `m'`; the only
    error is out of memory, which happens iff `oom`. -/
def RefR (m' : Mem) (v : Value) (oom : Prop) (r : core.result.Result Std.U32 exec.Stop) : Prop :=
  (∀ a, r = .Ok a → OCorr m' v (toU32 a)) ∧ (∀ e, r = .Err e → e = .Vm .OutOfMemory) ∧
  (r = .Err (.Vm .OutOfMemory) ↔ oom)

theorem usize_max_ge (hplat : System.Platform.numBits = 64) : 2^63 ≤ Usize.max := by
  rw [usize_max_of hplat]; omega

/-- `ensure_ref` writes a boolean or an integer cell to the end of `wk` (or runs out of memory)
    and returns the address of the value of any other cell. -/
theorem ensure_ref_spec (hplat : System.Platform.numBits = 64) (st rq li wk : alloc.vec.Vec Std.U8)
    {v : Value} {c : prog.Cell} (h : CellO (Mem.ofVecs st rq li wk) v c) :
    exec.ensure_ref wk c ⦃ r wk' => ∃ xs, wk'.val = wk.val ++ xs ∧
      RefR (Mem.ofVecs st rq li wk') v
        ((valTag v = TAG_BOOL ∨ isNum (valTag v) = true) ∧ 2^30 ≤ wk.length) r ⦄ := by
  have ht := h.tag
  have hU := usize_max_ge hplat
  unfold exec.ensure_ref
  split
  · rename_i hb
    have hvb : valTag v = 0 := by rw [← ht, hb, toU8_TAG_BOOL]
    obtain ⟨b, rfl⟩ := valTag_bool hvb
    simp only [CellO, CellR] at h
    apply WP.spec_bind (next_addr_spec wk)
    intro r hr
    rcases hr with ⟨hl, a, rfl, ha⟩ | ⟨hl, rfl⟩
    · rsimp
      step as ⟨wk1, hw1⟩
      have hb' : (c.pay != 0#u64) = b := by
        have := h.2
        cases b
        · simp_all; scalar_tac
        · simp_all
      have hl1 : wk1.val.length < Usize.max := by
        have : wk.val.length < 2^30 := hl
        simp only [hw1, List.length_append, List.length_singleton]; omega
      split
      · step with alloc.vec.Vec.push_spec _ _ hl1 as ⟨wk2, hw2⟩
        refine ⟨[mem.TAG_BOOL, 1#u8], by rw [hw2, hw1]; simp, ?_, ?_, ?_⟩
        · intro a' ha'; cases ha'
          have := ocorr_bool_push (st := st) (rq := rq) (li := li) (x := 1#u8) ha hl
            (by rw [hw2, hw1]; simp)
          have e : (toU8 1#u8 != 0) = b := by rw [← hb', ‹(c.pay != 0#u64) = true›]; rfl
          rwa [e] at this
        · intro e he; cases he
        · simp only [reduceCtorEq, false_iff, not_and, not_le]; intro; exact hl
      · step with alloc.vec.Vec.push_spec _ _ hl1 as ⟨wk2, hw2⟩
        refine ⟨[mem.TAG_BOOL, 0#u8], by rw [hw2, hw1]; simp, ?_, ?_, ?_⟩
        · intro a' ha'; cases ha'
          have := ocorr_bool_push (st := st) (rq := rq) (li := li) (x := 0#u8) ha hl
            (by rw [hw2, hw1]; simp)
          have e : (toU8 0#u8 != 0) = b := by
            rw [← hb', Bool.eq_false_iff.mpr ‹¬(c.pay != 0#u64) = true›]; rfl
          rwa [e] at this
        · intro e he; cases he
        · simp only [reduceCtorEq, false_iff, not_and, not_le]; intro; exact hl
    · rsimp
      refine ⟨[], by simp, ?_⟩
      simp only [RefR]
      refine ⟨?_, ?_, ?_⟩
      · intro a ha; cases ha
      · intro e he; cases he; rfl
      · simp only [true_iff]; exact ⟨Or.inl rfl, hl⟩
  rename_i hnb
  have hvnb : valTag v ≠ TAG_BOOL := by
    intro e; apply hnb; apply toU8_inj; rw [toU8_TAG_BOOL, ht, e]
  simp only [is_num_eq, bind_ok]
  split
  · rename_i hi
    rw [ht] at hi
    obtain ⟨i, hvi⟩ := Option.isSome_iff_exists.mp (isNum_valTag.mp hi)
    obtain ⟨-, hp⟩ := h.cellR.num hvi
    apply WP.spec_bind (next_addr_spec wk)
    intro r hr
    rcases hr with ⟨hl, a, rfl, ha⟩ | ⟨hl, rfl⟩
    · rsimp
      step as ⟨wk1, hw1⟩
      have : wk.val.length < 2^30 := hl
      step with push_u64_spec wk1 c.pay (by simp only [alloc.vec.Vec.length, hw1,
        List.length_append, List.length_singleton]; omega) as ⟨wk2, ys, hw2, hy⟩
      refine ⟨c.tag :: ys, by rw [hw2, hw1]; simp, ?_, ?_, ?_⟩
      · intro a' ha'; cases ha'
        have hv' : numOf v = some (toU64 c.pay).toInt64 := by rw [hp, Int64.toInt64_toUInt64]; exact hvi
        exact ocorr_num_push hv' ht ha hl (by rw [hw2, hw1]; simp) hy
      · intro e he; cases he
      · simp only [reduceCtorEq, false_iff, not_and, not_le]; intro; exact hl
    · rsimp
      refine ⟨[], by simp, ?_, ?_, ?_⟩
      · intro a ha; cases ha
      · intro e he; cases he; rfl
      · simp only [true_iff]; exact ⟨Or.inr hi, hl⟩
  rename_i hni
  have hvni : isNum (valTag v) = false := by rw [← ht]; simpa using hni
  obtain ⟨hp, hv⟩ := h.ref hvnb hvni
  simp only [exec.addr_of, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨[], by simp, ?_, ?_, ?_⟩
  · intro a ha; cases ha; rw [toU32_addr hp]; exact hv
  · intro e he; cases he
  · simp only [reduceCtorEq, false_iff, not_and]
    rintro (h1 | h1)
    · contradiction
    · rw [hvni] at h1; cases h1
/-! ### Writing sets and records -/

theorem getElem!_flatMap_block {α β} [Inhabited β] (f : α → List β) (n : Nat)
    (hf : ∀ x, (f x).length = n) :
    ∀ (es : List α) (i k : Nat) (hi : i < es.length), k < n →
      (es.flatMap f)[n * i + k]! = (f es[i])[k]!
  | [], _, _, hi, _ => by simp at hi
  | e :: es, 0, k, _, hk => by
    simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
    rw [getElem!_pos _ _ (by simp [hf]; omega), getElem!_pos _ _ (by simp [hf]; omega),
      List.getElem_append_left (by simp [hf]; omega)]
  | e :: es, i + 1, k, hi, hk => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    simp only [List.length_cons] at hi
    have ih := getElem!_flatMap_block f n hf es i k (by omega) hk
    have hl : (es.flatMap f).length = n * es.length := by
      rw [List.length_flatMap]; simp [hf, List.sum_replicate, Nat.mul_comm]
    have hb : n * i + k < n * es.length := by
      have : n * (i + 1) ≤ n * es.length := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this; omega
    have he : n * (i + 1) + k = (f e).length + (n * i + k) := by rw [hf, Nat.mul_succ]; omega
    rw [← ih, he, getElem!_pos _ _ (by simp only [List.length_append, hl]; omega),
      getElem!_pos _ _ (by rw [hl]; omega), List.getElem_append_right (by omega)]
    simp

theorem length_flatMap_block {α β} (f : α → List β) (n : Nat) (hf : ∀ x, (f x).length = n)
    (es : List α) : (es.flatMap f).length = n * es.length := by
  rw [List.length_flatMap]; simp [hf, List.sum_replicate, Nat.mul_comm]

theorem get!_toBytes_append' {w w' : alloc.vec.Vec Std.U8} {xs : List Std.U8}
    (h : w'.val = w.val ++ xs) {j : Nat} (hj : j < xs.length) :
    (toBytes w').get! (w.length + j) = (xs.map toU8)[j]! := by
  rw [get!_toBytes_append h hj, getElem!_pos _ _ (by simpa using hj)]
  simp

theorem readU32_of_get! {b : ByteArray} {o : Nat} {w : UInt32}
    (h : ∀ k, k < 4 → b.get! (o + k) = (le32 w)[k]!) : readU32 b o = w := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [readU32, h0, h1, h2, h3]
  exact le_roundtrip_UInt32 w

theorem push_set_loop_spec (elems : alloc.vec.Vec Std.U32) :
    ∀ (wk : alloc.vec.Vec Std.U8) (i : Std.Usize), i.val ≤ elems.length →
    wk.length + 4 * (elems.length - i.val) ≤ Usize.max →
    exec.push_set_loop wk elems i ⦃ wk' => ∃ xs, wk'.val = wk.val ++ xs ∧
      xs.map toU8 = (elems.val.drop i.val).flatMap (fun e => le32 (toU32 e)) ⦄ := by
  intro wk i
  induction hn : elems.length - i.val generalizing wk i with
  | zero =>
    intro hi hw
    rw [exec.push_set_loop]
    have : ¬ (i < alloc.vec.Vec.len elems) := by
      simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [this, ite_false, WP.spec_ok]
    refine ⟨[], by simp, ?_⟩
    rw [List.drop_of_length_le (by simp only [alloc.vec.Vec.length] at hn; omega)]; rfl
  | succ n ih =>
    intro hi hw
    rw [exec.push_set_loop]
    have hlt : i < alloc.vec.Vec.len elems := by
      simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [hlt, ite_true]
    step as ⟨e, he⟩
    step with push_u32_spec wk e (by omega) as ⟨wk1, xs1, h1, b1⟩
    step as ⟨i1, hi1⟩
    have hl1 : wk1.length = wk.length + 4 := by
      have := congrArg List.length b1
      simp only [List.length_map, le32_length] at this
      simp only [alloc.vec.Vec.length, h1, List.length_append] at this ⊢; omega
    apply WP.spec_mono (ih wk1 i1 (by omega) (by omega) (by omega))
    rintro wk2 ⟨xs2, h2, b2⟩
    refine ⟨xs1 ++ xs2, by rw [h2, h1, List.append_assoc], ?_⟩
    rw [List.map_append, b1, b2, hi1]
    have : elems.val.drop i.val = e :: elems.val.drop (i.val + 1) := by
      rw [he]
      rw [List.drop_eq_getElem_cons (by scalar_tac)]
    rw [this, List.flatMap_cons]

/-- A value is held at an offset in range of its segment. -/
theorem OCorr.off_lt {m : Mem} {v : Value} {a : UInt32} (h : OCorr m v a) :
    Mem.off a < m.size a := by
  rcases v with ⟨⟨b⟩ | ⟨i⟩ | ⟨s⟩ | ⟨u⟩⟩ | ⟨⟨vs⟩⟩ | ⟨⟨kvs⟩⟩ | ⟨x⟩
  · simp only [OCorr, MCorr] at h; omega
  · simp only [OCorr, MCorr] at h; omega
  · simp only [OCorr, MCorr, MStrAt] at h; omega
  · simp only [OCorr, MCorr, MUidAt, Mem.uidKeyLen] at h; omega
  · simp only [OCorr] at h; omega
  · simp only [OCorr] at h; omega
  · rcases x with _ | _ | _ | _ <;> simp only [OCorr, MCorr] at h <;> omega

/-- An address holding a value is below the end of the working segment. -/
theorem OCorr.lt_wk {st rq li wk : alloc.vec.Vec Std.U8} {v : Value} {e : Std.U32}
    (h : OCorr (Mem.ofVecs st rq li wk) v (toU32 e)) (hl : wk.length < 2^30) :
    e.val < 3 * 2^30 + wk.length := by
  have ho := h.off_lt
  rw [off_toU32, size_ofVecs] at ho
  have he : e.val < 2^32 := e.hBounds
  simp only [segOf] at ho
  split_ifs at ho <;> omega

theorem Forall₂.getElem' {α β} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length) :
    R l1[i] l2[i] := by
  have := List.forall₂_iff_get.mp h
  simpa using this.2 i h1 h2

theorem getElem!_append_left' {α} [Inhabited α] {l1 l2 : List α} {k : Nat} (h : k < l1.length) :
    (l1 ++ l2)[k]! = l1[k]! := by
  rw [getElem!_pos (l1 ++ l2) k (by simp; omega), getElem!_pos l1 k h, List.getElem_append_left h]

theorem getElem!_append_right' {α} [Inhabited α] {l1 l2 : List α} {k : Nat} :
    (l1 ++ l2)[l1.length + k]! = l2[k]! := by
  by_cases h : k < l2.length
  · rw [getElem!_pos (l1 ++ l2) (l1.length + k) (by simp; omega), getElem!_pos l2 k h,
      List.getElem_append_right (by omega)]
    simp
  · rw [getElem!_neg (l1 ++ l2) (l1.length + k) (by simp; omega), getElem!_neg l2 k h]

theorem toU32_cast_len {n : Std.Usize} (h : n.val < 2^32) :
    (toU32 (UScalar.cast .U32 n)).toNat = n.val := by
  rw [toU32_toNat, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega

/-- `push_set` writes tag 4, the count and the element addresses at the end of `wk`. The set
    of `us` is held there when `elems` hold `ws` (in order) and `us`, `ws` have the same length
    and the same elements. -/
theorem push_set_spec (hplat : System.Platform.numBits = 64) (st rq li wk : alloc.vec.Vec Std.U8)
    (elems : alloc.vec.Vec Std.U32) {ws us : List Value}
    (hrel : List.Forall₂ (fun v e => OCorr (Mem.ofVecs st rq li wk) v (toU32 e)) ws elems.val)
    (hn : elems.length < 2^32) (hl : us.length = ws.length) (hmem : ∀ x, x ∈ us ↔ x ∈ ws) :
    exec.push_set wk elems ⦃ r wk' => ∃ xs, wk'.val = wk.val ++ xs ∧
      RefR (Mem.ofVecs st rq li wk') (.set (.mk us)) (2^30 ≤ wk.length) r ⦄ := by
  have hU := usize_max_ge hplat
  have hwl := hrel.length_eq
  unfold exec.push_set
  apply WP.spec_bind (next_addr_spec wk)
  intro r hr
  rcases hr with ⟨hL, a, rfl, ha⟩ | ⟨hL, rfl⟩
  swap
  · rsimp
    refine ⟨[], by simp, ?_, ?_, ?_⟩
    · intro a ha; cases ha
    · intro e he; cases he; rfl
    · simp only [true_iff]; exact hL
  rsimp
  have hL' : wk.val.length < 2^30 := hL
  have hn' : elems.val.length < 2^32 := hn
  step as ⟨wk1, hw1⟩
  step as ⟨i1, hi1⟩
  have hb1 : wk1.length + 4 ≤ Usize.max := by
    simp only [alloc.vec.Vec.length, hw1, List.length_append, List.length_singleton]; omega
  step with push_u32_spec wk1 i1 hb1 as ⟨wk2, xs2, hw2, hb2⟩
  have hl2 : wk2.val.length = wk.val.length + 5 := by
    have := congrArg List.length hb2
    simp only [List.length_map, le32_length] at this
    simp only [hw2, hw1, List.length_append, List.length_singleton]; omega
  have hb2' : wk2.length + 4 * (elems.length - (0#usize : Std.Usize).val) ≤ Usize.max := by
    simp only [alloc.vec.Vec.length, hl2, UScalar.ofNatCore_val_eq]; omega
  step with push_set_loop_spec elems wk2 0#usize (by simp) hb2' as ⟨wk3, xs3, hw3, hb3⟩
  have hX : wk3.val = wk.val ++ (mem.TAG_SET :: (xs2 ++ xs3)) := by
    rw [hw3, hw2, hw1]; simp
  have hB : (mem.TAG_SET :: (xs2 ++ xs3)).map toU8 =
      toU8 mem.TAG_SET :: (le32 (toU32 i1) ++ (elems.val.map toU32).flatMap le32) := by
    simp only [List.map_cons, List.map_append, hb2, hb3, List.drop_zero, List.flatMap_map]
  have hl3 : xs3.length = 4 * elems.val.length := by
    have := congrArg List.length hb3
    simp only [List.length_map, List.drop_zero] at this
    rw [this, length_flatMap_block _ 4 (fun _ => rfl)]
  have hlx2 : xs2.length = 4 := by
    have := congrArg List.length hb2; simpa [le32] using this
  refine ⟨mem.TAG_SET :: (xs2 ++ xs3), hX, ?_, ?_, ?_⟩
  swap
  · intro e he; cases he
  swap
  · simp only [reduceCtorEq, false_iff, not_le]; exact hL
  intro a' ha'; cases ha'
  obtain ⟨hs, hg, ho⟩ := size_wk_addr (st := st) (rq := rq) (li := li) (wk' := wk3) ha hL
  have hsz : wk3.length = wk.length + 5 + 4 * elems.length := by
    simp only [alloc.vec.Vec.length, hX, List.length_append, List.length_cons, hlx2, hl3]; omega
  have hget : ∀ j, j < 5 + 4 * elems.length → (toBytes wk3).get! (wk.length + j) =
      (toU8 mem.TAG_SET :: (le32 (toU32 i1) ++ (elems.val.map toU32).flatMap le32))[j]! := by
    intro j hj
    have hj' : j < (mem.TAG_SET :: (xs2 ++ xs3)).length := by
      simp only [List.length_cons, List.length_append, hlx2, hl3]
      simp only [alloc.vec.Vec.length] at hj; omega
    rw [get!_toBytes_append' hX hj', hB]
  have hcount : (Mem.ofVecs st rq li wk3).count (toU32 a) = elems.length := by
    simp only [Mem.count, hg, ho]
    rw [readU32_of_get! (w := toU32 i1)]
    · rw [hi1, toU32_cast_len (n := elems.len) (by simpa using hn)]; rfl
    · intro k hk
      rw [Nat.add_assoc, hget (1 + k) (by omega), Nat.add_comm 1 k, List.getElem!_cons_succ,
        getElem!_append_left' (by rw [le32_length]; omega)]
  have helem : ∀ j (hj : j < elems.length),
      (Mem.ofVecs st rq li wk3).setElem (toU32 a) j = toU32 elems.val[j] := by
    intro j hj
    simp only [Mem.setElem, hg, ho]
    apply readU32_of_get!
    intro k hk
    have hj' : j < elems.val.length := hj
    rw [show wk.length + 5 + j * 4 + k = wk.length + (4 * j + k + 4 + 1) by ring_nf,
      hget _ (by
        have : 4 * j + 4 ≤ 4 * elems.length := by
          have := Nat.mul_le_mul_left 4 (show j + 1 ≤ elems.length by omega); omega
        omega),
      List.getElem!_cons_succ,
      show 4 * j + k + 4 = (le32 (toU32 i1)).length + (4 * j + k) by rw [le32_length]; omega,
      getElem!_append_right',
      getElem!_flatMap_block le32 4 (fun _ => rfl) _ j k (by simpa using hj') hk]
    simp
  have hsetElems : (Mem.ofVecs st rq li wk3).setElems (toU32 a) = elems.val.map toU32 := by
    apply List.ext_getElem
    · simp [Mem.setElems, hcount]
    · intro j h1 h2
      simp only [Mem.setElems, List.getElem_map, List.getElem_range]
      exact helem j (by simpa using h2)
  have hold : ∀ j (h1 : j < ws.length) (h2 : j < elems.val.length),
      OCorr (Mem.ofVecs st rq li wk3) ws[j] (toU32 elems.val[j]) := fun j h1 h2 =>
    (Forall₂.getElem' hrel j h1 h2).push_wk hX
  simp only [OCorr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Mem.tag, hg, ho, readU8]
    rw [show wk.length = wk.length + 0 from rfl, hget 0 (by omega)]
    exact toU8_TAG_SET
  · rw [ho, hs, hcount, hsz]
  · rw [hcount, hl, hwl]
  · rw [hsetElems]
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    simp only [List.length_map] at hj
    simp only [List.getElem_map]
    rw [toU32_lt_iff, ha]
    exact (Forall₂.getElem' hrel j (by omega) hj).lt_wk hL
  · rw [hsetElems]
    apply OAllIn_iff.mpr
    intro u hu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hmem u).mp hu)
    exact ⟨_, List.mem_map_of_mem (List.getElem_mem (show j < elems.val.length by omega)),
      hold j hj (by omega)⟩
  · rw [hsetElems]
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    simp only [List.length_map] at hj
    simp only [List.getElem_map]
    exact OInVals_iff.mpr ⟨_, (hmem _).mpr (List.getElem_mem (show j < ws.length by omega)),
      hold j (by omega) hj⟩

/-- The eight bytes of a field: the key address, then the value address. -/
def le32x2 (f : UInt32 × UInt32) : List UInt8 := le32 f.1 ++ le32 f.2

theorem push_rec_loop_spec (fields : alloc.vec.Vec (Std.U32 × Std.U32)) :
    ∀ (wk : alloc.vec.Vec Std.U8) (i : Std.Usize), i.val ≤ fields.length →
    wk.length + 8 * (fields.length - i.val) ≤ Usize.max →
    exec.push_rec_loop wk fields i ⦃ wk' => ∃ xs, wk'.val = wk.val ++ xs ∧
      xs.map toU8 = (fields.val.drop i.val).flatMap (fun f => le32x2 (toU32 f.1, toU32 f.2)) ⦄ := by
  intro wk i
  induction hn : fields.length - i.val generalizing wk i with
  | zero =>
    intro hi hw
    rw [exec.push_rec_loop]
    have : ¬ (i < alloc.vec.Vec.len fields) := by
      simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [this, ite_false, WP.spec_ok]
    refine ⟨[], by simp, ?_⟩
    rw [List.drop_of_length_le (by simp only [alloc.vec.Vec.length] at hn; omega)]; rfl
  | succ n ih =>
    intro hi hw
    rw [exec.push_rec_loop]
    have hlt : i < alloc.vec.Vec.len fields := by
      simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [hlt, ite_true]
    step as ⟨k, v, hf⟩
    step with push_u32_spec wk k (by omega) as ⟨wk1, xs1, h1, b1⟩
    have hl1 : wk1.length = wk.length + 4 := by
      have := congrArg List.length b1
      simp only [List.length_map, le32_length] at this
      simp only [alloc.vec.Vec.length, h1, List.length_append] at this ⊢; omega
    step with push_u32_spec wk1 v (by omega) as ⟨wk2, xs2, h2, b2⟩
    have hl2 : wk2.length = wk.length + 8 := by
      have := congrArg List.length b2
      simp only [List.length_map, le32_length] at this
      simp only [alloc.vec.Vec.length, h2, List.length_append] at this hl1 ⊢; omega
    step as ⟨i1, hi1⟩
    apply WP.spec_mono (ih wk2 i1 (by omega) (by omega) (by omega))
    rintro wk3 ⟨xs3, h3, b3⟩
    refine ⟨xs1 ++ xs2 ++ xs3, by rw [h3, h2, h1]; simp, ?_⟩
    rw [List.map_append, List.map_append, b1, b2, b3, hi1]
    have : fields.val.drop i.val = (k, v) :: fields.val.drop (i.val + 1) := by
      rw [hf, List.drop_eq_getElem_cons (by scalar_tac)]
    rw [this, List.flatMap_cons]
    rfl

/-- `push_rec` writes tag 5, the count and the fields (key address, value address) at the end
    of `wk`. The record `kvs` is held there when the fields hold the bindings of `kvs` in
    order. -/
theorem push_rec_spec (hplat : System.Platform.numBits = 64) (st rq li wk : alloc.vec.Vec Std.U8)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) {kvs : List (Attr × Value)}
    (hrel : List.Forall₂ (fun kv f => MStrAt (Mem.ofVecs st rq li wk) (toU32 f.1) kv.1 ∧
      OCorr (Mem.ofVecs st rq li wk) kv.2 (toU32 f.2)) kvs fields.val)
    (hn : fields.length < 2^32) :
    exec.push_rec wk fields ⦃ r wk' => ∃ xs, wk'.val = wk.val ++ xs ∧
      RefR (Mem.ofVecs st rq li wk') (.record (.mk kvs)) (2^30 ≤ wk.length) r ⦄ := by
  have hU := usize_max_ge hplat
  have hwl := hrel.length_eq
  unfold exec.push_rec
  apply WP.spec_bind (next_addr_spec wk)
  intro r hr
  rcases hr with ⟨hL, a, rfl, ha⟩ | ⟨hL, rfl⟩
  swap
  · rsimp
    refine ⟨[], by simp, ?_, ?_, ?_⟩
    · intro a ha; cases ha
    · intro e he; cases he; rfl
    · simp only [true_iff]; exact hL
  rsimp
  have hL' : wk.val.length < 2^30 := hL
  have hn' : fields.val.length < 2^32 := hn
  step as ⟨wk1, hw1⟩
  step as ⟨i1, hi1⟩
  have hb1 : wk1.length + 4 ≤ Usize.max := by
    simp only [alloc.vec.Vec.length, hw1, List.length_append, List.length_singleton]; omega
  step with push_u32_spec wk1 i1 hb1 as ⟨wk2, xs2, hw2, hb2⟩
  have hl2 : wk2.val.length = wk.val.length + 5 := by
    have := congrArg List.length hb2
    simp only [List.length_map, le32_length] at this
    simp only [hw2, hw1, List.length_append, List.length_singleton]; omega
  have hb2' : wk2.length + 8 * (fields.length - (0#usize : Std.Usize).val) ≤ Usize.max := by
    simp only [alloc.vec.Vec.length, hl2, UScalar.ofNatCore_val_eq]; omega
  step with push_rec_loop_spec fields wk2 0#usize (by simp) hb2' as ⟨wk3, xs3, hw3, hb3⟩
  have hX : wk3.val = wk.val ++ (mem.TAG_REC :: (xs2 ++ xs3)) := by
    rw [hw3, hw2, hw1]; simp
  let F := fields.val.map (fun f => (toU32 f.1, toU32 f.2))
  have hB : (mem.TAG_REC :: (xs2 ++ xs3)).map toU8 =
      toU8 mem.TAG_REC :: (le32 (toU32 i1) ++ F.flatMap le32x2) := by
    simp only [List.map_cons, List.map_append, hb2, hb3, List.drop_zero, List.flatMap_map, F]
  have hl3 : xs3.length = 8 * fields.val.length := by
    have := congrArg List.length hb3
    simp only [List.length_map, List.drop_zero] at this
    rw [this, length_flatMap_block _ 8 (fun _ => rfl)]
  have hlx2 : xs2.length = 4 := by
    have := congrArg List.length hb2; simpa [le32] using this
  refine ⟨mem.TAG_REC :: (xs2 ++ xs3), hX, ?_, ?_, ?_⟩
  swap
  · intro e he; cases he
  swap
  · simp only [reduceCtorEq, false_iff, not_le]; exact hL
  intro a' ha'; cases ha'
  obtain ⟨hs, hg, ho⟩ := size_wk_addr (st := st) (rq := rq) (li := li) (wk' := wk3) ha hL
  have hsz : wk3.length = wk.length + 5 + 8 * fields.length := by
    simp only [alloc.vec.Vec.length, hX, List.length_append, List.length_cons, hlx2, hl3]; omega
  have hget : ∀ j, j < 5 + 8 * fields.length → (toBytes wk3).get! (wk.length + j) =
      (toU8 mem.TAG_REC :: (le32 (toU32 i1) ++ F.flatMap le32x2))[j]! := by
    intro j hj
    have hj' : j < (mem.TAG_REC :: (xs2 ++ xs3)).length := by
      simp only [List.length_cons, List.length_append, hlx2, hl3]
      simp only [alloc.vec.Vec.length] at hj; omega
    rw [get!_toBytes_append' hX hj', hB]
  have hcount : (Mem.ofVecs st rq li wk3).count (toU32 a) = fields.length := by
    simp only [Mem.count, hg, ho]
    rw [readU32_of_get! (w := toU32 i1)]
    · rw [hi1, toU32_cast_len (n := fields.len) (by simpa using hn)]; rfl
    · intro k hk
      rw [Nat.add_assoc, hget (1 + k) (by omega), Nat.add_comm 1 k, List.getElem!_cons_succ,
        getElem!_append_left' (by rw [le32_length]; omega)]
  have hfield : ∀ j (hj : j < fields.length),
      (Mem.ofVecs st rq li wk3).recField (toU32 a) j =
        (toU32 fields.val[j].1, toU32 fields.val[j].2) := by
    intro j hj
    have hj' : j < fields.val.length := hj
    have hjF : j < F.length := by simpa [F] using hj'
    have hblk : 8 * j + 8 ≤ 8 * fields.length := by
      have := Nat.mul_le_mul_left 8 (show j + 1 ≤ fields.length by omega); omega
    have hbyte : ∀ k, k < 8 → (toBytes wk3).get! (wk.length + 5 + j * 8 + k) =
        (le32x2 (toU32 fields.val[j].1, toU32 fields.val[j].2))[k]! := by
      intro k hk
      rw [show wk.length + 5 + j * 8 + k = wk.length + (8 * j + k + 4 + 1) by ring_nf,
        hget _ (by omega), List.getElem!_cons_succ,
        show 8 * j + k + 4 = (le32 (toU32 i1)).length + (8 * j + k) by rw [le32_length]; omega,
        getElem!_append_right',
        getElem!_flatMap_block le32x2 8 (fun _ => rfl) _ j k hjF hk]
      simp [F]
    simp only [Mem.recField, hg, ho]
    congr 1
    · apply readU32_of_get!
      intro k hk
      rw [hbyte k (by omega), le32x2, getElem!_append_left' (by rw [le32_length]; omega)]
    · apply readU32_of_get!
      intro k hk
      rw [show wk.length + 5 + j * 8 + 4 + k = wk.length + 5 + j * 8 + (4 + k) by omega,
        hbyte (4 + k) (by omega), le32x2,
        show 4 + k = (le32 (toU32 fields.val[j].1)).length + k by rw [le32_length],
        getElem!_append_right']
  have hrecFields : (Mem.ofVecs st rq li wk3).recFields (toU32 a) = F := by
    apply List.ext_getElem
    · simp [Mem.recFields, hcount, F]
    · intro j h1 h2
      simp only [Mem.recFields, List.getElem_map, List.getElem_range, F]
      exact hfield j (by simpa [F] using h2)
  simp only [OCorr]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Mem.tag, hg, ho, readU8]
    rw [show wk.length = wk.length + 0 from rfl, hget 0 (by omega)]
    exact toU8_TAG_REC
  · rw [ho, hs, hcount, hsz]
  · rw [hcount, hwl]
  · rw [hrecFields]
    intro f hf
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
    simp only [List.length_map, F] at hj
    simp only [List.getElem_map, F]
    rw [toU32_lt_iff, ha]
    exact (Forall₂.getElem' hrel j (by omega) hj).2.lt_wk hL
  · rw [hrecFields]
    refine OFields_iff.mpr ⟨by simp [F, hwl], fun j hj => ?_⟩
    have hj' : j < fields.val.length := by omega
    have := Forall₂.getElem' hrel j hj hj'
    simp only [List.getElem_map, F]
    exact ⟨this.1.extend (MExt.ofVecs hX), this.2.push_wk hX⟩

/-! ### Keeping the first occurrence of each value -/

/-- One step of `firstOccs`: keep `x` unless it is already kept. -/
def keepNew {α} [DecidableEq α] (acc : List α) (x : α) : List α :=
  if x ∈ acc then acc else acc ++ [x]

/-- The first occurrence of each element of `l`, in order. -/
def firstOccs {α} [DecidableEq α] (l : List α) : List α := l.foldl keepNew []

theorem mem_foldl_keepNew {α} [DecidableEq α] :
    ∀ (l acc : List α) (x : α), x ∈ l.foldl keepNew acc ↔ x ∈ acc ∨ x ∈ l
  | [], acc, x => by simp
  | y :: l, acc, x => by
    rw [List.foldl_cons, mem_foldl_keepNew l, keepNew]
    split
    · rename_i hy
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hy
        · exact Or.inr h
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, false_or, or_assoc]

theorem nodup_foldl_keepNew {α} [DecidableEq α] :
    ∀ (l acc : List α), acc.Nodup → (l.foldl keepNew acc).Nodup
  | [], acc, h => h
  | y :: l, acc, h => by
    rw [List.foldl_cons]
    apply nodup_foldl_keepNew l
    unfold keepNew
    split
    · exact h
    · rename_i hy
      refine List.nodup_append.mpr ⟨h, List.nodup_singleton y, ?_⟩
      intro a ha b hb e; simp only [List.mem_singleton] at hb; subst hb e; exact hy ha

theorem mem_firstOccs {α} [DecidableEq α] (l : List α) (x : α) : x ∈ firstOccs l ↔ x ∈ l := by
  simp [firstOccs, mem_foldl_keepNew]

theorem nodup_firstOccs {α} [DecidableEq α] (l : List α) : (firstOccs l).Nodup :=
  nodup_foldl_keepNew l [] List.nodup_nil

theorem firstOccs_append_singleton {α} [DecidableEq α] (l : List α) (x : α) :
    firstOccs (l ++ [x]) = keepNew (firstOccs l) x := by
  simp [firstOccs, List.foldl_append]

section Dedup
variable (st rq li wk : alloc.vec.Vec Std.U8)

/-- The addresses `refs` hold the values `vs`, in order. -/
abbrev HoldsAll (m : Mem) (vs : List Value) (refs : List Std.U32) : Prop :=
  List.Forall₂ (fun v e => OCorr m v (toU32 e)) vs refs

/-- `seen_loop` from `k` finds the value held at `r` among the kept values from `k`. -/
theorem seen_loop_spec (hplat : System.Platform.numBits = 64) (refs : alloc.vec.Vec Std.U32)
    (kept : Std.Usize) (r : Std.U32) {ks : List Value} {w : Value}
    (hk : kept.val ≤ refs.length)
    (hrel : HoldsAll (Mem.ofVecs st rq li wk) ks (refs.val.take kept.val))
    (hc : ∀ v ∈ ks, Canonical v) (hcw : Canonical w)
    (hw : OCorr (Mem.ofVecs st rq li wk) w (toU32 r)) :
    ∀ k : Std.Usize, k.val ≤ kept.val →
      mem.seen_loop st rq li wk refs kept r k ⦃ b => (b = true ↔ w ∈ ks.drop k.val) ⦄ := by
  have hkl : ks.length = kept.val := by
    rw [hrel.length_eq, List.length_take]; simp only [alloc.vec.Vec.length] at hk; omega
  intro k
  induction hn : kept.val - k.val generalizing k with
  | zero =>
    intro hkk
    rw [mem.seen_loop]
    have : ¬ (k < kept) := by scalar_tac
    simp only [this, ite_false, WP.spec_ok, Bool.false_eq_true, false_iff]
    rw [List.drop_of_length_le (by omega)]; simp
  | succ n ih =>
    intro hkk
    rw [mem.seen_loop]
    have hlt : k < kept := by scalar_tac
    simp only [hlt, ite_true]
    have hkr : k.val < refs.val.length := by simp only [alloc.vec.Vec.length] at hk; scalar_tac
    step as ⟨x, hx⟩
    have hks : k.val < ks.length := by omega
    have hkt : k.val < (refs.val.take kept.val).length := by simp; omega
    have hxv : OCorr (Mem.ofVecs st rq li wk) ks[k.val] (toU32 x) := by
      have := Forall₂.getElem' hrel k.val hks hkt
      rw [List.getElem_take] at this
      rw [hx]; simpa [getElem!_pos refs.val k.val hkr] using this
    step with ref_eq_corr st rq li wk hplat (hc _ (List.getElem_mem hks)) hcw hxv hw as ⟨b, hb⟩
    have hd : ks.drop k.val = ks[k.val] :: ks.drop (k.val + 1) := List.drop_eq_getElem_cons hks
    split
    · simp only [WP.spec_ok, true_iff]
      rw [hd, ← hb.mp ‹_›]; exact List.mem_cons_self
    · step as ⟨k1, hk1⟩
      apply WP.spec_mono (ih k1 (by omega) (by omega))
      intro b' hb'
      rw [hb', hk1, hd, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · exact absurd (hb.mpr h.symm) ‹_›
        · exact h

theorem take_succ_set {α} (l : List α) (k : Nat) (x : α) (h : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl _), List.getElem?_set_self h]
  rfl

/-- `dedup_loop` from `i` with `kept` refs kept: the prefix `refs[..kept]` holds the first
    occurrences of the values of `vs[..i]`, and `refs[i..]` is still the input. -/
theorem dedup_loop_spec (hplat : System.Platform.numBits = 64) {orig : List Std.U32}
    {vs : List Value} (hrel : HoldsAll (Mem.ofVecs st rq li wk) vs orig)
    (hc : ∀ v ∈ vs, Canonical v) (n : Std.Usize) (hn : n.val = orig.length) :
    ∀ (refs : alloc.vec.Vec Std.U32) (kept i : Std.Usize), refs.length = orig.length →
      kept.val ≤ i.val → i.val ≤ n.val → refs.val.drop i.val = orig.drop i.val →
      HoldsAll (Mem.ofVecs st rq li wk) (firstOccs (vs.take i.val)) (refs.val.take kept.val) →
      mem.dedup_loop st rq li wk refs n kept i ⦃ refs' kept' =>
        HoldsAll (Mem.ofVecs st rq li wk) (firstOccs vs) (refs'.val.take kept'.val) ⦄ := by
  have hvl := hrel.length_eq
  intro refs kept i
  induction hm : n.val - i.val generalizing refs kept i with
  | zero =>
    intro hl hki hin hd hk
    rw [mem.dedup_loop]
    have : ¬ (i < n) := by scalar_tac
    simp only [this, ite_false, WP.spec_ok, WP.uncurry'_pair]
    rwa [List.take_of_length_le (by omega)] at hk
  | succ m ih =>
    intro hl hki hin hd hk
    rw [mem.dedup_loop]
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
    step with seen_loop_spec st rq li wk hplat refs kept r hkl hk hcf (hc _ (List.getElem_mem hiv))
      hrv 0#usize (by simp) as ⟨b, hb⟩
    simp only [List.drop_zero] at hb
    have htake : vs.take (i.val + 1) = vs.take i.val ++ [vs[i.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hiv]; rfl
    split
    · rename_i hbt
      step as ⟨i1, hi1⟩
      apply ih refs kept i1 (by omega) hl (by omega) (by omega)
      · rw [hi1, ← List.drop_drop, hd, List.drop_drop]
      · rw [hi1, htake, firstOccs_append_singleton, keepNew]; simp only [hb.mp hbt, ↓reduceIte]; exact hk
    · rename_i hbf
      have hkr : kept.val < refs.val.length := by omega
      step with alloc.vec.Vec.index_mut_usize_spec refs kept hkr as ⟨y, back, hyb⟩
      rcases y with ⟨y1, bk⟩
      simp only at hyb ⊢
      subst hyb
      step as ⟨k2, hk2⟩
      step as ⟨i1, hi1⟩
      apply ih (refs.set kept r) k2 i1 (by omega) (by simp [hl]) (by omega) (by omega)
      · rw [hi1, alloc.vec.Vec.set_val_eq, List.drop_set_of_lt (by omega), ← List.drop_drop, hd,
          List.drop_drop]
      · rw [hi1, hk2, htake, firstOccs_append_singleton, keepNew]
        simp only [show vs[i.val] ∉ firstOccs (List.take i.val vs) from fun h => hbf (hb.mpr h),
          ↓reduceIte]
        rw [alloc.vec.Vec.set_val_eq, take_succ_set _ _ _ hkr]
        exact List.rel_append hk (List.Forall₂.cons hrv List.Forall₂.nil)

/-- `dedup` keeps the first occurrence of each value, in order. -/
theorem dedup_spec (hplat : System.Platform.numBits = 64) (refs : alloc.vec.Vec Std.U32)
    {vs : List Value} (hrel : HoldsAll (Mem.ofVecs st rq li wk) vs refs.val)
    (hc : ∀ v ∈ vs, Canonical v) :
    mem.dedup st rq li wk refs ⦃ refs' =>
      HoldsAll (Mem.ofVecs st rq li wk) (firstOccs vs) refs'.val ⦄ := by
  unfold mem.dedup
  step with dedup_loop_spec st rq li wk hplat hrel hc (alloc.vec.Vec.len refs) (by simp) refs
    0#usize 0#usize rfl (by simp) (by simp) (by simp) (by simp [firstOccs]) as ⟨refs1, kept, h⟩
  step as ⟨refs2, h2⟩
  rw [h2]; exact h
end Dedup
/-! ### `MkSet` -/

/-- The cells `stack[base..sp]` hold the values `vs`, in push order. -/
def CellsO (m : Mem) (vs : List Value) (stack : alloc.vec.Vec prog.Cell) (base sp : Nat) : Prop :=
  List.Forall₂ (CellO m) vs ((stack.val.drop base).take (sp - base))

theorem CellsO.push_wk {st rq li wk wk' : alloc.vec.Vec Std.U8} {xs : List Std.U8}
    {vs : List Value} {stack : alloc.vec.Vec prog.Cell} {base sp : Nat}
    (h : CellsO (Mem.ofVecs st rq li wk) vs stack base sp) (hw : wk'.val = wk.val ++ xs) :
    CellsO (Mem.ofVecs st rq li wk') vs stack base sp :=
  List.Forall₂.imp (fun _ _ hc => hc.push_wk hw) h

theorem CellsO.get {m : Mem} {vs : List Value} {stack : alloc.vec.Vec prog.Cell} {base sp : Nat}
    (h : CellsO m vs stack base sp) (hsp : sp ≤ stack.length) (i : Nat) (hbi : base ≤ i)
    (hi : i < sp) :
    ∃ (hj : i - base < vs.length) (hs : i < stack.val.length),
      CellO m vs[i - base] (stack.val[i]'hs) := by
  have hl := h.length_eq
  simp only [List.length_take, List.length_drop] at hl
  simp only [alloc.vec.Vec.length] at hsp
  have hj : i - base < vs.length := by omega
  have hj' : i - base < ((stack.val.drop base).take (sp - base)).length := by
    simp only [List.length_take, List.length_drop]; omega
  have hs : i < stack.val.length := by omega
  refine ⟨hj, hs, ?_⟩
  have := Forall₂.getElem' h (i - base) hj hj'
  simp only [List.getElem_take, List.getElem_drop] at this
  convert this using 2; omega

/-- `collect_refs_loop` from `i`: materializes the cells `stack[i..sp]` and appends their
    addresses to `refs`, which holds the values of the cells `stack[base..i]`. -/
theorem collect_refs_loop_spec (hplat : System.Platform.numBits = 64)
    (st rq li : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (sp : Std.Usize)
    (base : Nat) {vs : List Value} (hsp : sp.val ≤ stack.length) (hb : base ≤ sp.val) :
    ∀ (wk : alloc.vec.Vec Std.U8) (refs : alloc.vec.Vec Std.U32) (i : Std.Usize),
      base ≤ i.val → i.val ≤ sp.val →
      CellsO (Mem.ofVecs st rq li wk) vs stack base sp.val →
      HoldsAll (Mem.ofVecs st rq li wk) (vs.take (i.val - base)) refs.val →
      exec.collect_refs_loop wk stack sp refs i ⦃ r wk' refs' => ∃ xs, wk'.val = wk.val ++ xs ∧
        (r = .Ok () → HoldsAll (Mem.ofVecs st rq li wk') vs refs'.val) ∧
        (∀ e, r = .Err e → e = .Vm .OutOfMemory) ⦄ := by
  have hU := usize_max_ge hplat
  intro wk refs i
  induction hm : sp.val - i.val generalizing wk refs i with
  | zero =>
    intro hbi hi hc hr
    rw [exec.collect_refs_loop]
    have : ¬ (i < sp) := by scalar_tac
    simp only [this, ite_false, WP.spec_ok, WP.uncurry'_pair]
    refine ⟨[], by simp, fun _ => ?_, (fun e he => by cases he)⟩
    have hl := hc.length_eq
    simp only [List.length_take, List.length_drop] at hl
    rwa [List.take_of_length_le (by simp only [alloc.vec.Vec.length] at hsp; omega)] at hr
  | succ m ih =>
    intro hbi hi hc hr
    rw [exec.collect_refs_loop]
    have hlt : i < sp := by scalar_tac
    simp only [hlt, ite_true]
    have hvl := hc.length_eq
    simp only [List.length_take, List.length_drop] at hvl
    obtain ⟨hj, hjs, hcj⟩ := hc.get hsp i.val hbi (by scalar_tac)
    step as ⟨c, hcv⟩
    rw [← hcv] at hcj
    step with ensure_ref_spec hplat st rq li wk hcj as ⟨r, wk1, xs1, hw1, hR⟩
    obtain ⟨hok, herr, -⟩ := hR
    rcases r with a | e
    · rsimp
      have hrl : refs.val.length < Usize.max := by
        have := hr.length_eq; have := alloc.vec.Vec.len_ineq stack
        simp only [List.length_take] at *; simp only [alloc.vec.Vec.length] at hsp; omega
      step with alloc.vec.Vec.push_spec refs a hrl as ⟨refs1, hrefs1⟩
      step as ⟨i1, hi1⟩
      have hc1 := hc.push_wk hw1
      have hr1 : HoldsAll (Mem.ofVecs st rq li wk1) (vs.take (i1.val - base)) refs1.val := by
        rw [hrefs1, hi1, show i.val + 1 - base = (i.val - base) + 1 by omega, List.take_add_one,
          List.getElem?_eq_getElem hj]
        exact List.rel_append (List.Forall₂.imp (fun _ _ h => h.push_wk hw1) hr)
          (List.Forall₂.cons (hok a rfl) List.Forall₂.nil)
      apply WP.spec_mono (ih wk1 refs1 i1 (by omega) (by omega) (by omega) hc1 hr1)
      rintro ⟨r', wk', refs'⟩ ⟨xs2, hw2, h1, h2⟩
      exact ⟨xs1 ++ xs2, by rw [hw2, hw1, List.append_assoc], h1, h2⟩
    · rsimp
      exact ⟨xs1, hw1, (fun h => by cases h), (fun e' he => by cases he; exact herr e rfl)⟩

/-- `collect_refs` materializes the cells `stack[base..sp]`, in order. -/
theorem collect_refs_spec (hplat : System.Platform.numBits = 64)
    (st rq li wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (base sp : Std.Usize)
    {vs : List Value} (hsp : sp.val ≤ stack.length) (hb : base.val ≤ sp.val)
    (hc : CellsO (Mem.ofVecs st rq li wk) vs stack base.val sp.val) :
    exec.collect_refs wk stack base sp (alloc.vec.Vec.from [] (by simp)) ⦃ r wk' refs' =>
      ∃ xs, wk'.val = wk.val ++ xs ∧
        (r = .Ok () → HoldsAll (Mem.ofVecs st rq li wk') vs refs'.val) ∧
        (∀ e, r = .Err e → e = .Vm .OutOfMemory) ⦄ :=
  collect_refs_loop_spec hplat st rq li stack sp base.val hsp hb wk _ base (Nat.le_refl _) hb hc
    (by simp [alloc.vec.Vec.from_val])

/-- The cell `cref tag a` holds a value of tag `tag` held at `a`. -/
theorem cref_cellO {m : Mem} {v : Value} {t : Std.U8} {a : Std.U32} (ht : toU8 t = valTag v)
    (hb : valTag v ≠ TAG_BOOL) (hi : isNum (valTag v) = false) (h : OCorr m v (toU32 a)) :
    exec.cref t a ⦃ c => CellO m v c ⦄ := by
  unfold exec.cref
  step as ⟨p, hp⟩
  have hpv : p.val = a.val := by rw [hp]; simp
  have hc : CellO m v ⟨t, p⟩ ↔ (p.val < 2^32 ∧ toU8 t = valTag v ∧ OCorr m v p.val.toUInt32) := by
    rcases v with ⟨⟨b⟩ | ⟨i⟩ | _ | _⟩ | _ | _ | ⟨_ | _ | _ | _⟩
    · exact absurd rfl hb
    all_goals (try (simp [valTag] at hi; done))
    all_goals simp [CellO]
  refine hc.mpr ⟨by rw [hpv]; exact a.hBounds, ht, ?_⟩
  rw [hpv, toU32_eq_toUInt32]; exact h

/-- The elements of `Set.make vs` are those of `firstOccs vs`, and there are as many. -/
theorem make_elts_firstOccs (vs : List Value) :
    (Set.make vs).elts.length = (firstOccs vs).length ∧
    ∀ x, x ∈ (Set.make vs).elts ↔ x ∈ firstOccs vs := by
  have hmk : ∀ x, x ∈ (Set.make vs).elts ↔ x ∈ firstOccs vs := by
    intro x; rw [Set.mem_elts_iff_mem_set, Set.mem_make, mem_firstOccs]
  have hnm : (Set.make vs).elts.Nodup :=
    nodup_of_sortedBy ((Set.wf_iff_sorted _).mp (Set.make_wf vs))
  exact ⟨nodup_length_eq hnm (nodup_firstOccs vs) hmk, hmk⟩

theorem length_firstOccs_le {α} [DecidableEq α] (l : List α) : (firstOccs l).length ≤ l.length :=
  ((List.subperm_ext_iff.mpr (fun x hx => by
      rw [List.count_eq_one_of_mem (nodup_firstOccs l) hx]
      exact List.count_pos_iff.mpr ((mem_firstOccs l x).mp hx))).length_le)

/-- `MkSet`: the cells `stack[base..sp]` hold `vs` (in push order). Unless the working
    segment is full, the result cell holds `.set (Set.make vs)`, the value `InstrSem.exec1`
    pushes for `.mkSet`, in the new memory; the working segment only grows. -/
theorem op_mkset_spec (hplat : System.Platform.numBits = 64)
    (st rq li wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (base sp : Std.Usize)
    (refs : alloc.vec.Vec Std.U32) {vs : List Value} (hsp : sp.val ≤ stack.length)
    (hb : base.val ≤ sp.val) (hn : sp.val - base.val < 2^32)
    (hc : CellsO (Mem.ofVecs st rq li wk) vs stack base.val sp.val)
    (hcv : ∀ v ∈ vs, Canonical v) :
    exec.op_mkset st rq li wk stack base sp refs ⦃ r wk' refs' => ∃ xs, wk'.val = wk.val ++ xs ∧
      (∀ c, r = .Ok c → CellO (Mem.ofVecs st rq li wk') (.set (Set.make vs)) c) ∧
      (∀ e, r = .Err e → e = .Vm .OutOfMemory) ⦄ := by
  unfold exec.op_mkset
  simp only [alloc.vec.Vec.clear, bind_ok]
  step with collect_refs_spec hplat st rq li wk stack base sp hsp hb hc as
    ⟨r, wk1, refs2, xs1, hw1, hok, herr⟩
  rcases r with _ | e
  swap
  · rsimp
    exact ⟨xs1, hw1, (fun c h => by cases h), (fun e' he => by cases he; exact herr e rfl)⟩
  rsimp
  have hr2 := hok rfl
  step with dedup_spec st rq li wk1 hplat refs2 hr2 hcv as ⟨refs3, hr3⟩
  obtain ⟨hlen, hmem⟩ := make_elts_firstOccs vs
  have hvl := hc.length_eq
  simp only [List.length_take, List.length_drop] at hvl
  have hn3 : refs3.length < 2^32 := by
    have := hr3.length_eq; have := length_firstOccs_le vs
    simp only [alloc.vec.Vec.length]; omega
  generalize hS : Set.make vs = S at hlen hmem ⊢
  rcases S with ⟨us⟩
  simp only [Set.elts] at hlen hmem
  step with push_set_spec hplat st rq li wk1 refs3 hr3 hn3 hlen hmem as ⟨r1, wk2, xs2, hw2, hR⟩
  obtain ⟨hok2, herr2, -⟩ := hR
  rcases r1 with a | e
  · rsimp
    step with cref_cellO (by rw [toU8_TAG_SET]; rfl) (by simp only [valTag]; decide)
      (by simp only [valTag]; decide) (hok2 a rfl) as ⟨c, hc'⟩
    exact ⟨xs1 ++ xs2, by rw [hw2, hw1, List.append_assoc], (fun c' h => by cases h; exact hc'),
      (fun e he => by cases he)⟩
  · rsimp
    exact ⟨xs1 ++ xs2, by rw [hw2, hw1, List.append_assoc], (fun c h => by cases h),
      (fun e' he => by cases he; exact herr2 e rfl)⟩

/-! ### `MkRec` -/

/-- The keys of the record a `MkRec` builds: the instruction key at each `idx`. -/
def mkKeys (ks : List Attr) (mk : prog.MkRec) : List Attr := mk.idx.val.map (fun j => ks[j.val]!)

/-- The fields of the record a `MkRec` builds from the values `vs`. -/
def mkFields (ks : List Attr) (vs : List Value) (mk : prog.MkRec) : List (Attr × Value) :=
  mk.idx.val.map (fun j => (ks[j.val]!, vs[j.val]!))

/-- The decoded `MkRec` `mk` agrees with the instruction keys `ks` of `.mkRecord ks`:
    `program.rs` keeps, for each distinct key of `ks`, its first position `i` (`keepFirst` in
    `CedarxSpec/Exec/Load.lean` has already replaced the later ones by `none`), sorts these by the
    bytes of the key, and stores the key in the literals (`mk.keys`) and `i` (`mk.idx`).
    The sort is stated on `String`'s `<`. -/
structure MkRecR (m : Mem) (ks : List Attr) (mk : prog.MkRec) : Prop where
  len : mk.idx.length = mk.keys.length
  lt : ∀ i (h : i < mk.idx.val.length), mk.idx.val[i].val < ks.length
  key : ∀ i (h : i < mk.keys.val.length), ∀ h' : i < mk.idx.val.length,
    OCorr m (.prim (.string ks[mk.idx.val[i].val]!)) (toU32 mk.keys.val[i])
  first : ∀ i (h : i < mk.idx.val.length), ∀ j < mk.idx.val[i].val,
    ks[j]! ≠ ks[mk.idx.val[i].val]!
  cover : ∀ j < ks.length, ∃ i, ∃ h : i < mk.idx.val.length, ks[mk.idx.val[i].val]! = ks[j]!
  sorted : (mkKeys ks mk).SortedBy id
  small : mk.keys.length < 2^32

theorem mem_make_iff (l : List (Attr × Value)) (x : Attr × Value) :
    x ∈ (Map.make l).toList ↔ l.find? (fun p => p.1 == x.1) = some x := by
  obtain ⟨k, v⟩ := x
  rw [Map.in_list_iff_find?_some (Map.make_wf l), Map.make_find?_eq_list_find?,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨k', v'⟩, hf, rfl⟩
    have := List.find?_some hf
    simp only [beq_iff_eq] at this
    subst this; exact hf
  · intro hf; exact ⟨(k, v), hf, rfl⟩

/-- The binding `Map.make (ks.zip vs)` keeps for a key: the first. -/
theorem find?_zip_first {ks : List Attr} {vs : List Value} (hl : ks.length = vs.length)
    (j : Nat) (hj : j < ks.length) (hf : ∀ j' < j, ks[j']! ≠ ks[j]!) :
    (ks.zip vs).find? (fun p => p.1 == ks[j]!) = some (ks[j]!, vs[j]!) := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, j, by simp; omega, ?_, ?_⟩
  · simp [getElem!_pos ks j hj, getElem!_pos vs j (by omega)]
  · intro j' hj'
    have := hf j' hj'
    simp only [List.getElem_zip, Bool.not_eq_true']
    rw [getElem!_pos ks j' (by omega)] at this
    simpa using this

/-- `Map.make (ks.zip vs)` is the record `MkRec` builds. -/
theorem make_eq_mkFields {m : Mem} {ks : List Attr} {vs : List Value} {mk : prog.MkRec}
    (h : MkRecR m ks mk) (hl : ks.length = vs.length) :
    Map.make (ks.zip vs) = Map.mk (mkFields ks vs mk) := by
  have hs : (mkFields ks vs mk).SortedBy Prod.fst := by
    have := List.map_eq_implies_sortedBy (f := Prod.fst) (g := id) (xs := mkFields ks vs mk)
      (ys := mkKeys ks mk) (by simp [mkFields, mkKeys])
    exact this.mpr h.sorted
  have hmk : (Map.make (ks.zip vs)).toList.SortedBy Prod.fst :=
    Map.wf_iff_sorted.mp (Map.make_wf _)
  have heq : ∀ x, x ∈ mkFields ks vs mk ↔ x ∈ (Map.make (ks.zip vs)).toList := by
    intro x
    rw [mem_make_iff]
    constructor
    · intro hx
      simp only [mkFields, List.mem_map] at hx
      obtain ⟨jj, hjj, rfl⟩ := hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hjj
      exact find?_zip_first hl _ (h.lt i hi) (h.first i hi)
    · intro hx
      have hx' := hx
      rw [List.find?_eq_some_iff_getElem] at hx'
      obtain ⟨hp, j, hj, hxj, hfirst⟩ := hx'
      simp only [List.length_zip] at hj
      have hjk : j < ks.length := by omega
      have hxe : x = (ks[j]!, vs[j]!) := by
        rw [← hxj]; simp [getElem!_pos ks j hjk, getElem!_pos vs j (by omega)]
      obtain ⟨i, hi, hik⟩ := h.cover j hjk
      have hlt := h.lt i hi
      -- `idx[i]` and `j` are both the first position of the key
      have hfj : ∀ j' < j, ks[j']! ≠ ks[j]! := by
        intro j' hj' e
        have := hfirst j' hj'
        simp only [List.getElem_zip, Bool.not_eq_true'] at this
        rw [hxe, ← getElem!_pos ks j' (by omega), e] at this
        simp at this
      have hij : mk.idx.val[i].val = j := by
        rcases Nat.lt_trichotomy mk.idx.val[i].val j with h1 | h1 | h1
        · exact absurd hik (hfj _ h1)
        · exact h1
        · exact absurd hik.symm (h.first i hi j h1)
      rw [hxe]
      simp only [mkFields, List.mem_map]
      exact ⟨mk.idx.val[i], List.getElem_mem hi, by rw [hij]⟩
  have := List.sortedBy_equiv_implies_eq Prod.fst hs hmk
    ⟨fun x hx => (heq x).mp hx, fun x hx => (heq x).mpr hx⟩
  rw [this]; rfl

theorem MkRecR.push_wk {st rq li wk wk' : alloc.vec.Vec Std.U8} {xs : List Std.U8}
    {ks : List Attr} {mk : prog.MkRec} (h : MkRecR (Mem.ofVecs st rq li wk) ks mk)
    (hw : wk'.val = wk.val ++ xs) : MkRecR (Mem.ofVecs st rq li wk') ks mk :=
  { h with key := fun i h1 h2 => (h.key i h1 h2).push_wk hw }

/-- The fields `fs` hold the bindings `kvs`, in order: key address, value address. -/
abbrev HoldsF (m : Mem) (kvs : List (Attr × Value)) (fs : List (Std.U32 × Std.U32)) : Prop :=
  List.Forall₂ (fun kv f => MStrAt m (toU32 f.1) kv.1 ∧ OCorr m kv.2 (toU32 f.2)) kvs fs

theorem HoldsF.push_wk {st rq li wk wk' : alloc.vec.Vec Std.U8} {xs : List Std.U8}
    {kvs : List (Attr × Value)} {fs : List (Std.U32 × Std.U32)}
    (h : HoldsF (Mem.ofVecs st rq li wk) kvs fs) (hw : wk'.val = wk.val ++ xs) :
    HoldsF (Mem.ofVecs st rq li wk') kvs fs :=
  List.Forall₂.imp (fun _ _ h => ⟨h.1.extend (MExt.ofVecs hw), h.2.push_wk hw⟩) h

theorem length_mkFields (ks : List Attr) (vs : List Value) (mk : prog.MkRec) :
    (mkFields ks vs mk).length = mk.idx.val.length := by simp [mkFields]

/-- `collect_fields_loop` from `i`: for each key `i' ≥ i`, materializes the cell
    `stack[base + idx[i']]` and appends `(keys[i'], address)` to `fields`. -/
theorem collect_fields_loop_spec (hplat : System.Platform.numBits = 64)
    (st rq li : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (base sp : Std.Usize)
    (mk : prog.MkRec) {ks : List Attr} {vs : List Value} (hsp : sp.val ≤ stack.length)
    (hb : base.val ≤ sp.val) (hkv : ks.length = vs.length) :
    ∀ (wk : alloc.vec.Vec Std.U8) (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (i : Std.Usize),
      i.val ≤ mk.keys.length →
      MkRecR (Mem.ofVecs st rq li wk) ks mk →
      CellsO (Mem.ofVecs st rq li wk) vs stack base.val sp.val →
      HoldsF (Mem.ofVecs st rq li wk) ((mkFields ks vs mk).take i.val) fields.val →
      exec.collect_fields_loop wk stack base sp mk fields i ⦃ r wk' fields' =>
        ∃ xs, wk'.val = wk.val ++ xs ∧
        (r = .Ok () → HoldsF (Mem.ofVecs st rq li wk') (mkFields ks vs mk) fields'.val) ∧
        (∀ e, r = .Err e → e = .Vm .OutOfMemory) ⦄ := by
  have hU := usize_max_ge hplat
  intro wk fields i
  induction hm : mk.keys.length - i.val generalizing wk fields i with
  | zero =>
    intro hi hR hc hf
    rw [exec.collect_fields_loop]
    have : ¬ (i < alloc.vec.Vec.len mk.keys) := by simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [this, ite_false, WP.spec_ok, WP.uncurry'_pair]
    refine ⟨[], by simp, fun _ => ?_, (fun e he => by cases he)⟩
    have := hR.len; simp only [alloc.vec.Vec.length] at this hi hm
    rwa [List.take_of_length_le (by rw [length_mkFields]; omega)] at hf
  | succ n ih =>
    intro hi hR hc hf
    rw [exec.collect_fields_loop]
    have hlt : i < alloc.vec.Vec.len mk.keys := by simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [hlt, ite_true]
    have hvl := hc.length_eq
    simp only [List.length_take, List.length_drop] at hvl
    have hii : i.val < mk.idx.val.length := by
      have := hR.len; simp only [alloc.vec.Vec.length] at this; scalar_tac
    have hik : i.val < mk.keys.val.length := by scalar_tac
    step as ⟨ji, hji⟩
    have hj := hR.lt i.val hii
    step as ⟨j, hj'⟩
    have hjv : j.val = mk.idx.val[i.val].val := by rw [hj', hji]; simp
    step as ⟨d, hd⟩
    have hjd : ¬ (j ≥ d) := by
      simp only [alloc.vec.Vec.length] at hsp; scalar_tac
    simp only [hjd, ite_false]
    step as ⟨i4, hi4⟩
    obtain ⟨hjvs, hs, hcj⟩ := hc.get hsp (base.val + j.val) (by omega) (by
      simp only [alloc.vec.Vec.length] at hsp; omega)
    simp only [Nat.add_sub_cancel_left] at hjvs hcj
    step as ⟨c, hcv⟩
    have hci : c = stack.val[base.val + j.val] := by rw [hcv]; congr 1
    rw [← hci] at hcj
    step with ensure_ref_spec hplat st rq li wk hcj as ⟨r, wk1, xs1, hw1, hRr⟩
    obtain ⟨hok, herr, -⟩ := hRr
    rcases r with a | e
    · rsimp
      step as ⟨kk, hkk⟩
      have hfl : fields.val.length < Usize.max := by
        have := hf.length_eq; have := alloc.vec.Vec.len_ineq mk.keys
        simp only [List.length_take, length_mkFields] at *; omega
      step with alloc.vec.Vec.push_spec fields (kk, a) hfl as ⟨fields1, hfields1⟩
      step as ⟨i1, hi1⟩
      have hR1 := hR.push_wk hw1
      have hc1 := hc.push_wk hw1
      have hf1 : HoldsF (Mem.ofVecs st rq li wk1) ((mkFields ks vs mk).take i1.val)
          fields1.val := by
        rw [hfields1, hi1, List.take_add_one,
          List.getElem?_eq_getElem (by rw [length_mkFields]; exact hii)]
        refine List.rel_append (hf.push_wk hw1) (List.Forall₂.cons ⟨?_, ?_⟩ List.Forall₂.nil)
        · simp only [mkFields, List.getElem_map]
          have := (hR1.key i.val hik hii)
          rw [hkk]; exact this.2
        · simp only [mkFields, List.getElem_map]
          rw [← hjv, getElem!_pos vs j.val hjvs]
          exact hok a rfl
      apply WP.spec_mono (ih wk1 fields1 i1 (by omega) (by omega) hR1 hc1 hf1)
      rintro ⟨r', wk', fields'⟩ ⟨xs2, hw2, h1, h2⟩
      exact ⟨xs1 ++ xs2, by rw [hw2, hw1, List.append_assoc], h1, h2⟩
    · rsimp
      exact ⟨xs1, hw1, (fun h => by cases h), (fun e' he => by cases he; exact herr e rfl)⟩

/-- `MkRec`: the cells `stack[base..sp]` hold `vs` (in push order), and `mk` is decoded from
    `.mkRecord ks` (`MkRecR`). Unless the working segment is full, the result cell holds
    `.record (Map.make (ks.zip vs))`, the value `InstrSem.exec1` pushes for `.mkRecord ks`, in
    the new memory; the working segment only grows. -/
theorem op_mkrec_spec (hplat : System.Platform.numBits = 64)
    (st rq li wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (base sp : Std.Usize)
    (mk : prog.MkRec) (fields : alloc.vec.Vec (Std.U32 × Std.U32)) {ks : List Attr}
    {vs : List Value} (hsp : sp.val ≤ stack.length) (hb : base.val ≤ sp.val)
    (hkv : ks.length = vs.length)
    (hc : CellsO (Mem.ofVecs st rq li wk) vs stack base.val sp.val)
    (hR : MkRecR (Mem.ofVecs st rq li wk) ks mk) :
    exec.op_mkrec wk stack base sp mk fields ⦃ r wk' fields' =>
      ∃ xs, wk'.val = wk.val ++ xs ∧
      (∀ c, r = .Ok c → CellO (Mem.ofVecs st rq li wk') (.record (Map.make (ks.zip vs))) c) ∧
      (∀ e, r = .Err e → e = .Vm .OutOfMemory) ⦄ := by
  unfold exec.op_mkrec
  have hlen : ¬ (alloc.vec.Vec.len mk.keys != alloc.vec.Vec.len mk.idx) = true := by
    have := hR.len
    simp only [bne_iff_ne, ne_eq, Decidable.not_not]
    apply UScalar.eq_equiv _ _ |>.mpr
    simp only [alloc.vec.Vec.len_val]; exact this.symm
  simp only [hlen, Bool.false_eq_true, ite_false, alloc.vec.Vec.clear, bind_ok]
  step with collect_fields_loop_spec hplat st rq li stack base sp mk hsp hb hkv wk
    (alloc.vec.Vec.from [] (by simp)) 0#usize (by simp) hR hc
    (by simp [alloc.vec.Vec.from_val]) as ⟨r, wk1, fields2, xs1, hw1, hok, herr⟩
  rcases r with _ | e
  swap
  · rsimp
    exact ⟨xs1, hw1, (fun c h => by cases h), (fun e' he => by cases he; exact herr e rfl)⟩
  rsimp
  have hf2 := hok rfl
  have hn : fields2.length < 2^32 := by
    have := hf2.length_eq; have := hR.small; have := hR.len
    simp only [length_mkFields, alloc.vec.Vec.length] at *; omega
  step with push_rec_spec hplat st rq li wk1 fields2 hf2 hn as ⟨r1, wk2, xs2, hw2, hRr⟩
  obtain ⟨hok2, herr2, -⟩ := hRr
  rw [make_eq_mkFields hR hkv]
  rcases r1 with a | e
  · rsimp
    step with cref_cellO (by rw [toU8_TAG_REC]; rfl) (by simp only [valTag]; decide)
      (by simp only [valTag]; decide) (hok2 a rfl) as ⟨c, hc'⟩
    exact ⟨xs1 ++ xs2, by rw [hw2, hw1, List.append_assoc], (fun c' h => by cases h; exact hc'),
      (fun e he => by cases he)⟩
  · rsimp
    exact ⟨xs1 ++ xs2, by rw [hw2, hw1, List.append_assoc], (fun c h => by cases h),
      (fun e' he => by cases he; exact herr2 e rfl)⟩

end CedarxProofs
