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

import KernelProofs.Bytecode
import CedarxSpec.Exec.Arena

/-!
# The byte appenders of the arena

`push_u32`, `push_bytes`, `esc_comp` and `enc_name` (`kernel/src/arena.rs`) against
`Cedarx.Packed.pushU32`, `pushBytes` and `encName` (`CedarxSpec/Exec/{Bytes,Arena}.lean`): the
bytes they append are the bytes the Lean functions append. `enc_name` escapes the UTF-8 bytes
of each component (it doubles the byte `58`, `:`), and `escComp` escapes its characters; they
agree since `58` is the encoding of `:` and of no other character (`escB_escChars`).
-/

open Aeneas Aeneas.Std Result
open CommonProofs

namespace KernelProofs

/-! ### Integers and byte strings -/

/-- The four little-endian bytes of `w`, as `pushU32` appends them. -/
def le32 (w : UInt32) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

theorem pushU32_toList (b : ByteArray) (w : UInt32) :
    (Cedarx.Packed.pushU32 b w).data.toList = b.data.toList ++ le32 w := by
  simp [Cedarx.Packed.pushU32, ByteArray.push, le32]

theorem pushBytes_toList (b c : ByteArray) :
    (Cedarx.Packed.pushBytes b c).data.toList = b.data.toList ++ c.data.toList := by
  simp only [Cedarx.Packed.pushBytes, ByteArray.data_append, Array.toList_append]

theorem shr_ok {v r : Std.U32} {s : Std.I32} (h : (v >>> s : Result Std.U32) = ok r)
    (h0 : 0 ≤ s.val) (h1 : s.val < 32) : r.bv = v.bv >>> s.toNat :=
  (ok_of_spec (UScalar.ShiftRight_IScalar_spec v s h0 h1) h).2

theorem toU8_cast (x : Std.U32) : toU8 (UScalar.cast .U8 x) = ⟨x.bv.setWidth 8⟩ := by
  simp [toU8]

theorem push_u32_ok {b r : alloc.vec.Vec Std.U8} {v : Std.U32}
    (h : cedarc_kernel.arena.push_u32 b v = ok r) (w : UInt32) (hw : w.toBitVec = v.bv) :
    r.val.map toU8 = b.val.map toU8 ++ le32 w := by
  unfold cedarc_kernel.arena.push_u32 at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
  obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
  have e1 := shr_ok hi1 (by decide) (by decide)
  have e3 := shr_ok hi3 (by decide) (by decide)
  have e5 := shr_ok hi5 (by decide) (by decide)
  rw [push_eq_ok h, push_eq_ok hb3, push_eq_ok hb2, push_eq_ok hb1]
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
    List.nil_append, le32]
  congr 1
  simp only [toU8_cast, e1, e3, e5, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toBitVec_inj.mp <;>
    simp [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, hw]

/-- The eight little-endian bytes of `w`, as `pushU64` appends them. -/
def le64B (w : UInt64) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
   (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]

theorem pushU64_toList (b : ByteArray) (w : UInt64) :
    (Cedarx.Packed.pushU64 b w).data.toList = b.data.toList ++ le64B w := by
  simp [Cedarx.Packed.pushU64, ByteArray.push, le64B]

theorem shr64_ok {v r : Std.U64} {s : Std.I32} (h : (v >>> s : Result Std.U64) = ok r)
    (h0 : 0 ≤ s.val) (h1 : s.val < 64) : r.bv = v.bv >>> s.toNat :=
  (ok_of_spec (UScalar.ShiftRight_IScalar_spec v s h0 h1) h).2

theorem toU8_cast64 (x : Std.U64) : toU8 (UScalar.cast .U8 x) = ⟨x.bv.setWidth 8⟩ := by
  simp [toU8]

theorem push_u64_ok {b r : alloc.vec.Vec Std.U8} {v : Std.U64}
    (h : cedarc_kernel.arena.push_u64 b v = ok r) (w : UInt64) (hw : w.toBitVec = v.bv) :
    r.val.map toU8 = b.val.map toU8 ++ le64B w := by
  unfold cedarc_kernel.arena.push_u64 at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
  obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
  obtain ⟨b4, hb4, h⟩ := bind_eq_ok h
  obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
  obtain ⟨b5, hb5, h⟩ := bind_eq_ok h
  obtain ⟨i9, hi9, h⟩ := bind_eq_ok h
  obtain ⟨b6, hb6, h⟩ := bind_eq_ok h
  obtain ⟨i11, hi11, h⟩ := bind_eq_ok h
  obtain ⟨b7, hb7, h⟩ := bind_eq_ok h
  obtain ⟨i13, hi13, h⟩ := bind_eq_ok h
  have e1 := shr64_ok hi1 (by decide) (by decide)
  have e3 := shr64_ok hi3 (by decide) (by decide)
  have e5 := shr64_ok hi5 (by decide) (by decide)
  have e7 := shr64_ok hi7 (by decide) (by decide)
  have e9 := shr64_ok hi9 (by decide) (by decide)
  have e11 := shr64_ok hi11 (by decide) (by decide)
  have e13 := shr64_ok hi13 (by decide) (by decide)
  rw [push_eq_ok h, push_eq_ok hb7, push_eq_ok hb6, push_eq_ok hb5, push_eq_ok hb4,
    push_eq_ok hb3, push_eq_ok hb2, push_eq_ok hb1]
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
    List.nil_append, le64B]
  congr 1
  simp only [toU8_cast64, e1, e3, e5, e7, e9, e11, e13, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toBitVec_inj.mp <;>
    simp [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, hw]

theorem push_bytes_ok {b bs r : alloc.vec.Vec Std.U8}
    (h : cedarc_kernel.arena.push_bytes b bs = ok r) : r.val = b.val ++ bs.val := by
  have : ∀ n (out : alloc.vec.Vec Std.U8) (i : Usize) r, bs.val.length - i.val = n →
      cedarc_kernel.arena.push_bytes_loop out bs i = ok r → r.val = out.val ++ bs.val.drop i.val := by
    intro n
    induction n with
    | zero =>
      intro out i r hn h
      rw [cedarc_kernel.arena.push_bytes_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi; omega
      · simp only [Result.ok.injEq] at h; subst h
        simp [List.drop_eq_nil_of_le (by omega : bs.val.length ≤ i.val)]
    | succ n ih =>
      intro out i r hn h
      rw [cedarc_kernel.arena.push_bytes_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨out1, ho, h2⟩ := bind_eq_ok h1
        obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        rw [ih out1 i1 r (by have := add1_eq_ok hi1; omega) h3, push_eq_ok ho, add1_eq_ok hi1,
          List.drop_eq_getElem_cons hi]
        simp
      · rename_i hi; rw [usize_lt_len] at hi; omega
  simpa using this _ b 0#usize r rfl h

theorem cast32_toBitVec (x : Usize) (n : Nat) (hn : x.val = n) :
    n.toUInt32.toBitVec = (UScalar.cast .U32 x).bv := by
  apply BitVec.eq_of_toNat_eq
  rw [UScalar.bv_toNat, UScalar.cast_val_eq, hn]
  simp [UScalarTy.numBits]

theorem size_of_rstr {v : alloc.vec.Vec Std.U8} {s : String} (h : RStr v s) :
    s.toUTF8.size = v.val.length := by
  have := congrArg List.length h
  simp only [List.length_map, Array.length_toList] at this
  rw [ByteArray.size, this]

/-! ### Names -/

/-- Double every `:` byte. -/
def escB : List UInt8 → List UInt8
  | [] => []
  | x :: xs => if x = 58 then 58 :: 58 :: escB xs else x :: escB xs

theorem escB_append (a b : List UInt8) : escB (a ++ b) = escB a ++ escB b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, escB]; split <;> simp [ih]

theorem escB_of_not_mem : ∀ {l : List UInt8}, 58 ∉ l → escB l = l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [escB, Ne.symm h.1, ↓reduceIte, escB_of_not_mem h.2]

theorem not_mem_enc_ne_colon {c : Char} (h : c ≠ ':') : 58 ∉ String.utf8EncodeChar c :=
  fun hm => enc_ne_colon h 58 hm rfl

theorem escB_escChars : ∀ (l : List Char),
    enc (Cedarx.Packed.escChars l) = escB (enc l)
  | [] => rfl
  | c :: cs => by
    simp only [Cedarx.Packed.escChars, enc_cons, escB_append]
    split
    · subst_vars; simp [utf8EncodeChar_colon, escB, escB_escChars cs]
    · rename_i h
      rw [escB_of_not_mem (not_mem_enc_ne_colon h), enc_cons, escB_escChars cs]

theorem not_mem_enc {l : List Char} (h : ':' ∉ l) : 58 ∉ enc l := by
  simp only [enc, List.mem_flatMap, not_exists, not_and]
  intro c hc
  exact not_mem_enc_ne_colon (fun e => h (e ▸ hc))

theorem utf8_escComp (s : String) :
    (Cedarx.Packed.escComp s).toUTF8.data.toList = escB s.toUTF8.data.toList := by
  unfold Cedarx.Packed.escComp
  split
  · rw [toUTF8_toList, toUTF8_toList, String.toList_ofList]
    exact escB_escChars _
  · rename_i h
    have : ':' ∉ s.toList := by
      intro hm; apply h; rw [String.contains_char_eq]; exact decide_eq_true hm
    rw [toUTF8_toList, escB_of_not_mem (not_mem_enc this)]

theorem utf8_append (a b : String) :
    (a ++ b).toUTF8.data.toList = a.toUTF8.data.toList ++ b.toUTF8.data.toList := by
  simp [String.toUTF8, String.toByteArray_append, ByteArray.data_append]

/-- The bytes of an encoded type name: each path component escaped and followed by `:/`, then
    the escaped id. -/
def encB (path : List String) (id : String) : List UInt8 :=
  path.flatMap (fun c => escB c.toUTF8.data.toList ++ [58, 47]) ++ escB id.toUTF8.data.toList

theorem utf8_encComps : ∀ (ps : List String) (i : String),
    (Cedarx.Packed.encComps ps i).toUTF8.data.toList = encB ps i
  | [], i => by
    simp only [Cedarx.Packed.encComps, encB, List.flatMap_nil, List.nil_append]
    exact utf8_escComp i
  | p :: ps, i => by
    simp only [Cedarx.Packed.encComps, utf8_append, utf8_escComp, utf8_encComps ps i, encB,
      List.flatMap_cons, List.append_assoc]
    rfl

theorem esc_comp_ok {out s r : alloc.vec.Vec Std.U8}
    (h : cedarc_kernel.arena.esc_comp out s = ok r) :
    r.val.map toU8 = out.val.map toU8 ++ escB (s.val.map toU8) := by
  have : ∀ n (out : alloc.vec.Vec Std.U8) (i : Usize) r, s.val.length - i.val = n →
      cedarc_kernel.arena.esc_comp_loop out s i = ok r →
      r.val.map toU8 = out.val.map toU8 ++ escB ((s.val.drop i.val).map toU8) := by
    intro n
    induction n with
    | zero =>
      intro out i r hn h
      rw [cedarc_kernel.arena.esc_comp_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi; omega
      · simp only [Result.ok.injEq] at h; subst h
        simp [List.drop_eq_nil_of_le (by omega : s.val.length ≤ i.val), escB]
    | succ n ih =>
      intro out i r hn h
      rw [cedarc_kernel.arena.esc_comp_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨out1, ho1, h2⟩ := bind_eq_ok h1
        obtain ⟨out2, ho2, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        rw [ih out2 i1 r (by have := add1_eq_ok hi1; omega) h4, push_eq_ok ho2, add1_eq_ok hi1,
          List.drop_eq_getElem_cons hi, List.map_cons, escB]
        have hc : (toU8 s.val[i.val] = 58) ↔ s.val[i.val] = 58#u8 := by
          constructor
          · intro e; apply UScalar.eq_of_val_eq
            have := congrArg UInt8.toNat e
            simpa [toU8, UInt8.toNat] using this
          · intro e; rw [e]; rfl
        split at ho1
        · rename_i e
          rw [ite_eq_left_iff.mpr (fun h => absurd (hc.mpr e) h), push_eq_ok ho1, e]
          simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            List.cons_append, List.nil_append]
          rfl
        · rename_i e
          simp only [Result.ok.injEq] at ho1; subst ho1
          simp [show ¬ toU8 s.val[i.val] = 58 from fun h => e (hc.mp h)]
      · rename_i hi; rw [usize_lt_len] at hi; omega
  simpa using this _ out 0#usize r rfl h

/-- `enc_name` is `encName`: its bytes are the UTF-8 bytes of the encoded name. -/
theorem enc_name_rel {n : cedarc_kernel.types.Name} {n' : Cedar.Spec.Name} (hn : RName n n') {r}
    (h : cedarc_kernel.arena.enc_name n = ok r) : RStr r (Cedarx.Packed.encName n') := by
  unfold cedarc_kernel.arena.enc_name at h
  simp only [deref_bind] at h
  obtain ⟨⟨v, out⟩, hl, h1⟩ := bind_eq_ok h
  have hlen := hn.2.length_eq
  have : ∀ k (out : alloc.vec.Vec Std.U8) (i : Usize) r, n.path.val.length - i.val = k →
      cedarc_kernel.arena.enc_name_loop n out i = ok r →
      r.1 = n.id ∧ r.2.val.map toU8 = out.val.map toU8 ++
        (n'.path.drop i.val).flatMap (fun c => escB c.toUTF8.data.toList ++ [58, 47]) := by
    intro k
    induction k with
    | zero =>
      intro out i r hk h
      rw [cedarc_kernel.arena.enc_name_loop.eq_1] at h
      simp only [deref_bind] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi; omega
      · simp only [Result.ok.injEq] at h; subst h
        simp [List.drop_eq_nil_of_le (by omega : n'.path.length ≤ i.val)]
    | succ k ih =>
      intro out i r hk h
      rw [cedarc_kernel.arena.enc_name_loop.eq_1] at h
      simp only [deref_bind] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨out1, ho1, h2⟩ := bind_eq_ok h1
        obtain ⟨out2, ho2, h3⟩ := bind_eq_ok h2
        obtain ⟨out3, ho3, h4⟩ := bind_eq_ok h3
        obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
        obtain ⟨e1, e2⟩ := ih out3 i1 r (by have := add1_eq_ok hi1; omega) h5
        refine ⟨e1, ?_⟩
        have hc := hn.2.get hi (by omega)
        simp only [List.get_eq_getElem, RStr] at hc
        rw [e2, push_eq_ok ho3, push_eq_ok ho2, add1_eq_ok hi1,
          List.drop_eq_getElem_cons (by omega : i.val < n'.path.length)]
        simp only [List.map_append, esc_comp_ok ho1, hc, List.flatMap_cons, List.append_assoc]
        rfl
      · rename_i hi; rw [usize_lt_len] at hi; omega
  obtain ⟨e1, e2⟩ := this _ _ 0#usize _ rfl hl
  simp only at e1 e2; subst e1
  unfold RStr Cedarx.Packed.encName
  rw [esc_comp_ok h1, e2, utf8_encComps, encB, hn.1]
  simp

/-! ### Arena appenders -/

theorem pushU8_toList (b : ByteArray) (v : UInt8) :
    (Cedarx.Packed.pushU8 b v).data.toList = b.data.toList ++ [v] := by
  simp [Cedarx.Packed.pushU8, ByteArray.push]

/-- A ref: a `u32` with the bits of the Lean `UInt32`. -/
def RRef (x : Std.U32) (y : UInt32) : Prop := x.bv = y.toBitVec

theorem rarena_size {a : cedarc_kernel.bytecode.Arena} {a' : Cedarx.Packed.Arena} (ha : RArena a a') :
    a'.data.size = a.data.val.length := by
  have := congrArg List.length ha
  simp only [List.length_map, Array.length_toList] at this
  rw [ByteArray.size, this]

theorem off_rel {a : cedarc_kernel.bytecode.Arena} {a' : Cedarx.Packed.Arena} (ha : RArena a a') :
    RRef (UScalar.cast .U32 (alloc.vec.Vec.len a.data)) a'.data.size.toUInt32 :=
  (cast32_toBitVec _ _ (by simp [alloc.vec.Vec.len, rarena_size ha])).symm

theorem push_str_rel {a : cedarc_kernel.bytecode.Arena} {a' : Cedarx.Packed.Arena} (ha : RArena a a')
    {s : alloc.vec.Vec Std.U8} {s' : String} (hs : RStr s s') {r}
    (h : cedarc_kernel.arena.push_str a s = ok r) :
    RArena r.1 (a'.pushStr s').1 ∧ RRef r.2 (a'.pushStr s').2 := by
  unfold cedarc_kernel.arena.push_str at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨d, hd, h⟩ := bind_eq_ok h
  obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
  obtain ⟨d2, hd2, h⟩ := bind_eq_ok h
  simp only [Result.ok.injEq] at h; subst h
  refine ⟨?_, off_rel ha⟩
  unfold RArena RBytes Cedarx.Packed.Arena.pushStr
  simp only [pushBytes_toList, pushU32_toList, pushU8_toList]
  rw [push_bytes_ok hd2, List.map_append,
    push_u32_ok hd1 _ (cast32_toBitVec _ s'.toUTF8.size (by simp only [alloc.vec.Vec.len]; exact (size_of_rstr hs).symm)),
    push_eq_ok hd, ← hs, ← ha]
  simp [cedarc_kernel.arena.TAG_STR, toU8]

theorem push_uid_rel {a : cedarc_kernel.bytecode.Arena} {a' : Cedarx.Packed.Arena} (ha : RArena a a')
    {t e : alloc.vec.Vec Std.U8} {t' e' : String} (ht : RStr t t') (he : RStr e e') {r}
    (h : cedarc_kernel.arena.push_uid a t e = ok r) :
    RArena r.1 (a'.pushUid t' e').1 ∧ RRef r.2 (a'.pushUid t' e').2 := by
  unfold cedarc_kernel.arena.push_uid at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨d, hd, h⟩ := bind_eq_ok h
  obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
  obtain ⟨d2, hd2, h⟩ := bind_eq_ok h
  obtain ⟨d3, hd3, h⟩ := bind_eq_ok h
  obtain ⟨d4, hd4, h⟩ := bind_eq_ok h
  simp only [Result.ok.injEq] at h; subst h
  refine ⟨?_, off_rel ha⟩
  unfold RArena RBytes Cedarx.Packed.Arena.pushUid
  simp only [pushBytes_toList, pushU32_toList, pushU8_toList]
  rw [push_bytes_ok hd4, List.map_append,
    push_u32_ok hd3 _ (cast32_toBitVec _ e'.toUTF8.size (by simp only [alloc.vec.Vec.len]; exact (size_of_rstr he).symm)),
    push_bytes_ok hd2, List.map_append,
    push_u32_ok hd1 _ (cast32_toBitVec _ t'.toUTF8.size (by simp only [alloc.vec.Vec.len]; exact (size_of_rstr ht).symm)),
    push_eq_ok hd, ← ht, ← he, ← ha]
  simp [cedarc_kernel.arena.TAG_UID, toU8]

theorem push_ip_rel {a : cedarc_kernel.bytecode.Arena} {a' : Cedarx.Packed.Arena} (ha : RArena a a')
    (v6 : Bool) {pre : Std.U8} {pre' : UInt8} (hp : toU8 pre = pre') {hi lo : Std.U64}
    {hi' lo' : UInt64} (hh : hi.bv = hi'.toBitVec) (hl : lo.bv = lo'.toBitVec) {r}
    (h : cedarc_kernel.arena.push_ip a v6 pre hi lo = ok r) :
    RArena r.1 (a'.pushIp v6 pre' hi' lo').1 ∧ RRef r.2 (a'.pushIp v6 pre' hi' lo').2 := by
  unfold cedarc_kernel.arena.push_ip at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨d, hd, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
  obtain ⟨d2, hd2, h⟩ := bind_eq_ok h
  obtain ⟨d3, hd3, h⟩ := bind_eq_ok h
  obtain ⟨d4, hd4, h⟩ := bind_eq_ok h
  simp only [Result.ok.injEq] at h; subst h
  refine ⟨?_, off_rel ha⟩
  unfold RArena RBytes Cedarx.Packed.Arena.pushIp
  simp only [pushU64_toList, pushU8_toList]
  rw [push_u64_ok hd4 _ hl.symm, push_u64_ok hd3 _ hh.symm, push_eq_ok hd2, push_eq_ok hd1,
    push_eq_ok hd, ← ha, ← hp]
  unfold cedarc_kernel.arena.bool_byte at hi1
  cases v6 <;> simp only [Result.ok.injEq, Bool.false_eq_true, ↓reduceIte] at hi1 <;> subst hi1 <;>
    simp [cedarc_kernel.arena.TAG_IP, toU8]

theorem push_ip_net_rel {a : cedarc_kernel.bytecode.Arena} {a' : Cedarx.Packed.Arena} (ha : RArena a a')
    {n : cedar_common_kernel.ext.ipaddr.IpNet} {n' : Cedar.Spec.IPAddr} (hn : RIp n n') {r}
    (h : cedarc_kernel.arena.push_ip_net a n = ok r) :
    RArena r.1 (a'.pushIpNet n').1 ∧ RRef r.2 (a'.pushIpNet n').2 := by
  unfold cedarc_kernel.arena.push_ip_net at h
  obtain ⟨⟨v6, pre, hi, lo⟩, hf, h⟩ := bind_eq_ok h
  obtain ⟨e1, e2, e3, e4⟩ := ip_fields_rel hn hf
  unfold Cedarx.Packed.Arena.pushIpNet
  generalize Cedarx.Packed.ipFields n' = q at e1 e2 e3 e4
  obtain ⟨v6', pre', hi', lo'⟩ := q
  simp only at e1 e2 e3 e4 ⊢
  subst e1
  exact push_ip_rel ha v6 e2 e3 e4 h

end KernelProofs
