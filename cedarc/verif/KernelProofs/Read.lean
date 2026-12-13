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

import KernelProofs.Wire
import CedarcSpec.Exec.Read
import CedarcSpec.Thm.Read

/-!
# The byte reader

Refinement of `kernel/src/read.rs` against `CedarcSpec/Exec/Read.lean`. A Rust reader `f b p`
returns the value and the next offset; `RdOk g F R` says that whenever `g p` returns
`Ok (x, q)`, the Lean reader `F` run from `p` returns `.ok (y, q)` with `R x y`.

`validate_utf8` is the loop of `ByteArray.validateUTF8.go` (`Init/Data/String/Basic.lean:89`)
and `utf8_at` is `validateUTF8At` with `utf8ByteSize` (`utf8_at_ok`); the lemmas `vat_one` to
`vat_four` on `validateUTF8At` are those of `cedarx/verif/KernelProofs/Utf8.lean`.
-/

open Aeneas Aeneas.Std Result
open CommonProofs (usub_ok uadd_ok)
open Cedarc.Read Cedarc.Proof

namespace KernelProofs

/-- A Rust reader `g` (of the buffer, fixed) against a Lean reader `F`. -/
def RdOk {T β : Type} (g : Usize → Result (core.result.Result (T × Usize) cedarc_kernel.err.ReadErr))
    (F : R β) (Rl : T → β → Prop) : Prop :=
  ∀ p x q, g p = ok (.Ok (x, q)) → ∃ y, F.run p.val = .ok (y, q.val) ∧ Rl x y

theorem rbytes_get {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') {i : Nat}
    (hi : i < b.val.length) : b'[i]'(by rw [rbytes_size hb]; exact hi) = toU8 b.val[i] := by
  have e : b'.data.toList = b.val.map toU8 := hb.symm
  simp only [ByteArray.getElem_eq_getElem_data, ← Array.getElem_toList, e, List.getElem_map]

theorem rbytes_get! {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') {i : Nat}
    (hi : i < b.val.length) : b'.get! i = toU8 b.val[i] := by
  rw [← rbytes_get hb hi]
  have : i < b'.size := by rw [rbytes_size hb]; exact hi
  simp [ByteArray.get!, this, ByteArray.getElem_eq_getElem_data]

/-! ### Scalars and bytes -/

theorem read_u8_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.read.u8 b) (u8 b') (fun x y => toU8 x = y) := by
  intro p x q h
  unfold cedarc_kernel.read.u8 at h
  dsimp only at h
  split at h
  · rename_i hp
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlt, rfl⟩ := index_eq_ok hv
    have hp' : p.val < b'.size := by rw [rbytes_size hb]; exact hlt
    refine ⟨_, ?_, rfl⟩
    simp only [StateT.run, u8, hp', ↓reduceDIte, add1_eq_ok hi2]
    rw [rbytes_get hb hlt]
  · simp at h

theorem shl_ok' (x : Std.U32) (k : Std.I32) (h0 : k.val ≥ 0) (h1 : k.toNat < 32) :
    (x <<< k : Result Std.U32) = ok ⟨x.bv.shiftLeft k.toNat⟩ := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft, h0,
    show k.toNat < UScalarTy.U32.numBits from h1, ↓reduceIte]

theorem cast_usize_u32 (y : Std.U32) : (UScalar.cast .Usize y).val = y.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have h1 := y.hBounds
  have h2 : UScalarTy.U32.numBits ≤ UScalarTy.Usize.numBits := by
    simp only [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> simp [*]
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)

theorem read_u32_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.read.u32 b) (u32 b') (fun x y => x.val = y) := by
  intro p x q h
  unfold cedarc_kernel.read.u32 at h
  dsimp only at h
  split at h
  · obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have e2 := usub_ok hi2
    split at h
    · rename_i hge
      have hge' : 4 ≤ i2.val := by scalar_tac
      simp only [lift, Std.bind_ok] at h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
      obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
      obtain ⟨i8, hi8, h⟩ := bind_eq_ok h
      obtain ⟨i10, hi10, h⟩ := bind_eq_ok h
      obtain ⟨i11, hi11, h⟩ := bind_eq_ok h
      obtain ⟨i13, hi13, h⟩ := bind_eq_ok h
      obtain ⟨i15, hi15, h⟩ := bind_eq_ok h
      obtain ⟨i16, hi16, h⟩ := bind_eq_ok h
      obtain ⟨i18, hi18, h⟩ := bind_eq_ok h
      obtain ⟨i20, hi20, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [shl_ok' _ _ (by decide) (by decide)] at hi8 hi13 hi18
      simp only [Result.ok.injEq] at hi8 hi13 hi18
      subst hi8 hi13 hi18
      have e5 := add1_eq_ok hi5
      have e10 := uadd_ok hi10
      have e15 := uadd_ok hi15
      have e20 := uadd_ok hi20
      simp only [len_val] at e2
      obtain ⟨l3, rfl⟩ := index_eq_ok hi3
      obtain ⟨l6, rfl⟩ := index_eq_ok hi6
      obtain ⟨l11, rfl⟩ := index_eq_ok hi11
      obtain ⟨l16, rfl⟩ := index_eq_ok hi16
      have hsz := rbytes_size hb
      have hp4 : p.val + 4 ≤ b'.size := by rw [hsz]; omega
      refine ⟨_, ?_, rfl⟩
      simp only [StateT.run, u32, hp4, ↓reduceIte]
      have e0 := rbytes_get! hb (i := p.val) (by omega)
      have e1 := rbytes_get! hb (i := p.val + 1) (by omega)
      have e2' := rbytes_get! hb (i := p.val + 2) (by omega)
      have e3 := rbytes_get! hb (i := p.val + 3) (by omega)
      rw [e20]
      congr 2
      rw [cast_usize_u32]
      refine (congrArg BitVec.toNat (?_ : (Cedarx.Packed.readU32 b' p.val).toBitVec = _)).trans
        (UScalar.bv_toNat (ty := .U32) _)
      have f1 : b.val[i5.val] = b.val[p.val + 1] := by simp only [e5]
      have f2 : b.val[i10.val] = b.val[p.val + 2] := by simp only [e10]; rfl
      have f3 : b.val[i15.val] = b.val[p.val + 3] := by simp only [e15]; rfl
      simp only [Cedarx.Packed.readU32, e0, e1, e2', e3, f1, f2, f3, UInt32.toBitVec_or,
        UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, toU8, UScalar.bv_or, UScalar.cast]
      rfl
    · simp at h
  · simp at h

theorem extract_loop_ok (b : alloc.vec.Vec Std.U8) (p n : Usize) (_hpn : p.val + n.val ≤ b.val.length) :
    ∀ (out : alloc.vec.Vec Std.U8) (i : Usize) r, cedarc_kernel.read.extract_loop b p n out i = ok r →
      i.val ≤ n.val → r.val = out.val ++ ((b.val.drop (p.val + i.val)).take (n.val - i.val)) := by
  intro out i r h hi
  induction hm : n.val - i.val generalizing out i with
  | zero =>
    rw [cedarc_kernel.read.extract_loop.eq_1] at h
    split at h
    · rename_i hlt; have : i.val < n.val := hlt; omega
    · simp only [Result.ok.injEq] at h; subst h; simp
  | succ m ih =>
    rw [cedarc_kernel.read.extract_loop.eq_1] at h
    split at h
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨x, hx, h⟩ := bind_eq_ok h
      obtain ⟨hlt, rfl⟩ := index_eq_ok hx
      obtain ⟨out1, ho, h⟩ := bind_eq_ok h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      have e1 := uadd_ok hi1
      have e3 := add1_eq_ok hi3
      rw [ih out1 i3 h (by omega) (by omega), push_eq_ok ho, List.append_assoc]
      congr 1
      have hpi : p.val + i.val < b.val.length := by omega
      rw [List.drop_eq_getElem_cons hpi, List.take_succ_cons, e3]
      simp only [List.singleton_append, ← Nat.add_assoc]
      congr 1
      simp only [e1]
    · rename_i hlt; have : ¬ i.val < n.val := hlt; omega

theorem rbytes_extract {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') (p n : Nat) :
    (b'.extract p (p + n)).data.toList = ((b.val.drop p).take n).map toU8 := by
  have e : b'.data.toList = b.val.map toU8 := hb.symm
  simp [ByteArray.data_extract, Array.toList_extract, e, List.extract, List.map_drop, List.map_take]

theorem read_bytes_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') (n : Usize) :
    RdOk (cedarc_kernel.read.bytes b n) (bytes b' n.val) (fun v y => RBytes v y) := by
  intro p x q h
  unfold cedarc_kernel.read.bytes at h
  dsimp only at h
  split at h
  · obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have e2 := usub_ok hi2
    split at h
    · rename_i hn
      have hn' : n.val ≤ i2.val := hn
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [len_val] at e2
      have hv' := extract_loop_ok b p n (by omega) _ 0#usize _ hv (by simp)
      have hsz := rbytes_size hb
      have hpn : p.val + n.val ≤ b'.size := by rw [hsz]; omega
      refine ⟨b'.extract p.val (p.val + n.val), ?_, ?_⟩
      · simp only [StateT.run, bytes, hpn, ↓reduceIte, uadd_ok hi3]
      · show List.map toU8 _ = _
        rw [rbytes_extract hb, hv']
        simp
    · simp at h
  · simp at h

/-! ### UTF-8 -/

open ByteArray.utf8DecodeChar?

theorem mask_of {w m c : Std.U8} (h : w &&& m = c) : toU8 w &&& toU8 m = toU8 c := by
  rw [← h]; rfl

theorem mask_of_ne {w m c : Std.U8} (h : ¬ w &&& m = c) : ¬ toU8 w &&& toU8 m = toU8 c :=
  fun e => h (toU8_inj e)

theorem is_cont_ok {x : Std.U8} {r : Bool} (h : cedarc_kernel.read.is_cont x = ok r) :
    r = (toU8 x).isUTF8ContinuationByte := by
  unfold cedarc_kernel.read.is_cont at h
  simp only [lift, Std.bind_ok, Result.ok.injEq] at h
  subst h
  simp only [UInt8.isUTF8ContinuationByte]
  have : (x &&& 192#u8 = 128#u8) ↔ (toU8 x &&& 192 = 128) :=
    ⟨fun e => (mask_of e : toU8 x &&& toU8 192#u8 = toU8 128#u8), fun e => toU8_inj e⟩
  simp only [this]
  cases hc : toU8 x &&& 192 == 128 <;> simp_all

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


theorem toU32_le (a r : Std.U32) : (a ≤ r) ↔ (⟨a.bv⟩ : UInt32) ≤ ⟨r.bv⟩ := by
  rw [UScalar.le_equiv]; rfl

theorem toU32_lt (a r : Std.U32) : (a < r) ↔ (⟨a.bv⟩ : UInt32) < ⟨r.bv⟩ := by
  rw [UScalar.lt_equiv]; rfl

theorem utf8_at_ok {s : alloc.vec.Vec Std.U8} {d : ByteArray} (hs : RBytes s d) {i k : Usize}
    (h : cedarc_kernel.read.utf8_at s i = ok k) (hk : k.val ≠ 0) :
    ∃ (hj : i.val < d.size) (hv : d.validateUTF8At i.val = true),
      k.val = (d[i.val]'hj).utf8ByteSize (ByteArray.isUTF8FirstByte_of_validateUTF8At hv) := by
  unfold cedarc_kernel.read.utf8_at at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨w, hw, h⟩ := bind_eq_ok h
  obtain ⟨hlt, rfl⟩ := index_eq_ok hw
  have hsz := rbytes_size hs
  have hj : i.val < d.size := by omega
  have hW : d[i.val] = toU8 s.val[i.val] := rbytes_get hs hlt
  refine ⟨hj, ?_⟩
  split at h
  · rename_i h1
    simp only [Result.ok.injEq] at h; subst h
    obtain ⟨hv, e⟩ := vat_one hj (by rw [hW]; exact mask_of h1)
    exact ⟨hv, by rw [e]; rfl⟩
  · rename_i h1
    split at h
    · rename_i h2
      obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
      have e4 := usub_ok hi4; simp only [len_val] at e4
      split at h
      · rename_i g4
        have g4' : 1 < i4.val := g4
        obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
        have e5 := add1_eq_ok hi5
        obtain ⟨x, hx, h⟩ := bind_eq_ok h
        obtain ⟨l5, rfl⟩ := index_eq_ok hx
        obtain ⟨c, hc, h⟩ := bind_eq_ok h
        have ec := is_cont_ok hc
        split at h
        · rename_i hc'
          obtain ⟨i9, hi9, h⟩ := bind_eq_ok h
          rw [shl_ok' _ _ (by decide) (by decide)] at hi9
          simp only [Result.ok.injEq] at hi9; subst hi9
          obtain ⟨y, hy, h⟩ := bind_eq_ok h
          obtain ⟨_, rfl⟩ := index_eq_ok hy
          split at h
          · rename_i hr
            simp only [Result.ok.injEq] at h; subst h
            have hj1 : i.val + 1 < d.size := by omega
            have hW1 : d[i.val + 1] = toU8 s.val[i5.val] := by
              rw [rbytes_get hs (by omega)]; simp only [e5]
            have hv2 : verify₂ d[i.val] d[i.val + 1] = true := by
              rw [hW, hW1]
              simp only [verify₂, ← ec, hc', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [toU32_le] at hr
              exact decide_eq_true hr
            obtain ⟨hv, e⟩ := vat_two hj (by rw [hW]; exact mask_of_ne h1)
              (by rw [hW]; exact mask_of h2) hj1 hv2
            exact ⟨hv, by rw [e]; rfl⟩
          · simp only [Result.ok.injEq] at h; subst h; simp at hk
        · simp only [Result.ok.injEq] at h; subst h; simp at hk
      · simp only [Result.ok.injEq] at h; subst h; simp at hk
    · rename_i h2
      split at h
      · rename_i h3
        obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
        have e5 := usub_ok hi5; simp only [len_val] at e5
        split at h
        · rename_i g5
          have g5' : 2 < i5.val := g5
          obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
          have e6 := add1_eq_ok hi6
          obtain ⟨x, hx, h⟩ := bind_eq_ok h
          obtain ⟨_, rfl⟩ := index_eq_ok hx
          obtain ⟨c, hc, h⟩ := bind_eq_ok h
          have ec := is_cont_ok hc
          split at h
          · rename_i hc'
            obtain ⟨i8, hi8, h⟩ := bind_eq_ok h
            have e8 : i8.val = i.val + 2 := by have := uadd_ok hi8; simpa using this
            obtain ⟨y, hy, h⟩ := bind_eq_ok h
            obtain ⟨_, rfl⟩ := index_eq_ok hy
            obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
            have ec1 := is_cont_ok hc1
            split at h
            · rename_i hc1'
              obtain ⟨i12, hi12, h⟩ := bind_eq_ok h
              rw [shl_ok' _ _ (by decide) (by decide)] at hi12
              simp only [Result.ok.injEq] at hi12; subst hi12
              obtain ⟨y1, hy1, h⟩ := bind_eq_ok h
              obtain ⟨_, rfl⟩ := index_eq_ok hy1
              obtain ⟨i16, hi16, h⟩ := bind_eq_ok h
              rw [shl_ok' _ _ (by decide) (by decide)] at hi16
              simp only [Result.ok.injEq] at hi16; subst hi16
              obtain ⟨y2, hy2, h⟩ := bind_eq_ok h
              obtain ⟨_, rfl⟩ := index_eq_ok hy2
              have hj2 : i.val + 2 < d.size := by omega
              have hW1 : d[i.val + 1] = toU8 s.val[i6.val] := by
                rw [rbytes_get hs (by omega)]; simp only [e6]
              have hW2 : d[i.val + 2] = toU8 s.val[i8.val] := by
                rw [rbytes_get hs (by omega)]; simp only [e8]
              have fin : verify₃ (toU8 s.val[i.val]) (toU8 s.val[i6.val]) (toU8 s.val[i8.val]) = true →
                  ∃ hv : d.validateUTF8At i.val = true,
                  (3 : Nat) = (d[i.val]'hj).utf8ByteSize (ByteArray.isUTF8FirstByte_of_validateUTF8At hv) := by
                intro hv3
                rw [← hW, ← hW1, ← hW2] at hv3
                obtain ⟨hv, e⟩ := vat_three hj (by rw [hW]; exact mask_of_ne h1)
                  (by rw [hW]; exact mask_of_ne h2) (by rw [hW]; exact mask_of h3) hj2 hv3
                exact ⟨hv, by rw [e]⟩
              have pre : verify₃ (toU8 s.val[i.val]) (toU8 s.val[i6.val]) (toU8 s.val[i8.val]) =
                  decide (0x800 ≤ assemble₃Unchecked (toU8 s.val[i.val]) (toU8 s.val[i6.val])
                      (toU8 s.val[i8.val]) ∧
                    (assemble₃Unchecked (toU8 s.val[i.val]) (toU8 s.val[i6.val]) (toU8 s.val[i8.val]) < 0xd800 ∨
                     0xdfff < assemble₃Unchecked (toU8 s.val[i.val]) (toU8 s.val[i6.val])
                      (toU8 s.val[i8.val]))) := by
                simp only [verify₃, ← ec, ← ec1, hc', hc1', Bool.not_true, Bool.or_self,
                    Bool.false_eq_true, ↓reduceIte]
              split at h
              · rename_i hr
                split at h
                · rename_i hr2
                  simp only [Result.ok.injEq] at h; subst h
                  rw [toU32_le] at hr; rw [toU32_lt] at hr2
                  exact fin (by rw [pre]; exact decide_eq_true ⟨hr, Or.inl hr2⟩)
                · split at h
                  · rename_i hr3
                    simp only [Result.ok.injEq] at h; subst h
                    rw [toU32_le] at hr; rw [toU32_lt] at hr3
                    exact fin (by rw [pre]; exact decide_eq_true ⟨hr, Or.inr hr3⟩)
                  · simp only [Result.ok.injEq] at h; subst h; simp at hk
              · simp only [Result.ok.injEq] at h; subst h; simp at hk
            · simp only [Result.ok.injEq] at h; subst h; simp at hk
          · simp only [Result.ok.injEq] at h; subst h; simp at hk
        · simp only [Result.ok.injEq] at h; subst h; simp at hk
      · rename_i h3
        split at h
        · rename_i h4
          obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
          have e6 := usub_ok hi6; simp only [len_val] at e6
          split at h
          · rename_i g6
            have g6' : 3 < i6.val := g6
            obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
            have e7 := add1_eq_ok hi7
            obtain ⟨x, hx, h⟩ := bind_eq_ok h
            obtain ⟨_, rfl⟩ := index_eq_ok hx
            obtain ⟨c, hc, h⟩ := bind_eq_ok h
            have ec := is_cont_ok hc
            split at h
            · rename_i hc'
              obtain ⟨i9, hi9, h⟩ := bind_eq_ok h
              have e9 : i9.val = i.val + 2 := by have := uadd_ok hi9; simpa using this
              obtain ⟨y, hy, h⟩ := bind_eq_ok h
              obtain ⟨_, rfl⟩ := index_eq_ok hy
              obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
              have ec1 := is_cont_ok hc1
              split at h
              · rename_i hc1'
                obtain ⟨i11, hi11, h⟩ := bind_eq_ok h
                have e11 : i11.val = i.val + 3 := by have := uadd_ok hi11; simpa using this
                obtain ⟨z, hz, h⟩ := bind_eq_ok h
                obtain ⟨_, rfl⟩ := index_eq_ok hz
                obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
                have ec2 := is_cont_ok hc2
                split at h
                · rename_i hc2'
                  obtain ⟨i15, hi15, h⟩ := bind_eq_ok h
                  rw [shl_ok' _ _ (by decide) (by decide)] at hi15
                  simp only [Result.ok.injEq] at hi15; subst hi15
                  obtain ⟨y1, hy1, h⟩ := bind_eq_ok h
                  obtain ⟨_, rfl⟩ := index_eq_ok hy1
                  obtain ⟨i19, hi19, h⟩ := bind_eq_ok h
                  rw [shl_ok' _ _ (by decide) (by decide)] at hi19
                  simp only [Result.ok.injEq] at hi19; subst hi19
                  obtain ⟨y2, hy2, h⟩ := bind_eq_ok h
                  obtain ⟨_, rfl⟩ := index_eq_ok hy2
                  obtain ⟨i24, hi24, h⟩ := bind_eq_ok h
                  rw [shl_ok' _ _ (by decide) (by decide)] at hi24
                  simp only [Result.ok.injEq] at hi24; subst hi24
                  obtain ⟨y3, hy3, h⟩ := bind_eq_ok h
                  obtain ⟨_, rfl⟩ := index_eq_ok hy3
                  split at h
                  · rename_i hr
                    split at h
                    · rename_i hr2
                      simp only [Result.ok.injEq] at h; subst h
                      have hj3 : i.val + 3 < d.size := by omega
                      have hW1 : d[i.val + 1] = toU8 s.val[i7.val] := by
                        rw [rbytes_get hs (by omega)]; simp only [e7]
                      have hW2 : d[i.val + 2] = toU8 s.val[i9.val] := by
                        rw [rbytes_get hs (by omega)]; simp only [e9]
                      have hW3 : d[i.val + 3] = toU8 s.val[i11.val] := by
                        rw [rbytes_get hs (by omega)]; simp only [e11]
                      have hv4' : verify₄ (toU8 s.val[i.val]) (toU8 s.val[i7.val]) (toU8 s.val[i9.val])
                          (toU8 s.val[i11.val]) = true := by
                        simp only [verify₄, ← ec, ← ec1, ← ec2, hc', hc1', hc2', Bool.not_true,
                          Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                        rw [toU32_le] at hr hr2
                        exact decide_eq_true ⟨hr, hr2⟩
                      rw [← hW, ← hW1, ← hW2, ← hW3] at hv4'
                      obtain ⟨hv, e⟩ := vat_four hj (by rw [hW]; exact mask_of_ne h1)
                        (by rw [hW]; exact mask_of_ne h2) (by rw [hW]; exact mask_of_ne h3)
                        (by rw [hW]; exact mask_of h4) hj3 hv4'
                      exact ⟨hv, by rw [e]; rfl⟩
                    · simp only [Result.ok.injEq] at h; subst h; simp at hk
                  · simp only [Result.ok.injEq] at h; subst h; simp at hk
                · simp only [Result.ok.injEq] at h; subst h; simp at hk
              · simp only [Result.ok.injEq] at h; subst h; simp at hk
            · simp only [Result.ok.injEq] at h; subst h; simp at hk
          · simp only [Result.ok.injEq] at h; subst h; simp at hk
        · simp only [Result.ok.injEq] at h; subst h; simp at hk

theorem vat_le {d : ByteArray} {j : Nat} (hv : d.validateUTF8At j = true) :
    j + (d[j]'(ByteArray.lt_size_of_validateUTF8At hv)).utf8ByteSize
      (ByteArray.isUTF8FirstByte_of_validateUTF8At hv) ≤ d.size := by
  have h' := hv
  rw [ByteArray.validateUTF8At_eq_isSome_utf8DecodeChar?] at h'
  rw [← ByteArray.utf8Size_utf8DecodeChar (h := h')]
  exact ByteArray.add_utf8Size_utf8DecodeChar_le_size

theorem validate_utf8_loop_ok {s : alloc.vec.Vec Std.U8} {d : ByteArray} (hs : RBytes s d) :
    ∀ (n : Nat) (i : Usize), d.size - i.val < n → cedarc_kernel.read.validate_utf8_loop s i = ok true →
      ∀ (hi : i.val ≤ d.size), ByteArray.validateUTF8.go d i.val hi = true := by
  have hsz := rbytes_size hs
  intro n
  induction n with
  | zero => intro i hn; omega
  | succ m ih =>
    intro i hn h hi
    rw [cedarc_kernel.read.validate_utf8_loop.eq_1] at h
    split at h
    · obtain ⟨k, hk, h⟩ := bind_eq_ok h
      split at h
      · simp at h
      · rename_i hk0
        have hk0' : k.val ≠ 0 := fun e => hk0 (UScalar.eq_of_val_eq (by simpa using e))
        obtain ⟨hj, hv, ek⟩ := utf8_at_ok hs hk hk0'
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        have e2 := uadd_ok hi2
        have hle := vat_le hv
        rw [go_step_eq hj hv ek (by rw [ek]; exact hle) hi]
        have hi2' : i2.val ≤ d.size := by rw [e2, ek]; exact hle
        have := ih i2 (by omega) h hi2'
        simp only [e2] at this
        exact this
    · rename_i hlt; have : ¬ i.val < s.val.length := hlt; exact go_end (by omega) hi

theorem validate_utf8_ok {s : alloc.vec.Vec Std.U8} {d : ByteArray} (hs : RBytes s d)
    (h : cedarc_kernel.read.validate_utf8 s = ok true) : d.validateUTF8 = true :=
  validate_utf8_loop_ok hs (d.size + 1) 0#usize (by omega) h (by simp)

/-! ### Strings, items, lists -/

theorem read_str_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.read.str b) (str b') RStr := by
  intro p x q h
  unfold cedarc_kernel.read.str at h
  wok h a ha
  obtain ⟨n, q1⟩ := a
  obtain ⟨y1, hy1, rfl⟩ := read_u32_rel hb p n q1 ha
  obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
  rcases r1 with ⟨v, q2⟩ | e
  · dsimp only at h
    obtain ⟨c, hc, h⟩ := bind_eq_ok h
    split at h
    · rename_i hc'
      subst hc'
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨y2, hy2, hr⟩ := read_bytes_rel hb n q1 _ _ hr1
      have hval := validate_utf8_ok hr hc
      have hval' : y2.IsValidUTF8 := ByteArray.validateUTF8_eq_true_iff.mp hval
      refine ⟨String.fromUTF8 y2 hval', ?_, ?_⟩
      · simp only [str]
        rw [run_bind_ok hy1, run_bind_ok (run_get _), run_bind_ok hy2]
        simp only [String.fromUTF8?, hval', ↓reduceDIte]
        rfl
      · show List.map toU8 _ = _
        rw [hr]
        simp
    · simp at h
  · simp at h

theorem read_items_loop_rel {T β : Type} {F : Type} (RdInst : cedarc_kernel.read.Rd F T) (f : F)
    (b : alloc.vec.Vec Std.U8) (Fl : R β) (Rl : T → β → Prop)
    (hf : RdOk (RdInst.rd f b) Fl Rl) (n : Usize) :
    ∀ (k : Nat) (out : alloc.vec.Vec T) (q0 i : Usize) v q, n.val - i.val = k →
      cedarc_kernel.read.items_loop RdInst f b n out q0 i = ok (.Ok (v, q)) →
      ∃ ys zs, (items Fl k).run q0.val = .ok (zs, q.val) ∧ v.val = out.val ++ ys ∧
        List.Forall₂ Rl ys zs := by
  intro k
  induction k with
  | zero =>
    intro out q0 i v q hk h
    rw [cedarc_kernel.read.items_loop.eq_1] at h
    split at h
    · rename_i hlt; have : i.val < n.val := hlt; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], [], rfl, by simp, .nil⟩
  | succ k ih =>
    intro out q0 i v q hk h
    rw [cedarc_kernel.read.items_loop.eq_1] at h
    split at h
    · wok h a ha
      obtain ⟨x, r1⟩ := a
      obtain ⟨out1, ho, h⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have e1 := add1_eq_ok hi1
      obtain ⟨y, hy, hxy⟩ := hf q0 x r1 ha
      obtain ⟨ys, zs, hz, hv, hf2⟩ := ih out1 r1 i1 v q (by omega) h
      refine ⟨x :: ys, y :: zs, ?_, ?_, .cons hxy hf2⟩
      · simp only [items]
        rw [run_bind_ok hy, run_bind_ok hz]
        rfl
      · rw [hv, push_eq_ok ho]; simp
    · rename_i hlt; have : ¬ i.val < n.val := hlt; omega

theorem read_items_rel {T β : Type} {F : Type} (RdInst : cedarc_kernel.read.Rd F T) (f : F)
    (b : alloc.vec.Vec Std.U8) (Fl : R β) (Rl : T → β → Prop)
    (hf : RdOk (RdInst.rd f b) Fl Rl) (n : Usize) :
    RdOk (cedarc_kernel.read.items RdInst f b n) (items Fl n.val) (fun v l => List.Forall₂ Rl v.val l) := by
  intro p v q h
  obtain ⟨ys, zs, hz, hv, hf2⟩ := read_items_loop_rel RdInst f b Fl Rl hf n n.val _ p 0#usize v q
    (by simp) h
  exact ⟨zs, hz, by simpa using hv ▸ hf2⟩

theorem read_list_rel {T β : Type} {F : Type} (RdInst : cedarc_kernel.read.Rd F T) (f : F)
    {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') (Fl : R β) (Rl : T → β → Prop)
    (hf : RdOk (RdInst.rd f b) Fl Rl) :
    RdOk (cedarc_kernel.read.list RdInst b f) (list b' Fl) (fun v l => List.Forall₂ Rl v.val l) := by
  intro p v q h
  unfold cedarc_kernel.read.list at h
  wok h a ha
  obtain ⟨n, q1⟩ := a
  obtain ⟨y1, hy1, rfl⟩ := read_u32_rel hb p n q1 ha
  obtain ⟨zs, hz, hf2⟩ := read_items_rel RdInst f b Fl Rl hf n q1 v q h
  refine ⟨zs, ?_, hf2⟩
  simp only [list]
  rw [run_bind_ok hy1, hz]

theorem read_at_end_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.read.at_end b) (atEnd b') (fun _ _ => True) := by
  intro p x q h
  unfold cedarc_kernel.read.at_end at h
  dsimp only at h
  split at h
  · rename_i hp
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have : p.val = b'.size := by rw [rbytes_size hb]; have := congrArg UScalar.val hp; simpa using this
    exact ⟨(), by simp only [StateT.run, atEnd, this, ↓reduceIte], trivial⟩
  · split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
    · simp at h

theorem rd_u32_inst_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.read.RdU32.Insts.Cedarc_kernelReadRdUsize.rd () b) (u32 b')
      (fun x y => x.val = y) :=
  read_u32_rel hb

theorem rd_str_inst_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.read.RdStr.Insts.Cedarc_kernelReadRdVecU8.rd () b) (str b') RStr :=
  read_str_rel hb

end KernelProofs
