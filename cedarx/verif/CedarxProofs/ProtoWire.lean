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
import CedarxProofs.Utf8
import CedarxProto.Thm.Wire

/-!
# The wire-format readers of the protobuf loader

The readers of `kernel/src/proto.rs` against the `Protobuf` parsers that
`Cedarx.Proto.entities` (`spec/CedarxProto/Entities.lean`) uses: when a reader returns
`Ok`, the parser, run on the same bytes (`sBytes` of the input slice) from the same position,
returns the same value at the same position (`Cedarx.Proto.Thm.Runs`). So far: the varint
(`varint_spec`, `Proto.parse_uint64`), the tag (`tag_spec`, `Proto.Tag.parse`, for the wire
types the loader accepts), the length of a length-delimited field (`len_spec`, `sub_spec`,
`Proto.Len.parseSize`) and the skipping of a field (`skip_spec`, `Proto.WireType.skip`).
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open _root_.Proto
open Cedarx.Proto.Thm

namespace CedarxProofs.ProtoWire

open private parse_uint64_helper from Protobuf.Varint

/-- One byte of a varint, as the Rust loop adds it and as `parse_uint64_helper` does. -/
theorem varint_byte {n n1 i3 i5 : Std.U64} {c : Std.U8} {k : Std.U32} (hk : k.val < 10)
    (h3 : i3.bv = (c.bv &&& 127#8).zeroExtend 64) (h5 : i5.bv = i3.bv <<< (7 * k.val))
    (h1 : n1.bv = n.bv ||| i5.bv) :
    toU64 n1 = toU64 n ||| (clear_msb8 (toU8 c)).toUInt64 <<< (7 * (k.val : Nat).toUInt64) := by
  apply UInt64.toBitVec_inj.mp
  simp only [toU64, toU8, clear_msb8, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt64, UInt8.toBitVec_and]
  have hs : ((7 * (k.val : Nat).toUInt64).toBitVec % 64).toNat = 7 * k.val := by
    rw [BitVec.toNat_umod]
    simp only [UInt64.toBitVec_mul, BitVec.toNat_mul, Nat.toUInt64, UInt64.toBitVec_ofNat,
      BitVec.toNat_ofNat, UInt64.ofNat]
    have : (BitVec.toNat (64 : BitVec 64)) = 64 := rfl
    simp only [this, Nat.reducePow]
    have h1 : k.val % 18446744073709551616 = k.val := Nat.mod_eq_of_lt (by omega)
    have h2 : 7 % 18446744073709551616 * k.val % 18446744073709551616 % 64 = 7 * k.val := by
      rw [show (7 : Nat) % 18446744073709551616 = 7 from rfl,
        Nat.mod_eq_of_lt (show 7 * k.val < 18446744073709551616 by omega),
        Nat.mod_eq_of_lt (show 7 * k.val < 64 by omega)]
    rw [h1, h2]
  rw [BitVec.shiftLeft_eq', hs, h1, h5, h3]
  rfl

/-- The high bit of a byte, as the Rust tests it (`c & 0x80 == 0`) and as `msb_set8` does. -/
theorem msb_set8_toU8 {c i6 : Std.U8} (h : i6.bv = c.bv &&& 128#8) :
    msb_set8 (toU8 c) = !decide (i6 = 0#u8) := by
  have e : (i6 = 0#u8) ↔ i6.bv = 0#8 := UScalar.eq_equiv_bv_eq i6 0#u8
  simp only [msb_set8, toU8]
  rw [h] at e
  by_cases hz : i6 = 0#u8
  · simp only [hz, decide_true, Bool.not_true, bne_eq_false_iff_eq]
    exact UInt8.toBitVec_inj.mp (e.mp hz)
  · simp only [hz, decide_false, Bool.not_false, bne_iff_ne, ne_eq]
    intro h'; exact hz (e.mpr (congrArg UInt8.toBitVec h'))

theorem varint_loop_spec (b : Slice Std.U8) (p e : Std.Usize) (he : e.val ≤ b.length)
    (k : Std.U32) (n : Std.U64) (i : Std.Usize) (hk : k.val ≤ 10) :
    proto.varint_loop b p e n k i ⦃ r => ∀ m q, r = .Ok (m, q) →
      i.val < q.val ∧ q.val ≤ e.val ∧
      Runs (parse_uint64_helper k.val (toU64 n)) (sBytes b) i.val q.val (toU64 m) ⦄ := by
  unfold proto.varint_loop
  step*
  all_goals
    have hi : i.val < (sBytes b).size := by rw [sBytes_size]; scalar_tac
    have hd : (sBytes b)[i.val]'hi = toU8 c := by
      rw [sBytes_getElem b i.val (by scalar_tac), c_post]
    have hn1 := varint_byte (n := n) (n1 := n1) (i3 := i3) (i5 := i5) (c := c) (k := k)
      (by scalar_tac)
      (by rw [i3_post]; show i2.bv.zeroExtend 64 = _; simp only [i2_post1]; rfl)
      (by simpa [i4_post] using i5_post1) n1_post1
    have hm := msb_set8_toU8 i6_post1
  · intro m q hmq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj hmq)
    refine ⟨by scalar_tac, by scalar_tac, ?_⟩
    rw [i1_post, hn1, ← hd]
    exact runs_uint64_last (by scalar_tac) hi (by rw [hd, hm]; simp [*])
  · obtain ⟨h1, h2, h3⟩ := r_post m q r_post1
    refine ⟨by scalar_tac, h2, ?_⟩
    refine runs_uint64_cont (by scalar_tac) hi (by rw [hd, hm]; simp [*]) ?_
    rw [hd, ← hn1, ← i1_post, show k.val + 1 = k1.val by scalar_tac]
    exact h3
termination_by 10 - k.val
decreasing_by all_goals scalar_tac

/-- `varint` reads what `Proto.parse_uint64` reads. -/
@[step]
theorem varint_spec (b : Slice Std.U8) (p e : Std.Usize) (he : e.val ≤ b.length) :
    proto.varint b p e ⦃ r => ∀ m q, r = .Ok (m, q) →
      p.val < q.val ∧ q.val ≤ e.val ∧ Runs parse_uint64 (sBytes b) p.val q.val (toU64 m) ⦄ := by
  unfold proto.varint
  have h := varint_loop_spec b p e he 0#u32 0#u64 p (by simp)
  have h0 : toU64 0#u64 = 0 := rfl
  rw [h0] at h
  exact h

theorem toU32_cast (v : Std.U64) : (toU64 v).toUInt32 = toU32 (UScalar.cast .U32 v) := by
  apply UInt32.toBitVec_inj.mp
  simp only [toU64, toU32, UScalar.cast, UInt64.toBitVec_toUInt32]
  rfl

theorem toU32_cast_val (v : Std.U64) : (UScalar.cast .U32 v).val = (toU64 v).toUInt32.toNat := by
  rw [UScalar.cast_val_eq]
  simp only [toU64, UInt64.toNat_toUInt32]
  rfl

/-- The tag the Rust computes from the varint `v`: field number `w >>> 3` and wire type
    `w & 7`, of `w` the low 32 bits of `v`. -/
theorem tag_parts {v : Std.U64} {w i i1 : Std.U32} {wt : Std.U8}
    (hw : w = UScalar.cast .U32 v) (hi : i.val = (w &&& 7#u32).val)
    (hwt : wt = UScalar.cast .U8 i) (h1 : i1.val = w.val >>> 3) :
    wt.val = ((toU64 v).toUInt32 &&& 7).toNat ∧ i1.val = ((toU64 v).toUInt32 >>> 3).toNat := by
  have hwv : w.val = (toU64 v).toUInt32.toNat := by rw [hw, toU32_cast_val]
  have hiv : i.val = w.val % 8 := by
    rw [hi, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 3
  have h7 : ((toU64 v).toUInt32 &&& 7).toNat = (toU64 v).toUInt32.toNat % 8 := by
    rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 3
  constructor
  · rw [hwt, UScalar.cast_val_eq, hiv, hwv, h7]
    simp only [UScalarTy.numBits, UInt64.toNat_toUInt32]
    omega
  · rw [h1, hwv, UInt32.toNat_shiftRight]
    simp [Nat.shiftRight_eq_div_pow]

theorem tag_runs {b : Slice Std.U8} {p q : Nat} {v : Std.U64} {wt : Std.U8} {f : Std.U32}
    (h3 : Runs parse_uint64 (sBytes b) p q (toU64 v))
    (hwtv : wt.val = ((toU64 v).toUInt32 &&& 7).toNat)
    (hfv : f.val = ((toU64 v).toUInt32 >>> 3).toNat)
    (hc : wt.val = 0 ∨ wt.val = 1 ∨ wt.val = 2 ∨ wt.val = 5) :
    Runs Tag.parse (sBytes b) p q ⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ := by
  have e : UInt32.ofNat wt.val = (toU64 v).toUInt32 &&& 7 := by rw [hwtv, UInt32.ofNat_toNat]
  rw [hfv, e]
  apply runs_tag h3
  rcases hc with h | h | h | h <;> rw [h] at hwtv
  · left; exact UInt32.toNat_inj.mp hwtv.symm
  · right; left; exact UInt32.toNat_inj.mp hwtv.symm
  · right; right; left; exact UInt32.toNat_inj.mp hwtv.symm
  · right; right; right; exact UInt32.toNat_inj.mp hwtv.symm

theorem eq_val' {x y : Std.U32} (h : ¬(x != y) = true) : x.val = y.val := by
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h; rw [h]

theorem eq_val {x y : Std.U8} (h : ¬(x != y) = true) : x.val = y.val := by
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h; rw [h]

/-- `tag` reads what `Proto.Tag.parse` reads, for the wire types 0, 1, 2 and 5. -/
theorem tag_spec (b : Slice Std.U8) (p e : Std.Usize) (he : e.val ≤ b.length) :
    proto.tag b p e ⦃ r => ∀ f wt q, r = .Ok (f, wt, q) →
      p.val < q.val ∧ q.val ≤ e.val ∧ (wt.val = 0 ∨ wt.val = 1 ∨ wt.val = 2 ∨ wt.val = 5) ∧
      Runs Tag.parse (sBytes b) p.val q.val ⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ ⦄ := by
  unfold proto.tag
  apply WP.spec_bind (varint_spec b p e he)
  rintro (⟨v, q⟩ | err) hv
  · qsimp
    obtain ⟨h1, h2, h3⟩ := hv v q rfl
    step*
    all_goals
      rintro f wt' q' heq
      obtain ⟨rfl, rfl, rfl⟩ : i1 = f ∧ wt = wt' ∧ q = q' := by
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq; exact heq
      obtain ⟨hwtv, hfv⟩ := tag_parts w_post i_post wt_post i1_post
      have hc : wt.val = 0 ∨ wt.val = 1 ∨ wt.val = 2 ∨ wt.val = 5 := by
        simp only [proto.VARINT, proto.I64, proto.LEN, proto.I32] at *
        first
          | (have := eq_val ‹¬(wt != 0#u8) = true›; simp at this; omega)
          | (have := eq_val ‹¬(wt != 1#u8) = true›; simp at this; omega)
          | (have := eq_val ‹¬(wt != 2#u8) = true›; simp at this; omega)
          | (have := eq_val ‹¬(wt != 5#u8) = true›; simp at this; omega)
      exact ⟨h1, h2, hc, tag_runs h3 hwtv hfv hc⟩
  · qsimp; simp

/-- `len` reads what `Proto.Len.parseSize` reads, below `2^31`; the payload is `o..q`, in
    the message `..e`. -/
@[step]
theorem len_spec (b : Slice Std.U8) (p e : Std.Usize) (he : e.val ≤ b.length) :
    proto.len b p e ⦃ r => ∀ o q, r = .Ok (o, q) →
      p.val < o.val ∧ o.val ≤ q.val ∧ q.val ≤ e.val ∧
      Runs Len.parseSize (sBytes b) p.val o.val (q.val - o.val) ⦄ := by
  unfold proto.len
  apply WP.spec_bind (varint_spec b p e he)
  rintro (⟨v, o⟩ | err) hv
  · qsimp
    obtain ⟨h1, h2, h3⟩ := hv v o rfl
    step*
    rintro o' q' heq
    obtain ⟨rfl, rfl⟩ : o = o' ∧ i1 = q' := by
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq; exact heq
    have hwv : w.val = (toU64 v).toUInt32.toNat := by rw [w_post, toU32_cast_val]
    have hnv : n.val = w.val := by
      rw [n_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
      apply Nat.mod_eq_of_lt
      have hw := w.hBounds
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> scalar_tac
    refine ⟨h1, by scalar_tac, by scalar_tac, ?_⟩
    rw [show i1.val - o.val = (toU64 v).toUInt32.toNat by scalar_tac]
    exact runs_len h3 (by scalar_tac)
  · qsimp; simp

/-- `sub` is `len` for the wire type `LEN`. -/
@[step]
theorem sub_spec (b : Slice Std.U8) (p e : Std.Usize) (wt : Std.U8) (he : e.val ≤ b.length) :
    proto.sub b p e wt ⦃ r => ∀ o q, r = .Ok (o, q) →
      wt.val = 2 ∧ p.val < o.val ∧ o.val ≤ q.val ∧ q.val ≤ e.val ∧
      Runs Len.parseSize (sBytes b) p.val o.val (q.val - o.val) ⦄ := by
  unfold proto.sub
  split
  · simp
  · rename_i h
    have hw : wt.val = 2 := by have := eq_val h; simpa [proto.LEN] using this
    apply WP.spec_mono (len_spec b p e he)
    intro r hr o q hoq
    exact ⟨hw, hr o q hoq⟩

/-- `skip` skips what `Proto.WireType.skip` skips, for the wire types 0, 1, 2 and 5. -/
@[step]
theorem skip_spec (b : Slice Std.U8) (p e : Std.Usize) (wt : Std.U8) (he : e.val ≤ b.length)
    (hpe : p.val ≤ e.val) :
    proto.skip b p e wt ⦃ r => ∀ q, r = .Ok q →
      p.val ≤ q.val ∧ q.val ≤ e.val ∧
      Runs (WireType.skip (wireOf (UInt32.ofNat wt.val))) (sBytes b) p.val q.val () ⦄ := by
  unfold proto.skip
  split
  · rename_i h
    have hw : wt.val = 0 := by rw [h]; simp [proto.VARINT]
    apply WP.spec_bind (varint_spec b p e he)
    rintro (⟨v, q⟩ | err) hv
    · qsimp
      obtain ⟨h1, h2, h3⟩ := hv v q rfl
      show (ok (core.result.Result.Ok q) : Result _) ⦃ _ ⦄
      rw [WP.spec_ok]
      intro q' hq
      simp only [core.result.Result.Ok.injEq] at hq; subst hq
      refine ⟨by omega, h2, ?_⟩
      rw [hw]; exact runs_skip_varint h3
    · qsimp; simp
  · split
    · rename_i _ h
      have hw : wt.val = 1 := by rw [h]; simp [proto.I64]
      step*
      intro q hq; cases hq
      refine ⟨by scalar_tac, by scalar_tac, ?_⟩
      rw [hw, i1_post]; exact runs_skip_i64
    · split
      · rename_i _ _ h
        have hw : wt.val = 5 := by rw [h]; simp [proto.I32]
        step*
        intro q hq; cases hq
        refine ⟨by scalar_tac, by scalar_tac, ?_⟩
        rw [hw, i1_post]; exact runs_skip_i32
      · split
        · rename_i _ _ _ h
          have hw : wt.val = 2 := by rw [h]; simp [proto.LEN]
          apply WP.spec_bind (len_spec b p e he)
          rintro (⟨o, q⟩ | err) hv
          · qsimp
            obtain ⟨h1, h2, h3, h4⟩ := hv o q rfl
            show (ok (core.result.Result.Ok q) : Result _) ⦃ _ ⦄
            rw [WP.spec_ok]
            intro q' hq
            simp only [core.result.Result.Ok.injEq] at hq; subst hq
            refine ⟨by omega, h3, ?_⟩
            rw [hw, show q.val = o.val + (q.val - o.val) by omega]
            exact runs_skip_len h4
          · qsimp; simp
        · simp

/-! ### Partial correctness

From here on the specifications say what a reader returns when it returns `ok` (`bind_eq_ok`
splits a `do` block); the loader's theorem assumes that it returned `Ok`. -/

/-- The bytes `b[o..q]`. -/
def bs (b : Slice Std.U8) (o q : Nat) : List UInt8 := (b.val.slice o q).map toU8

/-- Close a goal whose hypothesis `h` says that a `?` that failed returned `Ok`. -/
macro "err_close " h:ident : tactic => `(tactic| simp [core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at $h:ident)

end CedarxProofs.ProtoWire
