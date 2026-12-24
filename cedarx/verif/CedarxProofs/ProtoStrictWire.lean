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

import CedarxProofs.ProtoStrict

/-!
# The wire-format readers return `Ok` where the strict decoder does

For `varint`, `tag`, `len`, `sub`, `string` and `skip` of `kernel/src/proto.rs`: when the function
of `ProtoStrict.lean` returns `some`, the Rust function returns `ok (.Ok _)` with the same
value and position.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Proto.Thm
open _root_.Proto

namespace CedarxProofs.ProtoStrict

open CedarxProofs.ProtoWire CedarxProofs.Utf8 CedarxProofs.ProtoUtf8

theorem varint_loop_complete (b : Slice Std.U8) (p e : Std.Usize) (he : e.val ≤ b.length)
    (k : Std.U32) (n : Std.U64) (i : Std.Usize) (hk : k.val ≤ 10) :
    proto.varint_loop b p e n k i ⦃ r => ∀ m q, varintGo (sBytes b) e.val k.val (toU64 n) i.val =
      some (m, q) → ∃ n' q', r = .Ok (n', q') ∧ toU64 n' = m ∧ q'.val = q ⦄ := by
  unfold proto.varint_loop
  rw [varintGo]
  by_cases hk10 : k.val < 10
  · have hk' : k < 10#u32 := by scalar_tac
    simp only [hk10, hk', ↓reduceIte]
    by_cases hie : i.val < e.val
    · have hie' : ¬ i >= e := by scalar_tac
      simp only [hie', ↓reduceIte, show ¬ e.val ≤ i.val by omega]
      step*
      all_goals
        have hi : i.val < b.length := by scalar_tac
        have hd : rd (sBytes b) i.val = toU8 c := by rw [rd_sBytes b i.val hi, c_post]
        have hn1 := varint_byte (n := n) (n1 := n1) (i3 := i3) (i5 := i5) (c := c) (k := k)
          (by scalar_tac)
          (by rw [i3_post]; show i2.bv.zeroExtend 64 = _; simp only [i2_post1]; rfl)
          (by simpa [i4_post] using i5_post1) n1_post1
        have hm := msb_set8_toU8 i6_post1
      · intro m q h
        have hf : msb_set8 (toU8 c) = false := by rw [hm]; simp [*]
        rw [hd, hf, ← hn1] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨n1, i1, rfl, h.1, by rw [i1_post, h.2]⟩
      · have hf : msb_set8 (toU8 c) = true := by rw [hm]; simp [*]
        rw [hd, hf, ← hn1] at r_post1
        simp only [↓reduceIte] at r_post1
        exact r_post m q (by rw [show k1.val = k.val + 1 by scalar_tac, i1_post]; exact r_post1)
    · have hie' : i >= e := by scalar_tac
      simp only [hie', ↓reduceIte, show e.val ≤ i.val by omega]
      simp
  · have hk' : ¬ k < 10#u32 := by scalar_tac
    simp only [hk10, hk', ↓reduceIte]
    simp
termination_by 10 - k.val
decreasing_by scalar_tac

@[step]
theorem varint_complete (b : Slice Std.U8) (p e : Std.Usize) (he : e.val ≤ b.length) :
    proto.varint b p e ⦃ r => ∀ m q, varint (sBytes b) p.val e.val = some (m, q) →
      ∃ n' q', r = .Ok (n', q') ∧ toU64 n' = m ∧ q'.val = q ⦄ := by
  unfold proto.varint
  exact varint_loop_complete b p e he 0#u32 0#u64 p (by simp)

theorem tag_some {d : ByteArray} {p e f wt q : Nat} (h : tag d p e = some (f, wt, q)) :
    ∃ v, varint d p e = some (v, q) ∧ wt = ((lo32 v) &&& 7).toNat ∧
      (wt = 0 ∨ wt = 1 ∨ wt = 2 ∨ wt = 5) ∧ f = (lo32 v >>> 3).toNat := by
  unfold tag at h
  split at h
  · simp at h
  · rename_i v q' hv
    simp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨v, hv, rfl, by assumption, rfl⟩
    · simp at h

theorem wt_of_parts {v : Std.U64} {w i : Std.U32} {wt : Std.U8}
    (hw : w = UScalar.cast .U32 v) (hi : i.val = (w &&& 7#u32).val)
    (hwt : wt = UScalar.cast .U8 i) : wt.val = ((toU64 v).toUInt32 &&& 7).toNat := by
  have hwv : w.val = (toU64 v).toUInt32.toNat := by rw [hw, toU32_cast_val]
  have hiv : i.val = w.val % 8 := by
    rw [hi, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 3
  have h7 : ((toU64 v).toUInt32 &&& 7).toNat = (toU64 v).toUInt32.toNat % 8 := by
    rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 3
  rw [hwt, UScalar.cast_val_eq, hiv, hwv, h7]
  simp only [UScalarTy.numBits, UInt64.toNat_toUInt32]
  omega

theorem tag_complete (b : Slice Std.U8) (p e : Std.Usize) (he : e.val ≤ b.length) :
    proto.tag b p e ⦃ r => ∀ f wt q, tag (sBytes b) p.val e.val = some (f, wt, q) →
      ∃ f' wt' q', r = .Ok (f', wt', q') ∧ f'.val = f ∧ wt'.val = wt ∧ q'.val = q ⦄ := by
  unfold proto.tag
  apply WP.spec_bind (varint_complete b p e he)
  rintro (⟨v, q⟩ | err) hv
  · qsimp
    step*
    all_goals
      intro f wt' q' h
      obtain ⟨m, hm, hwt, hc, hf⟩ := tag_some h
      obtain ⟨n', q'', heq, h1, h2⟩ := hv m q' hm
      obtain ⟨rfl, rfl⟩ : v = n' ∧ q = q'' := by
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq; exact heq
      have hwv := wt_of_parts w_post i_post wt_post
      rw [h1] at hwv
    · exfalso
      simp only [proto.VARINT, proto.I64, proto.LEN, proto.I32, bne_iff_ne, ne_eq,
             UScalar.eq_equiv, lo32] at *
      have e0 : (0#u8).val = 0 := rfl
      have e1 : (1#u8).val = 1 := rfl
      have e2 : (2#u8).val = 2 := rfl
      have e5 : (5#u8).val = 5 := rfl
      omega
    all_goals
      obtain ⟨hwtv, hfv⟩ := tag_parts w_post i_post wt_post i1_post
      refine ⟨i1, wt, q, rfl, ?_, ?_, h2⟩
      · rw [hf, ← h1]; exact hfv
      · rw [hwt, ← h1]; exact hwtv
  · qsimp
    simp only [Std.bind_tc_ok]
    rw [WP.spec_ok]
    intro f wt' q' h
    obtain ⟨m, hm, -⟩ := tag_some h
    obtain ⟨n', q'', heq, -⟩ := hv m q' hm
    cases heq

theorem tag_ok (b : Slice Std.U8) (p e : Std.Usize) (he : e.val ≤ b.length) {f wt q : Nat}
    (h : tag (sBytes b) p.val e.val = some (f, wt, q)) :
    proto.tag b p e ⦃ r => ∃ f' wt' q', r = .Ok (f', wt', q') ∧ f'.val = f ∧ wt'.val = wt ∧
      q'.val = q ⦄ :=
  WP.spec_mono (tag_complete b p e he) (fun _ hr => hr f wt q h)

theorem len_some {d : ByteArray} {p e o q : Nat} (h : len d p e = some (o, q)) :
    ∃ v, varint d p e = some (v, o) ∧ (lo32 v).toNat < 0x80000000 ∧ (lo32 v).toNat ≤ e - o ∧
      q = o + (lo32 v).toNat := by
  unfold len at h
  rcases hv : varint d p e with _ | ⟨v, o'⟩
  · simp [hv] at h
  · simp only [hv] at h
    by_cases h1 : 0x80000000 ≤ (lo32 v).toNat
    · simp [h1] at h
    · by_cases h2 : e - o' < (lo32 v).toNat
      · simp [h1, h2] at h
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨v, rfl, by omega, by omega, rfl⟩

theorem len_bound {d : ByteArray} {p e o q : Nat} (h : len d p e = some (o, q)) :
    p < o ∧ o ≤ q ∧ q ≤ e := by
  obtain ⟨v, hv, -, hle, hq⟩ := len_some h
  have := varint_bound hv
  omega

theorem len_complete (b : Slice Std.U8) (p e : Std.Usize) (he : e.val ≤ b.length) {o q : Nat}
    (h : len (sBytes b) p.val e.val = some (o, q)) :
    proto.len b p e ⦃ r => ∃ o' q', r = .Ok (o', q') ∧ o'.val = o ∧ q'.val = q ⦄ := by
  obtain ⟨m, hm, hlt, hle, hq⟩ := len_some h
  have hob := varint_bound hm
  unfold proto.len
  apply WP.spec_bind (varint_complete b p e he)
  rintro (⟨v, o1⟩ | err) hv
  · obtain ⟨n', q'', heq, h1, h2⟩ := hv m o hm
    obtain ⟨rfl, rfl⟩ : v = n' ∧ o1 = q'' := by
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq; exact heq
    qsimp
    simp only [lo32] at hlt hle hq
    step*
    all_goals
      have hwv : w.val = (toU64 v).toUInt32.toNat := by rw [w_post, toU32_cast_val]
      rw [h1] at hwv
    · exfalso; scalar_tac
    · exfalso; scalar_tac
    · have hnv : n.val = w.val := by
        rw [n_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
        apply Nat.mod_eq_of_lt
        have hw := w.hBounds
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> scalar_tac
      exact ⟨o1, i1, rfl, h2, by rw [i1_post, hnv, hwv, h2, hq]⟩
  · obtain ⟨n', q'', heq, -⟩ := hv m o hm
    cases heq

theorem varint_ok (b : Slice Std.U8) (p e : Std.Usize) (he : e.val ≤ b.length) {m : UInt64} {q : Nat}
    (h : varint (sBytes b) p.val e.val = some (m, q)) :
    proto.varint b p e ⦃ r => ∃ n' q', r = .Ok (n', q') ∧ toU64 n' = m ∧ q'.val = q ⦄ :=
  WP.spec_mono (varint_complete b p e he) (fun _ hr => hr m q h)

theorem sub_some {d : ByteArray} {p e wt o q : Nat} (h : sub d p e wt = some (o, q)) :
    wt = 2 ∧ len d p e = some (o, q) := by
  unfold sub at h
  by_cases hw : wt = 2
  · simp [hw] at h; exact ⟨hw, by simpa [hw] using h⟩
  · simp [hw] at h

theorem sub_complete (b : Slice Std.U8) (p e : Std.Usize) (wt : Std.U8) (he : e.val ≤ b.length)
    {o q : Nat} (h : sub (sBytes b) p.val e.val wt.val = some (o, q)) :
    proto.sub b p e wt ⦃ r => ∃ o' q', r = .Ok (o', q') ∧ o'.val = o ∧ q'.val = q ⦄ := by
  obtain ⟨hw, hl⟩ := sub_some h
  unfold proto.sub
  have : ¬ (wt != proto.LEN) = true := by
    simp only [proto.LEN, bne_iff_ne, ne_eq, UScalar.eq_equiv, Decidable.not_not]
    have e2 : (2#u8).val = 2 := rfl
    omega
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  exact len_complete b p e he hl

theorem string_some {d : ByteArray} {p e wt o q : Nat} (h : string d p e wt = some (o, q)) :
    sub d p e wt = some (o, q) ∧ (d.extract o q).validateUTF8 = true := by
  unfold string at h
  rcases hs : sub d p e wt with _ | ⟨o1, q1⟩
  · simp [hs] at h
  · simp only [hs] at h
    by_cases hv : (d.extract o1 q1).validateUTF8 = true
    · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hv⟩
    · simp [hv] at h

theorem string_complete (b : Slice Std.U8) (p e : Std.Usize) (wt : Std.U8) (he : e.val ≤ b.length)
    {o q : Nat} (h : string (sBytes b) p.val e.val wt.val = some (o, q)) :
    proto.string b p e wt ⦃ r => ∃ o' q', r = .Ok (o', q') ∧ o'.val = o ∧ q'.val = q ⦄ := by
  obtain ⟨hs, hu⟩ := string_some h
  unfold proto.string
  apply WP.spec_bind (sub_complete b p e wt he hs)
  rintro (⟨o1, q1⟩ | err) hv
  · obtain ⟨o', q', heq, h1, h2⟩ := hv
    obtain ⟨rfl, rfl⟩ : o1 = o' ∧ q1 = q' := by
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq; exact heq
    qsimp
    have hb := len_bound (sub_some hs).2
    have hu' := utf8_ok_eq b q1 o1 (by omega) (by omega)
    step*
    exfalso
    rename_i hn
    apply hn
    rw [b1_post, ex, h1, h2]
    exact hu
  · exfalso
    obtain ⟨_, _, heq, -⟩ := hv
    cases heq

theorem skip_complete (b : Slice Std.U8) (p e : Std.Usize) (wt : Std.U8) (he : e.val ≤ b.length)
    (hpe : p.val ≤ e.val) {q : Nat} (h : skip (sBytes b) p.val e.val wt.val = some q) :
    proto.skip b p e wt ⦃ r => ∃ q', r = .Ok q' ∧ q'.val = q ⦄ := by
  have e0 : (0#u8).val = 0 := rfl
  have e1 : (1#u8).val = 1 := rfl
  have e2 : (2#u8).val = 2 := rfl
  have e5 : (5#u8).val = 5 := rfl
  unfold proto.skip
  unfold skip at h
  by_cases h0 : wt.val = 0
  · have : wt = proto.VARINT := by apply UScalar.eq_of_val_eq; simp [proto.VARINT, e0, h0]
    simp only [this, ↓reduceIte]
    simp only [h0, ↓reduceIte] at h
    obtain ⟨⟨v, q1⟩, hm, hq⟩ := Option.map_eq_some_iff.mp h
    apply WP.spec_bind (varint_ok b p e he hm)
    rintro (⟨v1, q2⟩ | err) hv
    · obtain ⟨n', q'', heq, h1, h2⟩ := hv
      obtain ⟨rfl, rfl⟩ : v1 = n' ∧ q2 = q'' := by
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq; exact heq
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      show (ok (core.result.Result.Ok q2) : Result _) ⦃ _ ⦄
      rw [WP.spec_ok]
      exact ⟨q2, rfl, by rw [h2]; exact hq⟩
    · exfalso
      obtain ⟨_, _, heq, -⟩ := hv
      cases heq
  by_cases h1 : wt.val = 1
  · have : wt = proto.I64 := by apply UScalar.eq_of_val_eq; simp [proto.I64, e1, h1]
    have hn : ¬ wt = proto.VARINT := by
      intro hh; rw [hh] at h0; simp [proto.VARINT, e0] at h0
    simp only [this, ↓reduceIte]
    simp only [h1, one_ne_zero, ↓reduceIte] at h
    by_cases hl : e.val - p.val < 8
    · simp [hl] at h
    · simp only [hl, ↓reduceIte, Option.some.injEq] at h
      step*
  have hn0 : ¬ wt = proto.VARINT := by
    intro hh; rw [hh] at h0; simp [proto.VARINT, e0] at h0
  have hn1 : ¬ wt = proto.I64 := by
    intro hh; rw [hh] at h1; simp [proto.I64, e1] at h1
  by_cases h5 : wt.val = 5
  · have : wt = proto.I32 := by apply UScalar.eq_of_val_eq; simp [proto.I32, e5, h5]
    simp only [this, ↓reduceIte]
    simp only [h5, ↓reduceIte, show (5 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 1 by omega] at h
    by_cases hl : e.val - p.val < 4
    · simp [hl] at h
    · simp only [hl, ↓reduceIte, Option.some.injEq] at h
      step*
  have hn5 : ¬ wt = proto.I32 := by
    intro hh; rw [hh] at h5; simp [proto.I32, e5] at h5
  by_cases h2 : wt.val = 2
  · have : wt = proto.LEN := by apply UScalar.eq_of_val_eq; simp [proto.LEN, e2, h2]
    have d1 : ¬ proto.LEN = proto.VARINT := this ▸ hn0
    have d2 : ¬ proto.LEN = proto.I64 := this ▸ hn1
    have d3 : ¬ proto.LEN = proto.I32 := this ▸ hn5
    simp only [this, d1, d2, d3, ↓reduceIte]
    simp only [h2, ↓reduceIte, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
      show (2 : Nat) ≠ 5 by omega] at h
    obtain ⟨⟨o1, q1⟩, hm, hq⟩ := Option.map_eq_some_iff.mp h
    apply WP.spec_bind (len_complete b p e he hm)
    rintro (⟨v1, q2⟩ | err) hv
    · obtain ⟨n', q'', heq, h1, h2⟩ := hv
      obtain ⟨rfl, rfl⟩ : v1 = n' ∧ q2 = q'' := by
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq; exact heq
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      show (ok (core.result.Result.Ok q2) : Result _) ⦃ _ ⦄
      rw [WP.spec_ok]
      exact ⟨q2, rfl, by rw [h2]; exact hq⟩
    · exfalso
      obtain ⟨_, _, heq, -⟩ := hv
      cases heq
  · simp [h0, h1, h5, h2] at h

end CedarxProofs.ProtoStrict
