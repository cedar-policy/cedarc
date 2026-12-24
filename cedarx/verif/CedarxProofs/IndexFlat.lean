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

import CedarxProofs.IndexDedup

/-!
# `flat_keys`

`flat_keys buf off` accepts the keys of a buffer when the offsets are non-decreasing and within the
buffer and every key has at least 8 bytes, and then returns `Keys` that satisfy `KeysOK`
(`flat_keys_complete`). It is `TooLarge` only when there are `u32::MAX - 1` items or more, or the
buffer has more than `u32::MAX` bytes.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed

namespace CedarxProofs.IndexBuild

open CedarxProofs.Index

/-- The offsets `off` delimit `ni` keys of at least 8 bytes in order inside `buf`. -/
structure ValidOff (buf : alloc.vec.Vec Std.U8) (off : alloc.vec.Vec Std.U32) (ni : Nat) : Prop where
  len : off.length = ni + 1
  mono : ∀ t < ni, gv off t ≤ gv off (t + 1)
  in_buf : ∀ t < ni, gv off (t + 1) ≤ buf.length
  key8 : ∀ t < ni, 8 ≤ gv off (t + 1) - gv off t

theorem items_ok_loop_spec (buf : alloc.vec.Vec Std.U8) (off : alloc.vec.Vec Std.U32) (ni : Std.Usize)
    (hv : ValidOff buf off ni.val) (hni : ni.val < 2^32 - 1) :
    ∀ (k : Nat) (t : Std.Usize), ni.val - t.val = k → t.val ≤ ni.val →
      build_index.items_ok_loop buf off ni 0#u8 t ⦃ r => r = 0#u8 ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t hk ht
  rw [build_index.items_ok_loop.eq_1]
  split
  · rename_i hlt
    have hlt' : t.val < ni.val := by simpa [UScalar.lt_equiv] using hlt
    rw [ite_eq_left rfl]
    obtain ⟨i, hi, hiv⟩ := of_spec (rd_at_spec off t)
    rw [hi, bind_ok]
    simp only [lift, bind_ok]
    obtain ⟨t1, ht1, ht1v⟩ := of_spec (Usize.add_spec (x := t) (y := 1#usize) (lt_usize_max _ (by omega)))
    rw [ht1, bind_ok]
    have ht1' : t1.val = t.val + 1 := by rw [ht1v]; rfl
    obtain ⟨i2, hi2, hi2v⟩ := of_spec (rd_at_spec off t1)
    rw [hi2, bind_ok]
    have ha : (UScalar.cast .Usize i).val = gv off t.val := by simp only [U32.cast_Usize_val_eq, hiv]; rfl
    have hb : (UScalar.cast .Usize i2).val = gv off (t.val + 1) := by
      simp only [U32.cast_Usize_val_eq, hi2v, ht1']; rfl
    have h1 := hv.mono t.val hlt'
    have h2 := hv.in_buf t.val hlt'
    have h3 := hv.key8 t.val hlt'
    have hnb : ¬ UScalar.cast .Usize i2 < UScalar.cast .Usize i := fun h => by
      have := (UScalar.lt_equiv _ _).mp h; omega
    rw [ite_eq_right hnb]
    have hlenb : (alloc.vec.Vec.len buf).val = buf.length := by
      simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
    have hnb2 : ¬ UScalar.cast .Usize i2 > alloc.vec.Vec.len buf := fun h => by
      have := (UScalar.lt_equiv _ _).mp h
      rw [hlenb, hb] at this
      omega
    rw [ite_eq_right hnb2]
    obtain ⟨d, hd, hdv⟩ := of_spec (Usize.sub_spec (x := UScalar.cast .Usize i2) (y := UScalar.cast .Usize i)
      (by omega))
    rw [hd, bind_ok]
    have hnlt : ¬ d < 8#usize := fun h => by
      have := (UScalar.lt_equiv _ _).mp h
      have : (8#usize).val = 8 := rfl
      omega
    rw [ite_eq_right hnlt]
    simp only [bind_ok]
    exact ih (ni.val - t1.val) (by omega) t1 rfl (by omega)
  · rename_i hlt
    simp only [WP.spec_ok]

theorem item_fps_loop_spec (buf : alloc.vec.Vec Std.U8) (off : alloc.vec.Vec Std.U32) (ni : Std.Usize)
    (hv : ValidOff buf off ni.val) (hni : ni.val < 2^32 - 1) :
    ∀ (k : Nat) (t : Std.Usize) (fp : alloc.vec.Vec Std.U64), ni.val - t.val = k → t.val ≤ ni.val →
      fp.length = t.val →
      (∀ s < t.val, (fp.val.getD s 0#u64).val = (fpOf (ib buf off s)).toNat) →
      build_index.item_fps_loop buf off ni fp t ⦃ r => r.length = ni.val ∧
        ∀ s < ni.val, (r.val.getD s 0#u64).val = (fpOf (ib buf off s)).toNat ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t fp hk ht hl hfp
  rw [build_index.item_fps_loop.eq_1]
  split
  · rename_i hlt
    have hlt' : t.val < ni.val := by simpa [UScalar.lt_equiv] using hlt
    obtain ⟨i, hi, hiv⟩ := of_spec (rd_at_spec off t)
    rw [hi, bind_ok]
    obtain ⟨t1, ht1, ht1v⟩ := of_spec (Usize.add_spec (x := t) (y := 1#usize) (lt_usize_max _ (by omega)))
    have ht1' : t1.val = t.val + 1 := by rw [ht1v]; rfl
    obtain ⟨i2, hi2, hi2v⟩ := of_spec (rd_at_spec off t1)
    simp only [lift, bind_ok]
    rw [ht1, bind_ok, hi2, bind_ok]
    have ha : (UScalar.cast .Usize i).val = gv off t.val := by simp only [U32.cast_Usize_val_eq, hiv]; rfl
    have hb : (UScalar.cast .Usize i2).val = gv off (t.val + 1) := by
      simp only [U32.cast_Usize_val_eq, hi2v, ht1']; rfl
    have h1 := hv.mono t.val hlt'
    have h2 := hv.in_buf t.val hlt'
    have hle : UScalar.cast .Usize i ≤ UScalar.cast .Usize i2 := by
      rw [UScalar.le_equiv]; omega
    rw [ite_eq_left hle]
    obtain ⟨d, hd, hdv⟩ := of_spec (Usize.sub_spec (x := UScalar.cast .Usize i2) (y := UScalar.cast .Usize i)
      (by omega))
    rw [hd, bind_ok]
    have hbl : buf.length = buf.val.length := rfl
    obtain ⟨q, hq, hqv⟩ := of_spec (fingerprint_spec buf (UScalar.cast .Usize i) d (by omega))
    rw [hq, bind_ok]
    have hel : fp.val.length < Std.Usize.max := lt_usize_max _ (by
      have : fp.length = fp.val.length := rfl; omega)
    obtain ⟨fp1, hp, hpv⟩ := of_spec (alloc.vec.Vec.push_spec fp q hel)
    rw [hp, bind_ok]
    refine ih (ni.val - t1.val) (by omega) t1 fp1 rfl (by omega) ?_ (fun s hs => ?_)
    · have := congrArg List.length hpv
      simp only [alloc.vec.Vec.length, List.length_append, List.length_singleton] at this hl ⊢
      omega
    · have hg : (fp1.val.getD s 0#u64) = if s < fp.val.length then fp.val.getD s 0#u64 else if s = fp.val.length then q else 0#u64 := by
        rw [hpv]
        by_cases h1 : s < fp.val.length
        · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, h1]
        · by_cases h2 : s = fp.val.length
          · subst h2; simp [List.getD_eq_getElem?_getD]
          · have : fp.val.length + 1 ≤ s := by omega
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : fp.val.length ≤ s), h1, h2]
            rw [List.getElem?_eq_none (by simp; omega)]; rfl
      have hfl : fp.val.length = t.val := hl
      rw [hg]
      by_cases hst : s < fp.val.length
      · rw [ite_eq_left hst]; exact hfp s (by omega)
      · have : s = t.val := by omega
        subst this
        rw [ite_eq_right hst, ite_eq_left hfl.symm, hqv]
        simp only [ib, ha, hb, hdv]
  · rename_i hlt
    have : t.val = ni.val := by
      have : ¬ t.val < ni.val := fun h => hlt ((UScalar.lt_equiv t ni).mpr h)
      omega
    rw [WP.spec_ok]
    exact ⟨by rw [hl, this], fun s hs => hfp s (by omega)⟩

/-- `flat_keys` accepts `n` keys of at least 8 bytes in order inside `buf`, with fewer than
    `u32::MAX - 1` of them and at most `u32::MAX` bytes. -/
theorem flat_keys_complete (buf : alloc.vec.Vec Std.U8)
    (off : alloc.vec.Vec Std.U32) (hpos : 0 < off.length) (hv : ValidOff buf off (off.length - 1))
    (hni : off.length - 1 < 2^32 - 2) (hbuf : buf.length ≤ 2^32 - 1) :
    build_index.flat_keys buf off ⦃ r =>
      ∃ ks : build_index.Keys, r = .Ok ks ∧ ks.buf = buf ∧ ks.off = off ∧ KeysOK ks ⦄ := by
  unfold build_index.flat_keys
  dsimp only
  have hol : (alloc.vec.Vec.len off).val = off.length := by simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
  have hbl : (alloc.vec.Vec.len buf).val = buf.length := by simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
  have hu : build_index.U32MAX.val = 2^32 - 1 := by simp [build_index.U32MAX]
  have hgt : alloc.vec.Vec.len off > 0#usize := by
    rw [gt_iff_lt, UScalar.lt_equiv]; simp only [hol]; exact hpos
  rw [ite_eq_left hgt]
  obtain ⟨nI, hni1, hniv⟩ := of_spec (Usize.sub_spec (x := alloc.vec.Vec.len off) (y := 1#usize)
    (by have : (1#usize).val = 1 := rfl; omega))
  rw [hni1]
  simp only [bind_ok]
  have hnv : nI.val = off.length - 1 := by rw [hniv.1, hol]; rfl
  have hne0 : ¬ alloc.vec.Vec.len off = 0#usize := fun h => by
    have := congrArg UScalar.val h; rw [hol] at this
    have h0 : (0#usize).val = 0 := rfl
    omega
  rw [ite_eq_right (by simpa using hne0)]
  obtain ⟨i2, hi2, hi2v⟩ := of_spec (Usize.sub_spec (x := build_index.U32MAX) (y := 1#usize)
    (by have : (1#usize).val = 1 := rfl; omega))
  rw [hi2, bind_ok]
  have hnge : ¬ nI ≥ i2 := fun h => by
    have := (UScalar.le_equiv _ _).mp h
    have h1 : (1#usize).val = 1 := rfl
    omega
  rw [ite_eq_right hnge]
  have hnbuf : ¬ alloc.vec.Vec.len buf > build_index.U32MAX := fun h => by
    have := (UScalar.lt_equiv _ _).mp h
    omega
  rw [ite_eq_right hnbuf]
  have hvv : ValidOff buf off nI.val := by rw [hnv]; exact hv
  obtain ⟨r, hr, hrv⟩ := of_spec (items_ok_loop_spec buf off nI hvv (by omega) _ 0#usize rfl (by simp))
  unfold build_index.items_ok
  rw [hr, bind_ok]
  subst hrv
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  unfold build_index.item_fps
  obtain ⟨fp, hfp, hfl, hfv⟩ := of_spec (item_fps_loop_spec buf off nI hvv (by omega) _ 0#usize
    (alloc.vec.Vec.with_capacity Std.U64 nI) rfl (by simp) (by simp [alloc.vec.Vec.length])
    (fun s hs => by simp at hs))
  rw [hfp, bind_ok]
  rw [WP.spec_ok]
  refine ⟨{ buf := buf, off := off, fp := fp }, rfl, rfl, rfl, ?_⟩
  have hnk : ni { buf := buf, off := off, fp := fp } = fp.length := rfl
  have hcv : ∀ t, t < ni { buf := buf, off := off, fp := fp } → t < off.length - 1 := fun t ht => by
    omega
  refine ⟨?_, ?_, fun t ht => hv.mono t (hcv t ht), fun t ht => hv.in_buf t (hcv t ht),
    fun t ht => hv.key8 t (hcv t ht), fun t ht => ?_⟩
  · show off.length = ni { buf := buf, off := off, fp := fp } + 1
    omega
  · omega
  · exact hfv t (by omega)

end CedarxProofs.IndexBuild
