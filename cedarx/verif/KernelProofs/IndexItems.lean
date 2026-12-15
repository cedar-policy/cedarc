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

import KernelProofs.IndexBuild

/-!
# Comparing and hashing the items of `build_index`

Completeness of `build_index` (a valid input is not rejected) needs facts about the items that
`IndexBuild.lean` does not state, because the soundness direction reads them off the checks.

* `KeysOK ks`: the items of `ks` are in `ks.buf`, have at least 8 bytes, and `ks.fp` holds their
  fingerprints.
* `item_cmp_spec`: on items of a `KeysOK` set, `item_cmp` is `cmpN` of the key views of the item
  bytes. `item_cmp_eq_one` says it is 1 exactly when the item bytes are equal, and
  `item_cmp_total_preorder` that `fun a b => item_cmp ks a b ≠ 2` is total and transitive.
  `item_cmp_check` states that it agrees with the comparison `SortedIndex.check` makes.
* `item_hash_spec`: `item_hash ks t` is `hashOf` of the item bytes, a function of them alone
  (`item_hash_eq`).
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed

namespace KernelProofs.IndexBuild

open KernelProofs.Index

/-! ### Items of a `Keys` -/

/-- The number of items of `ks`. -/
def ni (ks : build_index.Keys) : Nat := ks.fp.length

/-- The items of `ks` are in `ks.buf`, have at least 8 bytes, and `ks.fp` holds their
    fingerprints (`flat_keys` establishes this). -/
structure KeysOK (ks : build_index.Keys) : Prop where
  off_len : ks.off.length = ni ks + 1
  small : ni ks + 1 < 2^32
  mono : ∀ t < ni ks, gv ks.off t ≤ gv ks.off (t + 1)
  in_buf : ∀ t < ni ks, gv ks.off (t + 1) ≤ ks.buf.length
  key8 : ∀ t < ni ks, 8 ≤ il ks.off t
  fp_ok : ∀ t < ni ks, (ks.fp.val.getD t 0#u64).val = (fpOf (ib ks.buf ks.off t)).toNat

theorem KeysOK.range {ks : build_index.Keys} (h : KeysOK ks) {t : Nat} (ht : t < ni ks) :
    gv ks.off t + il ks.off t ≤ ks.buf.length := by
  have := h.mono t ht; have := h.in_buf t ht; simp only [il]; omega

theorem KeysOK.ib_length {ks : build_index.Keys} (h : KeysOK ks) {t : Nat} (ht : t < ni ks) :
    (ib ks.buf ks.off t).length = il ks.off t :=
  Index.vbytes_length _ _ _ (h.range ht)

theorem KeysOK.ib_8 {ks : build_index.Keys} (h : KeysOK ks) {t : Nat} (ht : t < ni ks) :
    8 ≤ (ib ks.buf ks.off t).length := by
  rw [h.ib_length ht]; exact h.key8 t ht

@[step]
theorem item_range_spec (ks : build_index.Keys) (t : Std.U32) (ht : t.val + 1 < 2^32) :
    build_index.item_range ks t ⦃ r => r.1.val = gv ks.off t.val ∧ r.2.val = il ks.off t.val ⦄ := by
  unfold build_index.item_range
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨a, ha⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨b, hb⟩
  have ei : i.val = t.val := by rw [hi]; simp
  have ea : a.val = gv ks.off t.val := by
    rw [ha]; simp only [U32.cast_Usize_val_eq]; rw [hi1, ei]; simp [gv]
  have eb : b.val = gv ks.off (t.val + 1) := by
    rw [hb]; simp only [U32.cast_Usize_val_eq]; rw [hi3, hi2, ei]; simp [gv]
  split
  · step as ⟨i4, hi4⟩
    refine ⟨ea, ?_⟩
    simp only [il]; rw [hi4, ea, eb]
  · simp only [WP.spec_ok]
    refine ⟨ea, ?_⟩
    simp only [il]; scalar_tac

/-! ### `item_cmp` -/

/-- On items of a `KeysOK` set, `item_cmp` compares the key views of the item bytes. -/
theorem item_cmp_spec {ks : build_index.Keys} (h : KeysOK ks) (a b : Std.U32)
    (ha : a.val < ni ks) (hb : b.val < ni ks) :
    build_index.item_cmp ks a b ⦃ r =>
      r.val = cmpN (kview (ib ks.buf ks.off a.val)) (kview (ib ks.buf ks.off b.val)) ⦄ := by
  unfold build_index.item_cmp
  have hal := h.ib_length ha
  have hbl := h.ib_length hb
  step as ⟨i, hi⟩
  step as ⟨fa, hfa⟩
  step as ⟨i1, hi1⟩
  step as ⟨fb, hfb⟩
  have efa : fa.val = (fpOf (ib ks.buf ks.off a.val)).toNat := by
    rw [← h.fp_ok _ ha, hfa, hi]; simp
  have efb : fb.val = (fpOf (ib ks.buf ks.off b.val)).toNat := by
    rw [← h.fp_ok _ hb, hfb, hi1]; simp
  simp only [kview, cmpN_cons, hal, hbl, ← efa, ← efb]
  split
  · simp only [WP.spec_ok]; rw [ite_eq_left (by scalar_tac)]; rfl
  split
  · simp only [WP.spec_ok]; rw [ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac)]; rfl
  rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
  have hs := h.small
  step as ⟨oa, la, hoa, hla⟩
  step as ⟨ob, lb, hob, hlb⟩
  split
  · simp only [WP.spec_ok]; rw [ite_eq_left (by scalar_tac)]; rfl
  split
  · simp only [WP.spec_ok]; rw [ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac)]; rfl
  rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
  have hlab : la.val = lb.val := by scalar_tac
  have h1 := h.range ha
  have h2 := h.range hb
  step with words_cmp_spec ks.buf oa ks.buf ob la (by rw [hoa, hla]; exact h1)
    (by rw [hob, hlab, hlb]; exact h2) (by rw [hla]; exact h.key8 _ ha) as ⟨r, hr⟩
  have e1 := hla
  have e2 := hlab.trans hlb
  simp only [il] at e1 e2
  rw [hr, hoa, hob]
  simp only [ib]
  rw [← e1, ← e2]

/-- `item_cmp` is 1 exactly when the item bytes are equal. -/
theorem item_cmp_eq_one {ks : build_index.Keys} (h : KeysOK ks) {a b : Std.U32}
    (ha : a.val < ni ks) (hb : b.val < ni ks) {r : Std.U8}
    (hr : build_index.item_cmp ks a b = ok r) :
    r.val = 1 ↔ ib ks.buf ks.off a.val = ib ks.buf ks.off b.val := by
  have := ok_of_spec (item_cmp_spec h a b ha hb) hr
  rw [this, cmpN_eq_one]
  constructor
  · exact kview_inj (h.ib_8 ha)
  · intro e; rw [e]

theorem item_cmp_eq_zero {ks : build_index.Keys} (h : KeysOK ks) {a b : Std.U32}
    (ha : a.val < ni ks) (hb : b.val < ni ks) {r : Std.U8}
    (hr : build_index.item_cmp ks a b = ok r) :
    r.val = 0 ↔ kview (ib ks.buf ks.off a.val) < kview (ib ks.buf ks.off b.val) := by
  rw [ok_of_spec (item_cmp_spec h a b ha hb) hr, cmpN_eq_zero]

theorem item_cmp_eq_two {ks : build_index.Keys} (h : KeysOK ks) {a b : Std.U32}
    (ha : a.val < ni ks) (hb : b.val < ni ks) {r : Std.U8}
    (hr : build_index.item_cmp ks a b = ok r) :
    r.val = 2 ↔ kview (ib ks.buf ks.off b.val) < kview (ib ks.buf ks.off a.val) := by
  rw [ok_of_spec (item_cmp_spec h a b ha hb) hr, cmpN_eq_two]

/-- `item_cmp ks a b` is `ok` with a value below 3 on items of a `KeysOK` set. -/
theorem item_cmp_lt {ks : build_index.Keys} (h : KeysOK ks) {a b : Std.U32}
    (ha : a.val < ni ks) (hb : b.val < ni ks) :
    ∃ r, build_index.item_cmp ks a b = ok r ∧ r.val < 3 := by
  obtain ⟨r, e, p⟩ := of_spec (item_cmp_spec h a b ha hb)
  exact ⟨r, e, by rw [p]; exact cmpN_lt _ _⟩

/-- On the items of a `KeysOK` set, "not greater" by `item_cmp` is a total, transitive relation, and
    equality by `item_cmp` is an equivalence: the key order is a total preorder on items whose
    equivalence classes are the items with equal key bytes. -/
theorem item_cmp_total_preorder {ks : build_index.Keys} (h : KeysOK ks) :
    (∀ a b : Std.U32, a.val < ni ks → b.val < ni ks → ∃ ra rb,
      build_index.item_cmp ks a b = ok ra ∧ build_index.item_cmp ks b a = ok rb ∧
      (ra.val ≠ 2 ∨ rb.val ≠ 2)) ∧
    (∀ a b c : Std.U32, a.val < ni ks → b.val < ni ks → c.val < ni ks → ∀ ra rb rc,
      build_index.item_cmp ks a b = ok ra → build_index.item_cmp ks b c = ok rb →
      build_index.item_cmp ks a c = ok rc → ra.val ≠ 2 → rb.val ≠ 2 → rc.val ≠ 2) ∧
    (∀ a : Std.U32, a.val < ni ks → ∃ r, build_index.item_cmp ks a a = ok r ∧ r.val = 1) := by
  refine ⟨fun a b ha hb => ?_, fun a b c ha hb hc ra rb rc hab hbc hac hna hnb => ?_,
    fun a ha => ?_⟩
  · obtain ⟨ra, ea, pa⟩ := of_spec (item_cmp_spec h a b ha hb)
    obtain ⟨rb, eb, pb⟩ := of_spec (item_cmp_spec h b a hb ha)
    refine ⟨ra, rb, ea, eb, ?_⟩
    rw [pa, pb]
    simp only [cmpN]
    by_cases hlt : kview (ib ks.buf ks.off a.val) < kview (ib ks.buf ks.off b.val)
    · left; simp [hlt]
    · right
      by_cases heq : kview (ib ks.buf ks.off a.val) = kview (ib ks.buf ks.off b.val)
      · simp [heq]
      · have : kview (ib ks.buf ks.off b.val) < kview (ib ks.buf ks.off a.val) := by
          rcases lt_trichotomy (kview (ib ks.buf ks.off a.val)) (kview (ib ks.buf ks.off b.val))
            with h1 | h1 | h1
          · exact absurd h1 hlt
          · exact absurd h1 heq
          · exact h1
        simp [this]
  · rw [ok_of_spec (item_cmp_spec h a b ha hb) hab] at hna
    rw [ok_of_spec (item_cmp_spec h b c hb hc) hbc] at hnb
    rw [ok_of_spec (item_cmp_spec h a c ha hc) hac]
    simp only [cmpN] at hna hnb ⊢
    have h1 : ¬ kview (ib ks.buf ks.off b.val) < kview (ib ks.buf ks.off a.val) := by
      intro hh; split_ifs at hna <;> simp_all [lt_asymm hh]
    have h2 : ¬ kview (ib ks.buf ks.off c.val) < kview (ib ks.buf ks.off b.val) := by
      intro hh; split_ifs at hnb <;> simp_all [lt_asymm hh]
    have h3 : ¬ kview (ib ks.buf ks.off c.val) < kview (ib ks.buf ks.off a.val) := fun hh =>
      h2 (lt_of_lt_of_le hh (not_lt.mp h1))
    by_cases p : kview (ib ks.buf ks.off a.val) < kview (ib ks.buf ks.off c.val)
    · simp [p]
    · by_cases q : kview (ib ks.buf ks.off a.val) = kview (ib ks.buf ks.off c.val)
      · simp [q]
      · exfalso
        rcases lt_trichotomy (kview (ib ks.buf ks.off a.val)) (kview (ib ks.buf ks.off c.val))
          with h4 | h4 | h4
        · exact p h4
        · exact q h4
        · exact h3 h4
  · obtain ⟨r, e, p⟩ := of_spec (item_cmp_spec h a a ha ha)
    exact ⟨r, e, by rw [p]; exact cmpN_eq_one.mpr rfl⟩

/-- `item_cmp` agrees with `SortedIndex.check`. `check` requires `kview (kb ix (i - 1)) <
    kview (kb ix i)` for consecutive entries (`IxOK.sorted`). For items `a` and `b` whose bytes
    are the keys of entries `i` and `j` of an index `ix` with `IxOK ix`, `item_cmp ks a b` is `0`,
    `1` or `2` as `i < j`, `i = j` or `j < i`. -/
theorem item_cmp_check {ks : build_index.Keys} (h : KeysOK ks) {ix : index.SortedIndex}
    (hix : IxOK ix) {a b : Std.U32} (ha : a.val < ni ks) (hb : b.val < ni ks)
    {i j : Nat} (hi : i < N ix) (hj : j < N ix)
    (hia : kb ix i = ib ks.buf ks.off a.val) (hjb : kb ix j = ib ks.buf ks.off b.val) :
    ∃ r, build_index.item_cmp ks a b = ok r ∧
      (r.val = 0 ↔ i < j) ∧ (r.val = 1 ↔ i = j) ∧ (r.val = 2 ↔ j < i) := by
  obtain ⟨r, e, p⟩ := of_spec (item_cmp_spec h a b ha hb)
  rw [← hia, ← hjb] at p
  refine ⟨r, e, ?_, ?_, ?_⟩
  · rw [p, cmpN_eq_zero]
    refine ⟨fun hl => ?_, fun hl => hix.lt_of_lt hl hj⟩
    rcases lt_trichotomy i j with h1 | rfl | h1
    · exact h1
    · exact absurd hl (lt_irrefl _)
    · exact absurd (hix.lt_of_lt h1 hi) (not_lt.mpr hl.le)
  · rw [p, cmpN_eq_one]
    refine ⟨fun he => kb_inj hix hi hj (kview_inj (by rw [hix.kb_length hi]; exact hix.key8 _ hi) he),
      fun he => by rw [he]⟩
  · rw [p, cmpN_eq_two]
    refine ⟨fun hl => ?_, fun hl => hix.lt_of_lt hl hi⟩
    rcases lt_trichotomy j i with h1 | rfl | h1
    · exact h1
    · exact absurd hl (lt_irrefl _)
    · exact absurd (hix.lt_of_lt h1 hj) (not_lt.mpr hl.le)

/-! ### `item_hash` -/

/-- The multiplier of `item_hash`, as a `UInt64` multiplication. -/
def hmul (h : UInt64) : UInt64 := h * 0x9E3779B97F4A7C15

/-- The words of the loop of `item_hash`, mixed into `h` one by one. -/
def hashWords : UInt64 → List UInt64 → UInt64
  | h, [] => h
  | h, w :: ws => hashWords (hmul (h ^^^ w)) ws

/-- The hash of the bytes `l` (`item_hash`): the length, the full 8-byte words and the
    fingerprint, mixed by multiplication. -/
def hashOf (l : List UInt8) : UInt64 :=
  let h2 := hmul (hashWords (hmul l.length.toUInt64) (words l) ^^^ fpOf l)
  h2 ^^^ (h2 >>> 32)

theorem toU64_wmul (x : Std.U64) :
    toU64 (core.num.U64.wrapping_mul x 11400714819323198485#u64) = hmul (toU64 x) := by
  unfold core.num.U64.wrapping_mul
  apply UInt64.toBitVec_inj.mp
  simp only [toU64, hmul, UInt64.toBitVec_mul]
  exact U64.wrapping_mul_bv_eq _ _

theorem item_hash_loop_spec (v : alloc.vec.Vec Std.U8) (o m : Std.Usize) (h : Std.U64)
    (i : Std.Usize) (hom : o.val + m.val ≤ v.length) (hi : i.val ≤ m.val) :
    build_index.item_hash_loop v o m h i ⦃ r =>
      toU64 r = hashWords (toU64 h) (words (vbytes v (o.val + i.val) (m.val - i.val))) ⦄ := by
  rw [build_index.item_hash_loop.eq_1]
  step as ⟨d, hd⟩
  split
  · rename_i h8
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3, hi3'⟩
    step as ⟨i4, hi4, hi4bv⟩
    step as ⟨h1, hh1⟩
    step as ⟨i5, hi5⟩
    rw [words_vbytes v _ _ (by scalar_tac) (by scalar_tac)]
    have e3 : toU64 i3 = w64 (vbytes v (o.val + i.val) 8) := by
      rw [hi3 (by scalar_tac), ← readU64_vbytes _ _ (by scalar_tac)]
      congr 1
    have e4 : toU64 i4 = toU64 h ^^^ toU64 i3 := by
      apply UInt64.toBitVec_inj.mp; simp only [toU64, UInt64.toBitVec_xor]; exact hi4bv
    have e1 : toU64 h1 = hmul (toU64 h ^^^ w64 (vbytes v (o.val + i.val) 8)) := by
      rw [hh1, toU64_wmul, e4, e3]
    apply WP.spec_mono (item_hash_loop_spec v o m h1 i5 hom (by scalar_tac))
    intro r hr
    rw [hr, e1, show o.val + i5.val = o.val + i.val + 8 by scalar_tac,
      show m.val - i5.val = m.val - i.val - 8 by scalar_tac]
    simp only [hashWords]
  · rename_i h8
    simp only [WP.spec_ok]
    rw [words_vbytes_lt v _ _ (by scalar_tac) (by scalar_tac)]
    rfl
termination_by m.val - i.val
decreasing_by scalar_decr_tac

/-- `item_hash` on an item of a `KeysOK` set is `hashOf` of its bytes. -/
theorem item_hash_spec {ks : build_index.Keys} (h : KeysOK ks) (t : Std.U32) (ht : t.val < ni ks) :
    build_index.item_hash ks t ⦃ r => toU64 r = hashOf (ib ks.buf ks.off t.val) ⦄ := by
  unfold build_index.item_hash
  have hs := h.small
  have hr := h.range ht
  have hl := h.ib_length ht
  step as ⟨o, m, ho, hm⟩
  step as ⟨i, hi⟩
  step as ⟨h0, hh0⟩
  rw [ite_eq_right (by simp only [alloc.vec.Vec.len]; scalar_tac)]
  step as ⟨i2, hi2⟩
  rw [ite_eq_right (by scalar_tac)]
  step with item_hash_loop_spec ks.buf o m h0 0#usize (by scalar_tac) (by scalar_tac) as ⟨h1, hh1⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6, hi6bv⟩
  step as ⟨h2, hh2⟩
  step as ⟨i7, hi7, hi7bv⟩
  have e0 : toU64 h0 = hmul (ib ks.buf ks.off t.val).length.toUInt64 := by
    rw [hh0, toU64_wmul, hl]
    congr 1
    apply UInt64.toNat_inj.mp
    have hil : il ks.off t.val < 2^32 := by
      have := toU32_lt (ks.off.val.getD (t.val + 1) 0#u32)
      unfold il gv; omega
    rw [toU64_toNat, Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hi,
      UScalar.cast_val_eq, hm]
    simp only [UScalarTy.U64_numBits_eq]
    rw [Nat.mod_eq_of_lt (by omega)]
  have e5 : toU64 i5 = fpOf (ib ks.buf ks.off t.val) := by
    apply UInt64.toNat_inj.mp
    rw [toU64_toNat, hi5, hi4, ← h.fp_ok _ ht]
    simp
  have e6 : toU64 i6 = toU64 h1 ^^^ toU64 i5 := by
    apply UInt64.toBitVec_inj.mp; simp only [toU64, UInt64.toBitVec_xor]; exact hi6bv
  have e2 : toU64 h2 = hmul (toU64 i6) := by rw [hh2, toU64_wmul]
  have e7 : toU64 i7 = toU64 h2 >>> 32 := by
    apply UInt64.toBitVec_inj.mp; simp only [toU64]; exact hi7bv.trans rfl
  have e8 : toU64 (h2 ^^^ i7) = toU64 h2 ^^^ toU64 i7 := by
    apply UInt64.toBitVec_inj.mp; simp [toU64]
  rw [e8, e7, e2, e6, hh1, e0, e5]
  simp only [hashOf, ib, hm, Nat.add_zero, Nat.sub_zero, ho, il]

/-- `item_hash` is a function of the item bytes: items with equal bytes have equal hashes. -/
theorem item_hash_eq {ks : build_index.Keys} (h : KeysOK ks) {a b : Std.U32}
    (ha : a.val < ni ks) (hb : b.val < ni ks)
    (e : ib ks.buf ks.off a.val = ib ks.buf ks.off b.val) :
    ∃ r, build_index.item_hash ks a = ok r ∧ build_index.item_hash ks b = ok r := by
  obtain ⟨ra, ea, pa⟩ := of_spec (item_hash_spec h a ha)
  obtain ⟨rb, eb, pb⟩ := of_spec (item_hash_spec h b hb)
  have h1 : toU64 ra = toU64 rb := by rw [pa, pb, e]
  have : ra = rb :=
    UScalar.eq_of_val_eq (by have := congrArg UInt64.toNat h1; simpa [toU64_toNat] using this)
  exact ⟨ra, ea, this ▸ eb⟩

end KernelProofs.IndexBuild
