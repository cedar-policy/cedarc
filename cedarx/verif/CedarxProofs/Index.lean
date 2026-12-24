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

import CedarxProofs.Pack

/-!
# The sorted entity index

`kernel/src/index.rs` defines `SortedIndex`, the entity index of the store (`src/store.rs`), and
its `Entities` instance (`EI` here). Entry `i` has the key bytes `kb ix i` (`keys[starts[i]..
starts[i+1]]`), the fingerprint `fps[i]`, a data flag, the attribute and tag addresses, and the
ancestor ids `ancs[anc_start[i]..anc_start[i+1]]`; its id is its position.

* The key order. `kview l` is `[fingerprint, length, w₀, w₁, …]`, with `wⱼ` the little-endian
  `u64` of bytes `8j..8j+8` (full words only) and the fingerprint the last 8 bytes (`fpOf`). The
  entries are sorted by `kview` in the lexicographic order of `List Nat`. `kview_inj`: on lists
  of at least 8 bytes `kview` is injective (the words cover the bytes before `8 * (n / 8)`, the
  fingerprint the last 8), so the order is strict and total on UID keys. `w64_inj`, by bits.
* `cmp_at_spec`: `cmp_at` (fingerprint, then length, then `words_cmp`) returns
  `cmpN (kview (kb ix i)) (kview q)`.
* `IxOK ix`: the invariant `check` decides (`check_spec`, `ixOK_of_check`): lengths, runs in
  range, keys of at least 8 bytes with their fingerprints, entries strictly increasing in the key
  order, each ancestor run strictly increasing ids of entries. An id is a position, so an
  increasing run of ids has increasing keys (`IxOK.anc_kview_lt`).
* The lookups, on a query `s[o..o+n]` in range with `8 ≤ n`, under `IxOK`: `find_spec` (binary
  search on the entries), `entity_spec`, `is_ancestor_spec` (binary search on the keys of the
  ancestor run), `attrs_spec`, `tags_spec`.
* `IndexSem ix es ds addrs`: the entries are the Cedar entities `es`. The kernel's
  `build_index` establishes it (IndexBuild.lean, `build_index_sem`).
* `indexR_of_sem`: `IxOK` and `IndexSem` give `Pack.IndexR`, the index hypothesis of
  `Pack.storeR_of_pack`; `storeR_of_check` gives `StoreR` from `check ix = ok true`,
  `IndexSem`, and the packing of the attributes and tags.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace CedarxProofs.Index

/-! ### 8-byte words -/

theorem readU64_vbytes (s : alloc.vec.Vec Std.U8) (p : Nat) (h : p + 8 ≤ s.length) :
    readU64 (toBytes s) p = w64 (vbytes s p 8) := by
  have e : ∀ k, k < 8 → (toBytes s).get! (p + k) = (vbytes s p 8)[k]?.getD 0 := by
    intro k hk
    rw [toBytes_get! s (p + k) (by omega)]
    simp only [vbytes, List.getElem?_map, List.getElem?_take, hk, ↓reduceIte, List.getElem?_drop]
    rw [List.getElem?_eq_getElem (by scalar_tac)]
    rfl
  simp only [w64, readU64, bget_toArray]
  rw [← e 0 (by omega), ← e 1 (by omega), ← e 2 (by omega), ← e 3 (by omega), ← e 4 (by omega),
    ← e 5 (by omega), ← e 6 (by omega), ← e 7 (by omega), Nat.add_zero]
  rfl

/-- The full 8-byte words of `l` from its start, as little-endian `u64`s (`index::words_cmp`). -/
def words (l : List UInt8) : List UInt64 :=
  if 8 ≤ l.length then w64 (l.take 8) :: words (l.drop 8) else []
termination_by l.length
decreasing_by simp only [List.length_drop]; omega

/-- The fingerprint of `l` (`index::fingerprint`): its last 8 bytes, or 0 when it has fewer. -/
def fpOf (l : List UInt8) : UInt64 := if 8 ≤ l.length then w64 (l.drop (l.length - 8)) else 0

/-- The key order of the index compares these lists lexicographically: the fingerprint, the
    length, then the full words. -/
def kview (l : List UInt8) : List Nat := (fpOf l).toNat :: l.length :: (words l).map UInt64.toNat

theorem words_take {a b : List UInt8} (hl : a.length = b.length) (h : words a = words b) :
    a.take (8 * (a.length / 8)) = b.take (8 * (b.length / 8)) := by
  induction hn : a.length using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    rw [words.eq_1 a, words.eq_1 b] at h
    rw [← hl, hn]
    by_cases h8 : 8 ≤ n
    · have hb : 8 ≤ b.length := by omega
      simp only [hn ▸ h8, hb, ↓reduceIte, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have e1 : a.take 8 = b.take 8 :=
        w64_inj (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) h1
      have e2 := ih (n - 8) (by omega) (a := a.drop 8) (b := b.drop 8)
        (by simp only [List.length_drop]; omega) h2 (by simp only [List.length_drop]; omega)
      have hk : 8 * (n / 8) = 8 + 8 * ((n - 8) / 8) := by omega
      rw [hk, List.take_add, List.take_add, e1]
      simp only [List.length_drop, ← hl, hn] at e2
      rw [e2]
    · have : n / 8 = 0 := by omega
      simp [this]

theorem kview_inj {a b : List UInt8} (ha : 8 ≤ a.length) (h : kview a = kview b) : a = b := by
  simp only [kview, List.cons.injEq] at h
  obtain ⟨hf, hl, hw⟩ := h
  have hw' : words a = words b :=
    List.map_injective_iff.mpr (fun x y e => UInt64.toNat_inj.mp e) hw
  have ht := words_take hl hw'
  have hf' := UInt64.toNat_inj.mp hf
  simp only [fpOf, ha, ← hl, ↓reduceIte] at hf'
  have hd : a.drop (a.length - 8) = b.drop (a.length - 8) :=
    w64_inj (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega) hf'
  apply List.ext_getElem hl
  intro k hka hkb
  by_cases hk : k < 8 * (a.length / 8)
  · have := congrArg (fun l => l[k]?) ht
    simp only [List.getElem?_take, hk, ↓reduceIte, ← hl] at this
    rw [List.getElem?_eq_getElem hka, List.getElem?_eq_getElem hkb] at this
    exact Option.some.inj this
  · have := congrArg (fun l => l[k - (a.length - 8)]?) hd
    simp only [List.getElem?_drop] at this
    rw [show a.length - 8 + (k - (a.length - 8)) = k by omega] at this
    rw [List.getElem?_eq_getElem hka, List.getElem?_eq_getElem hkb] at this
    exact Option.some.inj this

/-! ### Lexicographic comparison of lists of naturals -/

/-- 0 if `l1 < l2`, 1 if equal, 2 if greater. -/
def cmpN (l1 l2 : List Nat) : Nat := if l1 < l2 then 0 else if l1 = l2 then 1 else 2

theorem cmpN_cons (a b : Nat) (l1 l2 : List Nat) :
    cmpN (a :: l1) (b :: l2) = if a < b then 0 else if b < a then 2 else cmpN l1 l2 := by
  simp only [cmpN, List.cons_lt_cons_iff, List.cons.injEq]
  by_cases hab : a < b
  · simp [hab]
  · by_cases hba : b < a
    · have : a ≠ b := by omega
      simp [hab, hba, this]
    · have : a = b := by omega
      simp [this]

theorem cmpN_nil : cmpN [] [] = 1 := by simp [cmpN]

theorem cmpN_eq_zero {l1 l2 : List Nat} : cmpN l1 l2 = 0 ↔ l1 < l2 := by
  unfold cmpN; split_ifs <;> simp_all

theorem cmpN_eq_one {l1 l2 : List Nat} : cmpN l1 l2 = 1 ↔ l1 = l2 := by
  unfold cmpN
  split_ifs with h1 h2
  · simp only [false_iff]; intro e; subst e; exact List.lt_irrefl _ h1
  · simp [h2]
  · simp [h2]

theorem cmpN_eq_two {l1 l2 : List Nat} : cmpN l1 l2 = 2 ↔ l2 < l1 := by
  unfold cmpN
  split_ifs with h1 h2
  · simp only [false_iff]; exact List.lt_asymm h1
  · simp only [OfNat.one_ne_ofNat, false_iff]; subst h2; exact List.lt_irrefl _
  · simp only [true_iff]
    rcases List.le_iff_lt_or_eq.mp (List.not_lt.mp h1) with h | h
    · exact h
    · exact absurd h.symm h2

theorem cmpN_lt (l1 l2 : List Nat) : cmpN l1 l2 < 3 := by
  unfold cmpN; split_ifs <;> omega

/-! ### The readers of the index -/

@[step]
theorem rd_at_spec (v : alloc.vec.Vec Std.U32) (i : Std.Usize) :
    index.rd_at v i ⦃ r => r = v.val.getD i.val 0#u32 ⦄ := by
  unfold index.rd_at
  dsimp only
  split
  · step*; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac : i.val < v.val.length), *]
  · simp only [WP.spec_ok]; rw [List.getD_eq_default]; scalar_tac

@[step]
theorem rd64_at_spec (v : alloc.vec.Vec Std.U64) (i : Std.Usize) :
    index.rd64_at v i ⦃ r => r = v.val.getD i.val 0#u64 ⦄ := by
  unfold index.rd64_at
  dsimp only
  split
  · step*; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac : i.val < v.val.length), *]
  · simp only [WP.spec_ok]; rw [List.getD_eq_default]; scalar_tac

@[step]
theorem flag_at_spec (v : alloc.vec.Vec Bool) (i : Std.Usize) :
    index.flag_at v i ⦃ r => r = v.val.getD i.val false ⦄ := by
  unfold index.flag_at
  dsimp only
  split
  · step*; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac : i.val < v.val.length), *]
  · simp only [WP.spec_ok]; rw [List.getD_eq_default]; scalar_tac

theorem take8_vbytes (s : alloc.vec.Vec Std.U8) (o m : Nat) (h : 8 ≤ m) :
    (vbytes s o m).take 8 = vbytes s o 8 := by
  simp only [vbytes, ← List.map_take, List.take_take, Nat.min_eq_left h]

/-- `fingerprint` on a range in `s` is `fpOf` of its bytes. -/
@[step]
theorem fingerprint_spec (s : alloc.vec.Vec Std.U8) (o n : Std.Usize) (h : o.val + n.val ≤ s.length) :
    index.fingerprint s o n ⦃ q => q.val = (fpOf (vbytes s o.val n.val)).toNat ⦄ := by
  unfold index.fingerprint
  have hl : (vbytes s o.val n.val).length = n.val := by simp [vbytes]; scalar_tac
  split
  · rename_i h8
    simp only [show o ≤ alloc.vec.Vec.len s by scalar_tac, ↓reduceIte]
    step as ⟨d, hd⟩
    rw [ite_eq_left (by scalar_tac)]
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨r, hr, _⟩
    simp only [fpOf, hl, show 8 ≤ n.val by scalar_tac, ↓reduceIte]
    rw [drop_vbytes, show n.val - (n.val - 8) = 8 by scalar_tac,
      show o.val + (n.val - 8) = i4.val by scalar_tac, ← readU64_vbytes _ _ (by scalar_tac),
      ← toU64_toNat, ← hr (by scalar_tac)]
  · simp only [WP.spec_ok, fpOf, hl]
    rw [ite_eq_right (by scalar_tac)]; rfl

theorem vbytes_length (s : alloc.vec.Vec Std.U8) (o n : Nat) (h : o + n ≤ s.length) :
    (vbytes s o n).length = n := by simp [vbytes]; scalar_tac

theorem words_vbytes (s : alloc.vec.Vec Std.U8) (o m : Nat) (h : o + m ≤ s.length) (h8 : 8 ≤ m) :
    words (vbytes s o m) = w64 (vbytes s o 8) :: words (vbytes s (o + 8) (m - 8)) := by
  rw [words.eq_1, vbytes_length s o m h, ite_eq_left h8, take8_vbytes s o m h8, drop_vbytes]

theorem words_vbytes_lt (s : alloc.vec.Vec Std.U8) (o m : Nat) (h : o + m ≤ s.length) (h8 : m < 8) :
    words (vbytes s o m) = [] := by
  rw [words.eq_1, vbytes_length s o m h, ite_eq_right (by omega)]

theorem words_cmp_loop_spec (s1 : alloc.vec.Vec Std.U8) (o1 : Std.Usize) (s2 : alloc.vec.Vec Std.U8)
    (o2 n i : Std.Usize) (h1 : o1.val + n.val ≤ s1.length) (h2 : o2.val + n.val ≤ s2.length)
    (hi : i.val ≤ n.val) :
    index.words_cmp_loop s1 o1 s2 o2 n i ⦃ r =>
      r.val = cmpN ((words (vbytes s1 (o1.val + i.val) (n.val - i.val))).map UInt64.toNat)
        ((words (vbytes s2 (o2.val + i.val) (n.val - i.val))).map UInt64.toNat) ⦄ := by
  rw [index.words_cmp_loop.eq_1]
  step as ⟨d, hd⟩
  split
  · rename_i h8
    step as ⟨j1, hj1⟩
    step as ⟨x, hx, _⟩
    step as ⟨j2, hj2⟩
    step as ⟨y, hy, _⟩
    rw [words_vbytes s1 _ _ (by scalar_tac) (by scalar_tac), words_vbytes s2 _ _ (by scalar_tac) (by scalar_tac)]
    simp only [List.map_cons, cmpN_cons]
    have ex : (w64 (vbytes s1 (o1.val + i.val) 8)).toNat = x.val := by
      rw [← readU64_vbytes _ _ (by scalar_tac), ← toU64_toNat, hx (by scalar_tac), hj1]
    have ey : (w64 (vbytes s2 (o2.val + i.val) 8)).toNat = y.val := by
      rw [← readU64_vbytes _ _ (by scalar_tac), ← toU64_toNat, hy (by scalar_tac), hj2]
    rw [ex, ey]
    split
    · rename_i hxy; simp only [WP.spec_ok]; rw [ite_eq_left (by scalar_tac)]; rfl
    split
    · rename_i hxy hyx; simp only [WP.spec_ok]; rw [ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac)]; rfl
    rename_i hxy hyx
    rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
    step as ⟨i4, hi4⟩
    apply WP.spec_mono (words_cmp_loop_spec s1 o1 s2 o2 n i4 h1 h2 (by scalar_tac))
    intro r hr
    rw [hr, hi4]
    simp only [Nat.add_assoc, Nat.sub_sub]
  · rename_i h8
    rw [words_vbytes_lt s1 _ _ (by scalar_tac) (by scalar_tac), words_vbytes_lt s2 _ _ (by scalar_tac) (by scalar_tac)]
    simp [cmpN_nil]
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- `words_cmp` on two ranges of `n ≥ 8` bytes compares their full words. -/
@[step]
theorem words_cmp_spec (s1 : alloc.vec.Vec Std.U8) (o1 : Std.Usize) (s2 : alloc.vec.Vec Std.U8)
    (o2 n : Std.Usize) (h1 : o1.val + n.val ≤ s1.length) (h2 : o2.val + n.val ≤ s2.length)
    (h8 : 8 ≤ n.val) :
    index.words_cmp s1 o1 s2 o2 n ⦃ r =>
      r.val = cmpN ((words (vbytes s1 o1.val n.val)).map UInt64.toNat)
        ((words (vbytes s2 o2.val n.val)).map UInt64.toNat) ⦄ := by
  unfold index.words_cmp
  rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
  step as ⟨d1, hd1⟩
  rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
  step as ⟨d2, hd2⟩
  rw [ite_eq_right (by scalar_tac)]
  apply WP.spec_mono (words_cmp_loop_spec s1 o1 s2 o2 n 0#usize h1 h2 (by scalar_tac))
  intro r hr
  simpa using hr

/-! ### The entries of an index -/

section Entries
variable (ix : index.SortedIndex)

/-- The number of entries. -/
def N : Nat := ix.has_data.length
/-- The start offset of key `i` in `keys`. -/
def st (i : Nat) : Nat := (ix.starts.val.getD i 0#u32).val
/-- The length of key `i`. -/
def klen (i : Nat) : Nat := st ix (i + 1) - st ix i
/-- The bytes of key `i`. -/
def kb (i : Nat) : List UInt8 := vbytes ix.keys (st ix i) (klen ix i)
/-- The stored fingerprint of entry `i`. -/
def fp (i : Nat) : Nat := (ix.fps.val.getD i 0#u64).val
/-- The ancestor run of entry `i`: `ancs[ast i..ast (i+1)]`. -/
def ast (i : Nat) : Nat := (ix.anc_start.val.getD i 0#u32).val
/-- The ancestor id at position `j` of `ancs`. -/
def anc (j : Nat) : Nat := (ix.ancs.val.getD j 0#u32).val
/-- Does entry `i` have entity data? -/
def hasData (i : Nat) : Bool := ix.has_data.val.getD i false

end Entries

theorem toU32_lt (x : Std.U32) : x.val < 2^32 := by scalar_tac

@[step]
theorem key_spec (ix : index.SortedIndex) (i : Std.Usize) (hi : i.val + 1 < 2^32) :
    index.SortedIndex.key ix i ⦃ r => r.1.val = st ix i.val ∧ r.2.val = klen ix i.val ⦄ := by
  unfold index.SortedIndex.key
  step as ⟨a1, ha1⟩
  step as ⟨a, ha⟩
  step as ⟨i2, hi2⟩
  step as ⟨b1, hb1⟩
  step as ⟨b, hb⟩
  have ea : a.val = st ix i.val := by simp only [st, ← ha1]; scalar_tac
  have eb : b.val = st ix (i.val + 1) := by simp only [st, ← hi2, ← hb1]; scalar_tac
  split
  · step as ⟨d, hd⟩
    simp only [klen]
    exact ⟨ea, by scalar_tac⟩
  · simp only [WP.spec_ok, klen]
    exact ⟨ea, by scalar_tac⟩

/-- `cmp_at` compares the key views of entry `i` and of the query bytes. -/
@[step]
theorem cmp_at_spec (ix : index.SortedIndex) (i : Std.Usize) (q : Std.U64)
    (s : alloc.vec.Vec Std.U8) (o n : Std.Usize) (hi : i.val + 1 < 2^32)
    (hk : st ix i.val + klen ix i.val ≤ ix.keys.length)
    (hf : fp ix i.val = (fpOf (kb ix i.val)).toNat)
    (hq : o.val + n.val ≤ s.length) (hq8 : 8 ≤ n.val)
    (hqf : q.val = (fpOf (vbytes s o.val n.val)).toNat) :
    index.SortedIndex.cmp_at ix i q s o n ⦃ r =>
      r.val = cmpN (kview (kb ix i.val)) (kview (vbytes s o.val n.val)) ⦄ := by
  unfold index.SortedIndex.cmp_at
  have hkl : (kb ix i.val).length = klen ix i.val := vbytes_length _ _ _ hk
  have hql : (vbytes s o.val n.val).length = n.val := vbytes_length _ _ _ hq
  step as ⟨f, hf'⟩
  have ef : f.val = (fpOf (kb ix i.val)).toNat := by rw [← hf, fp, hf']
  simp only [kview, cmpN_cons, hkl, hql, ← ef, ← hqf]
  split
  · simp only [WP.spec_ok]; rw [ite_eq_left (by scalar_tac)]; rfl
  split
  · simp only [WP.spec_ok]; rw [ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac)]; rfl
  rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
  step as ⟨p, m, hp, hm⟩
  split
  · simp only [WP.spec_ok]; rw [ite_eq_left (by scalar_tac)]; rfl
  split
  · simp only [WP.spec_ok]; rw [ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac)]; rfl
  rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
  have hmn : m.val = n.val := by scalar_tac
  step with words_cmp_spec ix.keys p s o n (by rw [hp, ← hmn, hm]; exact hk) hq hq8 as ⟨r, hr⟩
  rw [hr]
  simp only [kb, ← hp, ← hm, hmn]

/-! ### The invariant `check` decides -/

/-- The invariant of an index (`SortedIndex::check`): fewer than `u32::MAX` entries; `fps`,
    `attrs`, `tags` have one element per entry, `starts` and `anc_start` one more; both are
    non-decreasing and end within `keys` and `ancs`; every key has at least 8 bytes and its
    fingerprint is stored in `fps`; the keys are strictly increasing in the key order (`kview`);
    every ancestor run is strictly increasing, of ids of entries. -/
structure IxOK (ix : index.SortedIndex) : Prop where
  small : N ix + 1 < 2^32
  fps_len : ix.fps.length = N ix
  attrs_len : ix.attrs.length = N ix
  tags_len : ix.tags.length = N ix
  starts_len : ix.starts.length = N ix + 1
  starts_mono : ∀ i < N ix, st ix i ≤ st ix (i + 1)
  starts_end : st ix (N ix) ≤ ix.keys.length
  ast_len : ix.anc_start.length = N ix + 1
  ast_mono : ∀ i < N ix, ast ix i ≤ ast ix (i + 1)
  ast_end : ast ix (N ix) ≤ ix.ancs.length
  key8 : ∀ i < N ix, 8 ≤ klen ix i
  fp_ok : ∀ i < N ix, fp ix i = (fpOf (kb ix i)).toNat
  sorted : ∀ i, 0 < i → i < N ix → kview (kb ix (i - 1)) < kview (kb ix i)
  ancs_ok : ∀ i < N ix, ∀ j, ast ix i ≤ j → j < ast ix (i + 1) →
    anc ix j < N ix ∧ (ast ix i < j → anc ix (j - 1) < anc ix j)

/-- Key `i` is in `keys` when `starts` is non-decreasing and ends within `keys`. -/
theorem key_in_of {ix : index.SortedIndex} (hm : ∀ i < N ix, st ix i ≤ st ix (i + 1))
    (he : st ix (N ix) ≤ ix.keys.length) {i : Nat} (hi : i < N ix) :
    st ix i + klen ix i ≤ ix.keys.length := by
  have hle : ∀ j, i + 1 ≤ j → j ≤ N ix → st ix (i + 1) ≤ st ix j := by
    intro j h1 h2
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · rw [e]
      · exact le_trans (ih (by omega) (by omega)) (hm j (by omega))
  have := hm i hi
  have := hle (N ix) (by omega) (le_refl _)
  simp only [klen]; omega

section Inv
variable {ix : index.SortedIndex} (h : IxOK ix)
include h

theorem IxOK.key_in {i : Nat} (hi : i < N ix) : st ix i + klen ix i ≤ ix.keys.length :=
  key_in_of h.starts_mono h.starts_end hi

theorem IxOK.kb_length {i : Nat} (hi : i < N ix) : (kb ix i).length = klen ix i :=
  vbytes_length _ _ _ (h.key_in hi)

theorem IxOK.lt_of_lt {i j : Nat} (hij : i < j) (hj : j < N ix) :
    kview (kb ix i) < kview (kb ix j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hs := h.sorted (j + 1) (by omega) hj
    simp only [Nat.add_sub_cancel] at hs
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with e | e
    · rw [e]; exact hs
    · exact List.lt_trans (ih e (by omega)) hs

theorem IxOK.ast_le {i j : Nat} (hij : i ≤ j) (hj : j ≤ N ix) : ast ix i ≤ ast ix j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with e | e
    · rw [e]
    · exact le_trans (ih (by omega) (by omega)) (h.ast_mono j (by omega))

theorem IxOK.run_in {i : Nat} (hi : i < N ix) : ast ix (i + 1) ≤ ix.ancs.length :=
  le_trans (h.ast_le (by omega) (le_refl _)) h.ast_end

theorem IxOK.anc_lt_of_lt {i : Nat} (hi : i < N ix) {j j' : Nat} (hj : ast ix i ≤ j) (hjj : j < j')
    (hj' : j' < ast ix (i + 1)) : anc ix j < anc ix j' := by
  induction j' with
  | zero => omega
  | succ j' ih =>
    have hs := (h.ancs_ok i hi (j' + 1) (by omega) hj').2 (by omega)
    simp only [Nat.add_sub_cancel] at hs
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hjj) with e | e
    · rw [e]; exact hs
    · exact lt_trans (ih e (by omega)) hs

/-- The keys of an ancestor run are increasing. -/
theorem IxOK.anc_kview_lt {i : Nat} (hi : i < N ix) {j j' : Nat} (hj : ast ix i ≤ j) (hjj : j < j')
    (hj' : j' < ast ix (i + 1)) : kview (kb ix (anc ix j)) < kview (kb ix (anc ix j')) :=
  h.lt_of_lt (h.anc_lt_of_lt hi hj hjj hj') (h.ancs_ok i hi j' (by omega) hj').1

end Inv

/-! ### Binary search -/

theorem kview_ne {a b : List UInt8} (h : kview a < kview b) : a ≠ b := by
  rintro rfl; exact List.lt_irrefl _ h

/-- The search of `find` between `lo` and `hi`: every key below `lo` is smaller than the query,
    every key from `hi` greater. It returns the position of the query's key, or `none` when no
    key is the query. -/
theorem find_loop_spec (ix : index.SortedIndex) (h : IxOK ix) (s : alloc.vec.Vec Std.U8)
    (o n : Std.Usize) (hq : o.val + n.val ≤ s.length) (hq8 : 8 ≤ n.val) (q : Std.U64)
    (hqf : q.val = (fpOf (vbytes s o.val n.val)).toNat) (lo hi : Std.Usize) (hhi : hi.val ≤ N ix)
    (hL : ∀ j < lo.val, kview (kb ix j) < kview (vbytes s o.val n.val))
    (hR : ∀ j, hi.val ≤ j → j < N ix → kview (vbytes s o.val n.val) < kview (kb ix j)) :
    index.SortedIndex.find_loop ix.keys ix.starts ix.fps ix.has_data ix.attrs ix.tags
      ix.anc_start ix.ancs s o n q lo hi ⦃ r =>
      match r with
      | some id => id.val < N ix ∧ kb ix id.val = vbytes s o.val n.val
      | none => ∀ j < N ix, kb ix j ≠ vbytes s o.val n.val ⦄ := by
  rw [index.SortedIndex.find_loop.eq_1]
  split
  · rename_i hlt
    step as ⟨d, hd⟩
    step as ⟨d2, hd2⟩
    step as ⟨mid, hmid⟩
    have hm1 : lo.val ≤ mid.val := by scalar_tac
    have hm2 : mid.val < hi.val := by scalar_tac
    have hmN : mid.val < N ix := by omega
    step with cmp_at_spec ix mid q s o n (by have := h.small; omega) (h.key_in hmN)
      (h.fp_ok _ hmN) hq hq8 hqf as ⟨c, hc⟩
    split
    · rename_i hc1
      have he : kview (kb ix mid.val) = kview (vbytes s o.val n.val) :=
        cmpN_eq_one.mp (by rw [← hc, hc1]; rfl)
      have he' := kview_inj (by rw [h.kb_length hmN]; exact h.key8 _ hmN) he
      step as ⟨r, hr⟩
      have : r.val = mid.val := by have := h.small; scalar_tac
      rw [this]; exact ⟨hmN, he'⟩
    split
    · rename_i _ hc0
      have hlt' : kview (kb ix mid.val) < kview (vbytes s o.val n.val) :=
        cmpN_eq_zero.mp (by rw [← hc, hc0]; rfl)
      step as ⟨lo1, hlo1⟩
      apply find_loop_spec ix h s o n hq hq8 q hqf lo1 hi hhi _ hR
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (hlo1 ▸ hj)) with e | e
      · rw [e]; exact hlt'
      · exact List.lt_trans (h.lt_of_lt e hmN) hlt'
    split
    · rename_i _ _ hc2
      have hgt : kview (vbytes s o.val n.val) < kview (kb ix mid.val) :=
        cmpN_eq_two.mp (by rw [← hc, hc2]; rfl)
      apply find_loop_spec ix h s o n hq hq8 q hqf lo mid (by omega) hL
      intro j hj hjN
      rcases Nat.eq_or_lt_of_le hj with e | e
      · rw [← e]; exact hgt
      · exact List.lt_trans hgt (h.lt_of_lt e hjN)
    · rename_i hc1 hc0 hc2
      exfalso
      have := cmpN_lt (kview (kb ix mid.val)) (kview (vbytes s o.val n.val))
      have : c.val ≠ 0 := fun e => hc0 (by scalar_tac)
      have : c.val ≠ 1 := fun e => hc1 (by scalar_tac)
      have : c.val ≠ 2 := fun e => hc2 (by scalar_tac)
      omega
  · rename_i hge
    simp only [WP.spec_ok]
    intro j hj
    by_cases hjl : j < lo.val
    · exact (kview_ne (hL j hjl))
    · exact (kview_ne (hR j (by scalar_tac) hj)).symm
termination_by hi.val - lo.val
decreasing_by all_goals scalar_decr_tac

/-- The search of `anc_find` in the ancestor run of entry `i`, between `lo` and `hi`. -/
theorem anc_find_loop_spec (ix : index.SortedIndex) (h : IxOK ix) (i : Nat) (hi : i < N ix)
    (s : alloc.vec.Vec Std.U8)
    (o n : Std.Usize) (hq : o.val + n.val ≤ s.length) (hq8 : 8 ≤ n.val) (q : Std.U64)
    (hqf : q.val = (fpOf (vbytes s o.val n.val)).toNat) (lo hi' : Std.Usize)
    (hlo : ast ix i ≤ lo.val) (hhi : hi'.val ≤ ast ix (i + 1))
    (hL : ∀ j, ast ix i ≤ j → j < lo.val → kview (kb ix (anc ix j)) < kview (vbytes s o.val n.val))
    (hR : ∀ j, hi'.val ≤ j → j < ast ix (i + 1) →
      kview (vbytes s o.val n.val) < kview (kb ix (anc ix j))) :
    index.SortedIndex.anc_find_loop ix.keys ix.starts ix.fps ix.has_data ix.attrs ix.tags
      ix.anc_start ix.ancs s o n q lo hi' ⦃ r =>
      r = true ↔ ∃ j, ast ix i ≤ j ∧ j < ast ix (i + 1) ∧ kb ix (anc ix j) = vbytes s o.val n.val ⦄ := by
  rw [index.SortedIndex.anc_find_loop.eq_1]
  have hrun := h.run_in hi
  split
  · rename_i hlt
    step as ⟨d, hd⟩
    step as ⟨d2, hd2⟩
    step as ⟨mid, hmid⟩
    have hm1 : lo.val ≤ mid.val := by scalar_tac
    have hm2 : mid.val < hi'.val := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    have hok := h.ancs_ok i hi mid.val (by omega) (by omega)
    have ea : a'.val = anc ix mid.val := by
      simp only [anc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac : mid.val < ix.ancs.val.length),
        Option.getD_some, ha', ha]
      scalar_tac
    have haN : a'.val < N ix := ea ▸ hok.1
    step with cmp_at_spec ix a' q s o n (by have := h.small; omega) (h.key_in haN)
      (h.fp_ok _ haN) hq hq8 hqf as ⟨c, hc⟩
    rw [ea] at hc haN
    split
    · rename_i hc1
      have he : kview (kb ix (anc ix mid.val)) = kview (vbytes s o.val n.val) :=
        cmpN_eq_one.mp (by rw [← hc, hc1]; rfl)
      have he' := kview_inj (by rw [h.kb_length haN]; exact h.key8 _ haN) he
      simp only [WP.spec_ok, true_iff]
      exact ⟨mid.val, by omega, by omega, he'⟩
    split
    · rename_i _ hc0
      have hlt' : kview (kb ix (anc ix mid.val)) < kview (vbytes s o.val n.val) :=
        cmpN_eq_zero.mp (by rw [← hc, hc0]; rfl)
      step as ⟨lo1, hlo1⟩
      apply anc_find_loop_spec ix h i hi s o n hq hq8 q hqf lo1 hi' (by omega) hhi _ hR
      intro j hj1 hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (hlo1 ▸ hj)) with e | e
      · rw [e]; exact hlt'
      · exact List.lt_trans (h.anc_kview_lt hi hj1 e (by omega)) hlt'
    split
    · rename_i _ _ hc2
      have hgt : kview (vbytes s o.val n.val) < kview (kb ix (anc ix mid.val)) :=
        cmpN_eq_two.mp (by rw [← hc, hc2]; rfl)
      apply anc_find_loop_spec ix h i hi s o n hq hq8 q hqf lo mid hlo (by omega) hL
      intro j hj hjN
      rcases Nat.eq_or_lt_of_le hj with e | e
      · rw [← e]; exact hgt
      · exact List.lt_trans hgt (h.anc_kview_lt hi (by omega) e hjN)
    · rename_i hc1 hc0 hc2
      exfalso
      have := cmpN_lt (kview (kb ix (anc ix mid.val))) (kview (vbytes s o.val n.val))
      have : c.val ≠ 0 := fun e => hc0 (by scalar_tac)
      have : c.val ≠ 1 := fun e => hc1 (by scalar_tac)
      have : c.val ≠ 2 := fun e => hc2 (by scalar_tac)
      omega
  · rename_i hge
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj1 hj2
    by_cases hjl : j < lo.val
    · exact (kview_ne (hL j hj1 hjl))
    · exact (kview_ne (hR j (by scalar_tac) hj2)).symm
termination_by hi'.val - lo.val
decreasing_by all_goals scalar_decr_tac

/-! ### The lookups -/

/-- The bytes `s[o..o+n]` the lookups search for. -/
abbrev qb (s : alloc.vec.Vec Std.U8) (o n : Std.Usize) : List UInt8 := vbytes s o.val n.val

/-- `find` returns the position of the entry with the query's key bytes, or `none`. -/
theorem find_spec (ix : index.SortedIndex) (h : IxOK ix) (s : alloc.vec.Vec Std.U8)
    (o n : Std.Usize) (hq : o.val + n.val ≤ s.length) (hq8 : 8 ≤ n.val) :
    index.SortedIndex.find ix s o n ⦃ r =>
      match r with
      | some id => id.val < N ix ∧ kb ix id.val = qb s o n
      | none => ∀ j < N ix, kb ix j ≠ qb s o n ⦄ := by
  unfold index.SortedIndex.find
  step as ⟨q, hq'⟩
  step as ⟨m, hm⟩
  have hsm := h.small
  have hm' : m.val = 2^32 - 1 := by
    have : core.num.U32.MAX.val = 2^32 - 1 := by simp [core.num.U32.MAX, U32.rMax]
    rw [hm]; scalar_tac
  have hl : (alloc.vec.Vec.len ix.has_data).val = N ix := by simp [N]
  rw [ite_eq_left (by scalar_tac)]
  simp only [bind_ok]
  apply find_loop_spec ix h s o n hq hq8 q hq' 0#usize _ (by scalar_tac)
  · intro j hj; simp at hj
  · intro j hj hjN; omega

/-- `entity`: the id of the entry with the query's key bytes when it has entity data, `none`
    when no entry with data has them. -/
theorem entity_spec (ix : index.SortedIndex) (h : IxOK ix) (a : Std.U32) (s : alloc.vec.Vec Std.U8)
    (o n : Std.Usize) (hq : o.val + n.val ≤ s.length) (hq8 : 8 ≤ n.val) :
    index.SortedIndex.Insts.Cedarx_kernelExecEntities.entity ix a s o n ⦃ r =>
      match r with
      | some id => id.val < N ix ∧ kb ix id.val = qb s o n ∧ hasData ix id.val = true
      | none => ∀ j < N ix, kb ix j = qb s o n → hasData ix j = false ⦄ := by
  unfold index.SortedIndex.Insts.Cedarx_kernelExecEntities.entity
  step with find_spec ix h s o n hq hq8 as ⟨r, hr⟩
  cases r with
  | none =>
    simp only [WP.spec_ok]
    intro j hj e; exact absurd e (hr j hj)
  | some id =>
    obtain ⟨hid, hk⟩ := hr
    simp only
    step as ⟨i1, hi1⟩
    step as ⟨b, hb⟩
    have e : b = hasData ix id.val := by rw [hb, hasData]; congr 1; scalar_tac
    split
    · simp only [WP.spec_ok]; exact ⟨hid, hk, by rwa [← e]⟩
    · simp only [WP.spec_ok]
      intro j hj hkj
      have : j = id.val := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hl | hl
        · exact kview_ne (h.lt_of_lt hl hid) (hkj.trans hk.symm)
        · exact kview_ne (h.lt_of_lt hl hj) (hk.trans hkj.symm)
      subst this
      rw [← e]; exact Bool.eq_false_iff.mpr ‹¬b = true›

/-- `find_hint` has the specification of `find`, whatever the hint: a hint whose key bytes are
    the query's is the entry `find` would return (the entries are strictly increasing, so there
    is no other), and any other hint falls back to `find`. -/
theorem find_hint_spec (ix : index.SortedIndex) (h : IxOK ix) (hint : Std.U32)
    (s : alloc.vec.Vec Std.U8) (o n : Std.Usize) (hq : o.val + n.val ≤ s.length)
    (hq8 : 8 ≤ n.val) :
    index.SortedIndex.find_hint ix hint s o n ⦃ r =>
      match r with
      | some id => id.val < N ix ∧ kb ix id.val = qb s o n
      | none => ∀ j < N ix, kb ix j ≠ qb s o n ⦄ := by
  unfold index.SortedIndex.find_hint
  simp only [lift, bind_ok]
  split
  · rename_i hlt
    have hv : (UScalar.cast .Usize hint : Std.Usize).val = hint.val := U32.cast_Usize_val_eq hint
    have hN : hint.val < N ix := by
      simp only [N]; simp only [alloc.vec.Vec.len] at hlt; scalar_tac
    step as ⟨q, hq'⟩
    have hsm := h.small
    step with cmp_at_spec ix (UScalar.cast .Usize hint) q s o n (by omega)
      (by rw [hv]; exact h.key_in hN) (by rw [hv]; exact h.fp_ok _ hN) hq hq8 hq' as ⟨c, hc⟩
    split
    · rename_i hc1
      have he : kview (kb ix hint.val) = kview (vbytes s o.val n.val) := by
        rw [hv] at hc
        exact cmpN_eq_one.mp (by rw [← hc, hc1]; rfl)
      exact (WP.spec_ok _).mpr ⟨hN, kview_inj (by rw [h.kb_length hN]; exact h.key8 _ hN) he⟩
    · exact find_spec ix h s o n hq hq8
  · exact find_spec ix h s o n hq hq8

/-- `entity_hint` has the specification of `entity`, whatever the hint. -/
theorem entity_hint_spec (ix : index.SortedIndex) (h : IxOK ix) (hint : Std.U32)
    (s : alloc.vec.Vec Std.U8) (o n : Std.Usize) (hq : o.val + n.val ≤ s.length)
    (hq8 : 8 ≤ n.val) :
    index.SortedIndex.entity_hint ix hint s o n ⦃ r =>
      match r with
      | some id => id.val < N ix ∧ kb ix id.val = qb s o n ∧ hasData ix id.val = true
      | none => ∀ j < N ix, kb ix j = qb s o n → hasData ix j = false ⦄ := by
  unfold index.SortedIndex.entity_hint
  step with find_hint_spec ix h hint s o n hq hq8 as ⟨r, hr⟩
  cases r with
  | none =>
    simp only [WP.spec_ok]
    intro j hj e; exact absurd e (hr j hj)
  | some id =>
    obtain ⟨hid, hk⟩ := hr
    simp only [lift, bind_ok]
    step as ⟨b, hb⟩
    have e : b = hasData ix id.val := by
      rw [hb, hasData]; congr 1
      have : (UScalar.cast .Usize id : Std.Usize).val = id.val := U32.cast_Usize_val_eq id
      scalar_tac
    split
    · simp only [WP.spec_ok]; exact ⟨hid, hk, by rwa [← e]⟩
    · simp only [WP.spec_ok]
      intro j hj hkj
      have : j = id.val := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hl | hl
        · exact kview_ne (h.lt_of_lt hl hid) (hkj.trans hk.symm)
        · exact kview_ne (h.lt_of_lt hl hj) (hk.trans hkj.symm)
      subst this
      rw [← e]; exact Bool.eq_false_iff.mpr ‹¬b = true›

/-- **The hint does not change the answer.** `entity_hint` with any hint returns what the
    `Entities` instance's `entity` returns (for any address). This is the fact that makes the
    table of hints of `cedarx::store::Hinted` untrusted. -/
theorem entity_hint_eq (ix : index.SortedIndex) (h : IxOK ix) (hint a : Std.U32)
    (s : alloc.vec.Vec Std.U8) (o n : Std.Usize) (hq : o.val + n.val ≤ s.length)
    (hq8 : 8 ≤ n.val) :
    ∃ r, index.SortedIndex.entity_hint ix hint s o n = ok r ∧
      index.SortedIndex.Insts.Cedarx_kernelExecEntities.entity ix a s o n = ok r := by
  obtain ⟨r, hr, hP⟩ := of_spec (entity_spec ix h a s o n hq hq8)
  obtain ⟨r', hr', hP'⟩ := of_spec (entity_hint_spec ix h hint s o n hq hq8)
  have key : ∀ i j : Nat, i < N ix → j < N ix → kb ix i = kb ix j → i = j := by
    intro i j hi hj hk
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · exact kview_ne (h.lt_of_lt hl hj) hk
    · exact kview_ne (h.lt_of_lt hl hi) hk.symm
  have : r = r' := by
    cases r with
    | none =>
      cases r' with
      | none => rfl
      | some id' =>
        obtain ⟨hid, hk, hd⟩ := hP'
        have := hP id'.val hid hk
        rw [hd] at this; exact absurd this (by simp)
    | some id =>
      cases r' with
      | none =>
        obtain ⟨hid, hk, hd⟩ := hP
        have := hP' id.val hid hk
        rw [hd] at this; exact absurd this (by simp)
      | some id' =>
        obtain ⟨hid, hk, -⟩ := hP
        obtain ⟨hid', hk', -⟩ := hP'
        have := key _ _ hid hid' (hk.trans hk'.symm)
        congr 1; apply UScalar.eq_of_val_eq; exact this
  subst this
  exact ⟨r, hr', hr⟩

/-- `is_ancestor` on entry `id`: is the query's key the key of an id of its ancestor run? -/
theorem is_ancestor_spec (ix : index.SortedIndex) (h : IxOK ix) (id : Std.U32) (hid : id.val < N ix)
    (s : alloc.vec.Vec Std.U8) (o n : Std.Usize) (hq : o.val + n.val ≤ s.length) (hq8 : 8 ≤ n.val) :
    index.SortedIndex.Insts.Cedarx_kernelExecEntities.is_ancestor ix id s o n ⦃ b =>
      b = true ↔ ∃ j, ast ix id.val ≤ j ∧ j < ast ix (id.val + 1) ∧ kb ix (anc ix j) = qb s o n ⦄ := by
  unfold index.SortedIndex.Insts.Cedarx_kernelExecEntities.is_ancestor index.SortedIndex.anc_find
  have hsm := h.small
  have hrun := h.run_in hid
  step as ⟨i, hi⟩
  step as ⟨a1, ha1⟩
  step as ⟨lo0, hlo0⟩
  step as ⟨i2, hi2⟩
  step as ⟨b1, hb1⟩
  step as ⟨hi0, hhi0⟩
  step as ⟨q, hq'⟩
  have ei : i.val = id.val := by scalar_tac
  have ei2 : i2.val = id.val + 1 := by scalar_tac
  have elo : lo0.val = ast ix id.val := by simp only [ast, hlo0, ha1, ei]; scalar_tac
  have ehi : hi0.val = ast ix (id.val + 1) := by simp only [ast, hhi0, hb1, ei2]; scalar_tac
  rw [ite_eq_left (by simp only [alloc.vec.Vec.len]; scalar_tac)]
  simp only [bind_ok]
  apply anc_find_loop_spec ix h id.val hid s o n hq hq8 q hq' lo0 hi0 (by omega) (by omega)
  · intro j hj1 hj2; omega
  · intro j hj1 hj2; omega

theorem attrs_spec (ix : index.SortedIndex) (id : Std.U32) :
    index.SortedIndex.Insts.Cedarx_kernelExecEntities.attrs ix id ⦃ r =>
      r = ix.attrs.val.getD id.val 0#u32 ⦄ := by
  unfold index.SortedIndex.Insts.Cedarx_kernelExecEntities.attrs
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [hr]; congr 1; scalar_tac

theorem tags_spec (ix : index.SortedIndex) (id : Std.U32) :
    index.SortedIndex.Insts.Cedarx_kernelExecEntities.tags ix id ⦃ r =>
      r = ix.tags.val.getD id.val 0#u32 ⦄ := by
  unfold index.SortedIndex.Insts.Cedarx_kernelExecEntities.tags
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [hr]; congr 1; scalar_tac

/-! ### The index part of the store hypothesis -/

/-- The `Entities` instance of `SortedIndex` (`impl Entities for SortedIndex`). -/
abbrev EI : exec.Entities index.SortedIndex := index.SortedIndex.Insts.Cedarx_kernelExecEntities

/-- The key bytes of a UID (`uid_key`). -/
abbrev ukb (u : EntityUID) : List UInt8 := uidKeyBytes (encName u.ty) u.eid

theorem ukb_length (u : EntityUID) : 8 ≤ (ukb u).length := by
  simp only [ukb, uidKeyBytes, List.length_append, le32_length]; omega

theorem keyAt_bounds {s : alloc.vec.Vec Std.U8} {o n : Std.Usize} {u : EntityUID}
    (h : KeyAt s o n u) : o.val + n.val ≤ s.length ∧ 8 ≤ n.val := by
  refine ⟨h.1, ?_⟩
  have := ukb_length u
  simp only [ukb] at this
  rw [← h.2, vbytes_length _ _ _ h.1] at this
  exact this

/-- The entries of `ix` are the Cedar entities `es`, packed as in `Pack.IndexR` (`ds[k]` is an
    entity of `es`, its attributes and tags packed at `addrs[k]`): every entity of `es` has an
    entry with data, with its key bytes; an entry with data whose key bytes are those of a UID
    `u` is the entity `ds[k] = es[u]`, its `attrs` and `tags` are `addrs[k]`, and the UIDs whose
    key bytes are those of the entries of its ancestor run are the ancestors of `ds[k]`. This
    is what `Store::new` (`src/store.rs`) computes; this file does not prove it. -/
structure IndexSem (ix : index.SortedIndex) (es : Entities) (ds : List EntityData)
    (addrs : List (Std.U32 × Std.U32)) : Prop where
  complete : ∀ u d, es.find? u = some d → ∃ i < N ix, kb ix i = ukb u ∧ hasData ix i = true
  sound : ∀ i < N ix, hasData ix i = true → ∀ u, kb ix i = ukb u →
    ∃ k, ∃ (hk : k < ds.length) (hk' : k < addrs.length), es.find? u = some ds[k] ∧
      ix.attrs.val.getD i 0#u32 = addrs[k].1 ∧ ix.tags.val.getD i 0#u32 = addrs[k].2 ∧
      ∀ u', u' ∈ ds[k].ancestors ↔
        ∃ j, ast ix i ≤ j ∧ j < ast ix (i + 1) ∧ kb ix (anc ix j) = ukb u'

/-- An index that passes `check`'s invariant and holds the entities `es` satisfies the index
    hypothesis of `Pack.storeR_of_pack`. -/
theorem indexR_of_sem {ix : index.SortedIndex} {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} (h : IxOK ix) (hs : IndexSem ix es ds addrs) :
    Pack.IndexR EI ix es ds addrs := by
  intro u s o n hk
  obtain ⟨hq, hq8⟩ := keyAt_bounds hk
  have hqb : qb s o n = ukb u := hk.2
  obtain ⟨r, hr, hP⟩ := of_spec (entity_spec ix h 0#u32 s o n hq hq8)
  -- `entity` does not read the address.
  refine ⟨r, fun a => (show EI.entity ix a s o n = EI.entity ix 0#u32 s o n from rfl).trans hr, ?_⟩
  cases r with
  | none =>
    simp only at hP ⊢
    cases hf : es.find? u with
    | none => rfl
    | some d =>
      obtain ⟨i, hi, hki, hd⟩ := hs.complete u d hf
      rw [hP i hi (hki.trans hqb.symm)] at hd
      exact absurd hd (by simp)
  | some id =>
    obtain ⟨hid, hkid, hd⟩ := hP
    obtain ⟨k, hk1, hk2, hf, ha, ht, hanc⟩ := hs.sound id.val hid hd u (hkid.trans hqb)
    refine ⟨k, hk1, hk2, hf, ?_, ?_, ?_⟩
    · obtain ⟨a, ea, pa⟩ := of_spec (attrs_spec ix id)
      rw [show EI.attrs ix id = _ from ea, pa, ha]
    · obtain ⟨a, ea, pa⟩ := of_spec (tags_spec ix id)
      rw [show EI.tags ix id = _ from ea, pa, ht]
    · intro u' s' o' n' hk'
      obtain ⟨hq', hq8'⟩ := keyAt_bounds hk'
      have hqb' : qb s' o' n' = ukb u' := hk'.2
      obtain ⟨b, eb, pb⟩ := of_spec (is_ancestor_spec ix h id hid s' o' n' hq' hq8')
      refine ⟨b, eb, ?_⟩
      rw [pb, hanc, hqb']

/-- `Store::new` with a sorted index that passes `check` and holds the entities `es` gives the
    store hypothesis `StoreR`. -/
theorem storeR_of_index (hplat : System.Platform.numBits = 64) {ix : index.SortedIndex}
    {es : Entities} {ds : List EntityData} {st : alloc.vec.Vec Std.U32} {items} {bf stf addrs}
    (hp : Pack.PackStore 0#u32 (alloc.vec.Vec.new Std.U8) st items bf stf addrs)
    (hargs : List.Forall₂ Pack.EntArgs items ds) (h : IxOK ix) (hs : IndexSem ix es ds addrs)
    (rq li wk : alloc.vec.Vec Std.U8) :
    StoreR (Mem.ofVecs bf rq li wk) EI ix es :=
  Pack.storeR_of_pack hplat hp hargs (indexR_of_sem h hs) rq li wk

/-! ### `check` decides `IxOK` -/

theorem getD_val (v : alloc.vec.Vec Std.U32) (k : Nat) (hk : k < v.length) :
    v.val.getD k 0#u32 = v.val[k]'(by scalar_tac) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac : k < v.val.length)]

theorem runs_ok_loop_spec (v : alloc.vec.Vec Std.U32) (n mx i : Std.Usize) (hl : v.length = n.val + 1)
    (hi : i.val ≤ n.val) :
    index.runs_ok_loop v n mx i ⦃ b => b = true →
      (∀ k, i.val ≤ k → k < n.val → (v.val.getD k 0#u32).val ≤ (v.val.getD (k + 1) 0#u32).val) ∧
      (v.val.getD n.val 0#u32).val ≤ mx.val ⦄ := by
  rw [index.runs_ok_loop.eq_1]
  split
  · step as ⟨x, hx⟩
    step as ⟨i2, hi2⟩
    step as ⟨y, hy⟩
    split
    · simp
    · rename_i hxy
      apply WP.spec_mono (runs_ok_loop_spec v n mx i2 hl (by scalar_tac))
      intro b hb hbt
      obtain ⟨h1, h2⟩ := hb hbt
      refine ⟨fun k hk1 hk2 => ?_, h2⟩
      rcases Nat.eq_or_lt_of_le hk1 with e | e
      · subst e
        rw [getD_val v _ (by scalar_tac), getD_val v _ (by scalar_tac)]
        have : i2.val = i.val + 1 := by scalar_tac
        rw [hx, hy, this] at *; scalar_tac
      · exact h1 k (by scalar_tac) hk2
  · step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    simp only [decide_eq_true_eq]
    intro hle
    refine ⟨fun k hk1 hk2 => by scalar_tac, ?_⟩
    rw [getD_val v _ (by scalar_tac), ← hx]; scalar_tac
termination_by n.val - i.val
decreasing_by scalar_decr_tac

theorem runs_ok_spec (v : alloc.vec.Vec Std.U32) (n mx : Std.Usize) (hn : n.val + 1 < 2^32) :
    index.runs_ok v n mx ⦃ b => b = true → v.length = n.val + 1 ∧
      (∀ k < n.val, (v.val.getD k 0#u32).val ≤ (v.val.getD (k + 1) 0#u32).val) ∧
      (v.val.getD n.val 0#u32).val ≤ mx.val ⦄ := by
  unfold index.runs_ok
  step as ⟨n1, hn1⟩
  split
  · simp
  · rename_i hne
    have hl : v.length = n.val + 1 := by simp only [bne_iff_ne, ne_eq, not_not] at hne; scalar_tac
    apply WP.spec_mono (runs_ok_loop_spec v n mx 0#usize hl (by scalar_tac))
    intro b hb hbt
    obtain ⟨h1, h2⟩ := hb hbt
    exact ⟨hl, fun k hk => h1 k (by scalar_tac) hk, h2⟩

theorem run_sorted_loop_spec (v : alloc.vec.Vec Std.U32) (lo hi n j : Std.Usize) (hhi : hi.val ≤ v.length)
    (hj : lo.val ≤ j.val) :
    index.run_sorted_loop v lo hi n j ⦃ b => b = true →
      ∀ k, j.val ≤ k → k < hi.val → (v.val.getD k 0#u32).val < n.val ∧
        (lo.val < k → (v.val.getD (k - 1) 0#u32).val < (v.val.getD k 0#u32).val) ⦄ := by
  rw [index.run_sorted_loop.eq_1]
  split
  · step as ⟨x, hx⟩
    step as ⟨x1, hx1⟩
    split
    · simp
    · rename_i hxn
      have hcur : (v.val.getD j.val 0#u32).val < n.val := by
        rw [getD_val v _ (by scalar_tac), ← hx]; scalar_tac
      have hnext : ∀ (j1 : Std.Usize), j1.val = j.val + 1 →
          (lo.val < j.val → (v.val.getD (j.val - 1) 0#u32).val < (v.val.getD j.val 0#u32).val) →
          index.run_sorted_loop v lo hi n j1 ⦃ b => b = true →
            ∀ k, j.val ≤ k → k < hi.val → (v.val.getD k 0#u32).val < n.val ∧
              (lo.val < k → (v.val.getD (k - 1) 0#u32).val < (v.val.getD k 0#u32).val) ⦄ := by
        intro j1 hj1 hprev
        apply WP.spec_mono (run_sorted_loop_spec v lo hi n j1 hhi (by scalar_tac))
        intro b hb hbt k hk1 hk2
        rcases Nat.eq_or_lt_of_le hk1 with e | e
        · subst e; exact ⟨hcur, hprev⟩
        · exact hb hbt k (by scalar_tac) hk2
      split
      · step as ⟨j2, hj2⟩
        step as ⟨y, hy⟩
        split
        · simp
        · rename_i hgt _ hyx
          step as ⟨j1, hj1⟩
          apply hnext j1 hj1
          intro _
          rw [getD_val v _ (by scalar_tac), getD_val v _ (by scalar_tac), ← hx]
          have : j2.val = j.val - 1 := by scalar_tac
          simp only [← this, ← hy]; scalar_tac
      · rename_i hle
        step as ⟨j1, hj1⟩
        apply hnext j1 hj1
        intro hlt; exfalso; scalar_tac
  · simp only [WP.spec_ok]
    intro _ k hk1 hk2; exfalso; scalar_tac
termination_by hi.val - j.val
decreasing_by all_goals scalar_decr_tac

theorem run_sorted_spec (v : alloc.vec.Vec Std.U32) (lo hi n : Std.Usize) :
    index.run_sorted v lo hi n ⦃ b => b = true → hi.val ≤ v.length ∧
      ∀ k, lo.val ≤ k → k < hi.val → (v.val.getD k 0#u32).val < n.val ∧
        (lo.val < k → (v.val.getD (k - 1) 0#u32).val < (v.val.getD k 0#u32).val) ⦄ := by
  unfold index.run_sorted
  dsimp only
  split
  · simp
  · rename_i hle
    have hhi : hi.val ≤ v.length := by scalar_tac
    apply WP.spec_mono (run_sorted_loop_spec v lo hi n lo hhi (le_refl _))
    intro b hb hbt
    exact ⟨hhi, hb hbt⟩

/-- What `keys_sorted` checks of entry `k`: its key has at least 8 bytes, its stored fingerprint
    is that of its key, and it is greater than the key before it. -/
def KeyOK (ix : index.SortedIndex) (k : Nat) : Prop :=
  8 ≤ klen ix k ∧ fp ix k = (fpOf (kb ix k)).toNat ∧ (0 < k → kview (kb ix (k - 1)) < kview (kb ix k))

theorem keys_sorted_loop_spec (ix : index.SortedIndex) (hsm : N ix + 1 < 2^32)
    (hm : ∀ i < N ix, st ix i ≤ st ix (i + 1)) (he : st ix (N ix) ≤ ix.keys.length)
    (n i : Std.Usize) (hn : n.val = N ix)
    (hprev : 0 < i.val → i.val ≤ N ix → fp ix (i.val - 1) = (fpOf (kb ix (i.val - 1))).toNat) :
    index.SortedIndex.keys_sorted_loop ix.keys ix.starts ix.fps ix.has_data ix.attrs ix.tags
      ix.anc_start ix.ancs n i ⦃ b => b = true → ∀ k, i.val ≤ k → k < N ix → KeyOK ix k ⦄ := by
  rw [index.SortedIndex.keys_sorted_loop.eq_1]
  split
  · rename_i hin
    have hiN : i.val < N ix := by scalar_tac
    have hk := key_in_of hm he hiN
    step with key_spec ix i (by omega) as ⟨p, m, hp, hm'⟩
    split
    · simp
    rename_i h8
    have h8' : 8 ≤ m.val := by scalar_tac
    have hkb : vbytes ix.keys p.val m.val = kb ix i.val := by rw [hp, hm']; rfl
    step with fingerprint_spec ix.keys p m (by rw [hp, hm']; exact hk) as ⟨f, hf⟩
    step as ⟨g, hg⟩
    rw [hkb] at hf
    split
    · simp
    rename_i hgf
    have hfp : fp ix i.val = (fpOf (kb ix i.val)).toNat := by
      simp only [bne_iff_ne, ne_eq, not_not] at hgf
      rw [fp, ← hg, hgf, hf]
    -- the step to `i + 1`, given that entry `i` is checked
    have hnext : ∀ i1 : Std.Usize, i1.val = i.val + 1 →
        (0 < i.val → kview (kb ix (i.val - 1)) < kview (kb ix i.val)) →
        index.SortedIndex.keys_sorted_loop ix.keys ix.starts ix.fps ix.has_data ix.attrs ix.tags
          ix.anc_start ix.ancs n i1 ⦃ b => b = true → ∀ k, i.val ≤ k → k < N ix → KeyOK ix k ⦄ := by
      intro i1 hi1 hlt
      apply WP.spec_mono (keys_sorted_loop_spec ix hsm hm he n i1 hn
        (fun _ _ => by rw [hi1, Nat.add_sub_cancel]; exact hfp))
      intro b hb hbt k hk1 hk2
      rcases Nat.eq_or_lt_of_le hk1 with e | e
      · subst e
        exact ⟨by rw [← hm']; exact h8', hfp, hlt⟩
      · exact hb hbt k (by omega) hk2
    split
    · rename_i hpos
      step as ⟨i2, hi2⟩
      have hi2N : i2.val < N ix := by scalar_tac
      step with cmp_at_spec ix i2 f ix.keys p m (by omega) (key_in_of hm he hi2N)
        (by rw [hi2]; exact hprev (by scalar_tac) (by omega)) (by rw [hp, hm']; exact hk) h8'
        (by rw [hf, hkb]) as ⟨c, hc⟩
      split
      · simp
      rename_i hc0
      step as ⟨i4, hi4⟩
      apply hnext i4 hi4
      intro _
      simp only [bne_iff_ne, ne_eq, not_not] at hc0
      rw [hc0, hkb, hi2] at hc
      exact cmpN_eq_zero.mp (by rw [← hc]; rfl)
    · rename_i hz
      step as ⟨i2, hi2⟩
      apply hnext i2 hi2
      intro hpos; exfalso; scalar_tac
  · simp only [WP.spec_ok]
    intro _ k hk1 hk2; exfalso; scalar_tac
termination_by N ix - i.val
decreasing_by all_goals scalar_decr_tac

theorem ancs_sorted_loop_spec (ix : index.SortedIndex) (hsm : N ix + 1 < 2^32) (n i : Std.Usize)
    (hn : n.val = N ix) :
    index.SortedIndex.ancs_sorted_loop ix.anc_start ix.ancs n i ⦃ b => b = true →
      ∀ k, i.val ≤ k → k < N ix → ast ix (k + 1) ≤ ix.ancs.length ∧
        ∀ j, ast ix k ≤ j → j < ast ix (k + 1) →
          anc ix j < N ix ∧ (ast ix k < j → anc ix (j - 1) < anc ix j) ⦄ := by
  rw [index.SortedIndex.ancs_sorted_loop.eq_1]
  split
  · rename_i hin
    step as ⟨a, ha⟩
    step as ⟨lo, hlo⟩
    step as ⟨i2, hi2⟩
    step as ⟨b, hb⟩
    step as ⟨hi, hhi⟩
    have elo : lo.val = ast ix i.val := by simp only [ast, hlo, ha]; scalar_tac
    have ehi : hi.val = ast ix (i.val + 1) := by
      simp only [ast, hhi, hb, show i2.val = i.val + 1 by scalar_tac]; scalar_tac
    step with run_sorted_spec ix.ancs lo hi n as ⟨r, hr⟩
    split
    · rename_i hrt
      apply WP.spec_mono (ancs_sorted_loop_spec ix hsm n i2 hn)
      intro b' hb' hbt k hk1 hk2
      rcases Nat.eq_or_lt_of_le hk1 with e | e
      · subst e
        obtain ⟨h1, h2⟩ := hr hrt
        refine ⟨by rw [← ehi]; exact h1, fun j hj1 hj2 => ?_⟩
        have := h2 j (by omega) (by omega)
        rw [hn] at this
        exact ⟨this.1, fun hj => this.2 (by omega)⟩
      · exact hb' hbt k (by scalar_tac) hk2
    · simp
  · simp only [WP.spec_ok]
    intro _ k hk1 hk2; exfalso; scalar_tac
termination_by N ix - i.val
decreasing_by all_goals scalar_decr_tac

/-- `check` decides the invariant `IxOK` (one direction: `true` means it holds). -/
theorem check_spec (ix : index.SortedIndex) :
    index.SortedIndex.check ix ⦃ b => b = true → IxOK ix ⦄ := by
  unfold index.SortedIndex.check index.SortedIndex.keys_sorted index.SortedIndex.ancs_sorted
  step as ⟨m, hm⟩
  have hm' : m.val = 2^32 - 1 := by
    have : core.num.U32.MAX.val = 2^32 - 1 := by simp [core.num.U32.MAX, U32.rMax]
    rw [hm]; scalar_tac
  have hlen : (alloc.vec.Vec.len ix.has_data).val = N ix := by simp [N]
  split
  · simp
  rename_i hsm
  have hsm' : N ix + 1 < 2^32 := by scalar_tac
  split
  · simp
  split
  · simp
  split
  · simp
  rename_i ha ht hf
  step with runs_ok_spec ix.starts (alloc.vec.Vec.len ix.has_data) (alloc.vec.Vec.len ix.keys)
    (by omega) as ⟨b1, hb1⟩
  split
  · rename_i hb1t
    obtain ⟨sl, smono, send⟩ := hb1 hb1t
    step with runs_ok_spec ix.anc_start (alloc.vec.Vec.len ix.has_data) (alloc.vec.Vec.len ix.ancs)
      (by omega) as ⟨b2, hb2⟩
    split
    · rename_i hb2t
      obtain ⟨al, amono, aend⟩ := hb2 hb2t
      have hm2 : ∀ i < N ix, st ix i ≤ st ix (i + 1) := fun i hi => smono i (by omega)
      have he2 : st ix (N ix) ≤ ix.keys.length := by
        have := send; simp only [st, ← hlen]; scalar_tac
      step with keys_sorted_loop_spec ix hsm' hm2 he2 _ 0#usize hlen (by simp) as ⟨b3, hb3⟩
      split
      · rename_i hb3t
        have hko := hb3 hb3t
        apply WP.spec_mono (ancs_sorted_loop_spec ix hsm' _ 0#usize hlen)
        intro b4 hb4 hb4t
        have hao := hb4 hb4t
        exact {
          small := hsm'
          fps_len := by scalar_tac
          attrs_len := by scalar_tac
          tags_len := by scalar_tac
          starts_len := by rw [sl, hlen]
          starts_mono := hm2
          starts_end := he2
          ast_len := by rw [al, hlen]
          ast_mono := fun i hi => amono i (by omega)
          ast_end := by have := aend; simp only [ast, ← hlen]; scalar_tac
          key8 := fun i hi => (hko i (by simp) hi).1
          fp_ok := fun i hi => (hko i (by simp) hi).2.1
          sorted := fun i h0 hi => (hko i (by simp) hi).2.2 h0
          ancs_ok := fun i hi => (hao i (by simp) hi).2 }
      · simp
    · simp
  · simp

theorem ixOK_of_check {ix : index.SortedIndex} (h : index.SortedIndex.check ix = ok true) : IxOK ix := by
  obtain ⟨b, hb, hP⟩ := of_spec (check_spec ix)
  rw [h] at hb
  exact hP (ok_inj hb).symm

/-- `Store::new`: the packed attributes and tags, and an index that passed `check` and holds the
    entities `es`, give the store hypothesis `StoreR` of the VM proofs. -/
theorem storeR_of_check (hplat : System.Platform.numBits = 64) {ix : index.SortedIndex}
    {es : Entities} {ds : List EntityData} {st : alloc.vec.Vec Std.U32} {items} {bf stf addrs}
    (hp : Pack.PackStore 0#u32 (alloc.vec.Vec.new Std.U8) st items bf stf addrs)
    (hargs : List.Forall₂ Pack.EntArgs items ds) (hc : index.SortedIndex.check ix = ok true)
    (hs : IndexSem ix es ds addrs) (rq li wk : alloc.vec.Vec Std.U8) :
    StoreR (Mem.ofVecs bf rq li wk) EI ix es :=
  storeR_of_index hplat hp hargs (ixOK_of_check hc) hs rq li wk

/-! ### The index invariant without the order -/

/-- `IxOK` without `sorted`: what the overlay satisfies. -/
structure IxOK0 (ix : index.SortedIndex) : Prop where
  small : N ix + 1 < 2^32
  fps_len : ix.fps.length = N ix
  attrs_len : ix.attrs.length = N ix
  tags_len : ix.tags.length = N ix
  starts_len : ix.starts.length = N ix + 1
  starts_mono : ∀ i < N ix, st ix i ≤ st ix (i + 1)
  starts_end : st ix (N ix) ≤ ix.keys.length
  ast_len : ix.anc_start.length = N ix + 1
  ast_mono : ∀ i < N ix, ast ix i ≤ ast ix (i + 1)
  ast_end : ast ix (N ix) ≤ ix.ancs.length
  key8 : ∀ i < N ix, 8 ≤ klen ix i
  fp_ok : ∀ i < N ix, fp ix i = (fpOf (kb ix i)).toNat
  ancs_ok : ∀ i < N ix, ∀ j, ast ix i ≤ j → j < ast ix (i + 1) →
    anc ix j < N ix ∧ (ast ix i < j → anc ix (j - 1) < anc ix j)

theorem IxOK.ixOK0 {ix : index.SortedIndex} (h : IxOK ix) : IxOK0 ix :=
  ⟨h.small, h.fps_len, h.attrs_len, h.tags_len, h.starts_len, h.starts_mono, h.starts_end,
    h.ast_len, h.ast_mono, h.ast_end, h.key8, h.fp_ok, h.ancs_ok⟩

section Inv0
variable {ix : index.SortedIndex} (h : IxOK0 ix)
include h

theorem IxOK0.key_in {i : Nat} (hi : i < N ix) : st ix i + klen ix i ≤ ix.keys.length :=
  key_in_of h.starts_mono h.starts_end hi

theorem IxOK0.kb_length {i : Nat} (hi : i < N ix) : (kb ix i).length = klen ix i :=
  vbytes_length _ _ _ (h.key_in hi)

theorem IxOK0.ast_le {i j : Nat} (hij : i ≤ j) (hj : j ≤ N ix) : ast ix i ≤ ast ix j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with e | e
    · rw [e]
    · exact le_trans (ih (by omega) (by omega)) (h.ast_mono j (by omega))

theorem IxOK0.run_in {i : Nat} (hi : i < N ix) : ast ix (i + 1) ≤ ix.ancs.length :=
  le_trans (h.ast_le (by omega) (le_refl _)) h.ast_end

end Inv0

end CedarxProofs.Index
