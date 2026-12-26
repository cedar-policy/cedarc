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

import CedarxProofs.ProtoRec

/-!
# Inserting a field of a record: it succeeds on a new key

`bytes_lt` and `insert_field` (`kernel/src/proto.rs`) return, and `insert_field` returns `true`
and a list of fields whose keys are again strictly sorted, when the key of the new field is not
among those of the list.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel

namespace CedarxProofs.ProtoStrict

open CedarxProofs.ProtoWire CedarxProofs.ProtoRec

/-- The keys of the fields, as bytes. -/
def keysOf (fs : alloc.vec.Vec Fld) : List (List UInt8) := fs.val.map (fun f => kb f.1)

theorem lt_total_u8 : ∀ (a b : List UInt8), a < b ∨ a = b ∨ b < a
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl (List.nil_lt_cons _ _)
  | _ :: _, [] => Or.inr (Or.inr (List.nil_lt_cons _ _))
  | x :: xs, y :: ys => by
    rcases Nat.lt_trichotomy x.toNat y.toNat with h | h | h
    · left
      rw [List.cons_lt_cons_iff]
      left
      exact UInt8.lt_iff_toNat_lt.mpr h
    · have hxy : x = y := UInt8.toNat_inj.mp h
      subst hxy
      rcases lt_total_u8 xs ys with h2 | h2 | h2
      · left
        rw [List.cons_lt_cons_iff]
        right
        exact ⟨rfl, h2⟩
      · right; left; rw [h2]
      · right; right
        rw [List.cons_lt_cons_iff]
        right
        exact ⟨rfl, h2⟩
    · right; right
      rw [List.cons_lt_cons_iff]
      left
      exact UInt8.lt_iff_toNat_lt.mpr h

theorem bytes_lt_loop_total (a c : alloc.vec.Vec Std.U8) (n : Std.Usize) (hn1 : n.val ≤ a.length)
    (hn2 : n.val ≤ c.length) :
    ∀ (m : Nat) (i : Std.Usize), n.val - i.val ≤ m → i.val ≤ n.val →
      proto.bytes_lt_loop a c n i ⦃ _ => True ⦄ := by
  intro m
  induction m with
  | zero =>
    intro i hm hi
    unfold proto.bytes_lt_loop
    have : ¬ i < n := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ m ih =>
    intro i hm hi
    unfold proto.bytes_lt_loop
    by_cases hlt : i < n
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < n.val := hlt
      step*
    · simp only [hlt, ↓reduceIte, WP.spec_ok]

@[step]
theorem bytes_lt_total (a c : alloc.vec.Vec Std.U8) :
    proto.bytes_lt a c ⦃ r => (r = true ↔ kb a < kb c) ⦄ := by
  unfold proto.bytes_lt
  have hal : a.length = a.val.length := rfl
  have hcl : c.length = c.val.length := rfl
  by_cases hlt : alloc.vec.Vec.len a < alloc.vec.Vec.len c
  · simp only [hlt, ↓reduceIte, Std.bind_ok]
    have := bytes_lt_loop_total a c (alloc.vec.Vec.len a) (by simp [alloc.vec.Vec.len]) (by
      have : (alloc.vec.Vec.len a).val < (alloc.vec.Vec.len c).val := hlt
      simp [alloc.vec.Vec.len] at this ⊢; omega) (alloc.vec.Vec.len a).val 0#usize (by simp) (by simp)
    obtain ⟨r, hr, -⟩ := of_spec this
    rw [hr]
    simp only [WP.spec_ok]
    exact bytes_lt_ok (by unfold proto.bytes_lt; simp only [hlt, ↓reduceIte, Std.bind_ok]; exact hr)
  · simp only [hlt, ↓reduceIte, Std.bind_ok]
    have := bytes_lt_loop_total a c (alloc.vec.Vec.len c) (by
      have : ¬ (alloc.vec.Vec.len a).val < (alloc.vec.Vec.len c).val := hlt
      simp [alloc.vec.Vec.len] at this ⊢; omega) (by simp [alloc.vec.Vec.len]) (alloc.vec.Vec.len c).val 0#usize (by simp)
      (by simp)
    obtain ⟨r, hr, -⟩ := of_spec this
    rw [hr]
    simp only [WP.spec_ok]
    exact bytes_lt_ok (by unfold proto.bytes_lt; simp only [hlt, ↓reduceIte, Std.bind_ok]; exact hr)

theorem insert_field_loop_total (fs : alloc.vec.Vec Fld) (kv : Fld) :
    ∀ (m : Nat) (i : Std.Usize), i.val ≤ m → i.val ≤ fs.length →
      proto.insert_field_loop fs kv i ⦃ _ => True ⦄ := by
  intro m
  induction m with
  | zero =>
    intro i hm hi
    unfold proto.insert_field_loop
    have : ¬ i > 0#usize := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ m ih =>
    intro i hm hi
    unfold proto.insert_field_loop
    by_cases hgt : i > 0#usize
    · simp only [hgt, ↓reduceIte]
      have hgt' : 0 < i.val := by scalar_tac
      obtain ⟨v, pv⟩ := kv
      step*
    · simp only [hgt, ↓reduceIte, WP.spec_ok]

theorem pairwise_insert_keys {K : List (List UInt8)} {x : List UInt8} {j : Nat}
    (hs : K.Pairwise (· < ·)) (hj : j ≤ K.length)
    (hprev : ∀ y, 0 < j → K[j - 1]? = some y → y < x)
    (hnext : ∀ k y, j ≤ k → K[k]? = some y → x < y) :
    (K.insertIdx j x).Pairwise (· < ·) := by
  rw [insertIdx_take_drop K j x hj]
  rw [List.pairwise_append, List.pairwise_cons]
  have hdrop : ∀ y ∈ K.drop j, x < y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    simp only [List.length_drop] at hi
    rw [List.getElem_drop]
    exact hnext (j + i) _ (by omega) (List.getElem?_eq_getElem (by omega))
  have htake : ∀ y ∈ K.take j, y < x := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    simp only [List.length_take] at hi
    rw [List.getElem_take]
    have hj0 : 0 < j := by omega
    have hlast : K[j - 1] < x := hprev _ hj0 (List.getElem?_eq_getElem (by omega))
    by_cases hij : i = j - 1
    · subst hij; exact hlast
    · have : K[i] < K[j - 1] := List.pairwise_iff_getElem.mp hs i (j - 1) (by omega) (by omega) (by omega)
      exact List.lt_trans this hlast
  refine ⟨hs.sublist (List.take_sublist _ _), ⟨hdrop, hs.sublist (List.drop_sublist _ _)⟩, ?_⟩
  intro y hy z hz
  simp only [List.mem_cons] at hz
  rcases hz with rfl | hz
  · exact htake y hy
  · exact List.lt_trans (htake y hy) (hdrop z hz)

theorem push_or_insert_complete (fs : alloc.vec.Vec Fld) (kv : Fld) (i1 : Std.Usize)
    (hj : i1.val ≤ fs.val.length) (hlen : fs.val.length < Usize.max) :
    (if i1 = alloc.vec.Vec.len fs then (do
        let fs1 ← alloc.vec.Vec.push fs kv
        ok (true, fs1))
      else (do
        let fs1 ← alloc.vec.Vec.insert fs i1 kv
        ok (true, fs1))) ⦃ r => r.1 = true ∧ r.2.val = fs.val.insertIdx i1.val kv ⦄ := by
  split
  · rename_i he
    apply WP.spec_bind (alloc.vec.Vec.push_spec fs kv hlen)
    intro fs1 hfs1
    show (ok (true, fs1) : Result _) ⦃ _ ⦄
    rw [WP.spec_ok]
    refine ⟨rfl, ?_⟩
    rw [hfs1, show i1.val = fs.val.length by rw [he]; simp [alloc.vec.Vec.len], insertIdx_len]
  · rename_i he
    have : i1.val < fs.val.length := by
      have : i1.val ≠ fs.val.length := fun hh => he (UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.len, hh]))
      omega
    apply WP.spec_bind (alloc.vec.Vec.insert_spec fs i1 kv (by simpa [alloc.vec.Vec.length] using this)
      (by simpa [alloc.vec.Vec.length] using hlen))
    intro fs1 hfs1
    show (ok (true, fs1) : Result _) ⦃ _ ⦄
    rw [WP.spec_ok]
    exact ⟨rfl, hfs1⟩

theorem keysOf_insertIdx (fs : alloc.vec.Vec Fld) (fs' : alloc.vec.Vec Fld) (kv : Fld) (j : Nat)
    (hj : j ≤ fs.val.length) (h : fs'.val = fs.val.insertIdx j kv) :
    keysOf fs' = (keysOf fs).insertIdx j (kb kv.1) := by
  unfold keysOf
  rw [h, insertIdx_take_drop _ _ _ hj, insertIdx_take_drop _ _ _ (by simpa using hj)]
  simp [List.map_take, List.map_drop]

theorem insert_post (fs fs' : alloc.vec.Vec Fld) (kv : Fld) (j : Nat)
    (hs : (keysOf fs).Pairwise (· < ·)) (hj : j ≤ fs.val.length)
    (h : fs'.val = fs.val.insertIdx j kv)
    (hprev : ∀ f, 0 < j → fs.val[j - 1]? = some f → kb f.1 < kb kv.1)
    (hnext : ∀ k f, j ≤ k → fs.val[k]? = some f → kb kv.1 < kb f.1) :
    fs'.length = fs.length + 1 ∧ (keysOf fs').Pairwise (· < ·) ∧
      ∀ k, k ∈ keysOf fs' ↔ k = kb kv.1 ∨ k ∈ keysOf fs := by
  have hK := keysOf_insertIdx fs fs' kv j hj h
  have hKl : (keysOf fs).length = fs.val.length := by simp [keysOf]
  refine ⟨?_, ?_, ?_⟩
  · simp only [alloc.vec.Vec.length, h, List.length_insertIdx_of_le_length hj]
  · rw [hK]
    refine pairwise_insert_keys hs (by omega) ?_ ?_
    · intro y h0 hy
      simp only [keysOf, List.getElem?_map, Option.map_eq_some_iff] at hy
      obtain ⟨f, hf, rfl⟩ := hy
      exact hprev f h0 hf
    · intro k y hk hy
      simp only [keysOf, List.getElem?_map, Option.map_eq_some_iff] at hy
      obtain ⟨f, hf, rfl⟩ := hy
      exact hnext k f hk hf
  · intro k
    rw [hK]
    have := (perm_insertIdx' (keysOf fs) j (kb kv.1) (by omega)).mem_iff (a := k)
    rw [this]
    simp [or_comm]

theorem insert_field_complete (fs : alloc.vec.Vec Fld) (kv : Fld)
    (hs : (keysOf fs).Pairwise (· < ·)) (hnew : kb kv.1 ∉ keysOf fs)
    (hlen : fs.length + 1 ≤ Usize.max) :
    proto.insert_field fs kv ⦃ r => r.1 = true ∧ r.2.length = fs.length + 1 ∧
      (keysOf r.2).Pairwise (· < ·) ∧
      ∀ k, k ∈ keysOf r.2 ↔ k = kb kv.1 ∨ k ∈ keysOf fs ⦄ := by
  have hfl : fs.length = fs.val.length := rfl
  unfold proto.insert_field
  obtain ⟨⟨kv1, i1⟩, hl, -⟩ := of_spec (insert_field_loop_total fs kv fs.val.length
    (alloc.vec.Vec.len fs) (by simp [alloc.vec.Vec.len]) (by simp [alloc.vec.Vec.len]))
  obtain ⟨hkv, hle, hprev, hnext⟩ := insert_field_loop_ok fs kv _ kv1 i1 (by simp [alloc.vec.Vec.len]) hl
  subst hkv
  simp only [alloc.vec.Vec.len_val] at hle hnext
  simp only [hl, Std.bind_ok, uncurry_apply_pair]
  have hnext' : ∀ k f, i1.val ≤ k → fs.val[k]? = some f → kb kv1.1 < kb f.1 := by
    intro k f h1 h2
    have : k < fs.val.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at h2; cases h2
    exact hnext k f h1 (by scalar_tac) h2
  rcases kv1 with ⟨kk, pk⟩
  by_cases hpos : i1 > 0#usize
  · simp only [hpos, ↓reduceIte]
    have hpos' : 0 < i1.val := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨vp, hv, hvp⟩
    step as ⟨b, hb⟩
    have hi2l : i2.val < fs.val.length := by scalar_tac
    have hget : fs.val[i1.val - 1]? = some (vp, hv) := by
      rw [← hi2, List.getElem?_eq_getElem hi2l, ← hvp]
    have hn1 := hprev (vp, hv) hpos' hget
    have hmem : kb vp ∈ keysOf fs := by
      simp only [keysOf, List.mem_map]
      exact ⟨(vp, hv), List.mem_of_getElem? hget, rfl⟩
    have hne : kb kk ≠ kb vp := fun hh => hnew (hh ▸ hmem)
    have hbt : b = true := by
      rw [hb]
      rcases lt_total_u8 (kb vp) (kb kk) with h1 | h1 | h1
      · exact h1
      · exact absurd h1.symm hne
      · exact absurd h1 hn1
    simp only [hbt, ↓reduceIte]
    refine WP.spec_mono (push_or_insert_complete fs (kk, pk) i1 (by omega) (by omega)) ?_
    rintro r ⟨hr1, hr2⟩
    obtain ⟨p1, p2, p3⟩ := insert_post fs r.2 (kk, pk) i1.val hs (by omega) hr2
      (fun f _ hf => by
        have : f = (vp, hv) := by
          have h1 := hf; rw [hget] at h1; exact (Option.some.inj h1).symm
        subst this
        rcases lt_total_u8 (kb vp) (kb kk) with h1 | h1 | h1
        · exact h1
        · exact absurd h1.symm hne
        · exact absurd h1 hn1)
      hnext'
    exact ⟨hr1, p1, p2, p3⟩
  · simp only [hpos, ↓reduceIte]
    have hz : i1.val = 0 := by scalar_tac
    refine WP.spec_mono (push_or_insert_complete fs (kk, pk) i1 (by omega) (by omega)) ?_
    rintro r ⟨hr1, hr2⟩
    obtain ⟨p1, p2, p3⟩ := insert_post fs r.2 (kk, pk) i1.val hs (by omega) hr2
      (fun f h0 _ => by omega) hnext'
    exact ⟨hr1, p1, p2, p3⟩

end CedarxProofs.ProtoStrict
