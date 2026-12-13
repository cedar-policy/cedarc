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

import CommonKernel

/-!
# Lemmas on Aeneas's `Result` and the relation between byte vectors and strings

Every lemma has the form "if the translated function returns `ok r`, then …". `RStr v s`
says `v` holds the UTF-8 bytes of `s`. These are the items of `cedarc/verif/KernelProofs`
(`Basic.lean`, `Rel.lean`) that the parser proofs use; `cedarc/verif` and `cedarx/verif`
export them from there.
-/

open Aeneas Aeneas.Std Result

namespace CommonProofs

theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {r : β}
    (h : (x >>= f) = ok r) : ∃ a, x = ok a ∧ f a = ok r := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa [bind_tc_ok] using h⟩
  | vis e k => simp [Bind.bind] at h
  | div => simp [Bind.bind] at h

theorem push_eq_ok {α : Type} {v : alloc.vec.Vec α} {x : α} {w : alloc.vec.Vec α}
    (h : v.push x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp only [Result.ok.injEq] at h; subst h; simp
  · simp at h

theorem index_eq_ok {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  rw [alloc.vec.Vec.getElem?_Nat_eq] at h
  split at h
  · simp at h
  · rename_i y hy
    simp only [Result.ok.injEq] at h; subst h
    have : i.val < v.val.length := by
      rcases Nat.lt_or_ge i.val v.val.length with h' | h'
      · exact h'
      · simp [List.getElem?_eq_none h'] at hy
    refine ⟨this, ?_⟩
    simp [List.getElem?_eq_getElem this] at hy
    exact hy.symm

theorem add1_eq_ok {i j : Usize} (h : (i + 1#usize : Result Usize) = ok j) : j.val = i.val + 1 := by
  have := UScalar.add_equiv (x := i) (y := 1#usize)
  rw [h] at this
  simpa using this.2.1

def toU8 (x : Std.U8) : UInt8 := ⟨x.bv⟩

/-- `v` holds the UTF-8 bytes of `s`. -/
def RStr (v : alloc.vec.Vec Std.U8) (s : String) : Prop :=
  v.val.map toU8 = s.toUTF8.data.toList

theorem toU8_inj : Function.Injective toU8 := by
  intro x y h
  simp only [toU8] at h
  injection h with h
  exact (U8.eq_equiv_bv_eq x y).mpr h

theorem usize_lt_len {α} (i : Usize) (a : alloc.vec.Vec α) :
    (i < alloc.vec.Vec.len a) ↔ i.val < a.val.length := by
  simp only [alloc.vec.Vec.len]
  rw [UScalar.lt_equiv]; simp

theorem sindex_eq_ok {α : Type} {v : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize v i = ok x) : ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y hy
    simp only [Result.ok.injEq] at h; subst h
    have : i.val < v.val.length := by
      rcases Nat.lt_or_ge i.val v.val.length with h' | h'
      · exact h'
      · simp [List.getElem?_eq_none h'] at hy
    refine ⟨this, ?_⟩
    simp [List.getElem?_eq_getElem this] at hy
    exact hy.symm

/-- A subslice `&s[a..b]`. -/
theorem ssub_eq_ok {α : Type} {s t : Slice α} {a b : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α) s
      { start := a, «end» := b } = ok t) :
    a.val ≤ b.val ∧ b.val ≤ s.val.length ∧ t.val = (s.val.take b.val).drop a.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rename_i hh
    simp only [Result.ok.injEq] at h; subst h
    refine ⟨by scalar_tac, by scalar_tac, ?_⟩
    simp [List.slice, List.drop_take]
  · simp at h

theorem susize_lt_len {α} (i : Usize) (a : Slice α) :
    (i < Slice.len a) ↔ i.val < a.val.length := by
  rw [UScalar.lt_equiv]; simp

/-- The postcondition of a total spec, at the value the call returned. -/
theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} {x : α} (hs : WP.spec m P)
    (h : m = ok x) : P x := by
  rw [h, WP.spec_ok] at hs; exact hs

end CommonProofs
