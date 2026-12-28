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
import CedarcProofs.Complete.Decision.Lower

/-!
# Completeness of `tree.index`

`index k ps` returns `Overflow` when the last position `k + ps.len() - 1` does not fit in a
`usize`, and otherwise succeeds (`index_complete_gen`); at `k = 0`, the only `k` of the decision
path, `index` always succeeds (`index_zero_complete`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass
open cedarc_kernel

namespace CedarcProofs.Dec
open CedarcProofs

theorem take_pm_total (ps : alloc.vec.Vec (types.Policy × types.MTypedExpr)) (i : Usize)
    (hi : i.val < ps.val.length) :
    ∃ x ps1, tree.take_pm ps i = ok (x, ps1) ∧ ps1.val.length = ps.val.length := by
  unfold tree.take_pm
  simp only [tree.dummy_pm, Std.bind_ok]
  obtain ⟨q, hq, eq⟩ := spec_ok_exists (alloc.vec.Vec.index_mut_usize_spec ps i hi)
  rw [alloc.vec.Vec.index_mut_slice_index, hq, Std.bind_ok]
  obtain ⟨p, back⟩ := q
  simp only [Aeneas.Std.uncurry]
  obtain ⟨-, hback⟩ := eq
  exact ⟨_, _, rfl, by rw [hback]; simp⟩

theorem index_loop_complete (k : Usize) (L : (alloc.vec.Vec (types.Policy × types.MTypedExpr)) →
      alloc.vec.Vec tree.Item → Usize → Std.Result (alloc.vec.Vec tree.Item))
    (hL : ∀ ps out i, L ps out i = if i < alloc.vec.Vec.len ps then (do
        let ((p, m), ps1) ← tree.take_pm ps i
        let i2 ← k + i
        let r ← alloc.rc.Rc.new p
        let r1 ← alloc.rc.Rc.new m
        let out1 ← alloc.vec.Vec.push out ({ pos := i2, policy := r, typing := r1 } : tree.Item)
        let i3 ← i + 1#usize
        L ps1 out1 i3) else ok out) (n : Nat) :
    ∀ (ps : alloc.vec.Vec (types.Policy × types.MTypedExpr)) (out : alloc.vec.Vec tree.Item)
      (i : Usize), ps.val.length = n → (n = 0 ∨ n - 1 + k.val ≤ Usize.max) →
      out.val.length ≤ i.val → ∃ r, L ps out i = ok r := by
  intro ps out i hn hk ho
  have := vec_len_le ps
  induction hm : ps.val.length - i.val generalizing ps out i with
  | zero =>
    rw [hL]
    have : ¬ i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; omega
    rw [ite_eq_right this]; exact ⟨_, rfl⟩
  | succ j ih =>
    rw [hL]
    have hlt : i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; omega
    rw [ite_eq_left hlt]
    have hlt' : i.val < ps.val.length := by rw [usize_lt_len] at hlt; exact hlt
    obtain ⟨⟨p, m⟩, ps1, hx, e1⟩ := take_pm_total ps i hlt'
    rw [hx, Std.bind_ok]
    simp only [Aeneas.Std.uncurry]
    obtain ⟨i2, hi2, -⟩ := spec_ok_exists (Usize.add_spec (x := k) (y := i) (by omega))
    rw [hi2, Std.bind_ok]
    simp only [alloc.rc.Rc.new, Std.bind_ok]
    obtain ⟨o1, ho1, eo1⟩ := push_ok out ({ pos := i2, policy := p, typing := m } : tree.Item)
      (by omega)
    obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by omega)
    rw [ho1, Std.bind_ok, hi3, Std.bind_ok]
    exact ih ps1 o1 i3 (by omega) (by rw [eo1, ei3]; simp; omega)
      (by have := vec_len_le ps1; omega) (by omega)

/-- `index k ps` succeeds when `ps` is empty or its last position fits in a `usize`. -/
theorem index_complete_gen (k : Usize) (ps : alloc.vec.Vec (types.Policy × types.MTypedExpr))
    (h : ps.val.length = 0 ∨ ps.val.length - 1 + k.val ≤ Usize.max) :
    ∃ v, tree.index k ps = ok (.Ok v) := by
  have := vec_len_le ps
  unfold tree.index
  dsimp only
  split
  · rename_i h0
    have h0' : 0 < ps.val.length := by
      have : (0 : Nat) < (alloc.vec.Vec.len ps).val := h0; rw [len_val] at this; exact this
    obtain ⟨i2, hi2, ei2⟩ := spec_ok_exists (Usize.sub_spec (x := alloc.vec.Vec.len ps) (y := 1#usize)
      (by simp; omega))
    rw [hi2, Std.bind_ok]
    simp at ei2
    obtain ⟨i3, hi3, ei3⟩ := spec_ok_exists (Usize.sub_spec (x := core.num.Usize.MAX) (y := k)
      (by simp; scalar_tac))
    rw [hi3, Std.bind_ok]
    simp at ei3
    have hnot : ¬ i2 > i3 := by intro hc; have : i3.val < i2.val := hc; omega
    simp only [hnot, ↓reduceIte]
    obtain ⟨out, hout⟩ := index_loop_complete k (tree.index_loop0 k)
      (fun ps out i => by rw [tree.index_loop0.eq_1]) _ ps (alloc.vec.Vec.new _) 0#usize rfl h
      (by simp)
    rw [hout, Std.bind_ok]; exact ⟨_, rfl⟩
  · obtain ⟨out, hout⟩ := index_loop_complete k (tree.index_loop1 k)
      (fun ps out i => by rw [tree.index_loop1.eq_1]) _ ps (alloc.vec.Vec.new _) 0#usize rfl h
      (by simp)
    rw [hout, Std.bind_ok]; exact ⟨_, rfl⟩

/-- At `k = 0`, `index` always succeeds. -/
theorem index_zero_complete (ps : alloc.vec.Vec (types.Policy × types.MTypedExpr)) :
    ∃ v, tree.index 0#usize ps = ok (.Ok v) :=
  index_complete_gen _ ps (Or.inr (by have := vec_len_le ps; simp; omega))

end CedarcProofs.Dec
