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

import CedarcKernel
import CommonProofs.Basic

/-!
# Partial-correctness lemmas on Aeneas's `Result`

Every lemma here has the form "if the translated function returns `ok r`, then …"
(the translated `Vec.push` fails at `Usize.max` elements, so the functions are not total).
`bind_eq_ok` takes a `do` step apart.
-/

open Aeneas Aeneas.Std Result

namespace CedarcProofs

-- Proved in `cedar-common/verif`, where the parser proofs use them.
export CommonProofs (bind_eq_ok push_eq_ok index_eq_ok add1_eq_ok ok_of_spec toU8 RStr toU8_inj
  usize_lt_len)

theorem one_val : (1#usize : Usize).val = 1 := rfl
theorem two_val : (2#usize : Usize).val = 2 := rfl

theorem len_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v).val = v.val.length := by
  simp [alloc.vec.Vec.len]

theorem usize_eq_iff (a b : Usize) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

/-- The `Deref` of an `Rc` (`CedarcKernel/FunsExternal.lean`) returns its argument. -/
@[simp] theorem deref_bind {T β : Type} (A : Type) (x : alloc.rc.Rc T) (f : T → Result β) :
    (do let v ← alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref A x; f v) = f x := by
  simp [alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref]

/-- `Rc::new` returns its argument. -/
@[simp] theorem rc_new_bind {T β : Type} (x : T) (f : alloc.rc.Rc T → Result β) :
    (do let v ← alloc.rc.Rc.new x; f v) = f x := by
  simp [alloc.rc.Rc.new]

/-- `Rc::clone` returns its argument. -/
@[simp] theorem rc_clone_bind {T β A : Type} (i : cedarc_kernel.core.alloc.AllocatorClone A)
    (x : alloc.rc.Rc T) (f : alloc.rc.Rc T → Result β) :
    (do let v ← alloc.rc.Rc.Insts.CoreCloneClone.clone i x; f v) = f x := by
  simp [alloc.rc.Rc.Insts.CoreCloneClone.clone]

theorem index_mut_eq_ok {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back)) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] ∧ ∀ y, (back y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨y, hy, h1⟩ := bind_eq_ok h
  have hy' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok y := by
    rw [alloc.vec.Vec.index_slice_index]; exact hy
  obtain ⟨hi, rfl⟩ := index_eq_ok hy'
  simp only [Result.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact ⟨hi, rfl, fun y => by simp⟩

/-- `Vec::append` (`CedarcKernel/FunsExternal.lean`). -/
theorem append_eq_ok {α : Type} {A : Type} {v w r s : alloc.vec.Vec α}
    (h : alloc.vec.Vec.append A v w = ok (r, s)) : r.val = v.val ++ w.val ∧ s.val = [] := by
  unfold alloc.vec.Vec.append at h
  split at h
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [alloc.vec.Vec.from_val]
  · simp at h

/-- Destructure every `do` step of hypothesis `h`. -/
macro "okstep" h:ident : tactic => `(tactic| (
  repeat (obtain ⟨_, _, $h:ident⟩ := bind_eq_ok $h)))

end CedarcProofs
