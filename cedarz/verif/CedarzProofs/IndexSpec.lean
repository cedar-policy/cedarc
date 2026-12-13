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

import CedarzKernel

/-!
# The spec of `Index`, and `SimpleIndex` against it

`IndexSpec inst view` is the spec `S` of the trait `index::Index` (`../kernel/src/index.rs`),
the one interface between the shared VM and its instances (docs/symbolic-vm-design.md §12). It
is stated on a view of the index: `view i h`, the ids added with hash `h`, in the order they
were added. Each clause has the name of the trait method and of the Verus `ensures` it
restates:

- `find` (Verus: `Index::find`): `some v` with `v` the ids of `h`, which are not none; `none`
  when there are none;
- `add` (Verus: `Index::add`): the ids of `h` get `id` at the end; the others do not change.

The Verus view is a `Map<u64, Seq<u32>>`; this `view` is its `bucket` (`bucket(m, h)`: `m[h]` if
`m` has `h`, else empty). The clauses are partial: they speak of a result when the method
returns one. Verus shows that the methods return (no panic); this side shows what they return.

`simple_spec` checks the translated `SimpleIndex` against the spec, which shows that the spec
can be met and that `SimpleIndex` meets it.
-/

open Aeneas Aeneas.Std Result
open cedarz_kernel

namespace CedarzProofs

/-- The spec of `index::Index`, on the view `view`. -/
structure IndexSpec {I : Type} (inst : index.Index I) (view : I → Std.U64 → List Std.U32) :
    Prop where
  /-- Clause `find`. -/
  find : ∀ i h r, inst.find i h = ok r →
    match r with
    | some v => v.val = view i h ∧ v.val ≠ []
    | none => view i h = []
  /-- Clause `add`. -/
  add : ∀ i h id i', inst.add i h id = ok i' →
    view i' = Function.update (view i) h (view i h ++ [id])

/-! ### Results -/

/-- A total spec gives a result. -/
theorem spec_exists {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ r, m = ok r ∧ P r := by
  cases m with
  | ret a => exact ⟨a, rfl, (WP.spec_ok a).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

/-- `i + 1` on a `usize` below the maximum. -/
theorem usize_succ (i : Std.Usize) (h : i.val + 1 ≤ Usize.max) :
    ∃ j : Std.Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have hm : UScalar.max UScalarTy.Usize = Usize.max := UScalar.max_USize_eq
  obtain ⟨j, hj, hv⟩ := spec_exists (UScalar.add_spec (x := i) (y := 1#usize) (by simp; omega))
  exact ⟨j, hj, by simpa using hv⟩

/-! ### Vectors -/

theorem lt_len {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) :
    i < alloc.vec.Vec.len v ↔ i.val < v.val.length := by
  rw [UScalar.lt_equiv, alloc.vec.Vec.len_val]

theorem index_ok {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]) := by
  rw [alloc.vec.Vec.index_slice_index]
  simp [alloc.vec.Vec.index_usize, h]

theorem cast_lt_len {α : Type} (v : alloc.vec.Vec α) (x : Std.U32) :
    UScalar.cast .Usize x < alloc.vec.Vec.len v ↔ x.val < v.val.length := by
  rw [lt_len, U32.cast_Usize_val_eq]

/-- Indexing with a `u32` cast to `usize`. -/
theorem index_cast_ok {α : Type} (v : alloc.vec.Vec α) (x : Std.U32) (h : x.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v (UScalar.cast .Usize x) =
      ok (v.val[x.val]) := by
  rw [index_ok _ _ (by rw [U32.cast_Usize_val_eq]; exact h)]
  simp only [U32.cast_Usize_val_eq]

theorem bind_eq_ok {α β : Type} {m : Result α} {k : α → Result β} {x : β} :
    Std.bind m k = ok x ↔ ∃ a, m = ok a ∧ k a = ok x := by
  constructor
  · intro h
    cases m with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis i k' => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩; simpa using h

theorem push_ok {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  simp only at h
  split at h
  · simp only [ok.injEq] at h; subst h; simp
  · simp at h

theorem clone_u32_ok {v w : alloc.vec.Vec Std.U32}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok w) : w.val = v.val := by
  unfold alloc.vec.CloneVec.clone Slice.clone at h
  obtain ⟨l, hl, hP⟩ := spec_exists
    (List.clone_spec (clone := core.clone.CloneU32.clone) (l := v.slice.val) (fun x _ => rfl))
  simp [hl] at h
  subst h
  simp [hP.1]

theorem index_mut_ok {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back)) :
    ∀ y, (back y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok.mp h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  intro y
  simp

/-! ### `SimpleIndex` -/

/-- The view of an association list: the ids of the first entry of the hash. -/
def alist : List (Std.U64 × alloc.vec.Vec Std.U32) → Std.U64 → List Std.U32
  | [], _ => []
  | (k, v) :: m, h => if k = h then v.val else alist m h

def simpleView (i : index.SimpleIndex) : Std.U64 → List Std.U32 := alist i.m.val

/-- `pos_loop` from `i` finds the first entry of `h` at or after `i`, or the length. -/
def FirstFrom (m : List (Std.U64 × alloc.vec.Vec Std.U32)) (h : Std.U64) (i r : Nat) : Prop :=
  i ≤ r ∧ r ≤ m.length ∧ (∀ j (hj : j < m.length), i ≤ j → j < r → (m[j]).1 ≠ h) ∧
    (∀ hr : r < m.length, (m[r]).1 = h)

theorem pos_loop_ok (m : alloc.vec.Vec (Std.U64 × alloc.vec.Vec Std.U32)) (h : Std.U64) :
    ∀ (n : Nat) (i r : Std.Usize), m.length - i.val = n → i.val ≤ m.length →
      index.pos_loop m h i = ok r → FirstFrom m.val h i.val r.val := by
  intro n
  induction n with
  | zero =>
    intro i r hn hi hr
    rw [index.pos_loop] at hr
    have : ¬ i < alloc.vec.Vec.len m := by
      rw [lt_len]; simp only [alloc.vec.Vec.length] at *; omega
    simp only [this, ↓reduceIte, ok.injEq] at hr
    subst hr
    have hl := alloc.vec.Vec.len_val m
    simp only [alloc.vec.Vec.length] at *
    refine ⟨by omega, by omega, fun j hj h1 h2 => by omega, fun hr => by omega⟩
  | succ n ih =>
    intro i r hn hi hr
    rw [index.pos_loop] at hr
    have hlt' : i.val < m.val.length := by
      simp only [alloc.vec.Vec.length] at *; omega
    have hlt : i < alloc.vec.Vec.len m := (lt_len m i).mpr hlt'
    simp only [hlt, ↓reduceIte, index_ok m i hlt', bind_ok] at hr
    generalize hm : m.val[i.val] = kv at hr
    obtain ⟨k, v⟩ := kv
    simp only [uncurry_apply_pair] at hr
    split at hr
    · rename_i heq
      simp only [ok.injEq] at hr; subst hr
      refine ⟨le_refl _, by omega,
        fun j hj h1 h2 => by omega, fun _ => (congrArg Prod.fst hm).trans heq⟩
    · rename_i hne
      have hmax : i.val + 1 ≤ Usize.max := by
        have := m.property; simp only [alloc.vec.Vec.length] at *; omega
      obtain ⟨i3, hi3, hv⟩ := usize_succ i hmax
      rw [hi3, bind_ok] at hr
      have := ih i3 r (by simp only [alloc.vec.Vec.length] at *; omega)
        (by simp only [alloc.vec.Vec.length] at *; omega) hr
      obtain ⟨h1, h2, h3, h4⟩ := this
      refine ⟨by omega, h2, fun j hj hj1 hj2 => ?_, h4⟩
      rcases Nat.eq_or_lt_of_le hj1 with e | e
      · subst e; exact fun e' => hne ((congrArg Prod.fst hm).symm.trans e')
      · exact h3 j hj (by omega) hj2

/-- `alist` at the first entry of `h`. -/
theorem alist_first : ∀ (m : List (Std.U64 × alloc.vec.Vec Std.U32)) (h : Std.U64) (r : Nat),
    FirstFrom m h 0 r → alist m h = if hr : r < m.length then (m[r]).2.val else []
  | [], h, r, hf => by simp [alist]
  | (k, v) :: m, h, r, ⟨_, h2, h3, h4⟩ => by
    simp only [alist]
    by_cases hk : k = h
    · have : r = 0 := by
        by_contra hr0
        exact h3 0 (by simp) (le_refl _) (by omega) (by simpa using hk)
      subst this; simp [hk]
    · have hr0 : r ≠ 0 := by
        intro e; subst e; exact hk (h4 (by simp))
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have := alist_first m h r' ⟨Nat.zero_le _, by simp at h2; omega,
        fun j hj _ hj2 => h3 (j + 1) (by simp; omega) (by omega) (by omega),
        fun hr => h4 (by simp; omega)⟩
      simp only [hk, ↓reduceIte, this, List.length_cons, List.getElem_cons_succ]
      by_cases hr : r' < m.length
      · simp [hr]
      · simp [hr]

/-- Replacing the first entry of `h`. -/
theorem alist_set : ∀ (m : List (Std.U64 × alloc.vec.Vec Std.U32)) (h : Std.U64) (r : Nat)
    (w : alloc.vec.Vec Std.U32), FirstFrom m h 0 r → r < m.length →
    alist (m.set r (h, w)) = Function.update (alist m) h w.val
  | [], h, r, w, _, hr => by simp at hr
  | (k, v) :: m, h, r, w, ⟨_, h2, h3, h4⟩, hr => by
    funext h'
    cases r with
    | zero =>
      have hk : k = h := by simpa using h4 hr
      subst hk
      simp only [List.set_cons_zero, alist, Function.update]
      by_cases e : h' = k
      · subst e; simp
      · simp only [e, ↓reduceDIte]; simp [Ne.symm e]
    | succ r' =>
      have hk : k ≠ h := h3 0 (by simp) (le_refl _) (by omega)
      have ih := alist_set m h r' w ⟨Nat.zero_le _, by simp at h2; omega,
        fun j hj _ hj2 => h3 (j + 1) (by simp; omega) (by omega) (by omega),
        fun hr' => h4 (by simp; omega)⟩ (by simp at hr; omega)
      simp only [List.set_cons_succ, alist]
      rw [ih]
      simp only [Function.update]
      by_cases e : h' = h
      · subst e; simp [hk]
      · simp [e]

/-- Appending an entry for an absent hash. -/
theorem alist_append : ∀ (m : List (Std.U64 × alloc.vec.Vec Std.U32)) (h : Std.U64)
    (w : alloc.vec.Vec Std.U32), (∀ j (hj : j < m.length), (m[j]).1 ≠ h) →
    alist (m ++ [(h, w)]) = Function.update (alist m) h w.val
  | [], h, w, _ => by
    funext h'
    simp only [List.nil_append, alist, Function.update]
    by_cases e : h' = h
    · subst e; simp
    · simp [e, Ne.symm e]
  | (k, v) :: m, h, w, hm => by
    funext h'
    have hk : k ≠ h := hm 0 (by simp)
    have ih := alist_append m h w (fun j hj => hm (j + 1) (by simp; omega))
    simp only [List.cons_append, alist]
    rw [ih]
    simp only [Function.update]
    by_cases e : h' = h
    · subst e; simp [hk]
    · simp [e]

theorem alist_absent (m : List (Std.U64 × alloc.vec.Vec Std.U32)) (h : Std.U64)
    (hm : ∀ j (hj : j < m.length), (m[j]).1 ≠ h) : alist m h = [] := by
  have : FirstFrom m h 0 m.length := ⟨Nat.zero_le _, le_refl _, fun j hj _ _ => hm j hj,
    fun hr => absurd hr (lt_irrefl _)⟩
  rw [alist_first m h _ this]; simp

theorem pos_ok (m : alloc.vec.Vec (Std.U64 × alloc.vec.Vec Std.U32)) (h : Std.U64) (r : Std.Usize)
    (hr : index.pos m h = ok r) : FirstFrom m.val h 0 r.val :=
  pos_loop_ok m h _ 0#usize r rfl (by simp) hr

/-- `SimpleIndex` meets the spec. -/
theorem simple_spec : IndexSpec index.SimpleIndex.Insts.Cedarz_kernelIndexIndex simpleView where
  find := by
    intro i h r hr
    simp only [index.SimpleIndex.Insts.Cedarz_kernelIndexIndex.find] at hr
    obtain ⟨p, hp, hr⟩ := bind_eq_ok.mp hr
    have hf := pos_ok i.m h p hp
    have hv := alist_first i.m.val h p.val hf
    simp only [simpleView]
    split at hr
    · rename_i hlt
      have hlt' : p.val < i.m.val.length := (lt_len _ _).mp hlt
      simp only [index_ok _ _ hlt', bind_ok] at hr
      generalize hm : i.m.val[p.val] = kv at hr
      obtain ⟨k, v⟩ := kv
      simp only [uncurry_apply_pair] at hr
      rw [hv]
      simp only [hlt', ↓reduceDIte]
      have e2 : (i.m.val[p.val]'hlt').2.val = v.val := congrArg (fun q => q.2.val) hm
      have hl : (alloc.vec.Vec.len v).val = v.val.length := alloc.vec.Vec.len_val v
      split at hr
      · rename_i hpos
        simp only [ok.injEq] at hr; subst hr
        refine ⟨e2.symm, ?_⟩
        intro e
        have h0 : (0#usize : Std.Usize).val < (alloc.vec.Vec.len v).val := hpos
        rw [hl, e] at h0; simp at h0
      · rename_i hpos
        simp only [ok.injEq] at hr; subst hr
        rw [e2]
        have h0 : ¬ (0#usize : Std.Usize).val < (alloc.vec.Vec.len v).val := hpos
        rw [hl] at h0; simpa using h0
    · rename_i hge
      simp only [ok.injEq] at hr; subst hr
      rw [hv]
      have : ¬ p.val < i.m.val.length := fun h => hge ((lt_len _ _).mpr h)
      simp [this]
  add := by
    intro i h id i' hr
    simp only [index.SimpleIndex.Insts.Cedarz_kernelIndexIndex.add] at hr
    obtain ⟨p, hp, hr⟩ := bind_eq_ok.mp hr
    have hf := pos_ok i.m h p hp
    have hv := alist_first i.m.val h p.val hf
    simp only [simpleView]
    split at hr
    · rename_i hlt
      have hlt' : p.val < i.m.val.length := (lt_len _ _).mp hlt
      simp only [index_ok _ _ hlt', bind_ok] at hr
      generalize hm : i.m.val[p.val] = kv at hr
      obtain ⟨k, v⟩ := kv
      simp only [uncurry_apply_pair] at hr
      obtain ⟨v1, h1, hr⟩ := bind_eq_ok.mp hr
      obtain ⟨v2, h2, hr⟩ := bind_eq_ok.mp hr
      obtain ⟨⟨x, back⟩, h3, hr⟩ := bind_eq_ok.mp hr
      simp only [uncurry_apply_pair, ok.injEq] at hr
      subst hr
      have e1 := clone_u32_ok h1
      have e2 := push_ok h2
      have e3 := index_mut_ok h3 (h, v2)
      have ev : (i.m.val[p.val]'hlt').2.val = v.val := congrArg (fun q => q.2.val) hm
      have hold : alist i.m.val h = v.val := by rw [hv]; simp only [hlt', ↓reduceDIte]; exact ev
      show alist (back (h, v2)).val = _
      rw [e3, alist_set i.m.val h p.val v2 hf hlt', hold, e2, e1]
    · rename_i hge
      have hge' : ¬ p.val < i.m.val.length := fun h => hge ((lt_len _ _).mpr h)
      obtain ⟨v, h1, hr⟩ := bind_eq_ok.mp hr
      obtain ⟨v1, h2, hr⟩ := bind_eq_ok.mp hr
      simp only [ok.injEq] at hr
      subst hr
      have e1 := push_ok h1
      have e2 := push_ok h2
      have hp : p.val = i.m.val.length := by have := hf.2.1; omega
      have hnone : ∀ j (hj : j < i.m.val.length), (i.m.val[j]).1 ≠ h :=
        fun j hj => hf.2.2.1 j hj (Nat.zero_le _) (by omega)
      show alist v1.val = _
      rw [e2, alist_append i.m.val h v hnone, alist_absent i.m.val h hnone, e1]
      simp

end CedarzProofs
