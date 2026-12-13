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

import Aeneas

/-!
# Generic facts about the Aeneas translation

Nothing here is about the kernel: the `?` operator and `Result` binds (`qsimp`, `rsimp`,
`bind_eq_ok`, `of_spec`, `ok_of_spec`), scalar `+`/`-`, `Vec` indexing and `push`, slicing by
a range, `extend_from_slice` and `from_elem` (`vec![x; n]`), and the
admissibility lemmas for `fixpoint_induct` (`adm_res`, `adm_fun`, `adm2` to `adm7`).
-/

open Aeneas Aeneas.Std Result

namespace KernelProofs

/-! ### Tactics -/

/-- Unfold the `?` operator of the Rust (`branch`, `from_residual`, `From`) and the binds of
    `ok`. -/
macro "qsimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [Std.bind_ok,
  core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame.from, uncurry_apply_pair] $[$loc]?)

/-- `qsimp`, and the `ok` cases of `⦃ ⦄` specs (`WP.spec_ok`) and of the binds of trait calls. -/
macro "rsimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [Std.bind_ok,
  bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame.from, WP.spec_ok, WP.uncurry'_pair, uncurry_apply_pair] $[$loc]?)

/-! ### Results -/

theorem bind_eq_ok {α β : Type} {m : Result α} {k : α → Result β} {x : β} :
    Std.bind m k = ok x ↔ ∃ a, m = ok a ∧ k a = ok x := by
  constructor
  · intro h
    cases m with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis i k' => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩; simpa using h

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b :=
  Result.ok_injective h

theorem of_spec {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k' => simp at h
  | div => simp at h

/-- The postcondition of a call that has a total spec, at the value it returned. -/
theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} {x : α} (hs : WP.spec m P)
    (h : m = ok x) : P x := by
  rw [h, WP.spec_ok] at hs; exact hs

/-- `Vec::with_capacity` is the empty vector in the Aeneas model: a capacity
    does not change a vector's contents. -/
@[simp] theorem with_capacity_eq_new (T : Type) (n : Std.Usize) :
    alloc.vec.Vec.with_capacity T n = alloc.vec.Vec.new T := rfl

/-! ### Scalars -/

theorem add_ok {ty} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y; rw [h] at this; simp at this; exact this.2.1

theorem sub_ok {ty} {x y z : UScalar ty} (h : x - y = ok z) :
    z.val = x.val - y.val ∧ y.val ≤ x.val := by
  have := UScalar.sub_equiv x y; rw [h] at this; simp at this; omega

/-! ### Vector indexing -/

theorem idx_some {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} {c : T}
    (h : v.val[i.val]? = some c) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok c := by
  rw [alloc.vec.Vec.index_slice_index]
  simp [alloc.vec.Vec.index_usize, h]

theorem idx_ok {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} {c : T}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok c) :
    v.val[i.val]? = some c := by
  rw [alloc.vec.Vec.index_slice_index] at h
  simp only [alloc.vec.Vec.index_usize] at h
  split at h
  · simp at h
  · rename_i x hx
    obtain rfl := ok_inj h
    simpa using hx

theorem idx_mut_ok {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T × (T → alloc.vec.Vec T)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok x) :
    i.val < v.length ∧ x.2 = alloc.vec.Vec.set v i := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  simp only [alloc.vec.Vec.index_mut_usize] at h
  obtain ⟨y, hy, h⟩ := bind_eq_ok.mp h
  have := idx_ok (by rw [alloc.vec.Vec.index_slice_index]; exact hy)
  obtain rfl := ok_inj h
  exact ⟨(List.getElem?_eq_some_iff.mp this).1, rfl⟩

theorem idx_mut_of {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} (h : i.val < v.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i =
      ok (v.val[i.val], alloc.vec.Vec.set v i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  simp only [alloc.vec.Vec.index_mut_usize]
  rw [← alloc.vec.Vec.index_slice_index, idx_some (List.getElem?_eq_getElem h)]
  simp

theorem idx_eq {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} {c : T}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok c) :
    ∃ hi : i.val < v.length, v.val[i.val] = c := by
  have := idx_ok h
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp this
  exact ⟨hi, e⟩

theorem push_ok {α : Type} {v v' : alloc.vec.Vec α} {x : α} (h : v.push x = ok v') :
    v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases ok_inj h; simp [alloc.vec.Vec.from, alloc.vec.Vec.val]
  · simp at h

theorem push_ok_len {T : Type} {v v' : alloc.vec.Vec T} {x : T} (h : alloc.vec.Vec.push v x = ok v') :
    v'.val = v.val ++ [x] ∧ v.length + 1 ≤ Usize.max := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · rename_i hb
    obtain rfl := ok_inj h
    refine ⟨by simp [alloc.vec.Vec.from_val], ?_⟩
    have : U32.max ≤ Usize.max := by scalar_tac
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
    simp only [alloc.vec.Vec.length]; omega
  · simp at h

/-! ### Slicing by a range, `extend_from_slice`, `vec![x; n]` -/

theorem slice_range_ok {T : Type} {v : alloc.vec.Vec T} {r : core.ops.range.Range Std.Usize}
    {s : Slice T}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) v r = ok s) :
    s.val = (v.val.drop r.start.val).take (r.end.val - r.start.val) ∧
      r.start.val ≤ r.end.val ∧ r.end.val ≤ v.length := by
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rename_i hc
    obtain rfl := ok_inj h
    refine ⟨by simp [List.slice, alloc.vec.Vec.val], ?_, ?_⟩
    · have := hc.1; scalar_tac
    · have := hc.2; simp only [alloc.vec.Vec.length, alloc.vec.Vec.val] at this ⊢; scalar_tac
  · simp at h

theorem extend_from_slice_ok {v r : alloc.vec.Vec Std.U8} {s : Slice Std.U8}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok r) :
    r.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨l, hl, h⟩ := bind_eq_ok.mp h
    obtain rfl := ok_inj h
    have := ok_of_spec (List.clone_spec (l := s.val) (clone := core.clone.CloneU8.clone)
      (by intros; rfl)) hl
    simp [this.1]
  · simp at h

@[step]
theorem extend_from_slice_spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [h, ↓reduceDIte]
  apply WP.spec_bind (List.clone_spec (l := s.val) (clone := core.clone.CloneU8.clone)
    (by intros; rfl))
  intro l hl
  simp [hl.1]

theorem from_elem_ok {T : Type} {inst : core.clone.Clone T} {x : T} {n : Std.Usize}
    {r : alloc.vec.Vec T} (hc : inst.clone x = ok x) (h : alloc.vec.from_elem inst x n = ok r) :
    r.val = List.replicate n.val x :=
  (ok_of_spec (alloc.vec.from_elem_spec inst x n hc) h).1

/-! ### Partial correctness

The proofs about loops use `fixpoint_induct` of the Aeneas translation with the motive "every
`ok` result satisfies `Q`"; `admN` says it is admissible for a function of `N` arguments. -/

unseal Result in
open Lean.Order in
/-- Partial correctness stated with `= ok` is admissible. -/
theorem adm_res {β : Type} (Q : β → Prop) :
    admissible (fun m : Result β => ∀ r, m = ok r → Q r) := by
  intro c hc hall r heq
  have := Aeneas.Data.Coinductive.ITree.csup_ret_mem (E := RustEffect) (R := β) hc heq
  exact hall _ this r rfl

open Lean.Order in
theorem adm_fun {α β : Type} (Q : α → β → Prop) :
    admissible (fun f : α → Result β => ∀ x r, f x = ok r → Q x r) :=
  admissible_pi_apply (fun x m => ∀ r, m = ok r → Q x r) (fun x => adm_res (Q x))

open Lean.Order in
theorem adm2 {A1 A2 β : Type} (Q : A1 → A2 → β → Prop) :
    admissible (fun f : A1 → A2 → Result β => ∀ a1 a2 r, f a1 a2 = ok r → Q a1 a2 r) :=
  admissible_pi_apply (fun a1 (g : A2 → Result β) => ∀ a2 r, g a2 = ok r → Q a1 a2 r)
    fun a1 => adm_fun (Q a1)

open Lean.Order in
theorem adm3 {A1 A2 A3 β : Type} (Q : A1 → A2 → A3 → β → Prop) :
    admissible (fun f : A1 → A2 → A3 → Result β => ∀ a1 a2 a3 r, f a1 a2 a3 = ok r → Q a1 a2 a3 r) :=
  admissible_pi_apply (fun a1 (g : A2 → A3 → Result β) => ∀ a2 a3 r, g a2 a3 = ok r → Q a1 a2 a3 r)
    fun a1 => adm2 (Q a1)

open Lean.Order in
theorem adm4 {A1 A2 A3 A4 β : Type} (Q : A1 → A2 → A3 → A4 → β → Prop) :
    admissible (fun f : A1 → A2 → A3 → A4 → Result β =>
      ∀ a1 a2 a3 a4 r, f a1 a2 a3 a4 = ok r → Q a1 a2 a3 a4 r) :=
  admissible_pi_apply (fun a1 (g : A2 → A3 → A4 → Result β) =>
      ∀ a2 a3 a4 r, g a2 a3 a4 = ok r → Q a1 a2 a3 a4 r)
    fun a1 => adm3 (Q a1)

open Lean.Order in
theorem adm5 {A1 A2 A3 A4 A5 β : Type} (Q : A1 → A2 → A3 → A4 → A5 → β → Prop) :
    admissible (fun f : A1 → A2 → A3 → A4 → A5 → Result β =>
      ∀ a1 a2 a3 a4 a5 r, f a1 a2 a3 a4 a5 = ok r → Q a1 a2 a3 a4 a5 r) :=
  admissible_pi_apply (fun a1 (g : A2 → A3 → A4 → A5 → Result β) =>
      ∀ a2 a3 a4 a5 r, g a2 a3 a4 a5 = ok r → Q a1 a2 a3 a4 a5 r)
    fun a1 => adm4 (Q a1)

open Lean.Order in
theorem adm6 {A1 A2 A3 A4 A5 A6 β : Type} (Q : A1 → A2 → A3 → A4 → A5 → A6 → β → Prop) :
    admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → Result β =>
      ∀ a1 a2 a3 a4 a5 a6 r, f a1 a2 a3 a4 a5 a6 = ok r → Q a1 a2 a3 a4 a5 a6 r) :=
  admissible_pi_apply (fun a1 (g : A2 → A3 → A4 → A5 → A6 → Result β) =>
      ∀ a2 a3 a4 a5 a6 r, g a2 a3 a4 a5 a6 = ok r → Q a1 a2 a3 a4 a5 a6 r)
    fun a1 => adm5 (Q a1)

set_option synthInstance.maxSize 2048 in
open Lean.Order in
theorem adm7 {A1 A2 A3 A4 A5 A6 A7 β : Type} (Q : A1 → A2 → A3 → A4 → A5 → A6 → A7 → β → Prop) :
    admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → Result β =>
      ∀ a1 a2 a3 a4 a5 a6 a7 r, f a1 a2 a3 a4 a5 a6 a7 = ok r → Q a1 a2 a3 a4 a5 a6 a7 r) :=
  admissible_pi_apply (fun a1 (g : A2 → A3 → A4 → A5 → A6 → A7 → Result β) =>
      ∀ a2 a3 a4 a5 a6 a7 r, g a2 a3 a4 a5 a6 a7 = ok r → Q a1 a2 a3 a4 a5 a6 a7 r)
    fun a1 => adm6 (Q a1)

end KernelProofs
