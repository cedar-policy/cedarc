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

import KernelProofs.IndexClosure

/-!
# `closure` accepts when the ancestor runs fit

`closure_fits`: when some `anc_start`, `ancs` satisfy `ClosureFacts` (the runs of the ids reached
fit in `u32`), `closure` returns them. The length of a run is the number of ids reached
(`RunP.len_eq`), so `ancs.length` in every state of the loop is at most the end of the last run of
`ClosureFacts` (`CInv.len_le`).
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed

namespace KernelProofs.IndexBuild

open KernelProofs.Index

open Classical in
/-- The ids below `n` reached from the entity of id `j`. -/
noncomputable def reachSet (ent item_id pst : alloc.vec.Vec Std.U32) (ne n j : Nat) : Finset Nat :=
  (Finset.range n).filter (fun x => gv ent j < ne ∧ Reach ent item_id pst ne n j x)

theorem RunP.strict {ent item_id pst : alloc.vec.Vec Std.U32} {ne n : Nat} {ancs : alloc.vec.Vec Std.U32}
    {j s e : Nat} (h : RunP ent item_id pst ne n ancs j s e) {k k' : Nat} (hk : s ≤ k) (hkk : k < k')
    (hk' : k' < e) : gv ancs k < gv ancs k' := by
  obtain ⟨-, -, -, hinc, -⟩ := h
  induction k' with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge k m with h1 | h1
    · have := ih h1 (by omega)
      have := hinc m (by omega) hk'
      omega
    · have : k = m := by omega
      subst this
      exact hinc k hk hk'

theorem RunP.len_eq_card {ent item_id pst : alloc.vec.Vec Std.U32} {ne n : Nat} {ancs : alloc.vec.Vec Std.U32}
    {j s e : Nat} (h : RunP ent item_id pst ne n ancs j s e) :
    e - s = (reachSet ent item_id pst ne n j).card := by
  obtain ⟨hse, -, hlt, -, hiff⟩ := id h
  have hinj : Set.InjOn (gv ancs) (Finset.Ico s e : Set Nat) := by
    intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    rcases Nat.lt_trichotomy a b with h1 | h1 | h1
    · exact absurd hab (ne_of_lt (h.strict ha.1 h1 hb.2))
    · exact h1
    · exact absurd hab.symm (ne_of_lt (h.strict hb.1 h1 ha.2))
  have himg : (Finset.Ico s e).image (gv ancs) = reachSet ent item_id pst ne n j := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Ico, reachSet, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      exact ⟨hlt k hk1 hk2, (hiff _).mp ⟨k, hk1, hk2, rfl⟩⟩
    · rintro ⟨-, hx⟩
      obtain ⟨k, hk1, hk2, hk3⟩ := (hiff x).mpr hx
      exact ⟨k, ⟨hk1, hk2⟩, hk3⟩
  rw [← himg, Finset.card_image_of_injOn hinj, Nat.card_Ico]

theorem RunP.len_eq {ent item_id pst : alloc.vec.Vec Std.U32} {ne n : Nat}
    {ancs ancs' : alloc.vec.Vec Std.U32} {j s e s' e' : Nat}
    (h : RunP ent item_id pst ne n ancs j s e) (h' : RunP ent item_id pst ne n ancs' j s' e') :
    e - s = e' - s' := by
  rw [h.len_eq_card, h'.len_eq_card]

/-- Every state of the loop has no more ancestor ids than the runs of a result of `closure`. -/
theorem CInv.len_le {ent item_id pst : alloc.vec.Vec Std.U32} {ne n i : Nat}
    {anc_start ancs mark sa an : alloc.vec.Vec Std.U32}
    (I : CInv ent item_id pst ne n i anc_start ancs mark) (hi : i ≤ n)
    (F : ClosureFacts ent item_id pst ne n sa an) : ancs.length ≤ gv sa i := by
  have hstart : ∀ j, j < i → gv anc_start j = gv sa j := by
    intro j
    induction j with
    | zero => intro h0; rw [I.start0 h0, F.start0]
    | succ j ih =>
      intro hj
      have h1 := I.runs j (by omega)
      rw [ite_eq_left hj] at h1
      have h2 := F.runs j (by omega)
      have := h1.len_eq h2
      have h3 := h1.1
      have h4 := h2.1
      rw [ih (by omega)] at this h3
      omega
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; rw [I.anc0 rfl]; exact Nat.zero_le _
  · have h1 := I.runs (i - 1) (by omega)
    rw [ite_eq_right (by omega)] at h1
    have h2 := F.runs (i - 1) (by omega)
    have := h1.len_eq h2
    have h3 := h1.1
    have h4 := h2.1
    rw [hstart (i - 1) (by omega)] at this h3
    have e : i - 1 + 1 = i := by omega
    rw [e] at this h4
    omega

theorem ClosureFacts.le_last {ent item_id pst : alloc.vec.Vec Std.U32} {ne n : Nat}
    {sa an : alloc.vec.Vec Std.U32} (F : ClosureFacts ent item_id pst ne n sa an) {i : Nat}
    (hi : i ≤ n) : gv sa i ≤ an.length := by
  have : ∀ m, i ≤ m → m ≤ n → gv sa i ≤ gv sa m := by
    intro m
    induction m with
    | zero => intro h1 _; have : i = 0 := by omega
              subst this; exact le_refl _
    | succ m ih =>
      intro h1 h2
      rcases Nat.lt_or_ge i (m + 1) with h3 | h3
      · have := ih (by omega) (by omega)
        have := F.mono m (by omega)
        omega
      · have : i = m + 1 := by omega
        subst this; exact le_refl _
  have := this n hi (le_refl _)
  rw [F.last] at this
  exact this

/-- `closure` does not fail with `TooLarge` when some `anc_start`, `ancs` satisfy `ClosureFacts`. -/
theorem closure_fits (hplat : System.Platform.numBits = 64)
    (ent item_id pst : alloc.vec.Vec Std.U32) (ks : build_index.Keys) (ne : Std.Usize)
    (hn : ent.length < 2^32 - 1) (hne : ne.val + 1 < 2^32)
    (hfit : ∃ sa an, ClosureFacts ent item_id pst ne.val ent.length sa an) :
    build_index.closure ent item_id pst ne ks ⦃ r =>
      ∃ anc_start ancs, r = .Ok (anc_start, ancs) ∧
        ClosureFacts ent item_id pst ne.val ent.length anc_start ancs ⦄ := by
  obtain ⟨sa, an, F⟩ := hfit
  apply WP.spec_mono (closure_complete hplat ent item_id pst ks ne hn hne)
  intro r hr
  rcases hr with ⟨-, i, as1, ancs, mark, hi, I, hbig⟩ | h
  · exfalso
    have h1 := I.len_le hi F
    have h2 := F.le_last hi
    have h3 := F.small
    omega
  · exact h

/-- The ancestor ids in a state of the loop are the ids reached from the ids processed so far. -/
theorem CInv.len_eq_sum {ent item_id pst : alloc.vec.Vec Std.U32} {ne n i : Nat}
    {anc_start ancs mark : alloc.vec.Vec Std.U32}
    (I : CInv ent item_id pst ne n i anc_start ancs mark) :
    ancs.length = (Finset.range i).sum (fun j => (reachSet ent item_id pst ne n j).card) := by
  have hstart : ∀ j, j < i → gv anc_start j = (Finset.range j).sum
      (fun l => (reachSet ent item_id pst ne n l).card) := by
    intro j
    induction j with
    | zero => intro h0; rw [I.start0 h0]; simp
    | succ j ih =>
      intro hj
      have h1 := I.runs j (by omega)
      rw [ite_eq_left hj] at h1
      have := h1.len_eq_card
      have h3 := h1.1
      rw [Finset.sum_range_succ, ← ih (by omega)]
      omega
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; simp [I.anc0 rfl]
  · have h1 := I.runs (i - 1) (by omega)
    rw [ite_eq_right (by omega)] at h1
    have := h1.len_eq_card
    have h3 := h1.1
    rw [hstart (i - 1) (by omega)] at h3 this
    have e : i = i - 1 + 1 := by omega
    rw [e, Finset.sum_range_succ]
    omega

/-- `closure` returns runs that fit when the ids reached from all ids are at most `u32::MAX` in
    all. -/
theorem closure_fits_of_sum (hplat : System.Platform.numBits = 64)
    (ent item_id pst : alloc.vec.Vec Std.U32) (ks : build_index.Keys) (ne : Std.Usize)
    (hn : ent.length < 2^32 - 1) (hne : ne.val + 1 < 2^32)
    (hsum : (Finset.range ent.length).sum (fun j => (reachSet ent item_id pst ne.val ent.length j).card)
      ≤ 2^32 - 1) :
    build_index.closure ent item_id pst ne ks ⦃ r =>
      ∃ anc_start ancs, r = .Ok (anc_start, ancs) ∧
        ClosureFacts ent item_id pst ne.val ent.length anc_start ancs ⦄ := by
  apply WP.spec_mono (closure_complete hplat ent item_id pst ks ne hn hne)
  intro r hr
  rcases hr with ⟨-, i, as1, ancs, mark, hi, I, hbig⟩ | h
  · exfalso
    have h1 := I.len_eq_sum
    have h2 : (Finset.range i).sum (fun j => (reachSet ent item_id pst ne.val ent.length j).card) ≤
        (Finset.range ent.length).sum (fun j => (reachSet ent item_id pst ne.val ent.length j).card) :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hi)
    omega
  · exact h

end KernelProofs.IndexBuild
