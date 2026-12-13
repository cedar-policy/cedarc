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

/-
  CedarxProto.Thm.Sort — what `Data.setOfArray` keeps: `Array.qsort` permutes its
  argument, and `Array.eraseReps` keeps every member. Lean's core library has no
  lemma about either.
-/
import CedarxProto.Entities
import Batteries.Tactic.OpenPrivate

namespace Cedarx.Proto.Thm

open private Array.qpartition.loop Array.qsort.sort from Init.Data.Array.QSort.Basic

theorem swap_perm' {α} {n} (as : Vector α n) (i j : Nat) (hi : i < n) (hj : j < n) :
    (as.swap i j hi hj).toArray.Perm as.toArray := by
  rw [Vector.toArray_swap]; exact Array.swap_perm _ _

theorem qpartition_loop_perm {α} {n} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n)
    (pivot : α) : ∀ (m : Nat) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k)
      (w : k ≤ hi), hi - k = m →
      (Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w).2.toArray.Perm as.toArray
  | m, as, i, k, ilo, ik, w, hm => by
    rw [Array.qpartition.loop.eq_def]
    split
    · split
      · exact (qpartition_loop_perm lt lo hi hhi pivot (hi - (k + 1)) _ _ _ _ _ _ rfl).trans
          (swap_perm' _ _ _ _ _)
      · exact qpartition_loop_perm lt lo hi hhi pivot (hi - (k + 1)) _ _ _ _ _ _ rfl
    · exact swap_perm' _ _ _ (by omega) hhi
termination_by m => m
decreasing_by all_goals omega

theorem qpartition_perm {α} {n} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qpartition as lt lo hi w hlo hhi).2.toArray.Perm as.toArray := by
  unfold Array.qpartition
  simp only
  refine (qpartition_loop_perm lt lo hi hhi _ _ _ _ _ _ _ _ rfl).trans ?_
  have ite_perm : ∀ (c : Prop) [Decidable c] (x y : Vector α n), x.toArray.Perm y.toArray →
      (if c then x else y).toArray.Perm y.toArray := by
    intro c _ x y h; split
    · exact h
    · exact Array.Perm.refl _
  refine (ite_perm _ _ _ (swap_perm' _ _ _ _ _)).trans ?_
  refine (ite_perm _ _ _ (swap_perm' _ _ _ _ _)).trans ?_
  exact ite_perm _ _ _ (swap_perm' _ _ _ _ _)

theorem sort_perm {α} (lt : α → α → Bool) {n} : ∀ (m : Nat) (as : Vector α n) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n), hi - lo = m →
    (Array.qsort.sort lt as lo hi w hlo hhi).toArray.Perm as.toArray
  | m, as, lo, hi, w, hlo, hhi, hm => by
    rw [Array.qsort.sort.eq_def]
    split
    · split
      rename_i mid hmid as' heq
      have hp : as'.toArray.Perm as.toArray := by
        have := qpartition_perm as lt lo hi w hlo hhi
        rw [heq] at this; exact this
      split
      · exact hp
      · rename_i h₂
        refine (sort_perm lt (hi - (mid + 1)) _ _ _ _ _ _ rfl).trans ?_
        exact (sort_perm lt (mid - lo) _ _ _ _ _ _ rfl).trans hp
    · exact Array.Perm.refl _
termination_by m => m
decreasing_by all_goals omega

/-- `Array.qsort` permutes its argument. -/
theorem qsort_perm {α} (as : Array α) (lt : α → α → Bool) : (as.qsort lt).Perm as := by
  unfold Array.qsort
  split
  · exact Array.Perm.refl _
  · exact sort_perm lt _ _ _ _ _ _ _ rfl

theorem eraseReps_fold_mem {α} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (last : α) (acc : Array α) (x : α),
      (x ∈ (l.foldl (fun (p : α × Array α) a =>
        if a == p.1 then (p.1, p.2) else (a, p.2.push p.1)) (last, acc)).2.push
          (l.foldl (fun (p : α × Array α) a =>
            if a == p.1 then (p.1, p.2) else (a, p.2.push p.1)) (last, acc)).1) ↔
        (x ∈ acc ∨ x = last ∨ x ∈ l)
  | [], last, acc, x => by simp [or_comm]
  | a :: l, last, acc, x => by
    simp only [List.foldl_cons]
    split
    · rename_i h
      have := eq_of_beq h
      rw [eraseReps_fold_mem l last acc x]
      simp only [List.mem_cons]
      constructor
      · rintro (h | h | h) <;> simp_all
      · rintro (h | h | h | h) <;> simp_all
    · rw [eraseReps_fold_mem l a (acc.push last) x]
      simp only [Array.mem_push, List.mem_cons]
      constructor
      · rintro ((h | h) | h | h) <;> simp_all
      · rintro (h | h | h | h) <;> simp_all

/-- `Array.eraseReps` keeps every member. -/
theorem mem_eraseReps {α} [BEq α] [LawfulBEq α] (as : Array α) (x : α) :
    x ∈ as.eraseReps ↔ x ∈ as := by
  unfold Array.eraseReps
  split
  · rename_i h
    obtain ⟨l⟩ := as
    cases l with
    | nil => simp at h
    | cons a l =>
      simp only [List.getElem_toArray, List.getElem_cons_zero, ← Array.foldl_toList,
        List.foldl_cons]
      have := eraseReps_fold_mem l a #[] x
      have ha : (a == a) = true := beq_self_eq_true a
      simp only [ha, ↓reduceIte]
      rw [this]
      simp
  · rename_i h
    have : as = #[] := Array.eq_empty_of_size_eq_zero (by omega)
    subst this; simp

/-- The members of `Data.setOfArray as` are those of `as`. -/
theorem mem_setOfArray {α} [LT α] [DecidableLT α] [BEq α] [LawfulBEq α] (as : Array α) (x : α) :
    x ∈ (Cedar.Data.setOfArray as).elts ↔ x ∈ as := by
  simp only [Cedar.Data.setOfArray, Cedar.Data.Set.elts]
  rw [Array.mem_toList_iff, mem_eraseReps]
  exact (qsort_perm as _).mem_iff

/-- `eraseRepsBy` keeps a list whose adjacent elements are never related. -/
theorem eraseRepsBy_loop_of_pairwise {α} (r : α → α → Bool) :
    ∀ (a : α) (l acc : List α), (a :: l).Pairwise (fun x y => r x y = false) →
      List.eraseRepsBy.loop r a l acc = acc.reverse ++ a :: l
  | a, [], acc, _ => by simp [List.eraseRepsBy.loop]
  | a, a' :: l, acc, h => by
    simp only [List.eraseRepsBy.loop]
    have h1 : r a a' = false := List.rel_of_pairwise_cons h List.mem_cons_self
    simp only [h1]
    rw [eraseRepsBy_loop_of_pairwise r a' l (a :: acc) (List.Pairwise.of_cons h)]
    simp

theorem eraseRepsBy_of_pairwise {α} (r : α → α → Bool) (l : List α)
    (h : l.Pairwise (fun x y => r x y = false)) : l.eraseRepsBy r = l := by
  cases l with
  | nil => rfl
  | cons a l => simp only [List.eraseRepsBy]; rw [eraseRepsBy_loop_of_pairwise r a l [] h]; rfl

/-- `Data.mapOfArray` of an array whose entries are, in some order, the list `l` strictly sorted
    by key, is `l`. -/
theorem mapOfArray_of_perm {α β} [LT α] [DecidableLT α] [BEq α] [LawfulBEq α]
    (asymm : ∀ a b : α, a < b → ¬ b < a) (total : ∀ a b : α, ¬ a < b → ¬ b < a → a = b)
    (trans : ∀ a b c : α, a < b → b < c → a < c)
    (kvs : Array (α × β)) (l : List (α × β)) (hp : l.Perm kvs.toList)
    (hs : l.Pairwise (fun x y => x.1 < y.1)) :
    Cedar.Data.mapOfArray kvs = Cedar.Data.Map.mk l := by
  simp only [Cedar.Data.mapOfArray]
  congr 1
  have hm : ((kvs.mergeSort fun a b => !decide (b.1 < a.1)).toList).Perm l :=
    (Array.perm_iff_toList_perm.mp Array.mergeSort_perm).trans hp.symm
  have hsort := Array.pairwise_mergeSort (xs := kvs) (le := fun a b => !decide (b.1 < a.1))
    (fun a b c h1 h2 => by
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at *
      intro h3
      by_cases hab : a.1 < b.1
      · exact h2 (trans _ _ _ h3 hab)
      · by_cases hba : b.1 < a.1
        · exact h1 hba
        · rw [total _ _ hab hba] at h3; exact h2 h3)
    (fun a b => by
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      by_cases h : b.1 < a.1
      · exact Or.inr (asymm _ _ h)
      · exact Or.inl h)
  -- the keys of `l`, hence of the sorted list, are distinct
  have hs' : ((kvs.mergeSort fun a b => !decide (b.1 < a.1)).toList).Pairwise
      (fun x y => x.1 < y.1) := by
    have hnd : ((kvs.mergeSort fun a b => !decide (b.1 < a.1)).toList).Pairwise
        (fun x y => x.1 ≠ y.1) :=
      hm.symm.pairwise (hs.imp fun h e => by rw [e] at h; exact asymm _ _ h h) (fun h e => h e.symm)
    refine (hsort.and hnd).imp ?_
    rintro x y ⟨h1, h2⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h1
    by_contra h3
    exact h2 (total _ _ h3 h1)
  rw [eraseRepsBy_of_pairwise _ _ (hs'.imp fun h => by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro e; rw [e] at h; exact asymm _ _ h h)]
  exact List.Perm.eq_of_pairwise (le := fun x y : α × β => x.1 < y.1)
    (fun a b _ _ h1 h2 => absurd h2 (asymm _ _ h1)) hs' hs hm

/-- With distinct keys, `Data.mapOfArray kvs` is a strictly sorted permutation of `kvs`. -/
theorem mapOfArray_of_distinct {α β} [LT α] [DecidableLT α] [BEq α] [LawfulBEq α]
    (asymm : ∀ a b : α, a < b → ¬ b < a) (total : ∀ a b : α, ¬ a < b → ¬ b < a → a = b)
    (trans : ∀ a b c : α, a < b → b < c → a < c)
    (kvs : Array (α × β)) (hd : kvs.toList.Pairwise (fun x y => x.1 ≠ y.1)) :
    ∃ l : List (α × β), Cedar.Data.mapOfArray kvs = Cedar.Data.Map.mk l ∧ l.Perm kvs.toList ∧
      l.Pairwise (fun x y => x.1 < y.1) := by
  let l := (kvs.mergeSort fun a b => !decide (b.1 < a.1)).toList
  have hm : l.Perm kvs.toList := Array.perm_iff_toList_perm.mp Array.mergeSort_perm
  have hsort := Array.pairwise_mergeSort (xs := kvs) (le := fun a b => !decide (b.1 < a.1))
    (fun a b c h1 h2 => by
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at *
      intro h3
      by_cases hab : a.1 < b.1
      · exact h2 (trans _ _ _ h3 hab)
      · by_cases hba : b.1 < a.1
        · exact h1 hba
        · rw [total _ _ hab hba] at h3; exact h2 h3)
    (fun a b => by
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      by_cases h : b.1 < a.1
      · exact Or.inr (asymm _ _ h)
      · exact Or.inl h)
  have hnd : l.Pairwise (fun x y => x.1 ≠ y.1) := hm.symm.pairwise hd (fun h e => h e.symm)
  have hs : l.Pairwise (fun x y => x.1 < y.1) := by
    refine (hsort.and hnd).imp ?_
    rintro x y ⟨h1, h2⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h1
    by_contra h3
    exact h2 (total _ _ h3 h1)
  exact ⟨l, mapOfArray_of_perm asymm total trans kvs l hm hs, hm, hs⟩

end Cedarx.Proto.Thm
