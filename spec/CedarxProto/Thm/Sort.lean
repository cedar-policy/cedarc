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
import Cedar.Thm.Data.LT
import Cedar.Thm.Data.Set
import Cedar.Thm.Data.Map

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

/-! ### `Array.qsort` sorts -/

section QSort

variable {α : Type _} {n : Nat}

/-- `r` equals `as` outside `[lo, hi]`, and each entry of `r` in `[lo, hi]` is an entry of `as`
    in `[lo, hi]`. -/
def Within (lo hi : Nat) (as r : Vector α n) : Prop :=
  (∀ i (h : i < n), (i < lo ∨ hi < i) → r[i] = as[i]) ∧
  (∀ i (h : i < n), lo ≤ i → i ≤ hi → ∃ j, ∃ (hj : j < n), lo ≤ j ∧ j ≤ hi ∧ r[i] = as[j])

theorem within_refl (lo hi : Nat) (as : Vector α n) : Within lo hi as as :=
  ⟨fun _ _ _ => rfl, fun i h hl hh => ⟨i, h, hl, hh, rfl⟩⟩

theorem within_trans {lo hi : Nat} {as bs cs : Vector α n} (h1 : Within lo hi as bs)
    (h2 : Within lo hi bs cs) : Within lo hi as cs := by
  refine ⟨fun i h hio => ?_, fun i h hl hh => ?_⟩
  · rw [h2.1 i h hio, h1.1 i h hio]
  · obtain ⟨j, hj, hl', hh', e⟩ := h2.2 i h hl hh
    obtain ⟨j', hj', hl'', hh'', e'⟩ := h1.2 j hj hl' hh'
    exact ⟨j', hj', hl'', hh'', e.trans e'⟩

theorem within_mono {lo hi lo' hi' : Nat} {as bs : Vector α n} (h : Within lo' hi' as bs)
    (hl : lo ≤ lo') (hh : hi' ≤ hi) : Within lo hi as bs := by
  refine ⟨fun i hi0 hio => h.1 i hi0 (by omega), fun i hi0 hl2 hh2 => ?_⟩
  by_cases hin : lo' ≤ i ∧ i ≤ hi'
  · obtain ⟨j, hj, hl', hh', e⟩ := h.2 i hi0 hin.1 hin.2
    exact ⟨j, hj, by omega, by omega, e⟩
  · exact ⟨i, hi0, hl2, hh2, h.1 i hi0 (by omega)⟩

theorem within_swap (as : Vector α n) (i j : Nat) (hI : i < n) (hJ : j < n) (lo hi : Nat)
    (hi1 : lo ≤ i) (hi2 : i ≤ hi) (hj1 : lo ≤ j) (hj2 : j ≤ hi) :
    Within lo hi as (as.swap i j hI hJ) := by
  refine ⟨fun k hk hko => ?_, fun k hk hl hh => ?_⟩
  · rw [Vector.getElem_swap_of_ne (by omega) (by omega)]
  · rw [Vector.getElem_swap]
    split
    · exact ⟨j, hJ, hj1, hj2, rfl⟩
    · split
      · exact ⟨i, hI, hi1, hi2, rfl⟩
      · exact ⟨k, hk, hl, hh, rfl⟩

/-- The result of `Array.qpartition`: the split index is below `hi`, entries below it are `lt`
    the pivot, entries above it are not, and the entry at the split index is the pivot. -/
def PartOK (lt : α → α → Bool) (lo hi : Nat) (pivot : α) (as : Vector α n)
    (res : {m : Nat // lo ≤ m ∧ m ≤ hi} × Vector α n) : Prop :=
  res.1.1 < hi ∧ Within lo hi as res.2 ∧
  (∀ x (hx : x < n), lo ≤ x → x < res.1.1 → lt res.2[x] pivot = true) ∧
  (∀ x (hx : x < n), res.1.1 < x → x ≤ hi → lt res.2[x] pivot = false) ∧
  (∀ (hm : res.1.1 < n), res.2[res.1.1] = pivot)

theorem partOK_of_within {lt : α → α → Bool} {lo hi : Nat} {pivot : α} {as as' : Vector α n}
    {res : {m : Nat // lo ≤ m ∧ m ≤ hi} × Vector α n} (hw : Within lo hi as as')
    (h : PartOK lt lo hi pivot as' res) : PartOK lt lo hi pivot as res :=
  ⟨h.1, within_trans hw h.2.1, h.2.2⟩

theorem qpartition_loop_spec (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n) (pivot : α) :
    ∀ (m : Nat) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi),
      hi - k = m → as[hi] = pivot →
      (∀ x (hx : x < n), lo ≤ x → x < i → lt as[x] pivot = true) →
      (∀ x (hx : x < n), i ≤ x → x < k → lt as[x] pivot = false) →
      (∃ x, ∃ (hx : x < n), i ≤ x ∧ x < hi ∧ lt as[x] pivot = false) →
      PartOK lt lo hi pivot as (Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w)
  | m, as, i, k, ilo, ik, w, hm, hp, hlt, hge, hw => by
    rw [Array.qpartition.loop.eq_def]
    split
    · rename_i hk
      split
      · rename_i hc
        refine partOK_of_within (within_swap as i k (by omega) (by omega) lo hi (by omega)
          (by omega) (by omega) (by omega)) ?_
        refine qpartition_loop_spec lt lo hi hhi pivot (hi - (k + 1)) _ _ _ _ _ _ rfl ?_ ?_ ?_ ?_
        · rw [Vector.getElem_swap_of_ne (by omega) (by omega)]; exact hp
        · intro x hx h1 h2
          rw [Vector.getElem_swap]
          split
          · rename_i e; subst e; exact hc
          · rename_i e1
            split
            · rename_i e2; omega
            · exact hlt x hx h1 (by omega)
        · intro x hx h1 h2
          rw [Vector.getElem_swap]
          split
          · omega
          · rename_i e1
            split
            · rename_i e2
              have e3 : i < k := by omega
              exact hge i (by omega) (Nat.le_refl _) e3
            · exact hge x hx (by omega) (by omega)
        · obtain ⟨x, hx, h1, h2, h3⟩ := hw
          by_cases hxi : x = i
          · subst hxi
            have hxk : x ≠ k := by
              intro e; subst e; rw [hc] at h3; exact absurd h3 (by simp)
            refine ⟨k, by omega, by omega, by omega, ?_⟩
            rw [Vector.getElem_swap]
            split
            · omega
            · split
              · exact h3
              · omega
          · by_cases hxk : x = k
            · subst hxk; rw [hc] at h3; exact absurd h3 (by simp)
            · refine ⟨x, hx, by omega, h2, ?_⟩
              rw [Vector.getElem_swap_of_ne hxi hxk]; exact h3
      · rename_i hc
        have hc' : lt as[k] pivot = false := by simpa using hc
        refine qpartition_loop_spec lt lo hi hhi pivot (hi - (k + 1)) _ _ _ _ _ _ rfl hp hlt ?_ hw
        intro x hx h1 h2
        by_cases hxk : x = k
        · subst hxk; exact hc'
        · exact hge x hx h1 (by omega)
    · rename_i hk
      obtain ⟨x, hx, h1, h2, h3⟩ := hw
      have hiu : i < hi := by omega
      unfold PartOK
      dsimp only
      refine ⟨hiu, within_swap as i hi (by omega) hhi lo hi ilo (by omega) (by omega) (Nat.le_refl _),
        ?_, ?_, ?_⟩
      · intro y hy h1 h2
        rw [Vector.getElem_swap_of_ne (by omega) (by omega)]
        exact hlt y hy h1 h2
      · intro y hy h1 h2
        rw [Vector.getElem_swap]
        split
        · omega
        · split
          · exact hge i (by omega) (Nat.le_refl _) (by omega)
          · exact hge y hy (by omega) (by omega)
      · intro hm
        rw [Vector.getElem_swap_left]; exact hp
termination_by m => m
decreasing_by all_goals omega

/-- The three conditional swaps that `Array.qpartition` performs before it partitions. -/
def med3a (lt : α → α → Bool) (as : Vector α n) (lo hi : Nat) (hlo : lo < n) (hhi : hi < n) :
    Vector α n :=
  if lt as[(lo + hi) / 2] as[lo] then as.swap lo ((lo + hi) / 2) hlo (by omega) else as

def med3b (lt : α → α → Bool) (as : Vector α n) (lo hi : Nat) (hlo : lo < n) (hhi : hi < n) :
    Vector α n :=
  if lt as[hi] as[lo] then as.swap lo hi hlo hhi else as

def med3c (lt : α → α → Bool) (as : Vector α n) (lo hi : Nat) (hlo : lo < n) (hhi : hi < n) :
    Vector α n :=
  if lt as[(lo + hi) / 2] as[hi] then as.swap ((lo + hi) / 2) hi (by omega) hhi else as

def med3 (lt : α → α → Bool) (as : Vector α n) (lo hi : Nat) (hlo : lo < n) (hhi : hi < n) :
    Vector α n :=
  med3c lt (med3b lt (med3a lt as lo hi hlo hhi) lo hi hlo hhi) lo hi hlo hhi

theorem qpartition_eq (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) :
    Array.qpartition as lt lo hi w hlo hhi =
      Array.qpartition.loop lt lo hi hhi (med3 lt as lo hi hlo hhi)[hi] (med3 lt as lo hi hlo hhi)
        lo lo (Nat.le_refl _) (Nat.le_refl _) w := rfl

theorem med3_within (lt : α → α → Bool) (as : Vector α n) (lo hi : Nat) (hlo : lo < n)
    (hhi : hi < n) (w : lo ≤ hi) : Within lo hi as (med3 lt as lo hi hlo hhi) := by
  have ha : ∀ x : Vector α n, Within lo hi x (med3a lt x lo hi hlo hhi) := by
    intro x; unfold med3a; split
    · exact within_swap _ _ _ _ _ lo hi (by omega) (by omega) (by omega) (by omega)
    · exact within_refl _ _ _
  have hb : ∀ x : Vector α n, Within lo hi x (med3b lt x lo hi hlo hhi) := by
    intro x; unfold med3b; split
    · exact within_swap _ _ _ _ _ lo hi (by omega) (by omega) (by omega) (by omega)
    · exact within_refl _ _ _
  have hc : ∀ x : Vector α n, Within lo hi x (med3c lt x lo hi hlo hhi) := by
    intro x; unfold med3c; split
    · exact within_swap _ _ _ _ _ lo hi (by omega) (by omega) (by omega) (by omega)
    · exact within_refl _ _ _
  exact within_trans (ha as) (within_trans (hb _) (hc _))

theorem med3_witness (lt : α → α → Bool) (asymm : ∀ a b : α, lt a b = true → lt b a = false)
    (as : Vector α n) (lo hi : Nat) (hlo : lo < n) (hhi : hi < n) (_w : lo < hi) :
    lt (med3 lt as lo hi hlo hhi)[(lo + hi) / 2] (med3 lt as lo hi hlo hhi)[hi] = false := by
  unfold med3
  generalize med3b lt (med3a lt as lo hi hlo hhi) lo hi hlo hhi = x
  unfold med3c
  split
  · rename_i hc
    rw [Vector.getElem_swap_left, Vector.getElem_swap_right]
    exact asymm _ _ hc
  · rename_i hc
    simpa using hc

theorem qpartition_spec (lt : α → α → Bool) (asymm : ∀ a b : α, lt a b = true → lt b a = false)
    (as : Vector α n) (lo hi : Nat) (w : lo < hi) (hlo : lo < n) (hhi : hi < n) :
    PartOK lt lo hi (med3 lt as lo hi hlo hhi)[hi] as
      (Array.qpartition as lt lo hi (by omega) hlo hhi) := by
  rw [qpartition_eq]
  refine partOK_of_within (med3_within lt as lo hi hlo hhi (by omega)) ?_
  refine qpartition_loop_spec lt lo hi hhi _ _ _ lo lo _ _ _ rfl rfl
    (fun x hx h1 h2 => by omega) (fun x hx h1 h2 => by omega) ?_
  exact ⟨(lo + hi) / 2, by omega, by omega, by omega, med3_witness lt asymm as lo hi hlo hhi w⟩

/-- `r` is `as` with `[lo, hi]` permuted and sorted: no later entry of the range is `lt` an earlier
    one. -/
def SortSpec (lt : α → α → Bool) (lo hi : Nat) (as r : Vector α n) : Prop :=
  Within lo hi as r ∧
  ∀ i j (hi' : i < n) (hj : j < n), lo ≤ i → i < j → j ≤ hi → lt r[j] r[i] = false

theorem sort_combine (lt : α → α → Bool) (trans : ∀ a b c : α, lt a b = true → lt b c = true →
      lt a c = true)
    {as as' B R : Vector α n} {lo mid hi : Nat} (hmn : mid < n) (hlm : lo ≤ mid) (hmh : mid < hi)
    (hW : Within lo hi as as')
    (hl : ∀ x (hx : x < n), lo ≤ x → x < mid → lt as'[x] as'[mid] = true)
    (hr : ∀ x (hx : x < n), mid < x → x ≤ hi → lt as'[x] as'[mid] = false)
    (hB : SortSpec lt lo mid as' B) (hR : SortSpec lt (mid + 1) hi B R) :
    SortSpec lt lo hi as R := by
  refine ⟨within_trans hW (within_trans (within_mono hB.1 (Nat.le_refl _) (by omega))
    (within_mono hR.1 (by omega) (Nat.le_refl _))), ?_⟩
  intro i j hI hJ hli hij hjh
  by_cases h1 : mid + 1 ≤ i
  · exact hR.2 i j hI hJ h1 hij hjh
  by_cases h2 : j ≤ mid
  · rw [hR.1.1 i hI (Or.inl (by omega)), hR.1.1 j hJ (Or.inl (by omega))]
    exact hB.2 i j hI hJ hli hij h2
  · obtain ⟨j', hj', hl', hh', e⟩ := hR.1.2 j hJ (by omega) hjh
    obtain ⟨i', hi', hl2, hh2, e'⟩ := hB.1.2 i hI hli (by omega)
    rw [hR.1.1 i hI (Or.inl (by omega)), e, hB.1.1 j' hj' (Or.inr (by omega)), e']
    have hrj := hr j' hj' (by omega) hh'
    by_cases hi'm : i' = mid
    · subst hi'm; exact hrj
    · have hli' := hl i' hi' hl2 (by omega)
      by_contra hc
      have hc' : lt as'[j'] as'[i'] = true := by simpa using hc
      rw [trans _ _ _ hc' hli'] at hrj
      exact absurd hrj (by simp)

theorem sort_sorted (lt : α → α → Bool) (asymm : ∀ a b : α, lt a b = true → lt b a = false)
    (trans : ∀ a b c : α, lt a b = true → lt b c = true → lt a c = true) :
    ∀ (m : Nat) (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n),
      hi - lo = m → SortSpec lt lo hi as (Array.qsort.sort lt as lo hi w hlo hhi)
  | m, as, lo, hi, w, hlo, hhi, hm => by
    rw [Array.qsort.sort.eq_def]
    split
    · rename_i hlt
      split
      rename_i mid hmid as' heq
      have hs := qpartition_spec lt asymm as lo hi hlt hlo hhi
      rw [heq] at hs
      obtain ⟨hm1, hw1, hl1, hr1, hp1⟩ := hs
      dsimp only at hm1 hw1 hl1 hr1 hp1
      split
      · omega
      · rename_i h2
        have hmn : mid < n := by omega
        have hp := hp1 hmn
        have hl2 : ∀ x (hx : x < n), lo ≤ x → x < mid → lt as'[x] as'[mid] = true := by
          intro x hx h1 h2; have := hl1 x hx h1 h2; rwa [← hp] at this
        have hr2 : ∀ x (hx : x < n), mid < x → x ≤ hi → lt as'[x] as'[mid] = false := by
          intro x hx h1 h2; have := hr1 x hx h1 h2; rwa [← hp] at this
        exact sort_combine lt trans hmn hmid.1 hm1 hw1 hl2 hr2
          (sort_sorted lt asymm trans (mid - lo) as' lo mid _ _ _ rfl)
          (sort_sorted lt asymm trans (hi - (mid + 1)) _ (mid + 1) hi _ _ _ rfl)
    · rename_i hlt
      refine ⟨within_refl _ _ _, fun i j hi' hj h1 h2 h3 => by omega⟩
termination_by m => m
decreasing_by all_goals omega

end QSort

/-- `Array.qsort` sorts: no element comes after an element that is `lt` it. -/
theorem qsort_sorted {α} (as : Array α) (lt : α → α → Bool)
    (asymm : ∀ a b : α, lt a b = true → lt b a = false)
    (trans : ∀ a b c : α, lt a b = true → lt b c = true → lt a c = true) :
    (as.qsort lt).toList.Pairwise (fun x y => lt y x = false) := by
  unfold Array.qsort
  split
  · rename_i h
    have : as = #[] := Array.eq_empty_of_size_eq_zero h
    subst this; simp
  · rename_i h
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have key := (sort_sorted lt asymm trans _ as.toVector (min 0 (as.size - 1))
      (max (min 0 (as.size - 1)) (min (as.size - 1) (as.size - 1))) (by omega) (by simp; omega)
      (by simp; omega) rfl).2 i j (by simpa using hi) (by simpa using hj) (by omega) hij
      (by simp at hj; omega)
    simpa using key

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


/-- A list that is sorted by `¬ lt y x` and has the strict order `lt` between `acc` and the head
    stays strictly sorted when the fold of `Array.eraseReps` drops equal neighbours. -/
theorem eraseReps_fold_sorted {α} [BEq α] [LawfulBEq α] (lt : α → α → Bool)
    (trans : ∀ a b c : α, lt a b = true → lt b c = true → lt a c = true)
    (total : ∀ a b : α, lt a b = false → lt b a = false → a = b) :
    ∀ (l : List α) (last : α) (acc : Array α),
      (last :: l).Pairwise (fun x y => lt y x = false) →
      acc.toList.Pairwise (fun x y => lt x y = true) →
      (∀ x ∈ acc, lt x last = true) →
      ((l.foldl (fun (p : α × Array α) a =>
        if a == p.1 then (p.1, p.2) else (a, p.2.push p.1)) (last, acc)).2.push
          (l.foldl (fun (p : α × Array α) a =>
            if a == p.1 then (p.1, p.2) else (a, p.2.push p.1)) (last, acc)).1).toList.Pairwise
        (fun x y => lt x y = true)
  | [], last, acc, _, hs, ha => by
    simp only [List.foldl_nil, Array.toList_push]
    rw [List.pairwise_append]
    refine ⟨hs, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    exact ha x (Array.mem_toList_iff.mp hx)
  | a :: l, last, acc, hw, hs, ha => by
    simp only [List.foldl_cons]
    split
    · rename_i h
      have e : a = last := eq_of_beq h
      subst e
      refine eraseReps_fold_sorted lt trans total l a acc ?_ hs ha
      rw [List.pairwise_cons] at hw ⊢
      exact ⟨fun y hy => hw.1 y (List.mem_cons_of_mem _ hy), hw.2.of_cons⟩
    · rename_i h
      have hw' := List.pairwise_cons.mp hw
      have h1 : lt a last = false := hw'.1 a List.mem_cons_self
      have h2 : lt last a = true := by
        by_contra hc
        have hc' : lt last a = false := by simpa using hc
        exact h (by rw [total a last h1 hc']; exact beq_self_eq_true last)
      refine eraseReps_fold_sorted lt trans total l a (acc.push last) hw'.2 ?_ ?_
      · rw [Array.toList_push, List.pairwise_append]
        refine ⟨hs, by simp, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy
        subst hy
        exact ha x (Array.mem_toList_iff.mp hx)
      · intro x hx
        rw [Array.mem_push] at hx
        rcases hx with hx | hx
        · exact trans _ _ _ (ha x hx) h2
        · subst hx; exact h2

/-- `Array.eraseReps` of an array sorted by `¬ lt y x` is strictly sorted by `lt`. -/
theorem eraseReps_sorted {α} [BEq α] [LawfulBEq α] (lt : α → α → Bool)
    (trans : ∀ a b c : α, lt a b = true → lt b c = true → lt a c = true)
    (total : ∀ a b : α, lt a b = false → lt b a = false → a = b) (as : Array α)
    (hs : as.toList.Pairwise (fun x y => lt y x = false)) :
    as.eraseReps.toList.Pairwise (fun x y => lt x y = true) := by
  unfold Array.eraseReps
  split
  · rename_i h
    obtain ⟨l⟩ := as
    cases l with
    | nil => simp at h
    | cons a l =>
      simp only [List.getElem_toArray, List.getElem_cons_zero, ← Array.foldl_toList,
        List.foldl_cons]
      have ha : (a == a) = true := beq_self_eq_true a
      simp only [ha, ↓reduceIte]
      exact eraseReps_fold_sorted lt trans total l a #[] (by simpa using hs) (by simp) (by simp)
  · simp

/-- `eraseRepsBy` on keys keeps a list's members, and adds none. -/
theorem eraseRepsBy_loop_mem {α} (r : α → α → Bool) :
    ∀ (a : α) (l acc : List α) (x : α), x ∈ List.eraseRepsBy.loop r a l acc →
      x ∈ acc ∨ x = a ∨ x ∈ l
  | a, [], acc, x, h => by
    simp only [List.eraseRepsBy.loop, List.mem_reverse, List.mem_cons] at h
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  | a, a' :: l, acc, x, h => by
    simp only [List.eraseRepsBy.loop] at h
    split at h
    · rcases eraseRepsBy_loop_mem r a l acc x h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h))
    · rcases eraseRepsBy_loop_mem r a' l (a :: acc) x h with h | h | h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · exact Or.inr (Or.inr (h ▸ List.mem_cons_self))
      · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h))

theorem eraseRepsBy_mem {α} (r : α → α → Bool) (l : List α) (x : α)
    (h : x ∈ l.eraseRepsBy r) : x ∈ l := by
  cases l with
  | nil => simp [List.eraseRepsBy] at h
  | cons a l =>
    simp only [List.eraseRepsBy] at h
    rcases eraseRepsBy_loop_mem r a l [] x h with h | h | h
    · simp at h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ h

/-- `eraseRepsBy` on keys turns a list sorted by `¬ lt y.1 x.1` into one strictly sorted by `lt`. -/
theorem eraseRepsBy_loop_sorted {α β} [BEq α] [LawfulBEq α] (lt : α → α → Bool)
    (trans : ∀ a b c : α, lt a b = true → lt b c = true → lt a c = true)
    (total : ∀ a b : α, lt a b = false → lt b a = false → a = b) :
    ∀ (l : List (α × β)) (a : α × β) (acc : List (α × β)),
      (a :: l).Pairwise (fun x y => lt y.1 x.1 = false) →
      acc.reverse.Pairwise (fun x y => lt x.1 y.1 = true) →
      (∀ x ∈ acc, lt x.1 a.1 = true) →
      (List.eraseRepsBy.loop (fun x y : α × β => x.1 == y.1) a l acc).Pairwise
        (fun x y => lt x.1 y.1 = true)
  | [], a, acc, _, hs, ha => by
    simp only [List.eraseRepsBy.loop, List.reverse_cons]
    rw [List.pairwise_append]
    refine ⟨hs, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    exact ha x (List.mem_reverse.mp hx)
  | a' :: l, a, acc, hw, hs, ha => by
    simp only [List.eraseRepsBy.loop]
    split
    · rename_i h
      refine eraseRepsBy_loop_sorted lt trans total l a acc ?_ hs ha
      rw [List.pairwise_cons] at hw ⊢
      exact ⟨fun y hy => hw.1 y (List.mem_cons_of_mem _ hy), hw.2.of_cons⟩
    · rename_i h
      have hw' := List.pairwise_cons.mp hw
      have h1 : lt a'.1 a.1 = false := hw'.1 a' List.mem_cons_self
      have h2 : lt a.1 a'.1 = true := by
        by_contra hc
        have hc' : lt a.1 a'.1 = false := by simpa using hc
        have e : a.1 = a'.1 := total _ _ hc' h1
        simp [e] at h
      refine eraseRepsBy_loop_sorted lt trans total l a' (a :: acc) hw'.2 ?_ ?_
      · rw [List.reverse_cons, List.pairwise_append]
        refine ⟨hs, by simp, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy
        subst hy
        exact ha x (List.mem_reverse.mp hx)
      · intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · subst hx; exact h2
        · exact trans _ _ _ (ha x hx) h2

theorem eraseRepsBy_sorted {α β} [BEq α] [LawfulBEq α] (lt : α → α → Bool)
    (trans : ∀ a b c : α, lt a b = true → lt b c = true → lt a c = true)
    (total : ∀ a b : α, lt a b = false → lt b a = false → a = b) (l : List (α × β))
    (hs : l.Pairwise (fun x y => lt y.1 x.1 = false)) :
    (l.eraseRepsBy (fun x y : α × β => x.1 == y.1)).Pairwise (fun x y => lt x.1 y.1 = true) := by
  cases l with
  | nil => simp [List.eraseRepsBy]
  | cons a l =>
    simp only [List.eraseRepsBy]
    exact eraseRepsBy_loop_sorted lt trans total l a [] hs (by simp) (by simp)

theorem sortedBy_of_pairwise_gen {α β} [LT β] (f : α → β) :
    ∀ {l : List α}, l.Pairwise (fun x y => f x < f y) → List.SortedBy f l
  | [], _ => .nil
  | [_], _ => .cons_nil
  | _ :: y :: ys, h => by
    rw [List.pairwise_cons] at h
    exact .cons_cons (h.1 y (by simp)) (sortedBy_of_pairwise_gen f h.2)

/-- The members of `Data.mapOfArray kvs` are members of `kvs`. -/
theorem mem_mapOfArray {α β} [LT α] [DecidableLT α] [BEq α] (kvs : Array (α × β)) (k : α) (v : β)
    (h : (k, v) ∈ (Cedar.Data.mapOfArray kvs).toList) : (k, v) ∈ kvs.toList := by
  simp only [Cedar.Data.mapOfArray, Cedar.Data.Map.toList] at h
  have h1 := eraseRepsBy_mem _ _ _ h
  exact (Array.perm_iff_toList_perm.mp Array.mergeSort_perm).mem_iff.mp h1

/-- `Data.mapOfArray kvs` is well formed, duplicate keys or not. -/
theorem mapOfArray_wf {α β} [LT α] [DecidableLT α] [BEq α] [LawfulBEq α] [Cedar.Data.StrictLT α]
    (kvs : Array (α × β)) : (Cedar.Data.mapOfArray kvs).WellFormed := by
  have asymm := @Cedar.Data.StrictLT.asymmetric α _ _
  have trans := @Cedar.Data.StrictLT.transitive α _ _
  have total := Cedar.Data.StrictLT.if_not_lt_gt_then_eq (α := α)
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
  simp only [Cedar.Data.mapOfArray]
  rw [Cedar.Data.Map.wf_iff_sorted]
  simp only [Cedar.Data.Map.toList]
  refine sortedBy_of_pairwise_gen Prod.fst (eraseRepsBy_sorted (fun a b => decide (a < b))
    (fun a b c h1 h2 => by simp at *; exact trans _ _ _ h1 h2)
    (fun a b h1 h2 => by simp at *; exact total _ _ h1 h2) _ ?_ |>.imp (fun h => by simpa using h))
  exact hsort.imp (fun h => by simpa using h)

/-- `Data.setOfArray as` is well formed, duplicates or not. -/
theorem setOfArray_wf {α} [LT α] [DecidableLT α] [BEq α] [LawfulBEq α] [Cedar.Data.StrictLT α]
    (as : Array α) : (Cedar.Data.setOfArray as).WellFormed := by
  have asymm := @Cedar.Data.StrictLT.asymmetric α _ _
  have trans := @Cedar.Data.StrictLT.transitive α _ _
  have total := Cedar.Data.StrictLT.if_not_lt_gt_then_eq (α := α)
  rw [Cedar.Data.Set.wf_iff_sorted]
  simp only [Cedar.Data.setOfArray, Cedar.Data.Set.elts]
  refine sortedBy_of_pairwise_gen id ((eraseReps_sorted (fun a b => decide (a < b))
    (fun a b c h1 h2 => by simp at *; exact trans _ _ _ h1 h2)
    (fun a b h1 h2 => by simp at *; exact total _ _ h1 h2) _ ?_).imp (fun h => by simpa using h))
  exact qsort_sorted as (fun a b => decide (a < b)) (fun a b h => by simp at *; exact asymm _ _ h)
    (fun a b c h1 h2 => by simp at *; exact trans _ _ _ h1 h2)

theorem setOfArray_wf_value (as : Array Cedar.Spec.Value) :
    (Cedar.Data.setOfArray as).WellFormed := setOfArray_wf as

theorem setOfArray_wf_uid (as : Array Cedar.Spec.EntityUID) :
    (Cedar.Data.setOfArray as).WellFormed := setOfArray_wf as

theorem mapOfArray_wf_string {β} (kvs : Array (String × β)) :
    (Cedar.Data.mapOfArray kvs).WellFormed := mapOfArray_wf kvs

theorem mapOfArray_wf_uid {β} (kvs : Array (Cedar.Spec.EntityUID × β)) :
    (Cedar.Data.mapOfArray kvs).WellFormed := mapOfArray_wf kvs

end Cedarx.Proto.Thm
