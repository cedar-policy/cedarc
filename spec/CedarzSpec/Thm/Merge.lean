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
  CedarzSpec.Thm.Merge — merging states at one pc (docs/symbolic-vm-design.md
  §7). A merged state whose guard holds has the guard and the values of one
  of the states it merges (`mergeAll_sound`); a state whose guard holds is
  merged into one whose guard holds (`mergeAll_complete`).
-/
module

public import CedarzSpec.Thm.Defs
public import CedarzSpec.Thm.Reduce
import all CedarzSpec.Thm.Defs
import all CedarzSpec.Exec.VM
import all CedarzSpec.Exec.Term
import all CedarzSpec.Exec.Reduce

namespace Cedarz.Thm

open Cedar.Spec Cedar.Data
open Cedarx Cedarx.Packed Cedarx.InstrSem Cedarx.ProgSem
open Cedarz

variable {σ : Nat → Value} {es : Entities}

/-- `t` represents every concrete state `s` represents. -/
def RepTr (σ : Nat → Value) (es : Entities) (s t : SState) : Prop :=
  ∀ cs, Rep σ es s cs → Rep σ es t cs

theorem RepTr.refl (s : SState) : RepTr σ es s s := fun _ h => h

theorem RepTr.trans {s t u : SState} (h₁ : RepTr σ es s t) (h₂ : RepTr σ es t u) :
    RepTr σ es s u := fun cs h => h₂ cs (h₁ cs h)

theorem holds_filter {facts : List (Term × Bool)} (p : Term × Bool → Bool)
    (h : FactsHold σ es facts) : FactsHold σ es (facts.filter p) :=
  fun f hf => h f (List.mem_filter.mp hf).1

/-- The part of a guard left out of the common facts, as `merge` builds it. -/
theorem valBool_rest_part (facts common : List (Term × Bool)) (rest : Term) :
    valBool ((guardOf (facts.filter (!common.contains ·)) rest).eval σ es) =
      true ↔ FactsHold σ es (facts.filter (!common.contains ·)) ∧ valBool (rest.eval σ es) = true := by
  simp only [valBool_guardOf, Bool.and_eq_true, List.all_eq_true, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, FactsHold, valBool_factTerm]

/-- The facts of a state are its common facts and the others. -/
theorem holds_of_parts {facts common : List (Term × Bool)} (hc : FactsHold σ es common)
    (hr : FactsHold σ es (facts.filter (!common.contains ·))) : FactsHold σ es facts := by
  intro f hf
  by_cases h : common.contains f = true
  · exact hc f (by simpa using h)
  · exact hr f (List.mem_filter.mpr ⟨hf, by simp_all⟩)

theorem zip_ite_eval {d : Term} (v : Bool) (hd : valBool (d.eval σ es) = v) :
    ∀ (la lb : List Term), la.length = lb.length →
      ((la.zip lb).map fun (x, y) => mkIte d x y).map (·.eval σ es) =
        (if v then la else lb).map (·.eval σ es)
  | [], [], _ => by cases v <;> simp
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := zip_ite_eval v hd xs ys h
    cases v
    · simp only [Bool.false_eq_true, ite_false] at ih ⊢
      simp only [List.zip_cons_cons, List.map_cons, ih, eval_mkIte_false x y hd]
    · simp only [ite_true] at ih ⊢
      simp only [List.zip_cons_cons, List.map_cons, ih, eval_mkIte_true x y hd]

theorem merge_res_eval {d : Term} {a b : Array Term} (hs : a.size = b.size) (v : Bool)
    (hd : valBool (d.eval σ es) = v) :
    ((a.zip b).map fun (x, y) => mkIte d x y).toList.map (·.eval σ es) =
      (if v then a else b).toList.map (·.eval σ es) := by
  rw [Array.toList_map, Array.toList_zip, zip_ite_eval v hd _ _ (by simpa using hs)]
  cases v <;> simp

theorem merge_sound {s₁ s₂ : SState} (hm : mergeable s₁ s₂ = true)
    (hh : Holds σ es (merge s₁ s₂)) :
    (Holds σ es s₁ ∧ RepTr σ es s₁ (merge s₁ s₂)) ∨ (Holds σ es s₂ ∧ RepTr σ es s₂ (merge s₁ s₂)) := by
  simp only [mergeable, Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨⟨hpc, hsz⟩, hhnd⟩, hstk⟩ := hm
  obtain ⟨hc, hr⟩ := hh
  simp only [merge] at hc hr ⊢
  rw [valBool_mkOr, Bool.or_eq_true] at hr
  by_cases hd₁ : valBool ((guardOf (s₁.facts.filter
      (!(s₁.facts.filter (s₂.facts.contains ·)).contains ·)) s₁.rest).eval σ es) = true
  · obtain ⟨hf, hrest⟩ := (valBool_rest_part _ _ _).mp hd₁
    refine .inl ⟨⟨holds_of_parts hc hf, hrest⟩, fun cs h => ⟨h.pc, h.stack, h.stackWF, ?_, h.hnd, ?_, h.erased⟩⟩
    · simp only
      rw [merge_res_eval hsz true hd₁]; exact h.res
    · simp only
      rw [eval_mkIte_true _ _ hd₁]; exact h.err
  · have hd₁' : valBool ((guardOf (s₁.facts.filter
        (!(s₁.facts.filter (s₂.facts.contains ·)).contains ·)) s₁.rest).eval σ es)
        = false := by simpa using hd₁
    have hd₂ := hr.resolve_left hd₁
    obtain ⟨hf, hrest⟩ := (valBool_rest_part _ _ _).mp hd₂
    refine .inr ⟨⟨holds_of_parts hc hf, hrest⟩, fun cs h => ⟨?_, ?_, ?_, ?_, ?_, ?_, h.erased⟩⟩
    · simp only; rw [h.pc, hpc]
    · simp only; rw [h.stack, hstk]
    · simp only; rw [hstk]; exact h.stackWF
    · simp only
      rw [merge_res_eval hsz false hd₁']; exact h.res
    · simp only; rw [h.hnd, hhnd]
    · simp only
      rw [eval_mkIte_false _ _ hd₁']; exact h.err

theorem merge_complete {s₁ s₂ : SState} (h : Holds σ es s₁ ∨ Holds σ es s₂) :
    Holds σ es (merge s₁ s₂) := by
  simp only [merge, Holds]
  rw [valBool_mkOr, Bool.or_eq_true]
  rcases h with ⟨hf, hr⟩ | ⟨hf, hr⟩
  · refine ⟨holds_filter _ hf, .inl ((valBool_rest_part _ _ _).mpr ⟨holds_filter _ hf, hr⟩)⟩
  · refine ⟨fun f hm => hf f (by simpa using (List.mem_filter.mp hm).2),
      .inr ((valBool_rest_part _ _ _).mpr ⟨holds_filter _ hf, hr⟩)⟩

theorem addToGroups_sound (s : SState) :
    ∀ (gs : List SState) (m : SState), m ∈ addToGroups s gs → Holds σ es m →
      (∃ g ∈ gs, Holds σ es g ∧ RepTr σ es g m) ∨ (Holds σ es s ∧ RepTr σ es s m)
  | [], m, hm, hh => by
    simp only [addToGroups, List.mem_singleton] at hm
    subst hm; exact .inr ⟨hh, RepTr.refl _⟩
  | g :: gs, m, hm, hh => by
    unfold addToGroups at hm
    split at hm
    next hmg =>
      rcases List.mem_cons.mp hm with rfl | hm
      · rcases merge_sound hmg hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨g, List.mem_cons_self .., h1, h2⟩
        · exact .inr ⟨h1, h2⟩
      · exact .inl ⟨m, List.mem_cons_of_mem _ hm, hh, RepTr.refl _⟩
    next =>
      rcases List.mem_cons.mp hm with rfl | hm
      · exact .inl ⟨m, List.mem_cons_self .., hh, RepTr.refl _⟩
      · rcases addToGroups_sound s gs m hm hh with ⟨g', hg', h1, h2⟩ | h
        · exact .inl ⟨g', List.mem_cons_of_mem _ hg', h1, h2⟩
        · exact .inr h

theorem addToGroups_complete (s : SState) :
    ∀ (gs : List SState) (x : SState), (x ∈ gs ∨ x = s) → Holds σ es x →
      ∃ m ∈ addToGroups s gs, Holds σ es m
  | [], x, hx, hh => by
    simp only [List.not_mem_nil, false_or] at hx
    exact ⟨x, by simp [addToGroups, hx], hh⟩
  | g :: gs, x, hx, hh => by
    unfold addToGroups
    split
    next hmg =>
      rcases hx with hx | rfl
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, List.mem_cons_self .., merge_complete (.inl hh)⟩
        · exact ⟨x, List.mem_cons_of_mem _ hx, hh⟩
      · exact ⟨_, List.mem_cons_self .., merge_complete (.inr hh)⟩
    next =>
      rcases hx with hx | rfl
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨x, List.mem_cons_self .., hh⟩
        · obtain ⟨m, hm, h⟩ := addToGroups_complete s gs x (.inl hx) hh
          exact ⟨m, List.mem_cons_of_mem _ hm, h⟩
      · obtain ⟨m, hm, h⟩ := addToGroups_complete x gs x (.inr rfl) hh
        exact ⟨m, List.mem_cons_of_mem _ hm, h⟩

theorem foldl_groups :
    ∀ (ss gs : List SState),
      (∀ m ∈ ss.foldl (fun gs s => addToGroups s gs) gs, Holds σ es m →
        ∃ x, (x ∈ gs ∨ x ∈ ss) ∧ Holds σ es x ∧ RepTr σ es x m) ∧
      (∀ x, (x ∈ gs ∨ x ∈ ss) → Holds σ es x →
        ∃ m ∈ ss.foldl (fun gs s => addToGroups s gs) gs, Holds σ es m)
  | [], gs => by
    simp only [List.foldl_nil, List.not_mem_nil, or_false]
    exact ⟨fun m hm hh => ⟨m, hm, hh, RepTr.refl _⟩, fun x hx hh => ⟨x, hx, hh⟩⟩
  | s :: ss, gs => by
    simp only [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := foldl_groups ss (addToGroups s gs)
    refine ⟨fun m hm hh => ?_, fun x hx hh => ?_⟩
    · obtain ⟨x, hx, hhx, htr⟩ := ih1 m hm hh
      rcases hx with hx | hx
      · rcases addToGroups_sound s gs x hx hhx with ⟨g, hg, h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨g, .inl hg, h1, h2.trans htr⟩
        · exact ⟨s, .inr (List.mem_cons_self ..), h1, h2.trans htr⟩
      · exact ⟨x, .inr (List.mem_cons_of_mem _ hx), hhx, htr⟩
    · rcases hx with hx | hx
      · obtain ⟨m, hm, h⟩ := addToGroups_complete s gs x (.inl hx) hh
        exact ih2 m (.inl hm) h
      · rcases List.mem_cons.mp hx with rfl | hx
        · obtain ⟨m, hm, h⟩ := addToGroups_complete x gs x (.inr rfl) hh
          exact ih2 m (.inl hm) h
        · exact ih2 x (.inr hx) hh

public theorem mergeAll_sound {ss : List SState} {m : SState} (hm : m ∈ mergeAll ss)
    (hh : Holds σ es m) : ∃ s ∈ ss, Holds σ es s ∧ ∀ cs, Rep σ es s cs → Rep σ es m cs := by
  obtain ⟨x, hx, h1, h2⟩ := (foldl_groups ss []).1 m hm hh
  simp only [List.not_mem_nil, false_or] at hx
  exact ⟨x, hx, h1, h2⟩

public theorem mergeAll_complete {ss : List SState} {s : SState} (hs : s ∈ ss)
    (hh : Holds σ es s) : ∃ m ∈ mergeAll ss, Holds σ es m :=
  (foldl_groups ss []).2 s (.inr hs) hh

end Cedarz.Thm
