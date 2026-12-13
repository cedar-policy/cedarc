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
  CedarcSpec.Thm.Pass.Simplify — `mergeAction` (`Exec/Simplify.lean`) does not change what
  the code does.

  A chain of `uidIn .action` runs the code of the first class that holds the request's
  action, and the code after the chain if there is none (`pick`, `chainBuild_exec`). If the
  classes are disjoint, the classes that `mergeChain` leaves have, for each action, the
  code of the class that held it (`pick_merge`), whatever the order of the classes: a merged
  class has the UIDs of the classes of its code (`mergeEq_uids`, `mergeEq_cover`), and the
  classes with the code of the last class are dropped, since an action that no test holds
  runs it. That is the whole of the argument; the rest is that each property the proofs of
  the assembler and of the decision program read of a code (`exec`, `LeavesOK`,
  `LeavesCompile`, `bound`) is a property of the code `pick` returns, or of the codes in the
  chain, which `mergeEq` only drops from (`mergeEq_codes`).

  * `mergeAction_exec`: `mergeAction c` runs as `c` on every request, frame and handler state.
  * `mergeAction_leavesOK`, `mergeAction_leavesCompile`: the expressions the run reaches are
    still compiled correctly and compile.
  * `mergeAction_bound`: `bound (mergeAction c) ≤ bound c`.

  Not a `module`, like the other files of `Thm/Pass`.
-/
import CedarcSpec.Exec.Simplify
import CedarcSpec.Thm.Program.Assemble
import CedarcSpec.Thm.Program.Size

open Cedarx

namespace Cedarc.IR
open Cedar.Spec Cedarx.InstrSem

/-! ### The equality of codes -/

theorem Code.same_eq : ∀ (a b : Code), a.same b = true → a = b := by
  intro a
  induction a with
  | expr m => intro b h; cases b <;> simp [Code.same] at h
  | actionEq u => intro b h; cases b <;> simp_all [Code.same]
  | uidIn v us t e iht ihe =>
    intro b h
    cases b <;> try (simp [Code.same] at h; done)
    rename_i v' us' t' e'
    simp only [Code.same, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hv, hus⟩, ht⟩, he⟩ := h
    rw [hv, hus, iht t' ht, ihe e' he]
  | typeIs v ety t e iht ihe =>
    intro b h
    cases b <;> try (simp [Code.same] at h; done)
    rename_i v' ety' t' e'
    simp only [Code.same, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hv, hty⟩, ht⟩, he⟩ := h
    rw [hv, hty, iht t' ht, ihe e' he]
  | guard m t iht => intro c h; cases c <;> simp [Code.same] at h
  | lit b => intro c h; cases c <;> simp_all [Code.same]
  | pick d => intro c h; cases c <;> simp_all [Code.same]
  | setRes k => intro c h; cases c <;> simp_all [Code.same]
  | setErr k => intro c h; cases c <;> simp_all [Code.same]
  | seq a b iha ihb =>
    intro c h
    cases c <;> try (simp [Code.same] at h; done)
    rename_i a' b'
    simp only [Code.same, Bool.and_eq_true] at h
    rw [iha a' h.1, ihb b' h.2]
  | cond a b iha ihb =>
    intro c h
    cases c <;> try (simp [Code.same] at h; done)
    rename_i a' b'
    simp only [Code.same, Bool.and_eq_true] at h
    rw [iha a' h.1, ihb b' h.2]
  | handle a b iha ihb =>
    intro c h
    cases c <;> try (simp [Code.same] at h; done)
    rename_i a' b'
    simp only [Code.same, Bool.and_eq_true] at h
    rw [iha a' h.1, ihb b' h.2]
  | halt => intro c h; cases c <;> simp_all [Code.same]
  | skip => intro c h; cases c <;> simp_all [Code.same]

/-! ### What a chain runs -/

/-- The code of the first class of `bs` that holds `a`, `f` if there is none. -/
def pick : List (List EntityUID × Code) → Code → EntityUID → Code
  | [], f, _ => f
  | (us, c) :: bs, f, a => if us.contains a then c else pick bs f a

theorem chainBuild_chainOf : ∀ c : Code, chainBuild (chainOf c).1 (chainOf c).2 = c := by
  intro c
  induction c with
  | uidIn v us t e iht ihe =>
    cases v <;> simp [chainOf, chainBuild, ihe]
  | _ => simp [chainOf, chainBuild]

theorem chainBuild_exec (req : Request) (es : Entities) :
    ∀ (bs : List (List EntityUID × Code)) (f : Code) (t : Bool) (fr : Frame),
      (chainBuild bs f).exec req es t fr = (pick bs f req.action).exec req es t fr
  | [], f, t, fr => by simp [chainBuild, pick]
  | (us, c) :: bs, f, t, fr => by
    by_cases ha : us.contains req.action = true
    · have hm : req.action ∈ us := List.contains_iff_mem.1 ha
      simp [chainBuild, pick, Code.exec, entityVar, Cedarx.varUid, hm]
    · have hm : req.action ∉ us := fun h => ha (List.contains_iff_mem.2 h)
      simp only [chainBuild, pick, Code.exec, entityVar, Cedarx.varUid, ha, hm, Bool.false_eq_true,
        ↓reduceIte, List.contains_iff_mem]
      exact chainBuild_exec req es bs f t fr

theorem chainBuild_leavesOK (E : Env) :
    ∀ (bs : List (List EntityUID × Code)) (f : Code),
      LeavesOK E (chainBuild bs f) ↔ LeavesOK E (pick bs f E.req.action)
  | [], f => by simp [chainBuild, pick]
  | (us, c) :: bs, f => by
    have ih := chainBuild_leavesOK E bs f
    by_cases ha : us.contains E.req.action = true
    · have hm : E.req.action ∈ us := List.contains_iff_mem.1 ha
      simp [chainBuild, pick, LeavesOK, entityVar, Cedarx.varUid, ha, hm]
    · have hb : us.contains E.req.action = false := by simpa using ha
      have hm : E.req.action ∉ us := fun h => ha (List.contains_iff_mem.2 h)
      simp [chainBuild, pick, LeavesOK, entityVar, Cedarx.varUid, hb, hm, ih]

theorem chainBuild_compile :
    ∀ (bs : List (List EntityUID × Code)) (f : Code),
      LeavesCompile (chainBuild bs f) ↔ (∀ b ∈ bs, LeavesCompile b.2) ∧ LeavesCompile f
  | [], f => by simp [chainBuild]
  | (us, c) :: bs, f => by
    have ih := chainBuild_compile bs f
    simp only [chainBuild, LeavesCompile, ih, List.mem_cons, forall_eq_or_imp]
    exact and_assoc.symm

theorem chainBuild_bound :
    ∀ (bs : List (List EntityUID × Code)) (f : Code),
      bound (chainBuild bs f) = (bs.map fun b => bound b.2 + 2).sum + bound f
  | [], f => by simp [chainBuild]
  | (us, c) :: bs, f => by
    simp only [chainBuild, bound, chainBuild_bound bs f, List.map_cons, List.sum_cons]
    omega

theorem pick_eq {bs : List (List EntityUID × Code)} {f c : Code} {a : EntityUID}
    (h : ∃ b ∈ bs, a ∈ b.1) (hc : ∀ b ∈ bs, a ∈ b.1 → b.2 = c) : pick bs f a = c := by
  induction bs with
  | nil => obtain ⟨b, hb, _⟩ := h; simp at hb
  | cons b0 bs ih =>
    obtain ⟨us, c0⟩ := b0
    by_cases ha : us.contains a = true
    · have := hc (us, c0) (by simp) (List.contains_iff_mem.1 ha)
      rw [pick, if_pos ha]
      exact this
    · have hb : us.contains a = false := by simpa using ha
      have hn : a ∉ us := fun h => ha (List.contains_iff_mem.2 h)
      simp only [pick, hb, Bool.false_eq_true, ↓reduceIte]
      refine ih ?_ fun b hb' hab => hc b (List.mem_cons_of_mem _ hb') hab
      obtain ⟨b, hb', hab⟩ := h
      rcases List.mem_cons.1 hb' with rfl | hb'
      · exact absurd hab hn
      · exact ⟨b, hb', hab⟩

theorem pick_none {bs : List (List EntityUID × Code)} {f : Code} {a : EntityUID}
    (h : ∀ b ∈ bs, a ∉ b.1) : pick bs f a = f := by
  induction bs with
  | nil => rfl
  | cons b0 bs ih =>
    obtain ⟨us, c0⟩ := b0
    have hn : a ∉ us := h (us, c0) (by simp)
    have hb : us.contains a = false := by simpa using hn
    simp only [pick, hb, Bool.false_eq_true, ↓reduceIte]
    exact ih fun b hb' => h b (List.mem_cons_of_mem _ hb')

/-! ### The merge -/

theorem mergeEq_cons (us : List EntityUID) (c : Code) (rest : List (List EntityUID × Code)) :
    mergeEq ((us, c) :: rest) = (us ++ (rest.filter fun b => c.same b.2).flatMap (·.1), c) ::
      mergeEq (rest.filter fun b => !c.same b.2) := by
  rw [mergeEq]

/-- Induction on `mergeEq`: a list has the property if the list of the classes
    that do not have the code of the first has it. -/
theorem mergeEq_ind (P : List (List EntityUID × Code) → Prop) (h0 : P [])
    (hs : ∀ us c rest, P (rest.filter fun b => !c.same b.2) → P ((us, c) :: rest)) :
    ∀ L, P L := by
  suffices ∀ n L, L.length ≤ n → P L from fun L => this _ L (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro L hL
    cases L with
    | nil => exact h0
    | cons => simp at hL
  | succ n ih =>
    intro L hL
    cases L with
    | nil => exact h0
    | cons b rest =>
      obtain ⟨us, c⟩ := b
      exact hs us c rest (ih _ (Nat.le_trans (List.length_filter_le _ _) (by simpa using hL)))

/-- A UID of a class of `mergeEq L` is in a class of `L` with the same code. -/
theorem mergeEq_uids : ∀ (L : List (List EntityUID × Code)) {b : List EntityUID × Code},
    b ∈ mergeEq L → ∀ a ∈ b.1, ∃ b0 ∈ L, a ∈ b0.1 ∧ b0.2 = b.2 := by
  refine mergeEq_ind _ ?_ ?_
  · intro b hb; simp [mergeEq] at hb
  · intro us c rest ih b hb a ha
    rw [mergeEq_cons] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · simp only [List.mem_append, List.mem_flatMap, List.mem_filter] at ha
      rcases ha with ha | ⟨b0, ⟨hb0, hs⟩, ha⟩
      · exact ⟨(us, c), by simp, ha, rfl⟩
      · exact ⟨b0, List.mem_cons_of_mem _ hb0, ha, (Code.same_eq _ _ hs).symm⟩
    · obtain ⟨b0, hb0, h1, h2⟩ := ih hb a ha
      exact ⟨b0, List.mem_cons_of_mem _ (List.mem_filter.1 hb0).1, h1, h2⟩

/-- A UID of a class of `L` is in a class of `mergeEq L` with the same code. -/
theorem mergeEq_cover : ∀ (L : List (List EntityUID × Code)) {b : List EntityUID × Code},
    b ∈ L → ∀ a ∈ b.1, ∃ b' ∈ mergeEq L, a ∈ b'.1 ∧ b'.2 = b.2 := by
  refine mergeEq_ind _ ?_ ?_
  · intro b hb; simp at hb
  · intro us c rest ih b hb a ha
    rw [mergeEq_cons]
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., by simp [ha], rfl⟩
    · by_cases hs : c.same b.2 = true
      · refine ⟨_, List.mem_cons_self .., ?_, (Code.same_eq _ _ hs)⟩
        simp only [List.mem_append, List.mem_flatMap, List.mem_filter]
        exact Or.inr ⟨b, ⟨hb, hs⟩, ha⟩
      · obtain ⟨b', hb', h1, h2⟩ := ih (b := b) (List.mem_filter.2 ⟨hb, by simpa using hs⟩) a ha
        exact ⟨b', List.mem_cons_of_mem _ hb', h1, h2⟩

/-- The codes of `mergeEq L` are some of the codes of `L`, in order. -/
theorem mergeEq_codes : ∀ (L : List (List EntityUID × Code)),
    ((mergeEq L).map (·.2)).Sublist (L.map (·.2)) := by
  refine mergeEq_ind _ ?_ ?_
  · simp [mergeEq]
  · intro us c rest ih
    rw [mergeEq_cons]
    simp only [List.map_cons]
    exact List.Sublist.cons_cons _ (ih.trans ((List.filter_sublist).map _))

/-- Classes that no UID is in two of hold the UID in at most one. -/
theorem pairwiseDisj_unique : ∀ {bs : List (List EntityUID × Code)}, pairwiseDisj bs = true →
    ∀ b ∈ bs, ∀ b' ∈ bs, ∀ a, a ∈ b.1 → a ∈ b'.1 → b = b' := by
  intro bs
  induction bs with
  | nil => intro _ b hb; simp at hb
  | cons b0 rest ih =>
    intro hd b hb b' hb' a ha ha'
    simp only [pairwiseDisj, Bool.and_eq_true, List.all_eq_true] at hd
    obtain ⟨hrest, hd⟩ := hd
    rcases List.mem_cons.1 hb with hb0 | hbr <;> rcases List.mem_cons.1 hb' with hb0' | hbr'
    · rw [hb0, hb0']
    · rw [hb0] at ha
      have h2 := hrest b' hbr' a ha
      simp [List.contains_iff_mem, ha'] at h2
    · rw [hb0'] at ha'
      have h2 := hrest b hbr a ha'
      simp [List.contains_iff_mem, ha] at h2
    · exact ih hd b hbr b' hbr' a ha ha'

/-- The merged chain picks the code the original does, if its classes are disjoint. -/
theorem pick_merge {bs : List (List EntityUID × Code)} {f : Code} (hd : pairwiseDisj bs = true)
    (a : EntityUID) :
    pick (mergeEq (bs.filter fun b => !b.2.same f)) f a = pick bs f a := by
  by_cases h : ∃ b ∈ bs, a ∈ b.1
  · obtain ⟨b, hb, hab⟩ := h
    have hu : ∀ b' ∈ bs, a ∈ b'.1 → b' = b := fun b' hb' hab' =>
      pairwiseDisj_unique hd b' hb' b hb a hab' hab
    rw [pick_eq (c := b.2) ⟨b, hb, hab⟩ (fun b' hb' hab' => by rw [hu b' hb' hab'])]
    by_cases hs : b.2.same f = true
    · rw [pick_none (fun b' hb' hab' => ?_)]
      · exact (Code.same_eq _ _ hs).symm
      · obtain ⟨b0, hb0, h1, h2⟩ := mergeEq_uids _ hb' a hab'
        obtain ⟨hb0, hs0⟩ := List.mem_filter.1 hb0
        have := hu b0 hb0 h1
        subst this
        simp [hs] at hs0
    · have hbL : b ∈ bs.filter fun b => !b.2.same f := List.mem_filter.2 ⟨hb, by simpa using hs⟩
      refine pick_eq (by
        obtain ⟨b', hb', h1, _⟩ := mergeEq_cover _ hbL a hab
        exact ⟨b', hb', h1⟩) (fun b' hb' hab' => ?_)
      obtain ⟨b0, hb0, h1, h2⟩ := mergeEq_uids _ hb' a hab'
      have hb0' := (List.mem_filter.1 hb0).1
      rw [← h2, hu b0 hb0' h1]
  · have h : ∀ b ∈ bs, a ∉ b.1 := fun b hb hab => h ⟨b, hb, hab⟩
    rw [pick_none h, pick_none]
    intro b' hb' hab'
    obtain ⟨b0, hb0, h1, _⟩ := mergeEq_uids _ hb' a hab'
    exact h b0 (List.mem_filter.1 hb0).1 h1

/-! ### The pass -/

theorem mergeChain_exec (c : Code) (req : Request) (es : Entities) (t : Bool) (fr : Frame) :
    (mergeChain c).exec req es t fr = c.exec req es t fr := by
  unfold mergeChain
  split
  · rename_i hd
    have e : c.exec req es t fr =
        (pick (chainOf c).1 (chainOf c).2 req.action).exec req es t fr := by
      rw [← chainBuild_exec, chainBuild_chainOf]
    rw [chainBuild_exec, pick_merge hd, e]
  · rfl

theorem mergeChain_leavesOK (E : Env) {c : Code} (h : LeavesOK E c) : LeavesOK E (mergeChain c) := by
  unfold mergeChain
  split
  · rename_i hd
    rw [chainBuild_leavesOK, pick_merge hd]
    rw [← chainBuild_chainOf c, chainBuild_leavesOK] at h
    exact h
  · exact h

theorem mergeChain_leavesCompile {c : Code} (h : LeavesCompile c) : LeavesCompile (mergeChain c) := by
  unfold mergeChain
  split
  · rw [chainBuild_compile]
    rw [← chainBuild_chainOf c, chainBuild_compile] at h
    refine ⟨fun b hb => ?_, h.2⟩
    have hmem : b.2 ∈ (mergeEq ((chainOf c).1.filter fun b => !b.2.same (chainOf c).2)).map (·.2) :=
      List.mem_map_of_mem hb
    have := (mergeEq_codes _).subset hmem
    obtain ⟨b0, hb0, h0⟩ := List.mem_map.1 this
    rw [← h0]
    exact h.1 b0 (List.mem_filter.1 hb0).1
  · exact h

private theorem sum_map_sublist_le {l₁ l₂ : List Code} (f : Code → Nat) (h : l₁.Sublist l₂) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

theorem mergeChain_bound (c : Code) : bound (mergeChain c) ≤ bound c := by
  unfold mergeChain
  split
  · have e : bound c = ((chainOf c).1.map fun b => bound b.2 + 2).sum + bound (chainOf c).2 := by
      rw [← chainBuild_bound, chainBuild_chainOf]
    rw [chainBuild_bound, e]
    have h1 := sum_map_sublist_le (fun c => bound c + 2)
      ((mergeEq_codes ((chainOf c).1.filter fun b => !b.2.same (chainOf c).2)).trans
        ((List.filter_sublist).map _))
    simp only [List.map_map, Function.comp_def] at h1 ⊢
    omega
  · exact Nat.le_refl _

theorem mergeAction_exec : ∀ (c : Code) (req : Request) (es : Entities) (t : Bool) (fr : Frame),
    (mergeAction c).exec req es t fr = c.exec req es t fr
  | .seq a b, req, es, t, fr => by
    simp only [mergeAction, Code.exec, mergeAction_exec a, mergeAction_exec b]
  | .uidIn .action us t' e, req, es, t, fr => mergeChain_exec _ req es t fr
  | .expr _, _, _, _, _ | .actionEq _, _, _, _, _ | .uidIn .principal .., _, _, _, _
  | .uidIn .resource .., _, _, _, _ | .uidIn .context .., _, _, _, _ | .typeIs .., _, _, _, _
  | .lit _, _, _, _, _ | .pick _, _, _, _, _ | .setRes _, _, _, _, _ | .setErr _, _, _, _, _
  | .cond .., _, _, _, _ | .handle .., _, _, _, _ | .halt, _, _, _, _ | .skip, _, _, _, _
  | .guard .., _, _, _, _ => rfl

theorem mergeAction_leavesOK (E : Env) : ∀ (c : Code), LeavesOK E c → LeavesOK E (mergeAction c)
  | .seq a b, h => ⟨mergeAction_leavesOK E a h.1, mergeAction_leavesOK E b h.2⟩
  | .uidIn .action us t' e, h => mergeChain_leavesOK E h
  | .expr _, h | .actionEq _, h | .uidIn .principal .., h
  | .uidIn .resource .., h | .uidIn .context .., h | .typeIs .., h
  | .lit _, h | .pick _, h | .setRes _, h | .setErr _, h
  | .cond .., h | .handle .., h | .halt, h | .skip, h | .guard .., h => h

theorem mergeAction_leavesCompile : ∀ (c : Code), LeavesCompile c → LeavesCompile (mergeAction c)
  | .seq a b, h => ⟨mergeAction_leavesCompile a h.1, mergeAction_leavesCompile b h.2⟩
  | .uidIn .action us t' e, h => mergeChain_leavesCompile h
  | .expr _, h | .actionEq _, h | .uidIn .principal .., h
  | .uidIn .resource .., h | .uidIn .context .., h | .typeIs .., h
  | .lit _, h | .pick _, h | .setRes _, h | .setErr _, h
  | .cond .., h | .handle .., h | .halt, h | .skip, h | .guard .., h => h

theorem mergeAction_bound : ∀ (c : Code), bound (mergeAction c) ≤ bound c
  | .seq a b => by
    simp only [mergeAction, bound]
    have := mergeAction_bound a
    have := mergeAction_bound b
    omega
  | .uidIn .action us t' e => mergeChain_bound _
  | .expr _ | .actionEq _ | .uidIn .principal .. | .uidIn .resource .. | .uidIn .context ..
  | .typeIs .. | .lit _ | .pick _ | .setRes _ | .setErr _ | .cond .. | .handle .. | .halt
  | .skip | .guard .. => Nat.le_refl _

end Cedarc.IR
