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

import CedarcProofs.Size.Full.Bound

/-!
# Instruction bound of the full program weighted by the action scopes

`FullPath.codeOf_bound` counts the block of every policy once per environment of the schema,
and once more. In the dispatch mode, the code of a policy whose action scope is not `any` is
copied only into the classes of actions where it may hold (`liveIn`), and a class serves the
environments of its actions. This file bounds the full program by the sum, over the policies,
of the bound of the block times the number of copies `copies envs p`: one for a policy scoped
to every action, and otherwise the number of environments whose action may be admitted by the
action scope of the policy (`actW`), and at least one.

* `FullPath.codeOf_boundW`: the full code of `ps` has at most
  `Σ (5 * n + 9) * copies envs p + 10 * E + 1` instructions.
* `CedarcProofs.fullCode_bound_le_W`: the same for `Steps.fullCode`, on the policies given to
  the compiler; the level 0 steps of the full path keep the action scope of each policy.
-/

open Cedar.Spec Cedar.Validation

namespace Cedarc.Pass

open Cedarc.IR Cedarc.Compiler Cedarc.Merged Cedarc.FullPath

/-- Returns the number of environments of `envs` whose action `a` may be admitted by the action
    scope of `p`: some environment of `envs` with action `a` satisfies `actionHolds` for `a` and
    the action scope of `p`. -/
def actW (envs : List TypeEnv) (p : Policy) : Nat :=
  (envs.filter fun env => envs.any fun env' =>
    env'.reqty.action == env.reqty.action &&
      actionHolds env'.acts env.reqty.action p.actionScope).length

/-- Returns the number of copies of the block of `p` that the bound of the full program counts:
    `1` if `p` is scoped to every action, else the larger of `1` and `actW envs p`. -/
def copies (envs : List TypeEnv) (p : Policy) : Nat :=
  if anyAction p then 1 else max 1 (actW envs p)

theorem one_le_copies (envs : List TypeEnv) (p : Policy) : 1 ≤ copies envs p := by
  unfold copies; split <;> omega

theorem copies_congr (envs : List TypeEnv) {p q : Policy} (h : q.actionScope = p.actionScope) :
    copies envs q = copies envs p := by
  unfold copies actW anyAction
  rw [h]

/-! ### Classes of actions -/

theorem addToClass_key {α κ : Type} [BEq κ] [LawfulBEq κ] (key : α → κ) (x : α) :
    ∀ gs : List (κ × List α), (∀ g ∈ gs, ∀ y ∈ g.2, key y = g.1) →
      ∀ g ∈ addToClass (key x) x gs, ∀ y ∈ g.2, key y = g.1
  | [], _, g, hg, y, hy => by
    simp only [addToClass, List.mem_singleton] at hg
    subst hg
    simp only [List.mem_singleton] at hy
    subst hy
    rfl
  | (k', xs) :: gs, H, g, hg, y, hy => by
    unfold addToClass at hg
    split at hg
    · rename_i hk
      have hk : k' = key x := eq_of_beq hk
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact H (k', xs) (by simp) y hy
        · exact hk.symm
      · exact H g (List.mem_cons_of_mem _ hg) y hy
    · simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact H _ (by simp) y hy
      · exact addToClass_key key x gs (fun g hg => H g (List.mem_cons_of_mem _ hg)) g hg y hy

theorem foldl_key {α κ : Type} [BEq κ] [LawfulBEq κ] (key : α → κ) :
    ∀ (xs : List α) (gs : List (κ × List α)), (∀ g ∈ gs, ∀ y ∈ g.2, key y = g.1) →
      ∀ g ∈ xs.foldl (fun gs x => addToClass (key x) x gs) gs, ∀ y ∈ g.2, key y = g.1
  | [], _, H => H
  | x :: xs, gs, H => foldl_key key xs _ (addToClass_key key x gs H)

/-- Every element of a class of `groupByKey key xs` has the key of the class. -/
theorem groupByKey_key {α κ : Type} [BEq κ] [LawfulBEq κ] (key : α → κ) (xs : List α) :
    ∀ g ∈ groupByKey key xs, ∀ y ∈ g.2, key y = g.1 :=
  foldl_key key xs [] (by simp)

/-- Two actions of a class of `actionClasses envs items` have the same items that may hold. -/
theorem actionClasses_key {envs : List TypeEnv} {items : List Item} {c : List EntityUID}
    (hc : c ∈ actionClasses envs items) {a a' : EntityUID} (ha : a ∈ c) (ha' : a' ∈ c) :
    (items.filter (mayHold envs a)).map (·.1) = (items.filter (mayHold envs a')).map (·.1) := by
  unfold actionClasses at hc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
  have hg' := (largestLast_perm _ _).mem_iff.1 hg
  have h1 := groupByKey_key _ _ g hg' a ha
  have h2 := groupByKey_key _ _ g hg' a' ha'
  rw [h1, h2]

theorem actionClasses_ne {envs : List TypeEnv} {items : List Item} {c : List EntityUID}
    (hc : c ∈ actionClasses envs items) : ∃ u ∈ c, ∃ env ∈ envs, env.reqty.action = u := by
  unfold actionClasses at hc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
  have hg' := (largestLast_perm _ _).mem_iff.1 hg
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (groupByKey_ne _ hg')
  have := groupByKey_sub _ hg' hu
  simp only [envActions, List.mem_eraseDups, List.mem_map] at this
  obtain ⟨env, he, rfl⟩ := this
  exact ⟨_, hu, env, he, rfl⟩

theorem actionClasses_nodup (envs : List TypeEnv) (items : List Item) :
    (actionClasses envs items).flatten.Nodup := by
  unfold actionClasses
  have := (groupByKey_perm (fun a => (items.filter (mayHold envs a)).map (·.1))
    (envActions envs)).nodup_iff.2 (envActions_nodup envs)
  exact (((largestLast_perm (fun g : List Nat × List EntityUID => g.2.length) _).map
    (Prod.snd : List Nat × List EntityUID → List EntityUID)).flatten).nodup_iff.2 this

/-- If the items have distinct ids and two actions have the same items that may hold, an item
    that may hold for the first may hold for the second. -/
theorem mayHold_of_key {envs : List TypeEnv} {items : List Item} (hnd : (items.map (·.1)).Nodup)
    {a a' : EntityUID}
    (hk : (items.filter (mayHold envs a)).map (·.1) = (items.filter (mayHold envs a')).map (·.1))
    {it : Item} (hit : it ∈ items) (h : mayHold envs a it = true) : mayHold envs a' it = true := by
  have h1 : it.1 ∈ (items.filter (mayHold envs a)).map (·.1) :=
    List.mem_map.2 ⟨it, List.mem_filter.2 ⟨hit, h⟩, rfl⟩
  rw [hk] at h1
  obtain ⟨it', hit', heq⟩ := List.mem_map.1 h1
  obtain ⟨hm, hh⟩ := List.mem_filter.1 hit'
  have : it' = it := List.inj_on_of_nodup_map hnd hm hit heq
  exact this ▸ hh

/-- The classes where an item may hold serve at most `actW` environments. -/
theorem classes_width_le {envs : List TypeEnv} {items : List Item} (hnd : (items.map (·.1)).Nodup)
    {it : Item} (hit : it ∈ items) :
    ((actionClasses envs items).map fun c =>
      if c.any (mayHold envs · it) then width (IR.envsOf envs c) else 0).sum ≤ actW envs it.2.1 := by
  let M : TypeEnv → Bool := fun env => mayHold envs env.reqty.action it
  have hW : actW envs it.2.1 = (envs.filter M).length := rfl
  have h1 := sum_le_sum (l := actionClasses envs items)
    (g := fun c => if c.any (mayHold envs · it) then width (IR.envsOf envs c) else 0)
    (h := fun c => ((envs.filter M).filter fun env => c.contains env.reqty.action).length)
    (fun c hc => by
      split
      · rename_i hany
        obtain ⟨a, ha, hma⟩ := List.any_eq_true.1 hany
        have hf : ((envs.filter M).filter fun env => c.contains env.reqty.action) =
            IR.envsOf envs c := by
          rw [List.filter_filter]
          unfold IR.envsOf
          apply List.filter_congr
          intro env _
          cases hcon : c.contains env.reqty.action
          · simp
          · have ha' : env.reqty.action ∈ c := by simpa using hcon
            have := mayHold_of_key hnd (actionClasses_key hc ha ha') hit hma
            simp [M, this]
        rw [hf]
        obtain ⟨u, hu, env, he, rfl⟩ := actionClasses_ne hc
        have : env ∈ IR.envsOf envs c := by simp [IR.envsOf, he, hu]
        have := List.length_pos_of_mem this
        simp only [width]
        exact le_of_eq (Nat.max_eq_right (by omega))
      · exact Nat.zero_le _)
  have h2 := sum_filter_le ((actionClasses envs items).map fun c env => c.contains env.reqty.action)
    (envs.filter M) (fun env _ => by
      simp only [List.map_map, Function.comp_def]
      have := sum_contains_le_count env.reqty.action (actionClasses envs items)
      have := (actionClasses_nodup envs items).count (a := env.reqty.action)
      split at this <;> omega)
  simp only [List.map_map, Function.comp_def] at h2
  rw [hW]
  exact le_trans h1 h2

theorem sum_filter_mul {β : Type} (P : β → Bool) (f : β → Nat) (k : Nat) : ∀ items : List β,
    k * ((items.filter P).map f).sum = (items.map fun it => f it * (if P it then k else 0)).sum
  | [] => by simp
  | x :: xs => by
    have ih := sum_filter_mul P f k xs
    cases h : P x
    · rw [List.filter_cons_of_neg (by simp [h]), List.map_cons, List.sum_cons, ih, h]
      simp only [Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.zero_add]
    · simp only [List.filter_cons, h, List.map_cons, List.sum_cons, ite_true, Nat.mul_add, ih]
      rw [Nat.mul_comm k (f x)]

theorem sum_swap {β γ : Type} (P : γ → β → Bool) (w : γ → Nat) (f : β → Nat) (items : List β) :
    ∀ cs : List γ,
      (cs.map fun c => w c * ((items.filter (P c)).map f).sum).sum =
        (items.map fun it => f it * (cs.map fun c => if P c it then w c else 0).sum).sum
  | [] => by simp
  | c :: cs => by
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    rw [sum_map_add, sum_swap P w f items cs, sum_filter_mul]

/-! ### The full program -/

/-- The dispatch tree of the items, with distinct ids, has at most
    `Σ itemB it * max 1 (actW envs it.2.1) + 10 * E` instructions. -/
theorem dispatchTree_boundW {envs : List TypeEnv} {items : List Item}
    (hitems : ∀ it ∈ items, TypedOK it) (hnd : (items.map (·.1)).Nodup) :
    bound (lowerTree (classBlock envs) fullBlock (dispatchTree envs items)) ≤
      (items.map fun it => itemB it * max 1 (actW envs it.2.1)).sum + 10 * envs.length := by
  have hle : (items.map itemB).sum ≤ (items.map fun it => itemB it * max 1 (actW envs it.2.1)).sum :=
    sum_le_sum (fun it _ => Nat.le_mul_of_pos_right _ (by omega))
  unfold dispatchTree
  cases hc : actionClasses envs items with
  | nil =>
    simp only
    rw [lowerTree_leaf, bound_seqs, List.map_map]
    have := sum_le_sum (l := items) (g := bound ∘ fullBlock) (h := itemB)
      (fun it hit => fullBlock_le_itemB (hitems it hit))
    omega
  | cons us cs =>
    simp only
    rw [lowerTree_action, List.map_map]
    have hne : (us :: cs).map
        ((fun g => (g.1, lowerTree (classBlock envs) (classBlock envs g.1) g.2)) ∘
          fun us => (us, classTree envs us items)) ≠ [] := by simp
    refine Nat.le_trans (bound_dispatchIn _ hne) ?_
    rw [List.map_map]
    let P : List EntityUID → Item → Bool := fun c it => c.any (mayHold envs · it)
    let w : List EntityUID → Nat := fun c => width (IR.envsOf envs c)
    have h1 := sum_le_sum (l := us :: cs)
      (g := (fun b => bound b.2 + 2) ∘
        ((fun g => (g.1, lowerTree (classBlock envs) (classBlock envs g.1) g.2)) ∘
          fun us => (us, classTree envs us items)))
      (h := fun c => w c * (((items.filter (P c)).map itemB).sum) + 10 * w c) (fun us' _ => by
        simp only [Function.comp_def, classTree]
        have := splitFull_bound (classBlock envs) (classBlock envs us') itemB
          (liveIn envs us' items)
          (fun it hit => classBlock_bound us' (hitems it (List.mem_filter.1 hit).1))
          IR.splitVars (IR.envsOf envs us') (liveIn envs us' items) (List.Sublist.refl _)
        have hw := one_le_width (IR.envsOf envs us')
        simp only [IR.splitVars, List.length_cons, List.length_nil] at this ⊢
        have e : liveIn envs us' items = items.filter (P us') := rfl
        rw [e] at this ⊢
        have : width (IR.envsOf envs us') * ((items.filter (P us')).map itemB).sum +
            10 * width (IR.envsOf envs us') =
            width (IR.envsOf envs us') * (((items.filter (P us')).map itemB).sum + 4 * (0 + 1 + 1)) +
              width (IR.envsOf envs us') * 2 := by
          rw [Nat.mul_add, Nat.mul_add]; omega
        simp only [w]
        omega)
    rw [sum_map_add, sum_swap P w itemB items] at h1
    have h2 := width_actionClasses envs items
    rw [hc] at h2
    have h3 : ((us :: cs).map fun c => 10 * w c).sum ≤ 10 * envs.length := by
      have : ((us :: cs).map fun c => 10 * w c).sum = 10 * ((us :: cs).map w).sum := by
        rw [← Nat.mul_comm, ← sum_map_mul]
        simp only [Nat.mul_comm]
      rw [this]
      exact Nat.mul_le_mul_left 10 h2
    have h4 := sum_le_sum (l := items)
      (g := fun it => itemB it * ((us :: cs).map fun c => if P c it then w c else 0).sum)
      (h := fun it => itemB it * max 1 (actW envs it.2.1)) (fun it hit => by
        have := classes_width_le (envs := envs) hnd hit
        rw [hc] at this
        exact Nat.mul_le_mul_left _ (le_trans this (Nat.le_max_right _ _)))
    omega

theorem index_ids : ∀ (k : Nat) (ps : List (Policy × MTypedExpr)),
    (index k ps).map (·.1) = List.range' k ps.length
  | _, [] => rfl
  | k, (p, m) :: ps => by
    simp only [index, List.map_cons, List.length_cons, List.range'_succ, index_ids (k + 1) ps]

/-- **Weighted instruction bound of the full program.** For all environments `envs`, modes and
    policies `ps` with typings no larger than the policies, the full code `codeOf envs mode ps`
    has at most `Σ (5 * n + 9) * copies envs p + 10 * envs.length + 1` instructions, the sum
    over the policies `p` of `ps` with `n` nodes. -/
theorem _root_.Cedarc.FullPath.codeOf_boundW (envs : List TypeEnv) (mode : Mode)
    (ps : List (Policy × MTypedExpr)) (hps : ∀ pm ∈ ps, mnodes pm.2 ≤ exprNodes pm.1.toExpr) :
    bound (codeOf envs mode ps) ≤
      (ps.map fun pm => (5 * exprNodes pm.1.toExpr + 9) * copies envs pm.1).sum +
        10 * envs.length + 1 := by
  have hS : ((index 0 ps).map fun it => itemB it * copies envs it.2.1).sum =
      (ps.map fun pm => (5 * exprNodes pm.1.toExpr + 9) * copies envs pm.1).sum :=
    index_sum (fun pm => (5 * exprNodes pm.1.toExpr + 9) * copies envs pm.1) 0 ps
  have hitems : ∀ it ∈ (index 0 ps).filter (!falseEverywhere ·), TypedOK it :=
    fun it hit => hps _ (index_mem (List.mem_filter.1 hit).1)
  have hnd : (((index 0 ps).filter (!falseEverywhere ·)).map (·.1)).Nodup := by
    have h := List.nodup_range' (s := 0) (n := ps.length)
    rw [← index_ids 0 ps] at h
    exact h.sublist (List.filter_sublist.map _)
  have hsub := sublist_sum_le (fun it : Item => itemB it * copies envs it.2.1)
    (List.filter_sublist (p := fun it : Item => !falseEverywhere it) (l := index 0 ps))
  simp only [codeOf, arrange, schedule_id, bound]
  rw [← hS]
  refine Nat.le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right hsub _) 1)
  generalize (index 0 ps).filter (!falseEverywhere ·) = items at hitems hnd ⊢
  clear hsub hS
  have hle : (items.map itemB).sum ≤ (items.map fun it => itemB it * copies envs it.2.1).sum :=
    sum_le_sum (fun it _ => Nat.le_mul_of_pos_right _ (one_le_copies envs _))
  cases mode with
  | plain =>
    simp only [fullTree]
    rw [lowerTree_leaf, bound_seqs, List.map_map]
    have := sum_le_sum (l := items) (g := bound ∘ fullBlock) (h := itemB)
      (fun it hit => fullBlock_le_itemB (hitems it hit))
    omega
  | dispatch =>
    simp only [fullTree]
    rw [lowerTree_seq]
    simp only [bound]
    have h1 := dispatchTree_boundW (envs := envs) (items := items.filter (!anyAction ·.2.1))
      (fun it hit => hitems it ((List.mem_filter.1 hit).1))
      (hnd.sublist (List.filter_sublist.map _))
    have h2 := indexTree_bound_B (fun it : Item => it.2.1) (classBlock envs) fullBlock itemB envs
      (items.filter (anyAction ·.2.1))
      (fun it hit => fullBlock_bound (hitems it ((List.mem_filter.1 hit).1)))
    have h3 := sum_filter_add (fun it : Item => anyAction it.2.1)
      (fun it => itemB it * copies envs it.2.1) items
    have e1 : ((items.filter (anyAction ·.2.1)).map fun it => itemB it * copies envs it.2.1) =
        (items.filter (anyAction ·.2.1)).map itemB := by
      apply List.map_congr_left
      intro it hit
      have := (List.mem_filter.1 hit).2
      simp [copies, this]
    have e2 : ((items.filter fun it => !anyAction it.2.1).map
        fun it => itemB it * copies envs it.2.1) =
        (items.filter fun it => !anyAction it.2.1).map
          fun it => itemB it * max 1 (actW envs it.2.1) := by
      apply List.map_congr_left
      intro it hit
      have := (List.mem_filter.1 hit).2
      simp only [Bool.not_eq_true'] at this
      simp [copies, this]
    rw [e1, e2] at h3
    omega

end Cedarc.Pass

namespace CedarcProofs

open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler

/-- The level 0 step of the full path keeps the action scope of the policy. -/
theorem fullPolicy_actionScope (envs : List TypeEnv) (a : Policy × Merged.MTypedExpr) :
    (Steps.fullPolicy envs a).1.actionScope = a.1.actionScope := by
  have h1 : (Rewrite.retypeWith envs a).1.actionScope = a.1.actionScope := by
    unfold Rewrite.retypeWith
    split
    · rfl
    · split <;> rfl
  simp only [Steps.fullPolicy, Normalize.normMerged, Normalize.normMergedShare]
  split
  · simp [Normalize.rassocPolicy, h1]
  · unfold Normalize.splitPolicy
    split <;> simp [Normalize.rassocPolicy, h1]

theorem fullPolicies_actionScope {envs : List TypeEnv} {ps : Policies}
    {ms : List Merged.MTypedExpr} (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    List.Forall₂ (fun p q => q.actionScope = p.actionScope) ps
      ((Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.fst) := by
  induction hT with
  | nil => exact .nil
  | @cons p m ps ms _ _ ih =>
    simp only [Steps.policiesAll, List.zip_cons_cons, List.map_cons] at ih ⊢
    exact .cons (fullPolicy_actionScope envs (p, m)) ih

theorem forall₂_and {α β : Type} {R S : α → β → Prop} : ∀ {ps : List α} {qs : List β},
    List.Forall₂ R ps qs → List.Forall₂ S ps qs → List.Forall₂ (fun p q => R p q ∧ S p q) ps qs
  | [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, .cons h hs, .cons h' hs' => .cons ⟨h, h'⟩ (forall₂_and hs hs')

theorem sum_le_of_forall₂ {α : Type} {f : α → Nat} : ∀ {ps qs : List α},
    List.Forall₂ (fun p q => f q ≤ f p) ps qs → (qs.map f).sum ≤ (ps.map f).sum
  | [], [], .nil => le_refl _
  | _ :: _, _ :: _, .cons h hs => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add h (sum_le_of_forall₂ hs)

/-- **Weighted number of instructions of the full program.** For all environments `envs`,
    modes, policies `ps` and typings `ms` such that `mergedIn p envs` returns the typing at the
    position of `p`, the code `Steps.fullCode envs mode ps ms` has `IR.bound` at most
    `Σ (5 * exprNodes p.toExpr + 9) * copies envs p + 10 * envs.length + 1`, the sum over the
    policies `p` of `ps`. -/
theorem fullCode_bound_le_W {envs : List TypeEnv} (mode : FullPath.Mode) {ps : Policies}
    {ms : List Merged.MTypedExpr} (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    IR.bound (Steps.fullCode envs mode ps ms) ≤
      (ps.map fun p => (5 * exprNodes p.toExpr + 9) * copies envs p).sum +
        10 * envs.length + 1 := by
  obtain ⟨h1, h2, h3⟩ := SzF.fullPolicies_inv hT
  have hA := fullPolicies_actionScope hT
  unfold Steps.fullCode Steps.fullCode3
  rw [h3]
  generalize (Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.fst = qs at h1 h2 hA ⊢
  generalize (Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.snd = ms' at h2 ⊢
  have h := FullPath.codeOf_boundW envs mode (qs.zip ms') (zip_typed h2)
  rw [zip_sum h2 (fun p => (5 * exprNodes p.toExpr + 9) * copies envs p)] at h
  have hle : (qs.map fun p => (5 * exprNodes p.toExpr + 9) * copies envs p).sum ≤
      (ps.map fun p => (5 * exprNodes p.toExpr + 9) * copies envs p).sum := by
    apply sum_le_of_forall₂
    have hz := forall₂_and h1 hA
    refine hz.imp (fun p q hpq => ?_)
    rw [copies_congr envs hpq.2]
    exact Nat.mul_le_mul_right _ (by have := hpq.1.2.2.1; omega)
  omega

end CedarcProofs
