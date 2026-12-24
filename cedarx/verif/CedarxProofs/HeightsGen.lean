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

import CedarxProofs.HeightsAsm
import CedarcSpec.Exec.FullPath
import CedarcSpec.Exec.DecisionPath
import CedarcSpec.Exec.Simplify
import CedarcSpec.Exec.Steps

/-!
# Heights of the structured code the paths generate

`Cht c 0 0` (`HeightsAsm.lean`): started with an empty stack, `c` leaves the stack empty or does
not fall through. The blocks of the paths (`Pass.block`, `DecisionPath.block`) store a status
or end the run, so they are stack-neutral; `lowerTree`, the dispatch chains and `mergeAction`
only combine them with `seq`, `uidIn` and `typeIs`.

* `lowerTree_cht`: the code of any tree whose item code is stack-neutral.
* `fullBlock_cht`, `classBlock_cht`, `DecisionPath.block_cht`: the blocks are.
* `mergeAction_cht`, `mergeAction_nf`: merging the classes of a chain keeps both.
-/

open Cedarx Cedarc Cedarc.IR Cedarc.Pass
open CedarxProofs.HAsm

namespace CedarxProofs.HGen

theorem cht_seqs : ∀ (cs : List Code), (∀ c ∈ cs, Cht c 0 0) → Cht (seqs cs) 0 0
  | [], _ => Cht.skip
  | c :: cs, h => Cht.seq (h c (by simp)) (cht_seqs cs (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem cht_dispatchIn : ∀ (l : List (List Cedar.Spec.EntityUID × Code)), (∀ p ∈ l, Cht p.2 0 0) →
    Cht (dispatchIn l) 0 0
  | [], _ => Cht.halt
  | [(us, c)], h => h (us, c) (by simp)
  | (us, c) :: b :: rest, h =>
    Cht.uidIn (h (us, c) (by simp)) (cht_dispatchIn (b :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem cht_typeChain (v : Cedar.Spec.Var) :
    ∀ (l : List (Cedar.Spec.EntityType × Code)), (∀ p ∈ l, Cht p.2 0 0) → Cht (typeChain v l) 0 0
  | [], _ => Cht.halt
  | [(t, c)], h => h (t, c) (by simp)
  | (t, c) :: b :: rest, h =>
    Cht.typeIs (h (t, c) (by simp)) (cht_typeChain v (b :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem cht_uidChain (v : Cedar.Spec.Var) :
    ∀ (l : List (Cedar.Spec.EntityUID × Code)), (∀ p ∈ l, Cht p.2 0 0) → Cht (uidChain v l) 0 0
  | [], _ => Cht.skip
  | (u, c) :: rest, h =>
    Cht.uidIn (h (u, c) (by simp)) (cht_uidChain v rest (fun x hx => h x (List.mem_cons_of_mem _ hx)))

mutual

theorem lowerTree_cht {α : Type} (codeIn : List Cedar.Spec.EntityUID → α → Code) (code : α → Code) :
    ∀ (T : Tree α), (∀ us a, Cht (codeIn us a) 0 0) → (∀ a, Cht (code a) 0 0) →
      Cht (lowerTree codeIn code T) 0 0
  | .leaf _ items, _, hc => cht_seqs _ (by
      intro c hc'
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hc'
      exact hc a)
  | .action cs, hci, hc => cht_dispatchIn _ (lowerClasses_cht codeIn code cs hci hc)
  | .typeIs v cs, hci, hc => cht_typeChain v _ (lowerCases_cht codeIn code cs hci hc)
  | .uid v gs rest, hci, hc =>
    Cht.seq (lowerTree_cht codeIn code rest hci hc) (cht_uidChain v _ (lowerGroups_cht codeIn code gs hci hc))
  | .seq a b, hci, hc => Cht.seq (lowerTree_cht codeIn code a hci hc) (lowerTree_cht codeIn code b hci hc)
  | .halt, _, _ => Cht.halt

theorem lowerClasses_cht {α : Type} (codeIn : List Cedar.Spec.EntityUID → α → Code)
    (code : α → Code) :
    ∀ (cs : List (List Cedar.Spec.EntityUID × Tree α)), (∀ us a, Cht (codeIn us a) 0 0) →
      (∀ a, Cht (code a) 0 0) → ∀ p ∈ lowerClasses codeIn cs, Cht p.2 0 0
  | [], _, _, p, hp => by simp [lowerClasses] at hp
  | (us, t) :: cs, hci, hc, p, hp => by
    simp only [lowerClasses, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact lowerTree_cht codeIn (codeIn us) t hci (hci us)
    · exact lowerClasses_cht codeIn code cs hci hc p hp

theorem lowerCases_cht {α : Type} (codeIn : List Cedar.Spec.EntityUID → α → Code)
    (code : α → Code) :
    ∀ (cs : List (Cedar.Spec.EntityType × Tree α)), (∀ us a, Cht (codeIn us a) 0 0) →
      (∀ a, Cht (code a) 0 0) → ∀ p ∈ lowerCases codeIn code cs, Cht p.2 0 0
  | [], _, _, p, hp => by simp [lowerCases] at hp
  | (t, c) :: cs, hci, hc, p, hp => by
    simp only [lowerCases, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact lowerTree_cht codeIn code c hci hc
    · exact lowerCases_cht codeIn code cs hci hc p hp

theorem lowerGroups_cht {α : Type} (codeIn : List Cedar.Spec.EntityUID → α → Code)
    (code : α → Code) :
    ∀ (gs : List (Cedar.Spec.EntityUID × Tree α)), (∀ us a, Cht (codeIn us a) 0 0) →
      (∀ a, Cht (code a) 0 0) → ∀ p ∈ lowerGroups codeIn code gs, Cht p.2 0 0
  | [], _, _, p, hp => by simp [lowerGroups] at hp
  | (u, c) :: gs, hci, hc, p, hp => by
    simp only [lowerGroups, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact lowerTree_cht codeIn code c hci hc
    · exact lowerGroups_cht codeIn code gs hci hc p hp

end

theorem cht_peel (tail : Merged.MTypedExpr → Code) (ht : ∀ m, Cht (tail m) 0 0) :
    ∀ m, Cht (peel tail m) 0 0
  | .and ml mr anns => by
    unfold peel
    split
    · exact cht_peel tail ht mr
    · split
      · exact Cht.guard (cht_peel tail ht mr)
      · exact ht _
  | .lit .. => by unfold peel; exact ht _
  | .var .. => by unfold peel; exact ht _
  | .ite .. => by unfold peel; exact ht _
  | .or .. => by unfold peel; exact ht _
  | .unaryApp .. => by unfold peel; exact ht _
  | .binaryApp .. => by unfold peel; exact ht _
  | .getAttr .. => by unfold peel; exact ht _
  | .hasAttr .. => by unfold peel; exact ht _
  | .extHasAttr .. => by unfold peel; exact ht _
  | .set .. => by unfold peel; exact ht _
  | .record .. => by unfold peel; exact ht _
  | .call .. => by unfold peel; exact ht _

theorem cht_stop (allow : Bool) (k z : Nat) : Cht (DecisionPath.stop allow) k z := by
  unfold DecisionPath.stop
  split
  · exact Cht.seq Cht.lit (Cht.seq Cht.setRes Cht.halt)
  · exact Cht.halt

theorem cht_seqStore (m : Merged.MTypedExpr) (j : Nat) :
    Cht (.seq (.expr m) (.setRes j)) 0 0 := Cht.seq Cht.expr Cht.setRes

theorem block_cht (decided : Bool) (it : Item) (m : Merged.MTypedExpr) :
    Cht (block decided it m) 0 0 := by
  unfold block
  split
  · exact cht_peel _ (fun m => Cht.handle (cht_seqStore m it.1) Cht.setErr) m
  · exact cht_seqStore m it.1

theorem fullBlock_cht (it : Item) : Cht (fullBlock it) 0 0 := block_cht _ _ _

theorem classBlock_cht (envs : List Cedar.Validation.TypeEnv) (us : List Cedar.Spec.EntityUID)
    (it : Item) : Cht (classBlock envs us it) 0 0 := by
  unfold classBlock
  split
  · exact block_cht _ _ _
  · exact fullBlock_cht _

theorem cht_testStop (allow : Bool) (m : Merged.MTypedExpr) :
    Cht (.seq (.expr m) (.cond (DecisionPath.stop allow) .skip)) 0 0 :=
  Cht.seq Cht.expr (Cht.cond (cht_stop allow 0 0) Cht.skip)

theorem decisionBlock_cht (it : Item) : Cht (DecisionPath.block it) 0 0 := by
  unfold DecisionPath.block
  split
  · exact cht_stop _ 0 0
  · split
    · exact cht_testStop _ _
    · exact cht_peel _ (fun m => Cht.handle (cht_testStop _ m) Cht.skip) _

/-! ### `mergeAction` -/

theorem chainOf_nonUid (c : Code) (h : ∀ us t e, c ≠ .uidIn .action us t e) : chainOf c = ([], c) := by
  cases c with
  | uidIn v us t e =>
    cases v with
    | action => exact absurd rfl (h us t e)
    | principal => rfl
    | resource => rfl
    | context => rfl
  | _ => rfl

theorem chain_cht : ∀ (c : Code) (k z : Nat), Cht c k z →
    (∀ b ∈ (chainOf c).1, Cht b.2 k z) ∧ Cht (chainOf c).2 k z
  | c, k, z, h => by
    by_cases hc : ∃ us t e, c = .uidIn .action us t e
    · obtain ⟨us, t, e, rfl⟩ := hc
      obtain ⟨h1, h2⟩ := Cht.uidIn_inv h
      obtain ⟨a, b⟩ := chain_cht e k z h2
      simp only [chainOf, List.mem_cons]
      exact ⟨by rintro b' (rfl | hb'); exact h1; exact a b' hb', b⟩
    · have : ∀ us t e, c ≠ .uidIn .action us t e := fun us t e he => hc ⟨us, t, e, he⟩
      rw [chainOf_nonUid c this]
      exact ⟨by simp, h⟩

theorem chain_nf : ∀ (c : Code), Nf c → (∀ b ∈ (chainOf c).1, Nf b.2) ∧ Nf (chainOf c).2
  | c, h => by
    by_cases hc : ∃ us t e, c = .uidIn .action us t e
    · obtain ⟨us, t, e, rfl⟩ := hc
      obtain ⟨a, b⟩ := chain_nf e h.2
      simp only [chainOf, List.mem_cons]
      exact ⟨by rintro b' (rfl | hb'); exact h.1; exact a b' hb', b⟩
    · have : ∀ us t e, c ≠ .uidIn .action us t e := fun us t e he => hc ⟨us, t, e, he⟩
      rw [chainOf_nonUid c this]
      exact ⟨by simp, h⟩

theorem cht_chainBuild (k z : Nat) : ∀ (bs : List (List Cedar.Spec.EntityUID × Code)) (f : Code),
    (∀ b ∈ bs, Cht b.2 k z) → Cht f k z → Cht (chainBuild bs f) k z
  | [], f, _, hf => hf
  | (us, c) :: bs, f, h, hf =>
    Cht.uidIn (h (us, c) (by simp)) (cht_chainBuild k z bs f (fun b hb => h b (List.mem_cons_of_mem _ hb)) hf)

theorem nf_chainBuild : ∀ (bs : List (List Cedar.Spec.EntityUID × Code)) (f : Code),
    (∀ b ∈ bs, Nf b.2) → Nf f → Nf (chainBuild bs f)
  | [], f, _, hf => hf
  | (us, c) :: bs, f, h, hf =>
    ⟨h (us, c) (by simp), nf_chainBuild bs f (fun b hb => h b (List.mem_cons_of_mem _ hb)) hf⟩

theorem mergeEq_sub : ∀ (n : Nat) (bs : List (List Cedar.Spec.EntityUID × Code)), bs.length ≤ n →
    ∀ b' ∈ mergeEq bs, ∃ b ∈ bs, b'.2 = b.2
  | 0, bs, hn, b', hb' => by
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [mergeEq] at hb'
  | n + 1, bs, hn, b', hb' => by
    cases bs with
    | nil => simp [mergeEq] at hb'
    | cons x rest =>
      obtain ⟨us, c⟩ := x
      rw [mergeEq] at hb'
      simp only [List.mem_cons] at hb'
      rcases hb' with rfl | hb'
      · exact ⟨(us, c), by simp, rfl⟩
      · have hl : (rest.filter fun b => !c.same b.2).length ≤ n := by
          have := List.length_filter_le (fun b : List Cedar.Spec.EntityUID × Code => !c.same b.2) rest
          simp only [List.length_cons] at hn; omega
        obtain ⟨b, hb, he⟩ := mergeEq_sub n _ hl b' hb'
        exact ⟨b, List.mem_cons_of_mem _ ((List.mem_filter.1 hb).1), he⟩

theorem cht_mergeChain (c : Code) (k z : Nat) (h : Cht c k z) : Cht (mergeChain c) k z := by
  unfold mergeChain
  split
  · obtain ⟨h1, h2⟩ := chain_cht c k z h
    refine cht_chainBuild k z _ _ (fun b hb => ?_) h2
    obtain ⟨b0, hb0, he⟩ := mergeEq_sub _ _ (Nat.le_refl _) b hb
    rw [he]; exact h1 b0 (List.mem_filter.1 hb0).1
  · exact h

theorem nf_mergeChain (c : Code) (h : Nf c) : Nf (mergeChain c) := by
  unfold mergeChain
  split
  · obtain ⟨h1, h2⟩ := chain_nf c h
    refine nf_chainBuild _ _ (fun b hb => ?_) h2
    obtain ⟨b0, hb0, he⟩ := mergeEq_sub _ _ (Nat.le_refl _) b hb
    rw [he]; exact h1 b0 (List.mem_filter.1 hb0).1
  · exact h

theorem cht_mergeAction : ∀ (c : Code) (k z : Nat), Cht c k z → Cht (mergeAction c) k z
  | .seq a b, k, z, h => by
    obtain ⟨z1, h1, h2⟩ := Cht.seq_inv h
    exact Cht.seq (cht_mergeAction a k z1 h1) (cht_mergeAction b z1 z h2)
  | .uidIn .action us t e, k, z, h => cht_mergeChain _ k z h
  | .uidIn .principal .., _, _, h | .uidIn .resource .., _, _, h | .uidIn .context .., _, _, h => h
  | .expr _, _, _, h | .actionEq _, _, _, h | .typeIs .., _, _, h | .lit _, _, _, h
  | .pick _, _, _, h | .setRes _, _, _, h | .setErr _, _, _, h | .cond .., _, _, h
  | .handle .., _, _, h | .guard .., _, _, h | .halt, _, _, h | .skip, _, _, h => h

theorem nf_mergeAction : ∀ (c : Code), Nf c → Nf (mergeAction c)
  | .seq a b, h => by
    rcases h with h | h
    · exact Or.inl (nf_mergeAction a h)
    · exact Or.inr (nf_mergeAction b h)
  | .uidIn .action us t e, h => nf_mergeChain _ h
  | .uidIn .principal .., h | .uidIn .resource .., h | .uidIn .context .., h => h
  | .expr _, h | .actionEq _, h | .typeIs .., h | .lit _, h | .pick _, h | .setRes _, h
  | .setErr _, h | .cond .., h | .handle .., h | .guard .., h | .halt, h | .skip, h => h

/-! ### Code that never falls through -/

mutual
/-- Every path of the tree ends with `halt`. -/
def TNf {α : Type} : Tree α → Prop
  | .leaf .. => False
  | .action cs => TNfL cs
  | .typeIs _ cs => TNfT cs
  | .uid _ _ rest => TNf rest
  | .seq a b => TNf a ∨ TNf b
  | .halt => True

def TNfL {α : Type} : List (List Cedar.Spec.EntityUID × Tree α) → Prop
  | [] => True
  | (_, t) :: cs => TNf t ∧ TNfL cs

def TNfT {α : Type} : List (Cedar.Spec.EntityType × Tree α) → Prop
  | [] => True
  | (_, t) :: cs => TNf t ∧ TNfT cs
end

theorem nf_dispatchIn : ∀ (l : List (List Cedar.Spec.EntityUID × Code)), (∀ p ∈ l, Nf p.2) →
    Nf (dispatchIn l)
  | [], _ => trivial
  | [(us, c)], h => h (us, c) (by simp)
  | (us, c) :: b :: rest, h =>
    ⟨h (us, c) (by simp), nf_dispatchIn (b :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem nf_typeChain (v : Cedar.Spec.Var) :
    ∀ (l : List (Cedar.Spec.EntityType × Code)), (∀ p ∈ l, Nf p.2) → Nf (typeChain v l)
  | [], _ => trivial
  | [(t, c)], h => h (t, c) (by simp)
  | (t, c) :: b :: rest, h =>
    ⟨h (t, c) (by simp), nf_typeChain v (b :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

mutual

theorem nf_lowerTree {α : Type} (codeIn : List Cedar.Spec.EntityUID → α → Code) (code : α → Code) :
    ∀ (T : Tree α), TNf T → Nf (lowerTree codeIn code T)
  | .leaf .., h => h.elim
  | .action cs, h => nf_dispatchIn _ (nf_lowerClasses codeIn code cs h)
  | .typeIs v cs, h => nf_typeChain v _ (nf_lowerCases codeIn code cs h)
  | .uid v gs rest, h => Or.inl (nf_lowerTree codeIn code rest h)
  | .seq a b, h => by
    rcases h with h | h
    · exact Or.inl (nf_lowerTree codeIn code a h)
    · exact Or.inr (nf_lowerTree codeIn code b h)
  | .halt, _ => by simp [lowerTree, Nf]

theorem nf_lowerClasses {α : Type} (codeIn : List Cedar.Spec.EntityUID → α → Code)
    (code : α → Code) :
    ∀ (cs : List (List Cedar.Spec.EntityUID × Tree α)), TNfL cs →
      ∀ p ∈ lowerClasses codeIn cs, Nf p.2
  | [], _, p, hp => by simp [lowerClasses] at hp
  | (us, t) :: cs, h, p, hp => by
    simp only [lowerClasses, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact nf_lowerTree codeIn (codeIn us) t h.1
    · exact nf_lowerClasses codeIn code cs h.2 p hp

theorem nf_lowerCases {α : Type} (codeIn : List Cedar.Spec.EntityUID → α → Code)
    (code : α → Code) :
    ∀ (cs : List (Cedar.Spec.EntityType × Tree α)), TNfT cs →
      ∀ p ∈ lowerCases codeIn code cs, Nf p.2
  | [], _, p, hp => by simp [lowerCases] at hp
  | (t, c) :: cs, h, p, hp => by
    simp only [lowerCases, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact nf_lowerTree codeIn code c h.1
    · exact nf_lowerCases codeIn code cs h.2 p hp

end

theorem tnfL_map {α β : Type} (l : List β) (g : β → List Cedar.Spec.EntityUID) (f : β → Tree α)
    (h : ∀ x ∈ l, TNf (f x)) : TNfL (l.map fun x => (g x, f x)) := by
  induction l with
  | nil => trivial
  | cons x xs ih => exact ⟨h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

theorem tnfT_map {α β : Type} (l : List β) (g : β → Cedar.Spec.EntityType) (f : β → Tree α)
    (h : ∀ x ∈ l, TNf (f x)) : TNfT (l.map fun x => (g x, f x)) := by
  induction l with
  | nil => trivial
  | cons x xs ih => exact ⟨h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

theorem tnf_splitTree {α : Type} (base : List Cedar.Validation.TypeEnv → List α → Tree α)
    (refine : List Bool → List Cedar.Validation.TypeEnv → α → Option α)
    (pays : List α → List ((Cedar.Spec.EntityType × List Cedar.Validation.TypeEnv) × List (Option α)) → Bool)
    (hb : ∀ envs L, TNf (base envs L)) :
    ∀ (vs : List Cedar.Spec.Var) (envs : List Cedar.Validation.TypeEnv) (L : List α),
      TNf (splitTree base refine pays vs envs L)
  | [], envs, L => by unfold splitTree; exact hb envs L
  | v :: vs, envs, L => by
    unfold splitTree
    simp only []
    split
    · exact tnf_splitTree base refine pays hb vs envs L
    · split
      · exact tnfT_map _ _ _ (fun x _ => tnf_splitTree base refine pays hb vs _ _)
      · exact tnf_splitTree base refine pays hb vs envs L

theorem tnf_branchTree {α : Type} (pol : α → Cedar.Spec.Policy) (allow stops : α → Bool)
    (envs : List Cedar.Validation.TypeEnv) (L : List α) : TNf (DecisionPath.branchTree pol allow stops envs L) := by
  unfold DecisionPath.branchTree
  exact Or.inr (Or.inr trivial)

theorem tnf_decisionTree (envs : List Cedar.Validation.TypeEnv) (all : List Item) :
    TNf (DecisionPath.decisionTree envs all) := by
  unfold DecisionPath.decisionTree
  simp only []
  split
  · exact tnfL_map _ _ _ (fun g _ => tnf_splitTree _ _ _ (fun envs L => tnf_branchTree _ _ _ _ _) _ _ _)
  · unfold DecisionPath.factoredTree
    exact Or.inr (Or.inr (Or.inr trivial))

/-- The code of the decision program of the items `its`. -/
theorem decisionCodeOfItems_cht_nf (envs : List Cedar.Validation.TypeEnv) (its : List Item) :
    Cht (DecisionPath.codeOfItems envs its) 0 0 ∧ Nf (DecisionPath.codeOfItems envs its) := by
  unfold DecisionPath.codeOfItems DecisionPath.lowerItems
  exact ⟨cht_mergeAction _ 0 0 (lowerTree_cht _ _ _ (fun _ a => decisionBlock_cht a)
      (fun a => decisionBlock_cht a)),
    nf_mergeAction _ (nf_lowerTree _ _ _ (tnf_decisionTree envs its))⟩

theorem decisionCode_cht_nf (envs : List Cedar.Validation.TypeEnv) (ps : Cedar.Spec.Policies)
    (ms : List Merged.MTypedExpr) :
    Cht (Steps.decisionCode envs ps ms) 0 0 ∧ Nf (Steps.decisionCode envs ps ms) := by
  unfold Steps.decisionCode Steps.decisionCode3
  exact decisionCodeOfItems_cht_nf envs _

/-- The code of the full program. -/
theorem fullCodeOf_cht_nf (envs : List Cedar.Validation.TypeEnv) (mode : FullPath.Mode)
    (ps : List (Cedar.Spec.Policy × Merged.MTypedExpr)) :
    Cht (FullPath.codeOf envs mode ps) 0 0 ∧ Nf (FullPath.codeOf envs mode ps) := by
  unfold FullPath.codeOf FullPath.arrange
  exact ⟨Cht.seq (lowerTree_cht _ _ _ (fun us a => classBlock_cht envs us a)
      (fun a => fullBlock_cht a)) Cht.halt, Or.inr trivial⟩

theorem fullCode_cht_nf (envs : List Cedar.Validation.TypeEnv) (mode : FullPath.Mode)
    (ps : Cedar.Spec.Policies) (ms : List Merged.MTypedExpr) :
    Cht (Steps.fullCode envs mode ps ms) 0 0 ∧ Nf (Steps.fullCode envs mode ps ms) := by
  unfold Steps.fullCode Steps.fullCode3
  exact fullCodeOf_cht_nf envs mode _

end CedarxProofs.HGen
