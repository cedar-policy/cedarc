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
import CedarcProofs.Size.Full.Nodes
import CedarcProofs.Size.Decision.Tree
import CedarcProofs.Size.Decision.Inst
import CedarcProofs.Size.Wire.Dup

/-!
# Slots and depths of the codes that the compiler builds

`SzW.codeOpMax c` is the largest slot of the `setRes` and `setErr` nodes and the largest depth of
the `pick` nodes of the IR code `c`. We prove that it is at most the number of policies for the
full program (`fullCode_ops_le`, `fullCodeOf_ops_le`) and `0` for the decision program
(`decisionCode_ops_le`, `decisionCodeOf_ops_le`). The full program stores the status of the item
with index `k` in slot `k` (`Pass.block`), and the items of `index 0 pms` have indices below
`pms.length`; the decision program writes only slot `0` (`DecisionPath.stop`).

The proofs follow the structure of the proofs of `SzF.codeOf_ok` (`Size/Full/Nodes.lean`) and of
`SzD.codeOK_codeOfItems` (`Size/Decision/Tree.lean`), with the predicate `OpsOK R c`, which states
that every slot and depth of `c` satisfies `R`. For the decision path we reuse the tree
predicate `SzD.TreeOK` and `SzD.treeOK_decisionTree`.
-/

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler

namespace CedarcProofs
namespace SzO

/-- States that the depth of every `pick` node and the slot of every `setRes` and `setErr` node
    of the code `c` satisfy `R`. -/
def OpsOK (R : Nat → Prop) : Code → Prop
  | .pick d => R d
  | .setRes k | .setErr k => R k
  | .uidIn _ _ t e | .typeIs _ _ t e | .cond t e | .seq t e | .handle t e => OpsOK R t ∧ OpsOK R e
  | .guard _ t => OpsOK R t
  | _ => True

/-- For every bound `B` and code `c` whose slots and depths are at most `B`,
    `SzW.codeOpMax c ≤ B`. -/
theorem codeOpMax_le {B : Nat} : ∀ {c : Code}, OpsOK (· ≤ B) c → SzW.codeOpMax c ≤ B
  | .pick d, h | .setRes d, h | .setErr d, h => by simpa [OpsOK, SzW.codeOpMax] using h
  | .uidIn _ _ t e, h | .typeIs _ _ t e, h | .cond t e, h | .seq t e, h | .handle t e, h => by
    have := codeOpMax_le (c := t) h.1; have := codeOpMax_le (c := e) h.2
    simp only [SzW.codeOpMax]; omega
  | .guard _ t, h => by
    have := codeOpMax_le (c := t) h
    simpa [SzW.codeOpMax] using this
  | .expr _, _ | .actionEq _, _ | .lit _, _ | .halt, _ | .skip, _ => by simp [SzW.codeOpMax]

section
variable {R : Nat → Prop}

theorem ops_seqs : ∀ {cs : List Code}, (∀ c ∈ cs, OpsOK R c) → OpsOK R (seqs cs)
  | [], _ => trivial
  | c :: cs, h => ⟨h c (List.mem_cons_self ..), ops_seqs fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem ops_dispatchIn : ∀ {bs : List (List EntityUID × Code)},
    (∀ b ∈ bs, OpsOK R b.2) → OpsOK R (dispatchIn bs)
  | [], _ => trivial
  | [_], h => h _ (List.mem_singleton_self _)
  | b :: b' :: rest, h => by
    simp only [dispatchIn, OpsOK]
    exact ⟨h b (List.mem_cons_self ..), ops_dispatchIn fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem ops_typeChain (v : Var) : ∀ {cs : List (EntityType × Code)},
    (∀ x ∈ cs, OpsOK R x.2) → OpsOK R (typeChain v cs)
  | [], _ => trivial
  | [_], h => h _ (List.mem_singleton_self _)
  | x :: x' :: rest, h => by
    simp only [typeChain, OpsOK]
    exact ⟨h x (List.mem_cons_self ..), ops_typeChain v fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem ops_uidChain (v : Var) : ∀ {gs : List (EntityUID × Code)},
    (∀ g ∈ gs, OpsOK R g.2) → OpsOK R (uidChain v gs)
  | [], _ => trivial
  | g :: gs, h => by
    simp only [uidChain, OpsOK]
    exact ⟨h g (List.mem_cons_self ..), ops_uidChain v fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem index_fst_lt : ∀ {k : Nat} {ps : List (Policy × Merged.MTypedExpr)} {it : Item},
    it ∈ index k ps → it.1 < k + ps.length
  | _, [], _, h => by simp [index] at h
  | k, (p, m) :: ps, it, h => by
    simp only [index, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := index_fst_lt h; simp only [List.length_cons]; omega

end

/-! ### The full path -/

section F
open Cedarc.FullPath
variable {R : Nat → Prop}

theorem ops_peel {tail : Merged.MTypedExpr → Code} (ht : ∀ m, OpsOK R (tail m)) :
    ∀ m, OpsOK R (peel tail m)
  | .and ml mr anns => by
    have ih := ops_peel ht mr
    simp only [peel]
    split
    · exact ih
    · split
      · exact ih
      · exact ht _
  | .lit _ _ | .var _ _ | .ite _ _ _ _ | .or _ _ _ | .binaryApp _ _ _ _
  | .unaryApp _ _ _ | .getAttr _ _ _ | .hasAttr _ _ _ | .extHasAttr _ _ _ _
  | .set _ _ | .call _ _ _ | .record _ _ => ht _

theorem ops_block (decided : Bool) (it : Item) (m : Merged.MTypedExpr) (hk : R it.1) :
    OpsOK R (block decided it m) := by
  unfold block
  split
  · exact ops_peel (tail := handledRes it.1)
      (fun m' => by simp only [handledRes, OpsOK]; exact ⟨⟨trivial, hk⟩, hk⟩) m
  · exact ⟨trivial, hk⟩

theorem ops_classBlock {envs : List TypeEnv} (us : List EntityUID) {it : Item} (hk : R it.1) :
    OpsOK R (classBlock envs us it) := by
  unfold classBlock fullBlock
  split
  · exact ops_block true it _ hk
  · exact ops_block false it _ hk

theorem ops_indexTree {codeIn : List EntityUID → Item → Code} {code : Item → Code}
    (hcode : ∀ it : Item, R it.1 → OpsOK R (code it)) (envs : List TypeEnv) :
    ∀ (vs : List Var) (L : List Item), (∀ it ∈ L, R it.1) →
      OpsOK R (lowerTree codeIn code (indexTree (fun it : Item => it.2.1) envs vs L))
  | [], L, h => by
    rw [indexTree, lowerTree_leaf]
    exact ops_seqs fun c hc => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc
      exact hcode it (h it hit)
  | v :: vs, L, h => by
    simp only [indexTree]
    split
    · rw [lowerTree_uid]
      simp only [OpsOK]
      refine ⟨ops_indexTree hcode envs vs _ fun it hit => h it (List.mem_filter.1 hit).1,
        ops_uidChain v ?_⟩
      intro g hg
      simp only [List.map_map, List.mem_map, Function.comp_def] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      unfold pinnedGroups at hg'
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hg'
      rw [lowerTree_leaf]
      exact ops_seqs fun c hc => by
        obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc
        exact hcode it (h it (List.mem_filter.1 hit).1)
    · exact ops_indexTree hcode envs vs L h

theorem ops_splitFull {codeIn : List EntityUID → Item → Code} {code : Item → Code}
    (hcode : ∀ it : Item, R it.1 → OpsOK R (code it)) :
    ∀ (vs : List Var) (envs : List TypeEnv) (L : List Item), (∀ it ∈ L, R it.1) →
      OpsOK R (lowerTree codeIn code (splitFull vs envs L))
  | [], envs, L, h => by
    simp only [splitFull, splitTree]
    exact ops_indexTree hcode envs pinVars L h
  | v :: vs, envs, L, h => by
    simp only [splitFull, splitTree]
    split
    · exact ops_splitFull hcode vs envs L h
    · split
      · rw [lowerTree_typeIs]
        apply ops_typeChain
        intro b hb
        simp only [List.map_map, List.mem_map, Function.comp_def] at hb
        obtain ⟨g, hg, rfl⟩ := hb
        dsimp only
        rw [filterMap_liveRefine]
        exact ops_splitFull hcode vs g.2 _ fun it hit => h it (List.mem_filter.1 hit).1
      · exact ops_splitFull hcode vs envs L h

theorem ops_dispatchTree {envs : List TypeEnv} {items : List Item} (h : ∀ it ∈ items, R it.1) :
    OpsOK R (lowerTree (classBlock envs) fullBlock (dispatchTree envs items)) := by
  unfold dispatchTree
  cases hc : actionClasses envs items with
  | nil =>
    simp only
    rw [lowerTree_leaf]
    exact ops_seqs fun c hc => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc
      exact ops_block false it _ (h it hit)
  | cons us cs =>
    simp only
    rw [lowerTree_action]
    apply ops_dispatchIn
    intro b hb
    simp only [List.map_map, List.mem_map, Function.comp_def] at hb
    obtain ⟨us', hus', rfl⟩ := hb
    simp only [classTree]
    exact ops_splitFull (fun it hit => ops_classBlock us' hit) splitVars _ _
      (fun it hit => h it (List.mem_filter.1 hit).1)

/-- For every relation `R`, environments `envs`, mode and policies with typings `pms` such that
    the index of every item of `index 0 pms` satisfies `R`, every slot and depth of
    `FullPath.codeOf envs mode pms` satisfies `R`. -/
theorem ops_codeOf {envs : List TypeEnv} (mode : Mode) {pms : List (Policy × Merged.MTypedExpr)}
    (h : ∀ it ∈ index 0 pms, R it.1) : OpsOK R (codeOf envs mode pms) := by
  have hitems : ∀ it ∈ (index 0 pms).filter (!falseEverywhere ·), R it.1 :=
    fun it hit => h it (List.mem_filter.1 hit).1
  simp only [codeOf, arrange, schedule_id, OpsOK, and_true]
  generalize (index 0 pms).filter (!falseEverywhere ·) = items at hitems ⊢
  cases mode with
  | plain =>
    simp only [fullTree]
    rw [lowerTree_leaf]
    exact ops_seqs fun c hc => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc
      exact ops_block false it _ (hitems it hit)
  | dispatch =>
    simp only [fullTree]
    rw [lowerTree_seq]
    simp only [OpsOK]
    exact ⟨ops_dispatchTree fun it hit => hitems it (List.mem_filter.1 hit).1,
      ops_indexTree (fun it hit => ops_block false it _ hit) envs pinVars _
        fun it hit => hitems it (List.mem_filter.1 hit).1⟩

end F

/-- For all environments `envs`, modes and policies with typings `pms`, the slots and depths of
    `FullPath.codeOf envs mode pms` are at most `pms.length`. -/
theorem fullCodeOf_ops_le (envs : List TypeEnv) (mode : FullPath.Mode)
    (pms : List (Policy × Merged.MTypedExpr)) :
    SzW.codeOpMax (FullPath.codeOf envs mode pms) ≤ pms.length :=
  codeOpMax_le (ops_codeOf mode fun it hit => by have := index_fst_lt hit; omega)

/-- **Slots of the full program.** For all environments `envs`, modes, policies `ps` and typings
    `ms` such that `mergedIn p envs` returns the typing at the position of `p`, the slots and
    depths of `Steps.fullCode envs mode ps ms` are at most `ps.length`. -/
theorem fullCode_ops_le {envs : List TypeEnv} (mode : FullPath.Mode) {ps : Policies}
    {ms : List Merged.MTypedExpr} (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    SzW.codeOpMax (Steps.fullCode envs mode ps ms) ≤ ps.length := by
  obtain ⟨h1, -, -⟩ := SzF.fullPolicies_inv hT
  have hl : (Steps.policiesAll Steps.fullPolicy envs ps ms).length = ps.length := by
    have := h1.length_eq; simp only [List.length_map] at this; omega
  unfold Steps.fullCode Steps.fullCode3
  rw [← hl]
  exact fullCodeOf_ops_le _ _ _

/-! ### The decision path -/

section D
open Cedarc.DecisionPath
variable {R : Nat → Prop}

mutual
theorem ops_lowerTree {α : Type} {Q : α → Prop} {U : Var → List EntityUID → Prop}
    {T : EntityType → Prop} (code : α → Code) (hc : ∀ x, Q x → OpsOK R (code x)) :
    ∀ t : Pass.Tree α, SzD.TreeOK Q U T t → OpsOK R (lowerTree (fun _ => code) code t)
  | .leaf _ items, h => by
    simp only [lowerTree]
    exact ops_seqs fun c hc' => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc'
      exact hc x (h x hx)
  | .action cs, h => by
    simp only [lowerTree]
    exact ops_dispatchIn (ops_lowerClasses code hc cs h)
  | .typeIs v cs, h => by
    simp only [lowerTree]
    exact ops_typeChain v (ops_lowerCases code hc cs h)
  | .uid v gs rest, h => by
    simp only [lowerTree]
    exact ⟨ops_lowerTree code hc rest h.1, ops_uidChain v (ops_lowerGroups code hc v gs h.2)⟩
  | .seq a b, h => by
    simp only [lowerTree]
    exact ⟨ops_lowerTree code hc a h.1, ops_lowerTree code hc b h.2⟩
  | .halt, _ => by simp [lowerTree, OpsOK]

theorem ops_lowerClasses {α : Type} {Q : α → Prop} {U : Var → List EntityUID → Prop}
    {T : EntityType → Prop} (code : α → Code) (hc : ∀ x, Q x → OpsOK R (code x)) :
    ∀ cs : List (List EntityUID × Pass.Tree α), SzD.ClassesOK Q U T cs →
    ∀ b ∈ lowerClasses (fun _ => code) cs, OpsOK R b.2
  | [], _, b, hb => by simp [lowerClasses] at hb
  | (us, t) :: cs, h, b, hb => by
    simp only [lowerClasses, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ops_lowerTree code hc t h.2.1
    · exact ops_lowerClasses code hc cs h.2.2 b hb

theorem ops_lowerCases {α : Type} {Q : α → Prop} {U : Var → List EntityUID → Prop}
    {T : EntityType → Prop} (code : α → Code) (hc : ∀ x, Q x → OpsOK R (code x)) :
    ∀ cs : List (EntityType × Pass.Tree α), SzD.CasesOK Q U T cs →
    ∀ b ∈ lowerCases (fun _ => code) code cs, OpsOK R b.2
  | [], _, b, hb => by simp [lowerCases] at hb
  | (ty, t) :: cs, h, b, hb => by
    simp only [lowerCases, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ops_lowerTree code hc t h.2.1
    · exact ops_lowerCases code hc cs h.2.2 b hb

theorem ops_lowerGroups {α : Type} {Q : α → Prop} {U : Var → List EntityUID → Prop}
    {T : EntityType → Prop} (code : α → Code) (hc : ∀ x, Q x → OpsOK R (code x)) (v : Var) :
    ∀ gs : List (EntityUID × Pass.Tree α), SzD.GroupsOK Q U T v gs →
    ∀ b ∈ lowerGroups (fun _ => code) code gs, OpsOK R b.2
  | [], _, b, hb => by simp [lowerGroups] at hb
  | (u, t) :: gs, h, b, hb => by
    simp only [lowerGroups, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ops_lowerTree code hc t h.2.1
    · exact ops_lowerGroups code hc v gs h.2.2 b hb
end

theorem ops_chainOf : ∀ {c : Code}, OpsOK R c →
    (∀ b ∈ (chainOf c).1, OpsOK R b.2) ∧ OpsOK R (chainOf c).2
  | .uidIn .action us t e, h => by
    simp only [OpsOK] at h
    have ih := ops_chainOf h.2
    simp only [chainOf]
    refine ⟨fun b hb => ?_, ih.2⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h.1
    · exact ih.1 b hb
  | .uidIn .principal _ _ _, h | .uidIn .resource _ _ _, h | .uidIn .context _ _ _, h
  | .expr _, h | .actionEq _, h | .typeIs _ _ _ _, h | .cond _ _, h | .seq _ _, h
  | .handle _ _, h | .guard _ _, h | .lit _, h | .pick _, h | .setRes _, h | .setErr _, h
  | .halt, h | .skip, h => ⟨by simp [chainOf], by simpa [chainOf] using h⟩

theorem ops_chainBuild : ∀ {bs : List (List EntityUID × Code)} {f : Code},
    (∀ b ∈ bs, OpsOK R b.2) → OpsOK R f → OpsOK R (chainBuild bs f)
  | [], _, _, hf => hf
  | b :: bs, f, h, hf => by
    simp only [chainBuild, OpsOK]
    exact ⟨h b (List.mem_cons_self ..), ops_chainBuild (fun x hx => h x (List.mem_cons_of_mem _ hx)) hf⟩

theorem ops_mergeEq {bs : List (List EntityUID × Code)} (h : ∀ b ∈ bs, OpsOK R b.2) :
    ∀ b ∈ mergeEq bs, OpsOK R b.2 := by
  intro b hb
  obtain ⟨⟨b', hb', e⟩, -⟩ := SzD.mergeEq_mem bs.length bs le_rfl b hb
  exact e ▸ h b' hb'

theorem ops_mergeChain {c : Code} (h : OpsOK R c) : OpsOK R (mergeChain c) := by
  unfold mergeChain
  split
  · have hc := ops_chainOf h
    exact ops_chainBuild (ops_mergeEq fun b hb => hc.1 b (List.mem_filter.1 hb).1) hc.2
  · exact h

theorem ops_mergeAction : ∀ {c : Code}, OpsOK R c → OpsOK R (mergeAction c)
  | .seq a b, h => ⟨ops_mergeAction h.1, ops_mergeAction h.2⟩
  | .uidIn .action _ _ _, h => ops_mergeChain h
  | .uidIn .principal _ _ _, h | .uidIn .resource _ _ _, h | .uidIn .context _ _ _, h
  | .expr _, h | .actionEq _, h | .typeIs _ _ _ _, h | .cond _ _, h
  | .handle _ _, h | .guard _ _, h | .lit _, h | .pick _, h | .setRes _, h | .setErr _, h
  | .halt, h | .skip, h => by simpa [mergeAction] using h

theorem ops_stop (allow : Bool) (h0 : R 0) : OpsOK R (DecisionPath.stop allow) := by
  cases allow <;> simp [DecisionPath.stop, OpsOK, h0]

theorem ops_peelStop (allow : Bool) (h0 : R 0) :
    ∀ m : Merged.MTypedExpr, OpsOK R (peel (DecisionPath.handledStop allow) m)
  | .and ml mr x => by
    have ih := ops_peelStop allow h0 mr
    simp only [peel]
    split
    · exact ih
    · split
      · exact ih
      · exact ⟨⟨trivial, ops_stop allow h0, trivial⟩, trivial⟩
  | .lit .. | .var .. | .ite .. | .or .. | .unaryApp .. | .binaryApp ..
  | .getAttr .. | .hasAttr .. | .extHasAttr .. | .set .. | .record ..
  | .call .. => ⟨⟨trivial, ops_stop allow h0, trivial⟩, trivial⟩

theorem ops_dblock (h0 : R 0) (it : Item) : OpsOK R (DecisionPath.block it) := by
  unfold DecisionPath.block
  split
  · exact ops_stop _ h0
  · split
    · exact ⟨trivial, ops_stop _ h0, trivial⟩
    · exact ops_peelStop _ h0 _

theorem ops_codeOfItems (h0 : R 0) (envs : List TypeEnv) (all : List Item) :
    OpsOK R (codeOfItems envs all) := by
  have ht := SzD.treeOK_decisionTree (Q := fun _ : Item => True) (U := fun _ _ => True)
    (T := fun _ => True) (envs := envs) (all := all)
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial)
  exact ops_mergeAction (ops_lowerTree DecisionPath.block (fun x _ => ops_dblock h0 x) _ ht)

end D

/-- For all environments `envs` and policies with typings `pms`, the slots and depths of
    `DecisionPath.codeOf envs pms` are `0`. -/
theorem decisionCodeOf_ops_le (envs : List TypeEnv) (pms : List (Policy × Merged.MTypedExpr)) :
    SzW.codeOpMax (DecisionPath.codeOf envs pms) ≤ 0 :=
  codeOpMax_le (ops_codeOfItems (R := (· ≤ 0)) (le_refl 0) envs _)

/-- **Slots of the decision program.** For all environments `envs`, policies `ps` and typings
    `ms`, the slots and depths of `Steps.decisionCode envs ps ms` are `0`. -/
theorem decisionCode_ops_le (envs : List TypeEnv) (ps : Policies) (ms : List Merged.MTypedExpr) :
    SzW.codeOpMax (Steps.decisionCode envs ps ms) ≤ 0 := by
  rw [SzD.decisionCode_eq]
  exact codeOpMax_le (ops_codeOfItems (R := (· ≤ 0)) (le_refl 0) envs _)

end SzO
end CedarcProofs
