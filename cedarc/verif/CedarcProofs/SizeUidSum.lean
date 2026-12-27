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
import CedarcProofs.CompletenessInput

/-!
# The uids of a code are bounded by the environments plus the instruction bound

`fullCode_uidCount_le` and `SzD.lowerItems_uidCount_le` bound the number of uids of the
`uidIn` nodes of a code (`uidCount`) by `max 1 E * IR.bound`, for `E` environments: every
`uidIn` node has at most `E` uids. This module proves a sum bound instead. The codes of the full
path and of the decision path have one dispatch on the classes of actions, whose classes are
disjoint lists of actions of the environments, so their uids number at most `E` in total; every
other `uidIn` node has one uid (a group of the index on the principal or the resource) and
contributes 2 to `IR.bound`. So `2 * uidCount c ≤ 2 * E + IR.bound c`
(`codeOf_uidCount_le_E`, `lowerItems_uidCount_le_E`), and the same bound holds after
`mergeAction`, which does not add uids.

From these bounds we define `CodeU`, the counterpart of `SzI.CodeB` with the uid count
`E + b / 2` in place of `b * max 1 E` for an instruction bound `b`. The wire bound `progWireA`
of `SizeWirePay.lean` uses it for the table entries of the `jmpAct` instructions and the uid
literals of the arena, so that bound is linear in `b` and in `E` instead of in `b * E`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc Cedarc.IR Cedarc.Pass
open Cedarc.Compiler (except_bind_ok_iff exprNodes mnodes)

namespace CedarcProofs
namespace SzU

/-! ### The dispatch on the classes of actions -/

/-- For every list `bs` of classes whose codes have twice their `uidCount` at most their
    `IR.bound`, twice `uidCount (dispatchIn bs)` is at most twice the number of uids of the
    classes plus `IR.bound (dispatchIn bs)`. -/
theorem uidCount_dispatchIn_le : ∀ (bs : List (List EntityUID × Code)),
    (∀ b ∈ bs, 2 * uidCount b.2 ≤ bound b.2) →
    2 * uidCount (dispatchIn bs) ≤ 2 * (bs.map fun b => b.1.length).sum + bound (dispatchIn bs)
  | [], _ => by simp [dispatchIn, uidCount]
  | [(us, c)], h => by
    have : 2 * uidCount c ≤ bound c := h (us, c) (by simp)
    simp only [dispatchIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | (us, c) :: b :: rest, h => by
    have h1 : 2 * uidCount c ≤ bound c := h (us, c) (by simp)
    have ih := uidCount_dispatchIn_le (b :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [dispatchIn, uidCount, bound, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- For every key function `key` and list `xs`, the lengths of the groups of
    `largestLast size (groupByKey key xs)` sum to `xs.length`. -/
theorem groups_sum {α κ : Type} [BEq κ] (size : κ × List α → Nat) (key : α → κ) (xs : List α) :
    ((largestLast size (groupByKey key xs)).map fun g => g.2.length).sum = xs.length := by
  have h1 := ((largestLast_perm size (groupByKey key xs)).map fun g => g.2.length).sum_eq
  have h2 := (groupByKey_perm key xs).length_eq
  rw [List.length_flatten, List.map_map] at h2
  rw [h1, ← h2]
  rfl

/-- The classes of actions of the full path have at most `envs.length` actions in total. -/
theorem actionClasses_sum_le (envs : List TypeEnv) (items : List Item) :
    ((FullPath.actionClasses envs items).map fun us => us.length).sum ≤ envs.length := by
  unfold FullPath.actionClasses
  rw [List.map_map]
  have h := groups_sum (fun g => g.2.length)
    (fun a => (items.filter (mayHold envs a)).map (·.1)) (envActions envs)
  have := SzD.envActions_length_le envs
  simp only [Function.comp_def] at h ⊢
  omega

/-- The classes of actions of the decision path have at most `envs.length` actions in total. -/
theorem classList_sum_le (envs : List TypeEnv) (all : List Item) :
    ((DecisionPath.classList envs all).map fun g => (g.map Prod.fst).length).sum ≤
      envs.length := by
  unfold DecisionPath.classList
  rw [List.map_map]
  have h := groups_sum (fun g => g.2.length)
    (fun p : EntityUID × List Item => DecisionPath.classKey p.2) (DecisionPath.perAction envs all)
  have h2 : (DecisionPath.perAction envs all).length = (envActions envs).length := by
    simp [DecisionPath.perAction]
  have := SzD.envActions_length_le envs
  simp only [Function.comp_def, List.length_map] at h ⊢
  omega

/-! ### The full path -/

section
open SzF FullPath

/-- Every code whose `uidIn` nodes have at most one uid each has at most half of its `IR.bound`
    uids: every `uidIn` node adds 2 to `IR.bound`. -/
theorem uidCount_ok1 : ∀ {c : Code},
    SzF.CodeOK (fun _ => True) (fun us => us.length ≤ 1) (fun _ => True) c →
    2 * uidCount c ≤ bound c := by
  intro c
  induction c with
  | uidIn _ us t e iht ihe =>
    intro h
    have h1 : us.length ≤ 1 := h.1
    have := iht h.2.1; have := ihe h.2.2
    simp only [uidCount, bound]
    omega
  | typeIs _ _ t e iht ihe =>
    intro h; have := iht h.2.1; have := ihe h.2.2
    simp only [uidCount, bound]
    omega
  | seq t e iht ihe | cond t e iht ihe | handle t e iht ihe =>
    intro h; have := iht h.1; have := ihe h.2
    simp only [uidCount, bound]
    omega
  | guard m t iht =>
    intro h; have := iht h.2
    simp only [uidCount, bound]
    omega
  | _ => intro _; simp only [uidCount]; omega

theorem hC1 : ∀ (a b : Merged.MTypedExpr) anns,
    (fun _ => True : Merged.MTypedExpr → Prop) (.and a b anns) → True ∧ True :=
  fun _ _ _ _ => ⟨trivial, trivial⟩

theorem item1 (it : Item) : SzF.ItemOK (fun _ => True) (fun us => us.length ≤ 1) it :=
  ⟨trivial, fun _ _ _ => by simp⟩

/-- Twice the uid count of the code of the dispatch tree of the full path is at most
    `2 * envs.length` plus its `IR.bound`. -/
theorem dispatchTree_uidCount_le (envs : List TypeEnv) (items : List Item) :
    2 * uidCount (lowerTree (classBlock envs) fullBlock (dispatchTree envs items)) ≤
      2 * envs.length + bound (lowerTree (classBlock envs) fullBlock (dispatchTree envs items)) := by
  unfold dispatchTree
  have hs := actionClasses_sum_le envs items
  cases hc : actionClasses envs items with
  | nil =>
    simp only
    rw [lowerTree_leaf]
    refine le_trans (uidCount_ok1 (SzF.seqs_ok fun c hc => ?_)) (Nat.le_add_left _ _)
    obtain ⟨it, -, rfl⟩ := List.mem_map.1 hc
    exact SzF.block_ok hC1 false it trivial
  | cons us cs =>
    simp only
    rw [lowerTree_action]
    rw [hc] at hs
    refine le_trans (uidCount_dispatchIn_le _ ?_) ?_
    · intro b hb
      simp only [List.map_map, List.mem_map, Function.comp_def] at hb
      obtain ⟨us', -, rfl⟩ := hb
      apply uidCount_ok1
      simp only [classTree]
      exact SzF.splitFull_ok (fun it _ => SzF.classBlock_ok hC1 (fun _ _ _ => trivial) us' trivial)
        splitVars _ _ (fun _ _ _ => trivial) (fun it _ => item1 it)
    · simp only [List.map_map, Function.comp_def] at hs ⊢
      omega

/-- **Uid count of the full program, sum form.** For all environments `envs`, modes and
    policies with typings `pms`, twice the number of uids of the `uidIn` nodes of
    `FullPath.codeOf envs mode pms` is at most `2 * envs.length` plus its `IR.bound`. -/
theorem codeOf_uidCount_le_E (envs : List TypeEnv) (mode : Mode)
    (pms : List (Policy × Merged.MTypedExpr)) :
    2 * uidCount (codeOf envs mode pms) ≤ 2 * envs.length + bound (codeOf envs mode pms) := by
  simp only [codeOf, arrange, schedule_id, uidCount, bound]
  generalize (index 0 pms).filter (!falseEverywhere ·) = items
  cases mode with
  | plain =>
    simp only [fullTree]
    rw [lowerTree_leaf]
    have := uidCount_ok1 (c := seqs (items.map fullBlock)) (SzF.seqs_ok fun c hc => by
      obtain ⟨it, -, rfl⟩ := List.mem_map.1 hc
      exact SzF.block_ok hC1 false it trivial)
    omega
  | dispatch =>
    simp only [fullTree]
    rw [lowerTree_seq]
    simp only [uidCount, bound]
    have h1 := dispatchTree_uidCount_le envs (items.filter (!anyAction ·.2.1))
    have h2 := uidCount_ok1 (SzF.indexTree_ok (codeIn := classBlock envs) (code := fullBlock)
      (fun it _ => SzF.block_ok hC1 false it trivial) envs pinVars
      (items.filter (anyAction ·.2.1)) fun it _ => item1 it)
    omega

/-- **Uid count of the full code, sum form.** For all environments `envs`, modes, policies `ps`
    and typings `ms`, twice `uidCount (Steps.fullCode envs mode ps ms)` is at most
    `2 * envs.length` plus its `IR.bound`. -/
theorem fullCode_uidCount_le_E (envs : List TypeEnv) (mode : Mode) (ps : Policies)
    (ms : List Merged.MTypedExpr) :
    2 * uidCount (Steps.fullCode envs mode ps ms) ≤
      2 * envs.length + bound (Steps.fullCode envs mode ps ms) :=
  codeOf_uidCount_le_E envs mode _

end

/-! ### The decision path -/

section
open SzD DecisionPath

theorem treeOK_splitBranch1 (vs : List Var) (envs : List TypeEnv) (L : List Item) :
    TreeOK (fun _ : Item => True) (fun _ us => us.length ≤ 1) (fun _ => True)
      (splitBranch vs envs L) :=
  treeOK_splitTree envs (fun envs' L _ => treeOK_branchTree _ _ _ envs'
      (fun _ _ _ _ _ => by simp) (fun _ _ => trivial))
    (fun _ _ _ _ _ _ => trivial) vs envs L (fun _ _ _ _ => trivial) (fun _ h => h)
    (fun _ _ => trivial)

theorem treeOK_splitFall1 (S : List Nat) (vs : List Var) (envs : List TypeEnv) (L : List Item) :
    TreeOK (fun _ : Item => True) (fun _ us => us.length ≤ 1) (fun _ => True)
      (splitFall S vs envs L) :=
  treeOK_splitTree envs (fun envs' L _ => treeOK_branchFall _ _ _ envs'
      (fun _ _ _ _ _ => by simp) (fun _ _ => trivial))
    (fun _ _ _ _ _ _ => trivial) vs envs L (fun _ _ _ _ => trivial) (fun _ h => h)
    (fun _ _ => trivial)

/-- Every code whose `uidIn` nodes have at most one uid each has at most half of its `IR.bound`
    uids. -/
theorem uidCount2_le_of_codeOK {P : Merged.MTypedExpr → Prop} {T : EntityType → Prop} :
    ∀ {c : Code}, CodeOK P (fun _ us => us.length ≤ 1) T c → 2 * uidCount c ≤ bound c
  | .uidIn _ us t e, h => by
    have h1 := uidCount2_le_of_codeOK h.2.1
    have h2 := uidCount2_le_of_codeOK h.2.2
    have h3 : us.length ≤ 1 := h.1
    simp only [uidCount, bound]
    omega
  | .typeIs _ _ t e, h => by
    have h1 := uidCount2_le_of_codeOK h.2.1
    have h2 := uidCount2_le_of_codeOK h.2.2
    simp only [uidCount, bound]
    omega
  | .cond t e, h | .handle t e, h | .seq t e, h => by
    have h1 := uidCount2_le_of_codeOK h.1
    have h2 := uidCount2_le_of_codeOK h.2
    simp only [uidCount, bound]
    omega
  | .guard _ t, h => by
    have h1 := uidCount2_le_of_codeOK h.2
    simp only [uidCount, bound]
    omega
  | .expr _, _ | .actionEq _, _ | .lit _, _ | .pick _, _ | .setRes _, _ | .setErr _, _
  | .halt, _ | .skip, _ => by simp [uidCount]

theorem lowerTree_uid1 {t : Pass.Tree Item}
    (h : TreeOK (fun _ : Item => True) (fun _ us => us.length ≤ 1) (fun _ => True) t) :
    2 * uidCount (lowerTree (fun _ => block) block t) ≤ bound (lowerTree (fun _ => block) block t) :=
  uidCount2_le_of_codeOK (codeOK_lowerTree (P := fun _ => True) block
    (fun _ _ => codeOK_block (fun _ _ _ _ => ⟨trivial, trivial⟩) trivial) t h)

/-- The dispatch on the classes `classList envs all`, each with the code of a tree that
    satisfies `TreeOK` with at most one uid per `uidIn` node, has twice its uid count at most
    `2 * envs.length` plus its `IR.bound`. -/
theorem dispatch_uid (envs : List TypeEnv) (all : List Item)
    (f : List (EntityUID × List Item) → Pass.Tree Item)
    (hf : ∀ g, TreeOK (fun _ : Item => True) (fun _ us => us.length ≤ 1) (fun _ => True) (f g)) :
    2 * uidCount (lowerTree (fun _ => block) block
        (.action ((classList envs all).map fun g => (g.map Prod.fst, f g)))) ≤
      2 * envs.length + bound (lowerTree (fun _ => block) block
        (.action ((classList envs all).map fun g => (g.map Prod.fst, f g)))) := by
  rw [lowerTree_action]
  have hs := classList_sum_le envs all
  refine le_trans (uidCount_dispatchIn_le _ ?_) ?_
  · intro b hb
    simp only [List.map_map, List.mem_map, Function.comp_def] at hb
    obtain ⟨g, -, rfl⟩ := hb
    exact lowerTree_uid1 (hf g)
  · simp only [List.map_map, Function.comp_def] at hs ⊢
    omega

/-- **Uid count of the code of the decision tree, sum form.** For all environments `envs` and
    items `all`, twice `uidCount (DecisionPath.lowerItems envs all)` is at most
    `2 * envs.length` plus its `IR.bound`. -/
theorem lowerItems_uidCount_le_E (envs : List TypeEnv) (all : List Item) :
    2 * uidCount (lowerItems envs all) ≤ 2 * envs.length + bound (lowerItems envs all) := by
  unfold lowerItems
  dsimp only [decisionTree]
  split
  · exact dispatch_uid envs all _ fun g => treeOK_splitBranch1 _ _ _
  · unfold factoredTree
    dsimp only
    rw [lowerTree_seq, lowerTree_seq, lowerTree_seq, lowerTree_halt]
    simp only [uidCount, bound]
    have h1 := lowerTree_uid1 (treeOK_phaseTree (Q := fun _ : Item => True)
      (U := fun _ us => us.length ≤ 1) (T := fun _ => True) (fun it : Item => it.2.1) envs
      (fun _ _ _ _ _ => by simp) pinVars (L := runForbids allowOf stops
        (all.filter fun it => (sharedPositions envs all (classList envs all)).contains it.1))
      (fun _ _ => trivial))
    have h2 := lowerTree_uid1 (treeOK_phaseTree (Q := fun _ : Item => True)
      (U := fun _ us => us.length ≤ 1) (T := fun _ => True) (fun it : Item => it.2.1) envs
      (fun _ _ _ _ _ => by simp) pinVars (L := runPermits allowOf stops
        (all.filter fun it => (sharedPositions envs all (classList envs all)).contains it.1))
      (fun _ _ => trivial))
    have h3 := dispatch_uid envs all (fun g => splitFall (sharedPositions envs all (classList envs all))
      splitVars (envsOf envs (g.map Prod.fst)) (classItems envs all g)) fun g => treeOK_splitFall1
      (sharedPositions envs all (classList envs all)) splitVars _ _
    omega

end

/-! ### Codes with the sum bound on the uids -/

/-- The code `c` has at most `b` instructions, at most `E + b / 2` uids in its `uidIn` nodes,
    expressions of depth at most `d`, atoms at most `max a (E + b / 2)`, and atoms at most `a`
    without the tables of its `uidIn` chains (`SzL.codeAtomL`). This is `SzI.CodeB` with the
    uid count `E + b / 2` in place of `b * max 1 E`. -/
def CodeU (c : Code) (b d a E : Nat) : Prop :=
  IR.bound c ≤ b ∧ 2 * uidCount c ≤ 2 * E + b ∧ exprMax mdepth c ≤ d ∧
    codeAtomMax c ≤ max a (E + b / 2) ∧ SzL.codeAtomL c ≤ a

/-- Builds `CodeU` from bounds on the instructions, the uids, the depth and the atoms of a code,
    over `E'` environments with `E' ≤ E`. -/
theorem codeU_of {c : Code} {b b' d a A E E' : Nat} (hb : IR.bound c ≤ b') (hbb : b' ≤ b)
    (hE : E' ≤ E) (hu : 2 * uidCount c ≤ 2 * E' + b') (hd : exprMax mdepth c ≤ d)
    (ha : codeAtomMax c ≤ max A (uidCount c)) (haL : SzL.codeAtomL c ≤ A) (hA : A ≤ a) :
    CodeU c b d a E :=
  ⟨by omega, by omega, hd, by omega, by omega⟩

section
variable {s : Schema} {ps : Policies} {ms : List Merged.MTypedExpr}

/-- The full code of the static policies satisfies `CodeU` with the bound `SzI.fullCodeW`, the
    depth `nodesMax ps` and the atoms `max (polAtomMax ps) (schemaAtomMax s)`. -/
theorem fullCode_U (mode : FullPath.Mode)
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) :
    CodeU (Steps.fullCode s.environments mode ps ms) (SzI.fullCodeW s.environments ps)
      (SzD.nodesMax ps) (max (polAtomMax ps) (schemaAtomMax s)) s.environments.length := by
  have := envsAtomMax_environments s
  have hb := fullCode_bound_le_W mode hT
  have hu := fullCode_uidCount_le_E s.environments mode ps ms
  exact codeU_of hb (le_refl _) (le_refl _) (by omega)
    ((SzI.nodesMax_eq ps) ▸ fullCode_mdepth_le mode hT) (fullCode_atoms_le mode hT)
    (SzL.fullCode_atomsL_le mode hT) (by omega)

/-- The decision code of the static policies satisfies `CodeU` with the bound `SzI.decCodeW`. -/
theorem decisionCode_UW
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) :
    CodeU (Steps.decisionCode s.environments ps ms) (SzI.decCodeW s.environments ps)
      (SzD.nodesMax ps) (max (polAtomMax ps) (schemaAtomMax s)) s.environments.length := by
  have := envsAtomMax_environments s
  have hE : ∀ env ∈ s.environments, env.acts.contains env.reqty.action = true :=
    fun _ h => TypingFF.environments_acts_contains h
  have hL := SzD.lowerItems_bound (envs := s.environments) (SzD.decItems_facts hT).1
  have hW := SzDW.decisionLower_boundW hE hT
  have hb : IR.bound (Steps.decisionCode s.environments ps ms) ≤
      IR.bound (DecisionPath.lowerItems s.environments (SzD.decItems s.environments ps ms)) := by
    rw [SzD.decisionCode_eq]; exact mergeAction_bound _
  have hu : 2 * uidCount (Steps.decisionCode s.environments ps ms) ≤ 2 * s.environments.length +
      IR.bound (DecisionPath.lowerItems s.environments (SzD.decItems s.environments ps ms)) := by
    rw [SzD.decisionCode_eq]
    unfold DecisionPath.codeOfItems
    have h1 := lowerItems_uidCount_le_E s.environments (SzD.decItems s.environments ps ms)
    have h2 := SzD.uidCount_mergeAction_le
      (DecisionPath.lowerItems s.environments (SzD.decItems s.environments ps ms))
    omega
  exact codeU_of hb (le_min hL hW) (le_refl _) hu (SzD.decisionCode_mdepth_le hT)
    (SzD.decisionCode_atoms_le_ps hT) (SzL.decisionCode_atomsL_le hT) (by omega)

/-- The forbids code of the static policies satisfies `CodeU` with the bound
    `SzI.decCodeW s.environments (SzI.forbidsOf ps)`. -/
theorem forbidsCode_UW
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) :
    CodeU (DecisionPath.codeOf s.environments (forbidsAsPermits ps ms))
      (SzI.decCodeW s.environments (SzI.forbidsOf ps)) (SzD.nodesMax ps)
      (max (polAtomMax ps) (schemaAtomMax s)) s.environments.length := by
  have := envsAtomMax_environments s
  have hE : ∀ env ∈ s.environments, env.acts.contains env.reqty.action = true :=
    fun _ h => TypingFF.environments_acts_contains h
  have h := SzD.forbidsCode_uids_atoms_le hT
  have hL := SzD.lowerItems_bound (envs := s.environments) (SzI.forbidsItems_sum_le hT)
  have hW : IR.bound (DecisionPath.lowerItems s.environments
      (index 0 (forbidsAsPermits ps ms))) ≤ SzDW.decW s.environments (SzI.forbidsOf ps) := by
    unfold SzI.forbidsOf; exact SzDW.forbidsLower_boundW hE hT
  have hb : IR.bound (DecisionPath.codeOf s.environments (forbidsAsPermits ps ms)) ≤
      IR.bound (DecisionPath.lowerItems s.environments (index 0 (forbidsAsPermits ps ms))) :=
    mergeAction_bound _
  have hu : 2 * uidCount (DecisionPath.codeOf s.environments (forbidsAsPermits ps ms)) ≤
      2 * s.environments.length +
        IR.bound (DecisionPath.lowerItems s.environments (index 0 (forbidsAsPermits ps ms))) := by
    unfold DecisionPath.codeOf DecisionPath.codeOfItems
    have h1 := lowerItems_uidCount_le_E s.environments (index 0 (forbidsAsPermits ps ms))
    have h2 := SzD.uidCount_mergeAction_le
      (DecisionPath.lowerItems s.environments (index 0 (forbidsAsPermits ps ms)))
    omega
  exact codeU_of hb (le_min hL hW) (le_refl _) hu (SzD.forbidsCode_mdepth_le hT)
    (by have := h.2.2; omega) (le_trans (SzL.forbidsCode_atomsL_le hT) (by omega)) (le_refl _)

/-- The full block of a template satisfies `CodeU` with the bound `SzI.tplFullCodeW`. -/
theorem tplFullCode_UW {id : PolicyID} {t : Template} {m : Merged.MTypedExpr}
    (mode : FullPath.Mode) (hm : mergedIn (trueified id t) (envsLive t s) = .ok m) :
    CodeU (FullPath.codeOf (envsLive t s) mode [Normalize.normMerged (trueified id t) m])
      (SzI.tplFullCodeW s t) (SzI.tplNodes t)
      (max (templateAtomMax t) (schemaAtomMax s)) s.environments.length := by
  have hE := envsLive_length_le t s
  have hn := SzI.exprNodes_trueified_le id t
  have hA := SzI.envsAtomMax_envsLive t s
  have hB := (SzI.tplFullCode_BW (s := s) mode hm).1
  have hu := codeOf_uidCount_le_E (envsLive t s) mode [Normalize.normMerged (trueified id t) m]
  exact codeU_of (le_refl _) hB hE (by omega)
    (le_trans (fullTemplateCode_mdepth_le mode hm) hn) (fullTemplateCode_atoms_le_t mode hm)
    (SzL.fullTemplateCode_atomsL_le_t mode hm) (by omega)

/-- The decision block of a policy `p` over the live environments of a template `t`, where `p`
    has the action scope of `t`, at most `tplNodes t` nodes and atoms at most
    `templateAtomMax t`, satisfies `CodeU` with the bound `SzI.tplDecCodeW`. -/
theorem tplDecCode_UW {p : Policy} {t : Template} {m : Merged.MTypedExpr}
    (hm : mergedIn p (envsLive t s) = .ok m) (hsc : p.actionScope = t.actionScope)
    (hn : exprNodes p.toExpr ≤ SzI.tplNodes t) (hta : exprAtomMax p.toExpr ≤ templateAtomMax t) :
    CodeU (DecisionPath.codeOf (envsLive t s) [Normalize.normMerged p m])
      (SzI.tplDecCodeW s t) (SzI.tplNodes t)
      (max (templateAtomMax t) (schemaAtomMax s)) s.environments.length := by
  have hE := envsLive_length_le t s
  have hA := SzI.envsAtomMax_envsLive t s
  have hu : 2 * uidCount (DecisionPath.codeOf (envsLive t s) [Normalize.normMerged p m]) ≤
      2 * (envsLive t s).length + IR.bound (DecisionPath.lowerItems (envsLive t s)
        (index 0 [Normalize.normMerged p m])) := by
    unfold DecisionPath.codeOf DecisionPath.codeOfItems
    have h1 := lowerItems_uidCount_le_E (envsLive t s) (index 0 [Normalize.normMerged p m])
    have h2 := SzD.uidCount_mergeAction_le (DecisionPath.lowerItems (envsLive t s)
      (index 0 [Normalize.normMerged p m]))
    omega
  have hL := SzL.blockCode_atomsL_le_p hm
  exact codeU_of (mergeAction_bound _) (SzI.tplDecLower_le (s := s) hm hsc hn) hE hu (le_trans (SzD.blockCode_mdepth_le hm) hn)
    (SzD.blockCode_atoms_le_p hm) (by omega) (by omega)

end

/-! ### The literals of a code are bounded by the environments plus half the instruction bound

The literals of a code number at most `IR.bound c / 3 + uidCount c`, and `CodeU` bounds
`uidCount c` by `E + b / 2`. The two bounds count a one-uid `uidIn` node twice:
once in `IR.bound c / 3` through its 2 instructions and once in `uidCount c`. We count the
`uidIn` nodes (`inCount`) and prove `2 * (codeLits c).length + 2 * inCount c ≤ IR.bound c +
2 * uidCount c` for every code (`codeLits_inCount`). On the codes of both paths every `uidIn`
node outside the dispatch on the classes of actions has one uid, so `uidCount c ≤ E +
inCount c`, and the code has at most `E + IR.bound c / 2` literals (`LitsU`). `mergeAction`
does not add literals (`codeLits_mergeAction_le`). -/

/-- Returns the number of `uidIn` nodes of the code `c`. -/
def inCount : Code → Nat
  | .uidIn _ _ t e => inCount t + inCount e + 1
  | .typeIs _ _ t e | .seq t e | .cond t e | .handle t e => inCount t + inCount e
  | .guard _ t => inCount t
  | _ => 0

/-- For every code `c`, twice its number of literals plus twice its number of `uidIn` nodes is
    at most `IR.bound c` plus twice `uidCount c`. -/
theorem codeLits_inCount : ∀ c : Code,
    2 * (SzA.codeLits c).length + 2 * inCount c ≤ bound c + 2 * uidCount c
  | .expr m => by
    have := SzA.mlits_length m
    simp only [SzA.codeLits, bound, uidCount, inCount, Compiler.mnodes]; omega
  | .actionEq _ => by simp [SzA.codeLits, bound, uidCount, inCount]
  | .uidIn _ us t e => by
    have := codeLits_inCount t; have := codeLits_inCount e
    simp only [SzA.codeLits, bound, uidCount, inCount, List.length_append, List.length_map]
    omega
  | .typeIs _ _ t e => by
    have := codeLits_inCount t; have := codeLits_inCount e
    simp only [SzA.codeLits, bound, uidCount, inCount, List.length_append]; omega
  | .seq t e => by
    have := codeLits_inCount t; have := codeLits_inCount e
    simp only [SzA.codeLits, bound, uidCount, inCount, List.length_append]; omega
  | .cond t e => by
    have := codeLits_inCount t; have := codeLits_inCount e
    simp only [SzA.codeLits, bound, uidCount, inCount, List.length_append]; omega
  | .handle t e => by
    have := codeLits_inCount t; have := codeLits_inCount e
    simp only [SzA.codeLits, bound, uidCount, inCount, List.length_append]; omega
  | .guard m t => by
    have := SzA.mlits_length m; have := codeLits_inCount t
    simp only [SzA.codeLits, bound, uidCount, inCount, Compiler.mnodes, List.length_append]
    omega
  | .lit _ | .pick _ | .setRes _ | .setErr _ | .halt | .skip => by
    simp [SzA.codeLits, bound, uidCount, inCount]

/-- For every code `c` and number `E` with `uidCount c ≤ E + inCount c`, twice the number of
    literals of `c` is at most `2 * E + IR.bound c`. -/
theorem codeLits_le_of_inCount {c : Code} {E : Nat} (h : uidCount c ≤ E + inCount c) :
    2 * (SzA.codeLits c).length ≤ 2 * E + bound c := by
  have := codeLits_inCount c
  omega

/-- For every list `bs` of classes whose codes have `uidCount` at most their `inCount`,
    `uidCount (dispatchIn bs)` is at most the number of uids of the classes plus
    `inCount (dispatchIn bs)`. -/
theorem uidCount_dispatchIn_in : ∀ (bs : List (List EntityUID × Code)),
    (∀ b ∈ bs, uidCount b.2 ≤ inCount b.2) →
    uidCount (dispatchIn bs) ≤ (bs.map fun b => b.1.length).sum + inCount (dispatchIn bs)
  | [], _ => by simp [dispatchIn, uidCount]
  | [(us, c)], h => by
    have : uidCount c ≤ inCount c := h (us, c) (by simp)
    simp only [dispatchIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | (us, c) :: b :: rest, h => by
    have h1 : uidCount c ≤ inCount c := h (us, c) (by simp)
    have ih := uidCount_dispatchIn_in (b :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [dispatchIn, uidCount, inCount, List.map_cons, List.sum_cons] at ih ⊢
    omega

section
open SzF FullPath

/-- Every code whose `uidIn` nodes have at most one uid each has at most as many uids as
    `uidIn` nodes. -/
theorem uidCount_in1 : ∀ {c : Code},
    SzF.CodeOK (fun _ => True) (fun us => us.length ≤ 1) (fun _ => True) c →
    uidCount c ≤ inCount c := by
  intro c
  induction c with
  | uidIn _ us t e iht ihe =>
    intro h
    have h1 : us.length ≤ 1 := h.1
    have := iht h.2.1; have := ihe h.2.2
    simp only [uidCount, inCount]
    omega
  | typeIs _ _ t e iht ihe =>
    intro h; have := iht h.2.1; have := ihe h.2.2
    simp only [uidCount, inCount]
    omega
  | seq t e iht ihe | cond t e iht ihe | handle t e iht ihe =>
    intro h; have := iht h.1; have := ihe h.2
    simp only [uidCount, inCount]
    omega
  | guard m t iht =>
    intro h; have := iht h.2
    simp only [uidCount, inCount]
    omega
  | _ => intro _; simp only [uidCount]; omega

theorem dispatchTree_uidCount_in (envs : List TypeEnv) (items : List Item) :
    uidCount (lowerTree (classBlock envs) fullBlock (dispatchTree envs items)) ≤
      envs.length + inCount (lowerTree (classBlock envs) fullBlock (dispatchTree envs items)) := by
  unfold dispatchTree
  have hs := actionClasses_sum_le envs items
  cases hc : actionClasses envs items with
  | nil =>
    simp only
    rw [lowerTree_leaf]
    refine le_trans (uidCount_in1 (SzF.seqs_ok fun c hc => ?_)) (Nat.le_add_left _ _)
    obtain ⟨it, -, rfl⟩ := List.mem_map.1 hc
    exact SzF.block_ok hC1 false it trivial
  | cons us cs =>
    simp only
    rw [lowerTree_action]
    rw [hc] at hs
    refine le_trans (uidCount_dispatchIn_in _ ?_) ?_
    · intro b hb
      simp only [List.map_map, List.mem_map, Function.comp_def] at hb
      obtain ⟨us', -, rfl⟩ := hb
      apply uidCount_in1
      simp only [classTree]
      exact SzF.splitFull_ok (fun it _ => SzF.classBlock_ok hC1 (fun _ _ _ => trivial) us' trivial)
        splitVars _ _ (fun _ _ _ => trivial) (fun it _ => item1 it)
    · simp only [List.map_map, Function.comp_def] at hs ⊢
      omega

/-- For all environments `envs`, modes and policies with typings `pms`, the number of uids of
    `FullPath.codeOf envs mode pms` is at most `envs.length` plus its number of `uidIn` nodes. -/
theorem codeOf_uidCount_in (envs : List TypeEnv) (mode : Mode)
    (pms : List (Policy × Merged.MTypedExpr)) :
    uidCount (codeOf envs mode pms) ≤ envs.length + inCount (codeOf envs mode pms) := by
  simp only [codeOf, arrange, schedule_id, uidCount, inCount]
  generalize (index 0 pms).filter (!falseEverywhere ·) = items
  cases mode with
  | plain =>
    simp only [fullTree]
    rw [lowerTree_leaf]
    have := uidCount_in1 (c := seqs (items.map fullBlock)) (SzF.seqs_ok fun c hc => by
      obtain ⟨it, -, rfl⟩ := List.mem_map.1 hc
      exact SzF.block_ok hC1 false it trivial)
    omega
  | dispatch =>
    simp only [fullTree]
    rw [lowerTree_seq]
    simp only [uidCount, inCount]
    have h1 := dispatchTree_uidCount_in envs (items.filter (!anyAction ·.2.1))
    have h2 := uidCount_in1 (SzF.indexTree_ok (codeIn := classBlock envs) (code := fullBlock)
      (fun it _ => SzF.block_ok hC1 false it trivial) envs pinVars
      (items.filter (anyAction ·.2.1)) fun it _ => item1 it)
    omega

/-- **Literals of the full program.** For all environments `envs`, modes and policies with
    typings `pms`, twice the number of literals of `FullPath.codeOf envs mode pms` is at most
    `2 * envs.length` plus its `IR.bound`. -/
theorem codeOf_lits_le (envs : List TypeEnv) (mode : Mode)
    (pms : List (Policy × Merged.MTypedExpr)) :
    2 * (SzA.codeLits (codeOf envs mode pms)).length ≤
      2 * envs.length + bound (codeOf envs mode pms) :=
  codeLits_le_of_inCount (codeOf_uidCount_in envs mode pms)

end

section
open SzD DecisionPath

theorem uidCount_in_of_codeOK {P : Merged.MTypedExpr → Prop} {T : EntityType → Prop} :
    ∀ {c : Code}, CodeOK P (fun _ us => us.length ≤ 1) T c → uidCount c ≤ inCount c
  | .uidIn _ us t e, h => by
    have h1 := uidCount_in_of_codeOK h.2.1
    have h2 := uidCount_in_of_codeOK h.2.2
    have h3 : us.length ≤ 1 := h.1
    simp only [uidCount, inCount]
    omega
  | .typeIs _ _ t e, h => by
    have h1 := uidCount_in_of_codeOK h.2.1
    have h2 := uidCount_in_of_codeOK h.2.2
    simp only [uidCount, inCount]
    omega
  | .cond t e, h | .handle t e, h | .seq t e, h => by
    have h1 := uidCount_in_of_codeOK h.1
    have h2 := uidCount_in_of_codeOK h.2
    simp only [uidCount, inCount]
    omega
  | .guard _ t, h => by
    have h1 := uidCount_in_of_codeOK h.2
    simp only [uidCount, inCount]
    omega
  | .expr _, _ | .actionEq _, _ | .lit _, _ | .pick _, _ | .setRes _, _ | .setErr _, _
  | .halt, _ | .skip, _ => by simp [uidCount]

theorem lowerTree_in1 {t : Pass.Tree Item}
    (h : TreeOK (fun _ : Item => True) (fun _ us => us.length ≤ 1) (fun _ => True) t) :
    uidCount (lowerTree (fun _ => block) block t) ≤ inCount (lowerTree (fun _ => block) block t) :=
  uidCount_in_of_codeOK (codeOK_lowerTree (P := fun _ => True) block
    (fun _ _ => codeOK_block (fun _ _ _ _ => ⟨trivial, trivial⟩) trivial) t h)

theorem dispatch_in (envs : List TypeEnv) (all : List Item)
    (f : List (EntityUID × List Item) → Pass.Tree Item)
    (hf : ∀ g, TreeOK (fun _ : Item => True) (fun _ us => us.length ≤ 1) (fun _ => True) (f g)) :
    uidCount (lowerTree (fun _ => block) block
        (.action ((classList envs all).map fun g => (g.map Prod.fst, f g)))) ≤
      envs.length + inCount (lowerTree (fun _ => block) block
        (.action ((classList envs all).map fun g => (g.map Prod.fst, f g)))) := by
  rw [lowerTree_action]
  have hs := classList_sum_le envs all
  refine le_trans (uidCount_dispatchIn_in _ ?_) ?_
  · intro b hb
    simp only [List.map_map, List.mem_map, Function.comp_def] at hb
    obtain ⟨g, -, rfl⟩ := hb
    exact lowerTree_in1 (hf g)
  · simp only [List.map_map, Function.comp_def] at hs ⊢
    omega

/-- For all environments `envs` and items `all`, the number of uids of
    `DecisionPath.lowerItems envs all` is at most `envs.length` plus its number of `uidIn`
    nodes. -/
theorem lowerItems_uidCount_in (envs : List TypeEnv) (all : List Item) :
    uidCount (lowerItems envs all) ≤ envs.length + inCount (lowerItems envs all) := by
  unfold lowerItems
  dsimp only [decisionTree]
  split
  · exact dispatch_in envs all _ fun g => treeOK_splitBranch1 _ _ _
  · unfold factoredTree
    dsimp only
    rw [lowerTree_seq, lowerTree_seq, lowerTree_seq, lowerTree_halt]
    simp only [uidCount, inCount]
    have h1 := lowerTree_in1 (treeOK_phaseTree (Q := fun _ : Item => True)
      (U := fun _ us => us.length ≤ 1) (T := fun _ => True) (fun it : Item => it.2.1) envs
      (fun _ _ _ _ _ => by simp) pinVars (L := runForbids allowOf stops
        (all.filter fun it => (sharedPositions envs all (classList envs all)).contains it.1))
      (fun _ _ => trivial))
    have h2 := lowerTree_in1 (treeOK_phaseTree (Q := fun _ : Item => True)
      (U := fun _ us => us.length ≤ 1) (T := fun _ => True) (fun it : Item => it.2.1) envs
      (fun _ _ _ _ _ => by simp) pinVars (L := runPermits allowOf stops
        (all.filter fun it => (sharedPositions envs all (classList envs all)).contains it.1))
      (fun _ _ => trivial))
    have h3 := dispatch_in envs all (fun g => splitFall (sharedPositions envs all (classList envs all))
      splitVars (envsOf envs (g.map Prod.fst)) (classItems envs all g)) fun g => treeOK_splitFall1
      (sharedPositions envs all (classList envs all)) splitVars _ _
    omega

end

/-! #### `mergeAction` does not add literals -/

/-- Returns the number of uids and literals of the codes of the classes `bs`. -/
def classLits (bs : List (List EntityUID × Code)) : Nat :=
  (bs.map fun b => b.1.length + (SzA.codeLits b.2).length).sum

theorem codeLits_chainBuild : ∀ (bs : List (List EntityUID × Code)) (f : Code),
    (SzA.codeLits (chainBuild bs f)).length = classLits bs + (SzA.codeLits f).length
  | [], f => by simp [chainBuild, classLits]
  | b :: bs, f => by
    simp only [chainBuild, SzA.codeLits, classLits, List.map_cons, List.sum_cons,
      List.length_append, List.length_map]
    have := codeLits_chainBuild bs f
    simp only [classLits] at this
    omega

theorem classLits_flatMap (bs : List (List EntityUID × Code)) :
    (bs.flatMap (·.1)).length ≤ classLits bs := by
  induction bs with
  | nil => simp [classLits]
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, classLits, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

theorem classLits_filter_add (p : List EntityUID × Code → Bool)
    (bs : List (List EntityUID × Code)) :
    classLits (bs.filter p) + classLits (bs.filter fun b => !p b) = classLits bs :=
  sum_filter_add p _ bs

theorem classLits_filter_le (p : List EntityUID × Code → Bool)
    (bs : List (List EntityUID × Code)) : classLits (bs.filter p) ≤ classLits bs := by
  have := classLits_filter_add p bs
  omega

theorem classLits_mergeEq : ∀ (n : Nat) (bs : List (List EntityUID × Code)), bs.length ≤ n →
    classLits (mergeEq bs) ≤ classLits bs
  | _, [], _ => by simp [mergeEq, classLits]
  | 0, _ :: _, h => by simp at h
  | n + 1, (us, c) :: rest, hlen => by
    rw [mergeEq]
    have hl : (rest.filter fun b => !c.same b.2).length ≤ n := by
      have := List.length_filter_le (fun b => !c.same b.2) rest
      simp only [List.length_cons] at hlen; omega
    have ih := classLits_mergeEq n _ hl
    have h1 := classLits_flatMap (rest.filter fun b => c.same b.2)
    have h2 := classLits_filter_add (fun b => c.same b.2) rest
    simp only [classLits, List.map_cons, List.sum_cons, List.length_append] at ih h1 h2 ⊢
    omega

theorem codeLits_mergeChain_le (c : Code) :
    (SzA.codeLits (mergeChain c)).length ≤ (SzA.codeLits c).length := by
  unfold mergeChain
  split
  · rw [codeLits_chainBuild]
    have h1 := classLits_mergeEq _ ((chainOf c).1.filter fun b => !b.2.same (chainOf c).2) le_rfl
    have h2 := classLits_filter_le (fun b => !b.2.same (chainOf c).2) (chainOf c).1
    have h3 := codeLits_chainBuild (chainOf c).1 (chainOf c).2
    rw [SzD.chainBuild_chainOf] at h3
    omega
  · exact le_rfl

/-- For every code `c`, `mergeAction c` has at most as many literals as `c`. -/
theorem codeLits_mergeAction_le : ∀ c : Code,
    (SzA.codeLits (mergeAction c)).length ≤ (SzA.codeLits c).length
  | .seq a b => by
    have := codeLits_mergeAction_le a; have := codeLits_mergeAction_le b
    simp only [mergeAction, SzA.codeLits, List.length_append]; omega
  | .uidIn .action us t e => codeLits_mergeChain_le _
  | .uidIn .principal _ _ _ | .uidIn .resource _ _ _ | .uidIn .context _ _ _
  | .expr _ | .actionEq _ | .typeIs _ _ _ _ | .cond _ _
  | .handle _ _ | .guard _ _ | .lit _ | .pick _ | .setRes _ | .setErr _
  | .halt | .skip => by simp [mergeAction]

/-- **Literals of the decision program of items.** For all environments `envs` and items `its`,
    twice the number of literals of `DecisionPath.codeOfItems envs its` is at most
    `2 * envs.length` plus `IR.bound (DecisionPath.lowerItems envs its)`. -/
theorem codeOfItems_lits_le (envs : List TypeEnv) (its : List Item) :
    2 * (SzA.codeLits (DecisionPath.codeOfItems envs its)).length ≤
      2 * envs.length + bound (DecisionPath.lowerItems envs its) := by
  have h1 := codeLits_le_of_inCount (lowerItems_uidCount_in envs its)
  have h2 := codeLits_mergeAction_le (DecisionPath.lowerItems envs its)
  unfold DecisionPath.codeOfItems
  omega

/-! #### Codes with the literal bound -/

/-- The code `c` has at most `E + b / 2` literals: twice the length of `SzA.codeLits c` is at
    most `2 * E + b`. -/
def LitsU (c : Code) (b E : Nat) : Prop := 2 * (SzA.codeLits c).length ≤ 2 * E + b

section
variable {s : Schema} {ps : Policies} {ms : List Merged.MTypedExpr}

/-- The full code of the static policies satisfies `LitsU` with the bound `SzI.fullCodeW`. -/
theorem fullCode_L (mode : FullPath.Mode)
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) :
    LitsU (Steps.fullCode s.environments mode ps ms) (SzI.fullCodeW s.environments ps)
      s.environments.length := by
  have h1 := (fullCode_U mode hT).1
  have h2 := codeOf_lits_le s.environments mode
    (Steps.policiesAll Steps.fullPolicy s.environments ps ms)
  unfold LitsU
  unfold Steps.fullCode Steps.fullCode3 at h1 ⊢
  omega

/-- The decision code of the static policies satisfies `LitsU` with the bound `SzI.decCodeW`. -/
theorem decisionCode_LW
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) :
    LitsU (Steps.decisionCode s.environments ps ms) (SzI.decCodeW s.environments ps)
      s.environments.length := by
  have hE : ∀ env ∈ s.environments, env.acts.contains env.reqty.action = true :=
    fun _ h => TypingFF.environments_acts_contains h
  have hL := SzD.lowerItems_bound (envs := s.environments) (SzD.decItems_facts hT).1
  have hW := SzDW.decisionLower_boundW hE hT
  have h := codeOfItems_lits_le s.environments (SzD.decItems s.environments ps ms)
  rw [← SzD.decisionCode_eq] at h
  have hm : IR.bound (DecisionPath.lowerItems s.environments (SzD.decItems s.environments ps ms))
      ≤ SzI.decCodeW s.environments ps := le_min hL hW
  unfold LitsU
  omega

/-- The forbids code of the static policies satisfies `LitsU` with the bound
    `SzI.decCodeW s.environments (SzI.forbidsOf ps)`. -/
theorem forbidsCode_LW
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) :
    LitsU (DecisionPath.codeOf s.environments (forbidsAsPermits ps ms))
      (SzI.decCodeW s.environments (SzI.forbidsOf ps)) s.environments.length := by
  have hE : ∀ env ∈ s.environments, env.acts.contains env.reqty.action = true :=
    fun _ h => TypingFF.environments_acts_contains h
  have hL := SzD.lowerItems_bound (envs := s.environments) (SzI.forbidsItems_sum_le hT)
  have hW : IR.bound (DecisionPath.lowerItems s.environments
      (index 0 (forbidsAsPermits ps ms))) ≤ SzDW.decW s.environments (SzI.forbidsOf ps) := by
    unfold SzI.forbidsOf; exact SzDW.forbidsLower_boundW hE hT
  have h := codeOfItems_lits_le s.environments (index 0 (forbidsAsPermits ps ms))
  have hm : IR.bound (DecisionPath.lowerItems s.environments (index 0 (forbidsAsPermits ps ms)))
      ≤ SzI.decCodeW s.environments (SzI.forbidsOf ps) := le_min hL hW
  unfold LitsU DecisionPath.codeOf
  omega

/-- The full block of a template satisfies `LitsU` with the bound `SzI.tplFullCodeW`. -/
theorem tplFullCode_LW {id : PolicyID} {t : Template} {m : Merged.MTypedExpr}
    (mode : FullPath.Mode) (hm : mergedIn (trueified id t) (envsLive t s) = .ok m) :
    LitsU (FullPath.codeOf (envsLive t s) mode [Normalize.normMerged (trueified id t) m])
      (SzI.tplFullCodeW s t) s.environments.length := by
  have hE := envsLive_length_le t s
  have hB := (SzI.tplFullCode_BW (s := s) mode hm).1
  have h := codeOf_lits_le (envsLive t s) mode [Normalize.normMerged (trueified id t) m]
  unfold LitsU
  omega

/-- The decision block of a policy `p` over the live environments of a template `t`, under the
    hypotheses of `tplDecCode_UW`, satisfies `LitsU` with the bound `SzI.tplDecCodeW`. -/
theorem tplDecCode_LW {p : Policy} {t : Template} {m : Merged.MTypedExpr}
    (hm : mergedIn p (envsLive t s) = .ok m) (hsc : p.actionScope = t.actionScope)
    (hn : exprNodes p.toExpr ≤ SzI.tplNodes t) :
    LitsU (DecisionPath.codeOf (envsLive t s) [Normalize.normMerged p m])
      (SzI.tplDecCodeW s t) s.environments.length := by
  have hE := envsLive_length_le t s
  have h := codeOfItems_lits_le (envsLive t s) (index 0 [Normalize.normMerged p m])
  have hb := SzI.tplDecLower_le (s := s) hm hsc hn
  unfold LitsU DecisionPath.codeOf
  omega

end

/-! ### The program measure and the wire measure of a program -/

/-- Returns the bound on `progMeas` of a code from an instruction bound `b`, a depth bound `d`,
    an atom bound `a` and a number of environments `E`: `progBound` with the uid count
    `E + b / 2` and the atom measure `max a (E + b / 2)`. -/
def progIU (b d a E : Nat) : Nat := progBound b (E + b / 2) d (max a (E + b / 2))

/-- If the code `c` satisfies `CodeU c b d a E`, then `progMeas ets nres c ≤ progIU b d a E`. -/
theorem progMeas_le_of_U {c : Code} {b d a E : Nat} (h : CodeU c b d a E)
    (ets : EntitySchema) (nres : Nat) : progMeas ets nres c ≤ progIU b d a E :=
  le_trans (progMeas_le ets nres c) (progBound_mono h.1 (by have := h.2.1; omega) h.2.2.1 h.2.2.2.1)

end SzU

open SzU

/-! ### The wire measure of the programs of a compiled set -/

namespace SzU

end SzU

namespace SzU

end SzU

end CedarcProofs
