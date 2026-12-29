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
import CedarcProofs.Size.Decision.Meas

/-!
# Uids of the decision codes and the measure of `mergeAction`

We bound `uidCount` of the decision codes and `mergeMeas` of the code of the dispatch tree.

* Every `uidIn` node of `DecisionPath.lowerItems envs all` has at most `max 1 envs.length`
  uids: a class of actions has at most the actions of `envs`, and a group of the index on the
  principal or the resource has one uid. Every `uidIn` node has `IR.bound` at least 2, so
  `uidCount` is at most `max 1 envs.length * IR.bound` (`lowerItems_uidCount_le`).
* `mergeAction` does not add uids (`uidCount_mergeAction_le`).
* `mergeMeas c` is at most `IR.bound c + uidCount c` (`mergeMeas_le_bound`): each class of a
  chain is a `uidIn` node.
* `IR.bound (DecisionPath.lowerItems envs all)` has the bound that the spec proves for
  `DecisionPath.codeOfItems envs all` (`lowerItems_bound`).
-/

open Cedar.Spec Cedar.Validation
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler Cedarc.Merged Cedarc.DecisionPath

namespace CedarcProofs.SzD
open CedarcProofs

/-! ### The instruction bound of `lowerItems` -/

/-- For all environments `envs`, policies `ps` and items `all` whose blocks total at most
    `dsize ps`, the code `DecisionPath.lowerItems envs all` has `IR.bound` at most
    `envs.length * (dsize ps + 11) + 1`.

    The proof is that of `DecisionPath.codeOfItems_bound` of the spec, without `mergeAction`. -/
theorem lowerItems_bound {envs : List TypeEnv} {ps : Policies} {all : List Item}
    (hsz : (all.map fun it => 5 * mnodes it.2.2 + 12).sum ≤ dsize ps) :
    bound (DecisionPath.lowerItems envs all) ≤ envs.length * (dsize ps + 11) + 1 := by
  unfold DecisionPath.lowerItems
  dsimp only [DecisionPath.decisionTree]
  split
  · rename_i hS
    obtain ⟨W, hW, -, hb⟩ := action_bound (envs := envs) (all := all) (dsize ps + 9)
      (fun g => DecisionPath.splitBranch IR.splitVars (IR.envsOf envs (g.map Prod.fst))
        (DecisionPath.classItems envs all g))
      (fun g hg => by
        have hL : ((DecisionPath.classItems envs all g).map fun it => 5 * mnodes it.2.2 + 12).sum ≤
            dsize ps := by
          rw [DecisionPath.classList_items envs all g hg, ← DecisionPath.filterMap_eq_map]
          exact Nat.le_trans (restrict_size _ all) hsz
        have := splitBranch_bound ps IR.splitVars (IR.envsOf envs (g.map Prod.fst)) _ hL
        simpa [IR.splitVars] using this)
    have h1 := Nat.mul_le_mul_right (dsize ps + 11) hW
    have h2 : dsize ps + 9 + 2 = dsize ps + 11 := by omega
    rw [h2] at hb
    omega
  · rename_i hS
    have hcs : DecisionPath.classList envs all ≠ [] := by
      intro hnil
      apply hS
      unfold DecisionPath.sharedPositions
      rw [hnil]
      simp
    generalize hSdef : DecisionPath.sharedPositions envs all (DecisionPath.classList envs all) = S at hS ⊢
    have hpart := sum_filter_add (fun it : Item => S.contains it.1) (fun it => 5 * mnodes it.2.2 + 12) all
    generalize hKK : ((all.filter fun it => !S.contains it.1).map fun it => 5 * mnodes it.2.2 + 12).sum = KK
      at hpart
    generalize hdH : ((all.filter fun it => S.contains it.1).map fun it => 5 * mnodes it.2.2 + 12).sum = dH
      at hpart
    obtain ⟨W, hW, hW1, hb⟩ := action_bound (envs := envs) (all := all) (KK + 8)
      (fun g => DecisionPath.splitFall S IR.splitVars (IR.envsOf envs (g.map Prod.fst))
        (DecisionPath.classItems envs all g))
      (fun g hg => by
        have hL : (((DecisionPath.classItems envs all g).filter fun it => !S.contains it.1).map
            fun it => 5 * mnodes it.2.2 + 12).sum ≤ KK := by
          rw [DecisionPath.classList_items envs all g hg, ← DecisionPath.filterMap_eq_map, ← hKK]
          exact restrict_filter_size S _ all
        have := splitFall_bound S IR.splitVars (IR.envsOf envs (g.map Prod.fst)) _ KK hL
        simpa [IR.splitVars] using this)
    have hH := branchTree_bound (fun it : Item => it.2.1) DecisionPath.allowOf DecisionPath.stops
      (fun _ => DecisionPath.block) DecisionPath.block (fun it => 5 * mnodes it.2.2 + 8) envs
      (all.filter fun it => S.contains it.1) (fun it _ => block_bound it)
    simp only [DecisionPath.branchTree, phaseTree_eq, lowerTree_seq, lowerTree_halt, bound] at hH
    have hH' : ((all.filter fun it => S.contains it.1).map fun it => (5 * mnodes it.2.2 + 8) + 4).sum
        = dH := hdH ▸ rfl
    unfold DecisionPath.factoredTree
    simp only [phaseTree_eq]
    simp only [lowerTree_seq, lowerTree_halt, bound]
    have hW1' := hW1 hcs
    have h1 : W * (dsize ps + 11) ≤ envs.length * (dsize ps + 11) := Nat.mul_le_mul_right _ hW
    have h2 : W * (KK + 8 + 2) + W * (dH + 1) ≤ W * (dsize ps + 11) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have h3 : dH + 1 ≤ W * (dH + 1) := Nat.le_mul_of_pos_left _ hW1'
    omega

/-! ### `uidCount` -/

/-- For every bound `K` and code `c` whose `uidIn` nodes have at most `K` uids each,
    `uidCount c` is at most `K * IR.bound c`. -/
theorem uidCount_le_of_codeOK {P : MTypedExpr → Prop} {T : EntityType → Prop} {K : Nat} :
    ∀ {c : Code}, CodeOK P (fun _ us => us.length ≤ K) T c → uidCount c ≤ K * bound c
  | .uidIn _ _ t e, h => by
    have h1 := uidCount_le_of_codeOK h.2.1
    have h2 := uidCount_le_of_codeOK h.2.2
    have := h.1
    simp only [uidCount, bound, Nat.mul_add]
    omega
  | .typeIs _ _ t e, h => by
    have h1 := uidCount_le_of_codeOK h.2.1
    have h2 := uidCount_le_of_codeOK h.2.2
    simp only [uidCount, bound, Nat.mul_add]
    omega
  | .cond t e, h | .handle t e, h => by
    have h1 := uidCount_le_of_codeOK h.1
    have h2 := uidCount_le_of_codeOK h.2
    simp only [uidCount, bound, Nat.mul_add]
    omega
  | .seq t e, h => by
    have h1 := uidCount_le_of_codeOK h.1
    have h2 := uidCount_le_of_codeOK h.2
    simp only [uidCount, bound, Nat.mul_add]
    omega
  | .guard _ t, h => by
    have h1 := uidCount_le_of_codeOK h.2
    simp only [uidCount, bound, Nat.mul_add]
    have := Nat.le_mul_of_pos_left K (show 0 < 1 by omega)
    omega
  | .expr _, _ | .actionEq _, _ | .lit _, _ | .pick _, _ | .setRes _, _ | .setErr _, _
  | .halt, _ | .skip, _ => by simp [uidCount]

theorem envActions_length_le (envs : List TypeEnv) : (envActions envs).length ≤ envs.length := by
  have h := List.subperm_of_subset (nodup_eraseDups (envs.map (·.reqty.action)))
    (fun u hu => (List.mem_eraseDups).1 hu)
  have := h.length_le
  simpa [envActions] using this

/-- Every class of `classList envs all` has at most `envs.length` actions. -/
theorem classList_length {envs : List TypeEnv} {all : List Item} {g : List (EntityUID × List Item)}
    (hg : g ∈ classList envs all) : g.length ≤ envs.length := by
  unfold classList at hg
  obtain ⟨G0, hG0, rfl⟩ := List.mem_map.1 hg
  have hG' := (largestLast_perm _ _).mem_iff.1 hG0
  have hperm := groupByKey_perm (fun p : EntityUID × List Item => classKey p.2) (perAction envs all)
  have h1 : G0.2.length ≤ ((groupByKey (fun p : EntityUID × List Item => classKey p.2)
      (perAction envs all)).map (·.2)).flatten.length := by
    rw [List.length_flatten]
    exact le_sum_of_mem' (List.mem_map.2 ⟨G0.2, List.mem_map_of_mem hG', rfl⟩)
  rw [hperm.length_eq] at h1
  have h2 : (perAction envs all).length = (envActions envs).length := by simp [perAction]
  have := envActions_length_le envs
  omega

/-- For every block `DecisionPath.block it`, `uidCount` is 0: a block has no `uidIn` node. -/
theorem block_uidCount (it : Item) : uidCount (DecisionPath.block it) = 0 := by
  have h := codeOK_block (P := fun _ => True) (U := fun _ us => us.length ≤ 0) (T := fun _ => True)
    (fun _ _ _ _ => ⟨trivial, trivial⟩) (it := it) trivial
  have := uidCount_le_of_codeOK h
  simpa using this

/-- For all environments `envs` and items `all`, `uidCount (DecisionPath.lowerItems envs all)`
    is at most `max 1 envs.length * IR.bound (DecisionPath.lowerItems envs all)`.

    The reason is that every `uidIn` node of `DecisionPath.lowerItems envs all` has at most
    `max 1 envs.length` uids, and `uidCount_le_of_codeOK` bounds `uidCount` of a code whose
    `uidIn` nodes have at most `K` uids each by `K * IR.bound` of the code. -/
theorem lowerItems_uidCount_le (envs : List TypeEnv) (all : List Item) :
    uidCount (lowerItems envs all) ≤ max 1 envs.length * bound (lowerItems envs all) := by
  have h := codeOK_lowerItems (Q := fun _ => True) (P := fun _ => True)
    (U := fun _ us => us.length ≤ max 1 envs.length) (T := fun _ => True) (envs := envs)
    (all := all) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => by simp)
    (fun g hg => by have := classList_length hg; simp only [List.length_map]; omega)
    (fun _ _ _ _ => trivial)
    (fun x _ => codeOK_block (fun _ _ _ _ => ⟨trivial, trivial⟩) trivial)
  exact uidCount_le_of_codeOK h

/-! ### `mergeAction` does not add uids -/

theorem chainBuild_chainOf : ∀ c : Code, chainBuild (chainOf c).1 (chainOf c).2 = c
  | .uidIn .action us t e => by
    simp only [chainOf, chainBuild]; rw [chainBuild_chainOf e]
  | .uidIn .principal _ _ _ | .uidIn .resource _ _ _ | .uidIn .context _ _ _
  | .expr _ | .actionEq _ | .typeIs _ _ _ _ | .cond _ _ | .seq _ _
  | .handle _ _ | .guard _ _ | .lit _ | .pick _ | .setRes _ | .setErr _
  | .halt | .skip => by simp [chainOf, chainBuild]

/-- The uids and the `uidCount` of the codes of the classes `bs`. -/
def classUids (bs : List (List EntityUID × Code)) : Nat :=
  (bs.map fun b => b.1.length + uidCount b.2).sum

theorem uidCount_chainBuild : ∀ (bs : List (List EntityUID × Code)) (f : Code),
    uidCount (chainBuild bs f) = classUids bs + uidCount f
  | [], f => by simp [chainBuild, classUids]
  | b :: bs, f => by
    simp only [chainBuild, uidCount, classUids, List.map_cons, List.sum_cons]
    have := uidCount_chainBuild bs f
    simp only [classUids] at this
    omega

theorem classUids_flatMap (bs : List (List EntityUID × Code)) :
    (bs.flatMap (·.1)).length ≤ classUids bs := by
  induction bs with
  | nil => simp [classUids]
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, classUids, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

theorem classUids_filter_add (p : List EntityUID × Code → Bool) (bs : List (List EntityUID × Code)) :
    classUids (bs.filter p) + classUids (bs.filter fun b => !p b) = classUids bs :=
  sum_filter_add p _ bs

theorem classUids_filter_le (p : List EntityUID × Code → Bool) (bs : List (List EntityUID × Code)) :
    classUids (bs.filter p) ≤ classUids bs := by
  have := classUids_filter_add p bs
  omega

theorem classUids_mergeEq : ∀ (n : Nat) (bs : List (List EntityUID × Code)), bs.length ≤ n →
    classUids (mergeEq bs) ≤ classUids bs
  | _, [], _ => by simp [mergeEq, classUids]
  | 0, _ :: _, h => by simp at h
  | n + 1, (us, c) :: rest, hlen => by
    rw [mergeEq]
    have hl : (rest.filter fun b => !c.same b.2).length ≤ n := by
      have := List.length_filter_le (fun b => !c.same b.2) rest
      simp only [List.length_cons] at hlen; omega
    have ih := classUids_mergeEq n _ hl
    have h1 := classUids_flatMap (rest.filter fun b => c.same b.2)
    have h2 := classUids_filter_add (fun b => c.same b.2) rest
    simp only [classUids, List.map_cons, List.sum_cons, List.length_append] at ih h1 h2 ⊢
    omega

theorem uidCount_mergeChain_le (c : Code) : uidCount (mergeChain c) ≤ uidCount c := by
  unfold mergeChain
  split
  · rw [uidCount_chainBuild]
    have h1 := classUids_mergeEq _ ((chainOf c).1.filter fun b => !b.2.same (chainOf c).2) le_rfl
    have h2 := classUids_filter_le (fun b => !b.2.same (chainOf c).2) (chainOf c).1
    have h3 := uidCount_chainBuild (chainOf c).1 (chainOf c).2
    rw [chainBuild_chainOf] at h3
    omega
  · exact le_rfl

/-- For every code `c`, `uidCount (mergeAction c)` is at most `uidCount c`. -/
theorem uidCount_mergeAction_le : ∀ c : Code, uidCount (mergeAction c) ≤ uidCount c
  | .seq a b => by
    have := uidCount_mergeAction_le a; have := uidCount_mergeAction_le b
    simp only [mergeAction, uidCount]; omega
  | .uidIn .action us t e => uidCount_mergeChain_le _
  | .uidIn .principal _ _ _ | .uidIn .resource _ _ _ | .uidIn .context _ _ _
  | .expr _ | .actionEq _ | .typeIs _ _ _ _ | .cond _ _
  | .handle _ _ | .guard _ _ | .lit _ | .pick _ | .setRes _ | .setErr _
  | .halt | .skip => by simp [mergeAction]

/-! ### `mergeMeas` -/

theorem chainOf_le : ∀ c : Code,
    2 * (chainOf c).1.length ≤ bound c ∧ Dec.chainUids (chainOf c).1 ≤ uidCount c
  | .uidIn .action us t e => by
    have ih := chainOf_le e
    simp only [chainOf, bound, uidCount, Dec.chainUids, List.length_cons, List.map_cons,
      List.sum_cons] at ih ⊢
    omega
  | .uidIn .principal _ _ _ | .uidIn .resource _ _ _ | .uidIn .context _ _ _
  | .expr _ | .actionEq _ | .typeIs _ _ _ _ | .cond _ _ | .seq _ _
  | .handle _ _ | .guard _ _ | .lit _ | .pick _ | .setRes _ | .setErr _
  | .halt | .skip => by simp [chainOf, Dec.chainUids]

/-- For every code `c`, `mergeMeas c` is at most `IR.bound c + uidCount c`. -/
theorem mergeMeas_le_bound : ∀ c : Code, Dec.mergeMeas c ≤ bound c + uidCount c
  | .seq a b => by
    have := mergeMeas_le_bound a; have := mergeMeas_le_bound b
    simp only [Dec.mergeMeas, bound, uidCount]; omega
  | .uidIn .action us t e => by
    have := chainOf_le (.uidIn .action us t e)
    simp only [Dec.mergeMeas]; omega
  | .uidIn .principal _ _ _ | .uidIn .resource _ _ _ | .uidIn .context _ _ _
  | .expr _ | .actionEq _ | .typeIs _ _ _ _ | .cond _ _
  | .handle _ _ | .guard _ _ | .lit _ | .pick _ | .setRes _ | .setErr _
  | .halt | .skip => by simp [Dec.mergeMeas]

/-- For all environments `envs`, policies `ps` and items `its` whose blocks total at most
    `dsize ps`, `mergeMeas (DecisionPath.lowerItems envs its)` is at most
    `(max 1 envs.length + 1) * (envs.length * (dsize ps + 11) + 1)`. -/
theorem mergeMeas_le {envs : List TypeEnv} {ps : Policies} {its : List Item}
    (hsz : (its.map fun it => 5 * mnodes it.2.2 + 12).sum ≤ dsize ps) :
    Dec.mergeMeas (lowerItems envs its) ≤
      (max 1 envs.length + 1) * (envs.length * (dsize ps + 11) + 1) := by
  have h1 := mergeMeas_le_bound (lowerItems envs its)
  have h2 := lowerItems_uidCount_le envs its
  have h3 := lowerItems_bound (envs := envs) hsz
  have h4 := Nat.mul_le_mul_left (max 1 envs.length) h3
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- For all environments `envs`, policies `ps` and items `its` whose blocks total at most
    `dsize ps`, `uidCount (DecisionPath.codeOfItems envs its)` and
    `uidCount (DecisionPath.lowerItems envs its)` are at most
    `max 1 envs.length * (envs.length * (dsize ps + 11) + 1)`. -/
theorem codeOfItems_uidCount_le {envs : List TypeEnv} {ps : Policies} {its : List Item}
    (hsz : (its.map fun it => 5 * mnodes it.2.2 + 12).sum ≤ dsize ps) :
    uidCount (lowerItems envs its) ≤ max 1 envs.length * (envs.length * (dsize ps + 11) + 1) ∧
      uidCount (codeOfItems envs its) ≤ max 1 envs.length * (envs.length * (dsize ps + 11) + 1) := by
  have h2 := lowerItems_uidCount_le envs its
  have h3 := Nat.mul_le_mul_left (max 1 envs.length) (lowerItems_bound (envs := envs) hsz)
  have h4 := uidCount_mergeAction_le (lowerItems envs its)
  exact ⟨by omega, by unfold codeOfItems; omega⟩

end CedarcProofs.SzD
