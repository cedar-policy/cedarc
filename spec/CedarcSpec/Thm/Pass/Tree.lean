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
  CedarcSpec.Thm.Pass.Tree — the lowering of the dispatch tree
  (`Exec/Tree.lean`) at each node is the combinator of `Exec/IR.lean`.

  `lowerTree_action`, `lowerTree_typeIs`, `lowerTree_uid`, `lowerTree_seq` and
  `lowerTree_leaf` say that the code of a node is `dispatchIn`, `typeChain`,
  `uidChain`, a sequence and `seqs` of the codes of its children. The lemmas on
  those combinators (`dispatchIn_exec`, `typeChain_exec`, `uidChain_pinned_exec`,
  their `_leaves` and `compiles_` forms) are then the lemmas of the nodes.

  `schedule_id`: the schedule of the full path (`Exec/Schedule.lean`) leaves the tree as it
  is, so the lemmas on the lowering of a tree are lemmas on its schedule. The
  permutation lemma (any order of the items of a leaf gives the same result slots) is
  `blocks_perm` in `Thm/Pass/Full.lean`; nothing uses it while the schedule is the
  identity.
-/
import CedarcSpec.Exec.Tree
import CedarcSpec.Exec.Schedule

namespace Cedarc.Pass
open Cedar.Spec Cedar.Validation
open Cedarc.IR

/-! ### Positions -/

theorem mem_index : ∀ {j : Nat} {ps : List (Policy × Merged.MTypedExpr)} {it : Item},
    it ∈ index j ps ↔ ∃ i, ps[i]? = some (it.2.1, it.2.2) ∧ it.1 = j + i
  | j, [], it => by simp [index]
  | j, (p, m) :: ps, it => by
    simp only [index, List.mem_cons]
    rw [mem_index]
    constructor
    · rintro (rfl | ⟨i, hi, he⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨i + 1, by simpa using hi, by omega⟩
    · rintro ⟨i, hi, he⟩
      cases i with
      | zero =>
        left
        obtain ⟨k, p', m'⟩ := it
        simp_all
      | succ i => right; exact ⟨i, by simpa using hi, by omega⟩

theorem index_cover {ps : List (Policy × Merged.MTypedExpr)} {k : Nat} (hk : k < ps.length) :
    ∃ it ∈ index 0 ps, it.1 = k :=
  ⟨(k, ps[k].1, ps[k].2), mem_index.2 ⟨k, by simp [hk], by simp⟩, rfl⟩

/-! ### Lowering -/

theorem lowerClasses_eq {α : Type} (codeIn : List EntityUID → α → Code) :
    ∀ cs : List (List EntityUID × Tree α), lowerClasses codeIn cs =
      cs.map fun g => (g.1, lowerTree codeIn (codeIn g.1) g.2)
  | [] => by simp [lowerClasses]
  | (us, t) :: cs => by simp [lowerClasses, lowerClasses_eq codeIn cs]

theorem lowerCases_eq {α : Type} (codeIn : List EntityUID → α → Code) (code : α → Code) :
    ∀ cs : List (EntityType × Tree α), lowerCases codeIn code cs =
      cs.map fun g => (g.1, lowerTree codeIn code g.2)
  | [] => by simp [lowerCases]
  | (t, c) :: cs => by simp [lowerCases, lowerCases_eq codeIn code cs]

theorem lowerGroups_eq {α : Type} (codeIn : List EntityUID → α → Code) (code : α → Code) :
    ∀ gs : List (EntityUID × Tree α), lowerGroups codeIn code gs =
      gs.map fun g => (g.1, lowerTree codeIn code g.2)
  | [] => by simp [lowerGroups]
  | (u, c) :: gs => by simp [lowerGroups, lowerGroups_eq codeIn code gs]

theorem lowerTree_leaf {α : Type} (codeIn : List EntityUID → α → Code) (code : α → Code)
    (envs : List TypeEnv) (items : List α) :
    lowerTree codeIn code (.leaf envs items) = seqs (items.map code) := by
  simp [lowerTree]

/-- The code of an `action` node: the branch of a class has the code of its class. -/
theorem lowerTree_action {α : Type} (codeIn : List EntityUID → α → Code) (code : α → Code)
    (cs : List (List EntityUID × Tree α)) :
    lowerTree codeIn code (.action cs) =
      dispatchIn (cs.map fun g => (g.1, lowerTree codeIn (codeIn g.1) g.2)) := by
  simp [lowerTree, lowerClasses_eq]

theorem lowerTree_typeIs {α : Type} (codeIn : List EntityUID → α → Code) (code : α → Code) (v : Var)
    (cs : List (EntityType × Tree α)) :
    lowerTree codeIn code (.typeIs v cs) =
      typeChain v (cs.map fun g => (g.1, lowerTree codeIn code g.2)) := by
  simp [lowerTree, lowerCases_eq]

theorem lowerTree_uid {α : Type} (codeIn : List EntityUID → α → Code) (code : α → Code) (v : Var)
    (gs : List (EntityUID × Tree α)) (rest : Tree α) :
    lowerTree codeIn code (.uid v gs rest) =
      .seq (lowerTree codeIn code rest) (uidChain v (gs.map fun g => (g.1, lowerTree codeIn code g.2))) := by
  simp [lowerTree, lowerGroups_eq]

theorem lowerTree_halt {α : Type} (codeIn : List EntityUID → α → Code) (code : α → Code) :
    lowerTree codeIn code (.halt : Tree α) = .halt := by
  simp [lowerTree]

theorem lowerTree_seq {α : Type} (codeIn : List EntityUID → α → Code) (code : α → Code) (a b : Tree α) :
    lowerTree codeIn code (.seq a b) = .seq (lowerTree codeIn code a) (lowerTree codeIn code b) := by
  simp [lowerTree]

mutual
theorem mapLeaves_id {α : Type} (f : List TypeEnv → List α → List α) (hf : ∀ e l, f e l = l) :
    ∀ t : Tree α, mapLeaves f t = t
  | .leaf envs items => by simp [mapLeaves, hf]
  | .action cs => by simp [mapLeaves, mapClasses_id f hf cs]
  | .typeIs v cs => by simp [mapLeaves, mapCases_id f hf cs]
  | .uid v gs rest => by simp [mapLeaves, mapGroups_id f hf gs, mapLeaves_id f hf rest]
  | .seq a b => by simp [mapLeaves, mapLeaves_id f hf a, mapLeaves_id f hf b]
  | .halt => by simp [mapLeaves]

theorem mapClasses_id {α : Type} (f : List TypeEnv → List α → List α) (hf : ∀ e l, f e l = l) :
    ∀ cs : List (List EntityUID × Tree α), mapClasses f cs = cs
  | [] => by simp [mapClasses]
  | (us, t) :: cs => by simp [mapClasses, mapLeaves_id f hf t, mapClasses_id f hf cs]

theorem mapCases_id {α : Type} (f : List TypeEnv → List α → List α) (hf : ∀ e l, f e l = l) :
    ∀ cs : List (EntityType × Tree α), mapCases f cs = cs
  | [] => by simp [mapCases]
  | (t, c) :: cs => by simp [mapCases, mapLeaves_id f hf c, mapCases_id f hf cs]

theorem mapGroups_id {α : Type} (f : List TypeEnv → List α → List α) (hf : ∀ e l, f e l = l) :
    ∀ gs : List (EntityUID × Tree α), mapGroups f gs = gs
  | [] => by simp [mapGroups]
  | (u, c) :: gs => by simp [mapGroups, mapLeaves_id f hf c, mapGroups_id f hf gs]
end

/-- The schedule of the full path is the identity. -/
theorem schedule_id (t : Tree Item) : schedule t = t :=
  mapLeaves_id scheduleLeaf (fun _ _ => rfl) t

/-- `dropEmptyLeaf` of a `seq` whose first child is an empty leaf is the second child. -/
theorem dropEmptyLeaf_left {α : Type} (envs : List TypeEnv) (b : Tree α) :
    dropEmptyLeaf (.seq (.leaf envs []) b) = b := by
  simp [dropEmptyLeaf]

/-- `dropEmptyLeaf` of a `seq` whose first child is not an empty leaf and whose second is,
    is the first child. -/
theorem dropEmptyLeaf_right {α : Type} (a : Tree α) (envs : List TypeEnv)
    (ha : ∀ e, a ≠ .leaf e []) : dropEmptyLeaf (.seq a (.leaf envs [])) = a := by
  cases a with
  | leaf e items => cases items with
    | nil => exact absurd rfl (ha e)
    | cons => simp [dropEmptyLeaf]
  | _ => simp [dropEmptyLeaf]

/-- `dropEmptyLeaf` of a `seq` of two trees that are not empty leaves is that `seq`. -/
theorem dropEmptyLeaf_keep {α : Type} (a b : Tree α) (ha : ∀ e, a ≠ .leaf e [])
    (hb : ∀ e, b ≠ .leaf e []) : dropEmptyLeaf (.seq a b) = .seq a b := by
  cases a with
  | leaf e items => cases items with
    | nil => exact absurd rfl (ha e)
    | cons x xs => cases b with
      | leaf e2 items2 => cases items2 with
        | nil => exact absurd rfl (hb e2)
        | cons => simp [dropEmptyLeaf]
      | _ => simp [dropEmptyLeaf]
  | _ => cases b with
    | leaf e2 items2 => cases items2 with
      | nil => exact absurd rfl (hb e2)
      | cons => simp [dropEmptyLeaf]
    | _ => simp [dropEmptyLeaf]

end Cedarc.Pass
