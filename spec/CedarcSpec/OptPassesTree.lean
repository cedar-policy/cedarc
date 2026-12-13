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
  CedarcSpec.OptPassesTree — optimization passes on dispatch trees whose shape the lowering reads.

  `Level2` (`OptPasses.lean`) keeps what a tree means (`holds`) and nothing about its shape.
  The proof that the lowering computes the meaning (`lowerTree_phase`, `Thm/Pass/Order.lean`)
  reads the shape: a tree of leaves, `uid` nodes on a variable other than `context`, and
  `seq` nodes (`Phased P`), whose items have `P`. `Level2P P` is the level with that shape as
  its invariant: a step of `Level2P P` takes a `Phased` tree to a `Phased` tree, so the
  lowering theorem applies to the tree it returns (`lowerTree_phase_step`).

  The trees the compiler builds that are phases are `indexTree`'s (`phased_indexTree`). A leaf
  of the decision program (`branchTree`) is two phases and a `halt`, which is not `Phased`
  itself (`branchTree_shape`): the steps of `Level2P` act on the phases, and `dropHalt`
  (`OptPasses.lean`) acts on the leaf, on `Level2`.

  `mapTree r` applies a local rule `r` to every node of a tree after its children, as
  `OptPasses.rewrite` does for code, by mutual structural recursion over the nested inductive
  `Tree` (the same recursion as `lowerTree`). It covers every node kind: `leaf`, `action`,
  `typeIs`, `uid`, `seq`, `halt`. `mapTree_sim` needs `r` to keep `holds`; `mapTree_phased`
  needs it to keep `Phased`.
-/
import CedarcSpec.OptPasses
import CedarcSpec.Thm.Pass.Order
import CedarcSpec.Thm.Pass.DecisionTree

namespace Cedarc.OptPasses
open Cedar.Spec Cedar.Validation Cedar.Thm Cedarc Cedarc.IR Cedarc.Pass

/-! ### The level -/

/-- Level 2 on trees of phases: the meaning is `holds`, and the invariant is the shape that
    the lowering reads. -/
def Level2P {α : Type} (P : α → Prop) : Level Unit (Tree α) where
  Inv _ t := Phased P t
  Sim _ t t' := ∀ (req : Request) (q : α → Prop), holds req q t' ↔ holds req q t
  refl _ _ := fun _ _ => Iff.rfl
  trans _ _ _ _ h₁ h₂ := fun req q => (h₂ req q).trans (h₁ req q)

/-! ### The builders give trees of the level -/

/-- The tree of a phase is `Phased`, for the items of the phase. -/
theorem indexTree_inv {α : Type} (pol : α → Policy) (envs : List TypeEnv) (P : α → Prop)
    (L : List α) (h : ∀ it ∈ L, P it) :
    (Level2P P).Inv () (indexTree pol envs pinVars L) :=
  phased_indexTree pol envs P pinVars pinVars_ok L h

/-! ### The local rewrite of a tree -/

mutual
/-- The tree with the local rule `r` applied to each node after its children. -/
def mapTree {α : Type} (r : Tree α → Tree α) : Tree α → Tree α
  | .leaf envs items => r (.leaf envs items)
  | .action cs => r (.action (mapClasses r cs))
  | .typeIs v cs => r (.typeIs v (mapCases r cs))
  | .uid v gs rest => r (.uid v (mapGroups r gs) (mapTree r rest))
  | .seq a b => r (.seq (mapTree r a) (mapTree r b))
  | .halt => r .halt

def mapClasses {α : Type} (r : Tree α → Tree α) :
    List (List EntityUID × Tree α) → List (List EntityUID × Tree α)
  | [] => []
  | (us, t) :: cs => (us, mapTree r t) :: mapClasses r cs

def mapCases {α : Type} (r : Tree α → Tree α) :
    List (EntityType × Tree α) → List (EntityType × Tree α)
  | [] => []
  | (ty, t) :: cs => (ty, mapTree r t) :: mapCases r cs

def mapGroups {α : Type} (r : Tree α → Tree α) :
    List (EntityUID × Tree α) → List (EntityUID × Tree α)
  | [] => []
  | (u, t) :: gs => (u, mapTree r t) :: mapGroups r gs
end

theorem mapClasses_isEmpty {α : Type} (r : Tree α → Tree α) (cs : List (List EntityUID × Tree α)) :
    (mapClasses r cs).isEmpty = cs.isEmpty := by
  cases cs <;> rfl

theorem mapCases_isEmpty {α : Type} (r : Tree α → Tree α) (cs : List (EntityType × Tree α)) :
    (mapCases r cs).isEmpty = cs.isEmpty := by
  cases cs <;> rfl

mutual
/-- A rule that keeps what a tree means keeps it on every node of the tree. -/
theorem mapTree_holds {α : Type} (r : Tree α → Tree α)
    (hr : ∀ t req (q : α → Prop), holds req q (r t) ↔ holds req q t) :
    ∀ (t : Tree α) (req : Request) (q : α → Prop), holds req q (mapTree r t) ↔ holds req q t
  | .leaf envs items, req, q => hr _ req q
  | .action cs, req, q => (hr _ req q).trans (mapClasses_holds r hr cs req q)
  | .typeIs v cs, req, q => by
    refine (hr _ req q).trans ?_
    simp only [holds]
    cases entityVar req v with
    | none => exact Iff.rfl
    | some u => exact mapCases_holds r hr cs req q u.ty
  | .uid v gs rest, req, q => by
    refine (hr _ req q).trans ?_
    simp only [holds]
    rw [mapTree_holds r hr rest req q]
    cases entityVar req v with
    | none => exact Iff.rfl
    | some u => exact or_congr_right (mapGroups_holds r hr gs req q u)
  | .seq a b, req, q => by
    refine (hr _ req q).trans ?_
    simp only [holds]
    rw [mapTree_holds r hr a req q, mapTree_holds r hr b req q]
  | .halt, req, q => hr _ req q

theorem mapClasses_holds {α : Type} (r : Tree α → Tree α)
    (hr : ∀ t req (q : α → Prop), holds req q (r t) ↔ holds req q t) :
    ∀ (cs : List (List EntityUID × Tree α)) (req : Request) (q : α → Prop),
      holdsClasses req q (mapClasses r cs) ↔ holdsClasses req q cs
  | [], _, _ => Iff.rfl
  | (us, t) :: cs, req, q => by
    simp only [mapClasses, holdsClasses, mapClasses_isEmpty]
    split
    · exact mapTree_holds r hr t req q
    · exact mapClasses_holds r hr cs req q

theorem mapCases_holds {α : Type} (r : Tree α → Tree α)
    (hr : ∀ t req (q : α → Prop), holds req q (r t) ↔ holds req q t) :
    ∀ (cs : List (EntityType × Tree α)) (req : Request) (q : α → Prop) (ty : EntityType),
      holdsCases req q ty (mapCases r cs) ↔ holdsCases req q ty cs
  | [], _, _, _ => Iff.rfl
  | (t, c) :: cs, req, q, ty => by
    simp only [mapCases, holdsCases, mapCases_isEmpty]
    split
    · exact mapTree_holds r hr c req q
    · exact mapCases_holds r hr cs req q ty

theorem mapGroups_holds {α : Type} (r : Tree α → Tree α)
    (hr : ∀ t req (q : α → Prop), holds req q (r t) ↔ holds req q t) :
    ∀ (gs : List (EntityUID × Tree α)) (req : Request) (q : α → Prop) (u : EntityUID),
      holdsGroups req q u (mapGroups r gs) ↔ holdsGroups req q u gs
  | [], _, _, _ => Iff.rfl
  | (k, c) :: gs, req, q, u => by
    simp only [mapGroups, holdsGroups]
    split
    · exact mapTree_holds r hr c req q
    · exact mapGroups_holds r hr gs req q u
end

mutual
/-- A rule that keeps `Phased P` keeps it on the whole tree. -/
theorem mapTree_phased {α : Type} (P : α → Prop) (r : Tree α → Tree α)
    (hr : ∀ t, Phased P t → Phased P (r t)) :
    ∀ (t : Tree α), Phased P t → Phased P (mapTree r t)
  | .leaf envs items, h => hr _ h
  | .action _, h => h.elim
  | .typeIs _ _, h => h.elim
  | .uid v gs rest, ⟨hv, h1, h2⟩ =>
    hr _ ⟨hv, mapTree_phased P r hr rest h1, mapGroups_phased P r hr gs h2⟩
  | .seq a b, ⟨h1, h2⟩ => hr _ ⟨mapTree_phased P r hr a h1, mapTree_phased P r hr b h2⟩
  | .halt, h => h.elim

theorem mapGroups_phased {α : Type} (P : α → Prop) (r : Tree α → Tree α)
    (hr : ∀ t, Phased P t → Phased P (r t)) :
    ∀ (gs : List (EntityUID × Tree α)), PhasedGroups P gs → PhasedGroups P (mapGroups r gs)
  | [], _ => trivial
  | (u, t) :: gs, ⟨h1, h2⟩ => ⟨mapTree_phased P r hr t h1, mapGroups_phased P r hr gs h2⟩
end

/-- A step of `Level2P P` from a local rule that keeps what a tree means, and keeps `Phased P`. -/
def treeStep {α : Type} (P : α → Prop) (r : Tree α → Tree α)
    (hsim : ∀ t req (q : α → Prop), holds req q (r t) ↔ holds req q t)
    (hph : ∀ t, Phased P t → Phased P (r t)) : Step (Level2P P) where
  run _ t := mapTree r t
  inv _ t h := mapTree_phased P r hph t h
  sim _ t _ := fun req q => mapTree_holds r hsim t req q

/-- A step of `Level2P P` returns a tree whose lowering the lowering theorem covers. -/
theorem lowerTree_phase_step {α : Type} {req : Request} {es : Entities} (blk : α → Code)
    (codeIn : List EntityUID → α → Code) (sat P : α → Prop) (allow : Bool)
    (hb : ∀ it, P it → ItemRuns blk sat allow req es it) (s : Step (Level2P P))
    (t : Tree α) (ht : Phased P t) (f : Frame) (h0 : 0 < f.res.size) :
    PhaseT allow (holds req sat t) f ((lowerTree codeIn blk (s.run () t)).exec req es false f) := by
  have := lowerTree_phase blk codeIn sat P allow hb (s.run () t) (s.inv () t ht) f h0
  rwa [(s.sim () t ht) req sat] at this

theorem dropEmptyLeaf_holds {α : Type} (t : Tree α) (req : Request) (q : α → Prop) :
    holds req q (dropEmptyLeaf t) ↔ holds req q t := by
  unfold dropEmptyLeaf
  split
  · simp [holds]
  · simp [holds]
  · exact Iff.rfl

theorem dropEmptyLeaf_phased {α : Type} (P : α → Prop) (t : Tree α) (h : Phased P t) :
    Phased P (dropEmptyLeaf t) := by
  unfold dropEmptyLeaf
  split
  · exact h.2
  · exact h.1
  · exact h

mutual
/-- `dropEmpty` (`Exec/Tree.lean`) is `mapTree dropEmptyLeaf`. -/
theorem mapTree_dropEmptyLeaf {α : Type} :
    ∀ t : Tree α, mapTree dropEmptyLeaf t = dropEmpty t
  | .leaf envs items => rfl
  | .action cs => by simp [mapTree, dropEmpty, dropEmptyLeaf, mapClasses_dropEmpty cs]
  | .typeIs v cs => by simp [mapTree, dropEmpty, dropEmptyLeaf, mapCases_dropEmpty cs]
  | .uid v gs rest => by
    simp [mapTree, dropEmpty, dropEmptyLeaf, mapGroups_dropEmpty gs, mapTree_dropEmptyLeaf rest]
  | .seq a b => by simp [mapTree, dropEmpty, mapTree_dropEmptyLeaf a, mapTree_dropEmptyLeaf b]
  | .halt => rfl

theorem mapClasses_dropEmpty {α : Type} :
    ∀ cs : List (List EntityUID × Tree α), mapClasses dropEmptyLeaf cs = dropEmptyClasses cs
  | [] => rfl
  | (us, t) :: cs => by
    simp [mapClasses, dropEmptyClasses, mapTree_dropEmptyLeaf t, mapClasses_dropEmpty cs]

theorem mapCases_dropEmpty {α : Type} :
    ∀ cs : List (EntityType × Tree α), mapCases dropEmptyLeaf cs = dropEmptyCases cs
  | [] => rfl
  | (t, c) :: cs => by
    simp [mapCases, dropEmptyCases, mapTree_dropEmptyLeaf c, mapCases_dropEmpty cs]

theorem mapGroups_dropEmpty {α : Type} :
    ∀ gs : List (EntityUID × Tree α), mapGroups dropEmptyLeaf gs = dropEmptyGroups gs
  | [] => rfl
  | (u, c) :: gs => by
    simp [mapGroups, dropEmptyGroups, mapTree_dropEmptyLeaf c, mapGroups_dropEmpty gs]
end

/-- Drop the empty leaves next to other trees, in every `seq` of the tree: the level 2 pass
    that the compiler runs on each phase (`phaseTree`, `Exec/Tree.lean`). Its `run` is `dropEmpty`. -/
def dropEmptyLeaves {α : Type} (P : α → Prop) : Step (Level2P P) where
  run _ t := dropEmpty t
  inv _ t h := by
    rw [← mapTree_dropEmptyLeaf]
    exact mapTree_phased P dropEmptyLeaf (fun t h => dropEmptyLeaf_phased P t h) t h
  sim _ t _ := fun req q => by
    rw [← mapTree_dropEmptyLeaf]
    exact mapTree_holds dropEmptyLeaf dropEmptyLeaf_holds t req q

/-- The fixed level 2 sequence on a phase: one step. `run` is what `phaseTree` applies. -/
def phaseSteps {α : Type} (P : α → Prop) : Step (Level2P P) :=
  Step.pipeline (Level2P P) [dropEmptyLeaves P]

theorem phaseSteps_run {α : Type} (P : α → Prop) (t : Tree α) :
    (phaseSteps P).run () t = dropEmpty t := rfl

/-- The phase of the compiler is `Phased` for the items of its list, through the step. -/
theorem phaseTree_inv {α : Type} (pol : α → Policy) (envs : List TypeEnv) (P : α → Prop)
    (L : List α) (h : ∀ it ∈ L, P it) :
    (Level2P P).Inv () (phaseTree pol envs pinVars L) :=
  (phaseSteps P).inv () _ (indexTree_inv pol envs P L h)

/-- A leaf of the decision program is the forbid phase, then the permit phase, then `halt`;
    both phases are `Phased` for the items of the leaf. -/
theorem branchTree_shape {α : Type} (pol : α → Policy) (allow stops : α → Bool)
    (envs : List TypeEnv) (L : List α) :
    ∃ a b, DecisionPath.branchTree pol allow stops envs L = .seq a (.seq b .halt) ∧
      (Level2P (· ∈ L)).Inv () a ∧ (Level2P (· ∈ L)).Inv () b :=
  ⟨_, _, rfl,
    phaseTree_inv pol envs _ _ fun it h => (List.mem_filter.1 (DecisionPath.mem_cut _ h)).1,
    phaseTree_inv pol envs _ _ fun it h => (List.mem_filter.1 (DecisionPath.mem_cut _ h)).1⟩

end Cedarc.OptPasses
