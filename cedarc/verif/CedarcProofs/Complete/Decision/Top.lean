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
import CedarcProofs.Complete.Decision.TreeTop

/-!
# Completeness of `decision_tree` and `lower_items`

We define the measure `decisionTreeMeas M envs all` of the Lean environments `envs` and items
`all`: the largest of the profiles of the items (`class_list`, `shared_in`), the number of leaves
of the raw branches (`class_leaves`), and the measures of the three splits of each class
(`splitMeas`). `index_tree` and `lower_tree` need no measure (`index_tree_complete_any`,
`lower_tree_complete_any`). For compilable items, `decision_tree` succeeds when the measure fits
(`decision_tree_complete`), and `lower_items` too (`lower_items_complete`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.DecisionPath

namespace CedarcProofs.Dec
open CedarcProofs

/-- The largest length of the profile of an item of `L`. -/
def profMeas (L : List Item) : Nat := lmax (L.map fun it => (profile it.2.2).length)

theorem profMeas_le {L : List Item} {B : Nat} (h : profMeas L ≤ B) : ∀ it ∈ L,
    (profile it.2.2).length ≤ B := fun _ hit =>
  lmax_le h (List.mem_map_of_mem (f := fun it : Item => (profile it.2.2).length) hit)

/-- The measure of `decision_tree envs all` (and of `lower_items`), on the Lean arguments. -/
def decisionTreeMeas (M : IRMeas) (envs : List TypeEnv) (all : List Item) : Nat :=
  let cs := classList envs all
  let S := sharedPositions envs all cs
  let ge := fun g : List (EntityUID × List Item) => envsOf envs (g.map Prod.fst)
  let ci := fun g => classItems envs all g
  let leaves := cs.flatMap fun g => leafItems (rawOf envs all g)
  lmax [classListMeas envs all, leaves.length, lmax (leaves.map profMeas), profMeas all,
    lmax (cs.map fun g => splitMeas rawBase (fun _ _ => 0) (ge g) (ci g)),
    lmax (cs.map fun g => splitMeas branchBase (branchBaseMeas M.asm zeroIT) (ge g) (ci g)),
    lmax (cs.map fun g => splitMeas (fallBase S) (fallBaseMeas M.asm zeroIT S) (ge g) (ci g))]

theorem lmax_cons_le {x : Nat} {l : List Nat} {B : Nat} (h : lmax (x :: l) ≤ B) :
    x ≤ B ∧ lmax l ≤ B := by
  simp only [lmax, List.foldr_cons] at h ⊢; omega

theorem lmax_map_le {α : Type} {f : α → Nat} {l : List α} {B : Nat} (h : lmax (l.map f) ≤ B) :
    ∀ x ∈ l, f x ≤ B := fun _ hx => lmax_le h (List.mem_map_of_mem hx)

section
variable (M : IRMeas) (hA : AsmComplete M.asm)
  (hDB : DecisionBlockTotal) (hC : ClassHelpers)
include hA hDB hC

theorem decision_tree_complete {envs : alloc.vec.Vec cedarc_kernel.types.Env}
    {envs' : List TypeEnv} (he : List.Forall₂ REnv envs.val envs')
    {all : alloc.vec.Vec cedarc_kernel.tree.Item} {all' : List Item}
    (hl : List.Forall₂ RItem all.val all') (hP : ∀ it ∈ all', DItemOk it)
    (hb : decisionTreeMeas M envs' all' ≤ Usize.max) :
    ∃ t, cedarc_kernel.decision_path.decision_tree envs all = ok (.Ok t) := by
  simp only [decisionTreeMeas] at hb
  obtain ⟨b1, hb⟩ := lmax_cons_le hb
  obtain ⟨b2, hb⟩ := lmax_cons_le hb
  obtain ⟨b3, hb⟩ := lmax_cons_le hb
  obtain ⟨b4, hb⟩ := lmax_cons_le hb
  obtain ⟨b5, hb⟩ := lmax_cons_le hb
  obtain ⟨b6, hb⟩ := lmax_cons_le hb
  obtain ⟨b7, -⟩ := lmax_cons_le hb
  unfold cedarc_kernel.decision_path.decision_tree
  obtain ⟨cs, hcs⟩ := class_list_complete hC he hl b1
  have ec := class_list_rel he hl hcs
  have hn := ec.length_eq
  have hPc : ∀ g ∈ classList envs' all', ∀ it ∈ classItems envs' all' g, DItemOk it :=
    fun g hg => classItems_ok hP hg
  rw [hcs, Std.bind_ok]
  -- shared positions
  have hsp : ∃ s, cedarc_kernel.decision_path.shared_positions envs all cs = ok (.Ok s) := by
    unfold cedarc_kernel.decision_path.shared_positions
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · obtain ⟨leaves, hlv⟩ := class_leaves_complete he hl ec hPc (lmax_map_le b5) b2
      have eL := class_leaves_loop_rel he hl ec _ _ [] 0#usize leaves rfl
        (by simp [RLeaves, alloc.vec.Vec.new]) hlv
      simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append] at eL
      obtain ⟨v, hv⟩ := shared_in_complete eL
        (fun l hl' => profMeas_le (lmax_map_le b3 l hl')) hl (profMeas_le b4)
      rw [hlv, Std.bind_ok]
      dsimp only
      rw [hv, Std.bind_ok]; exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hsp
  have es := shared_positions_rel he hl ec hs
  rw [hs, Std.bind_ok]
  dsimp only
  split
  · obtain ⟨ts, hts⟩ := branch_classes_complete M hA hDB he hl ec hPc (lmax_map_le b6)
    rw [hts, Std.bind_ok]; exact ⟨_, rfl⟩
  · -- factored tree
    unfold cedarc_kernel.decision_path.factored_tree
    obtain ⟨h, hh⟩ := at_positions_total true s all
    have eH := at_positions_rel true es hl hh
    simp only [beq_true] at eH
    obtain ⟨v, hv, -⟩ := spec_ok_exists (clone_positions_spec s)
    rw [clone_positions_ok _ hv] at hv
    obtain ⟨pv, f, p, hpv, hf, hp⟩ := phases_complete (index_tree_complete_any zeroIT) he eH (by simp [phasesMeas, zeroIT])
    obtain ⟨v2, hv2, hf1⟩ := bind_eq_ok hf
    obtain ⟨v3, hv3, hp1⟩ := bind_eq_ok hp
    obtain ⟨ts, hts⟩ := fall_classes_complete M hA hDB he hl { s := s } es ec hPc
      (lmax_map_le b7)
    rw [hh, Std.bind_ok, hv, Std.bind_ok, hpv, Std.bind_ok, hv2, Std.bind_ok, hf1, Std.bind_ok]
    dsimp only
    rw [hts, Std.bind_ok]
    dsimp only
    rw [hv3, Std.bind_ok, hp1, Std.bind_ok]
    exact ⟨_, rfl⟩

theorem lower_items_complete {envs : alloc.vec.Vec cedarc_kernel.types.Env}
    {envs' : List TypeEnv} (he : List.Forall₂ REnv envs.val envs')
    {all : alloc.vec.Vec cedarc_kernel.tree.Item} {all' : List Item}
    (hl : List.Forall₂ RItem all.val all') (hP : ∀ it ∈ all', DItemOk it)
    (hb : decisionTreeMeas M envs' all' ≤ Usize.max) :
    ∃ c, cedarc_kernel.decision_path.lower_items envs all = ok (.Ok c) := by
  obtain ⟨t, ht⟩ := decision_tree_complete M hA hDB hC he hl hP hb
  have et := decision_tree_rel he hl ht
  unfold cedarc_kernel.decision_path.lower_items
  rw [ht, Std.bind_ok]
  dsimp only
  have hLO : LowerOk cedarc_kernel.decision_path.DecisionLower.Insts.Cedarc_kernelTreeLower ()
      (fun _ => True) := by
    refine ⟨fun us it it' _ _ => ?_, fun it it' _ _ => ?_⟩
    · obtain ⟨c, hc⟩ := hDB it
      exact ⟨c, by
        show cedarc_kernel.decision_path.DecisionLower.Insts.Cedarc_kernelTreeLower.code_in () us it = _
        unfold cedarc_kernel.decision_path.DecisionLower.Insts.Cedarc_kernelTreeLower.code_in
        rw [hc, Std.bind_ok]⟩
    · obtain ⟨c, hc⟩ := hDB it
      exact ⟨c, by
        show cedarc_kernel.decision_path.DecisionLower.Insts.Cedarc_kernelTreeLower.code () it = _
        unfold cedarc_kernel.decision_path.DecisionLower.Insts.Cedarc_kernelTreeLower.code
        rw [hc, Std.bind_ok]⟩
  exact lower_tree_complete_any (fun _ => 0) _ () (fun _ => True) hLO none et (fun _ _ => trivial)
    (Nat.zero_le _)

end

end CedarcProofs.Dec
