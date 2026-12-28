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
import CedarcProofs.Complete.Decision.Tree

/-!
# The `Split` instances of the decision path

`BranchSplit`, `RawSplit` and `FallSplit` satisfy `SplitOkB` with the predicate `DItemOk`
(compilable items), the condition on `base` that the blocks and the phases of the branch fit
(`branchBaseMeas`, `fallBaseMeas`; `True` for `RawSplit`), and the condition on `pays` that
`paysMeas` fits. We define `splitCallsMeas`, the largest measure of `base` and `pays` over the
calls of the Lean `splitTree`, and show that it bounds `SplitCallsOk` (`splitCallsOk_of_meas`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.DecisionPath

namespace CedarcProofs.Dec
open CedarcProofs

/-- The largest measure `mb` at a call of `base` and `mp` at a call of `pays` that
    `splitTree base refine pays vs envs L` makes. -/
def splitCallsMeas (base : List TypeEnv → List Pass.Item → Pass.Tree Pass.Item)
    (refine : List Bool → List TypeEnv → Pass.Item → Option Pass.Item)
    (pays : List Pass.Item → List LGrp → Bool)
    (mb : List TypeEnv → List Pass.Item → Nat) (mp : List Pass.Item → List LGrp → Nat) :
    List Var → List TypeEnv → List Pass.Item → Nat
  | [], envs, L => mb envs L
  | v :: vs, envs, L =>
    if (groupsOf v envs).length ≤ 1 then splitCallsMeas base refine pays mb mp vs envs L else
    let grp := (groupsOf v envs).map fun g => (g, L.map (refine (envs.map (varType v · == g.1)) g.2))
    max (mp L grp)
      (if pays L grp then
        lmax (grp.attach.map fun x => splitCallsMeas base refine pays mb mp vs x.1.1.2 (x.1.2.filterMap id))
       else splitCallsMeas base refine pays mb mp vs envs L)

theorem splitCallsOk_of_meas (base refine pays mb mp) (B : Nat) :
    ∀ vs envs L, splitCallsMeas base refine pays mb mp vs envs L ≤ B →
      SplitCallsOk base refine pays (fun e L => mb e L ≤ B) (fun L g => mp L g ≤ B) vs envs L
  | [], _, _, h => h
  | v :: vs, envs, L, h => by
    unfold splitCallsMeas at h
    unfold SplitCallsOk
    split
    · rename_i hg; simp only [hg, ↓reduceIte] at h
      exact splitCallsOk_of_meas base refine pays mb mp B vs envs L h
    · rename_i hg; simp only [hg, ↓reduceIte] at h
      simp only [Nat.max_le] at h
      refine ⟨h.1, ?_⟩
      split
      · rename_i hp; simp only [hp, ↓reduceIte] at h
        intro x hx
        apply splitCallsOk_of_meas base refine pays mb mp B vs
        exact lmax_le h.2 (List.mem_map.2 ⟨⟨x, hx⟩, List.mem_attach _ _, rfl⟩)
      · rename_i hp; simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
        exact splitCallsOk_of_meas base refine pays mb mp B vs envs L h.2

/-- The measure of `base` of `BranchSplit`: the blocks of the items, and the phases of the sorted
    items. -/
def branchBaseMeas (Masm : Array Cedarx.Lit → Nat → Code → Nat)
    (Mit : List TypeEnv → List Var → List Pass.Item → Nat) (envs : List TypeEnv)
    (L : List Pass.Item) : Nat :=
  max (blocksMeas Masm L) (phasesMeas Mit envs (sortByCost L))

/-- The measure of `base` of `FallSplit S`: `branchBaseMeas` at the items whose position is not
    in `S`. -/
def fallBaseMeas (Masm : Array Cedarx.Lit → Nat → Code → Nat)
    (Mit : List TypeEnv → List Var → List Pass.Item → Nat) (S : List Nat) (envs : List TypeEnv)
    (L : List Pass.Item) : Nat :=
  branchBaseMeas Masm Mit envs (L.filter fun it => !S.contains it.1)

theorem refine_ok_complete {keep : alloc.vec.Vec Bool}
    {genvs : alloc.vec.Vec cedarc_kernel.types.Env} {it : cedarc_kernel.tree.Item} :
    ∃ o, (do
      let o ← cedarc_kernel.decision_path.refine_item keep genvs it
      ok (core.result.Result.Ok o) : Aeneas.Std.Result
        (core.result.Result (Option cedarc_kernel.tree.Item) cedarc_kernel.err.CompileErr)) =
      ok (.Ok o) := by
  obtain ⟨o, ho, -⟩ := spec_ok_exists (restrict_item_spec keep it)
  exact ⟨o, by simp only [cedarc_kernel.decision_path.refine_item, ho, Std.bind_ok]⟩

theorem positions_contain_loop_spec (s : alloc.vec.Vec Usize) (n i : Usize) :
    cedarc_kernel.decision_path.positions_contain_loop s n i ⦃ _ => True ⦄ := by
  loop_tot s i cedarc_kernel.decision_path.positions_contain_loop.eq_1

attribute [step] positions_contain_loop_spec

theorem at_positions_loop_spec (b : Bool) (s : alloc.vec.Vec Usize)
    (l out : alloc.vec.Vec cedarc_kernel.tree.Item) (i : Usize) (ho : out.val.length ≤ i.val) :
    cedarc_kernel.decision_path.at_positions_loop b s l out i ⦃ _ => True ⦄ := by
  have := vec_len_le l
  loop_tot_out l i out cedarc_kernel.decision_path.at_positions_loop.eq_1

theorem at_positions_total (b : Bool) (s : alloc.vec.Vec Usize)
    (l : alloc.vec.Vec cedarc_kernel.tree.Item) :
    ∃ r, cedarc_kernel.decision_path.at_positions b s l = ok r := by
  obtain ⟨r, hr, -⟩ := spec_ok_exists (at_positions_loop_spec b s l (alloc.vec.Vec.new _) 0#usize
    (by simp))
  exact ⟨r, hr⟩

section
variable {Masm : Array Cedarx.Lit → Nat → Code → Nat} (hA : AsmComplete Masm)
  (hDB : DecisionBlockTotal)
  {Mit : List TypeEnv → List Var → List Pass.Item → Nat} (hIT : IndexTreeComplete Mit)
include hA hDB hIT

theorem branch_split_ok :
    SplitOkB cedarc_kernel.decision_path.BranchSplit.Insts.Cedarc_kernelTreeSplit () refineItem
      DItemOk (fun e L => branchBaseMeas Masm Mit e L ≤ Usize.max)
      (fun L g => paysMeas L g ≤ Usize.max) := by
  refine ⟨fun envs envs' l l' he hl hP hb => ?_, fun keep genvs genvs' it it' _ _ _ =>
    refine_ok_complete, fun l l' grp grp' hl hg _ hb => pays_complete hl hg hb,
    fun keep genvs' it' o' hP ho => refineItem_ok hP ho⟩
  simp only [branchBaseMeas, Nat.max_le] at hb
  obtain ⟨s, hs⟩ := sort_by_cost_complete hA hDB hl hP hb.1
  have es := sort_by_cost_rel hl hs
  obtain ⟨t, ht⟩ := branch_tree_complete hIT he es hb.2
  exact ⟨t, by
    show cedarc_kernel.decision_path.BranchSplit.Insts.Cedarc_kernelTreeSplit.base () envs l = _
    unfold cedarc_kernel.decision_path.BranchSplit.Insts.Cedarc_kernelTreeSplit.base
    rw [hs, Std.bind_ok]; exact ht⟩

theorem fall_split_ok (sp : cedarc_kernel.decision_path.FallSplit) {S : List Nat}
    (hs : RPos sp.s S) :
    SplitOkB cedarc_kernel.decision_path.FallSplit.Insts.Cedarc_kernelTreeSplit sp refineItem
      DItemOk (fun e L => fallBaseMeas Masm Mit S e L ≤ Usize.max)
      (fun L g => paysMeas L g ≤ Usize.max) := by
  refine ⟨fun envs envs' l l' he hl hP hb => ?_, fun keep genvs genvs' it it' _ _ _ =>
    refine_ok_complete, fun l l' grp grp' hl hg _ hb => pays_complete hl hg hb,
    fun keep genvs' it' o' hP ho => refineItem_ok hP ho⟩
  simp only [fallBaseMeas, branchBaseMeas, Nat.max_le] at hb
  obtain ⟨v, hv⟩ := at_positions_total false sp.s l
  have ev := at_positions_rel false hs hl hv
  simp only [beq_false] at ev
  obtain ⟨s, hs'⟩ := sort_by_cost_complete hA hDB ev
    (fun it hit => hP it (List.mem_filter.1 hit).1) hb.1
  have es := sort_by_cost_rel ev hs'
  obtain ⟨t, ht⟩ := branch_fall_complete hIT he es hb.2
  exact ⟨t, by
    show cedarc_kernel.decision_path.FallSplit.Insts.Cedarc_kernelTreeSplit.base sp envs l = _
    unfold cedarc_kernel.decision_path.FallSplit.Insts.Cedarc_kernelTreeSplit.base
    rw [hv, Std.bind_ok, hs', Std.bind_ok]; exact ht⟩

end

theorem raw_split_ok (Bb : List TypeEnv → List Pass.Item → Prop) :
    SplitOkB cedarc_kernel.decision_path.RawSplit.Insts.Cedarc_kernelTreeSplit () refineItem
      DItemOk Bb (fun L g => paysMeas L g ≤ Usize.max) := by
  refine ⟨fun envs envs' l l' he hl hP hb => ?_, fun keep genvs genvs' it it' _ _ _ =>
    refine_ok_complete, fun l l' grp grp' hl hg _ hb => pays_complete hl hg hb,
    fun keep genvs' it' o' hP ho => refineItem_ok hP ho⟩
  obtain ⟨v, hv, -⟩ := spec_ok_exists (clone_envs_spec envs)
  obtain ⟨v1, hv1, -⟩ := spec_ok_exists (clone_items_spec l)
  exact ⟨_, by
    show cedarc_kernel.decision_path.RawSplit.Insts.Cedarc_kernelTreeSplit.base () envs l = _
    unfold cedarc_kernel.decision_path.RawSplit.Insts.Cedarc_kernelTreeSplit.base
    rw [hv, Std.bind_ok, hv1, Std.bind_ok]⟩

end CedarcProofs.Dec
