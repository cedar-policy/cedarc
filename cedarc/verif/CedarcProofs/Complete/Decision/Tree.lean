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
import CedarcProofs.Complete.Decision.Sort
import CedarcProofs.Schedule

/-!
# Completeness of the phases and the leaves of the decision path

`drop_empty` returns on every tree (`drop_empty_total`). `phase_tree envs vs l` succeeds when
`index_tree` does (`IndexTreeComplete`). The forbids and the permits of a branch
(`run_forbids`, `run_permits`) return on every list. `branch_tree` and `branch_fall` succeed when
the measure of `index_tree` fits at both of their phases (`branch_tree_complete`,
`branch_fall_complete`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.DecisionPath

namespace CedarcProofs.Dec
open CedarcProofs

theorem drop_empty_total_n : ∀ (n : Nat) (t : cedarc_kernel.tree.Tree), trsz t < n →
    ∃ r, cedarc_kernel.tree.drop_empty t = ok r
  | 0, _, h => by omega
  | n + 1, t, hn => by
    rw [cedarc_kernel.tree.drop_empty.eq_def]
    cases t with
    | Leaf envs items =>
      obtain ⟨v, hv, -⟩ := spec_ok_exists (clone_envs_spec envs)
      obtain ⟨v1, hv1, -⟩ := spec_ok_exists (clone_items_spec items)
      exact ⟨_, by simp only [hv, hv1, Std.bind_ok]; rfl⟩
    | Halt => exact ⟨_, rfl⟩
    | Seq a b =>
      simp only [trsz] at hn
      obtain ⟨ra, hra⟩ := drop_empty_total_n n a (by omega)
      obtain ⟨rb, hrb⟩ := drop_empty_total_n n b (by omega)
      have hie : ∀ t, ∃ b, cedarc_kernel.tree.is_empty_leaf t = ok b := by
        intro t; unfold cedarc_kernel.tree.is_empty_leaf; cases t <;> exact ⟨_, rfl⟩
      obtain ⟨b1, hb1⟩ := hie ra
      obtain ⟨b2, hb2⟩ := hie rb
      simp only [hra, hrb, hb1, hb2, Std.bind_ok]
      split
      · exact ⟨_, rfl⟩
      · split <;> exact ⟨_, rfl⟩
    | Action cs =>
      simp only [trsz] at hn
      obtain ⟨v, hv⟩ := map_push_loop_total cs
        (fun p => do
          let v1 ← cedarc_kernel.clone.clone_uids p.1
          let t1 ← cedarc_kernel.tree.drop_empty p.2
          ok (v1, t1))
        (fun j hj => by
          obtain ⟨t1, ht1⟩ := drop_empty_total_n n cs.val[j].2 (by have := cvsz_get cs j hj; omega)
          obtain ⟨u, hu, -⟩ := spec_ok_exists (clone_uids_spec cs.val[j].1)
          exact ⟨_, by simp only [hu, ht1, Std.bind_ok]; rfl⟩)
        (cedarc_kernel.tree.drop_empty_classes_loop cs)
        (fun out i => by
          rw [cedarc_kernel.tree.drop_empty_classes_loop.eq_1]
          split
          · congr 1; funext p; obtain ⟨_, _⟩ := p; simp
          · rfl) _ (new_len_le cs)
      exact ⟨_, by dsimp only; rw [cedarc_kernel.tree.drop_empty_classes.eq_1, hv, Std.bind_ok]⟩
    | TypeIs v cs =>
      simp only [trsz] at hn
      obtain ⟨w, hw⟩ := map_push_loop_total cs
        (fun p => do
          let n1 ← cedarc_kernel.clone.clone_name p.1
          let t1 ← cedarc_kernel.tree.drop_empty p.2
          ok (n1, t1))
        (fun j hj => by
          obtain ⟨t1, ht1⟩ := drop_empty_total_n n cs.val[j].2 (by have := nvsz_get cs j hj; omega)
          obtain ⟨u, hu, -⟩ := spec_ok_exists (clone_name_spec cs.val[j].1)
          exact ⟨_, by simp only [hu, ht1, Std.bind_ok]; rfl⟩)
        (cedarc_kernel.tree.drop_empty_cases_loop cs)
        (fun out i => by
          rw [cedarc_kernel.tree.drop_empty_cases_loop.eq_1]
          split
          · congr 1; funext p; obtain ⟨_, _⟩ := p; simp
          · rfl) _ (new_len_le cs)
      obtain ⟨rv, hrv, -⟩ := spec_ok_exists (clone_var_spec v)
      exact ⟨_, by dsimp only; rw [hrv, Std.bind_ok, cedarc_kernel.tree.drop_empty_cases.eq_1, hw, Std.bind_ok]⟩
    | Uid v gs rest =>
      simp only [trsz] at hn
      obtain ⟨w, hw⟩ := map_push_loop_total gs
        (fun p => do
          let u1 ← cedarc_kernel.clone.clone_uid p.1
          let t1 ← cedarc_kernel.tree.drop_empty p.2
          ok (u1, t1))
        (fun j hj => by
          obtain ⟨t1, ht1⟩ := drop_empty_total_n n gs.val[j].2 (by have := uvsz_get gs j hj; omega)
          obtain ⟨u, hu, -⟩ := spec_ok_exists (clone_uid_spec gs.val[j].1)
          exact ⟨_, by simp only [hu, ht1, Std.bind_ok]; rfl⟩)
        (cedarc_kernel.tree.drop_empty_groups_loop gs)
        (fun out i => by
          rw [cedarc_kernel.tree.drop_empty_groups_loop.eq_1]
          split
          · congr 1; funext p; obtain ⟨_, _⟩ := p; simp
          · rfl) _ (new_len_le gs)
      obtain ⟨rv, hrv, -⟩ := spec_ok_exists (clone_var_spec v)
      obtain ⟨t1, ht1⟩ := drop_empty_total_n n rest (by omega)
      exact ⟨_, by dsimp only; rw [hrv, Std.bind_ok, cedarc_kernel.tree.drop_empty_groups.eq_1, hw, Std.bind_ok, ht1, Std.bind_ok]⟩

theorem drop_empty_total (t : cedarc_kernel.tree.Tree) : ∃ r, cedarc_kernel.tree.drop_empty t = ok r :=
  drop_empty_total_n (trsz t + 1) t (by omega)

/-- `phase_tree envs vs l` succeeds when `index_tree envs vs 0 l` does. -/
theorem phase_tree_complete {Mit : List TypeEnv → List Var → List Pass.Item → Nat}
    (hIT : IndexTreeComplete Mit) {envs : alloc.vec.Vec cedarc_kernel.types.Env}
    {envs' : List TypeEnv} (he : List.Forall₂ REnv envs.val envs')
    (vs : alloc.vec.Vec cedarc_kernel.types.RequestVar)
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Pass.Item}
    (hl : List.Forall₂ RItem l.val l') (hb : Mit envs' (vs.val.map absVar) l' ≤ Usize.max) :
    ∃ t, cedarc_kernel.tree.phase_tree envs vs l = ok (.Ok t) := by
  obtain ⟨t, ht⟩ := hIT vs 0#usize he hl (by simpa using hb)
  obtain ⟨t1, ht1⟩ := drop_empty_total t
  unfold cedarc_kernel.tree.phase_tree
  rw [ht, Std.bind_ok]
  dsimp only
  rw [ht1, Std.bind_ok]; exact ⟨_, rfl⟩

/-! ### The phases of `DecisionPhase` -/

@[step] theorem dphase_allow_spec (it : cedarc_kernel.tree.Item) :
    cedarc_kernel.decision_path.DecisionPhase.Insts.Cedarc_kernelSchedulePhase.allow () it
      ⦃ _ => True ⦄ := by
  unfold cedarc_kernel.decision_path.DecisionPhase.Insts.Cedarc_kernelSchedulePhase.allow; tot2

@[step] theorem dphase_stops_spec (it : cedarc_kernel.tree.Item) :
    cedarc_kernel.decision_path.DecisionPhase.Insts.Cedarc_kernelSchedulePhase.stops () it
      ⦃ _ => True ⦄ := by
  unfold cedarc_kernel.decision_path.DecisionPhase.Insts.Cedarc_kernelSchedulePhase.stops; tot2

theorem with_effect_loop_spec (a : Bool) (l out : alloc.vec.Vec cedarc_kernel.tree.Item) (i : Usize)
    (ho : out.val.length ≤ i.val) :
    cedarc_kernel.schedule.with_effect_loop
      cedarc_kernel.decision_path.DecisionPhase.Insts.Cedarc_kernelSchedulePhase () a l out i
      ⦃ _ => True ⦄ := by
  have := vec_len_le l
  loop_tot_out l i out cedarc_kernel.schedule.with_effect_loop.eq_1

theorem cut_loop_spec (l out : alloc.vec.Vec cedarc_kernel.tree.Item) (i : Usize)
    (ho : out.val.length ≤ i.val) :
    cedarc_kernel.schedule.cut_loop
      cedarc_kernel.decision_path.DecisionPhase.Insts.Cedarc_kernelSchedulePhase () l out i
      ⦃ _ => True ⦄ := by
  have := vec_len_le l
  loop_tot_out l i out cedarc_kernel.schedule.cut_loop.eq_1

theorem run_forbids_total (l : alloc.vec.Vec cedarc_kernel.tree.Item) :
    ∃ r, cedarc_kernel.schedule.run_forbids
      cedarc_kernel.decision_path.DecisionPhase.Insts.Cedarc_kernelSchedulePhase () l = ok r := by
  unfold cedarc_kernel.schedule.run_forbids cedarc_kernel.schedule.with_effect cedarc_kernel.schedule.cut
  obtain ⟨v, hv, -⟩ := spec_ok_exists (with_effect_loop_spec false l (alloc.vec.Vec.new _) 0#usize (by simp))
  obtain ⟨w, hw, -⟩ := spec_ok_exists (cut_loop_spec v (alloc.vec.Vec.new _) 0#usize (by simp))
  exact ⟨w, by rw [hv, Std.bind_ok, hw]⟩

theorem run_permits_total (l : alloc.vec.Vec cedarc_kernel.tree.Item) :
    ∃ r, cedarc_kernel.schedule.run_permits
      cedarc_kernel.decision_path.DecisionPhase.Insts.Cedarc_kernelSchedulePhase () l = ok r := by
  unfold cedarc_kernel.schedule.run_permits cedarc_kernel.schedule.with_effect cedarc_kernel.schedule.cut
  obtain ⟨v, hv, -⟩ := spec_ok_exists (with_effect_loop_spec true l (alloc.vec.Vec.new _) 0#usize (by simp))
  obtain ⟨w, hw, -⟩ := spec_ok_exists (cut_loop_spec v (alloc.vec.Vec.new _) 0#usize (by simp))
  exact ⟨w, by rw [hv, Std.bind_ok, hw]⟩

/-- The measure of the two phases of a branch of the items `L` over `envs`: the measure of
    `index_tree` at the forbids and at the permits. -/
def phasesMeas (Mit : List TypeEnv → List Var → List Pass.Item → Nat) (envs : List TypeEnv)
    (L : List Pass.Item) : Nat :=
  max (Mit envs pinVars (runForbids allowOf stops L)) (Mit envs pinVars (runPermits allowOf stops L))

section
variable {Mit : List TypeEnv → List Var → List Pass.Item → Nat} (hIT : IndexTreeComplete Mit)
include hIT

/-- The phases of a branch succeed when `phasesMeas` fits. -/
theorem phases_complete {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Item} (hl : List.Forall₂ RItem l.val l') (hb : phasesMeas Mit envs' l' ≤ Usize.max) :
    ∃ pv f p, cedarc_kernel.irhelp.pin_vars = ok pv ∧
      (do let v1 ← cedarc_kernel.schedule.run_forbids
            cedarc_kernel.decision_path.DecisionPhase.Insts.Cedarc_kernelSchedulePhase () l
          cedarc_kernel.tree.phase_tree envs pv v1) = ok (.Ok f) ∧
      (do let v1 ← cedarc_kernel.schedule.run_permits
            cedarc_kernel.decision_path.DecisionPhase.Insts.Cedarc_kernelSchedulePhase () l
          cedarc_kernel.tree.phase_tree envs pv v1) = ok (.Ok p) := by
  simp only [phasesMeas, Nat.max_le] at hb
  obtain ⟨pv, hpv, -⟩ := spec_ok_exists pin_vars_spec
  have epv := pin_vars_rel hpv
  obtain ⟨v1, hv1⟩ := run_forbids_total l
  obtain ⟨v2, hv2⟩ := run_permits_total l
  have e1 := run_forbids_rel decision_phase_rel hl hv1
  have e2 := run_permits_rel decision_phase_rel hl hv2
  obtain ⟨f, hf⟩ := phase_tree_complete hIT he pv e1 (by rw [epv]; exact hb.1)
  obtain ⟨p, hp⟩ := phase_tree_complete hIT he pv e2 (by rw [epv]; exact hb.2)
  exact ⟨pv, f, p, hpv, by rw [hv1, Std.bind_ok, hf], by rw [hv2, Std.bind_ok, hp]⟩

theorem branch_tree_complete {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Item} (hl : List.Forall₂ RItem l.val l') (hb : phasesMeas Mit envs' l' ≤ Usize.max) :
    ∃ t, cedarc_kernel.decision_path.branch_tree envs l = ok (.Ok t) := by
  obtain ⟨pv, f, p, hpv, hf, hp⟩ := phases_complete hIT he hl hb
  obtain ⟨v1, hv1, hf1⟩ := bind_eq_ok hf
  obtain ⟨v2, hv2, hp1⟩ := bind_eq_ok hp
  unfold cedarc_kernel.decision_path.branch_tree
  simp only [hpv, hv1, hf1, hv2, hp1, Std.bind_ok]
  exact ⟨_, rfl⟩

theorem branch_fall_complete {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Item} (hl : List.Forall₂ RItem l.val l') (hb : phasesMeas Mit envs' l' ≤ Usize.max) :
    ∃ t, cedarc_kernel.decision_path.branch_fall envs l = ok (.Ok t) := by
  obtain ⟨pv, f, p, hpv, hf, hp⟩ := phases_complete hIT he hl hb
  obtain ⟨v1, hv1, hf1⟩ := bind_eq_ok hf
  obtain ⟨v2, hv2, hp1⟩ := bind_eq_ok hp
  unfold cedarc_kernel.decision_path.branch_fall
  simp only [hpv, hv1, hf1, hv2, hp1, Std.bind_ok]
  exact ⟨_, rfl⟩

end

end CedarcProofs.Dec
