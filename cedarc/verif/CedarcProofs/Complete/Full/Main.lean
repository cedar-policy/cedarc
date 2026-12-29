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
import CedarcProofs.Complete.Full.Path
import CedarcProofs.Complete.Full.Rewrite

/-!
# Completeness of the full path: the statements of `Complete/Defs.lean`

`full_path_code_of_complete` instantiates `FullCodeOfComplete` with `fullCodeOfMeas`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass

namespace CedarcProofs
open cedarc_kernel CF

/-- The bounds of `full_path::code_of` on `N` policies and `E` environments: `5 * N`
    (`skipped_cost`) and `3 * (E - 1)` (`test_cost`). -/
def fullCodeOfMeas (envs : List TypeEnv) (_mode : FullPath.Mode) (ps : List (Policy × Merged.MTypedExpr)) :
    Nat :=
  max (5 * ps.length) (3 * (envs.length - 1))

theorem fullCodeOfMeas_le {envs : List TypeEnv} {mode : FullPath.Mode}
    {ps : List (Policy × Merged.MTypedExpr)} (h : fullCodeOfMeas envs mode ps ≤ Usize.max) :
    5 * ps.length ≤ Usize.max ∧ envs.length ≤ Usize.max / 3 + 1 := by
  unfold fullCodeOfMeas at h
  refine ⟨by omega, by omega⟩

/-- `full_path::code_of envs mode ps` returns `Ok` on environments and policies related to Lean
    ones when `fullCodeOfMeas` of the Lean ones fits in a `usize`, given that
    `restrict::restrict`, `restrict::clone_mexpr` and `schedule::schedule` return. -/
theorem full_path_code_of_complete (hD : DecTotal) : FullCodeOfComplete fullCodeOfMeas := by
  intro envs envs' he mode ps ps' hp hfit
  obtain ⟨h2, h3⟩ := fullCodeOfMeas_le hfit
  obtain ⟨hrs, hcm, hsc⟩ := hD
  unfold full_path.code_of
  obtain ⟨c, hc, -⟩ := okP_exists (code_of_sa_ok ps'.length envs'.length h2 h3
    (fun k m => spec_of_exists (hrs k m)) (fun m => spec_of_exists (hcm m)) hsc he le_rfl
    (sharedActs_none envs') mode hp le_rfl)
  exact ⟨c, hc⟩

end CedarcProofs

namespace CedarcProofs
open cedarc_kernel CF

/-- The bounds of `normalize::norm_merged p m` on the Lean policy and typing: those of the costs,
    the occurrence counts and the vectors of conjuncts of the bodies (from the size of the
    expression of the policy), the width of the annotations of the typing, and the number of its
    `&&` nodes (`CF.normMergedBound`). -/
def normMergedMeas (p : Policy) (m : Merged.MTypedExpr) : Nat := normMergedBound p m

/-- `normalize::norm_merged p m` returns `Ok` on a policy and a typing related to Lean ones
    when `normMergedMeas` of the Lean ones fits in a `usize`. -/
theorem norm_merged_complete : NormMergedComplete normMergedMeas := by
  intro p p' hp m m' hm hfit
  obtain ⟨r, hr, -⟩ := okP_exists (norm_merged_ok hp hm hfit)
  exact ⟨r, hr⟩

/-- `normMergedMeas` of the policy and the typing. -/
def normStepMeas (a : Policy × Merged.MTypedExpr) : Nat := normMergedMeas a.1 a.2

/-- `steps::norm_step envs a` returns `Ok` on a policy with its typing related to a Lean pair
    when `normStepMeas` of the pair fits in a `usize`. -/
theorem norm_step_complete : NormStepComplete normStepMeas := by
  intro envs a a' ha hfit
  obtain ⟨p, m⟩ := a
  obtain ⟨p', m'⟩ := a'
  unfold steps.norm_step
  exact norm_merged_complete ha.1 ha.2 hfit

end CedarcProofs

namespace CedarcProofs
open cedarc_kernel CF

/-- The bounds of `steps::full_code envs sa mode ps ms` on the Lean environments, policies and
    typings: those of `full_path::code_of` on the policies after the level 0 steps
    (`fullCodeOfMeas`), and, for each policy with its typing, those of `dedup_conj` and
    `norm_merged` (`CF.policyMeas`). -/
def fullMeas (envs : List TypeEnv) (mode : FullPath.Mode) (ps : List Policy)
    (ms : List Merged.MTypedExpr) : Nat :=
  max (fullCodeOfMeas envs mode ((ps.zip ms).map (OptPasses.fullPolicySteps.run envs)))
    (((ps.zip ms).map (policyMeas envs)).foldr max 0)

/-- `steps::full_code envs sa mode ps ms` returns `Ok` on environments, shared actions, policies
    and typings related to Lean ones when `fullMeas` of the Lean ones fits in a `usize`, given
    that `restrict::restrict`, `restrict::clone_mexpr` and `schedule::schedule` return. -/
theorem full_code_complete (hD : DecTotal)
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv} (he : REnvs envs envs')
    {sa} (hsa : SharedActs sa envs') (mode : cedarc_kernel.full_path.Mode)
    {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms.val ms')
    (hfit : fullMeas envs' (absMode mode) ps' ms' ≤ Usize.max) :
    ∃ c, cedarc_kernel.steps.full_code envs sa mode ps ms = ok (.Ok c) := by
  unfold fullMeas at hfit
  have h1 : fullCodeOfMeas envs' (absMode mode) ((ps'.zip ms').map (OptPasses.fullPolicySteps.run envs'))
      ≤ Usize.max := by omega
  have h2 : ∀ j (hj1 : j < ps'.length) (hj2 : j < ms'.length),
      policyMeas envs' (ps'[j], ms'[j]) ≤ Usize.max := by
    intro j hj1 hj2
    have := foldr_max_ge ((ps'.zip ms').map (policyMeas envs')) j (by simp; omega)
    simp only [List.getElem_map, List.getElem_zip] at this
    omega
  obtain ⟨hN5, hE⟩ := fullCodeOfMeas_le h1
  obtain ⟨hrs, hcm, hsc⟩ := hD
  unfold steps.full_code
  obtain ⟨pm, hpm, -⟩ := okP_exists (show steps.full_policies envs ps ms ⦃ r => OkP (fun _ => True) r ⦄ by
    unfold steps.full_policies
    exact full_policies_loop_ok he hp hm h2 _ ms _ 0#usize rfl (RFrom.refl ms) (by simp))
  rw [hpm, Std.bind_ok]
  dsimp only
  have epm := full_policies_rel he hp hm hpm
  obtain ⟨c, hc, -⟩ := okP_exists (code_of_sa_ok _ envs'.length hN5 hE
    (fun k m => spec_of_exists (hrs k m)) (fun m => spec_of_exists (hcm m)) hsc he le_rfl hsa mode epm le_rfl)
  rw [hc, Std.bind_ok]
  exact ⟨c, rfl⟩

end CedarcProofs
