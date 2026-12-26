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

import CedarcProofs.Rewrite
import CedarcProofs.FullPath
import CedarcProofs.DecisionPath
import CedarcProofs.Authorizer

/-!
# The fixed sequences of steps

Refinement of `kernel/src/steps.rs` against the lists of `Step`s of `CedarcSpec/OptPasses.lean`
(`fullPolicySteps`, `decisionPolicySteps`, `decisionItemSteps`).

`Refines RC R g f` says that the Rust function `f` refines the function `g` of a level: on a context
and a value related to the Lean ones, if `f` returns `ok (Ok y)`, then `y` is related to `g` of the
Lean ones. The `run` of a `Step` is such a `g`. `Refines.seq` chains two of them, and `seq f g` is
what a Rust function that calls `f` and then `g` on the result unfolds to, so the driver of a
sequence is proved by `Refines.seq` applied to the theorems of its steps. The order of the calls
in the Rust function and the order of the `Step` list must be the same for the statement to
typecheck. The loops that run a level 0 sequence on every policy (`full_policies`,
`decision_policies`) and the two drivers (`full_code`, `decision_code`) are proved against the
same lists.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace CedarcProofs

open Cedarc

/-! ### Composition -/

/-- The Rust function `f` of the context `Cr` and the value `Xr` refines the Lean function `g`:
    `RC` relates contexts and `R` values. -/
def Refines {Cr C Xr X : Type} (RC : Cr → C → Prop) (R : Xr → X → Prop) (g : C → X → X)
    (f : Cr → Xr → Std.Result (core.result.Result Xr cedarc_kernel.err.CompileErr)) : Prop :=
  ∀ cr c xr x yr, RC cr c → R xr x → f cr xr = ok (.Ok yr) → R yr (g c x)

/-- `h` is `f` followed by `g`: if `h` returns `Ok y`, then `f` returned `Ok b` and `g` returned
    `Ok y` on `b`. A Rust function that calls `f`, and `g` on its result, has this property
    (the proofs of `full_policy_seq` and `decision_policy_seq`). -/
def IsSeq {Cr Xr : Type}
    (f g h : Cr → Xr → Std.Result (core.result.Result Xr cedarc_kernel.err.CompileErr)) : Prop :=
  ∀ cr xr yr, h cr xr = ok (.Ok yr) → ∃ b, f cr xr = ok (.Ok b) ∧ g cr b = ok (.Ok yr)

/-- A refinement of `s` and one of `t` give one of `t` after `s`, for the function `h` that calls
    `f` and then `g`. -/
theorem Refines.seq {Cr C Xr X : Type} {RC : Cr → C → Prop} {R : Xr → X → Prop}
    {s t : C → X → X} {f g h : Cr → Xr → Std.Result (core.result.Result Xr cedarc_kernel.err.CompileErr)}
    (hf : Refines RC R s f) (hg : Refines RC R t g) (hh : IsSeq f g h) :
    Refines RC R (fun c x => t c (s c x)) h := by
  intro cr c xr x yr hc hx h1
  obtain ⟨b, hb, hb'⟩ := hh cr xr yr h1
  exact hg cr c b _ yr hc (hf cr c xr x b hc hx hb) hb'

/-- The refinement of one step stated against the step: `Step.run`. -/
abbrev RefinesStep {ctx α : Type} {L : OptPasses.Level ctx α} {Cr Xr : Type} (RC : Cr → ctx → Prop)
    (R : Xr → α → Prop) (S : OptPasses.Step L)
    (f : Cr → Xr → Std.Result (core.result.Result Xr cedarc_kernel.err.CompileErr)) : Prop :=
  Refines RC R S.run f

/-- The environments of a Rust call and the Lean list they stand for. -/
def REnvs (e : alloc.vec.Vec cedarc_kernel.types.Env) (e' : List TypeEnv) : Prop :=
  List.Forall₂ REnv e.val e'

/-- Items of a Rust vector and Lean items. -/
def RItems (v : alloc.vec.Vec cedarc_kernel.tree.Item) (l : List Pass.Item) : Prop :=
  List.Forall₂ RItem v.val l

/-! ### The steps -/

theorem dedup_conj_refines (o : OptPasses.Obs) :
    RefinesStep REnvs RPM (OptPasses.dedupConj o) cedarc_kernel.rewrite.dedup_conj :=
  fun _ _ _ _ _ he hx h => dedup_conj_rel o he hx h

theorem norm_step_refines (o : OptPasses.Obs) :
    RefinesStep REnvs RPM (OptPasses.normStep o) cedarc_kernel.steps.norm_step :=
  fun _ _ _ _ _ _ hx h => norm_step_rel hx o h

theorem drop_dominated_refines :
    RefinesStep REnvs RItems OptPasses.dropDominated
      cedarc_kernel.steps.drop_dominated := by
  intro _ _ _ _ _ _ hx h
  exact drop_dominated_rel hx h

/-- Level 3: `merge_action` refines the `Step` `mergeActionStep`. The level has no context
    (`Level3 : Level Unit Code`), so the relation on contexts is `True`. -/
theorem merge_action_step_refines :
    RefinesStep (fun _ _ => True) RCode OptPasses.mergeActionStep cedarc_kernel.steps.merge_action_step := by
  intro _ _ c c' r _ hx h
  unfold cedarc_kernel.steps.merge_action_step at h
  obtain ⟨m, hm, h1⟩ := bind_eq_ok h
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
  exact merge_action_rel c _ m hx hm

/-- Level 4: `drop_nop_jumps` refines the `Step` `dropNopJumpsStep` (`OptPassesBytecode.lean`).
    The level has no context (`Level4 : Level Unit CompiledProg`); the Rust step takes the entity
    schema in its place, so the relation on contexts is `True`. -/
theorem drop_nop_jumps_step_refines :
    RefinesStep (fun _ _ => True) RCompiledProg OptPasses.dropNopJumpsStep
      cedarc_kernel.steps.drop_nop_jumps_step := by
  intro _ _ c c' r _ hx h
  unfold cedarc_kernel.steps.drop_nop_jumps_step at h
  obtain ⟨m, hm, h1⟩ := bind_eq_ok h
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
  exact drop_nop_jumps_rel hx hm

/-! ### The sequences -/

theorem full_policy_seq : IsSeq cedarc_kernel.rewrite.dedup_conj cedarc_kernel.steps.norm_step
    cedarc_kernel.steps.full_policy := by
  intro cr xr yr h
  unfold cedarc_kernel.steps.full_policy at h
  obtain ⟨r, hr, h1⟩ := bind_eq_ok h
  cases r with
  | Ok b => exact ⟨b, hr, h1⟩
  | Err _ => simp at h1

theorem decision_policy_seq : IsSeq cedarc_kernel.rewrite.dedup_conj cedarc_kernel.steps.norm_step
    cedarc_kernel.steps.decision_policy := by
  intro cr xr yr h
  unfold cedarc_kernel.steps.decision_policy at h
  obtain ⟨r, hr, h1⟩ := bind_eq_ok h
  cases r with
  | Ok b => exact ⟨b, hr, h1⟩
  | Err _ => simp at h1

/-- `full_policy` refines the sequence `fullPolicySteps`. -/
theorem full_policy_rel :
    RefinesStep REnvs RPM OptPasses.fullPolicySteps cedarc_kernel.steps.full_policy :=
  Refines.seq (s := (OptPasses.dedupConj .status).run) (t := (OptPasses.normStep .status).run)
    (dedup_conj_refines .status) (norm_step_refines .status) full_policy_seq

/-- `decision_policy` refines the sequence `decisionPolicySteps`. -/
theorem decision_policy_rel :
    RefinesStep REnvs RPM OptPasses.decisionPolicySteps cedarc_kernel.steps.decision_policy :=
  Refines.seq (s := (OptPasses.dedupConj .decision).run) (t := (OptPasses.normStep .decision).run)
    (dedup_conj_refines .decision) (norm_step_refines .decision) decision_policy_seq

/-- `decision_code3` refines the level 3 sequence `decisionCodeSteps` (`[mergeActionStep]`). -/
theorem decision_code3_rel :
    RefinesStep (fun _ _ => True) RCode OptPasses.decisionCodeSteps cedarc_kernel.steps.decision_code3 :=
  fun cr c xr x yr hc hx h => merge_action_step_refines cr c xr x yr hc hx (by
    unfold cedarc_kernel.steps.decision_code3 at h; exact h)

/-- `full_code3` refines the empty level 3 sequence `fullCodeSteps`. -/
theorem full_code3_rel :
    RefinesStep (fun _ _ => True) RCode OptPasses.fullCodeSteps cedarc_kernel.steps.full_code3 := by
  intro _ _ c c' r _ hx h
  unfold cedarc_kernel.steps.full_code3 at h
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
  exact hx

/-- `prog_code` refines the level 4 sequence `progSteps` (`[dropNopJumpsStep]`). -/
theorem prog_code_rel :
    RefinesStep (fun _ _ => True) RCompiledProg OptPasses.progSteps cedarc_kernel.steps.prog_code :=
  fun cr c xr x yr hc hx h => drop_nop_jumps_step_refines cr c xr x yr hc hx (by
    unfold cedarc_kernel.steps.prog_code at h; exact h)

/-- `decision_items` refines the sequence `decisionItemSteps`. -/
theorem decision_items_rel :
    RefinesStep REnvs RItems OptPasses.decisionItemSteps cedarc_kernel.steps.decision_items :=
  fun cr c xr x yr hc hx h => drop_dominated_refines cr c xr x yr hc hx (by
    unfold cedarc_kernel.steps.decision_items at h; exact h)

/-! ### The loops over the policies -/

/-- `full_policies` refines the sequence `fullPolicySteps` on each policy. -/
theorem full_policies_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : REnvs envs envs') {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms.val ms') {v}
    (h : cedarc_kernel.steps.full_policies envs ps ms = ok (.Ok v)) :
    List.Forall₂ RPM v.val ((ps'.zip ms').map (OptPasses.fullPolicySteps.run envs')) := by
  have lp := hp.length_eq
  have lm := hm.length_eq
  let f : Policy × Merged.MTypedExpr → Policy × Merged.MTypedExpr := OptPasses.fullPolicySteps.run envs'
  have key : ∀ (k : Nat) (msi : alloc.vec.Vec cedarc_kernel.types.MTypedExpr)
      (out : alloc.vec.Vec (cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr))
      (i : Usize) {r}, min ps.val.length ms.val.length - i.val = k → RFrom i.val msi ms →
      cedarc_kernel.steps.full_policies_loop envs ps msi out i = ok (.Ok r) →
      ∃ ys, r.val = out.val ++ ys ∧ List.Forall₂ RPM ys (((ps'.zip ms').drop i.val).map f) := by
    intro k
    induction k with
    | zero =>
      intro msi out i r hk hF h
      have hFl := hF.1
      refine ⟨[], ?_, ?_⟩
      · rw [cedarc_kernel.steps.full_policies_loop.eq_1] at h
        split at h
        · rename_i hi; rw [usize_lt_len] at hi; dsimp only at h
          split at h
          · rename_i hi2; rw [usize_lt_len] at hi2; omega
          · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h; simp
        · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h; simp
      · rw [List.drop_eq_nil_of_le (by simp; omega)]; exact List.Forall₂.nil
    | succ k ih =>
      intro msi out i r hk hF h
      have hFl := hF.1
      rw [cedarc_kernel.steps.full_policies_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi; dsimp only at h
        split at h
        · rename_i hi2; rw [usize_lt_len] at hi2
          obtain ⟨p, hpx, h2⟩ := bind_eq_ok h
          obtain ⟨_, rfl⟩ := index_eq_ok hpx
          obtain ⟨p1, hp1, h2'⟩ := bind_eq_ok h2
          rw [clone_policy_ok _ hp1] at h2'
          obtain ⟨⟨m, msi1⟩, hmx, h4⟩ := bind_eq_ok h2'
          obtain ⟨hi3, rfl, hF1⟩ := take_mexpr_from hF hmx
          obtain ⟨r1, hr1, h5⟩ := bind_eq_ok h4
          have ep := hp.get hi (by omega)
          have em := hm.get hi3 (by omega)
          simp only [List.get_eq_getElem] at ep em
          cases r1 with
          | Ok pm =>
            obtain ⟨out1, ho, h6⟩ := bind_eq_ok h5
            obtain ⟨i1, hi1, h7⟩ := bind_eq_ok h6
            obtain ⟨ys, hr, hf⟩ := ih msi1 out1 i1 (by have := add1_eq_ok hi1; omega) (by rw [add1_eq_ok hi1]; exact hF1) h7
            rw [add1_eq_ok hi1] at hf
            refine ⟨pm :: ys, by rw [hr, push_eq_ok ho]; simp, ?_⟩
            have hz : i.val < (ps'.zip ms').length := by simp; omega
            rw [List.drop_eq_getElem_cons hz, List.map_cons]
            refine List.Forall₂.cons ?_ hf
            simp only [List.getElem_zip, f]
            refine full_policy_rel _ _ _ _ _ he ?_ hr1
            exact ⟨ep, em⟩
          | Err _ => simp at h5
        · rename_i hi2; rw [usize_lt_len] at hi2; omega
      · rename_i hi; rw [usize_lt_len] at hi; omega
  obtain ⟨ys, hr, hf⟩ := key _ ms _ 0#usize rfl (RFrom.refl ms) (by
    unfold cedarc_kernel.steps.full_policies at h; exact h)
  simp only [alloc.vec.Vec.new] at hr
  rw [hr]; simpa using hf

/-- `decision_policies` refines the sequence `decisionPolicySteps` on each policy. -/
theorem decision_policies_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : REnvs envs envs') {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms.val ms') {v}
    (h : cedarc_kernel.steps.decision_policies envs ps ms = ok (.Ok v)) :
    List.Forall₂ RPM v.val ((ps'.zip ms').map (OptPasses.decisionPolicySteps.run envs')) := by
  have lp := hp.length_eq
  have lm := hm.length_eq
  let f : Policy × Merged.MTypedExpr → Policy × Merged.MTypedExpr := OptPasses.decisionPolicySteps.run envs'
  have key : ∀ (k : Nat) (msi : alloc.vec.Vec cedarc_kernel.types.MTypedExpr)
      (out : alloc.vec.Vec (cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr))
      (i : Usize) {r}, min ps.val.length ms.val.length - i.val = k → RFrom i.val msi ms →
      cedarc_kernel.steps.decision_policies_loop envs ps msi out i = ok (.Ok r) →
      ∃ ys, r.val = out.val ++ ys ∧ List.Forall₂ RPM ys (((ps'.zip ms').drop i.val).map f) := by
    intro k
    induction k with
    | zero =>
      intro msi out i r hk hF h
      have hFl := hF.1
      refine ⟨[], ?_, ?_⟩
      · rw [cedarc_kernel.steps.decision_policies_loop.eq_1] at h
        split at h
        · rename_i hi; rw [usize_lt_len] at hi; dsimp only at h
          split at h
          · rename_i hi2; rw [usize_lt_len] at hi2; omega
          · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h; simp
        · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h; simp
      · rw [List.drop_eq_nil_of_le (by simp; omega)]; exact List.Forall₂.nil
    | succ k ih =>
      intro msi out i r hk hF h
      have hFl := hF.1
      rw [cedarc_kernel.steps.decision_policies_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi; dsimp only at h
        split at h
        · rename_i hi2; rw [usize_lt_len] at hi2
          obtain ⟨p, hpx, h2⟩ := bind_eq_ok h
          obtain ⟨_, rfl⟩ := index_eq_ok hpx
          obtain ⟨p1, hp1, h2'⟩ := bind_eq_ok h2
          rw [clone_policy_ok _ hp1] at h2'
          obtain ⟨⟨m, msi1⟩, hmx, h4⟩ := bind_eq_ok h2'
          obtain ⟨hi3, rfl, hF1⟩ := take_mexpr_from hF hmx
          obtain ⟨r1, hr1, h5⟩ := bind_eq_ok h4
          have ep := hp.get hi (by omega)
          have em := hm.get hi3 (by omega)
          simp only [List.get_eq_getElem] at ep em
          cases r1 with
          | Ok pm =>
            obtain ⟨out1, ho, h6⟩ := bind_eq_ok h5
            obtain ⟨i1, hi1, h7⟩ := bind_eq_ok h6
            obtain ⟨ys, hr, hf⟩ := ih msi1 out1 i1 (by have := add1_eq_ok hi1; omega) (by rw [add1_eq_ok hi1]; exact hF1) h7
            rw [add1_eq_ok hi1] at hf
            refine ⟨pm :: ys, by rw [hr, push_eq_ok ho]; simp, ?_⟩
            have hz : i.val < (ps'.zip ms').length := by simp; omega
            rw [List.drop_eq_getElem_cons hz, List.map_cons]
            refine List.Forall₂.cons ?_ hf
            simp only [List.getElem_zip, f]
            refine decision_policy_rel _ _ _ _ _ he ?_ hr1
            exact ⟨ep, em⟩
          | Err _ => simp at h5
        · rename_i hi2; rw [usize_lt_len] at hi2; omega
      · rename_i hi; rw [usize_lt_len] at hi; omega
  obtain ⟨ys, hr, hf⟩ := key _ ms _ 0#usize rfl (RFrom.refl ms) (by
    unfold cedarc_kernel.steps.decision_policies at h; exact h)
  simp only [alloc.vec.Vec.new] at hr
  rw [hr]; simpa using hf

/-! ### The code of the programs -/

/-- `full_code` refines `FullPath.codeOf` after the sequence `fullPolicySteps` on each policy. -/
theorem full_code_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : REnvs envs envs') {sa} (hsa : SharedActs sa envs') (mode : cedarc_kernel.full_path.Mode)
    {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms.val ms') {c}
    (h : cedarc_kernel.steps.full_code envs sa mode ps ms = ok (.Ok c)) :
    RCode c (OptPasses.fullCodeSteps.run ()
      (FullPath.codeOf envs' (absMode mode)
        ((ps'.zip ms').map (OptPasses.fullPolicySteps.run envs')))) := by
  unfold cedarc_kernel.steps.full_code at h
  obtain ⟨r, hr, h1⟩ := bind_eq_ok h
  cases r with
  | Ok pm =>
    dsimp only at h1
    obtain ⟨r2, hr2, h2⟩ := bind_eq_ok h1
    cases r2 with
    | Ok c1 =>
      exact full_code3_rel envs () c1 _ c trivial
        (full_path_code_of_sa_rel he hsa mode (full_policies_rel he hp hm hr) hr2) h2
    | Err _ => simp at h2
  | Err _ => simp at h1

/-- `full_code` refines `Steps.fullCode`. -/
theorem full_code_rel_steps {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : REnvs envs envs') {sa} (hsa : SharedActs sa envs') (mode : cedarc_kernel.full_path.Mode)
    {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms.val ms') {c}
    (h : cedarc_kernel.steps.full_code envs sa mode ps ms = ok (.Ok c)) :
    RCode c (Steps.fullCode envs' (absMode mode) ps' ms') := by
  have := full_code_rel he hsa mode hp hm h
  rw [OptPasses.fullPolicySteps_run, OptPasses.fullCodeSteps_run] at this
  exact this

/-- `decision_code` refines the level 3 sequence `decisionCodeSteps` on `lowerItems` of the items
    after the sequences `decisionPolicySteps` on each policy and `decisionItemSteps` on the items. -/
theorem decision_code_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : REnvs envs envs')
    {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms.val ms') {c}
    (h : cedarc_kernel.steps.decision_code envs ps ms = ok (.Ok c)) :
    RCode c (OptPasses.decisionCodeSteps.run ()
      (DecisionPath.lowerItems envs'
        (OptPasses.decisionItemSteps.run envs'
          (Pass.index 0 ((ps'.zip ms').map (OptPasses.decisionPolicySteps.run envs')))))) := by
  unfold cedarc_kernel.steps.decision_code at h
  obtain ⟨r, hr, h1⟩ := bind_eq_ok h
  cases r with
  | Ok pm =>
    dsimp only at h1
    obtain ⟨ri, hri, h2⟩ := bind_eq_ok h1
    cases ri with
    | Ok items =>
      dsimp only at h2
      obtain ⟨rd, hrd, h3⟩ := bind_eq_ok h2
      cases rd with
      | Ok its =>
        dsimp only at h3
        have ei := index_rel 0#usize (decision_policies_rel he hp hm hr) hri
        have ed := decision_items_rel _ _ _ _ _ he ei hrd
        obtain ⟨rl, hrl, h4⟩ := bind_eq_ok h3
        cases rl with
        | Ok c1 =>
          dsimp only at h4
          exact decision_code3_rel envs () c1 _ c trivial (decision_path_lower_items_rel he ed hrl) h4
        | Err _ => simp at h4
      | Err _ => simp at h3
    | Err _ => simp at h2
  | Err _ => simp at h1

/-- `decision_code` refines `Steps.decisionCode`. -/
theorem decision_code_rel_steps {envs : alloc.vec.Vec cedarc_kernel.types.Env}
    {envs' : List TypeEnv} (he : REnvs envs envs')
    {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms.val ms') {c}
    (h : cedarc_kernel.steps.decision_code envs ps ms = ok (.Ok c)) :
    RCode c (Steps.decisionCode envs' ps' ms') := by
  have := decision_code_rel he hp hm h
  rw [OptPasses.decisionPolicySteps_run, OptPasses.decisionItemSteps_run,
    OptPasses.decisionCodeSteps_run] at this
  exact this

end CedarcProofs
