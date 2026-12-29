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
import CedarcProofs.Complete.Decision.Merge
import CedarcProofs.Complete.Decision.Helpers
import CedarcProofs.Complete.Decision.Block

/-!
# Completeness of the decision program

`decision_path.code_of envs pm` (the decision program of a template block) and
`steps.decision_code envs ps ms` (the decision program of the static policies) succeed on Lean
inputs whose typings are compilable, when the measures `decisionCodeOfMeas` and `decisionMeas`
of the Lean inputs fit in a `usize` (`decision_path_code_of_complete`,
`decision_code_complete`).

Both theorems take `AsmComplete M.asm` (the completeness of `assemble.asm`, encoder part).
`decision_code_complete` also takes `NormStepComplete M.normStep` and the completeness of
`rewrite.dedup_conj` for a measure `Md` (`DedupConjComplete Md`), both of the full part. The
other functions of the full part that the decision path calls are proved complete in this
part: `split_tree`, `index_tree`, `lower_tree`, `tree.index` at position `0`,
`structure.decision_block`, `rewrite.drop_dom`, `irhelp.group_by_key`, `irhelp.largest_last`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.DecisionPath

namespace CedarcProofs

open Dec

/-- The helpers of the full part that the decision path calls, and that return on every
    argument: `structure.decision_block` and `rewrite.drop_dom`. -/
def DecHelpers : Prop :=
  DecisionBlockTotal ∧ ∀ its, ∃ r, cedarc_kernel.rewrite.drop_dom its = ok r

theorem dec_helpers : DecHelpers := ⟨decision_block_total, drop_dom_total⟩

/-- `rewrite.dedup_conj envs a` succeeds when `Md` of the Lean arguments fits. -/
def DedupConjComplete (Md : List TypeEnv → Policy × Merged.MTypedExpr → Nat) : Prop :=
  ∀ {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv},
    List.Forall₂ REnv envs.val envs' →
    ∀ {a : cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr}
      {a' : Policy × Merged.MTypedExpr}, RPM a a' → Md envs' a' ≤ Usize.max →
    ∃ y, cedarc_kernel.rewrite.dedup_conj envs a = ok (.Ok y)

/-- `decision_path.code_of envs ps` succeeds on policies whose typings are compilable
    (`Pass.Compilable`) when `M` fits. -/
def DecisionCodeOfComplete' (M : List TypeEnv → List (Policy × Merged.MTypedExpr) → Nat) : Prop :=
  ∀ {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv},
    List.Forall₂ REnv envs.val envs' →
    ∀ {ps : alloc.vec.Vec (cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr)}
    {ps' : List (Policy × Merged.MTypedExpr)}, List.Forall₂ RPM ps.val ps' →
    (∀ x ∈ ps', Pass.Compilable x.1.toExpr x.2) →
    M envs' ps' ≤ Usize.max → ∃ c, cedarc_kernel.decision_path.code_of envs ps = ok (.Ok c)

/-- The measure of `decision_path.code_of envs pm`: `decisionTreeMeas` at the items of the
    policies, and `mergeMeas` at the code of the dispatch tree (`tree.index` at position `0` has
    no limit, `index_zero_complete`). -/
def decisionCodeOfMeas (M : IRMeas) (envs : List TypeEnv) (pm : List (Policy × Merged.MTypedExpr)) :
    Nat :=
  max (decisionTreeMeas M envs (Pass.index 0 pm)) (mergeMeas (lowerItems envs (Pass.index 0 pm)))

theorem index_items_ok {pm : List (Policy × Merged.MTypedExpr)}
    (h : ∀ x ∈ pm, Pass.Compilable x.1.toExpr x.2) : ∀ it ∈ Pass.index 0 pm, DItemOk it := by
  intro it hit
  obtain ⟨i, hi, -⟩ := Pass.mem_index.1 hit
  exact h _ (List.mem_of_getElem? hi)

theorem code_of_items_complete (M : IRMeas) (hA : AsmComplete M.asm)
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {its : alloc.vec.Vec cedarc_kernel.tree.Item}
    {its' : List Item} (hi : List.Forall₂ RItem its.val its') (hP : ∀ it ∈ its', DItemOk it)
    (hb1 : decisionTreeMeas M envs' its' ≤ Usize.max)
    (hb2 : mergeMeas (lowerItems envs' its') ≤ Usize.max) :
    ∃ c, cedarc_kernel.decision_path.code_of_items envs its = ok (.Ok c) := by
  obtain ⟨c, hc⟩ := lower_items_complete M hA dec_helpers.1 class_helpers he hi hP hb1
  have ec := decision_path_lower_items_rel he hi hc
  obtain ⟨c1, hc1⟩ := merge_action_complete c ec hb2
  unfold cedarc_kernel.decision_path.code_of_items
  rw [hc, Std.bind_ok]
  dsimp only
  rw [hc1, Std.bind_ok]; exact ⟨_, rfl⟩

/-- **Completeness of `decision_path.code_of`.** For related environments and policies whose
    Lean typings are compilable, `code_of` succeeds when `decisionCodeOfMeas M` fits. -/
theorem decision_path_code_of_complete (M : IRMeas) (hA : AsmComplete M.asm) :
    DecisionCodeOfComplete' (decisionCodeOfMeas M) := by
  intro envs envs' he ps ps' hp hc hb
  simp only [decisionCodeOfMeas, Nat.max_le] at hb
  obtain ⟨items, hitems⟩ := index_zero_complete ps
  have ei := index_rel 0#usize hp hitems
  unfold cedarc_kernel.decision_path.code_of
  rw [hitems, Std.bind_ok]
  dsimp only
  exact code_of_items_complete M hA he ei (index_items_ok hc) hb.1 hb.2

/-! ### `steps.decision_code` -/

/-- The measure of `steps.decision_code envs ps ms`: the measures of `dedup_conj` and
    `norm_step` at each policy, `decisionTreeMeas` at the items after the level 1 steps, and
    `mergeMeas` at the code. -/
def decisionMeas (M : IRMeas) (Md : List TypeEnv → Policy × Merged.MTypedExpr → Nat)
    (envs : List TypeEnv) (ps : List Policy) (ms : List Merged.MTypedExpr) : Nat :=
  let pm := (ps.zip ms).map (Steps.decisionPolicy envs)
  let its := Steps.decisionItems envs (Pass.index 0 pm)
  lmax [lmax ((ps.zip ms).map (Md envs)),
    lmax ((ps.zip ms).map fun a => M.normStep (Rewrite.retypeWith envs a)),
    decisionTreeMeas M envs its, mergeMeas (lowerItems envs its)]

theorem decision_policies_complete (M : IRMeas) (hN : NormStepComplete M.normStep)
    (Md : List TypeEnv → Policy × Merged.MTypedExpr → Nat) (hD : DedupConjComplete Md)
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv} (he : REnvs envs envs')
    {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms.val ms')
    (hb1 : lmax ((ps'.zip ms').map (Md envs')) ≤ Usize.max)
    (hb2 : lmax ((ps'.zip ms').map fun a => M.normStep (Rewrite.retypeWith envs' a)) ≤ Usize.max) :
    ∃ v, cedarc_kernel.steps.decision_policies envs ps ms = ok (.Ok v) := by
  have lp := hp.length_eq
  have lm := hm.length_eq
  have hpl := vec_len_le ps
  have key : ∀ (msi : alloc.vec.Vec cedarc_kernel.types.MTypedExpr)
      (out : alloc.vec.Vec (cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr))
      (i : Usize), RFrom i.val msi ms → out.val.length ≤ i.val →
      ∃ v, cedarc_kernel.steps.decision_policies_loop envs ps msi out i = ok (.Ok v) := by
    intro msi out i hF ho
    induction hk : ps.val.length - i.val generalizing msi out i with
    | zero =>
      rw [cedarc_kernel.steps.decision_policies_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ k ih =>
      rw [cedarc_kernel.steps.decision_policies_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; omega
      rw [ite_eq_left hlt]
      have hlt' : i.val < ps.val.length := by rw [usize_lt_len] at hlt; exact hlt
      dsimp only
      have hFl := hF.1
      split
      · rename_i hi2
        have hi2' : i.val < ms.val.length := by
          have : i.val < (alloc.vec.Vec.len msi).val := hi2
          rw [len_val] at this; omega
        rw [index_ok _ _ hlt', Std.bind_ok, clone_policy_total, Std.bind_ok]
        obtain ⟨q, hq⟩ : ∃ q, cedarc_kernel.normalize.take_mexpr msi i = ok q := by
          unfold cedarc_kernel.normalize.take_mexpr
          have hmi : i.val < msi.val.length := by omega
          obtain ⟨q, hq, -⟩ := spec_ok_exists (alloc.vec.Vec.index_mut_usize_spec msi i hmi)
          rw [alloc.vec.Vec.index_mut_slice_index, hq, Std.bind_ok]
          exact ⟨_, rfl⟩
        obtain ⟨me, msi1⟩ := q
        obtain ⟨hi3, hme, hF1⟩ := take_mexpr_from hF hq
        rw [hq, Std.bind_ok]
        simp only [Aeneas.Std.uncurry]
        have ep := hp.get hlt' (by omega)
        have em := hm.get hi3 (by omega)
        simp only [List.get_eq_getElem] at ep em
        have hz : i.val < (ps'.zip ms').length := by simp; omega
        have hmem : (ps'.zip ms')[i.val] ∈ ps'.zip ms' := List.getElem_mem _
        have ea : RPM (ps.val[i.val], me) (ps'.zip ms')[i.val] := by
          rw [hme]; simp only [List.getElem_zip]; exact ⟨ep, em⟩
        obtain ⟨y, hy⟩ := hD he ea (lmax_le hb1 (List.mem_map_of_mem hmem))
        have ey := dedup_conj_rel .decision he ea hy
        obtain ⟨pm, hpm⟩ := hN envs ey
          (lmax_le hb2 (List.mem_map_of_mem (f := fun a => M.normStep (Rewrite.retypeWith envs' a)) hmem))
        unfold cedarc_kernel.steps.decision_policy
        rw [hy, Std.bind_ok]
        dsimp only
        rw [hpm, Std.bind_ok]
        dsimp only
        obtain ⟨o1, ho1, eo1⟩ := push_ok out pm (by omega)
        obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
        rw [ho1, Std.bind_ok, hi1, Std.bind_ok]
        exact ih msi1 o1 i1 (by rw [ei1]; exact hF1) (by rw [eo1, ei1]; simp; omega) (by omega)
      · exact ⟨_, rfl⟩
  exact key ms _ 0#usize (RFrom.refl ms) (by simp)

/-- Proves that the Rust `steps::decision_code envs ps ms` returns `Ok` when its arguments are
    related to Lean values `envs'`, `ps'`, `ms'`, each Lean typing in `ms'` is the merged typing
    (`mergedIn`) of the corresponding policy in `ps'` over `envs'`, and `decisionMeas` of the Lean
    values fits in a `usize`. The proof assumes the completeness of the assembler
    (`AsmComplete M.asm`), of `norm_step` (`NormStepComplete M.normStep`) and of `dedup_conj`
    (`DedupConjComplete Md`). -/
theorem decision_code_complete (M : IRMeas) (hA : AsmComplete M.asm)
    (hN : NormStepComplete M.normStep)
    (Md : List TypeEnv → Policy × Merged.MTypedExpr → Nat) (hD : DedupConjComplete Md)
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv} (he : REnvs envs envs')
    {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms.val ms')
    (hT : List.Forall₂ (fun p m => mergedIn p envs' = .ok m) ps' ms')
    (hfit : decisionMeas M Md envs' ps' ms' ≤ Usize.max) :
    ∃ c, cedarc_kernel.steps.decision_code envs ps ms = ok (.Ok c) := by
  simp only [decisionMeas] at hfit
  obtain ⟨b1, hb⟩ := lmax_cons_le hfit
  obtain ⟨b2, hb⟩ := lmax_cons_le hb
  obtain ⟨b4, hb⟩ := lmax_cons_le hb
  obtain ⟨b5, -⟩ := lmax_cons_le hb
  obtain ⟨pm, hpm⟩ := decision_policies_complete M hN Md hD he hp hm b1 b2
  have epm := decision_policies_rel he hp hm hpm
  rw [OptPasses.decisionPolicySteps_run] at epm
  obtain ⟨items, hitems⟩ := index_zero_complete pm
  have ei := index_rel 0#usize epm hitems
  obtain ⟨its, hits⟩ := dec_helpers.2 items
  have ed := decision_items_rel _ _ _ _ _ he ei (by
    show cedarc_kernel.steps.decision_items envs items = _
    unfold cedarc_kernel.steps.decision_items cedarc_kernel.steps.drop_dominated
    rw [hits, Std.bind_ok])
  rw [OptPasses.decisionItemSteps_run] at ed
  -- the items are compilable
  obtain ⟨-, h2, h3⟩ := OptPasses.policiesAll_inv OptPasses.decisionPolicySteps
    (fun envs a => (congrFun (congrFun OptPasses.decisionPolicySteps_run envs) a).symm) hT
  have hIn : ∀ it ∈ Pass.index 0 ((ps'.zip ms').map (Steps.decisionPolicy envs')),
      mergedIn it.2.1 envs' = .ok it.2.2 := by
    intro it hit
    obtain ⟨i, hi, -⟩ := Pass.mem_index.1 hit
    have hmem := List.mem_of_getElem? hi
    have e3 : Steps.policiesAll Steps.decisionPolicy envs' ps' ms' =
        (ps'.zip ms').map (Steps.decisionPolicy envs') := rfl
    rw [← e3, h3] at hmem
    exact DecisionPath.zip_forall₂_mem h2 hmem
  have hP : ∀ it ∈ Steps.decisionItems envs' (Pass.index 0 ((ps'.zip ms').map
      (Steps.decisionPolicy envs'))), DItemOk it := by
    intro it hit
    have := (OptPasses.decisionItemSteps_sim envs' _ hIn).2 it hit
    exact dItemOk_of_mergedIn (k := it.1) this
  obtain ⟨c, hc⟩ := lower_items_complete M hA dec_helpers.1 class_helpers he ed hP b4
  have ec := decision_path_lower_items_rel he ed hc
  obtain ⟨c1, hc1⟩ := merge_action_complete c ec b5
  unfold cedarc_kernel.steps.decision_code
  rw [hpm, Std.bind_ok]
  dsimp only
  rw [hitems, Std.bind_ok]
  dsimp only
  unfold cedarc_kernel.steps.decision_items cedarc_kernel.steps.drop_dominated
  rw [hits, Std.bind_ok, Std.bind_ok]
  dsimp only
  rw [hc, Std.bind_ok]
  dsimp only
  unfold cedarc_kernel.steps.decision_code3 cedarc_kernel.steps.merge_action_step
  rw [hc1, Std.bind_ok]; exact ⟨_, rfl⟩

end CedarcProofs
