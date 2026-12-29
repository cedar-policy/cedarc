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
import CedarcProofs.Complete.Full.PathLoops
import CedarcProofs.Complete.Decision.IndexTree

/-!
# Completeness of `full_path::code_of_sa`

`code_of_sa envs sa mode ps` returns `Ok` on environments, shared actions and policies related to
Lean ones when, for `N` the number of policies and `E` the number of environments, `5 * N` and
`3 * (E - 1)` fit in a `usize`. These are the bounds of `pays_full` (`skipped_cost` and
`test_cost`); `index_tree` returns `Ok` on every list of items related to Lean items
(`Dec.index_tree_total`). The proof follows the soundness proof of
`FullPath.lean`: at each stage the Rust value is related to the Lean one by the soundness lemma,
which gives the lengths and the relations that the next stage needs.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.FullPath

namespace CedarcProofs.CF
open CedarcProofs cedarc_kernel

theorem skipped_cost_loop_ok (l : alloc.vec.Vec tree.Item) (envs : alloc.vec.Vec types.Env)
    (sum i : Usize) (hi : i.val ≤ l.val.length) (hb : sum.val + 5 * (l.val.length - i.val) ≤ Usize.max) :
    cost.skipped_cost_loop l envs sum i ⦃ r => OkP (fun _ => True) r ⦄ := by
  have := vec_len_le l
  ltot l i cost.skipped_cost_loop.eq_1 sum

theorem skipped_cost_ok (l : alloc.vec.Vec tree.Item) (envs : alloc.vec.Vec types.Env)
    (h : 5 * l.val.length ≤ Usize.max) : cost.skipped_cost l envs ⦃ r => OkP (fun _ => True) r ⦄ := by
  unfold cost.skipped_cost
  exact skipped_cost_loop_ok l envs _ _ (by simp) (by simpa using h)

theorem pays_full_loop_ok (l : alloc.vec.Vec tree.Item)
    (grp : alloc.vec.Vec ((types.Name × alloc.vec.Vec types.Env) × alloc.vec.Vec (Option tree.Item)))
    (h5 : 5 * l.val.length ≤ Usize.max) (hg : grp.val.length ≤ Usize.max / 3 + 1)
    (k : Usize) (hk : k.val ≤ grp.val.length) :
    cost.pays_full_loop l grp k ⦃ r => OkP (fun _ => True) r ⦄ := by
  have := vec_len_le grp
  have hs := fun envs => skipped_cost_ok l envs h5
  ltot grp k cost.pays_full_loop.eq_1

theorem pays_full_ok (l : alloc.vec.Vec tree.Item)
    (grp : alloc.vec.Vec ((types.Name × alloc.vec.Vec types.Env) × alloc.vec.Vec (Option tree.Item)))
    (h5 : 5 * l.val.length ≤ Usize.max) (hg : grp.val.length ≤ Usize.max / 3 + 1) :
    cost.pays_full l grp ⦃ r => OkP (fun _ => True) r ⦄ := by
  unfold cost.pays_full
  exact pays_full_loop_ok l grp h5 hg _ (by simp)

/-- `tree.index_tree envs vs i l` returns `Ok` on every list of items `l` related to Lean items. -/
theorem index_tree_ok (envs : alloc.vec.Vec types.Env) (vs : alloc.vec.Vec types.RequestVar)
    (i : Usize) {l : alloc.vec.Vec tree.Item} {l' : List Item} (hl : List.Forall₂ RItem l.val l') :
    tree.index_tree envs vs i l ⦃ r => OkP (fun _ => True) r ⦄ := by
  obtain ⟨t, ht⟩ := Dec.index_tree_total envs vs _ i rfl hl
  rw [ht]; simp [OkP]

section
variable (N E : Nat) (hN5 : 5 * N ≤ Usize.max) (hE : E ≤ Usize.max / 3 + 1)

include hN5 hE in
theorem class_tree_sa_ok {envs : alloc.vec.Vec types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') (hEl : envs'.length ≤ E) {sa} (hsa : SharedActs sa envs')
    {us : alloc.vec.Vec types.Uid} (hu : ∃ us', List.Forall₂ RUid us.val us')
    {items : alloc.vec.Vec tree.Item} {l' : List Item} (hl : List.Forall₂ RItem items.val l')
    (hNl : l'.length ≤ N) :
    full_path.class_tree_sa envs sa us items ⦃ r => OkP (fun _ => True) r ⦄ := by
  obtain ⟨us', hu⟩ := hu
  unfold full_path.class_tree_sa
  obtain ⟨vs, hvs, -⟩ := spec_ok_exists (irhelp_split_vars_spec)
  obtain ⟨v1, hv1, -⟩ := spec_ok_exists (irhelp_envs_of_spec envs us)
  obtain ⟨v2, hv2, -⟩ := spec_ok_exists (full_path_live_in_spec envs sa us items)
  rw [hvs, Std.bind_ok, hv1, Std.bind_ok, hv2, Std.bind_ok]
  have e1 := envs_of_rel he hu hv1
  have e2 := live_in_rel he hsa hu hl hv2
  have hbase : ∀ envs l, SInv (fun _ => True) E N envs l →
      full_path.FullSplit.Insts.Cedarc_kernelTreeSplit.base () envs l ⦃ r => OkP (fun _ => True) r ⦄ := by
    intro envs l hI
    obtain ⟨_, l2, -, hl2, -, -, -⟩ := hI
    unfold full_path.FullSplit.Insts.Cedarc_kernelTreeSplit.base
    obtain ⟨pv, hpv, -⟩ := spec_ok_exists irhelp_pin_vars_spec
    rw [hpv, Std.bind_ok]
    exact index_tree_ok envs pv 0#usize hl2
  have hrefine : ∀ keep genvs it, (∃ genvs', List.Forall₂ REnv genvs.val genvs') → IOk (fun _ => True) it →
      full_path.FullSplit.Insts.Cedarc_kernelTreeSplit.refine () keep genvs it ⦃ r => OkP (fun _ => True) r ⦄ := by
    intro keep genvs it _ _
    unfold full_path.FullSplit.Insts.Cedarc_kernelTreeSplit.refine; tot4
  have hpays : ∀ l l2 grp grp', List.Forall₂ RItem l.val l2 → List.Forall₂ RGrp grp.val grp' →
      (∀ x ∈ l2, (fun _ => True) x) → l2.length ≤ N → grp'.length ≤ E →
      full_path.FullSplit.Insts.Cedarc_kernelTreeSplit.pays () l grp ⦃ r => OkP (fun _ => True) r ⦄ := by
    intro l l2 grp grp' hl hg _ hN hEg
    unfold full_path.FullSplit.Insts.Cedarc_kernelTreeSplit.pays
    exact pays_full_ok l grp (by rw [hl.length_eq]; omega) (by rw [hg.length_eq]; omega)
  exact split_tree_ok _ () (fun _ => True) E N full_split_rel (fun _ _ _ _ _ _ => trivial) hbase hrefine
    hpays vs _ 0#usize v1 v2 rfl ⟨_, _, e1, e2, fun _ _ => trivial,
      le_trans (List.length_filter_le _ _) hEl,
      le_trans (List.length_filter_le _ _) hNl⟩

include hN5 hE in
theorem class_trees_loop_ok {envs : alloc.vec.Vec types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') (hEl : envs'.length ≤ E) {sa} (hsa : SharedActs sa envs')
    (cs : alloc.vec.Vec (alloc.vec.Vec types.Uid)) (hcs : ∀ us ∈ cs.val, ∃ us', List.Forall₂ RUid us.val us')
    {items : alloc.vec.Vec tree.Item} {l' : List Item} (hl : List.Forall₂ RItem items.val l')
    (hNl : l'.length ≤ N) (out : alloc.vec.Vec (alloc.vec.Vec types.Uid × tree.Tree)) (i : Usize)
    (ho : out.val.length ≤ i.val) (hi : i.val ≤ cs.val.length) :
    full_path.class_trees_loop envs sa cs items out i ⦃ r => OkP (fun _ => True) r ⦄ := by
  have := vec_len_le cs
  have hct := fun us (hu : ∃ us', List.Forall₂ RUid us.val us') =>
    class_tree_sa_ok N E hN5 hE he hEl hsa (us := us) hu hl hNl
  ltot cs i full_path.class_trees_loop.eq_1 out

include hN5 hE in
theorem dispatch_tree_sa_ok {envs : alloc.vec.Vec types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') (hEl : envs'.length ≤ E) {sa} (hsa : SharedActs sa envs')
    {items : alloc.vec.Vec tree.Item} {l' : List Item} (hl : List.Forall₂ RItem items.val l')
    (hNl : l'.length ≤ N) :
    full_path.dispatch_tree_sa envs sa items ⦃ r => OkP (fun _ => True) r ⦄ := by
  unfold full_path.dispatch_tree_sa
  obtain ⟨cs, hcs, -⟩ := spec_ok_exists (full_path_action_classes_sa_spec envs sa items)
  rw [hcs, Std.bind_ok]
  have ec := action_classes_sa_rel he hsa hl hcs
  have hcsr : ∀ us ∈ cs.val, ∃ us', List.Forall₂ RUid us.val us' := by
    intro us hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hm
    have hl := ec.length_eq
    have e := ec.get hj (by omega)
    exact ⟨_, e⟩
  have hct : full_path.class_trees envs sa cs items ⦃ r => OkP (fun _ => True) r ⦄ := by
    unfold full_path.class_trees
    exact class_trees_loop_ok N E hN5 hE he hEl hsa cs hcsr hl hNl _ _ (by simp) (by simp)
  tot4

include hN5 hE in
theorem full_tree_sa_ok {envs : alloc.vec.Vec types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') (hEl : envs'.length ≤ E) {sa} (hsa : SharedActs sa envs')
    (mode : full_path.Mode)
    {items : alloc.vec.Vec tree.Item} {l' : List Item} (hl : List.Forall₂ RItem items.val l')
    (hNl : l'.length ≤ N) :
    full_path.full_tree_sa envs sa mode items ⦃ r => OkP (fun _ => True) r ⦄ := by
  unfold full_path.full_tree_sa
  cases mode with
  | Plain => tot4
  | Dispatch =>
    dsimp only
    obtain ⟨v, hv, -⟩ := spec_ok_exists (full_path_with_any_action_spec false items)
    rw [hv, Std.bind_ok]
    have ev := with_any_action_rel false hl hv
    obtain ⟨d, hd, -⟩ := okP_exists (dispatch_tree_sa_ok N E hN5 hE he hEl hsa ev
      (le_trans (List.length_filter_le _ _) hNl))
    rw [hd, Std.bind_ok]
    dsimp only
    obtain ⟨pv, hpv, -⟩ := spec_ok_exists irhelp_pin_vars_spec
    rw [hpv, Std.bind_ok]
    obtain ⟨v2, hv2, -⟩ := spec_ok_exists (full_path_with_any_action_spec true items)
    rw [hv2, Std.bind_ok]
    have ev2 := with_any_action_rel true hl hv2
    obtain ⟨x, hx, -⟩ := okP_exists (index_tree_ok envs pv 0#usize ev2)
    rw [hx, Std.bind_ok]
    simp


include hN5 hE in
theorem arrange_sa_ok (hrs : ∀ k m, restrict.restrict k m ⦃ _ => True ⦄)
    (hcm : ∀ m, restrict.clone_mexpr m ⦃ _ => True ⦄) (hsc : ∀ t, ∃ r, schedule.schedule t = ok r)
    {envs : alloc.vec.Vec types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') (hEl : envs'.length ≤ E) {sa} (hsa : SharedActs sa envs')
    (mode : full_path.Mode)
    {items : alloc.vec.Vec tree.Item} {l' : List Item} (hl : List.Forall₂ RItem items.val l')
    (hNl : l'.length ≤ N) :
    full_path.arrange_sa envs sa mode items ⦃ r => OkP (fun _ => True) r ⦄ := by
  unfold full_path.arrange_sa
  obtain ⟨t, ht, -⟩ := okP_exists (full_tree_sa_ok N E hN5 hE he hEl hsa mode hl hNl)
  rw [ht, Std.bind_ok]
  dsimp only
  have et := full_tree_sa_rel he hsa mode hl ht
  obtain ⟨v, hv, -⟩ := spec_ok_exists (irhelp_clone_envs_spec envs)
  rw [hv, Std.bind_ok]
  obtain ⟨t1, ht1⟩ := hsc t
  rw [ht1, Std.bind_ok]
  have et1 := schedule_rel et ht1
  have hci : ∀ us it, IOk (fun _ => True) it →
      tree.Lower.code_in full_path.FullLower.Insts.Cedarc_kernelTreeLower { envs := v } us it ⦃ r => OkP (fun _ => True) r ⦄ := by
    intro us it _
    change full_path.FullLower.Insts.Cedarc_kernelTreeLower.code_in { envs := v } us it ⦃ r => OkP (fun _ => True) r ⦄
    unfold full_path.FullLower.Insts.Cedarc_kernelTreeLower.code_in
    have := structure_class_block_spec v us it hrs hcm
    tot4
  have hc : ∀ it, IOk (fun _ => True) it →
      tree.Lower.code full_path.FullLower.Insts.Cedarc_kernelTreeLower { envs := v } it ⦃ r => OkP (fun _ => True) r ⦄ := by
    intro it _
    change full_path.FullLower.Insts.Cedarc_kernelTreeLower.code { envs := v } it ⦃ r => OkP (fun _ => True) r ⦄
    unfold full_path.FullLower.Insts.Cedarc_kernelTreeLower.code
    have := structure_full_block_spec it hcm
    tot4
  exact lower_tree_ok_n _ _ (fun _ => True) hci hc (trsz t1 + 1) t1 (by omega) ⟨_, et1, fun _ _ => trivial⟩ none

include hN5 hE in
theorem code_of_sa_ok (hrs : ∀ k m, restrict.restrict k m ⦃ _ => True ⦄)
    (hcm : ∀ m, restrict.clone_mexpr m ⦃ _ => True ⦄) (hsc : ∀ t, ∃ r, schedule.schedule t = ok r)
    {envs : alloc.vec.Vec types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') (hEl : envs'.length ≤ E) {sa} (hsa : SharedActs sa envs')
    (mode : full_path.Mode)
    {ps : alloc.vec.Vec (types.Policy × types.MTypedExpr)} {ps' : List (Policy × Merged.MTypedExpr)}
    (hp : List.Forall₂ RPM ps.val ps') (hNp : ps'.length ≤ N) :
    full_path.code_of_sa envs sa mode ps ⦃ r => OkP (fun _ => True) r ⦄ := by
  have hpl := hp.length_eq
  unfold full_path.code_of_sa
  obtain ⟨items, hi, -⟩ := okP_exists (tree_index_spec 0#usize ps (by simp; omega))
  rw [hi, Std.bind_ok]
  dsimp only
  have ei := index_rel (k := 0#usize) hp hi
  obtain ⟨v, hv, -⟩ := spec_ok_exists (full_path_not_false_everywhere_spec items)
  rw [hv, Std.bind_ok]
  have ev := not_false_everywhere_rel ei hv
  obtain ⟨c, hc, -⟩ := okP_exists (arrange_sa_ok N E hN5 hE hrs hcm hsc he hEl hsa mode ev
    (le_trans (List.length_filter_le _ _) (by rw [index_length]; omega)))
  rw [hc, Std.bind_ok]
  simp

end

end CedarcProofs.CF
