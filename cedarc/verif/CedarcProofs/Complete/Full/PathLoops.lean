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
import CedarcProofs.Complete.Full.Tree

/-!
# Totality of the helpers of the full path

The loops of `full_path.rs`, `cost.rs` and `structure.rs` that `full_path::code_of_sa` calls.
`skipped_cost` adds at most 5 per item and `test_cost k n` multiplies by 3 a number below `n`,
so `pays_full` needs the number of items times 5 and the number of groups to fit in a `usize`
(the latter divided by 3). `class_block` and `full_block` take the totality of
`restrict.restrict` and `restrict.clone_mexpr` (the decision part) as hypotheses.
-/

open Aeneas Aeneas.Std Result
namespace CedarcProofs.CF
open CedarcProofs cedarc_kernel







theorem irhelp_test_cost_spec (k : Std.Usize) (n : Std.Usize) (hk : k.val < n.val)
    (hn : n.val ≤ Usize.max / 3 + 1) :
    irhelp.test_cost k n ⦃ r => OkP (fun _ => True) r ⦄ := by
  unfold irhelp.test_cost irhelp.pred irhelp.min_succ; tot4
attribute [step] irhelp_test_cost_spec

theorem full_path_clone_positions_loop_spec (xs : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec Std.Usize) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ xs.val.length) :
    full_path.clone_positions_loop xs out i ⦃ r => r.val.length ≤ out.val.length + (xs.val.length - i.val) ⦄ := by
  have := vec_len_le xs
  ltot xs i full_path.clone_positions_loop.eq_1 out
attribute [step] full_path_clone_positions_loop_spec

theorem full_path_clone_positions_spec (xs : alloc.vec.Vec Std.Usize) :
    full_path.clone_positions xs ⦃ _ => True ⦄ := by
  unfold full_path.clone_positions; tot4
attribute [step] full_path_clone_positions_spec

theorem full_path_false_everywhere_loop_spec (xs : alloc.vec.Vec types.Ann) (i : Std.Usize) (hi : i.val ≤ xs.val.length) :
    full_path.false_everywhere_loop xs i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  ltot xs i full_path.false_everywhere_loop.eq_1
attribute [step] full_path_false_everywhere_loop_spec

theorem full_path_false_everywhere_spec (it : tree.Item) :
    full_path.false_everywhere it ⦃ _ => True ⦄ := by
  unfold full_path.false_everywhere; tot4
attribute [step] full_path_false_everywhere_spec

theorem full_path_not_false_everywhere_loop_spec (items : alloc.vec.Vec tree.Item) (out : alloc.vec.Vec tree.Item) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ items.val.length) :
    full_path.not_false_everywhere_loop items out i ⦃ r => r.val.length ≤ out.val.length + (items.val.length - i.val) ⦄ := by
  have := vec_len_le items
  ltot items i full_path.not_false_everywhere_loop.eq_1 out
attribute [step] full_path_not_false_everywhere_loop_spec

theorem full_path_not_false_everywhere_spec (items : alloc.vec.Vec tree.Item) :
    full_path.not_false_everywhere items ⦃ _ => True ⦄ := by
  unfold full_path.not_false_everywhere; tot4
attribute [step] full_path_not_false_everywhere_spec

theorem structure_class_typing_spec (envs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid) (m : types.MTypedExpr) (hrs : ∀ k m, restrict.restrict k m ⦃ _ => True ⦄) :
    structure.class_typing envs us m ⦃ _ => True ⦄ := by
  unfold structure.class_typing; tot4
attribute [step] structure_class_typing_spec

theorem structure_class_block_spec (envs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid) (it : tree.Item) (hrs : ∀ k m, restrict.restrict k m ⦃ _ => True ⦄) (hcm : ∀ m, restrict.clone_mexpr m ⦃ _ => True ⦄) :
    structure.class_block envs us it ⦃ _ => True ⦄ := by
  unfold structure.class_block; tot4
attribute [step] structure_class_block_spec

theorem full_path_any_action_spec (p : types.Policy) :
    full_path.any_action p ⦃ _ => True ⦄ := by
  unfold full_path.any_action; tot4
attribute [step] full_path_any_action_spec

theorem full_path_with_any_action_loop_spec (b : Bool) (items : alloc.vec.Vec tree.Item) (out : alloc.vec.Vec tree.Item) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ items.val.length) :
    full_path.with_any_action_loop b items out i ⦃ r => r.val.length ≤ out.val.length + (items.val.length - i.val) ⦄ := by
  have := vec_len_le items
  ltot items i full_path.with_any_action_loop.eq_1 out
attribute [step] full_path_with_any_action_loop_spec

theorem full_path_with_any_action_spec (b : Bool) (items : alloc.vec.Vec tree.Item) :
    full_path.with_any_action b items ⦃ _ => True ⦄ := by
  unfold full_path.with_any_action; tot4
attribute [step] full_path_with_any_action_spec

theorem cost_block_min_spec (it : tree.Item) :
    cost.block_min it ⦃ r => r.val ≤ 5 ⦄ := by
  unfold cost.block_min; tot4
attribute [step] cost_block_min_spec

theorem typing_is_ff_spec (t : Option types.CedarType) :
    typing.is_ff t ⦃ _ => True ⦄ := by
  unfold typing.is_ff; tot4
attribute [step] typing_is_ff_spec

theorem typing_root_type_spec (rs : alloc.vec.Vec types.Out) :
    typing.root_type rs ⦃ _ => True ⦄ := by
  unfold typing.root_type; tot4
attribute [step] typing_root_type_spec

theorem typing_type_in_spec (env : types.Env) (x : types.Expr) (h : xsz x ≤ Usize.max) :
    typing.type_in env x ⦃ _ => True ⦄ := by
  have hat := fun y envs sts (hy : xsz y ≤ Usize.max) (he : envs.val.length = sts.val.length)
    (hs : AllInCap 0 sts.val) => atype_all_spec y envs sts 0 he hs (by simpa using hy)
  unfold typing.type_in
  repeat' (first | (step with hat) | step)
  simp_all [AllInCap, InCap]

theorem cost_scope_ff_spec (env : types.Env) (p : types.Policy) :
    cost.scope_ff env p ⦃ _ => True ⦄ := by
  have hs : ∀ s : types.Scope, scopeSz s ≤ Usize.max := fun s => by
    have : scopeSz s ≤ 3 := by cases s <;> simp [scopeSz]
    scalar_tac
  have ht := typing_type_in_spec env
  unfold cost.scope_ff; tot4
attribute [step] cost_scope_ff_spec

theorem cost_live_for_loop_spec (envs : alloc.vec.Vec types.Env) (it : tree.Item) (i : Std.Usize) (hi : i.val ≤ envs.val.length) :
    cost.live_for_loop envs it i ⦃ _ => True ⦄ := by
  have := vec_len_le envs
  ltot envs i cost.live_for_loop.eq_1
attribute [step] cost_live_for_loop_spec

theorem cost_live_for_spec (envs : alloc.vec.Vec types.Env) (it : tree.Item) :
    cost.live_for envs it ⦃ _ => True ⦄ := by
  unfold cost.live_for; tot4
attribute [step] cost_live_for_spec

theorem full_path_live_refine_spec (_keep : alloc.vec.Vec Bool) (genvs : alloc.vec.Vec types.Env) (it : tree.Item) :
    full_path.live_refine _keep genvs it ⦃ _ => True ⦄ := by
  unfold full_path.live_refine; tot4
attribute [step] full_path_live_refine_spec

theorem full_path_any_may_hold_loop_spec (envs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid) (p : types.Policy) (i : Std.Usize) (hi : i.val ≤ us.val.length) :
    full_path.any_may_hold_loop envs us p i ⦃ _ => True ⦄ := by
  have := vec_len_le us
  ltot us i full_path.any_may_hold_loop.eq_1
attribute [step] full_path_any_may_hold_loop_spec

theorem full_path_any_may_hold_spec (envs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid) (p : types.Policy) :
    full_path.any_may_hold envs us p ⦃ _ => True ⦄ := by
  unfold full_path.any_may_hold; tot4
attribute [step] full_path_any_may_hold_spec

theorem full_path_live_in_envs_loop_spec (envs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid) (items : alloc.vec.Vec tree.Item) (out : alloc.vec.Vec tree.Item) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ items.val.length) :
    full_path.live_in_envs_loop envs us items out i ⦃ r => r.val.length ≤ out.val.length + (items.val.length - i.val) ⦄ := by
  have := vec_len_le items
  ltot items i full_path.live_in_envs_loop.eq_1 out
attribute [step] full_path_live_in_envs_loop_spec

theorem full_path_live_in_envs_spec (envs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid) (items : alloc.vec.Vec tree.Item) :
    full_path.live_in_envs envs us items ⦃ _ => True ⦄ := by
  unfold full_path.live_in_envs; tot4
attribute [step] full_path_live_in_envs_spec

theorem full_path_any_holds_loop_spec (shared : alloc.vec.Vec types.ActsEntry) (us : alloc.vec.Vec types.Uid) (p : types.Policy) (i : Std.Usize) (hi : i.val ≤ us.val.length) :
    full_path.any_holds_loop shared us p i ⦃ _ => True ⦄ := by
  have := vec_len_le us
  ltot us i full_path.any_holds_loop.eq_1
attribute [step] full_path_any_holds_loop_spec

theorem full_path_any_holds_spec (shared : alloc.vec.Vec types.ActsEntry) (us : alloc.vec.Vec types.Uid) (p : types.Policy) :
    full_path.any_holds shared us p ⦃ _ => True ⦄ := by
  unfold full_path.any_holds; tot4
attribute [step] full_path_any_holds_spec

theorem full_path_live_in_acts_loop_spec (shared : alloc.vec.Vec types.ActsEntry) (us : alloc.vec.Vec types.Uid) (items : alloc.vec.Vec tree.Item) (out : alloc.vec.Vec tree.Item) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ items.val.length) :
    full_path.live_in_acts_loop shared us items out i ⦃ r => r.val.length ≤ out.val.length + (items.val.length - i.val) ⦄ := by
  have := vec_len_le items
  ltot items i full_path.live_in_acts_loop.eq_1 out
attribute [step] full_path_live_in_acts_loop_spec

theorem full_path_live_in_acts_spec (shared : alloc.vec.Vec types.ActsEntry) (us : alloc.vec.Vec types.Uid) (items : alloc.vec.Vec tree.Item) :
    full_path.live_in_acts shared us items ⦃ _ => True ⦄ := by
  unfold full_path.live_in_acts; tot4
attribute [step] full_path_live_in_acts_spec

theorem full_path_live_acts_loop_spec (envs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid) (out : alloc.vec.Vec types.Uid) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ us.val.length) :
    full_path.live_acts_loop envs us out i ⦃ r => r.val.length ≤ out.val.length + (us.val.length - i.val) ⦄ := by
  have := vec_len_le us
  ltot us i full_path.live_acts_loop.eq_1 out
attribute [step] full_path_live_acts_loop_spec

theorem full_path_live_acts_spec (envs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid) :
    full_path.live_acts envs us ⦃ _ => True ⦄ := by
  unfold full_path.live_acts; tot4
attribute [step] full_path_live_acts_spec

theorem full_path_live_in_spec (envs : alloc.vec.Vec types.Env) (sa : Option (alloc.vec.Vec types.ActsEntry)) (us : alloc.vec.Vec types.Uid) (items : alloc.vec.Vec tree.Item) :
    full_path.live_in envs sa us items ⦃ _ => True ⦄ := by
  unfold full_path.live_in; tot4
attribute [step] full_path_live_in_spec

theorem full_path_class_actions_loop_spec (gs : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec types.Uid))) (out : alloc.vec.Vec (alloc.vec.Vec types.Uid)) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ gs.val.length) :
    full_path.class_actions_loop gs out i ⦃ r => r.val.length ≤ out.val.length + (gs.val.length - i.val) ⦄ := by
  have := vec_len_le gs
  ltot gs i full_path.class_actions_loop.eq_1 out
attribute [step] full_path_class_actions_loop_spec

theorem full_path_class_actions_spec (gs : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec types.Uid))) :
    full_path.class_actions gs ⦃ _ => True ⦄ := by
  unfold full_path.class_actions; tot4
attribute [step] full_path_class_actions_spec

theorem full_path_holds_positions_loop_spec (shared : alloc.vec.Vec types.ActsEntry) (a : types.Uid) (items : alloc.vec.Vec tree.Item) (out : alloc.vec.Vec Std.Usize) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ items.val.length) :
    full_path.holds_positions_loop shared a items out i ⦃ r => r.val.length ≤ out.val.length + (items.val.length - i.val) ⦄ := by
  have := vec_len_le items
  ltot items i full_path.holds_positions_loop.eq_1 out
attribute [step] full_path_holds_positions_loop_spec

theorem full_path_holds_positions_spec (shared : alloc.vec.Vec types.ActsEntry) (a : types.Uid) (items : alloc.vec.Vec tree.Item) :
    full_path.holds_positions shared a items ⦃ _ => True ⦄ := by
  unfold full_path.holds_positions; tot4
attribute [step] full_path_holds_positions_spec

theorem full_path_may_hold_positions_loop_spec (envs : alloc.vec.Vec types.Env) (a : types.Uid) (items : alloc.vec.Vec tree.Item) (out : alloc.vec.Vec Std.Usize) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ items.val.length) :
    full_path.may_hold_positions_loop envs a items out i ⦃ r => r.val.length ≤ out.val.length + (items.val.length - i.val) ⦄ := by
  have := vec_len_le items
  ltot items i full_path.may_hold_positions_loop.eq_1 out
attribute [step] full_path_may_hold_positions_loop_spec

theorem full_path_may_hold_positions_spec (envs : alloc.vec.Vec types.Env) (a : types.Uid) (items : alloc.vec.Vec tree.Item) :
    full_path.may_hold_positions envs a items ⦃ _ => True ⦄ := by
  unfold full_path.may_hold_positions; tot4
attribute [step] full_path_may_hold_positions_spec

theorem full_path_action_key_spec (envs : alloc.vec.Vec types.Env) (sa : Option (alloc.vec.Vec types.ActsEntry)) (a : types.Uid) (items : alloc.vec.Vec tree.Item) :
    full_path.action_key envs sa a items ⦃ _ => True ⦄ := by
  unfold full_path.action_key; tot4
attribute [step] full_path_action_key_spec

theorem full_path_action_keys_loop_spec (envs : alloc.vec.Vec types.Env) (sa : Option (alloc.vec.Vec types.ActsEntry)) (acts : alloc.vec.Vec types.Uid) (items : alloc.vec.Vec tree.Item) (out : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ acts.val.length) :
    full_path.action_keys_loop envs sa acts items out i ⦃ r => r.val.length ≤ out.val.length + (acts.val.length - i.val) ⦄ := by
  have := vec_len_le acts
  ltot acts i full_path.action_keys_loop.eq_1 out
attribute [step] full_path_action_keys_loop_spec

theorem full_path_action_keys_spec (envs : alloc.vec.Vec types.Env) (sa : Option (alloc.vec.Vec types.ActsEntry)) (acts : alloc.vec.Vec types.Uid) (items : alloc.vec.Vec tree.Item) :
    full_path.action_keys envs sa acts items ⦃ _ => True ⦄ := by
  unfold full_path.action_keys; tot4
attribute [step] full_path_action_keys_spec

theorem full_path_ClassSize_Insts_Cedarc_kernelIrhelpSizeOfPairVecUsizeVecUid_dup_spec (self : full_path.ClassSize) (x : ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec types.Uid))) :
    full_path.ClassSize.Insts.Cedarc_kernelIrhelpSizeOfPairVecUsizeVecUid.dup self x ⦃ _ => True ⦄ := by
  obtain ⟨_, _⟩ := x
  unfold full_path.ClassSize.Insts.Cedarc_kernelIrhelpSizeOfPairVecUsizeVecUid.dup; tot4
attribute [step] full_path_ClassSize_Insts_Cedarc_kernelIrhelpSizeOfPairVecUsizeVecUid_dup_spec

theorem full_path_ClassSize_Insts_Cedarc_kernelIrhelpSizeOfPairVecUsizeVecUid_size_spec (self : full_path.ClassSize) (x : ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec types.Uid))) :
    full_path.ClassSize.Insts.Cedarc_kernelIrhelpSizeOfPairVecUsizeVecUid.size self x ⦃ _ => True ⦄ := by
  obtain ⟨_, _⟩ := x
  unfold full_path.ClassSize.Insts.Cedarc_kernelIrhelpSizeOfPairVecUsizeVecUid.size; tot4
attribute [step] full_path_ClassSize_Insts_Cedarc_kernelIrhelpSizeOfPairVecUsizeVecUid_size_spec

theorem full_path_ActionClass_Insts_Cedarc_kernelIrhelpClassVecUsizeUid_dup_spec (self : full_path.ActionClass) (x : types.Uid) :
    full_path.ActionClass.Insts.Cedarc_kernelIrhelpClassVecUsizeUid.dup self x ⦃ _ => True ⦄ := by
  unfold full_path.ActionClass.Insts.Cedarc_kernelIrhelpClassVecUsizeUid.dup; tot4
attribute [step] full_path_ActionClass_Insts_Cedarc_kernelIrhelpClassVecUsizeUid_dup_spec

theorem full_path_ActionClass_Insts_Cedarc_kernelIrhelpClassVecUsizeUid_dup_key_spec (self : full_path.ActionClass) (k : alloc.vec.Vec Std.Usize) :
    full_path.ActionClass.Insts.Cedarc_kernelIrhelpClassVecUsizeUid.dup_key self k ⦃ _ => True ⦄ := by
  unfold full_path.ActionClass.Insts.Cedarc_kernelIrhelpClassVecUsizeUid.dup_key; tot4
attribute [step] full_path_ActionClass_Insts_Cedarc_kernelIrhelpClassVecUsizeUid_dup_key_spec

theorem full_path_positions_eq_loop_spec (a : alloc.vec.Vec Std.Usize) (b : alloc.vec.Vec Std.Usize) (i : Std.Usize) (hi : i.val ≤ a.val.length) (hab : a.val.length = b.val.length) :
    full_path.positions_eq_loop a b i ⦃ _ => True ⦄ := by
  have := vec_len_le a
  ltot a i full_path.positions_eq_loop.eq_1
attribute [step] full_path_positions_eq_loop_spec

theorem full_path_positions_eq_spec (a : alloc.vec.Vec Std.Usize) (b : alloc.vec.Vec Std.Usize) :
    full_path.positions_eq a b ⦃ _ => True ⦄ := by
  unfold full_path.positions_eq; tot4
attribute [step] full_path_positions_eq_spec

theorem full_path_ActionClass_Insts_Cedarc_kernelIrhelpClassVecUsizeUid_key_eq_spec (self : full_path.ActionClass) (a : alloc.vec.Vec Std.Usize) (b : alloc.vec.Vec Std.Usize) :
    full_path.ActionClass.Insts.Cedarc_kernelIrhelpClassVecUsizeUid.key_eq self a b ⦃ _ => True ⦄ := by
  unfold full_path.ActionClass.Insts.Cedarc_kernelIrhelpClassVecUsizeUid.key_eq; tot4
attribute [step] full_path_ActionClass_Insts_Cedarc_kernelIrhelpClassVecUsizeUid_key_eq_spec

theorem full_path_action_classes_sa_spec (envs : alloc.vec.Vec types.Env) (sa : Option (alloc.vec.Vec types.ActsEntry)) (items : alloc.vec.Vec tree.Item) :
    full_path.action_classes_sa envs sa items ⦃ _ => True ⦄ := by
  have hg := fun (keys : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (xs : alloc.vec.Vec types.Uid) =>
    irhelp_group_by_key_spec full_path.ActionClass.Insts.Cedarc_kernelIrhelpClassVecUsizeUid () keys xs
      (fun a b x => full_path_ActionClass_Insts_Cedarc_kernelIrhelpClassVecUsizeUid_key_eq_spec x a b)
      (fun a x => full_path_ActionClass_Insts_Cedarc_kernelIrhelpClassVecUsizeUid_dup_key_spec x a)
      (fun a x => full_path_ActionClass_Insts_Cedarc_kernelIrhelpClassVecUsizeUid_dup_spec x a)
  have hl := fun (xs : alloc.vec.Vec (alloc.vec.Vec Std.Usize × alloc.vec.Vec types.Uid)) =>
    irhelp_largest_last_spec full_path.ClassSize.Insts.Cedarc_kernelIrhelpSizeOfPairVecUsizeVecUid () xs
      (fun a x => full_path_ClassSize_Insts_Cedarc_kernelIrhelpSizeOfPairVecUsizeVecUid_size_spec x a)
      (fun a x => full_path_ClassSize_Insts_Cedarc_kernelIrhelpSizeOfPairVecUsizeVecUid_dup_spec x a)
  unfold full_path.action_classes_sa; tot4
attribute [step] full_path_action_classes_sa_spec


end CedarcProofs.CF
