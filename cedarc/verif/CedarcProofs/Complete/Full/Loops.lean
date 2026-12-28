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
import CedarcProofs.Complete.Defs
import CedarcProofs.RustCompilerTotalitySchema
import CedarcProofs.TotalTyping
import CedarcProofs.Total.ArtifactH

/-!
# Totality of the helpers of the dispatch tree

Totality of the loops of `irhelp.rs` that the full and decision paths call. Each loop pushes at
most one element per iteration onto a vector that starts empty, so it needs no bound beyond the
length of its argument. The exception is `group_by_key`, which pushes onto the vectors of its
groups; the bound there is that every group, and the vector of groups, is no longer than the
number of iterations done.
-/

open Aeneas Aeneas.Std Result
namespace CedarcProofs.CF
open CedarcProofs cedarc_kernel

/-- `induction` on the iterations left of a loop over `v` from `i`, then `tot3` on both cases. -/
macro "tot4" : tactic => `(tactic| ((repeat' (first | step | split | simp only [WP.spec_ok])) <;> (try simp_all) <;> (try omega) <;> (try scalar_tac)))

/-- `ltot` for a loop that counts `i` down to `0`. -/
macro "rtot" i:ident eq:ident xs:ident* : tactic => `(tactic| (
  induction hm : ($i).val generalizing $i:ident $xs:ident* with
  | zero =>
    rw [$eq:ident]
    have : ¬ ($i > 0#usize) := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ k ih => rw [$eq:ident]; tot4))

macro "ltot" v:term:max i:ident eq:ident xs:ident* : tactic => `(tactic| (
  induction hm : ($v).val.length - ($i).val generalizing $i:ident $xs:ident* with
  | zero => rw [$eq:ident]; split <;> (try (exfalso; simp_all; scalar_tac)) <;> tot3
  | succ k ih => rw [$eq:ident]; tot4))

theorem spec_of_exists {α} {m : Result α} (h : ∃ r, m = ok r) : m ⦃ _ => True ⦄ := by
  obtain ⟨r, rfl⟩ := h; simp

@[step] theorem clone_scope_spec' (x : types.Scope) : clone.clone_scope x ⦃ r => r = x ⦄ := by
  rw [clone_scope_total]; simp
@[step] theorem clone_effect_spec' (x : types.Effect) : clone.clone_effect x ⦃ r => r = x ⦄ := by
  rw [clone_effect_total]; simp
@[step] theorem clone_conditions_spec' (x : alloc.vec.Vec types.Condition) : clone.clone_conditions x ⦃ r => r = x ⦄ := by
  rw [clone_conditions_total]; simp
@[step] theorem clone_uids_spec' (x : alloc.vec.Vec types.Uid) : clone.clone_uids x ⦃ r => r = x ⦄ := by
  rw [clone_uids_total]; simp

@[step] theorem take_code_spec (cs : alloc.vec.Vec ir.Code) (i : Usize) (h : i.val < cs.val.length) :
    irhelp.take_code cs i ⦃ _ cs1 => cs1.val.length = cs.val.length ⦄ := by
  unfold irhelp.take_code; tot4

@[step] theorem take_code_in_spec {A : Type} (cs : alloc.vec.Vec (A × ir.Code)) (i : Usize)
    (h : i.val < cs.val.length) :
    irhelp.take_code_in cs i ⦃ _ cs1 => cs1.val.length = cs.val.length ⦄ := by
  unfold irhelp.take_code_in; tot4

/-- `r` is `Ok v` for a `v` with `P v`. -/
def OkP {α E : Type} (P : α → Prop) : core.result.Result α E → Prop
  | .Ok v => P v
  | .Err _ => False

@[simp] theorem okP_ok {α E : Type} (P : α → Prop) (v : α) :
    OkP (E := E) P (.Ok v) = P v := rfl
@[simp] theorem okP_err {α E : Type} (P : α → Prop) (e : E) :
    OkP (α := α) P (.Err e) = False := rfl

theorem okP_exists {α E : Type} {P : α → Prop} {m : Result (core.result.Result α E)}
    (h : m ⦃ r => OkP P r ⦄) : ∃ v, m = ok (.Ok v) ∧ P v := by
  obtain ⟨r, hr, hp⟩ := spec_ok_exists h
  cases r with
  | Ok v => exact ⟨v, hr, hp⟩
  | Err e => simp at hp

theorem action_holds_scope_holds_spec (acts : alloc.vec.Vec types.ActsEntry) (a : types.Uid) (s : types.Scope) :
    action_holds.scope_holds acts a s ⦃ _ => True ⦄ := by
  unfold action_holds.scope_holds; tot4
attribute [step] action_holds_scope_holds_spec

theorem action_holds_action_holds_spec (acts : alloc.vec.Vec types.ActsEntry) (a : types.Uid) (s : types.ActionScope) :
    action_holds.action_holds acts a s ⦃ _ => True ⦄ := by
  unfold action_holds.action_holds; tot4
attribute [step] action_holds_action_holds_spec

theorem action_holds_may_hold_loop_spec (envs : alloc.vec.Vec types.Env) (a : types.Uid) (p : types.Policy) (i : Std.Usize) (hi : i.val ≤ envs.val.length) :
    action_holds.may_hold_loop envs a p i ⦃ _ => True ⦄ := by
  have := vec_len_le envs
  ltot envs i action_holds.may_hold_loop.eq_1
attribute [step] action_holds_may_hold_loop_spec

theorem action_holds_may_hold_spec (envs : alloc.vec.Vec types.Env) (a : types.Uid) (p : types.Policy) :
    action_holds.may_hold envs a p ⦃ _ => True ⦄ := by
  unfold action_holds.may_hold; tot4
attribute [step] action_holds_may_hold_spec

theorem action_holds_has_action_loop_spec (envs : alloc.vec.Vec types.Env) (a : types.Uid) (i : Std.Usize) (hi : i.val ≤ envs.val.length) :
    action_holds.has_action_loop envs a i ⦃ _ => True ⦄ := by
  have := vec_len_le envs
  ltot envs i action_holds.has_action_loop.eq_1
attribute [step] action_holds_has_action_loop_spec

theorem action_holds_has_action_spec (envs : alloc.vec.Vec types.Env) (a : types.Uid) :
    action_holds.has_action envs a ⦃ _ => True ⦄ := by
  unfold action_holds.has_action; tot4
attribute [step] action_holds_has_action_spec

theorem action_holds_must_hold_loop_spec (envs : alloc.vec.Vec types.Env) (a : types.Uid) (p : types.Policy) (i : Std.Usize) (hi : i.val ≤ envs.val.length) :
    action_holds.must_hold_loop envs a p i ⦃ _ => True ⦄ := by
  have := vec_len_le envs
  ltot envs i action_holds.must_hold_loop.eq_1
attribute [step] action_holds_must_hold_loop_spec

theorem action_holds_must_hold_spec (envs : alloc.vec.Vec types.Env) (a : types.Uid) (p : types.Policy) :
    action_holds.must_hold envs a p ⦃ _ => True ⦄ := by
  unfold action_holds.must_hold; tot4
attribute [step] action_holds_must_hold_spec

theorem compiler_add_nat_spec (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    compiler.add_nat a b ⦃ r => OkP (fun m => m.val = a.val + b.val) r ⦄ := by
  unfold compiler.add_nat
  have := Usize.checked_add_bv_spec a b
  cases hc : Usize.checked_add a b <;> simp_all [lift]
  omega
attribute [step] compiler_add_nat_spec

theorem compiler_ann_is_spec (b : Bool) (a : types.Ann) :
    compiler.ann_is b a ⦃ _ => True ⦄ := by
  unfold compiler.ann_is; tot4
attribute [step] compiler_ann_is_spec

theorem compiler_all_ann_is_loop_spec (b : Bool) (xs : alloc.vec.Vec types.Ann) (i : Std.Usize) (hi : i.val ≤ xs.val.length) :
    compiler.all_ann_is_loop b xs i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  ltot xs i compiler.all_ann_is_loop.eq_1
attribute [step] compiler_all_ann_is_loop_spec

theorem compiler_all_ann_is_spec (b : Bool) (xs : alloc.vec.Vec types.Ann) :
    compiler.all_ann_is b xs ⦃ _ => True ⦄ := by
  unfold compiler.all_ann_is; tot4
attribute [step] compiler_all_ann_is_spec

theorem compiler_anns_spec (m : types.MTypedExpr) :
    compiler.anns m ⦃ _ => True ⦄ := by
  unfold compiler.anns; tot4
attribute [step] compiler_anns_spec

theorem compiler_fold_b_spec (m : types.MTypedExpr) :
    compiler.fold_b m ⦃ _ => True ⦄ := by
  unfold compiler.fold_b; tot4
attribute [step] compiler_fold_b_spec

theorem compiler_fold_b_is_spec (m : types.MTypedExpr) (b : Bool) :
    compiler.fold_b_is m b ⦃ _ => True ⦄ := by
  unfold compiler.fold_b_is; tot4
attribute [step] compiler_fold_b_is_spec

theorem compiler_is_true_spec (m : types.MTypedExpr) :
    compiler.is_true m ⦃ _ => True ⦄ := by
  unfold compiler.is_true; tot4
attribute [step] compiler_is_true_spec

theorem tree_dummy_pm_spec  :
    tree.dummy_pm  ⦃ _ => True ⦄ := by
  unfold tree.dummy_pm; tot4
attribute [step] tree_dummy_pm_spec

theorem tree_take_pm_spec (ps : alloc.vec.Vec (types.Policy × types.MTypedExpr)) (i : Std.Usize)
    (h : i.val < ps.val.length) : tree.take_pm ps i ⦃ _ ps1 => ps1.val.length = ps.val.length ⦄ := by
  unfold tree.take_pm; tot4
attribute [step] tree_take_pm_spec

theorem tree_index_loop0_spec (k : Std.Usize) (ps : alloc.vec.Vec (types.Policy × types.MTypedExpr)) (out : alloc.vec.Vec tree.Item) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ ps.val.length) (hk : k.val + ps.val.length ≤ Usize.max + 1) :
    tree.index_loop0 k ps out i ⦃ r => r.val.length ≤ out.val.length + (ps.val.length - i.val) ⦄ := by
  have := vec_len_le ps
  ltot ps i tree.index_loop0.eq_1 out ps
attribute [step] tree_index_loop0_spec

theorem tree_index_loop1_spec (k : Std.Usize) (ps : alloc.vec.Vec (types.Policy × types.MTypedExpr)) (out : alloc.vec.Vec tree.Item) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ ps.val.length) (hk : k.val + ps.val.length ≤ Usize.max + 1) :
    tree.index_loop1 k ps out i ⦃ r => r.val.length ≤ out.val.length + (ps.val.length - i.val) ⦄ := by
  have := vec_len_le ps
  ltot ps i tree.index_loop1.eq_1 out ps
attribute [step] tree_index_loop1_spec

theorem structure_ann_safe_spec (a : types.Ann) :
    structure.ann_safe a ⦃ _ => True ⦄ := by
  unfold structure.ann_safe; tot4
attribute [step] structure_ann_safe_spec

theorem structure_safe_anns_loop_spec (xs : alloc.vec.Vec types.Ann) (i : Std.Usize) (hi : i.val ≤ xs.val.length) :
    structure.safe_anns_loop xs i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  ltot xs i structure.safe_anns_loop.eq_1
attribute [step] structure_safe_anns_loop_spec

theorem structure_safe_anns_spec (m : types.MTypedExpr) :
    structure.safe_anns m ⦃ _ => True ⦄ := by
  unfold structure.safe_anns; tot4
attribute [step] structure_safe_anns_spec

theorem tree_clone_item_spec (it : tree.Item) :
    tree.clone_item it ⦃ _ => True ⦄ := by
  unfold tree.clone_item; tot4
attribute [step] tree_clone_item_spec

theorem irhelp_type_chain_loop_spec (v : types.RequestVar) (cs : alloc.vec.Vec (types.Name × ir.Code)) (i : Std.Usize) (out : ir.Code) (hi : i.val ≤ cs.val.length) :
    irhelp.type_chain_loop v cs i out ⦃ _ => True ⦄ := by
  rtot i irhelp.type_chain_loop.eq_1 cs out
attribute [step] irhelp_type_chain_loop_spec

theorem irhelp_type_chain_spec (v : types.RequestVar) (cs : alloc.vec.Vec (types.Name × ir.Code)) :
    irhelp.type_chain v cs ⦃ _ => True ⦄ := by
  unfold irhelp.type_chain; tot4
attribute [step] irhelp_type_chain_spec

theorem irhelp_singleton_uid_spec (u : types.Uid) :
    irhelp.singleton_uid u ⦃ _ => True ⦄ := by
  unfold irhelp.singleton_uid; tot4
attribute [step] irhelp_singleton_uid_spec

theorem irhelp_uid_chain_loop_spec (v : types.RequestVar) (gs : alloc.vec.Vec (types.Uid × ir.Code)) (out : ir.Code) (i : Std.Usize) (hi : i.val ≤ gs.val.length) :
    irhelp.uid_chain_loop v gs out i ⦃ _ => True ⦄ := by
  rtot i irhelp.uid_chain_loop.eq_1 gs out
attribute [step] irhelp_uid_chain_loop_spec

theorem irhelp_uid_chain_spec (v : types.RequestVar) (gs : alloc.vec.Vec (types.Uid × ir.Code)) :
    irhelp.uid_chain v gs ⦃ _ => True ⦄ := by
  unfold irhelp.uid_chain; tot4
attribute [step] irhelp_uid_chain_spec

theorem irhelp_dispatch_in_loop_spec (cs : alloc.vec.Vec ((alloc.vec.Vec types.Uid) × ir.Code)) (i : Std.Usize) (out : ir.Code) (hi : i.val ≤ cs.val.length) :
    irhelp.dispatch_in_loop cs i out ⦃ _ => True ⦄ := by
  rtot i irhelp.dispatch_in_loop.eq_1 cs out
attribute [step] irhelp_dispatch_in_loop_spec

theorem irhelp_dispatch_in_spec (cs : alloc.vec.Vec ((alloc.vec.Vec types.Uid) × ir.Code)) :
    irhelp.dispatch_in cs ⦃ _ => True ⦄ := by
  unfold irhelp.dispatch_in; tot4
attribute [step] irhelp_dispatch_in_spec

theorem irhelp_seqs_loop_spec (cs : alloc.vec.Vec ir.Code) (out : ir.Code) (i : Std.Usize) (hi : i.val ≤ cs.val.length) :
    irhelp.seqs_loop cs out i ⦃ _ => True ⦄ := by
  rtot i irhelp.seqs_loop.eq_1 cs out
attribute [step] irhelp_seqs_loop_spec

theorem irhelp_seqs_spec (cs : alloc.vec.Vec ir.Code) :
    irhelp.seqs cs ⦃ _ => True ⦄ := by
  unfold irhelp.seqs; tot4
attribute [step] irhelp_seqs_spec

theorem structure_stop_spec (allow : Bool) :
    structure.stop allow ⦃ _ => True ⦄ := by
  unfold structure.stop; tot4
attribute [step] structure_stop_spec

theorem structure_handled_stop_spec (allow : Bool) (m : types.MTypedExpr) (hcm : ∀ m, restrict.clone_mexpr m ⦃ _ => True ⦄) :
    structure.handled_stop allow m ⦃ _ => True ⦄ := by
  unfold structure.handled_stop; tot4
attribute [step] structure_handled_stop_spec

theorem structure_handled_res_spec (k : Std.Usize) (m : types.MTypedExpr) (hcm : ∀ m, restrict.clone_mexpr m ⦃ _ => True ⦄) :
    structure.handled_res k m ⦃ _ => True ⦄ := by
  unfold structure.handled_res; tot4
attribute [step] structure_handled_res_spec

theorem structure_apply_tail_spec (t : structure.Tail) (m : types.MTypedExpr) (hcm : ∀ m, restrict.clone_mexpr m ⦃ _ => True ⦄) :
    structure.apply_tail t m ⦃ _ => True ⦄ := by
  unfold structure.apply_tail; tot4
attribute [step] structure_apply_tail_spec

theorem structure_peel_spec (hcm : ∀ m, restrict.clone_mexpr m ⦃ _ => True ⦄)
    (t : «structure».Tail) (m : types.MTypedExpr) : «structure».peel t m ⦃ _ => True ⦄ := by
  rw [«structure».peel.eq_def]
  split <;> tot4
attribute [step] structure_peel_spec

theorem irhelp_envs_of_loop_spec (envs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid) (out : alloc.vec.Vec types.Env) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ envs.val.length) :
    irhelp.envs_of_loop envs us out i ⦃ r => r.val.length ≤ out.val.length + (envs.val.length - i.val) ⦄ := by
  have := vec_len_le envs
  ltot envs i irhelp.envs_of_loop.eq_1 out
attribute [step] irhelp_envs_of_loop_spec

theorem irhelp_envs_of_spec (envs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid) :
    irhelp.envs_of envs us ⦃ r => r.val.length ≤ envs.val.length ⦄ := by
  unfold irhelp.envs_of; tot4
attribute [step] irhelp_envs_of_spec

theorem structure_class_keep_loop_spec (envs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid) (out : alloc.vec.Vec Bool) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ envs.val.length) :
    structure.class_keep_loop envs us out i ⦃ r => r.val.length ≤ out.val.length + (envs.val.length - i.val) ⦄ := by
  have := vec_len_le envs
  ltot envs i structure.class_keep_loop.eq_1 out
attribute [step] structure_class_keep_loop_spec

theorem structure_class_keep_spec (envs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid) :
    structure.class_keep envs us ⦃ _ => True ⦄ := by
  unfold structure.class_keep; tot4
attribute [step] structure_class_keep_spec

theorem tree_somes_loop_spec (xs : alloc.vec.Vec (Option tree.Item)) (out : alloc.vec.Vec tree.Item) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ xs.val.length) :
    tree.somes_loop xs out i ⦃ r => r.val.length ≤ out.val.length + (xs.val.length - i.val) ⦄ := by
  have := vec_len_le xs
  ltot xs i tree.somes_loop.eq_1 out
attribute [step] tree_somes_loop_spec

theorem tree_somes_spec (xs : alloc.vec.Vec (Option tree.Item)) :
    tree.somes xs ⦃ r => r.val.length ≤ xs.val.length ⦄ := by
  unfold tree.somes; tot4
attribute [step] tree_somes_spec

theorem irhelp_var_type_spec (v : types.RequestVar) (env : types.Env) :
    irhelp.var_type v env ⦃ _ => True ⦄ := by
  unfold irhelp.var_type; tot4
attribute [step] irhelp_var_type_spec

theorem tree_keep_of_type_loop_spec (v : types.RequestVar) (envs : alloc.vec.Vec types.Env) (t : types.Name) (out : alloc.vec.Vec Bool) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ envs.val.length) :
    tree.keep_of_type_loop v envs t out i ⦃ r => r.val.length ≤ out.val.length + (envs.val.length - i.val) ⦄ := by
  have := vec_len_le envs
  ltot envs i tree.keep_of_type_loop.eq_1 out
attribute [step] tree_keep_of_type_loop_spec

theorem tree_keep_of_type_spec (v : types.RequestVar) (envs : alloc.vec.Vec types.Env) (t : types.Name) :
    tree.keep_of_type v envs t ⦃ _ => True ⦄ := by
  unfold tree.keep_of_type; tot4
attribute [step] tree_keep_of_type_spec

theorem irhelp_clone_envs_loop_spec (envs : alloc.vec.Vec types.Env) (out : alloc.vec.Vec types.Env) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ envs.val.length) :
    irhelp.clone_envs_loop envs out i ⦃ r => r.val.length ≤ out.val.length + (envs.val.length - i.val) ⦄ := by
  have := vec_len_le envs
  ltot envs i irhelp.clone_envs_loop.eq_1 out
attribute [step] irhelp_clone_envs_loop_spec

theorem irhelp_clone_envs_spec (envs : alloc.vec.Vec types.Env) :
    irhelp.clone_envs envs ⦃ _ => True ⦄ := by
  unfold irhelp.clone_envs; tot4
attribute [step] irhelp_clone_envs_spec

theorem irhelp_envs_of_type_loop_spec (v : types.RequestVar) (envs : alloc.vec.Vec types.Env) (t : types.Name) (out : alloc.vec.Vec types.Env) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ envs.val.length) :
    irhelp.envs_of_type_loop v envs t out i ⦃ r => r.val.length ≤ out.val.length + (envs.val.length - i.val) ⦄ := by
  have := vec_len_le envs
  ltot envs i irhelp.envs_of_type_loop.eq_1 out
attribute [step] irhelp_envs_of_type_loop_spec

theorem irhelp_envs_of_type_spec (v : types.RequestVar) (envs : alloc.vec.Vec types.Env) (t : types.Name) :
    irhelp.envs_of_type v envs t ⦃ r => r.val.length ≤ envs.val.length ⦄ := by
  unfold irhelp.envs_of_type; tot4
attribute [step] irhelp_envs_of_type_spec

theorem irhelp_EnvGroupSize_Insts_Cedarc_kernelIrhelpSizeOfPairNameVecEnv_dup_spec (self : irhelp.EnvGroupSize) (x : (types.Name × (alloc.vec.Vec types.Env))) :
    irhelp.EnvGroupSize.Insts.Cedarc_kernelIrhelpSizeOfPairNameVecEnv.dup self x ⦃ _ => True ⦄ := by
  obtain ⟨_, _⟩ := x
  unfold irhelp.EnvGroupSize.Insts.Cedarc_kernelIrhelpSizeOfPairNameVecEnv.dup; tot4
attribute [step] irhelp_EnvGroupSize_Insts_Cedarc_kernelIrhelpSizeOfPairNameVecEnv_dup_spec

theorem irhelp_EnvGroupSize_Insts_Cedarc_kernelIrhelpSizeOfPairNameVecEnv_size_spec (self : irhelp.EnvGroupSize) (x : (types.Name × (alloc.vec.Vec types.Env))) :
    irhelp.EnvGroupSize.Insts.Cedarc_kernelIrhelpSizeOfPairNameVecEnv.size self x ⦃ _ => True ⦄ := by
  obtain ⟨_, _⟩ := x
  unfold irhelp.EnvGroupSize.Insts.Cedarc_kernelIrhelpSizeOfPairNameVecEnv.size; tot4
attribute [step] irhelp_EnvGroupSize_Insts_Cedarc_kernelIrhelpSizeOfPairNameVecEnv_size_spec

theorem irhelp_names_contain_loop_spec (ns : alloc.vec.Vec types.Name) (n : types.Name) (i : Std.Usize) (hi : i.val ≤ ns.val.length) :
    irhelp.names_contain_loop ns n i ⦃ _ => True ⦄ := by
  have := vec_len_le ns
  ltot ns i irhelp.names_contain_loop.eq_1
attribute [step] irhelp_names_contain_loop_spec

theorem irhelp_names_contain_spec (ns : alloc.vec.Vec types.Name) (n : types.Name) :
    irhelp.names_contain ns n ⦃ _ => True ⦄ := by
  unfold irhelp.names_contain; tot4
attribute [step] irhelp_names_contain_spec

theorem irhelp_erase_dups_names_loop_spec (ns : alloc.vec.Vec types.Name) (out : alloc.vec.Vec types.Name) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ ns.val.length) :
    irhelp.erase_dups_names_loop ns out i ⦃ r => r.val.length ≤ out.val.length + (ns.val.length - i.val) ⦄ := by
  have := vec_len_le ns
  ltot ns i irhelp.erase_dups_names_loop.eq_1 out
attribute [step] irhelp_erase_dups_names_loop_spec

theorem irhelp_erase_dups_names_spec (ns : alloc.vec.Vec types.Name) :
    irhelp.erase_dups_names ns ⦃ r => r.val.length ≤ ns.val.length ⦄ := by
  unfold irhelp.erase_dups_names; tot4
attribute [step] irhelp_erase_dups_names_spec

theorem irhelp_largest_last_loop_spec {T : Type} {S : Type} (SizeOfInst : irhelp.SizeOf S T) (s : S) (xs : alloc.vec.Vec T) (out : alloc.vec.Vec T) (cur : Std.Usize) (j : Std.Usize) (hs_SizeOfInst : ∀ a x, SizeOfInst.size x a ⦃ _ => True ⦄) (hd_SizeOfInst : ∀ a x, SizeOfInst.dup x a ⦃ _ => True ⦄) (ho_out : out.val.length + 1 ≤ j.val) (hi : j.val ≤ xs.val.length)
    (hc : cur.val < j.val) :
    irhelp.largest_last_loop SizeOfInst s xs out cur j ⦃ r =>
      r.1.val.length = out.val.length + (xs.val.length - j.val) ∧ r.2.val < xs.val.length ⦄ := by
  have := vec_len_le xs
  ltot xs j irhelp.largest_last_loop.eq_1 out cur
attribute [step] irhelp_largest_last_loop_spec

theorem irhelp_largest_last_spec {T : Type} {S : Type} (SizeOfInst : irhelp.SizeOf S T) (s : S) (xs : alloc.vec.Vec T) (hs_SizeOfInst : ∀ a x, SizeOfInst.size x a ⦃ _ => True ⦄) (hd_SizeOfInst : ∀ a x, SizeOfInst.dup x a ⦃ _ => True ⦄) :
    irhelp.largest_last SizeOfInst s xs ⦃ r => r.val.length = xs.val.length ⦄ := by
  unfold irhelp.largest_last
  dsimp only
  split
  · rename_i h
    have : xs.val.length = 0 := by have := congrArg UScalar.val h; simpa using this
    simp [this]
  · tot4
attribute [step] irhelp_largest_last_spec

@[step] theorem largest_last_env_group_spec (s : irhelp.EnvGroupSize)
    (xs : alloc.vec.Vec (types.Name × alloc.vec.Vec types.Env)) :
    irhelp.largest_last irhelp.EnvGroupSize.Insts.Cedarc_kernelIrhelpSizeOfPairNameVecEnv s xs
      ⦃ r => r.val.length = xs.val.length ⦄ :=
  irhelp_largest_last_spec _ s xs
    (fun a x => irhelp_EnvGroupSize_Insts_Cedarc_kernelIrhelpSizeOfPairNameVecEnv_size_spec x a)
    (fun a x => irhelp_EnvGroupSize_Insts_Cedarc_kernelIrhelpSizeOfPairNameVecEnv_dup_spec x a)

theorem irhelp_groups_of_loop0_spec (v : types.RequestVar) (envs : alloc.vec.Vec types.Env) (tys : alloc.vec.Vec types.Name) (i : Std.Usize) (ho_tys : tys.val.length ≤ i.val) (hi : i.val ≤ envs.val.length) :
    irhelp.groups_of_loop0 v envs tys i ⦃ r => r.val.length ≤ tys.val.length + (envs.val.length - i.val) ⦄ := by
  have := vec_len_le envs
  ltot envs i irhelp.groups_of_loop0.eq_1 tys
attribute [step] irhelp_groups_of_loop0_spec

theorem irhelp_groups_of_loop1_spec (v : types.RequestVar) (envs : alloc.vec.Vec types.Env) (ts : alloc.vec.Vec types.Name) (gs : alloc.vec.Vec (types.Name × (alloc.vec.Vec types.Env))) (j : Std.Usize) (ho_gs : gs.val.length ≤ j.val) (hi : j.val ≤ ts.val.length) :
    irhelp.groups_of_loop1 v envs ts gs j ⦃ r => r.val.length ≤ gs.val.length + (ts.val.length - j.val) ⦄ := by
  have := vec_len_le ts
  ltot ts j irhelp.groups_of_loop1.eq_1 gs
attribute [step] irhelp_groups_of_loop1_spec

theorem irhelp_groups_of_spec (v : types.RequestVar) (envs : alloc.vec.Vec types.Env) :
    irhelp.groups_of v envs ⦃ _ => True ⦄ := by
  unfold irhelp.groups_of; tot4
attribute [step] irhelp_groups_of_spec

theorem irhelp_split_vars_spec  :
    irhelp.split_vars  ⦃ _ => True ⦄ := by
  unfold irhelp.split_vars; tot4
attribute [step] irhelp_split_vars_spec

theorem irhelp_erase_dups_uids_loop_spec (us : alloc.vec.Vec types.Uid) (out : alloc.vec.Vec types.Uid) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ us.val.length) :
    irhelp.erase_dups_uids_loop us out i ⦃ r => r.val.length ≤ out.val.length + (us.val.length - i.val) ⦄ := by
  have := vec_len_le us
  ltot us i irhelp.erase_dups_uids_loop.eq_1 out
attribute [step] irhelp_erase_dups_uids_loop_spec

theorem irhelp_erase_dups_uids_spec (us : alloc.vec.Vec types.Uid) :
    irhelp.erase_dups_uids us ⦃ r => r.val.length ≤ us.val.length ⦄ := by
  unfold irhelp.erase_dups_uids; tot4
attribute [step] irhelp_erase_dups_uids_spec

theorem irhelp_pin_vars_spec  :
    irhelp.pin_vars  ⦃ _ => True ⦄ := by
  unfold irhelp.pin_vars; tot4
attribute [step] irhelp_pin_vars_spec

theorem irhelp_find_class_loop_spec {K : Type} {A : Type} {C : Type} (ClassInst : irhelp.Class C K A) (c : C) (k : K) (gs : alloc.vec.Vec (K × (alloc.vec.Vec A))) (j : Std.Usize) (hk_ClassInst : ∀ a b x, ClassInst.key_eq x a b ⦃ _ => True ⦄) (hi : j.val ≤ gs.val.length) :
    irhelp.find_class_loop ClassInst c k gs j ⦃ r => ∀ x, r = some x → x.val < gs.val.length ⦄ := by
  have := vec_len_le gs
  ltot gs j irhelp.find_class_loop.eq_1
attribute [step] irhelp_find_class_loop_spec

theorem irhelp_find_class_spec {K : Type} {A : Type} {C : Type} (ClassInst : irhelp.Class C K A) (c : C) (k : K) (gs : alloc.vec.Vec (K × (alloc.vec.Vec A))) (hk_ClassInst : ∀ a b x, ClassInst.key_eq x a b ⦃ _ => True ⦄) :
    irhelp.find_class ClassInst c k gs ⦃ r => ∀ x, r = some x → x.val < gs.val.length ⦄ := by
  unfold irhelp.find_class; tot4
attribute [step] irhelp_find_class_spec

theorem irhelp_add_to_class_spec {K : Type} {A : Type} {C : Type} (ClassInst : irhelp.Class C K A) (c : C) (k : K) (x : A) (gs : alloc.vec.Vec (K × (alloc.vec.Vec A))) (hk_ClassInst : ∀ a b x, ClassInst.key_eq x a b ⦃ _ => True ⦄)
    (N : Nat) (hN : N < Usize.max) (hl : gs.val.length ≤ N) (hg : ∀ g ∈ gs.val, g.2.val.length ≤ N) :
    irhelp.add_to_class ClassInst c k x gs ⦃ r => r.val.length ≤ N + 1 ∧ ∀ g ∈ r.val, g.2.val.length ≤ N + 1 ⦄ := by
  unfold irhelp.add_to_class
  obtain ⟨o, ho, hoo⟩ := spec_ok_exists (irhelp_find_class_spec ClassInst c k gs hk_ClassInst)
  rw [ho, Std.bind_ok]
  cases o with
  | none =>
    obtain ⟨xs, hxs, exs⟩ := push_ok (alloc.vec.Vec.new A) x (by simp; omega)
    rw [hxs, Std.bind_ok]
    obtain ⟨r, hr, er⟩ := push_ok gs (k, xs) (by omega)
    rw [hr]; simp only [WP.spec_ok]
    refine ⟨by rw [er]; simp; omega, fun g hm => ?_⟩
    rw [er] at hm
    rcases List.mem_append.1 hm with h | h
    · have := hg g h; omega
    · simp at h; subst h; simp [exs]
  | some j =>
    have hj : j.val < gs.val.length := hoo j rfl
    have hgj := hg _ (List.getElem_mem hj)
    simp only
    step*
    subst index_mut_back_post
    refine ⟨by simp; omega, fun g hm => ?_⟩
    simp only [alloc.vec.Vec.set_val_eq] at hm
    rcases List.mem_or_eq_of_mem_set hm with h | h
    · have := hg g h; omega
    · subst h; rw [← t_post] at hgj; simp [v1_post]; simp at hgj; omega
attribute [step] irhelp_add_to_class_spec

theorem irhelp_group_by_key_loop_spec {K : Type} {A : Type} {C : Type} (ClassInst : irhelp.Class C K A) (c : C) (keys : alloc.vec.Vec K) (xs : alloc.vec.Vec A) (gs : alloc.vec.Vec (K × (alloc.vec.Vec A))) (i : Std.Usize) (hk_ClassInst : ∀ a b x, ClassInst.key_eq x a b ⦃ _ => True ⦄) (hdk_ClassInst : ∀ a x, ClassInst.dup_key x a ⦃ _ => True ⦄) (hd_ClassInst : ∀ a x, ClassInst.dup x a ⦃ _ => True ⦄) (hi : i.val ≤ xs.val.length)
    (hl : gs.val.length ≤ i.val) (hg : ∀ g ∈ gs.val, g.2.val.length ≤ i.val) :
    irhelp.group_by_key_loop ClassInst c keys xs gs i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  induction hm : xs.val.length - i.val generalizing gs i with
  | zero =>
    rw [irhelp.group_by_key_loop.eq_1]
    split
    · exfalso; simp_all; scalar_tac
    · tot4
  | succ k ih =>
    rw [irhelp.group_by_key_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len xs := by scalar_tac
    have hlt' : i.val < xs.val.length := by scalar_tac
    simp only [hlt, ↓reduceIte]
    split
    · rename_i hk
      have hk' : i.val < keys.val.length := by scalar_tac
      rw [index_ok _ _ hk', Std.bind_ok]
      obtain ⟨t1, ht1, -⟩ := spec_ok_exists (hdk_ClassInst keys.val[i.val] c)
      rw [ht1, Std.bind_ok, index_ok _ _ hlt', Std.bind_ok]
      obtain ⟨t3, ht3, -⟩ := spec_ok_exists (hd_ClassInst xs.val[i.val] c)
      rw [ht3, Std.bind_ok]
      obtain ⟨gs1, hgs1, hl1, hg1⟩ := spec_ok_exists
        (irhelp_add_to_class_spec ClassInst c t1 t3 gs hk_ClassInst i.val (by scalar_tac) hl hg)
      rw [hgs1, Std.bind_ok]
      obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by scalar_tac)
      rw [hi3, Std.bind_ok]
      exact ih gs1 i3 (by omega) (by omega) (fun g h => by have := hg1 g h; omega) (by omega)
    · simp
attribute [step] irhelp_group_by_key_loop_spec

theorem irhelp_group_by_key_spec {K : Type} {A : Type} {C : Type} (ClassInst : irhelp.Class C K A) (c : C) (keys : alloc.vec.Vec K) (xs : alloc.vec.Vec A) (hk_ClassInst : ∀ a b x, ClassInst.key_eq x a b ⦃ _ => True ⦄) (hdk_ClassInst : ∀ a x, ClassInst.dup_key x a ⦃ _ => True ⦄) (hd_ClassInst : ∀ a x, ClassInst.dup x a ⦃ _ => True ⦄) :
    irhelp.group_by_key ClassInst c keys xs ⦃ _ => True ⦄ := by
  unfold irhelp.group_by_key
  exact irhelp_group_by_key_loop_spec ClassInst c keys xs _ 0#usize hk_ClassInst hdk_ClassInst hd_ClassInst
    (by simp) (by simp) (by simp)
attribute [step] irhelp_group_by_key_spec

theorem irhelp_env_actions_loop_spec (envs : alloc.vec.Vec types.Env) (acts : alloc.vec.Vec types.Uid) (i : Std.Usize) (ho_acts : acts.val.length ≤ i.val) (hi : i.val ≤ envs.val.length) :
    irhelp.env_actions_loop envs acts i ⦃ r => r.val.length ≤ acts.val.length + (envs.val.length - i.val) ⦄ := by
  have := vec_len_le envs
  ltot envs i irhelp.env_actions_loop.eq_1 acts
attribute [step] irhelp_env_actions_loop_spec

theorem irhelp_env_actions_spec (envs : alloc.vec.Vec types.Env) :
    irhelp.env_actions envs ⦃ _ => True ⦄ := by
  unfold irhelp.env_actions; tot4
attribute [step] irhelp_env_actions_spec

theorem structure_drop_action_spec (p : types.Policy) :
    structure.drop_action p ⦃ _ => True ⦄ := by
  unfold structure.drop_action; tot4
attribute [step] structure_drop_action_spec

theorem structure_scope_only_spec (p : types.Policy) :
    structure.scope_only p ⦃ _ => True ⦄ := by
  unfold structure.scope_only; tot4
attribute [step] structure_scope_only_spec

theorem structure_needs_handler_spec (decided : Bool) (p : types.Policy) :
    structure.needs_handler decided p ⦃ _ => True ⦄ := by
  unfold structure.needs_handler; tot4
attribute [step] structure_needs_handler_spec

theorem structure_block_spec (decided : Bool) (it : tree.Item) (m : alloc.rc.Rc types.MTypedExpr) (hcm : ∀ m, restrict.clone_mexpr m ⦃ _ => True ⦄) :
    structure.block decided it m ⦃ _ => True ⦄ := by
  unfold structure.block; tot4
attribute [step] structure_block_spec

theorem structure_full_block_spec (it : tree.Item) (hcm : ∀ m, restrict.clone_mexpr m ⦃ _ => True ⦄) :
    structure.full_block it ⦃ _ => True ⦄ := by
  unfold structure.full_block; tot4
attribute [step] structure_full_block_spec

theorem structure_all_must_hold_loop_spec (envs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid) (p : types.Policy) (i : Std.Usize) (hi : i.val ≤ us.val.length) :
    structure.all_must_hold_loop envs us p i ⦃ _ => True ⦄ := by
  have := vec_len_le us
  ltot us i structure.all_must_hold_loop.eq_1
attribute [step] structure_all_must_hold_loop_spec

theorem structure_all_must_hold_spec (envs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid) (p : types.Policy) :
    structure.all_must_hold envs us p ⦃ _ => True ⦄ := by
  unfold structure.all_must_hold; tot4
attribute [step] structure_all_must_hold_spec

end CedarcProofs.CF
