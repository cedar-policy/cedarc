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
import CedarcProofs.Complete.Decision.Total
import CedarcProofs.Total.Load
import CedarcProofs.Total.Eq
import CedarcProofs.Total.Subst

/-!
# Totality of the loops of `decision_path.rs` without a size limit

Each function below returns on every argument. A loop pushes at most one value per element of a
vector it reads, so the vector it builds fits.
-/

open Aeneas Aeneas.Std Result
open cedarc_kernel

namespace CedarcProofs.Dec

/-- `induction` on the iterations left of a loop over `v` from `i` that also builds `out`, then
    `tot3` on both cases. -/
macro "loop_tot_out" v:term:max i:ident out:ident eq:ident : tactic => `(tactic| (
  induction hm : ($v).val.length - ($i).val generalizing $i:ident $out:ident with
  | zero => rw [$eq:ident]; split <;> (try (exfalso; simp_all; scalar_tac)) <;> tot3
  | succ k ih => rw [$eq:ident]; tot3))

@[step] theorem pick_spec (keep : alloc.vec.Vec Bool) (l : alloc.vec.Vec types.Ann) :
    restrict.pick keep l ⦃ _ => True ⦄ := by
  obtain ⟨r, hr⟩ := pick_total keep l; rw [hr, WP.spec_ok]; trivial

@[step] theorem restrict_spec (keep : alloc.vec.Vec Bool) (m : types.MTypedExpr) :
    restrict.restrict keep m ⦃ _ => True ⦄ := by
  obtain ⟨r, hr⟩ := restrict_total keep m; rw [hr, WP.spec_ok]; trivial

@[step] theorem clone_mexpr_spec (m : types.MTypedExpr) :
    restrict.clone_mexpr m ⦃ _ => True ⦄ := by
  obtain ⟨r, hr⟩ := clone_mexpr_total m; rw [hr, WP.spec_ok]; trivial

@[step] theorem anns_spec (m : types.MTypedExpr) : compiler.anns m ⦃ _ => True ⦄ := by
  unfold compiler.anns; cases m <;> simp [WP.spec_ok]

@[step] theorem ann_ff_spec (a : types.Ann) : structure.ann_ff a ⦃ _ => True ⦄ := by
  unfold structure.ann_ff; tot2

theorem all_ann_ff_loop_spec (xs : alloc.vec.Vec types.Ann) (i : Usize) :
    decision_path.all_ann_ff_loop xs i ⦃ _ => True ⦄ := by
  loop_tot xs i decision_path.all_ann_ff_loop.eq_1

@[step] theorem all_ann_ff_spec (xs : alloc.vec.Vec types.Ann) :
    decision_path.all_ann_ff xs ⦃ _ => True ⦄ := all_ann_ff_loop_spec _ _

@[step] theorem restrict_item_spec (keep : alloc.vec.Vec Bool) (it : tree.Item) :
    decision_path.restrict_item keep it ⦃ _ => True ⦄ := by
  unfold decision_path.restrict_item; tot2

theorem restrict_items_loop_spec (keep : alloc.vec.Vec Bool) (all : alloc.vec.Vec tree.Item)
    (out : alloc.vec.Vec tree.Item) (i : Usize) (ho : out.val.length ≤ i.val) :
    decision_path.restrict_items_loop keep all out i ⦃ _ => True ⦄ := by
  have := vec_len_le all
  loop_tot_out all i out decision_path.restrict_items_loop.eq_1

/-! ### Copies and lookups (helpers of the full and encoder parts, copied here) -/

@[step] theorem clone_item_spec (it : tree.Item) : tree.clone_item it ⦃ _ => True ⦄ := by
  unfold tree.clone_item; tot2

theorem clone_items_loop_spec (xs out : alloc.vec.Vec tree.Item) (i : Usize)
    (ho : out.val.length ≤ i.val) : tree.clone_items_loop xs out i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  loop_tot_out xs i out tree.clone_items_loop.eq_1

@[step] theorem clone_items_spec (xs : alloc.vec.Vec tree.Item) : tree.clone_items xs ⦃ _ => True ⦄ :=
  clone_items_loop_spec _ _ _ (by simp)

@[step] theorem clone_env_spec (e : types.Env) : clone.clone_env e ⦃ _ => True ⦄ := by
  unfold clone.clone_env; tot2

theorem clone_envs_loop_spec (xs out : alloc.vec.Vec types.Env) (i : Usize)
    (ho : out.val.length ≤ i.val) : irhelp.clone_envs_loop xs out i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  loop_tot_out xs i out irhelp.clone_envs_loop.eq_1

@[step] theorem clone_envs_spec (xs : alloc.vec.Vec types.Env) : irhelp.clone_envs xs ⦃ _ => True ⦄ :=
  clone_envs_loop_spec _ _ _ (by simp)

theorem envs_of_loop_spec (xs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid)
    (out : alloc.vec.Vec types.Env) (i : Usize)
    (ho : out.val.length ≤ i.val) : irhelp.envs_of_loop xs us out i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  loop_tot_out xs i out irhelp.envs_of_loop.eq_1

@[step] theorem envs_of_spec (xs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid) :
    irhelp.envs_of xs us ⦃ _ => True ⦄ :=
  envs_of_loop_spec _ _ _ _ (by simp)

theorem class_keep_loop_spec (xs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid)
    (out : alloc.vec.Vec Bool) (i : Usize)
    (ho : out.val.length ≤ i.val) : structure.class_keep_loop xs us out i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  loop_tot_out xs i out structure.class_keep_loop.eq_1

@[step] theorem class_keep_spec (xs : alloc.vec.Vec types.Env) (us : alloc.vec.Vec types.Uid) :
    structure.class_keep xs us ⦃ _ => True ⦄ :=
  class_keep_loop_spec _ _ _ _ (by simp)

@[step] theorem singleton_uid_spec (u : types.Uid) : irhelp.singleton_uid u ⦃ _ => True ⦄ := by
  unfold irhelp.singleton_uid; tot3

theorem env_actions_loop_spec (xs : alloc.vec.Vec types.Env) (out : alloc.vec.Vec types.Uid)
    (i : Usize) (ho : out.val.length ≤ i.val) :
    irhelp.env_actions_loop xs out i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  loop_tot_out xs i out irhelp.env_actions_loop.eq_1

theorem erase_dups_uids_loop_spec (xs out : alloc.vec.Vec types.Uid)
    (i : Usize) (ho : out.val.length ≤ i.val) :
    irhelp.erase_dups_uids_loop xs out i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  loop_tot_out xs i out irhelp.erase_dups_uids_loop.eq_1

@[step] theorem env_actions_spec (xs : alloc.vec.Vec types.Env) :
    irhelp.env_actions xs ⦃ _ => True ⦄ := by
  unfold irhelp.env_actions
  obtain ⟨a, ha, -⟩ := spec_ok_exists (env_actions_loop_spec xs (alloc.vec.Vec.new _) 0#usize (by simp))
  rw [ha, Std.bind_ok]
  exact erase_dups_uids_loop_spec _ _ _ (by simp)

@[step] theorem allow_of_spec (it : tree.Item) : structure.allow_of it ⦃ _ => True ⦄ := by
  unfold structure.allow_of; tot2

@[step] theorem ann_is_spec (b : Bool) (a : types.Ann) : compiler.ann_is b a ⦃ _ => True ⦄ := by
  unfold compiler.ann_is; tot2

theorem all_ann_is_loop_spec (b : Bool) (xs : alloc.vec.Vec types.Ann) (i : Usize) :
    compiler.all_ann_is_loop b xs i ⦃ _ => True ⦄ := by
  loop_tot xs i compiler.all_ann_is_loop.eq_1

@[step] theorem all_ann_is_spec (b : Bool) (xs : alloc.vec.Vec types.Ann) :
    compiler.all_ann_is b xs ⦃ _ => True ⦄ := all_ann_is_loop_spec _ _ _

theorem stops_loop_spec (xs : alloc.vec.Vec types.Ann) (i : Usize) :
    structure.stops_loop xs i ⦃ _ => True ⦄ := by
  loop_tot xs i structure.stops_loop.eq_1

@[step] theorem stops_spec (it : tree.Item) : structure.stops it ⦃ _ => True ⦄ := by
  unfold structure.stops
  step*
  exact stops_loop_spec _ _

theorem dead_everywhere_loop_spec (xs : alloc.vec.Vec types.Ann) (i : Usize) :
    compiler.dead_everywhere_loop xs i ⦃ _ => True ⦄ := by
  loop_tot xs i compiler.dead_everywhere_loop.eq_1

@[step] theorem dead_everywhere_spec (m : types.MTypedExpr) :
    compiler.dead_everywhere m ⦃ _ => True ⦄ := by
  unfold compiler.dead_everywhere
  step*
  exact dead_everywhere_loop_spec _ _

@[step] theorem split_vars_spec : irhelp.split_vars ⦃ r => r.val.length = 2 ⦄ := by
  unfold irhelp.split_vars; tot3

@[step] theorem pin_vars_spec : irhelp.pin_vars ⦃ r => r.val.length = 2 ⦄ := by
  unfold irhelp.pin_vars; tot3

theorem clone_positions_loop_spec (xs out : alloc.vec.Vec Usize) (i : Usize)
    (ho : out.val.length ≤ i.val) : full_path.clone_positions_loop xs out i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  loop_tot_out xs i out full_path.clone_positions_loop.eq_1

@[step] theorem clone_positions_spec (xs : alloc.vec.Vec Usize) :
    full_path.clone_positions xs ⦃ _ => True ⦄ :=
  clone_positions_loop_spec _ _ _ (by simp)

/-! ### Loops of `decision_path.rs` -/

theorem class_uids_loop_spec (g : alloc.vec.Vec (types.Uid × alloc.vec.Vec tree.Item))
    (out : alloc.vec.Vec types.Uid) (i : Usize)
    (ho : out.val.length ≤ i.val) : decision_path.class_uids_loop g out i ⦃ _ => True ⦄ := by
  have := vec_len_le g
  loop_tot_out g i out decision_path.class_uids_loop.eq_1

@[step] theorem class_uids_spec (g : alloc.vec.Vec (types.Uid × alloc.vec.Vec tree.Item)) :
    decision_path.class_uids g ⦃ _ => True ⦄ := class_uids_loop_spec _ _ _ (by simp)

@[step] theorem restrict_items_spec (keep : alloc.vec.Vec Bool) (all : alloc.vec.Vec tree.Item) :
    decision_path.restrict_items keep all ⦃ _ => True ⦄ := restrict_items_loop_spec _ _ _ _ (by simp)

@[step] theorem class_items_spec (envs : alloc.vec.Vec types.Env) (all : alloc.vec.Vec tree.Item)
    (g : alloc.vec.Vec (types.Uid × alloc.vec.Vec tree.Item)) :
    decision_path.class_items envs all g ⦃ _ => True ⦄ := by
  unfold decision_path.class_items
  dsimp only
  split
  · have : 0 < g.val.length := by simp_all; scalar_tac
    tot3
  · tot3

theorem per_action_loop_spec (envs : alloc.vec.Vec types.Env) (all : alloc.vec.Vec tree.Item)
    (acts : alloc.vec.Vec types.Uid) (out : alloc.vec.Vec (types.Uid × alloc.vec.Vec tree.Item))
    (i : Usize) (ho : out.val.length ≤ i.val) :
    decision_path.per_action_loop envs all acts out i ⦃ _ => True ⦄ := by
  have := vec_len_le acts
  loop_tot_out acts i out decision_path.per_action_loop.eq_1

@[step] theorem per_action_spec (envs : alloc.vec.Vec types.Env) (all : alloc.vec.Vec tree.Item) :
    decision_path.per_action envs all ⦃ _ => True ⦄ := by
  unfold decision_path.per_action
  step*
  exact per_action_loop_spec _ _ _ _ _ (by simp)

@[step] theorem prof_eq_spec (a b : Bool × Bool × Bool) : decision_path.prof_eq a b ⦃ _ => True ⦄ := by
  obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b
  unfold decision_path.prof_eq
  simp
  split_ifs <;> simp

theorem profs_eq_loop_spec (a b : alloc.vec.Vec (Bool × Bool × Bool)) (i : Usize)
    (hl : a.val.length = b.val.length) : decision_path.profs_eq_loop a b i ⦃ _ => True ⦄ := by
  loop_tot a i decision_path.profs_eq_loop.eq_1

@[step] theorem profs_eq_spec (a b : alloc.vec.Vec (Bool × Bool × Bool)) :
    decision_path.profs_eq a b ⦃ _ => True ⦄ := by
  unfold decision_path.profs_eq
  dsimp only
  split
  · simp
  · rename_i h; exact profs_eq_loop_spec _ _ _ (by simp_all)

@[step] theorem code_key_eq_spec (a b : Bool × alloc.vec.Vec (Bool × Bool × Bool)) :
    decision_path.code_key_eq a b ⦃ _ => True ⦄ := by
  obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b
  unfold decision_path.code_key_eq
  simp
  split_ifs <;> tot2

theorem clone_profs_loop_spec (xs out : alloc.vec.Vec (Bool × Bool × Bool)) (i : Usize)
    (ho : out.val.length ≤ i.val) : decision_path.clone_profs_loop xs out i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  loop_tot_out xs i out decision_path.clone_profs_loop.eq_1

@[step] theorem clone_profs_spec (xs : alloc.vec.Vec (Bool × Bool × Bool)) :
    decision_path.clone_profs xs ⦃ _ => True ⦄ := clone_profs_loop_spec _ _ _ (by simp)

theorem clone_class_key_loop_spec (xs out : alloc.vec.Vec (Usize × Bool × alloc.vec.Vec (Bool × Bool × Bool)))
    (i : Usize) (ho : out.val.length ≤ i.val) :
    decision_path.clone_class_key_loop xs out i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  loop_tot_out xs i out decision_path.clone_class_key_loop.eq_1

@[step] theorem clone_class_key_spec (xs : alloc.vec.Vec (Usize × Bool × alloc.vec.Vec (Bool × Bool × Bool))) :
    decision_path.clone_class_key xs ⦃ _ => True ⦄ := clone_class_key_loop_spec _ _ _ (by simp)

theorem class_key_eq_loop_spec (a b : alloc.vec.Vec (Usize × Bool × alloc.vec.Vec (Bool × Bool × Bool)))
    (i : Usize) (hl : a.val.length = b.val.length) :
    decision_path.class_key_eq_loop a b i ⦃ _ => True ⦄ := by
  induction hm : a.val.length - i.val generalizing i with
  | zero =>
    rw [decision_path.class_key_eq_loop.eq_1]
    split
    · exfalso; simp_all; scalar_tac
    · simp
  | succ k ih =>
    rw [decision_path.class_key_eq_loop.eq_1]
    split
    · rename_i hlt
      have h1 : i.val < a.val.length := by simp_all
      rw [index_ok _ _ h1, Std.bind_ok, index_ok _ _ (by omega), Std.bind_ok]
      generalize a.val[i.val] = x
      generalize b.val[i.val] = y
      obtain ⟨_, _, _⟩ := x; obtain ⟨_, _, _⟩ := y
      simp
      split_ifs <;> tot3
    · simp

@[step] theorem class_key_eq_spec (a b : alloc.vec.Vec (Usize × Bool × alloc.vec.Vec (Bool × Bool × Bool))) :
    decision_path.class_key_eq a b ⦃ _ => True ⦄ := by
  unfold decision_path.class_key_eq
  dsimp only
  split
  · simp
  · exact class_key_eq_loop_spec _ _ _ (by simp_all)

@[step] theorem clone_action_items_spec (x : types.Uid × alloc.vec.Vec tree.Item) :
    decision_path.clone_action_items x ⦃ _ => True ⦄ := by
  unfold decision_path.clone_action_items
  rcases x with ⟨_, _⟩; tot2

theorem clone_action_class_loop_spec (g out : alloc.vec.Vec (types.Uid × alloc.vec.Vec tree.Item))
    (i : Usize) (ho : out.val.length ≤ i.val) :
    decision_path.clone_action_class_loop g out i ⦃ _ => True ⦄ := by
  have := vec_len_le g
  loop_tot_out g i out decision_path.clone_action_class_loop.eq_1

@[step] theorem clone_action_class_spec (g : alloc.vec.Vec (types.Uid × alloc.vec.Vec tree.Item)) :
    decision_path.clone_action_class g ⦃ _ => True ⦄ := clone_action_class_loop_spec _ _ _ (by simp)

theorem class_groups_loop_spec
    (gs : alloc.vec.Vec (alloc.vec.Vec (Usize × Bool × alloc.vec.Vec (Bool × Bool × Bool)) ×
      alloc.vec.Vec (types.Uid × alloc.vec.Vec tree.Item)))
    (out : alloc.vec.Vec (alloc.vec.Vec (types.Uid × alloc.vec.Vec tree.Item)))
    (i : Usize) (ho : out.val.length ≤ i.val) :
    decision_path.class_groups_loop gs out i ⦃ _ => True ⦄ := by
  have := vec_len_le gs
  loop_tot_out gs i out decision_path.class_groups_loop.eq_1

@[step] theorem class_groups_spec
    (gs : alloc.vec.Vec (alloc.vec.Vec (Usize × Bool × alloc.vec.Vec (Bool × Bool × Bool)) ×
      alloc.vec.Vec (types.Uid × alloc.vec.Vec tree.Item))) :
    decision_path.class_groups gs ⦃ _ => True ⦄ := class_groups_loop_spec _ _ _ (by simp)

@[step] theorem node_profile_spec (m : types.MTypedExpr) : decision_path.node_profile m ⦃ _ => True ⦄ := by
  unfold decision_path.node_profile; tot2

end CedarcProofs.Dec
