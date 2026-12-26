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
import CedarcProofs.TotalTypingBound

/-!
# Totality of `lookup` and `subst`

`lookup.rs`: the searches only read, so they return `ok` without hypothesis.
`subst.rs`: `sub_action` and its `vt` variant recurse on the expression, through the loops over
the elements of a `Set`, `Call` or `Record`. Each loop pushes at most one item per item of its
input, so the pushes fit in a `Vec`. The recursion is by induction on a bound `n` with
`esz x < n`, as in `clone_expr_total_n` (`TotalClone.lean`).

The `vt` variants read the `VTree` through `vt_at`, which falls back to a leaf when the index is
out of range, so they need no hypothesis on the tree.
-/
open Aeneas Aeneas.Std Result
namespace CedarcProofs
open cedarc_kernel

/-! ## `lookup` -/

theorem uids_any_ty_loop_spec (us : alloc.vec.Vec types.Uid) (ety : types.Name) (i : Usize) :
    lookup.uids_any_ty_loop us ety i ⦃ _ => True ⦄ := by
  loop_tot us i lookup.uids_any_ty_loop.eq_1

@[step] theorem uids_any_ty_spec (us : alloc.vec.Vec types.Uid) (ety : types.Name) :
    lookup.uids_any_ty us ety ⦃ _ => True ⦄ := uids_any_ty_loop_spec us ety 0#usize

attribute [step] uids_any_ty_loop_spec

theorem maybe_descendent_of_loop_spec (acts : alloc.vec.Vec types.ActsEntry) (e1 e2 : types.Name)
    (i : Usize) : lookup.maybe_descendent_of_loop acts e1 e2 i ⦃ _ => True ⦄ := by
  loop_tot acts i lookup.maybe_descendent_of_loop.eq_1

attribute [step] maybe_descendent_of_loop_spec

@[step] theorem maybe_descendent_of_spec (acts : alloc.vec.Vec types.ActsEntry) (e1 e2 : types.Name) :
    lookup.maybe_descendent_of acts e1 e2 ⦃ _ => True ⦄ :=
  maybe_descendent_of_loop_spec acts e1 e2 0#usize

@[step] theorem uids_contain_spec (us : alloc.vec.Vec types.Uid) (u : types.Uid) :
    lookup.uids_contain us u ⦃ _ => True ⦄ := uids_contain_loop_spec us u 0#usize

@[step] theorem act_descendent_of_spec (acts : alloc.vec.Vec types.ActsEntry) (u1 u2 : types.Uid) :
    lookup.act_descendent_of acts u1 u2 ⦃ _ => True ⦄ := by
  unfold lookup.act_descendent_of
  step*
  all_goals first
    | trivial
    | (rename_i hj; have := hj _ rfl; simp_all)

@[step] theorem env_descendent_of_spec (env : types.Env) (e1 e2 : types.Name) :
    lookup.env_descendent_of env e1 e2 ⦃ _ => True ⦄ := by
  unfold lookup.env_descendent_of
  have hf := find_ets_lt
  step*
  all_goals first
    | trivial
    | (rename_i hj; have := hj _ rfl; simp_all)

@[step] theorem valid_uid_spec (ets : alloc.vec.Vec types.EtsEntry) (u : types.Uid) :
    lookup.valid_uid ets u ⦃ _ => True ⦄ := by
  unfold lookup.valid_uid
  have hf := find_ets_lt ets u.ty
  obtain ⟨o, ho, hj⟩ := spec_ok_exists hf
  rw [ho, Std.bind_ok]
  cases o with
  | none => simp
  | some j =>
    have hj' := hj j rfl
    simp only []
    rw [index_ok _ _ hj', Std.bind_ok]
    cases h : ets.val[j.val].entry <;> simp only [] <;> step*

/-! ## `subst` -/

@[step] theorem rc_or_spec (o : Option types.Expr) (a : alloc.rc.Rc types.Expr) :
    subst.rc_or o a ⦃ _ => True ⦄ := by
  unfold subst.rc_or; cases o <;> step*

@[step] theorem changed_spec (o : Option types.Expr) : subst.changed o ⦃ _ => True ⦄ := by
  unfold subst.changed; cases o <;> simp

@[step] theorem rc2_step (ra rb : Option types.Expr) (a b : alloc.rc.Rc types.Expr) :
    subst.rc2 ra rb a b ⦃ _ => True ⦄ := by
  unfold subst.rc2; step*

@[step] theorem rc3_step (ra rb rc : Option types.Expr) (a b c : alloc.rc.Rc types.Expr) :
    subst.rc3 ra rb rc a b c ⦃ _ => True ⦄ := by
  unfold subst.rc3; step*

@[step] theorem subst_var_spec (uid : types.Uid) (v : types.RequestVar) :
    subst.subst_var uid v ⦃ _ => True ⦄ := by
  unfold subst.subst_var; cases v <;> step*

@[step] theorem vs_empty_spec : classes.vs_empty ⦃ _ => True ⦄ := by
  unfold classes.vs_empty; simp

@[step] theorem vt_leaf_step (vs : classes.VarSet) : classes.vt_leaf vs ⦃ _ => True ⦄ := by
  unfold classes.vt_leaf; simp

@[step] theorem vt_at_spec (vts : alloc.vec.Vec classes.VTree) (k : Usize) (leaf : classes.VTree) :
    classes.vt_at vts k leaf ⦃ _ => True ⦄ := by
  unfold classes.vt_at
  dsimp only
  by_cases h : k < alloc.vec.Vec.len vts
  · rw [ite_eq_left h]; rw [usize_lt_len] at h
    rw [index_ok _ _ h, WP.spec_ok]; trivial
  · rw [ite_eq_right h]; simp

@[step] theorem vt_kid_spec (vt : classes.VTree) (k : Usize) (leaf : classes.VTree) :
    classes.vt_kid vt k leaf ⦃ _ => True ⦄ := by
  unfold classes.vt_kid; step*

theorem sub_action_list_loop_spec (uid : types.Uid) (xs : alloc.vec.Vec types.Expr)
    (IH : ∀ j (h : j < xs.val.length), subst.sub_action uid xs.val[j] ⦃ _ => True ⦄) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Expr) (any : Bool) (i : Usize),
      xs.val.length - i.val = n → i.val ≤ xs.val.length → out.val.length ≤ i.val →
      subst.sub_action_list_loop uid xs out any i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  intro n
  induction n with
  | zero =>
    intro out any i hn hi ho
    rw [subst.sub_action_list_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro out any i hn hi ho
    rw [subst.sub_action_list_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    have hlt' : i.val < xs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨o, ho', -⟩ := spec_ok_exists (IH i.val hlt')
    rw [ho', Std.bind_ok]
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
    cases o with
    | none =>
      simp only []
      rw [clone_expr_total, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out xs.val[i.val] (by omega)
      simp only [ho1, hi2, Std.bind_ok]
      exact ih o1 any i2 (by omega) (by omega) (by rw [eo1]; simp; omega)
    | some e1 =>
      simp only []
      obtain ⟨o1, ho1, eo1⟩ := push_ok out e1 (by omega)
      simp only [ho1, hi2, Std.bind_ok]
      exact ih o1 true i2 (by omega) (by omega) (by rw [eo1]; simp; omega)

theorem sub_action_list_spec (uid : types.Uid) (xs : alloc.vec.Vec types.Expr)
    (IH : ∀ j (h : j < xs.val.length), subst.sub_action uid xs.val[j] ⦃ _ => True ⦄) :
    subst.sub_action_list uid xs ⦃ _ => True ⦄ := by
  unfold subst.sub_action_list
  dsimp only
  generalize hc : alloc.vec.Vec.with_capacity types.Expr _ = out0
  have h0 : out0.val.length = 0 := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  obtain ⟨r, hr, -⟩ := spec_ok_exists
    (sub_action_list_loop_spec uid xs IH _ out0 false 0#usize rfl (by simp) (by simp [h0]))
  simp only [hr, Std.bind_ok]
  obtain ⟨out, any⟩ := r
  cases any <;> simp

theorem sub_action_rec_loop_spec (uid : types.Uid)
    (axs : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × types.Expr))
    (IH : ∀ j (h : j < axs.val.length), subst.sub_action uid axs.val[j].2 ⦃ _ => True ⦄) :
    ∀ (n : Nat) (out : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × types.Expr)) (any : Bool) (i : Usize),
      axs.val.length - i.val = n → i.val ≤ axs.val.length → out.val.length ≤ i.val →
      subst.sub_action_rec_loop uid axs out any i ⦃ _ => True ⦄ := by
  have := vec_len_le axs
  intro n
  induction n with
  | zero =>
    intro out any i hn hi ho
    rw [subst.sub_action_rec_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len axs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro out any i hn hi ho
    rw [subst.sub_action_rec_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len axs := by rw [usize_lt_len]; omega
    have hlt' : i.val < axs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    have hI := IH i.val hlt'
    rcases hpe : axs.val[i.val] with ⟨v, e⟩
    rw [hpe] at hI
    dsimp only at hI
    obtain ⟨o, ho', -⟩ := spec_ok_exists hI
    simp [ho']
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
    cases o with
    | none =>
      simp only []
      rw [clone_bytes_total, Std.bind_ok, clone_expr_total, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out (v, e) (by omega)
      simp only [ho1, hi2, Std.bind_ok]
      exact ih o1 any i2 (by omega) (by omega) (by rw [eo1]; simp; omega)
    | some e1 =>
      simp only []
      rw [clone_bytes_total, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out (v, e1) (by omega)
      simp only [ho1, hi2, Std.bind_ok]
      exact ih o1 true i2 (by omega) (by omega) (by rw [eo1]; simp; omega)

theorem sub_action_rec_spec (uid : types.Uid)
    (axs : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × types.Expr))
    (IH : ∀ j (h : j < axs.val.length), subst.sub_action uid axs.val[j].2 ⦃ _ => True ⦄) :
    subst.sub_action_rec uid axs ⦃ _ => True ⦄ := by
  unfold subst.sub_action_rec
  dsimp only
  generalize hc : alloc.vec.Vec.with_capacity _ _ = out0
  have h0 : out0.val.length = 0 := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  obtain ⟨r, hr, -⟩ := spec_ok_exists
    (sub_action_rec_loop_spec uid axs IH _ out0 false 0#usize rfl (by simp) (by simp [h0]))
  simp only [hr, Std.bind_ok]
  obtain ⟨out, any⟩ := r
  cases any <;> simp

theorem sub_action_list_vt_loop_spec (uid : types.Uid) (xs : alloc.vec.Vec types.Expr)
    (vts : alloc.vec.Vec classes.VTree) (leaf : classes.VTree)
    (IH : ∀ j (h : j < xs.val.length) (v : classes.VTree), subst.sub_action_vt uid xs.val[j] v ⦃ _ => True ⦄) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Expr) (any : Bool) (i : Usize),
      xs.val.length - i.val = n → i.val ≤ xs.val.length → out.val.length ≤ i.val →
      subst.sub_action_list_vt_loop uid xs vts leaf out any i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  intro n
  induction n with
  | zero =>
    intro out any i hn hi ho
    rw [subst.sub_action_list_vt_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro out any i hn hi ho
    rw [subst.sub_action_list_vt_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    have hlt' : i.val < xs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨v, hv, -⟩ := spec_ok_exists (vt_at_spec vts i leaf)
    rw [hv, Std.bind_ok]
    obtain ⟨o, ho', -⟩ := spec_ok_exists (IH i.val hlt' v)
    rw [ho', Std.bind_ok]
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
    cases o with
    | none =>
      simp only []
      rw [clone_expr_total, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out xs.val[i.val] (by omega)
      simp only [ho1, hi2, Std.bind_ok]
      exact ih o1 any i2 (by omega) (by omega) (by rw [eo1]; simp; omega)
    | some e1 =>
      simp only []
      obtain ⟨o1, ho1, eo1⟩ := push_ok out e1 (by omega)
      simp only [ho1, hi2, Std.bind_ok]
      exact ih o1 true i2 (by omega) (by omega) (by rw [eo1]; simp; omega)

theorem sub_action_list_vt_spec (uid : types.Uid) (xs : alloc.vec.Vec types.Expr)
    (vts : alloc.vec.Vec classes.VTree)
    (IH : ∀ j (h : j < xs.val.length) (v : classes.VTree), subst.sub_action_vt uid xs.val[j] v ⦃ _ => True ⦄) :
    subst.sub_action_list_vt uid xs vts ⦃ _ => True ⦄ := by
  unfold subst.sub_action_list_vt
  obtain ⟨vs, hvs, -⟩ := spec_ok_exists vs_empty_spec
  obtain ⟨leaf, hleaf, -⟩ := spec_ok_exists (vt_leaf_step vs)
  simp only [hvs, hleaf, Std.bind_ok]
  generalize hc : alloc.vec.Vec.with_capacity _ _ = out0
  have h0 : out0.val.length = 0 := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  obtain ⟨r, hr, -⟩ := spec_ok_exists
    (sub_action_list_vt_loop_spec uid xs vts leaf IH _ out0 false 0#usize rfl (by simp) (by simp [h0]))
  simp only [hr, Std.bind_ok]
  obtain ⟨out, any⟩ := r
  cases any <;> simp

theorem sub_action_rec_vt_loop_spec (uid : types.Uid)
    (axs : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × types.Expr))
    (vts : alloc.vec.Vec classes.VTree) (leaf : classes.VTree)
    (IH : ∀ j (h : j < axs.val.length) (v : classes.VTree),
      subst.sub_action_vt uid axs.val[j].2 v ⦃ _ => True ⦄) :
    ∀ (n : Nat) (out : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × types.Expr)) (any : Bool) (i : Usize),
      axs.val.length - i.val = n → i.val ≤ axs.val.length → out.val.length ≤ i.val →
      subst.sub_action_rec_vt_loop uid axs vts leaf out any i ⦃ _ => True ⦄ := by
  have := vec_len_le axs
  intro n
  induction n with
  | zero =>
    intro out any i hn hi ho
    rw [subst.sub_action_rec_vt_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len axs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro out any i hn hi ho
    rw [subst.sub_action_rec_vt_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len axs := by rw [usize_lt_len]; omega
    have hlt' : i.val < axs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨v1, hv1, -⟩ := spec_ok_exists (vt_at_spec vts i leaf)
    have hI := IH i.val hlt' v1
    rcases hpe : axs.val[i.val] with ⟨v, e⟩
    rw [hpe] at hI
    dsimp only at hI
    obtain ⟨o, ho', -⟩ := spec_ok_exists hI
    simp [hv1, ho']
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
    cases o with
    | none =>
      simp only []
      rw [clone_bytes_total, Std.bind_ok, clone_expr_total, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out (v, e) (by omega)
      simp only [ho1, hi2, Std.bind_ok]
      exact ih o1 any i2 (by omega) (by omega) (by rw [eo1]; simp; omega)
    | some e1 =>
      simp only []
      rw [clone_bytes_total, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out (v, e1) (by omega)
      simp only [ho1, hi2, Std.bind_ok]
      exact ih o1 true i2 (by omega) (by omega) (by rw [eo1]; simp; omega)

theorem sub_action_rec_vt_spec (uid : types.Uid)
    (axs : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × types.Expr)) (vts : alloc.vec.Vec classes.VTree)
    (IH : ∀ j (h : j < axs.val.length) (v : classes.VTree),
      subst.sub_action_vt uid axs.val[j].2 v ⦃ _ => True ⦄) :
    subst.sub_action_rec_vt uid axs vts ⦃ _ => True ⦄ := by
  unfold subst.sub_action_rec_vt
  obtain ⟨vs, hvs, -⟩ := spec_ok_exists vs_empty_spec
  obtain ⟨leaf, hleaf, -⟩ := spec_ok_exists (vt_leaf_step vs)
  simp only [hvs, hleaf, Std.bind_ok]
  generalize hc : alloc.vec.Vec.with_capacity _ _ = out0
  have h0 : out0.val.length = 0 := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  obtain ⟨r, hr, -⟩ := spec_ok_exists
    (sub_action_rec_vt_loop_spec uid axs vts leaf IH _ out0 false 0#usize rfl (by simp) (by simp [h0]))
  simp only [hr, Std.bind_ok]
  obtain ⟨out, any⟩ := r
  cases any <;> simp

theorem sub_action_tot_n (uid : types.Uid) :
    ∀ (n : Nat) (x : types.Expr), esz x < n → subst.sub_action uid x ⦃ _ => True ⦄
  | 0, _, h => by omega
  | n + 1, x, hn => by
    have ih : ∀ y, esz y < n → subst.sub_action uid y ⦃ _ => True ⦄ :=
      fun y hy => sub_action_tot_n uid n y hy
    rw [subst.sub_action.eq_def]
    cases x with
    | Lit p => simp
    | Var v => cases v <;> step*
    | Ite a b c =>
      simp only [esz] at hn
      have h1 := ih a (by omega); have h2 := ih b (by omega); have h3 := ih c (by omega)
      step*
      obtain ⟨a1, b1, c1⟩ := t
      step*
    | And a b =>
      simp only [esz] at hn
      have h1 := ih a (by omega); have h2 := ih b (by omega)
      step*
      obtain ⟨a1, b1⟩ := p
      step*
    | Or a b =>
      simp only [esz] at hn
      have h1 := ih a (by omega); have h2 := ih b (by omega)
      step*
      obtain ⟨a1, b1⟩ := p
      step*
    | UnaryApp o a =>
      simp only [esz] at hn
      have h1 := ih a (by omega)
      step*
    | BinaryApp o a b =>
      simp only [esz] at hn
      have h1 := ih a (by omega); have h2 := ih b (by omega)
      step*
      obtain ⟨a1, b1⟩ := p
      step*
    | GetAttr a s =>
      simp only [esz] at hn
      have h1 := ih a (by omega)
      step*
    | HasAttr a s =>
      simp only [esz] at hn
      have h1 := ih a (by omega)
      step*
    | ExtHasAttr a s l =>
      simp only [esz] at hn
      have h1 := ih a (by omega)
      step*
    | Set xs =>
      simp only [esz] at hn
      have h1 := sub_action_list_spec uid xs (fun j hj => ih _ (by have := evsz_get xs j hj; omega))
      step*
    | Record axs =>
      simp only [esz] at hn
      have h1 := sub_action_rec_spec uid axs (fun j hj => ih _ (by have := avsz_get axs j hj; omega))
      step*
    | Call f xs =>
      simp only [esz] at hn
      have h1 := sub_action_list_spec uid xs (fun j hj => ih _ (by have := evsz_get xs j hj; omega))
      step*

theorem sub_action_vt_tot_n (uid : types.Uid) :
    ∀ (n : Nat) (x : types.Expr) (vt : classes.VTree), esz x < n →
      subst.sub_action_vt uid x vt ⦃ _ => True ⦄
  | 0, _, _, h => by omega
  | n + 1, x, vt, hn => by
    have ih : ∀ y, esz y < n → ∀ v, subst.sub_action_vt uid y v ⦃ _ => True ⦄ :=
      fun y hy v => sub_action_vt_tot_n uid n y v hy
    rw [subst.sub_action_vt.eq_1]
    by_cases hv : vt.vs.action = true
    · simp only [hv, ↓reduceIte]
      cases x with
      | Lit p => step*
      | Var v => cases v <;> step*
      | Ite a b c =>
        simp only [esz] at hn
        have h1 := ih a (by omega); have h2 := ih b (by omega); have h3 := ih c (by omega)
        step*
        obtain ⟨a1, b1, c1⟩ := t
        step*
      | And a b =>
        simp only [esz] at hn
        have h1 := ih a (by omega); have h2 := ih b (by omega)
        step*
        obtain ⟨a1, b1⟩ := p
        step*
      | Or a b =>
        simp only [esz] at hn
        have h1 := ih a (by omega); have h2 := ih b (by omega)
        step*
        obtain ⟨a1, b1⟩ := p
        step*
      | UnaryApp o a =>
        simp only [esz] at hn
        have h1 := ih a (by omega)
        step*
      | BinaryApp o a b =>
        simp only [esz] at hn
        have h1 := ih a (by omega); have h2 := ih b (by omega)
        step*
        obtain ⟨a1, b1⟩ := p
        step*
      | GetAttr a s =>
        simp only [esz] at hn
        have h1 := ih a (by omega)
        step*
      | HasAttr a s =>
        simp only [esz] at hn
        have h1 := ih a (by omega)
        step*
      | ExtHasAttr a s l =>
        simp only [esz] at hn
        have h1 := ih a (by omega)
        step*
      | Set xs =>
        simp only [esz] at hn
        have h1 := sub_action_list_vt_spec uid xs vt.kids
          (fun j hj v => ih _ (by have := evsz_get xs j hj; omega) v)
        step*
      | Record axs =>
        simp only [esz] at hn
        have h1 := sub_action_rec_vt_spec uid axs vt.kids
          (fun j hj v => ih _ (by have := avsz_get axs j hj; omega) v)
        step*
      | Call f xs =>
        simp only [esz] at hn
        have h1 := sub_action_list_vt_spec uid xs vt.kids
          (fun j hj v => ih _ (by have := evsz_get xs j hj; omega) v)
        step*
    · simp [hv]

@[step] theorem sub_action_spec (uid : types.Uid) (x : types.Expr) :
    subst.sub_action uid x ⦃ _ => True ⦄ := sub_action_tot_n uid (esz x + 1) x (by omega)

@[step] theorem sub_action_vt_spec (uid : types.Uid) (x : types.Expr) (vt : classes.VTree) :
    subst.sub_action_vt uid x vt ⦃ _ => True ⦄ := sub_action_vt_tot_n uid (esz x + 1) x vt (by omega)

@[step] theorem sub_action_list_total (uid : types.Uid) (xs : alloc.vec.Vec types.Expr) :
    subst.sub_action_list uid xs ⦃ _ => True ⦄ :=
  sub_action_list_spec uid xs (fun j _ => sub_action_spec uid _)

@[step] theorem sub_action_rec_total (uid : types.Uid)
    (axs : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × types.Expr)) :
    subst.sub_action_rec uid axs ⦃ _ => True ⦄ :=
  sub_action_rec_spec uid axs (fun j _ => sub_action_spec uid _)

@[step] theorem sub_action_list_vt_total (uid : types.Uid) (xs : alloc.vec.Vec types.Expr)
    (vts : alloc.vec.Vec classes.VTree) : subst.sub_action_list_vt uid xs vts ⦃ _ => True ⦄ :=
  sub_action_list_vt_spec uid xs vts (fun j _ v => sub_action_vt_spec uid _ v)

@[step] theorem sub_action_rec_vt_total (uid : types.Uid)
    (axs : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × types.Expr)) (vts : alloc.vec.Vec classes.VTree) :
    subst.sub_action_rec_vt uid axs vts ⦃ _ => True ⦄ :=
  sub_action_rec_vt_spec uid axs vts (fun j _ v => sub_action_vt_spec uid _ v)

@[step] theorem substitute_action_spec (uid : types.Uid) (x : types.Expr) :
    subst.substitute_action uid x ⦃ _ => True ⦄ := by
  unfold subst.substitute_action; step*

@[step] theorem subst_spec (env : types.Env) (x : types.Expr) :
    subst.subst env x ⦃ _ => True ⦄ := by
  unfold subst.subst; step*

@[step] theorem subst_vt_spec (env : types.Env) (x : types.Expr) (vt : classes.VTree) :
    subst.subst_vt env x vt ⦃ _ => True ⦄ := by
  unfold subst.subst_vt; step*

end CedarcProofs
