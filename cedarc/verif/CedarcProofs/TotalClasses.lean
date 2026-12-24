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
import CedarcProofs.TotalAtypeAll

/-!
# Totality of `classes.rs`

The tree of variable sets of an expression (`vtree_of`, by induction on `xsz`), the interning of
the request-type fields of the environments (`env_ids`), the canon table (`canon_tab`) and the
grouping of entries into classes (`group_first_fit`). No function needs a size bound: every push is
at most one per element of an input vector, and each loop carries that count as an invariant
(`reps.len ≤ i`, `row.len = i`). The postconditions that `walk_c.rs` uses are
`group_first_fit`: `own.len = sts.len` and every representative is below `sts.len`.
-/
open Aeneas Aeneas.Std Result
namespace CedarcProofs
open cedarc_kernel

/-! ## Variable sets and trees -/

@[step] theorem vs_union_spec (a b : classes.VarSet) : classes.vs_union a b ⦃ _ => True ⦄ := by
  unfold classes.vs_union; tot2

@[step] theorem vs_code_spec (v : classes.VarSet) : classes.vs_code v ⦃ _ => True ⦄ := by
  unfold classes.vs_code; tot3

@[step] theorem vs_of_code_spec (c : Usize) : classes.vs_of_code c ⦃ _ => True ⦄ := by
  unfold classes.vs_of_code; tot3

@[step] theorem vs_of_var_spec (v : types.RequestVar) : classes.vs_of_var v ⦃ _ => True ⦄ := by
  unfold classes.vs_of_var; cases v <;> simp

theorem vs_of_kids_loop_spec (kids : alloc.vec.Vec classes.VTree) :
    ∀ (n : Nat) (vs : classes.VarSet) (i : Usize), kids.val.length - i.val = n →
      classes.vs_of_kids_loop kids vs i ⦃ _ => True ⦄ := by
  have := vec_len_le kids
  intro n
  induction n with
  | zero =>
    intro vs i hn
    rw [classes.vs_of_kids_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len kids := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro vs i hn
    rw [classes.vs_of_kids_loop.eq_1]
    have := vec_len_le kids
    by_cases hlt : i < alloc.vec.Vec.len kids
    · rw [usize_lt_len] at hlt
      simp only [usize_lt_len, hlt, ↓reduceIte]
      rw [index_ok _ _ hlt, Std.bind_ok]
      obtain ⟨vs1, hvs1, -⟩ := spec_ok_exists (vs_union_spec vs kids.val[i.val].vs)
      rw [hvs1, Std.bind_ok]
      obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
      rw [hi2, Std.bind_ok]
      exact ih vs1 i2 (by omega)
    · have : ¬ i.val < kids.val.length := by rwa [usize_lt_len] at hlt
      simp only [usize_lt_len, this, ↓reduceIte, WP.spec_ok]

@[step] theorem vs_of_kids_spec (kids : alloc.vec.Vec classes.VTree) :
    classes.vs_of_kids kids ⦃ _ => True ⦄ := by
  unfold classes.vs_of_kids
  obtain ⟨vs, hvs, -⟩ := spec_ok_exists vs_empty_spec
  rw [hvs, Std.bind_ok]
  exact vs_of_kids_loop_spec kids _ vs 0#usize rfl

@[step] theorem vt_node_step (kids : alloc.vec.Vec classes.VTree) :
    classes.vt_node kids ⦃ _ => True ⦄ := by
  unfold classes.vt_node; step*

@[step] theorem vt_one_step (a : classes.VTree) : classes.vt_one a ⦃ _ => True ⦄ := by
  unfold classes.vt_one; step*; simp_all [alloc.vec.Vec.with_capacity]; scalar_tac

@[step] theorem vt_two_step (a b : classes.VTree) : classes.vt_two a b ⦃ _ => True ⦄ := by
  unfold classes.vt_two; step* <;> simp_all [alloc.vec.Vec.with_capacity] <;> scalar_tac

@[step] theorem vt_three_step (a b c : classes.VTree) : classes.vt_three a b c ⦃ _ => True ⦄ := by
  unfold classes.vt_three; step* <;> simp_all [alloc.vec.Vec.with_capacity] <;> scalar_tac

/-! ## `vtree_of` -/

theorem vtrees_of_loop_spec (xs : alloc.vec.Vec types.Expr)
    (IH : ∀ x ∈ xs.val, classes.vtree_of x ⦃ _ => True ⦄) :
    ∀ (n : Nat) (out : alloc.vec.Vec classes.VTree) (i : Usize),
      xs.val.length - i.val = n → out.val.length ≤ i.val →
      classes.vtrees_of_loop xs out i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  intro n
  induction n with
  | zero =>
    intro out i hn ho
    rw [classes.vtrees_of_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro out i hn ho
    rw [classes.vtrees_of_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    have hlt' : i.val < xs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨v, hv, -⟩ := spec_ok_exists (IH _ (List.getElem_mem hlt'))
    rw [hv, Std.bind_ok]
    obtain ⟨o1, ho1, eo1⟩ := push_ok out v (by omega)
    rw [ho1, Std.bind_ok]
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
    rw [hi2, Std.bind_ok]
    exact ih o1 i2 (by omega) (by rw [eo1]; simp; omega)

theorem vtrees_of_spec (xs : alloc.vec.Vec types.Expr)
    (IH : ∀ x ∈ xs.val, classes.vtree_of x ⦃ _ => True ⦄) :
    classes.vtrees_of xs ⦃ _ => True ⦄ := by
  rw [classes.vtrees_of.eq_1]
  exact vtrees_of_loop_spec xs IH _ _ _ rfl (by simp [alloc.vec.Vec.with_capacity])

theorem vtrees_of_rec_loop_spec (axs : alloc.vec.Vec (alloc.vec.Vec U8 × types.Expr))
    (IH : ∀ a x, (a, x) ∈ axs.val → classes.vtree_of x ⦃ _ => True ⦄) :
    ∀ (n : Nat) (out : alloc.vec.Vec classes.VTree) (i : Usize),
      axs.val.length - i.val = n → out.val.length ≤ i.val →
      classes.vtrees_of_rec_loop axs out i ⦃ _ => True ⦄ := by
  have := vec_len_le axs
  intro n
  induction n with
  | zero =>
    intro out i hn ho
    rw [classes.vtrees_of_rec_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len axs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro out i hn ho
    rw [classes.vtrees_of_rec_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len axs := by rw [usize_lt_len]; omega
    have hlt' : i.val < axs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt']
    rcases hpe : axs.val[i.val]'hlt' with ⟨a, x⟩
    simp only [Std.bind_ok, uncurry_apply_pair]
    have hmem : (a, x) ∈ axs.val := by rw [← hpe]; exact List.getElem_mem _
    obtain ⟨v, hv, -⟩ := spec_ok_exists (IH a x hmem)
    rw [hv, Std.bind_ok]
    obtain ⟨o1, ho1, eo1⟩ := push_ok out v (by omega)
    rw [ho1, Std.bind_ok]
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
    rw [hi2, Std.bind_ok]
    exact ih o1 i2 (by omega) (by rw [eo1]; simp; omega)

theorem vtrees_of_rec_spec (axs : alloc.vec.Vec (alloc.vec.Vec U8 × types.Expr))
    (IH : ∀ a x, (a, x) ∈ axs.val → classes.vtree_of x ⦃ _ => True ⦄) :
    classes.vtrees_of_rec axs ⦃ _ => True ⦄ := by
  rw [classes.vtrees_of_rec.eq_1]
  exact vtrees_of_rec_loop_spec axs IH _ _ _ rfl (by simp [alloc.vec.Vec.with_capacity])

theorem vtree_of_total_n : ∀ (n : Nat) (x : types.Expr), xsz x < n →
    classes.vtree_of x ⦃ _ => True ⦄
  | 0, _, h => by omega
  | n + 1, x, hn => by
    have ih : ∀ y, xsz y < n → classes.vtree_of y ⦃ _ => True ⦄ :=
      fun y hy => vtree_of_total_n n y hy
    rw [classes.vtree_of.eq_def]
    cases x with
    | Lit p => simp only [xsz] at hn; step*
    | Var v => simp only [xsz] at hn; step*
    | Ite a b c =>
      simp only [xsz] at hn
      simp only [rc_deref_bind]
      obtain ⟨v1, hv1, -⟩ := spec_ok_exists (ih a (by omega))
      obtain ⟨v2, hv2, -⟩ := spec_ok_exists (ih b (by omega))
      obtain ⟨v3, hv3, -⟩ := spec_ok_exists (ih c (by omega))
      simp only [hv1, hv2, hv3, Std.bind_ok]; exact vt_three_step _ _ _
    | And a b =>
      simp only [xsz] at hn
      simp only [rc_deref_bind]
      obtain ⟨v1, hv1, -⟩ := spec_ok_exists (ih a (by omega))
      obtain ⟨v2, hv2, -⟩ := spec_ok_exists (ih b (by omega))
      simp only [hv1, hv2, Std.bind_ok]; exact vt_two_step _ _
    | Or a b =>
      simp only [xsz] at hn
      simp only [rc_deref_bind]
      obtain ⟨v1, hv1, -⟩ := spec_ok_exists (ih a (by omega))
      obtain ⟨v2, hv2, -⟩ := spec_ok_exists (ih b (by omega))
      simp only [hv1, hv2, Std.bind_ok]; exact vt_two_step _ _
    | BinaryApp op a b =>
      simp only [xsz] at hn
      simp only [rc_deref_bind]
      obtain ⟨v1, hv1, -⟩ := spec_ok_exists (ih a (by omega))
      obtain ⟨v2, hv2, -⟩ := spec_ok_exists (ih b (by omega))
      simp only [hv1, hv2, Std.bind_ok]; exact vt_two_step _ _
    | UnaryApp op a =>
      simp only [xsz] at hn
      simp only [rc_deref_bind]
      obtain ⟨v1, hv1, -⟩ := spec_ok_exists (ih a (by omega))
      simp only [hv1, Std.bind_ok]; exact vt_one_step _
    | GetAttr a nm =>
      simp only [xsz] at hn
      simp only [rc_deref_bind]
      obtain ⟨v1, hv1, -⟩ := spec_ok_exists (ih a (by omega))
      simp only [hv1, Std.bind_ok]; exact vt_one_step _
    | HasAttr a nm =>
      simp only [xsz] at hn
      simp only [rc_deref_bind]
      obtain ⟨v1, hv1, -⟩ := spec_ok_exists (ih a (by omega))
      simp only [hv1, Std.bind_ok]; exact vt_one_step _
    | ExtHasAttr a nm rest =>
      simp only [xsz] at hn
      simp only [rc_deref_bind]
      obtain ⟨v1, hv1, -⟩ := spec_ok_exists (ih a (by omega))
      simp only [hv1, Std.bind_ok]; exact vt_one_step _
    | Set xs =>
      have hN : xsz (types.Expr.Set xs) = xsum xs.val + 1 := by simp [xsz, xvsz_eq]
      rw [hN] at hn
      obtain ⟨v, hv, -⟩ := spec_ok_exists
        (vtrees_of_spec xs (fun y hy => ih y (by have := xsum_lt hy; omega)))
      simp only [hv, Std.bind_ok]; exact vt_node_step _
    | Call f xs =>
      have hN : xsz (types.Expr.Call f xs) = xsum xs.val + 1 := by simp [xsz, xvsz_eq]
      rw [hN] at hn
      obtain ⟨v, hv, -⟩ := spec_ok_exists
        (vtrees_of_spec xs (fun y hy => ih y (by have := xsum_lt hy; omega)))
      simp only [hv, Std.bind_ok]; exact vt_node_step _
    | Record axs =>
      have hN : xsz (types.Expr.Record axs) = xasum axs.val + 1 := by simp [xsz, xavsz_eq]
      rw [hN] at hn
      obtain ⟨v, hv, -⟩ := spec_ok_exists
        (vtrees_of_rec_spec axs (fun a y hy => ih y (by have := xasum_lt hy; omega)))
      simp only [hv, Std.bind_ok]; exact vt_node_step _

@[step] theorem vtree_of_spec (x : types.Expr) : classes.vtree_of x ⦃ _ => True ⦄ :=
  vtree_of_total_n (xsz x + 1) x (by omega)

@[step] theorem vtrees_of_step (xs : alloc.vec.Vec types.Expr) :
    classes.vtrees_of xs ⦃ _ => True ⦄ :=
  vtrees_of_spec xs (fun x _ => vtree_of_spec x)

@[step] theorem vtrees_of_rec_step (axs : alloc.vec.Vec (alloc.vec.Vec U8 × types.Expr)) :
    classes.vtrees_of_rec axs ⦃ _ => True ⦄ :=
  vtrees_of_rec_spec axs (fun _ x _ => vtree_of_spec x)

/-! ## Lookups with a default -/

@[step] theorem get0_spec (v : alloc.vec.Vec Usize) (i : Usize) : classes.get0 v i ⦃ _ => True ⦄ := by
  unfold classes.get0
  by_cases h : i < alloc.vec.Vec.len v
  · rw [usize_lt_len] at h
    simp only [usize_lt_len, h, ↓reduceIte]
    rw [index_ok _ _ h, WP.spec_ok]; trivial
  · simp [h]

@[step] theorem canon_at_spec (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (code k : Usize) :
    classes.canon_at canon code k ⦃ _ => True ⦄ := by
  unfold classes.canon_at
  by_cases h : code < alloc.vec.Vec.len canon
  · rw [usize_lt_len] at h
    simp only [usize_lt_len, h, ↓reduceIte]
    rw [index_ok _ _ h, Std.bind_ok]; exact get0_spec _ _
  · simp [h]

@[step] theorem ids_agree_one_spec (ids : alloc.vec.Vec Usize) (on : Bool) (i j : Usize) :
    classes.ids_agree_one ids on i j ⦃ _ => True ⦄ := by
  unfold classes.ids_agree_one; cases on <;> simp <;> step*

@[step] theorem ids_agree_spec (ids : classes.EnvIds) (vs : classes.VarSet) (i j : Usize) :
    classes.ids_agree ids vs i j ⦃ _ => True ⦄ := by
  unfold classes.ids_agree; step*

/-! ## `env_ids` -/

@[step] theorem field_eq_spec (envs : alloc.vec.Vec types.Env) (which i r : Usize)
    (hi : i.val < envs.val.length) (hr : r.val < envs.val.length) :
    classes.field_eq envs which i r ⦃ _ => True ⦄ := by
  unfold classes.field_eq
  simp only [index_ok envs i hi, index_ok envs r hr, rc_deref_bind, Std.bind_ok]
  split <;> try split <;> try split
  all_goals step*

theorem intern_loop_tot (envs : alloc.vec.Vec types.Env) (which i : Usize)
    (hi : i.val < envs.val.length) :
    ∀ (n : Nat) (reps : alloc.vec.Vec Usize) (j : Usize), reps.val.length - j.val = n →
      reps.val.length ≤ i.val →
      classes.intern_loop envs which i reps j ⦃ r => r.2.val.length ≤ reps.val.length + 1 ⦄ := by
  have := vec_len_le envs
  clear intern_loop_tot
  intro n
  induction n with
  | zero =>
    intro reps j hn hr
    rw [classes.intern_loop.eq_1]
    have : ¬ j < alloc.vec.Vec.len reps := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte]
    step*
    simp_all
  | succ n ih =>
    intro reps j hn hr
    rw [classes.intern_loop.eq_1]
    have hlt : j < alloc.vec.Vec.len reps := by rw [usize_lt_len]; omega
    have hlt' : j.val < reps.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    by_cases hre : reps.val[j.val] < alloc.vec.Vec.len envs
    · simp only [hre, ↓reduceIte]
      rw [usize_lt_len] at hre
      obtain ⟨b, hb, -⟩ := spec_ok_exists (field_eq_spec envs which i _ hi hre)
      rw [hb, Std.bind_ok]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
        rw [hj1, Std.bind_ok]
        exact ih reps j1 (by omega) hr
      · simp only [↓reduceIte, WP.spec_ok]; omega
    · simp only [hre, ↓reduceIte]
      obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
      rw [hj1, Std.bind_ok]
      exact ih reps j1 (by omega) hr

@[step] theorem intern_tot (envs : alloc.vec.Vec types.Env) (which i : Usize)
    (reps : alloc.vec.Vec Usize) (hi : i.val < envs.val.length) (hr : reps.val.length ≤ i.val) :
    classes.intern envs which i reps ⦃ r => r.2.val.length ≤ reps.val.length + 1 ⦄ := by
  unfold classes.intern
  exact intern_loop_tot envs which i hi _ reps 0#usize rfl hr

theorem env_ids_loop_tot (envs : alloc.vec.Vec types.Env) :
    ∀ (n : Nat) (v v1 v2 v3 rp ra rr rc : alloc.vec.Vec Usize) (i : Usize),
      envs.val.length - i.val = n → i.val ≤ envs.val.length →
      v.val.length = i.val → v1.val.length = i.val → v2.val.length = i.val →
      v3.val.length = i.val → rp.val.length ≤ i.val → ra.val.length ≤ i.val →
      rr.val.length ≤ i.val → rc.val.length ≤ i.val →
      classes.env_ids_loop envs v v1 v2 v3 rp ra rr rc i ⦃ r =>
        r.1.val.length = envs.val.length ∧ r.2.1.val.length = envs.val.length ∧
        r.2.2.1.val.length = envs.val.length ∧ r.2.2.2.val.length = envs.val.length ⦄ := by
  have := vec_len_le envs
  clear env_ids_loop_tot
  intro n
  induction n with
  | zero =>
    intro v v1 v2 v3 rp ra rr rc i hn hi h0 h1 h2 h3 h4 h5 h6 h7
    rw [classes.env_ids_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len envs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    omega
  | succ n ih =>
    intro v v1 v2 v3 rp ra rr rc i hn hi h0 h1 h2 h3 h4 h5 h6 h7
    rw [classes.env_ids_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len envs := by rw [usize_lt_len]; omega
    simp only [hlt, ↓reduceIte]
    rw [usize_lt_len] at hlt
    step*
    all_goals (simp_all; try omega)

@[step] theorem env_ids_spec (envs : alloc.vec.Vec types.Env) :
    classes.env_ids envs ⦃ r => r.principal.val.length = envs.val.length ∧
      r.action.val.length = envs.val.length ∧ r.resource.val.length = envs.val.length ∧
      r.context.val.length = envs.val.length ⦄ := by
  unfold classes.env_ids
  dsimp only
  generalize hw0 : alloc.vec.Vec.with_capacity Usize (alloc.vec.Vec.len envs) = v0
  have h0 : v0.val = [] := by rw [← hw0]; simp [alloc.vec.Vec.with_capacity]
  obtain ⟨⟨a, b, c, d⟩, hl, ha, hb, hc, hd⟩ := spec_ok_exists
    (env_ids_loop_tot envs _ v0 v0 v0 v0 (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new Usize)
      (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new Usize) 0#usize rfl (by simp) (by simp [h0])
      (by simp [h0]) (by simp [h0]) (by simp [h0]) (by simp) (by simp) (by simp) (by simp))
  rw [hl]
  simp only [Std.bind_ok, uncurry_apply_pair, WP.spec_ok]
  exact ⟨ha, hb, hc, hd⟩

/-! ## `canon_tab` -/

theorem canon_row_inner_tot (ids : classes.EnvIds) (vs : classes.VarSet) (i found : Usize)
    (reps : alloc.vec.Vec Usize) :
    ∀ (n : Nat) (j : Usize), reps.val.length - j.val = n →
      classes.canon_row_loop0_loop0 ids vs reps i found j ⦃ _ => True ⦄ := by
  have := vec_len_le reps
  clear canon_row_inner_tot
  intro n
  induction n with
  | zero => intro j hn; rw [classes.canon_row_loop0_loop0.eq_1]; tot3
  | succ n ih => intro j hn; rw [classes.canon_row_loop0_loop0.eq_1]; tot3

@[step] theorem canon_row_inner_step (ids : classes.EnvIds) (vs : classes.VarSet) (i found j : Usize)
    (reps : alloc.vec.Vec Usize) :
    classes.canon_row_loop0_loop0 ids vs reps i found j ⦃ _ => True ⦄ :=
  canon_row_inner_tot ids vs i found reps _ j rfl

theorem canon_row_loop_tot (ids : classes.EnvIds) (n : Usize) (vs : classes.VarSet) :
    ∀ (m : Nat) (row reps : alloc.vec.Vec Usize) (i : Usize), n.val - i.val = m → i.val ≤ n.val →
      row.val.length = i.val → reps.val.length ≤ i.val →
      classes.canon_row_loop0 ids n vs row reps i ⦃ r => r.val.length = n.val ⦄ := by
  clear canon_row_loop_tot
  intro m
  induction m with
  | zero =>
    intro row reps i hm hi hr hp
    rw [classes.canon_row_loop0.eq_1]
    have : ¬ i < n := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]; omega
  | succ m ih =>
    intro row reps i hm hi hr hp
    rw [classes.canon_row_loop0.eq_1]
    have hlt : i < n := by scalar_tac
    simp only [hlt, ↓reduceIte]
    have := vec_len_le row
    step*
    repeat' (first | step | split)
    all_goals (simp_all; try omega)

@[step] theorem canon_row_spec (ids : classes.EnvIds) (code n : Usize) :
    classes.canon_row ids code n ⦃ r => r.val.length = n.val ⦄ := by
  unfold classes.canon_row
  obtain ⟨vs, hvs, -⟩ := spec_ok_exists (vs_of_code_spec code)
  rw [hvs, Std.bind_ok]
  exact canon_row_loop_tot ids n vs _ _ _ 0#usize rfl (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) (by simp)

theorem canon_tab_loop_tot (ids : classes.EnvIds) (n : Usize) :
    ∀ (m : Nat) (out : alloc.vec.Vec (alloc.vec.Vec Usize)) (c : Usize), 16 - c.val = m →
      c.val ≤ 16 → out.val.length = c.val →
      classes.canon_tab_loop ids n out c ⦃ r => r.val.length = 16 ⦄ := by
  clear canon_tab_loop_tot
  intro m
  induction m with
  | zero =>
    intro out c hm hc ho
    rw [classes.canon_tab_loop.eq_1]
    have : ¬ c < 16#usize := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]; omega
  | succ m ih =>
    intro out c hm hc ho
    rw [classes.canon_tab_loop.eq_1]
    have hlt : c < 16#usize := by scalar_tac
    simp only [hlt, ↓reduceIte]
    step*
    all_goals (simp_all; try omega)

@[step] theorem canon_tab_spec (ids : classes.EnvIds) (n : Usize) :
    classes.canon_tab ids n ⦃ r => r.val.length = 16 ⦄ := by
  unfold classes.canon_tab
  exact canon_tab_loop_tot ids n _ _ 0#usize rfl (by simp) (by simp [alloc.vec.Vec.with_capacity])

@[step] theorem canon_of_envs_spec (envs : alloc.vec.Vec types.Env) :
    classes.canon_of_envs envs ⦃ r => r.val.length = 16 ⦄ := by
  unfold classes.canon_of_envs; step*

/-! ## `group_first_fit` -/

theorem caps_eq_loop_tot (a b : alloc.vec.Vec types.Cap) (hab : a.val.length = b.val.length) :
    ∀ (m : Nat) (i : Usize), a.val.length - i.val = m →
      classes.caps_eq_loop a b i ⦃ _ => True ⦄ := by
  have := vec_len_le a
  clear caps_eq_loop_tot
  intro m
  induction m with
  | zero =>
    intro i hm
    rw [classes.caps_eq_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len a := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ m ih =>
    intro i hm
    rw [classes.caps_eq_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len a := by rw [usize_lt_len]; omega
    have hlt' : i.val < a.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok, index_ok _ _ (by omega), Std.bind_ok]
    obtain ⟨b1, hb1, -⟩ := spec_ok_exists (cap_eq_spec a.val[i.val] b.val[i.val])
    rw [hb1, Std.bind_ok]
    cases b1
    · simp
    · simp only [↓reduceIte]
      obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
      rw [hi2, Std.bind_ok]
      exact ih i2 (by omega)

@[step] theorem caps_eq_spec (a b : alloc.vec.Vec types.Cap) : classes.caps_eq a b ⦃ _ => True ⦄ := by
  unfold classes.caps_eq
  dsimp only
  by_cases h : a.val.length = b.val.length
  · have : ¬ (alloc.vec.Vec.len a != alloc.vec.Vec.len b) = true := by
      simp [alloc.vec.Vec.len, h]
    simp only [this, ↓reduceIte]
    exact caps_eq_loop_tot a b h _ 0#usize rfl
  · have : (alloc.vec.Vec.len a != alloc.vec.Vec.len b) = true := by
      simp [alloc.vec.Vec.len]
      intro hh; apply h; scalar_tac
    simp [this]

@[step] theorem same_key_tot (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (code : Usize)
    (idx : alloc.vec.Vec Usize) (sts : alloc.vec.Vec types.In) (r n : Usize)
    (c : alloc.vec.Vec types.Cap) : classes.same_key canon code idx sts r n c ⦃ _ => True ⦄ := by
  unfold classes.same_key
  dsimp only
  by_cases h : r < alloc.vec.Vec.len sts
  · rw [usize_lt_len] at h
    simp only [usize_lt_len, h, ↓reduceIte]
    rw [index_ok _ _ h, Std.bind_ok]
    cases sts.val[r.val] with
    | Dead => simp
    | Live a c2 =>
      simp only
      step*
  · simp [h]

theorem scan_classes_loop_tot (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (code : Usize)
    (idx : alloc.vec.Vec Usize) (sts : alloc.vec.Vec types.In) (reps : alloc.vec.Vec Usize)
    (n : Usize) (c : alloc.vec.Vec types.Cap) :
    ∀ (m : Nat) (j : Usize), reps.val.length - j.val = m →
      classes.scan_classes_loop canon code idx sts reps n c j ⦃ r =>
        ∀ k, r = some k → k.val < reps.val.length ⦄ := by
  have := vec_len_le reps
  clear scan_classes_loop_tot
  intro m
  induction m with
  | zero =>
    intro j hm
    rw [classes.scan_classes_loop.eq_1]
    have : ¬ j < alloc.vec.Vec.len reps := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    intro k hk; cases hk
  | succ m ih =>
    intro j hm
    rw [classes.scan_classes_loop.eq_1]
    have hlt : j < alloc.vec.Vec.len reps := by rw [usize_lt_len]; omega
    have hlt' : j.val < reps.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨b, hb, -⟩ := spec_ok_exists (same_key_tot canon code idx sts reps.val[j.val] n c)
    rw [hb, Std.bind_ok]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
      rw [hj1, Std.bind_ok]
      exact ih j1 (by omega)
    · simp only [↓reduceIte, WP.spec_ok]
      intro k hk; cases hk; exact hlt'

@[step] theorem scan_classes_tot (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (code : Usize)
    (idx : alloc.vec.Vec Usize) (sts : alloc.vec.Vec types.In) (reps : alloc.vec.Vec Usize)
    (n : Usize) (c : alloc.vec.Vec types.Cap) :
    classes.scan_classes canon code idx sts reps n c ⦃ r =>
      ∀ k, r = some k → k.val < reps.val.length ⦄ := by
  unfold classes.scan_classes
  exact scan_classes_loop_tot canon code idx sts reps n c _ 0#usize rfl

@[step] theorem find_hit_tot (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (code : Usize)
    (idx : alloc.vec.Vec Usize) (sts : alloc.vec.Vec types.In) (reps : alloc.vec.Vec Usize)
    (slot : alloc.vec.Vec (Option Usize)) (n : Usize) (c : alloc.vec.Vec types.Cap) :
    classes.find_hit canon code idx sts reps slot n c ⦃ r =>
      ∀ k, r.1 = some k → k.val < reps.val.length ⦄ := by
  unfold classes.find_hit
  dsimp only
  by_cases hn : n < alloc.vec.Vec.len slot
  · rw [usize_lt_len] at hn
    simp only [usize_lt_len, hn, ↓reduceIte]
    rw [index_ok _ _ hn, Std.bind_ok]
    cases hsl : slot.val[n.val] with
    | none => simp
    | some h =>
      simp only
      by_cases hh : h < alloc.vec.Vec.len reps
      · rw [usize_lt_len] at hh
        simp only [usize_lt_len, hh, ↓reduceIte]
        rw [index_ok _ _ hh, Std.bind_ok]
        obtain ⟨b, hb, -⟩ := spec_ok_exists (same_key_tot canon code idx sts reps.val[h.val] n c)
        rw [hb, Std.bind_ok]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨o, ho, hk⟩ := spec_ok_exists (scan_classes_tot canon code idx sts reps n c)
          rw [ho, Std.bind_ok, WP.spec_ok]; exact hk
        · simp only [↓reduceIte, WP.spec_ok]
          intro k hk; cases hk; exact hh
      · have hh' : ¬ h.val < reps.val.length := by rwa [usize_lt_len] at hh
        simp only [hh', ↓reduceIte]
        obtain ⟨o, ho, hk⟩ := spec_ok_exists (scan_classes_tot canon code idx sts reps n c)
        rw [ho, Std.bind_ok, WP.spec_ok]; exact hk
  · simp only [hn, ↓reduceIte]
    obtain ⟨o, ho, hk⟩ := spec_ok_exists (scan_classes_tot canon code idx sts reps n c)
    rw [ho, Std.bind_ok, WP.spec_ok]; exact hk

@[step] theorem class_of_tot (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (code : Usize)
    (idx : alloc.vec.Vec Usize) (sts : alloc.vec.Vec types.In) (i : Usize)
    (reps : alloc.vec.Vec Usize) (slot : alloc.vec.Vec (Option Usize)) (dead : Option Usize)
    (hi : i.val < sts.val.length) :
    classes.class_of canon code idx sts i reps slot dead ⦃ r =>
      r.2.1.val.length = slot.val.length ⦄ := by
  unfold classes.class_of
  rw [index_ok _ _ hi, Std.bind_ok]
  cases sts.val[i.val] with
  | Dead => cases dead <;> simp
  | Live a c =>
    simp only
    step*
    by_cases hf : fresh = true
    · simp only [hf, ↓reduceIte]
      by_cases hn : n < alloc.vec.Vec.len slot
      · simp only [hn, ↓reduceIte]
        have hn' : n.val < slot.val.length := by rw [usize_lt_len] at hn; exact hn
        obtain ⟨back, hm, hb⟩ := index_mut_ok slot n hn'
        rw [alloc.vec.Vec.index_mut_slice_index] at hm
        rw [hm]
        simp only [Std.bind_ok, uncurry_apply_pair, WP.spec_ok]
        rw [hb]; simp
      · simp [hn]
    · simp [hf]

theorem group_first_fit_loop0_tot (ns : Usize) :
    ∀ (m : Nat) (slot : alloc.vec.Vec (Option Usize)) (s : Usize), ns.val - s.val = m →
      slot.val.length = s.val → s.val ≤ ns.val →
      classes.group_first_fit_loop0 ns slot s ⦃ r => r.val.length = ns.val ⦄ := by
  clear group_first_fit_loop0_tot
  intro m
  induction m with
  | zero =>
    intro slot s hm hs hle
    rw [classes.group_first_fit_loop0.eq_1]
    have : ¬ s < ns := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]; omega
  | succ m ih =>
    intro slot s hm hs hle
    rw [classes.group_first_fit_loop0.eq_1]
    have hlt : s < ns := by scalar_tac
    simp only [hlt, ↓reduceIte]
    step*
    all_goals (simp_all; try omega)

theorem group_first_fit_loop1_tot (canon : alloc.vec.Vec (alloc.vec.Vec Usize))
    (idx : alloc.vec.Vec Usize) (sts : alloc.vec.Vec types.In) (code : Usize) :
    ∀ (m : Nat) (slot : alloc.vec.Vec (Option Usize)) (reps own : alloc.vec.Vec Usize)
      (dead : Option Usize) (i : Usize), sts.val.length - i.val = m → i.val ≤ sts.val.length →
      own.val.length = i.val → reps.val.length ≤ i.val →
      (∀ j (hj : j < reps.val.length), reps.val[j].val < i.val) →
      classes.group_first_fit_loop1 canon idx sts code slot reps own dead i ⦃ r =>
        r.2.val.length = sts.val.length ∧
        ∀ j (hj : j < r.1.val.length), r.1.val[j].val < sts.val.length ⦄ := by
  have := vec_len_le sts
  clear group_first_fit_loop1_tot
  intro m
  induction m with
  | zero =>
    intro slot reps own dead i hm hi ho hr hb
    rw [classes.group_first_fit_loop1.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, fun j hj => by have := hb j hj; omega⟩
  | succ m ih =>
    intro slot reps own dead i hm hi ho hr hb
    rw [classes.group_first_fit_loop1.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    obtain ⟨⟨k, slot1, dead1⟩, hc, -⟩ := spec_ok_exists
      (class_of_tot canon code idx sts i reps slot dead hlt')
    rw [hc]
    simp only [Std.bind_ok, uncurry_apply_pair]
    obtain ⟨own1, hown1, eown1⟩ := push_ok own k (by omega)
    rw [hown1, Std.bind_ok]
    obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by omega)
    have key : ∃ reps1, (if k = alloc.vec.Vec.len reps then alloc.vec.Vec.push reps i else ok reps)
        = ok reps1 ∧ reps1.val.length ≤ i3.val ∧
        ∀ j (hj : j < reps1.val.length), reps1.val[j].val < i3.val := by
      by_cases hk : k = alloc.vec.Vec.len reps
      · obtain ⟨r1, hr1, er1⟩ := push_ok reps i (by omega)
        refine ⟨r1, by simp only [hk, ↓reduceIte]; exact hr1, by rw [er1]; simp; omega, ?_⟩
        intro j hj
        have hj2 : j < reps.val.length + 1 := by rw [er1] at hj; simpa using hj
        by_cases hj' : j < reps.val.length
        · simp only [er1, List.getElem_append_left hj']
          have := hb j hj'; omega
        · have : j = reps.val.length := by omega
          subst this
          simp [er1]; omega
      · refine ⟨reps, by simp only [hk, ↓reduceIte], by omega, fun j hj => ?_⟩
        have := hb j hj; omega
    obtain ⟨reps1, hreps1, hl1, hb1⟩ := key
    rw [hreps1, Std.bind_ok, hi3, Std.bind_ok]
    exact ih slot1 reps1 own1 dead1 i3 (by omega) (by omega) (by rw [eown1]; simp; omega) hl1 hb1

@[step] theorem group_first_fit_spec (vs : classes.VarSet)
    (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (nenv : Usize) (idx : alloc.vec.Vec Usize)
    (sts : alloc.vec.Vec types.In) :
    classes.group_first_fit vs canon nenv idx sts ⦃ r =>
      r.2.val.length = sts.val.length ∧
      ∀ j (hj : j < r.1.val.length), r.1.val[j].val < sts.val.length ⦄ := by
  unfold classes.group_first_fit
  obtain ⟨code, hcode, -⟩ := spec_ok_exists (vs_code_spec vs)
  rw [hcode, Std.bind_ok]
  dsimp only
  have hns : ∃ ns : Usize, (if sts.len > 16#usize then ok nenv else ok 0#usize : Result Usize) = ok ns := by
    by_cases h : sts.len > 16#usize
    · exact ⟨nenv, by simp [h]⟩
    · exact ⟨0#usize, by simp [h]⟩
  obtain ⟨ns, hns⟩ := hns
  rw [hns, Std.bind_ok]
  obtain ⟨slot1, hslot, -⟩ := spec_ok_exists
    (group_first_fit_loop0_tot ns _ (alloc.vec.Vec.with_capacity (Option Usize) ns) 0#usize rfl
      (by simp [alloc.vec.Vec.with_capacity]) (by simp))
  rw [hslot, Std.bind_ok]
  exact group_first_fit_loop1_tot canon idx sts code _ slot1 _ _ none 0#usize rfl (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity])

end CedarcProofs
