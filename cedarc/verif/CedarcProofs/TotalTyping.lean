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
import CedarcProofs.TotalWalkC
import CedarcProofs.TotalValidate
import CedarcProofs.TotalWellFormed
import CedarcProofs.Typing

/-!
# Totality of `typing.rs`

The loops of the typing pass and the two top-level theorems: `type_policies_total` and
`type_policies_complete`.

The only bound is `typingMeas ps.val s ≤ Usize.max` (`TotalTypingBound.lean`): the number of
environments and the size of the expression of each policy. The input capabilities of the root
entries are empty (`AllInCap 0`), so `atype_all_spec` and `atype_all_c_spec` apply with `I = 0` and
the hypothesis `xsz x ≤ Usize.max`, where `xsz x = polMeas p` (`policy_to_expr_size`).

`type_policies_complete` follows from totality and `type_policies_rel` (`Typing.lean`): the
kernel returns `ok r`, `r` is related to the result of `typePolicies`, and `r = .Err _` would
relate to a Lean error.
-/
open Aeneas Aeneas.Std Result
namespace CedarcProofs
open cedarc_kernel

/-! ## Loops that build vectors -/

private theorem with_cap_nil {α : Type} (n : Usize) :
    (alloc.vec.Vec.with_capacity α n).val = [] := by
  simp [alloc.vec.Vec.with_capacity]

/-- `root_ins`: one live entry with empty capabilities per environment. -/
theorem root_ins_loop_spec (envs : alloc.vec.Vec types.Env) (x : types.Expr) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.In) (i : Usize),
      envs.val.length - i.val = n → i.val ≤ envs.val.length → out.val.length = i.val →
      AllInCap 0 out.val →
      typing.root_ins_loop envs x out i ⦃ r =>
        r.val.length = envs.val.length ∧ AllInCap 0 r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro out i hn hi ho ao
    rw [typing.root_ins_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len envs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro out i hn hi ho ao
    rw [typing.root_ins_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len envs := by rw [usize_lt_len]; omega
    have hlt' : i.val < envs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le envs
    rw [index_ok envs i hlt']
    obtain ⟨e1, he1, -⟩ := spec_ok_exists (subst_spec (envs.val[i.val]'hlt') x)
    simp only [Std.bind_ok, he1]
    obtain ⟨o1, ho1, eo1⟩ := push_ok out (types.In.Live e1 (alloc.vec.Vec.new types.Cap)) (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    refine ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega) ?_
    rw [eo1]
    exact ao.push (by simp [InCap, alloc.vec.Vec.new])

theorem root_ins_spec (envs : alloc.vec.Vec types.Env) (x : types.Expr) :
    typing.root_ins envs x ⦃ r => r.val.length = envs.val.length ∧ AllInCap 0 r.val ⦄ := by
  unfold typing.root_ins
  dsimp only
  exact root_ins_loop_spec envs x _ _ 0#usize rfl (by simp) (by simp [with_cap_nil])
    (by simp [with_cap_nil, AllInCap])

@[step] theorem res_of_spec (r : types.Out) : walk.res_of r ⦃ _ => True ⦄ := by
  unfold walk.res_of; cases r <;> simp

theorem res_ofs_loop_spec :
    ∀ (n : Nat) (rs out : alloc.vec.Vec types.Out) (i : Usize),
      rs.val.length - i.val = n → i.val ≤ rs.val.length → out.val.length = i.val →
      typing.res_ofs_loop rs out i ⦃ r => r.val.length = i.val + n ⦄ := by
  intro n
  induction n with
  | zero =>
    intro rs out i hn hi ho
    rw [typing.res_ofs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len rs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    omega
  | succ n ih =>
    intro rs out i hn hi ho
    rw [typing.res_ofs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len rs := by rw [usize_lt_len]; omega
    have hlt' : i.val < rs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le rs
    obtain ⟨⟨o, rs1⟩, ho1, hl1⟩ := spec_ok_exists (take_out_spec rs i hlt')
    obtain ⟨o1, hoo, -⟩ := spec_ok_exists (res_of_spec o)
    obtain ⟨o2, ho2, eo2⟩ := push_ok out o1 (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    simp only [ho1, Std.bind_ok]
    simp [hoo, ho2, hi1]
    simp only at hl1
    refine WP.spec_mono (ih rs1 o2 i1 (by omega) (by omega) (by rw [eo2]; simp; omega)) ?_
    intro r hr; omega

theorem res_ofs_spec (rs : alloc.vec.Vec types.Out) :
    typing.res_ofs rs ⦃ r => r.val.length = rs.val.length ⦄ := by
  unfold typing.res_ofs
  dsimp only
  refine WP.spec_mono (res_ofs_loop_spec _ rs _ 0#usize rfl (by simp) (by simp [with_cap_nil])) ?_
  intro r hr; simpa using hr

theorem raw_ins_loop_spec (n : Usize) :
    ∀ (k : Nat) (out : alloc.vec.Vec types.In) (i : Usize),
      n.val - i.val = k → i.val ≤ n.val → out.val.length = i.val →
      typing.raw_ins_loop n out i ⦃ r => r.val.length = n.val ⦄ := by
  intro k
  induction k with
  | zero =>
    intro out i hn hi ho
    rw [typing.raw_ins_loop.eq_1]
    have : ¬ i < n := by rw [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    omega
  | succ k ih =>
    intro out i hn hi ho
    rw [typing.raw_ins_loop.eq_1]
    have hlt : i < n := by rw [UScalar.lt_equiv]; omega
    simp only [hlt, ↓reduceIte]
    have := vec_len_le out
    have : n.val ≤ Usize.max := by scalar_tac
    obtain ⟨o1, ho1, eo1⟩ := push_ok out
      (types.In.Live (types.Expr.Lit (types.Prim.Bool false)) (alloc.vec.Vec.new types.Cap)) (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    exact ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega)

theorem raw_ins_spec (n : Usize) : typing.raw_ins n ⦃ r => r.val.length = n.val ⦄ := by
  unfold typing.raw_ins
  dsimp only
  exact raw_ins_loop_spec n n.val _ 0#usize (by simp) (by simp) (by simp [with_cap_nil])

theorem range_idx_loop_spec (n : Usize) :
    ∀ (k : Nat) (out : alloc.vec.Vec Usize) (i : Usize),
      n.val - i.val = k → i.val ≤ n.val → out.val.length = i.val →
      (∀ q (hq : q < out.val.length), out.val[q] = q) →
      typing.range_idx_loop n out i ⦃ r =>
        r.val.length = n.val ∧ ∀ q (hq : q < r.val.length), r.val[q] < n.val ⦄ := by
  intro k
  induction k with
  | zero =>
    intro out i hn hi ho hq
    rw [typing.range_idx_loop.eq_1]
    have : ¬ i < n := by rw [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    refine ⟨by omega, fun q h => ?_⟩
    rw [hq q h]; omega
  | succ k ih =>
    intro out i hn hi ho hq
    rw [typing.range_idx_loop.eq_1]
    have hlt : i < n := by rw [UScalar.lt_equiv]; omega
    simp only [hlt, ↓reduceIte]
    have := vec_len_le out
    have : n.val ≤ Usize.max := by scalar_tac
    obtain ⟨o1, ho1, eo1⟩ := push_ok out i (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    refine ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega) ?_
    intro q hqq
    have hqq' : q < out.val.length + 1 := by rw [eo1] at hqq; simpa using hqq
    simp only [eo1, List.getElem_append]
    by_cases hc : q < out.val.length
    · simp [hc, hq q hc]
    · simp [hc]; omega

theorem range_idx_spec (n : Usize) :
    typing.range_idx n ⦃ r =>
      r.val.length = n.val ∧ ∀ q (hq : q < r.val.length), r.val[q] < n.val ⦄ := by
  unfold typing.range_idx
  dsimp only
  exact range_idx_loop_spec n n.val _ 0#usize (by simp) (by simp) (by simp [with_cap_nil])
    (by simp [with_cap_nil])

/-! ## Root inputs of the grouped walk -/

theorem root_expr_spec (envs : alloc.vec.Vec types.Env) (x : types.Expr) (vt : classes.VTree)
    (r a : Usize) (slot : alloc.vec.Vec (Option types.Expr)) (hr : r.val < envs.val.length) :
    typing.root_expr envs x vt r a slot ⦃ _ => True ⦄ := by
  unfold typing.root_expr
  by_cases h : a.val < slot.val.length
  · simp only [h, ↓reduceIte]
    rw [index_ok slot a h]
    simp only [Std.bind_ok]
    rcases slot.val[a.val]'h with _ | e
    · simp only [Std.bind_ok]
      step*
    · simp only [Std.bind_ok, clone_expr_total]
      step*
  · simp only [h, ↓reduceIte]
    step*

theorem root_ins_c_loop0_tot (nenv : Usize) :
    ∀ (n : Nat) (slot : alloc.vec.Vec (Option types.Expr)) (s : Usize),
      nenv.val - s.val = n → s.val ≤ nenv.val → slot.val.length = s.val →
      typing.root_ins_c_loop0 nenv slot s ⦃ _ => True ⦄ := by
  intro n
  induction n with
  | zero =>
    intro slot s hn hi ho
    rw [typing.root_ins_c_loop0.eq_1]
    have : ¬ s < nenv := by rw [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro slot s hn hi ho
    rw [typing.root_ins_c_loop0.eq_1]
    have hlt : s < nenv := by rw [UScalar.lt_equiv]; omega
    simp only [hlt, ↓reduceIte]
    have : nenv.val ≤ Usize.max := by scalar_tac
    obtain ⟨o1, ho1, eo1⟩ := push_ok slot none (by omega)
    obtain ⟨s1, hs1, es1⟩ := add1_ok s (by omega)
    simp only [ho1, hs1, Std.bind_ok]
    exact ih o1 s1 (by omega) (by omega) (by rw [eo1]; simp; omega)

theorem root_ins_c_loop1_spec (envs : alloc.vec.Vec types.Env) (x : types.Expr) (vt : classes.VTree)
    (reps : alloc.vec.Vec Usize) (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) :
    ∀ (n : Nat) (slot : alloc.vec.Vec (Option types.Expr)) (out : alloc.vec.Vec types.In) (j : Usize),
      reps.val.length - j.val = n → j.val ≤ reps.val.length → out.val.length = j.val →
      AllInCap 0 out.val →
      typing.root_ins_c_loop1 envs x vt reps canon slot out j ⦃ r =>
        r.val.length = reps.val.length ∧ AllInCap 0 r.val ⦄ := by
  have hrl := vec_len_le reps
  intro n
  induction n with
  | zero =>
    intro slot out j hn hi ho ao
    rw [typing.root_ins_c_loop1.eq_1]
    have : ¬ j < alloc.vec.Vec.len reps := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro slot out j hn hi ho ao
    rw [typing.root_ins_c_loop1.eq_1]
    have hlt : j < alloc.vec.Vec.len reps := by rw [usize_lt_len]; omega
    have hlt' : j.val < reps.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok reps j hlt']
    simp only [Std.bind_ok]
    obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
    by_cases hr : reps.val[j.val]'hlt' < alloc.vec.Vec.len envs
    · rw [usize_lt_len] at hr
      simp only [usize_lt_len, hr, ↓reduceIte]
      obtain ⟨a, ha, -⟩ := spec_ok_exists (canon_at_spec canon 2#usize (reps.val[j.val]'hlt'))
      obtain ⟨⟨e, slot2⟩, he, -⟩ := spec_ok_exists
        (root_expr_spec envs x vt (reps.val[j.val]'hlt') a slot hr)
      obtain ⟨o1, ho1, eo1⟩ := push_ok out (types.In.Live e (alloc.vec.Vec.new types.Cap)) (by omega)
      simp only [ha, Std.bind_ok, he]
      simp [ho1, hj1]
      refine ih slot2 o1 j1 (by omega) (by omega) (by rw [eo1]; simp; omega) ?_
      rw [eo1]
      exact ao.push (by simp [InCap, alloc.vec.Vec.new])
    · rw [usize_lt_len] at hr
      simp only [usize_lt_len, hr, ↓reduceIte]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out types.In.Dead (by omega)
      simp only [ho1, Std.bind_ok, hj1]
      refine ih slot o1 j1 (by omega) (by omega) (by rw [eo1]; simp; omega) ?_
      rw [eo1]
      exact ao.push (by simp [InCap])

theorem root_ins_c_spec (envs : alloc.vec.Vec types.Env) (x : types.Expr) (vt : classes.VTree)
    (reps : alloc.vec.Vec Usize) (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (nenv : Usize) :
    typing.root_ins_c envs x vt reps canon nenv ⦃ r =>
      r.val.length = reps.val.length ∧ AllInCap 0 r.val ⦄ := by
  unfold typing.root_ins_c
  obtain ⟨s, hs, -⟩ := spec_ok_exists (root_ins_c_loop0_tot nenv nenv.val
    (alloc.vec.Vec.with_capacity (Option types.Expr) nenv) 0#usize (by simp) (by simp)
    (by simp [alloc.vec.Vec.with_capacity]))
  simp only [hs, Std.bind_ok]
  exact root_ins_c_loop1_spec envs x vt reps canon _ _ _ 0#usize rfl (by simp) (by simp [with_cap_nil])
    (by simp [with_cap_nil, AllInCap])

theorem root_envs_c_loop_spec (envs : alloc.vec.Vec types.Env) (reps : alloc.vec.Vec Usize)
    (hb : ∀ k (hk : k < reps.val.length), reps.val[k].val < envs.val.length) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Env) (j : Usize),
      reps.val.length - j.val = n → j.val ≤ reps.val.length → out.val.length = j.val →
      typing.root_envs_c_loop envs reps out j ⦃ r => r.val.length = reps.val.length ⦄ := by
  have hrl := vec_len_le reps
  intro n
  induction n with
  | zero =>
    intro out j hn hi ho
    rw [typing.root_envs_c_loop.eq_1]
    have : ¬ j < alloc.vec.Vec.len reps := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    omega
  | succ n ih =>
    intro out j hn hi ho
    rw [typing.root_envs_c_loop.eq_1]
    have hlt : j < alloc.vec.Vec.len reps := by rw [usize_lt_len]; omega
    have hlt' : j.val < reps.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok reps j hlt']
    simp only [Std.bind_ok]
    have hr := hb j.val hlt'
    rw [index_ok envs _ hr]
    simp only [Std.bind_ok, clone_env_total]
    obtain ⟨o1, ho1, eo1⟩ := push_ok out (envs.val[(reps.val[j.val]'hlt').val]'hr) (by omega)
    obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
    simp only [ho1, hj1, Std.bind_ok]
    exact ih o1 j1 (by omega) (by omega) (by rw [eo1]; simp; omega)

theorem root_envs_c_spec (envs : alloc.vec.Vec types.Env) (reps : alloc.vec.Vec Usize)
    (hb : ∀ k (hk : k < reps.val.length), reps.val[k].val < envs.val.length) :
    typing.root_envs_c envs reps ⦃ r => r.val.length = reps.val.length ⦄ := by
  unfold typing.root_envs_c
  exact root_envs_c_loop_spec envs reps hb _ _ 0#usize rfl (by simp) (by simp [with_cap_nil])

/-! ## Root checks and the loops over policies -/

@[step] theorem check_names_spec (schema : types.Schema) (i : Usize) (p : types.Policy) :
    typing.check_names schema i p ⦃ _ => True ⦄ := by
  unfold typing.check_names
  obtain ⟨x, hx, -⟩ := spec_ok_exists (policy_to_expr_size p)
  obtain ⟨c, hc, -⟩ := spec_ok_exists (check_entities_spec schema x)
  rw [hx, Std.bind_ok, hc, Std.bind_ok]
  cases c <;> simp

@[step] theorem check_root_spec (p e : Usize) (r : types.Out) :
    typing.check_root p e r ⦃ _ => True ⦄ := by
  unfold typing.check_root
  cases r with
  | Typed s a b =>
    simp only [alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref, Std.bind_ok]
    obtain ⟨c, hc, -⟩ := spec_ok_exists (subty_spec s.ty (types.CedarType.Bool types.BoolType.AnyBool))
    rw [hc, Std.bind_ok]
    split <;> simp
  | Dead => simp
  | Error => simp

theorem merged_in_loop_spec (i : Usize) (m : types.MTypedExpr) (rs : alloc.vec.Vec types.Out) :
    ∀ (n : Nat) (e : Usize), rs.val.length - e.val = n → e.val ≤ rs.val.length →
      typing.merged_in_loop i m rs e ⦃ _ => True ⦄ := by
  have hrl := vec_len_le rs
  intro n
  induction n with
  | zero =>
    intro e hn hi
    rw [typing.merged_in_loop.eq_1]
    have : ¬ e < alloc.vec.Vec.len rs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro e hn hi
    rw [typing.merged_in_loop.eq_1]
    have hlt : e < alloc.vec.Vec.len rs := by rw [usize_lt_len]; omega
    have hlt' : e.val < rs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok rs e hlt']
    simp only [Std.bind_ok]
    obtain ⟨c, hc, -⟩ := spec_ok_exists (check_root_spec i e (rs.val[e.val]'hlt'))
    rw [hc, Std.bind_ok]
    obtain ⟨e1, he1, ee1⟩ := add1_ok e (by omega)
    rcases c with u | err
    · simp only [he1, Std.bind_ok]
      exact ih e1 (by omega) (by omega)
    · simp

theorem merged_in_c_loop_spec (i : Usize) (m : types.MTypedExpr) (rs : alloc.vec.Vec types.Out)
    (mem : alloc.vec.Vec Usize) :
    ∀ (n : Nat) (e : Usize), mem.val.length - e.val = n → e.val ≤ mem.val.length →
      typing.merged_in_c_loop i m rs mem e ⦃ _ => True ⦄ := by
  have hrl := vec_len_le mem
  intro n
  induction n with
  | zero =>
    intro e hn hi
    rw [typing.merged_in_c_loop.eq_1]
    have : ¬ e < alloc.vec.Vec.len mem := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro e hn hi
    rw [typing.merged_in_c_loop.eq_1]
    have hlt : e < alloc.vec.Vec.len mem := by rw [usize_lt_len]; omega
    have hlt' : e.val < mem.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok mem e hlt']
    simp only [Std.bind_ok]
    by_cases hk : mem.val[e.val]'hlt' < alloc.vec.Vec.len rs
    · rw [usize_lt_len] at hk
      simp only [usize_lt_len, hk, ↓reduceIte]
      rw [index_ok rs _ hk]
      simp only [Std.bind_ok]
      obtain ⟨c, hc, -⟩ := spec_ok_exists (check_root_spec i e (rs.val[(mem.val[e.val]'hlt').val]'hk))
      rw [hc, Std.bind_ok]
      obtain ⟨e1, he1, ee1⟩ := add1_ok e (by omega)
      rcases c with u | err
      · simp only [he1, Std.bind_ok]
        exact ih e1 (by omega) (by omega)
      · simp
    · rw [usize_lt_len] at hk
      simp [usize_lt_len, hk]

theorem check_names_all_loop_spec (schema : types.Schema) (ps : alloc.vec.Vec types.Policy) :
    ∀ (n : Nat) (i : Usize), ps.val.length - i.val = n → i.val ≤ ps.val.length →
      typing.check_names_all_loop schema ps i ⦃ _ => True ⦄ := by
  have hrl := vec_len_le ps
  intro n
  induction n with
  | zero =>
    intro i hn hi
    rw [typing.check_names_all_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro i hn hi
    rw [typing.check_names_all_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; omega
    have hlt' : i.val < ps.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok ps i hlt']
    simp only [Std.bind_ok]
    obtain ⟨c, hc, -⟩ := spec_ok_exists (check_names_spec schema i (ps.val[i.val]'hlt'))
    rw [hc, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rcases c with u | err
    · simp only [hi1, Std.bind_ok]
      exact ih i1 (by omega) (by omega)
    · simp

/-! ## Typing one policy and the set -/

/-- `type_all_in` returns `ok` when the size of the expression of the policy fits in a `Vec`. -/
theorem type_all_in_spec (p : types.Policy) (envs : alloc.vec.Vec types.Env)
    (h : polMeas p ≤ Usize.max) : typing.type_all_in p envs ⦃ _ => True ⦄ := by
  unfold typing.type_all_in
  obtain ⟨x, hx, ex⟩ := spec_ok_exists (policy_to_expr_size p)
  obtain ⟨sts, hs, hl, hc⟩ := spec_ok_exists (root_ins_spec envs x)
  obtain ⟨⟨m, rs⟩, hw, -⟩ := spec_ok_exists
    (atype_all_spec x envs sts 0 hl.symm hc (by omega))
  obtain ⟨v, hv, -⟩ := spec_ok_exists (res_ofs_spec rs)
  simp [hx, hs, hw, hv]

/-- `type_all_in_c` returns `ok` under the same hypothesis. No hypothesis on `canon`: `canon_at`
    checks its indices and `group_first_fit` does not read `canon` out of range. -/
theorem type_all_in_c_spec (p : types.Policy) (envs : alloc.vec.Vec types.Env)
    (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (h : polMeas p ≤ Usize.max) :
    typing.type_all_in_c p envs canon ⦃ _ => True ⦄ := by
  unfold typing.type_all_in_c
  dsimp only
  by_cases hn : alloc.vec.Vec.len envs ≤ 1#usize
  · simp only [hn, ↓reduceIte]
    obtain ⟨⟨m, rs⟩, hw, -⟩ := spec_ok_exists (type_all_in_spec p envs h)
    obtain ⟨v, hv, -⟩ := spec_ok_exists (range_idx_spec (alloc.vec.Vec.len envs))
    simp [hw, hv]
  · simp only [hn, ↓reduceIte]
    obtain ⟨x, hx, ex⟩ := spec_ok_exists (policy_to_expr_size p)
    obtain ⟨vt, hvt, -⟩ := spec_ok_exists (vtree_of_spec x)
    obtain ⟨v, hv, -⟩ := spec_ok_exists (range_idx_spec (alloc.vec.Vec.len envs))
    obtain ⟨v1, hv1, hl1⟩ := spec_ok_exists (raw_ins_spec (alloc.vec.Vec.len envs))
    obtain ⟨⟨reps, own⟩, hg, hown, hreps⟩ := spec_ok_exists
      (group_first_fit_spec vt.vs canon (alloc.vec.Vec.len envs) v v1)
    obtain ⟨sts, hs, hsl, hsc⟩ := spec_ok_exists
      (root_ins_c_spec envs x vt reps canon (alloc.vec.Vec.len envs))
    have hb : ∀ k (hk : k < reps.val.length), reps.val[k].val < envs.val.length := by
      intro k hk
      have := hreps k hk
      simpa [alloc.vec.Vec.len, hl1] using this
    obtain ⟨ea, hea, hel⟩ := spec_ok_exists (root_envs_c_spec envs reps hb)
    obtain ⟨⟨m, rs⟩, hw, -⟩ := spec_ok_exists
      (atype_all_c_spec x vt ea (alloc.vec.Vec.len envs) canon reps sts own 0 hsl.symm
        (by omega) hsc (by omega))
    obtain ⟨v2, hv2, -⟩ := spec_ok_exists (res_ofs_spec rs)
    simp [hx, hvt, hv, hv1, hg, hs, hea, hw, hv2]

theorem merged_in_c_spec (i : Usize) (p : types.Policy) (envs : alloc.vec.Vec types.Env)
    (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (h : polMeas p ≤ Usize.max) :
    typing.merged_in_c i p envs canon ⦃ _ => True ⦄ := by
  unfold typing.merged_in_c
  obtain ⟨⟨m, rs, mem⟩, hw, -⟩ := spec_ok_exists (type_all_in_c_spec p envs canon h)
  simp only [hw, Std.bind_ok]
  exact merged_in_c_loop_spec i m rs mem _ 0#usize rfl (by simp)

theorem merged_in_all_c_loop_spec (ps : alloc.vec.Vec types.Policy) (envs : alloc.vec.Vec types.Env)
    (canon : alloc.vec.Vec (alloc.vec.Vec Usize))
    (hp : ∀ q (hq : q < ps.val.length), polMeas ps.val[q] ≤ Usize.max) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.MTypedExpr) (i : Usize),
      ps.val.length - i.val = n → i.val ≤ ps.val.length → out.val.length = i.val →
      typing.merged_in_all_c_loop ps envs canon out i ⦃ _ => True ⦄ := by
  have hrl := vec_len_le ps
  intro n
  induction n with
  | zero =>
    intro out i hn hi ho
    rw [typing.merged_in_all_c_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro out i hn hi ho
    rw [typing.merged_in_all_c_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; omega
    have hlt' : i.val < ps.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok ps i hlt']
    simp only [Std.bind_ok]
    obtain ⟨c, hc, -⟩ := spec_ok_exists (merged_in_c_spec i (ps.val[i.val]'hlt') envs canon (hp _ hlt'))
    rw [hc, Std.bind_ok]
    rcases c with m | err
    · obtain ⟨o1, ho1, eo1⟩ := push_ok out m (by omega)
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      simp only [ho1, hi1, Std.bind_ok]
      exact ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega)
    · simp

theorem merged_in_all_c_spec (ps : alloc.vec.Vec types.Policy) (envs : alloc.vec.Vec types.Env)
    (canon : alloc.vec.Vec (alloc.vec.Vec Usize))
    (hp : ∀ q (hq : q < ps.val.length), polMeas ps.val[q] ≤ Usize.max) :
    typing.merged_in_all_c ps envs canon ⦃ _ => True ⦄ := by
  unfold typing.merged_in_all_c
  exact merged_in_all_c_loop_spec ps envs canon hp _ _ 0#usize rfl (by simp) (by simp [with_cap_nil])

/-! ## The theorems -/

/-- The typing pass of the kernel returns `ok` (no Aeneas failure, no divergence) on every input
    with `typingMeas ps.val s ≤ Usize.max`. No hypothesis on the schema or the policies. -/
theorem type_policies_total (ps : alloc.vec.Vec types.Policy) (s : types.Schema)
    (h : typingMeas ps.val s ≤ Usize.max) : typing.type_policies ps s ⦃ _ => True ⦄ := by
  have hb : envCount s.acts.val ≤ Usize.max := le_trans (le_max_left _ _) h
  have hp : ∀ q (hq : q < ps.val.length), polMeas ps.val[q] ≤ Usize.max := by
    intro q hq
    have := (foldr_max_le polMeas Usize.max ps.val).1 (le_trans (le_max_right _ _) h)
    exact this _ (List.getElem_mem hq)
  unfold typing.type_policies
  obtain ⟨r0, h0, -⟩ := spec_ok_exists (schema_wf_total s hb)
  rw [h0, Std.bind_ok]
  rcases r0 with u | e
  · dsimp only
    obtain ⟨r1, h1, -⟩ := spec_ok_exists
      (show typing.check_names_all s ps ⦃ _ => True ⦄ from by
        unfold typing.check_names_all
        exact check_names_all_loop_spec s ps _ 0#usize rfl (by simp))
    rw [h1, Std.bind_ok]
    rcases r1 with u1 | e1
    · dsimp only
      obtain ⟨envs, he, -⟩ := spec_ok_exists (environments_total s hb)
      rw [he, Std.bind_ok]
      split
      · simp
      obtain ⟨canon, hc, -⟩ : ∃ canon, (if alloc.vec.Vec.len envs > 1#usize
          then classes.canon_of_envs envs
          else ok (alloc.vec.Vec.new (alloc.vec.Vec Usize))) = ok canon ∧ True := by
        split
        · obtain ⟨c, hc, -⟩ := spec_ok_exists (canon_of_envs_spec envs); exact ⟨c, hc, trivial⟩
        · exact ⟨_, rfl, trivial⟩
      simp only [Std.bind_ok, hc]
      exact merged_in_all_c_spec ps envs canon hp
    · simp
  · simp

end CedarcProofs

open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.Merged

namespace CedarcProofs
open cedarc_kernel

/-- Completeness of the typing pass: if the Lean `typePolicies` accepts related inputs within the
    bound, the kernel returns `Ok ms` with `ms` related to the Lean result. -/
theorem type_policies_complete {ps : alloc.vec.Vec types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {s : types.Schema} {s' : Schema}
    (hs : RSchema s s') (hb : TypingFits ps' s') {ms' : List MTypedExpr}
    (h : typePolicies ps' s' = .ok ms') :
    ∃ ms, typing.type_policies ps s = ok (core.result.Result.Ok ms) ∧
      List.Forall₂ RMExpr ms.val ms' := by
  have hm : typingMeas ps.val s ≤ Usize.max := by
    rw [typingMeas_eq hp hs]; exact hb
  obtain ⟨r, hr, -⟩ := spec_ok_exists (type_policies_total ps s hm)
  have hrel := type_policies_rel hp hs hr
  rw [h] at hrel
  cases r with
  | Ok ms => exact ⟨ms, hr, hrel⟩
  | Err e => exact absurd hrel (by simp [RExc])

end CedarcProofs
