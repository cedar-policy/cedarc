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
import KernelProofs.TotalClasses

/-!
# Totality of `walk_c.rs`

`atype_all_c` groups the entries of `sts` into classes (`group_first_fit`), types one entry per
class with `atype_node_c`, and copies the results back to every entry (`expand_outs`). The
statement is the one of `atype_all` (`AtypeAllSpec`, `TotalAtypeAll.lean`): one result per entry,
and every list of every result has at most `xsz x` elements, provided the capabilities of the
inputs have at most `I` elements and `I + xsz x` fits in a `Vec` (`AtypeAllCSpec`).

The class table keeps the length of `idx` and `ea` equal to the length of `sts`. The
representatives are below `sts.len` (`group_first_fit_spec`), so `select_reps` indexes in range
and `expand_outs` only writes inside `out`.
-/
open Aeneas Aeneas.Std Result
namespace KernelProofs
open cedarc_kernel

/-! ## Helpers -/

/-- `take_in` moves `sts[i]` out and leaves `Dead`; the capability bound is kept. -/
theorem take_in_le {I : Nat} (sts : alloc.vec.Vec types.In) (i : Usize)
    (hs : AllInCap I sts.val) (h : i.val < sts.val.length) :
    walk_c.take_in sts i ⦃ p => p.2.val.length = sts.val.length ∧ InCap I p.1 ∧
      AllInCap I p.2.val ⦄ := by
  unfold walk_c.take_in
  obtain ⟨back, hm, hb⟩ := index_mut_ok sts i h
  rw [hm, Std.bind_ok]
  simp only [core.mem.swap]
  show WP.spec (ok (sts.val[i.val], back types.In.Dead)) _
  rw [WP.spec_ok]
  refine ⟨by rw [hb]; simp, hs _ (List.getElem_mem _), ?_⟩
  intro s hs'
  rw [hb] at hs'
  rcases List.mem_or_eq_of_mem_set hs' with h' | rfl
  · exact hs _ h'
  · simp [InCap]

theorem mem_below_loop_tot (mem : alloc.vec.Vec Usize) (n : Usize) :
    ∀ (m : Nat) (i : Usize), mem.val.length - i.val = m →
      walk_c.mem_below_loop mem n i ⦃ _ => True ⦄ := by
  have := vec_len_le mem
  clear mem_below_loop_tot
  intro m
  induction m with
  | zero =>
    intro i hm
    rw [walk_c.mem_below_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len mem := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ m ih =>
    intro i hm
    rw [walk_c.mem_below_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len mem := by rw [usize_lt_len]; omega
    have hlt' : i.val < mem.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    by_cases hge : mem.val[i.val] >= n
    · simp [hge]
    · simp only [hge, ↓reduceIte]
      obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by omega)
      rw [hi3, Std.bind_ok]
      exact ih i3 (by omega)

@[step] theorem mem_below_spec (mem : alloc.vec.Vec Usize) (n : Usize) :
    walk_c.mem_below mem n ⦃ _ => True ⦄ :=
  mem_below_loop_tot mem n _ 0#usize rfl

theorem compose_mem_loop_tot (mem own : alloc.vec.Vec Usize) :
    ∀ (m : Nat) (out : alloc.vec.Vec Usize) (i : Usize), mem.val.length - i.val = m →
      out.val.length = i.val → i.val ≤ mem.val.length →
      walk_c.compose_mem_loop mem own out i ⦃ r => r.val.length = mem.val.length ⦄ := by
  have := vec_len_le mem
  clear compose_mem_loop_tot
  intro m
  induction m with
  | zero =>
    intro out i hm ho hi
    rw [walk_c.compose_mem_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len mem := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]; omega
  | succ m ih =>
    intro out i hm ho hi
    rw [walk_c.compose_mem_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len mem := by rw [usize_lt_len]; omega
    simp only [hlt, ↓reduceIte]
    rw [usize_lt_len] at hlt
    step*
    all_goals (simp_all; try omega)

@[step] theorem compose_mem_spec (mem own : alloc.vec.Vec Usize) :
    walk_c.compose_mem mem own ⦃ r => r.val.length = mem.val.length ⦄ := by
  unfold walk_c.compose_mem
  exact compose_mem_loop_tot mem own _ _ 0#usize rfl (by simp [alloc.vec.Vec.with_capacity])
    (by simp)

theorem anns_via_loop_tot (mem : alloc.vec.Vec Usize) (rs : alloc.vec.Vec types.Out) :
    ∀ (m : Nat) (out : alloc.vec.Vec types.Ann) (i : Usize), mem.val.length - i.val = m →
      out.val.length = i.val → i.val ≤ mem.val.length →
      walk_c.anns_via_loop mem rs out i ⦃ r => r.val.length = mem.val.length ⦄ := by
  have := vec_len_le mem
  clear anns_via_loop_tot
  intro m
  induction m with
  | zero =>
    intro out i hm ho hi
    rw [walk_c.anns_via_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len mem := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]; omega
  | succ m ih =>
    intro out i hm ho hi
    rw [walk_c.anns_via_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len mem := by rw [usize_lt_len]; omega
    simp only [hlt, ↓reduceIte]
    rw [usize_lt_len] at hlt
    step*
    repeat' (first | step | split)
    all_goals (simp_all; try omega)

@[step] theorem anns_via_spec (mem : alloc.vec.Vec Usize) (rs : alloc.vec.Vec types.Out) :
    walk_c.anns_via mem rs ⦃ r => r.val.length = mem.val.length ⦄ := by
  unfold walk_c.anns_via
  exact anns_via_loop_tot mem rs _ _ 0#usize rfl (by simp [alloc.vec.Vec.with_capacity])
    (by simp)

@[step] theorem clone_out_spec (o : types.Out) : walk_c.clone_out o ⦃ r => r = o ⦄ := by
  unfold walk_c.clone_out
  cases o <;> simp
  step*

theorem select_reps_loop_tot {I : Nat} (reps idx : alloc.vec.Vec Usize) (ea : alloc.vec.Vec types.Env)
    (N : Nat) (hidx : idx.val.length = N) (hea : ea.val.length = N)
    (hb : ∀ k (hk : k < reps.val.length), reps.val[k].val < N) :
    ∀ (m : Nat) (sts : alloc.vec.Vec types.In) (idx_c : alloc.vec.Vec Usize)
      (sts_c : alloc.vec.Vec types.In) (envs_c : alloc.vec.Vec types.Env) (j : Usize),
      reps.val.length - j.val = m → j.val ≤ reps.val.length → sts.val.length = N →
      AllInCap I sts.val → idx_c.val.length = j.val → sts_c.val.length = j.val →
      envs_c.val.length = j.val → AllInCap I sts_c.val →
      walk_c.select_reps_loop reps idx sts ea idx_c sts_c envs_c j ⦃ r =>
        r.1.val.length = reps.val.length ∧ r.2.1.val.length = reps.val.length ∧
        r.2.2.val.length = reps.val.length ∧ AllInCap I r.2.1.val ⦄ := by
  have := vec_len_le reps
  clear select_reps_loop_tot
  intro m
  induction m with
  | zero =>
    intro sts idx_c sts_c envs_c j hm hj hsl hs h1 h2 h3 h4
    rw [walk_c.select_reps_loop.eq_1]
    have : ¬ j < alloc.vec.Vec.len reps := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, by omega, by omega, h4⟩
  | succ m ih =>
    intro sts idx_c sts_c envs_c j hm hj hsl hs h1 h2 h3 h4
    rw [walk_c.select_reps_loop.eq_1]
    have hlt : j < alloc.vec.Vec.len reps := by rw [usize_lt_len]; omega
    have hlt' : j.val < reps.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    have hr : reps.val[j.val].val < N := hb _ hlt'
    rw [index_ok idx _ (by omega), Std.bind_ok]
    obtain ⟨ic1, hic1, eic1⟩ := push_ok idx_c idx.val[reps.val[j.val].val] (by omega)
    rw [hic1, Std.bind_ok, index_ok ea _ (by omega), Std.bind_ok, clone_env_total, Std.bind_ok]
    obtain ⟨ec1, hec1, eec1⟩ := push_ok envs_c ea.val[reps.val[j.val].val] (by omega)
    rw [hec1, Std.bind_ok]
    obtain ⟨⟨i2, sts1⟩, hti, hl, hc, hall⟩ := spec_ok_exists
      (take_in_le (I := I) sts reps.val[j.val] hs (by omega))
    dsimp only at hl hc hall
    rw [hti]
    simp only [Std.bind_ok, uncurry_apply_pair]
    obtain ⟨sc1, hsc1, esc1⟩ := push_ok sts_c i2 (by omega)
    rw [hsc1, Std.bind_ok]
    obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
    rw [hj1, Std.bind_ok]
    refine ih sts1 ic1 sc1 ec1 j1 (by omega) (by omega) (by omega) hall
      (by rw [eic1]; simp; omega) (by rw [esc1]; simp; omega) (by rw [eec1]; simp; omega) ?_
    rw [esc1]
    exact h4.push hc

@[step] theorem select_reps_le {I : Nat} (reps idx : alloc.vec.Vec Usize) (sts : alloc.vec.Vec types.In)
    (ea : alloc.vec.Vec types.Env) (hidx : idx.val.length = sts.val.length)
    (hea : ea.val.length = sts.val.length) (hs : AllInCap I sts.val)
    (hb : ∀ k (hk : k < reps.val.length), reps.val[k].val < sts.val.length) :
    walk_c.select_reps reps idx sts ea ⦃ r =>
      r.1.val.length = reps.val.length ∧ r.2.1.val.length = reps.val.length ∧
      r.2.2.val.length = reps.val.length ∧ AllInCap I r.2.1.val ⦄ := by
  unfold walk_c.select_reps
  exact select_reps_loop_tot (I := I) reps idx ea sts.val.length hidx hea hb _ sts _ _ _ 0#usize rfl
    (by simp) rfl hs (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity, AllInCap])

theorem allOutLe_push_iff {n : Nat} {l : List types.Out} {o : types.Out} :
    AllOutLe n (l ++ [o]) ↔ AllOutLe n l ∧ OutLe n o :=
  ⟨fun h => ⟨fun x hx => h x (List.mem_append_left _ hx), h o (by simp)⟩,
   fun ⟨h, ho⟩ => h.push ho⟩

theorem OutLe_dead (n : Nat) : OutLe n types.Out.Dead := by simp [OutLe]

theorem expand_outs_loop0_tot {n : Nat} (own reps : alloc.vec.Vec Usize) (rs : alloc.vec.Vec types.Out)
    (hrs : AllOutLe n rs.val) :
    ∀ (m : Nat) (out : alloc.vec.Vec types.Out) (i : Usize), own.val.length - i.val = m →
      out.val.length = i.val → i.val ≤ own.val.length → AllOutLe n out.val →
      walk_c.expand_outs_loop0 own reps rs out i ⦃ r =>
        r.val.length = own.val.length ∧ AllOutLe n r.val ⦄ := by
  have := vec_len_le own
  clear expand_outs_loop0_tot
  intro m
  induction m with
  | zero =>
    intro out i hm ho hi hall
    rw [walk_c.expand_outs_loop0.eq_1]
    have : ¬ i < alloc.vec.Vec.len own := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, hall⟩
  | succ m ih =>
    intro out i hm ho hi hall
    rw [walk_c.expand_outs_loop0.eq_1]
    have hlt : i < alloc.vec.Vec.len own := by rw [usize_lt_len]; omega
    simp only [hlt, ↓reduceIte]
    rw [usize_lt_len] at hlt
    have hrs' : ∀ k (hk : k < rs.val.length), OutLe n rs.val[k] :=
      fun k hk => hrs _ (List.getElem_mem hk)
    step*
    repeat' (first | step | split)
    all_goals (simp_all [allOutLe_push_iff, usize_lt_len, OutLe_dead]; try omega)

theorem expand_outs_loop1_tot {n : Nat} (reps : alloc.vec.Vec Usize) :
    ∀ (m : Nat) (rs out : alloc.vec.Vec types.Out) (c : Usize), rs.val.length - c.val = m →
      c.val ≤ rs.val.length → AllOutLe n rs.val → AllOutLe n out.val →
      walk_c.expand_outs_loop1 reps rs out c ⦃ r =>
        r.val.length = out.val.length ∧ AllOutLe n r.val ⦄ := by
  have := fun (v : alloc.vec.Vec types.Out) => vec_len_le v
  clear expand_outs_loop1_tot
  intro m
  induction m with
  | zero =>
    intro rs out c hm hc hrs hout
    rw [walk_c.expand_outs_loop1.eq_1]
    have : ¬ c < alloc.vec.Vec.len rs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, hout⟩
  | succ m ih =>
    intro rs out c hm hc hrs hout
    rw [walk_c.expand_outs_loop1.eq_1]
    have hlt : c < alloc.vec.Vec.len rs := by rw [usize_lt_len]; omega
    have hlt' : c.val < rs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    obtain ⟨p, hp, -⟩ := spec_ok_exists (get0_spec reps c)
    rw [hp, Std.bind_ok]
    obtain ⟨c1, hc1, ec1⟩ := add1_ok c (by have := this rs; omega)
    by_cases hpo : p < alloc.vec.Vec.len out
    · simp only [hpo, ↓reduceIte]
      rw [usize_lt_len] at hpo
      obtain ⟨⟨o, rs2⟩, hto, hl, ho, hall⟩ := spec_ok_exists (take_out_le rs c hlt' hrs)
      dsimp only at hl ho hall
      rw [hto]
      simp only [Std.bind_ok, uncurry_apply_pair]
      obtain ⟨back, hm, hb⟩ := index_mut_ok out p hpo
      rw [hm]
      simp only [Std.bind_ok, uncurry_apply_pair]
      rw [hc1, Std.bind_ok]
      have hout' : AllOutLe n (back o).val := by
        intro x hx
        rw [hb] at hx
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hout x hx
        · exact ho
      have hlen : (back o).val.length = out.val.length := by rw [hb]; simp
      refine WP.spec_mono (ih rs2 (back o) c1 (by omega) (by omega) hall hout') ?_
      intro r hr
      exact ⟨by rw [hr.1, hlen], hr.2⟩
    · simp only [hpo, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hc1]
      exact ih rs out c1 (by omega) (by omega) hrs hout

theorem expand_outs_le {n : Nat} (own reps : alloc.vec.Vec Usize) (rs : alloc.vec.Vec types.Out)
    (hrs : AllOutLe n rs.val) :
    walk_c.expand_outs own reps rs ⦃ r => r.val.length = own.val.length ∧ AllOutLe n r.val ⦄ := by
  unfold walk_c.expand_outs
  dsimp only
  obtain ⟨o1, h1, hl, hb⟩ := spec_ok_exists
    (expand_outs_loop0_tot own reps rs hrs _ (alloc.vec.Vec.with_capacity types.Out own.len) 0#usize rfl
      (by simp [alloc.vec.Vec.with_capacity]) (by simp) (by simp [alloc.vec.Vec.with_capacity, AllOutLe]))
  rw [h1, Std.bind_ok]
  refine WP.spec_mono (expand_outs_loop1_tot (n := n) reps _ rs o1 0#usize rfl (by simp) hrs hb) ?_
  intro r hr
  exact ⟨by rw [hr.1, hl], hr.2⟩

/-! ## The grouping step -/

/-- `atype_all_c x` returns one result per entry, bounded by `xsz x`. -/
def AtypeAllCSpec (x : types.Expr) : Prop :=
  ∀ (vt : classes.VTree) (ea : alloc.vec.Vec types.Env) (nenv : Usize)
    (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (idx : alloc.vec.Vec Usize)
    (sts : alloc.vec.Vec types.In) (mem : alloc.vec.Vec Usize) (I : Nat),
    idx.val.length = sts.val.length → ea.val.length = sts.val.length →
    AllInCap I sts.val → I + xsz x ≤ Usize.max →
    walk_c.atype_all_c x vt ea nenv canon idx sts mem ⦃ r =>
      r.2.val.length = sts.val.length ∧ AllOutLe (xsz x) r.2.val ⦄

/-- The same statement for `atype_node_c`. -/
def AtypeNodeCSpec (x : types.Expr) : Prop :=
  ∀ (vt : classes.VTree) (ea : alloc.vec.Vec types.Env) (nenv : Usize)
    (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (idx : alloc.vec.Vec Usize)
    (sts : alloc.vec.Vec types.In) (mem : alloc.vec.Vec Usize) (I : Nat),
    idx.val.length = sts.val.length → ea.val.length = sts.val.length →
    AllInCap I sts.val → I + xsz x ≤ Usize.max →
    walk_c.atype_node_c x vt ea nenv canon idx sts mem ⦃ r =>
      r.2.val.length = sts.val.length ∧ AllOutLe (xsz x) r.2.val ⦄

/-- The code of `atype_all_c` after `group_first_fit`: one class per entry keeps the table,
otherwise the representatives are typed and the results are expanded. -/
theorem atype_all_c_tail (x : types.Expr) (hnode : AtypeNodeCSpec x) (vt : classes.VTree)
    (ea : alloc.vec.Vec types.Env) (nenv : Usize) (canon : alloc.vec.Vec (alloc.vec.Vec Usize))
    (idx : alloc.vec.Vec Usize) (sts : alloc.vec.Vec types.In) (mem : alloc.vec.Vec Usize) {I : Nat}
    (hidx : idx.val.length = sts.val.length) (hea : ea.val.length = sts.val.length)
    (hs : AllInCap I sts.val) (hI : I + xsz x ≤ Usize.max)
    (reps own : alloc.vec.Vec Usize) (hown : own.val.length = sts.val.length)
    (hb : ∀ j (hj : j < reps.val.length), reps.val[j].val < sts.val.length) (bb : Bool) :
    (do
      let i1 := alloc.vec.Vec.len reps
      let i2 := alloc.vec.Vec.len sts
      if i1 = i2 then
        if bb = true then walk_c.atype_node_c x vt ea nenv canon idx sts mem
        else
          let mem2 ← walk_c.compose_mem mem own
          walk_c.atype_node_c x vt ea nenv canon idx sts mem2
      else
        let (idx_c, sts_c, ea_c) ← walk_c.select_reps reps idx sts ea
        let mem2 ← walk_c.compose_mem mem own
        let (m, rs) ← walk_c.atype_node_c x vt ea_c nenv canon idx_c sts_c mem2
        let v ← walk_c.expand_outs own reps rs
        ok (m, v)) ⦃ r => r.2.val.length = sts.val.length ∧ AllOutLe (xsz x) r.2.val ⦄ := by
  by_cases heq : alloc.vec.Vec.len reps = alloc.vec.Vec.len sts
  · simp only [heq, ↓reduceIte]
    cases bb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨mem2, hm2, -⟩ := spec_ok_exists (compose_mem_spec mem own)
      rw [hm2, Std.bind_ok]
      exact hnode vt ea nenv canon idx sts mem2 I hidx hea hs hI
    · simp only [↓reduceIte]
      exact hnode vt ea nenv canon idx sts mem I hidx hea hs hI
  · simp only [heq, ↓reduceIte]
    obtain ⟨⟨idx_c, sts_c, ea_c⟩, hsel, hl1, hl2, hl3, hc⟩ := spec_ok_exists
      (select_reps_le (I := I) reps idx sts ea hidx hea hs hb)
    dsimp only at hl1 hl2 hl3 hc
    rw [hsel]
    simp only [Std.bind_ok, uncurry_apply_pair]
    obtain ⟨mem2, hm2, -⟩ := spec_ok_exists (compose_mem_spec mem own)
    rw [hm2, Std.bind_ok]
    obtain ⟨⟨m, rs⟩, hnd, hrl, hrb⟩ := spec_ok_exists
      (hnode vt ea_c nenv canon idx_c sts_c mem2 I (by omega) (by omega) hc hI)
    dsimp only at hrl hrb
    rw [hnd]
    simp only [Std.bind_ok, uncurry_apply_pair]
    obtain ⟨v, hv, hvl, hvb⟩ := spec_ok_exists (expand_outs_le own reps rs hrb)
    rw [hv, Std.bind_ok, WP.spec_ok]
    refine ⟨?_, hvb⟩
    show v.val.length = _
    omega

theorem atype_all_c_of_node (x : types.Expr) (hnode : AtypeNodeCSpec x) : AtypeAllCSpec x := by
  intro vt ea nenv canon idx sts mem I hidx hea hs hI
  rw [walk_c.atype_all_c.eq_1]
  obtain ⟨bb, hbm, -⟩ := spec_ok_exists (mem_below_spec mem (alloc.vec.Vec.len sts))
  by_cases hle : alloc.vec.Vec.len sts ≤ 1#usize
  · simp only [hle, ↓reduceIte, hbm, Std.bind_ok]
    cases bb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨⟨reps, own⟩, hg, hown, hb⟩ := spec_ok_exists
        (group_first_fit_spec vt.vs canon nenv idx sts)
      rw [hg]
      simp only [Std.bind_ok, uncurry_apply_pair]
      exact atype_all_c_tail x hnode vt ea nenv canon idx sts mem hidx hea hs hI reps own hown hb false
    · simp only [↓reduceIte]
      exact hnode vt ea nenv canon idx sts mem I hidx hea hs hI
  · simp only [hle, ↓reduceIte]
    obtain ⟨⟨reps, own⟩, hg, hown, hb⟩ := spec_ok_exists
      (group_first_fit_spec vt.vs canon nenv idx sts)
    rw [hg]
    simp only [Std.bind_ok, uncurry_apply_pair, hbm]
    exact atype_all_c_tail x hnode vt ea nenv canon idx sts mem hidx hea hs hI reps own hown hb bb

/-! ## Loops over the elements of a set, call or record -/

theorem atype_all_list_c_loop_le (xs : alloc.vec.Vec types.Expr)
    (vts : alloc.vec.Vec classes.VTree) (ea : alloc.vec.Vec types.Env) (nenv : Usize)
    (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (idx : alloc.vec.Vec Usize)
    (sts : alloc.vec.Vec types.In) (mem : alloc.vec.Vec Usize) (leaf : classes.VTree) {I : Nat}
    (hidx : idx.val.length = sts.val.length) (hea : ea.val.length = sts.val.length)
    (hs : AllInCap I sts.val) (hI : ∀ x ∈ xs.val, I + xsz x ≤ Usize.max)
    (IH : ∀ x ∈ xs.val, AtypeAllCSpec x) :
    ∀ (n : Nat) (ms : alloc.vec.Vec types.MTypedExpr)
      (cols : alloc.vec.Vec (alloc.vec.Vec types.Out)) (j : Usize),
      xs.val.length - j.val = n → j.val ≤ xs.val.length → ms.val.length = j.val →
      cols.val.length = j.val → ColsAt sts.val.length (xs.val.map xsz) cols.val →
      walk_c.atype_all_list_c_loop xs vts ea nenv canon idx sts mem leaf ms cols j ⦃ r =>
        ColsOK sts.val.length (xs.val.map xsz) r.2.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro ms cols j hn hj hm hc hca
    rw [walk_c.atype_all_list_c_loop.eq_1]
    have : ¬ j < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by simp; omega, hca⟩
  | succ n ih =>
    intro ms cols j hn hj hm hc hca
    rw [walk_c.atype_all_list_c_loop.eq_1]
    have hlt : j < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    have hlt' : j.val < xs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le xs
    rw [index_ok xs j hlt', Std.bind_ok]
    obtain ⟨vv, hvv, -⟩ := spec_ok_exists (vt_at_spec vts j leaf)
    rw [hvv, Std.bind_ok]
    obtain ⟨v, hv, hvl, hvc⟩ := spec_ok_exists (elem_ins_le (I := I) false j sts hs)
    rw [hv, Std.bind_ok]
    have hmem : xs.val[j.val]'hlt' ∈ xs.val := List.getElem_mem _
    obtain ⟨⟨m, rs⟩, hat, hrl, hrb⟩ := spec_ok_exists
      (IH _ hmem vv ea nenv canon idx v mem I (by omega) (by omega) hvc (hI _ hmem))
    dsimp only at hrl hrb
    simp only [hat, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨ms1, hms1, ems1⟩ := push_ok ms m (by omega)
    obtain ⟨cols1, hcols1, ecols1⟩ := push_ok cols rs (by omega)
    obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
    simp only [hms1, hcols1, hj1, Std.bind_ok]
    refine ih ms1 cols1 j1 (by omega) (by omega) (by rw [ems1]; simp; omega)
      (by rw [ecols1]; simp; omega) ?_
    rw [ecols1]
    refine hca.push rs (by omega) ?_
    rw [hc, List.getD_eq_getElem _ _ (by simpa using hlt'), List.getElem_map]
    exact hrb

theorem atype_all_list_c_le (xs : alloc.vec.Vec types.Expr) (vts : alloc.vec.Vec classes.VTree)
    (ea : alloc.vec.Vec types.Env) (nenv : Usize) (canon : alloc.vec.Vec (alloc.vec.Vec Usize))
    (idx : alloc.vec.Vec Usize) (sts : alloc.vec.Vec types.In) (mem : alloc.vec.Vec Usize)
    {I : Nat} (hidx : idx.val.length = sts.val.length) (hea : ea.val.length = sts.val.length)
    (hs : AllInCap I sts.val) (hI : ∀ x ∈ xs.val, I + xsz x ≤ Usize.max)
    (IH : ∀ x ∈ xs.val, AtypeAllCSpec x) :
    walk_c.atype_all_list_c xs vts ea nenv canon idx sts mem ⦃ r =>
      ColsOK sts.val.length (xs.val.map xsz) r.2.val ⦄ := by
  rw [walk_c.atype_all_list_c.eq_1]
  obtain ⟨vs, hvs, -⟩ := spec_ok_exists vs_empty_spec
  obtain ⟨leaf, hleaf, -⟩ := spec_ok_exists (vt_leaf_step vs)
  rw [hvs, Std.bind_ok, hleaf, Std.bind_ok]
  dsimp only
  generalize hw : alloc.vec.Vec.with_capacity types.MTypedExpr _ = ms0
  generalize hw' : alloc.vec.Vec.with_capacity (alloc.vec.Vec types.Out) _ = cols0
  have h0 : ms0.val = [] := by rw [← hw]; simp [alloc.vec.Vec.with_capacity]
  have h1 : cols0.val = [] := by rw [← hw']; simp [alloc.vec.Vec.with_capacity]
  exact atype_all_list_c_loop_le xs vts ea nenv canon idx sts mem leaf hidx hea hs hI IH
    xs.val.length ms0 cols0 0#usize (by simp) (by simp) (by simp [h0]) (by simp [h1])
    (by simp [h1, ColsAt])

theorem atype_all_rec_c_loop_le (axs : alloc.vec.Vec (alloc.vec.Vec U8 × types.Expr))
    (vts : alloc.vec.Vec classes.VTree) (ea : alloc.vec.Vec types.Env) (nenv : Usize)
    (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (idx : alloc.vec.Vec Usize)
    (sts : alloc.vec.Vec types.In) (mem : alloc.vec.Vec Usize) (leaf : classes.VTree) {I : Nat}
    (hidx : idx.val.length = sts.val.length) (hea : ea.val.length = sts.val.length)
    (hs : AllInCap I sts.val) (hI : ∀ a x, (a, x) ∈ axs.val → I + xsz x ≤ Usize.max)
    (IH : ∀ a x, (a, x) ∈ axs.val → AtypeAllCSpec x) :
    ∀ (n : Nat) (ms : alloc.vec.Vec (alloc.vec.Vec U8 × types.MTypedExpr))
      (cols : alloc.vec.Vec (alloc.vec.Vec types.Out)) (j : Usize),
      axs.val.length - j.val = n → j.val ≤ axs.val.length → ms.val.length = j.val →
      cols.val.length = j.val → ColsAt sts.val.length (axs.val.map (fun p => xsz p.2)) cols.val →
      walk_c.atype_all_rec_c_loop axs vts ea nenv canon idx sts mem leaf ms cols j ⦃ r =>
        ColsOK sts.val.length (axs.val.map (fun p => xsz p.2)) r.2.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro ms cols j hn hj hm hc hca
    rw [walk_c.atype_all_rec_c_loop.eq_1]
    have : ¬ j < alloc.vec.Vec.len axs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by simp; omega, hca⟩
  | succ n ih =>
    intro ms cols j hn hj hm hc hca
    rw [walk_c.atype_all_rec_c_loop.eq_1]
    have hlt : j < alloc.vec.Vec.len axs := by rw [usize_lt_len]; omega
    have hlt' : j.val < axs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le axs
    rw [index_ok axs j hlt']
    rcases hpe : axs.val[j.val]'hlt' with ⟨a, x⟩
    simp only [Std.bind_ok, uncurry_apply_pair]
    obtain ⟨vv, hvv, -⟩ := spec_ok_exists (vt_at_spec vts j leaf)
    rw [hvv, Std.bind_ok]
    obtain ⟨v, hv, hvl, hvc⟩ := spec_ok_exists (elem_ins_le (I := I) true j sts hs)
    rw [hv, Std.bind_ok]
    have hmem : (a, x) ∈ axs.val := by rw [← hpe]; exact List.getElem_mem _
    obtain ⟨⟨m, rs⟩, hat, hrl, hrb⟩ := spec_ok_exists
      (IH a x hmem vv ea nenv canon idx v mem I (by omega) (by omega) hvc (hI a x hmem))
    dsimp only at hrl hrb
    obtain ⟨a2, ha2, hae⟩ := spec_ok_exists (clone_bytes_spec a)
    simp only [hat, ha2, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨ms1, hms1, ems1⟩ := push_ok ms (a2, m) (by omega)
    obtain ⟨cols1, hcols1, ecols1⟩ := push_ok cols rs (by omega)
    obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
    simp only [hms1, hcols1, hj1, Std.bind_ok]
    refine ih ms1 cols1 j1 (by omega) (by omega) (by rw [ems1]; simp; omega)
      (by rw [ecols1]; simp; omega) ?_
    rw [ecols1]
    refine hca.push rs (by omega) ?_
    rw [hc, List.getD_eq_getElem _ _ (by simpa using hlt'), List.getElem_map, hpe]
    exact hrb

theorem atype_all_rec_c_le (axs : alloc.vec.Vec (alloc.vec.Vec U8 × types.Expr))
    (vts : alloc.vec.Vec classes.VTree) (ea : alloc.vec.Vec types.Env) (nenv : Usize)
    (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (idx : alloc.vec.Vec Usize)
    (sts : alloc.vec.Vec types.In) (mem : alloc.vec.Vec Usize) {I : Nat}
    (hidx : idx.val.length = sts.val.length) (hea : ea.val.length = sts.val.length)
    (hs : AllInCap I sts.val) (hI : ∀ a x, (a, x) ∈ axs.val → I + xsz x ≤ Usize.max)
    (IH : ∀ a x, (a, x) ∈ axs.val → AtypeAllCSpec x) :
    walk_c.atype_all_rec_c axs vts ea nenv canon idx sts mem ⦃ r =>
      ColsOK sts.val.length (axs.val.map (fun p => xsz p.2)) r.2.val ⦄ := by
  rw [walk_c.atype_all_rec_c.eq_1]
  obtain ⟨vs, hvs, -⟩ := spec_ok_exists vs_empty_spec
  obtain ⟨leaf, hleaf, -⟩ := spec_ok_exists (vt_leaf_step vs)
  rw [hvs, Std.bind_ok, hleaf, Std.bind_ok]
  dsimp only
  generalize hw : alloc.vec.Vec.with_capacity (alloc.vec.Vec U8 × types.MTypedExpr) _ = ms0
  generalize hw' : alloc.vec.Vec.with_capacity (alloc.vec.Vec types.Out) _ = cols0
  have h0 : ms0.val = [] := by rw [← hw]; simp [alloc.vec.Vec.with_capacity]
  have h1 : cols0.val = [] := by rw [← hw']; simp [alloc.vec.Vec.with_capacity]
  exact atype_all_rec_c_loop_le axs vts ea nenv canon idx sts mem leaf hidx hea hs hI IH
    axs.val.length ms0 cols0 0#usize (by simp) (by simp) (by simp [h0]) (by simp [h1])
    (by simp [h1, ColsAt])

/-! ## The recursion -/

theorem atype_node_c_of_ih (x : types.Expr) (ih : ∀ y, xsz y < xsz x → AtypeAllCSpec y) :
    AtypeNodeCSpec x := by
  intro vt ea nenv canon idx sts mem I hidx hea hs hI
  rw [walk_c.atype_node_c.eq_def]
  obtain ⟨vs, hvs, -⟩ := spec_ok_exists vs_empty_spec
  obtain ⟨leaf, hleaf, -⟩ := spec_ok_exists (vt_leaf_step vs)
  rw [hvs, Std.bind_ok, hleaf, Std.bind_ok]
  cases x with
  | Lit p =>
    simp only [xsz] at hI ⊢
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (lit_outs_le p ea sts hea)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_via_spec mem rs)
    obtain ⟨p1, hp1, -⟩ := spec_ok_exists (clone_prim_spec p)
    simp only [hrs, han, hp1, Std.bind_ok, WP.spec_ok]
    exact ⟨hrl, hrb⟩
  | Var v =>
    simp only [xsz] at hI ⊢
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (var_outs_le v ea sts hea)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_via_spec mem rs)
    obtain ⟨v1, hv1, -⟩ := spec_ok_exists (clone_var_spec v)
    simp only [hrs, han, hv1, Std.bind_ok, WP.spec_ok]
    exact ⟨hrl, hrb⟩
  | Ite a b c =>
    simp only [xsz] at ih hI ⊢
    simp only [rc_deref_bind, Std.bind_ok]
    obtain ⟨k1, hk1, -⟩ := spec_ok_exists (vt_kid_spec vt 0#usize leaf)
    obtain ⟨v1, hv1, vl1, vc1⟩ := spec_ok_exists (down_le (I := I) 0#u8 sts hs)
    simp only [hk1, hv1, Std.bind_ok]
    obtain ⟨⟨m1, rs1⟩, hat1, l1, b1⟩ := spec_ok_exists
      (ih a (by omega) k1 ea nenv canon idx v1 mem I (by omega) (by omega) vc1 (by omega))
    dsimp only at l1 b1
    simp only [hat1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨k2, hk2, -⟩ := spec_ok_exists (vt_kid_spec vt 1#usize leaf)
    obtain ⟨v2, hv2, vl2, vc2⟩ := spec_ok_exists (ff_ins_le 1#u8 sts rs1 hs (by omega) (by omega) b1)
    simp only [hk2, hv2, Std.bind_ok]
    obtain ⟨⟨m2, rs2⟩, hat2, l2, b2⟩ := spec_ok_exists
      (ih b (by omega) k2 ea nenv canon idx v2 mem (I + xsz a) (by omega) (by omega) vc2 (by omega))
    dsimp only at l2 b2
    simp only [hat2, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨k3, hk3, -⟩ := spec_ok_exists (vt_kid_spec vt 2#usize leaf)
    obtain ⟨v3, hv3, vl3, vc3⟩ := spec_ok_exists (tt_ins_le 2#u8 sts rs1 hs (by omega))
    simp only [hk3, hv3, Std.bind_ok]
    obtain ⟨⟨m3, rs3⟩, hat3, l3, b3⟩ := spec_ok_exists
      (ih c (by omega) k3 ea nenv canon idx v3 mem I (by omega) (by omega) vc3 (by omega))
    dsimp only at l3 b3
    simp only [hat3, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (ite_outs_le sts (by omega) rs1 rs2 rs3 (by omega) b1 (by omega) b2 (by omega) b3)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_via_spec mem rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | And a b =>
    simp only [xsz] at ih hI ⊢
    simp only [rc_deref_bind, Std.bind_ok]
    obtain ⟨k1, hk1, -⟩ := spec_ok_exists (vt_kid_spec vt 0#usize leaf)
    obtain ⟨v1, hv1, vl1, vc1⟩ := spec_ok_exists (down_le (I := I) 0#u8 sts hs)
    simp only [hk1, hv1, Std.bind_ok]
    obtain ⟨⟨m1, rs1⟩, hat1, l1, b1⟩ := spec_ok_exists
      (ih a (by omega) k1 ea nenv canon idx v1 mem I (by omega) (by omega) vc1 (by omega))
    dsimp only at l1 b1
    simp only [hat1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨k2, hk2, -⟩ := spec_ok_exists (vt_kid_spec vt 1#usize leaf)
    obtain ⟨v2, hv2, vl2, vc2⟩ := spec_ok_exists (ff_ins_le 1#u8 sts rs1 hs (by omega) (by omega) b1)
    simp only [hk2, hv2, Std.bind_ok]
    obtain ⟨⟨m2, rs2⟩, hat2, l2, b2⟩ := spec_ok_exists
      (ih b (by omega) k2 ea nenv canon idx v2 mem (I + xsz a) (by omega) (by omega) vc2 (by omega))
    dsimp only at l2 b2
    simp only [hat2, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (and_outs_le sts (by omega) rs1 rs2 (by omega) b1 (by omega) b2)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_via_spec mem rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | Or a b =>
    simp only [xsz] at ih hI ⊢
    simp only [rc_deref_bind, Std.bind_ok]
    obtain ⟨k1, hk1, -⟩ := spec_ok_exists (vt_kid_spec vt 0#usize leaf)
    obtain ⟨v1, hv1, vl1, vc1⟩ := spec_ok_exists (down_le (I := I) 0#u8 sts hs)
    simp only [hk1, hv1, Std.bind_ok]
    obtain ⟨⟨m1, rs1⟩, hat1, l1, b1⟩ := spec_ok_exists
      (ih a (by omega) k1 ea nenv canon idx v1 mem I (by omega) (by omega) vc1 (by omega))
    dsimp only at l1 b1
    simp only [hat1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨k2, hk2, -⟩ := spec_ok_exists (vt_kid_spec vt 1#usize leaf)
    obtain ⟨v2, hv2, vl2, vc2⟩ := spec_ok_exists (tt_ins_le 1#u8 sts rs1 hs (by omega))
    simp only [hk2, hv2, Std.bind_ok]
    obtain ⟨⟨m2, rs2⟩, hat2, l2, b2⟩ := spec_ok_exists
      (ih b (by omega) k2 ea nenv canon idx v2 mem I (by omega) (by omega) vc2 (by omega))
    dsimp only at l2 b2
    simp only [hat2, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (or_outs_le sts (by omega) rs1 rs2 (by omega) b1 (by omega) b2)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_via_spec mem rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | UnaryApp op a =>
    simp only [xsz] at ih hI ⊢
    simp only [rc_deref_bind, Std.bind_ok]
    obtain ⟨k1, hk1, -⟩ := spec_ok_exists (vt_kid_spec vt 0#usize leaf)
    obtain ⟨v1, hv1, vl1, vc1⟩ := spec_ok_exists (down_le (I := I) 0#u8 sts hs)
    simp only [hk1, hv1, Std.bind_ok]
    obtain ⟨⟨m1, rs1⟩, hat1, l1, b1⟩ := spec_ok_exists
      (ih a (by omega) k1 ea nenv canon idx v1 mem I (by omega) (by omega) vc1 (by omega))
    dsimp only at l1 b1
    simp only [hat1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (unary_outs_le op sts rs1 (by omega) b1)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_via_spec mem rs)
    obtain ⟨cl0, hcl0, -⟩ := spec_ok_exists (clone_unary_op_spec op)
    simp only [hrs, han, hcl0, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | BinaryApp op a b =>
    simp only [xsz] at ih hI ⊢
    simp only [rc_deref_bind, Std.bind_ok]
    obtain ⟨k1, hk1, -⟩ := spec_ok_exists (vt_kid_spec vt 0#usize leaf)
    obtain ⟨v1, hv1, vl1, vc1⟩ := spec_ok_exists (down_le (I := I) 0#u8 sts hs)
    simp only [hk1, hv1, Std.bind_ok]
    obtain ⟨⟨m1, rs1⟩, hat1, l1, b1⟩ := spec_ok_exists
      (ih a (by omega) k1 ea nenv canon idx v1 mem I (by omega) (by omega) vc1 (by omega))
    dsimp only at l1 b1
    simp only [hat1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨k2, hk2, -⟩ := spec_ok_exists (vt_kid_spec vt 1#usize leaf)
    obtain ⟨v2, hv2, vl2, vc2⟩ := spec_ok_exists (down_le (I := I) 1#u8 sts hs)
    simp only [hk2, hv2, Std.bind_ok]
    obtain ⟨⟨m2, rs2⟩, hat2, l2, b2⟩ := spec_ok_exists
      (ih b (by omega) k2 ea nenv canon idx v2 mem I (by omega) (by omega) vc2 (by omega))
    dsimp only at l2 b2
    simp only [hat2, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (binary_outs_le op ea sts (by omega) hea rs1 rs2 (by omega) b1 (by omega) b2)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_via_spec mem rs)
    obtain ⟨cl0, hcl0, -⟩ := spec_ok_exists (clone_binary_op_spec op)
    simp only [hrs, han, hcl0, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | GetAttr a nm =>
    simp only [xsz] at ih hI ⊢
    simp only [rc_deref_bind, Std.bind_ok]
    obtain ⟨k1, hk1, -⟩ := spec_ok_exists (vt_kid_spec vt 0#usize leaf)
    obtain ⟨v1, hv1, vl1, vc1⟩ := spec_ok_exists (down_le (I := I) 0#u8 sts hs)
    simp only [hk1, hv1, Std.bind_ok]
    obtain ⟨⟨m1, rs1⟩, hat1, l1, b1⟩ := spec_ok_exists
      (ih a (by omega) k1 ea nenv canon idx v1 mem I (by omega) (by omega) vc1 (by omega))
    dsimp only at l1 b1
    simp only [hat1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (get_attr_outs_le nm ea sts (by omega) hea rs1 (by omega) b1)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_via_spec mem rs)
    obtain ⟨cl0, hcl0, -⟩ := spec_ok_exists (clone_bytes_spec nm)
    simp only [hrs, han, hcl0, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | HasAttr a nm =>
    simp only [xsz] at ih hI ⊢
    simp only [rc_deref_bind, Std.bind_ok]
    obtain ⟨k1, hk1, -⟩ := spec_ok_exists (vt_kid_spec vt 0#usize leaf)
    obtain ⟨v1, hv1, vl1, vc1⟩ := spec_ok_exists (down_le (I := I) 0#u8 sts hs)
    simp only [hk1, hv1, Std.bind_ok]
    obtain ⟨⟨m1, rs1⟩, hat1, l1, b1⟩ := spec_ok_exists
      (ih a (by omega) k1 ea nenv canon idx v1 mem I (by omega) (by omega) vc1 (by omega))
    dsimp only at l1 b1
    simp only [hat1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (has_attr_outs_le nm ea sts hea rs1 (by omega) b1)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_via_spec mem rs)
    obtain ⟨cl0, hcl0, -⟩ := spec_ok_exists (clone_bytes_spec nm)
    simp only [hrs, han, hcl0, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | ExtHasAttr a nm rest =>
    simp only [xsz] at ih hI ⊢
    simp only [rc_deref_bind, Std.bind_ok]
    obtain ⟨k1, hk1, -⟩ := spec_ok_exists (vt_kid_spec vt 0#usize leaf)
    obtain ⟨v1, hv1, vl1, vc1⟩ := spec_ok_exists (down_le (I := I) 0#u8 sts hs)
    simp only [hk1, hv1, Std.bind_ok]
    obtain ⟨⟨m1, rs1⟩, hat1, l1, b1⟩ := spec_ok_exists
      (ih a (by omega) k1 ea nenv canon idx v1 mem I (by omega) (by omega) vc1 (by omega))
    dsimp only at l1 b1
    simp only [hat1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (ext_has_attr_outs_le nm rest ea sts hs (by omega) hea rs1 (by omega) b1)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_via_spec mem rs)
    obtain ⟨cl0, hcl0, -⟩ := spec_ok_exists (clone_bytes_spec nm)
    obtain ⟨cl1, hcl1, -⟩ := spec_ok_exists (clone_path_spec rest)
    simp only [hrs, han, hcl0, hcl1, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | Set xs =>
    have hN : xsz (types.Expr.Set xs) = xsum xs.val + 1 := by simp [xsz, xvsz_eq]
    rw [hN] at ih hI ⊢
    obtain ⟨⟨ms, cols⟩, hat, hc⟩ := spec_ok_exists
      (atype_all_list_c_le xs vt.kids ea nenv canon idx sts mem hidx hea hs
        (fun y hy => by have := xsum_lt hy; omega)
        (fun y hy => ih y (by have := xsum_lt hy; omega)))
    dsimp only at hc
    simp only [hat, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rss, hrss, hl, hb⟩ := spec_ok_exists (list_rss_le sts cols _ hc)
    simp only [hrss, Std.bind_ok]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists
      (set_outs_le (N := xsum xs.val + 1) (by omega) rss
        (hb.mono (by have := xsz_sum_le xs.val; omega)))
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_via_spec mem rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | Call f xs =>
    have hN : xsz (types.Expr.Call f xs) = xsum xs.val + 1 := by simp [xsz, xvsz_eq]
    rw [hN] at ih hI ⊢
    obtain ⟨⟨ms, cols⟩, hat, hc⟩ := spec_ok_exists
      (atype_all_list_c_le xs vt.kids ea nenv canon idx sts mem hidx hea hs
        (fun y hy => by have := xsum_lt hy; omega)
        (fun y hy => ih y (by have := xsum_lt hy; omega)))
    dsimp only at hc
    simp only [hat, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rss, hrss, hl, hb⟩ := spec_ok_exists (list_rss_le sts cols _ hc)
    simp only [hrss, Std.bind_ok]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists
      (call_outs_le (N := xsum xs.val + 1) f sts rss hl
        (hb.mono (by have := xsz_sum_le xs.val; omega)) (by omega))
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_via_spec mem rs)
    obtain ⟨ef, hef, -⟩ := spec_ok_exists (clone_ext_fun_spec f)
    simp only [hrs, han, hef, Std.bind_ok, WP.spec_ok]
    exact ⟨hrl, hrb⟩
  | Record axs =>
    have hN : xsz (types.Expr.Record axs) = xasum axs.val + 1 := by simp [xsz, xavsz_eq]
    rw [hN] at ih hI ⊢
    obtain ⟨⟨ms, cols⟩, hat, hc⟩ := spec_ok_exists
      (atype_all_rec_c_le axs vt.kids ea nenv canon idx sts mem hidx hea hs
        (fun a y hy => by have := xasum_lt hy; omega)
        (fun a y hy => ih y (by have := xasum_lt hy; omega)))
    dsimp only at hc
    simp only [hat, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rss, hrss, hl, hb⟩ := spec_ok_exists
      (rec_rss_le sts axs cols _ (by simp) hc)
    simp only [hrss, Std.bind_ok]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists
      (record_outs_le (N := xasum axs.val + 1) rss
        (hb.mono (by have := xasz_sum_le axs.val; omega)) (by omega))
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_via_spec mem rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩

theorem atype_all_c_total_n : ∀ (n : Nat) (x : types.Expr), xsz x < n → AtypeAllCSpec x
  | 0, _, h => by omega
  | n + 1, x, hn =>
    atype_all_c_of_node x
      (atype_node_c_of_ih x (fun y hy => atype_all_c_total_n n y (by omega)))

/-- `atype_all_c x` returns `ok` for any expression whose size plus the capabilities of the
inputs fits in a `Vec`, with one result per entry and every list of every result of length at
most `xsz x`. The conclusion is that of `atype_all_spec`. -/
@[step] theorem atype_all_c_spec (x : types.Expr) (vt : classes.VTree)
    (ea : alloc.vec.Vec types.Env) (nenv : Usize) (canon : alloc.vec.Vec (alloc.vec.Vec Usize))
    (idx : alloc.vec.Vec Usize) (sts : alloc.vec.Vec types.In) (mem : alloc.vec.Vec Usize)
    (I : Nat) (hidx : idx.val.length = sts.val.length) (hea : ea.val.length = sts.val.length)
    (hs : AllInCap I sts.val) (h : I + xsz x ≤ Usize.max) :
    walk_c.atype_all_c x vt ea nenv canon idx sts mem ⦃ r =>
      r.2.val.length = sts.val.length ∧ AllOutLe (xsz x) r.2.val ⦄ :=
  atype_all_c_total_n (xsz x + 1) x (by omega) vt ea nenv canon idx sts mem I hidx hea hs h

end KernelProofs
