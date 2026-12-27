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
import CedarcProofs.CompleteDecisionHelpers

/-!
# Completeness of `split_tree` for instances with `SplitOkB`

`split_tree` has no `usize` limit of its own: `groups_of`, `keep_of_type`, `refine_all`,
`split_groups` and `somes` push at most one value per element of a vector they read. It fails only
where a method of its instance does. We prove `SplitTreeCompleteB M` for every measure `M`
(`split_tree_completeB`): on items that satisfy `P`, at Lean arguments at which every call of
`base` and `pays` satisfies its condition (`SplitCallsOk`), `split_tree` succeeds. This is a
private copy, in the sense of the plan, of the completeness of the generic tree engine of the full
piece, in the form the decision path needs.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass
open cedarc_kernel

namespace CedarcProofs.Dec
open CedarcProofs

@[step] theorem var_type_spec (v : types.RequestVar) (e : types.Env) :
    irhelp.var_type v e ⦃ _ => True ⦄ := by
  unfold irhelp.var_type; cases v <;> tot2

theorem irhelp_names_contain_loop_spec (ns : alloc.vec.Vec types.Name) (n : types.Name) (i : Usize) :
    irhelp.names_contain_loop ns n i ⦃ _ => True ⦄ := by
  loop_tot ns i irhelp.names_contain_loop.eq_1

attribute [step] irhelp_names_contain_loop_spec

theorem erase_dups_names_loop_spec (ns out : alloc.vec.Vec types.Name) (i : Usize)
    (ho : out.val.length ≤ i.val) : irhelp.erase_dups_names_loop ns out i ⦃ _ => True ⦄ := by
  have := vec_len_le ns
  loop_tot_out ns i out irhelp.erase_dups_names_loop.eq_1

theorem groups_of_loop0_spec (v : types.RequestVar) (envs : alloc.vec.Vec types.Env)
    (out : alloc.vec.Vec types.Name) (i : Usize) (ho : out.val.length ≤ i.val) :
    irhelp.groups_of_loop0 v envs out i ⦃ _ => True ⦄ := by
  have := vec_len_le envs
  loop_tot_out envs i out irhelp.groups_of_loop0.eq_1

theorem envs_of_type_loop_spec (v : types.RequestVar) (envs : alloc.vec.Vec types.Env)
    (t : types.Name) (out : alloc.vec.Vec types.Env) (i : Usize) (ho : out.val.length ≤ i.val) :
    irhelp.envs_of_type_loop v envs t out i ⦃ _ => True ⦄ := by
  have := vec_len_le envs
  loop_tot_out envs i out irhelp.envs_of_type_loop.eq_1

@[step] theorem envs_of_type_spec (v : types.RequestVar) (envs : alloc.vec.Vec types.Env)
    (t : types.Name) : irhelp.envs_of_type v envs t ⦃ _ => True ⦄ :=
  envs_of_type_loop_spec _ _ _ _ _ (by simp)

theorem groups_of_loop1_spec (v : types.RequestVar) (envs : alloc.vec.Vec types.Env)
    (ts : alloc.vec.Vec types.Name) (out : alloc.vec.Vec (types.Name × alloc.vec.Vec types.Env))
    (j : Usize) (ho : out.val.length ≤ j.val) :
    irhelp.groups_of_loop1 v envs ts out j ⦃ _ => True ⦄ := by
  have := vec_len_le ts
  loop_tot_out ts j out irhelp.groups_of_loop1.eq_1

theorem groups_of_total (v : types.RequestVar) (envs : alloc.vec.Vec types.Env) :
    ∃ r, irhelp.groups_of v envs = ok r := by
  unfold irhelp.groups_of
  obtain ⟨tys, htys, -⟩ := spec_ok_exists (groups_of_loop0_spec v envs (alloc.vec.Vec.new _) 0#usize
    (by simp))
  obtain ⟨ts, hts, -⟩ := spec_ok_exists (erase_dups_names_loop_spec tys (alloc.vec.Vec.new _)
    0#usize (by simp))
  obtain ⟨gs, hgs, -⟩ := spec_ok_exists (groups_of_loop1_spec v envs ts (alloc.vec.Vec.new _)
    0#usize (by simp))
  obtain ⟨r, hr⟩ := largest_last_total irhelp.EnvGroupSize.Insts.Cedarc_kernelIrhelpSizeOfPairNameVecEnv ()
    (fun a => by obtain ⟨_, _⟩ := a; exact ⟨_, rfl⟩)
    (fun a => by
      obtain ⟨n, w⟩ := a
      obtain ⟨n1, hn1, -⟩ := spec_ok_exists (clone_name_spec n)
      obtain ⟨w1, hw1, -⟩ := spec_ok_exists (clone_envs_spec w)
      exact ⟨_, by
        show irhelp.EnvGroupSize.Insts.Cedarc_kernelIrhelpSizeOfPairNameVecEnv.dup () (n, w) = _
        unfold irhelp.EnvGroupSize.Insts.Cedarc_kernelIrhelpSizeOfPairNameVecEnv.dup
        simp only [Aeneas.Std.uncurry]
        rw [hn1, Std.bind_ok, hw1, Std.bind_ok]⟩) gs
  simp only [irhelp.erase_dups_names] at *
  exact ⟨r, by rw [htys, Std.bind_ok, hts, Std.bind_ok, hgs, Std.bind_ok, hr]⟩

theorem keep_of_type_loop_spec (v : types.RequestVar) (envs : alloc.vec.Vec types.Env)
    (t : types.Name) (out : alloc.vec.Vec Bool) (i : Usize) (ho : out.val.length ≤ i.val) :
    tree.keep_of_type_loop v envs t out i ⦃ _ => True ⦄ := by
  have := vec_len_le envs
  loop_tot_out envs i out tree.keep_of_type_loop.eq_1

theorem somes_loop_spec (xs : alloc.vec.Vec (Option tree.Item)) (out : alloc.vec.Vec tree.Item)
    (i : Usize) (ho : out.val.length ≤ i.val) : tree.somes_loop xs out i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  loop_tot_out xs i out tree.somes_loop.eq_1

theorem somes_spec (xs : alloc.vec.Vec (Option tree.Item)) : tree.somes xs ⦃ _ => True ⦄ :=
  somes_loop_spec xs _ _ (by simp)

section
variable {S : Type} (SI : tree.Split S) (s : S)
  {base : List TypeEnv → List Pass.Item → Pass.Tree Pass.Item}
  {refine : List Bool → List TypeEnv → Pass.Item → Option Pass.Item}
  {pays : List Pass.Item → List LGrp → Bool} {P : Pass.Item → Prop}
  {Bb : List TypeEnv → List Pass.Item → Prop} {Bp : List Pass.Item → List LGrp → Prop}
  (hR : SplitRel SI s base refine pays) (hO : SplitOkB SI s refine P Bb Bp)

include hO in
theorem refine_all_complete (keep : alloc.vec.Vec Bool) {genvs : alloc.vec.Vec types.Env}
    {genvs' : List TypeEnv} (hg : List.Forall₂ REnv genvs.val genvs')
    {l : alloc.vec.Vec tree.Item} {l' : List Pass.Item} (hl : List.Forall₂ RItem l.val l')
    (hP : ∀ it ∈ l', P it) :
    ∃ r, tree.refine_all SI s keep genvs l = ok (.Ok r) := by
  have hn := hl.length_eq
  have := vec_len_le l
  have key : ∀ (out : alloc.vec.Vec (Option tree.Item)) (i : Usize), out.val.length ≤ i.val →
      ∃ r, tree.refine_all_loop SI s keep genvs l out i = ok (.Ok r) := by
    intro out i ho
    induction hm : l.val.length - i.val generalizing out i with
    | zero =>
      rw [tree.refine_all_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len l := by rw [usize_lt_len]; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ k ih =>
      rw [tree.refine_all_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len l := by rw [usize_lt_len]; omega
      rw [ite_eq_left hlt]
      have hlt' : i.val < l.val.length := by rw [usize_lt_len] at hlt; exact hlt
      rw [index_ok _ _ hlt', Std.bind_ok]
      have e := hl.get hlt' (by omega)
      simp only [List.get_eq_getElem] at e
      obtain ⟨o, ho1⟩ := hO.2.1 keep genvs genvs' _ _ hg e (hP _ (List.getElem_mem _))
      rw [ho1, Std.bind_ok]
      obtain ⟨o1, hpo, eo1⟩ := push_ok out o (by omega)
      obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by omega)
      dsimp only
      rw [hpo, Std.bind_ok, hi3, Std.bind_ok]
      exact ih o1 i3 (by rw [eo1, ei3]; simp; omega) (by omega)
  exact key _ _ (by simp)

include hO in
theorem split_groups_complete (v : types.RequestVar) {envs : alloc.vec.Vec types.Env}
    {gs : alloc.vec.Vec (types.Name × alloc.vec.Vec types.Env)}
    {gs' : List (EntityType × List TypeEnv)} (hg : List.Forall₂ REnvGroup gs.val gs')
    {l : alloc.vec.Vec tree.Item} {l' : List Pass.Item} (hl : List.Forall₂ RItem l.val l')
    (hP : ∀ it ∈ l', P it) :
    ∃ r, tree.split_groups SI s v envs gs l = ok (.Ok r) := by
  have hn := hg.length_eq
  have := vec_len_le gs
  have key : ∀ (out : alloc.vec.Vec ((types.Name × alloc.vec.Vec types.Env) × alloc.vec.Vec (Option tree.Item)))
      (i : Usize), out.val.length ≤ i.val →
      ∃ r, tree.split_groups_loop SI s v envs gs l out i = ok (.Ok r) := by
    intro out i ho
    induction hm : gs.val.length - i.val generalizing out i with
    | zero =>
      rw [tree.split_groups_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len gs := by rw [usize_lt_len]; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ k ih =>
      rw [tree.split_groups_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len gs := by rw [usize_lt_len]; omega
      rw [ite_eq_left hlt]
      have hlt' : i.val < gs.val.length := by rw [usize_lt_len] at hlt; exact hlt
      rw [index_ok _ _ hlt', Std.bind_ok]
      have e := hg.get hlt' (by omega)
      simp only [List.get_eq_getElem] at e
      generalize gs.val[i.val] = q at e ⊢
      obtain ⟨n, ge⟩ := q
      simp only [Aeneas.Std.uncurry]
      simp only [REnvGroup] at e
      obtain ⟨keep, hkeep, -⟩ := spec_ok_exists (keep_of_type_loop_spec v envs n
        (alloc.vec.Vec.new _) 0#usize (by simp))
      simp only [tree.keep_of_type]
      rw [hkeep, Std.bind_ok]
      obtain ⟨r1, hr1⟩ := refine_all_complete SI s hO keep e.2 hl hP
      rw [hr1, Std.bind_ok]
      dsimp only
      obtain ⟨n1, hn1, -⟩ := spec_ok_exists (clone_name_spec n)
      obtain ⟨g1, hg1, -⟩ := spec_ok_exists (clone_envs_spec ge)
      obtain ⟨o1, hpo, eo1⟩ := push_ok out ((n1, g1), r1) (by omega)
      obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by omega)
      rw [hn1, Std.bind_ok, hg1, Std.bind_ok, hpo, Std.bind_ok, hi3, Std.bind_ok]
      exact ih o1 i3 (by rw [eo1, ei3]; simp; omega) (by omega)
  exact key _ _ (by simp)

include hR hO in
theorem split_tree_complete_n (vs : alloc.vec.Vec types.RequestVar) :
    ∀ (m : Nat) (i : Usize), vs.val.length - i.val = m →
      ∀ {envs : alloc.vec.Vec types.Env} {envs' : List TypeEnv},
        List.Forall₂ REnv envs.val envs' →
      ∀ {l : alloc.vec.Vec tree.Item} {l' : List Pass.Item},
        List.Forall₂ RItem l.val l' → (∀ it ∈ l', P it) →
        SplitCallsOk base refine pays Bb Bp ((vs.val.map absVar).drop i.val) envs' l' →
        ∃ t, tree.split_tree SI s vs i envs l = ok (.Ok t) := by
  have hvsl := vec_len_le vs
  intro m
  induction m with
  | zero =>
    intro i hm envs envs' he l l' hl hP hC
    rw [tree.split_tree.eq_1]
    have hge : i ≥ alloc.vec.Vec.len vs := by rw [usize_ge_len]; omega
    rw [ite_eq_left hge]
    rw [List.drop_eq_nil_of_le (by simp; omega)] at hC
    exact hO.1 _ _ _ _ he hl hP hC
  | succ m ih =>
    intro i hm envs envs' he l l' hl hP hC
    rw [tree.split_tree.eq_1]
    have hge : ¬ i ≥ alloc.vec.Vec.len vs := by rw [usize_ge_len]; omega
    rw [ite_eq_right hge]
    have hvl : i.val < vs.val.length := by omega
    rw [index_ok _ _ hvl, Std.bind_ok]
    obtain ⟨gs, hgs⟩ := groups_of_total vs.val[i.val] envs
    have eg := groups_of_rel vs.val[i.val] he hgs
    have hgl := eg.length_eq
    rw [hgs, Std.bind_ok]
    rw [drop_map_cons absVar vs.val i.val hvl] at hC
    unfold SplitCallsOk at hC
    obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by omega)
    dsimp only
    split
    · rename_i hle
      rw [UScalar.le_equiv] at hle; simp at hle
      rw [ite_eq_left (by omega)] at hC
      rw [hi3, Std.bind_ok]
      exact ih i3 (by omega) he hl hP (by rw [ei3]; exact hC)
    · rename_i hle
      rw [UScalar.le_equiv] at hle; simp at hle
      rw [ite_eq_right (by omega)] at hC
      obtain ⟨hBp, hC2⟩ := hC
      obtain ⟨grp, hgrp⟩ := split_groups_complete SI s hO vs.val[i.val] eg hl hP
      have egr := split_groups_rel hR _ he eg hl hgrp
      rw [hgrp, Std.bind_ok]
      dsimp only
      obtain ⟨b, hb⟩ := hO.2.2.1 l l' grp _ hl egr hP hBp
      have eb := hR.2.2 _ _ _ _ _ hl egr hb
      rw [hb, Std.bind_ok]
      dsimp only
      split
      · rename_i hbt
        rw [ite_eq_left (by rw [← eb]; exact hbt)] at hC2
        rw [hi3, Std.bind_ok]
        -- the cases
        have hgn := egr.length_eq
        have hgrl := vec_len_le grp
        have key : ∀ (out : alloc.vec.Vec (types.Name × tree.Tree)) (j : Usize),
            out.val.length ≤ j.val →
            ∃ r, tree.split_cases_loop SI s vs i3 grp out j = ok (.Ok r) := by
          intro out j ho
          induction hk : grp.val.length - j.val generalizing out j with
          | zero =>
            rw [tree.split_cases_loop.eq_1]
            have : ¬ j < alloc.vec.Vec.len grp := by rw [usize_lt_len]; omega
            rw [ite_eq_right this]; exact ⟨_, rfl⟩
          | succ k ihk =>
            rw [tree.split_cases_loop.eq_1]
            have hlt : j < alloc.vec.Vec.len grp := by rw [usize_lt_len]; omega
            rw [ite_eq_left hlt]
            have hlt' : j.val < grp.val.length := by rw [usize_lt_len] at hlt; exact hlt
            rw [index_ok _ _ hlt', Std.bind_ok]
            have e := egr.get hlt' (by omega)
            simp only [List.get_eq_getElem] at e
            generalize hx' : ((groupsOf (absVar vs.val[i.val]) envs').map fun g => (g, l'.map (refine (envs'.map (varType (absVar vs.val[i.val]) · == g.1)) g.2)))[j.val]'(by simp only [List.length_map] at hgn ⊢; omega) = x' at e
            generalize grp.val[j.val] = q at e ⊢
            obtain ⟨⟨n, ge⟩, os⟩ := q
            simp only [Aeneas.Std.uncurry]
            simp only [RGrp, REnvGroup] at e
            obtain ⟨its, hits, -⟩ := spec_ok_exists (somes_spec os)
            rw [hits, Std.bind_ok]
            have eits := somes_rel e.2 hits
            have hPx : ∀ it ∈ x'.2.filterMap id, P it := by
              intro it hit
              obtain ⟨o, ho, hoe⟩ := List.mem_filterMap.1 hit
              subst hoe
              rw [← hx'] at ho
              simp only [List.getElem_map] at ho
              obtain ⟨y, hy, hyo⟩ := List.mem_map.1 ho
              exact hO.2.2.2 _ _ y _ (hP y hy) hyo
            obtain ⟨t, ht⟩ := ih i3 (by omega) e.1.2 eits hPx (by
              rw [ei3]; exact hC2 x' (by rw [← hx']; exact List.getElem_mem _))
            rw [ht, Std.bind_ok]
            dsimp only
            obtain ⟨n1, hn1, -⟩ := spec_ok_exists (clone_name_spec n)
            obtain ⟨o1, hpo, eo1⟩ := push_ok out (n1, t) (by omega)
            obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
            rw [hn1, Std.bind_ok, hpo, Std.bind_ok, hj1, Std.bind_ok]
            exact ihk o1 j1 (by rw [eo1, ej1]; simp; omega) (by omega)
        obtain ⟨cs, hcs⟩ := key (alloc.vec.Vec.new _) 0#usize (by simp)
        rw [tree.split_cases.eq_1, hcs, Std.bind_ok]
        dsimp only
        obtain ⟨rv, hrv, -⟩ := spec_ok_exists (clone_var_spec vs.val[i.val])
        rw [hrv, Std.bind_ok]; exact ⟨_, rfl⟩
      · rename_i hbt
        rw [ite_eq_right (by rw [← eb]; simpa using hbt)] at hC2
        rw [hi3, Std.bind_ok]
        exact ih i3 (by omega) he hl hP (by rw [ei3]; exact hC2)

end

/-- `SplitTreeCompleteB` holds for every measure: `split_tree` has no `usize` limit of its own. -/
theorem split_tree_completeB
    (M : (List Bool → List TypeEnv → Pass.Item → Option Pass.Item) → List Var → List TypeEnv →
      List Pass.Item → Nat) : SplitTreeCompleteB M := by
  intro S SI s base refine pays P Bb Bp hR hO vs i envs envs' l l' he hl hP hC _
  exact split_tree_complete_n SI s hR hO vs _ i rfl he hl hP hC

end CedarcProofs.Dec
