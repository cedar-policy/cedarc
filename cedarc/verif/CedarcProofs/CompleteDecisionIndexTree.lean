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
import CedarcProofs.CompleteDecisionIndex
import CedarcSpec.Thm.Pass.Size

/-!
# Completeness of `index_tree` for every measure

`index_tree` (the generic tree engine of the full piece) has one `usize` limit: `pays_pinned`
sums the sizes of the pinned groups (`sum_lens`, `CompileErr::Overflow`). The groups of
`pinnedGroups` have distinct keys and each item is in the group of its key, so the sum is at most
the number of items (`pinnedGroups_sum_le`), which fits in a `Vec`. The other loops push one value
per element. We prove `IndexTreeComplete M` for every measure `M` (`index_tree_complete_any`),
a private copy in the sense of the plan.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass
open cedarc_kernel

namespace CedarcProofs.Dec
open CedarcProofs

/-! ### The groups of `pinnedGroups` partition the pinned items -/

theorem nodup_filter_eq_le_one {κ : Type} [DecidableEq κ] {D : List κ} (hD : D.Nodup) (k : Option κ) :
    (D.filter fun x => k == some x).length ≤ 1 := by
  induction D with
  | nil => simp
  | cons y D ih =>
    rw [List.nodup_cons] at hD
    by_cases hy : (k == some y) = true
    · simp only [List.filter_cons, hy, ↓reduceIte, List.length_cons]
      have : (D.filter fun x => k == some x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hkx
        simp only [beq_iff_eq] at hy hkx
        rw [hy] at hkx; cases hkx; exact hD.1 hx
      rw [this]; simp
    · simp only [List.filter_cons, hy, Bool.false_eq_true, ↓reduceIte]
      exact ih hD.2

theorem sum_filter_le {α κ : Type} [DecidableEq κ] (key : α → Option κ) {D : List κ} (hD : D.Nodup) :
    ∀ xs : List α, ((D.map fun k => (xs.filter fun x => key x == some k).length)).sum ≤ xs.length
  | [] => by simp
  | x :: xs => by
    have ih := sum_filter_le key hD xs
    have e : (D.map fun k => ((x :: xs).filter fun x => key x == some k).length) =
        D.map (fun k => (if key x == some k then 1 else 0) +
          (xs.filter fun x => key x == some k).length) := by
      apply List.map_congr_left
      intro k _
      simp only [List.filter_cons]
      split <;> simp; omega
    rw [e, List.sum_map_add]
    have h1 : (D.map fun k => if key x == some k then 1 else 0).sum = (D.filter fun k => key x == some k).length := by
      clear e ih hD
      induction D with
      | nil => simp
      | cons y D ih => simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]; split <;> simp_all; omega
    rw [h1]
    have := nodup_filter_eq_le_one hD (key x)
    simp only [List.length_cons]
    omega

/-- The sizes of the groups of `pinnedGroups key xs` sum to at most the length of `xs`. -/
theorem pinnedGroups_sum_le {α : Type} (key : α → Option EntityUID) (xs : List α) :
    ((pinnedGroups key xs).map (·.2.length)).sum ≤ xs.length := by
  unfold pinnedGroups
  rw [List.map_map]
  exact sum_filter_le key (Cedarc.Pass.nodup_eraseDups _) xs

/-! ### The loops of `index_tree` -/

@[step] theorem pin_of_spec (v : types.RequestVar) (p : types.Policy) :
    irhelp.pin_of v p ⦃ _ => True ⦄ := by
  unfold irhelp.pin_of; cases v <;> tot2

theorem pins_loop_spec (v : types.RequestVar) (l : alloc.vec.Vec tree.Item)
    (out : alloc.vec.Vec (Option types.Uid)) (i : Usize) (ho : out.val.length ≤ i.val) :
    tree.pins_loop v l out i ⦃ _ => True ⦄ := by
  have := vec_len_le l
  loop_tot_out l i out tree.pins_loop.eq_1

@[step] theorem is_none_uid_spec (o : Option types.Uid) : tree.is_none_uid o ⦃ _ => True ⦄ := by
  unfold tree.is_none_uid; cases o <;> simp

theorem unpinned_loop_spec (v : types.RequestVar) (l out : alloc.vec.Vec tree.Item) (i : Usize)
    (ho : out.val.length ≤ i.val) : tree.unpinned_loop v l out i ⦃ _ => True ⦄ := by
  have := vec_len_le l
  loop_tot_out l i out tree.unpinned_loop.eq_1

theorem pinned_leaves_loop_spec (envs : alloc.vec.Vec types.Env)
    (gs : alloc.vec.Vec (types.Uid × alloc.vec.Vec tree.Item))
    (out : alloc.vec.Vec (types.Uid × tree.Tree)) (i : Usize) (ho : out.val.length ≤ i.val) :
    tree.pinned_leaves_loop envs gs out i ⦃ _ => True ⦄ := by
  have := vec_len_le gs
  loop_tot_out gs i out tree.pinned_leaves_loop.eq_1

theorem pinned_groups_loop0_spec (keys : alloc.vec.Vec (Option types.Uid))
    (out : alloc.vec.Vec types.Uid) (i : Usize) (ho : out.val.length ≤ i.val) :
    irhelp.pinned_groups_loop0 keys out i ⦃ _ => True ⦄ := by
  have := vec_len_le keys
  loop_tot_out keys i out irhelp.pinned_groups_loop0.eq_1

@[step] theorem key_is_spec (k : Option types.Uid) (u : types.Uid) :
    irhelp.key_is k u ⦃ _ => True ⦄ := by
  unfold irhelp.key_is; cases k <;> tot2

@[step] theorem item_class_dup_spec (x : tree.Item) :
    tree.ItemClass.Insts.Cedarc_kernelIrhelpClassUidItem.dup () x ⦃ _ => True ⦄ := by
  unfold tree.ItemClass.Insts.Cedarc_kernelIrhelpClassUidItem.dup; tot2

theorem with_key_loop_spec (keys : alloc.vec.Vec (Option types.Uid))
    (xs : alloc.vec.Vec tree.Item) (u : types.Uid) (out : alloc.vec.Vec tree.Item) (i : Usize)
    (ho : out.val.length ≤ i.val) :
    irhelp.with_key_loop tree.ItemClass.Insts.Cedarc_kernelIrhelpClassUidItem () keys xs u out i
      ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  induction hm : xs.val.length - i.val generalizing out i with
  | zero =>
    rw [irhelp.with_key_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    rw [ite_eq_right this]; simp
  | succ k ih =>
    rw [irhelp.with_key_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    rw [ite_eq_left hlt]
    have hlt' : i.val < xs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    dsimp only
    split
    · rename_i hk
      have hk' : i.val < keys.val.length := by rw [usize_lt_len] at hk; exact hk
      rw [index_ok _ _ hk', Std.bind_ok]
      obtain ⟨b, hb, -⟩ := spec_ok_exists (key_is_spec keys.val[i.val] u)
      rw [hb, Std.bind_ok]
      obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by omega)
      split
      · rw [index_ok _ _ hlt', Std.bind_ok]
        obtain ⟨t1, ht1, -⟩ := spec_ok_exists (item_class_dup_spec xs.val[i.val])
        obtain ⟨o1, ho1, eo1⟩ := push_ok out t1 (by omega)
        rw [ht1, Std.bind_ok, ho1, Std.bind_ok, hi3, Std.bind_ok]
        exact ih o1 i3 (by rw [eo1, ei3]; simp; omega) (by omega)
      · rw [Std.bind_ok, hi3, Std.bind_ok]
        exact ih out i3 (by omega) (by omega)
    · simp

theorem pinned_groups_loop1_spec (keys : alloc.vec.Vec (Option types.Uid))
    (xs : alloc.vec.Vec tree.Item) (ks : alloc.vec.Vec types.Uid)
    (out : alloc.vec.Vec (types.Uid × alloc.vec.Vec tree.Item)) (j : Usize)
    (ho : out.val.length ≤ j.val) :
    irhelp.pinned_groups_loop1 tree.ItemClass.Insts.Cedarc_kernelIrhelpClassUidItem () keys xs ks
      out j ⦃ _ => True ⦄ := by
  have := vec_len_le ks
  induction hm : ks.val.length - j.val generalizing out j with
  | zero =>
    rw [irhelp.pinned_groups_loop1.eq_1]
    have : ¬ j < alloc.vec.Vec.len ks := by rw [usize_lt_len]; omega
    rw [ite_eq_right this]; simp
  | succ k ih =>
    rw [irhelp.pinned_groups_loop1.eq_1]
    have hlt : j < alloc.vec.Vec.len ks := by rw [usize_lt_len]; omega
    rw [ite_eq_left hlt]
    have hlt' : j.val < ks.val.length := by rw [usize_lt_len] at hlt; exact hlt
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨u1, hu1, -⟩ := spec_ok_exists (clone_uid_spec ks.val[j.val])
    obtain ⟨w, hw, -⟩ := spec_ok_exists (with_key_loop_spec keys xs ks.val[j.val]
      (alloc.vec.Vec.new _) 0#usize (by simp))
    obtain ⟨o1, ho1, eo1⟩ := push_ok out (u1, w) (by omega)
    obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
    simp only [irhelp.with_key]
    rw [hu1, Std.bind_ok, hw, Std.bind_ok, ho1, Std.bind_ok, hj1, Std.bind_ok]
    exact ih o1 j1 (by rw [eo1, ej1]; simp; omega) (by omega)

theorem pinned_groups_total (keys : alloc.vec.Vec (Option types.Uid)) (xs : alloc.vec.Vec tree.Item) :
    ∃ r, irhelp.pinned_groups tree.ItemClass.Insts.Cedarc_kernelIrhelpClassUidItem () keys xs = ok r := by
  unfold irhelp.pinned_groups
  obtain ⟨s, hs, -⟩ := spec_ok_exists (pinned_groups_loop0_spec keys (alloc.vec.Vec.new _) 0#usize
    (by simp))
  obtain ⟨ks, hks, -⟩ := spec_ok_exists (erase_dups_uids_loop_spec s (alloc.vec.Vec.new _) 0#usize
    (by simp))
  obtain ⟨r, hr, -⟩ := spec_ok_exists (pinned_groups_loop1_spec keys xs ks (alloc.vec.Vec.new _)
    0#usize (by simp))
  simp only [irhelp.erase_dups_uids]
  exact ⟨r, by rw [hs, Std.bind_ok, hks, Std.bind_ok, hr]⟩

theorem sum_lens_loop_complete {A B : Type} {gs : alloc.vec.Vec (types.Uid × alloc.vec.Vec A)}
    {gl : List (EntityUID × List B)}
    (hg : List.Forall₂ (fun p q => p.2.val.length = q.2.length) gs.val gl)
    (hb : (gl.map (·.2.length)).sum ≤ Usize.max) :
    ∀ (n i : Usize), i.val ≤ gs.val.length → n.val = ((gl.take i.val).map (·.2.length)).sum →
      ∃ r, irhelp.sum_lens_loop gs n i = ok (.Ok r) := by
  have hl := hg.length_eq
  have := vec_len_le gs
  intro n i hi hn
  induction hm : gs.val.length - i.val generalizing n i with
  | zero =>
    rw [irhelp.sum_lens_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len gs := by rw [usize_lt_len]; omega
    rw [ite_eq_right this]; exact ⟨_, rfl⟩
  | succ k ih =>
    rw [irhelp.sum_lens_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len gs := by rw [usize_lt_len]; omega
    rw [ite_eq_left hlt]
    have hlt' : i.val < gs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    rw [index_ok _ _ hlt', Std.bind_ok]
    have e := hg.get hlt' (by omega)
    simp only [List.get_eq_getElem] at e
    generalize hq : gs.val[i.val] = q at e ⊢
    obtain ⟨u, v⟩ := q
    simp only [Aeneas.Std.uncurry]
    simp only at e
    have htake : ((gl.take (i.val + 1)).map (·.2.length)).sum =
        ((gl.take i.val).map (·.2.length)).sum + gl[i.val].2.length := by
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append]; simp
    have hle : ((gl.take (i.val + 1)).map (·.2.length)).sum ≤ (gl.map (·.2.length)).sum := by
      conv_rhs => rw [← List.take_append_drop (i.val + 1) gl]
      rw [List.map_append, List.sum_append]; omega
    obtain ⟨m, hm', em⟩ : ∃ m : Usize, cedarc_kernel.compiler.add_nat n (alloc.vec.Vec.len v) =
        ok (.Ok m) ∧ m.val = n.val + v.val.length := by
      unfold cedarc_kernel.compiler.add_nat
      have := Usize.checked_add_bv_spec n (alloc.vec.Vec.len v)
      cases hc : Usize.checked_add n (alloc.vec.Vec.len v) with
      | none =>
        rw [hc] at this; simp only at this
        rw [len_val] at this; omega
      | some z =>
        rw [hc] at this; simp only at this
        refine ⟨z, by simp [lift], ?_⟩
        rw [this.2.1, len_val]
    rw [hm', Std.bind_ok]
    dsimp only
    obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by omega)
    rw [hi3, Std.bind_ok]
    exact ih m i3 (by omega) (by rw [em, ei3, htake, hn, e]) (by omega)

/-- `index_tree envs vs i l` succeeds on every argument. -/
theorem index_tree_total (envs : alloc.vec.Vec types.Env) (vs : alloc.vec.Vec types.RequestVar) :
    ∀ (m : Nat) (i : Usize), vs.val.length - i.val = m →
      ∀ {l : alloc.vec.Vec tree.Item} {l' : List Pass.Item}, List.Forall₂ RItem l.val l' →
      ∃ t, tree.index_tree envs vs i l = ok (.Ok t) := by
  have hvsl := vec_len_le vs
  intro m
  induction m with
  | zero =>
    intro i hm l l' hl
    rw [tree.index_tree.eq_1]
    have hge : i ≥ alloc.vec.Vec.len vs := by rw [usize_ge_len]; omega
    rw [ite_eq_left hge]
    obtain ⟨v, hv, -⟩ := spec_ok_exists (clone_envs_spec envs)
    obtain ⟨v1, hv1, -⟩ := spec_ok_exists (clone_items_spec l)
    rw [hv, Std.bind_ok, hv1, Std.bind_ok]; exact ⟨_, rfl⟩
  | succ m ih =>
    intro i hm l l' hl
    rw [tree.index_tree.eq_1]
    have hge : ¬ i ≥ alloc.vec.Vec.len vs := by rw [usize_ge_len]; omega
    rw [ite_eq_right hge]
    have hvl : i.val < vs.val.length := by omega
    rw [index_ok _ _ hvl, Std.bind_ok]
    obtain ⟨keys, hk, -⟩ := spec_ok_exists (pins_loop_spec vs.val[i.val] l (alloc.vec.Vec.new _)
      0#usize (by simp))
    simp only [tree.pins] at *
    rw [hk, Std.bind_ok]
    have ek := pins_rel vs.val[i.val] hl hk
    obtain ⟨gs, hgs⟩ := pinned_groups_total keys l
    have eg := pinned_groups_rel item_class_rel.2.2 _ ek hl hgs
    rw [hgs, Std.bind_ok]
    have egl : List.Forall₂ (fun p q => p.2.val.length = q.2.length) gs.val
        (pinnedGroups (fun it : Pass.Item => pinOf (absVar vs.val[i.val]) it.2.1) l') :=
      eg.imp fun _ _ e => e.2.length_eq
    obtain ⟨n, hn⟩ := sum_lens_loop_complete egl
      (by have := pinnedGroups_sum_le (fun it : Pass.Item => pinOf (absVar vs.val[i.val]) it.2.1) l'
          have := hl.length_eq; have := vec_len_le l; omega)
      0#usize 0#usize (by simp) (by simp)
    obtain ⟨b, hb⟩ : ∃ b, irhelp.pays_pinned gs = ok (.Ok b) := by
      unfold irhelp.pays_pinned irhelp.sum_lens
      rw [hn, Std.bind_ok]
      dsimp only
      have hfar : ∀ j : Usize, ∃ b, irhelp.all_far_loop gs n j = ok b := by
        intro j
        have := vec_len_le gs
        induction hm2 : gs.val.length - j.val generalizing j with
        | zero =>
          rw [irhelp.all_far_loop.eq_1]
          have : ¬ j < alloc.vec.Vec.len gs := by rw [usize_lt_len]; omega
          rw [ite_eq_right this]; exact ⟨_, rfl⟩
        | succ k ihk =>
          rw [irhelp.all_far_loop.eq_1]
          have hlt : j < alloc.vec.Vec.len gs := by rw [usize_lt_len]; omega
          rw [ite_eq_left hlt]
          have hlt' : j.val < gs.val.length := by rw [usize_lt_len] at hlt; exact hlt
          rw [index_ok _ _ hlt', Std.bind_ok]
          generalize gs.val[j.val] = q
          obtain ⟨_, v⟩ := q
          simp only [Aeneas.Std.uncurry]
          split
          · exact ⟨_, rfl⟩
          · rename_i hgt
            have : (alloc.vec.Vec.len v).val ≤ n.val := by
              have : ¬ n.val < (alloc.vec.Vec.len v).val := hgt; omega
            obtain ⟨d, hd, -⟩ := spec_ok_exists (Usize.sub_spec (x := n) (y := alloc.vec.Vec.len v)
              this)
            rw [hd, Std.bind_ok]
            split
            · exact ⟨_, rfl⟩
            · obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
              rw [hj1, Std.bind_ok]; exact ihk j1 (by omega)
      obtain ⟨b1, hb1⟩ := hfar 0#usize
      simp only [irhelp.all_far]
      split
      · rw [hb1, Std.bind_ok]; exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    rw [hb, Std.bind_ok]
    dsimp only
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
    split
    · rw [hi2, Std.bind_ok]
      obtain ⟨u, hu, -⟩ := spec_ok_exists (unpinned_loop_spec vs.val[i.val] l (alloc.vec.Vec.new _)
        0#usize (by simp))
      simp only [tree.unpinned] at *
      rw [hu, Std.bind_ok]
      obtain ⟨rest, hrest⟩ := ih i2 (by omega) (unpinned_rel _ hl hu)
      rw [hrest, Std.bind_ok]
      dsimp only
      obtain ⟨rv, hrv, -⟩ := spec_ok_exists (clone_var_spec vs.val[i.val])
      obtain ⟨pl, hpl, -⟩ := spec_ok_exists (pinned_leaves_loop_spec envs gs (alloc.vec.Vec.new _)
        0#usize (by simp))
      simp only [tree.pinned_leaves]
      rw [hrv, Std.bind_ok, hpl, Std.bind_ok]; exact ⟨_, rfl⟩
    · rw [hi2, Std.bind_ok]
      exact ih i2 (by omega) hl

/-- `IndexTreeComplete` holds for every measure. -/
theorem index_tree_complete_any (M : List TypeEnv → List Var → List Pass.Item → Nat) :
    IndexTreeComplete M := by
  intro envs envs' vs i l l' he hl _
  exact index_tree_total envs vs _ i rfl hl

end CedarcProofs.Dec
