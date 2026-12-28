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
import CedarcProofs.Complete.Full.Loops
import CedarcSpec.Thm.Pass.Size
import CedarcProofs.Complete.Decision.IndexTree

/-!
# Completeness of the generic tree engine

`tree.index`, `tree.lower_tree` and `tree.split_tree` (`tree.rs`) return `Ok` on every input
related to a Lean input, under the size hypotheses below. `tree.index_tree` is proved total in
`Complete/Decision/IndexTree.lean`.

`index k ps` fails only when the position `k + ps.length - 1` of its last item does not fit in a
`usize`. `lower_tree` and `split_tree` fail only where a method of
their `Lower` or `Split` instance fails.

The last section defines the measures of these functions in `IRMeas`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass

namespace CedarcProofs.CF
open CedarcProofs cedarc_kernel

/-- `ltot`, closing the goals `(a, b) ∈ v` that remain from a pair `(a, b) = v[i]`. -/
macro "ltotm" v:term:max i:ident eq:ident xs:ident* : tactic => `(tactic| (
  induction hm : ($v).val.length - ($i).val generalizing $i:ident $xs:ident* with
  | zero => rw [$eq:ident]; split <;> (try (exfalso; simp_all; scalar_tac)) <;> tot4
  | succ k ih =>
    rw [$eq:ident]; tot4
    all_goals (rw [‹(_, _) = _›]; exact List.getElem_mem _)))

theorem tree_index_spec (k : Usize) (ps : alloc.vec.Vec (types.Policy × types.MTypedExpr))
    (hk : k.val + ps.val.length ≤ Usize.max + 1) :
    tree.index k ps ⦃ r => OkP (fun _ => True) r ⦄ := by
  have := vec_len_le ps
  unfold tree.index; tot4
attribute [step] tree_index_spec

/-! ### `lower_tree` -/

/-- The Rust item `it` is related to a Lean item that satisfies `P`. -/
def IOk (P : Pass.Item → Prop) (it : tree.Item) : Prop := ∃ it', RItem it it' ∧ P it'

/-- The Rust tree `t` is related to a Lean tree whose leaf items satisfy `P`. -/
def TOk (P : Pass.Item → Prop) (t : tree.Tree) : Prop :=
  ∃ t', RTree t t' ∧ ∀ it' ∈ (leafItems t').flatten, P it'

theorem tok_child {X Y : Type} {P : Pass.Item → Prop} {Rel : X × tree.Tree → Y × Pass.Tree Pass.Item → Prop}
    (hR : ∀ p q, Rel p q → RTree p.2 q.2) {cs : List (X × tree.Tree)} {cs' : List (Y × Pass.Tree Pass.Item)}
    (hrel : List.Forall₂ Rel cs cs') (hP : ∀ it' ∈ (cs'.flatMap fun p => leafItems p.2).flatten, P it') :
    ∀ u t, (u, t) ∈ cs → TOk P t := by
  intro u t hm
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hm
  have hl := hrel.length_eq
  have e := hrel.get hj (by omega)
  simp only [List.get_eq_getElem, hjeq] at e
  refine ⟨_, hR _ _ e, fun it' hit => hP it' ?_⟩
  simp only [List.mem_flatten, List.mem_flatMap] at hit ⊢
  obtain ⟨L, hL, hit⟩ := hit
  exact ⟨L, ⟨cs'[j], List.getElem_mem _, hL⟩, hit⟩

theorem mem_trsz_cv {cs : alloc.vec.Vec (alloc.vec.Vec types.Uid × tree.Tree)} :
    ∀ u t, (u, t) ∈ cs.val → trsz t < cvsz cs := by
  intro u t hm
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hm
  have := cvsz_get cs j hj; rw [hjeq] at this; exact this

theorem mem_trsz_nv {cs : alloc.vec.Vec (types.Name × tree.Tree)} :
    ∀ u t, (u, t) ∈ cs.val → trsz t < nvsz cs := by
  intro u t hm
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hm
  have := nvsz_get cs j hj; rw [hjeq] at this; exact this

theorem mem_trsz_uv {cs : alloc.vec.Vec (types.Uid × tree.Tree)} :
    ∀ u t, (u, t) ∈ cs.val → trsz t < uvsz cs := by
  intro u t hm
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hm
  have := uvsz_get cs j hj; rw [hjeq] at this; exact this

section
variable {L : Type} (LI : tree.Lower L) (l : L) (P : Pass.Item → Prop)
  (hci : ∀ us it, IOk P it → LI.code_in l us it ⦃ r => OkP (fun _ => True) r ⦄)
  (hc : ∀ it, IOk P it → LI.code l it ⦃ r => OkP (fun _ => True) r ⦄)
include hci hc

theorem item_code_ok (cls : Option (alloc.vec.Vec types.Uid)) (it : tree.Item) (h : IOk P it) :
    tree.item_code LI l cls it ⦃ r => OkP (fun _ => True) r ⦄ := by
  unfold tree.item_code
  cases cls with
  | none => exact hc it h
  | some us => exact hci us it h

theorem lower_items_loop_ok (cls : Option (alloc.vec.Vec types.Uid)) (items : alloc.vec.Vec tree.Item)
    (hit : ∀ it ∈ items.val, IOk P it) (out : alloc.vec.Vec ir.Code) (i : Usize)
    (ho : out.val.length ≤ i.val) (hi : i.val ≤ items.val.length) :
    tree.lower_items_loop LI l cls items out i ⦃ r => OkP (fun _ => True) r ⦄ := by
  have := vec_len_le items
  have hic := item_code_ok LI l P hci hc cls
  ltot items i tree.lower_items_loop.eq_1 out

omit hci hc in
theorem lower_classes_loop_ok (cs : alloc.vec.Vec (alloc.vec.Vec types.Uid × tree.Tree))
    (hch : ∀ us t, (us, t) ∈ cs.val → ∀ cls, tree.lower_tree LI l cls t ⦃ r => OkP (fun _ => True) r ⦄)
    (out : alloc.vec.Vec (alloc.vec.Vec types.Uid × ir.Code)) (i : Usize)
    (ho : out.val.length ≤ i.val) (hi : i.val ≤ cs.val.length) :
    tree.lower_classes_loop LI l cs out i ⦃ r => OkP (fun _ => True) r ⦄ := by
  have := vec_len_le cs
  ltotm cs i tree.lower_classes_loop.eq_1 out

omit hci hc in
theorem lower_cases_loop_ok (cls : Option (alloc.vec.Vec types.Uid)) (cs : alloc.vec.Vec (types.Name × tree.Tree))
    (hch : ∀ us t, (us, t) ∈ cs.val → ∀ cls, tree.lower_tree LI l cls t ⦃ r => OkP (fun _ => True) r ⦄)
    (out : alloc.vec.Vec (types.Name × ir.Code)) (i : Usize)
    (ho : out.val.length ≤ i.val) (hi : i.val ≤ cs.val.length) :
    tree.lower_cases_loop LI l cls cs out i ⦃ r => OkP (fun _ => True) r ⦄ := by
  have := vec_len_le cs
  ltotm cs i tree.lower_cases_loop.eq_1 out

omit hci hc in
theorem lower_groups_loop_ok (cls : Option (alloc.vec.Vec types.Uid)) (cs : alloc.vec.Vec (types.Uid × tree.Tree))
    (hch : ∀ us t, (us, t) ∈ cs.val → ∀ cls, tree.lower_tree LI l cls t ⦃ r => OkP (fun _ => True) r ⦄)
    (out : alloc.vec.Vec (types.Uid × ir.Code)) (i : Usize)
    (ho : out.val.length ≤ i.val) (hi : i.val ≤ cs.val.length) :
    tree.lower_groups_loop LI l cls cs out i ⦃ r => OkP (fun _ => True) r ⦄ := by
  have := vec_len_le cs
  ltotm cs i tree.lower_groups_loop.eq_1 out

theorem lower_tree_ok_n : ∀ (n : Nat) (t : tree.Tree), trsz t < n → TOk P t →
    ∀ cls, tree.lower_tree LI l cls t ⦃ r => OkP (fun _ => True) r ⦄ := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro t hn ⟨t', ht, hP⟩ cls
    rw [tree.lower_tree.eq_def]
    cases t with
    | Leaf envs items =>
      cases t' <;> simp only [RTree] at ht
      obtain ⟨-, hi⟩ := ht
      simp only [leafItems, List.flatten_cons, List.flatten_nil, List.append_nil] at hP
      have hit : ∀ it ∈ items.val, IOk P it := by
        intro it hm
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hm
        have hl := hi.length_eq
        have e := hi.get hj (by omega)
        simp only [List.get_eq_getElem, hjeq] at e
        exact ⟨_, e, hP _ (List.getElem_mem _)⟩
      have : tree.lower_items LI l cls items ⦃ r => OkP (fun _ => True) r ⦄ := by
        unfold tree.lower_items; exact lower_items_loop_ok LI l P hci hc cls items hit _ _ (by simp) (by simp)
      tot4
    | Action cs =>
      cases t' <;> simp only [RTree] at ht
      rename_i cs'
      rw [RTClasses_iff] at ht
      simp only [trsz] at hn
      simp only [leafItems, leafItemsClasses_eq] at hP
      have hch : ∀ us t, (us, t) ∈ cs.val → ∀ cls, tree.lower_tree LI l cls t ⦃ r => OkP (fun _ => True) r ⦄ :=
        fun us t hm cls => ih t (by have := mem_trsz_cv us t hm; omega)
          (tok_child (fun p q h => h.2) ht hP us t hm) cls
      have : tree.lower_classes LI l cs ⦃ r => OkP (fun _ => True) r ⦄ := by
        unfold tree.lower_classes; exact lower_classes_loop_ok LI l cs hch _ _ (by simp) (by simp)
      tot4
    | TypeIs v cs =>
      cases t' <;> simp only [RTree] at ht
      rename_i v' cs'
      obtain ⟨-, ht⟩ := ht
      rw [RTCases_iff] at ht
      simp only [trsz] at hn
      simp only [leafItems, leafItemsCases_eq] at hP
      have hch : ∀ us t, (us, t) ∈ cs.val → ∀ cls, tree.lower_tree LI l cls t ⦃ r => OkP (fun _ => True) r ⦄ :=
        fun us t hm cls => ih t (by have := mem_trsz_nv us t hm; omega)
          (tok_child (fun p q h => h.2) ht hP us t hm) cls
      have : tree.lower_cases LI l cls cs ⦃ r => OkP (fun _ => True) r ⦄ := by
        unfold tree.lower_cases; exact lower_cases_loop_ok LI l cls cs hch _ _ (by simp) (by simp)
      tot4
    | Uid v gs rest =>
      cases t' <;> simp only [RTree] at ht
      rename_i v' gs' rest'
      obtain ⟨-, hg, hr⟩ := ht
      rw [RTGroups_iff] at hg
      simp only [trsz] at hn
      simp only [leafItems, leafItemsGroups_eq, List.flatten_append, List.mem_append] at hP
      have hch : ∀ us t, (us, t) ∈ gs.val → ∀ cls, tree.lower_tree LI l cls t ⦃ r => OkP (fun _ => True) r ⦄ :=
        fun us t hm cls => ih t (by have := mem_trsz_uv us t hm; omega)
          (tok_child (fun p q h => h.2) hg (fun it h => hP it (Or.inr h)) us t hm) cls
      have : tree.lower_groups LI l cls gs ⦃ r => OkP (fun _ => True) r ⦄ := by
        unfold tree.lower_groups; exact lower_groups_loop_ok LI l cls gs hch _ _ (by simp) (by simp)
      have hrest := ih rest (by omega) ⟨rest', hr, fun it h => hP it (Or.inl h)⟩ cls
      tot4
    | Seq a b =>
      cases t' <;> simp only [RTree] at ht
      rename_i a' b'
      obtain ⟨ha, hb⟩ := ht
      simp only [trsz] at hn
      simp only [leafItems, List.flatten_append, List.mem_append] at hP
      have h1 := ih a (by omega) ⟨a', ha, fun it h => hP it (Or.inl h)⟩ cls
      have h2 := ih b (by omega) ⟨b', hb, fun it h => hP it (Or.inr h)⟩ cls
      tot4
    | Halt => tot4

end

/-! ### `split_tree` -/

theorem forall2_iok {P : Pass.Item → Prop} {l : List tree.Item} {l' : List Pass.Item}
    (h : List.Forall₂ RItem l l') (hp : ∀ x ∈ l', P x) : ∀ it ∈ l, IOk P it := by
  intro it hm
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hm
  have hl := h.length_eq
  have e := h.get hj (by omega)
  simp only [List.get_eq_getElem] at e
  exact ⟨_, e, hp _ (List.getElem_mem _)⟩

theorem groupsOf_length_le (v : Var) (envs : List TypeEnv) :
    (groupsOf v envs).length ≤ envs.length := by
  have hs := groupsOf_sum v envs
  have : ((groupsOf v envs).map fun _ => 1).sum ≤ ((groupsOf v envs).map fun g => g.2.length).sum :=
    sum_le_sum (fun g hg => by
      have := groupsOf_mem hg
      cases h : g.2 with
      | nil => exact absurd h this
      | cons _ _ => simp)
  simp at this; omega

theorem groupsOf_mem_le {v : Var} {envs : List TypeEnv} {g : EntityType × List TypeEnv}
    (h : g ∈ groupsOf v envs) : g.2.length ≤ envs.length :=
  le_trans (List.le_sum_of_mem (List.mem_map_of_mem (f := fun g => g.2.length) h)) (groupsOf_sum v envs)

theorem somes_ok' (xs : alloc.vec.Vec (Option tree.Item)) :
    tree.somes xs ⦃ r => ∀ ys, List.Forall₂ (ROpt RItem) xs.val ys →
      List.Forall₂ RItem r.val (ys.filterMap id) ⦄ := by
  obtain ⟨r, hr, -⟩ := spec_ok_exists (tree_somes_spec xs)
  rw [hr]; simp only [WP.spec_ok]; intro ys h; exact somes_rel h hr

section
variable {S : Type} (SI : tree.Split S) (s : S) (P : Pass.Item → Prop) (E N : Nat)

/-- The environments of a call of `split_tree` are related to Lean environments, and its items
    to Lean items that satisfy `P`; there are at most `E` environments and `N` items. -/
def SInv (envs : alloc.vec.Vec types.Env) (l : alloc.vec.Vec tree.Item) : Prop :=
  ∃ envs' l', List.Forall₂ REnv envs.val envs' ∧ List.Forall₂ RItem l.val l' ∧ (∀ x ∈ l', P x) ∧
    envs'.length ≤ E ∧ l'.length ≤ N

theorem refine_all_loop_ok
    (hrefine : ∀ keep genvs it, (∃ genvs', List.Forall₂ REnv genvs.val genvs') → IOk P it →
      SI.refine s keep genvs it ⦃ r => OkP (fun _ => True) r ⦄)
    (keep : alloc.vec.Vec Bool) (genvs : alloc.vec.Vec types.Env)
    (hQ : ∃ genvs', List.Forall₂ REnv genvs.val genvs') (l : alloc.vec.Vec tree.Item)
    (hl : ∀ it ∈ l.val, IOk P it) (out : alloc.vec.Vec (Option tree.Item)) (i : Usize)
    (ho : out.val.length ≤ i.val) (hi : i.val ≤ l.val.length) :
    tree.refine_all_loop SI s keep genvs l out i ⦃ r => OkP (fun _ => True) r ⦄ := by
  have := vec_len_le l
  ltot l i tree.refine_all_loop.eq_1 out

theorem split_groups_loop_ok
    (hrefine : ∀ keep genvs it, (∃ genvs', List.Forall₂ REnv genvs.val genvs') → IOk P it →
      SI.refine s keep genvs it ⦃ r => OkP (fun _ => True) r ⦄)
    (v : types.RequestVar) (envs : alloc.vec.Vec types.Env)
    (gs : alloc.vec.Vec (types.Name × alloc.vec.Vec types.Env))
    (hgs : ∀ n genvs, (n, genvs) ∈ gs.val → ∃ genvs', List.Forall₂ REnv genvs.val genvs')
    (l : alloc.vec.Vec tree.Item) (hl : ∀ it ∈ l.val, IOk P it)
    (out : alloc.vec.Vec ((types.Name × alloc.vec.Vec types.Env) × alloc.vec.Vec (Option tree.Item)))
    (i : Usize) (ho : out.val.length ≤ i.val) (hi : i.val ≤ gs.val.length) :
    tree.split_groups_loop SI s v envs gs l out i ⦃ r => OkP (fun _ => True) r ⦄ := by
  have := vec_len_le gs
  have hra : ∀ keep genvs, (∃ genvs', List.Forall₂ REnv genvs.val genvs') →
      tree.refine_all SI s keep genvs l ⦃ r => OkP (fun _ => True) r ⦄ := fun keep genvs hQ => by
    unfold tree.refine_all
    exact refine_all_loop_ok SI s P hrefine keep genvs hQ l hl _ _ (by simp) (by simp)
  induction hm : gs.val.length - i.val generalizing i out with
  | zero =>
    rw [tree.split_groups_loop.eq_1]
    split
    · exfalso; simp_all; scalar_tac
    · tot4
  | succ k ih =>
    rw [tree.split_groups_loop.eq_1]; tot4
    exact hgs _ _ (by rw [‹(_, _) = _›]; exact List.getElem_mem _)

theorem split_cases_loop_ok (vs : alloc.vec.Vec types.RequestVar) (i : Usize)
    (hIH : ∀ envs l, SInv P E N envs l → tree.split_tree SI s vs i envs l ⦃ r => OkP (fun _ => True) r ⦄)
    (grp : alloc.vec.Vec ((types.Name × alloc.vec.Vec types.Env) × alloc.vec.Vec (Option tree.Item)))
    (grp' : List ((EntityType × List TypeEnv) × List (Option Pass.Item)))
    (hgrp : List.Forall₂ RGrp grp.val grp')
    (hG : ∀ g ∈ grp', g.1.2.length ≤ E ∧ (∀ x ∈ g.2.filterMap id, P x) ∧ (g.2.filterMap id).length ≤ N)
    (out : alloc.vec.Vec (types.Name × tree.Tree)) (j : Usize)
    (ho : out.val.length ≤ j.val) (hj : j.val ≤ grp.val.length) :
    tree.split_cases_loop SI s vs i grp out j ⦃ r => OkP (fun _ => True) r ⦄ := by
  have := vec_len_le grp
  have hl := hgrp.length_eq
  have hsub : ∀ (j : Nat) (hj : j < grp.val.length) n v v1 v2, ((n, v), v1) = grp.val[j] →
      (∀ ys, List.Forall₂ (ROpt RItem) v1.val ys → List.Forall₂ RItem v2.val (ys.filterMap id)) →
      SInv P E N v v2 := by
    intro j hj n v v1 v2 he hv2
    have e := hgrp.get hj (by omega)
    simp only [List.get_eq_getElem, ← he] at e
    obtain ⟨⟨-, hv⟩, ho⟩ := e
    have hr := hv2 _ ho
    obtain ⟨h1, h2, h3⟩ := hG _ (List.getElem_mem (show j < grp'.length by omega))
    exact ⟨_, _, hv, hr, h2, h1, h3⟩
  induction hm : grp.val.length - j.val generalizing j out with
  | zero =>
    rw [tree.split_cases_loop.eq_1]
    split
    · exfalso; simp_all; scalar_tac
    · tot4
  | succ k ih =>
    rw [tree.split_cases_loop.eq_1]
    have hjl : j.val < grp.val.length := by omega
    have hs' := hsub j.val hjl
    have hsomes := somes_ok'
    tot4

theorem split_tree_ok {base : List TypeEnv → List Pass.Item → Pass.Tree Pass.Item}
    {refine : List Bool → List TypeEnv → Pass.Item → Option Pass.Item}
    {pays : List Pass.Item → List ((EntityType × List TypeEnv) × List (Option Pass.Item)) → Bool}
    (hS : SplitRel SI s base refine pays)
    (hP : ∀ keep genvs' it' o', P it' → refine keep genvs' it' = some o' → P o')
    (hbase : ∀ envs l, SInv P E N envs l → SI.base s envs l ⦃ r => OkP (fun _ => True) r ⦄)
    (hrefine : ∀ keep genvs it, (∃ genvs', List.Forall₂ REnv genvs.val genvs') → IOk P it →
      SI.refine s keep genvs it ⦃ r => OkP (fun _ => True) r ⦄)
    (hpays : ∀ l l' grp grp', List.Forall₂ RItem l.val l' → List.Forall₂ RGrp grp.val grp' →
      (∀ x ∈ l', P x) → l'.length ≤ N → grp'.length ≤ E → SI.pays s l grp ⦃ r => OkP (fun _ => True) r ⦄)
    (vs : alloc.vec.Vec types.RequestVar) :
    ∀ (n : Nat) (i : Usize) envs l, vs.val.length - i.val = n → SInv P E N envs l →
      tree.split_tree SI s vs i envs l ⦃ r => OkP (fun _ => True) r ⦄ := by
  have := vec_len_le vs
  intro n
  induction n with
  | zero =>
    intro i envs l hm hI
    rw [tree.split_tree.eq_1]
    have : i >= alloc.vec.Vec.len vs := by scalar_tac
    simp only [this, ↓reduceIte]
    exact hbase _ _ hI
  | succ n ih =>
    intro i envs l hm hI
    obtain ⟨envs', l', he, hl, hp, hE, hN⟩ := hI
    rw [tree.split_tree.eq_1]
    have hlt : ¬ (i >= alloc.vec.Vec.len vs) := by scalar_tac
    have hlt' : i.val < vs.val.length := by scalar_tac
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨gs, hgs, -⟩ := spec_ok_exists (irhelp_groups_of_spec vs.val[i.val] envs)
    rw [hgs, Std.bind_ok]
    have eg := groups_of_rel vs.val[i.val] he hgs
    obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by scalar_tac)
    split
    · rw [hi3, Std.bind_ok]; exact ih i3 envs l (by omega) ⟨_, _, he, hl, hp, hE, hN⟩
    · have hgsr : ∀ n genvs, (n, genvs) ∈ gs.val → ∃ genvs', List.Forall₂ REnv genvs.val genvs' := by
        intro n genvs hm
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hm
        have hgl := eg.length_eq
        have e := eg.get hj (by omega)
        simp only [List.get_eq_getElem, hjeq] at e
        exact ⟨_, e.2⟩
      have hli := forall2_iok hl hp
      obtain ⟨grp, hgrp, -⟩ := okP_exists (show tree.split_groups SI s vs.val[i.val] envs gs l ⦃ r => OkP (fun _ => True) r ⦄ by
        unfold tree.split_groups
        exact split_groups_loop_ok SI s P hrefine _ envs gs hgsr l hli _ _ (by simp) (by simp))
      rw [hgrp, Std.bind_ok]
      dsimp only
      have egr := split_groups_rel hS _ he eg hl hgrp
      obtain ⟨b, hb, -⟩ := okP_exists (hpays l l' grp _ hl egr hp hN
        (by simp only [List.length_map]; exact le_trans (groupsOf_length_le _ _) hE))
      rw [hb, Std.bind_ok]
      dsimp only
      split
      · rw [hi3, Std.bind_ok]
        have hG : ∀ g ∈ (groupsOf (absVar vs.val[i.val]) envs').map (fun g =>
            (g, l'.map (refine (envs'.map (varType (absVar vs.val[i.val]) · == g.1)) g.2))),
            g.1.2.length ≤ E ∧ (∀ x ∈ g.2.filterMap id, P x) ∧ (g.2.filterMap id).length ≤ N := by
          intro g hg
          simp only [List.mem_map] at hg
          obtain ⟨g0, hg0, rfl⟩ := hg
          refine ⟨le_trans (groupsOf_mem_le hg0) hE, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_filterMap, List.mem_map, id] at hx
            obtain ⟨o, ⟨a, ha, rfl⟩, ho⟩ := hx
            exact hP _ _ _ _ (hp a ha) ho
          · exact le_trans (List.length_filterMap_le _ _) (by simp; omega)
        have hc := split_cases_loop_ok SI s P E N vs i3 (fun envs l hI => ih i3 envs l (by omega) hI)
          grp _ egr hG (alloc.vec.Vec.new _) 0#usize (by simp) (by simp)
        obtain ⟨cs, hcs, -⟩ := okP_exists (show tree.split_cases SI s vs i3 grp ⦃ r => OkP (fun _ => True) r ⦄ by
          unfold tree.split_cases; exact hc)
        rw [hcs, Std.bind_ok]
        simp [clone_var_total]
      · rw [hi3, Std.bind_ok]; exact ih i3 envs l (by omega) ⟨_, _, he, hl, hp, hE, hN⟩

end

end CedarcProofs.CF

/-!
## Measures of the tree engine

The measures of `tree.index`, `tree.index_tree`, `tree.lower_tree` and `tree.split_tree` in the
measure `IRMeas` of the full path.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass

namespace CedarcProofs
open cedarc_kernel CF

/-- The position of the last item that `tree.index k ps` builds: `k + ps.length - 1`. -/
def indexMeas (k : Nat) (ps : List (Policy × Merged.MTypedExpr)) : Nat := k + ps.length - 1

/-- `index_tree` has no limit of its own: the measure is `0`. -/
def indexTreeMeas (_envs : List TypeEnv) (_vs : List Var) (_l : List Pass.Item) : Nat := 0

/-- `lower_tree` has no limit of its own: the measure is `0`. -/
def lowerTreeMeas (_t : Pass.Tree Pass.Item) : Nat := 0

/-- `split_tree` has no limit of its own: the measure is `0`. -/
def splitTreeMeas (_refine : List Bool → List TypeEnv → Pass.Item → Option Pass.Item) (_vs : List Var)
    (_envs : List TypeEnv) (_l : List Pass.Item) : Nat := 0

end CedarcProofs
