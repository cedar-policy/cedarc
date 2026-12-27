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
import CedarcProofs.CompleteDecisionTree

/-!
# Completeness of `lower_tree` for every measure

`lower_tree` (the generic tree engine of the full piece) has no `usize` limit of its own: the
loops over the items, classes, cases and groups push one code per element, and `seqs`,
`dispatch_in`, `type_chain` and `uid_chain` only move codes out of a vector. It fails only where
a method of its `Lower` instance does. We prove `LowerTreeComplete M` for every measure `M`
(`lower_tree_complete_any`), a private copy in the sense of the plan.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass
open cedarc_kernel

namespace CedarcProofs.Dec
open CedarcProofs

theorem take_code_total (cs : alloc.vec.Vec ir.Code) (i : Usize) (hi : i.val < cs.val.length) :
    ∃ x cs1, irhelp.take_code cs i = ok (x, cs1) := by
  unfold irhelp.take_code
  obtain ⟨q, hq, -⟩ := spec_ok_exists (alloc.vec.Vec.index_mut_usize_spec cs i hi)
  rw [alloc.vec.Vec.index_mut_slice_index, hq, Std.bind_ok]
  exact ⟨_, _, rfl⟩

theorem take_code_in_total {A : Type} (cs : alloc.vec.Vec (A × ir.Code)) (i : Usize)
    (hi : i.val < cs.val.length) : ∃ x cs1, irhelp.take_code_in cs i = ok (x, cs1) := by
  unfold irhelp.take_code_in
  obtain ⟨q, hq, -⟩ := spec_ok_exists (alloc.vec.Vec.index_mut_usize_spec cs i hi)
  rw [alloc.vec.Vec.index_mut_slice_index, hq, Std.bind_ok]
  obtain ⟨⟨_, _⟩, _⟩ := q
  exact ⟨_, _, rfl⟩

theorem seqs_total (cs : alloc.vec.Vec ir.Code) : ∃ r, irhelp.seqs cs = ok r := by
  unfold irhelp.seqs
  have key : ∀ (k : Nat) (cs : alloc.vec.Vec ir.Code) (out : ir.Code) (i : Usize), i.val = k →
      i.val ≤ cs.val.length → ∃ r, irhelp.seqs_loop cs out i = ok r := by
    intro k
    induction k with
    | zero =>
      intro cs out i hk hi
      rw [irhelp.seqs_loop.eq_1]
      have : ¬ i > 0#usize := by intro h; have : (0 : Nat) < i.val := h; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ k ih =>
      intro cs out i hk hi
      rw [irhelp.seqs_loop.eq_1]
      have : i > 0#usize := by show (0 : Nat) < i.val; omega
      rw [ite_eq_left this]
      obtain ⟨i1, hi1, ei1⟩ := spec_ok_exists (Usize.sub_spec (x := i) (y := 1#usize) (by simp; omega))
      rw [hi1, Std.bind_ok]
      simp at ei1
      obtain ⟨x, cs1, hx⟩ := take_code_total cs i1 (by omega)
      obtain ⟨-, -, ecs⟩ := take_code_ok hx
      rw [hx, Std.bind_ok]
      simp only [Aeneas.Std.uncurry]
      exact ih cs1 _ i1 (by omega) (by rw [ecs]; simp; omega)
  exact key _ cs _ _ rfl (by simp)

theorem uid_chain_total (v : types.RequestVar) (gs : alloc.vec.Vec (types.Uid × ir.Code)) :
    ∃ r, irhelp.uid_chain v gs = ok r := by
  unfold irhelp.uid_chain
  have key : ∀ (k : Nat) (gs : alloc.vec.Vec (types.Uid × ir.Code)) (out : ir.Code) (i : Usize),
      i.val = k → i.val ≤ gs.val.length → ∃ r, irhelp.uid_chain_loop v gs out i = ok r := by
    intro k
    induction k with
    | zero =>
      intro gs out i hk hi
      rw [irhelp.uid_chain_loop.eq_1]
      have : ¬ i > 0#usize := by intro h; have : (0 : Nat) < i.val := h; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ k ih =>
      intro gs out i hk hi
      rw [irhelp.uid_chain_loop.eq_1]
      have : i > 0#usize := by show (0 : Nat) < i.val; omega
      rw [ite_eq_left this]
      obtain ⟨i1, hi1, ei1⟩ := spec_ok_exists (Usize.sub_spec (x := i) (y := 1#usize) (by simp; omega))
      rw [hi1, Std.bind_ok]
      simp at ei1
      obtain ⟨x, gs1, hx⟩ := take_code_in_total gs i1 (by omega)
      obtain ⟨_, -, egs⟩ := take_code_in_ok hx
      rw [hx, Std.bind_ok]
      simp only [Aeneas.Std.uncurry]
      obtain ⟨rv, hrv, -⟩ := spec_ok_exists (clone_var_spec v)
      rw [hrv, Std.bind_ok]
      have hl1 : i1.val < gs1.val.length := by rw [egs]; simp; omega
      rw [index_ok _ _ hl1, Std.bind_ok]
      generalize gs1.val[i1.val] = q
      obtain ⟨u, _⟩ := q
      simp only [Aeneas.Std.uncurry]
      obtain ⟨u1, hu1, -⟩ := spec_ok_exists (clone_uid_spec u)
      obtain ⟨w, hw, -⟩ := spec_ok_exists (singleton_uid_spec u1)
      rw [hu1, Std.bind_ok, hw, Std.bind_ok]
      exact ih gs1 _ i1 (by omega) (by omega)
  exact key _ gs _ _ rfl (by simp)

theorem type_chain_total (v : types.RequestVar) (cs : alloc.vec.Vec (types.Name × ir.Code)) :
    ∃ r, irhelp.type_chain v cs = ok r := by
  unfold irhelp.type_chain
  have key : ∀ (k : Nat) (cs : alloc.vec.Vec (types.Name × ir.Code)) (i : Usize) (out : ir.Code),
      i.val = k → i.val ≤ cs.val.length → ∃ r, irhelp.type_chain_loop v cs i out = ok r := by
    intro k
    induction k with
    | zero =>
      intro cs i out hk hi
      rw [irhelp.type_chain_loop.eq_1]
      have : ¬ i > 0#usize := by intro h; have : (0 : Nat) < i.val := h; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ k ih =>
      intro cs i out hk hi
      rw [irhelp.type_chain_loop.eq_1]
      have : i > 0#usize := by show (0 : Nat) < i.val; omega
      rw [ite_eq_left this]
      obtain ⟨i1, hi1, ei1⟩ := spec_ok_exists (Usize.sub_spec (x := i) (y := 1#usize) (by simp; omega))
      rw [hi1, Std.bind_ok]
      simp at ei1
      obtain ⟨x, cs1, hx⟩ := take_code_in_total cs i1 (by omega)
      obtain ⟨_, -, ecs⟩ := take_code_in_ok hx
      rw [hx, Std.bind_ok]
      simp only [Aeneas.Std.uncurry]
      obtain ⟨rv, hrv, -⟩ := spec_ok_exists (clone_var_spec v)
      rw [hrv, Std.bind_ok]
      have hl1 : i1.val < cs1.val.length := by rw [ecs]; simp; omega
      rw [index_ok _ _ hl1, Std.bind_ok]
      generalize cs1.val[i1.val] = q
      obtain ⟨n, _⟩ := q
      simp only [Aeneas.Std.uncurry]
      obtain ⟨n1, hn1, -⟩ := spec_ok_exists (clone_name_spec n)
      rw [hn1, Std.bind_ok]
      exact ih cs1 i1 _ (by omega) (by omega)
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · rename_i h0
    have h0' : 0 < cs.val.length := by
      have : (alloc.vec.Vec.len cs).val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      rw [len_val] at this; omega
    obtain ⟨i2, hi2, ei2⟩ := spec_ok_exists (Usize.sub_spec (x := alloc.vec.Vec.len cs) (y := 1#usize)
      (by simp; omega))
    rw [hi2, Std.bind_ok]
    simp at ei2
    obtain ⟨x, cs1, hx⟩ := take_code_in_total cs i2 (by omega)
    obtain ⟨_, -, ecs⟩ := take_code_in_ok hx
    rw [hx, Std.bind_ok]
    simp only [Aeneas.Std.uncurry]
    exact key _ cs1 i2 _ rfl (by rw [ecs]; simp; omega)

theorem dispatch_in_total (cs : alloc.vec.Vec (alloc.vec.Vec types.Uid × ir.Code)) :
    ∃ r, irhelp.dispatch_in cs = ok r := by
  unfold irhelp.dispatch_in
  have key : ∀ (k : Nat) (cs : alloc.vec.Vec (alloc.vec.Vec types.Uid × ir.Code)) (i : Usize)
      (out : ir.Code), i.val = k → i.val ≤ cs.val.length →
      ∃ r, irhelp.dispatch_in_loop cs i out = ok r := by
    intro k
    induction k with
    | zero =>
      intro cs i out hk hi
      rw [irhelp.dispatch_in_loop.eq_1]
      have : ¬ i > 0#usize := by intro h; have : (0 : Nat) < i.val := h; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ k ih =>
      intro cs i out hk hi
      rw [irhelp.dispatch_in_loop.eq_1]
      have : i > 0#usize := by show (0 : Nat) < i.val; omega
      rw [ite_eq_left this]
      obtain ⟨i1, hi1, ei1⟩ := spec_ok_exists (Usize.sub_spec (x := i) (y := 1#usize) (by simp; omega))
      rw [hi1, Std.bind_ok]
      simp at ei1
      obtain ⟨x, cs1, hx⟩ := take_code_in_total cs i1 (by omega)
      obtain ⟨_, -, ecs⟩ := take_code_in_ok hx
      rw [hx, Std.bind_ok]
      simp only [Aeneas.Std.uncurry]
      have hl1 : i1.val < cs1.val.length := by rw [ecs]; simp; omega
      rw [index_ok _ _ hl1, Std.bind_ok]
      generalize cs1.val[i1.val] = q
      obtain ⟨us, _⟩ := q
      simp only [Aeneas.Std.uncurry]
      obtain ⟨us1, hus1, -⟩ := spec_ok_exists (clone_uids_spec us)
      rw [hus1, Std.bind_ok]
      exact ih cs1 i1 _ (by omega) (by omega)
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · rename_i h0
    have h0' : 0 < cs.val.length := by
      have : (alloc.vec.Vec.len cs).val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      rw [len_val] at this; omega
    obtain ⟨i2, hi2, ei2⟩ := spec_ok_exists (Usize.sub_spec (x := alloc.vec.Vec.len cs) (y := 1#usize)
      (by simp; omega))
    rw [hi2, Std.bind_ok]
    simp at ei2
    obtain ⟨x, cs1, hx⟩ := take_code_in_total cs i2 (by omega)
    obtain ⟨_, -, ecs⟩ := take_code_in_ok hx
    rw [hx, Std.bind_ok]
    simp only [Aeneas.Std.uncurry]
    exact key _ cs1 i2 _ rfl (by rw [ecs]; simp; omega)

theorem mem_flatten_of {α : Type} {L : List (List α)} {x : List α} {a : α} (hx : x ∈ L)
    (ha : a ∈ x) : a ∈ L.flatten := List.mem_flatten.2 ⟨x, hx, ha⟩

section
variable {L : Type} (LI : tree.Lower L) (l : L) (P : Pass.Item → Prop) (hL : LowerOk LI l P)
include hL

theorem lower_items_complete' (cls : Option (alloc.vec.Vec types.Uid))
    {items : alloc.vec.Vec tree.Item} {items' : List Pass.Item}
    (hi : List.Forall₂ RItem items.val items') (hP : ∀ it ∈ items', P it) :
    ∃ r, tree.lower_items LI l cls items = ok (.Ok r) := by
  have hn := hi.length_eq
  have := vec_len_le items
  have key : ∀ (out : alloc.vec.Vec ir.Code) (i : Usize), out.val.length ≤ i.val →
      ∃ r, tree.lower_items_loop LI l cls items out i = ok (.Ok r) := by
    intro out i ho
    induction hm : items.val.length - i.val generalizing out i with
    | zero =>
      rw [tree.lower_items_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len items := by rw [usize_lt_len]; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ k ih =>
      rw [tree.lower_items_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len items := by rw [usize_lt_len]; omega
      rw [ite_eq_left hlt]
      have hlt' : i.val < items.val.length := by rw [usize_lt_len] at hlt; exact hlt
      rw [index_ok _ _ hlt', Std.bind_ok]
      have e := hi.get hlt' (by omega)
      simp only [List.get_eq_getElem] at e
      have hm' : items'[i.val]'(by omega) ∈ items' := List.getElem_mem _
      have hp := hP _ hm'
      obtain ⟨c, hc⟩ : ∃ c, tree.item_code LI l cls items.val[i.val] = ok (.Ok c) := by
        unfold tree.item_code
        cases cls with
        | none => exact hL.2 _ _ e hp
        | some us => exact hL.1 us _ _ e hp
      rw [hc, Std.bind_ok]
      dsimp only
      obtain ⟨o1, ho1, eo1⟩ := push_ok out c (by omega)
      obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by omega)
      rw [ho1, Std.bind_ok, hi3, Std.bind_ok]
      exact ih o1 i3 (by rw [eo1, ei3]; simp; omega) (by omega)
  exact key _ _ (by simp)

theorem lower_tree_complete_n : ∀ (n : Nat) (t : tree.Tree), trsz t < n →
    ∀ (cls : Option (alloc.vec.Vec types.Uid)) {t' : Pass.Tree Pass.Item}, RTree t t' →
      (∀ it' ∈ (leafItems t').flatten, P it') →
      ∃ c, tree.lower_tree LI l cls t = ok (.Ok c)
  | 0, _, h, _, _, _, _ => by omega
  | n + 1, t, hn, cls, t', ht, hP => by
    rw [tree.lower_tree.eq_def]
    cases t <;> cases t' <;> simp only [RTree] at ht <;> simp only [trsz] at hn <;> dsimp only
    · -- leaf
      rename_i envs items envs' items'
      obtain ⟨r, hr⟩ := lower_items_complete' LI l P hL cls ht.2
        (fun it hit => hP it (by simp [leafItems, hit]))
      rw [hr, Std.bind_ok]
      dsimp only
      obtain ⟨c, hc⟩ := seqs_total r
      rw [hc, Std.bind_ok]; exact ⟨_, rfl⟩
    · -- action
      rename_i cs cs'
      rw [RTClasses_iff] at ht
      have hn' := ht.length_eq
      have := vec_len_le cs
      have key : ∀ (out : alloc.vec.Vec (alloc.vec.Vec types.Uid × ir.Code)) (i : Usize),
          out.val.length ≤ i.val → ∃ r, tree.lower_classes_loop LI l cs out i = ok (.Ok r) := by
        intro out i ho
        induction hm : cs.val.length - i.val generalizing out i with
        | zero =>
          rw [tree.lower_classes_loop.eq_1]
          have : ¬ i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
          rw [ite_eq_right this]; exact ⟨_, rfl⟩
        | succ k ih =>
          rw [tree.lower_classes_loop.eq_1]
          have hlt : i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
          rw [ite_eq_left hlt]
          have hlt' : i.val < cs.val.length := by rw [usize_lt_len] at hlt; exact hlt
          rw [index_ok _ _ hlt', Std.bind_ok]
          have e := ht.get hlt' (by omega)
          have hsz := cvsz_get cs i.val hlt'
          simp only [List.get_eq_getElem] at e
          have hmem : cs'[i.val] ∈ cs' := List.getElem_mem _
          generalize cs.val[i.val] = q at e hsz ⊢
          obtain ⟨us, tt⟩ := q
          simp only [Aeneas.Std.uncurry]
          simp only [RTClass] at e hsz
          obtain ⟨c, hc⟩ := lower_tree_complete_n n tt (by omega) (some us) e.2 (fun it hit => by
            obtain ⟨x, hx, hix⟩ := List.mem_flatten.1 hit
            exact hP it (mem_flatten_of (by
              simp only [leafItems, leafItemsClasses_eq]
              exact List.mem_flatMap.2 ⟨_, hmem, hx⟩) hix))
          rw [hc, Std.bind_ok]
          dsimp only
          obtain ⟨u1, hu1, -⟩ := spec_ok_exists (clone_uids_spec us)
          obtain ⟨o1, ho1, eo1⟩ := push_ok out (u1, c) (by omega)
          obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
          rw [hu1, Std.bind_ok, ho1, Std.bind_ok, hi2, Std.bind_ok]
          exact ih o1 i2 (by rw [eo1, ei2]; simp; omega) (by omega)
      obtain ⟨x, hx⟩ := key (alloc.vec.Vec.new _) 0#usize (by simp)
      rw [tree.lower_classes.eq_1, hx, Std.bind_ok]
      dsimp only
      obtain ⟨c, hc⟩ := dispatch_in_total x
      rw [hc, Std.bind_ok]; exact ⟨_, rfl⟩
    · -- typeIs
      rename_i v cs v' cs'
      have ht2 := (RTCases_iff _ _).1 ht.2
      have hn' := ht2.length_eq
      have := vec_len_le cs
      have key : ∀ (out : alloc.vec.Vec (types.Name × ir.Code)) (i : Usize),
          out.val.length ≤ i.val → ∃ r, tree.lower_cases_loop LI l cls cs out i = ok (.Ok r) := by
        intro out i ho
        induction hm : cs.val.length - i.val generalizing out i with
        | zero =>
          rw [tree.lower_cases_loop.eq_1]
          have : ¬ i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
          rw [ite_eq_right this]; exact ⟨_, rfl⟩
        | succ k ih =>
          rw [tree.lower_cases_loop.eq_1]
          have hlt : i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
          rw [ite_eq_left hlt]
          have hlt' : i.val < cs.val.length := by rw [usize_lt_len] at hlt; exact hlt
          rw [index_ok _ _ hlt', Std.bind_ok]
          have e := ht2.get hlt' (by omega)
          have hsz := nvsz_get cs i.val hlt'
          simp only [List.get_eq_getElem] at e
          have hmem : cs'[i.val] ∈ cs' := List.getElem_mem _
          generalize cs.val[i.val] = q at e hsz ⊢
          obtain ⟨nm, tt⟩ := q
          simp only [Aeneas.Std.uncurry]
          simp only [RTCase] at e hsz
          obtain ⟨c, hc⟩ := lower_tree_complete_n n tt (by omega) cls e.2 (fun it hit => by
            obtain ⟨x, hx, hix⟩ := List.mem_flatten.1 hit
            exact hP it (mem_flatten_of (by
              simp only [leafItems, leafItemsCases_eq]
              exact List.mem_flatMap.2 ⟨_, hmem, hx⟩) hix))
          rw [hc, Std.bind_ok]
          dsimp only
          obtain ⟨n1, hn1, -⟩ := spec_ok_exists (clone_name_spec nm)
          obtain ⟨o1, ho1, eo1⟩ := push_ok out (n1, c) (by omega)
          obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
          rw [hn1, Std.bind_ok, ho1, Std.bind_ok, hi2, Std.bind_ok]
          exact ih o1 i2 (by rw [eo1, ei2]; simp; omega) (by omega)
      obtain ⟨x, hx⟩ := key (alloc.vec.Vec.new _) 0#usize (by simp)
      rw [tree.lower_cases.eq_1, hx, Std.bind_ok]
      dsimp only
      obtain ⟨c, hc⟩ := type_chain_total v x
      rw [hc, Std.bind_ok]; exact ⟨_, rfl⟩
    · -- uid
      rename_i v gs rest v' gs' rest'
      have ht2 := (RTGroups_iff _ _).1 ht.2.1
      have hn' := ht2.length_eq
      have := vec_len_le gs
      obtain ⟨r1, hr1⟩ := lower_tree_complete_n n rest (by omega) cls ht.2.2 (fun it hit => by
        obtain ⟨x, hx, hix⟩ := List.mem_flatten.1 hit
        exact hP it (mem_flatten_of (by simp only [leafItems]; exact List.mem_append_left _ hx) hix))
      rw [hr1, Std.bind_ok]
      dsimp only
      have key : ∀ (out : alloc.vec.Vec (types.Uid × ir.Code)) (i : Usize),
          out.val.length ≤ i.val → ∃ r, tree.lower_groups_loop LI l cls gs out i = ok (.Ok r) := by
        intro out i ho
        induction hm : gs.val.length - i.val generalizing out i with
        | zero =>
          rw [tree.lower_groups_loop.eq_1]
          have : ¬ i < alloc.vec.Vec.len gs := by rw [usize_lt_len]; omega
          rw [ite_eq_right this]; exact ⟨_, rfl⟩
        | succ k ih =>
          rw [tree.lower_groups_loop.eq_1]
          have hlt : i < alloc.vec.Vec.len gs := by rw [usize_lt_len]; omega
          rw [ite_eq_left hlt]
          have hlt' : i.val < gs.val.length := by rw [usize_lt_len] at hlt; exact hlt
          rw [index_ok _ _ hlt', Std.bind_ok]
          have e := ht2.get hlt' (by omega)
          have hsz := uvsz_get gs i.val hlt'
          simp only [List.get_eq_getElem] at e
          have hmem : gs'[i.val] ∈ gs' := List.getElem_mem _
          generalize gs.val[i.val] = q at e hsz ⊢
          obtain ⟨u, tt⟩ := q
          simp only [Aeneas.Std.uncurry]
          simp only [RTGroup] at e hsz
          obtain ⟨c, hc⟩ := lower_tree_complete_n n tt (by omega) cls e.2 (fun it hit => by
            obtain ⟨x, hx, hix⟩ := List.mem_flatten.1 hit
            exact hP it (mem_flatten_of (by
              simp only [leafItems, leafItemsGroups_eq]
              exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hmem, hx⟩)) hix))
          rw [hc, Std.bind_ok]
          dsimp only
          obtain ⟨u1, hu1, -⟩ := spec_ok_exists (clone_uid_spec u)
          obtain ⟨o1, ho1, eo1⟩ := push_ok out (u1, c) (by omega)
          obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
          rw [hu1, Std.bind_ok, ho1, Std.bind_ok, hi2, Std.bind_ok]
          exact ih o1 i2 (by rw [eo1, ei2]; simp; omega) (by omega)
      obtain ⟨x, hx⟩ := key (alloc.vec.Vec.new _) 0#usize (by simp)
      rw [tree.lower_groups.eq_1, hx, Std.bind_ok]
      dsimp only
      obtain ⟨c, hc⟩ := uid_chain_total v x
      rw [hc, Std.bind_ok]; exact ⟨_, rfl⟩
    · -- seq
      rename_i a b a' b'
      obtain ⟨ca, hca⟩ := lower_tree_complete_n n a (by omega) cls ht.1 (fun it hit => by
        obtain ⟨x, hx, hix⟩ := List.mem_flatten.1 hit
        exact hP it (mem_flatten_of (by simp only [leafItems]; exact List.mem_append_left _ hx) hix))
      obtain ⟨cb, hcb⟩ := lower_tree_complete_n n b (by omega) cls ht.2 (fun it hit => by
        obtain ⟨x, hx, hix⟩ := List.mem_flatten.1 hit
        exact hP it (mem_flatten_of (by simp only [leafItems]; exact List.mem_append_right _ hx) hix))
      rw [hca, Std.bind_ok]
      dsimp only
      rw [hcb, Std.bind_ok]; exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

end

/-- `LowerTreeComplete` holds for every measure: `lower_tree` has no `usize` limit of its own. -/
theorem lower_tree_complete_any (M : Pass.Tree Pass.Item → Nat) : LowerTreeComplete M := by
  intro L LI l P hL cls t t' ht hP _
  exact lower_tree_complete_n LI l P hL (trsz t + 1) t (by omega) cls ht hP

end CedarcProofs.Dec
