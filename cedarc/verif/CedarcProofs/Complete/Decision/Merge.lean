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
import CedarcProofs.Complete.Decision.Top
import CedarcProofs.Simplify

/-!
# Completeness of `merge_action`

`merge_action c` collects the classes of each chain of `uidIn .action` of `c` reached through
`seq` (`chain_of`, one push per class), merges the classes of equal code (`merge_eq`, which pushes
the UIDs of the merged classes onto the first), and rebuilds the chain. It succeeds when, for
each such chain, the number of its classes plus the number of their UIDs fits in a `usize`
(`mergeMeas`, `merge_action_complete`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass

namespace CedarcProofs.Dec
open CedarcProofs

/-- The number of the UIDs of the classes `bs`. -/
def chainUids (bs : List (List EntityUID × Code)) : Nat := (bs.map (·.1.length)).sum

/-- The measure of `mergeAction c`: for each chain reached through `seq`, the number of its
    classes plus the number of their UIDs. -/
def mergeMeas : Code → Nat
  | .seq a b => max (mergeMeas a) (mergeMeas b)
  | c@(.uidIn .action _ _ _) => (chainOf c).1.length + chainUids (chainOf c).1
  | _ => 0

/-- The number of the UIDs of the Rust classes `bs`. -/
def rUids (bs : List (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code)) : Nat :=
  (bs.map (·.1.val.length)).sum

theorem rUids_eq : ∀ {bs : List (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code)}
    {bs' : List (List EntityUID × Code)}, List.Forall₂ RClass bs bs' → rUids bs = chainUids bs'
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by
    simp only [rUids, chainUids, List.map_cons, List.sum_cons] at *
    rw [h.1.length_eq]; have := rUids_eq hs; simp only [rUids, chainUids] at this; omega

theorem rUids_drop_cons (bs : List (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code))
    (j : Nat) (hj : j < bs.length) :
    rUids (bs.drop j) = bs[j].1.val.length + rUids (bs.drop (j + 1)) := by
  unfold rUids
  rw [List.drop_eq_getElem_cons hj, List.map_cons, List.sum_cons]

theorem rUids_drop_set (bs : List (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code))
    (j : Nat) (d) : (bs.set j d).drop (j + 1) = bs.drop (j + 1) := by
  rw [List.drop_set_of_lt]; omega

/-! ### Copies, comparisons and the classes of a chain -/

theorem code_same_total : ∀ (a b : cedarc_kernel.ir.Code),
    ∃ r, cedarc_kernel.simplify.code_same a b = ok r := by
  intro a
  induction a with
  | UidIn v us t e iht ihe =>
    intro b; rw [cedarc_kernel.simplify.code_same.eq_def]
    cases b with
    | UidIn v2 us2 t2 e2 =>
      dsimp only
      obtain ⟨b1, hb1, -⟩ := spec_ok_exists (var_eq_spec v v2)
      obtain ⟨b2, hb2, -⟩ := spec_ok_exists (uids_eq_spec us us2)
      obtain ⟨b3, hb3⟩ := iht t2
      obtain ⟨b4, hb4⟩ := ihe e2
      simp only [hb1, hb2, hb3, hb4, Std.bind_ok]
      split_ifs <;> exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩
  | TypeIs v ty t e iht ihe =>
    intro b; rw [cedarc_kernel.simplify.code_same.eq_def]
    cases b with
    | TypeIs v2 ty2 t2 e2 =>
      dsimp only
      obtain ⟨b1, hb1, -⟩ := spec_ok_exists (var_eq_spec v v2)
      obtain ⟨b2, hb2, -⟩ := spec_ok_exists (name_eq_spec ty ty2)
      obtain ⟨b3, hb3⟩ := iht t2
      obtain ⟨b4, hb4⟩ := ihe e2
      simp only [hb1, hb2, hb3, hb4, Std.bind_ok]
      split_ifs <;> exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩
  | Seq x y ihx ihy | Cond x y ihx ihy | Handle x y ihx ihy =>
    intro b; rw [cedarc_kernel.simplify.code_same.eq_def]
    cases b with
    | Seq x2 y2 | Cond x2 y2 | Handle x2 y2 =>
      dsimp only
      first
        | (obtain ⟨b3, hb3⟩ := ihx x2
           obtain ⟨b4, hb4⟩ := ihy y2
           simp only [hb3, hb4, Std.bind_ok]
           split_ifs <;> exact ⟨_, rfl⟩)
        | exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩
  | ActionEq x =>
    intro b; rw [cedarc_kernel.simplify.code_same.eq_def]
    cases b with
    | ActionEq y =>
      obtain ⟨b1, hb1, -⟩ := spec_ok_exists (uid_eq_spec x y)
      exact ⟨b1, hb1⟩
    | _ => exact ⟨_, rfl⟩
  | _ => intro b; rw [cedarc_kernel.simplify.code_same.eq_def]; cases b <;> exact ⟨_, rfl⟩

theorem chain_into_complete (c : cedarc_kernel.ir.Code) :
    ∀ (c' : Code) out, RCode c c' → out.val.length + (chainOf c').1.length ≤ Usize.max →
      ∃ r, cedarc_kernel.simplify.chain_into c out = ok r := by
  induction c with
  | UidIn v us t e iht ihe =>
    intro c' out hc hb
    cases c' <;> simp only [RCode] at hc
    rename_i v' us' t' e'
    obtain ⟨hv, hus, ht, he⟩ := hc
    rw [cedarc_kernel.simplify.chain_into.eq_def]
    dsimp only
    unfold cedarc_kernel.simplify.is_action
    cases v <;> subst hv <;> simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    case Action =>
      simp only [absVar, chainOf, List.length_cons] at hb
      obtain ⟨o1, ho1, eo1⟩ := push_ok out (us, t) (by omega)
      rw [ho1, Std.bind_ok]
      exact ihe e' o1 he (by rw [eo1]; simp; omega)
    all_goals exact ⟨_, rfl⟩
  | _ =>
    intro c' out hc hb
    rw [cedarc_kernel.simplify.chain_into.eq_def]
    exact ⟨_, rfl⟩

/-! ### `drop_same`, `merge_step`, `merge_eq` -/

theorem take_class_total {bs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code)}
    {i : Usize} (hi : i.val < bs.val.length) :
    ∃ x bs1, cedarc_kernel.simplify.take_class bs i = ok (x, bs1) := by
  unfold cedarc_kernel.simplify.take_class
  obtain ⟨⟨p, back⟩, hm⟩ : ∃ q, alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code))
      bs i = ok q := by
    obtain ⟨q, hq, -⟩ := spec_ok_exists (alloc.vec.Vec.index_mut_usize_spec bs i hi)
    exact ⟨q, by rw [alloc.vec.Vec.index_mut_slice_index]; exact hq⟩
  rw [hm, Std.bind_ok]
  exact ⟨_, _, rfl⟩

theorem drop_same_loop_complete (f : cedarc_kernel.ir.Code) (n : Usize)
    (U : Nat) : ∀ (bs out : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code))
      (i : Usize), bs.val.length = n.val → out.val.length ≤ i.val →
      rUids out.val + rUids (bs.val.drop i.val) ≤ U →
      ∃ r, cedarc_kernel.simplify.drop_same_loop f n bs out i = ok r ∧ rUids r.val ≤ U := by
  intro bs out i hn ho hU
  have hnl := vec_len_le bs
  induction hm : n.val - i.val generalizing bs out i with
  | zero =>
    rw [cedarc_kernel.simplify.drop_same_loop.eq_1]
    have : ¬ i < n := by intro h; have : i.val < n.val := h; omega
    rw [ite_eq_right this]
    exact ⟨_, rfl, by have := Nat.zero_le (rUids (bs.val.drop i.val)); omega⟩
  | succ k ih =>
    rw [cedarc_kernel.simplify.drop_same_loop.eq_1]
    have hlt : i < n := by have : i.val < n.val := by omega
                           exact this
    rw [ite_eq_left hlt]
    have hlt' : i.val < bs.val.length := by have : i.val < n.val := hlt; omega
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rw [rUids_drop_cons _ _ hlt'] at hU
    generalize hx : bs.val[i.val] = x at hU ⊢
    obtain ⟨us, c⟩ := x
    simp only [Aeneas.Std.uncurry]
    obtain ⟨b, hb⟩ := code_same_total c f
    rw [hb, Std.bind_ok]
    split
    · simp only [Std.bind_ok, Aeneas.Std.uncurry]
      rw [hi1, Std.bind_ok]
      exact ih bs out i1 hn (by omega) (by rw [ei1]; simp only at hU; omega) (by omega) (by omega)
    · obtain ⟨p, bs1, hp⟩ := take_class_total hlt'
      obtain ⟨hi2, hpx, ebs⟩ := take_class_ok hp
      rw [hp, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out p (by omega)
      simp only [Aeneas.Std.uncurry]
      rw [ho1, Std.bind_ok]
      simp only [Std.bind_ok, Aeneas.Std.uncurry]
      rw [hi1, Std.bind_ok]
      refine ih bs1 o1 i1 (by rw [ebs]; simpa using hn) (by rw [eo1, ei1]; simp; omega) ?_
        (by rw [ebs]; simp) (by omega)
      rw [eo1, ebs, ei1, rUids_drop_set, hpx, hx]
      simp only [rUids, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.map_nil, List.sum_nil] at hU ⊢
      omega

theorem merge_step_loop0_loop0_complete (vs : alloc.vec.Vec cedarc_kernel.types.Uid) :
    ∀ (us : alloc.vec.Vec cedarc_kernel.types.Uid) (k : Usize),
      us.val.length + (vs.val.length - k.val) ≤ Usize.max →
      ∃ r, cedarc_kernel.simplify.merge_step_loop0_loop0 us vs k = ok r ∧
        r.val.length = us.val.length + (vs.val.length - k.val) := by
  have := vec_len_le vs
  intro us k hb
  induction hm : vs.val.length - k.val generalizing us k with
  | zero =>
    rw [cedarc_kernel.simplify.merge_step_loop0_loop0.eq_1]
    have : ¬ k < alloc.vec.Vec.len vs := by rw [usize_lt_len]; omega
    rw [ite_eq_right this]; exact ⟨_, rfl, by omega⟩
  | succ j ih =>
    rw [cedarc_kernel.simplify.merge_step_loop0_loop0.eq_1]
    have hlt : k < alloc.vec.Vec.len vs := by rw [usize_lt_len]; omega
    rw [ite_eq_left hlt]
    have hlt' : k.val < vs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨u1, hu1, -⟩ := spec_ok_exists (clone_uid_spec vs.val[k.val])
    obtain ⟨o1, ho1, eo1⟩ := push_ok us u1 (by omega)
    obtain ⟨k1, hk1, ek1⟩ := add1_ok k (by omega)
    rw [hu1, Std.bind_ok, ho1, Std.bind_ok, hk1, Std.bind_ok]
    obtain ⟨r, hr, er⟩ := ih o1 k1 (by rw [eo1, ek1]; simp; omega) (by omega)
    exact ⟨r, hr, by rw [er, eo1]; simp; omega⟩

theorem merge_step_loop0_complete (n : Usize) (c0 : cedarc_kernel.ir.Code) (U : Nat)
    (hU : U ≤ Usize.max) :
    ∀ (bs nots : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code))
      (us : alloc.vec.Vec cedarc_kernel.types.Uid) (j : Usize), 1 ≤ j.val →
      bs.val.length = n.val → nots.val.length < j.val →
      us.val.length + rUids nots.val + rUids (bs.val.drop j.val) ≤ U →
      ∃ r, cedarc_kernel.simplify.merge_step_loop0 n bs us c0 nots j = ok r ∧
        r.1.val.length + rUids r.2.val ≤ U ∧ r.2.val.length < max n.val j.val := by
  intro bs nots us j hj1 hn ho hb
  have hnl := vec_len_le bs
  induction hm : n.val - j.val generalizing bs nots us j with
  | zero =>
    rw [cedarc_kernel.simplify.merge_step_loop0.eq_1]
    have : ¬ j < n := by intro h; have : j.val < n.val := h; omega
    rw [ite_eq_right this]
    exact ⟨_, rfl, by have := Nat.zero_le (rUids (bs.val.drop j.val)); simp only; omega,
      by simp only; omega⟩
  | succ k ih =>
    rw [cedarc_kernel.simplify.merge_step_loop0.eq_1]
    have hlt : j < n := by have : j.val < n.val := by omega
                           exact this
    rw [ite_eq_left hlt]
    have hlt' : j.val < bs.val.length := by have : j.val < n.val := hlt; omega
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨j1, hj1', ej1⟩ := add1_ok j (by omega)
    rw [rUids_drop_cons _ _ hlt'] at hb
    generalize hx : bs.val[j.val] = x at hb ⊢
    obtain ⟨v, c⟩ := x
    simp only [Aeneas.Std.uncurry]
    obtain ⟨b, hbb⟩ := code_same_total c0 c
    rw [hbb, Std.bind_ok]
    simp only at hb
    split
    · obtain ⟨us1, hus1, eus1⟩ := merge_step_loop0_loop0_complete v us 0#usize (by simp; omega)
      rw [hus1, Std.bind_ok, hj1', Std.bind_ok]
      obtain ⟨r, hr, er1, er2⟩ := ih bs nots us1 j1 (by omega) hn (by omega)
        (by rw [eus1, ej1]; simp; omega) hnl (by omega)
      exact ⟨r, hr, er1, by omega⟩
    · obtain ⟨p, bs1, hp⟩ := take_class_total hlt'
      obtain ⟨hi2, hpx, ebs⟩ := take_class_ok hp
      rw [hp, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok nots p (by omega)
      simp only [Aeneas.Std.uncurry]
      rw [ho1, Std.bind_ok, hj1', Std.bind_ok]
      obtain ⟨r, hr, er1, er2⟩ := ih bs1 o1 us j1 (by omega) (by rw [ebs]; simpa using hn)
        (by rw [eo1, ej1]; simp; omega) (by
          rw [eo1, ebs, ej1, rUids_drop_set, hpx, hx]
          simp only [rUids, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
            List.map_nil, List.sum_nil] at hb ⊢
          omega) (by rw [ebs]; simp) (by omega)
      exact ⟨r, hr, er1, by omega⟩

theorem merge_step_complete
    (bs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code))
    (h0 : 0 < bs.val.length) (hb : rUids bs.val ≤ Usize.max) :
    ∃ p r, cedarc_kernel.simplify.merge_step bs = ok (p, r) ∧
      rUids r.val ≤ rUids bs.val ∧ r.val.length < bs.val.length := by
  unfold cedarc_kernel.simplify.merge_step
  obtain ⟨x, bs1, hx⟩ := take_class_total (bs := bs) (i := 0#usize) (by simpa using h0)
  obtain ⟨hi, hx0, ebs⟩ := take_class_ok hx
  rw [hx, Std.bind_ok]
  obtain ⟨us, c0⟩ := x
  simp only [Aeneas.Std.uncurry]
  have hsum : rUids bs.val = bs.val[0].1.val.length + rUids (bs.val.drop 1) := by
    have := rUids_drop_cons bs.val 0 h0; simpa using this
  obtain ⟨r, hr, er1, er2⟩ := merge_step_loop0_complete (alloc.vec.Vec.len bs) c0 (rUids bs.val) hb
    bs1 (alloc.vec.Vec.new _) us 1#usize (by simp) (by rw [ebs]; simp) (by simp) (by
      rw [ebs]
      have e1 : ((bs.val.set 0 (alloc.vec.Vec.new cedarc_kernel.types.Uid, cedarc_kernel.ir.Code.Skip)).drop 1)
          = bs.val.drop 1 := rUids_drop_set bs.val 0 _
      simp only [show (1#usize : Usize).val = 1 from rfl]
      have : us = bs.val[0].1 := by
        have := congrArg Prod.fst hx0; simpa using this
      have h0' : (0#usize : Usize).val = 0 := rfl
      rw [h0', e1, this, hsum]; simp [rUids])
  rw [hr, Std.bind_ok]
  obtain ⟨us1, nots⟩ := r
  refine ⟨_, _, rfl, by simp only at er1; omega, ?_⟩
  have e3 : (alloc.vec.Vec.len bs).val = bs.val.length := by simp
  simp only [e3, show (1#usize : Usize).val = 1 from rfl] at er2
  omega

theorem merge_eq_loop_complete :
    ∀ (rest out : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code)),
      rUids rest.val ≤ Usize.max → out.val.length + rest.val.length ≤ Usize.max →
      ∃ r, cedarc_kernel.simplify.merge_eq_loop out rest = ok r := by
  intro rest
  induction hm : rest.val.length using Nat.strong_induction_on generalizing rest with
  | _ n ih =>
    intro out hb ho
    rw [cedarc_kernel.simplify.merge_eq_loop.eq_1]
    split
    · rename_i h0
      have h0' : 0 < rest.val.length := by
        have : (0 : Nat) < (alloc.vec.Vec.len rest).val := h0; simpa using this
      obtain ⟨p, r, hpr, er1, er2⟩ := merge_step_complete rest h0' hb
      rw [hpr, Std.bind_ok]
      simp only [Aeneas.Std.uncurry]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out p (by omega)
      rw [ho1, Std.bind_ok]
      exact ih r.val.length (by omega) r rfl o1 (by omega) (by rw [eo1]; simp; omega)
    · exact ⟨_, rfl⟩

/-! ### Disjointness and rebuilding -/

theorem disjoint_loop_spec (us us2 : alloc.vec.Vec cedarc_kernel.types.Uid) (i : Usize) :
    cedarc_kernel.simplify.disjoint_loop us us2 i ⦃ _ => True ⦄ := by
  loop_tot us i cedarc_kernel.simplify.disjoint_loop.eq_1

attribute [step] disjoint_loop_spec

theorem disjoint_from_loop_complete
    (bs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code))
    (i : Usize) (hi : i.val < bs.val.length) (j : Usize) :
    ∃ r, cedarc_kernel.simplify.disjoint_from_loop bs i j = ok r := by
  have := vec_len_le bs
  induction hm : bs.val.length - j.val generalizing j with
  | zero =>
    rw [cedarc_kernel.simplify.disjoint_from_loop.eq_1]
    have : ¬ j < alloc.vec.Vec.len bs := by rw [usize_lt_len]; omega
    rw [ite_eq_right this]; exact ⟨_, rfl⟩
  | succ k ih =>
    rw [cedarc_kernel.simplify.disjoint_from_loop.eq_1]
    have hlt : j < alloc.vec.Vec.len bs := by rw [usize_lt_len]; omega
    rw [ite_eq_left hlt]
    have hlt' : j.val < bs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    rw [index_ok _ _ hi, Std.bind_ok]
    generalize bs.val[i.val] = x
    obtain ⟨v, _⟩ := x
    simp only [Aeneas.Std.uncurry]
    rw [index_ok _ _ hlt', Std.bind_ok]
    generalize bs.val[j.val] = y
    obtain ⟨v1, _⟩ := y
    simp only [Aeneas.Std.uncurry]
    obtain ⟨b, hb, -⟩ := spec_ok_exists (disjoint_loop_spec v v1 0#usize)
    simp only [cedarc_kernel.simplify.disjoint]
    rw [hb, Std.bind_ok]
    obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
    split
    · rw [hj1, Std.bind_ok]; exact ih j1 (by omega)
    · exact ⟨_, rfl⟩

theorem pairwise_disj_total
    (bs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code)) :
    ∃ r, cedarc_kernel.simplify.pairwise_disj bs = ok r := by
  have := vec_len_le bs
  have key : ∀ i : Usize, ∃ r, cedarc_kernel.simplify.pairwise_disj_loop bs i = ok r := by
    intro i
    induction hm : bs.val.length - i.val generalizing i with
    | zero =>
      rw [cedarc_kernel.simplify.pairwise_disj_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len bs := by rw [usize_lt_len]; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ k ih =>
      rw [cedarc_kernel.simplify.pairwise_disj_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len bs := by rw [usize_lt_len]; omega
      rw [ite_eq_left hlt]
      have hlt' : i.val < bs.val.length := by rw [usize_lt_len] at hlt; exact hlt
      unfold cedarc_kernel.simplify.disjoint_from
      obtain ⟨j, hj, ej⟩ := add1_ok i (by omega)
      obtain ⟨b, hb⟩ := disjoint_from_loop_complete bs i hlt' j
      rw [hj, Std.bind_ok, hb, Std.bind_ok]
      split
      · rw [Std.bind_ok]; exact ih j (by omega)
      · exact ⟨_, rfl⟩
  exact key 0#usize

theorem chain_build_total
    (bs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code))
    (f : cedarc_kernel.ir.Code) : ∃ r, cedarc_kernel.simplify.chain_build bs f = ok r := by
  unfold cedarc_kernel.simplify.chain_build
  have key : ∀ (k : Nat) (bs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code))
      (out : cedarc_kernel.ir.Code) (i : Usize), i.val = k → i.val ≤ bs.val.length →
      ∃ r, cedarc_kernel.simplify.chain_build_loop bs out i = ok r := by
    intro k
    induction k with
    | zero =>
      intro bs out i hk hi
      rw [cedarc_kernel.simplify.chain_build_loop.eq_1]
      have : ¬ i > 0#usize := by intro h; have : (0 : Nat) < i.val := h; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ k ih =>
      intro bs out i hk hi
      rw [cedarc_kernel.simplify.chain_build_loop.eq_1]
      have : i > 0#usize := by show (0 : Nat) < i.val; omega
      rw [ite_eq_left this]
      obtain ⟨i1, hi1, ei1⟩ := spec_ok_exists (Usize.sub_spec (x := i) (y := 1#usize) (by simp; omega))
      rw [hi1, Std.bind_ok]
      simp at ei1
      obtain ⟨x, bs1, hx⟩ := take_class_total (bs := bs) (i := i1) (by omega)
      obtain ⟨-, -, ebs⟩ := take_class_ok hx
      rw [hx, Std.bind_ok]
      obtain ⟨⟨v, c⟩, _⟩ := (⟨x, rfl⟩ : ∃ y, y = x)
      simp only [Aeneas.Std.uncurry]
      exact ih bs1 _ i1 (by omega) (by rw [ebs]; simp; omega)
  exact key _ bs f _ rfl (by simp)

/-! ### `merge_chain` and `merge_action` -/

theorem merge_chain_complete {c : cedarc_kernel.ir.Code} {c' : Code} (hc : RCode c c')
    (hb : (chainOf c').1.length + chainUids (chainOf c').1 ≤ Usize.max) :
    ∃ r, cedarc_kernel.simplify.merge_chain c = ok r := by
  unfold cedarc_kernel.simplify.merge_chain
  obtain ⟨⟨bs, f⟩, hbf⟩ := chain_into_complete c c' (alloc.vec.Vec.new _) hc (by simp; omega)
  have ebf := chain_of_rel hc (r := (bs, f)) hbf
  have hU := rUids_eq ebf.1
  simp only [cedarc_kernel.simplify.chain_of]
  rw [hbf, Std.bind_ok]
  simp only [Aeneas.Std.uncurry]
  obtain ⟨b, hb1⟩ := pairwise_disj_total bs
  rw [hb1, Std.bind_ok]
  split
  · obtain ⟨v, hv, ev⟩ := drop_same_loop_complete f (alloc.vec.Vec.len bs) (rUids bs.val) bs
      (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by simp [rUids])
    simp only [cedarc_kernel.simplify.drop_same]
    rw [hv, Std.bind_ok]
    obtain ⟨v1, hv1⟩ := merge_eq_loop_complete v (alloc.vec.Vec.new _) (by simp only at hU; omega)
      (by simp)
    simp only [cedarc_kernel.simplify.merge_eq]
    rw [hv1, Std.bind_ok]
    exact chain_build_total v1 f
  · exact chain_build_total bs f

/-- `merge_action c` succeeds when `mergeMeas` of the Lean code fits in a `usize`. -/
theorem merge_action_complete : ∀ (c : cedarc_kernel.ir.Code) {c' : Code}, RCode c c' →
    mergeMeas c' ≤ Usize.max → ∃ r, cedarc_kernel.simplify.merge_action c = ok r := by
  intro c
  induction c with
  | Seq a b iha ihb =>
    intro c' hc hb
    cases c' <;> simp only [RCode] at hc
    rename_i a' b'
    simp only [mergeMeas, Nat.max_le] at hb
    rw [cedarc_kernel.simplify.merge_action.eq_def]
    obtain ⟨x, hx⟩ := iha hc.1 hb.1
    obtain ⟨y, hy⟩ := ihb hc.2 hb.2
    exact ⟨_, by simp only [hx, hy, Std.bind_ok]; rfl⟩
  | UidIn v us t e iht ihe =>
    intro c' hc hb
    have hc0 := hc
    cases c' <;> simp only [RCode] at hc
    rename_i v' us' t' e'
    obtain ⟨hv, -, -, -⟩ := hc
    rw [cedarc_kernel.simplify.merge_action.eq_def]
    dsimp only
    unfold cedarc_kernel.simplify.is_action
    cases v <;> subst hv <;> simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    case Action => exact merge_chain_complete hc0 (by simpa [mergeMeas, absVar] using hb)
    all_goals exact ⟨_, rfl⟩
  | _ =>
    intro c' hc hb
    rw [cedarc_kernel.simplify.merge_action.eq_def]
    exact ⟨_, rfl⟩

end CedarcProofs.Dec
