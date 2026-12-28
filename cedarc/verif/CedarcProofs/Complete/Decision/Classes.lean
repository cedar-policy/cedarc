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
import CedarcProofs.Complete.Decision.Split

/-!
# Completeness of the classes of actions and of the shared items

`class_list` succeeds when the profile of every item of every action fits in a `Vec`
(`class_list_complete`); it takes the totality of `irhelp.group_by_key` and `irhelp.largest_last`
at the instances of the decision path as hypotheses (`ClassHelpers`; both functions belong to
the full part). `shared_in leaves all` succeeds when the profile of every item of `all` and of
the leaves fits (`shared_in_complete`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.DecisionPath

namespace CedarcProofs.Dec
open CedarcProofs

/-- The profile of the typing of the item fits in a `Vec`. -/
def ProfFits (it : Item) : Prop := (profile it.2.2).length ≤ Usize.max

/-- `irhelp.group_by_key` and `irhelp.largest_last` return on every argument, at the instances
    `classList` uses. -/
def ClassHelpers : Prop :=
  (∀ keys pa, ∃ r, cedarc_kernel.irhelp.group_by_key
    cedarc_kernel.decision_path.ActionKeyClass.Insts.Cedarc_kernelIrhelpClassVecTupleUsizeBoolVecTupleBoolBoolBoolPairUidVecItem
    () keys pa = ok r) ∧
  (∀ gs, ∃ r, cedarc_kernel.irhelp.largest_last
    cedarc_kernel.decision_path.ActionClassSize.Insts.Cedarc_kernelIrhelpSizeOfPairVecTupleUsizeBoolVecTupleBoolBoolBoolVecPairUidVecItem
    () gs = ok r)

@[step] theorem ann_safe_spec (a : cedarc_kernel.types.Ann) :
    cedarc_kernel.structure.ann_safe a ⦃ _ => True ⦄ := by
  unfold cedarc_kernel.structure.ann_safe; tot2

theorem safe_anns_loop_spec (xs : alloc.vec.Vec cedarc_kernel.types.Ann) (i : Usize) :
    cedarc_kernel.structure.safe_anns_loop xs i ⦃ _ => True ⦄ := by
  loop_tot xs i cedarc_kernel.structure.safe_anns_loop.eq_1

@[step] theorem safe_anns_spec (m : cedarc_kernel.types.MTypedExpr) :
    cedarc_kernel.structure.safe_anns m ⦃ _ => True ⦄ := by
  unfold cedarc_kernel.structure.safe_anns
  step*
  exact safe_anns_loop_spec _ _

@[step] theorem safe_item_spec (it : cedarc_kernel.tree.Item) :
    cedarc_kernel.structure.safe_item it ⦃ _ => True ⦄ := by
  unfold cedarc_kernel.structure.safe_item; tot2

theorem code_key_complete {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it')
    (hp : ProfFits it') : ∃ p, cedarc_kernel.decision_path.code_key it = ok p := by
  unfold cedarc_kernel.decision_path.code_key
  obtain ⟨b, hb, -⟩ := spec_ok_exists (safe_item_spec it)
  obtain ⟨v, hv, -⟩ := profile_complete hi.2.2 hp
  simp only [deref_bind, hb, hv, Std.bind_ok]
  exact ⟨_, rfl⟩

theorem class_key_complete {its : alloc.vec.Vec cedarc_kernel.tree.Item} {its' : List Item}
    (hl : List.Forall₂ RItem its.val its') (hp : ∀ it ∈ its', ProfFits it) :
    ∃ r, cedarc_kernel.decision_path.class_key its = ok r := by
  have hn := hl.length_eq
  have := vec_len_le its
  have key : ∀ (out : alloc.vec.Vec (Usize × Bool × alloc.vec.Vec (Bool × Bool × Bool))) (i : Usize),
      out.val.length ≤ i.val → ∃ r, cedarc_kernel.decision_path.class_key_loop its out i = ok r := by
    intro out i ho
    induction hm : its.val.length - i.val generalizing out i with
    | zero =>
      rw [cedarc_kernel.decision_path.class_key_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len its := by rw [usize_lt_len]; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ k ih =>
      rw [cedarc_kernel.decision_path.class_key_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len its := by rw [usize_lt_len]; omega
      rw [ite_eq_left hlt]
      have hlt' : i.val < its.val.length := by rw [usize_lt_len] at hlt; exact hlt
      rw [index_ok _ _ hlt', Std.bind_ok]
      have e := hl.get hlt' (by omega)
      simp only [List.get_eq_getElem] at e
      obtain ⟨b, hb, -⟩ := spec_ok_exists (safe_item_spec its.val[i.val])
      obtain ⟨v, hv, -⟩ := profile_complete e.2.2 (hp _ (List.getElem_mem _))
      obtain ⟨o1, ho1, eo1⟩ := push_ok out (its.val[i.val].pos, b, v) (by omega)
      obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by omega)
      simp only [deref_bind, hb, hv, ho1, hi3, Std.bind_ok]
      exact ih o1 i3 (by rw [eo1, ei3]; simp; omega) (by omega)
  exact key _ _ (by simp)

theorem class_keys_complete
    {ps : alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item)}
    {ps' : List (EntityUID × List Item)} (hp : RAClass ps ps')
    (hb : ∀ p ∈ ps', ∀ it ∈ p.2, ProfFits it) :
    ∃ r, cedarc_kernel.decision_path.class_keys ps = ok r := by
  have hp' : List.Forall₂ RAI ps.val ps' := hp
  have hn := hp'.length_eq
  have := vec_len_le ps
  have key : ∀ (out : alloc.vec.Vec (alloc.vec.Vec (Usize × Bool × alloc.vec.Vec (Bool × Bool × Bool))))
      (i : Usize), out.val.length ≤ i.val →
      ∃ r, cedarc_kernel.decision_path.class_keys_loop ps out i = ok r := by
    intro out i ho
    induction hm : ps.val.length - i.val generalizing out i with
    | zero =>
      rw [cedarc_kernel.decision_path.class_keys_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ k ih =>
      rw [cedarc_kernel.decision_path.class_keys_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; omega
      rw [ite_eq_left hlt]
      have hlt' : i.val < ps.val.length := by rw [usize_lt_len] at hlt; exact hlt
      rw [index_ok _ _ hlt', Std.bind_ok]
      have e := hp'.get hlt' (by omega)
      simp only [List.get_eq_getElem] at e
      have hmem : ps'[i.val] ∈ ps' := List.getElem_mem _
      generalize ps.val[i.val] = q at e ⊢
      obtain ⟨u, v⟩ := q
      simp only [Aeneas.Std.uncurry]
      obtain ⟨k1, hk1⟩ := class_key_complete e.2 (hb _ hmem)
      obtain ⟨o1, ho1, eo1⟩ := push_ok out k1 (by omega)
      obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by omega)
      rw [hk1, Std.bind_ok, ho1, Std.bind_ok, hi3, Std.bind_ok]
      exact ih o1 i3 (by rw [eo1, ei3]; simp; omega) (by omega)
  exact key _ _ (by simp)

/-- The measure of the profiles of the items of each action of `envs`. -/
def classListMeas (envs : List TypeEnv) (all : List Item) : Nat :=
  lmax ((perAction envs all).map fun p => lmax (p.2.map fun it => (profile it.2.2).length))

theorem class_list_complete (hC : ClassHelpers) {envs : alloc.vec.Vec cedarc_kernel.types.Env}
    {envs' : List TypeEnv} (he : List.Forall₂ REnv envs.val envs')
    {all : alloc.vec.Vec cedarc_kernel.tree.Item} {all' : List Item}
    (hl : List.Forall₂ RItem all.val all') (hb : classListMeas envs' all' ≤ Usize.max) :
    ∃ r, cedarc_kernel.decision_path.class_list envs all = ok r := by
  unfold cedarc_kernel.decision_path.class_list
  obtain ⟨pa, hpa, -⟩ := spec_ok_exists (per_action_spec envs all)
  have epa := per_action_rel he hl hpa
  obtain ⟨keys, hkeys⟩ := class_keys_complete epa (fun p hp it hit => by
    have h1 := lmax_le hb (List.mem_map_of_mem
      (f := fun p : EntityUID × List Item => lmax (p.2.map fun it => (profile it.2.2).length)) hp)
    exact lmax_le h1 (List.mem_map_of_mem (f := fun it : Item => (profile it.2.2).length) hit))
  obtain ⟨gs, hgs⟩ := hC.1 keys pa
  obtain ⟨ll, hll⟩ := hC.2 gs
  obtain ⟨r, hr, -⟩ := spec_ok_exists (class_groups_spec ll)
  exact ⟨r, by rw [hpa, Std.bind_ok, hkeys, Std.bind_ok, hgs, Std.bind_ok, hll, Std.bind_ok, hr]⟩

/-! ### The shared items -/

theorem leaf_has_loop_complete {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') (hp : ∀ it ∈ l', ProfFits it) (n : Usize)
    (k : Bool × alloc.vec.Vec (Bool × Bool × Bool)) :
    ∀ i : Usize, ∃ b, cedarc_kernel.decision_path.leaf_has_loop l n k i = ok b := by
  have hn := hl.length_eq
  have := vec_len_le l
  intro i
  induction hm : l.val.length - i.val generalizing i with
  | zero =>
    rw [cedarc_kernel.decision_path.leaf_has_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len l := by rw [usize_lt_len]; omega
    rw [ite_eq_right this]; exact ⟨_, rfl⟩
  | succ j ih =>
    rw [cedarc_kernel.decision_path.leaf_has_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len l := by rw [usize_lt_len]; omega
    rw [ite_eq_left hlt]
    have hlt' : i.val < l.val.length := by rw [usize_lt_len] at hlt; exact hlt
    rw [index_ok _ _ hlt', Std.bind_ok]
    have e := hl.get hlt' (by omega)
    simp only [List.get_eq_getElem] at e
    obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by omega)
    obtain ⟨r, hr⟩ := ih i3 (by omega)
    split
    · obtain ⟨p, hp1⟩ := code_key_complete e (hp _ (List.getElem_mem _))
      obtain ⟨b, hb, -⟩ := spec_ok_exists (code_key_eq_spec p k)
      rw [hp1, Std.bind_ok, hb, Std.bind_ok]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨r, by rw [hi3, Std.bind_ok, hr]⟩
    · exact ⟨r, by rw [hi3, Std.bind_ok, hr]⟩

theorem in_every_leaf_complete {leaves : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.tree.Item)}
    {leaves' : List (List Item)} (hL : RLeaves leaves leaves')
    (hp : ∀ l ∈ leaves', ∀ it ∈ l, ProfFits it) {a : cedarc_kernel.tree.Item} {a' : Item}
    (ha : RItem a a') (hpa : ProfFits a') :
    ∃ b, cedarc_kernel.decision_path.in_every_leaf leaves a = ok b := by
  have hL' : List.Forall₂ (fun x y => List.Forall₂ RItem x.val y) leaves.val leaves' := hL
  have hn := hL'.length_eq
  have := vec_len_le leaves
  unfold cedarc_kernel.decision_path.in_every_leaf
  obtain ⟨k, hk⟩ := code_key_complete ha hpa
  rw [hk, Std.bind_ok]
  have key : ∀ i : Usize, ∃ b, cedarc_kernel.decision_path.in_every_leaf_loop leaves a k i = ok b := by
    intro i
    induction hm : leaves.val.length - i.val generalizing i with
    | zero =>
      rw [cedarc_kernel.decision_path.in_every_leaf_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len leaves := by rw [usize_lt_len]; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ j ih =>
      rw [cedarc_kernel.decision_path.in_every_leaf_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len leaves := by rw [usize_lt_len]; omega
      rw [ite_eq_left hlt]
      have hlt' : i.val < leaves.val.length := by rw [usize_lt_len] at hlt; exact hlt
      rw [index_ok _ _ hlt', Std.bind_ok]
      have e := hL'.get hlt' (by omega)
      simp only [List.get_eq_getElem] at e
      obtain ⟨b, hb⟩ := leaf_has_loop_complete e (hp _ (List.getElem_mem _)) a.pos k 0#usize
      simp only [cedarc_kernel.decision_path.leaf_has]
      rw [hb, Std.bind_ok]
      obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by omega)
      split
      · rw [hi3, Std.bind_ok]; exact ih i3 (by omega)
      · exact ⟨_, rfl⟩
  exact key 0#usize

theorem no_ann_ff_loop_spec (xs : alloc.vec.Vec cedarc_kernel.types.Ann) (i : Usize) :
    cedarc_kernel.decision_path.no_ann_ff_loop xs i ⦃ _ => True ⦄ := by
  loop_tot xs i cedarc_kernel.decision_path.no_ann_ff_loop.eq_1

attribute [step] no_ann_ff_loop_spec

theorem permits_before_loop_spec (l : alloc.vec.Vec cedarc_kernel.tree.Item) (n i : Usize) :
    cedarc_kernel.decision_path.permits_before_loop l n i ⦃ _ => True ⦄ := by
  loop_tot l i cedarc_kernel.decision_path.permits_before_loop.eq_1

attribute [step] permits_before_loop_spec

theorem permits_before_all_loop_spec (ls : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.tree.Item))
    (n i : Usize) : cedarc_kernel.decision_path.permits_before_all_loop ls n i ⦃ _ => True ⦄ := by
  loop_tot ls i cedarc_kernel.decision_path.permits_before_all_loop.eq_1

attribute [step] permits_before_all_loop_spec

@[step] theorem hoistable_spec (it : cedarc_kernel.tree.Item) :
    cedarc_kernel.decision_path.hoistable it ⦃ _ => True ⦄ := by
  unfold cedarc_kernel.decision_path.hoistable; tot2

@[step] theorem hoistable_last_spec (ls : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.tree.Item))
    (it : cedarc_kernel.tree.Item) : cedarc_kernel.decision_path.hoistable_last ls it ⦃ _ => True ⦄ := by
  unfold cedarc_kernel.decision_path.hoistable_last; tot2

theorem shared_in_complete {leaves : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.tree.Item)}
    {leaves' : List (List Item)} (hL : RLeaves leaves leaves')
    (hp : ∀ l ∈ leaves', ∀ it ∈ l, ProfFits it) {all : alloc.vec.Vec cedarc_kernel.tree.Item}
    {all' : List Item} (hl : List.Forall₂ RItem all.val all') (hpa : ∀ it ∈ all', ProfFits it) :
    ∃ r, cedarc_kernel.decision_path.shared_in leaves all = ok r := by
  have hn := hl.length_eq
  have := vec_len_le all
  have key : ∀ (out : alloc.vec.Vec Usize) (i : Usize), out.val.length ≤ i.val →
      ∃ r, cedarc_kernel.decision_path.shared_in_loop leaves all out i = ok r := by
    intro out i ho
    induction hm : all.val.length - i.val generalizing out i with
    | zero =>
      rw [cedarc_kernel.decision_path.shared_in_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len all := by rw [usize_lt_len]; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ j ih =>
      rw [cedarc_kernel.decision_path.shared_in_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len all := by rw [usize_lt_len]; omega
      rw [ite_eq_left hlt]
      have hlt' : i.val < all.val.length := by rw [usize_lt_len] at hlt; exact hlt
      rw [index_ok _ _ hlt', Std.bind_ok]
      have e := hl.get hlt' (by omega)
      simp only [List.get_eq_getElem] at e
      obtain ⟨b, hb, -⟩ := spec_ok_exists (hoistable_spec all.val[i.val])
      obtain ⟨b1, hb1⟩ := in_every_leaf_complete hL hp e (hpa _ (List.getElem_mem _))
      obtain ⟨b2, hb2, -⟩ := spec_ok_exists (hoistable_last_spec leaves all.val[i.val])
      obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by omega)
      obtain ⟨o1, ho1, eo1⟩ := push_ok out all.val[i.val].pos (by omega)
      rw [hb, Std.bind_ok]
      split
      · rw [hb1, Std.bind_ok]
        split
        · rw [ho1, Std.bind_ok, hi3, Std.bind_ok]
          exact ih o1 i3 (by rw [eo1, ei3]; simp; omega) (by omega)
        · rw [Std.bind_ok, hi3, Std.bind_ok]
          exact ih out i3 (by omega) (by omega)
      · rw [hb2, Std.bind_ok]
        split
        · rw [hb1, Std.bind_ok]
          split
          · rw [ho1, Std.bind_ok, hi3, Std.bind_ok]
            exact ih o1 i3 (by rw [eo1, ei3]; simp; omega) (by omega)
          · rw [Std.bind_ok, hi3, Std.bind_ok]
            exact ih out i3 (by omega) (by omega)
        · rw [Std.bind_ok, hi3, Std.bind_ok]
          exact ih out i3 (by omega) (by omega)
  exact key _ _ (by simp)

end CedarcProofs.Dec
