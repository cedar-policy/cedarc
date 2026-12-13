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

import KernelProofs.Cost
import CedarcSpec.Exec.FullPath

/-!
# The full program

Refinement of `kernel/src/full_path.rs` against `CedarcSpec/Exec/FullPath.lean:69-163`. The key
of an action in `actionClasses` is a Rust vector of positions, related to the Lean `List Nat` by
`RPos`. The instances of the generic functions of `IR.lean` and `Tree.lean` are discharged here:
`ClassRel` at `ActionClass` (`action_class_rel`), `SizeRel` at `ClassSize` (`class_size_rel`),
`SplitRel` at `FullSplit` (`full_split_rel`) and `LowerRel` at `FullLower` (`full_lower_rel`).
`code_of_rel` is the refinement of `codeOf`.

The `_sa` functions take `sa`, with `SharedActs sa envs'` (`ActionHolds.lean`): with `some A`,
`action_key` and `live_in` decide `mayHold` by `has_action` once per action and `actionHolds A`
(`mayHold_shared`). The theorems of the functions without `sa` are those at `sa = none`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace KernelProofs

open Cedarc Cedarc.IR Cedarc.Pass Cedarc.FullPath

/-- A vector of positions and the Lean list of `Nat`. -/
def RPos (k : alloc.vec.Vec Usize) (k' : List Nat) : Prop := k.val.map (·.val) = k'

/-- A vector of UIDs and the Lean list. -/
def RUidList (v : alloc.vec.Vec cedarc_kernel.types.Uid) (us : List EntityUID) : Prop :=
  List.Forall₂ RUid v.val us

def absMode : cedarc_kernel.full_path.Mode → FullPath.Mode
  | .Plain => .plain
  | .Dispatch => .dispatch

theorem forall₂_val_iff : ∀ (a : List Usize) (b : List Nat),
    List.Forall₂ (fun y x => y.val = x) a b ↔ a.map (·.val) = b
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | y :: a, x :: b => by
    rw [List.forall₂_cons, forall₂_val_iff a b]; simp

/-! ### Positions -/

theorem clone_positions_ok (xs : alloc.vec.Vec Usize) {r}
    (h : cedarc_kernel.full_path.clone_positions xs = ok r) : r = xs := by
  have := fm_loop (fun y x => y = x) xs.val (fun x => some x)
    (fun out i => cedarc_kernel.full_path.clone_positions_loop xs out i) (fun out i r h => ?_) _
    0#usize r [] (by simp) h
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
      List.filterMap_some, List.forall₂_eq_eq_eq] at this
    exact (alloc.vec.Vec.eq_iff _ _).mpr this
  rw [cedarc_kernel.full_path.clone_positions_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨e, he, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok he
    obtain ⟨out1, ho1, h2⟩ := bind_eq_ok h1
    obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
    exact Or.inl ⟨hi, i2, add1_eq_ok hi2, Or.inr ⟨_, _, out1, rfl, rfl, push_eq_ok ho1, h3⟩⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem positions_eq_ok (a b : alloc.vec.Vec Usize) (r : Bool)
    (h : cedarc_kernel.full_path.positions_eq a b = ok r) : r = true ↔ a.val = b.val := by
  unfold cedarc_kernel.full_path.positions_eq at h
  dsimp only at h
  split at h
  · rename_i hne
    simp only [Result.ok.injEq] at h; subst h
    rw [usize_ne_len] at hne
    simp only [Bool.false_eq_true, false_iff]; intro h; exact hne (by rw [h])
  · rename_i hne
    have hl : a.val.length = b.val.length := by
      by_contra hc; exact hne ((usize_ne_len a b).mpr hc)
    have := all_loop a.val.length (fun j => a.val[j]? = b.val[j]?)
      (cedarc_kernel.full_path.positions_eq_loop a b)
      (by
        intro i r h
        rw [cedarc_kernel.full_path.positions_eq_loop.eq_1] at h
        split at h
        · rename_i hi; rw [usize_lt_len] at hi
          obtain ⟨x, hx, h1⟩ := bind_eq_ok h
          obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
          obtain ⟨_, rfl⟩ := index_eq_ok hx
          obtain ⟨hlt', rfl⟩ := index_eq_ok hy
          refine Or.inl ⟨hi, ?_⟩
          split at h2
          · rename_i hne'
            simp only [Result.ok.injEq] at h2; subst h2
            refine Or.inl ⟨?_, rfl⟩
            rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt']
            intro e; simp only [Option.some.injEq] at e; simp [e] at hne'
          · rename_i hne'
            obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
            refine Or.inr ⟨?_, i1, add1_eq_ok hi1, h3⟩
            rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt']
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne'
            simp [hne']
        · rename_i hi; rw [usize_lt_len] at hi
          simp only [Result.ok.injEq] at h
          exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
    rw [this, list_eq_iff]
    simp [hl]

theorem positions_eq_rel {a b : alloc.vec.Vec Usize} {a' b' : List Nat} (ha : RPos a a')
    (hb : RPos b b') {r} (h : cedarc_kernel.full_path.positions_eq a b = ok r) : r = (a' == b') := by
  have e := positions_eq_ok a b r h
  have hinj : a.val = b.val ↔ a' = b' := by
    rw [← ha, ← hb]
    exact ⟨fun h => by rw [h], fun h => List.map_injective_iff.mpr
      (fun x y hxy => UScalar.eq_of_val_eq hxy) h⟩
  apply Bool.eq_iff_iff.mpr
  rw [e, hinj, beq_iff_eq]

/-! ### `actionClasses` -/

theorem filterMap_ite_pos (q : Item → Bool) (L : List Item) :
    (L.filterMap fun it => if q it then some it.1 else none) = (L.filter q).map (·.1) := by
  induction L with
  | nil => rfl
  | cons x L ih => by_cases hx : q x <;> simp [hx, ih]

theorem may_hold_positions_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {a : cedarc_kernel.types.Uid} {a' : EntityUID}
    (ha : RUid a a') {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.full_path.may_hold_positions envs a l = ok r) :
    RPos r ((l'.filter (mayHold envs' a')).map (·.1)) := by
  have hn := hl.length_eq
  have := fm_loop (fun (y : Usize) (x : Nat) => y.val = x) l'
    (fun it => if mayHold envs' a' it then some it.1 else none)
    (fun out i => cedarc_kernel.full_path.may_hold_positions_loop envs a l out i)
    (fun out i r h => ?_) _ 0#usize r [] (by simp) h
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append] at this
    rw [RPos, ← forall₂_val_iff]
    have e : ∀ L : List Item, (L.filterMap fun it => if mayHold envs' a' it then some it.1 else none) =
        (L.filter (mayHold envs' a')).map (·.1) := by
      intro L; induction L with
      | nil => rfl
      | cons x L ih => by_cases hx : mayHold envs' a' x <;> simp [hx, ih]
    rwa [e] at this
  rw [cedarc_kernel.full_path.may_hold_positions_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    simp only [deref_bind] at h1
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
    have e := hl.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    have eb := may_hold_rel he ha l'[i.val] e.2.1 hb
    refine Or.inl ⟨by omega, i3, add1_eq_ok hi3, ?_⟩
    split at ho1
    · rename_i hbt
      refine Or.inr ⟨_, _, out1, ?_, e.1, push_eq_ok ho1, h4⟩
      rw [if_pos (by rw [← eb]; exact hbt)]
    · rename_i hbt
      simp only [Result.ok.injEq] at ho1; subst ho1
      refine Or.inl ⟨?_, h4⟩
      rw [if_neg (by rw [← eb]; exact hbt)]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem holds_positions_rel {A : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {A' : ActionSchema}
    (hA : RActs A A') {a : cedarc_kernel.types.Uid} {a' : EntityUID}
    (ha : RUid a a') {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.full_path.holds_positions A a l = ok r) :
    RPos r ((l'.filter fun it => actionHolds A' a' it.2.1.actionScope).map (·.1)) := by
  have hn := hl.length_eq
  have := fm_loop (fun (y : Usize) (x : Nat) => y.val = x) l'
    (fun it => if actionHolds A' a' it.2.1.actionScope then some it.1 else none)
    (fun out i => cedarc_kernel.full_path.holds_positions_loop A a l out i)
    (fun out i r h => ?_) _ 0#usize r [] (by simp) h
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append] at this
    rw [RPos, ← forall₂_val_iff]
    rwa [filterMap_ite_pos] at this
  rw [cedarc_kernel.full_path.holds_positions_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    simp only [deref_bind] at h1
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
    have e := hl.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    have eb := action_holds_rel hA ha e.2.1.2.2.2.1 hb
    refine Or.inl ⟨by omega, i3, add1_eq_ok hi3, ?_⟩
    split at ho1
    · rename_i hbt
      refine Or.inr ⟨_, _, out1, ?_, e.1, push_eq_ok ho1, h4⟩
      rw [if_pos (by rw [← eb]; exact hbt)]
    · rename_i hbt
      simp only [Result.ok.injEq] at ho1; subst ho1
      refine Or.inl ⟨?_, h4⟩
      rw [if_neg (by rw [← eb]; exact hbt)]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem action_key_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {sa} (hsa : SharedActs sa envs')
    {a : cedarc_kernel.types.Uid} {a' : EntityUID} (ha : RUid a a')
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.full_path.action_key envs sa a l = ok r) :
    RPos r ((l'.filter (mayHold envs' a')).map (·.1)) := by
  unfold cedarc_kernel.full_path.action_key at h
  cases sa with
  | none => exact may_hold_positions_rel he ha hl h
  | some A =>
    obtain ⟨A', hA, hall⟩ := hsa A rfl
    dsimp only at h
    obtain ⟨b, hb, h1⟩ := bind_eq_ok h
    have hm : ∀ it, mayHold envs' a' it = (b && actionHolds A' a' it.2.1.actionScope) :=
      fun it => by rw [mayHold_shared hall, has_action_rel he ha hb]
    split at h1
    · rename_i hbt
      rw [List.filter_congr (fun it _ => by rw [hm, hbt, Bool.true_and])]
      exact holds_positions_rel hA ha hl h1
    · rename_i hbt
      simp only [Result.ok.injEq] at h1; subst h1
      rw [List.filter_eq_nil_iff.mpr (fun it _ => by simp [hm, hbt])]
      simp [RPos, alloc.vec.Vec.new]

theorem action_keys_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {sa} (hsa : SharedActs sa envs')
    {acts : alloc.vec.Vec cedarc_kernel.types.Uid}
    {acts' : List EntityUID} (ha : List.Forall₂ RUid acts.val acts')
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.full_path.action_keys envs sa acts l = ok r) :
    List.Forall₂ RPos r.val (acts'.map fun a => (l'.filter (mayHold envs' a)).map (·.1)) := by
  have hn := ha.length_eq
  refine imap_loop acts.val.length _ (by simp [hn]) RPos _ (fun out i r h => ?_) r h
  rw [cedarc_kernel.full_path.action_keys_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨u, hu, h1⟩ := bind_eq_ok h
    obtain ⟨hul, rfl⟩ := index_eq_ok hu
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    have e := ha.get hul (by omega)
    simp only [List.get_eq_getElem] at e
    refine Or.inl ⟨hi, v, out1, i2, ⟨by simp; omega, ?_⟩, push_eq_ok ho1, add1_eq_ok hi2, h4⟩
    simp only [List.getElem_map]
    exact action_key_rel he hsa e hl hv
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem action_class_rel :
    ClassRel cedarc_kernel.full_path.ActionClass.Insts.Cedarc_kernelIrhelpClassVecUsizeUid ()
      RPos RUid := by
  refine ⟨fun a a' b b' r ha hb h => positions_eq_rel ha hb h, fun k k' z hk h => ?_,
    fun x x' z hx h => ?_⟩
  · rw [clone_positions_ok _ h]; exact hk
  · rw [show z = x from clone_uid_ok _ _ h]; exact hx

theorem class_size_rel :
    SizeRel cedarc_kernel.full_path.ClassSize.Insts.Cedarc_kernelIrhelpSizeOfPairVecUsizeVecUid ()
      (RGroup RPos RUid) (·.2.length) := by
  refine ⟨fun x x' n hx h => ?_, fun x x' z hx h => ?_⟩
  · obtain ⟨k, v⟩ := x
    change ok (alloc.vec.Vec.len v) = ok n at h
    simp only [Result.ok.injEq] at h; subst h
    simpa [alloc.vec.Vec.len] using hx.2.length_eq
  · obtain ⟨k, v⟩ := x
    change (do
      let v2 ← cedarc_kernel.full_path.clone_positions k
      let v3 ← cedarc_kernel.clone.clone_uids v
      ok (v2, v3)) = ok z at h
    obtain ⟨v2, hv2, h1⟩ := bind_eq_ok h
    obtain ⟨v3, hv3, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    rw [clone_positions_ok _ hv2, clone_uids_ok _ _ hv3]; exact hx

theorem class_actions_rel
    {gs : alloc.vec.Vec (alloc.vec.Vec Usize × alloc.vec.Vec cedarc_kernel.types.Uid)}
    {gs' : List (List Nat × List EntityUID)} (hg : List.Forall₂ (RGroup RPos RUid) gs.val gs') {r}
    (h : cedarc_kernel.full_path.class_actions gs = ok r) :
    List.Forall₂ RUidList r.val (gs'.map (·.2)) := by
  have hn := hg.length_eq
  refine imap_loop gs.val.length _ (by simp [hn]) RUidList _ (fun out i r h => ?_) r h
  rw [cedarc_kernel.full_path.class_actions_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    have e := hg.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    generalize gs.val[i.val] = q at h1 e
    obtain ⟨k, v⟩ := q
    obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    rw [clone_uids_ok _ _ hv1] at ho1
    refine Or.inl ⟨hi, v, out1, i2, ⟨by simp; omega, ?_⟩, push_eq_ok ho1, add1_eq_ok hi2, h4⟩
    simp only [List.getElem_map]; exact e.2
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem action_classes_sa_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {sa} (hsa : SharedActs sa envs')
    {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Item} (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.full_path.action_classes_sa envs sa l = ok r) :
    List.Forall₂ RUidList r.val (actionClasses envs' l') := by
  unfold cedarc_kernel.full_path.action_classes_sa at h
  obtain ⟨acts, hacts, h1⟩ := bind_eq_ok h
  obtain ⟨keys, hkeys, h2⟩ := bind_eq_ok h1
  obtain ⟨gs, hgs, h3⟩ := bind_eq_ok h2
  obtain ⟨v, hv, h4⟩ := bind_eq_ok h3
  have ea := env_actions_rel he hacts
  have ek := action_keys_rel he hsa ea hl hkeys
  have eg := group_by_key_rel action_class_rel _ ek ea hgs
  have el := largest_last_rel class_size_rel eg hv
  exact class_actions_rel el h4

/-- `action_classes` refines `actionClasses`. -/
theorem action_classes_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Item} (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.full_path.action_classes envs l = ok r) :
    List.Forall₂ RUidList r.val (actionClasses envs' l') := by
  unfold cedarc_kernel.full_path.action_classes at h
  exact action_classes_sa_rel he (sharedActs_none envs') hl h

/-! ### The trees of the classes -/

theorem any_may_hold_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {us : alloc.vec.Vec cedarc_kernel.types.Uid}
    {us' : List EntityUID} (hu : List.Forall₂ RUid us.val us') {p : cedarc_kernel.types.Policy}
    (it : Item) (hp : RPolicy p it.2.1) {r}
    (h : cedarc_kernel.full_path.any_may_hold envs us p = ok r) : r = us'.any (mayHold envs' · it) := by
  have hl := hu.length_eq
  refine any_rel us' _ (cedarc_kernel.full_path.any_may_hold_loop envs us p) (fun i r h => ?_) h
  rw [cedarc_kernel.full_path.any_may_hold_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < us'.length := by omega
    obtain ⟨u, hu1, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hu1
    have e := hu.get hi hil
    simp only [List.get_eq_getElem] at e
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have eb := may_hold_rel he e it hp hb
    refine Or.inl ⟨hil, ?_⟩
    split at h2
    · rename_i hbt
      simp only [Result.ok.injEq] at h2; subst h2
      exact Or.inl ⟨by rw [← eb]; exact hbt, rfl⟩
    · rename_i hbt
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      exact Or.inr ⟨by rw [← eb]; simpa using hbt, i1, add1_eq_ok hi1, h3⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem live_in_envs_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {us : alloc.vec.Vec cedarc_kernel.types.Uid}
    {us' : List EntityUID} (hu : List.Forall₂ RUid us.val us')
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.full_path.live_in_envs envs us l = ok r) :
    List.Forall₂ RItem r.val (liveIn envs' us' l') := by
  have hn := hl.length_eq
  have := fm_loop RItem l' (fun it => if us'.any (mayHold envs' · it) then some it else none)
    (fun out i => cedarc_kernel.full_path.live_in_envs_loop envs us l out i) (fun out i r h => ?_) _
    0#usize r [] (by simp) h
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
      filterMap_ite] at this
    exact this
  rw [cedarc_kernel.full_path.live_in_envs_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    simp only [deref_bind] at h1
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
    have e := hl.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    have eb := any_may_hold_rel he hu l'[i.val] e.2.1 hb
    refine Or.inl ⟨by omega, i3, add1_eq_ok hi3, ?_⟩
    split at ho1
    · rename_i hbt
      obtain ⟨y, hy, h5⟩ := bind_eq_ok ho1
      rw [clone_item_ok _ hy] at h5
      refine Or.inr ⟨_, _, out1, ?_, e, push_eq_ok h5, h4⟩
      rw [if_pos (by rw [← eb]; exact hbt)]
    · rename_i hbt
      simp only [Result.ok.injEq] at ho1; subst ho1
      refine Or.inl ⟨?_, h4⟩
      rw [if_neg (by rw [← eb]; exact hbt)]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem live_acts_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {us : alloc.vec.Vec cedarc_kernel.types.Uid}
    {us' : List EntityUID} (hu : List.Forall₂ RUid us.val us') {r}
    (h : cedarc_kernel.full_path.live_acts envs us = ok r) :
    List.Forall₂ RUid r.val (us'.filter fun a => envs'.any fun e => e.reqty.action == a) := by
  have hn := hu.length_eq
  have := fm_loop RUid us'
    (fun a => if envs'.any (fun e => e.reqty.action == a) then some a else none)
    (fun out i => cedarc_kernel.full_path.live_acts_loop envs us out i) (fun out i r h => ?_) _
    0#usize r [] (by simp) h
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
      filterMap_ite] at this
    exact this
  rw [cedarc_kernel.full_path.live_acts_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
    have e := hu.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    have eb := has_action_rel he e hb
    refine Or.inl ⟨by omega, i3, add1_eq_ok hi3, ?_⟩
    split at ho1
    · rename_i hbt
      obtain ⟨y, hy, h5⟩ := bind_eq_ok ho1
      rw [clone_uid_ok _ _ hy] at h5
      refine Or.inr ⟨_, _, out1, ?_, e, push_eq_ok h5, h4⟩
      rw [if_pos (by rw [← eb]; exact hbt)]
    · rename_i hbt
      simp only [Result.ok.injEq] at ho1; subst ho1
      refine Or.inl ⟨?_, h4⟩
      rw [if_neg (by rw [← eb]; exact hbt)]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem any_holds_rel {A : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {A' : ActionSchema}
    (hA : RActs A A') {us : alloc.vec.Vec cedarc_kernel.types.Uid}
    {us' : List EntityUID} (hu : List.Forall₂ RUid us.val us') {p : cedarc_kernel.types.Policy}
    (it : Item) (hp : RPolicy p it.2.1) {r}
    (h : cedarc_kernel.full_path.any_holds A us p = ok r) :
    r = us'.any (actionHolds A' · it.2.1.actionScope) := by
  have hl := hu.length_eq
  refine any_rel us' _ (cedarc_kernel.full_path.any_holds_loop A us p) (fun i r h => ?_) h
  rw [cedarc_kernel.full_path.any_holds_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < us'.length := by omega
    obtain ⟨u, hu1, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hu1
    have e := hu.get hi hil
    simp only [List.get_eq_getElem] at e
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have eb := action_holds_rel hA e hp.2.2.2.1 hb
    refine Or.inl ⟨hil, ?_⟩
    split at h2
    · rename_i hbt
      simp only [Result.ok.injEq] at h2; subst h2
      exact Or.inl ⟨by rw [← eb]; exact hbt, rfl⟩
    · rename_i hbt
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      exact Or.inr ⟨by rw [← eb]; simpa using hbt, i1, add1_eq_ok hi1, h3⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem live_in_acts_rel {A : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {A' : ActionSchema}
    (hA : RActs A A') {us : alloc.vec.Vec cedarc_kernel.types.Uid}
    {us' : List EntityUID} (hu : List.Forall₂ RUid us.val us')
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.full_path.live_in_acts A us l = ok r) :
    List.Forall₂ RItem r.val (l'.filter fun it => us'.any (actionHolds A' · it.2.1.actionScope)) := by
  have hn := hl.length_eq
  have := fm_loop RItem l'
    (fun it => if us'.any (actionHolds A' · it.2.1.actionScope) then some it else none)
    (fun out i => cedarc_kernel.full_path.live_in_acts_loop A us l out i) (fun out i r h => ?_) _
    0#usize r [] (by simp) h
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
      filterMap_ite] at this
    exact this
  rw [cedarc_kernel.full_path.live_in_acts_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    simp only [deref_bind] at h1
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
    have e := hl.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    have eb := any_holds_rel hA hu l'[i.val] e.2.1 hb
    refine Or.inl ⟨by omega, i3, add1_eq_ok hi3, ?_⟩
    split at ho1
    · rename_i hbt
      obtain ⟨y, hy, h5⟩ := bind_eq_ok ho1
      rw [clone_item_ok _ hy] at h5
      refine Or.inr ⟨_, _, out1, ?_, e, push_eq_ok h5, h4⟩
      rw [if_pos (by rw [← eb]; exact hbt)]
    · rename_i hbt
      simp only [Result.ok.injEq] at ho1; subst ho1
      refine Or.inl ⟨?_, h4⟩
      rw [if_neg (by rw [← eb]; exact hbt)]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem live_in_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {sa} (hsa : SharedActs sa envs')
    {us : alloc.vec.Vec cedarc_kernel.types.Uid}
    {us' : List EntityUID} (hu : List.Forall₂ RUid us.val us')
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.full_path.live_in envs sa us l = ok r) :
    List.Forall₂ RItem r.val (liveIn envs' us' l') := by
  unfold cedarc_kernel.full_path.live_in at h
  cases sa with
  | none => exact live_in_envs_rel he hu hl h
  | some A =>
    obtain ⟨A', hA, hall⟩ := hsa A rfl
    dsimp only at h
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    have e : liveIn envs' us' l' = l'.filter fun it =>
        (us'.filter fun a => envs'.any fun e => e.reqty.action == a).any
          (actionHolds A' · it.2.1.actionScope) := by
      unfold liveIn
      refine List.filter_congr (fun it _ => ?_)
      rw [List.any_filter]
      congr 1; funext a; exact mayHold_shared hall a it
    rw [e]
    exact live_in_acts_rel hA (live_acts_rel he hu hv) hl h1

theorem live_refine_rel (keep : alloc.vec.Vec Bool) {genvs : alloc.vec.Vec cedarc_kernel.types.Env}
    {genvs' : List TypeEnv} (he : List.Forall₂ REnv genvs.val genvs') {it : cedarc_kernel.tree.Item}
    {it' : Item} (hi : RItem it it') {o}
    (h : cedarc_kernel.full_path.live_refine keep genvs it = ok o) :
    ROpt RItem o (liveRefine keep.val genvs' it') := by
  unfold cedarc_kernel.full_path.live_refine at h
  unfold liveRefine
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [live_for_rel he hi hb] at h1
  split at h1
  · rename_i hL; rw [if_pos hL]
    obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    rw [clone_item_ok _ hy]; exact hi
  · rename_i hL; rw [if_neg hL]
    simp only [Result.ok.injEq] at h1; subst h1
    trivial

theorem full_split_rel :
    SplitRel cedarc_kernel.full_path.FullSplit.Insts.Cedarc_kernelTreeSplit ()
      (fun envs L => indexTree (fun it : Item => it.2.1) envs pinVars L) liveRefine
      (fun L grp => paysFull L (grp.map Prod.fst)) := by
  refine ⟨fun envs envs' l l' t he hl h => ?_, fun keep genvs genvs' it it' o he hi h => ?_,
    fun l l' grp grp' b hl hg h => pays_full_rel hl hg h⟩
  · change (do
      let v ← cedarc_kernel.irhelp.pin_vars
      cedarc_kernel.tree.index_tree envs v 0#usize l) = ok _ at h
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    have := index_tree_rel he v _ 0#usize rfl hl h1
    simpa [pin_vars_rel hv] using this
  · change (do
      let o ← cedarc_kernel.full_path.live_refine keep genvs it
      ok (core.result.Result.Ok o)) = ok _ at h
    obtain ⟨o1, ho1, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
    exact live_refine_rel keep he hi ho1

theorem class_tree_sa_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {sa} (hsa : SharedActs sa envs')
    {us : alloc.vec.Vec cedarc_kernel.types.Uid}
    {us' : List EntityUID} (hu : List.Forall₂ RUid us.val us')
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {t}
    (h : cedarc_kernel.full_path.class_tree_sa envs sa us l = ok (.Ok t)) :
    RTree t (classTree envs' us' l') := by
  unfold cedarc_kernel.full_path.class_tree_sa at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  obtain ⟨v2, hv2, h3⟩ := bind_eq_ok h2
  have := split_tree_rel full_split_rel v _ 0#usize rfl (envs_of_rel he hu hv1)
    (live_in_rel he hsa hu hl hv2) h3
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, split_vars_rel hv] at this
  exact this

/-- `class_tree` refines `classTree`. -/
theorem class_tree_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {us : alloc.vec.Vec cedarc_kernel.types.Uid}
    {us' : List EntityUID} (hu : List.Forall₂ RUid us.val us')
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {t}
    (h : cedarc_kernel.full_path.class_tree envs us l = ok (.Ok t)) :
    RTree t (classTree envs' us' l') := by
  unfold cedarc_kernel.full_path.class_tree at h
  exact class_tree_sa_rel he (sharedActs_none envs') hu hl h

theorem class_trees_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {sa} (hsa : SharedActs sa envs')
    {cs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid)} {cs' : List (List EntityUID)}
    (hc : List.Forall₂ RUidList cs.val cs')
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {ts}
    (h : cedarc_kernel.full_path.class_trees envs sa cs l = ok (.Ok ts)) :
    List.Forall₂ RTClass ts.val (cs'.map fun us => (us, classTree envs' us l')) := by
  have hn := hc.length_eq
  refine rimap_rel _ RTClass (cedarc_kernel.full_path.class_trees_loop envs sa cs l)
    (fun out i r h => ?_) ts h
  rw [cedarc_kernel.full_path.class_trees_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    obtain ⟨hvl, rfl⟩ := index_eq_ok hv
    have e := hc.get hvl (by omega)
    simp only [List.get_eq_getElem] at e
    obtain ⟨rt, hrt, h2⟩ := bind_eq_ok h1
    cases rt with
    | Ok t =>
      dsimp only at h2
      obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
      obtain ⟨out1, ho1, h4⟩ := bind_eq_ok h3
      obtain ⟨i2, hi2, h5⟩ := bind_eq_ok h4
      rw [clone_uids_ok _ _ hv1] at ho1
      refine Or.inl ⟨by simp; omega, _, out1, i2, ?_, push_eq_ok ho1, add1_eq_ok hi2, h5⟩
      simp only [List.getElem_map, RTClass]
      exact ⟨e, class_tree_sa_rel he hsa e hl hrt⟩
    | Err _ => simp at h2
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
    exact Or.inr ⟨by simp; omega, h.symm⟩

theorem dispatch_tree_sa_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {sa} (hsa : SharedActs sa envs')
    {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Item} (hl : List.Forall₂ RItem l.val l') {t}
    (h : cedarc_kernel.full_path.dispatch_tree_sa envs sa l = ok (.Ok t)) :
    RTree t (dispatchTree envs' l') := by
  unfold cedarc_kernel.full_path.dispatch_tree_sa at h
  obtain ⟨cs, hcs, h1⟩ := bind_eq_ok h
  have ec := action_classes_sa_rel he hsa hl hcs
  have hn := ec.length_eq
  unfold dispatchTree
  dsimp only at h1
  split at h1
  · rename_i h0; rw [len_eq_zero] at h0
    rw [List.length_eq_zero_iff.mp (by omega : (actionClasses envs' l').length = 0)]
    exact index_tree_base he hl h1
  · rename_i h0; rw [len_eq_zero] at h0
    obtain ⟨rt, hrt, h2⟩ := bind_eq_ok h1
    cases rt with
    | Ok ts =>
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
      have et := class_trees_rel he hsa ec hl hrt
      split
      · rename_i hz; rw [hz] at hn; simp at hn; simp [hn] at h0
      · simp only [RTree]; rw [RTClasses_iff]; exact et
    | Err _ => simp at h2

/-- `dispatch_tree` refines `dispatchTree`. -/
theorem dispatch_tree_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Item} (hl : List.Forall₂ RItem l.val l') {t}
    (h : cedarc_kernel.full_path.dispatch_tree envs l = ok (.Ok t)) :
    RTree t (dispatchTree envs' l') := by
  unfold cedarc_kernel.full_path.dispatch_tree at h
  exact dispatch_tree_sa_rel he (sharedActs_none envs') hl h

theorem any_action_rel {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p') {b}
    (h : cedarc_kernel.full_path.any_action p = ok b) : b = anyAction p' := by
  obtain ⟨_, _, _, has, _, _⟩ := hp
  unfold cedarc_kernel.full_path.any_action at h
  unfold anyAction
  generalize p.action_scope = a at h has
  generalize p'.actionScope = a' at has ⊢
  cases a <;> cases a' <;> simp only [RActionScope] at has
  · rename_i s s'
    cases s <;> cases s' <;> simp only [RScope] at has <;> simp only [Result.ok.injEq] at h <;>
      simp [h]
  · simp only [Result.ok.injEq] at h; simp [h]

theorem with_any_action_rel (b : Bool) {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.full_path.with_any_action b l = ok r) :
    List.Forall₂ RItem r.val (l'.filter fun it => anyAction it.2.1 == b) := by
  have hn := hl.length_eq
  have := fm_loop RItem l' (fun it => if anyAction it.2.1 == b then some it else none)
    (fun out i => cedarc_kernel.full_path.with_any_action_loop b l out i) (fun out i r h => ?_) _
    0#usize r [] (by simp) h
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
      filterMap_ite] at this
    exact this
  rw [cedarc_kernel.full_path.with_any_action_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    simp only [deref_bind] at h1
    obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
    have e := hl.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    have eb := any_action_rel e.2.1 hb1
    refine Or.inl ⟨by omega, i3, add1_eq_ok hi3, ?_⟩
    split at ho1
    · rename_i hbt
      obtain ⟨y, hy, h5⟩ := bind_eq_ok ho1
      rw [clone_item_ok _ hy] at h5
      refine Or.inr ⟨_, _, out1, ?_, e, push_eq_ok h5, h4⟩
      rw [if_pos (by rw [← eb, hbt]; simp)]
    · rename_i hbt
      simp only [Result.ok.injEq] at ho1; subst ho1
      refine Or.inl ⟨?_, h4⟩
      rw [if_neg (by rw [← eb]; simpa using hbt)]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem full_tree_sa_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {sa} (hsa : SharedActs sa envs')
    (mode : cedarc_kernel.full_path.Mode)
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {t}
    (h : cedarc_kernel.full_path.full_tree_sa envs sa mode l = ok (.Ok t)) :
    RTree t (fullTree envs' (absMode mode) l') := by
  unfold cedarc_kernel.full_path.full_tree_sa at h
  cases mode with
  | Plain => exact index_tree_base he hl h
  | Dispatch =>
    simp only [absMode, fullTree]
    dsimp only at h
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    obtain ⟨rd, hrd, h2⟩ := bind_eq_ok h1
    cases rd with
    | Ok d =>
      dsimp only at h2
      obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
      obtain ⟨v2, hv2, h4⟩ := bind_eq_ok h3
      obtain ⟨rx, hrx, h5⟩ := bind_eq_ok h4
      cases rx with
      | Ok x =>
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h5; subst h5
        have ev := with_any_action_rel false hl hv
        have ev2 := with_any_action_rel true hl hv2
        simp only [beq_false, beq_true] at ev ev2
        refine ⟨dispatch_tree_sa_rel he hsa ev hrd, ?_⟩
        have := index_tree_rel he v1 _ 0#usize rfl ev2 hrx
        simpa [pin_vars_rel hv1] using this
      | Err _ => simp at h5
    | Err _ => simp at h2

/-- `full_tree` refines `fullTree`. -/
theorem full_tree_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') (mode : cedarc_kernel.full_path.Mode)
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {t}
    (h : cedarc_kernel.full_path.full_tree envs mode l = ok (.Ok t)) :
    RTree t (fullTree envs' (absMode mode) l') := by
  unfold cedarc_kernel.full_path.full_tree at h
  exact full_tree_sa_rel he (sharedActs_none envs') mode hl h

/-! ### Lowering -/

theorem full_lower_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') :
    LowerRel cedarc_kernel.full_path.FullLower.Insts.Cedarc_kernelTreeLower { envs := envs }
      (classBlock envs') fullBlock := by
  refine ⟨fun us us' it it' c hu hi h => ?_, fun it it' c hi h => ?_⟩
  · change (do
      let c ← cedarc_kernel.structure.class_block envs us it
      ok (core.result.Result.Ok c)) = ok _ at h
    obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
    exact class_block_rel he hu hi hc1
  · change (do
      let c ← cedarc_kernel.structure.full_block it
      ok (core.result.Result.Ok c)) = ok _ at h
    obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
    exact full_block_rel hi hc1

theorem arrange_sa_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {sa} (hsa : SharedActs sa envs')
    (mode : cedarc_kernel.full_path.Mode)
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {c}
    (h : cedarc_kernel.full_path.arrange_sa envs sa mode l = ok (.Ok c)) :
    RCode c (arrange envs' (absMode mode) fullBlock (classBlock envs') l') := by
  unfold cedarc_kernel.full_path.arrange_sa at h
  obtain ⟨rt, hrt, h1⟩ := bind_eq_ok h
  cases rt with
  | Ok t =>
    dsimp only at h1
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    obtain ⟨t1, ht1, h3⟩ := bind_eq_ok h2
    rw [clone_envs_ok _ hv] at h3
    have et := schedule_rel (full_tree_sa_rel he hsa mode hl hrt) ht1
    exact lower_tree_rel (full_lower_rel he) (cls := none) (cur := fullBlock) rfl et h3
  | Err _ => simp at h1

/-- `arrange` refines `arrange envs mode fullBlock (classBlock envs)`, its call in `codeOf`. -/
theorem arrange_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') (mode : cedarc_kernel.full_path.Mode)
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {c}
    (h : cedarc_kernel.full_path.arrange envs mode l = ok (.Ok c)) :
    RCode c (arrange envs' (absMode mode) fullBlock (classBlock envs') l') := by
  unfold cedarc_kernel.full_path.arrange at h
  exact arrange_sa_rel he (sharedActs_none envs') mode hl h

/-! ### `codeOf` -/

theorem false_everywhere_rel {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it') {b}
    (h : cedarc_kernel.full_path.false_everywhere it = ok b) : b = falseEverywhere it' := by
  unfold cedarc_kernel.full_path.false_everywhere at h
  simp only [deref_bind] at h
  exact anns_all_rel hi.2.2 _ _ (fun _ _ _ ha hb => ann_is_rel false ha hb) _
    (fun xs i => by rw [cedarc_kernel.full_path.false_everywhere_loop.eq_1]) h

theorem not_false_everywhere_rel {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.full_path.not_false_everywhere l = ok r) :
    List.Forall₂ RItem r.val (l'.filter (!falseEverywhere ·)) := by
  have hn := hl.length_eq
  have := fm_loop RItem l' (fun it => if !falseEverywhere it then some it else none)
    (fun out i => cedarc_kernel.full_path.not_false_everywhere_loop l out i) (fun out i r h => ?_) _
    0#usize r [] (by simp) h
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
      filterMap_ite] at this
    exact this
  rw [cedarc_kernel.full_path.not_false_everywhere_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
    have e := hl.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    have eb := false_everywhere_rel e hb
    refine Or.inl ⟨by omega, i3, add1_eq_ok hi3, ?_⟩
    split at ho1
    · rename_i hbt
      simp only [Result.ok.injEq] at ho1; subst ho1
      refine Or.inl ⟨?_, h4⟩
      rw [if_neg (by rw [← eb, hbt]; simp)]
    · rename_i hbt
      obtain ⟨y, hy, h5⟩ := bind_eq_ok ho1
      rw [clone_item_ok _ hy] at h5
      refine Or.inr ⟨_, _, out1, ?_, e, push_eq_ok h5, h4⟩
      rw [if_pos (by rw [← eb]; simpa using hbt)]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-- `code_of_sa` refines `FullPath.codeOf` when `SharedActs sa envs'`. -/
theorem full_path_code_of_sa_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env}
    {envs' : List TypeEnv} (he : List.Forall₂ REnv envs.val envs') {sa} (hsa : SharedActs sa envs')
    (mode : cedarc_kernel.full_path.Mode)
    {ps : alloc.vec.Vec (cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr)}
    {ps' : List (Policy × Merged.MTypedExpr)} (hp : List.Forall₂ RPM ps.val ps') {c}
    (h : cedarc_kernel.full_path.code_of_sa envs sa mode ps = ok (.Ok c)) :
    RCode c (codeOf envs' (absMode mode) ps') := by
  unfold cedarc_kernel.full_path.code_of_sa at h
  obtain ⟨ri, hri, h1⟩ := bind_eq_ok h
  cases ri with
  | Ok items =>
    dsimp only at h1
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    obtain ⟨rc, hrc, h3⟩ := bind_eq_ok h2
    cases rc with
    | Ok c1 =>
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
      have ei := index_rel 0#usize hp hri
      have ev := not_false_everywhere_rel ei hv
      exact ⟨arrange_sa_rel he hsa mode ev hrc, trivial⟩
    | Err _ => simp at h3
  | Err _ => simp at h1

/-- `code_of` refines `FullPath.codeOf`: on policies related to `ps'` by `RPM`, if the Rust
    returns `Ok c`, `c` is related to `codeOf envs' (absMode mode) ps'`. -/
theorem full_path_code_of_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') (mode : cedarc_kernel.full_path.Mode)
    {ps : alloc.vec.Vec (cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr)}
    {ps' : List (Policy × Merged.MTypedExpr)} (hp : List.Forall₂ RPM ps.val ps') {c}
    (h : cedarc_kernel.full_path.code_of envs mode ps = ok (.Ok c)) :
    RCode c (codeOf envs' (absMode mode) ps') := by
  unfold cedarc_kernel.full_path.code_of at h
  exact full_path_code_of_sa_rel he (sharedActs_none envs') mode hp h

end KernelProofs
