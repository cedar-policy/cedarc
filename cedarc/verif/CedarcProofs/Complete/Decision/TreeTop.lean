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
import CedarcProofs.Complete.Decision.SplitTree
import CedarcProofs.Complete.Decision.IndexTree

/-!
# Completeness of the dispatch tree of the decision path

`decision_tree envs all` builds one branch per class of actions (`branch_classes`), or the
factored tree (`factored_tree`) when the classes share items. We define the measure
`decisionTreeMeas M envs all` on the Lean arguments, from the measures `M` of the functions of
the other parts at the Lean arguments of each of their calls, and show that `decision_tree`
succeeds on compilable items when the measure fits (`decision_tree_complete`), and so does
`lower_items` (`lower_items_complete`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.DecisionPath

namespace CedarcProofs.Dec
open CedarcProofs

/-! ### The items of a class are compilable -/

theorem perAction_ok {envs : List TypeEnv} {all : List Item} (h : ∀ it ∈ all, DItemOk it)
    {p : EntityUID × List Item} (hp : p ∈ perAction envs all) : ∀ it ∈ p.2, DItemOk it := by
  unfold perAction at hp
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
  intro it hit
  obtain ⟨x, hx, hr⟩ := List.mem_filterMap.1 hit
  exact restrictItem_ok (h x hx) hr

theorem classList_sub {envs : List TypeEnv} {all : List Item} {g : List (EntityUID × List Item)}
    (hg : g ∈ classList envs all) : ∀ p ∈ g, p ∈ perAction envs all := by
  unfold classList at hg
  obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hg
  have hG' := (largestLast_perm _ _).mem_iff.1 hG
  intro p hp
  exact groupByKey_sub _ hG' hp

theorem classItems_ok {envs : List TypeEnv} {all : List Item} (h : ∀ it ∈ all, DItemOk it)
    {g : List (EntityUID × List Item)} (hg : g ∈ classList envs all) :
    ∀ it ∈ classItems envs all g, DItemOk it := by
  intro it hit
  unfold classItems at hit
  split at hit
  · rename_i u L
    exact perAction_ok h (classList_sub hg (u, L) (by simp)) it hit
  · obtain ⟨x, hx, hr⟩ := List.mem_filterMap.1 hit
    exact restrictItem_ok (h x hx) hr

/-! ### The base and the measures of the three splits -/

/-- The `base` of `splitBranch`. -/
def branchBase : List TypeEnv → List Item → Pass.Tree Item :=
  fun envs L => branchTree (fun it : Item => it.2.1) allowOf stops envs (sortByCost L)

/-- The `base` of `rawBranch`. -/
def rawBase : List TypeEnv → List Item → Pass.Tree Item := fun envs L => .leaf envs L

/-- The `base` of `splitFall S`. -/
def fallBase (S : List Nat) : List TypeEnv → List Item → Pass.Tree Item :=
  fun envs L => branchFall (fun it : Item => it.2.1) allowOf stops envs
    (sortByCost (L.filter fun it => !S.contains it.1))

/-- The measure of a call of `split_tree` at the instance whose `base` is `base`, whose own
    measure is `mb`, on the items `L` over `envs`: the largest measure of `base` and `pays` over
    the calls of the Lean `splitTree` (`split_tree` itself has no limit,
    `split_tree_completeB`). -/
def splitMeas (base : List TypeEnv → List Item → Pass.Tree Item)
    (mb : List TypeEnv → List Item → Nat) (envs : List TypeEnv) (L : List Item) : Nat :=
  splitCallsMeas base refineItem DecisionPath.pays mb paysMeas splitVars envs L

/-- The zero measure of `index_tree`, which has no limit (`index_tree_complete_any`). -/
def zeroIT : List TypeEnv → List Var → List Item → Nat := fun _ _ _ => 0

section
variable (M : IRMeas) (hA : AsmComplete M.asm)
  (hDB : DecisionBlockTotal)
include hA hDB

theorem split_branch_complete {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Item} (hl : List.Forall₂ RItem l.val l') (hP : ∀ it ∈ l', DItemOk it)
    (hb : splitMeas branchBase (branchBaseMeas M.asm zeroIT) envs' l' ≤ Usize.max) :
    ∃ t, cedarc_kernel.decision_path.split_branch envs l = ok (.Ok t) := by
  simp only [splitMeas] at hb
  unfold cedarc_kernel.decision_path.split_branch
  obtain ⟨v, hv, -⟩ := spec_ok_exists split_vars_spec
  have ev := split_vars_rel hv
  rw [hv, Std.bind_ok]
  exact split_tree_completeB (fun _ _ _ _ => 0) _ () branchBase refineItem DecisionPath.pays DItemOk _ _ branch_split_rel
    (branch_split_ok hA hDB (index_tree_complete_any zeroIT)) v 0#usize he hl hP
    (by simpa [ev] using splitCallsOk_of_meas _ _ _ _ _ _ _ _ _ hb)
    (Nat.zero_le _)

omit hA hDB in
theorem raw_branch_complete {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Item} (hl : List.Forall₂ RItem l.val l') (hP : ∀ it ∈ l', DItemOk it)
    (hb : splitMeas rawBase (fun _ _ => 0) envs' l' ≤ Usize.max) :
    ∃ t, cedarc_kernel.decision_path.raw_branch envs l = ok (.Ok t) := by
  simp only [splitMeas] at hb
  unfold cedarc_kernel.decision_path.raw_branch
  obtain ⟨v, hv, -⟩ := spec_ok_exists split_vars_spec
  have ev := split_vars_rel hv
  rw [hv, Std.bind_ok]
  exact split_tree_completeB (fun _ _ _ _ => 0) _ () rawBase refineItem DecisionPath.pays DItemOk _ _ raw_split_rel
    (raw_split_ok _) v 0#usize he hl hP
    (by simpa [ev] using splitCallsOk_of_meas _ _ _ _ _ _ _ _ _ hb)
    (Nat.zero_le _)

theorem split_fall_complete (sp : cedarc_kernel.decision_path.FallSplit) {S : List Nat}
    (hs : RPos sp.s S) {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Item} (hl : List.Forall₂ RItem l.val l') (hP : ∀ it ∈ l', DItemOk it)
    (hb : splitMeas (fallBase S) (fallBaseMeas M.asm zeroIT S) envs' l' ≤ Usize.max) :
    ∃ t, cedarc_kernel.decision_path.split_fall sp envs l = ok (.Ok t) := by
  simp only [splitMeas] at hb
  unfold cedarc_kernel.decision_path.split_fall
  obtain ⟨v, hv, -⟩ := spec_ok_exists split_vars_spec
  have ev := split_vars_rel hv
  rw [hv, Std.bind_ok]
  exact split_tree_completeB (fun _ _ _ _ => 0) _ sp (fallBase S) refineItem DecisionPath.pays DItemOk _ _ (fall_split_rel sp hs)
    (fall_split_ok hA hDB (index_tree_complete_any zeroIT) sp hs) v 0#usize he hl hP
    (by simpa [ev] using splitCallsOk_of_meas _ _ _ _ _ _ _ _ _ hb)
    (Nat.zero_le _)

end

/-! ### The leaves -/

/-- A loop that threads `acc` through `g` over the elements of `xs` from `i` succeeds when each
    call of `g` succeeds where its result fits, adding `N` of the Lean element to the length. -/
theorem thread_len_complete {A T U B : Type} (xs : alloc.vec.Vec T) (L : List U)
    (R : T → U → Prop) (hx : List.Forall₂ R xs.val L) (sel : T → A) (N : U → Nat)
    (g : A → alloc.vec.Vec B → Aeneas.Std.Result (alloc.vec.Vec B))
    (hg : ∀ j (hj : j < xs.val.length) (hj' : j < L.length) (acc : alloc.vec.Vec B),
      acc.val.length + N L[j] ≤ Usize.max →
      ∃ r, g (sel xs.val[j]) acc = ok r ∧ r.val.length = acc.val.length + N L[j])
    (Lp : alloc.vec.Vec B → Usize → Aeneas.Std.Result (alloc.vec.Vec B))
    (hL : ∀ acc i, Lp acc i = if i < alloc.vec.Vec.len xs then (do
        let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) xs i
        let acc1 ← g (sel a) acc
        let i2 ← i + 1#usize
        Lp acc1 i2) else ok acc) :
    ∀ (acc : alloc.vec.Vec B) (i : Usize),
      acc.val.length + ((L.drop i.val).map N).sum ≤ Usize.max →
      ∃ r, Lp acc i = ok r ∧ r.val.length = acc.val.length + ((L.drop i.val).map N).sum := by
  have hl := hx.length_eq
  have hxl := vec_len_le xs
  intro acc i hb
  induction hm : xs.val.length - i.val generalizing acc i with
  | zero =>
    rw [hL]
    have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    rw [ite_eq_right this]
    exact ⟨_, rfl, by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
  | succ k ih =>
    rw [hL]
    have hlt : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    rw [ite_eq_left hlt]
    have hlt' : i.val < xs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    rw [index_ok _ _ hlt', Std.bind_ok]
    rw [List.drop_eq_getElem_cons (by omega), List.map_cons, List.sum_cons] at hb ⊢
    obtain ⟨r, hr, er⟩ := hg i.val hlt' (by omega) acc (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rw [hr, Std.bind_ok, hi1, Std.bind_ok]
    obtain ⟨r1, hr1, er1⟩ := ih r i1 (by rw [er, ei1]; omega) (by omega)
    exact ⟨r1, hr1, by rw [er1, er, ei1]; omega⟩

theorem leaf_items_into_complete_n : ∀ (n : Nat) (t : cedarc_kernel.tree.Tree), trsz t < n →
    ∀ {t' : Pass.Tree Item}, RTree t t' → ∀ (acc : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.tree.Item)),
      acc.val.length + (leafItems t').length ≤ Usize.max →
      ∃ r, cedarc_kernel.tree.leaf_items_into t acc = ok r ∧
        r.val.length = acc.val.length + (leafItems t').length
  | 0, _, h, _, _, _, _ => by omega
  | n + 1, t, hn, t', ht, acc, hb => by
    have IH : ∀ (x : cedarc_kernel.tree.Tree) (x' : Pass.Tree Item), trsz x < n → RTree x x' →
        ∀ (acc : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.tree.Item)),
        acc.val.length + (leafItems x').length ≤ Usize.max →
        ∃ r, cedarc_kernel.tree.leaf_items_into x acc = ok r ∧
          r.val.length = acc.val.length + (leafItems x').length :=
      fun x x' hx hr acc hb => leaf_items_into_complete_n n x hx hr acc hb
    rw [cedarc_kernel.tree.leaf_items_into.eq_def]
    cases t <;> cases t' <;> simp only [RTree] at ht <;> simp only [trsz] at hn <;> dsimp only
    · -- leaf
      obtain ⟨v, hv, -⟩ := spec_ok_exists (clone_items_spec _)
      simp only [leafItems, List.length_singleton] at hb
      obtain ⟨w, hw, ew⟩ := push_ok acc v (by omega)
      exact ⟨w, by rw [hv, Std.bind_ok, hw], by rw [ew]; simp [leafItems]⟩
    · -- action
      rename_i cs cs'
      rw [RTClasses_iff] at ht
      simp only [leafItems, leafItemsClasses_eq, List.length_flatMap] at hb
      rw [cedarc_kernel.tree.leaf_items_classes.eq_1]
      exact thread_len_complete cs cs' RTClass ht (·.2) (fun p => (leafItems p.2).length)
        cedarc_kernel.tree.leaf_items_into
        (fun j hj hj' acc hb => IH _ _ (by have := cvsz_get cs j hj; omega)
          (by have := ht.get hj hj'; simpa [RTClass] using this.2) acc hb)
        (cedarc_kernel.tree.leaf_items_classes_loop cs)
        (fun acc i => by
          rw [cedarc_kernel.tree.leaf_items_classes_loop.eq_1]
          split
          · congr 1
          · rfl) acc 0#usize (by simpa using hb) |>.imp fun r h => ⟨h.1, by
            rw [h.2]; simp [leafItems, leafItemsClasses_eq, List.length_flatMap]⟩
    · -- typeIs
      rename_i v cs v' cs'
      have ht2 := (RTCases_iff _ _).1 ht.2
      simp only [leafItems, leafItemsCases_eq, List.length_flatMap] at hb
      rw [cedarc_kernel.tree.leaf_items_cases.eq_1]
      exact thread_len_complete cs cs' RTCase ht2 (·.2) (fun p => (leafItems p.2).length)
        cedarc_kernel.tree.leaf_items_into
        (fun j hj hj' acc hb => IH _ _ (by have := nvsz_get cs j hj; omega)
          (by have := ht2.get hj hj'; simpa [RTCase] using this.2) acc hb)
        (cedarc_kernel.tree.leaf_items_cases_loop cs)
        (fun acc i => by
          rw [cedarc_kernel.tree.leaf_items_cases_loop.eq_1]
          split
          · congr 1
          · rfl) acc 0#usize (by simpa using hb) |>.imp fun r h => ⟨h.1, by
            rw [h.2]; simp [leafItems, leafItemsCases_eq, List.length_flatMap]⟩
    · -- uid
      rename_i v gs rest v' gs' rest'
      have ht2 := (RTGroups_iff _ _).1 ht.2.1
      simp only [leafItems, leafItemsGroups_eq, List.length_append, List.length_flatMap] at hb
      obtain ⟨w, hw, ew⟩ := IH rest rest' (by omega) ht.2.2 acc (by omega)
      rw [hw, Std.bind_ok, cedarc_kernel.tree.leaf_items_groups.eq_1]
      exact thread_len_complete gs gs' RTGroup ht2 (·.2) (fun p => (leafItems p.2).length)
        cedarc_kernel.tree.leaf_items_into
        (fun j hj hj' acc hb => IH _ _ (by have := uvsz_get gs j hj; omega)
          (by have := ht2.get hj hj'; simpa [RTGroup] using this.2) acc hb)
        (cedarc_kernel.tree.leaf_items_groups_loop gs)
        (fun acc i => by
          rw [cedarc_kernel.tree.leaf_items_groups_loop.eq_1]
          split
          · congr 1
          · rfl) w 0#usize (by simp; omega) |>.imp fun r h => ⟨h.1, by
            rw [h.2, ew]; simp [leafItems, leafItemsGroups_eq, List.length_flatMap]; omega⟩
    · -- seq
      rename_i a b a' b'
      simp only [leafItems, List.length_append] at hb
      obtain ⟨w, hw, ew⟩ := IH a a' (by omega) ht.1 acc (by omega)
      obtain ⟨w1, hw1, ew1⟩ := IH b b' (by omega) ht.2 w (by omega)
      exact ⟨w1, by rw [hw, Std.bind_ok, hw1], by rw [ew1, ew]; simp [leafItems]; omega⟩
    · exact ⟨_, rfl, by simp [leafItems]⟩

/-! ### The loops over the classes -/

theorem class_prefix {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {all : alloc.vec.Vec cedarc_kernel.tree.Item}
    {all' : List Item} (hl : List.Forall₂ RItem all.val all')
    {g : alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item)}
    {g' : List (EntityUID × List Item)} (hg : RAClass g g') :
    ∃ us v1 v2, cedarc_kernel.decision_path.class_uids g = ok us ∧
      cedarc_kernel.irhelp.envs_of envs us = ok v1 ∧
      cedarc_kernel.decision_path.class_items envs all g = ok v2 ∧
      List.Forall₂ RUid us.val (g'.map Prod.fst) ∧
      List.Forall₂ REnv v1.val (envsOf envs' (g'.map Prod.fst)) ∧
      List.Forall₂ RItem v2.val (classItems envs' all' g') := by
  obtain ⟨us, hus, -⟩ := spec_ok_exists (class_uids_spec g)
  obtain ⟨v1, hv1, -⟩ := spec_ok_exists (envs_of_spec envs us)
  obtain ⟨v2, hv2, -⟩ := spec_ok_exists (class_items_spec envs all g)
  have eus := class_uids_rel hg hus
  exact ⟨us, v1, v2, hus, hv1, hv2, eus, envs_of_rel he eus hv1, class_items_rel he hl hg hv2⟩

section
variable (M : IRMeas) (hA : AsmComplete M.asm)
  (hDB : DecisionBlockTotal)
include hA hDB

theorem branch_classes_complete {envs : alloc.vec.Vec cedarc_kernel.types.Env}
    {envs' : List TypeEnv} (he : List.Forall₂ REnv envs.val envs')
    {all : alloc.vec.Vec cedarc_kernel.tree.Item} {all' : List Item}
    (hl : List.Forall₂ RItem all.val all')
    {cs : alloc.vec.Vec (alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item))}
    {cs' : List (List (EntityUID × List Item))} (hc : List.Forall₂ RAClass cs.val cs')
    (hP : ∀ g ∈ cs', ∀ it ∈ classItems envs' all' g, DItemOk it)
    (hb : ∀ g ∈ cs', splitMeas branchBase (branchBaseMeas M.asm zeroIT)
      (envsOf envs' (g.map Prod.fst)) (classItems envs' all' g) ≤ Usize.max) :
    ∃ r, cedarc_kernel.decision_path.branch_classes envs all cs = ok (.Ok r) := by
  have hn := hc.length_eq
  have := vec_len_le cs
  have key : ∀ (out : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.tree.Tree))
      (i : Usize), out.val.length ≤ i.val →
      ∃ r, cedarc_kernel.decision_path.branch_classes_loop envs all cs out i = ok (.Ok r) := by
    intro out i ho
    induction hm : cs.val.length - i.val generalizing out i with
    | zero =>
      rw [cedarc_kernel.decision_path.branch_classes_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ k ih =>
      rw [cedarc_kernel.decision_path.branch_classes_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
      rw [ite_eq_left hlt]
      have hlt' : i.val < cs.val.length := by rw [usize_lt_len] at hlt; exact hlt
      rw [index_ok _ _ hlt', Std.bind_ok]
      have e := hc.get hlt' (by omega)
      simp only [List.get_eq_getElem] at e
      have hmem : cs'[i.val] ∈ cs' := List.getElem_mem _
      obtain ⟨us, v1, v2, hus, hv1, hv2, -, ev1, ev2⟩ := class_prefix he hl e
      obtain ⟨t, ht⟩ := split_branch_complete M hA hDB ev1 ev2 (hP _ hmem) (hb _ hmem)
      obtain ⟨o1, ho1, eo1⟩ := push_ok out (us, t) (by omega)
      obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
      rw [hus, Std.bind_ok, hv1, Std.bind_ok, hv2, Std.bind_ok, ht, Std.bind_ok]
      dsimp only
      rw [ho1, Std.bind_ok, hi2, Std.bind_ok]
      exact ih o1 i2 (by rw [eo1, ei2]; simp; omega) (by omega)
  exact key _ _ (by simp)

theorem fall_classes_complete {envs : alloc.vec.Vec cedarc_kernel.types.Env}
    {envs' : List TypeEnv} (he : List.Forall₂ REnv envs.val envs')
    {all : alloc.vec.Vec cedarc_kernel.tree.Item} {all' : List Item}
    (hl : List.Forall₂ RItem all.val all')
    (sp : cedarc_kernel.decision_path.FallSplit) {S : List Nat} (hs : RPos sp.s S)
    {cs : alloc.vec.Vec (alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item))}
    {cs' : List (List (EntityUID × List Item))} (hc : List.Forall₂ RAClass cs.val cs')
    (hP : ∀ g ∈ cs', ∀ it ∈ classItems envs' all' g, DItemOk it)
    (hb : ∀ g ∈ cs', splitMeas (fallBase S) (fallBaseMeas M.asm zeroIT S)
      (envsOf envs' (g.map Prod.fst)) (classItems envs' all' g) ≤ Usize.max) :
    ∃ r, cedarc_kernel.decision_path.fall_classes envs all sp cs = ok (.Ok r) := by
  have hn := hc.length_eq
  have := vec_len_le cs
  have key : ∀ (out : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.tree.Tree))
      (i : Usize), out.val.length ≤ i.val →
      ∃ r, cedarc_kernel.decision_path.fall_classes_loop envs all sp cs out i = ok (.Ok r) := by
    intro out i ho
    induction hm : cs.val.length - i.val generalizing out i with
    | zero =>
      rw [cedarc_kernel.decision_path.fall_classes_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ k ih =>
      rw [cedarc_kernel.decision_path.fall_classes_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
      rw [ite_eq_left hlt]
      have hlt' : i.val < cs.val.length := by rw [usize_lt_len] at hlt; exact hlt
      rw [index_ok _ _ hlt', Std.bind_ok]
      have e := hc.get hlt' (by omega)
      simp only [List.get_eq_getElem] at e
      have hmem : cs'[i.val] ∈ cs' := List.getElem_mem _
      obtain ⟨us, v1, v2, hus, hv1, hv2, -, ev1, ev2⟩ := class_prefix he hl e
      obtain ⟨t, ht⟩ := split_fall_complete M hA hDB sp hs ev1 ev2 (hP _ hmem) (hb _ hmem)
      obtain ⟨o1, ho1, eo1⟩ := push_ok out (us, t) (by omega)
      obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
      rw [hus, Std.bind_ok, hv1, Std.bind_ok, hv2, Std.bind_ok, ht, Std.bind_ok]
      dsimp only
      rw [ho1, Std.bind_ok, hi2, Std.bind_ok]
      exact ih o1 i2 (by rw [eo1, ei2]; simp; omega) (by omega)
  exact key _ _ (by simp)

omit hA hDB in
theorem class_leaves_complete {envs : alloc.vec.Vec cedarc_kernel.types.Env}
    {envs' : List TypeEnv} (he : List.Forall₂ REnv envs.val envs')
    {all : alloc.vec.Vec cedarc_kernel.tree.Item} {all' : List Item}
    (hl : List.Forall₂ RItem all.val all')
    {cs : alloc.vec.Vec (alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item))}
    {cs' : List (List (EntityUID × List Item))} (hc : List.Forall₂ RAClass cs.val cs')
    (hP : ∀ g ∈ cs', ∀ it ∈ classItems envs' all' g, DItemOk it)
    (hb : ∀ g ∈ cs', splitMeas rawBase (fun _ _ => 0)
      (envsOf envs' (g.map Prod.fst)) (classItems envs' all' g) ≤ Usize.max)
    (hlv : (cs'.flatMap fun g => leafItems (rawOf envs' all' g)).length ≤ Usize.max) :
    ∃ r, cedarc_kernel.decision_path.class_leaves envs all cs = ok (.Ok r) := by
  have hn := hc.length_eq
  have := vec_len_le cs
  have key : ∀ (acc : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.tree.Item)) (i : Usize),
      acc.val.length + ((cs'.drop i.val).flatMap fun g => leafItems (rawOf envs' all' g)).length
        ≤ Usize.max →
      ∃ r, cedarc_kernel.decision_path.class_leaves_loop envs all cs acc i = ok (.Ok r) := by
    intro acc i ho
    induction hm : cs.val.length - i.val generalizing acc i with
    | zero =>
      rw [cedarc_kernel.decision_path.class_leaves_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ k ih =>
      rw [cedarc_kernel.decision_path.class_leaves_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
      rw [ite_eq_left hlt]
      have hlt' : i.val < cs.val.length := by rw [usize_lt_len] at hlt; exact hlt
      rw [index_ok _ _ hlt', Std.bind_ok]
      have e := hc.get hlt' (by omega)
      simp only [List.get_eq_getElem] at e
      have hmem : cs'[i.val] ∈ cs' := List.getElem_mem _
      obtain ⟨us, v1, v2, hus, hv1, hv2, -, ev1, ev2⟩ := class_prefix he hl e
      obtain ⟨t, ht⟩ := raw_branch_complete ev1 ev2 (hP _ hmem) (hb _ hmem)
      have et := raw_branch_rel ev1 ev2 ht
      rw [List.drop_eq_getElem_cons (by omega), List.flatMap_cons, List.length_append] at ho
      obtain ⟨acc1, hacc1, eacc1⟩ := leaf_items_into_complete_n (trsz t + 1) t (by omega) et acc
        (by simp only [rawOf] at ho; omega)
      obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
      rw [hus, Std.bind_ok, hv1, Std.bind_ok, hv2, Std.bind_ok, ht, Std.bind_ok]
      dsimp only
      rw [hacc1, Std.bind_ok, hi2, Std.bind_ok]
      exact ih acc1 i2 (by rw [eacc1, ei2]; simp only [rawOf] at ho ⊢; omega) (by omega)
  exact key _ _ (by simpa using hlv)

end

end CedarcProofs.Dec
