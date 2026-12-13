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

/-
  CedarcSpec.Thm.Pass.DecisionTree — the trees of the decision program
  (`Exec/DecisionPath.lean`) compute Cedar's decision, whatever the items of its leaves.

  The proof has two parts, and the early exit is only in the second.

  1. The meaning of a tree has no early exit (`holds`, `Semantics/TreeSem.lean`). A leaf
     means "some item of the leaf is satisfied", the nodes select by the request's action
     class, the type of a variable or the UID of a variable, and `seq` and the `rest` of a
     `uid` node combine by OR. The decision is "no forbid is satisfied, and some permit is"
     (`Decides`). `holds_branch_forbid` and `holds_branch_permit`: the leaf
     `branchTree` means whether some forbid, and whether some permit, of the items `L` is
     satisfied. The `cut` and the index on UIDs are in the tree and do not change what it
     means (`cut_sat`, `holds_indexTree`). `branchTree_decides`, `typeIs_decides`,
     `action_decides`: the leaf, the split on types and the dispatch on classes of actions
     compute Cedar's decision, as statements about the tree.
  2. The code of a tree, with the early exit, computes that meaning. `lowerTree_phase`
     (`Thm/Pass/Order.lean`): the code of a phase, a tree of one effect's items, ends the
     run exactly when the tree holds. `branchTree_exec`: the leaf runs its forbids, then
     its permits, then `halt`, and halts with `1` when no forbid and some permit is
     satisfied.

  An item is described by `Ops`: its policy, its effect, whether it is always
  satisfied, its block, and when a request satisfies it. `Faithful O ps envs L` says
  that the items `L` run, for requests of the environments `envs`, as the policies
  `ps` do:

  * the block of each item ends the run with its decision if the item is satisfied,
    and otherwise leaves the stack and the slots (`BlockSpec`);
  * an item pinned to a UID is satisfied only on a request of that UID (`PinOK`);
  * an item that is always satisfied is satisfied (`stp`);
  * for each effect, some item of that effect is satisfied exactly when some policy
    of that effect is (`iff`);
  * the expressions of the blocks are compiled correctly on the requests of `envs`
    and compile.

  `branchTree_ok`: the leaf of the decision program (`branchTree`) over such items is
  `Sound` over `envs`: its meaning is Cedar's decision and its code halts with it
  (`BranchOK`). `splitTree_ok`: so is the split of a branch on types, if what a group
  makes of the items is faithful for the group. `dispatch_ok_tree`: so is the dispatch on
  classes of actions, if its classes cover the actions of `envs` and each is sound over
  its environments. The theorems `Thm/Pass/Decision.lean` states for a policy set are
  these, for the items `Exec/DecisionPath.lean` makes of it.

  Not a `module`: Cedar's authorizer theorems are in non-module files.
-/
import CedarcSpec.Exec.DecisionPath
import CedarcSpec.Thm.Pass.Blocks
import CedarcSpec.Thm.Pass.Pinned
import CedarcSpec.Thm.Pass.Tree
import CedarcSpec.Thm.Pass.Order
import CedarcSpec.Thm.Program.Assemble
import CedarcSpec.Thm.Compiler.CompileCorrect
import Cedar.Thm.Data.Set

open Cedarx

namespace Cedarc.DecisionPath
open Cedar.Spec Cedar.Data Cedar.Validation Cedar.Thm
open Cedarc.IR Cedarx.InstrSem Cedarc.Compiler Cedarc.Pass

/-! ### Cedar's decision -/

/-- A policy is satisfied. -/
def PSat (req : Request) (es : Entities) (p : Policy) : Prop :=
  evaluate p.toExpr req es = .ok (.prim (.bool true))

theorem filterMap_nil_iff {req : Request} {es : Entities} {ps : Policies} {eff : Effect} :
    ps.filterMap (satisfiedWithEffect eff · req es) = [] ↔
      ∀ p ∈ ps, p.effect = eff → ¬ PSat req es p := by
  rw [List.filterMap_eq_nil_iff]
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  simp only [satisfiedWithEffect, satisfied, PSat]
  constructor
  · intro h heff hs
    simp [heff, hs] at h
  · intro h
    by_cases he : p.effect = eff
    · have := h he; simp [he, this]
    · simp [he]

/-- Cedar allows exactly when no forbid and some permit is satisfied. -/
theorem allow_iff {req : Request} {es : Entities} {ps : Policies} :
    (isAuthorized req es ps).decision = .allow ↔
      (∀ p ∈ ps, p.effect = .forbid → ¬ PSat req es p) ∧ ∃ p ∈ ps, p.effect = .permit ∧ PSat req es p := by
  have hd : (isAuthorized req es ps).decision = .allow ↔
      (ps.filterMap (satisfiedWithEffect .forbid · req es) = [] ∧
       ps.filterMap (satisfiedWithEffect .permit · req es) ≠ []) := by
    have hF := Set.isEmpty_make (xs := ps.filterMap (satisfiedWithEffect .forbid · req es))
    have hP := Set.isEmpty_make (xs := ps.filterMap (satisfiedWithEffect .permit · req es))
    unfold isAuthorized satisfiedPolicies
    revert hF hP
    generalize ps.filterMap (satisfiedWithEffect .forbid · req es) = FL
    generalize ps.filterMap (satisfiedWithEffect .permit · req es) = PL
    intro hF hP
    cases hFb : (Set.make FL).isEmpty <;> cases hPb : (Set.make PL).isEmpty <;> simp_all
  rw [hd, filterMap_nil_iff, Ne, filterMap_nil_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, Classical.byContradiction fun hn => h2 fun p hp he hs => hn ⟨p, hp, he, hs⟩⟩
  · rintro ⟨h1, p, hp, he, hs⟩
    exact ⟨h1, fun h => h p hp he hs⟩

/-! ### Items -/

/-- What the decision program needs to know about an item of type `α`: its policy,
    its effect (`allow`), whether it is always satisfied (`stp`), its block, and when
    a request satisfies it. -/
structure Ops (α : Type) where
  pol   : α → Policy
  allow : α → Bool
  stp   : α → Bool
  code  : α → Code
  sat   : Request → Entities → α → Prop

/-- The items of effect `a` that a request satisfies. A tree's meaning (`holds`,
    `Semantics/TreeSem.lean`) for `sats false` is "some forbid is satisfied", and for
    `sats true` "some permit is satisfied". -/
def Ops.sats {α : Type} (O : Ops α) (req : Request) (es : Entities) (a : Bool) : α → Prop :=
  fun it => O.sat req es it ∧ O.allow it = a

/-- The block of an item ends the run with its decision if the item is satisfied, and
    otherwise leaves the stack and the slots. -/
def BlockSpec {α : Type} (O : Ops α) (req : Request) (es : Entities) (it : α) : Prop :=
  ItemRuns O.code (O.sat req es) (O.allow it) req es it

/-- An item pinned to the UID `k` of `v` is satisfied only on a request whose `v` is `k`. -/
def PinOK {α : Type} (O : Ops α) (req : Request) (es : Entities) (it : α) : Prop :=
  ∀ v, (v = .principal ∨ v = .resource) → ∀ k u, pinOf v (O.pol it) = some k →
    entityVar req v = some u → O.sat req es it → k = u

/-- The items `L` run, on the requests of the environments `envs`, one by one: their blocks
    end the run with their decision if satisfied, a pinned item is satisfied only on its
    UID, an item that is always satisfied is satisfied, and their expressions are compiled
    correctly and compile. -/
structure Sane {α : Type} (O : Ops α) (envs : List TypeEnv) (L : List α) : Prop where
  block : ∀ {req es env}, InstanceOfWellFormedEnvironment req es env → env ∈ envs →
    ∀ it ∈ L, BlockSpec O req es it
  pin : ∀ {req es env}, InstanceOfWellFormedEnvironment req es env → env ∈ envs →
    ∀ it ∈ L, PinOK O req es it
  stp : ∀ {req es env}, InstanceOfWellFormedEnvironment req es env → env ∈ envs →
    ∀ it ∈ L, O.stp it = true → O.sat req es it
  leaves : ∀ {E : Env} {env}, InstanceOfWellFormedEnvironment E.req E.es env →
    InputsCanonical E.req E.es → env ∈ envs → ∀ it ∈ L, LeavesOK E (O.code it)
  compiles : ∀ it ∈ L, LeavesCompile (O.code it)

/-- Fewer items are sane too. -/
theorem Sane.sub {α : Type} {O : Ops α} {envs : List TypeEnv} {L L' : List α}
    (S : Sane O envs L) (h : ∀ it ∈ L', it ∈ L) : Sane O envs L' where
  block henv hmem it hit := S.block henv hmem it (h it hit)
  pin henv hmem it hit := S.pin henv hmem it (h it hit)
  stp henv hmem it hit := S.stp henv hmem it (h it hit)
  leaves henv hin hmem it hit := S.leaves henv hin hmem it (h it hit)
  compiles it hit := S.compiles it (h it hit)

/-- The items `L` run, on the requests of the environments `envs`, as the policies `ps`
    do: they are sane, and for each effect, some item of that effect is satisfied exactly
    when some policy of that effect is. -/
structure Faithful {α : Type} (O : Ops α) (ps : Policies) (envs : List TypeEnv) (L : List α) :
    Prop extends Sane O envs L where
  iff : ∀ {req es env}, InstanceOfWellFormedEnvironment req es env → env ∈ envs →
    ∀ a : Bool, (∃ it ∈ L, O.allow it = a ∧ O.sat req es it) ↔
      ∃ p ∈ ps, (p.effect == .permit) = a ∧ PSat req es p

/-! ### What a tree means, and what its code does

`Decides O ps envs t`: the meaning of the tree `t` without early exit (`holds`,
`Semantics/TreeSem.lean`) is Cedar's decision, on the requests of `envs`: no forbid and
some permit of the leaves the request reaches is satisfied. It is a statement about the tree
and not about its code.

`BranchOK envs ps c`: the code `c` halts with Cedar's decision. The code of a tree
(`lowerTree`) has the early exit, and `Sound` is both facts for one tree. -/

/-- The meaning of the tree is Cedar's decision on the requests of `envs`. -/
def Decides {α : Type} (O : Ops α) (ps : Policies) (envs : List TypeEnv) (t : Tree α) : Prop :=
  ∀ {req es env}, InstanceOfWellFormedEnvironment req es env → env ∈ envs →
    ((¬ holds req (O.sats req es false) t ∧ holds req (O.sats req es true) t) ↔
      (isAuthorized req es ps).decision = .allow)

/-- What the code of a branch built over `envs` does on a request of one of
    them: it halts with Cedar's decision in slot `0`, its expressions on the
    path are compiled correctly, and it compiles. -/
def BranchOK (envs : List TypeEnv) (ps : Policies) (c : Code) : Prop :=
  (∀ {req es env}, InstanceOfWellFormedEnvironment req es env → env ∈ envs →
    c.exec req es false (Frame.init 1) =
      .error (.halt #[if (isAuthorized req es ps).decision = .allow then 1 else 0])) ∧
  (∀ {E : Env} {env}, InstanceOfWellFormedEnvironment E.req E.es env →
    InputsCanonical E.req E.es → env ∈ envs → LeavesOK E c) ∧
  LeavesCompile c

/-- The tree computes Cedar's decision by its meaning, and its code by running. -/
def Sound {α : Type} (O : Ops α) (ps : Policies) (envs : List TypeEnv)
    (cI : List EntityUID → α → Code) (t : Tree α) : Prop :=
  Decides O ps envs t ∧ BranchOK envs ps (lowerTree cI O.code t)

/-! ### Early exit

A phase is a list of items of one effect, run in order. It ends the run at the first
satisfied item, and `cut` drops the items after the first that is always satisfied. Neither
changes whether some item of the phase is satisfied, which is all the meaning of a tree
says; `Thm/Pass/Order.lean` (`lowerTree_phase`) proves that the code ends the run exactly
when that holds. -/

/-- The items up to the first that always holds keep whether one is satisfied. -/
theorem mem_cut {α : Type} (stp : α → Bool) :
    ∀ {L : List α} {it : α}, it ∈ cut stp L → it ∈ L
  | [], _, h => by simp [cut] at h
  | x :: L, it, h => by
    unfold cut at h
    split at h
    · simp at h; simp [h]
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (mem_cut stp h)

/-- Cutting after an item that is always satisfied keeps whether one item is
    satisfied. -/
theorem cut_sat {α : Type} (stp : α → Bool) (sat : α → Prop) :
    ∀ (L : List α), (∀ it ∈ L, stp it = true → sat it) →
      ((∃ it ∈ cut stp L, sat it) ↔ (∃ it ∈ L, sat it))
  | [], _ => by simp [cut]
  | x :: L, hs => by
    unfold cut
    split
    · rename_i ht
      constructor
      · rintro ⟨it, hit, h⟩; exact ⟨it, by simp at hit; simp [hit], h⟩
      · intro _; exact ⟨x, by simp, hs x (by simp) ht⟩
    · simp only [List.mem_cons, exists_eq_or_imp]
      rw [cut_sat stp sat L (fun it hit => hs it (List.mem_cons_of_mem _ hit))]

/-! ### The meaning of a leaf

The decision program's leaf is the forbids up to the first always satisfied one, indexed on
the UIDs they are pinned to, then the permits the same way, then `halt` (`branchTree`). Its
meaning is that of the whole list of items: whether a forbid is satisfied, and whether a
permit is. The `cut` and the index change the tree and not what it means. -/

theorem mem_runForbids {α : Type} (O : Ops α) {L : List α} {it : α}
    (h : it ∈ runForbids O.allow O.stp L) : it ∈ L ∧ O.allow it = false := by
  have := List.mem_filter.1 (mem_cut _ h)
  exact ⟨this.1, by simpa using this.2⟩

theorem mem_runPermits {α : Type} (O : Ops α) {L : List α} {it : α}
    (h : it ∈ runPermits O.allow O.stp L) : it ∈ L ∧ O.allow it = true := by
  have := List.mem_filter.1 (mem_cut _ h)
  exact ⟨this.1, this.2⟩

/-- No item of the list has `q`: the tree `indexTree` makes of it does not hold. -/
theorem not_holds_indexTree {α : Type} (pol : α → Policy) (envs : List TypeEnv) (req : Request)
    (q : α → Prop) (L : List α) (hn : ∀ it ∈ L, ¬ q it) :
    ¬ holds req q (indexTree pol envs pinVars L) := fun h => by
  obtain ⟨it, hit, hq⟩ := (holds_indexTree pol envs req q pinVars pinVars_ok L
    (fun it hit hq => absurd hq (hn it hit))).1 h
  exact hn it hit hq

/-- The tree of the forbids of a leaf holds exactly when some forbid of the leaf is
    satisfied, for any `q` that is satisfaction on the forbids. -/
theorem holds_forbids {α : Type} (O : Ops α) {req : Request} {es : Entities}
    (envs : List TypeEnv) (L : List α) (hpin : ∀ it ∈ L, PinOK O req es it)
    (hstp : ∀ it ∈ L, O.stp it = true → O.sat req es it) (q : α → Prop)
    (hq : ∀ it ∈ L, O.allow it = false → (q it ↔ O.sat req es it)) :
    holds req q (indexTree O.pol envs pinVars (runForbids O.allow O.stp L)) ↔
      ∃ it ∈ L, O.allow it = false ∧ O.sat req es it := by
  rw [holds_indexTree O.pol envs req q pinVars pinVars_ok _ (fun it h hqi v hv k u hp hu =>
    hpin it (mem_runForbids O h).1 v hv k u hp hu
      ((hq it (mem_runForbids O h).1 (mem_runForbids O h).2).1 hqi))]
  constructor
  · rintro ⟨it, hit, hqi⟩
    obtain ⟨hL, ha⟩ := mem_runForbids O hit
    exact ⟨it, hL, ha, (hq it hL ha).1 hqi⟩
  · rintro ⟨it, hit, ha, hs⟩
    obtain ⟨y, hy, hys⟩ := (cut_sat O.stp (fun it => O.allow it = false ∧ O.sat req es it)
      (L.filter (!O.allow ·)) (fun x hx hst =>
        ⟨by simpa using (List.mem_filter.1 hx).2, hstp x (List.mem_filter.1 hx).1 hst⟩)).2
      ⟨it, List.mem_filter.2 ⟨hit, by simp [ha]⟩, ha, hs⟩
    exact ⟨y, hy, (hq y (mem_runForbids O hy).1 (mem_runForbids O hy).2).2 hys.2⟩

/-- The tree of the permits of a leaf holds exactly when some permit of the leaf is
    satisfied. -/
theorem holds_permits {α : Type} (O : Ops α) {req : Request} {es : Entities}
    (envs : List TypeEnv) (L : List α) (hpin : ∀ it ∈ L, PinOK O req es it)
    (hstp : ∀ it ∈ L, O.stp it = true → O.sat req es it) (q : α → Prop)
    (hq : ∀ it ∈ L, O.allow it = true → (q it ↔ O.sat req es it)) :
    holds req q (indexTree O.pol envs pinVars (runPermits O.allow O.stp L)) ↔
      ∃ it ∈ L, O.allow it = true ∧ O.sat req es it := by
  rw [holds_indexTree O.pol envs req q pinVars pinVars_ok _ (fun it h hqi v hv k u hp hu =>
    hpin it (mem_runPermits O h).1 v hv k u hp hu
      ((hq it (mem_runPermits O h).1 (mem_runPermits O h).2).1 hqi))]
  constructor
  · rintro ⟨it, hit, hqi⟩
    obtain ⟨hL, ha⟩ := mem_runPermits O hit
    exact ⟨it, hL, ha, (hq it hL ha).1 hqi⟩
  · rintro ⟨it, hit, ha, hs⟩
    obtain ⟨y, hy, hys⟩ := (cut_sat O.stp (fun it => O.allow it = true ∧ O.sat req es it)
      (L.filter O.allow) (fun x hx hst =>
        ⟨(List.mem_filter.1 hx).2, hstp x (List.mem_filter.1 hx).1 hst⟩)).2
      ⟨it, List.mem_filter.2 ⟨hit, ha⟩, ha, hs⟩
    exact ⟨y, hy, (hq y (mem_runPermits O hy).1 (mem_runPermits O hy).2).2 hys.2⟩

/-- A leaf means: some forbid of its items is satisfied. -/
theorem holds_branch_forbid {α : Type} (O : Ops α) {req : Request} {es : Entities}
    (envs : List TypeEnv) (L : List α) (hpin : ∀ it ∈ L, PinOK O req es it)
    (hstp : ∀ it ∈ L, O.stp it = true → O.sat req es it) :
    holds req (O.sats req es false) (branchTree O.pol O.allow O.stp envs L) ↔
      ∃ it ∈ L, O.allow it = false ∧ O.sat req es it := by
  simp only [branchTree, phaseTree_eq, holds, or_false]
  rw [holds_forbids O envs L hpin hstp _ (fun it _ ha => by simp [Ops.sats, ha])]
  have hn := not_holds_indexTree O.pol envs req (O.sats req es false)
    (runPermits O.allow O.stp L) (fun it hit hq => by
      have := (mem_runPermits O hit).2
      have h2 := hq.2
      simp_all)
  exact or_iff_left hn

/-- A leaf means: some permit of its items is satisfied. -/
theorem holds_branch_permit {α : Type} (O : Ops α) {req : Request} {es : Entities}
    (envs : List TypeEnv) (L : List α) (hpin : ∀ it ∈ L, PinOK O req es it)
    (hstp : ∀ it ∈ L, O.stp it = true → O.sat req es it) :
    holds req (O.sats req es true) (branchTree O.pol O.allow O.stp envs L) ↔
      ∃ it ∈ L, O.allow it = true ∧ O.sat req es it := by
  simp only [branchTree, phaseTree_eq, holds, or_false]
  rw [holds_permits O envs L hpin hstp _ (fun it _ ha => by simp [Ops.sats, ha])]
  have hn := not_holds_indexTree O.pol envs req (O.sats req es true)
    (runForbids O.allow O.stp L) (fun it hit hq => by
      have := (mem_runForbids O hit).2
      have h2 := hq.2
      simp_all)
  exact or_iff_right hn

/-- The leaf over faithful items means Cedar's decision. -/
theorem branchTree_decides {α : Type} (O : Ops α) {ps : Policies} {envs : List TypeEnv}
    {L : List α} (F : Faithful O ps envs L) :
    Decides O ps envs (branchTree O.pol O.allow O.stp envs L) := by
  intro req es env henv hmem
  have hiff := F.iff henv hmem
  rw [holds_branch_forbid O envs L (F.pin henv hmem) (F.stp henv hmem),
    holds_branch_permit O envs L (F.pin henv hmem) (F.stp henv hmem), allow_iff]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨p, hp, he, hs⟩ := (hiff true).1 h2
    refine ⟨fun q hq hqe hqs => ?_, p, hp, by simpa using he, hs⟩
    exact h1 ((hiff false).2 ⟨q, hq, by simp [hqe], hqs⟩)
  · rintro ⟨h1, p, hp, he, hs⟩
    refine ⟨fun h => ?_, (hiff true).2 ⟨p, hp, by simp [he], hs⟩⟩
    obtain ⟨q, hq, hqe, hqs⟩ := (hiff false).1 h
    exact h1 q hq (by cases hqe' : q.effect <;> simp_all) hqs

/-! ### A leaf's code computes its meaning -/

/-- The code of a leaf over items whose blocks end the run if satisfied halts with `1`
    exactly when its meaning is the decision `allow`: no forbid and some permit is
    satisfied. The forbids run before the permits, and the last `halt` is the `deny`. -/
theorem branchTree_exec {α : Type} (O : Ops α) {req : Request} {es : Entities}
    {codeIn : List EntityUID → α → Code} (envs : List TypeEnv) (L : List α)
    (hblk : ∀ it ∈ L, BlockSpec O req es it) (hpin : ∀ it ∈ L, PinOK O req es it)
    (hstp : ∀ it ∈ L, O.stp it = true → O.sat req es it) (b : Bool)
    (hb : b = true ↔ (¬ holds req (O.sats req es false) (branchTree O.pol O.allow O.stp envs L) ∧
      holds req (O.sats req es true) (branchTree O.pol O.allow O.stp envs L))) :
    (lowerTree codeIn O.code (branchTree O.pol O.allow O.stp envs L)).exec req es false
      (Frame.init 1) = .error (.halt #[if b then 1 else 0]) := by
  rw [holds_branch_forbid O envs L hpin hstp, holds_branch_permit O envs L hpin hstp] at hb
  have h0 : 0 < (Frame.init 1).res.size := by simp [Frame.init]
  have hF := lowerTree_phase (req := req) (es := es) O.code codeIn (O.sat req es)
    (fun it => it ∈ runForbids O.allow O.stp L) false
    (fun it h => by
      have := mem_runForbids O h
      have hs := hblk it this.1
      unfold BlockSpec at hs
      rwa [this.2] at hs)
    (indexTree O.pol envs pinVars (runForbids O.allow O.stp L))
    (phased_indexTree O.pol envs _ pinVars pinVars_ok _ (fun it h => h)) (Frame.init 1) h0
  rw [holds_forbids O envs L hpin hstp _ (fun it _ _ => Iff.rfl)] at hF
  simp only [branchTree, phaseTree_eq, lowerTree_seq, lowerTree_halt, Code.exec]
  rcases hF with ⟨hh, hr⟩ | ⟨hn, f', hr, hres, -⟩
  · rw [hr]
    have : b = false := by
      cases b
      · rfl
      · exact absurd hh (hb.1 rfl).1
    subst this
    simp [stopRes, Frame.init]
  · rw [hr]
    simp only
    have hP := lowerTree_phase (req := req) (es := es) O.code codeIn (O.sat req es)
      (fun it => it ∈ runPermits O.allow O.stp L) true
      (fun it h => by
        have := mem_runPermits O h
        have hs := hblk it this.1
        unfold BlockSpec at hs
        rwa [this.2] at hs)
      (indexTree O.pol envs pinVars (runPermits O.allow O.stp L))
      (phased_indexTree O.pol envs _ pinVars pinVars_ok _ (fun it h => h)) f'
      (by rw [hres]; exact h0)
    rw [holds_permits O envs L hpin hstp _ (fun it _ _ => Iff.rfl)] at hP
    rcases hP with ⟨hh, hr'⟩ | ⟨hn', f'', hr', hres', -⟩
    · rw [hr']
      have : b = true := hb.2 ⟨hn, hh⟩
      subst this
      simp [stopRes, hres, Frame.init]
    · rw [hr']
      have : b = false := by
        cases b
        · rfl
        · exact absurd (hb.1 rfl).2 hn'
      subst this
      simp [hres', hres, Frame.init]

/-- Faithful items give a leaf that is sound: its meaning is Cedar's decision, and its code
    halts with it. -/
theorem branchTree_ok {α : Type} (O : Ops α) {ps : Policies} {envs : List TypeEnv} {L : List α}
    {codeIn : List EntityUID → α → Code} (F : Faithful O ps envs L) :
    Sound O ps envs codeIn (branchTree O.pol O.allow O.stp envs L) := by
  have hmem : ∀ it, it ∈ runForbids O.allow O.stp L ∨ it ∈ runPermits O.allow O.stp L → it ∈ L :=
    fun it h => by
      rcases h with h | h
      · exact (mem_runForbids O h).1
      · exact (mem_runPermits O h).1
  refine ⟨branchTree_decides O F, fun {req es env} henv hmem' => ?_, fun {E env} henv hin hmem' => ?_, ?_⟩
  · have := branchTree_exec O (codeIn := codeIn) envs L (F.block henv hmem') (F.pin henv hmem')
      (F.stp henv hmem') (decide ((isAuthorized req es ps).decision = .allow))
      (by rw [decide_eq_true_iff]; exact (branchTree_decides O F henv hmem').symm)
    rw [this]
    simp
  · simp only [branchTree, phaseTree_eq, lowerTree_seq, lowerTree_halt]
    exact ⟨leaves_indexTree O.pol envs _ _ fun it hit =>
        F.leaves henv hin hmem' it (hmem it (Or.inl hit)),
      leaves_indexTree O.pol envs _ _ fun it hit =>
        F.leaves henv hin hmem' it (hmem it (Or.inr hit)), trivial⟩
  · simp only [branchTree, phaseTree_eq, lowerTree_seq, lowerTree_halt]
    exact ⟨compiles_indexTree O.pol envs _ _ fun it hit =>
        F.compiles it (hmem it (Or.inl hit)),
      compiles_indexTree O.pol envs _ _ fun it hit =>
        F.compiles it (hmem it (Or.inr hit)), trivial⟩

/-! ### The split on types -/

/-- The chain on the type of `v`, whose entry for each group of environments is a
    branch over that group, is a branch over the environments. -/
theorem typeChain_ok {ps : Policies} {v : Var} {envs : List TypeEnv} (hv : v ≠ .context)
    (f : EntityType × List TypeEnv → Code) (hf : ∀ g ∈ groupsOf v envs, BranchOK g.2 ps (f g)) :
    BranchOK envs ps (typeChain v ((groupsOf v envs).map fun g => (g.1, f g))) := by
  refine ⟨fun {req es env} henv hmem => ?_, fun {E env} henv hinp hmem => ?_, ?_⟩
  · obtain ⟨u, hu, hut⟩ := entityVar_type henv hv
    obtain ⟨g, hg, hgt⟩ := groupsOf_cover (v := v) hmem
    obtain ⟨e, he, het, hx⟩ := typeChain_exec (es := es) hu
      ((groupsOf v envs).map fun g => (g.1, f g))
      ⟨(g.1, f g), List.mem_map.2 ⟨g, hg, rfl⟩, by show g.1 = u.ty; rw [hgt, hut]⟩
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 he
    rw [hx]
    have hin : env ∈ g'.2 := by
      rw [mem_groupsOf hg']
      have het' : g'.1 = u.ty := het
      exact List.mem_filter.2 ⟨hmem, by simp [het', hut]⟩
    exact (hf g' hg').1 henv hin
  · obtain ⟨u, hu, hut⟩ := entityVar_type henv hv
    obtain ⟨g, hg, hgt⟩ := groupsOf_cover (v := v) hmem
    refine typeChain_leaves hu _ ⟨(g.1, f g), List.mem_map.2 ⟨g, hg, rfl⟩,
      by show g.1 = u.ty; rw [hgt, hut]⟩ (fun e he het => ?_)
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 he
    have hin : env ∈ g'.2 := by
      rw [mem_groupsOf hg']
      have het' : g'.1 = u.ty := het
      exact List.mem_filter.2 ⟨hmem, by simp [het', hut]⟩
    exact (hf g' hg').2.1 henv hinp hin
  · exact compiles_typeChain _ fun e he => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 he
      exact (hf g' hg').2.2

/-- The `typeIs` node on the type of `v`, whose case for each group of environments
    decides over that group, decides over the environments. -/
theorem typeIs_decides {α : Type} (O : Ops α) {ps : Policies} {v : Var} {envs : List TypeEnv}
    (hv : v ≠ .context) (f : EntityType × List TypeEnv → Tree α)
    (hf : ∀ g ∈ groupsOf v envs, Decides O ps g.2 (f g)) :
    Decides O ps envs (.typeIs v ((groupsOf v envs).map fun g => (g.1, f g))) := by
  intro req es env henv hmem
  obtain ⟨u, hu, hut⟩ := entityVar_type henv hv
  obtain ⟨g, hg, hgt⟩ := groupsOf_cover (v := v) hmem
  obtain ⟨e, he, het, hiff⟩ := holdsCases_spec (req := req) (ty := u.ty)
    ((groupsOf v envs).map fun g => (g.1, f g))
    ⟨(g.1, f g), List.mem_map.2 ⟨g, hg, rfl⟩, by show g.1 = u.ty; rw [hgt, hut]⟩
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 he
  have hin : env ∈ g'.2 := by
    rw [mem_groupsOf hg']
    have het' : g'.1 = u.ty := het
    exact List.mem_filter.2 ⟨hmem, by simp [het', hut]⟩
  simp only [holds, hu, hiff]
  exact hf g' hg' henv hin

/-- The split of a branch on the types of `vs` is sound over the same environments, if the
    leaf is sound over its environments for the items `R` holds of, and what a group makes
    of the items of a branch `R` holds of is again a list `R` holds of, for the group. -/
theorem splitTree_ok {α : Type} {ps : Policies} (O : Ops α)
    {base : List TypeEnv → List α → Tree α} {refine : List Bool → List TypeEnv → α → Option α}
    {pays : List α → List ((EntityType × List TypeEnv) × List (Option α)) → Bool}
    {cI : List EntityUID → α → Code} (R : List TypeEnv → List α → Prop)
    (hbase : ∀ envs L, R envs L → Sound O ps envs cI (base envs L))
    (hrefine : ∀ v envs L (g : EntityType × List TypeEnv), g ∈ groupsOf v envs → R envs L →
      R g.2 ((L.map (refine (envs.map (varType v · == g.1)) g.2)).filterMap id)) :
    ∀ (vs : List Var), (∀ v ∈ vs, v ≠ .context) → ∀ (envs : List TypeEnv) (L : List α),
      R envs L → Sound O ps envs cI (splitTree base refine pays vs envs L)
  | [], _, envs, L, hR => by simpa [splitTree] using hbase envs L hR
  | v :: vs, hv, envs, L, hR => by
    have hvs : ∀ w ∈ vs, w ≠ .context := fun w hw => hv w (by simp [hw])
    simp only [splitTree]
    split
    · exact splitTree_ok O R hbase hrefine vs hvs envs L hR
    split
    · have IH := fun g (hg : g ∈ groupsOf v envs) => splitTree_ok O (pays := pays) (cI := cI) R hbase
        hrefine vs hvs g.2 _ (hrefine v envs L g hg hR)
      refine ⟨?_, ?_⟩
      · simp only [List.map_map, Function.comp_def]
        exact typeIs_decides O (hv v (by simp))
          (fun g => splitTree base refine pays vs g.2
            ((L.map (refine (envs.map (varType v · == g.1)) g.2)).filterMap id))
          (fun g hg => (IH g hg).1)
      · rw [lowerTree_typeIs]
        simp only [List.map_map, Function.comp_def]
        exact typeChain_ok (hv v (by simp))
          (fun g => lowerTree cI O.code (splitTree base refine pays vs g.2
            ((L.map (refine (envs.map (varType v · == g.1)) g.2)).filterMap id)))
          (fun g hg => (IH g hg).2)
    · exact splitTree_ok O R hbase hrefine vs hvs envs L hR

/-! ### The dispatch on classes of actions -/

/-- The dispatch on classes of actions, if every action of `envs` is in a class and each
    class is a branch over the environments of its actions, is a branch over `envs`. -/
theorem dispatch_ok {ps : Policies} {envs : List TypeEnv} {bs : List (List EntityUID × Code)}
    (hcov : ∀ a ∈ envActions envs, ∃ b ∈ bs, a ∈ b.1)
    (hb : ∀ b ∈ bs, BranchOK (envsOf envs b.1) ps b.2) :
    BranchOK envs ps (dispatchIn bs) := by
  have hact : ∀ {req : Request} {es : Entities} {env : TypeEnv},
      InstanceOfWellFormedEnvironment req es env → env ∈ envs → ∃ b ∈ bs, req.action ∈ b.1 := by
    intro req es env henv hmem
    apply hcov
    rw [envActions, List.mem_eraseDups, action_matches_env henv]
    exact List.mem_map_of_mem hmem
  have hin : ∀ {req : Request} {es : Entities} {env : TypeEnv}, InstanceOfWellFormedEnvironment req es env →
      env ∈ envs → ∀ b ∈ bs, req.action ∈ b.1 → env ∈ envsOf envs b.1 := by
    intro req es env henv hmem b _ hu
    exact List.mem_filter.2 ⟨hmem, List.contains_iff_mem.2 (action_matches_env henv ▸ hu)⟩
  refine ⟨fun {req es env} henv hmem => ?_, fun {E env} henv hinp hmem => ?_, ?_⟩
  · obtain ⟨g, hg, hgu, hx⟩ := dispatchIn_exec (es := es) bs (hact henv hmem)
    rw [hx]
    exact (hb g hg).1 henv (hin henv hmem g hg hgu)
  · exact dispatchIn_leaves bs (hact henv hmem)
      (fun g hg hgu => (hb g hg).2.1 henv hinp (hin henv hmem g hg hgu))
  · exact compiles_dispatchIn bs fun g hg => (hb g hg).2.2

/-- The `action` node, if every action of `envs` is in a class and each class decides over
    the environments of its actions, decides over `envs`. -/
theorem action_decides {α : Type} (O : Ops α) {ps : Policies} {envs : List TypeEnv}
    {cs : List (List EntityUID × Tree α)} (hcov : ∀ a ∈ envActions envs, ∃ c ∈ cs, a ∈ c.1)
    (hb : ∀ c ∈ cs, Decides O ps (envsOf envs c.1) c.2) : Decides O ps envs (.action cs) := by
  intro req es env henv hmem
  have hact : ∃ c ∈ cs, req.action ∈ c.1 := by
    apply hcov
    rw [envActions, List.mem_eraseDups, action_matches_env henv]
    exact List.mem_map_of_mem hmem
  obtain ⟨c, hc, hcu, hiff⟩ := holdsClasses_spec (req := req) cs hact
  have hin : env ∈ envsOf envs c.1 :=
    List.mem_filter.2 ⟨hmem, List.contains_iff_mem.2 (action_matches_env henv ▸ hcu)⟩
  simp only [holds, hiff]
  exact hb c hc henv hin

/-- The dispatch tree on classes of actions is sound over `envs` if every action of `envs`
    is in a class and each class is sound over the environments of its actions. -/
theorem dispatch_ok_tree {α : Type} (O : Ops α) {ps : Policies} {envs : List TypeEnv}
    {cs : List (List EntityUID × Tree α)} {cI : List EntityUID → α → Code}
    (hcov : ∀ a ∈ envActions envs, ∃ c ∈ cs, a ∈ c.1)
    (hb : ∀ c ∈ cs, Decides O ps (envsOf envs c.1) c.2 ∧
      BranchOK (envsOf envs c.1) ps (lowerTree cI (cI c.1) c.2)) :
    Sound O ps envs cI (.action cs) := by
  refine ⟨action_decides O hcov fun c hc => (hb c hc).1, ?_⟩
  rw [lowerTree_action]
  refine dispatch_ok (fun a ha => ?_) (fun b hb' => ?_)
  · obtain ⟨c, hc, hca⟩ := hcov a ha
    exact ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, hca⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb'
    exact (hb c hc).2

end Cedarc.DecisionPath
