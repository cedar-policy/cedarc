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
  CedarcSpec.Thm.Pass.Pinned — the policies pinned to a principal or a resource
  (`Exec/IR.lean`, `pinOf`, `uidChain`; `Exec/Tree.lean`, `indexTree`) are
  skipped soundly.

  * `eval_pinned_false`: a policy whose scope on `v` is `v == k` evaluates to
    `false`, with no error, on a request whose `v` is not `k`. The principal
    scope is the first conjunct of `Policy.toExpr`; the resource scope is the
    third, and the first two evaluate to booleans on a request of an
    environment (`principal_bool`, `actionScope_eval`).
  * `uidChain_exec_map`: the chain of the groups of a list of keys runs the
    group of the request's UID, if it is a key, and nothing otherwise.
    `uidChain_pinned_exec` gives it for `pinnedGroups`, whose group of a key
    holds the elements with that key.
  * `leaves_uidChain`, `compiles_uidChain`: the chain's leaves are correct and
    compile if those of its groups are.

  Not a `module`, like `Blocks.lean`.
-/
import CedarcSpec.Exec.FullPath
import CedarcSpec.Thm.Pass.Blocks
import CedarcSpec.Thm.Pass.Tree
import CedarcSpec.Thm.Program.Assemble

open Cedarx

namespace Cedarc.Pass
open Cedar.Spec Cedar.Validation Cedar.Thm Cedar.Data
open Cedarc.IR Cedarx.InstrSem Cedarc.Compiler

/-! ### Evaluating `and` -/

theorem and_ff {req : Request} {es : Entities} {a b : Expr}
    (ha : evaluate a req es = .ok (.prim (.bool false))) :
    evaluate (.and a b) req es = .ok (.prim (.bool false)) := by
  simp [evaluate, ha, Result.as, Coe.coe, Value.asBool]

theorem and_tt {req : Request} {es : Entities} {a b : Expr}
    (ha : evaluate a req es = .ok (.prim (.bool true)))
    (hb : evaluate b req es = .ok (.prim (.bool false))) :
    evaluate (.and a b) req es = .ok (.prim (.bool false)) := by
  simp [evaluate, ha, hb, Result.as, Coe.coe, Value.asBool, bind, Except.bind, pure, Except.pure]

theorem principal_bool (p : Policy) (req : Request) (es : Entities) :
    ∃ b, evaluate p.principalScope.toExpr req es = .ok (.prim (.bool b)) := by
  obtain ⟨b, hb⟩ := scope_bool p.principalScope.scope .principal req es ⟨req.principal, by simp [evaluate]⟩
  exact ⟨b, by cases hp : p.principalScope; simp_all [PrincipalScope.toExpr, PrincipalScope.scope]⟩

theorem pinVars_ok : ∀ v ∈ pinVars, v = .principal ∨ v = .resource := by decide

/-! ### A pinned policy on a request of another UID -/

/-- The scope `v == k` evaluates to `false` on a request whose `v` is not `k`. -/
theorem eq_scope_false {req : Request} {es : Entities} {v : Var} {u k : EntityUID}
    (hu : evaluate (.var v) req es = .ok (.prim (.entityUID u))) (hne : k ≠ u) :
    evaluate (Scope.eq k |>.toExpr v) req es = .ok (.prim (.bool false)) := by
  have : (Value.prim (.entityUID u) == Value.prim (.entityUID k)) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, Value.prim.injEq, Prim.entityUID.injEq]
    exact fun h => hne h.symm
  simp [Scope.toExpr, Var.eqEntityUID, evaluate, hu, apply₂, this, bind, Except.bind]

theorem pinOf_principal {p : Policy} {k : EntityUID} (h : pinOf .principal p = some k) :
    p.principalScope = .principalScope (.eq k) := by
  obtain ⟨s, hs⟩ : ∃ s, p.principalScope = .principalScope s := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, p.resourceScope = .resourceScope r := ⟨_, rfl⟩
  rw [hs]
  simp only [pinOf, hs, hr] at h
  cases s <;> simp_all

theorem pinOf_resource {p : Policy} {k : EntityUID} (h : pinOf .resource p = some k) :
    p.resourceScope = .resourceScope (.eq k) := by
  obtain ⟨s, hs⟩ : ∃ s, p.principalScope = .principalScope s := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, p.resourceScope = .resourceScope r := ⟨_, rfl⟩
  rw [hr]
  simp only [pinOf, hs, hr] at h
  cases r <;> simp_all

/-- A policy whose scope on the principal or the resource is `== k` evaluates
    to `false`, with no error, on a request of an environment whose principal
    or resource is another UID. -/
theorem eval_pinned_false {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) {v : Var}
    (hv : v = .principal ∨ v = .resource) {p : Policy} {k u : EntityUID}
    (hp : pinOf v p = some k) (hu : entityVar req v = some u) (hne : k ≠ u) :
    evaluate p.toExpr req es = .ok (.prim (.bool false)) := by
  rw [show p.toExpr = .and p.principalScope.toExpr (.and p.actionScope.toExpr
    (.and p.resourceScope.toExpr p.condition.toExpr)) from rfl]
  rcases hv with rfl | rfl
  · simp only [entityVar, varUid, Option.some.injEq] at hu
    subst hu
    refine and_ff ?_
    rw [pinOf_principal hp]
    exact eq_scope_false (v := .principal) (by simp [evaluate]) hne
  · simp only [entityVar, varUid, Option.some.injEq] at hu
    subst hu
    have hr : evaluate p.resourceScope.toExpr req es = .ok (.prim (.bool false)) := by
      rw [pinOf_resource hp]
      exact eq_scope_false (v := .resource) (by simp [evaluate]) hne
    obtain ⟨bp, hpb⟩ := principal_bool p req es
    have ha := actionScope_eval henv p.actionScope
    cases bp
    · exact and_ff hpb
    · refine and_tt hpb ?_
      cases hb : actionHolds env.acts req.action p.actionScope
      · rw [hb] at ha; exact and_ff ha
      · rw [hb] at ha; exact and_tt ha (and_ff hr)

/-- The status of a pinned policy on a request of another UID is `0`. -/
theorem stat_pinned {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) {v : Var}
    (hv : v = .principal ∨ v = .resource) {p : Policy} {k u : EntityUID}
    (hp : pinOf v p = some k) (hu : entityVar req v = some u) (hne : k ≠ u) :
    stat p.toExpr req es = 0 :=
  stat_false (eval_pinned_false henv hv hp hu hne)

end Cedarc.Pass

namespace Cedarc.IR
open Cedar.Spec Cedarx.InstrSem

/-! ### Chains -/

theorem uidChain_exec_map {req : Request} {es : Entities} {v : Var} {u : EntityUID}
    (hu : entityVar req v = some u) (c : EntityUID → Code) :
    ∀ (ks : List EntityUID) (t : Bool) (f : Frame),
      (uidChain v (ks.map fun k => (k, c k))).exec req es t f =
        if u ∈ ks then (c u).exec req es t f else .ok f
  | [], t, f => by simp [uidChain, Code.exec]
  | k :: ks, t, f => by
    simp only [List.map_cons, uidChain, Code.exec, hu, List.contains_cons, List.contains_nil,
      Bool.or_false, beq_iff_eq]
    by_cases hk : k = u
    · subst hk; simp
    · have hk' : (k == u) = false := by simpa using hk
      simp only [uidChain_exec_map hu c ks t f, List.mem_cons]
      simp [Ne.symm hk]

/-- The chain of `pinnedGroups` runs the code of the elements pinned to the
    request's UID: `g` of them if there are any, and `g []` (which does
    nothing) if not. -/
theorem uidChain_pinned_exec {α : Type} {req : Request} {es : Entities} {v : Var} {u : EntityUID}
    (hu : entityVar req v = some u) (key : α → Option EntityUID) (xs : List α)
    (g : List α → Code) (hg : ∀ t f, (g []).exec req es t f = .ok f) (t : Bool) (f : Frame) :
    (uidChain v ((pinnedGroups key xs).map fun p => (p.1, g p.2))).exec req es t f =
      (g (xs.filter fun x => key x == some u)).exec req es t f := by
  have hmap : (pinnedGroups key xs).map (fun p => (p.1, g p.2)) =
      ((xs.filterMap key).eraseDups).map
        (fun k => (k, g (xs.filter fun x => key x == some k))) := by
    simp [pinnedGroups, List.map_map, Function.comp_def]
  rw [hmap, uidChain_exec_map hu (fun k => g (xs.filter fun x => key x == some k))]
  split
  · rfl
  · rename_i hn
    have : xs.filter (fun x => key x == some u) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx hk
      apply hn
      rw [List.mem_eraseDups, List.mem_filterMap]
      exact ⟨x, hx, by simpa using hk⟩
    rw [this, hg]

theorem leaves_uidChain {E : Env} {v : Var} :
    ∀ (gs : List (EntityUID × Code)), (∀ g ∈ gs, LeavesOK E g.2) → LeavesOK E (uidChain v gs)
  | [], _ => trivial
  | (k, c) :: gs, h =>
    ⟨fun _ _ _ => h (k, c) (by simp),
      fun _ _ _ => leaves_uidChain gs (fun g hg => h g (List.mem_cons_of_mem _ hg))⟩

theorem compiles_uidChain {v : Var} :
    ∀ (gs : List (EntityUID × Code)), (∀ g ∈ gs, LeavesCompile g.2) → LeavesCompile (uidChain v gs)
  | [], _ => trivial
  | (k, c) :: gs, h =>
    ⟨h (k, c) (by simp), compiles_uidChain gs (fun g hg => h g (List.mem_cons_of_mem _ hg))⟩

theorem leaves_seqs_all {E : Env} :
    ∀ (cs : List Code), (∀ c ∈ cs, LeavesOK E c) → LeavesOK E (seqs cs)
  | [], _ => trivial
  | c :: cs, h => ⟨h c (by simp), leaves_seqs_all cs (fun x hx => h x (by simp [hx]))⟩

theorem compiles_seqs_all :
    ∀ (cs : List Code), (∀ c ∈ cs, LeavesCompile c) → LeavesCompile (seqs cs)
  | [], _ => trivial
  | c :: cs, h => ⟨h c (by simp), compiles_seqs_all cs (fun x hx => h x (by simp [hx]))⟩

end Cedarc.IR

namespace Cedarc.Pass
open Cedar.Spec Cedarc.IR Cedarx.InstrSem

theorem leaves_indexTree {α : Type} {E : Env} {blkIn : List EntityUID → α → Code} {blk : α → Code}
    (pol : α → Policy) (envs : List Cedar.Validation.TypeEnv) :
    ∀ (vs : List Var) (L : List α), (∀ it ∈ L, LeavesOK E (blk it)) →
      LeavesOK E (lowerTree blkIn blk (indexTree pol envs vs L))
  | [], L, h => by
    rw [indexTree, lowerTree_leaf]
    exact leaves_seqs_all _ fun c hc => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc; exact h it hit
  | v :: vs, L, h => by
    simp only [indexTree]
    split
    · rw [lowerTree_uid]
      refine ⟨leaves_indexTree pol envs vs _ fun it hit => h it (List.mem_filter.1 hit).1, ?_⟩
      refine leaves_uidChain _ fun g hg => ?_
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
      obtain ⟨g'', hg'', rfl⟩ := List.mem_map.1 hg'
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hg''
      simp only [lowerTree_leaf]
      refine leaves_seqs_all _ fun c hc => ?_
      obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc
      exact h it (List.mem_filter.1 hit).1
    · exact leaves_indexTree pol envs vs L h

theorem compiles_indexTree {α : Type} {blkIn : List EntityUID → α → Code} {blk : α → Code}
    (pol : α → Policy) (envs : List Cedar.Validation.TypeEnv) :
    ∀ (vs : List Var) (L : List α), (∀ it ∈ L, LeavesCompile (blk it)) →
      LeavesCompile (lowerTree blkIn blk (indexTree pol envs vs L))
  | [], L, h => by
    rw [indexTree, lowerTree_leaf]
    exact compiles_seqs_all _ fun c hc => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc; exact h it hit
  | v :: vs, L, h => by
    simp only [indexTree]
    split
    · rw [lowerTree_uid]
      refine ⟨compiles_indexTree pol envs vs _ fun it hit => h it (List.mem_filter.1 hit).1, ?_⟩
      refine compiles_uidChain _ fun g hg => ?_
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
      obtain ⟨g'', hg'', rfl⟩ := List.mem_map.1 hg'
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hg''
      simp only [lowerTree_leaf]
      refine compiles_seqs_all _ fun c hc => ?_
      obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc
      exact h it (List.mem_filter.1 hit).1
    · exact compiles_indexTree pol envs vs L h

/-- A `uid` node whose groups are leaves is not changed by `dropEmpty`: a leaf is not a `seq`. -/
theorem dropEmptyGroups_leaf {α : Type} (envs : List Cedar.Validation.TypeEnv) :
    ∀ gs : List (EntityUID × List α),
      dropEmptyGroups (gs.map fun g => (g.1, Tree.leaf envs g.2)) =
        gs.map fun g => (g.1, Tree.leaf envs g.2)
  | [] => rfl
  | g :: gs => by simp [dropEmptyGroups, dropEmpty, dropEmptyGroups_leaf envs gs]

/-- A tree of `indexTree` has no `seq`, so the level 2 pass `dropEmpty` leaves it as it is.
    The compiler's phase (`phaseTree`) is therefore `indexTree`, as a tree. -/
theorem dropEmpty_indexTree {α : Type} (pol : α → Policy) (envs : List Cedar.Validation.TypeEnv) :
    ∀ (vs : List Var) (L : List α), dropEmpty (indexTree pol envs vs L) = indexTree pol envs vs L
  | [], L => by simp [indexTree, dropEmpty]
  | v :: vs, L => by
    simp only [indexTree]
    split
    · simp only [dropEmpty, dropEmptyGroups_leaf, dropEmpty_indexTree pol envs vs]
    · exact dropEmpty_indexTree pol envs vs L

theorem phaseTree_eq {α : Type} (pol : α → Policy) (envs : List Cedar.Validation.TypeEnv)
    (vs : List Var) (L : List α) : phaseTree pol envs vs L = indexTree pol envs vs L :=
  dropEmpty_indexTree pol envs vs L

end Cedarc.Pass
