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
  CedarcSpec.Thm.Pass.Blocks — what the pieces of code of the passes
  compute (`Exec/FullPath.lean`), by `Code.exec`.

  * `ItemOK`: the condition of the policy evaluates to a boolean or to an error
    other than `typeError`. The validator gives it (`Thm/Authorization/`).
  * `scopeOnly_bool`: a policy that is its scope evaluates to a boolean.
  * `needsHandler_bool`: a policy that is its scope (`needsHandler`) evaluates to a
    boolean. `ItemSafe`: so does a policy whose typing is safe (`safeAnns`), on a request
    of an environment of the typing. `noHandler_bool`: a block without an error handler
    evaluates its policy to a boolean. `block_exec`, `fullBlock_exec`: the block of policy `k` stores its
    status in slot `k`, with or without a handler.
  * `stopRes`: the slots after a satisfied policy ends the decision program
    (`Thm/Pass/Decision.lean`).
  * `seqs_ok`, `seqs_halt`: running a list of codes.
  * `actionScope_eval`: on a request of an environment, an action scope
    evaluates to `actionHolds`, its value from the environment's action
    hierarchy (`action_type_in_eq_action_inₑ`). `stat_not_mayHold`: a policy
    whose scope cannot hold for the request's action has status `0`. This is
    what makes `dispatch` exact.
  * `dispatchIn_exec` (and `_leaves`, `compiles_`): the dispatch of
    `Exec/IR.lean` runs the branch of a class that holds the request's action,
    for any classes. `groupByKey_cover`, `largestLast_perm`: the passes that
    choose the classes keep every action.

  Not a `module`: it unfolds Cedar's definitions of policy scopes.
-/
import CedarcSpec.Exec.FullPath
import CedarcSpec.Thm.Pass.Peel
import CedarcSpec.Semantics.IRSem
import CedarcSpec.Thm.Program.Assemble
import Cedar.Thm.Validation.Typechecker.BinaryApp.Mem

open Cedarx

namespace Cedarc.Pass
open Cedar.Spec Cedar.Validation Cedar.Thm Cedar.Data
open Cedarc.IR Cedarx.InstrSem Cedarc.Compiler

/-- The condition of the item's policy evaluates to a boolean or to an error
    other than `typeError`. -/
def ItemOK (req : Request) (es : Entities) (it : Item) : Prop :=
  (∀ v, evaluate it.2.1.toExpr req es = .ok v → ∃ b, v = .prim (.bool b)) ∧
  (∀ e, evaluate it.2.1.toExpr req es = .error e → e ≠ .typeError)

/-- The policy of the item evaluates to a boolean. -/
def EvalsBool (req : Request) (es : Entities) (it : Item) : Prop :=
  ∃ b, evaluate it.2.1.toExpr req es = .ok (.prim (.bool b))

/-- The facts a block needs about the typing of its item on a request. Where the typing is safe
    (`safeAnns`), its policy evaluates to a boolean: for its typing over all the environments, and
    for its typing over the environments of a class of actions that holds the request's action
    (`classTyping`). The typings are valid on the request (`Valid`, `Thm/Pass/Peel.lean`): the
    block evaluates the leading conjuncts that are safe before its error handler. The validator
    gives it all (`Thm/Authorization/`). -/
structure ItemSafe (envs : List TypeEnv) (req : Request) (es : Entities) (it : Item) : Prop where
  whole : safeAnns it.2.2 = true → EvalsBool req es it
  cls : ∀ us, req.action ∈ us → safeAnns (classTyping envs us it.2.2) = true → EvalsBool req es it
  valid : Valid req es it.2.1.toExpr it.2.2
  validCls : ∀ us, req.action ∈ us → Valid req es it.2.1.toExpr (classTyping envs us it.2.2)

/-! ### Scopes -/

theorem scope_bool (s : Scope) (v : Var) (req : Request) (es : Entities)
    (hv : ∃ u, evaluate (.var v) req es = .ok (.prim (.entityUID u))) :
    ∃ b, evaluate (s.toExpr v) req es = .ok (.prim (.bool b)) := by
  obtain ⟨u, hu⟩ := hv
  cases s <;> simp only [Scope.toExpr, Var.eqEntityUID, Var.inEntityUID, Var.isEntityType]
  · exact ⟨true, by simp [evaluate]⟩
  · simp only [evaluate, hu, bind, Except.bind, apply₂]; exact ⟨_, rfl⟩
  · simp only [evaluate, hu, bind, Except.bind, apply₂]; exact ⟨_, rfl⟩
  · simp only [evaluate, hu, bind, Except.bind, apply₁]; exact ⟨_, rfl⟩
  · simp only [evaluate, hu, bind, Except.bind, apply₁, apply₂, Result.as, Coe.coe,
      Value.asBool, pure, Except.pure]
    split <;> exact ⟨_, rfl⟩

/-! ### Action scopes, from the action hierarchy -/

/-- A policy that evaluates to `false` has status `0` and is not satisfied. -/
theorem stat_false {x : Expr} {req : Request} {es : Entities}
    (h : evaluate x req es = .ok (.prim (.bool false))) : stat x req es = 0 := by
  simp [stat, h]

theorem mapM_asEntityUID : ∀ (l : List Value), (∀ x ∈ l, ∃ u, x = .prim (.entityUID u)) →
    ∃ ys, l.mapM Value.asEntityUID = .ok ys ∧ ∀ y, y ∈ ys ↔ Value.prim (.entityUID y) ∈ l
  | [], _ => ⟨[], rfl, by simp⟩
  | x :: l, h => by
    obtain ⟨u, rfl⟩ := h x (by simp)
    obtain ⟨ys, h₁, h₂⟩ := mapM_asEntityUID l (fun x hx => h x (by simp [hx]))
    refine ⟨u :: ys, ?_, fun y => ?_⟩
    · simp [List.mapM_cons, Value.asEntityUID, h₁, bind, Except.bind, pure, Except.pure]
    · simp [h₂, eq_comm]

theorem mapM₁_lits (us : List EntityUID) (req : Request) (es : Entities) :
    (us.map fun e => Expr.lit (.entityUID e)).mapM₁ (fun x => evaluate x.val req es) =
      .ok (us.map fun u => Value.prim (.entityUID u)) := by
  rw [List.mapM₁_eq_mapM (fun x => evaluate x req es)]
  induction us with
  | nil => rfl
  | cons u us ih => simp [List.mapM_cons, evaluate, ih, bind, Except.bind, pure, Except.pure]

theorem actionScope_eval {env : TypeEnv} {req : Request} {es : Entities}
    (henv : InstanceOfWellFormedEnvironment req es env) (s : ActionScope) :
    evaluate s.toExpr req es = .ok (.prim (.bool (actionHolds env.acts req.action s))) := by
  have hreq : req.action = env.reqty.action := henv.2.1.2.1
  have hc : env.acts.contains req.action := hreq ▸ (wf_env_implies_wf_request henv.1).2.1
  have hin := fun u => action_type_in_eq_action_inₑ req.action u henv hc
  cases s with
  | actionScope s =>
    cases s with
    | eq u =>
      by_cases h : req.action = u <;>
        simp [ActionScope.toExpr, Scope.toExpr, actionHolds, scopeHolds, Var.eqEntityUID, evaluate, apply₂, h]
      rw [Bool.eq_iff_iff]; simp [h]
    | isMem ety u =>
      cases hb : (ety == req.action.ty) <;>
        simp_all [ActionScope.toExpr, Scope.toExpr, actionHolds, scopeHolds, Var.isEntityType,
          Var.inEntityUID, evaluate, apply₁, apply₂, Result.as, Coe.coe, Value.asBool, bind, Except.bind]
      rfl
    | _ =>
      simp [ActionScope.toExpr, Scope.toExpr, actionHolds, scopeHolds,
        Var.inEntityUID, Var.isEntityType, evaluate, apply₁, apply₂, hin]
  | actionInAny us =>
    have hall : ∀ x ∈ (Set.make (us.map fun u => Value.prim (.entityUID u))).elts,
        ∃ u, x = .prim (.entityUID u) := by
      intro x hx
      have := (Set.mem_make x _).1 hx
      simp only [List.mem_map] at this
      obtain ⟨u, -, rfl⟩ := this
      exact ⟨u, rfl⟩
    obtain ⟨ys, h₁, h₂⟩ := mapM_asEntityUID _ hall
    simp only [ActionScope.toExpr, actionHolds, evaluate, mapM₁_lits, bind, Except.bind]
    simp only [apply₂, inₛ, Set.mapOrErr, h₁, bind, Except.bind]
    simp only [Set.any_make, hin]
    congr 1
    congr 1
    congr 1
    have h₃ : ∀ y, y ∈ ys ↔ y ∈ us := fun y => by
      rw [h₂]; exact (Set.mem_make _ _).trans (by simp)
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, h₃]

/-- A policy whose action scope does not hold evaluates to `false`. -/
theorem toExpr_action_false {p : Policy} {req : Request} {es : Entities}
    (hact : evaluate p.actionScope.toExpr req es = .ok (.prim (.bool false))) :
    evaluate p.toExpr req es = .ok (.prim (.bool false)) := by
  obtain ⟨b, hb⟩ := scope_bool p.principalScope.scope .principal req es ⟨req.principal, by simp [evaluate]⟩
  have hb' : evaluate p.principalScope.toExpr req es = .ok (.prim (.bool b)) := by
    cases hp : p.principalScope; simp_all [PrincipalScope.toExpr, PrincipalScope.scope]
  unfold Policy.toExpr
  cases b
  · simp [evaluate, hb', Result.as, Coe.coe, Value.asBool, bind, Except.bind]
  · simp [evaluate, hb', hact, Result.as, Coe.coe, Value.asBool, bind, Except.bind]; rfl

/-- An item whose action scope cannot hold for the request's action, in any
    environment of that action, has status `0`. -/
theorem stat_not_mayHold {envs : List TypeEnv} {env : TypeEnv} {req : Request} {es : Entities}
    {it : Item} (hmem : env ∈ envs) (henv : InstanceOfWellFormedEnvironment req es env)
    (h : mayHold envs req.action it = false) : stat it.2.1.toExpr req es = 0 := by
  have hreq : req.action = env.reqty.action := henv.2.1.2.1
  have hf : actionHolds env.acts req.action it.2.1.actionScope = false := by
    simp only [mayHold, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and] at h
    simpa using h env hmem hreq.symm
  apply stat_false
  apply toExpr_action_false
  rw [actionScope_eval henv, hf]

/-- Where the action scope holds, the policy without it evaluates as the
    policy. -/
theorem toExpr_dropAction {p : Policy} {req : Request} {es : Entities}
    (h : evaluate p.actionScope.toExpr req es = .ok (.prim (.bool true))) :
    evaluate (dropAction p).toExpr req es = evaluate p.toExpr req es := by
  have hin : ∀ y, evaluate (.and (.lit (.bool true)) y) req es =
      evaluate (.and p.actionScope.toExpr y) req es := fun y => by
    simp only [evaluate, h]
  have key : ∀ P X X' : Expr, evaluate X req es = evaluate X' req es →
      evaluate (.and P X) req es = evaluate (.and P X') req es := by
    intro P X X' hX; simp only [evaluate]; rw [hX]
  simp only [Policy.toExpr, dropAction, ActionScope.toExpr, Scope.toExpr]
  exact key _ _ _ (hin _)

/-- A policy that is its scope (`scopeOnly`) evaluates to a boolean. -/
theorem scopeOnly_bool {p : Policy} {req : Request} {es : Entities} (h : scopeOnly p = true) :
    ∃ b, evaluate p.toExpr req es = .ok (.prim (.bool b)) := by
  simp only [scopeOnly, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨hc, ha⟩ := h
  obtain ⟨bp, hp⟩ := scope_bool p.principalScope.scope .principal req es ⟨req.principal, by simp [evaluate]⟩
  obtain ⟨br, hr⟩ := scope_bool p.resourceScope.scope .resource req es ⟨req.resource, by simp [evaluate]⟩
  have hp' : evaluate p.principalScope.toExpr req es = .ok (.prim (.bool bp)) := by
    cases hps : p.principalScope; simp_all [PrincipalScope.toExpr, PrincipalScope.scope]
  have hr' : evaluate p.resourceScope.toExpr req es = .ok (.prim (.bool br)) := by
    cases hrs : p.resourceScope; simp_all [ResourceScope.toExpr, ResourceScope.scope]
  obtain ⟨ba, ha'⟩ : ∃ b, evaluate p.actionScope.toExpr req es = .ok (.prim (.bool b)) := by
    cases has : p.actionScope with
    | actionScope s =>
      obtain ⟨b, hb⟩ := scope_bool s .action req es ⟨req.action, by simp [evaluate]⟩
      exact ⟨b, by simpa [ActionScope.toExpr] using hb⟩
    | actionInAny _ => simp [has] at ha
  have hcond : evaluate p.condition.toExpr req es = .ok (.prim (.bool true)) := by
    simp [hc, Conditions.toExpr, evaluate]
  refine ⟨bp && (ba && br), ?_⟩
  unfold Policy.toExpr
  cases bp <;> cases ba <;> cases br <;>
    simp [evaluate, hp', ha', hr', hcond, Result.as, Coe.coe, Value.asBool, bind, Except.bind] <;> rfl

/-! ### Blocks -/

/-- The decision of `needsHandler`: where it says no handler, the policy evaluates to a
    boolean. If the dispatch decided the action scope (`decided`), the scope holds, and
    the policy without it evaluates as the policy (`toExpr_dropAction`). A change to
    the decision (`needsHandler`, `Exec/Structure.lean`) is a change to this lemma. -/
theorem needsHandler_bool {decided : Bool} {p : Policy} {req : Request} {es : Entities}
    (hd : decided = true → evaluate p.actionScope.toExpr req es = .ok (.prim (.bool true)))
    (h : needsHandler decided p = false) :
    ∃ b, evaluate p.toExpr req es = .ok (.prim (.bool b)) := by
  cases decided
  · exact scopeOnly_bool (p := p) (by simpa [needsHandler] using h)
  · obtain ⟨b, hb⟩ := scopeOnly_bool (p := dropAction p) (es := es) (req := req)
      (by simpa [needsHandler] using h)
    rw [toExpr_dropAction (hd rfl)] at hb
    exact ⟨b, hb⟩

/-- A block has no error handler (`block`) if the policy is its scope (`needsHandler`) or its
    typing is safe (`safeAnns`); then the policy evaluates to a boolean. -/
theorem noHandler_bool {decided : Bool} {p : Policy} {m : Merged.MTypedExpr} {req : Request}
    {es : Entities}
    (hd : decided = true → evaluate p.actionScope.toExpr req es = .ok (.prim (.bool true)))
    (hsafe : safeAnns m = true → ∃ b, evaluate p.toExpr req es = .ok (.prim (.bool b)))
    (h : (needsHandler decided p && !safeAnns m) = false) :
    ∃ b, evaluate p.toExpr req es = .ok (.prim (.bool b)) := by
  cases hn : needsHandler decided p
  · exact needsHandler_bool hd hn
  · rw [hn] at h
    exact hsafe (by simpa using h)

/-- Setting a slot that holds `0` to `0` changes nothing. -/
theorem set_zero {r : Array UInt8} {k : Nat} (hk : k < r.size) (h : r[k]! = 0) : r.set! k 0 = r := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    by_cases hi : i = k
    · subst hi; simp [getElem!_pos r i hk] at h; simp [h]
    · have h3 := Array.getElem!_set!_ne r k i 0 (Ne.symm hi)
      rw [getElem!_pos (r.set! k 0) i h₁, getElem!_pos r i h₂] at h3
      exact h3

/-- The block of `it` with the typing `m` stores the status of its policy in slot `it.1`
    and leaves the stack, if the policy evaluates to a boolean or to an error other than
    `typeError`, and to a boolean where there is no handler. If the slot holds `0` or the
    status, so the block may leave it as it is where a leading conjunct that cannot raise an error
    is `false` (`peel`). -/
theorem block_exec {req : Request} {es : Entities} {decided : Bool} {it : Item}
    {m : Merged.MTypedExpr}
    (hok : (∀ v, evaluate it.2.1.toExpr req es = .ok v → ∃ b, v = .prim (.bool b)) ∧
      (∀ e, evaluate it.2.1.toExpr req es = .error e → e ≠ .typeError))
    (hs : (needsHandler decided it.2.1 && !safeAnns m) = false →
      ∃ b, evaluate it.2.1.toExpr req es = .ok (.prim (.bool b)))
    (hv : Valid req es it.2.1.toExpr m)
    (f : Frame) (hk : it.1 < f.res.size)
    (hz : f.res[it.1]! = 0 ∨ f.res[it.1]! = stat it.2.1.toExpr req es) :
    ∃ err, (block decided it m).exec req es false f =
      .ok { stack := f.stack, res := f.res.set! it.1 (stat it.2.1.toExpr req es), err } := by
  obtain ⟨k, p, m'⟩ := it
  simp only at hok hs hk hv hz ⊢
  have hu := hv.untyped
  by_cases hq : (needsHandler decided p && !safeAnns m) = true
  · simp only [block, hq, ↓reduceIte]
    have htail : (handledRes k m).exec req es false f =
        .ok { stack := f.stack, res := f.res.set! k (stat p.toExpr req es),
              err := match evaluate p.toExpr req es with
                | .error e => errStatus e
                | _ => f.err } := by
      cases hx : evaluate p.toExpr req es with
      | ok v =>
        obtain ⟨b, rfl⟩ := hok.1 v hx
        simp [handledRes, Code.exec, Frame.push, erase, hk, stat, hx, hu]
        cases b <;> rfl
      | error e =>
        have hne := hok.2 e hx
        cases e <;> simp_all [handledRes, Code.exec, stat]
    rcases peel_exec (tail := handledRes k) (req := req) (es := es)
      (fun ml mr a f hl hl' => by
        simp [handledRes, Code.exec, Merged.MTypedExpr.untyped, eval_and_of_true hl hl'])
      p.toExpr m f hv hok with h | ⟨h1, h2⟩
    · exact ⟨_, h.trans htail⟩
    · have h0 : stat p.toExpr req es = 0 := stat_false h1
      have hz0 : f.res[k]! = 0 := by rcases hz with h | h <;> simp_all
      refine ⟨f.err, ?_⟩
      rw [h2, h0, set_zero hk hz0]
  · have hq' : (needsHandler decided p && !safeAnns m) = false := by simpa using hq
    obtain ⟨b, hx⟩ := hs hq'
    refine ⟨f.err, ?_⟩
    simp [block, hq', Code.exec, hx, Frame.push, erase, hk, stat, hu]
    cases b <;> rfl

/-- The full block of policy `k` stores its status in slot `k` and leaves the
    stack. -/
theorem fullBlock_exec {envs : List TypeEnv} {req : Request} {es : Entities} {it : Item}
    (hok : ItemOK req es it) (hsafe : ItemSafe envs req es it)
    (f : Frame) (hk : it.1 < f.res.size)
    (hz : f.res[it.1]! = 0 ∨ f.res[it.1]! = stat it.2.1.toExpr req es) :
    ∃ err, (fullBlock it).exec req es false f =
      .ok { stack := f.stack, res := f.res.set! it.1 (stat it.2.1.toExpr req es), err } :=
  block_exec (decided := false) hok
    (fun hs => noHandler_bool (by simp) hsafe.whole hs) hsafe.valid f hk hz

/-- The status the decision block leaves: `1` if the policy is a satisfied
    permit, the slots as they were if it is a satisfied forbid. -/
def stopRes (allow : Bool) (r : Array UInt8) : Array UInt8 :=
  if allow then r.set! 0 1 else r

/-! ### Sequences -/

theorem seqs_cons_exec {req : Request} {es : Entities} {t : Bool} {c : Code} {cs : List Code}
    {f : Frame} :
    (seqs (c :: cs)).exec req es t f =
      match c.exec req es t f with
      | .ok f' => (seqs cs).exec req es t f'
      | .error x => .error x := by
  simp only [seqs, Code.exec]
  rfl

theorem seqs_nil_exec {req : Request} {es : Entities} {t : Bool} {f : Frame} :
    (seqs []).exec req es t f = .ok f := by
  simp [seqs, Code.exec]

end Cedarc.Pass
namespace Cedarc.IR
open Cedar.Spec Cedarx.InstrSem Cedarc.Compiler

/-! ### Dispatch on classes of actions -/

theorem dispatchIn_exec {req : Request} {es : Entities} :
    ∀ (bs : List (List EntityUID × Code)), (∃ g ∈ bs, req.action ∈ g.1) →
      ∃ g ∈ bs, req.action ∈ g.1 ∧ ∀ t f, (dispatchIn bs).exec req es t f = g.2.exec req es t f
  | [], ⟨_, h, _⟩ => by simp at h
  | [(us, c)], ⟨g, hg, hu⟩ => by
    simp only [List.mem_singleton] at hg
    subst hg
    exact ⟨(us, c), by simp, hu, fun _ _ => rfl⟩
  | (us, c) :: b :: rest, ⟨g, hg, hu⟩ => by
    by_cases ha : req.action ∈ us
    · exact ⟨(us, c), by simp, ha, fun t f => by simp [dispatchIn, Code.exec, entityVar, varUid, ha]⟩
    · have h' : ∃ g ∈ b :: rest, req.action ∈ g.1 := by
        rcases List.mem_cons.1 hg with rfl | hg
        · exact absurd hu ha
        · exact ⟨g, hg, hu⟩
      obtain ⟨g', hg', hu', hx⟩ := dispatchIn_exec (b :: rest) h'
      refine ⟨g', List.mem_cons_of_mem _ hg', hu', fun t f => ?_⟩
      have hb : us.contains req.action = false := by simpa using ha
      simp only [dispatchIn, Code.exec, entityVar, varUid, hb, Bool.false_eq_true, ↓reduceIte]
      exact hx t f

theorem dispatchIn_leaves {E : Env} :
    ∀ (bs : List (List EntityUID × Code)), (∃ g ∈ bs, E.req.action ∈ g.1) →
      (∀ g ∈ bs, E.req.action ∈ g.1 → LeavesOK E g.2) → LeavesOK E (dispatchIn bs)
  | [], _, _ => trivial
  | [(us, c)], ⟨g, hg, hu⟩, hl => by
    simp only [List.mem_singleton] at hg
    subst hg
    exact hl _ (by simp) hu
  | (us, c) :: b :: rest, ⟨g, hg, hu⟩, hl => by
    refine ⟨fun u hu ha => ?_, fun u hu ha => ?_⟩
    · simp only [entityVar, varUid, Option.some.injEq] at hu
      subst hu
      exact hl (us, c) (by simp) ha
    simp only [entityVar, varUid, Option.some.injEq] at hu
    subst hu
    have h' : ∃ g ∈ b :: rest, E.req.action ∈ g.1 := by
      rcases List.mem_cons.1 hg with rfl | hg
      · exact absurd hu ha
      · exact ⟨g, hg, hu⟩
    exact dispatchIn_leaves (b :: rest) h' (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))

theorem dispatchIn_leaves_all {E : Env} :
    ∀ (bs : List (List EntityUID × Code)), (∀ g ∈ bs, LeavesOK E g.2) → LeavesOK E (dispatchIn bs)
  | [], _ => trivial
  | [(us, c)], hl => hl (us, c) (by simp)
  | (us, c) :: b :: rest, hl =>
    ⟨fun _ _ _ => hl (us, c) (by simp),
      fun _ _ _ => dispatchIn_leaves_all (b :: rest) (fun g hg => hl g (List.mem_cons_of_mem _ hg))⟩

theorem compiles_dispatchIn : ∀ (bs : List (List EntityUID × Code)), (∀ g ∈ bs, LeavesCompile g.2) →
    LeavesCompile (dispatchIn bs)
  | [], _ => trivial
  | [(us, c)], h => h (us, c) (by simp)
  | (us, c) :: b :: rest, h =>
    ⟨h (us, c) (by simp), compiles_dispatchIn (b :: rest) (fun g hg => h g (List.mem_cons_of_mem _ hg))⟩

/-! ### The classes keep every action -/

theorem addToClass_cover {α κ : Type} [BEq κ] {k : κ} {x y : α} :
    ∀ (gs : List (κ × List α)), (y = x ∨ ∃ g ∈ gs, y ∈ g.2) → ∃ g ∈ addToClass k x gs, y ∈ g.2
  | [], h => by
    rcases h with rfl | ⟨g, hg, _⟩
    · exact ⟨(k, [y]), by simp [addToClass], by simp⟩
    · simp at hg
  | (k', xs) :: gs, h => by
    unfold addToClass
    split
    · rcases h with rfl | ⟨g, hg, hy⟩
      · exact ⟨(k', xs ++ [y]), by simp, by simp⟩
      · simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact ⟨(k', xs ++ [x]), by simp, by simp [hy]⟩
        · exact ⟨g, by simp [hg], hy⟩
    · rcases h with rfl | ⟨g, hg, hy⟩
      · obtain ⟨g', hg', hy'⟩ := addToClass_cover (k := k) (x := y) (y := y) gs (.inl rfl)
        exact ⟨g', List.mem_cons_of_mem _ hg', hy'⟩
      · simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact ⟨_, by simp, hy⟩
        · obtain ⟨g', hg', hy'⟩ := addToClass_cover (k := k) (x := x) gs (.inr ⟨g, hg, hy⟩)
          exact ⟨g', List.mem_cons_of_mem _ hg', hy'⟩

theorem addToClass_sub {α κ : Type} [BEq κ] {k : κ} {x y : α} :
    ∀ (gs : List (κ × List α)) {g : κ × List α}, g ∈ addToClass k x gs → y ∈ g.2 →
      y = x ∨ ∃ g ∈ gs, y ∈ g.2
  | [], g, hg, hy => by
    simp only [addToClass, List.mem_singleton] at hg
    subst hg
    simp only [List.mem_singleton] at hy
    exact .inl hy
  | (k', xs) :: gs, g, hg, hy => by
    unfold addToClass at hg
    split at hg
    · simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact .inr ⟨(k', xs), by simp, hy⟩
        · exact .inl rfl
      · exact .inr ⟨g, by simp [hg], hy⟩
    · simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact .inr ⟨_, by simp, hy⟩
      · rcases addToClass_sub gs hg hy with h | ⟨g', hg', hy'⟩
        · exact .inl h
        · exact .inr ⟨g', List.mem_cons_of_mem _ hg', hy'⟩

theorem foldl_cover {α κ : Type} [BEq κ] (key : α → κ) {y : α} :
    ∀ (xs : List α) (gs : List (κ × List α)), (y ∈ xs ∨ ∃ g ∈ gs, y ∈ g.2) →
      ∃ g ∈ xs.foldl (fun gs x => addToClass (key x) x gs) gs, y ∈ g.2
  | [], gs, h => by
    rcases h with h | h
    · simp at h
    · exact h
  | x :: xs, gs, h => by
    simp only [List.foldl_cons]
    apply foldl_cover key xs
    rcases h with h | h
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact .inr (addToClass_cover gs (.inl rfl))
      · exact .inl h
    · exact .inr (addToClass_cover gs (.inr h))

theorem foldl_sub {α κ : Type} [BEq κ] (key : α → κ) {y : α} :
    ∀ (xs : List α) (gs : List (κ × List α)) {g : κ × List α},
      g ∈ xs.foldl (fun gs x => addToClass (key x) x gs) gs → y ∈ g.2 →
      y ∈ xs ∨ ∃ g ∈ gs, y ∈ g.2
  | [], gs, g, hg, hy => .inr ⟨g, hg, hy⟩
  | x :: xs, gs, g, hg, hy => by
    simp only [List.foldl_cons] at hg
    rcases foldl_sub key xs _ hg hy with h | ⟨g', hg', hy'⟩
    · exact .inl (List.mem_cons_of_mem _ h)
    · rcases addToClass_sub gs hg' hy' with rfl | h
      · exact .inl (by simp)
      · exact .inr h

/-- Every element of `xs` is in a class. -/
theorem groupByKey_cover {α κ : Type} [BEq κ] (key : α → κ) {xs : List α} {y : α} (h : y ∈ xs) :
    ∃ g ∈ groupByKey key xs, y ∈ g.2 :=
  foldl_cover key xs [] (.inl h)

/-- Every element of a class is in `xs`. -/
theorem groupByKey_sub {α κ : Type} [BEq κ] (key : α → κ) {xs : List α} {g : κ × List α} {y : α}
    (hg : g ∈ groupByKey key xs) (hy : y ∈ g.2) : y ∈ xs := by
  rcases foldl_sub key xs [] hg hy with h | ⟨_, h, _⟩
  · exact h
  · simp at h

theorem largestLast_perm {β : Type} (size : β → Nat) : ∀ (l : List β), (largestLast size l).Perm l
  | [] => by simp [largestLast]
  | [b] => by simp [largestLast]
  | a :: b :: l => by
    rw [largestLast]
    split
    · exact ((largestLast_perm size (a :: l)).cons b).trans (List.Perm.swap a b l)
    · exact (largestLast_perm size (b :: l)).cons a
termination_by l => l.length

end Cedarc.IR

namespace Cedarc.Pass
open Cedar.Spec Cedar.Validation Cedar.Thm Cedar.Data
open Cedarc.IR Cedarx.InstrSem

/-! ### Dispatch on the type of a request variable -/

/-- On a request of `env`, the principal, the action and the resource are
    entities of the types of `env`. -/
theorem entityVar_type {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) {v : Var} (hv : v ≠ .context) :
    ∃ u, entityVar req v = some u ∧ u.ty = varType v env := by
  obtain ⟨-, ⟨⟨hp, -⟩, ha, ⟨hr, -⟩, -⟩, -⟩ := henv
  cases v
  · exact ⟨_, rfl, hp.symm⟩
  · exact ⟨_, rfl, by rw [ha]; rfl⟩
  · exact ⟨_, rfl, hr.symm⟩
  · exact absurd rfl hv

theorem mem_groupsOf {v : Var} {envs : List TypeEnv} {g : EntityType × List TypeEnv}
    (h : g ∈ groupsOf v envs) : g.2 = envs.filter (varType v · == g.1) := by
  have h' := (largestLast_perm _ _).mem_iff.1 h
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 h'
  rfl

theorem groupsOf_cover {v : Var} {envs : List TypeEnv} {env : TypeEnv} (h : env ∈ envs) :
    ∃ g ∈ groupsOf v envs, g.1 = varType v env := by
  refine ⟨(varType v env, envs.filter (varType v · == varType v env)),
    (largestLast_perm _ _).mem_iff.2 (List.mem_map.2 ⟨varType v env, ?_, rfl⟩), rfl⟩
  rw [List.mem_eraseDups]
  exact List.mem_map_of_mem h

theorem typeChain_exec {req : Request} {es : Entities} {v : Var} {u : EntityUID}
    (hu : entityVar req v = some u) :
    ∀ (cs : List (EntityType × Code)), (∃ g ∈ cs, g.1 = u.ty) →
      ∃ g ∈ cs, g.1 = u.ty ∧ ∀ t f, (typeChain v cs).exec req es t f = g.2.exec req es t f
  | [], ⟨_, h, _⟩ => by simp at h
  | [(k, c)], ⟨g, hg, hk⟩ => by
    simp only [List.mem_singleton] at hg
    subst hg
    exact ⟨(k, c), by simp, hk, fun _ _ => rfl⟩
  | (k, c) :: b :: rest, ⟨g, hg, hk⟩ => by
    by_cases hkt : k = u.ty
    · exact ⟨(k, c), by simp, hkt, fun t f => by simp [typeChain, Code.exec, hu, hkt]⟩
    · have h' : ∃ g ∈ b :: rest, g.1 = u.ty := by
        rcases List.mem_cons.1 hg with rfl | hg
        · exact absurd hk hkt
        · exact ⟨g, hg, hk⟩
      obtain ⟨g', hg', hk', hx⟩ := typeChain_exec hu (b :: rest) h'
      refine ⟨g', List.mem_cons_of_mem _ hg', hk', fun t f => ?_⟩
      have hb : (k == u.ty) = false := by simpa using hkt
      simp only [typeChain, Code.exec, hu, hb, Bool.false_eq_true, ↓reduceIte]
      exact hx t f

theorem typeChain_leaves {E : Env} {v : Var} {u : EntityUID} (hu : entityVar E.req v = some u) :
    ∀ (cs : List (EntityType × Code)), (∃ g ∈ cs, g.1 = u.ty) →
      (∀ g ∈ cs, g.1 = u.ty → LeavesOK E g.2) → LeavesOK E (typeChain v cs)
  | [], _, _ => trivial
  | [(k, c)], ⟨g, hg, hk⟩, hl => by
    simp only [List.mem_singleton] at hg
    subst hg
    exact hl _ (by simp) hk
  | (k, c) :: b :: rest, ⟨g, hg, hk⟩, hl => by
    refine ⟨fun u' hu' hku => ?_, fun u' hu' hku => ?_⟩
    · rw [hu] at hu'; cases hu'
      exact hl (k, c) (by simp) hku
    · rw [hu] at hu'; cases hu'
      have h' : ∃ g ∈ b :: rest, g.1 = u.ty := by
        rcases List.mem_cons.1 hg with rfl | hg
        · exact absurd hk hku
        · exact ⟨g, hg, hk⟩
      exact typeChain_leaves hu (b :: rest) h' (fun g hg => hl g (List.mem_cons_of_mem _ hg))

theorem compiles_typeChain {v : Var} :
    ∀ (cs : List (EntityType × Code)), (∀ g ∈ cs, LeavesCompile g.2) →
      LeavesCompile (typeChain v cs)
  | [], _ => trivial
  | [(k, c)], h => h (k, c) (by simp)
  | (k, c) :: b :: rest, h =>
    ⟨h (k, c) (by simp),
      compiles_typeChain (b :: rest) (fun g hg => h g (List.mem_cons_of_mem _ hg))⟩

end Cedarc.Pass
