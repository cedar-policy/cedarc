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

import CedarcProofs.Size.Full.W
import Cedar.Thm.Validation.EnvironmentValidation

/-!
# Typing of a policy whose action scope excludes the action of an environment

The typing of a policy in an environment (`Merged.atype`) types the policy with the action of
the environment substituted for the `action` variable. If the action scope of the policy does
not hold for that action (`actionHolds`), the action scope is typed `false`, and so is the
policy, or its typing is an error.

* `atype_policy_ff`: for an environment whose action schema contains its action, and a policy
  whose action scope does not hold for that action, the root of the typing of the policy is an
  error or is typed `false`.
* `mergedIn_annFF`: for a policy that `mergedIn` types over `envs`, the root annotation of the
  merged typing is typed `false` (`annFF`) at the position of every such environment.
-/

open Cedar.Spec Cedar.Validation

namespace CedarcProofs.TypingFF

open Cedarc Cedarc.Merged Cedarc.Pass

/-- The result is an error, or typed `false`. -/
def EF (r : ResultType) : Prop := ∀ tx c', r = .ok (tx, c') → tx.typeOf = .bool .ff

theorem subst_action (env : TypeEnv) : subst env (.var .action) = .lit (.entityUID env.reqty.action) := by
  simp [subst, substituteAction, mapOnVars]

theorem subst_lit (env : TypeEnv) (p : Prim) : subst env (.lit p) = .lit p := by
  simp [subst, substituteAction, mapOnVars]

theorem atype_action_res (env : TypeEnv) (c : Capabilities) :
    (atype env (.var .action) c).res = typeOfLit (.entityUID env.reqty.action) env := by
  simp only [atype, ATree.res, ATree.ann]

theorem typeOfLit_uid_ok {env : TypeEnv} {u : EntityUID} {tx : TypedExpr} {c : Capabilities}
    (h : typeOfLit (.entityUID u) env = .ok (tx, c)) : tx.typeOf = .entity u.ty := by
  simp only [typeOfLit] at h
  split at h
  · simp only [Function.comp_apply, ok, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  · simp [err] at h

theorem atype_set_typeOf {env : TypeEnv} {xs : List Expr} {c : Capabilities} {tx : TypedExpr}
    {c' : Capabilities} (h : (atype env (.set xs) c).res = .ok (tx, c')) :
    ∃ t, tx.typeOf = .set t := by
  simp only [atype, ATree.res, ATree.ann] at h
  revert h
  generalize (List.mapM _ (atypeList env xs c) : Except TypeError (List TypedExpr)) = m
  intro h
  cases m with
  | error e => simp [bind, Except.bind] at h
  | ok tys =>
    simp only [bind, Except.bind] at h
    unfold typeOfSet at h
    split at h
    · simp [err] at h
    · split at h
      · simp only [ok, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨_, rfl⟩
      · simp [err] at h

theorem and_left {env : TypeEnv} {x1 x2 : Expr} {c : Capabilities}
    (h : EF (atype env x1 c).res) : EF (atype env (.and x1 x2) c).res := by
  intro tx c' hr
  simp only [atype] at hr
  split at hr
  · simp [ATree.res, ATree.ann] at hr
  · rename_i ty1 c1 h1
    have hff := h ty1 c1 h1
    simp only [ATree.res, ATree.ann, hff, typeOfAnd] at hr
    simp only [ok, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -⟩ := hr
    exact hff

theorem res_node (r : ResultType) (ks : List ATree) : ATree.res (.node (some r) ks) = r := rfl

theorem and_right {env : TypeEnv} {x1 x2 : Expr} {c : Capabilities}
    (h : ∀ c, EF (atype env x2 c).res) : EF (atype env (.and x1 x2) c).res := by
  intro tx c' hr
  simp only [atype] at hr
  split at hr
  · simp [ATree.res, ATree.ann] at hr
  · rename_i ty1 c1 h1
    rw [res_node] at hr
    unfold typeOfAnd at hr
    split at hr
    · rename_i hf
      simp only [ok, Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      exact hf
    · rename_i bty hbty hf
      have hf' : ty1.typeOf = .bool bty := hf
      have h2 := h (c ∪ c1)
      cases bty with
      | ff => exact absurd rfl hbty
      | tt | anyBool =>
        simp only [hf'] at hr
        revert hr h2
        generalize (atype env x2 (c ∪ c1)).res = R
        intro h2 hr
        cases R with
        | error e => simp [bind, Except.bind] at hr
        | ok r2 =>
          obtain ⟨ty2, c2⟩ := r2
          have hff := h2 ty2 c2 rfl
          simp only [bind, Except.bind, hff, ok, Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, -⟩ := hr
          rfl
    · simp [err] at hr

/-- The typing of `action == u`, `action in u` or `action is T` in an environment whose action
    `a` is not `u`, not a descendent of `u`, or not of type `T`. -/
theorem atype_scope_ff_basic {env : TypeEnv} (hA : env.acts.contains env.reqty.action = true)
    (s : Scope) (h : scopeHolds env.acts env.reqty.action s = false) (c : Capabilities)
    (hs : ∀ e u, s ≠ .isMem e u) :
    EF (atype env (s.toExpr .action) c).res := by
  intro tx c' hr
  cases s with
  | any => simp [scopeHolds] at h
  | eq u =>
    simp only [Scope.toExpr, Var.eqEntityUID, atype, ATree.res, ATree.ann, subst_action,
      subst_lit] at hr
    simp only [scopeHolds] at h
    cases h1 : typeOfLit (.entityUID env.reqty.action) env with
    | error e => rw [h1] at hr; simp [bind, Except.bind] at hr
    | ok r1 =>
      rw [h1] at hr
      cases h2 : typeOfLit (.entityUID u) env with
      | error e => rw [h2] at hr; simp [bind, Except.bind] at hr
      | ok r2 =>
        rw [h2] at hr
        simp only [bind, Except.bind, typeOfBinaryApp, typeOfEq] at hr
        have hne : (Prim.entityUID env.reqty.action == Prim.entityUID u) = false := by
          simpa using h
        rw [hne] at hr
        simp only [Function.comp_apply, ok, Except.ok.injEq, Prod.mk.injEq, Bool.false_eq_true,
          ite_false] at hr
        obtain ⟨rfl, -⟩ := hr
        rfl
  | mem u =>
    simp only [Scope.toExpr, Var.inEntityUID, atype, ATree.res, ATree.ann, subst_action,
      subst_lit] at hr
    simp only [scopeHolds] at h
    cases h1 : typeOfLit (.entityUID env.reqty.action) env with
    | error e => rw [h1] at hr; simp [bind, Except.bind] at hr
    | ok r1 =>
      rw [h1] at hr
      cases h2 : typeOfLit (.entityUID u) env with
      | error e => rw [h2] at hr; simp [bind, Except.bind] at hr
      | ok r2 =>
        rw [h2] at hr
        have t1 := typeOfLit_uid_ok h1
        have t2 := typeOfLit_uid_ok h2
        simp only [bind, Except.bind, typeOfBinaryApp, t1, t2] at hr
        simp only [typeOfInₑ, actionUID?, entityUID?, hA, h, bind, Option.bind, ite_true,
          Bool.false_eq_true, ite_false] at hr
        simp only [ok, Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, -⟩ := hr
        rfl
  | is ety =>
    simp only [Scope.toExpr, Var.isEntityType, atype, ATree.res, ATree.ann] at hr
    simp only [scopeHolds] at h
    cases h1 : typeOfLit (.entityUID env.reqty.action) env with
    | error e => rw [h1] at hr; simp [bind, Except.bind] at hr
    | ok r1 =>
      rw [h1] at hr
      have t1 := typeOfLit_uid_ok h1
      simp only [bind, Except.bind, typeOfUnaryApp, t1] at hr
      have hne : ¬ ety = env.reqty.action.ty := by simpa using h
      simp only [hne, ite_false, Function.comp_apply, ok, Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      rfl
  | isMem ety u => exact absurd rfl (hs ety u)

/-- The typing of the scope `s` on the action, in an environment whose action schema contains
    its action `a` and where `s` does not hold for `a`, is an error or typed `false`. -/
theorem atype_scope_ff {env : TypeEnv} (hA : env.acts.contains env.reqty.action = true)
    (s : Scope) (h : scopeHolds env.acts env.reqty.action s = false) (c : Capabilities) :
    EF (atype env (s.toExpr .action) c).res := by
  cases s with
  | isMem ety u =>
    show EF (atype env (.and ((Scope.is ety).toExpr .action) ((Scope.mem u).toExpr .action)) c).res
    simp only [scopeHolds, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · exact and_left (atype_scope_ff_basic hA (.is ety) (by simpa [scopeHolds] using h) c
        (by intro _ _ h; cases h))
    · exact and_right (fun c => atype_scope_ff_basic hA (.mem u) (by simpa [scopeHolds] using h) c
        (by intro _ _ h; cases h))
  | _ => exact atype_scope_ff_basic hA _ h c (by intro _ _ h; cases h)

theorem entityUIDs_lits : ∀ us : List EntityUID,
    (us.map fun e => Expr.lit (.entityUID e)).mapM entityUID? = some us
  | [] => rfl
  | u :: us => by
    simp only [List.map_cons, List.mapM_cons, entityUIDs_lits us, entityUID?]
    rfl

theorem subst_set_lits (env : TypeEnv) (us : List EntityUID) :
    subst env (.set (us.map fun e => Expr.lit (.entityUID e))) =
      .set (us.map fun e => Expr.lit (.entityUID e)) := by
  simp only [subst, substituteAction, mapOnVars, List.map₁_eq_map, List.map_map,
    Function.comp_def]

/-- The typing of the action scope `s` of a policy, in an environment whose action schema
    contains its action `a` and where `s` does not hold for `a`, is an error or typed `false`. -/
theorem atype_actionScope_ff {env : TypeEnv} (hA : env.acts.contains env.reqty.action = true)
    (s : ActionScope) (h : actionHolds env.acts env.reqty.action s = false) (c : Capabilities) :
    EF (atype env s.toExpr c).res := by
  cases s with
  | actionScope s => exact atype_scope_ff hA s h c
  | actionInAny us =>
    intro tx c' hr
    simp only [ActionScope.toExpr] at hr
    unfold atype at hr
    simp only [res_node, subst_action, subst_set_lits] at hr
    simp only [actionHolds] at h
    cases h1 : (atype env (.var .action) c).res with
    | error e => rw [h1] at hr; simp [bind, Except.bind] at hr
    | ok r1 =>
      rw [h1] at hr
      obtain ⟨ty1, c1⟩ := r1
      rw [atype_action_res] at h1
      have t1 := typeOfLit_uid_ok h1
      cases h2 : (atype env (.set (us.map fun e => Expr.lit (.entityUID e))) c).res with
      | error e => rw [h2] at hr; simp [bind, Except.bind] at hr
      | ok r2 =>
        rw [h2] at hr
        obtain ⟨ty2, c2⟩ := r2
        obtain ⟨t, t2⟩ := atype_set_typeOf h2
        simp only [bind, Except.bind] at hr
        cases t with
        | entity ety2 =>
          simp only [typeOfBinaryApp, t1, t2, typeOfInₛ, actionUID?, entityUIDs?, entityUID?, hA,
            entityUIDs_lits, h, bind, Option.bind, ite_true, Bool.false_eq_true, ite_false, ok,
            Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, -⟩ := hr
          rfl
        | _ => simp [typeOfBinaryApp, t1, t2, err] at hr

/-- The typing of a policy, in an environment whose action schema contains its action `a` and
    where the action scope of the policy does not hold for `a`, is an error or typed `false`. -/
theorem atype_policy_ff {env : TypeEnv} (hA : env.acts.contains env.reqty.action = true)
    (p : Policy) (h : actionHolds env.acts env.reqty.action p.actionScope = false)
    (c : Capabilities) : EF (atype env p.toExpr c).res := by
  unfold Policy.toExpr
  exact and_right (fun c => and_left (atype_actionScope_ff hA _ h c))

theorem zip_map_self {α β : Type} (g : α → β) : ∀ l : List α,
    l.zip (l.map g) = l.map fun a => (a, g a)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.zip_cons_cons, zip_map_self g l]

/-- **The merged typing of a policy is `false` where its action scope excludes the action.** For
    every policy `p` that `mergedIn` types over `envs` with the typing `m`, and every environment
    `env` of `envs` whose action schema contains its action `a` and where the action scope of `p`
    does not hold for `a`, the root annotation of `m` at the position of `env` is typed `false`
    (`annFF`). -/
theorem mergedIn_annFF {p : Policy} {envs : List TypeEnv} {m : MTypedExpr}
    (hm : mergedIn p envs = .ok m) :
    ∀ x ∈ envs.zip m.anns, x.1.acts.contains x.1.reqty.action = true →
      actionHolds x.1.acts x.1.reqty.action p.actionScope = false →
        DecisionPath.annFF x.2 = true := by
  rw [Cedarc.Proof.mergedIn_eq] at hm
  obtain ⟨u, hf, h⟩ := Compiler.except_bind_ok_iff.1 hm
  simp only [Except.ok.injEq] at h
  subst h
  rw [Proof.Merged.merge_anns, List.map_map, zip_map_self]
  intro x hx hA hH
  obtain ⟨env, he, rfl⟩ := List.mem_map.1 hx
  have hc := Proof.Merged.forM_ok_mem (by cases u; exact hf) (env, atype env p.toExpr ∅)
    (by rw [zip_map_self]; exact List.mem_map.2 ⟨env, he, rfl⟩)
  simp only [checkTyping, checkRoot] at hc
  have hef := atype_policy_ff hA p hH ∅
  simp only [Function.comp_apply, ATree.sann, Proof.Merged.annFF_slimAnn]
  revert hc hef
  cases hT : atype env p.toExpr ∅ with
  | node a ks =>
    intro hc hef
    cases a with
    | none => simp [ATree.res, ATree.ann] at hc
    | some r =>
      cases r with
      | error e => simp [ATree.res, ATree.ann] at hc
      | ok r =>
        obtain ⟨tx, c⟩ := r
        have := hef tx c rfl
        show Proof.Merged.annFFR (some (.ok (tx, c))) = true
        unfold Proof.Merged.annFFR
        simp only [this]

/-- The action schema of every environment of a schema contains the action of the environment. -/
theorem environments_acts_contains {s : Schema} {env : TypeEnv} (h : env ∈ s.environments) :
    env.acts.contains env.reqty.action = true := by
  obtain ⟨-, hacts, entry, hmem, -⟩ := Cedar.Thm.mem_environments h
  rw [hacts]
  unfold ActionSchema.contains
  rw [Cedar.Data.Map.find?_eq_toList_find?, Option.isSome_map, List.find?_isSome]
  exact ⟨_, hmem, by simp⟩

end CedarcProofs.TypingFF
