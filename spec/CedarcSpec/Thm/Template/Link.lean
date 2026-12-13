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
  CedarcSpec.Thm.Template.Link — lemmas for `Thm/Template.lean`: a link of a
  template typechecks in an environment iff the trueified template does or a slot
  test makes it `false` there (`typecheck_link`), and the entity check of a link is
  that of the trueified template plus that of its slot uids (`checkEntities_link`).

  The typing argument follows `typeOf` on `Policy.toExpr`, a right-nested `&&` of
  the principal scope, the action scope, the resource scope and the condition.
  `typeOfAnd` types its right side under the same capabilities whatever its
  boolean left side is, unless the left side is typed `false`, in which case the
  conjunction is typed `false` (`good_and`). The slot tests do not add
  capabilities, so the link and the trueified template type the rest of the policy
  in the same way.

  This file is not a `module`: it uses Cedar's non-module theorems
  (`Cedar.Thm.mem_environments`).
-/
import CedarcSpec.Thm.Template.LinkScopes
import CedarcSpec.Thm.Compilation.Validated
import CedarcSpec.Thm.MergedTyping
import Cedar.Thm.Validation.EnvironmentValidation

open Cedarx

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation

/-! ### Boolean typings -/

/-- `r` is a boolean typing, as `typecheckPolicy` requires at the root. -/
def Good (r : ResultType) : Prop := ∃ tx c, r = .ok (tx, c) ∧ ∃ b, tx.typeOf = .bool b

/-- `r` is typed `false`. -/
def FF (r : ResultType) : Prop := ∃ tx c, r = .ok (tx, c) ∧ tx.typeOf = .bool .ff

/-- `r` is a boolean typing other than `false`, with capabilities `c`. -/
def NF (r : ResultType) (c : Capabilities) : Prop :=
  ∃ tx b, r = .ok (tx, c) ∧ tx.typeOf = .bool b ∧ b ≠ .ff

theorem subty_bool_iff (ty : CedarType) : (ty ⊑ .bool .anyBool) = true ↔ ∃ b, ty = .bool b := by
  cases ty with
  | bool b => cases b <;> simp [subty, lub?, lubBool]
  | _ => simp [subty, lub?]

theorem good_iff (r : ResultType) : Good r ↔ FF r ∨ ∃ c, NF r c := by
  constructor
  · rintro ⟨tx, c, rfl, b, hb⟩
    cases b with
    | ff => exact .inl ⟨tx, c, rfl, hb⟩
    | _ => exact .inr ⟨c, tx, _, rfl, hb, by simp⟩
  · rintro (⟨tx, c, rfl, hb⟩ | ⟨c, tx, b, rfl, hb, -⟩)
    · exact ⟨tx, c, rfl, _, hb⟩
    · exact ⟨tx, c, rfl, _, hb⟩

theorem good_typeOfAnd (tx : TypedExpr) (c : Capabilities) (r : ResultType) :
    Good (typeOfAnd (tx, c) r) ↔ tx.typeOf = .bool .ff ∨ (∃ b, tx.typeOf = .bool b) ∧ Good r := by
  unfold typeOfAnd
  generalize hT : tx.typeOf = T
  cases T with
  | bool b =>
    cases b with
    | ff => simp [Good, ok, hT]
    | _ =>
      cases r with
      | error e => simp [Good, bind, Except.bind]
      | ok p =>
        obtain ⟨ty₂, c₂⟩ := p
        simp only [bind, Except.bind]
        generalize hT₂ : ty₂.typeOf = T₂
        cases T₂ with
        | bool b₂ =>
          cases b₂ <;> simp only [Good, ok, Except.ok.injEq, Prod.mk.injEq] <;> 
            exact ⟨fun _ => .inr ⟨⟨_, rfl⟩, ty₂, c₂, ⟨rfl, rfl⟩, _, hT₂⟩, fun _ => ⟨_, _, ⟨rfl, rfl⟩, _, rfl⟩⟩
        | _ => simp [Good, err, hT₂]
  | _ => simp [Good, err]

/-- The typing of `x && y` is boolean iff `x` is typed `false`, or `x` is a boolean
    other than `false` with capabilities `cx` and `y` is a boolean under `c ∪ cx`. -/
theorem good_and (x y : Expr) (c : Capabilities) (env : TypeEnv) :
    Good (typeOf (.and x y) c env) ↔
      FF (typeOf x c env) ∨ ∃ cx, NF (typeOf x c env) cx ∧ Good (typeOf y (c ∪ cx) env) := by
  cases hx : typeOf x c env with
  | error e => simp [typeOf, hx, Good, FF, NF, bind, Except.bind]
  | ok p =>
    obtain ⟨tx, cx⟩ := p
    have h : typeOf (.and x y) c env = typeOfAnd (tx, cx) (typeOf y (c ∪ cx) env) := by
      simp [typeOf, hx, bind, Except.bind]
    rw [h, good_typeOfAnd]
    constructor
    · rintro (hff | ⟨⟨b, hb⟩, hy⟩)
      · exact .inl ⟨tx, cx, rfl, hff⟩
      · cases b with
        | ff => exact .inl ⟨tx, cx, rfl, hb⟩
        | _ => exact .inr ⟨cx, ⟨tx, _, rfl, hb, by simp⟩, hy⟩
    · rintro (⟨tx', cx', h', hff⟩ | ⟨cx', ⟨tx', b, h', hb, -⟩, hy⟩)
      · cases h'; exact .inl hff
      · cases h'; exact .inr ⟨⟨b, hb⟩, hy⟩

theorem nf_unique {r : ResultType} {c₁ c₂ : Capabilities} (h₁ : NF r c₁) (h₂ : NF r c₂) : c₁ = c₂ := by
  obtain ⟨_, _, rfl, -⟩ := h₁
  obtain ⟨_, _, h, -⟩ := h₂
  cases h; rfl

/-- The principal or resource scope in front of the rest of the policy: if the link's
    scope `x` and the trueified scope `x'` relate as `rel` says, the conjunction with
    any `y` is boolean for the link iff it is for the trueified template or `Q`. -/
theorem good_and_left {x x' : Expr} {env : TypeEnv} {Q : Prop}
    (h : ∀ c, (FF (typeOf x c env) ↔ FF (typeOf x' c env) ∨ Q) ∧
      ∀ cx, NF (typeOf x c env) cx ↔ NF (typeOf x' c env) cx ∧ ¬ Q)
    (y : Expr) (c : Capabilities) :
    Good (typeOf (.and x y) c env) ↔ Good (typeOf (.and x' y) c env) ∨ Q := by
  rw [good_and, good_and]
  obtain ⟨hff, hnf⟩ := h c
  simp only [hff, hnf]
  constructor
  · rintro ((h | h) | ⟨cx, ⟨h, -⟩, hy⟩)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr ⟨cx, h, hy⟩)
  · intro h'
    by_cases hQ : Q
    · exact .inl (.inr hQ)
    · rcases h' with (h | ⟨cx, h, hy⟩) | h
      · exact .inl (.inl h)
      · exact .inr ⟨cx, ⟨h, hQ⟩, hy⟩
      · exact absurd h hQ

/-- The resource scope behind the principal and action scopes: if `z` and `z'` are
    boolean together except under `Q`, then so are `p && a && z` and `p && a && z'`,
    except under `Q` when `p && a` is boolean. -/
theorem good_and_and {p a z z' : Expr} {env : TypeEnv} {Q : Prop}
    (h : ∀ c, Good (typeOf z c env) ↔ Good (typeOf z' c env) ∨ Q) (c : Capabilities) :
    Good (typeOf (.and p (.and a z)) c env) ↔
      Good (typeOf (.and p (.and a z')) c env) ∨ (Q ∧ Good (typeOf (.and p a) c env)) := by
  simp only [good_and, h, good_iff (typeOf a _ env)]
  constructor
  · rintro (hp | ⟨cp, hp, ha | ⟨ca, ha, hz | hQ⟩⟩)
    · exact .inl (.inl hp)
    · exact .inl (.inr ⟨cp, hp, .inl ha⟩)
    · exact .inl (.inr ⟨cp, hp, .inr ⟨ca, ha, hz⟩⟩)
    · exact .inr ⟨hQ, .inr ⟨cp, hp, .inr ⟨ca, ha⟩⟩⟩
  · rintro ((hp | ⟨cp, hp, ha | ⟨ca, ha, hz⟩⟩) | ⟨hQ, hp | ⟨cp, hp, ha | ⟨ca, ha⟩⟩⟩)
    · exact .inl hp
    · exact .inr ⟨cp, hp, .inl ha⟩
    · exact .inr ⟨cp, hp, .inr ⟨ca, ha, .inl hz⟩⟩
    · exact .inl hp
    · exact .inr ⟨cp, hp, .inl ha⟩
    · exact .inr ⟨cp, hp, .inr ⟨ca, ha, .inr hQ⟩⟩

/-! ### Typings of the scopes -/

theorem typeOf_true (c : Capabilities) (env : TypeEnv) :
    typeOf (.lit (.bool true)) c env = .ok (.lit (.bool true) (.bool .tt), ∅) := by
  simp [typeOf, typeOfLit, ok]

theorem typeOf_is {v : Var} {env : TypeEnv} {ety' : EntityType}
    (hv : typeOfVar v env = .ok (.var v (.entity ety'), ∅)) (ety : EntityType) (c : Capabilities) :
    typeOf (v.isEntityType ety) c env =
      .ok (.unaryApp (.is ety) (.var v (.entity ety')) (.bool (if ety = ety' then .tt else .ff)), ∅) := by
  simp [Var.isEntityType, typeOf, hv, bind, Except.bind, typeOfUnaryApp, ok, TypedExpr.typeOf]

theorem typeOf_eqUID {v : Var} {env : TypeEnv} {ety : EntityType} {u : EntityUID}
    (hv : typeOfVar v env = .ok (.var v (.entity ety), ∅))
    (hu : (env.ets.isValidEntityUID u || env.acts.contains u) = true) (c : Capabilities) :
    typeOf (v.eqEntityUID u) c env =
      .ok (.binaryApp .eq (.var v (.entity ety)) (.lit (.entityUID u) (.entity u.ty))
        (.bool (if ety = u.ty then .anyBool else .ff)), ∅) := by
  simp only [Var.eqEntityUID, typeOf, hv, typeOfLit, hu, bind, Except.bind, typeOfBinaryApp, typeOfEq]
  by_cases h : ety = u.ty
  · subst h; simp [ok, TypedExpr.typeOf, lub?]
  · simp [ok, TypedExpr.typeOf, lub?, h]

theorem typeOf_inUID {v : Var} {env : TypeEnv} {ety : EntityType} {u : EntityUID}
    (hv : typeOfVar v env = .ok (.var v (.entity ety), ∅))
    (hu : (env.ets.isValidEntityUID u || env.acts.contains u) = true) (c : Capabilities) :
    typeOf (v.inEntityUID u) c env =
      .ok (.binaryApp .mem (.var v (.entity ety)) (.lit (.entityUID u) (.entity u.ty))
        (.bool (if env.descendentOf ety u.ty then .anyBool else .ff)), ∅) := by
  simp only [Var.inEntityUID, typeOf, hv, typeOfLit, hu, bind, Except.bind, typeOfBinaryApp]
  simp [ok, TypedExpr.typeOf, typeOfInₑ, actionUID?, entityUID?]


theorem ff_ok (tx : TypedExpr) (c : Capabilities) : FF (.ok (tx, c)) ↔ tx.typeOf = .bool .ff := by
  simp [FF]

theorem nf_ok (tx : TypedExpr) (c cx : Capabilities) :
    NF (.ok (tx, c)) cx ↔ c = cx ∧ ∃ b, tx.typeOf = .bool b ∧ b ≠ .ff := by
  simp only [NF, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, b, ⟨rfl, rfl⟩, hb, hne⟩; exact ⟨rfl, b, hb, hne⟩
  · rintro ⟨rfl, b, hb, hne⟩; exact ⟨_, b, ⟨rfl, rfl⟩, hb, hne⟩

theorem slotUIDValid_iff (u : EntityUID) (schema : Schema) :
    slotUIDValid u schema = true ↔ (schema.ets.isValidEntityUID u || schema.acts.contains u) = true := by
  unfold slotUIDValid
  simp only [checkEntities]
  split <;> simp_all [Except.isOk, Except.toBool]

theorem subst_varUID {env : TypeEnv} {v : Var} (hv : v ≠ .action) (op : BinaryOp) (u : EntityUID) :
    Merged.subst env (.binaryApp op (.var v) (.lit (.entityUID u))) = .binaryApp op (.var v) (.lit (.entityUID u)) := by
  cases v <;> simp_all [Merged.subst, substituteAction, mapOnVars]

theorem subst_scope {env : TypeEnv} {v : Var} (hv : v ≠ .action) (s : Scope) :
    Merged.subst env (s.toExpr v) = s.toExpr v := by
  cases v <;> cases s <;> simp_all [Merged.subst, substituteAction, mapOnVars, Scope.toExpr,
    Var.eqEntityUID, Var.inEntityUID, Var.isEntityType]

/-- A scope of the link against the trueified scope, for `good_and_left`. -/
theorem scope_rel {σ : SlotEnv} {st : ScopeTemplate} {s : Scope} {v : Var} {env : TypeEnv}
    {ety : EntityType} {schema : Schema} (hl : ScopeLink σ st s)
    (hv : typeOfVar v env = .ok (.var v (.entity ety), ∅)) (hv' : v ≠ .action)
    (hets : env.ets = schema.ets) (hacts : env.acts = schema.acts)
    (hσ : scopeSlotValid σ schema st = true) (c : Capabilities) :
    (FF (typeOf (s.toExpr v) c env) ↔
        FF (typeOf ((trueifyScope st).toExpr v) c env) ∨ testFF env (slotTest v σ st) = true) ∧
      ∀ cx, NF (typeOf (s.toExpr v) c env) cx ↔
        NF (typeOf ((trueifyScope st).toExpr v) c env) cx ∧ ¬ testFF env (slotTest v σ st) = true := by
  have hu : ∀ {x u}, σ.find? x = some u → scopeSlot st = some x →
      (env.ets.isValidEntityUID u || env.acts.contains u) = true := by
    intro x u hf hs
    simp only [scopeSlotValid, hs, hf] at hσ
    rw [hets, hacts]
    exact (slotUIDValid_iff u schema).1 hσ
  cases hl with
  | any | eqUID | memUID | is | isMemUID => simp [trueifyScope, slotTest, testFF]
  | @eqSlot x u hf =>
    have h := typeOf_eqUID hv (hu hf rfl)
    simp only [trueifyScope, slotTest, hf, Option.map_some, testFF, Proof.Merged.typeIn_eq, Scope.toExpr]
    rw [h, Var.eqEntityUID, subst_varUID hv', ← Var.eqEntityUID, h, typeOf_true]
    by_cases he : ety = u.ty <;> simp [ff_ok, nf_ok, he, TypedExpr.typeOf, Merged.isFF]
  | @memSlot x u hf =>
    have h := typeOf_inUID hv (hu hf rfl)
    simp only [trueifyScope, slotTest, hf, Option.map_some, testFF, Proof.Merged.typeIn_eq, Scope.toExpr]
    rw [h, Var.inEntityUID, subst_varUID hv', ← Var.inEntityUID, h, typeOf_true]
    by_cases he : env.descendentOf ety u.ty = true <;> simp [ff_ok, nf_ok, he, TypedExpr.typeOf, Merged.isFF]
  | @isMemSlot E x u hf =>
    have h := typeOf_inUID hv (hu hf rfl)
    simp only [trueifyScope, slotTest, hf, Option.map_some, testFF, Proof.Merged.typeIn_eq, Scope.toExpr]
    rw [Var.inEntityUID, subst_varUID hv', ← Var.inEntityUID, h (∅ : Capabilities)]
    have hand : typeOf (.and (v.isEntityType E) (v.inEntityUID u)) c env =
        typeOfAnd (.unaryApp (.is E) (.var v (.entity ety)) (.bool (if E = ety then .tt else .ff)), ∅)
          (typeOf (v.inEntityUID u) (c ∪ ∅) env) := by
      simp [typeOf, typeOf_is hv E c, bind, Except.bind]
    rw [hand, h, typeOf_is hv E c]
    by_cases hE : E = ety <;> by_cases he : env.descendentOf ety u.ty = true <;>
      simp [ff_ok, nf_ok, hE, he, TypedExpr.typeOf, Merged.isFF, typeOfAnd, ok]


theorem typecheckPolicy_ok_iff (p : Policy) (env : TypeEnv) :
    (∃ tx, typecheckPolicy p env = .ok tx) ↔ Good (typeOf (Merged.subst env p.toExpr) ∅ env) := by
  unfold typecheckPolicy Merged.subst
  dsimp only
  cases h : typeOf (substituteAction env.reqty.action p.toExpr) ∅ env with
  | error e => simp [Good]
  | ok r =>
    obtain ⟨tx, c⟩ := r
    by_cases hs : (tx.typeOf ⊑ .bool .anyBool) = true
    · simp only [hs, ite_true]
      exact ⟨fun _ => ⟨tx, c, rfl, (subty_bool_iff _).1 hs⟩, fun _ => ⟨tx, rfl⟩⟩
    · simp only [hs]
      refine ⟨fun ⟨_, h'⟩ => by simp at h', fun ⟨tx', c', h', hb⟩ => ?_⟩
      cases h'
      exact absurd ((subty_bool_iff _).2 hb) hs

theorem isBool_typeIn_iff (env : TypeEnv) (x : Expr) :
    Merged.isBool (Merged.typeIn env x) = true ↔ Good (typeOf (Merged.subst env x) ∅ env) := by
  rw [Proof.Merged.typeIn_eq]
  cases typeOf (Merged.subst env x) ∅ env with
  | error e => simp [Merged.isBool, Good]
  | ok r =>
    obtain ⟨tx, c⟩ := r
    simp only [Merged.isBool, subty_bool_iff]
    exact ⟨fun ⟨b, hb⟩ => ⟨tx, c, rfl, b, hb⟩, fun ⟨_, _, h, hb⟩ => by cases h; exact hb⟩

theorem trueified_toExpr {t : Template} {id : PolicyID} {ps rs : ScopeTemplate}
    (hps : t.principalScope = .principalScope ps) (hrs : t.resourceScope = .resourceScope rs) :
    (trueified id t).toExpr =
      .and ((trueifyScope ps).toExpr .principal)
        (.and t.actionScope.toExpr (.and ((trueifyScope rs).toExpr .resource) t.condition.toExpr)) := by
  simp [trueified, hps, hrs, Policy.toExpr, PrincipalScope.toExpr, ResourceScope.toExpr]

theorem link_toExpr {p : Policy} {t : Template} {ps' rs' : Scope}
    (hps : p.principalScope = .principalScope ps') (hrs : p.resourceScope = .resourceScope rs')
    (ha : p.actionScope = t.actionScope) (hc : p.condition = t.condition) :
    p.toExpr =
      .and (ps'.toExpr .principal)
        (.and t.actionScope.toExpr (.and (rs'.toExpr .resource) t.condition.toExpr)) := by
  simp [Policy.toExpr, hps, hrs, ha, hc, PrincipalScope.toExpr, ResourceScope.toExpr]

/-- In an environment of the schema, a link typechecks iff the trueified template does,
    or a slot test makes the link typed `false` (`slotFF`). -/
theorem typecheck_link_iff {schema : Schema} {t : Template} {id : PolicyID} {σ : SlotEnv}
    {p : Policy} {env : TypeEnv} (hp : t.link? id σ = .ok p) (hmem : env ∈ schema.environments)
    (hσ : slotsValid t σ schema = true) :
    (∃ tx, typecheckPolicy p env = .ok tx) ↔
      (∃ tx, typecheckPolicy (trueified default t) env = .ok tx) ∨ slotFF env t σ = true := by
  obtain ⟨ps, rs, ps', rs', htp, htr, hpp, hpr, hpa, hpc, -, hlp, hlr⟩ := link_scopes hp
  obtain ⟨hets, hacts, -⟩ := Cedar.Thm.mem_environments hmem
  simp only [slotsValid, htp, htr, Bool.and_eq_true] at hσ
  rw [typecheckPolicy_ok_iff, typecheckPolicy_ok_iff, link_toExpr hpp hpr hpa hpc,
    trueified_toExpr htp htr]
  simp only [slotFF, htp, htr, Merged.subst_and, subst_scope (show Var.principal ≠ .action by simp),
    subst_scope (show Var.resource ≠ .action by simp), Bool.or_eq_true, Bool.and_eq_true,
    isBool_typeIn_iff]
  rw [good_and_left (fun c => scope_rel hlp rfl (by simp) hets hacts hσ.1 c),
    good_and_and (Q := testFF env (slotTest .resource σ rs) = true)
      (fun c => good_and_left (fun c => scope_rel hlr rfl (by simp) hets hacts hσ.2 c) _ c)]
  constructor
  · rintro ((h | h) | h)
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  · rintro (h | h | h)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)


/-! ### Entities -/

theorem checkEntities_and (schema : Schema) (x y : Expr) :
    checkEntities schema (.and x y) = .ok () ↔
      checkEntities schema x = .ok () ∧ checkEntities schema y = .ok () := by
  simp only [checkEntities, bind, Except.bind]
  cases checkEntities schema x <;> simp

theorem checkEntities_varUID (schema : Schema) (op : BinaryOp) (v : Var) (u : EntityUID) :
    checkEntities schema (.binaryApp op (.var v) (.lit (.entityUID u))) = .ok () ↔
      slotUIDValid u schema = true := by
  rw [slotUIDValid_iff]
  simp only [checkEntities, bind, Except.bind]
  split <;> simp_all

theorem checkEntities_scope {σ : SlotEnv} {st : ScopeTemplate} {s : Scope} (schema : Schema)
    (v : Var) (hl : ScopeLink σ st s) :
    checkEntities schema (s.toExpr v) = .ok () ↔
      checkEntities schema ((trueifyScope st).toExpr v) = .ok () ∧ scopeSlotValid σ schema st = true := by
  cases hl with
  | any | eqUID | memUID | is | isMemUID => simp [trueifyScope, scopeSlotValid, scopeSlot]
  | eqSlot hf | memSlot hf =>
    simp only [Scope.toExpr, Var.eqEntityUID, Var.inEntityUID, checkEntities_varUID, trueifyScope,
      scopeSlotValid, scopeSlot, hf]
    simp [checkEntities]
  | isMemSlot E hf =>
    simp only [Scope.toExpr, checkEntities_and, Var.inEntityUID, checkEntities_varUID, trueifyScope,
      scopeSlotValid, scopeSlot, hf]

/-- The entity check of a link is that of the trueified template and of its slot uids. -/
theorem checkEntities_link {schema : Schema} {t : Template} {id : PolicyID} {σ : SlotEnv}
    {p : Policy} (hp : t.link? id σ = .ok p) :
    checkEntities schema p.toExpr = .ok () ↔
      checkEntities schema (trueified default t).toExpr = .ok () ∧ slotsValid t σ schema = true := by
  obtain ⟨ps, rs, ps', rs', htp, htr, hpp, hpr, hpa, hpc, -, hlp, hlr⟩ := link_scopes hp
  rw [link_toExpr hpp hpr hpa hpc, trueified_toExpr htp htr]
  simp only [checkEntities_and, checkEntities_scope schema _ hlp, checkEntities_scope schema _ hlr,
    slotsValid, htp, htr, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, ⟨h₄, h₅⟩, h₆⟩; exact ⟨⟨h₁, h₃, h₄, h₆⟩, h₂, h₅⟩
  · rintro ⟨⟨h₁, h₃, h₄, h₆⟩, h₂, h₅⟩; exact ⟨⟨h₁, h₂⟩, h₃, ⟨h₄, h₅⟩, h₆⟩

/-! ### failEnvs -/

theorem isOk_false_iff {ε : Type} (r : Except ε Unit) : r.isOk = false ↔ r ≠ .ok () := by
  cases r <;> simp [Except.isOk, Except.toBool]

theorem failEnvs_mem_iff (t : Template) (schema : Schema) (env : TypeEnv) :
    env ∈ failEnvs t schema ↔
      env ∈ schema.environments ∧ ¬ ∃ tx, typecheckPolicy (trueified default t) env = .ok tx := by
  unfold failEnvs failEnvsOf
  rw [Cedarc.Proof.rootTypes_eq]
  rw [← Thm.checkTyping_agrees]
  constructor
  · intro h
    obtain ⟨⟨e, a⟩, hm, rfl⟩ := List.mem_map.1 h
    obtain ⟨hz, hf⟩ := List.mem_filter.1 hm
    obtain ⟨he, rfl⟩ := mem_zip_map_inv _ hz
    simp only [Bool.not_eq_true', isOk_false_iff] at hf
    exact ⟨he, hf⟩
  · rintro ⟨he, hf⟩
    refine List.mem_map.2 ⟨(env, (Merged.atype env (trueified default t).toExpr ∅).res), ?_, rfl⟩
    refine List.mem_filter.2 ⟨Merged.mem_zip_map _ he, ?_⟩
    simp only [Bool.not_eq_true', isOk_false_iff]
    exact hf

/-! ### Link validity -/

theorem isOk_true_iff {ε : Type} (r : Except ε Unit) : r.isOk = true ↔ r = .ok () := by
  cases r <;> simp [Except.isOk, Except.toBool]

/-- `linkValid` decides `validatePolicy` on the linked policy. -/
theorem linkValid_ok_iff {schema : Schema} {t : Template} {id : PolicyID} {σ : SlotEnv}
    {p : Policy} (hp : t.link? id σ = .ok p) :
    linkValid t σ schema = true ↔ validatePolicy p schema = .ok () := by
  unfold linkValid linkValidWith templateInfo
  simp only [Bool.and_eq_true, List.all_eq_true, isOk_true_iff]
  rw [validatePolicy_ok_iff_typechecks, checkEntities_link hp]
  constructor
  · rintro ⟨⟨hce, hsv⟩, hff⟩
    refine ⟨⟨hce, hsv⟩, fun env hm => (typecheck_link_iff hp hm hsv).2 ?_⟩
    by_cases ht : ∃ tx, typecheckPolicy (trueified default t) env = .ok tx
    · exact .inl ht
    · exact .inr (hff env ((failEnvs_mem_iff t schema env).2 ⟨hm, ht⟩))
  · rintro ⟨⟨hce, hsv⟩, hty⟩
    refine ⟨⟨hce, hsv⟩, fun env hf => ?_⟩
    obtain ⟨hm, hnt⟩ := (failEnvs_mem_iff t schema env).1 hf
    exact ((typecheck_link_iff hp hm hsv).1 (hty env hm)).resolve_left hnt

end Cedarc.Proof
