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
  CedarcSpec.Thm.Template.Blocks — a link, evaluated, is its template's block
  guarded by its slot tests.

  A link of a template `t` with the slot environment `σ` evaluates as the
  trueified template (`trueified`) if its slot tests hold (`linkTests`), and to
  `false` otherwise (`link_evaluate`, `link_stat`). Every scope evaluates to a
  boolean without an error, so no typing is needed.

  If the slot tests of a valid link hold on a request of an environment of the
  schema, that environment is not in `failEnvs t` (`live_not_failEnvs`): there
  the link is typed `false` by a slot test (`slotFF`), and a test typed `false`
  does not evaluate to `true` (`ff_unsat`). The runtime evaluates the tests on
  the store (`Cedarx.Packed.linkHolds`); on the store of the entities that is
  `linkTests` (`linkHolds_iff`).

  Not a `module`: Cedar's evaluation theorems are in non-module files.
-/
import CedarcSpec.Thm.Template.Link
import CedarcSpec.Thm.Pass.Decision
import CedarcSpec.Thm.Evaluation.InputOK

open Cedarx

namespace Cedarc
open Cedar.Spec Cedar.Validation

/-- A slot test holds: no test (`none`) holds, and `some x` holds iff `x`
    evaluates to `true`. -/
def slotTestHolds (req : Request) (es : Entities) : Option Expr → Bool
  | none => true
  | some x => match evaluate x req es with
    | .ok (.prim (.bool true)) => true
    | _ => false

/-- The slot tests of the link of `t` with `σ` (`slotTest`: `principal == u`,
    `principal in u`, the same for the resource) hold on the request. -/
def linkTests (t : Template) (σ : SlotEnv) (req : Request) (es : Entities) : Bool :=
  match t.principalScope, t.resourceScope with
  | .principalScope ps, .resourceScope rs =>
    slotTestHolds req es (slotTest .principal σ ps) && slotTestHolds req es (slotTest .resource σ rs)

end Cedarc

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation Cedar.Data Cedar.Thm Cedarc.Pass Cedarc.FullPath Cedarx.Packed

/-! ### Evaluation of a link -/

/-- The action scope evaluates to a boolean. -/
theorem action_bool (s : ActionScope) (req : Request) (es : Entities) :
    ∃ b, evaluate s.toExpr req es = .ok (.prim (.bool b)) := by
  cases s with
  | actionScope s =>
    simpa [ActionScope.toExpr] using scope_bool s .action req es ⟨req.action, by simp [evaluate]⟩
  | actionInAny us =>
    have hall : ∀ x ∈ (Set.make (us.map fun u => Value.prim (.entityUID u))).elts,
        ∃ u, x = .prim (.entityUID u) := by
      intro x hx
      have := (Set.mem_make x _).1 hx
      simp only [List.mem_map] at this
      obtain ⟨u, -, rfl⟩ := this
      exact ⟨u, rfl⟩
    obtain ⟨ys, h₁, -⟩ := mapM_asEntityUID _ hall
    simp only [ActionScope.toExpr, evaluate, mapM₁_lits, bind, Except.bind]
    simp only [apply₂, inₛ, Set.mapOrErr, h₁, bind, Except.bind]
    exact ⟨_, rfl⟩

/-- A scope of a link and the trueified scope: the link's scope is the
    trueified one and its slot test. -/
theorem scope_eval {σ : SlotEnv} {st : ScopeTemplate} {s : Scope} {v : Var} {req : Request}
    {es : Entities} (hl : ScopeLink σ st s)
    (hv : ∃ u, evaluate (.var v) req es = .ok (.prim (.entityUID u))) :
    ∃ b, evaluate ((trueifyScope st).toExpr v) req es = .ok (.prim (.bool b)) ∧
      evaluate (s.toExpr v) req es =
        .ok (.prim (.bool (b && slotTestHolds req es (slotTest v σ st)))) := by
  obtain ⟨w, hw⟩ := hv
  cases hl with
  | any => obtain ⟨b, hb⟩ := scope_bool .any v req es ⟨w, hw⟩; exact ⟨b, hb, by simpa [slotTest, slotTestHolds] using hb⟩
  | eqUID u => obtain ⟨b, hb⟩ := scope_bool (.eq u) v req es ⟨w, hw⟩; exact ⟨b, hb, by simpa [slotTest, slotTestHolds] using hb⟩
  | memUID u => obtain ⟨b, hb⟩ := scope_bool (.mem u) v req es ⟨w, hw⟩; exact ⟨b, hb, by simpa [slotTest, slotTestHolds] using hb⟩
  | is ety => obtain ⟨b, hb⟩ := scope_bool (.is ety) v req es ⟨w, hw⟩; exact ⟨b, hb, by simpa [slotTest, slotTestHolds] using hb⟩
  | isMemUID ety u =>
    obtain ⟨b, hb⟩ := scope_bool (.isMem ety u) v req es ⟨w, hw⟩
    exact ⟨b, hb, by simpa [slotTest, slotTestHolds] using hb⟩
  | eqSlot hf =>
    refine ⟨true, by simp [trueifyScope, Scope.toExpr, evaluate], ?_⟩
    simp [slotTest, hf, slotTestHolds, Scope.toExpr, Var.eqEntityUID, evaluate, hw,
      bind, Except.bind, apply₂]
    split <;> simp_all
  | memSlot hf =>
    refine ⟨true, by simp [trueifyScope, Scope.toExpr, evaluate], ?_⟩
    simp [slotTest, hf, slotTestHolds, Scope.toExpr, Var.inEntityUID, evaluate, hw,
      bind, Except.bind, apply₂]
    split <;> simp_all
  | isMemSlot ety hf =>
    obtain ⟨b, hb⟩ := scope_bool (.is ety) v req es ⟨w, hw⟩
    refine ⟨b, by simpa [trueifyScope] using hb, ?_⟩
    simp only [Scope.toExpr] at hb
    simp [slotTest, hf, slotTestHolds, Scope.toExpr, Var.inEntityUID, evaluate, hw,
      hb, bind, Except.bind, apply₂, Result.as, Coe.coe, Value.asBool]
    cases b <;> simp
    split <;> simp_all <;> rfl

/-- `x && y` where `x` is `x'` and a test `tp`. -/
theorem eval_and_test {x x' y : Expr} {req : Request} {es : Entities} {b tp : Bool}
    (hx' : evaluate x' req es = .ok (.prim (.bool b)))
    (hx : evaluate x req es = .ok (.prim (.bool (b && tp)))) :
    evaluate (.and x y) req es =
      if tp then evaluate (.and x' y) req es else .ok (.prim (.bool false)) := by
  cases b <;> cases tp <;>
    simp [evaluate, hx, hx', Result.as, Coe.coe, Value.asBool, bind, Except.bind]

/-- `x && y` where `x` is a boolean and `y` is `y'` or `false`. -/
theorem eval_and_right {x y y' : Expr} {req : Request} {es : Entities} {b : Bool} {tp : Bool}
    (hx : evaluate x req es = .ok (.prim (.bool b)))
    (hy : evaluate y req es = if tp then evaluate y' req es else .ok (.prim (.bool false))) :
    evaluate (.and x y) req es =
      if tp then evaluate (.and x y') req es else .ok (.prim (.bool false)) := by
  cases b <;> cases tp <;>
    (simp_all [evaluate, Result.as, Coe.coe, Value.asBool, bind, Except.bind]; try rfl)

/-- A link evaluates as the trueified template if its slot tests hold, and to
    `false` otherwise. -/
theorem link_evaluate {t : Template} {id : PolicyID} {σ : SlotEnv} {p : Policy}
    (hp : t.link? id σ = .ok p) (id' : PolicyID) (req : Request) (es : Entities) :
    evaluate p.toExpr req es =
      if linkTests t σ req es then evaluate (trueified id' t).toExpr req es
      else .ok (.prim (.bool false)) := by
  obtain ⟨ps, rs, ps', rs', htp, htr, hpp, hpr, hpa, hpc, -, hlp, hlr⟩ := link_scopes hp
  rw [link_toExpr hpp hpr hpa hpc, trueified_toExpr htp htr]
  obtain ⟨bp, hbp', hbp⟩ := scope_eval (v := .principal) (req := req) (es := es) hlp
    ⟨req.principal, by simp [evaluate]⟩
  obtain ⟨br, hbr', hbr⟩ := scope_eval (v := .resource) (req := req) (es := es) hlr
    ⟨req.resource, by simp [evaluate]⟩
  obtain ⟨ba, hba⟩ := action_bool t.actionScope req es
  have h₁ := eval_and_test (y := .and t.actionScope.toExpr (.and (rs'.toExpr .resource) t.condition.toExpr))
    hbp' hbp
  have h₃ := eval_and_test (y := t.condition.toExpr) hbr' hbr
  have h₄ := eval_and_right hba h₃
  have h₅ := eval_and_right hbp' h₄
  rw [h₁, h₅]
  simp only [linkTests, htp, htr]
  cases slotTestHolds req es (slotTest .principal σ ps) <;>
    cases slotTestHolds req es (slotTest .resource σ rs) <;> simp

/-- The status of a link: the status of the trueified template if its slot
    tests hold, `0` otherwise. -/
theorem link_stat {t : Template} {id : PolicyID} {σ : SlotEnv} {p : Policy}
    (hp : t.link? id σ = .ok p) (id' : PolicyID) (req : Request) (es : Entities) :
    IR.stat p.toExpr req es =
      if linkTests t σ req es then IR.stat (trueified id' t).toExpr req es else 0 := by
  unfold IR.stat
  rw [link_evaluate hp id' req es]
  cases linkTests t σ req es <;> rfl

/-! ### The environment of a request whose link holds -/

theorem slotTestHolds_some {req : Request} {es : Entities} {x : Expr} :
    slotTestHolds req es (some x) = true ↔ evaluate x req es = .ok (.prim (.bool true)) := by
  show (match evaluate x req es with | .ok (.prim (.bool true)) => true | _ => false) = true ↔ _
  split <;> simp_all

theorem testFF_holds {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) {o : Option Expr}
    (hff : testFF env o = true) (ht : slotTestHolds req es o = true) : False := by
  cases o with
  | none => simp [testFF] at hff
  | some x =>
    simp only [testFF] at hff
    have := DecisionPath.ff_unsat henv hff
    exact this (slotTestHolds_some.1 ht)

/-- In an environment of `failEnvs t`, the slot tests of a valid link do not hold
    on a request of that environment. -/
theorem slotFF_tests {t : Template} {σ : SlotEnv} {env : TypeEnv} {req : Request}
    {es : Entities} (henv : InstanceOfWellFormedEnvironment req es env)
    (hff : slotFF env t σ = true) : linkTests t σ req es = false := by
  unfold slotFF at hff
  unfold linkTests
  split at hff
  rename_i ps rs hps hrs
  simp only [hps, hrs]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hff
  cases hp : slotTestHolds req es (slotTest .principal σ ps) with
  | false => rfl
  | true =>
    cases hr : slotTestHolds req es (slotTest .resource σ rs) with
    | false => rfl
    | true =>
      rcases hff with h | ⟨h, -⟩
      · exact (testFF_holds henv h hp).elim
      · exact (testFF_holds henv h hr).elim

/-- If the slot tests of a valid link hold on a request of `env`, then `env` is
    not in `failEnvs`. -/
theorem live_not_failEnvs {t : Template} {σ : SlotEnv} {schema : Schema} {env : TypeEnv}
    {req : Request} {es : Entities} (hv : linkValid t σ schema = true)
    (henv : InstanceOfWellFormedEnvironment req es env) (ht : linkTests t σ req es = true) :
    env ∉ failEnvs t schema := by
  intro hf
  unfold linkValid linkValidWith templateInfo at hv
  simp only [Bool.and_eq_true, List.all_eq_true] at hv
  rw [slotFF_tests henv (hv.2 env hf)] at ht
  cases ht

/-- `envsLive` holds the environments of the schema in which the trueified
    template typechecks. -/
theorem envsLive_mem_iff (t : Template) (schema : Schema) (env : TypeEnv) :
    env ∈ envsLive t schema ↔
      env ∈ schema.environments ∧ ∃ tx, typecheckPolicy (trueified default t) env = .ok tx := by
  unfold envsLive liveEnvsOf
  rw [Cedarc.Proof.rootTypes_eq]
  rw [← Thm.checkTyping_agrees]
  constructor
  · intro h
    obtain ⟨⟨e, a⟩, hm, rfl⟩ := List.mem_map.1 h
    obtain ⟨hz, hf⟩ := List.mem_filter.1 hm
    obtain ⟨he, rfl⟩ := mem_zip_map_inv _ hz
    exact ⟨he, (isOk_true_iff _).1 hf⟩
  · rintro ⟨he, hf⟩
    refine List.mem_map.2 ⟨(env, (Merged.atype env (trueified default t).toExpr ∅).res), ?_, rfl⟩
    exact List.mem_filter.2 ⟨Merged.mem_zip_map _ he, (isOk_true_iff _).2 hf⟩

/-- `envsLive` is the environments of the schema outside `failEnvs`. -/
theorem envsLive_mem_iff_not_failEnvs (t : Template) (schema : Schema) (env : TypeEnv) :
    env ∈ envsLive t schema ↔ env ∈ schema.environments ∧ env ∉ failEnvs t schema := by
  rw [envsLive_mem_iff, failEnvs_mem_iff]
  constructor
  · rintro ⟨h, ht⟩; exact ⟨h, fun ⟨_, hn⟩ => hn ht⟩
  · rintro ⟨h, hn⟩
    refine ⟨h, ?_⟩
    by_cases ht : ∃ tx, typecheckPolicy (trueified default t) env = .ok tx
    · exact ht
    · exact absurd ⟨h, ht⟩ hn

/-- The environment of a request whose valid link holds is live. -/
theorem mem_envsLive {t : Template} {σ : SlotEnv} {schema : Schema} {env : TypeEnv}
    {req : Request} {es : Entities} (hv : linkValid t σ schema = true)
    (hmem : env ∈ schema.environments) (henv : InstanceOfWellFormedEnvironment req es env)
    (ht : linkTests t σ req es = true) : env ∈ envsLive t schema :=
  (envsLive_mem_iff_not_failEnvs t schema env).2 ⟨hmem, live_not_failEnvs hv henv ht⟩

/-! ### The slot tests on the store -/

/-- The slot of a scope template, its slot test and its runtime test agree. -/
theorem scope_cases (σ : SlotEnv) (st : ScopeTemplate) :
    (scopeSlot st = none ∧ slotTestOf st = .none ∧ ∀ v, slotTest v σ st = none) ∨
    ∃ s, scopeSlot st = some s ∧
      ((slotTestOf st = .eq ∧ ∀ v, slotTest v σ st = (σ.find? s).map v.eqEntityUID) ∨
       (slotTestOf st = .mem ∧ ∀ v, slotTest v σ st = (σ.find? s).map v.inEntityUID)) := by
  cases st with
  | any => simp [scopeSlot, slotTestOf, slotTest]
  | is => simp [scopeSlot, slotTestOf, slotTest]
  | eq e => cases e <;> simp [scopeSlot, slotTestOf, slotTest]
  | mem e => cases e <;> simp [scopeSlot, slotTestOf, slotTest]
  | isMem ety e => cases e <;> simp [scopeSlot, slotTestOf, slotTest]

/-- On the store of the entities, a runtime slot test with the slot's uid is the
    slot test. -/
theorem holds_eq {store : Store} {es : Entities} (hs : Packed.StoreCorr store es) (req : Request)
    {v : Var} {w : EntityUID} (hw : evaluate (.var v) req es = .ok (.prim (.entityUID w)))
    (σ : SlotEnv) (st : ScopeTemplate) (o : Option EntityUID)
    (ho : o = (scopeSlot st).bind σ.find?) (hb : ∀ s, scopeSlot st = some s → (σ.find? s).isSome) :
    (slotTestOf st).holds store w o = slotTestHolds req es (slotTest v σ st) := by
  rcases scope_cases σ st with ⟨hs₁, hs₂, hs₃⟩ | ⟨s, hs₁, ⟨hs₂, hs₃⟩ | ⟨hs₂, hs₃⟩⟩
  · rw [hs₂, hs₃]; rfl
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hb s hs₁)
    rw [hs₂, hs₃, ho, hs₁, Option.bind_some, hu]
    simp only [SlotTest.holds, Option.map_some, slotTestHolds, Var.eqEntityUID, evaluate, hw,
      bind, Except.bind, apply₂]
    cases h : (w == u) <;> simp_all
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hb s hs₁)
    rw [hs₂, hs₃, ho, hs₁, Option.bind_some, hu]
    simp only [SlotTest.holds, Option.map_some, slotTestHolds, Var.inEntityUID, evaluate, hw,
      bind, Except.bind, apply₂, Packed.memUid_eq hs]
    cases h : inₑ w u es <;> simp_all

/-- The uids of the slots of a template, from a slot environment that binds them. -/
theorem slot_uids {σ : SlotEnv} {ps rs : ScopeTemplate} {uids : List EntityUID} {ε : Type}
    {f : SlotID → Except ε EntityUID}
    (hf : ∀ s, (∀ u, σ.find? s = some u → f s = .ok u) ∧ (σ.find? s = none → ∃ e, f s = .error e))
    (h : ([scopeSlot ps, scopeSlot rs].filterMap id).mapM f = .ok uids) :
    uids = ((scopeSlot ps).bind σ.find?).toList ++ ((scopeSlot rs).bind σ.find?).toList ∧
      (∀ s, scopeSlot ps = some s → (σ.find? s).isSome) ∧
      (∀ s, scopeSlot rs = some s → (σ.find? s).isSome) := by
  have one : ∀ (o : Option SlotID) (rest : List SlotID) (us : List EntityUID),
      ((o.toList ++ rest).mapM f = .ok us) →
      ∃ us', rest.mapM f = .ok us' ∧ us = (o.bind σ.find?).toList ++ us' ∧
        ∀ s, o = some s → (σ.find? s).isSome := by
    intro o rest us h
    cases o with
    | none => exact ⟨us, by simpa using h, by simp, by simp⟩
    | some s =>
      simp only [Option.toList_some, List.cons_append, List.nil_append, List.mapM_cons, bind,
        Except.bind] at h
      cases hs : σ.find? s with
      | none =>
        obtain ⟨e, he⟩ := (hf s).2 hs
        rw [he] at h; cases h
      | some u =>
        rw [(hf s).1 u hs] at h
        simp only at h
        cases hr : rest.mapM f with
        | error e => rw [hr] at h; cases h
        | ok us' =>
          rw [hr] at h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          exact ⟨us', rfl, by simp [hs, h], by simp [hs]⟩
  have hl : [scopeSlot ps, scopeSlot rs].filterMap id = (scopeSlot ps).toList ++ (scopeSlot rs).toList := by
    cases scopeSlot ps <;> cases scopeSlot rs <;> rfl
  rw [hl] at h
  obtain ⟨us', h₁, rfl, hp⟩ := one _ _ _ h
  obtain ⟨us'', h₂, rfl, hr⟩ := one (scopeSlot rs) [] us' (by simpa using h₁)
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h₂
  subst h₂
  exact ⟨by simp, hp, hr⟩

set_option linter.unusedSimpArgs false in
/-- On the store of the entities, the runtime test of a link (`linkHolds`) is
    `linkTests`. -/
theorem linkHolds_iff {store : Store} {es : Entities} (hs : Packed.StoreCorr store es)
    (req : Request) {t : Template} {σ : SlotEnv} {ct : PTemplate} {row : PLink}
    {ps rs : ScopeTemplate} (htp : t.principalScope = .principalScope ps)
    (htr : t.resourceScope = .resourceScope rs)
    (hpt : ct.ptest = slotTestOf ps) (hrt : ct.rtest = slotTestOf rs)
    (huids : row.uids = ((scopeSlot ps).bind σ.find?).toList ++ ((scopeSlot rs).bind σ.find?).toList)
    (hbp : ∀ s, scopeSlot ps = some s → (σ.find? s).isSome)
    (hbr : ∀ s, scopeSlot rs = some s → (σ.find? s).isSome) :
    linkHolds store req ct row = linkTests t σ req es := by
  unfold linkHolds linkTests
  simp only [htp, htr]
  have hp := holds_eq hs req (v := .principal) (w := req.principal) (by simp [evaluate]) σ ps
  have hr := holds_eq hs req (v := .resource) (w := req.resource) (by simp [evaluate]) σ rs
  rw [hpt, hrt, huids]
  generalize hor : (scopeSlot rs).bind σ.find? = orr
  have hr' := hr orr hor.symm hbr
  rcases scope_cases σ ps with ⟨hs₁, hs₂, -⟩ | ⟨s, hs₁, ⟨hs₂, -⟩ | ⟨hs₂, -⟩⟩
  · rw [← hp none (by simp [hs₁]) hbp, hs₂, hs₁]
    cases orr <;> simp only [Option.bind_none, Option.toList_none, List.nil_append, List.head?_cons, List.head?_nil, Option.toList_some, Option.toList_none, List.drop_succ_cons, List.drop_zero, List.nil_append] <;> rw [hr']
  all_goals
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hbp s hs₁)
    rw [← hp (some u) (by simp [hs₁, hu]) hbp, hs₂, hs₁]
    simp only [Option.bind_some, hu, Option.toList_some, List.cons_append, List.nil_append,
      List.head?_cons, List.drop_succ_cons, List.drop_zero]
    cases orr <;> simp only [Option.bind_none, Option.toList_none, List.nil_append, List.head?_cons, List.head?_nil, Option.toList_some, Option.toList_none, List.drop_succ_cons, List.drop_zero, List.nil_append] <;> rw [hr']
