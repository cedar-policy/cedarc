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
  CedarcSpec.Thm.Compiler.Safe — a `safeT` typed expression (`Exec/Safe.lean`)
  raises none of the errors Cedar's typing allows (`safeT_noErr`), so an
  expression whose typing is `safeT` and typed `true` (`false`) evaluates to
  `true` (`false`) (`bool_value`).

  Not a `module`: Cedar's typing theorems are in non-module files.
-/
import CedarcSpec.Exec.Safe
import CedarcSpec.Exec.MergedTyping
import Cedar.Thm.Validation.Typechecker
import Cedar.Thm.Validation.SubstituteAction
import Cedar.Thm.Validation.Validator
import Cedar.Thm.Data.Set
import Cedar.Thm.WellTyped.Expr
import Cedar.Thm.WellTyped.Expr.Typechecking

namespace Cedarc.Merged
open Cedar.Spec Cedar.Data Cedar.Validation Cedar.Thm

/-- Substituting the action of the environment does not change evaluation. -/
theorem eval_subst {env : TypeEnv} {req : Request} {es : Entities}
    (henv : InstanceOfWellFormedEnvironment req es env) (x : Expr) :
    evaluate (subst env x) req es = evaluate x req es := by
  rw [subst, ← action_matches_env henv]
  exact substitute_action_preserves_evaluation x req es

end Cedarc.Merged

namespace Cedarc.DecisionPath
open Cedar.Spec Cedar.Data Cedar.Validation Cedar.Thm

/-- The errors Cedar's typing allows (`EvaluatesTo`). -/
def Bad (e : Error) : Prop :=
  e = .entityDoesNotExist ∨ e = .extensionError ∨ e = .arithBoundsError

/-- An expression raises none of the errors the typing allows. -/
def NoErr (req : Request) (es : Entities) (x : Expr) : Prop :=
  ∀ e, evaluate x req es = .error e → ¬ Bad e

theorem typeError_not_bad : ¬ Bad .typeError := by simp [Bad]

theorem as_bool_err {r : Result Value} {e : Error} (h : r.as Bool = .error e) :
    r = .error e ∨ e = .typeError := by
  cases r with
  | error e' => simp [Result.as] at h; exact Or.inl (by rw [h])
  | ok v =>
    right
    rcases v with ⟨⟨_ | _⟩ | _ | _ | _⟩ | _ | _ | _ <;>
      simp [Result.as, Coe.coe, Value.asBool] at h <;> exact h.symm

theorem and_noErr {req : Request} {es : Entities} {a b : Expr} (ha : NoErr req es a)
    (hb : NoErr req es b) : NoErr req es (.and a b) := by
  intro e he
  simp only [evaluate, bind, Except.bind] at he
  split at he
  · rename_i e' hae
    cases he
    rcases as_bool_err hae with h | rfl
    · exact ha _ h
    · exact typeError_not_bad
  · split at he
    · cases he
    · split at he
      · rename_i e' hbe
        cases he
        rcases as_bool_err hbe with h | rfl
        · exact hb _ h
        · exact typeError_not_bad
      · cases he

/-! ### Safe expressions raise none of the errors the typing allows -/

theorem apply₁_safe {op : UnaryOp} {v : Value} {e : Error} (hop : safeOp₁ op = true)
    (h : apply₁ op v = .error e) : e = .typeError := by
  cases op <;> simp [safeOp₁] at hop <;> unfold apply₁ at h <;> split at h <;> simp_all

theorem inₛ_err {uid : EntityUID} {vs : Set Value} {es : Entities} {e : Error}
    (h : inₛ uid vs es = .error e) : e = .typeError := by
  unfold inₛ at h
  simp only [bind, Except.bind] at h
  split at h
  · rename_i e' he'
    cases h
    unfold Set.mapOrErr at he'
    split at he' <;> simp_all
  · cases h

theorem apply₂_safe {op : BinaryOp} {v w : Value} {es : Entities} {e : Error}
    (hop : safeOp₂ op = true) (h : apply₂ op v w es = .error e) : e = .typeError := by
  cases op <;> simp [safeOp₂] at hop <;> unfold apply₂ at h <;> split at h
  all_goals first | exact inₛ_err h | simp_all [hasTag]

theorem attrsOf_err {v : Value} {f : EntityUID → Result (Map Attr Value)} {e : Error}
    (hf : ∀ uid, ∃ r, f uid = .ok r) (h : attrsOf v f = .error e) : e = .typeError := by
  unfold attrsOf at h
  split at h
  · cases h
  · rename_i uid; obtain ⟨r, hr⟩ := hf uid; rw [hr] at h; cases h
  · cases h; rfl

theorem hasAttrs_loop_err {es : Entities} {e : Error} :
    ∀ (attrs : List Attr) {v : Value}, hasAttrs.loop v attrs es = .error e → e = .typeError := by
  intro attrs
  induction attrs with
  | nil => intro v h; simp [hasAttrs.loop] at h
  | cons a attrs ih =>
    intro v
    intro h
    unfold hasAttrs.loop at h
    split at h
    · split at h
      · exact ih h
      · cases h
    · cases h; rfl

theorem bind_err {α β : Type} {x : Except Error α} {f : α → Except Error β} {e : Error}
    (h : (x >>= f) = .error e) : x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x with
  | error e' => left; simpa [bind, Except.bind] using h
  | ok a => right; exact ⟨a, rfl, by simpa [bind, Except.bind] using h⟩

/-! ### Inversion of `WellTyped` -/

theorem wt_ite {env : TypeEnv} {c t e : TypedExpr} {ty : CedarType}
    (h : TypedExpr.WellTyped env (.ite c t e ty)) :
    TypedExpr.WellTyped env c ∧ TypedExpr.WellTyped env t ∧ TypedExpr.WellTyped env e := by
  cases h <;> refine ⟨?_, ?_, ?_⟩ <;> assumption

theorem wt_and {env : TypeEnv} {a b : TypedExpr} {ty : CedarType}
    (h : TypedExpr.WellTyped env (.and a b ty)) :
    TypedExpr.WellTyped env a ∧ TypedExpr.WellTyped env b := by
  cases h <;> refine ⟨?_, ?_⟩ <;> assumption

theorem wt_or {env : TypeEnv} {a b : TypedExpr} {ty : CedarType}
    (h : TypedExpr.WellTyped env (.or a b ty)) :
    TypedExpr.WellTyped env a ∧ TypedExpr.WellTyped env b := by
  cases h <;> refine ⟨?_, ?_⟩ <;> assumption

theorem wt_unaryApp {env : TypeEnv} {op : UnaryOp} {x : TypedExpr} {ty : CedarType}
    (h : TypedExpr.WellTyped env (.unaryApp op x ty)) : TypedExpr.WellTyped env x := by
  cases h <;> assumption

theorem wt_binaryApp {env : TypeEnv} {op : BinaryOp} {a b : TypedExpr} {ty : CedarType}
    (h : TypedExpr.WellTyped env (.binaryApp op a b ty)) :
    TypedExpr.WellTyped env a ∧ TypedExpr.WellTyped env b := by
  cases h <;> refine ⟨?_, ?_⟩ <;> assumption

theorem wt_getAttr {env : TypeEnv} {x : TypedExpr} {a : Attr} {ty : CedarType}
    (h : TypedExpr.WellTyped env (.getAttr x a ty)) : TypedExpr.WellTyped env x := by
  cases h <;> assumption

theorem wt_hasAttr {env : TypeEnv} {x : TypedExpr} {a : Attr} {ty : CedarType}
    (h : TypedExpr.WellTyped env (.hasAttr x a ty)) : TypedExpr.WellTyped env x := by
  cases h <;> assumption

theorem wt_extHasAttr {env : TypeEnv} {x : TypedExpr} {a : Attr} {ats : List Attr}
    {ty : CedarType} (h : TypedExpr.WellTyped env (.extHasAttr x a ats ty)) :
    TypedExpr.WellTyped env x := by
  cases h <;> assumption

theorem wt_set {env : TypeEnv} {ls : List TypedExpr} {ty : CedarType}
    (h : TypedExpr.WellTyped env (.set ls ty)) : ∀ x ∈ ls, TypedExpr.WellTyped env x := by
  cases h; assumption

theorem wt_record {env : TypeEnv} {m : List (Attr × TypedExpr)} {ty : CedarType}
    (h : TypedExpr.WellTyped env (.record m ty)) :
    ∀ k v, (k, v) ∈ m → TypedExpr.WellTyped env v := by
  cases h; assumption

theorem wt_call {env : TypeEnv} {f : ExtFun} {args : List TypedExpr} {ty : CedarType}
    (h : TypedExpr.WellTyped env (.call f args ty)) : ∀ x ∈ args, TypedExpr.WellTyped env x := by
  cases h; assumption

/-! ### Helpers -/

theorem list_mapM_err {α β : Type} {f : α → Result β} {xs : List α} {e : Error}
    (h : xs.mapM f = .error e) : ∃ x ∈ xs, f x = .error e := by
  induction xs with
  | nil => simp [pure, Except.pure] at h
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    rcases bind_err h with h1 | ⟨a, -, h2⟩
    · exact ⟨x, by simp, h1⟩
    · rcases bind_err h2 with h3 | ⟨b, -, h4⟩
      · obtain ⟨y, hy, hy'⟩ := ih h3
        exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩
      · simp [pure, Except.pure] at h4

theorem mapM_map'' {α γ β : Type} (g : α → γ) (f : γ → Result β) :
    ∀ (xs : List α), (xs.map g).mapM f = xs.mapM (fun x => f (g x))
  | [] => rfl
  | x :: xs => by simp [List.mapM_cons, mapM_map'' g f xs]

theorem safeTs_all : ∀ {ts : List TypedExpr}, safeTs ts = true → ∀ t ∈ ts, safeT t = true
  | [], _, t, ht => by simp at ht
  | x :: xs, h, t, ht => by
    simp only [safeTs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact safeTs_all h.2 t ht

theorem safeTr_all : ∀ {axs : List (Attr × TypedExpr)}, safeTr axs = true →
    ∀ a t, (a, t) ∈ axs → safeT t = true
  | [], _, a, t, ht => by simp at ht
  | (b, x) :: axs, h, a, t, ht => by
    simp only [safeTr, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with h' | ht
    · cases h'; exact h.1
    · exact safeTr_all h.2 a t ht

theorem litStr_some : ∀ {ts : List TypedExpr} {s : String}, litStr ts = some s →
    ∃ ty, ts = [.lit (.string s) ty]
  | [.lit (.string s') ty], s, h => by
    simp only [litStr, Option.some.injEq] at h; subst h; exact ⟨ty, rfl⟩
  | [], _, h | [.lit (.int _) _], _, h | [.lit (.bool _) _], _, h
  | [.lit (.entityUID _) _], _, h | [.var _ _], _, h | [.ite ..], _, h | [.and ..], _, h
  | [.or ..], _, h | [.unaryApp ..], _, h | [.binaryApp ..], _, h | [.getAttr ..], _, h
  | [.hasAttr ..], _, h | [.extHasAttr ..], _, h | [.set ..], _, h | [.record ..], _, h
  | [.call ..], _, h | _ :: _ :: _, _, h => by simp [litStr] at h

/-- A constructor on a literal that parses evaluates to a value. -/
theorem ctor_lit {req : Request} {es : Entities} {ts : List TypedExpr} {vs : List Value}
    {s : String} (hs : litStr ts = some s)
    (hv : ts.mapM (fun t => evaluate t.toExpr req es) = .ok vs) : vs = [.prim (.string s)] := by
  obtain ⟨ty, rfl⟩ := litStr_some hs
  simp [List.mapM_cons, TypedExpr.toExpr, evaluate, pure, Except.pure] at hv
  exact hv.symm

/-- An extension function that `safeCall` accepts raises no error besides
    `typeError`. -/
theorem call_safe_err {req : Request} {es : Entities} {f : ExtFun} {ts : List TypedExpr}
    {vs : List Value} {e : Error} (hc : safeCall f ts = true)
    (hv : ts.mapM (fun t => evaluate t.toExpr req es) = .ok vs) (h : call f vs = .error e) :
    e = .typeError := by
  cases f
  case decimal =>
    simp only [safeCall, Option.any_eq_true] at hc
    obtain ⟨s, hs, hp⟩ := hc
    rw [ctor_lit hs hv] at h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hp
    simp [call, res, Ext.Decimal.decimal, hd] at h
  case ip =>
    simp only [safeCall, Option.any_eq_true] at hc
    obtain ⟨s, hs, hp⟩ := hc
    rw [ctor_lit hs hv] at h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hp
    simp [call, res, hd] at h
  case datetime =>
    simp only [safeCall, Option.any_eq_true] at hc
    obtain ⟨s, hs, hp⟩ := hc
    rw [ctor_lit hs hv] at h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hp
    simp [call, res, hd] at h
  case duration =>
    simp only [safeCall, Option.any_eq_true] at hc
    obtain ⟨s, hs, hp⟩ := hc
    rw [ctor_lit hs hv] at h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hp
    simp [call, res, hd] at h
  case isInRange =>
    match vs, h with
    | target :: r :: rs, h =>
      simp only [call] at h
      split at h
      · rcases bind_err h with h1 | ⟨t, -, h2⟩
        · cases h1
        · rcases bind_err h2 with h3 | ⟨rs', -, h4⟩
          · obtain ⟨x, -, hx⟩ := list_mapM_err h3
            split at hx <;> simp_all
          · cases h4
      · simp_all
    | [], h | [_], h => simp [call] at h; exact h.symm
  all_goals first
    | (simp [safeCall] at hc; done)
    | (unfold call at h; split at h <;> simp_all)

/-- The values of the elements of a set, record or call literal are the values
    of `evaluate` on the elements. -/
theorem lift_mem {env : TypeEnv} {ls : List TypedExpr}
    (h : ∀ x ∈ ls.map₁ (fun ⟨e, _⟩ => e.liftBoolTypes), TypedExpr.WellTyped env x) :
    ∀ x ∈ ls, TypedExpr.WellTyped env x.liftBoolTypes := by
  rw [List.map₁_eq_map TypedExpr.liftBoolTypes] at h
  intro x hx
  exact h _ (List.mem_map.2 ⟨x, hx, rfl⟩)

theorem lift_mem_rec {env : TypeEnv} {axs : List (Attr × TypedExpr)}
    (h : ∀ k v, (k, v) ∈ axs.map₂ (fun ⟨(a, e), _⟩ => (a, e.liftBoolTypes)) →
      TypedExpr.WellTyped env v) :
    ∀ a x, (a, x) ∈ axs → TypedExpr.WellTyped env x.liftBoolTypes := by
  rw [List.map₂_eq_map (fun p : Attr × TypedExpr => (p.1, p.2.liftBoolTypes))] at h
  intro a x hx
  exact h a _ (List.mem_map.2 ⟨(a, x), hx, rfl⟩)

theorem safeT_noErr {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) :
    ∀ (t : TypedExpr), TypedExpr.WellTyped env t.liftBoolTypes → safeT t = true →
      NoErr req es t.toExpr
  | .lit _ _, _, _ => fun e he => by simp [TypedExpr.toExpr, evaluate] at he
  | .var v _, _, _ => fun e he => by cases v <;> simp [TypedExpr.toExpr, evaluate] at he
  | .ite c t f _, hwt, hs => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    obtain ⟨hc, ht, hf⟩ := wt_ite hwt
    simp only [safeT, Bool.and_eq_true] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨b, -, h2⟩
    · rcases as_bool_err h1 with h1 | rfl
      · exact safeT_noErr henv c hc hs.1.1 _ h1
      · exact typeError_not_bad
    · split at h2
      · exact safeT_noErr henv t ht hs.1.2 _ h2
      · exact safeT_noErr henv f hf hs.2 _ h2
  | .and a b _, hwt, hs => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    obtain ⟨ha, hb⟩ := wt_and hwt
    simp only [safeT, Bool.and_eq_true] at hs
    simp only [TypedExpr.toExpr]
    exact and_noErr (safeT_noErr henv a ha hs.1) (safeT_noErr henv b hb hs.2)
  | .or a b _, hwt, hs => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    obtain ⟨ha, hb⟩ := wt_or hwt
    simp only [safeT, Bool.and_eq_true] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨b', -, h2⟩
    · rcases as_bool_err h1 with h1 | rfl
      · exact safeT_noErr henv a ha hs.1 _ h1
      · exact typeError_not_bad
    · split at h2
      · cases h2
      · rcases bind_err h2 with h3 | ⟨b'', -, h4⟩
        · rcases as_bool_err h3 with h3 | rfl
          · exact safeT_noErr henv b hb hs.2 _ h3
          · exact typeError_not_bad
        · cases h4
  | .unaryApp op x _, hwt, hs => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hx := wt_unaryApp hwt
    simp only [safeT, Bool.and_eq_true] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨v, -, h2⟩
    · exact safeT_noErr henv x hx hs.2 _ h1
    · rw [apply₁_safe hs.1 h2]; exact typeError_not_bad
  | .binaryApp op a b _, hwt, hs => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    obtain ⟨ha, hb⟩ := wt_binaryApp hwt
    simp only [safeT, Bool.and_eq_true] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨v, -, h2⟩
    · exact safeT_noErr henv a ha hs.1.2 _ h1
    · rcases bind_err h2 with h3 | ⟨w, -, h4⟩
      · exact safeT_noErr henv b hb hs.2 _ h3
      · rw [apply₂_safe hs.1.1 h4]; exact typeError_not_bad
  | .getAttr x a _, hwt, hs => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hx := wt_getAttr hwt
    simp only [safeT, Bool.and_eq_true] at hs
    obtain ⟨hr, hsx⟩ := hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨v, hv, h2⟩
    · exact safeT_noErr henv x hx hsx _ h1
    · have hi := well_typed_is_sound henv hx (by rw [← type_lifting_preserves_expr]; exact hv)
      rw [type_of_after_lifted_is_lifted] at hi
      obtain ⟨r0, hr0⟩ : ∃ r0, x.typeOf = .record r0 := by
        revert hr; cases x.typeOf <;> simp [isRecordTy]
      rw [hr0] at hi
      simp only [CedarType.liftBoolTypes] at hi
      cases hi
      simp only [getAttr, attrsOf, bind, Except.bind, Map.findOrErr] at h2
      split at h2
      · cases h2
      · cases h2; simp [Bad]
  | .hasAttr x a _, hwt, hs => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hx := wt_hasAttr hwt
    simp only [safeT] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨v, -, h2⟩
    · exact safeT_noErr henv x hx hs _ h1
    · simp only [hasAttr] at h2
      rcases bind_err h2 with h3 | ⟨r, -, h4⟩
      · rw [attrsOf_err (fun uid => ⟨_, rfl⟩) h3]; exact typeError_not_bad
      · cases h4
  | .extHasAttr x a l _, hwt, hs => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hx := wt_extHasAttr hwt
    simp only [safeT] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨v, -, h2⟩
    · exact safeT_noErr henv x hx hs _ h1
    · rw [show e = .typeError from hasAttrs_loop_err _ h2]; exact typeError_not_bad
  | .set ls _, hwt, hs => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hall := lift_mem (wt_set hwt)
    simp only [safeT] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rw [List.mapM₁_eq_mapM (fun x => evaluate x req es), List.map₁_eq_map TypedExpr.toExpr,
      mapM_map''] at he
    rcases bind_err he with h1 | ⟨vs, -, h2⟩
    · obtain ⟨t, ht, h⟩ := list_mapM_err h1
      exact safeT_noErr henv t (hall t ht) (safeTs_all hs t ht) _ h
    · cases h2
  | .record axs _, hwt, hs => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hall := lift_mem_rec (wt_record hwt)
    simp only [safeT] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rw [List.mapM₂_eq_mapM (fun p : Attr × Expr => bindAttr p.1 (evaluate p.2 req es)),
      List.map₂_eq_map (fun p : Attr × TypedExpr => (p.1, p.2.toExpr)), mapM_map''] at he
    rcases bind_err he with h1 | ⟨vs, -, h2⟩
    · obtain ⟨⟨a, t⟩, ht, h⟩ := list_mapM_err h1
      have h' : evaluate t.toExpr req es = .error e := by
        revert h; simp only [bindAttr]
        cases evaluate t.toExpr req es <;> simp [bind, Except.bind, pure, Except.pure]
      exact safeT_noErr henv t (hall a t ht) (safeTr_all hs a t ht) _ h'
    · cases h2
  | .call f ls _, hwt, hs => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hall := lift_mem (wt_call hwt)
    simp only [safeT, Bool.and_eq_true] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rw [List.mapM₁_eq_mapM (fun x => evaluate x req es), List.map₁_eq_map TypedExpr.toExpr,
      mapM_map''] at he
    rcases bind_err he with h1 | ⟨vs, hvs, h2⟩
    · obtain ⟨t, ht, h⟩ := list_mapM_err h1
      exact safeT_noErr henv t (hall t ht) (safeTs_all hs.2 t ht) _ h
    · rw [call_safe_err hs.1 hvs h2]; exact typeError_not_bad
termination_by t => sizeOf t
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this ⊢; omega)
    | (simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

/-- A typed expression that is safe, and the expression it types, raise none of
    the errors the typing allows. The typing is that of `x` with the action of
    `env` substituted, under capabilities that hold. -/
theorem safeT_noErr_of_typeOf {req : Request} {es : Entities} {env : TypeEnv}
    {c c' : Capabilities} {x : Expr} {tx : TypedExpr}
    (henv : InstanceOfWellFormedEnvironment req es env) (hcap : CapabilitiesInvariant c req es)
    (hty : typeOf (Merged.subst env x) c env = .ok (tx, c')) (hs : safeT tx = true) :
    NoErr req es x := by
  have hn := safeT_noErr henv tx (typechecked_is_well_typed_after_lifting hty) hs
  intro e he
  apply hn e
  rw [← type_of_preserves_evaluation_results hcap henv hty, Merged.eval_subst henv]
  exact he

/-- A node whose typing is safe and typed `true` (`b = true`) or `false`
    (`b = false`) evaluates to `b`. -/
theorem bool_value {req : Request} {es : Entities} {env : TypeEnv} {c c' : Capabilities}
    {x : Expr} {tx : TypedExpr} {b : Bool}
    (henv : InstanceOfWellFormedEnvironment req es env) (hcap : CapabilitiesInvariant c req es)
    (hty : typeOf (Merged.subst env x) c env = .ok (tx, c'))
    (hb : tx.typeOf = .bool (if b then .tt else .ff)) (hs : safeT tx = true) :
    evaluate x req es = .ok (.prim (.bool b)) := by
  have ⟨_, v, hv, hi⟩ := type_of_is_sound hcap henv hty
  rw [Merged.subst, ← action_matches_env henv, substitute_action_preserves_evaluates_to] at hv
  rw [hb] at hi
  have hvb : v = .prim (.bool b) := by
    cases b
    · exact instance_of_ff_is_false hi
    · exact instance_of_tt_is_true hi
  subst hvb
  have hn : NoErr req es x := safeT_noErr_of_typeOf henv hcap hty hs
  unfold EvaluatesTo at hv
  rcases hv with h | h | h | h
  · exact absurd (Or.inl rfl) (hn _ h)
  · exact absurd (Or.inr (Or.inl rfl)) (hn _ h)
  · exact absurd (Or.inr (Or.inr rfl)) (hn _ h)
  · exact h

end Cedarc.DecisionPath
