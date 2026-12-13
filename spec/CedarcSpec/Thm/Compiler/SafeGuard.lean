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
  CedarcSpec.Thm.Compiler.SafeGuard — a typed expression that is `safeTC` under the reads that
  an earlier conjunct guards (`Exec/Safe.lean`) raises none of the errors Cedar's typing allows
  (`safeTC_noErr`).

  An entity attribute read can raise `entityDoesNotExist`. In `x has a && x.a == 1`, the read
  runs only if `x has a` evaluated to `true`, and `has` is `true` only if `x` is an entity in the
  store, or a record, that has `a` (`hasAttr_true`). `safeTC caps` takes the reads `caps` as safe,
  and `guardsT` gives the `has` tests of the conjuncts of the left operand of an `&&` or of the
  condition of an `if` for the right operand or the `then` branch (`eval_true_guards`). `GuardsHold`
  is the invariant: each guarded expression evaluates to a value that has the attribute in the
  strict lookup `Entities.attrs`.

  Not a `module`: Cedar's typing theorems are in non-module files.
-/
import CedarcSpec.Thm.Compiler.Safe

namespace Cedarc.DecisionPath
open Cedar.Spec Cedar.Data Cedar.Validation Cedar.Thm

/-- The reads in `caps` are guarded: each expression evaluates to a value with the attribute, and the
    entity, if it is one, is in the store. -/
def GuardsHold (req : Request) (es : Entities) (caps : List (Expr × Attr)) : Prop :=
  ∀ g ∈ caps, ∃ v r, evaluate g.1 req es = .ok v ∧ attrsOf v es.attrs = .ok r ∧ r.contains g.2 = true

theorem guardsHold_nil {req : Request} {es : Entities} : GuardsHold req es [] :=
  fun g hg => by cases hg

theorem guardsHold_append {req : Request} {es : Entities} {c₁ c₂ : List (Expr × Attr)}
    (h₁ : GuardsHold req es c₁) (h₂ : GuardsHold req es c₂) : GuardsHold req es (c₁ ++ c₂) := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h

/-- A `has` that is true: the attribute is there, and the entity is in the store. -/
theorem hasAttr_true {v : Value} {a : Attr} {es : Entities}
    (h : hasAttr v a es = .ok (.prim (.bool true))) :
    ∃ r, attrsOf v es.attrs = .ok r ∧ r.contains a = true := by
  unfold hasAttr at h
  cases v with
  | prim p =>
    cases p with
    | entityUID uid =>
      simp only [attrsOf, bind, Except.bind, Except.ok.injEq, Value.prim.injEq, Prim.bool.injEq] at h
      unfold Entities.attrsOrEmpty at h
      cases hf : es.find? uid with
      | none => rw [hf] at h; simp [Map.contains, Map.find?, Map.empty] at h
      | some d =>
        rw [hf] at h
        exact ⟨d.attrs, by simp [attrsOf, Entities.attrs, Map.findOrErr, hf, bind, Except.bind], h⟩
    | _ => simp [attrsOf, bind, Except.bind] at h
  | record r => 
    simp only [attrsOf, bind, Except.bind] at h
    simp only [Except.ok.injEq, Value.prim.injEq, Prim.bool.injEq] at h
    exact ⟨r, rfl, h⟩
  | _ => simp [attrsOf, bind, Except.bind] at h

theorem eval_and_true {a b : Expr} {req : Request} {es : Entities}
    (h : evaluate (.and a b) req es = .ok (.prim (.bool true))) :
    evaluate a req es = .ok (.prim (.bool true)) ∧ evaluate b req es = .ok (.prim (.bool true)) := by
  simp only [evaluate] at h
  generalize evaluate a req es = ra at h ⊢
  generalize evaluate b req es = rb at h ⊢
  rcases ra with e | va
  · simp [Result.as, bind, Except.bind] at h
  · rcases va with ⟨b1 | _ | _ | _⟩ | _ | _ | _ <;>
    rcases rb with e' | vb <;>
    (try rcases vb with ⟨b2 | _ | _ | _⟩ | _ | _ | _) <;>
    (try cases b1) <;> (try cases b2) <;>
    simp_all [Result.as, Coe.coe, Value.asBool, bind, Except.bind, pure, Except.pure]

theorem as_bool_true {r : Result Value} (h : r.as Bool = .ok true) : r = .ok (.prim (.bool true)) := by
  rcases r with e | v
  · simp [Result.as] at h
  · rcases v with ⟨b | _ | _ | _⟩ | _ | _ | _ <;> simp_all [Result.as, Coe.coe, Value.asBool]

theorem eval_true_guards {req : Request} {es : Entities} :
    ∀ t : TypedExpr, evaluate t.toExpr req es = .ok (.prim (.bool true)) →
      GuardsHold req es (guardsT t)
  | .hasAttr x a _, h => by
    simp only [guardsT]
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    simp only [TypedExpr.toExpr, evaluate] at h
    cases hx : evaluate x.toExpr req es with
    | error e => rw [hx] at h; simp [bind, Except.bind] at h
    | ok v =>
      rw [hx] at h
      obtain ⟨r, hr, hc⟩ := hasAttr_true (by simpa [bind, Except.bind] using h)
      exact ⟨v, r, rfl, hr, hc⟩
  | .and a b _, h => by
    simp only [guardsT]
    simp only [TypedExpr.toExpr] at h
    obtain ⟨h1, h2⟩ := eval_and_true h
    exact guardsHold_append (eval_true_guards a h1) (eval_true_guards b h2)
  | .lit _ _, _ | .var _ _, _ | .ite _ _ _ _, _ | .or _ _ _, _ | .unaryApp _ _ _, _
  | .binaryApp _ _ _ _, _ | .getAttr _ _ _, _ | .extHasAttr _ _ _ _, _ | .set _ _, _
  | .record _ _, _ | .call _ _ _, _ => by
    simp only [guardsT]; exact guardsHold_nil
termination_by t => sizeOf t
decreasing_by all_goals (simp_wf; omega)


theorem safeTsC_all {caps : List (Expr × Attr)} : ∀ {ts : List TypedExpr}, safeTsC caps ts = true →
    ∀ t ∈ ts, safeTC caps t = true
  | [], _, t, ht => by simp at ht
  | x :: xs, h, t, ht => by
    simp only [safeTsC, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact safeTsC_all h.2 t ht

theorem safeTrC_all {caps : List (Expr × Attr)} : ∀ {axs : List (Attr × TypedExpr)},
    safeTrC caps axs = true → ∀ a t, (a, t) ∈ axs → safeTC caps t = true
  | [], _, a, t, ht => by simp at ht
  | (b, x) :: axs, h, a, t, ht => by
    simp only [safeTrC, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with h' | ht
    · cases h'; exact h.1
    · exact safeTrC_all h.2 a t ht

theorem safeTC_noErr {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) :
    ∀ (t : TypedExpr) (caps : List (Expr × Attr)), TypedExpr.WellTyped env t.liftBoolTypes →
      safeTC caps t = true → GuardsHold req es caps → NoErr req es t.toExpr
  | .lit _ _, caps, _, _, hg => fun e he => by simp [TypedExpr.toExpr, evaluate] at he
  | .var v _, caps, _, _, hg => fun e he => by cases v <;> simp [TypedExpr.toExpr, evaluate] at he
  | .ite c t f _, caps, hwt, hs, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    obtain ⟨hc, ht, hf⟩ := wt_ite hwt
    simp only [safeTC, Bool.and_eq_true] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨b, hb, h2⟩
    · rcases as_bool_err h1 with h1 | rfl
      · exact safeTC_noErr henv c caps hc hs.1.1 hg _ h1
      · exact typeError_not_bad
    · cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h2
        exact safeTC_noErr henv f caps hf hs.2 hg _ h2
      · simp only [↓reduceIte] at h2
        exact safeTC_noErr henv t (caps ++ guardsT c) ht hs.1.2
          (guardsHold_append hg (eval_true_guards c (as_bool_true hb))) _ h2
  | .and a b _, caps, hwt, hs, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    obtain ⟨ha, hb⟩ := wt_and hwt
    simp only [safeTC, Bool.and_eq_true] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨b', hb', h2⟩
    · rcases as_bool_err h1 with h1 | rfl
      · exact safeTC_noErr henv a caps ha hs.1 hg _ h1
      · exact typeError_not_bad
    · cases b'
      · simp at h2
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
        rcases bind_err h2 with h3 | ⟨b'', -, h4⟩
        · rcases as_bool_err h3 with h3 | rfl
          · exact safeTC_noErr henv b (caps ++ guardsT a) hb hs.2
              (guardsHold_append hg (eval_true_guards a (as_bool_true hb'))) _ h3
          · exact typeError_not_bad
        · cases h4
  | .or a b _, caps, hwt, hs, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    obtain ⟨ha, hb⟩ := wt_or hwt
    simp only [safeTC, Bool.and_eq_true] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨b', -, h2⟩
    · rcases as_bool_err h1 with h1 | rfl
      · exact safeTC_noErr henv a caps ha hs.1 hg _ h1
      · exact typeError_not_bad
    · split at h2
      · cases h2
      · rcases bind_err h2 with h3 | ⟨b'', -, h4⟩
        · rcases as_bool_err h3 with h3 | rfl
          · exact safeTC_noErr henv b caps hb hs.2 hg _ h3
          · exact typeError_not_bad
        · cases h4
  | .unaryApp op x _, caps, hwt, hs, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hx := wt_unaryApp hwt
    simp only [safeTC, Bool.and_eq_true] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨v, -, h2⟩
    · exact safeTC_noErr henv x caps hx hs.2 hg _ h1
    · rw [apply₁_safe hs.1 h2]; exact typeError_not_bad
  | .binaryApp op a b _, caps, hwt, hs, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    obtain ⟨ha, hb⟩ := wt_binaryApp hwt
    simp only [safeTC, Bool.and_eq_true] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨v, -, h2⟩
    · exact safeTC_noErr henv a caps ha hs.1.2 hg _ h1
    · rcases bind_err h2 with h3 | ⟨w, -, h4⟩
      · exact safeTC_noErr henv b caps hb hs.2 hg _ h3
      · rw [apply₂_safe hs.1.1 h4]; exact typeError_not_bad
  | .getAttr x a _, caps, hwt, hs, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hx := wt_getAttr hwt
    simp only [safeTC, Bool.and_eq_true] at hs
    obtain ⟨hr, hsx⟩ := hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨v, hv, h2⟩
    · exact safeTC_noErr henv x caps hx hsx hg _ h1
    · rcases Bool.or_eq_true_iff.1 hr with hr | hcap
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
      · obtain ⟨v', r, hv', hr', hc⟩ := hg _ (List.contains_iff_mem.1 hcap)
        rw [hv] at hv'
        cases hv'
        simp only [getAttr, bind, Except.bind, hr'] at h2
        cases hf : r.find? a with
        | none => simp [Map.contains, hf] at hc
        | some w => simp [Map.findOrErr, hf] at h2
  | .hasAttr x a _, caps, hwt, hs, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hx := wt_hasAttr hwt
    simp only [safeTC] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨v, -, h2⟩
    · exact safeTC_noErr henv x caps hx hs hg _ h1
    · simp only [hasAttr] at h2
      rcases bind_err h2 with h3 | ⟨r, -, h4⟩
      · rw [attrsOf_err (fun uid => ⟨_, rfl⟩) h3]; exact typeError_not_bad
      · cases h4
  | .extHasAttr x a l _, caps, hwt, hs, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hx := wt_extHasAttr hwt
    simp only [safeTC] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨v, -, h2⟩
    · exact safeTC_noErr henv x caps hx hs hg _ h1
    · rw [show e = .typeError from hasAttrs_loop_err _ h2]; exact typeError_not_bad
  | .set ls _, caps, hwt, hs, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hall := lift_mem (wt_set hwt)
    simp only [safeTC] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rw [List.mapM₁_eq_mapM (fun x => evaluate x req es), List.map₁_eq_map TypedExpr.toExpr,
      mapM_map''] at he
    rcases bind_err he with h1 | ⟨vs, -, h2⟩
    · obtain ⟨t, ht, h⟩ := list_mapM_err h1
      exact safeTC_noErr henv t caps (hall t ht) (safeTsC_all hs t ht) hg _ h
    · cases h2
  | .record axs _, caps, hwt, hs, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hall := lift_mem_rec (wt_record hwt)
    simp only [safeTC] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rw [List.mapM₂_eq_mapM (fun p : Attr × Expr => bindAttr p.1 (evaluate p.2 req es)),
      List.map₂_eq_map (fun p : Attr × TypedExpr => (p.1, p.2.toExpr)), mapM_map''] at he
    rcases bind_err he with h1 | ⟨vs, -, h2⟩
    · obtain ⟨⟨a, t⟩, ht, h⟩ := list_mapM_err h1
      have h' : evaluate t.toExpr req es = .error e := by
        revert h; simp only [bindAttr]
        cases evaluate t.toExpr req es <;> simp [bind, Except.bind, pure, Except.pure]
      exact safeTC_noErr henv t caps (hall a t ht) (safeTrC_all hs a t ht) hg _ h'
    · cases h2
  | .call f ls _, caps, hwt, hs, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hall := lift_mem (wt_call hwt)
    simp only [safeTC, Bool.and_eq_true] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rw [List.mapM₁_eq_mapM (fun x => evaluate x req es), List.map₁_eq_map TypedExpr.toExpr,
      mapM_map''] at he
    rcases bind_err he with h1 | ⟨vs, hvs, h2⟩
    · obtain ⟨t, ht, h⟩ := list_mapM_err h1
      exact safeTC_noErr henv t caps (hall t ht) (safeTsC_all hs.2 t ht) hg _ h
    · rw [call_safe_err hs.1 hvs h2]; exact typeError_not_bad
termination_by t => sizeOf t
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this ⊢; omega)
    | (simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)


/-- A typed expression that is `safeTC` with no guard, and the expression it types, raise none of
    the errors the typing allows (`safeT_noErr_of_typeOf` for `safeTC`). -/
theorem safeTC_noErr_of_typeOf {req : Request} {es : Entities} {env : TypeEnv}
    {c c' : Capabilities} {x : Expr} {tx : TypedExpr}
    (henv : InstanceOfWellFormedEnvironment req es env) (hcap : CapabilitiesInvariant c req es)
    (hty : typeOf (Merged.subst env x) c env = .ok (tx, c')) (hs : safeTC [] tx = true) :
    NoErr req es x := by
  have hn := safeTC_noErr henv tx [] (typechecked_is_well_typed_after_lifting hty) hs guardsHold_nil
  intro e he
  apply hn e
  rw [← type_of_preserves_evaluation_results hcap henv hty, Merged.eval_subst henv]
  exact he

end Cedarc.DecisionPath
