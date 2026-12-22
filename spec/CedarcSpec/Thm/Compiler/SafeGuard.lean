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


theorem as_bool_false {r : Result Value} (h : r.as Bool = .ok false) :
    r = .ok (.prim (.bool false)) := by
  rcases r with e | v
  · simp [Result.as] at h
  · rcases v with ⟨b | _ | _ | _⟩ | _ | _ | _ <;> simp_all [Result.as, Coe.coe, Value.asBool]

mutual
/-- The facts about constant conditions that `safeTC` relies on when it skips the unreachable
    branch of an `if` whose condition has type `tt` or `ff`. `safeTC_noErr` only has a typed
    expression that is well typed after `liftBoolTypes`, which turns `tt` and `ff` into
    `anyBool`, so it cannot know that a `tt` condition does not evaluate to `false`. `typeOf_constOK`
    shows that the typed expressions `typeOf` returns satisfy `ConstOK`.

    The `then` branch of an `if` and the right operand of `&&` are typed under the capabilities of
    the condition, which hold only if the condition evaluates to `true`, so their clauses are
    conditional on that. -/
def ConstOK (req : Request) (es : Entities) : TypedExpr → Prop
  | .lit _ _ | .var _ _ => True
  | .ite c t e _ =>
    ConstOK req es c ∧
    (c.typeOf ≠ .bool .ff → evaluate c.toExpr req es = .ok (.prim (.bool true)) →
      ConstOK req es t) ∧
    (c.typeOf ≠ .bool .tt → ConstOK req es e) ∧
    (c.typeOf = .bool .tt → evaluate c.toExpr req es ≠ .ok (.prim (.bool false))) ∧
    (c.typeOf = .bool .ff → evaluate c.toExpr req es ≠ .ok (.prim (.bool true)))
  | .and a b _ =>
    ConstOK req es a ∧ (evaluate a.toExpr req es = .ok (.prim (.bool true)) → ConstOK req es b)
  | .or a b _ => ConstOK req es a ∧ ConstOK req es b
  | .unaryApp _ x _ => ConstOK req es x
  | .binaryApp _ a b _ => ConstOK req es a ∧ ConstOK req es b
  | .getAttr x _ _ => ConstOK req es x
  | .hasAttr x _ _ => ConstOK req es x
  | .extHasAttr x _ _ _ => ConstOK req es x
  | .set xs _ => ConstOKs req es xs
  | .record axs _ => ConstOKr req es axs
  | .call _ xs _ => ConstOKs req es xs

def ConstOKs (req : Request) (es : Entities) : List TypedExpr → Prop
  | [] => True
  | x :: xs => ConstOK req es x ∧ ConstOKs req es xs

def ConstOKr (req : Request) (es : Entities) : List (Attr × TypedExpr) → Prop
  | [] => True
  | (_, x) :: axs => ConstOK req es x ∧ ConstOKr req es axs
end

theorem constOKs_all {req : Request} {es : Entities} : ∀ {ts : List TypedExpr},
    ConstOKs req es ts → ∀ t ∈ ts, ConstOK req es t
  | [], _, t, ht => by simp at ht
  | x :: xs, h, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact constOKs_all h.2 t ht

theorem constOKr_all {req : Request} {es : Entities} : ∀ {axs : List (Attr × TypedExpr)},
    ConstOKr req es axs → ∀ a t, (a, t) ∈ axs → ConstOK req es t
  | [], _, a, t, ht => by simp at ht
  | (b, x) :: axs, h, a, t, ht => by
    rcases List.mem_cons.1 ht with h' | ht
    · cases h'; exact h.1
    · exact constOKr_all h.2 a t ht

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
      safeTC caps t = true → ConstOK req es t → GuardsHold req es caps → NoErr req es t.toExpr
  | .lit _ _, caps, _, _, hco, hg => fun e he => by simp [TypedExpr.toExpr, evaluate] at he
  | .var v _, caps, _, _, hco, hg => fun e he => by cases v <;> simp [TypedExpr.toExpr, evaluate] at he
  | .ite c t f _, caps, hwt, hs, hco, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    obtain ⟨hc, ht, hf⟩ := wt_ite hwt
    simp only [ConstOK] at hco
    obtain ⟨hco₁, hco₂, hco₃, hco₄, hco₅⟩ := hco
    have hs' : safeTC caps c = true ∧
        (c.typeOf ≠ .bool .ff → safeTC (caps ++ guardsT c) t = true) ∧
        (c.typeOf ≠ .bool .tt → safeTC caps f = true) := by
      rw [safeTC] at hs
      split at hs
      · rename_i h
        simp only [Bool.and_eq_true] at hs
        exact ⟨hs.1, fun _ => hs.2, fun hn => absurd h hn⟩
      · rename_i h
        simp only [Bool.and_eq_true] at hs
        exact ⟨hs.1, fun hn => absurd h hn, fun _ => hs.2⟩
      · simp only [Bool.and_eq_true] at hs
        exact ⟨hs.1.1, fun _ => hs.1.2, fun _ => hs.2⟩
    obtain ⟨hsc, hst, hsf⟩ := hs'
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨b, hb, h2⟩
    · rcases as_bool_err h1 with h1 | rfl
      · exact safeTC_noErr henv c caps hc hsc hco₁ hg _ h1
      · exact typeError_not_bad
    · cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h2
        have hne : c.typeOf ≠ .bool .tt := fun h => hco₄ h (as_bool_false hb)
        exact safeTC_noErr henv f caps hf (hsf hne) (hco₃ hne) hg _ h2
      · simp only [↓reduceIte] at h2
        have hne : c.typeOf ≠ .bool .ff := fun h => hco₅ h (as_bool_true hb)
        exact safeTC_noErr henv t (caps ++ guardsT c) ht (hst hne) (hco₂ hne (as_bool_true hb))
          (guardsHold_append hg (eval_true_guards c (as_bool_true hb))) _ h2
  | .and a b _, caps, hwt, hs, hco, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    obtain ⟨ha, hb⟩ := wt_and hwt
    simp only [safeTC, Bool.and_eq_true] at hs
    simp only [ConstOK] at hco
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨b', hb', h2⟩
    · rcases as_bool_err h1 with h1 | rfl
      · exact safeTC_noErr henv a caps ha hs.1 hco.1 hg _ h1
      · exact typeError_not_bad
    · cases b'
      · simp at h2
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
        rcases bind_err h2 with h3 | ⟨b'', -, h4⟩
        · rcases as_bool_err h3 with h3 | rfl
          · exact safeTC_noErr henv b (caps ++ guardsT a) hb hs.2 (hco.2 (as_bool_true hb'))
              (guardsHold_append hg (eval_true_guards a (as_bool_true hb'))) _ h3
          · exact typeError_not_bad
        · cases h4
  | .or a b _, caps, hwt, hs, hco, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    obtain ⟨ha, hb⟩ := wt_or hwt
    simp only [safeTC, Bool.and_eq_true] at hs
    simp only [ConstOK] at hco
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨b', -, h2⟩
    · rcases as_bool_err h1 with h1 | rfl
      · exact safeTC_noErr henv a caps ha hs.1 hco.1 hg _ h1
      · exact typeError_not_bad
    · split at h2
      · cases h2
      · rcases bind_err h2 with h3 | ⟨b'', -, h4⟩
        · rcases as_bool_err h3 with h3 | rfl
          · exact safeTC_noErr henv b caps hb hs.2 hco.2 hg _ h3
          · exact typeError_not_bad
        · cases h4
  | .unaryApp op x _, caps, hwt, hs, hco, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hx := wt_unaryApp hwt
    simp only [safeTC, Bool.and_eq_true] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨v, -, h2⟩
    · exact safeTC_noErr henv x caps hx hs.2 hco hg _ h1
    · rw [apply₁_safe hs.1 h2]; exact typeError_not_bad
  | .binaryApp op a b _, caps, hwt, hs, hco, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    obtain ⟨ha, hb⟩ := wt_binaryApp hwt
    simp only [safeTC, Bool.and_eq_true] at hs
    simp only [ConstOK] at hco
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨v, -, h2⟩
    · exact safeTC_noErr henv a caps ha hs.1.2 hco.1 hg _ h1
    · rcases bind_err h2 with h3 | ⟨w, -, h4⟩
      · exact safeTC_noErr henv b caps hb hs.2 hco.2 hg _ h3
      · rw [apply₂_safe hs.1.1 h4]; exact typeError_not_bad
  | .getAttr x a _, caps, hwt, hs, hco, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hx := wt_getAttr hwt
    simp only [safeTC, Bool.and_eq_true] at hs
    obtain ⟨hr, hsx⟩ := hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨v, hv, h2⟩
    · exact safeTC_noErr henv x caps hx hsx hco hg _ h1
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
  | .hasAttr x a _, caps, hwt, hs, hco, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hx := wt_hasAttr hwt
    simp only [safeTC] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨v, -, h2⟩
    · exact safeTC_noErr henv x caps hx hs hco hg _ h1
    · simp only [hasAttr] at h2
      rcases bind_err h2 with h3 | ⟨r, -, h4⟩
      · rw [attrsOf_err (fun uid => ⟨_, rfl⟩) h3]; exact typeError_not_bad
      · cases h4
  | .extHasAttr x a l _, caps, hwt, hs, hco, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hx := wt_extHasAttr hwt
    simp only [safeTC] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rcases bind_err he with h1 | ⟨v, -, h2⟩
    · exact safeTC_noErr henv x caps hx hs hco hg _ h1
    · rw [show e = .typeError from hasAttrs_loop_err _ h2]; exact typeError_not_bad
  | .set ls _, caps, hwt, hs, hco, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hall := lift_mem (wt_set hwt)
    simp only [safeTC] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rw [List.mapM₁_eq_mapM (fun x => evaluate x req es), List.map₁_eq_map TypedExpr.toExpr,
      mapM_map''] at he
    rcases bind_err he with h1 | ⟨vs, -, h2⟩
    · obtain ⟨t, ht, h⟩ := list_mapM_err h1
      exact safeTC_noErr henv t caps (hall t ht) (safeTsC_all hs t ht) (constOKs_all hco t ht) hg _ h
    · cases h2
  | .record axs _, caps, hwt, hs, hco, hg => by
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
      exact safeTC_noErr henv t caps (hall a t ht) (safeTrC_all hs a t ht) (constOKr_all hco a t ht) hg _ h'
    · cases h2
  | .call f ls _, caps, hwt, hs, hco, hg => by
    simp only [TypedExpr.liftBoolTypes] at hwt
    have hall := lift_mem (wt_call hwt)
    simp only [safeTC, Bool.and_eq_true] at hs
    intro e he
    simp only [TypedExpr.toExpr, evaluate] at he
    rw [List.mapM₁_eq_mapM (fun x => evaluate x req es), List.map₁_eq_map TypedExpr.toExpr,
      mapM_map''] at he
    rcases bind_err he with h1 | ⟨vs, hvs, h2⟩
    · obtain ⟨t, ht, h⟩ := list_mapM_err h1
      exact safeTC_noErr henv t caps (hall t ht) (safeTsC_all hs.2 t ht) (constOKs_all hco t ht) hg _ h
    · rw [call_safe_err hs.1 hvs h2]; exact typeError_not_bad
termination_by t => sizeOf t
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this ⊢; omega)
    | (simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)


/-- Facts given by `typeOf` about the typed condition `tx` of an `if` or of the left operand of `&&`
    that it returned for `x`: if `tx` evaluates to `true`, the capabilities of the next operand
    hold; a `tt` condition does not evaluate to `false`, and a `ff` condition not to `true`. -/
theorem typeOf_guard_facts {req : Request} {es : Entities} {env : TypeEnv} {x : Expr}
    {c c₁ : Capabilities} {tx : TypedExpr}
    (henv : InstanceOfWellFormedEnvironment req es env) (hcap : CapabilitiesInvariant c req es)
    (hty : typeOf x c env = .ok (tx, c₁)) :
    (evaluate tx.toExpr req es = .ok (.prim (.bool true)) → CapabilitiesInvariant (c ∪ c₁) req es) ∧
    (tx.typeOf = .bool .tt → evaluate tx.toExpr req es ≠ .ok (.prim (.bool false))) ∧
    (tx.typeOf = .bool .ff → evaluate tx.toExpr req es ≠ .ok (.prim (.bool true))) := by
  obtain ⟨hgci, v, hev, hinst⟩ := type_of_is_sound hcap henv hty
  rw [← type_of_preserves_evaluation_results hcap henv hty]
  refine ⟨fun h => capability_union_invariant hcap (hgci h), fun htt hf => ?_, fun hff hf => ?_⟩
  · rw [htt] at hinst
    cases instance_of_tt_is_true hinst
    rcases hev with h | h | h | h <;> rw [h] at hf <;> simp at hf
  · rw [hff] at hinst
    cases instance_of_ff_is_false hinst
    rcases hev with h | h | h | h <;> rw [h] at hf <;> simp at hf

theorem typeOf_set_shape {xs : List Expr} {c c' : Capabilities} {env : TypeEnv} {tx : TypedExpr}
    (h : typeOf (.set xs) c env = .ok (tx, c')) :
    ∃ txs ty, tx = .set txs ty ∧
      List.Forall₂ (fun xᵢ txᵢ => ∃ cᵢ, typeOf xᵢ c env = .ok (txᵢ, cᵢ)) xs txs := by
  simp only [typeOf] at h
  cases h₂ : List.mapM₁ xs fun x => justType (typeOf x.val c env) <;> simp [h₂] at h
  rename_i txs
  simp only [typeOfSet] at h
  split at h <;> simp [ok, err] at h
  all_goals
    split at h <;> simp at h
    obtain ⟨hl, -⟩ := h
    exact ⟨_, _, hl.symm, type_of_call_args_inversion h₂⟩

theorem typeOf_extHasAttr_shape {x : Expr} {a : Attr} {l : List Attr} {c c' : Capabilities}
    {env : TypeEnv} {tx : TypedExpr}
    (h : typeOf (.extHasAttr x a l) c env = .ok (tx, c')) :
    ∃ tx₁ c₁ ty, tx = .extHasAttr tx₁ a l ty ∧ typeOf x c env = .ok (tx₁, c₁) := by
  simp only [typeOf] at h
  cases h₂ : typeOf x c env <;> simp [h₂] at h
  rename_i r
  cases h₃ : typeOfExtHasAttr r.1 x (a :: l) c env <;> simp [h₃, ok] at h
  exact ⟨r.1, r.2, _, h.1.symm, by simp⟩

theorem constOKs_of_forall₂ {req : Request} {es : Entities} {env : TypeEnv} {c : Capabilities}
    {xs : List Expr} {txs : List TypedExpr}
    (ih : ∀ x ∈ xs, ∀ c' tx, typeOf x c env = .ok (tx, c') → ConstOK req es tx)
    (h : List.Forall₂ (fun xᵢ txᵢ => ∃ cᵢ, typeOf xᵢ c env = .ok (txᵢ, cᵢ)) xs txs) :
    ConstOKs req es txs := by
  induction h with
  | nil => trivial
  | cons hhd _ ihtl =>
    obtain ⟨c', hc'⟩ := hhd
    exact ⟨ih _ (List.mem_cons_self ..) c' _ hc',
      ihtl fun x hx => ih x (List.mem_cons_of_mem _ hx)⟩

theorem constOKr_of_forall₂ {req : Request} {es : Entities} {env : TypeEnv} {c : Capabilities}
    {axs : List (Attr × Expr)} {atxs : List (Attr × TypedExpr)}
    (ih : ∀ ax ∈ axs, ∀ c' tx, typeOf ax.snd c env = .ok (tx, c') → ConstOK req es tx)
    (h : List.Forall₂ (AttrExprHasAttrType c env) axs atxs) : ConstOKr req es atxs := by
  induction h with
  | nil => trivial
  | cons hhd _ ihtl =>
    obtain ⟨-, c', hc'⟩ := hhd
    exact ⟨ih _ (List.mem_cons_self ..) c' _ hc',
      ihtl fun x hx => ih x (List.mem_cons_of_mem _ hx)⟩

/-- The typed expression that `typeOf` returns satisfies `ConstOK`: the conditions of its `if`s
    and `&&`s that have type `tt` or `ff` evaluate as the type says. -/
theorem typeOf_constOK {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) :
    ∀ (y : Expr) (c c' : Capabilities) (tx : TypedExpr), CapabilitiesInvariant c req es →
      typeOf y c env = .ok (tx, c') → ConstOK req es tx
  | .lit p, c, c', tx, hcap, hty => by
    simp only [typeOf, typeOfLit] at hty
    split at hty <;> simp [ok] at hty
    all_goals first
      | (obtain ⟨rfl, -⟩ := hty; trivial)
      | (split at hty <;> simp [err] at hty
         obtain ⟨rfl, -⟩ := hty; trivial)
  | .var v, c, c', tx, hcap, hty => by
    simp only [typeOf, typeOfVar] at hty
    cases v <;> simp [ok] at hty <;> (obtain ⟨rfl, -⟩ := hty; trivial)
  | .ite x₁ x₂ x₃, c, c', tx, hcap, hty => by
    obtain ⟨tx₁, bty₁, c₁, tx₂, c₂, tx₃, c₃, hsh, h1, hb1, hrest⟩ := type_of_ite_inversion hty
    obtain ⟨hu, htt, hff⟩ := typeOf_guard_facts henv hcap h1
    have ih1 := typeOf_constOK henv x₁ c c₁ tx₁ hcap h1
    rw [hsh]
    simp only [ConstOK]
    cases bty₁ with
    | tt =>
      obtain ⟨h2, -⟩ := hrest
      refine ⟨ih1, fun _ he => typeOf_constOK henv x₂ _ c₂ tx₂ (hu he) h2,
        fun h => absurd hb1 h, fun _ => htt hb1, fun h => (by rw [hb1] at h; cases h)⟩
    | ff =>
      obtain ⟨h3, -⟩ := hrest
      refine ⟨ih1, fun h => absurd hb1 h, fun _ => typeOf_constOK henv x₃ c c₃ tx₃ hcap h3,
        fun h => (by rw [hb1] at h; cases h), fun _ => hff hb1⟩
    | anyBool =>
      obtain ⟨h2, h3, -⟩ := hrest
      refine ⟨ih1, fun _ he => typeOf_constOK henv x₂ _ c₂ tx₂ (hu he) h2,
        fun _ => typeOf_constOK henv x₃ c c₃ tx₃ hcap h3,
        fun h => (by rw [hb1] at h; cases h), fun h => (by rw [hb1] at h; cases h)⟩
  | .and x₁ x₂, c, c', tx, hcap, hty => by
    obtain ⟨tx₁, bty₁, c₁, h1, hb1, hrest⟩ := type_of_and_inversion hty
    obtain ⟨hu, -, -⟩ := typeOf_guard_facts henv hcap h1
    have ih1 := typeOf_constOK henv x₁ c c₁ tx₁ hcap h1
    by_cases hff : bty₁ = BoolType.ff
    · simp only [hff, ↓reduceIte] at hrest
      rw [hrest.1]; exact ih1
    · simp only [hff, ↓reduceIte] at hrest
      obtain ⟨bty, tx₂, bty₂, c₂, hsh, h2, -⟩ := hrest
      rw [hsh]
      exact ⟨ih1, fun he => typeOf_constOK henv x₂ _ c₂ tx₂ (hu he) h2⟩
  | .or x₁ x₂, c, c', tx, hcap, hty => by
    obtain ⟨tx₁, bty₁, c₁, h1, hb1, hrest⟩ := type_of_or_inversion hty
    have ih1 := typeOf_constOK henv x₁ c c₁ tx₁ hcap h1
    by_cases htt : bty₁ = BoolType.tt
    · simp only [htt, ↓reduceIte] at hrest
      rw [hrest.1]; exact ih1
    · simp only [htt, ↓reduceIte] at hrest
      obtain ⟨bty, tx₂, bty₂, c₂, hsh, h2, -⟩ := hrest
      rw [hsh]
      exact ⟨ih1, typeOf_constOK henv x₂ c c₂ tx₂ hcap h2⟩
  | .unaryApp op x₁, c, c', tx, hcap, hty => by
    obtain ⟨-, tx₁, ty, c₁, hsh, h1, -⟩ := type_of_unary_inversion hty
    rw [hsh]
    exact typeOf_constOK henv x₁ c c₁ tx₁ hcap h1
  | .binaryApp op x₁ x₂, c, c', tx, hcap, hty => by
    obtain ⟨tx₁, c₁, tx₂, c₂, h1, h2, ty, hsh⟩ := type_of_binaryApp_inversion hty
    rw [hsh]
    exact ⟨typeOf_constOK henv x₁ c c₁ tx₁ hcap h1, typeOf_constOK henv x₂ c c₂ tx₂ hcap h2⟩
  | .hasAttr x₁ a, c, c', tx, hcap, hty => by
    obtain ⟨-, tx₁, c₁, h1, hsh, -⟩ := type_of_hasAttr_inversion hty
    rw [hsh]
    exact typeOf_constOK henv x₁ c c₁ tx₁ hcap h1
  | .extHasAttr x₁ a l, c, c', tx, hcap, hty => by
    obtain ⟨tx₁, c₁, ty, hsh, h1⟩ := typeOf_extHasAttr_shape hty
    rw [hsh]
    exact typeOf_constOK henv x₁ c c₁ tx₁ hcap h1
  | .getAttr x₁ a, c, c', tx, hcap, hty => by
    obtain ⟨-, tx₁, c₁, h1, hsh, -⟩ := type_of_getAttr_inversion hty
    rw [hsh]
    exact typeOf_constOK henv x₁ c c₁ tx₁ hcap h1
  | .set xs, c, c', tx, hcap, hty => by
    obtain ⟨txs, ty, hsh, hall⟩ := typeOf_set_shape hty
    rw [hsh]
    exact constOKs_of_forall₂
      (fun x hx c'' tx'' h => typeOf_constOK henv x c c'' tx'' hcap h) hall
  | .record axs, c, c', tx, hcap, hty => by
    obtain ⟨-, atxs, hsh, hall⟩ := type_of_record_inversion hty
    rw [hsh]
    exact constOKr_of_forall₂
      (fun ax hx c'' tx'' h => typeOf_constOK henv ax.snd c c'' tx'' hcap h) hall
  | .call f xs, c, c', tx, hcap, hty => by
    obtain ⟨txs, ⟨ty, hsh⟩, hall⟩ := type_of_call_inversion hty
    rw [hsh]
    exact constOKs_of_forall₂
      (fun x hx c'' tx'' h => typeOf_constOK henv x c c'' tx'' hcap h) hall
termination_by y => sizeOf y
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (simp_wf; have := List.sizeOf_snd_lt_sizeOf_list ‹_ ∈ _›; omega)
    | (simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

/-- A typed expression that is `safeTC` with no guard, and the expression it types, raise none of
    the errors the typing allows (`safeT_noErr_of_typeOf` for `safeTC`). -/
theorem safeTC_noErr_of_typeOf {req : Request} {es : Entities} {env : TypeEnv}
    {c c' : Capabilities} {x : Expr} {tx : TypedExpr}
    (henv : InstanceOfWellFormedEnvironment req es env) (hcap : CapabilitiesInvariant c req es)
    (hty : typeOf (Merged.subst env x) c env = .ok (tx, c')) (hs : safeTC [] tx = true) :
    NoErr req es x := by
  have hn := safeTC_noErr henv tx [] (typechecked_is_well_typed_after_lifting hty) hs
    (typeOf_constOK henv _ _ _ tx hcap hty) guardsHold_nil
  intro e he
  apply hn e
  rw [← type_of_preserves_evaluation_results hcap henv hty, Merged.eval_subst henv]
  exact he

end Cedarc.DecisionPath
