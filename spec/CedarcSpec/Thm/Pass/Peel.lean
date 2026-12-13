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
  CedarcSpec.Thm.Pass.Peel — the leading conjuncts of a policy that cannot raise an error
  are evaluated before its error handler (`Pass.peel`, `Exec/Structure.lean`).

  `Valid req es x m`: `m` is the typing of `x` over some trees, one of which is the tree
  of an environment of the request, under capabilities that hold on it. A block only needs
  this about its policy and its typing. It gives:

  * `Valid.leafOK`: the code compiled from `m` simulates `evaluate x` (`compileAt_sim`);
  * `Valid.and_left`, `Valid.and_right`: the typing of the operands of `x = xl && xr`. The
    right operand is typed under the capabilities the left one gives, so it is valid only on
    a request where the left operand is `true` (`and_right`): in an environment where the
    left operand is typed `false`, the tree of the right one is dead;
  * `Valid.safe_bool`: a left operand whose typing is safe (`safeAnns`) evaluates to a boolean;
  * `Valid.isTrue_eval`: a left operand the typing decides `true` evaluates to `true`.

  From them: `peel_leaves` (`LeavesOK`: the code after a `guard` is correct only where its test
  holds), `peel_compiles` (`LeavesCompile`), `peel_exec` (the run of the peeled code is the run
  of its `tail` where the leading conjuncts hold, and nothing where one is `false`), and
  `peel_bound` (the size).

  Not a `module`: Cedar's typing theorems are in non-module files.
-/
import CedarcSpec.Exec.Structure
import CedarcSpec.Thm.Compilation.CompileTotal
import CedarcSpec.Thm.Compiler.Size
import CedarcSpec.Thm.Compiler.CompileCorrect
import CedarcSpec.Thm.Compiler.SafeGuard
import CedarcSpec.Thm.Program.Assemble
import CedarcSpec.Thm.Program.Size
import CedarcSpec.Thm.MergedTyping.Agree

open Cedarx

namespace Cedarc.Pass
open Cedar.Spec Cedar.Data Cedar.Validation Cedar.Thm
open Cedarc.IR Cedarx.InstrSem Cedarc.Compiler Cedarc.Merged Cedarc.Proof.Merged

/-- `m` is the typing of `x` over trees `ts`, one of which, `k`, is the tree of an environment
    of the request under capabilities `c` that hold. -/
def Valid (req : Request) (es : Entities) (x : Expr) (m : Merged.MTypedExpr) : Prop :=
  ∃ (env : TypeEnv) (ts : List ATree) (k : Nat) (c c' : Capabilities) (tx : TypedExpr),
    InstanceOfWellFormedEnvironment req es env ∧ ts[k]? = some (atype env x c) ∧
    typeOf (subst env x) c env = .ok (tx, c') ∧ CapabilitiesInvariant c req es ∧
    m = merge x ts

/-- The expression a valid typing is of is its `untyped`. -/
theorem Valid.untyped {req : Request} {es : Entities} {x : Expr} {m : Merged.MTypedExpr}
    (h : Valid req es x m) : m.untyped = x := by
  obtain ⟨env, ts, k, c, c', tx, henv, hk, hty, hcap, rfl⟩ := h
  exact untyped_merge x ts

/-- The code compiled from a valid typing simulates `evaluate` of its `untyped`. -/
theorem Valid.leafOK {E : Env} {x : Expr} {m : Merged.MTypedExpr} (hin : InputsCanonical E.req E.es)
    (h : Valid E.req E.es x m) : LeafOK E m.untyped m := by
  rw [h.untyped]
  obtain ⟨env, ts, k, c, c', tx, henv, hk, hty, hcap, rfl⟩ := h
  intro lits base lits' body hc hcode hpre
  have hs := compileAt_sim henv hin x hk hty hcap hc hcode hpre
  refine ⟨fun v hv => ?_, fun e he hne => ?_⟩
  · obtain ⟨-, h⟩ := hs.ok v hv [] ctxOK_nil
    simpa using h
  · simpa using hs.err e he hne [] ctxOK_nil

/-- The typing of a policy over the trees of the environments of `envs`, for a request of one
    of them in which the policy typechecks, is valid. -/
theorem valid_of_typing {p : Policy} {env : TypeEnv} {req : Request} {es : Entities}
    {ts : List ATree} {k : Nat}
    (hk : ts[k]? = some (atype env p.toExpr ∅)) (htc : ∃ tx, typecheckPolicy p env = .ok tx)
    (henv : InstanceOfWellFormedEnvironment req es env) :
    Valid req es p.toExpr (merge p.toExpr ts) := by
  obtain ⟨tx, htc⟩ := htc
  have hty : ∃ c', typeOf (substituteAction env.reqty.action p.toExpr) ∅ env = .ok (tx, c') := by
    unfold typecheckPolicy at htc
    dsimp only at htc
    split at htc
    · next tx₀ cap hty =>
      split at htc
      · cases htc; exact ⟨cap, hty⟩
      · cases htc
    · cases htc
  obtain ⟨c', hty⟩ := hty
  exact ⟨env, ts, k, ∅, c', tx, henv, hk, hty, empty_capabilities_invariant req es, rfl⟩

theorem typeOfAnd_left_bool {r₁ : TypedExpr × Capabilities} {r₂ : ResultType}
    {r : TypedExpr × Capabilities} (h : typeOfAnd r₁ r₂ = .ok r) :
    ∃ bt, r₁.1.typeOf = .bool bt := by
  unfold typeOfAnd at h
  split at h
  · rename_i hff; exact ⟨_, hff⟩
  · rename_i bt hbt; exact ⟨_, hbt⟩
  · simp [err] at h

/-- The operands of a valid `&&`: the left one is valid, and, where it is `true`, so is the
    right one. -/
theorem Valid.and_left {req : Request} {es : Entities} {xl xr : Expr}
    {ml mr : Merged.MTypedExpr} {a : List Merged.Ann}
    (h : Valid req es (.and xl xr) (.and ml mr a)) : Valid req es xl ml := by
  obtain ⟨env, ts, k, c, c', tx, henv, hk, hty, hcap, hm⟩ := h
  rw [merge] at hm
  simp only [MTypedExpr.and.injEq] at hm
  obtain ⟨rfl, -, -⟩ := hm
  rw [subst_and, typeOf] at hty
  obtain ⟨⟨ty₁, c₁⟩, h₁, hand⟩ := except_bind_ok_iff.1 hty
  obtain ⟨hk₀, -⟩ := atype_and (x₂ := xr) h₁
  exact ⟨env, ts.map (·.kid 0), k, c, c₁, ty₁, henv, by rw [kid_get hk, hk₀], h₁, hcap, rfl⟩

theorem Valid.and_right {req : Request} {es : Entities} {xl xr : Expr}
    {ml mr : Merged.MTypedExpr} {a : List Merged.Ann}
    (h : Valid req es (.and xl xr) (.and ml mr a))
    (hl : evaluate xl req es = .ok (.prim (.bool true))) : Valid req es xr mr := by
  obtain ⟨env, ts, k, c, c', tx, henv, hk, hty, hcap, hm⟩ := h
  rw [merge] at hm
  simp only [MTypedExpr.and.injEq] at hm
  obtain ⟨-, rfl, -⟩ := hm
  rw [subst_and, typeOf] at hty
  obtain ⟨⟨ty₁, c₁⟩, h₁, hand⟩ := except_bind_ok_iff.1 hty
  obtain ⟨-, hk₁⟩ := atype_and (x₂ := xr) h₁
  have hn : ty₁.typeOf ≠ .bool .ff := fun h => absurd ((typed_bool henv hcap h₁ hl).1 h) (by decide)
  obtain ⟨⟨ty₂, c₂⟩, h₂⟩ := typeOfAnd_right hand hn
  exact ⟨env, ts.map (·.kid 1), k, c ∪ c₁, c₂, ty₂, henv, by rw [kid_get hk, hk₁ hn], h₂,
    capability_union_invariant hcap ((typed_facts henv hcap h₁).2.2.1 hl), rfl⟩

/-- A valid left operand of `&&` whose typing is safe evaluates to a boolean. -/
theorem Valid.safe_bool {req : Request} {es : Entities} {xl xr : Expr}
    {ml mr : Merged.MTypedExpr} {a : List Merged.Ann}
    (h : Valid req es (.and xl xr) (.and ml mr a)) (hs : safeAnns ml = true) :
    ∃ b, evaluate xl req es = .ok (.prim (.bool b)) := by
  have hl := h.and_left
  obtain ⟨env, ts, k, c, c', tx, henv, hk, hty, hcap, hm⟩ := h
  rw [merge] at hm
  simp only [MTypedExpr.and.injEq] at hm
  obtain ⟨rfl, -, -⟩ := hm
  rw [subst_and, typeOf] at hty
  obtain ⟨⟨ty₁, c₁⟩, h₁, hand⟩ := except_bind_ok_iff.1 hty
  obtain ⟨hk₀, -⟩ := atype_and (x₂ := xr) h₁
  obtain ⟨bt, hbt⟩ := typeOfAnd_left_bool hand
  have hann : slimAnn (some (Except.ok (ty₁, c₁))) ∈ (merge xl (ts.map (·.kid 0))).anns :=
    sann_mem_merge (List.mem_map.2 ⟨_, List.mem_of_getElem? hk, rfl⟩) (by rw [hk₀, atype_ann, h₁])
  have hsafe := List.all_eq_true.1 hs _ hann
  have hn := DecisionPath.safeTC_noErr_of_typeOf henv hcap h₁ (by rwa [annSafe_ok] at hsafe)
  obtain ⟨-, -, -, v, hv, hi⟩ := typed_facts henv hcap h₁
  unfold EvaluatesTo at hv
  rw [hbt] at hi
  obtain ⟨b, rfl⟩ := instance_of_type_bool_is_bool v (.bool bt) hi (by cases bt <;> simp [subty, lub?, lubBool])
  rcases hv with h | h | h | h
  · exact absurd (Or.inl rfl) (hn _ h)
  · exact absurd (Or.inr (Or.inl rfl)) (hn _ h)
  · exact absurd (Or.inr (Or.inr rfl)) (hn _ h)
  · exact ⟨b, h⟩

/-- A valid typing that `isTrue` decides is `true`. -/
theorem Valid.isTrue_eval {req : Request} {es : Entities} {x : Expr} {m : Merged.MTypedExpr}
    (h : Valid req es x m) (ht : Compiler.isTrue m = true) :
    evaluate x req es = .ok (.prim (.bool true)) := by
  obtain ⟨env, ts, k, c, c', tx, henv, hk, hty, hcap, rfl⟩ := h
  by_cases hf : Compiler.foldB (merge x ts) = some true
  · exact foldB_eval henv hk hty hcap hf
  · have hl : ∃ a, merge x ts = .lit (.bool true) a := by
      revert ht
      unfold Compiler.isTrue
      split
      · rename_i a h; exact fun _ => ⟨a, h⟩
      · intro ht; exact absurd (beq_iff_eq.1 ht) hf
    obtain ⟨a, ha⟩ := hl
    cases x <;> simp [merge] at ha
    rename_i p
    obtain ⟨rfl, -⟩ := ha
    simp [evaluate]


/-! ### Leaves -/

theorem Valid.and_shape {req : Request} {es : Entities} {xl xr : Expr} {m : Merged.MTypedExpr}
    (h : Valid req es (.and xl xr) m) : ∃ ml mr a, m = .and ml mr a := by
  obtain ⟨env, ts, k, c, c', tx, henv, hk, hty, hcap, rfl⟩ := h
  exact ⟨_, _, _, rfl⟩

/-- A typing of the shape of `&&` is the typing of an `&&`. -/
theorem Valid.and_of_m {req : Request} {es : Entities} {x : Expr} {ml mr : Merged.MTypedExpr}
    {a : List Merged.Ann} (h : Valid req es x (.and ml mr a)) : ∃ xl xr, x = .and xl xr := by
  obtain ⟨env, ts, k, c, c', tx, henv, hk, hty, hcap, hm⟩ := h
  cases x <;> simp [merge] at hm
  exact ⟨_, _, rfl⟩

/-- The code `peel tail` makes of a valid typing has correct leaves, if `tail` has for the
    typings it is applied to: the code after a `guard` is correct only where the test is
    `true`, which is where the right operand of `&&` is valid. -/
theorem peel_leaves {E : Env} (hin : InputsCanonical E.req E.es) {tail : Merged.MTypedExpr → Code}
    (htail : ∀ x m, Valid E.req E.es x m → LeavesOK E (tail m)) :
    ∀ (x : Expr) (m : Merged.MTypedExpr), Valid E.req E.es x m → LeavesOK E (peel tail m)
  | x, m, h => by
    by_cases hm : ∃ ml mr a, m = .and ml mr a
    · obtain ⟨ml, mr, a, rfl⟩ := hm
      obtain ⟨xl, xr, rfl⟩ := h.and_of_m
      have hu := h.and_left.untyped
      subst hu
      rw [peel.eq_1]
      split
      · exact peel_leaves hin htail xr mr (h.and_right (h.and_left.isTrue_eval ‹_›))
      · split
        · exact ⟨h.and_left.leafOK hin, fun hl => peel_leaves hin htail xr mr (h.and_right hl)⟩
        · exact htail _ _ h
    · rw [peel.eq_2 tail m (fun ml mr a hm' => hm ⟨ml, mr, a, hm'⟩)]
      exact htail x m h
termination_by _ m => sizeOf m
decreasing_by all_goals (simp_wf; subst_vars; simp; omega)

/-! ### Compilation -/

/-- `m` is the typing of `x` over trees each of which is dead or a successful typing: it
    compiles (`Compiler.compileAtL_total`). -/
def Compilable (x : Expr) (m : Merged.MTypedExpr) : Prop :=
  ∃ ts : List ATree, (∀ t ∈ ts, Compiler.Good x t) ∧ m = merge x ts

/-- The merged typing of `x` over environments in which `x` typechecks compiles. -/
theorem compilable_typed {x : Expr} {envs : List TypeEnv}
    (h : ∀ env ∈ envs, ∃ r, typeOf (subst env x) ∅ env = .ok r) :
    Compilable x (merge x (envs.map fun env => atype env x ∅)) :=
  ⟨_, fun t ht => by
    obtain ⟨env, henv, rfl⟩ := List.mem_map.1 ht
    obtain ⟨r, hr⟩ := h env henv
    exact Or.inr ⟨env, ∅, r, rfl, hr⟩, rfl⟩

theorem Compilable.total {x : Expr} {m : Merged.MTypedExpr} (h : Compilable x m) :
    ∀ (lits : Array Lit) (base : Nat), ∃ lits' code, compileAtL lits base m = .ok (lits', code) := by
  obtain ⟨ts, hg, rfl⟩ := h
  intro lits base
  exact compileAtL_total x hg

/-- A typing of the shape of `&&` is the typing of an `&&`. -/
theorem Compilable.and_of_m {x : Expr} {ml mr : Merged.MTypedExpr} {a : List Merged.Ann}
    (h : Compilable x (.and ml mr a)) : ∃ xl xr, x = .and xl xr := by
  obtain ⟨ts, -, hm⟩ := h
  cases x <;> simp [merge] at hm
  exact ⟨_, _, rfl⟩

theorem Compilable.and_shape {xl xr : Expr} {m : Merged.MTypedExpr} (h : Compilable (.and xl xr) m) :
    ∃ ml mr a, m = .and ml mr a := by
  obtain ⟨ts, -, rfl⟩ := h
  exact ⟨_, _, _, rfl⟩

theorem Compilable.and_left {xl xr : Expr} {ml mr : Merged.MTypedExpr} {a : List Merged.Ann}
    (h : Compilable (.and xl xr) (.and ml mr a)) : Compilable xl ml := by
  obtain ⟨ts, hg, hm⟩ := h
  rw [merge] at hm
  simp only [MTypedExpr.and.injEq] at hm
  obtain ⟨rfl, -, -⟩ := hm
  refine ⟨ts.map (·.kid 0), fun t ht => ?_, rfl⟩
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
  exact (good_and (hg t' ht')).1

theorem Compilable.and_right {xl xr : Expr} {ml mr : Merged.MTypedExpr} {a : List Merged.Ann}
    (h : Compilable (.and xl xr) (.and ml mr a)) : Compilable xr mr := by
  obtain ⟨ts, hg, hm⟩ := h
  rw [merge] at hm
  simp only [MTypedExpr.and.injEq] at hm
  obtain ⟨-, rfl, -⟩ := hm
  refine ⟨ts.map (·.kid 1), fun t ht => ?_, rfl⟩
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
  exact (good_and (hg t' ht')).2

/-- The code `peel tail` makes of a typing that compiles compiles, if `tail` does. -/
theorem peel_compiles {tail : Merged.MTypedExpr → Code}
    (htail : ∀ x m, Compilable x m → LeavesCompile (tail m)) :
    ∀ (x : Expr) (m : Merged.MTypedExpr), Compilable x m → LeavesCompile (peel tail m)
  | x, m, h => by
    by_cases hm : ∃ ml mr a, m = .and ml mr a
    · obtain ⟨ml, mr, a, rfl⟩ := hm
      obtain ⟨xl, xr, rfl⟩ := h.and_of_m
      rw [peel.eq_1]
      split
      · exact peel_compiles htail xr mr h.and_right
      · split
        · exact ⟨h.and_left.total, peel_compiles htail xr mr h.and_right⟩
        · exact htail _ _ h
    · rw [peel.eq_2 tail m (fun ml mr a hm' => hm ⟨ml, mr, a, hm'⟩)]
      exact htail x m h
termination_by _ m => sizeOf m
decreasing_by all_goals (simp_wf; subst_vars; simp; omega)

/-! ### Size -/

theorem mnodes_and (ml mr : Merged.MTypedExpr) (a : List Merged.Ann) :
    mnodes (.and ml mr a) = mnodes ml + mnodes mr + 1 := by
  simp [mnodes, MTypedExpr.untyped, exprNodes]; omega

/-- The code `peel tail` makes has at most `5 * mnodes m + C` instructions, if `tail` has. A
    `guard` takes the instructions of its test and one more, and drops the five of the `&&`
    node. -/
theorem peel_bound {tail : Merged.MTypedExpr → Code} {C : Nat}
    (htail : ∀ m, bound (tail m) ≤ 5 * mnodes m + C) :
    ∀ (m : Merged.MTypedExpr), bound (peel tail m) ≤ 5 * mnodes m + C
  | m => by
    by_cases hm : ∃ ml mr a, m = .and ml mr a
    · obtain ⟨ml, mr, a, rfl⟩ := hm
      have ih := peel_bound htail mr
      have ht := htail (.and ml mr a)
      rw [peel.eq_1]
      rw [mnodes_and] at ht ⊢
      split
      · omega
      · split
        · simp only [bound]; omega
        · exact ht
    · rw [peel.eq_2 tail m (fun ml mr a hm' => hm ⟨ml, mr, a, hm'⟩)]
      exact htail m
termination_by m => sizeOf m
decreasing_by all_goals (simp_wf; subst_vars; simp; omega)

/-! ### Execution -/

/-- The expression evaluates to a boolean or to an error other than `typeError`. -/
def OkE (req : Request) (es : Entities) (x : Expr) : Prop :=
  (∀ v, evaluate x req es = .ok v → ∃ b, v = .prim (.bool b)) ∧
  (∀ e, evaluate x req es = .error e → e ≠ .typeError)

/-- `l && r`, where `l` is `true`, evaluates as `r` if it evaluates to a boolean or to an error
    other than `typeError`. -/
theorem eval_and_of_true {l r : Expr} {req : Request} {es : Entities}
    (hl : evaluate l req es = .ok (.prim (.bool true))) (h : OkE req es (.and l r)) :
    evaluate (.and l r) req es = evaluate r req es := by
  obtain ⟨h₁, h₂⟩ := h
  simp only [evaluate, hl, Result.as, Coe.coe, Value.asBool, bind, Except.bind, pure, Except.pure]
  cases hr : evaluate r req es with
  | error e => rfl
  | ok v =>
    rcases v with ⟨b | _ | _ | _⟩ | _ | _ | _
    · cases b <;> rfl
    all_goals
      exfalso
      have := h₂ .typeError (by simp [evaluate, hl, hr, Result.as, Coe.coe, Value.asBool, bind,
        Except.bind, pure, Except.pure])
      exact this rfl

theorem eval_and_of_false {l r : Expr} {req : Request} {es : Entities}
    (hl : evaluate l req es = .ok (.prim (.bool false))) :
    evaluate (.and l r) req es = .ok (.prim (.bool false)) := by
  simp [evaluate, hl, Result.as, Coe.coe, Value.asBool, bind, Except.bind, pure, Except.pure]

theorem OkE.and_right {l r : Expr} {req : Request} {es : Entities}
    (hl : evaluate l req es = .ok (.prim (.bool true))) (h : OkE req es (.and l r)) :
    OkE req es r := by
  rw [OkE, ← eval_and_of_true hl h]; exact h

/-- The run of `peel tail` on a valid typing is the run of `tail` on the whole expression, or
    the expression is `false`, because one of its leading conjuncts is, and nothing runs. `htrue`:
    `tail` runs the same on `r` as on `l && r` where `l` is `true`. -/
theorem peel_exec {req : Request} {es : Entities} {tail : Merged.MTypedExpr → Code}
    (htrue : ∀ ml mr a (f : Frame), evaluate ml.untyped req es = .ok (.prim (.bool true)) →
      OkE req es (.and ml.untyped mr.untyped) →
      (tail mr).exec req es false f = (tail (.and ml mr a)).exec req es false f) :
    ∀ (x : Expr) (m : Merged.MTypedExpr) (f : Frame), Valid req es x m → OkE req es x →
      (peel tail m).exec req es false f = (tail m).exec req es false f ∨
      (evaluate x req es = .ok (.prim (.bool false)) ∧ (peel tail m).exec req es false f = .ok f)
  | x, m, f, h, hok => by
    by_cases hm : ∃ ml mr a, m = .and ml mr a
    · obtain ⟨ml, mr, a, rfl⟩ := hm
      obtain ⟨xl, xr, rfl⟩ := h.and_of_m
      have hu := h.and_left.untyped
      have hur : mr.untyped = xr := by
        have := h.untyped
        simp only [MTypedExpr.untyped, Expr.and.injEq] at this
        exact this.2
      subst hu hur
      -- what the rest does, where the left operand is `true`
      have key : evaluate ml.untyped req es = .ok (.prim (.bool true)) →
          (peel tail mr).exec req es false f = (tail (.and ml mr a)).exec req es false f ∨
          (evaluate (.and ml.untyped mr.untyped) req es = .ok (.prim (.bool false)) ∧
            (peel tail mr).exec req es false f = .ok f) := by
        intro hl
        rcases peel_exec htrue mr.untyped mr f (h.and_right hl) (hok.and_right hl) with h1 | ⟨h1, h2⟩
        · exact Or.inl (h1.trans (htrue ml mr a f hl hok))
        · exact Or.inr ⟨by rw [eval_and_of_true hl hok]; exact h1, h2⟩
      rw [peel.eq_1]
      split
      · exact key (h.and_left.isTrue_eval ‹_›)
      · split
        · obtain ⟨b, hb⟩ := h.safe_bool ‹_›
          cases b
          · refine Or.inr ⟨eval_and_of_false hb, ?_⟩
            simp [Code.exec, hb]
          · rcases key hb with h1 | h1
            · exact Or.inl (by simpa [Code.exec, hb] using h1)
            · exact Or.inr ⟨h1.1, by simpa [Code.exec, hb] using h1.2⟩
        · exact Or.inl rfl
    · rw [peel.eq_2 tail m (fun ml mr a hm' => hm ⟨ml, mr, a, hm'⟩)]
      exact Or.inl rfl
termination_by _ m => sizeOf m
decreasing_by all_goals (simp_wf; subst_vars; simp; omega)

end Cedarc.Pass
