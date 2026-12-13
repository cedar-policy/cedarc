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
  CedarcSpec.Thm.Compilation.CompileTotal — compiling a merged
  typing succeeds when every environment's typing of the expression succeeds.

  `compileAt` fails only on an extension constructor (`decimal`, `datetime`,
  `duration`, `ip`) whose argument is not a literal string that parses. It does
  not look at nodes that are dead in every environment. A node that is live in
  some environment, where the expression typechecks, has a successful `typeOf`
  there, and `typeOfCall` accepts a constructor only on such a literal. So the
  invariant of the induction is `Good x t`: each environment's tree of the node
  is dead, or is `atype env x c` with a successful `typeOf`. It passes from a
  node to the children that the walk keeps (`good_kid*`).

  This file is not a `module`: it uses the lemmas of
  `Thm/Compiler/CompileCorrect.lean`.
-/
import CedarcSpec.Thm.Compiler.CompileCorrect

namespace Cedarc.Compiler

open Cedarx Cedarx.InstrSem
open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarc.Merged Cedarc.Proof.Merged
open Cedarc.Compiler (SCtx shift lookupS)

/-- One environment's tree of the node of `x`: dead, or the walk's tree with a
    successful `typeOf`. -/
def Good (x : Expr) (t : ATree) : Prop :=
  t = ATree.dead ∨ ∃ env c r, t = atype env x c ∧ typeOf (subst env x) c env = .ok r

theorem dead_kid (i : Nat) : ATree.dead.kid i = ATree.dead := by
  simp [ATree.kid, ATree.dead, ATree.kids]

/-- A child that the walk always keeps, with the same capabilities. -/
theorem good_kid {X x : Expr} {i : Nat} {t : ATree}
    (hk : ∀ env c, (atype env X c).kid i = atype env x c)
    (hb : ∀ env c r, typeOf (subst env X) c env = .ok r → ∃ r', typeOf (subst env x) c env = .ok r')
    (h : Good X t) : Good x (t.kid i) := by
  rcases h with rfl | ⟨env, c, r, rfl, hr⟩
  · exact Or.inl (dead_kid i)
  · obtain ⟨r', h'⟩ := hb env c r hr
    exact Or.inr ⟨env, c, r', hk env c, h'⟩

theorem bind_ok_left {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a :=
  let ⟨a, ha, _⟩ := except_bind_ok_iff.1 h; ⟨a, ha⟩

theorem bind2_ok_right {α β γ ε : Type} {x : Except ε α} {y : Except ε β}
    {f : α → β → Except ε γ} {g : γ}
    (h : (x >>= fun a => y >>= fun b => f a b) = .ok g) : ∃ b, y = .ok b := by
  obtain ⟨_, _, h⟩ := except_bind_ok_iff.1 h
  exact bind_ok_left h

theorem good_ite {x₁ x₂ x₃ : Expr} {t : ATree} (h : Good (.ite x₁ x₂ x₃) t) :
    Good x₁ (t.kid 0) ∧ Good x₂ (t.kid 1) ∧ Good x₃ (t.kid 2) := by
  rcases h with rfl | ⟨env, c, r, rfl, hr⟩
  · exact ⟨Or.inl (dead_kid 0), Or.inl (dead_kid 1), Or.inl (dead_kid 2)⟩
  rw [subst_ite, typeOf] at hr
  obtain ⟨⟨ty₁, c₁⟩, h₁, hif⟩ := except_bind_ok_iff.1 hr
  obtain ⟨hk₀, hk₁, hk₂⟩ := atype_ite (x₂ := x₂) (x₃ := x₃) h₁
  refine ⟨Or.inr ⟨env, c, _, hk₀, h₁⟩, ?_, ?_⟩
  · by_cases hn : ty₁.typeOf = .bool .ff
    · left
      rw [atype]; simp only [atype_res, h₁, ATree.kid, ATree.kids, hn]; rfl
    · obtain ⟨r', h'⟩ := typeOfIf_then hif hn
      exact Or.inr ⟨env, c ∪ c₁, r', hk₁ hn, h'⟩
  · by_cases hn : ty₁.typeOf = .bool .tt
    · left
      rw [atype]; simp only [atype_res, h₁, ATree.kid, ATree.kids, hn]; rfl
    · obtain ⟨r', h'⟩ := typeOfIf_else hif hn
      exact Or.inr ⟨env, c, r', hk₂ hn, h'⟩

theorem good_and {x₁ x₂ : Expr} {t : ATree} (h : Good (.and x₁ x₂) t) :
    Good x₁ (t.kid 0) ∧ Good x₂ (t.kid 1) := by
  rcases h with rfl | ⟨env, c, r, rfl, hr⟩
  · exact ⟨Or.inl (dead_kid 0), Or.inl (dead_kid 1)⟩
  rw [subst_and, typeOf] at hr
  obtain ⟨⟨ty₁, c₁⟩, h₁, hand⟩ := except_bind_ok_iff.1 hr
  obtain ⟨hk₀, hk₁⟩ := atype_and (x₂ := x₂) h₁
  refine ⟨Or.inr ⟨env, c, _, hk₀, h₁⟩, ?_⟩
  by_cases hn : ty₁.typeOf = .bool .ff
  · left
    rw [atype]; simp only [atype_res, h₁, ATree.kid, ATree.kids, hn]; rfl
  · obtain ⟨r', h'⟩ := typeOfAnd_right hand hn
    exact Or.inr ⟨env, c ∪ c₁, r', hk₁ hn, h'⟩

theorem good_or {x₁ x₂ : Expr} {t : ATree} (h : Good (.or x₁ x₂) t) :
    Good x₁ (t.kid 0) ∧ Good x₂ (t.kid 1) := by
  rcases h with rfl | ⟨env, c, r, rfl, hr⟩
  · exact ⟨Or.inl (dead_kid 0), Or.inl (dead_kid 1)⟩
  rw [subst_or, typeOf] at hr
  obtain ⟨⟨ty₁, c₁⟩, h₁, hor⟩ := except_bind_ok_iff.1 hr
  obtain ⟨hk₀, hk₁⟩ := atype_or (x₂ := x₂) h₁
  refine ⟨Or.inr ⟨env, c, _, hk₀, h₁⟩, ?_⟩
  by_cases hn : ty₁.typeOf = .bool .tt
  · left
    rw [atype]; simp only [atype_res, h₁, ATree.kid, ATree.kids, hn]; rfl
  · obtain ⟨r', h'⟩ := typeOfOr_right hor hn
    exact Or.inr ⟨env, c, r', hk₁ hn, h'⟩

theorem atypeList_getD (env : TypeEnv) (c : Capabilities) :
    ∀ (xs : List Expr) (j : Nat) (h : j < xs.length),
      (atypeList env xs c).getD j ATree.dead = atype env xs[j] c
  | x :: xs, 0, _ => by simp [atypeList]
  | x :: xs, j + 1, h => by
    simp only [atypeList, List.getD_cons_succ, List.getElem_cons_succ]
    exact atypeList_getD env c xs j (by simp at h; omega)

/-- The elements of a list node whose tree has the elements of `xs` as children,
    each with a successful `typeOf`. -/
theorem good_elems {X : Expr} {xs : List Expr} {t : ATree}
    (hk : ∀ env c, (atype env X c).kids = atypeList env xs c)
    (hb : ∀ env c r, typeOf (subst env X) c env = .ok r →
      ∀ x ∈ xs, ∃ r', typeOf (subst env x) c env = .ok r')
    (h : Good X t) : ∀ j (hj : j < xs.length), Good xs[j] (t.kid (0 + j)) := by
  intro j hj
  rcases h with rfl | ⟨env, c, r, rfl, hr⟩
  · exact Or.inl (dead_kid _)
  · obtain ⟨r', h'⟩ := hb env c r hr _ (List.getElem_mem hj)
    refine Or.inr ⟨env, c, r', ?_, h'⟩
    simp only [ATree.kid, hk, Nat.zero_add]
    exact atypeList_getD env c xs j hj

/-- `subst` leaves a node a string literal only if it was one. -/
theorem subst_eq_string {env : TypeEnv} {x : Expr} {s : String}
    (h : subst env x = .lit (.string s)) : x = .lit (.string s) := by
  cases x with
  | lit p => rw [subst_lit] at h; exact h
  | var v =>
    cases v
    all_goals first
      | (rw [subst_action] at h; cases h)
      | (rw [subst_var _ _ (by intro h; cases h)] at h; cases h)
  | ite => rw [subst_ite] at h; cases h
  | and => rw [subst_and] at h; cases h
  | or => rw [subst_or] at h; cases h
  | unaryApp => rw [subst_unaryApp] at h; cases h
  | binaryApp => rw [subst_binaryApp] at h; cases h
  | getAttr => rw [subst_getAttr] at h; cases h
  | hasAttr => rw [subst_hasAttr] at h; cases h
  | extHasAttr => rw [subst_extHasAttr] at h; cases h
  | set => rw [subst_set] at h; cases h
  | record => rw [subst_record] at h; cases h
  | call => rw [subst_call] at h; cases h

theorem typeOfConstructor_ok {α : Type} {mk : String → Option α} {xs : List Expr} {ty : CedarType}
    {r : CedarType × Capabilities} (h : typeOfConstructor mk xs ty = .ok r) :
    ∃ s, xs = [.lit (.string s)] ∧ (mk s).isSome := by
  unfold typeOfConstructor at h
  split at h
  · rename_i s
    cases hm : mk s with
    | none => rw [hm] at h; cases h
    | some _ => exact ⟨s, rfl, by rw [hm]; rfl⟩
  · cases h

/-- `typeOfCall` accepts a constructor only on a literal string that parses. -/
theorem typeOfCall_ctor {xfn : ExtFun} {tys : List TypedExpr} {xs : List Expr}
    {r : TypedExpr × Capabilities} (h : typeOfCall xfn tys xs = .ok r) :
    (xfn = .decimal → ∃ s, xs = [.lit (.string s)] ∧ (Ext.Decimal.parse s).isSome) ∧
    (xfn = .datetime → ∃ s, xs = [.lit (.string s)] ∧ (Ext.Datetime.parse s).isSome) ∧
    (xfn = .duration → ∃ s, xs = [.lit (.string s)] ∧ (Ext.Datetime.Duration.parse s).isSome) ∧
    (xfn = .ip → ∃ s, xs = [.lit (.string s)] ∧ (Ext.IPAddr.ip s).isSome) := by
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_⟩ <;> subst hx <;>
    unfold typeOfCall at h <;> obtain ⟨_, h, -⟩ := except_bind_ok_iff.1 h <;>
    exact typeOfConstructor_ok h

/-- A node not dead everywhere has a live tree in some environment. -/
theorem live_tree {x : Expr} {ts : List ATree} (hd : (merge x ts).deadEverywhere = false) :
    ∃ t ∈ ts, t.ann.isSome := by
  simp only [MTypedExpr.deadEverywhere, merge_anns, List.all_eq_false, List.mem_map] at hd
  obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := hd
  exact ⟨t, ht, by cases ha : t.ann <;> simp_all [ATree.sann, slimAnn]⟩

theorem compileListL_total_of {xs : List Expr}
    (ih : ∀ x ∈ xs, ∀ {ts : List ATree} {lits : Array Lit} {base : Nat} {ctx : SCtx},
      (∀ t ∈ ts, Good x t) → ∃ lits' code, compileAtL lits base (merge x ts) ctx = .ok (lits', code)) :
    ∀ {ts : List ATree} {i : Nat} {lits : Array Lit} {base : Nat} {ctx : SCtx},
      (∀ t ∈ ts, ∀ j (hj : j < xs.length), Good xs[j] (t.kid (i + j))) →
      ∃ bodies base' lits', compileListL (mergeList xs ts i) base lits ctx = .ok (bodies, base', lits') := by
  induction xs with
  | nil => intro ts i lits base ctx _; exact ⟨[], base, lits, by rw [mergeList, compileListL_nil]⟩
  | cons x xs ihl =>
    intro ts i lits base ctx hg
    obtain ⟨l₁, b, hb⟩ := ih x (by simp) (ts := ts.map (·.kid i)) (lits := lits) (base := base)
      (ctx := ctx)
      (fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
        have := hg t₀ ht₀ 0 (by simp)
        simpa using this)
    obtain ⟨bs, base', lits', hbs⟩ := ihl (fun y hy => ih y (List.mem_cons_of_mem _ hy))
      (ts := ts) (i := i + 1) (lits := l₁) (base := base + b.length) (ctx := shift ctx)
      (fun t ht j hj => by
        have := hg t ht (j + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
    exact ⟨b :: bs, base', lits', by rw [mergeList]; exact compileListL_cons_ok.2 ⟨_, _, hb, _, hbs, rfl⟩⟩

theorem atype_kid0 {env : TypeEnv} {c : Capabilities} :
    (∀ op x₁, (atype env (.unaryApp op x₁) c).kid 0 = atype env x₁ c) ∧
    (∀ op x₁ x₂, (atype env (.binaryApp op x₁ x₂) c).kid 0 = atype env x₁ c) ∧
    (∀ op x₁ x₂, (atype env (.binaryApp op x₁ x₂) c).kid 1 = atype env x₂ c) ∧
    (∀ x₁ a, (atype env (.getAttr x₁ a) c).kid 0 = atype env x₁ c) ∧
    (∀ x₁ a, (atype env (.hasAttr x₁ a) c).kid 0 = atype env x₁ c) ∧
    (∀ x₁ a atts, (atype env (.extHasAttr x₁ a atts) c).kid 0 = atype env x₁ c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rw [atype] <;> rfl

/-- `let s₁ in … let sₙ in m` compiles when each `sᵢ` and the node compile. -/
theorem bind_total {m : MTypedExpr} : ∀ (cs : List MTypedExpr),
    (∀ s ∈ cs, ∀ {lits : Array Lit} {base : Nat} {ctx : SCtx},
      ∃ lits' code, compileAtL lits base s ctx = .ok (lits', code)) →
    (∀ {lits : Array Lit} {base : Nat} {ctx : SCtx},
      ∃ lits' code, nodeL lits base m ctx = .ok (lits', code)) →
    ∀ {lits : Array Lit} {base : Nat} {ctx : SCtx},
      ∃ lits' code, bindThenL cs lits base m ctx = .ok (lits', code)
  | [], _, hn, lits, base, ctx => by rw [bindThenL_nil]; exact hn
  | s :: ss, hs, hn, lits, base, ctx => by
    obtain ⟨l₁, si, h₁⟩ := hs s (by simp) (lits := lits) (base := base) (ctx := ctx)
    obtain ⟨l', ri, h₂⟩ := bind_total ss (fun y hy => hs y (List.mem_cons_of_mem _ hy)) hn
      (lits := l₁) (base := base + si.length) (ctx := (MTypedExpr.untyped s, 0) :: shift ctx)
    exact ⟨_, _, bindThenL_cons_ok.2 ⟨_, _, h₁, _, h₂, rfl⟩⟩

mutual

/-- The merged typing compiles when every environment's tree is `Good`: the
    shared nodes of the leftmost path are subexpressions with `Good` trees. -/
theorem compileAtL_total : ∀ (x : Expr) {ts : List ATree} {lits : Array Lit} {base : Nat} {ctx : SCtx},
    (∀ t ∈ ts, Good x t) → ∃ lits' code, compileAtL lits base (merge x ts) ctx = .ok (lits', code)
  | x, ts, lits, base, ctx, hg => by
    by_cases hd : (merge x ts).deadEverywhere = true
    · exact ⟨_, _, compileAtL_dead hd⟩
    replace hd : (merge x ts).deadEverywhere = false := by simpa using hd
    cases hf : Compiler.foldB (merge x ts) with
    | some b => exact ⟨_, _, compileAtL_fold hd hf⟩
    | none =>
    cases hl : lookupS ctx (MTypedExpr.untyped (merge x ts)) with
    | some j => exact ⟨_, _, compileAtL_hit hd hf hl⟩
    | none =>
      rw [compileAtL_miss hd hf hl]
      have hcs : ∀ s ∈ candsL ctx (merge x ts), ∀ {lits : Array Lit} {base : Nat} {ctx : SCtx},
          ∃ lits' code, compileAtL lits base s ctx = .ok (lits', code) := by
        intro s hs lits base ctx
        obtain ⟨y, ts', rfl, hy⟩ := leftPath_merge (candsL_sub hs)
        have hlt := hy.lt
        obtain ⟨f, rfl, hdead, hf⟩ := hy.map
        exact compileAtL_total y (fun t' ht' => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
          rcases hg t ht with rfl | ⟨env, c, r, rfl, hr⟩
          · exact Or.inl hdead
          · obtain ⟨e, r', hr'⟩ := hf env c r hr
            exact Or.inr ⟨env, c, r', e, hr'⟩)
      exact bind_total _ hcs (fun {lits base ctx} => nodeL_total x hg hd)
  termination_by x => (sizeOf x, 1)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; assumption)
      | (apply Prod.Lex.right; decide)

/-- The jumping code of a condition compiles when its value code does: a `&&` or `||` that
    `condAt` takes apart compiles its sides. -/
theorem condAtL_total : ∀ (x : Expr) {ts : List ATree} {lits : Array Lit} {base : Nat} {ctx : SCtx}
    {on : Bool}, (∀ t ∈ ts, Good x t) →
      ∃ lits' code, condAtL lits base (merge x ts) ctx on = .ok (lits', code)
  | x, ts, lits, base, ctx, on, hg => by
    match x, hg with
    | .and x₁ x₂, hg =>
      have hgs := fun t ht => good_and (hg t ht)
      have g₁ : ∀ t ∈ ts.map (·.kid 0), Good x₁ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).1
      have g₂ : ∀ t ∈ ts.map (·.kid 1), Good x₂ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).2
      obtain ⟨l, mi, hm⟩ := compileAtL_total (.and x₁ x₂) (lits := lits) (base := base) (ctx := ctx) hg
      rw [merge] at hm ⊢
      cases hs : splitsL ctx (.and (merge x₁ (ts.map (·.kid 0))) (merge x₂ (ts.map (·.kid 1)))
          (ts.map ATree.sann))
      · exact ⟨_, _, condAtL_and_ok.2 (.inr ⟨hs, _, hm, rfl⟩)⟩
      · obtain ⟨l₁, ai, h₁⟩ := condAtL_total x₁ (lits := lits) (base := base) (ctx := ctx)
          (on := false) g₁
        obtain ⟨l₂, bi, h₂⟩ := condAtL_total x₂ (lits := l₁) (base := base + ai.length)
          (ctx := ctx) (on := on) g₂
        exact ⟨_, _, condAtL_and_ok.2 (.inl ⟨hs, _, _, h₁, _, h₂, rfl⟩)⟩
    | .or x₁ x₂, hg =>
      have hgs := fun t ht => good_or (hg t ht)
      have g₁ : ∀ t ∈ ts.map (·.kid 0), Good x₁ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).1
      have g₂ : ∀ t ∈ ts.map (·.kid 1), Good x₂ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).2
      obtain ⟨l, mi, hm⟩ := compileAtL_total (.or x₁ x₂) (lits := lits) (base := base) (ctx := ctx) hg
      rw [merge] at hm ⊢
      cases hs : splitsL ctx (.or (merge x₁ (ts.map (·.kid 0))) (merge x₂ (ts.map (·.kid 1)))
          (ts.map ATree.sann))
      · exact ⟨_, _, condAtL_or_ok.2 (.inr ⟨hs, _, hm, rfl⟩)⟩
      · obtain ⟨l₁, ai, h₁⟩ := condAtL_total x₁ (lits := lits) (base := base) (ctx := ctx)
          (on := true) g₁
        obtain ⟨l₂, bi, h₂⟩ := condAtL_total x₂ (lits := l₁) (base := base + ai.length)
          (ctx := ctx) (on := on) g₂
        exact ⟨_, _, condAtL_or_ok.2 (.inl ⟨hs, _, _, h₁, _, h₂, rfl⟩)⟩
    | .lit _, hg | .var _, hg | .ite _ _ _, hg | .unaryApp _ _, hg | .binaryApp _ _ _, hg
    | .getAttr _ _, hg | .hasAttr _ _, hg | .extHasAttr _ _ _, hg | .set _, hg | .record _, hg
    | .call _ _, hg =>
      obtain ⟨l, mi, hm⟩ := compileAtL_total _ (lits := lits) (base := base) (ctx := ctx) hg
      exact ⟨_, _, (condAtL_leaf_ok (fun _ _ _ => ⟨by simp [merge], by simp [merge]⟩)).2 ⟨_, hm, rfl⟩⟩
  termination_by x => (sizeOf x, 2)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; decide)
      | (apply Prod.Lex.left; simp; omega)

/-- The node itself compiles, its children compiled with `compileAtL`. -/
theorem nodeL_total : ∀ (x : Expr) {ts : List ATree} {lits : Array Lit} {base : Nat} {ctx : SCtx},
    (∀ t ∈ ts, Good x t) → (merge x ts).deadEverywhere = false →
      ∃ lits' code, nodeL lits base (merge x ts) ctx = .ok (lits', code)
  | x, ts, lits, base, ctx, hg, hd => by
    match x, hd, hg with
    | .lit (.bool b), hd, _ => rw [merge] at hd ⊢; exact ⟨_, _, nodeL_lit_bool⟩
    | .lit (.int i), hd, _ => rw [merge] at hd ⊢; exact ⟨_, _, nodeL_lit_int⟩
    | .lit (.string s), hd, _ => rw [merge] at hd ⊢; exact ⟨_, _, nodeL_lit_string⟩
    | .lit (.entityUID u), hd, _ => rw [merge] at hd ⊢; exact ⟨_, _, nodeL_lit_entityUID⟩
    | .var v, hd, _ => rw [merge] at hd ⊢; exact ⟨_, _, nodeL_var⟩
    | .ite x₁ x₂ x₃, hd, hg =>
      rw [merge] at hd ⊢
      have hgs := fun t ht => good_ite (hg t ht)
      have g₁ : ∀ t ∈ ts.map (·.kid 0), Good x₁ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).1
      have g₂ : ∀ t ∈ ts.map (·.kid 1), Good x₂ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).2.1
      have g₃ : ∀ t ∈ ts.map (·.kid 2), Good x₃ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).2.2
      cases ha : Compiler.isTrue (merge x₁ (ts.map (·.kid 0)))
      · cases hb : Compiler.isFalse (merge x₁ (ts.map (·.kid 0)))
        · obtain ⟨l₁, ci, h₁⟩ := condAtL_total x₁ (ts := ts.map (·.kid 0)) (lits := lits)
            (base := base) (ctx := ctx) (on := false) g₁
          obtain ⟨l₂, ti, h₂⟩ := compileAtL_total x₂ (ts := ts.map (·.kid 1)) (lits := l₁)
            (base := base + ci.length) (ctx := ctx) g₂
          obtain ⟨l₃, ei, h₃⟩ := compileAtL_total x₃ (ts := ts.map (·.kid 2)) (lits := l₂)
            (base := base + ci.length + ti.length + 1) (ctx := ctx) g₃
          exact ⟨_, _, nodeL_ite_ok.2 (.inr (.inr ⟨ha, hb, _, _, h₁, _, _, h₂, _, h₃, rfl⟩))⟩
        · obtain ⟨l₃, ei, h₃⟩ := compileAtL_total x₃ (ts := ts.map (·.kid 2)) (lits := lits)
            (base := base) (ctx := ctx) g₃
          exact ⟨_, _, nodeL_ite_ok.2 (.inr (.inl ⟨ha, hb, h₃⟩))⟩
      · obtain ⟨l₂, ti, h₂⟩ := compileAtL_total x₂ (ts := ts.map (·.kid 1)) (lits := lits)
          (base := base) (ctx := ctx) g₂
        exact ⟨_, _, nodeL_ite_ok.2 (.inl ⟨ha, h₂⟩)⟩
    | .and x₁ x₂, hd, hg =>
      rw [merge] at hd ⊢
      have hgs := fun t ht => good_and (hg t ht)
      have g₁ : ∀ t ∈ ts.map (·.kid 0), Good x₁ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).1
      have g₂ : ∀ t ∈ ts.map (·.kid 1), Good x₂ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).2
      cases ha : Compiler.isTrue (merge x₁ (ts.map (·.kid 0)))
      · cases hb : Compiler.isTrue (merge x₂ (ts.map (·.kid 1)))
        · obtain ⟨l₁, ai, h₁⟩ := condAtL_total x₁ (ts := ts.map (·.kid 0)) (lits := lits)
            (base := base) (ctx := ctx) (on := false) g₁
          obtain ⟨l₂, bi, h₂⟩ := compileAtL_total x₂ (ts := ts.map (·.kid 1)) (lits := l₁)
            (base := base + ai.length) (ctx := ctx) g₂
          exact ⟨_, _, nodeL_and_ok.2 (.inr (.inr ⟨ha, hb, _, _, h₁, _, h₂, rfl⟩))⟩
        · obtain ⟨l₁, ai, h₁⟩ := compileAtL_total x₁ (ts := ts.map (·.kid 0)) (lits := lits)
            (base := base) (ctx := ctx) g₁
          exact ⟨_, _, nodeL_and_ok.2 (.inr (.inl ⟨ha, hb, h₁⟩))⟩
      · obtain ⟨l₂, bi, h₂⟩ := compileAtL_total x₂ (ts := ts.map (·.kid 1)) (lits := lits)
          (base := base) (ctx := ctx) g₂
        exact ⟨_, _, nodeL_and_ok.2 (.inl ⟨ha, h₂⟩)⟩
    | .or x₁ x₂, hd, hg =>
      rw [merge] at hd ⊢
      have hgs := fun t ht => good_or (hg t ht)
      have g₁ : ∀ t ∈ ts.map (·.kid 0), Good x₁ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).1
      have g₂ : ∀ t ∈ ts.map (·.kid 1), Good x₂ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).2
      cases ha : Compiler.isFalse (merge x₁ (ts.map (·.kid 0)))
      · cases hb : Compiler.isFalse (merge x₂ (ts.map (·.kid 1)))
        · obtain ⟨l₁, ai, h₁⟩ := condAtL_total x₁ (ts := ts.map (·.kid 0)) (lits := lits)
            (base := base) (ctx := ctx) (on := true) g₁
          obtain ⟨l₂, bi, h₂⟩ := compileAtL_total x₂ (ts := ts.map (·.kid 1)) (lits := l₁)
            (base := base + ai.length) (ctx := ctx) g₂
          exact ⟨_, _, nodeL_or_ok.2 (.inr (.inr ⟨ha, hb, _, _, h₁, _, h₂, rfl⟩))⟩
        · obtain ⟨l₁, ai, h₁⟩ := compileAtL_total x₁ (ts := ts.map (·.kid 0)) (lits := lits)
            (base := base) (ctx := ctx) g₁
          exact ⟨_, _, nodeL_or_ok.2 (.inr (.inl ⟨ha, hb, h₁⟩))⟩
      · obtain ⟨l₂, bi, h₂⟩ := compileAtL_total x₂ (ts := ts.map (·.kid 1)) (lits := lits)
          (base := base) (ctx := ctx) g₂
        exact ⟨_, _, nodeL_or_ok.2 (.inl ⟨ha, h₂⟩)⟩
    | .unaryApp op x₁, hd, hg =>
      rw [merge] at hd ⊢
      obtain ⟨l₁, ei, h₁⟩ := compileAtL_total x₁ (ts := ts.map (·.kid 0)) (lits := lits) (base := base) (ctx := ctx)
        (fun t ht => by
          obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
          exact good_kid (fun _ _ => atype_kid0.1 op x₁)
            (fun env c r h => by rw [subst_unaryApp, typeOf] at h; exact bind_ok_left h) (hg t₀ ht₀))
      exact ⟨_, _, nodeL_unaryApp_ok.2 ⟨_, h₁, rfl⟩⟩
    | .binaryApp op x₁ x₂, hd, hg =>
      rw [merge] at hd ⊢
      obtain ⟨l₁, ai, h₁⟩ := compileAtL_total x₁ (ts := ts.map (·.kid 0)) (lits := lits) (base := base) (ctx := ctx)
        (fun t ht => by
          obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
          exact good_kid (fun _ _ => atype_kid0.2.1 op x₁ x₂)
            (fun env c r h => by rw [subst_binaryApp, typeOf] at h; exact bind_ok_left h) (hg t₀ ht₀))
      obtain ⟨l₂, bi, h₂⟩ := compileAtL_total x₂ (ts := ts.map (·.kid 1)) (lits := l₁)
        (base := base + ai.length) (ctx := shift ctx)
        (fun t ht => by
          obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
          exact good_kid (fun _ _ => atype_kid0.2.2.1 op x₁ x₂)
            (fun env c r h => by rw [subst_binaryApp, typeOf] at h; exact bind2_ok_right h)
            (hg t₀ ht₀))
      exact ⟨_, _, nodeL_binaryApp_ok.2 ⟨_, _, h₁, _, h₂, rfl⟩⟩
    | .getAttr x₁ a, hd, hg =>
      rw [merge] at hd ⊢
      obtain ⟨l₁, ei, h₁⟩ := compileAtL_total x₁ (ts := ts.map (·.kid 0)) (lits := lits) (base := base) (ctx := ctx)
        (fun t ht => by
          obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
          exact good_kid (fun _ _ => atype_kid0.2.2.2.1 x₁ a)
            (fun env c r h => by rw [subst_getAttr, typeOf] at h; exact bind_ok_left h) (hg t₀ ht₀))
      exact ⟨_, _, nodeL_getAttr_ok.2 ⟨_, h₁, rfl⟩⟩
    | .hasAttr x₁ a, hd, hg =>
      rw [merge] at hd ⊢
      obtain ⟨l₁, ei, h₁⟩ := compileAtL_total x₁ (ts := ts.map (·.kid 0)) (lits := lits) (base := base) (ctx := ctx)
        (fun t ht => by
          obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
          exact good_kid (fun _ _ => atype_kid0.2.2.2.2.1 x₁ a)
            (fun env c r h => by rw [subst_hasAttr, typeOf] at h; exact bind_ok_left h) (hg t₀ ht₀))
      exact ⟨_, _, nodeL_hasAttr_ok.2 ⟨_, h₁, rfl⟩⟩
    | .extHasAttr x₁ a atts, hd, hg =>
      rw [merge] at hd ⊢
      obtain ⟨l₁, ei, h₁⟩ := compileAtL_total x₁ (ts := ts.map (·.kid 0)) (lits := lits) (base := base) (ctx := ctx)
        (fun t ht => by
          obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
          exact good_kid (fun _ _ => atype_kid0.2.2.2.2.2 x₁ a atts)
            (fun env c r h => by rw [subst_extHasAttr, typeOf] at h; exact bind_ok_left h)
            (hg t₀ ht₀))
      exact ⟨_, _, nodeL_extHasAttr_ok.2 ⟨_, h₁, rfl⟩⟩
    | .set xs, hd, hg =>
      rw [merge] at hd ⊢
      obtain ⟨bodies, base', l', hl⟩ := compileListL_total_of
        (fun x _ => compileAtL_total x) (ts := ts) (i := 0) (lits := lits) (base := base) (ctx := ctx)
        (fun t ht => good_elems (fun _ _ => by rw [atype]; rfl)
          (fun env c r h x hx => by
            rw [subst_set, typeOf] at h
            obtain ⟨tys, htys, -⟩ := except_bind_ok_iff.1 h
            obtain ⟨_, -, c'', h⟩ := List.forall₂_implies_all_left (elems_typed htys) x hx
            exact ⟨_, h⟩) (hg t ht))
      exact ⟨_, _, nodeL_set_ok.2 ⟨_, _, hl, rfl⟩⟩
    | .record axs, hd, hg =>
      rw [merge] at hd ⊢
      obtain ⟨bodies, base', l', hl⟩ := compileListL_total_of (xs := axs.map Prod.snd)
        (fun x hx => by
          have : sizeOf x < 1 + sizeOf axs := by
            obtain ⟨⟨a, y⟩, hm, rfl⟩ := List.mem_map.1 hx
            have := List.sizeOf_lt_of_mem hm
            simp only [Prod.mk.sizeOf_spec] at this ⊢
            omega
          exact fun {_ _ _ _} h => compileAtL_total x h) (ts := ts) (i := 0) (lits := lits) (base := base) (ctx := ctx)
        (fun t ht => good_elems (fun _ _ => by rw [atype, ← atypeRec_snd]; rfl)
          (fun env c r h => by
            rw [subst_record, typeOf] at h
            obtain ⟨atys, hatys, -⟩ := except_bind_ok_iff.1 h
            rw [List.mapM₂_eq_mapM (fun (p : Attr × Expr) =>
              Except.map (fun r => (p.1, r.1)) (typeOf p.2 c env)), mapM_map] at hatys
            simp only [Function.comp_def] at hatys
            exact fields_typed hatys) (hg t ht))
      exact ⟨_, _, nodeL_record_ok.2 ⟨_, _, by rw [mergeRec_snd]; exact hl, rfl⟩⟩
    | .call xfn xs, hd, hg =>
      rw [merge] at hd ⊢
      cases hops : extOps xfn (mergeList xs ts 0).length with
      | some ops =>
        obtain ⟨bodies, base', l', hl⟩ := compileListL_total_of
          (fun x _ => compileAtL_total x) (ts := ts) (i := 0) (lits := lits) (base := base) (ctx := ctx)
          (fun t ht => good_elems (fun _ _ => by rw [atype]; rfl)
            (fun env c r h x hx => by
              rw [subst_call, typeOf] at h
              obtain ⟨tys, htys, -⟩ := except_bind_ok_iff.1 h
              obtain ⟨_, -, c'', h⟩ := List.forall₂_implies_all_left (elems_typed htys) x hx
              exact ⟨_, h⟩) (hg t ht))
        exact ⟨_, _, (nodeL_call_ext_ok hops).2 ⟨_, _, hl, rfl⟩⟩
      | none =>
        have hd' := hd
        rw [← merge] at hd'
        obtain ⟨t, ht, hlive⟩ := live_tree hd'
        rcases hg t ht with rfl | ⟨env, c, r, rfl, hr⟩
        · simp [ATree.dead, ATree.ann] at hlive
        rw [subst_call, typeOf] at hr
        obtain ⟨tys, -, hcall⟩ := except_bind_ok_iff.1 hr
        have hc := typeOfCall_ctor hcall
        have lit_of : ∀ s, xs.map (subst env) = [.lit (.string s)] → xs = [.lit (.string s)] := by
          intro s h
          match xs, h with
          | [x], h =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
            rw [subst_eq_string h]
          | [], h => simp at h
          | _ :: _ :: _, h => simp at h
        cases xfn <;> simp only [extOps, reduceCtorEq] at hops
        · obtain ⟨s, hs, hp⟩ := hc.1 rfl
          obtain rfl := lit_of s hs
          simp only [mergeList, merge] at hd ⊢
          obtain ⟨d, hd₂⟩ := Option.isSome_iff_exists.1 hp
          exact ⟨_, _, nodeL_decimal_ok.2 ⟨d, hd₂, rfl, rfl⟩⟩
        · obtain ⟨s, hs, hp⟩ := hc.2.2.2 rfl
          obtain rfl := lit_of s hs
          simp only [mergeList, merge] at hd ⊢
          obtain ⟨ip, hip⟩ := Option.isSome_iff_exists.1 hp
          exact ⟨_, _, nodeL_ip_ok.2 ⟨ip, hip, rfl, rfl⟩⟩
        · obtain ⟨s, hs, hp⟩ := hc.2.1 rfl
          obtain rfl := lit_of s hs
          simp only [mergeList, merge] at hd ⊢
          obtain ⟨dt, hdt⟩ := Option.isSome_iff_exists.1 hp
          exact ⟨_, _, nodeL_datetime_ok.2 ⟨dt, hdt, rfl, rfl⟩⟩
        · obtain ⟨s, hs, hp⟩ := hc.2.2.1 rfl
          obtain rfl := lit_of s hs
          simp only [mergeList, merge] at hd ⊢
          obtain ⟨dur, hdur⟩ := Option.isSome_iff_exists.1 hp
          exact ⟨_, _, nodeL_duration_ok.2 ⟨dur, hdur, rfl, rfl⟩⟩
termination_by x => (sizeOf x, 0)
decreasing_by
  all_goals simp_wf
  all_goals apply Prod.Lex.left
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹(_ : Expr) ∈ _›; omega)

end

/-- The merged typing of `x` over environments in which `x` typechecks compiles. -/
theorem compile_total {x : Expr} {envs : List TypeEnv}
    (h : ∀ env ∈ envs, ∃ r, typeOf (subst env x) ∅ env = .ok r) :
    ∃ c, compile (merge x (envs.map fun env => atype env x ∅)) = .ok c := by
  obtain ⟨lits', body, hc⟩ := compileAtL_total x (ts := envs.map fun env => atype env x ∅)
    (lits := #[]) (base := 0) (fun t ht => by
      obtain ⟨env, henv, rfl⟩ := List.mem_map.1 ht
      obtain ⟨r, hr⟩ := h env henv
      exact Or.inr ⟨env, ∅, r, rfl, hr⟩)
  exact compile_ok_of_compileAtL hc

/-- The merged typing of `x` over environments in which `x` typechecks compiles,
    from any literal table and at any base index. -/
theorem compileAtL_total_typed {x : Expr} {envs : List TypeEnv}
    (h : ∀ env ∈ envs, ∃ r, typeOf (subst env x) ∅ env = .ok r) (lits : Array Lit) (base : Nat) :
    ∃ lits' code, compileAtL lits base (merge x (envs.map fun env => atype env x ∅)) =
      .ok (lits', code) :=
  compileAtL_total x (ts := envs.map fun env => atype env x ∅) (fun t ht => by
    obtain ⟨env, henv, rfl⟩ := List.mem_map.1 ht
    obtain ⟨r, hr⟩ := h env henv
    exact Or.inr ⟨env, ∅, r, rfl, hr⟩)

end Cedarc.Compiler