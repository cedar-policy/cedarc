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
  CedarcSpec.Thm.Authorization.Normalize — the policies that `fullProg` and `decisionProg`
  compile (`Exec/Normalize.lean`) have the authorization of the policies they were given.

  `normMerged p m`, with `m` the merged typing of `p`, returns `rassocPolicy p`, which nests to
  the right the conjuncts of the bodies of the conditions of `p` (`rassocBody`), possibly cut by
  `splitPolicy`, with its merged typing (`Normed`, `normMerged_inv`). The two evaluate to the
  same result on every request, because `&&` is associative in Cedar's evaluator
  (`eval_and_assoc`), and have the same id, effect and number of nodes. So the authorization of
  the policies returned is the authorization of the set (`isAuthorized_normed`), and the size
  theorems, which count the nodes of the set, apply to them (`exprNodes_normed`; `dsize_normed`
  and `policyNodes_normed`, `Thm/Pass/Size.lean`). That the typing returned is the merged typing
  of the policy returned is `normMerged_typed` (`Thm/Authorization/NormalizeTyped.lean`).

  The lemmas on `rassocBody` and `rassocPolicy` are for any function `g` of an expression that
  is invariant under the associativity of `&&` and is a congruence for `&&` and `!`; `g` is the
  evaluation of the expression (`evalFn`) and its number of nodes (`exprNodes`).

  Not a `module`: Cedar's evaluator is not exposed to them.
-/
import CedarcSpec.Exec.Normalize
import CedarcSpec.Thm.Authorization.NormalizeP
import CedarcSpec.Thm.Authorization.ResponseP
import CedarcSpec.Thm.Compiler.Size
import CedarcSpec.Thm.MergedTyping.Agree
import Cedar.Spec

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation Cedarc Cedarc.Normalize

theorem eval_and_assoc (a b c : Expr) (req : Request) (es : Entities) :
    evaluate (.and (.and a b) c) req es = evaluate (.and a (.and b c)) req es := by
  simp only [evaluate]
  generalize (evaluate a req es).as Bool = A
  generalize (evaluate b req es).as Bool = B
  generalize (evaluate c req es).as Bool = C
  rcases A with e | (_ | _) <;> rcases B with e' | (_ | _) <;> rcases C with e'' | (_ | _) <;>
    simp [Result.as, Coe.coe, Value.asBool, bind, Except.bind, pure, Except.pure]

section generic
variable {β : Type} (g : Expr → β)
  (hassoc : ∀ a b c, g (.and (.and a b) c) = g (.and a (.and b c)))

include hassoc

theorem g_and_conjAny (S : List Expr) : ∀ s A, g (.and A (conjAny s S)) = g (foldAnd A (s :: S)) := by
  induction S with
  | nil => intro s A; rfl
  | cons z zs ih =>
    intro s A
    show g (.and A (.and s (conjAny z zs))) = _
    rw [← hassoc]
    exact ih z (.and A s)

theorem g_conjAny (S : List Expr) (s : Expr) : g (conjAny s S) = g (foldAnd s S) := by
  cases S with
  | nil => rfl
  | cons z zs => exact g_and_conjAny g hassoc zs z s

theorem g_rassocAt (i : Nat) (b : Expr) : g (rassocAt i b) = g b := by
  have hb := foldAnd_spineE b
  unfold rassocAt
  generalize hs : spineE b = st at hb ⊢
  obtain ⟨h, t⟩ := st
  simp only at hb ⊢
  cases hd : (h :: t).drop i with
  | nil => rfl
  | cons s S =>
    simp only
    have hsplit := List.take_append_drop i (h :: t)
    rw [hd] at hsplit
    cases ht : (h :: t).take i with
    | nil =>
      simp only
      rw [ht] at hsplit
      simp only [List.nil_append, List.cons.injEq] at hsplit
      obtain ⟨rfl, rfl⟩ := hsplit
      rw [g_conjAny g hassoc, hb]
    | cons h' t' =>
      simp only
      rw [ht] at hsplit
      simp only [List.cons_append, List.cons.injEq] at hsplit
      obtain ⟨rfl, hrest⟩ := hsplit
      rw [g_and_conjAny g hassoc, foldAnd_foldAnd]
      rw [hrest, hb]

theorem g_rassocBody (b : Expr) : g (rassocBody b) = g b := by
  unfold rassocBody
  cases shareIdx ((spineE b).1 :: (spineE b).2) with
  | none => rfl
  | some i => exact g_rassocAt g hassoc i b
end generic

theorem eval_and_congr {a a' b b' : Expr} {req : Request} {es : Entities}
    (ha : evaluate a req es = evaluate a' req es) (hb : evaluate b req es = evaluate b' req es) :
    evaluate (.and a b) req es = evaluate (.and a' b') req es := by
  simp only [evaluate, ha, hb]

section policy
variable {β : Type} (g : Expr → β)
  (hassoc : ∀ a b c, g (.and (.and a b) c) = g (.and a (.and b c)))
  (hcong : ∀ a a' b b', g a = g a' → g b = g b' → g (.and a b) = g (.and a' b'))
  (hnot : ∀ a a', g a = g a' → g (.unaryApp .not a) = g (.unaryApp .not a'))

include hassoc hnot in
theorem g_condition (c : Condition) : g ({ c with body := rassocBody c.body } : Condition).toExpr = g c.toExpr := by
  obtain ⟨kind, body⟩ := c
  cases kind
  · exact g_rassocBody g hassoc body
  · exact hnot _ _ (g_rassocBody g hassoc body)

include hassoc hcong hnot in
theorem g_condFold (cs : List Condition) : ∀ e e', g e = g e' →
    g (cs.foldl (fun expr c => Expr.and c.toExpr expr) e) =
      g ((cs.map fun c => ({ c with body := rassocBody c.body } : Condition)).foldl
        (fun expr c => Expr.and c.toExpr expr) e') := by
  induction cs with
  | nil => intro e e' h; exact h
  | cons c cs ih =>
    intro e e' h
    simp only [List.foldl_cons, List.map_cons]
    exact ih _ _ (hcong _ _ _ _ (g_condition g hassoc hnot c).symm h)

include hassoc hcong hnot in
theorem g_conditions (cs : Conditions) :
    g (Conditions.toExpr (cs.map fun c => { c with body := rassocBody c.body })) = g (Conditions.toExpr cs) := by
  unfold Conditions.toExpr
  rw [← List.map_reverse]
  cases cs.reverse with
  | nil => rfl
  | cons c cs =>
    simp only [List.map_cons]
    exact (g_condFold g hassoc hcong hnot cs _ _ (g_condition g hassoc hnot c).symm).symm

include hassoc hcong hnot in
theorem g_rassocPolicy (p : Policy) : g (rassocPolicy p).toExpr = g p.toExpr := by
  simp only [Policy.toExpr, rassocPolicy]
  exact hcong _ _ _ _ rfl (hcong _ _ _ _ rfl (hcong _ _ _ _ rfl (g_conditions g hassoc hcong hnot p.condition)))

include hassoc hnot in
theorem g_condition_at (k : Nat) (c : Condition) :
    g ({ c with body := rassocAt k c.body } : Condition).toExpr = g c.toExpr := by
  obtain ⟨kind, body⟩ := c
  cases kind
  · exact g_rassocAt g hassoc k body
  · exact hnot _ _ (g_rassocAt g hassoc k body)

include hassoc hcong hnot in
theorem g_splitPolicy (k : Nat) (p : Policy) : g (splitPolicy k p).toExpr = g p.toExpr := by
  unfold splitPolicy
  cases hc : p.condition with
  | nil => rfl
  | cons c cs =>
    simp only [Policy.toExpr, hc]
    refine hcong _ _ _ _ rfl (hcong _ _ _ _ rfl (hcong _ _ _ _ rfl ?_))
    cases cs with
    | nil => exact g_condition_at g hassoc hnot k c
    | cons d cs =>
      rw [toExpr_cons_cons, toExpr_cons_cons]
      exact hcong _ _ _ _ (g_condition_at g hassoc hnot k c) rfl
end policy


def evalFn (e : Expr) : Request → Entities → Result Value := fun req es => evaluate e req es

theorem evalFn_assoc (a b c : Expr) :
    evalFn (.and (.and a b) c) = evalFn (.and a (.and b c)) :=
  funext fun req => funext fun es => eval_and_assoc a b c req es

theorem evalFn_cong (a a' b b' : Expr) (ha : evalFn a = evalFn a') (hb : evalFn b = evalFn b') :
    evalFn (.and a b) = evalFn (.and a' b') := by
  funext req es
  exact eval_and_congr (congrFun (congrFun ha req) es) (congrFun (congrFun hb req) es)

theorem evalFn_not (a a' : Expr) (ha : evalFn a = evalFn a') :
    evalFn (.unaryApp .not a) = evalFn (.unaryApp .not a') := by
  funext req es
  have := congrFun (congrFun ha req) es
  simp only [evalFn] at this ⊢
  simp only [evaluate, this]

theorem eval_rassocPolicy (p : Policy) (req : Request) (es : Entities) :
    evaluate (rassocPolicy p).toExpr req es = evaluate p.toExpr req es :=
  congrFun (congrFun (g_rassocPolicy evalFn evalFn_assoc evalFn_cong evalFn_not p) req) es

theorem eval_splitPolicy (k : Nat) (p : Policy) (req : Request) (es : Entities) :
    evaluate (splitPolicy k p).toExpr req es = evaluate p.toExpr req es :=
  congrFun (congrFun (g_splitPolicy evalFn evalFn_assoc evalFn_cong evalFn_not k p) req) es

theorem exprNodes_splitPolicy (k : Nat) (p : Policy) :
    Compiler.exprNodes (splitPolicy k p).toExpr = Compiler.exprNodes p.toExpr :=
  g_splitPolicy Compiler.exprNodes
    (fun a b c => by simp only [Compiler.exprNodes]; omega)
    (fun a a' b b' ha hb => by simp only [Compiler.exprNodes, ha, hb])
    (fun a a' ha => by simp only [Compiler.exprNodes, ha]) k p

theorem id_splitPolicy (k : Nat) (p : Policy) : (splitPolicy k p).id = p.id := by
  unfold splitPolicy; cases p.condition <;> rfl

theorem effect_splitPolicy (k : Nat) (p : Policy) : (splitPolicy k p).effect = p.effect := by
  unfold splitPolicy; cases p.condition <;> rfl

theorem exprNodes_rassocPolicy (p : Policy) :
    Compiler.exprNodes (rassocPolicy p).toExpr = Compiler.exprNodes p.toExpr :=
  g_rassocPolicy Compiler.exprNodes
    (fun a b c => by simp only [Compiler.exprNodes]; omega)
    (fun a a' b b' ha hb => by simp only [Compiler.exprNodes, ha, hb])
    (fun a a' ha => by simp only [Compiler.exprNodes, ha]) p

theorem Normed.id {p q : Policy} (h : Normed p q) : q.id = p.id := by
  rcases h with rfl | ⟨k, rfl⟩
  · rfl
  · rw [id_splitPolicy]; rfl

theorem Normed.effect {p q : Policy} (h : Normed p q) : q.effect = p.effect := by
  rcases h with rfl | ⟨k, rfl⟩
  · rfl
  · rw [effect_splitPolicy]; rfl

theorem Normed.eval {p q : Policy} (h : Normed p q) (req : Request) (es : Entities) :
    evaluate q.toExpr req es = evaluate p.toExpr req es := by
  rcases h with rfl | ⟨k, rfl⟩
  · exact eval_rassocPolicy p req es
  · rw [eval_splitPolicy, eval_rassocPolicy]

theorem Normed.nodes {p q : Policy} (h : Normed p q) :
    Compiler.exprNodes q.toExpr = Compiler.exprNodes p.toExpr := by
  rcases h with rfl | ⟨k, rfl⟩
  · exact exprNodes_rassocPolicy p
  · rw [exprNodes_splitPolicy, exprNodes_rassocPolicy]

theorem policies_normed {ps qs : Policies} (h : List.Forall₂ Normed ps qs) :
    qs.map (fun p => (p.id, p.effect)) = ps.map (fun p => (p.id, p.effect)) := by
  induction h with
  | nil => rfl
  | cons hpq _ ih => simp only [List.map_cons, hpq.id, hpq.effect, ih]

theorem stats_normed {ps qs : Policies} (h : List.Forall₂ Normed ps qs) (req : Request)
    (es : Entities) :
    qs.map (fun p => IR.stat p.toExpr req es) = ps.map (fun p => IR.stat p.toExpr req es) := by
  induction h with
  | nil => rfl
  | cons hpq _ ih =>
    simp only [List.map_cons, ih]
    congr 1
    simp only [IR.stat, hpq.eval]

/-- The policies the compiler uses have the authorization of the policies it is given. -/
theorem isAuthorized_normed {ps qs : Policies} (h : List.Forall₂ Normed ps qs) (req : Request)
    (es : Entities) : isAuthorized req es qs = isAuthorized req es ps := by
  rw [← responseOf_stat req es qs, ← responseOf_stat req es ps, policies_normed h, stats_normed h]

theorem exprNodes_normed {ps qs : Policies} (h : List.Forall₂ Normed ps qs) :
    (qs.map fun p => Compiler.exprNodes p.toExpr) = ps.map fun p => Compiler.exprNodes p.toExpr := by
  induction h with
  | nil => rfl
  | cons hpq _ ih => simp only [List.map_cons, hpq.nodes, ih]

end Cedarc.Proof
