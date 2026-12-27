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
import CedarcProofs.CompleteDecisionMain
import CedarcProofs.TotalTyping
import CedarcProofs.Rewrite

/-!
# Completeness of `rewrite.dedup_conj`

`dedup_conj envs (p, m)` drops the conjuncts of the conditions of `p` that an earlier conjunct
already tests (`dedup_policy`), and retypes the result (`typing.merged_in`). Its `usize` limits
are the conjuncts it collects (`spine_list`, and the vector `seen` of `dedup_conds`, which grows by
the conjuncts of each condition) and the typing of the new policy (`type_all_in`, under
`polMeas`). We define the measure `dedupMeas a'`: twice the size of the expression of the Lean
policy, and the size of the expression of the Lean `dedupPolicy`. `dedup_conj` succeeds when it
fits (`dedup_conj_complete : DedupConjComplete dedupMeas`). A private copy, in the sense of the
plan, of a lemma of the full piece.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass
open cedarc_kernel

namespace CedarcProofs.Dec
open CedarcProofs

/-- The number of conjuncts of the `&&`-spine of an expression. -/
def spLen : types.Expr → Nat
  | .And a _ => spLen a + 1
  | .Lit _ | .Var _ | .Ite _ _ _ | .Or _ _ | .UnaryApp _ _ | .BinaryApp _ _ _ | .GetAttr _ _
  | .HasAttr _ _ | .ExtHasAttr _ _ _ | .Set _ | .Record _ | .Call _ _ => 1

theorem spLen_le : ∀ x : types.Expr, spLen x ≤ xsz x + 1
  | .And a b => by
    have := spLen_le a
    simp only [spLen, xsz]; omega
  | .Lit _ | .Var _ | .Ite _ _ _ | .Or _ _ | .UnaryApp _ _ | .BinaryApp _ _ _ | .GetAttr _ _
  | .HasAttr _ _ | .ExtHasAttr _ _ _ | .Set _ | .Record _ | .Call _ _ => by simp only [spLen, xsz]; omega

theorem spine_list_spec : ∀ (b : types.Expr), spLen b ≤ Usize.max →
    normalize.spine_list b ⦃ r => r.val.length = spLen b ⦄
  | .And a c, h => by
    rw [normalize.spine_list.eq_def]
    simp only [spLen] at h
    simp only [deref_bind]
    obtain ⟨l, hl, el⟩ := spec_ok_exists (spine_list_spec a (by omega))
    rw [hl, Std.bind_ok]
    obtain ⟨e, he, -⟩ := spec_ok_exists (clone_expr_spec c)
    rw [he, Std.bind_ok]
    obtain ⟨w, hw, ew⟩ := push_ok l e (by omega)
    rw [hw]; simp [ew, el, spLen]
  | .Lit _, _ | .Var _, _ | .Ite _ _ _, _ | .Or _ _, _ | .UnaryApp _ _, _ | .BinaryApp _ _ _, _
  | .GetAttr _ _, _ | .HasAttr _ _, _ | .ExtHasAttr _ _ _, _ | .Set _, _ | .Record _, _
  | .Call _ _, _ => by
    rw [normalize.spine_list.eq_def]; dsimp only
    step*
    simp_all [spLen]

theorem mem_expr_loop_spec (x : types.Expr) (l : alloc.vec.Vec types.Expr) (i : Usize) :
    rewrite.mem_expr_loop x l i ⦃ _ => True ⦄ := by
  loop_tot l i rewrite.mem_expr_loop.eq_1

attribute [step] mem_expr_loop_spec

theorem dedup_list_loop_spec (seen xs out : alloc.vec.Vec types.Expr) (i : Usize)
    (ho : out.val.length ≤ i.val) : rewrite.dedup_list_loop seen xs out i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  loop_tot_out xs i out rewrite.dedup_list_loop.eq_1

theorem fold_and_loop_spec (l : alloc.vec.Vec types.Expr) (hi : Usize) (acc : types.Expr) (j : Usize)
    (hhi : hi.val ≤ l.val.length) : normalize.fold_and_loop l hi acc j ⦃ _ => True ⦄ := by
  have := vec_len_le l
  induction hm : hi.val - j.val generalizing acc j with
  | zero =>
    rw [normalize.fold_and_loop.eq_1]
    have : ¬ j < hi := by intro h; have : j.val < hi.val := h; omega
    rw [ite_eq_right this]; simp
  | succ k ih =>
    rw [normalize.fold_and_loop.eq_1]
    have hlt : j < hi := by have : j.val < hi.val := by omega
                            exact this
    rw [ite_eq_left hlt]
    have hj : j.val < l.val.length := by have : j.val < hi.val := hlt; omega
    simp only [alloc.rc.Rc.new, Std.bind_ok]
    rw [index_ok _ _ hj, Std.bind_ok]
    obtain ⟨e1, he1, -⟩ := spec_ok_exists (clone_expr_spec l.val[j.val])
    obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
    rw [he1, Std.bind_ok, hj1, Std.bind_ok]
    exact ih _ j1 (by omega)

theorem fold_l_spec (l : alloc.vec.Vec types.Expr) : rewrite.fold_l l ⦃ _ => True ⦄ := by
  unfold rewrite.fold_l
  dsimp only
  split
  · simp
  · rename_i h0
    have h0' : 0 < l.val.length := by
      have : (alloc.vec.Vec.len l).val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      rw [len_val] at this; omega
    unfold normalize.fold_and
    rw [index_ok l 0#usize (by simpa using h0'), Std.bind_ok]
    obtain ⟨e, he, -⟩ := spec_ok_exists (clone_expr_spec (l.val[(0#usize : Usize).val]'(by simpa using h0')))
    rw [he, Std.bind_ok]
    exact fold_and_loop_spec l _ e 1#usize (by rw [len_val])

theorem dedup_body_spec (seen : alloc.vec.Vec types.Expr) (b : types.Expr) (h : spLen b ≤ Usize.max) :
    rewrite.dedup_body seen b ⦃ _ => True ⦄ := by
  unfold rewrite.dedup_body
  obtain ⟨v, hv, -⟩ := spec_ok_exists (spine_list_spec b h)
  rw [hv, Std.bind_ok]
  obtain ⟨v1, hv1, -⟩ := spec_ok_exists (dedup_list_loop_spec seen v (alloc.vec.Vec.new _) 0#usize
    (by simp))
  simp only [rewrite.dedup_list]
  rw [hv1, Std.bind_ok]
  exact fold_l_spec v1

theorem dedup_cond_spec (seen : alloc.vec.Vec types.Expr) (c : types.Condition)
    (h : spLen c.body ≤ Usize.max) : rewrite.dedup_cond seen c ⦃ _ => True ⦄ := by
  unfold rewrite.dedup_cond
  split
  · obtain ⟨e, he, -⟩ := spec_ok_exists (dedup_body_spec seen c.body h)
    rw [he]; simp
  · rw [clone_condition_total]; simp

theorem cond_seen_spec (c : types.Condition) (h : spLen c.body + 1 ≤ Usize.max) :
    rewrite.cond_seen c ⦃ r => r.val.length ≤ spLen c.body + 1 ⦄ := by
  unfold rewrite.cond_seen
  obtain ⟨e, he, -⟩ : ∃ e, policy.condition_to_expr c = ok e ∧ True := by
    unfold policy.condition_to_expr
    split
    · obtain ⟨e, he, -⟩ := spec_ok_exists (clone_expr_spec c.body); exact ⟨e, he, trivial⟩
    · obtain ⟨e, he, -⟩ := spec_ok_exists (clone_expr_spec c.body)
      exact ⟨types.Expr.UnaryApp types.UnaryOp.Not e, by rw [he, Std.bind_ok]; simp [alloc.rc.Rc.new],
        trivial⟩
  rw [he, Std.bind_ok]
  obtain ⟨o, ho, eo⟩ := push_ok (alloc.vec.Vec.new types.Expr) e (by simp; omega)
  rw [ho, Std.bind_ok]
  split
  · obtain ⟨sp, hsp, esp⟩ := spec_ok_exists (spine_list_spec c.body (by omega))
    rw [hsp, Std.bind_ok]
    unfold alloc.vec.Vec.append
    have hb : o.val.length + sp.val.length ≤ Usize.max := by rw [eo, esp]; simp; omega
    rw [dite_eq_left hb]
    simp [eo, esp]
  · simp [eo]

/-- The sum of the conjuncts of the conditions, each counted with its own. -/
def condsSp (cs : List types.Condition) : Nat := (cs.map fun c => spLen c.body + 1).sum

theorem condsSp_drop (cs : List types.Condition) (i : Nat) (h : i < cs.length) :
    condsSp (cs.drop i) = spLen cs[i].body + 1 + condsSp (cs.drop (i + 1)) := by
  unfold condsSp; rw [List.drop_eq_getElem_cons h, List.map_cons, List.sum_cons]

theorem dedup_conds_loop_spec (cs : alloc.vec.Vec types.Condition) :
    ∀ (seen : alloc.vec.Vec types.Expr) (out : alloc.vec.Vec types.Condition) (i : Usize),
      out.val.length ≤ i.val → seen.val.length + condsSp (cs.val.drop i.val) ≤ Usize.max →
      rewrite.dedup_conds_loop seen cs out i ⦃ _ => True ⦄ := by
  have := vec_len_le cs
  intro seen out i ho hb
  induction hm : cs.val.length - i.val generalizing seen out i with
  | zero =>
    rw [rewrite.dedup_conds_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
    rw [ite_eq_right this]; simp
  | succ k ih =>
    rw [rewrite.dedup_conds_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
    rw [ite_eq_left hlt]
    have hlt' : i.val < cs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    rw [index_ok _ _ hlt', Std.bind_ok]
    rw [condsSp_drop _ _ hlt'] at hb
    obtain ⟨c1, hc1, -⟩ := spec_ok_exists (dedup_cond_spec seen cs.val[i.val] (by omega))
    rw [hc1, Std.bind_ok]
    obtain ⟨o1, ho1, eo1⟩ := push_ok out c1 (by omega)
    rw [ho1, Std.bind_ok]
    obtain ⟨s, hs, es⟩ := spec_ok_exists (cond_seen_spec cs.val[i.val] (by omega))
    rw [hs, Std.bind_ok]
    unfold alloc.vec.Vec.append
    have hb2 : seen.val.length + s.val.length ≤ Usize.max := by omega
    rw [dite_eq_left hb2, Std.bind_ok]
    simp only [Aeneas.Std.uncurry]
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
    rw [hi2, Std.bind_ok]
    exact ih _ o1 i2 (by rw [eo1, ei2]; simp; omega)
      (by rw [ei2]; simp [alloc.vec.Vec.from_val]; omega) (by omega)

theorem condsSp_le (cs : List types.Condition) : condsSp cs ≤ 2 * csum cs := by
  induction cs with
  | nil => simp [condsSp, csum]
  | cons c cs ih =>
    have h1 := spLen_le c.body
    have h2 : xsz c.body ≤ condSz c := by unfold condSz; split <;> omega
    simp only [condsSp, csum, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem dedup_policy_spec (p : types.Policy) (h : 2 * polMeas p ≤ Usize.max) :
    rewrite.dedup_policy p ⦃ _ => True ⦄ := by
  unfold rewrite.dedup_policy
  have hc := condsSp_le p.condition.val
  have hpm : csum p.condition.val + 2 ≤ polMeas p := by
    unfold polMeas condsSz; omega
  have hmax : 4 ≤ Usize.max := by omega
  obtain ⟨e, he, -⟩ := spec_ok_exists (principal_scope_to_expr_spec p.principal_scope)
  obtain ⟨s0, hs0, es0⟩ := push_ok (alloc.vec.Vec.new types.Expr) e (by simp; omega)
  obtain ⟨e1, he1, -⟩ := spec_ok_exists (action_scope_to_expr_spec p.action_scope)
  obtain ⟨s1, hs1, es1⟩ := push_ok s0 e1 (by rw [es0]; simp; omega)
  obtain ⟨e2, he2, -⟩ := spec_ok_exists (resource_scope_to_expr_spec p.resource_scope)
  obtain ⟨s2, hs2, es2⟩ := push_ok s1 e2 (by rw [es1, es0]; simp; omega)
  rw [he, Std.bind_ok, hs0, Std.bind_ok, he1, Std.bind_ok, hs1, Std.bind_ok, he2, Std.bind_ok,
    hs2, Std.bind_ok]
  obtain ⟨v, hv, -⟩ := spec_ok_exists (dedup_conds_loop_spec p.condition s2 (alloc.vec.Vec.new _)
    0#usize (by simp) (by rw [es2, es1, es0]; simp; omega))
  simp only [rewrite.dedup_conds]
  rw [hv, Std.bind_ok, with_conditions_total]; simp

/-- The measure of `dedup_conj envs a`: twice the size of the expression of the policy (the
    conjuncts collected), and the size of the expression of the deduplicated policy (its
    typing). -/
def dedupMeas (_envs : List TypeEnv) (a : Policy × Merged.MTypedExpr) : Nat :=
  max (2 * exprMeas a.1.toExpr) (exprMeas (Rewrite.dedupPolicy a.1).toExpr)

theorem polMeas_eq {p : types.Policy} {p' : Policy} (h : RPolicy p p') :
    polMeas p = exprMeas p'.toExpr := by
  obtain ⟨e, he, hx⟩ := spec_ok_exists (policy_to_expr_size p)
  rw [← hx]; exact xsz_rel (policy_to_expr_rel h he)

theorem conds_eq_loop_spec (a b : alloc.vec.Vec types.Condition) (i : Usize)
    (hl : a.val.length = b.val.length) : rewrite.conds_eq_loop a b i ⦃ _ => True ⦄ := by
  loop_tot a i rewrite.conds_eq_loop.eq_1

/-- `dedup_conj` succeeds when `dedupMeas` of the Lean arguments fits. -/
theorem dedup_conj_complete : DedupConjComplete dedupMeas := by
  intro envs envs' he a a' ha hb
  obtain ⟨p, m⟩ := a
  obtain ⟨p', m'⟩ := a'
  obtain ⟨hp, hm⟩ := ha
  simp only at hp hm
  simp only [dedupMeas, Nat.max_le] at hb
  rw [← polMeas_eq hp] at hb
  unfold rewrite.dedup_conj
  simp only [Aeneas.Std.uncurry]
  obtain ⟨q, hq, -⟩ := spec_ok_exists (dedup_policy_spec p (by omega))
  have eq := dedup_policy_rel hp hq
  rw [hq, Std.bind_ok]
  obtain ⟨b, hb1⟩ : ∃ b, rewrite.conds_eq q.condition p.condition = ok b := by
    unfold rewrite.conds_eq
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · rename_i h
      obtain ⟨r, hr, -⟩ := spec_ok_exists (conds_eq_loop_spec q.condition p.condition 0#usize
        (by have : ¬ (alloc.vec.Vec.len q.condition != alloc.vec.Vec.len p.condition) = true := h
            simp at this; exact this))
      exact ⟨r, hr⟩
  rw [hb1, Std.bind_ok]
  split
  · exact ⟨_, rfl⟩
  · have hq2 : polMeas q ≤ Usize.max := by rw [polMeas_eq eq]; exact hb.2
    obtain ⟨r, hr⟩ : ∃ r, typing.merged_in 0#usize q envs = ok r := by
      unfold typing.merged_in
      obtain ⟨⟨m1, rs⟩, h1, -⟩ := spec_ok_exists (type_all_in_spec q envs hq2)
      rw [h1, Std.bind_ok]
      simp only [Aeneas.Std.uncurry]
      obtain ⟨r, hr, -⟩ := spec_ok_exists (merged_in_loop_spec 0#usize m1 rs _ 0#usize rfl (by simp))
      exact ⟨r, hr⟩
    rw [hr, Std.bind_ok]
    cases r <;> exact ⟨_, rfl⟩

end CedarcProofs.Dec

namespace CedarcProofs

open Dec in
/-- Proves that the Rust `steps::decision_code` returns `Ok` on related inputs, with the
measure of `rewrite::dedup_policy` fixed to `dedupMeas`. This is `decision_code_complete`
with its hypothesis `DedupConjComplete` discharged by `dedup_conj_complete`. -/
theorem decision_code_complete_dedup (M : IRMeas) (hA : AsmComplete M.asm)
    (hN : NormStepComplete M.normStep)
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv} (he : REnvs envs envs')
    {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms.val ms')
    (hT : List.Forall₂ (fun p m => mergedIn p envs' = .ok m) ps' ms')
    (hfit : decisionMeas M dedupMeas envs' ps' ms' ≤ Usize.max) :
    ∃ c, cedarc_kernel.steps.decision_code envs ps ms = ok (.Ok c) :=
  decision_code_complete M hA hN dedupMeas dedup_conj_complete he hp hm hT hfit

end CedarcProofs
