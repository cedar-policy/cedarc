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
import CedarcProofs.SizeDecisionInst

/-!
# The level 0 steps of the decision path keep the atoms of a policy

The level 0 steps of the decision path (`Steps.decisionPolicy`) rewrite the bodies of the
conditions of a policy: `Rewrite.dedupPolicy` deletes repeated conjuncts, `rassocPolicy`
re-associates the conjunctions and `splitPolicy` cuts the first body. Each rewritten body is
built with `&&` from conjuncts of the original body, or is `true`. Since the atom measure of
`a && b` is the larger of those of `a` and `b`, the atom measure of the expression of the
rewritten policy is at most that of the original (`decisionPolicy_atoms_le`,
`normMerged_atoms_le`). We conclude that the atom bounds of the decision program and of the
decision block of a template hold with the atom measure of the policies given to the compiler
(`decisionCode_atoms_le_ps`, `blockCode_atoms_le_p`).
-/

open Cedar.Spec Cedar.Validation
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler Cedarc.Merged Cedarc.DecisionPath

namespace CedarcProofs.SzD
open CedarcProofs Cedarc.Normalize

/-! ### Bodies -/

theorem spineE_atoms : ∀ (b : Expr), ∀ x ∈ (spineE b).1 :: (spineE b).2, exprAtomMax x ≤ exprAtomMax b
  | .and a c => by
    intro x hx
    have ih := spineE_atoms a
    simp only [spineE, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ih
    have ha := (exprAtomMax_and a c).1
    have hc := (exprAtomMax_and a c).2
    rcases hx with h | (h | h)
    · exact Nat.le_trans (ih x (.inl h)) ha
    · exact Nat.le_trans (ih x (.inr h)) ha
    · rw [h]; exact hc
  | .lit .. | .var .. | .ite .. | .or .. | .unaryApp .. | .binaryApp .. | .getAttr ..
  | .hasAttr .. | .extHasAttr .. | .set .. | .record .. | .call .. => by
    intro x hx
    simp only [spineE, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]

theorem foldAnd_atoms {B : Nat} : ∀ (h : Expr) (t : List Expr), exprAtomMax h ≤ B →
    (∀ x ∈ t, exprAtomMax x ≤ B) → exprAtomMax (foldAnd h t) ≤ B
  | _, [], hh, _ => hh
  | h, r :: R, hh, ht => by
    simp only [foldAnd]
    refine foldAnd_atoms _ R ?_ fun x hx => ht x (List.mem_cons_of_mem _ hx)
    have := ht r (List.mem_cons_self ..)
    simp only [exprAtomMax]; omega

theorem conjAny_atoms {B : Nat} : ∀ (y : Expr) (zs : List Expr), exprAtomMax y ≤ B →
    (∀ x ∈ zs, exprAtomMax x ≤ B) → exprAtomMax (conjAny y zs) ≤ B
  | _, [], hy, _ => hy
  | y, z :: zs, hy, hz => by
    simp only [conjAny]
    have := conjAny_atoms z zs (hz z (List.mem_cons_self ..)) fun x hx => hz x (List.mem_cons_of_mem _ hx)
    simp only [exprAtomMax]; omega

theorem rassocAt_atoms (i : Nat) (b : Expr) : exprAtomMax (rassocAt i b) ≤ exprAtomMax b := by
  have hL := spineE_atoms b
  unfold rassocAt
  dsimp only
  split
  · exact le_rfl
  · rename_i s S hd
    have hs : ∀ x ∈ s :: S, exprAtomMax x ≤ exprAtomMax b := fun x hx => by
      rw [← hd] at hx; exact hL x (List.mem_of_mem_drop hx)
    have hc := conjAny_atoms s S (hs s (List.mem_cons_self ..)) fun x hx => hs x (List.mem_cons_of_mem _ hx)
    split
    · exact hc
    · rename_i h t ht
      have hh : ∀ x ∈ h :: t, exprAtomMax x ≤ exprAtomMax b := fun x hx => by
        rw [← ht] at hx; exact hL x (List.mem_of_mem_take hx)
      have hf := foldAnd_atoms h t (hh h (List.mem_cons_self ..)) fun x hx => hh x (List.mem_cons_of_mem _ hx)
      simp only [exprAtomMax]; omega

theorem rassocBody_atoms (b : Expr) : exprAtomMax (rassocBody b) ≤ exprAtomMax b := by
  unfold rassocBody
  split
  · exact le_rfl
  · exact rassocAt_atoms _ _

theorem mem_dedupList : ∀ {seen l : List Expr} {x : Expr}, x ∈ Rewrite.dedupList seen l → x ∈ l
  | _, [], _, h => by simp [Rewrite.dedupList] at h
  | seen, y :: l, x, h => by
    simp only [Rewrite.dedupList] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dedupList h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_dedupList h)

theorem dedupBody_atoms (seen : List Expr) (b : Expr) :
    exprAtomMax (Rewrite.dedupBody seen b) ≤ exprAtomMax b := by
  unfold Rewrite.dedupBody Rewrite.foldL
  have hL := spineE_atoms b
  split
  · simp [exprAtomMax, primAtom]
  · rename_i h t ht
    have hm : ∀ x ∈ h :: t, exprAtomMax x ≤ exprAtomMax b := fun x hx => by
      rw [← ht] at hx; exact hL x (mem_dedupList hx)
    exact foldAnd_atoms h t (hm h (List.mem_cons_self ..)) fun x hx => hm x (List.mem_cons_of_mem _ hx)

/-! ### Conditions and policies -/

/-- Returns the largest atom measure of the expressions of the conditions `cs`. -/
def condsAtom (cs : Conditions) : Nat := cs.foldr (fun c n => max (exprAtomMax c.toExpr) n) 0

theorem condsAtom_append (a b : Conditions) :
    condsAtom (a ++ b) = max (condsAtom a) (condsAtom b) := by
  induction a with
  | nil => simp [condsAtom]
  | cons c a ih => simp only [condsAtom, List.cons_append, List.foldr_cons] at ih ⊢; omega

theorem condsAtom_reverse (cs : Conditions) : condsAtom cs.reverse = condsAtom cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.reverse_cons, condsAtom_append, ih]
    simp only [condsAtom, List.foldr_cons, List.foldr_nil]; omega

theorem foldl_conds_atoms : ∀ (l : Conditions) (e : Expr),
    exprAtomMax (l.foldl (fun expr c => .and c.toExpr expr) e) = max (exprAtomMax e) (condsAtom l)
  | [], e => by simp [condsAtom]
  | c :: l, e => by
    simp only [List.foldl_cons]
    rw [foldl_conds_atoms l]
    simp only [exprAtomMax, condsAtom, List.foldr_cons]
    omega

theorem conditions_atoms (cs : Conditions) : exprAtomMax (Conditions.toExpr cs) = condsAtom cs := by
  unfold Conditions.toExpr
  split
  · rename_i h
    rw [List.reverse_eq_nil_iff] at h
    subst h
    simp [exprAtomMax, primAtom, condsAtom]
  · rename_i c rest h
    rw [foldl_conds_atoms, ← condsAtom_reverse cs, h]
    simp only [condsAtom, List.foldr_cons]

/-- States that the condition `c'` has the kind of `c` and a body whose atom measure is at most
    that of the body of `c`. -/
def CondLE (c c' : Condition) : Prop := c'.kind = c.kind ∧ exprAtomMax c'.body ≤ exprAtomMax c.body

theorem condLE_toExpr {c c' : Condition} (h : CondLE c c') :
    exprAtomMax c'.toExpr ≤ exprAtomMax c.toExpr := by
  unfold Condition.toExpr
  rw [h.1]
  split
  · exact h.2
  · have := h.2
    simp only [exprAtomMax, unaryAtom]; omega

theorem condsAtom_le : ∀ {cs cs' : Conditions}, List.Forall₂ CondLE cs cs' →
    condsAtom cs' ≤ condsAtom cs
  | [], [], .nil => le_rfl
  | _ :: _, _ :: _, .cons h hs => by
    have := condsAtom_le hs
    have := condLE_toExpr h
    simp only [condsAtom, List.foldr_cons] at *
    omega

theorem policy_atoms_le {p q : Policy} (h1 : q.principalScope = p.principalScope)
    (h2 : q.actionScope = p.actionScope) (h3 : q.resourceScope = p.resourceScope)
    (hc : List.Forall₂ CondLE p.condition q.condition) :
    exprAtomMax q.toExpr ≤ exprAtomMax p.toExpr := by
  unfold Policy.toExpr
  rw [h1, h2, h3]
  have := condsAtom_le hc
  simp only [exprAtomMax, conditions_atoms]
  omega

theorem forall₂_condLE_refl : ∀ cs : Conditions, List.Forall₂ CondLE cs cs
  | [] => .nil
  | _ :: cs => .cons ⟨rfl, le_rfl⟩ (forall₂_condLE_refl cs)

theorem dedupConds_le : ∀ (seen : List Expr) (cs : Conditions),
    List.Forall₂ CondLE cs (Rewrite.dedupConds seen cs)
  | _, [] => .nil
  | seen, c :: cs => by
    simp only [Rewrite.dedupConds]
    refine .cons ?_ (dedupConds_le _ cs)
    unfold Rewrite.dedupCond
    split
    · exact ⟨by simp [*], dedupBody_atoms _ _⟩
    · exact ⟨rfl, le_rfl⟩

theorem dedupPolicy_atoms_le (p : Policy) :
    exprAtomMax (Rewrite.dedupPolicy p).toExpr ≤ exprAtomMax p.toExpr :=
  policy_atoms_le rfl rfl rfl (dedupConds_le _ _)

theorem rassocPolicy_atoms_le (p : Policy) :
    exprAtomMax (rassocPolicy p).toExpr ≤ exprAtomMax p.toExpr := by
  refine policy_atoms_le rfl rfl rfl ?_
  simp only [rassocPolicy]
  generalize p.condition = cs
  induction cs with
  | nil => exact .nil
  | cons c cs ih => exact .cons ⟨rfl, rassocBody_atoms _⟩ ih

theorem splitPolicy_atoms_le (k : Nat) (p : Policy) :
    exprAtomMax (splitPolicy k p).toExpr ≤ exprAtomMax p.toExpr := by
  unfold splitPolicy
  split
  · rename_i c cs hc
    refine policy_atoms_le rfl rfl rfl ?_
    rw [hc]
    exact .cons ⟨rfl, rassocAt_atoms _ _⟩ (forall₂_condLE_refl cs)
  · exact le_rfl

/-- For every policy `p` and typing `m`, the atom measure of the expression of the policy
    `(Normalize.normMerged p m).1` is at most that of `p`. -/
theorem normMerged_atoms_le (p : Policy) (m : MTypedExpr) :
    exprAtomMax (normMerged p m).1.toExpr ≤ exprAtomMax p.toExpr := by
  unfold normMerged normMergedShare
  dsimp only
  split
  · exact rassocPolicy_atoms_le p
  · exact Nat.le_trans (splitPolicy_atoms_le _ _) (rassocPolicy_atoms_le p)

/-- For all environments `envs` and pairs `a` of a policy and a typing, the atom measure of the
    expression of the policy `(Steps.decisionPolicy envs a).1` is at most that of `a.1`. -/
theorem decisionPolicy_atoms_le (envs : List TypeEnv) (a : Policy × MTypedExpr) :
    exprAtomMax (Steps.decisionPolicy envs a).1.toExpr ≤ exprAtomMax a.1.toExpr := by
  unfold Steps.decisionPolicy
  dsimp only
  refine Nat.le_trans (normMerged_atoms_le _ _) ?_
  unfold Rewrite.retypeWith
  split
  · exact le_rfl
  · split
    · exact dedupPolicy_atoms_le _
    · exact le_rfl

/-- For all environments `envs`, policies `ps` and typings `ms`, the atom measure of the
    policies `decPolicies envs ps ms` is at most that of `ps`. -/
theorem decPolicies_atoms_le (envs : List TypeEnv) (ps : Policies) (ms : List MTypedExpr) :
    polAtomMax (decPolicies envs ps ms) ≤ polAtomMax ps := by
  unfold polAtomMax
  refine (foldr_max_le (fun p : Policy => exprAtomMax p.toExpr) _ _).2 fun q hq => ?_
  unfold decPolicies Steps.policiesAll at hq
  rw [List.map_map] at hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
  exact Nat.le_trans (decisionPolicy_atoms_le envs a)
    (le_foldr_max_of_mem (fun p : Policy => exprAtomMax p.toExpr) (List.of_mem_zip ha).1)

/-! ### The atom bounds with the policies given to the compiler -/

/-- For all environments `envs`, policies `ps` and typings `ms` such that `mergedIn p envs`
    returns the typing at the position of each policy `p`, the atom measure of
    `Steps.decisionCode envs ps ms` is at most the largest of `envsAtomMax envs`,
    `polAtomMax ps` and `uidCount (Steps.decisionCode envs ps ms)`. -/
theorem decisionCode_atoms_le_ps {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    codeAtomMax (Steps.decisionCode envs ps ms) ≤
      max (max (envsAtomMax envs) (polAtomMax ps)) (uidCount (Steps.decisionCode envs ps ms)) := by
  have h1 := decisionCode_atoms_le hT
  have h2 := decPolicies_atoms_le envs ps ms
  omega

/-- For every policy `p`, environments `envs` and typing `m` such that `mergedIn p envs`
    returns `m`, the atom measure of `DecisionPath.codeOf envs [Normalize.normMerged p m]` is
    at most the largest of `envsAtomMax envs`, `exprAtomMax p.toExpr` and its `uidCount`. -/
theorem blockCode_atoms_le_p {p : Policy} {envs : List TypeEnv} {m : MTypedExpr}
    (hm : mergedIn p envs = .ok m) :
    codeAtomMax (DecisionPath.codeOf envs [Normalize.normMerged p m]) ≤
      max (max (envsAtomMax envs) (exprAtomMax p.toExpr))
        (uidCount (DecisionPath.codeOf envs [Normalize.normMerged p m])) := by
  have h1 := (blockCode_uids_atoms_le hm).2.2
  have h2 := normMerged_atoms_le p m
  omega

end CedarcProofs.SzD
