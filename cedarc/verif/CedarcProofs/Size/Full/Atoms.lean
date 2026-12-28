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
import CedarcProofs.Size.Full.Code

/-!
# Atoms of the code of the full path, by the input policies

The level 0 steps of the full path (`Steps.fullPolicy`: `Rewrite.retypeWith`, which may delete
repeated conjuncts with `Rewrite.dedupPolicy`, then `Normalize.normMerged`, which nests
conjuncts to the right with `Normalize.rassocPolicy` and may cut the first condition with
`Normalize.splitPolicy`) only delete and re-associate the conjuncts of the condition bodies of
a policy. So the atom measure `exprAtomMax` of the policy they return is at most that of the
policy they are given (`fullPolicy_atom_le`, `normMerged_atom_le`). With `codeOf_atoms_le`, this
bounds the atom measure of the code of the full path by the atoms of the input policies and of
the environments (`fullCode_atoms_le`, `fullTemplateCode_atoms_le`).
-/

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler Cedarc.FullPath Cedarc.Normalize Cedarc.Rewrite

namespace CedarcProofs

namespace SzF

/-- Returns the largest `exprAtomMax` of the expressions of `l`, and 0 if `l` is empty. -/
def atomsL (l : List Expr) : Nat := l.foldr (fun x n => max (exprAtomMax x) n) 0

theorem foldr_max_sub {α : Type} (f : α → Nat) {l' l : List α} (h : ∀ x ∈ l', x ∈ l) :
    l'.foldr (fun x n => max (f x) n) 0 ≤ l.foldr (fun x n => max (f x) n) 0 :=
  foldr_max_le_of fun x hx => le_foldr_max_of_mem f (h x hx)

theorem atomsL_sub {l' l : List Expr} (h : ∀ x ∈ l', x ∈ l) : atomsL l' ≤ atomsL l :=
  foldr_max_sub exprAtomMax h

theorem atomsL_append (l l' : List Expr) : atomsL (l ++ l') = max (atomsL l) (atomsL l') := by
  induction l with
  | nil => simp [atomsL]
  | cons x l ih =>
    simp only [List.cons_append, atomsL, List.foldr_cons] at ih ⊢
    omega

theorem foldAnd_atom : ∀ (a : Expr) (R : List Expr),
    exprAtomMax (foldAnd a R) = max (exprAtomMax a) (atomsL R)
  | a, [] => by simp [foldAnd, atomsL]
  | a, r :: R => by
    simp only [foldAnd]
    rw [foldAnd_atom]
    simp only [exprAtomMax, atomsL, List.foldr_cons]
    omega

theorem conjAny_atom : ∀ (y : Expr) (zs : List Expr),
    exprAtomMax (conjAny y zs) = max (exprAtomMax y) (atomsL zs)
  | y, [] => by simp [conjAny, atomsL]
  | y, z :: zs => by
    simp only [conjAny, exprAtomMax]
    rw [conjAny_atom]
    simp only [atomsL, List.foldr_cons]

theorem spine_atom : ∀ b : Expr, atomsL ((spineE b).1 :: (spineE b).2) = exprAtomMax b
  | .and a c => by
    have ih := spine_atom a
    simp only [spineE]
    rw [← List.cons_append, atomsL_append, ih]
    simp only [atomsL, List.foldr_cons, List.foldr_nil, exprAtomMax]
    omega
  | .lit _ | .var _ | .ite _ _ _ | .or _ _ | .unaryApp _ _ | .binaryApp _ _ _ | .getAttr _ _
  | .hasAttr _ _ | .extHasAttr _ _ _ | .set _ | .record _ | .call _ _ => by
    simp only [spineE, atomsL, List.foldr_cons, List.foldr_nil]
    omega

/-- The atom measure of `rassocAt i b` is at most that of `b`: it has the conjuncts of `b`. -/
theorem rassocAt_atom_le (i : Nat) (b : Expr) : exprAtomMax (rassocAt i b) ≤ exprAtomMax b := by
  unfold rassocAt
  have hs := spine_atom b
  dsimp only
  generalize (spineE b).1 :: (spineE b).2 = L at hs ⊢
  split
  · exact Nat.le_refl _
  · rename_i s S hd
    have h1 : atomsL (s :: S) ≤ atomsL L :=
      atomsL_sub fun x hx => List.mem_of_mem_drop (by rw [hd]; exact hx)
    simp only [atomsL, List.foldr_cons] at h1
    split
    · rw [conjAny_atom]
      simp only [atomsL] at hs ⊢
      omega
    · rename_i h t ht
      have h2 : atomsL (h :: t) ≤ atomsL L :=
        atomsL_sub fun x hx => List.mem_of_mem_take (by rw [ht]; exact hx)
      simp only [atomsL, List.foldr_cons] at h2
      simp only [exprAtomMax]
      rw [foldAnd_atom, conjAny_atom]
      simp only [atomsL] at hs ⊢
      omega

theorem rassocBody_atom_le (b : Expr) : exprAtomMax (rassocBody b) ≤ exprAtomMax b := by
  unfold rassocBody
  split
  · exact Nat.le_refl _
  · exact rassocAt_atom_le _ _

theorem dedupList_sub : ∀ (seen l : List Expr), ∀ x ∈ dedupList seen l, x ∈ l
  | _, [], x, hx => by simp [dedupList] at hx
  | seen, y :: l, x, hx => by
    simp only [dedupList] at hx
    split at hx
    · exact List.mem_cons_of_mem _ (dedupList_sub seen l x hx)
    · rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (dedupList_sub _ l x hx)

theorem dedupBody_atom_le (seen : List Expr) (b : Expr) :
    exprAtomMax (dedupBody seen b) ≤ exprAtomMax b := by
  unfold dedupBody
  have hs := spine_atom b
  have hsub := atomsL_sub (dedupList_sub seen (spineList b))
  generalize dedupList seen (spineList b) = l at hsub ⊢
  unfold spineList at hsub
  rw [hs] at hsub
  cases l with
  | nil => simp [foldL, exprAtomMax, primAtom]
  | cons h t =>
    simp only [foldL]
    rw [foldAnd_atom]
    simp only [atomsL, List.foldr_cons] at hsub ⊢
    omega

/-! ### Atoms of a policy -/

theorem cond_toExpr_atom (c : Condition) : exprAtomMax c.toExpr = exprAtomMax c.body := by
  unfold Condition.toExpr
  split <;> simp [exprAtomMax, unaryAtom]

theorem foldl_cond_atom : ∀ (L : List Condition) (init : Expr),
    exprAtomMax (L.foldl (fun e c => .and c.toExpr e) init) =
      max (exprAtomMax init) (L.foldr (fun c n => max (exprAtomMax c.body) n) 0)
  | [], init => by simp
  | c :: L, init => by
    simp only [List.foldl_cons, List.foldr_cons]
    rw [foldl_cond_atom L]
    simp only [exprAtomMax, cond_toExpr_atom]
    omega

/-- The atom measure of `Conditions.toExpr cs` is `condAtom cs`, the largest atom measure of a
    body of `cs`. -/
theorem conditions_atom (cs : Conditions) : exprAtomMax (Conditions.toExpr cs) = condAtom cs := by
  have h1 := foldr_max_sub (fun c : Condition => exprAtomMax c.body)
    (l' := cs.reverse) (l := cs) (fun x hx => List.mem_reverse.1 hx)
  have h2 := foldr_max_sub (fun c : Condition => exprAtomMax c.body)
    (l' := cs) (l := cs.reverse) (fun x hx => List.mem_reverse.2 hx)
  unfold Conditions.toExpr condAtom
  split
  · rename_i hrev
    have : cs = [] := List.reverse_eq_nil_iff.1 hrev
    subst this
    simp [exprAtomMax, primAtom]
  · rename_i c cs' hrev
    rw [foldl_cond_atom, cond_toExpr_atom]
    rw [hrev] at h1 h2
    simp only [List.foldr_cons] at h1 h2
    omega

theorem policy_atom (p : Policy) :
    exprAtomMax p.toExpr =
      max (exprAtomMax p.principalScope.toExpr)
        (max (exprAtomMax p.actionScope.toExpr)
          (max (exprAtomMax p.resourceScope.toExpr) (condAtom p.condition))) := by
  simp only [Policy.toExpr, exprAtomMax, conditions_atom]

theorem policy_atom_le_of {p q : Policy} (hP : q.principalScope = p.principalScope)
    (hA : q.actionScope = p.actionScope) (hR : q.resourceScope = p.resourceScope)
    (hc : condAtom q.condition ≤ condAtom p.condition) :
    exprAtomMax q.toExpr ≤ exprAtomMax p.toExpr := by
  rw [policy_atom, policy_atom, hP, hA, hR]
  omega

theorem condAtom_map_le {f : Condition → Condition} :
    ∀ {cs : Conditions}, (∀ c ∈ cs, exprAtomMax (f c).body ≤ exprAtomMax c.body) →
      condAtom (cs.map f) ≤ condAtom cs
  | [], _ => by simp [condAtom]
  | c :: cs, h => by
    have := h c (by simp)
    have := condAtom_map_le (cs := cs) fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    simp only [condAtom, List.map_cons, List.foldr_cons] at this ⊢
    omega

theorem dedupConds_atom_le : ∀ (seen : List Expr) (cs : Conditions),
    condAtom (dedupConds seen cs) ≤ condAtom cs
  | _, [] => by simp [dedupConds, condAtom]
  | seen, c :: cs => by
    have ih := dedupConds_atom_le (condSeen c ++ seen) cs
    have hc : exprAtomMax (dedupCond seen c).body ≤ exprAtomMax c.body := by
      unfold dedupCond
      split
      · exact dedupBody_atom_le seen c.body
      · exact Nat.le_refl _
    simp only [dedupConds, condAtom, List.foldr_cons] at ih ⊢
    omega

/-- The atom measure of `dedupPolicy p` is at most that of `p`. -/
theorem dedupPolicy_atom_le (p : Policy) :
    exprAtomMax (dedupPolicy p).toExpr ≤ exprAtomMax p.toExpr :=
  policy_atom_le_of rfl rfl rfl (dedupConds_atom_le _ _)

theorem rassocPolicy_atom_le (p : Policy) :
    exprAtomMax (rassocPolicy p).toExpr ≤ exprAtomMax p.toExpr :=
  policy_atom_le_of rfl rfl rfl (condAtom_map_le fun c _ => rassocBody_atom_le c.body)

theorem splitPolicy_atom_le (k : Nat) (p : Policy) :
    exprAtomMax (splitPolicy k p).toExpr ≤ exprAtomMax p.toExpr := by
  unfold splitPolicy
  split
  · rename_i c cs hc
    refine policy_atom_le_of rfl rfl rfl ?_
    rw [hc]
    have := rassocAt_atom_le k c.body
    simp only [condAtom, List.foldr_cons]
    omega
  · exact Nat.le_refl _

/-- The atom measure of the policy that `Normalize.normMerged p m` returns is at most that of
    `p`. -/
theorem normMerged_atom_le (p : Policy) (m : Merged.MTypedExpr) :
    exprAtomMax (normMerged p m).1.toExpr ≤ exprAtomMax p.toExpr := by
  unfold normMerged normMergedShare
  dsimp only
  split
  · exact rassocPolicy_atom_le p
  · exact Nat.le_trans (splitPolicy_atom_le _ _) (rassocPolicy_atom_le p)

theorem retypeWith_atom_le (envs : List TypeEnv) (a : Policy × Merged.MTypedExpr) :
    exprAtomMax (retypeWith envs a).1.toExpr ≤ exprAtomMax a.1.toExpr := by
  unfold retypeWith
  split
  · exact Nat.le_refl _
  · split
    · exact dedupPolicy_atom_le a.1
    · exact Nat.le_refl _

/-- The atom measure of the policy that the level 0 steps of the full path
    (`Steps.fullPolicy envs a`) return is at most that of the policy `a.1`. -/
theorem fullPolicy_atom_le (envs : List TypeEnv) (a : Policy × Merged.MTypedExpr) :
    exprAtomMax (Steps.fullPolicy envs a).1.toExpr ≤ exprAtomMax a.1.toExpr := by
  unfold Steps.fullPolicy
  exact Nat.le_trans (normMerged_atom_le _ _) (retypeWith_atom_le envs a)

end SzF

open SzF

/-- **Atoms of the full program.** For all environments `envs`, modes, policies `ps` and typings
    `ms` such that `mergedIn p envs` returns the typing at the position of `p`, the atom measure
    `codeAtomMax` of `Steps.fullCode envs mode ps ms` is at most the largest of `polAtomMax ps`
    (the largest atom of a policy), `envsAtomMax envs` (the largest atom of an environment) and
    the uid count `uidCount` of the code. -/
theorem fullCode_atoms_le {envs : List TypeEnv} (mode : Mode) {ps : Policies}
    {ms : List Merged.MTypedExpr} (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    codeAtomMax (Steps.fullCode envs mode ps ms) ≤
      max (max (polAtomMax ps) (envsAtomMax envs)) (uidCount (Steps.fullCode envs mode ps ms)) := by
  have h := fullCode_atoms_le_steps mode hT
  have hq : polAtomMax ((Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.fst) ≤
      polAtomMax ps := by
    unfold polAtomMax Steps.policiesAll
    refine foldr_max_le_of fun q hq => ?_
    simp only [List.map_map, List.mem_map, Function.comp_def] at hq
    obtain ⟨a, ha, rfl⟩ := hq
    exact Nat.le_trans (fullPolicy_atom_le envs a)
      (le_foldr_max_of_mem (fun p : Policy => exprAtomMax p.toExpr) (List.of_mem_zip ha).1)
  omega

/-- **Atoms of the full program of a template block.** For all environments `envs`, modes,
    policies `p` and typings `m` such that `mergedIn p envs` returns `m`, the atom measure
    `codeAtomMax` of `FullPath.codeOf envs mode [Normalize.normMerged p m]` is at most the
    largest of `exprAtomMax p.toExpr`, `envsAtomMax envs` and the uid count of the code. -/
theorem fullTemplateCode_atoms_le {envs : List TypeEnv} (mode : Mode) {p : Policy}
    {m : Merged.MTypedExpr} (h : mergedIn p envs = .ok m) :
    codeAtomMax (codeOf envs mode [Normalize.normMerged p m]) ≤
      max (max (exprAtomMax p.toExpr) (envsAtomMax envs))
        (uidCount (codeOf envs mode [Normalize.normMerged p m])) := by
  obtain ⟨-, hq⟩ := Proof.normMerged_inv h
  refine codeOf_atoms_le mode (fun pm hpm => ?_) (fun pm hpm => ?_) (Nat.le_max_right _ _)
  · simp only [List.mem_singleton] at hpm
    subst hpm
    exact hq
  · simp only [List.mem_singleton] at hpm
    subst hpm
    have := normMerged_atom_le p m
    omega

end CedarcProofs
