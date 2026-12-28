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
import CedarcProofs.Size.Full.Atoms

/-!
# Nodes and atoms of the policies of the full path, by the sizes of the input

The bounds of `Size/Full/Bound.lean`, `Size/Full/Code.lean` and `Size/Full/Atoms.lean` are stated with the number of
nodes `exprNodes` and the atom measure `exprAtomMax` of the policies. We relate them to the
sizes of the input of `CP/Size/Defs.lean`.

* `exprNodes_le_exprMeas`: `exprNodes e ≤ 3 * exprMeas e + 1` for every expression `e`.
* `trueified_atom_le`: the atom measure of the trueified template `trueified id t` is at most
  `templateAtomMax t`, for every id `id`; and `fullTemplateCode_atoms_le_t` restates the bound
  of the atoms of the code of a template block with `templateAtomMax t`.
-/

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler Cedarc.FullPath

namespace CedarcProofs

namespace SzF

mutual
theorem exprNodes_le_meas : ∀ e : Expr, exprNodes e ≤ 3 * exprMeas e + 1
  | .lit _ | .var _ => by simp only [exprNodes, exprMeas]; omega
  | .ite a b c => by
    have := exprNodes_le_meas a; have := exprNodes_le_meas b; have := exprNodes_le_meas c
    simp only [exprNodes, exprMeas]; omega
  | .and a b | .or a b | .binaryApp _ a b => by
    have := exprNodes_le_meas a; have := exprNodes_le_meas b
    simp only [exprNodes, exprMeas]; omega
  | .unaryApp _ a | .getAttr a _ | .hasAttr a _ | .extHasAttr a _ _ => by
    have := exprNodes_le_meas a
    simp only [exprNodes, exprMeas]; omega
  | .set xs | .call _ xs => by
    have := exprNodesList_le_meas xs
    simp only [exprNodes, exprMeas]; omega
  | .record axs => by
    have := exprNodesRec_le_meas axs
    simp only [exprNodes, exprMeas]; omega
theorem exprNodesList_le_meas : ∀ xs : List Expr, exprNodesList xs ≤ 3 * exprsMeas xs
  | [] => by simp only [exprNodesList, exprsMeas]; omega
  | x :: xs => by
    have := exprNodes_le_meas x; have := exprNodesList_le_meas xs
    simp only [exprNodesList, exprsMeas]; omega
theorem exprNodesRec_le_meas : ∀ axs : List (Attr × Expr), exprNodesRec axs ≤ 3 * attrsMeas axs
  | [] => by simp only [exprNodesRec, attrsMeas]; omega
  | (_, x) :: axs => by
    have := exprNodes_le_meas x; have := exprNodesRec_le_meas axs
    simp only [exprNodesRec, attrsMeas]; omega
end

theorem scope_atom_le (s : Scope) (v : Var) : exprAtomMax (s.toExpr v) ≤ scopeAtom s := by
  cases s <;>
    simp only [Scope.toExpr, Var.eqEntityUID, Var.inEntityUID, Var.isEntityType, exprAtomMax,
      primAtom, unaryAtom, scopeAtom] <;> omega

theorem trueifyScope_atom_le (s : ScopeTemplate) : scopeAtom (trueifyScope s) ≤ scopeTAtom s := by
  cases s with
  | any => simp [trueifyScope, scopeAtom, scopeTAtom]
  | eq u | mem u => cases u <;> simp [trueifyScope, scopeAtom, scopeTAtom, slotAtom]
  | is ety => simp [trueifyScope, scopeAtom, scopeTAtom]
  | isMem ety u => cases u <;> simp [trueifyScope, scopeAtom, scopeTAtom, slotAtom]

theorem actionScope_atom_le (a : ActionScope) :
    exprAtomMax a.toExpr ≤ actionScopeAtom a := by
  cases a with
  | actionScope s => exact scope_atom_le s .action
  | actionInAny es =>
    simp only [ActionScope.toExpr, exprAtomMax, actionScopeAtom, List.length_map]
    have : exprsAtomMax (es.map fun e => Expr.lit (.entityUID e)) ≤
        es.foldr (fun u n => max (uidAtom u) n) 0 := by
      induction es with
      | nil => simp [exprsAtomMax]
      | cons u es ih =>
        simp only [List.map_cons, exprsAtomMax, exprAtomMax, primAtom, List.foldr_cons]
        omega
    omega

end SzF

open SzF

/-- For every expression `e`, the number of nodes `exprNodes e` is at most
    `3 * exprMeas e + 1`. -/
theorem exprNodes_le_exprMeas (e : Expr) : exprNodes e ≤ 3 * exprMeas e + 1 :=
  exprNodes_le_meas e

/-- For every id `id` and template `t`, the atom measure of the trueified template
    `trueified id t` is at most `templateAtomMax t`: the trueified scopes have the uids and
    entity types of the scopes of `t`, without the slots, and the conditions are those of
    `t`. -/
theorem trueified_atom_le (id : PolicyID) (t : Template) :
    exprAtomMax (trueified id t).toExpr ≤ templateAtomMax t := by
  obtain ⟨eff, ⟨ps⟩, acs, ⟨rs⟩, cs⟩ := t
  rw [policy_atom]
  have hp := Nat.le_trans (scope_atom_le (trueifyScope ps) .principal) (trueifyScope_atom_le ps)
  have hr := Nat.le_trans (scope_atom_le (trueifyScope rs) .resource) (trueifyScope_atom_le rs)
  have ha := actionScope_atom_le acs
  simp only [trueified, templateAtomMax, PrincipalScope.toExpr, ResourceScope.toExpr]
  omega

/-- **Atoms of the full program of a template block, by the template.** For all environments
    `envs`, modes, ids `id`, templates `t` and typings `m` such that `mergedIn (trueified id t)
    envs` returns `m`, the atom measure `codeAtomMax` of the code
    `FullPath.codeOf envs mode [Normalize.normMerged (trueified id t) m]` is at most the largest
    of `templateAtomMax t`, `envsAtomMax envs` and the uid count of the code. -/
theorem fullTemplateCode_atoms_le_t {envs : List TypeEnv} (mode : Mode) {id : PolicyID}
    {t : Template} {m : Merged.MTypedExpr} (h : mergedIn (trueified id t) envs = .ok m) :
    codeAtomMax (codeOf envs mode [Normalize.normMerged (trueified id t) m]) ≤
      max (max (templateAtomMax t) (envsAtomMax envs))
        (uidCount (codeOf envs mode [Normalize.normMerged (trueified id t) m])) := by
  have h1 := fullTemplateCode_atoms_le mode h
  have h2 := trueified_atom_le id t
  omega

end CedarcProofs
