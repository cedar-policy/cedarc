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
import CedarcProofs.Size.Decision.TreeMeas

/-!
# Size lemmas at the three decision codes of the compiler

We state the bounds of `Size/Decision/Uids.lean`, `Size/Decision/Meas.lean` and
`Size/Decision/TreeMeas.lean` at the items of the three decision codes that the compiler builds:

* the decision program of a policy set, `Steps.decisionCode envs ps ms`, whose items are
  `decItems envs ps ms` (the items after the level 0 and level 1 steps, as in
  `Dec.decisionMeasS`), and whose policies are `decPolicies envs ps ms`;
* the decision block of a template, `DecisionPath.codeOf envs [Normalize.normMerged p m]`;
* the forbids program, `DecisionPath.codeOf envs (forbidsAsPermits ps ms)`.

The atom bounds of the first two codes are first stated on the policies after the steps
(`decPolicies envs ps ms`, `(Normalize.normMerged p m).1`). The steps (`dedupPolicy`,
`normMerged`) rewrite the expression, but they do not increase its atom measure
(`decisionPolicy_atoms_le`, `normMerged_atoms_le` and `decPolicies_atoms_le` in
`Size/Decision/Atoms.lean`), and so the atom bounds also hold on the input policies
(`decisionCode_atoms_le_ps`, `blockCode_atoms_le_p`). The forbids program has the policies `ps`
with the effect `permit`, whose expressions are those of `ps`.
-/

open Cedar.Spec Cedar.Validation
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler Cedarc.Merged Cedarc.DecisionPath

namespace CedarcProofs.SzD
open CedarcProofs

/-- Returns the items of the decision program of the policies `ps` with the typings `ms` over
    `envs`, after the level 0 and level 1 steps (`Steps.decisionCode`). -/
def decItems (envs : List TypeEnv) (ps : Policies) (ms : List MTypedExpr) : List Item :=
  Steps.decisionItems envs (index 0 (Steps.policiesAll Steps.decisionPolicy envs ps ms))

/-- Returns the policies of the decision program of the policies `ps` with the typings `ms`
    over `envs`, after the level 0 steps. -/
def decPolicies (envs : List TypeEnv) (ps : Policies) (ms : List MTypedExpr) : Policies :=
  (Steps.policiesAll Steps.decisionPolicy envs ps ms).map Prod.fst

theorem decisionCode_eq (envs : List TypeEnv) (ps : Policies) (ms : List MTypedExpr) :
    Steps.decisionCode envs ps ms = codeOfItems envs (decItems envs ps ms) := rfl

theorem mergedIn_untyped {p : Policy} {envs : List TypeEnv} {m : MTypedExpr}
    (h : mergedIn p envs = .ok m) : m.untyped = p.toExpr := by
  rw [Cedarc.Proof.mergedIn_eq] at h
  obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
  simp only [Except.ok.injEq] at h
  subst h
  exact untyped_merge _ _

/-- For all environments `envs`, policies `qs` and typings `ms` such that `mergedIn p envs`
    returns the typing at the position of each policy `p`, every item `it` of
    `index 0 (qs.zip ms)` has a policy `it.2.1` in `qs`, a typing `it.2.2` with at most
    `exprNodes it.2.1.toExpr` nodes, and `it.2.2.untyped = it.2.1.toExpr`. -/
theorem index_zip_facts {envs : List TypeEnv} {qs : Policies} {ms : List MTypedExpr}
    (hF : List.Forall₂ (fun p m => mergedIn p envs = .ok m) qs ms) :
    ∀ it ∈ index 0 (qs.zip ms), it.2.1 ∈ qs ∧ mnodes it.2.2 ≤ exprNodes it.2.1.toExpr ∧
      it.2.2.untyped = it.2.1.toExpr := by
  intro it hit
  have hmem := index_mem hit
  exact ⟨(List.of_mem_zip hmem).1, zip_typed hF _ hmem, mergedIn_untyped (zip_forall₂_mem hF hmem)⟩

/-- For all environments `envs`, policies `ps` and typings `ms` such that `mergedIn p envs`
    returns the typing at the position of each policy `p`: the blocks of the items
    `decItems envs ps ms` total at most `dsize ps`; there are at most `ps.length` items; and
    every item has a policy of `decPolicies envs ps ms`, a typing with at most `nodesMax ps`
    nodes, and the expression of its policy. -/
theorem decItems_facts {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    ((decItems envs ps ms).map fun it => 5 * mnodes it.2.2 + 12).sum ≤ dsize ps ∧
      (decItems envs ps ms).length ≤ ps.length ∧
      ∀ it ∈ decItems envs ps ms, it.2.1 ∈ decPolicies envs ps ms ∧
        mnodes it.2.2 ≤ nodesMax ps ∧ it.2.2.untyped = it.2.1.toExpr := by
  obtain ⟨h1, h2, h3⟩ := OptPasses.policiesAll_inv OptPasses.decisionPolicySteps
    (fun envs a => (congrFun (congrFun OptPasses.decisionPolicySteps_run envs) a).symm) hT
  unfold decItems decPolicies
  rw [h3]
  have hl := h1.length_eq
  generalize (Steps.policiesAll Steps.decisionPolicy envs ps ms).map Prod.fst = qs at h1 h2 hl ⊢
  generalize (Steps.policiesAll Steps.decisionPolicy envs ps ms).map Prod.snd = ms' at h1 h2 ⊢
  have hsub : (Steps.decisionItems envs (index 0 (qs.zip ms'))).Sublist (index 0 (qs.zip ms')) :=
    OptPasses.dropDom_sublist _ _
  refine ⟨?_, ?_, fun it hit => ?_⟩
  · have hsum := sublist_sum_le (fun it : Item => 5 * mnodes it.2.2 + 12) hsub
    exact Nat.le_trans (Nat.le_trans hsum (Nat.le_of_eq (zip_dsize h2))) (dsize_le_sim h1)
  · have := hsub.length_le
    rw [index_length, List.length_zip] at this
    omega
  · obtain ⟨a1, a2, a3⟩ := index_zip_facts h2 it (hsub.subset hit)
    rw [List.map_fst_zip (Nat.le_of_eq h2.length_eq)]
    exact ⟨a1, Nat.le_trans a2 (nodesMax_sim h1 _ a1), a3⟩

/-! ### The decision program of a policy set -/

/-- For all environments `envs`, policies `ps` and typings `ms` such that `mergedIn p envs`
    returns the typing at the position of each policy `p`, `uidCount (Steps.decisionCode envs
    ps ms)` is at most `max 1 envs.length * (envs.length * (dsize ps + 11) + 1)`. -/
theorem decisionCode_uidCount_le {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    uidCount (Steps.decisionCode envs ps ms) ≤
      max 1 envs.length * (envs.length * (dsize ps + 11) + 1) := by
  rw [decisionCode_eq]
  exact (codeOfItems_uidCount_le (decItems_facts hT).1).2

/-- For all environments `envs`, policies `ps` and typings `ms` such that `mergedIn p envs`
    returns the typing at the position of each policy `p`,
    `mergeMeas (DecisionPath.lowerItems envs (decItems envs ps ms))`, the component of
    `Dec.decisionMeasS` at the merge of the classes, is at most
    `(max 1 envs.length + 1) * (envs.length * (dsize ps + 11) + 1)`. -/
theorem decisionCode_mergeMeas_le {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    Dec.mergeMeas (lowerItems envs (decItems envs ps ms)) ≤
      (max 1 envs.length + 1) * (envs.length * (dsize ps + 11) + 1) :=
  mergeMeas_le (decItems_facts hT).1

/-! ### Atoms -/

theorem pinOf_atom {v : Var} {p : Policy} {u : EntityUID} (h : pinOf v p = some u) :
    uidAtom u ≤ exprAtomMax p.toExpr := by
  unfold pinOf at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    rename_i hs <;>
    simp [Policy.toExpr, PrincipalScope.toExpr, ResourceScope.toExpr, hs, Scope.toExpr,
      Var.eqEntityUID, exprAtomMax, primAtom]

theorem envActions_atom {envs : List TypeEnv} {u : EntityUID} (h : u ∈ envActions envs) :
    uidAtom u ≤ envsAtomMax envs := by
  unfold envActions at h
  rw [List.mem_eraseDups] at h
  obtain ⟨env, he, rfl⟩ := List.mem_map.1 h
  have := le_foldr_max_of_mem envAtom he
  unfold envsAtomMax envAtom at *
  omega

theorem varType_atom {v : Var} (hv : v ∈ splitVars) {envs : List TypeEnv} {env : TypeEnv}
    (he : env ∈ envs) : tyAtom (varType v env) ≤ envsAtomMax envs := by
  have := le_foldr_max_of_mem envAtom he
  unfold envsAtomMax envAtom at *
  simp only [splitVars, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> simp only [varType] <;> omega

theorem andClosed_atoms (A : Nat) : AndClosed fun m => mAtomMax m ≤ A := by
  intro a b x h
  simp only [mAtomMax, MTypedExpr.untyped, exprAtomMax] at h ⊢
  omega

/-- For every item `it`, the atom measure of the block `DecisionPath.block it` is at most the
    atom measure of the typing of `it`. -/
theorem block_atoms_le (it : Item) : codeAtomMax (DecisionPath.block it) ≤ mAtomMax it.2.2 := by
  have h := codeOK_block (P := fun m => mAtomMax m ≤ mAtomMax it.2.2)
    (U := fun _ us => ∀ u ∈ us, uidAtom u ≤ mAtomMax it.2.2)
    (T := fun ety => tyAtom ety ≤ mAtomMax it.2.2) (andClosed_atoms _) (it := it) le_rfl
  have := codeAtomMax_le_of_codeOK h
  rw [block_uidCount] at this
  omega

/-- For all environments `envs`, items `all` and bound `A` such that `A` is at least the atom
    measure of `envs` and of the typing and the policy of every item of `all`, the atom
    measures of `DecisionPath.lowerItems envs all` and of `DecisionPath.codeOfItems envs all`
    are at most the larger of `A` and their `uidCount`. -/
theorem codeOfItems_atoms_le {envs : List TypeEnv} {all : List Item} {A : Nat}
    (hE : envsAtomMax envs ≤ A)
    (hall : ∀ x ∈ all, mAtomMax x.2.2 ≤ A ∧ exprAtomMax x.2.1.toExpr ≤ A) :
    codeAtomMax (lowerItems envs all) ≤ max A (uidCount (lowerItems envs all)) ∧
      codeAtomMax (codeOfItems envs all) ≤ max A (uidCount (codeOfItems envs all)) := by
  have hc := codeOK_codeOfItems
    (Q := fun x : Item => mAtomMax x.2.2 ≤ A ∧ exprAtomMax x.2.1.toExpr ≤ A)
    (P := fun m => mAtomMax m ≤ A) (U := fun _ us => ∀ u ∈ us, uidAtom u ≤ A)
    (T := fun ety => tyAtom ety ≤ A) (envs := envs) hall
    (fun keep x x' hx e => by
      rw [restrictItem_some e]
      simp only [mAtomMax, Proof.Merged.untyped_restrict]
      exact hx)
    (fun v x u hx hp u' hu' => by
      rw [List.mem_singleton.1 hu']
      exact Nat.le_trans (pinOf_atom hp) hx.2)
    (fun g hg u hu => Nat.le_trans (envActions_atom (classList_actions hg u hu)) hE)
    (fun bs us hb hus u hu => by
      obtain ⟨b, hb', hub⟩ := hus u hu
      exact hb b hb' u hub)
    (fun v hv env he => Nat.le_trans (varType_atom hv he) hE)
    (fun x hx => codeOK_block (andClosed_atoms A) hx.1)
  exact ⟨codeAtomMax_le_of_codeOK hc.1, codeAtomMax_le_of_codeOK hc.2⟩

/-- For all environments `envs`, policies `ps` and typings `ms` such that `mergedIn p envs`
    returns the typing at the position of each policy `p`, the atom measure of
    `Steps.decisionCode envs ps ms` is at most the largest of `envsAtomMax envs`,
    `polAtomMax (decPolicies envs ps ms)` and `uidCount (Steps.decisionCode envs ps ms)`. -/
theorem decisionCode_atoms_le {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    codeAtomMax (Steps.decisionCode envs ps ms) ≤
      max (max (envsAtomMax envs) (polAtomMax (decPolicies envs ps ms)))
        (uidCount (Steps.decisionCode envs ps ms)) := by
  rw [decisionCode_eq]
  refine (codeOfItems_atoms_le (Nat.le_max_left _ _) fun x hx => ?_).2
  obtain ⟨a1, -, a3⟩ := (decItems_facts hT).2.2 x hx
  have : exprAtomMax x.2.1.toExpr ≤ polAtomMax (decPolicies envs ps ms) :=
    le_foldr_max_of_mem (fun p : Policy => exprAtomMax p.toExpr) a1
  refine ⟨?_, by omega⟩
  simp only [mAtomMax, a3]
  omega

/-! ### The decision block of a template -/

theorem blockItems_facts {p : Policy} {envs : List TypeEnv} {m : MTypedExpr}
    (hm : mergedIn p envs = .ok m) :
    ((index 0 [Normalize.normMerged p m]).map fun it => 5 * mnodes it.2.2 + 12).sum ≤
        dsize [p] ∧
      ∀ it ∈ index 0 [Normalize.normMerged p m], it.2.1 = (Normalize.normMerged p m).1 ∧
        mnodes it.2.2 ≤ exprNodes p.toExpr ∧ it.2.2.untyped = it.2.1.toExpr := by
  obtain ⟨hN, hq⟩ := Proof.normMerged_inv hm
  have e : [Normalize.normMerged p m] =
      [(Normalize.normMerged p m).1].zip [(Normalize.normMerged p m).2] := rfl
  rw [e]
  refine ⟨?_, fun it hit => ?_⟩
  · rw [zip_dsize (.cons hq .nil)]
    simp only [dsize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hN.nodes]
    exact le_rfl
  · obtain ⟨a1, a2, a3⟩ := index_zip_facts (.cons hq .nil) it hit
    have a1' := List.mem_singleton.1 a1
    refine ⟨a1', ?_, a3⟩
    rw [a1', hN.nodes] at a2
    exact a2

/-- For every policy `p`, environments `envs` and typing `m` such that `mergedIn p envs`
    returns `m`, with `pm := Normalize.normMerged p m`: `uidCount (DecisionPath.codeOf envs
    [pm])` is at most `max 1 envs.length * (envs.length * (5 * exprNodes p.toExpr + 23) + 1)`,
    `mergeMeas (DecisionPath.lowerItems envs (index 0 [pm]))` is at most
    `(max 1 envs.length + 1) * (envs.length * (5 * exprNodes p.toExpr + 23) + 1)`, and the atom
    measure of `DecisionPath.codeOf envs [pm]` is at most the largest of `envsAtomMax envs`,
    `exprAtomMax pm.1.toExpr` and its `uidCount`. -/
theorem blockCode_uids_atoms_le {p : Policy} {envs : List TypeEnv} {m : MTypedExpr}
    (hm : mergedIn p envs = .ok m) :
    uidCount (DecisionPath.codeOf envs [Normalize.normMerged p m]) ≤
        max 1 envs.length * (envs.length * (5 * exprNodes p.toExpr + 23) + 1) ∧
      Dec.mergeMeas (lowerItems envs (index 0 [Normalize.normMerged p m])) ≤
        (max 1 envs.length + 1) * (envs.length * (5 * exprNodes p.toExpr + 23) + 1) ∧
      codeAtomMax (DecisionPath.codeOf envs [Normalize.normMerged p m]) ≤
        max (max (envsAtomMax envs) (exprAtomMax (Normalize.normMerged p m).1.toExpr))
          (uidCount (DecisionPath.codeOf envs [Normalize.normMerged p m])) := by
  obtain ⟨hs, hf⟩ := blockItems_facts hm
  have hd : dsize [p] + 11 = 5 * exprNodes p.toExpr + 23 := by
    simp only [dsize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  refine ⟨?_, ?_, ?_⟩
  · have := (codeOfItems_uidCount_le (envs := envs) hs).2
    rw [hd] at this
    exact this
  · have := mergeMeas_le (envs := envs) hs
    rw [hd] at this
    exact this
  · refine (codeOfItems_atoms_le (Nat.le_max_left _ _) fun x hx => ?_).2
    obtain ⟨a1, -, a3⟩ := hf x hx
    simp only [mAtomMax, a3, a1]
    omega

/-! ### The forbids program -/

theorem forbidsItems_facts {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    ((index 0 (forbidsAsPermits ps ms)).map fun it => 5 * mnodes it.2.2 + 12).sum ≤ dsize ps ∧
      (index 0 (forbidsAsPermits ps ms)).length ≤ ps.length ∧
      ∀ it ∈ index 0 (forbidsAsPermits ps ms), mnodes it.2.2 ≤ nodesMax ps ∧
        mAtomMax it.2.2 ≤ polAtomMax ps ∧ exprAtomMax it.2.1.toExpr ≤ polAtomMax ps := by
  refine ⟨?_, ?_, fun it hit => ?_⟩
  · rw [index_sum (fun pm => 5 * mnodes pm.2 + 12) 0, ← zip_nodes hT]
    unfold forbidsAsPermits
    rw [List.map_map]
    exact sublist_sum_le (fun pm : Policy × MTypedExpr => 5 * mnodes pm.2 + 12)
      List.filter_sublist
  · rw [index_length]
    unfold forbidsAsPermits
    rw [List.length_map]
    have := List.length_filter_le (fun x : Policy × MTypedExpr => x.1.effect == .forbid) (ps.zip ms)
    rw [List.length_zip] at this
    omega
  · have hmem := index_mem hit
    unfold forbidsAsPermits at hmem
    obtain ⟨⟨p, m⟩, hpm, e⟩ := List.mem_map.1 hmem
    have hpm' := (List.mem_filter.1 hpm).1
    have e2 : it.2.2 = m := by rw [← e]
    have e1 : it.2.1.toExpr = p.toExpr := by rw [← e]; rfl
    have hp := (List.of_mem_zip hpm').1
    have h3 : exprAtomMax p.toExpr ≤ polAtomMax ps :=
      le_foldr_max_of_mem (fun p : Policy => exprAtomMax p.toExpr) hp
    have hu : m.untyped = p.toExpr := mergedIn_untyped (zip_forall₂_mem hT hpm')
    refine ⟨?_, ?_, ?_⟩
    · rw [e2]; exact Nat.le_trans (zip_typed hT (p, m) hpm') (le_nodesMax hp)
    · rw [e2]; simp only [mAtomMax, hu]; exact h3
    · rw [e1]; exact h3

/-- For all environments `envs`, policies `ps` and typings `ms` such that `mergedIn p envs`
    returns the typing at the position of each policy `p`, with `fs := forbidsAsPermits ps ms`:
    `uidCount (DecisionPath.codeOf envs fs)` is at most
    `max 1 envs.length * (envs.length * (dsize ps + 11) + 1)`,
    `mergeMeas (DecisionPath.lowerItems envs (index 0 fs))` is at most
    `(max 1 envs.length + 1) * (envs.length * (dsize ps + 11) + 1)`, and the atom measure of
    `DecisionPath.codeOf envs fs` is at most the largest of `envsAtomMax envs`, `polAtomMax ps`
    and its `uidCount`. -/
theorem forbidsCode_uids_atoms_le {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    uidCount (DecisionPath.codeOf envs (forbidsAsPermits ps ms)) ≤
        max 1 envs.length * (envs.length * (dsize ps + 11) + 1) ∧
      Dec.mergeMeas (lowerItems envs (index 0 (forbidsAsPermits ps ms))) ≤
        (max 1 envs.length + 1) * (envs.length * (dsize ps + 11) + 1) ∧
      codeAtomMax (DecisionPath.codeOf envs (forbidsAsPermits ps ms)) ≤
        max (max (envsAtomMax envs) (polAtomMax ps))
          (uidCount (DecisionPath.codeOf envs (forbidsAsPermits ps ms))) := by
  obtain ⟨hs, -, hf⟩ := forbidsItems_facts hT
  refine ⟨(codeOfItems_uidCount_le hs).2, mergeMeas_le hs, ?_⟩
  refine (codeOfItems_atoms_le (Nat.le_max_left _ _) fun x hx => ?_).2
  have := hf x hx
  omega

/-! ### `decisionTreeMeas` at the three item lists -/

/-- For every measure `M`, environments `envs`, policies `ps` and typings `ms` such that
    `mergedIn p envs` returns the typing at the position of each policy `p`, and every bound
    `A` on `M.asm #[] 0 (DecisionPath.block x)` for the items `x` whose typing has at most
    `nodesMax ps` nodes and atom measure at most `polAtomMax (decPolicies envs ps ms)`,
    `Dec.decisionTreeMeas M envs (decItems envs ps ms)`, the component of `Dec.decisionMeasS`
    at the dispatch tree, is at most
    `max (decTreeBound envs.length ps.length (nodesMax ps)) A`. -/
theorem decisionCode_treeMeas_le (M : IRMeas) {envs : List TypeEnv} {ps : Policies}
    {ms : List MTypedExpr} (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms)
    {A : Nat} (hA : ∀ x : Item, mnodes x.2.2 ≤ nodesMax ps →
      mAtomMax x.2.2 ≤ polAtomMax (decPolicies envs ps ms) → M.asm #[] 0 (block x) ≤ A) :
    Dec.decisionTreeMeas M envs (decItems envs ps ms) ≤
      max (decTreeBound envs.length ps.length (nodesMax ps)) A := by
  obtain ⟨-, hl, hf⟩ := decItems_facts hT
  have h := decisionTreeMeas_le M (envs := envs) (all := decItems envs ps ms)
    (Q := fun x => mnodes x.2.2 ≤ nodesMax ps ∧ mAtomMax x.2.2 ≤ polAtomMax (decPolicies envs ps ms))
    (P := nodesMax ps) (A := A)
    (fun x hx => by
      obtain ⟨a1, a2, a3⟩ := hf x hx
      refine ⟨a2, ?_⟩
      simp only [mAtomMax, a3]
      exact le_foldr_max_of_mem (fun p : Policy => exprAtomMax p.toExpr) a1)
    (fun keep x x' hx e => by
      rw [restrictItem_some e]
      simp only [mnodes, mAtomMax, Proof.Merged.untyped_restrict]
      exact hx)
    (fun x hx => hx.1) (fun x hx => hA x hx.1 hx.2)
  have := decTreeBound_mono (E := envs.length) (P := nodesMax ps) le_rfl hl le_rfl
  omega

/-- For every measure `M`, policy `p`, environments `envs` and typing `m` such that
    `mergedIn p envs` returns `m`, and every bound `A` on `M.asm #[] 0 (DecisionPath.block x)`
    for the items `x` whose typing has at most `exprNodes p.toExpr` nodes and atom measure at
    most `exprAtomMax (Normalize.normMerged p m).1.toExpr`, the measure
    `Dec.decisionTreeMeas M envs (index 0 [Normalize.normMerged p m])` is at most
    `max (decTreeBound envs.length 1 (exprNodes p.toExpr)) A`. -/
theorem blockCode_treeMeas_le (M : IRMeas) {p : Policy} {envs : List TypeEnv} {m : MTypedExpr}
    (hm : mergedIn p envs = .ok m) {A : Nat}
    (hA : ∀ x : Item, mnodes x.2.2 ≤ exprNodes p.toExpr →
      mAtomMax x.2.2 ≤ exprAtomMax (Normalize.normMerged p m).1.toExpr →
      M.asm #[] 0 (block x) ≤ A) :
    Dec.decisionTreeMeas M envs (index 0 [Normalize.normMerged p m]) ≤
      max (decTreeBound envs.length 1 (exprNodes p.toExpr)) A := by
  obtain ⟨-, hf⟩ := blockItems_facts hm
  have h := decisionTreeMeas_le M (envs := envs) (all := index 0 [Normalize.normMerged p m])
    (Q := fun x => mnodes x.2.2 ≤ exprNodes p.toExpr ∧
      mAtomMax x.2.2 ≤ exprAtomMax (Normalize.normMerged p m).1.toExpr)
    (P := exprNodes p.toExpr) (A := A)
    (fun x hx => by
      obtain ⟨a1, a2, a3⟩ := hf x hx
      refine ⟨a2, ?_⟩
      simp only [mAtomMax, a3, a1]
      exact le_rfl)
    (fun keep x x' hx e => by
      rw [restrictItem_some e]
      simp only [mnodes, mAtomMax, Proof.Merged.untyped_restrict]
      exact hx)
    (fun x hx => hx.1) (fun x hx => hA x hx.1 hx.2)
  have hl : (index 0 [Normalize.normMerged p m]).length = 1 := by rw [index_length]; rfl
  rw [hl] at h
  exact h

/-- For every measure `M`, environments `envs`, policies `ps` and typings `ms` such that
    `mergedIn p envs` returns the typing at the position of each policy `p`, and every bound
    `A` on `M.asm #[] 0 (DecisionPath.block x)` for the items `x` whose typing has at most
    `nodesMax ps` nodes and atom measure at most `polAtomMax ps`, the measure
    `Dec.decisionTreeMeas M envs (index 0 (forbidsAsPermits ps ms))` is at most
    `max (decTreeBound envs.length ps.length (nodesMax ps)) A`. -/
theorem forbidsCode_treeMeas_le (M : IRMeas) {envs : List TypeEnv} {ps : Policies}
    {ms : List MTypedExpr} (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms)
    {A : Nat} (hA : ∀ x : Item, mnodes x.2.2 ≤ nodesMax ps → mAtomMax x.2.2 ≤ polAtomMax ps →
      M.asm #[] 0 (block x) ≤ A) :
    Dec.decisionTreeMeas M envs (index 0 (forbidsAsPermits ps ms)) ≤
      max (decTreeBound envs.length ps.length (nodesMax ps)) A := by
  obtain ⟨-, hl, hf⟩ := forbidsItems_facts hT
  have h := decisionTreeMeas_le M (envs := envs) (all := index 0 (forbidsAsPermits ps ms))
    (Q := fun x => mnodes x.2.2 ≤ nodesMax ps ∧ mAtomMax x.2.2 ≤ polAtomMax ps)
    (P := nodesMax ps) (A := A)
    (fun x hx => ⟨(hf x hx).1, (hf x hx).2.1⟩)
    (fun keep x x' hx e => by
      rw [restrictItem_some e]
      simp only [mnodes, mAtomMax, Proof.Merged.untyped_restrict]
      exact hx)
    (fun x hx => hx.1) (fun x hx => hA x hx.1 hx.2)
  have := decTreeBound_mono (E := envs.length) (P := nodesMax ps) le_rfl hl le_rfl
  omega

end CedarcProofs.SzD
