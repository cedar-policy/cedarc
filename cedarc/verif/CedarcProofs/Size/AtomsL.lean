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
import CedarcProofs.Size.Wire.Lin
import CedarcProofs.Size.Full.Atoms
import CedarcProofs.Size.Full.Template
import CedarcProofs.Size.Decision.Atoms
import CedarcProofs.Size.Decision.Inst

/-!
# The atom measure `codeAtomL` of the codes that the compiler builds

The atom bounds of the full path (`fullCode_atoms_le`, `fullTemplateCode_atoms_le_t`) and of
the decision path (`SzD.decisionCode_atoms_le_ps`, `SzD.blockCode_atoms_le_p`,
`SzD.forbidsCode_uids_atoms_le`) bound `codeAtomMax c` by the larger of an atom bound `A` of the
input and `uidCount c`. We prove the same bounds for `codeAtomL c` (`Size/Wire/Lin.lean`), which
does not count the uids of the `uidIn` nodes, without the `uidCount c` term: `codeAtomL c ≤ A`.
The proofs are those of the bounds on `codeAtomMax`, with `codeAtomL_le_of_okF` and
`codeAtomL_le_of_okD` in place of `codeAtomMax_le_of_ok` and `codeAtomMax_le_of_codeOK`.
-/

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler

namespace CedarcProofs
namespace SzL

/-! ### The full path -/

section F
open SzF Cedarc.FullPath

variable {Pe : Merged.MTypedExpr → Prop} {Pu : List EntityUID → Prop} {Pt : EntityType → Prop}

/-- For every bound `A` and code `c` that satisfies `SzF.CodeOK Pe Pu Pt` where `Pe`, `Pu` and
    `Pt` imply that the expressions, uids and entity types have atoms at most `A`,
    `codeAtomL c ≤ A`. -/
theorem codeAtomL_le_of_okF {A : Nat} (he : ∀ m, Pe m → mAtomMax m ≤ A)
    (hu : ∀ us, Pu us → ∀ u ∈ us, uidAtom u ≤ A) (ht : ∀ ety, Pt ety → tyAtom ety ≤ A) :
    ∀ {c : Code}, CodeOK Pe Pu Pt c → codeAtomL c ≤ A := by
  intro c
  induction c with
  | expr m => intro h; exact he m h
  | actionEq u => intro h; exact hu [u] h u (by simp)
  | uidIn v us t e iht ihe =>
    intro h
    have h1 := foldr_max_le_of (f := uidAtom) (hu us h.1)
    have := iht h.2.1; have := ihe h.2.2
    simp only [codeAtomL]
    omega
  | typeIs _ ety t e iht ihe =>
    intro h
    have := ht ety h.1; have := iht h.2.1; have := ihe h.2.2
    simp only [codeAtomL]
    omega
  | seq t e iht ihe | cond t e iht ihe | handle t e iht ihe =>
    intro h; have := iht h.1; have := ihe h.2
    simp only [codeAtomL]
    omega
  | guard m t iht =>
    intro h; have := he m h.1; have := iht h.2
    simp only [codeAtomL]
    omega
  | _ => intro _; simp only [codeAtomL]; omega

/-- For all environments `envs`, modes, policies with typings `pms` such that each typing is
    the merged typing of its policy over `envs`, and every `A` at least `envsAtomMax envs` and
    `exprAtomMax q.toExpr` of every policy `q` of `pms`, `codeAtomL (FullPath.codeOf envs mode
    pms)` is at most `A`. -/
theorem codeOf_atomsL_le {envs : List TypeEnv} (mode : Mode)
    {pms : List (Policy × Merged.MTypedExpr)} {A : Nat}
    (hT : ∀ pm ∈ pms, mergedIn pm.1 envs = .ok pm.2)
    (hA : ∀ pm ∈ pms, exprAtomMax pm.1.toExpr ≤ A) (hE : envsAtomMax envs ≤ A) :
    codeAtomL (codeOf envs mode pms) ≤ A := by
  have hok := codeOf_ok (envs := envs) (Pe := fun m => mAtomMax m ≤ A)
    (Pu := fun us => ∀ u ∈ us, uidAtom u ≤ A)
    (Pt := fun t => tyAtom t ≤ A)
    (fun a b anns h => by
      simp only [mAtomMax, Merged.MTypedExpr.untyped, exprAtomMax] at h ⊢
      omega)
    (fun us m h => by simp only [mAtomMax_classTyping]; exact h)
    (fun env henv v => by
      have := tyAtom_varType_le v env
      have := envAtom_le henv
      omega)
    (fun us _ hmem u hu => by have := envActions_atom_le (hmem u hu); omega) mode
    (fun pm hpm => by
      refine ⟨?_, fun v u hu w hw => ?_⟩
      · simp only [mAtomMax, mergedIn_untyped (hT pm hpm)]
        exact hA pm hpm
      · simp only [List.mem_singleton] at hw
        subst hw
        have := pinOf_atom_le hu
        have := hA pm hpm
        omega)
  exact codeAtomL_le_of_okF (fun _ h => h) (fun _ h => h) (fun _ h => h) hok

/-- **Atoms of the full program without the tables.** For all environments `envs`, modes,
    policies `ps` and typings `ms` such that `mergedIn p envs` returns the typing at the
    position of `p`, `codeAtomL (Steps.fullCode envs mode ps ms)` is at most the larger of
    `polAtomMax ps` and `envsAtomMax envs`. -/
theorem fullCode_atomsL_le {envs : List TypeEnv} (mode : Mode) {ps : Policies}
    {ms : List Merged.MTypedExpr} (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    codeAtomL (Steps.fullCode envs mode ps ms) ≤ max (polAtomMax ps) (envsAtomMax envs) := by
  have hq : polAtomMax ((Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.fst) ≤
      polAtomMax ps := by
    unfold polAtomMax Steps.policiesAll
    refine foldr_max_le_of fun q hq => ?_
    simp only [List.map_map, List.mem_map, Function.comp_def] at hq
    obtain ⟨a, ha, rfl⟩ := hq
    exact Nat.le_trans (fullPolicy_atom_le envs a)
      (le_foldr_max_of_mem (fun p : Policy => exprAtomMax p.toExpr) (List.of_mem_zip ha).1)
  obtain ⟨-, h2, h3⟩ := fullPolicies_inv hT
  unfold Steps.fullCode Steps.fullCode3
  rw [h3]
  generalize (Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.fst = qs at h2 hq ⊢
  generalize (Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.snd = ms' at h2 ⊢
  refine codeOf_atomsL_le mode ?_ ?_ (Nat.le_max_right _ _)
  · intro pm hpm
    clear hq
    induction h2 with
    | nil => simp at hpm
    | cons hq _ ih =>
      simp only [List.zip_cons_cons, List.mem_cons] at hpm
      rcases hpm with rfl | hpm
      · exact hq
      · exact ih hpm
  · intro pm hpm
    have := le_foldr_max_of_mem (fun p : Policy => exprAtomMax p.toExpr) (List.of_mem_zip hpm).1
    simp only [polAtomMax] at hq this ⊢
    omega

/-- For all environments `envs`, modes, ids `id`, templates `t` and typings `m` such that
    `mergedIn (trueified id t) envs` returns `m`, `codeAtomL` of the code
    `FullPath.codeOf envs mode [Normalize.normMerged (trueified id t) m]` is at most the larger
    of `templateAtomMax t` and `envsAtomMax envs`. -/
theorem fullTemplateCode_atomsL_le_t {envs : List TypeEnv} (mode : Mode) {id : PolicyID}
    {t : Template} {m : Merged.MTypedExpr} (h : mergedIn (trueified id t) envs = .ok m) :
    codeAtomL (codeOf envs mode [Normalize.normMerged (trueified id t) m]) ≤
      max (templateAtomMax t) (envsAtomMax envs) := by
  obtain ⟨-, hq⟩ := Proof.normMerged_inv h
  have h2 := trueified_atom_le id t
  refine codeOf_atomsL_le mode (fun pm hpm => ?_) (fun pm hpm => ?_) (Nat.le_max_right _ _)
  · simp only [List.mem_singleton] at hpm
    subst hpm
    exact hq
  · simp only [List.mem_singleton] at hpm
    subst hpm
    have := normMerged_atom_le (trueified id t) m
    omega

end F

/-! ### The decision path -/

section D
open SzD Cedarc.Merged Cedarc.DecisionPath

/-- For every bound `A` and code `c` whose expressions have `mAtomMax` at most `A`, whose uids
    have `uidAtom` at most `A` and whose entity types have `tyAtom` at most `A` (`SzD.CodeOK`),
    `codeAtomL c ≤ A`. -/
theorem codeAtomL_le_of_okD {A : Nat} : ∀ {c : Code},
    SzD.CodeOK (fun m => mAtomMax m ≤ A) (fun _ us => ∀ u ∈ us, uidAtom u ≤ A)
      (fun ety => tyAtom ety ≤ A) c → codeAtomL c ≤ A
  | .expr _, h => by simp only [codeAtomL, SzD.CodeOK] at *; omega
  | .actionEq u, h => by
    have := h u (List.mem_singleton_self u)
    simp only [codeAtomL]; omega
  | .uidIn v us t e, h => by
    have h1 := codeAtomL_le_of_okD h.2.1
    have h2 := codeAtomL_le_of_okD h.2.2
    have h3 : us.foldr (fun u n => max (uidAtom u) n) 0 ≤ A :=
      (foldr_max_le uidAtom A us).2 h.1
    simp only [codeAtomL]
    omega
  | .typeIs _ _ t e, h => by
    have h1 := codeAtomL_le_of_okD h.2.1
    have h2 := codeAtomL_le_of_okD h.2.2
    have := h.1
    simp only [codeAtomL] at *
    omega
  | .cond t e, h | .seq t e, h | .handle t e, h => by
    have h1 := codeAtomL_le_of_okD h.1
    have h2 := codeAtomL_le_of_okD h.2
    simp only [codeAtomL] at *
    omega
  | .guard _ t, h => by
    have h1 := codeAtomL_le_of_okD h.2
    have := h.1
    simp only [codeAtomL] at *
    omega
  | .lit _, _ | .pick _, _ | .setRes _, _ | .setErr _, _ | .halt, _ | .skip, _ => by
    simp [codeAtomL]

/-- For all environments `envs`, items `all` and bound `A` such that `A` is at least the atom
    measure of `envs` and of the typing and the policy of every item of `all`,
    `codeAtomL (DecisionPath.codeOfItems envs all)` is at most `A`. -/
theorem codeOfItems_atomsL_le {envs : List TypeEnv} {all : List Item} {A : Nat}
    (hE : envsAtomMax envs ≤ A)
    (hall : ∀ x ∈ all, mAtomMax x.2.2 ≤ A ∧ exprAtomMax x.2.1.toExpr ≤ A) :
    codeAtomL (codeOfItems envs all) ≤ A := by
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
  exact codeAtomL_le_of_okD hc.2

/-- **Atoms of the decision program without the tables.** For all environments `envs`,
    policies `ps` and typings `ms` such that `mergedIn p envs` returns the typing at the
    position of each policy `p`, `codeAtomL (Steps.decisionCode envs ps ms)` is at most the
    larger of `envsAtomMax envs` and `polAtomMax ps`. -/
theorem decisionCode_atomsL_le {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    codeAtomL (Steps.decisionCode envs ps ms) ≤ max (envsAtomMax envs) (polAtomMax ps) := by
  have h2 := decPolicies_atoms_le envs ps ms
  rw [decisionCode_eq]
  refine codeOfItems_atomsL_le (Nat.le_max_left _ _) fun x hx => ?_
  obtain ⟨a1, -, a3⟩ := (decItems_facts hT).2.2 x hx
  have : exprAtomMax x.2.1.toExpr ≤ polAtomMax (decPolicies envs ps ms) :=
    le_foldr_max_of_mem (fun p : Policy => exprAtomMax p.toExpr) a1
  refine ⟨?_, by omega⟩
  simp only [mAtomMax, a3]
  omega

/-- For every policy `p`, environments `envs` and typing `m` such that `mergedIn p envs`
    returns `m`, `codeAtomL (DecisionPath.codeOf envs [Normalize.normMerged p m])` is at most
    the larger of `envsAtomMax envs` and `exprAtomMax p.toExpr`. -/
theorem blockCode_atomsL_le_p {p : Policy} {envs : List TypeEnv} {m : MTypedExpr}
    (hm : mergedIn p envs = .ok m) :
    codeAtomL (DecisionPath.codeOf envs [Normalize.normMerged p m]) ≤
      max (envsAtomMax envs) (exprAtomMax p.toExpr) := by
  obtain ⟨-, hf⟩ := blockItems_facts hm
  have h2 := normMerged_atoms_le p m
  refine codeOfItems_atomsL_le (Nat.le_max_left _ _) fun x hx => ?_
  obtain ⟨a1, -, a3⟩ := hf x hx
  simp only [mAtomMax, a3, a1]
  omega

/-- For all environments `envs`, policies `ps` and typings `ms` such that `mergedIn p envs`
    returns the typing at the position of each policy `p`,
    `codeAtomL (DecisionPath.codeOf envs (forbidsAsPermits ps ms))` is at most the larger of
    `envsAtomMax envs` and `polAtomMax ps`. -/
theorem forbidsCode_atomsL_le {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    codeAtomL (DecisionPath.codeOf envs (forbidsAsPermits ps ms)) ≤
      max (envsAtomMax envs) (polAtomMax ps) := by
  obtain ⟨-, -, hf⟩ := forbidsItems_facts hT
  refine codeOfItems_atomsL_le (Nat.le_max_left _ _) fun x hx => ?_
  have := hf x hx
  omega

end D

end SzL
end CedarcProofs
