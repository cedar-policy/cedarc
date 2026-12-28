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
import CedarcProofs.Size.Full.Nodes

/-!
# Depth, uid count and atoms of the code of the full path

We bound three measures of the code `FullPath.codeOf envs mode pms` of the full path, and of
its two uses: the code `Steps.fullCode envs mode ps ms` of a policy set and the code
`FullPath.codeOf envs mode [Normalize.normMerged p m]` of a template block.

* `exprMax mdepth` (the largest depth of an expression of the code) is at most the largest
  number of nodes `exprNodes p.toExpr` of a policy (`fullCode_mdepth_le`,
  `fullTemplateCode_mdepth_le`).
* `uidCount` (the number of uids of the `uidIn` nodes) is at most `IR.bound` of the code times
  `max 1 envs.length` (`fullCode_uidCount_le`, `fullTemplateCode_uidCount_le`): a `uidIn` node
  tests a class of distinct actions of the environments or one pinned uid, and `IR.bound`
  counts two instructions for each `uidIn` node.
* `codeAtomMax` is at most the largest of `uidCount` of the code, `envsAtomMax envs` and the
  atom measure `exprAtomMax` of the policies that the code is built from
  (`codeOf_atoms_le`, `fullCode_atoms_le_steps`).
-/

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler Cedarc.FullPath

namespace CedarcProofs

namespace SzF

theorem mergedIn_untyped {p : Policy} {envs : List TypeEnv} {m : Merged.MTypedExpr}
    (h : mergedIn p envs = .ok m) : Merged.MTypedExpr.untyped m = p.toExpr := by
  rw [Cedarc.Proof.mergedIn_eq] at h
  obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
  simp only [Except.ok.injEq] at h
  subst h
  exact untyped_merge _ _

theorem mAtomMax_classTyping (envs : List TypeEnv) (us : List EntityUID) (m : Merged.MTypedExpr) :
    mAtomMax (classTyping envs us m) = mAtomMax m := by
  simp only [mAtomMax, classTyping, Proof.Merged.untyped_restrict]

theorem envAtom_le {envs : List TypeEnv} {env : TypeEnv} (h : env ∈ envs) :
    envAtom env ≤ envsAtomMax envs :=
  le_foldr_max_of_mem envAtom h

theorem tyAtom_varType_le (v : Var) (env : TypeEnv) : tyAtom (varType v env) ≤ envAtom env := by
  cases v <;> simp only [varType, envAtom, uidAtom, tyAtom] <;> omega

theorem envActions_atom_le {envs : List TypeEnv} {u : EntityUID} (h : u ∈ envActions envs) :
    uidAtom u ≤ envsAtomMax envs := by
  simp only [envActions, List.mem_eraseDups, List.mem_map] at h
  obtain ⟨env, he, rfl⟩ := h
  have := envAtom_le he
  simp only [envAtom] at this
  omega

theorem envActions_length_le {envs : List TypeEnv} {us : List EntityUID} (hnd : us.Nodup)
    (h : ∀ u ∈ us, u ∈ envActions envs) : us.length ≤ envs.length := by
  have hsub : us ⊆ envs.map (·.reqty.action) := fun u hu => by
    have := h u hu
    simp only [envActions, List.mem_eraseDups] at this
    exact this
  have := (List.subperm_of_subset hnd hsub).length_le
  simpa using this

/-- If a scope of `p` pins the variable `v` to the uid `u` (`pinOf v p = some u`), then
    `uidAtom u` is at most `exprAtomMax p.toExpr`: the uid is a literal of the scope. -/
theorem pinOf_atom_le {v : Var} {p : Policy} {u : EntityUID} (h : pinOf v p = some u) :
    uidAtom u ≤ exprAtomMax p.toExpr := by
  unfold pinOf at h
  split at h
  · rename_i u' hp
    cases h
    simp only [Policy.toExpr, hp, PrincipalScope.toExpr, Scope.toExpr, Var.eqEntityUID,
      exprAtomMax, primAtom]
    omega
  · rename_i u' hp
    cases h
    simp only [Policy.toExpr, hp, ResourceScope.toExpr, Scope.toExpr, Var.eqEntityUID,
      exprAtomMax, primAtom]
    omega
  · cases h

end SzF

open SzF

/-! ### Depth -/

/-- For all environments `envs`, modes, policies with typings `pms` and every `D`, if every
    typing of `pms` has at most `D` nodes (`mnodes`), then every expression of the code
    `FullPath.codeOf envs mode pms` has depth (`mdepth`) at most `D`. -/
theorem codeOf_mdepth_le {envs : List TypeEnv} (mode : Mode)
    {pms : List (Policy × Merged.MTypedExpr)} {D : Nat} (h : ∀ pm ∈ pms, mnodes pm.2 ≤ D) :
    exprMax mdepth (codeOf envs mode pms) ≤ D := by
  have hok := codeOf_ok (envs := envs) (Pe := fun m => mnodes m ≤ D) (Pu := fun _ => True) (Pt := fun _ => True)
    (fun a b anns h => by
      simp only [mnodes, Merged.MTypedExpr.untyped, exprNodes] at h ⊢
      omega)
    (fun us m h => by simp only [mnodes_classTyping]; exact h)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) mode
    (fun pm hpm => ⟨h pm hpm, fun _ _ _ => trivial⟩)
  exact exprMax_le_of_ok (fun m hm => Nat.le_trans (mdepth_le_mnodes m) hm) hok

/-- **Depth of the expressions of the full program.** For all environments `envs`, modes,
    policies `ps` and typings `ms` such that `mergedIn p envs` returns the typing at the
    position of `p`, every expression of the code `Steps.fullCode envs mode ps ms` has depth
    (`mdepth`) at most the largest number of nodes `exprNodes p.toExpr` of a policy `p` of
    `ps`. -/
theorem fullCode_mdepth_le {envs : List TypeEnv} (mode : Mode) {ps : Policies}
    {ms : List Merged.MTypedExpr} (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    exprMax mdepth (Steps.fullCode envs mode ps ms) ≤
      (ps.map fun p => exprNodes p.toExpr).foldr max 0 := by
  obtain ⟨h1, h2, h3⟩ := fullPolicies_inv hT
  unfold Steps.fullCode Steps.fullCode3
  rw [h3]
  generalize (Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.fst = qs at h1 h2 ⊢
  generalize (Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.snd = ms' at h2 ⊢
  apply codeOf_mdepth_le
  intro pm hpm
  have h4 := zip_typed h2 pm hpm
  obtain ⟨p, hp, hpq⟩ := forall₂_mem h1 pm.1 (List.of_mem_zip hpm).1
  have h5 := hpq.2.2.1
  have h6 := le_foldr_max (List.mem_map.2 ⟨p, hp, rfl⟩ :
    exprNodes p.toExpr ∈ ps.map fun p => exprNodes p.toExpr)
  omega

/-- **Depth of the expressions of the full program of a template block.** For all environments
    `envs`, modes, policies `p` and typings `m` such that `mergedIn p envs` returns `m`, every
    expression of the code `FullPath.codeOf envs mode [Normalize.normMerged p m]` has depth
    (`mdepth`) at most `exprNodes p.toExpr`. -/
theorem fullTemplateCode_mdepth_le {envs : List TypeEnv} (mode : Mode) {p : Policy}
    {m : Merged.MTypedExpr} (h : mergedIn p envs = .ok m) :
    exprMax mdepth (codeOf envs mode [Normalize.normMerged p m]) ≤ exprNodes p.toExpr := by
  obtain ⟨hN, hq⟩ := Proof.normMerged_inv h
  have hnodes := Proof.Normed.nodes hN
  apply codeOf_mdepth_le
  intro pm hpm
  simp only [List.mem_singleton] at hpm
  subst hpm
  rw [mergedIn_nodes hq, hnodes]

/-! ### Uid count -/

/-- For all environments `envs`, modes and policies with typings `pms`, the number of uids of
    the `uidIn` nodes of `FullPath.codeOf envs mode pms` (`uidCount`) is at most `IR.bound` of
    the code times `max 1 envs.length`. -/
theorem codeOf_uidCount_le (envs : List TypeEnv) (mode : Mode)
    (pms : List (Policy × Merged.MTypedExpr)) :
    uidCount (codeOf envs mode pms) ≤ IR.bound (codeOf envs mode pms) * max 1 envs.length := by
  have hok := codeOf_ok (envs := envs) (pms := pms) (Pe := fun _ => True) (Pu := fun us => us.length ≤ max 1 envs.length)
    (Pt := fun _ => True) (fun _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
    (fun _ _ _ => trivial)
    (fun us hnd hmem => by have := envActions_length_le hnd hmem; omega) mode
    (fun _ _ => ⟨trivial, fun _ _ _ => by simp⟩)
  exact uidCount_le_of_ok (fun _ h => h) hok

/-- **Uid count of the full program.** For all environments `envs`, modes, policies `ps` and
    typings `ms`, the number of uids of the `uidIn` nodes of `Steps.fullCode envs mode ps ms`
    (`uidCount`) is at most its `IR.bound` times `max 1 envs.length`. -/
theorem fullCode_uidCount_le (envs : List TypeEnv) (mode : Mode) (ps : Policies)
    (ms : List Merged.MTypedExpr) :
    uidCount (Steps.fullCode envs mode ps ms) ≤
      IR.bound (Steps.fullCode envs mode ps ms) * max 1 envs.length :=
  codeOf_uidCount_le envs mode _

/-- **Uid count of the full program of a template block.** For all environments `envs`, modes,
    policies `p` and typings `m`, the number of uids of the `uidIn` nodes of
    `FullPath.codeOf envs mode [Normalize.normMerged p m]` is at most its `IR.bound` times
    `max 1 envs.length`. -/
theorem fullTemplateCode_uidCount_le (envs : List TypeEnv) (mode : Mode) (p : Policy)
    (m : Merged.MTypedExpr) :
    uidCount (codeOf envs mode [Normalize.normMerged p m]) ≤
      IR.bound (codeOf envs mode [Normalize.normMerged p m]) * max 1 envs.length :=
  codeOf_uidCount_le envs mode _

/-! ### Atoms -/

/-- For all environments `envs`, modes, policies with typings `pms` such that each typing is
    the merged typing of its policy over `envs`, and every `A` at least `envsAtomMax envs` and
    `exprAtomMax q.toExpr` of every policy `q` of `pms`, the atom measure `codeAtomMax` of
    `FullPath.codeOf envs mode pms` is at most the larger of `A` and the uid count of the
    code. -/
theorem codeOf_atoms_le {envs : List TypeEnv} (mode : Mode)
    {pms : List (Policy × Merged.MTypedExpr)} {A : Nat}
    (hT : ∀ pm ∈ pms, mergedIn pm.1 envs = .ok pm.2)
    (hA : ∀ pm ∈ pms, exprAtomMax pm.1.toExpr ≤ A) (hE : envsAtomMax envs ≤ A) :
    codeAtomMax (codeOf envs mode pms) ≤ max A (uidCount (codeOf envs mode pms)) := by
  have hok := codeOf_ok (envs := envs) (Pe := fun m => mAtomMax m ≤ A) (Pu := fun us => ∀ u ∈ us, uidAtom u ≤ A)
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
  exact codeAtomMax_le_of_ok (fun _ h => h) (fun _ h => h) (fun _ h => h) hok

/-- **Atoms of the full program, by the policies after level 0.** For all environments `envs`,
    modes, policies `ps` and typings `ms` such that `mergedIn p envs` returns the typing at the
    position of `p`, the atom measure `codeAtomMax` of `Steps.fullCode envs mode ps ms` is at
    most the largest of its uid count, `envsAtomMax envs`, and `exprAtomMax q.toExpr` of the
    policies `q` that the level 0 steps return (`Steps.policiesAll Steps.fullPolicy`). -/
theorem fullCode_atoms_le_steps {envs : List TypeEnv} (mode : Mode) {ps : Policies}
    {ms : List Merged.MTypedExpr} (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    codeAtomMax (Steps.fullCode envs mode ps ms) ≤
      max (max (polAtomMax ((Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.fst))
        (envsAtomMax envs)) (uidCount (Steps.fullCode envs mode ps ms)) := by
  obtain ⟨-, h2, h3⟩ := fullPolicies_inv hT
  unfold Steps.fullCode Steps.fullCode3
  rw [h3]
  generalize (Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.fst = qs at h2 ⊢
  generalize (Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.snd = ms' at h2 ⊢
  have hl := h2.length_eq
  have e : (qs.zip ms').map Prod.fst = qs := List.map_fst_zip (by omega)
  rw [e]
  refine codeOf_atoms_le mode ?_ ?_ (Nat.le_max_right _ _)
  · intro pm hpm
    clear hl e
    induction h2 with
    | nil => simp at hpm
    | cons hq _ ih =>
      simp only [List.zip_cons_cons, List.mem_cons] at hpm
      rcases hpm with rfl | hpm
      · exact hq
      · exact ih hpm
  · intro pm hpm
    have := le_foldr_max_of_mem (fun p : Policy => exprAtomMax p.toExpr) (List.of_mem_zip hpm).1
    simp only [polAtomMax]
    omega

end CedarcProofs
