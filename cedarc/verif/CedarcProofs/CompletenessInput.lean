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
import CedarcProofs.Complete.PolicySet
import CedarcProofs.RustCompilerCompletenessSchemaSize
import CedarcProofs.Size.Templates
import CedarcProofs.Size.Full.Bound
import CedarcProofs.Size.Full.W
import CedarcProofs.Size.Decision.W
import CedarcProofs.Size.Full.Code
import CedarcProofs.Size.Full.Atoms
import CedarcProofs.Size.Full.Template
import CedarcProofs.Size.Decision.Code
import CedarcProofs.Size.Decision.Inst
import CedarcProofs.Size.Decision.Atoms
import CedarcProofs.Size.AsmMeas
import CedarcProofs.Size.ArenaLits
import CedarcProofs.Size.Wire.Dup
import CedarcProofs.Size.Wire.Set
import CedarcProofs.Size.AtomsL
import CedarcProofs.Size.Ops

/-!
# Completeness of the Rust `cedarc` under bounds on the sizes of the input

The measure of the compilation stages `cedarcCompileMeas` and the format measure
`cedarcFormatMeas` (`Complete/PolicySet.lean`) are sizes of values that the Lean compiler
computes. This module defines a measure of the input, `cedarcCompileMeasI`, and proves that it
bounds `cedarcCompileMeasS`, which bounds `cedarcCompileMeas` (`cedarcCompileMeasS_le_I`). It also
defines the parts `ltSecI` and `wireInputI` of the wire measure of the input. The modules
`Size/UidSum.lean`, `Size/Wire/Pay.lean`, `Size/CompileU.lean` and `Size/CompileN.lean` define the
other input measures. `Size/CompileN.lean` bounds the measure of the compilation stages within the
limits of `cedarc --policies`, which the completeness theorems of `RustCompilerCompleteness.lean`
use; the theorems on accepted policy sets with a bound on the input measure `cedarcWireMeasP` in
place of the format measure are in `RustCompilerCompletenessWire.lean`.

The input measures are explicit functions of the following sizes of the Lean input `inp`, the
schema `s` and the metadata `md`: the number `E` of request environments of `s`; the numbers of
static policies, templates and links; for each policy `p` its size `exprMeas p.toExpr` and its
node count `exprNodes p.toExpr`; for each template `t` its size `templateSize t`; the largest
atom of the policies (`polAtomMax`), of a template (`templateAtomMax`), of the input
(`inputAtomMax`) and of the schema (`schemaAtomMax`); the number of slot candidates of `s`;
`schemaSize s`; the sizes of the slot ids and of the link and policy ids; the wire measure of the
metadata `wMeta md`. The number of slot candidates `(slotCandidates s).length` is computed by the
spec function `slotCandidates` on the schema; it is at most `schemaSize s`
(`slotCandidates_length_le`). The word of an attribute hint of a `getAttr` instruction is not a
component of the measures: the Lean writer stores it as a `u32`, and it is at most `2^32 - 1`
for every hint (`AttrHint.word`). The slots and stack depths of the programs are bounded by the
number of static policies (`SzO.fullCode_ops_le`, `SzO.decisionCode_ops_le`, `Size/Ops.lean`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc Cedarc.IR Cedarc.Pass
open Cedarc.Compiler (except_bind_ok_iff exprNodes mnodes)

namespace CedarcProofs

/-! ### Bounds of the code measures -/

namespace SzI

/-- Returns the bound on `progMeas` of a code from an instruction bound `b`, a depth bound `d`,
    an atom bound `a` and a number of environments `E`: `progBound` with the uid count
    `b * max 1 E` and the atom measure `max a (b * max 1 E)`. -/
def progI (b d a E : Nat) : Nat := progBound b (b * max 1 E) d (max a (b * max 1 E))

/-- Returns the bound on the measure of the decision tree of `N` items over `E` environments,
    whose typings have at most `D` nodes and atoms at most `a`: `decTreeBound E N D` and the
    bound of the assembler measure of the blocks, `asmBound (5 * D + 8) 0 D a`. -/
def decTreeI (E N D a : Nat) : Nat := max (SzD.decTreeBound E N D) (asmBound (5 * D + 8) 0 D a)

/-- Returns the bound on `mergeMeas` of a decision code with instruction bound `b` over `E`
    environments. -/
def mergeI (E b : Nat) : Nat := (max 1 E + 1) * b

/-- Returns the instruction bound of the full code of the policies `ps` over the environments
    `envs`, weighted by the action scopes: the sum over the policies `p` of `ps` of
    `(5 * exprNodes p.toExpr + 9) * copies envs p`, plus `10 * envs.length + 1`. The number of
    copies `copies envs p` is `1` for a policy scoped to every action, and otherwise the number of
    environments whose action may be admitted by the action scope of `p`, and at least `1`. -/
def fullCodeW (envs : List TypeEnv) (ps : Policies) : Nat :=
  (ps.map fun p => (5 * exprNodes p.toExpr + 9) * copies envs p).sum + 10 * envs.length + 1

/-- Returns the instruction bound of the decision code and of the forbids code of the policies
    `ps` over `E` environments. -/
def decCodeB (E : Nat) (ps : Policies) : Nat := E * (dsize ps + 11) + 1

/-- Returns the forbids among the policies `ps`, in their order. -/
def forbidsOf (ps : Policies) : Policies := ps.filter (·.effect == .forbid)

/-- Returns the instruction bound of the decision code and of the forbids code of the policies
    `ps` over the environments `envs`, weighted by the action scopes: the smaller of
    `decCodeB envs.length ps` and `SzDW.decW envs ps`. -/
def decCodeW (envs : List TypeEnv) (ps : Policies) : Nat :=
  min (decCodeB envs.length ps) (SzDW.decW envs ps)

/-- Returns the bound `3 * templateSize t + 1` on the node count of a trueified template. -/
def tplNodes (t : Template) : Nat := 3 * templateSize t + 1

/-- Returns the instruction bound of the full block of the template `t` over `E` environments. -/
def tplFullCodeB (E : Nat) (t : Template) : Nat := (E + 1) * (5 * tplNodes t + 19) + 1

/-- Returns the instruction bound of the decision block of the template `t` over `E`
    environments. -/
def tplDecCodeB (E : Nat) (t : Template) : Nat := E * (5 * tplNodes t + 23) + 1

/-- Returns the instruction bound of the full block of the template `t` on the schema `s`,
    weighted by the action scope of `t`: the smaller of `tplFullCodeB E t` and
    `(5 * tplNodes t + 9) * copies (envsLive t s) (trueified default t) + 10 * E + 1`. -/
def tplFullCodeW (s : Schema) (t : Template) : Nat :=
  min (tplFullCodeB s.environments.length t)
    ((5 * tplNodes t + 9) * copies (envsLive t s) (trueified default t) +
      10 * s.environments.length + 1)

/-- Returns the instruction bound of the decision block of the template `t` on the schema `s`,
    weighted by the action scope of `t`: the smaller of `tplDecCodeB E t` and
    `(5 * tplNodes t + 12) * max 1 (actW (envsLive t s) (trueified default t)) + 11 * E + 2`. -/
def tplDecCodeW (s : Schema) (t : Template) : Nat :=
  min (tplDecCodeB s.environments.length t)
    ((5 * tplNodes t + 12) * max 1 (actW (envsLive t s) (trueified default t)) +
      11 * s.environments.length + 2)

/-- The code `c` has at most `b` instructions, at most `b * max 1 E` uids in its `uidIn` nodes,
    expressions of depth at most `d`, atoms at most `max a (b * max 1 E)`, and atoms at most `a`
    without the tables of its `uidIn` chains (`SzL.codeAtomL`). -/
def CodeB (c : Code) (b d a E : Nat) : Prop :=
  IR.bound c ≤ b ∧ uidCount c ≤ b * max 1 E ∧ exprMax mdepth c ≤ d ∧
    codeAtomMax c ≤ max a (b * max 1 E) ∧ SzL.codeAtomL c ≤ a

/-- If the code `c` satisfies `CodeB c b d a E`, then `progMeas ets nres c ≤ progI b d a E`. -/
theorem progMeas_le_of_B {c : Code} {b d a E : Nat} (h : CodeB c b d a E)
    (ets : EntitySchema) (nres : Nat) : progMeas ets nres c ≤ progI b d a E :=
  le_trans (progMeas_le ets nres c) (progBound_mono h.1 h.2.1 h.2.2.1 h.2.2.2.1)

/-- Builds `CodeB` from bounds on the instructions, the uids, the depth and the atoms of a code,
    over `E'` environments with `E' ≤ E`. -/
theorem codeB_of {c : Code} {b b' d a A E E' : Nat} (hb : IR.bound c ≤ b') (hbb : b' ≤ b)
    (hE : E' ≤ E) (hu : uidCount c ≤ b' * max 1 E') (hd : exprMax mdepth c ≤ d)
    (ha : codeAtomMax c ≤ max A (uidCount c)) (haL : SzL.codeAtomL c ≤ A) (hA : A ≤ a) :
    CodeB c b d a E := by
  have h1 : b' * max 1 E' ≤ b * max 1 E := Nat.mul_le_mul hbb (by omega)
  exact ⟨by omega, by omega, hd, by omega, by omega⟩

/-- `(ps.map fun p => exprNodes p.toExpr).foldr max 0` is `SzD.nodesMax ps`. -/
theorem nodesMax_eq (ps : Policies) :
    (ps.map fun p => exprNodes p.toExpr).foldr max 0 = SzD.nodesMax ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.foldr_cons, ih, SzD.nodesMax]

/-- Every live environment of a template is an environment of the schema, so the largest atom of
    the live environments is at most `schemaAtomMax s`. -/
theorem envsAtomMax_envsLive (t : Template) (s : Schema) :
    envsAtomMax (envsLive t s) ≤ schemaAtomMax s := by
  refine le_trans ?_ (envsAtomMax_environments s)
  unfold envsAtomMax
  refine (foldr_max_le envAtom _ _).2 (fun e he => ?_)
  have hm : e ∈ s.environments := by
    unfold envsLive liveEnvsOf at he
    simp only [List.mem_map, List.mem_filter] at he
    obtain ⟨⟨e', r⟩, ⟨hm, -⟩, rfl⟩ := he
    exact (List.of_mem_zip hm).1
  exact (foldr_max_le envAtom _ _).1 (le_refl _) e hm

/-- The assembler measure of a decision block whose typing has at most `D` nodes and atoms at
    most `a` is at most `asmBound (5 * D + 8) 0 D a`. -/
theorem block_asm_le {x : Item} {D a : Nat} (hn : mnodes x.2.2 ≤ D) (ha : mAtomMax x.2.2 ≤ a) :
    irMeas.asm #[] 0 (DecisionPath.block x) ≤ asmBound (5 * D + 8) 0 D a := by
  show asmMeas #[] 0 (DecisionPath.block x) ≤ _
  have h1 := asmMeas_le (DecisionPath.block x)
  have h2 := block_bound x
  have h3 := SzD.block_uidCount x
  have h4 := SzD.block_mdepth_le x
  have h5 := SzD.block_atoms_le x
  rw [h3] at h1
  exact le_trans h1 (asmBound_mono (by omega) (le_refl 0) (by omega) (by omega))

/-! #### The codes of the static policies -/

variable {s : Schema} {ps : Policies} {ms : List Merged.MTypedExpr}

/-- The full code of the static policies satisfies `CodeB` with the bound `fullCodeW`, the depth
    `nodesMax ps` and the atoms `max (polAtomMax ps) (schemaAtomMax s)`. -/
theorem fullCode_B (mode : FullPath.Mode)
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) :
    CodeB (Steps.fullCode s.environments mode ps ms) (fullCodeW s.environments ps)
      (SzD.nodesMax ps) (max (polAtomMax ps) (schemaAtomMax s)) s.environments.length := by
  have := envsAtomMax_environments s
  refine codeB_of (fullCode_bound_le_W mode hT) (le_refl _) (le_refl _)
    (le_trans (fullCode_uidCount_le _ _ _ _)
      (Nat.mul_le_mul_right _ (fullCode_bound_le_W mode hT)))
    ((nodesMax_eq ps) ▸ fullCode_mdepth_le mode hT) (fullCode_atoms_le mode hT)
    (SzL.fullCode_atomsL_le mode hT) (by omega)

/-- The decision code of the static policies satisfies `CodeB` with the bound `decCodeB`. -/
theorem decisionCode_B
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) :
    CodeB (Steps.decisionCode s.environments ps ms) (decCodeB s.environments.length ps)
      (SzD.nodesMax ps) (max (polAtomMax ps) (schemaAtomMax s)) s.environments.length := by
  have := envsAtomMax_environments s
  have hu := SzD.decisionCode_uidCount_le hT
  rw [Nat.mul_comm] at hu
  exact codeB_of (SzD.decisionCode_bound_le hT) (le_refl _) (le_refl _) hu
    (SzD.decisionCode_mdepth_le hT) (SzD.decisionCode_atoms_le_ps hT)
    (SzL.decisionCode_atomsL_le hT) (by omega)

/-- For all environments `envs`, policies `ps` and typings `ms` such that `mergedIn p envs`
    returns the typing at the position of each policy `p`, the sum of `5 * mnodes m + 12` over
    the typings `m` of the items of the forbids program, `index 0 (forbidsAsPermits ps ms)`, is
    at most `dsize (forbidsOf ps)`. -/
theorem forbidsItems_sum_le {envs : List TypeEnv}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    ((index 0 (forbidsAsPermits ps ms)).map fun it => 5 * mnodes it.2.2 + 12).sum ≤
      dsize (forbidsOf ps) := by
  rw [index_sum (fun pm => 5 * mnodes pm.2 + 12) 0]
  unfold forbidsAsPermits forbidsOf
  rw [List.map_map]
  induction hT with
  | nil => simp [dsize]
  | cons hpm _ ih =>
    rename_i p m _ _
    have hn := mergedIn_nodes hpm
    simp only [List.zip_cons_cons, List.filter_cons]
    split
    · simp only [List.map_cons, List.sum_cons, dsize, Function.comp_def] at ih ⊢
      omega
    · exact ih

/-- For all environments `envs`, policies `ps` and typings `ms` such that `mergedIn p envs`
    returns the typing at the position of each policy `p`, the forbids program
    `DecisionPath.codeOf envs (forbidsAsPermits ps ms)` has at most
    `envs.length * (dsize (forbidsOf ps) + 11) + 1` instructions, and its uid count is at most
    `max 1 envs.length` times this bound. -/
theorem forbidsCode_bound_uids_le_F {envs : List TypeEnv}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    IR.bound (DecisionPath.codeOf envs (forbidsAsPermits ps ms)) ≤
        envs.length * (dsize (forbidsOf ps) + 11) + 1 ∧
      uidCount (DecisionPath.codeOf envs (forbidsAsPermits ps ms)) ≤
        max 1 envs.length * (envs.length * (dsize (forbidsOf ps) + 11) + 1) :=
  ⟨DecisionPath.codeOfItems_bound (forbidsItems_sum_le hT),
    (SzD.codeOfItems_uidCount_le (forbidsItems_sum_le hT)).2⟩

/-- The forbids code of the static policies satisfies `CodeB` with the bound
    `decCodeB E (forbidsOf ps)`. -/
theorem forbidsCode_B
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) :
    CodeB (DecisionPath.codeOf s.environments (forbidsAsPermits ps ms))
      (decCodeB s.environments.length (forbidsOf ps)) (SzD.nodesMax ps)
      (max (polAtomMax ps) (schemaAtomMax s)) s.environments.length := by
  have := envsAtomMax_environments s
  have h := SzD.forbidsCode_uids_atoms_le hT
  have hF := forbidsCode_bound_uids_le_F hT
  have hu := hF.2
  rw [Nat.mul_comm] at hu
  exact codeB_of hF.1 (le_refl _) (le_refl _) hu
    (SzD.forbidsCode_mdepth_le hT) (by have := h.2.2; omega)
    (le_trans (SzL.forbidsCode_atomsL_le hT) (by omega)) (le_refl _)

/-- The lowered decision code of the static policies has at most `decCodeW s.environments ps`
    instructions. -/
theorem decisionLower_le_W
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) :
    IR.bound (DecisionPath.lowerItems s.environments (SzD.decItems s.environments ps ms)) ≤
      decCodeW s.environments ps :=
  le_min (SzD.lowerItems_bound (envs := s.environments) (SzD.decItems_facts hT).1)
    (SzDW.decisionLower_boundW (fun _ h => TypingFF.environments_acts_contains h) hT)

/-- The lowered forbids code of the static policies has at most
    `decCodeW s.environments (forbidsOf ps)` instructions. -/
theorem forbidsLower_le_W
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) :
    IR.bound (DecisionPath.lowerItems s.environments (index 0 (forbidsAsPermits ps ms))) ≤
      decCodeW s.environments (forbidsOf ps) :=
  le_min (SzD.lowerItems_bound (envs := s.environments) (forbidsItems_sum_le hT))
    (SzDW.forbidsLower_boundW (fun _ h => TypingFF.environments_acts_contains h) hT)

/-! #### The codes of the template blocks -/

theorem exprNodes_trueified_le (id : PolicyID) (t : Template) :
    exprNodes (trueified id t).toExpr ≤ tplNodes t := by
  have := exprNodes_le_exprMeas (trueified id t).toExpr
  have := trueified_size id t
  unfold tplNodes; omega

/-- The full block of a template satisfies `CodeB` with the bound `tplFullCodeB`. -/
theorem tplFullCode_B {id : PolicyID} {t : Template} {m : Merged.MTypedExpr}
    (mode : FullPath.Mode) (hm : mergedIn (trueified id t) (envsLive t s) = .ok m) :
    CodeB (FullPath.codeOf (envsLive t s) mode [Normalize.normMerged (trueified id t) m])
      (tplFullCodeB s.environments.length t) (tplNodes t)
      (max (templateAtomMax t) (schemaAtomMax s)) s.environments.length := by
  have hE := envsLive_length_le t s
  have hn := exprNodes_trueified_le id t
  have hA := envsAtomMax_envsLive t s
  have hb := fullTemplateCode_bound_le mode hm
  have hbb : ((envsLive t s).length + 1) * (5 * exprNodes (trueified id t).toExpr + 19) + 1 ≤
      tplFullCodeB s.environments.length t := by
    unfold tplFullCodeB
    have := Nat.mul_le_mul (Nat.add_le_add_right hE 1)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hn) 19)
    omega
  exact codeB_of hb hbb hE
    (le_trans (fullTemplateCode_uidCount_le _ _ _ _) (Nat.mul_le_mul_right _ hb))
    (le_trans (fullTemplateCode_mdepth_le mode hm) hn) (fullTemplateCode_atoms_le_t mode hm)
    (SzL.fullTemplateCode_atomsL_le_t mode hm) (by omega)

/-- The decision block of a policy `p` over the live environments of a template `t`, where `p`
    has at most `tplNodes t` nodes and atoms at most `templateAtomMax t`, satisfies `CodeB` with
    the bound `tplDecCodeB`. -/
theorem tplDecCode_B {p : Policy} {t : Template} {m : Merged.MTypedExpr}
    (hm : mergedIn p (envsLive t s) = .ok m) (hn : exprNodes p.toExpr ≤ tplNodes t)
    (hta : exprAtomMax p.toExpr ≤ templateAtomMax t) :
    CodeB (DecisionPath.codeOf (envsLive t s) [Normalize.normMerged p m])
      (tplDecCodeB s.environments.length t) (tplNodes t)
      (max (templateAtomMax t) (schemaAtomMax s)) s.environments.length := by
  have hE := envsLive_length_le t s
  have hA := envsAtomMax_envsLive t s
  have hb := SzD.blockCode_bound_le hm
  have hbb : (envsLive t s).length * (5 * exprNodes p.toExpr + 23) + 1 ≤
      tplDecCodeB s.environments.length t := by
    unfold tplDecCodeB
    have := Nat.mul_le_mul hE (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hn) 23)
    omega
  have hu := (SzD.blockCode_uids_atoms_le hm).1
  rw [Nat.mul_comm] at hu
  have hL := SzL.blockCode_atomsL_le_p hm
  exact codeB_of hb hbb hE hu (le_trans (SzD.blockCode_mdepth_le hm) hn)
    (SzD.blockCode_atoms_le_p hm) (by omega) (by omega)

theorem envsLive_sub {t : Template} {e : TypeEnv} (he : e ∈ envsLive t s) :
    e ∈ s.environments := by
  unfold envsLive liveEnvsOf at he
  simp only [List.mem_map, List.mem_filter] at he
  obtain ⟨⟨e', r⟩, ⟨hm, -⟩, rfl⟩ := he
  exact (List.of_mem_zip hm).1

/-- The full block of a template satisfies `CodeB` with the bound `tplFullCodeW`. -/
theorem tplFullCode_BW {id : PolicyID} {t : Template} {m : Merged.MTypedExpr}
    (mode : FullPath.Mode) (hm : mergedIn (trueified id t) (envsLive t s) = .ok m) :
    CodeB (FullPath.codeOf (envsLive t s) mode [Normalize.normMerged (trueified id t) m])
      (tplFullCodeW s t) (tplNodes t)
      (max (templateAtomMax t) (schemaAtomMax s)) s.environments.length := by
  have hE := envsLive_length_le t s
  have hn := exprNodes_trueified_le id t
  have hA := envsAtomMax_envsLive t s
  have hb := fullTemplateCode_bound_le mode hm
  obtain ⟨hN, hq⟩ := Proof.normMerged_inv hm
  have hW := FullPath.codeOf_boundW (envsLive t s) mode [Normalize.normMerged (trueified id t) m]
    (fun pm hpm => by
      simp only [List.mem_singleton] at hpm
      subst hpm
      exact Nat.le_of_eq (mergedIn_nodes hq))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hW
  rw [hN.nodes, copies_congr (envsLive t s) (SzDW.normMerged_actionScope _ _)] at hW
  have hc : copies (envsLive t s) (trueified id t) = copies (envsLive t s) (trueified default t) :=
    copies_congr _ rfl
  rw [hc] at hW
  have hbb : IR.bound (FullPath.codeOf (envsLive t s) mode
      [Normalize.normMerged (trueified id t) m]) ≤ tplFullCodeW s t := by
    unfold tplFullCodeW
    refine le_min ?_ ?_
    · unfold tplFullCodeB
      have := Nat.mul_le_mul (Nat.add_le_add_right hE 1)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hn) 19)
      omega
    · have := Nat.mul_le_mul_right (copies (envsLive t s) (trueified default t))
        (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hn) 9)
      omega
  exact codeB_of (le_refl _) hbb hE (fullTemplateCode_uidCount_le _ _ _ _)
    (le_trans (fullTemplateCode_mdepth_le mode hm) hn) (fullTemplateCode_atoms_le_t mode hm)
    (SzL.fullTemplateCode_atomsL_le_t mode hm) (by omega)

/-- The lowered decision block of a policy `p` over the live environments of a template `t`,
    where `p` has the action scope of `t` and at most `tplNodes t` nodes, has at most
    `tplDecCodeW s t` instructions. -/
theorem tplDecLower_le {p : Policy} {t : Template} {m : Merged.MTypedExpr}
    (hm : mergedIn p (envsLive t s) = .ok m) (hsc : p.actionScope = t.actionScope)
    (hn : exprNodes p.toExpr ≤ tplNodes t) :
    IR.bound (DecisionPath.lowerItems (envsLive t s) (index 0 [Normalize.normMerged p m])) ≤
      tplDecCodeW s t := by
  have hE := envsLive_length_le t s
  have hEnv : ∀ env ∈ envsLive t s, env.acts.contains env.reqty.action = true :=
    fun _ h => TypingFF.environments_acts_contains (envsLive_sub h)
  have hL := SzD.lowerItems_bound (envs := envsLive t s) (SzD.blockItems_facts hm).1
  have hd : dsize [p] + 11 = 5 * exprNodes p.toExpr + 23 := by
    simp only [dsize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hW := SzDW.blockLower_boundW hEnv hm
  have hc : actW (envsLive t s) p = actW (envsLive t s) (trueified default t) :=
    SzDW.actW_congr _ hsc
  rw [hc] at hW
  unfold tplDecCodeW
  refine le_min ?_ ?_
  · unfold tplDecCodeB
    rw [hd] at hL
    have := Nat.mul_le_mul hE (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hn) 23)
    omega
  · have := Nat.mul_le_mul_right (max 1 (actW (envsLive t s) (trueified default t)))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hn) 12)
    omega

end SzI

open SzI

/-! ### The measure of the compilation stages on the input -/

/-- Returns the bound on the measure of `authorizer.compile_typed` (`typedMeasS`) on the policies
    `ps` and the schema `s` with `E` environments: the maximum of `E` and, on `.full`, of
    `5 * ps.length`, `3 * E`, `12 * exprMeas p.toExpr + 4` for each policy `p`, and the bound
    `progI` of the full code; on `.decision`, of `12 * exprMeas p.toExpr + 4` for each policy,
    the bound of the decision tree (`decTreeI`), the bound of the merge of the actions (`mergeI`),
    and the bound `progI` of the decision code. -/
def typedMeasI (ps : Policies) (s : Schema) (kind : Kind) : Nat :=
  let E := s.environments.length
  let D := SzD.nodesMax ps
  let PA := polAtomMax ps
  let A := schemaAtomMax s
  let PM := (ps.map fun p => 12 * exprMeas p.toExpr + 4).foldr max 0
  max E (match kind with
    | .full => max (max (5 * ps.length) (max (3 * E) PM)) (progI (fullCodeW s.environments ps) D (max PA A) E)
    | .decision => max (max PM (max (decTreeI E ps.length D PA) (mergeI E (decCodeB E ps))))
        (progI (decCodeB E ps) D (max PA A) E))

/-- Returns the bound on the stage measures of the block of the template `t` (`blockMeas`) on the
    schema `s` with `E` environments: the maximum of `12 * templateSize t + 4` and, on `.full`, of
    `5`, `3 * E` and the bound `progI` of the full block; on `.decision`, of the bound of the
    decision tree of one item (`decTreeI`), the bound of the merge (`mergeI`) and the bound
    `progI` of the decision block. -/
def blockMeasI (s : Schema) (kind : Kind) (t : Template) : Nat :=
  let E := s.environments.length
  let A := max (templateAtomMax t) (schemaAtomMax s)
  max (12 * templateSize t + 4) (match kind with
    | .full => max (max 5 (3 * E)) (progI (tplFullCodeB E t) (tplNodes t) A E)
    | .decision => max (max (decTreeI E 1 (tplNodes t) (templateAtomMax t)) (mergeI E (tplDecCodeB E t)))
        (progI (tplDecCodeB E t) (tplNodes t) A E))

/-- Returns the bound on the stage measures of the forbids program (`forbidsMeas`) of the
    policies `ps` on the schema `s`: the bounds of the decision tree, of the merge and of
    `progI` of the forbids code. -/
def forbidsMeasI (ps : Policies) (s : Schema) : Nat :=
  let E := s.environments.length
  let D := SzD.nodesMax ps
  let PA := polAtomMax ps
  max (max (decTreeI E ps.length D PA) (mergeI E (decCodeB E (forbidsOf ps))))
    (progI (decCodeB E (forbidsOf ps)) D (max PA (schemaAtomMax s)) E)

/-- Returns the measure of the compilation stages of the Rust `cedarc --full` and `--decision` on
    the sizes of the Lean input `inp` and schema `s`: the maximum of the typing measure of the
    static policies (`typingMeasL`), the template bound of `setTMeas` (`setTplBound`: the sizes
    of the templates, `schemaSize s + 1`, and the number of static policies plus the number of
    links), the bound of the typed program
    (`typedMeasI`), the bound of each template block (`blockMeasI`), on `.decision` the bound of
    the forbids program (`forbidsMeasI`), and the bound of the link types section
    (`linkTypesBound`). Every component is a function of the sizes of the input listed in the
    module docstring. -/
def cedarcCompileMeasI (inp : Cedarc.TInput) (s : Schema) (kind : Kind) : Nat :=
  max (max (typingMeasL inp.statics s) (max (setTplBound inp s)
    (max (typedMeasI inp.statics s kind)
      (max (inp.templates.foldr (fun p n => max (blockMeasI s kind p.2) n) 0)
        (match kind with
         | .decision => forbidsMeasI inp.statics s
         | .full => 0)))))
    (linkTypesBound inp s)

namespace SzI

theorem typedMeasS_le_I {s : Schema} {ps : Policies} {ms : List Merged.MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) (kind : Kind) :
    typedMeasS ps ms s kind .dispatch ≤ typedMeasI ps s kind := by
  unfold typedMeasS typedMeasI
  cases kind with
  | full =>
    have h1 := fullMeasS_le s.environments .dispatch ps ms
    have h2 := progMeas_le_of_B (fullCode_B .dispatch hT) s.ets ps.length
    dsimp only
    omega
  | decision =>
    have h2 := progMeas_le_of_B (decisionCode_B hT) s.ets 1
    have h3 := SzD.decisionCode_treeMeas_le irMeas hT
      (A := asmBound (5 * SzD.nodesMax ps + 8) 0 (SzD.nodesMax ps) (polAtomMax ps))
      (fun x hn ha => block_asm_le hn (le_trans ha (SzD.decPolicies_atoms_le _ _ _)))
    have h4 := SzD.decisionCode_mergeMeas_le hT
    have h6 : decisionMeasS irMeas s.environments ps ms ≤
        max ((ps.map fun p => 12 * exprMeas p.toExpr + 4).foldr max 0)
          (max (decTreeI s.environments.length ps.length (SzD.nodesMax ps) (polAtomMax ps))
            (mergeI s.environments.length (decCodeB s.environments.length ps))) := by
      unfold decisionMeasS
      show Dec.lmax [Dec.lmax (ps.map fun p => 12 * exprMeas p.toExpr + 4),
        Dec.decisionTreeMeas irMeas s.environments (SzD.decItems s.environments ps ms),
        Dec.mergeMeas (DecisionPath.lowerItems s.environments (SzD.decItems s.environments ps ms))] ≤ _
      simp only [Dec.lmax, List.foldr_cons, List.foldr_nil, decTreeI, mergeI, decCodeB] at h3 h4 ⊢
      omega
    dsimp only
    omega

theorem decBlock_le {s : Schema} {p : Policy} {t : Template} {m : Merged.MTypedExpr}
    (hm : mergedIn p (envsLive t s) = .ok m) (hn : exprNodes p.toExpr ≤ tplNodes t)
    (hta : exprAtomMax p.toExpr ≤ templateAtomMax t) (hS : exprMeas p.toExpr ≤ templateSize t) :
    max (12 * exprMeas p.toExpr + 4)
      (max (decisionCodeOfMeas irMeas (envsLive t s) [Normalize.normMerged p m])
        (progMeas s.ets 1 (DecisionPath.codeOf (envsLive t s) [Normalize.normMerged p m]))) ≤
      max (12 * templateSize t + 4)
        (max (max (decTreeI s.environments.length 1 (tplNodes t) (templateAtomMax t))
            (mergeI s.environments.length (tplDecCodeB s.environments.length t)))
          (progI (tplDecCodeB s.environments.length t) (tplNodes t)
            (max (templateAtomMax t) (schemaAtomMax s)) s.environments.length)) := by
  have hE := envsLive_length_le t s
  have h1 := progMeas_le_of_B (tplDecCode_B hm hn hta) s.ets 1
  have h2 := SzD.blockCode_treeMeas_le irMeas hm
    (A := asmBound (5 * tplNodes t + 8) 0 (tplNodes t) (templateAtomMax t))
    (fun x hx ha => block_asm_le (le_trans hx hn)
      (le_trans ha (le_trans (SzD.normMerged_atoms_le _ _) hta)))
  have h3 := SzD.decTreeBound_mono hE (le_refl 1) hn
  have h4 := (SzD.blockCode_uids_atoms_le hm).2.1
  have h5 : (max 1 (envsLive t s).length + 1) *
      ((envsLive t s).length * (5 * exprNodes p.toExpr + 23) + 1) ≤
      mergeI s.environments.length (tplDecCodeB s.environments.length t) := by
    unfold mergeI tplDecCodeB
    exact Nat.mul_le_mul (by omega) (Nat.add_le_add_right
      (Nat.mul_le_mul hE (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hn) 23)) 1)
  simp only [decisionCodeOfMeas, decTreeI]
  omega

theorem blockMeas_le_I (s : Schema) (kind : Kind) (id : PolicyID) (t : Template) :
    blockMeas stageMeasS s kind .dispatch id t ≤ blockMeasI s kind t := by
  have hE := envsLive_length_le t s
  have hS := trueified_size id t
  unfold blockMeas blockMeasI
  cases kind with
  | full =>
    dsimp only
    split
    · rename_i m hm
      have h1 := progMeas_le_of_B (tplFullCode_B .dispatch hm) s.ets 1
      show max (12 * exprMeas (trueified id t).toExpr + 4)
        (max (fullCodeOfMeas (envsLive t s) .dispatch [Normalize.normMerged (trueified id t) m])
          (progMeas s.ets 1 (FullPath.codeOf (envsLive t s) .dispatch
            [Normalize.normMerged (trueified id t) m]))) ≤ _
      simp only [fullCodeOfMeas, List.length_singleton]
      omega
    · exact Nat.zero_le _
  | decision =>
    dsimp only
    split
    · rename_i m hm
      exact decBlock_le hm (exprNodes_trueified_le id t) (trueified_atoms id t) hS
    · exact Nat.zero_le _

theorem forbidsMeas_le_I {s : Schema} {ps : Policies} {ms : List Merged.MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) :
    forbidsMeas stageMeasS ps ms s ≤ forbidsMeasI ps s := by
  have h1 := progMeas_le_of_B (forbidsCode_B hT) s.ets 1
  have h2 := SzD.forbidsCode_treeMeas_le irMeas hT
    (A := asmBound (5 * SzD.nodesMax ps + 8) 0 (SzD.nodesMax ps) (polAtomMax ps))
    (fun x hn ha => block_asm_le hn ha)
  have h3 := SzD.mergeMeas_le (envs := s.environments) (forbidsItems_sum_le hT)
  unfold forbidsMeas forbidsMeasI
  show max (decisionCodeOfMeas irMeas s.environments (forbidsAsPermits ps ms))
    (progMeas s.ets 1 (DecisionPath.codeOf s.environments (forbidsAsPermits ps ms))) ≤ _
  simp only [decisionCodeOfMeas, decTreeI, mergeI, decCodeB] at h1 ⊢
  omega

end SzI

/-- **The measure of the compilation stages is bounded by the input measure.** For every Lean
    input `inp`, schema `s` and kind `kind`, the measure of the compilation stages
    `cedarcCompileMeasS inp s kind` is at most `cedarcCompileMeasI inp s kind`. -/
theorem cedarcCompileMeasS_le_I (inp : Cedarc.TInput) (s : Schema) (kind : Kind) :
    cedarcCompileMeasS inp s kind ≤ cedarcCompileMeasI inp s kind := by
  have h1 := setTMeas_tpl_le stageMeasS inp s kind .dispatch
  have h2 := linkTypesMeas_le inp s
  have h3 := foldr_max_mono (fun p : TemplateID × Template => SzI.blockMeas_le_I s kind p.1 p.2)
    inp.templates
  unfold cedarcCompileMeasS cedarcCompileMeasI
  cases e : typePolicies inp.statics s with
  | error => simp only [e] at h1; omega
  | ok ms =>
    simp only [e] at h1
    have hT := (Cedarc.Proof.typePolicies_inv e).2.2
    have h4 := SzI.typedMeasS_le_I hT kind
    have h5 : stageMeasS.typed inp.statics ms s kind .dispatch ≤
        typedMeasI inp.statics s kind := h4
    cases kind with
    | full => simp only at h1 ⊢; omega
    | decision =>
      have h6 := SzI.forbidsMeas_le_I hT
      have h7 : (if inp.templates = [] then 0 else forbidsMeas stageMeasS inp.statics ms s) ≤
          forbidsMeas stageMeasS inp.statics ms s := by split <;> omega
      simp only at h1 ⊢; omega

/-! ### The wire measure on the input -/

namespace SzI

/-- For every program `pp` that `compileProg ets nres c` returns, the arena of `pp` has at most
    `(SzA.codeLits c).length * (SzL.codeAtomL c + 5)` bytes: each literal of the table adds at
    most 5 bytes to its atom (`seedLits_size_le5`). -/
theorem compileProg_arena_le_lits5 {ets : EntitySchema} {nres : Nat} {c : Code} {pp : PProg}
    (h : compileProg ets nres c = .ok pp) :
    pp.arena.data.size ≤ (SzA.codeLits c).length * (SzL.codeAtomL c + 5) := by
  obtain ⟨cp, hcp, -, -, ha⟩ := SzW.compileProg_parts h
  rw [ha, resolveHints_progCode_lits]
  have h4 := seedLits_size_le5 cp.lits
  simp only [IR.assemble] at hcp
  obtain ⟨⟨L, code⟩, h₁, hq⟩ := except_bind_ok_iff.1 hcp
  simp only [Except.ok.injEq] at hq
  subst hq
  dsimp only at h4 ⊢
  have h5 : L.size ≤ (SzA.codeLits c).length := by
    obtain ⟨hn, hs⟩ := SzA.asm_lits_sub h₁
    have h1 : L.toList.length ≤ (SzA.codeLits c).length := (hn.subperm hs).length_le
    simpa only [Array.length_toList] using h1
  have h6 : litsAtomMax L ≤ SzL.codeAtomL c := by
    refine (foldr_max_le litAtomMax _ _).2 (fun l hl => ?_)
    rcases (SzL.asm_L h₁).2.2.2 l hl with h | h
    · simp at h
    · exact h
  exact le_trans h4 (Nat.mul_le_mul h5 (by omega))

end SzI

/-- Returns the bound on the number of sections and the wire measure of the link types section:
    `0` without templates, else `9 + linkTypesBytesBound inp.templates s`. -/
def ltSecI (inp : Cedarc.TInput) (s : Schema) : Nat :=
  if inp.templates = [] then 0 else 9 + linkTypesBytesBound inp.templates s

/-- Returns the bound of `wireInput` (`SzW.wireInput_le`) on the numbers of static policies,
    templates and links and the largest atom of the input `inputAtomMax inp s`. -/
def wireInputI (inp : Cedarc.TInput) (s : Schema) : Nat :=
  58 + inp.statics.length * (6 + inputAtomMax inp s) +
    inp.templates.length * (12 + inputAtomMax inp s) +
    inp.links.length * (15 + inp.templates.length + 4 * inputAtomMax inp s)

namespace SzI

/-- For every function `F` into `Except` and bounds `f`, `g` with `f y ≤ g x` whenever
    `F x = .ok y`, if `xs.mapM F` returns `ys`, then the sum of `f` over `ys` is at most the sum
    of `g` over `xs`. -/
theorem mapM_sum_le {α β : Type} {F : α → Except String β} (f : β → Nat) (g : α → Nat)
    (hfg : ∀ x y, F x = .ok y → f y ≤ g x) :
    ∀ {xs : List α} {ys : List β}, xs.mapM F = .ok ys → (ys.map f).sum ≤ (xs.map g).sum
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; simp
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨ys', hys, h⟩ := except_bind_ok_iff.1 h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have := mapM_sum_le f g hfg hys
    have := hfg x y hy
    simp only [List.map_cons, List.sum_cons]
    omega

/-- For every set `cps` that `compileSetT inp s kind mode` returns and bounds `f`, `g` with
    `f pt ≤ g x` whenever `compileTemplate x.1 x.2 s kind mode` returns `pt`, the sum of `f`
    over the template blocks of `cps` is at most the sum of `g` over the templates of `inp`. -/
theorem compileSetT_templates_sum {inp : Cedarc.TInput} {s : Schema} {kind : Kind}
    {mode : FullPath.Mode} {cps : PCompiledPolicySet} (h : compileSetT inp s kind mode = .ok cps)
    (f : PTemplate → Nat) (g : TemplateID × Template → Nat)
    (hfg : ∀ x pt, compileTemplate x.1 x.2 s kind mode = .ok pt → f pt ≤ g x) :
    (cps.templates.map f).sum ≤ (inp.templates.map g).sum := by
  unfold compileSetT at h
  obtain ⟨ms, hms, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨cps0, hc0, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨-, ht0, -, -, -, -⟩ := SzW.compileTyped_parts hc0
  dsimp only at h
  obtain ⟨u1, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨lk, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨u2, -, h⟩ := except_bind_ok_iff.1 h
  split at h
  · have h' : (Except.ok cps0 : Except String PCompiledPolicySet) = .ok cps := h
    cases h'
    rw [ht0]; simp
  · obtain ⟨templates, htm, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨links, -, h⟩ := except_bind_ok_iff.1 h
    have hs := mapM_sum_le f g hfg htm
    split at h
    · obtain ⟨fo, -, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq] at h; subst h
      exact hs
    · obtain ⟨fo, -, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq] at h; subst h
      exact hs

/-- For every list of sections `lt` that `linkTypesSection inp s` returns, the number of sections
    plus their wire measure is at most `ltSecI inp s`. -/
theorem linkTypesSection_le_I {inp : Cedarc.TInput} {s : Schema} {lt : List (UInt32 × ByteArray)}
    (h : linkTypesSection inp s = .ok lt) : lt.length + (lt.map wSec).sum ≤ ltSecI inp s := by
  unfold linkTypesSection at h
  unfold ltSecI
  split at h
  · cases h; simp
  · rename_i hT
    simp only [Bind.bind, Except.bind] at h
    split at h
    · cases h
    · rename_i y hy
      cases h
      have := encodeLinkTypes_entries_size_le (ts := inp.templates) (s := s) hy
      simp only [hT, ite_false, List.length_singleton, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, wSec]
      omega

end SzI

end CedarcProofs
