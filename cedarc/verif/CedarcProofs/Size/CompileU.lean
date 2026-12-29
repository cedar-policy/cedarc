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
import CedarcProofs.Size.Wire.Pay

/-!
# The measure of the compilation stages with the sum bound on the uids

`cedarcCompileMeasI` (`CompletenessInput.lean`) bounds the uid count of a code with instruction
bound `b` over `E` environments by `b * max 1 E`, in the program measure `progI` and in the
measure of the merge of the classes of actions `mergeI E b = (max 1 E + 1) * b`. We define
`cedarcCompileMeasU`, the same measure with the uid count `E + b / 2` of `Size/UidSum.lean`:
`progIU` in place of `progI` and `mergeIU E b = b + (E + b / 2)` in place of `mergeI`, and prove
that it bounds the measure of the compilation stages (`cedarcCompileMeasS_le_U`). The minimum
`cedarcCompileMeasB` of the two measures bounds it too (`cedarcCompileMeasS_le_B`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc Cedarc.IR Cedarc.Pass
open Cedarc.Compiler (except_bind_ok_iff exprNodes mnodes)

namespace CedarcProofs
namespace SzU

/-- Returns the bound on `mergeMeas` of a decision code with instruction bound `b` over `E`
    environments: `b` plus the uid count `E + b / 2`. -/
def mergeIU (E b : Nat) : Nat := b + (E + b / 2)

/-- For all environments `envs`, items `its` and every bound `b` on the instructions of
    `DecisionPath.lowerItems envs its`, `mergeMeas (DecisionPath.lowerItems envs its)` is at most
    `mergeIU envs.length b`. -/
theorem lowerItems_mergeMeas_le_Ub {envs : List TypeEnv} {its : List Item} {b : Nat}
    (hb : IR.bound (DecisionPath.lowerItems envs its) ≤ b) :
    Dec.mergeMeas (DecisionPath.lowerItems envs its) ≤ mergeIU envs.length b := by
  have h1 := SzD.mergeMeas_le_bound (DecisionPath.lowerItems envs its)
  have h2 := lowerItems_uidCount_le_E envs its
  unfold mergeIU
  omega

theorem mergeIU_mono {E E' b b' : Nat} (hE : E ≤ E') (hb : b ≤ b') : mergeIU E b ≤ mergeIU E' b' := by
  unfold mergeIU; omega

end SzU

open SzI SzU

/-- Returns `typedMeasI` with `progIU` and `mergeIU` in place of `progI` and `mergeI`, and on
    `.decision` the bound `decCodeW s.environments ps` in place of `decCodeB E ps`. -/
def typedMeasU (ps : Policies) (s : Schema) (kind : Kind) : Nat :=
  let E := s.environments.length
  let D := SzD.nodesMax ps
  let PA := polAtomMax ps
  let A := schemaAtomMax s
  let PM := (ps.map fun p => 12 * exprMeas p.toExpr + 4).foldr max 0
  max E (match kind with
    | .full => max (max (5 * ps.length) (max (3 * E) PM)) (progIU (fullCodeW s.environments ps) D (max PA A) E)
    | .decision => max (max PM (max (decTreeI E ps.length D PA)
          (mergeIU E (decCodeW s.environments ps))))
        (progIU (decCodeW s.environments ps) D (max PA A) E))

/-- Returns `blockMeasI` with `progIU` and `mergeIU` in place of `progI` and `mergeI`, and the
    bounds `tplFullCodeW s t` and `tplDecCodeW s t` in place of `tplFullCodeB E t` and
    `tplDecCodeB E t`. -/
def blockMeasU (s : Schema) (kind : Kind) (t : Template) : Nat :=
  let E := s.environments.length
  let A := max (templateAtomMax t) (schemaAtomMax s)
  max (12 * templateSize t + 4) (match kind with
    | .full => max (max 5 (3 * E)) (progIU (tplFullCodeW s t) (tplNodes t) A E)
    | .decision => max (max (decTreeI E 1 (tplNodes t) (templateAtomMax t))
          (mergeIU E (tplDecCodeW s t)))
        (progIU (tplDecCodeW s t) (tplNodes t) A E))

/-- Returns `forbidsMeasI` with `progIU` and `mergeIU` in place of `progI` and `mergeI`, and the
    bound `decCodeW s.environments (forbidsOf ps)` in place of `decCodeB E (forbidsOf ps)`. -/
def forbidsMeasU (ps : Policies) (s : Schema) : Nat :=
  let E := s.environments.length
  let D := SzD.nodesMax ps
  let PA := polAtomMax ps
  max (max (decTreeI E ps.length D PA) (mergeIU E (decCodeW s.environments (forbidsOf ps))))
    (progIU (decCodeW s.environments (forbidsOf ps)) D (max PA (schemaAtomMax s)) E)

/-- Returns `cedarcCompileMeasI` with `typedMeasU`, `blockMeasU` and `forbidsMeasU` in place of
    `typedMeasI`, `blockMeasI` and `forbidsMeasI`. -/
def cedarcCompileMeasU (inp : Cedarc.TInput) (s : Schema) (kind : Kind) : Nat :=
  max (max (typingMeasL inp.statics s) (max (setTplBound inp s)
    (max (typedMeasU inp.statics s kind)
      (max (inp.templates.foldr (fun p n => max (blockMeasU s kind p.2) n) 0)
        (match kind with
         | .decision => forbidsMeasU inp.statics s
         | .full => 0)))))
    (linkTypesBound inp s)

namespace SzU

theorem typedMeasS_le_U {s : Schema} {ps : Policies} {ms : List Merged.MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) (kind : Kind) :
    typedMeasS ps ms s kind .dispatch ≤ typedMeasU ps s kind := by
  unfold typedMeasS typedMeasU
  cases kind with
  | full =>
    have h1 := fullMeasS_le s.environments .dispatch ps ms
    have h2 := progMeas_le_of_U (fullCode_U .dispatch hT) s.ets ps.length
    dsimp only
    omega
  | decision =>
    have h2 := progMeas_le_of_U (decisionCode_UW hT) s.ets 1
    have h3 := SzD.decisionCode_treeMeas_le irMeas hT
      (A := asmBound (5 * SzD.nodesMax ps + 8) 0 (SzD.nodesMax ps) (polAtomMax ps))
      (fun x hn ha => block_asm_le hn (le_trans ha (SzD.decPolicies_atoms_le _ _ _)))
    have h4 := lowerItems_mergeMeas_le_Ub (decisionLower_le_W hT)
    have h6 : decisionMeasS irMeas s.environments ps ms ≤
        max ((ps.map fun p => 12 * exprMeas p.toExpr + 4).foldr max 0)
          (max (decTreeI s.environments.length ps.length (SzD.nodesMax ps) (polAtomMax ps))
            (mergeIU s.environments.length (decCodeW s.environments ps))) := by
      unfold decisionMeasS
      show Dec.lmax [Dec.lmax (ps.map fun p => 12 * exprMeas p.toExpr + 4),
        Dec.decisionTreeMeas irMeas s.environments (SzD.decItems s.environments ps ms),
        Dec.mergeMeas (DecisionPath.lowerItems s.environments (SzD.decItems s.environments ps ms))] ≤ _
      simp only [Dec.lmax, List.foldr_cons, List.foldr_nil, decTreeI] at h3 h4 ⊢
      omega
    dsimp only
    omega

theorem decBlock_le_U {s : Schema} {p : Policy} {t : Template} {m : Merged.MTypedExpr}
    (hm : mergedIn p (envsLive t s) = .ok m) (hsc : p.actionScope = t.actionScope)
    (hn : exprNodes p.toExpr ≤ tplNodes t)
    (hta : exprAtomMax p.toExpr ≤ templateAtomMax t) (hS : exprMeas p.toExpr ≤ templateSize t) :
    max (12 * exprMeas p.toExpr + 4)
      (max (decisionCodeOfMeas irMeas (envsLive t s) [Normalize.normMerged p m])
        (progMeas s.ets 1 (DecisionPath.codeOf (envsLive t s) [Normalize.normMerged p m]))) ≤
      max (12 * templateSize t + 4)
        (max (max (decTreeI s.environments.length 1 (tplNodes t) (templateAtomMax t))
            (mergeIU s.environments.length (tplDecCodeW s t)))
          (progIU (tplDecCodeW s t) (tplNodes t)
            (max (templateAtomMax t) (schemaAtomMax s)) s.environments.length)) := by
  have hE := envsLive_length_le t s
  have h1 := progMeas_le_of_U (tplDecCode_UW hm hsc hn hta) s.ets 1
  have h2 := SzD.blockCode_treeMeas_le irMeas hm
    (A := asmBound (5 * tplNodes t + 8) 0 (tplNodes t) (templateAtomMax t))
    (fun x hx ha => block_asm_le (le_trans hx hn)
      (le_trans ha (le_trans (SzD.normMerged_atoms_le _ _) hta)))
  have h3 := SzD.decTreeBound_mono hE (le_refl 1) hn
  have h4 := lowerItems_mergeMeas_le_Ub (tplDecLower_le (s := s) hm hsc hn)
  have h5 : mergeIU (envsLive t s).length (tplDecCodeW s t) ≤
      mergeIU s.environments.length (tplDecCodeW s t) := mergeIU_mono hE (le_refl _)
  simp only [decisionCodeOfMeas, decTreeI]
  omega

theorem blockMeas_le_U (s : Schema) (kind : Kind) (id : PolicyID) (t : Template) :
    blockMeas stageMeasS s kind .dispatch id t ≤ blockMeasU s kind t := by
  have hE := envsLive_length_le t s
  have hS := trueified_size id t
  unfold blockMeas blockMeasU
  cases kind with
  | full =>
    dsimp only
    split
    · rename_i m hm
      have h1 := progMeas_le_of_U (tplFullCode_UW .dispatch hm) s.ets 1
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
      exact decBlock_le_U hm rfl (exprNodes_trueified_le id t) (trueified_atoms id t) hS
    · exact Nat.zero_le _

theorem forbidsMeas_le_U {s : Schema} {ps : Policies} {ms : List Merged.MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) :
    forbidsMeas stageMeasS ps ms s ≤ forbidsMeasU ps s := by
  have h1 := progMeas_le_of_U (forbidsCode_UW hT) s.ets 1
  have h2 := SzD.forbidsCode_treeMeas_le irMeas hT
    (A := asmBound (5 * SzD.nodesMax ps + 8) 0 (SzD.nodesMax ps) (polAtomMax ps))
    (fun x hn ha => block_asm_le hn ha)
  have h3 := lowerItems_mergeMeas_le_Ub (forbidsLower_le_W hT)
  unfold forbidsMeas forbidsMeasU
  show max (decisionCodeOfMeas irMeas s.environments (forbidsAsPermits ps ms))
    (progMeas s.ets 1 (DecisionPath.codeOf s.environments (forbidsAsPermits ps ms))) ≤ _
  simp only [decisionCodeOfMeas, decTreeI] at h1 h3 ⊢
  omega

end SzU

/-- **The measure of the compilation stages is bounded by the input measure, sum form of the
    uids.** For every Lean input `inp`, schema `s` and kind `kind`, the measure of the
    compilation stages `cedarcCompileMeasS inp s kind` is at most
    `cedarcCompileMeasU inp s kind`. -/
theorem cedarcCompileMeasS_le_U (inp : Cedarc.TInput) (s : Schema) (kind : Kind) :
    cedarcCompileMeasS inp s kind ≤ cedarcCompileMeasU inp s kind := by
  have h1 := setTMeas_tpl_le stageMeasS inp s kind .dispatch
  have h2 := linkTypesMeas_le inp s
  have h3 := foldr_max_mono (fun p : TemplateID × Template => SzU.blockMeas_le_U s kind p.1 p.2)
    inp.templates
  unfold cedarcCompileMeasS cedarcCompileMeasU
  cases e : typePolicies inp.statics s with
  | error => simp only [e] at h1; omega
  | ok ms =>
    simp only [e] at h1
    have hT := (Cedarc.Proof.typePolicies_inv e).2.2
    have h4 := SzU.typedMeasS_le_U hT kind
    have h5 : stageMeasS.typed inp.statics ms s kind .dispatch ≤
        typedMeasU inp.statics s kind := h4
    cases kind with
    | full => simp only at h1 ⊢; omega
    | decision =>
      have h6 := SzU.forbidsMeas_le_U hT
      have h7 : (if inp.templates = [] then 0 else forbidsMeas stageMeasS inp.statics ms s) ≤
          forbidsMeas stageMeasS inp.statics ms s := by split <;> omega
      simp only at h1 ⊢; omega

/-- Returns the smaller of the two input measures of the compilation stages,
    `cedarcCompileMeasI` and `cedarcCompileMeasU`. -/
def cedarcCompileMeasB (inp : Cedarc.TInput) (s : Schema) (kind : Kind) : Nat :=
  min (cedarcCompileMeasI inp s kind) (cedarcCompileMeasU inp s kind)

/-- **The measure of the compilation stages is bounded by the smaller input measure.** For every
    Lean input `inp`, schema `s` and kind `kind`, `cedarcCompileMeasS inp s kind` is at most
    `cedarcCompileMeasB inp s kind`. -/
theorem cedarcCompileMeasS_le_B (inp : Cedarc.TInput) (s : Schema) (kind : Kind) :
    cedarcCompileMeasS inp s kind ≤ cedarcCompileMeasB inp s kind :=
  Nat.le_min.2 ⟨cedarcCompileMeasS_le_I inp s kind, cedarcCompileMeasS_le_U inp s kind⟩

end CedarcProofs
