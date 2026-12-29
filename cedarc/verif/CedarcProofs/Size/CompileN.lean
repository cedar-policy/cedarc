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
import CedarcProofs.Size.InputSize

/-!
# The measure of the compilation stages within the limits of `cedarc --policies`

The input measure `cedarcCompileMeasU` (`Size/CompileU.lean`) bounds the measure of the
compilation stages by functions of the input. Two of its terms are not bounded by a polynomial of
degree two in the size of the input and the number of request environments: the arena term
`(b + u) * (a + 16)` of `progBound` (`Size/AsmMeas.lean`), which bounds the bytes of the arena of
a compiled program and is of the order of the square of their product, and `linkTypesBytesBound`
(`Size/Templates/LinkTypes.lean`), which bounds the bytes of the link types section and grows with
the number of templates times the square of the number of slot candidates. Both count bytes that
the Lean compiler writes into the compiled policy set, so they are at most the size of its
output.

We define `cedarcCompileMeasN`, the measure `cedarcCompileMeasU` without these two terms, and
`arenaMax inp s kind`, the largest arena of a program that the stages compile and the bytes of the
link types section. We prove:

* for every input `inp`, schema `s` and kind `kind`, `cedarcCompileMeasS inp s kind` is at most
  `max (cedarcCompileMeasN inp s kind) (arenaMax inp s kind)` (`cedarcCompileMeasS_le_N`);
* if `compileSetT inp s kind` returns the set `cps` and `linkTypesSection inp s` returns the
  sections `lt`, then `arenaMax inp s kind` is at most every bound of the arenas of the programs
  of `cps` and of the bytes of the sections of `lt` (`arenaMax_le`);
* if the input size `Cedarc.Limits.inputSize inp s` is at most `2^30`, the schema has at most
  `2^20` request environments and the input has at most `2^30` links, then
  `cedarcCompileMeasN inp s kind` is below `2^63` (`cedarcCompileMeasN_le`). The largest term
  is the bound `2 * N * (3 * (P + 1))` of the decision tree, with `N` policies of at most `P`
  nodes.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc Cedarc.IR Cedarc.Pass
open Cedarc.Compiler (except_bind_ok_iff exprNodes mnodes)

namespace CedarcProofs
namespace SzN

open SzI SzU

/-! ### The program measure without the arena -/

/-- Returns `progBound b u d a` without the arena term: the maximum of `asmBound b u d a` and
    `b + 1`. -/
def progBoundN (b u d a : Nat) : Nat := max (asmBound b u d a) (b + 1)

theorem progBoundN_mono {b u d a b' u' d' a' : Nat} (hb : b ≤ b') (hu : u ≤ u') (hd : d ≤ d')
    (ha : a ≤ a') : progBoundN b u d a ≤ progBoundN b' u' d' a' := by
  have := asmBound_mono hb hu hd ha
  unfold progBoundN; omega

/-- Returns `progIU b d a E` without the arena term: `progBoundN` with the uid count
    `E + b / 2` and the atom measure `max a (E + b / 2)`. -/
def progIUN (b d a E : Nat) : Nat := progBoundN b (E + b / 2) d (max a (E + b / 2))

theorem progIUN_le (b d a E : Nat) : progIUN b d a E ≤ 2 * b + 2 * E + a + d + 1 := by
  unfold progIUN progBoundN asmBound; omega

/-- Returns the number of bytes of the arena of the program that `compileProg ets nres c`
    returns, and `0` when it returns an error. -/
def arenaMeas (ets : EntitySchema) (nres : Nat) (c : Code) : Nat :=
  match compileProg ets nres c with
  | .ok pp => pp.arena.data.size
  | .error _ => 0

/-- For every entity schema `ets`, number of result slots `nres` and code `c`, the measure of the
    program compiler `progMeas ets nres c` is at most the maximum of
    `progBoundN (IR.bound c) (uidCount c) (exprMax mdepth c) (codeAtomMax c)` and the arena of the
    compiled program `arenaMeas ets nres c`. -/
theorem progMeas_le_N (ets : EntitySchema) (nres : Nat) (c : Code) :
    progMeas ets nres c ≤ max (progBoundN (IR.bound c) (uidCount c) (exprMax mdepth c)
      (codeAtomMax c)) (arenaMeas ets nres c) := by
  show progMeasOf asmMeas ets nres c ≤ _
  unfold progMeasOf
  split
  · rename_i cp hcp
    have ha : arenaMeas ets nres c =
        (Cedarx.Packed.seedLits (resolveHints ets (Steps.progCode cp)).lits).1.data.size := by
      unfold arenaMeas compileProg assembleProg
      rw [hcp]; rfl
    have h1 := asmMeas_le c
    have h2 := assemble_length hcp
    have h3 := isTypeMax_le hcp ets
    have hP1 : asmBound (IR.bound c) (uidCount c) (exprMax mdepth c) (codeAtomMax c) ≤
        progBoundN (IR.bound c) (uidCount c) (exprMax mdepth c) (codeAtomMax c) :=
      Nat.le_max_left _ _
    have hP2 : IR.bound c + 1 ≤ progBoundN (IR.bound c) (uidCount c) (exprMax mdepth c)
        (codeAtomMax c) := by
      unfold progBoundN; omega
    have hP4 : codeAtomMax c ≤ progBoundN (IR.bound c) (uidCount c) (exprMax mdepth c)
        (codeAtomMax c) := by
      unfold progBoundN asmBound; omega
    rw [ha]
    omega
  · exact Nat.zero_le _

/-- If the code `c` satisfies `CodeU c b d a E`, then `progMeas ets nres c` is at most the
    maximum of `progIUN b d a E` and `arenaMeas ets nres c`. -/
theorem progMeas_le_of_UN {c : Code} {b d a E : Nat} (h : CodeU c b d a E)
    (ets : EntitySchema) (nres : Nat) :
    progMeas ets nres c ≤ max (progIUN b d a E) (arenaMeas ets nres c) := by
  have h1 := progMeas_le_N ets nres c
  have h2 : progBoundN (IR.bound c) (uidCount c) (exprMax mdepth c) (codeAtomMax c) ≤
      progIUN b d a E :=
    progBoundN_mono h.1 (by have := h.2.1; omega) h.2.2.1 h.2.2.2.1
  omega

end SzN

open SzI SzU SzN

/-! ### The measures without the arena terms -/

/-- Returns `typedMeasU` with `progIUN` in place of `progIU`. -/
def typedMeasUN (ps : Policies) (s : Schema) (kind : Kind) : Nat :=
  let E := s.environments.length
  let D := SzD.nodesMax ps
  let PA := polAtomMax ps
  let A := schemaAtomMax s
  let PM := (ps.map fun p => 12 * exprMeas p.toExpr + 4).foldr max 0
  max E (match kind with
    | .full => max (max (5 * ps.length) (max (3 * E) PM))
        (progIUN (fullCodeW s.environments ps) D (max PA A) E)
    | .decision => max (max PM (max (decTreeI E ps.length D PA)
          (mergeIU E (decCodeW s.environments ps))))
        (progIUN (decCodeW s.environments ps) D (max PA A) E))

/-- Returns `blockMeasU` with `progIUN` in place of `progIU`. -/
def blockMeasUN (s : Schema) (kind : Kind) (t : Template) : Nat :=
  let E := s.environments.length
  let A := max (templateAtomMax t) (schemaAtomMax s)
  max (12 * templateSize t + 4) (match kind with
    | .full => max (max 5 (3 * E)) (progIUN (tplFullCodeW s t) (tplNodes t) A E)
    | .decision => max (max (decTreeI E 1 (tplNodes t) (templateAtomMax t))
          (mergeIU E (tplDecCodeW s t)))
        (progIUN (tplDecCodeW s t) (tplNodes t) A E))

/-- Returns `forbidsMeasU` with `progIUN` in place of `progIU`. -/
def forbidsMeasUN (ps : Policies) (s : Schema) : Nat :=
  let E := s.environments.length
  let D := SzD.nodesMax ps
  let PA := polAtomMax ps
  max (max (decTreeI E ps.length D PA) (mergeIU E (decCodeW s.environments (forbidsOf ps))))
    (progIUN (decCodeW s.environments (forbidsOf ps)) D (max PA (schemaAtomMax s)) E)

/-- Returns `linkTypesBound inp s` without `linkTypesBytesBound`: `0` without templates; with
    templates, the maximum of the largest `templateSize` of a template, `schemaSize s + 1` and
    `schemaAtomMax s`. -/
def linkTypesBoundN (inp : Cedarc.TInput) (s : Schema) : Nat :=
  if inp.templates = [] then 0 else
  max (inp.templates.foldr (fun p n => max (templateSize p.2) n) 0)
  (max (SchOk.schemaSize s + 1) (schemaAtomMax s))

/-- Returns `cedarcCompileMeasU` with `typedMeasUN`, `blockMeasUN`, `forbidsMeasUN` and
    `linkTypesBoundN` in place of `typedMeasU`, `blockMeasU`, `forbidsMeasU` and
    `linkTypesBound`. -/
def cedarcCompileMeasN (inp : Cedarc.TInput) (s : Schema) (kind : Kind) : Nat :=
  max (max (typingMeasL inp.statics s) (max (setTplBound inp s)
    (max (typedMeasUN inp.statics s kind)
      (max (inp.templates.foldr (fun p n => max (blockMeasUN s kind p.2) n) 0)
        (match kind with
         | .decision => forbidsMeasUN inp.statics s
         | .full => 0)))))
    (linkTypesBoundN inp s)

/-! ### The arenas -/

/-- Returns the arena of the program of the static policies: `arenaMeas` at the arguments of
    `compileProg` in `fullProg` (on `.full`) or `decisionProg` (on `.decision`). -/
def typedArena (ps : Policies) (ms : List Merged.MTypedExpr) (s : Schema) (kind : Kind) : Nat :=
  match kind with
  | .full => arenaMeas s.ets ps.length (Steps.fullCode s.environments .dispatch ps ms)
  | .decision => arenaMeas s.ets 1 (Steps.decisionCode s.environments ps ms)

/-- Returns the arena of the block of the template `t` with the id `id`: `arenaMeas` at the
    arguments of `compileProg` in `templateBlock` (on `.full`) or `templateDecisionBlock` (on
    `.decision`); `0` if the template does not type. -/
def blockArena (s : Schema) (kind : Kind) (id : TemplateID) (t : Template) : Nat :=
  let envs := envsLive t s
  match kind with
  | .full =>
    match mergedIn (trueified id t) envs with
    | .ok m => arenaMeas s.ets 1 (FullPath.codeOf envs .dispatch
        [Normalize.normMerged (trueified id t) m])
    | .error _ => 0
  | .decision =>
    match mergedIn { trueified id t with effect := .permit } envs with
    | .ok m => arenaMeas s.ets 1 (DecisionPath.codeOf envs
        [Normalize.normMerged { trueified id t with effect := .permit } m])
    | .error _ => 0

/-- Returns the arena of the forbids program: `arenaMeas` at the arguments of `compileProg` in
    `forbidsProg`. -/
def forbidsArena (ps : Policies) (ms : List Merged.MTypedExpr) (s : Schema) : Nat :=
  arenaMeas s.ets 1 (DecisionPath.codeOf s.environments (forbidsAsPermits ps ms))

/-- Returns the bytes of the link types section that `linkTypesSection inp s` writes, and `0`
    without templates or when the writer returns an error. -/
def linkTypesBytes (inp : Cedarc.TInput) (s : Schema) : Nat :=
  if inp.templates = [] then 0 else
  match Wire.encodeLinkTypes (linkTypesEntries inp.templates s) with
  | .ok y => y.size
  | .error _ => 0

/-- Returns the largest arena of a program that the compilation stages of the input `inp`, the
    schema `s` and the kind `kind` compile, and the bytes of the link types section: the arena of
    the program of the static policies, of the block of each template, of the forbids program on
    `.decision` with templates, and `linkTypesBytes inp s`. -/
def arenaMax (inp : Cedarc.TInput) (s : Schema) (kind : Kind) : Nat :=
  max (match typePolicies inp.statics s with
       | .ok ms => max (typedArena inp.statics ms s kind)
           (match kind with
            | .decision => if inp.templates = [] then 0 else forbidsArena inp.statics ms s
            | .full => 0)
       | .error _ => 0)
    (max (inp.templates.foldr (fun p n => max (blockArena s kind p.1 p.2) n) 0)
      (linkTypesBytes inp s))

namespace SzN

theorem forall₂_exists_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {x : α}, x ∈ xs → ∃ y ∈ ys, R x y
  | [], [], .nil, _, h => by cases h
  | a :: xs, b :: ys, .cons hab hr, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨b, List.mem_cons_self .., hab⟩
    · obtain ⟨y, hy, hxy⟩ := forall₂_exists_right hr h
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem foldr_max_le_max {α : Type} {f g h : α → Nat} (hf : ∀ x, f x ≤ max (g x) (h x)) :
    ∀ l : List α, l.foldr (fun x n => max (f x) n) 0 ≤
      max (l.foldr (fun x n => max (g x) n) 0) (l.foldr (fun x n => max (h x) n) 0)
  | [] => by simp
  | x :: l => by
    have := foldr_max_le_max hf l
    have := hf x
    simp only [List.foldr_cons]
    omega

theorem typedMeasS_le_UN {s : Schema} {ps : Policies} {ms : List Merged.MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) (kind : Kind) :
    typedMeasS ps ms s kind .dispatch ≤ max (typedMeasUN ps s kind) (typedArena ps ms s kind) := by
  unfold typedMeasS typedMeasUN typedArena
  cases kind with
  | full =>
    have h1 := fullMeasS_le s.environments .dispatch ps ms
    have h2 := progMeas_le_of_UN (fullCode_U .dispatch hT) s.ets ps.length
    dsimp only
    omega
  | decision =>
    have h2 := progMeas_le_of_UN (decisionCode_UW hT) s.ets 1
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

theorem decBlock_le_UN {s : Schema} {p : Policy} {t : Template} {m : Merged.MTypedExpr}
    (hm : mergedIn p (envsLive t s) = .ok m) (hsc : p.actionScope = t.actionScope)
    (hn : exprNodes p.toExpr ≤ tplNodes t)
    (hta : exprAtomMax p.toExpr ≤ templateAtomMax t) (hS : exprMeas p.toExpr ≤ templateSize t) :
    max (12 * exprMeas p.toExpr + 4)
      (max (decisionCodeOfMeas irMeas (envsLive t s) [Normalize.normMerged p m])
        (progMeas s.ets 1 (DecisionPath.codeOf (envsLive t s) [Normalize.normMerged p m]))) ≤
      max (max (12 * templateSize t + 4)
        (max (max (decTreeI s.environments.length 1 (tplNodes t) (templateAtomMax t))
            (mergeIU s.environments.length (tplDecCodeW s t)))
          (progIUN (tplDecCodeW s t) (tplNodes t)
            (max (templateAtomMax t) (schemaAtomMax s)) s.environments.length)))
        (arenaMeas s.ets 1 (DecisionPath.codeOf (envsLive t s) [Normalize.normMerged p m])) := by
  have hE := envsLive_length_le t s
  have h1 := progMeas_le_of_UN (tplDecCode_UW hm hsc hn hta) s.ets 1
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

theorem blockMeas_le_UN (s : Schema) (kind : Kind) (id : PolicyID) (t : Template) :
    blockMeas stageMeasS s kind .dispatch id t ≤
      max (blockMeasUN s kind t) (blockArena s kind id t) := by
  have hE := envsLive_length_le t s
  have hS := trueified_size id t
  unfold blockMeas
  cases kind with
  | full =>
    dsimp only
    split
    · rename_i m hm
      have ha : blockArena s .full id t = arenaMeas s.ets 1
          (FullPath.codeOf (envsLive t s) .dispatch [Normalize.normMerged (trueified id t) m]) := by
        simp only [blockArena, hm]
      rw [ha]
      have h1 := progMeas_le_of_UN (tplFullCode_UW .dispatch hm) s.ets 1
      show max (12 * exprMeas (trueified id t).toExpr + 4)
        (max (fullCodeOfMeas (envsLive t s) .dispatch [Normalize.normMerged (trueified id t) m])
          (progMeas s.ets 1 (FullPath.codeOf (envsLive t s) .dispatch
            [Normalize.normMerged (trueified id t) m]))) ≤ _
      unfold blockMeasUN
      simp only [fullCodeOfMeas, List.length_singleton]
      omega
    · exact Nat.zero_le _
  | decision =>
    dsimp only
    split
    · rename_i m hm
      have ha : blockArena s .decision id t = arenaMeas s.ets 1
          (DecisionPath.codeOf (envsLive t s)
            [Normalize.normMerged { trueified id t with effect := .permit } m]) := by
        simp only [blockArena, hm]
      rw [ha]
      have := decBlock_le_UN hm rfl (exprNodes_trueified_le id t) (trueified_atoms id t) hS
      exact this
    · exact Nat.zero_le _

theorem forbidsMeas_le_UN {s : Schema} {ps : Policies} {ms : List Merged.MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) :
    forbidsMeas stageMeasS ps ms s ≤ max (forbidsMeasUN ps s) (forbidsArena ps ms s) := by
  have h1 := progMeas_le_of_UN (forbidsCode_UW hT) s.ets 1
  have h2 := SzD.forbidsCode_treeMeas_le irMeas hT
    (A := asmBound (5 * SzD.nodesMax ps + 8) 0 (SzD.nodesMax ps) (polAtomMax ps))
    (fun x hn ha => block_asm_le hn ha)
  have h3 := lowerItems_mergeMeas_le_Ub (forbidsLower_le_W hT)
  unfold forbidsMeas forbidsMeasUN forbidsArena
  show max (decisionCodeOfMeas irMeas s.environments (forbidsAsPermits ps ms))
    (progMeas s.ets 1 (DecisionPath.codeOf s.environments (forbidsAsPermits ps ms))) ≤ _
  simp only [decisionCodeOfMeas, decTreeI] at h1 h3 ⊢
  omega

/-- For every input `inp` and schema `s`, `linkTypesMeas inp s` is at most the maximum of
    `linkTypesBoundN inp s` and `linkTypesBytes inp s`. -/
theorem linkTypesMeas_le_N (inp : Cedarc.TInput) (s : Schema) :
    linkTypesMeas inp s ≤ max (linkTypesBoundN inp s) (linkTypesBytes inp s) := by
  unfold linkTypesMeas linkTypesBoundN linkTypesBytes
  by_cases h0 : inp.templates = []
  · simp only [h0, ↓reduceIte]; exact Nat.zero_le _
  simp only [h0, ↓reduceIte]
  have h1 := foldr_max_mono (fun p : TemplateID × Template => trueified_size default p.2) inp.templates
  have h2 := freshEid_length_le s
  have h3 := slotCandidates_length_le s
  have h5 : inp.templates.foldr (fun p n => max ((linkTypes p.2 s).foldr (fun l n =>
      max (l.foldr (fun e n => max (encName e).toUTF8.size n) 0) n) 0) n) 0 ≤ schemaAtomMax s := by
    refine (foldr_max_le _ _ _).2 (fun p _ => ?_)
    refine (foldr_max_le _ _ _).2 (fun l hl => ?_)
    refine (foldr_max_le _ _ _).2 (fun e he => ?_)
    exact (linkTypes_sig_le hl).2 e he
  cases hy : Wire.encodeLinkTypes (linkTypesEntries inp.templates s) with
  | error => simp only; omega
  | ok y => simp only; omega

end SzN

/-- **The measure of the compilation stages without the arena terms.** For every Lean input
    `inp`, schema `s` and kind `kind`, the measure of the compilation stages
    `cedarcCompileMeasS inp s kind` is at most the maximum of `cedarcCompileMeasN inp s kind` and
    `arenaMax inp s kind`. -/
theorem cedarcCompileMeasS_le_N (inp : Cedarc.TInput) (s : Schema) (kind : Kind) :
    cedarcCompileMeasS inp s kind ≤ max (cedarcCompileMeasN inp s kind) (arenaMax inp s kind) := by
  have hLN : linkTypesBoundN inp s ≤ cedarcCompileMeasN inp s kind := by
    unfold cedarcCompileMeasN; exact Nat.le_max_right _ _
  have hLR : linkTypesBytes inp s ≤ arenaMax inp s kind := by
    unfold arenaMax; exact le_max_of_le_right (Nat.le_max_right _ _)
  have hTN : typingMeasL inp.statics s ≤ cedarcCompileMeasN inp s kind := by
    unfold cedarcCompileMeasN; exact le_max_of_le_left (Nat.le_max_left _ _)
  have hSN : setTplBound inp s ≤ cedarcCompileMeasN inp s kind := by
    unfold cedarcCompileMeasN
    exact le_max_of_le_left (le_max_of_le_right (Nat.le_max_left _ _))
  have hUN : typedMeasUN inp.statics s kind ≤ cedarcCompileMeasN inp s kind := by
    unfold cedarcCompileMeasN
    exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right (Nat.le_max_left _ _)))
  have hBN : inp.templates.foldr (fun p n => max (blockMeasUN s kind p.2) n) 0 ≤
      cedarcCompileMeasN inp s kind := by
    unfold cedarcCompileMeasN
    exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (Nat.le_max_left _ _))))
  have hBR : inp.templates.foldr (fun p n => max (blockArena s kind p.1 p.2) n) 0 ≤
      arenaMax inp s kind := by
    unfold arenaMax; exact le_max_of_le_right (Nat.le_max_left _ _)
  have h1 := setTMeas_tpl_le stageMeasS inp s kind .dispatch
  have h2 := SzN.linkTypesMeas_le_N inp s
  have h3 := SzN.foldr_max_le_max
    (fun p : TemplateID × Template => SzN.blockMeas_le_UN s kind p.1 p.2) inp.templates
  unfold cedarcCompileMeasS
  refine Nat.max_le.2 ⟨?_, le_trans h2 (max_le_max hLN hLR)⟩
  refine le_trans h1 (Nat.max_le.2 ⟨le_max_of_le_left hTN,
    Nat.max_le.2 ⟨le_max_of_le_left hSN, ?_⟩⟩)
  cases e : typePolicies inp.statics s with
  | error => exact Nat.zero_le _
  | ok ms =>
    dsimp only
    have hT := (Cedarc.Proof.typePolicies_inv e).2.2
    have hAR : typedArena inp.statics ms s kind ≤ arenaMax inp s kind := by
      unfold arenaMax; rw [e]; exact le_max_of_le_left (Nat.le_max_left _ _)
    have h4 : stageMeasS.typed inp.statics ms s kind .dispatch ≤
        max (typedMeasUN inp.statics s kind) (typedArena inp.statics ms s kind) :=
      SzN.typedMeasS_le_UN hT kind
    refine Nat.max_le.2 ⟨le_trans h4 (max_le_max hUN hAR),
      Nat.max_le.2 ⟨le_trans h3 (max_le_max hBN hBR), ?_⟩⟩
    cases kind with
    | full => exact Nat.zero_le _
    | decision =>
      have hFN : forbidsMeasUN inp.statics s ≤ cedarcCompileMeasN inp s .decision := by
        unfold cedarcCompileMeasN
        exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right
          (le_max_of_le_right (Nat.le_max_right _ _))))
      have hFR : (if inp.templates = [] then 0 else forbidsArena inp.statics ms s) ≤
          arenaMax inp s .decision := by
        unfold arenaMax; rw [e]; exact le_max_of_le_left (Nat.le_max_right _ _)
      dsimp only
      split
      · exact Nat.zero_le _
      · rename_i hne
        simp only [hne, ↓reduceIte] at hFR
        exact le_trans (SzN.forbidsMeas_le_UN hT) (max_le_max hFN hFR)

/-- **Arenas of a compiled set.** For every input `inp`, schema `s`, kind `kind` and bound `B`:
    if `compileSetT inp s kind` returns the set `cps`, `linkTypesSection inp s` returns the
    sections `lt`, the arenas of the program of `cps` and of the block of each template are at most
    `B`, the arena of the forbids program is at most `B` when `cps` is a decision set with
    templates, and the bytes of each section of `lt` are at most `B`, then `arenaMax inp s kind` is
    at most `B`. -/
theorem arenaMax_le {inp : Cedarc.TInput} {s : Schema} {kind : Kind} {cps : PCompiledPolicySet}
    {lt : List (UInt32 × ByteArray)} {B : Nat} (hc : compileSetT inp s kind = .ok cps)
    (hlt : linkTypesSection inp s = .ok lt) (hp : cps.prog.arena.data.size ≤ B)
    (ht : ∀ t ∈ cps.templates, t.prog.arena.data.size ≤ B)
    (hf : cps.templates ≠ [] → cps.kind = .decision → ∀ f, cps.forbids = some f →
      f.arena.data.size ≤ B)
    (hl : ∀ x ∈ lt, x.2.size ≤ B) : arenaMax inp s kind ≤ B := by
  obtain ⟨ms, hms, hfull, hdec, -, hforb⟩ := SzW.compileSetT_progs hc
  obtain ⟨hk, hfs, -⟩ := compileSetT_shape hc
  -- The templates of `inp` and of `cps`.
  have hfw : List.Forall₂ (fun x pt => compileTemplate x.1 x.2 s kind .dispatch = .ok pt)
      inp.templates cps.templates ∨ inp.templates = [] := by
    unfold compileSetT at hc
    obtain ⟨ms', -, hc⟩ := except_bind_ok_iff.1 hc
    obtain ⟨cps0, -, hc⟩ := except_bind_ok_iff.1 hc
    dsimp only at hc
    obtain ⟨u1, -, hc⟩ := except_bind_ok_iff.1 hc
    obtain ⟨lk, -, hc⟩ := except_bind_ok_iff.1 hc
    obtain ⟨u2, -, hc⟩ := except_bind_ok_iff.1 hc
    split at hc
    · rename_i h0; exact .inr (List.isEmpty_iff.mp h0)
    · obtain ⟨templates, htm, hc⟩ := except_bind_ok_iff.1 hc
      obtain ⟨links, -, hc⟩ := except_bind_ok_iff.1 hc
      refine .inl ?_
      split at hc
      all_goals
        obtain ⟨fo, -, hc⟩ := except_bind_ok_iff.1 hc
        simp only [Except.ok.injEq] at hc; subst hc
        exact SzW.mapM_forall₂ htm
  have hT : ∀ x ∈ inp.templates, blockArena s kind x.1 x.2 ≤ B := by
    intro x hx
    rcases hfw with hfw | h0
    swap
    · rw [h0] at hx; cases hx
    obtain ⟨pt, hpt, hcx⟩ := SzN.forall₂_exists_right hfw hx
    have hp := SzW.compileTemplate_parts hcx
    unfold blockArena
    cases kind with
    | full =>
      obtain ⟨m, hm, hcp⟩ := SzW.templateBlock_code (hp.2.1 rfl)
      dsimp only
      rw [hm]
      simp only [arenaMeas, hcp]
      exact ht pt hpt
    | decision =>
      obtain ⟨m, hm, hcp⟩ := SzW.templateDecisionBlock_code (hp.2.2 rfl)
      dsimp only
      rw [hm]
      simp only [arenaMeas, hcp]
      exact ht pt hpt
  have h1 : inp.templates.foldr (fun p n => max (blockArena s kind p.1 p.2) n) 0 ≤ B :=
    (foldr_max_le _ _ _).2 hT
  have h2 : linkTypesBytes inp s ≤ B := by
    unfold linkTypesBytes
    split
    · exact Nat.zero_le _
    · rename_i hne
      unfold linkTypesSection at hlt
      simp only [hne, ↓reduceIte] at hlt
      cases hy : Wire.encodeLinkTypes (linkTypesEntries inp.templates s) with
      | error => exact Nat.zero_le _
      | ok y =>
        have hy' : Wire.encodeLinkTypes (inp.templates.map fun (x : TemplateID × Template) =>
            (slotIds x.2, (linkTypes x.2 s).map (·.map encName))) = .ok y := hy
        simp only [hy', Bind.bind, Except.bind, Except.ok.injEq] at hlt
        subst hlt
        exact hl _ (List.mem_singleton_self _)
  have h3 : typedArena inp.statics ms s kind ≤ B := by
    unfold typedArena
    cases kind with
    | full => simp only [arenaMeas, SzW.fullProg_code (hfull rfl)]; exact hp
    | decision => simp only [arenaMeas, SzW.decisionProg_code (hdec rfl)]; exact hp
  have h4 : (match kind with
      | .decision => if inp.templates = [] then 0 else forbidsArena inp.statics ms s
      | .full => 0) ≤ B := by
    cases kind with
    | full => exact Nat.zero_le _
    | decision =>
      dsimp only
      split
      · exact Nat.zero_le _
      · rename_i hne
        have hne' : cps.templates ≠ [] := by
          rcases hfw with hfw | h0
          · intro e; rw [e] at hfw; exact hne (List.forall₂_nil_right_iff.1 hfw)
          · exact absurd h0 hne
        obtain ⟨f, hfo⟩ := Option.isSome_iff_exists.1 (hfs hne' rfl)
        have hcf : compileProg s.ets 1
            (DecisionPath.codeOf s.environments (forbidsAsPermits inp.statics ms)) = .ok f :=
          SzW.forbidsProg_code (hforb f hfo)
        unfold forbidsArena
        simp only [arenaMeas, hcf]
        exact hf hne' hk f hfo
  unfold arenaMax
  rw [hms]
  dsimp only
  omega

/-! ### The arithmetic of the limits -/

/- In the proofs below, the products of two variables are replaced by variables before `omega`,
and the numeric bounds are literals, so that `omega` does not compare a product of variables with
a product of literals. -/

namespace SzN

theorem sum_le_of_le {α : Type} (f g : α → Nat) {l : List α} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := List.sum_le_sum h

theorem progIUN_le' {b d a E B D A' E' : Nat} (hb : b ≤ B) (hd : d ≤ D) (ha : a ≤ A')
    (hE : E ≤ E') : progIUN b d a E ≤ 2 * B + 2 * E' + A' + D + 1 := by
  have := progIUN_le b d a E
  omega

/-- The bound of the decision tree of the static policies within the limits. -/
theorem decTreeI_le_lim {E N D a : Nat} (hE : E ≤ 1048576) (hN : N ≤ 1073741824)
    (hD : D ≤ 1073741824) (ha : a ≤ 1073741824) : decTreeI E N D a ≤ 6917530144335724553 := by
  have h2 : E * max 1 E ≤ 1099511627776 := Nat.mul_le_mul hE (show max 1 E ≤ 1048576 by omega)
  have h3 : 2 * N * (3 * (D + 1)) ≤ 6917529034083532800 :=
    Nat.mul_le_mul (show 2 * N ≤ 2147483648 by omega) (show 3 * (D + 1) ≤ 3221225475 by omega)
  unfold decTreeI SzD.decTreeBound asmBound
  generalize E * max 1 E = x at h2 ⊢
  generalize 2 * N * (3 * (D + 1)) = y at h3 ⊢
  omega

/-- The bound of the decision tree of the block of a template within the limits. -/
theorem decTreeI_le_tpl {E D a : Nat} (hE : E ≤ 1048576) (hD : D ≤ 9663676417)
    (ha : a ≤ 1073741824) : decTreeI E 1 D a ≤ 1226216308766 := by
  have h2 : E * max 1 E ≤ 1099511627776 := Nat.mul_le_mul hE (show max 1 E ≤ 1048576 by omega)
  have h3 : 2 * 1 * (3 * (D + 1)) ≤ 57982058508 := by omega
  unfold decTreeI SzD.decTreeBound asmBound
  generalize E * max 1 E = x at h2 ⊢
  omega

theorem blockMeasUN_le {s : Schema} {t : Template} (kind : Kind)
    (hE : s.environments.length ≤ 1048576) (hT : templateSize t ≤ 3221225472)
    (hTA : templateAtomMax t ≤ 1073741824) (hA : schemaAtomMax s ≤ 1073741824) :
    blockMeasUN s kind t ≤ 9223372036854775807 := by
  have hn : tplNodes t ≤ 9663676417 := by unfold tplNodes; omega
  have hfb : tplFullCodeW s t ≤ 50665544151466009 := by
    have h1 : tplFullCodeW s t ≤ tplFullCodeB s.environments.length t := Nat.min_le_left _ _
    have h2 : (s.environments.length + 1) * (5 * tplNodes t + 19) ≤ 50665544151466008 :=
      Nat.mul_le_mul (show s.environments.length + 1 ≤ 1048577 by omega)
        (show 5 * tplNodes t + 19 ≤ 48318382104 by omega)
    unfold tplFullCodeB at h1
    generalize (s.environments.length + 1) * (5 * tplNodes t + 19) = P at h1 h2
    omega
  have hdb : tplDecCodeW s t ≤ 50665495837278209 := by
    have h1 : tplDecCodeW s t ≤ tplDecCodeB s.environments.length t := Nat.min_le_left _ _
    have h2 : s.environments.length * (5 * tplNodes t + 23) ≤ 50665495837278208 :=
      Nat.mul_le_mul hE (show 5 * tplNodes t + 23 ≤ 48318382108 by omega)
    unfold tplDecCodeB at h1
    generalize s.environments.length * (5 * tplNodes t + 23) = P at h1 h2
    omega
  have hA2 : max (templateAtomMax t) (schemaAtomMax s) ≤ 1073741824 := Nat.max_le.2 ⟨hTA, hA⟩
  have ht2 := decTreeI_le_tpl hE hn hTA
  have hq1 := progIUN_le' hfb hn hA2 hE
  have hq2 := progIUN_le' hdb hn hA2 hE
  clear hA2 hTA hA
  unfold blockMeasUN mergeIU
  cases kind <;> simp only [Nat.max_le] <;> omega

theorem typedMeasUN_le {s : Schema} {ps : Policies} (kind : Kind)
    (hE : s.environments.length ≤ 1048576) (hN : ps.length ≤ 1073741824)
    (hD : SzD.nodesMax ps ≤ 1073741824) (hPA : polAtomMax ps ≤ 1073741824)
    (hA : schemaAtomMax s ≤ 1073741824)
    (hPM : (ps.map fun p => 12 * exprMeas p.toExpr + 4).foldr max 0 ≤ 12884901892)
    (hfull : fullCodeW s.environments ps ≤ 15762598706282497)
    (hdec : decCodeW s.environments ps ≤ 19140298427858945) :
    typedMeasUN ps s kind ≤ 9223372036854775807 := by
  have hAA : max (polAtomMax ps) (schemaAtomMax s) ≤ 1073741824 := Nat.max_le.2 ⟨hPA, hA⟩
  have htree := decTreeI_le_lim hE hN hD hPA
  have hp1 := progIUN_le' hfull hD hAA hE
  have hp2 := progIUN_le' hdec hD hAA hE
  clear hAA hPA hA
  unfold typedMeasUN mergeIU
  cases kind <;> simp only [Nat.max_le] <;> omega

theorem forbidsMeasUN_le {s : Schema} {ps : Policies}
    (hE : s.environments.length ≤ 1048576) (hN : ps.length ≤ 1073741824)
    (hD : SzD.nodesMax ps ≤ 1073741824) (hPA : polAtomMax ps ≤ 1073741824)
    (hA : schemaAtomMax s ≤ 1073741824)
    (hforb : decCodeW s.environments (forbidsOf ps) ≤ 19140298427858945) :
    forbidsMeasUN ps s ≤ 9223372036854775807 := by
  have hAA : max (polAtomMax ps) (schemaAtomMax s) ≤ 1073741824 := Nat.max_le.2 ⟨hPA, hA⟩
  have htree := decTreeI_le_lim hE hN hD hPA
  have hp3 := progIUN_le' hforb hD hAA hE
  clear hAA hPA hA
  unfold forbidsMeasUN mergeIU
  simp only [Nat.max_le]
  omega

end SzN

/-- **The measure without the arena terms within the limits.** For every Lean input `inp`, schema
    `s` and kind `kind`: if `Cedarc.Limits.inputSize inp s` is at most `2^30`, the schema has at
    most `2^20` request environments and `inp` has at most `2^30` links, then
    `cedarcCompileMeasN inp s kind` is below `2^63`. -/
theorem cedarcCompileMeasN_le {inp : Cedarc.TInput} {s : Schema} (kind : Kind)
    (hS : Limits.inputSize inp s ≤ 1073741824) (hE : s.environments.length ≤ 1048576)
    (hL : inp.links.length ≤ 1073741824) :
    cedarcCompileMeasN inp s kind ≤ 9223372036854775807 := by
  -- The parts of the input size.
  have hsP : (inp.statics.map Limits.policySize).sum ≤ 1073741824 := by
    unfold Limits.inputSize at hS; omega
  have hsS : Limits.schemaSize s ≤ 1073741824 := by unfold Limits.inputSize at hS; omega
  have hsT : ∀ x ∈ inp.templates, Limits.templateSize x ≤ 1073741824 := fun x hx => by
    have := SzLim.le_sum_of_mem Limits.templateSize hx
    unfold Limits.inputSize at hS; omega
  clear hS
  -- The static policies.
  have hpol : ∀ p ∈ inp.statics, Limits.exprSize p.toExpr ≤ Limits.policySize p := fun p _ => by
    unfold Limits.policySize; omega
  have hpos : ∀ p ∈ inp.statics, 1 ≤ Limits.policySize p := fun p hp =>
    le_trans (SzLim.exprSize_pos _) (hpol p hp)
  have hone : ∀ p ∈ inp.statics, Limits.policySize p ≤ 1073741824 := fun p hp => by
    have := SzLim.le_sum_of_mem Limits.policySize hp; omega
  have hN : inp.statics.length ≤ 1073741824 := by
    have := SzN.sum_le_of_le (fun _ => 1) Limits.policySize hpos
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
    omega
  have hD : SzD.nodesMax inp.statics ≤ 1073741824 := (foldr_max_le _ _ _).2 (fun p hp =>
    le_trans (SzLim.exprNodes_le_exprSize _) (le_trans (hpol p hp) (hone p hp)))
  have hPA : polAtomMax inp.statics ≤ 1073741824 := (foldr_max_le _ _ _).2 (fun p hp =>
    le_trans (SzLim.exprAtomMax_le_exprSize _) (le_trans (hpol p hp) (hone p hp)))
  have hM : ∀ p ∈ inp.statics, exprMeas p.toExpr ≤ 1073741824 := fun p hp =>
    le_trans (SzLim.exprMeas_le_exprSize _) (le_trans (hpol p hp) (hone p hp))
  have hPM : (inp.statics.map fun p => 12 * exprMeas p.toExpr + 4).foldr max 0 ≤ 12884901892 :=
    SzA.map_foldr_max_le _ _ _ (fun p hp => by have := hM p hp; omega)
  have hTM : inp.statics.foldr (fun p m => max (exprMeas p.toExpr) m) 0 ≤ 1073741824 :=
    (foldr_max_le _ _ _).2 hM
  have hA : schemaAtomMax s ≤ 1073741824 := le_trans (SzLim.schemaAtomMax_le_limits s) hsS
  have hSS : SchOk.schemaSize s ≤ 1073741824 := by rw [SzLim.schemaSize_eq_limits]; exact hsS
  -- The instruction bounds of the static policies.
  have hfull : fullCodeW s.environments inp.statics ≤ 15762598706282497 := by
    have h1 : (inp.statics.map fun p => (5 * exprNodes p.toExpr + 9) * copies s.environments p).sum ≤
        (inp.statics.map fun p => 14680064 * Limits.policySize p).sum := by
      apply SzN.sum_le_of_le
      intro p hp
      have h1 := SzLim.copies_le s.environments p
      have h2 := le_trans (SzLim.exprNodes_le_exprSize p.toExpr) (hpol p hp)
      have h3 := hpos p hp
      have h4 : (5 * exprNodes p.toExpr + 9) * copies s.environments p ≤
          (14 * Limits.policySize p) * 1048576 :=
        Nat.mul_le_mul (by omega) (le_trans h1 (by omega))
      generalize (5 * exprNodes p.toExpr + 9) * copies s.environments p = q at h4 ⊢
      omega
    rw [List.sum_map_mul_left] at h1
    have h2 : 14680064 * (inp.statics.map Limits.policySize).sum ≤ 15762598695796736 :=
      Nat.mul_le_mul_left 14680064 hsP
    unfold fullCodeW
    generalize (inp.statics.map fun p => (5 * exprNodes p.toExpr + 9) *
      copies s.environments p).sum = q at h1 ⊢
    generalize (inp.statics.map Limits.policySize).sum = r at h1 h2
    omega
  have hds : ∀ ps : Policies, ps.Sublist inp.statics → dsize ps ≤ 18253611008 := by
    intro ps hsub
    have h1 : dsize ps ≤ dsize inp.statics := by
      unfold dsize
      exact List.Sublist.sum_le_sum (hsub.map _) (fun _ _ => Nat.zero_le _)
    have h2 : dsize inp.statics ≤ (inp.statics.map fun p => 17 * Limits.policySize p).sum := by
      unfold dsize
      apply SzN.sum_le_of_le
      intro p hp
      have := le_trans (SzLim.exprNodes_le_exprSize p.toExpr) (hpol p hp)
      have := hpos p hp
      omega
    rw [List.sum_map_mul_left] at h2
    omega
  have hdecB : ∀ ps : Policies, ps.Sublist inp.statics →
      decCodeW s.environments ps ≤ 19140298427858945 := by
    intro ps hsub
    have h1 : decCodeW s.environments ps ≤ decCodeB s.environments.length ps := Nat.min_le_left _ _
    have h2 : s.environments.length * (dsize ps + 11) ≤ 19140298427858944 :=
      Nat.mul_le_mul hE (show dsize ps + 11 ≤ 18253611019 by have := hds ps hsub; omega)
    unfold decCodeB at h1
    generalize s.environments.length * (dsize ps + 11) = q at h1 h2
    omega
  have hdec := hdecB inp.statics (List.Sublist.refl _)
  have hforb := hdecB (forbidsOf inp.statics) (by unfold forbidsOf; exact List.filter_sublist)
  clear hdecB hds hpos hone hpol hM hsP
  have hblocks : inp.templates.foldr (fun p n => max (blockMeasUN s kind p.2) n) 0 ≤
      9223372036854775807 := (foldr_max_le _ _ _).2 (fun x hx =>
    SzN.blockMeasUN_le kind hE
      (le_trans (SzLim.templateSize_le_limits x.1 x.2)
        (by have h : Limits.templateSize (x.1, x.2) ≤ 1073741824 := hsT x hx; omega))
      (le_trans (SzLim.templateAtomMax_le_limits x.1 x.2) (hsT x hx)) hA)
  have hTS : inp.templates.foldr (fun p n => max (templateSize p.2) n) 0 ≤ 3221225472 :=
    (foldr_max_le _ _ _).2 (fun x hx =>
      le_trans (SzLim.templateSize_le_limits x.1 x.2)
        (by have h : Limits.templateSize (x.1, x.2) ≤ 1073741824 := hsT x hx; omega))
  have hty := SzN.typedMeasUN_le kind hE hN hD hPA hA hPM hfull hdec
  have hfo := SzN.forbidsMeasUN_le hE hN hD hPA hA hforb
  clear hsT hfull hdec hforb hPM
  have hset : setTplBound inp s ≤ 9223372036854775807 := by
    unfold setTplBound
    have : (if inp.templates = [] then 0 else SchOk.schemaSize s + 1) ≤ 1073741825 := by
      split <;> omega
    simp only [Nat.max_le]
    omega
  have hlt : linkTypesBoundN inp s ≤ 9223372036854775807 := by
    unfold linkTypesBoundN
    split
    · exact Nat.zero_le _
    · simp only [Nat.max_le]
      omega
  have htm : typingMeasL inp.statics s ≤ 9223372036854775807 :=
    Nat.max_le.2 ⟨by omega, by omega⟩
  unfold cedarcCompileMeasN
  cases kind <;> simp only [Nat.max_le] <;> omega

end CedarcProofs
