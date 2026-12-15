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

import KernelProofs.HeightsGen
import KernelProofs.HeightsReloc
import KernelProofs.HeightsVerify

/-!
# The heights of an assembled program

* `assembleProg_hw`: the instructions of `assembleProg nres c` (the assembler, then
  `dropNopJumps`) have a consistent height assignment from height 0 and nothing falls through
  past their end, for structured code `c` that never falls through (`Nf`), is stack-neutral
  (`Cht c 0 z`) and whose expressions have well-formed calls (`CodeAr`).
* `assembleProg_verifies`: `verify` accepts any Rust instructions that pair with them.
* `decisionCode_assembled`, `fullCode_assembled`: the generated code of the two paths satisfies
  the first two conditions (`HeightsGen.lean`), so only `CodeAr` is a hypothesis.
-/

open Cedarx Cedarc Cedarc.IR
open KernelProofs.HBlk KernelProofs.HAsm

namespace KernelProofs.HFinal

theorem nopAt_get {instrs : Array Instr} {p : Nat} (h : Steps.nopAt instrs p = true) :
    instrs.toList[p]? = some (Instr.jmp (p + 1)) := by
  unfold Steps.nopAt at h
  split at h
  · rename_i t ht
    simp only [beq_iff_eq] at h
    subst h
    simpa using ht
  · cases h

theorem nopAt_end {instrs : Array Instr} {p : Nat} (h : instrs.size ≤ p) :
    Steps.nopAt instrs p = false := by
  unfold Steps.nopAt
  rw [Array.getElem?_eq_none h]

theorem dropNopJumps_hw {cp : CompiledProg}
    (cl : Closed 0 cp.instrs.toList (0 + cp.instrs.size) (fun _ => False))
    (hw : Hw 0 cp.instrs.toList (some 0) none) :
    Closed 0 (Steps.dropNopJumps cp).instrs.toList (0 + (Steps.dropNopJumps cp).instrs.size)
      (fun _ => False) ∧ Hw 0 (Steps.dropNopJumps cp).instrs.toList (some 0) none := by
  have hr := Cedarc.OptPasses.dropNopJumps_reloc cp
  have hsz : (Steps.dropNopJumps cp).instrs.size =
      Cedarc.OptPasses.posMap (Steps.nopAt cp.instrs) cp.instrs.size := by
    have hge : ∀ p, cp.instrs.size ≤ p → (fun p => !Steps.nopAt cp.instrs p) p = true :=
      fun p hp => by simp [nopAt_end hp]
    simp only [Steps.dropNopJumps, Steps.deleteAt, List.size_toArray]
    exact keptList_length _ _ _
  refine HReloc.reloc_hw (del := Steps.nopAt cp.instrs) (n := cp.instrs.size) (by simp)
    (fun p hp => nopAt_end hp) (fun p hp => nopAt_get hp) (fun q hq => ?_)
    (by rw [Array.length_toList]; exact hsz) (by simpa using cl) hw
  have := hr.get q hq
  simpa [Array.getElem?_toList] using this

/-- **The instructions of an assembled program have consistent stack heights.** -/
theorem assembleProg_hw {nres : Nat} {c : Code} {cp : CompiledProg} (hA : CodeAr c)
    (hz : ∃ z, Cht c 0 z) (hN : Nf c) (h : assembleProg nres c = .ok cp) :
    Closed 0 cp.instrs.toList (0 + cp.instrs.size) (fun _ => False) ∧
      Hw 0 cp.instrs.toList (some 0) none := by
  obtain ⟨cp0, h0, rfl⟩ := Cedarc.OptPasses.assembleProg_inv h
  unfold assemble at h0
  obtain ⟨⟨lits, code⟩, h1, h2⟩ := Compiler.except_bind_ok_iff.1 h0
  simp only [Except.ok.injEq] at h2
  subst h2
  obtain ⟨cl, hw⟩ := asm_nf hA hz hN h1
  exact dropNopJumps_hw (by simpa using cl) (by simpa using hw)

theorem resolveHint_eq (ets : Cedar.Validation.EntitySchema) (i : Instr) :
    (∀ k, OkI (resolveHint ets i) k ↔ OkI i k) ∧ eff (resolveHint ets i) = eff i ∧
      ∀ pc, succs pc (resolveHint ets i) = succs pc i := by
  cases i with
  | getAttr a h =>
    cases h with
    | none => exact ⟨fun _ => Iff.rfl, rfl, fun _ => rfl⟩
    | pos _ => exact ⟨fun _ => Iff.rfl, rfl, fun _ => rfl⟩
    | ety t => exact ⟨fun _ => Iff.rfl, rfl, fun _ => rfl⟩
  | _ => exact ⟨fun _ => Iff.rfl, rfl, fun _ => rfl⟩

theorem hok_map {ets : Cedar.Validation.EntitySchema} {H : Nat → Option Nat} {base : Nat}
    {code : List Instr} (h : HOk H base code) : HOk H base (code.map (resolveHint ets)) := by
  intro idx i hi k hk
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 (by simpa using hi)
  obtain ⟨a, b, c⟩ := h idx j hj k hk
  obtain ⟨e1, e2, e3⟩ := resolveHint_eq ets j
  refine ⟨(e1 k).2 a, by rw [e2]; exact b, fun s hs => ?_⟩
  rw [e3] at hs
  rw [e2]; exact c s hs

theorem closed_map {ets : Cedar.Validation.EntitySchema} {base hi : Nat} {code : List Instr}
    (h : Closed base code hi (fun _ => False)) :
    Closed base (code.map (resolveHint ets)) hi (fun _ => False) := by
  intro idx i s hi' hs
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 (by simpa using hi')
  rw [(resolveHint_eq ets j).2.2] at hs
  exact h idx j s hj hs

/-- `resolveHints` changes the hints of `getAttr` only, so the heights stay. -/
theorem resolveHints_hw {ets : Cedar.Validation.EntitySchema} {cp : CompiledProg}
    (cl : Closed 0 cp.instrs.toList (0 + cp.instrs.size) (fun _ => False))
    (hw : Hw 0 cp.instrs.toList (some 0) none) :
    Closed 0 (resolveHints ets cp).instrs.toList (0 + (resolveHints ets cp).instrs.size)
      (fun _ => False) ∧ Hw 0 (resolveHints ets cp).instrs.toList (some 0) none := by
  have e : (resolveHints ets cp).instrs.toList = cp.instrs.toList.map (resolveHint ets) := by
    simp [resolveHints]
  have es : (resolveHints ets cp).instrs.size = cp.instrs.size := by simp [resolveHints]
  rw [e, es]
  refine ⟨?_, ?_⟩
  · have := closed_map (ets := ets) cl
    simpa using this
  · obtain ⟨H, h1, h2, h3⟩ := hw
    exact ⟨H, h1, by simpa using h2, hok_map h3⟩

/-- The program of the decision path: the instructions that `compileProg` packs. -/
theorem decisionCode_assembled {envs : List Cedar.Validation.TypeEnv} {ps : Cedar.Spec.Policies}
    {ms : List Merged.MTypedExpr} {nres : Nat} {cp : CompiledProg} {ets : Cedar.Validation.EntitySchema}
    (hA : CodeAr (Steps.decisionCode envs ps ms))
    (h : assembleProg nres (Steps.decisionCode envs ps ms) = .ok cp) :
    Closed 0 (resolveHints ets cp).instrs.toList (0 + (resolveHints ets cp).instrs.size)
      (fun _ => False) ∧ Hw 0 (resolveHints ets cp).instrs.toList (some 0) none := by
  obtain ⟨c1, c2⟩ := HGen.decisionCode_cht_nf envs ps ms
  obtain ⟨cl, hw⟩ := assembleProg_hw hA ⟨0, c1⟩ c2 h
  exact resolveHints_hw cl hw

/-- The program of the full path. -/
theorem fullCode_assembled {envs : List Cedar.Validation.TypeEnv} {mode : FullPath.Mode}
    {ps : Cedar.Spec.Policies} {ms : List Merged.MTypedExpr} {nres : Nat} {cp : CompiledProg}
    {ets : Cedar.Validation.EntitySchema} (hA : CodeAr (Steps.fullCode envs mode ps ms))
    (h : assembleProg nres (Steps.fullCode envs mode ps ms) = .ok cp) :
    Closed 0 (resolveHints ets cp).instrs.toList (0 + (resolveHints ets cp).instrs.size)
      (fun _ => False) ∧ Hw 0 (resolveHints ets cp).instrs.toList (some 0) none := by
  obtain ⟨c1, c2⟩ := HGen.fullCode_cht_nf envs mode ps ms
  obtain ⟨cl, hw⟩ := assembleProg_hw hA ⟨0, c1⟩ c2 h
  exact resolveHints_hw cl hw

/-- The block of a template of a full set, or the programs of a decision set with templates
    (`DecisionPath.codeOf`). -/
theorem decisionCodeOf_assembled {envs : List Cedar.Validation.TypeEnv}
    {pm : List (Cedar.Spec.Policy × Merged.MTypedExpr)} {nres : Nat} {cp : CompiledProg}
    {ets : Cedar.Validation.EntitySchema} (hA : CodeAr (DecisionPath.codeOf envs pm))
    (h : assembleProg nres (DecisionPath.codeOf envs pm) = .ok cp) :
    Closed 0 (resolveHints ets cp).instrs.toList (0 + (resolveHints ets cp).instrs.size)
      (fun _ => False) ∧ Hw 0 (resolveHints ets cp).instrs.toList (some 0) none := by
  obtain ⟨c1, c2⟩ := HGen.decisionCodeOfItems_cht_nf envs (Pass.index 0 pm)
  obtain ⟨cl, hw⟩ := assembleProg_hw hA ⟨0, c1⟩ c2 h
  exact resolveHints_hw cl hw

theorem fullCodeOf_assembled {envs : List Cedar.Validation.TypeEnv} {mode : FullPath.Mode}
    {pm : List (Cedar.Spec.Policy × Merged.MTypedExpr)} {nres : Nat} {cp : CompiledProg}
    {ets : Cedar.Validation.EntitySchema} (hA : CodeAr (FullPath.codeOf envs mode pm))
    (h : assembleProg nres (FullPath.codeOf envs mode pm) = .ok cp) :
    Closed 0 (resolveHints ets cp).instrs.toList (0 + (resolveHints ets cp).instrs.size)
      (fun _ => False) ∧ Hw 0 (resolveHints ets cp).instrs.toList (some 0) none := by
  obtain ⟨c1, c2⟩ := HGen.fullCodeOf_cht_nf envs mode pm
  obtain ⟨cl, hw⟩ := assembleProg_hw hA ⟨0, c1⟩ c2 h
  exact resolveHints_hw cl hw

end KernelProofs.HFinal
