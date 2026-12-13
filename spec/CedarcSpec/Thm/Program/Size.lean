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

/-
  CedarcSpec.Thm.Program.Size — the number of instructions the assembler
  emits for structured code (`Exec/Assemble.lean`): at most `bound c`
  (`asm_length`, `assemble_length`), the bound of the code of each expression
  (`Thm/Compiler/Size.lean`) plus at most four instructions per node of `c`.
  The table of a `jmpAct` is counted as one instruction. The level 4 steps (`Steps.progCode`)
  only delete instructions (`progCode_size`).
-/
module

public import CedarcSpec.Exec.Assemble
public import CedarcSpec.Thm.Compiler.Size
public import CedarcSpec.Exec.Steps
import all CedarcSpec.Exec.Steps
import all CedarcSpec.Exec.Assemble

namespace Cedarc.IR

open Cedarx
open Cedar.Spec
open Cedarc.Compiler

/-- The bound on the instructions of `c`. -/
@[expose] public def bound : Code → Nat
  | .expr m => 5 * mnodes m
  | .actionEq _ => 3
  | .uidIn _ _ t e => bound t + bound e + 2
  | .typeIs _ _ t e => bound t + bound e + 4
  | .lit _ | .pick _ | .setRes _ | .setErr _ | .halt => 1
  | .seq x y => bound x + bound y
  | .cond t e => bound t + bound e + 2
  | .guard m t => 5 * mnodes m + bound t + 1
  | .handle x h => bound x + bound h + 3
  | .skip => 0

theorem withHead_length (lits : Array Lit) (c : Code) (tbl : List (Nat × Nat)) (d : Nat)
    (body : List Instr) : (withHead lits c tbl d body).length = body.length + headLen c := by
  cases c <;> simp [withHead, headLen]

/-- The body of `c` and its head have at most `bound c` instructions. -/
public theorem asmX_length :
    ∀ (c : Code) {lits : Array Lit} {b : Nat} {lits' : Array Lit} {tbl : List (Nat × Nat)}
      {d : Nat} {body : List Instr},
      asmX lits b c = .ok (lits', tbl, d, body) → body.length + headLen c ≤ bound c
  | .expr m, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    have := compileExpr_length h₁
    simp only [headLen, bound]; omega
  | .actionEq uid, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    simp [headLen, bound]
  | .lit _, _, _, _, _, _, _, h | .pick _, _, _, _, _, _, _, h | .setRes _, _, _, _, _, _, _, h
  | .setErr _, _, _, _, _, _, _, h | .halt, _, _, _, _, _, _, h | .skip, _, _, _, _, _, _, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h; simp [headLen, bound]
  | .seq x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    have := asmX_length x h₁; have := asmX_length y h₂
    simp only [List.length_append, withHead_length, bound]
    have : headLen (x.seq y) = 0 := rfl
    omega
  | .guard m t, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, tt, td, tb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    have := compileExpr_length h₁
    have := asmX_length t h₂
    simp only [List.length_append, List.length_cons, List.length_nil, withHead_length, bound]
    have : headLen (Code.guard m t) = 0 := rfl
    omega
  | .cond x y, lits, b, lits', tbl, d, body, h | .handle x y, lits, b, lits', tbl, d, body, h
  | .typeIs _ _ x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    have := asmX_length x h₁; have := asmX_length y h₂
    simp only [List.length_append, List.length_cons, List.length_nil, withHead_length, bound]
    first | omega | (simp only [headLen] at *; omega)
  | .uidIn v us t e, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    by_cases hj : (headVar e == some v) = true
    · simp only [hj, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, -, rfl⟩ := h
      have := asmX_length t h₁; have := asmX_length e h₂
      simp only [List.length_append, List.length_cons, List.length_nil, withHead_length, bound]
      first | omega | (simp only [headLen] at *; omega)
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, -, rfl⟩ := h
      have := asmX_length t h₁; have := asmX_length e h₂
      simp only [List.length_append, List.length_cons, List.length_nil, withHead_length, bound]
      first | omega | (simp only [headLen] at *; omega)

/-- The code of `c` has at most `bound c` instructions. -/
public theorem asm_length (c : Code) {lits : Array Lit} {base : Nat} {lits' : Array Lit}
    {code : List Instr} (h : asm lits base c = .ok (lits', code)) : code.length ≤ bound c := by
  simp only [asm] at h
  obtain ⟨⟨l, tbl, d, body⟩, h₁, h⟩ := except_bind_ok_iff.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  rw [withHead_length]
  exact asmX_length c h₁

/-- The program assembled from `c` has at most `bound c` instructions. -/
public theorem assemble_length {c : Code} {nres : Nat} {cp : CompiledProg}
    (h : assemble nres c = .ok cp) : cp.instrs.size ≤ bound c := by
  simp only [assemble] at h
  obtain ⟨⟨l, code⟩, h₁, h⟩ := except_bind_ok_iff.1 h
  simp only [Except.ok.injEq] at h
  subst h
  simpa using asm_length c h₁

/-! ### The level 4 steps -/

public theorem keptList_succ {β : Type} (keep : Nat → Bool) (h : Nat → β) (n : Nat) :
    Steps.keptList keep h (n + 1) = Steps.keptList keep h n ++ (if keep n then [h n] else []) := by
  unfold Steps.keptList
  rw [List.range_succ, List.filterMap_append]
  by_cases hk : keep n = true <;> simp [hk]

public theorem keptList_length {β : Type} (keep : Nat → Bool) (h : Nat → β) :
    ∀ n, (Steps.keptList keep h n).length = Steps.cnt keep n
  | 0 => rfl
  | n + 1 => by
    rw [keptList_succ, List.length_append, keptList_length keep h n]
    cases hk : keep n <;> simp [Steps.cnt, hk]

public theorem cnt_le (keep : Nat → Bool) : ∀ n, Steps.cnt keep n ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by have := cnt_le keep n; simp only [Steps.cnt]; split <;> omega

/-- Deleting positions does not add instructions. -/
public theorem deleteAt_size (del : Nat → Bool) (c : CompiledProg) :
    (Steps.deleteAt del c).instrs.size ≤ c.instrs.size := by
  simp only [Steps.deleteAt, List.size_toArray, keptList_length]
  exact cnt_le _ _

public theorem progCode_size (c : CompiledProg) : (Steps.progCode c).instrs.size ≤ c.instrs.size :=
  deleteAt_size _ c

end Cedarc.IR
