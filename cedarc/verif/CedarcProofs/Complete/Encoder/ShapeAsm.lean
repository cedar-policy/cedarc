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
import CedarcProofs.Complete.Encoder.ShapeExpr
import CedarcProofs.Complete.Encoder.LeanSet

/-!
# Shape of the programs of the Lean program compiler

The program that the Lean `compileProg` returns on structured code with no `uidIn` on the context
has the shape the Lean writer accepts (`compileProg_shape`): the assembler emits a `jmpAct` only for
a `uidIn`, on its variable, and the expression compiler emits neither a `jmpAct` nor a `raise` of a
CST error (`compileExpr_instrOk`); the level 4 steps, the hints and the packing keep both facts.
-/

namespace CedarcProofs
open Cedar.Spec Cedarx Cedarx.Packed Cedarc.IR
open Cedarc.Compiler (except_bind_ok_iff)

/-- Checks that structured code has no `uidIn` on the context. -/
def Code.noCtx : Code → Bool
  | .uidIn v _ t e => decide (v ≠ .context) && Code.noCtx t && Code.noCtx e
  | .typeIs _ _ t e => Code.noCtx t && Code.noCtx e
  | .seq a b => Code.noCtx a && Code.noCtx b
  | .cond a b => Code.noCtx a && Code.noCtx b
  | .handle a b => Code.noCtx a && Code.noCtx b
  | .guard _ t => Code.noCtx t
  | _ => true

theorem withHead_instrOk {lits : Array Lit} {c : Code} (hc : Code.noCtx c = true)
    {tbl : List (Nat × Nat)} {d : Nat} {body : List Instr} (hb : body.all instrOk = true) :
    (withHead lits c tbl d body).all instrOk = true := by
  cases c with
  | uidIn v us t e =>
    simp only [Code.noCtx, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [withHead, List.all_cons, hb, Bool.and_true]
    cases v <;> first | rfl | exact absurd rfl hc.1.1
  | _ => exact hb

theorem asmX_instrOk :
    ∀ (c : Code) {lits : Array Lit} {b : Nat} {lits' : Array Lit} {tbl : List (Nat × Nat)}
      {d : Nat} {body : List Instr}, Code.noCtx c = true →
      asmX lits b c = .ok (lits', tbl, d, body) → body.all instrOk = true
  | .expr m, lits, b, lits', tbl, d, body, _, h => by
    simp only [asmX] at h
    obtain ⟨⟨l, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    exact compileExpr_instrOk h₁
  | .actionEq uid, lits, b, lits', tbl, d, body, _, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    rfl
  | .lit _, _, _, _, _, _, _, _, h | .pick _, _, _, _, _, _, _, _, h
  | .setRes _, _, _, _, _, _, _, _, h | .setErr _, _, _, _, _, _, _, _, h
  | .halt, _, _, _, _, _, _, _, h | .skip, _, _, _, _, _, _, _, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h; rfl
  | .seq x y, lits, b, lits', tbl, d, body, hc, h => by
    simp only [Code.noCtx, Bool.and_eq_true] at hc
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    simp only [List.all_append, withHead_instrOk hc.1 (asmX_instrOk x hc.1 h₁),
      withHead_instrOk hc.2 (asmX_instrOk y hc.2 h₂), Bool.and_self]
  | .cond t e, lits, b, lits', tbl, d, body, hc, h => by
    simp only [Code.noCtx, Bool.and_eq_true] at hc
    simp only [asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    simp only [List.all_append, withHead_instrOk hc.1 (asmX_instrOk t hc.1 h₁),
      withHead_instrOk hc.2 (asmX_instrOk e hc.2 h₂), Bool.and_true]; rfl
  | .handle x hh, lits, b, lits', tbl, d, body, hc, h => by
    simp only [Code.noCtx, Bool.and_eq_true] at hc
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, ht, hd, hb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    simp only [List.all_append, withHead_instrOk hc.1 (asmX_instrOk x hc.1 h₁),
      withHead_instrOk hc.2 (asmX_instrOk hh hc.2 h₂), Bool.and_true]; rfl
  | .guard m t, lits, b, lits', tbl, d, body, hc, h => by
    simp only [Code.noCtx] at hc
    simp only [asmX] at h
    obtain ⟨⟨l₀, ci⟩, h₀, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    simp only [List.all_append, compileExpr_instrOk h₀, withHead_instrOk hc (asmX_instrOk t hc h₁),
      Bool.and_true, Bool.true_and]; rfl
  | .typeIs v ety t e, lits, b, lits', tbl, d, body, hc, h => by
    simp only [Code.noCtx, Bool.and_eq_true] at hc
    simp only [asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    simp only [List.all_append, withHead_instrOk hc.1 (asmX_instrOk t hc.1 h₁),
      withHead_instrOk hc.2 (asmX_instrOk e hc.2 h₂), Bool.and_true]; rfl
  | .uidIn v us t e, lits, b, lits', tbl, d, body, hc, h => by
    simp only [Code.noCtx, Bool.and_eq_true] at hc
    simp only [asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    have p₁ := withHead_instrOk (lits := l₁) (tbl := tt) (d := td) hc.1.2 (asmX_instrOk t hc.1.2 h₁)
    generalize withHead l₁ t tt td tb = ti at p₁ h
    by_cases hj : (headVar e == some v) = true
    · simp only [hj, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, -, rfl⟩ := h
      simp only [List.all_append, p₁, asmX_instrOk e hc.2 h₂, Bool.and_true, Bool.true_and]; rfl
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, -, rfl⟩ := h
      simp only [List.all_append, p₁, withHead_instrOk hc.2 (asmX_instrOk e hc.2 h₂),
        Bool.and_true, Bool.true_and]; rfl

/-- Every instruction of the program that `assemble` returns on code with no `uidIn` on the
    context is accepted by `instrOk`. -/
theorem assemble_instrOk {c : Code} (hc : Code.noCtx c = true) {nres : Nat} {cp : CompiledProg}
    (h : assemble nres c = .ok cp) : cp.instrs.toList.all instrOk = true := by
  simp only [assemble, asm] at h
  obtain ⟨⟨l, code⟩, h₁, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨⟨l', tbl, d, body⟩, h₀, h₁⟩ := except_bind_ok_iff.1 h₁
  simp only [Except.ok.injEq, Prod.mk.injEq] at h₁ h
  obtain ⟨-, rfl⟩ := h₁
  subst h
  simpa using withHead_instrOk hc (asmX_instrOk c hc h₀)

theorem remapInstr_instrOk (f : Nat → Nat) (i : Instr) :
    instrOk (Cedarc.Steps.remapInstr f i) = instrOk i := by
  cases i
  case jmpAct v _ _ => cases v <;> rfl
  all_goals rfl

theorem progCode_instrOk {cp : CompiledProg} (h : cp.instrs.toList.all instrOk = true) :
    (Cedarc.Steps.progCode cp).instrs.toList.all instrOk = true := by
  simp only [Cedarc.Steps.progCode, Cedarc.Steps.dropNopJumps, Cedarc.Steps.deleteAt,
    Cedarc.Steps.keptList, List.toList_toArray, List.all_eq_true, List.mem_filterMap,
    List.mem_range] at h ⊢
  rintro i ⟨p, hp, hi⟩
  split at hi
  · cases hi
    rw [remapInstr_instrOk]
    exact h _ (by simp)
  · cases hi

theorem resolveHint_instrOk (ets : Cedar.Validation.EntitySchema) (i : Instr) :
    instrOk (Cedarc.resolveHint ets i) = instrOk i := by
  unfold Cedarc.resolveHint; split <;> rfl

theorem toPInstr_shape (r : Array Ref) {i : Instr} (h : instrOk i = true) :
    InstrShape (toPInstr r i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    cases i <;> simp only [toPInstr, reduceCtorEq] at he
    case ext f => cases f <;> simp only [reduceCtorEq] at he
    case raise e' => cases he; exact h
  · intro tbl d he
    cases i <;> simp only [toPInstr, reduceCtorEq] at he
    case ext f => cases f <;> simp only [reduceCtorEq] at he
    case jmpAct v tbl' d' =>
      simp only [PInstr.jmpact.injEq] at he
      obtain ⟨rfl, -, -⟩ := he
      simp [instrOk] at h
  · intro a g he
    cases i <;> simp only [toPInstr, reduceCtorEq] at he
    case ext f => cases f <;> simp only [reduceCtorEq] at he
    case getAttr a' h' =>
      simp only [PInstr.getatr.injEq] at he
      obtain ⟨-, rfl⟩ := he
      unfold AttrHint.word; split <;> (try split) <;> omega

/-- **Shape of a compiled program.** For every entity schema `ets`, number of result slots
    `nres` and structured code `c` with no `uidIn` on the context, if `compileProg ets nres c`
    returns the packed program `p`, then every instruction of `p` has the shape the Lean writer
    accepts. -/
theorem compileProg_shape {ets : Cedar.Validation.EntitySchema} {nres : Nat} {c : Code}
    (hc : Code.noCtx c = true) {p : PProg} (h : Cedarc.compileProg ets nres c = .ok p) :
    ProgShape p := by
  simp only [Cedarc.compileProg, Cedarc.assembleProg] at h
  obtain ⟨cp, h₁, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨cp₀, h₀, h₁⟩ := except_bind_ok_iff.1 h₁
  simp only [Except.ok.injEq] at h₁ h
  subst h₁; subst h
  have hp := progCode_instrOk (assemble_instrOk hc h₀)
  intro i hi
  simp only [toPackedProg, Cedarc.resolveHints, Array.toList_map, List.mem_map] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  obtain ⟨k, hk, rfl⟩ := hj
  apply toPInstr_shape
  rw [resolveHint_instrOk]
  exact List.all_eq_true.1 hp k hk

end CedarcProofs
