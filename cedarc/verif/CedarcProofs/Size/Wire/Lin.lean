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
import CedarcProofs.Size.AsmMeas
import CedarcProofs.Size.Wire.Dup

/-!
# The atoms of a code without the tables of the `jmpAct` instructions

A bound of the wire measure of a program by `I * instrWire K`, where `I` is the number of
instructions and `K` the atom measure `codeAtomMax c` of the code, is cubic in `I`:
`codeAtomMax c` contains the uid count of every `uidIn` node, because the table of the `jmpAct` of a `uidIn`
chain has one entry per uid of the chain, so `K` grows with the number of instructions.

This module separates the tables of the `jmpAct` instructions from the other atoms. We define
the atom measure `codeAtomL c`, which is `codeAtomMax c` without the uid counts, the atom
measure `instrAtomL i` of an instruction, which is `instrAtomMax i` except that it is `0` on a
`jmpAct`, and the table length `jmpLen i` of a `jmpAct`. We prove that the assembled code of `c`
has instructions of atoms at most `codeAtomL c`, literals of atoms at most `codeAtomL c`, and
tables whose lengths sum to at most `uidCount c + codeAtomL c * n`, where `n` is the number of
instructions (`asm_L`). `Size/Wire/Pay.lean` uses these bounds for a wire bound that is linear in
the number of instructions.
-/

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarx Cedarx.Packed
open Cedarc Cedarc.IR
open Cedarc.Compiler (except_bind_ok_iff)

namespace CedarcProofs
namespace SzL
open SzA

/-! ### Measures -/

/-- Returns the atom measure of the IR code `c` without the tables of its `uidIn` chains: the
    largest `mAtomMax` of its `expr` and `guard` expressions, `uidAtom` of the uids of its
    `actionEq` and `uidIn` nodes, and `tyAtom` of the entity types of its `typeIs` nodes; 0 when
    it has none. -/
def codeAtomL : Code → Nat
  | .expr m => mAtomMax m
  | .actionEq u => uidAtom u
  | .uidIn _ us t e =>
    max (us.foldr (fun u n => max (uidAtom u) n) 0) (max (codeAtomL t) (codeAtomL e))
  | .typeIs _ ety t e => max (tyAtom ety) (max (codeAtomL t) (codeAtomL e))
  | .cond t e | .seq t e | .handle t e => max (codeAtomL t) (codeAtomL e)
  | .guard m t => max (mAtomMax m) (codeAtomL t)
  | _ => 0

/-- Returns the length of the table of a `jmpAct` instruction, and 0 for the other
    instructions. -/
def jmpLen : Instr → Nat
  | .jmpAct _ tbl _ => tbl.length
  | _ => 0

/-- Returns the atom measure `instrAtomMax i` of the instruction `i` without the length of the
    table of a `jmpAct`. -/
def instrAtomL (i : Instr) : Nat := instrAtomMax i - jmpLen i

/-- Returns the sum of the table lengths `jmpLen` of the instructions of `l`. -/
def jsum (l : List Instr) : Nat := (l.map jmpLen).sum

theorem jmpLen_le (i : Instr) : jmpLen i ≤ instrAtomMax i := by
  cases i <;> simp [jmpLen, instrAtomMax]

theorem instrAtomL_le (i : Instr) : instrAtomL i ≤ instrAtomMax i := by
  unfold instrAtomL; omega

theorem jsum_nil : jsum [] = 0 := rfl

theorem jsum_cons (i : Instr) (l : List Instr) : jsum (i :: l) = jmpLen i + jsum l := by
  simp [jsum]

theorem jsum_append (l l' : List Instr) : jsum (l ++ l') = jsum l + jsum l' := by
  simp [jsum]

/-- For every list `l` of instructions that satisfy `InsOk A N`, the sum of the table lengths of
    `l` is at most `A * l.length`, and every instruction of `l` has `instrAtomL` at most `A`. -/
theorem jsum_le_ins {A N : Nat} : ∀ {l : List Instr}, (∀ i ∈ l, InsOk A N i) →
    jsum l ≤ A * l.length ∧ ∀ i ∈ l, instrAtomL i ≤ A
  | [], _ => by simp [jsum]
  | i :: l, h => by
    have h1 := (h i (by simp)).1
    have h2 := jsum_le_ins (l := l) (fun j hj => h j (by simp [hj]))
    have h3 := jmpLen_le i
    have h4 := instrAtomL_le i
    refine ⟨?_, fun j hj => ?_⟩
    · rw [jsum_cons, List.length_cons, Nat.mul_succ]; omega
    · simp only [List.mem_cons] at hj
      rcases hj with rfl | hj
      · omega
      · exact h2.2 j hj

/-! ### The assembler -/

/-- States the invariant of `asmX lits b c = .ok (lits', tbl, d, body)` with atom bound `A`: the
    instructions of `body` have `instrAtomL` at most `A`, the table lengths of `body` plus the
    length of `tbl` are at most `uidCount c + A * body.length`, and `lits'` extends `lits` by
    at most `body.length + uidCount c` literals, each with atoms at most `A`. -/
def XL (A : Nat) (c : Code) (lits lits' : Array Lit) (tbl : List (Nat × Nat))
    (body : List Instr) : Prop :=
  (∀ i ∈ body, instrAtomL i ≤ A) ∧ jsum body + tbl.length ≤ uidCount c + A * body.length ∧
    LitsOk A lits lits' (body.length + uidCount c)

theorem XL.mono {A A' : Nat} {c : Code} {lits lits' : Array Lit} {tbl : List (Nat × Nat)}
    {body : List Instr} (h : XL A c lits lits' tbl body) (hA : A ≤ A') :
    XL A' c lits lits' tbl body := by
  obtain ⟨p, q, r⟩ := h
  have := Nat.mul_le_mul_right body.length hA
  exact ⟨fun i hi => le_trans (p i hi) hA, by omega, r.mono hA (Nat.le_refl _)⟩

/-- For the body of `c` with the invariant `XL A`, every instruction of
    `withHead lits₀ c tbl d body` has `instrAtomL` at most `A`, and its table lengths sum to at
    most `uidCount c + A * body.length`. -/
theorem withHead_L {A : Nat} {c : Code} {lits lits' lits₀ : Array Lit}
    {tbl : List (Nat × Nat)} {d : Nat} {body : List Instr} (h : XL A c lits lits' tbl body) :
    (∀ i ∈ withHead lits₀ c tbl d body, instrAtomL i ≤ A) ∧
      jsum (withHead lits₀ c tbl d body) ≤ uidCount c + A * body.length := by
  obtain ⟨p, q, -⟩ := h
  cases c with
  | uidIn v us t e =>
    have := (canonTbl_sub lits₀ tbl).1
    simp only [withHead, List.mem_cons, jsum_cons, jmpLen]
    refine ⟨fun i hi => ?_, by omega⟩
    rcases hi with rfl | hi
    · simp [instrAtomL, jmpLen, instrAtomMax]
    · exact p i hi
  | _ => simp only [withHead]; exact ⟨p, by omega⟩

theorem uidIn_atoms (v : Var) (us : List EntityUID) (t e : Code) :
    (∀ u ∈ us, uidAtom u ≤ codeAtomL (.uidIn v us t e)) ∧
      codeAtomL t ≤ codeAtomL (.uidIn v us t e) ∧ codeAtomL e ≤ codeAtomL (.uidIn v us t e) := by
  simp only [codeAtomL]
  refine ⟨fun u hu => ?_, by omega, by omega⟩
  have := le_foldr_max_of_mem uidAtom hu
  omega

/-- For every successful `asmX lits b c = .ok (lits', tbl, d, body)`, the invariant
    `XL (codeAtomL c) c lits lits' tbl body` holds. -/
theorem asmX_L :
    ∀ (c : Code) {lits : Array Lit} {b : Nat} {lits' : Array Lit} {tbl : List (Nat × Nat)}
      {d : Nat} {body : List Instr},
      asmX lits b c = .ok (lits', tbl, d, body) → XL (codeAtomL c) c lits lits' tbl body
  | .expr m, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨p, q⟩ := compileAtL_inv (ctx := []) h₁
    have pj := jsum_le_ins p
    refine ⟨pj.2, ?_, by simpa [uidCount, codeAtomL] using q⟩
    simp only [codeAtomL, uidCount, List.length_nil]; omega
  | .actionEq u, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨?_, by simp [jsum, jmpLen], ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro i (rfl | rfl | rfl) <;> simp [instrAtomL, instrAtomMax, jmpLen]
    · exact (internLitL_litsOk lits (.uid u) (by simp [litAtomMax, codeAtomL])).mono
        (Nat.le_refl _) (by simp [uidCount])
  | .lit _, lits, b, lits', tbl, d, body, h | .pick _, lits, b, lits', tbl, d, body, h
  | .setRes _, lits, b, lits', tbl, d, body, h | .setErr _, lits, b, lits', tbl, d, body, h
  | .halt, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨?_, by simp [jsum, jmpLen], LitsOk.refl _ _ _⟩
    simp only [List.mem_singleton, forall_eq]; simp [instrAtomL, instrAtomMax, jmpLen]
  | .skip, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨by simp, by simp [jsum], LitsOk.refl _ _ _⟩
  | .seq x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc : codeAtomL x ≤ codeAtomL (.seq x y) ∧ codeAtomL y ≤ codeAtomL (.seq x y) := by
      simp only [codeAtomL]; omega
    have r₁ := (asmX_L x h₁).mono hc.1
    have r₂ := (asmX_L y h₂).mono hc.2
    have w₁ := withHead_L (lits₀ := l₁) (d := xd) r₁
    have w₂ := withHead_L (lits₀ := l₂) (d := yd) r₂
    have hl := r₁.2.2.trans r₂.2.2
    refine ⟨fun i hi => ?_, ?_, hl.mono (Nat.le_refl _) ?_⟩
    · simp only [List.mem_append] at hi
      rcases hi with hi | hi
      · exact w₁.1 i hi
      · exact w₂.1 i hi
    · have := w₁.2; have := w₂.2
      simp only [jsum_append, List.length_append, withHead_len, uidCount, List.length_nil,
        Nat.mul_add]
      omega
    · simp only [List.length_append, withHead_len, uidCount]; omega
  | .guard m t, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, tt, td, tb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc : mAtomMax m ≤ codeAtomL (.guard m t) ∧ codeAtomL t ≤ codeAtomL (.guard m t) := by
      simp only [codeAtomL]; omega
    obtain ⟨p, q⟩ := compileAtL_inv (ctx := []) h₁
    have pj := jsum_le_ins p
    have r₂ := (asmX_L t h₂).mono hc.2
    have w₂ := withHead_L (lits₀ := l₂) (d := td) r₂
    have hl := (q.mono hc.1 (Nat.le_refl _)).trans r₂.2.2
    refine ⟨fun i hi => ?_, ?_, hl.mono (Nat.le_refl _) ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with (hi | rfl) | hi
      · exact le_trans (pj.2 i hi) hc.1
      · simp [instrAtomL, instrAtomMax, jmpLen]
      · exact w₂.1 i hi
    · have := w₂.2; have := pj.1; have := Nat.mul_le_mul_right ci.length hc.1
      simp only [jsum_append, jsum_cons, jsum_nil, jmpLen, List.length_append,
        List.length_singleton, withHead_len, uidCount, List.length_nil, Nat.mul_add, Nat.mul_one]
      omega
    · simp only [List.length_append, List.length_singleton, withHead_len, uidCount]; omega
  | .cond x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc : codeAtomL x ≤ codeAtomL (.cond x y) ∧ codeAtomL y ≤ codeAtomL (.cond x y) := by
      simp only [codeAtomL]; omega
    have r₁ := (asmX_L x h₁).mono hc.1
    have r₂ := (asmX_L y h₂).mono hc.2
    have w₁ := withHead_L (lits₀ := l₁) (d := xd) r₁
    have w₂ := withHead_L (lits₀ := l₂) (d := yd) r₂
    have hl := r₁.2.2.trans r₂.2.2
    refine ⟨fun i hi => ?_, ?_, hl.mono (Nat.le_refl _) ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with ((rfl | hi) | rfl) | hi
      · simp [instrAtomL, instrAtomMax, jmpLen]
      · exact w₁.1 i hi
      · simp [instrAtomL, instrAtomMax, jmpLen]
      · exact w₂.1 i hi
    · have := w₁.2; have := w₂.2
      simp only [jsum_append, jsum_cons, jsum_nil, jmpLen, List.length_append,
        List.length_singleton, withHead_len, uidCount, List.length_nil, Nat.mul_add, Nat.mul_one]
      omega
    · simp only [List.length_append, List.length_singleton, withHead_len, uidCount]; omega
  | .handle x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc : codeAtomL x ≤ codeAtomL (.handle x y) ∧ codeAtomL y ≤ codeAtomL (.handle x y) := by
      simp only [codeAtomL]; omega
    have r₁ := (asmX_L x h₁).mono hc.1
    have r₂ := (asmX_L y h₂).mono hc.2
    have w₁ := withHead_L (lits₀ := l₁) (d := xd) r₁
    have w₂ := withHead_L (lits₀ := l₂) (d := yd) r₂
    have hl := r₁.2.2.trans r₂.2.2
    refine ⟨fun i hi => ?_, ?_, hl.mono (Nat.le_refl _) ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with ((rfl | hi) | (rfl | rfl)) | hi
      · simp [instrAtomL, instrAtomMax, jmpLen]
      · exact w₁.1 i hi
      · simp [instrAtomL, instrAtomMax, jmpLen]
      · simp [instrAtomL, instrAtomMax, jmpLen]
      · exact w₂.1 i hi
    · have := w₁.2; have := w₂.2
      simp only [jsum_append, jsum_cons, jsum_nil, jmpLen, List.length_append,
        List.length_cons, withHead_len, uidCount, List.length_nil, Nat.mul_add, Nat.mul_one]
      omega
    · simp only [List.length_append, List.length_cons, List.length_nil, withHead_len, uidCount]
      omega
  | .typeIs v ety x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc : tyAtom ety ≤ codeAtomL (.typeIs v ety x y) ∧
        codeAtomL x ≤ codeAtomL (.typeIs v ety x y) ∧
        codeAtomL y ≤ codeAtomL (.typeIs v ety x y) := by
      simp only [codeAtomL]; omega
    have r₁ := (asmX_L x h₁).mono hc.2.1
    have r₂ := (asmX_L y h₂).mono hc.2.2
    have w₁ := withHead_L (lits₀ := l₁) (d := xd) r₁
    have w₂ := withHead_L (lits₀ := l₂) (d := yd) r₂
    have hl := r₁.2.2.trans r₂.2.2
    refine ⟨fun i hi => ?_, ?_, hl.mono (Nat.le_refl _) ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with (((rfl | rfl | rfl) | hi) | rfl) | hi
      · simp [instrAtomL, instrAtomMax, jmpLen]
      · simpa [instrAtomL, instrAtomMax, jmpLen] using hc.1
      · simp [instrAtomL, instrAtomMax, jmpLen]
      · exact w₁.1 i hi
      · simp [instrAtomL, instrAtomMax, jmpLen]
      · exact w₂.1 i hi
    · have := w₁.2; have := w₂.2
      simp only [jsum_append, jsum_cons, jsum_nil, jmpLen, List.length_append,
        List.length_cons, withHead_len, uidCount, List.length_nil, Nat.mul_add, Nat.mul_one]
      omega
    · simp only [List.length_append, List.length_cons, List.length_nil, withHead_len, uidCount]
      omega
  | .uidIn v us t e, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    have hc := uidIn_atoms v us t e
    obtain ⟨hu₁, hu₂⟩ := internUids_inv (A := codeAtomL (.uidIn v us t e)) lits us hc.1
    have r₁ := (asmX_L t h₁).mono hc.2.1
    have w₁ := withHead_L (lits₀ := l₁) (d := td) r₁
    have hcnt : uidCount (.uidIn v us t e) = us.length + uidCount t + uidCount e := rfl
    by_cases hj : (headVar e == some v) = true
    · simp only [hj, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have r₂ := (asmX_L e h₂).mono hc.2.2
      have hl := (hu₂.trans r₁.2.2).trans r₂.2.2
      refine ⟨fun i hi => ?_, ?_, hl.mono (Nat.le_refl _) ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hi
        rcases hi with (hi | rfl) | hi
        · exact w₁.1 i hi
        · simp [instrAtomL, instrAtomMax, jmpLen]
        · exact r₂.1 i hi
      · have := w₁.2; have := r₂.2.1
        simp only [jsum_append, jsum_cons, jsum_nil, jmpLen, List.length_append,
          List.length_singleton, List.length_map, hu₁, withHead_len, hcnt, Nat.mul_add,
          Nat.mul_one]
        omega
      · simp only [List.length_append, List.length_singleton, withHead_len]; omega
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have r₂ := (asmX_L e h₂).mono hc.2.2
      have w₂ := withHead_L (lits₀ := l₂) (d := ed) r₂
      have hl := (hu₂.trans r₁.2.2).trans r₂.2.2
      refine ⟨fun i hi => ?_, ?_, hl.mono (Nat.le_refl _) ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hi
        rcases hi with (hi | rfl) | hi
        · exact w₁.1 i hi
        · simp [instrAtomL, instrAtomMax, jmpLen]
        · exact w₂.1 i hi
      · have := w₁.2; have := w₂.2
        simp only [jsum_append, jsum_cons, jsum_nil, jmpLen, List.length_append,
          List.length_singleton, List.length_map, hu₁, withHead_len, hcnt, Nat.mul_add,
          Nat.mul_one]
        omega
      · simp only [List.length_append, List.length_singleton, withHead_len]; omega

/-- **Atoms and tables of the assembled code.** For every successful
    `IR.asm lits base c = .ok (L, code)`, every instruction of `code` has `instrAtomL` at most
    `codeAtomL c`, the table lengths of `code` sum to at most
    `uidCount c + codeAtomL c * code.length`, and `L` extends `lits` by literals with atoms at
    most `codeAtomL c`. -/
theorem asm_L {c : Code} {lits : Array Lit} {base : Nat} {L : Array Lit} {code : List Instr}
    (h : IR.asm lits base c = .ok (L, code)) :
    (∀ i ∈ code, instrAtomL i ≤ codeAtomL c) ∧ jsum code ≤ uidCount c + codeAtomL c * code.length ∧
      LitsOk (codeAtomL c) lits L (code.length + uidCount c) := by
  simp only [IR.asm] at h
  obtain ⟨⟨l, tbl, d, body⟩, h₁, h⟩ := except_bind_ok_iff.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have r := asmX_L c h₁
  have w := withHead_L (lits₀ := l) (d := d) r
  have hlen := withHead_len l c tbl d body
  have := Nat.mul_le_mul_left (codeAtomL c) (show body.length ≤ (withHead l c tbl d body).length
    by omega)
  exact ⟨w.1, by omega, r.2.2.mono (Nat.le_refl _) (by omega)⟩

/-! ### The level 4 steps and the hints -/

theorem jmpLen_remap (f : Nat → Nat) (i : Instr) : jmpLen (Steps.remapInstr f i) = jmpLen i := by
  cases i <;> simp [Steps.remapInstr, jmpLen]

theorem jmpLen_resolve (ets : EntitySchema) (i : Instr) : jmpLen (resolveHint ets i) = jmpLen i := by
  unfold resolveHint; split <;> rfl

theorem instrAtomL_remap (f : Nat → Nat) (i : Instr) :
    instrAtomL (Steps.remapInstr f i) = instrAtomL i := by
  unfold instrAtomL; rw [SzW.instrAtomMax_remap, jmpLen_remap]

theorem instrAtomL_resolve (ets : EntitySchema) (i : Instr) :
    instrAtomL (resolveHint ets i) = instrAtomL i := by
  unfold instrAtomL; rw [SzW.instrAtomMax_resolve, jmpLen_resolve]

theorem jsum_filterMap (keep : Nat → Bool) (g : Nat → Instr) (f : Nat → Nat) :
    ∀ l : List Nat,
      jsum (l.filterMap fun p => if keep p then some (Steps.remapInstr f (g p)) else none) ≤
        (l.map fun p => jmpLen (g p)).sum
  | [] => by simp [jsum]
  | p :: l => by
    have := jsum_filterMap keep g f l
    by_cases hk : keep p = true
    · simp only [List.filterMap_cons, hk, ↓reduceIte, List.map_cons, List.sum_cons, jsum_cons,
        jmpLen_remap]
      omega
    · simp only [List.filterMap_cons, hk, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons]
      omega

theorem map_range_getD (a : Array Instr) :
    (List.range a.size).map (fun p => a.getD p default) = a.toList := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range, Array.getD_eq_getD_getElem?]
    simp only [List.length_map, List.length_range] at h1
    simp [h1]

/-- For every program `cp`, the table lengths of `Steps.progCode cp` sum to at most those of
    `cp`. -/
theorem jsum_progCode (cp : CompiledProg) :
    jsum (Steps.progCode cp).instrs.toList ≤ jsum cp.instrs.toList := by
  simp only [Steps.progCode, Steps.dropNopJumps, Steps.deleteAt, Steps.keptList,
    List.toList_toArray]
  refine le_trans (jsum_filterMap _ (fun p => cp.instrs.getD p default) _ _) (le_of_eq ?_)
  have := map_range_getD cp.instrs
  rw [← this]
  simp [jsum, Function.comp_def]

theorem jsum_resolve (ets : EntitySchema) (l : List Instr) :
    jsum (l.map (resolveHint ets)) = jsum l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, jsum_cons, jmpLen_resolve, ih]

/-! ### The wire measure of a program -/

/-- For every literal reference table `refs` and instruction `i`, the wire measure of the
    packed instruction `toPInstr refs i` is at most `instrWire (instrAtomL i) + 9 * jmpLen i`. -/
theorem wInstr_toP_L (refs : Array Ref) (i : Instr) :
    wInstr (toPInstr refs i) ≤ SzW.instrWire (instrAtomL i) + 9 * jmpLen i := by
  cases i with
  | jmpAct v tbl d =>
    have h := SzW.wInstr_toP_le refs (.jmpAct v tbl d)
    simp only [toPInstr, wInstr, wEnt, List.length_map] at h ⊢
    have e : (List.map (fun (_ : Ref × Nat) => 8) (List.map (fun x => (refs[x.1]!, x.2)) tbl)).sum
        = tbl.length * 8 := by
      rw [List.map_map]
      have h' : ∀ (l : List (Nat × Nat)),
          (List.map ((fun (_ : Ref × Nat) => 8) ∘ fun (x : Nat × Nat) => (refs[x.1]!, x.2)) l).sum
            = l.length * 8 := by
        intro l; induction l with
        | nil => rfl
        | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; simp; omega
      exact h' tbl
    rw [e]
    simp only [instrAtomL, jmpLen, instrAtomMax, Nat.sub_self, SzW.instrWire]
    omega
  | _ => exact Nat.le_add_right_of_le (SzW.wInstr_toP_le refs _)

/-- For every literal reference table `refs`, instruction `i` and number `B` that is at least
    every jump target of `i`, the largest number that the Lean writer writes for an operand of
    `toPInstr refs i` that is not a length (`instrNum`) is at most the largest of `B`,
    `instrAtomL i` and the slot or depth `opNum i`. -/
theorem instrNum_toP_L (refs : Array Ref) (i : Instr) (B : Nat)
    (ht : ∀ t ∈ instrTargets i, t ≤ B) :
    instrNum (toPInstr refs i) ≤
      max B (max (instrAtomL i) (SzW.opNum i)) := by
  cases i with
  | jmpAct v tbl d =>
    have hd := ht d (by simp [instrTargets])
    simp only [toPInstr, instrNum]
    have : (List.map (fun x => (refs[x.1]!, x.2)) tbl).foldr (fun e n => max e.2 n) 0 ≤ B := by
      refine SzW.foldr_max_le_of (fun (e : Ref × Nat) => e.2) B _ (fun e he => ?_)
      simp only [List.mem_map] at he
      obtain ⟨x, hx, rfl⟩ := he
      exact ht x.2 (by simp only [instrTargets, List.mem_cons, List.mem_map]; exact Or.inr ⟨x, hx, rfl⟩)
    omega
  | _ => exact SzW.instrNum_toP_le refs _ B ht

end SzL
end CedarcProofs
