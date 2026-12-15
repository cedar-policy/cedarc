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
import KernelProofs.JmpActSortedOK
import KernelProofs.NoJA

/-!
# Every `jmpact` table of an assembled program is canonical

`CanonI`: a `jmpAct` of the program carries the literal indices of `canonTbl lits0 tbl0` for a
table of UIDs and an earlier version `lits0` of the literal table (`CanonTbl`,
`JmpActSortedOK.lean`). `withHead` writes `canonTbl` in front of the body; the later passes
(`deleteAt`, `resolveHints`) change targets and hints only. `sortOK_of_assembled` discharges the
`hsorted` hypothesis of `decode_program_complete` for the programs of the compiler.
-/

open Cedarx Cedarc
open Cedarx.Packed
open KernelProofs.JmpActSortedOK

namespace KernelProofs.JmpActAsm

open Decode in
/-- A `jmpAct` of the instruction carries a canonical table of the literal table `L`. -/
def CanonI (L : Array Lit) : Instr → Prop
  | .jmpAct _ tbl _ => CanonTbl L tbl
  | _ => True

theorem CanonTbl.mono {l1 l2 : Array Lit} (h : l1.toList <+: l2.toList) {tbl : List (Nat × Nat)}
    (ht : CanonTbl l1 tbl) : CanonTbl l2 tbl := by
  obtain ⟨t0, l0, hp, ha, hf⟩ := ht
  exact ⟨t0, l0, hp.trans h, ha, hf⟩

theorem CanonI.mono {l1 l2 : Array Lit} (h : l1.toList <+: l2.toList) {i : Instr}
    (hi : CanonI l1 i) : CanonI l2 i := by
  cases i <;> simp only [CanonI] at hi ⊢
  exact CanonTbl.mono h hi

theorem withHead_canon {c : IR.Code} {lits : Array Lit} {tbl : List (Nat × Nat)} {d : Nat}
    {body : List Instr} (hb : ∀ i ∈ body, CanonI lits i) (ht : Decode.TblKind lits tbl) :
    ∀ i ∈ IR.withHead lits c tbl d body, CanonI lits i := by
  cases c
  case uidIn v us t e =>
    intro i hi
    simp only [IR.withHead, List.mem_cons] at hi
    rcases hi with rfl | hi
    · refine ⟨tbl, lits, List.prefix_refl _, fun e he => ?_, rfl⟩
      obtain ⟨u, hu⟩ := ht e he
      simp [IR.entryUid, hu]
    · exact hb i hi
  all_goals exact hb

theorem asmX_canon :
    ∀ (c : IR.Code) {lits : Array Lit} {b : Nat} {lits' : Array Lit} {tbl : List (Nat × Nat)}
      {d : Nat} {body : List Instr},
      IR.asmX lits b c = .ok (lits', tbl, d, body) → ∀ i ∈ body, CanonI lits' i
  | .expr m, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l, ci⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    intro i hi
    have := NoJA.compileAtL_noJA (m := m) h₁ i hi
    cases i <;> simp_all [CanonI, NoJA.NoJA]
  | .actionEq uid, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> trivial
  | .lit _, _, _, _, _, _, _, h | .pick _, _, _, _, _, _, _, h | .setRes _, _, _, _, _, _, _, h
  | .setErr _, _, _, _, _, _, _, h | .halt, _, _, _, _, _, _, h | .skip, _, _, _, _, _, _, h => by
    simp only [IR.asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    intro i hi
    cases i <;> simp_all [CanonI]
  | .seq x y, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hp := IR.asmX_lits_prefix y h₂
    have kx := asmX_canon x h₁
    have ky := asmX_canon y h₂
    have tx := (Decode.asmX_litKind x h₁).2
    have ty := (Decode.asmX_litKind y h₂).2
    intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact (withHead_canon kx tx i hi).mono hp
    · exact withHead_canon ky ty i hi
  | .uidIn v us t e, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    by_cases hj : (IR.headVar e == some v) = true
    · simp only [hj, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have kt := asmX_canon t h₁
      have ke := asmX_canon e h₂
      have tt' := (Decode.asmX_litKind t h₁).2
      intro i hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with (hi | rfl) | hi
      · exact (withHead_canon kt tt' i hi).mono (IR.asmX_lits_prefix e h₂)
      · trivial
      · exact ke i hi
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have kt := asmX_canon t h₁
      have ke := asmX_canon e h₂
      have tt' := (Decode.asmX_litKind t h₁).2
      have te := (Decode.asmX_litKind e h₂).2
      intro i hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with (hi | rfl) | hi
      · exact (withHead_canon kt tt' i hi).mono (IR.asmX_lits_prefix e h₂)
      · trivial
      · exact withHead_canon ke te i hi
  | .guard m t, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l₁, ci⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, tt, td, tb⟩, h₂, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hp := IR.asmX_lits_prefix t h₂
    have kt := asmX_canon t h₂
    have tt' := (Decode.asmX_litKind t h₂).2
    intro i hi
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | rfl) | hi
    · have := NoJA.compileAtL_noJA (m := m) h₁ i hi
      cases i <;> simp_all [CanonI, NoJA.NoJA]
    · trivial
    · exact withHead_canon kt tt' i hi
  | .cond x y, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have kx := asmX_canon x h₁
    have ky := asmX_canon y h₂
    have tx := (Decode.asmX_litKind x h₁).2
    have ty := (Decode.asmX_litKind y h₂).2
    intro i hi
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with ((rfl | hi) | rfl) | hi
    · trivial
    · exact (withHead_canon kx tx i hi).mono (IR.asmX_lits_prefix y h₂)
    · trivial
    · exact withHead_canon ky ty i hi
  | .typeIs _ _ x y, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have kx := asmX_canon x h₁
    have ky := asmX_canon y h₂
    have tx := (Decode.asmX_litKind x h₁).2
    have ty := (Decode.asmX_litKind y h₂).2
    intro i hi
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (((rfl | rfl | rfl) | hi) | rfl) | hi
    · trivial
    · trivial
    · trivial
    · exact (withHead_canon kx tx i hi).mono (IR.asmX_lits_prefix y h₂)
    · trivial
    · exact withHead_canon ky ty i hi
  | .handle x y, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have kx := asmX_canon x h₁
    have ky := asmX_canon y h₂
    have tx := (Decode.asmX_litKind x h₁).2
    have ty := (Decode.asmX_litKind y h₂).2
    intro i hi
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ((rfl | hi) | (rfl | rfl)) | hi
    · trivial
    · exact (withHead_canon kx tx i hi).mono (IR.asmX_lits_prefix y h₂)
    · trivial
    · trivial
    · exact withHead_canon ky ty i hi

theorem asm_canon (c : IR.Code) {lits : Array Lit} {base : Nat} {lits' : Array Lit}
    {code : List Instr} (h : IR.asm lits base c = .ok (lits', code)) : ∀ i ∈ code, CanonI lits' i := by
  simp only [IR.asm] at h
  obtain ⟨⟨l, tbl, d, body⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact withHead_canon (asmX_canon c h₁) (Decode.asmX_litKind c h₁).2

theorem assemble_canon {c : IR.Code} {nres : Nat} {cp : CompiledProg}
    (h : IR.assemble nres c = .ok cp) : ∀ i ∈ cp.instrs.toList, CanonI cp.lits i := by
  simp only [IR.assemble] at h
  obtain ⟨⟨lits, code⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
  simp only [Except.ok.injEq] at h
  subst h
  simpa using asm_canon c h₁

theorem remapInstr_canon {lits : Array Lit} {f : Nat → Nat} {i : Instr} (h : CanonI lits i) :
    CanonI lits (Steps.remapInstr f i) := by
  cases i <;> simp only [Steps.remapInstr] <;> try exact h
  case jmpAct v tbl d =>
    obtain ⟨t0, l0, hp, ha, hf⟩ := h
    exact ⟨t0, l0, hp, ha, by simpa [Function.comp_def] using hf⟩

theorem deleteAt_canon {del : Nat → Bool} {cp : CompiledProg}
    (h : ∀ i ∈ cp.instrs.toList, CanonI cp.lits i) :
    ∀ i ∈ (Steps.deleteAt del cp).instrs.toList, CanonI (Steps.deleteAt del cp).lits i := by
  intro i hi
  simp only [Steps.deleteAt, Steps.keptList, List.toList_toArray, List.mem_filterMap,
    List.mem_range] at hi
  obtain ⟨p, hp, hpi⟩ := hi
  split at hpi
  · cases hpi
    apply remapInstr_canon
    apply h
    simp [Array.getD, hp]
  · cases hpi

theorem assembleProg_canon {c : IR.Code} {nres : Nat} {cp : CompiledProg}
    (h : Cedarc.assembleProg nres c = .ok cp) : ∀ i ∈ cp.instrs.toList, CanonI cp.lits i := by
  obtain ⟨cp₀, ha, rfl⟩ := OptPasses.assembleProg_inv h
  exact deleteAt_canon (assemble_canon ha)

theorem resolveHints_canon {ets : Cedar.Validation.EntitySchema} {cp : CompiledProg}
    (h : ∀ i ∈ cp.instrs.toList, CanonI cp.lits i) :
    ∀ i ∈ (Cedarc.resolveHints ets cp).instrs.toList, CanonI (Cedarc.resolveHints ets cp).lits i := by
  intro i hi
  simp only [Cedarc.resolveHints, Array.toList_map, List.mem_map] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  have hk := h j hj
  unfold Cedarc.resolveHint
  split
  · simp [CanonI]
  · exact hk

/-- The `hsorted` hypothesis of `decode_program_complete` for the programs of the compiler. -/
theorem sortOK_of_assembled {ets : Cedar.Validation.EntitySchema} {c : IR.Code} {nres : Nat}
    {cp : CompiledProg} (h : Cedarc.assembleProg nres c = .ok cp)
    (hsz : ((Cedarc.resolveHints ets cp).lits.toList.flatMap DecodeLits.litBytes).length ≤ 2^30) :
    ∀ i ∈ (Cedarc.resolveHints ets cp).instrs.toList,
      DecodeProgComplete.SortOK (seedLits (Cedarc.resolveHints ets cp).lits).2
        (seedLits (Cedarc.resolveHints ets cp).lits).1.data.data.toList i := by
  have hk := Decode.resolveHints_litKind (ets := ets) (Decode.assembleProg_litKind h)
  have hc := resolveHints_canon (ets := ets) (assembleProg_canon h)
  intro i hi
  cases i with
  | jmpAct vv tbl d =>
    exact sortOK_of_canon (c := ⟨(Cedarc.resolveHints ets cp).instrs, (Cedarc.resolveHints ets cp).lits⟩)
      hsz (hk _ hi) (hc _ hi)
  | _ => trivial

end KernelProofs.JmpActAsm
