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

import CedarxSpec.Exec.Bytecode

/-!
# Stack heights of instruction blocks

The kernel's `verify` assigns a stack height to each reachable instruction (`Heights.lean`,
`HeightsComplete.lean`). This file states what it checks on `Instr` lists, and the lemmas that
build an assignment for a block of code from assignments for its parts.

* `eff i` and `succs pc i` are the (cells popped, cells pushed) and the successors of `i` at `pc`.
  `OkI i k` is the operand check of `verify` at height `k`.
* `HOk H base code`: for each instruction of `code` at `pc` with `H pc = some k`, it can run at
  height `k` and each successor is a later instruction `s` with the height after the
  instruction, `H s`. `H pc = none` means `pc` is not reached.
* `Hw base code h e` (`h` and `e` are heights or `none`): `H` has height `h` at `base`, `e` after
  the code, and `HOk`. `HwC` also has the height `ht` at the jump target `l` of the code.
  `Closed base code hi ext`: each successor of an instruction is at most `hi` or satisfies `ext`.
-/

open Cedarx

namespace CedarxProofs.HBlk

/-- (cells popped, cells pushed) of an extension opcode. -/
def effExt : ExtOp → Nat × Nat
  | .isInRange n => (n, 1)
  | .offset | .durationSince | .decimalLt | .decimalLe | .decimalGt | .decimalGe => (2, 1)
  | _ => (1, 1)

/-- (cells popped, cells pushed) of an instruction. -/
def eff : Instr → Nat × Nat
  | .pushBool _ | .pushInt _ | .pushNum _ _ | .pushStr _ | .pushUid _ | .pushIp _
  | .loadVar _ | .pick _ | .dup _ => (0, 1)
  | .jmp _ | .jmpAct .. | .raise _ | .setErr _ | .tryBeg _ | .tryEnd | .halt => (0, 0)
  | .jmpIfFalse _ | .jmpIfTrue _ | .ret | .setRes _ => (1, 0)
  | .mkSet n => (n, 1)
  | .mkRecord ks => (ks.length, 1)
  | .ext o => effExt o
  | .not | .neg | .isEmpty | .isType _ | .like _ | .getAttr .. | .hasAttr _ | .hasAttrs .. => (1, 1)
  | .eq | .less | .lessEq | .add | .sub | .mul | .mem | .contains | .containsAll
  | .containsAny | .hasTag | .getTag | .nip => (2, 1)

/-- The instructions that can run after the instruction `i` at `pc`. -/
def succs (pc : Nat) : Instr → List Nat
  | .jmp t => [t]
  | .jmpIfFalse t | .jmpIfTrue t | .tryBeg t => [t, pc + 1]
  | .jmpAct _ tbl d => d :: tbl.map (·.2)
  | .ret | .raise _ | .halt => []
  | .pushBool _ | .pushInt _ | .pushNum _ _ | .pushStr _ | .pushUid _ | .pushIp _
  | .loadVar _ | .pick _ | .dup _ | .setErr _ | .tryEnd | .mkSet _ | .mkRecord _ | .ext _
  | .setRes _ | .not | .neg | .isEmpty | .isType _ | .like _ | .getAttr .. | .hasAttr _
  | .hasAttrs .. | .eq | .less | .lessEq | .add | .sub | .mul | .mem | .contains
  | .containsAll | .containsAny | .hasTag | .getTag | .nip => [pc + 1]

/-- The operand check of `verify` for `i` at height `k`. -/
def OkI : Instr → Nat → Prop
  | .pick d, k => d < k
  | .dup d, k => d < k
  | .tryBeg _, k => k = 0
  | .ext (.isInRange n), _ => 1 ≤ n
  | _, _ => True

/-- An instruction that continues with the next one. -/
def Straight : Instr → Prop
  | .jmp _ | .jmpIfFalse _ | .jmpIfTrue _ | .tryBeg _ | .jmpAct .. | .ret | .raise _ | .halt => False
  | _ => True

theorem Straight.fall {i : Instr} (h : Straight i) (pc : Nat) : succs pc i = [pc + 1] := by
  cases i <;> first | rfl | exact absurd h id

/-- `H` assigns heights consistently at the instruction `i` at `pc`. -/
def LocI (H : Nat → Option Nat) (pc : Nat) (i : Instr) : Prop :=
  ∀ k, H pc = some k → OkI i k ∧ (eff i).1 ≤ k ∧
    ∀ s ∈ succs pc i, pc < s ∧ H s = some (k - (eff i).1 + (eff i).2)

/-- `H` assigns heights consistently at each instruction of `code` placed at `base`. -/
def HOk (H : Nat → Option Nat) (base : Nat) (code : List Instr) : Prop :=
  ∀ idx i, code[idx]? = some i → LocI H (base + idx) i

/-- Each successor of an instruction of `code` placed at `base` is at most `hi` or satisfies
    `ext`. -/
def Closed (base : Nat) (code : List Instr) (hi : Nat) (ext : Nat → Prop) : Prop :=
  ∀ idx i s, code[idx]? = some i → s ∈ succs (base + idx) i → s ≤ hi ∨ ext s

/-- A height assignment for `code` at `base` with height `h` at its start and `e` at its end. -/
def Hw (base : Nat) (code : List Instr) (h e : Option Nat) : Prop :=
  ∃ H, H base = h ∧ H (base + code.length) = e ∧ HOk H base code

/-- `Hw` with height `ht` at the jump target `l`. -/
def HwC (base : Nat) (code : List Instr) (l : Nat) (ht h e : Option Nat) : Prop :=
  ∃ H, H base = h ∧ H (base + code.length) = e ∧ H l = ht ∧ HOk H base code

theorem HOk_append {H : Nat → Option Nat} {base : Nat} {c1 c2 : List Instr} :
    HOk H base (c1 ++ c2) ↔ HOk H base c1 ∧ HOk H (base + c1.length) c2 := by
  constructor
  · intro h
    refine ⟨fun idx i hi => h idx i ?_, fun idx i hi => ?_⟩
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi
    · have := h (c1.length + idx) i (by rw [List.getElem?_append_right (by omega)]; simpa using hi)
      rwa [← Nat.add_assoc] at this
  · rintro ⟨h1, h2⟩ idx i hi
    by_cases hl : idx < c1.length
    · rw [List.getElem?_append_left hl] at hi; exact h1 idx i hi
    · rw [List.getElem?_append_right (by omega)] at hi
      have := h2 (idx - c1.length) i hi
      rwa [show base + c1.length + (idx - c1.length) = base + idx by omega] at this

theorem HOk.congr {H H' : Nat → Option Nat} {base : Nat} {code : List Instr}
    (h : HOk H base code) (hr : ∀ idx, idx < code.length → H' (base + idx) = H (base + idx))
    (hs : ∀ idx i, code[idx]? = some i → ∀ s ∈ succs (base + idx) i, base + idx < s →
      ∀ k, H s = some k → H' s = some k) : HOk H' base code := by
  intro idx i hi k hk
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  rw [hr idx hlt] at hk
  obtain ⟨a, b, c⟩ := h idx i hi k hk
  exact ⟨a, b, fun s hs' => ⟨(c s hs').1, hs idx i hi s hs' (c s hs').1 _ (c s hs').2⟩⟩

theorem Closed.append {base hi : Nat} {c1 c2 : List Instr} {ext : Nat → Prop}
    (h1 : Closed base c1 hi ext) (h2 : Closed (base + c1.length) c2 hi ext) :
    Closed base (c1 ++ c2) hi ext := by
  intro idx i s hi' hs
  by_cases hl : idx < c1.length
  · rw [List.getElem?_append_left hl] at hi'; exact h1 idx i s hi' hs
  · rw [List.getElem?_append_right (by omega)] at hi'
    exact h2 (idx - c1.length) i s hi' (by
      rwa [show base + c1.length + (idx - c1.length) = base + idx by omega])

theorem Closed.mono {base hi hi' : Nat} {code : List Instr} {e1 e2 : Nat → Prop}
    (h : Closed base code hi e1) (hh : hi ≤ hi') (he : ∀ s, e1 s → e2 s) :
    Closed base code hi' e2 :=
  fun idx i s hi'' hs => (h idx i s hi'' hs).elim (fun a => Or.inl (by omega)) (fun a => Or.inr (he s a))

theorem Closed.absorb {base hi hi' : Nat} {code : List Instr} {ext : Nat → Prop}
    (h : Closed base code hi ext) (hh : hi ≤ hi') (he : ∀ s, ext s → s ≤ hi') :
    Closed base code hi' (fun _ => False) :=
  fun idx i s hi'' hs => (h idx i s hi'' hs).elim (fun a => Or.inl (by omega)) (fun a => Or.inl (he s a))

theorem Closed.nil (base hi : Nat) (ext : Nat → Prop) : Closed base [] hi ext := by
  intro idx i s hi; simp at hi

theorem Closed.single {base hi : Nat} {i : Instr} {ext : Nat → Prop}
    (h : ∀ s ∈ succs base i, s ≤ hi ∨ ext s) : Closed base [i] hi ext := by
  intro idx j s hj hs
  have hidx : idx = 0 := by
    have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
  subst hidx
  have hj' : j = i := by simpa using hj.symm
  subst hj'
  exact h s hs

theorem Hw.ofNone {base : Nat} {code : List Instr} : Hw base code none none :=
  ⟨fun _ => none, rfl, rfl, fun idx i _ k hk => by simp at hk⟩

theorem HwC.ofNone {base : Nat} {code : List Instr} {l : Nat} : HwC base code l none none none :=
  ⟨fun _ => none, rfl, rfl, rfl, fun idx i _ k hk => by simp at hk⟩

theorem Hw.nil {base : Nat} {h : Option Nat} : Hw base [] h h :=
  ⟨fun pc => if pc = base then h else none, by simp, by simp, fun idx i hi => by simp at hi⟩

/-- Two blocks in sequence. -/
theorem Hw.seq {base : Nat} {c1 c2 : List Instr} {h m e : Option Nat}
    (cl : Closed base c1 (base + c1.length) (fun _ => False)) (b1 : Hw base c1 h m) (b2 : Hw (base + c1.length) c2 m e) :
    Hw base (c1 ++ c2) h e := by
  obtain ⟨H1, a1, a2, a3⟩ := b1
  obtain ⟨H2, d1, d2, d3⟩ := b2
  refine ⟨fun pc => if pc < base + c1.length then H1 pc else H2 pc, ?_, ?_, ?_⟩
  · by_cases hl : c1.length = 0
    · simp only [hl, Nat.add_zero, Nat.lt_irrefl, ↓reduceIte]
      simp only [hl, Nat.add_zero] at d1 a2
      rw [d1, ← a2]; exact a1
    · simp only [show base < base + c1.length by omega, ↓reduceIte]; exact a1
  · simp only [List.length_append, show ¬ (base + (c1.length + c2.length) < base + c1.length) by omega,
      ↓reduceIte]
    rw [← d2]; congr 1; omega
  · rw [HOk_append]
    constructor
    · refine a3.congr (fun idx hidx => ?_) (fun idx i hi s hs hlt k hk => ?_)
      · simp only [show base + idx < base + c1.length by omega, ↓reduceIte]
      · rcases cl idx i s hi hs with h | h
        · by_cases hsl : s < base + c1.length
          · simp only [hsl, ↓reduceIte]; exact hk
          · have : s = base + c1.length := by omega
            subst this
            simp only [Nat.lt_irrefl, ↓reduceIte]
            rw [a2] at hk; rw [d1]; exact hk
        · exact h.elim
    · refine d3.congr (fun idx hidx => ?_) (fun idx i hi s hs hlt k hk => ?_)
      · simp only [show ¬ (base + c1.length + idx < base + c1.length) by omega, ↓reduceIte]
      · simp only [show ¬ (s < base + c1.length) by omega, ↓reduceIte]; exact hk

/-- A block of one straight-line instruction. -/
theorem Hw.step {base : Nat} {i : Instr} {k : Nat} (hi : Straight i) (ho : OkI i k)
    (hp : (eff i).1 ≤ k) : Hw base [i] (some k) (some (k - (eff i).1 + (eff i).2)) := by
  refine ⟨fun pc => if pc = base then some k else if pc = base + 1 then
    some (k - (eff i).1 + (eff i).2) else none, by simp, by simp, ?_⟩
  intro idx j hj k' hk'
  have hidx : idx = 0 := by
    have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
  subst hidx
  have hj' : j = i := by simpa using hj.symm
  subst hj'
  simp only [Nat.add_zero, ↓reduceIte, Option.some.injEq] at hk'
  subst hk'
  refine ⟨ho, hp, fun s hs => ?_⟩
  rw [hi.fall] at hs
  simp only [List.mem_singleton] at hs
  subst hs
  simp

/-- A block of one instruction without successors, at a height it can run at. -/
theorem Hw.term {base : Nat} {i : Instr} {k : Nat} (hs : ∀ pc, succs pc i = []) (ho : OkI i k)
    (hp : (eff i).1 ≤ k) (e : Option Nat) : Hw base [i] (some k) e := by
  refine ⟨fun pc => if pc = base then some k else if pc = base + 1 then e else none, by simp,
    by simp, ?_⟩
  intro idx j hj k' hk'
  have hidx : idx = 0 := by
    have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
  subst hidx
  have hj' : j = i := by simpa using hj.symm
  subst hj'
  simp only [Nat.add_zero, ↓reduceIte, Option.some.injEq] at hk'
  subst hk'
  refine ⟨ho, hp, fun s hs' => ?_⟩
  rw [hs] at hs'; simp at hs'

/-- An unconditional jump to the later instruction `t` at height `k`. -/
theorem HwC.jmp {base t k : Nat} {e : Option Nat} (ht : base < t)
    (he : t = base + 1 → e = some k) : HwC base [.jmp t] t (some k) (some k) e := by
  refine ⟨fun pc => if pc = t then some k else if pc = base then some k else
    if pc = base + 1 then e else none, ?_, ?_, by simp, ?_⟩
  · simp [show base ≠ t by omega]
  · by_cases h : base + 1 = t
    · simp [h, he h.symm]
    · simp [h]
  · intro idx j hj k' hk'
    have hidx : idx = 0 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
    subst hidx
    have hj' : j = .jmp t := by simpa using hj.symm
    subst hj'
    simp only [Nat.add_zero, show base ≠ t by omega, ↓reduceIte, Option.some.injEq] at hk'
    subst hk'
    refine ⟨trivial, by simp [eff], fun s hs => ?_⟩
    simp only [succs, List.mem_singleton] at hs
    subst hs
    simp [eff, ht]

/-- A jump on the entry height of the block, then no height after the jump. -/
theorem HwC.jmpO {base t : Nat} {h : Option Nat} (ht : base < t) (e : Option Nat)
    (he : t = base + 1 → e = h) : HwC base [.jmp t] t h h e := by
  cases h with
  | none =>
    refine ⟨fun pc => if pc = base + 1 then e else none, by simp, by simp, ?_, ?_⟩
    · by_cases h : t = base + 1
      · simp [h, he h]
      · simp [h]
    · intro idx j hj k' hk'
      have hidx : idx = 0 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
      subst hidx
      simp at hk'
  | some k => exact HwC.jmp ht (fun e1 => by rw [he e1])

/-- A conditional jump (on false) to the later instruction `l`, on a value at height `k + 1`. -/
theorem HwC.jf {base l k : Nat} (hl : base < l) :
    HwC base [.jmpIfFalse l] l (some k) (some (k + 1)) (some k) := by
  refine ⟨fun pc => if pc = l then some k else if pc = base then some (k + 1) else
    if pc = base + 1 then some k else none, ?_, ?_, by simp, ?_⟩
  · simp [show base ≠ l by omega]
  · by_cases h : base + 1 = l <;> simp [h]
  · intro idx j hj k' hk'
    have hidx : idx = 0 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
    subst hidx
    have hj' : j = .jmpIfFalse l := by simpa using hj.symm
    subst hj'
    simp only [Nat.add_zero, show base ≠ l by omega, ↓reduceIte, Option.some.injEq] at hk'
    subst hk'
    refine ⟨trivial, by simp [eff], fun s hs => ?_⟩
    simp only [succs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · simp [eff, hl]
    · by_cases h : base + 1 = l <;> simp [eff, h, hl]

/-- A conditional jump (on true) to the later instruction `l`, on a value at height `k + 1`. -/
theorem HwC.jt {base l k : Nat} (hl : base < l) :
    HwC base [.jmpIfTrue l] l (some k) (some (k + 1)) (some k) := by
  refine ⟨fun pc => if pc = l then some k else if pc = base then some (k + 1) else
    if pc = base + 1 then some k else none, ?_, ?_, by simp, ?_⟩
  · simp [show base ≠ l by omega]
  · by_cases h : base + 1 = l <;> simp [h]
  · intro idx j hj k' hk'
    have hidx : idx = 0 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
    subst hidx
    have hj' : j = .jmpIfTrue l := by simpa using hj.symm
    subst hj'
    simp only [Nat.add_zero, show base ≠ l by omega, ↓reduceIte, Option.some.injEq] at hk'
    subst hk'
    refine ⟨trivial, by simp [eff], fun s hs => ?_⟩
    simp only [succs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · simp [eff, hl]
    · by_cases h : base + 1 = l <;> simp [eff, h, hl]

/-- A block without external jumps is a block whose target `l` lies beyond it. -/
theorem Hw.toC {base l : Nat} {c : List Instr} {h e ht : Option Nat}
    (b : Hw base c h e) (cl : Closed base c (base + c.length) (fun _ => False)) (hl : base + c.length < l) :
    HwC base c l ht h e := by
  obtain ⟨H, a1, a2, a3⟩ := b
  refine ⟨fun pc => if pc = l then ht else H pc, ?_, ?_, by simp, ?_⟩
  · simp only [show base ≠ l by omega, ↓reduceIte]; exact a1
  · simp only [show base + c.length ≠ l by omega, ↓reduceIte]; exact a2
  · refine a3.congr (fun idx hidx => ?_) (fun idx i hi s hs hlt k hk => ?_)
    · simp only [show base + idx ≠ l by omega, ↓reduceIte]
    · rcases cl idx i s hi hs with h | h
      · simp only [show s ≠ l by omega, ↓reduceIte]; exact hk
      · exact h.elim

/-- Two blocks in sequence, with the same jump target beyond them; the target has the height
    that either block gives it. -/
theorem HwC.seq {base l : Nat} {c1 c2 : List Instr} {ht1 ht2 h m e : Option Nat}
    (cl : Closed base c1 (base + c1.length) (· = l)) (hl : base + c1.length + c2.length < l)
    (compat : ∀ a b, ht1 = some a → ht2 = some b → a = b)
    (b1 : HwC base c1 l ht1 h m) (b2 : HwC (base + c1.length) c2 l ht2 m e) :
    HwC base (c1 ++ c2) l (ht1.or ht2) h e := by
  obtain ⟨H1, a1, a2, a3, a4⟩ := b1
  obtain ⟨H2, d1, d2, d3, d4⟩ := b2
  refine ⟨fun pc => if pc = l then ht1.or ht2 else if pc < base + c1.length then H1 pc else H2 pc,
    ?_, ?_, by simp, ?_⟩
  · by_cases hlen : c1.length = 0
    · simp only [show base ≠ l by omega, hlen, Nat.add_zero, Nat.lt_irrefl, ↓reduceIte]
      simp only [hlen, Nat.add_zero] at d1 a2
      rw [d1, ← a2]; exact a1
    · simp only [show base ≠ l by omega, show base < base + c1.length by omega, ↓reduceIte]; exact a1
  · simp only [List.length_append, show base + (c1.length + c2.length) ≠ l by omega,
      show ¬ (base + (c1.length + c2.length) < base + c1.length) by omega, ↓reduceIte]
    rw [← d2]; congr 1; omega
  · rw [HOk_append]
    constructor
    · refine a4.congr (fun idx hidx => ?_) (fun idx i hi s hs hlt k hk => ?_)
      · simp only [show base + idx ≠ l by omega, show base + idx < base + c1.length by omega,
          ↓reduceIte]
      · by_cases hsl : s = l
        · subst hsl; simp only [↓reduceIte]; rw [a3] at hk; cases ht1 <;> simp_all
        · simp only [hsl, ↓reduceIte]
          by_cases hsl' : s < base + c1.length
          · simp only [hsl', ↓reduceIte]; exact hk
          · simp only [hsl', ↓reduceIte]
            rcases cl idx i s hi hs with h' | h'
            · have : s = base + c1.length := by omega
              subst this
              rw [a2] at hk; rw [d1]; exact hk
            · exact absurd h' hsl
    · refine d4.congr (fun idx hidx => ?_) (fun idx i hi s hs hlt k hk => ?_)
      · simp only [show base + c1.length + idx ≠ l by omega,
          show ¬ (base + c1.length + idx < base + c1.length) by omega, ↓reduceIte]
      · by_cases hsl : s = l
        · subst hsl; simp only [↓reduceIte]; rw [d3] at hk
          cases ht1 with
          | none => simpa using hk
          | some a => simp only [Option.some_or]; rw [compat a k rfl hk]
        · simp only [hsl, show ¬ (s < base + c1.length) by omega, ↓reduceIte]; exact hk

/-- The jump target of the first block is the end of the second, where the target has the height
    that the first block's jumps and the second block's fall-through give it. -/
theorem HwC.seq_end {base l1 l2 : Nat} {c1 c2 : List Instr} {ht1 ht2 h m e : Option Nat}
    (cl : Closed base c1 (base + c1.length) (· = l1)) (hl1 : l1 = base + c1.length + c2.length)
    (hl2 : l1 < l2) (hp1 : 0 < c1.length) (hp2 : 0 < c2.length)
    (compat : ∀ a b, ht1 = some a → e = some b → a = b)
    (b1 : HwC base c1 l1 ht1 h m) (b2 : HwC (base + c1.length) c2 l2 ht2 m e) :
    HwC base (c1 ++ c2) l2 ht2 h (ht1.or e) := by
  obtain ⟨H1, a1, a2, a3, a4⟩ := b1
  obtain ⟨H2, d1, d2, d3, d4⟩ := b2
  have hend : H2 l1 = e := by rw [hl1, ← d2]
  refine ⟨fun pc => if pc = l2 then ht2 else if pc < base + c1.length then H1 pc else
    if pc = l1 then ht1.or e else H2 pc, ?_, ?_, by simp, ?_⟩
  · simp only [show base ≠ l2 by omega, show base < base + c1.length by omega, ↓reduceIte]; exact a1
  · simp only [List.length_append, show base + (c1.length + c2.length) ≠ l2 by omega,
      show ¬ (base + (c1.length + c2.length) < base + c1.length) by omega,
      show base + (c1.length + c2.length) = l1 by omega, show l1 ≠ l2 by omega,
      show ¬ (l1 < base + c1.length) by omega, ↓reduceIte]
  · rw [HOk_append]
    constructor
    · refine a4.congr (fun idx hidx => ?_) (fun idx i hi s hs hlt k hk => ?_)
      · simp only [show base + idx ≠ l2 by omega, show base + idx < base + c1.length by omega,
          ↓reduceIte]
      · by_cases hsl : s < base + c1.length
        · simp only [show s ≠ l2 by omega, hsl, ↓reduceIte]; exact hk
        · rcases cl idx i s hi hs with h' | h'
          · have hs' : s = base + c1.length := by omega
            subst hs'
            simp only [show base + c1.length ≠ l2 by omega, hsl, show base + c1.length ≠ l1 by omega,
              ↓reduceIte]
            rw [a2] at hk; rw [d1]; exact hk
          · subst h'
            simp only [show s ≠ l2 by omega, hsl, ↓reduceIte]
            rw [a3] at hk; cases ht1 <;> simp_all
    · refine d4.congr (fun idx hidx => ?_) (fun idx i hi s hs hlt k hk => ?_)
      · simp only [show base + c1.length + idx ≠ l2 by omega,
          show ¬ (base + c1.length + idx < base + c1.length) by omega,
          show base + c1.length + idx ≠ l1 by omega, ↓reduceIte]
      · by_cases hs2 : s = l2
        · subst hs2; simp only [↓reduceIte]; rw [d3] at hk; exact hk
        · simp only [hs2, show ¬ (s < base + c1.length) by omega, ↓reduceIte]
          by_cases hs1 : s = l1
          · subst hs1; simp only [↓reduceIte]; rw [hend] at hk
            cases ht1 with
            | none => simpa using hk
            | some a => simp only [Option.some_or]; rw [compat a k rfl hk]
          · simp only [hs1, ↓reduceIte]; exact hk

/-- The jump target of the first block is the end of the second, which falls through to it. -/
theorem Hw.join_end {base l : Nat} {c1 c2 : List Instr} {ht h m e2 : Option Nat}
    (cl : Closed base c1 (base + c1.length) (· = l)) (cl2 : Closed (base + c1.length) c2 (base + c1.length + c2.length) (fun _ => False))
    (hl : l = base + c1.length + c2.length) (hpos : 0 < c1.length)
    (b1 : HwC base c1 l ht h m) (b2 : Hw (base + c1.length) c2 m e2)
    (compat : ∀ a b, ht = some a → e2 = some b → a = b) :
    Hw base (c1 ++ c2) h (ht.or e2) := by
  obtain ⟨H1, a1, a2, a3, a4⟩ := b1
  obtain ⟨H2, d1, d2, d4⟩ := b2
  have hend : H2 l = e2 := by rw [hl, ← d2]
  have hm1 : ∀ k, H1 l = some k → (ht.or e2) = some k := by
    intro k hk; rw [a3] at hk; cases ht <;> simp_all
  have hm2 : ∀ k, H2 l = some k → (ht.or e2) = some k := by
    intro k hk
    rw [hend] at hk
    cases ht with
    | none => simpa using hk
    | some a => simp only [Option.some_or]; rw [compat a k rfl hk]
  refine ⟨fun pc => if pc < base + c1.length then H1 pc else if pc = l then ht.or e2 else H2 pc,
    ?_, ?_, ?_⟩
  · simp only [show base < base + c1.length by omega, ↓reduceIte]; exact a1
  · simp only [List.length_append, show ¬ (base + (c1.length + c2.length) < base + c1.length) by omega,
      show base + (c1.length + c2.length) = l by omega, show ¬ (l < base + c1.length) by omega,
      ↓reduceIte]
  · rw [HOk_append]
    constructor
    · refine a4.congr (fun idx hidx => ?_) (fun idx i hi s hs hlt k hk => ?_)
      · simp only [show base + idx < base + c1.length by omega, ↓reduceIte]
      · by_cases hsl : s < base + c1.length
        · simp only [hsl, ↓reduceIte]; exact hk
        · simp only [hsl, ↓reduceIte]
          rcases cl idx i s hi hs with h' | h'
          · have hs' : s = base + c1.length := by omega
            by_cases hpl : base + c1.length = l
            · subst hs'; simp only [hpl, ↓reduceIte]; exact hm1 k (hpl ▸ hk)
            · subst hs'; simp only [hpl, ↓reduceIte]
              rw [a2] at hk; rw [d1]; exact hk
          · subst h'; simp only [↓reduceIte]; exact hm1 k hk
    · refine d4.congr (fun idx hidx => ?_) (fun idx i hi s hs hlt k hk => ?_)
      · have : base + c1.length + idx < l := by omega
        simp only [show ¬ (base + c1.length + idx < base + c1.length) by omega,
          show base + c1.length + idx ≠ l by omega, ↓reduceIte]
      · simp only [show ¬ (s < base + c1.length) by omega, ↓reduceIte]
        rcases cl2 idx i s hi hs with h' | h'
        · by_cases hsl : s = l
          · subst hsl; simp only [↓reduceIte]; exact hm2 k hk
          · simp only [hsl, ↓reduceIte]; exact hk
        · exact h'.elim

/-- The code of a two-way branch: the jumping condition `cc` (to the start of `ec`), the
    branch `tc`, a jump over `ec`, and `ec`. -/
def branchCode (base : Nat) (cc tc ec : List Instr) : List Instr :=
  cc ++ tc ++ [.jmp (base + cc.length + tc.length + 1 + ec.length)] ++ ec

theorem branchCode_length (base : Nat) (cc tc ec : List Instr) :
    (branchCode base cc tc ec).length = cc.length + tc.length + 1 + ec.length := by
  simp [branchCode]; omega

theorem Closed.branch {base : Nat} {cc tc ec : List Instr}
    (clc : Closed base cc (base + cc.length) (· = base + cc.length + tc.length + 1))
    (cltc : Closed (base + cc.length) tc (base + cc.length + tc.length) (fun _ => False))
    (clec : Closed (base + cc.length + tc.length + 1) ec
      (base + cc.length + tc.length + 1 + ec.length) (fun _ => False)) :
    Closed base (branchCode base cc tc ec) (base + (branchCode base cc tc ec).length) (fun _ => False) := by
  rw [branchCode_length]
  have e1 : base + (cc.length + tc.length + 1 + ec.length) =
    base + cc.length + tc.length + 1 + ec.length := by omega
  rw [e1]
  have : branchCode base cc tc ec = cc ++ (tc ++ ([.jmp (base + cc.length + tc.length + 1 + ec.length)]
      ++ ec)) := by simp [branchCode]
  rw [this]
  refine Closed.append (clc.absorb (by omega) (fun s hs => by omega)) (Closed.append ?_ (Closed.append ?_ ?_))
  · exact cltc.mono (by omega) (fun _ h => h)
  · refine Closed.single (fun s hs => ?_)
    simp only [succs, List.mem_singleton] at hs
    omega
  · have := clec.mono (hi' := base + cc.length + tc.length + 1 + ec.length) (by omega) (fun _ h => h)
    simpa [Nat.add_assoc] using this

/-- The heights of a branch: `cc` jumps to `ec` (with height `ht`) or falls through to `tc`
    (with height `hc`); the heights after the branch are those after `tc` and `ec`. -/
theorem Hw.branch {base : Nat} {cc tc ec : List Instr} {h ht hc e1 e2 : Option Nat}
    (clc : Closed base cc (base + cc.length) (· = base + cc.length + tc.length + 1))
    (cltc : Closed (base + cc.length) tc (base + cc.length + tc.length) (fun _ => False))
    (clec : Closed (base + cc.length + tc.length + 1) ec
      (base + cc.length + tc.length + 1 + ec.length) (fun _ => False))
    (hpos : 0 < ec.length) (hposc : 0 < cc.length)
    (hcc : HwC base cc (base + cc.length + tc.length + 1) ht h hc)
    (htc : Hw (base + cc.length) tc hc e1)
    (hec : Hw (base + cc.length + tc.length + 1) ec ht e2)
    (compat : ∀ a b, e1 = some a → e2 = some b → a = b) :
    Hw base (branchCode base cc tc ec) h (e1.or e2) := by
  have hA : HwC (base + cc.length) (tc ++ [.jmp (base + cc.length + tc.length + 1 + ec.length)])
      (base + cc.length + tc.length + 1 + ec.length) e1 hc ht := by
    have h1 := htc.toC (l := base + cc.length + tc.length + 1 + ec.length) (ht := e1)
      (cltc.mono (by omega) (fun _ h => h)) (by omega)
    have h2 := HwC.jmpO (base := base + cc.length + tc.length)
      (t := base + cc.length + tc.length + 1 + ec.length) (h := e1) (by omega) ht
      (fun h' => by omega)
    have := HwC.seq (cltc.mono (by omega) (fun _ h => h.elim)) (by simp; omega) ?_ h1 h2
    · simpa using this
    · intro a b h1 h2; rw [h1] at h2; exact Option.some.inj h2
  have hB : HwC base (cc ++ (tc ++ [.jmp (base + cc.length + tc.length + 1 + ec.length)]))
      (base + cc.length + tc.length + 1 + ec.length) e1 h (ht.or ht) := by
    refine HwC.seq_end clc (by simp; omega) (by omega) hposc (by simp) ?_ hcc hA
    intro a b h1 h2; rw [h1] at h2; exact Option.some.inj h2
  rw [Option.or_self] at hB
  have hcl : Closed base (cc ++ (tc ++ [Instr.jmp (base + cc.length + tc.length + 1 + ec.length)]))
      (base + (cc ++ (tc ++ [Instr.jmp (base + cc.length + tc.length + 1 + ec.length)])).length)
      (· = base + cc.length + tc.length + 1 + ec.length) := by
    simp only [List.length_append, List.length_singleton]
    refine Closed.append ?_ (Closed.append ?_ ?_)
    · have hc1 : Closed base cc (base + cc.length + tc.length + 1) (fun _ => False) :=
        clc.absorb (by omega) (fun s hs => by omega)
      exact hc1.mono (by omega) (fun _ h => h.elim)
    · exact cltc.mono (by omega) (fun _ h => h.elim)
    · refine Closed.single (fun s hs => ?_)
      simp only [succs, List.mem_singleton] at hs
      right; exact hs
  have hC := Hw.join_end (c2 := ec) (l := base + cc.length + tc.length + 1 + ec.length)
    (ht := e1) (h := h) (m := ht) (e2 := e2) hcl (by simpa [Nat.add_assoc] using clec)
    (by simp only [List.length_append, List.length_singleton]; omega)
    (by simp only [List.length_append, List.length_singleton]; omega) hB
    (by simpa [Nat.add_assoc] using hec) compat
  simpa [branchCode, List.append_assoc] using hC

/-- A jump to the next instruction. -/
theorem Hw.jmpNext {base k : Nat} : Hw base [.jmp (base + 1)] (some k) (some k) := by
  refine ⟨fun pc => if pc = base then some k else if pc = base + 1 then some k else none,
    by simp, by simp, ?_⟩
  intro idx j hj k' hk'
  have hidx : idx = 0 := by
    have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
  subst hidx
  have hj' : j = .jmp (base + 1) := by simpa using hj.symm
  subst hj'
  simp only [Nat.add_zero, ↓reduceIte, Option.some.injEq] at hk'
  subst hk'
  refine ⟨trivial, by simp [eff], fun s hs => ?_⟩
  simp only [succs, List.mem_singleton] at hs
  subst hs
  simp [eff]

theorem or_comm_compat {a b : Option Nat} (c : ∀ x y, a = some x → b = some y → x = y) :
    a.or b = b.or a := by
  cases a with
  | none => simp
  | some x =>
    cases b with
    | none => simp
    | some y => simp [c x y rfl rfl]

/-- A branch whose second arm is empty: the jump goes to the next instruction. -/
theorem Hw.branchNil {base : Nat} {cc tc : List Instr} {h ht hc e1 : Option Nat}
    (clc : Closed base cc (base + cc.length) (· = base + cc.length + tc.length + 1))
    (cltc : Closed (base + cc.length) tc (base + cc.length + tc.length) (fun _ => False))
    (hposc : 0 < cc.length)
    (hcc : HwC base cc (base + cc.length + tc.length + 1) ht h hc)
    (htc : Hw (base + cc.length) tc hc e1)
    (compat : ∀ a b, ht = some a → e1 = some b → a = b) :
    Hw base (cc ++ tc ++ [.jmp (base + cc.length + tc.length + 1)]) h (ht.or e1) := by
  have hj : Hw (base + cc.length + tc.length) [Instr.jmp (base + cc.length + tc.length + 1)] e1 e1 := by
    cases e1 with
    | none => exact Hw.ofNone
    | some k => exact Hw.jmpNext
  have hB : Hw (base + cc.length) (tc ++ [Instr.jmp (base + cc.length + tc.length + 1)]) hc e1 :=
    Hw.seq (cltc.mono (by omega) (fun _ h => h.elim)) htc (by simpa using hj)
  have hcl : Closed (base + cc.length) (tc ++ [Instr.jmp (base + cc.length + tc.length + 1)])
      (base + cc.length + (tc ++ [Instr.jmp (base + cc.length + tc.length + 1)]).length)
      (fun _ => False) := by
    simp only [List.length_append, List.length_singleton]
    refine Closed.append (cltc.mono (by omega) (fun _ h => h)) (Closed.single (fun s hs => ?_))
    simp only [succs, List.mem_singleton] at hs
    left; omega
  have := Hw.join_end (l := base + cc.length + tc.length + 1) (ht := ht) (m := hc)
    (e2 := e1) clc hcl (by simp only [List.length_append, List.length_singleton]; omega) hposc
    hcc hB compat
  simpa [List.append_assoc] using this

/-- A branch without a condition on the arm length. -/
theorem Hw.branchAny {base : Nat} {cc tc ec : List Instr} {h ht hc e1 e2 : Option Nat}
    (clc : Closed base cc (base + cc.length) (· = base + cc.length + tc.length + 1))
    (cltc : Closed (base + cc.length) tc (base + cc.length + tc.length) (fun _ => False))
    (clec : Closed (base + cc.length + tc.length + 1) ec
      (base + cc.length + tc.length + 1 + ec.length) (fun _ => False))
    (hposc : 0 < cc.length)
    (hcc : HwC base cc (base + cc.length + tc.length + 1) ht h hc)
    (htc : Hw (base + cc.length) tc hc e1)
    (hec : Hw (base + cc.length + tc.length + 1) ec ht e2)
    (compat : ∀ a b, e1 = some a → e2 = some b → a = b) :
    Hw base (branchCode base cc tc ec) h (e1.or e2) := by
  by_cases hpos : 0 < ec.length
  · exact Hw.branch clc cltc clec hpos hposc hcc htc hec compat
  · have h0 : ec = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    obtain ⟨H, h1, h2, h3⟩ := hec
    have he2 : e2 = ht := by rw [← h2, ← h1]; simp
    subst he2
    have := Hw.branchNil clc cltc hposc hcc htc
      (fun a b h1 h2 => (compat b a h2 h1).symm)
    rw [or_comm_compat compat]
    simpa [branchCode] using this

/-- A jump (on false) to the next instruction. -/
theorem Hw.jfNext {base k : Nat} : Hw base [.jmpIfFalse (base + 1)] (some (k + 1)) (some k) := by
  refine ⟨fun pc => if pc = base then some (k + 1) else if pc = base + 1 then some k else none,
    by simp, by simp, ?_⟩
  intro idx j hj k' hk'
  have hidx : idx = 0 := by
    have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
  subst hidx
  have hj' : j = .jmpIfFalse (base + 1) := by simpa using hj.symm
  subst hj'
  simp only [Nat.add_zero, ↓reduceIte, Option.some.injEq] at hk'
  subst hk'
  refine ⟨trivial, by simp [eff], fun s hs => ?_⟩
  simp only [succs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> simp [eff]

/-- A handler entered at height 0. -/
theorem HwC.tryBeg {base l : Nat} (hl : base < l) :
    HwC base [.tryBeg l] l (some 0) (some 0) (some 0) := by
  refine ⟨fun pc => if pc = l then some 0 else if pc = base then some 0 else
    if pc = base + 1 then some 0 else none, ?_, ?_, by simp, ?_⟩
  · simp [show base ≠ l by omega]
  · by_cases h : base + 1 = l <;> simp [h]
  · intro idx j hj k' hk'
    have hidx : idx = 0 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
    subst hidx
    have hj' : j = .tryBeg l := by simpa using hj.symm
    subst hj'
    simp only [Nat.add_zero, show base ≠ l by omega, ↓reduceIte, Option.some.injEq] at hk'
    subst hk'
    refine ⟨rfl, by simp [eff], fun s hs => ?_⟩
    simp only [succs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · simp [eff, hl]
    · by_cases h : base + 1 = l <;> simp [eff, h, hl]

end CedarxProofs.HBlk
