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

import KernelProofs.HeightsCompile
import CedarcSpec.Thm.Program.Assemble

/-!
# Stack heights of assembled code

`IR.asmX` lowers structured code to instructions with forward jumps. `Cht c k z` says that `c`,
entered at stack height `k`, leaves the stack at height `z` or does not fall through (it ends in
`halt`): a conditional pops its test, both arms leave the same height, a handler is entered at
height 0. Then `asmX_hw`: the instructions of `c` have a consistent height assignment
(`HBlk.Hw`) from the entry height `k`, ending at `none` or `z`, and the labels of the `jmpAct`
table that `withHead` puts in front (`AsmHw`) have the entry height.
-/

open Cedarx Cedarc Cedarc.IR
open KernelProofs.HBlk KernelProofs.HCompile

namespace KernelProofs.HAsm

/-- The assignment `H` on `code` at `base`, from `h` to `e`. -/
def HwP (H : Nat → Option Nat) (base : Nat) (code : List Instr) (h e : Option Nat) : Prop :=
  H base = h ∧ H (base + code.length) = e ∧ HOk H base code

/-- An assignment for `code` that also has height `e0` at the labels `L`. -/
def AsmHw (base : Nat) (code : List Instr) (L : List Nat) (e0 e : Option Nat) : Prop :=
  ∃ H, HwP H base code e0 e ∧ ∀ t ∈ L, H t = e0

/-- The jumps of `code` stay within it and the labels `L` are in it. -/
def AsmShape (base : Nat) (code : List Instr) (L : List Nat) : Prop :=
  Closed base code (base + code.length) (fun _ => False) ∧
    ∀ t ∈ L, base ≤ t ∧ t ≤ base + code.length

theorem AsmHw.ofNone {base : Nat} {code : List Instr} {L : List Nat} : AsmHw base code L none none :=
  ⟨fun _ => none, ⟨rfl, rfl, fun idx i _ k hk => by simp at hk⟩, fun _ _ => rfl⟩

/-- Entry heights of structured code. -/
inductive Cht : Code → Nat → Nat → Prop
  | expr {m k} : Cht (.expr m) k (k + 1)
  | actionEq {u k} : Cht (.actionEq u) k (k + 1)
  | uidIn {v us t e k z} : Cht t k z → Cht e k z → Cht (.uidIn v us t e) k z
  | typeIs {v ety t e k z} : Cht t k z → Cht e k z → Cht (.typeIs v ety t e) k z
  | lit {b k} : Cht (.lit b) k (k + 1)
  | pick {d k} : d < k → Cht (.pick d) k (k + 1)
  | setRes {j k} : Cht (.setRes j) (k + 1) k
  | setErr {j k} : Cht (.setErr j) k k
  | seq {a b k z1 z2} : Cht a k z1 → Cht b z1 z2 → Cht (.seq a b) k z2
  | cond {t e k z} : Cht t k z → Cht e k z → Cht (.cond t e) (k + 1) z
  | handle {x h z} : Cht x 0 z → Cht h 0 z → Cht (.handle x h) 0 z
  | guard {m t k} : Cht t k k → Cht (.guard m t) k k
  | halt {k z} : Cht .halt k z
  | skip {k} : Cht .skip k k

theorem Cht.setRes_inv {j k z : Nat} (h : Cht (.setRes j) k z) : ∃ k0, k = k0 + 1 ∧ z = k0 := by
  cases h; exact ⟨_, rfl, rfl⟩

theorem Cht.seq_inv {a b : Code} {k z : Nat} (h : Cht (.seq a b) k z) :
    ∃ z1, Cht a k z1 ∧ Cht b z1 z := by
  cases h; exact ⟨_, ‹_›, ‹_›⟩

theorem Cht.cond_inv {t e : Code} {k z : Nat} (h : Cht (.cond t e) k z) :
    ∃ k0, k = k0 + 1 ∧ Cht t k0 z ∧ Cht e k0 z := by
  cases h; exact ⟨_, rfl, ‹_›, ‹_›⟩

theorem Cht.uidIn_inv {v : Cedar.Spec.Var} {us : List Cedar.Spec.EntityUID} {t e : Code} {k z : Nat}
    (h : Cht (.uidIn v us t e) k z) : Cht t k z ∧ Cht e k z := by
  cases h; exact ⟨‹_›, ‹_›⟩

theorem Cht.typeIs_inv {v : Cedar.Spec.Var} {ety : Cedar.Spec.EntityType} {t e : Code} {k z : Nat}
    (h : Cht (.typeIs v ety t e) k z) : Cht t k z ∧ Cht e k z := by
  cases h; exact ⟨‹_›, ‹_›⟩

theorem Cht.handle_inv {x h' : Code} {k z : Nat} (h : Cht (.handle x h') k z) :
    k = 0 ∧ Cht x 0 z ∧ Cht h' 0 z := by
  cases h; exact ⟨rfl, ‹_›, ‹_›⟩

theorem Cht.guard_inv {m : Merged.MTypedExpr} {t : Code} {k z : Nat} (h : Cht (.guard m t) k z) :
    z = k ∧ Cht t k k := by
  cases h; exact ⟨rfl, ‹_›⟩

/-- The expressions of `c` satisfy `ArityOk`. -/
def CodeAr : Code → Prop
  | .expr m => ArityOk m
  | .actionEq _ | .lit _ | .pick _ | .setRes _ | .setErr _ | .halt | .skip => True
  | .uidIn _ _ t e | .typeIs _ _ t e | .seq t e | .cond t e | .handle t e => CodeAr t ∧ CodeAr e
  | .guard m t => ArityOk m ∧ CodeAr t

/-- `c` never falls through to what follows it: every path ends in `halt`. -/
def Nf : Code → Prop
  | .halt => True
  | .seq a b => Nf a ∨ Nf b
  | .uidIn _ _ t e | .typeIs _ _ t e | .cond t e | .handle t e => Nf t ∧ Nf e
  | _ => False

/-- The code in front of the body of `c`: the `jmpAct` of a `uidIn`, with a height assignment. -/
theorem withHead_hw {lits : Array Lit} {c : Code} {tbl : List (Nat × Nat)} {d : Nat}
    {body : List Instr} {base : Nat} {e0 e : Option Nat}
    (sh : AsmShape (base + headLen c) body (d :: tbl.map (·.2)))
    (hw : AsmHw (base + headLen c) body (d :: tbl.map (·.2)) e0 e) :
    Closed base (withHead lits c tbl d body) (base + (withHead lits c tbl d body).length)
      (fun _ => False) ∧ Hw base (withHead lits c tbl d body) e0 e := by
  cases c with
  | uidIn v us t el =>
    simp only [withHead, headLen] at sh hw ⊢
    obtain ⟨cl, hlab⟩ := sh
    have hcode : (Instr.jmpAct v (canonTbl lits tbl) d :: body) =
        [Instr.jmpAct v (canonTbl lits tbl) d] ++ body := rfl
    rw [hcode]
    have hsucc : ∀ s ∈ succs base (Instr.jmpAct v (canonTbl lits tbl) d),
        base + 1 ≤ s ∧ s ≤ base + 1 + body.length := by
      intro s hs
      simp only [succs, List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨e', he', rfl⟩
      · exact hlab _ (List.mem_cons_self)
      · exact hlab _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨e', mem_canonTbl he', rfl⟩))
    refine ⟨Closed.append (Closed.single (fun s hs => Or.inl ?_)) ?_, ?_⟩
    · have := hsucc s hs; simp only [List.length_append, List.length_singleton]; omega
    · exact cl.mono (by simp only [List.length_append, List.length_singleton]; omega) (fun _ h => h)
    · obtain ⟨H, ⟨h1, h2, h3⟩, hl⟩ := hw
      refine ⟨fun pc => if pc = base then e0 else H pc, by simp, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        rw [if_neg (by omega)]
        rw [show base + (1 + body.length) = base + 1 + body.length by omega]; exact h2
      · rw [HOk_append]
        constructor
        · intro idx j hj k' hk'
          have hidx : idx = 0 := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
          subst hidx
          have hj' : j = Instr.jmpAct v (canonTbl lits tbl) d := by simpa using hj.symm
          subst hj'
          simp only [Nat.add_zero, ↓reduceIte] at hk'
          refine ⟨trivial, by simp [eff], fun s hs => ⟨?_, ?_⟩⟩
          · have := hsucc s (by simpa using hs); omega
          · have h1 := hsucc s (by simpa using hs)
            show (if s = base then e0 else H s) = _
            rw [if_neg (by omega)]
            have hs' : H s = e0 := by
              have hs0 : s ∈ succs base (Instr.jmpAct v (canonTbl lits tbl) d) := by simpa using hs
              simp only [succs, List.mem_cons, List.mem_map] at hs0
              rcases hs0 with rfl | ⟨e', he', rfl⟩
              · exact hl _ (List.mem_cons_self)
              · exact hl _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨e', mem_canonTbl he', rfl⟩))
            rw [hs', hk']; try rfl
        · refine h3.congr (fun idx hidx => ?_) (fun idx j hj s hs hlt k' hk' => ?_)
          · show (if base + 1 + idx = base then e0 else H (base + 1 + idx)) = _
            rw [if_neg (by omega)]
          · show (if s = base then e0 else H s) = _
            rw [if_neg (by omega)]; exact hk'
  | expr _ | actionEq _ | typeIs _ _ _ _ | lit _ | pick _ | setRes _ | setErr _ | seq _ _ | cond _ _
  | handle _ _ | guard _ _ | halt | skip =>
    simp only [withHead, headLen, Nat.add_zero] at sh hw ⊢
    exact ⟨sh.1, hw.elim fun H h => ⟨H, h.1⟩⟩

theorem or_some_of_compat {e1 e2 : Option Nat} {k : Nat}
    (c : ∀ x y, e1 = some x → e2 = some y → x = y) (h : e2 = some k) : e1.or e2 = some k := by
  cases e1 with
  | none => simpa using h
  | some x => simp [c x k rfl h]

/-- The assignment of a branch: the first arm, the jump, the second arm, the join. -/
def dmH (b n m : Nat) (H1 H2 : Nat → Option Nat) (e1 e2 : Option Nat) : Nat → Option Nat :=
  fun pc => if pc < b + n then H1 pc else if pc = b + n then e1 else
    if pc < b + n + 1 + m then H2 pc else if pc = b + n + 1 + m then e1.or e2 else none

theorem dmH_arm1 {b n m : Nat} {H1 H2 : Nat → Option Nat} {e1 e2 : Option Nat} {pc : Nat}
    (h : pc < b + n) : dmH b n m H1 H2 e1 e2 pc = H1 pc := by
  unfold dmH; rw [if_pos h]

theorem dmH_jmp {b n m : Nat} {H1 H2 : Nat → Option Nat} {e1 e2 : Option Nat} :
    dmH b n m H1 H2 e1 e2 (b + n) = e1 := by
  unfold dmH; rw [if_neg (Nat.lt_irrefl _), if_pos rfl]

theorem dmH_arm2 {b n m : Nat} {H1 H2 : Nat → Option Nat} {e1 e2 : Option Nat} {pc : Nat}
    (h1 : b + n + 1 ≤ pc) (h2 : pc < b + n + 1 + m) : dmH b n m H1 H2 e1 e2 pc = H2 pc := by
  unfold dmH
  rw [if_neg (show ¬ pc < b + n by omega), if_neg (show pc ≠ b + n by omega), if_pos h2]

theorem dmH_end {b n m : Nat} {H1 H2 : Nat → Option Nat} {e1 e2 : Option Nat} :
    dmH b n m H1 H2 e1 e2 (b + n + 1 + m) = e1.or e2 := by
  unfold dmH
  rw [if_neg (show ¬ (b + n + 1 + m < b + n) by omega),
    if_neg (show b + n + 1 + m ≠ b + n by omega),
    if_neg (show ¬ (b + n + 1 + m < b + n + 1 + m) by omega), if_pos rfl]

/-- The body of a branch with no test in front: the first arm, a jump over the second, and the
    second, which is entered at the same height as the first. -/
theorem diamond {b k : Nat} {tc ec : List Instr} {e1 e2 : Option Nat} {H2 : Nat → Option Nat}
    (cltc : Closed b tc (b + tc.length) (fun _ => False))
    (clec : Closed (b + tc.length + 1) ec (b + tc.length + 1 + ec.length) (fun _ => False))
    (htc : Hw b tc (some k) e1) (hec : HwP H2 (b + tc.length + 1) ec (some k) e2)
    (compat : ∀ x y, e1 = some x → e2 = some y → x = y) :
    ∃ H, HwP H b (tc ++ [Instr.jmp (b + tc.length + 1 + ec.length)] ++ ec) (some k) (e1.or e2) ∧
      H (b + tc.length + 1) = some k ∧
      ∀ t, b + tc.length + 1 ≤ t → t ≤ b + tc.length + 1 + ec.length → H2 t = some k →
        H t = some k := by
  obtain ⟨H1, a1, a2, a3⟩ := htc
  obtain ⟨d1, d2, d3⟩ := hec
  have hmono : ∀ y, e2 = some y → e1.or e2 = some y := fun y hy => or_some_of_compat compat hy
  have hat : ∀ t, b + tc.length + 1 ≤ t → t ≤ b + tc.length + 1 + ec.length → H2 t = some k →
      dmH b tc.length ec.length H1 H2 e1 e2 t = some k := by
    intro t h1 h2 h3
    by_cases ht : t < b + tc.length + 1 + ec.length
    · rw [dmH_arm2 h1 ht]; exact h3
    · have : t = b + tc.length + 1 + ec.length := by omega
      subst this
      rw [dmH_end]; rw [d2] at h3; exact hmono k h3
  refine ⟨dmH b tc.length ec.length H1 H2 e1 e2, ⟨?_, ?_, ?_⟩, ?_, hat⟩
  · by_cases hlen : tc.length = 0
    · have h := dmH_jmp (b := b) (n := tc.length) (m := ec.length) (H1 := H1) (H2 := H2)
        (e1 := e1) (e2 := e2)
      have hb : b + tc.length = b := by omega
      rw [hb] at h; rw [h]
      simp only [hlen, Nat.add_zero] at a2; rw [← a2]; exact a1
    · rw [dmH_arm1 (by omega)]; exact a1
  · simp only [List.length_append, List.length_singleton]
    rw [show b + (tc.length + 1 + ec.length) = b + tc.length + 1 + ec.length by omega, dmH_end]
  · rw [List.append_assoc, HOk_append]
    constructor
    · refine a3.congr (fun idx hidx => ?_) (fun idx i hi s hs hlt k' hk' => ?_)
      · rw [dmH_arm1 (by omega)]
      · rcases cltc idx i s hi hs with h' | h'
        · by_cases hsl : s < b + tc.length
          · rw [dmH_arm1 hsl]; exact hk'
          · have : s = b + tc.length := by omega
            subst this
            rw [dmH_jmp, ← a2]; exact hk'
        · exact h'.elim
    · rw [HOk_append]
      constructor
      · intro idx j hj k' hk'
        have hidx : idx = 0 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
        subst hidx
        have hj' : j = Instr.jmp (b + tc.length + 1 + ec.length) := by simpa using hj.symm
        subst hj'
        simp only [Nat.add_zero] at hk'
        rw [dmH_jmp] at hk'
        refine ⟨trivial, by simp [eff], fun s hs => ⟨?_, ?_⟩⟩
        · simp only [succs, List.mem_singleton] at hs; subst hs; omega
        · simp only [succs, List.mem_singleton] at hs; subst hs
          rw [dmH_end, hk']; simp [eff, Option.some_or]
      · refine d3.congr (fun idx hidx => ?_) (fun idx i hi s hs hlt k' hk' => ?_)
        · rw [dmH_arm2 (by omega) (by omega)]
        · rcases clec idx i s hi hs with h' | h'
          · by_cases hsl : s < b + tc.length + 1 + ec.length
            · rw [dmH_arm2 (by omega) hsl]; exact hk'
            · have : s = b + tc.length + 1 + ec.length := by omega
              subst this
              rw [dmH_end]; rw [d2] at hk'; exact hmono k' hk'
          · exact h'.elim
  · by_cases hpos : 0 < ec.length
    · rw [dmH_arm2 (by omega) (by omega)]; exact d1
    · have h0 : ec.length = 0 := by omega
      have e : dmH b tc.length ec.length H1 H2 e1 e2 (b + tc.length + 1) = e1.or e2 := by
        have := dmH_end (b := b) (n := tc.length) (m := ec.length) (H1 := H1) (H2 := H2)
          (e1 := e1) (e2 := e2)
        rwa [show b + tc.length + 1 + ec.length = b + tc.length + 1 by omega] at this
      rw [e]
      apply hmono k
      rw [h0, Nat.add_zero] at d2
      rw [← d2]; exact d1

theorem AsmHw.ofHw {base : Nat} {code : List Instr} {e0 e : Option Nat} (hw : Hw base code e0 e) :
    AsmHw base code [base] e0 e := by
  obtain ⟨H, h1, h2, h3⟩ := hw
  exact ⟨H, ⟨h1, h2, h3⟩, fun t ht => by simp at ht; subst ht; exact h1⟩

theorem AsmShape.of_closed {base : Nat} {code : List Instr}
    (cl : Closed base code (base + code.length) (fun _ => False)) : AsmShape base code [base] :=
  ⟨cl, fun t ht => by simp at ht; subst ht; omega⟩

/-- A straight-line instruction at an optional entry height. -/
theorem Hw.stepO {base : Nat} {i : Instr} {h : Option Nat} (hs : Straight i)
    (ho : ∀ k, h = some k → OkI i k ∧ (eff i).1 ≤ k) :
    Hw base [i] h (h.map fun k => k - (eff i).1 + (eff i).2) := by
  cases h with
  | none => exact ⟨fun _ => none, rfl, rfl, fun idx j _ k hk => by simp at hk⟩
  | some k => exact Hw.step hs (ho k rfl).1 (ho k rfl).2

theorem Closed.straight {base : Nat} {i : Instr} (hs : Straight i) :
    Closed base [i] (base + 1) (fun _ => False) :=
  Closed.single (fun s hs' => by rw [hs.fall] at hs'; simp at hs'; left; omega)

theorem Closed.straights : ∀ {code : List Instr} {base : Nat}, (∀ i ∈ code, Straight i) →
    Closed base code (base + code.length) (fun _ => False)
  | [], base, _ => Closed.nil _ _ _
  | i :: is, base, h => by
    have h1 : Closed base [i] (base + 1) (fun _ => False) := Closed.straight (h i (by simp))
    have h2 := Closed.straights (base := base + 1) (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have h1' : Closed base [i] (base + (i :: is).length) (fun _ => False) :=
      h1.mono (by simp) (fun _ h => h)
    have h2' : Closed (base + [i].length) is (base + (i :: is).length) (fun _ => False) := by
      have := h2.mono (hi' := base + (i :: is).length) (by simp <;> omega) (fun _ h => h)
      simpa [Nat.add_comm 1] using this
    exact Closed.append h1' h2'

/-- Two blocks in a row, the second entered at `z1` if the first falls through. -/
theorem Hw.seqZ {base : Nat} {c1 c2 : List Instr} {h m : Option Nat} {z1 z2 : Nat}
    (cl : Closed base c1 (base + c1.length) (fun _ => False)) (hw1 : Hw base c1 h m)
    (hm : m = none ∨ m = some z1)
    (hw2 : m = some z1 → ∃ e, (e = none ∨ e = some z2) ∧ Hw (base + c1.length) c2 (some z1) e) :
    ∃ e, (e = none ∨ e = some z2) ∧ Hw base (c1 ++ c2) h e := by
  rcases hm with rfl | rfl
  · exact ⟨none, Or.inl rfl, Hw.seq cl hw1 Hw.ofNone⟩
  · obtain ⟨e, he, hw⟩ := hw2 rfl
    exact ⟨e, he, Hw.seq cl hw1 hw⟩

/-- `Hw.seqZ` that also says when the result does not fall through. -/
theorem Hw.seqZ' {base : Nat} {c1 c2 : List Instr} {h m : Option Nat} {z1 z2 : Nat} {N : Prop}
    (cl : Closed base c1 (base + c1.length) (fun _ => False)) (hw1 : Hw base c1 h m)
    (hm : m = none ∨ m = some z1)
    (hw2 : m = some z1 → ∃ e, (e = none ∨ e = some z2) ∧ (N → e = none) ∧
      Hw (base + c1.length) c2 (some z1) e) :
    ∃ e, (e = none ∨ e = some z2) ∧ ((m = none ∨ N) → e = none) ∧ Hw base (c1 ++ c2) h e := by
  rcases hm with rfl | rfl
  · exact ⟨none, Or.inl rfl, fun _ => rfl, Hw.seq cl hw1 Hw.ofNone⟩
  · obtain ⟨e, he, hn, hw⟩ := hw2 rfl
    exact ⟨e, he, fun h' => hn (h'.resolve_left (by simp)), Hw.seq cl hw1 hw⟩

theorem or_z {e1 e2 : Option Nat} {z : Nat} (h1 : e1 = none ∨ e1 = some z)
    (h2 : e2 = none ∨ e2 = some z) : e1.or e2 = none ∨ e1.or e2 = some z := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp

theorem compat_z {e1 e2 : Option Nat} {z : Nat} (h1 : e1 = none ∨ e1 = some z)
    (h2 : e2 = none ∨ e2 = some z) : ∀ a b, e1 = some a → e2 = some b → a = b := by
  intro a b ha hb
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all

/-- A test and two arms: the test `cc` falls through to the first arm and jumps to the second. -/
theorem branch_hw {b k h z : Nat} {cc ti ei : List Instr}
    (clc : Closed b cc (b + cc.length) (· = b + cc.length + ti.length + 1))
    (cli : Closed (b + cc.length) ti (b + cc.length + ti.length) (fun _ => False))
    (cle : Closed (b + cc.length + ti.length + 1) ei (b + cc.length + ti.length + 1 + ei.length)
      (fun _ => False))
    (hposc : 0 < cc.length)
    (hcc : HwC b cc (b + cc.length + ti.length + 1) (some k) (some h) (some k))
    (ht : ∃ e1, (e1 = none ∨ e1 = some z) ∧ Hw (b + cc.length) ti (some k) e1)
    (he : ∃ e2, (e2 = none ∨ e2 = some z) ∧ Hw (b + cc.length + ti.length + 1) ei (some k) e2) :
    Closed b (branchCode b cc ti ei) (b + (branchCode b cc ti ei).length) (fun _ => False) ∧
    ∃ e, (e = none ∨ e = some z) ∧ AsmHw b (branchCode b cc ti ei) [b] (some h) e := by
  obtain ⟨e1, he1, hw1⟩ := ht
  obtain ⟨e2, he2, hw2⟩ := he
  exact ⟨Closed.branch clc cli cle, e1.or e2, or_z he1 he2,
    AsmHw.ofHw (Hw.branchAny clc cli cle hposc hcc hw1 hw2 (compat_z he1 he2))⟩

/-- A test of an expression with the arm after it: the jump skips the arm. -/
theorem guard_hw {b k : Nat} {ci ti : List Instr} {m : Option Nat}
    (clci : Closed b ci (b + ci.length) (fun _ => False))
    (clti : Closed (b + ci.length + 1) ti (b + ci.length + 1 + ti.length) (fun _ => False))
    (hci : Hw b ci (some k) m) (hm : m = none ∨ m = some (k + 1))
    (hti : m = some (k + 1) → ∃ e, (e = none ∨ e = some k) ∧
      Hw (b + ci.length + 1) ti (some k) e) :
    ∃ e, (e = none ∨ e = some k) ∧
      Hw b (ci ++ [Instr.jmpIfFalse (b + ci.length + 1 + ti.length)] ++ ti) (some k) e := by
  rw [List.append_assoc]
  rcases hm with rfl | rfl
  · exact ⟨none, Or.inl rfl, Hw.seq clci hci Hw.ofNone⟩
  · obtain ⟨e, he, hw⟩ := hti rfl
    by_cases hpos : 0 < ti.length
    · have h1 := hci.toC (l := b + ci.length + 1 + ti.length) (ht := some k) clci (by omega)
      have h2 : HwC (b + ci.length) [Instr.jmpIfFalse (b + ci.length + 1 + ti.length)]
          (b + ci.length + 1 + ti.length) (some k) (some (k + 1)) (some k) :=
        HwC.jf (by omega)
      have hcl1 : Closed b ci (b + ci.length) (· = b + ci.length + 1 + ti.length) :=
        clci.mono (by omega) (fun _ h => h.elim)
      have h3 := HwC.seq hcl1 (by simp <;> omega) (fun a b h1 h2 => by simp_all) h1 h2
      simp only [Option.some_or] at h3
      have hcl2 : Closed b (ci ++ [Instr.jmpIfFalse (b + ci.length + 1 + ti.length)])
          (b + (ci ++ [Instr.jmpIfFalse (b + ci.length + 1 + ti.length)]).length)
          (· = b + ci.length + 1 + ti.length) := by
        refine Closed.append (clci.mono (by simp <;> omega) (fun _ h => h.elim))
          (Closed.single (fun s hs => ?_))
        simp only [succs, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · right; rfl
        · left; simp <;> omega
      have h4 := Hw.join_end (c1 := ci ++ [Instr.jmpIfFalse (b + ci.length + 1 + ti.length)])
        (c2 := ti) (l := b + ci.length + 1 + ti.length) (ht := some k) (h := some k) (m := some k)
        (e2 := e) hcl2 (by simpa [Nat.add_assoc] using clti) (by simp <;> omega) (by simp) h3
        (by simpa [Nat.add_assoc] using hw) (fun a b h1 h2 => by
          rcases he with rfl | rfl <;> simp_all)
      refine ⟨some k, Or.inr rfl, ?_⟩
      have := h4
      rw [show (some k).or e = some k from by cases e <;> simp] at this
      simpa [List.append_assoc] using this
    · have h0 : ti = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h0
      have := Hw.seq clci hci (Hw.jfNext (base := b + ci.length) (k := k))
      exact ⟨some k, Or.inr rfl, by simpa using this⟩

theorem Closed.diamond {b : Nat} {tc ec : List Instr}
    (cltc : Closed b tc (b + tc.length) (fun _ => False))
    (clec : Closed (b + tc.length + 1) ec (b + tc.length + 1 + ec.length) (fun _ => False)) :
    Closed b (tc ++ [Instr.jmp (b + tc.length + 1 + ec.length)] ++ ec)
      (b + (tc ++ [Instr.jmp (b + tc.length + 1 + ec.length)] ++ ec).length) (fun _ => False) := by
  simp only [List.length_append, List.length_singleton]
  rw [List.append_assoc]
  refine Closed.append (cltc.mono (by omega) (fun _ h => h)) (Closed.append ?_ ?_)
  · refine Closed.single (fun s hs => ?_)
    simp only [succs, List.mem_singleton] at hs
    left; omega
  · have := clec.mono (hi' := b + (tc.length + 1 + ec.length)) (by omega) (fun _ h => h)
    simpa [Nat.add_assoc] using this

/-- The arms of a `uidIn`: the jump table of the head reaches the labels `Lb`. -/
theorem diamond_asm {b k z : Nat} {tc ec : List Instr} {e1 e2 : Option Nat} {H2 : Nat → Option Nat}
    {Lb : List Nat}
    (cltc : Closed b tc (b + tc.length) (fun _ => False))
    (clec : Closed (b + tc.length + 1) ec (b + tc.length + 1 + ec.length) (fun _ => False))
    (htc : Hw b tc (some k) e1) (he1 : e1 = none ∨ e1 = some z) (he2 : e2 = none ∨ e2 = some z)
    (hp2 : HwP H2 (b + tc.length + 1) ec (some k) e2)
    (hLb : ∀ t ∈ Lb, t = b ∨ t = b + tc.length + 1 ∨
      (b + tc.length + 1 ≤ t ∧ t ≤ b + tc.length + 1 + ec.length ∧ H2 t = some k)) :
    AsmHw b (tc ++ [Instr.jmp (b + tc.length + 1 + ec.length)] ++ ec) Lb (some k) (e1.or e2) := by
  obtain ⟨H, hp, hmid, hag⟩ := diamond cltc clec htc hp2 (compat_z he1 he2)
  refine ⟨H, hp, fun t ht => ?_⟩
  rcases hLb t ht with rfl | rfl | ⟨h1, h2, h3⟩
  · exact hp.1
  · exact hmid
  · exact hag t h1 h2 h3

theorem uid_merged_shape {b : Nat} {ti eb : List Instr} {ed : Nat} {et : List (Nat × Nat)}
    {ur : List Nat}
    (ct : Closed b ti (b + ti.length) (fun _ => False))
    (she : AsmShape (b + ti.length + 1) eb (ed :: et.map (·.2))) :
    AsmShape b (ti ++ [Instr.jmp (b + ti.length + 1 + eb.length)] ++ eb)
      (ed :: (ur.map (fun x => (x, b)) ++ et).map (·.2)) := by
  refine ⟨Closed.diamond ct she.1, fun t ht => ?_⟩
  simp only [List.length_append, List.length_singleton]
  simp only [List.map_append, List.map_map, List.mem_cons, List.mem_append, List.mem_map] at ht
  rcases ht with rfl | (⟨x, _, rfl⟩ | ⟨p, hp, rfl⟩)
  · have := she.2 _ List.mem_cons_self; omega
  · simp
  · have := she.2 _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩)); omega

theorem uid_merged_hw {b k z : Nat} {ti eb : List Instr} {ed : Nat} {et : List (Nat × Nat)}
    {ur : List Nat} {e1 : Option Nat} {N1 N2 : Prop}
    (ct : Closed b ti (b + ti.length) (fun _ => False))
    (she : AsmShape (b + ti.length + 1) eb (ed :: et.map (·.2)))
    (htc : Hw b ti (some k) e1) (he1 : e1 = none ∨ e1 = some z) (hn1 : N1 → e1 = none)
    (hasm : ∃ e2, (e2 = none ∨ e2 = some z) ∧ (N2 → e2 = none) ∧
      AsmHw (b + ti.length + 1) eb (ed :: et.map (·.2)) (some k) e2) :
    ∃ e, (e = none ∨ e = some z) ∧ (N1 ∧ N2 → e = none) ∧
      AsmHw b (ti ++ [Instr.jmp (b + ti.length + 1 + eb.length)] ++ eb)
        (ed :: (ur.map (fun x => (x, b)) ++ et).map (·.2)) (some k) e := by
  obtain ⟨e2, he2, hn2, H2, hp2, hl2⟩ := hasm
  refine ⟨e1.or e2, or_z he1 he2, fun hN => by rw [hn1 hN.1, hn2 hN.2]; rfl,
    diamond_asm ct she.1 htc he1 he2 hp2 (fun t ht => ?_)⟩
  simp only [List.map_append, List.map_map, List.mem_cons, List.mem_append, List.mem_map] at ht
  rcases ht with rfl | (⟨x, _, rfl⟩ | ⟨p, hp, rfl⟩)
  · exact Or.inr (Or.inr ⟨(she.2 _ List.mem_cons_self).1, (she.2 _ List.mem_cons_self).2,
    hl2 _ List.mem_cons_self⟩)
  · exact Or.inl rfl
  · have hm : p.2 ∈ ed :: et.map (·.2) := List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩)
    exact Or.inr (Or.inr ⟨(she.2 _ hm).1, (she.2 _ hm).2, hl2 _ hm⟩)

theorem uid_plain_shape {b : Nat} {ti ei : List Instr} {ur : List Nat}
    (ct : Closed b ti (b + ti.length) (fun _ => False))
    (cei : Closed (b + ti.length + 1) ei (b + ti.length + 1 + ei.length) (fun _ => False)) :
    AsmShape b (ti ++ [Instr.jmp (b + ti.length + 1 + ei.length)] ++ ei)
      ((b + ti.length + 1) :: (ur.map (fun x => (x, b))).map (·.2)) := by
  refine ⟨Closed.diamond ct cei, fun t ht => ?_⟩
  simp only [List.length_append, List.length_singleton]
  simp only [List.map_map, List.mem_cons, List.mem_map] at ht
  rcases ht with rfl | ⟨x, _, rfl⟩
  · omega
  · simp

theorem uid_plain_hw {b k z : Nat} {ti ei : List Instr} {ur : List Nat} {e1 e2 : Option Nat}
    {N1 N2 : Prop}
    (ct : Closed b ti (b + ti.length) (fun _ => False))
    (cei : Closed (b + ti.length + 1) ei (b + ti.length + 1 + ei.length) (fun _ => False))
    (htc : Hw b ti (some k) e1) (he1 : e1 = none ∨ e1 = some z) (hn1 : N1 → e1 = none)
    (hec : Hw (b + ti.length + 1) ei (some k) e2) (he2 : e2 = none ∨ e2 = some z)
    (hn2 : N2 → e2 = none) :
    ∃ e, (e = none ∨ e = some z) ∧ (N1 ∧ N2 → e = none) ∧
      AsmHw b (ti ++ [Instr.jmp (b + ti.length + 1 + ei.length)] ++ ei)
        ((b + ti.length + 1) :: (ur.map (fun x => (x, b))).map (·.2)) (some k) e := by
  obtain ⟨H2, hp2⟩ := hec
  refine ⟨e1.or e2, or_z he1 he2, fun hN => by rw [hn1 hN.1, hn2 hN.2]; rfl,
    diamond_asm ct cei htc he1 he2 hp2 (fun t ht => ?_)⟩
  simp only [List.map_map, List.mem_cons, List.mem_map] at ht
  rcases ht with rfl | ⟨x, _, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

theorem asmX_hw : ∀ (c : Code) {lits : Array Lit} {b : Nat} {lits' : Array Lit}
    {tbl : List (Nat × Nat)} {d : Nat} {body : List Instr},
    CodeAr c → asmX lits b c = .ok (lits', tbl, d, body) →
    AsmShape b body (d :: tbl.map (·.2)) ∧
    ∀ k z, Cht c k z → ∃ e, (e = none ∨ e = some z) ∧ (Nf c → e = none) ∧
      AsmHw b body (d :: tbl.map (·.2)) (some k) e
  | .expr m, lits, b, lits', tbl, d, body, hA, h => by
    simp only [asmX] at h
    obtain ⟨⟨l, ci⟩, h₁, h⟩ := Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hE : EH b ci (CtxOk []) := compileAtL_hw (m := m) hA h₁
    refine ⟨AsmShape.of_closed hE.1, fun k z hc => ?_⟩
    cases hc
    obtain ⟨e, he, hw⟩ := hE.2.2 k (by intro p hp; simp at hp)
    exact ⟨e, he, fun hn => hn.elim, AsmHw.ofHw hw⟩
  | .actionEq uid, lits, b, lits', tbl, d, body, hA, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨AsmShape.of_closed ?_, fun k z hc => ?_⟩
    · exact Closed.straights (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> trivial)
    · cases hc
      refine ⟨some (k + 1), Or.inr rfl, fun hn => hn.elim, AsmHw.ofHw ?_⟩
      have h1 := Hw.step (base := b) (i := Instr.loadVar .action) (k := k) trivial trivial (by simp [eff])
      have h2 := Hw.step (base := b + 1) (i := Instr.pushUid (internLitA lits (.uid uid)).2) (k := k + 1) trivial
        trivial (by simp [eff])
      have h3 := Hw.step (base := b + 1 + 1) (i := Instr.eq) (k := k + 1 + 1) trivial trivial (by simp [eff])
      simp only [eff] at h1 h2 h3
      have := Hw.seq (Closed.straight (i := Instr.loadVar .action) trivial) h1
        (Hw.seq (Closed.straight (base := b + 1) (i := Instr.pushUid (internLitA lits (.uid uid)).2) trivial) h2 h3)
      simpa using this
  | .lit v, lits, b, lits', tbl, d, body, hA, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨AsmShape.of_closed (Closed.straight (i := Instr.pushBool v) trivial), fun k z hc => ?_⟩
    cases hc
    have := Hw.step (base := b) (i := Instr.pushBool v) (k := k) trivial trivial (by simp [eff])
    exact ⟨some (k + 1), Or.inr rfl, fun hn => hn.elim, AsmHw.ofHw (by simpa [eff] using this)⟩
  | .pick dd, lits, b, lits', tbl, d, body, hA, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨AsmShape.of_closed (Closed.straight (i := Instr.pick dd) trivial), fun k z hc => ?_⟩
    cases hc with
    | pick hd =>
      have := Hw.step (base := b) (i := Instr.pick dd) (k := k) trivial hd (by simp [eff])
      exact ⟨some (k + 1), Or.inr rfl, fun hn => hn.elim, AsmHw.ofHw (by simpa [eff] using this)⟩
  | .setRes j, lits, b, lits', tbl, d, body, hA, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨AsmShape.of_closed (Closed.straight (i := Instr.setRes j) trivial), fun k z hc => ?_⟩
    obtain ⟨k0, rfl, hz⟩ := Cht.setRes_inv hc
    have := Hw.step (base := b) (i := Instr.setRes j) (k := k0 + 1) trivial trivial (by simp [eff])
    exact ⟨some k0, Or.inr (by rw [hz]), fun hn => hn.elim, AsmHw.ofHw (by simpa [eff] using this)⟩
  | .setErr j, lits, b, lits', tbl, d, body, hA, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨AsmShape.of_closed (Closed.straight (i := Instr.setErr j) trivial), fun k z hc => ?_⟩
    have hz : z = k := by cases hc; rfl
    have := Hw.step (base := b) (i := Instr.setErr j) (k := k) trivial trivial (by simp [eff])
    exact ⟨some k, Or.inr (by rw [hz]), fun hn => hn.elim, AsmHw.ofHw (by simpa [eff] using this)⟩
  | .halt, lits, b, lits', tbl, d, body, hA, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨AsmShape.of_closed (Closed.single (fun s hs => by simp [succs] at hs)),
      fun k z hc => ?_⟩
    exact ⟨none, Or.inl rfl, fun _ => rfl, AsmHw.ofHw (Hw.term (i := Instr.halt) (k := k) (fun pc => rfl) trivial
      (by simp [eff]) none)⟩
  | .skip, lits, b, lits', tbl, d, body, hA, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨AsmShape.of_closed (Closed.nil _ _ _), fun k z hc => ?_⟩
    cases hc
    exact ⟨some k, Or.inr rfl, fun hn => hn.elim, AsmHw.ofHw Hw.nil⟩
  | .seq x y, lits, b, lits', tbl, d, body, hA, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := Compiler.except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨shx, hx⟩ := asmX_hw x hA.1 h₁
    obtain ⟨shy, hy⟩ := asmX_hw y hA.2 h₂
    have cx := (withHead_hw (lits := l₁) (base := b) shx AsmHw.ofNone).1
    have cy := (withHead_hw (lits := l₂) (base := b + (withHead l₁ x xt xd xb).length) shy
      AsmHw.ofNone).1
    refine ⟨AsmShape.of_closed (Closed.append (cx.mono (by simp <;> omega) (fun _ h => h))
      (cy.mono (by simp <;> omega) (fun _ h => h))), fun k z hc => ?_⟩
    obtain ⟨z1, hc1, hc2⟩ := Cht.seq_inv hc
    obtain ⟨e1, he1, hn1, hw1⟩ := hx k z1 hc1
    have w1 := (withHead_hw (lits := l₁) (base := b) shx hw1).2
    obtain ⟨e, he, hn, hw⟩ := Hw.seqZ' (N := Nf y) (z1 := z1) (z2 := z) cx w1 he1 (fun _ => by
      obtain ⟨e2, he2, hn2, hw2⟩ := hy z1 z hc2
      exact ⟨e2, he2, hn2, (withHead_hw (lits := l₂)
        (base := b + (withHead l₁ x xt xd xb).length) shy hw2).2⟩)
    exact ⟨e, he, fun hN => hn (hN.elim (fun a => Or.inl (hn1 a)) Or.inr), AsmHw.ofHw hw⟩
  | .cond t e, lits, b, lits', tbl, d, body, hA, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := Compiler.except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨sht, ht⟩ := asmX_hw t hA.1 h₁
    obtain ⟨she, he⟩ := asmX_hw e hA.2 h₂
    generalize hti : withHead l₁ t tt td tb = ti at *
    generalize hei : withHead l₂ e et ed eb = ei at *
    have ct : Closed (b + 1) ti (b + 1 + ti.length) (fun _ => False) := by
      rw [← hti]; exact (withHead_hw (lits := l₁) (base := b + 1) sht AsmHw.ofNone).1
    have ce : Closed (b + 1 + ti.length + 1) ei (b + 1 + ti.length + 1 + ei.length)
        (fun _ => False) := by
      rw [← hei]; exact (withHead_hw (lits := l₂) (base := b + 1 + ti.length + 1) she
        AsmHw.ofNone).1
    have clc : Closed b [Instr.jmpIfFalse (b + 1 + ti.length + 1)] (b + [Instr.jmpIfFalse
        (b + 1 + ti.length + 1)].length) (· = b + [Instr.jmpIfFalse (b + 1 + ti.length + 1)].length +
        ti.length + 1) :=
      Closed.single (fun s hs => by
        simp only [succs, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · right; simp
        · left; simp)
    have hcode : [Instr.jmpIfFalse (b + 1 + ti.length + 1)] ++ ti ++
        [Instr.jmp (b + 1 + ti.length + 1 + ei.length)] ++ ei =
        branchCode b [Instr.jmpIfFalse (b + 1 + ti.length + 1)] ti ei := by
      simp [branchCode]
    rw [hcode]
    have ct' : Closed (b + [Instr.jmpIfFalse (b + 1 + ti.length + 1)].length) ti
        (b + [Instr.jmpIfFalse (b + 1 + ti.length + 1)].length + ti.length) (fun _ => False) := by
      simpa using ct
    have ce' : Closed (b + [Instr.jmpIfFalse (b + 1 + ti.length + 1)].length + ti.length + 1) ei
        (b + [Instr.jmpIfFalse (b + 1 + ti.length + 1)].length + ti.length + 1 + ei.length)
        (fun _ => False) := by
      simpa using ce
    refine ⟨AsmShape.of_closed (Closed.branch clc ct' ce'), fun k z hc => ?_⟩
    obtain ⟨k0, rfl, hc1, hc2⟩ := Cht.cond_inv hc
    obtain ⟨e1, he1, hn1, hw1⟩ := ht k0 z hc1
    obtain ⟨e2, he2, hn2, hw2⟩ := he k0 z hc2
    have hw1' : Hw (b + [Instr.jmpIfFalse (b + 1 + ti.length + 1)].length) ti (some k0) e1 := by
      rw [← hti]; simpa using (withHead_hw (lits := l₁) (base := b + 1) sht hw1).2
    have hw2' : Hw (b + [Instr.jmpIfFalse (b + 1 + ti.length + 1)].length + ti.length + 1) ei
        (some k0) e2 := by
      rw [← hei]; simpa using (withHead_hw (lits := l₂) (base := b + 1 + ti.length + 1) she hw2).2
    have hcc : HwC b [Instr.jmpIfFalse (b + 1 + ti.length + 1)]
        (b + [Instr.jmpIfFalse (b + 1 + ti.length + 1)].length + ti.length + 1) (some k0)
        (some (k0 + 1)) (some k0) := by
      simpa using HwC.jf (base := b) (l := b + 1 + ti.length + 1) (k := k0) (by omega)
    exact ⟨e1.or e2, or_z he1 he2, fun hN => by rw [hn1 hN.1, hn2 hN.2]; rfl, AsmHw.ofHw
      (Hw.branchAny clc ct' ce' (by simp) hcc hw1' hw2' (compat_z he1 he2))⟩
  | .typeIs v ety t e, lits, b, lits', tbl, d, body, hA, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := Compiler.except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨sht, ht⟩ := asmX_hw t hA.1 h₁
    obtain ⟨she, he⟩ := asmX_hw e hA.2 h₂
    generalize hti : withHead l₁ t tt td tb = ti at *
    generalize hei : withHead l₂ e et ed eb = ei at *
    have ct : Closed (b + 3) ti (b + 3 + ti.length) (fun _ => False) := by
      rw [← hti]; exact (withHead_hw (lits := l₁) (base := b + 3) sht AsmHw.ofNone).1
    have ce : Closed (b + 3 + ti.length + 1) ei (b + 3 + ti.length + 1 + ei.length)
        (fun _ => False) := by
      rw [← hei]; exact (withHead_hw (lits := l₂) (base := b + 3 + ti.length + 1) she
        AsmHw.ofNone).1
    have clc : Closed (b + 2) [Instr.jmpIfFalse (b + 3 + ti.length + 1)] (b + 2 + 1)
        (· = b + 2 + 1 + ti.length + 1) :=
      Closed.single (fun s hs => by
        simp only [succs, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · right; omega
        · left; omega)
    have hcode : [Instr.loadVar v, Instr.isType ety, Instr.jmpIfFalse (b + 3 + ti.length + 1)] ++ ti ++
        [Instr.jmp (b + 3 + ti.length + 1 + ei.length)] ++ ei =
        [Instr.loadVar v, Instr.isType ety] ++
          branchCode (b + 2) [Instr.jmpIfFalse (b + 3 + ti.length + 1)] ti ei := by
      simp [branchCode]
    rw [hcode]
    have ct' : Closed (b + 2 + [Instr.jmpIfFalse (b + 3 + ti.length + 1)].length) ti
        (b + 2 + [Instr.jmpIfFalse (b + 3 + ti.length + 1)].length + ti.length) (fun _ => False) := by
      simpa using ct
    have ce' : Closed (b + 2 + [Instr.jmpIfFalse (b + 3 + ti.length + 1)].length + ti.length + 1) ei
        (b + 2 + [Instr.jmpIfFalse (b + 3 + ti.length + 1)].length + ti.length + 1 + ei.length)
        (fun _ => False) := by
      simpa using ce
    have clc' : Closed (b + 2) [Instr.jmpIfFalse (b + 3 + ti.length + 1)]
        (b + 2 + [Instr.jmpIfFalse (b + 3 + ti.length + 1)].length)
        (· = b + 2 + [Instr.jmpIfFalse (b + 3 + ti.length + 1)].length + ti.length + 1) := by
      simpa using clc
    have hpre : Closed b [Instr.loadVar v, Instr.isType ety] (b + 2) (fun _ => False) :=
      Closed.straights (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> trivial)
    have hbr := Closed.branch clc' ct' ce'
    have hshape : Closed b ([Instr.loadVar v, Instr.isType ety] ++
        branchCode (b + 2) [Instr.jmpIfFalse (b + 3 + ti.length + 1)] ti ei)
        (b + ([Instr.loadVar v, Instr.isType ety] ++
        branchCode (b + 2) [Instr.jmpIfFalse (b + 3 + ti.length + 1)] ti ei).length)
        (fun _ => False) := by
      have hlen : ([Instr.loadVar v, Instr.isType ety] ++
        branchCode (b + 2) [Instr.jmpIfFalse (b + 3 + ti.length + 1)] ti ei).length =
        2 + (branchCode (b + 2) [Instr.jmpIfFalse (b + 3 + ti.length + 1)] ti ei).length := by
        simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
      rw [hlen]
      refine Closed.append (hpre.mono (by simp <;> omega) (fun _ h => h)) ?_
      have := hbr.mono (hi' := b + (2 + (branchCode (b + 2) [Instr.jmpIfFalse
        (b + 3 + ti.length + 1)] ti ei).length)) (by omega) (fun _ h => h)
      simpa using this
    refine ⟨AsmShape.of_closed hshape, fun k z hc => ?_⟩
    obtain ⟨hc1, hc2⟩ := Cht.typeIs_inv hc
    obtain ⟨e1, he1, hn1, hw1⟩ := ht k z hc1
    obtain ⟨e2, he2, hn2, hw2⟩ := he k z hc2
    have hw1' : Hw (b + 2 + [Instr.jmpIfFalse (b + 3 + ti.length + 1)].length) ti (some k) e1 := by
      rw [← hti]; simpa using (withHead_hw (lits := l₁) (base := b + 3) sht hw1).2
    have hw2' : Hw (b + 2 + [Instr.jmpIfFalse (b + 3 + ti.length + 1)].length + ti.length + 1) ei
        (some k) e2 := by
      rw [← hei]; simpa using (withHead_hw (lits := l₂) (base := b + 3 + ti.length + 1) she hw2).2
    have hcc : HwC (b + 2) [Instr.jmpIfFalse (b + 3 + ti.length + 1)]
        (b + 2 + [Instr.jmpIfFalse (b + 3 + ti.length + 1)].length + ti.length + 1) (some k)
        (some (k + 1)) (some k) := by
      simpa [Nat.add_assoc] using HwC.jf (base := b + 2) (l := b + 3 + ti.length + 1) (k := k)
        (by omega)
    have hbw := Hw.branchAny clc' ct' ce' (by simp) hcc hw1' hw2' (compat_z he1 he2)
    have s1 := Hw.step (base := b) (i := Instr.loadVar v) (k := k) trivial trivial (by simp [eff])
    have s2 := Hw.step (base := b + 1) (i := Instr.isType ety) (k := k + 1) trivial trivial
      (by simp [eff])
    simp only [eff] at s1 s2
    have hpair := Hw.seq (Closed.straight (i := Instr.loadVar v) trivial) s1
      (by simpa using s2)
    have hall := Hw.seq (hpre.mono (by simp) (fun _ h => h)) (by simpa using hpair) (by simpa using hbw)
    exact ⟨e1.or e2, or_z he1 he2, fun hN => by rw [hn1 hN.1, hn2 hN.2]; rfl,
      AsmHw.ofHw (by simpa using hall)⟩
  | .guard m t, lits, b, lits', tbl, d, body, hA, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, ci⟩, h₁, h⟩ := Compiler.except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, tt, td, tb⟩, h₂, h⟩ := Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hE : EH b ci (CtxOk []) := compileAtL_hw (m := m) hA.1 h₁
    obtain ⟨sht, ht⟩ := asmX_hw t hA.2 h₂
    generalize hti : withHead l₂ t tt td tb = ti at *
    have ct : Closed (b + ci.length + 1) ti (b + ci.length + 1 + ti.length) (fun _ => False) := by
      rw [← hti]; exact (withHead_hw (lits := l₂) (base := b + ci.length + 1) sht AsmHw.ofNone).1
    have clj : Closed (b + ci.length) [Instr.jmpIfFalse (b + ci.length + 1 + ti.length)]
        (b + ci.length + 1 + ti.length) (fun _ => False) :=
      Closed.single (fun s hs => by
        simp only [succs, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> left <;> omega)
    have hshape : Closed b (ci ++ [Instr.jmpIfFalse (b + ci.length + 1 + ti.length)] ++ ti)
        (b + (ci ++ [Instr.jmpIfFalse (b + ci.length + 1 + ti.length)] ++ ti).length)
        (fun _ => False) := by
      simp only [List.length_append, List.length_singleton]
      refine Closed.append (Closed.append (hE.1.mono (by omega) (fun _ h => h))
        (clj.mono (by omega) (fun _ h => h))) ?_
      simpa [Nat.add_assoc] using ct.mono (hi' := b + (ci.length + 1 + ti.length))
        (by omega) (fun _ h => h)
    refine ⟨AsmShape.of_closed hshape, fun k z hc => ?_⟩
    obtain ⟨hz, hc1⟩ := Cht.guard_inv hc
    subst hz
    obtain ⟨m0, hm0, hw0⟩ := hE.2.2 z (by intro p hp; simp at hp)
    obtain ⟨e, he, hw⟩ := guard_hw hE.1 ct hw0 hm0 (fun _ => by
      obtain ⟨e1, he1, _, hw1⟩ := ht z z hc1
      exact ⟨e1, he1, by rw [← hti]; exact (withHead_hw (lits := l₂)
        (base := b + ci.length + 1) sht hw1).2⟩)
    exact ⟨e, he, fun hn => hn.elim, AsmHw.ofHw hw⟩
  | .handle x hh, lits, b, lits', tbl, d, body, hA, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := Compiler.except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, ht, hd, hb⟩, h₂, h⟩ := Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨shx, hx⟩ := asmX_hw x hA.1 h₁
    obtain ⟨shh, hhh⟩ := asmX_hw hh hA.2 h₂
    generalize hxi : withHead l₁ x xt xd xb = xi at *
    generalize hhi : withHead l₂ hh ht hd hb = hi at *
    have cx : Closed (b + 1) xi (b + 1 + xi.length) (fun _ => False) := by
      rw [← hxi]; exact (withHead_hw (lits := l₁) (base := b + 1) shx AsmHw.ofNone).1
    have chh : Closed (b + 1 + xi.length + 2) hi (b + 1 + xi.length + 2 + hi.length)
        (fun _ => False) := by
      rw [← hhi]; exact (withHead_hw (lits := l₂) (base := b + 1 + xi.length + 2) shh
        AsmHw.ofNone).1
    have ctc : Closed (b + 1) (xi ++ [Instr.tryEnd]) (b + 1 + (xi ++ [Instr.tryEnd]).length)
        (fun _ => False) :=
      Closed.append (cx.mono (by simp <;> omega) (fun _ h => h)) (Closed.straight (i := Instr.tryEnd) trivial
        |>.mono (by simp <;> omega) (fun _ h => h))
    have clc : Closed b [Instr.tryBeg (b + 1 + xi.length + 2)] (b + 1)
        (· = b + 1 + (xi ++ [Instr.tryEnd]).length + 1) :=
      Closed.single (fun s hs => by
        simp only [succs, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · right; simp <;> omega
        · left; simp <;> omega)
    have hcode : [Instr.tryBeg (b + 1 + xi.length + 2)] ++ xi ++ [Instr.tryEnd,
        Instr.jmp (b + 1 + xi.length + 2 + hi.length)] ++ hi =
        branchCode b [Instr.tryBeg (b + 1 + xi.length + 2)] (xi ++ [Instr.tryEnd]) hi := by
      simp [branchCode] <;> omega
    rw [hcode]
    have clc' : Closed b [Instr.tryBeg (b + 1 + xi.length + 2)]
        (b + [Instr.tryBeg (b + 1 + xi.length + 2)].length)
        (· = b + [Instr.tryBeg (b + 1 + xi.length + 2)].length + (xi ++ [Instr.tryEnd]).length + 1) := by
      simpa [Nat.add_assoc] using clc
    have ctc' : Closed (b + [Instr.tryBeg (b + 1 + xi.length + 2)].length) (xi ++ [Instr.tryEnd])
        (b + [Instr.tryBeg (b + 1 + xi.length + 2)].length + (xi ++ [Instr.tryEnd]).length)
        (fun _ => False) := by
      simpa [Nat.add_assoc] using ctc
    have chh' : Closed (b + [Instr.tryBeg (b + 1 + xi.length + 2)].length +
        (xi ++ [Instr.tryEnd]).length + 1) hi
        (b + [Instr.tryBeg (b + 1 + xi.length + 2)].length + (xi ++ [Instr.tryEnd]).length + 1 +
        hi.length) (fun _ => False) := by
      have : b + [Instr.tryBeg (b + 1 + xi.length + 2)].length + (xi ++ [Instr.tryEnd]).length + 1 =
          b + 1 + xi.length + 2 := by simp <;> omega
      rw [this]; exact chh
    refine ⟨AsmShape.of_closed (Closed.branch clc' ctc' chh'), fun k z hc => ?_⟩
    obtain ⟨rfl, hc1, hc2⟩ := Cht.handle_inv hc
    obtain ⟨e1, he1, hn1, hw1⟩ := hx 0 z hc1
    obtain ⟨e2, he2, hn2, hw2⟩ := hhh 0 z hc2
    have w1 : Hw (b + 1) xi (some 0) e1 := by
      rw [← hxi]; exact (withHead_hw (lits := l₁) (base := b + 1) shx hw1).2
    have w2 : Hw (b + 1 + xi.length + 2) hi (some 0) e2 := by
      rw [← hhi]; exact (withHead_hw (lits := l₂) (base := b + 1 + xi.length + 2) shh hw2).2
    have wend := Hw.stepO (base := b + 1 + xi.length) (i := Instr.tryEnd) (h := e1) trivial
      (fun k hk => ⟨trivial, by simp [eff]⟩)
    have wtc : Hw (b + 1) (xi ++ [Instr.tryEnd]) (some 0) e1 := by
      have := Hw.seq cx w1 (by simpa [eff] using wend)
      exact this
    have wtc' : Hw (b + [Instr.tryBeg (b + 1 + xi.length + 2)].length) (xi ++ [Instr.tryEnd])
        (some 0) e1 := by simpa using wtc
    have wh' : Hw (b + [Instr.tryBeg (b + 1 + xi.length + 2)].length +
        (xi ++ [Instr.tryEnd]).length + 1) hi (some 0) e2 := by
      have : b + [Instr.tryBeg (b + 1 + xi.length + 2)].length + (xi ++ [Instr.tryEnd]).length + 1 =
          b + 1 + xi.length + 2 := by simp <;> omega
      rw [this]; exact w2
    have hcc : HwC b [Instr.tryBeg (b + 1 + xi.length + 2)]
        (b + [Instr.tryBeg (b + 1 + xi.length + 2)].length + (xi ++ [Instr.tryEnd]).length + 1)
        (some 0) (some 0) (some 0) := by
      have : b + [Instr.tryBeg (b + 1 + xi.length + 2)].length + (xi ++ [Instr.tryEnd]).length + 1 =
          b + 1 + xi.length + 2 := by simp <;> omega
      rw [this]; exact HwC.tryBeg (by omega)
    exact ⟨e1.or e2, or_z he1 he2, fun hN => by rw [hn1 hN.1, hn2 hN.2]; rfl, AsmHw.ofHw
      (Hw.branchAny clc' ctc' chh' (by simp) hcc wtc' wh' (compat_z he1 he2))⟩
  | .uidIn v us t e, lits, b, lits', tbl, d, body, hA, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := Compiler.except_bind_ok_iff.1 h
    obtain ⟨sht, ht⟩ := asmX_hw t hA.1 h₁
    generalize hti : withHead l₁ t tt td tb = ti at *
    have ct : Closed b ti (b + ti.length) (fun _ => False) := by
      rw [← hti]; exact (withHead_hw (lits := l₁) (base := b) sht AsmHw.ofNone).1
    have wt : ∀ k z, Cht t k z → ∃ e1, (e1 = none ∨ e1 = some z) ∧ (Nf t → e1 = none) ∧
        Hw b ti (some k) e1 := by
      intro k z hc
      obtain ⟨e1, he1, hn1, hw1⟩ := ht k z hc
      exact ⟨e1, he1, hn1, by rw [← hti]; exact (withHead_hw (lits := l₁) (base := b) sht hw1).2⟩
    by_cases hj : (headVar e == some v) = true
    · simp only [hj, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := Compiler.except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨she, he⟩ := asmX_hw e hA.2 h₂
      refine ⟨uid_merged_shape ct she, fun k z hc => ?_⟩
      obtain ⟨hc1, hc2⟩ := Cht.uidIn_inv hc
      obtain ⟨e1, he1, hn1, hw1⟩ := wt k z hc1
      exact uid_merged_hw ct she hw1 he1 hn1 (he k z hc2)
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := Compiler.except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨she, he⟩ := asmX_hw e hA.2 h₂
      generalize hei : withHead l₂ e et ed eb = ei at *
      have cei : Closed (b + ti.length + 1) ei (b + ti.length + 1 + ei.length) (fun _ => False) := by
        rw [← hei]; exact (withHead_hw (lits := l₂) (base := b + ti.length + 1) she AsmHw.ofNone).1
      refine ⟨uid_plain_shape ct cei, fun k z hc => ?_⟩
      obtain ⟨hc1, hc2⟩ := Cht.uidIn_inv hc
      obtain ⟨e1, he1, hn1, hw1⟩ := wt k z hc1
      obtain ⟨e2, he2, hn2, hw2⟩ := he k z hc2
      exact uid_plain_hw ct cei hw1 he1 hn1
        (by rw [← hei]; exact (withHead_hw (lits := l₂) (base := b + ti.length + 1) she hw2).2) he2
        hn2

/-- Code that never falls through, assembled from index 0: its instructions have a consistent
    height assignment from height 0, and nothing falls through past the end. -/
theorem asm_nf {c : Code} {lits lits' : Array Lit} {code : List Instr}
    (hA : CodeAr c) (hc : ∃ z, Cht c 0 z) (hN : Nf c) (h : asm lits 0 c = .ok (lits', code)) :
    Closed 0 code (0 + code.length) (fun _ => False) ∧ Hw 0 code (some 0) none := by
  obtain ⟨z, hz⟩ := hc
  unfold asm at h
  obtain ⟨⟨l, tbl, d, body⟩, h₁, h⟩ := Compiler.except_bind_ok_iff.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨sh, hx⟩ := asmX_hw c hA h₁
  obtain ⟨e, he, hn, hw⟩ := hx 0 z hz
  rw [hn hN] at hw
  exact ⟨(withHead_hw (lits := l) (base := 0) sh AsmHw.ofNone).1,
    (withHead_hw (lits := l) (base := 0) sh hw).2⟩

end KernelProofs.HAsm
