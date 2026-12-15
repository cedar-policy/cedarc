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

import KernelProofs.HeightsBlk
import CedarcSpec.Thm.Compiler.CompileRun

/-!
# Stack heights of compiled expressions

An expression compiled by `compileAtL` pushes one cell. The code has a consistent height
assignment (`HBlk.Hw`) from an entry height `h`: after it the height is `h + 1`, or the code does
not fall through (it ends in a `raise`). `condAtL` code with its holes filled leaves the stack as it
was, falls through or jumps to its target `l`.

* `EH base code P`: `code` is closed, not empty, and from each entry height `h` with `P h` has an
  assignment ending at `none` or `h + 1`.
* `CondHw base slots P`: the same for jumping code, for each target `l` past it, ending at `none`
  or `h`, and jumping to `l` with `none` or `h`.
* `ArityOk m`: the extension calls of `m` that are not dead have as many arguments as their
  opcode pops, and `isInRange` has one at least. This is the one hypothesis on `m`.
* `compileAtL_hw`, `condAtL_hw`, `bindThenL_hw`, `nodeL_hw`: the compiler's output is `EH` and
  `CondHw`, for the shared values `ctx` below the entry height (`CtxOk`).
-/

open Cedarx Cedarc Cedarc.Compiler Cedarc.Merged
open KernelProofs.HBlk

namespace KernelProofs.HCompile

/-- Heights for which the shared values of `ctx` are on the stack. -/
def CtxOk (ctx : SCtx) (h : Nat) : Prop := ∀ p ∈ ctx, p.2 < h

theorem CtxOk.shift {ctx : SCtx} {h : Nat} (hc : CtxOk ctx h) : CtxOk (Compiler.shift ctx) (h + 1) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  have := hc q hq
  simp only; omega

theorem CtxOk.cons {ctx : SCtx} {h : Nat} (hc : CtxOk ctx h) (e : Cedar.Spec.Expr) :
    CtxOk ((e, 0) :: Compiler.shift ctx) (h + 1) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · simp
  · exact hc.shift p hp

theorem CtxOk.lookup {ctx : SCtx} {h : Nat} (hc : CtxOk ctx h) {x : Cedar.Spec.Expr} {k : Nat}
    (hl : lookupS ctx x = some k) : k < h := by
  unfold lookupS at hl
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hl
  exact hc p (List.mem_of_find?_eq_some hp)

/-- A block of code with a consistent assignment that pushes one value. -/
def EH (base : Nat) (code : List Instr) (P : Nat → Prop) : Prop :=
  Closed base code (base + code.length) (fun _ => False) ∧ 0 < code.length ∧
    ∀ h, P h → ∃ e, (e = none ∨ e = some (h + 1)) ∧ Hw base code (some h) e

/-- The jumping code `slots` (with its holes filled with the target `l`) leaves the stack as it
    was. -/
def CondHw (base : Nat) (slots : List Slot) (P : Nat → Prop) : Prop :=
  0 < slots.length ∧ ∀ l, base + slots.length < l →
    Closed base (fill l slots) (base + slots.length) (· = l) ∧
    ∀ h, P h → ∃ tc ec, (tc = none ∨ tc = some h) ∧ (ec = none ∨ ec = some h) ∧
      HwC base (fill l slots) l tc (some h) ec

theorem fill_length (l : Nat) : ∀ (xs : List Slot), (fill l xs).length = xs.length
  | [] => rfl
  | .ins _ :: xs => by simp [fill, fill_length l xs]
  | .jf :: xs => by simp [fill, fill_length l xs]
  | .jt :: xs => by simp [fill, fill_length l xs]

/-- Code that is entered at an optional height. -/
theorem EH.opt {base : Nat} {code : List Instr} {P : Nat → Prop} (hE : EH base code P) {h : Nat}
    (hP : P h) {hc : Option Nat} (hh : hc = none ∨ hc = some h) :
    ∃ e, (e = none ∨ e = some (h + 1)) ∧ Hw base code hc e := by
  rcases hh with rfl | rfl
  · exact ⟨none, Or.inl rfl, Hw.ofNone⟩
  · exact hE.2.2 h hP

/-- One instruction of effect `(0, 1)` that can run at every height satisfying `P`. -/
theorem EH.push {base : Nat} {i : Instr} {P : Nat → Prop} (hs : Straight i) (he : eff i = (0, 1))
    (ho : ∀ h, P h → OkI i h) : EH base [i] P := by
  refine ⟨Closed.single (fun s hs' => Or.inl ?_), by simp, fun h hP => ?_⟩
  · rw [hs.fall] at hs'; simp only [List.mem_singleton] at hs'; simp; omega
  refine ⟨some (h + 1), Or.inr rfl, ?_⟩
  have := Hw.step (base := base) hs (ho h hP) (by simp [he])
  simpa [he] using this

/-- One instruction that does not run (`raise`). -/
theorem EH.raise {base : Nat} {P : Nat → Prop} (e : Cedar.Spec.Error) : EH base [.raise e] P := by
  refine ⟨Closed.single (fun s hs' => by simp [succs] at hs'), by simp, fun h hP => ?_⟩
  exact ⟨none, Or.inl rfl, Hw.term (i := .raise e) (k := h) (fun pc => rfl) trivial (by simp [eff]) none⟩

/-- Code followed by an instruction of effect `(1, 1)`. -/
theorem EH.unary {base : Nat} {c : List Instr} {i : Instr} {P : Nat → Prop} (hE : EH base c P)
    (hs : Straight i) (he : eff i = (1, 1)) (ho : ∀ h, OkI i h) : EH base (c ++ [i]) P := by
  obtain ⟨cl, hpos, hh⟩ := hE
  refine ⟨Closed.append (cl.mono (by simp <;> omega) (fun _ h => h)) (Closed.single (fun s hs' => ?_)),
    by simp <;> omega, fun h hP => ?_⟩
  · rw [hs.fall] at hs'; simp only [List.mem_singleton] at hs'; left; simp; omega
  · obtain ⟨e, he1, hw⟩ := hh h hP
    rcases he1 with rfl | rfl
    · exact ⟨none, Or.inl rfl, Hw.seq cl hw (Hw.ofNone)⟩
    · refine ⟨some (h + 1), Or.inr rfl, Hw.seq cl hw ?_⟩
      have := Hw.step (base := base + c.length) hs (ho (h + 1)) (by simp [he])
      simpa [he] using this

/-- Two pieces of code in sequence, the second one cell higher. -/
theorem EH.pair {base : Nat} {c1 c2 : List Instr} {P P' : Nat → Prop}
    (hE1 : EH base c1 P) (hE2 : EH (base + c1.length) c2 P') (hP : ∀ h, P h → P' (h + 1))
    {h : Nat} (hPh : P h) :
    ∃ e, (e = none ∨ e = some (h + 2)) ∧ Hw base (c1 ++ c2) (some h) e := by
  obtain ⟨e1, he1, hw1⟩ := hE1.2.2 h hPh
  rcases he1 with rfl | rfl
  · exact ⟨none, Or.inl rfl, Hw.seq hE1.1 hw1 Hw.ofNone⟩
  · obtain ⟨e2, he2, hw2⟩ := hE2.2.2 (h + 1) (hP h hPh)
    exact ⟨e2, he2, Hw.seq hE1.1 hw1 hw2⟩

/-- Two pieces of code and an instruction of effect `(2, 1)`; the second runs one cell higher. -/
theorem EH.binary {base : Nat} {c1 c2 : List Instr} {i : Instr} {P P' : Nat → Prop}
    (hE1 : EH base c1 P) (hE2 : EH (base + c1.length) c2 P') (hP : ∀ h, P h → P' (h + 1))
    (hs : Straight i) (he : eff i = (2, 1)) (ho : ∀ h, OkI i h) : EH base (c1 ++ c2 ++ [i]) P := by
  have cl : Closed base (c1 ++ c2) (base + (c1 ++ c2).length) (fun _ => False) :=
    Closed.append (hE1.1.mono (by simp <;> omega) (fun _ h => h))
      (hE2.1.mono (by simp <;> omega) (fun _ h => h))
  refine ⟨Closed.append (cl.mono (by simp <;> omega) (fun _ h => h)) (Closed.single (fun s hs' => ?_)),
    by simp <;> omega, fun h hPh => ?_⟩
  · rw [hs.fall] at hs'; simp only [List.mem_singleton] at hs'; left; simp only [List.length_append, List.length_singleton] at hs' ⊢; omega
  · obtain ⟨e, he1, hw⟩ := EH.pair hE1 hE2 hP hPh
    rcases he1 with rfl | rfl
    · exact ⟨none, Or.inl rfl, Hw.seq cl hw Hw.ofNone⟩
    · refine ⟨some (h + 1), Or.inr rfl, Hw.seq cl hw ?_⟩
      have := Hw.step (base := base + (c1 ++ c2).length) hs (ho (h + 2)) (by simp [he])
      simpa [he] using this

/-! ### Jumping code -/

theorem CondHw.leaf {base : Nat} {mi : List Instr} {P : Nat → Prop} (on : Bool)
    (hE : EH base mi P) : CondHw base (condLeaf mi on) P := by
  refine ⟨by simp, fun l hl => ?_⟩
  have hlen : (condLeaf mi on).length = mi.length + 1 := condLeaf_length mi on
  rw [hlen] at hl ⊢
  rw [fill_condLeaf]
  obtain ⟨cl, hpos, hh⟩ := hE
  have hcl : Closed base (mi ++ [if on then Instr.jmpIfTrue l else Instr.jmpIfFalse l])
      (base + (mi.length + 1)) (· = l) := by
    refine Closed.append (cl.mono (by omega) (fun _ h => h.elim)) (Closed.single (fun s hs => ?_))
    have hj : s = l ∨ s = base + mi.length + 1 := by
      cases on <;> simpa [succs] using hs
    rcases hj with rfl | rfl
    · right; rfl
    · left; omega
  refine ⟨hcl, fun h hP => ?_⟩
  obtain ⟨e, he, hw⟩ := hh h hP
  have hcl' : Closed base mi (base + mi.length) (fun _ => False) := cl
  rcases he with rfl | rfl
  · refine ⟨none, none, Or.inl rfl, Or.inl rfl, ?_⟩
    have := HwC.seq (c2 := [if on then Instr.jmpIfTrue l else Instr.jmpIfFalse l]) (ht1 := none)
      (ht2 := none) (m := none) (e := none)
      (cl.mono (by omega) (fun _ h => h.elim)) (by simp; omega) (fun a b h1 _ => by simp at h1)
      (hw.toC cl (by omega)) HwC.ofNone
    simpa using this
  · refine ⟨some h, some h, Or.inr rfl, Or.inr rfl, ?_⟩
    have h2 : HwC (base + mi.length) [if on then Instr.jmpIfTrue l else Instr.jmpIfFalse l] l
        (some h) (some (h + 1)) (some h) := by
      cases on
      · exact HwC.jf (by omega)
      · exact HwC.jt (by omega)
    have := HwC.seq (c2 := [if on then Instr.jmpIfTrue l else Instr.jmpIfFalse l])
      (ht1 := some h) (ht2 := some h) (m := some (h + 1)) (e := some h)
      (cl.mono (by omega) (fun _ h => h.elim)) (by simp; omega)
      (fun a b h1 h2 => by simp at h1 h2; omega) (hw.toC cl (by omega)) h2
    simpa using this

theorem compat_of {ta tb : Option Nat} {h : Nat} (hta : ta = none ∨ ta = some h)
    (htb : tb = none ∨ tb = some h) : ∀ a b, ta = some a → tb = some b → a = b := by
  intro a b h1 h2
  rcases hta with rfl | rfl <;> rcases htb with rfl | rfl <;> simp_all

theorem or_opt {ta tb : Option Nat} {h : Nat} (hta : ta = none ∨ ta = some h)
    (htb : tb = none ∨ tb = some h) : ta.or tb = none ∨ ta.or tb = some h := by
  rcases hta with rfl | rfl <;> rcases htb with rfl | rfl <;> simp

theorem compat_of' {ta tb : Option Nat} {h : Nat} (hta : ta = none ∨ ta = some (h + 1))
    (htb : tb = none ∨ tb = some (h + 1)) : ∀ a b, ta = some a → tb = some b → a = b := by
  intro a b h1 h2
  rcases hta with rfl | rfl <;> rcases htb with rfl | rfl <;> simp_all

/-- The heights of the target and the exit of two jumping blocks in a row. -/
theorem CondHw.append {base : Nat} {ai bi : List Slot} {P : Nat → Prop}
    (ha : CondHw base ai P) (hb : CondHw (base + ai.length) bi P) :
    CondHw base (ai ++ bi) P := by
  refine ⟨by simp only [List.length_append]; have := ha.1; omega, fun l hl => ?_⟩
  simp only [List.length_append] at hl ⊢
  obtain ⟨cla, hfa⟩ := ha.2 l (by omega)
  obtain ⟨clb, hfb⟩ := hb.2 l (by omega)
  rw [fill_append]
  have e1 : (fill l ai).length = ai.length := fill_length l ai
  have e2 : (fill l bi).length = bi.length := fill_length l bi
  refine ⟨Closed.append (cla.mono (by omega) (fun _ h => h)) ?_, fun h hP => ?_⟩
  · rw [e1]; exact clb.mono (by omega) (fun _ h => h)
  obtain ⟨ta, ea, hta, hea, hwa⟩ := hfa h hP
  have hl' : base + (fill l ai).length + (fill l bi).length < l := by omega
  rcases hea with rfl | rfl
  · refine ⟨ta, none, hta, Or.inl rfl, ?_⟩
    have := HwC.seq (cla.mono (by omega) (fun _ h => h)) hl'
      (compat_of (h := h) hta (Or.inl rfl)) hwa
      (HwC.ofNone (base := base + (fill l ai).length) (code := fill l bi) (l := l))
    simpa using this
  · obtain ⟨tb, eb, htb, heb, hwb⟩ := hfb h hP
    refine ⟨ta.or tb, eb, or_opt hta htb, heb, ?_⟩
    have := HwC.seq (cla.mono (by omega) (fun _ h => h)) hl' (compat_of hta htb) hwa
      (by rw [e1]; exact hwb)
    simpa [e1] using this

/-- The first block jumps to the end of the second. -/
theorem CondHw.appendEnd {base : Nat} {ai bi : List Slot} {P : Nat → Prop}
    (ha : CondHw base ai P) (hb : CondHw (base + ai.length) bi P) :
    CondHw base ((fill (base + ai.length + bi.length) ai).map Slot.ins ++ bi) P := by
  have hp := ha.1
  have hq := hb.1
  refine ⟨by simp only [List.length_append, List.length_map]; omega, fun l hl => ?_⟩
  have e1 : (fill (base + ai.length + bi.length) ai).length = ai.length := fill_length _ ai
  have e2 : (fill l bi).length = bi.length := fill_length l bi
  simp only [List.length_append, List.length_map] at hl ⊢
  obtain ⟨cla, hfa⟩ := ha.2 (base + ai.length + bi.length) (by omega)
  obtain ⟨clb, hfb⟩ := hb.2 l (by omega)
  rw [fill_append, fill_ins]
  have cla' : Closed base (fill (base + ai.length + bi.length) ai) (base + ai.length + bi.length)
      (fun _ => False) := cla.absorb (by omega) (fun s hs => by omega)
  refine ⟨Closed.append (cla'.mono (by omega) (fun _ h => h.elim)) ?_, fun h hP => ?_⟩
  · rw [e1]; exact clb.mono (by omega) (fun _ h => h)
  obtain ⟨ta, ea, hta, hea, hwa⟩ := hfa h hP
  rcases hea with rfl | rfl
  · refine ⟨none, ta, Or.inl rfl, hta, ?_⟩
    have := HwC.seq_end (l2 := l) (ht2 := none) (m := none) (e := none)
      (cla.mono (by omega) (fun _ h => h)) (by simp only [e1, e2] <;> omega) (by omega)
      (by rw [e1]; exact Nat.pos_of_ne_zero (by omega)) (by rw [e2]; omega)
      (fun a b h1 h2 => by simp at h2) hwa
      (HwC.ofNone (base := base + (fill (base + ai.length + bi.length) ai).length) (code := fill l bi) (l := l))
    simpa [e1, e2] using this
  · obtain ⟨tb, eb, htb, heb, hwb⟩ := hfb h hP
    refine ⟨tb, ta.or eb, htb, or_opt hta heb, ?_⟩
    have := HwC.seq_end (l2 := l) (c1 := fill (base + ai.length + bi.length) ai)
      (c2 := fill l bi) (cla.mono (by omega) (fun _ h => h))
      (by simp only [e1, e2] <;> omega) (by omega)
      (by rw [e1]; exact Nat.pos_of_ne_zero (by omega)) (by rw [e2]; omega)
      (compat_of hta heb) hwa (by rw [e1]; exact hwb)
    simpa [e1, e2] using this

/-- A two-way branch on jumping code. -/
theorem EH.branch {base : Nat} {ci : List Slot} {tc ec : List Instr} {P : Nat → Prop}
    (hC : CondHw base ci P) (hT : EH (base + ci.length) tc P)
    (hE : EH (base + ci.length + tc.length + 1) ec P) :
    EH base (fill (base + ci.length + tc.length + 1) ci ++ tc ++
      [.jmp (base + ci.length + tc.length + 1 + ec.length)] ++ ec) P := by
  generalize hLdef : base + ci.length + tc.length + 1 = L at hE ⊢
  obtain ⟨clc, hf⟩ := hC.2 L (by omega)
  have hfl : (fill L ci).length = ci.length := fill_length L ci
  have hL : base + (fill L ci).length + tc.length + 1 = L := by rw [hfl]; exact hLdef
  have hcode : fill L ci ++ tc ++ [.jmp (L + ec.length)] ++ ec =
      branchCode base (fill L ci) tc ec := by rw [branchCode, hL]
  rw [hcode]
  have clc' : Closed base (fill L ci) (base + (fill L ci).length)
      (· = base + (fill L ci).length + tc.length + 1) := by rw [hfl, hLdef]; exact clc
  have cltc : Closed (base + (fill L ci).length) tc (base + (fill L ci).length + tc.length)
      (fun _ => False) := by rw [hfl]; exact hT.1
  have clec : Closed (base + (fill L ci).length + tc.length + 1) ec
      (base + (fill L ci).length + tc.length + 1 + ec.length) (fun _ => False) := by
    rw [hL]; exact hE.1
  have hpos : 0 < ec.length := hE.2.1
  refine ⟨Closed.branch clc' cltc clec, ?_, fun h hP => ?_⟩
  · rw [branchCode_length]; omega
  · obtain ⟨tcl, ecl, htc, hec, hw⟩ := hf h hP
    obtain ⟨e1, he1, hw1⟩ := hT.opt hP hec
    have hE' : EH (base + (fill L ci).length + tc.length + 1) ec P := by rw [hL]; exact hE
    obtain ⟨e2, he2, hw2⟩ := hE'.opt hP htc
    refine ⟨e1.or e2, ?_, ?_⟩
    · rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> simp
    · have hcc' : HwC base (fill L ci) (base + (fill L ci).length + tc.length + 1) tcl (some h) ecl := by
        rw [hL]; exact hw
      have hw1' : Hw (base + (fill L ci).length) tc ecl e1 := by rw [hfl]; exact hw1
      have := Hw.branch clc' cltc clec hpos (by rw [hfl]; exact hC.1) hcc' hw1' hw2
        (compat_of' he1 he2)
      exact this

/-! ### Arity of the extension calls -/

open Cedar.Spec in
/-- The number of arguments of a call of `xfn` that the opcode pops. -/
def extArityOk : ExtFun → Nat → Prop
  | .offset, n | .durationSince, n | .lessThan, n | .lessThanOrEqual, n | .greaterThan, n
  | .greaterThanOrEqual, n => n = 2
  | .toMilliseconds, n | .toSeconds, n | .toMinutes, n | .toHours, n | .toDays, n | .toTime, n
  | .toDate, n | .isIpv4, n | .isIpv6, n | .isLoopback, n | .isMulticast, n => n = 1
  | .isInRange, n => 1 ≤ n
  | .decimal, _ | .datetime, _ | .duration, _ | .ip, _ => True

open Cedar.Spec in
mutual
/-- Every extension call in `m` that is not dead has as many arguments as its opcode pops. -/
def ArityOk : MTypedExpr → Prop
  | .lit _ _ => True
  | .var _ _ => True
  | .ite a b c _ => ArityOk a ∧ ArityOk b ∧ ArityOk c
  | .and a b _ => ArityOk a ∧ ArityOk b
  | .or a b _ => ArityOk a ∧ ArityOk b
  | .unaryApp _ a _ => ArityOk a
  | .binaryApp _ a b _ => ArityOk a ∧ ArityOk b
  | .getAttr a _ _ => ArityOk a
  | .hasAttr a _ _ => ArityOk a
  | .extHasAttr a _ _ _ => ArityOk a
  | .set xs _ => ArityOkL xs
  | .record axs _ => ArityOkR axs
  | m@(.call xfn args _) => (m.deadEverywhere = false → extArityOk xfn args.length) ∧ ArityOkL args

def ArityOkL : List MTypedExpr → Prop
  | [] => True
  | x :: xs => ArityOk x ∧ ArityOkL xs

def ArityOkR : List (Cedar.Spec.Attr × MTypedExpr) → Prop
  | [] => True
  | (_, x) :: axs => ArityOk x ∧ ArityOkR axs
end

theorem ArityOkL.mem : ∀ {xs : List MTypedExpr}, ArityOkL xs → ∀ x ∈ xs, ArityOk x
  | [], _, x, hx => by simp at hx
  | y :: ys, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact ArityOkL.mem h.2 x hx

theorem ArityOkR.mem : ∀ {axs : List (Cedar.Spec.Attr × MTypedExpr)}, ArityOkR axs →
    ∀ a x, (a, x) ∈ axs → ArityOk x
  | [], _, a, x, hx => by simp at hx
  | (b, y) :: ys, h, a, x, hx => by
    rcases List.mem_cons.1 hx with he | hx
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact h.1
    · exact ArityOkR.mem h.2 a x hx

theorem ArityOkR.snd : ∀ {axs : List (Cedar.Spec.Attr × MTypedExpr)}, ArityOkR axs →
    ArityOkL (axs.map Prod.snd)
  | [], _ => trivial
  | (_, y) :: ys, h => ⟨h.1, ArityOkR.snd h.2⟩

theorem ArityOk.leftPath : ∀ {m s : MTypedExpr}, ArityOk m → s ∈ Compiler.leftPath m → ArityOk s
  | .ite a _ _ _, s, h, hs | .and a _ _, s, h, hs | .or a _ _, s, h, hs
  | .binaryApp _ a _ _, s, h, hs => by
    simp only [Compiler.leftPath, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact h.1
    · exact ArityOk.leftPath h.1 hs
  | .unaryApp _ a _, s, h, hs | .getAttr a _ _, s, h, hs | .hasAttr a _ _, s, h, hs
  | .extHasAttr a _ _ _, s, h, hs => by
    simp only [Compiler.leftPath, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact h
    · exact ArityOk.leftPath (m := a) h hs
  | .set (a :: _) _, s, h, hs => by
    simp only [Compiler.leftPath, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact h.1
    · exact ArityOk.leftPath h.1 hs
  | .call _ (a :: _) _, s, h, hs => by
    simp only [Compiler.leftPath, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact h.2.1
    · exact ArityOk.leftPath h.2.1 hs
  | .record ((_, a) :: _) _, s, h, hs => by
    simp only [Compiler.leftPath, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact h.1
    · exact ArityOk.leftPath h.1 hs
  | .lit _ _, s, h, hs | .var _ _, s, h, hs | .set [] _, s, h, hs | .call _ [] _, s, h, hs
  | .record [] _, s, h, hs => by simp [Compiler.leftPath] at hs

theorem extOps_eff {xfn : Cedar.Spec.ExtFun} {n : Nat} {ops : List Instr}
    (h : Compiler.extOps xfn n = some ops) (ha : extArityOk xfn n) :
    ∃ op, ops = [.ext op] ∧ eff (.ext op) = (n, 1) ∧ ∀ k, OkI (.ext op) k := by
  cases xfn <;> simp only [Compiler.extOps, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [extArityOk] at ha <;> first
    | (subst ha; exact ⟨_, rfl, rfl, fun _ => trivial⟩)
    | exact ⟨_, rfl, rfl, fun _ => ha⟩

theorem unaryOp_eff (op : Cedar.Spec.UnaryOp) :
    Straight (Compiler.unaryOp op) ∧ eff (Compiler.unaryOp op) = (1, 1) ∧
      ∀ k, OkI (Compiler.unaryOp op) k := by
  cases op <;> exact ⟨trivial, rfl, fun _ => trivial⟩

theorem binaryOp_eff (op : Cedar.Spec.BinaryOp) :
    Straight (Compiler.binaryOp op) ∧ eff (Compiler.binaryOp op) = (2, 1) ∧
      ∀ k, OkI (Compiler.binaryOp op) k := by
  cases op <;> exact ⟨trivial, rfl, fun _ => trivial⟩

/-- Element code in sequence, then an instruction that pops the elements. -/
theorem EH.listOp {base base' n : Nat} {bodies : List (List Instr)} {i : Instr} {P : Nat → Prop}
    (hb : base' = base + bodies.flatten.length)
    (cl : Closed base bodies.flatten base' (fun _ => False))
    (hh : ∀ h, P h → ∃ e, (e = none ∨ e = some (h + n)) ∧ Hw base bodies.flatten (some h) e)
    (hs : Straight i) (he : eff i = (n, 1)) (ho : ∀ k, OkI i k) :
    EH base (bodies.flatten ++ [i]) P := by
  subst hb
  refine ⟨Closed.append (cl.mono (by simp) (fun _ h => h)) (Closed.single (fun s hs' => ?_)),
    by simp, fun h hP => ?_⟩
  · rw [hs.fall] at hs'; simp only [List.mem_singleton] at hs'; left
    simp only [List.length_append, List.length_singleton]; omega
  · obtain ⟨e, he1, hw⟩ := hh h hP
    have cl' : Closed base bodies.flatten (base + bodies.flatten.length) (fun _ => False) := cl
    rcases he1 with rfl | rfl
    · exact ⟨none, Or.inl rfl, Hw.seq cl' hw Hw.ofNone⟩
    · refine ⟨some (h + 1), Or.inr rfl, Hw.seq cl' hw ?_⟩
      have := Hw.step (base := base + bodies.flatten.length) hs (ho (h + n)) (by simp [he])
      simpa [he] using this

theorem compileListL_hw :
    ∀ {xs : List MTypedExpr} {base : Nat} {lits : Array Lit} {ctx : SCtx}
      {bodies : List (List Instr)} {base' : Nat} {lits' : Array Lit},
      (∀ x ∈ xs, ∀ (lits : Array Lit) base ctx lits' code, ArityOk x →
        compileAtL lits base x ctx = .ok (lits', code) → EH base code (CtxOk ctx)) →
      ArityOkL xs → compileListL xs base lits ctx = .ok (bodies, base', lits') →
      base' = base + bodies.flatten.length ∧
      Closed base bodies.flatten base' (fun _ => False) ∧
      ∀ h, CtxOk ctx h → ∃ e, (e = none ∨ e = some (h + xs.length)) ∧
        Hw base bodies.flatten (some h) e
  | [], base, lits, ctx, bodies, base', lits', _, _, h => by
    rw [compileListL_nil] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp, Closed.nil _ _ _, fun h _ => ⟨some h, Or.inr rfl, Hw.nil⟩⟩
  | x :: xs, base, lits, ctx, bodies, base', lits', hx, hA, h => by
    obtain ⟨l₁, b, h₁, bs, h₂, rfl⟩ := compileListL_cons_ok.1 h
    have hE := hx x (by simp) _ _ _ _ _ hA.1 h₁
    obtain ⟨hb, hcl, hh⟩ := compileListL_hw (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hA.2 h₂
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    refine ⟨by omega, ?_, fun h hP => ?_⟩
    · exact Closed.append (hE.1.mono (by omega) (fun _ h => h))
        (hcl.mono (by omega) (fun _ h => h))
    · obtain ⟨e, he, hw⟩ := hE.2.2 h hP
      rcases he with rfl | rfl
      · exact ⟨none, Or.inl rfl, Hw.seq hE.1 hw Hw.ofNone⟩
      · obtain ⟨e2, he2, hw2⟩ := hh (h + 1) (hP.shift)
        refine ⟨e2, ?_, Hw.seq hE.1 hw hw2⟩
        rcases he2 with rfl | rfl
        · exact Or.inl rfl
        · right; congr 1; omega

section
open Cedar.Validation

mutual

theorem compileAtL_hw :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit}
      {code : List Instr},
      ArityOk m → compileAtL lits base m ctx = .ok (lits', code) → EH base code (CtxOk ctx)
  | m, lits, base, ctx, lits', code, hA, h => by
    by_cases hd : m.deadEverywhere = true
    · rw [compileAtL_dead hd] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact EH.raise _
    replace hd : m.deadEverywhere = false := by simpa using hd
    cases hf : Compiler.foldB m with
    | some b =>
      rw [compileAtL_fold hd hf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact EH.push trivial rfl (fun _ _ => trivial)
    | none =>
    cases hl : lookupS ctx (MTypedExpr.untyped m) with
    | some k =>
      rw [compileAtL_hit hd hf hl] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact EH.push trivial rfl (fun h hP => CtxOk.lookup hP hl)
    | none =>
      rw [compileAtL_miss hd hf hl] at h
      exact bindThenL_hw (fun s hs => ⟨Compiler.leftPath_lt (candsL_sub hs),
        ArityOk.leftPath hA (candsL_sub hs)⟩) hA hd h
  termination_by m => (sizeOf m, 2, 0)

theorem condAtL_hw :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {on : Bool}
      {lits' : Array Lit} {code : List Slot},
      ArityOk m → condAtL lits base m ctx on = .ok (lits', code) → CondHw base code (CtxOk ctx)
  | m, lits, base, ctx, on, lits', code, hA, h => by
    match m, h with
    | .and a b _, h =>
      rcases condAtL_and_ok.1 h with ⟨-, _, ai, h₁, bi, h₂, rfl⟩ | ⟨-, mi, h₁, rfl⟩
      · have ha := condAtL_hw hA.1 h₁
        have hb := condAtL_hw hA.2 h₂
        cases on
        · exact CondHw.append ha hb
        · exact CondHw.appendEnd ha hb
      · exact CondHw.leaf on (compileAtL_hw hA h₁)
    | .or a b _, h =>
      rcases condAtL_or_ok.1 h with ⟨-, _, ai, h₁, bi, h₂, rfl⟩ | ⟨-, mi, h₁, rfl⟩
      · have ha := condAtL_hw hA.1 h₁
        have hb := condAtL_hw hA.2 h₂
        cases on
        · exact CondHw.appendEnd ha hb
        · exact CondHw.append ha hb
      · exact CondHw.leaf on (compileAtL_hw hA h₁)
    | .lit _ _, h | .var _ _, h | .ite _ _ _ _, h | .unaryApp _ _ _, h | .binaryApp _ _ _ _, h
    | .getAttr _ _ _, h | .hasAttr _ _ _, h | .extHasAttr _ _ _ _, h | .set _ _, h
    | .record _ _, h | .call _ _ _, h =>
      obtain ⟨mi, h₁, rfl⟩ := (condAtL_leaf_ok (fun _ _ _ => ⟨by simp, by simp⟩)).1 h
      exact CondHw.leaf on (compileAtL_hw hA h₁)
  termination_by m => (sizeOf m, 4, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; simp; omega)

theorem bindThenL_hw :
    ∀ {cs : List MTypedExpr} {m : MTypedExpr} {lits : Array Lit} {base : Nat}
      {ctx : SCtx} {lits' : Array Lit} {code : List Instr},
      (∀ s ∈ cs, sizeOf s < sizeOf m ∧ ArityOk s) → ArityOk m → m.deadEverywhere = false →
      bindThenL cs lits base m ctx = .ok (lits', code) → EH base code (CtxOk ctx)
  | [], m, lits, base, ctx, lits', code, _, hA, hd, h => by
    rw [bindThenL_nil] at h
    exact nodeL_hw hA hd h
  | s :: ss, m, lits, base, ctx, lits', code, hcs, hA, hd, h => by
    obtain ⟨_, _, h₁, _, h₂, rfl⟩ := bindThenL_cons_ok.1 h
    have e1 := compileAtL_hw (hcs s (by simp)).2 h₁
    have e2 := bindThenL_hw (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) hA hd h₂
    exact EH.binary e1 e2 (fun h hP => hP.cons _) trivial rfl (fun _ => trivial)
  termination_by cs m => (sizeOf m, 1, cs.length)
  decreasing_by
    · apply Prod.Lex.right; apply Prod.Lex.left; decide
    · apply Prod.Lex.left; exact (hcs s (by simp)).1
    · apply Prod.Lex.right; apply Prod.Lex.right; simp

theorem nodeL_hw :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit}
      {code : List Instr},
      ArityOk m → m.deadEverywhere = false → nodeL lits base m ctx = .ok (lits', code) →
      EH base code (CtxOk ctx)
  | m, lits, base, ctx, lits', code, hA, hd, h => by
    match m, h with
    | .lit (.bool _) _, h =>
      rw [nodeL_lit_bool] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact EH.push trivial rfl (fun _ _ => trivial)
    | .lit (.int _) _, h =>
      rw [nodeL_lit_int] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact EH.push trivial rfl (fun _ _ => trivial)
    | .lit (.string s) _, h =>
      rw [nodeL_lit_string] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact EH.push trivial rfl (fun _ _ => trivial)
    | .lit (.entityUID u) _, h =>
      rw [nodeL_lit_entityUID] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact EH.push trivial rfl (fun _ _ => trivial)
    | .var _ _, h =>
      rw [nodeL_var] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact EH.push trivial rfl (fun _ _ => trivial)
    | .ite a b d _, h =>
      rcases nodeL_ite_ok.1 h with ⟨-, h₁⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, _, h₂, _, h₃, rfl⟩
      · exact compileAtL_hw hA.2.1 h₁
      · exact compileAtL_hw hA.2.2 h₁
      · exact EH.branch (condAtL_hw hA.1 h₁) (compileAtL_hw hA.2.1 h₂) (compileAtL_hw hA.2.2 h₃)
    | .and a b _, h =>
      rcases nodeL_and_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · exact compileAtL_hw hA.2 h₂
      · exact compileAtL_hw hA.1 h₁
      · have := EH.branch (condAtL_hw hA.1 h₁) (compileAtL_hw hA.2 h₂)
          (EH.push (base := base + _ + _ + 1) (i := .pushBool false) trivial rfl (fun _ _ => trivial))
        simpa using this
    | .or a b _, h =>
      rcases nodeL_or_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · exact compileAtL_hw hA.2 h₂
      · exact compileAtL_hw hA.1 h₁
      · have := EH.branch (condAtL_hw hA.1 h₁) (compileAtL_hw hA.2 h₂)
          (EH.push (base := base + _ + _ + 1) (i := .pushBool true) trivial rfl (fun _ _ => trivial))
        simpa using this
    | .unaryApp op e _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_unaryApp_ok.1 h
      obtain ⟨a1, a2, a3⟩ := unaryOp_eff op
      exact EH.unary (compileAtL_hw (m := e) hA h₁) a1 a2 a3
    | .binaryApp op a b _, h =>
      obtain ⟨_, _, h₁, _, h₂, rfl⟩ := nodeL_binaryApp_ok.1 h
      obtain ⟨a1, a2, a3⟩ := binaryOp_eff op
      exact EH.binary (compileAtL_hw hA.1 h₁) (compileAtL_hw hA.2 h₂) (fun h hP => hP.shift) a1 a2 a3
    | .getAttr e _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_getAttr_ok.1 h
      exact EH.unary (compileAtL_hw (m := e) hA h₁) trivial rfl (fun _ => trivial)
    | .hasAttr e _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_hasAttr_ok.1 h
      exact EH.unary (compileAtL_hw (m := e) hA h₁) trivial rfl (fun _ => trivial)
    | .extHasAttr e _ _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_extHasAttr_ok.1 h
      exact EH.unary (compileAtL_hw (m := e) hA h₁) trivial rfl (fun _ => trivial)
    | .set xs _, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_set_ok.1 h
      obtain ⟨hb, hcl, hh⟩ := compileListL_hw (fun x hx _ _ _ _ _ hA' hc => compileAtL_hw hA' hc) hA h₁
      exact EH.listOp hb hcl hh trivial rfl (fun _ => trivial)
    | .record axs _, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_record_ok.1 h
      obtain ⟨hb, hcl, hh⟩ := compileListL_hw (xs := axs.map Prod.snd)
        (fun x hx _ _ _ _ _ hA' hc => by
          obtain ⟨⟨a, y⟩, hp, rfl⟩ := List.mem_map.1 hx
          exact compileAtL_hw hA' hc) hA.snd h₁
      exact EH.listOp (n := axs.length) hb hcl (by simpa using hh) trivial (by simp [eff])
        (fun _ => trivial)
    | .call xfn args anns, h =>
      cases hops : extOps xfn args.length with
      | some ops =>
        obtain ⟨_, _, h₁, rfl⟩ := (nodeL_call_ext_ok hops).1 h
        obtain ⟨op, rfl, he, ho⟩ := extOps_eff hops (hA.1 hd)
        obtain ⟨hb, hcl, hh⟩ := compileListL_hw
          (fun x hx _ _ _ _ _ hA' hc => compileAtL_hw hA' hc) hA.2 h₁
        exact EH.listOp hb hcl hh trivial he ho
      | none =>
        obtain ⟨s, ty', rfl⟩ := nodeL_call_ctor_args hops h
        cases xfn <;> simp only [extOps, reduceCtorEq] at hops <;>
          first
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_decimal_ok.1 h
             exact EH.push trivial rfl (fun _ _ => trivial))
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_datetime_ok.1 h
             exact EH.push trivial rfl (fun _ _ => trivial))
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_duration_ok.1 h
             exact EH.push trivial rfl (fun _ _ => trivial))
          | (obtain ⟨ip, _, rfl, rfl⟩ := nodeL_ip_ok.1 h
             exact EH.push trivial rfl (fun _ _ => trivial))
  termination_by m => (sizeOf m, 0, 0)
  decreasing_by
    all_goals simp_wf
    all_goals
      first
      | omega
      | (have := List.sizeOf_lt_of_mem hx; omega)
      | (have := List.sizeOf_lt_of_mem hp
         simp only [Prod.mk.sizeOf_spec] at this
         omega)

end

end

end KernelProofs.HCompile
