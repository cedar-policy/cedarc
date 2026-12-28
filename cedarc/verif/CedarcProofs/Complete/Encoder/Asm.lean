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
import CedarcProofs.Complete.Encoder.AsmBasic

/-!
# Completeness of the assembler

`asm_x_acc`, `asm_head_acc` and the `_acc` functions of their cases (`assemble.rs`): on Rust
arguments related to Lean arguments on which `asmX` returns, the Rust function returns
`Ok`, provided that the program, the literal table, the uid keys, the tables of the
`jmpAct`s and the expressions fit (`Fit`). The expressions are compiled by
`compile_expr_acc`, whose completeness is the hypothesis `CompileExprComplete MC`.

The `CompileErr` sites of the assembler are all `Overflow`: `add_nat` (a jump target that
does not fit in a `usize`) and `set_instr` (an index out of range, which never happens: the
placeholder was pushed before). The Rust-only limits are the lengths of the `Vec`s.
-/
open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec Cedar.Data
open Cedarc Cedarc.IR
open Cedarc.Compiler (except_bind_ok_iff internLitL_spec)

namespace CedarcProofs

/-- `compile_expr_acc lits off m out` returns `Ok` on arguments related to Lean arguments on
    which `compileExpr` returns, when the code and the literal table it returns fit and `MC m'`
    is at most `Usize.max`. -/
def CompileExprComplete (MC : Merged.MTypedExpr → Nat) : Prop :=
  ∀ {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit}, RLits lits lits' →
    ∀ (off : Usize) {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr}, RMExpr m m' →
    ∀ (out : alloc.vec.Vec cedarc_kernel.bytecode.Instr) {q},
      compileExpr lits' (off.val + out.val.length) m' = .ok q →
      off.val + out.val.length + q.2.length ≤ Usize.max → q.1.size < Usize.max →
      MC m' ≤ Usize.max →
      ∃ r, cedarc_kernel.compiler.compile_expr_acc lits off m out = ok (.Ok r)

/-- The size hypotheses of the assembler: the end `n` of the code, the final literal table `L`
    and the code `c`. -/
def Fit (MC : Merged.MTypedExpr → Nat) (n : Nat) (L : Array Cedarx.Lit) (c : Code) : Prop :=
  n ≤ Usize.max ∧ L.size < Usize.max ∧ keyMax L ≤ Usize.max ∧ uidCount c ≤ Usize.max ∧
    exprMax MC c ≤ Usize.max

theorem fit_mono {MC : Merged.MTypedExpr → Nat} {n n' : Nat} {L L' : Array Cedarx.Lit} {c c' : Code}
    (h : Fit MC n L c) (hn : n' ≤ n) (hL : L'.toList <+: L.toList) (hu : uidCount c' ≤ uidCount c)
    (he : exprMax MC c' ≤ exprMax MC c) : Fit MC n' L' c' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have := prefix_size hL
  have := keyMax_prefix hL
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- `asm_x_acc` returns `Ok` on arguments related to those of an `asmX` that returns. -/
def CXA (MC : Merged.MTypedExpr → Nat) (c : cedarc_kernel.ir.Code) : Prop :=
  ∀ (c' : Code) lits lits' (off : Usize) out q, RCode c c' → RLits lits lits' →
    asmX lits' (off.val + out.val.length) c' = .ok q →
    Fit MC (off.val + out.val.length + q.2.2.2.length) q.1 c' →
    ∃ r, cedarc_kernel.assemble.asm_x_acc lits off c out = ok (.Ok r)

/-- `asm_head_acc` returns `Ok` on arguments related to those of an `asmX` that returns. -/
def CHA (MC : Merged.MTypedExpr → Nat) (c : cedarc_kernel.ir.Code) : Prop :=
  ∀ (c' : Code) lits lits' (off : Usize) out q, RCode c c' → RLits lits lits' →
    asmX lits' (off.val + out.val.length + headLen c') c' = .ok q →
    Fit MC (off.val + out.val.length + (withHead q.1 c' q.2.1 q.2.2.1 q.2.2.2).length) q.1 c' →
    ∃ r, cedarc_kernel.assemble.asm_head_acc lits off c out = ok (.Ok r)

/-- Reduces the `let (a, b) := (x, y)` of the goal. -/
macro "up" : tactic => `(tactic| (try simp only [Std.uncurry_apply_pair]))

/-- `omega` after reducing the projections of tuples. -/
macro "om" : tactic => `(tactic| ((try dsimp only at *) <;> omega))

theorem eok_inj {α : Type} {a b : α} (h : (Except.ok a : Except String α) = .ok b) : a = b := by
  simp only [Except.ok.injEq] at h; exact h

/-- The relation of the result of `asm_head_acc` to the Lean `asmX` at the base of `out`. -/
theorem head_rel_at {c : cedarc_kernel.ir.Code} {c' : Code} (hc : RCode c c')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    {off : Usize} {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {q}
    (hq : asmX lits' (off.val + out.val.length + headLen c') c' = .ok q) {r}
    (h : cedarc_kernel.assemble.asm_head_acc lits off c out = ok (.Ok r)) :
    RLits r.1 q.1 ∧ ∃ L, r.2.val = out.val ++ L ∧
      List.Forall₂ RInstr L (withHead q.1 c' q.2.1 q.2.2.1 q.2.2.2) := by
  obtain ⟨q', hq', hl1, L, hL, hLq⟩ := head_acc_rel c (asm_x_acc_all c) c' lits lits' off out r hc hl h
  rw [hq] at hq'
  cases eok_inj hq'
  exact ⟨hl1, L, hL, hLq⟩

theorem head_fwd {MC : Merged.MTypedExpr → Nat} {c : cedarc_kernel.ir.Code} (hx : CXA MC c) :
    CHA MC c := by
  intro c' lits lits' off out q hc hl hq hf
  have hc0 := hc
  rw [cedarc_kernel.assemble.asm_head_acc.eq_def]
  cases c
  case UidIn v us t e =>
    cases c' <;> simp only [RCode] at hc
    simp only [headLen, withHead, List.length_cons] at hq hf
    obtain ⟨out1, ho1, eo1⟩ := push_instr_fwd out .Halt (by have := hf.1; omega)
    have e1 : off.val + out1.val.length = off.val + out.val.length + 1 := by rw [eo1]; simp; omega
    obtain ⟨r1, hr1⟩ := hx _ lits lits' off out1 q hc0 hl (by rw [e1]; exact hq)
      (fit_mono hf (by omega) (List.prefix_refl _) (Nat.le_refl _) (Nat.le_refl _))
    simp only [ho1, Std.bind_ok, hr1]
    obtain ⟨l1, t1, d, out2⟩ := r1
    obtain ⟨q', hq', hl1, -, -, L, hL, -⟩ := asm_x_acc_all _ _ lits lits' off out1 _ hc0 hl hr1
    rw [e1, hq] at hq'
    cases eok_inj hq'
    simp only [clone_var_total, Std.bind_ok]
    up
    obtain ⟨tb, htb, -⟩ := spec_ok_exists (canon_tbl_spec l1 t1
      (uid_keys_ok hl1 (List.prefix_refl _) hf.2.2.1))
    rw [htb, Std.bind_ok]
    obtain ⟨o3, ho3⟩ := set_instr_fwd out2 (alloc.vec.Vec.len out) (.JmpAct v tb d)
      (by rw [hL, eo1, len_val]; simp)
    rw [ho3, Std.bind_ok]
    exact ⟨_, rfl⟩
  all_goals
    cases c' <;> simp only [RCode] at hc
    simp only [headLen, withHead, Nat.add_zero] at hq hf
    obtain ⟨r1, hr1⟩ := hx _ lits lits' off out q hc0 hl hq hf
    simp only [hr1, Std.bind_ok]
    exact ⟨_, rfl⟩

/-- The cases of `asm_x_acc` with one instruction and no literal. -/
theorem one_fwd {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} (b : Usize)
    {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} (i : cedarc_kernel.bytecode.Instr)
    (h : out.val.length < Usize.max) :
    ∃ r, (do
      let v ← cedarc_kernel.compiler.push_instr out i
      ok (core.result.Result.Ok (lits, alloc.vec.Vec.new (Usize × Usize), b, v)) :
        Aeneas.Std.Result (core.result.Result _ cedarc_kernel.err.CompileErr)) = ok (.Ok r) := by
  obtain ⟨v, hv, -⟩ := push_instr_fwd out i h
  rw [hv, Std.bind_ok]; exact ⟨_, rfl⟩

/-- `asm_branch_acc`: `t`, a placeholder, `e`. -/
theorem branch_fwd {MC : Merged.MTypedExpr → Nat} {t e : cedarc_kernel.ir.Code}
    (iht : CHA MC t) (ihe : CHA MC e) {t' e' : Code} (ht : RCode t t') (he : RCode e e')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    {off p : Usize} {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {A x}
    (hout : out.val = A ++ [x]) (hp : p.val = A.length) {qt qe}
    (hqt : asmX lits' (off.val + out.val.length + headLen t') t' = .ok qt)
    (hqe : asmX qt.1 (off.val + out.val.length + (withHead qt.1 t' qt.2.1 qt.2.2.1 qt.2.2.2).length + 1 +
        headLen e') e' = .ok qe)
    (hf : Fit MC (off.val + out.val.length + (withHead qt.1 t' qt.2.1 qt.2.2.1 qt.2.2.2).length + 1 +
        (withHead qe.1 e' qe.2.1 qe.2.2.1 qe.2.2.2).length) qe.1 (.cond t' e')) :
    ∃ r, cedarc_kernel.assemble.asm_branch_acc lits off p t e out = ok (.Ok r) := by
  rw [cedarc_kernel.assemble.asm_branch_acc.eq_def]
  have hpe := asmX_lits_prefix e' hqe
  obtain ⟨r1, hr1⟩ := iht t' lits lits' off out qt ht hl hqt
    (fit_mono hf (by omega) hpe (by simp [uidCount]) (by simp [exprMax]))
  obtain ⟨hl1, Lt, hLt, hti⟩ := head_rel_at ht hl hqt hr1
  rw [hr1, Std.bind_ok]
  obtain ⟨l1, out1⟩ := r1
  dsimp only at hl1 hLt; up
  have nt := hti.length_eq
  have hf1 := hf.1
  obtain ⟨out2, ho2, eo2⟩ := push_instr_fwd out1 .Halt (by rw [hLt]; simp; omega)
  rw [ho2, Std.bind_ok]
  obtain ⟨le, hle, ele⟩ := add_nat_fwd off (alloc.vec.Vec.len out2)
    (by rw [len_val, eo2, hLt]; simp; omega)
  rw [hle, Std.bind_ok]
  up
  obtain ⟨out3, ho3⟩ := set_instr_fwd out2 p (.JmpIfFalse le) (by rw [eo2, hLt, hout, hp]; simp)
  rw [ho3, Std.bind_ok]
  up
  have eo3 := set_instr_ok ho3
  have hlen3 : off.val + out3.val.length =
      off.val + out.val.length + (withHead qt.1 t' qt.2.1 qt.2.2.1 qt.2.2.2).length + 1 := by
    rw [eo3, List.length_set, eo2, hLt]; simp; omega
  obtain ⟨r3, hr3⟩ := ihe e' l1 qt.1 off out3 qe he hl1 (by rw [hlen3]; exact hqe)
    (fit_mono hf (by rw [hlen3]) (List.prefix_refl _) (by simp [uidCount]) (by simp [exprMax]))
  obtain ⟨-, Le, hLe, hei⟩ := head_rel_at he hl1 (by rw [hlen3]; exact hqe) hr3
  rw [hr3, Std.bind_ok]
  obtain ⟨l2, out4⟩ := r3
  dsimp only at hLe; up
  have ne := hei.length_eq
  obtain ⟨lend, hlend, -⟩ := add_nat_fwd off (alloc.vec.Vec.len out4)
    (by rw [len_val, hLe]; simp; omega)
  rw [hlend, Std.bind_ok]
  up
  obtain ⟨out5, ho5⟩ := set_instr_fwd out4 (alloc.vec.Vec.len out1) (.Jmp lend)
    (by rw [len_val, hLe, eo3]; simp [eo2]; omega)
  rw [ho5, Std.bind_ok]
  exact ⟨_, rfl⟩

theorem u_le_seq_l (x y : Code) : uidCount x ≤ uidCount (.seq x y) := by simp [uidCount]
theorem u_le_seq_r (x y : Code) : uidCount y ≤ uidCount (.seq x y) := by simp [uidCount]
theorem e_le_seq_l (MC : Merged.MTypedExpr → Nat) (x y : Code) : exprMax MC x ≤ exprMax MC (.seq x y) := by
  simp [exprMax]
theorem e_le_seq_r (MC : Merged.MTypedExpr → Nat) (x y : Code) : exprMax MC y ≤ exprMax MC (.seq x y) := by
  simp [exprMax]

/-- The `seq x y` case of `asm_x_acc`. -/
theorem seq_fwd {MC : Merged.MTypedExpr → Nat} {x y : cedarc_kernel.ir.Code} (ihx : CHA MC x)
    (ihy : CHA MC y) {x' y' : Code} (hx : RCode x x') (hy : RCode y y')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    {off : Usize} (b : Usize) {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {q}
    (hq : asmX lits' (off.val + out.val.length) (.seq x' y') = .ok q)
    (hf : Fit MC (off.val + out.val.length + q.2.2.2.length) q.1 (.seq x' y')) :
    ∃ r, cedarc_kernel.assemble.asm_seq_acc lits off b x y out = ok (.Ok r) := by
  simp only [asmX] at hq
  obtain ⟨⟨l1, xt, xd, xb⟩, hqx, hq⟩ := except_bind_ok_iff.1 hq
  obtain ⟨⟨l2, yt, yd, yb⟩, hqy, hq⟩ := except_bind_ok_iff.1 hq
  simp only [Except.ok.injEq] at hq; subst hq
  dsimp only at hf
  simp only [List.length_append] at hf
  have hpy := asmX_lits_prefix y' hqy
  rw [cedarc_kernel.assemble.asm_seq_acc.eq_def]
  obtain ⟨r1, hr1⟩ := ihx x' lits lits' off out _ hx hl hqx
    (fit_mono hf (by om) hpy (u_le_seq_l _ _) (e_le_seq_l _ _ _))
  obtain ⟨hl1, Lx, hLx, hxi⟩ := head_rel_at hx hl hqx hr1
  rw [hr1, Std.bind_ok]
  obtain ⟨l1r, out1⟩ := r1
  dsimp only at hl1 hLx; up
  have nx := hxi.length_eq
  have e1 : off.val + out1.val.length = off.val + out.val.length + (withHead l1 x' xt xd xb).length := by
    rw [hLx, List.length_append]; om
  obtain ⟨r2, hr2⟩ := ihy y' l1r l1 off out1 _ hy hl1 (by rw [e1]; exact hqy)
    (fit_mono hf (by rw [e1]; om) (List.prefix_refl _) (u_le_seq_r _ _) (e_le_seq_r _ _ _))
  rw [hr2, Std.bind_ok]
  exact ⟨_, rfl⟩

/-- The `cond t e` case of `asm_x_acc`. -/
theorem cond_fwd {MC : Merged.MTypedExpr → Nat} {t e : cedarc_kernel.ir.Code} (iht : CHA MC t)
    (ihe : CHA MC e) {t' e' : Code} (ht : RCode t t') (he : RCode e e')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    {off : Usize} (b : Usize) {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {q}
    (hq : asmX lits' (off.val + out.val.length) (.cond t' e') = .ok q)
    (hf : Fit MC (off.val + out.val.length + q.2.2.2.length) q.1 (.cond t' e')) :
    ∃ r, cedarc_kernel.assemble.asm_cond_acc lits off b t e out = ok (.Ok r) := by
  simp only [asmX] at hq
  obtain ⟨⟨lt, tt, td, tb⟩, hqt, hq⟩ := except_bind_ok_iff.1 hq
  obtain ⟨⟨lE, et, ed, eb⟩, hqe, hq⟩ := except_bind_ok_iff.1 hq
  simp only [Except.ok.injEq] at hq; subst hq
  dsimp only at hf
  simp only [List.length_append, List.length_cons, List.length_nil] at hf
  rw [cedarc_kernel.assemble.asm_cond_acc.eq_def]
  obtain ⟨o1, ho1, eo1⟩ := push_instr_fwd out .Halt (by have := hf.1; om)
  rw [ho1, Std.bind_ok]
  have e0 : off.val + o1.val.length = off.val + out.val.length + 1 := by rw [eo1]; simp ; om
  obtain ⟨r1, hr1⟩ := branch_fwd iht ihe ht he hl (p := alloc.vec.Vec.len out) eo1 (len_val _)
    (qt := (lt, tt, td, tb)) (qe := (lE, et, ed, eb)) (by rw [e0]; exact hqt) (by rw [e0]; exact hqe)
    (fit_mono hf (by rw [e0]; om) (List.prefix_refl _) (Nat.le_refl _) (Nat.le_refl _))
  rw [hr1, Std.bind_ok]
  exact ⟨_, rfl⟩

/-- The `typeIs v ety t e` case of `asm_x_acc`. -/
theorem type_is_fwd {MC : Merged.MTypedExpr → Nat} {t e : cedarc_kernel.ir.Code} (iht : CHA MC t)
    (ihe : CHA MC e) {t' e' : Code} (ht : RCode t t') (he : RCode e e')
    (v : cedarc_kernel.types.RequestVar) (ety : cedarc_kernel.types.Name) (v' : Var) (ety' : Name)
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    {off : Usize} (b : Usize) {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {q}
    (hq : asmX lits' (off.val + out.val.length) (.typeIs v' ety' t' e') = .ok q)
    (hf : Fit MC (off.val + out.val.length + q.2.2.2.length) q.1 (.typeIs v' ety' t' e')) :
    ∃ r, cedarc_kernel.assemble.asm_type_is_acc lits off b v ety t e out = ok (.Ok r) := by
  simp only [asmX] at hq
  obtain ⟨⟨lt, tt, td, tb⟩, hqt, hq⟩ := except_bind_ok_iff.1 hq
  obtain ⟨⟨lE, et, ed, eb⟩, hqe, hq⟩ := except_bind_ok_iff.1 hq
  simp only [Except.ok.injEq] at hq; subst hq
  dsimp only at hf
  simp only [List.length_append, List.length_cons, List.length_nil] at hf
  have hf1 := hf.1
  rw [cedarc_kernel.assemble.asm_type_is_acc.eq_def]
  simp only [clone_var_total, clone_name_total, Std.bind_ok]
  obtain ⟨o1, ho1, eo1⟩ := push_instr_fwd out (.LoadVar v) (by om)
  rw [ho1, Std.bind_ok]
  obtain ⟨o2, ho2, eo2⟩ := push_instr_fwd o1 (.IsType ety) (by rw [eo1]; simp ; om)
  rw [ho2, Std.bind_ok]
  obtain ⟨o3, ho3, eo3⟩ := push_instr_fwd o2 .Halt (by rw [eo2, eo1]; simp ; om)
  rw [ho3, Std.bind_ok]
  have e0 : off.val + o3.val.length = off.val + out.val.length + 3 := by
    rw [eo3, eo2, eo1]; simp ; om
  obtain ⟨r1, hr1⟩ := branch_fwd iht ihe ht he hl (p := alloc.vec.Vec.len o2) eo3 (len_val _)
    (qt := (lt, tt, td, tb)) (qe := (lE, et, ed, eb)) (by rw [e0]; exact hqt) (by rw [e0]; exact hqe)
    (fit_mono hf (by rw [e0]; om) (List.prefix_refl _) (by simp [uidCount]) (by simp [exprMax]))
  rw [hr1, Std.bind_ok]
  exact ⟨_, rfl⟩

/-- The `guard m t` case of `asm_x_acc`. -/
theorem guard_fwd {MC : Merged.MTypedExpr → Nat} (hC : CompileExprComplete MC)
    {t : cedarc_kernel.ir.Code} (iht : CHA MC t) {m : cedarc_kernel.types.MTypedExpr}
    {m' : Merged.MTypedExpr} {t' : Code} (hm : RMExpr m m') (ht : RCode t t')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    {off : Usize} (b : Usize) {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {q}
    (hq : asmX lits' (off.val + out.val.length) (.guard m' t') = .ok q)
    (hf : Fit MC (off.val + out.val.length + q.2.2.2.length) q.1 (.guard m' t')) :
    ∃ r, cedarc_kernel.assemble.asm_guard_acc lits off b m t out = ok (.Ok r) := by
  simp only [asmX] at hq
  obtain ⟨⟨l1, ci⟩, hqc, hq⟩ := except_bind_ok_iff.1 hq
  obtain ⟨⟨lt, tt, td, tb⟩, hqt, hq⟩ := except_bind_ok_iff.1 hq
  simp only [Except.ok.injEq] at hq; subst hq
  dsimp only at hf hqt
  simp only [List.length_append, List.length_cons, List.length_nil] at hf
  have hf1 := hf.1
  have hpt := asmX_lits_prefix t' hqt
  rw [cedarc_kernel.assemble.asm_guard_acc.eq_def]
  obtain ⟨r1, hr1⟩ := hC hl off hm out hqc (by om)
    (by have := prefix_size hpt; have := hf.2.1; om)
    (by have := hf.2.2.2.2; simp only [exprMax] at this; om)
  obtain ⟨q1, hq1, hl1, Lc, hLc, hci⟩ := compile_expr_acc_rel hl off hm hr1
  rw [hqc] at hq1
  cases eok_inj hq1
  rw [hr1, Std.bind_ok]
  obtain ⟨l1r, out1⟩ := r1
  dsimp only at hl1 hLc; up
  have nc := hci.length_eq
  obtain ⟨o2, ho2, eo2⟩ := push_instr_fwd out1 .Halt (by rw [hLc]; simp ; om)
  rw [ho2, Std.bind_ok]
  have e1 : off.val + o2.val.length = off.val + out.val.length + ci.length + 1 := by
    rw [eo2, hLc]; simp ; om
  obtain ⟨r2, hr2⟩ := iht t' l1r l1 off o2 _ ht hl1 (by rw [e1]; exact hqt)
    (fit_mono hf (by rw [e1]; om) (List.prefix_refl _) (by simp [uidCount])
      (by simp [exprMax]))
  obtain ⟨-, Lt, hLt, hti⟩ := head_rel_at ht hl1 (by rw [e1]; exact hqt) hr2
  rw [hr2, Std.bind_ok]
  obtain ⟨l2r, o3⟩ := r2
  dsimp only at hLt; up
  have nt := hti.length_eq
  obtain ⟨lend, hlend, -⟩ := add_nat_fwd off (alloc.vec.Vec.len o3)
    (by rw [len_val, hLt, eo2, hLc]; simp ; om)
  rw [hlend, Std.bind_ok]
  up
  obtain ⟨o4, ho4⟩ := set_instr_fwd o3 (alloc.vec.Vec.len out1) (.JmpIfFalse lend)
    (by rw [len_val, hLt, eo2]; simp)
  rw [ho4, Std.bind_ok]
  exact ⟨_, rfl⟩

/-- The `handle x h` case of `asm_x_acc`. -/
theorem handle_fwd {MC : Merged.MTypedExpr → Nat} {x y : cedarc_kernel.ir.Code} (ihx : CHA MC x)
    (ihy : CHA MC y) {x' y' : Code} (hx : RCode x x') (hy : RCode y y')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    {off : Usize} (b : Usize) {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {q}
    (hq : asmX lits' (off.val + out.val.length) (.handle x' y') = .ok q)
    (hf : Fit MC (off.val + out.val.length + q.2.2.2.length) q.1 (.handle x' y')) :
    ∃ r, cedarc_kernel.assemble.asm_handle_acc lits off b x y out = ok (.Ok r) := by
  simp only [asmX] at hq
  obtain ⟨⟨lx, xt, xd, xb⟩, hqx, hq⟩ := except_bind_ok_iff.1 hq
  obtain ⟨⟨ly, yt, yd, yb⟩, hqy, hq⟩ := except_bind_ok_iff.1 hq
  simp only [Except.ok.injEq] at hq; subst hq
  dsimp only at hf
  simp only [List.length_append, List.length_cons, List.length_nil] at hf
  have hf1 := hf.1
  have hpy := asmX_lits_prefix y' hqy
  rw [cedarc_kernel.assemble.asm_handle_acc.eq_def]
  obtain ⟨o1, ho1, eo1⟩ := push_instr_fwd out .Halt (by om)
  rw [ho1, Std.bind_ok]
  have e0 : off.val + o1.val.length = off.val + out.val.length + 1 := by rw [eo1]; simp ; om
  obtain ⟨r1, hr1⟩ := ihx x' lits lits' off o1 _ hx hl (by rw [e0]; exact hqx)
    (fit_mono hf (by rw [e0]; om) hpy (by simp [uidCount]) (by simp [exprMax]))
  obtain ⟨hl1, Lx, hLx, hxi⟩ := head_rel_at hx hl (by rw [e0]; exact hqx) hr1
  rw [hr1, Std.bind_ok]
  obtain ⟨l1r, o2⟩ := r1
  dsimp only at hl1 hLx; up
  have nx := hxi.length_eq
  obtain ⟨o3, ho3, eo3⟩ := push_instr_fwd o2 .TryEnd (by rw [hLx, eo1]; simp ; om)
  rw [ho3, Std.bind_ok]
  obtain ⟨o4, ho4, eo4⟩ := push_instr_fwd o3 .Halt (by rw [eo3, hLx, eo1]; simp ; om)
  rw [ho4, Std.bind_ok]
  obtain ⟨lh, hlh, elh⟩ := add_nat_fwd off (alloc.vec.Vec.len o4)
    (by rw [len_val, eo4, eo3, hLx, eo1]; simp ; om)
  rw [hlh, Std.bind_ok]
  up
  obtain ⟨o5, ho5⟩ := set_instr_fwd o4 (alloc.vec.Vec.len out) (.TryBeg lh)
    (by rw [len_val, eo4, eo3, hLx, eo1]; simp)
  rw [ho5, Std.bind_ok]
  up
  have eo5 := set_instr_ok ho5
  have e1 : off.val + o5.val.length =
      off.val + out.val.length + 1 + (withHead lx x' xt xd xb).length + 2 := by
    rw [eo5, List.length_set, eo4, eo3, hLx, eo1]; simp ; om
  obtain ⟨r2, hr2⟩ := ihy y' l1r lx off o5 _ hy hl1 (by rw [e1]; exact hqy)
    (fit_mono hf (by rw [e1]; om) (List.prefix_refl _) (by simp [uidCount]) (by simp [exprMax]))
  obtain ⟨-, Ly, hLy, hyi⟩ := head_rel_at hy hl1 (by rw [e1]; exact hqy) hr2
  rw [hr2, Std.bind_ok]
  obtain ⟨l2r, o6⟩ := r2
  dsimp only at hLy; up
  have ny := hyi.length_eq
  obtain ⟨lend, hlend, -⟩ := add_nat_fwd off (alloc.vec.Vec.len o6)
    (by rw [len_val, hLy]; simp ; om)
  rw [hlend, Std.bind_ok]
  up
  obtain ⟨o7, ho7⟩ := set_instr_fwd o6 (alloc.vec.Vec.len o3) (.Jmp lend)
    (by rw [len_val, hLy, eo5]; simp [eo4]; om)
  rw [ho7, Std.bind_ok]
  exact ⟨_, rfl⟩

theorem head_var_is_ex (e : cedarc_kernel.ir.Code) (v : cedarc_kernel.types.RequestVar) :
    ∃ b, cedarc_kernel.assemble.head_var_is e v = ok b := by
  cases e <;> simp only [cedarc_kernel.assemble.head_var_is]
  all_goals first
    | exact ⟨_, rfl⟩
    | (rename_i w _ _ _; obtain ⟨b, hb, -⟩ := spec_ok_exists (var_eq_spec w v); exact ⟨b, hb⟩)

/-- The `uidIn v us t e` case of `asm_x_acc`. -/
theorem uid_in_fwd {MC : Merged.MTypedExpr → Nat} {t e : cedarc_kernel.ir.Code} (iht : CHA MC t)
    (ihe : CHA MC e) (ihex : CXA MC e) {t' e' : Code} (ht : RCode t t') (he : RCode e e')
    {v : cedarc_kernel.types.RequestVar} {us : alloc.vec.Vec cedarc_kernel.types.Uid}
    {us' : List EntityUID} (hus : List.Forall₂ RUid us.val us')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    {off b : Usize} {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {q}
    (hb : b.val = off.val + out.val.length)
    (hq : asmX lits' (off.val + out.val.length) (.uidIn (absVar v) us' t' e') = .ok q)
    (hf : Fit MC (off.val + out.val.length + q.2.2.2.length) q.1 (.uidIn (absVar v) us' t' e')) :
    ∃ r, cedarc_kernel.assemble.asm_uid_in_acc lits off b v us t e out = ok (.Ok r) := by
  simp only [asmX] at hq
  obtain ⟨⟨lt, tt, td, tb⟩, hqt, hq⟩ := except_bind_ok_iff.1 hq
  have hpu := (internUids_spec us' (lits := lits') rfl).1
  have hlu := (internUids_spec us' (lits := lits') rfl).2.length_eq
  have hpt := asmX_lits_prefix t' hqt
  have hf1 := hf.1
  have hfu := hf.2.2.2.1
  simp only [uidCount] at hfu
  rw [cedarc_kernel.assemble.asm_uid_in_acc.eq_def]
  -- the final table of literals is an extension of the table after `t`
  have hfin : lt.toList <+: q.1.toList := by
    split at hq
    · obtain ⟨⟨lE, et, ed, eb⟩, hqe, hq⟩ := except_bind_ok_iff.1 hq
      simp only [Except.ok.injEq] at hq; subst hq; exact asmX_lits_prefix e' hqe
    · obtain ⟨⟨lE, et, ed, eb⟩, hqe, hq⟩ := except_bind_ok_iff.1 hq
      simp only [Except.ok.injEq] at hq; subst hq; exact asmX_lits_prefix e' hqe
  have hlenq : (withHead lt t' tt td tb).length + 1 ≤ q.2.2.2.length := by
    split at hq
    · obtain ⟨⟨lE, et, ed, eb⟩, hqe, hq⟩ := except_bind_ok_iff.1 hq
      simp only [Except.ok.injEq] at hq; subst hq; simp
    · obtain ⟨⟨lE, et, ed, eb⟩, hqe, hq⟩ := except_bind_ok_iff.1 hq
      simp only [Except.ok.injEq] at hq; subst hq; simp
  obtain ⟨⟨l1, ur⟩, hiu⟩ := intern_uids_fwd hl hus
    (by have := prefix_size (hpt.trans hfin); have := hf.2.1; om)
  obtain ⟨hl1, hur⟩ := intern_uids_rel hl hus hiu
  rw [hiu, Std.bind_ok]
  up
  obtain ⟨r1, hr1⟩ := iht t' l1 _ off out _ ht hl1 hqt
    (fit_mono hf (by om) hfin (by simp [uidCount]; om) (by simp [exprMax]))
  obtain ⟨hl2, Lt, hLt, hti⟩ := head_rel_at ht hl1 hqt hr1
  rw [hr1, Std.bind_ok]
  obtain ⟨l2, out1⟩ := r1
  dsimp only at hl2 hLt; up
  have nt := hti.length_eq
  obtain ⟨out2, ho2, eo2⟩ := push_instr_fwd out1 .Halt (by rw [hLt]; simp ; om)
  rw [ho2, Std.bind_ok]
  have e1 : off.val + out2.val.length =
      off.val + out.val.length + (withHead lt t' tt td tb).length + 1 := by
    rw [eo2, hLt]; simp ; om
  obtain ⟨c1, hc1⟩ := head_var_is_ex e v
  rw [hc1, Std.bind_ok]
  have hc1' := head_var_is_rel he v hc1
  split at hq
  · rename_i hhv
    have hc : c1 = true := by rw [hc1']; exact hhv
    simp only [hc, ↓reduceIte]
    obtain ⟨⟨lE, et, ed, eb⟩, hqe, hq⟩ := except_bind_ok_iff.1 hq
    simp only [Except.ok.injEq] at hq; subst hq
    dsimp only at hf hfin hlenq
    simp only [List.length_append, List.length_cons, List.length_nil] at hf
    have hf2 := hf.1
    have hte := asmX_tbl_le e' hqe
    obtain ⟨r2, hr2⟩ := ihex e' l2 lt off out2 _ he hl2 (by rw [e1]; exact hqe)
      (fit_mono hf (by rw [e1]; om) (List.prefix_refl _) (by simp [uidCount]) (by simp [exprMax]))
    obtain ⟨q2, hq2, -, het, -, Le, hLe, heb⟩ := asm_x_acc_all e e' l2 lt off out2 _ he hl2 hr2
    rw [e1, hqe] at hq2
    cases eok_inj hq2
    rw [hr2, Std.bind_ok]
    obtain ⟨l3, et, ed, out3⟩ := r2
    dsimp only at hLe het; up
    have ne := heb.length_eq
    obtain ⟨lend, hlend, -⟩ := add_nat_fwd off (alloc.vec.Vec.len out3)
      (by rw [len_val, hLe, eo2, hLt]; simp ; om)
    rw [hlend, Std.bind_ok]
    up
    obtain ⟨out4, ho4⟩ := set_instr_fwd out3 (alloc.vec.Vec.len out1) (.Jmp lend)
      (by rw [len_val, hLe, eo2]; simp)
    rw [ho4, Std.bind_ok]
    up
    have hurl : ur.val.length = us'.length := by
      have := congrArg List.length hur; simp at this; om
    obtain ⟨tb, htb⟩ := tbl_of_fwd ur b et (by have := het.length_eq; om)
    rw [htb, Std.bind_ok]
    exact ⟨_, rfl⟩
  · rename_i hhv
    have hc : c1 = false := by rw [hc1']; simpa using hhv
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨⟨lE, et, ed, eb⟩, hqe, hq⟩ := except_bind_ok_iff.1 hq
    simp only [Except.ok.injEq] at hq; subst hq
    dsimp only at hf hfin hlenq
    simp only [List.length_append, List.length_cons, List.length_nil] at hf
    have hf2 := hf.1
    obtain ⟨le, hle, ele⟩ := add_nat_fwd off (alloc.vec.Vec.len out2)
      (by rw [len_val, e1]; om)
    rw [hle, Std.bind_ok]
    up
    obtain ⟨r2, hr2⟩ := ihe e' l2 lt off out2 _ he hl2 (by rw [e1]; exact hqe)
      (fit_mono hf (by rw [e1]; om) (List.prefix_refl _) (by simp [uidCount]) (by simp [exprMax]))
    obtain ⟨-, Le, hLe, hei⟩ := head_rel_at he hl2 (by rw [e1]; exact hqe) hr2
    rw [hr2, Std.bind_ok]
    obtain ⟨l3, out3⟩ := r2
    dsimp only at hLe; up
    have ne := hei.length_eq
    obtain ⟨lend, hlend, -⟩ := add_nat_fwd off (alloc.vec.Vec.len out3)
      (by rw [len_val, hLe, eo2, hLt]; simp ; om)
    rw [hlend, Std.bind_ok]
    up
    obtain ⟨out4, ho4⟩ := set_instr_fwd out3 (alloc.vec.Vec.len out1) (.Jmp lend)
      (by rw [len_val, hLe, eo2]; simp)
    rw [ho4, Std.bind_ok]
    up
    have hurl : ur.val.length = us'.length := by
      have := congrArg List.length hur; simp at this; om
    obtain ⟨tb, htb⟩ := tbl_of_fwd ur b (alloc.vec.Vec.new _) (by simp)
    rw [htb, Std.bind_ok]
    exact ⟨_, rfl⟩

/-- The start of every case of `asm_x_acc`: the start `off + out.len()` fits. -/
theorem asm_x_start {MC : Merged.MTypedExpr → Nat} {n : Nat} {L : Array Cedarx.Lit} {c' : Code}
    {off : Usize} {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr}
    (hf : Fit MC n L c') (hn : off.val + out.val.length ≤ n) :
    ∃ b : Usize, cedarc_kernel.compiler.add_nat off (alloc.vec.Vec.len out) = ok (.Ok b) ∧
      b.val = off.val + out.val.length := by
  obtain ⟨b, hb, eb⟩ := add_nat_fwd off (alloc.vec.Vec.len out) (by rw [len_val]; have := hf.1; omega)
  exact ⟨b, hb, by rw [eb, len_val]⟩

/-- **Completeness of `asm_x_acc`**, given the completeness of `compile_expr_acc`. -/
theorem asm_x_fwd {MC : Merged.MTypedExpr → Nat} (hC : CompileExprComplete MC) :
    ∀ c, CXA MC c := by
  intro c
  induction c with
  | Expr m =>
    intro c' lits lits' off out q hc hl hq hf
    cases c' <;> simp only [RCode] at hc
    rename_i m'
    simp only [asmX] at hq
    obtain ⟨⟨l1, ci⟩, hqc, hq⟩ := except_bind_ok_iff.1 hq
    simp only [Except.ok.injEq] at hq; subst hq
    dsimp only at hf
    obtain ⟨b, hb, -⟩ := asm_x_start (off := off) (out := out) hf (by omega)
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def]; simp only [hb, Std.bind_ok]
    simp only [deref_bind]
    obtain ⟨r1, hr1⟩ := hC hl off hc out hqc hf.1 hf.2.1 (by have := hf.2.2.2.2; simpa [exprMax] using this)
    rw [hr1, Std.bind_ok]
    exact ⟨_, rfl⟩
  | ActionEq uid =>
    intro c' lits lits' off out q hc hl hq hf
    cases c' <;> simp only [RCode] at hc
    rename_i uid'
    simp only [asmX, Except.ok.injEq] at hq; subst hq
    dsimp only at hf
    obtain ⟨b, hb, -⟩ := asm_x_start (off := off) (out := out) hf (by omega)
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def]; simp only [hb, Std.bind_ok]
    simp only [clone_uid_total, Std.bind_ok]
    have hp := (internLitL_spec (lits := lits') (l := .uid uid')
        (lits' := (internLitA lits' (.uid uid')).1) (r := (internLitA lits' (.uid uid')).2) rfl).2
    obtain ⟨⟨l1, k⟩, hk⟩ := intern_lit_a_fwd hl
      (by have := prefix_size hp; have := hf.2.1; omega) (.Uid uid)
    rw [hk, Std.bind_ok]
    up
    have hf1 := hf.1
    simp only [List.length_cons, List.length_nil] at hf1
    obtain ⟨o1, ho1, eo1⟩ := push_instr_fwd out (.LoadVar .Action) (by omega)
    rw [ho1, Std.bind_ok]
    obtain ⟨o2, ho2, eo2⟩ := push_instr_fwd o1 (.PushUid k) (by rw [eo1]; simp; omega)
    rw [ho2, Std.bind_ok]
    obtain ⟨o3, ho3, -⟩ := push_instr_fwd o2 .Eq (by rw [eo2, eo1]; simp; omega)
    rw [ho3, Std.bind_ok]
    exact ⟨_, rfl⟩
  | UidIn v us t e iht ihe =>
    intro c' lits lits' off out q hc hl hq hf
    cases c' <;> simp only [RCode] at hc
    obtain ⟨hv, hus, ht, he⟩ := hc
    subst hv
    obtain ⟨b, hb, eb⟩ := asm_x_start (off := off) (out := out) hf (by omega)
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def]; simp only [hb, Std.bind_ok]
    exact uid_in_fwd (head_fwd iht) (head_fwd ihe) ihe ht he hus hl eb hq hf
  | TypeIs v ety t e iht ihe =>
    intro c' lits lits' off out q hc hl hq hf
    cases c' <;> simp only [RCode] at hc
    obtain ⟨hv, hn, ht, he⟩ := hc
    obtain ⟨b, hb, -⟩ := asm_x_start (off := off) (out := out) hf (by omega)
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def]; simp only [hb, Std.bind_ok]
    exact type_is_fwd (head_fwd iht) (head_fwd ihe) ht he v ety _ _ hl b hq hf
  | Lit v =>
    intro c' lits lits' off out q hc hl hq hf
    cases c' <;> simp only [RCode] at hc
    simp only [asmX, Except.ok.injEq] at hq; subst hq
    obtain ⟨b, hb, -⟩ := asm_x_start (off := off) (out := out) hf (by simp)
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def]; simp only [hb, Std.bind_ok]
    exact one_fwd b _ (by have := hf.1; simp at this; omega)
  | Pick d =>
    intro c' lits lits' off out q hc hl hq hf
    cases c' <;> simp only [RCode] at hc
    simp only [asmX, Except.ok.injEq] at hq; subst hq
    obtain ⟨b, hb, -⟩ := asm_x_start (off := off) (out := out) hf (by simp)
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def]; simp only [hb, Std.bind_ok]
    exact one_fwd b _ (by have := hf.1; simp at this; omega)
  | SetRes k =>
    intro c' lits lits' off out q hc hl hq hf
    cases c' <;> simp only [RCode] at hc
    simp only [asmX, Except.ok.injEq] at hq; subst hq
    obtain ⟨b, hb, -⟩ := asm_x_start (off := off) (out := out) hf (by simp)
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def]; simp only [hb, Std.bind_ok]
    exact one_fwd b _ (by have := hf.1; simp at this; omega)
  | SetErr k =>
    intro c' lits lits' off out q hc hl hq hf
    cases c' <;> simp only [RCode] at hc
    simp only [asmX, Except.ok.injEq] at hq; subst hq
    obtain ⟨b, hb, -⟩ := asm_x_start (off := off) (out := out) hf (by simp)
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def]; simp only [hb, Std.bind_ok]
    exact one_fwd b _ (by have := hf.1; simp at this; omega)
  | Seq x y ihx ihy =>
    intro c' lits lits' off out q hc hl hq hf
    cases c' <;> simp only [RCode] at hc
    obtain ⟨hx, hy⟩ := hc
    obtain ⟨b, hb, -⟩ := asm_x_start (off := off) (out := out) hf (by omega)
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def]; simp only [hb, Std.bind_ok]
    exact seq_fwd (head_fwd ihx) (head_fwd ihy) hx hy hl b hq hf
  | Cond t e iht ihe =>
    intro c' lits lits' off out q hc hl hq hf
    cases c' <;> simp only [RCode] at hc
    obtain ⟨ht, he⟩ := hc
    obtain ⟨b, hb, -⟩ := asm_x_start (off := off) (out := out) hf (by omega)
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def]; simp only [hb, Std.bind_ok]
    exact cond_fwd (head_fwd iht) (head_fwd ihe) ht he hl b hq hf
  | Handle x y ihx ihy =>
    intro c' lits lits' off out q hc hl hq hf
    cases c' <;> simp only [RCode] at hc
    obtain ⟨hx, hy⟩ := hc
    obtain ⟨b, hb, -⟩ := asm_x_start (off := off) (out := out) hf (by omega)
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def]; simp only [hb, Std.bind_ok]
    exact handle_fwd (head_fwd ihx) (head_fwd ihy) hx hy hl b hq hf
  | Guard m t iht =>
    intro c' lits lits' off out q hc hl hq hf
    cases c' <;> simp only [RCode] at hc
    obtain ⟨hm, ht⟩ := hc
    obtain ⟨b, hb, -⟩ := asm_x_start (off := off) (out := out) hf (by omega)
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def]; simp only [hb, Std.bind_ok]
    simp only [deref_bind]
    exact guard_fwd hC (head_fwd iht) hm ht hl b hq hf
  | Halt =>
    intro c' lits lits' off out q hc hl hq hf
    cases c' <;> simp only [RCode] at hc
    simp only [asmX, Except.ok.injEq] at hq; subst hq
    obtain ⟨b, hb, -⟩ := asm_x_start (off := off) (out := out) hf (by simp)
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def]; simp only [hb, Std.bind_ok]
    exact one_fwd b _ (by have := hf.1; simp at this; omega)
  | Skip =>
    intro c' lits lits' off out q hc hl hq hf
    cases c' <;> simp only [RCode] at hc
    simp only [asmX, Except.ok.injEq] at hq; subst hq
    obtain ⟨b, hb, -⟩ := asm_x_start (off := off) (out := out) hf (by simp)
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def]; simp only [hb, Std.bind_ok]
    exact ⟨_, rfl⟩

/-- Returns the measure of the assembler at the Lean arguments of `IR.asm lits base c`: the
    maximum of the end of the code (`base` plus its length), the size of the final literal
    table plus one, the largest uid key of that table (`keyMax`), the number of uids of the
    `uidIn` nodes of `c` (`uidCount`) and the measure `MC` of the expressions of `c`
    (`exprMax`); 0 when `IR.asm` returns an error. -/
def asmMeasOf (MC : Merged.MTypedExpr → Nat) (lits : Array Cedarx.Lit) (base : Nat) (c : Code) : Nat :=
  match IR.asm lits base c with
  | .ok (L, code) => max (base + code.length) (max (L.size + 1) (max (keyMax L)
      (max (uidCount c) (exprMax MC c))))
  | .error _ => 0

/-- **Completeness of `asm`**, given the completeness of `compile_expr_acc` with the measure
    `MC`: for every Rust IR code `c`, literal table `lits` and base related to the Lean `c'`,
    `lits'` and base, if `IR.asm lits' base c'` returns and `asmMeasOf MC lits' base c'` is at
    most `Usize.max`, then `asm lits base c` returns `Ok`. -/
theorem asm_complete_of {MC : Merged.MTypedExpr → Nat} (hC : CompileExprComplete MC) :
    AsmComplete (asmMeasOf MC) := by
  intro c c' hc lits lits' hl base hL hfit
  obtain ⟨⟨L, code⟩, hq⟩ := hL
  unfold IR.asm at hq
  obtain ⟨⟨l1, t1, d1, b1⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
  simp only [Except.ok.injEq] at hq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
  have hm : asmMeasOf MC lits' base.val c' = max (base.val + (withHead l1 c' t1 d1 b1).length)
      (max (l1.size + 1) (max (keyMax l1) (max (uidCount c') (exprMax MC c')))) := by
    unfold asmMeasOf IR.asm
    rw [hq1]; rfl
  rw [hm] at hfit
  unfold cedarc_kernel.assemble.asm
  exact head_fwd (asm_x_fwd hC c) c' lits lits' base _ (l1, t1, d1, b1) hc hl
    (by simpa using hq1)
    ⟨by simp; omega, by simp; omega, by simp; omega, by omega, by omega⟩

end CedarcProofs
