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
module

public import CedarcSpec.Thm.Program.Size
import all CedarcSpec.Exec.Compiler
import all CedarcSpec.Exec.Assemble
import all CedarcSpec.Thm.Compiler.CompileRun
import all CedarcSpec.Thm.Compiler.Size
import all CedarcSpec.Thm.Program.Size

/-!
# The instructions of more than 5 bytes are bounded by the bound

We call an instruction *heavy* if its wire encoding contains a name or a pattern of the input:
`isType`, `like`, `getAttr`, `hasAttr`, `hasAttrs` and `mkRecord`. We call an instruction
*weighted* if its wire encoding has more than 5 bytes for some operand: the heavy instructions,
the pushes of a literal (`pushInt`, `pushNum`, `pushStr`, `pushUid`,
`pushIp`) and `jmpAct`. The weight `pw i` of an instruction is 4 if it is heavy, 3 if it is a
push of a literal, 2 if it is a `jmpAct`, and 0 otherwise. We prove that the weights of the code
that the assembler emits for a code `c` sum to at most `IR.bound c` (`asm_psum_le`). The proof
follows the mutual recursion of `compileAtL_length` (`spec/CedarcSpec/Thm/Compiler/Size.lean`)
with the weight sum `psum` in place of the length: a node of an expression has at
most one weighted instruction of its own, of weight at most 4; an `actionEq` node has one push
in its 3 instructions of the bound; the head `jmpAct` of a `uidIn` chain is paid by the 2
instructions of the bound of the first `uidIn` node of the chain, whose own instruction is a
`jmp`.

It is a `module` because it uses the lemmas about `cost` of
`spec/CedarcSpec/Thm/Compiler/Size.lean`, which are private to that file.
-/

open Cedarx
open Cedar.Spec
open Cedarc Cedarc.Compiler Cedarc.Merged

namespace CedarcProofs.SzQ

/-- Returns 4 for an instruction whose wire encoding contains a name or a pattern (`isType`,
    `like`, `getAttr`, `hasAttr`, `hasAttrs` and `mkRecord`), 3 for a push of a literal
    (`pushInt`, `pushNum`, `pushStr`, `pushUid` and `pushIp`), 2 for a `jmpAct`, and 0 for the
    other instructions. -/
@[expose] public def pw : Instr → Nat
  | .isType _ | .like _ | .getAttr _ _ | .hasAttr _ | .hasAttrs _ _ | .mkRecord _ => 4
  | .pushInt _ | .pushNum _ _ | .pushStr _ | .pushUid _ | .pushIp _ => 3
  | .jmpAct _ _ _ => 2
  | _ => 0

/-- Returns the sum of the weights `pw` of the instructions of `l`. -/
@[expose] public def psum (l : List Instr) : Nat := (l.map pw).sum

/-- Returns the weight of a slot of jumping code: `pw i` for an instruction `i`, and 0 for a
    jump. -/
def qw : Compiler.Slot → Nat
  | .ins i => pw i
  | .jf | .jt => 0

/-- Returns the sum of the weights `qw` of the slots of `l`. -/
def qsum (l : List Compiler.Slot) : Nat := (l.map qw).sum

public theorem pw_le (i : Instr) : pw i ≤ 4 := by
  cases i <;> simp [pw]

@[simp] public theorem psum_nil : psum [] = 0 := rfl

@[simp] public theorem psum_cons (i : Instr) (l : List Instr) : psum (i :: l) = pw i + psum l := by
  simp [psum]

@[simp] public theorem psum_append (l l' : List Instr) : psum (l ++ l') = psum l + psum l' := by
  simp [psum]

@[simp] theorem qsum_nil : qsum [] = 0 := rfl

@[simp] theorem qsum_cons (i : Compiler.Slot) (l : List Compiler.Slot) :
    qsum (i :: l) = qw i + qsum l := by
  simp [qsum]

@[simp] theorem qsum_append (l l' : List Compiler.Slot) : qsum (l ++ l') = qsum l + qsum l' := by
  simp [qsum]

theorem psum_fill (n : Nat) : ∀ l : List Compiler.Slot, psum (Compiler.fill n l) = qsum l
  | [] => rfl
  | .ins _ :: l | .jf :: l | .jt :: l => by simp [Compiler.fill, psum_fill n l, qw, pw]

theorem qsum_map_ins : ∀ l : List Instr, qsum (l.map .ins) = psum l
  | [] => rfl
  | _ :: l => by simp [qsum_map_ins l, qw]

theorem qsum_condLeaf (mi : List Instr) (on : Bool) : qsum (condLeaf mi on) = psum mi := by
  cases on <;> simp [condLeaf, qsum_map_ins, qw]

theorem compileListL_psum_of :
    ∀ {xs : List MTypedExpr} {base : Nat} {lits : Array Lit} {ctx : SCtx} {bodies : List (List Instr)}
      {base' : Nat} {lits' : Array Lit},
      (∀ x ∈ xs, ∀ (lits : Array Lit) base (ctx : SCtx) lits' (code : List Instr),
        compileAtL lits base x ctx = .ok (lits', code) → psum code ≤ cost (keys ctx) x) →
      compileListL xs base lits ctx = .ok (bodies, base', lits') →
      psum bodies.flatten ≤ costList (keys ctx) xs
  | [], base, lits, ctx, bodies, base', lits', _, h => by
    rw [compileListL_nil] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    simp
  | x :: xs, base, lits, ctx, bodies, base', lits', hx, h => by
    obtain ⟨l₁, b, h₁, bs, h₂, rfl⟩ := compileListL_cons_ok.1 h
    have p₁ := hx x (by simp) _ _ _ _ _ h₁
    have p₂ := compileListL_psum_of (fun y hy => hx y (by simp [hy])) h₂
    rw [keys_shift] at p₂
    simp only [List.flatten_cons, psum_append, costList]
    omega

mutual

/-- The weights of the code of `m` sum to at most `cost`, one less if `m` is not shared. -/
theorem compileAtL_psum :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit} {code : List Instr},
      compileAtL lits base m ctx = .ok (lits', code) →
      psum code ≤ cost (keys ctx) m ∧ (MTypedExpr.untyped m ∉ keys ctx → psum code + 1 ≤ cost (keys ctx) m)
  | m, lits, base, ctx, lits', code, h => by
    have h1 := one_le_cost (keys ctx) m
    have h5 : MTypedExpr.untyped m ∉ keys ctx → 5 ≤ cost (keys ctx) m := fun hm => by
      rw [cost_nokey hm]; omega
    by_cases hd : m.deadEverywhere = true
    · rw [compileAtL_dead hd] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨by simp [pw], fun hm => by have := h5 hm; simp [pw]; omega⟩
    replace hd : m.deadEverywhere = false := by simpa using hd
    cases hf : Compiler.foldB m with
    | some b =>
      rw [compileAtL_fold hd hf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨by simp [pw], fun hm => by have := h5 hm; simp [pw]; omega⟩
    | none =>
    cases hl : lookupS ctx (MTypedExpr.untyped m) with
    | some k =>
      rw [compileAtL_hit hd hf hl] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      refine ⟨by simp [pw], fun hm => ?_⟩
      rw [← lookupS_none_iff] at hm; simp [hm] at hl
    | none =>
      rw [compileAtL_miss hd hf hl] at h
      have hm := lookupS_none_iff.1 hl
      have := bindThenL_psum (fun s hs => leftPath_lt (candsL_sub hs)) hm (candsL_ok ctx m) h
      exact ⟨by omega, fun _ => this⟩
  termination_by m => (sizeOf m, 2, 0)

/-- The weights of the jumping code of `m` sum to at most `cost`. -/
theorem condAtL_psum :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {on : Bool} {lits' : Array Lit}
      {code : List Compiler.Slot},
      condAtL lits base m ctx on = .ok (lits', code) → qsum code ≤ cost (keys ctx) m
  | m, lits, base, ctx, on, lits', code, h => by
    match m, h with
    | .and a b _, h =>
      rcases condAtL_and_ok.1 h with ⟨hs, _, _, h₁, _, h₂, rfl⟩ | ⟨-, _, h₁, rfl⟩
      · have p₁ := condAtL_psum h₁
        have p₂ := condAtL_psum h₂
        rw [cost_nokey (splitsL_nokey hs)]
        simp only [kids]
        cases on <;> simp [qsum_map_ins, psum_fill] <;> omega
      · have := (compileAtL_psum h₁).1; rw [qsum_condLeaf]; omega
    | .or a b _, h =>
      rcases condAtL_or_ok.1 h with ⟨hs, _, _, h₁, _, h₂, rfl⟩ | ⟨-, _, h₁, rfl⟩
      · have p₁ := condAtL_psum h₁
        have p₂ := condAtL_psum h₂
        rw [cost_nokey (splitsL_nokey hs)]
        simp only [kids]
        cases on <;> simp [qsum_map_ins, psum_fill] <;> omega
      · have := (compileAtL_psum h₁).1; rw [qsum_condLeaf]; omega
    | .lit _ _, h | .var _ _, h | .ite _ _ _ _, h | .unaryApp _ _ _, h | .binaryApp _ _ _ _, h
    | .getAttr _ _ _, h | .hasAttr _ _ _, h | .extHasAttr _ _ _ _, h | .set _ _, h
    | .record _ _, h | .call _ _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := (condAtL_leaf_ok (fun _ _ _ => ⟨by simp, by simp⟩)).1 h
      have := (compileAtL_psum h₁).1; rw [qsum_condLeaf]; omega
  termination_by m => (sizeOf m, 4, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; simp; omega)

/-- `let s₁ in … let sₙ in m`: each `sᵢ` is paid by its first occurrence in `m`. -/
theorem bindThenL_psum :
    ∀ {cs : List MTypedExpr} {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit}
      {code : List Instr}, (∀ s ∈ cs, sizeOf s < sizeOf m) → MTypedExpr.untyped m ∉ keys ctx →
      BindOK ctx m cs →
      bindThenL cs lits base m ctx = .ok (lits', code) → psum code + 1 ≤ cost (keys ctx) m
  | [], m, lits, base, ctx, lits', code, _, hm, _, h => by
    rw [bindThenL_nil] at h
    exact nodeL_psum hm h
  | s :: ss, m, lits, base, ctx, lits', code, hcs, hm, hok, h => by
    obtain ⟨_, si, h₁, ri, h₂, rfl⟩ := bindThenL_cons_ok.1 h
    obtain ⟨hsp, hsk, hup⟩ := hok.1 s (by simp)
    have hne : MTypedExpr.untyped m ≠ MTypedExpr.untyped s := fun he => by
      have := leftPath_nodes hsp; simp [mnodes, he] at this
    have hm' : MTypedExpr.untyped m ∉ keys ((MTypedExpr.untyped s, 0) :: shift ctx) := by
      rw [keys_cons_shift]; simp [hne, hm]
    have p₁ := (compileAtL_psum h₁).2 hsk
    have p₂ := bindThenL_psum (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) hm' hok.tail h₂
    rw [keys_cons_shift] at p₂
    have := cost_bind hsp hm hup
    simp only [psum_append, psum_cons, psum_nil, pw]
    omega
  termination_by cs m => (sizeOf m, 1, cs.length)
  decreasing_by
    · apply Prod.Lex.right; apply Prod.Lex.left; decide
    · apply Prod.Lex.left; exact hcs s (by simp)
    · apply Prod.Lex.right; apply Prod.Lex.right; simp

/-- The node itself: at most one heavy instruction of its own. -/
theorem nodeL_psum :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit} {code : List Instr},
      MTypedExpr.untyped m ∉ keys ctx → nodeL lits base m ctx = .ok (lits', code) →
      psum code + 1 ≤ cost (keys ctx) m
  | m, lits, base, ctx, lits', code, hm, h => by
    rw [cost_nokey hm]
    match m, h with
    | .lit (.bool _) _, h =>
      rw [nodeL_lit_bool] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; simp [kids, pw]
    | .lit (.int _) _, h =>
      rw [nodeL_lit_int] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; simp [kids, pw]
    | .lit (.string _) _, h =>
      rw [nodeL_lit_string] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; simp [kids, pw]
    | .lit (.entityUID _) _, h =>
      rw [nodeL_lit_entityUID] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; simp [kids, pw]
    | .var _ _, h =>
      rw [nodeL_var] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; simp [kids, pw]
    | .ite a b d _, h =>
      rcases nodeL_ite_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₂⟩ | ⟨-, -, _, _, h₁, _, _, h₂, _, h₃, rfl⟩
      · have := (compileAtL_psum h₂).1; simp [kids]; omega
      · have := (compileAtL_psum h₂).1; simp [kids]; omega
      · have := condAtL_psum h₁
        have := (compileAtL_psum h₂).1
        have := (compileAtL_psum h₃).1
        simp [kids, psum_fill, pw]; omega
    | .and a b _, h =>
      rcases nodeL_and_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · have := (compileAtL_psum h₂).1; simp [kids]; omega
      · have := (compileAtL_psum h₁).1; simp [kids]; omega
      · have := condAtL_psum h₁
        have := (compileAtL_psum h₂).1
        simp [kids, psum_fill, pw]; omega
    | .or a b _, h =>
      rcases nodeL_or_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · have := (compileAtL_psum h₂).1; simp [kids]; omega
      · have := (compileAtL_psum h₁).1; simp [kids]; omega
      · have := condAtL_psum h₁
        have := (compileAtL_psum h₂).1
        simp [kids, psum_fill, pw]; omega
    | .unaryApp op e _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_unaryApp_ok.1 h
      have := (compileAtL_psum h₁).1
      have := pw_le (unaryOp op)
      simp [kids]; omega
    | .binaryApp op a b _, h =>
      obtain ⟨_, _, h₁, _, h₂, rfl⟩ := nodeL_binaryApp_ok.1 h
      have := (compileAtL_psum h₁).1
      have := (compileAtL_psum h₂).1
      rw [keys_shift] at this
      have := pw_le (binaryOp op)
      simp [kids]; omega
    | .getAttr e _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_getAttr_ok.1 h
      have := (compileAtL_psum h₁).1; simp [kids, pw]; omega
    | .hasAttr e _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_hasAttr_ok.1 h
      have := (compileAtL_psum h₁).1; simp [kids, pw]; omega
    | .extHasAttr e _ _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_extHasAttr_ok.1 h
      have := (compileAtL_psum h₁).1; simp [kids, pw]; omega
    | .set xs _, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_set_ok.1 h
      have := compileListL_psum_of (fun x hx _ _ _ _ _ hc => (compileAtL_psum hc).1) h₁
      simp only [psum_append, psum_cons, psum_nil, pw, kids]; omega
    | .record axs _, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_record_ok.1 h
      have := compileListL_psum_of (fun x hx _ _ _ _ _ hc => ?_) h₁
      · simp only [psum_append, psum_cons, psum_nil, pw, kids, costRec_eq]; omega
      · obtain ⟨⟨a, x⟩, hp, rfl⟩ := List.mem_map.1 hx
        exact (compileAtL_psum hc).1
    | .call xfn args _, h =>
      cases hops : extOps xfn args.length with
      | some ops =>
        obtain ⟨_, _, h₁, rfl⟩ := (nodeL_call_ext_ok hops).1 h
        have := compileListL_psum_of (fun x hx _ _ _ _ _ hc => (compileAtL_psum hc).1) h₁
        have hops0 : psum ops = 0 := by
          cases xfn <;> simp [extOps] at hops <;> subst hops <;> simp [pw]
        simp only [psum_append, hops0, kids]; omega
      | none =>
        obtain ⟨s, ty', rfl⟩ := nodeL_call_ctor_args hops h
        cases xfn <;> simp only [extOps, reduceCtorEq] at hops <;>
          first
          | (obtain ⟨_, _, -, rfl⟩ := nodeL_decimal_ok.1 h; simp [pw]; omega)
          | (obtain ⟨_, _, -, rfl⟩ := nodeL_datetime_ok.1 h; simp [pw]; omega)
          | (obtain ⟨_, _, -, rfl⟩ := nodeL_duration_ok.1 h; simp [pw]; omega)
          | (obtain ⟨_, _, -, rfl⟩ := nodeL_ip_ok.1 h; simp [pw]; omega)
  termination_by m => (sizeOf m, 0, 0)
  decreasing_by
    all_goals simp_wf
    all_goals apply Prod.Lex.left
    all_goals
      first
      | omega
      | (have := List.sizeOf_lt_of_mem hx; omega)
      | (have := List.sizeOf_lt_of_mem hp
         simp only [Prod.mk.sizeOf_spec] at this
         omega)

end

/-- The weights of the code of an expression, compiled from its merged typing, sum to at most
    five per node of the expression, less one. -/
theorem compileExpr_psum {lits lits' : Array Lit} {base : Nat} {m : MTypedExpr}
    {code : List Instr} (h : compileExpr lits base m = .ok (lits', code)) :
    psum code + 1 ≤ 5 * mnodes m := by
  have := (compileAtL_psum (m := m) (ctx := []) h).2 (by simp [keys])
  simpa [keys, cost_nil] using this

theorem psum_withHead (lits : Array Lit) (c : IR.Code) (tbl : List (Nat × Nat)) (d : Nat)
    (body : List Instr) : psum (IR.withHead lits c tbl d body) = psum body + 2 * IR.headLen c := by
  cases c <;> simp [IR.withHead, IR.headLen, pw, Nat.add_comm]

theorem hl_uidIn (v : Var) (us : List EntityUID) (t e : IR.Code) :
    IR.headLen (.uidIn v us t e) = 1 := rfl
theorem hl_typeIs (v : Var) (ety : EntityType) (t e : IR.Code) :
    IR.headLen (.typeIs v ety t e) = 0 := rfl
theorem hl_seq (x y : IR.Code) : IR.headLen (.seq x y) = 0 := rfl
theorem hl_cond (x y : IR.Code) : IR.headLen (.cond x y) = 0 := rfl
theorem hl_handle (x y : IR.Code) : IR.headLen (.handle x y) = 0 := rfl
theorem hl_guard (m : MTypedExpr) (t : IR.Code) : IR.headLen (.guard m t) = 0 := rfl
theorem hl_expr (m : MTypedExpr) : IR.headLen (.expr m) = 0 := rfl
theorem hl_actionEq (u : EntityUID) : IR.headLen (.actionEq u) = 0 := rfl

/-- The weights of the body of `c`, with 2 for its head, sum to at most `bound c`. -/
theorem asmX_psum :
    ∀ (c : IR.Code) {lits : Array Lit} {b : Nat} {lits' : Array Lit} {tbl : List (Nat × Nat)}
      {d : Nat} {body : List Instr},
      IR.asmX lits b c = .ok (lits', tbl, d, body) → psum body + 2 * IR.headLen c ≤ IR.bound c
  | .expr m, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    have := compileExpr_psum h₁
    simp only [IR.bound, hl_expr]; omega
  | .actionEq uid, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    simp [IR.bound, hl_actionEq, pw]
  | .lit _, _, _, _, _, _, _, h | .pick _, _, _, _, _, _, _, h | .setRes _, _, _, _, _, _, _, h
  | .setErr _, _, _, _, _, _, _, h | .halt, _, _, _, _, _, _, h | .skip, _, _, _, _, _, _, h => by
    simp only [IR.asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h; simp [IR.bound, IR.headLen, pw]
  | .seq x y, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    have := asmX_psum x h₁; have := asmX_psum y h₂
    simp only [psum_append, psum_withHead, IR.bound, hl_seq]
    omega
  | .guard m t, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l₁, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, tt, td, tb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    have := compileExpr_psum h₁
    have := asmX_psum t h₂
    simp only [psum_append, psum_cons, psum_nil, psum_withHead, IR.bound, hl_guard, pw]
    omega
  | .cond x y, lits, b, lits', tbl, d, body, h | .handle x y, lits, b, lits', tbl, d, body, h
  | .typeIs _ _ x y, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    have := asmX_psum x h₁; have := asmX_psum y h₂
    simp only [psum_append, psum_cons, psum_nil, psum_withHead, IR.bound, hl_typeIs, hl_cond,
      hl_handle, pw]
    omega
  | .uidIn v us t e, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    by_cases hj : (IR.headVar e == some v) = true
    · simp only [hj, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, -, rfl⟩ := h
      have := asmX_psum t h₁; have := asmX_psum e h₂
      simp only [psum_append, psum_cons, psum_nil, psum_withHead, IR.bound, hl_uidIn, pw]
      omega
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, -, rfl⟩ := h
      have := asmX_psum t h₁; have := asmX_psum e h₂
      simp only [psum_append, psum_cons, psum_nil, psum_withHead, IR.bound, hl_uidIn, pw]
      omega

/-- **The weighted instructions of the assembled code.** For every code `c`, literal tables
    `lits`, `lits'`, base index `base` and code `code` that `IR.asm lits base c` returns, the
    weights `pw` of the instructions of `code` sum to at most `IR.bound c`. -/
public theorem asm_psum_le (c : IR.Code) {lits : Array Lit} {base : Nat} {lits' : Array Lit}
    {code : List Instr} (h : IR.asm lits base c = .ok (lits', code)) : psum code ≤ IR.bound c := by
  simp only [IR.asm] at h
  obtain ⟨⟨l, tbl, d, body⟩, h₁, h⟩ := except_bind_ok_iff.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  rw [psum_withHead]
  exact asmX_psum c h₁

end CedarcProofs.SzQ
