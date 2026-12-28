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
import CedarcSpec.Thm.Program.Forward

/-!
# Instructions of the Lean expression compiler accepted by the Lean writer

The instructions of the Lean expression compiler are accepted by the Lean writer: the code of
`compileExpr` has no `jmpAct` and raises only `typeError`, an AST error (`compileExpr_instrOk`). The
induction is that of `compileExpr_seg` (`spec/CedarcSpec/Thm/Program/Forward.lean`).
-/

namespace CedarcProofs
open Cedar.Spec Cedarx Cedarc.Compiler Cedarc.Merged Cedarc.IR

/-- Checks that an instruction is accepted by the Lean writer once packed: a `raise` raises an
    AST error, and a `jmpAct` does not dispatch on the context. -/
def instrOk : Instr → Bool
  | .raise e => isAstError e
  | .jmpAct .context _ _ => false
  | _ => true

/-- Checks that a slot of jumping code is a hole or an instruction that `instrOk` accepts. -/
def slotOk : Cedarc.Compiler.Slot → Bool
  | .ins i => instrOk i
  | _ => true

theorem all_map_ins (xs : List Instr) : (xs.map Cedarc.Compiler.Slot.ins).all slotOk = xs.all instrOk := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.all_cons, slotOk, ih]

theorem fill_instrOk (l : Nat) :
    ∀ xs : List Cedarc.Compiler.Slot, xs.all slotOk = true → (Cedarc.Compiler.fill l xs).all instrOk = true
  | [], _ => rfl
  | .ins i :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true, slotOk] at h
    simp only [Cedarc.Compiler.fill, List.all_cons, h.1, fill_instrOk l xs h.2, Bool.and_self]
  | .jf :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Cedarc.Compiler.fill, List.all_cons, fill_instrOk l xs h.2, Bool.and_true]; rfl
  | .jt :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Cedarc.Compiler.fill, List.all_cons, fill_instrOk l xs h.2, Bool.and_true]; rfl

theorem condLeaf_slotOk {mi : List Instr} (h : mi.all instrOk = true) (on : Bool) :
    (condLeaf mi on).all slotOk = true := by
  cases on <;> simp only [condLeaf, List.all_append, all_map_ins, h, List.all_cons, List.all_nil,
    Bool.true_and] <;> rfl

theorem extOps_instrOk {f : ExtFun} {n : Nat} {ops : List Instr} (h : extOps f n = some ops) :
    ops.all instrOk = true := by
  cases f <;> simp [extOps] at h <;> subst h <;> rfl

theorem compileListL_instrOk :
    ∀ {xs : List MTypedExpr} {base : Nat} {lits : Array Lit} {ctx : SCtx} {bodies : List (List Instr)}
      {base' : Nat} {lits' : Array Lit},
      (∀ x ∈ xs, ∀ (lits : Array Lit) base (ctx : SCtx) lits' (code : List Instr),
        compileAtL lits base x ctx = .ok (lits', code) → code.all instrOk = true) →
      compileListL xs base lits ctx = .ok (bodies, base', lits') → bodies.flatten.all instrOk = true
  | [], base, lits, ctx, bodies, base', lits', _, h => by
    rw [compileListL_nil] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    rfl
  | x :: xs, base, lits, ctx, bodies, base', lits', hx, h => by
    obtain ⟨l₁, b, h₁, bs, h₂, rfl⟩ := compileListL_cons_ok.1 h
    have p₁ := hx x (by simp) _ _ _ _ _ h₁
    have p₂ := compileListL_instrOk (fun y hy => hx y (by simp [hy])) h₂
    simp only [List.flatten_cons, List.all_append, p₁, p₂, Bool.and_self]

mutual

theorem compileAtL_instrOk :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit} {code : List Instr},
      compileAtL lits base m ctx = .ok (lits', code) → code.all instrOk = true
  | m, lits, base, ctx, lits', code, h => by
    by_cases hd : m.deadEverywhere = true
    · rw [compileAtL_dead hd] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rfl
    replace hd : m.deadEverywhere = false := by simpa using hd
    cases hf : Cedarc.Compiler.foldB m with
    | some b =>
      rw [compileAtL_fold hd hf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rfl
    | none =>
    cases hl : lookupS ctx (MTypedExpr.untyped m) with
    | some k =>
      rw [compileAtL_hit hd hf hl] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rfl
    | none =>
      rw [compileAtL_miss hd hf hl] at h
      exact bindThenL_instrOk (fun s hs => leftPath_lt (candsL_sub hs)) h
  termination_by m => (sizeOf m, 2, 0)

theorem condAtL_slotOk :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {on : Bool} {lits' : Array Lit}
      {code : List Cedarc.Compiler.Slot},
      condAtL lits base m ctx on = .ok (lits', code) → code.all slotOk = true
  | m, lits, base, ctx, on, lits', code, h => by
    match m, h with
    | .and a b _, h =>
      rcases condAtL_and_ok.1 h with ⟨_, _, ai, h₁, bi, h₂, rfl⟩ | ⟨-, _, h₁, rfl⟩
      · have p₁ := condAtL_slotOk h₁
        have p₂ := condAtL_slotOk h₂
        cases on
        · simp only [Bool.false_eq_true, ↓reduceIte, List.all_append, p₁, p₂, Bool.and_self]
        · simp only [↓reduceIte, List.all_append, all_map_ins, fill_instrOk _ _ p₁, p₂,
            Bool.and_self]
      · exact condLeaf_slotOk (compileAtL_instrOk h₁) _
    | .or a b _, h =>
      rcases condAtL_or_ok.1 h with ⟨_, _, ai, h₁, bi, h₂, rfl⟩ | ⟨-, _, h₁, rfl⟩
      · have p₁ := condAtL_slotOk h₁
        have p₂ := condAtL_slotOk h₂
        cases on
        · simp only [Bool.false_eq_true, ↓reduceIte, List.all_append, all_map_ins,
            fill_instrOk _ _ p₁, p₂, Bool.and_self]
        · simp only [↓reduceIte, List.all_append, p₁, p₂, Bool.and_self]
      · exact condLeaf_slotOk (compileAtL_instrOk h₁) _
    | .lit _ _, h | .var _ _, h | .ite _ _ _ _, h | .unaryApp _ _ _, h | .binaryApp _ _ _ _, h
    | .getAttr _ _ _, h | .hasAttr _ _ _, h | .extHasAttr _ _ _ _, h | .set _ _, h
    | .record _ _, h | .call _ _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := (condAtL_leaf_ok (fun _ _ _ => ⟨by simp, by simp⟩)).1 h
      exact condLeaf_slotOk (compileAtL_instrOk h₁) _
  termination_by m => (sizeOf m, 4, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; simp; omega)

theorem bindThenL_instrOk :
    ∀ {cs : List MTypedExpr} {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx}
      {lits' : Array Lit} {code : List Instr}, (∀ s ∈ cs, sizeOf s < sizeOf m) →
      bindThenL cs lits base m ctx = .ok (lits', code) → code.all instrOk = true
  | [], m, lits, base, ctx, lits', code, _, h => by
    rw [bindThenL_nil] at h
    exact nodeL_instrOk h
  | s :: ss, m, lits, base, ctx, lits', code, hcs, h => by
    obtain ⟨_, si, h₁, ri, h₂, rfl⟩ := bindThenL_cons_ok.1 h
    have p₁ := compileAtL_instrOk h₁
    have p₂ := bindThenL_instrOk (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) h₂
    simp only [List.all_append, p₁, p₂, Bool.and_self, Bool.true_and]; rfl
  termination_by cs m => (sizeOf m, 1, cs.length)
  decreasing_by
    · apply Prod.Lex.right; apply Prod.Lex.left; decide
    · apply Prod.Lex.left; exact hcs s (by simp)
    · apply Prod.Lex.right; apply Prod.Lex.right; simp

theorem nodeL_instrOk :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit} {code : List Instr},
      nodeL lits base m ctx = .ok (lits', code) → code.all instrOk = true
  | m, lits, base, ctx, lits', code, h => by
    match m, h with
    | .lit (.bool _) _, h =>
      rw [nodeL_lit_bool] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; rfl
    | .lit (.int _) _, h =>
      rw [nodeL_lit_int] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; rfl
    | .lit (.string _) _, h =>
      rw [nodeL_lit_string] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; rfl
    | .lit (.entityUID _) _, h =>
      rw [nodeL_lit_entityUID] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; rfl
    | .var _ _, h =>
      rw [nodeL_var] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; rfl
    | .ite a b d _, h =>
      rcases nodeL_ite_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₂⟩ | ⟨-, -, _, ci, h₁, _, ti, h₂, ei, h₃, rfl⟩
      · exact compileAtL_instrOk h₂
      · exact compileAtL_instrOk h₂
      · simp only [List.all_append, fill_instrOk _ _ (condAtL_slotOk h₁), compileAtL_instrOk h₂,
          compileAtL_instrOk h₃, Bool.and_true, Bool.true_and]; rfl
    | .and a b _, h =>
      rcases nodeL_and_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, ai, h₁, bi, h₂, rfl⟩
      · exact compileAtL_instrOk h₂
      · exact compileAtL_instrOk h₁
      · simp only [List.all_append, fill_instrOk _ _ (condAtL_slotOk h₁), compileAtL_instrOk h₂,
          Bool.and_true, Bool.true_and]; rfl
    | .or a b _, h =>
      rcases nodeL_or_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, ai, h₁, bi, h₂, rfl⟩
      · exact compileAtL_instrOk h₂
      · exact compileAtL_instrOk h₁
      · simp only [List.all_append, fill_instrOk _ _ (condAtL_slotOk h₁), compileAtL_instrOk h₂,
          Bool.and_true, Bool.true_and]; rfl
    | .unaryApp op e _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_unaryApp_ok.1 h
      simp only [List.all_append, compileAtL_instrOk h₁, Bool.true_and]
      cases op <;> rfl
    | .binaryApp op a b _, h =>
      obtain ⟨_, ai, h₁, bi, h₂, rfl⟩ := nodeL_binaryApp_ok.1 h
      simp only [List.all_append, compileAtL_instrOk h₁, compileAtL_instrOk h₂, Bool.true_and]
      cases op <;> rfl
    | .getAttr e _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_getAttr_ok.1 h
      simp only [List.all_append, compileAtL_instrOk h₁, Bool.true_and]; rfl
    | .hasAttr e _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_hasAttr_ok.1 h
      simp only [List.all_append, compileAtL_instrOk h₁, Bool.true_and]; rfl
    | .extHasAttr e _ _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_extHasAttr_ok.1 h
      simp only [List.all_append, compileAtL_instrOk h₁, Bool.true_and]; rfl
    | .set xs _, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_set_ok.1 h
      have := compileListL_instrOk (fun x hx _ _ _ _ _ hc => compileAtL_instrOk hc) h₁
      simp only [List.all_append, this, Bool.true_and]; rfl
    | .record axs _, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_record_ok.1 h
      have := compileListL_instrOk (fun x hx _ _ _ _ _ hc => ?_) h₁
      · simp only [List.all_append, this, Bool.true_and]; rfl
      · obtain ⟨⟨a, x⟩, hp, rfl⟩ := List.mem_map.1 hx
        exact compileAtL_instrOk hc
    | .call xfn args _, h =>
      cases hops : extOps xfn args.length with
      | some ops =>
        obtain ⟨_, _, h₁, rfl⟩ := (nodeL_call_ext_ok hops).1 h
        have := compileListL_instrOk (fun x hx _ _ _ _ _ hc => compileAtL_instrOk hc) h₁
        simp only [List.all_append, this, extOps_instrOk hops, Bool.and_self]
      | none =>
        obtain ⟨s, ty', rfl⟩ := nodeL_call_ctor_args hops h
        cases xfn <;> simp only [extOps, reduceCtorEq] at hops <;>
          first
          | (obtain ⟨_, _, -, rfl⟩ := nodeL_decimal_ok.1 h; rfl)
          | (obtain ⟨_, _, -, rfl⟩ := nodeL_datetime_ok.1 h; rfl)
          | (obtain ⟨_, _, -, rfl⟩ := nodeL_duration_ok.1 h; rfl)
          | (obtain ⟨_, _, -, rfl⟩ := nodeL_ip_ok.1 h; rfl)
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

/-- **Instructions of the expression compiler.** For every literal table `lits`, base `base`
    and typed expression `m`, if `compileExpr lits base m` returns the code `code`, then every
    instruction of `code` is accepted by `instrOk`: the code has no `jmpAct` on the context and
    raises only AST errors. -/
theorem compileExpr_instrOk {lits lits' : Array Lit} {base : Nat} {m : MTypedExpr} {code : List Instr}
    (h : Cedarc.compileExpr lits base m = .ok (lits', code)) : code.all instrOk = true :=
  compileAtL_instrOk (ctx := []) h

end CedarcProofs
