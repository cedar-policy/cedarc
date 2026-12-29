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
import CedarcProofs.Size.Wire.Instr
import CedarcProofs.Complete.Encoder.CompLean

/-!
# Slots and stack depths of the assembled code

We bound `asmOpMax c`, the largest slot or stack depth that the instructions of `IR.asm #[] 0 c`
carry, by the largest slot or depth `codeOpMax c` of the `pick`, `setRes` and `setErr` nodes of
`c` and the instruction bound `IR.bound c` (`asmOpMax_le`). The `dup k` instructions come from
the expression compiler: the depth `k` of a shared value is at most the index at which the
instruction is emitted (`compileAtL_dup`), since every shared value is one cell pushed by an
earlier instruction.
-/
open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarx Cedarx.Packed
open Cedarc Cedarc.IR
open Cedarc.Compiler (except_bind_ok_iff except_map_ok_iff SCtx shift lookupS compileAtL condAtL
  bindThenL nodeL compileListL candsL splitsL condLeaf Slot)

namespace CedarcProofs
namespace SzW

/-- Returns the largest slot or stack depth of the `pick`, `setRes` and `setErr` nodes of the
    code `c`, and 0 when it has none. -/
def codeOpMax : Code → Nat
  | .pick d => d
  | .setRes k | .setErr k => k
  | .uidIn _ _ t e | .typeIs _ _ t e | .cond t e | .seq t e | .handle t e =>
    max (codeOpMax t) (codeOpMax e)
  | .guard _ t => codeOpMax t
  | _ => 0

/-- Returns `opNum i` for a slot `.ins i` of jumping code, and 0 for a hole. -/
def slotOp : Slot → Nat
  | .ins i => opNum i
  | _ => 0

/-- Every shared value of `ctx` is at a depth at most `base`. -/
def CtxLe (base : Nat) (ctx : SCtx) : Prop := ∀ p ∈ ctx, p.2 ≤ base

theorem ctxLe_mono {b b' : Nat} {ctx : SCtx} (h : CtxLe b ctx) (hb : b ≤ b') : CtxLe b' ctx :=
  fun p hp => Nat.le_trans (h p hp) hb

theorem ctxLe_shift {b b' : Nat} {ctx : SCtx} (h : CtxLe b ctx) (hb : b + 1 ≤ b') :
    CtxLe b' (shift ctx) := by
  intro p hp
  simp only [shift, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have := h q hq
  simp only; omega

theorem compileAtL_pos {lits : Array Lit} {base : Nat} {m : Merged.MTypedExpr} {ctx : SCtx}
    {lits' : Array Lit} {code : List Instr} (h : compileAtL lits base m ctx = .ok (lits', code)) :
    0 < code.length := by
  unfold compileAtL at h
  obtain ⟨q, hq, he⟩ := except_map_ok_iff.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  exact compileAt_pos hq

theorem fill_op {l : Nat} : ∀ {xs : List Slot} {i : Instr}, i ∈ Compiler.fill l xs →
    opNum i = 0 ∨ Slot.ins i ∈ xs
  | [], _, h => by cases h
  | .ins j :: xs, i, h => by
    simp only [Compiler.fill, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr (by simp)
    · rcases fill_op h with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
  | .jf :: xs, i, h => by
    simp only [Compiler.fill, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl rfl
    · rcases fill_op h with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
  | .jt :: xs, i, h => by
    simp only [Compiler.fill, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl rfl
    · rcases fill_op h with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])

theorem fill_le {l B : Nat} {xs : List Slot} (h : ∀ s ∈ xs, slotOp s ≤ B) :
    ∀ i ∈ Compiler.fill l xs, opNum i ≤ B := by
  intro i hi
  rcases fill_op hi with e | e
  · omega
  · exact h _ e

theorem ins_le {B : Nat} {xs : List Instr} (h : ∀ i ∈ xs, opNum i ≤ B) :
    ∀ s ∈ xs.map Slot.ins, slotOp s ≤ B := by
  intro s hs
  simp only [List.mem_map] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  exact h i hi

theorem unaryOp_op (op : UnaryOp) : opNum (Compiler.unaryOp op) = 0 := by
  cases op <;> rfl

theorem binaryOp_op (op : BinaryOp) : opNum (Compiler.binaryOp op) = 0 := by
  cases op <;> rfl

theorem extOps_op {f : ExtFun} {n : Nat} {ops : List Instr} (h : Compiler.extOps f n = some ops) :
    ∀ i ∈ ops, opNum i = 0 := by
  cases f <;> simp [Compiler.extOps] at h <;> subst h <;> simp [opNum]

theorem compileListL_dup :
    ∀ {xs : List Merged.MTypedExpr} {base : Nat} {lits : Array Lit} {ctx : SCtx}
      {bodies : List (List Instr)} {base' : Nat} {lits' : Array Lit},
      (∀ x ∈ xs, ∀ (lits : Array Lit) base (ctx : SCtx) lits' (code : List Instr),
        compileAtL lits base x ctx = .ok (lits', code) → CtxLe base ctx →
          ∀ i ∈ code, opNum i ≤ base + code.length) →
      compileListL xs base lits ctx = .ok (bodies, base', lits') → CtxLe base ctx →
      ∀ i ∈ bodies.flatten, opNum i ≤ base + bodies.flatten.length
  | [], base, lits, ctx, bodies, base', lits', _, h, _ => by
    rw [Compiler.compileListL_nil] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    simp
  | x :: xs, base, lits, ctx, bodies, base', lits', hx, h, hc => by
    obtain ⟨l₁, b, h₁, bs, h₂, rfl⟩ := Compiler.compileListL_cons_ok.1 h
    have hp := compileAtL_pos h₁
    have p₁ := hx x (by simp) _ _ _ _ _ h₁ hc
    have p₂ := compileListL_dup (fun y hy => hx y (by simp [hy])) h₂ (ctxLe_shift hc (by omega))
    intro i hi
    simp only [List.flatten_cons, List.mem_append, List.length_append] at hi ⊢
    rcases hi with hi | hi
    · have := p₁ i hi; omega
    · have := p₂ i hi; omega

mutual

/-- For every expression `m`, base `base`, shared values `ctx` at depths at most `base`, and
    code that `compileAtL` returns, every instruction of the code has `opNum` at most `base` plus
    the length of the code. -/
theorem compileAtL_dup :
    ∀ {m : Merged.MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit}
      {code : List Instr},
      compileAtL lits base m ctx = .ok (lits', code) → CtxLe base ctx →
        ∀ i ∈ code, opNum i ≤ base + code.length
  | m, lits, base, ctx, lits', code, h, hc => by
    by_cases hd : m.deadEverywhere = true
    · rw [Compiler.compileAtL_dead hd] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp [opNum]
    replace hd : m.deadEverywhere = false := by simpa using hd
    cases hf : Compiler.foldB m with
    | some b =>
      rw [Compiler.compileAtL_fold hd hf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp [opNum]
    | none =>
    cases hl : lookupS ctx (Merged.MTypedExpr.untyped m) with
    | some k =>
      rw [Compiler.compileAtL_hit hd hf hl] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have hk : k ≤ base := by
        unfold lookupS at hl
        simp only [Option.map_eq_some_iff] at hl
        obtain ⟨p, hp, rfl⟩ := hl
        exact hc p (List.mem_of_find?_eq_some hp)
      simp only [List.mem_singleton, List.length_singleton]
      rintro i rfl
      simp only [opNum]; omega
    | none =>
      rw [Compiler.compileAtL_miss hd hf hl] at h
      exact bindThenL_dup (fun s hs => Compiler.leftPath_lt (Compiler.candsL_sub hs)) h hc
  termination_by m => (sizeOf m, 2, 0)

/-- For every expression `m`, base `base`, shared values `ctx` at depths at most `base`, and
    jumping code that `condAtL` returns, every slot of the code has `slotOp` at most `base` plus
    the length of the code. -/
theorem condAtL_dup :
    ∀ {m : Merged.MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {on : Bool}
      {lits' : Array Lit} {code : List Slot},
      condAtL lits base m ctx on = .ok (lits', code) → CtxLe base ctx →
        ∀ s ∈ code, slotOp s ≤ base + code.length
  | m, lits, base, ctx, on, lits', code, h, hc => by
    match m, h with
    | .and a b _, h =>
      rcases Compiler.condAtL_and_ok.1 h with ⟨-, _, ai, h₁, bi, h₂, rfl⟩ | ⟨-, mi, h₁, rfl⟩
      · have p₁ := condAtL_dup h₁ hc
        have p₂ := condAtL_dup h₂ (ctxLe_mono hc (Nat.le_add_right _ _))
        cases on
        · intro s hs
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.length_append] at hs ⊢
          rcases hs with hs | hs
          · have := p₁ s hs; omega
          · have := p₂ s hs; omega
        · intro s hs
          simp only [↓reduceIte, List.mem_append, List.length_append, List.length_map,
            Compiler.fill_length] at hs ⊢
          rcases hs with hs | hs
          · refine Nat.le_trans (ins_le (fill_le (B := base + ai.length) p₁) s hs) ?_; omega
          · have := p₂ s hs; omega
      · have p := compileAtL_dup h₁ hc
        intro s hs
        simp only [condLeaf, List.mem_append, List.length_append, List.length_map] at hs ⊢
        rcases hs with hs | hs
        · have := ins_le p s hs; omega
        · cases on <;> simp at hs <;> subst hs <;> simp [slotOp]
    | .or a b _, h =>
      rcases Compiler.condAtL_or_ok.1 h with ⟨-, _, ai, h₁, bi, h₂, rfl⟩ | ⟨-, mi, h₁, rfl⟩
      · have p₁ := condAtL_dup h₁ hc
        have p₂ := condAtL_dup h₂ (ctxLe_mono hc (Nat.le_add_right _ _))
        cases on
        · intro s hs
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.length_append,
            List.length_map, Compiler.fill_length] at hs ⊢
          rcases hs with hs | hs
          · refine Nat.le_trans (ins_le (fill_le (B := base + ai.length) p₁) s hs) ?_; omega
          · have := p₂ s hs; omega
        · intro s hs
          simp only [↓reduceIte, List.mem_append, List.length_append] at hs ⊢
          rcases hs with hs | hs
          · have := p₁ s hs; omega
          · have := p₂ s hs; omega
      · have p := compileAtL_dup h₁ hc
        intro s hs
        simp only [condLeaf, List.mem_append, List.length_append, List.length_map] at hs ⊢
        rcases hs with hs | hs
        · have := ins_le p s hs; omega
        · cases on <;> simp at hs <;> subst hs <;> simp [slotOp]
    | .lit _ _, h | .var _ _, h | .ite _ _ _ _, h | .unaryApp _ _ _, h | .binaryApp _ _ _ _, h
    | .getAttr _ _ _, h | .hasAttr _ _ _, h | .extHasAttr _ _ _ _, h | .set _ _, h
    | .record _ _, h | .call _ _ _, h =>
      obtain ⟨mi, h₁, rfl⟩ := (Compiler.condAtL_leaf_ok (fun _ _ _ => ⟨by simp, by simp⟩)).1 h
      have p := compileAtL_dup h₁ hc
      intro s hs
      simp only [condLeaf, List.mem_append, List.length_append, List.length_map] at hs ⊢
      rcases hs with hs | hs
      · have := ins_le p s hs; omega
      · cases on <;> simp at hs <;> subst hs <;> simp [slotOp]
  termination_by m => (sizeOf m, 4, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; simp; omega)

/-- For every expression `m`, every list `cs` of expressions with `sizeOf s < sizeOf m` for each
    `s` in `cs`, base `base`, shared values `ctx` at depths at most `base`, and code that
    `bindThenL cs lits base m ctx` returns, every instruction of the code has `opNum` at most
    `base` plus the length of the code. -/
theorem bindThenL_dup :
    ∀ {cs : List Merged.MTypedExpr} {m : Merged.MTypedExpr} {lits : Array Lit} {base : Nat}
      {ctx : SCtx} {lits' : Array Lit} {code : List Instr}, (∀ s ∈ cs, sizeOf s < sizeOf m) →
      bindThenL cs lits base m ctx = .ok (lits', code) → CtxLe base ctx →
        ∀ i ∈ code, opNum i ≤ base + code.length
  | [], m, lits, base, ctx, lits', code, _, h, hc => by
    rw [Compiler.bindThenL_nil] at h
    exact nodeL_dup h hc
  | s :: ss, m, lits, base, ctx, lits', code, hcs, h, hc => by
    obtain ⟨_, si, h₁, ri, h₂, rfl⟩ := Compiler.bindThenL_cons_ok.1 h
    have hp := compileAtL_pos h₁
    have p₁ := compileAtL_dup h₁ hc
    have hc' : CtxLe (base + si.length) ((Merged.MTypedExpr.untyped s, 0) :: shift ctx) := by
      intro p hp'
      rcases List.mem_cons.1 hp' with rfl | hp'
      · simp
      · exact ctxLe_shift hc (by omega) p hp'
    have p₂ := bindThenL_dup (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) h₂ hc'
    intro i hi
    simp only [List.mem_append, List.length_append, List.mem_singleton, List.length_singleton] at hi ⊢
    rcases hi with (hi | hi) | rfl
    · have := p₁ i hi; omega
    · have := p₂ i hi; omega
    · simp [opNum]
  termination_by cs m => (sizeOf m, 1, cs.length)
  decreasing_by
    · apply Prod.Lex.right; apply Prod.Lex.left; decide
    · apply Prod.Lex.left; exact hcs s (by simp)
    · apply Prod.Lex.right; apply Prod.Lex.right; simp

/-- For every expression `m`, base `base`, shared values `ctx` at depths at most `base`, and
    code that `nodeL` returns, every instruction of the code has `opNum` at most `base` plus the
    length of the code. -/
theorem nodeL_dup :
    ∀ {m : Merged.MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit}
      {code : List Instr},
      nodeL lits base m ctx = .ok (lits', code) → CtxLe base ctx →
        ∀ i ∈ code, opNum i ≤ base + code.length
  | m, lits, base, ctx, lits', code, h, hc => by
    match m, h with
    | .lit (.bool _) _, h =>
      rw [Compiler.nodeL_lit_bool] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; simp [opNum]
    | .lit (.int _) _, h =>
      rw [Compiler.nodeL_lit_int] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; simp [opNum]
    | .lit (.string _) _, h =>
      rw [Compiler.nodeL_lit_string] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; simp [opNum]
    | .lit (.entityUID _) _, h =>
      rw [Compiler.nodeL_lit_entityUID] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; simp [opNum]
    | .var _ _, h =>
      rw [Compiler.nodeL_var] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; simp [opNum]
    | .ite a b d _, h =>
      rcases Compiler.nodeL_ite_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₂⟩ |
          ⟨-, -, _, ci, h₁, _, ti, h₂, ei, h₃, rfl⟩
      · exact compileAtL_dup h₂ hc
      · exact compileAtL_dup h₂ hc
      · have p₁ := condAtL_dup h₁ hc
        have p₂ := compileAtL_dup h₂ (ctxLe_mono hc (Nat.le_add_right _ _))
        have p₃ := compileAtL_dup h₃ (ctxLe_mono hc (by omega))
        intro i hi
        simp only [List.mem_append, List.length_append, List.mem_singleton, List.length_singleton,
          Compiler.fill_length] at hi ⊢
        rcases hi with ((hi | hi) | rfl) | hi
        · have := fill_le p₁ i hi; omega
        · have := p₂ i hi; omega
        · simp [opNum]
        · have := p₃ i hi; omega
    | .and a b _, h =>
      rcases Compiler.nodeL_and_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, ai, h₁, bi, h₂, rfl⟩
      · exact compileAtL_dup h₂ hc
      · exact compileAtL_dup h₁ hc
      · have p₁ := condAtL_dup h₁ hc
        have p₂ := compileAtL_dup h₂ (ctxLe_mono hc (Nat.le_add_right _ _))
        intro i hi
        simp only [List.mem_append, List.length_append, List.mem_singleton, List.length_singleton,
          Compiler.fill_length] at hi ⊢
        rcases hi with ((hi | hi) | rfl) | rfl
        · have := fill_le p₁ i hi; omega
        · have := p₂ i hi; omega
        · simp [opNum]
        · simp [opNum]
    | .or a b _, h =>
      rcases Compiler.nodeL_or_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, ai, h₁, bi, h₂, rfl⟩
      · exact compileAtL_dup h₂ hc
      · exact compileAtL_dup h₁ hc
      · have p₁ := condAtL_dup h₁ hc
        have p₂ := compileAtL_dup h₂ (ctxLe_mono hc (Nat.le_add_right _ _))
        intro i hi
        simp only [List.mem_append, List.length_append, List.mem_singleton, List.length_singleton,
          Compiler.fill_length] at hi ⊢
        rcases hi with ((hi | hi) | rfl) | rfl
        · have := fill_le p₁ i hi; omega
        · have := p₂ i hi; omega
        · simp [opNum]
        · simp [opNum]
    | .unaryApp op e _, h =>
      obtain ⟨ei, h₁, rfl⟩ := Compiler.nodeL_unaryApp_ok.1 h
      have p := compileAtL_dup h₁ hc
      intro i hi
      simp only [List.mem_append, List.length_append, List.mem_singleton] at hi ⊢
      rcases hi with hi | rfl
      · have := p i hi; omega
      · rw [unaryOp_op]; omega
    | .binaryApp op a b _, h =>
      obtain ⟨_, ai, h₁, bi, h₂, rfl⟩ := Compiler.nodeL_binaryApp_ok.1 h
      have hp := compileAtL_pos h₁
      have p₁ := compileAtL_dup h₁ hc
      have p₂ := compileAtL_dup h₂ (ctxLe_shift hc (by omega))
      intro i hi
      simp only [List.mem_append, List.length_append, List.mem_singleton] at hi ⊢
      rcases hi with (hi | hi) | rfl
      · have := p₁ i hi; omega
      · have := p₂ i hi; omega
      · rw [binaryOp_op]; omega
    | .getAttr e _ _, h =>
      obtain ⟨ei, h₁, rfl⟩ := Compiler.nodeL_getAttr_ok.1 h
      have p := compileAtL_dup h₁ hc
      intro i hi
      simp only [List.mem_append, List.length_append, List.mem_singleton] at hi ⊢
      rcases hi with hi | rfl
      · have := p i hi; omega
      · simp [opNum]
    | .hasAttr e _ _, h =>
      obtain ⟨ei, h₁, rfl⟩ := Compiler.nodeL_hasAttr_ok.1 h
      have p := compileAtL_dup h₁ hc
      intro i hi
      simp only [List.mem_append, List.length_append, List.mem_singleton] at hi ⊢
      rcases hi with hi | rfl
      · have := p i hi; omega
      · simp [opNum]
    | .extHasAttr e _ _ _, h =>
      obtain ⟨ei, h₁, rfl⟩ := Compiler.nodeL_extHasAttr_ok.1 h
      have p := compileAtL_dup h₁ hc
      intro i hi
      simp only [List.mem_append, List.length_append, List.mem_singleton] at hi ⊢
      rcases hi with hi | rfl
      · have := p i hi; omega
      · simp [opNum]
    | .set xs _, h =>
      obtain ⟨bodies, _, h₁, rfl⟩ := Compiler.nodeL_set_ok.1 h
      have p := compileListL_dup (fun x hx _ _ _ _ _ hc' hcx => compileAtL_dup hc' hcx) h₁ hc
      intro i hi
      simp only [List.mem_append, List.length_append, List.mem_singleton] at hi ⊢
      rcases hi with hi | rfl
      · have := p i hi; omega
      · simp [opNum]
    | .record axs _, h =>
      obtain ⟨bodies, _, h₁, rfl⟩ := Compiler.nodeL_record_ok.1 h
      have p := compileListL_dup (fun x hx _ _ _ _ _ hc' hcx => ?_) h₁ hc
      · intro i hi
        simp only [List.mem_append, List.length_append, List.mem_singleton] at hi ⊢
        rcases hi with hi | rfl
        · have := p i hi; omega
        · simp [opNum]
      · obtain ⟨⟨a, x⟩, hp, rfl⟩ := List.mem_map.1 hx
        exact compileAtL_dup hc' hcx
    | .call xfn args _, h =>
      cases hops : Compiler.extOps xfn args.length with
      | some ops =>
        obtain ⟨bodies, _, h₁, rfl⟩ := (Compiler.nodeL_call_ext_ok hops).1 h
        have p := compileListL_dup (fun x hx _ _ _ _ _ hc' hcx => compileAtL_dup hc' hcx) h₁ hc
        intro i hi
        simp only [List.mem_append, List.length_append] at hi ⊢
        rcases hi with hi | hi
        · have := p i hi; omega
        · rw [extOps_op hops i hi]; omega
      | none =>
        obtain ⟨s, ty', rfl⟩ := Compiler.nodeL_call_ctor_args hops h
        cases xfn <;> simp only [Compiler.extOps, reduceCtorEq] at hops <;>
          first
          | (obtain ⟨_, _, -, rfl⟩ := Compiler.nodeL_decimal_ok.1 h; simp [opNum])
          | (obtain ⟨_, _, -, rfl⟩ := Compiler.nodeL_datetime_ok.1 h; simp [opNum])
          | (obtain ⟨_, _, -, rfl⟩ := Compiler.nodeL_duration_ok.1 h; simp [opNum])
          | (obtain ⟨_, _, -, rfl⟩ := Compiler.nodeL_ip_ok.1 h; simp [opNum])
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

/-- For every literal table `lits`, base `base`, merged expression `m` and code `ci` that
    `compileExpr lits base m` returns, every instruction of `ci` has `opNum` at most
    `base + ci.length`. -/
theorem compileExpr_dup {lits lits' : Array Lit} {base : Nat} {m : Merged.MTypedExpr}
    {ci : List Instr} (h : compileExpr lits base m = .ok (lits', ci)) :
    ∀ i ∈ ci, opNum i ≤ base + ci.length :=
  compileAtL_dup (ctx := []) h (fun _ hp => by cases hp)

/-! ### The assembler -/

theorem withHead_len (lits : Array Lit) (c : Code) (tbl : List (Nat × Nat)) (d : Nat)
    (body : List Instr) : (withHead lits c tbl d body).length = body.length + headLen c := by
  cases c <;> simp [withHead, headLen]

theorem withHead_op {lits : Array Lit} {c : Code} {tbl : List (Nat × Nat)} {d B : Nat}
    {body : List Instr} (h : ∀ i ∈ body, opNum i ≤ B) :
    ∀ i ∈ withHead lits c tbl d body, opNum i ≤ B := by
  intro i hi
  cases c <;> simp only [withHead] at hi <;> first
    | exact h i hi
    | (rcases List.mem_cons.1 hi with rfl | hi
       · simp [opNum]
       · exact h i hi)

/-- For every code `c`, literal table `lits`, base `b` and body that `asmX lits b c` returns,
    every instruction of the body has `opNum` at most the largest of `codeOpMax c` and `b` plus
    the length of the body. -/
theorem asmX_op :
    ∀ (c : Code) {lits : Array Lit} {b : Nat} {lits' : Array Lit} {tbl : List (Nat × Nat)}
      {d : Nat} {body : List Instr},
      asmX lits b c = .ok (lits', tbl, d, body) →
        ∀ i ∈ body, opNum i ≤ max (codeOpMax c) (b + body.length)
  | .expr m, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    intro i hi; have := compileExpr_dup h₁ i hi; omega
  | .actionEq uid, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    simp [opNum]
  | .lit _, _, _, _, _, _, _, h | .halt, _, _, _, _, _, _, h | .skip, _, _, _, _, _, _, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h; simp [opNum]
  | .pick _, _, _, _, _, _, _, h | .setRes _, _, _, _, _, _, _, h
  | .setErr _, _, _, _, _, _, _, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h; simp [opNum, codeOpMax]
  | .seq x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    dsimp only at *
    have p₁ := withHead_op (lits := l₁) (c := x) (tbl := xt) (d := xd) (asmX_op x h₁)
    have p₂ := withHead_op (lits := l₂) (c := y) (tbl := yt) (d := yd) (asmX_op y h₂)
    have e₁ := withHead_len l₁ x xt xd xb
    have e₂ := withHead_len l₂ y yt yd yb
    simp only [List.forall_mem_append, List.length_append, codeOpMax]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := p₁ i hi; omega
    · have := p₂ i hi; omega
  | .guard m t, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, tt, td, tb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    dsimp only at *
    have p₀ := compileExpr_dup h₁
    have p₂ := withHead_op (lits := l₂) (c := t) (tbl := tt) (d := td) (asmX_op t h₂)
    have e₂ := withHead_len l₂ t tt td tb
    simp only [List.forall_mem_append, List.forall_mem_cons, List.length_append, List.length_cons,
      List.length_nil, codeOpMax, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨⟨fun i hi => ?_, by simp only [opNum]; omega⟩, fun i hi => ?_⟩
    · have := p₀ i hi; omega
    · have := p₂ i hi; omega
  | .cond x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    dsimp only at *
    have p₁ := withHead_op (lits := l₁) (c := x) (tbl := xt) (d := xd) (asmX_op x h₁)
    have p₂ := withHead_op (lits := l₂) (c := y) (tbl := yt) (d := yd) (asmX_op y h₂)
    have e₁ := withHead_len l₁ x xt xd xb
    have e₂ := withHead_len l₂ y yt yd yb
    simp only [List.forall_mem_append, List.forall_mem_cons, List.length_append, List.length_cons,
      List.length_nil, codeOpMax, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨⟨⟨by simp only [opNum]; omega, fun i hi => ?_⟩, by simp only [opNum]; omega⟩,
      fun i hi => ?_⟩
    · have := p₁ i hi; omega
    · have := p₂ i hi; omega
  | .handle x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    dsimp only at *
    have p₁ := withHead_op (lits := l₁) (c := x) (tbl := xt) (d := xd) (asmX_op x h₁)
    have p₂ := withHead_op (lits := l₂) (c := y) (tbl := yt) (d := yd) (asmX_op y h₂)
    have e₁ := withHead_len l₁ x xt xd xb
    have e₂ := withHead_len l₂ y yt yd yb
    simp only [List.forall_mem_append, List.forall_mem_cons, List.length_append, List.length_cons,
      List.length_nil, codeOpMax, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨⟨⟨by simp only [opNum]; omega, fun i hi => ?_⟩, by simp only [opNum]; omega,
      by simp only [opNum]; omega⟩, fun i hi => ?_⟩
    · have := p₁ i hi; omega
    · have := p₂ i hi; omega
  | .typeIs v ety x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    dsimp only at *
    have p₁ := withHead_op (lits := l₁) (c := x) (tbl := xt) (d := xd) (asmX_op x h₁)
    have p₂ := withHead_op (lits := l₂) (c := y) (tbl := yt) (d := yd) (asmX_op y h₂)
    have e₁ := withHead_len l₁ x xt xd xb
    have e₂ := withHead_len l₂ y yt yd yb
    simp only [List.forall_mem_append, List.forall_mem_cons, List.length_append, List.length_cons,
      List.length_nil, codeOpMax, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨⟨⟨⟨by simp only [opNum]; omega, by simp only [opNum]; omega,
      by simp only [opNum]; omega⟩, fun i hi => ?_⟩, by simp only [opNum]; omega⟩, fun i hi => ?_⟩
    · have := p₁ i hi; omega
    · have := p₂ i hi; omega
  | .uidIn v us t e, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    have p₁ := withHead_op (lits := l₁) (c := t) (tbl := tt) (d := td) (asmX_op t h₁)
    have e₁ := withHead_len l₁ t tt td tb
    by_cases hj : (headVar e == some v) = true
    · simp only [hj, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, -, rfl⟩ := h
      have p₂ := asmX_op e h₂
      simp only [List.forall_mem_append, List.forall_mem_cons, List.length_append, List.length_cons,
        List.length_nil, codeOpMax, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      refine ⟨⟨fun i hi => ?_, by simp only [opNum]; omega⟩, fun i hi => ?_⟩
      · have := p₁ i hi; omega
      · have := p₂ i hi; omega
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, -, rfl⟩ := h
      have p₂ := withHead_op (lits := l₂) (c := e) (tbl := et) (d := ed) (asmX_op e h₂)
      have e₂ := withHead_len l₂ e et ed eb
      simp only [List.forall_mem_append, List.forall_mem_cons, List.length_append, List.length_cons,
        List.length_nil, codeOpMax, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      refine ⟨⟨fun i hi => ?_, by simp only [opNum]; omega⟩, fun i hi => ?_⟩
      · have := p₁ i hi; omega
      · have := p₂ i hi; omega

/-- For every code `c`, the largest slot or stack depth of the instructions that
    `IR.asm #[] 0 c` returns (`asmOpMax c`) is at most the largest of `codeOpMax c` and
    `IR.bound c`. -/
theorem asmOpMax_le (c : Code) : asmOpMax c ≤ max (codeOpMax c) (IR.bound c) := by
  unfold asmOpMax
  split
  · rename_i L code hac
    have hlen := asm_length c hac
    simp only [asm] at hac
    obtain ⟨⟨l, tbl, d, body⟩, h₁, h⟩ := except_bind_ok_iff.1 hac
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have p := withHead_op (lits := l) (c := c) (tbl := tbl) (d := d) (asmX_op c h₁)
    have e := withHead_len l c tbl d body
    refine foldr_max_le_of opNum _ _ (fun i hi => ?_)
    have := p i hi
    simp only [Nat.zero_add] at this
    omega
  · exact Nat.zero_le _

end SzW
end CedarcProofs
