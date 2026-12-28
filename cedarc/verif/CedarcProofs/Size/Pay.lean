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
import CedarcProofs.Size.UidSum

/-!
# The key lists of `hasAttrs` and `mkRecord`, by their sum

`SzW.wInstr_toP_le` bounds the wire measure of an instruction by `instrWire K = 10 + 9 K + K²`
for its atom measure `K`. The square comes from the two instructions that write a list of
names: `hasAttrs a ks` writes `a` and the names `ks`, and `mkRecord ks` writes the keys `ks`;
their atom measure bounds both the number of names and the length of each name. We bound these
two instructions by the sum of the sizes of their names instead.

We define the *key payload* of a list of names `ks`, `keysPay ks`, as the sum over `ks` of
`strAtom k + 6`; the *payload* of an expression, `exprPay e`, as the largest key payload of the
`extHasAttr` and `record` nodes of `e` (for `e has a.k₁.….kₙ`, the payload of `[a, k₁, …, kₙ]`;
for a record, the payload of its keys), and 0 when `e` has none; and the payload of an
instruction, `instrPay i`, as the key payload of the names of a `hasAttrs` or `mkRecord`, and
0 for the other instructions. We prove:

* every instruction that the expression compiler emits for a typing `m` has payload at most
  `mPay m` (`compileAtL_pay`), and every instruction that the assembler emits for a code `c`
  has payload at most `codePay c`, the largest `mPay` of its expressions (`asm_pay`);
* the level 0 steps of the full path do not increase the payload of a policy
  (`fullPolicy_pay_le`); the decision path runs the same steps (`decisionPolicy_pay_le`,
  `Size/Wire/Pay.lean`).

`Size/Wire/Pay.lean` uses these facts to bound the wire measure of a program with
`10 + max K P` bytes per instruction for the atom measure `K` and the payload `P`.
-/

open Cedar.Spec Cedar.Data
open Cedarx
open Cedarc Cedarc.Compiler Cedarc.Merged
open Cedarc.Compiler (SCtx shift lookupS)

namespace CedarcProofs
namespace SzP

/-! ### Definitions -/

/-- Returns the key payload of the names `ks`: the sum over `ks` of `strAtom k + 6`. -/
def keysPay (ks : List String) : Nat := (ks.map fun k => strAtom k + 6).sum

mutual
/-- Returns the payload of the expression `e`: the largest `keysPay (k :: ks)` of its
    `extHasAttr _ k ks` nodes and `keysPay` of the keys of its `record` nodes; 0 when `e` has
    none. -/
def exprPay : Expr → Nat
  | .lit _ | .var _ => 0
  | .ite a b c => max (exprPay a) (max (exprPay b) (exprPay c))
  | .and a b | .or a b | .binaryApp _ a b => max (exprPay a) (exprPay b)
  | .unaryApp _ a | .getAttr a _ | .hasAttr a _ => exprPay a
  | .extHasAttr a k ks => max (keysPay (k :: ks)) (exprPay a)
  | .set xs | .call _ xs => exprsPay xs
  | .record axs => max (keysPay (axs.map Prod.fst)) (attrsPay axs)
/-- Returns the largest `exprPay` of the expressions of `xs`. -/
def exprsPay : List Expr → Nat
  | [] => 0
  | x :: xs => max (exprPay x) (exprsPay xs)
/-- Returns the largest `exprPay` of the values of `axs`. -/
def attrsPay : List (Attr × Expr) → Nat
  | [] => 0
  | (_, x) :: axs => max (exprPay x) (attrsPay axs)
end

/-- Returns the payload of the expression of the merged typing `m`. -/
def mPay (m : MTypedExpr) : Nat := exprPay (MTypedExpr.untyped m)

/-- Returns the payload of the instruction `i`: `keysPay (a :: ks)` for `hasAttrs a ks`,
    `keysPay ks` for `mkRecord ks`, and 0 for the other instructions. -/
def instrPay : Instr → Nat
  | .hasAttrs a ks => keysPay (a :: ks)
  | .mkRecord ks => keysPay ks
  | _ => 0

/-- Returns the largest payload `exprPay p.toExpr` of a policy `p` of `ps`. -/
def polPay (ps : List Policy) : Nat := ps.foldr (fun p n => max (exprPay p.toExpr) n) 0

/-! ### Elementary facts -/

theorem exprsPay_mem : ∀ {xs : List Expr} {x : Expr}, x ∈ xs → exprPay x ≤ exprsPay xs
  | _ :: _, _, .head _ => by simp only [exprsPay]; omega
  | _ :: xs, x, .tail _ h => by
    have := exprsPay_mem (xs := xs) h
    simp only [exprsPay]; omega

theorem attrsPay_mem : ∀ {axs : List (Attr × Expr)} {k : Attr} {x : Expr}, (k, x) ∈ axs →
    exprPay x ≤ attrsPay axs
  | _ :: _, _, _, .head _ => by simp only [attrsPay]; omega
  | (_, _) :: axs, k, x, .tail _ h => by
    have := attrsPay_mem (axs := axs) h
    simp only [attrsPay]; omega

theorem untypedRec_keys : ∀ axs : List (Attr × MTypedExpr),
    (MTypedExpr.untypedRec axs).map Prod.fst = axs.map Prod.fst
  | [] => rfl
  | (_, _) :: axs => by simp [MTypedExpr.untypedRec, untypedRec_keys axs]

theorem mPay_set {xs : List MTypedExpr} {anns : List Ann} :
    ∀ x ∈ xs, mPay x ≤ mPay (.set xs anns) := by
  intro x hx
  simp only [mPay, MTypedExpr.untyped, exprPay]
  exact exprsPay_mem (SzA.mem_untypedList hx)

theorem mPay_call {f : ExtFun} {xs : List MTypedExpr} {anns : List Ann} :
    ∀ x ∈ xs, mPay x ≤ mPay (.call f xs anns) := by
  intro x hx
  simp only [mPay, MTypedExpr.untyped, exprPay]
  exact exprsPay_mem (SzA.mem_untypedList hx)

theorem mPay_record {axs : List (Attr × MTypedExpr)} {anns : List Ann} :
    keysPay (axs.map Prod.fst) ≤ mPay (.record axs anns) ∧
      ∀ k x, (k, x) ∈ axs → mPay x ≤ mPay (.record axs anns) := by
  simp only [mPay, MTypedExpr.untyped, exprPay, untypedRec_keys]
  refine ⟨by omega, fun k x hx => ?_⟩
  have := attrsPay_mem (SzA.mem_untypedRec hx)
  omega

/-- For every node `s` of the leftmost path of `m`, `mPay s ≤ mPay m`. -/
theorem leftPath_pay : ∀ {m s : MTypedExpr}, s ∈ leftPath m → mPay s ≤ mPay m
  | .ite a _ _ _, s, h | .and a _ _, s, h | .or a _ _, s, h | .unaryApp _ a _, s, h
  | .binaryApp _ a _ _, s, h | .getAttr a _ _, s, h | .hasAttr a _ _, s, h
  | .extHasAttr a _ _ _, s, h | .set (a :: _) _, s, h | .call _ (a :: _) _, s, h
  | .record ((_, a) :: _) _, s, h => by
    simp only [leftPath, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [mPay, MTypedExpr.untyped, MTypedExpr.untypedList, MTypedExpr.untypedRec,
        exprPay, exprsPay, attrsPay]
      omega
    · refine Nat.le_trans (leftPath_pay h) ?_
      simp only [mPay, MTypedExpr.untyped, MTypedExpr.untypedList, MTypedExpr.untypedRec,
        exprPay, exprsPay, attrsPay]
      omega
  | .lit _ _, s, h | .var _ _, s, h | .set [] _, s, h | .call _ [] _, s, h | .record [] _, s, h => by
    simp [leftPath] at h

/-! ### The expression compiler -/

/-- States that the instruction slot `s` of jumping code has payload at most `P`; a hole is
    always allowed. -/
def SlotPay (P : Nat) : Slot → Prop
  | .ins i => instrPay i ≤ P
  | _ => True

theorem SlotPay.mono {P P' : Nat} {s : Slot} (h : SlotPay P s) (hP : P ≤ P') : SlotPay P' s := by
  cases s with
  | ins i => exact Nat.le_trans h hP
  | jf | jt => trivial

theorem fill_pay {P l : Nat} : ∀ {xs : List Slot}, (∀ s ∈ xs, SlotPay P s) →
    ∀ i ∈ fill l xs, instrPay i ≤ P
  | [], _, i, hi => by simp [fill] at hi
  | x :: xs, hx, i, hi => by
    have ih := fill_pay (l := l) (xs := xs) (fun s hs => hx s (List.mem_cons_of_mem _ hs))
    cases x with
    | ins j =>
      simp only [fill, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact hx _ (List.mem_cons_self ..)
      · exact ih i hi
    | jf =>
      simp only [fill, List.mem_cons] at hi
      rcases hi with rfl | hi
      · simp [instrPay]
      · exact ih i hi
    | jt =>
      simp only [fill, List.mem_cons] at hi
      rcases hi with rfl | hi
      · simp [instrPay]
      · exact ih i hi

theorem condLeaf_pay {P : Nat} {mi : List Instr} {on : Bool} (h : ∀ i ∈ mi, instrPay i ≤ P) :
    ∀ s ∈ condLeaf mi on, SlotPay P s := by
  intro s hs
  simp only [condLeaf, List.mem_append, List.mem_singleton] at hs
  rcases hs with hs | rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
    exact h i hi
  · cases on <;> trivial

theorem compileListL_pay_of {P : Nat} :
    ∀ {xs : List MTypedExpr} {base : Nat} {lits : Array Lit} {ctx : SCtx}
      {bodies : List (List Instr)} {base' : Nat} {lits' : Array Lit},
      (∀ x ∈ xs, ∀ (lits : Array Lit) base (ctx : SCtx) lits' (code : List Instr),
        compileAtL lits base x ctx = .ok (lits', code) → ∀ i ∈ code, instrPay i ≤ P) →
      compileListL xs base lits ctx = .ok (bodies, base', lits') →
      ∀ i ∈ bodies.flatten, instrPay i ≤ P
  | [], base, lits, ctx, bodies, base', lits', _, h => by
    rw [compileListL_nil] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    simp
  | x :: xs, base, lits, ctx, bodies, base', lits', hx, h => by
    obtain ⟨l₁, b, h₁, bs, h₂, rfl⟩ := compileListL_cons_ok.1 h
    have p₁ := hx x (by simp) _ _ _ _ _ h₁
    have p₂ := compileListL_pay_of (fun y hy => hx y (by simp [hy])) h₂
    simp only [List.flatten_cons, List.mem_append]
    intro i hi
    rcases hi with hi | hi
    · exact p₁ i hi
    · exact p₂ i hi

theorem extOps_pay {f : ExtFun} {n : Nat} {ops : List Instr} {P : Nat}
    (h : extOps f n = some ops) : ∀ i ∈ ops, instrPay i ≤ P := by
  cases f <;> simp only [extOps, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [instrPay]

mutual

/-- For every successful compilation `compileAtL lits base m ctx = .ok (lits', code)`, every
    instruction of `code` has payload at most `mPay m`. -/
theorem compileAtL_pay :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit}
      {code : List Instr},
      compileAtL lits base m ctx = .ok (lits', code) → ∀ i ∈ code, instrPay i ≤ mPay m
  | m, lits, base, ctx, lits', code, h => by
    by_cases hd : m.deadEverywhere = true
    · rw [compileAtL_dead hd] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [instrPay]
    replace hd : m.deadEverywhere = false := by simpa using hd
    cases hf : Compiler.foldB m with
    | some b =>
      rw [compileAtL_fold hd hf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [instrPay]
    | none =>
    cases hl : lookupS ctx (MTypedExpr.untyped m) with
    | some k =>
      rw [compileAtL_hit hd hf hl] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [instrPay]
    | none =>
      rw [compileAtL_miss hd hf hl] at h
      exact bindThenL_pay (fun s hs => leftPath_lt (candsL_sub hs))
        (fun s hs => leftPath_pay (candsL_sub hs)) h
  termination_by m => (sizeOf m, 2, 0)

/-- For every successful jumping code `condAtL lits base m ctx on = .ok (lits', code)`, every
    instruction slot of `code` has payload at most `mPay m`. -/
theorem condAtL_pay :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {on : Bool}
      {lits' : Array Lit} {code : List Slot},
      condAtL lits base m ctx on = .ok (lits', code) → ∀ s ∈ code, SlotPay (mPay m) s
  | m, lits, base, ctx, on, lits', code, h => by
    match m, h with
    | .and a b anns, h =>
      have ha : mPay a ≤ mPay (.and a b anns) := by
        simp only [mPay, MTypedExpr.untyped, exprPay]; omega
      have hb : mPay b ≤ mPay (.and a b anns) := by
        simp only [mPay, MTypedExpr.untyped, exprPay]; omega
      rcases condAtL_and_ok.1 h with ⟨_, _, _, h₁, _, h₂, rfl⟩ | ⟨-, _, h₁, rfl⟩
      · have p₁ := condAtL_pay h₁
        have p₂ := condAtL_pay h₂
        have m₁ : ∀ s ∈ _, SlotPay (mPay (.and a b anns)) s := fun s hs => (p₁ s hs).mono ha
        have m₂ : ∀ s ∈ _, SlotPay (mPay (.and a b anns)) s := fun s hs => (p₂ s hs).mono hb
        cases on
        · simp only [Bool.false_eq_true, ite_false, List.mem_append]
          intro s hs
          rcases hs with hs | hs
          · exact m₁ s hs
          · exact m₂ s hs
        · simp only [ite_true, List.mem_append]
          intro s hs
          rcases hs with hs | hs
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
            exact fill_pay m₁ i hi
          · exact m₂ s hs
      · exact condLeaf_pay (compileAtL_pay h₁)
    | .or a b anns, h =>
      have ha : mPay a ≤ mPay (.or a b anns) := by
        simp only [mPay, MTypedExpr.untyped, exprPay]; omega
      have hb : mPay b ≤ mPay (.or a b anns) := by
        simp only [mPay, MTypedExpr.untyped, exprPay]; omega
      rcases condAtL_or_ok.1 h with ⟨_, _, _, h₁, _, h₂, rfl⟩ | ⟨-, _, h₁, rfl⟩
      · have p₁ := condAtL_pay h₁
        have p₂ := condAtL_pay h₂
        have m₁ : ∀ s ∈ _, SlotPay (mPay (.or a b anns)) s := fun s hs => (p₁ s hs).mono ha
        have m₂ : ∀ s ∈ _, SlotPay (mPay (.or a b anns)) s := fun s hs => (p₂ s hs).mono hb
        cases on
        · simp only [Bool.false_eq_true, ite_false, List.mem_append]
          intro s hs
          rcases hs with hs | hs
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
            exact fill_pay m₁ i hi
          · exact m₂ s hs
        · simp only [ite_true, List.mem_append]
          intro s hs
          rcases hs with hs | hs
          · exact m₁ s hs
          · exact m₂ s hs
      · exact condLeaf_pay (compileAtL_pay h₁)
    | .lit _ _, h | .var _ _, h | .ite _ _ _ _, h | .unaryApp _ _ _, h | .binaryApp _ _ _ _, h
    | .getAttr _ _ _, h | .hasAttr _ _ _, h | .extHasAttr _ _ _ _, h | .set _ _, h
    | .record _ _, h | .call _ _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := (condAtL_leaf_ok (fun _ _ _ => ⟨by simp, by simp⟩)).1 h
      exact condLeaf_pay (compileAtL_pay h₁)
  termination_by m => (sizeOf m, 4, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; simp; omega)

/-- `bindThenL_pay` is `compileAtL_pay` for the shared nodes `cs` of `m` followed by the node. -/
theorem bindThenL_pay :
    ∀ {cs : List MTypedExpr} {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx}
      {lits' : Array Lit} {code : List Instr}, (∀ s ∈ cs, sizeOf s < sizeOf m) →
      (∀ s ∈ cs, mPay s ≤ mPay m) →
      bindThenL cs lits base m ctx = .ok (lits', code) → ∀ i ∈ code, instrPay i ≤ mPay m
  | [], m, lits, base, ctx, lits', code, _, _, h => by
    rw [bindThenL_nil] at h
    exact nodeL_pay h
  | s :: ss, m, lits, base, ctx, lits', code, hcs, hat, h => by
    obtain ⟨_, si, h₁, ri, h₂, rfl⟩ := bindThenL_cons_ok.1 h
    have hs := hat s (by simp)
    have p₁ := compileAtL_pay h₁
    have p₂ := bindThenL_pay (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
      (fun x hx => hat x (List.mem_cons_of_mem _ hx)) h₂
    simp only [List.mem_append, List.mem_singleton]
    intro i hi
    rcases hi with (hi | hi) | rfl
    · exact Nat.le_trans (p₁ i hi) hs
    · exact p₂ i hi
    · simp [instrPay]
  termination_by cs m => (sizeOf m, 1, cs.length)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; exact hcs s (by simp))
      | (apply Prod.Lex.right; apply Prod.Lex.right; simp)

/-- `nodeL_pay` is `compileAtL_pay` for the node itself (`nodeL`). -/
theorem nodeL_pay :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit}
      {code : List Instr}, nodeL lits base m ctx = .ok (lits', code) →
      ∀ i ∈ code, instrPay i ≤ mPay m
  | m, lits, base, ctx, lits', code, h => by
    match m, h with
    | .lit (.bool _) _, h =>
      rw [nodeL_lit_bool] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [instrPay]
    | .lit (.int _) _, h =>
      rw [nodeL_lit_int] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [instrPay]
    | .lit (.string s) _, h =>
      rw [nodeL_lit_string] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [instrPay]
    | .lit (.entityUID u) _, h =>
      rw [nodeL_lit_entityUID] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [instrPay]
    | .var _ _, h =>
      rw [nodeL_var] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [instrPay]
    | .ite a b d anns, h =>
      have hm : mPay a ≤ mPay (.ite a b d anns) ∧ mPay b ≤ mPay (.ite a b d anns) ∧
          mPay d ≤ mPay (.ite a b d anns) := by
        simp only [mPay, MTypedExpr.untyped, exprPay]; omega
      rcases nodeL_ite_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₂⟩ | ⟨-, -, _, _, h₁, _, _, h₂, _, h₃, rfl⟩
      · exact fun i hi => Nat.le_trans (compileAtL_pay h₂ i hi) hm.2.1
      · exact fun i hi => Nat.le_trans (compileAtL_pay h₂ i hi) hm.2.2
      · have p₁ := condAtL_pay h₁
        have p₂ := compileAtL_pay h₂
        have p₃ := compileAtL_pay h₃
        have m₁ : ∀ s ∈ _, SlotPay (mPay (.ite a b d anns)) s := fun s hs => (p₁ s hs).mono hm.1
        simp only [List.mem_append, List.mem_singleton]
        intro i hi
        rcases hi with ((hi | hi) | rfl) | hi
        · exact fill_pay m₁ i hi
        · exact Nat.le_trans (p₂ i hi) hm.2.1
        · simp [instrPay]
        · exact Nat.le_trans (p₃ i hi) hm.2.2
    | .and a b anns, h =>
      have ha : mPay a ≤ mPay (.and a b anns) := by
        simp only [mPay, MTypedExpr.untyped, exprPay]; omega
      have hb : mPay b ≤ mPay (.and a b anns) := by
        simp only [mPay, MTypedExpr.untyped, exprPay]; omega
      rcases nodeL_and_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · exact fun i hi => Nat.le_trans (compileAtL_pay h₂ i hi) hb
      · exact fun i hi => Nat.le_trans (compileAtL_pay h₁ i hi) ha
      · have p₁ := condAtL_pay h₁
        have p₂ := compileAtL_pay h₂
        have m₁ : ∀ s ∈ _, SlotPay (mPay (.and a b anns)) s := fun s hs => (p₁ s hs).mono ha
        simp only [List.mem_append, List.mem_singleton]
        intro i hi
        rcases hi with ((hi | hi) | rfl) | rfl
        · exact fill_pay m₁ i hi
        · exact Nat.le_trans (p₂ i hi) hb
        · simp [instrPay]
        · simp [instrPay]
    | .or a b anns, h =>
      have ha : mPay a ≤ mPay (.or a b anns) := by
        simp only [mPay, MTypedExpr.untyped, exprPay]; omega
      have hb : mPay b ≤ mPay (.or a b anns) := by
        simp only [mPay, MTypedExpr.untyped, exprPay]; omega
      rcases nodeL_or_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · exact fun i hi => Nat.le_trans (compileAtL_pay h₂ i hi) hb
      · exact fun i hi => Nat.le_trans (compileAtL_pay h₁ i hi) ha
      · have p₁ := condAtL_pay h₁
        have p₂ := compileAtL_pay h₂
        have m₁ : ∀ s ∈ _, SlotPay (mPay (.or a b anns)) s := fun s hs => (p₁ s hs).mono ha
        simp only [List.mem_append, List.mem_singleton]
        intro i hi
        rcases hi with ((hi | hi) | rfl) | rfl
        · exact fill_pay m₁ i hi
        · exact Nat.le_trans (p₂ i hi) hb
        · simp [instrPay]
        · simp [instrPay]
    | .unaryApp op e anns, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_unaryApp_ok.1 h
      have p := compileAtL_pay h₁
      have he : mPay e ≤ mPay (.unaryApp op e anns) := by
        simp only [mPay, MTypedExpr.untyped, exprPay]; omega
      simp only [List.mem_append, List.mem_singleton]
      intro i hi
      rcases hi with hi | rfl
      · exact Nat.le_trans (p i hi) he
      · cases op <;> simp [unaryOp, instrPay]
    | .binaryApp op a b anns, h =>
      obtain ⟨_, _, h₁, _, h₂, rfl⟩ := nodeL_binaryApp_ok.1 h
      have p₁ := compileAtL_pay h₁
      have p₂ := compileAtL_pay h₂
      have he : mPay a ≤ mPay (.binaryApp op a b anns) ∧ mPay b ≤ mPay (.binaryApp op a b anns) := by
        simp only [mPay, MTypedExpr.untyped, exprPay]; omega
      simp only [List.mem_append, List.mem_singleton]
      intro i hi
      rcases hi with (hi | hi) | rfl
      · exact Nat.le_trans (p₁ i hi) he.1
      · exact Nat.le_trans (p₂ i hi) he.2
      · cases op <;> simp [binaryOp, instrPay]
    | .getAttr e a anns, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_getAttr_ok.1 h
      have p := compileAtL_pay h₁
      have he : mPay e ≤ mPay (.getAttr e a anns) := by
        simp only [mPay, MTypedExpr.untyped, exprPay]; omega
      simp only [List.mem_append, List.mem_singleton]
      intro i hi
      rcases hi with hi | rfl
      · exact Nat.le_trans (p i hi) he
      · simp [instrPay]
    | .hasAttr e a anns, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_hasAttr_ok.1 h
      have p := compileAtL_pay h₁
      have he : mPay e ≤ mPay (.hasAttr e a anns) := by
        simp only [mPay, MTypedExpr.untyped, exprPay]; omega
      simp only [List.mem_append, List.mem_singleton]
      intro i hi
      rcases hi with hi | rfl
      · exact Nat.le_trans (p i hi) he
      · simp [instrPay]
    | .extHasAttr e a ks anns, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_extHasAttr_ok.1 h
      have p := compileAtL_pay h₁
      have he : mPay e ≤ mPay (.extHasAttr e a ks anns) ∧
          keysPay (a :: ks) ≤ mPay (.extHasAttr e a ks anns) := by
        simp only [mPay, MTypedExpr.untyped, exprPay]; omega
      simp only [List.mem_append, List.mem_singleton]
      intro i hi
      rcases hi with hi | rfl
      · exact Nat.le_trans (p i hi) he.1
      · simpa [instrPay] using he.2
    | .set xs anns, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_set_ok.1 h
      have p := compileListL_pay_of (P := mPay (.set xs anns))
        (fun x hx _ _ _ _ _ hc => fun i hi => Nat.le_trans (compileAtL_pay hc i hi)
          (mPay_set x hx)) h₁
      simp only [List.mem_append, List.mem_singleton]
      intro i hi
      rcases hi with hi | rfl
      · exact p i hi
      · simp [instrPay]
    | .record axs anns, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_record_ok.1 h
      have hm := mPay_record (axs := axs) (anns := anns)
      have p := compileListL_pay_of (P := mPay (.record axs anns))
        (fun x hx _ _ _ _ _ hc => by
          obtain ⟨⟨k, y⟩, hy, rfl⟩ := List.mem_map.1 hx
          exact fun i hi => Nat.le_trans (compileAtL_pay hc i hi) (hm.2 k y hy)) h₁
      simp only [List.mem_append, List.mem_singleton]
      intro i hi
      rcases hi with hi | rfl
      · exact p i hi
      · simpa [instrPay] using hm.1
    | .call xfn args anns, h =>
      cases hops : extOps xfn args.length with
      | some ops =>
        obtain ⟨_, _, h₁, rfl⟩ := (nodeL_call_ext_ok hops).1 h
        have p := compileListL_pay_of (P := mPay (.call xfn args anns))
          (fun x hx _ _ _ _ _ hc => fun i hi => Nat.le_trans (compileAtL_pay hc i hi)
            (mPay_call x hx)) h₁
        simp only [List.mem_append]
        intro i hi
        rcases hi with hi | hi
        · exact p i hi
        · exact extOps_pay hops i hi
      | none =>
        obtain ⟨s, ty', rfl⟩ := nodeL_call_ctor_args hops h
        cases xfn <;> simp only [extOps, reduceCtorEq] at hops <;>
          first
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_decimal_ok.1 h; simp [instrPay])
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_datetime_ok.1 h; simp [instrPay])
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_duration_ok.1 h; simp [instrPay])
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_ip_ok.1 h; simp [instrPay])
  termination_by m => (sizeOf m, 0, 0)
  decreasing_by
    all_goals simp_wf
    all_goals
      first
      | omega
      | (have := List.sizeOf_lt_of_mem hx; omega)
      | (have := List.sizeOf_lt_of_mem hy
         simp only [Prod.mk.sizeOf_spec] at this
         omega)

end

/-! ### The assembler -/

open Cedarc.IR

/-- Returns the largest payload `mPay` of the expressions of the `expr` and `guard` nodes of the
    code `c`, and 0 when it has none. -/
def codePay (c : Code) : Nat := exprMax mPay c

theorem withHead_pay {P : Nat} {lits : Array Lit} {c : Code} {tbl : List (Nat × Nat)} {d : Nat}
    {body : List Instr} (h : ∀ i ∈ body, instrPay i ≤ P) :
    ∀ i ∈ withHead lits c tbl d body, instrPay i ≤ P := by
  cases c with
  | uidIn v us t e =>
    simp only [withHead, List.mem_cons]
    rintro i (rfl | hi)
    · simp [instrPay]
    · exact h i hi
  | _ => simpa only [withHead] using h

theorem pay_mono {P P' : Nat} {l : List Instr} (h : ∀ i ∈ l, instrPay i ≤ P) (hP : P ≤ P') :
    ∀ i ∈ l, instrPay i ≤ P' := fun i hi => Nat.le_trans (h i hi) hP

/-- For every successful `asmX lits b c = .ok (lits', tbl, d, body)`, every instruction of
    `body` has payload at most `codePay c`. -/
theorem asmX_pay :
    ∀ (c : Code) {lits : Array Lit} {b : Nat} {lits' : Array Lit} {tbl : List (Nat × Nat)}
      {d : Nat} {body : List Instr},
      asmX lits b c = .ok (lits', tbl, d, body) → ∀ i ∈ body, instrPay i ≤ codePay c
  | .expr m, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simpa [codePay, exprMax] using compileAtL_pay (ctx := []) h₁
  | .actionEq u, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro i (rfl | rfl | rfl) <;> simp [instrPay]
  | .lit _, lits, b, lits', tbl, d, body, h | .pick _, lits, b, lits', tbl, d, body, h
  | .setRes _, lits, b, lits', tbl, d, body, h | .setErr _, lits, b, lits', tbl, d, body, h
  | .halt, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [instrPay]
  | .skip, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp
  | .seq x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc : codePay x ≤ codePay (.seq x y) ∧ codePay y ≤ codePay (.seq x y) := by
      simp only [codePay, exprMax]; omega
    have w₁ := withHead_pay (lits := l₁) (c := x) (tbl := xt) (d := xd)
      (pay_mono (asmX_pay x h₁) hc.1)
    have w₂ := withHead_pay (lits := l₂) (c := y) (tbl := yt) (d := yd)
      (pay_mono (asmX_pay y h₂) hc.2)
    intro i hi
    simp only [List.mem_append] at hi
    rcases hi with hi | hi
    · exact w₁ i hi
    · exact w₂ i hi
  | .guard m t, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, tt, td, tb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc : mPay m ≤ codePay (.guard m t) ∧ codePay t ≤ codePay (.guard m t) := by
      simp only [codePay, exprMax]; omega
    have p := pay_mono (compileAtL_pay (ctx := []) h₁) hc.1
    have w₂ := withHead_pay (lits := l₂) (c := t) (tbl := tt) (d := td)
      (pay_mono (asmX_pay t h₂) hc.2)
    intro i hi
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | rfl) | hi
    · exact p i hi
    · simp [instrPay]
    · exact w₂ i hi
  | .cond x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc : codePay x ≤ codePay (.cond x y) ∧ codePay y ≤ codePay (.cond x y) := by
      simp only [codePay, exprMax]; omega
    have w₁ := withHead_pay (lits := l₁) (c := x) (tbl := xt) (d := xd)
      (pay_mono (asmX_pay x h₁) hc.1)
    have w₂ := withHead_pay (lits := l₂) (c := y) (tbl := yt) (d := yd)
      (pay_mono (asmX_pay y h₂) hc.2)
    intro i hi
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with ((rfl | hi) | rfl) | hi
    · simp [instrPay]
    · exact w₁ i hi
    · simp [instrPay]
    · exact w₂ i hi
  | .handle x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc : codePay x ≤ codePay (.handle x y) ∧ codePay y ≤ codePay (.handle x y) := by
      simp only [codePay, exprMax]; omega
    have w₁ := withHead_pay (lits := l₁) (c := x) (tbl := xt) (d := xd)
      (pay_mono (asmX_pay x h₁) hc.1)
    have w₂ := withHead_pay (lits := l₂) (c := y) (tbl := yt) (d := yd)
      (pay_mono (asmX_pay y h₂) hc.2)
    intro i hi
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with ((rfl | hi) | (rfl | rfl)) | hi
    · simp [instrPay]
    · exact w₁ i hi
    · simp [instrPay]
    · simp [instrPay]
    · exact w₂ i hi
  | .typeIs v ety x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc : codePay x ≤ codePay (.typeIs v ety x y) ∧
        codePay y ≤ codePay (.typeIs v ety x y) := by
      simp only [codePay, exprMax]; omega
    have w₁ := withHead_pay (lits := l₁) (c := x) (tbl := xt) (d := xd)
      (pay_mono (asmX_pay x h₁) hc.1)
    have w₂ := withHead_pay (lits := l₂) (c := y) (tbl := yt) (d := yd)
      (pay_mono (asmX_pay y h₂) hc.2)
    intro i hi
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with (((rfl | rfl | rfl) | hi) | rfl) | hi
    · simp [instrPay]
    · simp [instrPay]
    · simp [instrPay]
    · exact w₁ i hi
    · simp [instrPay]
    · exact w₂ i hi
  | .uidIn v us t e, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    have hc : codePay t ≤ codePay (.uidIn v us t e) ∧ codePay e ≤ codePay (.uidIn v us t e) := by
      simp only [codePay, exprMax]; omega
    have w₁ := withHead_pay (lits := l₁) (c := t) (tbl := tt) (d := td)
      (pay_mono (asmX_pay t h₁) hc.1)
    by_cases hj : (headVar e == some v) = true
    · simp only [hj, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have r₂ := pay_mono (asmX_pay e h₂) hc.2
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with (hi | rfl) | hi
      · exact w₁ i hi
      · simp [instrPay]
      · exact r₂ i hi
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have w₂ := withHead_pay (lits := l₂) (c := e) (tbl := et) (d := ed)
        (pay_mono (asmX_pay e h₂) hc.2)
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with (hi | rfl) | hi
      · exact w₁ i hi
      · simp [instrPay]
      · exact w₂ i hi

/-- **Payload of the assembled code.** For every successful `IR.asm lits base c = .ok (L, code)`,
    every instruction of `code` has payload at most `codePay c`. -/
theorem asm_pay {c : Code} {lits : Array Lit} {base : Nat} {L : Array Lit} {code : List Instr}
    (h : IR.asm lits base c = .ok (L, code)) : ∀ i ∈ code, instrPay i ≤ codePay c := by
  simp only [IR.asm] at h
  obtain ⟨⟨l, tbl, d, body⟩, h₁, h⟩ := except_bind_ok_iff.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact withHead_pay (asmX_pay c h₁)

/-! ### The expression compiler emits no `jmpAct` -/

/-- States that the instruction slot `s` of jumping code has no `jmpAct`; a hole is
    always allowed. -/
def SlotJ : Slot → Prop
  | .ins i => SzL.jmpLen i = 0
  | _ => True

theorem fill_nj {l : Nat} : ∀ {xs : List Slot}, (∀ s ∈ xs, SlotJ s) →
    ∀ i ∈ fill l xs, SzL.jmpLen i = 0
  | [], _, i, hi => by simp [fill] at hi
  | x :: xs, hx, i, hi => by
    have ih := fill_nj (l := l) (xs := xs) (fun s hs => hx s (List.mem_cons_of_mem _ hs))
    cases x with
    | ins j =>
      simp only [fill, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact hx _ (List.mem_cons_self ..)
      · exact ih i hi
    | jf =>
      simp only [fill, List.mem_cons] at hi
      rcases hi with rfl | hi
      · simp [SzL.jmpLen]
      · exact ih i hi
    | jt =>
      simp only [fill, List.mem_cons] at hi
      rcases hi with rfl | hi
      · simp [SzL.jmpLen]
      · exact ih i hi

theorem condLeaf_nj {mi : List Instr} {on : Bool} (h : ∀ i ∈ mi, SzL.jmpLen i = 0) :
    ∀ s ∈ condLeaf mi on, SlotJ s := by
  intro s hs
  simp only [condLeaf, List.mem_append, List.mem_singleton] at hs
  rcases hs with hs | rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
    exact h i hi
  · cases on <;> trivial

theorem compileListL_nj_of :
    ∀ {xs : List MTypedExpr} {base : Nat} {lits : Array Lit} {ctx : SCtx}
      {bodies : List (List Instr)} {base' : Nat} {lits' : Array Lit},
      (∀ x ∈ xs, ∀ (lits : Array Lit) base (ctx : SCtx) lits' (code : List Instr),
        compileAtL lits base x ctx = .ok (lits', code) → ∀ i ∈ code, SzL.jmpLen i = 0) →
      compileListL xs base lits ctx = .ok (bodies, base', lits') →
      ∀ i ∈ bodies.flatten, SzL.jmpLen i = 0
  | [], base, lits, ctx, bodies, base', lits', _, h => by
    rw [compileListL_nil] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    simp
  | x :: xs, base, lits, ctx, bodies, base', lits', hx, h => by
    obtain ⟨l₁, b, h₁, bs, h₂, rfl⟩ := compileListL_cons_ok.1 h
    have p₁ := hx x (by simp) _ _ _ _ _ h₁
    have p₂ := compileListL_nj_of (fun y hy => hx y (by simp [hy])) h₂
    simp only [List.flatten_cons, List.mem_append]
    intro i hi
    rcases hi with hi | hi
    · exact p₁ i hi
    · exact p₂ i hi

theorem extOps_nj {f : ExtFun} {n : Nat} {ops : List Instr}
    (h : extOps f n = some ops) : ∀ i ∈ ops, SzL.jmpLen i = 0 := by
  cases f <;> simp only [extOps, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [SzL.jmpLen]

mutual

/-- For every successful compilation `compileAtL lits base m ctx = .ok (lits', code)`, every
    instruction of `code` has no `jmpAct`. -/
theorem compileAtL_nj :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit}
      {code : List Instr},
      compileAtL lits base m ctx = .ok (lits', code) → ∀ i ∈ code, SzL.jmpLen i = 0
  | m, lits, base, ctx, lits', code, h => by
    by_cases hd : m.deadEverywhere = true
    · rw [compileAtL_dead hd] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [SzL.jmpLen]
    replace hd : m.deadEverywhere = false := by simpa using hd
    cases hf : Compiler.foldB m with
    | some b =>
      rw [compileAtL_fold hd hf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [SzL.jmpLen]
    | none =>
    cases hl : lookupS ctx (MTypedExpr.untyped m) with
    | some k =>
      rw [compileAtL_hit hd hf hl] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [SzL.jmpLen]
    | none =>
      rw [compileAtL_miss hd hf hl] at h
      exact bindThenL_nj (fun s hs => leftPath_lt (candsL_sub hs))
        h
  termination_by m => (sizeOf m, 2, 0)

/-- For every successful jumping code `condAtL lits base m ctx on = .ok (lits', code)`, every
    instruction slot of `code` has no `jmpAct`. -/
theorem condAtL_nj :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {on : Bool}
      {lits' : Array Lit} {code : List Slot},
      condAtL lits base m ctx on = .ok (lits', code) → ∀ s ∈ code, SlotJ s
  | m, lits, base, ctx, on, lits', code, h => by
    match m, h with
    | .and a b anns, h =>
      rcases condAtL_and_ok.1 h with ⟨_, _, _, h₁, _, h₂, rfl⟩ | ⟨-, _, h₁, rfl⟩
      · have p₁ := condAtL_nj h₁
        have p₂ := condAtL_nj h₂
        have m₁ : ∀ s ∈ _, SlotJ s := fun s hs => p₁ s hs
        have m₂ : ∀ s ∈ _, SlotJ s := fun s hs => p₂ s hs
        cases on
        · simp only [Bool.false_eq_true, ite_false, List.mem_append]
          intro s hs
          rcases hs with hs | hs
          · exact m₁ s hs
          · exact m₂ s hs
        · simp only [ite_true, List.mem_append]
          intro s hs
          rcases hs with hs | hs
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
            exact fill_nj m₁ i hi
          · exact m₂ s hs
      · exact condLeaf_nj (compileAtL_nj h₁)
    | .or a b anns, h =>
      rcases condAtL_or_ok.1 h with ⟨_, _, _, h₁, _, h₂, rfl⟩ | ⟨-, _, h₁, rfl⟩
      · have p₁ := condAtL_nj h₁
        have p₂ := condAtL_nj h₂
        have m₁ : ∀ s ∈ _, SlotJ s := fun s hs => p₁ s hs
        have m₂ : ∀ s ∈ _, SlotJ s := fun s hs => p₂ s hs
        cases on
        · simp only [Bool.false_eq_true, ite_false, List.mem_append]
          intro s hs
          rcases hs with hs | hs
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
            exact fill_nj m₁ i hi
          · exact m₂ s hs
        · simp only [ite_true, List.mem_append]
          intro s hs
          rcases hs with hs | hs
          · exact m₁ s hs
          · exact m₂ s hs
      · exact condLeaf_nj (compileAtL_nj h₁)
    | .lit _ _, h | .var _ _, h | .ite _ _ _ _, h | .unaryApp _ _ _, h | .binaryApp _ _ _ _, h
    | .getAttr _ _ _, h | .hasAttr _ _ _, h | .extHasAttr _ _ _ _, h | .set _ _, h
    | .record _ _, h | .call _ _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := (condAtL_leaf_ok (fun _ _ _ => ⟨by simp, by simp⟩)).1 h
      exact condLeaf_nj (compileAtL_nj h₁)
  termination_by m => (sizeOf m, 4, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; simp; omega)

/-- `bindThenL_nj` is `compileAtL_nj` for the shared nodes `cs` of `m` followed by the node. -/
theorem bindThenL_nj :
    ∀ {cs : List MTypedExpr} {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx}
      {lits' : Array Lit} {code : List Instr}, (∀ s ∈ cs, sizeOf s < sizeOf m) →
      bindThenL cs lits base m ctx = .ok (lits', code) → ∀ i ∈ code, SzL.jmpLen i = 0
  | [], m, lits, base, ctx, lits', code, _, h => by
    rw [bindThenL_nil] at h
    exact nodeL_nj h
  | s :: ss, m, lits, base, ctx, lits', code, hcs, h => by
    obtain ⟨_, si, h₁, ri, h₂, rfl⟩ := bindThenL_cons_ok.1 h
    have p₁ := compileAtL_nj h₁
    have p₂ := bindThenL_nj (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
      h₂
    simp only [List.mem_append, List.mem_singleton]
    intro i hi
    rcases hi with (hi | hi) | rfl
    · exact p₁ i hi
    · exact p₂ i hi
    · simp [SzL.jmpLen]
  termination_by cs m => (sizeOf m, 1, cs.length)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; exact hcs s (by simp))
      | (apply Prod.Lex.right; apply Prod.Lex.right; simp)

/-- `nodeL_nj` is `compileAtL_nj` for the node itself (`nodeL`). -/
theorem nodeL_nj :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit}
      {code : List Instr}, nodeL lits base m ctx = .ok (lits', code) →
      ∀ i ∈ code, SzL.jmpLen i = 0
  | m, lits, base, ctx, lits', code, h => by
    match m, h with
    | .lit (.bool _) _, h =>
      rw [nodeL_lit_bool] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [SzL.jmpLen]
    | .lit (.int _) _, h =>
      rw [nodeL_lit_int] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [SzL.jmpLen]
    | .lit (.string s) _, h =>
      rw [nodeL_lit_string] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [SzL.jmpLen]
    | .lit (.entityUID u) _, h =>
      rw [nodeL_lit_entityUID] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [SzL.jmpLen]
    | .var _ _, h =>
      rw [nodeL_var] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [SzL.jmpLen]
    | .ite a b d anns, h =>
      rcases nodeL_ite_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₂⟩ | ⟨-, -, _, _, h₁, _, _, h₂, _, h₃, rfl⟩
      · exact fun i hi => compileAtL_nj h₂ i hi
      · exact fun i hi => compileAtL_nj h₂ i hi
      · have p₁ := condAtL_nj h₁
        have p₂ := compileAtL_nj h₂
        have p₃ := compileAtL_nj h₃
        have m₁ : ∀ s ∈ _, SlotJ s := fun s hs => p₁ s hs
        simp only [List.mem_append, List.mem_singleton]
        intro i hi
        rcases hi with ((hi | hi) | rfl) | hi
        · exact fill_nj m₁ i hi
        · exact p₂ i hi
        · simp [SzL.jmpLen]
        · exact p₃ i hi
    | .and a b anns, h =>
      rcases nodeL_and_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · exact fun i hi => compileAtL_nj h₂ i hi
      · exact fun i hi => compileAtL_nj h₁ i hi
      · have p₁ := condAtL_nj h₁
        have p₂ := compileAtL_nj h₂
        have m₁ : ∀ s ∈ _, SlotJ s := fun s hs => p₁ s hs
        simp only [List.mem_append, List.mem_singleton]
        intro i hi
        rcases hi with ((hi | hi) | rfl) | rfl
        · exact fill_nj m₁ i hi
        · exact p₂ i hi
        · simp [SzL.jmpLen]
        · simp [SzL.jmpLen]
    | .or a b anns, h =>
      rcases nodeL_or_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · exact fun i hi => compileAtL_nj h₂ i hi
      · exact fun i hi => compileAtL_nj h₁ i hi
      · have p₁ := condAtL_nj h₁
        have p₂ := compileAtL_nj h₂
        have m₁ : ∀ s ∈ _, SlotJ s := fun s hs => p₁ s hs
        simp only [List.mem_append, List.mem_singleton]
        intro i hi
        rcases hi with ((hi | hi) | rfl) | rfl
        · exact fill_nj m₁ i hi
        · exact p₂ i hi
        · simp [SzL.jmpLen]
        · simp [SzL.jmpLen]
    | .unaryApp op e anns, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_unaryApp_ok.1 h
      have p := compileAtL_nj h₁
      simp only [List.mem_append, List.mem_singleton]
      intro i hi
      rcases hi with hi | rfl
      · exact p i hi
      · cases op <;> simp [unaryOp, SzL.jmpLen]
    | .binaryApp op a b anns, h =>
      obtain ⟨_, _, h₁, _, h₂, rfl⟩ := nodeL_binaryApp_ok.1 h
      have p₁ := compileAtL_nj h₁
      have p₂ := compileAtL_nj h₂
      simp only [List.mem_append, List.mem_singleton]
      intro i hi
      rcases hi with (hi | hi) | rfl
      · exact p₁ i hi
      · exact p₂ i hi
      · cases op <;> simp [binaryOp, SzL.jmpLen]
    | .getAttr e a anns, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_getAttr_ok.1 h
      have p := compileAtL_nj h₁
      simp only [List.mem_append, List.mem_singleton]
      intro i hi
      rcases hi with hi | rfl
      · exact p i hi
      · simp [SzL.jmpLen]
    | .hasAttr e a anns, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_hasAttr_ok.1 h
      have p := compileAtL_nj h₁
      simp only [List.mem_append, List.mem_singleton]
      intro i hi
      rcases hi with hi | rfl
      · exact p i hi
      · simp [SzL.jmpLen]
    | .extHasAttr e a ks anns, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_extHasAttr_ok.1 h
      have p := compileAtL_nj h₁
      simp only [List.mem_append, List.mem_singleton]
      intro i hi
      rcases hi with hi | rfl
      · exact p i hi
      · simp [SzL.jmpLen]
    | .set xs anns, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_set_ok.1 h
      have p := compileListL_nj_of
        (fun x hx _ _ _ _ _ hc => fun i hi => compileAtL_nj hc i hi) h₁
      simp only [List.mem_append, List.mem_singleton]
      intro i hi
      rcases hi with hi | rfl
      · exact p i hi
      · simp [SzL.jmpLen]
    | .record axs anns, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_record_ok.1 h
      have p := compileListL_nj_of
        (fun x hx _ _ _ _ _ hc => by
          obtain ⟨⟨k, y⟩, hy, rfl⟩ := List.mem_map.1 hx
          exact fun i hi => compileAtL_nj hc i hi) h₁
      simp only [List.mem_append, List.mem_singleton]
      intro i hi
      rcases hi with hi | rfl
      · exact p i hi
      · simp [SzL.jmpLen]
    | .call xfn args anns, h =>
      cases hops : extOps xfn args.length with
      | some ops =>
        obtain ⟨_, _, h₁, rfl⟩ := (nodeL_call_ext_ok hops).1 h
        have p := compileListL_nj_of
          (fun x hx _ _ _ _ _ hc => fun i hi => compileAtL_nj hc i hi) h₁
        simp only [List.mem_append]
        intro i hi
        rcases hi with hi | hi
        · exact p i hi
        · exact extOps_nj hops i hi
      | none =>
        obtain ⟨s, ty', rfl⟩ := nodeL_call_ctor_args hops h
        cases xfn <;> simp only [extOps, reduceCtorEq] at hops <;>
          first
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_decimal_ok.1 h; simp [SzL.jmpLen])
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_datetime_ok.1 h; simp [SzL.jmpLen])
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_duration_ok.1 h; simp [SzL.jmpLen])
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_ip_ok.1 h; simp [SzL.jmpLen])
  termination_by m => (sizeOf m, 0, 0)
  decreasing_by
    all_goals simp_wf
    all_goals
      first
      | omega
      | (have := List.sizeOf_lt_of_mem hx; omega)
      | (have := List.sizeOf_lt_of_mem hy
         simp only [Prod.mk.sizeOf_spec] at this
         omega)

end



/-! ### The tables of the assembled code -/

open Cedarc.IR SzL

theorem compiled_jsum {code : List Instr} (h : ∀ i ∈ code, SzL.jmpLen i = 0) : jsum code = 0 := by
  induction code with
  | nil => rfl
  | cons i l ih =>
    rw [jsum_cons, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem withHead_J (lits₀ : Array Lit) (c : Code) (tbl : List (Nat × Nat)) (d : Nat)
    (body : List Instr) : jsum (withHead lits₀ c tbl d body) ≤ jsum body + tbl.length := by
  cases c with
  | uidIn v us t e =>
    have := (SzA.canonTbl_sub lits₀ tbl).1
    simp only [withHead, jsum_cons, jmpLen]
    omega
  | _ => simp only [withHead]; omega

theorem internUids_length (lits : Array Lit) (us : List EntityUID) :
    (internUids lits us).2.length = us.length :=
  (SzA.internUids_inv (A := us.foldr (fun u n => max (uidAtom u) n) 0) lits us
    (fun _ hu => le_foldr_max_of_mem uidAtom hu)).1

/-- For every successful `asmX lits b c = .ok (lits', tbl, d, body)`, the table lengths of
    `body` plus the length of `tbl` are at most `uidCount c`. -/
theorem asmX_J :
    ∀ (c : Code) {lits : Array Lit} {b : Nat} {lits' : Array Lit} {tbl : List (Nat × Nat)}
      {d : Nat} {body : List Instr},
      asmX lits b c = .ok (lits', tbl, d, body) → jsum body + tbl.length ≤ uidCount c
  | .expr m, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [compiled_jsum (compileAtL_nj (ctx := []) h₁)]
    simp
  | .actionEq u, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [jsum, jmpLen]
  | .lit _, lits, b, lits', tbl, d, body, h | .pick _, lits, b, lits', tbl, d, body, h
  | .setRes _, lits, b, lits', tbl, d, body, h | .setErr _, lits, b, lits', tbl, d, body, h
  | .halt, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [jsum, jmpLen]
  | .skip, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [jsum]
  | .seq x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have r₁ := asmX_J x h₁
    have r₂ := asmX_J y h₂
    have w₁ := withHead_J l₁ x xt xd xb
    have w₂ := withHead_J l₂ y yt yd yb
    simp only [jsum_append, uidCount, List.length_nil]
    omega
  | .guard m t, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, tt, td, tb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have p := compiled_jsum (compileAtL_nj (ctx := []) h₁)
    have r₂ := asmX_J t h₂
    have w₂ := withHead_J l₂ t tt td tb
    simp only [jsum_append, jsum_cons, jsum_nil, jmpLen, uidCount, List.length_nil]
    omega
  | .cond x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have r₁ := asmX_J x h₁
    have r₂ := asmX_J y h₂
    have w₁ := withHead_J l₁ x xt xd xb
    have w₂ := withHead_J l₂ y yt yd yb
    simp only [jsum_append, jsum_cons, jsum_nil, jmpLen, uidCount, List.length_nil]
    omega
  | .handle x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have r₁ := asmX_J x h₁
    have r₂ := asmX_J y h₂
    have w₁ := withHead_J l₁ x xt xd xb
    have w₂ := withHead_J l₂ y yt yd yb
    simp only [jsum_append, jsum_cons, jsum_nil, jmpLen, uidCount, List.length_nil]
    omega
  | .typeIs v ety x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have r₁ := asmX_J x h₁
    have r₂ := asmX_J y h₂
    have w₁ := withHead_J l₁ x xt xd xb
    have w₂ := withHead_J l₂ y yt yd yb
    simp only [jsum_append, jsum_cons, jsum_nil, jmpLen, uidCount, List.length_nil]
    omega
  | .uidIn v us t e, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    have hu₁ := internUids_length lits us
    have r₁ := asmX_J t h₁
    have w₁ := withHead_J l₁ t tt td tb
    have hcnt : uidCount (.uidIn v us t e) = us.length + uidCount t + uidCount e := rfl
    by_cases hj : (headVar e == some v) = true
    · simp only [hj, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have r₂ := asmX_J e h₂
      simp only [jsum_append, jsum_cons, jsum_nil, jmpLen, List.length_append, List.length_map,
        hu₁, hcnt]
      omega
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have r₂ := asmX_J e h₂
      have w₂ := withHead_J l₂ e et ed eb
      simp only [jsum_append, jsum_cons, jsum_nil, jmpLen, List.length_map, hu₁, hcnt]
      omega

/-- **Tables of the assembled code.** For every successful `IR.asm lits base c = .ok (L, code)`,
    the table lengths of the `jmpAct` instructions of `code` sum to at most `uidCount c`. -/
theorem asm_J {c : Code} {lits : Array Lit} {base : Nat} {L : Array Lit} {code : List Instr}
    (h : IR.asm lits base c = .ok (L, code)) : jsum code ≤ uidCount c := by
  simp only [IR.asm] at h
  obtain ⟨⟨l, tbl, d, body⟩, h₁, h⟩ := except_bind_ok_iff.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have := asmX_J c h₁
  have := withHead_J l c tbl d body
  omega

/-! ### The level 0 steps

The level 0 steps only delete and re-associate the conjuncts of the condition bodies of a
policy (`Size/Full/Atoms.lean`), so they do not increase its payload. The proofs are those of
`SzF.fullPolicy_atom_le` with `exprPay` in place of `exprAtomMax`. -/

open Cedar.Validation Cedarc.Pass Cedarc.Normalize Cedarc.Rewrite

/-- Returns the largest `exprPay` of the bodies of the conditions `cs`. -/
def condPay (cs : Conditions) : Nat := cs.foldr (fun c n => max (exprPay c.body) n) 0

/-- Returns the largest `exprPay` of the expressions of `l`, and 0 if `l` is empty. -/
def paysL (l : List Expr) : Nat := l.foldr (fun x n => max (exprPay x) n) 0

theorem paysL_sub {l' l : List Expr} (h : ∀ x ∈ l', x ∈ l) : paysL l' ≤ paysL l :=
  SzF.foldr_max_sub exprPay h

theorem paysL_append (l l' : List Expr) : paysL (l ++ l') = max (paysL l) (paysL l') := by
  induction l with
  | nil => simp [paysL]
  | cons x l ih =>
    simp only [List.cons_append, paysL, List.foldr_cons] at ih ⊢
    omega

theorem foldAnd_pay : ∀ (a : Expr) (R : List Expr),
    exprPay (foldAnd a R) = max (exprPay a) (paysL R)
  | a, [] => by simp [foldAnd, paysL]
  | a, r :: R => by
    simp only [foldAnd]
    rw [foldAnd_pay]
    simp only [exprPay, paysL, List.foldr_cons]
    omega

theorem conjAny_pay : ∀ (y : Expr) (zs : List Expr),
    exprPay (conjAny y zs) = max (exprPay y) (paysL zs)
  | y, [] => by simp [conjAny, paysL]
  | y, z :: zs => by
    simp only [conjAny, exprPay]
    rw [conjAny_pay]
    simp only [paysL, List.foldr_cons]

theorem spine_pay : ∀ b : Expr, paysL ((spineE b).1 :: (spineE b).2) = exprPay b
  | .and a c => by
    have ih := spine_pay a
    simp only [spineE]
    rw [← List.cons_append, paysL_append, ih]
    simp only [paysL, List.foldr_cons, List.foldr_nil, exprPay]
    omega
  | .lit _ | .var _ | .ite _ _ _ | .or _ _ | .unaryApp _ _ | .binaryApp _ _ _ | .getAttr _ _
  | .hasAttr _ _ | .extHasAttr _ _ _ | .set _ | .record _ | .call _ _ => by
    simp only [spineE, paysL, List.foldr_cons, List.foldr_nil]
    omega

/-- The payload of `rassocAt i b` is at most that of `b`: it has the conjuncts of `b`. -/
theorem rassocAt_pay_le (i : Nat) (b : Expr) : exprPay (rassocAt i b) ≤ exprPay b := by
  unfold rassocAt
  have hs := spine_pay b
  dsimp only
  generalize (spineE b).1 :: (spineE b).2 = L at hs ⊢
  split
  · exact Nat.le_refl _
  · rename_i s S hd
    have h1 : paysL (s :: S) ≤ paysL L :=
      paysL_sub fun x hx => List.mem_of_mem_drop (by rw [hd]; exact hx)
    simp only [paysL, List.foldr_cons] at h1
    split
    · rw [conjAny_pay]
      simp only [paysL] at hs ⊢
      omega
    · rename_i h t ht
      have h2 : paysL (h :: t) ≤ paysL L :=
        paysL_sub fun x hx => List.mem_of_mem_take (by rw [ht]; exact hx)
      simp only [paysL, List.foldr_cons] at h2
      simp only [exprPay]
      rw [foldAnd_pay, conjAny_pay]
      simp only [paysL] at hs ⊢
      omega

theorem rassocBody_pay_le (b : Expr) : exprPay (rassocBody b) ≤ exprPay b := by
  unfold rassocBody
  split
  · exact Nat.le_refl _
  · exact rassocAt_pay_le _ _

theorem dedupBody_pay_le (seen : List Expr) (b : Expr) :
    exprPay (dedupBody seen b) ≤ exprPay b := by
  unfold dedupBody
  have hs := spine_pay b
  have hsub := paysL_sub (SzF.dedupList_sub seen (spineList b))
  generalize dedupList seen (spineList b) = l at hsub ⊢
  unfold spineList at hsub
  rw [hs] at hsub
  cases l with
  | nil => simp [foldL, exprPay]
  | cons h t =>
    simp only [foldL]
    rw [foldAnd_pay]
    simp only [paysL, List.foldr_cons] at hsub ⊢
    omega

/-! ### Atoms of a policy -/

theorem cond_toExpr_pay (c : Condition) : exprPay c.toExpr = exprPay c.body := by
  unfold Condition.toExpr
  split <;> simp [exprPay]

theorem foldl_cond_pay : ∀ (L : List Condition) (init : Expr),
    exprPay (L.foldl (fun e c => .and c.toExpr e) init) =
      max (exprPay init) (L.foldr (fun c n => max (exprPay c.body) n) 0)
  | [], init => by simp
  | c :: L, init => by
    simp only [List.foldl_cons, List.foldr_cons]
    rw [foldl_cond_pay L]
    simp only [exprPay, cond_toExpr_pay]
    omega

/-- The payload of `Conditions.toExpr cs` is `condPay cs`, the largest payload of a
    body of `cs`. -/
theorem conditions_pay (cs : Conditions) : exprPay (Conditions.toExpr cs) = condPay cs := by
  have h1 := SzF.foldr_max_sub (fun c : Condition => exprPay c.body)
    (l' := cs.reverse) (l := cs) (fun x hx => List.mem_reverse.1 hx)
  have h2 := SzF.foldr_max_sub (fun c : Condition => exprPay c.body)
    (l' := cs) (l := cs.reverse) (fun x hx => List.mem_reverse.2 hx)
  unfold Conditions.toExpr condPay
  split
  · rename_i hrev
    have : cs = [] := List.reverse_eq_nil_iff.1 hrev
    subst this
    simp [exprPay]
  · rename_i c cs' hrev
    rw [foldl_cond_pay, cond_toExpr_pay]
    rw [hrev] at h1 h2
    simp only [List.foldr_cons] at h1 h2
    omega

theorem policy_pay (p : Policy) :
    exprPay p.toExpr =
      max (exprPay p.principalScope.toExpr)
        (max (exprPay p.actionScope.toExpr)
          (max (exprPay p.resourceScope.toExpr) (condPay p.condition))) := by
  simp only [Policy.toExpr, exprPay, conditions_pay]

theorem policy_pay_le_of {p q : Policy} (hP : q.principalScope = p.principalScope)
    (hA : q.actionScope = p.actionScope) (hR : q.resourceScope = p.resourceScope)
    (hc : condPay q.condition ≤ condPay p.condition) :
    exprPay q.toExpr ≤ exprPay p.toExpr := by
  rw [policy_pay, policy_pay, hP, hA, hR]
  omega

theorem condPay_map_le {f : Condition → Condition} :
    ∀ {cs : Conditions}, (∀ c ∈ cs, exprPay (f c).body ≤ exprPay c.body) →
      condPay (cs.map f) ≤ condPay cs
  | [], _ => by simp [condPay]
  | c :: cs, h => by
    have := h c (by simp)
    have := condPay_map_le (cs := cs) fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    simp only [condPay, List.map_cons, List.foldr_cons] at this ⊢
    omega

theorem dedupConds_pay_le : ∀ (seen : List Expr) (cs : Conditions),
    condPay (dedupConds seen cs) ≤ condPay cs
  | _, [] => by simp [dedupConds, condPay]
  | seen, c :: cs => by
    have ih := dedupConds_pay_le (condSeen c ++ seen) cs
    have hc : exprPay (dedupCond seen c).body ≤ exprPay c.body := by
      unfold dedupCond
      split
      · exact dedupBody_pay_le seen c.body
      · exact Nat.le_refl _
    simp only [dedupConds, condPay, List.foldr_cons] at ih ⊢
    omega

/-- The payload of `dedupPolicy p` is at most that of `p`. -/
theorem dedupPolicy_pay_le (p : Policy) :
    exprPay (dedupPolicy p).toExpr ≤ exprPay p.toExpr :=
  policy_pay_le_of rfl rfl rfl (dedupConds_pay_le _ _)

theorem rassocPolicy_pay_le (p : Policy) :
    exprPay (rassocPolicy p).toExpr ≤ exprPay p.toExpr :=
  policy_pay_le_of rfl rfl rfl (condPay_map_le fun c _ => rassocBody_pay_le c.body)

theorem splitPolicy_pay_le (k : Nat) (p : Policy) :
    exprPay (splitPolicy k p).toExpr ≤ exprPay p.toExpr := by
  unfold splitPolicy
  split
  · rename_i c cs hc
    refine policy_pay_le_of rfl rfl rfl ?_
    rw [hc]
    have := rassocAt_pay_le k c.body
    simp only [condPay, List.foldr_cons]
    omega
  · exact Nat.le_refl _

/-- The payload of the policy that `Normalize.normMerged p m` returns is at most that of
    `p`. -/
theorem normMerged_pay_le (p : Policy) (m : Merged.MTypedExpr) :
    exprPay (normMerged p m).1.toExpr ≤ exprPay p.toExpr := by
  unfold normMerged normMergedShare
  dsimp only
  split
  · exact rassocPolicy_pay_le p
  · exact Nat.le_trans (splitPolicy_pay_le _ _) (rassocPolicy_pay_le p)

theorem retypeWith_pay_le (envs : List TypeEnv) (a : Policy × Merged.MTypedExpr) :
    exprPay (retypeWith envs a).1.toExpr ≤ exprPay a.1.toExpr := by
  unfold retypeWith
  split
  · exact Nat.le_refl _
  · split
    · exact dedupPolicy_pay_le a.1
    · exact Nat.le_refl _

/-- The payload of the policy that the level 0 steps of the full path
    (`Steps.fullPolicy envs a`) return is at most that of the policy `a.1`. -/
theorem fullPolicy_pay_le (envs : List TypeEnv) (a : Policy × Merged.MTypedExpr) :
    exprPay (Steps.fullPolicy envs a).1.toExpr ≤ exprPay a.1.toExpr := by
  unfold Steps.fullPolicy
  exact Nat.le_trans (normMerged_pay_le _ _) (retypeWith_pay_le envs a)


end SzP
end CedarcProofs
