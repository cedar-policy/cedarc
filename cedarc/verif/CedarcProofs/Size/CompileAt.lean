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
import CedarcProofs.Size.Defs

/-!
# Atoms and literals of the code of an expression

We bound the instructions and the literal table that the expression compiler `compileAtL`
produces for a merged typing `m`, from index `base`:

* every instruction has atoms at most `mAtomMax m` and jump targets at most `base` plus the
  length of the code (`compileAtL_inv`);
* the literal table grows by at most one literal per instruction, and every new literal has
  atoms at most `mAtomMax m`.

The proof follows the mutual recursion of `compileAtL`, `condAtL`, `bindThenL` and `nodeL`, as
`compileAtL_length` (`spec/CedarcSpec/Thm/Compiler/Size.lean`) does.
-/

open Cedar.Spec Cedar.Data
open Cedarx
open Cedarc Cedarc.Compiler Cedarc.Merged
open Cedarc.Compiler (SCtx shift lookupS)

namespace CedarcProofs.SzA

/-! ### Invariants -/

/-- States that the atoms of the instruction `i` are at most `A` and its jump targets at most
    `N`. -/
def InsOk (A N : Nat) (i : Instr) : Prop := instrAtomMax i ≤ A ∧ ∀ t ∈ instrTargets i, t ≤ N

theorem InsOk.mono {A N A' N' : Nat} {i : Instr} (h : InsOk A N i) (hA : A ≤ A') (hN : N ≤ N') :
    InsOk A' N' i :=
  ⟨Nat.le_trans h.1 hA, fun t ht => Nat.le_trans (h.2 t ht) hN⟩

/-- States that an instruction slot of jumping code satisfies `InsOk A N`; a hole is always
    allowed. -/
def SlotOk (A N : Nat) : Slot → Prop
  | .ins i => InsOk A N i
  | _ => True

theorem SlotOk.mono {A N A' N' : Nat} {s : Slot} (h : SlotOk A N s) (hA : A ≤ A') (hN : N ≤ N') :
    SlotOk A' N' s := by
  cases s with
  | ins i => exact InsOk.mono h hA hN
  | jf | jt => trivial

/-- States that the literal table `lits'` extends `lits` by at most `n` literals, and that every
    literal of `lits'` is a literal of `lits` or has atoms at most `A`. -/
def LitsOk (A : Nat) (lits lits' : Array Lit) (n : Nat) : Prop :=
  lits'.size ≤ lits.size + n ∧ ∀ l ∈ lits'.toList, l ∈ lits.toList ∨ litAtomMax l ≤ A

theorem LitsOk.refl (A : Nat) (lits : Array Lit) (n : Nat) : LitsOk A lits lits n :=
  ⟨by omega, fun _ h => .inl h⟩

theorem LitsOk.mono {A A' : Nat} {lits lits' : Array Lit} {n n' : Nat} (h : LitsOk A lits lits' n)
    (hA : A ≤ A') (hn : n ≤ n') : LitsOk A' lits lits' n' :=
  ⟨by have := h.1; omega, fun l hl => (h.2 l hl).imp id (fun h => Nat.le_trans h hA)⟩

theorem LitsOk.trans {A : Nat} {l₁ l₂ l₃ : Array Lit} {n m : Nat} (h₁ : LitsOk A l₁ l₂ n)
    (h₂ : LitsOk A l₂ l₃ m) : LitsOk A l₁ l₃ (n + m) := by
  refine ⟨by have := h₁.1; have := h₂.1; omega, fun l hl => ?_⟩
  rcases h₂.2 l hl with h | h
  · exact h₁.2 l h
  · exact .inr h

theorem internLitL_inv (lits : Array Lit) (l : Lit) :
    (internLitL lits l).1.size ≤ lits.size + 1 ∧
      ∀ x ∈ (internLitL lits l).1.toList, x ∈ lits.toList ∨ x = l := by
  unfold internLitL Compiler.internLit
  split
  · exact ⟨by simp, fun x h => .inl h⟩
  · refine ⟨by simp, fun x h => ?_⟩
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
    exact h

theorem internLitL_litsOk {A : Nat} (lits : Array Lit) (l : Lit) (h : litAtomMax l ≤ A) :
    LitsOk A lits (internLitL lits l).1 1 := by
  obtain ⟨h₁, h₂⟩ := internLitL_inv lits l
  refine ⟨h₁, fun x hx => ?_⟩
  rcases h₂ x hx with h' | rfl
  · exact .inl h'
  · exact .inr h

/-! ### Atoms of merged typings -/

theorem untypedList_length : ∀ xs : List MTypedExpr, (MTypedExpr.untypedList xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [MTypedExpr.untypedList, untypedList_length xs]

theorem untypedRec_length :
    ∀ axs : List (Attr × MTypedExpr), (MTypedExpr.untypedRec axs).length = axs.length
  | [] => rfl
  | (_, _) :: axs => by simp [MTypedExpr.untypedRec, untypedRec_length axs]

theorem mem_untypedList {x : MTypedExpr} : ∀ {xs : List MTypedExpr}, x ∈ xs →
    MTypedExpr.untyped x ∈ MTypedExpr.untypedList xs
  | y :: ys, h => by
    simp only [MTypedExpr.untypedList, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (mem_untypedList h)

theorem mem_untypedRec {k : Attr} {x : MTypedExpr} : ∀ {axs : List (Attr × MTypedExpr)},
    (k, x) ∈ axs → (k, MTypedExpr.untyped x) ∈ MTypedExpr.untypedRec axs
  | (k', y) :: ys, h => by
    simp only [MTypedExpr.untypedRec, List.mem_cons] at h ⊢
    rcases h with h | h
    · cases h; exact .inl rfl
    · exact .inr (mem_untypedRec h)

theorem mAtomMax_set {xs : List MTypedExpr} {anns : List Ann} :
    xs.length ≤ mAtomMax (.set xs anns) ∧ ∀ x ∈ xs, mAtomMax x ≤ mAtomMax (.set xs anns) := by
  have h := exprAtomMax_set (MTypedExpr.untypedList xs)
  simp only [mAtomMax, MTypedExpr.untyped]
  rw [untypedList_length] at h
  exact ⟨h.1, fun x hx => h.2 _ (mem_untypedList hx)⟩

theorem mAtomMax_call {f : ExtFun} {xs : List MTypedExpr} {anns : List Ann} :
    callAtom f ≤ mAtomMax (.call f xs anns) ∧ xs.length ≤ mAtomMax (.call f xs anns) ∧
      ∀ x ∈ xs, mAtomMax x ≤ mAtomMax (.call f xs anns) := by
  have h := exprAtomMax_call f (MTypedExpr.untypedList xs)
  simp only [mAtomMax, MTypedExpr.untyped]
  rw [untypedList_length] at h
  exact ⟨h.1, h.2.1, fun x hx => h.2.2 _ (mem_untypedList hx)⟩

theorem mAtomMax_record {axs : List (Attr × MTypedExpr)} {anns : List Ann} :
    axs.length ≤ mAtomMax (.record axs anns) ∧
      ∀ k x, (k, x) ∈ axs →
        strAtom k ≤ mAtomMax (.record axs anns) ∧ mAtomMax x ≤ mAtomMax (.record axs anns) := by
  have h := exprAtomMax_record (MTypedExpr.untypedRec axs)
  simp only [mAtomMax, MTypedExpr.untyped]
  rw [untypedRec_length] at h
  exact ⟨h.1, fun k x hx => h.2 k _ (mem_untypedRec hx)⟩

/-- For every node `s` of the leftmost path of `m`, `mAtomMax s ≤ mAtomMax m`. -/
theorem leftPath_atoms : ∀ {m s : MTypedExpr}, s ∈ leftPath m → mAtomMax s ≤ mAtomMax m
  | .ite a _ _ _, s, h | .and a _ _, s, h | .or a _ _, s, h | .unaryApp _ a _, s, h
  | .binaryApp _ a _ _, s, h | .getAttr a _ _, s, h | .hasAttr a _ _, s, h
  | .extHasAttr a _ _ _, s, h | .set (a :: _) _, s, h | .call _ (a :: _) _, s, h
  | .record ((_, a) :: _) _, s, h => by
    simp only [leftPath, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [mAtomMax, MTypedExpr.untyped, MTypedExpr.untypedList, MTypedExpr.untypedRec,
        exprAtomMax, exprsAtomMax, attrsAtomMax]
      omega
    · refine Nat.le_trans (leftPath_atoms h) ?_
      simp only [mAtomMax, MTypedExpr.untyped, MTypedExpr.untypedList, MTypedExpr.untypedRec,
        exprAtomMax, exprsAtomMax, attrsAtomMax]
      omega
  | .lit _ _, s, h | .var _ _, s, h | .set [] _, s, h | .call _ [] _, s, h | .record [] _, s, h => by
    simp [leftPath] at h

/-! ### Jumping code -/

theorem fill_ok {A N l : Nat} (hl : l ≤ N) : ∀ {xs : List Slot}, (∀ s ∈ xs, SlotOk A N s) →
    ∀ i ∈ fill l xs, InsOk A N i
  | [], _, i, hi => by simp [fill] at hi
  | x :: xs, hx, i, hi => by
    have ih := fill_ok hl (xs := xs) (fun s hs => hx s (List.mem_cons_of_mem _ hs))
    cases x with
    | ins j =>
      simp only [fill, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact hx _ (List.mem_cons_self ..)
      · exact ih i hi
    | jf =>
      simp only [fill, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact ⟨by simp [instrAtomMax], fun t ht => by simp [instrTargets] at ht; omega⟩
      · exact ih i hi
    | jt =>
      simp only [fill, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact ⟨by simp [instrAtomMax], fun t ht => by simp [instrTargets] at ht; omega⟩
      · exact ih i hi

theorem ins_ok {A N : Nat} {xs : List Instr} (h : ∀ i ∈ xs, InsOk A N i) :
    ∀ s ∈ xs.map Slot.ins, SlotOk A N s := by
  intro s hs
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
  exact h i hi

theorem condLeaf_ok {A N : Nat} {mi : List Instr} {on : Bool} (h : ∀ i ∈ mi, InsOk A N i) :
    ∀ s ∈ condLeaf mi on, SlotOk A N s := by
  intro s hs
  simp only [condLeaf, List.mem_append, List.mem_singleton] at hs
  rcases hs with hs | rfl
  · exact ins_ok h s hs
  · cases on <;> trivial

/-- An instruction with no atoms and no jump targets. -/
theorem insOk_zero {A N : Nat} {i : Instr} (ha : instrAtomMax i = 0) (ht : instrTargets i = []) :
    InsOk A N i :=
  ⟨by omega, fun t h => by simp [ht] at h⟩

theorem compileListL_inv_of {A : Nat} :
    ∀ {xs : List MTypedExpr} {base : Nat} {lits : Array Lit} {ctx : SCtx}
      {bodies : List (List Instr)} {base' : Nat} {lits' : Array Lit},
      (∀ x ∈ xs, ∀ (lits : Array Lit) base (ctx : SCtx) lits' (code : List Instr),
        compileAtL lits base x ctx = .ok (lits', code) →
          (∀ i ∈ code, InsOk A (base + code.length) i) ∧ LitsOk A lits lits' code.length) →
      compileListL xs base lits ctx = .ok (bodies, base', lits') →
      (∀ i ∈ bodies.flatten, InsOk A (base + bodies.flatten.length) i) ∧
        LitsOk A lits lits' bodies.flatten.length
  | [], base, lits, ctx, bodies, base', lits', _, h => by
    rw [compileListL_nil] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨by simp, LitsOk.refl _ _ _⟩
  | x :: xs, base, lits, ctx, bodies, base', lits', hx, h => by
    obtain ⟨l₁, b, h₁, bs, h₂, rfl⟩ := compileListL_cons_ok.1 h
    obtain ⟨p₁, q₁⟩ := hx x (by simp) _ _ _ _ _ h₁
    obtain ⟨p₂, q₂⟩ := compileListL_inv_of (fun y hy => hx y (by simp [hy])) h₂
    simp only [List.flatten_cons, List.length_append, List.mem_append]
    refine ⟨fun i hi => ?_, q₁.trans q₂⟩
    rcases hi with hi | hi
    · exact (p₁ i hi).mono (Nat.le_refl _) (by omega)
    · exact (p₂ i hi).mono (Nat.le_refl _) (by omega)

theorem extOps_ok {A N : Nat} {f : ExtFun} {n : Nat} {ops : List Instr}
    (h : extOps f n = some ops) (hn : n ≤ A) : ∀ i ∈ ops, InsOk A N i := by
  cases f <;> simp only [extOps, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [List.mem_singleton, forall_eq] <;>
    exact ⟨by first | (simp [instrAtomMax]; done) | (simp [instrAtomMax]; omega),
      fun t ht => by simp [instrTargets] at ht⟩

/-! ### The code of an expression -/

mutual

/-- For every successful compilation `compileAtL lits base m ctx = .ok (lits', code)`, every
    instruction of `code` has atoms at most `mAtomMax m` and jump targets at most
    `base + code.length`, and `lits'` extends `lits` by at most `code.length` literals, each with
    atoms at most `mAtomMax m`. -/
theorem compileAtL_inv :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit}
      {code : List Instr},
      compileAtL lits base m ctx = .ok (lits', code) →
      (∀ i ∈ code, InsOk (mAtomMax m) (base + code.length) i) ∧
        LitsOk (mAtomMax m) lits lits' code.length
  | m, lits, base, ctx, lits', code, h => by
    by_cases hd : m.deadEverywhere = true
    · rw [compileAtL_dead hd] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp only [List.mem_singleton, forall_eq]; exact insOk_zero rfl rfl,
        LitsOk.refl _ _ _⟩
    replace hd : m.deadEverywhere = false := by simpa using hd
    cases hf : Compiler.foldB m with
    | some b =>
      rw [compileAtL_fold hd hf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp only [List.mem_singleton, forall_eq]; exact insOk_zero rfl rfl,
        LitsOk.refl _ _ _⟩
    | none =>
    cases hl : lookupS ctx (MTypedExpr.untyped m) with
    | some k =>
      rw [compileAtL_hit hd hf hl] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp only [List.mem_singleton, forall_eq]; exact insOk_zero rfl rfl,
        LitsOk.refl _ _ _⟩
    | none =>
      rw [compileAtL_miss hd hf hl] at h
      exact bindThenL_inv (fun s hs => leftPath_lt (candsL_sub hs))
        (fun s hs => leftPath_atoms (candsL_sub hs)) h
  termination_by m => (sizeOf m, 2, 0)

/-- For every successful jumping code `condAtL lits base m ctx on = .ok (lits', code)`, every
    instruction slot of `code` has atoms at most `mAtomMax m` and jump targets at most
    `base + code.length`, and `lits'` extends `lits` by at most `code.length` literals, each with
    atoms at most `mAtomMax m`. -/
theorem condAtL_inv :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {on : Bool}
      {lits' : Array Lit} {code : List Slot},
      condAtL lits base m ctx on = .ok (lits', code) →
      (∀ s ∈ code, SlotOk (mAtomMax m) (base + code.length) s) ∧
        LitsOk (mAtomMax m) lits lits' code.length
  | m, lits, base, ctx, on, lits', code, h => by
    match m, h with
    | .and a b anns, h =>
      have ha : mAtomMax a ≤ mAtomMax (.and a b anns) := by
        simp only [mAtomMax, MTypedExpr.untyped, exprAtomMax]; omega
      have hb : mAtomMax b ≤ mAtomMax (.and a b anns) := by
        simp only [mAtomMax, MTypedExpr.untyped, exprAtomMax]; omega
      rcases condAtL_and_ok.1 h with ⟨_, _, _, h₁, _, h₂, rfl⟩ | ⟨-, _, h₁, rfl⟩
      · obtain ⟨p₁, q₁⟩ := condAtL_inv h₁
        obtain ⟨p₂, q₂⟩ := condAtL_inv h₂
        have q := (q₁.mono ha (Nat.le_refl _)).trans (q₂.mono hb (Nat.le_refl _))
        cases on
        · simp only [Bool.false_eq_true, ite_false, List.length_append, List.mem_append]
          refine ⟨fun s hs => ?_, q⟩
          rcases hs with hs | hs
          · exact (p₁ s hs).mono ha (by omega)
          · exact (p₂ s hs).mono hb (by omega)
        · simp only [ite_true, List.length_append, List.length_map, fill_length, List.mem_append]
          refine ⟨fun s hs => ?_, by simpa using q⟩
          rcases hs with hs | hs
          · refine ins_ok (fill_ok (N := base + (List.length _ + List.length _)) (by omega)
              (fun s hs => (p₁ s hs).mono ha (by omega))) s hs
          · exact (p₂ s hs).mono hb (by omega)
      · obtain ⟨p, q⟩ := compileAtL_inv h₁
        simp only [condLeaf_length]
        exact ⟨condLeaf_ok (fun i hi => (p i hi).mono (Nat.le_refl _) (by omega)),
          q.mono (Nat.le_refl _) (by omega)⟩
    | .or a b anns, h =>
      have ha : mAtomMax a ≤ mAtomMax (.or a b anns) := by
        simp only [mAtomMax, MTypedExpr.untyped, exprAtomMax]; omega
      have hb : mAtomMax b ≤ mAtomMax (.or a b anns) := by
        simp only [mAtomMax, MTypedExpr.untyped, exprAtomMax]; omega
      rcases condAtL_or_ok.1 h with ⟨_, _, _, h₁, _, h₂, rfl⟩ | ⟨-, _, h₁, rfl⟩
      · obtain ⟨p₁, q₁⟩ := condAtL_inv h₁
        obtain ⟨p₂, q₂⟩ := condAtL_inv h₂
        have q := (q₁.mono ha (Nat.le_refl _)).trans (q₂.mono hb (Nat.le_refl _))
        cases on
        · simp only [Bool.false_eq_true, ite_false, List.length_append, List.length_map,
            fill_length, List.mem_append]
          refine ⟨fun s hs => ?_, by simpa using q⟩
          rcases hs with hs | hs
          · refine ins_ok (fill_ok (N := base + (List.length _ + List.length _)) (by omega)
              (fun s hs => (p₁ s hs).mono ha (by omega))) s hs
          · exact (p₂ s hs).mono hb (by omega)
        · simp only [ite_true, List.length_append, List.mem_append]
          refine ⟨fun s hs => ?_, q⟩
          rcases hs with hs | hs
          · exact (p₁ s hs).mono ha (by omega)
          · exact (p₂ s hs).mono hb (by omega)
      · obtain ⟨p, q⟩ := compileAtL_inv h₁
        simp only [condLeaf_length]
        exact ⟨condLeaf_ok (fun i hi => (p i hi).mono (Nat.le_refl _) (by omega)),
          q.mono (Nat.le_refl _) (by omega)⟩
    | .lit _ _, h | .var _ _, h | .ite _ _ _ _, h | .unaryApp _ _ _, h | .binaryApp _ _ _ _, h
    | .getAttr _ _ _, h | .hasAttr _ _ _, h | .extHasAttr _ _ _ _, h | .set _ _, h
    | .record _ _, h | .call _ _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := (condAtL_leaf_ok (fun _ _ _ => ⟨by simp, by simp⟩)).1 h
      obtain ⟨p, q⟩ := compileAtL_inv h₁
      simp only [condLeaf_length]
      exact ⟨condLeaf_ok (fun i hi => (p i hi).mono (Nat.le_refl _) (by omega)),
        q.mono (Nat.le_refl _) (by omega)⟩
  termination_by m => (sizeOf m, 4, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; simp; omega)

/-- `bindThenL_inv` is `compileAtL_inv` for the shared nodes `cs` of `m` followed by the node. -/
theorem bindThenL_inv :
    ∀ {cs : List MTypedExpr} {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx}
      {lits' : Array Lit} {code : List Instr}, (∀ s ∈ cs, sizeOf s < sizeOf m) →
      (∀ s ∈ cs, mAtomMax s ≤ mAtomMax m) →
      bindThenL cs lits base m ctx = .ok (lits', code) →
      (∀ i ∈ code, InsOk (mAtomMax m) (base + code.length) i) ∧
        LitsOk (mAtomMax m) lits lits' code.length
  | [], m, lits, base, ctx, lits', code, _, _, h => by
    rw [bindThenL_nil] at h
    exact nodeL_inv h
  | s :: ss, m, lits, base, ctx, lits', code, hcs, hat, h => by
    obtain ⟨_, si, h₁, ri, h₂, rfl⟩ := bindThenL_cons_ok.1 h
    have hs := hat s (by simp)
    obtain ⟨p₁, q₁⟩ := compileAtL_inv h₁
    obtain ⟨p₂, q₂⟩ := bindThenL_inv (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
      (fun x hx => hat x (List.mem_cons_of_mem _ hx)) h₂
    simp only [List.length_append, List.length_cons, List.length_nil, List.mem_append,
      List.mem_singleton]
    refine ⟨fun i hi => ?_, ((q₁.mono hs (Nat.le_refl _)).trans q₂).mono (Nat.le_refl _)
      (by omega)⟩
    rcases hi with (hi | hi) | rfl
    · exact (p₁ i hi).mono hs (by omega)
    · exact (p₂ i hi).mono (Nat.le_refl _) (by omega)
    · exact insOk_zero rfl rfl
  termination_by cs m => (sizeOf m, 1, cs.length)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; exact hcs s (by simp))
      | (apply Prod.Lex.right; apply Prod.Lex.right; simp)

/-- `nodeL_inv` is `compileAtL_inv` for the node itself (`nodeL`). -/
theorem nodeL_inv :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit}
      {code : List Instr}, nodeL lits base m ctx = .ok (lits', code) →
      (∀ i ∈ code, InsOk (mAtomMax m) (base + code.length) i) ∧
        LitsOk (mAtomMax m) lits lits' code.length
  | m, lits, base, ctx, lits', code, h => by
    match m, h with
    | .lit (.bool _) _, h =>
      rw [nodeL_lit_bool] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp only [List.mem_singleton, forall_eq]; exact insOk_zero rfl rfl,
        LitsOk.refl _ _ _⟩
    | .lit (.int _) _, h =>
      rw [nodeL_lit_int] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp only [List.mem_singleton, forall_eq]; exact insOk_zero rfl rfl,
        LitsOk.refl _ _ _⟩
    | .lit (.string s) _, h =>
      rw [nodeL_lit_string] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp only [List.mem_singleton, forall_eq]; exact insOk_zero rfl rfl, ?_⟩
      exact internLitL_litsOk lits _
        (by simp [litAtomMax, mAtomMax, MTypedExpr.untyped, exprAtomMax, primAtom])
    | .lit (.entityUID u) _, h =>
      rw [nodeL_lit_entityUID] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp only [List.mem_singleton, forall_eq]; exact insOk_zero rfl rfl, ?_⟩
      exact internLitL_litsOk lits _
        (by simp [litAtomMax, mAtomMax, MTypedExpr.untyped, exprAtomMax, primAtom])
    | .var _ _, h =>
      rw [nodeL_var] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp only [List.mem_singleton, forall_eq]; exact insOk_zero rfl rfl,
        LitsOk.refl _ _ _⟩
    | .ite a b d anns, h =>
      have hm : mAtomMax a ≤ mAtomMax (.ite a b d anns) ∧ mAtomMax b ≤ mAtomMax (.ite a b d anns) ∧
          mAtomMax d ≤ mAtomMax (.ite a b d anns) := by
        simp only [mAtomMax, MTypedExpr.untyped, exprAtomMax]; omega
      rcases nodeL_ite_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₂⟩ | ⟨-, -, _, _, h₁, _, _, h₂, _, h₃, rfl⟩
      · obtain ⟨p, q⟩ := compileAtL_inv h₂
        exact ⟨fun i hi => (p i hi).mono hm.2.1 (Nat.le_refl _), q.mono hm.2.1 (Nat.le_refl _)⟩
      · obtain ⟨p, q⟩ := compileAtL_inv h₂
        exact ⟨fun i hi => (p i hi).mono hm.2.2 (Nat.le_refl _), q.mono hm.2.2 (Nat.le_refl _)⟩
      · obtain ⟨p₁, q₁⟩ := condAtL_inv h₁
        obtain ⟨p₂, q₂⟩ := compileAtL_inv h₂
        obtain ⟨p₃, q₃⟩ := compileAtL_inv h₃
        simp only [List.length_append, fill_length, List.length_cons, List.length_nil,
          List.mem_append, List.mem_singleton]
        refine ⟨fun i hi => ?_, (((q₁.mono hm.1 (Nat.le_refl _)).trans
          (q₂.mono hm.2.1 (Nat.le_refl _))).trans (q₃.mono hm.2.2 (Nat.le_refl _))).mono
          (Nat.le_refl _) (by omega)⟩
        rcases hi with ((hi | hi) | rfl) | hi
        · exact fill_ok (N := base + _) (by omega)
            (fun s hs => (p₁ s hs).mono hm.1 (by omega)) i hi
        · exact (p₂ i hi).mono hm.2.1 (by omega)
        · exact ⟨by simp [instrAtomMax], fun t ht => by simp [instrTargets] at ht; omega⟩
        · exact (p₃ i hi).mono hm.2.2 (by omega)
    | .and a b anns, h =>
      have ha : mAtomMax a ≤ mAtomMax (.and a b anns) := by
        simp only [mAtomMax, MTypedExpr.untyped, exprAtomMax]; omega
      have hb : mAtomMax b ≤ mAtomMax (.and a b anns) := by
        simp only [mAtomMax, MTypedExpr.untyped, exprAtomMax]; omega
      rcases nodeL_and_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · obtain ⟨p, q⟩ := compileAtL_inv h₂
        exact ⟨fun i hi => (p i hi).mono hb (Nat.le_refl _), q.mono hb (Nat.le_refl _)⟩
      · obtain ⟨p, q⟩ := compileAtL_inv h₁
        exact ⟨fun i hi => (p i hi).mono ha (Nat.le_refl _), q.mono ha (Nat.le_refl _)⟩
      · obtain ⟨p₁, q₁⟩ := condAtL_inv h₁
        obtain ⟨p₂, q₂⟩ := compileAtL_inv h₂
        simp only [List.length_append, fill_length, List.length_cons, List.length_nil,
          List.mem_append, List.mem_singleton]
        refine ⟨fun i hi => ?_, ((q₁.mono ha (Nat.le_refl _)).trans
          (q₂.mono hb (Nat.le_refl _))).mono (Nat.le_refl _) (by omega)⟩
        rcases hi with ((hi | hi) | rfl) | rfl
        · exact fill_ok (N := base + _) (by omega)
            (fun s hs => (p₁ s hs).mono ha (by omega)) i hi
        · exact (p₂ i hi).mono hb (by omega)
        · exact ⟨by simp [instrAtomMax], fun t ht => by simp [instrTargets] at ht; omega⟩
        · exact insOk_zero rfl rfl
    | .or a b anns, h =>
      have ha : mAtomMax a ≤ mAtomMax (.or a b anns) := by
        simp only [mAtomMax, MTypedExpr.untyped, exprAtomMax]; omega
      have hb : mAtomMax b ≤ mAtomMax (.or a b anns) := by
        simp only [mAtomMax, MTypedExpr.untyped, exprAtomMax]; omega
      rcases nodeL_or_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · obtain ⟨p, q⟩ := compileAtL_inv h₂
        exact ⟨fun i hi => (p i hi).mono hb (Nat.le_refl _), q.mono hb (Nat.le_refl _)⟩
      · obtain ⟨p, q⟩ := compileAtL_inv h₁
        exact ⟨fun i hi => (p i hi).mono ha (Nat.le_refl _), q.mono ha (Nat.le_refl _)⟩
      · obtain ⟨p₁, q₁⟩ := condAtL_inv h₁
        obtain ⟨p₂, q₂⟩ := compileAtL_inv h₂
        simp only [List.length_append, fill_length, List.length_cons, List.length_nil,
          List.mem_append, List.mem_singleton]
        refine ⟨fun i hi => ?_, ((q₁.mono ha (Nat.le_refl _)).trans
          (q₂.mono hb (Nat.le_refl _))).mono (Nat.le_refl _) (by omega)⟩
        rcases hi with ((hi | hi) | rfl) | rfl
        · exact fill_ok (N := base + _) (by omega)
            (fun s hs => (p₁ s hs).mono ha (by omega)) i hi
        · exact (p₂ i hi).mono hb (by omega)
        · exact ⟨by simp [instrAtomMax], fun t ht => by simp [instrTargets] at ht; omega⟩
        · exact insOk_zero rfl rfl
    | .unaryApp op e anns, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_unaryApp_ok.1 h
      have he := exprAtomMax_unaryApp op (MTypedExpr.untyped e)
      obtain ⟨p, q⟩ := compileAtL_inv h₁
      simp only [mAtomMax, MTypedExpr.untyped] at p q ⊢
      simp only [List.length_append, List.length_singleton, List.mem_append, List.mem_singleton]
      refine ⟨fun i hi => ?_, q.mono he.2 (by omega)⟩
      rcases hi with hi | rfl
      · exact (p i hi).mono he.2 (by omega)
      · refine ⟨?_, fun t ht => ?_⟩
        · cases op <;> simp [unaryOp, instrAtomMax, unaryAtom] at he ⊢ <;> omega
        · cases op <;> simp [unaryOp, instrTargets] at ht
    | .binaryApp op a b anns, h =>
      obtain ⟨_, _, h₁, _, h₂, rfl⟩ := nodeL_binaryApp_ok.1 h
      have he := exprAtomMax_binaryApp op (MTypedExpr.untyped a) (MTypedExpr.untyped b)
      obtain ⟨p₁, q₁⟩ := compileAtL_inv h₁
      obtain ⟨p₂, q₂⟩ := compileAtL_inv h₂
      simp only [mAtomMax, MTypedExpr.untyped] at p₁ q₁ p₂ q₂ ⊢
      simp only [List.length_append, List.length_singleton, List.mem_append, List.mem_singleton]
      refine ⟨fun i hi => ?_, ((q₁.mono he.1 (Nat.le_refl _)).trans
        (q₂.mono he.2 (Nat.le_refl _))).mono (Nat.le_refl _) (by omega)⟩
      rcases hi with (hi | hi) | rfl
      · exact (p₁ i hi).mono he.1 (by omega)
      · exact (p₂ i hi).mono he.2 (by omega)
      · exact insOk_zero (by cases op <;> rfl) (by cases op <;> rfl)
    | .getAttr e a anns, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_getAttr_ok.1 h
      have he := exprAtomMax_getAttr (MTypedExpr.untyped e) a
      obtain ⟨p, q⟩ := compileAtL_inv h₁
      simp only [mAtomMax, MTypedExpr.untyped] at p q ⊢
      simp only [List.length_append, List.length_singleton, List.mem_append, List.mem_singleton]
      refine ⟨fun i hi => ?_, q.mono he.2 (by omega)⟩
      rcases hi with hi | rfl
      · exact (p i hi).mono he.2 (by omega)
      · exact ⟨by simpa [instrAtomMax] using he.1, fun t ht => by simp [instrTargets] at ht⟩
    | .hasAttr e a anns, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_hasAttr_ok.1 h
      have he := exprAtomMax_hasAttr (MTypedExpr.untyped e) a
      obtain ⟨p, q⟩ := compileAtL_inv h₁
      simp only [mAtomMax, MTypedExpr.untyped] at p q ⊢
      simp only [List.length_append, List.length_singleton, List.mem_append, List.mem_singleton]
      refine ⟨fun i hi => ?_, q.mono he.2 (by omega)⟩
      rcases hi with hi | rfl
      · exact (p i hi).mono he.2 (by omega)
      · exact ⟨by simpa [instrAtomMax] using he.1, fun t ht => by simp [instrTargets] at ht⟩
    | .extHasAttr e a ks anns, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_extHasAttr_ok.1 h
      have he := exprAtomMax_extHasAttr (MTypedExpr.untyped e) a ks
      obtain ⟨p, q⟩ := compileAtL_inv h₁
      simp only [mAtomMax, MTypedExpr.untyped] at p q ⊢
      simp only [List.length_append, List.length_singleton, List.mem_append, List.mem_singleton]
      refine ⟨fun i hi => ?_, q.mono he.1 (by omega)⟩
      rcases hi with hi | rfl
      · exact (p i hi).mono he.1 (by omega)
      · refine ⟨?_, fun t ht => by simp [instrTargets] at ht⟩
        have := (foldr_max_le strAtom _ ks).2 he.2.2.2
        simp only [instrAtomMax]; omega
    | .set xs anns, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_set_ok.1 h
      have hm := mAtomMax_set (xs := xs) (anns := anns)
      obtain ⟨p, q⟩ := compileListL_inv_of (A := mAtomMax (.set xs anns))
        (fun x hx _ _ _ _ _ hc => by
          obtain ⟨p, q⟩ := compileAtL_inv hc
          exact ⟨fun i hi => (p i hi).mono (hm.2 x hx) (Nat.le_refl _),
            q.mono (hm.2 x hx) (Nat.le_refl _)⟩) h₁
      simp only [List.length_append, List.length_singleton, List.mem_append, List.mem_singleton]
      refine ⟨fun i hi => ?_, q.mono (Nat.le_refl _) (by omega)⟩
      rcases hi with hi | rfl
      · exact (p i hi).mono (Nat.le_refl _) (by omega)
      · exact ⟨by simpa [instrAtomMax] using hm.1, fun t ht => by simp [instrTargets] at ht⟩
    | .record axs anns, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_record_ok.1 h
      have hm := mAtomMax_record (axs := axs) (anns := anns)
      obtain ⟨p, q⟩ := compileListL_inv_of (A := mAtomMax (.record axs anns))
        (fun x hx _ _ _ _ _ hc => by
          obtain ⟨⟨k, y⟩, hy, rfl⟩ := List.mem_map.1 hx
          obtain ⟨p, q⟩ := compileAtL_inv hc
          exact ⟨fun i hi => (p i hi).mono (hm.2 k y hy).2 (Nat.le_refl _),
            q.mono (hm.2 k y hy).2 (Nat.le_refl _)⟩) h₁
      simp only [List.length_append, List.length_singleton, List.mem_append, List.mem_singleton]
      refine ⟨fun i hi => ?_, q.mono (Nat.le_refl _) (by omega)⟩
      rcases hi with hi | rfl
      · exact (p i hi).mono (Nat.le_refl _) (by omega)
      · refine ⟨?_, fun t ht => by simp [instrTargets] at ht⟩
        have := (foldr_max_le strAtom (mAtomMax (.record axs anns)) (axs.map Prod.fst)).2
          (fun k hk => by
            obtain ⟨⟨k', y⟩, hy, rfl⟩ := List.mem_map.1 hk
            exact (hm.2 k' y hy).1)
        simp only [instrAtomMax, List.length_map]
        have := hm.1
        omega
    | .call xfn args anns, h =>
      have hm := mAtomMax_call (f := xfn) (xs := args) (anns := anns)
      cases hops : extOps xfn args.length with
      | some ops =>
        obtain ⟨_, _, h₁, rfl⟩ := (nodeL_call_ext_ok hops).1 h
        obtain ⟨p, q⟩ := compileListL_inv_of (A := mAtomMax (.call xfn args anns))
          (fun x hx _ _ _ _ _ hc => by
            obtain ⟨p, q⟩ := compileAtL_inv hc
            exact ⟨fun i hi => (p i hi).mono (hm.2.2 x hx) (Nat.le_refl _),
              q.mono (hm.2.2 x hx) (Nat.le_refl _)⟩) h₁
        simp only [List.length_append, List.mem_append]
        refine ⟨fun i hi => ?_, q.mono (Nat.le_refl _) (by omega)⟩
        rcases hi with hi | hi
        · exact (p i hi).mono (Nat.le_refl _) (by omega)
        · exact extOps_ok hops hm.2.1 i hi
      | none =>
        obtain ⟨s, ty', rfl⟩ := nodeL_call_ctor_args hops h
        cases xfn <;> simp only [extOps, reduceCtorEq] at hops <;>
          first
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_decimal_ok.1 h
             exact ⟨by simp only [List.mem_singleton, forall_eq]; exact insOk_zero rfl rfl,
               LitsOk.refl _ _ _⟩)
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_datetime_ok.1 h
             exact ⟨by simp only [List.mem_singleton, forall_eq]; exact insOk_zero rfl rfl,
               LitsOk.refl _ _ _⟩)
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_duration_ok.1 h
             exact ⟨by simp only [List.mem_singleton, forall_eq]; exact insOk_zero rfl rfl,
               LitsOk.refl _ _ _⟩)
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_ip_ok.1 h
             refine ⟨by simp only [List.mem_singleton, forall_eq]; exact insOk_zero rfl rfl, ?_⟩
             exact internLitL_litsOk lits _ (by simpa [litAtomMax, callAtom] using hm.1))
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

end CedarcProofs.SzA
