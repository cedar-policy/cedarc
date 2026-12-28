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
import CedarcProofs.Size.AsmInv

/-!
# Bound of the literal table of the assembler by the literals of the code

The expression compiler and the assembler add a literal to the table only through
`Compiler.internLit`, which pushes the literal only if it is not in the table yet. So the table
has no repeated literal, and every literal of it is a literal of a node of the code: a string or
uid literal of an expression, the address of an `ip` constructor, the uid of an `actionEq` or
one of the uids of a `uidIn` (`asm_lits_sub`). We define the literals `codeLits c` of a code
`c`, a list with one entry per such node.

The proof for expressions follows the mutual recursion of `compileAtL`, `condAtL`, `bindThenL`
and `nodeL`, as `compileAtL_inv` (`Size/CompileAt.lean`) does.
-/

open Cedar.Spec Cedar.Data
open Cedarx
open Cedarc Cedarc.Compiler Cedarc.Merged
open Cedarc.Compiler (SCtx shift lookupS)

namespace CedarcProofs.SzA

/-! ### The literals of an expression and of a code -/

/-- Returns the address literal of the `ip` constructor `xfn` applied to `args`: `[.ip ip]` if
    `xfn` is `ip`, `args` is one string literal and the string parses to `ip`, and `[]`
    otherwise. -/
def ipLits : ExtFun → List MTypedExpr → List Lit
  | .ip, [.lit (.string s) _] =>
    match Ext.IPAddr.ip s with
    | some ip => [.ip ip]
    | none => []
  | _, _ => []

mutual
/-- Returns the literals of the nodes of `m`, one per node: the string and uid literals and the
    addresses of the `ip` constructors. -/
def mlits : MTypedExpr → List Lit
  | .lit (.string s) _ => [.str s]
  | .lit (.entityUID u) _ => [.uid u]
  | .lit _ _ | .var _ _ => []
  | .ite a b c _ => mlits a ++ mlits b ++ mlits c
  | .and a b _ | .or a b _ | .binaryApp _ a b _ => mlits a ++ mlits b
  | .unaryApp _ a _ | .getAttr a _ _ | .hasAttr a _ _ | .extHasAttr a _ _ _ => mlits a
  | .set xs _ => mlitsList xs
  | .record axs _ => mlitsRec axs
  | .call f xs _ => ipLits f xs ++ mlitsList xs

/-- Returns the literals of the expressions of a list. -/
def mlitsList : List MTypedExpr → List Lit
  | [] => []
  | x :: xs => mlits x ++ mlitsList xs

/-- Returns the literals of the values of a record. -/
def mlitsRec : List (Attr × MTypedExpr) → List Lit
  | [] => []
  | (_, x) :: axs => mlits x ++ mlitsRec axs
end

/-- Returns the literals of the code `c`: those of its expressions (`mlits`), the uid of each
    `actionEq` node and the uids of each `uidIn` node. -/
def codeLits : IR.Code → List Lit
  | .expr m => mlits m
  | .actionEq u => [.uid u]
  | .uidIn _ us t e => us.map Lit.uid ++ codeLits t ++ codeLits e
  | .typeIs _ _ t e | .seq t e | .cond t e | .handle t e => codeLits t ++ codeLits e
  | .guard m t => mlits m ++ codeLits t
  | _ => []

theorem ipLits_length (f : ExtFun) (xs : List MTypedExpr) : (ipLits f xs).length ≤ 1 := by
  unfold ipLits
  split
  · split <;> simp
  · simp

mutual
theorem mlits_length : ∀ m : MTypedExpr, (mlits m).length ≤ Compiler.exprNodes m.untyped
  | .lit p _ => by cases p <;> simp [mlits, MTypedExpr.untyped, Compiler.exprNodes]
  | .var _ _ => by simp [mlits, MTypedExpr.untyped, Compiler.exprNodes]
  | .ite a b c _ => by
    have := mlits_length a; have := mlits_length b; have := mlits_length c
    simp only [mlits, MTypedExpr.untyped, Compiler.exprNodes, List.length_append]; omega
  | .and a b _ | .or a b _ | .binaryApp _ a b _ => by
    have := mlits_length a; have := mlits_length b
    simp only [mlits, MTypedExpr.untyped, Compiler.exprNodes, List.length_append]; omega
  | .unaryApp _ a _ | .getAttr a _ _ | .hasAttr a _ _ | .extHasAttr a _ _ _ => by
    have := mlits_length a
    simp only [mlits, MTypedExpr.untyped, Compiler.exprNodes]; omega
  | .set xs _ => by
    have := mlitsList_length xs
    simp only [mlits, MTypedExpr.untyped, Compiler.exprNodes]; omega
  | .record axs _ => by
    have := mlitsRec_length axs
    simp only [mlits, MTypedExpr.untyped, Compiler.exprNodes]; omega
  | .call f xs _ => by
    have := mlitsList_length xs; have := ipLits_length f xs
    simp only [mlits, MTypedExpr.untyped, Compiler.exprNodes, List.length_append]; omega

theorem mlitsList_length : ∀ xs : List MTypedExpr,
    (mlitsList xs).length ≤ Compiler.exprNodesList (MTypedExpr.untypedList xs)
  | [] => by simp [mlitsList, MTypedExpr.untypedList, Compiler.exprNodesList]
  | x :: xs => by
    have := mlits_length x; have := mlitsList_length xs
    simp only [mlitsList, MTypedExpr.untypedList, Compiler.exprNodesList, List.length_append]
    omega

theorem mlitsRec_length : ∀ axs : List (Attr × MTypedExpr),
    (mlitsRec axs).length ≤ Compiler.exprNodesRec (MTypedExpr.untypedRec axs)
  | [] => by simp [mlitsRec, MTypedExpr.untypedRec, Compiler.exprNodesRec]
  | (_, x) :: axs => by
    have := mlits_length x; have := mlitsRec_length axs
    simp only [mlitsRec, MTypedExpr.untypedRec, Compiler.exprNodesRec, List.length_append]
    omega
end

/-! ### Subterms -/

theorem mem_mlitsList {x : MTypedExpr} : ∀ {xs : List MTypedExpr}, x ∈ xs →
    ∀ l ∈ mlits x, l ∈ mlitsList xs
  | y :: ys, h, l, hl => by
    simp only [List.mem_cons] at h
    simp only [mlitsList, List.mem_append]
    rcases h with rfl | h
    · exact .inl hl
    · exact .inr (mem_mlitsList h l hl)

theorem mem_mlitsRec {k : Attr} {x : MTypedExpr} : ∀ {axs : List (Attr × MTypedExpr)},
    (k, x) ∈ axs → ∀ l ∈ mlits x, l ∈ mlitsRec axs
  | (k', y) :: ys, h, l, hl => by
    simp only [List.mem_cons] at h
    simp only [mlitsRec, List.mem_append]
    rcases h with h | h
    · cases h; exact .inl hl
    · exact .inr (mem_mlitsRec h l hl)

/-- For every node `s` of the leftmost path of `m`, every literal of `s` is a literal of `m`. -/
theorem leftPath_lits : ∀ {m s : MTypedExpr}, s ∈ leftPath m → ∀ l ∈ mlits s, l ∈ mlits m
  | .ite a _ _ _, s, h, l, hl | .and a _ _, s, h, l, hl | .or a _ _, s, h, l, hl
  | .unaryApp _ a _, s, h, l, hl
  | .binaryApp _ a _ _, s, h, l, hl | .getAttr a _ _, s, h, l, hl | .hasAttr a _ _, s, h, l, hl
  | .extHasAttr a _ _ _, s, h, l, hl | .set (a :: _) _, s, h, l, hl
  | .call _ (a :: _) _, s, h, l, hl
  | .record ((_, a) :: _) _, s, h, l, hl => by
    simp only [leftPath, List.mem_cons] at h
    rcases h with rfl | h
    · simp [mlits, mlitsList, mlitsRec, hl]
    · have := leftPath_lits h l hl
      simp [mlits, mlitsList, mlitsRec, this]
  | .lit _ _, s, h, _, _ | .var _ _, s, h, _, _ | .set [] _, s, h, _, _
  | .call _ [] _, s, h, _, _ | .record [] _, s, h, _, _ => by
    simp [leftPath] at h

/-! ### The invariant of the literal table -/

/-- States that the literal table `lits'` has no repeated literal if `lits` has none, and that
    every literal of `lits'` is a literal of `lits` or of `S`. -/
def LitsS (S : List Lit) (lits lits' : Array Lit) : Prop :=
  (lits.toList.Nodup → lits'.toList.Nodup) ∧ ∀ l ∈ lits'.toList, l ∈ lits.toList ∨ l ∈ S

theorem LitsS.refl (S : List Lit) (lits : Array Lit) : LitsS S lits lits :=
  ⟨id, fun _ h => .inl h⟩

theorem LitsS.mono {S S' : List Lit} {lits lits' : Array Lit} (h : LitsS S lits lits')
    (hS : ∀ l ∈ S, l ∈ S') : LitsS S' lits lits' :=
  ⟨h.1, fun l hl => (h.2 l hl).imp id (hS l)⟩

theorem LitsS.trans {S : List Lit} {l₁ l₂ l₃ : Array Lit} (h₁ : LitsS S l₁ l₂)
    (h₂ : LitsS S l₂ l₃) : LitsS S l₁ l₃ := by
  refine ⟨fun h => h₂.1 (h₁.1 h), fun l hl => ?_⟩
  rcases h₂.2 l hl with h | h
  · exact h₁.2 l h
  · exact .inr h

theorem internLitL_nodup (lits : Array Lit) (l : Lit) (h : lits.toList.Nodup) :
    (internLitL lits l).1.toList.Nodup := by
  unfold internLitL Compiler.internLit
  split
  · exact h
  · rename_i hn
    simp only [Array.toList_push]
    rw [List.nodup_append]
    refine ⟨h, by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    rintro rfl
    have := List.findIdx?_eq_none_iff.1 hn a ha
    simp at this

theorem internLitL_litsS {S : List Lit} (lits : Array Lit) (l : Lit) (h : l ∈ S) :
    LitsS S lits (internLitL lits l).1 := by
  obtain ⟨-, h₂⟩ := internLitL_inv lits l
  refine ⟨internLitL_nodup lits l, fun x hx => ?_⟩
  rcases h₂ x hx with h' | rfl
  · exact .inl h'
  · exact .inr h

theorem compileListL_litsS_of {S : List Lit} :
    ∀ {xs : List MTypedExpr} {base : Nat} {lits : Array Lit} {ctx : SCtx}
      {bodies : List (List Instr)} {base' : Nat} {lits' : Array Lit},
      (∀ x ∈ xs, ∀ (lits : Array Lit) base (ctx : SCtx) lits' (code : List Instr),
        compileAtL lits base x ctx = .ok (lits', code) → LitsS S lits lits') →
      compileListL xs base lits ctx = .ok (bodies, base', lits') → LitsS S lits lits'
  | [], base, lits, ctx, bodies, base', lits', _, h => by
    rw [compileListL_nil] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact LitsS.refl _ _
  | x :: xs, base, lits, ctx, bodies, base', lits', hx, h => by
    obtain ⟨l₁, b, h₁, bs, h₂, rfl⟩ := compileListL_cons_ok.1 h
    have q₁ := hx x (by simp) _ _ _ _ _ h₁
    have q₂ := compileListL_litsS_of (fun y hy => hx y (by simp [hy])) h₂
    exact q₁.trans q₂

/-! ### The code of an expression -/

mutual

/-- For every successful compilation `compileAtL lits base m ctx = .ok (lits', code)`, the
    table `lits'` has no repeated literal if `lits` has none, and every literal of `lits'` is a
    literal of `lits` or of `m`. -/
theorem compileAtL_litsS :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit}
      {code : List Instr},
      compileAtL lits base m ctx = .ok (lits', code) → LitsS (mlits m) lits lits'
  | m, lits, base, ctx, lits', code, h => by
    by_cases hd : m.deadEverywhere = true
    · rw [compileAtL_dead hd] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact LitsS.refl _ _
    replace hd : m.deadEverywhere = false := by simpa using hd
    cases hf : Compiler.foldB m with
    | some b =>
      rw [compileAtL_fold hd hf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact LitsS.refl _ _
    | none =>
    cases hl : lookupS ctx (MTypedExpr.untyped m) with
    | some k =>
      rw [compileAtL_hit hd hf hl] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact LitsS.refl _ _
    | none =>
      rw [compileAtL_miss hd hf hl] at h
      exact bindThenL_litsS (fun s hs => leftPath_lt (candsL_sub hs))
        (fun s hs => leftPath_lits (candsL_sub hs)) h
  termination_by m => (sizeOf m, 2, 0)

/-- `condAtL_litsS` is `compileAtL_litsS` for the jumping code `condAtL`. -/
theorem condAtL_litsS :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {on : Bool}
      {lits' : Array Lit} {code : List Slot},
      condAtL lits base m ctx on = .ok (lits', code) → LitsS (mlits m) lits lits'
  | m, lits, base, ctx, on, lits', code, h => by
    match m, h with
    | .and a b anns, h =>
      have ha : ∀ l ∈ mlits a, l ∈ mlits (.and a b anns) := fun l hl => by simp [mlits, hl]
      have hb : ∀ l ∈ mlits b, l ∈ mlits (.and a b anns) := fun l hl => by simp [mlits, hl]
      rcases condAtL_and_ok.1 h with ⟨_, _, _, h₁, _, h₂, rfl⟩ | ⟨-, _, h₁, rfl⟩
      · exact ((condAtL_litsS h₁).mono ha).trans ((condAtL_litsS h₂).mono hb)
      · exact compileAtL_litsS h₁
    | .or a b anns, h =>
      have ha : ∀ l ∈ mlits a, l ∈ mlits (.or a b anns) := fun l hl => by simp [mlits, hl]
      have hb : ∀ l ∈ mlits b, l ∈ mlits (.or a b anns) := fun l hl => by simp [mlits, hl]
      rcases condAtL_or_ok.1 h with ⟨_, _, _, h₁, _, h₂, rfl⟩ | ⟨-, _, h₁, rfl⟩
      · exact ((condAtL_litsS h₁).mono ha).trans ((condAtL_litsS h₂).mono hb)
      · exact compileAtL_litsS h₁
    | .lit _ _, h | .var _ _, h | .ite _ _ _ _, h | .unaryApp _ _ _, h | .binaryApp _ _ _ _, h
    | .getAttr _ _ _, h | .hasAttr _ _ _, h | .extHasAttr _ _ _ _, h | .set _ _, h
    | .record _ _, h | .call _ _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := (condAtL_leaf_ok (fun _ _ _ => ⟨by simp, by simp⟩)).1 h
      exact compileAtL_litsS h₁
  termination_by m => (sizeOf m, 4, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; simp; omega)

/-- `bindThenL_litsS` is `compileAtL_litsS` for the shared nodes `cs` of `m` followed by the
    node. -/
theorem bindThenL_litsS :
    ∀ {cs : List MTypedExpr} {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx}
      {lits' : Array Lit} {code : List Instr}, (∀ s ∈ cs, sizeOf s < sizeOf m) →
      (∀ s ∈ cs, ∀ l ∈ mlits s, l ∈ mlits m) →
      bindThenL cs lits base m ctx = .ok (lits', code) → LitsS (mlits m) lits lits'
  | [], m, lits, base, ctx, lits', code, _, _, h => by
    rw [bindThenL_nil] at h
    exact nodeL_litsS h
  | s :: ss, m, lits, base, ctx, lits', code, hcs, hat, h => by
    obtain ⟨_, si, h₁, ri, h₂, rfl⟩ := bindThenL_cons_ok.1 h
    have hs := hat s (by simp)
    have q₁ := compileAtL_litsS h₁
    have q₂ := bindThenL_litsS (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
      (fun x hx => hat x (List.mem_cons_of_mem _ hx)) h₂
    exact (q₁.mono hs).trans q₂
  termination_by cs m => (sizeOf m, 1, cs.length)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; exact hcs s (by simp))
      | (apply Prod.Lex.right; apply Prod.Lex.right; simp)

/-- `nodeL_litsS` is `compileAtL_litsS` for the node itself (`nodeL`). -/
theorem nodeL_litsS :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit}
      {code : List Instr}, nodeL lits base m ctx = .ok (lits', code) → LitsS (mlits m) lits lits'
  | m, lits, base, ctx, lits', code, h => by
    match m, h with
    | .lit (.bool _) _, h =>
      rw [nodeL_lit_bool] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact LitsS.refl _ _
    | .lit (.int _) _, h =>
      rw [nodeL_lit_int] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact LitsS.refl _ _
    | .lit (.string s) _, h =>
      rw [nodeL_lit_string] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact internLitL_litsS lits _ (by simp [mlits])
    | .lit (.entityUID u) _, h =>
      rw [nodeL_lit_entityUID] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact internLitL_litsS lits _ (by simp [mlits])
    | .var _ _, h =>
      rw [nodeL_var] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact LitsS.refl _ _
    | .ite a b d anns, h =>
      have ha : ∀ l ∈ mlits a, l ∈ mlits (.ite a b d anns) := fun l hl => by simp [mlits, hl]
      have hb : ∀ l ∈ mlits b, l ∈ mlits (.ite a b d anns) := fun l hl => by simp [mlits, hl]
      have hd : ∀ l ∈ mlits d, l ∈ mlits (.ite a b d anns) := fun l hl => by simp [mlits, hl]
      rcases nodeL_ite_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₂⟩ | ⟨-, -, _, _, h₁, _, _, h₂, _, h₃, rfl⟩
      · exact (compileAtL_litsS h₂).mono hb
      · exact (compileAtL_litsS h₂).mono hd
      · exact (((condAtL_litsS h₁).mono ha).trans ((compileAtL_litsS h₂).mono hb)).trans
          ((compileAtL_litsS h₃).mono hd)
    | .and a b anns, h =>
      have ha : ∀ l ∈ mlits a, l ∈ mlits (.and a b anns) := fun l hl => by simp [mlits, hl]
      have hb : ∀ l ∈ mlits b, l ∈ mlits (.and a b anns) := fun l hl => by simp [mlits, hl]
      rcases nodeL_and_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · exact (compileAtL_litsS h₂).mono hb
      · exact (compileAtL_litsS h₁).mono ha
      · exact ((condAtL_litsS h₁).mono ha).trans ((compileAtL_litsS h₂).mono hb)
    | .or a b anns, h =>
      have ha : ∀ l ∈ mlits a, l ∈ mlits (.or a b anns) := fun l hl => by simp [mlits, hl]
      have hb : ∀ l ∈ mlits b, l ∈ mlits (.or a b anns) := fun l hl => by simp [mlits, hl]
      rcases nodeL_or_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · exact (compileAtL_litsS h₂).mono hb
      · exact (compileAtL_litsS h₁).mono ha
      · exact ((condAtL_litsS h₁).mono ha).trans ((compileAtL_litsS h₂).mono hb)
    | .unaryApp op e anns, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_unaryApp_ok.1 h
      exact (compileAtL_litsS h₁).mono (fun l hl => by simp [mlits, hl])
    | .binaryApp op a b anns, h =>
      obtain ⟨_, _, h₁, _, h₂, rfl⟩ := nodeL_binaryApp_ok.1 h
      exact ((compileAtL_litsS h₁).mono (fun l hl => by simp [mlits, hl])).trans
        ((compileAtL_litsS h₂).mono (fun l hl => by simp [mlits, hl]))
    | .getAttr e a anns, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_getAttr_ok.1 h
      exact (compileAtL_litsS h₁).mono (fun l hl => by simp [mlits, hl])
    | .hasAttr e a anns, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_hasAttr_ok.1 h
      exact (compileAtL_litsS h₁).mono (fun l hl => by simp [mlits, hl])
    | .extHasAttr e a ks anns, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_extHasAttr_ok.1 h
      exact (compileAtL_litsS h₁).mono (fun l hl => by simp [mlits, hl])
    | .set xs anns, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_set_ok.1 h
      exact compileListL_litsS_of (S := mlits (.set xs anns))
        (fun x hx _ _ _ _ _ hc => (compileAtL_litsS hc).mono (fun l hl => by
          simpa [mlits] using mem_mlitsList hx l hl)) h₁
    | .record axs anns, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_record_ok.1 h
      exact compileListL_litsS_of (S := mlits (.record axs anns))
        (fun x hx _ _ _ _ _ hc => by
          obtain ⟨⟨k, y⟩, hy, rfl⟩ := List.mem_map.1 hx
          exact (compileAtL_litsS hc).mono (fun l hl => by
            simpa [mlits] using mem_mlitsRec hy l hl)) h₁
    | .call xfn args anns, h =>
      cases hops : extOps xfn args.length with
      | some ops =>
        obtain ⟨_, _, h₁, rfl⟩ := (nodeL_call_ext_ok hops).1 h
        exact compileListL_litsS_of (S := mlits (.call xfn args anns))
          (fun x hx _ _ _ _ _ hc => (compileAtL_litsS hc).mono (fun l hl => by
            simp only [mlits, List.mem_append]; exact .inr (mem_mlitsList hx l hl))) h₁
      | none =>
        obtain ⟨s, ty', rfl⟩ := nodeL_call_ctor_args hops h
        cases xfn <;> simp only [extOps, reduceCtorEq] at hops <;>
          first
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_decimal_ok.1 h
             exact LitsS.refl _ _)
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_datetime_ok.1 h
             exact LitsS.refl _ _)
          | (obtain ⟨_, _, rfl, rfl⟩ := nodeL_duration_ok.1 h
             exact LitsS.refl _ _)
          | (obtain ⟨ip, hip, rfl, rfl⟩ := nodeL_ip_ok.1 h
             exact internLitL_litsS lits _ (by simp [mlits, ipLits, hip]))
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

/-! ### The assembler -/

namespace CedarcProofs.SzA

open Cedarc.IR

theorem internUids_litsS {S : List Lit} : ∀ (lits : Array Lit) (us : List EntityUID),
    (∀ u ∈ us, Lit.uid u ∈ S) → LitsS S lits (internUids lits us).1
  | lits, [], _ => by simp [internUids, LitsS.refl]
  | lits, u :: us, hu => by
    simp only [internUids]
    have h₁ := internLitL_litsS (S := S) lits (.uid u) (hu u (List.mem_cons_self ..))
    have h₂ := internUids_litsS (internLitA lits (.uid u)).1 us
      (fun x hx => hu x (List.mem_cons_of_mem _ hx))
    exact h₁.trans h₂

/-- For every successful `asmX lits b c = .ok (lits', tbl, d, body)`, the table `lits'` has no
    repeated literal if `lits` has none, and every literal of `lits'` is a literal of `lits` or
    of `codeLits c`. -/
theorem asmX_litsS :
    ∀ (c : Code) {lits : Array Lit} {b : Nat} {lits' : Array Lit} {tbl : List (Nat × Nat)}
      {d : Nat} {body : List Instr},
      asmX lits b c = .ok (lits', tbl, d, body) → LitsS (codeLits c) lits lits'
  | .expr m, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simpa [codeLits] using compileAtL_litsS (ctx := []) h₁
  | .actionEq u, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact internLitL_litsS lits (.uid u) (by simp [codeLits])
  | .lit _, lits, b, lits', tbl, d, body, h | .pick _, lits, b, lits', tbl, d, body, h
  | .setRes _, lits, b, lits', tbl, d, body, h | .setErr _, lits, b, lits', tbl, d, body, h
  | .halt, lits, b, lits', tbl, d, body, h | .skip, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact LitsS.refl _ _
  | .seq x y, lits, b, lits', tbl, d, body, h | .cond x y, lits, b, lits', tbl, d, body, h
  | .handle x y, lits, b, lits', tbl, d, body, h
  | .typeIs _ _ x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ((asmX_litsS x h₁).mono (fun l hl => by simp [codeLits, hl])).trans
      ((asmX_litsS y h₂).mono (fun l hl => by simp [codeLits, hl]))
  | .guard m t, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, tt, td, tb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ((compileAtL_litsS (ctx := []) h₁).mono (fun l hl => by simp [codeLits, hl])).trans
      ((asmX_litsS t h₂).mono (fun l hl => by simp [codeLits, hl]))
  | .uidIn v us t e, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    have hu := internUids_litsS (S := codeLits (.uidIn v us t e)) lits us
      (fun u hu => by simp [codeLits, hu])
    have r₁ := (asmX_litsS t h₁).mono (S' := codeLits (.uidIn v us t e))
      (fun l hl => by simp [codeLits, hl])
    by_cases hj : (headVar e == some v) = true
    · simp only [hj, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact (hu.trans r₁).trans ((asmX_litsS e h₂).mono (fun l hl => by simp [codeLits, hl]))
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact (hu.trans r₁).trans ((asmX_litsS e h₂).mono (fun l hl => by simp [codeLits, hl]))

/-- For every code `c` with `IR.asm #[] 0 c = .ok (L, code)`, the table `L` has no repeated
    literal and every literal of `L` is a literal of `codeLits c`. -/
theorem asm_lits_sub {c : Code} {L : Array Lit} {code : List Instr}
    (h : IR.asm #[] 0 c = .ok (L, code)) : L.toList.Nodup ∧ ∀ l ∈ L.toList, l ∈ codeLits c := by
  simp only [IR.asm] at h
  obtain ⟨⟨l, tbl, d, body⟩, h₁, h⟩ := except_bind_ok_iff.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  have r := asmX_litsS c h₁
  refine ⟨r.1 (by simp), fun x hx => ?_⟩
  rcases r.2 x hx with h | h
  · simp at h
  · exact h

end CedarcProofs.SzA
