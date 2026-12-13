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

/-
  CedarcSpec.Thm.Compiler.CompileRun — machine-level infrastructure for
  the correctness of `compile` against `InstrSem`.

  * `stepsTo env n s`: run exactly `n` steps (or stop at a halt), and its
    relation to `exec`.
  * `CodeAt prog base code`: `code` sits in `prog` from index `base`.
  * A public view of the compiler (over `Merged.MTypedExpr`). `Compiler.Ctx`, `Compiler.compileAt`,
    `Compiler.internLit`, `Compiler.extOpOf`, `Compiler.unaryInstr` and
    `Compiler.binaryInstr` are not public, so a non-module file cannot name
    them. `compileAtL` and `internLitL` are the same functions with the literal
    table (`Ctx` has the single field `lits`) passed as an `Array Lit`;
    `compileListL` is the list compilation of the `set`/`record`/`call` cases
    written as a structural recursion; `extOps`, `unaryOp`, `binaryOp` are
    exposed copies of the private tables, proved equal to them. Each case of
    `compileAt` on a node that is not dead everywhere has an `_ok` lemma
    (`compileAtL … = .ok (lits', code) ↔ …`), and `compileAtL_dead` covers the
    dead nodes, so the correctness proof never unfolds the well-founded
    definition.
-/
module

public import CedarxSpec.Semantics.InstrSem
public import CedarxSpec.Thm.Semantics.Steps
public import CedarcSpec.Exec.Compiler
import all CedarcSpec.Exec.Compiler
import all CedarcSpec.Exec.MergedTyping
import all CedarxSpec.Semantics.InstrSem
import Cedar.Thm.Data.List.Lemmas

namespace Cedarc.Compiler

open Cedarx Cedarx.InstrSem
open Cedar.Spec Cedar.Validation
open Cedarc.Merged
open Cedarc.Compiler (SCtx shift lookupS)

/-! ### Public view of the compiler -/

/-- `Compiler.internLit` on a literal table. -/
public def internLitL (lits : Array Lit) (l : Lit) : Array Lit × Nat :=
  let r := Compiler.internLit ⟨lits⟩ l
  (r.1.lits, r.2)

/-- `Compiler.compileAt` on a literal table, with the shared values `ctx`. -/
public def compileAtL (lits : Array Lit) (base : Nat) (m : MTypedExpr) (ctx : SCtx := []) :
    CompileM (Array Lit × List Instr) :=
  (fun r => (r.1.lits, r.2)) <$> Compiler.compileAt ⟨lits⟩ base m ctx

/-- `Compiler.condAt` on a literal table: jumping code for `m`, with holes. -/
public def condAtL (lits : Array Lit) (base : Nat) (m : MTypedExpr) (ctx : SCtx) (on : Bool) :
    CompileM (Array Lit × List Compiler.Slot) :=
  (fun r => (r.1.lits, r.2)) <$> Compiler.condAt ⟨lits⟩ base m ctx on

/-- `Compiler.splits`: `condAt` takes the node apart. -/
public def splitsL (ctx : SCtx) (m : MTypedExpr) : Bool := Compiler.splits ctx m

/-- The code of a condition that `condAt` does not take apart: its value code and one
    conditional jump to the target. -/
public def condLeaf (mi : List Instr) (on : Bool) : List Compiler.Slot :=
  mi.map .ins ++ [if on then .jt else .jf]

/-- The nodes of the leftmost path of `m` that `compileAt` shares (`Compiler.cands`). -/
public def candsL (ctx : SCtx) (m : MTypedExpr) : List MTypedExpr :=
  (Compiler.cands ctx m).map (·.1)

/-- `Compiler.bindThen` on a literal table: `let s₁ in … let sₙ in m`. -/
public def bindThenL : List MTypedExpr → Array Lit → Nat → MTypedExpr → SCtx → CompileM (Array Lit × List Instr)
  | [], lits, base, m, ctx => (fun r => (r.1.lits, r.2)) <$> Compiler.compileNode ⟨lits⟩ base m ctx
  | s :: ss, lits, base, m, ctx =>
    match compileAtL lits base s ctx with
    | .error e => .error e
    | .ok (lits₁, si) =>
      match bindThenL ss lits₁ (base + si.length) m ((MTypedExpr.untyped s, 0) :: shift ctx) with
      | .error e => .error e
      | .ok (lits', ri) => .ok (lits', si ++ ri ++ [.nip])

/-- `Compiler.compileNode` on a literal table: the node itself, its children
    compiled with `compileAt`. -/
public def nodeL (lits : Array Lit) (base : Nat) (m : MTypedExpr) (ctx : SCtx) :
    CompileM (Array Lit × List Instr) :=
  (fun r => (r.1.lits, r.2)) <$> Compiler.compileNode ⟨lits⟩ base m ctx

/-- The list compilation of the `set`, `record` and `call` cases: elements
    compiled back to back from `base`, each with the shared values one cell
    deeper than the previous, returning the bodies, the index after the last
    body, and the final literal table. -/
public def compileListL :
    List MTypedExpr → Nat → Array Lit → SCtx → CompileM (List (List Instr) × Nat × Array Lit)
  | [], base, lits, _ => .ok ([], base, lits)
  | x :: xs, base, lits, ctx =>
    match compileAtL lits base x ctx with
    | .error e => .error e
    | .ok (lits₁, b) =>
      match compileListL xs (base + b.length) lits₁ (shift ctx) with
      | .error e => .error e
      | .ok (bs, base', lits') => .ok (b :: bs, base', lits')

/-- Exposed copy of `Compiler.extOpOf` (`extOps_eq`). -/
@[expose] public def extOps : ExtFun → Nat → Option (List Instr)
  | .offset, _             => some [.ext .offset]
  | .durationSince, _      => some [.ext .durationSince]
  | .lessThan, _           => some [.ext .decimalLt]
  | .lessThanOrEqual, _    => some [.ext .decimalLe]
  | .greaterThan, _        => some [.ext .decimalGt]
  | .greaterThanOrEqual, _ => some [.ext .decimalGe]
  | .toMilliseconds, _     => some [.ext .toMilliseconds]
  | .toSeconds, _          => some [.ext .toSeconds]
  | .toMinutes, _          => some [.ext .toMinutes]
  | .toHours, _            => some [.ext .toHours]
  | .toDays, _             => some [.ext .toDays]
  | .toTime, _             => some [.ext .toTime]
  | .toDate, _             => some [.ext .toDate]
  | .isIpv4, _             => some [.ext .isIpv4]
  | .isIpv6, _             => some [.ext .isIpv6]
  | .isLoopback, _         => some [.ext .isLoopback]
  | .isMulticast, _        => some [.ext .isMulticast]
  | .isInRange, n          => some [.ext (.isInRange n)]
  | .decimal, _            => none
  | .datetime, _           => none
  | .duration, _           => none
  | .ip, _                 => none

/-- Exposed copy of `Compiler.unaryInstr` (`unaryOp_eq`). -/
@[expose] public def unaryOp : UnaryOp → Instr
  | .not      => .not
  | .neg      => .neg
  | .isEmpty  => .isEmpty
  | .is ety   => .isType ety
  | .like p   => .like p

/-- Exposed copy of `Compiler.binaryInstr` (`binaryOp_eq`). -/
@[expose] public def binaryOp : BinaryOp → Instr
  | .eq          => .eq
  | .mem         => .mem
  | .hasTag      => .hasTag
  | .getTag      => .getTag
  | .less        => .less
  | .lessEq      => .lessEq
  | .add         => .add
  | .sub         => .sub
  | .mul         => .mul
  | .contains    => .contains
  | .containsAll => .containsAll
  | .containsAny => .containsAny

theorem extOps_eq (f : ExtFun) (n : Nat) : Compiler.extOpOf f n = extOps f n := by
  cases f <;> rfl

theorem unaryOp_eq (op : UnaryOp) : Compiler.unaryInstr op = unaryOp op := by
  cases op <;> rfl

theorem binaryOp_eq (op : BinaryOp) : Compiler.binaryInstr op = binaryOp op := by
  cases op <;> rfl

/-! ### Bridging `Ctx` and `Array Lit` -/

public theorem except_bind_ok_iff {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

public theorem except_map_ok_iff {ε α β : Type} {x : Except ε α} {f : α → β} {b : β} :
    (f <$> x) = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Functor.map, Except.map]

theorem ctx_exists {P : Compiler.Ctx → Prop} : (∃ c, P c) ↔ ∃ l, P ⟨l⟩ :=
  ⟨fun ⟨c, h⟩ => ⟨c.lits, h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩

theorem compileAtL_ok {lits lits' : Array Lit} {base : Nat} {tx : MTypedExpr} {ctx : SCtx}
    {code : List Instr} :
    compileAtL lits base tx ctx = .ok (lits', code) ↔
      Compiler.compileAt ⟨lits⟩ base tx ctx = .ok (⟨lits'⟩, code) := by
  unfold compileAtL
  cases Compiler.compileAt ⟨lits⟩ base tx ctx with
  | error e => simp [Functor.map, Except.map]
  | ok r =>
    obtain ⟨⟨l⟩, is⟩ := r
    simp [Functor.map, Except.map]

theorem compileAt_ok {c c' : Compiler.Ctx} {base : Nat} {tx : MTypedExpr} {ctx : SCtx}
    {code : List Instr} :
    Compiler.compileAt c base tx ctx = .ok (c', code) ↔
      compileAtL c.lits base tx ctx = .ok (c'.lits, code) := by
  rw [compileAtL_ok]

theorem nodeL_ok {lits lits' : Array Lit} {base : Nat} {tx : MTypedExpr} {ctx : SCtx}
    {code : List Instr} :
    nodeL lits base tx ctx = .ok (lits', code) ↔
      Compiler.compileNode ⟨lits⟩ base tx ctx = .ok (⟨lits'⟩, code) := by
  unfold nodeL
  cases Compiler.compileNode ⟨lits⟩ base tx ctx with
  | error e => simp [Functor.map, Except.map]
  | ok r =>
    obtain ⟨⟨l⟩, is⟩ := r
    simp [Functor.map, Except.map]

theorem condAtL_ok {lits lits' : Array Lit} {base : Nat} {tx : MTypedExpr} {ctx : SCtx} {on : Bool}
    {code : List Compiler.Slot} :
    condAtL lits base tx ctx on = .ok (lits', code) ↔
      Compiler.condAt ⟨lits⟩ base tx ctx on = .ok (⟨lits'⟩, code) := by
  unfold condAtL
  cases Compiler.condAt ⟨lits⟩ base tx ctx on with
  | error e => simp [Functor.map, Except.map]
  | ok r =>
    obtain ⟨⟨l⟩, is⟩ := r
    simp [Functor.map, Except.map]

theorem condAt_ok {c c' : Compiler.Ctx} {base : Nat} {tx : MTypedExpr} {ctx : SCtx} {on : Bool}
    {code : List Compiler.Slot} :
    Compiler.condAt c base tx ctx on = .ok (c', code) ↔
      condAtL c.lits base tx ctx on = .ok (c'.lits, code) := by
  rw [condAtL_ok]

/-! ### Jumping code -/

@[simp] public theorem fill_length (l : Nat) : ∀ (xs : List Compiler.Slot),
    (Compiler.fill l xs).length = xs.length
  | [] => rfl
  | .ins _ :: xs | .jf :: xs | .jt :: xs => by simp [Compiler.fill, fill_length l xs]

public theorem fill_append (l : Nat) : ∀ (xs ys : List Compiler.Slot),
    Compiler.fill l (xs ++ ys) = Compiler.fill l xs ++ Compiler.fill l ys
  | [], _ => rfl
  | .ins _ :: xs, ys | .jf :: xs, ys | .jt :: xs, ys => by
    simp [Compiler.fill, fill_append l xs ys]

public theorem fill_ins (l : Nat) : ∀ (xs : List Instr), Compiler.fill l (xs.map .ins) = xs
  | [] => rfl
  | _ :: xs => by simp [Compiler.fill, fill_ins l xs]

public theorem fill_condLeaf (l : Nat) (mi : List Instr) (on : Bool) :
    Compiler.fill l (condLeaf mi on) = mi ++ [if on then .jmpIfTrue l else .jmpIfFalse l] := by
  cases on <;> simp [condLeaf, fill_append, fill_ins, Compiler.fill]

@[simp] public theorem condLeaf_length (mi : List Instr) (on : Bool) :
    (condLeaf mi on).length = mi.length + 1 := by simp [condLeaf]

/-- `&&` that `condAt` takes apart: both sides, jumping on `false`, or on `false` past the
    code and then on `true`; otherwise its value code and a jump. -/
public theorem condAtL_and_ok {lits lits' : Array Lit} {base : Nat} {a b : MTypedExpr}
    {anns : List Merged.Ann} {ctx : SCtx} {on : Bool} {code : List Compiler.Slot} :
    condAtL lits base (.and a b anns) ctx on = .ok (lits', code) ↔
      (splitsL ctx (.and a b anns) = true ∧
        ∃ l₁ ai, condAtL lits base a ctx false = .ok (l₁, ai) ∧
        ∃ bi, condAtL l₁ (base + ai.length) b ctx on = .ok (lits', bi) ∧
          code = if on then (Compiler.fill (base + ai.length + bi.length) ai).map .ins ++ bi
            else ai ++ bi) ∨
      (splitsL ctx (.and a b anns) = false ∧
        ∃ mi, compileAtL lits base (.and a b anns) ctx = .ok (lits', mi) ∧ code = condLeaf mi on) := by
  rw [condAtL_ok, Compiler.condAt.eq_def]
  simp only [splitsL]
  cases hs : Compiler.splits ctx (.and a b anns) <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, false_or,
      or_false]
  · simp only [except_bind_ok_iff, Prod.exists, ctx_exists, compileAt_ok, Except.ok.injEq,
      Prod.mk.injEq, Compiler.Ctx.mk.injEq, condLeaf]
    constructor
    · rintro ⟨_, _, h₁, rfl, rfl⟩; exact ⟨_, h₁, rfl⟩
    · rintro ⟨_, h₁, rfl⟩; exact ⟨_, _, h₁, rfl, rfl⟩
  · cases on <;>
      simp only [except_bind_ok_iff, Prod.exists, ctx_exists, condAt_ok, ↓reduceIte,
        Bool.false_eq_true, Except.ok.injEq, Prod.mk.injEq, Compiler.Ctx.mk.injEq] <;>
      constructor <;>
      first
      | (rintro ⟨_, _, h₁, _, _, h₂, rfl, rfl⟩; exact ⟨_, _, h₁, _, h₂, rfl⟩)
      | (rintro ⟨_, _, h₁, _, h₂, rfl⟩; exact ⟨_, _, h₁, _, _, h₂, rfl, rfl⟩)

/-- `||`: the same with `true` and `false` swapped. -/
public theorem condAtL_or_ok {lits lits' : Array Lit} {base : Nat} {a b : MTypedExpr}
    {anns : List Merged.Ann} {ctx : SCtx} {on : Bool} {code : List Compiler.Slot} :
    condAtL lits base (.or a b anns) ctx on = .ok (lits', code) ↔
      (splitsL ctx (.or a b anns) = true ∧
        ∃ l₁ ai, condAtL lits base a ctx true = .ok (l₁, ai) ∧
        ∃ bi, condAtL l₁ (base + ai.length) b ctx on = .ok (lits', bi) ∧
          code = if on then ai ++ bi
            else (Compiler.fill (base + ai.length + bi.length) ai).map .ins ++ bi) ∨
      (splitsL ctx (.or a b anns) = false ∧
        ∃ mi, compileAtL lits base (.or a b anns) ctx = .ok (lits', mi) ∧ code = condLeaf mi on) := by
  rw [condAtL_ok, Compiler.condAt.eq_def]
  simp only [splitsL]
  cases hs : Compiler.splits ctx (.or a b anns) <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, false_or,
      or_false]
  · simp only [except_bind_ok_iff, Prod.exists, ctx_exists, compileAt_ok, Except.ok.injEq,
      Prod.mk.injEq, Compiler.Ctx.mk.injEq, condLeaf]
    constructor
    · rintro ⟨_, _, h₁, rfl, rfl⟩; exact ⟨_, h₁, rfl⟩
    · rintro ⟨_, h₁, rfl⟩; exact ⟨_, _, h₁, rfl, rfl⟩
  · cases on <;>
      simp only [except_bind_ok_iff, Prod.exists, ctx_exists, condAt_ok, ↓reduceIte,
        Bool.false_eq_true, Except.ok.injEq, Prod.mk.injEq, Compiler.Ctx.mk.injEq] <;>
      constructor <;>
      first
      | (rintro ⟨_, _, h₁, _, _, h₂, rfl, rfl⟩; exact ⟨_, _, h₁, _, h₂, rfl⟩)
      | (rintro ⟨_, _, h₁, _, h₂, rfl⟩; exact ⟨_, _, h₁, _, _, h₂, rfl, rfl⟩)

/-- Any other node: its value code and a jump. -/
public theorem condAtL_leaf_ok {lits lits' : Array Lit} {base : Nat} {m : MTypedExpr} {ctx : SCtx}
    {on : Bool} {code : List Compiler.Slot}
    (hm : ∀ a b anns, m ≠ .and a b anns ∧ m ≠ .or a b anns) :
    condAtL lits base m ctx on = .ok (lits', code) ↔
      ∃ mi, compileAtL lits base m ctx = .ok (lits', mi) ∧ code = condLeaf mi on := by
  rw [condAtL_ok, Compiler.condAt.eq_def]
  split
  · exact absurd rfl (hm _ _ _).1
  · exact absurd rfl (hm _ _ _).2
  · simp only [except_bind_ok_iff, Prod.exists, ctx_exists, compileAt_ok, Except.ok.injEq,
      Prod.mk.injEq, Compiler.Ctx.mk.injEq, condLeaf]
    constructor
    · rintro ⟨_, _, h₁, rfl, rfl⟩; exact ⟨_, h₁, rfl⟩
    · rintro ⟨_, h₁, rfl⟩; exact ⟨_, _, h₁, rfl, rfl⟩

/-- `Compiler.bindThen` is `bindThenL` on the shared nodes. -/
theorem bindThen_eq (m : MTypedExpr) (ctx : SCtx) :
    ∀ (cs : List { s // s ∈ Compiler.leftPath m }) (lits : Array Lit) (base : Nat),
      (fun r => (r.1.lits, r.2)) <$> Compiler.bindThen ⟨lits⟩ base m ctx cs =
        bindThenL (cs.map (·.1)) lits base m ctx
  | [], lits, base => by rw [Compiler.bindThen]; rfl
  | s :: ss, lits, base => by
    rw [Compiler.bindThen, List.map_cons, bindThenL]
    unfold compileAtL
    cases hc : Compiler.compileAt ⟨lits⟩ base s.1 ctx with
    | error e => simp [Functor.map, Except.map, bind, Except.bind]
    | ok r =>
      obtain ⟨⟨l₁⟩, si⟩ := r
      have ih := bindThen_eq m ((MTypedExpr.untyped s.1, 0) :: shift ctx) ss l₁ (base + si.length)
      simp only [Functor.map, Except.map, bind, Except.bind] at ih ⊢
      rw [← ih]
      cases Compiler.bindThen ⟨l₁⟩ (base + si.length) m ((MTypedExpr.untyped s.1, 0) :: shift ctx) ss <;> rfl

/-! ### Cases of `compileAt` -/

/-- A node no environment evaluates compiles to `raise .typeError`. -/
public theorem compileAtL_dead {lits : Array Lit} {base : Nat} {m : MTypedExpr} {ctx : SCtx}
    (hd : m.deadEverywhere = true) :
    compileAtL lits base m ctx = .ok (lits, [.raise .typeError]) := by
  rw [compileAtL, Compiler.compileAt.eq_def]; simp [hd, Functor.map, Except.map]

/-- A node the typing decides is its boolean. -/
public theorem compileAtL_fold {lits : Array Lit} {base : Nat} {m : MTypedExpr} {ctx : SCtx} {b : Bool}
    (hd : m.deadEverywhere = false) (hf : Compiler.foldB m = some b) :
    compileAtL lits base m ctx = .ok (lits, [.pushBool b]) := by
  rw [compileAtL, Compiler.compileAt.eq_def]
  simp [hd, hf, Functor.map, Except.map]

/-- A shared node is a copy of its value. -/
public theorem compileAtL_hit {lits : Array Lit} {base : Nat} {m : MTypedExpr} {ctx : SCtx} {k : Nat}
    (hd : m.deadEverywhere = false) (hf : Compiler.foldB m = none)
    (hl : lookupS ctx (MTypedExpr.untyped m) = some k) :
    compileAtL lits base m ctx = .ok (lits, [.dup k]) := by
  rw [compileAtL, Compiler.compileAt.eq_def]
  simp [hd, hf, Compiler.lookupM_eq, hl, Functor.map, Except.map]

/-- Otherwise, the shared nodes of its leftmost path, then the node. -/
public theorem compileAtL_miss {lits : Array Lit} {base : Nat} {m : MTypedExpr} {ctx : SCtx}
    (hd : m.deadEverywhere = false) (hf : Compiler.foldB m = none)
    (hl : lookupS ctx (MTypedExpr.untyped m) = none) :
    compileAtL lits base m ctx = bindThenL (candsL ctx m) lits base m ctx := by
  rw [compileAtL, Compiler.compileAt.eq_def]
  simp only [hd, hf, Compiler.lookupM_eq, hl, Bool.false_eq_true, ↓reduceIte]
  exact bindThen_eq m ctx _ lits base

/-- The shared nodes are on the leftmost path. -/
public theorem candsL_sub {ctx : SCtx} {m s : MTypedExpr} (h : s ∈ candsL ctx m) :
    s ∈ Compiler.leftPath m := by
  obtain ⟨⟨s', hs'⟩, -, rfl⟩ := List.mem_map.1 h
  exact hs'

public theorem bindThenL_nil {lits : Array Lit} {base : Nat} {m : MTypedExpr} {ctx : SCtx} :
    bindThenL [] lits base m ctx = nodeL lits base m ctx := by rw [bindThenL, nodeL]

public theorem bindThenL_cons_ok {s : MTypedExpr} {ss : List MTypedExpr} {lits lits' : Array Lit} {base : Nat}
    {m : MTypedExpr} {ctx : SCtx} {code : List Instr} :
    bindThenL (s :: ss) lits base m ctx = .ok (lits', code) ↔
      ∃ l₁ si, compileAtL lits base s ctx = .ok (l₁, si) ∧
      ∃ ri, bindThenL ss l₁ (base + si.length) m ((MTypedExpr.untyped s, 0) :: shift ctx) = .ok (lits', ri) ∧
        code = si ++ ri ++ [.nip] := by
  rw [bindThenL]
  cases h₁ : compileAtL lits base s ctx with
  | error e => simp
  | ok r =>
    obtain ⟨l₁, si⟩ := r
    simp only
    constructor
    · intro h
      cases h₂ : bindThenL ss l₁ (base + si.length) m ((MTypedExpr.untyped s, 0) :: shift ctx) with
      | error e => simp [h₂] at h
      | ok r' =>
        obtain ⟨l', ri⟩ := r'
        simp only [h₂, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, _, rfl, _, h₂, rfl⟩
    · rintro ⟨l₁', si', h, ri, h₂, rfl⟩
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [h₂]

public theorem nodeL_lit_bool {lits : Array Lit} {base : Nat} {b : Bool}
    {anns : List Merged.Ann} {ctx : SCtx} :
    nodeL lits base (.lit (.bool b) anns) ctx = .ok (lits, [.pushBool b]) := by
  rw [nodeL, Compiler.compileNode.eq_def]; rfl

public theorem nodeL_lit_int {lits : Array Lit} {base : Nat} {i : Int64}
    {anns : List Merged.Ann} {ctx : SCtx} :
    nodeL lits base (.lit (.int i) anns) ctx = .ok (lits, [.pushInt i]) := by
  rw [nodeL, Compiler.compileNode.eq_def]; rfl

public theorem nodeL_lit_string {lits : Array Lit} {base : Nat} {s : String}
    {anns : List Merged.Ann} {ctx : SCtx} :
    nodeL lits base (.lit (.string s) anns) ctx =
      .ok ((internLitL lits (.str s)).1, [.pushStr (internLitL lits (.str s)).2]) := by
  rw [nodeL, Compiler.compileNode.eq_def]; rfl

public theorem nodeL_lit_entityUID {lits : Array Lit} {base : Nat} {uid : EntityUID}
    {anns : List Merged.Ann} {ctx : SCtx} :
    nodeL lits base (.lit (.entityUID uid) anns) ctx =
      .ok ((internLitL lits (.uid uid)).1, [.pushUid (internLitL lits (.uid uid)).2]) := by
  rw [nodeL, Compiler.compileNode.eq_def]; rfl

public theorem nodeL_var {lits : Array Lit} {base : Nat} {v : Var}
    {anns : List Merged.Ann} {ctx : SCtx} :
    nodeL lits base (.var v anns) ctx = .ok (lits, [.loadVar v]) := by
  rw [nodeL, Compiler.compileNode.eq_def]; rfl

/-- An `if` whose condition is decided compiles to the code of the branch it
    takes (`Compiler.isTrue`, `isFalse`); otherwise to the condition, the
    branches and a jump. -/
public theorem nodeL_ite_ok {lits lits' : Array Lit} {base : Nat}
    {cnd thn els : MTypedExpr} {anns : List Merged.Ann} {ctx : SCtx} {code : List Instr} :
    nodeL lits base (.ite cnd thn els anns) ctx = .ok (lits', code) ↔
      (Compiler.isTrue cnd = true ∧ compileAtL lits base thn ctx = .ok (lits', code)) ∨
      (Compiler.isTrue cnd = false ∧ Compiler.isFalse cnd = true ∧
        compileAtL lits base els ctx = .ok (lits', code)) ∨
      (Compiler.isTrue cnd = false ∧ Compiler.isFalse cnd = false ∧
      ∃ l₁ ci, condAtL lits base cnd ctx false = .ok (l₁, ci) ∧
      ∃ l₂ ti, compileAtL l₁ (base + ci.length) thn ctx = .ok (l₂, ti) ∧
      ∃ ei, compileAtL l₂ (base + ci.length + ti.length + 1) els ctx = .ok (lits', ei) ∧
        code = Compiler.fill (base + ci.length + ti.length + 1) ci ++ ti ++
          [.jmp (base + ci.length + ti.length + 1 + ei.length)] ++ ei) := by
  rw [nodeL_ok, Compiler.compileNode.eq_def]
  cases ha : Compiler.isTrue cnd <;> cases hb : Compiler.isFalse cnd <;>
    simp only [ha, hb, ite_true, Bool.false_eq_true, ite_false, true_and, false_and, and_false,
      false_or, true_and]
  · simp only [except_bind_ok_iff, Prod.exists, ctx_exists, compileAt_ok, condAt_ok,
      Except.ok.injEq, Prod.mk.injEq, Compiler.Ctx.mk.injEq]
    constructor
    · rintro ⟨_, _, h₁, _, _, h₂, _, _, h₃, rfl, rfl⟩; exact ⟨_, _, h₁, _, _, h₂, _, h₃, rfl⟩
    · rintro ⟨_, _, h₁, _, _, h₂, _, h₃, rfl⟩; exact ⟨_, _, h₁, _, _, h₂, _, _, h₃, rfl, rfl⟩
  all_goals
    simp only [Bool.true_eq_false, false_and, and_false, or_false]
    exact compileAtL_ok.symm

/-- `&&` with a literal `true` on either side compiles to the code of the other
    side (`Compiler.isTrue`); otherwise to the two sides with a jump. -/
public theorem nodeL_and_ok {lits lits' : Array Lit} {base : Nat}
    {a b : MTypedExpr} {anns : List Merged.Ann} {ctx : SCtx} {code : List Instr} :
    nodeL lits base (.and a b anns) ctx = .ok (lits', code) ↔
      (Compiler.isTrue a = true ∧ compileAtL lits base b ctx = .ok (lits', code)) ∨
      (Compiler.isTrue a = false ∧ Compiler.isTrue b = true ∧
        compileAtL lits base a ctx = .ok (lits', code)) ∨
      (Compiler.isTrue a = false ∧ Compiler.isTrue b = false ∧
      ∃ l₁ ai, condAtL lits base a ctx false = .ok (l₁, ai) ∧
      ∃ bi, compileAtL l₁ (base + ai.length) b ctx = .ok (lits', bi) ∧
        code = Compiler.fill (base + ai.length + bi.length + 1) ai ++ bi ++
          [.jmp (base + ai.length + bi.length + 1 + 1)] ++ [.pushBool false]) := by
  rw [nodeL_ok, Compiler.compileNode.eq_def]
  cases ha : Compiler.isTrue a <;> cases hb : Compiler.isTrue b <;>
    simp only [ha, hb, ite_true, Bool.false_eq_true, ite_false, true_and, false_and, and_false,
      false_or, true_and]
  · simp only [except_bind_ok_iff, Prod.exists, ctx_exists, compileAt_ok, condAt_ok,
      Except.ok.injEq, Prod.mk.injEq, Compiler.Ctx.mk.injEq]
    constructor
    · rintro ⟨_, _, h₁, _, _, h₂, rfl, rfl⟩; exact ⟨_, _, h₁, _, h₂, rfl⟩
    · rintro ⟨_, _, h₁, _, h₂, rfl⟩; exact ⟨_, _, h₁, _, _, h₂, rfl, rfl⟩
  all_goals
    simp only [Bool.true_eq_false, false_and, and_false, or_false]
    exact compileAtL_ok.symm

/-- `||` with a literal `false` on either side compiles to the code of the
    other side (`Compiler.isFalse`); otherwise to the two sides with a jump. -/
public theorem nodeL_or_ok {lits lits' : Array Lit} {base : Nat}
    {a b : MTypedExpr} {anns : List Merged.Ann} {ctx : SCtx} {code : List Instr} :
    nodeL lits base (.or a b anns) ctx = .ok (lits', code) ↔
      (Compiler.isFalse a = true ∧ compileAtL lits base b ctx = .ok (lits', code)) ∨
      (Compiler.isFalse a = false ∧ Compiler.isFalse b = true ∧
        compileAtL lits base a ctx = .ok (lits', code)) ∨
      (Compiler.isFalse a = false ∧ Compiler.isFalse b = false ∧
      ∃ l₁ ai, condAtL lits base a ctx true = .ok (l₁, ai) ∧
      ∃ bi, compileAtL l₁ (base + ai.length) b ctx = .ok (lits', bi) ∧
        code = Compiler.fill (base + ai.length + bi.length + 1) ai ++ bi ++
          [.jmp (base + ai.length + bi.length + 1 + 1)] ++ [.pushBool true]) := by
  rw [nodeL_ok, Compiler.compileNode.eq_def]
  cases ha : Compiler.isFalse a <;> cases hb : Compiler.isFalse b <;>
    simp only [ha, hb, ite_true, Bool.false_eq_true, ite_false, true_and, false_and, and_false,
      false_or, true_and]
  · simp only [except_bind_ok_iff, Prod.exists, ctx_exists, compileAt_ok, condAt_ok,
      Except.ok.injEq, Prod.mk.injEq, Compiler.Ctx.mk.injEq]
    constructor
    · rintro ⟨_, _, h₁, _, _, h₂, rfl, rfl⟩; exact ⟨_, _, h₁, _, h₂, rfl⟩
    · rintro ⟨_, _, h₁, _, h₂, rfl⟩; exact ⟨_, _, h₁, _, _, h₂, rfl, rfl⟩
  all_goals
    simp only [Bool.true_eq_false, false_and, and_false, or_false]
    exact compileAtL_ok.symm

public theorem nodeL_unaryApp_ok {lits lits' : Array Lit} {base : Nat}
    {op : UnaryOp} {e : MTypedExpr} {anns : List Merged.Ann} {ctx : SCtx} {code : List Instr} :
    nodeL lits base (.unaryApp op e anns) ctx = .ok (lits', code) ↔
      ∃ ei, compileAtL lits base e ctx = .ok (lits', ei) ∧ code = ei ++ [unaryOp op] := by
  rw [nodeL_ok, Compiler.compileNode.eq_def]
  simp only [except_bind_ok_iff, Prod.exists, ctx_exists, compileAt_ok, Except.ok.injEq,
    Prod.mk.injEq, Compiler.Ctx.mk.injEq, unaryOp_eq]
  constructor
  · rintro ⟨_, _, h₁, rfl, rfl⟩; exact ⟨_, h₁, rfl⟩
  · rintro ⟨_, h₁, rfl⟩; exact ⟨_, _, h₁, rfl, rfl⟩

public theorem nodeL_binaryApp_ok {lits lits' : Array Lit} {base : Nat}
    {op : BinaryOp} {a b : MTypedExpr} {anns : List Merged.Ann} {ctx : SCtx} {code : List Instr} :
    nodeL lits base (.binaryApp op a b anns) ctx = .ok (lits', code) ↔
      ∃ l₁ ai, compileAtL lits base a ctx = .ok (l₁, ai) ∧
      ∃ bi, compileAtL l₁ (base + ai.length) b (shift ctx) = .ok (lits', bi) ∧
        code = ai ++ bi ++ [binaryOp op] := by
  rw [nodeL_ok, Compiler.compileNode.eq_def]
  simp only [except_bind_ok_iff, Prod.exists, ctx_exists, compileAt_ok, Except.ok.injEq,
    Prod.mk.injEq, Compiler.Ctx.mk.injEq, binaryOp_eq]
  constructor
  · rintro ⟨_, _, h₁, _, _, h₂, rfl, rfl⟩; exact ⟨_, _, h₁, _, h₂, rfl⟩
  · rintro ⟨_, _, h₁, _, h₂, rfl⟩; exact ⟨_, _, h₁, _, _, h₂, rfl, rfl⟩

public theorem nodeL_getAttr_ok {lits lits' : Array Lit} {base : Nat}
    {e : MTypedExpr} {a : Attr} {anns : List Merged.Ann} {ctx : SCtx} {code : List Instr} :
    nodeL lits base (.getAttr e a anns) ctx = .ok (lits', code) ↔
      ∃ ei, compileAtL lits base e ctx = .ok (lits', ei) ∧ code = ei ++ [.getAttr a (Compiler.attrHint e a)] := by
  rw [nodeL_ok, Compiler.compileNode.eq_def]
  simp only [except_bind_ok_iff, Prod.exists, ctx_exists, compileAt_ok, Except.ok.injEq,
    Prod.mk.injEq, Compiler.Ctx.mk.injEq]
  constructor
  · rintro ⟨_, _, h₁, rfl, rfl⟩; exact ⟨_, h₁, rfl⟩
  · rintro ⟨_, h₁, rfl⟩; exact ⟨_, _, h₁, rfl, rfl⟩

public theorem nodeL_hasAttr_ok {lits lits' : Array Lit} {base : Nat}
    {e : MTypedExpr} {a : Attr} {anns : List Merged.Ann} {ctx : SCtx} {code : List Instr} :
    nodeL lits base (.hasAttr e a anns) ctx = .ok (lits', code) ↔
      ∃ ei, compileAtL lits base e ctx = .ok (lits', ei) ∧ code = ei ++ [.hasAttr a] := by
  rw [nodeL_ok, Compiler.compileNode.eq_def]
  simp only [except_bind_ok_iff, Prod.exists, ctx_exists, compileAt_ok, Except.ok.injEq,
    Prod.mk.injEq, Compiler.Ctx.mk.injEq]
  constructor
  · rintro ⟨_, _, h₁, rfl, rfl⟩; exact ⟨_, h₁, rfl⟩
  · rintro ⟨_, h₁, rfl⟩; exact ⟨_, _, h₁, rfl, rfl⟩

public theorem nodeL_extHasAttr_ok {lits lits' : Array Lit} {base : Nat}
    {e : MTypedExpr} {a : Attr} {as : List Attr} {anns : List Merged.Ann} {ctx : SCtx}
    {code : List Instr} :
    nodeL lits base (.extHasAttr e a as anns) ctx = .ok (lits', code) ↔
      ∃ ei, compileAtL lits base e ctx = .ok (lits', ei) ∧ code = ei ++ [.hasAttrs a as] := by
  rw [nodeL_ok, Compiler.compileNode.eq_def]
  simp only [except_bind_ok_iff, Prod.exists, ctx_exists, compileAt_ok, Except.ok.injEq,
    Prod.mk.injEq, Compiler.Ctx.mk.injEq]
  constructor
  · rintro ⟨_, _, h₁, rfl, rfl⟩; exact ⟨_, h₁, rfl⟩
  · rintro ⟨_, h₁, rfl⟩; exact ⟨_, _, h₁, rfl, rfl⟩

/-! ### List compilation -/

public theorem compileListL_nil (base : Nat) (lits : Array Lit) (ctx : SCtx) :
    compileListL [] base lits ctx = .ok ([], base, lits) := by
  rw [compileListL]

public theorem compileListL_cons_ok {x : MTypedExpr} {xs : List MTypedExpr}
    {base base' : Nat} {lits lits' : Array Lit} {ctx : SCtx} {bodies : List (List Instr)} :
    compileListL (x :: xs) base lits ctx = .ok (bodies, base', lits') ↔
      ∃ l₁ b, compileAtL lits base x ctx = .ok (l₁, b) ∧
      ∃ bs, compileListL xs (base + b.length) l₁ (shift ctx) = .ok (bs, base', lits') ∧
        bodies = b :: bs := by
  rw [compileListL]
  cases hb : compileAtL lits base x ctx with
  | error e => simp
  | ok r =>
    obtain ⟨l₁, b⟩ := r
    cases hl : compileListL xs (base + b.length) l₁ (shift ctx) with
    | error e => simp [hl]
    | ok r' =>
      obtain ⟨bs, b'', l''⟩ := r'
      simp [hl]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, _, hl, rfl⟩
      · rintro ⟨_, _, ⟨rfl, rfl⟩, bs', h', rfl⟩
        rw [hl] at h'; simp at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; exact ⟨rfl, rfl, rfl⟩

theorem compileOne_run (e : MTypedExpr) (b : Nat) (c : Compiler.Ctx) (ctx : SCtx) :
    (Compiler.compileOne e).run (b, c, ctx) =
      (fun r => (r.2, (b + r.2.length, r.1, shift ctx))) <$> Compiler.compileAt c b e ctx := by
  rw [Compiler.compileOne]
  simp [StateT.run_bind, liftM, monadLift, MonadLift.monadLift, StateT.run_lift]

theorem mapM_compileOne_eq {α : Type} (g : α → MTypedExpr) :
    ∀ (xs : List α) (b : Nat) (c : Compiler.Ctx) (ctx : SCtx),
      (fun r => (r.1, r.2.1, r.2.2.1.lits)) <$>
          (xs.mapM fun x => Compiler.compileOne (g x)).run (b, c, ctx) =
        compileListL (xs.map g) b c.lits ctx
  | [], b, c, ctx => by
    simp [compileListL, StateT.run, pure, StateT.pure, Except.pure, Functor.map, Except.map]
  | x :: xs, b, ⟨l⟩, ctx => by
    rw [List.mapM_cons, StateT.run_bind, compileOne_run, List.map_cons, compileListL]
    unfold compileAtL
    cases hc : Compiler.compileAt ⟨l⟩ b (g x) ctx with
    | error e => simp [Functor.map, Except.map, bind, Except.bind]
    | ok r =>
      obtain ⟨⟨l₁⟩, bi⟩ := r
      simp only [Functor.map, Except.map, bind, Except.bind]
      have ih := mapM_compileOne_eq g xs (b + bi.length) ⟨l₁⟩ (shift ctx)
      simp only [StateT.run] at ih
      simp only [StateT.bind, StateT.run]
      cases hm : (xs.mapM fun x => Compiler.compileOne (g x)) (b + bi.length, ⟨l₁⟩, shift ctx) with
      | error e =>
        rw [hm] at ih
        rw [← ih]
        rfl
      | ok r =>
        rw [hm] at ih
        rw [← ih]
        rfl

public theorem nodeL_set {lits : Array Lit} {base : Nat}
    {xs : List MTypedExpr} {anns : List Merged.Ann} {ctx : SCtx} :
    nodeL lits base (.set xs anns) ctx =
      (fun r => (r.2.2, r.1.flatten ++ [Instr.mkSet xs.length])) <$>
        compileListL xs base lits ctx := by
  unfold nodeL
  rw [Compiler.compileNode.eq_def]
  simp only
  rw [List.mapM₁_eq_mapM (fun x => Compiler.compileOne x) xs]
  have := mapM_compileOne_eq (fun x => x) xs base ⟨lits⟩ ctx
  simp only [List.map_id'] at this
  rw [← this]
  cases (xs.mapM fun x => Compiler.compileOne x).run (base, ⟨lits⟩, ctx) <;>
    simp [Functor.map, Except.map, bind, Except.bind]

public theorem nodeL_record {lits : Array Lit} {base : Nat}
    {axs : List (Attr × MTypedExpr)} {anns : List Merged.Ann} {ctx : SCtx} :
    nodeL lits base (.record axs anns) ctx =
      (fun r => (r.2.2, r.1.flatten ++ [Instr.mkRecord (axs.map Prod.fst)])) <$>
        compileListL (axs.map Prod.snd) base lits ctx := by
  unfold nodeL
  rw [Compiler.compileNode.eq_def]
  simp only
  rw [List.mapM₁_eq_mapM (fun p : Attr × MTypedExpr => Compiler.compileOne p.2) axs,
    ← mapM_compileOne_eq Prod.snd axs base ⟨lits⟩ ctx]
  cases (axs.mapM fun p => Compiler.compileOne p.2).run (base, ⟨lits⟩, ctx) <;>
    simp [Functor.map, Except.map, bind, Except.bind]

/-- A non-constructor extension call: its arguments, then `ops`. -/
public theorem nodeL_call_ext {lits : Array Lit} {base : Nat}
    {xfn : ExtFun} {args : List MTypedExpr} {anns : List Merged.Ann} {ctx : SCtx}
    {ops : List Instr} (h : extOps xfn args.length = some ops) :
    nodeL lits base (.call xfn args anns) ctx =
      (fun r => (r.2.2, r.1.flatten ++ ops)) <$> compileListL args base lits ctx := by
  unfold nodeL
  rw [Compiler.compileNode.eq_def]
  simp only [extOps_eq, h]
  rw [List.mapM₁_eq_mapM (fun x => Compiler.compileOne x) args]
  have := mapM_compileOne_eq (fun x => x) args base ⟨lits⟩ ctx
  simp only [List.map_id'] at this
  rw [← this]
  cases (args.mapM fun x => Compiler.compileOne x).run (base, ⟨lits⟩, ctx) <;>
    simp [Functor.map, Except.map, bind, Except.bind]

public theorem nodeL_set_ok {lits lits' : Array Lit} {base : Nat}
    {xs : List MTypedExpr} {anns : List Merged.Ann} {ctx : SCtx} {code : List Instr} :
    nodeL lits base (.set xs anns) ctx = .ok (lits', code) ↔
      ∃ bodies base', compileListL xs base lits ctx = .ok (bodies, base', lits') ∧
        code = bodies.flatten ++ [Instr.mkSet xs.length] := by
  rw [nodeL_set, except_map_ok_iff]
  constructor
  · rintro ⟨⟨bodies, base', l⟩, h, he⟩
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨_, _, h, rfl⟩
  · rintro ⟨bodies, base', h, rfl⟩; exact ⟨_, h, rfl⟩

public theorem nodeL_record_ok {lits lits' : Array Lit} {base : Nat}
    {axs : List (Attr × MTypedExpr)} {anns : List Merged.Ann} {ctx : SCtx} {code : List Instr} :
    nodeL lits base (.record axs anns) ctx = .ok (lits', code) ↔
      ∃ bodies base', compileListL (axs.map Prod.snd) base lits ctx = .ok (bodies, base', lits') ∧
        code = bodies.flatten ++ [Instr.mkRecord (axs.map Prod.fst)] := by
  rw [nodeL_record, except_map_ok_iff]
  constructor
  · rintro ⟨⟨bodies, base', l⟩, h, he⟩
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨_, _, h, rfl⟩
  · rintro ⟨bodies, base', h, rfl⟩; exact ⟨_, h, rfl⟩

public theorem nodeL_call_ext_ok {lits lits' : Array Lit} {base : Nat}
    {xfn : ExtFun} {args : List MTypedExpr} {anns : List Merged.Ann} {ctx : SCtx}
    {ops code : List Instr} (hops : extOps xfn args.length = some ops) :
    nodeL lits base (.call xfn args anns) ctx = .ok (lits', code) ↔
      ∃ bodies base', compileListL args base lits ctx = .ok (bodies, base', lits') ∧
        code = bodies.flatten ++ ops := by
  rw [nodeL_call_ext hops, except_map_ok_iff]
  constructor
  · rintro ⟨⟨bodies, base', l⟩, h, he⟩
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨_, _, h, rfl⟩
  · rintro ⟨bodies, base', h, rfl⟩; exact ⟨_, h, rfl⟩

/-- A constructor call (`extOps xfn args.length = none`) compiles only on a literal string. -/
public theorem nodeL_call_ctor_args {lits : Array Lit} {base : Nat}
    {xfn : ExtFun} {args : List MTypedExpr} {anns : List Merged.Ann} {ctx : SCtx}
    {r : Array Lit × List Instr}
    (hops : extOps xfn args.length = none) (h : nodeL lits base (.call xfn args anns) ctx = .ok r) :
    ∃ s anns', args = [.lit (.string s) anns'] := by
  unfold nodeL at h
  rw [Compiler.compileNode.eq_def] at h
  simp only [extOps_eq, hops] at h
  split at h
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · simp [Functor.map, Except.map] at h

public theorem nodeL_decimal_ok {lits lits' : Array Lit} {base : Nat}
    {s : String} {anns' anns : List Merged.Ann} {ctx : SCtx} {code : List Instr} :
    nodeL lits base (.call .decimal [.lit (.string s) anns'] anns) ctx = .ok (lits', code) ↔
      ∃ d, Ext.Decimal.parse s = some d ∧ lits' = lits ∧ code = [.pushNum .decimal d] := by
  rw [nodeL_ok, Compiler.compileNode.eq_def]
  simp only [Compiler.extOpOf]
  cases Ext.Decimal.parse s <;> simp [Compiler.foldParsed, eq_comm]

public theorem nodeL_datetime_ok {lits lits' : Array Lit} {base : Nat}
    {s : String} {anns' anns : List Merged.Ann} {ctx : SCtx} {code : List Instr} :
    nodeL lits base (.call .datetime [.lit (.string s) anns'] anns) ctx = .ok (lits', code) ↔
      ∃ dt, Ext.Datetime.parse s = some dt ∧ lits' = lits ∧ code = [.pushNum .datetime dt.val] := by
  rw [nodeL_ok, Compiler.compileNode.eq_def]
  simp only [Compiler.extOpOf]
  cases Ext.Datetime.parse s <;> simp [Compiler.foldParsedDt, eq_comm]

public theorem nodeL_duration_ok {lits lits' : Array Lit} {base : Nat}
    {s : String} {anns' anns : List Merged.Ann} {ctx : SCtx} {code : List Instr} :
    nodeL lits base (.call .duration [.lit (.string s) anns'] anns) ctx = .ok (lits', code) ↔
      ∃ dur, Ext.Datetime.Duration.parse s = some dur ∧ lits' = lits ∧
        code = [.pushNum .duration dur.val] := by
  rw [nodeL_ok, Compiler.compileNode.eq_def]
  simp only [Compiler.extOpOf]
  cases Ext.Datetime.Duration.parse s <;> simp [Compiler.foldParsedDur, eq_comm]

public theorem nodeL_ip_ok {lits lits' : Array Lit} {base : Nat}
    {s : String} {anns' anns : List Merged.Ann} {ctx : SCtx} {code : List Instr} :
    nodeL lits base (.call .ip [.lit (.string s) anns'] anns) ctx = .ok (lits', code) ↔
      ∃ ip, Ext.IPAddr.ip s = some ip ∧ lits' = (internLitL lits (.ip ip)).1 ∧
        code = [.pushIp (internLitL lits (.ip ip)).2] := by
  rw [nodeL_ok, Compiler.compileNode.eq_def]
  simp only [Compiler.extOpOf]
  cases Ext.IPAddr.ip s with
  | none => simp [Compiler.foldParsedIp]
  | some ip =>
    rcases hp : Compiler.internLit ⟨lits⟩ (.ip ip) with ⟨⟨l⟩, r⟩
    simp [Compiler.foldParsedIp, internLitL, hp, eq_comm]

/-! ### The literal table only grows -/

public theorem internLitL_spec {lits lits' : Array Lit} {l : Lit} {r : Nat}
    (h : internLitL lits l = (lits', r)) :
    lits'[r]? = some l ∧ lits.toList <+: lits'.toList := by
  unfold internLitL Compiler.internLit at h
  split at h
  · rename_i i hi
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlt, heq, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
    refine ⟨?_, List.prefix_refl _⟩
    simp only [beq_iff_eq] at heq
    rw [← Array.getElem?_toList, List.getElem?_eq_getElem hlt, heq]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Array.getElem?_push_size, by simp⟩

public theorem lit_of_prefix {α : Type} {xs ys : Array α} {r : Nat} {l : α}
    (h : xs[r]? = some l) (hp : xs.toList <+: ys.toList) : ys[r]? = some l := by
  obtain ⟨t, ht⟩ := hp
  obtain ⟨hr, -⟩ := Array.getElem?_eq_some_iff.1 h
  rw [← Array.getElem?_toList, ← ht, List.getElem?_append_left (by simpa using hr),
    Array.getElem?_toList, h]

theorem compileListL_state_of :
    ∀ {xs : List MTypedExpr} {base : Nat} {lits : Array Lit} {ctx : SCtx} {bodies : List (List Instr)}
      {base' : Nat} {lits' : Array Lit},
      (∀ x ∈ xs, ∀ (lits : Array Lit) base ctx lits' code,
        compileAtL lits base x ctx = .ok (lits', code) → lits.toList <+: lits'.toList) →
      compileListL xs base lits ctx = .ok (bodies, base', lits') →
      base' = base + bodies.flatten.length ∧ lits.toList <+: lits'.toList ∧
        bodies.length = xs.length
  | [], base, lits, ctx, bodies, base', lits', _, h => by
    rw [compileListL_nil] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  | x :: xs, base, lits, ctx, bodies, base', lits', hx, h => by
    obtain ⟨l₁, b, h₁, bs, h₂, rfl⟩ := compileListL_cons_ok.1 h
    have p₁ := hx x (by simp) _ _ _ _ _ h₁
    obtain ⟨e, p₂, hlen⟩ := compileListL_state_of (fun y hy => hx y (by simp [hy])) h₂
    exact ⟨by simp [e]; omega, p₁.trans p₂, by simp [hlen]⟩

mutual

public theorem compileAtL_lits_prefix :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit} {code : List Instr},
      compileAtL lits base m ctx = .ok (lits', code) → lits.toList <+: lits'.toList
  | m, lits, base, ctx, lits', code, h => by
    by_cases hd : m.deadEverywhere = true
    · rw [compileAtL_dead hd] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact List.prefix_refl _
    replace hd : m.deadEverywhere = false := by simpa using hd
    cases hf : Compiler.foldB m with
    | some b =>
      rw [compileAtL_fold hd hf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact List.prefix_refl _
    | none =>
    cases hl : lookupS ctx (MTypedExpr.untyped m) with
    | some k =>
      rw [compileAtL_hit hd hf hl] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact List.prefix_refl _
    | none =>
      rw [compileAtL_miss hd hf hl] at h
      exact bindThenL_lits_prefix (fun s hs => Compiler.leftPath_lt (candsL_sub hs)) h
  termination_by m => (sizeOf m, 2, 0)

public theorem condAtL_lits_prefix :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {on : Bool} {lits' : Array Lit}
      {code : List Compiler.Slot},
      condAtL lits base m ctx on = .ok (lits', code) → lits.toList <+: lits'.toList
  | m, lits, base, ctx, on, lits', code, h => by
    match m, h with
    | .and a b _, h =>
      rcases condAtL_and_ok.1 h with ⟨-, _, _, h₁, _, h₂, -⟩ | ⟨-, _, h₁, -⟩
      · exact (condAtL_lits_prefix h₁).trans (condAtL_lits_prefix h₂)
      · exact compileAtL_lits_prefix h₁
    | .or a b _, h =>
      rcases condAtL_or_ok.1 h with ⟨-, _, _, h₁, _, h₂, -⟩ | ⟨-, _, h₁, -⟩
      · exact (condAtL_lits_prefix h₁).trans (condAtL_lits_prefix h₂)
      · exact compileAtL_lits_prefix h₁
    | .lit _ _, h | .var _ _, h | .ite _ _ _ _, h | .unaryApp _ _ _, h | .binaryApp _ _ _ _, h
    | .getAttr _ _ _, h | .hasAttr _ _ _, h | .extHasAttr _ _ _ _, h | .set _ _, h
    | .record _ _, h | .call _ _ _, h =>
      obtain ⟨_, h₁, -⟩ := (condAtL_leaf_ok (fun _ _ _ => ⟨by simp, by simp⟩)).1 h
      exact compileAtL_lits_prefix h₁
  termination_by m => (sizeOf m, 4, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; simp; omega)

public theorem bindThenL_lits_prefix :
    ∀ {cs : List MTypedExpr} {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit}
      {code : List Instr}, (∀ s ∈ cs, sizeOf s < sizeOf m) →
      bindThenL cs lits base m ctx = .ok (lits', code) → lits.toList <+: lits'.toList
  | [], m, lits, base, ctx, lits', code, _, h => by
    rw [bindThenL_nil] at h
    exact nodeL_lits_prefix h
  | s :: ss, m, lits, base, ctx, lits', code, hcs, h => by
    obtain ⟨_, _, h₁, _, h₂, -⟩ := bindThenL_cons_ok.1 h
    exact (compileAtL_lits_prefix h₁).trans
      (bindThenL_lits_prefix (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) h₂)
  termination_by cs m => (sizeOf m, 1, cs.length)
  decreasing_by
    · apply Prod.Lex.right; apply Prod.Lex.left; decide
    · apply Prod.Lex.left; exact hcs s (by simp)
    · apply Prod.Lex.right; apply Prod.Lex.right; simp

public theorem nodeL_lits_prefix :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit} {code : List Instr},
      nodeL lits base m ctx = .ok (lits', code) → lits.toList <+: lits'.toList
  | m, lits, base, ctx, lits', code, h => by
    match m, h with
    | .lit (.bool _) _, h =>
      rw [nodeL_lit_bool] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact List.prefix_refl _
    | .lit (.int _) _, h =>
      rw [nodeL_lit_int] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact List.prefix_refl _
    | .lit (.string _) _, h =>
      rw [nodeL_lit_string] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact (internLitL_spec rfl).2
    | .lit (.entityUID _) _, h =>
      rw [nodeL_lit_entityUID] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact (internLitL_spec rfl).2
    | .var _ _, h =>
      rw [nodeL_var] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact List.prefix_refl _
    | .ite a b d _, h =>
      rcases nodeL_ite_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₂⟩ | ⟨-, -, _, _, h₁, _, _, h₂, _, h₃, -⟩
      · exact compileAtL_lits_prefix h₂
      · exact compileAtL_lits_prefix h₂
      · exact (condAtL_lits_prefix h₁).trans
          ((compileAtL_lits_prefix h₂).trans (compileAtL_lits_prefix h₃))
    | .and a b _, h =>
      rcases nodeL_and_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, -⟩
      · exact compileAtL_lits_prefix h₂
      · exact compileAtL_lits_prefix h₁
      · exact (condAtL_lits_prefix h₁).trans (compileAtL_lits_prefix h₂)
    | .or a b _, h =>
      rcases nodeL_or_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, -⟩
      · exact compileAtL_lits_prefix h₂
      · exact compileAtL_lits_prefix h₁
      · exact (condAtL_lits_prefix h₁).trans (compileAtL_lits_prefix h₂)
    | .unaryApp _ e _, h =>
      obtain ⟨_, h₁, -⟩ := nodeL_unaryApp_ok.1 h
      exact compileAtL_lits_prefix h₁
    | .binaryApp _ a b _, h =>
      obtain ⟨_, _, h₁, _, h₂, -⟩ := nodeL_binaryApp_ok.1 h
      exact (compileAtL_lits_prefix h₁).trans (compileAtL_lits_prefix h₂)
    | .getAttr e _ _, h =>
      obtain ⟨_, h₁, -⟩ := nodeL_getAttr_ok.1 h
      exact compileAtL_lits_prefix h₁
    | .hasAttr e _ _, h =>
      obtain ⟨_, h₁, -⟩ := nodeL_hasAttr_ok.1 h
      exact compileAtL_lits_prefix h₁
    | .extHasAttr e _ _ _, h =>
      obtain ⟨_, h₁, -⟩ := nodeL_extHasAttr_ok.1 h
      exact compileAtL_lits_prefix h₁
    | .set xs _, h =>
      obtain ⟨_, _, h₁, -⟩ := nodeL_set_ok.1 h
      exact (compileListL_state_of (fun x hx _ _ _ _ _ hc => compileAtL_lits_prefix hc) h₁).2.1
    | .record axs _, h =>
      obtain ⟨_, _, h₁, -⟩ := nodeL_record_ok.1 h
      refine (compileListL_state_of (fun x hx _ _ _ _ _ hc => ?_) h₁).2.1
      obtain ⟨⟨a, x⟩, hp, rfl⟩ := List.mem_map.1 hx
      exact compileAtL_lits_prefix hc
    | .call xfn args _, h =>
      cases hops : extOps xfn args.length with
      | some ops =>
        obtain ⟨_, _, h₁, -⟩ := (nodeL_call_ext_ok hops).1 h
        exact (compileListL_state_of (fun x hx _ _ _ _ _ hc => compileAtL_lits_prefix hc) h₁).2.1
      | none =>
        obtain ⟨s, ty', rfl⟩ := nodeL_call_ctor_args hops h
        cases xfn <;> simp only [extOps, reduceCtorEq] at hops <;>
          first
          | (obtain ⟨_, _, rfl, -⟩ := nodeL_decimal_ok.1 h; exact List.prefix_refl _)
          | (obtain ⟨_, _, rfl, -⟩ := nodeL_datetime_ok.1 h; exact List.prefix_refl _)
          | (obtain ⟨_, _, rfl, -⟩ := nodeL_duration_ok.1 h; exact List.prefix_refl _)
          | (obtain ⟨_, _, rfl, -⟩ := nodeL_ip_ok.1 h; exact (internLitL_spec rfl).2)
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

/-- What a successful list compilation produces: the bodies are contiguous from
    `base`, there is one per element, and the literal table only grew. -/
public theorem compileListL_state {xs : List MTypedExpr} {base : Nat} {ctx : SCtx}
    {lits : Array Lit} {bodies : List (List Instr)} {base' : Nat} {lits' : Array Lit}
    (h : compileListL xs base lits ctx = .ok (bodies, base', lits')) :
    base' = base + bodies.flatten.length ∧ lits.toList <+: lits'.toList ∧
      bodies.length = xs.length :=
  compileListL_state_of (fun _ _ _ _ _ _ _ hc => compileAtL_lits_prefix hc) h

/-! ### `compile` -/

public theorem compile_spec {m : MTypedExpr} {c : Compiled}
    (h : compile m = .ok c) :
    ∃ lits' body, compileAtL #[] 0 m = .ok (lits', body) ∧
      c.instrs = (body ++ [Instr.ret]).toArray ∧ c.lits = lits' := by
  unfold compile at h
  cases hc : Compiler.compileAt {} 0 m with
  | error e => rw [hc] at h; cases h
  | ok r =>
    obtain ⟨⟨l⟩, body⟩ := r
    rw [hc] at h
    simp only [bind, Except.bind, Except.ok.injEq] at h
    subst h
    exact ⟨l, body, compileAtL_ok.2 hc, rfl, rfl⟩

/-- `compile` succeeds when the compilation of the body does. -/
public theorem compile_ok_of_compileAtL {m : MTypedExpr} {lits' : Array Lit} {body : List Instr}
    (h : compileAtL #[] 0 m = .ok (lits', body)) : ∃ c, compile m = .ok c := by
  unfold compile
  have h' := compileAtL_ok.1 h
  rw [show ({} : Compiler.Ctx) = ⟨#[]⟩ from rfl, h']
  exact ⟨_, rfl⟩

end Cedarc.Compiler