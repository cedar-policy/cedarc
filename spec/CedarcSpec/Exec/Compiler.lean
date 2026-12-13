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
  CedarcSpec.Exec.Compiler — compiler from merged typed Cedar
  expressions (`Merged.MTypedExpr`, `Exec/MergedTyping.lean`) to flat bytecode
  (`docs/COMPILER_DESIGN.md` §3, §4).

  The input is the typing of an expression in every request environment of a
  schema; the output is one program for all of them. The code depends on the
  types in two places: a node whose typing is safe and typed `true` or `false`
  in every environment that evaluates it is a `pushBool` (`foldB`), and a
  `getAttr` carries a guess of where the attribute is (`attrHint`). Control
  flow (`ite`, `and`, `or`) lowers to absolute jumps, with the conditions they
  branch on compiled to jumping code (`condAt`); `true && b` and
  `b && true` lower to the code of `b` (`isTrue`), `false || b` and
  `b || false` to the code of `b` (`isFalse`), and `if true then a else b` to
  the code of `a`. Extension calls lower to
  one opcode each (`ExtOp`). Constructors
  (`decimal`/`datetime`/`duration`/`ip`) are folded from a literal string
  argument; a non-literal or unparsable argument is a compile error
  (`Except String`). Policies the validator accepts never hit that error
  (`Thm/Compilation/CompileTotal.lean`).

  Jump targets are absolute instruction indices. `compileAt c base m` returns
  the instruction list for `m` assuming its first instruction sits at index
  `base`, so nested jump targets are computed from piece lengths.
-/
module

public import CedarxSpec.Exec.Bytecode
public import Cedar.Spec.Expr
public import Cedar.Spec.ExtFun
public import CedarcSpec.Exec.MergedTyping
public import CedarcSpec.Exec.Safe

open Cedarx

namespace Cedarc
open Cedar.Spec

/-- Compilation can fail for out-of-scope constructs. -/
public abbrev CompileM := Except String

namespace Compiler

/-- State threaded through compilation: the growing literal table. New string/
    UID literals are interned into `lits` and referenced by their index. -/
public structure Ctx where
  lits : Array Lit := #[]

/-- Intern a literal, returning its arena ref (its index in the table). -/
public def internLit (c : Ctx) (l : Lit) : Ctx × Nat :=
  match c.lits.toList.findIdx? (· == l) with
  | some i => (c, i)
  | none   => ({ lits := c.lits.push l }, c.lits.size)

/-- Lower a spec extension call to the instructions appended after its
    arguments, or `none` for a literal-only constructor (folded elsewhere).
    `n` is the number of arguments; only the variadic `isInRange` uses it. -/
public def extOpOf : ExtFun → Nat → Option (List Instr)
  | .offset, _             => (some [.ext .offset])
  | .durationSince, _      => (some [.ext .durationSince])
  | .lessThan, _           => (some [.ext .decimalLt])
  | .lessThanOrEqual, _    => (some [.ext .decimalLe])
  | .greaterThan, _        => (some [.ext .decimalGt])
  | .greaterThanOrEqual, _ => (some [.ext .decimalGe])
  | .toMilliseconds, _     => (some [.ext .toMilliseconds])
  | .toSeconds, _          => (some [.ext .toSeconds])
  | .toMinutes, _          => (some [.ext .toMinutes])
  | .toHours, _            => (some [.ext .toHours])
  | .toDays, _             => (some [.ext .toDays])
  | .toTime, _             => (some [.ext .toTime])
  | .toDate, _             => (some [.ext .toDate])
  | .isIpv4, _             => some [.ext .isIpv4]
  | .isIpv6, _             => some [.ext .isIpv6]
  | .isLoopback, _         => some [.ext .isLoopback]
  | .isMulticast, _        => some [.ext .isMulticast]
  | .isInRange, n          => some [.ext (.isInRange n)]
  -- literal-parse constructors: handled by folding a literal-string argument.
  | .decimal, _            => none
  | .datetime, _           => none
  | .duration, _           => none
  | .ip, _                 => none

/-- Opcode for a unary spec operator. -/
public def unaryInstr : UnaryOp → Instr
  | .not      => .not
  | .neg      => .neg
  | .isEmpty  => .isEmpty
  | .is ety   => .isType ety
  | .like p   => .like p

/-- Opcode for a binary spec operator. -/
public def binaryInstr : BinaryOp → Instr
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

/-- Fold a parsed decimal literal into a pushed decimal. -/
public def foldParsed (c : Ctx) : Option Ext.Decimal → CompileM (Ctx × List Instr)
  | some d => .ok (c, [.pushNum .decimal d])
  | none   => .error "invalid decimal literal"

/-- Fold a parsed datetime literal into a pushed datetime. -/
public def foldParsedDt (c : Ctx) : Option Ext.Datetime → CompileM (Ctx × List Instr)
  | some dt => .ok (c, [.pushNum .datetime dt.val])
  | none    => .error "invalid datetime literal"

/-- Fold a parsed duration literal into a pushed duration. -/
public def foldParsedDur (c : Ctx) : Option Ext.Datetime.Duration → CompileM (Ctx × List Instr)
  | some dur => .ok (c, [.pushNum .duration dur.val])
  | none     => .error "invalid duration literal"

/-- Fold a parsed ip literal into an interned arena literal. -/
public def foldParsedIp (c : Ctx) : Option IPAddr → CompileM (Ctx × List Instr)
  | some ip =>
      let (c, r) := internLit c (.ip ip)
      .ok (c, [.pushIp r])
  | none    => .error "invalid ip literal"

/-! ### Compilation

`compileAt c base m` compiles `m`, the typing of an expression in every request
environment of a schema (`Exec/MergedTyping.lean`), with its first instruction
at absolute index `base`, threading the literal context `c`. One program serves
every environment:

- the `action` variable is loaded from the request (`loadVar .action`);
- a node that is dead in every environment (`MTypedExpr.deadEverywhere`: no
  environment's `typeOf` consults it) compiles to `raise .typeError`. No
  request of the schema reaches it (`Thm/Compiler/CompileCorrect.lean`), and it
  need not be compilable: Cedar's typechecker does not check it, so it may be,
  e.g., `decimal(context.s)`.

The per-environment types at each node are not used for code generation yet. -/

/-! ### Attribute hints

`getAttr a` carries a guess of the position of `a` in the record it reads
(`AttrHint`), which the Rust VM probes before its binary search. The typing
gives it: a record of type `rty` holds only attributes of `rty` and all of
its required ones (`InstanceOfType`), so if the attributes of `rty` before
`a` are all present, `a` is at its index in `rty`. On an entity, the hint is
the entity type; `resolveHints` replaces it with the index in the attributes
of that type once the schema is known. No semantics reads the hint, so
nothing is proved about it. -/

/-- The guess for `getAttr a` on a value of type `ty`. -/
public def hintOfType (a : Attr) : Cedar.Validation.CedarType → AttrHint
  | .record rty =>
    match rty.toList.findIdx? (·.1 == a) with
    | some i => .pos i
    | none => .none
  | .entity ety => .ety ety
  | _ => .none

/-- The guess for `getAttr a` on `e`: from the type of `e` in the first
    environment that types it. -/
public def attrHint (e : Merged.MTypedExpr) (a : Attr) : AttrHint :=
  match e.anns.findSome? Merged.annTy with
  | some ty => hintOfType a ty
  | none => .none

/-! ### Booleans decided by the typing

A node whose typing raises none of the errors the typing allows (`safeT`) and
is typed `true` in every environment that evaluates it evaluates to `true` in
each of them (`type_of_is_sound`; `Thm/Compiler/Safe.lean`, `bool_value`), and
the same for `false`. `compileAt` compiles it to `pushBool`. The typing is
the typed expression `typeOf` returned at the node, whose type and `safeT` the
annotation holds (`Merged.Slim`), so
the part of the node that `typeOf` did not consult in an environment (the right
operand of `&&` when the left one is typed `false`, a branch of an `if` whose
condition is decided) does not have to be safe. -/

/-- An annotation of a node: dead, or typed as the boolean `b` (`tt` when
    `b`) by a typing that is safe. -/
public def annIs (b : Bool) : Merged.Ann → Bool
  | none => true
  | some (.ok s) =>
    s.safe &&
    match s.ty, b with
    | .bool .tt, true => true
    | .bool .ff, false => true
    | _, _ => false
  | some (.error _) => false

/-- `some b` if `m` is typed `b`, by a safe typing, in every environment that
    evaluates it. -/
public def foldB (m : Merged.MTypedExpr) : Option Bool :=
  if m.anns.all (annIs true) then some true
  else if m.anns.all (annIs false) then some false
  else none

/-! ### Shared subexpressions

A node `m` whose first-evaluated descendant `s` (on its leftmost path,
`leftPath`) occurs again in `m` is compiled as `let s in m`: the code of `s`,
then the code of `m` with every occurrence of `s` replaced by `dup k`, a copy of
the cell `k` below the top, then `nip`, which drops the value of `s` from under
the result. Since `m` evaluates `s` before anything else, an error of `s` is an
error of `m`; and since `evaluate` is a function, every occurrence of `s` has
its value (`Thm/Compiler/CompileCorrect.lean`). The shared values are recorded
in `ctx`: the expression and its depth below the top of the stack. -/

mutual
/-- The number of subexpressions of `x` that are `e`. -/
public def occE (e : Expr) : Expr → Nat
  | x@(.lit _) | x@(.var _) => if x == e then 1 else 0
  | x@(.ite a b c) => (if x == e then 1 else 0) + occE e a + occE e b + occE e c
  | x@(.and a b) | x@(.or a b) | x@(.binaryApp _ a b) =>
      (if x == e then 1 else 0) + occE e a + occE e b
  | x@(.unaryApp _ a) | x@(.getAttr a _) | x@(.hasAttr a _) | x@(.extHasAttr a _ _) =>
      (if x == e then 1 else 0) + occE e a
  | x@(.set xs) | x@(.call _ xs) => (if x == e then 1 else 0) + occEList e xs
  | x@(.record axs) => (if x == e then 1 else 0) + occERec e axs

public def occEList (e : Expr) : List Expr → Nat
  | [] => 0
  | x :: xs => occE e x + occEList e xs

public def occERec (e : Expr) : List (Attr × Expr) → Nat
  | [] => 0
  | (_, x) :: axs => occE e x + occERec e axs
end

/-- The nodes `m` evaluates first, from its first child down. -/
public def leftPath : Merged.MTypedExpr → List Merged.MTypedExpr
  | .ite a _ _ _ | .and a _ _ | .or a _ _ | .unaryApp _ a _ | .binaryApp _ a _ _
  | .getAttr a _ _ | .hasAttr a _ _ | .extHasAttr a _ _ _ => a :: leftPath a
  | .set (a :: _) _ | .call _ (a :: _) _ => a :: leftPath a
  | .record ((_, a) :: _) _ => a :: leftPath a
  | _ => []

public theorem leftPath_lt : ∀ {m s : Merged.MTypedExpr}, s ∈ leftPath m → sizeOf s < sizeOf m
  | .ite a _ _ _, s, h | .and a _ _, s, h | .or a _ _, s, h | .unaryApp _ a _, s, h
  | .binaryApp _ a _ _, s, h | .getAttr a _ _, s, h | .hasAttr a _ _, s, h
  | .extHasAttr a _ _ _, s, h | .set (a :: _) _, s, h | .call _ (a :: _) _, s, h
  | .record ((_, a) :: _) _, s, h => by
    simp only [leftPath, List.mem_cons] at h
    rcases h with rfl | h
    · simp; omega
    · have := leftPath_lt h; simp; omega
  | .lit _ _, s, h | .var _ _, s, h | .set [] _, s, h | .call _ [] _, s, h | .record [] _, s, h => by
    simp [leftPath] at h

/-- A node worth sharing: more than one instruction, and not a connective
    (`&&`, `||`, `if`), whose occurrences would be costly to count. -/
public def worth : Merged.MTypedExpr → Bool
  | .lit _ _ | .var _ _ | .and _ _ _ | .or _ _ _ | .ite _ _ _ _ => false
  | _ => true

/-- The literal `true`, or a node the typing decides is `true` (`foldB`).
    `true && b` and `b && true` compile to the code of `b`: where `b` is a
    boolean they evaluate as `b`, and where it is not, Cedar's result is a type
    error, which the code need not reproduce (`Thm/Compiler/CompileCorrect.lean`).
    The scopes `principal`, `action` and `resource` of a policy, and its
    condition `true`, are such literals in `Policy.toExpr`; a scope such as
    `principal is User` is decided in the environments whose principal type is
    `User`. -/
public def isTrue : Merged.MTypedExpr → Bool
  | .lit (.bool true) _ => true
  | m => foldB m == some true

/-- The literal `false`, or a node the typing decides is `false`. `false || b`
    and `b || false` compile to the code of `b`, as `true && b` does. -/
public def isFalse : Merged.MTypedExpr → Bool
  | .lit (.bool false) _ => true
  | m => foldB m == some false

/-- The shared values on the stack: the expression and its depth below the top. -/
public abbrev SCtx := List (Expr × Nat)

/-- The shared values after one more cell is pushed. -/
public def shift (ctx : SCtx) : SCtx := ctx.map fun p => (p.1, p.2 + 1)

/-- The depth of the shared value of `x`, if any. -/
public def lookupS (ctx : SCtx) (x : Expr) : Option Nat :=
  (ctx.find? (·.1 == x)).map (·.2)

/-- The nodes of the leftmost path of `m` to share: above the first node that is
    shared already, worth it, live and occurring again in `m`; the deepest
    first. Below a shared node, the first occurrence of a node is not compiled
    (the shared node is a `dup`), so sharing it may not save anything
    (`Thm/Compiler/Size.lean`). -/
public def cands (ctx : SCtx) (m : Merged.MTypedExpr) : List { s // s ∈ leftPath m } :=
  let em := Merged.MTypedExpr.untyped m
  (((leftPath m).attach.takeWhile fun s => (lookupS ctx (Merged.MTypedExpr.untyped s.1)).isNone).filter fun s =>
    worth s.1 && !s.1.deadEverywhere && (foldB s.1).isNone &&
      2 ≤ occE (Merged.MTypedExpr.untyped s.1) em).reverse

/-- `lookupS ctx (MTypedExpr.untyped m)`, without computing `MTypedExpr.untyped m` when nothing is
    shared. -/
@[inline] public def lookupM (ctx : SCtx) (m : Merged.MTypedExpr) : Option Nat :=
  match ctx with
  | [] => none
  | _ => lookupS ctx (Merged.MTypedExpr.untyped m)

public theorem lookupM_eq (ctx : SCtx) (m : Merged.MTypedExpr) :
    lookupM ctx m = lookupS ctx (Merged.MTypedExpr.untyped m) := by
  unfold lookupM lookupS; split <;> simp_all

/-! ### Jumping code

The code of a condition that is only branched on (the condition of an `if`, the
left side of `&&` and `||`) does not need its value on the stack: `condAt`
compiles it to code that jumps to a target when it evaluates to `on` and falls
through to its end otherwise, with the stack as before. A `&&` or `||` node
then needs no `jmp`/`pushBool` of its own: `a && b && c` on `false` jumps from
the first false operand straight to the target. The target is not known when
the condition is compiled (it follows code compiled after it), so the code has
holes (`Slot.jf`, `Slot.jt`), filled by `fill` once it is: the length of the
code does not depend on the target. A node that `compileAt` would not compile
as its own node (dead, shared, or with shared descendants, `splits`) is its
value code followed by one conditional jump, as before. -/

/-- An instruction, or a conditional jump to the target of the code. -/
public inductive Slot where
  | ins (i : Instr)
  /-- `jmpIfFalse` to the target. -/
  | jf
  /-- `jmpIfTrue` to the target. -/
  | jt

/-- The code with its jumps to the target `l`. -/
public def fill (l : Nat) : List Slot → List Instr
  | [] => []
  | .ins i :: xs => i :: fill l xs
  | .jf :: xs => .jmpIfFalse l :: fill l xs
  | .jt :: xs => .jmpIfTrue l :: fill l xs

/-- `condAt` takes a `&&` or `||` node apart: it is compiled as its own node
    (`compileAt` would not bind, share or kill it), and neither side of a `&&`
    is the literal `true`. -/
public def splits (ctx : SCtx) (m : Merged.MTypedExpr) : Bool :=
  !m.deadEverywhere && (foldB m).isNone && (lookupM ctx m).isNone && (cands ctx m).isEmpty &&
    match m with
    | .and a b _ => !isTrue a && !isTrue b
    | .or a b _ => !isFalse a && !isFalse b
    | _ => false

mutual

public def compileAt (c : Ctx) (base : Nat) (m : Merged.MTypedExpr) (ctx : SCtx := []) : CompileM (Ctx × List Instr) :=
  if m.deadEverywhere then .ok (c, [.raise .typeError]) else
  match foldB m with
  | some b => .ok (c, [.pushBool b])
  | none =>
  match lookupM ctx m with
  | some k => .ok (c, [.dup k])
  | none => bindThen c base m ctx (cands ctx m)
  termination_by (sizeOf m, 2, 0)

/-- Jumping code for `m`, from index `base`: with its holes filled with `l`, it
    jumps to `l` when `m` evaluates to `on`, and reaches its end when `m`
    evaluates to `!on`, with the stack as before; it halts with the error of
    `m` (`Thm/Compiler/CompileCorrect.lean`, `cond_sim`).
    * `a && b`, jump on `false`: `a` and `b` both jump on `false`.
    * `a && b`, jump on `true`: `a` jumps on `false` past the code, then `b`
      jumps on `true`.
    * `a || b`: the same with `true` and `false` swapped. -/
public def condAt (c : Ctx) (base : Nat) (m : Merged.MTypedExpr) (ctx : SCtx) (on : Bool) :
    CompileM (Ctx × List Slot) :=
  match m with
  | .and a b anns =>
    if splits ctx (.and a b anns) then do
      let (c, ai) ← condAt c base a ctx false
      let (c, bi) ← condAt c (base + ai.length) b ctx on
      if on then .ok (c, (fill (base + ai.length + bi.length) ai).map .ins ++ bi)
      else .ok (c, ai ++ bi)
    else do
      let (c, mi) ← compileAt c base (.and a b anns) ctx
      .ok (c, mi.map .ins ++ [if on then .jt else .jf])
  | .or a b anns =>
    if splits ctx (.or a b anns) then do
      let (c, ai) ← condAt c base a ctx true
      let (c, bi) ← condAt c (base + ai.length) b ctx on
      if on then .ok (c, ai ++ bi)
      else .ok (c, (fill (base + ai.length + bi.length) ai).map .ins ++ bi)
    else do
      let (c, mi) ← compileAt c base (.or a b anns) ctx
      .ok (c, mi.map .ins ++ [if on then .jt else .jf])
  | m => do
    let (c, mi) ← compileAt c base m ctx
    .ok (c, mi.map .ins ++ [if on then .jt else .jf])
  termination_by (sizeOf m, 4, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; simp; omega)

/-- `let s₁ in … let sₙ in m`. -/
public def bindThen (c : Ctx) (base : Nat) (m : Merged.MTypedExpr) (ctx : SCtx) :
    List { s // s ∈ leftPath m } → CompileM (Ctx × List Instr)
  | [] => compileNode c base m ctx
  | s :: ss => do
    let (c, si) ← compileAt c base s.1 ctx
    let (c, ri) ← bindThen c (base + si.length) m ((Merged.MTypedExpr.untyped s.1, 0) :: shift ctx) ss
    .ok (c, si ++ ri ++ [.nip])
  termination_by ss => (sizeOf m, 1, ss.length)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.right; simp)
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; exact leftPath_lt (Subtype.property _))

public def compileNode (c : Ctx) (base : Nat) (m : Merged.MTypedExpr) (ctx : SCtx) : CompileM (Ctx × List Instr) :=
  match m with
  | .lit (.bool b) _        => .ok (c, [.pushBool b])
  | .lit (.int i) _         => .ok (c, [.pushInt i])
  | .lit (.string s) _      =>
      let (c, r) := internLit c (.str s)
      .ok (c, [.pushStr r])
  | .lit (.entityUID uid) _ =>
      let (c, r) := internLit c (.uid uid)
      .ok (c, [.pushUid r])
  | .var v _                => .ok (c, [.loadVar v])
  | .ite cnd thn els _      =>
      if isTrue cnd then compileAt c base thn ctx else
      if isFalse cnd then compileAt c base els ctx else do
      let (c, ci) ← condAt c base cnd ctx false
      let afterC := base + ci.length
      let (c, ti) ← compileAt c afterC thn ctx
      let afterT := afterC + ti.length + 1
      let (c, ei) ← compileAt c afterT els ctx
      let lend := afterT + ei.length
      .ok (c, fill afterT ci ++ ti ++ [.jmp lend] ++ ei)
  | .and a b _              =>
      if isTrue a then compileAt c base b ctx else
      if isTrue b then compileAt c base a ctx else do
      let (c, ai) ← condAt c base a ctx false
      let afterA := base + ai.length
      let (c, bi) ← compileAt c afterA b ctx
      let lfalse := afterA + bi.length + 1
      let lend := lfalse + 1
      .ok (c, fill lfalse ai ++ bi ++ [.jmp lend] ++ [.pushBool false])
  | .or a b _               =>
      if isFalse a then compileAt c base b ctx else
      if isFalse b then compileAt c base a ctx else do
      let (c, ai) ← condAt c base a ctx true
      let afterA := base + ai.length
      let (c, bi) ← compileAt c afterA b ctx
      let ltrue := afterA + bi.length + 1
      let lend := ltrue + 1
      .ok (c, fill ltrue ai ++ bi ++ [.jmp lend] ++ [.pushBool true])
  | .unaryApp op e _        => do
      let (c, ei) ← compileAt c base e ctx
      .ok (c, ei ++ [unaryInstr op])
  | .binaryApp op a b _     => do
      let (c, ai) ← compileAt c base a ctx
      let (c, bi) ← compileAt c (base + ai.length) b (shift ctx)
      .ok (c, ai ++ bi ++ [binaryInstr op])
  | .getAttr e a _          => do
      let (c, ei) ← compileAt c base e ctx
      .ok (c, ei ++ [.getAttr a (attrHint e a)])
  | .hasAttr e a _          => do
      let (c, ei) ← compileAt c base e ctx
      .ok (c, ei ++ [.hasAttr a])
  | .extHasAttr e a as _    => do
      let (c, ei) ← compileAt c base e ctx
      .ok (c, ei ++ [.hasAttrs a as])
  | .set es _               => do
      let (bodies, (_, c, _)) ← (es.mapM₁ fun x => compileOne x.val).run (base, c, ctx)
      .ok (c, bodies.flatten ++ [Instr.mkSet es.length])
  | .record axs _           => do
      let (bodies, (_, c, _)) ← (axs.mapM₁ fun x => compileOne x.val.2).run (base, c, ctx)
      .ok (c, bodies.flatten ++ [Instr.mkRecord (axs.map Prod.fst)])
  | .call xfn args _        => do
      match extOpOf xfn args.length with
      | some ops => do
          let (bodies, (_, c, _)) ← (args.mapM₁ fun x => compileOne x.val).run (base, c, ctx)
          .ok (c, bodies.flatten ++ ops)
      | none =>
          match xfn, args with
          | .decimal,  [.lit (.string s) _] => foldParsed c (Ext.Decimal.parse s)
          | .datetime, [.lit (.string s) _] => foldParsedDt c (Ext.Datetime.parse s)
          | .duration, [.lit (.string s) _] => foldParsedDur c (Ext.Datetime.Duration.parse s)
          | .ip,       [.lit (.string s) _] => foldParsedIp c (Ext.IPAddr.ip s)
          | _, _ => .error "extension constructor requires a literal string argument"
  termination_by (sizeOf m, 0, 0)
  decreasing_by
    all_goals simp_wf
    all_goals apply Prod.Lex.left
    all_goals
      first
      | omega
      | (have hmem := List.sizeOf_lt_of_mem x.property
         omega)
      | (obtain ⟨⟨a, b⟩, hx⟩ := x
         have hmem := List.sizeOf_lt_of_mem hx
         simp only [Prod.mk.sizeOf_spec] at hmem ⊢
         omega)

/-- Compile one element of a list case. Threads the running instruction index
    (`base`), the literal context and the shared values through `StateT`, so
    elements compile back to back; each element's value is one more cell above
    the shared values of the next. -/
public def compileOne (m : Merged.MTypedExpr) : StateT (Nat × Ctx × SCtx) CompileM (List Instr) := do
  let (base, c, ctx) ← get
  let (c, ei) ← compileAt c base m ctx
  set (base + ei.length, c, shift ctx)
  pure ei
  termination_by (sizeOf m, 3, 0)

end

end Compiler

/-- `Compiler.compileAt` on a literal table: the code of one expression, from
    index `base`. This is how the assembler (`Exec/Assemble.lean`) compiles the
    expressions of a program. -/
public def compileExpr (lits : Array Lit) (base : Nat) (m : Merged.MTypedExpr) :
    CompileM (Array Lit × List Instr) :=
  (fun r => (r.1.lits, r.2)) <$> Compiler.compileAt ⟨lits⟩ base m

/-- `Compiler.internLit` on a literal table. -/
public def internLitA (lits : Array Lit) (l : Lit) : Array Lit × Nat :=
  let r := Compiler.internLit ⟨lits⟩ l
  (r.1.lits, r.2)

/-- Compile a merged typed expression (the typing of an expression in every
    request environment of a schema) to one program, valid for requests of every
    environment, plus its literal table. Appends `ret`. -/
public def compile (m : Merged.MTypedExpr) : CompileM Compiled := do
  let (c, body) ← Compiler.compileAt {} 0 m
  .ok { instrs := (body ++ [Instr.ret]).toArray, lits := c.lits }

end Cedarc