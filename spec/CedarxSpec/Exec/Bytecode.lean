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
  CedarxSpec.Exec.Bytecode — flat bytecode ISA (`docs/BYTECODE_DESIGN.md` §2, §4.1).

  A `Program` is a flat `Array Instr` executed by a program counter. Structured
  control flow in `Expr` (`ite`, and the short-circuit of `and`/`or`) compiles to
  conditional and unconditional jumps. Each extension function has its own
  opcode (`docs/BYTECODE_DESIGN.md` §5.4).
-/
module

public import Cedar.Spec.Expr
public import Cedar.Spec.Value
public import Cedar.Spec.ExtFun
public import CedarxSpec.Exec.Arena
public import Cedar.Spec.Request

namespace Cedarx

open Cedar.Spec

/-- Extension opcodes: one per extension function that is not a constructor.
    Decimals, datetimes and durations are `Int64`s with their own tags, so each
    is integer work on the payload. -/
public inductive ExtOp where
  | offset          -- datetime + duration  (integer add on ms)
  | durationSince   -- datetime - datetime   (integer sub)
  | decimalLt       -- decimal comparisons (integer compare)
  | decimalLe
  | decimalGt
  | decimalGe
  | toMilliseconds  -- duration -> long, the same ms
  | toSeconds       -- duration -> long, ms / 1000 (truncating)
  | toMinutes       -- ms / 60000
  | toHours         -- ms / 3600000
  | toDays          -- ms / 86400000
  | toTime          -- datetime -> duration since midnight (non-negative)
  | toDate          -- datetime -> datetime at midnight (can overflow)
  | isIpv4          -- ip predicates, on the packed ip value
  | isIpv6
  | isLoopback
  | isMulticast
  | isInRange (n : Nat)  -- target then `n - 1` ranges; `n` is the operand count
deriving Repr, Inhabited, DecidableEq

/-- The extension function of an opcode. -/
@[expose] public def ExtOp.fn : ExtOp → ExtFun
  | .offset => .offset
  | .durationSince => .durationSince
  | .decimalLt => .lessThan
  | .decimalLe => .lessThanOrEqual
  | .decimalGt => .greaterThan
  | .decimalGe => .greaterThanOrEqual
  | .toMilliseconds => .toMilliseconds
  | .toSeconds => .toSeconds
  | .toMinutes => .toMinutes
  | .toHours => .toHours
  | .toDays => .toDays
  | .toTime => .toTime
  | .toDate => .toDate
  | .isIpv4 => .isIpv4
  | .isIpv6 => .isIpv6
  | .isLoopback => .isLoopback
  | .isMulticast => .isMulticast
  | .isInRange _ => .isInRange

/-- Where `getAttr` may find its attribute in the record it reads: a guess
    the compiler makes from the schema, which the Rust VM probes before its
    binary search (`mem::rec_find_at`). No semantics reads it, so a wrong guess
    costs time only. `ety t` is a guess still to be made, from the attributes
    of entity type `t` in the schema (`Cedarc.resolveHints`); the loader treats
    it as `none`. -/
public inductive AttrHint where
  | none
  | pos (i : Nat)
  | ety (t : EntityType)
deriving Repr, Inhabited, DecidableEq

/-- The operand `getatr` carries for a hint: the position, or `2^32 - 1` for
    no guess. -/
public def AttrHint.word : AttrHint → Nat
  | .pos i => if i < 4294967295 then i else 4294967295
  | _ => 4294967295

/-- The UID a request variable holds: the principal, the action or the resource.
    `jmpAct` on `context` faults. -/
@[expose] public def varUid (req : Request) : Var → Option EntityUID
  | .principal => some req.principal
  | .action    => some req.action
  | .resource  => some req.resource
  | .context   => none

/-- A single bytecode instruction. Jump targets are absolute instruction
    indices. String, UID and IP literals are indices into the compiler's literal
    table (`Compiled.lits`); `CedarxSpec/Exec/Load.lean` seeds that table into the arena and
    resolves each index to a packed `Ref`. -/
public inductive Instr where
  | pushBool   (b : Bool)
  | pushInt    (i : Int64)
  | pushNum    (k : NumKind) (i : Int64)   -- a decimal, datetime or duration literal
  | pushStr    (lit : Nat)
  | pushUid    (lit : Nat)
  | pushIp     (lit : Nat)
  | loadVar    (v : Var)
  | jmp        (target : Nat)
  | jmpIfFalse (target : Nat)
  | jmpIfTrue  (target : Nat)
  -- jump on the request variable `v` (the action, the principal or the
  -- resource): to the target of the first entry of `tbl` whose literal (a UID)
  -- is its UID, else to `dflt` (`InstrSem.actTarget`). On `context` it faults.
  | jmpAct     (v : Var) (tbl : List (Nat × Nat)) (dflt : Nat)
  -- unary (apply₁)
  | not
  | neg
  | isEmpty
  | isType     (ety : EntityType)
  | like       (p : Pattern)
  -- binary scalar (apply₂)
  | eq
  | less
  | lessEq
  | add
  | sub
  | mul
  -- binary set / hierarchy
  | mem
  | contains
  | containsAll
  | containsAny
  -- tags
  | hasTag
  | getTag
  -- attributes
  | getAttr    (a : Attr) (h : AttrHint)
  | hasAttr    (a : Attr)
  | hasAttrs   (a : Attr) (as : List Attr)
  -- composite construction
  | mkSet      (n : Nat)
  | mkRecord   (keys : List Attr)
  -- extension op
  | ext        (op : ExtOp)
  -- halt with a runtime error the compiler detected statically. The evaluator
  -- raises the same error at the same point, so this is sound; it lets the
  -- compiler (and a later policy-skip pass) avoid executing doomed code.
  | raise      (e : Error)
  -- shared subexpressions (`CedarcSpec/Exec/Compiler.lean`): a copy of the stack cell
  -- `k` below the top (`0` is the top), and the top with the cell below it
  -- removed
  | dup        (k : Nat)
  | nip
  | ret
  -- program structure (`Semantics/ProgSem.lean`). None of these knows about
  -- policies: a program writes status bytes into an array of result slots,
  -- installs an error handler around a piece of code, reads a stack cell, and
  -- ends. The expression-level machine (`exec1`) does not execute them.
  | setRes     (k : Nat)     -- pop a boolean; slot `k` := 1 or 0
  | setErr     (k : Nat)     -- slot `k` := the status of the last caught error
  | tryBeg     (target : Nat) -- install a handler at `target` for the current stack height
  | tryEnd                   -- remove the handler
  | pick       (d : Nat)     -- push a copy of the stack cell at depth `d` from the bottom
  | halt                     -- end the program
deriving Repr, Inhabited, DecidableEq

/-- `e` is one of the six errors of `evaluate` on an `Expr`, not a `cstError`, which only the
    CST semantics raises (`Thm/Semantics/AstError.lean`). -/
@[expose] public def isAstError : Error → Bool
  | .cstError _ => false
  | _ => true

/-- The status byte of a Cedar error, as `setErr` stores it: a result slot holds
    0 (false), 1 (true) or `errStatus e`. -/
public def errStatus : Error → UInt8
  | .entityDoesNotExist => 2
  | .attrDoesNotExist => 3
  | .tagDoesNotExist => 4
  | .typeError => 5
  | .arithBoundsError => 6
  | .extensionError => 7
  | .cstError _ => 7

/-- A compiled program: a flat instruction array. -/
public abbrev Program := Array Instr

/-- A literal that must be materialized in the arena before the program runs.
    The compiler collects these; the runtime seeds them into the arena and the
    compiler emits a `push` referring to the seeded ref. -/
public inductive Lit where
  | str (s : String)
  | uid (uid : EntityUID)
  | ip (net : IPAddr)
deriving Repr, DecidableEq, Inhabited

/-- Compiler output: the instruction stream plus the table of arena literals it
    references (by position: literal `i` is seeded at arena ref `i`). -/
public structure Compiled where
  instrs : Array Instr
  lits   : Array Lit
deriving Repr, Inhabited

/-- A program (`Semantics/ProgSem.lean`): the instructions, the literal table
    and the number of result slots. -/
public structure CompiledProg where
  instrs : Array Instr
  lits   : Array Lit
  nres   : Nat
deriving Repr, Inhabited

end Cedarx
