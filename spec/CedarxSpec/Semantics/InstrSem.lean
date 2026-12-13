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
  CedarxSpec.Semantics.InstrSem — reference semantics of the compiler
  ISA (`Bytecode.Instr`) over abstract machine states.

  This is the meaning of a `Compiled` program, independent of the packed VM. The
  state is a program counter and a stack of Cedar `Value`s; entities are Cedar
  `Entities`; operators are Cedar's own `apply₁`/`apply₂`/`getAttr`/`hasAttr`/
  `hasAttrs`/`call`. Nothing about the packed layout (tags, arena offsets, the
  store index) appears here.

  The stack holds Cedar values, extension values included. `erase` rebuilds
  sets with `Set.make` (so a set on the stack is sorted and duplicate-free, as
  the VM's are) and is the identity on everything else. An extension opcode is
  Cedar's `call` of its function (`extCall`).

  Outcomes:
  - `ok v`, `err e`: what Cedar would report (`v` erased).
  - `fault`: the machine is stuck — wrong operand shape, stack underflow, a
    jump or literal index out of range. Cedar's `typeError` is mapped here too,
    since the only way Cedar's operators raise it is a wrong operand shape.
    Compiled well-typed programs are meant never to reach it.
  - `outOfFuel`: `exec` ran out of steps. Not a verdict; see `Evaluates`.

  Two layers then refine this semantics, and are proved separately:
  - compiler correctness: `evaluate e` vs `Evaluates (compile (merge e ts))`;
  - VM correctness: the packed semantics (`Semantics/PackedSem.lean`, equal to the
    executable `go` by `Thm/VM/Refines.lean`) on `toPacked c` vs `Evaluates c`.
  A program transformation (peephole, constant folding, …) is correct when it
  preserves `Evaluates` (`Equiv`) or only removes faults (`Refines`), which can
  be shown here without involving the packed representation.

  Definitions and small structural lemmas only. Nothing here is executed, and
  it is connected to the compiler and to the VM by proof only, not by testing.
-/
module

public import CedarxSpec.Exec.Bytecode
public import Cedar.Spec.Evaluator
public import Cedar.Spec.ExtFun

namespace Cedarx.InstrSem

open Cedar.Spec
open Cedar.Data

/-! ### Erased values -/

mutual
/-- Rebuild every set with `Set.make`, so it is sorted and duplicate-free; the
    identity on every other value. -/
public def erase : Value → Value
  | .prim p              => .prim p
  | .ext x               => .ext x
  | .set (.mk vs)        => .set (Set.make (eraseList vs))
  | .record (.mk kvs)    => .record (.mk (eraseFields kvs))

public def eraseList : List Value → List Value
  | []      => []
  | v :: vs => erase v :: eraseList vs

public def eraseFields : List (Attr × Value) → List (Attr × Value)
  | []            => []
  | (k, v) :: kvs => (k, erase v) :: eraseFields kvs
end

/-! ### Machine -/

/-- Read-only context: the program, its literal table, the request and the
    entities. -/
public structure Env where
  prog : Program
  lits : Array Lit
  req  : Request
  es   : Entities

/-- Abstract machine state. The head of `stack` is the top. -/
public structure State where
  pc    : Nat
  stack : List Value

/-- Terminal outcome of a run. -/
public inductive Outcome where
  | ok (v : Value)
  | err (e : Error)
  | fault
  | outOfFuel
deriving Repr, DecidableEq, Inhabited

/-- Result of one instruction. -/
public inductive StepResult where
  | next (s : State)
  | halt (o : Outcome)

/-- The value of a request variable. -/
public def varValue (req : Request) : Var → Value
  | .principal => .prim (.entityUID req.principal)
  | .action    => .prim (.entityUID req.action)
  | .resource  => .prim (.entityUID req.resource)
  | .context   => erase (.record req.context)

/-- The value of literal-table entry `l`, if it has the expected kind. -/
public def strLit (lits : Array Lit) (l : Nat) : Option Value :=
  match lits[l]? with | some (.str s) => some (.prim (.string s)) | _ => none
public def uidLit (lits : Array Lit) (l : Nat) : Option Value :=
  match lits[l]? with | some (.uid u) => some (.prim (.entityUID u)) | _ => none
public def ipLit (lits : Array Lit) (l : Nat) : Option Value :=
  match lits[l]? with | some (.ip net) => some (.ext (.ipaddr net)) | _ => none

/-- Number of stack operands of an extension opcode. -/
public def extArity : ExtOp → Nat
  | .offset | .durationSince | .decimalLt | .decimalLe | .decimalGt | .decimalGe => 2
  | .isInRange n => n
  | _ => 1

/-- An extension opcode on its operands (in evaluation order): Cedar's `call` of
    its function. -/
public def extCall (op : ExtOp) (vs : List Value) : Result Value := call op.fn vs

/-- Finish an instruction that computed `r` after popping its operands, leaving
    `rest`: push the erased value and fall through, or halt. -/
public def finish (s : State) (rest : List Value) : Result Value → StepResult
  | .ok v              => .next { pc := s.pc + 1, stack := erase v :: rest }
  | .error .typeError  => .halt .fault
  | .error e           => .halt (.err e)

/-- Push `v` and fall through. -/
public def push (s : State) (v : Value) : StepResult :=
  .next { pc := s.pc + 1, stack := v :: s.stack }

/-- Push an optional value; `none` (bad literal index) is a fault. -/
public def pushLit (s : State) : Option Value → StepResult
  | some v => push s v
  | none   => .halt .fault

/-- A unary instruction: Cedar's `apply₁ op` on the top of the stack. -/
public def unary (s : State) (op : UnaryOp) : StepResult :=
  match s.stack with
  | v :: rest => finish s rest (apply₁ op v)
  | []        => .halt .fault

/-- A binary instruction: Cedar's `apply₂ op` on the two topmost values (the
    deeper one is the left operand). -/
public def binary (env : Env) (s : State) (op : BinaryOp) : StepResult :=
  match s.stack with
  | v₂ :: v₁ :: rest => finish s rest (apply₂ op v₁ v₂ env.es)
  | _                => .halt .fault

/-- A conditional jump: pop a boolean, jump to `t` when it equals `when`. -/
public def jumpIf (s : State) (when : Bool) (t : Nat) : StepResult :=
  match s.stack with
  | .prim (.bool b) :: rest => .next { pc := if b == when then t else s.pc + 1, stack := rest }
  | _                       => .halt .fault

/-- The target of `jmpAct tbl d` on the action `a`: the target of the first
    entry whose literal is `a`, `d` if there is none. A literal that is not a
    UID, before the entry that matches, is a fault (`none`). -/
public def actTarget (lits : Array Lit) (a : EntityUID) : List (Nat × Nat) → Nat → Option Nat
  | [], d => some d
  | (l, t) :: tbl, d =>
    match lits[l]? with
    | some (.uid u) => if u = a then some t else actTarget lits a tbl d
    | _ => none

/-- Pop `n` values, returned in push (evaluation) order, plus the rest. -/
public def popN (n : Nat) (stack : List Value) : Option (List Value × List Value) :=
  if n ≤ stack.length then some ((stack.take n).reverse, stack.drop n) else none

/-- One instruction. -/
public def exec1 (env : Env) (s : State) : Instr → StepResult
  | .pushBool b   => push s (.prim (.bool b))
  | .pushInt i    => push s (.prim (.int i))
  | .pushNum k i  => push s (k.value i)
  | .pushStr l    => pushLit s (strLit env.lits l)
  | .pushUid l    => pushLit s (uidLit env.lits l)
  | .pushIp l     => pushLit s (ipLit env.lits l)
  | .loadVar v    => push s (varValue env.req v)
  | .jmp t        => .next { s with pc := t }
  | .jmpIfFalse t => jumpIf s false t
  | .jmpIfTrue t  => jumpIf s true t
  | .jmpAct v tbl d =>
    match varUid env.req v with
    | some a =>
      match actTarget env.lits a tbl d with
      | some t => .next { s with pc := t }
      | none   => .halt .fault
    | none => .halt .fault
  | .not          => unary s .not
  | .neg          => unary s .neg
  | .isEmpty      => unary s .isEmpty
  | .isType ety   => unary s (.is ety)
  | .like p       => unary s (.like p)
  | .eq           => binary env s .eq
  | .less         => binary env s .less
  | .lessEq       => binary env s .lessEq
  | .add          => binary env s .add
  | .sub          => binary env s .sub
  | .mul          => binary env s .mul
  | .mem          => binary env s .mem
  | .contains     => binary env s .contains
  | .containsAll  => binary env s .containsAll
  | .containsAny  => binary env s .containsAny
  | .hasTag       => binary env s .hasTag
  | .getTag       => binary env s .getTag
  | .getAttr a _  =>
    match s.stack with
    | v :: rest => finish s rest (getAttr v a env.es)
    | []        => .halt .fault
  | .hasAttr a    =>
    match s.stack with
    | v :: rest => finish s rest (hasAttr v a env.es)
    | []        => .halt .fault
  | .hasAttrs a as =>
    match s.stack with
    | v :: rest => finish s rest (Cedar.Spec.hasAttrs v a as env.es)
    | []        => .halt .fault
  | .mkSet n      =>
    match popN n s.stack with
    | some (vs, rest) => .next { pc := s.pc + 1, stack := .set (Set.make vs) :: rest }
    | none            => .halt .fault
  | .mkRecord ks  =>
    match popN ks.length s.stack with
    | some (vs, rest) => .next { pc := s.pc + 1, stack := .record (Map.make (ks.zip vs)) :: rest }
    | none            => .halt .fault
  | .ext op       =>
    match popN (extArity op) s.stack with
    | some (vs, rest) => finish s rest (extCall op vs)
    | none            => .halt .fault
  | .raise e      => .halt (.err e)
  | .dup k        =>
    match s.stack[k]? with
    | some v => push s v
    | none   => .halt .fault
  | .nip          =>
    match s.stack with
    | v :: _ :: rest => .next { pc := s.pc + 1, stack := v :: rest }
    | _              => .halt .fault
  | .ret          =>
    match s.stack with
    | v :: _ => .halt (.ok v)
    | []     => .halt .fault
  -- the program-structure instructions belong to the program machine
  -- (`Semantics/ProgSem.lean`); inside an expression they are stuck
  | .setRes _     => .halt .fault
  | .setErr _     => .halt .fault
  | .tryBeg _     => .halt .fault
  | .tryEnd       => .halt .fault
  | .pick _       => .halt .fault
  | .halt         => .halt .fault

/-- The program-structure instructions, which `exec1` does not execute. -/
@[expose] public def exec1_stuck : Instr → Bool
  | .setRes _ | .setErr _ | .tryBeg _ | .tryEnd | .pick _ | .halt => true
  | _ => false

public theorem exec1_of_stuck {env : Env} {s : State} {i : Instr} (h : exec1_stuck i = true) :
    exec1 env s i = .halt .fault := by
  cases i <;> simp_all [exec1_stuck, exec1]

/-- One step: fetch the instruction at `pc`; running off the program is a fault. -/
public def step (env : Env) (s : State) : StepResult :=
  match env.prog[s.pc]? with
  | some i => exec1 env s i
  | none   => .halt .fault

/-- Run for at most `fuel` steps. -/
public def exec (fuel : Nat) (env : Env) (s : State) : Outcome :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match step env s with
    | .next s' => exec fuel env s'
    | .halt o  => o

/-- The environment of a compiled program on a request and entities. -/
public def Env.of (c : Compiled) (req : Request) (es : Entities) : Env :=
  { prog := c.instrs, lits := c.lits, req, es }

/-- Run a compiled program from `pc = 0` with an empty stack. -/
public def run (fuel : Nat) (c : Compiled) (req : Request) (es : Entities) : Outcome :=
  exec fuel (Env.of c req es) { pc := 0, stack := [] }

/-- `c` terminates on `req`/`es` with outcome `o` (which is a verdict, not fuel
    exhaustion). Unique by `evaluates_unique`. -/
public def Evaluates (c : Compiled) (req : Request) (es : Entities) (o : Outcome) : Prop :=
  ∃ fuel, run fuel c req es = o ∧ o ≠ .outOfFuel

/-- `c₁` and `c₂` have the same meaning on every request and entity store. -/
public def Equiv (c₁ c₂ : Compiled) : Prop :=
  ∀ req es o, Evaluates c₁ req es o ↔ Evaluates c₂ req es o

/-- `c₂` refines `c₁`: wherever `c₁` produces a verdict other than `fault`,
    `c₂` produces the same one. `c₂` may do anything where `c₁` faults, e.g. an
    optimization that relies on the program being well-typed. -/
public def Refines (c₁ c₂ : Compiled) : Prop :=
  ∀ req es o, o ≠ .fault → Evaluates c₁ req es o → Evaluates c₂ req es o

/-! ### Basic properties -/

/-- More fuel does not change a verdict. -/
public theorem exec_add (env : Env) :
    ∀ (n k : Nat) (s : State), exec n env s ≠ .outOfFuel → exec (n + k) env s = exec n env s := by
  intro n
  induction n with
  | zero => intro k s h; simp [exec] at h
  | succ n ih =>
    intro k s h
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [exec] at h ⊢
    split
    · next s' hs => rw [hs] at h; simp only at h; exact ih k s' h
    · rfl

/-- A program has at most one verdict on a given request and entity store. -/
public theorem evaluates_unique {c : Compiled} {req : Request} {es : Entities} {o₁ o₂ : Outcome}
    (h₁ : Evaluates c req es o₁) (h₂ : Evaluates c req es o₂) : o₁ = o₂ := by
  obtain ⟨n₁, e₁, ne₁⟩ := h₁
  obtain ⟨n₂, e₂, ne₂⟩ := h₂
  simp only [run] at e₁ e₂
  have a₁ := exec_add (Env.of c req es) n₁ n₂ _ (e₁ ▸ ne₁)
  have a₂ := exec_add (Env.of c req es) n₂ n₁ _ (e₂ ▸ ne₂)
  rw [Nat.add_comm] at a₂
  rw [← e₁, ← e₂, ← a₁, a₂]

public theorem Equiv.refl (c : Compiled) : Equiv c c := fun _ _ _ => Iff.rfl

public theorem Equiv.symm {c₁ c₂ : Compiled} (h : Equiv c₁ c₂) : Equiv c₂ c₁ :=
  fun req es o => (h req es o).symm

public theorem Equiv.trans {c₁ c₂ c₃ : Compiled} (h₁ : Equiv c₁ c₂) (h₂ : Equiv c₂ c₃) :
    Equiv c₁ c₃ :=
  fun req es o => (h₁ req es o).trans (h₂ req es o)

public theorem Refines.refl (c : Compiled) : Refines c c := fun _ _ _ _ h => h

public theorem Refines.trans {c₁ c₂ c₃ : Compiled} (h₁ : Refines c₁ c₂) (h₂ : Refines c₂ c₃) :
    Refines c₁ c₃ :=
  fun req es o hf h => h₂ req es o hf (h₁ req es o hf h)

public theorem Equiv.refines {c₁ c₂ : Compiled} (h : Equiv c₁ c₂) : Refines c₁ c₂ :=
  fun req es o _ h₁ => (h req es o).1 h₁

end Cedarx.InstrSem
