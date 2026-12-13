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
  CedarxSpec.Semantics.ProgSem — reference semantics of bytecode
  programs: the program machine.

  A program is a flat `Program` (`Bytecode.Instr`) run from `pc = 0`. The machine
  extends the expression-level machine (`InstrSem.exec1`) with four pieces of
  state and the six program-structure instructions:

  * `res`: an array of status bytes (the result slots), all `0` at the start.
    `setRes k` pops a boolean into slot `k` (`1` or `0`); `setErr k` stores the
    status of the last caught error.
  * `hnd`: at most one error handler, a target and the stack height at the
    time it was installed. `tryBeg t` installs one (it is stuck if one is
    already installed); `tryEnd` removes it. A Cedar error raised by an
    instruction while a handler is installed drops the stack to the handler's
    height, records `errStatus e` in `err`, removes the handler and jumps to
    the target. With no handler the run ends with the error.
  * `err`: the status of the last caught error.
  * `pick d` pushes a copy of the cell at depth `d` from the bottom of the stack,
    so that a value computed once can be read again.
  * `halt` ends the run with `done res`; `ret` ends it with the value on top of
    the stack (single-expression programs, `CedarcSpec/Exec/Compiler.lean`, `compile`).

  Every other instruction is `exec1`'s, on the program counter and the stack.
  Nothing here is about policies: a compiled policy set is a program whose
  result slots are the policies' statuses (`CedarcSpec/Exec/FullPath.lean`).

  A `fault` is a stuck machine; the packed VM may do anything there
  (`Thm/VM/ProgSim.lean`). `outOfFuel` is not a verdict.
-/
module

public import CedarxSpec.Semantics.InstrSem

namespace Cedarx.ProgSem

open Cedar.Spec
open Cedarx.InstrSem

/-- The program machine's state. The head of `stack` is the top. -/
public structure PState where
  pc    : Nat
  stack : List Value
  res   : Array UInt8
  hnd   : Option (Nat × Nat)
  err   : UInt8

/-- Terminal outcome of a program run. -/
public inductive POut where
  | ok (v : Value)
  | done (res : Array UInt8)
  | err (e : Error)
  | fault
  | outOfFuel
deriving Repr, DecidableEq, Inhabited

/-- Result of one step. -/
public inductive PStep where
  | next (s : PState)
  | halt (o : POut)

/-- The Cedar error `e`, raised by the instruction at `s`: caught by the
    handler if there is one, else the end of the run. -/
public def raise (s : PState) (e : Error) : PStep :=
  match s.hnd with
  | some (t, h) =>
    if h ≤ s.stack.length then
      .next { pc := t, stack := s.stack.drop (s.stack.length - h), res := s.res, hnd := none,
              err := errStatus e }
    else .halt .fault
  | none => .halt (.err e)

/-- An expression-level step at `s`. -/
public def lift (s : PState) : StepResult → PStep
  | .next s'         => .next { s with pc := s'.pc, stack := s'.stack }
  | .halt (.err e)   => raise s e
  | .halt (.ok v)    => .halt (.ok v)
  | .halt .fault     => .halt .fault
  | .halt .outOfFuel => .halt .fault

/-- One instruction. -/
@[expose] public def pstepI (env : Env) (s : PState) : Instr → PStep
  | .setRes k =>
    match s.stack with
    | .prim (.bool b) :: rest =>
      if k < s.res.size then
        .next { s with pc := s.pc + 1, stack := rest, res := s.res.set! k (if b then 1 else 0) }
      else .halt .fault
    | _ => .halt .fault
  | .setErr k =>
    if k < s.res.size then .next { s with pc := s.pc + 1, res := s.res.set! k s.err }
    else .halt .fault
  | .tryBeg t =>
    match s.hnd with
    | none   => .next { s with pc := s.pc + 1, hnd := some (t, s.stack.length) }
    | some _ => .halt .fault
  | .tryEnd => .next { s with pc := s.pc + 1, hnd := none }
  | .pick d =>
    match s.stack.reverse[d]? with
    | some v => .next { s with pc := s.pc + 1, stack := v :: s.stack }
    | none   => .halt .fault
  | .halt => .halt (.done s.res)
  | i => lift s (exec1 env ⟨s.pc, s.stack⟩ i)

/-- One step: fetch the instruction at `pc`; running off the program is a fault. -/
public def pstep (env : Env) (s : PState) : PStep :=
  match env.prog[s.pc]? with
  | some i => pstepI env s i
  | none   => .halt .fault

/-- Run for at most `fuel` steps. -/
public def pexec (fuel : Nat) (env : Env) (s : PState) : POut :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match pstep env s with
    | .next s' => pexec fuel env s'
    | .halt o  => o

/-- The initial state of a program with `nres` result slots. -/
public def PState.init (nres : Nat) : PState :=
  { pc := 0, stack := [], res := Array.replicate nres 0, hnd := none, err := 0 }

/-- The environment of a compiled program on a request and entities. -/
public def Env.ofProg (c : CompiledProg) (req : Request) (es : Entities) : Env :=
  { prog := c.instrs, lits := c.lits, req, es }

/-- Run a compiled program from its initial state. -/
public def prun (fuel : Nat) (c : CompiledProg) (req : Request) (es : Entities) : POut :=
  pexec fuel (Env.ofProg c req es) (PState.init c.nres)

/-- On an expression-level instruction, `pstepI` is `exec1` on the program
    counter and the stack. -/
public theorem pstepI_core {env : Env} {s : PState} {i : Instr} (h : exec1_stuck i = false) :
    pstepI env s i = lift s (exec1 env ⟨s.pc, s.stack⟩ i) := by
  cases i <;> simp_all [exec1_stuck, pstepI]

end Cedarx.ProgSem
