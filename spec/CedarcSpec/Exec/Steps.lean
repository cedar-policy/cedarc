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
  CedarcSpec.Exec.Steps — the fixed sequences of optimization passes that the compiler runs, as plain
  functions (`docs/COMPILER_PASSES.md` §5).

  There is one sequence per level and path. Level 0 (a policy with its merged typing):
  `fullPolicy` for the full program and `decisionPolicy` for the decision program. Level 1
  (the items of the decision program): `decisionItems`. Level 3 (the code): `decisionCode3` (`mergeAction`) and `fullCode3` (no step). Level 4 (the
  assembled program, both paths): `progCode` (`dropNopJumps`). The sequence is written here once;
  `OptPasses.lean` states the same order as lists of `Step`s (`fullPolicySteps`,
  `decisionPolicySteps`, `decisionItemSteps`) and proves that each list runs to the function
  below (`fullPolicySteps_run` and its siblings), so a different order on either side does not
  prove. The Rust compiler's `steps.rs` has the same functions in the same order.

  To add a step: add its function to `Exec/Rewrite.lean` (or reuse one), call it here in
  its place in the sequence, and add its `Step` to the list in `OptPasses.lean`.
-/
module

public import CedarcSpec.Exec.Rewrite
public import CedarcSpec.Exec.FullPath
public import CedarcSpec.Exec.DecisionPath
public import CedarcSpec.Exec.Simplify
public import CedarxSpec.Exec.Bytecode

namespace Cedarc.Steps
open Cedar.Spec Cedarc Cedarc.Pass

/-- Level 0, full program: the policy with its typing through the steps, in order. -/
public def fullPolicy (envs : List Cedar.Validation.TypeEnv) (a : Policy × Merged.MTypedExpr) :
    Policy × Merged.MTypedExpr :=
  let a := Rewrite.retypeWith envs a
  Normalize.normMerged a.1 a.2

/-- Level 0, decision program. -/
public def decisionPolicy (envs : List Cedar.Validation.TypeEnv) (a : Policy × Merged.MTypedExpr) :
    Policy × Merged.MTypedExpr :=
  let a := Rewrite.retypeWith envs a
  Normalize.normMerged a.1 a.2

/-- Level 1, decision program: the items of the dispatch tree, through the steps, in order. -/
public def decisionItems (_envs : List Cedar.Validation.TypeEnv) (its : List Item) : List Item :=
  Rewrite.dropDom [] its

/-- Level 3, decision program: the code of the dispatch tree through the steps, in order. -/
public def decisionCode3 (c : IR.Code) : IR.Code :=
  IR.mergeAction c

/-- Level 3, full program: no steps yet. -/
public def fullCode3 (c : IR.Code) : IR.Code := c

/-- A level 0 sequence `f` on each policy with its typing. -/
public def policiesAll
    (f : List Cedar.Validation.TypeEnv → Policy × Merged.MTypedExpr → Policy × Merged.MTypedExpr)
    (envs : List Cedar.Validation.TypeEnv) (ps : Policies) (ms : List Merged.MTypedExpr) :
    List (Policy × Merged.MTypedExpr) :=
  (ps.zip ms).map (f envs)

/-- The code of the full program of the policies `ps` with their merged typings `ms`. -/
public def fullCode (envs : List Cedar.Validation.TypeEnv) (mode : FullPath.Mode)
    (ps : Policies) (ms : List Merged.MTypedExpr) : IR.Code :=
  fullCode3 (FullPath.codeOf envs mode (policiesAll fullPolicy envs ps ms))

/-- The code of the decision program of the policies `ps` with their merged typings `ms`. -/
public def decisionCode (envs : List Cedar.Validation.TypeEnv)
    (ps : Policies) (ms : List Merged.MTypedExpr) : IR.Code :=
  decisionCode3 (DecisionPath.lowerItems envs (decisionItems envs (index 0 (policiesAll decisionPolicy envs ps ms))))

/-! ### Level 4: deleting instructions

A step that deletes instructions moves every later one, so every target is remapped by the
number of kept positions below it. `deleteAt del` deletes the positions `del` and remaps: one
pass counts the kept positions (`prefixCounts`), one pass copies the kept instructions with
their targets remapped (`newPos`). Its proof (`OptPassesBytecode.lean`, `reloc_refines`) asks
only that each deleted instruction step to the next position and change nothing else. -/

section
open Cedarx

/-- The number of positions below `t` that satisfy `keep`. -/
public def cnt (keep : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => cnt keep t + (if keep t then 1 else 0)

/-- The instruction with its jump targets, its `jmpAct` table and its handler target mapped by `f`. -/
public def remapInstr (f : Nat → Nat) : Instr → Instr
  | .jmp t => .jmp (f t)
  | .jmpIfFalse t => .jmpIfFalse (f t)
  | .jmpIfTrue t => .jmpIfTrue (f t)
  | .jmpAct v tbl d => .jmpAct v (tbl.map fun x => (x.1, f x.2)) (f d)
  | .tryBeg t => .tryBeg (f t)
  | i => i

/-- The kept items of `range n`, mapped by `h`. -/
public def keptList {β : Type} (keep : Nat → Bool) (h : Nat → β) (n : Nat) : List β :=
  (List.range n).filterMap fun p => if keep p then some (h p) else none

/-- `pre[t]` is the number of positions below `t` that satisfy `keep`, for `t ≤ n`. -/
public def prefixCounts (keep : Nat → Bool) (n : Nat) : Array Nat :=
  (List.range n).foldl (fun acc p => acc.push (acc.getD p 0 + if keep p then 1 else 0)) #[0]

/-- The new position of the old position `t`: `pre[t]`, and past the end of the program
    every position is kept. -/
public def newPos (pre : Array Nat) (t : Nat) : Nat :=
  pre.getD t (pre.getD (pre.size - 1) 0 + (t + 1 - pre.size))

/-- The program with the positions `del` deleted and every target remapped. -/
public def deleteAt (del : Nat → Bool) (c : CompiledProg) : CompiledProg :=
  let keep := fun p => !del p
  let pre := prefixCounts keep c.instrs.size
  { c with instrs := (keptList keep
      (fun p => remapInstr (newPos pre) (c.instrs.getD p default)) c.instrs.size).toArray }

/-- The instruction at `p` is `jmp (p + 1)`, which the assembler emits for `T; jmp End; E:`
    when `E` is empty. -/
public def nopAt (instrs : Array Instr) (p : Nat) : Bool :=
  match instrs[p]? with
  | some (.jmp t) => t == p + 1
  | _ => false

/-- The program with every `jmp (pc + 1)` deleted. -/
public def dropNopJumps (c : CompiledProg) : CompiledProg := deleteAt (nopAt c.instrs) c

/-- Level 4, both paths: the assembled program through the steps, in order. -/
public def progCode (c : CompiledProg) : CompiledProg := dropNopJumps c

end

end Cedarc.Steps
