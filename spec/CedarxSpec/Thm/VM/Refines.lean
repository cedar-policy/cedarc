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
  CedarxSpec.Thm.VM.Refines — the fast executable loop `go` computes
  exactly the iteration of the single-step semantics `step` (`Semantics/PackedSem.lean`).

  `go` takes the machine state as separate arguments and tail-calls itself, which
  is what makes it fast; `step` is one instruction on a `Config` record, which is
  what makes it convenient to reason about. The proof is induction on fuel, then
  a case split on the instruction and on each inner match; every case closes by
  `simp_all` with the induction hypothesis because the two definitions call the
  same helpers with the same arguments.
-/
module

public import CedarxSpec.Semantics.PackedSem
import all CedarxSpec.Exec.VM
import all CedarxSpec.Semantics.PackedSem

namespace Cedarx.Packed

open Cedar.Spec

/-- `go` with separate arguments equals `pexec` on the corresponding `PConfig`. -/
public theorem go_eq_pexec (prog : PProgram) (req : Request) (store : Store) (seed : Arena) :
    ∀ (fuel : Nat) (res : Array UInt8) (hnd hsp : Nat) (err : UInt8) (pc sp : Nat) (tags : ByteArray)
      (pays : Array UInt64) (arena : Arena),
      go prog req store seed res hnd hsp err fuel pc sp tags pays arena =
        pexec fuel { prog, req, store } { core := { pc, sp, tags, pays, arena }, seed, res, hnd, hsp, err } := by
  intro fuel
  induction fuel with
  | zero => intro res hnd hsp err pc sp tags pays arena; simp [go, pexec]
  | succ n ih =>
    intro res hnd hsp err pc sp tags pays arena
    rw [go, pexec]
    simp only [pstep, pstepInstr, catchErr, stepInstr]
    cases hp : prog[pc]? with
    | none => simp
    | some instr =>
      cases instr
      case ldvar_ v =>
        cases v <;> simp only [] <;> (repeat' split) <;> simp_all
      all_goals (simp only [] <;> (repeat' split) <;> simp_all)

/-- The executable run equals the semantic run, outcome and final arena. -/
public theorem runProgFull_eq_semRunProg (prog : PProgram) (nres : Nat) (req : Request) (store : Store)
    (seed : Arena) : runProgFull prog nres req store seed = semRunProg prog nres req store seed := by
  simp only [runProgFull, semRunProg, PConfig.init]
  split
  · exact go_eq_pexec prog req store _ _ _ _ _ _ _ _ _ _ _
  · rfl

end Cedarx.Packed
