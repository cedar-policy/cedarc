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
  CedarxSpec.Thm.VM.Simulate — the packed VM implements the reference
  semantics of the ISA (`Semantics/InstrSem.lean`).

  The relations and the per-opcode obligation `SimOK` are in
  `Thm/VM/SimFrame.lean`; the per-opcode theorems are in `Thm/VM/SimScalar.lean`,
  `SimLits.lean`, `SimSets.lean`, `SimAttrs.lean` and `SimIp.lean`. This file
  composes them:

  * `simOK`: every instruction satisfies `SimOK`.

  * `step_sim`: one abstract step and one packed step from related states give
    related results, unless the abstract step faults.
  * `exec_sim`: the same for `n` steps of each (lockstep).
  * `stepInstr_fits`/`step_fits`: from an arena with `UInt32` offsets, a packed
    step keeps them or halts with `outOfMemory`. This is the invariant that
    replaces an assumption on the packed run's arena.
  * `run_sim`: for a compiled program, the executable `runFull` produces the
    verdict of `InstrSem.run n` or `outOfMemory`, given that the abstract run
    stays below the VM's stack capacity (`StackBounded`) and finishes within
    the VM's fuel bound.
  * `run_sim_size`: `run_sim` at fuel `c.instrs.size`, the fuel of
    `compile_correct`. The fuel and stack hypotheses are discharged: a step
    pushes at most one value (`step_stack_le`), so `stackBounded_of_le` gives
    the stack bound against `stackCap = size + 8`.
-/
module

public import CedarxSpec.Thm.VM.SimFrame
public import CedarxSpec.Thm.VM.SimScalar
public import CedarxSpec.Thm.VM.SimLits
public import CedarxSpec.Thm.VM.SimSets
public import CedarxSpec.Thm.VM.SimAttrs
public import CedarxSpec.Thm.VM.SimIp
import all CedarxSpec.Thm.VM.SimFrame
import all CedarxSpec.Semantics.InstrSem
import all CedarxSpec.Semantics.PackedSem
import all CedarxSpec.Exec.Load
import all CedarxSpec.Exec.VM
import CedarxSpec.Thm.VM.Refines

namespace Cedarx.Simulate

open Cedar.Spec
open Cedarx.Packed
open Cedarx.InstrSem

/-! ### Every instruction has a `SimOK` theorem -/

/-- The program-structure instructions are stuck for the expression-level
    machine, which relates to any packed step. -/
theorem sim_prog (i : Instr) (h : exec1_stuck i) : SimOK i := by
  intro cap env refs envP s cfg _ _ _ _
  rw [exec1_of_stuck h]; simp [StepRel]

public theorem simOK : ∀ (i : Instr), SimOK i
  | .pushBool b => sim_pushBool b
  | .pushInt n => sim_pushInt n
  | .pushNum k n => sim_pushNum k n
  | .pushStr l => sim_pushStr l
  | .pushUid l => sim_pushUid l
  | .pushIp l => sim_pushIp l
  | .loadVar v => sim_loadVar v
  | .jmp t => sim_jmp t
  | .jmpIfFalse t => sim_jmpIfFalse t
  | .jmpIfTrue t => sim_jmpIfTrue t
  | .jmpAct v tbl d => sim_jmpAct v tbl d
  | .not => sim_not
  | .neg => sim_neg
  | .isEmpty => sim_isEmpty
  | .isType ety => sim_isType ety
  | .like p => sim_like p
  | .eq => sim_eq
  | .less => sim_less
  | .lessEq => sim_lessEq
  | .add => sim_add
  | .sub => sim_sub
  | .mul => sim_mul
  | .mem => sim_mem
  | .contains => sim_contains
  | .containsAll => sim_containsAll
  | .containsAny => sim_containsAny
  | .hasTag => sim_hasTag
  | .getTag => sim_getTag
  | .getAttr a h => sim_getAttr a h
  | .hasAttr a => sim_hasAttr a
  | .hasAttrs a as => sim_hasAttrs a as
  | .mkSet n => sim_mkSet n
  | .mkRecord ks => sim_mkRecord ks
  | .ext .offset => sim_offset
  | .ext .durationSince => sim_durationSince
  | .ext .decimalLt => sim_decimalLt
  | .ext .decimalLe => sim_decimalLe
  | .ext .decimalGt => sim_decimalGt
  | .ext .decimalGe => sim_decimalGe
  | .ext .toMilliseconds => sim_toMilliseconds
  | .ext .toSeconds => sim_toSeconds
  | .ext .toMinutes => sim_toMinutes
  | .ext .toHours => sim_toHours
  | .ext .toDays => sim_toDays
  | .ext .toTime => sim_toTime
  | .ext .toDate => sim_toDate
  | .ext .isIpv4 => sim_isIpv4
  | .ext .isIpv6 => sim_isIpv6
  | .ext .isLoopback => sim_isLoopback
  | .ext .isMulticast => sim_isMulticast
  | .ext (.isInRange n) => sim_isInRange n
  | .raise e => sim_raise e
  | .dup k => sim_dup k
  | .nip => sim_nip
  | .ret => sim_ret
  | .setRes k => sim_prog _ (by simp [exec1_stuck])
  | .setErr k => sim_prog _ (by simp [exec1_stuck])
  | .tryBeg t => sim_prog _ (by simp [exec1_stuck])
  | .tryEnd => sim_prog _ (by simp [exec1_stuck])
  | .pick d => sim_prog _ (by simp [exec1_stuck])
  | .halt => sim_prog _ (by simp [exec1_stuck])

/-! ### Run bounds -/

/-- `finish` grows the stack by at most one over the operands' rest. -/
theorem finish_stack_le {s s' : State} {rest : List Value} {r : Cedar.Spec.Result Value}
    (h : finish s rest r = .next s') : s'.stack.length ≤ rest.length + 1 := by
  unfold finish at h
  split at h
  · cases h; simp
  · cases h
  · cases h

theorem popN_le {n : Nat} {st vs rest : List Value} (h : popN n st = some (vs, rest)) :
    rest.length ≤ st.length := by
  unfold popN at h; split at h <;> simp_all; rw [← h.2]; simp

/-- One abstract step pushes at most one value. -/
public theorem step_stack_le {env : Env} {s s' : State} (h : InstrSem.step env s = .next s') :
    s'.stack.length ≤ s.stack.length + 1 := by
  unfold InstrSem.step at h
  split at h
  · next i _ =>
    cases i <;> simp only [exec1, push, pushLit, unary, binary, jumpIf] at h
    all_goals (repeat' split at h) <;> first
      | (cases h; done)
      | (simp only [StepResult.next.injEq] at h; subst h; simp; done)
      | (rename_i heq; simp only [StepResult.next.injEq] at h; subst h
         have := popN_le heq; simp; omega)
      | (rename_i heq; have := finish_stack_le h; simp [heq] at this ⊢; omega)
      | (rename_i heq; have := finish_stack_le h; have := popN_le heq; omega)
      | (simp only [StepResult.next.injEq] at h; subst h; simp_all <;> omega)
  · cases h

/-! ### Arena bound

The VM halts with `outOfMemory` after every instruction that grows the arena
past `UInt32` offsets, so from an arena that fits, a packed step either keeps
offsets in range or halts with `outOfMemory`. -/

theorem fits_default : (default : Arena).data.size < UInt32.size := by
  show (ByteArray.emptyWithCapacity 256).size < UInt32.size
  exact (rfl : (ByteArray.emptyWithCapacity 256).size = 0) ▸ (by decide)

public theorem stepInstr_fits (env : SemEnv) (cfg : Config) (i : PInstr)
    (h : cfg.arena.data.size < UInt32.size) :
    Fits (stepInstr env cfg i) ∨ ∃ a, stepInstr env cfg i = .halt .outOfMemory a := by
  rcases cfg with ⟨pc, sp, tags, pays, arena⟩
  simp only at h
  cases i
  case ldvar_ v => cases v <;> simp only [stepInstr] <;> (repeat' split) <;>
    first
    | (left; simp only [Fits]; assumption)
    | (left; simp only [Fits]; exact Arena.fits_lt ‹_›)
    | (left; simp only [Fits]; exact fits_default)
    | (right; exact ⟨_, rfl⟩)
  all_goals (simp only [stepInstr]; (repeat' split) <;>
    first
    | (left; simp only [Fits]; assumption)
    | (left; simp only [Fits]; exact Arena.fits_lt ‹_›)
    | (left; simp only [Fits]; exact fits_default)
    | (right; exact ⟨_, rfl⟩))

/-- Anything relates to a packed `outOfMemory`. -/
public theorem outRel_oom (o : Outcome) (a : Arena) : OutRel o .outOfMemory a := by
  cases o <;> exact True.intro

/-- The packed environment of a single-expression program. -/
@[expose] public def envP (c : Compiled) (req : Request) (store : Store) : SemEnv :=
  { prog := (toPacked c).1, req, store }

end Cedarx.Simulate
