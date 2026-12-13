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

import KernelProofs.Run
import KernelProofs.Heights

/-!
# The Rust VM simulates `InstrSem`, for programs that `verify` accepted

`exec_simulates_run` (Run.lean) assumes `StackFits`, the stack-height facts along the
abstract run. Here they are derived from what `prog.verify` establishes (`WfP`,
Heights.lean) and from the instruction pairing `ProgSim`, so the only hypotheses left are
about the inputs:

- `ProgSim c p la`: the Rust instructions are the decoding of the compiled program `c`
  (instruction by instruction, `OpRel`), and `la` is the table of literal addresses;
- `EnvR`: the request segment, the literal segment and the variable addresses hold the
  request and the literals (`OCorr`), canonically;
- `StoreR`: the entity store (the `Entities` instance and the store segment) holds `es`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec

namespace KernelProofs

/-- Every instruction pair of `OpRel` has the same stack effect and successors. -/
theorem forall₂_targets {la : Array UInt32} :
    ∀ {tbl : List (Nat × Nat)} {rt : List (Std.U32 × Std.U32 × Std.U32)},
      List.Forall₂ (fun e r => la[e.1]? = some (toU32 r.1) ∧ r.2.1.val = e.2 ∧ r.1.val / 2^30 = 2)
        tbl rt → tbl.map (·.2) = rt.map (·.2.1.val)
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons ⟨_, h, _⟩ hr => by simp [h, forall₂_targets hr]

theorem OpRel.shape {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {i : Instr} {op : prog.Op}
    (h : OpRel li la i op) : Heights.Shape i op := by
  cases h with
  | pushBool b => exact .pushBool b b
  | pushInt k => exact .pushInt _ k
  | pushNum kd t k _ => exact .pushNum kd _ t k
  | pushStr l a _ => exact .pushStr l _ a
  | pushUid l a _ => exact .pushUid l _ a
  | pushIp l a _ => exact .pushIp l _ a
  | loadVar v => exact .loadVar _ v
  | raise e => exact .raise _ e
  | jmp t => exact .jmp t
  | jmpIfFalse t => exact .jmpIfFalse t
  | jmpIfTrue t => exact .jmpIfTrue t
  | jmpAct tbl rt rd hF _ => exact .jmpAct _ tbl rd rt (forall₂_targets hF)
  | jmpUid v tbl rt rd _ hF _ => exact .jmpUid _ v tbl rd rt (forall₂_targets hF)
  | ret => exact .ret
  | not => exact .not
  | neg => exact .neg
  | isEmpty => exact .isEmpty
  | isType ety bs _ => exact .isType ety bs
  | like p pat _ => exact .like p pat
  | eq => exact .eq
  | less => exact .less
  | lessEq => exact .lessEq
  | add => exact .add
  | sub => exact .sub
  | mul => exact .mul
  | mem => exact .mem
  | contains => exact .contains
  | containsAll => exact .containsAll
  | containsAny => exact .containsAny
  | hasTag => exact .hasTag
  | getTag => exact .getTag
  | getAttr a h bs g _ => exact .getAttr a h bs g
  | hasAttr a bs _ => exact .hasAttr a bs
  | hasAttrs a as' chain _ => exact .hasAttrs a as' chain
  | mkSet n => exact .mkSet n
  | mkRecord ks mk hw => exact .mkRecord ks mk hw.1.symm
  | decimalLt => exact .decimalLt
  | decimalLe => exact .decimalLe
  | decimalGt => exact .decimalGt
  | decimalGe => exact .decimalGe
  | offset => exact .offset
  | durationSince => exact .durationSince
  | toMilliseconds => exact .toMilliseconds
  | toSeconds => exact .toSeconds
  | toMinutes => exact .toMinutes
  | toHours => exact .toHours
  | toDays => exact .toDays
  | toTime => exact .toTime
  | toDate => exact .toDate
  | isIpv4 => exact .isIpv4
  | isIpv6 => exact .isIpv6
  | isLoopback => exact .isLoopback
  | isMulticast => exact .isMulticast
  | isInRange n => exact .isInRange n
  | setRes k => exact .setRes k
  | setErr k => exact .setErr k
  | tryBeg t => exact .tryBeg t
  | tryEnd => exact .tryEnd
  | pick d => exact .pick d
  | dup k => exact .dup k
  | nip => exact .nip
  | halt => exact .halt

theorem Reach.hreach {env : InstrSem.Env} {s0 s : InstrSem.State} (h : Reach env s0 s) :
    Heights.HReach env s0 s := by
  induction h with
  | start => exact .start
  | step _ hs ih => exact .step ih hs

/-- `StackFits` from `s0`, from the facts `verify` establishes, the instruction pairing, and
    the height of `s0` (`InstrHeight`). -/
theorem stackFits_from {c : Compiled} {p : prog.Program} {la : Array UInt32}
    (req : Request) (es : Entities) (hwf : Heights.WfP p) (hprog : ProgSim c p la)
    (s0 : InstrSem.State) (h0 : Heights.InstrHeight p s0) :
    StackFits (InstrSem.Env.of c req es) p s0 := by
  have heff : Heights.EffectRel (InstrSem.Env.of c req es) p :=
    Heights.EffectRel.of_shape fun pc i op hi hop => (hprog.ops pc i op hi hop).shape
  intro s hr hnf op hop
  exact Heights.stackFits _ p hwf heff s0 h0 s hr.hreach hnf op hop

/-- `StackFits` from the facts `verify` establishes and the instruction pairing. -/
theorem stackFits_of_wf {c : Compiled} {p : prog.Program} {la : Array UInt32}
    (req : Request) (es : Entities) (hwf : Heights.WfP p) (hprog : ProgSim c p la) :
    StackFits (InstrSem.Env.of c req es) p ⟨0, []⟩ :=
  stackFits_from req es hwf hprog _ (Heights.instrHeight_start hwf)

/-- The Rust VM (`exec`) on a program `p` that `prog.verify` returned
    returns the verdict of `InstrSem.run` on the compiled program `c` it pairs with, or runs
    out of memory, whenever that verdict is a value or an error (not a fault and not out of
    fuel). The value is held by the result cell (`RunR`: `CellO` and `Canonical`); an error is
    the same Cedar error. -/
theorem exec_correct (hplat : System.Platform.numBits = 64) {E : Type}
    (EI : exec.Entities E) (c : Compiled) (ops : alloc.vec.Vec prog.Op)
    (lits : alloc.vec.Vec Std.U8) (p : prog.Program)
    (hver : prog.verify ops lits = ok (.Ok p)) (la : Array UInt32)
    (req : Request) (es : Entities) (st rq wk : alloc.vec.Vec Std.U8)
    (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (vars : exec.Vars) (ents : E)
    (hprog : ProgSim c p la)
    (henv : ∀ wk0 : alloc.vec.Vec Std.U8, wk0.val = [] →
      EnvR (Mem.ofVecs st rq p.lits wk0) (InstrSem.Env.of c req es) la EI vars ents)
    (hsto : ∀ wk0 : alloc.vec.Vec Std.U8,
      StoreR (Mem.ofVecs st rq p.lits wk0) EI ents es)
    (fuel : Nat) (o : InstrSem.Outcome) (ho : InstrSem.run fuel c req es = o)
    (hfuel : o ≠ .outOfFuel) (hnf : o ≠ .fault) :
    exec.exec EI p st rq wk stack refs fields vars ents ⦃ res =>
      RunR st rq p.lits o res ∨ res.1 = .Err .OutOfMemory ⦄ := by
  have hwf : Heights.WfP p := by
    have h := Heights.verify_wf ops lits
    rw [hver] at h
    simp only [WP.spec_ok] at h
    exact (h p rfl).1
  exact exec_simulates_run hplat EI c p la req es st rq wk stack refs fields vars ents hprog
    (stackFits_of_wf req es hwf hprog) henv hsto fuel o ho hfuel hnf

end KernelProofs
