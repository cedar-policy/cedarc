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
  CedarxSpec.Thm.VM — top-level theorems: the executable VM
  implements the readable semantics of the bytecode.

  `executable_eq_semantics`: the executable loop `runProgFull` (`Exec/VM.lean`)
  computes the single-step packed semantics `semRunProg`
  (`Semantics/PackedSem.lean`). `vm_simulates_prog`: on any assembled program,
  `runProgFull` returns the verdict of the program machine `prun`
  (`Semantics/ProgSem.lean`), related by `POutRel`, under the input relation
  `EnvRel` (`Thm.inputs_related`, in `CedarcSpec/Thm/Evaluation.lean`, derives it).
  `vm_simulates_isa` is the same for a single-expression program (`compile`)
  against the expression machine `InstrSem.run`. Lemmas:
  `Thm/VM/` (`Sim*`/`Simulate`: one lemma per opcode; `ValCorr*`/`StoreCorr`:
  arena and store contents vs Cedar values).
-/
import CedarxSpec.Thm.VM.ProgSim

namespace Cedarx.Thm

open Cedar.Spec
open Cedarx.Packed Cedarx.InstrSem Cedarx.Simulate

/-- The executable loop computes the packed single-step semantics, outcome and
    final arena (`Thm/VM/Refines.lean`). -/
theorem executable_eq_semantics (prog : PProgram) (nres : Nat) (req : Request) (store : Store)
    (seed : Arena) : runProgFull prog nres req store seed = semRunProg prog nres req store seed :=
  runProgFull_eq_semRunProg prog nres req store seed

/-- On any assembled program, the executable VM returns the verdict of the
    program machine at fuel `cp.instrs.size` (related by `POutRel`: the same
    result slots, the same error, a cell holding the same value, or
    `outOfMemory`), unless that verdict is a fault (`Thm/VM/ProgSim.lean`). -/
theorem vm_simulates_prog (cp : CompiledProg) (req : Request) (es : Entities) (store : Store)
    (henv : EnvRel (ProgSem.Env.ofProg cp req es) (envPP cp req store))
    (o : ProgSem.POut) (hrun : ProgSem.prun cp.instrs.size cp req es = o) (ho : o ≠ .outOfFuel) :
    POutRel o (runProgFull (toPackedProg cp).1 cp.nres req store (toPackedProg cp).2).1
      (runProgFull (toPackedProg cp).1 cp.nres req store (toPackedProg cp).2).2 :=
  prog_sim cp req es store henv o hrun ho

/-- On any compiled program, the executable VM returns the verdict of the ISA
    semantics at fuel `c.instrs.size` (related by `OutRel`: the same error, a
    cell holding the same value, or `outOfMemory`), unless that verdict is a
    fault (`Thm/VM/Simulate.lean`). -/
theorem vm_simulates_isa (c : Compiled) (req : Request) (es : Entities) (store : Store)
    (henv : EnvRel (Env.of c req es) (envP c req store))
    (o : Outcome) (hrun : InstrSem.run c.instrs.size c req es = o) (ho : o ≠ .outOfFuel) :
    OutRel o (runFull (toPacked c).1 req store (toPacked c).2).1
      (runFull (toPacked c).1 req store (toPacked c).2).2 :=
  run_sim_size c req es store henv o hrun ho

end Cedarx.Thm
