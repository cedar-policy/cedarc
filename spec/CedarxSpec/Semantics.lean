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
  CedarxSpec.Semantics — specifications of the machine, used by the theorems in
  `Thm/` of both libraries. Nothing here runs.

  * `Semantics/InstrSem.lean`: the readable semantics of the bytecode. A state
    is a program counter and a stack of Cedar values; each instruction applies
    Cedar's own operator (`apply₁`, `apply₂`, `getAttr`, `Set.make`, …).
    `erase` rebuilds sets with `Set.make`. Read this to
    understand what a compiled program means.
  * `Semantics/PackedSem.lean`: the single-step semantics of the packed VM, the
    loop `go` (`Exec/VM.lean`) cut into one step per instruction. It is a proof
    device: `runProgFull = semRunProg` (`Thm.executable_eq_semantics`) lets the
    simulation proof go one instruction at a time.
  * `Semantics/ProgSem.lean`: the program machine: `InstrSem` plus result
    slots, an error handler, `pick` and `halt`. This is what a bytecode
    program means; it knows nothing about policies.
-/
module

public import CedarxSpec.Semantics.InstrSem
public import CedarxSpec.Semantics.PackedSem
public import CedarxSpec.Semantics.ProgSem
