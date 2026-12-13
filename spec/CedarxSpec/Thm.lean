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
  CedarxSpec.Thm — the top-level theorems of the runtime.

  * `Thm/VM.lean`: the executable VM implements the program machine
    `ProgSem` (`vm_simulates_prog`) and, on a single expression, `InstrSem`
    (`vm_simulates_isa`); its loop computes the packed single-step semantics
    (`executable_eq_semantics`). Lemmas: `Thm/VM/`.
  * `Thm/Semantics/`: lemmas about the semantics alone: runs of a fixed number
    of steps and code placement (`Steps.lean`), and an expression-machine run
    inside a program (`Lift.lean`), and that `evaluate` raises no `cstError`
    (`AstError.lean`).
-/
import CedarxSpec.Thm.VM
import CedarxSpec.Thm.Semantics.AstError
