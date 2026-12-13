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
  CedarxSpec — the Lean specification of cedarx, the runtime that executes
  Cedar policies compiled by cedarc: the bytecode, its semantics, the packed VM
  that runs it, and the proof that the VM implements the semantics. See
  README.md and docs/BYTECODE_DESIGN.md. The Rust runtime (`cedarx/`) is proved against
  this library (`cedarx/verif`).

  * `CedarxSpec.Exec`: the executable part: the bytecode, the packed arena and
    entity store, the VM, loading a compiled program, authorization and the
    byte format of a compiled policy set.
  * `CedarxSpec.Semantics`: the readable semantics of the bytecode (`InstrSem`,
    `ProgSem`) and the packed VM's single-step semantics (`PackedSem`).
  * `CedarxSpec.Thm`: the VM implements the semantics (`Thm/VM.lean`).

  Nothing here depends on the compiler (`CedarcSpec`).
-/
import CedarxSpec.Exec
import CedarxSpec.Semantics
import CedarxSpec.Thm
