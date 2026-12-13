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
  CedarcSpec — the Lean specification and implementation of cedarc, the
  compiler of Cedar policy sets to the bytecode of cedarx (`CedarxSpec`), with
  its correctness proofs against the Cedar Lean spec. The `cedarc` executable
  is this compiler. See README.md and docs/COMPILER_DESIGN.md.

  * `CedarcSpec.Exec`: the compiler: merged typing, the two compilation paths, expression
    compiler, assembler. How to compile a policy set is described there.
  * `CedarcSpec.Semantics`: the semantics of the structured intermediate
    representation (`IRSem`).
  * `CedarcSpec.Thm`: the top-level theorems, with their lemmas in
    `Thm/<topic>/`, including the end-to-end theorems that compose the
    compiler with the VM of `CedarxSpec`.
-/
import CedarcSpec.Exec
import CedarcSpec.Semantics
import CedarcSpec.Thm
