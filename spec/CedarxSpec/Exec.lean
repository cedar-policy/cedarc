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
  CedarxSpec.Exec — the executable part of the runtime. None of these files
  contain theorems or import a semantics or proof file.

  Load the entities, once per entity store:

      Store.ofEntities es : Option Store                         -- Exec/Store.lean

  Authorize a request with a compiled policy set (`PCompiledPolicySet`, the
  output of `Cedarc.compilePolicySet`: a full or a decision program) or a
  decision program (`PProg`, the output of `Cedarc.compileDecision`):

      decideProg p req store : Except VmFailure Decision          -- Exec/Authorizer.lean
      isAuthorizedP cps req store : Except VmFailure Response
      decideP cps req store : Except VmFailure Decision

  `decideProg` runs a decision program. `isAuthorizedP` runs the full program
  (`runProgFull`, Exec/VM.lean) and reads Cedar's `Response` off the result
  slots: the decision, the determining policies and the erroring policies.
  `decideP` runs the decision program of a compiled set. Each fails with
  `wrongKind` on a set of the other kind. A VM failure (out of fuel, out of
  memory, fault) is an error, never a decision.

  Files, in dependency order:
  * `Exec/Bytecode.lean`: the bytecode ISA `Instr`: a stack machine with jumps,
    result slots (`setRes`, `setErr`), one error handler (`tryBeg`, `tryEnd`),
    `pick` and `halt`; and the compiler's output, `Compiled` and `CompiledProg`
    (instructions and a literal table of `Lit`).
  * `Exec/Bytes.lean`, `Exec/Arena.lean`: the flat byte arena that holds strings,
    UIDs, sets, records and IP ranges, addressed by `UInt32` offsets.
  * `Exec/Store.lean`: the packed entity store.
  * `Exec/Limits.lean`: the size limits of a compiled policy set.
  * `Exec/VM.lean`: the packed instruction set `PInstr` and the VM loop (`go`,
    `runProgFull`, `runFull`, `run`).
  * `Exec/Load.lean`: bytecode → packed program and seeded literal arena
    (`toPacked`, `toPackedProg`).
  * `Exec/Authorizer.lean`: packed programs and compiled policy sets (`PProg`,
    `PCompiledPolicySet`) and authorization (`decideProg`, `isAuthorizedP`,
    `decideP`).
  * `Exec/Wire.lean`: the byte format of a compiled set, which `cedarc` writes
    and the Rust runtime reads (`cedarx/kernel/src/cepa.rs`).
  * `Exec/SchemaTables.lean`: the tables of a compiled schema and the request
    and entity checks on them; `cedarc --schema` writes them.
-/
module

public import CedarxSpec.Exec.Bytecode
public import CedarxSpec.Exec.Bytes
public import CedarxSpec.Exec.Arena
public import CedarxSpec.Exec.Store
public import CedarxSpec.Exec.Limits
public import CedarxSpec.Exec.VM
public import CedarxSpec.Exec.Load
public import CedarxSpec.Exec.Authorizer
public import CedarxSpec.Exec.Wire
public import CedarxSpec.Exec.SchemaTables
