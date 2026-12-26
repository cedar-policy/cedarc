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
  CedarzSpec.Exec — the executable symbolic VM (docs/symbolic-vm-design.md).

      runSym prog arena nres store req : SResult                  -- Exec/VM.lean

  runs a packed program of a `cedarc` compiled policy set (`PProg` of
  `CedarxSpec/Exec/Authorizer.lean`) on a partial store (`PStore`) and request
  (`PRequest`), `Exec/Input.lean`. The terms and their evaluation on a
  concrete input are in `Exec/Term.lean`.
-/
module

public import CedarzSpec.Exec.Term
public import CedarzSpec.Exec.Reduce
public import CedarzSpec.Exec.Input
public import CedarzSpec.Exec.VM
