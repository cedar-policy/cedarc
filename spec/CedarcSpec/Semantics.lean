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
  CedarcSpec.Semantics — the big-step semantics of the structured intermediate
  representation (`Exec/IR.lean`), over Cedar values (`Semantics/IRSem.lean`).
  The semantics of the bytecode is in `CedarxSpec.Semantics`. Nothing here runs.
-/
module

public import CedarxSpec.Semantics
public import CedarcSpec.Semantics.IRSem
public import CedarcSpec.Semantics.TreeSem
