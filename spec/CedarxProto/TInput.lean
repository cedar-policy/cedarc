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
  CedarxProto.TInput — `cedarc`'s input with templates, read from protobuf.

  `ValidationRequestT` is `CedarProto/ValidationRequest.lean`'s
  `ValidationRequest` (schema = 1, policies = 2) with the policies kept as
  Cedar's protobuf `PolicySet` (`templates`, `links`) instead of the linked
  `Policies` (`Proto.PolicySet.toPolicies`), so that the templates and the links
  reach the compiler. `TInput.ofProto` splits the `PolicySet` into static
  policies, templates and links (`TInput.ofLists`, `CedarcSpec/Exec/TInput.lean`).

  It is here and not next to `TInput` because `CedarProto` is not a `module`
  library.
-/
import CedarProto
import CedarcSpec.Exec.TInput

open Proto

namespace Cedarc

open Cedar.Spec

/-- The input of `cedarc`: the schema and the policy set, as Cedar's protobuf
    `PolicySet`. -/
structure ValidationRequestT where
  schema : Cedar.Validation.Schema
  policies : Cedar.Spec.Proto.PolicySet
deriving Inhabited

namespace ValidationRequestT

instance : Message ValidationRequestT where
  parseField (t : Proto.Tag) := do
    match t.fieldNum with
    | 1 => parseFieldElement t schema (update schema)
    | 2 => parseFieldElement t policies (update policies)
    | _ => let _ ← t.wireType.skip ; pure ignore

  merge x y := {
    schema   := Field.merge x.schema   y.schema
    policies := Field.merge x.policies y.policies
  }

end ValidationRequestT

/-- The input from Cedar's protobuf `PolicySet`, in message order
    (`TInput.ofLists`). -/
def TInput.ofProto (p : Cedar.Spec.Proto.PolicySet) : Except String TInput :=
  TInput.ofLists (p.templates.toList.map Cedar.Spec.Proto.Template.toIdAndTemplate) p.links.toList

end Cedarc
