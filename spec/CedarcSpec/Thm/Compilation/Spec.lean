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
  CedarcSpec.Thm.Compilation.Spec — Cedar's validator, as the top-level theorems of
  `Thm/Compilation.lean` and `Thm/Template.lean` speak about it.

  The compiler does not run these functions. `compilePolicySet` runs the typing pass
  `typePolicies` (`Exec/Policy.lean`), and `Thm/Compilation/Validated.lean` proves that the
  pass accepts a set exactly when the schema is well formed and `validatePolicies` accepts it.

  * `validatePolicy p schema`: Cedar's check of one policy
    (`typecheckPolicyWithEnvironments`), except that a policy typed `false` in every
    environment (`impossiblePolicy`) is accepted, as cedar-policy does (it only warns);
  * `validatePolicies ps schema`: `validatePolicy` on every policy of the set, that is Cedar's
    `validate` with `impossiblePolicy` accepted.

  This file is not a `module`, like the files that use it.
-/
import Cedar.Spec.Policy
import Cedar.Validation.Validator

namespace Cedarc
open Cedar.Spec

/-- Cedar's check of one policy (`typecheckPolicyWithEnvironments`), except that a policy
    typed `false` in every environment (`impossiblePolicy`) is accepted, as cedar-policy
    does (it only warns). -/
def validatePolicy (p : Policy) (schema : Cedar.Validation.Schema) :
    Cedar.Validation.ValidationResult :=
  match Cedar.Validation.typecheckPolicyWithEnvironments Cedar.Validation.typecheckPolicy p schema with
  | .error (.impossiblePolicy _) => .ok ()
  | r => r

/-- `validatePolicy` on every policy of the set: Cedar's `validate` with
    `impossiblePolicy` accepted. -/
def validatePolicies (ps : Policies) (schema : Cedar.Validation.Schema) :
    Cedar.Validation.ValidationResult :=
  ps.forM (validatePolicy · schema)

end Cedarc
