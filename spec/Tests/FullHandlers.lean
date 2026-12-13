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
  Tests of the error handlers of the full program (`CedarcSpec/Exec/Structure.lean`, `block`).

  The block of a policy has an error handler unless the policy is its scope (`needsHandler`)
  or its typing is safe (`safeAnns`, `Tests.Safe.safePolicies`: no read of an entity
  attribute, no arithmetic, no extension call that can fail). The tests count the `trybeg`
  instructions of the full program of one policy, in both modes, for the policies of
  `Tests.Safe`: none for a safe one, at least one for an unsafe one. The full program also
  agrees with `isAuthorized` on requests that make each policy true and false
  (`Tests.Safe.agrees`, which runs the full program in both modes and the decision programs).
-/
import Tests.Safe
import CedarcSpec.Exec.Authorizer
import UnitTest.Run

namespace Tests.FullHandlers

open Cedar.Spec
open Cedarx Cedarc
open UnitTest
open Tests.Safe

/-- The number of error handlers of the full program of `p` built in `mode`. -/
def fullHandlers (mode : FullPath.Mode) (p : Policy) : Option Nat :=
  match compilePolicySet [p] (Tests.Differential.schemaOf safeEnv) .full mode with
  | .ok cps => some (cps.prog.prog.filter fun | .trybeg .. => true | _ => false).size
  | .error _ => none

def modes : List FullPath.Mode := [.plain, .dispatch]

def tests : List (TestSuite IO) := [
  suite "the full program has no error handler where the typing is safe" (
    safePolicies.flatMap (fun (n, e) =>
      modes.map fun m =>
        test s!"safe: {n} ({repr m})" ⟨fun _ => checkEq (fullHandlers m (policy n e)) (some 0)⟩) ++
    unsafePolicies.flatMap (fun (n, e) =>
      modes.map fun m =>
        test s!"unsafe: {n} ({repr m})" ⟨fun _ =>
          checkEq ((fullHandlers m (policy n e)).any (· ≥ 1)) true⟩))
]

end Tests.FullHandlers
