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
  CedarcSpec.Thm.Size — the size of compiled programs.

  Worst-case bounds on the number of instructions of a compiled program: at
  most linear in the size of the policies times `E`, and `E` is at most
  quadratic in the size of the schema.

  `E` is the number of request environments of the schema,
  `schema.environments.length`: the sum, over the actions of the schema (the
  action entities, each UID of `schema.acts`, not action types), of the
  number of principal entity types times the number of resource entity types
  in that action's `appliesTo` (`environments_length`).

  The bounds count every policy in every leaf of the code, as if each
  environment were its own branch and every policy could hold in all of
  them. The two paths do not build that: they compile one branch per class of
  actions with the same live policies, split it by type only where the
  estimated savings cover the tests, and drop the policies that cannot hold
  in a leaf. The programs are in general much smaller than the bounds.

  * `full_size`: the full program of `ps` has at most
    `(E + 1) * (5 * N + 9 * |ps| + 10) + 1` instructions, `N` the number of
    nodes of the policies' expressions (`policyNodes`).
  * `decision_size`: the decision program has at most
    `E * (5 * N + 12 * |ps| + 11) + 1`.
  * `environments_le`: `E` is at most the square of the sum, over the
    actions, of the number of principal types plus the number of resource
    types in its `appliesTo`.

  The table of a `jmpAct` counts as one instruction; it holds each action of
  the schema at most once. The constants come from three layers:
  an expression compiles to at most five instructions per node
  (`Thm/Compiler/Size.lean`, `compileExpr_length`), the assembler adds at most
  four per node of structured code (`Thm/Program/Size.lean`, `assemble_length`),
  and each path copies a policy into at most one leaf per environment, and
  the policies scoped to every action once more (`Thm/Pass/Size.lean`).
-/
import CedarcSpec.Thm.Pass.Size

namespace Cedarc.Thm

open Cedarx Cedarx.Packed
open Cedar.Spec Cedar.Validation
open Cedarc.Pass Cedarc.FullPath

/-- Worst case: the full program has at most `E + 1` copies of each policy,
    at five instructions per node and nine more per policy, plus ten
    instructions per environment. -/
theorem full_size {ps : Policies} {schema : Schema} {mode : FullPath.Mode} {cps : PCompiledPolicySet}
    (h : compilePolicySet ps schema .full mode = .ok cps) :
    cps.prog.prog.size ≤
      (schema.environments.length + 1) * (5 * policyNodes ps + 9 * ps.length + 10) + 1 :=
  compilePolicySet_full_size h

/-- Worst case: the decision program has at most `E` branches, each with
    every policy at most once. -/
theorem decision_size {ps : Policies} {schema : Schema} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (h : compilePolicySet ps schema .decision mode = .ok cps) :
    cps.prog.prog.size ≤
      schema.environments.length * (5 * policyNodes ps + 12 * ps.length + 11) + 1 :=
  compilePolicySet_decision_size h

/-- `E = Σ_{a ∈ schema.acts} |principal types of a| * |resource types of a|`
    (`environments_length`, over action UIDs) is at most
    `(Σ_a (|principal types of a| + |resource types of a|))²`. -/
theorem environments_le (schema : Schema) :
    schema.environments.length ≤
      (schema.acts.toList.map fun ae =>
        ae.2.appliesToPrincipal.toList.length + ae.2.appliesToResource.toList.length).sum ^ 2 :=
  environments_sq schema

end Cedarc.Thm
