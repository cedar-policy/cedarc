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
  Tests of the classes of environments at the root of an expression (`group`, `canonTab`,
  `CedarcSpec/Exec/MergedTyping.lean`): on a schema with six environments, the number of
  classes for expressions that name no variable, the action, the principal, the principal and
  the resource, and the context.
-/
import Tests.NormalizeTyped

namespace Tests.AtypeAll

open Cedar.Spec Cedar.Validation
open Cedarx Cedarc Cedarc.Merged
open UnitTest
open Tests.Util Tests.Examples Tests.NormalizeTyped

def ctx : Expr := .var .context

open Cedar.Data in
/-- `read` applies to principals `User`, `Group` and resources `Doc`, `User`, with a context
    attribute `flag`; `write` applies to `User` and to `Doc`, `Group`. Six environments. -/
def multiSchema : Schema :=
  let entry (ps rs : List EntityType) (ctx : RecordType) : ActionSchemaEntry :=
    { appliesToPrincipal := Set.make ps, appliesToResource := Set.make rs,
      ancestors := Set.empty, context := ctx }
  { ets := (readEnv).ets,
    acts := Map.make [
      (readAct, entry [ety "User", ety "Group"] [ety "Doc", ety "User"]
        (Map.make [("flag", .required (.bool .anyBool))])),
      (writeAct, entry [ety "User"] [ety "Doc", ety "Group"] (Map.make []))] }

/-- The number of classes of environments at the root of `x`. -/
def rootClasses (schema : Schema) (x : Expr) : Nat :=
  let envs := schema.environments
  (group (varsOf x) (canonTab envs) (envs.map fun env => (env, some (x, ∅)))
    (List.range envs.length) (List.range envs.length)).sts.length

def tests : List (TestSuite IO) := [
  suite "the root classes are the environments with equal named fields" [
    test "six environments" ⟨fun _ => checkEq multiSchema.environments.length 6⟩,
    test "no variable: one class" ⟨fun _ => checkEq (rootClasses multiSchema (.lit (.bool true))) 1⟩,
    test "action: two classes" ⟨fun _ => checkEq (rootClasses multiSchema (actionIs readAct)) 2⟩,
    test "principal: two classes" ⟨fun _ => checkEq (rootClasses multiSchema (ageAtLeast 18)) 2⟩,
    test "principal and resource" ⟨fun _ => checkEq (rootClasses multiSchema ownerIsP) 5⟩,
    test "context: two classes" ⟨fun _ => checkEq (rootClasses multiSchema (.hasAttr ctx "flag")) 2⟩
  ]
]

end Tests.AtypeAll
