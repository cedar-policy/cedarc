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
  Tests that the typing pass `typePolicies` (`CedarcSpec/Exec/Policy.lean`) accepts the sets
  that Cedar's validator accepts, with `impossiblePolicy` accepted (`validatePolicies` of
  `CedarcSpec/Thm/Compilation/Spec.lean`), and the schemas that are well formed.

  Each case has a policy set, a schema and the expected outcome. The test checks that
  `compilePolicySet` (both kinds) and `compileDecision` succeed exactly when the outcome is
  `true`, and that so does the spec-side check: the schema is well formed and non-vacuous
  (`Cedarc.Schema.NonVacuous`), and `validatePolicies` accepts the set. The cases:

  * a well-typed set, and the empty set;
  * a policy that does not typecheck in one environment, and one that does not typecheck in any;
  * a policy whose condition is not a boolean;
  * a policy that names an undeclared entity type, or an undeclared action, only in a branch
    that `typeOf` does not visit (`false && ...`): `typecheckPolicy` accepts it in every
    environment, so only `checkEntities` rejects it;
  * a policy typed `false` in every environment (`impossiblePolicy`), accepted;
  * a schema that is not well formed;
  * a schema without actions, which has no request environment and is rejected;
  * a template with no valid link, a template with a valid link, and an invalid link
    (`compileSetT`, against `validatePolicy` on the linked policy).
-/
import Tests.Examples
import Tests.Template
import CedarcSpec.Thm.Compilation.Spec
import UnitTest.Run

namespace Tests.SinglePass

open Cedar.Spec Cedar.Data Cedar.Validation
open UnitTest
open Tests.Util Tests.Examples

/-- `false && Bogus::"x" == resource`: typed `false`, and `typeOf` does not type the right side. -/
def unvisitedType : Policy :=
  whenPolicy "unvisited-type"
    (.and (eBool false) (.binaryApp .eq (eUid "Bogus" "x") (.var .resource)))

/-- `false && action == Action::"nope"`. -/
def unvisitedAction : Policy :=
  whenPolicy "unvisited-action" (.and (eBool false) (actionIs (uid "Action" "nope")))

/-- The same shape as `unvisitedType`, naming a declared entity: accepted, as an
    `impossiblePolicy`. -/
def unvisitedDeclared : Policy :=
  whenPolicy "unvisited-declared"
    (.and (eBool false) (.binaryApp .eq (eUid "Doc" "readme") (.var .resource)))

/-- A condition of type `Long`. -/
def notBool : Policy := whenPolicy "not-bool" (eInt 1)

/-- A policy typed `false` in every environment. -/
def never : Policy := whenPolicy "never" (eBool false)

/-- `principal.nope`: the attribute is not in the schema. -/
def noAttr : Policy := whenPolicy "no-attr" (.getAttr (.var .principal) "nope")

/-- `context.flag`, which only the context of `read` has (`flagSchema`). -/
def flagPolicy : Policy := whenPolicy "flag" (.getAttr (.var .context) "flag")

/-- The schema `sampleSchema` without actions: no environment. -/
def noActions : Schema := { ets := sampleSchema.ets, acts := Map.empty }

/-- `User` is in a `Ghost` entity type that the schema does not declare. -/
def illFormed : Schema :=
  { sampleSchema with ets := Map.make [
      (ety "User", stdEntry ["Ghost"] [("age", .required .int)]),
      (ety "Group", stdEntry [] []),
      (ety "Doc", stdEntry [] [("owner", .required (.entity (ety "User")))])] }

/-- The spec-side acceptance: the schema is well formed and non-vacuous, and `validatePolicies`
    accepts. -/
def specAccepts (ps : Policies) (schema : Schema) : Bool :=
  schema.validateWellFormed.isOk && !schema.environments.isEmpty &&
    (Cedarc.validatePolicies ps schema).isOk

/-- The four entry points of the compiler on a static set. -/
def compilerAccepts (ps : Policies) (schema : Schema) : List Bool :=
  [(Cedarc.compilePolicySet ps schema .full).isOk, (Cedarc.compilePolicySet ps schema .decision).isOk,
   (Cedarc.compileDecision ps schema).isOk,
   (Cedarc.compileSetT { statics := ps, templates := [], links := [] } schema .full).isOk]

def staticCase (name : String) (ps : Policies) (schema : Schema) (expect : Bool) : TestCase IO :=
  test name ⟨fun _ =>
    checkEq (compilerAccepts ps schema, specAccepts ps schema)
      (List.replicate 4 expect, expect)⟩

def staticTests : TestSuite IO :=
  suite "the typing pass accepts what validatePolicies accepts" [
    staticCase "a well-typed set" [readAdults, writeOrOld] sampleSchema true,
    staticCase "the empty set" [] sampleSchema true,
    staticCase "a policy that does not typecheck in one environment" [flagPolicy] flagSchema false,
    staticCase "a policy that does not typecheck in any environment" [noAttr] sampleSchema false,
    staticCase "a good policy and a bad one" [readAdults, noAttr] sampleSchema false,
    staticCase "a condition that is not a boolean" [notBool] sampleSchema false,
    staticCase "an undeclared entity type in a branch typeOf does not visit"
      [unvisitedType] sampleSchema false,
    staticCase "an undeclared action in a branch typeOf does not visit"
      [unvisitedAction] sampleSchema false,
    staticCase "a declared entity in the same position (impossiblePolicy)"
      [unvisitedDeclared] sampleSchema true,
    staticCase "a policy typed false in every environment (impossiblePolicy)" [never] sampleSchema true,
    staticCase "a schema that is not well formed" [never] illFormed false,
    staticCase "a schema without actions, a policy that names no action" [whenPolicy "a" (ageAtLeast 18)]
      noActions false,
    staticCase "a schema without actions, a policy that names an action" [readAdults] noActions false
  ]

/-- The cases are the ones the suite says they are. -/
def sanityTests : TestSuite IO :=
  suite "the cases of the typing pass test are what they say" [
    test "the unvisited branches are accepted by typecheckPolicy in every environment" ⟨fun _ =>
      checkEq ([unvisitedType, unvisitedAction].map fun p =>
        (sampleSchema.environments.all fun env => (typecheckPolicy p env).isOk))
        [true, true]⟩,
    test "checkEntities is what rejects them" ⟨fun _ =>
      checkEq ([unvisitedType, unvisitedAction, unvisitedDeclared].map fun p =>
        (checkEntities sampleSchema p.toExpr).isOk) [false, false, true]⟩,
    test "never and the declared variant are impossiblePolicy for Cedar's validate" ⟨fun _ =>
      checkEq ([never, unvisitedDeclared].map fun p =>
        match validate [p] sampleSchema with
        | .error (.impossiblePolicy _) => true
        | _ => false) [true, true]⟩,
    test "the schema illFormed is not well formed, sampleSchema is" ⟨fun _ =>
      checkEq (illFormed.validateWellFormed.isOk, sampleSchema.validateWellFormed.isOk) (false, true)⟩
  ]

open Tests.Template in
/-- A set with templates over `Tests.Template.schema`. -/
def tinp (statics : Policies) (ts : List (String × Template))
    (ls : TemplateLinkedPolicies) : Cedarc.TInput :=
  { statics, templates := ts, links := ls }

open Tests.Template in
def link (id tid : String) (us : List (SlotID × EntityUID)) : TemplateLinkedPolicy :=
  { id, templateId := tid, slotEnv := Map.make us }

open Tests.Template in
/-- The outcome of `compileSetT`, both kinds, and the spec-side outcome: the schema is well formed,
    `validatePolicies` accepts the statics, and `validatePolicy` accepts each linked policy. -/
def templCase (name : String) (inp : Cedarc.TInput) (expect : Bool) : TestCase IO :=
  test name ⟨fun _ =>
    let comp := [Cedarx.Packed.Kind.full, Cedarx.Packed.Kind.decision].map fun k => (Cedarc.compileSetT inp schema k).isOk
    let linked : Bool := match inp.linked with
      | .ok lps => lps.all fun p => (Cedarc.validatePolicy p schema).isOk
      | .error _ => false
    let spec := schema.validateWellFormed.isOk && (Cedarc.validatePolicies inp.statics schema).isOk &&
      linked
    checkEq (comp, spec) ([expect, expect], expect)⟩

open Tests.Template in
def templateTests : TestSuite IO :=
  suite "the typing pass and the links of templates" [
    templCase "T2 linked to Group::\"g\", a valid link"
      (tinp [] [("T2", find "T2")] [link "L" "T2" [("?principal", uid "Group" "g")]]) true,
    templCase "T4 linked to Color::\"green\", an invalid link"
      (tinp [] [("T4", find "T4")] [link "L" "T4" [("?principal", uid "Color" "green")]]) false,
    templCase "a valid link and a static policy that does not typecheck"
      (tinp [noAttr] [("T2", find "T2")] [link "L" "T2" [("?principal", uid "Group" "g")]]) false,
    test "T6 has no valid link, and no link of T6 passes validatePolicy" ⟨fun _ =>
      checkEq ((Cedarc.compileSetT (tinp [] [("T6", find "T6")] []) schema .full).isOk,
        (slotEnvs (slotsOf (find "T6"))).any fun se => linkedValid (find "T6") se == some true)
        (false, false)⟩
  ]

def tests : List (TestSuite IO) := [staticTests, sanityTests, templateTests]

end Tests.SinglePass
