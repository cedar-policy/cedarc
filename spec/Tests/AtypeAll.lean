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
  Tests of the one walk over all environments (`Merged.atypeAll`,
  `CedarcSpec/Exec/MergedTyping.lean`; `Thm/MergedTyping/All.lean`, `atypeAll_merge`).

  For each expression and schema: the `MTypedExpr` that `atypeAll` builds is, node by node and
  environment by environment, the one `merge` builds from the per-environment `atype`
  (`NormalizeTyped.sameTyping`), and its root results are `typeOf` on the expression with each
  environment's action substituted (compared by `repr`, since `TypedExpr` has no `BEq`). The
  expressions are the policies of `Tests/Examples.lean` and `Tests/NormalizeTyped.lean` and a few
  that use the constructors those do not: `if`, `||`, `!`, `has` guarding a read, a set, a
  record, an extension call, and a type error in every environment.
-/
import Tests.NormalizeTyped

namespace Tests.AtypeAll

open Cedar.Spec Cedar.Validation
open Cedarx Cedarc Cedarc.Merged
open UnitTest
open Tests.Util Tests.Examples Tests.NormalizeTyped

/-- `atypeAll` agrees with `merge` of `atype` and with `typeOf` on `x` over `schema`. -/
def agrees (schema : Schema) (x : Expr) : Bool :=
  let envs := schema.environments
  let (m, rs) := atypeAll x (envs.map fun env => (env, some (subst env x, ∅)))
  sameTyping m (merge x (envs.map fun env => atype env x ∅)) &&
    rs.map reprStr == envs.map fun env => reprStr (some (typeOf (subst env x) ∅ env))

def ctx : Expr := .var .context
def res : Expr := .var .resource

/-- `if action == read then 18 <= principal.age else resource.owner == principal`. -/
def iteX : Expr := .ite (actionIs readAct) (ageAtLeast 18) ownerIsP

/-- `!(action == write) || principal.age < 60`. -/
def orNotX : Expr := .or (.unaryApp .not (actionIs writeAct)) (ageLt 60)

/-- `context has flag && context.flag`: typed in `read`, `ff` in `write`. -/
def guardX : Expr := .and (.hasAttr ctx "flag") (.getAttr ctx "flag")

/-- `[1, principal.age].contains(2)`. -/
def setX : Expr := .binaryApp .contains (.set [eInt 1, age]) (eInt 2)

/-- `{a: principal.age, b: action}.a < 3`. -/
def recordX : Expr := .binaryApp .less (.getAttr (.record [("a", age), ("b", .var .action)]) "a") (eInt 3)

/-- `decimal("1.5").lessThan(decimal("2.0"))`, behind `action == read`. -/
def callX : Expr :=
  .and (actionIs readAct)
    (.call .lessThan [.call .decimal [eStr "1.5"], .call .decimal [eStr "2.0"]])

/-- `"a" < 1`: an error in every environment. -/
def errX : Expr := .binaryApp .less (eStr "a") (eInt 1)

/-- `context has flag.x`, an extended `has`. -/
def extHasX : Expr := .extHasAttr ctx "flag" ["x"]

def cases : List (String × Schema × Expr) := [
  ("shared", sampleSchema, shared.toExpr),
  ("plain", sampleSchema, plain.toExpr),
  ("prefixed", sampleSchema, prefixed.toExpr),
  ("unless", sampleSchema, unlessP.toExpr),
  ("several", sampleSchema, several.toExpr),
  ("flagged", flagSchema, flagged.toExpr),
  ("samplePolicy", sampleSchema, samplePolicy.toExpr),
  ("readAdults", sampleSchema, readAdults.toExpr),
  ("writeOrOld", sampleSchema, writeOrOld.toExpr),
  ("deadEverywhere", sampleSchema, deadEverywhere.toExpr),
  ("errFalse", sampleSchema, errFalse.toExpr),
  ("readOrDelete", threeSchema, readOrDelete.toExpr),
  ("if", threeSchema, iteX),
  ("or and not", sampleSchema, orNotX),
  ("has guarding a read", flagSchema, guardX),
  ("set", sampleSchema, setX),
  ("record", sampleSchema, recordX),
  ("call", threeSchema, callX),
  ("error everywhere", sampleSchema, errX),
  ("extended has", flagSchema, extHasX)
]

def tests : List (TestSuite IO) := [
  suite "atypeAll is merge of the per-environment atype" (cases.map fun (name, schema, x) =>
    test name ⟨fun _ => checkEq (agrees schema x) true⟩)
]

end Tests.AtypeAll
