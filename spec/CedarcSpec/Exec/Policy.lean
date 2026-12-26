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
  CedarcSpec.Exec.Policy — the typing pass of `compilePolicySet`
  (`docs/COMPILER_DESIGN.md` §3, `docs/COMPILER_PASSES.md` §2.1).

  * `mergedIn p envs`: type `p.toExpr` in all environments of `envs` in one walk
    (`Merged.atypeAll`), fail where `typecheckPolicy` would (`checkRoot`), and return the
    merged typing. A template block uses it over the environments where the trueified template
    typechecks (`Exec/Authorizer.lean`, `envsLive`);
  * `mergedInC canon p schema`: `mergedIn p schema.environments` computed over classes of
    environments (`Merged.atypeC`): a node is typed once for the environments that agree on the
    request fields its subtree names (`mergedInC_eq`);
  * `typePolicies ps schema`: the one pass that checks the policies of a set. The schema is well
    formed, every policy names only declared entity types and actions (`checkEntities`), the schema
    has a request environment (`Cedarc.Schema.NonVacuous`), and every policy typechecks as a boolean
    in every request environment of the schema (`mergedInC`, which is
    `mergedIn p schema.environments`). It returns the merged typing of each policy, which every
    later pass takes as its input. A policy typed `false` in every environment (`impossiblePolicy`)
    is accepted.

  Cedar's validator is not part of the compiler. `validatePolicy` and `validatePolicies` are
  in `Thm/Compilation/Spec.lean`, where the theorems that compare them to `typePolicies` are.
-/
module

public import CedarcSpec.Exec.Compiler
public import CedarcSpec.Exec.SchemaCheck
public import Cedar.Spec.Policy
public import Cedar.Spec.Response
public import Cedar.Validation.Validator
public import Cedar.Validation.EnvironmentValidator

namespace Cedarc

open Cedarx
open Cedar.Spec
open Cedarx Cedarc

/-- The typing trees of `p` in every request environment of `schema`, in the
    order of `schema.environments` (`Exec/MergedTyping.lean`). The compiler does not run it:
    it is the per-environment typing the theorems state facts about (`Thm.merged_root_anns`). -/
public def policyTypings (p : Policy) (schema : Cedar.Validation.Schema) : List Merged.ATree :=
  schema.environments.map fun env => Merged.atype env p.toExpr ∅

/-- Check, from its root result `r` in `env`, that `p` typechecks in `env` as
    `typecheckPolicy` requires: the root's type is a subtype of `Bool`. -/
public def checkRoot (p : Policy) (env : Cedar.Validation.TypeEnv) (r : Cedar.Validation.ResultType) :
    Except String Unit :=
  match r with
  | .ok (tx, _) =>
    if tx.typeOf ⊑ .bool .anyBool then .ok ()
    else .error s!"policy {p.id} is not boolean under ({env.reqty.principal}, {env.reqty.action}, {env.reqty.resource})"
  | .error e =>
    .error s!"policy {p.id} does not typecheck under ({env.reqty.principal}, {env.reqty.action}, {env.reqty.resource}): {repr e}"

/-- `checkRoot` on the root of a typing tree. The root's annotation is `typeOf` on
    `p.toExpr` with `env`'s action substituted (`Thm/MergedTyping.lean`), so this succeeds
    exactly when `typecheckPolicy p env` does (`Thm.checkTyping_agrees`). -/
public def checkTyping (p : Policy) (env : Cedar.Validation.TypeEnv) (t : Merged.ATree) :
    Except String Unit :=
  checkRoot p env t.res

/-- The merged typing of `p` over `envs` and its root result in each environment, in the
    order of `envs`, from one walk over all environments (`Merged.atypeAll`), each with its
    action substituted once and empty capabilities. -/
public def typeAllIn (p : Policy) (envs : List Cedar.Validation.TypeEnv) :
    Merged.MTypedExpr × List Cedar.Validation.ResultType :=
  let r := Merged.atypeAll p.toExpr (envs.map fun env => (env, some (Merged.subst env p.toExpr, ∅)))
  (r.1, r.2.map Merged.resOf)

/-- The root results of `p` in each environment of `envs` (`typeAllIn`). -/
public def rootTypes (p : Policy) (envs : List Cedar.Validation.TypeEnv) :
    List Cedar.Validation.ResultType :=
  (typeAllIn p envs).2

/-- The merged typing of `p` over the environments `envs` (`docs/COMPILER_DESIGN.md` §3): type
    `p` in all environments in one walk (`typeAllIn`), and fail if it does not typecheck in one
    of them (`checkRoot`, as `typecheckPolicy`). It does not depend on which environment a
    request belongs to. It is `merge` of the per-environment typings, and succeeds exactly when
    `typecheckPolicy p env` succeeds for every `env ∈ envs` (`Proof.mergedIn_eq`). -/
public def mergedIn (p : Policy) (envs : List Cedar.Validation.TypeEnv) :
    Except String Merged.MTypedExpr := do
  let r := typeAllIn p envs
  (envs.zip r.2).forM fun (env, rt) => checkRoot p env rt
  .ok r.1

/-- `typeAllIn` by classes of environments (`Merged.typeAllC`): the merged typing of `p` over
    `envs` and its root result in each environment. -/
public def typeAllInC (canon : List (List Nat)) (p : Policy)
    (envs : List Cedar.Validation.TypeEnv) :
    Merged.MTypedExpr × List Cedar.Validation.ResultType :=
  Merged.typeAllC canon envs p.toExpr

/-- The merged typing of `p` over the environments of `schema`, from the typing by classes of
    environments (`Merged.typeAllC`): each node is typed once per set of environments that agree
    on the fields of the request type its subtree names. It is `mergedIn p schema.environments`
    (`Proof.mergedInC_eq`, with `canon` the table of the environments of the schema, built once
    for all policies); the root check is `checkRoot` in each environment of the schema, as in
    `mergedIn`. -/
public def mergedInC (canon : List (List Nat)) (p : Policy) (schema : Cedar.Validation.Schema) :
    Except String Merged.MTypedExpr := do
  let envs := schema.environments
  let r := typeAllInC canon p envs
  (envs.zip r.2).forM fun (env, rt) => checkRoot p env rt
  .ok r.1

/-- The policy names only declared entity types and actions (`checkEntities`). -/
public def checkNames (schema : Cedar.Validation.Schema) (p : Policy) : Except String Unit :=
  (Cedar.Validation.checkEntities schema p.toExpr).mapError
    (s!"policy {p.id} names an undeclared entity type or action: {repr ·}")

/-- The typing pass: the schema is well formed, every policy names only declared entity types and
    actions (`checkEntities`, which `typeOf` does not see in a branch it never visits), the schema
    is non-vacuous (`Cedarc.Schema.NonVacuous`), and every policy typechecks as a boolean in every
    environment of the schema (`mergedInC`), with its merged typing returned in the order of `ps`. A
    policy typed `false` in every environment (`impossiblePolicy`) is accepted, as cedar-policy does
    (it only warns): such a policy is still evaluated as Cedar evaluates it, since `a && false` is
    typed `false` even when `a` can raise an error. `compilePolicySet` and `compileDecision` call it
    once, and the passes after it do not check typing again. It succeeds exactly when the schema is
    well formed and non-vacuous and `validatePolicies` accepts the set (`accepted_compiles`,
    `compiles_accepted`). -/
public def typePolicies (ps : Policies) (schema : Cedar.Validation.Schema) :
    Except String (List Merged.MTypedExpr) := do
  schema.validateWellFormed.mapError (s!"schema is not well formed: {·}")
  ps.forM (checkNames schema)
  if schema.environments.isEmpty then throw Cedarc.Schema.noEnvironmentError
  let canon := Merged.canonTab schema.environments
  ps.mapM (mergedInC canon · schema)

end Cedarc
