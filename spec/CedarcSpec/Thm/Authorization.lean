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
  CedarcSpec.Thm.Authorization — top-level theorems: a policy set,
  compiled once for a schema and run by the VM, gives Cedar's `isAuthorized`
  response, or its decision, on requests of every environment of the schema.

  `compilePolicySet ps schema kind` compiles to one program. Of kind `.full`,
  it is correct for the whole response (`authorization_correct`). Of kind
  `.decision`, it is correct only for the decision, and the decision path uses that
  to skip work (`Exec/DecisionPath.lean`; `decision_correct`). `compileDecision`
  returns the same decision program alone (`decision_only_correct`). On a set
  of the other kind, `isAuthorizedP` and `decideP` fail with `wrongKind`
  (`authorization_wrongKind`, `decision_wrongKind`).

  The theorems have two hypotheses on the request `req` and the entities `es`.
  They are an instance of an environment of the schema
  (`env ∈ schema.environments` and Cedar's `InstanceOfWellFormedEnvironment req
  es env`). They are canonical (`InputsCanonical req es`): the sets and maps of
  the context, the attributes, the tags and the entity map are sorted and
  duplicate-free, as `Set.make` and `Map.make` build them (`docs/DESIGN.md` §3.4).

  The statements mention only the executable functions (`compilePolicySet`,
  `compileDecision`, `Store.ofEntities`, `isAuthorizedP`, `decideP`,
  `decideProg`, in `Exec/Authorizer.lean`, `CedarxSpec/Exec/Authorizer.lean`
  and `CedarxSpec/Exec/Store.lean`) and
  Cedar's spec (`evaluate`, `isAuthorized`, `InstanceOfWellFormedEnvironment`,
  `Schema.environments`). The intermediate semantics are used only inside the
  proofs.

  The VM's own failures are `outOfFuel`, `outOfMemory` and `fault`. Only
  `outOfMemory` can happen on a compiled set of the right kind
  (`authorization_correct`).

  A set with templates (`TInput`), compiled by `compileSetT`, gives Cedar's
  response (`authorization_correct_t`), or its decision
  (`decision_correct_t`), on the static policies followed by the linked
  policies (`TInput.linked`), on the same hypotheses.

  Lemmas: `Thm/Authorization/`.
-/
import CedarcSpec.Thm.Authorization.PolicyCorrect
import CedarcSpec.Thm.Authorization.TemplateCorrect

open Cedarx

namespace Cedarc.Thm
open Cedar.Spec Cedar.Validation Cedar.Thm
open Cedarx.Packed Cedarx.InstrSem Cedarc.Compiler Cedarx.Simulate

/-- The VM's run of a compiled policy set returns Cedar's response (decision,
    determining policies, erroring policies) on every request of every
    environment of the schema, unless the VM runs out of memory. In particular
    the VM never runs out of fuel and never faults
    (`Thm/Authorization/PolicyCorrect.lean`). -/
theorem authorization_correct {ps : Policies} {schema : Schema} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (hcps : compilePolicySet ps schema .full mode = .ok cps) (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    isAuthorizedP cps req store = .ok (isAuthorized req es ps) ∨
    isAuthorizedP cps req store = .error .outOfMemory :=
  Proof.isAuthorizedP_correct hcps hmem henv hin hs

/-- A policy set compiled for its decision only, run by the VM, returns
    Cedar's decision on every request of every environment of the schema,
    unless the VM runs out of memory. -/
theorem decision_only_correct {ps : Policies} {schema : Schema} {p : PProg} {env : TypeEnv}
    {req : Request} {es : Entities} {store : Store}
    (hp : compileDecision ps schema = .ok p) (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    decideProg p req store = .ok (isAuthorized req es ps).decision ∨
    decideProg p req store = .error .outOfMemory :=
  Proof.compileDecision_correct hp hmem henv hin hs

/-- The VM's run of a policy set compiled to its decision program returns
    Cedar's decision on every request of every environment of the schema,
    unless the VM runs out of memory. -/
theorem decision_correct {ps : Policies} {schema : Schema} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (hcps : compilePolicySet ps schema .decision mode = .ok cps) (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    decideP cps req store = .ok (isAuthorized req es ps).decision ∨
    decideP cps req store = .error .outOfMemory :=
  Proof.decideP_correct hcps hmem henv hin hs

/-- The full response of a policy set compiled to its decision program fails
    with `wrongKind`. -/
theorem authorization_wrongKind {ps : Policies} {schema : Schema} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (hcps : compilePolicySet ps schema .decision mode = .ok cps)
    (req : Request) (store : Store) :
    isAuthorizedP cps req store = .error .wrongKind := by
  unfold isAuthorizedP
  rw [(Proof.compilePolicySet_inv hcps).1]

/-- The decision of a policy set compiled to its full program fails with
    `wrongKind`. -/
theorem decision_wrongKind {ps : Policies} {schema : Schema} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (hcps : compilePolicySet ps schema .full mode = .ok cps)
    (req : Request) (store : Store) :
    decideP cps req store = .error .wrongKind := by
  unfold decideP
  rw [(Proof.compilePolicySet_inv hcps).1]

/-- The VM's run of a policy set with templates, compiled once for a schema,
    returns Cedar's response on the static policies followed by the linked
    policies, on every request of every environment of the schema, unless the VM
    runs out of memory (`Thm/Authorization/TemplateCorrect.lean`). -/
theorem authorization_correct_t {inp : TInput} {schema : Schema} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (hcps : compileSetT inp schema .full mode = .ok cps) (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    ∃ lps, inp.linked = .ok lps ∧
      (isAuthorizedP cps req store = .ok (isAuthorized req es (inp.statics ++ lps)) ∨
       isAuthorizedP cps req store = .error .outOfMemory) :=
  Proof.isAuthorizedP_correct_t hcps hmem henv hin hs

/-- The VM's run of a policy set with templates compiled to its decision program
    returns Cedar's decision on the static policies followed by the linked
    policies, on every request of every environment of the schema, unless the VM
    runs out of memory. -/
theorem decision_correct_t {inp : TInput} {schema : Schema} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (hcps : compileSetT inp schema .decision mode = .ok cps) (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    ∃ lps, inp.linked = .ok lps ∧
      (decideP cps req store = .ok (isAuthorized req es (inp.statics ++ lps)).decision ∨
       decideP cps req store = .error .outOfMemory) :=
  Proof.decideP_correct_t hcps hmem henv hin hs

end Cedarc.Thm