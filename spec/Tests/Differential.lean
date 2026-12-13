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
  Tests.Differential — the differential oracle: does packed compile+run agree with
  the Cedar Lean spec (`evaluate`, `isAuthorized`)? Test code, not part of the
  executable path or the proofs.
-/
import CedarcSpec.Exec.Authorizer
import CedarxSpec.Exec.Authorizer
import Cedar.Spec.Evaluator
import Cedar.Spec.Authorizer
import Cedar.Validation

namespace Tests.Differential

open Cedarx Cedarx.Packed Cedarc
open Cedar.Spec

/-- Compare a packed outcome (with its final arena) to a spec `Result Value`.
    The top-of-stack cell is inline for bool and the numbers (payload is the
    value) and a ref for str/uid/set/record/ip (payload is an arena offset). Scalars are
    compared directly; composites are compared by erasing the spec value into
    the arena and running `refEq` (appends don't move existing bytes, so the
    result ref stays valid). -/
public def outcomeAgrees (o : POutcome) (arena : Arena) (spec : Result Value) : Bool :=
  match o, spec with
  | .ok t p, .ok v =>
    if t == TAG_BOOL then
      match v with | .prim (.bool b) => (p != 0) == b | _ => false
    else if isNum t then
      match v with
      | .prim (.int i)       => t == TAG_INT && p.toInt64 == i
      | .ext (.decimal d)    => t == TAG_DEC && p.toInt64 == d
      | .ext (.datetime dt)  => t == TAG_DT && p.toInt64 == dt.val
      | .ext (.duration du)  => t == TAG_DUR && p.toInt64 == du.val
      | _ => false
    else
      -- composite / string / uid: payload is an arena ref
      match eraseP arena v with
      | some (arena', r) => refEq (arena'.size * arena'.size + 1) arena' t p.toUInt32 (arena'.tag r) r == .yes
      | none => false
  | .err e₁, .error e₂ => e₁ == e₂
  | _, _ => false

/-- Do the request and entities conform to `env`? The programs are only meant
    for such inputs, so every differential check requires it rather than
    silently testing outside the assumption. -/
public def conformsTo (env : Cedar.Validation.TypeEnv) (req : Request) (es : Entities) : Bool :=
  Cedar.Validation.requestMatchesEnvironment env req &&
  match Cedar.Validation.entitiesMatchEnvironment env es with
  | .ok () => true
  | .error _ => false

/-- The schema with the entity and action tables of `env`. `env` is one of its
    environments; the others are those of the other actions of `env.acts`. -/
public def schemaOf (env : Cedar.Validation.TypeEnv) : Cedar.Validation.Schema :=
  { ets := env.ets, acts := env.acts }

/-- Differential check: compile `e` once for every environment of
    `schemaOf env` (the merged typing), run it on a request of `env`, and compare
    with `Cedar.Spec.evaluate`. False if the inputs do not conform to `env` or
    `e` does not typecheck in some environment of the schema. -/
public def packedAgreesWithSpec (env : Cedar.Validation.TypeEnv) (e : Expr) (req : Request)
    (es : Entities) : Bool :=
  let envs := (schemaOf env).environments
  conformsTo env req es && envs.any (conformsTo · req es) &&
  envs.all (fun env => (Cedar.Validation.typeOf
    (Cedar.Validation.substituteAction env.reqty.action e) ∅ env).isOk) &&
  match Store.ofEntities es, compile (Merged.mtypeOf (schemaOf env) e) with
  | some store, .ok c =>
    let (prog, arena) := toPacked c
    let (o, finalArena) := runFull prog req store arena
    outcomeAgrees o finalArena (evaluate e req es)
  | _, _ => false

/-- Differential check at the authorization level: compile `ps` once for
    `schemaOf env` and, on a request of `env`, compare the VM's response
    (`isAuthorizedP` on the full program: decision, determining and erroring
    policies, in both modes) and its decision (`decideP` on the
    decision program, and `decideProg` on `compileDecision`'s) with
    `Cedar.Spec.isAuthorized`. Each kind fails with `wrongKind` on the other
    entry point. -/
public def packedDecisionAgrees (env : Cedar.Validation.TypeEnv) (req : Request) (es : Entities)
    (ps : Policies) : Bool :=
  conformsTo env req es && (schemaOf env).environments.any (conformsTo · req es) &&
  let spec := isAuthorized req es ps
  -- the full program, in both modes
  ([FullPath.Mode.plain, .dispatch].all fun mode =>
    match Store.ofEntities es, compilePolicySet ps (schemaOf env) .full mode with
    | some store, .ok cps =>
      isAuthorizedP cps req store == .ok spec && decideP cps req store == .error .wrongKind
    | _, _ => false) &&
  -- the decision program
  (match Store.ofEntities es, compilePolicySet ps (schemaOf env) .decision with
    | some store, .ok cps =>
      decideP cps req store == .ok spec.decision && isAuthorizedP cps req store == .error .wrongKind
    | _, _ => false) &&
  -- the decision-only entry point
  match Store.ofEntities es, compileDecision ps (schemaOf env) with
  | some store, .ok p => decideProg p req store == .ok spec.decision
  | _, _ => false

end Tests.Differential