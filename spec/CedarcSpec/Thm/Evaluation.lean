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
  CedarcSpec.Thm.Evaluation — top-level theorems: the executable VM
  computes Cedar's `evaluate` on an expression compiled once for all the
  environments of its merged typing.

  `inputs_related` derives the VM theorem's `EnvRel` from Cedar's
  `InstanceOfWellFormedEnvironment`, `InputsCanonical` (sets and maps
  well-formed) and `Store.ofEntities es = some store`. `vm_correct` composes
  `Thm.compiler_correct` and `Thm.vm_simulates_isa`. Lemmas:
  `Thm/Evaluation/`.
-/
import CedarcSpec.Thm.Evaluation.InputOK
import CedarcSpec.Thm.Evaluation.VMCorrect

open Cedarx

namespace Cedarc.Thm
open Cedar.Spec Cedar.Validation Cedar.Thm
open Cedarx.Packed Cedarx.InstrSem Cedarc.Compiler Cedarx.Simulate

/-- Well-typed canonical inputs give the `EnvRel` hypothesis of
    `vm_simulates_isa` (`Thm/Evaluation/InputOK.lean`). -/
theorem inputs_related {c : Compiled} {req : Request} {es : Entities} {store : Store}
    {env : TypeEnv} (henv : InstanceOfWellFormedEnvironment req es env)
    (hin : InputsCanonical req es) (hs : Store.ofEntities es = some store) :
    EnvRel (Env.of c req es) (envP c req store) :=
  Proof.envRel_of_instance henv hin hs

open Cedarc.Merged in
/-- `compiler_correct` composed with `vm_simulates_isa`, with `EnvRel` from
    `inputs_related` (`Thm/Evaluation/VMCorrect.lean`): for every environment
    `env` whose typing tree of `x` is in the merge (at index `k`) and in which
    `x` typechecks, on a request of `env`. -/
theorem vm_correct {env : TypeEnv} {x : Expr} {ts : List ATree} {k : Nat}
    {tx : TypedExpr} {c' : Capabilities} {c : Compiled}
    {req : Request} {es : Entities} {store : Store}
    (hc : compile (merge x ts) = .ok c) (hk : ts[k]? = some (atype env x ∅))
    (hty : typeOf (substituteAction env.reqty.action x) ∅ env = .ok (tx, c'))
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    match evaluate x req es with
    | .ok v => OutRel (.ok (erase v)) (runFull (toPacked c).1 req store (toPacked c).2).1
        (runFull (toPacked c).1 req store (toPacked c).2).2
    | .error e => e ≠ .typeError →
        (runFull (toPacked c).1 req store (toPacked c).2).1 = .err e ∨
        (runFull (toPacked c).1 req store (toPacked c).2).1 = .outOfMemory :=
  Proof.vm_correct hc hk hty henv hin hs

end Cedarc.Thm