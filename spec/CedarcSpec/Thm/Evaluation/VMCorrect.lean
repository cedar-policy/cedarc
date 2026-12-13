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
  CedarcSpec.Thm.Evaluation.VMCorrect — the executable VM on the
  program compiled from a merged typing computes Cedar's `evaluate`, up to
  erasure, for a request of any environment whose typing is in the merge.

  This composes `compile_correct` (compiler vs `InstrSem`, fuel
  `c.instrs.size`) with `run_sim_size` (packed VM vs `InstrSem` at that fuel),
  whose `EnvRel` hypothesis comes from `envRel_of_instance`
  (`Thm/Evaluation/InputOK.lean`). Not a `module`: `compile_correct` uses Cedar's
  non-module typing theorems.

  The merged typing `merge x ts` holds, at index `k`, the typing tree
  `atype env x ∅` of `x` in `env`, and `x` typechecks in `env`
  (`typeOf (subst env x) ∅ env = .ok _`). The theorem holds for every such `k`,
  i.e. for every environment the program was compiled for.

  Remaining hypotheses: `InstanceOfWellFormedEnvironment`, `InputsCanonical`,
  and `Store.ofEntities es = some store`. Running out of memory is an allowed
  outcome, not an assumption: `OutRel` relates every verdict to the VM's
  `outOfMemory`.
-/
import CedarcSpec.Thm.Compiler.CompileCorrect
import CedarcSpec.Thm.Evaluation.InputOK
import CedarxSpec.Thm.VM.ProgSim

open Cedarx

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation Cedar.Thm
open Cedarx.Packed Cedarx.InstrSem Cedarc.Compiler Cedarx.Simulate

open Cedarc.Merged in
/-- The VM's result on the program compiled from the merged typing of `x`: when
    Cedar returns `v` on a request of an environment `env` whose typing is in
    the merge, the VM returns a cell holding `erase v`; when Cedar returns an
    error other than `typeError`, the VM returns the same error. In both cases
    the VM may instead return `outOfMemory`. -/
theorem vm_correct {env : TypeEnv} {x : Expr} {ts : List ATree} {k : Nat}
    {tx : TypedExpr} {c' : Capabilities} {c : Compiled}
    {req : Request} {es : Entities} {store : Store}
    (hc : compile (merge x ts) = .ok c) (hk : ts[k]? = some (atype env x ∅))
    (hty : typeOf (subst env x) ∅ env = .ok (tx, c'))
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    match evaluate x req es with
    | .ok v => OutRel (.ok (erase v)) (runFull (toPacked c).1 req store (toPacked c).2).1
        (runFull (toPacked c).1 req store (toPacked c).2).2
    | .error e => e ≠ .typeError →
        (runFull (toPacked c).1 req store (toPacked c).2).1 = .err e ∨
        (runFull (toPacked c).1 req store (toPacked c).2).1 = .outOfMemory := by
  have h := compile_correct (req := req) (es := es) hc hk hty henv hin
  have hrel : EnvRel (Env.of c req es) (envP c req store) := envRel_of_instance henv hin hs
  split
  · next v hv =>
    rw [hv] at h
    exact run_sim_size c req es store hrel _ h (by simp)
  · next e he =>
    rw [he] at h
    intro hne
    have hs := run_sim_size c req es store hrel _ (h hne) (by simp)
    revert hs
    cases (runFull (toPacked c).1 req store (toPacked c).2).1 <;> simp [OutRel]
    exact fun h => h.symm

end Cedarc.Proof