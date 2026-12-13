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
  CedarcSpec.Thm.Compiler — top-level theorem: the compiler is
  correct against the readable semantics of the bytecode.

  `InstrSem.run` (`CedarxSpec/Semantics/InstrSem.lean`) runs a compiled program over a
  stack of Cedar values with Cedar's own operators. The compiler takes the
  merged typing of an expression (`Exec/MergedTyping.lean`) and emits one
  program. For every environment whose typing is in the merge and in which the
  expression typechecks, on a request of that environment, the program returns
  what Cedar's `evaluate` returns, up to `erase` (its sets rebuilt with
  `Set.make`). Lemmas: `Thm/Compiler/`.
-/
import CedarcSpec.Thm.Compiler.CompileCorrect

open Cedarx

namespace Cedarc.Thm
open Cedar.Spec Cedar.Validation Cedar.Thm
open Cedarx.Packed Cedarx.InstrSem Cedarc.Compiler

open Cedarc.Merged in
/-- The program compiled from a merged typing that holds `env`'s typing tree of
    `x` (at index `k`), where `x` typechecks in `env`, run in the ISA semantics
    for `c.instrs.size` steps on a request of `env`, returns Cedar's value up to
    erasure, or Cedar's error (`Thm/Compiler/CompileCorrect.lean`). -/
theorem compiler_correct {env : TypeEnv} {x : Expr} {ts : List ATree} {k : Nat}
    {tx : TypedExpr} {c' : Capabilities} {c : Compiled} {req : Request} {es : Entities}
    (hc : compile (merge x ts) = .ok c) (hk : ts[k]? = some (atype env x ∅))
    (hty : typeOf (substituteAction env.reqty.action x) ∅ env = .ok (tx, c'))
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es) :
    match evaluate x req es with
    | .ok v => InstrSem.run c.instrs.size c req es = .ok (erase v)
    | .error e => e ≠ .typeError → InstrSem.run c.instrs.size c req es = .err e :=
  compile_correct hc hk hty henv hin

end Cedarc.Thm