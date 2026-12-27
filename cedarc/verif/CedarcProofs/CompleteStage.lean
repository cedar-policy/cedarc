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
import CedarcProofs.CompleteDecisionBridge

/-!
# Completeness of the stages, on the typings that the Lean compiler computes

The Rust `decision_path.code_of` fails on typings that are not compilable (`Pass.Compilable`):
`block_cost` returns the error of `assemble.asm` where the Lean `blockCost` returns `0`, so the
Lean `codeOf` returns code. The Lean `compileTyped` on
`.decision` succeeds on every typing. So the completeness of these two stages holds only on the
typings that the Lean compiler computes. We define `CompileTypedComplete'`, which requires
`compile_typed` to succeed on the typings of `mergedIn` over the environments of the schema (those
of `typePolicies`), and `StageComplete'`, the completeness of the five stages that
`compile_set_t_i` calls, with `DecisionCodeOfComplete'` (`CompleteDecisionMain.lean`) for the
decision path.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc Cedarc.IR Cedarc.Pass

namespace CedarcProofs

/-- `authorizer.compile_typed` succeeds when the Lean `compileTyped` succeeds on typings that
    `mergedIn` computes over the environments of the schema, and `M` fits. -/
def CompileTypedComplete'
    (M : List Policy → List Merged.MTypedExpr → Schema → Kind → FullPath.Mode → Nat) : Prop :=
  ∀ {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy},
    List.Forall₂ RPolicy ps.val ps' →
    ∀ {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr} {ms' : List Merged.MTypedExpr},
    List.Forall₂ RMExpr ms.val ms' →
    ∀ {s : cedarc_kernel.types.Schema} {s' : Schema}, RSchema s s' →
    List.Forall₂ (fun p m => mergedIn p s'.environments = .ok m) ps' ms' →
    ∀ (kind : cedarc_kernel.bytecode.Kind) (mode : cedarc_kernel.full_path.Mode),
      (∃ q, compileTyped ps' ms' s' (absProgKind kind) (absMode mode) = .ok q) →
      M ps' ms' s' (absProgKind kind) (absMode mode) ≤ Usize.max →
      ∃ r, cedarc_kernel.authorizer.compile_typed ps ms s kind mode = ok (.Ok r)

/-- Completeness of the stages measured by `M`, on the typings that the Lean compiler
    computes. -/
def StageComplete' (M : StageMeas) : Prop :=
  CompileTypedComplete' M.typed ∧ FullCodeOfComplete M.fullCodeOf ∧
    DecisionCodeOfComplete' M.decisionCodeOf ∧ NormMergedComplete M.normMerged ∧
    CompileProgComplete M.prog

end CedarcProofs
