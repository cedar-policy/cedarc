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
import CedarcProofs.CompleteDecisionMain
import CedarcSpec.Thm.Authorization.NormalizeP

/-!
# The compilable typings of the two callers of `DecisionPath.codeOf`

`decision_path_code_of_complete` needs the Lean typings it is given to be compilable
(`Pass.Compilable`). The Lean compiler calls `DecisionPath.codeOf` in `templateDecisionBlock`, on
`[normMerged p m]` with `mergedIn p envs = .ok m`, and in `forbidsProg`, on the static forbids
(with effect `permit`) and their typings from `typePolicies`. In both, the typings are compilable
(`templateDecisionBlock_compilable`, `forbidsProg_compilable`).
-/

open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass

namespace CedarcProofs

open Dec

/-- The merged typing of a policy over some environments is compilable. -/
theorem compilable_of_mergedIn {p : Policy} {envs : List TypeEnv} {m : Merged.MTypedExpr}
    (h : mergedIn p envs = .ok m) : Pass.Compilable p.toExpr m :=
  dItemOk_of_mergedIn (k := 0) h

/-- The policy of a template block, normalised, has a compilable typing. -/
theorem templateDecisionBlock_compilable {p : Policy} {envs : List TypeEnv} {m : Merged.MTypedExpr}
    (h : mergedIn p envs = .ok m) :
    ∀ x ∈ [Normalize.normMerged p m], Pass.Compilable x.1.toExpr x.2 := by
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  exact compilable_of_mergedIn (Cedarc.Proof.normMerged_inv h).2

/-- The static forbids of `forbidsProg`, with effect `permit`, have compilable typings. -/
theorem forbidsProg_compilable {ps : Policies} {ms : List Merged.MTypedExpr} {envs : List TypeEnv}
    (h : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    ∀ x ∈ (((ps.zip ms).filter (·.1.effect == .forbid)).map
      fun (p, m) => ({ p with effect := .permit }, m)), Pass.Compilable x.1.toExpr x.2 := by
  intro x hx
  obtain ⟨⟨p, m⟩, hpm, rfl⟩ := List.mem_map.1 hx
  have hz := (List.mem_filter.1 hpm).1
  have hc : Pass.Compilable p.toExpr m :=
    compilable_of_mergedIn (DecisionPath.zip_forall₂_mem (x := (p, m)) h hz)
  exact hc

end CedarcProofs
