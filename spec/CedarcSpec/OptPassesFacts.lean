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
  CedarcSpec.OptPassesFacts — the facts of `FullPath.codeOf_exec` about an item come from the
  invariant of the new item of a step (`Level1.Inv`: its typing is `mergedIn`), not from `Sim`.
-/
import CedarcSpec.OptPassesTransfer
import CedarcSpec.Thm.Authorization.PolicyCorrect
import CedarcSpec.Thm.Authorization.TemplateCorrect

namespace Cedarc.OptPasses
open Cedar.Spec Cedar.Validation Cedar.Thm Cedarc Cedarc.IR Cedarc.Pass
open Cedarc.DecisionPath

/-- The facts that `codeOf_exec` needs of an item come from its typing: `ItemOK`,
    `ItemSafe`, and `hdrop`. -/
theorem item_facts_of_inv {envs : List TypeEnv} {it : Item}
    (hi : mergedIn it.2.1 envs = .ok it.2.2) {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) (hmem : env ∈ envs) :
    ItemOK req es it ∧ ItemSafe envs req es it ∧
      (FullPath.falseEverywhere it = true → stat it.2.1.toExpr req es = 0) := by
  obtain ⟨k, p, m⟩ := it
  obtain ⟨-, h2, h3⟩ := Cedarc.Proof.mergedFacts hi hmem henv
  refine ⟨⟨h2, h3⟩, ?_, fun hf => ?_⟩
  · exact Cedarc.Proof.itemSafe_of_merged (Cedarc.Proof.mergedIn_inv hi)
      (fun env' he' => by
        obtain ⟨tx, htx⟩ := Cedarc.Proof.Merged.mergedIn_typechecks hi env' he'
        exact ⟨tx, htx⟩) hmem henv
  · exact Cedarc.Proof.items_false_in hi hmem henv (0, p, m) (by simp [index]) hf

end Cedarc.OptPasses
