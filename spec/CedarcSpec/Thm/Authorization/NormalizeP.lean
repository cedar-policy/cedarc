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
  CedarcSpec.Thm.Authorization.NormalizeP — what `normMerged` (`Exec/Normalize.lean`) returns:
  the policy is `Normed` (`rassocPolicy` of the policy, then possibly cut by `splitPolicy`) and
  its typing is `mergedIn` of that policy, given the typing of the policy it came from
  (`normMerged_typed`, `Thm/Authorization/NormalizeTyped.lean`).
  `Thm/Authorization/PolicyP.lean` and `Thm/Authorization/Normalize.lean` use them.
-/
module

public import CedarcSpec.Exec.Normalize
public import CedarcSpec.Thm.Authorization.NormalizeTyped
import all CedarcSpec.Exec.Normalize

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation Cedarc Cedarc.Normalize

/-- The policy `q` is the policy the compiler uses for `p`: `rassocPolicy p`, possibly with the
    body of its first condition cut after its leading safe conjuncts (`splitPolicy`). -/
@[expose] public def Normed (p q : Policy) : Prop :=
  q = rassocPolicy p ∨ ∃ k, q = splitPolicy k (rassocPolicy p)

public theorem normed_length {ps qs : Policies} (h : List.Forall₂ Normed ps qs) :
    ps.length = qs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- What `normMerged` returns: the policy is `Normed`, and its typing is its merged typing, if
    `m` is that of `p`. -/
public theorem normMerged_inv {envs : List TypeEnv} {p : Policy} {m : Merged.MTypedExpr}
    (hm : mergedIn p envs = .ok m) :
    Normed p (normMerged p m).1 ∧ mergedIn (normMerged p m).1 envs = .ok (normMerged p m).2 := by
  refine ⟨?_, normMerged_typed hm⟩
  unfold normMerged normMergedShare
  dsimp only
  cases policyCut (rassocPolicy p) (rassocPolicyM p m) with
  | none => exact .inl rfl
  | some k => exact .inr ⟨k, rfl⟩

/-- A list of policies through `normAll`, with their merged typings: the policies are `Normed`,
    the typings are the merged typings of the policies returned, and the list is the policies
    zipped with the typings. -/
public theorem normAll_inv {envs : List TypeEnv} :
    ∀ {ps : Policies} {ms : List Merged.MTypedExpr},
      List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms →
      List.Forall₂ Normed ps ((normAll ps ms).map Prod.fst) ∧
      List.Forall₂ (fun q m => mergedIn q envs = .ok m)
        ((normAll ps ms).map Prod.fst) ((normAll ps ms).map Prod.snd) ∧
      normAll ps ms = ((normAll ps ms).map Prod.fst).zip ((normAll ps ms).map Prod.snd)
  | [], [], .nil => ⟨.nil, .nil, rfl⟩
  | p :: ps, m :: ms, .cons hpm hrest => by
    obtain ⟨hn, hm⟩ := normMerged_inv hpm
    obtain ⟨h1, h2, h3⟩ := normAll_inv hrest
    have hc : normAll (p :: ps) (m :: ms) =
        normMerged p m :: normAll ps ms := rfl
    rw [hc]
    simp only [List.map_cons, List.zip_cons_cons]
    refine ⟨.cons hn h1, .cons hm h2, ?_⟩
    rw [← h3]

end Cedarc.Proof
