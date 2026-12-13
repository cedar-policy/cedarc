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
  CedarcSpec.Thm.Union — Cedar's response on a concatenation of policy lists is
  the combination of the responses on the parts.

  `isAuthorized` (`Cedar/Spec/Authorizer.lean`) computes the satisfied forbids,
  the satisfied permits and the erroring policies of a list with `filterMap`, and
  `filterMap` of an append is the append of the `filterMap`s. So each of the three
  sets of `ps₁ ++ ps₂` is the union of the sets of `ps₁` and `ps₂`:

  * `satisfiedPolicies_append`, `errorPolicies_append`: for two lists;
  * `satisfiedPolicies_flatten`, `errorPolicies_flatten`: for a list of lists,
    with `unionAll`;
  * `isAuthorized_flatten`: the response on `pss.flatten` is the one built from the
    union of the parts' sets;
  * `isAuthorized_flatten_decision`: it allows iff no part has a satisfied forbid
    and some part has a satisfied permit. A part's decision alone does not
    determine it: a part denies both when a forbid holds and when no permit holds.

  None of these needs the policy ids to be distinct. This is the Cedar side of
  `MultiPolicySet` (docs/MULTI_POLICY_SET.md §2, step R1).

  A module, so that it can unfold Cedar's authorizer.
-/
module

public import Cedar.Spec.Authorizer
public import Cedar.Thm.Data.Set
import all Cedar.Spec.Authorizer

namespace Cedarc.Thm
open Cedar.Spec Cedar.Data

/-- The union of a list of sets. -/
public def unionAll (ss : List (Set PolicyID)) : Set PolicyID := ss.foldr (· ∪ ·) Set.empty

public theorem mem_unionAll (ss : List (Set PolicyID)) (a : PolicyID) :
    a ∈ unionAll ss ↔ ∃ s ∈ ss, a ∈ s := by
  induction ss with
  | nil => simp [unionAll, Set.not_mem_empty]
  | cons s ss ih =>
    simp only [unionAll, List.foldr_cons] at ih ⊢
    rw [Set.mem_union, ih]
    simp

public theorem isEmpty_unionAll (ss : List (Set PolicyID)) :
    (unionAll ss).isEmpty ↔ ∀ s ∈ ss, s.isEmpty := by
  simp only [Set.empty_iff_not_exists, mem_unionAll]
  constructor
  · intro h s hs ⟨a, ha⟩
    exact h ⟨a, s, hs, ha⟩
  · intro h ⟨a, s, hs, ha⟩
    exact h s hs ⟨a, ha⟩

theorem make_append (xs ys : List PolicyID) :
    Set.make (xs ++ ys) = Set.make xs ∪ Set.make ys := by
  rw [← Set.make_elts (Set.union_wf (Set.make_wf xs) (Set.make_wf ys)), Set.make_make_eqv]
  simp only [List.Equiv, List.subset_def]
  constructor <;> intro x hx <;>
    simpa [Set.mem_elts_iff_mem_set, Set.mem_union, Set.mem_make] using hx

public theorem satisfiedPolicies_append (eff : Effect) (ps₁ ps₂ : Policies) (req : Request)
    (es : Entities) :
    satisfiedPolicies eff (ps₁ ++ ps₂) req es =
      satisfiedPolicies eff ps₁ req es ∪ satisfiedPolicies eff ps₂ req es := by
  simp only [satisfiedPolicies, List.filterMap_append, make_append]

public theorem errorPolicies_append (ps₁ ps₂ : Policies) (req : Request) (es : Entities) :
    errorPolicies (ps₁ ++ ps₂) req es = errorPolicies ps₁ req es ∪ errorPolicies ps₂ req es := by
  simp only [errorPolicies, List.filterMap_append, make_append]

public theorem satisfiedPolicies_flatten (eff : Effect) (pss : List Policies) (req : Request)
    (es : Entities) :
    satisfiedPolicies eff pss.flatten req es =
      unionAll (pss.map (satisfiedPolicies eff · req es)) := by
  induction pss with
  | nil => simp [satisfiedPolicies, unionAll]
  | cons ps pss ih =>
    rw [List.flatten_cons, satisfiedPolicies_append, ih]
    rfl

public theorem errorPolicies_flatten (pss : List Policies) (req : Request) (es : Entities) :
    errorPolicies pss.flatten req es = unionAll (pss.map (errorPolicies · req es)) := by
  induction pss with
  | nil => simp [errorPolicies, unionAll]
  | cons ps pss ih =>
    rw [List.flatten_cons, errorPolicies_append, ih]
    rfl

/-- **Cedar's response on a union of policy lists.** The satisfied forbids, the
    satisfied permits and the erroring policies of `pss.flatten` are the unions of
    those of the parts, and the response is built from them as `isAuthorized` builds
    it. -/
public theorem isAuthorized_flatten (req : Request) (es : Entities) (pss : List Policies) :
    isAuthorized req es pss.flatten =
      let forbids := unionAll (pss.map (satisfiedPolicies .forbid · req es))
      let permits := unionAll (pss.map (satisfiedPolicies .permit · req es))
      let erroringPolicies := unionAll (pss.map (errorPolicies · req es))
      if forbids.isEmpty && !permits.isEmpty
      then { decision := .allow, determiningPolicies := permits, erroringPolicies }
      else { decision := .deny, determiningPolicies := forbids, erroringPolicies } := by
  simp only [isAuthorized, satisfiedPolicies_flatten, errorPolicies_flatten]

/-- The decision on the union: no part has a satisfied forbid, and some part has a
    satisfied permit. A part's decision alone does not determine it (§2 of
    docs/MULTI_POLICY_SET.md). -/
public theorem isAuthorized_flatten_decision (req : Request) (es : Entities)
    (pss : List Policies) :
    (isAuthorized req es pss.flatten).decision = .allow ↔
      (∀ ps ∈ pss, (satisfiedPolicies .forbid ps req es).isEmpty) ∧
      (∃ ps ∈ pss, (satisfiedPolicies .permit ps req es).isEmpty = false) := by
  rw [isAuthorized_flatten]
  have hf := isEmpty_unionAll (pss.map (satisfiedPolicies .forbid · req es))
  have hp := isEmpty_unionAll (pss.map (satisfiedPolicies .permit · req es))
  simp only [List.forall_mem_map] at hf hp
  generalize unionAll (pss.map (satisfiedPolicies .forbid · req es)) = F at hf ⊢
  generalize unionAll (pss.map (satisfiedPolicies .permit · req es)) = P at hp ⊢
  cases hF : F.isEmpty <;> cases hP : P.isEmpty <;> simp only [hF, hP] at hf hp <;>
    simp_all

end Cedarc.Thm
