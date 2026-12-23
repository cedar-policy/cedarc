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
  Store insensitivity: whether a store holds the schema's action entities does not change
  what a checked run sees.

  * `insertActions_insensitive`: two well-formed stores that agree on every UID that is not an
    action of the schema, and whose `insertActions` both pass `checkEntities`, give the same
    entities. `checkEntities` fixes an action entity of a store to the schema's (no
    attributes or tags, the schema's ancestors), which is the entity `insertActions` inserts.
  * `checked_response_insensitive`: hence the same Cedar response.
  * `checked_store_insensitive`, `checked_store_decision_insensitive`: the same for the Lean
    checked entry points: on two stores `checkStore` accepts, a request gets the same answer
    from `isAuthorizedChecked` (`decideChecked`) whenever both return one.
-/
import CedarcSpec.Thm.InsertActions
import CedarcSpec.Thm.CheckedAuthorization

namespace Cedarc.Schema.Thm
open Cedar.Spec Cedar.Validation Cedar.Data Cedarc.Schema Cedarx.Packed

/-- `es` and `es'` agree on every UID that is not an action of `cs`. -/
def AgreeOffActions (cs : CompiledSchema) (es es' : Entities) : Prop :=
  ∀ u, (∀ a ∈ cs.acts, a.uid ≠ u) → es.find? u = es'.find? u

/-- An entity of `insertActions cs es` that is an action of `cs` is the schema's, when
    `checkEntities` accepts it and the schema has an environment. -/
theorem insertActions_find?_action {s : Schema} {cs : CompiledSchema}
    (hcs : compileSchema s = .ok cs) {env : TypeEnv} (henv : env ∈ s.environments)
    {es : Entities} (hck : checkEntities cs (insertActions cs es) = true)
    {a : ActionEntry} (ha : cs.acts.find? (·.uid == a.uid) = some a) :
    (insertActions cs es).find? a.uid = some (actionData a) := by
  rw [insertActions_find?]
  cases hfe : es.find? a.uid with
  | none => simp [ha]
  | some d =>
    simp only [Option.some_or, Option.some.injEq]
    have hm : (a.uid, d) ∈ (insertActions cs es).toList :=
      insertActions_mem cs (Map.find?_mem_toList hfe)
    simp only [checkEntities, Bool.and_eq_true, List.all_eq_true] at hck
    have hc := hck.1 _ hm
    obtain ⟨hnone, hanc⟩ := env_action_facts hcs henv (find?_mem ha)
    simp only [checkEntity, hnone, ha, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
    obtain ⟨⟨hA, hT⟩, hD⟩ := hc
    obtain ⟨da, dn, dt⟩ := d
    obtain ⟨la⟩ := da
    obtain ⟨ln⟩ := dn
    obtain ⟨lt⟩ := dt
    simp only [Map.toList] at hA hT
    simp only [Set.toList] at hD
    subst hA hT hD
    have h2 : Set.make a.ancestors = Set.mk a.ancestors :=
      calc Set.make a.ancestors = Set.mk (Set.make a.ancestors).toList := rfl
        _ = Set.mk a.ancestors := by rw [hanc]
    simp only [actionData, Map.empty, h2]

/-- **Store insensitivity.** Two well-formed stores that agree on every UID that is not an
    action of the schema, with `checkEntities` accepting both after `insertActions`, give the
    same entities after `insertActions`. -/
theorem insertActions_insensitive {s : Schema} {cs : CompiledSchema}
    (hcs : compileSchema s = .ok cs) {env : TypeEnv} (henv : env ∈ s.environments)
    {es₁ es₂ : Entities} (hwf₁ : Map.WellFormed es₁) (hwf₂ : Map.WellFormed es₂)
    (hag : AgreeOffActions cs es₁ es₂)
    (hck₁ : checkEntities cs (insertActions cs es₁) = true)
    (hck₂ : checkEntities cs (insertActions cs es₂) = true) :
    insertActions cs es₁ = insertActions cs es₂ := by
  apply Map.find?_ext (insertActions_wf cs hwf₁) (insertActions_wf cs hwf₂)
  intro u
  cases hfa : cs.acts.find? (·.uid == u) with
  | some a =>
    have hua : a.uid = u := by simpa using List.find?_some hfa
    subst hua
    rw [insertActions_find?_action hcs henv hck₁ hfa, insertActions_find?_action hcs henv hck₂ hfa]
  | none =>
    have hno : ∀ a ∈ cs.acts, a.uid ≠ u := by
      intro a ha heq
      have := List.find?_eq_none.mp hfa a ha
      simp [heq] at this
    rw [insertActions_find?, insertActions_find?, hfa, hag u hno]

/-- **The Cedar response is store insensitive.** Under the hypotheses of
    `insertActions_insensitive`, Cedar answers every request the same on both stores with the
    schema's actions inserted. -/
theorem checked_response_insensitive {s : Schema} {cs : CompiledSchema}
    (hcs : compileSchema s = .ok cs) {env : TypeEnv} (henv : env ∈ s.environments)
    {es₁ es₂ : Entities} (hwf₁ : Map.WellFormed es₁) (hwf₂ : Map.WellFormed es₂)
    (hag : AgreeOffActions cs es₁ es₂)
    (hck₁ : checkEntities cs (insertActions cs es₁) = true)
    (hck₂ : checkEntities cs (insertActions cs es₂) = true) (req : Request) (ps : Policies) :
    isAuthorized req (insertActions cs es₁) ps = isAuthorized req (insertActions cs es₂) ps := by
  rw [insertActions_insensitive hcs henv hwf₁ hwf₂ hag hck₁ hck₂]

/-- `closeActions` keeps the entity of a UID that is not an action. -/
theorem closeActions_find?_off {cs : CompiledSchema} {es : Entities} {u : EntityUID}
    (hu : ∀ a ∈ cs.acts, a.uid ≠ u) : (closeActions cs es).find? u = es.find? u := by
  have hany : cs.acts.any (·.uid == u) = false := by
    rw [List.any_eq_false]
    intro a ha heq
    exact hu a ha (by simpa using heq)
  unfold closeActions Map.find?
  simp only [Map.toList_mk_id, List.find?_map, Function.comp_def]
  cases hf : List.find? (fun x => x.fst == u) es.toList with
  | none => rfl
  | some x =>
    have hx : x.1 = u := by simpa using List.find?_some hf
    subst hx
    simp only [Option.map_some, hany, Bool.false_eq_true, ↓reduceIte]

/-- `closeActions` keeps a map well formed. -/
theorem closeActions_wf (cs : CompiledSchema) {es : Entities} (h : Map.WellFormed es) :
    Map.WellFormed (closeActions cs es) := by
  unfold closeActions
  rw [Map.wf_iff_sorted, Map.toList_mk_id]
  exact (List.map_eq_implies_sortedBy (by simp [List.map_map])).mp (Map.wf_iff_sorted.mp h)

/-- `addActions` of two well-formed stores that agree off the actions, both accepted by
    `checkStore`, are equal when the schema has an environment. -/
theorem addActions_insensitive {s : Schema} {cs : CompiledSchema}
    (hcs : compileSchema s = .ok cs) {env : TypeEnv} (henv : env ∈ s.environments)
    {es₁ es₂ : Entities} (hwf₁ : Map.WellFormed es₁) (hwf₂ : Map.WellFormed es₂)
    (hag : AgreeOffActions cs es₁ es₂)
    (hck₁ : checkEntities cs (addActions cs es₁) = true)
    (hck₂ : checkEntities cs (addActions cs es₂) = true) :
    addActions cs es₁ = addActions cs es₂ :=
  insertActions_insensitive hcs henv (closeActions_wf cs hwf₁) (closeActions_wf cs hwf₂)
    (fun u hu => by rw [closeActions_find?_off hu, closeActions_find?_off hu]; exact hag u hu)
    hck₁ hck₂

/-- **The checked entry point is store insensitive.** On two well-formed stores that agree on
    every UID that is not an action of the schema, both accepted by `checkStore`, a request
    that `isAuthorizedChecked` answers on both gets the same response. -/
theorem checked_store_insensitive {ps : Policies} {schema : Schema} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} {cs : CompiledSchema} {req : Request} {es₁ es₂ : Entities}
    {store₁ store₂ : Cedarx.Packed.Store} {r₁ r₂ : Response}
    (hcps : compilePolicySet ps schema .full mode = .ok cps) (hcs : compileSchema schema = .ok cs)
    (hwf₁ : Map.WellFormed es₁) (hwf₂ : Map.WellFormed es₂) (hag : AgreeOffActions cs es₁ es₂)
    (hst₁ : checkStore cs es₁ = .ok store₁) (hst₂ : checkStore cs es₂ = .ok store₂)
    (hin : Cedarc.Compiler.InputsCanonical req (addActions cs es₁))
    (h₁ : isAuthorizedChecked cps cs req store₁ = .ok r₁)
    (h₂ : isAuthorizedChecked cps cs req store₂ = .ok r₂) : r₁ = r₂ := by
  have hreq : checkRequest cs req = true := by
    unfold isAuthorizedChecked at h₁
    cases hr : checkRequest cs req
    · rw [hr] at h₁; cases h₁
    · rfl
  have hck₁ := (Thm.checkStore_ok hst₁).1
  have hck₂ := (Thm.checkStore_ok hst₂).1
  obtain ⟨env, henv, -⟩ := checked_instance hcs hreq hck₁ hin
  have heq := addActions_insensitive hcs henv hwf₁ hwf₂ hag hck₁ hck₂
  have hin₂ : Cedarc.Compiler.InputsCanonical req (addActions cs es₂) := heq ▸ hin
  have e₁ : r₁ = isAuthorized req (addActions cs es₁) ps := by
    rcases Thm.checked_store_authorization_correct hcps hcs hst₁ hin with h | h | ⟨h, _⟩ <;>
      rw [h₁] at h <;> cases h
    rfl
  have e₂ : r₂ = isAuthorized req (addActions cs es₂) ps := by
    rcases Thm.checked_store_authorization_correct hcps hcs hst₂ hin₂ with h | h | ⟨h, _⟩ <;>
      rw [h₂] at h <;> cases h
    rfl
  rw [e₁, e₂, heq]

/-- `checked_store_insensitive` for `decideChecked`. -/
theorem checked_store_decision_insensitive {ps : Policies} {schema : Schema}
    {mode : FullPath.Mode} {cps : PCompiledPolicySet} {cs : CompiledSchema} {req : Request}
    {es₁ es₂ : Entities} {store₁ store₂ : Cedarx.Packed.Store} {d₁ d₂ : Decision}
    (hcps : compilePolicySet ps schema .decision mode = .ok cps)
    (hcs : compileSchema schema = .ok cs)
    (hwf₁ : Map.WellFormed es₁) (hwf₂ : Map.WellFormed es₂) (hag : AgreeOffActions cs es₁ es₂)
    (hst₁ : checkStore cs es₁ = .ok store₁) (hst₂ : checkStore cs es₂ = .ok store₂)
    (hin : Cedarc.Compiler.InputsCanonical req (addActions cs es₁))
    (h₁ : decideChecked cps cs req store₁ = .ok d₁)
    (h₂ : decideChecked cps cs req store₂ = .ok d₂) : d₁ = d₂ := by
  have hreq : checkRequest cs req = true := by
    unfold decideChecked at h₁
    cases hr : checkRequest cs req
    · rw [hr] at h₁; cases h₁
    · rfl
  have hck₁ := (Thm.checkStore_ok hst₁).1
  have hck₂ := (Thm.checkStore_ok hst₂).1
  obtain ⟨env, henv, -⟩ := checked_instance hcs hreq hck₁ hin
  have heq := addActions_insensitive hcs henv hwf₁ hwf₂ hag hck₁ hck₂
  have hin₂ : Cedarc.Compiler.InputsCanonical req (addActions cs es₂) := heq ▸ hin
  have e₁ : d₁ = (isAuthorized req (addActions cs es₁) ps).decision := by
    rcases Thm.checked_store_decision_correct hcps hcs hst₁ hin with h | h | ⟨h, _⟩ <;>
      rw [h₁] at h <;> cases h
    rfl
  have e₂ : d₂ = (isAuthorized req (addActions cs es₂) ps).decision := by
    rcases Thm.checked_store_decision_correct hcps hcs hst₂ hin₂ with h | h | ⟨h, _⟩ <;>
      rw [h₂] at h <;> cases h
    rfl
  rw [e₁, e₂, heq]

end Cedarc.Schema.Thm
