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
  CedarcSpec.Thm.Template.HasValidLink — `hasValidLink t schema` decides whether
  some slot environment passes `linkValid` (`hasValidLink_ok_iff`).

  `linkValid` reads a slot uid in two places: `slotsValid` (the uid passes
  `slotUIDValid`) and `slotFF` (the type of the slot test `v == u` or `v in u`,
  which depends on the entity type of `u` once `u` is valid: `typeOf_eqUID`,
  `typeOf_inUID`). So replacing each slot uid by a valid uid of the same type
  keeps `linkValid` (`linkValidWith_congr`), and `slotCandidates` holds a valid
  uid of the type of every valid uid (`candidate_of_valid`).

  Not a `module`: it uses the lemmas of `Thm/Template/Link.lean`.
-/
import CedarcSpec.Thm.Template.Link

open Cedarx

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation Cedar.Data

/-- Every valid slot uid has a candidate of the same entity type that is valid. -/
theorem candidate_of_valid {u : EntityUID} {schema : Schema} (h : slotUIDValid u schema = true) :
    ∃ c ∈ slotCandidates schema, c.ty = u.ty ∧ slotUIDValid c schema = true := by
  have hact : schema.acts.contains u = true →
      ∃ c ∈ slotCandidates schema, c.ty = u.ty ∧ slotUIDValid c schema = true := by
    intro ha
    obtain ⟨e, he⟩ := Map.contains_iff_some_find?.1 ha
    refine ⟨u, ?_, rfl, h⟩
    unfold slotCandidates
    exact List.mem_append.2 (.inr (List.mem_map.2 ⟨(u, e), Map.find?_mem_toList he, rfl⟩))
  rw [slotUIDValid_iff, Bool.or_eq_true] at h
  rcases h with h | h
  · unfold EntitySchema.isValidEntityUID at h
    cases hf : schema.ets.find? u.ty with
    | none => rw [hf] at h; cases h
    | some entry =>
      rw [hf] at h
      have hmem := Map.find?_mem_toList hf
      cases entry with
      | standard st =>
        refine ⟨{ ty := u.ty, eid := freshEid schema }, ?_, rfl, ?_⟩
        · unfold slotCandidates
          exact List.mem_append.2 (.inl (List.mem_flatMap.2 ⟨(u.ty, .standard st), hmem, by simp⟩))
        · rw [slotUIDValid_iff]
          simp [EntitySchema.isValidEntityUID, hf, EntitySchemaEntry.isValidEntityEID]
      | enum eids =>
        refine ⟨u, ?_, rfl, ?_⟩
        · unfold slotCandidates
          refine List.mem_append.2 (.inl (List.mem_flatMap.2 ⟨(u.ty, .enum eids), hmem, ?_⟩))
          simp only [EntitySchemaEntry.isValidEntityEID, Set.contains_prop_bool_equiv] at h
          simp only [List.mem_map]
          exact ⟨u.eid, h, rfl⟩
        · rw [slotUIDValid_iff]
          simp [EntitySchema.isValidEntityUID, hf, h]
  · exact hact h

/-- A scope template has no slot, a `==` slot or an `in` slot. -/
theorem scope_cases_slot (st : ScopeTemplate) :
    (scopeSlot st = none ∧ ∀ (σ : SlotEnv) v, slotTest v σ st = none) ∨
    ∃ s, scopeSlot st = some s ∧
      ((∀ (σ : SlotEnv) v, slotTest v σ st = (σ.find? s).map v.eqEntityUID) ∨
       (∀ (σ : SlotEnv) v, slotTest v σ st = (σ.find? s).map v.inEntityUID)) := by
  cases st with
  | any => simp [scopeSlot, slotTest]
  | is => simp [scopeSlot, slotTest]
  | eq e => cases e <;> simp [scopeSlot, slotTest]
  | mem e => cases e <;> simp [scopeSlot, slotTest]
  | isMem ety e => cases e <;> simp [scopeSlot, slotTest]

theorem typeOfVar_entity (v : Var) (hv : v = .principal ∨ v = .resource) (env : TypeEnv) :
    ∃ ety, typeOfVar v env = .ok (.var v (.entity ety), ∅) := by
  rcases hv with rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The slot test typed `false` depends on the slot uid through its entity type,
    for valid uids. -/
theorem testFF_congr {env : TypeEnv} {schema : Schema} (hets : env.ets = schema.ets)
    (hacts : env.acts = schema.acts) {v : Var} (hv : v = .principal ∨ v = .resource)
    {σ σ' : SlotEnv} {st : ScopeTemplate}
    (h : ∀ s, scopeSlot st = some s → ∃ u u', σ.find? s = some u ∧ σ'.find? s = some u' ∧
      u.ty = u'.ty ∧ slotUIDValid u schema = true ∧ slotUIDValid u' schema = true) :
    testFF env (slotTest v σ st) = testFF env (slotTest v σ' st) := by
  obtain ⟨ety, hvt⟩ := typeOfVar_entity v hv env
  have hva : v ≠ .action := by rcases hv with rfl | rfl <;> simp
  have hval : ∀ u, slotUIDValid u schema = true →
      (env.ets.isValidEntityUID u || env.acts.contains u) = true := fun u hu => by
    rw [hets, hacts]; exact (slotUIDValid_iff u schema).1 hu
  rcases scope_cases_slot st with ⟨-, hn⟩ | ⟨s, hs, hk⟩
  · rw [hn σ v, hn σ' v]
  · obtain ⟨u, u', hu, hu', hty, hvu, hvu'⟩ := h s hs
    rcases hk with hk | hk
    · rw [hk σ v, hk σ' v, hu, hu']
      simp only [Option.map_some, testFF, Proof.Merged.typeIn_eq]
      rw [Var.eqEntityUID, subst_varUID hva, ← Var.eqEntityUID, typeOf_eqUID hvt (hval u hvu),
        Var.eqEntityUID, subst_varUID hva, ← Var.eqEntityUID, typeOf_eqUID hvt (hval u' hvu'), hty]
      simp [Merged.isFF, TypedExpr.typeOf]
    · rw [hk σ v, hk σ' v, hu, hu']
      simp only [Option.map_some, testFF, Proof.Merged.typeIn_eq]
      rw [Var.inEntityUID, subst_varUID hva, ← Var.inEntityUID, typeOf_inUID hvt (hval u hvu),
        Var.inEntityUID, subst_varUID hva, ← Var.inEntityUID, typeOf_inUID hvt (hval u' hvu'), hty]
      simp [Merged.isFF, TypedExpr.typeOf]

/-- Replacing the slot uids by valid uids of the same types keeps `linkValidWith`,
    for template data whose `failEnvs` are environments of the schema. -/
theorem linkValidWith_congr {info : TemplateInfo} {t : Template} {σ σ' : SlotEnv}
    {schema : Schema} {ps rs : ScopeTemplate}
    (hfail : ∀ env ∈ info.failEnvs, env ∈ schema.environments)
    (htp : t.principalScope = .principalScope ps) (htr : t.resourceScope = .resourceScope rs)
    (hp : ∀ s, scopeSlot ps = some s → ∃ u u', σ.find? s = some u ∧ σ'.find? s = some u' ∧
      u.ty = u'.ty ∧ slotUIDValid u schema = true ∧ slotUIDValid u' schema = true)
    (hr : ∀ s, scopeSlot rs = some s → ∃ u u', σ.find? s = some u ∧ σ'.find? s = some u' ∧
      u.ty = u'.ty ∧ slotUIDValid u schema = true ∧ slotUIDValid u' schema = true)
    (hv : linkValidWith info t σ schema = true) : linkValidWith info t σ' schema = true := by
  have hsv : ∀ st, (∀ s, scopeSlot st = some s → ∃ u u', σ.find? s = some u ∧
      σ'.find? s = some u' ∧ u.ty = u'.ty ∧ slotUIDValid u schema = true ∧
      slotUIDValid u' schema = true) → scopeSlotValid σ' schema st = true := by
    intro st h
    unfold scopeSlotValid
    cases hs : scopeSlot st with
    | none => rfl
    | some s =>
      obtain ⟨_, u', -, hu', -, -, hv'⟩ := h s hs
      simp [hu', hv']
  unfold linkValidWith at hv ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hv ⊢
  refine ⟨⟨hv.1.1, ?_⟩, fun env he => ?_⟩
  · unfold slotsValid
    rw [htp, htr]
    simp only [Bool.and_eq_true]
    exact ⟨hsv ps hp, hsv rs hr⟩
  · have hff := hv.2 env he
    obtain ⟨hets, hacts, -⟩ := Cedar.Thm.mem_environments (hfail env he)
    unfold slotFF at hff ⊢
    rw [htp, htr] at hff ⊢
    simp only at hff ⊢
    rw [← testFF_congr hets hacts (.inl rfl) hp, ← testFF_congr hets hacts (.inr rfl) hr]
    exact hff

/-- A valid slot environment binds each slot to a valid uid. -/
theorem slot_of_valid {σ : SlotEnv} {schema : Schema} {st : ScopeTemplate}
    (h : scopeSlotValid σ schema st = true) :
    ∀ s, scopeSlot st = some s → ∃ u, σ.find? s = some u ∧ slotUIDValid u schema = true := by
  intro s hs
  unfold scopeSlotValid at h
  rw [hs] at h
  simp only at h
  cases hf : σ.find? s with
  | none => rw [hf] at h; cases h
  | some u => rw [hf] at h; exact ⟨u, rfl, h⟩

theorem find?_make_one (s : SlotID) (u : EntityUID) :
    (Map.make [(s, u)] : SlotEnv).find? s = some u := by
  simp [Map.make_find?_eq_list_find?]

theorem find?_make_two (s s' : SlotID) (u u' : EntityUID) :
    (Map.make [(s, u), (s', u')] : SlotEnv).find? s = some u ∧
    (Map.make [(s, u), (s', u')] : SlotEnv).find? s' = some (if s = s' then u else u') := by
  constructor
  · simp [Map.make_find?_eq_list_find?]
  · by_cases h : s = s'
    · subst h; simp [Map.make_find?_eq_list_find?]
    · simp [Map.make_find?_eq_list_find?, h]

/-- `failEnvs` holds environments of the schema. -/
theorem failEnvs_sub (t : Template) (schema : Schema) :
    ∀ env ∈ (templateInfo t schema).failEnvs, env ∈ schema.environments := fun env h =>
  ((failEnvs_mem_iff t schema env).1 h).1

/-- `hasValidLink` decides whether some slot environment passes `linkValid`. -/
theorem hasValidLink_ok_iff (t : Template) (schema : Schema) :
    hasValidLink t schema = true ↔ ∃ σ, linkValid t σ schema = true := by
  constructor
  · intro h
    unfold hasValidLink hasValidLinkWith at h
    simp only [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨-, σ, -, hσ⟩ := h
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, hσ⟩
    have hσ' := hσ
    unfold linkValid at hσ
    unfold linkValid linkValidWith at hσ'
    simp only [Bool.and_eq_true] at hσ'
    obtain ⟨⟨hent, hsv⟩, -⟩ := hσ'
    unfold hasValidLink hasValidLinkWith
    simp only [Bool.and_eq_true, List.any_eq_true]
    refine ⟨hent, ?_⟩
    obtain ⟨e, ⟨ps⟩, a, ⟨rs⟩, c⟩ := t
    simp only [slotsValid, Bool.and_eq_true] at hsv
    have hgp := slot_of_valid hsv.1
    have hgr := slot_of_valid hsv.2
    have hcong := fun (σ' : SlotEnv) hp hr =>
      linkValidWith_congr (σ' := σ') (failEnvs_sub _ schema) rfl rfl hp hr hσ
    unfold candidateEnvs
    simp only
    cases hps : scopeSlot ps with
    | none =>
      cases hrs : scopeSlot rs with
      | none =>
        refine ⟨Map.empty, by simp, hcong _ (fun s hs => by simp [hps] at hs)
          (fun s hs => by simp [hrs] at hs)⟩
      | some s =>
        obtain ⟨u, hu, hv⟩ := hgr s hrs
        obtain ⟨c, hc, hty, hcv⟩ := candidate_of_valid hv
        refine ⟨Map.make [(s, c)], List.mem_map.2 ⟨c, hc, rfl⟩, hcong _
          (fun s' hs' => by simp [hps] at hs') (fun s' hs' => ?_)⟩
        rw [hrs] at hs'; cases hs'
        exact ⟨u, c, hu, find?_make_one s c, hty.symm, hv, hcv⟩
    | some s =>
      obtain ⟨u, hu, hv⟩ := hgp s hps
      obtain ⟨c, hc, hty, hcv⟩ := candidate_of_valid hv
      cases hrs : scopeSlot rs with
      | none =>
        refine ⟨Map.make [(s, c)], List.mem_map.2 ⟨c, hc, rfl⟩, hcong _ (fun s' hs' => ?_)
          (fun s' hs' => by simp [hrs] at hs')⟩
        rw [hps] at hs'; cases hs'
        exact ⟨u, c, hu, find?_make_one s c, hty.symm, hv, hcv⟩
      | some s' =>
        obtain ⟨u', hu', hv'⟩ := hgr s' hrs
        obtain ⟨c', hc', hty', hcv'⟩ := candidate_of_valid hv'
        obtain ⟨h₁, h₂⟩ := find?_make_two s s' c c'
        refine ⟨Map.make [(s, c), (s', c')],
          List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨c', hc', rfl⟩⟩, hcong _ (fun x hx => ?_)
          (fun x hx => ?_)⟩
        · rw [hps] at hx; cases hx
          exact ⟨u, c, hu, h₁, hty.symm, hv, hcv⟩
        · rw [hrs] at hx; cases hx
          by_cases hss : s = s'
          · subst hss
            rw [hu] at hu'; cases hu'
            simp only [↓reduceIte] at h₂
            exact ⟨u, c, hu, h₂, hty.symm, hv, hcv⟩
          · simp only [hss, ↓reduceIte] at h₂
            exact ⟨u', c', hu', h₂, hty'.symm, hv', hcv'⟩

/-- A valid link binds every slot of its template, so it links. -/
theorem link_ok_of_linkValid {t : Template} {σ : SlotEnv} {schema : Schema}
    (h : linkValid t σ schema = true) (id : PolicyID) : ∃ p, t.link? id σ = .ok p := by
  unfold linkValid linkValidWith at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨-, hsv⟩, -⟩ := h
  obtain ⟨e, ⟨ps⟩, a, ⟨rs⟩, c⟩ := t
  simp only [slotsValid, Bool.and_eq_true] at hsv
  have one : ∀ st, scopeSlotValid σ schema st = true →
      ∀ s, scopeSlot st = some s → (σ.find? s).isSome := fun st hst s hs => by
    obtain ⟨u, hu, -⟩ := slot_of_valid hst s hs
    simp [hu]
  exact link_ok_of_bound id rfl rfl (one ps hsv.1) (one rs hsv.2)

end Cedarc.Proof
