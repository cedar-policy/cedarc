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
  The schema's action entities that `insertActions` adds to a store
  (`Exec/SchemaCheck.lean`).

  * `insertActions_wf`: a well-formed map stays well formed.
  * `insertActions_find?`: a UID of `es` keeps its entity; otherwise an action of the schema
    gets the action entity of its first entry (`actionData`); any other UID has none.
  * `insertActions_of_contains`: a store with every action of the schema is returned as it is.
  * `insertActions_eq_cedar`: the inserted entity is cedar-spec's
    `actionSchemaEntryToEntityData` of the schema's entry for the action.
  * `insertActions_esCanonical`: the attribute and tag records stay canonical.
  * `checkEntities_insertActions`, `checkEntity_of_insertActions`: `checkEntities` accepts
    `insertActions cs es` if and only if it accepts every entity of `es`, when the schema has
    an environment (in which `validateWellFormed` gives that no action type is an entity
    type).
-/
import CedarcSpec.Exec.SchemaCheck
import CedarcSpec.Thm.SchemaCheck
import Cedar.Thm.Data.Map
import Cedar.Thm.Data.Set
import Cedar.Thm.Data.List
import Cedar.Thm.Validation.EnvironmentValidation

namespace Cedarc.Schema.Thm
open Cedar.Spec Cedar.Validation Cedar.Data Cedarc.Schema

/-- One step of `insertActions`. -/
def insStep (es : Entities) (a : ActionEntry) : Entities :=
  if es.contains a.uid then es
  else Map.mk (es.toList.insertCanonical Prod.fst (a.uid, actionData a))

theorem insertActions_eq (cs : CompiledSchema) (es : Entities) :
    insertActions cs es = cs.acts.foldl insStep es := rfl

theorem insStep_wf {es : Entities} (a : ActionEntry) (h : Map.WellFormed es) :
    Map.WellFormed (insStep es a) := by
  unfold insStep
  split
  · exact h
  · apply Map.wf_iff_sorted.mpr
    exact List.insertCanonical_sortedBy _ (Map.wf_iff_sorted.mp h)

theorem insStep_find? (es : Entities) (a : ActionEntry) (u : EntityUID) :
    (insStep es a).find? u =
      (es.find? u).or (if a.uid = u then some (actionData a) else none) := by
  unfold insStep
  split
  · rename_i hc
    by_cases hu : a.uid = u
    · subst hu
      obtain ⟨d, hd⟩ := Map.contains_iff_some_find?.mp hc
      simp [hd]
    · simp [hu]
  · rename_i hc
    rw [Map.find?_eq_toList_find?, Map.find?_eq_toList_find?]
    by_cases hu : a.uid = u
    · subst hu
      have hn : es.find? a.uid = none := by
        cases h : es.find? a.uid with
        | none => rfl
        | some d => exact absurd (Map.contains_iff_some_find?.mpr ⟨d, h⟩) hc
      rw [Map.find?_eq_toList_find?] at hn
      have hi := List.insertCanonical_find? (f := Prod.fst) (xs := es.toList) (a.uid, actionData a)
      simp only [Map.toList_mk_id] at *
      rw [hi, hn]
      simp
    · have hne : ((a.uid, actionData a).fst == u) = false := by simpa using hu
      have hi := List.insertCanonical_preserves_find_other_element u (a.uid, actionData a)
        es.toList hne
      simp only [Map.toList_mk_id]
      rw [hi]
      simp [hu]

theorem foldl_insStep_wf (l : List ActionEntry) :
    ∀ {es : Entities}, Map.WellFormed es → Map.WellFormed (l.foldl insStep es) := by
  induction l with
  | nil => intro es h; exact h
  | cons a l ih => intro es h; exact ih (insStep_wf a h)

theorem foldl_insStep_find? (l : List ActionEntry) (u : EntityUID) :
    ∀ (es : Entities), (l.foldl insStep es).find? u =
      (es.find? u).or ((l.find? (·.uid == u)).map actionData) := by
  induction l with
  | nil => intro es; simp
  | cons a l ih =>
    intro es
    simp only [List.foldl_cons, ih, insStep_find?, List.find?_cons]
    by_cases hu : a.uid = u
    · cases es.find? u <;> simp [hu]
    · have hb : (a.uid == u) = false := by simpa using hu
      cases es.find? u <;> simp [hu, hb]

/-- **`insertActions` keeps a map well formed.** -/
theorem insertActions_wf (cs : CompiledSchema) {es : Entities} (h : Map.WellFormed es) :
    Map.WellFormed (insertActions cs es) :=
  foldl_insStep_wf cs.acts h

/-- **The entities of `insertActions cs es`.** The entity of `u` in `es` if there is one,
    else the action entity of the first action of `cs` whose UID is `u`, else none. -/
theorem insertActions_find? (cs : CompiledSchema) (es : Entities) (u : EntityUID) :
    (insertActions cs es).find? u =
      (es.find? u).or ((cs.acts.find? (·.uid == u)).map actionData) :=
  foldl_insStep_find? cs.acts u es

/-- **A store with every action is unchanged.** -/
theorem insertActions_of_contains {cs : CompiledSchema} {es : Entities}
    (h : ∀ a ∈ cs.acts, es.contains a.uid = true) : insertActions cs es = es := by
  rw [insertActions_eq]
  generalize cs.acts = l at h
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    have h1 : insStep es a = es := by
      unfold insStep; rw [ite_eq_left (h a List.mem_cons_self)]
    rw [h1]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem forall₂_find?_actionData {s : Schema} {ns : Array Node} :
    ∀ {xs : List ActionEntry} {ps : List (EntityUID × ActionSchemaEntry)},
      List.Forall₂ (ActRel s ns) xs ps → ∀ (u : EntityUID),
      (xs.find? (·.uid == u)).map actionData =
        (ps.find? (·.fst == u)).map (fun p => actionSchemaEntryToEntityData p.2)
  | _, _, .nil, _ => rfl
  | x :: _, p :: _, .cons hr hs, u => by
    obtain ⟨hu, ha, -, -, -, hwf⟩ := hr
    have hd : actionData x = actionSchemaEntryToEntityData p.2 := by
      simp only [actionData, actionSchemaEntryToEntityData, ha]
      rw [← hwf]
    simp only [List.find?_cons, hu]
    split
    · simp [hd]
    · exact forall₂_find?_actionData hs u

/-- **The inserted action entity is Cedar's.** For a compiled schema, the action entity
    `insertActions` inserts for `u` is cedar-spec's `actionSchemaEntryToEntityData` of the
    schema's entry for `u` (`Cedar/Validation/RequestEntityValidator.lean`). -/
theorem insertActions_eq_cedar {s : Schema} {cs : CompiledSchema} (hcs : compileSchema s = .ok cs)
    (u : EntityUID) :
    (cs.acts.find? (·.uid == u)).map actionData =
      (s.acts.find? u).map actionSchemaEntryToEntityData := by
  obtain ⟨-, -, hA⟩ := compileSchema_ok hcs
  rw [forall₂_find?_actionData hA u, Map.find?_eq_toList_find?, Option.map_map]
  rfl

theorem forall₂_mem {α β} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {x}, x ∈ xs → ∃ y ∈ ys, R x y
  | _, _, .nil, _, hx => absurd hx List.not_mem_nil
  | _, y :: _, .cons hr hs, _, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨y, List.mem_cons_self, hr⟩
    · obtain ⟨y', hy', hr'⟩ := forall₂_mem hs hx
      exact ⟨y', List.mem_cons_of_mem _ hy', hr'⟩

/-- In an environment of `s`, no action type of `cs` is an entity type of `cs`, and each
    action's ancestors are a well-formed set. -/
theorem env_action_facts {s : Schema} {cs : CompiledSchema} (hcs : compileSchema s = .ok cs)
    {env : TypeEnv} (henv : env ∈ s.environments) {a : ActionEntry} (ha : a ∈ cs.acts) :
    cs.ets.find? (·.ety == a.uid.ty) = none ∧ (Set.make a.ancestors).toList = a.ancestors := by
  obtain ⟨hwfS, hE, hA⟩ := compileSchema_ok hcs
  unfold Schema.validateWellFormed at hwfS
  have hok := (forM_ok_iff _ _).mp hwfS env henv
  have hwfE := Cedar.Thm.env_validate_well_formed_is_sound hok
  obtain ⟨hets, hacts, -⟩ := Cedar.Thm.mem_environments henv
  obtain ⟨p, hmem, hu, hanc, -, -, -, hwfa⟩ := forall₂_mem hA ha
  refine ⟨?_, ?_⟩
  · have hcont : env.acts.contains a.uid = true := by
      rw [hacts, hu]
      exact Map.contains_iff_some_find?.mpr
        ⟨_, (Map.in_list_iff_find?_some (hacts ▸ hwfE.2.1.1)).mp hmem⟩
    have hnot := hwfE.2.1.2.2.1 _ hcont
    rw [hets] at hnot
    rw [List.find?_eq_none]
    intro e he heq
    apply hnot
    have hety : e.ety = a.uid.ty := by simpa using heq
    obtain ⟨q, hmemE, hrE⟩ := forall₂_mem hE he
    rw [← hety, hrE.1]
    exact Map.contains_iff_some_find?.mpr
      ⟨_, (Map.in_list_iff_find?_some (hets ▸ hwfE.1.1)).mp hmemE⟩
  · rw [hanc, ← hwfa]

theorem find?_mem {α} {p : α → Bool} {l : List α} {a : α} (h : l.find? p = some a) : a ∈ l :=
  List.mem_of_find?_eq_some h

/-- **`checkEntities` on `insertActions`, from the entities of the store.** When the schema
    has an environment, `checkEntities` accepts `insertActions cs es` if it accepts each
    entity of the well-formed `es`. -/
theorem checkEntities_insertActions {s : Schema} {cs : CompiledSchema}
    (hcs : compileSchema s = .ok cs) {env : TypeEnv} (henv : env ∈ s.environments)
    {es : Entities} (hwf : Map.WellFormed es)
    (h : ∀ x ∈ es.toList, checkEntity cs x.1 x.2 = true) :
    checkEntities cs (insertActions cs es) = true := by
  have hwf' := insertActions_wf cs hwf
  simp only [checkEntities, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨u, d⟩ hm
    have hf := (Map.in_list_iff_find?_some hwf').mp hm
    rw [insertActions_find?] at hf
    cases hfe : es.find? u with
    | some d' =>
      rw [hfe] at hf
      simp only [Option.some_or, Option.some.injEq] at hf
      subst hf
      exact h (u, d') (Map.find?_mem_toList hfe)
    | none =>
      rw [hfe] at hf
      simp only [Option.none_or, Option.map_eq_some_iff] at hf
      obtain ⟨a, ha, rfl⟩ := hf
      have hua : a.uid = u := by simpa using List.find?_some ha
      subst hua
      obtain ⟨hnone, hanc⟩ := env_action_facts hcs henv (find?_mem ha)
      simp only [checkEntity, hnone, actionData, ha, hanc]
      simp [Map.empty, Map.toList]
  · intro a ha
    rw [Map.contains_eq_isSome_find?, insertActions_find?]
    cases es.find? a.uid with
    | some _ => rfl
    | none =>
      simp only [Option.none_or, Option.isSome_map]
      rw [List.find?_isSome]
      exact ⟨a, ha, by simp⟩

/-- **The entities of the store, from `checkEntities` on `insertActions`.** -/
theorem checkEntity_of_insertActions {cs : CompiledSchema} {es : Entities}
    (hwf : Map.WellFormed es) (h : checkEntities cs (insertActions cs es) = true) :
    ∀ x ∈ es.toList, checkEntity cs x.1 x.2 = true := by
  have hwf' := insertActions_wf cs hwf
  simp only [checkEntities, Bool.and_eq_true, List.all_eq_true] at h
  rintro ⟨u, d⟩ hm
  have hf := (Map.in_list_iff_find?_some hwf).mp hm
  have hf' : (insertActions cs es).find? u = some d := by
    rw [insertActions_find?, hf]; rfl
  exact h.1 (u, d) ((Map.in_list_iff_find?_some hwf').mpr hf')

theorem canonical_empty_record : Cedarx.Packed.Canonical (.record (Map.empty : Map Attr Value)) := by
  refine ⟨?_, trivial⟩
  rfl

/-- **`insertActions` keeps the attribute and tag records canonical.** The inserted action
    entities have empty ones. -/
theorem insertActions_esCanonical (cs : CompiledSchema) {es : Entities}
    (h : Cedarc.Compiler.EsCanonical es) : Cedarc.Compiler.EsCanonical (insertActions cs es) := by
  intro u d hf
  rw [insertActions_find?] at hf
  cases hfe : es.find? u with
  | some d' =>
    rw [hfe] at hf
    simp only [Option.some_or, Option.some.injEq] at hf
    subst hf
    exact h u d' hfe
  | none =>
    rw [hfe] at hf
    simp only [Option.none_or, Option.map_eq_some_iff] at hf
    obtain ⟨a, -, rfl⟩ := hf
    exact ⟨canonical_empty_record, canonical_empty_record⟩

theorem insertCanonical_superset {l : List (EntityUID × EntityData)} (x : EntityUID × EntityData)
    (h : ∀ y ∈ l, y.1 ≠ x.1) : l ⊆ l.insertCanonical Prod.fst x := by
  induction l with
  | nil => intro y hy; cases hy
  | cons y ys ih =>
    have hy : y.1 ≠ x.1 := h y List.mem_cons_self
    have ih := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.insertCanonical]
    split
    · exact List.subset_cons_self _ _
    · rename_i h1
      split
      · exact List.cons_subset_cons _ ih
      · rename_i h2
        exact absurd (Cedar.Data.StrictLT.if_not_lt_gt_then_eq x.1 y.1 h1 h2).symm hy

theorem insStep_mem {es : Entities} (a : ActionEntry) {ud : EntityUID × EntityData}
    (h : ud ∈ es.toList) : ud ∈ (insStep es a).toList := by
  unfold insStep
  split
  · exact h
  · rename_i hc
    simp only [Map.toList_mk_id]
    refine insertCanonical_superset _ (fun y hy heq => hc ?_) h
    have : es.toList.find? (fun ⟨k', _⟩ => k' == a.uid) ≠ none := by
      rw [ne_eq, List.find?_eq_none]
      intro hn
      exact hn y hy (by simp [heq])
    obtain ⟨⟨k, v⟩, hz⟩ := Option.ne_none_iff_exists'.mp this
    unfold Map.contains Map.find?
    rw [hz]
    rfl

/-- **`insertActions` keeps every entity of `es`.** -/
theorem insertActions_mem (cs : CompiledSchema) {es : Entities} {ud : EntityUID × EntityData}
    (h : ud ∈ es.toList) : ud ∈ (insertActions cs es).toList := by
  rw [insertActions_eq]
  generalize cs.acts = l
  induction l generalizing es with
  | nil => exact h
  | cons a l ih => exact ih (insStep_mem a h)

end Cedarc.Schema.Thm
