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

import CedarxProofs.WithActions
import CedarxProofs.PackComplete

/-!
# The closed store check

`actions::check_store` (`kernel/src/actions.rs`) is the kernel step of `Store::check`. It packs the
record with no fields at the end of the store segment, checks the indexed store against the
compiled schema with `schema::check_entities_closed`, and then clears the data flag of every
entry whose key is an action of the schema (`actions::drop_actions`). This file proves, on the
Aeneas translation, what the three steps compute.

We write `closeFn cs u d` for the data that `closeActions cs es` gives the entity `u` with data
`d` (`closeActions_find?`): for an action `u` of `cs`, the ancestors of `d` and the schema
ancestors (`closeAnc`) of each of them; for any other `u`, `d`. We define `dropActions cs es` as
the entities of `es` whose UIDs are not actions of `cs`.

* `check_entity_closed_sound`, `check_entity_closed_complete`: `check_entity_closed` returns
  `true` on the entry of `u` if and only if `checkEntity cs u (closeFn cs u d)` holds. The
  soundness needs the well-formedness of the ancestor set of `d` only.
* `check_entities_closed_sound`, `check_entities_closed_complete`, `check_entities_closed_iff`:
  `check_entities_closed` returns `true` if and only if `checkEntities cs (addActions cs es)`
  holds. `check_entities_closed_total`: it returns on the store that `Store::new` builds.
* `drop_actions_sem`, `drop_actions_total`: `drop_actions` returns an index of
  `dropActions cs es` that differs from its argument only in the data flags.
* `insertActions_dropActions`: when `checkEntities` accepts `addActions cs es`, inserting the
  schema's actions into `dropActions cs es` gives `addActions cs es`.
* `check_store_run`, `check_store_sound`, `check_store_total`, `check_store_complete`: the run of
  `check_store`, what it establishes when it returns `Ok`, its termination without panic, and
  that it returns `Ok` (or the packing error) on every store that `checkEntities` accepts after
  `addActions`.

The termination of `check_entity` and `action_closed` on the store of `Store::new`
(`check_value_total`, `check_entity_total`, `action_closed_total`) holds for canonical values held
in the memory that the checks read; it is not stated for arbitrary bytes.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Thm
open Cedar.Data
open Cedarc.Schema

namespace CedarxProofs.StoreCheck

open CedarxProofs CedarxProofs.Index CedarxProofs.IndexBuild CedarxProofs.SchemaCheck
open CedarxProofs.SchemaComplete

/-! ### Facts of the schema -/

section Spec
open Cedarc.Schema.Thm

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {y}, y ∈ ys → ∃ x ∈ xs, R x y
  | _, _, .nil, _, hy => absurd hy List.not_mem_nil
  | x :: _, _ :: _, .cons hr hs, _, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, hr⟩
    · obtain ⟨x', hx', hr'⟩ := forall₂_mem_right hs hy
      exact ⟨x', List.mem_cons_of_mem _ hx', hr'⟩

theorem env_wf {sch : Schema} {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {env : TypeEnv} (henv : env ∈ sch.environments) :
    env.WellFormed ∧ env.ets = sch.ets ∧ env.acts = sch.acts := by
  obtain ⟨hwfS, -, -⟩ := compileSchema_ok hcs
  unfold Schema.validateWellFormed at hwfS
  have hok := (forM_ok_iff _ _).mp hwfS env henv
  obtain ⟨hets, hacts, -⟩ := Cedar.Thm.mem_environments henv
  exact ⟨Cedar.Thm.env_validate_well_formed_is_sound hok, hets, hacts⟩

/-- The ancestors of an action of the schema are actions of the schema. -/
theorem act_anc_act {sch : Schema} {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {env : TypeEnv} (henv : env ∈ sch.environments) {a : ActionEntry} (ha : a ∈ cs.acts)
    {w : EntityUID} (hw : w ∈ a.ancestors) : ∃ b ∈ cs.acts, b.uid = w := by
  obtain ⟨-, -, hA⟩ := compileSchema_ok hcs
  obtain ⟨hwfE, hets, hacts⟩ := env_wf hcs henv
  obtain ⟨p, hmem, -, hanc, -⟩ := forall₂_mem hA ha
  have hfp : env.acts.find? p.1 = some p.2 := by
    rw [hacts]; exact (Map.in_list_iff_find?_some (hacts ▸ hwfE.2.1.1)).mp hmem
  have hwfp := hwfE.2.1.2.1 p.1 p.2 hfp
  have hw' : w ∈ p.2.ancestors := by
    rw [hanc] at hw; exact (Set.mem_elts_iff_mem_set _ _).mp hw
  have hc := hwfp.2.2.2.2.2.1 w hw'
  rw [hacts] at hc
  obtain ⟨v, hv⟩ := Map.contains_iff_some_find?.mp hc
  obtain ⟨b, hb, hr⟩ := forall₂_mem_right hA (Map.find?_mem_toList hv)
  exact ⟨b, hb, hr.1⟩

/-- The ancestors of a schema action include those of each action among its ancestors (cedar-spec's
    `TransitiveActionHierarchy`). -/
theorem act_anc_trans {sch : Schema} {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {env : TypeEnv} (henv : env ∈ sch.environments) {a c : ActionEntry} (ha : a ∈ cs.acts)
    (hc : c ∈ cs.acts) (hca : c.uid ∈ a.ancestors) {w : EntityUID} (hw : w ∈ c.ancestors) :
    w ∈ a.ancestors := by
  obtain ⟨-, -, hA⟩ := Cedarc.Schema.Thm.compileSchema_ok hcs
  obtain ⟨hwfE, -, hacts⟩ := env_wf hcs henv
  obtain ⟨p, hmem, hu, hanc, -⟩ := Cedarc.Schema.Thm.forall₂_mem hA ha
  obtain ⟨q, hmemq, huq, hancq, -⟩ := Cedarc.Schema.Thm.forall₂_mem hA hc
  have hfp : env.acts.find? p.1 = some p.2 := by
    rw [hacts]; exact (Map.in_list_iff_find?_some (hacts ▸ hwfE.2.1.1)).mp hmem
  have hfq : env.acts.find? q.1 = some q.2 := by
    rw [hacts]; exact (Map.in_list_iff_find?_some (hacts ▸ hwfE.2.1.1)).mp hmemq
  have hqa : q.1 ∈ p.2.ancestors := by
    rw [← huq]; rw [hanc] at hca; exact (Set.mem_elts_iff_mem_set _ _).mp hca
  have hsub := hwfE.2.1.2.2.2.2 p.1 p.2 q.1 q.2 hfp hfq hqa
  rw [hancq] at hw
  rw [hanc]
  exact (Set.mem_elts_iff_mem_set _ _).mpr
    (Set.mem_subset_mem ((Set.mem_elts_iff_mem_set _ _).mp hw) hsub)

theorem entityData_eq {d d' : EntityData} (ha : d.attrs = d'.attrs) (hn : d.ancestors = d'.ancestors)
    (ht : d.tags = d'.tags) : d = d' := by
  cases d; cases d'; simp_all


/-- An ancestor of an entity of an entity type, which `checkEntity` accepts, has an entity type. -/
theorem ets_anc_ty {sch : Schema} {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {env : TypeEnv} (henv : env ∈ sch.environments) {x : Cedarc.Schema.EntityEntry} (hx : x ∈ cs.ets)
    {w : EntityUID} (hchk : x.ancestors.any (chk cs · (.prim (.entityUID w))) = true) :
    ∃ y ∈ cs.ets, y.ety = w.ty := by
  obtain ⟨-, hE, -⟩ := compileSchema_ok hcs
  obtain ⟨hwfE, hets, hacts⟩ := env_wf hcs henv
  obtain ⟨p, hmem, -, -, -, hanc, -⟩ := forall₂_mem hE hx
  rw [entNodes_any hanc w] at hchk
  obtain ⟨t, ht, hi⟩ := List.any_eq_true.mp hchk
  rw [instanceOfEntityType_eq] at hi
  have hwt : w.ty = t := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hi; exact hi.1
  have hfp : env.ets.find? p.1 = some p.2 := by
    rw [hets]; exact (Map.in_list_iff_find?_some (hets ▸ hwfE.1.1)).mp hmem
  have hwfp := hwfE.1.2 p.1 p.2 hfp
  have ht' : t ∈ p.2.ancestors := (Set.mem_elts_iff_mem_set _ _).mp ht
  obtain ⟨pe, p2⟩ := p
  cases p2 with
  | standard e =>
    simp only [EntitySchemaEntry.WellFormed] at hwfp
    simp only [EntitySchemaEntry.ancestors] at ht'
    obtain ⟨e', he'⟩ := hwfp.2.1 t ht'
    rw [hets] at he'
    obtain ⟨y, hy, hr⟩ := forall₂_mem_right hE (Map.find?_mem_toList he')
    exact ⟨y, hy, hr.1.trans hwt.symm⟩
  | enum es =>
    simp only [EntitySchemaEntry.ancestors] at ht'
    exact absurd ht' (by simp [Set.empty, Membership.mem, Set.elts]; exact List.not_mem_nil)

theorem act_no_ets {sch : Schema} {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {env : TypeEnv} (henv : env ∈ sch.environments) {b : ActionEntry} (hb : b ∈ cs.acts)
    {y : Cedarc.Schema.EntityEntry} (hy : y ∈ cs.ets) : y.ety ≠ b.uid.ty := by
  have h := (env_action_facts hcs henv hb).1
  rw [List.find?_eq_none] at h
  intro e; exact h y hy (by simp [e])

theorem check_ets {cs : CompiledSchema} {u : EntityUID} {d : EntityData}
    (h : checkEntity cs u d = true) {x : Cedarc.Schema.EntityEntry}
    (hx : cs.ets.find? (·.ety == u.ty) = some x) :
    ∀ w ∈ d.ancestors, x.ancestors.any (chk cs · (.prim (.entityUID w))) = true := by
  simp only [checkEntity, hx, Bool.and_eq_true, List.all_eq_true] at h
  intro w hw
  exact h.1.2 w ((Set.mem_elts_iff_mem_set _ _).mpr hw)

theorem check_act {cs : CompiledSchema} {u : EntityUID} {d : EntityData}
    (h : checkEntity cs u d = true) (hx : cs.ets.find? (·.ety == u.ty) = none) :
    d.attrs = Map.empty ∧ d.tags = Map.empty ∧
      ∃ a, cs.acts.find? (·.uid == u) = some a ∧ d.ancestors.toList = a.ancestors := by
  simp only [checkEntity, hx, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · cases hd : d.attrs with
    | mk l => rw [hd] at h1; simp only [Map.toList_mk_id, List.isEmpty_iff] at h1; subst h1; rfl
  · cases hd : d.tags with
    | mk l => rw [hd] at h2; simp only [Map.toList_mk_id, List.isEmpty_iff] at h2; subst h2; rfl
  · split at h3
    · rename_i a ha; exact ⟨a, ha, by simpa using h3⟩
    · cases h3

/-- The parents `closeActions` gives an action entity. -/
def closeAnc (cs : CompiledSchema) (u : EntityUID) : List EntityUID :=
  match cs.acts.find? (·.uid == u) with
  | some a => a.ancestors
  | none => []

/-- What `closeActions` gives the entity `d` of `u`. -/
def closeFn (cs : CompiledSchema) (u : EntityUID) (d : EntityData) : EntityData :=
  if cs.acts.any (·.uid == u) then
    { d with ancestors := Set.make (d.ancestors.toList ++ d.ancestors.toList.flatMap (closeAnc cs)) }
  else d

theorem mk_map_find? {f : EntityUID × EntityData → EntityUID × EntityData} (hf : ∀ p, (f p).1 = p.1)
    (l : List (EntityUID × EntityData)) (u : EntityUID) :
    (Map.mk (l.map f)).find? u = (l.find? (·.1 == u)).map (fun p => (f p).2) := by
  rw [Map.find?_eq_toList_find?]
  simp only [Map.toList_mk_id, List.find?_map]
  have : ((fun x : EntityUID × EntityData => x.fst == u) ∘ f) = (·.fst == u) := by
    funext p; simp [hf p]
  rw [this, Option.map_map]; rfl

theorem closeActions_find? (cs : CompiledSchema) (es : Entities) (u : EntityUID) :
    (closeActions cs es).find? u = (es.find? u).map (closeFn cs u) := by
  unfold closeActions
  rw [mk_map_find? (fun ⟨a, b⟩ => rfl), Map.find?_eq_toList_find?, Option.map_map]
  cases hf : es.toList.find? (·.fst == u) with
  | none => rfl
  | some p =>
    obtain ⟨a, b⟩ := p
    have hp : a = u := by simpa using List.find?_some hf
    subst hp
    rfl

theorem closeActions_wf (cs : CompiledSchema) {es : Entities} (hwf : Map.WellFormed es) :
    Map.WellFormed (closeActions cs es) := by
  rw [Map.wf_iff_sorted] at hwf ⊢
  simp only [closeActions, Map.toList_mk_id]
  refine (List.map_eq_implies_sortedBy ?_).mp hwf
  simp only [List.map_map]
  apply List.map_congr_left
  intro ⟨a, b⟩ _; rfl


/-! ### The ancestors `closeActions` gives an action entity -/

theorem closeFn_off {cs : CompiledSchema} {u : EntityUID} (hu : cs.acts.any (·.uid == u) = false)
    (d : EntityData) : closeFn cs u d = d := by
  simp [closeFn, hu]

theorem closeFn_attrs (cs : CompiledSchema) (u : EntityUID) (d : EntityData) :
    (closeFn cs u d).attrs = d.attrs := by
  unfold closeFn; split <;> rfl

theorem closeFn_tags (cs : CompiledSchema) (u : EntityUID) (d : EntityData) :
    (closeFn cs u d).tags = d.tags := by
  unfold closeFn; split <;> rfl

/-- The ancestors of an action entity after `closeActions`: its ancestors and the schema
    ancestors of each of them. -/
theorem closeFn_mem {cs : CompiledSchema} {u : EntityUID} (hu : cs.acts.any (·.uid == u) = true)
    (d : EntityData) (w : EntityUID) :
    w ∈ (closeFn cs u d).ancestors ↔ w ∈ d.ancestors ∨ ∃ p ∈ d.ancestors, w ∈ closeAnc cs p := by
  simp only [closeFn, hu, ↓reduceIte]
  rw [Set.mem_make, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | ⟨p, hp, hw⟩)
    · exact Or.inl ((Set.mem_elts_iff_mem_set _ _).mp h)
    · exact Or.inr ⟨p, (Set.mem_elts_iff_mem_set _ _).mp hp, hw⟩
  · rintro (h | ⟨p, hp, hw⟩)
    · exact Or.inl ((Set.mem_elts_iff_mem_set _ _).mpr h)
    · exact Or.inr ⟨p, (Set.mem_elts_iff_mem_set _ _).mpr hp, hw⟩

theorem closeAnc_of_find? {cs : CompiledSchema} {p : EntityUID} {c : ActionEntry}
    (h : cs.acts.find? (·.uid == p) = some c) : closeAnc cs p = c.ancestors := by
  simp [closeAnc, h]

/-- **The action entity that `closeActions` gives, against its action.** Let `cs` be the compiled
    schema of `sch`, with an environment `env`, and `u` an action of `cs` (`ha`) whose type is no
    entity type of `cs` (`hx`). Let `d` have no attributes and no tags. If every ancestor of `d`
    is a schema ancestor of `u` (`hin`), and every schema ancestor of `u` is an ancestor of `d` or
    a schema ancestor of one (`hcov`), then `checkEntity` accepts `u` with the data that
    `closeActions` gives `d`. -/
theorem checkEntity_closeFn_act {sch : Schema} {cs : CompiledSchema}
    (hcs : compileSchema sch = .ok cs) {env : TypeEnv} (henv : env ∈ sch.environments)
    {u : EntityUID} {d : EntityData} {a : ActionEntry}
    (hx : cs.ets.find? (·.ety == u.ty) = none) (ha : cs.acts.find? (·.uid == u) = some a)
    (hat : d.attrs.toList.isEmpty = true) (htg : d.tags.toList.isEmpty = true)
    (hin : ∀ w ∈ d.ancestors, w ∈ a.ancestors)
    (hcov : ∀ k ∈ a.ancestors, k ∈ d.ancestors ∨ ∃ p ∈ d.ancestors, k ∈ closeAnc cs p) :
    checkEntity cs u (closeFn cs u d) = true := by
  have hamem := find?_mem ha
  have hau : a.uid = u := by simpa using List.find?_some ha
  have hany : cs.acts.any (·.uid == u) = true :=
    List.any_eq_true.mpr ⟨a, hamem, by simp [hau]⟩
  have hak := (env_action_facts hcs henv hamem).2
  have heq : (closeFn cs u d).ancestors = Set.make a.ancestors := by
    apply set_eq_of_mem (by simp only [closeFn, hany, ↓reduceIte]; exact Set.make_wf _)
      (Set.make_wf _)
    intro w
    rw [closeFn_mem hany, Set.mem_make]
    constructor
    · rintro (h | ⟨p, hp, hw⟩)
      · exact hin w h
      · cases hfp : cs.acts.find? (·.uid == p) with
        | none => simp [closeAnc, hfp] at hw
        | some c =>
          rw [closeAnc_of_find? hfp] at hw
          have hcp : c.uid = p := by simpa using List.find?_some hfp
          exact act_anc_trans hcs henv hamem (find?_mem hfp) (by rw [hcp]; exact hin p hp) hw
    · intro hw; exact hcov w hw
  simp only [checkEntity, hx, ha, closeFn_attrs, closeFn_tags, hat, htg, heq, hak,
    Bool.and_self, beq_self_eq_true]

/-- **The converse of `checkEntity_closeFn_act`.** If `checkEntity` accepts `u` with the data
    that `closeActions` gives `d`, and the type of `u` is no entity type of `cs`, then `u` is an
    action `a` of `cs`, `d` has no attributes and no tags, every ancestor of `d` is a schema
    ancestor of `u`, and every schema ancestor of `u` is an ancestor of `d` or a schema ancestor
    of one. -/
theorem closeFn_act_of_checkEntity {cs : CompiledSchema} {u : EntityUID} {d : EntityData}
    (hx : cs.ets.find? (·.ety == u.ty) = none) (h : checkEntity cs u (closeFn cs u d) = true) :
    ∃ a, cs.acts.find? (·.uid == u) = some a ∧ d.attrs.toList.isEmpty = true ∧
      d.tags.toList.isEmpty = true ∧ (∀ w ∈ d.ancestors, w ∈ a.ancestors) ∧
      ∀ k ∈ a.ancestors, k ∈ d.ancestors ∨ ∃ p ∈ d.ancestors, k ∈ closeAnc cs p := by
  have h' := h
  simp only [checkEntity, hx, Bool.and_eq_true, closeFn_attrs, closeFn_tags] at h'
  obtain ⟨⟨hat, htg⟩, hac⟩ := h'
  cases ha : cs.acts.find? (·.uid == u) with
  | none => rw [ha] at hac; simp at hac
  | some a =>
    rw [ha] at hac
    have hl : (closeFn cs u d).ancestors.toList = a.ancestors := by simpa using hac
    have hany : cs.acts.any (·.uid == u) = true :=
      List.any_eq_true.mpr ⟨a, find?_mem ha, by simpa using List.find?_some ha⟩
    have hmem : ∀ w, w ∈ (closeFn cs u d).ancestors ↔ w ∈ a.ancestors := fun w => by
      rw [← hl]; exact (Set.mem_elts_iff_mem_set _ _).symm
    refine ⟨a, rfl, hat, htg, fun w hw => (hmem w).mp ((closeFn_mem hany d w).mpr (Or.inl hw)),
      fun k hk => (closeFn_mem hany d k).mp ((hmem k).mpr hk)⟩

/-! ### The store without its action entities -/

/-- The entities of `es` whose UIDs are not actions of `cs`. -/
def dropActions (cs : CompiledSchema) (es : Entities) : Entities :=
  Map.mk (es.toList.filter fun p => !cs.acts.any (·.uid == p.1))

/-- `dropActions` keeps a map well formed. -/
theorem dropActions_wf (cs : CompiledSchema) {es : Entities} (h : Map.WellFormed es) :
    Map.WellFormed (dropActions cs es) := by
  rw [Map.wf_iff_sorted] at h ⊢
  simp only [dropActions, Map.toList_mk_id]
  exact List.filter_sortedBy _ h

/-- **The entities of `dropActions cs es`.** `dropActions cs es` holds no entity for a UID that is
    an action of `cs`, and holds the entity of `es` for any other UID. -/
theorem dropActions_find? (cs : CompiledSchema) (es : Entities) (u : EntityUID) :
    (dropActions cs es).find? u = if cs.acts.any (·.uid == u) then none else es.find? u := by
  rw [Map.find?_eq_toList_find?, Map.find?_eq_toList_find?]
  simp only [dropActions, Map.toList_mk_id]
  generalize es.toList = l
  induction l with
  | nil => split <;> rfl
  | cons x l ih =>
    simp only [List.filter_cons]
    by_cases hx : x.1 = u
    · subst hx
      by_cases hany : cs.acts.any (·.uid == x.1) = true
      · simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        exact ih
      · simp only [hany, Bool.not_false, ↓reduceIte, List.find?_cons, beq_self_eq_true,
          Bool.false_eq_true]
    · have hb : (x.1 == u) = false := by simpa using hx
      split <;> simp only [List.find?_cons, hb] <;> exact ih

/-- **The store without its action entities, with the schema's actions.** Let `cs` be the
    compiled schema of `sch`, with an environment `env`, and `es` a well-formed store. If
    `checkEntities` accepts `addActions cs es`, then inserting the schema's actions into the
    entities of `es` that are not actions gives `addActions cs es`. -/
theorem insertActions_dropActions {sch : Schema} {cs : CompiledSchema}
    (hcs : compileSchema sch = .ok cs) {env : TypeEnv} (henv : env ∈ sch.environments)
    {es : Entities} (hwf : Map.WellFormed es)
    (hchk : checkEntities cs (addActions cs es) = true) :
    insertActions cs (dropActions cs es) = addActions cs es := by
  have hwfc := closeActions_wf cs hwf
  have hall := checkEntity_of_insertActions hwfc hchk
  apply Map.find?_ext (insertActions_wf cs (dropActions_wf cs hwf)) (insertActions_wf cs hwfc)
  intro u
  rw [insertActions_find?, insertActions_find?, closeActions_find?, dropActions_find?]
  by_cases hany : cs.acts.any (·.uid == u) = true
  · simp only [hany, ↓reduceIte, Option.none_or]
    obtain ⟨b, hb, hbu⟩ := List.any_eq_true.mp hany
    cases ha : cs.acts.find? (·.uid == u) with
    | none => rw [List.find?_eq_none] at ha; exact absurd hbu (ha b hb)
    | some a =>
      cases hfe : es.find? u with
      | none => simp
      | some d =>
        simp only [Option.map_some, Option.some_or, Option.some.injEq]
        have hfc : (closeActions cs es).find? u = some (closeFn cs u d) := by
          rw [closeActions_find?, hfe]; rfl
        have hc := hall (u, closeFn cs u d) ((Map.in_list_iff_find?_some hwfc).mpr hfc)
        have hamem := find?_mem ha
        have hau : a.uid = u := by simpa using List.find?_some ha
        have hno : cs.ets.find? (·.ety == u.ty) = none := by
          rw [← hau]; exact (env_action_facts hcs henv hamem).1
        obtain ⟨hae, hte, a', ha', htl⟩ := check_act hc hno
        rw [ha] at ha'; cases ha'
        have hak := (env_action_facts hcs henv hamem).2
        refine (entityData_eq hae.symm ?_ hte.symm)
        simp only [actionData]
        exact ((set_toList_inj).mp (htl.trans hak.symm)).symm
  · have hany' : cs.acts.any (·.uid == u) = false := by simpa using hany
    have hnone : cs.acts.find? (·.uid == u) = none := by
      rw [List.find?_eq_none]
      intro a ha heq
      rw [List.any_eq_false] at hany'
      exact hany' a ha heq
    simp only [hany', Bool.false_eq_true, ↓reduceIte, hnone, Option.map_none]
    cases es.find? u <;> simp [closeFn_off hany']

end Spec

/-! ### The record with no fields and the store relation -/

theorem room_false {buf : alloc.vec.Vec Std.U8} {n : Std.Usize} (h : 2^30 < buf.length + n.val) :
    pack.room buf n = Result.ok false := by
  have hex : ∃ b, pack.room buf n = Result.ok b := by
    unfold pack.room
    rw [Pack.seg_max_eq]
    simp only [bind_ok]
    split
    · rename_i hle
      obtain ⟨i3, h3, -⟩ := of_spec (Usize.sub_spec (x := 1073741824#usize) (y := alloc.vec.Vec.len buf)
        (by simpa [UScalar.le_equiv] using hle))
      rw [h3, bind_ok]; exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hex
  cases b
  · exact hb
  · have := Pack.room_true hb; omega

/-- Packing the record with no fields returns an address, or `TooLarge` when the segment has no
    room for its 5 bytes. -/
theorem pack_empty_total (hplat : System.Platform.numBits = 64) (bf : alloc.vec.Vec Std.U8) :
    pack.pack_record_in bf 0#u32 (alloc.vec.Vec.new _) 0#u32 (alloc.vec.Vec.new Std.U32) ⦃ r =>
      (∃ a bf' st', r = (.Ok a, bf', st')) ∨ r.1 = .Err pack.LayoutError.TooLarge ⦄ := by
  by_cases hsz : bf.length + 5 ≤ 2^30
  · have hm : Pack.Meas (.record Map.empty) (.Record (alloc.vec.Vec.new _)) 1 5 :=
      ⟨WithActions.vr_empty_record, by
        have := Pack.MeasP.record (alloc.vec.Vec.new (alloc.vec.Vec Std.U8 × pack.PValue)) []
          rfl (fun i h1 _ => by simp at h1)
        simpa using this⟩
    have hU := usize_max_of hplat
    apply WP.spec_mono (Pack.pack_record_in_complete hplat WithActions.vr_empty_record
      Cedarc.Schema.Thm.canonical_empty_record hm bf 0#u32 0#u32 (alloc.vec.Vec.new Std.U32)
      (by decide) (Or.inr (by decide)) hsz (by simp [alloc.vec.Vec.new, alloc.vec.Vec.length]; omega))
    rintro r ⟨a, buf', rfl, -⟩
    exact Or.inl ⟨a, buf', _, rfl⟩
  · apply WP.spec_mono (P₀ := fun r => r.1 = .Err pack.LayoutError.TooLarge)
    · rw [pack.pack_record_in]
      have hd : ¬ ((0#u32 : Std.U32) >= pack.MAX_DEPTH) := by simp [pack.MAX_DEPTH]
      rw [ite_eq_right hd]
      rw [pack.pack_record_in_loop]
      simp only [alloc.vec.Vec.len, alloc.vec.Vec.new]
      step*
      rw [room_false (by simp at m_post i4_post; omega)]
      simp
    · intro r hr; exact Or.inr hr

theorem storeR_of_sem_at {ix : index.SortedIndex}
    {es : Entities} {ds : List EntityData} {addrs : List (Std.U32 × Std.U32)}
    {bf : alloc.vec.Vec Std.U8} (h : IxOK ix) (hs : IndexSem ix es ds addrs)
    (hat : ∀ k (h1 : k < ds.length) (h2 : k < addrs.length),
      Pack.EntAt 0 (toBytes bf) addrs[k] ds[k] ∧ Canonical (InstrSem.erase (.record ds[k].attrs)) ∧
        Canonical (InstrSem.erase (.record ds[k].tags)))
    (rq li wk : alloc.vec.Vec Std.U8) :
    StoreR (Mem.ofVecs bf rq li wk) Index.EI ix es := by
  have hidx := indexR_of_sem h hs
  intro a u s o n _ hk
  obtain ⟨r, hr, hm⟩ := hidx u s o n hk
  refine ⟨r, hr a, ?_⟩
  cases r with
  | none => exact hm
  | some id =>
    obtain ⟨k, hk1, hk2, hf, ha, ht, hanc⟩ := hm
    obtain ⟨⟨h1, h2⟩, hca, hct⟩ := hat k hk1 hk2
    exact ⟨ds[k], hf, ⟨⟨_, ha, hca, h1 _ (Pack.segIs_st bf rq li wk)⟩,
      ⟨_, ht, hct, h2 _ (Pack.segIs_st bf rq li wk)⟩, hanc⟩⟩

theorem forall₂_of_getElem {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (hl : l1.length = l2.length) (h : ∀ k (h1 : k < l1.length) (h2 : k < l2.length), R l1[k] l2[k]) :
    List.Forall₂ R l1 l2 :=
  List.forall₂_iff_get.mpr ⟨hl, fun k h1 h2 => h k h1 h2⟩

theorem entAt_congr {seg : Nat} {b : ByteArray} {ad : Std.U32 × Std.U32} {d d' : EntityData}
    (ha : d'.attrs = d.attrs) (ht : d'.tags = d.tags) (h : Pack.EntAt seg b ad d) :
    Pack.EntAt seg b ad d' := by
  simp only [Pack.EntAt, ha, ht] at h ⊢; exact h

/-! ### The loops of the closed check -/

section Loops

theorem has_ancestor_loop_total {ix : index.SortedIndex} (hix : IxOK ix)
    {bf : alloc.vec.Vec Std.U8} {k : schema.Span} {hi : Std.Usize}
    (j : Std.Usize) (hN : ∀ j', j.val ≤ j' → j' < hi.val → anc ix j' < N ix) :
    schema.has_ancestor_loop ix hi bf k j ⦃ _ => True ⦄ := by
  unfold schema.has_ancestor_loop
  split
  · rename_i hlt
    have hjh : j.val < hi.val := by scalar_tac
    step with Index.rd_at_spec ix.ancs j as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    have hc1 : i1.val = anc ix j.val := by
      rw [hi1, U32.cast_Usize_val_eq, ha]; rfl
    have hNj := hN j.val (le_refl _) hjh
    step with index_key_ok hix (c := i1) (by omega) as ⟨ko, kl, hk1, hk2⟩
    step with key_is_spec' as ⟨b, hb⟩
    split
    · simp
    · step as ⟨j1, hj1⟩
      exact has_ancestor_loop_total hix j1 (fun j'' h1 h2 => hN j'' (by scalar_tac) h2)
  · simp
termination_by hi.val - j.val
decreasing_by scalar_tac

theorem ancestors_in_loop_total {ix : index.SortedIndex} (hix : IxOK ix)
    {bf : alloc.vec.Vec Std.U8} {ks : alloc.vec.Vec schema.Span} {hi : Std.Usize}
    (j : Std.Usize) (hN : ∀ j', j.val ≤ j' → j' < hi.val → anc ix j' < N ix) :
    schema.ancestors_in_loop ix hi bf ks j ⦃ _ => True ⦄ := by
  unfold schema.ancestors_in_loop
  split
  · rename_i hlt
    have hjh : j.val < hi.val := by scalar_tac
    step with Index.rd_at_spec ix.ancs j as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    have hc1 : i1.val = anc ix j.val := by
      rw [hi1, U32.cast_Usize_val_eq, ha]; rfl
    have hNj := hN j.val (le_refl _) hjh
    step with index_key_ok hix (c := i1) (by omega) as ⟨ko, kl, hk1, hk2⟩
    step with key_in_loop_total 0#usize as ⟨b⟩
    split
    · step as ⟨j1, hj1⟩
      exact ancestors_in_loop_total hix j1 (fun j'' h1 h2 => hN j'' (by scalar_tac) h2)
    · simp
  · simp
termination_by hi.val - j.val
decreasing_by scalar_tac

theorem ancestors_cover_loop_total {ix : index.SortedIndex} (hix : IxOK ix) {lo hi : Std.Usize}
    {bf : alloc.vec.Vec Std.U8} {ks : alloc.vec.Vec schema.Span}
    (hN : ∀ j', lo.val ≤ j' → j' < hi.val → anc ix j' < N ix) (x : Std.Usize) :
    schema.ancestors_cover_loop ix lo hi bf ks x ⦃ _ => True ⦄ := by
  have hfl := ks.property
  unfold schema.ancestors_cover_loop
  dsimp only
  split
  · step as ⟨k, hk⟩
    unfold schema.has_ancestor
    step with has_ancestor_loop_total hix lo hN as ⟨b⟩
    split
    · step as ⟨x1, hx1⟩
      exact ancestors_cover_loop_total hix hN x1
    · simp
  · simp
termination_by ks.length - x.val
decreasing_by scalar_tac

/-- `action_has` returns `true` only if the bisection finds an action whose schema ancestors
    contain the span. -/
theorem action_has_ok {ks : schema.KSchema} {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize}
    {k : schema.Span} (h : schema.action_has ks s ko kl k = Result.ok true) :
    ∃ y act, schema.find_action_sorted ks s ko kl = Result.ok (some y) ∧
      ks.acts.val[y.val]? = some act ∧
      schema.key_in_loop ks.bytes k.o k.n ks.bytes act.ancestors 0#usize = Result.ok true := by
  unfold schema.action_has at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok.mp h
  cases o with
  | none => simp at h1
  | some y =>
    simp only at h1
    obtain ⟨act, hact, h2⟩ := bind_eq_ok.mp h1
    exact ⟨y, act, ho, idx_ok hact, h2⟩

theorem action_has_total {cs : CompiledSchema} {ks : schema.KSchema} (hK : KSR ks cs)
    {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize} (hin : ko.val + kl.val ≤ s.length)
    (k : schema.Span) : schema.action_has ks s ko kl k ⦃ _ => True ⦄ := by
  obtain ⟨o, ho, -⟩ := of_spec (WithActions.find_action_sorted_total hK hin)
  unfold schema.action_has
  rw [ho, Std.bind_ok]
  cases o with
  | none => simp
  | some y =>
    obtain ⟨act, hact, -⟩ := find_action_sorted_ok ho y rfl
    have hyl : y.val < ks.acts.length := (List.getElem?_eq_some_iff.mp hact).1
    simp only
    step as ⟨a1, ha1⟩
    exact key_in_loop_total 0#usize

/-- `action_has` returns `true` on the key of the action at position `p` and a span of the
    schema bytes that holds one of its schema ancestors. -/
theorem action_has_true {cs : CompiledSchema} {ks : schema.KSchema} (hK : KSR ks cs)
    (hO : OrderR ks cs) (hdist : ActsDistinct cs) {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize}
    (hin : ko.val + kl.val ≤ s.length) {p : Nat} (hp : p < cs.acts.length)
    (hkey : ukb (cs.acts[p]).uid = vbytes s ko.val kl.val) {w : EntityUID}
    (hw : w ∈ (cs.acts[p]).ancestors) {k : schema.Span} (hk : SpR ks.bytes k (ukb w)) :
    schema.action_has ks s ko kl k ⦃ r => r = true ⦄ := by
  have hlK := hK.2.2.length_eq
  unfold schema.action_has
  step with find_action_sorted_true hK hO hdist hin hp hkey as ⟨o, y, ho, hy⟩
  subst ho
  simp only
  have hyl : y.val < ks.acts.length := by
    show y.val < ks.acts.val.length; omega
  step as ⟨act, hact⟩
  have hact' : act = ks.acts.val[p]'(by omega) := by rw [hact]; simp only [hy]
  have hR := (List.forall₂_iff_get.mp hK.2.2).2 p (by omega) hp
  simp only [List.get_eq_getElem] at hR
  rw [← hact'] at hR
  obtain ⟨-, -, hAanc, -, -, -⟩ := hR
  obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.mp hw
  have hal := hAanc.length_eq
  have hrq := (List.forall₂_iff_get.mp hAanc).2 q (by omega) hq
  simp only [List.get_eq_getElem, hqe] at hrq
  have hKI : KeyIs ks.bytes k.o k.n ks.bytes (act.ancestors.val[q]'(by omega)) :=
    ⟨by rw [hk.len, hrq.1.len], hk.1, hrq.1.1, by rw [show vbytes ks.bytes k.o.val k.n.val = sb ks.bytes k from rfl, hk.2, hrq.1.2]⟩
  exact key_in_loop_true 0#usize q (by simp) (by show q < act.ancestors.val.length; omega) hKI

theorem parent_has_loop_ok {ks : schema.KSchema} {ix : index.SortedIndex} {hi : Std.Usize}
    {k : schema.Span} (j : Std.Usize) (h : schema.parent_has_loop ks ix hi k j = Result.ok true) :
    ∃ j', j.val ≤ j' ∧ j' < hi.val ∧ ∃ (c : Std.Usize) (ko kl : Std.Usize),
      c.val = (ancKey ix j').val ∧ index.SortedIndex.key ix c = Result.ok (ko, kl) ∧
      schema.action_has ks ix.keys ko kl k = Result.ok true := by
  unfold schema.parent_has_loop at h
  split at h
  · obtain ⟨a, ha, h1⟩ := bind_eq_ok.mp h
    have ha' := ok_spec (Index.rd_at_spec ix.ancs j) ha
    simp only [lift, Std.bind_ok] at h1
    obtain ⟨⟨ko, kl⟩, hk, h2⟩ := bind_eq_ok.mp h1
    obtain ⟨b, hb, h3⟩ := bind_eq_ok.mp h2
    split at h3
    · exact ⟨j.val, le_refl _, by scalar_tac, _, ko, kl, by rw [U32.cast_Usize_val_eq, ha'], hk,
        hb.trans (congrArg _ ‹b = true›)⟩
    · obtain ⟨j1, hj1, h4⟩ := bind_eq_ok.mp h3
      have e1 : j1.val = j.val + 1 := by have := add_ok hj1; simpa using this
      obtain ⟨j', h5, h6, hrest⟩ := parent_has_loop_ok j1 h4
      exact ⟨j', by omega, h6, hrest⟩
  · simp at h
termination_by hi.val - j.val
decreasing_by
  have := add_ok ‹j + 1#usize = Result.ok _›
  simp at this; scalar_tac

theorem parent_has_loop_total {cs : CompiledSchema} {ks : schema.KSchema} (hK : KSR ks cs)
    {ix : index.SortedIndex} (hix : IxOK ix) {k : schema.Span} {hi : Std.Usize}
    (j : Std.Usize) (hN : ∀ j', j.val ≤ j' → j' < hi.val → anc ix j' < N ix) :
    schema.parent_has_loop ks ix hi k j ⦃ _ => True ⦄ := by
  unfold schema.parent_has_loop
  split
  · rename_i hlt
    have hjh : j.val < hi.val := by scalar_tac
    step with Index.rd_at_spec ix.ancs j as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    have hc1 : i1.val = anc ix j.val := by
      rw [hi1, U32.cast_Usize_val_eq, ha]; rfl
    have hNj := hN j.val (le_refl _) hjh
    step with index_key_ok hix (c := i1) (by omega) as ⟨ko, kl, hk1, hk2⟩
    have hin : ko.val + kl.val ≤ ix.keys.length := by
      rw [hk1, hk2, hc1]; exact hix.key_in hNj
    step with action_has_total hK hin k as ⟨b⟩
    split
    · simp
    · step as ⟨j1, hj1⟩
      exact parent_has_loop_total hK hix j1 (fun j'' h1 h2 => hN j'' (by scalar_tac) h2)
  · simp
termination_by hi.val - j.val
decreasing_by scalar_tac

theorem parent_has_loop_true {cs : CompiledSchema} {ks : schema.KSchema} (hK : KSR ks cs)
    {ix : index.SortedIndex} (hix : IxOK ix) {k : schema.Span} {hi : Std.Usize}
    (j : Std.Usize) (hN : ∀ j', j.val ≤ j' → j' < hi.val → anc ix j' < N ix)
    (j' : Nat) (hj : j.val ≤ j') (hj' : j' < hi.val)
    (hE : ∀ ko kl : Std.Usize, ko.val = Index.st ix (anc ix j') → kl.val = klen ix (anc ix j') →
      schema.action_has ks ix.keys ko kl k ⦃ r => r = true ⦄) :
    schema.parent_has_loop ks ix hi k j ⦃ r => r = true ⦄ := by
  unfold schema.parent_has_loop
  split
  swap
  · exfalso; scalar_tac
  · rename_i hlt
    have hjh : j.val < hi.val := by scalar_tac
    step with Index.rd_at_spec ix.ancs j as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    have hc1 : i1.val = anc ix j.val := by
      rw [hi1, U32.cast_Usize_val_eq, ha]; rfl
    have hNj := hN j.val (le_refl _) hjh
    step with index_key_ok hix (c := i1) (by omega) as ⟨ko, kl, hk1, hk2⟩
    have hin : ko.val + kl.val ≤ ix.keys.length := by
      rw [hk1, hk2, hc1]; exact hix.key_in hNj
    rcases Nat.eq_or_lt_of_le hj with e | e
    · subst e
      step with hE ko kl (by rw [hk1, hc1]) (by rw [hk2, hc1]) as ⟨b, hb⟩
      split
      · simp
      · rename_i hbf; exact absurd hb hbf
    · step with action_has_total hK hin k as ⟨b⟩
      split
      · simp
      · step as ⟨j1, hj1⟩
        exact parent_has_loop_true hK hix j1 (fun j'' h1 h2 => hN j'' (by scalar_tac) h2) j'
          (by scalar_tac) hj' hE
termination_by hi.val - j.val
decreasing_by scalar_tac

theorem ancestors_cover_closed_loop_ok {ks : schema.KSchema} {ix : index.SortedIndex}
    {lo hi : Std.Usize} {ancs : alloc.vec.Vec schema.Span} (x : Std.Usize)
    (h : schema.ancestors_cover_closed_loop ks ix lo hi ancs x = Result.ok true) :
    ∀ x' k, x.val ≤ x' → ancs.val[x']? = some k →
      schema.has_ancestor_loop ix hi ks.bytes k lo = Result.ok true ∨
        schema.parent_has_loop ks ix hi k lo = Result.ok true := by
  unfold schema.ancestors_cover_closed_loop at h
  dsimp only at h
  split at h
  · obtain ⟨v, hv, h1⟩ := bind_eq_ok.mp h
    have hv' := idx_ok hv
    obtain ⟨b, hb, h2⟩ := bind_eq_ok.mp h1
    split at h2
    · obtain ⟨x1, hx1, h3⟩ := bind_eq_ok.mp h2
      have e1 : x1.val = x.val + 1 := by have := add_ok hx1; simpa using this
      have ih := ancestors_cover_closed_loop_ok x1 h3
      intro x' k h4 h5
      rcases Nat.eq_or_lt_of_le h4 with q | q
      · subst q; rw [hv'] at h5; cases h5; exact Or.inl (hb.trans (congrArg _ ‹b = true›))
      · exact ih x' k (by omega) h5
    · obtain ⟨b1, hb1, h3⟩ := bind_eq_ok.mp h2
      split at h3
      · obtain ⟨x1, hx1, h4⟩ := bind_eq_ok.mp h3
        have e1 : x1.val = x.val + 1 := by have := add_ok hx1; simpa using this
        have ih := ancestors_cover_closed_loop_ok x1 h4
        intro x' k h5 h6
        rcases Nat.eq_or_lt_of_le h5 with q | q
        · subst q; rw [hv'] at h6; cases h6; exact Or.inr (hb1.trans (congrArg _ ‹b1 = true›))
        · exact ih x' k (by omega) h6
      · simp at h3
  · intro x' k h4 h5
    have := (List.getElem?_eq_some_iff.mp h5).1
    scalar_tac
termination_by ancs.length - x.val
decreasing_by
  all_goals (have := add_ok ‹x + 1#usize = Result.ok _›; simp at this; scalar_tac)

theorem ancestors_cover_closed_loop_true {ks : schema.KSchema} {ix : index.SortedIndex}
    {lo hi : Std.Usize} {ancs : alloc.vec.Vec schema.Span} (x : Std.Usize)
    (hcov : ∀ (x' : Nat) (k : schema.Span), x.val ≤ x' → ancs.val[x']? = some k →
      schema.has_ancestor_loop ix hi ks.bytes k lo ⦃ r => r = true ⦄ ∨
      (schema.has_ancestor_loop ix hi ks.bytes k lo ⦃ _ => True ⦄ ∧
        schema.parent_has_loop ks ix hi k lo ⦃ r => r = true ⦄)) :
    schema.ancestors_cover_closed_loop ks ix lo hi ancs x ⦃ r => r = true ⦄ := by
  have hfl := ancs.property
  unfold schema.ancestors_cover_closed_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨k, hk⟩
    have hk' : ancs.val[x.val]? = some k := by
      rw [hk]; exact List.getElem?_eq_getElem (by scalar_tac)
    unfold schema.has_ancestor schema.parent_has
    rcases hcov x.val k (le_refl _) hk' with hA | ⟨hT, hP⟩
    · step with hA as ⟨b, hb⟩
      split
      · step as ⟨x1, hx1⟩
        exact ancestors_cover_closed_loop_true x1
          (fun x' k' h1 h2 => hcov x' k' (by scalar_tac) h2)
      · rename_i hbf; exact absurd hb hbf
    · step with hT as ⟨b⟩
      split
      · step as ⟨x1, hx1⟩
        exact ancestors_cover_closed_loop_true x1
          (fun x' k' h1 h2 => hcov x' k' (by scalar_tac) h2)
      · step with hP as ⟨b1, hb1⟩
        split
        · step as ⟨x1, hx1⟩
          exact ancestors_cover_closed_loop_true x1
            (fun x' k' h1 h2 => hcov x' k' (by scalar_tac) h2)
        · rename_i hbf; exact absurd hb1 hbf
  · simp
termination_by ancs.length - x.val
decreasing_by all_goals scalar_tac

theorem ancestors_cover_closed_loop_total {cs : CompiledSchema} {ks : schema.KSchema}
    (hK : KSR ks cs) {ix : index.SortedIndex} (hix : IxOK ix) {lo hi : Std.Usize}
    {ancs : alloc.vec.Vec schema.Span}
    (hN : ∀ j', lo.val ≤ j' → j' < hi.val → anc ix j' < N ix) (x : Std.Usize) :
    schema.ancestors_cover_closed_loop ks ix lo hi ancs x ⦃ _ => True ⦄ := by
  have hfl := ancs.property
  unfold schema.ancestors_cover_closed_loop
  dsimp only
  split
  · step as ⟨k, hk⟩
    unfold schema.has_ancestor schema.parent_has
    step with has_ancestor_loop_total hix lo hN as ⟨b⟩
    split
    · step as ⟨x1, hx1⟩
      exact ancestors_cover_closed_loop_total hK hix hN x1
    · step with parent_has_loop_total hK hix lo hN as ⟨b1⟩
      split
      · step as ⟨x1, hx1⟩
        exact ancestors_cover_closed_loop_total hK hix hN x1
      · simp
  · simp
termination_by ancs.length - x.val
decreasing_by all_goals scalar_tac

theorem entries_closed_ok_loop_ok {ks : schema.KSchema} {st : alloc.vec.Vec Std.U8}
    {ix : index.SortedIndex} {n : Std.Usize} (i : Std.Usize)
    (h : schema.entries_closed_ok_loop ks st ix.keys ix.starts ix.fps ix.has_data ix.attrs
      ix.tags ix.anc_start ix.ancs n i = Result.ok true) :
    ∀ (i' : Std.Usize), i.val ≤ i'.val → i'.val < n.val → ix.has_data.val.getD i'.val false = true →
      schema.check_entity_closed ks st ix i' = Result.ok true := by
  unfold schema.entries_closed_ok_loop at h
  split at h
  · have hlt : i.val < n.val := ‹i < n›
    obtain ⟨f, hf, h1⟩ := bind_eq_ok.mp h
    have hf' := ok_spec (Index.flag_at_spec ix.has_data i) hf
    split at h1
    · obtain ⟨b, hb, h2⟩ := bind_eq_ok.mp h1
      split at h2
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok.mp h2
        have e1 : i1.val = i.val + 1 := by have := add_ok hi1; simpa using this
        have ih := entries_closed_ok_loop_ok i1 h3
        intro i' h4 h5 h6
        rcases Nat.eq_or_lt_of_le h4 with q | q
        · have : i' = i := UScalar.eq_of_val_eq q.symm
          subst this; exact hb.trans (congrArg _ ‹b = true›)
        · exact ih i' (by omega) h5 h6
      · simp at h2
    · rename_i hfl
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok.mp h1
      have e1 : i1.val = i.val + 1 := by have := add_ok hi1; simpa using this
      have ih := entries_closed_ok_loop_ok i1 h3
      intro i' h4 h5 h6
      rcases Nat.eq_or_lt_of_le h4 with q | q
      · have : i' = i := UScalar.eq_of_val_eq q.symm
        subst this
        exact absurd (hf'.trans h6) hfl
      · exact ih i' (by omega) h5 h6
  · intro i' h4 h5; scalar_tac
termination_by n.val - i.val
decreasing_by all_goals omega

theorem entries_closed_ok_loop_true {ks : schema.KSchema} {st : alloc.vec.Vec Std.U8}
    {ix : index.SortedIndex} {n : Std.Usize}
    (hE : ∀ i' : Std.Usize, i'.val < n.val → ix.has_data.val.getD i'.val false = true →
      schema.check_entity_closed ks st ix i' ⦃ r => r = true ⦄) (i : Std.Usize) :
    schema.entries_closed_ok_loop ks st ix.keys ix.starts ix.fps ix.has_data ix.attrs
      ix.tags ix.anc_start ix.ancs n i ⦃ r => r = true ⦄ := by
  unfold schema.entries_closed_ok_loop
  split
  · rename_i hlt
    have hlt' : i.val < n.val := by scalar_tac
    step with Index.flag_at_spec ix.has_data i as ⟨f, hf⟩
    have hmaxi : i.val + (1#usize).val ≤ Std.Usize.max := by scalar_tac
    split
    · rename_i hft
      step with hE i hlt' (by rw [← hf]; exact hft) as ⟨b, hb⟩
      split
      · step as ⟨i1, hi1⟩
        exact entries_closed_ok_loop_true hE i1
      · rename_i hbf; exact absurd hb hbf
    · step as ⟨i1, hi1⟩
      exact entries_closed_ok_loop_true hE i1
  · simp
termination_by n.val - i.val
decreasing_by all_goals (clear hf; scalar_tac)

theorem entries_closed_ok_loop_total {ks : schema.KSchema} {st : alloc.vec.Vec Std.U8}
    {ix : index.SortedIndex} {n : Std.Usize}
    (hE : ∀ i' : Std.Usize, i'.val < n.val → ix.has_data.val.getD i'.val false = true →
      schema.check_entity_closed ks st ix i' ⦃ _ => True ⦄) (i : Std.Usize) :
    schema.entries_closed_ok_loop ks st ix.keys ix.starts ix.fps ix.has_data ix.attrs
      ix.tags ix.anc_start ix.ancs n i ⦃ _ => True ⦄ := by
  unfold schema.entries_closed_ok_loop
  split
  · rename_i hlt
    have hlt' : i.val < n.val := by scalar_tac
    step with Index.flag_at_spec ix.has_data i as ⟨f, hf⟩
    have hmaxi : i.val + (1#usize).val ≤ Std.Usize.max := by scalar_tac
    split
    · rename_i hft
      step with hE i hlt' (by rw [← hf]; exact hft) as ⟨b⟩
      split
      · step as ⟨i1, hi1⟩
        exact entries_closed_ok_loop_total hE i1
      · simp
    · step as ⟨i1, hi1⟩
      exact entries_closed_ok_loop_total hE i1
  · simp
termination_by n.val - i.val
decreasing_by all_goals (clear hf; scalar_tac)

end Loops

/-! ### Termination of the value checks on held values -/

section Value
variable (st rq li wk bf : alloc.vec.Vec Std.U8) (nodes : alloc.vec.Vec schema.SNode)

theorem spec_true {α : Type} {m : Std.Result α} {P : α → Prop} (h : m ⦃ P ⦄) : m ⦃ _ => True ⦄ :=
  WP.spec_mono h (fun _ _ => trivial)

theorem check_set_loop_total (hplat : System.Platform.numBits = 64) {j n : Std.U32}
    {s : alloc.vec.Vec Std.U8} {o : Std.Usize} (ho : o.val < 2^30)
    (hb : o.val + 5 + 4 * n.val ≤ s.length) (k : Std.U32)
    (hE : ∀ (k' : Nat) (e : Std.U32), k.val ≤ k' → k' < n.val →
      toU32 e = readU32 (toBytes s) (o.val + 5 + k' * 4) →
      schema.check_value st rq li wk bf nodes e j ⦃ _ => True ⦄) :
    schema.check_set_loop st rq li wk bf nodes j n s o k ⦃ _ => True ⦄ := by
  unfold schema.check_set_loop
  split
  · rename_i hk
    step with set_elem_spec hplat s o k ho as ⟨e, he⟩
    have hk' : k.val < n.val := by scalar_tac
    step with hE k.val e (le_refl _) hk' (he (by omega)) as ⟨b⟩
    split
    · step as ⟨k1, hk1⟩
      exact check_set_loop_total hplat ho hb k1 (fun k' e' h1 h2 h3 => hE k' e' (by scalar_tac) h2 h3)
    · simp
  · simp
termination_by n.val - k.val
decreasing_by scalar_tac

theorem check_set_total (hplat : System.Platform.numBits = 64) {a j c : Std.U32}
    {vs : List Value} (hv : OCorr (Mem.ofVecs st rq li wk) (.set (.mk vs)) (toU32 a))
    (hc : c.val = vs.length)
    (hel : ∀ (e : Std.U32) (x : Value), x ∈ vs → OCorr (Mem.ofVecs st rq li wk) x (toU32 e) →
      schema.check_value st rq li wk bf nodes e j ⦃ _ => True ⦄) :
    schema.check_set st rq li wk bf nodes a j c ⦃ _ => True ⦄ := by
  unfold schema.check_set
  step as ⟨sg, hsg⟩
  step as ⟨o, ho⟩
  subst hsg
  have hob : o.val < 2^30 := by rw [ho]; exact mod_lt30 a
  have hv' := hv
  simp only [OCorr] at hv'
  obtain ⟨-, hb, hcnt, -, -, hall⟩ := hv'
  simp only [Mem.off, size_ofVecs, toU32_toNat] at hb
  rw [hcnt, ← ho] at hb
  refine check_set_loop_total st rq li wk bf nodes hplat hob (by omega) 0#u32 ?_
  intro k' e _ hk he
  have hmem : toU32 e ∈ (Mem.ofVecs st rq li wk).setElems (toU32 a) := by
    refine mem_setElems.mpr ⟨k', by rw [hcnt]; omega, ?_⟩
    rw [setElem_ofVecs, he, ho]
  obtain ⟨x, hx, hxe⟩ := OInVals_iff.mp (hall _ hmem)
  exact hel e x hx hxe

theorem find_field_loop_total (fs : alloc.vec.Vec schema.SField) (s : alloc.vec.Vec Std.U8)
    (p n len : Std.Usize) (hlen : len.val = fs.length) (x k : Std.Usize)
    (hx : len.val = 0 ∨ x.val < len.val) :
    schema.find_field_loop fs bf s p n len x k ⦃ _ => True ⦄ := by
  unfold schema.find_field_loop
  split
  · step as ⟨s1, hs1⟩
    step with key_is_spec' as ⟨b⟩
    split
    · simp
    · step as ⟨i, hi⟩
      have hx1 : ∃ x1 : Std.Usize, (if i < len then Result.ok i else Result.ok 0#usize) =
          Result.ok x1 ∧ x1.val < len.val := by
        by_cases hlt : i < len
        · exact ⟨i, by simp only [hlt, ↓reduceIte], by scalar_tac⟩
        · exact ⟨0#usize, by simp only [hlt, ↓reduceIte], by scalar_tac⟩
      obtain ⟨x1, hx1e, hx1v⟩ := hx1
      rw [hx1e]
      simp only [Std.bind_ok]
      step as ⟨k1, hk1⟩
      exact find_field_loop_total fs s p n len hlen x1 k1 (Or.inr hx1v)
  · simp
termination_by len.val - k.val
decreasing_by scalar_tac

theorem find_field_total (fs : alloc.vec.Vec schema.SField) (s : alloc.vec.Vec Std.U8)
    (p n h : Std.Usize) : schema.find_field fs bf s p n h ⦃ _ => True ⦄ := by
  unfold schema.find_field
  have hx : ∃ x : Std.Usize, (if h < alloc.vec.Vec.len fs then Result.ok h else Result.ok 0#usize) =
      Result.ok x ∧ (fs.length = 0 ∨ x.val < fs.length) := by
    by_cases hlt : h < alloc.vec.Vec.len fs
    · exact ⟨h, by simp only [hlt, ↓reduceIte], Or.inr (by scalar_tac)⟩
    · exact ⟨0#usize, by simp only [hlt, ↓reduceIte], by
        by_cases h0 : fs.length = 0
        · exact Or.inl h0
        · exact Or.inr (by have : (0#usize).val = 0 := rfl; omega)⟩
  obtain ⟨x, hxe, hxl⟩ := hx
  dsimp only
  rw [hxe]
  simp only [Std.bind_ok]
  exact find_field_loop_total bf fs s p n _ (by simp [alloc.vec.Vec.len]) x 0#usize
    (by simpa [alloc.vec.Vec.len] using hxl)

theorem check_fields_loop_total (hplat : System.Platform.numBits = 64) {i n : Std.U32}
    {fs : alloc.vec.Vec schema.SField} {s : alloc.vec.Vec Std.U8} {o : Std.Usize}
    (ho : o.val < 2^30) (hb : o.val + 5 + 8 * n.val ≤ s.length) (k : Std.U32) (hint : Std.Usize)
    (hF : ∀ (k' : Nat) (va : Std.U32) (c : Std.U32), k.val ≤ k' → k' < n.val →
      toU32 va = readU32 (toBytes s) (o.val + 5 + k' * 8 + 4) → c.val < i.val →
      schema.check_value st rq li wk bf nodes va c ⦃ _ => True ⦄) :
    schema.check_fields_loop st rq li wk bf nodes i fs n s o k hint ⦃ _ => True ⦄ := by
  unfold schema.check_fields_loop
  split
  · rename_i hk
    have hk' : k.val < n.val := by scalar_tac
    step with rec_field_spec hplat s o k ho as ⟨ka, va, hkv⟩
    obtain ⟨-, hva⟩ := hkv (by omega)
    step as ⟨v, hv⟩
    step as ⟨i1, hi1⟩
    have hi1b : i1.val < 2^30 := by rw [hi1]; exact mod_lt30 ka
    step with str_view_spec _ i1 hi1b as ⟨p, len, _hpl⟩
    obtain ⟨o1, ho1, -⟩ := of_spec (find_field_total bf fs v p len hint)
    rw [ho1, Std.bind_ok]
    cases o1 with
    | none => simp
    | some y =>
      simp only
      obtain ⟨f, hf, -⟩ := find_field_ok bf ho1
      have hyl : y.val < fs.length := (List.getElem?_eq_some_iff.mp hf).1
      have hfl := fs.property
      step as ⟨s1, hs1⟩
      split
      · simp
      · rename_i hlt
        step with hF k.val va s1.node (le_refl _) hk' hva (by scalar_tac) as ⟨b⟩
        split
        · step as ⟨h1, hh1⟩
          have hkmax : k.val + (1#u32).val ≤ Std.U32.max := by scalar_tac
          step as ⟨k1, hk1⟩
          exact check_fields_loop_total hplat ho hb k1 h1
            (fun k' va' c' h1' h2 h3 h4 => hF k' va' c' (by scalar_tac) h2 h3 h4)
        · simp
  · simp
termination_by n.val - k.val
decreasing_by clear ho1 hf; scalar_tac

theorem check_required_loop_total (hplat : System.Platform.numBits = 64) {a : Std.U32}
    {kvs : List (Attr × Value)}
    (hv : OCorr (Mem.ofVecs st rq li wk) (.record (.mk kvs)) (toU32 a))
    (hwf : (Map.mk kvs).WellFormed) {fs : alloc.vec.Vec schema.SField}
    (hks : ∀ (y : Nat) (f : schema.SField), fs.val[y]? = some f →
      f.key.o.val + f.key.n.val ≤ bf.length ∧ ∃ g : String, vbytes bf f.key.o.val f.key.n.val = utf8 g)
    (x : Std.Usize) :
    schema.check_required_loop st rq li wk bf a fs x ⦃ _ => True ⦄ := by
  unfold schema.check_required_loop
  dsimp only
  split
  · step as ⟨f, hf⟩
    have hf' : fs.val[x.val]? = some f := by
      rw [hf]; exact List.getElem?_eq_getElem (by scalar_tac)
    obtain ⟨hkb, g, hkg⟩ := hks x.val f hf'
    split
    · unfold mem.rec_find
      step with rec_find_at_corr st rq li wk hplat bf f.key.o f.key.n core.num.U32.MAX g hv hwf
        hkb hkg as ⟨o⟩
      cases o with
      | none => simp
      | some _ =>
        simp only
        step as ⟨x1, hx1⟩
        exact check_required_loop_total hplat hv hwf hks x1
    · step as ⟨x1, hx1⟩
      exact check_required_loop_total hplat hv hwf hks x1
  · simp
termination_by fs.length - x.val
decreasing_by all_goals scalar_tac

/-- **Termination of `check_value` on held values.** With the nodes of the compiled schema
    (`hN`), `check_value` returns, with any node, on the address of a canonical value held in the
    memory it reads. -/
theorem check_value_total (hplat : System.Platform.numBits = 64) {cs : CompiledSchema}
    (hN : NodesR bf nodes cs.nodes) :
    ∀ (n : Nat) (i : Std.U32), i.val < n → ∀ (a : Std.U32) (v : Value),
    OCorr (Mem.ofVecs st rq li wk) v (toU32 a) → Canonical v →
    schema.check_value st rq li wk bf nodes a i ⦃ _ => True ⦄
  | 0, i, hi, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, a, v, hv, hc => by
    rw [schema.check_value]
    step as ⟨i1, hi1⟩
    split
    · simp
    rename_i hlt
    step as ⟨sg, hsg⟩
    step as ⟨o, ho⟩
    step as ⟨tg, htg, htg1⟩
    step as ⟨i3, hi3⟩
    have e3 : i3.val = i.val := by rw [hi3, U32.cast_Usize_val_eq]
    have hil : i.val < nodes.val.length := by
      have : ¬ (i1.val ≥ nodes.val.length) := by simpa using hlt
      rw [hi1, U32.cast_Usize_val_eq] at this; omega
    step as ⟨s1, hs1⟩
    have hs1x : nodes.val[i.val]? = some s1 := by
      rw [hs1]; simp [e3, List.getElem?_eq_getElem hil]
    subst hsg
    have htv := tag_eq st rq li wk hv (by rw [← ho]; exact htg)
    have hob : o.val < 2^30 := by rw [ho]; exact mod_lt30 a
    obtain ⟨y, -, hxy⟩ := forall₂_get hN hs1x
    cases s1 with
    | BoolAny => simp
    | BoolTrue =>
      dsimp only
      split
      · exact spec_true (read_bool_spec _ o hob)
      · simp
    | BoolFalse =>
      dsimp only
      split
      · step with read_bool_spec _ o hob as ⟨r⟩
      · simp
    | Long => simp
    | Str => simp
    | Decimal => simp
    | Datetime => simp
    | Duration => simp
    | Ip => simp
    | Entity tyk ke =>
      dsimp only
      split
      · simp
      · step with uid_key_spec hplat _ o hob as ⟨ko, kl⟩
        exact key_ok_total _ _ _ _ _ _
    | Set j =>
      dsimp only
      split
      · simp
      rename_i hts
      split
      · simp
      rename_i hji
      have htt : tg = mem.TAG_SET := UScalar.eq_of_val_eq (by simpa using hts)
      rw [htt, toU8_TAG_SET] at htv
      rcases v with ⟨_|_|_|_⟩ | ⟨⟨vs⟩⟩ | _ | ⟨_|_|_|_⟩ <;> simp only [valTag] at htv <;>
        (try (exfalso; revert htv; decide))
      step with count_spec _ o hob as ⟨c, hc'⟩
      have hcv := hv
      simp only [OCorr] at hcv
      obtain ⟨-, hbd, hcnt, -⟩ := hcv
      simp only [Mem.off, Mem.size, seg_ofVecs, toU32_toNat, toBytes_size, Mem.count] at hbd hcnt
      rw [← ho] at hbd hcnt
      have hc'' := hc' (by omega)
      have hcval : c.val = vs.length := by rw [← hcnt, ← hc'', toU32_toNat]
      have hjn : j.val < n := by scalar_tac
      have hcs : CanonicalList vs := hc.2
      exact check_set_total st rq li wk bf nodes hplat hv hcval (fun e x hx hxe =>
        check_value_total hplat hN n j hjn e x hxe (CanonicalList_iff.mp hcs x hx))
    | Record fs =>
      dsimp only
      split
      · simp
      rename_i htr
      have htt : tg = mem.TAG_REC := UScalar.eq_of_val_eq (by simpa using htr)
      rw [htt, toU8_TAG_REC] at htv
      rcases v with ⟨_|_|_|_⟩ | _ | ⟨⟨kvs⟩⟩ | ⟨_|_|_|_⟩ <;> simp only [valTag] at htv <;>
        (try (exfalso; revert htv; decide))
      cases y <;> simp only [NodeR] at hxy
      rename_i fs'
      step with count_spec _ o hob as ⟨c, hc'⟩
      have hcv := hv
      simp only [OCorr] at hcv
      obtain ⟨-, hbd, hcnt, -, hflds⟩ := hcv
      obtain ⟨hlr, hfl1⟩ := OFields_iff.mp hflds
      simp only [Mem.off, Mem.size, seg_ofVecs, toU32_toNat, toBytes_size, Mem.count] at hbd hcnt
      rw [← ho] at hbd hcnt
      have hc'' := hc' (by omega)
      have hcval : c.val = kvs.length := by rw [← hcnt, ← hc'', toU32_toNat]
      have hwf : (Map.mk kvs).WellFormed := hc.1
      have hcf : CanonicalFields kvs := hc.2
      have hfields : schema.check_fields st rq li wk bf nodes a i fs c ⦃ _ => True ⦄ := by
        unfold schema.check_fields
        step as ⟨sg, hsg⟩
        step as ⟨o', ho'⟩
        subst hsg
        have hob' : o'.val < 2^30 := by rw [ho']; exact mod_lt30 a
        have hoo : o'.val = o.val := by rw [ho', ho]
        refine check_fields_loop_total st rq li wk bf nodes hplat hob' (by omega) 0#u32 0#usize ?_
        intro k' va c' _ hk' hva hc'i
        have hk : k' < kvs.length := by omega
        have hrf := recField_ofVecs st rq li wk a k'
        rw [← ho', ← hva] at hrf
        have hf1 := hfl1 k' hk
        rw [getElem_recFields _ _ _ (by rw [hlr]; exact hk), hrf] at hf1
        exact check_value_total hplat hN n c' (by scalar_tac) va _ hf1.2
          (CanonicalFields_iff.mp hcf _ (List.getElem_mem hk))
      step with hfields as ⟨b⟩
      split
      · refine check_required_loop_total st rq li wk bf hplat hv hwf (fun y f hf => ?_) 0#usize
        obtain ⟨g, -, hR⟩ := forall₂_get hxy hf
        exact ⟨hR.1.1, g.1, hR.1.2⟩
      · simp

theorem find_entry_loop_total (ets : alloc.vec.Vec schema.SEntry) (bf s : alloc.vec.Vec Std.U8)
    (ko kl : Std.Usize) (x : Std.Usize) :
    schema.find_entry_loop ets bf s ko kl x ⦃ _ => True ⦄ := by
  have hfl := ets.property
  unfold schema.find_entry_loop
  dsimp only
  split
  · step as ⟨s1, hs1⟩
    step with key_starts_spec' as ⟨b⟩
    split
    · simp
    · step as ⟨x1, hx1⟩
      exact find_entry_loop_total ets bf s ko kl x1
  · simp
termination_by ets.length - x.val
decreasing_by scalar_tac

theorem key_any_loop_total (bf : alloc.vec.Vec Std.U8) (nodes : alloc.vec.Vec schema.SNode)
    (is : alloc.vec.Vec Std.U32) (s : alloc.vec.Vec Std.U8) (ko kl : Std.Usize) (j : Std.Usize) :
    schema.key_any_loop bf nodes is s ko kl j ⦃ _ => True ⦄ := by
  have hfl := is.property
  unfold schema.key_any_loop
  dsimp only
  split
  · step as ⟨i1, hi1⟩
    step with key_node_total bf nodes i1 s ko kl as ⟨b⟩
    split
    · simp
    · step as ⟨j1, hj1⟩
      exact key_any_loop_total bf nodes is s ko kl j1
  · simp
termination_by is.length - j.val
decreasing_by scalar_tac

theorem ancestors_ok_loop_total {ix : index.SortedIndex} (hix : IxOK ix)
    {bf : alloc.vec.Vec Std.U8} {nodes : alloc.vec.Vec schema.SNode}
    {is : alloc.vec.Vec Std.U32} {hi : Std.Usize} (j : Std.Usize)
    (hN : ∀ j', j.val ≤ j' → j' < hi.val → anc ix j' < N ix) :
    schema.ancestors_ok_loop bf nodes ix.keys ix.starts ix.fps ix.has_data ix.attrs ix.tags
      ix.anc_start ix.ancs is hi j ⦃ _ => True ⦄ := by
  unfold schema.ancestors_ok_loop
  split
  · rename_i hlt
    have hj : j.val < hi.val := by scalar_tac
    step with Index.rd_at_spec ix.ancs j as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    have hc1 : i1.val = anc ix j.val := by
      rw [hi1, U32.cast_Usize_val_eq, ha]; rfl
    have hNj := hN j.val (le_refl _) hj
    step with index_key_ok hix (c := i1) (by omega) as ⟨ko, kl, hk1, hk2⟩
    step with key_any_loop_total bf nodes is ix.keys ko kl 0#usize as ⟨b⟩
    split
    · step as ⟨j1, hj1⟩
      exact ancestors_ok_loop_total hix j1 (fun j' h1 h2 => hN j' (by scalar_tac) h2)
    · simp
  · simp
termination_by hi.val - j.val
decreasing_by scalar_tac

theorem tags_ok_loop_total (hplat : System.Platform.numBits = 64) {cs : CompiledSchema}
    (hN : NodesR bf nodes cs.nodes) {t n : Std.U32} {a : Std.U32}
    {kvs : List (Attr × Value)}
    (hv : OCorr (Mem.ofVecs st rq li wk) (.record (.mk kvs)) (toU32 a))
    (hcf : CanonicalFields kvs) (hn : n.val = kvs.length) {o : Std.Usize}
    (ho : o.val = a.val % 2^30) (k : Std.U32) :
    schema.tags_ok_loop st rq li wk bf nodes t n (segOf st rq li wk a) o k ⦃ _ => True ⦄ := by
  have hob : o.val < 2^30 := by rw [ho]; exact mod_lt30 a
  have hcv := hv
  simp only [OCorr] at hcv
  obtain ⟨-, hbd, hcnt, -, hflds⟩ := hcv
  obtain ⟨hlr, hfl1⟩ := OFields_iff.mp hflds
  simp only [Mem.off, Mem.size, seg_ofVecs, toU32_toNat, toBytes_size, Mem.count] at hbd hcnt
  rw [← ho] at hbd hcnt
  unfold schema.tags_ok_loop
  split
  · rename_i hk
    have hk' : k.val < n.val := by scalar_tac
    step with rec_field_spec hplat _ o k hob as ⟨ka, va, hkv⟩
    obtain ⟨-, hva⟩ := hkv (by omega)
    have hkk : k.val < kvs.length := by omega
    have hrf := recField_ofVecs st rq li wk a k.val
    rw [← ho, ← hva] at hrf
    have hf1 := hfl1 k.val hkk
    rw [getElem_recFields _ _ _ (by rw [hlr]; exact hkk), hrf] at hf1
    step with check_value_total st rq li wk bf nodes hplat hN (t.val + 1) t (by omega) va _ hf1.2
      (CanonicalFields_iff.mp hcf _ (List.getElem_mem hkk)) as ⟨b⟩
    split
    · step as ⟨k1, hk1⟩
      exact tags_ok_loop_total hplat hN hv hcf hn ho k1
    · simp
  · simp
termination_by n.val - k.val
decreasing_by scalar_tac

/-- **Termination of `check_entity` on held entities.** With the kernel tables of `cs` (`hK`), on
    an entry of an index with the invariant of `check` (`IxOK`) whose attribute and tag addresses
    hold canonical records in the memory it reads, `check_entity` returns. -/
theorem check_entity_total (hplat : System.Platform.numBits = 64) {cs : CompiledSchema}
    {ks : schema.KSchema} (hK : KSR ks cs) {ix : index.SortedIndex} (hix : IxOK ix)
    {i : Std.Usize} (hi : i.val < N ix) {d : EntityData}
    {aa ta : Std.U32} (hat : ix.attrs.val.getD i.val 0#u32 = aa)
    (htg : ix.tags.val.getD i.val 0#u32 = ta)
    (hA : OCorr (Mem.ofVecs st rq li wk) (.record d.attrs) (toU32 aa))
    (hT : OCorr (Mem.ofVecs st rq li wk) (.record d.tags) (toU32 ta))
    (hca : Canonical (.record d.attrs)) (hct : Canonical (.record d.tags)) :
    schema.check_entity ks st rq li wk ix i ⦃ _ => True ⦄ := by
  have hsmall := hix.small
  have hlK := hK.2.2.length_eq
  unfold schema.check_entity
  step with index_key_ok hix (c := i) hi as ⟨ko, kl, hko, hkl⟩
  have hin : ko.val + kl.val ≤ ix.keys.length := by rw [hko, hkl]; exact hix.key_in hi
  step with Index.rd_at_spec ix.attrs i as ⟨at', hat'⟩
  rw [hat] at hat'
  subst hat'
  step with Index.rd_at_spec ix.tags i as ⟨tg, htg'⟩
  rw [htg] at htg'
  subst htg'
  step as ⟨sv, hsv⟩
  subst hsv
  step as ⟨i1, hi1⟩
  have hob1 : i1.val < 2^30 := by rw [hi1]; exact mod_lt30 _
  step with count_spec _ i1 hob1 as ⟨nt, hnt⟩
  have hnt' : nt.val = d.tags.toList.length := count_rec' st rq li wk hT hi1 hnt
  obtain ⟨o, ho, -⟩ := of_spec (find_entry_loop_total ks.ets ks.bytes ix.keys ko kl 0#usize)
  rw [show schema.find_entry ks.ets ks.bytes ix.keys ko kl = Result.ok o from ho, Std.bind_ok]
  cases o with
  | some x =>
    obtain ⟨hfe1, -⟩ := find_entry_loop_ok 0#usize ho
    obtain ⟨-, en, hen, -⟩ := hfe1 x rfl
    have hxl : x.val < ks.ets.length := (List.getElem?_eq_some_iff.mp hen).1
    simp only
    step as ⟨en', hen'⟩
    step with key_ok_total ix.keys ko kl ks.bytes en'.tyk en'.eids as ⟨b⟩
    split
    swap
    · simp
    step with check_value_total st rq li wk ks.bytes ks.nodes hplat hK.1 (en'.attrs.val + 1)
      en'.attrs (by omega) _ (.record d.attrs) hA hca as ⟨b1⟩
    split
    swap
    · simp
    have hmaxi : i.val + (1#usize).val ≤ Std.Usize.max := by scalar_tac
    have hao : schema.ancestors_ok ks.bytes ks.nodes ix i en'.ancestors ⦃ _ => True ⦄ := by
      unfold schema.ancestors_ok
      step with Index.rd_at_spec ix.anc_start i as ⟨i6, hi6⟩
      step as ⟨lo, hlo⟩
      step as ⟨i7, hi7⟩
      step with Index.rd_at_spec ix.anc_start i7 as ⟨i8, hi8⟩
      step as ⟨hi', hhi⟩
      have e7 : i7.val = i.val + 1 := by scalar_tac
      have elo : lo.val = Index.ast ix i.val := by
        rw [hlo, U32.cast_Usize_val_eq, hi6]; rfl
      have ehi : hi'.val = Index.ast ix (i.val + 1) := by
        rw [hhi, U32.cast_Usize_val_eq, hi8, e7]; rfl
      exact ancestors_ok_loop_total hix lo (fun j h1 h2 =>
        anc_run hix hi (by rw [← elo]; exact h1) (by rw [← ehi]; exact h2))
    step with hao as ⟨b2⟩
    split
    swap
    · simp
    cases hent : en'.tags with
    | none => simp
    | some t =>
      simp only
      unfold schema.tags_ok
      step as ⟨sg, hsg⟩
      subst hsg
      step as ⟨o2, ho2⟩
      obtain ⟨kvs⟩ := d.tags
      exact tags_ok_loop_total st rq li wk ks.bytes ks.nodes hplat hK.1 hT hct.2
        (by rw [hnt']; rfl) ho2 0#u32
  | none =>
    simp only
    step as ⟨sa, hsa⟩
    subst hsa
    step as ⟨i2, hi2⟩
    have hob2 : i2.val < 2^30 := by rw [hi2]; exact mod_lt30 _
    step with count_spec _ i2 hob2 as ⟨na⟩
    split
    · simp
    split
    · simp
    obtain ⟨o1, ho1, -⟩ := of_spec (WithActions.find_action_sorted_total hK hin)
    rw [ho1, Std.bind_ok]
    cases o1 with
    | none => simp
    | some x =>
      obtain ⟨act, hact, -⟩ := find_action_sorted_ok ho1 x rfl
      have hxl : x.val < ks.acts.length := (List.getElem?_eq_some_iff.mp hact).1
      simp only
      step as ⟨act', hact'⟩
      unfold schema.ancestors_are
      have hmaxi : i.val + (1#usize).val ≤ Std.Usize.max := by scalar_tac
      step with Index.rd_at_spec ix.anc_start i as ⟨i6, hi6⟩
      step as ⟨lo, hlo⟩
      step as ⟨i7, hi7⟩
      step with Index.rd_at_spec ix.anc_start i7 as ⟨i8, hi8⟩
      step as ⟨hi', hhi⟩
      have e7 : i7.val = i.val + 1 := by scalar_tac
      have elo : lo.val = Index.ast ix i.val := by
        rw [hlo, U32.cast_Usize_val_eq, hi6]; rfl
      have ehi : hi'.val = Index.ast ix (i.val + 1) := by
        rw [hhi, U32.cast_Usize_val_eq, hi8, e7]; rfl
      have hN : ∀ j', lo.val ≤ j' → j' < hi'.val → anc ix j' < N ix := fun j h1 h2 =>
        anc_run hix hi (by rw [← elo]; exact h1) (by rw [← ehi]; exact h2)
      unfold schema.ancestors_in
      step with ancestors_in_loop_total hix lo hN as ⟨b⟩
      split
      · unfold schema.ancestors_cover
        exact ancestors_cover_loop_total hix hN 0#usize
      · simp

end Value

/-! ### `action_closed` -/

section ActionClosed
open Cedarc.Schema.Thm


/-- **Soundness of `action_closed`, any segment.** Let `cs` be the compiled schema of `sch`, with
    an environment `env`, `ks` its kernel tables (`hK`), and `i` an entry of an index with the
    invariant of `check` without the order (`IxOK0`), whose key is that of `u`, whose attribute
    and tag addresses `aa`, `ta` hold the records of `d` in the memory the check reads, and whose
    ancestor run holds the ancestors of `d` (`hanc'`). If `action_closed` returns `true` on `i`,
    then `checkEntity` accepts `u` with the data that `closeActions` gives `d`. -/
theorem action_closed_sound_at {sch : Schema} {cs : CompiledSchema}
    (hcs : compileSchema sch = .ok cs) {env : TypeEnv} (henv : env ∈ sch.environments)
    {ks : schema.KSchema} (hK : KSR ks cs) {ix : index.SortedIndex} (hix : Index.IxOK0 ix)
    {st rq li wk : alloc.vec.Vec Std.U8}
    {i : Std.Usize} (hi : i.val < N ix) {u : EntityUID} {d : EntityData}
    (hku : kb ix i.val = ukb u)
    {aa ta : Std.U32} (hat : ix.attrs.val.getD i.val 0#u32 = aa)
    (htg : ix.tags.val.getD i.val 0#u32 = ta)
    (hA : OCorr (Mem.ofVecs st rq li wk) (.record d.attrs) (toU32 aa))
    (hT : OCorr (Mem.ofVecs st rq li wk) (.record d.tags) (toU32 ta))
    (hanc' : ∀ u', u' ∈ d.ancestors ↔
      ∃ j, ast ix i.val ≤ j ∧ j < ast ix (i.val + 1) ∧ kb ix (anc ix j) = ukb u')
    (hdist : ActsDistinct cs)
    (h : schema.action_closed ks st rq li wk ix i = Result.ok true) :
    checkEntity cs u (closeFn cs u d) = true := by
  have hsmall := hix.small
  have hlK := hK.2.2.length_eq
  have hTu : (utf8 (encName u.ty)).length < 2^32 := utf8_ty_lt (hku ▸ IndexBuild.kb_length_lt ix i.val)
  have hin : Index.st ix i.val + klen ix i.val ≤ ix.keys.length :=
    Index.key_in_of hix.starts_mono hix.starts_end hi
  unfold schema.action_closed at h
  obtain ⟨⟨ko, kl⟩, hkey, h1⟩ := bind_eq_ok.mp h
  clear h
  obtain ⟨hko, hkl⟩ := ok_spec (Index.key_spec ix i (by omega)) hkey
  have hreg : vbytes ix.keys ko.val kl.val = ukb u := by rw [hko, hkl, ← hku]; rfl
  have hin' : ko.val + kl.val ≤ ix.keys.length := by rw [hko, hkl]; exact hin
  obtain ⟨at', hat', h2⟩ := bind_eq_ok.mp h1
  clear h1
  have hat'' := ok_spec (Index.rd_at_spec ix.attrs i) hat'
  rw [hat] at hat''
  subst at'
  obtain ⟨tg, htg', h3⟩ := bind_eq_ok.mp h2
  clear h2
  have htg'' := ok_spec (Index.rd_at_spec ix.tags i) htg'
  rw [htg] at htg''
  subst tg
  obtain ⟨o, ho, h4⟩ := bind_eq_ok.mp h3
  clear h3
  obtain ⟨-, hfe2⟩ := find_entry_loop_ok 0#usize ho
  cases o with
  | some _ => simp at h4
  | none =>
  simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h4
  have hpq : ∀ (en : schema.SEntry) (e : Cedarc.Schema.EntityEntry), EntryR ks.bytes en e →
      (schema.key_starts ix.keys ko kl ks.bytes en.tyk = Result.ok true ↔
        (e.ety == u.ty) = true) := by
    intro en e hr
    obtain ⟨b, hb, -⟩ := key_starts_eq ix.keys ko kl ks.bytes en.tyk
    rw [hb, beq_iff_eq]
    rw [show (Result.ok b = Result.ok true) ↔ b = true by simp]
    rw [key_starts_uid hr.1 hr.2.1 hTu hin' hreg hb]
    exact eq_comm
  have hnone := find?_none_of hK.2.1 hpq (fun z hz hP => by
    have := hfe2 rfl z (ks.ets.val[z]'hz) (Nat.zero_le _) (List.getElem?_eq_getElem _)
    rw [this] at hP; simp at hP)
  obtain ⟨sa, hsa, h5⟩ := bind_eq_ok.mp h4
  have := ok_spec (seg_spec st rq li wk _) hsa; subst this
  obtain ⟨oa, hoa, h6⟩ := bind_eq_ok.mp h5
  obtain ⟨na, hna, h7⟩ := bind_eq_ok.mp h6
  have hna' : na.val = d.attrs.toList.length := count_rec st rq li wk hA hoa hna
  split at h7
  · simp at h7
  rename_i hna0
  obtain ⟨sb', hsb, h8⟩ := bind_eq_ok.mp h7
  have := ok_spec (seg_spec st rq li wk _) hsb; subst this
  obtain ⟨ot, hot, h9⟩ := bind_eq_ok.mp h8
  obtain ⟨nt, hnt, h10⟩ := bind_eq_ok.mp h9
  have hnt' : nt.val = d.tags.toList.length := count_rec st rq li wk hT hot hnt
  split at h10
  · simp at h10
  rename_i hnt0
  have hna0' : na.val = 0 := by simpa using hna0
  have hnt0' : nt.val = 0 := by simpa using hnt0
  obtain ⟨i5, hi5, h11⟩ := bind_eq_ok.mp h10
  simp only [lift, Std.bind_ok] at h11
  obtain ⟨i6, hi6, h12⟩ := bind_eq_ok.mp h11
  obtain ⟨i7, hi7, h13⟩ := bind_eq_ok.mp h12
  have hlo' := ok_spec (Index.rd_at_spec ix.anc_start i) hi5
  have hhi' := ok_spec (Index.rd_at_spec ix.anc_start i6) hi7
  have e6 : i6.val = i.val + 1 := by have := add_ok hi6; simpa using this
  obtain ⟨o1, ho1, h14⟩ := bind_eq_ok.mp h13
  cases o1 with
  | none => simp at h14
  | some x =>
  obtain ⟨act, hact, hkis⟩ := find_action_sorted_ok ho1 x rfl
  have hxl : x.val < ks.acts.val.length := (List.getElem?_eq_some_iff.mp hact).1
  have hacte : ks.acts.val[x.val] = act := (List.getElem?_eq_some_iff.mp hact).2
  have hpqa : ∀ (ka : schema.SAction) (a : Cedarc.Schema.ActionEntry), ActR ks.bytes ka a →
      (schema.key_is ix.keys ko kl ks.bytes ka.key = Result.ok true ↔ (a.uid == u) = true) := by
    intro ka a hr
    obtain ⟨b, hb, -⟩ := key_is_eq ix.keys ko kl ks.bytes ka.key
    rw [hb, beq_iff_eq]
    rw [show (Result.ok b = Result.ok true) ↔ b = true by simp]
    rw [key_is_uid hTu hr.1 hr.2.1 hin' hreg hb]
    exact eq_comm
  have huid : ∀ z (hz : z < ks.acts.val.length),
      schema.key_is ix.keys ko kl ks.bytes (ks.acts.val[z]'hz).key = Result.ok true →
      (cs.acts[z]'(by omega)).uid = u := by
    intro z hz hP
    have hr := (List.forall₂_iff_get.mp hK.2.2).2 z hz (by omega)
    simp only [List.get_eq_getElem] at hr
    simpa using (hpqa _ _ hr).mp hP
  obtain ⟨hxl', hfind, hAR'⟩ := find?_of_first hK.2.2 hpqa hxl (by rw [hacte]; exact hkis)
    (fun z hz hP => by
      have e1 := huid z (by omega) hP
      have e2 := huid x.val hxl (by rw [hacte]; exact hkis)
      have := hdist z x.val (by omega) (by omega) (e1.trans e2.symm)
      omega)
  rw [hacte] at hAR'
  obtain ⟨-, -, hAanc, -, -, -⟩ := hAR'
  have hal := hAanc.length_eq
  simp only at h14
  obtain ⟨act', hact', h15⟩ := bind_eq_ok.mp h14
  have := idx_ok hact'; rw [hact] at this; cases this
  obtain ⟨b, hb, h16⟩ := bind_eq_ok.mp h15
  split at h16
  swap
  · simp at h16
  rename_i hbt
  have hbt' : b = true := by simpa using hbt
  subst hbt'
  have hIn := ancestors_in_loop_ok _ hb
  have hCov := ancestors_cover_closed_loop_ok 0#usize h16
  -- an index ancestor whose key is that of a UID
  have hrun : ∀ j, ast ix i.val ≤ j → j < ast ix (i.val + 1) → ∀ (c ko' kl' : Std.Usize),
      c.val = (ancKey ix j).val → index.SortedIndex.key ix c = Result.ok (ko', kl') →
      vbytes ix.keys ko'.val kl'.val = kb ix (anc ix j) ∧ ko'.val + kl'.val ≤ ix.keys.length := by
    intro j hj1 hj2 c ko' kl' hc hkey'
    have hancN := (hix.ancs_ok i.val hi j hj1 hj2).1
    obtain ⟨hko', hkl'⟩ := ok_spec (Index.key_spec ix c (by rw [hc]; have : (ancKey ix j).val = anc ix j := rfl; omega)) hkey'
    refine ⟨by rw [hko', hkl', hc]; rfl, ?_⟩
    rw [hko', hkl', hc]; exact Index.key_in_of hix.starts_mono hix.starts_end hancN
  apply checkEntity_closeFn_act hcs henv hnone hfind
    (by rw [List.isEmpty_iff_length_eq_zero, ← hna', hna0'])
    (by rw [List.isEmpty_iff_length_eq_zero, ← hnt', hnt0'])
  · -- each ancestor of `d` is a schema ancestor of the action
    intro w hw
    obtain ⟨j, hj1, hj2, hjk⟩ := (hanc' w).mp hw
    obtain ⟨c, ko', kl', hc, hkey', hkin⟩ := hIn j
      (by rw [U32.cast_Usize_val_eq, hlo']; exact hj1)
      (by rw [U32.cast_Usize_val_eq, hhi', e6]; exact hj2)
    obtain ⟨hvb, -⟩ := hrun j hj1 hj2 c ko' kl' hc hkey'
    have hreg' : vbytes ix.keys ko'.val kl'.val = ukb w := hvb.trans hjk
    have hTw : (utf8 (encName w.ty)).length < 2^32 :=
      utf8_ty_lt (hjk ▸ IndexBuild.kb_length_lt ix _)
    obtain ⟨q, -, hq, -, -, hqb⟩ := key_in_loop_ok 0#usize hkin
    have hq' : q < act.ancestors.val.length := hq
    have hrq := (List.forall₂_iff_get.mp hAanc).2 q hq' (by omega)
    simp only [List.get_eq_getElem] at hrq
    have hwq : w = (cs.acts[x.val]'hxl').ancestors[q]'(by omega) :=
      uid_of_key hTw hrq.2 (by rw [← hreg', hqb, hrq.1.2])
    rw [hwq]; exact List.getElem_mem _
  · -- each schema ancestor of the action is an ancestor of `d` or a schema ancestor of one
    intro w hw
    obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.mp hw
    have hrq := (List.forall₂_iff_get.mp hAanc).2 q (by omega) hq
    simp only [List.get_eq_getElem, hqe] at hrq
    rcases hCov q (act.ancestors.val[q]'(by omega)) (Nat.zero_le _)
        (List.getElem?_eq_getElem _) with hha | hph
    · left
      obtain ⟨j, hj1, hj2, c, ko', kl', hc, hkey', hkis'⟩ := has_ancestor_loop_ok _ hha
      rw [U32.cast_Usize_val_eq, hlo'] at hj1
      rw [U32.cast_Usize_val_eq, hhi', e6] at hj2
      obtain ⟨hvb, -⟩ := hrun j hj1 hj2 c ko' kl' hc hkey'
      obtain ⟨-, -, hkb⟩ := key_is_ok hkis'
      exact (hanc' w).mpr ⟨j, hj1, hj2, hvb.symm.trans (hkb.trans hrq.1.2)⟩
    · right
      obtain ⟨j, hj1, hj2, c, ko', kl', hc, hkey', hah⟩ := parent_has_loop_ok _ hph
      rw [U32.cast_Usize_val_eq, hlo'] at hj1
      rw [U32.cast_Usize_val_eq, hhi', e6] at hj2
      obtain ⟨hvb, hin2⟩ := hrun j hj1 hj2 c ko' kl' hc hkey'
      obtain ⟨y, acty, hfy, hacty, hkin⟩ := action_has_ok hah
      obtain ⟨acty', hacty', hkisy⟩ := find_action_sorted_ok hfy y rfl
      rw [hacty] at hacty'; cases hacty'
      have hyl : y.val < ks.acts.val.length := (List.getElem?_eq_some_iff.mp hacty).1
      have hyle : ks.acts.val[y.val] = acty := (List.getElem?_eq_some_iff.mp hacty).2
      have hRy := (List.forall₂_iff_get.mp hK.2.2).2 y.val hyl (by omega)
      simp only [List.get_eq_getElem, hyle] at hRy
      obtain ⟨hTy, hSy, hAy, -, -, -⟩ := hRy
      obtain ⟨-, -, hkb⟩ := key_is_ok hkisy
      -- the parent is the action at position `y`
      have hpk : kb ix (anc ix j) = ukb (cs.acts[y.val]'(by omega)).uid := by
        rw [← hvb, hkb, hSy.2]
      have hpmem : (cs.acts[y.val]'(by omega)).uid ∈ d.ancestors :=
        (hanc' _).mpr ⟨j, hj1, hj2, hpk⟩
      refine ⟨_, hpmem, ?_⟩
      rw [closeAnc_of_find? (WithActions.acts_find_at hdist (by omega))]
      obtain ⟨q', -, hq', -, -, hqb'⟩ := key_in_loop_ok 0#usize hkin
      have hal' := hAy.length_eq
      have hq'' : q' < acty.ancestors.val.length := hq'
      have hrq' := (List.forall₂_iff_get.mp hAy).2 q' hq'' (by omega)
      simp only [List.get_eq_getElem] at hrq'
      have hwq : w = (cs.acts[y.val]'(by omega)).ancestors[q']'(by omega) :=
        uid_of_key hrq.2 hrq'.2 (by rw [← hrq.1.2, ← hrq'.1.2]; exact hqb')
      rw [hwq]; exact List.getElem_mem _

/-- **Completeness of `action_closed`, any segment.** Let `ks` be the kernel tables of `cs`
    (`hK`), in the order `cedarc` writes (`hO`), with distinct action UIDs (`hdist`), and `i` an
    entry of an index with the invariant of `check` (`IxOK`), whose key is that of `u`, whose
    attribute and tag addresses hold the records of `d`, whose ancestor run holds the ancestors
    of `d` (`hanc'`) and has the key of a UID at each position (`hrun`). Let the type of `u` be no
    entity type of `cs` (`hx`) and `u` be the action `a` of `cs` (`ha`). If `d` has no attributes
    and no tags, every ancestor of `d` is a schema ancestor of `u` (`hin`), and every schema
    ancestor of `u` is an ancestor of `d` or a schema ancestor of one (`hcov`), then
    `action_closed` returns `true` on `i`. -/
theorem action_closed_true {cs : CompiledSchema} {ks : schema.KSchema} (hK : KSR ks cs)
    (hO : OrderR ks cs) (hdist : ActsDistinct cs) {ix : index.SortedIndex} (hix : IxOK ix)
    {st rq li wk : alloc.vec.Vec Std.U8}
    {i : Std.Usize} (hi : i.val < N ix) {u : EntityUID} {d : EntityData}
    (hku : kb ix i.val = ukb u)
    {aa ta : Std.U32} (hat : ix.attrs.val.getD i.val 0#u32 = aa)
    (htg : ix.tags.val.getD i.val 0#u32 = ta)
    (hA : OCorr (Mem.ofVecs st rq li wk) (.record d.attrs) (toU32 aa))
    (hT : OCorr (Mem.ofVecs st rq li wk) (.record d.tags) (toU32 ta))
    (hanc' : ∀ u', u' ∈ d.ancestors ↔
      ∃ j, ast ix i.val ≤ j ∧ j < ast ix (i.val + 1) ∧ kb ix (anc ix j) = ukb u')
    (hrun : ∀ j, ast ix i.val ≤ j → j < ast ix (i.val + 1) → ∃ u', kb ix (anc ix j) = ukb u')
    {a : ActionEntry} (hx : cs.ets.find? (·.ety == u.ty) = none)
    (ha : cs.acts.find? (·.uid == u) = some a)
    (hattrs : d.attrs.toList.isEmpty = true) (htags : d.tags.toList.isEmpty = true)
    (hin : ∀ w ∈ d.ancestors, w ∈ a.ancestors)
    (hcov : ∀ k ∈ a.ancestors, k ∈ d.ancestors ∨ ∃ p ∈ d.ancestors, k ∈ closeAnc cs p) :
    schema.action_closed ks st rq li wk ix i ⦃ r => r = true ⦄ := by
  have hsmall := hix.small
  have hlK := hK.2.2.length_eq
  have hTu : (utf8 (encName u.ty)).length < 2^32 :=
    utf8_ty_lt (hku ▸ IndexBuild.kb_length_lt ix i.val)
  unfold schema.action_closed
  step with index_key_ok hix (c := i) hi as ⟨ko, kl, hko, hkl⟩
  have hKA : KeyAt ix.keys ko kl u := keyAt_of_kb hix hi hku hko hkl
  step with Index.rd_at_spec ix.attrs i as ⟨at', hat'⟩
  rw [hat] at hat'
  subst hat'
  step with Index.rd_at_spec ix.tags i as ⟨tg, htg'⟩
  rw [htg] at htg'
  subst htg'
  have hpq : ∀ (en : schema.SEntry) (e : Cedarc.Schema.EntityEntry), EntryR ks.bytes en e →
      (schema.key_starts ix.keys ko kl ks.bytes en.tyk = Result.ok true ↔
        (e.ety == u.ty) = true) := by
    intro en e hr
    obtain ⟨b, hb, -⟩ := key_starts_eq ix.keys ko kl ks.bytes en.tyk
    rw [hb, beq_iff_eq]
    rw [show (Result.ok b = Result.ok true) ↔ b = true by simp]
    rw [key_starts_uid hr.1 hr.2.1 hTu hKA.1 hKA.2 hb]
    exact eq_comm
  have hall : ∀ z (e' : schema.SEntry), (0#usize).val ≤ z → ks.ets.val[z]? = some e' →
      schema.key_starts ix.keys ko kl ks.bytes e'.tyk = Result.ok false := by
    intro z e' _ he'
    have hz : z < ks.ets.val.length := (List.getElem?_eq_some_iff.mp he').1
    have hnp := find?_none (P := fun en : schema.SEntry =>
      schema.key_starts ix.keys ko kl ks.bytes en.tyk = Result.ok true) hK.2.1 hpq hx z hz
    have he'e : ks.ets.val[z] = e' := (List.getElem?_eq_some_iff.mp he').2
    rcases key_starts_cases ix.keys ko kl ks.bytes e'.tyk with h1 | h1
    · exfalso; apply hnp; rw [he'e]; exact h1
    · exact h1
  step with find_entry_loop_none (bf := ks.bytes) 0#usize hall as ⟨o, ho⟩
  subst ho
  simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  step as ⟨v1, hv1⟩
  subst hv1
  step as ⟨i2, hi2⟩
  have hob2 : i2.val < 2^30 := by rw [hi2]; exact mod_lt30 _
  step with count_spec _ i2 hob2 as ⟨i3, hi3⟩
  have hna : i3.val = d.attrs.toList.length := count_rec' st rq li wk hA hi2 hi3
  have hna0 : i3 = 0#u32 := UScalar.eq_of_val_eq (by rw [hna]; simpa using hattrs)
  simp only [hna0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨v2, hv2⟩
  subst hv2
  step as ⟨i4, hi4⟩
  have hob4 : i4.val < 2^30 := by rw [hi4]; exact mod_lt30 _
  step with count_spec _ i4 hob4 as ⟨i5, hi5⟩
  have hnt : i5.val = d.tags.toList.length := count_rec' st rq li wk hT hi4 hi5
  have hnt0 : i5 = 0#u32 := UScalar.eq_of_val_eq (by rw [hnt]; simpa using htags)
  simp only [hnt0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hmaxi : i.val + (1#usize).val ≤ Std.Usize.max := by scalar_tac
  step with Index.rd_at_spec ix.anc_start i as ⟨i6, hi6⟩
  step as ⟨lo, hlo⟩
  step as ⟨i7, hi7⟩
  step with Index.rd_at_spec ix.anc_start i7 as ⟨i8, hi8⟩
  step as ⟨hi', hhi⟩
  have e7 : i7.val = i.val + 1 := by scalar_tac
  have elo : lo.val = Index.ast ix i.val := by
    rw [hlo, U32.cast_Usize_val_eq, hi6]; rfl
  have ehi : hi'.val = Index.ast ix (i.val + 1) := by
    rw [hhi, U32.cast_Usize_val_eq, hi8, e7]; rfl
  have hN : ∀ j', lo.val ≤ j' → j' < hi'.val → anc ix j' < N ix := fun j h1 h2 =>
    anc_run hix hi (by rw [← elo]; exact h1) (by rw [← ehi]; exact h2)
  have hpqa : ∀ (ka : schema.SAction) (a : Cedarc.Schema.ActionEntry), ActR ks.bytes ka a →
      (schema.key_is ix.keys ko kl ks.bytes ka.key = Result.ok true ↔ (a.uid == u) = true) := by
    intro ka a hr
    obtain ⟨b, hb, -⟩ := key_is_eq ix.keys ko kl ks.bytes ka.key
    rw [hb, beq_iff_eq]
    rw [show (Result.ok b = Result.ok true) ↔ b = true by simp]
    rw [key_is_uid hTu hr.1 hr.2.1 hKA.1 hKA.2 hb]
    exact eq_comm
  obtain ⟨x, hx', hPx, hbefx, hx'', hxe, hRx⟩ :=
    find?_first (P := fun ka : schema.SAction =>
      schema.key_is ix.keys ko kl ks.bytes ka.key = Result.ok true) hK.2.2 hpqa ha
  have hau : a.uid = u := by simpa using List.find?_some ha
  have hkx : ukb (cs.acts[x]'hx'').uid = vbytes ix.keys ko.val kl.val := by
    rw [hxe, hau]; exact hKA.2.symm
  step with find_action_sorted_true hK hO hdist hKA.1 hx'' hkx as ⟨o1, x', ho1, hx'v⟩
  subst ho1
  simp only
  have hxl : x'.val < ks.acts.length := by rw [hx'v]; exact hx'
  step as ⟨act, hact'⟩
  have hact'' : act = ks.acts.val[x]'hx' := by rw [hact']; simp only [hx'v]
  rw [hxe] at hRx
  rw [← hact''] at hRx
  obtain ⟨-, -, hAanc, -, -, -⟩ := hRx
  have hal := hAanc.length_eq
  unfold schema.ancestors_in
  step with ancestors_in_loop_true hix lo hN (fun j h1 h2 ko' kl' hk1 hk2 => by
    have h1' : Index.ast ix i.val ≤ j := by rw [← elo]; exact h1
    have h2' : j < Index.ast ix (i.val + 1) := by rw [← ehi]; exact h2
    obtain ⟨ua, hua⟩ := hrun j h1' h2'
    have hmem : ua ∈ d.ancestors := (hanc' ua).mpr ⟨j, h1', h2', hua⟩
    obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.mp (hin ua hmem)
    have hrq := (List.forall₂_iff_get.mp hAanc).2 q (by omega) hq
    simp only [List.get_eq_getElem, hqe] at hrq
    have hKI : KeyIs ix.keys ko' kl' ks.bytes (act.ancestors.val[q]'(by omega)) :=
      keyIs_of_keyAt (keyAt_of_kb hix (anc_run hix hi h1' h2') hua hk1 hk2) hrq.1
    exact key_in_loop_true 0#usize q (by simp) (by show q < act.ancestors.val.length; omega) hKI)
    as ⟨b, hb⟩
  split
  swap
  · rename_i hbf; exact absurd hb hbf
  unfold schema.ancestors_cover_closed
  refine ancestors_cover_closed_loop_true 0#usize (fun x' k _ hk => ?_)
  have hxl' : x' < act.ancestors.val.length := (List.getElem?_eq_some_iff.mp hk).1
  have hke : act.ancestors.val[x'] = k := (List.getElem?_eq_some_iff.mp hk).2
  have hrq := (List.forall₂_iff_get.mp hAanc).2 x' hxl' (by omega)
  simp only [List.get_eq_getElem, hke] at hrq
  have hwa : (a.ancestors[x']'(by omega)) ∈ a.ancestors := List.getElem_mem _
  have hcx := hcov _ hwa
  rcases hcx with hwd | ⟨p, hp, hwp⟩
  · left
    obtain ⟨j, h1, h2, hj⟩ := (hanc' _).mp hwd
    refine has_ancestor_loop_true hix lo hN j (by rw [elo]; exact h1) (by rw [ehi]; exact h2) ?_
    intro ko' kl' hk1 hk2
    have hKA' := keyAt_of_kb hix (anc_run hix hi h1 h2) hj hk1 hk2
    obtain ⟨b, hb, hP⟩ := key_is_eq ix.keys ko' kl' ks.bytes k
    rw [hb]; simp only [WP.spec_ok]
    exact hP.mpr (keyIs_of_keyAt hKA' hrq.1)
  · right
    refine ⟨has_ancestor_loop_total hix lo hN, ?_⟩
    obtain ⟨j, h1, h2, hj⟩ := (hanc' _).mp hp
    cases hfp : cs.acts.find? (·.uid == p) with
    | none => simp [closeAnc, hfp] at hwp
    | some c =>
    rw [closeAnc_of_find? hfp] at hwp
    obtain ⟨py, hpy, hpye⟩ := List.mem_iff_getElem.mp (find?_mem hfp)
    have hcp : c.uid = p := by simpa using List.find?_some hfp
    refine parent_has_loop_true hK hix lo hN j (by rw [elo]; exact h1) (by rw [ehi]; exact h2) ?_
    intro ko' kl' hk1 hk2
    have hKA' := keyAt_of_kb hix (anc_run hix hi h1 h2) hj hk1 hk2
    exact action_has_true hK hO hdist hKA'.1 hpy (by rw [hpye, hcp]; exact hKA'.2.symm)
      (by rw [hpye]; exact hwp) hrq.1

/-- `action_closed` returns on every entry of an index with the invariant of `check`. -/
theorem action_closed_total {cs : CompiledSchema} {ks : schema.KSchema} (hK : KSR ks cs)
    {ix : index.SortedIndex} (hix : IxOK ix) (st rq li wk : alloc.vec.Vec Std.U8)
    {i : Std.Usize} (hi : i.val < N ix) :
    schema.action_closed ks st rq li wk ix i ⦃ _ => True ⦄ := by
  have hsmall := hix.small
  have hlK := hK.2.2.length_eq
  unfold schema.action_closed
  step with index_key_ok hix (c := i) hi as ⟨ko, kl, hko, hkl⟩
  have hin : ko.val + kl.val ≤ ix.keys.length := by rw [hko, hkl]; exact hix.key_in hi
  step with Index.rd_at_spec ix.attrs i as ⟨at', hat'⟩
  step with Index.rd_at_spec ix.tags i as ⟨tg, htg'⟩
  step with find_entry_loop_total ks.ets ks.bytes ix.keys ko kl 0#usize as ⟨o⟩
  cases o with
  | some _ => simp
  | none =>
  simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  step as ⟨v1, hv1⟩
  step as ⟨i2, hi2⟩
  have hob2 : i2.val < 2^30 := by rw [hi2]; exact mod_lt30 _
  step with count_spec _ i2 hob2 as ⟨i3⟩
  split
  · simp
  step as ⟨v2, hv2⟩
  step as ⟨i4, hi4⟩
  have hob4 : i4.val < 2^30 := by rw [hi4]; exact mod_lt30 _
  step with count_spec _ i4 hob4 as ⟨i5⟩
  split
  · simp
  have hmaxi : i.val + (1#usize).val ≤ Std.Usize.max := by scalar_tac
  step with Index.rd_at_spec ix.anc_start i as ⟨i6, hi6⟩
  step as ⟨lo, hlo⟩
  step as ⟨i7, hi7⟩
  step with Index.rd_at_spec ix.anc_start i7 as ⟨i8, hi8⟩
  step as ⟨hi', hhi⟩
  have e7 : i7.val = i.val + 1 := by scalar_tac
  have elo : lo.val = Index.ast ix i.val := by
    rw [hlo, U32.cast_Usize_val_eq, hi6]; rfl
  have ehi : hi'.val = Index.ast ix (i.val + 1) := by
    rw [hhi, U32.cast_Usize_val_eq, hi8, e7]; rfl
  have hN : ∀ j', lo.val ≤ j' → j' < hi'.val → anc ix j' < N ix := fun j h1 h2 =>
    anc_run hix hi (by rw [← elo]; exact h1) (by rw [← ehi]; exact h2)
  obtain ⟨o1, ho1, -⟩ := of_spec (WithActions.find_action_sorted_total hK hin)
  rw [ho1, Std.bind_ok]
  cases o1 with
  | none => simp
  | some x =>
    obtain ⟨act, hact, -⟩ := find_action_sorted_ok ho1 x rfl
    have hxl : x.val < ks.acts.length := (List.getElem?_eq_some_iff.mp hact).1
    simp only
    step as ⟨act', hact'⟩
    unfold schema.ancestors_in
    step with ancestors_in_loop_total hix lo hN as ⟨b⟩
    split
    · exact ancestors_cover_closed_loop_total hK hix hN 0#usize
    · simp

end ActionClosed

/-! ### The closed check of one entity and of the store -/

section Closed
open Cedarc.Schema.Thm

/-- `closeActions` keeps an entity that `checkEntity` accepts accepted: the schema ancestors of
    the ancestors of an action entity accepted by `checkEntity` are among its own (`act_anc_trans`),
    and an entity of an entity type is not an action. -/
theorem checkEntity_closeFn {sch : Schema} {cs : CompiledSchema}
    (hcs : compileSchema sch = .ok cs) {env : TypeEnv} (henv : env ∈ sch.environments)
    {u : EntityUID} {d : EntityData} (h : checkEntity cs u d = true) :
    checkEntity cs u (closeFn cs u d) = true := by
  cases hx : cs.ets.find? (·.ety == u.ty) with
  | some e =>
    have hany : cs.acts.any (·.uid == u) = false := by
      rw [List.any_eq_false]
      intro b hb hbu
      have hbu' : b.uid = u := by simpa using hbu
      have hety : e.ety = u.ty := by simpa using List.find?_some hx
      exact act_no_ets hcs henv hb (find?_mem hx) (by rw [hety, hbu'])
    rw [closeFn_off hany]; exact h
  | none =>
    obtain ⟨hae, hte, a, ha, htl⟩ := check_act h hx
    apply checkEntity_closeFn_act hcs henv hx ha (by rw [hae]; rfl) (by rw [hte]; rfl)
    · intro w hw
      rw [← htl]; exact (Set.mem_elts_iff_mem_set _ _).mpr hw
    · intro k hk
      left; rw [← htl] at hk; exact (Set.mem_elts_iff_mem_set _ _).mp hk

/-- The facts that the index semantics and the packed store give about the entry `i` of the
    entity `u`: its records are held at its addresses in any memory whose store segment is `st`,
    and its ancestor run holds its ancestors. -/
theorem entry_facts {ix : index.SortedIndex} {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} (hS : IndexSem ix es ds addrs)
    {st : alloc.vec.Vec Std.U8} (hE : List.Forall₂ (Pack.EntAt 0 (toBytes st)) addrs ds)
    {i : Nat} (hi : i < N ix) (hd : hasData ix i = true) {u : EntityUID}
    {d : EntityData} (hku : kb ix i = ukb u) (hf : es.find? u = some d)
    (hcan : Canonical (.record d.attrs) ∧ Canonical (.record d.tags)) :
    (∀ rq li wk : alloc.vec.Vec Std.U8,
      OCorr (Mem.ofVecs st rq li wk) (.record d.attrs) (toU32 (ix.attrs.val.getD i 0#u32)) ∧
      OCorr (Mem.ofVecs st rq li wk) (.record d.tags) (toU32 (ix.tags.val.getD i 0#u32))) ∧
    Canonical (.record d.attrs) ∧ Canonical (.record d.tags) ∧
    ∀ u', u' ∈ d.ancestors ↔
      ∃ j, ast ix i ≤ j ∧ j < ast ix (i + 1) ∧ kb ix (anc ix j) = ukb u' := by
  obtain ⟨k, hk, hk', hfk, hat, htg, hanc'⟩ := hS.sound i hi hd u hku
  have hdk : ds[k] = d := by rw [hf] at hfk; exact (Option.some.inj hfk).symm
  have hEk := Forall₂.getElem' hE k hk' hk
  rw [hdk] at hEk
  obtain ⟨hca, hct⟩ := hcan
  refine ⟨fun rq li wk => ⟨?_, ?_⟩, hca, hct, by rw [← hdk]; exact hanc'⟩
  · have := held (rq := rq) (li := li) (wk := wk) hEk.1
    rwa [erase_of_canonical _ hca, ← hat] at this
  · have := held (rq := rq) (li := li) (wk := wk) hEk.2
    rwa [erase_of_canonical _ hct, ← htg] at this

/-- **Soundness of the closed check of one entity, with canonical records of that entity.** As
    `check_entity_closed_sound`, with the canonicity of the records of `d` (`hcan`) in place of
    that of every entity of `es`. -/
theorem check_entity_closed_sound_of_canonical (hplat : System.Platform.numBits = 64)
    {sch : Schema} {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs) {env : TypeEnv}
    (henv : env ∈ sch.environments) {ks : schema.KSchema} (hK : KSR ks cs)
    {ix : index.SortedIndex} (hix : IxOK ix) {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} (hS : IndexSem ix es ds addrs)
    {st : alloc.vec.Vec Std.U8} (hE : List.Forall₂ (Pack.EntAt 0 (toBytes st)) addrs ds)
    {i : Std.Usize} (hi : i.val < N ix) (hd : hasData ix i.val = true) {u : EntityUID}
    {d : EntityData} (hku : kb ix i.val = ukb u) (hf : es.find? u = some d)
    (hcan : Canonical (.record d.attrs) ∧ Canonical (.record d.tags))
    (hancwf : d.ancestors.WellFormed)
    (h : schema.check_entity_closed ks st ix i = Result.ok true) :
    checkEntity cs u (closeFn cs u d) = true := by
  have hdist := acts_distinct_env hcs henv
  obtain ⟨hR, hca, hct, hanc'⟩ := entry_facts hS hE hi hd hku hf hcan
  obtain ⟨hA, hT⟩ := hR (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
    (alloc.vec.Vec.new Std.U8)
  unfold schema.check_entity_closed at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok.mp h
  split at h1
  · rename_i hbt
    have hbt' : b = true := by simpa using hbt
    subst hbt'
    exact checkEntity_closeFn hcs henv (check_entity_sound_at hplat hcs hK hix.ixOK0 hi hku hancwf
      ⟨hca, hct⟩ rfl rfl hA hT hanc' hdist hb)
  · exact action_closed_sound_at hcs henv hK hix.ixOK0 hi hku rfl rfl hA hT hanc' hdist h1

/-- **Soundness of the closed check of one entity.** Let `cs` be the compiled schema of `sch`,
    with an environment `env`, and `ks` its kernel tables (`hK`). Let `ix` be an index with the
    invariant of `check` (`hix`) that holds the entities `es` (`hS`), whose records are packed in
    the store segment `st` (`hE`) and are canonical (`hcan`). Let `i` be an entry with data whose
    key is that of `u`, with `es.find? u = some d` and a well-formed ancestor set of `d`
    (`hancwf`). If `check_entity_closed` returns `true` on `i`, then `checkEntity` accepts `u`
    with the data that `closeActions` gives `d`. -/
theorem check_entity_closed_sound (hplat : System.Platform.numBits = 64) {sch : Schema}
    {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs) {env : TypeEnv}
    (henv : env ∈ sch.environments) {ks : schema.KSchema} (hK : KSR ks cs)
    {ix : index.SortedIndex} (hix : IxOK ix) {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} (hS : IndexSem ix es ds addrs)
    {st : alloc.vec.Vec Std.U8} (hE : List.Forall₂ (Pack.EntAt 0 (toBytes st)) addrs ds)
    (hcan : Cedarc.Compiler.EsCanonical es)
    {i : Std.Usize} (hi : i.val < N ix) (hd : hasData ix i.val = true) {u : EntityUID}
    {d : EntityData} (hku : kb ix i.val = ukb u) (hf : es.find? u = some d)
    (hancwf : d.ancestors.WellFormed)
    (h : schema.check_entity_closed ks st ix i = Result.ok true) :
    checkEntity cs u (closeFn cs u d) = true :=
  check_entity_closed_sound_of_canonical hplat hcs henv hK hix hS hE hi hd hku hf (hcan u d hf)
    hancwf h

/-- **Completeness of the closed check of one entity.** With the hypotheses of
    `check_entity_closed_sound`, `KeysUid ix` in place of the well-formedness of the ancestors of
    `d`, and the order of the actions that `cedarc` writes (`hO`): if `checkEntity` accepts `u`
    with the data that `closeActions` gives `d`, then `check_entity_closed` returns `true` on
    `i`. -/
theorem check_entity_closed_complete (hplat : System.Platform.numBits = 64) {sch : Schema}
    {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs) {env : TypeEnv}
    (henv : env ∈ sch.environments) {ks : schema.KSchema} (hK : KSR ks cs)
    (hO : OrderR ks cs)
    {ix : index.SortedIndex} (hix : IxOK ix) {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} (hS : IndexSem ix es ds addrs)
    {st : alloc.vec.Vec Std.U8} (hE : List.Forall₂ (Pack.EntAt 0 (toBytes st)) addrs ds)
    (hcan : Cedarc.Compiler.EsCanonical es) (hkeys : KeysUid ix)
    {i : Std.Usize} (hi : i.val < N ix) (hd : hasData ix i.val = true) {u : EntityUID}
    {d : EntityData} (hku : kb ix i.val = ukb u) (hf : es.find? u = some d)
    (h : checkEntity cs u (closeFn cs u d) = true) :
    schema.check_entity_closed ks st ix i ⦃ r => r = true ⦄ := by
  have hdist := acts_distinct_env hcs henv
  obtain ⟨hR, hca, hct, hanc'⟩ := entry_facts hS hE hi hd hku hf (hcan u d hf)
  obtain ⟨hA, hT⟩ := hR (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
    (alloc.vec.Vec.new Std.U8)
  unfold schema.check_entity_closed
  cases hx : cs.ets.find? (·.ety == u.ty) with
  | some e =>
    have hany : cs.acts.any (·.uid == u) = false := by
      rw [List.any_eq_false]
      intro b hb hbu
      have hbu' : b.uid = u := by simpa using hbu
      have hety : e.ety = u.ty := by simpa using List.find?_some hx
      exact act_no_ets hcs henv hb (find?_mem hx) (by rw [hety, hbu'])
    rw [closeFn_off hany] at h
    step with check_entity_complete st (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
      (alloc.vec.Vec.new Std.U8) hplat hcs hK hix hS hE hcan hkeys hi hd hku hf hO hdist h
      as ⟨b, hb⟩
    split
    · simp
    · rename_i hbf; exact absurd hb hbf
  | none =>
    obtain ⟨a, ha, hattrs, htags, hin, hcov⟩ := closeFn_act_of_checkEntity hx h
    step with check_entity_total st (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
      (alloc.vec.Vec.new Std.U8) hplat hK hix hi rfl rfl hA hT hca hct as ⟨b⟩
    split
    · simp
    · exact action_closed_true hK hO hdist hix hi hku rfl rfl hA hT hanc'
        ((hkeys i.val hi hd).2) hx ha hattrs htags hin hcov

/-- `check_entity_closed` returns on an entry of an index with the invariant of `check` whose
    attribute and tag addresses hold canonical records in the store segment `st`. -/
theorem check_entity_closed_total (hplat : System.Platform.numBits = 64) {cs : CompiledSchema}
    {ks : schema.KSchema} (hK : KSR ks cs) {ix : index.SortedIndex} (hix : IxOK ix)
    {st : alloc.vec.Vec Std.U8} {i : Std.Usize} (hi : i.val < N ix) {d : EntityData}
    (hR : ∀ rq li wk : alloc.vec.Vec Std.U8,
      OCorr (Mem.ofVecs st rq li wk) (.record d.attrs) (toU32 (ix.attrs.val.getD i.val 0#u32)) ∧
      OCorr (Mem.ofVecs st rq li wk) (.record d.tags) (toU32 (ix.tags.val.getD i.val 0#u32)))
    (hca : Canonical (.record d.attrs)) (hct : Canonical (.record d.tags)) :
    schema.check_entity_closed ks st ix i ⦃ _ => True ⦄ := by
  obtain ⟨hA, hT⟩ := hR (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
    (alloc.vec.Vec.new Std.U8)
  unfold schema.check_entity_closed
  step with check_entity_total st (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
    (alloc.vec.Vec.new Std.U8) hplat hK hix hi rfl rfl hA hT hca hct as ⟨b⟩
  split
  · simp
  · exact action_closed_total hK hix _ _ _ _ hi

/-- **Soundness of the closed store check.** Let `cs` be the compiled schema of `sch`, with an
    environment `env`, and `ks` its kernel tables (`hK`). Let `ix` be an index with the invariant
    of `check` (`hix`) that holds the well-formed entities `es` (`hS`, `hwf`), with well-formed
    ancestor sets (`hanc`), whose records are packed in the store segment `st` (`hE`) and are
    canonical (`hcan`). If `check_entities_closed` returns `true`, then `checkEntities` accepts
    `addActions cs es`. -/
theorem check_entities_closed_sound (hplat : System.Platform.numBits = 64) {sch : Schema}
    {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs) {ks : schema.KSchema} (hK : KSR ks cs)
    {ix : index.SortedIndex} (hix : IxOK ix) {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} (hS : IndexSem ix es ds addrs)
    {st : alloc.vec.Vec Std.U8} (hE : List.Forall₂ (Pack.EntAt 0 (toBytes st)) addrs ds)
    (hcan : Cedarc.Compiler.EsCanonical es) (hwf : Map.WellFormed es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed)
    {env : TypeEnv} (henv : env ∈ sch.environments)
    (h : schema.check_entities_closed ks st ix = Result.ok true) :
    Cedarc.Schema.checkEntities cs (Cedarc.Schema.addActions cs es) = true := by
  unfold schema.check_entities_closed schema.entries_closed_ok at h
  have hEnt := entries_closed_ok_loop_ok 0#usize h
  have hsmall := hix.small
  have hwfc := closeActions_wf cs hwf
  apply checkEntities_insertActions hcs henv hwfc
  rintro ⟨u, d'⟩ hm
  have hfc : (closeActions cs es).find? u = some d' := (Map.in_list_iff_find?_some hwfc).mp hm
  rw [closeActions_find?] at hfc
  cases hf : es.find? u with
  | none => rw [hf] at hfc; cases hfc
  | some d =>
  rw [hf] at hfc
  simp only [Option.map_some, Option.some.injEq] at hfc
  subst hfc
  obtain ⟨i, hi, hki, hdi⟩ := hS.complete u d hf
  have hib : i < 2^UScalarTy.Usize.numBits := by
    simp only [UScalarTy.numBits, hplat]; omega
  let iu : Std.Usize := UScalar.ofNatCore i hib
  have hiu : iu.val = i := UScalar.ofNatCore_val_eq hib
  have hce := hEnt iu (Nat.zero_le _) (by rw [hiu]; simp [N] at hi ⊢; exact hi)
    (by rw [hiu]; exact hdi)
  exact check_entity_closed_sound hplat hcs henv hK hix hS hE hcan (by rw [hiu]; exact hi)
    (by rw [hiu]; exact hdi) (by rw [hiu]; exact hki) hf (hanc u d hf) hce

/-- **Completeness of the closed store check.** With the hypotheses of
    `check_entities_closed_sound` without the well-formedness of the ancestor sets, the key of
    every entry with data and of every entry of its ancestor run being the key of a UID
    (`hkeys`), and the order of the actions that `cedarc` writes (`hO`): if `checkEntities`
    accepts `addActions cs es`, then `check_entities_closed` returns `true`. -/
theorem check_entities_closed_complete (hplat : System.Platform.numBits = 64) {sch : Schema}
    {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs) {ks : schema.KSchema} (hK : KSR ks cs)
    (hO : OrderR ks cs) {env : TypeEnv} (henv : env ∈ sch.environments)
    {ix : index.SortedIndex} (hix : IxOK ix) {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} (hS : IndexSem ix es ds addrs)
    {st : alloc.vec.Vec Std.U8} (hE : List.Forall₂ (Pack.EntAt 0 (toBytes st)) addrs ds)
    (hcan : Cedarc.Compiler.EsCanonical es) (hwf : Map.WellFormed es)
    (hkeys : KeysUid ix)
    (h : Cedarc.Schema.checkEntities cs (Cedarc.Schema.addActions cs es) = true) :
    schema.check_entities_closed ks st ix = Result.ok true := by
  suffices H : schema.check_entities_closed ks st ix ⦃ r => r = true ⦄ by
    obtain ⟨r, hr, hrt⟩ := of_spec H; rw [hr, hrt]
  have hwfc := closeActions_wf cs hwf
  have hall := checkEntity_of_insertActions hwfc h
  have hsmall := hix.small
  unfold schema.check_entities_closed schema.entries_closed_ok
  refine entries_closed_ok_loop_true ?_ 0#usize
  intro i' hi' hd
  have hiN : i'.val < N ix := by simpa [N, alloc.vec.Vec.len] using hi'
  obtain ⟨u, hku⟩ := (hkeys i'.val hiN hd).1
  obtain ⟨k, hk, hk', hfk, -⟩ := hS.sound i'.val hiN hd u hku
  have hfc : (closeActions cs es).find? u = some (closeFn cs u ds[k]) := by
    rw [closeActions_find?, hfk]; rfl
  exact check_entity_closed_complete hplat hcs henv hK hO hix hS hE hcan hkeys hiN hd hku hfk
    (hall (u, _) ((Map.in_list_iff_find?_some hwfc).mpr hfc))

/-- **Exactness of the closed store check.** With the hypotheses of `check_entities_closed_sound`
    and `check_entities_closed_complete`, `check_entities_closed` returns `true` if and only if
    `checkEntities` accepts `addActions cs es`. -/
theorem check_entities_closed_iff (hplat : System.Platform.numBits = 64) {sch : Schema}
    {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs) {ks : schema.KSchema} (hK : KSR ks cs)
    {ix : index.SortedIndex} (hix : IxOK ix) {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} (hS : IndexSem ix es ds addrs)
    {st : alloc.vec.Vec Std.U8} (hE : List.Forall₂ (Pack.EntAt 0 (toBytes st)) addrs ds)
    (hcan : Cedarc.Compiler.EsCanonical es) (hwf : Map.WellFormed es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (hkeys : KeysUid ix)
    (hO : OrderR ks cs) {env : TypeEnv} (henv : env ∈ sch.environments) :
    schema.check_entities_closed ks st ix = Result.ok true ↔
      Cedarc.Schema.checkEntities cs (Cedarc.Schema.addActions cs es) = true :=
  ⟨check_entities_closed_sound hplat hcs hK hix hS hE hcan hwf hanc henv,
    check_entities_closed_complete hplat hcs hK hO henv hix hS hE hcan hwf hkeys⟩

/-- `check_entities_closed` returns on an index with the invariant of `check` that holds the
    entities `es`, whose records are packed in the store segment `st` and are canonical, and
    whose entries with data have the keys of UIDs (`hkeys`). -/
theorem check_entities_closed_total (hplat : System.Platform.numBits = 64) {cs : CompiledSchema}
    {ks : schema.KSchema} (hK : KSR ks cs)
    {ix : index.SortedIndex} (hix : IxOK ix) {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} (hS : IndexSem ix es ds addrs)
    {st : alloc.vec.Vec Std.U8} (hE : List.Forall₂ (Pack.EntAt 0 (toBytes st)) addrs ds)
    (hcan : Cedarc.Compiler.EsCanonical es) (hkeys : KeysUid ix) :
    schema.check_entities_closed ks st ix ⦃ _ => True ⦄ := by
  have hsmall := hix.small
  unfold schema.check_entities_closed schema.entries_closed_ok
  refine entries_closed_ok_loop_total ?_ 0#usize
  intro i' hi' hd
  have hiN : i'.val < N ix := by simpa [N, alloc.vec.Vec.len] using hi'
  obtain ⟨u, hku⟩ := (hkeys i'.val hiN hd).1
  obtain ⟨k, hk, hk', hfk, -⟩ := hS.sound i'.val hiN hd u hku
  obtain ⟨hR, hca, hct, -⟩ := entry_facts hS hE hiN hd hku hfk (hcan u _ hfk)
  exact check_entity_closed_total hplat hK hix hiN hR hca hct

end Closed

/-! ### `drop_actions` -/

section Drop
open Cedarc.Schema.Thm

/-- The key of entry `k` of `ix` is the key of an action of `cs`. -/
def IsAct (cs : CompiledSchema) (ix : index.SortedIndex) (k : Nat) : Prop :=
  ∃ (p : Nat) (hp : p < cs.acts.length), kb ix k = ukb (cs.acts[p]).uid

theorem getD_set_bool (l : List Bool) (i k : Nat) (x : Bool) :
    (l.set i x).getD k false = if i = k ∧ i < l.length then x else l.getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = k
  · subst h
    by_cases hl : i < l.length
    · simp [hl]
    · simp [hl]
  · simp [h]

theorem idx_mut_usize_of {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} (h : i.val < v.length) :
    alloc.vec.Vec.index_mut_usize v i = Result.ok (v.val[i.val], alloc.vec.Vec.set v i) := by
  have := idx_mut_of (T := T) h
  rwa [alloc.vec.Vec.index_mut_slice_index] at this

theorem drop_actions_loop_spec {cs : CompiledSchema} {ks : schema.KSchema} (hK : KSR ks cs)
    (hO : OrderR ks cs) (hdist : ActsDistinct cs) {ix : index.SortedIndex} (hix : IxOK ix)
    (n : Std.Usize) (hn : n.val = N ix) (h : alloc.vec.Vec Bool) (hl : h.length = N ix)
    (i : Std.Usize) :
    actions.drop_actions_loop ks ix.keys ix.starts ix.fps h ix.attrs ix.tags ix.anc_start ix.ancs
      n i ⦃ r => r.length = h.length ∧ ∀ k, (r.val.getD k false = true ↔
        h.val.getD k false = true ∧ (k < i.val ∨ ¬ IsAct cs ix k)) ⦄ := by
  have hsmall := hix.small
  have hlK := hK.2.2.length_eq
  unfold actions.drop_actions_loop
  split
  · rename_i hlt
    have hi : i.val < N ix := by scalar_tac
    have hil : i.val < h.length := by omega
    have hmaxi : i.val + (1#usize).val ≤ Std.Usize.max := by scalar_tac
    -- the rest of the loop, from the vector after step `i`
    have tail : ∀ v8 : alloc.vec.Vec Bool, v8.length = h.length →
        (∀ k, (v8.val.getD k false = true ↔
          h.val.getD k false = true ∧ (k ≠ i.val ∨ ¬ IsAct cs ix k))) →
        (do
          let i1 ← i + 1#usize
          actions.drop_actions_loop ks ix.keys ix.starts ix.fps v8 ix.attrs ix.tags
            ix.anc_start ix.ancs n i1) ⦃ r => r.length = h.length ∧ ∀ k,
              (r.val.getD k false = true ↔
                h.val.getD k false = true ∧ (k < i.val ∨ ¬ IsAct cs ix k)) ⦄ := by
      intro v8 hv8l hv8k
      step as ⟨i1, hi1⟩
      have hl8 : v8.length = N ix := by rw [hv8l, hl]
      apply WP.spec_mono (drop_actions_loop_spec hK hO hdist hix n hn v8 hl8 i1)
      rintro r ⟨hrl, hrk⟩
      refine ⟨by rw [hrl, hv8l], fun k => ?_⟩
      rw [hrk k, hv8k k]
      have e1 : i1.val = i.val + 1 := by scalar_tac
      rw [e1]
      by_cases hki : k = i.val
      · subst hki
        constructor
        · rintro ⟨⟨h1, h2⟩, -⟩
          rcases h2 with h2 | h2
          · exact absurd rfl h2
          · exact ⟨h1, Or.inr h2⟩
        · rintro ⟨h1, h2⟩
          rcases h2 with h2 | h2
          · omega
          · exact ⟨⟨h1, Or.inr h2⟩, Or.inr h2⟩
      · constructor
        · rintro ⟨⟨h1, -⟩, h3⟩
          refine ⟨h1, ?_⟩
          rcases h3 with h3 | h3
          · left; omega
          · exact Or.inr h3
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, Or.inl hki⟩, ?_⟩
          rcases h2 with h2 | h2
          · left; omega
          · exact Or.inr h2
    step as ⟨b, hb⟩
    have hb' : b = h.val.getD i.val false := by
      rw [hb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac)]; rfl
    split
    · rename_i hbt
      obtain ⟨⟨o, l⟩, hkey, ho, hl'⟩ := of_spec (Index.key_spec { ix with has_data := h } i (by omega))
      rw [hkey, Std.bind_ok]
      simp only [uncurry_apply_pair]
      have ho' : o.val = Index.st ix i.val := ho
      have hl'' : l.val = klen ix i.val := hl'
      have hin : o.val + l.val ≤ ix.keys.length := by rw [ho', hl'']; exact hix.key_in hi
      have hvb : vbytes ix.keys o.val l.val = kb ix i.val := by rw [ho', hl'']; rfl
      obtain ⟨o1, ho1, -⟩ := of_spec (WithActions.find_action_sorted_total hK hin)
      rw [ho1, Std.bind_ok]
      cases o1 with
      | none =>
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        refine tail h rfl (fun k => ⟨fun hk => ⟨hk, ?_⟩, fun hk => hk.1⟩)
        by_cases hki : k = i.val
        · right
          subst hki
          rintro ⟨p, hp, hkp⟩
          obtain ⟨r, hr, y, hry, -⟩ := of_spec (find_action_sorted_true hK hO hdist hin hp
            (by rw [hvb, hkp]))
          rw [ho1] at hr; cases ok_inj hr; cases hry
        · exact Or.inl hki
      | some y =>
        simp only [Std.bind_ok, ↓reduceIte]
        rw [idx_mut_usize_of (by scalar_tac)]
        simp only [Std.bind_ok, uncurry_apply_pair]
        obtain ⟨act, hact, hkis⟩ := find_action_sorted_ok ho1 y rfl
        have hyl : y.val < ks.acts.val.length := (List.getElem?_eq_some_iff.mp hact).1
        have hye : ks.acts.val[y.val] = act := (List.getElem?_eq_some_iff.mp hact).2
        have hR := (List.forall₂_iff_get.mp hK.2.2).2 y.val hyl (by omega)
        simp only [List.get_eq_getElem, hye] at hR
        obtain ⟨-, -, hkb⟩ := key_is_ok hkis
        have hact' : IsAct cs ix i.val :=
          ⟨y.val, by omega, by rw [← hvb, hkb, hR.2.1.2]⟩
        refine tail (alloc.vec.Vec.set h i false) (by simp [alloc.vec.Vec.length]) (fun k => ?_)
        simp only [alloc.vec.Vec.set_val_eq, getD_set_bool]
        by_cases hki : i.val = k
        · subst hki
          have hil' : i.val < h.val.length := by scalar_tac
          simp only [hil', and_self, ↓reduceIte, Bool.false_eq_true, false_iff, not_and, not_or,
            not_not]
          intro _; exact ⟨trivial, hact'⟩
        · simp only [hki, false_and, ↓reduceIte]
          exact ⟨fun hk => ⟨hk, Or.inl (Ne.symm hki)⟩, fun hk => hk.1⟩
    · rename_i hbt
      simp only [Std.bind_ok]
      refine tail h rfl (fun k => ⟨fun hk => ⟨hk, ?_⟩, fun hk => hk.1⟩)
      left; rintro rfl
      rw [← hb'] at hk; exact hbt hk
  · rename_i hge
    simp only [WP.spec_ok]
    refine ⟨by simp, fun k => ⟨fun hk => ⟨hk, ?_⟩, fun hk => hk.1⟩⟩
    left
    by_contra hc
    have : h.val.length ≤ k := by scalar_tac
    rw [List.getD_eq_default _ _ this] at hk
    exact absurd hk (by simp)
termination_by n.val - i.val
decreasing_by scalar_tac

/-- An index with the invariant of `check` keeps it when its data flags are replaced by a vector
    of the same length. -/
theorem ixOK_has_data {ix : index.SortedIndex} (h : IxOK ix) {v : alloc.vec.Vec Bool}
    (hv : v.length = ix.has_data.length) : IxOK { ix with has_data := v } := by
  have hN : N { ix with has_data := v } = N ix := hv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hN] <;> assumption

/-- **The index after `drop_actions`.** Let `ks` be the kernel tables of `cs` (`hK`), in the order
    `cedarc` writes (`hO`), with distinct action UIDs (`hdist`), and `ix` an index with the
    invariant of `check` that holds the entities `es` (`hS`). Then `drop_actions` returns an
    index `ix'` that differs from `ix` only in its data flags, has the same number of entries,
    satisfies the invariant of `check`, and holds the entities of `es` that are not actions of
    `cs` (`dropActions cs es`); each entry of `ix'` with data is an entry of `ix` with data, and
    the keys of `ix'` are keys of UIDs (`KeysUid`) when those of `ix` are. -/
theorem drop_actions_sem {cs : CompiledSchema} {ks : schema.KSchema} (hK : KSR ks cs)
    (hO : OrderR ks cs) (hdist : ActsDistinct cs) {ix : index.SortedIndex} (hix : IxOK ix)
    {es : Entities} {ds : List EntityData} {addrs : List (Std.U32 × Std.U32)}
    (hS : IndexSem ix es ds addrs) :
    actions.drop_actions ks ix ⦃ ix' => ix' = { ix with has_data := ix'.has_data } ∧
      N ix' = N ix ∧ IxOK ix' ∧ IndexSem ix' (dropActions cs es) ds addrs ∧
      (∀ k, hasData ix' k = true → hasData ix k = true) ∧ (KeysUid ix → KeysUid ix') ⦄ := by
  unfold actions.drop_actions
  obtain ⟨v, hv, hvl, hvk⟩ := of_spec (drop_actions_loop_spec hK hO hdist hix
    (alloc.vec.Vec.len ix.has_data) (by simp [N]) ix.has_data rfl 0#usize)
  dsimp only
  rw [hv, Std.bind_ok, WP.spec_ok]
  have hvk' : ∀ k, hasData { ix with has_data := v } k = true ↔
      hasData ix k = true ∧ ¬ IsAct cs ix k := by
    intro k
    rw [show hasData { ix with has_data := v } k = v.val.getD k false from rfl, hvk k]
    have h0 : (0#usize).val = 0 := rfl
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, b.resolve_left (by omega)⟩
    · rintro ⟨a, b⟩; exact ⟨a, Or.inr b⟩
  have hN : N { ix with has_data := v } = N ix := hvl
  have hmono : ∀ k, hasData { ix with has_data := v } k = true → hasData ix k = true :=
    fun k hk => ((hvk' k).mp hk).1
  refine ⟨rfl, hN, ixOK_has_data hix hvl, ⟨?_, ?_⟩, hmono, ?_⟩
  · -- every entity that is not an action has an entry with data
    intro u d hf
    rw [dropActions_find?] at hf
    split at hf
    · cases hf
    rename_i hany
    obtain ⟨i, hi, hki, hdi⟩ := hS.complete u d hf
    refine ⟨i, by rw [hN]; exact hi, hki, (hvk' i).mpr ⟨hdi, ?_⟩⟩
    rintro ⟨p, hp, hkp⟩
    apply hany
    have e := IndexBuild.ukb_inj (by rw [← hkp]; exact IndexBuild.kb_length_lt ix i)
      (hki.symm.trans hkp)
    exact List.any_eq_true.mpr ⟨cs.acts[p], List.getElem_mem hp, by simp [e]⟩
  · -- an entry with data is an entity that is not an action
    intro i hi hd u hku
    obtain ⟨hdi, hna⟩ := (hvk' i).mp hd
    obtain ⟨k, hk, hk', hfk, hat, htg, hanc⟩ := hS.sound i (by rw [← hN]; exact hi) hdi u hku
    refine ⟨k, hk, hk', ?_, hat, htg, hanc⟩
    rw [dropActions_find?]
    have hany : cs.acts.any (·.uid == u) = false := by
      rw [List.any_eq_false]
      intro b hb hbu
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hb
      simp only [beq_iff_eq] at hbu
      exact hna ⟨p, hp, (show kb ix i = ukb u from hku).trans (by rw [hbu])⟩
    simp only [hany, Bool.false_eq_true, ↓reduceIte]
    exact hfk
  · intro hk i hi hd
    exact hk i (by rw [← hN]; exact hi) (hmono i hd)

/-- `drop_actions` returns on an index with the invariant of `check`. -/
theorem drop_actions_total {cs : CompiledSchema} {ks : schema.KSchema} (hK : KSR ks cs)
    (hO : OrderR ks cs) (hdist : ActsDistinct cs) {ix : index.SortedIndex} (hix : IxOK ix) :
    actions.drop_actions ks ix ⦃ _ => True ⦄ := by
  unfold actions.drop_actions
  step with drop_actions_loop_spec hK hO hdist hix (alloc.vec.Vec.len ix.has_data) (by simp [N]) ix.has_data rfl 0#usize
    as ⟨v, hvl, hvk⟩

end Drop

/-! ### `check_store` -/

section Store
open Cedarc.Schema.Thm

/-- The record with no fields, packed by `pack_record_in` at depth 0 in the store segment,
    extends the buffer and is held at the address returned. -/
theorem pack_empty_facts (hplat : System.Platform.numBits = 64) {bf bf' : alloc.vec.Vec Std.U8}
    {empty : Std.U32} {st st' : alloc.vec.Vec Std.U32}
    (hp : pack.pack_record_in bf 0#u32 (alloc.vec.Vec.new _) 0#u32 st =
      Result.ok (.Ok empty, bf', st')) :
    BExt (toBytes bf) (toBytes bf') ∧ Pack.Holds 0 (toBytes bf') (.record Map.empty) (toU32 empty) := by
  have hs : (0#u32 : Std.U32).val < 4 := by decide
  obtain ⟨-, hP⟩ := Pack.pack_record_in_value hplat WithActions.vr_empty_record
    Cedarc.Schema.Thm.canonical_empty_record hs hp
  exact ⟨hP.bext, hP.holds⟩

/-- **The run of `check_store`.** If `check_store` returns `Ok(empty)` with the buffer `bf'` and
    the index `ix`, then `check_entities_closed` returns `true` on `bf'` and the index `ix0` it was
    given, `bf'` extends `bf` and holds the record with no fields at `empty`, and `ix` is the index
    that `drop_actions` returns on `ix0`. -/
theorem check_store_run (hplat : System.Platform.numBits = 64) {ks : schema.KSchema}
    {bf bf' : alloc.vec.Vec Std.U8} {ix0 ix : index.SortedIndex} {empty : Std.U32}
    (h : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix)) :
    schema.check_entities_closed ks bf' ix0 = Result.ok true ∧
      BExt (toBytes bf) (toBytes bf') ∧
      Pack.Holds 0 (toBytes bf') (.record Map.empty) (toU32 empty) ∧
      actions.drop_actions ks ix0 = Result.ok ix := by
  unfold actions.check_store at h
  obtain ⟨⟨r, bf1, st1⟩, hp, h⟩ := bind_eq_ok.mp h
  cases r with
  | Err e => simp at h
  | Ok a =>
  obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
  split at h
  · rename_i hbt
    obtain ⟨ix1, hix1, h⟩ := bind_eq_ok.mp h
    simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨hext, hhold⟩ := pack_empty_facts hplat hp
    refine ⟨by rw [hb]; simpa using hbt, hext, hhold, hix1⟩
  · simp at h

/-- The facts of the store that `Store::new` packs and indexes, on any buffer that extends the
    packed one: the index has the invariant of `check`, holds the entities, has the keys of UIDs,
    and the records of the entities are held, canonical, at their addresses. -/
theorem store_facts {es : Entities} {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hplat : System.Platform.numBits = 64)
    (hstore : CorrectOnBytes.MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix0)) (htr : es.Transitive) :
    ∃ ds addrs, IxOK ix0 ∧ IndexSem ix0 es ds addrs ∧ KeysUid ix0 ∧
      ∀ bf' : alloc.vec.Vec Std.U8, BExt (toBytes bf) (toBytes bf') →
        List.Forall₂ (Pack.EntAt 0 (toBytes bf')) addrs ds ∧
        ∀ k (h1 : k < ds.length) (h2 : k < addrs.length),
          Pack.EntAt 0 (toBytes bf') addrs[k] ds[k] ∧
          Canonical (InstrSem.erase (.record ds[k].attrs)) ∧
          Canonical (InstrSem.erase (.record ds[k].tags)) := by
  obtain ⟨st, stf, items, addrs, ds, us, hpk, hargs, hrel⟩ := hstore.pack
  obtain ⟨hok, hS⟩ := IndexBuild.build_index_sem hix hrel htr
  have hs : (0#u32 : Std.U32).val < 4 := by decide
  obtain ⟨-, -, hall⟩ := Pack.pack_store_spec hplat hs hpk hargs
  have hs0 : (0#u32 : Std.U32).val = 0 := by decide
  rw [hs0] at hall
  have hlad := hall.length_eq
  have hlarg := hargs.length_eq
  refine ⟨ds, addrs, hok, hS, build_index_keys hix hrel htr, fun bf' hext => ⟨?_, ?_⟩⟩
  · exact forall₂_of_getElem hlad (fun k h1 h2 =>
      (Forall₂.getElem' hall k h1 h2).extend (by decide) hext)
  · intro k h1 h2
    obtain ⟨-, hca, -, hct⟩ := Forall₂.getElem' hargs k (by omega) h1
    exact ⟨(Forall₂.getElem' hall k h2 h1).extend (by decide) hext, hca, hct⟩

/-- **Soundness of `check_store`.** Let `cs` be the compiled schema of `sch`, with an environment
    `env`, and `ks` its kernel tables (`hK`) in the order that `cedarc` writes (`hO`). Let `bf` and
    `fe` be the store that `Store::new` packs for the well-formed, transitively closed entities
    `es` with canonical records and well-formed ancestor sets (`hstore`, `hwf`, `htr`, `hcan`,
    `hanc`), and `ix0` the index that `build_index` returns on `fe` (`hix`). If `check_store`
    returns `Ok(empty)` with the buffer `bf'` and the index `ix`, then
    * `checkEntities` accepts `addActions cs es`, and `insertActions cs (dropActions cs es)` is
      `addActions cs es`;
    * `ix` has the invariant of `check`, holds `dropActions cs es` (the entities of `es` that are
      not actions of `cs`) with their records packed in `bf'`, and is a store of
      `dropActions cs es` in every memory whose store segment is `bf'` (`StoreR`);
    * `ix` differs from `ix0` only in its data flags, each entry of `ix` with data is an entry of
      `ix0` with data, and the keys of `ix` are keys of UIDs (`KeysUid`);
    * `bf'` extends `bf` and holds the record with no fields at `empty`. -/
theorem check_store_sound (hplat : System.Platform.numBits = 64) {sch : Schema}
    {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs) {env : TypeEnv}
    (henv : env ∈ sch.environments) {ks : schema.KSchema} (hK : KSR ks cs) (hO : OrderR ks cs)
    {es : Entities} {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hstore : CorrectOnBytes.MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix0))
    (hcan : Cedarc.Compiler.EsCanonical es) (hwf : Map.WellFormed es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8} {ix : index.SortedIndex}
    (h : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix)) :
    Cedarc.Schema.checkEntities cs (Cedarc.Schema.addActions cs es) = true ∧
      Cedarc.Schema.insertActions cs (dropActions cs es) = Cedarc.Schema.addActions cs es ∧
      IxOK ix ∧
      (∃ ds addrs, IndexSem ix (dropActions cs es) ds addrs ∧
        List.Forall₂ (Pack.EntAt 0 (toBytes bf')) addrs ds) ∧
      (∀ rq li wk, StoreR (Mem.ofVecs bf' rq li wk) Index.EI ix (dropActions cs es)) ∧
      ix = { ix0 with has_data := ix.has_data } ∧ N ix = N ix0 ∧
      (∀ k, hasData ix k = true → hasData ix0 k = true) ∧ KeysUid ix ∧
      BExt (toBytes bf) (toBytes bf') ∧
      Pack.Holds 0 (toBytes bf') (.record Map.empty) (toU32 empty) := by
  have hdist := acts_distinct_env hcs henv
  obtain ⟨hce, hext, hhold, hdrop⟩ := check_store_run hplat h
  obtain ⟨ds, addrs, hok0, hS0, hkeys0, hmem⟩ := store_facts hplat hstore hix htr
  obtain ⟨hE, hat⟩ := hmem bf' hext
  have hchk := check_entities_closed_sound hplat hcs hK hok0 hS0 hE hcan hwf hanc henv hce
  have hD := drop_actions_sem hK hO hdist hok0 hS0
  rw [hdrop, WP.spec_ok] at hD
  obtain ⟨heq, hN, hok, hS, hmono, hkeys⟩ := hD
  exact ⟨hchk, insertActions_dropActions hcs henv hwf hchk, hok, ⟨ds, addrs, hS, hE⟩,
    fun rq li wk => storeR_of_sem_at hok hS hat rq li wk, heq, hN, hmono, hkeys hkeys0, hext,
    hhold⟩

/-- **Termination of `check_store`.** On the store that `Store::new` packs and indexes
    (`hstore`, `hix`) for transitively closed entities with canonical records, and the kernel
    tables of `cs` in the order that `cedarc` writes with distinct action UIDs, `check_store`
    returns (the Aeneas translation returns `ok`: no panic, no overflow, termination), with
    `Ok`, with `Err(StoreError::Layout(LayoutError::TooLarge))`, or with `Err(StoreError::Entities)`
    and the index it was given. -/
theorem check_store_total (hplat : System.Platform.numBits = 64) {cs : CompiledSchema}
    {ks : schema.KSchema} (hK : KSR ks cs) (hO : OrderR ks cs) (hdist : ActsDistinct cs)
    {es : Entities} {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hstore : CorrectOnBytes.MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix0))
    (hcan : Cedarc.Compiler.EsCanonical es) (htr : es.Transitive) :
    actions.check_store ks bf ix0 ⦃ r =>
      (∃ empty, r.1 = .Ok empty) ∨ r.1 = .Err (.Layout pack.LayoutError.TooLarge) ∨
      (r.1 = .Err .Entities ∧ r.2.2 = ix0) ⦄ := by
  obtain ⟨ds, addrs, hok0, hS0, hkeys0, hmem⟩ := store_facts hplat hstore hix htr
  unfold actions.check_store
  obtain ⟨r, hr, hP⟩ := of_spec (pack_empty_total hplat bf)
  rw [hr, Std.bind_ok]
  obtain ⟨r0, bf1, st1⟩ := r
  rcases hP with ⟨a, bf'', st', he⟩ | hTL
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨hext, -⟩ := pack_empty_facts hplat hr
    obtain ⟨hE, -⟩ := hmem bf1 hext
    step with check_entities_closed_total hplat hK hok0 hS0 hE hcan hkeys0 as ⟨b⟩
    split
    · step with drop_actions_total hK hO hdist hok0 as ⟨ix1⟩
      simp
    · simp
  · simp only at hTL
    subst hTL
    simp

/-- **Completeness of `check_store`.** With the hypotheses of `check_store_sound` (without the
    well-formedness of the ancestor sets): if `checkEntities` accepts `addActions cs es`, then
    `check_store` returns `Ok`, or `Err(StoreError::Layout(LayoutError::TooLarge))` when the store
    segment has no room for the record with no fields; it does not return
    `Err(StoreError::Entities)`. -/
theorem check_store_complete (hplat : System.Platform.numBits = 64) {sch : Schema}
    {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs) {env : TypeEnv}
    (henv : env ∈ sch.environments) {ks : schema.KSchema} (hK : KSR ks cs) (hO : OrderR ks cs)
    {es : Entities} {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hstore : CorrectOnBytes.MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix0))
    (hcan : Cedarc.Compiler.EsCanonical es) (hwf : Map.WellFormed es) (htr : es.Transitive)
    (hchk : Cedarc.Schema.checkEntities cs (Cedarc.Schema.addActions cs es) = true) :
    actions.check_store ks bf ix0 ⦃ r =>
      (∃ empty, r.1 = .Ok empty) ∨ r.1 = .Err (.Layout pack.LayoutError.TooLarge) ⦄ := by
  have hdist := acts_distinct_env hcs henv
  obtain ⟨ds, addrs, hok0, hS0, hkeys0, hmem⟩ := store_facts hplat hstore hix htr
  unfold actions.check_store
  obtain ⟨r, hr, hP⟩ := of_spec (pack_empty_total hplat bf)
  rw [hr, Std.bind_ok]
  obtain ⟨r0, bf1, st1⟩ := r
  rcases hP with ⟨a, bf'', st', he⟩ | hTL
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨hext, -⟩ := pack_empty_facts hplat hr
    obtain ⟨hE, -⟩ := hmem bf1 hext
    have hce : schema.check_entities_closed ks bf1 ix0 ⦃ r => r = true ⦄ := by
      rw [check_entities_closed_complete hplat hcs hK hO henv hok0 hS0 hE hcan hwf hkeys0 hchk]
      simp
    step with hce as ⟨b, hb⟩
    split
    · step with drop_actions_total hK hO hdist hok0 as ⟨ix1⟩
      simp
    · rename_i hbf; exact absurd hb hbf
  · simp only at hTL
    subst hTL
    simp

end Store

end CedarxProofs.StoreCheck

namespace CedarxProofs.SchemaComplete

open CedarxProofs CedarxProofs.Index CedarxProofs.IndexBuild CedarxProofs.SchemaCheck
open CedarxProofs.StoreCheck

/-- **Exactness of the entity check of `CompiledSchema::check_entities`.** Let `cs` be the
    compiled schema of `s`, with an environment `env`, and `ks` its kernel tables (`hK`) with the
    order of the actions that `cedarc` writes (`hO`). Let `ix` be an index with the invariant of
    `check` (`hix`) that holds the well-formed entities `es` (`hS`, `hwf`), with well-formed
    ancestor sets (`hanc`) and keys of UIDs (`hkeys`), whose records are packed in the store
    segment `st` (`hE`) and are canonical (`hcan`). Then `check_entities_closed` returns `true`
    if and only if `checkEntities` accepts `addActions cs es`: the entities of `es`, with the
    ancestors of each action entity closed over the schema's action hierarchy, and the schema's
    actions that `es` lacks. -/
theorem check_entities_iff (hplat : System.Platform.numBits = 64) {s : Schema}
    {cs : CompiledSchema} (hcs : compileSchema s = .ok cs) {ks : schema.KSchema} (hK : KSR ks cs)
    {ix : index.SortedIndex} (hix : IxOK ix) {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} (hS : IndexSem ix es ds addrs)
    {st : alloc.vec.Vec Std.U8} (hE : List.Forall₂ (Pack.EntAt 0 (toBytes st)) addrs ds)
    (hcan : Cedarc.Compiler.EsCanonical es) (hwf : Map.WellFormed es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (hkeys : KeysUid ix)
    (hO : OrderR ks cs) {env : TypeEnv} (henv : env ∈ s.environments) :
    schema.check_entities_closed ks st ix = Result.ok true ↔
      Cedarc.Schema.checkEntities cs (Cedarc.Schema.addActions cs es) = true :=
  StoreCheck.check_entities_closed_iff hplat hcs hK hix hS hE hcan hwf hanc hkeys hO henv

/-- **Exactness of the entity check against Cedar.** With the hypotheses of `check_entities_iff`,
    `check_entities_closed` returns `true` if and only if Cedar's `entitiesMatchEnvironment env`
    holds of `addActions cs es`. -/
theorem check_entities_iff_env (hplat : System.Platform.numBits = 64) {s : Schema}
    {cs : CompiledSchema} (hcs : compileSchema s = .ok cs) {ks : schema.KSchema} (hK : KSR ks cs)
    {ix : index.SortedIndex} (hix : IxOK ix) {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} (hS : IndexSem ix es ds addrs)
    {st : alloc.vec.Vec Std.U8} (hE : List.Forall₂ (Pack.EntAt 0 (toBytes st)) addrs ds)
    (hcan : Cedarc.Compiler.EsCanonical es) (hwf : Map.WellFormed es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (hkeys : KeysUid ix)
    (hO : OrderR ks cs) {env : TypeEnv} (henv : env ∈ s.environments) :
    schema.check_entities_closed ks st ix = Result.ok true ↔
      entitiesMatchEnvironment env (Cedarc.Schema.addActions cs es) = .ok () := by
  have hcanc : Cedarc.Compiler.EsCanonical (closeActions cs es) := by
    intro u d h
    rw [closeActions_find?] at h
    cases hf : es.find? u with
    | none => rw [hf] at h; cases h
    | some d₀ =>
      rw [hf] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      unfold closeFn
      split
      · exact hcan u d₀ hf
      · exact hcan u d₀ hf
  exact (check_entities_iff hplat hcs hK hix hS hE hcan hwf hanc hkeys hO henv).trans
    (Cedarc.Schema.Thm.checkEntities_iff hcs henv (Cedarc.Schema.Thm.entities_canonical
      (Cedarc.Schema.Thm.insertActions_esCanonical cs hcanc)
      (Cedarc.Schema.Thm.insertActions_wf cs (closeActions_wf cs hwf))))

end CedarxProofs.SchemaComplete
