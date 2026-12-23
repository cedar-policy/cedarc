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
  CedarcSpec.Thm.Evaluation.InputOK — the inputs of a well-typed request satisfy `InputOK`, so
  `EnvRel` follows from typing, canonicity and the store builder succeeding.

  * `inputOK_of_instance`: a canonical instance of a Cedar type is `InputOK`.
    `RecSorted` holds because a canonical record is a well-formed map. For
    `EraseNodup`, a canonical set has strictly sorted (so distinct) elements, all
    instances of one element type, and `erase` is injective on such values
    (`erase_inj`), so the erased elements are distinct too.
  * `envRel_of_instance`: `EnvRel (Env.of c req es) (envP c req store)` from
    `InstanceOfWellFormedEnvironment`, `InputsCanonical` and
    `Store.ofEntities es = some store`.

  Not a `module`: it uses `InstanceOfType` and `InstanceOfSchema`, which live in
  non-module files of the Cedar spec.
-/
import CedarcSpec.Thm.Compiler.EraseTyped
import CedarxSpec.Thm.VM.Simulate

open Cedarx

namespace Cedarc.Proof
open Cedar.Spec Cedar.Data Cedar.Validation Cedar.Thm
open Cedarx.Packed Cedarx.InstrSem Cedarc.Compiler Cedarx.Simulate

/-! ### List forms of the recursive predicates -/

private theorem eraseNodupList_of : ∀ {vs : List Value}, (∀ x ∈ vs, EraseNodup x) → EraseNodupList vs
  | [], _ => by simp only [EraseNodupList]
  | v :: vs, h => by
    simp only [EraseNodupList]
    exact ⟨h v (by simp), eraseNodupList_of (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

private theorem eraseNodupFields_of :
    ∀ {kvs : List (Attr × Value)}, (∀ kv ∈ kvs, EraseNodup kv.2) → EraseNodupFields kvs
  | [], _ => by simp only [EraseNodupFields]
  | (k, v) :: kvs, h => by
    simp only [EraseNodupFields]
    exact ⟨h (k, v) (by simp), eraseNodupFields_of (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

private theorem eraseNodupFields_mem :
    ∀ {kvs : List (Attr × Value)}, EraseNodupFields kvs → ∀ kv ∈ kvs, EraseNodup kv.2
  | [], _, _, hx => by cases hx
  | (k, v) :: kvs, h, kv, hx => by
    simp only [EraseNodupFields] at h
    cases hx with
    | head => exact h.1
    | tail _ hx => exact eraseNodupFields_mem h.2 kv hx

private theorem recSortedList_of : ∀ {vs : List Value}, (∀ x ∈ vs, RecSorted x) → RecSortedList vs
  | [], _ => by simp only [RecSortedList]
  | v :: vs, h => by
    simp only [RecSortedList]
    exact ⟨h v (by simp), recSortedList_of (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

private theorem recSortedFields_of :
    ∀ {kvs : List (Attr × Value)}, (∀ kv ∈ kvs, RecSorted kv.2) → RecSortedFields kvs
  | [], _ => by simp only [RecSortedFields]
  | (k, v) :: kvs, h => by
    simp only [RecSortedFields]
    exact ⟨h (k, v) (by simp), recSortedFields_of (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

private theorem recSortedFields_mem :
    ∀ {kvs : List (Attr × Value)}, RecSortedFields kvs → ∀ kv ∈ kvs, RecSorted kv.2
  | [], _, _, hx => by cases hx
  | (k, v) :: kvs, h, kv, hx => by
    simp only [RecSortedFields] at h
    cases hx with
    | head => exact h.1
    | tail _ hx => exact recSortedFields_mem h.2 kv hx

/-- `map f` keeps `Nodup` when `f` is injective on the list. -/
private theorem nodup_map_of_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: l, hi, hn => by
    rw [List.map_cons]
    have ⟨hx, hl⟩ := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj
      (fun a ha b hb => hi a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hl⟩
    intro hm
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hm
    have := hi y (List.mem_cons_of_mem _ hy) x (by simp) hxy
    subst this
    exact hx hy

/-- The fields of an `InputOK` record are `InputOK`. -/
private theorem inputOK_fields {kvs : List (Attr × Value)} (h : InputOK (.record (Map.mk kvs))) :
    ∀ kv ∈ kvs, InputOK kv.2 := by
  simp only [InputOK, EraseNodup, RecSorted] at h
  exact fun kv hkv => ⟨eraseNodupFields_mem h.1 kv hkv, recSortedFields_mem h.2.2 kv hkv⟩

/-! ### Canonical instances are `InputOK` -/

/-- A canonical instance of a Cedar type satisfies `InputOK`: erased set
    elements are distinct and record keys are sorted, recursively. -/
theorem inputOK_of_instance {env : TypeEnv} :
    ∀ {v : Value} {τ : CedarType}, InstanceOfType env v τ → Canonical v → InputOK v := by
  intro v τ h
  induction h with
  | instance_of_bool | instance_of_int | instance_of_string | instance_of_entity =>
    intro _; simp only [InputOK, EraseNodup, RecSorted, and_self]
  | instance_of_ext =>
    intro _; simp only [InputOK, EraseNodup, RecSorted, and_self]
  | instance_of_set s ty hs ih =>
    intro cv
    rcases s with ⟨vs⟩
    simp only [Canonical] at cv
    have hcv := CanonicalList_iff.mp cv.2
    have hmem : ∀ x ∈ vs, x ∈ Set.mk vs := fun x hx => (Set.mem_set_iff_mem_mk x vs).mpr hx
    have hok : ∀ x ∈ vs, InputOK x := fun x hx => ih x (hmem x hx) (hcv x hx)
    have hnd : vs.Nodup := nodup_of_sortedBy ((Set.wf_iff_sorted _).mp cv.1)
    simp only [InputOK, EraseNodup, RecSorted]
    refine ⟨⟨?_, eraseNodupList_of (fun x hx => (hok x hx).1)⟩,
      recSortedList_of (fun x hx => (hok x hx).2)⟩
    rw [eraseList_eq_map]
    exact nodup_map_of_inj (fun x hx y hy hxy =>
      erase_inj (hs x (hmem x hx)) (hs y (hmem y hy)) (hcv x hx) (hcv y hy) hxy) hnd
  | instance_of_record r rty hc hf _ ih =>
    intro cv
    rcases r with ⟨kvs⟩
    simp only [Canonical] at cv
    have hcf := CanonicalFields_iff.mp cv.2
    have hok : ∀ kv ∈ kvs, InputOK kv.2 := by
      intro ⟨k, v⟩ hkv
      have fv : (Map.mk kvs).find? k = some v :=
        (Map.in_list_iff_find?_some cv.1).mp (by simpa [Map.toList] using hkv)
      have hrc : rty.contains k := hc k (Map.contains_iff_some_find?.mpr ⟨v, fv⟩)
      obtain ⟨qty, hq⟩ := Map.contains_iff_some_find?.mp hrc
      exact ih k v qty fv hq (hcf (k, v) hkv)
    simp only [InputOK, EraseNodup, RecSorted]
    refine ⟨eraseNodupFields_of (fun kv hkv => (hok kv hkv).1), ?_,
      recSortedFields_of (fun kv hkv => (hok kv hkv).2)⟩
    exact Map.wf_iff_sorted.mp cv.1

/-! ### Related environments -/

/-- Attributes and tags of an entity of a well-typed, canonical store are
    `InputOK`. -/
private theorem entity_inputOK {es : Entities} {env : TypeEnv} {uid : EntityUID} {d : EntityData}
    (hsch : InstanceOfSchema es env) (hc : EsCanonical es) (hd : es.find? uid = some d) :
    (∀ kv ∈ d.attrs.toList, InputOK kv.2) ∧ (∀ kv ∈ d.tags.toList, InputOK kv.2) := by
  have ⟨ca, ct⟩ := hc uid d hd
  rcases hsch.1 uid d hd with ⟨entry, _, _, hattrs, _, htags⟩ | ⟨ha, ht, _⟩
  · refine ⟨?_, ?_⟩
    · rcases ha' : d.attrs with ⟨kvs⟩
      have hok := inputOK_of_instance hattrs ca
      rw [ha'] at hok
      simpa [Map.toList] using inputOK_fields hok
    · rcases ht' : d.tags with ⟨kvs⟩
      intro kv hkv
      rw [ht'] at ct
      simp only [Map.toList] at hkv
      simp only [InstanceOfEntityTags] at htags
      split at htags
      · rename_i tty _
        simp only [Canonical] at ct
        have hv : kv.2 ∈ d.tags.values := by
          rw [ht']; exact Map.in_list_in_values (k := kv.1) (by simpa [Map.toList] using hkv)
        exact inputOK_of_instance (htags kv.2 hv) (CanonicalFields_iff.mp ct.2 kv hkv)
      · rw [ht'] at htags
        simp only [Map.empty, Map.mk.injEq] at htags
        subst htags
        cases hkv
  · rw [ha, ht]
    simp only [Map.empty, Map.toList, List.not_mem_nil, false_implies, implies_true, and_self]

/-- The values of the entities of a well-typed, canonical store satisfy `InputOK`. -/
theorem entities_inputOK {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es) :
    ∀ ud ∈ es.toList,
      (∀ kv ∈ ud.2.attrs.toList, InputOK kv.2) ∧ (∀ kv ∈ ud.2.tags.toList, InputOK kv.2) := by
  intro ⟨uid, d⟩ hud
  exact entity_inputOK henv.2.2 hin.2.1 ((Map.in_list_iff_find?_some hin.2.2).mp hud)

/-- A well-typed, canonical request and store, with a packed store that holds the
    entities, give related environments. -/
theorem envRel_of_corr {c : Compiled} {req : Request} {es : Entities} {store : Store}
    {env : TypeEnv} (henv : InstanceOfWellFormedEnvironment req es env)
    (hin : InputsCanonical req es) (hsc : StoreCorr store es) :
    EnvRel (Env.of c req es) (envP c req store) :=
  ⟨rfl, hsc, inputOK_of_instance henv.2.1.2.2.2 hin.1, entities_inputOK henv hin⟩

/-- The packed store `Store.ofEntities` builds from a well-typed, canonical store holds it. -/
theorem storeCorr_of_instance {req : Request} {es : Entities} {store : Store} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) : StoreCorr store es :=
  ofEntities_storeCorr
    (fun ud hud => ⟨fun kv hkv => ((entities_inputOK henv hin ud hud).1 kv hkv).1,
      fun kv hkv => ((entities_inputOK henv hin ud hud).2 kv hkv).1⟩) hs

/-- A well-typed, canonical request and store, with the packed store built by
    `Store.ofEntities`, give related environments. -/
theorem envRel_of_instance {c : Compiled} {req : Request} {es : Entities} {store : Store}
    {env : TypeEnv} (henv : InstanceOfWellFormedEnvironment req es env)
    (hin : InputsCanonical req es) (hs : Store.ofEntities es = some store) :
    EnvRel (Env.of c req es) (envP c req store) :=
  envRel_of_corr henv hin (storeCorr_of_instance henv hin hs)

end Cedarc.Proof