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
  CedarzSpec.Thm.Schema — what a compiled schema says of an entity type holds
  of every entity of that type in a store that passes `checkEntities`
  (`attrBy_sound`, `tagBy_sound`, `ancBy_sound`).
-/
module

public import CedarzSpec.Thm.Defs
public import Cedar.Thm.Data.Map
public import Cedar.Thm.Data.Set
import all CedarzSpec.Exec.Input
import all CedarxSpec.Exec.SchemaTables

namespace Cedarz.Thm

open Cedar.Spec Cedar.Data Cedarc.Schema

/-- Every key of a record that passes `checkFields` is a field of the node. -/
theorem checkFields_keys {chk : Nat → Value → Bool} :
    ∀ {fs : List (Attr × Bool × Nat)} {r : List (Attr × Value)}, checkFields chk fs r = true →
      ∀ k v, (k, v) ∈ r → ∃ f ∈ fs, f.1 = k
  | _, [], _, _, _, hm => by simp at hm
  | [], _ :: _, h, _, _, _ => by simp [checkFields] at h
  | (f, req, i) :: fs, (k', v') :: rs, h, k, v, hm => by
    unfold checkFields at h
    split at h
    next he =>
      simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact ⟨(f, req, i), by simp, (by simpa using he : k' = f).symm⟩
      · obtain ⟨g, hg, hk⟩ := checkFields_keys h.2 k v hm
        exact ⟨g, List.mem_cons_of_mem _ hg, hk⟩
    next =>
      split at h
      next =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨g, hg, hk⟩ := checkFields_keys h.2 k v hm
        exact ⟨g, List.mem_cons_of_mem _ hg, hk⟩
      next => simp at h

/-- Every required field of the node is a key of a record that passes
    `checkFields`. -/
theorem checkFields_required {chk : Nat → Value → Bool} :
    ∀ {fs : List (Attr × Bool × Nat)} {r : List (Attr × Value)}, checkFields chk fs r = true →
      ∀ k i, (k, true, i) ∈ fs → ∃ v, (k, v) ∈ r
  | fs, [], h, k, i, hm => by
    simp only [checkFields, List.all_eq_true] at h
    simpa using h _ hm
  | [], _ :: _, h, _, _, _ => by simp [checkFields] at h
  | (f, req, j) :: fs, (k', v') :: rs, h, k, i, hm => by
    unfold checkFields at h
    split at h
    next he =>
      simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with hm | hm
      · simp only [Prod.mk.injEq] at hm; obtain ⟨rfl, -, -⟩ := hm
        exact ⟨v', by simp [show k' = k by simpa using he]⟩
      · obtain ⟨v, hv⟩ := checkFields_required h.2 k i hm
        exact ⟨v, List.mem_cons_of_mem _ hv⟩
    next =>
      split at h
      next =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        rcases List.mem_cons.mp hm with hm | hm
        · simp only [Prod.mk.injEq] at hm; obtain ⟨-, rfl, -⟩ := hm; simp at h
        · exact checkFields_required h.2 k i hm
      next => simp at h

theorem map_contains_iff {m : Map Attr Value} {k : Attr} :
    m.contains k = true ↔ ∃ v, (k, v) ∈ m.toList := by
  rw [Map.contains_iff_some_find?]
  simp only [Map.find?]
  constructor
  · rintro ⟨v, hv⟩
    split at hv
    next k' v' h =>
      cases hv
      have := List.mem_of_find?_eq_some h
      have hk := List.find?_some h
      simp only [beq_iff_eq] at hk; subst hk
      exact ⟨_, this⟩
    next => cases hv
  · rintro ⟨v, hv⟩
    cases h : m.toList.find? (fun x => x.1 == k) with
    | none =>
      have := List.find?_eq_none.mp h _ hv
      simp at this
    | some p => exact ⟨p.2, by simp⟩

/-- The entity `u` of `es` passes `checkEntity`. -/
theorem checkEntity_of {cs : CompiledSchema} {es : Entities} (h : checkEntities cs es = true)
    {u : EntityUID} {d : EntityData} (hd : es.find? u = some d) : checkEntity cs u d = true := by
  simp only [checkEntities, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1 (u, d) (Map.find?_mem_toList hd)

/-- The node of a value that passes `chk` at index `i`. -/
theorem chk_node {cs : CompiledSchema} {i : Nat} {v : Value} (h : chk cs i v = true) :
    ∃ n, cs.nodes[i]? = some n ∧ ∃ k, cs.nodes.size = k + 1 ∧
      checkValue cs.nodes (k + 1) i v = true := by
  unfold chk at h
  cases hs : cs.nodes.size with
  | zero => rw [hs] at h; simp [checkValue] at h
  | succ k =>
    rw [hs] at h
    have h' := h
    unfold checkValue at h'
    cases hn : cs.nodes[i]? with
    | none => rw [hn] at h'; simp at h'
    | some n => exact ⟨n, rfl, k, rfl, h⟩

/-- The parts of `checkEntity` for an entity whose type has an entry. -/
theorem checkEntity_entry {cs : CompiledSchema} {u : EntityUID} {d : EntityData} {e : EntityEntry}
    (h : checkEntity cs u d = true) (he : tyEntry cs u.ty = some e) :
    chk cs e.attrs (.record d.attrs) = true ∧
    (∀ a ∈ d.ancestors.toList, e.ancestors.any (chk cs · (.prim (.entityUID a))) = true) ∧
    (e.tags = none → d.tags.toList = []) := by
  unfold tyEntry at he
  unfold checkEntity at h
  rw [he] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨-, ha⟩, hanc⟩, ht⟩ := h
  refine ⟨ha, hanc, fun hn => ?_⟩
  rw [hn] at ht
  simpa using ht

/-- `attrBy` is `u has a` for an entity `u` of `es`. -/
public theorem attrBy_sound {cs : CompiledSchema} {es : Entities} (h : checkEntities cs es = true)
    {u : EntityUID} {d : EntityData} (hd : es.find? u = some d) {a : Attr} {b : Bool}
    (hb : attrBy cs u.ty a = some b) : d.attrs.contains a = b := by
  have hc := checkEntity_of h hd
  unfold attrBy at hb
  split at hb
  next e he =>
    obtain ⟨ha, -, -⟩ := checkEntity_entry hc he
    split at hb
    next fs hfs =>
      obtain ⟨n, hn, k, -, hv⟩ := chk_node ha
      rw [hfs] at hn; cases hn
      have hf : checkFields (checkValue cs.nodes k) fs d.attrs.toList = true := by
        unfold checkValue at hv; rw [hfs] at hv; exact hv
      split at hb
      next k' req i hfind =>
        split at hb
        next hreq =>
          cases hb; subst hreq
          have hm := List.mem_of_find?_eq_some hfind
          have hk := List.find?_some hfind
          simp only [beq_iff_eq] at hk; subst hk
          obtain ⟨v, hv⟩ := checkFields_required hf _ i hm
          exact map_contains_iff.mpr ⟨v, hv⟩
        next => cases hb
      next hfind =>
        cases hb
        cases hc' : d.attrs.contains a with
        | false => rfl
        | true =>
          obtain ⟨v, hv⟩ := map_contains_iff.mp hc'
          obtain ⟨g, hg, hk⟩ := checkFields_keys hf a v hv
          have := List.find?_eq_none.mp hfind g hg
          simp [hk] at this
    next => cases hb
  next => cases hb

/-- `tagBy` is `u.hasTag k` for an entity `u` of `es`. -/
public theorem tagBy_sound {cs : CompiledSchema} {es : Entities} (h : checkEntities cs es = true)
    {u : EntityUID} {d : EntityData} (hd : es.find? u = some d) {b : Bool}
    (hb : tagBy cs u.ty = some b) (k : Tag) : d.tags.contains k = b := by
  have hc := checkEntity_of h hd
  unfold tagBy at hb
  split at hb
  next e he =>
    split at hb
    next hn =>
      cases hb
      have := (checkEntity_entry hc he).2.2 (Option.isNone_iff_eq_none.mp hn)
      cases hc' : d.tags.contains k with
      | false => rfl
      | true =>
        obtain ⟨v, hv⟩ := map_contains_iff.mp hc'
        rw [this] at hv; cases hv
    next => cases hb
  next => cases hb

/-- `ancBy` is `v ∈ ancestors u` for an entity `u` of `es`. -/
public theorem ancBy_sound {cs : CompiledSchema} {es : Entities} (h : checkEntities cs es = true)
    {u : EntityUID} {d : EntityData} (hd : es.find? u = some d) {v : EntityUID} {b : Bool}
    (hb : ancBy cs u.ty v.ty = some b) : d.ancestors.contains v = b := by
  have hc := checkEntity_of h hd
  unfold ancBy at hb
  split at hb
  next e he =>
    split at hb
    next => cases hb
    next hany =>
      cases hb
      cases hc' : d.ancestors.contains v with
      | false => rfl
      | true =>
        have hv : v ∈ d.ancestors.toList :=
          (Set.mem_elts_iff_mem_set v _).mpr (Set.contains_prop_bool_equiv.mp hc')
        have := (checkEntity_entry hc he).2.1 v hv
        obtain ⟨i, hi, hchk⟩ := List.any_eq_true.mp this
        obtain ⟨n, hn, k, -, hcv⟩ := chk_node hchk
        unfold checkValue at hcv
        rw [hn] at hcv
        cases n <;> simp at hcv
        rename_i t eids
        exfalso; apply hany
        refine List.any_eq_true.mpr ⟨i, hi, ?_⟩
        unfold ancHit; rw [hn]; simp [hcv.1]
  next => cases hb

/-- `ancBy` never says `true`. -/
public theorem ancBy_ne_true {cs : CompiledSchema} {ty vty : EntityType} : ancBy cs ty vty ≠ some true := by
  unfold ancBy; split
  · split <;> simp
  · simp

end Cedarz.Thm
