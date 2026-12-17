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

import KernelProofs.Lists

/-! # Schema lookups: `Map.find?`, `isValidEntityUID`, `Map.contains` -/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace KernelProofs

theorem map_find?_eq {α β} [BEq α] (m : Map α β) (k : α) :
    m.find? k = (m.toList.find? (fun p => p.1 == k)).map Prod.snd := by
  have : (fun (x : α × β) => match x with | (k', _) => k' == k) = (fun p => p.1 == k) := by
    funext ⟨a, b⟩; rfl
  unfold Map.find?
  rw [this]
  cases m.toList.find? (fun p => p.1 == k) with
  | none => rfl
  | some p => cases p; rfl

/-- The first index whose key is `k`, if any, gives `find?`. -/
theorem find?_idx {α β} [BEq α] [LawfulBEq α] (l : List (α × β)) (k : α) (i : Nat)
    (hi : i < l.length) (hk : l[i].1 = k) (hpre : ∀ j (hj : j < i), (l[j]'(by omega)).1 ≠ k) :
    l.find? (fun p => p.1 == k) = some l[i] := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp [hk], i, hi, rfl, fun j hj => ?_⟩
  simpa using hpre j hj

theorem find?_none_idx {α β} [BEq α] [LawfulBEq α] (l : List (α × β)) (k : α)
    (h : ∀ j (hj : j < l.length), l[j].1 ≠ k) : l.find? (fun p => p.1 == k) = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  simpa using h j hj

/-- A search loop over the Rust list `xs` related to the keys of `l`, decided by `dec`. -/
theorem find_rel {γ α β : Type} [BEq α] [LawfulBEq α] (xs : List γ) (l : List (α × β)) (k : α)
    (hl : xs.length = l.length) (L : Usize → Aeneas.Std.Result (Option Usize))
    (step : ∀ i r, L i = ok r →
      (i.val < xs.length ∧ ∃ h : i.val < l.length,
        ((l[i.val].1 = k ∧ r = some i) ∨
         (l[i.val].1 ≠ k ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ L i1 = ok r))) ∨
      (xs.length ≤ i.val ∧ r = none))
    {r} (h : L 0#usize = ok r) :
    (r = none ∧ l.find? (fun p => p.1 == k) = none) ∨
    (∃ i : Usize, r = some i ∧ ∃ hi : i.val < l.length, l.find? (fun p => p.1 == k) = some l[i.val]) := by
  have := find_loop xs.length (fun j => ∃ h : j < l.length, l[j].1 = k) L (by
    intro i r h
    rcases step i r h with ⟨hi, hl', ⟨hk, hr⟩ | ⟨hk, i1, hi1, h1⟩⟩ | hd
    · exact Or.inl ⟨hi, Or.inl ⟨⟨hl', hk⟩, hr⟩⟩
    · exact Or.inl ⟨hi, Or.inr ⟨fun ⟨_, h⟩ => hk h, i1, hi1, h1⟩⟩
    · exact Or.inr hd) 0#usize r h
  obtain ⟨h1, h2⟩ := this
  cases r with
  | none =>
    left; refine ⟨rfl, find?_none_idx l k fun j hj e => ?_⟩
    exact h1 rfl j (Nat.zero_le _) (by omega) ⟨hj, e⟩
  | some i =>
    right
    obtain ⟨_, hi, ⟨hil, hk⟩, hpre⟩ := h2 i rfl
    refine ⟨i, rfl, hil, find?_idx l k i.val hil hk fun j hj e => ?_⟩
    exact hpre j (Nat.zero_le _) hj ⟨by omega, e⟩

theorem find_field_rel {fs : alloc.vec.Vec cedarc_kernel.types.Field} {kvs : List (Attr × QualifiedType)}
    (hf : List.Forall₂ RFieldP fs.val kvs) {a : alloc.vec.Vec Std.U8} {a' : Attr} (ha : RStr a a')
    {r} (h : cedarc_kernel.lookup.find_field fs a = ok r) :
    (r = none ∧ kvs.find? (fun p => p.1 == a') = none) ∨
    (∃ i : Usize, r = some i ∧ ∃ hi : i.val < kvs.length, kvs.find? (fun p => p.1 == a') = some kvs[i.val]) :=
  find_rel fs.val kvs a' hf.length_eq (cedarc_kernel.lookup.find_field_loop fs a) (by
    intro i r h
    rw [cedarc_kernel.lookup.find_field_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨c, hc, h1⟩ := bind_eq_ok h
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hc
      have hil : i.val < kvs.length := by have := hf.length_eq; omega
      have ec := hf.get hi hil
      simp only [List.get_eq_getElem] at ec
      have e := bytes_eq_rel ec.1 ha hb
      refine Or.inl ⟨hi, hil, ?_⟩
      split at h2
      · simp only [Result.ok.injEq] at h2; subst h2
        exact Or.inl ⟨by simpa [e] using ‹b = true›, rfl⟩
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inr ⟨by simpa [e] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) h

theorem find_ets_rel {ets : alloc.vec.Vec cedarc_kernel.types.EtsEntry} {ets' : EntitySchema}
    (he : REts ets ets') {n : cedarc_kernel.types.Name} {n' : Name} (hn : RName n n')
    {r} (h : cedarc_kernel.lookup.find_ets ets n = ok r) :
    (r = none ∧ ets'.toList.find? (fun p => p.1 == n') = none) ∨
    (∃ i : Usize, r = some i ∧ ∃ hi : i.val < ets'.toList.length,
      ets'.toList.find? (fun p => p.1 == n') = some ets'.toList[i.val]) :=
  find_rel ets.val ets'.toList n' he.length_eq (cedarc_kernel.lookup.find_ets_loop ets n) (by
    intro i r h
    rw [cedarc_kernel.lookup.find_ets_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨c, hc, h1⟩ := bind_eq_ok h
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hc
      have hil : i.val < ets'.toList.length := by have := he.length_eq; omega
      have ec := he.get hi hil
      simp only [List.get_eq_getElem] at ec
      have e := name_eq_rel ec.1 hn hb
      refine Or.inl ⟨hi, hil, ?_⟩
      split at h2
      · simp only [Result.ok.injEq] at h2; subst h2
        exact Or.inl ⟨by simpa [e] using ‹b = true›, rfl⟩
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inr ⟨by simpa [e] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) h

theorem eids_contain_rel {es : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {es' : List String}
    (he : List.Forall₂ RStr es.val es') {e : alloc.vec.Vec Std.U8} {e' : String} (hx : RStr e e')
    {r : Bool} (h : cedarc_kernel.lookup.eids_contain es e = ok r) : r = es'.elem e' := by
  have hll := he.length_eq
  have := any_loop es.val.length (fun j => es'[j]? = some e') (cedarc_kernel.lookup.eids_contain_loop es e) (by
    intro i r h
    rw [cedarc_kernel.lookup.eids_contain_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨c, hc, h1⟩ := bind_eq_ok h
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hc
      have ec := he.get hi (by omega)
      simp only [List.get_eq_getElem] at ec
      have ee := bytes_eq_rel ec hx hb
      rw [List.getElem?_eq_getElem (by omega : i.val < es'.length), Option.some.injEq]
      refine Or.inl ⟨hi, ?_⟩
      split at h2
      · simp only [Result.ok.injEq] at h2; subst h2
        exact Or.inl ⟨by simpa [ee] using ‹b = true›, rfl⟩
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inr ⟨by simpa [ee] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
  rw [hll, show (0#usize : Usize).val = 0 from rfl, exists_idx_iff_mem_drop, List.drop_zero] at this
  rw [List.elem_eq_mem]
  cases r <;> simp_all

theorem valid_uid_rel {ets : alloc.vec.Vec cedarc_kernel.types.EtsEntry} {ets' : EntitySchema}
    (he : REts ets ets') {u : cedarc_kernel.types.Uid} {u' : EntityUID} (hu : RUid u u')
    {r : Bool} (h : cedarc_kernel.lookup.valid_uid ets u = ok r) : r = ets'.isValidEntityUID u' := by
  unfold cedarc_kernel.lookup.valid_uid at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  unfold EntitySchema.isValidEntityUID
  rw [map_find?_eq]
  rcases find_ets_rel he hu.1 ho with ⟨rfl, hn⟩ | ⟨i, rfl, hi, hs⟩
  · simp only [Result.ok.injEq] at h1; subst h1; simp [hn]
  · rw [hs]
    dsimp only at h1
    obtain ⟨ee, hee, h2⟩ := bind_eq_ok h1
    obtain ⟨hi', rfl⟩ := index_eq_ok hee
    have ec := he.get hi' hi
    simp only [List.get_eq_getElem] at ec
    simp only [Option.map_some]
    obtain ⟨_, hen⟩ := ec
    revert h2 hen
    cases ets.val[i.val].entry <;> cases ets'.toList[i.val].2 <;> intro h2 hen <;> simp only [REntry] at hen
    · simp only [Result.ok.injEq] at h2; subst h2; simp [EntitySchemaEntry.isValidEntityEID]
    · rename_i es es'
      simp only [EntitySchemaEntry.isValidEntityEID, Set.contains]
      simp only [deref_bind] at h2
      rw [eids_contain_rel hen hu.2 h2]

theorem acts_contain_rel {acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {acts' : ActionSchema}
    (ha : RActs acts acts') {u : cedarc_kernel.types.Uid} {u' : EntityUID}
    (hu : RUid u u') {r : Bool} (h : cedarc_kernel.lookup.acts_contain acts u = ok r) : r = acts'.contains u' := by
  replace ha : List.Forall₂ (fun (e : cedarc_kernel.types.ActsEntry) u' => RUid e.uid u') acts.val
      (acts'.toList.map Prod.fst) :=
    List.forall₂_map_right_iff.mpr (ha.imp fun _ _ h => h.1)
  have hll := ha.length_eq
  have := any_loop acts.val.length (fun j => (acts'.toList.map Prod.fst)[j]? = some u')
    (cedarc_kernel.lookup.acts_contain_loop acts u) (by
    intro i r h
    rw [cedarc_kernel.lookup.acts_contain_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨c, hc, h1⟩ := bind_eq_ok h
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hc
      have ec := ha.get hi (by omega)
      simp only [List.get_eq_getElem] at ec
      have ee := uid_eq_rel ec hu hb
      rw [List.getElem?_eq_getElem (by omega : i.val < (acts'.toList.map Prod.fst).length),
        Option.some.injEq]
      refine Or.inl ⟨hi, ?_⟩
      split at h2
      · simp only [Result.ok.injEq] at h2; subst h2
        exact Or.inl ⟨by simpa [ee] using ‹b = true›, rfl⟩
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inr ⟨by simpa [ee] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
  rw [hll, show (0#usize : Usize).val = 0 from rfl, exists_idx_iff_mem_drop, List.drop_zero] at this
  unfold ActionSchema.contains
  rw [map_find?_eq]
  have key : (r = true) ↔ (acts'.toList.find? (fun p => p.1 == u')).isSome = true := by
    rw [this, List.find?_isSome]; simp
  rw [Option.isSome_map]
  exact Bool.eq_iff_iff.mpr key

end KernelProofs
