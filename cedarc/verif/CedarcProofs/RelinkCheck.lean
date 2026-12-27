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

import CedarcProofs.Relink

/-!
# Relink: the checks and the added rows

Refinement of the checks of `kernel/src/relink.rs` against `CedarcSpec/Exec/Relink.lean:243-280`:
`fresh_check` (a loop against the recursion `freshCheck`), `removed_check` (against the `forM`
of `relinkCheck`), `relink_check`, `added_row` and `added_rows` (against `A.mapM addedRow`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec
open Cedarx.Packed
open Cedarc Cedarc.Read Cedarc.Proof Cedarc.Schema

namespace CedarcProofs

/-! ### Membership of byte strings -/

theorem contains_of_idx {xs : List String} {e : String} {k : Nat} {r : Bool}
    (h : r = true ↔ ∃ j, k ≤ j ∧ j < xs.length ∧ ∃ hj : j < xs.length, xs[j] = e) :
    r = (xs.drop k).contains e := by
  apply Bool.eq_iff_iff.mpr
  rw [h, List.contains_iff_mem, List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hk, hj, _, rfl⟩
    exact ⟨j - k, by simp; omega, by simp [show k + (j - k) = j by omega]⟩
  · rintro ⟨j, hj, rfl⟩
    simp only [List.length_drop] at hj
    exact ⟨k + j, by omega, by omega, by omega, by simp⟩

theorem contains_bytes_loop_rel {xs : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {xs' : List String}
    (hx : List.Forall₂ RStr xs.val xs') {e : alloc.vec.Vec Std.U8} {e' : String} (he : RStr e e')
    (i : Usize) {r : Bool} (h : cedarc_kernel.schema_tables.contains_bytes_loop xs e i = ok r) :
    r = (xs'.drop i.val).contains e' := by
  have hl := hx.length_eq
  apply contains_of_idx
  exact any_loop xs'.length (fun j => ∃ hj : j < xs'.length, xs'[j] = e')
    (fun i => cedarc_kernel.schema_tables.contains_bytes_loop xs e i) (by
      intro i r h
      rw [cedarc_kernel.schema_tables.contains_bytes_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨v, hv, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hv
        obtain ⟨c, hc, h⟩ := bind_eq_ok h
        have ec := bytes_eq_rel (forall₂_get hx i.val hi (by omega)) he hc
        refine Or.inl ⟨by omega, ?_⟩
        split at h
        · rename_i hc'
          simp only [Result.ok.injEq] at h
          subst hc'
          exact Or.inl ⟨⟨by omega, by simpa using ec.symm⟩, h.symm⟩
        · rename_i hc'
          obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
          refine Or.inr ⟨fun ⟨_, e2⟩ => ?_, i2, add1_eq_ok hi2, h⟩
          rw [ec] at hc'; simp_all
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) i r h

/-- `contains_bytes` is `List.contains` on related lists. -/
theorem contains_bytes_rel {xs : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {xs' : List String}
    (hx : List.Forall₂ RStr xs.val xs') {e : alloc.vec.Vec Std.U8} {e' : String} (he : RStr e e')
    {r : Bool} (h : cedarc_kernel.schema_tables.contains_bytes xs e = ok r) : r = xs'.contains e' := by
  simpa using contains_bytes_loop_rel hx he 0#usize h

theorem contains_bytes_from_rel {xs : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {xs' : List String}
    (hx : List.Forall₂ RStr xs.val xs') (k : Usize) {e : alloc.vec.Vec Std.U8} {e' : String}
    (he : RStr e e') {r : Bool} (h : cedarc_kernel.relink.contains_bytes_from xs k e = ok r) :
    r = (xs'.drop k.val).contains e' := by
  have hl := hx.length_eq
  apply contains_of_idx
  exact any_loop xs'.length (fun j => ∃ hj : j < xs'.length, xs'[j] = e')
    (fun i => cedarc_kernel.relink.contains_bytes_from_loop xs e i) (by
      intro i r h
      rw [cedarc_kernel.relink.contains_bytes_from_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨v, hv, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hv
        obtain ⟨c, hc, h⟩ := bind_eq_ok h
        have ec := bytes_eq_rel (forall₂_get hx i.val hi (by omega)) he hc
        refine Or.inl ⟨by omega, ?_⟩
        split at h
        · rename_i hc'
          simp only [Result.ok.injEq] at h
          subst hc'
          exact Or.inl ⟨⟨by omega, by simpa using ec.symm⟩, h.symm⟩
        · rename_i hc'
          obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
          refine Or.inr ⟨fun ⟨_, e2⟩ => ?_, i2, add1_eq_ok hi2, h⟩
          rw [ec] at hc'; simp_all
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) k r h

/-! ### `freshCheck` and `relinkCheck` -/

theorem fresh_check_loop_ok {S T K ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {S' T' K' ids' : List String} (hS : List.Forall₂ RStr S.val S')
    (hT : List.Forall₂ RStr T.val T') (hK : List.Forall₂ RStr K.val K')
    (hI : List.Forall₂ RStr ids.val ids') :
    ∀ (i : Usize) u, cedarc_kernel.relink.fresh_check_loop S T K ids i = ok (.Ok u) →
      (rl% freshCheck) S' T' K' (ids'.drop i.val) = .ok () := by
  have hl := hI.length_eq
  intro i u h
  induction hm : ids'.length - i.val generalizing i with
  | zero =>
    rw [cedarc_kernel.relink.fresh_check_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · rw [List.drop_eq_nil_of_le (by omega)]
      rl_rw freshCheck
  | succ m ih =>
    rw [cedarc_kernel.relink.fresh_check_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      have hil : i.val < ids'.length := by omega
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok ha
      have ea := forall₂_get hI i.val hi hil
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      have eb := contains_bytes_from_rel hI i2 ea hb
      rw [add1_eq_ok hi2] at eb
      rw [List.drop_eq_getElem_cons hil]
      rl_rw freshCheck
      dsimp only
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
      rename_i hb'
      rw [← eb]; simp only [hb', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      rw [← contains_bytes_rel hS ea hb1]
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
      rename_i hb1'
      simp only [hb1', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
      rw [← contains_bytes_rel hT ea hb2]
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
      rename_i hb2'
      simp only [hb2', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
      rw [← contains_bytes_rel hK ea hb3]
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
      rename_i hb3'
      simp only [hb3', Bool.false_eq_true, ↓reduceIte]
      have := ih i2 h (by rw [add1_eq_ok hi2]; omega)
      rwa [add1_eq_ok hi2] at this
    · rename_i hi; rw [usize_lt_len] at hi; omega

/-- `fresh_check` is `freshCheck` (`Relink.lean:243`). -/
theorem fresh_check_ok {S T K ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {S' T' K' ids' : List String} (hS : List.Forall₂ RStr S.val S')
    (hT : List.Forall₂ RStr T.val T') (hK : List.Forall₂ RStr K.val K')
    (hI : List.Forall₂ RStr ids.val ids') {u}
    (h : cedarc_kernel.relink.fresh_check S T K ids = ok (.Ok u)) :
    (rl% freshCheck) S' T' K' ids' = .ok () := by
  simpa using fresh_check_loop_ok hS hT hK hI 0#usize u h

/-- `any_row_id` is `rows.any (·.id == r)`. -/
theorem any_row_id_rel {rows : alloc.vec.Vec cedarc_kernel.bytecode.PLink} {rows' : List PLink}
    (hr : List.Forall₂ RPLink rows.val rows') {e : alloc.vec.Vec Std.U8} {e' : String}
    (he : RStr e e') {r : Bool} (h : cedarc_kernel.relink.any_row_id rows e = ok r) :
    r = rows'.any (·.id == e') := by
  have hl := hr.length_eq
  apply any_of_idx
  exact any_loop rows'.length (fun j => ∃ hj : j < rows'.length, (rows'[j].id == e') = true)
    (fun i => cedarc_kernel.relink.any_row_id_loop rows e i) (by
      intro i r h
      rw [cedarc_kernel.relink.any_row_id_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨v, hv, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hv
        obtain ⟨c, hc, h⟩ := bind_eq_ok h
        have ec := bytes_eq_rel (forall₂_get hr i.val hi (by omega)).1 he hc
        refine Or.inl ⟨by omega, ?_⟩
        split at h
        · rename_i hc'
          simp only [Result.ok.injEq] at h
          subst hc'
          exact Or.inl ⟨⟨by omega, by simpa using ec.symm⟩, h.symm⟩
        · rename_i hc'
          obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
          refine Or.inr ⟨fun ⟨_, e2⟩ => ?_, i2, add1_eq_ok hi2, h⟩
          rw [ec] at hc'; simp_all
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h

/-- On `Ok`, every removed id is the id of a row (the `forM` of `relinkCheck`, `Relink.lean:258`). -/
theorem removed_check_ok {rows : alloc.vec.Vec cedarc_kernel.bytecode.PLink} {rows' : List PLink}
    (hr : List.Forall₂ RPLink rows.val rows') {rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {R : List PolicyID} (hR : List.Forall₂ RStr rm.val R) {u}
    (h : cedarc_kernel.relink.removed_check rows rm = ok (.Ok u)) :
    ∀ x ∈ R, rows'.any (·.id == x) = true := by
  have hl := hR.length_eq
  have := check_loop_ok R (fun x => rows'.any (·.id == x) = true)
    (cedarc_kernel.relink.removed_check_loop rows rm) (by
    intro i u h
    rw [cedarc_kernel.relink.removed_check_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hv
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      have eb := any_row_id_rel hr (forall₂_get hR i.val hi (by omega)) hb
      split at h
      · rename_i hb'
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        exact Or.inl ⟨by omega, by rw [← eb]; exact hb', i2, add1_eq_ok hi2, h⟩
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        simp at h
    · rename_i hi; rw [usize_lt_len] at hi
      exact Or.inr (by omega)) 0#usize u h
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  exact this j hj (Nat.zero_le _)

/-! ### The id lists of `relinkCheck` -/

/-- `policy_ids_take` is `(ps.take k).map (·.1)`. -/
theorem policy_ids_take_rel {ps : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Effect)}
    {ps' : List (PolicyID × Effect)} (hp : List.Forall₂ RHeader ps.val ps') (k : Usize) {r}
    (h : cedarc_kernel.relink.policy_ids_take ps k = ok r) :
    List.Forall₂ RStr r.val ((ps'.take k.val).map (·.1)) := by
  have hlen := hp.length_eq
  generalize hL : (ps'.take k.val).map (·.1) = L
  have hLl : L.length = min k.val ps'.length := by rw [← hL]; simp
  obtain ⟨ys, hys, hq⟩ := map_loop (min k.val ps'.length)
    (fun j y => ∃ h : j < L.length, RStr y L[j])
    (fun o i => cedarc_kernel.relink.policy_ids_take_loop ps k o i) (by
      intro out i r h
      rw [cedarc_kernel.relink.policy_ids_take_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        split at h
        · rename_i hk
          have hk' : i.val < k.val := by simpa [UScalar.lt_equiv] using hk
          obtain ⟨⟨v, e⟩, hx, h1⟩ := bind_eq_ok h
          obtain ⟨_, hxe⟩ := index_eq_ok hx
          obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
          obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
          obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
          rw [clone_bytes_ok _ _ hv1] at ho
          have hx := forall₂_get hp i.val hi (by omega)
          rw [← hxe] at hx
          refine Or.inl ⟨by omega, _, out1, i1, ⟨by omega, ?_⟩, push_eq_ok ho, add1_eq_ok hi1, h4⟩
          subst hL
          simpa [List.getElem_map, List.getElem_take] using hx.1
        · rename_i hk
          have hk' : ¬ i.val < k.val := by simpa [UScalar.lt_equiv] using hk
          simp only [Result.ok.injEq] at h
          exact Or.inr ⟨by omega, h.symm⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  simp only [alloc.vec.Vec.new] at hys
  rw [hys]
  rw [show min k.val ps'.length = L.length by omega] at hq
  exact map_loop_forall₂ (by simpa using hq) (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; exact hy)

/-- `raw_template_ids` is `ts.map (·.id)`. -/
theorem raw_template_ids_rel {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate}
    {ts' : List RawTemplate} (ht : List.Forall₂ RRawTemplate ts.val ts') {r}
    (h : cedarc_kernel.relink.raw_template_ids ts = ok r) :
    List.Forall₂ RStr r.val (ts'.map (·.id)) := by
  have hlen := ht.length_eq
  generalize hL : ts'.map (·.id) = L
  have hLl : L.length = ts'.length := by rw [← hL]; simp
  obtain ⟨ys, hys, hq⟩ := map_loop ts.val.length
    (fun j y => ∃ h : j < L.length, RStr y L[j])
    (fun o i => cedarc_kernel.relink.raw_template_ids_loop ts o i) (by
      intro out i r h
      rw [cedarc_kernel.relink.raw_template_ids_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        rw [clone_bytes_ok _ _ hv1] at ho
        have hx := forall₂_get ht i.val hi (by omega)
        refine Or.inl ⟨hi, _, out1, i1, ⟨by omega, ?_⟩, push_eq_ok ho, add1_eq_ok hi1, h4⟩
        subst hL
        simpa [List.getElem_map] using hx.1
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  simp only [alloc.vec.Vec.new] at hys
  rw [hys]
  rw [show ts.val.length = L.length by omega] at hq
  exact map_loop_forall₂ (by simpa using hq) (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; exact hy)

/-- `added_ids` is `A.map (·.id)`. -/
theorem added_ids_rel {a : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy}
    {A : TemplateLinkedPolicies} (ha : List.Forall₂ RLink a.val A) {r}
    (h : cedarc_kernel.relink.added_ids a = ok r) :
    List.Forall₂ RStr r.val (A.map (·.id)) := by
  have hlen := ha.length_eq
  generalize hL : A.map (·.id) = L
  have hLl : L.length = A.length := by rw [← hL]; simp
  obtain ⟨ys, hys, hq⟩ := map_loop a.val.length
    (fun j y => ∃ h : j < L.length, RStr y L[j])
    (fun o i => cedarc_kernel.relink.added_ids_loop a o i) (by
      intro out i r h
      rw [cedarc_kernel.relink.added_ids_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        rw [clone_bytes_ok _ _ hv1] at ho
        have hx := forall₂_get ha i.val hi (by omega)
        refine Or.inl ⟨hi, _, out1, i1, ⟨by omega, ?_⟩, push_eq_ok ho, add1_eq_ok hi1, h4⟩
        subst hL
        simpa [List.getElem_map] using hx.1
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  simp only [alloc.vec.Vec.new] at hys
  rw [hys]
  rw [show a.val.length = L.length by omega] at hq
  exact map_loop_forall₂ (by simpa using hq) (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; exact hy)

/-- `kept_ids` is `(rows.filter fun r => !R.contains r.id).map (·.id)`. -/
theorem kept_ids_rel {rows : alloc.vec.Vec cedarc_kernel.bytecode.PLink} {rows' : List PLink}
    (hr : List.Forall₂ RPLink rows.val rows') {rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {R : List PolicyID} (hR : List.Forall₂ RStr rm.val R) {r}
    (h : cedarc_kernel.relink.kept_ids rows rm = ok r) :
    List.Forall₂ RStr r.val ((rows'.filter fun x => !R.contains x.id).map (·.id)) := by
  have hl := hr.length_eq
  let q : PLink → Bool := fun x => !R.contains x.id
  obtain ⟨ys, hys, hf⟩ := filter_loop rows'.length (idxKeep rows' q)
    (fun j y => ∃ x, rows'[j]? = some x ∧ RStr y x.id)
    (cedarc_kernel.relink.kept_ids_loop rows rm) (by
      intro out i r h
      rw [cedarc_kernel.relink.kept_ids_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨p, hp, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hp
        obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        have hil : i.val < rows'.length := by omega
        have ep := forall₂_get hr i.val hi hil
        have eb := contains_bytes_rel hR ep.1 hb
        have hk : idxKeep rows' q i.val = !b := by
          simp [idxKeep, q, List.getElem?_eq_getElem hil, eb]
        refine Or.inl ⟨hil, ?_⟩
        split at ho
        · rename_i hb1
          simp only [Result.ok.injEq] at ho; subst ho
          exact Or.inr ⟨by rw [hk, hb1]; rfl, i1, add1_eq_ok hi1, h4⟩
        · rename_i hb1
          obtain ⟨v1, hv1, h5⟩ := bind_eq_ok ho
          rw [clone_bytes_ok _ _ hv1] at h5
          exact Or.inl ⟨by rw [hk]; simpa using hb1, _, out1, i1,
            ⟨_, List.getElem?_eq_getElem hil, ep.1⟩, push_eq_ok h5, add1_eq_ok hi1, h4⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  simp only [alloc.vec.Vec.new] at hys
  rw [hys]
  exact List.forall₂_map_right_iff.mpr (forall₂_filter_idx rows' q hf)

/-- `relink_check` is `relinkCheck` (`Relink.lean:255`). -/
theorem relink_check_ok {sp : cedarc_kernel.relink.Split} {sp' : Split} (hs : RSplit sp sp')
    {a : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy} {A : TemplateLinkedPolicies}
    (ha : List.Forall₂ RLink a.val A) {rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {R : List PolicyID} (hR : List.Forall₂ RStr rm.val R) {u}
    (h : cedarc_kernel.relink.relink_check sp a rm = ok (.Ok u)) :
    relinkCheck sp' A R = .ok () := by
  have hrows := hs.2.2.2.2.2.2.1
  have hpol := hs.2.1
  unfold cedarc_kernel.relink.relink_check at h
  obtain ⟨g, hg, h⟩ := bind_eq_ok h
  cases g with
  | Err _ => simp at h
  | Ok u0 =>
  dsimp only at h
  obtain ⟨ns, hns, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨v3, hv3, h⟩ := bind_eq_ok h
  have hall := removed_check_ok hrows hR hg
  unfold relinkCheck
  dsimp only
  rw [show (R.forM fun r => if sp'.links.rows.any (·.id == r) = true then Except.ok ()
      else Except.error s!"link {r} is not in the compiled policy set") = .ok () from
    forM_ok_of_all _ _ (fun x hx => by simp [hall x hx])]
  have ens : ns.val = sp'.policies.length - sp'.links.rows.length := by
    rw [nat_sub_ok hns]
    simp [alloc.vec.Vec.len, hpol.length_eq, hrows.length_eq]
  have e := fresh_check_ok (policy_ids_take_rel hpol ns hv) (raw_template_ids_rel hs.2.2.2.2.2.1 hv1)
    (kept_ids_rel hrows hR hv2) (added_ids_rel ha hv3) h
  rw [ens] at e
  exact e

/-! ### `addedRow` -/

/-- `find_raw_template` is `ts.findIdx? (·.id == id)`. -/
theorem find_raw_template_rel {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate}
    {ts' : List RawTemplate} (ht : List.Forall₂ RRawTemplate ts.val ts') {id : alloc.vec.Vec Std.U8}
    {id' : String} (hid : RStr id id') {r}
    (h : cedarc_kernel.relink.find_raw_template ts id = ok r) :
    r.map (·.val) = ts'.findIdx? (·.id == id') := by
  have hlen := ht.length_eq
  have := find_loop ts'.length (fun j => ∃ hj : j < ts'.length, ts'[j].id = id')
    (cedarc_kernel.relink.find_raw_template_loop ts id) (by
      intro i r h
      rw [cedarc_kernel.relink.find_raw_template_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨t, ht1, h1⟩ := bind_eq_ok h
        obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
        obtain ⟨_, rfl⟩ := index_eq_ok ht1
        have hil : i.val < ts'.length := by omega
        have ec := forall₂_get ht i.val hi hil
        have e := bytes_eq_rel ec.1 hid hb
        refine Or.inl ⟨hil, ?_⟩
        split at h2
        · simp only [Result.ok.injEq] at h2; subst h2
          exact Or.inl ⟨⟨hil, by simpa [e] using ‹b = true›⟩, rfl⟩
        · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
          exact Or.inr ⟨fun ⟨_, hk⟩ => (by simpa [e] using ‹¬ b = true› : ts'[i.val].id ≠ id') hk,
            i1, add1_eq_ok hi1, h3⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h; subst h
        exact Or.inr ⟨by omega, rfl⟩) 0#usize r h
  obtain ⟨h1, h2⟩ := this
  cases r with
  | none =>
    symm
    simp only [Option.map_none, List.findIdx?_eq_none_iff, beq_eq_false_iff_ne]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact fun e => h1 rfl j (Nat.zero_le _) hj ⟨hj, e⟩
  | some k =>
    obtain ⟨_, hk, ⟨_, hp⟩, hmin⟩ := h2 k rfl
    symm
    simp only [Option.map_some]
    rw [List.findIdx?_eq_some_iff_getElem]
    exact ⟨hk, by simp [hp], fun j hj e => hmin j (Nat.zero_le _) hj ⟨_, by simpa using e⟩⟩

/-- The lookup of a slot of `addedRow` (`Relink.lean:274`) with its message dropped. -/
def findOk (σ : SlotEnv) (s : SlotID) : Except String EntityUID :=
  match σ.find? s with
  | some u => .ok u
  | none => .error ""

theorem mapM_agree {α β : Type} {F0 F : α → Except String β} :
    ∀ {l : List α} {ys : List β}, l.mapM F0 = .ok ys →
      (∀ x y, F0 x = .ok y → F x = .ok y) → l.mapM F = .ok ys
  | [], ys, h, _ => by simpa using h
  | x :: l, ys, h, hF => by
    rw [List.mapM_cons] at h ⊢
    cases e0 : F0 x with
    | error _ => simp [e0] at h
    | ok y =>
      cases e1 : l.mapM F0 with
      | error _ => simp [e0, e1] at h
      | ok zs =>
        simp only [e0, e1, bind_pure_comp] at h
        rw [hF x y e0, mapM_agree e1 hF]
        simpa using h

/-- `slot_uids` is `slots.mapM (findOk σ)`. -/
theorem slot_uids_ok {slots : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {slots' : List SlotID}
    (hs : List.Forall₂ RStr slots.val slots')
    {env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid)} {σ : SlotEnv}
    (he : RSlotEnv env σ) (aid : alloc.vec.Vec Std.U8) {r}
    (h : cedarc_kernel.relink.slot_uids slots env aid = ok (.Ok r)) :
    ∃ ys, slots'.mapM (findOk σ) = .ok ys ∧ List.Forall₂ RUid r.val ys := by
  have hlen := hs.length_eq
  have := mapM_loop_ok RUid slots' (findOk σ)
    (cedarc_kernel.relink.slot_uids_loop slots env aid) (by
    intro out i r h
    rw [cedarc_kernel.relink.slot_uids_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hv
      obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
      have hil : i.val < slots'.length := by omega
      have eo := slot_env_find_rel he (forall₂_get hs i.val hi hil) ho
      cases o with
      | none =>
        obtain ⟨_, _, h2⟩ := bind_eq_ok h2
        obtain ⟨_, _, h2⟩ := bind_eq_ok h2
        simp at h2
      | some u =>
        dsimp only at h2
        obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        generalize ef : σ.find? slots'[i.val] = f at eo
        cases f with
        | none => exact absurd eo id
        | some u' =>
          exact Or.inl ⟨hil, u, u', by simp [findOk, ef], eo, out1, i1, push_eq_ok ho1,
            add1_eq_ok hi1, h4⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  obtain ⟨ys0, ys, hr, hys, hf⟩ := this
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hys
  simp only [alloc.vec.Vec.new] at hr
  exact ⟨ys, hys, by rw [hr]; simpa using hf⟩

/-- On `Ok`, every uid is valid in the compiled schema (the `forM` of `addedRow`, 261). -/
theorem uids_valid_ok {cs : cedarc_kernel.schema_tables.CompiledSchema} {cs' : CompiledSchema}
    (hcs : RCompiledSchema cs cs') {uids : alloc.vec.Vec cedarc_kernel.types.Uid}
    {uids' : List EntityUID} (hu : List.Forall₂ RUid uids.val uids') (aid : alloc.vec.Vec Std.U8)
    {u} (h : cedarc_kernel.relink.uids_valid cs uids aid = ok (.Ok u)) :
    ∀ x ∈ uids', uidValidIn cs' x = true := by
  have hl := hu.length_eq
  have := check_loop_ok uids' (fun x => uidValidIn cs' x = true)
    (cedarc_kernel.relink.uids_valid_loop cs uids aid) (by
    intro i u h
    rw [cedarc_kernel.relink.uids_valid_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hv
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      have eb := uid_valid_in_rel hcs (forall₂_get hu i.val hi (by omega)) hb
      split at h
      · rename_i hb'
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        exact Or.inl ⟨by omega, by rw [← eb]; exact hb', i2, add1_eq_ok hi2, h⟩
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        simp at h
    · rename_i hi; rw [usize_lt_len] at hi
      exact Or.inr (by omega)) 0#usize u h
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  exact this j hj (Nat.zero_le _)

/-- `uid_types` is `uids.map (·.ty)`. -/
theorem uid_types_rel {uids : alloc.vec.Vec cedarc_kernel.types.Uid} {uids' : List EntityUID}
    (hu : List.Forall₂ RUid uids.val uids') {r}
    (h : cedarc_kernel.relink.uid_types uids = ok r) :
    List.Forall₂ RName r.val (uids'.map (·.ty)) := by
  have hlen := hu.length_eq
  generalize hL : uids'.map (·.ty) = L
  have hLl : L.length = uids'.length := by rw [← hL]; simp
  obtain ⟨ys, hys, hq⟩ := map_loop uids.val.length
    (fun j y => ∃ h : j < L.length, RName y L[j])
    (fun o i => cedarc_kernel.relink.uid_types_loop uids o i) (by
      intro out i r h
      rw [cedarc_kernel.relink.uid_types_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        rw [clone_name_ok _ _ hv1] at ho
        have hx := forall₂_get hu i.val hi (by omega)
        refine Or.inl ⟨hi, _, out1, i1, ⟨by omega, ?_⟩, push_eq_ok ho, add1_eq_ok hi1, h4⟩
        subst hL
        simpa [List.getElem_map] using hx.1
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  simp only [alloc.vec.Vec.new] at hys
  rw [hys]
  rw [show uids.val.length = L.length by omega] at hq
  exact map_loop_forall₂ (by simpa using hq) (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; exact hy)

/-- `sigs_contain` is `sigs.contains tys`. -/
theorem sigs_contain_rel {sigs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Name)}
    {sigs' : List (List EntityType)} (hs : List.Forall₂ RSig sigs.val sigs')
    {ts : alloc.vec.Vec cedarc_kernel.types.Name} {ts' : List EntityType}
    (hts : List.Forall₂ RName ts.val ts') {r}
    (h : cedarc_kernel.relink.sigs_contain sigs ts = ok r) : r = sigs'.contains ts' := by
  have hl := hs.length_eq
  have := any_loop sigs'.length (fun j => ∃ hj : j < sigs'.length, sigs'[j] = ts')
    (cedarc_kernel.relink.sigs_contain_loop sigs ts) (by
      intro k r h
      rw [cedarc_kernel.relink.sigs_contain_loop.eq_1] at h
      split at h
      · rename_i hk; rw [usize_lt_len] at hk
        obtain ⟨v, hv, h1⟩ := bind_eq_ok h
        obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
        obtain ⟨_, rfl⟩ := index_eq_ok hv
        have eb := names_eq_rel (forall₂_get hs k.val hk (by omega)) hts hb
        refine Or.inl ⟨by omega, ?_⟩
        split at h2
        · rename_i hb1
          simp only [Result.ok.injEq] at h2; subst h2
          rw [eb] at hb1
          exact Or.inl ⟨⟨by omega, by simpa using hb1⟩, rfl⟩
        · rename_i hb1
          obtain ⟨k1, hk1, h3⟩ := bind_eq_ok h2
          refine Or.inr ⟨fun ⟨_, hh⟩ => hb1 (by rw [eb]; simpa using hh), k1, add1_eq_ok hk1, h3⟩
      · rename_i hk; rw [usize_lt_len] at hk
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
  have e : sigs'.contains ts' = true ↔ ∃ j, (0#usize : Usize).val ≤ j ∧ j < sigs'.length ∧
      ∃ hj : j < sigs'.length, sigs'[j] = ts' := by
    rw [List.contains_iff_mem, List.mem_iff_getElem]
    constructor
    · rintro ⟨j, hj, e⟩; exact ⟨j, Nat.zero_le _, hj, hj, e⟩
    · rintro ⟨j, _, hj, _, e⟩; exact ⟨j, hj, e⟩
  exact Bool.eq_iff_iff.mpr (this.trans e.symm)

/-- `added_row` is `addedRow` (`Relink.lean:268`). -/
theorem added_row_rel {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts')
    {lt : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8) × alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Name))}
    {lt' : List (List SlotID × List (List EntityType))} (hlt : List.Forall₂ RTypesEntry lt.val lt')
    {cs : cedarc_kernel.schema_tables.CompiledSchema} {cs' : CompiledSchema} (hcs : RCompiledSchema cs cs')
    {a : cedarc_kernel.tinput.TemplateLinkedPolicy} {a' : TemplateLinkedPolicy} (ha : RLink a a') {r}
    (h : cedarc_kernel.relink.added_row ts lt cs a = ok (.Ok r)) :
    ∃ r', addedRow ts' lt' cs' a' = .ok r' ∧ RPLink r r' := by
  unfold cedarc_kernel.relink.added_row at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have ef := find_raw_template_rel ht ha.2.1 ho
  cases o with
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | some i =>
  dsimp only at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨slots, sigs⟩, hx, h⟩ := bind_eq_ok h
    obtain ⟨_, hxe⟩ := index_eq_ok hx
    have hil' : i.val < lt'.length := hlt.length_eq ▸ hi
    have el := forall₂_get hlt i.val hi hil'
    rw [← hxe] at el
    simp only [Option.map_some] at ef
    unfold addedRow
    rw [← ef]
    dsimp only
    rw [List.getElem?_eq_getElem hil']
    generalize lt'[i.val] = e' at el
    obtain ⟨slots', sigs'⟩ := e'
    dsimp only
    unfold cedarc_kernel.relink.added_row_of at h
    obtain ⟨g, hg, h⟩ := bind_eq_ok h
    cases g with
    | Err _ => simp at h
    | Ok uids =>
    dsimp only at h
    obtain ⟨ys, hys, hu⟩ := slot_uids_ok el.1 ha.2.2 a.id hg
    obtain ⟨g1, hg1, h⟩ := bind_eq_ok h
    cases g1 with
    | Err _ => simp at h
    | Ok _ =>
    dsimp only at h
    have hv := uids_valid_ok hcs hu a.id hg1
    obtain ⟨v, hv1, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have eb := sigs_contain_rel el.2 (uid_types_rel hu hv1) hb
    rw [mapM_agree hys]
    swap
    · intro x y e
      simp only [findOk] at e
      split at e
      · rename_i u hx; simp only [Except.ok.injEq] at e; subst e; simp [hx]
      · cases e
    simp only [Bind.bind, Except.bind]
    rw [forM_ok_of_all]
    swap
    · intro x hx; simp [hv x hx]
    dsimp only
    split at h
    · rename_i hb'
      obtain ⟨v1, hv2, h⟩ := bind_eq_ok h
      rw [clone_bytes_ok _ _ hv2] at h
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      rw [← eb]
      simp only [hb', ↓reduceIte]
      exact ⟨_, rfl, ha.1, rfl, hu⟩
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h

/-- `added_rows` is `A.mapM (addedRow ts lt cs)` (`Relink.lean:326`). -/
theorem added_rows_rel {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts')
    {lt : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8) × alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Name))}
    {lt' : List (List SlotID × List (List EntityType))} (hlt : List.Forall₂ RTypesEntry lt.val lt')
    {cs : cedarc_kernel.schema_tables.CompiledSchema} {cs' : CompiledSchema} (hcs : RCompiledSchema cs cs')
    {a : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy} {A : TemplateLinkedPolicies}
    (ha : List.Forall₂ RLink a.val A) {r}
    (h : cedarc_kernel.relink.added_rows ts lt cs a = ok (.Ok r)) :
    ∃ ys, A.mapM (addedRow ts' lt' cs') = .ok ys ∧ List.Forall₂ RPLink r.val ys := by
  have hlen := ha.length_eq
  have := mapM_loop_ok RPLink A (addedRow ts' lt' cs')
    (cedarc_kernel.relink.added_rows_loop ts lt cs a) (by
    intro out i r h
    rw [cedarc_kernel.relink.added_rows_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hx
      have hil : i.val < A.length := by omega
      rcases r0 with p | x
      · obtain ⟨q, hq, hrel⟩ := added_row_rel ht hlt hcs (forall₂_get ha i.val hi hil) hr0
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        exact Or.inl ⟨hil, p, q, hq, hrel, out1, i1, push_eq_ok ho, add1_eq_ok hi1, h4⟩
      · simp at h2
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  obtain ⟨ys0, ys, hr, hys, hf⟩ := this
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hys
  simp only [alloc.vec.Vec.new] at hr
  exact ⟨ys, hys, by rw [hr]; simpa using hf⟩

/-! ### The new rows and the digest input -/

theorem clone_plink_ok (p : cedarc_kernel.bytecode.PLink) (r)
    (h : cedarc_kernel.relink.clone_plink p = ok r) : r = p := by
  unfold cedarc_kernel.relink.clone_plink at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  rw [clone_bytes_ok _ _ hv, clone_uids_ok _ _ hv1] at h
  simp only [Result.ok.injEq] at h
  rw [← h]

/-- `new_rows` is `rows.filter (fun r => !R.contains r.id) ++ added` (`Relink.lean:327`). -/
theorem new_rows_rel {rows : alloc.vec.Vec cedarc_kernel.bytecode.PLink} {rows' : List PLink}
    (hr : List.Forall₂ RPLink rows.val rows') {rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {R : List PolicyID} (hR : List.Forall₂ RStr rm.val R)
    {added : alloc.vec.Vec cedarc_kernel.bytecode.PLink} {added' : List PLink}
    (ha : List.Forall₂ RPLink added.val added') {r}
    (h : cedarc_kernel.relink.new_rows rows rm added = ok r) :
    List.Forall₂ RPLink r.val (rows'.filter (fun x => !R.contains x.id) ++ added') := by
  have hl := hr.length_eq
  have hla := ha.length_eq
  unfold cedarc_kernel.relink.new_rows at h
  obtain ⟨out, ho, h⟩ := bind_eq_ok h
  let q : PLink → Bool := fun x => !R.contains x.id
  obtain ⟨ys, hys, hf⟩ := filter_loop rows'.length (idxKeep rows' q)
    (fun j y => ∃ x, rows'[j]? = some x ∧ RPLink y x)
    (cedarc_kernel.relink.new_rows_loop0 rows rm) (by
      intro out i r h
      rw [cedarc_kernel.relink.new_rows_loop0.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨p, hp, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hp
        obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        have hil : i.val < rows'.length := by omega
        have ep := forall₂_get hr i.val hi hil
        have eb := contains_bytes_rel hR ep.1 hb
        have hk : idxKeep rows' q i.val = !b := by
          simp [idxKeep, q, List.getElem?_eq_getElem hil, eb]
        refine Or.inl ⟨hil, ?_⟩
        split at ho
        · rename_i hb1
          simp only [Result.ok.injEq] at ho; subst ho
          exact Or.inr ⟨by rw [hk, hb1]; rfl, i1, add1_eq_ok hi1, h4⟩
        · rename_i hb1
          obtain ⟨v1, hv1, h5⟩ := bind_eq_ok ho
          rw [clone_plink_ok _ _ hv1] at h5
          exact Or.inl ⟨by rw [hk]; simpa using hb1, _, out1, i1,
            ⟨_, List.getElem?_eq_getElem hil, ep⟩, push_eq_ok h5, add1_eq_ok hi1, h4⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize out ho
  obtain ⟨zs, hzs, hq⟩ := map_loop added.val.length
    (fun j y => ∃ h : j < added'.length, RPLink y added'[j])
    (fun o i => cedarc_kernel.relink.new_rows_loop1 added o i) (by
      intro out i r h
      rw [cedarc_kernel.relink.new_rows_loop1.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        rw [clone_plink_ok _ _ hv1] at ho
        exact Or.inl ⟨hi, _, out1, i1, ⟨by omega, forall₂_get ha i.val hi (by omega)⟩,
          push_eq_ok ho, add1_eq_ok hi1, h4⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) out 0#usize r h
  simp only [alloc.vec.Vec.new] at hys
  rw [hzs, hys]
  rw [show added.val.length = added'.length by omega] at hq
  exact List.rel_append (forall₂_filter_idx rows' q hf)
    (map_loop_forall₂ (by simpa using hq) (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; exact hy))

/-- The row of the links digest input of `compileRelink` (`Relink.lean:328-330`), with its
    message dropped. -/
def digestRowOk (ts : List RawTemplate) (r : PLink) : Except String (String × String × List EntityUID) :=
  match ts[r.tpl]? with
  | some t => .ok (r.id, t.id, r.uids)
  | none => .error ""

/-- `relink_digest_rows` is `rows.mapM (digestRowOk ts)`. -/
theorem relink_digest_rows_ok {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate}
    {ts' : List RawTemplate} (ht : List.Forall₂ RRawTemplate ts.val ts')
    {rows : alloc.vec.Vec cedarc_kernel.bytecode.PLink} {rows' : List PLink}
    (hr : List.Forall₂ RPLink rows.val rows') {r}
    (h : cedarc_kernel.relink.relink_digest_rows ts rows = ok (.Ok r)) :
    ∃ ys, rows'.mapM (digestRowOk ts') = .ok ys ∧ List.Forall₂ RRow r.val ys := by
  have hlen := hr.length_eq
  have hlt := ht.length_eq
  have := mapM_loop_ok RRow rows' (digestRowOk ts')
    (cedarc_kernel.relink.relink_digest_rows_loop ts rows) (by
    intro out i r h
    rw [cedarc_kernel.relink.relink_digest_rows_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨p, hp, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hp
      have hil : i.val < rows'.length := by omega
      have ep := forall₂_get hr i.val hi hil
      dsimp only at h1
      split at h1
      · rename_i htp; rw [usize_lt_len] at htp
        obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
        obtain ⟨t, htt, h3⟩ := bind_eq_ok h2
        obtain ⟨_, rfl⟩ := index_eq_ok htt
        obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
        obtain ⟨v2, hv2, h5⟩ := bind_eq_ok h4
        obtain ⟨out1, ho, h6⟩ := bind_eq_ok h5
        obtain ⟨i1, hi1, h7⟩ := bind_eq_ok h6
        rw [clone_bytes_ok _ _ hv, clone_bytes_ok _ _ hv1, clone_uids_ok _ _ hv2] at ho
        have htl : rows'[i.val].tpl < ts'.length := by rw [← ep.2.1]; omega
        have et := forall₂_get ht _ htp (by rw [ep.2.1]; exact htl)
        refine Or.inl ⟨hil, _, (rows'[i.val].id, ts'[rows'[i.val].tpl].id, rows'[i.val].uids),
          by simp [digestRowOk, List.getElem?_eq_getElem htl], ⟨ep.1, ?_, ep.2.2⟩, out1, i1,
          push_eq_ok ho, add1_eq_ok hi1, h7⟩
        have key : ∀ k1 k2 (_ : k1 = k2) (h1 : k1 < ts.val.length) (h2 : k2 < ts'.length),
            RStr ts.val[k1].id ts'[k2].id := by
          intro k1 k2 e h1 h2; subst e; exact (forall₂_get ht k1 h1 h2).1
        exact key _ _ ep.2.1 htp htl
      · obtain ⟨_, _, h1⟩ := bind_eq_ok h1
        simp at h1
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  obtain ⟨ys0, ys, hr, hys, hf⟩ := this
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hys
  simp only [alloc.vec.Vec.new] at hr
  exact ⟨ys, hys, by rw [hr]; simpa using hf⟩

/-- `find_section` is `ss.find? (·.1 == id)`, as an index. -/
theorem find_section_rel {ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)}
    {ss' : List (UInt32 × ByteArray)} (hs : List.Forall₂ RSection ss.val ss') {id : Std.U32}
    {id' : UInt32} (hid : id.bv = id'.toBitVec) {r}
    (h : cedarc_kernel.relink.find_section ss id = ok r) :
    ROpt (fun k s => ∃ hk : k.val < ss.val.length, RSection ss.val[k.val] s) r
      (ss'.find? (·.1 == id')) := by
  have hlen := hs.length_eq
  have := find_loop ss'.length (fun j => ∃ hj : j < ss'.length, ss'[j].1 = id')
    (cedarc_kernel.relink.find_section_loop ss id) (by
      intro i r h
      rw [cedarc_kernel.relink.find_section_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨⟨x, v⟩, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, hxe⟩ := index_eq_ok hx
        have hil : i.val < ss'.length := by omega
        have ec := forall₂_get hs i.val hi hil
        rw [← hxe] at ec
        have e := u32_eq_iff ec.1 hid
        refine Or.inl ⟨hil, ?_⟩
        change (if x = id then _ else _) = ok r at h1
        split at h1
        · rename_i hxi
          simp only [Result.ok.injEq] at h1; subst h1
          exact Or.inl ⟨⟨hil, e.mp hxi⟩, rfl⟩
        · rename_i hxi
          obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h1
          exact Or.inr ⟨fun ⟨_, hk⟩ => hxi (e.mpr hk), i1, add1_eq_ok hi1, h3⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h; subst h
        exact Or.inr ⟨by omega, rfl⟩) 0#usize r h
  obtain ⟨h1, h2⟩ := this
  cases r with
  | none =>
    have : ss'.find? (·.1 == id') = none := by
      rw [List.find?_eq_none]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      simpa using fun e => h1 rfl j (Nat.zero_le _) hj ⟨hj, e⟩
    rw [this]; trivial
  | some k =>
    obtain ⟨_, hk, ⟨_, hp⟩, hmin⟩ := h2 k rfl
    have hfi : ss'.findIdx? (·.1 == id') = some k.val := by
      rw [List.findIdx?_eq_some_iff_getElem]
      exact ⟨hk, by simp [hp], fun j hj e => hmin j (Nat.zero_le _) hj ⟨_, by simpa using e⟩⟩
    obtain ⟨_, hf⟩ := find?_of_findIdx? hfi
    rw [hf]
    exact ⟨by omega, forall₂_get hs k.val (by omega) hk⟩

/-! ### Writing the compiled policy set -/

theorem enc_raw_template_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {t : cedarc_kernel.relink.RawTemplate} {t' : RawTemplate} (ht : RRawTemplate t t')
    (h : cedarc_kernel.relink.enc_raw_template b t = ok (.Ok r)) :
    WRel r ((rl% encRawTemplate) b' t') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht
  unfold cedarc_kernel.relink.enc_raw_template at h
  wok h b1 hb1
  obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨c3, hc3, h⟩ := bind_eq_ok h
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  wok h b3 hb3
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  have := okOk_inj h; subst this
  obtain ⟨y1, hy1, e1⟩ := str_wrel hb h1 hb1
  have e2 := push_u8_lit (push_u8_lit (push_u8_lit e1 hv _ (effect_code_rel hc1)) hv1 _
    (slot_test_code_rel hc2)) hb2 _ (slot_test_code_rel hc3)
  have hl : (alloc.vec.Vec.len t.block).val = t'.block.size := by
    rw [rbytes_size h5]; simp [alloc.vec.Vec.len]
  obtain ⟨y4, hy4, e4⟩ := u32_wrel e2 hl hb3
  rl_unfold encRawTemplate
  simp only [Bind.bind, Except.bind, hy1]
  rw [← h2, ← h3, ← h4, hy4]
  exact wrel_ok (rbytes_push_bytes e4 h5 hv2)

theorem enc_raw_templates_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts')
    (h : cedarc_kernel.relink.enc_raw_templates b ts = ok (.Ok r)) :
    WRel r (ts'.foldlM (rl% encRawTemplate) b') := by
  rw [foldlM_foldE]
  have := loop_rel ht (rl% encRawTemplate) (fun g r => g = .Ok r)
    (fun b i => cedarc_kernel.relink.enc_raw_templates_loop ts b i) (by
      intro b i g r h he
      subst he
      rw [cedarc_kernel.relink.enc_raw_templates_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        wok h1 b1 hb1
        obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        exact Or.inl ⟨hi, b1, i1, fun y b' hy hb => enc_raw_template_wrel hb hy hb1,
          add1_eq_ok hi1, h2⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) b 0#usize _ r b' h rfl hb
  simpa using this

/-- `encRow` (`Relink.lean:291`) writes what `encodeLinks` writes for a link. -/
theorem encRow_eq (b : ByteArray) (l : PLink) : (rl% encRow) b l = linkStep b l := by
  rl_unfold encRow
  simp only [linkStep, Bind.bind]
  cases (wire% str) b l.id with
  | error e => rfl
  | ok b =>
    simp only [Except.bind]
    cases (wire% u32) b l.tpl with
    | error e => rfl
    | ok b =>
      dsimp only
      rw [← foldlM_foldE]
      rfl

theorem encode_raw_links_wrel {d f : alloc.vec.Vec Std.U8} {d' f' : ByteArray}
    (hd : RBytes d d') {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate}
    {tl : List RawTemplate} (ht : List.Forall₂ RRawTemplate ts.val tl)
    {rows : alloc.vec.Vec cedarc_kernel.bytecode.PLink} {rl : List PLink}
    (hr : List.Forall₂ RPLink rows.val rl) (hf : RBytes f f') {r}
    (h : cedarc_kernel.relink.encode_raw_links d ts rows f = ok (.Ok r)) :
    WRel r ((rl% encodeRawLinks) d' tl rl f') := by
  unfold cedarc_kernel.relink.encode_raw_links at h
  dsimp only at h
  split at h
  · simp at h
  rename_i hsz
  have hsz' : d'.size = Wire.hashSize := by
    rw [rbytes_size hd]
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hsz
    have := congrArg (·.val) hsz
    simp [alloc.vec.Vec.len, cedarc_kernel.wire.HASH_SIZE] at this
    simp [this, Wire.hashSize]
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have e0 : RBytes b (pushBytes ByteArray.empty d') :=
    rbytes_push_bytes (by simp [RBytes, alloc.vec.Vec.new]) hd hb
  wok h b1 hb1
  wok h b2 hb2
  wok h b3 hb3
  wok h b4 hb4
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have := okOk_inj h; subst this
  have hl1 : (alloc.vec.Vec.len ts).val = tl.length := by
    simp [alloc.vec.Vec.len, ht.length_eq]
  have hl2 : (alloc.vec.Vec.len rows).val = rl.length := by
    simp [alloc.vec.Vec.len, hr.length_eq]
  obtain ⟨y1, hy1, e1⟩ := u32_wrel e0 hl1 hb1
  obtain ⟨y2, hy2, e2⟩ := enc_raw_templates_wrel e1 ht hb2
  obtain ⟨y3, hy3, e3⟩ := u32_wrel e2 hl2 hb3
  obtain ⟨y4, hy4, e4⟩ := encode_link_rows_wrel e3 hr hb4
  have hy4' : rl.foldlM (rl% encRow) y3 = .ok y4 := by
    rw [foldlM_foldE]
    rw [show (rl% encRow) = linkStep from funext fun b => funext fun l => encRow_eq b l]
    exact hy4
  rl_unfold encodeRawLinks
  simp only [hsz', ne_eq, not_true_eq_false, ↓reduceIte, Bind.bind, Except.bind, hy1, hy2, hy3,
    hy4']
  exact wrel_ok (rbytes_push_bytes e4 hf hv)

theorem encode_header_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ps : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Effect)}
    {ps' : List (PolicyID × Effect)} (hp : List.Forall₂ RHeader ps.val ps')
    (h : cedarc_kernel.relink.encode_header b ps = ok (.Ok r)) :
    WRel r ((rl% encodeHeader) b' ps') := by
  unfold cedarc_kernel.relink.encode_header at h
  wok h b1 hb1
  have hl : (alloc.vec.Vec.len ps).val = ps'.length := by
    simp [alloc.vec.Vec.len, hp.length_eq]
  obtain ⟨y1, hy1, e1⟩ := u32_wrel hb hl hb1
  have e2 := encode_policies_wrel e1 hp h
  rl_unfold encodeHeader
  simp only [Bind.bind, Except.bind, hy1]
  rw [foldlM_foldE]
  exact e2

/-- `relink_header` is `ps.take ns ++ rows.map fun r => (r.id, rowEffect ts r)`
    (`Relink.lean:334`). -/
theorem relink_header_rel {ps : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Effect)}
    {ps' : List (PolicyID × Effect)} (hp : List.Forall₂ RHeader ps.val ps') (ns : Usize)
    {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts')
    {rows : alloc.vec.Vec cedarc_kernel.bytecode.PLink} {rows' : List PLink}
    (hr : List.Forall₂ RPLink rows.val rows') {r}
    (h : cedarc_kernel.relink.relink_header ps ns ts rows = ok r) :
    List.Forall₂ RHeader r.val
      (ps'.take ns.val ++ rows'.map fun x => (x.id, (rl% rowEffect) ts' x)) := by
  have hlen := hp.length_eq
  have hlr := hr.length_eq
  unfold cedarc_kernel.relink.relink_header at h
  obtain ⟨out, ho, h⟩ := bind_eq_ok h
  generalize hL : ps'.take ns.val = L
  have hLl : L.length = min ns.val ps'.length := by rw [← hL]; simp
  obtain ⟨ys, hys, hq⟩ := map_loop (min ns.val ps'.length)
    (fun j y => ∃ h : j < L.length, RHeader y L[j])
    (fun o i => cedarc_kernel.relink.relink_header_loop0 ps ns o i) (by
      intro out i r h
      rw [cedarc_kernel.relink.relink_header_loop0.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        split at h
        · rename_i hk
          have hk' : i.val < ns.val := by simpa [UScalar.lt_equiv] using hk
          obtain ⟨⟨v, e⟩, hx, h1⟩ := bind_eq_ok h
          obtain ⟨_, hxe⟩ := index_eq_ok hx
          obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
          obtain ⟨e1, he1, h3⟩ := bind_eq_ok h2
          obtain ⟨out1, ho, h4⟩ := bind_eq_ok h3
          obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
          rw [clone_bytes_ok _ _ hv1, clone_effect_ok _ _ he1] at ho
          have hx := forall₂_get hp i.val hi (by omega)
          rw [← hxe] at hx
          refine Or.inl ⟨by omega, _, out1, i1, ⟨by omega, ?_⟩, push_eq_ok ho, add1_eq_ok hi1, h5⟩
          subst hL
          simpa [List.getElem_take] using hx
        · rename_i hk
          have hk' : ¬ i.val < ns.val := by simpa [UScalar.lt_equiv] using hk
          simp only [Result.ok.injEq] at h
          exact Or.inr ⟨by omega, h.symm⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize out ho
  generalize hM : rows'.map (fun x => (x.id, (rl% rowEffect) ts' x)) = M
  have hMl : M.length = rows'.length := by rw [← hM]; simp
  obtain ⟨zs, hzs, hq1⟩ := map_loop rows.val.length
    (fun j y => ∃ h : j < M.length, RHeader y M[j])
    (fun o i => cedarc_kernel.relink.relink_header_loop1 ts rows o i) (by
      intro out i r h
      rw [cedarc_kernel.relink.relink_header_loop1.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
        obtain ⟨e, he, h3⟩ := bind_eq_ok h2
        obtain ⟨out1, ho, h4⟩ := bind_eq_ok h3
        obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
        rw [clone_bytes_ok _ _ hv1] at ho
        have ex := forall₂_get hr i.val hi (by omega)
        have ee := row_effect_ok ht ex he
        refine Or.inl ⟨hi, _, out1, i1, ⟨by omega, ?_⟩, push_eq_ok ho, add1_eq_ok hi1, h5⟩
        subst hM
        simp only [List.getElem_map]
        exact ⟨ex.1, ee⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) out 0#usize r h
  simp only [alloc.vec.Vec.new] at hys
  rw [hzs, hys]
  rw [show min ns.val ps'.length = L.length by omega] at hq
  rw [show rows.val.length = M.length by omega] at hq1
  exact List.rel_append
    (map_loop_forall₂ (by simpa using hq) (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; exact hy))
    (map_loop_forall₂ (by simpa using hq1) (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; exact hy))

/-! ### `compileRelink` -/

theorem schema_id_eq {sid sid2 : alloc.vec.Vec Std.U8} {s s2 : ByteArray} (h1 : RBytes sid s)
    (h2 : RBytes sid2 s2) {b : Bool} (hb : cedarc_kernel.eq.bytes_eq sid sid2 = ok b)
    (ht : b = true) : (s.data == s2.data) = true := by
  have e := (bytes_eq_ok sid sid2 b hb).mp ht
  have : s.data.toList = s2.data.toList := by rw [← h1, ← h2, e]
  have : s.data = s2.data := Array.toList_inj.mp this
  simp [this]

/-- The part of the first stage after the link types are decoded (`Relink.lean:323-330`). -/
theorem compile_relink_rows_ok {sp : cedarc_kernel.relink.Split} {sp' : Split} (hs : RSplit sp sp')
    {lt : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8) × alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Name))}
    {lt' : List (List SlotID × List (List EntityType))} (hlt : List.Forall₂ RTypesEntry lt.val lt')
    {cesc : alloc.vec.Vec Std.U8} {cesc' : ByteArray} (hc : RBytes cesc cesc')
    {a : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy} {A : TemplateLinkedPolicies}
    (ha : List.Forall₂ RLink a.val A) {rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {R : List PolicyID} (hR : List.Forall₂ RStr rm.val R) {rows di}
    (h : cedarc_kernel.relink.compile_relink_rows sp lt cesc a rm = ok (.Ok (rows, di))) :
    ∃ sid' cs' added' drows' di', decodeSchema cesc' = .ok (sid', cs') ∧
      (sid'.data == sp'.md.schemaId.data) = true ∧ relinkCheck sp' A R = .ok () ∧
      A.mapM (addedRow sp'.links.templates lt' cs') = .ok added' ∧
      List.Forall₂ RPLink rows.val (sp'.links.rows.filter (fun x => !R.contains x.id) ++ added') ∧
      (sp'.links.rows.filter (fun x => !R.contains x.id) ++ added').mapM
        (digestRowOk sp'.links.templates) = .ok drows' ∧
      Wire.linksDigestInputRows drows' = .ok di' ∧ RBytes di di' := by
  have ht := hs.2.2.2.2.2.1
  have hrows := hs.2.2.2.2.2.2.1
  unfold cedarc_kernel.relink.compile_relink_rows at h
  obtain ⟨g, hg, h⟩ := bind_eq_ok h
  cases g with
  | Err _ => simp at h
  | Ok p =>
  obtain ⟨sid, cs⟩ := p
  dsimp only at h
  obtain ⟨sid', cs', hds, esid, ecs⟩ := decode_schema_rel hc hg
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  split at h
  · rename_i hbt
    wok h u0 hchk
    wok h added hadd
    obtain ⟨nrows, hnr, h⟩ := bind_eq_ok h
    wok h drows hdr
    wok h di0 hdi
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨added', hadd', eadd⟩ := added_rows_rel ht hlt ecs ha hadd
    have enr := new_rows_rel hrows hR eadd hnr
    obtain ⟨drows', hdr', edr⟩ := relink_digest_rows_ok ht enr hdr
    obtain ⟨di', hdi', edi⟩ := links_digest_input_rows_wrel edr hdi
    exact ⟨sid', cs', added', drows', di', hds, schema_id_eq esid hs.1.2.1 hb hbt,
      relink_check_ok hs ha hR hchk, hadd', enr, hdr', hdi', edi⟩
  · simp at h

/-- The first stage of `compileRelink` (`Relink.lean:316-330`). -/
theorem compile_relink_1_ok {art cesc : alloc.vec.Vec Std.U8} {art' cesc' : ByteArray}
    (hart : RBytes art art') (hc : RBytes cesc cesc')
    {a : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy} {A : TemplateLinkedPolicies}
    (ha : List.Forall₂ RLink a.val A) {rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {R : List PolicyID} (hR : List.Forall₂ RStr rm.val R) {sp rows di}
    (h : cedarc_kernel.relink.compile_relink_1 art cesc a rm = ok (.Ok (sp, rows, di))) :
    ∃ sp' sec lt' sid' cs' added' drows' di', splitPolicySet art' = .ok sp' ∧ RSplit sp sp' ∧
      sp'.md.sections.find? (·.1 == Wire.sectionLinkTypes) = some sec ∧
      decodeLinkTypes sec.2 sp'.links.templates = .ok lt' ∧
      decodeSchema cesc' = .ok (sid', cs') ∧
      (sid'.data == sp'.md.schemaId.data) = true ∧ relinkCheck sp' A R = .ok () ∧
      A.mapM (addedRow sp'.links.templates lt' cs') = .ok added' ∧
      List.Forall₂ RPLink rows.val (sp'.links.rows.filter (fun x => !R.contains x.id) ++ added') ∧
      (sp'.links.rows.filter (fun x => !R.contains x.id) ++ added').mapM
        (digestRowOk sp'.links.templates) = .ok drows' ∧
      Wire.linksDigestInputRows drows' = .ok di' ∧ RBytes di di' := by
  unfold cedarc_kernel.relink.compile_relink_1 at h
  obtain ⟨g, hg, h⟩ := bind_eq_ok h
  cases g with
  | Err _ => simp at h
  | Ok sp0 =>
  dsimp only at h
  obtain ⟨sp', hsp', hrs⟩ := split_policy_set_rel hart hg
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have eo := find_section_rel hrs.1.2.2.2 (id' := Wire.sectionLinkTypes)
    (by simp [cedarc_kernel.wire.SECTION_LINK_TYPES, Wire.sectionLinkTypes]) ho
  cases o with
  | none => simp at h
  | some k =>
  dsimp only at h
  obtain ⟨⟨x, v⟩, hx, h⟩ := bind_eq_ok h
  obtain ⟨_, hxe⟩ := index_eq_ok hx
  generalize hF : sp'.md.sections.find? (·.1 == Wire.sectionLinkTypes) = F at eo
  cases F with
  | none => exact absurd eo id
  | some sec =>
  obtain ⟨_, hsec⟩ := eo
  rw [← hxe] at hsec
  obtain ⟨g1, hg1, h⟩ := bind_eq_ok h
  cases g1 with
  | Err _ => simp at h
  | Ok lt =>
  dsimp only at h
  obtain ⟨lt', hlt', elt⟩ := decode_link_types_rel hsec.2 hrs.2.2.2.2.2.1 hg1
  obtain ⟨g2, hg2, h⟩ := bind_eq_ok h
  cases g2 with
  | Err _ => simp at h
  | Ok p =>
  obtain ⟨rows0, di0⟩ := p
  dsimp only at h
  have := okOk_inj h
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl, rfl⟩ := this
  obtain ⟨sid', cs', added', drows', di', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    compile_relink_rows_ok hrs elt hc ha hR hg2
  exact ⟨sp', sec, lt', sid', cs', added', drows', di', hsp', hrs, hF, hlt', h1, h2, h3, h4, h5,
    h6, h7, h8⟩

/-- What `cedarc relink` writes, for any hash `H` of the links digest: if stage 1
    (`compile_relink_1`) returns the split compiled policy set `sp`, the rows `rows` and the digest
    input `di`, the digest `d` holds the bytes of `H` of the bytes of `di`, and stage 2
    (`compile_relink_2`) writes `r`, then `compileRelink` (`Relink.lean:316`) returns the bytes of
    `r`. -/
theorem compile_relink_rel {art cesc : alloc.vec.Vec Std.U8} {art' cesc' : ByteArray}
    (hart : RBytes art art') (hc : RBytes cesc cesc')
    {a : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy} {A : TemplateLinkedPolicies}
    (ha : List.Forall₂ RLink a.val A) {rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {R : List PolicyID} (hR : List.Forall₂ RStr rm.val R) (H : ByteArray → ByteArray)
    {sp : cedarc_kernel.relink.Split} {rows : alloc.vec.Vec cedarc_kernel.bytecode.PLink}
    {di d r : alloc.vec.Vec Std.U8}
    (h1 : cedarc_kernel.relink.compile_relink_1 art cesc a rm = ok (.Ok (sp, rows, di)))
    (hd : ∀ y, RBytes di y → RBytes d (H y))
    (h2 : cedarc_kernel.relink.compile_relink_2 sp rows d = ok (.Ok r)) :
    WRel r (compileRelink H art' cesc' A R) := by
  obtain ⟨sp', sec, lt', sid', cs', added', drows', di', hsp, hrs, hsec, hlt, hds, hsid, hchk,
    hadd, erows, hdr, hdi, edi⟩ := compile_relink_1_ok hart hc ha hR h1
  unfold cedarc_kernel.relink.compile_relink_2 at h2
  wok h2 links hl
  obtain ⟨ns, hns, h2⟩ := bind_eq_ok h2
  obtain ⟨header, hh, h2⟩ := bind_eq_ok h2
  obtain ⟨m, hm, h2⟩ := bind_eq_ok h2
  obtain ⟨md2, hmd2, h2⟩ := bind_eq_ok h2
  wok h2 b hb
  wok h2 b1 hb1
  obtain ⟨c, hcd, h2⟩ := bind_eq_ok h2
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h2
  obtain ⟨v2, hv2, h2⟩ := bind_eq_ok h2
  wok h2 b2 hb2
  have := okOk_inj h2; subst this
  obtain ⟨hmd, hpol, hkind, hprog, hdig, hts, hrows, hforb⟩ := hrs
  obtain ⟨y, hy, ey⟩ := encode_raw_links_wrel (hd di' edi) hts erows hforb hl
  have emd := with_section_rel hmd (id' := Wire.sectionLinks)
    (by simp [cedarc_kernel.wire.SECTION_LINKS, Wire.sectionLinks]) ey hmd2
  obtain ⟨y1, hy1, e1⟩ := encode_metadata_wrel (cepa_magic_ok hm) emd hb
  have ens : ns.val = sp'.policies.length - sp'.links.rows.length := by
    rw [nat_sub_ok hns]
    simp [alloc.vec.Vec.len, hpol.length_eq, hrows.length_eq]
  have eh := relink_header_rel hpol ns hts erows hh
  rw [ens] at eh
  obtain ⟨y2, hy2, e2⟩ := encode_header_wrel e1 eh hb1
  unfold compileRelink
  simp only [Bind.bind, Except.bind, hsp, hsec]
  obtain ⟨_, lts⟩ := sec
  dsimp only
  rw [hlt]
  dsimp only
  rw [hds]
  dsimp only
  simp only [hsid, ↓reduceIte]
  rw [hchk]
  dsimp only
  rw [hadd]
  dsimp only
  rw [mapM_agree hdr]
  swap
  · intro x y e
    simp only [digestRowOk] at e
    split at e
    · rename_i t hx; simp only [Except.ok.injEq] at e; subst e; simp [hx]
    · cases e
  dsimp only
  rw [hdi]
  dsimp only
  rw [hy]
  dsimp only
  rw [hy1]
  dsimp only
  rw [hy2]
  dsimp only
  rw [← hkind]
  exact check_policy_set_size_wrel
    (rbytes_push_bytes (push_u8_lit e2 hv1 _ (kind_code_rel hcd)) hprog hv2) hb2

end CedarcProofs
