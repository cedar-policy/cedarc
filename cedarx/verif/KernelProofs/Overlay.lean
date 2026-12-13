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

import KernelProofs.IndexBuild
import KernelProofs.LinksEnd

/-!
# The entity overlay: lookups

`kernel/src/overlay.rs` holds a few entities added at request time in an `Overlay`, a
`SortedIndex` that is not sorted: entries `0..k` are the added entities, the entries after them
are the ancestor keys they name. `OvSem ov es_a ds addrs us` says the overlay holds the entities
`es_a`, with the added UIDs `us`, in this order.

* `IxOK0`: `IxOK` without `sorted`. The overlay is searched linearly, so the order does not
  matter to `find` and `is_ancestor`.
* `ov_find_spec`, `ov_is_ancestor_spec`: `Overlay::find` and `Overlay::is_ancestor`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace KernelProofs.Overlay

open KernelProofs KernelProofs.Index KernelProofs.IndexBuild

/-! ### The overlay as the kernel holds it -/

/-- The overlay holds the entities `es_a`, added in the order `us`, with the data `ds` whose
    records are at `addrs`. The first `k` entries are the added entities (`key`, `data`,
    `attrs`, `tags`), the ancestor run of each lists the keys of its ancestors (`anc`). -/
structure OvSem (ov : overlay.Overlay) (es_a : Entities) (ds : List EntityData)
    (addrs : List (Std.U32 × Std.U32)) (us : List EntityUID) : Prop where
  ixok    : IxOK0 ov.ix
  lens    : ds.length = us.length ∧ addrs.length = us.length
  kk      : ov.k.val = us.length
  k_le    : us.length ≤ 16 ∧ us.length ≤ N ov.ix
  small   : ov.nbase.val + us.length < 2^32 - 1
  nodup   : us.Nodup
  find    : ∀ j (hj : j < us.length), es_a.find? us[j] = some (ds[j]'(by omega))
  all     : ∀ u d, es_a.find? u = some d → u ∈ us
  key     : ∀ j (hj : j < us.length), kb ov.ix j = ukb us[j]
  data    : ∀ j (hj : j < us.length), hasData ov.ix j = true
  attrs   : ∀ j (hj : j < us.length), ov.ix.attrs.val.getD j 0#u32 = (addrs[j]'(by omega)).1
  tags    : ∀ j (hj : j < us.length), ov.ix.tags.val.getD j 0#u32 = (addrs[j]'(by omega)).2
  anc     : ∀ j (hj : j < us.length) u', u' ∈ (ds[j]'(by omega)).ancestors ↔
              ∃ t, ast ov.ix j ≤ t ∧ t < ast ov.ix (j + 1) ∧ kb ov.ix (anc ov.ix t) = ukb u'

/-! ### `find` -/

/-- The scan of `find` from `j` to `k`: it returns the first `i ≥ j` whose key is the query. -/
theorem find_loop_spec (ix : index.SortedIndex) (h : IxOK0 ix) (s : alloc.vec.Vec Std.U8)
    (o n : Std.Usize) (hq : o.val + n.val ≤ s.length) (hq8 : 8 ≤ n.val) (q : Std.U64)
    (hqf : q.val = (fpOf (vbytes s o.val n.val)).toNat) (k j : Std.Usize) (hk : k.val ≤ N ix)
    (hj : j.val ≤ k.val)
    (hL : ∀ i < j.val, kb ix i ≠ vbytes s o.val n.val) :
    overlay.Overlay.find_loop ix s o n q k j ⦃ r =>
      match r with
      | some id => id.val < k.val ∧ kb ix id.val = vbytes s o.val n.val
      | none => ∀ i < k.val, kb ix i ≠ vbytes s o.val n.val ⦄ := by
  rw [overlay.Overlay.find_loop.eq_1]
  split
  · rename_i hlt
    have hjN : j.val < N ix := by scalar_tac
    step with cmp_at_spec ix j q s o n (by have := h.small; omega) (h.key_in hjN)
      (h.fp_ok _ hjN) hq hq8 hqf as ⟨c, hc⟩
    split
    · rename_i hc1
      have he : kview (kb ix j.val) = kview (vbytes s o.val n.val) :=
        cmpN_eq_one.mp (by rw [← hc, hc1]; rfl)
      have he' := kview_inj (by rw [h.kb_length hjN]; exact h.key8 _ hjN) he
      step as ⟨r, hr⟩
      have : r.val = j.val := by have := h.small; scalar_tac
      rw [this]; exact ⟨hlt, he'⟩
    · rename_i hc1
      step as ⟨j1, hj1⟩
      apply find_loop_spec ix h s o n hq hq8 q hqf k j1 hk (by scalar_tac)
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (hj1 ▸ hi)) with e | e
      · rw [e]
        intro hkb
        apply hc1
        have : c.val = 1 := by
          rw [hc, hkb]; exact cmpN_eq_one.mpr rfl
        scalar_tac
      · exact hL i (by scalar_tac)
  · rename_i hge
    simp only [WP.spec_ok]
    intro i hi
    exact hL i (by scalar_tac)
termination_by k.val - j.val
decreasing_by all_goals scalar_decr_tac

/-- `Overlay::find`: a key of the query's bytes among the first `k` entries. -/
theorem find_spec0 (ov : overlay.Overlay) (h : IxOK0 ov.ix) (hk : ov.k.val ≤ N ov.ix)
    (s : alloc.vec.Vec Std.U8) (o n : Std.Usize) (hq : o.val + n.val ≤ s.length)
    (hq8 : 8 ≤ n.val) :
    overlay.Overlay.find ov s o n ⦃ r =>
      match r with
      | some id => id.val < ov.k.val ∧ kb ov.ix id.val = qb s o n
      | none => ∀ i < ov.k.val, kb ov.ix i ≠ qb s o n ⦄ := by
  unfold overlay.Overlay.find
  step as ⟨q, hq'⟩
  step as ⟨k, hk'⟩
  have hkv : k.val = ov.k.val := by scalar_tac
  have := find_loop_spec ov.ix h s o n hq hq8 q hq' k 0#usize (by omega) (by simp)
    (by intro i hi; simp at hi)
  apply WP.spec_mono this
  intro r hr
  cases r with
  | none => intro i hi; exact hr i (by omega)
  | some id => exact ⟨by omega, hr.2⟩

theorem ov_find_spec {ov : overlay.Overlay} {es_a : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID} (hs : OvSem ov es_a ds addrs us)
    (s : alloc.vec.Vec Std.U8) (o n : Std.Usize) (hq : o.val + n.val ≤ s.length)
    (hq8 : 8 ≤ n.val) :
    overlay.Overlay.find ov s o n ⦃ r =>
      match r with
      | some j => ∃ (hj : j.val < us.length), ukb us[j.val] = qb s o n
      | none => ∀ j (hj : j < us.length), ukb us[j] ≠ qb s o n ⦄ := by
  apply WP.spec_mono (find_spec0 ov hs.ixok (by have := hs.kk; have := hs.k_le; omega) s o n hq hq8)
  intro r hr
  cases r with
  | none =>
    intro j hj
    rw [← hs.key j hj]
    exact hr j (by rw [hs.kk]; exact hj)
  | some id =>
    obtain ⟨h1, h2⟩ := hr
    have hj : id.val < us.length := by rw [← hs.kk]; exact h1
    exact ⟨hj, by rw [← hs.key _ hj]; exact h2⟩

/-! ### `is_ancestor` -/

/-- The scan of `is_ancestor` over the ancestor run, from `t` to `hi`. -/
theorem is_ancestor_loop_spec (ix : index.SortedIndex) (h : IxOK0 ix) (s : alloc.vec.Vec Std.U8)
    (o n : Std.Usize) (hq : o.val + n.val ≤ s.length) (hq8 : 8 ≤ n.val) (q : Std.U64)
    (hqf : q.val = (fpOf (vbytes s o.val n.val)).toNat) (hi t : Std.Usize)
    (hhi : hi.val ≤ ix.ancs.length) (hid : ∀ j, t.val ≤ j → j < hi.val → anc ix j < N ix) :
    overlay.Overlay.is_ancestor_loop ix.keys ix.starts ix.fps ix.has_data ix.attrs ix.tags
      ix.anc_start ix.ancs s o n hi q t ⦃ r =>
      r = true ↔ ∃ j, t.val ≤ j ∧ j < hi.val ∧ kb ix (anc ix j) = vbytes s o.val n.val ⦄ := by
  rw [overlay.Overlay.is_ancestor_loop.eq_1]
  split
  · rename_i hlt
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    have ea : a'.val = anc ix t.val := by
      simp only [anc, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by scalar_tac : t.val < ix.ancs.val.length),
        Option.getD_some, ha', ha]
      scalar_tac
    have haN : a'.val < N ix := ea ▸ hid t.val (le_refl _) hlt
    step with cmp_at_spec ix a' q s o n (by have := h.small; omega) (h.key_in haN)
      (h.fp_ok _ haN) hq hq8 hqf as ⟨c, hc⟩
    rw [ea] at hc haN
    split
    · rename_i hc1
      have he : kview (kb ix (anc ix t.val)) = kview (vbytes s o.val n.val) :=
        cmpN_eq_one.mp (by rw [← hc, hc1]; rfl)
      have he' := kview_inj (by rw [h.kb_length haN]; exact h.key8 _ haN) he
      simp only [WP.spec_ok, true_iff]
      exact ⟨t.val, le_refl _, hlt, he'⟩
    · rename_i hc1
      step as ⟨t1, ht1⟩
      apply WP.spec_mono (is_ancestor_loop_spec ix h s o n hq hq8 q hqf hi t1 hhi
        (fun j hj1 hj2 => hid j (by scalar_tac) hj2))
      intro r hr
      rw [hr]
      constructor
      · rintro ⟨j, hj1, hj2, hj3⟩
        exact ⟨j, by scalar_tac, hj2, hj3⟩
      · rintro ⟨j, hj1, hj2, hj3⟩
        rcases Nat.eq_or_lt_of_le hj1 with e | e
        · exfalso
          apply hc1
          have : c.val = 1 := by
            rw [hc, e, hj3]; exact cmpN_eq_one.mpr rfl
          scalar_tac
        · exact ⟨j, by scalar_tac, hj2, hj3⟩
  · rename_i hge
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj1 hj2
    scalar_tac
termination_by hi.val - t.val
decreasing_by all_goals scalar_decr_tac

/-- `Overlay::is_ancestor` on entry `j < k`. -/
theorem is_ancestor_spec0 (ov : overlay.Overlay) (h : IxOK0 ov.ix) (j : Std.Usize)
    (hj : j.val < ov.k.val) (hk : ov.k.val ≤ N ov.ix) (s : alloc.vec.Vec Std.U8) (o n : Std.Usize)
    (hq : o.val + n.val ≤ s.length) (hq8 : 8 ≤ n.val) :
    overlay.Overlay.is_ancestor ov j s o n ⦃ b =>
      b = true ↔ ∃ t, ast ov.ix j.val ≤ t ∧ t < ast ov.ix (j.val + 1) ∧
        kb ov.ix (anc ov.ix t) = qb s o n ⦄ := by
  unfold overlay.Overlay.is_ancestor
  have hsm := h.small
  have hjN : j.val < N ov.ix := by omega
  have hrun := h.run_in hjN
  step as ⟨i, hi⟩
  have hi' : i.val = ov.k.val := by scalar_tac
  rw [ite_eq_right (by scalar_tac)]
  step as ⟨a1, ha1⟩
  step as ⟨lo0, hlo0⟩
  step as ⟨i2, hi2⟩
  step as ⟨b1, hb1⟩
  step as ⟨hi0, hhi0⟩
  have elo : lo0.val = ast ov.ix j.val := by simp only [ast, hlo0, ha1]; scalar_tac
  have ehi : hi0.val = ast ov.ix (j.val + 1) := by
    simp only [ast, hhi0, hb1]
    have : i2.val = j.val + 1 := by scalar_tac
    rw [this]; scalar_tac
  rw [ite_eq_left (by simp only [alloc.vec.Vec.len]; scalar_tac)]
  simp only [bind_ok]
  step as ⟨q, hq'⟩
  apply WP.spec_mono (is_ancestor_loop_spec ov.ix h s o n hq hq8 q hq' hi0 lo0
    (by omega) (fun t ht1 ht2 => (h.ancs_ok j.val hjN t (by omega) (by omega)).1))
  intro r hr
  rw [hr, elo, ehi]

theorem ov_is_ancestor_spec {ov : overlay.Overlay} {es_a : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID} (hs : OvSem ov es_a ds addrs us)
    (j : Std.Usize) (hj : j.val < us.length) (s : alloc.vec.Vec Std.U8) (o n : Std.Usize)
    (hq : o.val + n.val ≤ s.length) (hq8 : 8 ≤ n.val) :
    overlay.Overlay.is_ancestor ov j s o n ⦃ b =>
      b = true ↔ ∃ t, ast ov.ix j.val ≤ t ∧ t < ast ov.ix (j.val + 1) ∧
        kb ov.ix (anc ov.ix t) = qb s o n ⦄ :=
  is_ancestor_spec0 ov hs.ixok j (by rw [hs.kk]; exact hj)
    (by have := hs.kk; have := hs.k_le; omega) s o n hq hq8

/-! ### An id the index returns is in range -/

theorem indexEI_entity_lt {ix : index.SortedIndex} (h : IxOK ix) {a : Std.U32} {u : EntityUID}
    {s : alloc.vec.Vec Std.U8} {o n : Std.Usize} (hk : KeyAt s o n u) {id : Std.U32}
    (he : Index.EI.entity ix a s o n = ok (some id)) : id.val < N ix := by
  obtain ⟨hq, hq8⟩ := keyAt_bounds hk
  have H := entity_spec ix h a s o n hq hq8
  have he' : index.SortedIndex.Insts.Cedarx_kernelExecEntities.entity ix a s o n = ok (some id) := he
  rw [he', WP.spec_ok] at H
  exact H.1

/-! ### The combined map and the closure -/

/-- `es` is `es_b` with `es_a` added: a lookup finds the added entity first. The three maps are
    sorted maps without a shadowed key (`WellFormed`), because `checkEntities` folds over `toList`
    and not over `find?`. The last conjunct fixes `toList`. -/
def Overlays (es_b es_a es : Entities) : Prop :=
  Map.WellFormed es_b ∧ Map.WellFormed es_a ∧ Map.WellFormed es ∧
  (∀ u, es.find? u = (match es_a.find? u with | some d => some d | none => es_b.find? u)) ∧
  (∀ p, p ∈ es.toList ↔ p ∈ es_a.toList ∨ (p ∈ es_b.toList ∧ es_a.find? p.1 = none))

/-- An added key is not an entity of the base (the kernel's rule 5). -/
def Disjoint (es_b es_a : Entities) : Prop :=
  ∀ u d, es_a.find? u = some d → es_b.find? u = none

/-- `w` is an ancestor of the added entity `j`: one of its direct parents `ps[j]`, or an ancestor in
    the base of a direct parent that is a base entity. Rule 9 makes this the whole closure: no
    direct parent is an added entity, so no path goes through one. -/
def OvAnc (es_b : Entities) (us : List EntityUID) (ps : List (List EntityUID)) (j : Nat)
    (w : EntityUID) : Prop :=
  ∃ (hj : j < us.length), w ∈ ps[j]! ∨ ∃ p ∈ ps[j]!, ∃ d, es_b.find? p = some d ∧ w ∈ d.ancestors

/-- Rule 9 as the later proofs use it: no direct parent of an added entity is an added UID. -/
def NoAddedParents (us : List EntityUID) (ps : List (List EntityUID)) : Prop :=
  ∀ j (hj : j < us.length), ∀ p ∈ ps[j]!, p ∉ us

/-- The shape of a `KEntities` that phase 0 of `prepare_overlay` accepts (`fe_shape_ok`). -/
def FeShape (fe : build_index.KEntities) : Prop :=
  0 < fe.off.length ∧ fe.off.length - 1 < 2^32 - 2 ∧ fe.buf.length ≤ 2^32 - 1 ∧
  (∀ t < fe.off.length - 1, gv fe.off t ≤ gv fe.off (t + 1) ∧ gv fe.off (t + 1) ≤ fe.buf.length ∧
      8 ≤ gv fe.off (t + 1) - gv fe.off t) ∧
  fe.tags.length = fe.attrs.length ∧ fe.attrs.length ≤ fe.off.length - 1 ∧
  fe.pst.length = fe.attrs.length + 1 ∧
  (∀ k < fe.attrs.length, gv fe.pst k ≤ gv fe.pst (k + 1)) ∧
  fe.attrs.length ≤ gv fe.pst 0 ∧ gv fe.pst fe.attrs.length ≤ fe.off.length - 1

/-- The direct-parent relation: `KRel` without the map `es` and with the direct parents `ps`.
    `par_len`: one range entry per element of `ps[k]`, so rule 4 counts duplicates. -/
structure KDirect (fe : build_index.KEntities) (addrs : List (Std.U32 × Std.U32))
    (us : List EntityUID) (ps : List (List EntityUID)) : Prop where
  len_addrs : addrs.length = fe.attrs.length
  len_us : us.length = fe.attrs.length
  len_ps : ps.length = fe.attrs.length
  key : ∀ k (hk : k < fe.attrs.length), ib fe.buf fe.off k = ukb (us[k]'(by omega))
  attrs : ∀ k (hk : k < fe.attrs.length),
    (fe.attrs.val[k]'(by scalar_tac)) = (addrs[k]'(by omega)).1
  tags : ∀ k (hk : k < fe.attrs.length), fe.tags.val.getD k 0#u32 = (addrs[k]'(by omega)).2
  par_len : ∀ k (hk : k < fe.attrs.length),
    (ps[k]!).length = gv fe.pst (k + 1) - gv fe.pst k
  par : ∀ k t, gv fe.pst k ≤ t → t < gv fe.pst (k + 1) →
    ∃ u ∈ ps[k]!, ib fe.buf fe.off t = ukb u
  par' : ∀ k u, u ∈ ps[k]! →
    ∃ t, gv fe.pst k ≤ t ∧ t < gv fe.pst (k + 1) ∧ ib fe.buf fe.off t = ukb u

/-- `KDirect` plus the map `es_a`: exactly `us ↦ ds`. -/
structure KRelDirect (fe : build_index.KEntities) (es_a : Entities) (ds : List EntityData)
    (addrs : List (Std.U32 × Std.U32)) (us : List EntityUID) (ps : List (List EntityUID)) :
    Prop extends KDirect fe addrs us ps where
  len_ds : ds.length = fe.attrs.length
  find : ∀ k (hk : k < fe.attrs.length), es_a.find? (us[k]'(by omega)) = some (ds[k]'(by omega))
  all : ∀ u d, es_a.find? u = some d → u ∈ us

end KernelProofs.Overlay
