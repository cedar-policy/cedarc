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

import CedarxProofs.IndexItems

/-!
# The hash table of `first_items`

`first_items ks` returns `first` with `first[t]` the least item with the key bytes of item `t`
(`first_items_spec`), for the items of a `KeysOK` set. The hash table has `2 * n + 1` slots and
linear probing; the proof keeps three facts about the table after each item:

* a slot holds `NONE` or a representative (an item `s` with `first[s] = s`), each representative
  is in one slot, and
* from the slot `hslot s` of the hash of a representative `s` to its slot, every slot is
  occupied,

so that the probe of an item with the key bytes of `s` reaches `s` before a free slot. The probe
stops within `cap` steps because fewer than `cap` slots are occupied.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed

namespace CedarxProofs.IndexBuild

open CedarxProofs.Index

/-- The number of slots of the table of `first_items`. -/
def cap (ks : build_index.Keys) : Nat := 2 * ni ks + 1

/-- The slot where the probe of item `t` starts. -/
def hslot (ks : build_index.Keys) (t : Nat) : Nat :=
  (hashOf (ib ks.buf ks.off t)).toNat % cap ks

theorem succ_mod_cyc (x c : Nat) (hc : 0 < c) :
    (if x % c + 1 < c then x % c + 1 else 0) = (x + 1) % c := by
  have h1 := Nat.mod_lt x hc
  have hx := Nat.div_add_mod x c
  have e : x + 1 = c * (x / c) + (x % c + 1) := by omega
  split
  · rename_i h
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  · rename_i h
    have e2 : x + 1 = c * (x / c + 1) := by rw [Nat.mul_add]; omega
    rw [e2, Nat.mul_mod_right]

/-- The table holds `NONE` or items of `ks`, and has `cap ks` slots. -/
def TabOK (ks : build_index.Keys) (table : alloc.vec.Vec Std.U32) : Prop :=
  table.length = cap ks ∧ ∀ k < cap ks, gv table k = 2^32 - 1 ∨ gv table k < ni ks

/-- The probe of `first_items`, from the slot `(hslot ks t + j) % cap ks`: it stops at the first slot
    that is free (it sets it to `t`) or holds an item with the bytes of `t` (it returns that item),
    and all the slots before are occupied by items with other bytes. A free slot ahead guarantees
    the probe stops within the fuel. -/
theorem probe_zero (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U64)
    (cp : Std.Usize) (table : alloc.vec.Vec Std.U32) (t slot : Std.Usize) (f : Std.U32) :
    build_index.first_items_loop0_loop0 v v1 v2 cp table t slot f 0#usize = ok (table, f) := by
  rw [build_index.first_items_loop0_loop0.eq_1]
  simp

theorem probe_spec (ks : build_index.Keys) (h : KeysOK ks) (cp : Std.Usize)
    (hcp : cp.val = cap ks) (hmx : cap ks + 1 ≤ Usize.max) (table : alloc.vec.Vec Std.U32) (t : Std.Usize) (ht : t.val < ni ks)
    (htab : TabOK ks table) (slot : Std.Usize) (f : Std.U32) (fuel : Std.Usize) (j : Nat)
    (hj : j ≤ cap ks) (hsl : slot.val = (hslot ks t.val + j) % cap ks)
    (hfuel : fuel.val = cap ks - j)
    (hpre : ∀ i < j, gv table ((hslot ks t.val + i) % cap ks) ≠ 2^32 - 1 ∧
      ib ks.buf ks.off (gv table ((hslot ks t.val + i) % cap ks)) ≠ ib ks.buf ks.off t.val)
    (hnone : ∃ i, j ≤ i ∧ i < cap ks ∧ gv table ((hslot ks t.val + i) % cap ks) = 2^32 - 1) :
    build_index.first_items_loop0_loop0 ks.buf ks.off ks.fp cp table t slot f fuel ⦃ r =>
      ∃ i, j ≤ i ∧ i < cap ks ∧
        (∀ i' < i, gv table ((hslot ks t.val + i') % cap ks) ≠ 2^32 - 1 ∧
          ib ks.buf ks.off (gv table ((hslot ks t.val + i') % cap ks)) ≠ ib ks.buf ks.off t.val) ∧
        ((gv table ((hslot ks t.val + i) % cap ks) = 2^32 - 1 ∧
          r.1.val = table.val.set ((hslot ks t.val + i) % cap ks) (UScalar.cast .U32 t) ∧ r.2 = f) ∨
         (gv table ((hslot ks t.val + i) % cap ks) ≠ 2^32 - 1 ∧ r.1 = table ∧
          r.2.val = gv table ((hslot ks t.val + i) % cap ks) ∧
          ib ks.buf ks.off (gv table ((hslot ks t.val + i) % cap ks)) = ib ks.buf ks.off t.val)) ⦄ := by
  rw [build_index.first_items_loop0_loop0.eq_1]
  have hcpos : 0 < cap ks := by simp [cap]
  have htl : t.val < 2^32 := by have := h.small; omega
  obtain ⟨i0, hi0, hi0c, hi0n⟩ := hnone
  split
  · rename_i hf
    obtain ⟨fuel1, hfe, hfv⟩ := of_spec (Usize.sub_spec (x := fuel) (y := 1#usize) (by scalar_tac))
    rw [hfe, bind_ok]
    have hjc : j < cap ks := by scalar_tac
    have hslt : slot.val < table.val.length := by
      have := htab.1; simp only [alloc.vec.Vec.length] at this
      rw [hsl, this]; exact Nat.mod_lt _ hcpos
    rw [idx_some (List.getElem?_eq_getElem hslt), bind_ok]
    have hev : (table.val[slot.val]'hslt).val = gv table ((hslot ks t.val + j) % cap ks) := by
      rw [← hsl]; simp [gv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hslt]
    split
    · rename_i hn
      have hn' : gv table ((hslot ks t.val + j) % cap ks) = 2^32 - 1 := by
        rw [← hev, hn, none_val]
      rw [idx_mut_of hslt]
      simp only [bind_ok, lift]
      simp only [probe_zero]
      show WP.spec (ok (alloc.vec.Vec.set table slot (UScalar.cast .U32 t), f)) _
      simp only [WP.spec_ok]
      refine ⟨j, le_refl _, hjc, fun i' hi' => hpre i' hi', Or.inl ⟨hn', ?_, trivial⟩⟩
      rw [alloc.vec.Vec.set_val_eq, hsl]
    · rename_i hn
      have hn' : gv table ((hslot ks t.val + j) % cap ks) ≠ 2^32 - 1 := by
        rw [← hev]; intro hc
        apply hn; apply UScalar.eq_of_val_eq; rw [hc, none_val]
      have hlt : gv table ((hslot ks t.val + j) % cap ks) < ni ks := by
        have := (htab.2 ((hslot ks t.val + j) % cap ks) (Nat.mod_lt _ hcpos)); omega
      simp only [lift, bind_ok]
      have hel : (table.val[slot.val]'hslt).val < ni ks := by rw [hev]; exact hlt
      have htv : (UScalar.cast .U32 t).val = t.val := by
        simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt htl
      obtain ⟨r, hr, hrp⟩ := of_spec (item_cmp_spec h (table.val[slot.val]'hslt) (UScalar.cast .U32 t)
        hel (by rw [htv]; exact ht))
      rw [hr, bind_ok]
      have hr1 := item_cmp_eq_one h hel (by rw [htv]; exact ht) hr
      rw [htv] at hr1
      rw [hev] at hr1
      split
      · rename_i h1
        rw [probe_zero]
        simp only [WP.spec_ok]
        have h1' : r.val = 1 := by rw [h1]; rfl
        refine ⟨j, le_refl _, hjc, fun i' hi' => hpre i' hi', Or.inr ⟨hn', trivial, ?_, hr1.mp h1'⟩⟩
        rw [hev]
      · rename_i h1
        have h1' : r.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        have hne : ib ks.buf ks.off (gv table ((hslot ks t.val + j) % cap ks)) ≠ ib ks.buf ks.off t.val :=
          fun e => h1' (hr1.mpr e)
        obtain ⟨i2, hi2, hi2v⟩ := of_spec (Usize.add_spec (x := slot) (y := 1#usize)
          (by have := Nat.mod_lt (hslot ks t.val + j) hcpos; scalar_tac))
        rw [hi2, bind_ok]
        have hsucc := succ_mod_cyc (hslot ks t.val + j) (cap ks) hcpos
        have hpre' : ∀ i < j + 1, gv table ((hslot ks t.val + i) % cap ks) ≠ 2^32 - 1 ∧
            ib ks.buf ks.off (gv table ((hslot ks t.val + i) % cap ks)) ≠ ib ks.buf ks.off t.val := by
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact hpre i hi
          · exact ⟨hn', hne⟩
        have hnone' : ∃ i, j + 1 ≤ i ∧ i < cap ks ∧
            gv table ((hslot ks t.val + i) % cap ks) = 2^32 - 1 := by
          refine ⟨i0, ?_, hi0c, hi0n⟩
          rcases Nat.lt_or_ge j i0 with h' | h'
          · omega
          · have : i0 = j := by omega
            subst this; exact absurd hi0n hn'
        have hfuel' : fuel1.val = cap ks - (j + 1) := by scalar_tac
        split
        · rename_i hlt2
          apply WP.spec_mono (probe_spec ks h cp hcp hmx table t ht htab i2 f fuel1 (j + 1)
            (by omega) (by rw [hi2v, hsl, ← Nat.add_assoc, ← hsucc, ite_eq_left (by scalar_tac)]; simp) hfuel' hpre' hnone')
          intro r hr
          obtain ⟨i, hji, hic, hall, hcase⟩ := hr
          exact ⟨i, by omega, hic, hall, hcase⟩
        · rename_i hlt2
          apply WP.spec_mono (probe_spec ks h cp hcp hmx table t ht htab 0#usize f fuel1 (j + 1)
            (by omega) (by rw [← Nat.add_assoc, ← hsucc, ite_eq_right (by scalar_tac)]; rfl) hfuel' hpre' hnone')
          intro r hr
          obtain ⟨i, hji, hic, hall, hcase⟩ := hr
          exact ⟨i, by omega, hic, hall, hcase⟩
  · exfalso
    have : fuel.val = 0 := by scalar_tac
    omega
termination_by cap ks - j
decreasing_by all_goals omega

/-! ### The invariant of the outer loop -/

/-- After the items `0..t` of `ks`: `first` holds, for each of them, the least item with its key
    bytes; the table holds the items that are their own first item, each in one slot, and the
    slots from the start slot of each of them to its slot are occupied. -/
structure FirstInv (ks : build_index.Keys) (t : Nat) (first table : alloc.vec.Vec Std.U32) : Prop where
  flen : first.length = t
  tab : TabOK ks table
  t_le : t ≤ ni ks
  f_le : ∀ s < t, gv first s ≤ s
  f_key : ∀ s < t, ib ks.buf ks.off (gv first s) = ib ks.buf ks.off s
  f_min : ∀ s < t, ∀ r ≤ s, ib ks.buf ks.off r = ib ks.buf ks.off s → gv first s ≤ r
  slot_rep : ∀ k < cap ks, gv table k = 2^32 - 1 ∨ (gv table k < t ∧ gv first (gv table k) = gv table k)
  rep_slot : ∀ s < t, gv first s = s → ∃ d < cap ks, gv table ((hslot ks s + d) % cap ks) = s ∧
    ∀ j ≤ d, gv table ((hslot ks s + j) % cap ks) ≠ 2^32 - 1
  inj : ∀ k < cap ks, ∀ k' < cap ks, gv table k = gv table k' → gv table k ≠ 2^32 - 1 → k = k'

theorem FirstInv.rep {ks : build_index.Keys} {t : Nat} {first table : alloc.vec.Vec Std.U32}
    (I : FirstInv ks t first table) {r : Nat} (hr : r < t) : gv first (gv first r) = gv first r := by
  have h1 := I.f_le r hr
  have h2 := I.f_key r hr
  have h3 := I.f_le (gv first r) (by omega)
  have h4 := I.f_key (gv first r) (by omega)
  have h5 := I.f_min r hr (gv first (gv first r)) (by omega) (h4.trans h2)
  omega

theorem FirstInv.rep_unique {ks : build_index.Keys} {t : Nat} {first table : alloc.vec.Vec Std.U32}
    (I : FirstInv ks t first table) {a b : Nat} (ha : a < t) (hb : b < t) (hfa : gv first a = a)
    (hfb : gv first b = b) (e : ib ks.buf ks.off a = ib ks.buf ks.off b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have := I.f_min b hb a (by omega) e
    omega
  · exact h
  · have := I.f_min a ha b (by omega) e.symm
    omega

/-- A free slot exists while fewer than `ni` items are in the table. -/
theorem FirstInv.exists_none {ks : build_index.Keys} {t : Nat} {first table : alloc.vec.Vec Std.U32}
    (I : FirstInv ks t first table) (ht : t < ni ks) :
    ∃ k < cap ks, gv table k = 2^32 - 1 := by
  by_contra hcon
  push Not at hcon
  have hmap : ∀ k ∈ Finset.range (cap ks), gv table k ∈ Finset.range t := by
    intro k hk
    rw [Finset.mem_range] at hk ⊢
    rcases I.slot_rep k hk with h | ⟨h, -⟩
    · exact absurd h (hcon k hk)
    · exact h
  have hinj : Set.InjOn (gv table) (Finset.range (cap ks) : Set Nat) := by
    intro k hk k' hk' e
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    exact I.inj k hk k' hk' e (hcon k hk)
  have := Finset.card_le_card_of_injOn _ hmap hinj
  simp only [Finset.card_range, cap] at this
  omega

/-- The probe of item `t` ended at a free slot: no earlier item has its key bytes. -/
theorem FirstInv.none_of_probe {ks : build_index.Keys} {t : Nat} {first table : alloc.vec.Vec Std.U32}
    (I : FirstInv ks t first table) {i : Nat}
    (hpre : ∀ i' < i, gv table ((hslot ks t + i') % cap ks) ≠ 2^32 - 1 ∧
      ib ks.buf ks.off (gv table ((hslot ks t + i') % cap ks)) ≠ ib ks.buf ks.off t)
    (hfree : gv table ((hslot ks t + i) % cap ks) = 2^32 - 1) {r : Nat} (hr : r < t) :
    ib ks.buf ks.off r ≠ ib ks.buf ks.off t := by
  intro e
  set r0 := gv first r with hr0
  have hr0t : r0 < t := by have := I.f_le r hr; omega
  have hrep : gv first r0 = r0 := I.rep hr
  have hk0 : ib ks.buf ks.off r0 = ib ks.buf ks.off t := (I.f_key r hr).trans e
  obtain ⟨d, hd, hdv, hdall⟩ := I.rep_slot r0 hr0t hrep
  have hh : hslot ks r0 = hslot ks t := by simp only [hslot, hk0]
  rw [hh] at hdv hdall
  rcases lt_or_ge d i with h | h
  · exact (hpre d h).2 (by rw [hdv]; exact hk0)
  · exact hdall i h hfree

/-- The probe of item `t` ended at an item `m` with its key bytes: `m` is the least such item. -/
theorem FirstInv.match_of_probe {ks : build_index.Keys} {t : Nat} {first table : alloc.vec.Vec Std.U32}
    (I : FirstInv ks t first table) {m : Nat} (hm : m < t) (hmr : gv first m = m)
    (hk : ib ks.buf ks.off m = ib ks.buf ks.off t) {r : Nat} (hr : r ≤ t)
    (e : ib ks.buf ks.off r = ib ks.buf ks.off t) : m ≤ r := by
  rcases Nat.lt_or_ge r t with h | h
  · have hr0t : gv first r < t := by have := I.f_le r h; omega
    have hrep : gv first (gv first r) = gv first r := I.rep h
    have hk0 : ib ks.buf ks.off (gv first r) = ib ks.buf ks.off t := (I.f_key r h).trans e
    have := I.rep_unique hm hr0t hmr hrep (hk.trans hk0.symm)
    have := I.f_le r h
    omega
  · omega

theorem gv_listset (v w : alloc.vec.Vec Std.U32) (p : Nat) (y : Std.U32) (hw : w.val = v.val.set p y)
    (k : Nat) : gv w k = if k = p ∧ p < v.length then y.val else gv v k := by
  simp only [gv, hw, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : p = k
  · subst h1
    by_cases h2 : p < v.length
    · have : p < v.val.length := h2
      simp [this]
    · have : ¬ p < v.val.length := h2
      simp [this]
  · have : ¬ (k = p ∧ p < v.length) := fun h => h1 h.1.symm
    simp [h1, this]

/-- The probe of item `t` ended at a free slot `sl`, which is set to `t`; `first` gets `t`. -/
theorem FirstInv.step_none {ks : build_index.Keys} {t : Nat} {first table : alloc.vec.Vec Std.U32}
    (I : FirstInv ks t first table) (ht : t < ni ks) (hsm : ni ks + 1 < 2^32) {i : Nat} (hic : i < cap ks)
    (hpre : ∀ i' < i, gv table ((hslot ks t + i') % cap ks) ≠ 2^32 - 1 ∧
      ib ks.buf ks.off (gv table ((hslot ks t + i') % cap ks)) ≠ ib ks.buf ks.off t)
    (hfree : gv table ((hslot ks t + i) % cap ks) = 2^32 - 1)
    {x : Std.U32} (hx : x.val = t) {table1 first1 : alloc.vec.Vec Std.U32}
    (ht1 : table1.val = table.val.set ((hslot ks t + i) % cap ks) x)
    (hf1 : first1.val = first.val ++ [x]) : FirstInv ks (t + 1) first1 table1 := by
  have hcpos : 0 < cap ks := by simp [cap]
  have hsl : (hslot ks t + i) % cap ks < cap ks := Nat.mod_lt _ hcpos
  have htl := I.tab.1
  have hlen1 : table1.length = cap ks := by
    simp only [alloc.vec.Vec.length, ht1, List.length_set]; exact htl
  have hg1 : ∀ s, gv first1 s = if s < t then gv first s else if s = t then t else 0 := by
    intro s; rw [gv_push first first1 x hf1 s, I.flen, hx]
  have hg2 : ∀ k, gv table1 k = if k = (hslot ks t + i) % cap ks then t else gv table k := by
    intro k; rw [gv_listset table table1 _ x ht1 k]
    have : (hslot ks t + i) % cap ks < table.length := by rw [htl]; exact hsl
    simp [this, hx]
  have hlen : first1.length = t + 1 := by
    simp only [alloc.vec.Vec.length, hf1, List.length_append, List.length_singleton]
    have := I.flen; simp only [alloc.vec.Vec.length] at this; omega
  have hnone : ∀ r < t, ib ks.buf ks.off r ≠ ib ks.buf ks.off t := fun r hr =>
    I.none_of_probe hpre hfree hr
  have htn : t ≠ 2^32 - 1 := by omega
  refine ⟨hlen, ⟨hlen1, fun k hk => ?_⟩, by omega, fun s hs => ?_, fun s hs => ?_, fun s hs r hrs hre => ?_,
    fun k hk => ?_, fun s hs hfs => ?_, fun k hk k' hk' e hne => ?_⟩
  · rw [hg2]; by_cases h1 : k = (hslot ks t + i) % cap ks
    · rw [ite_eq_left h1]; right; omega
    · rw [ite_eq_right h1]; exact I.tab.2 k hk |>.imp id (by omega)
  · by_cases h1 : s < t
    · rw [hg1, ite_eq_left h1]; exact I.f_le s h1
    · rw [hg1, ite_eq_right h1, ite_eq_left (by omega)]; omega
  · by_cases h1 : s < t
    · rw [hg1, ite_eq_left h1]; exact I.f_key s h1
    · have hst : s = t := by omega
      rw [hst, hg1, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  · by_cases h1 : s < t
    · rw [hg1, ite_eq_left h1]; exact I.f_min s h1 r hrs hre
    · have hst : s = t := by omega
      rw [hst] at hrs hre ⊢
      rw [hg1, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      rcases Nat.lt_or_ge r t with h | h
      · exact absurd hre (hnone r h)
      · omega
  · rw [hg2]
    by_cases h1 : k = (hslot ks t + i) % cap ks
    · rw [ite_eq_left h1]; right
      rw [hg1, ite_eq_right (lt_irrefl _), ite_eq_left rfl]; exact ⟨by omega, rfl⟩
    · rw [ite_eq_right h1]
      rcases I.slot_rep k hk with h | ⟨h, h'⟩
      · exact Or.inl h
      · right; refine ⟨by omega, ?_⟩
        rw [hg1, ite_eq_left h]; exact h'
  · by_cases h1 : s < t
    · rw [hg1, ite_eq_left h1] at hfs
      obtain ⟨d, hd, hdv, hdall⟩ := I.rep_slot s h1 hfs
      refine ⟨d, hd, ?_, fun j hj => ?_⟩
      · rw [hg2, ite_eq_right]; exact hdv
        intro hh; rw [hh, hfree] at hdv; omega
      · rw [hg2]
        by_cases h2 : (hslot ks s + j) % cap ks = (hslot ks t + i) % cap ks
        · rw [ite_eq_left h2]; exact htn
        · rw [ite_eq_right h2]; exact hdall j hj
    · have hst : s = t := by omega
      rw [hst]
      refine ⟨i, hic, by rw [hg2, ite_eq_left rfl], fun j hj => ?_⟩
      rw [hg2]
      by_cases h2 : (hslot ks t + j) % cap ks = (hslot ks t + i) % cap ks
      · rw [ite_eq_left h2]; exact htn
      · rw [ite_eq_right h2]
        rcases Nat.lt_or_ge j i with h | h
        · exact (hpre j h).1
        · have : j = i := by omega
          rw [this] at h2; exact absurd rfl h2
  · rw [hg2, hg2] at e
    by_cases h1 : k = (hslot ks t + i) % cap ks <;> by_cases h2 : k' = (hslot ks t + i) % cap ks
    · omega
    · rw [ite_eq_left h1, ite_eq_right h2] at e
      rcases I.slot_rep k' hk' with h | ⟨h, -⟩
      · rw [h] at e; omega
      · omega
    · rw [ite_eq_right h1, ite_eq_left h2] at e
      rcases I.slot_rep k hk with h | ⟨h, -⟩
      · rw [h] at e; omega
      · omega
    · rw [ite_eq_right h1, ite_eq_right h2] at e
      rw [hg2, ite_eq_right h1] at hne
      exact I.inj k hk k' hk' e hne

/-- The probe of item `t` ended at the item `m` with its key bytes; `first` gets `m`. -/
theorem FirstInv.step_match {ks : build_index.Keys} {t : Nat} {first table : alloc.vec.Vec Std.U32}
    (I : FirstInv ks t first table) (ht : t < ni ks) {m : Nat} (hm : m < t) (hmr : gv first m = m)
    (hk : ib ks.buf ks.off m = ib ks.buf ks.off t) {x : Std.U32} (hx : x.val = m)
    {first1 : alloc.vec.Vec Std.U32} (hf1 : first1.val = first.val ++ [x]) :
    FirstInv ks (t + 1) first1 table := by
  have hg1 : ∀ s, gv first1 s = if s < t then gv first s else if s = t then m else 0 := by
    intro s; rw [gv_push first first1 x hf1 s, I.flen, hx]
  have hlen : first1.length = t + 1 := by
    simp only [alloc.vec.Vec.length, hf1, List.length_append, List.length_singleton]
    have := I.flen; simp only [alloc.vec.Vec.length] at this; omega
  refine ⟨hlen, I.tab, by omega, fun s hs => ?_, fun s hs => ?_,
    fun s hs r hrs hre => ?_, fun k hk => ?_, fun s hs hfs => ?_, I.inj⟩
  · by_cases h1 : s < t
    · rw [hg1, ite_eq_left h1]; exact I.f_le s h1
    · rw [hg1, ite_eq_right h1, ite_eq_left (by omega)]; omega
  · by_cases h1 : s < t
    · rw [hg1, ite_eq_left h1]; exact I.f_key s h1
    · have hst : s = t := by omega
      rw [hst, hg1, ite_eq_right (lt_irrefl _), ite_eq_left rfl]; exact hk
  · by_cases h1 : s < t
    · rw [hg1, ite_eq_left h1]; exact I.f_min s h1 r hrs hre
    · have hst : s = t := by omega
      rw [hst] at hrs hre ⊢
      rw [hg1, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      exact I.match_of_probe hm hmr hk hrs hre
  · rcases I.slot_rep k hk with h | ⟨h, h'⟩
    · exact Or.inl h
    · right; refine ⟨by omega, ?_⟩
      rw [hg1, ite_eq_left h]; exact h'
  · by_cases h1 : s < t
    · rw [hg1, ite_eq_left h1] at hfs
      exact I.rep_slot s h1 hfs
    · have hst : s = t := by omega
      rw [hst, hg1, ite_eq_right (lt_irrefl _), ite_eq_left rfl] at hfs
      omega

theorem usize_max_lt : Std.Usize.max < 2^64 := by
  rcases System.Platform.numBits_eq with h | h <;>
  simp [Std.Usize.max, Std.Usize.numBits, UScalarTy.Usize_numBits_eq, h]

theorem exists_probe_index (hs k c : Nat) (hc : 0 < c) (hk : k < c) :
    ∃ i < c, (hs + i) % c = k := by
  have h1 := Nat.mod_lt hs hc
  have h2 := Nat.div_add_mod hs c
  by_cases h : hs % c ≤ k
  · refine ⟨k - hs % c, by omega, ?_⟩
    have : hs + (k - hs % c) = c * (hs / c) + k := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  · refine ⟨k + c - hs % c, by omega, ?_⟩
    have : hs + (k + c - hs % c) = c * (hs / c + 1) + k := by rw [Nat.mul_add]; omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

theorem first_loop_spec (ks : build_index.Keys) (h : KeysOK ks) (hmx : cap ks + 1 ≤ Usize.max)
    (n cp : Std.Usize) (hn : n.val = ni ks) (hcp : cp.val = cap ks)
    (first table : alloc.vec.Vec Std.U32) (t : Std.Usize) (I : FirstInv ks t.val first table) :
    build_index.first_items_loop0 ks.buf ks.off ks.fp n first cp table t ⦃ r =>
      ∃ tb, FirstInv ks (ni ks) r tb ⦄ := by
  rw [build_index.first_items_loop0.eq_1]
  have hcpos : 0 < cap ks := by simp [cap]
  split
  · rename_i htn
    have htni : t.val < ni ks := by scalar_tac
    have htl : t.val < 2^32 := by have := h.small; omega
    have htv : (UScalar.cast .U32 t).val = t.val := by
      simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt htl
    simp only [lift, bind_ok]
    obtain ⟨hv, hve, hvp⟩ := of_spec (item_hash_spec h (UScalar.cast .U32 t) (by rw [htv]; exact htni))
    have hve' : build_index.item_hash { buf := ks.buf, off := ks.off, fp := ks.fp }
        (UScalar.cast .U32 t) = ok hv := hve
    rw [hve', bind_ok]
    have hcp64 : (UScalar.cast .U64 cp).val = cap ks := by
      simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
      rw [hcp]; apply Nat.mod_eq_of_lt; have := usize_max_lt; omega
    obtain ⟨i3, hi3, hi3v⟩ := of_spec (UScalar.rem_spec (x := hv) (y := UScalar.cast .U64 cp)
      (by rw [hcp64]; omega))
    rw [hi3, bind_ok]
    have hslv : (UScalar.cast .Usize i3).val = hslot ks t.val := by
      have hh : hv.val = (hashOf (ib ks.buf ks.off t.val)).toNat := by
        rw [← toU64_toNat, hvp, htv]
      simp only [UScalar.cast_val_eq]
      rw [hi3v, hcp64, hh]
      have hlt : (hashOf (ib ks.buf ks.off t.val)).toNat % cap ks < 2^UScalarTy.Usize.numBits := by
        have := Nat.mod_lt (hashOf (ib ks.buf ks.off t.val)).toNat hcpos
        scalar_tac
      rw [Nat.mod_eq_of_lt hlt]; rfl
    have hnone := I.exists_none htni
    obtain ⟨k0, hk0, hk0n⟩ := hnone
    obtain ⟨i0, hi0, hi0v⟩ := exists_probe_index (hslot ks t.val) k0 (cap ks) hcpos hk0
    step with probe_spec ks h cp hcp hmx table t htni I.tab
      (UScalar.cast .Usize i3) (UScalar.cast .U32 t) cp 0 (by omega)
      (by rw [hslv, Nat.add_zero]; simp only [hslot, Nat.mod_mod]) (by omega) (fun i hi => absurd hi (by omega))
      ⟨i0, by omega, hi0, by rw [hi0v]; exact hk0n⟩ as ⟨table1, f1, i, hji, hic, hall, hcase⟩
    have hfl : first.length < Usize.max := by
      have := I.flen; have := h.small; have := usize_max_lt; scalar_tac
    obtain ⟨first1, hp1, hfirst1⟩ := of_spec (alloc.vec.Vec.push_spec first f1 hfl)
    rw [hp1, bind_ok]
    obtain ⟨t1, ht1e, ht1⟩ := of_spec (Usize.add_spec (x := t) (y := 1#usize) (by scalar_tac))
    rw [ht1e, bind_ok]
    have hI1 : FirstInv ks (t.val + 1) first1 table1 := by
      rcases hcase with ⟨hfree, hset, hf⟩ | ⟨hne, htb, hf1, hkey⟩
      · subst hf
        exact I.step_none htni h.small hic (fun i' hi' => hall i' hi') hfree htv hset hfirst1
      · subst htb
        rcases I.slot_rep ((hslot ks t.val + i) % cap ks) (Nat.mod_lt _ hcpos) with hn | ⟨hm, hmr⟩
        · exact absurd hn hne
        · rw [← hf1] at hm hmr hkey
          exact I.step_match htni hm hmr hkey rfl hfirst1
    have ht1v : t1.val = t.val + 1 := by scalar_tac
    exact first_loop_spec ks h hmx n cp hn hcp first1 table1 t1 (by rw [ht1v]; exact hI1)
  · rename_i htn
    have : t.val = ni ks := by have := I.t_le; scalar_tac
    simp only [WP.spec_ok]
    exact ⟨table, by rw [← this]; exact I⟩
termination_by n.val - t.val
decreasing_by scalar_decr_tac

theorem usize_max_of_64 (hplat : System.Platform.numBits = 64) : Std.Usize.max = 2^64 - 1 := by
  simp [Std.Usize.max, Std.Usize.numBits, UScalarTy.Usize_numBits_eq, hplat]

/-- `first_items` on the items of a `KeysOK` set (64-bit platform) returns, for each item `t`, the
    least item with the key bytes of `t`. -/
theorem first_items_spec (hplat : System.Platform.numBits = 64) {ks : build_index.Keys}
    (h : KeysOK ks) :
    build_index.first_items ks ⦃ r => r.length = ni ks ∧
      ∀ t < ni ks, gv r t ≤ t ∧ ib ks.buf ks.off (gv r t) = ib ks.buf ks.off t ∧
        ∀ s ≤ t, ib ks.buf ks.off s = ib ks.buf ks.off t → gv r t ≤ s ⦄ := by
  unfold build_index.first_items
  have hsm := h.small
  have hm64 := usize_max_of_64 hplat
  have hcap : cap ks + 1 ≤ Std.Usize.max := by simp only [cap]; omega
  have hlen : (alloc.vec.Vec.len ks.fp).val = ni ks := by simp [ni, alloc.vec.Vec.len]
  rw [ite_eq_right (by simp only [build_index.U32MAX]; scalar_tac)]
  obtain ⟨i, hi, hiv⟩ := of_spec (Usize.add_spec (x := alloc.vec.Vec.len ks.fp) (y := alloc.vec.Vec.len ks.fp)
    (by scalar_tac))
  rw [hi, bind_ok]
  obtain ⟨cp, hcpe, hcpv⟩ := of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  rw [hcpe, bind_ok]
  obtain ⟨table, htb, htv, htl⟩ := of_spec (alloc.vec.from_elem_spec core.clone.CloneU32
    build_index.NONE cp rfl)
  rw [htb, bind_ok]
  have hcp : cp.val = cap ks := by simp only [cap]; scalar_tac
  have hI : FirstInv ks (0#usize).val (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len ks.fp)) table := by
    have hg : ∀ k, gv table k = if k < cp.val then 2^32 - 1 else 0 := by
      intro k
      simp only [gv, htv, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      by_cases hk : k < cp.val
      · simp [hk, build_index.NONE]
      · simp [hk]
    refine ⟨by simp, ⟨by rw [← hcp]; exact htl, fun k hk => Or.inl (by rw [hg, ite_eq_left (by omega)])⟩,
      by simp, fun s hs => by simp at hs, fun s hs => by simp at hs, fun s hs => by simp at hs,
      fun k hk => Or.inl (by rw [hg, ite_eq_left (by omega)]), fun s hs => by simp at hs,
      fun k hk k' hk' e hne => absurd (by rw [hg, ite_eq_left (by omega)]) hne⟩
  apply WP.spec_mono (first_loop_spec ks h hcap _ cp hlen hcp _ table 0#usize hI)
  intro r ⟨tb, I⟩
  refine ⟨I.flen, fun t ht => ⟨I.f_le t ht, I.f_key t ht, fun s hs he => I.f_min t ht s hs he⟩⟩

end CedarxProofs.IndexBuild
