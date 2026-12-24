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

import CedarxProofs.Overlay
import CedarxProofs.JmpAct

/-!
# `prepare_overlay`: phase 0 and phase A

What the kernel's checks give when they return `Ok`: `fe_shape_ok` gives `FeShape`, and `validate`
gives rules 1 to 6 and 9 for every added entity (`ValidOK`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace CedarxProofs.Overlay

macro "fin_err" : tactic =>
  `(tactic| first | (intro h; cases h) | (simp only [WP.spec_ok]; intro h; cases h))

open CedarxProofs CedarxProofs.Index CedarxProofs.IndexBuild

/-! ### Items -/

theorem item_span_spec (off : alloc.vec.Vec Std.U32) (t : Std.Usize) (ht : t.val + 1 < 2^32) :
    overlay.item_span off t ⦃ r =>
      r.1.val = gv off t.val ∧ r.2.val = gv off (t.val + 1) - gv off t.val ⦄ := by
  unfold overlay.item_span
  step as ⟨i, hi⟩
  step as ⟨a, ha⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨b, hb⟩
  have ea : a.val = gv off t.val := by simp only [gv, ← hi]; scalar_tac
  have eb : b.val = gv off (t.val + 1) := by
    have : i1.val = t.val + 1 := by scalar_tac
    simp only [gv]; scalar_tac
  split
  · step as ⟨i3, hi3⟩
    exact ⟨ea, by scalar_tac⟩
  · simp only [WP.spec_ok]
    exact ⟨ea, by scalar_tac⟩

/-- The loop of `items_ok`: from item `t`, it returns `0` only if the flag was `0` and every item
    from `t` is in range with 8 bytes or more. -/
theorem items_ok_loop_spec (buf : alloc.vec.Vec Std.U8) (off : alloc.vec.Vec Std.U32)
    (ni : Std.Usize) (hni : ni.val + 1 < 2^32) (r : Std.U8) (t : Std.Usize) :
    build_index.items_ok_loop buf off ni r t ⦃ r' =>
      r' = 0#u8 → r = 0#u8 ∧ ∀ s, t.val ≤ s → s < ni.val →
        gv off s ≤ gv off (s + 1) ∧ gv off (s + 1) ≤ buf.length ∧ 8 ≤ gv off (s + 1) - gv off s ⦄ := by
  rw [build_index.items_ok_loop.eq_1]
  by_cases hlt : t < ni
  · rw [ite_eq_left hlt]
    by_cases hr : r = 0#u8
    · rw [ite_eq_left hr]
      step as ⟨i, hi⟩
      step as ⟨a, ha⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨b, hb⟩
      have ea : a.val = gv off t.val := by simp only [gv, ← hi]; scalar_tac
      have eb : b.val = gv off (t.val + 1) := by
        have : i1.val = t.val + 1 := by scalar_tac
        simp only [gv]; scalar_tac
      have hstep : ∀ r1 : Std.U8, (r1 = 0#u8 → a.val ≤ b.val ∧ b.val ≤ buf.length ∧ 8 ≤ b.val - a.val) →
          build_index.items_ok_loop buf off ni r1 i1 ⦃ r' =>
            r' = 0#u8 → r = 0#u8 ∧ ∀ s, t.val ≤ s → s < ni.val →
              gv off s ≤ gv off (s + 1) ∧ gv off (s + 1) ≤ buf.length ∧
                8 ≤ gv off (s + 1) - gv off s ⦄ := by
        intro r1 h1
        apply WP.spec_mono (items_ok_loop_spec buf off ni hni r1 i1)
        intro r' hr' h0
        obtain ⟨h1', hall⟩ := hr' h0
        refine ⟨hr, fun s hs1 hs2 => ?_⟩
        rcases Nat.eq_or_lt_of_le hs1 with e | e
        · rw [← e, ← ea, ← eb]; exact h1 h1'
        · exact hall s (by scalar_tac) hs2
      have hne : ∀ x : Std.U8, x ≠ 0#u8 → ¬ (x = 0#u8) := fun x h => h
      by_cases hba : b < a
      · rw [ite_eq_left hba]; simp only [bind_ok]
        apply hstep; intro h; exact absurd h (by decide)
      · rw [ite_eq_right hba]
        by_cases hbl : b > alloc.vec.Vec.len buf
        · rw [ite_eq_left hbl]; simp only [bind_ok]
          apply hstep; intro h; exact absurd h (by decide)
        · rw [ite_eq_right hbl]
          step as ⟨i4, hi4⟩
          by_cases h8 : i4 < 8#usize
          · rw [ite_eq_left h8]; simp only [bind_ok]
            apply hstep; intro h; exact absurd h (by decide)
          · rw [ite_eq_right h8]; simp only [bind_ok]
            apply hstep
            intro _
            refine ⟨by scalar_tac, by simp only [alloc.vec.Vec.len] at hbl; scalar_tac, by scalar_tac⟩
    · rw [ite_eq_right hr]
      simp only [WP.spec_ok]
      intro h; exact absurd h (by simpa using hr)
  · rw [ite_eq_right hlt]
    simp only [WP.spec_ok]
    intro h
    exact ⟨h, fun s hs1 hs2 => by scalar_tac⟩
termination_by ni.val - t.val
decreasing_by scalar_decr_tac

/-! ### Phase 0 -/

theorem gv_idx (v : alloc.vec.Vec Std.U32) (i : Nat) (h : i < v.val.length) :
    (v.val[i]'h).val = gv v i := by
  simp only [gv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem fe_shape_loop_spec (v : alloc.vec.Vec Std.U32) (ni ne j : Std.Usize)
    (hlen : v.length = ne.val + 1) (hne : ne.val + 1 < 2^32) (hj : j.val ≤ ne.val) :
    overlay.fe_shape_ok_loop v ni ne j ⦃ b =>
      b = true → (∀ k, j.val ≤ k → k < ne.val → gv v k ≤ gv v (k + 1)) ∧
        ne.val ≤ gv v 0 ∧ gv v ne.val ≤ ni.val ⦄ := by
  rw [overlay.fe_shape_ok_loop.eq_1]
  by_cases hlt : j < ne
  · rw [ite_eq_left hlt]
    have hl1 : j.val < v.val.length := by scalar_tac
    have hl2 : j.val + 1 < v.val.length := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have e1 : i.val = gv v j.val := by rw [hi]; exact gv_idx v _ hl1
    have e2 : i2.val = gv v (j.val + 1) := by
      rw [hi2, gv_idx v i1.val (by scalar_tac)]
      have : i1.val = j.val + 1 := by scalar_tac
      rw [this]
    by_cases hgt : i > i2
    · rw [ite_eq_left hgt]; simp only [WP.spec_ok]; intro h; exact absurd h (by decide)
    · rw [ite_eq_right hgt]
      apply WP.spec_mono (fe_shape_loop_spec v ni ne i1 hlen hne (by scalar_tac))
      intro b hb hb1
      obtain ⟨h1, h2, h3⟩ := hb hb1
      refine ⟨fun k hk1 hk2 => ?_, h2, h3⟩
      have hk1' : j.val ≤ k := hk1
      rcases Nat.eq_or_lt_of_le hk1' with e | e
      · rw [← e, ← e1, ← e2]; scalar_tac
      · exact h1 k (by scalar_tac) hk2
  · rw [ite_eq_right hlt]
    have hjne : j.val = ne.val := by scalar_tac
    have hl1 : (0#usize).val < v.val.length := by simp; scalar_tac
    have hl2 : ne.val < v.val.length := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    by_cases hge : i1 >= ne
    · rw [ite_eq_left hge]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      intro hb
      have hb' : i3 ≤ ni := of_decide_eq_true hb
      have e1 : i.val = gv v 0 := by rw [hi]; exact gv_idx v _ hl1
      have e2 : i2.val = gv v ne.val := by rw [hi2]; exact gv_idx v _ hl2
      refine ⟨fun k hk1 hk2 => by omega, by scalar_tac, by scalar_tac⟩
    · rw [ite_eq_right hge]
      simp only [WP.spec_ok]
      intro h; exact absurd h (by decide)
termination_by ne.val - j.val
decreasing_by scalar_decr_tac

theorem U32MAX_val : overlay.U32MAX.val = 2^32 - 1 := by
  simp [overlay.U32MAX]

/-- `fe_shape_ok` returns `true` only for a `KEntities` of the shape `FeShape`. -/
theorem fe_shape_ok_spec (fe : build_index.KEntities) :
    overlay.fe_shape_ok fe ⦃ b => b = true → FeShape fe ⦄ := by
  unfold overlay.fe_shape_ok
  have hm := U32MAX_val
  by_cases h0 : alloc.vec.Vec.len fe.off = 0#usize
  · simp only [h0, ite_true, WP.spec_ok]; intro h; exact absurd h (by decide)
  · rw [ite_eq_right h0]
    have hl0 : 0 < fe.off.length := by
      simp only [alloc.vec.Vec.len] at h0; scalar_tac
    step as ⟨ni, hni⟩
    step as ⟨i2, hi2⟩
    by_cases hbig : ni >= i2
    · rw [ite_eq_left hbig]; simp only [WP.spec_ok]; intro h; exact absurd h (by decide)
    · rw [ite_eq_right hbig]
      by_cases hbuf : alloc.vec.Vec.len fe.buf > overlay.U32MAX
      · rw [ite_eq_left hbuf]; simp only [WP.spec_ok]; intro h; exact absurd h (by decide)
      · rw [ite_eq_right hbuf]
        have hni' : ni.val + 1 < 2^32 := by scalar_tac
        have hniv : ni.val = fe.off.length - 1 := by simp only [alloc.vec.Vec.len] at hni; scalar_tac
        unfold build_index.items_ok
        step with items_ok_loop_spec fe.buf fe.off ni hni' 0#u8 0#usize as ⟨r, hr⟩
        by_cases hr0 : r != 0#u8
        · rw [ite_eq_left hr0]; simp only [WP.spec_ok]; intro h; exact absurd h (by decide)
        · rw [ite_eq_right hr0]
          have hr0' : r = 0#u8 := by apply UScalar.eq_of_val_eq; simpa using hr0
          have hitems := hr hr0'
          by_cases ht : alloc.vec.Vec.len fe.tags != alloc.vec.Vec.len fe.attrs
          · rw [ite_eq_left ht]; simp only [WP.spec_ok]; intro h; exact absurd h (by decide)
          · rw [ite_eq_right ht]
            have ht' : fe.tags.length = fe.attrs.length := by
              simpa [alloc.vec.Vec.len] using ht
            by_cases hnn : alloc.vec.Vec.len fe.attrs > ni
            · rw [ite_eq_left hnn]; simp only [WP.spec_ok]; intro h; exact absurd h (by decide)
            · rw [ite_eq_right hnn]
              have hnn' : fe.attrs.length ≤ ni.val := by
                simp only [alloc.vec.Vec.len] at hnn; scalar_tac
              step as ⟨i7, hi7⟩
              by_cases hp : alloc.vec.Vec.len fe.pst != i7
              · rw [ite_eq_left hp]; simp only [WP.spec_ok]; intro h; exact absurd h (by decide)
              · rw [ite_eq_right hp]
                have hp' : fe.pst.length = fe.attrs.length + 1 := by
                  simp only [alloc.vec.Vec.len] at hp hi7
                  have : fe.pst.length = i7.val := by simpa using hp
                  scalar_tac
                have hne_v : (alloc.vec.Vec.len fe.attrs).val = fe.attrs.length := rfl
                apply WP.spec_mono (fe_shape_loop_spec fe.pst ni (alloc.vec.Vec.len fe.attrs) 0#usize
                  (by rw [hp']; rfl) (by rw [hne_v]; scalar_tac) (by simp))
                intro b hb hb1
                obtain ⟨hmono, hlo, hhi⟩ := hb hb1
                rw [hne_v] at hmono hlo hhi
                refine ⟨hl0, by scalar_tac, by simp only [alloc.vec.Vec.len] at hbuf; scalar_tac,
                  fun t ht => ?_, ht', by scalar_tac, hp', fun k hk => hmono k (by simp) hk, hlo,
                  by scalar_tac⟩
                rw [hniv] at hitems
                exact hitems t (by omega) (by scalar_tac)

/-! ### Phase A -/

/-- `key_cmp` returns `1` exactly when the two ranges hold the same bytes. -/
theorem key_cmp_eq_iff (s1 : alloc.vec.Vec Std.U8) (o1 n1 : Std.Usize) (s2 : alloc.vec.Vec Std.U8)
    (o2 n2 : Std.Usize) (h1 : o1.val + n1.val ≤ s1.length) (h18 : 8 ≤ n1.val)
    (h2 : o2.val + n2.val ≤ s2.length) (h28 : 8 ≤ n2.val) :
    index.key_cmp s1 o1 n1 s2 o2 n2 ⦃ c =>
      (c = 1#u8 ↔ vbytes s1 o1.val n1.val = vbytes s2 o2.val n2.val) ⦄ := by
  apply WP.spec_mono (JmpAct.key_cmp_spec s1 o1 n1 s2 o2 n2 h1 h18 h2 h28)
  intro c hc
  have l1 := vbytes_len h1
  constructor
  · intro h
    have : c.val = 1 := by rw [h]; rfl
    rw [this] at hc
    exact kview_inj (by rw [l1]; exact h18) (cmpN_eq_one.mp hc.symm)
  · intro h
    apply UScalar.eq_of_val_eq
    rw [hc, h]
    exact cmpN_eq_one.mpr rfl

/-- Item `t` of a well-shaped `fe`: `item_span` returns its range, in `fe.buf`, of 8 bytes or more. -/
theorem item_at (fe : build_index.KEntities) (hs : FeShape fe) (t : Std.Usize)
    (ht : t.val < fe.off.length - 1) :
    overlay.item_span fe.off t ⦃ r =>
      r.1.val + r.2.val ≤ fe.buf.length ∧ 8 ≤ r.2.val ∧ vbytes fe.buf r.1.val r.2.val = ib fe.buf fe.off t.val ⦄ := by
  obtain ⟨-, hbig, -, hitems, -⟩ := hs
  have := hitems t.val ht
  apply WP.spec_mono (item_span_spec fe.off t (by omega))
  intro r hr
  obtain ⟨h1, h2⟩ := hr
  refine ⟨by omega, by omega, ?_⟩
  simp only [ib, h1, h2]

/-- The scan of `key_before`, `key_among_added`: some item `m` in `[m0, bound)` has the bytes. -/
theorem key_before_loop_spec (fe : build_index.KEntities) (hs : FeShape fe) (i o n i2 : Std.Usize)
    (hi : i.val ≤ fe.off.length - 1) (hq : o.val + n.val ≤ fe.buf.length) (hq8 : 8 ≤ n.val)
    (h2 : i2.val ≤ i.val) :
    overlay.key_before_loop fe i o n i2 ⦃ b =>
      b = true ↔ ∃ m, i2.val ≤ m ∧ m < i.val ∧ ib fe.buf fe.off m = vbytes fe.buf o.val n.val ⦄ := by
  rw [overlay.key_before_loop.eq_1]
  by_cases hlt : i2 < i
  · rw [ite_eq_left hlt]
    have hm : i2.val < fe.off.length - 1 := by scalar_tac
    have hbig := hs.2.1
    step with item_at fe hs i2 hm as ⟨o2, n2, ho2, hn2, hb2⟩
    step with key_cmp_eq_iff fe.buf o2 n2 fe.buf o n ho2 hn2 hq hq8 as ⟨c, hc⟩
    by_cases hc1 : c = 1#u8
    · rw [ite_eq_left hc1]; simp only [WP.spec_ok, true_iff]
      exact ⟨i2.val, le_refl _, by scalar_tac, by rw [← hb2]; exact hc.mp hc1⟩
    · rw [ite_eq_right hc1]
      step as ⟨i21, hi21⟩
      apply WP.spec_mono (key_before_loop_spec fe hs i o n i21 hi hq hq8 (by scalar_tac))
      intro b hb
      rw [hb]
      constructor
      · rintro ⟨m, hm1, hm2, hm3⟩
        exact ⟨m, by scalar_tac, hm2, hm3⟩
      · rintro ⟨m, hm1, hm2, hm3⟩
        rcases Nat.eq_or_lt_of_le hm1 with e | e
        · exfalso; apply hc1; apply hc.mpr; rw [hb2, e]; exact hm3
        · exact ⟨m, by scalar_tac, hm2, hm3⟩
  · rw [ite_eq_right hlt]
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro m hm1 hm2; scalar_tac
termination_by i.val - i2.val
decreasing_by scalar_decr_tac

/-- The scan of `key_among_added`, as `key_before_loop_spec`. -/
theorem key_among_added_loop_spec (fe : build_index.KEntities) (hs : FeShape fe) (i o n i2 : Std.Usize)
    (hi : i.val ≤ fe.off.length - 1) (hq : o.val + n.val ≤ fe.buf.length) (hq8 : 8 ≤ n.val)
    (h2 : i2.val ≤ i.val) :
    overlay.key_among_added_loop fe i o n i2 ⦃ b =>
      b = true ↔ ∃ m, i2.val ≤ m ∧ m < i.val ∧ ib fe.buf fe.off m = vbytes fe.buf o.val n.val ⦄ := by
  rw [overlay.key_among_added_loop.eq_1]
  by_cases hlt : i2 < i
  · rw [ite_eq_left hlt]
    have hm : i2.val < fe.off.length - 1 := by scalar_tac
    have hbig := hs.2.1
    step with item_at fe hs i2 hm as ⟨o2, n2, ho2, hn2, hb2⟩
    step with key_cmp_eq_iff fe.buf o2 n2 fe.buf o n ho2 hn2 hq hq8 as ⟨c, hc⟩
    by_cases hc1 : c = 1#u8
    · rw [ite_eq_left hc1]; simp only [WP.spec_ok, true_iff]
      exact ⟨i2.val, le_refl _, by scalar_tac, by rw [← hb2]; exact hc.mp hc1⟩
    · rw [ite_eq_right hc1]
      step as ⟨i21, hi21⟩
      apply WP.spec_mono (key_among_added_loop_spec fe hs i o n i21 hi hq hq8 (by scalar_tac))
      intro b hb
      rw [hb]
      constructor
      · rintro ⟨m, hm1, hm2, hm3⟩
        exact ⟨m, by scalar_tac, hm2, hm3⟩
      · rintro ⟨m, hm1, hm2, hm3⟩
        rcases Nat.eq_or_lt_of_le hm1 with e | e
        · exfalso; apply hc1; apply hc.mpr; rw [hb2, e]; exact hm3
        · exact ⟨m, by scalar_tac, hm2, hm3⟩
  · rw [ite_eq_right hlt]
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro m hm1 hm2; scalar_tac
termination_by i.val - i2.val
decreasing_by scalar_decr_tac

/-- The scan of `parent_is_added`: some parent item `t ≤ s < pe` has the key of an added item. -/
theorem parent_is_added_loop_spec (fe : build_index.KEntities) (hs : FeShape fe) (ne pe : Std.Usize)
    (found : Bool) (t : Std.Usize) (hne : ne.val ≤ fe.off.length - 1)
    (hpe : pe.val ≤ fe.off.length - 1) (ht : t.val ≤ pe.val) :
    overlay.parent_is_added_loop fe ne pe found t ⦃ b =>
      b = true ↔ found = true ∨ ∃ s, t.val ≤ s ∧ s < pe.val ∧ ∃ m, m < ne.val ∧
        ib fe.buf fe.off s = ib fe.buf fe.off m ⦄ := by
  rw [overlay.parent_is_added_loop.eq_1]
  by_cases hlt : t < pe
  · rw [ite_eq_left hlt]
    by_cases hf : found = true
    · rw [ite_eq_left hf]; simp only [WP.spec_ok]; simp [hf]
    · rw [ite_eq_right hf]
      have hm : t.val < fe.off.length - 1 := by scalar_tac
      have hbig := hs.2.1
      step with item_at fe hs t hm as ⟨o, n, ho, hn, hb⟩
      step with key_among_added_loop_spec fe hs ne o n 0#usize hne ho hn (by simp) as ⟨f1, hf1⟩
      step as ⟨t1, ht1⟩
      apply WP.spec_mono (parent_is_added_loop_spec fe hs ne pe f1 t1 hne hpe (by scalar_tac))
      intro b hb'
      rw [hb', hf1]
      have hfalse : found = false := by simpa using hf
      simp only [hfalse]
      constructor
      · rintro (⟨m, -, hm2, hm3⟩ | ⟨s', hs1, hs2, m, hm1, hm2⟩)
        · exact Or.inr ⟨t.val, le_refl _, by scalar_tac, m, hm2, hb.symm.trans hm3.symm⟩
        · simp
          exact ⟨s', by scalar_tac, hs2, m, hm1, hm2⟩
      · rintro (h | ⟨s', hs1, hs2, m, hm1, hm2⟩)
        · simp at h
        · rcases Nat.eq_or_lt_of_le hs1 with e | e
          · left
            exact ⟨m, by simp, hm1, by rw [← hm2, ← e]; exact hb.symm⟩
          · right
            exact ⟨s', by scalar_tac, hs2, m, hm1, hm2⟩
  · rw [ite_eq_right hlt]
    simp only [WP.spec_ok]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨s', hs1, hs2, _⟩)
      · exact h
      · exfalso; scalar_tac
termination_by pe.val - t.val
decreasing_by scalar_decr_tac

/-- The parent ranges of a well-shaped `fe` end within the items. -/
theorem pst_le_ni {fe : build_index.KEntities} (hs : FeShape fe) :
    ∀ d k, k + d = fe.attrs.length → gv fe.pst k ≤ gv fe.pst fe.attrs.length := by
  obtain ⟨-, -, -, -, -, -, -, hm, -⟩ := hs
  intro d
  induction d with
  | zero => intro k hk; rw [Nat.add_zero] at hk; rw [hk]
  | succ d ih =>
    intro k hk
    exact le_trans (hm k (by omega)) (ih (k + 1) (by omega))

/-- What `validate_one` returning `Ok` says of added entity `i`: rules 3, 4, 5, 6 and 9. -/
structure ValidAt (base : index.SortedIndex) (fe : build_index.KEntities) (ne i : Nat) : Prop where
  dup : ∀ i' < i, ib fe.buf fe.off i' ≠ ib fe.buf fe.off i
  npar : gv fe.pst (i + 1) - gv fe.pst i ≤ 16
  inbase : ∀ x < N base, kb base x = ib fe.buf fe.off i → hasData base x = false ∧
    gv fe.pst (i + 1) - gv fe.pst i = 0
  noadd : ∀ p, gv fe.pst i ≤ p → p < gv fe.pst (i + 1) → ∀ m < ne,
    ib fe.buf fe.off p ≠ ib fe.buf fe.off m

theorem validate_one_spec (base : index.SortedIndex) (hb : IxOK base) (fe : build_index.KEntities)
    (hs : FeShape fe) (ne i : Std.Usize) (hne : ne.val ≤ fe.attrs.length) (hi : i.val < ne.val) :
    overlay.validate_one base fe ne i ⦃ r =>
      r = core.result.Result.Ok () → ValidAt base fe ne.val i.val ⦄ := by
  have hs' := hs
  obtain ⟨-, hbig, -, -, -, hane, hpl, -⟩ := hs'
  have hine : i.val < fe.attrs.length := by scalar_tac
  have hini : i.val < fe.off.length - 1 := by scalar_tac
  have hi1 : i.val + 1 < 2^32 := by scalar_tac
  have hpe : gv fe.pst (i.val + 1) ≤ fe.off.length - 1 := by
    have := pst_le_ni hs (fe.attrs.length - (i.val + 1)) (i.val + 1) (by omega)
    have h2 := hs.2.2.2.2.2.2.2.2.2
    omega
  have hps : gv fe.pst i.val ≤ gv fe.pst (i.val + 1) := hs.2.2.2.2.2.2.2.1 i.val hine
  unfold overlay.validate_one
  step with item_at fe hs i hini as ⟨o, n, ho, hn, hb0⟩
  by_cases h8 : n < 8#usize
  · rw [ite_eq_left h8]; step as ⟨i1, hi1⟩; fin_err
  · rw [ite_eq_right h8]
    unfold overlay.key_before
    step with key_before_loop_spec fe hs i o n 0#usize (by scalar_tac) ho hn (by simp) as ⟨b, hbk⟩
    by_cases hbt : b
    · rw [ite_eq_left hbt]; step as ⟨i1, hi1⟩; fin_err
    · rw [ite_eq_right hbt]
      have hdup : ∀ i' < i.val, ib fe.buf fe.off i' ≠ ib fe.buf fe.off i.val := by
        intro i' hi' he
        apply hbt; apply hbk.mpr
        exact ⟨i', by simp, hi', by rw [he, ← hb0]⟩
      step as ⟨x1, hx1⟩
      step as ⟨ps, hps'⟩
      step as ⟨i2, hi2⟩
      step as ⟨x3, hx3⟩
      step as ⟨pe, hpe'⟩
      have eps : ps.val = gv fe.pst i.val := by rw [hps']; simp only [gv, ← hx1]; scalar_tac
      have epe : pe.val = gv fe.pst (i.val + 1) := by
        rw [hpe']; simp only [gv, ← hi2, ← hx3]; scalar_tac
      obtain ⟨np, hnpe, hnpv⟩ : ∃ np : Std.Usize, (if ps ≤ pe then pe - ps else ok 0#usize) = ok np ∧
          np.val = gv fe.pst (i.val + 1) - gv fe.pst i.val := by
        by_cases hpp : ps ≤ pe
        · rw [ite_eq_left hpp]
          obtain ⟨np, h1, h2⟩ := of_spec (by step* : (pe - ps : Std.Result Std.Usize) ⦃ r =>
            r.val = pe.val - ps.val ⦄)
          exact ⟨np, h1, by rw [h2, eps, epe]⟩
        · rw [ite_eq_right hpp]
          exact ⟨0#usize, rfl, by simp; scalar_tac⟩
      rw [hnpe]; simp only [bind_ok]
      by_cases hn16 : np > overlay.OVERLAY_MAX_PARENTS
      · rw [ite_eq_left hn16]; step as ⟨i4, hi4⟩; fin_err
      · rw [ite_eq_right hn16]
        have hnp16 : np.val ≤ 16 := by
          have : overlay.OVERLAY_MAX_PARENTS.val = 16 := by simp [overlay.OVERLAY_MAX_PARENTS]
          scalar_tac
        have hnoadd_of : ∀ (b1 : Bool), (b1 = true ↔ (false = true ∨ ∃ s, ps.val ≤ s ∧ s < pe.val ∧
            ∃ m, m < ne.val ∧ ib fe.buf fe.off s = ib fe.buf fe.off m)) → b1 = false →
            ∀ p, gv fe.pst i.val ≤ p → p < gv fe.pst (i.val + 1) → ∀ m < ne.val,
              ib fe.buf fe.off p ≠ ib fe.buf fe.off m := by
          intro b1 hb1 hf p hp1 hp2 m hm he
          have : b1 = true := hb1.mpr (Or.inr ⟨p, by omega, by omega, m, hm, he⟩)
          rw [hf] at this; cases this
        have hnejj : ne.val ≤ fe.off.length - 1 := by scalar_tac
        have hpe_ni : pe.val ≤ fe.off.length - 1 := by omega
        step with find_spec base hb fe.buf o n ho hn as ⟨o1, ho1⟩
        cases o1 with
        | none =>
          simp only
          unfold overlay.parent_is_added
          step with parent_is_added_loop_spec fe hs ne pe false ps hnejj hpe_ni (by omega) as ⟨b1, hb1⟩
          by_cases hb1t : b1
          · rw [ite_eq_left hb1t]; step as ⟨i4, hi4⟩; fin_err
          · rw [ite_eq_right hb1t]
            simp only [WP.spec_ok]
            intro _
            refine ⟨hdup, by omega, fun x hx hk => ?_, ?_⟩
            · exact absurd (hk.trans hb0.symm) (ho1 x hx)
            · exact hnoadd_of b1 hb1 (by simpa using hb1t)
              |> fun h => by simpa [eps, epe] using h
        | some x =>
          obtain ⟨hxN, hxk⟩ := ho1
          simp only
          step as ⟨i4, hi4⟩
          step as ⟨b1, hb1f⟩
          have hxv : i4.val = x.val := by scalar_tac
          have hhd : b1 = hasData base x.val := by rw [hb1f, hasData, hxv]
          by_cases hb1t : b1 = true
          · rw [ite_eq_left hb1t]; step as ⟨i5, hi5⟩; fin_err
          · rw [ite_eq_right hb1t]
            by_cases hnp0 : np > 0#usize
            · rw [ite_eq_left hnp0]; step as ⟨i5, hi5⟩; fin_err
            · rw [ite_eq_right hnp0]
              unfold overlay.parent_is_added
              step with parent_is_added_loop_spec fe hs ne pe false ps hnejj hpe_ni (by omega) as ⟨b2, hb2⟩
              by_cases hb2t : b2
              · rw [ite_eq_left hb2t]; step as ⟨i5, hi5⟩; fin_err
              · rw [ite_eq_right hb2t]
                simp only [WP.spec_ok]
                intro _
                have hnpz : np.val = 0 := Nat.eq_zero_of_not_pos (fun h => hnp0 (by simpa using h))
                refine ⟨hdup, by omega, fun y hy hk => ?_, ?_⟩
                · have hyx : y = x.val :=
                    kb_inj hb hy hxN (hk.trans (hb0.symm.trans hxk.symm))
                  subst hyx
                  refine ⟨by rw [← hhd]; exact Bool.eq_false_iff.mpr hb1t, by omega⟩
                · exact hnoadd_of b2 hb2 (by simpa using hb2t)
                    |> fun h => by simpa [eps, epe] using h

theorem validate_loop_spec (base : index.SortedIndex) (hb : IxOK base) (fe : build_index.KEntities)
    (hs : FeShape fe) (ne : Std.Usize) (hne : ne.val ≤ fe.attrs.length)
    (res : core.result.Result Unit overlay.OverlayError) (ok1 : Bool) (i : Std.Usize)
    (hi : i.val ≤ ne.val) (hok : ok1 = true → res = core.result.Result.Ok ()) :
    overlay.validate_loop base fe ne res ok1 i ⦃ r =>
      r = core.result.Result.Ok () → res = core.result.Result.Ok () ∧
        (ok1 = true → ∀ i', i.val ≤ i' → i' < ne.val → ValidAt base fe ne.val i') ⦄ := by
  rw [overlay.validate_loop.eq_1]
  by_cases hlt : i < ne
  · rw [ite_eq_left hlt]
    by_cases hok1 : ok1 = true
    · rw [ite_eq_left hok1]
      step with validate_one_spec base hb fe hs ne i hne (by scalar_tac) as ⟨r, hr⟩
      have hi1 : i.val + 1 < 2^32 := by
        have := hs.2.1; have := hs.2.2.2.2.2.1; scalar_tac
      cases r with
      | Ok u =>
        simp only
        step as ⟨i1, hi1'⟩
        apply WP.spec_mono (validate_loop_spec base hb fe hs ne hne res ok1 i1 (by scalar_tac) hok)
        intro r' hr' hr0
        obtain ⟨h1, h2⟩ := hr' hr0
        refine ⟨h1, fun _ i' hi'1 hi'2 => ?_⟩
        rcases Nat.eq_or_lt_of_le hi'1 with e | e
        · rw [← e]; exact hr rfl
        · exact h2 hok1 i' (by scalar_tac) hi'2
      | Err e =>
        simp only
        step as ⟨i1, hi1'⟩
        apply WP.spec_mono (validate_loop_spec base hb fe hs ne hne _ false i1 (by scalar_tac)
          (fun h => by cases h))
        intro r' hr' hr0
        obtain ⟨h1, -⟩ := hr' hr0
        cases h1
    · rw [ite_eq_right hok1]
      simp only [WP.spec_ok]
      intro h
      exact ⟨h, fun h' => absurd h' hok1⟩
  · rw [ite_eq_right hlt]
    simp only [WP.spec_ok]
    intro h
    exact ⟨h, fun _ i' h1 h2 => by scalar_tac⟩
termination_by ne.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- Phase A: `validate` returning `Ok` gives rule 1 and rules 3 to 6 and 9 for every added entity. -/
theorem validate_spec (base : index.SortedIndex) (hb : IxOK base) (fe : build_index.KEntities)
    (hs : FeShape fe) (ne : Std.Usize) (hne : ne.val ≤ fe.attrs.length) :
    overlay.validate base fe ne ⦃ r =>
      r = core.result.Result.Ok () → ne.val ≤ 16 ∧ ∀ i, i < ne.val → ValidAt base fe ne.val i ⦄ := by
  unfold overlay.validate
  have h16 : overlay.OVERLAY_MAX.val = 16 := by simp [overlay.OVERLAY_MAX]
  by_cases hbig : ne > overlay.OVERLAY_MAX
  · rw [ite_eq_left hbig]; simp only [WP.spec_ok]; intro h; cases h
  · rw [ite_eq_right hbig]
    apply WP.spec_mono (validate_loop_spec base hb fe hs ne hne (core.result.Result.Ok ()) true 0#usize
      (by simp) (fun _ => rfl))
    intro r hr h
    obtain ⟨-, h2⟩ := hr h
    exact ⟨by scalar_tac, fun i hi => h2 rfl i (by simp) hi⟩

end CedarxProofs.Overlay
