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

import CedarxProofs.Index

/-!
# `SortedIndex.check` accepts an index that satisfies `IxOK`

The converse of `check_spec`: `check_complete` shows that `check ix` returns `true` when `IxOK ix`
holds, through the converses of `runs_ok_loop_spec`, `run_sorted_loop_spec`,
`keys_sorted_loop_spec` and `ancs_sorted_loop_spec`.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed

namespace CedarxProofs.Index

theorem runs_ok_loop_true (v : alloc.vec.Vec Std.U32) (n mx i : Std.Usize) (hl : v.length = n.val + 1)
    (hi : i.val ≤ n.val)
    (hm : ∀ k, i.val ≤ k → k < n.val → (v.val.getD k 0#u32).val ≤ (v.val.getD (k + 1) 0#u32).val)
    (hlast : (v.val.getD n.val 0#u32).val ≤ mx.val) :
    index.runs_ok_loop v n mx i ⦃ b => b = true ⦄ := by
  rw [index.runs_ok_loop.eq_1]
  split
  · step as ⟨x, hx⟩
    step as ⟨i2, hi2⟩
    step as ⟨y, hy⟩
    split
    · rename_i hxy
      exfalso
      have := hm i.val (le_refl _) (by scalar_tac)
      rw [getD_val v _ (by scalar_tac), getD_val v _ (by scalar_tac)] at this
      simp only [hi2] at hy
      rw [← hx, ← hy] at this
      scalar_tac
    · exact runs_ok_loop_true v n mx i2 hl (by scalar_tac)
        (fun k hk1 hk2 => hm k (by scalar_tac) hk2) hlast
  · step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    simp only [decide_eq_true_eq]
    have : i.val = n.val := by scalar_tac
    rw [getD_val v _ (by scalar_tac), ← hx] at hlast
    have e : y.val = x.val := by rw [hy]; simp
    show y ≤ mx
    scalar_tac
termination_by n.val - i.val
decreasing_by scalar_decr_tac

theorem runs_ok_true (v : alloc.vec.Vec Std.U32) (n mx : Std.Usize) (hn : n.val + 1 < 2^32)
    (hl : v.length = n.val + 1)
    (hm : ∀ k, k < n.val → (v.val.getD k 0#u32).val ≤ (v.val.getD (k + 1) 0#u32).val)
    (hlast : (v.val.getD n.val 0#u32).val ≤ mx.val) :
    index.runs_ok v n mx ⦃ b => b = true ⦄ := by
  unfold index.runs_ok
  step as ⟨n1, hn1⟩
  split
  · rename_i hne
    simp only [bne_iff_ne, ne_eq] at hne
    exfalso
    apply hne
    apply UScalar.eq_of_val_eq
    simp [alloc.vec.Vec.len]
    scalar_tac
  · exact runs_ok_loop_true v n mx 0#usize hl (by scalar_tac) (fun k _ hk => hm k hk) hlast

theorem run_sorted_loop_true (v : alloc.vec.Vec Std.U32) (lo hi n j : Std.Usize)
    (hhi : hi.val ≤ v.length) (hj : lo.val ≤ j.val)
    (h : ∀ k, j.val ≤ k → k < hi.val → (v.val.getD k 0#u32).val < n.val ∧
      (lo.val < k → (v.val.getD (k - 1) 0#u32).val < (v.val.getD k 0#u32).val)) :
    index.run_sorted_loop v lo hi n j ⦃ b => b = true ⦄ := by
  rw [index.run_sorted_loop.eq_1]
  split
  · rename_i hlt
    obtain ⟨hc1, hc2⟩ := h j.val (le_refl _) (by scalar_tac)
    step as ⟨x, hx⟩
    step as ⟨x1, hx1⟩
    split
    · rename_i hxn
      exfalso
      rw [getD_val v _ (by scalar_tac), ← hx] at hc1
      scalar_tac
    · split
      · rename_i hgt
        step as ⟨j2, hj2⟩
        step as ⟨y, hy⟩
        split
        · rename_i hyx
          exfalso
          have := hc2 (by scalar_tac)
          rw [getD_val v _ (by scalar_tac), getD_val v _ (by scalar_tac), ← hx] at this
          simp only [show j2.val = j.val - 1 by scalar_tac] at hy
          rw [← hy] at this
          scalar_tac
        · step as ⟨j1, hj1⟩
          exact run_sorted_loop_true v lo hi n j1 hhi (by scalar_tac)
            (fun k hk1 hk2 => h k (by scalar_tac) hk2)
      · step as ⟨j1, hj1⟩
        exact run_sorted_loop_true v lo hi n j1 hhi (by scalar_tac)
          (fun k hk1 hk2 => h k (by scalar_tac) hk2)
  · simp
termination_by hi.val - j.val
decreasing_by all_goals scalar_decr_tac

theorem run_sorted_true (v : alloc.vec.Vec Std.U32) (lo hi n : Std.Usize) (hhi : hi.val ≤ v.length)
    (h : ∀ k, lo.val ≤ k → k < hi.val → (v.val.getD k 0#u32).val < n.val ∧
      (lo.val < k → (v.val.getD (k - 1) 0#u32).val < (v.val.getD k 0#u32).val)) :
    index.run_sorted v lo hi n ⦃ b => b = true ⦄ := by
  unfold index.run_sorted
  dsimp only
  split
  · rename_i hgt; exfalso; scalar_tac
  · exact run_sorted_loop_true v lo hi n lo hhi (le_refl _) h

theorem keys_sorted_loop_true (ix : index.SortedIndex) (hsm : N ix + 1 < 2^32)
    (hm : ∀ i < N ix, st ix i ≤ st ix (i + 1)) (he : st ix (N ix) ≤ ix.keys.length)
    (n i : Std.Usize) (hn : n.val = N ix)
    (hprev : 0 < i.val → i.val ≤ N ix → fp ix (i.val - 1) = (fpOf (kb ix (i.val - 1))).toNat)
    (hk : ∀ k, i.val ≤ k → k < N ix → KeyOK ix k) :
    index.SortedIndex.keys_sorted_loop ix.keys ix.starts ix.fps ix.has_data ix.attrs ix.tags
      ix.anc_start ix.ancs n i ⦃ b => b = true ⦄ := by
  rw [index.SortedIndex.keys_sorted_loop.eq_1]
  split
  · rename_i hin
    have hiN : i.val < N ix := by scalar_tac
    have hko := hk i.val (le_refl _) hiN
    have hkin := key_in_of hm he hiN
    step with key_spec ix i (by omega) as ⟨p, m, hp, hm'⟩
    split
    · rename_i h8
      exfalso
      have := hko.1
      scalar_tac
    rename_i h8
    have h8' : 8 ≤ m.val := by scalar_tac
    have hkb : vbytes ix.keys p.val m.val = kb ix i.val := by rw [hp, hm']; rfl
    step with fingerprint_spec ix.keys p m (by rw [hp, hm']; exact hkin) as ⟨f, hf⟩
    step as ⟨g, hg⟩
    rw [hkb] at hf
    split
    · rename_i hgf
      exfalso
      simp only [bne_iff_ne, ne_eq] at hgf
      apply hgf
      apply UScalar.eq_of_val_eq
      have e : g.val = fp ix i.val := by simp only [fp, hg]
      rw [e, hf]
      exact hko.2.1
    rename_i hgf
    have hfp : fp ix i.val = (fpOf (kb ix i.val)).toNat := hko.2.1
    have hnext : ∀ i1 : Std.Usize, i1.val = i.val + 1 →
        index.SortedIndex.keys_sorted_loop ix.keys ix.starts ix.fps ix.has_data ix.attrs ix.tags
          ix.anc_start ix.ancs n i1 ⦃ b => b = true ⦄ := by
      intro i1 hi1
      exact keys_sorted_loop_true ix hsm hm he n i1 hn
        (fun _ _ => by rw [hi1, Nat.add_sub_cancel]; exact hfp)
        (fun k hk1 hk2 => hk k (by omega) hk2)
    split
    · rename_i hpos
      step as ⟨i2, hi2⟩
      have hi2N : i2.val < N ix := by scalar_tac
      step with cmp_at_spec ix i2 f ix.keys p m (by omega) (key_in_of hm he hi2N)
        (by rw [hi2]; exact hprev (by scalar_tac) (by omega)) (by rw [hp, hm']; exact hkin) h8'
        (by rw [hf, hkb]) as ⟨c, hc⟩
      split
      · rename_i hc0
        exfalso
        simp only [bne_iff_ne, ne_eq] at hc0
        apply hc0
        apply UScalar.eq_of_val_eq
        have hlt := hko.2.2 (by scalar_tac)
        rw [hkb, hi2] at hc
        have e0 : cmpN (kview (kb ix (i.val - 1))) (kview (kb ix i.val)) = 0 := cmpN_eq_zero.mpr hlt
        rw [e0] at hc
        rw [hc]
        rfl
      rename_i hc0
      step as ⟨i4, hi4⟩
      exact hnext i4 hi4
    · rename_i hz
      step as ⟨i2, hi2⟩
      exact hnext i2 hi2
  · simp

termination_by N ix - i.val
decreasing_by all_goals scalar_decr_tac

theorem ancs_sorted_loop_true (ix : index.SortedIndex) (hsm : N ix + 1 < 2^32) (n i : Std.Usize)
    (hn : n.val = N ix)
    (h : ∀ k, i.val ≤ k → k < N ix → ast ix (k + 1) ≤ ix.ancs.length ∧
      ∀ j, ast ix k ≤ j → j < ast ix (k + 1) →
        anc ix j < N ix ∧ (ast ix k < j → anc ix (j - 1) < anc ix j)) :
    index.SortedIndex.ancs_sorted_loop ix.anc_start ix.ancs n i ⦃ b => b = true ⦄ := by
  rw [index.SortedIndex.ancs_sorted_loop.eq_1]
  split
  · rename_i hin
    step as ⟨a, ha⟩
    step as ⟨lo, hlo⟩
    step as ⟨i2, hi2⟩
    step as ⟨b, hb⟩
    step as ⟨hi, hhi⟩
    have elo : lo.val = ast ix i.val := by simp only [ast, hlo, ha]; scalar_tac
    have ehi : hi.val = ast ix (i.val + 1) := by
      simp only [ast, hhi, hb, show i2.val = i.val + 1 by scalar_tac]; scalar_tac
    obtain ⟨h1, h2⟩ := h i.val (le_refl _) (by scalar_tac)
    step with run_sorted_true ix.ancs lo hi n (by rw [ehi]; exact h1) (by
      intro k hk1 hk2
      rw [elo] at hk1; rw [ehi] at hk2
      have := h2 k hk1 hk2
      rw [hn]
      exact ⟨this.1, fun hlt => this.2 (by omega)⟩) as ⟨r, hr⟩
    split
    · exact ancs_sorted_loop_true ix hsm n i2 hn
        (fun k hk1 hk2 => h k (by scalar_tac) hk2)
    · rename_i hrt
      exfalso
      simp [hr] at hrt
  · simp

termination_by N ix - i.val
decreasing_by all_goals scalar_decr_tac

/-- `check` returns `true` on an index that satisfies `IxOK`: the converse of `check_spec`. -/
theorem check_complete (ix : index.SortedIndex) (h : IxOK ix) :
    index.SortedIndex.check ix ⦃ b => b = true ⦄ := by
  unfold index.SortedIndex.check index.SortedIndex.keys_sorted index.SortedIndex.ancs_sorted
  step as ⟨m, hm⟩
  have hm' : m.val = 2^32 - 1 := by
    have : core.num.U32.MAX.val = 2^32 - 1 := by simp [core.num.U32.MAX, U32.rMax]
    rw [hm]; scalar_tac
  have hlen : (alloc.vec.Vec.len ix.has_data).val = N ix := by simp [N]
  have hsm := h.small
  split
  · rename_i hge; exfalso; scalar_tac
  have e1 : (alloc.vec.Vec.len ix.keys).val = ix.keys.length := by simp [alloc.vec.Vec.len]
  have e2 : (alloc.vec.Vec.len ix.ancs).val = ix.ancs.length := by simp [alloc.vec.Vec.len]
  split
  · rename_i hne
    exfalso
    simp only [bne_iff_ne, ne_eq] at hne
    apply hne; apply UScalar.eq_of_val_eq
    have := h.attrs_len
    simp [alloc.vec.Vec.len]; scalar_tac
  split
  · rename_i hne
    exfalso
    simp only [bne_iff_ne, ne_eq] at hne
    apply hne; apply UScalar.eq_of_val_eq
    have := h.tags_len
    simp [alloc.vec.Vec.len]; scalar_tac
  split
  · rename_i hne
    exfalso
    simp only [bne_iff_ne, ne_eq] at hne
    apply hne; apply UScalar.eq_of_val_eq
    have := h.fps_len
    simp [alloc.vec.Vec.len]; scalar_tac
  step with runs_ok_true ix.starts (alloc.vec.Vec.len ix.has_data) (alloc.vec.Vec.len ix.keys)
    (by omega) (by rw [hlen, h.starts_len]) (by rw [hlen]; exact fun k hk => h.starts_mono k hk)
    (by rw [hlen, e1]; exact h.starts_end)
    as ⟨b1, hb1⟩
  split
  · rename_i hb1t
    step with runs_ok_true ix.anc_start (alloc.vec.Vec.len ix.has_data) (alloc.vec.Vec.len ix.ancs)
      (by omega) (by rw [hlen, h.ast_len]) (by rw [hlen]; exact fun k hk => h.ast_mono k hk)
      (by rw [hlen, e2]; exact h.ast_end)
      as ⟨b2, hb2⟩
    split
    · rename_i hb2t
      step with keys_sorted_loop_true ix h.small h.starts_mono h.starts_end _ 0#usize hlen (by simp)
        (fun k _ hk => ⟨h.key8 k hk, h.fp_ok k hk, fun h0 => h.sorted k h0 hk⟩) as ⟨b3, hb3⟩
      split
      · rename_i hb3t
        exact ancs_sorted_loop_true ix h.small _ 0#usize hlen
          (fun k _ hk => ⟨by have := h.ast_end; have := h.run_in hk; exact this, h.ancs_ok k hk⟩)
      · rename_i hb3f
        exfalso; simp [hb3] at hb3f
    · rename_i hb2f
      exfalso; simp [hb2] at hb2f
  · rename_i hb1f
    exfalso; simp [hb1] at hb1f

end CedarxProofs.Index
