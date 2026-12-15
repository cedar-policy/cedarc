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

import KernelProofs.IndexDedup
import KernelProofs.IndexFlat
import KernelProofs.IndexClosure
import KernelProofs.DecodeInstr

/-!
# `key_index`

`key_index attrs tags ks rep ent` lists, for each position `i` of `rep`, the bytes of item `rep[i]`
in `keys`, their fingerprint, whether `ent[i]` is an entity, and its attribute and tag addresses.
`key_index_spec` states the fields of the index it returns, which is `Err TooLarge` only when the
key bytes exceed `u32::MAX`.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed

namespace KernelProofs.IndexBuild

open KernelProofs.Index

/-- The bytes of the key of the representative at position `j` of `rep`. -/
def rawk (ks : build_index.Keys) (rep : alloc.vec.Vec Std.U32) (j : Nat) : List Std.U8 :=
  (ks.buf.val.drop (gv ks.off (gv rep j))).take (il ks.off (gv rep j))

/-- The start of the key of position `j` in `keys`. -/
def kst (ks : build_index.Keys) (rep : alloc.vec.Vec Std.U32) (j : Nat) : Nat :=
  ((List.range j).map (fun k => il ks.off (gv rep k))).sum

/-- The fields of `key_index` after the first `i` positions of `rep`. -/
structure KI (ks : build_index.Keys) (attrs tags rep ent : alloc.vec.Vec Std.U32) (ne : Nat) (i : Nat)
    (v3 : alloc.vec.Vec Std.U8) (v4 : alloc.vec.Vec Std.U32) (v5 : alloc.vec.Vec Std.U64)
    (v6 : alloc.vec.Vec Bool) (v7 v8 : alloc.vec.Vec Std.U32) : Prop where
  keys : v3.val = (List.range i).flatMap (rawk ks rep)
  starts : v4.val.map (·.val) = (List.range i).map (kst ks rep)
  fps : v5.val.map (·.val) =
    (List.range i).map (fun j => (ks.fp.val.getD (gv rep j) 0#u64).val)
  hd : v6.val = (List.range i).map (fun j => decide (gv ent j < ne))
  ats : v7.val.map (·.val) =
    (List.range i).map (fun j => if gv ent j < ne then gv attrs (gv ent j) else 0)
  tgs : v8.val.map (·.val) =
    (List.range i).map (fun j => if gv ent j < ne then gv tags (gv ent j) else 0)

theorem KI.start {ks : build_index.Keys} {attrs tags rep ent : alloc.vec.Vec Std.U32} {ne : Nat} :
    KI ks attrs tags rep ent ne 0 (alloc.vec.Vec.with_capacity Std.U8 c1)
      (alloc.vec.Vec.with_capacity Std.U32 c2) (alloc.vec.Vec.with_capacity Std.U64 c3)
      (alloc.vec.Vec.with_capacity Bool c4) (alloc.vec.Vec.with_capacity Std.U32 c5)
      (alloc.vec.Vec.with_capacity Std.U32 c6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [alloc.vec.Vec.with_capacity]

theorem rawk_length {ks : build_index.Keys} (h : KeysOK ks) {rep : alloc.vec.Vec Std.U32} {j : Nat}
    (hj : gv rep j < ni ks) : (rawk ks rep j).length = il ks.off (gv rep j) := by
  have := h.range hj
  simp only [rawk, List.length_take, List.length_drop, alloc.vec.Vec.length] at this ⊢
  omega

theorem flat_length {ks : build_index.Keys} (h : KeysOK ks) {rep : alloc.vec.Vec Std.U32} {i : Nat}
    (hr : ∀ j < i, gv rep j < ni ks) :
    ((List.range i).flatMap (rawk ks rep)).length = kst ks rep i := by
  induction i with
  | zero => simp [kst]
  | succ i ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (fun j hj => hr j (by omega))]
    simp [kst, List.range_succ, rawk_length h (hr i (by omega))]

theorem KI.succ {ks : build_index.Keys} {attrs tags rep ent : alloc.vec.Vec Std.U32} {ne i : Nat}
    {v3 w3 : alloc.vec.Vec Std.U8} {v4 w4 : alloc.vec.Vec Std.U32} {v5 w5 : alloc.vec.Vec Std.U64}
    {v6 w6 : alloc.vec.Vec Bool} {v7 w7 v8 w8 : alloc.vec.Vec Std.U32}
    (hk : KI ks attrs tags rep ent ne i v3 v4 v5 v6 v7 v8)
    {x4 : Std.U32} {x5 : Std.U64} {b : Bool} {x7 x8 : Std.U32}
    (h3 : w3.val = v3.val ++ rawk ks rep i)
    (h4 : w4.val = v4.val ++ [x4]) (hx4 : x4.val = kst ks rep i)
    (h5 : w5.val = v5.val ++ [x5]) (hx5 : x5.val = (ks.fp.val.getD (gv rep i) 0#u64).val)
    (h6 : w6.val = v6.val ++ [b]) (hb : b = decide (gv ent i < ne))
    (h7 : w7.val = v7.val ++ [x7])
    (hx7 : x7.val = if gv ent i < ne then gv attrs (gv ent i) else 0)
    (h8 : w8.val = v8.val ++ [x8])
    (hx8 : x8.val = if gv ent i < ne then gv tags (gv ent i) else 0) :
    KI ks attrs tags rep ent ne (i + 1) w3 w4 w5 w6 w7 w8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h3, hk.keys, List.range_succ, List.flatMap_append]; simp
  · rw [h4, List.map_append, hk.starts, List.range_succ, List.map_append]; simp [hx4]
  · rw [h5, List.map_append, hk.fps, List.range_succ, List.map_append]; simp [hx5]
  · rw [h6, hk.hd, List.range_succ, List.map_append]; simp [hb]
  · rw [h7, List.map_append, hk.ats, List.range_succ, List.map_append]; simp [hx7]
  · rw [h8, List.map_append, hk.tgs, List.range_succ, List.map_append]; simp [hx8]

theorem kst_succ (ks : build_index.Keys) (rep : alloc.vec.Vec Std.U32) (j : Nat) :
    kst ks rep (j + 1) = kst ks rep j + il ks.off (gv rep j) := by
  simp [kst, List.range_succ]

theorem kst_mono (ks : build_index.Keys) (rep : alloc.vec.Vec Std.U32) {j m : Nat} (h : j ≤ m) :
    kst ks rep j ≤ kst ks rep m := by
  induction m with
  | zero => have : j = 0 := by omega
            subst this; exact le_refl _
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h) with h' | rfl
    · rw [kst_succ]; have := ih (by omega); omega
    · exact le_refl _

theorem key_index_loop_spec (hplat : System.Platform.numBits = 64) {ks : build_index.Keys}
    (h : KeysOK ks) (attrs tags rep ent : alloc.vec.Vec Std.U32) (ne n : Std.Usize)
    (hn : n.val = rep.length) (hne : ne.val = attrs.length) (hent : ent.length = rep.length)
    (htl : tags.length = attrs.length) (hrep : ∀ j < rep.length, gv rep j < ni ks) (hnlt : rep.length < 2^32 - 1) :
    ∀ k (i : Std.Usize) v3 v4 v5 v6 v7 v8 (big : Bool), n.val - i.val = k → i.val ≤ n.val →
      (big = true → 2^32 - 1 < kst ks rep n.val) →
      (big = true ∨ KI ks attrs tags rep ent ne.val i.val v3 v4 v5 v6 v7 v8) →
      build_index.key_index_loop attrs tags ks.buf ks.off ks.fp rep ent ne n v3 v4 v5 v6 v7 v8 i big
        ⦃ r => (r.2.2.2.2.2.2 = true → 2^32 - 1 < kst ks rep n.val) ∧ (r.2.2.2.2.2.2 = true ∨
          KI ks attrs tags rep ent ne.val n.val r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1) ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i v3 v4 v5 v6 v7 v8 big hk hi hbk hinv
  rw [build_index.key_index_loop.eq_1]
  split
  · rename_i hlt
    split
    · rename_i hbig
      simp only [WP.spec_ok]
      exact ⟨fun _ => hbk hbig, Or.inl hbig⟩
    · rename_i hbig
      have hinv' : KI ks attrs tags rep ent ne.val i.val v3 v4 v5 v6 v7 v8 := by
        simp at hbig; rcases hinv with h | h; · simp_all
        exact h
      have hiN0 : i.val < rep.length := by scalar_tac
      have hlen3 : v3.length = kst ks rep i.val := by
        have := congrArg List.length hinv'.keys
        rw [flat_length h (fun j hj => hrep j (by omega))] at this
        simpa [alloc.vec.Vec.length] using this
      by_cases hbg : alloc.vec.Vec.len v3 > build_index.U32MAX
      · dsimp only
        simp only [hbg, ↓reduceIte, bind_ok]
        step as ⟨i2, hi2⟩
        have hbig' : 2^32 - 1 < kst ks rep n.val := by
          have e : v3.len.val = v3.length := by simp [alloc.vec.Vec.len]
          simp only [gt_iff_lt, UScalar.lt_equiv, u32max_val] at hbg
          have := kst_mono ks rep (show i.val ≤ n.val by omega)
          omega
        exact ih (n.val - i2.val) (by scalar_tac) i2 _ _ _ _ _ _ true rfl (by scalar_tac)
          (fun _ => hbig') (Or.inl rfl)
      · dsimp only
        simp only [hbg, ↓reduceIte, bind_ok]
        simp only [Aeneas.Std.bind_assoc]
        have hiN : i.val < rep.length := by scalar_tac
        have hrt := hrep i.val hiN
        have hsm := h.small
        have hmax := usize_max_of_64 hplat
        have hl4 := congrArg List.length hinv'.starts
        have hl5 := congrArg List.length hinv'.fps
        have hl6 := congrArg List.length hinv'.hd
        have hl7 := congrArg List.length hinv'.ats
        have hl8 := congrArg List.length hinv'.tgs
        simp only [List.length_map, List.length_range] at hl4 hl5 hl6 hl7 hl8
        have hb4 : v4.length < Usize.max := by simp only [alloc.vec.Vec.length]; omega
        have hb5 : v5.length < Usize.max := by simp only [alloc.vec.Vec.length]; omega
        have hb6 : v6.length < Usize.max := by simp only [alloc.vec.Vec.length]; omega
        have hb7 : v7.length < Usize.max := by simp only [alloc.vec.Vec.length]; omega
        have hb8 : v8.length < Usize.max := by simp only [alloc.vec.Vec.length]; omega
        have hv3 : v3.length ≤ 2^32 - 1 := by
          have : ¬ (v3.len > build_index.U32MAX) := hbg
          have e : v3.len.val = v3.length := by simp [alloc.vec.Vec.len]
          simp only [gt_iff_lt, UScalar.lt_equiv, not_lt, u32max_val] at this
          omega
        have hcont : ∀ w3 w4 w5 w6 w7 w8,
            KI ks attrs tags rep ent ne.val (i.val + 1) w3 w4 w5 w6 w7 w8 →
            (do let i2 ← i + 1#usize
                build_index.key_index_loop attrs tags ks.buf ks.off ks.fp rep ent ne n
                  w3 w4 w5 w6 w7 w8 i2 big) ⦃ r => (r.2.2.2.2.2.2 = true → 2^32 - 1 < kst ks rep n.val) ∧
              (r.2.2.2.2.2.2 = true ∨ KI ks attrs tags rep ent ne.val n.val r.1 r.2.1 r.2.2.1 r.2.2.2.1
                r.2.2.2.2.1 r.2.2.2.2.2.1) ⦄ := by
          intro w3 w4 w5 w6 w7 w8 hw
          step as ⟨i2, hi2⟩
          exact ih (n.val - i2.val) (by scalar_tac) i2 _ _ _ _ _ _ big rfl (by scalar_tac) hbk
            (Or.inr (by rw [hi2]; exact hw))
        step as ⟨t, ht⟩
        have htv : t.val = gv rep i.val := by rw [ht]; exact (gv_eq_getElem _ _ _).symm
        step with item_range_spec ks t (by omega) as ⟨r, hr, hr'⟩
        obtain ⟨o, m⟩ := r
        dsimp only at hr hr' ⊢
        simp only [lift, bind_ok]
        have hom : o.val = gv ks.off (gv rep i.val) ∧ m.val = il ks.off (gv rep i.val) := by
          rw [← htv]; exact ⟨hr, hr'⟩
        have hrng := h.range hrt
        step as ⟨v15, hv15⟩
        have hil : il ks.off (gv rep i.val) < 2^32 := by
          have h1 : gv ks.off (gv rep i.val + 1) < 2^32 := toU32_lt _
          unfold il; omega
        have hv3b : v3.length + m.val ≤ Usize.max := by rw [hom.2]; omega
        step with KernelProofs.DecodeInstr.push_bytes_spec v3 ks.buf o m (by rw [hom.1, hom.2]; exact hrng) hv3b
          as ⟨v16, hv16⟩
        step as ⟨i5, hi5⟩
        step as ⟨v17, hv17⟩
        step as ⟨i6, hi6⟩
        have h3 : v16.val = v3.val ++ rawk ks rep i.val := by
          rw [hv16, hom.1, hom.2]; rfl
        have h4 : v15.val = v4.val ++ [UScalar.cast .U32 v3.len] := hv15
        have hx4 : (UScalar.cast .U32 v3.len : Std.U32).val = kst ks rep i.val := by
          simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
          have e : v3.len.val = v3.length := by simp [alloc.vec.Vec.len]
          rw [e, hlen3]; apply Nat.mod_eq_of_lt; omega
        have h5 : v17.val = v5.val ++ [i5] := hv17
        have hx5 : i5.val = (ks.fp.val.getD (gv rep i.val) 0#u64).val := by
          rw [hi5, ← htv]; simp [U32.cast_Usize_val_eq]
        have hent' : gv ent i.val = i6.val := by rw [hi6]; rfl
        have hecast : (UScalar.cast .Usize i6 : Std.Usize).val = i6.val := by simp [U32.cast_Usize_val_eq]
        have hentne : (gv ent i.val < ne.val) ↔ (UScalar.cast .Usize i6 < ne) := by
          rw [hent', UScalar.lt_equiv, hecast]
        split
        · rename_i hlt2
          have hea : i6.val < attrs.length := by
            have := hentne.mpr hlt2; rw [hent'] at this; omega
          simp only [Aeneas.Std.bind_assoc]
          step as ⟨v21, hv21⟩
          step as ⟨i7, hi7⟩
          step as ⟨v22, hv22⟩
          step as ⟨i8, hi8⟩
          step as ⟨v23, hv23⟩
          refine hcont _ _ _ _ _ _ (KI.succ hinv' (x4 := UScalar.cast .U32 v3.len) (x5 := i5)
            (x7 := i7) (x8 := i8) h3 h4 hx4 h5 hx5 (by rw [hv21]) ?_ hv22 ?_ hv23 ?_)
          · simp only [hentne.mpr hlt2]; simp
          · rw [if_pos (hentne.mpr hlt2), hent']
            have : i7 = attrs.val[i6.val]'(by scalar_tac) := by
              rw [hi7]; simp only [hecast]
            rw [this]; exact (gv_eq_getElem _ _ _).symm
          · rw [if_pos (hentne.mpr hlt2), hent', hi8]
            simp only [hecast, gv]
        · rename_i hlt2
          simp only [Aeneas.Std.bind_assoc]
          step as ⟨v21, hv21⟩
          step as ⟨v22, hv22⟩
          step as ⟨v23, hv23⟩
          refine hcont _ _ _ _ _ _ (KI.succ hinv' (x4 := UScalar.cast .U32 v3.len) (x5 := i5)
            (x7 := 0#u32) (x8 := 0#u32) h3 h4 hx4 h5 hx5 (by rw [hv21]) ?_ hv22 ?_ hv23 ?_)
          · have := mt hentne.mp hlt2; simp [this]
          · have := mt hentne.mp hlt2; simp [this]
          · have := mt hentne.mp hlt2; simp [this]
  · rename_i hge
    have : i.val = n.val := by scalar_tac
    simp only [WP.spec_ok]
    rcases hinv with hb | hinv
    · exact ⟨fun _ => hbk hb, Or.inl hb⟩
    · exact ⟨hbk, Or.inr (this ▸ hinv)⟩

/-- The fields of the index `key_index` returns: with `starts` the starts of the `n` keys, followed
    by the end of the last one, and no ancestors. -/
def KIFields (ks : build_index.Keys) (attrs tags rep ent : alloc.vec.Vec Std.U32) (ne n : Nat)
    (ix : index.SortedIndex) : Prop :=
  ∃ w4 : alloc.vec.Vec Std.U32, ∃ x : Std.U32,
    KI ks attrs tags rep ent ne n ix.keys w4 ix.fps ix.has_data ix.attrs ix.tags ∧
    ix.starts.val = w4.val ++ [x] ∧ x.val = ix.keys.length

structure KIOut (ks : build_index.Keys) (attrs tags rep ent : alloc.vec.Vec Std.U32) (ne n : Nat)
    (ix : index.SortedIndex) : Prop where
  fields : KIFields ks attrs tags rep ent ne n ix
  anc_start : ix.anc_start.val = []
  ancs : ix.ancs.val = []

theorem key_index_spec (hplat : System.Platform.numBits = 64) {ks : build_index.Keys}
    (h : KeysOK ks) (attrs tags rep ent : alloc.vec.Vec Std.U32)
    (hent : ent.length = rep.length) (htl : tags.length = attrs.length)
    (hrep : ∀ j < rep.length, gv rep j < ni ks) (hnlt : rep.length < 2^32 - 1)
    (hne : attrs.length < 2^32) :
    build_index.key_index attrs tags ks rep ent ⦃ r =>
      (r = .Err build_index.IndexError.TooLarge ∧ 2^32 - 1 < kst ks rep rep.length) ∨
      ∃ ix, r = .Ok ix ∧ KIOut ks attrs tags rep ent attrs.length rep.length ix ⦄ := by
  unfold build_index.key_index
  have hnl : (alloc.vec.Vec.len rep).val = rep.length := by simp [alloc.vec.Vec.len]
  have hnel : (alloc.vec.Vec.len attrs).val = attrs.length := by simp [alloc.vec.Vec.len]
  dsimp only
  have hmax := usize_max_of_64 hplat
  split
  · rename_i hn
    exfalso
    have : build_index.U32MAX.val = 2^32 - 1 := u32max_val
    have := (UScalar.le_equiv _ _).mp hn
    omega
  · rename_i hn
    obtain ⟨i1, hi1, hi1v⟩ := of_spec (Usize.add_spec (x := alloc.vec.Vec.len rep) (y := 1#usize)
      (lt_usize_max64 hplat _ (by have : (1#usize).val = 1 := rfl; omega)))
    rw [hi1, bind_ok]
    have hloop := key_index_loop_spec hplat h attrs tags rep ent (alloc.vec.Vec.len attrs)
      (alloc.vec.Vec.len rep) hnl hnel hent htl hrep hnlt
    have hloop' : ∀ c1 c2 c3 c4 c5 c6, build_index.key_index_loop attrs tags ks.buf ks.off ks.fp rep ent
        (alloc.vec.Vec.len attrs) (alloc.vec.Vec.len rep) (alloc.vec.Vec.with_capacity Std.U8 c1)
        (alloc.vec.Vec.with_capacity Std.U32 c2) (alloc.vec.Vec.with_capacity Std.U64 c3)
        (alloc.vec.Vec.with_capacity Bool c4) (alloc.vec.Vec.with_capacity Std.U32 c5)
        (alloc.vec.Vec.with_capacity Std.U32 c6) 0#usize false ⦃ r =>
          (r.2.2.2.2.2.2 = true → 2^32 - 1 < kst ks rep (alloc.vec.Vec.len rep).val) ∧
          (r.2.2.2.2.2.2 = true ∨
          KI ks attrs tags rep ent (alloc.vec.Vec.len attrs).val (alloc.vec.Vec.len rep).val r.1 r.2.1
            r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1) ⦄ := fun c1 c2 c3 c4 c5 c6 =>
      hloop _ 0#usize _ _ _ _ _ _ false rfl (by simp) (fun h => absurd h (by simp)) (Or.inr KI.start)
    step with hloop' as ⟨v6, v7, v8, v9, v10, v11, big, hbo1, hbo2⟩
    by_cases hb : big = true
    · have := hbo1 hb
      simp only [hb, ite_true, WP.spec_ok]
      exact Or.inl ⟨trivial, by rw [hnl] at this; exact this⟩
    · rcases hbo2 with h1 | hki
      · exact absurd h1 hb
      rw [ite_eq_right hb]
      by_cases hlen : v6.len > build_index.U32MAX
      · rw [ite_eq_left hlen]
        simp only [WP.spec_ok]
        refine Or.inl ⟨trivial, ?_⟩
        have hl6 := congrArg List.length hki.keys
        rw [flat_length h (fun j hj => hrep j (by rw [hnl] at hj; omega)), hnl] at hl6
        have e : v6.len.val = v6.length := by simp [alloc.vec.Vec.len]
        simp only [gt_iff_lt, UScalar.lt_equiv, u32max_val] at hlen
        have : v6.length = v6.val.length := rfl
        omega
      · rw [ite_eq_right hlen]
        have hl7 := congrArg List.length hki.starts
        simp only [List.length_map, List.length_range] at hl7
        have hv6 : v6.length ≤ 2^32 - 1 := by
          have e : v6.len.val = v6.length := by simp [alloc.vec.Vec.len]
          simp only [gt_iff_lt, UScalar.lt_equiv, not_lt, u32max_val] at hlen
          omega
        have hb7 : v7.length < Usize.max := by simp only [alloc.vec.Vec.length]; omega
        simp only [lift, bind_ok]
        step as ⟨v12, hv12⟩
        right
        refine ⟨_, rfl, ?_, ?_, ?_⟩
        · show ∃ w4 x, _
          refine ⟨v7, UScalar.cast .U32 v6.len, ?_, hv12, ?_⟩
          · simpa [hnl, hnel] using hki
          · simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
            have e : v6.len.val = v6.length := by simp [alloc.vec.Vec.len]
            rw [e]; exact Nat.mod_eq_of_lt (by omega)
        · simp [alloc.vec.Vec.new]
        · simp [alloc.vec.Vec.new]

end KernelProofs.IndexBuild
