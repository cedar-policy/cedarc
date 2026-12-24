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

import CedarxProofs.OverlayClose

/-!
# `prepare_overlay`: phase C

`build` writes the overlay index: the added entities first, then one entry for each slot of each
key list, in order. `KeysAre ix ks` says the entries of `ix` have the key bytes `ks`, with their
fingerprints.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace CedarxProofs.Overlay

open CedarxProofs CedarxProofs.Index CedarxProofs.IndexBuild

/-- The entries of `ix` have the key bytes `ks`. -/
structure KeysAre (ix : index.SortedIndex) (ks : List (List UInt8)) : Prop where
  fps_len : ix.fps.length = ks.length
  starts_len : ix.starts.length = ks.length + 1
  mono : ∀ i < ks.length, st ix i ≤ st ix (i + 1)
  send : st ix ks.length = ix.keys.length
  key : ∀ i (h : i < ks.length), kb ix i = ks[i]
  key8 : ∀ i < ks.length, 8 ≤ klen ix i
  fp : ∀ i < ks.length, fp ix i = (fpOf (kb ix i)).toNat

theorem KeysAre.le_send {ix : index.SortedIndex} {ks : List (List UInt8)} (h : KeysAre ix ks) :
    ∀ d i, i + d = ks.length → st ix i ≤ ix.keys.length := by
  intro d
  induction d with
  | zero => intro i hi; rw [Nat.add_zero] at hi; rw [hi, h.send]
  | succ d ih => intro i hi; exact le_trans (h.mono i (by omega)) (ih (i + 1) (by omega))

theorem KeysAre.of_eq {ix ix' : index.SortedIndex} {ks : List (List UInt8)} (h : KeysAre ix ks)
    (h1 : ix'.keys = ix.keys) (h2 : ix'.starts = ix.starts) (h3 : ix'.fps = ix.fps) :
    KeysAre ix' ks := by
  have e1 : ∀ i, st ix' i = st ix i := by intro i; simp [st, h2]
  have e2 : ∀ i, klen ix' i = klen ix i := by intro i; simp [klen, e1]
  have e3 : ∀ i, kb ix' i = kb ix i := by intro i; simp [kb, e1, e2, h1]
  have e4 : ∀ i, Index.fp ix' i = Index.fp ix i := by intro i; simp [Index.fp, h3]
  exact ⟨by rw [h3]; exact h.fps_len, by rw [h2]; exact h.starts_len,
    fun i hi => by rw [e1, e1]; exact h.mono i hi, by rw [e1, h1]; exact h.send,
    fun i hi => by rw [e3]; exact h.key i hi, fun i hi => by rw [e2]; exact h.key8 i hi,
    fun i hi => by rw [e4, e3]; exact h.fp i hi⟩

theorem getD_append_lt {α : Type} (l : List α) (x d : α) (i : Nat) (h : i < l.length) :
    (l ++ [x]).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_eq {α : Type} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD]

theorem push_key_loop_spec (v src : alloc.vec.Vec Std.U8) (o n i : Std.Usize)
    (hsrc : o.val + n.val ≤ src.length) (hi : i.val ≤ n.val) (hlen : v.length + (n.val - i.val) < 2^32) :
    overlay.push_key_loop v src o n i ⦃ v' =>
      v'.val = v.val ++ ((src.val.drop (o.val + i.val)).take (n.val - i.val)) ⦄ := by
  rw [overlay.push_key_loop.eq_1]
  by_cases hlt : i < n
  · rw [ite_eq_left hlt]
    step as ⟨i1, hi1⟩
    step as ⟨b, hb⟩
    have hbv : b = src.val[i1.val]'(by scalar_tac) := by
      apply toU8_inj
      rw [hb]
      simp only [readU8]
      exact toBytes_get! src i1.val (by scalar_tac)
    step as ⟨v1, hv1⟩
    step as ⟨i3, hi3⟩
    apply WP.spec_mono (push_key_loop_spec v1 src o n i3 hsrc (by scalar_tac)
      (by simp only [alloc.vec.Vec.length] at hlen ⊢; rw [hv1]; simp; scalar_tac))
    intro v' hv'
    rw [hv', hv1, List.append_assoc]
    congr 1
    have e1 : o.val + i.val < src.val.length := by scalar_tac
    have e2 : o.val + i3.val = o.val + i.val + 1 := by scalar_tac
    have e3 : n.val - i.val = (n.val - i3.val) + 1 := by scalar_tac
    rw [e2, e3, List.drop_eq_getElem_cons e1, List.take_succ_cons, hbv]
    simp only [List.singleton_append]
    have : i1.val = o.val + i.val := by scalar_tac
    simp only [this]
  · rw [ite_eq_right hlt]
    simp only [WP.spec_ok]
    have : n.val - i.val = 0 := by scalar_tac
    simp [this]
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- `push_key` on a range of `src` of 8 bytes or more appends one key, and leaves the other fields
    of the index unchanged. -/
theorem push_key_spec (ix : index.SortedIndex) (ks : List (List UInt8)) (hk : KeysAre ix ks)
    (src : alloc.vec.Vec Std.U8) (o n : Std.Usize) (hsrc : o.val + n.val ≤ src.length)
    (hn8 : 8 ≤ n.val) (hks : ks.length + 2 < 2^32) :
    overlay.push_key ix src o n ⦃ y =>
      y.1 = core.result.Result.Ok () →
        KeysAre y.2 (ks ++ [vbytes src o.val n.val]) ∧ y.2.has_data = ix.has_data ∧
        y.2.attrs = ix.attrs ∧ y.2.tags = ix.tags ∧ y.2.anc_start = ix.anc_start ∧
        y.2.ancs = ix.ancs ⦄ := by
  unfold overlay.push_key
  have hm := U32MAX_val
  by_cases h8 : n < 8#usize
  · rw [ite_eq_left h8]; fin_err
  · rw [ite_eq_right h8]
    by_cases h1 : alloc.vec.Vec.len ix.keys >= overlay.U32MAX
    · rw [ite_eq_left h1]; fin_err
    · rw [ite_eq_right h1]
      step as ⟨i, hi⟩
      by_cases h2 : n >= i
      · rw [ite_eq_left h2]; fin_err
      · rw [ite_eq_right h2]
        by_cases h3 : o > overlay.U32MAX
        · rw [ite_eq_left h3]; fin_err
        · rw [ite_eq_right h3]
          have hkl : ix.keys.length + n.val < 2^32 - 1 := by
            simp only [alloc.vec.Vec.len] at h1 hi; scalar_tac
          step with push_key_loop_spec ix.keys src o n 0#usize hsrc (by simp)
            (by simp; simp only [alloc.vec.Vec.length] at hkl ⊢; omega) as ⟨v, hv⟩
          simp only [Nat.add_zero, Nat.sub_zero] at hv
          have hvl : v.length = ix.keys.length + n.val := by
            simp only [alloc.vec.Vec.length]; rw [hv]
            simp only [List.length_append, List.length_take, List.length_drop]
            simp only [alloc.vec.Vec.length] at hsrc; omega
          step as ⟨i1, hi1⟩
          step as ⟨i2, hi2⟩
          have hsl : ix.starts.length = ks.length + 1 := hk.starts_len
          step as ⟨v1, hv1⟩
          have hsv : (alloc.vec.Vec.len ix.keys).val = ix.keys.length := rfl
          step with fingerprint_spec v (alloc.vec.Vec.len ix.keys) n (by rw [hsv]; omega) as ⟨f, hf⟩
          have hfl : ix.fps.length = ks.length := hk.fps_len
          step as ⟨v2, hv2⟩
          intro _
          try refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
          have hpre : ix.keys.val <+: v.val := ⟨_, hv.symm⟩
          have hnew : vbytes v ix.keys.length n.val = vbytes src o.val n.val := by
            simp only [vbytes, hv]
            rw [List.drop_append_of_le_length (by simp [alloc.vec.Vec.length])]
            simp only [alloc.vec.Vec.length, List.drop_length, List.nil_append]
            rw [List.take_take, Nat.min_self]
          have ei2 : i2.val = ix.keys.length + n.val := by
            simp only [alloc.vec.Vec.len] at hi1; scalar_tac
          -- the fields of the new index
          set ix' : index.SortedIndex :=
            index.SortedIndex.mk v v1 v2 ix.has_data ix.attrs ix.tags ix.anc_start ix.ancs with hix'
          have hst : ∀ i ≤ ks.length, st ix' i = st ix i := by
            intro i hi
            simp only [st, hix', hv1]
            rw [getD_append_lt _ _ _ _ (by simp only [alloc.vec.Vec.length] at hsl; omega)]
          have hstm : st ix' (ks.length + 1) = ix.keys.length + n.val := by
            simp only [st, hix', hv1]
            have : ks.length + 1 = ix.starts.val.length := by simp only [alloc.vec.Vec.length] at hsl; omega
            rw [this, getD_append_eq, ei2]
          have hfp : ∀ i < ks.length, fp ix' i = fp ix i := by
            intro i hi
            simp only [fp, hix', hv2]
            rw [getD_append_lt _ _ _ _ (by have := hk.fps_len; simp only [alloc.vec.Vec.length] at this; omega)]
          have hfpm : fp ix' ks.length = f.val := by
            simp only [fp, hix', hv2]
            have : ks.length = ix.fps.val.length := by have := hk.fps_len; simp only [alloc.vec.Vec.length] at this; omega
            rw [this, getD_append_eq]
          have hin : ∀ i < ks.length, st ix i + klen ix i ≤ ix.keys.length := by
            intro i hi
            have := hk.le_send (ks.length - (i + 1)) (i + 1) (by omega)
            have := hk.mono i hi
            simp only [klen]; omega
          have hkl' : ∀ i < ks.length, klen ix' i = klen ix i := by
            intro i hi; simp only [klen, hst i (by omega), hst (i + 1) (by omega)]
          have hkb : ∀ i < ks.length, kb ix' i = kb ix i := by
            intro i hi
            simp only [kb]; rw [hkl' i hi, hst i (by omega)]
            exact JmpAct.vbytes_prefix hpre (hin i hi)
          have hsm : st ix' ks.length = ix.keys.length := by rw [hst _ (le_refl _), hk.send]
          have hklm : klen ix' ks.length = n.val := by simp only [klen, hstm, hsm]; omega
          have hkbm : kb ix' ks.length = vbytes src o.val n.val := by
            simp only [kb, hsm, hklm]; exact hnew
          refine ⟨?_, ?_, fun i hi => ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
          · simp only [hix', alloc.vec.Vec.length, hv2, List.length_append, List.length_singleton]
            have := hk.fps_len; simp only [alloc.vec.Vec.length] at this; omega
          · simp only [hix', alloc.vec.Vec.length, hv1, List.length_append, List.length_singleton]
            simp only [alloc.vec.Vec.length] at hsl; omega
          · simp only [List.length_append, List.length_singleton] at hi ⊢
            rcases Nat.lt_or_ge i ks.length with h | h
            · rw [hst i (by omega), hst (i + 1) (by omega)]; exact hk.mono i h
            · have : i = ks.length := by omega
              subst this; rw [hsm, hstm]; omega
          · simp only [List.length_append, List.length_singleton]
            rw [hstm]; simp only [hix']; rw [hvl]
          · simp only [List.length_append, List.length_singleton] at hi
            rcases Nat.lt_or_ge i ks.length with h | h
            · rw [hkb i h, hk.key i h, List.getElem_append_left h]
            · have : i = ks.length := by omega
              subst this; rw [hkbm]; simp
          · simp only [List.length_append, List.length_singleton] at hi
            rcases Nat.lt_or_ge i ks.length with h | h
            · rw [hkl' i h]; exact hk.key8 i h
            · have : i = ks.length := by omega
              subst this; rw [hklm]; exact hn8
          · simp only [List.length_append, List.length_singleton] at hi
            rcases Nat.lt_or_ge i ks.length with h | h
            · rw [hfp i h, hkb i h]; exact hk.fp i h
            · have : i = ks.length := by omega
              subst this; rw [hfpm, hf, hkbm, hsv, hnew]

theorem added_at_spec (fe : build_index.KEntities) (hs : FeShape fe) (i : Std.Usize)
    (hi : i.val < fe.attrs.length) :
    overlay.added_at fe i ⦃ r =>
      r.1.val + r.2.1.val ≤ fe.buf.length ∧ 8 ≤ r.2.1.val ∧
        vbytes fe.buf r.1.val r.2.1.val = ib fe.buf fe.off i.val ∧
        r.2.2.1 = fe.attrs.val.getD i.val 0#u32 ∧ r.2.2.2 = fe.tags.val.getD i.val 0#u32 ⦄ := by
  unfold overlay.added_at
  have hane := hs.2.2.2.2.2.1
  step with item_at fe hs i (by omega) as ⟨o, n, ho, hn, hb⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  try simp only [WP.spec_ok]
  exact ⟨ho, hn, hb, hx, hy⟩

theorem take_succ_getD {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l.getD i d] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The overlay after the entries of the added entities `0..i`. -/
structure AddedAre (fe : build_index.KEntities) (ov : overlay.Overlay) (i : Nat) : Prop where
  keys : KeysAre ov.ix ((List.range i).map (ib fe.buf fe.off))
  data : ov.ix.has_data.val = List.replicate i true
  attrs : ov.ix.attrs.val = fe.attrs.val.take i
  tags : ov.ix.tags.val = fe.tags.val.take i
  ast : ov.ix.anc_start.val = []
  ancs : ov.ix.ancs.val = []

theorem build_added_loop_spec (fe : build_index.KEntities) (hs : FeShape fe) (ne : Std.Usize)
    (hne : ne.val ≤ 16) (hne' : ne.val ≤ fe.attrs.length) (ov : overlay.Overlay)
    (res : core.result.Result Unit overlay.OverlayError) (ok1 : Bool) (i : Std.Usize)
    (hi : i.val ≤ ne.val) (hinv : ok1 = true → AddedAre fe ov i.val)
    (hok : ok1 = true → res = core.result.Result.Ok ()) :
    overlay.build_added_loop fe ne ov res ok1 i ⦃ y =>
      y.1 = core.result.Result.Ok () → res = core.result.Result.Ok () ∧
        (ok1 = true → AddedAre fe y.2 ne.val ∧ y.2.nbase = ov.nbase ∧ y.2.k = ov.k) ⦄ := by
  rw [overlay.build_added_loop.eq_1]
  have hane := hs.2.2.2.2.2.1
  have htl := hs.2.2.2.2.1
  by_cases hlt : i < ne
  · rw [ite_eq_left hlt]
    by_cases hok1 : ok1 = true
    · rw [ite_eq_left hok1]
      have hI := hinv hok1
      step with added_at_spec fe hs i (by scalar_tac) as ⟨o, n, at', tg, hq1, hq2, hq3, hq4, hq5⟩
      step with push_key_spec ov.ix _ hI.keys fe.buf o n hq1 hq2 (by simp; scalar_tac) as ⟨r, si, hr⟩
      cases r with
      | Ok u =>
        simp only
        obtain ⟨hk, hd, ha, ht, has, hanc⟩ := hr rfl
        have hdl : si.has_data.val.length < Usize.max := by
          rw [hd, hI.data]; simp; scalar_tac
        step as ⟨v, hv⟩
        have hal : si.attrs.val.length < Usize.max := by
          rw [ha, hI.attrs]; simp; scalar_tac
        step as ⟨v1, hv1⟩
        have htl' : si.tags.val.length < Usize.max := by
          rw [ht, hI.tags]; simp; scalar_tac
        step as ⟨v2, hv2⟩
        step as ⟨i1, hi1⟩
        have hI1 : AddedAre fe { ov with ix := { si with has_data := v, attrs := v1, tags := v2 } } i1.val := by
          have ei1 : i1.val = i.val + 1 := by scalar_tac
          rw [ei1]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [List.range_succ, List.map_append, List.map_singleton, ← hq3]
            exact hk.of_eq rfl rfl rfl
          · simp only; rw [hv, hd, hI.data, List.replicate_succ']
          · simp only; rw [hv1, ha, hI.attrs, hq4, take_succ_getD _ _ _ (by scalar_tac)]
          · simp only; rw [hv2, ht, hI.tags, hq5, take_succ_getD _ _ _ (by scalar_tac)]
          · simp only; rw [has, hI.ast]
          · simp only; rw [hanc, hI.ancs]
        apply WP.spec_mono (build_added_loop_spec fe hs ne hne hne' _ res ok1 i1 (by scalar_tac)
          (fun _ => hI1) hok)
        intro y hy hy0
        obtain ⟨h1, h2⟩ := hy hy0
        exact ⟨h1, fun h => (h2 h)⟩
      | Err e =>
        simp only
        step as ⟨i1, hi1⟩
        apply WP.spec_mono (build_added_loop_spec fe hs ne hne hne' _ _ false i1 (by scalar_tac)
          (fun h => by cases h) (fun h => by cases h))
        intro y hy hy0
        obtain ⟨h1, -⟩ := hy hy0
        cases h1
    · rw [ite_eq_right hok1]
      simp only [WP.spec_ok]
      intro h
      exact ⟨h, fun h' => absurd h' hok1⟩
  · rw [ite_eq_right hlt]
    simp only [WP.spec_ok]
    intro h
    refine ⟨h, fun hok1 => ?_⟩
    have hjv : i.val = ne.val := by scalar_tac
    have := hinv hok1; rw [hjv] at this; exact ⟨this, by simp, by simp⟩
termination_by ne.val - i.val
decreasing_by all_goals scalar_decr_tac

section Layout
variable (base : index.SortedIndex) (fe : build_index.KEntities) (ni : Nat)
  (a cnt : alloc.vec.Vec Std.U32) (ne : Nat)

/-- The keys of the occurrence entries before entity `j`. -/
def Occ (j : Nat) : List (List UInt8) :=
  (List.range j).flatMap (Akeys base fe ni a cnt)

/-- The overlay index after the added entities and the occurrence keys `ks`, with `nast` entries
    of `anc_start` written. -/
structure Laid (ix : index.SortedIndex) (ks : List (List UInt8)) (nast : Nat) : Prop where
  keys : KeysAre ix ((List.range ne).map (ib fe.buf fe.off) ++ ks)
  data : ix.has_data.val = List.replicate ne true ++ List.replicate ks.length false
  attrs : ix.attrs.val = fe.attrs.val.take ne ++ List.replicate ks.length 0#u32
  tags : ix.tags.val = fe.tags.val.take ne ++ List.replicate ks.length 0#u32
  ancs_len : ix.ancs.length = ks.length
  ancs_val : ∀ T < ks.length, gv ix.ancs T = ne + T
  ast_len : ix.anc_start.length = nast
  ast_val : ∀ j' < nast, j' ≤ ne → gv ix.anc_start j' = (Occ base fe ni a cnt j').length

end Layout

theorem Akeys_length (base fe ni a cnt j) : (Akeys base fe ni a cnt j).length = gv cnt j := by
  simp [Akeys]

theorem Occ_succ (base fe ni a cnt j) :
    Occ base fe ni a cnt (j + 1) = Occ base fe ni a cnt j ++ Akeys base fe ni a cnt j := by
  simp [Occ, List.range_succ, List.flatMap_append]

theorem Occ_length_le (base fe ni) (a cnt : alloc.vec.Vec Std.U32) (ne : Nat) (hw : WfA a cnt ne) :
    ∀ j ≤ ne, (Occ base fe ni a cnt j).length ≤ 64 * j := by
  intro j
  induction j with
  | zero => intro _; simp [Occ]
  | succ j ih =>
    intro hj
    rw [Occ_succ, List.length_append, Akeys_length]
    have := ih (by omega)
    have := hw.cle j (by omega)
    omega

theorem Laid.of_eq {base fe ni a cnt ne} {ix ix' : index.SortedIndex} {ks : List (List UInt8)} {nast : Nat}
    (h : Laid base fe ni a cnt ne ix ks nast) (e : ix' = ix) : Laid base fe ni a cnt ne ix' ks nast := e ▸ h

theorem build_run_loop_spec (base : index.SortedIndex) (hb : IxOK base) (fe : build_index.KEntities)
    (hs : FeShape fe) (ni : Std.Usize) (hni : ni.val = fe.off.length - 1)
    (a cnt : alloc.vec.Vec Std.U32) (ne : Std.Usize) (hne : ne.val ≤ 16)
    (hw : WfA a cnt ne.val) (hA : ARefs base ni.val a cnt ne.val) (j c total : Std.Usize)
    (hj : j.val < ne.val) (hc : c.val = gv cnt j.val) (ov : overlay.Overlay)
    (res : core.result.Result Unit overlay.OverlayError) (ok1 : Bool) (t : Std.Usize)
    (ht : t.val ≤ c.val)
    (hinv : ok1 = true → Laid base fe ni.val a cnt ne.val ov.ix
      (Occ base fe ni.val a cnt j.val ++ (Akeys base fe ni.val a cnt j.val).take t.val) (j.val + 1))
    (htot : ok1 = true → total.val = (Occ base fe ni.val a cnt j.val).length + t.val)
    (hok : ok1 = true → res = core.result.Result.Ok ()) :
    overlay.build_run_loop base fe ni ne a j c total ov res ok1 t ⦃ y =>
      y.1 = core.result.Result.Ok () → res = core.result.Result.Ok () ∧
        (ok1 = true → Laid base fe ni.val a cnt ne.val y.2.2.ix
          (Occ base fe ni.val a cnt (j.val + 1)) (j.val + 1) ∧
          y.2.1.val = (Occ base fe ni.val a cnt (j.val + 1)).length ∧
          y.2.2.nbase = ov.nbase ∧ y.2.2.k = ov.k) ⦄ := by
  rw [overlay.build_run_loop.eq_1]
  have hm64 : overlay.OVERLAY_MAX_ANCS.val = 64 := by simp [overlay.OVERLAY_MAX_ANCS]
  have hcle := hw.cle j.val hj
  have hOl := Occ_length_le base fe ni.val a cnt ne.val hw j.val (by omega)
  have hsm := hb.small
  have hbig := hs.2.1
  by_cases hlt : t < c
  · rw [ite_eq_left hlt]
    by_cases hok1 : ok1 = true
    · rw [ite_eq_left hok1]
      have hI := hinv hok1
      have htot' := htot hok1
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨r, hr⟩
      have er : r.val = gv a (j.val * 64 + t.val) := by
        have : i1.val = j.val * 64 + t.val := by scalar_tac
        rw [hr]; simp only [gv, hi2, this]; scalar_tac
      have hrr : r.val < ni.val + N base := by rw [er]; exact hA j.val hj t.val (by scalar_tac)
      step with ref_span_spec base hb fe hs ni r hni hrr as ⟨br, o, n, hsp, hn8, hbytes⟩
      have hks : ((List.range ne.val).map (ib fe.buf fe.off) ++
          (Occ base fe ni.val a cnt j.val ++ (Akeys base fe ni.val a cnt j.val).take t.val)).length + 2 < 2^32 := by
        simp only [List.length_append, List.length_map, List.length_range, List.length_take, Akeys_length]
        omega
      have hnewk : spanBytes base fe br o.val n.val = (Akeys base fe ni.val a cnt j.val)[t.val]'(by
          rw [Akeys_length]; scalar_tac) := by
        rw [hbytes, er]; simp [Akeys]
      have hstep : ∀ (si : index.SortedIndex)
          (pushed : core.result.Result Unit overlay.OverlayError)
          (X : Std.Result (index.SortedIndex × build_index.KEntities × index.SortedIndex ×
            core.result.Result Unit overlay.OverlayError)), X = ok (base, fe, si, pushed) →
          (pushed = core.result.Result.Ok () →
            KeysAre si ((List.range ne.val).map (ib fe.buf fe.off) ++
              (Occ base fe ni.val a cnt j.val ++ (Akeys base fe ni.val a cnt j.val).take (t.val + 1))) ∧
            si.has_data = ov.ix.has_data ∧ si.attrs = ov.ix.attrs ∧ si.tags = ov.ix.tags ∧
            si.anc_start = ov.ix.anc_start ∧ si.ancs = ov.ix.ancs) →
          (do
            let (base1, fe1, si, pushed) ← X
            let (total1, si1, res1, ok2) ←
              match pushed with
              | core.result.Result.Ok _ =>
                do
                let v ← alloc.vec.Vec.push si.has_data false
                let v1 ← alloc.vec.Vec.push si.attrs 0#u32
                let v2 ← alloc.vec.Vec.push si.tags 0#u32
                let i3 ← ne + total
                let i4 ← lift (UScalar.cast .U32 i3)
                let v3 ← alloc.vec.Vec.push si.ancs i4
                let total2 ← total + 1#usize
                ok (total2,
                  { si with has_data := v, attrs := v1, tags := v2, ancs := v3 },
                  res, ok1)
              | core.result.Result.Err _ => ok (total, si, pushed, false)
            let t1 ← t + 1#usize
            overlay.build_run_loop base1 fe1 ni ne a j c total1 { ov with ix := si1 } res1 ok2 t1) ⦃ y =>
            y.1 = core.result.Result.Ok () → res = core.result.Result.Ok () ∧
              (ok1 = true → Laid base fe ni.val a cnt ne.val y.2.2.ix
                (Occ base fe ni.val a cnt (j.val + 1)) (j.val + 1) ∧
                y.2.1.val = (Occ base fe ni.val a cnt (j.val + 1)).length ∧
                y.2.2.nbase = ov.nbase ∧ y.2.2.k = ov.k) ⦄ := by
        intro si pushed X hX hpush
        rw [hX]
        simp only [bind_ok]
        cases pushed with
        | Ok u =>
          obtain ⟨hk, hd, ha, htg, has, hanc⟩ := hpush rfl
          try simp only
          set K := Occ base fe ni.val a cnt j.val ++ (Akeys base fe ni.val a cnt j.val).take t.val with hK
          have hKl : K.length = (Occ base fe ni.val a cnt j.val).length + t.val := by
            rw [hK, List.length_append, List.length_take, Akeys_length]; omega
          have hK1 : Occ base fe ni.val a cnt j.val ++ (Akeys base fe ni.val a cnt j.val).take (t.val + 1) =
              K ++ [(Akeys base fe ni.val a cnt j.val)[t.val]'(by rw [Akeys_length]; scalar_tac)] := by
            rw [hK, List.append_assoc, List.take_add_one, List.getElem?_eq_getElem]; rfl
          have hdl : si.has_data.val.length < Usize.max := by
            rw [hd, hI.data]; simp; scalar_tac
          step as ⟨v, hv⟩
          have hal : si.attrs.val.length < Usize.max := by
            rw [ha, hI.attrs]; simp; scalar_tac
          step as ⟨v1, hv1⟩
          have htl : si.tags.val.length < Usize.max := by
            rw [htg, hI.tags]; simp; scalar_tac
          step as ⟨v2, hv2⟩
          step as ⟨i3, hi3⟩
          step as ⟨i4, hi4⟩
          have hcl : si.ancs.val.length < Usize.max := by
            rw [hanc]; have := hI.ancs_len; simp only [alloc.vec.Vec.length] at this; scalar_tac
          step as ⟨v3, hv3⟩
          step as ⟨total2, htotal2⟩
          step as ⟨t1, ht1⟩
          have hI1 : Laid base fe ni.val a cnt ne.val
              { ov with ix := { si with has_data := v, attrs := v1, tags := v2, ancs := v3 } }.ix
              (Occ base fe ni.val a cnt j.val ++ (Akeys base fe ni.val a cnt j.val).take t1.val) (j.val + 1) := by
            have et1 : t1.val = t.val + 1 := by scalar_tac
            rw [et1, hK1]
            have hl1 : (K ++ [(Akeys base fe ni.val a cnt j.val)[t.val]'(by rw [Akeys_length]; scalar_tac)]).length
                = K.length + 1 := by simp
            refine ⟨(hK1 ▸ hk).of_eq rfl rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only; rw [hv, hd, hI.data, hl1, List.replicate_succ', List.append_assoc]
            · simp only; rw [hv1, ha, hI.attrs, hl1, List.replicate_succ', List.append_assoc]
            · simp only; rw [hv2, htg, hI.tags, hl1, List.replicate_succ', List.append_assoc]
            · simp only [alloc.vec.Vec.length]; rw [hv3, hanc, hl1]
              have := hI.ancs_len; simp only [alloc.vec.Vec.length] at this; simp [this]
            · intro T hT
              rw [hl1] at hT
              simp only [gv, hv3, hanc]
              have hal' := hI.ancs_len
              simp only [alloc.vec.Vec.length] at hal'
              rcases Nat.lt_or_ge T K.length with h | h
              · rw [getD_append_lt _ _ _ _ (by omega)]; exact hI.ancs_val T h
              · have hT' : T = K.length := by omega
                subst hT'
                rw [← hal', getD_append_eq, hi4]
                simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
                rw [hi3, htot', hal', hKl]
                have : ne.val + ((Occ base fe ni.val a cnt j.val).length + t.val) < 2^32 := by
                  have := hw.cle; omega
                scalar_tac
            · simp only; rw [has]; exact hI.ast_len
            · simp only; rw [has]; exact hI.ast_val
          apply WP.spec_mono (build_run_loop_spec base hb fe hs ni hni a cnt ne hne hw hA j c total2 hj hc
            _ res ok1 t1 (by scalar_tac) (fun _ => hI1)
            (fun _ => by rw [htotal2, htot']; scalar_tac) hok)
          intro y hy hy0
          obtain ⟨h1, h2⟩ := hy hy0
          exact ⟨h1, fun h => by have := h2 h; simpa using this⟩
        | Err e =>
          try simp only
          step as ⟨t1, ht1⟩
          apply WP.spec_mono (build_run_loop_spec base hb fe hs ni hni a cnt ne hne hw hA j c total hj hc
            _ _ false t1 (by scalar_tac) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h))
          intro y hy hy0
          obtain ⟨h1, -⟩ := hy hy0
          cases h1
      have hpk : KeysAre ov.ix ((List.range ne.val).map (ib fe.buf fe.off) ++
          (Occ base fe ni.val a cnt j.val ++ (Akeys base fe ni.val a cnt j.val).take t.val)) := hI.keys
      have hK1' : (List.range ne.val).map (ib fe.buf fe.off) ++
            (Occ base fe ni.val a cnt j.val ++ (Akeys base fe ni.val a cnt j.val).take t.val) ++
            [spanBytes base fe br o.val n.val] =
          (List.range ne.val).map (ib fe.buf fe.off) ++
            (Occ base fe ni.val a cnt j.val ++ (Akeys base fe ni.val a cnt j.val).take (t.val + 1)) := by
        rw [hnewk, List.append_assoc, List.append_assoc, List.take_add_one, List.getElem?_eq_getElem]
        rfl
      by_cases hbr : br = true
      · rw [ite_eq_left hbr]
        have hsp' : o.val + n.val ≤ base.keys.length := by
          simpa [SpanOK, hbr] using hsp
        obtain ⟨p1, hpe, hp1⟩ := of_spec (push_key_spec ov.ix _ hpk base.keys o n hsp' hn8 hks)
        rw [hpe]
        obtain ⟨q1, q2⟩ := p1
        simp only at hp1
        refine hstep q2 q1 _ (by simp only [bind_ok]; rfl) (fun h => ?_)
        obtain ⟨h1, h2⟩ := hp1 h
        refine ⟨?_, h2⟩
        rw [← hK1']; simpa [spanBytes, hbr] using h1
      · rw [ite_eq_right hbr]
        have hsp' : o.val + n.val ≤ fe.buf.length := by
          simpa [SpanOK, hbr] using hsp
        obtain ⟨p1, hpe, hp1⟩ := of_spec (push_key_spec ov.ix _ hpk fe.buf o n hsp' hn8 hks)
        rw [hpe]
        obtain ⟨q1, q2⟩ := p1
        simp only at hp1
        refine hstep q2 q1 _ (by simp only [bind_ok]; rfl) (fun h => ?_)
        obtain ⟨h1, h2⟩ := hp1 h
        refine ⟨?_, h2⟩
        rw [← hK1']; simpa [spanBytes, hbr] using h1
    · rw [ite_eq_right hok1]
      simp only [WP.spec_ok]
      intro h
      exact ⟨h, fun h' => absurd h' hok1⟩
  · rw [ite_eq_right hlt]
    simp only [WP.spec_ok]
    intro h
    refine ⟨h, fun hok1 => ?_⟩
    have htc : t.val = gv cnt j.val := by scalar_tac
    have hI := hinv hok1
    rw [htc, ← Akeys_length, List.take_length, ← Occ_succ] at hI
    refine ⟨hI, ?_, by simp, by simp⟩
    rw [htot hok1, Occ_succ, List.length_append, htc, Akeys_length]
termination_by c.val - t.val
decreasing_by all_goals scalar_decr_tac

theorem build_loop0_spec (base : index.SortedIndex) (hb : IxOK base) (fe : build_index.KEntities)
    (hs : FeShape fe) (ni : Std.Usize) (hni : ni.val = fe.off.length - 1)
    (ne : Std.Usize) (hne : ne.val ≤ 16) (a cnt : alloc.vec.Vec Std.U32)
    (hw : WfA a cnt ne.val) (hA : ARefs base ni.val a cnt ne.val) (ov : overlay.Overlay)
    (total : Std.Usize) (res : core.result.Result Unit overlay.OverlayError) (ok1 : Bool)
    (j : Std.Usize) (hj : j.val ≤ ne.val)
    (hinv : ok1 = true → Laid base fe ni.val a cnt ne.val ov.ix (Occ base fe ni.val a cnt j.val) j.val ∧
      total.val = (Occ base fe ni.val a cnt j.val).length)
    (hres : ok1 = false → res ≠ core.result.Result.Ok ()) :
    overlay.build_loop0 base.keys base.starts base.fps base.has_data base.attrs base.tags
      base.anc_start base.ancs fe ni ne a cnt ov total res ok1 j ⦃ y =>
      (y.2.2.2 = true → ok1 = true ∧
        Laid base fe ni.val a cnt ne.val y.1.ix (Occ base fe ni.val a cnt ne.val) ne.val ∧
        y.2.1.val = (Occ base fe ni.val a cnt ne.val).length ∧
        y.1.nbase = ov.nbase ∧ y.1.k = ov.k) ∧
      (y.2.2.2 = false → y.2.2.1 ≠ core.result.Result.Ok ()) ⦄ := by
  rw [overlay.build_loop0.eq_1]
  have hm64 : overlay.OVERLAY_MAX_ANCS.val = 64 := by simp [overlay.OVERLAY_MAX_ANCS]
  by_cases hlt : j < ne
  · rw [ite_eq_left hlt]
    by_cases hok1 : ok1 = true
    · rw [ite_eq_left hok1]
      obtain ⟨hI, htot⟩ := hinv hok1
      have hOl := Occ_length_le base fe ni.val a cnt ne.val hw j.val (by scalar_tac)
      step as ⟨i, hi⟩
      have hal : ov.ix.anc_start.val.length < Usize.max := by
        have := hI.ast_len; simp only [alloc.vec.Vec.length] at this; scalar_tac
      step as ⟨v8, hv8⟩
      have hcl : j.val < cnt.length := by have := hw.clen; scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨c, hc⟩
      have ec : c.val = gv cnt j.val := by simp only [gv, ← hi1]; scalar_tac
      have hcle := hw.cle j.val (by scalar_tac)
      have hc1 : (if c ≤ overlay.OVERLAY_MAX_ANCS then ok c else ok overlay.OVERLAY_MAX_ANCS :
          Std.Result Std.Usize) = ok c := by
        rw [ite_eq_left (by scalar_tac)]
      rw [hc1]
      simp only [bind_ok]
      have hI0 : Laid base fe ni.val a cnt ne.val { ov with ix := { ov.ix with anc_start := v8 } }.ix
          (Occ base fe ni.val a cnt j.val ++ (Akeys base fe ni.val a cnt j.val).take (0#usize).val)
          (j.val + 1) := by
        have e0 : (0#usize).val = 0 := rfl
        rw [e0, List.take_zero, List.append_nil]
        refine ⟨hI.keys.of_eq rfl rfl rfl, hI.data, hI.attrs, hI.tags, hI.ancs_len, hI.ancs_val, ?_, ?_⟩
        · simp only [alloc.vec.Vec.length]; rw [hv8]; simp only [List.length_append, List.length_singleton]
          have := hI.ast_len; simp only [alloc.vec.Vec.length] at this; omega
        · intro j' hj' hj'n
          have hl := hI.ast_len
          simp only [alloc.vec.Vec.length] at hl
          simp only [gv, hv8]
          rcases Nat.lt_or_ge j' j.val with h | h
          · rw [getD_append_lt _ _ _ _ (by omega)]; exact hI.ast_val j' h hj'n
          · have : j' = j.val := by omega
            subst this
            rw [← hl, getD_append_eq, hi]
            simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
            rw [htot]; scalar_tac
      unfold overlay.build_run
      step with build_run_loop_spec base hb fe hs ni hni a cnt ne hne hw hA j c total (by scalar_tac) ec
        _ (core.result.Result.Ok ()) true 0#usize (by simp) (fun _ => hI0)
        (fun _ => by simp [htot]) (fun _ => rfl) as ⟨r, total1, ov1, hr⟩
      cases r with
      | Ok u =>
        simp only
        step as ⟨j1, hj1⟩
        obtain ⟨hL, ht1, hnb, hk⟩ := hr rfl
        apply WP.spec_mono (build_loop0_spec base hb fe hs ni hni ne hne a cnt hw hA ov1 total1 res ok1 j1
          (by scalar_tac) (fun _ => by
            have e : j1.val = j.val + 1 := by scalar_tac
            rw [e]; exact ⟨hL, ht1⟩) hres)
        intro y hy
        refine ⟨fun hy0 => ?_, hy.2⟩
        obtain ⟨h1, h2, h3, h4, h5⟩ := hy.1 hy0
        refine ⟨h1, h2, h3, ?_, ?_⟩
        · rw [h4, hnb]
        · rw [h5, hk]
      | Err e =>
        simp only
        step as ⟨j1, hj1⟩
        apply WP.spec_mono (build_loop0_spec base hb fe hs ni hni ne hne a cnt hw hA ov1 total1 _ false j1
          (by scalar_tac) (fun h => by cases h) (fun _ => by simp))
        intro y hy
        refine ⟨fun hy0 => ?_, hy.2⟩
        obtain ⟨h1, -⟩ := hy.1 hy0
        cases h1
    · rw [ite_eq_right hok1]
      simp only [WP.spec_ok]
      exact ⟨fun h => absurd h hok1, fun _ => hres (by simpa using hok1)⟩
  · rw [ite_eq_right hlt]
    simp only [WP.spec_ok]
    refine ⟨fun hok1 => ?_, hres⟩
    have hjv : j.val = ne.val := by scalar_tac
    obtain ⟨h1, h2⟩ := hinv hok1
    rw [hjv] at h1 h2
    exact ⟨hok1, h1, h2, by simp, by simp⟩
termination_by ne.val - j.val
decreasing_by all_goals scalar_decr_tac

theorem build_loop1_spec (ov : overlay.Overlay) (total x : Std.Usize) (htot : total.val < 2^31)
    (hx : x.val ≤ total.val + 1)
    (hl : ov.ix.anc_start.length + (total.val + 1 - x.val) < 2^31) :
    overlay.build_loop1 ov total x ⦃ ov' =>
      ov'.ix.anc_start.val = ov.ix.anc_start.val ++
          List.replicate (total.val + 1 - x.val) (UScalar.cast .U32 total) ∧
        ov'.ix.keys = ov.ix.keys ∧ ov'.ix.starts = ov.ix.starts ∧ ov'.ix.fps = ov.ix.fps ∧
        ov'.ix.has_data = ov.ix.has_data ∧ ov'.ix.attrs = ov.ix.attrs ∧ ov'.ix.tags = ov.ix.tags ∧
        ov'.ix.ancs = ov.ix.ancs ∧ ov'.nbase = ov.nbase ∧ ov'.k = ov.k ⦄ := by
  rw [overlay.build_loop1.eq_1]
  step as ⟨i, hi⟩
  by_cases hlt : x < i
  · rw [ite_eq_left hlt]
    step as ⟨i1, hi1⟩
    have hal : ov.ix.anc_start.val.length < Usize.max := by
      simp only [alloc.vec.Vec.length] at hl; scalar_tac
    step as ⟨v, hv⟩
    step as ⟨x1, hx1⟩
    apply WP.spec_mono (build_loop1_spec { ov with ix := { ov.ix with anc_start := v } } total x1 htot
      (by scalar_tac) (by simp only [alloc.vec.Vec.length]; rw [hv]; simp only [alloc.vec.Vec.length] at hl; simp; scalar_tac))
    intro ov' h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    refine ⟨?_, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    rw [h1]; simp only; rw [hv, List.append_assoc, hi1]
    congr 1
    have e : total.val + 1 - x.val = (total.val + 1 - x1.val) + 1 := by scalar_tac
    rw [e, List.replicate_succ]; rfl
  · rw [ite_eq_right hlt]
    simp only [WP.spec_ok]
    have e : total.val + 1 - x.val = 0 := by scalar_tac
    simp [e]
termination_by total.val + 1 - x.val
decreasing_by scalar_decr_tac

/-- The overlay index `build` writes, for the closed key lists `a`, `cnt`. -/
structure Built (base : index.SortedIndex) (fe : build_index.KEntities) (ni : Nat)
    (a cnt : alloc.vec.Vec Std.U32) (ne : Nat) (ov : overlay.Overlay) : Prop where
  nbase : ov.nbase.val = N base
  kk : ov.k.val = ne
  keys : KeysAre ov.ix ((List.range ne).map (ib fe.buf fe.off) ++ Occ base fe ni a cnt ne)
  data : ov.ix.has_data.val = List.replicate ne true ++
    List.replicate (Occ base fe ni a cnt ne).length false
  attrs : ov.ix.attrs.val = fe.attrs.val.take ne ++
    List.replicate (Occ base fe ni a cnt ne).length 0#u32
  tags : ov.ix.tags.val = fe.tags.val.take ne ++
    List.replicate (Occ base fe ni a cnt ne).length 0#u32
  ancs_len : ov.ix.ancs.length = (Occ base fe ni a cnt ne).length
  ancs_val : ∀ T < (Occ base fe ni a cnt ne).length, gv ov.ix.ancs T = ne + T
  ast_len : ov.ix.anc_start.length = ne + (Occ base fe ni a cnt ne).length + 1
  ast_head : ∀ j' < ne, gv ov.ix.anc_start j' = (Occ base fe ni a cnt j').length
  ast_tail : ∀ j', ne ≤ j' → j' < ne + (Occ base fe ni a cnt ne).length + 1 →
    gv ov.ix.anc_start j' = (Occ base fe ni a cnt ne).length

theorem build_spec (base : index.SortedIndex) (hb : IxOK base) (fe : build_index.KEntities)
    (hs : FeShape fe) (ni : Std.Usize) (hni : ni.val = fe.off.length - 1)
    (ne : Std.Usize) (hne : ne.val ≤ 16) (hne' : ne.val ≤ fe.attrs.length)
    (a cnt : alloc.vec.Vec Std.U32) (hw : WfA a cnt ne.val) (hA : ARefs base ni.val a cnt ne.val)
    (ov : overlay.Overlay) :
    overlay.build base fe ni ne a cnt ov ⦃ y =>
      y.1 = core.result.Result.Ok () → Built base fe ni.val a cnt ne.val y.2 ⦄ := by
  unfold overlay.build
  have hsm := hb.small
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨v, hv⟩
  step as ⟨v1, hv1⟩
  step as ⟨v2, hv2⟩
  step as ⟨v3, hv3⟩
  step as ⟨v4, hv4⟩
  step as ⟨v5, hv5⟩
  step as ⟨v6, hv6⟩
  step as ⟨v7, hv7⟩
  step as ⟨v8, hv8⟩
  have hA0 : AddedAre fe { nbase := i1, k := i2, ix := index.SortedIndex.mk v v8 v2 v3 v4 v5 v6 v7 } 0 := by
    have e8 : v8.val = [0#u32] := by rw [hv8, hv1]; rfl
    refine ⟨⟨?_, ?_, fun i hi => by simp at hi, ?_, fun i hi => by simp at hi,
      fun i hi => by simp at hi, fun i hi => by simp at hi⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp [alloc.vec.Vec.length, hv2]
    · simp [alloc.vec.Vec.length, e8]
    · simp [st, e8, alloc.vec.Vec.length, hv]
    · simp [hv3]
    · simp [hv4]
    · simp [hv5]
    · simp [hv6]
    · simp [hv7]
  unfold overlay.build_added
  step with build_added_loop_spec fe hs ne hne hne' _ (core.result.Result.Ok ()) true 0#usize (by simp)
    (fun _ => hA0) (fun _ => rfl) as ⟨r, ov1, hr⟩
  cases r with
  | Ok u =>
    simp only
    obtain ⟨hAd, hnb, hk⟩ := hr rfl
    have hL0 : Laid base fe ni.val a cnt ne.val ov1.ix (Occ base fe ni.val a cnt (0#usize).val)
        (0#usize).val := by
      have e0 : (0#usize).val = 0 := rfl
      rw [e0]
      have eO : Occ base fe ni.val a cnt 0 = [] := by simp [Occ]
      rw [eO]
      refine ⟨by simpa using hAd.keys, by simpa using hAd.data, by simpa using hAd.attrs,
        by simpa using hAd.tags, ?_, fun T hT => by simp at hT, ?_, fun j' hj' => by omega⟩
      · simp [alloc.vec.Vec.length, hAd.ancs]
      · simp [alloc.vec.Vec.length, hAd.ast]
    step with build_loop0_spec base hb fe hs ni hni ne hne a cnt hw hA ov1 0#usize _ true 0#usize (by simp)
      (fun _ => ⟨hL0, by simp [Occ]⟩) (fun h => by cases h) as ⟨ov2, total, res, ok1, h0, h0'⟩
    by_cases hok : ok1 = true
    · rw [ite_eq_left hok]
      obtain ⟨hL, htot, hnb2, hk2⟩ := h0 hok
      have hastl : ov2.ix.anc_start.length = ne.val := hL.ast_len
      have hOl := Occ_length_le base fe ni.val a cnt ne.val hw ne.val (le_refl _)
      step with build_loop1_spec ov2 total 0#usize (by scalar_tac) (by simp)
        (by rw [hastl]; simp; omega) as ⟨ov3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      try simp only [WP.spec_ok]
      intro _
      have hl0 := hL.ast_len
      simp only [alloc.vec.Vec.length] at hl0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h9, hnb2, hnb, hi1]
        have : (alloc.vec.Vec.len base.has_data).val = N base := rfl
        have hlt : (alloc.vec.Vec.len base.has_data).val < 2^32 := by omega
        simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
        rw [Nat.mod_eq_of_lt hlt, this]
      · rw [h10, hk2, hk, hi2]; scalar_tac
      · exact hL.keys.of_eq h2 h3 h4
      · rw [h5]; exact hL.data
      · rw [h6]; exact hL.attrs
      · rw [h7]; exact hL.tags
      · rw [h8]; exact hL.ancs_len
      · rw [h8]; exact hL.ancs_val
      · simp only [alloc.vec.Vec.length]; rw [h1]; simp; omega
      · intro j' hj'
        simp only [gv]; rw [h1]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp only [alloc.vec.Vec.length] at hastl; omega),
          ← List.getD_eq_getElem?_getD]
        exact hL.ast_val j' (by omega) (by omega)
      · intro j' h1' h2'
        simp only [gv]; rw [h1, List.getD_append_right _ _ _ _ (by simp only [alloc.vec.Vec.length] at hastl; omega)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        rw [ite_eq_left (by simp only [alloc.vec.Vec.length] at hastl; simp; omega)]
        simp only [Option.getD_some, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
        rw [htot]; have := hOl; scalar_tac
    · rw [ite_eq_right hok]
      simp only [WP.spec_ok]
      intro h
      exact absurd h (h0' (by simpa using hok))
  | Err e =>
    simp only
    simp only [WP.spec_ok]
    intro h
    exact absurd h (by simp)

theorem Occ_prefix (base fe ni a cnt) : ∀ d j, Occ base fe ni a cnt j <+: Occ base fe ni a cnt (j + d) := by
  intro d
  induction d with
  | zero => intro j; exact List.prefix_refl _
  | succ d ih =>
    intro j
    have := ih j
    rw [show j + (d + 1) = (j + d) + 1 by omega, Occ_succ]
    exact this.trans (List.prefix_append _ _)

theorem Occ_get (base fe ni a cnt) (ne j s : Nat) (hj : j < ne)
    (hs : s < (Akeys base fe ni a cnt j).length) :
    ∃ h : (Occ base fe ni a cnt j).length + s < (Occ base fe ni a cnt ne).length,
      (Occ base fe ni a cnt ne)[(Occ base fe ni a cnt j).length + s] = (Akeys base fe ni a cnt j)[s] := by
  obtain ⟨t, ht⟩ := Occ_prefix base fe ni a cnt (ne - (j + 1)) (j + 1)
  rw [show j + 1 + (ne - (j + 1)) = ne by omega, Occ_succ] at ht
  have hl : (Occ base fe ni a cnt j).length + s < (Occ base fe ni a cnt ne).length := by
    rw [← ht]; simp; omega
  refine ⟨hl, ?_⟩
  simp only [← ht]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

theorem Occ_length_mono (base fe ni a cnt) {j k : Nat} (h : j ≤ k) :
    (Occ base fe ni a cnt j).length ≤ (Occ base fe ni a cnt k).length := by
  have := (Occ_prefix base fe ni a cnt (k - j) j).length_le
  rwa [show j + (k - j) = k by omega] at this

/-- What the overlay index `build` wrote says about the lookups. -/
theorem Built.facts {base : index.SortedIndex} {fe : build_index.KEntities} {ni : Nat}
    {a cnt : alloc.vec.Vec Std.U32} {ne : Nat} {ov : overlay.Overlay} (h : Built base fe ni a cnt ne ov)
    (hw : WfA a cnt ne) (hne : ne ≤ 16) (hne' : ne ≤ fe.attrs.length) (htl : fe.tags.length = fe.attrs.length) :
    IxOK0 ov.ix ∧ N ov.ix = ne + (Occ base fe ni a cnt ne).length ∧
    (∀ j < ne, kb ov.ix j = ib fe.buf fe.off j) ∧ (∀ j < ne, hasData ov.ix j = true) ∧
    (∀ j < ne, ov.ix.attrs.val.getD j 0#u32 = fe.attrs.val.getD j 0#u32) ∧
    (∀ j < ne, ov.ix.tags.val.getD j 0#u32 = fe.tags.val.getD j 0#u32) ∧
    (∀ j < ne, ∀ w, (∃ t, ast ov.ix j ≤ t ∧ t < ast ov.ix (j + 1) ∧ kb ov.ix (anc ov.ix t) = w) ↔
      w ∈ Akeys base fe ni a cnt j) := by
  set L := (Occ base fe ni a cnt ne).length with hL
  have hOl := Occ_length_le base fe ni a cnt ne hw ne (le_refl _)
  have hN : N ov.ix = ne + L := by
    simp only [N, alloc.vec.Vec.length]; rw [h.data]; simp [L]
  have hks : ((List.range ne).map (ib fe.buf fe.off) ++ Occ base fe ni a cnt ne).length = ne + L := by simp [hL]
  have hk := h.keys
  have hal' : fe.attrs.val.length = fe.attrs.length := rfl
  have htl' : fe.tags.val.length = fe.tags.length := rfl
  have hast : ∀ j ≤ ne, ast ov.ix j = (Occ base fe ni a cnt j).length := by
    intro j hj
    simp only [ast]
    rcases Nat.lt_or_ge j ne with e | e
    · exact h.ast_head j e
    · have : j = ne := by omega
      subst this; exact h.ast_tail j (le_refl _) (by omega)
  have hastT : ∀ j, ne ≤ j → j ≤ ne + L → ast ov.ix j = L := fun j h1 h2 => h.ast_tail j h1 (by omega)
  have hanc : ∀ t < L, anc ov.ix t = ne + t := fun t ht => h.ancs_val t ht
  have hkbO : ∀ t (ht : t < L), kb ov.ix (ne + t) = (Occ base fe ni a cnt ne)[t] := by
    intro t ht
    rw [hk.key (ne + t) (by rw [hks]; omega), List.getElem_append_right (by simp)]
    simp
  have hastL : ∀ j ≤ ne + L, ast ov.ix j ≤ L := by
    intro j hj
    rcases Nat.lt_or_ge j ne with e | e
    · rw [hast j (by omega)]; exact Occ_length_mono base fe ni a cnt (by omega)
    · rw [hastT j e hj]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hN, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hN]; omega
  · rw [hN, hk.fps_len, hks]
  · simp only [alloc.vec.Vec.length]; rw [hN, h.attrs]; simp; omega
  · simp only [alloc.vec.Vec.length]; rw [hN, h.tags]; simp; omega
  · rw [hN, hk.starts_len, hks]
  · intro i hi; rw [hN] at hi; exact hk.mono i (by rw [hks]; omega)
  · rw [hN, ← hks]; exact le_of_eq hk.send
  · rw [hN, h.ast_len]
  · intro i hi
    rw [hN] at hi
    rcases Nat.lt_or_ge (i + 1) ne with e | e
    · rw [hast i (by omega), hast (i + 1) (by omega)]; exact Occ_length_mono base fe ni a cnt (by omega)
    · rcases Nat.lt_or_ge i ne with e2 | e2
      · rw [hast i (by omega), hastT (i + 1) e (by omega)]; exact Occ_length_mono base fe ni a cnt (by omega)
      · rw [hastT i e2 (by omega), hastT (i + 1) e (by omega)]
  · rw [hN, hastT (ne + L) (by omega) (le_refl _), h.ancs_len]
  · intro i hi; rw [hN] at hi; exact hk.key8 i (by rw [hks]; omega)
  · intro i hi; rw [hN] at hi; exact hk.fp i (by rw [hks]; omega)
  · intro i hi t h1 h2
    rw [hN] at hi ⊢
    have htL : t < L := lt_of_lt_of_le h2 (hastL (i + 1) (by omega))
    refine ⟨by rw [hanc t htL]; omega, fun h3 => ?_⟩
    rw [hanc t htL, hanc (t - 1) (by omega)]; omega
  · intro j hj
    rw [hk.key j (by rw [hks]; omega), List.getElem_append_left (by simp; omega)]
    simp
  · intro j hj
    simp only [hasData, h.data]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
    simp [hj]
  · intro j hj
    rw [h.attrs, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
      List.getElem?_take, ite_eq_left hj, ← List.getD_eq_getElem?_getD]
  · intro j hj
    rw [h.tags, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
      List.getElem?_take, ite_eq_left hj, ← List.getD_eq_getElem?_getD]
  · intro j hj w
    have e1 := hast j (by omega)
    have e2 := hast (j + 1) (by omega)
    rw [e1, e2, Occ_succ, List.length_append]
    have hOj := Occ_length_mono base fe ni a cnt (show j + 1 ≤ ne by omega)
    rw [Occ_succ, List.length_append] at hOj
    constructor
    · rintro ⟨t, h1, h2, h3⟩
      have htL : t < L := by omega
      rw [hanc t htL, hkbO t htL] at h3
      obtain ⟨hl, hg⟩ := Occ_get base fe ni a cnt ne j (t - (Occ base fe ni a cnt j).length) hj (by omega)
      rw [← h3]
      have : (Occ base fe ni a cnt j).length + (t - (Occ base fe ni a cnt j).length) = t := by omega
      simp only [this] at hg
      rw [hg]
      exact List.getElem_mem _
    · intro hw'
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hw'
      obtain ⟨hl, hg⟩ := Occ_get base fe ni a cnt ne j s hj hs
      refine ⟨(Occ base fe ni a cnt j).length + s, by omega, by omega, ?_⟩
      rw [hanc _ hl, hkbO _ hl, hg]

end CedarxProofs.Overlay
