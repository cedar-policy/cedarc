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

import KernelProofs.OverlayBuild

/-!
# `prepare_overlay`: the specification

`prepare_overlay_facts`: what the three phases give when `prepare_overlay` returns `Ok`, on the
bytes of `fe` and of the base index. `prepare_overlay_spec`: the same facts read through `KRelDirect`
(the added entities and their direct parents) and `IndexSem` (the base): the overlay holds the added
entities with their closed ancestors (`OvSem`), and rules 5, 6, 7 and 9 hold.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace KernelProofs.Overlay

open KernelProofs KernelProofs.Index KernelProofs.IndexBuild

/-- What `prepare_overlay` returning `Ok` says, on bytes. -/
structure PrepFacts (base : index.SortedIndex) (fe : build_index.KEntities) (ov : overlay.Overlay) :
    Prop where
  shape : FeShape fe
  ne16 : fe.attrs.length ≤ 16
  valid : ∀ i < fe.attrs.length, ValidAt base fe fe.attrs.length i
  small : N base + fe.attrs.length < 2^32 - 1
  built : ∃ a cnt, ClosedUpTo base fe (fe.off.length - 1) a cnt fe.attrs.length fe.attrs.length ∧
    Built base fe (fe.off.length - 1) a cnt fe.attrs.length ov

theorem nil_resize {α : Type} (n : Nat) (x : α) : ([] : List α).resize n x = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.resize]

theorem prepare_overlay_facts (hplat : System.Platform.numBits = 64) (base : index.SortedIndex) (hb : IxOK base) (fe sc : build_index.KEntities)
    (ov : overlay.Overlay) :
    overlay.prepare_overlay base fe sc ov ⦃ y =>
      y.1 = core.result.Result.Ok () → PrepFacts base fe y.2.2 ⦄ := by
  unfold overlay.prepare_overlay
  have hm := U32MAX_val
  have hsm := hb.small
  have hum := usize_max_of hplat
  step with fe_shape_ok_spec fe as ⟨b, hbs⟩
  by_cases hbt : b = true
  · rw [if_pos hbt]
    have hs := hbs hbt
    have hs' := hs
    obtain ⟨hl0, hbig, -, -, htl, hane, -⟩ := hs'
    step as ⟨ni, hni⟩
    have hniv : ni.val = fe.off.length - 1 := by simp only [alloc.vec.Vec.len] at hni; scalar_tac
    step with validate_spec base hb fe hs (alloc.vec.Vec.len fe.attrs) (le_refl _) as ⟨r, hr⟩
    cases r with
    | Ok u =>
      try simp only
      obtain ⟨hne16, hval⟩ := hr rfl
      have hnev : (alloc.vec.Vec.len fe.attrs).val = fe.attrs.length := rfl
      rw [hnev] at hne16 hval
      by_cases h1 : alloc.vec.Vec.len base.has_data >= overlay.U32MAX
      · rw [if_pos h1]; fin_err
      · rw [if_neg h1]
        have hNv : (alloc.vec.Vec.len base.has_data).val = N base := rfl
        have hnil : ni.val < 2^32 := by omega
        have hnel : (alloc.vec.Vec.len fe.attrs).val ≤ 16 := by rw [hnev]; exact hne16
        step as ⟨i1, hi1⟩
        split
        · fin_err
        · rename_i h2
          step as ⟨i2, hi2⟩
          split
          · fin_err
          · rename_i h3
            have hsmall : N base + fe.attrs.length < 2^32 - 1 := by
              rw [← hNv, ← hnev]; scalar_tac
            have hrange : ni.val + N base < 2^32 := by rw [← hNv]; scalar_tac
            step as ⟨v, hv⟩
            step as ⟨v1, hv1⟩
            step as ⟨v2, hv2⟩
            step as ⟨v3, hv3⟩
            have hm64 : overlay.OVERLAY_MAX_ANCS.val = 64 := by simp [overlay.OVERLAY_MAX_ANCS]
            step as ⟨i3, hi3⟩
            step with alloc.vec.Vec.resize_spec core.clone.CloneU32 v3 i3 0#u32 rfl as ⟨v4, hv4⟩
            step as ⟨v5, hv5⟩
            step with alloc.vec.Vec.resize_spec core.clone.CloneU32 v5 (alloc.vec.Vec.len fe.attrs) 0#u32 rfl
              as ⟨v6, hv6⟩
            have e4 : v4.val = List.replicate (fe.attrs.length * 64) 0#u32 := by
              rw [hv4, hv3]
              have : i3.val = fe.attrs.length * 64 := by rw [hi3, hm64, hnev]
              simp only [this]
              exact nil_resize _ _
            have e6 : v6.val = List.replicate fe.attrs.length 0#u32 := by
              rw [hv6, hv5, hnev]; exact nil_resize _ _
            have hC0 : ClosedUpTo base fe ni.val v4 v6 (alloc.vec.Vec.len fe.attrs).val (0#usize).val := by
              have g6 : ∀ j, gv v6 j = 0 := by
                intro j; simp only [gv, e6, List.getD_eq_getElem?_getD, List.getElem?_replicate]
                split <;> rfl
              refine ⟨⟨by simp [alloc.vec.Vec.length, e4, hnev], by simp [alloc.vec.Vec.length, e6, hnev],
                fun j _ => by rw [g6]; omega⟩, fun j _ t ht => by rw [g6] at ht; omega,
                fun j hj => by simp at hj, fun j _ _ => g6 j⟩
            unfold overlay.close_direct
            step with close_direct_loop_spec base hb fe hs ni hniv hrange (alloc.vec.Vec.len fe.attrs)
              (by rw [hnev]; exact hne16) (by rw [hnev]) v4 v6 (alloc.vec.Vec.len fe.buf)
              (core.result.Result.Ok ()) true 0#usize (by simp) (fun _ => hC0) (fun _ => rfl)
              as ⟨r1, v7, v8, tot1, hr1⟩
            cases r1 with
            | Ok u1 =>
              try simp only
              have hC := hr1 rfl
              rw [hnev, hniv] at hC
              step with build_spec base hb fe hs ni hniv (alloc.vec.Vec.len fe.attrs) (by rw [hnev]; exact hne16)
                (by rw [hnev]) v7 v8 (by rw [hnev]; exact hC.wf)
                (by rw [hnev, hniv]; exact hC.refs) ov as ⟨r2, ov1, hr2⟩
              try simp only [WP.spec_ok]
              intro h
              have hB := hr2 h
              rw [hnev, hniv] at hB
              exact ⟨hs, hne16, hval, hsmall, v7, v8, hC, hB⟩
            | Err e =>
              try simp only
              try simp only [WP.spec_ok]
              intro h; exact absurd h (by simp)
    | Err e =>
      try simp only
      try simp only [WP.spec_ok]
      intro h; exact absurd h (by simp)
  · rw [if_neg hbt]
    try simp only [WP.spec_ok]
    intro h; exact absurd h (by simp)

/-! ### From bytes to UIDs -/

/-- Rule 6 as the later proofs use it: an added UID that a base entity lists as an ancestor has no
    direct parents. -/
def NamedNoParents (es_b : Entities) (us : List EntityUID) (ps : List (List EntityUID)) : Prop :=
  ∀ j (hj : j < us.length), (∃ b d', es_b.find? b = some d' ∧ us[j] ∈ d'.ancestors) → ps[j]! = []

/-- Rule 7 as the later proofs use it: the closed ancestors of each added entity are a
    duplicate-free list of at most 64 UIDs. -/
def AncBounded (es_b : Entities) (us : List EntityUID) (ps : List (List EntityUID)) : Prop :=
  ∀ j (hj : j < us.length), ∃ l : List EntityUID, l.Nodup ∧ l.length ≤ 64 ∧
    ∀ w, OvAnc es_b us ps j w ↔ w ∈ l

theorem ib_length_lt {fe : build_index.KEntities} (hs : FeShape fe) (t : Nat) :
    (ib fe.buf fe.off t).length < 2^32 := by
  have := hs.2.2.1
  simp only [ib, vbytes, List.length_map, List.length_take, List.length_drop]
  simp only [alloc.vec.Vec.length] at this
  omega

theorem refk_length_lt {base : index.SortedIndex} {fe : build_index.KEntities} (hs : FeShape fe)
    (ni r : Nat) : (refk base fe ni r).length < 2^32 := by
  simp only [refk]; split
  · exact ib_length_lt hs r
  · exact kb_length_lt base _

theorem closeKeys_iff {ix : index.SortedIndex} {es_b : Entities} {dsb addrsb}
    (hixok : IxOK ix) (hsem : IndexSem ix es_b dsb addrsb) {fe : build_index.KEntities}
    {addrs us ps} (hd : KDirect fe addrs us ps) (hs : FeShape fe) (j : Nat) (u' : EntityUID) :
    CloseKeys ix fe j (ukb u') ↔
      (u' ∈ ps[j]! ∨ ∃ p ∈ ps[j]!, ∃ d, es_b.find? p = some d ∧ u' ∈ d.ancestors) := by
  constructor
  · rintro ⟨p, h1, h2, hk⟩
    obtain ⟨u, hu, hpu⟩ := hd.par j p h1 h2
    rcases hk with hk | ⟨x, hx, hkx, hdx, t, ht1, ht2, ht3⟩
    · left
      have : u' = u := ukb_inj (by rw [← hpu]; exact ib_length_lt hs p) (hk.trans hpu)
      rw [this]; exact hu
    · right
      obtain ⟨k, hk1, hk2, hf, -, -, hanc⟩ := hsem.sound x hx hdx u (hkx.trans hpu)
      exact ⟨u, hu, dsb[k], hf, (hanc u').mpr ⟨t, ht1, ht2, ht3⟩⟩
  · rintro (hu | ⟨p, hp, d, hf, hu⟩)
    · obtain ⟨t, h1, h2, h3⟩ := hd.par' j u' hu
      exact ⟨t, h1, h2, Or.inl h3.symm⟩
    · obtain ⟨t, h1, h2, h3⟩ := hd.par' j p hp
      obtain ⟨x, hx, hkx, hdx⟩ := hsem.complete p d hf
      obtain ⟨k, hk1, hk2, hf', -, -, hanc⟩ := hsem.sound x hx hdx p hkx
      rw [hf] at hf'
      obtain rfl := Option.some_inj.mp hf'
      obtain ⟨t', ht1, ht2, ht3⟩ := (hanc u').mp hu
      exact ⟨t, h1, h2, Or.inr ⟨x, hx, hkx.trans h3.symm, hdx, t', ht1, ht2, ht3⟩⟩

open Classical in
/-- **`prepare_overlay`, accepted input.** On a base index that passes `check` and holds `es_b`,
    and added entities `fe0` that hold `es_a` with the direct parents `ps` (`KRelDirect`), where the
    ancestors of each added entity are its closure (`hclos`): when `prepare_overlay` returns `Ok`,
    the overlay holds the added entities with those ancestors (`OvSem`), its ids start at the
    number of base entries, no added UID is a base entity (rule 5), a base-named added UID has no
    parents (rule 6), no parent is an added UID (rule 9), and each closure has at most 64 UIDs
    (rule 7). -/
theorem prepare_overlay_spec (hplat : System.Platform.numBits = 64)
    {ix : index.SortedIndex} {es_b : Entities} {dsb : List EntityData} {addrsb : List (Std.U32 × Std.U32)}
    (hixok : IxOK ix) (hsem : IndexSem ix es_b dsb addrsb)
    {fe0 : build_index.KEntities} {es_a : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID} {ps : List (List EntityUID)}
    (hd : KRelDirect fe0 es_a ds addrs us ps)
    (hclos : ∀ j (hj : j < us.length) w,
      w ∈ (ds[j]'(by have := hd.len_ds; have := hd.len_us; omega)).ancestors ↔ OvAnc es_b us ps j w)
    {sc0 : build_index.KEntities} {ov0 : overlay.Overlay} {sc : build_index.KEntities}
    {ov : overlay.Overlay}
    (hprep : overlay.prepare_overlay ix fe0 sc0 ov0 = ok (.Ok (), sc, ov)) :
    OvSem ov es_a ds addrs us ∧ ov.nbase.val = N ix ∧ Disjoint es_b es_a ∧
    NamedNoParents es_b us ps ∧ NoAddedParents us ps ∧ AncBounded es_b us ps := by
  have H := prepare_overlay_facts hplat ix hixok fe0 sc0 ov0
  rw [hprep, WP.spec_ok] at H
  obtain ⟨hs, hne16, hval, hsmall, a, cnt, hC, hB⟩ := H rfl
  have hus := hd.len_us
  have hdsl := hd.len_ds
  have hal := hd.len_addrs
  have htl := hs.2.2.2.2.1
  obtain ⟨hix0, hN, hkb, hhd, hat, htg, hanc⟩ :=
    hB.facts hC.wf hne16 (le_refl _) htl
  -- the closure, on UIDs
  have hclose : ∀ j (hj : j < us.length) u', (∃ t, ast ov.ix j ≤ t ∧ t < ast ov.ix (j + 1) ∧
      kb ov.ix (anc ov.ix t) = ukb u') ↔ OvAnc es_b us ps j u' := by
    intro j hj u'
    rw [hanc j (by omega), (hC.done j (by omega)).2, closeKeys_iff hixok hsem hd.toKDirect hs]
    exact ⟨fun h => ⟨hj, h⟩, fun ⟨_, h⟩ => h⟩
  have hkey : ∀ j (hj : j < us.length), kb ov.ix j = ukb us[j] := by
    intro j hj; rw [hkb j (by omega)]; exact hd.key j (by omega)
  -- rule 5
  have hdisj : Disjoint es_b es_a := by
    intro u d hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hd.all u d hu)
    cases hf : es_b.find? us[i] with
    | none => rfl
    | some d' =>
      obtain ⟨x, hx, hkx, hdx⟩ := hsem.complete _ d' hf
      have := ((hval i (by omega)).inbase x hx (hkx.trans (hd.key i (by omega)).symm)).1
      rw [hdx] at this; cases this
  refine ⟨⟨hix0, ⟨by omega, by omega⟩, by rw [hB.kk]; omega, ⟨by omega, by rw [hN]; omega⟩,
    by rw [hB.nbase]; omega, ?_, fun j hj => hd.find j (by omega), hd.all, hkey,
    fun j hj => hhd j (by omega), ?_, ?_, ?_⟩, hB.nbase, hdisj, ?_, ?_, ?_⟩
  · -- the added UIDs are distinct (rule 3)
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij he
    apply (hval j (by omega)).dup i hij
    rw [hd.key i (by omega), hd.key j (by omega), he]
  · intro j hj
    rw [hat j (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac),
      Option.getD_some]
    exact hd.attrs j (by omega)
  · intro j hj
    rw [htg j (by omega)]
    exact hd.tags j (by omega)
  · intro j hj u'
    rw [hclos j hj u', ← hclose j hj u']
  · -- rule 6
    intro j hj ⟨b, d', hf, hmem⟩
    obtain ⟨x, hx, hkx, hdx⟩ := hsem.complete b d' hf
    obtain ⟨k, hk1, hk2, hf', -, -, hancb⟩ := hsem.sound x hx hdx b hkx
    rw [hf] at hf'
    obtain rfl := Option.some_inj.mp hf'
    obtain ⟨t, ht1, ht2, ht3⟩ := (hancb us[j]).mp hmem
    have hy := (hixok.ancs_ok x hx t ht1 ht2).1
    have h0 := ((hval j (by omega)).inbase _ hy (ht3.trans (hd.key j (by omega)).symm)).2
    have hl := hd.par_len j (by omega)
    rw [h0] at hl
    exact List.eq_nil_of_length_eq_zero hl
  · -- rule 9
    intro j hj p hp hpu
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hpu
    obtain ⟨t, h1, h2, h3⟩ := hd.par' j _ hp
    exact (hval j (by omega)).noadd t h1 h2 m (by omega) (h3.trans (hd.key m (by omega)).symm)
  · -- rule 7
    intro j hj
    have hnd := (hC.done j (by omega)).1
    let K := Akeys ix fe0 (fe0.off.length - 1) a cnt j
    let f : List UInt8 → Option EntityUID := fun k => if h : ∃ u, ukb u = k then some h.choose else none
    have hf : ∀ k u, f k = some u → ukb u = k := by
      intro k u h
      simp only [f] at h
      split at h
      · rename_i hx; obtain rfl := Option.some_inj.mp h; exact hx.choose_spec
      · cases h
    have hmemK : ∀ w, w ∈ K.filterMap f ↔ ukb w ∈ K := by
      intro w
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨k, hk, hfk⟩
        rw [hf k w hfk]; exact hk
      · intro hw
        refine ⟨ukb w, hw, ?_⟩
        have hex : ∃ u, ukb u = ukb w := ⟨w, rfl⟩
        simp only [f, dif_pos hex]
        congr 1
        exact ukb_inj (by
          have := List.getElem_of_mem hw
          obtain ⟨s, hs', he⟩ := this
          rw [← he]; simp only [K, Akeys, List.getElem_map]; exact refk_length_lt hs _ _) hex.choose_spec
    refine ⟨K.filterMap f, ?_, ?_, fun w => ?_⟩
    · apply hnd.filterMap
      intro k k' u hu hu'
      rw [← hf k u hu, ← hf k' u hu']
    · have := List.length_filterMap_le f K
      have hKl : K.length = gv cnt j := Akeys_length _ _ _ _ _ _
      have := hC.wf.cle j (by omega)
      omega
    · rw [hmemK, (hC.done j (by omega)).2, closeKeys_iff hixok hsem hd.toKDirect hs]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hj, h⟩⟩

end KernelProofs.Overlay
