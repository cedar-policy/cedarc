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

import CedarxProofs.OverlayPrep

/-!
# `prepare_overlay`: phase B

The closure of an added entity `j`, with rule 9: the key list `A_j` of `close_one` holds the direct
parents and the base ancestors of the parents that are base entities.

`a` has `64` slots per added entity and `cnt[j]` of them are used. A slot holds a reference: `r < ni`
is item `r` of `fe` (a parent key), and `r ≥ ni` is entry `r - ni` of the base (a base ancestor).
`refk` is the key bytes of a reference, `Akeys` the key bytes of the used slots of `j`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace CedarxProofs.Overlay

open CedarxProofs CedarxProofs.Index CedarxProofs.IndexBuild

/-- The key bytes of reference `r`. -/
def refk (base : index.SortedIndex) (fe : build_index.KEntities) (ni r : Nat) : List UInt8 :=
  if r < ni then ib fe.buf fe.off r else kb base (r - ni)

/-- The key bytes of the used slots of added entity `j`, in order. -/
def Akeys (base : index.SortedIndex) (fe : build_index.KEntities) (ni : Nat)
    (a cnt : alloc.vec.Vec Std.U32) (j : Nat) : List (List UInt8) :=
  (List.range (gv cnt j)).map fun t => refk base fe ni (gv a (j * 64 + t))

/-- The slot arrays have `64` slots and one count per entity, and the counts fit. -/
structure WfA (a cnt : alloc.vec.Vec Std.U32) (ne : Nat) : Prop where
  alen : a.length = ne * 64
  clen : cnt.length = ne
  cle : ∀ j < ne, gv cnt j ≤ 64

/-- Every used slot holds a reference to an item of `fe` or an entry of the base. -/
def ARefs (base : index.SortedIndex) (ni : Nat) (a cnt : alloc.vec.Vec Std.U32) (ne : Nat) : Prop :=
  ∀ j < ne, ∀ t < gv cnt j, gv a (j * 64 + t) < ni + N base

/-- The range of a key: in the base keys or in `fe.buf`. -/
def SpanOK (base : index.SortedIndex) (fe : build_index.KEntities) (b : Bool) (o n : Nat) : Prop :=
  o + n ≤ (if b then base.keys.length else fe.buf.length)

def spanBytes (base : index.SortedIndex) (fe : build_index.KEntities) (b : Bool) (o n : Nat) :
    List UInt8 :=
  if b then vbytes base.keys o n else vbytes fe.buf o n

theorem ref_span_spec (base : index.SortedIndex) (hb : IxOK base) (fe : build_index.KEntities)
    (hs : FeShape fe) (ni r : Std.Usize) (hni : ni.val = fe.off.length - 1)
    (hr : r.val < ni.val + N base) :
    overlay.ref_span base fe ni r ⦃ x =>
      SpanOK base fe x.1 x.2.1.val x.2.2.val ∧ 8 ≤ x.2.2.val ∧
        spanBytes base fe x.1 x.2.1.val x.2.2.val = refk base fe ni.val r.val ⦄ := by
  have hbig := hs.2.1
  have hsm := hb.small
  unfold overlay.ref_span
  by_cases hlt : r < ni
  · rw [ite_eq_left hlt]
    step with item_at fe hs r (by scalar_tac) as ⟨o, n, ho, hn, hbb⟩
    try simp only [WP.spec_ok]
    refine ⟨by simpa [SpanOK] using ho, hn, ?_⟩
    simp only [spanBytes, refk, ite_eq_right, Bool.false_eq_true, ite_false]
    rw [ite_eq_left (by scalar_tac)]
    exact hbb
  · rw [ite_eq_right hlt]
    step as ⟨i, hi⟩
    have hiN : i.val < N base := by scalar_tac
    step with key_spec base i (by scalar_tac) as ⟨o, n, ho, hn⟩
    try simp only [WP.spec_ok]
    have hk := hb.key_in hiN
    refine ⟨by simp only [SpanOK, ite_true]; rw [ho, hn]; scalar_tac, by rw [hn]; have := hb.key8 _ hiN; scalar_tac, ?_⟩
    simp only [spanBytes, refk, ite_true]
    rw [ite_eq_right (by scalar_tac)]
    have : r.val - ni.val = i.val := by scalar_tac
    rw [this, ho, hn]; rfl

theorem span_eq_spec (base : index.SortedIndex) (fe : build_index.KEntities)
    (ba : Bool) (oa na : Std.Usize) (bb : Bool) (ob nb : Std.Usize)
    (ha : SpanOK base fe ba oa.val na.val) (ha8 : 8 ≤ na.val)
    (hb : SpanOK base fe bb ob.val nb.val) (hb8 : 8 ≤ nb.val) :
    overlay.span_eq base fe ba oa na bb ob nb ⦃ e =>
      e = true ↔ spanBytes base fe ba oa.val na.val = spanBytes base fe bb ob.val nb.val ⦄ := by
  unfold overlay.span_eq
  cases ba <;> cases bb <;> simp only [SpanOK, spanBytes, ite_true, Bool.false_eq_true, ite_false] at ha hb ⊢
  · step with key_cmp_eq_iff fe.buf oa na fe.buf ob nb ha ha8 hb hb8 as ⟨c, hc⟩
    try simp only [WP.spec_ok]
    simpa using hc
  · step with key_cmp_eq_iff fe.buf oa na base.keys ob nb ha ha8 hb hb8 as ⟨c, hc⟩
    try simp only [WP.spec_ok]
    simpa using hc
  · step with key_cmp_eq_iff base.keys oa na fe.buf ob nb ha ha8 hb hb8 as ⟨c, hc⟩
    try simp only [WP.spec_ok]
    simpa using hc
  · step with key_cmp_eq_iff base.keys oa na base.keys ob nb ha ha8 hb hb8 as ⟨c, hc⟩
    try simp only [WP.spec_ok]
    simpa using hc

theorem contains_ref_loop_spec (base : index.SortedIndex) (hb : IxOK base)
    (fe : build_index.KEntities) (hs : FeShape fe) (ni : Std.Usize) (hni : ni.val = fe.off.length - 1)
    (a : alloc.vec.Vec Std.U32) (j : Std.Usize) (br : Bool) (or nr c t : Std.Usize)
    (hj : j.val < 2^20) (hlen : (j.val + 1) * 64 ≤ a.length) (hc : c.val ≤ 64)
    (hsl : ∀ s < c.val, gv a (j.val * 64 + s) < ni.val + N base)
    (hq : SpanOK base fe br or.val nr.val) (hq8 : 8 ≤ nr.val) (ht : t.val ≤ c.val) :
    overlay.contains_ref_loop base fe ni a j br or nr c t ⦃ e =>
      e = true ↔ ∃ s, t.val ≤ s ∧ s < c.val ∧
        refk base fe ni.val (gv a (j.val * 64 + s)) = spanBytes base fe br or.val nr.val ⦄ := by
  rw [overlay.contains_ref_loop.eq_1]
  have hbig := hs.2.1
  by_cases hlt : t < c
  · rw [ite_eq_left hlt]
    have h64 : t < overlay.OVERLAY_MAX_ANCS := by
      have : overlay.OVERLAY_MAX_ANCS.val = 64 := by simp [overlay.OVERLAY_MAX_ANCS]
      scalar_tac
    rw [ite_eq_left h64]
    have hm64 : overlay.OVERLAY_MAX_ANCS.val = 64 := by simp [overlay.OVERLAY_MAX_ANCS]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨x, hx⟩
    have hts : t.val < 64 := by scalar_tac
    have e2 : i2.val = gv a (j.val * 64 + t.val) := by
      have : i1.val = j.val * 64 + t.val := by scalar_tac
      simp only [gv, hi2, this]
    have ex : x.val = gv a (j.val * 64 + t.val) := by rw [hx]; scalar_tac
    have hxr : x.val < ni.val + N base := by rw [ex]; exact hsl t.val (by scalar_tac)
    step with ref_span_spec base hb fe hs ni x hni hxr as ⟨bx, ox, nx, hxk, hx8, hxb⟩
    step with span_eq_spec base fe bx ox nx br or nr hxk hx8 hq hq8 as ⟨e, he⟩
    by_cases het : e = true
    · rw [ite_eq_left het]
      simp only [WP.spec_ok, true_iff]
      exact ⟨t.val, le_refl _, by scalar_tac, by rw [← ex, ← hxb]; exact he.mp het⟩
    · rw [ite_eq_right het]
      step as ⟨t1, ht1⟩
      apply WP.spec_mono (contains_ref_loop_spec base hb fe hs ni hni a j br or nr c t1 hj hlen hc hsl
        hq hq8 (by scalar_tac))
      intro r hr
      rw [hr]
      constructor
      · rintro ⟨s', h1, h2, h3⟩
        exact ⟨s', by scalar_tac, h2, h3⟩
      · rintro ⟨s', h1, h2, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with e' | e'
        · exfalso; apply het; apply he.mpr; rw [hxb, ex, e']; exact h3
        · exact ⟨s', by scalar_tac, h2, h3⟩
  · rw [ite_eq_right hlt]
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro s hs1 hs2; scalar_tac
termination_by c.val - t.val
decreasing_by scalar_decr_tac

theorem gv_set (v : alloc.vec.Vec Std.U32) (k : Std.Usize) (x : Std.U32) (i : Nat)
    (hk : k.val < v.length) :
    gv (alloc.vec.Vec.set v k x) i = if i = k.val then x.val else gv v i := by
  simp only [gv, alloc.vec.Vec.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = k.val
  · simp [h, hk]
  · simp [h, Ne.symm h]

theorem set_length (v : alloc.vec.Vec Std.U32) (k : Std.Usize) (x : Std.U32) :
    (alloc.vec.Vec.set v k x).length = v.length := by
  simp [alloc.vec.Vec.set_val_eq]

theorem Akeys_mem {base : index.SortedIndex} {fe : build_index.KEntities} {ni : Nat}
    {a cnt : alloc.vec.Vec Std.U32} {j : Nat} {w : List UInt8} :
    w ∈ Akeys base fe ni a cnt j ↔ ∃ s, s < gv cnt j ∧ refk base fe ni (gv a (j * 64 + s)) = w := by
  simp only [Akeys, List.mem_map, List.mem_range]

/-- `contains_ref`: is the key of `r` among the used slots of `j`? -/
theorem contains_ref_spec (base : index.SortedIndex) (hb : IxOK base) (fe : build_index.KEntities)
    (hs : FeShape fe) (ni : Std.Usize) (hni : ni.val = fe.off.length - 1)
    (a cnt : alloc.vec.Vec Std.U32) (ne : Nat) (hw : WfA a cnt ne) (hne : ne ≤ 16)
    (hA : ARefs base ni.val a cnt ne) (j r : Std.Usize) (hj : j.val < ne) (hr : r.val < ni.val + N base) :
    overlay.contains_ref base fe ni a cnt j r ⦃ e =>
      e = true ↔ refk base fe ni.val r.val ∈ Akeys base fe ni.val a cnt j.val ⦄ := by
  unfold overlay.contains_ref
  step with ref_span_spec base hb fe hs ni r hni hr as ⟨br, or, nr, hxk, hx8, hxb⟩
  have hcl : j.val < cnt.val.length := by have := hw.clen; scalar_tac
  step as ⟨i, hi⟩
  step as ⟨c, hc⟩
  have ec : c.val = gv cnt j.val := by simp only [gv, ← hi]; scalar_tac
  have hle := hw.cle j.val hj
  apply WP.spec_mono (contains_ref_loop_spec base hb fe hs ni hni a j br or nr c 0#usize
    (by scalar_tac) (by have := hw.alen; nlinarith) (by scalar_tac)
    (fun s hs' => hA j.val hj s (by scalar_tac)) hxk hx8 (by simp))
  intro e he
  rw [he, Akeys_mem]
  constructor
  · rintro ⟨s', -, h2, h3⟩
    exact ⟨s', by scalar_tac, by rw [h3, hxb]⟩
  · rintro ⟨s', h2, h3⟩
    exact ⟨s', by simp, by scalar_tac, by rw [h3, hxb]⟩

/-- The effect of a successful `add_unique` on the slot arrays: the key list of `j` gains the key of
    `r` unless it is there, the lists of the other entities are unchanged. -/
structure AddOK (base : index.SortedIndex) (fe : build_index.KEntities) (ni : Nat)
    (a cnt a' cnt' : alloc.vec.Vec Std.U32) (ne j r : Nat) : Prop where
  wf : WfA a' cnt' ne
  refs : ARefs base ni a' cnt' ne
  frame : ∀ j' < ne, j' ≠ j → gv cnt' j' = gv cnt j' ∧
    ∀ s < 64, gv a' (j' * 64 + s) = gv a (j' * 64 + s)
  keys : Akeys base fe ni a' cnt' j =
    if refk base fe ni r ∈ Akeys base fe ni a cnt j then Akeys base fe ni a cnt j
    else Akeys base fe ni a cnt j ++ [refk base fe ni r]

theorem add_unique_spec (base : index.SortedIndex) (hb : IxOK base) (fe : build_index.KEntities)
    (hs : FeShape fe) (ni : Std.Usize) (hni : ni.val = fe.off.length - 1)
    (hrange : ni.val + N base < 2^32)
    (a cnt : alloc.vec.Vec Std.U32) (ne : Nat) (hw : WfA a cnt ne) (hne : ne ≤ 16)
    (hA : ARefs base ni.val a cnt ne) (j r tot : Std.Usize) (hj : j.val < ne)
    (hr : r.val < ni.val + N base) :
    overlay.add_unique base fe ni a cnt j r tot ⦃ x =>
      x.1 = core.result.Result.Ok () → AddOK base fe ni.val a cnt x.2.1 x.2.2.1 ne j.val r.val ⦄ := by
  unfold overlay.add_unique
  have hcl : j.val < cnt.val.length := by have := hw.clen; scalar_tac
  step with contains_ref_spec base hb fe hs ni hni a cnt ne hw hne hA j r hj hr as ⟨b, hbb⟩
  by_cases hbt : b = true
  · rw [ite_eq_left hbt]
    simp only [WP.spec_ok]
    intro _
    refine ⟨hw, hA, fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩, ?_⟩
    rw [ite_eq_left (hbb.mp hbt)]
  · rw [ite_eq_right hbt]
    have hbf : refk base fe ni.val r.val ∉ Akeys base fe ni.val a cnt j.val :=
      fun h => hbt (hbb.mpr h)
    step as ⟨i, hi⟩
    step as ⟨c, hc⟩
    have ec : c.val = gv cnt j.val := by simp only [gv, ← hi]; scalar_tac
    have hle := hw.cle j.val hj
    have hm64 : overlay.OVERLAY_MAX_ANCS.val = 64 := by simp [overlay.OVERLAY_MAX_ANCS]
    by_cases hcf : c >= overlay.OVERLAY_MAX_ANCS
    · rw [ite_eq_left hcf]; step as ⟨i1, hi1⟩; fin_err
    · rw [ite_eq_right hcf]
      have hc63 : c.val < 64 := by scalar_tac
      step with ref_span_spec base hb fe hs ni r hni hr as ⟨br, or, nr, hxk, hx8, hxb⟩
      have hm := U32MAX_val
      by_cases ht1 : tot >= overlay.U32MAX
      · rw [ite_eq_left ht1]; fin_err
      · rw [ite_eq_right ht1]
        step as ⟨i1, hi1⟩
        by_cases ht2 : nr >= i1
        · rw [ite_eq_left ht2]; fin_err
        · rw [ite_eq_right ht2]
          step as ⟨tot1, htot1⟩
          step as ⟨i2, hi2⟩
          step as ⟨slot, hslot⟩
          have hsl : slot.val = j.val * 64 + c.val := by scalar_tac
          have hal := hw.alen
          have hslt : slot < alloc.vec.Vec.len a := by
            simp only [alloc.vec.Vec.len]; scalar_tac
          rw [ite_eq_left hslt]
          have hjc : j < alloc.vec.Vec.len cnt := by simp only [alloc.vec.Vec.len]; scalar_tac
          rw [ite_eq_left hjc]
          have hslv : slot.val < a.length := by scalar_tac
          step with alloc.vec.Vec.index_mut_usize_spec a slot hslv as ⟨y, back, hyb, hback⟩
          step as ⟨i5, hi5⟩
          step as ⟨i6, hi6⟩
          step with alloc.vec.Vec.index_mut_usize_spec cnt j hcl as ⟨y2, back2, hyb2, hback2⟩
          step as ⟨i7, hi7⟩
          intro _
          subst hback hback2
          have ei5 : i5.val = r.val := by scalar_tac
          have ei7 : i7.val = c.val + 1 := by scalar_tac
          have hla : (alloc.vec.Vec.set a slot i5).length = a.length := set_length _ _ _
          have hlc : (alloc.vec.Vec.set cnt j i7).length = cnt.length := set_length _ _ _
          have ga : ∀ i, gv (alloc.vec.Vec.set a slot i5) i = if i = slot.val then r.val else gv a i := by
            intro i; rw [gv_set _ _ _ _ hslv, ei5]
          have gc : ∀ i, gv (alloc.vec.Vec.set cnt j i7) i = if i = j.val then c.val + 1 else gv cnt i := by
            intro i; rw [gv_set _ _ _ _ hcl, ei7]
          have hnew : ∀ j' < ne, j' ≠ j.val → ∀ s, s < 64 → j' * 64 + s ≠ slot.val := by
            intro j' hj' hne' s hs'
            rw [hsl]; intro h
            have : j' = j.val := by omega
            exact hne' this
          refine ⟨⟨by rw [hla]; exact hw.alen, by rw [hlc]; exact hw.clen, ?_⟩, ?_, ?_, ?_⟩
          · intro j' hj'
            rw [gc]
            by_cases h : j' = j.val
            · simp [h]; omega
            · simp [h]; exact hw.cle j' hj'
          · intro j' hj' t ht
            rw [gc] at ht
            by_cases h : j' = j.val
            · subst h
              simp at ht
              rw [ga]
              by_cases ht' : t = c.val
              · subst ht'
                simp [hsl]
                omega
              · rw [ite_eq_right (by omega)]
                exact hA _ hj' t (by omega)
            · simp [h] at ht
              rw [ga, ite_eq_right (hnew j' hj' h t (by have := hw.cle j' hj'; omega))]
              exact hA j' hj' t ht
          · intro j' hj' hne'
            refine ⟨?_, fun s hs' => ?_⟩
            · rw [gc, ite_eq_right hne']
            · rw [ga, ite_eq_right (hnew j' hj' hne' s hs')]
          · rw [ite_eq_right hbf]
            simp only [Akeys]
            rw [gc, ite_eq_left rfl, List.range_succ, List.map_append, ← ec]
            congr 1
            · apply List.map_congr_left
              intro t ht
              rw [List.mem_range] at ht
              rw [ga, ite_eq_right (by omega)]
            · simp only [List.map_cons, List.map_nil]
              rw [ga, ite_eq_left hsl.symm]

/-- A successful run of some closure code on entity `j`: the key list of `j` gains exactly the keys
    `S`, stays duplicate-free, and the lists of the other entities are unchanged. -/
structure ExtOK (base : index.SortedIndex) (fe : build_index.KEntities) (ni : Nat)
    (a cnt a' cnt' : alloc.vec.Vec Std.U32) (ne j : Nat) (S : List UInt8 → Prop) : Prop where
  wf : WfA a' cnt' ne
  refs : ARefs base ni a' cnt' ne
  frame : ∀ j' < ne, j' ≠ j → gv cnt' j' = gv cnt j' ∧
    ∀ s < 64, gv a' (j' * 64 + s) = gv a (j' * 64 + s)
  nodup : (Akeys base fe ni a cnt j).Nodup → (Akeys base fe ni a' cnt' j).Nodup
  mem : ∀ w, w ∈ Akeys base fe ni a' cnt' j ↔ w ∈ Akeys base fe ni a cnt j ∨ S w

theorem ExtOK.refl {base fe ni} {a cnt : alloc.vec.Vec Std.U32} {ne j : Nat}
    (hw : WfA a cnt ne) (hA : ARefs base ni a cnt ne) :
    ExtOK base fe ni a cnt a cnt ne j (fun _ => False) :=
  ⟨hw, hA, fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩, id, fun w => by simp⟩

theorem ExtOK.trans {base fe ni} {a cnt a' cnt' a'' cnt'' : alloc.vec.Vec Std.U32} {ne j : Nat}
    {S T : List UInt8 → Prop} (h1 : ExtOK base fe ni a cnt a' cnt' ne j S)
    (h2 : ExtOK base fe ni a' cnt' a'' cnt'' ne j T) :
    ExtOK base fe ni a cnt a'' cnt'' ne j (fun w => S w ∨ T w) :=
  ⟨h2.wf, h2.refs,
   fun j' hj' hne => by
     obtain ⟨c1, s1⟩ := h1.frame j' hj' hne
     obtain ⟨c2, s2⟩ := h2.frame j' hj' hne
     exact ⟨c2.trans c1, fun s hs => (s2 s hs).trans (s1 s hs)⟩,
   fun h => h2.nodup (h1.nodup h),
   fun w => by
     rw [h2.mem, h1.mem]
     tauto⟩

theorem ExtOK.congr {base fe ni} {a cnt a' cnt' : alloc.vec.Vec Std.U32} {ne j : Nat}
    {S T : List UInt8 → Prop} (h : ExtOK base fe ni a cnt a' cnt' ne j S) (hST : ∀ w, S w ↔ T w) :
    ExtOK base fe ni a cnt a' cnt' ne j T :=
  ⟨h.wf, h.refs, h.frame, h.nodup, fun w => by rw [h.mem]; exact or_congr_right (hST w)⟩

theorem AddOK.ext {base fe ni} {a cnt a' cnt' : alloc.vec.Vec Std.U32} {ne j r : Nat}
    (h : AddOK base fe ni a cnt a' cnt' ne j r) :
    ExtOK base fe ni a cnt a' cnt' ne j (fun w => w = refk base fe ni r) := by
  refine ⟨h.wf, h.refs, h.frame, fun hn => ?_, fun w => ?_⟩
  · rw [h.keys]
    split
    · exact hn
    · rename_i hm
      rw [List.nodup_append]
      exact ⟨hn, List.nodup_singleton _, fun x hx y hy hxy => hm (by
        rw [List.mem_singleton.mp hy] at hxy; rw [← hxy]; exact hx)⟩
  · rw [h.keys]
    split
    · rename_i hm
      constructor
      · exact Or.inl
      · rintro (h1 | h1)
        · exact h1
        · rw [h1]; exact hm
    · simp [or_comm]

/-- `add_run`: the loop over the base ancestor ids `ancs[x..hi]`. -/
theorem add_run_loop_spec (base : index.SortedIndex) (hb : IxOK base) (fe : build_index.KEntities)
    (hs : FeShape fe) (ni : Std.Usize) (hni : ni.val = fe.off.length - 1)
    (hrange : ni.val + N base < 2^32) (a cnt : alloc.vec.Vec Std.U32) (ne : Nat)
    (hne : ne ≤ 16) (j hi tot : Std.Usize)
    (res : core.result.Result Unit overlay.OverlayError) (ok1 : Bool) (x : Std.Usize)
    (hw : ok1 = true → WfA a cnt ne) (hA : ok1 = true → ARefs base ni.val a cnt ne)
    (hj : j.val < ne) (hhi : hi.val ≤ base.ancs.length)
    (hid : ∀ t, x.val ≤ t → t < hi.val → anc base t < N base) (hx : x.val ≤ hi.val)
    (hok : ok1 = true → res = core.result.Result.Ok ()) :
    overlay.add_run_loop base fe ni a cnt j hi tot res ok1 x ⦃ y =>
      y.1 = core.result.Result.Ok () → res = core.result.Result.Ok () ∧
        (ok1 = true → ExtOK base fe ni.val a cnt y.2.1 y.2.2.1 ne j.val
          (fun w => ∃ t, x.val ≤ t ∧ t < hi.val ∧ kb base (anc base t) = w)) ⦄ := by
  rw [overlay.add_run_loop.eq_1]
  by_cases hlt : x < hi
  · rw [ite_eq_left hlt]
    by_cases hok1 : ok1 = true
    · rw [ite_eq_left hok1]
      have hw' := hw hok1
      have hA' := hA hok1
      have hxl : x.val < base.ancs.val.length := by scalar_tac
      step as ⟨i, hi'⟩
      step as ⟨i1, hi1⟩
      have ei1 : i1.val = anc base x.val := by
        simp only [anc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxl, Option.getD_some]
        have : i.val = (base.ancs.val[x.val]'hxl).val := by rw [hi']
        scalar_tac
      have hxN := hid x.val (le_refl _) (by scalar_tac)
      step as ⟨r, hr⟩
      have hrr : r.val < ni.val + N base := by scalar_tac
      step with add_unique_spec base hb fe hs ni hni hrange a cnt ne hw' hne hA' j r tot hj hrr as ⟨r1, a1, cnt1, tot1, hr1⟩
      cases r1 with
      | Ok u =>
        simp only
        step as ⟨x1, hx1⟩
        have hao := hr1 rfl
        apply WP.spec_mono (add_run_loop_spec base hb fe hs ni hni hrange a1 cnt1 ne hne
          j hi tot1 res ok1 x1 (fun _ => hao.wf) (fun _ => hao.refs) hj hhi
          (fun t h1 h2 => hid t (by scalar_tac) h2) (by scalar_tac) hok)
        intro y hy hy0
        obtain ⟨h1, h2⟩ := hy hy0
        refine ⟨h1, fun _ => ?_⟩
        have hext := hao.ext
        have h3 := h2 hok1
        refine (hext.trans h3).congr (fun w => ?_)
        have hrk : refk base fe ni.val r.val = kb base (anc base x.val) := by
          simp only [refk]
          rw [ite_eq_right (by scalar_tac)]
          have : r.val - ni.val = anc base x.val := by scalar_tac
          rw [this]
        constructor
        · rintro (h | ⟨t, ht1, ht2, ht3⟩)
          · exact ⟨x.val, le_refl _, by scalar_tac, by rw [← hrk, h]⟩
          · exact ⟨t, by scalar_tac, ht2, ht3⟩
        · rintro ⟨t, ht1, ht2, ht3⟩
          rcases Nat.eq_or_lt_of_le ht1 with e | e
          · left
            rw [← ht3, ← e, hrk]
          · right; exact ⟨t, by scalar_tac, ht2, ht3⟩
      | Err e =>
        simp only
        step as ⟨x1, hx1⟩
        apply WP.spec_mono (add_run_loop_spec base hb fe hs ni hni hrange a1 cnt1 ne hne
          j hi tot1 _ false x1 (fun h => by cases h) (fun h => by cases h) hj hhi
          (fun t h1 h2 => hid t (by scalar_tac) h2) (by scalar_tac) (fun h => by cases h))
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
    exact ⟨h, fun hok1 => (ExtOK.refl (hw hok1) (hA hok1)).congr (fun w => by
      constructor
      · intro hf; exact absurd hf id
      · rintro ⟨t, ht1, ht2, -⟩; scalar_tac)⟩
termination_by hi.val - x.val
decreasing_by all_goals scalar_decr_tac

/-- The base ancestors of the base entity with the key `q`, if there is one. -/
def BaseAnc (base : index.SortedIndex) (q : List UInt8) (w : List UInt8) : Prop :=
  ∃ x < N base, kb base x = q ∧ hasData base x = true ∧
    ∃ t, ast base x ≤ t ∧ t < ast base (x + 1) ∧ kb base (anc base t) = w

theorem add_base_ancestors_spec (base : index.SortedIndex) (hb : IxOK base)
    (fe : build_index.KEntities) (hs : FeShape fe) (ni : Std.Usize)
    (hni : ni.val = fe.off.length - 1) (hrange : ni.val + N base < 2^32)
    (a cnt : alloc.vec.Vec Std.U32) (ne : Nat) (hw : WfA a cnt ne) (hne : ne ≤ 16)
    (hA : ARefs base ni.val a cnt ne) (j o n tot : Std.Usize) (hj : j.val < ne)
    (hq : o.val + n.val ≤ fe.buf.length) (hq8 : 8 ≤ n.val) :
    overlay.add_base_ancestors base fe ni a cnt j o n tot ⦃ y =>
      y.1 = core.result.Result.Ok () → ExtOK base fe ni.val a cnt y.2.1 y.2.2.1 ne j.val
        (BaseAnc base (vbytes fe.buf o.val n.val)) ⦄ := by
  unfold overlay.add_base_ancestors
  step with entity_spec base hb 0#u32 fe.buf o n hq hq8 as ⟨o1, ho1⟩
  cases o1 with
  | none =>
    simp only
    simp only [WP.spec_ok]
    intro _
    refine (ExtOK.refl hw hA).congr (fun w => ?_)
    constructor
    · intro h; exact absurd h id
    · rintro ⟨x, hx, hk, hd, -⟩
      have := ho1 x hx hk
      rw [hd] at this; cases this
  | some b =>
    obtain ⟨hbN, hbk, hbd⟩ := ho1
    simp only
    have hsm := hb.small
    have hrun := hb.run_in hbN
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨lo, hlo⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨hi0, hhi0⟩
    have elo : lo.val = ast base b.val := by
      simp only [ast]; scalar_tac
    have ehi : hi0.val = ast base (b.val + 1) := by
      have : i3.val = b.val + 1 := by scalar_tac
      simp only [ast]; scalar_tac
    have hle : hi0 ≤ alloc.vec.Vec.len base.ancs := by
      simp only [alloc.vec.Vec.len]; scalar_tac
    rw [ite_eq_left hle]
    simp only [bind_ok]
    unfold overlay.add_run
    have hid : ∀ t, lo.val ≤ t → t < hi0.val → anc base t < N base := fun t h1 h2 =>
      (hb.ancs_ok b.val hbN t (by omega) (by omega)).1
    apply WP.spec_mono (add_run_loop_spec base hb fe hs ni hni hrange a cnt ne hne j hi0 tot
      (core.result.Result.Ok ()) true lo (fun _ => hw) (fun _ => hA) hj
      (by scalar_tac) hid (by rw [elo, ehi]; exact hb.ast_mono b.val hbN) (fun _ => rfl))
    intro y hy hy0
    obtain ⟨-, h2⟩ := hy hy0
    refine (h2 rfl).congr (fun w => ?_)
    constructor
    · rintro ⟨t, h1, h2, h3⟩
      exact ⟨b.val, hbN, hbk, hbd, t, by omega, by omega, h3⟩
    · rintro ⟨x, hx, hk, hd, t, h1, h2, h3⟩
      have : x = b.val := kb_inj hb hx hbN (hk.trans hbk.symm)
      subst this
      exact ⟨t, by omega, by omega, h3⟩

/-- The keys a direct parent item `p` of `fe` brings: its own and, for a base entity, its base
    ancestors. -/
def ParentKeys (base : index.SortedIndex) (fe : build_index.KEntities) (p : Nat) (w : List UInt8) :
    Prop :=
  w = ib fe.buf fe.off p ∨ BaseAnc base (ib fe.buf fe.off p) w

theorem close_one_loop_spec (base : index.SortedIndex) (hb : IxOK base) (fe : build_index.KEntities)
    (hs : FeShape fe) (ni : Std.Usize) (hni : ni.val = fe.off.length - 1)
    (hrange : ni.val + N base < 2^32) (a cnt : alloc.vec.Vec Std.U32) (ne : Nat)
    (hne : ne ≤ 16) (j tot pe : Std.Usize)
    (res : core.result.Result Unit overlay.OverlayError) (ok1 : Bool) (t : Std.Usize)
    (hw : ok1 = true → WfA a cnt ne) (hA : ok1 = true → ARefs base ni.val a cnt ne)
    (hj : j.val < ne) (hpe : pe.val ≤ ni.val) (ht : t.val ≤ pe.val)
    (hok : ok1 = true → res = core.result.Result.Ok ()) :
    overlay.close_one_loop base fe.buf fe.off fe.pst fe.attrs fe.tags ni a cnt j tot pe res ok1 t ⦃ y =>
      y.1 = core.result.Result.Ok () → res = core.result.Result.Ok () ∧
        (ok1 = true → ExtOK base fe ni.val a cnt y.2.1 y.2.2.1 ne j.val
          (fun w => ∃ p, t.val ≤ p ∧ p < pe.val ∧ ParentKeys base fe p w)) ⦄ := by
  rw [overlay.close_one_loop.eq_1]
  by_cases hlt : t < pe
  · rw [ite_eq_left hlt]
    by_cases hok1 : ok1 = true
    · rw [ite_eq_left hok1]
      have hw' := hw hok1
      have hA' := hA hok1
      have htni : t.val < ni.val := by scalar_tac
      have htr : t.val < ni.val + N base := by scalar_tac
      step with add_unique_spec base hb fe hs ni hni hrange a cnt ne hw' hne hA' j t tot hj htr as ⟨r, a1, cnt1, tot1, hr1⟩
      cases r with
      | Ok u =>
        simp only
        have hao := hr1 rfl
        step with item_at fe hs t (by scalar_tac) as ⟨on, ho, hn, hbb⟩
        obtain ⟨o, n⟩ := on
        simp only at ho hn hbb ⊢
        step with add_base_ancestors_spec base hb fe hs ni hni hrange a1 cnt1 ne hao.wf hne hao.refs j o n tot1 hj ho hn as ⟨y3, hr3⟩
        obtain ⟨r1, a3, cnt3, tot3⟩ := y3
        simp only at hr3 ⊢
        cases r1 with
        | Ok u1 =>
          try simp only
          step as ⟨t1, ht1⟩
          have hbao := hr3 rfl
          apply WP.spec_mono (close_one_loop_spec base hb fe hs ni hni hrange a3 cnt3 ne hne j tot3 pe
            res ok1 t1 (fun _ => hbao.wf) (fun _ => hbao.refs) hj hpe (by scalar_tac) hok)
          intro y hy hy0
          obtain ⟨h1, h2⟩ := hy hy0
          refine ⟨h1, fun _ => ?_⟩
          have hext := hao.ext
          refine ((hext.trans hbao).trans (h2 hok1)).congr (fun w => ?_)
          have hrk : refk base fe ni.val t.val = ib fe.buf fe.off t.val := by
            simp only [refk]; rw [ite_eq_left htni]
          rw [hbb] at *
          constructor
          · rintro ((h | h) | ⟨p, hp1, hp2, hp3⟩)
            · exact ⟨t.val, le_refl _, (by scalar_tac), Or.inl (by rw [h, hrk])⟩
            · exact ⟨t.val, le_refl _, (by scalar_tac), Or.inr h⟩
            · exact ⟨p, by scalar_tac, hp2, hp3⟩
          · rintro ⟨p, hp1, hp2, hp3⟩
            rcases Nat.eq_or_lt_of_le hp1 with e | e
            · subst e
              rcases hp3 with h | h
              · exact Or.inl (Or.inl (by rw [h, hrk]))
              · exact Or.inl (Or.inr h)
            · exact Or.inr ⟨p, by scalar_tac, hp2, hp3⟩
        | Err e1 =>
          try simp only
          step as ⟨t1, ht1⟩
          apply WP.spec_mono (close_one_loop_spec base hb fe hs ni hni hrange a3 cnt3 ne hne j tot3 pe
            _ false t1 (fun h => by cases h) (fun h => by cases h) hj hpe (by scalar_tac)
            (fun h => by cases h))
          intro y hy hy0
          obtain ⟨h1, -⟩ := hy hy0
          cases h1
      | Err e =>
        simp only
        step as ⟨t1, ht1⟩
        apply WP.spec_mono (close_one_loop_spec base hb fe hs ni hni hrange a1 cnt1 ne hne j tot1 pe
          _ false t1 (fun h => by cases h) (fun h => by cases h) hj hpe (by scalar_tac)
          (fun h => by cases h))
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
    exact ⟨h, fun hok1 => (ExtOK.refl (hw hok1) (hA hok1)).congr (fun w => by
      constructor
      · intro hf; exact absurd hf id
      · rintro ⟨p, h1, h2, -⟩; scalar_tac)⟩
termination_by pe.val - t.val
decreasing_by all_goals scalar_decr_tac

/-- The keys of the closed ancestors of added entity `j`, before rule 7: its direct parents and the
    base ancestors of the parents that are base entities. -/
def CloseKeys (base : index.SortedIndex) (fe : build_index.KEntities) (j : Nat) (w : List UInt8) :
    Prop :=
  ∃ p, gv fe.pst j ≤ p ∧ p < gv fe.pst (j + 1) ∧ ParentKeys base fe p w

theorem close_one_spec (base : index.SortedIndex) (hb : IxOK base) (fe : build_index.KEntities)
    (hs : FeShape fe) (ni : Std.Usize) (hni : ni.val = fe.off.length - 1)
    (hrange : ni.val + N base < 2^32) (a cnt : alloc.vec.Vec Std.U32) (ne : Nat)
    (hw : WfA a cnt ne) (hne : ne ≤ 16) (hA : ARefs base ni.val a cnt ne) (hne' : ne ≤ fe.attrs.length)
    (j tot : Std.Usize) (hj : j.val < ne) :
    overlay.close_one base fe ni a cnt j tot ⦃ y =>
      y.1 = core.result.Result.Ok () →
        ExtOK base fe ni.val a cnt y.2.1 y.2.2.1 ne j.val (CloseKeys base fe j.val) ⦄ := by
  unfold overlay.close_one
  have hs' := hs
  obtain ⟨-, hbig, -, -, -, hane, hpl, hmono, -, hlast⟩ := hs'
  have hjat : j.val < fe.attrs.length := by omega
  have hpe : gv fe.pst (j.val + 1) ≤ ni.val := by
    have := pst_le_ni hs (fe.attrs.length - (j.val + 1)) (j.val + 1) (by omega)
    omega
  have hj1 : j.val + 1 < 2^32 := by omega
  have hplv : fe.pst.val.length = fe.attrs.length + 1 := hpl
  have hpl1 : j.val < fe.pst.val.length := by omega
  have hpl2 : j.val + 1 < fe.pst.val.length := by omega
  step as ⟨i, hi⟩
  step as ⟨ps, hps⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨pe, hpe'⟩
  have eps : ps.val = gv fe.pst j.val := by
    have h1 : ps.val = i.val := by rw [hps]; scalar_tac
    rw [h1, hi]; rfl
  have epe : pe.val = gv fe.pst (j.val + 1) := by
    have h1 : pe.val = i2.val := by rw [hpe']; scalar_tac
    have e1 : i1.val = j.val + 1 := by scalar_tac
    rw [h1, hi2, e1]; rfl
  have hmj := hmono j.val hjat
  apply WP.spec_mono (close_one_loop_spec base hb fe hs ni hni hrange a cnt ne hne j tot pe
    (core.result.Result.Ok ()) true ps (fun _ => hw) (fun _ => hA) hj (by omega) (by omega) (fun _ => rfl))
  intro y hy hy0
  obtain ⟨-, h2⟩ := hy hy0
  refine (h2 rfl).congr (fun w => ?_)
  simp only [CloseKeys, eps, epe]

theorem Akeys_frame {base fe ni} {a cnt a' cnt' : alloc.vec.Vec Std.U32} {j : Nat}
    (hc : gv cnt' j = gv cnt j) (hs : ∀ s < 64, gv a' (j * 64 + s) = gv a (j * 64 + s))
    (hle : gv cnt j ≤ 64) : Akeys base fe ni a' cnt' j = Akeys base fe ni a cnt j := by
  simp only [Akeys, hc]
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  rw [hs t (by omega)]

/-- The lists of the entities below `x` are closed, those from `x` are empty. -/
structure ClosedUpTo (base : index.SortedIndex) (fe : build_index.KEntities) (ni : Nat)
    (a cnt : alloc.vec.Vec Std.U32) (ne x : Nat) : Prop where
  wf : WfA a cnt ne
  refs : ARefs base ni a cnt ne
  done : ∀ j < x, (Akeys base fe ni a cnt j).Nodup ∧
    ∀ w, w ∈ Akeys base fe ni a cnt j ↔ CloseKeys base fe j w
  todo : ∀ j, x ≤ j → j < ne → gv cnt j = 0

theorem close_direct_loop_spec (base : index.SortedIndex) (hb : IxOK base)
    (fe : build_index.KEntities) (hs : FeShape fe) (ni : Std.Usize)
    (hni : ni.val = fe.off.length - 1) (hrange : ni.val + N base < 2^32) (ne : Std.Usize)
    (hne : ne.val ≤ 16) (hne' : ne.val ≤ fe.attrs.length) (a cnt : alloc.vec.Vec Std.U32)
    (tot : Std.Usize) (res : core.result.Result Unit overlay.OverlayError) (ok1 : Bool)
    (j : Std.Usize) (hj : j.val ≤ ne.val)
    (hinv : ok1 = true → ClosedUpTo base fe ni.val a cnt ne.val j.val)
    (hok : ok1 = true → res = core.result.Result.Ok ()) :
    overlay.close_direct_loop base fe ni ne a cnt tot res ok1 j ⦃ y =>
      y.1 = core.result.Result.Ok () → res = core.result.Result.Ok () ∧
        (ok1 = true → ClosedUpTo base fe ni.val y.2.1 y.2.2.1 ne.val ne.val) ⦄ := by
  rw [overlay.close_direct_loop.eq_1]
  by_cases hlt : j < ne
  · rw [ite_eq_left hlt]
    by_cases hok1 : ok1 = true
    · rw [ite_eq_left hok1]
      have hI := hinv hok1
      step with close_one_spec base hb fe hs ni hni hrange a cnt ne.val hI.wf hne hI.refs hne' j tot
        (by scalar_tac) as ⟨r, a1, cnt1, tot1, hy1⟩
      cases r with
      | Ok u =>
        simp only
        step as ⟨j1, hj1⟩
        have he := hy1 rfl
        have hI1 : ClosedUpTo base fe ni.val a1 cnt1 ne.val j1.val := by
          refine ⟨he.wf, he.refs, fun j' hj' => ?_, fun j' h1 h2 => ?_⟩
          · rcases Nat.lt_or_ge j' j.val with e | e
            · obtain ⟨hc, hsl⟩ := he.frame j' (by scalar_tac) (by omega)
              rw [Akeys_frame hc hsl (hI.wf.cle j' (by scalar_tac))]
              exact hI.done j' e
            · have e' : j' = j.val := by scalar_tac
              subst e'
              have h0 : Akeys base fe ni.val a cnt j.val = [] := by
                simp [Akeys, hI.todo j.val (le_refl _) (by scalar_tac)]
              refine ⟨he.nodup (by rw [h0]; exact List.nodup_nil), fun w => ?_⟩
              rw [he.mem, h0]
              simp
          · obtain ⟨hc, -⟩ := he.frame j' h2 (by scalar_tac)
            rw [hc]; exact hI.todo j' (by scalar_tac) h2
        apply WP.spec_mono (close_direct_loop_spec base hb fe hs ni hni hrange ne hne hne' a1 cnt1 tot1
          res ok1 j1 (by scalar_tac) (fun _ => hI1) hok)
        intro y hy hy0
        exact hy hy0
      | Err e =>
        simp only
        step as ⟨j1, hj1⟩
        apply WP.spec_mono (close_direct_loop_spec base hb fe hs ni hni hrange ne hne hne' a1 cnt1 tot1
          _ false j1 (by scalar_tac) (fun h => by cases h) (fun h => by cases h))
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
    have hjv : j.val = ne.val := by scalar_tac
    have := hinv hok1; rw [hjv] at this; exact this
termination_by ne.val - j.val
decreasing_by all_goals scalar_decr_tac

end CedarxProofs.Overlay
