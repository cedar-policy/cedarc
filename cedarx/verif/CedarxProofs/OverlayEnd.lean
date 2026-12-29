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

import CedarxProofs.OverlaySpec
import CedarxProofs.CorrectOnBytes

/-!
# The entity overlay: end to end

* `transitive_left`, `canonical_split`, `overlay_transitive`: the combined map `es` (`Overlays`)
  against the base `es_b` and the added `es_a`.
* `reqR_extend`: the packed request stays what it was when the added records are appended to it.
* `overlaid_storeR`: `Overlaid` over a store of `es_b` with the overlay of `es_a` is a store of `es`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Thm
open Cedar.Data

namespace CedarxProofs.Overlay

open CedarxProofs CedarxProofs.Index CedarxProofs.IndexBuild

/-! ### The combined map -/

theorem find_comb {es_b es_a es : Entities} (hcomb : Overlays es_b es_a es) (u : EntityUID) :
    es.find? u = (match es_a.find? u with | some d => some d | none => es_b.find? u) :=
  hcomb.2.2.2.1 u

theorem find_added {es_b es_a es : Entities} (hcomb : Overlays es_b es_a es) {u : EntityUID}
    {d : EntityData} (h : es_a.find? u = some d) : es.find? u = some d := by
  rw [find_comb hcomb, h]

theorem find_base {es_b es_a es : Entities} (hcomb : Overlays es_b es_a es) {u : EntityUID}
    (h : es_a.find? u = none) : es.find? u = es_b.find? u := by
  rw [find_comb hcomb, h]

theorem find_base' {es_b es_a es : Entities} (hcomb : Overlays es_b es_a es)
    (hdisj : Disjoint es_b es_a) {u : EntityUID} {d : EntityData} (h : es_b.find? u = some d) :
    es.find? u = some d := by
  cases ha : es_a.find? u with
  | none => rw [find_base hcomb ha, h]
  | some d' => rw [hdisj u d' ha] at h; cases h

theorem transitive_left {es_b es_a es : Entities} (hcomb : Overlays es_b es_a es)
    (hdisj : Disjoint es_b es_a) (htr : es.Transitive) : es_b.Transitive := by
  intro u1 d1 u2 d2 h1 h2 hm
  exact htr u1 d1 u2 d2 (find_base' hcomb hdisj h1) (find_base' hcomb hdisj h2) hm

theorem canonical_split {req : Request} {es_b es_a es : Entities} (hcomb : Overlays es_b es_a es)
    (hdisj : Disjoint es_b es_a) (hin : Cedarc.Compiler.InputsCanonical req es) :
    Cedarc.Compiler.InputsCanonical req es_b ∧ Cedarc.Compiler.EsCanonical es_a := by
  obtain ⟨hctx, hes, -⟩ := hin
  exact ⟨⟨hctx, fun u d h => hes u d (find_base' hcomb hdisj h), hcomb.1⟩,
    fun u d h => hes u d (find_added hcomb h)⟩

/-- The combined map is transitively closed when the base is, the ancestors of the added entities
    are their closure (`hclos`), rule 6 holds (`NamedNoParents`) and rule 9 holds
    (`NoAddedParents`). -/
theorem overlay_transitive {es_b es_a es : Entities} {us : List EntityUID} {ds : List EntityData}
    {ps : List (List EntityUID)} (hb : es_b.Transitive) (hlen : ds.length = us.length)
    (hclos : ∀ j (hj : j < us.length) w,
      w ∈ (ds[j]'(by omega)).ancestors ↔ OvAnc es_b us ps j w)
    (hfind : ∀ j (hj : j < us.length), es_a.find? us[j] = some (ds[j]'(by omega)))
    (hall : ∀ u d, es_a.find? u = some d → u ∈ us)
    (hcomb : Overlays es_b es_a es) (hdisj : Disjoint es_b es_a)
    (hnamed : NamedNoParents es_b us ps) (hnoadd : NoAddedParents us ps) : es.Transitive := by
  -- the data of an added UID, and its ancestors
  have hadded : ∀ u d, es_a.find? u = some d → ∃ j, ∃ hj : j < us.length, us[j] = u ∧
      d = ds[j]'(by omega) := by
    intro u d h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hall u d h)
    refine ⟨j, hj, rfl, ?_⟩
    rw [hfind j hj] at h; exact (Option.some_inj.mp h).symm
  -- an added UID named by a base entity has no ancestors
  have hempty : ∀ j (hj : j < us.length), (∃ b d', es_b.find? b = some d' ∧ us[j] ∈ d'.ancestors) →
      ∀ x, x ∉ (ds[j]'(by omega)).ancestors := by
    intro j hj hn x hx
    have h0 := hnamed j hj hn
    obtain ⟨-, hx'⟩ := (hclos j hj x).mp hx
    rw [h0] at hx'
    rcases hx' with h | ⟨p, hp, -⟩ <;> simp at *
  intro u1 d1 u2 d2 h1 h2 hm
  rw [Cedar.Data.Set.subset_def]
  intro x hx
  rw [find_comb hcomb] at h1 h2
  cases ha1 : es_a.find? u1 with
  | some d =>
    rw [ha1] at h1
    obtain rfl := Option.some_inj.mp h1
    obtain ⟨j, hj, rfl, rfl⟩ := hadded u1 d ha1
    obtain ⟨-, hm'⟩ := (hclos j hj u2).mp hm
    refine (hclos j hj x).mpr ⟨hj, Or.inr ?_⟩
    cases ha2 : es_a.find? u2 with
    | some d' =>
      rw [ha2] at h2
      obtain rfl := Option.some_inj.mp h2
      obtain ⟨m, hm2, rfl, rfl⟩ := hadded u2 d' ha2
      rcases hm' with hp | ⟨p, hp, dp, hfp, hmp⟩
      · exact absurd (List.getElem_mem hm2) (hnoadd j hj _ hp)
      · exact absurd hx (hempty m hm2 ⟨p, dp, hfp, hmp⟩ x)
    | none =>
      rw [ha2] at h2
      rcases hm' with hp | ⟨p, hp, dp, hfp, hmp⟩
      · exact ⟨u2, hp, d2, h2, hx⟩
      · exact ⟨p, hp, dp, hfp, (Cedar.Data.Set.subset_def.mp (hb p dp u2 d2 hfp h2 hmp)) x hx⟩
  | none =>
    rw [ha1] at h1
    cases ha2 : es_a.find? u2 with
    | some d' =>
      rw [ha2] at h2
      obtain rfl := Option.some_inj.mp h2
      obtain ⟨m, hm2, rfl, rfl⟩ := hadded u2 d' ha2
      exact absurd hx (hempty m hm2 ⟨u1, d1, h1, hm⟩ x)
    | none =>
      rw [ha2] at h2
      exact (Cedar.Data.Set.subset_def.mp (hb u1 d1 u2 d2 h1 h2 hm)) x hx

/-! ### The request with the added records -/

theorem MExt.ofVecs_rq {st rq0 rq li wk : alloc.vec.Vec Std.U8} (h : BExt (toBytes rq0) (toBytes rq)) :
    MExt (Mem.ofVecs st rq0 li wk) (Mem.ofVecs st rq li wk) := by
  intro a
  simp only [Mem.seg, Mem.ofVecs]
  split_ifs
  all_goals (first | exact List.prefix_refl _ | exact h)

theorem reqR_extend {rq0 rq : alloc.vec.Vec Std.U8} {req : Request} {vars : exec.Vars}
    (h : Pack.ReqR rq0 req vars) (he : BExt (toBytes rq0) (toBytes rq)) : Pack.ReqR rq req vars :=
  ⟨fun st li wk => (h.principal st li wk).extend (MExt.ofVecs_rq he),
   fun st li wk => (h.action st li wk).extend (MExt.ofVecs_rq he),
   fun st li wk => (h.resource st li wk).extend (MExt.ofVecs_rq he),
   fun st li wk => (h.context st li wk).extend (MExt.ofVecs_rq he),
   h.ctxCanon⟩

/-! ### The store with the overlay -/

/-- The `Entities` instance of `Overlaid` over `EI` (`impl Entities for Overlaid<'a, E>`). -/
abbrev OvI {E : Type} (EI : exec.Entities E) : exec.Entities (overlay.Overlaid E) :=
  overlay.Overlaid.Insts.Cedarx_kernelExecEntities EI

section OvLookups
variable {E : Type} (EI : exec.Entities E) (ents : E) (ov : overlay.Overlay)

theorem ov_attrs_base (id : Std.U32) (h : id < ov.nbase) :
    (OvI EI).attrs ⟨ents, ov⟩ id = EI.attrs ents id := by
  show overlay.Overlaid.Insts.Cedarx_kernelExecEntities.attrs EI ⟨ents, ov⟩ id = _
  unfold overlay.Overlaid.Insts.Cedarx_kernelExecEntities.attrs
  simp only [h, ↓reduceIte]

theorem ov_tags_base (id : Std.U32) (h : id < ov.nbase) :
    (OvI EI).tags ⟨ents, ov⟩ id = EI.tags ents id := by
  show overlay.Overlaid.Insts.Cedarx_kernelExecEntities.tags EI ⟨ents, ov⟩ id = _
  unfold overlay.Overlaid.Insts.Cedarx_kernelExecEntities.tags
  simp only [h, ↓reduceIte]

theorem ov_anc_base (id : Std.U32) (h : id < ov.nbase) (s : alloc.vec.Vec Std.U8) (o n : Std.Usize) :
    (OvI EI).is_ancestor ⟨ents, ov⟩ id s o n = EI.is_ancestor ents id s o n := by
  show overlay.Overlaid.Insts.Cedarx_kernelExecEntities.is_ancestor EI ⟨ents, ov⟩ id s o n = _
  unfold overlay.Overlaid.Insts.Cedarx_kernelExecEntities.is_ancestor
  simp only [h, ↓reduceIte]

theorem ov_attrs_added (id : Std.U32) (j : Nat) (hid : id.val = ov.nbase.val + j) :
    (OvI EI).attrs ⟨ents, ov⟩ id ⦃ r => r = ov.ix.attrs.val.getD j 0#u32 ⦄ := by
  show overlay.Overlaid.Insts.Cedarx_kernelExecEntities.attrs EI ⟨ents, ov⟩ id ⦃ _ ⦄
  unfold overlay.Overlaid.Insts.Cedarx_kernelExecEntities.attrs
  rw [ite_eq_right (by scalar_tac)]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨r, hr⟩
  rw [hr]; congr 1; scalar_tac

theorem ov_tags_added (id : Std.U32) (j : Nat) (hid : id.val = ov.nbase.val + j) :
    (OvI EI).tags ⟨ents, ov⟩ id ⦃ r => r = ov.ix.tags.val.getD j 0#u32 ⦄ := by
  show overlay.Overlaid.Insts.Cedarx_kernelExecEntities.tags EI ⟨ents, ov⟩ id ⦃ _ ⦄
  unfold overlay.Overlaid.Insts.Cedarx_kernelExecEntities.tags
  rw [ite_eq_right (by scalar_tac)]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨r, hr⟩
  rw [hr]; congr 1; scalar_tac

theorem ov_anc_added {es_a : Entities} {ds : List EntityData} {addrs : List (Std.U32 × Std.U32)}
    {us : List EntityUID} (hov : OvSem ov es_a ds addrs us) (id : Std.U32) (j : Nat)
    (hj : j < us.length) (hid : id.val = ov.nbase.val + j)
    (s : alloc.vec.Vec Std.U8) (o n : Std.Usize) (hq : o.val + n.val ≤ s.length) (hq8 : 8 ≤ n.val) :
    (OvI EI).is_ancestor ⟨ents, ov⟩ id s o n ⦃ b =>
      b = true ↔ ∃ t, ast ov.ix j ≤ t ∧ t < ast ov.ix (j + 1) ∧ kb ov.ix (anc ov.ix t) = qb s o n ⦄ := by
  show overlay.Overlaid.Insts.Cedarx_kernelExecEntities.is_ancestor EI ⟨ents, ov⟩ id s o n ⦃ _ ⦄
  unfold overlay.Overlaid.Insts.Cedarx_kernelExecEntities.is_ancestor
  rw [ite_eq_right (by scalar_tac)]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have e : i1.val = j := by scalar_tac
  have := ov_is_ancestor_spec hov i1 (by omega) s o n hq hq8
  rw [e] at this
  exact this

end OvLookups

/-- `Overlaid` over a store of `es_b`, with an overlay that holds `es_a`, is a store of the
    combined `es`. -/
theorem overlaid_storeR {E : Type} (EI : exec.Entities E) (ents : E)
    {bf rq : alloc.vec.Vec Std.U8} {es_b es_a es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID} {ov : overlay.Overlay}
    (hb : ∀ li wk, StoreR (Mem.ofVecs bf rq li wk) EI ents es_b)
    (hbid : ∀ a u s o n id, KeyAt s o n u → EI.entity ents a s o n = Result.ok (some id) →
              id.val < ov.nbase.val)
    (hov : OvSem ov es_a ds addrs us)
    (hrecs : List.Forall₂ (Pack.EntAt 1 (toBytes rq)) addrs ds)
    (hcan : ∀ d ∈ ds, Canonical (Cedarx.InstrSem.erase (.record d.attrs)) ∧
      Canonical (Cedarx.InstrSem.erase (.record d.tags)))
    (hdisj : Disjoint es_b es_a) (hcomb : Overlays es_b es_a es) :
    ∀ li wk, StoreR (Mem.ofVecs bf rq li wk) (OvI EI) ⟨ents, ov⟩ es := by
  intro li wk a u s o n hm hk
  obtain ⟨hq, hq8⟩ := keyAt_bounds hk
  have hqb : qb s o n = ukb u := hk.2
  obtain ⟨r1, hf1, hp1⟩ := of_spec (ov_find_spec hov s o n hq hq8)
  have hsmall := hov.small
  have hlens := hov.lens
  show ∃ r, overlay.Overlaid.Insts.Cedarx_kernelExecEntities.entity EI ⟨ents, ov⟩ a s o n = Result.ok r ∧ _
  unfold overlay.Overlaid.Insts.Cedarx_kernelExecEntities.entity
  simp only
  rw [hf1]
  simp only [bind_ok]
  cases r1 with
  | none =>
    -- not an added UID: the base answers
    have hna : es_a.find? u = none := by
      cases h : es_a.find? u with
      | none => rfl
      | some d =>
        obtain ⟨j, hj, he⟩ := List.getElem_of_mem (hov.all u d h)
        exact absurd (by rw [he, hqb]) (hp1 j hj)
    obtain ⟨r, hr, hent⟩ := hb li wk a u s o n hm hk
    refine ⟨r, hr, ?_⟩
    cases r with
    | none => simp only [EntOpt] at hent ⊢; rw [find_base hcomb hna]; exact hent
    | some id =>
      obtain ⟨d, hf, he⟩ := hent
      have hid : id < ov.nbase := by have := hbid a u s o n id hk hr; scalar_tac
      refine ⟨d, by rw [find_base hcomb hna]; exact hf, ?_, ?_, ?_⟩
      · obtain ⟨x, h1, h2, h3⟩ := he.attrs
        exact ⟨x, by rw [ov_attrs_base EI ents ov id hid]; exact h1, h2, h3⟩
      · obtain ⟨x, h1, h2, h3⟩ := he.tags
        exact ⟨x, by rw [ov_tags_base EI ents ov id hid]; exact h1, h2, h3⟩
      · intro u' s' o' n' hk'
        obtain ⟨b, h1, h2⟩ := he.ancestor u' s' o' n' hk'
        exact ⟨b, by rw [ov_anc_base EI ents ov id hid]; exact h1, h2⟩
  | some j =>
    obtain ⟨hj, hjk⟩ := hp1
    have huj : us[j.val] = u := by
      have hl : (ukb u).length < 2^32 := by
        rw [← hqb, ← hjk, ← hov.key j.val hj]; exact kb_length_lt _ _
      exact ukb_inj hl (hjk.trans hqb)
    simp only [lift, bind_ok]
    refine ⟨_, rfl, ?_⟩
    have hid : (core.num.U32.wrapping_add ov.nbase j).val = ov.nbase.val + j.val := by
      have hsz : UScalar.size .U32 = 2^32 := by simp [U32.size, U32.numBits]
      rw [core.num.U32.wrapping_add_val_eq, Nat.mod_eq_of_lt (by rw [hsz]; omega)]
    have hjd : j.val < ds.length := by omega
    have hja : j.val < addrs.length := by omega
    refine ⟨ds[j.val], ?_, ?_, ?_, ?_⟩
    · rw [← huj]; exact find_added hcomb (hov.find j.val hj)
    · obtain ⟨x, hx, px⟩ := of_spec (ov_attrs_added EI ents ov _ j.val hid)
      refine ⟨x, hx, (hcan _ (List.getElem_mem hjd)).1, ?_⟩
      rw [px, hov.attrs j.val hj]
      exact (Forall₂.getElem' hrecs j.val hja hjd).1 _ (Pack.segIs_rq bf rq li wk)
    · obtain ⟨x, hx, px⟩ := of_spec (ov_tags_added EI ents ov _ j.val hid)
      refine ⟨x, hx, (hcan _ (List.getElem_mem hjd)).2, ?_⟩
      rw [px, hov.tags j.val hj]
      exact (Forall₂.getElem' hrecs j.val hja hjd).2 _ (Pack.segIs_rq bf rq li wk)
    · intro u' s' o' n' hk'
      obtain ⟨hq', hq8'⟩ := keyAt_bounds hk'
      obtain ⟨b, hb', pb⟩ := of_spec (ov_anc_added EI ents ov hov _ j.val hj hid s' o' n' hq' hq8')
      refine ⟨b, hb', ?_⟩
      rw [pb, hov.anc j.val hj u']
      have : qb s' o' n' = ukb u' := hk'.2
      rw [this]

end CedarxProofs.Overlay
