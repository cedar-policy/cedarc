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

import KernelProofs.SchemaComplete
import KernelProofs.SchemaDecode
import KernelProofs.Overlay
import KernelProofs.EndToEnd

/-!
# The schema's actions as a fallback of a store

`WithActions` (`kernel/src/actions.rs`) answers a lookup that misses its inner store from the
action table of the compiled schema. `withActions_storeR`: over a store of the Cedar entities
`es`, it is a store of `Cedarc.Schema.insertActions cs es`, the entities with the actions of the
schema they lack. Hits on the table come from `find_action_sorted_ok`, misses from
`find_action_sorted_true`; both need the order `cedarc` writes (`OrderR`), which
`decode_schema_full` proves of a decoded artifact.

`MainCrateEmpty` is the record with no fields packed after the store, the attribute and tag
record of every action answered from the table; the kernel's `actions::add_parent_actions`, which
`Store::check` calls, packs it first. `storeR_of_build_ext` is the store relation on the buffer
that holds it.

`end_to_end_on`, `end_to_end_decision_on`, `end_to_end_t_on` and `end_to_end_decision_t_on` are
`EndToEnd.end_to_end` and its variants for any `Entities` instance that is a store of `es`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Thm
open Cedar.Data
open Cedarc.Schema

namespace KernelProofs.WithActions

open KernelProofs KernelProofs.Index KernelProofs.SchemaCheck KernelProofs.SchemaComplete
open KernelProofs.Artifact (effNat)

/-- The `Entities` instance of `WithActions` over `EI` (`impl Entities for WithActions<'a, E>`). -/
abbrev WAI {E : Type} (EI : exec.Entities E) : exec.Entities (actions.WithActions E) :=
  actions.WithActions.Insts.Cedarx_kernelExecEntities EI

/-! ### Keys -/

/-- Two UIDs with the same key bytes are equal when the type and the id of one of them have
    fewer than `2^32` bytes. -/
theorem ukb_inj_short {u v : EntityUID} (hvt : (utf8 (encName v.ty)).length < 2^32)
    (hve : (utf8 v.eid).length < 2^32) (h : ukb u = ukb v) : u = v := by
  have hl := congrArg List.length h
  simp only [ukb, uidKeyBytes, List.length_append, le32_length] at hl
  have h4 := congrArg (List.take 4) h
  simp only [ukb, uidKeyBytes, List.append_assoc] at h4
  rw [List.take_left' (le32_length _), List.take_left' (le32_length _)] at h4
  have e := congrArg UInt32.toNat (le32_inj h4)
  simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat'] at e
  have hut : (utf8 (encName u.ty)).length < 2^32 := by
    rw [Nat.mod_eq_of_lt hvt] at e
    omega
  exact uid_of_key hut hvt h

/-- `key_in` over the spans of a list of UIDs decides whether `u` is one of them. -/
theorem key_in_uids {bf : alloc.vec.Vec Std.U8} {spans : alloc.vec.Vec schema.Span}
    {ancs : List EntityUID}
    (hA : List.Forall₂ (fun k u => SpR bf k (ukb u) ∧ (utf8 (encName u.ty)).length < 2^32)
      spans.val ancs)
    (hE : ∀ w ∈ ancs, (utf8 w.eid).length < 2^32)
    {s : alloc.vec.Vec Std.U8} {o n : Std.Usize} {u : EntityUID} (hk : KeyAt s o n u) :
    schema.key_in s o n bf spans ⦃ b => (b = true ↔ u ∈ ancs) ⦄ := by
  obtain ⟨b, hb, -⟩ := of_spec (key_in_loop_total (s := s) (ko := o) (kl := n) (bf := bf)
    (ks := spans) 0#usize)
  unfold schema.key_in
  rw [hb, WP.spec_ok]
  have hl := hA.length_eq
  constructor
  · intro hbt
    subst hbt
    obtain ⟨j, -, hj, -, -, hv⟩ := key_in_loop_ok 0#usize hb
    have hjl : j < ancs.length := by scalar_tac
    have hR := (List.forall₂_iff_get.mp hA).2 j (by scalar_tac) hjl
    simp only [List.get_eq_getElem] at hR
    have he : ukb u = ukb ancs[j] := (hk.2.symm.trans hv).trans hR.1.2
    rw [ukb_inj_short hR.2 (hE _ (List.getElem_mem hjl)) he]
    exact List.getElem_mem hjl
  · intro hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hjs : j < spans.length := by scalar_tac
    have hR := (List.forall₂_iff_get.mp hA).2 j (by scalar_tac) hj
    simp only [List.get_eq_getElem] at hR
    have hK : KeyIs s o n bf (spans.val[j]'(by scalar_tac)) := by
      refine ⟨?_, hk.1, hR.1.1, ?_⟩
      · rw [hR.1.len, ← vbytes_len hk.1, hk.2]
      · rw [hk.2, hR.1.2]
    have H := key_in_loop_true (s := s) (ko := o) (kl := n) (bf := bf) (ks := spans) 0#usize j
      (by simp) hjs hK
    rw [hb, WP.spec_ok] at H
    exact H

/-! ### The bisection always returns -/

theorem find_action_sorted_loop_total {acts : alloc.vec.Vec schema.SAction}
    {order : alloc.vec.Vec Std.U32} {sa bf : alloc.vec.Vec Std.U8} {ko kl : Std.Usize}
    (hin : ko.val + kl.val ≤ sa.length)
    (hK : ∀ (x : Nat) (hx : x < acts.length),
      (acts.val[x]'hx).key.o.val + (acts.val[x]'hx).key.n.val ≤ bf.length)
    (lo hi : Std.Usize) (hh : hi.val ≤ order.length) :
    schema.find_action_sorted_loop acts order sa ko kl bf lo hi ⦃ _ => True ⦄ := by
  have hofl := order.property
  have hafl := acts.property
  unfold schema.find_action_sorted_loop
  dsimp only
  split
  swap
  · simp
  rename_i hlh
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨mid, hmid⟩
  have hm1 : mid.val < hi.val := by scalar_tac
  have hmo : mid.val < order.length := by omega
  step as ⟨i5, hi5⟩
  step as ⟨x, hx⟩
  split
  · simp
  rename_i hxl
  have hxl' : x.val < acts.length := by scalar_tac
  step as ⟨act, hact⟩
  have hact' : acts.val[x.val]'(by scalar_tac) = act := by simp [hact]
  have hb2 : act.key.o.val + act.key.n.val ≤ bf.length := by rw [← hact']; exact hK x.val hxl'
  step with key_is_spec' as ⟨b, hb⟩
  split
  · simp
  · step with key_cmp_spec sa ko kl bf act.key hin hb2 as ⟨c, hc⟩
    split
    · exact find_action_sorted_loop_total hin hK lo mid (by omega)
    · split
      · step as ⟨lo1, hlo1⟩
        exact find_action_sorted_loop_total hin hK lo1 hi hh
      · simp
termination_by hi.val - lo.val
decreasing_by all_goals scalar_tac

theorem find_action_sorted_total {cs : CompiledSchema} {ks : schema.KSchema} (hK : KSR ks cs)
    {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize} (hin : ko.val + kl.val ≤ s.length) :
    schema.find_action_sorted ks s ko kl ⦃ _ => True ⦄ := by
  have hlK := hK.2.2.length_eq
  unfold schema.find_action_sorted
  refine find_action_sorted_loop_total hin (fun x hx => ?_) _ _ (by simp [alloc.vec.Vec.len])
  have hr := (List.forall₂_iff_get.mp hK.2.2).2 x hx (by scalar_tac)
  simp only [List.get_eq_getElem] at hr
  exact hr.2.1.1

/-! ### Lookups of `WithActions` -/

theorem acts_find_at {cs : CompiledSchema} (hdist : ActsDistinct cs) {x : Nat}
    (hx : x < cs.acts.length) :
    cs.acts.find? (·.uid == (cs.acts[x]).uid) = some cs.acts[x] := by
  cases hf : cs.acts.find? (·.uid == (cs.acts[x]).uid) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf _ (List.getElem_mem hx))
  | some a =>
    have hp := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    simp only [beq_iff_eq] at hp
    have e := hdist j x hj hx hp
    subst e
    rfl

theorem acts_find_none {cs : CompiledSchema} {u : EntityUID}
    (h : ∀ (p : Nat) (hp : p < cs.acts.length), (cs.acts[p]).uid ≠ u) :
    cs.acts.find? (·.uid == u) = none := by
  rw [List.find?_eq_none]
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  simpa using h j hj

/-- The type of a UID held in memory has fewer than `2^32` bytes. -/
theorem uid_ty_lt {m : Mem} {u : EntityUID} {a : UInt32}
    (h : MCorr m (.prim (.entityUID u)) a) : (utf8 (encName u.ty)).length < 2^32 := by
  simp only [MCorr, MUidAt] at h
  rw [← h.2.2.1]
  exact UInt32.toNat_lt _

section Lookups
variable {E : Type} (EI : exec.Entities E) (w : actions.WithActions E)

theorem wa_attrs_inner (id : Std.U32) (h : id < w.nbase) : (WAI EI).attrs w id = EI.attrs w.inner id := by
  show actions.WithActions.Insts.Cedarx_kernelExecEntities.attrs EI w id = _
  unfold actions.WithActions.Insts.Cedarx_kernelExecEntities.attrs
  simp only [h, ↓reduceIte]

theorem wa_tags_inner (id : Std.U32) (h : id < w.nbase) : (WAI EI).tags w id = EI.tags w.inner id := by
  show actions.WithActions.Insts.Cedarx_kernelExecEntities.tags EI w id = _
  unfold actions.WithActions.Insts.Cedarx_kernelExecEntities.tags
  simp only [h, ↓reduceIte]

theorem wa_anc_inner (id : Std.U32) (h : id < w.nbase) (s : alloc.vec.Vec Std.U8) (o n : Std.Usize) :
    (WAI EI).is_ancestor w id s o n = EI.is_ancestor w.inner id s o n := by
  show actions.WithActions.Insts.Cedarx_kernelExecEntities.is_ancestor EI w id s o n = _
  unfold actions.WithActions.Insts.Cedarx_kernelExecEntities.is_ancestor
  simp only [h, ↓reduceIte]

theorem wa_attrs_table (id : Std.U32) (h : ¬ id < w.nbase) : (WAI EI).attrs w id = Result.ok w.empty := by
  show actions.WithActions.Insts.Cedarx_kernelExecEntities.attrs EI w id = _
  unfold actions.WithActions.Insts.Cedarx_kernelExecEntities.attrs
  simp only [h, ↓reduceIte]

theorem wa_tags_table (id : Std.U32) (h : ¬ id < w.nbase) : (WAI EI).tags w id = Result.ok w.empty := by
  show actions.WithActions.Insts.Cedarx_kernelExecEntities.tags EI w id = _
  unfold actions.WithActions.Insts.Cedarx_kernelExecEntities.tags
  simp only [h, ↓reduceIte]

theorem wa_large : (WAI EI).large w = EI.large w.inner := rfl

end Lookups

/-- **`WithActions` over a store of `es` is a store of `insertActions cs es`.** `inner` is a
    store of `es` whose ids are below `nbase` (`hbid`); the tables `ks` are those of `cs`, in the
    order `cedarc` writes (`OrderR`), with distinct action UIDs and ancestor ids of fewer than
    `2^32` bytes (`hE`); `nbase` leaves room for an id per action (`hlen`); and `empty` holds the
    record with no fields. -/
theorem withActions_storeR {E : Type} (EI : exec.Entities E) (inner : E) {m : Mem}
    {es : Entities} {cs : CompiledSchema} {ks : schema.KSchema}
    (hS : StoreR m EI inner es) (hK : KSR ks cs) (hO : OrderR ks cs) (hdist : ActsDistinct cs)
    (hE : ∀ a ∈ cs.acts, ∀ w ∈ a.ancestors, (utf8 w.eid).length < 2^32)
    {nbase empty : Std.U32}
    (hbid : ∀ a u s o n id, KeyAt s o n u → EI.entity inner a s o n = Result.ok (some id) →
      id.val < nbase.val)
    (hlen : nbase.val + cs.acts.length < 2^32)
    (hempty : OCorr m (.record Map.empty) (toU32 empty)) :
    StoreR m (WAI EI) ⟨inner, ks, nbase, empty⟩ (Cedarc.Schema.insertActions cs es) := by
  have hlK := hK.2.2.length_eq
  have hcanE := Cedarc.Schema.Thm.canonical_empty_record
  have herE : InstrSem.erase (.record (Map.empty : Map Attr Value)) = .record Map.empty :=
    erase_of_canonical _ hcanE
  intro a u s o n hm hk
  obtain ⟨hq, hq8⟩ := keyAt_bounds hk
  obtain ⟨r, hr, hent⟩ := hS a u s o n hm hk
  show ∃ r, actions.WithActions.Insts.Cedarx_kernelExecEntities.entity EI
    ⟨inner, ks, nbase, empty⟩ a s o n = Result.ok r ∧ _
  unfold actions.WithActions.Insts.Cedarx_kernelExecEntities.entity
  rw [hr]
  simp only [bind_ok]
  cases r with
  | some id =>
    obtain ⟨d, hf, he⟩ := hent
    have hid : id < nbase := by have := hbid a u s o n id hk hr; scalar_tac
    refine ⟨some id, rfl, d, by rw [Cedarc.Schema.Thm.insertActions_find?, hf]; rfl, ?_, ?_, ?_⟩
    · obtain ⟨x, h1, h2, h3⟩ := he.attrs
      exact ⟨x, by rw [wa_attrs_inner EI _ id hid]; exact h1, h2, h3⟩
    · obtain ⟨x, h1, h2, h3⟩ := he.tags
      exact ⟨x, by rw [wa_tags_inner EI _ id hid]; exact h1, h2, h3⟩
    · intro u' s' o' n' hk'
      obtain ⟨b, h1, h2⟩ := he.ancestor u' s' o' n' hk'
      exact ⟨b, by rw [wa_anc_inner EI _ id hid]; exact h1, h2⟩
  | none =>
    have hf : es.find? u = none := hent
    have hut := uid_ty_lt hm
    obtain ⟨r2, hr2, -⟩ := of_spec (find_action_sorted_total hK (s := s) (ko := o) (kl := n) hq)
    unfold actions.table_id
    rw [hr2]
    simp only [bind_ok]
    cases r2 with
    | none =>
      refine ⟨none, rfl, ?_⟩
      show (Cedarc.Schema.insertActions cs es).find? u = none
      rw [Cedarc.Schema.Thm.insertActions_find?, hf, acts_find_none]
      · rfl
      intro p hp hpu
      have H := find_action_sorted_true hK hO hdist hq hp (by rw [hpu]; exact hk.2.symm)
      rw [hr2, WP.spec_ok] at H
      obtain ⟨y, hy, -⟩ := H
      cases hy
    | some x =>
      obtain ⟨act, hact, hkey⟩ := find_action_sorted_ok hr2 x rfl
      have hxl : x.val < cs.acts.length := by
        have := (List.getElem?_eq_some_iff.mp hact).1; omega
      have hxa : ks.acts.val[x.val]'(by omega) = act := (List.getElem?_eq_some_iff.mp hact).2
      have hR := (List.forall₂_iff_get.mp hK.2.2).2 x.val (by omega) hxl
      simp only [List.get_eq_getElem] at hR
      rw [hxa] at hR
      obtain ⟨-, -, hkv⟩ := key_is_ok hkey
      have hu : u = (cs.acts[x.val]).uid := by
        apply uid_of_key hut hR.1
        exact hk.2.symm.trans (hkv.trans hR.2.1.2)
      have hfind : (Cedarc.Schema.insertActions cs es).find? u =
          some (Cedarc.Schema.actionData cs.acts[x.val]) := by
        rw [Cedarc.Schema.Thm.insertActions_find?, hf, hu, acts_find_at hdist hxl]; rfl
      have hU32 : (core.num.U32.MAX : Std.U32).val = 2^32 - 1 := by simp [core.num.U32.MAX]; rfl
      have hc1 : (UScalar.cast .Usize nbase : Std.Usize).val = nbase.val := by simp
      have hc2 : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32 - 1 := by
        rw [U32.cast_Usize_val_eq, hU32]
      apply of_spec
      simp only [lift, bind_ok]
      split
      swap
      · exfalso; rename_i hn; apply hn; scalar_tac
      step as ⟨i4, hi4⟩
      split
      swap
      · exfalso; rename_i hn; apply hn; scalar_tac
      step as ⟨i6, hi6⟩
      refine ⟨_, hfind, ?_, ?_, ?_⟩
      · have hid : ¬ i6 < nbase := by scalar_tac
        refine ⟨empty, by rw [wa_attrs_table EI _ i6 hid], ?_, ?_⟩
        · show Canonical (InstrSem.erase (.record Map.empty)); rw [herE]; exact hcanE
        · show OCorr m (InstrSem.erase (.record Map.empty)) (toU32 empty); rw [herE]; exact hempty
      · have hid : ¬ i6 < nbase := by scalar_tac
        refine ⟨empty, by rw [wa_tags_table EI _ i6 hid], ?_, ?_⟩
        · show Canonical (InstrSem.erase (.record Map.empty)); rw [herE]; exact hcanE
        · show OCorr m (InstrSem.erase (.record Map.empty)) (toU32 empty); rw [herE]; exact hempty
      · intro u' s' o' n' hk'
        show ∃ b, actions.WithActions.Insts.Cedarx_kernelExecEntities.is_ancestor EI
          ⟨inner, ks, nbase, empty⟩ i6 s' o' n' = Result.ok b ∧ _
        unfold actions.WithActions.Insts.Cedarx_kernelExecEntities.is_ancestor
        have hid : ¬ i6 < nbase := by scalar_tac
        simp only [hid, ↓reduceIte]
        apply of_spec
        step as ⟨i7, hi7⟩
        step as ⟨x', hx'⟩
        have hx7 : x' = x := by
          apply UScalar.eq_of_val_eq; scalar_tac
        subst hx7
        have hxs : x' < alloc.vec.Vec.len ks.acts := by
          have h1 : (alloc.vec.Vec.len ks.acts).val = ks.acts.val.length := alloc.vec.Vec.len_val ks.acts
          have h2 : x'.val < ks.acts.val.length := by omega
          rw [UScalar.lt_equiv, h1]; exact h2
        simp only [hxs, ↓reduceIte]
        step as ⟨act', hact'⟩
        have : act' = act := by rw [hact', ← hxa]
        subst this
        have hEx := hE _ (List.getElem_mem hxl)
        apply WP.spec_mono (key_in_uids hR.2.2.1 hEx hk')
        intro b pb
        rw [pb]
        show u' ∈ (cs.acts[x'.val]).ancestors ↔ u' ∈ Set.make (cs.acts[x'.val]).ancestors
        exact (Set.mem_make _ _).symm

/-! ### The empty record and the store buffer that holds it -/

/-- A record with no fields was packed at depth 0 into the store segment (segment 0) `bf`, at the
    address `empty`, and `bf'` is the final buffer: the first step of the kernel's
    `actions::add_parent_actions`, which `Store::check` (`src/authz.rs`) calls. The `_loaded`
    theorems take the call of `add_parent_actions` in place of this hypothesis. -/
def MainCrateEmpty (bf bf' : alloc.vec.Vec Std.U8) (empty : Std.U32) : Prop :=
  ∃ st st' : alloc.vec.Vec Std.U32,
    pack.pack_record_in bf 0#u32 (alloc.vec.Vec.new _) 0#u32 st = Result.ok (.Ok empty, bf', st')

theorem vr_empty_record : Pack.VR (.record Map.empty) (.Record (alloc.vec.Vec.new _)) :=
  Pack.VR.record [] (alloc.vec.Vec.new _) rfl (fun i h1 _ => by simp at h1)
    (fun i h1 _ => by simp at h1)

/-- The empty record extends the buffer, and holds the record with no fields. -/
theorem mainCrateEmpty_facts (hplat : System.Platform.numBits = 64)
    {bf bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (h : MainCrateEmpty bf bf' empty) :
    BExt (toBytes bf) (toBytes bf') ∧ Pack.Holds 0 (toBytes bf') (.record Map.empty) (toU32 empty) := by
  obtain ⟨st, st', hp⟩ := h
  have hs : (0#u32 : Std.U32).val < 4 := by decide
  obtain ⟨-, hP⟩ := Pack.pack_record_in_value hplat vr_empty_record
    Cedarc.Schema.Thm.canonical_empty_record hs hp
  exact ⟨hP.bext, hP.holds⟩

/-- `IndexBuild.storeR_of_build` on a buffer that extends the packed store. -/
theorem storeR_of_build_ext (hplat : System.Platform.numBits = 64)
    {fe : build_index.KEntities} {ix : index.SortedIndex} {es : Entities}
    {ds : List EntityData} {us : List EntityUID} {st : alloc.vec.Vec Std.U32} {items} {bf stf addrs}
    (hp : Pack.PackStore 0#u32 (alloc.vec.Vec.new Std.U8) st items bf stf addrs)
    (hargs : List.Forall₂ Pack.EntArgs items ds)
    (h : build_index.build_index fe = Result.ok (.Ok ix)) (hrel : IndexBuild.KRel fe es ds addrs us)
    (htr : es.Transitive) {bf' : alloc.vec.Vec Std.U8} (hext : BExt (toBytes bf) (toBytes bf'))
    (rq li wk : alloc.vec.Vec Std.U8) :
    StoreR (Mem.ofVecs bf' rq li wk) Index.EI ix es := by
  have hsem := IndexBuild.build_index_sem h hrel htr
  have hidx := indexR_of_sem hsem.1 hsem.2
  have hs : (0#u32 : Std.U32).val < 4 := by decide
  obtain ⟨-, -, hall⟩ := Pack.pack_store_spec hplat hs hp hargs
  have hs0 : (0#u32 : Std.U32).val = 0 := by decide
  rw [hs0] at hall
  intro a u s o n _ hk
  obtain ⟨r, hr, hm⟩ := hidx u s o n hk
  refine ⟨r, hr a, ?_⟩
  cases r with
  | none => exact hm
  | some id =>
    obtain ⟨k, hk1, hk2, hf, ha, ht, hanc⟩ := hm
    obtain ⟨h1, h2⟩ := (Forall₂.getElem' hall k hk2 hk1).extend (by decide) hext
    obtain ⟨-, hca, -, hct⟩ := Forall₂.getElem' hargs k (by rw [hargs.length_eq]; exact hk1) hk1
    exact ⟨ds[k], hf, ⟨⟨_, ha, hca, h1 _ (Pack.segIs_st bf' rq li wk)⟩,
      ⟨_, ht, hct, h2 _ (Pack.segIs_st bf' rq li wk)⟩, hanc⟩⟩

/-! ### The compiled schema -/

/-- **The decoder of the compiled schema, with the order and the ancestor ids.** As
    `CheckedEndToEnd.decode_schema_correct`, and the order of the decoded actions is the one
    `cedarc` writes (`OrderR`), and the ids of the ancestors of the actions have fewer than `2^32`
    bytes. -/
theorem decode_schema_full (hplat : System.Platform.numBits = 64) {sid : ByteArray}
    {sch : Schema} {bytes : ByteArray} (hc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {ks : schema.KSchema} (hdec : schema.decode_schema v = Result.ok (.Ok ks)) :
    ∃ cs, Cedarc.Schema.compileSchema sch = .ok cs ∧ KSR ks cs ∧ OrderR ks cs ∧
      ∀ a ∈ cs.acts, ∀ w ∈ a.ancestors, (utf8 w.eid).length < 2^32 := by
  unfold Cedarc.Schema.compileSchemaArtifact at hc
  obtain ⟨cs, hcs, henc⟩ := DecodeInstr.except_bind_ok hc
  have hP : DecodeInstr.Pre bytes v := by
    show bytes.data.toList <+: v.val.map toU8
    rw [hv]
  have H := SchemaDecode.decode_schema_enc_order hplat henc hP
  rw [hdec, WP.spec_ok] at H
  obtain ⟨hK, hO⟩ := H ks rfl
  exact ⟨cs, hcs, hK, hO, SchemaDecode.encodeSchema_anc_eid henc⟩

/-! ### The checked store -/

/-- **The checked store.** The store `Store::check` returns on the entities `es`: the packed
    and indexed store (`MainCrateStore`, `build_index`), the empty record packed after it
    (`MainCrateEmpty`), read through `WithActions` with the tables `ks` of `cs` and an `nbase` at
    least the number of index entries, is a store of `insertActions cs es`. -/
theorem checked_storeR (hplat : System.Platform.numBits = 64) {es : Entities}
    {bf bf' : alloc.vec.Vec Std.U8} {fe : build_index.KEntities} {ix : index.SortedIndex}
    (hstore : EndToEnd.MainCrateStore es bf fe) (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (htr : es.Transitive) {empty : Std.U32} (hemp : MainCrateEmpty bf bf' empty)
    {cs : CompiledSchema} {ks : schema.KSchema} (hK : KSR ks cs) (hO : OrderR ks cs)
    (hdist : ActsDistinct cs) (hE : ∀ a ∈ cs.acts, ∀ w ∈ a.ancestors, (utf8 w.eid).length < 2^32)
    {nbase : Std.U32} (hnb : N ix ≤ nbase.val) (hlen : nbase.val + cs.acts.length < 2^32)
    (rq li wk : alloc.vec.Vec Std.U8) :
    StoreR (Mem.ofVecs bf' rq li wk) (WAI Index.EI) ⟨ix, ks, nbase, empty⟩
      (Cedarc.Schema.insertActions cs es) := by
  obtain ⟨st, stf, items, addrs, ds, us, hpk, hargs, hrel⟩ := hstore.pack
  obtain ⟨hixok, -⟩ := IndexBuild.build_index_sem hix hrel htr
  obtain ⟨hext, hhold⟩ := mainCrateEmpty_facts hplat hemp
  refine withActions_storeR Index.EI ix
    (storeR_of_build_ext hplat hpk hargs hix hrel htr hext rq li wk) hK hO hdist hE ?_ hlen
    (hhold _ (Pack.segIs_st bf' rq li wk))
  intro a u s o n id hk he
  have := Overlay.indexEI_entity_lt hixok hk he
  omega

theorem waI_large {E : Type} (EI : exec.Entities E) (w : actions.WithActions E)
    (h : EI.large w.inner ⦃ _ => True ⦄) : (WAI EI).large w ⦃ _ => True ⦄ := by
  rw [wa_large]; exact h

theorem indexEI_large (ix : index.SortedIndex) : Index.EI.large ix ⦃ _ => True ⦄ := by
  simp [index.SortedIndex.Insts.Cedarx_kernelExecEntities.large]

/-! ### End to end on any store -/

/-- **End to end, full program, on any store.** `EndToEnd.end_to_end` for an `Entities` instance
    `EI` on `ents` that is a store of `es` (`hsto`), and the packed request `rq` (`Pack.ReqR`). -/
theorem end_to_end_on (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps schema .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hR : Pack.ReqR rq req vars)
    {bf : alloc.vec.Vec Std.U8} {E : Type} (EI : exec.Entities E) (ents : E)
    (hlarge : EI.large ents ⦃ _ => True ⦄)
    (hsto : ∀ li wk, StoreR (Mem.ofVecs bf rq li wk) EI ents es) :
    kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized EI fp kps.links lx kps.effects bf rq vars ents wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req es r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req es) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req es) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req es) ⦄) := by
  have H := Artifact.decode_policy_set_correct hplat hc v hv
  rw [hdec, WP.spec_ok] at H
  obtain ⟨-, -, -, -, -, -, heffs, hkind, ⟨cpF, hpath, hfull⟩, hlt, hll⟩ := H kps rfl
  obtain ⟨helen, heff0⟩ := EndToEnd.effects_of heffs
  have hpermit : authz.PERMIT = 0#u8 := by simp [authz.PERMIT]
  have heff : ∀ (k : Nat) (h : k < ps.length),
      (kps.effects.val[k]! = authz.PERMIT ↔ ps[k].effect = .permit) :=
    fun k h => by rw [hpermit]; exact heff0 k h
  have hmax : ps.length < 2^32 := (Artifact.compileArtifact_ok hc).choose_spec.choose_spec.2.1
  obtain ⟨hrunP, hn⟩ := LinksEnd.mainFull_prun hpath hmem hwf hin
  have hFull : Authz.FullProgOK EI fp bf rq vars ents (alloc.vec.Vec.len kps.effects)
      (ps.map fun q => IR.stat q.toExpr req es).toArray :=
    LinksEnd.progRunG hplat schema.ets hfull hload hR EI ents hlarge hsto
      hrunP _ (by rw [alloc.vec.Vec.len_val, hn]; exact helen)
  refine ⟨?_, fun lx wk stack refs fields res tres permits forbids erroring => ?_⟩
  · apply UScalar.eq_of_val_eq; rw [hkind]; unfold artifact.KIND_FULL; rfl
  have h1 := Authz.is_authorized_correct EI ps kps.links lx hlt hll kps.effects hFull helen
    hmax heff wk stack refs fields res tres permits forbids erroring
  have h2 := Authz.is_authorized_ordered EI ps kps.links lx hlt hll kps.effects hFull helen
    hmax heff wk stack refs fields res tres permits forbids erroring
  obtain ⟨x, hx, hx1⟩ := of_spec h1
  rw [hx, WP.spec_ok] at h2
  rw [hx, WP.spec_ok]
  exact ⟨hx1, h2⟩

/-- **End to end, decision program, on any store.** `EndToEnd.end_to_end_decision` for an
    `Entities` instance that is a store of `es`. -/
theorem end_to_end_decision_on (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps schema .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hR : Pack.ReqR rq req vars)
    {bf : alloc.vec.Vec Std.U8} {E : Type} (EI : exec.Entities E) (ents : E)
    (hlarge : EI.large ents ⦃ _ => True ⦄)
    (hsto : ∀ li wk, StoreR (Mem.ofVecs bf rq li wk) EI ents es) :
    kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide EI fp kps.links lx bf rq vars ents wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es ps).decision = .allow)) ⦄) := by
  have H := Artifact.decode_policy_set_correct hplat hc v hv
  rw [hdec, WP.spec_ok] at H
  obtain ⟨-, -, -, -, -, -, -, hkind, ⟨cpD, hpath, hdecp⟩, hlt, -⟩ := H kps rfl
  obtain ⟨hrunP, hn⟩ := LinksEnd.mainDecision_prun hpath hmem hwf hin
  have hDec : Authz.FullProgOK EI fp bf rq vars ents 1#usize
      #[if (isAuthorized req es ps).decision = .allow then 1 else 0] :=
    LinksEnd.progRunG hplat schema.ets hdecp hload hR EI ents hlarge hsto hrunP 1#usize
      (by rw [hn]; rfl)
  refine ⟨?_, fun lx wk stack refs fields res tres =>
    Authz.decide_correct EI ps kps.links lx hlt hDec wk stack refs fields res tres⟩
  apply UScalar.eq_of_val_eq; rw [hkind]; unfold artifact.KIND_DECISION; rfl

open KernelProofs.LinksEnd (LoadLinks LoadIndex) in
/-- **End to end, full program, with templates, on any store.** `EndToEnd.end_to_end_t` for an
    `Entities` instance that is a store of `es`. -/
theorem end_to_end_t_on (hplat : System.Platform.numBits = 64)
    {schema : Schema} {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp schema .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LoadIndex flk lx)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hR : Pack.ReqR rq req vars)
    {bf : alloc.vec.Vec Std.U8} {E : Type} (EI : exec.Entities E) (ix : E)
    (hlarge : EI.large ix ⦃ _ => True ⦄)
    (hsto : ∀ li wk, StoreR (Mem.ofVecs bf rq li wk) EI ix es) :
    kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized EI fp flk lx kps.effects bf rq vars ix wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req es r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req es) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req es) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req es) ⦄) := by
  -- the decoded artifact
  have H := LinksDecode.decode_policy_set_correct_t hplat hc v hv
  rw [hdec, WP.spec_ok] at H
  obtain ⟨cps, hcps, hpl, -, -, -, -, -, -, heffs, hkind, ⟨cp, hpath, hok⟩, hcase⟩ := H kps rfl
  obtain ⟨lps, hlps, hhdr⟩ := EndToEnd.header_t hcps
  have heffs' := EndToEnd.effects_t heffs hhdr
  obtain ⟨helen, heff0⟩ := EndToEnd.effects_of heffs'
  have hpermit : authz.PERMIT = 0#u8 := by simp [authz.PERMIT]
  have heff : ∀ (k : Nat) (h : k < (inp.statics ++ lps).length),
      (kps.effects.val[k]! = authz.PERMIT ↔ (inp.statics ++ lps)[k].effect = .permit) :=
    fun k h => by rw [hpermit]; exact heff0 k h
  have hmax : (inp.statics ++ lps).length < 2^32 := by
    rw [hhdr] at hpl; simpa using hpl
  refine ⟨?_, lps, hlps, fun wk stack refs fields res tres permits forbids erroring => ?_⟩
  · apply UScalar.eq_of_val_eq; rw [hkind]; unfold artifact.KIND_FULL; rfl
  -- the request and the store
  -- the main program
  obtain ⟨hrunS, hnS⟩ := LinksEnd.mainFull_prun hpath hmem hwf hin
  have hexec : ∀ n : Std.Usize, n.val = inp.statics.length →
      Authz.FullProgOK EI fp bf rq vars ix n
        (inp.statics.map fun q => IR.stat q.toExpr req es).toArray :=
    fun n hn => LinksEnd.progRunG hplat schema.ets hok hload hR EI ix hlarge hsto hrunS n (by rw [hn, hnS])
  have hrun : authz.is_authorized EI fp flk lx kps.effects bf rq vars ix wk stack refs fields
      res tres permits forbids erroring ⦃ Authz.RunPost (inp.statics ++ lps) req es ⦄ := by
    rcases hcase with ⟨hct, hkt, hkl⟩ | ⟨hne, hntl, hLOK⟩
    · -- no template
      have hl0 := EndToEnd.noTemplates_t hcps hct hlps
      subst hl0
      obtain ⟨hft, hfl⟩ := EndToEnd.loadLinks_nil hlinks hkt hkl
      rw [List.append_nil] at helen hmax heff ⊢
      have hlen : (alloc.vec.Vec.len kps.effects).val = inp.statics.length := by
        simp only [alloc.vec.Vec.len_val]; exact helen
      exact Authz.is_authorized_run EI inp.statics flk lx hft hfl kps.effects
        (hexec _ hlen) helen hmax heff wk stack refs fields res tres permits forbids erroring
    · -- with templates
      obtain ⟨-, hl2, hl3⟩ := LinksEnd.links_length hcps hne hLOK hlinks hlps
      have hlt : flk.templates.val ≠ [] := by
        intro h0
        have : cps.templates.length = 0 := by rw [← hl3, h0]; rfl
        exact hne (List.eq_nil_of_length_eq_zero this)
      have hlinksT : ∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
          (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
          (res tres : alloc.vec.Vec Std.U8), Authz.StatAt inp.statics req es res →
          links.link_statuses EI flk lx bf rq vars ix wk stack refs fields res tres ⦃ out =>
            (out.1 = .Ok () ∧ Authz.StatAt (inp.statics ++ lps) req es out.2.2.2.2.2.1) ∨
            out.1 = .Err .OutOfMemory ⦄ := by
        intro wk stack refs fields res tres hres
        have hrl : res.val.length = inp.statics.length := by
          have := congrArg List.length hres; simpa [Authz.StatAt] using this
        have hlm : lps.length < 2^32 := by simp only [List.length_append] at hmax; omega
        apply WP.spec_mono (LinksEnd.linkStatuses_on hplat hcps hne hntl hLOK hlinks hlx hlps hlm hmem
          hwf hR EI ix hlarge hsto (fun x => IR.stat (trueified x.1 x.2).toExpr req es)
          (fun x cp hbp hlive => LinksEnd.blockFull_prun hbp hlive hwf hin)
          (fun p => IR.stat p.toExpr req es) (fun x l p hlk => Proof.link_stat hlk x.1 req es)
          wk stack refs fields res tres (by simp only [List.length_append] at hmax; omega))
        intro out hout
        rcases hout with ⟨h1, h2⟩ | h
        · left
          refine ⟨h1, ?_⟩
          simp only [Authz.StatAt] at hres ⊢
          rw [h2, hres, List.map_append]
        · exact .inr h
      exact Links.is_authorized_run_t EI inp.statics lps flk lx hlt hl2 kps.effects hexec
        hlinksT helen hmax heff wk stack refs fields res tres permits forbids erroring
  exact WP.spec_mono hrun fun out h =>
    ⟨Authz.authzPost_of_run hmax out h, Authz.orderedPost_of_run hmax out h⟩

open KernelProofs.LinksEnd (LoadLinks LoadIndex) in
/-- **End to end, decision program, with templates, on any store.**
    `EndToEnd.end_to_end_decision_t` for an `Entities` instance that is a store of `es`. -/
theorem end_to_end_decision_t_on (hplat : System.Platform.numBits = 64)
    {schema : Schema} {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp schema .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hR : Pack.ReqR rq req vars)
    {bf : alloc.vec.Vec Std.U8} {E : Type} (EI : exec.Entities E) (ix : E)
    (hlarge : EI.large ix ⦃ _ => True ⦄)
    (hsto : ∀ li wk, StoreR (Mem.ofVecs bf rq li wk) EI ix es) :
    kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide EI fp flk lx bf rq vars ix wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es (inp.statics ++ lps)).decision = .allow)) ⦄) := by
  -- the decoded artifact
  have H := LinksDecode.decode_policy_set_correct_t hplat hc v hv
  rw [hdec, WP.spec_ok] at H
  obtain ⟨cps, hcps, hpl, -, -, -, -, -, -, -, hkind, ⟨cp, hpath, hok⟩, hcase⟩ := H kps rfl
  obtain ⟨lps, hlps, hhdr⟩ := EndToEnd.header_t hcps
  have hmax : (inp.statics ++ lps).length < 2^32 := by
    rw [hhdr] at hpl; simpa using hpl
  refine ⟨?_, lps, hlps, fun wk stack refs fields res tres => ?_⟩
  · apply UScalar.eq_of_val_eq; rw [hkind]; unfold artifact.KIND_DECISION; rfl
  -- the request and the store
  -- the main program
  obtain ⟨hrunS, hnS⟩ := LinksEnd.mainDecision_prun hpath hmem hwf hin
  have hexec := LinksEnd.progRunG hplat schema.ets hok hload hR EI ix hlarge hsto hrunS 1#usize
    (by rw [hnS]; rfl)
  rcases hcase with ⟨hct, hkt, hkl⟩ | ⟨hne, hntl, hLOK⟩
  · -- no template
    have hl0 := EndToEnd.noTemplates_t hcps hct hlps
    subst hl0
    obtain ⟨hft, -⟩ := EndToEnd.loadLinks_nil hlinks hkt hkl
    rw [List.append_nil]
    exact Authz.decide_correct EI inp.statics flk lx hft hexec wk stack refs fields res tres
  -- with templates
  obtain ⟨-, hl2, hl3⟩ := LinksEnd.links_length hcps hne hLOK hlinks hlps
  have hlt : flk.templates.val ≠ [] := by
    intro h0
    have : cps.templates.length = 0 := by rw [← hl3, h0]; rfl
    exact hne (List.eq_nil_of_length_eq_zero this)
  have hlm : lps.length < 2^32 := by simp only [List.length_append] at hmax; omega
  obtain ⟨LH, ltp, LB, -, htp, hH, hB, hWk⟩ := LinksEnd.linkFacts_on hplat hcps hne hntl hLOK
    hlinks hlps hlm hmem hwf hR EI ix hlarge hsto (fun x => if satisfied (trueified x.1 x.2) req es then 1 else 0)
    (fun x cp hbp hlive => LinksEnd.blockDecision_prun hbp hlive hwf hin)
    (fun p => if satisfied p req es then 1 else 0)
    (fun x l p hlk => by
      rw [Proof.satisfied_link hlk x.1 req es]
      cases linkTests x.2 l.slotEnv req es <;> simp)
  have hsat : ∀ k (hk : k < lps.length),
      satisfied lps[k] req es = true ↔ LH k = true ∧ LB (ltp k) = 1#u8 := by
    intro k hk
    have h := hWk k hk
    cases hs : satisfied lps[k] req es <;> cases hh : LH k <;>
      simp only [hs, hh, Bool.false_eq_true, ↓reduceIte, false_and, true_and, false_iff,
        true_iff] at h ⊢
    · intro hb; rw [hb] at h; exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact toU8_inj (h.symm.trans rfl)
  have hpe : ∀ k (hk : k < flk.links.val.length),
      ∃ ht : (flk.links.val[k]).tpl.val < flk.templates.val.length,
        ((flk.templates.val[(flk.links.val[k]).tpl.val]).effect = authz.PERMIT ↔
          (lps[k]'(hl2 ▸ hk)).effect = .permit) := by
    intro k hk
    obtain ⟨l, row, kl, lp, x, ct, -, hrow, hkl, hlp, hxi, hct, hcomp, -, hlk, htpl, -, -⟩ :=
      LinksEnd.link_at hcps hne hLOK hlinks hlps (k := k) (by omega)
    have hkl' : flk.links.val[k] = kl := (List.getElem?_eq_some_iff.1 hkl).2
    have hrt : row.tpl < cps.templates.length := (List.getElem?_eq_some_iff.1 hct).1
    obtain ⟨x', ct', kt, ft, cpT, -, hct', -, hft, -, -, -, -, hTR, hfe, -, -⟩ :=
      LinksEnd.tpl_at hcps hne hLOK hlinks hrt
    rw [hct] at hct'; cases hct'
    have hidx : (flk.links.val[k]).tpl.val = row.tpl := by rw [hkl', htpl]
    refine ⟨by rw [hidx, hl3]; exact hrt, ?_⟩
    have hft' : flk.templates.val[(flk.links.val[k]).tpl.val] = ft := by
      simp only [hidx]; exact (List.getElem?_eq_some_iff.1 hft).2
    have hlp' : lps[k] = lp := (List.getElem?_eq_some_iff.1 hlp).2
    rw [hft', hlp', hfe, Proof.link_effect hlk, ← (Proof.compileTemplate_inv hcomp).1]
    have hpermit : authz.PERMIT = 0#u8 := by simp [authz.PERMIT]
    rw [hpermit]
    constructor
    · intro h0
      have := hTR.1; rw [h0] at this
      cases he : ct.effect <;> simp_all [effNat]
    · intro hp
      apply UScalar.eq_of_val_eq
      rw [hTR.1, hp]; rfl
  have hforbids : ∃ f, flk.forbids = some f ∧ Authz.FullProgOK EI f bf rq vars ix 1#usize
      #[if Proof.hasSat .forbid inp.statics req es then 1 else 0] := by
    obtain ⟨c, tps, rows, fb, hc, -, -, -, hfb, hcpsEq⟩ := LinksEnd.cps_templates hcps hne
    obtain ⟨msF, f', htyF, hf', rfl⟩ := hfb
    have hLF := hLOK.2.2
    have hkk : cps.kind = .decision := by
      rw [hcpsEq]; exact (Proof.compilePolicySet_inv hc).1
    simp only [hkk] at hLF
    obtain ⟨f, kf, hf, hkf, hpf⟩ := hLF
    have hff : f = f' := by
      have : cps.forbids = some f' := by rw [hcpsEq]
      rw [hf] at this; exact Option.some.inj this
    subst hff
    obtain ⟨cpF, ms', hfeq, hcF, hasF⟩ := LinksDecode.forbidsProg_pathOK htyF hf'
    have hokF := hpf cpF (by rw [hfeq]; rfl)
      (Decode.resolveHints_litKind (Decode.assembleProg_litKind hasF))
    have hLL := hlinks.2.2.2
    rw [hkf] at hLL
    cases hflk : flk.forbids with
    | none => rw [hflk] at hLL; exact absurd hLL (by simp)
    | some ff =>
      rw [hflk] at hLL
      obtain ⟨hrunF, hnF⟩ := LinksEnd.forbids_prun hcF hasF hmem hwf hin
      exact ⟨ff, rfl, LinksEnd.progRunG hplat schema.ets hokF hLL hR EI ix hlarge hsto hrunF 1#usize
        (by rw [hnF]; rfl)⟩
  have hlxOK : LinksIndex.IndexOK flk lx :=
    ok_of_spec (LinksIndex.link_index_spec hplat flk fun k hk => (htp k hk).1 ▸ (htp k hk).2) hlx
  exact Links.decide_correct_t hplat EI inp.statics lps flk lx hlxOK hlt hl2 hexec LH ltp LB
    htp hH hB hsat hpe hforbids
    wk stack refs fields res tres

end KernelProofs.WithActions
