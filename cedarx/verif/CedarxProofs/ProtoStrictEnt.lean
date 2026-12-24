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

import CedarxProofs.ProtoStrictVal
import CedarxProofs.ProtoStrictUid
import CedarxProofs.ProtoStrictRec
import CedarxProofs.ProtoStrictValue
import CedarxProofs.ProtoEntity
import CedarxProofs.PackComplete
import CedarxProofs.ProtoPackSize

/-!
# Entities in the strict decoder

`entityS` and `entitiesS` describe the `Entity` and `Entities` messages that `entity` and
`entities` (`kernel/src/proto.rs`) accept: an entity has its UID once, attributes and tags whose
map entries are accepted by `mapEntry` with keys that are all different, parents accepted by
`uidKey`, and other fields skipped.

`load_entities_complete` has one size hypothesis: `10 * b.length ≤ 2^30`. The key buffers of
the loader hold at most four bytes per input byte and fit in `u32`, so no `TooLarge` is returned.
The packer's two limits follow from the input. The attribute and tag records that the loader
collects for an entity (`CollE`, stated with the Rust functions themselves) nest at most 129 deep,
below `MAX_DEPTH` (256), and pack at most `10 + 10 * (e - s)` bytes for an `Entity` message
`b[s..e]` (`collE_fit`, from `ProtoPackSize.lean`). Over the whole input this is at most
`10 * b.length` bytes, within `SEG_MAX` (`2^30`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Proto.Thm
open _root_.Proto
open Cedar.Spec (Value Attr)

namespace CedarxProofs.ProtoStrict

open CedarxProofs.ProtoWire CedarxProofs.Utf8 CedarxProofs.ProtoUtf8 CedarxProofs.ProtoName
open CedarxProofs.ProtoRec (kb Fld)
open CedarxProofs.Pack (MeasP)
open CedarxProofs.ProtoEntity (FieldsOf)

/-! ### The model -/

/-- The loop of `entity`: whether the UID was read, and the keys of the attributes and of the
    tags read so far. -/
def entGo (d : ByteArray) (e : Nat) :
    Nat → Bool → List (List UInt8) → List (List UInt8) → Nat → Option Unit
  | 0, uid, _, _, p => if p < e then none else if uid then some () else none
  | n + 1, uid, ak, tk, p =>
    if p < e then
      match tag d p e with
      | none => none
      | some (f, wt, q) =>
        if f = 1 then
          if uid then none
          else match sub d q e wt with
            | none => none
            | some (o, q2) =>
              match uidKey d o q2 with
              | none => none
              | some _ => entGo d e n true ak tk q2
        else if f = 2 then
          match sub d q e wt with
          | none => none
          | some (o, q2) =>
            match mapEntry d o q2 0 with
            | none => none
            | some k => if k ∈ ak then none else entGo d e n uid (k :: ak) tk q2
        else if f = 4 then
          match sub d q e wt with
          | none => none
          | some (o, q2) =>
            match mapEntry d o q2 0 with
            | none => none
            | some k => if k ∈ tk then none else entGo d e n uid ak (k :: tk) q2
        else if f = 3 then
          match sub d q e wt with
          | none => none
          | some (o, q2) =>
            match uidKey d o q2 with
            | none => none
            | some _ => entGo d e n uid ak tk q2
        else
          match skip d q e wt with
          | none => none
          | some p' => entGo d e n uid ak tk p'
    else if uid then some () else none

/-- The `Entity` message `d[s..e]`. -/
def entityS (d : ByteArray) (s e : Nat) : Option Unit := entGo d e (e - s) false [] [] s

/-- The loop of `entities`. -/
def entsGo (d : ByteArray) (e : Nat) : Nat → Nat → Option Unit
  | 0, p => if p < e then none else some ()
  | n + 1, p =>
    if p < e then
      match tag d p e with
      | none => none
      | some (f, wt, q) =>
        if f = 1 then
          match sub d q e wt with
          | none => none
          | some (o, q2) =>
            match entityS d o q2 with
            | none => none
            | some _ => entsGo d e n q2
        else
          match skip d q e wt with
          | none => none
          | some p' => entsGo d e n p'
    else some ()

/-- The `Entities` message `d`. -/
def entitiesS (d : ByteArray) : Option Unit := entsGo d d.size d.size 0

/-! ### The packer's limits -/

/-- `CollE b e p a t fa ft`: from the position `p` of an `Entity` message that ends at `e`, with
    the attributes `a` and the tags `t` read so far, `entity_loop` collects the attributes `fa`
    and the tags `ft` (the fields it then packs). -/
inductive CollE (b : Slice Std.U8) (e : Std.Usize) :
    Std.Usize → alloc.vec.Vec Fld → alloc.vec.Vec Fld → alloc.vec.Vec Fld → alloc.vec.Vec Fld →
      Prop
  | done {p a t} : ¬ p < e → CollE b e p a t a t
  | attr {p a t f wt q o q2 kv a' fa ft} : p < e → proto.tag b p e = ok (.Ok (f, wt, q)) →
      f = 2#u32 → proto.sub b q e wt = ok (.Ok (o, q2)) →
      proto.map_entry b o q2 0#u32 = ok (.Ok kv) → proto.insert_field a kv = ok (true, a') →
      CollE b e q2 a' t fa ft → CollE b e p a t fa ft
  | tagf {p a t f wt q o q2 kv t' fa ft} : p < e → proto.tag b p e = ok (.Ok (f, wt, q)) →
      f = 4#u32 → proto.sub b q e wt = ok (.Ok (o, q2)) →
      proto.map_entry b o q2 0#u32 = ok (.Ok kv) → proto.insert_field t kv = ok (true, t') →
      CollE b e q2 a t' fa ft → CollE b e p a t fa ft
  | uid {p a t f wt q o q2 fa ft} : p < e → proto.tag b p e = ok (.Ok (f, wt, q)) →
      (f = 1#u32 ∨ f = 3#u32) → proto.sub b q e wt = ok (.Ok (o, q2)) →
      CollE b e q2 a t fa ft → CollE b e p a t fa ft
  | skip {p a t f wt q p' fa ft} : p < e → proto.tag b p e = ok (.Ok (f, wt, q)) →
      f ≠ 1#u32 → f ≠ 2#u32 → f ≠ 3#u32 → f ≠ 4#u32 → proto.skip b q e wt = ok (.Ok p') →
      CollE b e p' a t fa ft → CollE b e p a t fa ft

/-! ### UID keys -/

theorem uidGo_lb (d : ByteArray) (e lo : Nat) :
    ∀ (n : Nat) (acc : List UInt8) (eo eq : Nat) (ty eid : Bool) (p : Nat) (r : List UInt8)
      (eo' eq' : Nat), lo ≤ eo → lo ≤ p → uidGo d e n acc eo eq ty eid p = some (r, eo', eq') →
      lo ≤ eo' := by
  intro n
  induction n with
  | zero =>
    intro acc eo eq ty eid p r eo' eq' h1 h2 h
    simp only [uidGo] at h
    split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        omega
      · simp at h
  | succ n ih =>
    intro acc eo eq ty eid p r eo' eq' h1 h2 h
    simp only [uidGo] at h
    split at h
    · rcases ht : tag d p e with _ | ⟨f, wt, q⟩
      · simp [ht] at h
      · simp only [ht] at h
        have hpq : p < q := by
          obtain ⟨v, hv1, -⟩ := tag_some ht
          exact (varint_bound hv1).1
        by_cases hf1 : f = 1
        · simp only [hf1, ↓reduceIte] at h
          cases ty
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            rcases hs : sub d q e wt with _ | ⟨o, q2⟩
            · simp [hs] at h
            · simp only [hs] at h
              rcases hn : nameInto d o q2 with _ | r1
              · simp [hn] at h
              · simp only [hn] at h
                have := len_bound (sub_some hs).2
                exact ih _ _ _ _ _ _ _ _ _ h1 (by omega) h
          · simp at h
        · simp only [hf1, ↓reduceIte] at h
          by_cases hf2 : f = 2
          · simp only [hf2, ↓reduceIte] at h
            cases eid
            · simp only [Bool.false_eq_true, ↓reduceIte] at h
              rcases hs : string d q e wt with _ | ⟨o, q2⟩
              · simp [hs] at h
              · simp only [hs] at h
                have := string_bound hs
                exact ih _ _ _ _ _ _ _ _ _ (by omega) (by omega) h
            · simp at h
          · simp only [hf2, ↓reduceIte] at h
            rcases hs : skip d q e wt with _ | p'
            · simp [hs] at h
            · simp only [hs] at h
              have := skip_bound hs
              exact ih _ _ _ _ _ _ _ _ _ h1 (by omega) h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        omega
      · simp at h

/-- The type bytes and the id range of a UID accepted by `uidParts`. -/
theorem uidParts_bound (b : Slice Std.U8) (s e : Std.Usize) (he : e.val ≤ b.length)
    (hse : s.val ≤ e.val) (hplat : System.Platform.numBits = 64) (hbl : b.length < 2^32)
    {t : List UInt8} {eo eq : Nat}
    (h : uidParts (sBytes b) s.val e.val = some (t, eo, eq)) :
    t.length ≤ 2 * (e.val - s.val) ∧ s.val ≤ eo ∧ eo ≤ eq ∧ eq ≤ e.val := by
  have hU := usize_max_of hplat
  have hnew : (alloc.vec.Vec.new Std.U8).val = [] := rfl
  have hnl : (alloc.vec.Vec.new Std.U8).length = 0 := rfl
  obtain ⟨res, -, a, c, out', -, -, -, hout, hlen⟩ := of_spec (uid_parts_complete b s e he hse
    (alloc.vec.Vec.new Std.U8) (by rw [hnl]; omega) h)
  have h1 : t.length = out'.length := by
    rw [hnew] at hout
    have := congrArg List.length hout
    simp only [List.map_nil, List.nil_append, List.length_map] at this
    simp only [alloc.vec.Vec.length]; omega
  have hb2 := uidGo_bound (sBytes b) e.val _ [] s.val s.val false false s.val t eo eq le_rfl hse h
  have hlo := uidGo_lb (sBytes b) e.val s.val _ [] s.val s.val false false s.val t eo eq le_rfl
    le_rfl h
  rw [hnl] at hlen
  exact ⟨by omega, hlo, hb2⟩

/-- The key of a UID accepted by `uidKey` has at most `8 + 3 * (e - s)` bytes. -/
theorem uidKey_length (b : Slice Std.U8) (s e : Std.Usize) (he : e.val ≤ b.length)
    (hse : s.val ≤ e.val) (hplat : System.Platform.numBits = 64) (hbl : b.length < 2^32)
    {k : List UInt8}
    (h : uidKey (sBytes b) s.val e.val = some k) : k.length ≤ 8 + 3 * (e.val - s.val) := by
  unfold uidKey at h
  rcases hu : uidParts (sBytes b) s.val e.val with _ | ⟨t, eo, eq⟩
  · simp [hu] at h
  · simp only [hu] at h
    split at h
    · simp at h
    split at h
    · simp at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2, h3, h4⟩ := uidParts_bound b s e he hse hplat hbl hu
    have hs : (slc (sBytes b) eo eq).length = eq - eo := by
      rw [slc_sBytes]; exact bs_length b (by omega)
    simp only [List.length_append, CedarxProofs.le32_length, hs]
    omega

/-! ### The builder -/

/-- What the builder holds at the position `p` of the input: the key buffers have at most four
    bytes per input byte, the entities and parents read so far are at most `p + 1 - c` (`c` is 1
    inside an entity, whose own count is added at its end), `u` is 1 when the UID of the current
    entity was read, the offsets are within the key buffers, and `L` more bytes fit in the store
    segment. -/
structure BI (bd : proto.Builder) (p c u L : Nat) : Prop where
  keys : bd.ekeys.length + bd.pkeys.length ≤ 4 * p
  cnt : bd.poff.length + bd.attrs.length + c ≤ p + 1
  poff1 : 1 ≤ bd.poff.length
  eoff : bd.eoff.length = bd.attrs.length + 1 + u
  pc : bd.pcount.length = bd.attrs.length + 1
  tg : bd.tags.length = bd.attrs.length
  po : ∀ x ∈ bd.poff.val, x.val ≤ bd.pkeys.length
  pcv : ∀ x ∈ bd.pcount.val, x.val + 1 ≤ bd.poff.length
  seg : bd.seg.length + L ≤ 2^30
  st : bd.st.length = 0

theorem len_not_gt {α : Type} (v : alloc.vec.Vec α) (h : v.length ≤ 4294967295) :
    ¬ alloc.vec.Vec.len v > 4294967295#usize := by
  intro hh
  have : (alloc.vec.Vec.len v).val = v.length := by simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
  scalar_tac

theorem cast_u32_of {i : Std.Usize} (h : i.val ≤ 4294967295) :
    (UScalar.cast .U32 i : Std.U32).val = i.val := by
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega

/-- The end of `entity_loop`: the attributes and the tags are packed, their addresses pushed and
    the parent count of the entity pushed. -/
theorem entity_end_complete (hplat : System.Platform.numBits = 64) (b : Slice Std.U8)
    (s e p : Std.Usize) (hbl : b.length < 2^30) (he : e.val ≤ b.length) (hp : ¬ p < e)
    (hpe : p.val ≤ e.val) (Q : Nat → Prop) (bd : proto.Builder) (attrs tags : alloc.vec.Vec Fld)
    (a t : Array (String × Value)) (L : Nat) (ha : FieldsOf a attrs) (ht : FieldsOf t tags)
    (hI : BI bd p.val 1 1 L)
    (hfit : ∀ na la nt lt, MeasP (.Record attrs) na la → MeasP (.Record tags) nt lt →
      na ≤ 256 ∧ nt ≤ 256 ∧ la + lt ≤ L ∧ Q (L - (la + lt))) :
    proto.entity_loop b s e bd attrs tags true p ⦃ r =>
      r.1 = .Ok () ∧ ∃ L', Q L' ∧ BI r.2.1 e.val 0 0 L' ⦄ := by
  have hU := usize_max_of hplat
  have hpv : p.val = e.val := by have : ¬ p.val < e.val := hp; omega
  obtain ⟨la0, hp1, hs1, hr1⟩ := ha
  obtain ⟨lt0, hp2, hs2, hr2⟩ := ht
  have v1 := ProtoRec.vr_record hp1 hs1 hr1
  have v2 := ProtoRec.vr_record hp2 hs2 hr2
  obtain ⟨na, la, hma⟩ := Pack.meas_exists v1.1
  obtain ⟨nt, lt, hmt⟩ := Pack.meas_exists v2.1
  obtain ⟨hna, hnt, hl, hQ⟩ := hfit na la nt lt hma.2 hmt.2
  have hsg := hI.seg
  have hst := hI.st
  have c1 := Pack.pack_value_in_compOK hplat v1.1 (Cedarx.Packed.erase_canonical v1.2.1) hma.2
    bd.seg 0#u32 0#u32 bd.st (by simp) (Or.inr (by simp; omega)) (by omega) (by omega)
  rw [pack.pack_value_in] at c1
  obtain ⟨r1, hr1', a1, buf1, rfl, -, hb1⟩ := of_spec c1
  have c2 := Pack.pack_value_in_compOK hplat v2.1 (Cedarx.Packed.erase_canonical v2.2.1) hmt.2
    buf1 0#u32 0#u32 bd.st (by simp) (Or.inr (by simp; omega)) (by omega) (by omega)
  rw [pack.pack_value_in] at c2
  obtain ⟨r2, hr2', a2, buf2, rfl, -, hb2⟩ := of_spec c2
  unfold proto.entity_loop
  simp only [hp, ↓reduceIte]
  rw [hr1']
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [hr2']
  simp only [Std.bind_ok, uncurry_apply_pair]
  have hcnt := hI.cnt
  have hp1' := hI.poff1
  have htg := hI.tg
  have hpc := hI.pc
  have hal : bd.attrs.length < Usize.max := by omega
  have htl : bd.tags.length < Usize.max := by omega
  obtain ⟨v4, hv4, hv4e⟩ := of_spec (alloc.vec.Vec.push_spec bd.attrs a1 hal)
  rw [hv4]
  simp only [Std.bind_ok]
  obtain ⟨v5, hv5, hv5e⟩ := of_spec (alloc.vec.Vec.push_spec bd.tags a2 htl)
  rw [hv5]
  simp only [Std.bind_ok]
  have hnp : ¬ alloc.vec.Vec.len bd.poff = 0#usize := by
    intro hh
    have : (alloc.vec.Vec.len bd.poff).val = bd.poff.length := by
      simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
    have h0 : (alloc.vec.Vec.len bd.poff).val = 0 := by rw [hh]; rfl
    omega
  simp only [hnp, ↓reduceIte]
  have hlp : (alloc.vec.Vec.len bd.poff).val = bd.poff.length := by
    simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
  obtain ⟨i, hi, hiv⟩ := of_spec (UScalar.sub_spec (x := alloc.vec.Vec.len bd.poff) (y := 1#usize)
    (by scalar_tac))
  rw [hi]
  simp only [Std.bind_ok]
  have hiv' : i.val = bd.poff.length - 1 := by rw [hiv.1, hlp]; rfl
  have hng : ¬ i > 4294967295#usize := by scalar_tac
  simp only [hng, ↓reduceIte, lift, Std.bind_ok]
  have hpcl : bd.pcount.length < Usize.max := by omega
  obtain ⟨v6, hv6, hv6e⟩ := of_spec (alloc.vec.Vec.push_spec bd.pcount (UScalar.cast .U32 i) hpcl)
  rw [hv6]
  simp only [Std.bind_ok, WP.spec_ok]
  have hci : (UScalar.cast .U32 i : Std.U32).val = bd.poff.length - 1 := by
    rw [cast_u32_of (by omega), hiv']
  refine ⟨trivial, L - (la + lt), hQ, ?_⟩
  have L4 : v4.length = bd.attrs.length + 1 := by simp [alloc.vec.Vec.length, hv4e]
  have L5 : v5.length = bd.tags.length + 1 := by simp [alloc.vec.Vec.length, hv5e]
  have L6 : v6.length = bd.pcount.length + 1 := by simp [alloc.vec.Vec.length, hv6e]
  have hk := hI.keys
  have heo := hI.eoff
  exact {
    keys := by simp only at hk ⊢; omega
    cnt := by simp only; omega
    poff1 := hp1'
    eoff := by simp only; omega
    pc := by simp only; omega
    tg := by simp only; omega
    po := hI.po
    pcv := by
      intro x hx
      simp only [hv6e, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hI.pcv x hx
      · have := hci
        dsimp only
        omega
    seg := by simp only; omega
    st := hst }


theorem tag_pos {d : ByteArray} {p e f wt q : Nat} (h : tag d p e = some (f, wt, q)) :
    p < q ∧ q ≤ e := by
  obtain ⟨v, hv1, -⟩ := tag_some h
  exact varint_bound hv1

/-- The loop of `entity` on a message the model accepts, with a builder that satisfies `BI` and
    fields whose packing fits (`hfit`): it returns `Ok`, and the builder satisfies `BI` at the end
    of the message with what remains of the bytes `L`. -/
theorem entity_loop_complete (hplat : System.Platform.numBits = 64) (b : Slice Std.U8)
    (s e : Std.Usize) (he : e.val ≤ b.length) (hbl : b.length < 2^30) (Q : Nat → Prop) :
    ∀ (n : Nat) (bd : proto.Builder) (attrs tags : alloc.vec.Vec Fld) (uid : Bool)
      (ak tk : List (List UInt8)) (p : Std.Usize) (a t : Array (String × Value)) (L : Nat),
      s.val ≤ p.val → p.val ≤ e.val →
      entGo (sBytes b) e.val n uid ak tk p.val = some () →
      (∀ k, k ∈ ak ↔ k ∈ keysOf attrs) → (keysOf attrs).Pairwise (· < ·) →
      (∀ k, k ∈ tk ↔ k ∈ keysOf tags) → (keysOf tags).Pairwise (· < ·) →
      attrs.length + tags.length ≤ p.val →
      FieldsOf a attrs → FieldsOf t tags →
      BI bd p.val 1 (if uid then 1 else 0) L →
      (∀ fa ft, CollE b e p attrs tags fa ft → ∀ na la nt lt, MeasP (.Record fa) na la →
        MeasP (.Record ft) nt lt → na ≤ 256 ∧ nt ≤ 256 ∧ la + lt ≤ L ∧ Q (L - (la + lt))) →
      proto.entity_loop b s e bd attrs tags uid p ⦃ r =>
        r.1 = .Ok () ∧ ∃ L', Q L' ∧ BI r.2.1 e.val 0 0 L' ⦄ := by
  have hU := usize_max_of hplat
  have hsz : 4 * b.length + 2 ≤ Usize.max := by omega
  have hME := (val_both_complete b hsz 128 0 (by omega) (by omega)).2.2
  intro n
  induction n with
  | zero =>
    intro bd attrs tags uid ak tk p a t L hsp hpe hm hak hsa htk hst hlen ha ht hI hfit
    simp only [entGo] at hm
    have hp : ¬ p < e := by
      intro hh; have : p.val < e.val := hh; simp [this] at hm
    have hpv : ¬ p.val < e.val := hp
    simp only [hpv, ↓reduceIte] at hm
    cases uid
    · simp at hm
    · exact entity_end_complete hplat b s e p hbl he hp hpe Q bd attrs tags a t L ha ht hI
        (hfit attrs tags (.done hp))
  | succ n ih =>
    intro bd attrs tags uid ak tk p a t L hsp hpe hm hak hsa htk hst hlen ha ht hI hfit
    by_cases hp : p < e
    swap
    · have hpv : ¬ p.val < e.val := hp
      simp only [entGo, hpv, ↓reduceIte] at hm
      cases uid
      · simp at hm
      · exact entity_end_complete hplat b s e p hbl he hp hpe Q bd attrs tags a t L ha ht hI
          (hfit attrs tags (.done hp))
    have hpv : p.val < e.val := hp
    simp only [entGo, hpv, ↓reduceIte] at hm
    rcases htag : tag (sBytes b) p.val e.val with _ | ⟨f, wt, q⟩
    · simp [htag] at hm
    simp only [htag] at hm
    obtain ⟨hpq, hqe⟩ := tag_pos htag
    obtain ⟨r0, hr0, f', wt', q', rfl, hf, hwt, hq⟩ := of_spec (tag_ok b p e he htag)
    unfold proto.entity_loop
    simp only [hp, ↓reduceIte]
    rw [hr0]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
    have hk := hI.keys
    have hcnt := hI.cnt
    have heo := hI.eoff
    by_cases hf1 : f = 1
    · -- the UID
      have hk1 : f' = 1#u32 := UScalar.eq_of_val_eq (by rw [hf, hf1]; rfl)
      simp only [hk1, ↓reduceIte]
      simp only [hf1, ↓reduceIte] at hm
      cases uid
      swap
      · simp at hm
      simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at heo
      rcases hs : sub (sBytes b) q e.val wt with _ | ⟨o, q2⟩
      · simp [hs] at hm
      simp only [hs] at hm
      rcases hu : uidKey (sBytes b) o q2 with _ | kb0
      · simp [hu] at hm
      simp only [hu] at hm
      obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
      obtain ⟨r1, hr1, o', q2', rfl, ho, hq2⟩ :=
        of_spec (sub_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
      rw [hr1]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
      have hu' : uidKey (sBytes b) o'.val q2'.val = some kb0 := by rw [ho, hq2]; exact hu
      have hkl := uidKey_length b o' q2' (by omega) (by omega) hplat (by omega) hu'
      obtain ⟨r2, hr2, key', tmp', rfl, hk1', hk2'⟩ := of_spec (uid_key_complete b o' q2'
        (by omega) (by omega) bd.ekeys bd.tmp (by omega) hu')
      rw [hr2]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
      have hkey : key'.length ≤ 4294967295 := by omega
      simp only [len_not_gt key' hkey, ↓reduceIte, lift, Std.bind_ok]
      obtain ⟨v2, hv2, hv2e⟩ := of_spec (alloc.vec.Vec.push_spec bd.eoff
        (UScalar.cast .U32 (alloc.vec.Vec.len key')) (by simp only [alloc.vec.Vec.length] at *; omega))
      rw [hv2]
      simp only [Std.bind_ok]
      have L2 : v2.length = bd.eoff.length + 1 := by simp [alloc.vec.Vec.length, hv2e]
      refine ih _ attrs tags true ak tk q2' a t L (by omega) (by omega) (by rw [hq2]; exact hm) hak hsa htk hst
        (by omega) ha ht ?_ (fun fa ft hc => hfit fa ft (.uid hp hr0 (Or.inl hk1) hr1 hc))
      exact {
        keys := by dsimp only; omega
        cnt := by dsimp only; omega
        poff1 := hI.poff1
        eoff := by dsimp only; simp only [↓reduceIte]; omega
        pc := hI.pc
        tg := hI.tg
        po := hI.po
        pcv := hI.pcv
        seg := hI.seg
        st := hI.st }
    have hk1 : ¬ f' = 1#u32 := fun hh => hf1 (by rw [← hf, hh]; rfl)
    simp only [hk1, ↓reduceIte]
    simp only [hf1, ↓reduceIte] at hm
    by_cases hf2 : f = 2
    · -- an attribute
      have hk2 : f' = 2#u32 := UScalar.eq_of_val_eq (by rw [hf, hf2]; rfl)
      simp only [hk2, ↓reduceIte]
      simp only [hf2, ↓reduceIte] at hm
      rcases hs : sub (sBytes b) q e.val wt with _ | ⟨o, q2⟩
      · simp [hs] at hm
      simp only [hs] at hm
      rcases hme : mapEntry (sBytes b) o q2 0 with _ | k
      · simp [hme] at hm
      simp only [hme] at hm
      by_cases hka : k ∈ ak
      · simp [hka] at hm
      simp only [hka, ↓reduceIte] at hm
      obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
      obtain ⟨r1, hr1, o', q2', rfl, ho, hq2⟩ :=
        of_spec (sub_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
      rw [hr1]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
      obtain ⟨r2, hr2, kv, rfl, hkv⟩ := of_spec (hME o' q2' 0#u32 k rfl (by omega) (by omega)
        (by rw [ho, hq2]; exact hme))
      rw [hr2]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
      have hnew : kb kv.1 ∉ keysOf attrs := by rw [hkv, ← hak]; exact hka
      obtain ⟨⟨b1, attrs1⟩, hr3, hb1t, hl1, hs1, hm1⟩ :=
        of_spec (insert_field_complete attrs kv hsa hnew (by omega))
      dsimp only at hb1t hl1 hs1 hm1
      subst hb1t
      rw [hr3]
      simp only [Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
      obtain ⟨k', x, -, hkk, hvr⟩ := ProtoEntity.map_entry_val_ok b ProtoExpr.ext_agree o' q2'
        (by omega) (by omega) b.length (by omega) kv hr2
      refine ih bd attrs1 tags uid (k :: ak) tk q2' (a ++ #[(k', x)]) t L (by omega) (by omega) (by rw [hq2]; exact hm)
        (fun k2 => by rw [List.mem_cons, hm1, hkv, hak]) hs1 htk hst (by omega)
        (ProtoEntity.fieldsOf_insert ha hkk hvr hr3) ht
        (BI.mk (by have := hI.keys; omega) (by have := hI.cnt; omega) hI.poff1 hI.eoff hI.pc
          hI.tg hI.po hI.pcv hI.seg hI.st)
        (fun fa ft hc => hfit fa ft (.attr hp hr0 hk2 hr1 hr2 hr3 hc))
    have hk2 : ¬ f' = 2#u32 := fun hh => hf2 (by rw [← hf, hh]; rfl)
    simp only [hk2, ↓reduceIte]
    simp only [hf2, ↓reduceIte] at hm
    by_cases hf4 : f = 4
    · -- a tag
      have hk4 : f' = 4#u32 := UScalar.eq_of_val_eq (by rw [hf, hf4]; rfl)
      simp only [hk4, ↓reduceIte]
      simp only [hf4, ↓reduceIte] at hm
      rcases hs : sub (sBytes b) q e.val wt with _ | ⟨o, q2⟩
      · simp [hs] at hm
      simp only [hs] at hm
      rcases hme : mapEntry (sBytes b) o q2 0 with _ | k
      · simp [hme] at hm
      simp only [hme] at hm
      by_cases hka : k ∈ tk
      · simp [hka] at hm
      simp only [hka, ↓reduceIte] at hm
      obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
      obtain ⟨r1, hr1, o', q2', rfl, ho, hq2⟩ :=
        of_spec (sub_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
      rw [hr1]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
      obtain ⟨r2, hr2, kv, rfl, hkv⟩ := of_spec (hME o' q2' 0#u32 k rfl (by omega) (by omega)
        (by rw [ho, hq2]; exact hme))
      rw [hr2]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
      have hnew : kb kv.1 ∉ keysOf tags := by rw [hkv, ← htk]; exact hka
      obtain ⟨⟨b1, tags1⟩, hr3, hb1t, hl1, hs1, hm1⟩ :=
        of_spec (insert_field_complete tags kv hst hnew (by omega))
      dsimp only at hb1t hl1 hs1 hm1
      subst hb1t
      rw [hr3]
      simp only [Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
      obtain ⟨k', x, -, hkk, hvr⟩ := ProtoEntity.map_entry_val_ok b ProtoExpr.ext_agree o' q2'
        (by omega) (by omega) b.length (by omega) kv hr2
      refine ih bd attrs tags1 uid ak (k :: tk) q2' a (t ++ #[(k', x)]) L (by omega) (by omega) (by rw [hq2]; exact hm)
        hak hsa (fun k2 => by rw [List.mem_cons, hm1, hkv, htk]) hs1 (by omega) ha
        (ProtoEntity.fieldsOf_insert ht hkk hvr hr3)
        (BI.mk (by have := hI.keys; omega) (by have := hI.cnt; omega) hI.poff1 hI.eoff hI.pc
          hI.tg hI.po hI.pcv hI.seg hI.st)
        (fun fa ft hc => hfit fa ft (.tagf hp hr0 hk4 hr1 hr2 hr3 hc))
    have hk4 : ¬ f' = 4#u32 := fun hh => hf4 (by rw [← hf, hh]; rfl)
    simp only [hk4, ↓reduceIte]
    simp only [hf4, ↓reduceIte] at hm
    by_cases hf3 : f = 3
    · -- a parent
      have hk3 : f' = 3#u32 := UScalar.eq_of_val_eq (by rw [hf, hf3]; rfl)
      simp only [hk3, ↓reduceIte]
      simp only [hf3, ↓reduceIte] at hm
      rcases hs : sub (sBytes b) q e.val wt with _ | ⟨o, q2⟩
      · simp [hs] at hm
      simp only [hs] at hm
      rcases hu : uidKey (sBytes b) o q2 with _ | kb0
      · simp [hu] at hm
      simp only [hu] at hm
      obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
      obtain ⟨r1, hr1, o', q2', rfl, ho, hq2⟩ :=
        of_spec (sub_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
      rw [hr1]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
      have hu' : uidKey (sBytes b) o'.val q2'.val = some kb0 := by rw [ho, hq2]; exact hu
      have hkl := uidKey_length b o' q2' (by omega) (by omega) hplat (by omega) hu'
      obtain ⟨r2, hr2, key', tmp', rfl, hk1', hk2'⟩ := of_spec (uid_key_complete b o' q2'
        (by omega) (by omega) bd.pkeys bd.tmp (by omega) hu')
      rw [hr2]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
      have hkey : key'.length ≤ 4294967295 := by omega
      simp only [len_not_gt key' hkey, ↓reduceIte, lift, Std.bind_ok]
      obtain ⟨v2, hv2, hv2e⟩ := of_spec (alloc.vec.Vec.push_spec bd.poff
        (UScalar.cast .U32 (alloc.vec.Vec.len key')) (by simp only [alloc.vec.Vec.length] at *; omega))
      rw [hv2]
      simp only [Std.bind_ok]
      have L2 : v2.length = bd.poff.length + 1 := by simp [alloc.vec.Vec.length, hv2e]
      have hcv : (UScalar.cast .U32 (alloc.vec.Vec.len key') : Std.U32).val = key'.length := by
        rw [cast_u32_of (by simp [alloc.vec.Vec.len, alloc.vec.Vec.length] at hkey ⊢; omega)]
        simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
      refine ih _ attrs tags uid ak tk q2' a t L (by omega) (by omega) (by rw [hq2]; exact hm) hak hsa htk hst
        (by omega) ha ht ?_ (fun fa ft hc => hfit fa ft (.uid hp hr0 (Or.inr hk3) hr1 hc))
      exact {
        keys := by dsimp only; omega
        cnt := by dsimp only; omega
        poff1 := by dsimp only; omega
        eoff := hI.eoff
        pc := hI.pc
        tg := hI.tg
        po := by
          intro x hx
          dsimp only at hx ⊢
          rw [hv2e, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · have := hI.po x hx; omega
          · rw [hcv]
        pcv := by
          intro x hx
          dsimp only at hx ⊢
          have := hI.pcv x hx; omega
        seg := hI.seg
        st := hI.st }
    have hk3 : ¬ f' = 3#u32 := fun hh => hf3 (by rw [← hf, hh]; rfl)
    simp only [hk3, ↓reduceIte]
    simp only [hf3, ↓reduceIte] at hm
    -- another field
    rcases hs : skip (sBytes b) q e.val wt with _ | p'
    · simp [hs] at hm
    simp only [hs] at hm
    obtain ⟨hb1, hb2⟩ := skip_bound hs
    obtain ⟨r1, hr1, p'', rfl, hp''⟩ :=
      of_spec (skip_complete b q' e wt' he (by omega) (by rw [hq, hwt]; exact hs))
    rw [hr1]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    exact ih bd attrs tags uid ak tk p'' a t L (by omega) (by omega) (by rw [hp'']; exact hm)
      hak hsa htk hst (by omega) ha ht
      (BI.mk (by have := hI.keys; omega) (by have := hI.cnt; omega) hI.poff1 hI.eoff hI.pc
        hI.tg hI.po hI.pcv hI.seg hI.st)
      (fun fa ft hc => hfit fa ft (.skip hp hr0 hk1 hk2 hk3 hk4 hr1 hc))


/-- `entity` on a message the model accepts. -/
theorem entity_complete (hplat : System.Platform.numBits = 64) (b : Slice Std.U8)
    (s e : Std.Usize) (hse : s.val ≤ e.val) (he : e.val ≤ b.length) (hbl : b.length < 2^30)
    (Q : Nat → Prop) (bd : proto.Builder) (attrs tags : alloc.vec.Vec Fld) (L : Nat)
    (hm : entityS (sBytes b) s.val e.val = some ()) (hI : BI bd s.val 1 0 L)
    (hfit : ∀ fa ft, CollE b e s (alloc.vec.Vec.new Fld) (alloc.vec.Vec.new Fld) fa ft →
      ∀ na la nt lt, MeasP (.Record fa) na la → MeasP (.Record ft) nt lt →
        na ≤ 256 ∧ nt ≤ 256 ∧ la + lt ≤ L ∧ Q (L - (la + lt))) :
    proto.entity b s e bd attrs tags ⦃ r => r.1 = .Ok () ∧ ∃ L', Q L' ∧ BI r.2.1 e.val 0 0 L' ⦄ := by
  unfold proto.entity
  obtain ⟨a1, ha1, hv1⟩ := of_spec (P := fun v' : alloc.vec.Vec Fld => v'.val = [])
    (alloc.vec.Vec.clear_spec _ attrs)
  rw [ha1]
  simp only [Std.bind_ok]
  obtain ⟨t1, ht1, hw1⟩ := of_spec (P := fun v' : alloc.vec.Vec Fld => v'.val = [])
    (alloc.vec.Vec.clear_spec _ tags)
  rw [ht1]
  simp only [Std.bind_ok]
  have e1 : a1 = alloc.vec.Vec.new Fld := by
    exact alloc.vec.Vec.ext _ _ (by rw [hv1]; rfl)
  have e2 : t1 = alloc.vec.Vec.new Fld := by
    exact alloc.vec.Vec.ext _ _ (by rw [hw1]; rfl)
  subst e1 e2
  have hk0 : keysOf (alloc.vec.Vec.new Fld) = [] := rfl
  exact entity_loop_complete hplat b s e he hbl Q (e.val - s.val) bd _ _ false [] [] s #[] #[] L
    le_rfl hse hm (by simp [hk0]) (by simp [hk0]) (by simp [hk0]) (by simp [hk0])
    (by simp [alloc.vec.Vec.new, alloc.vec.Vec.length])
    (ProtoEntity.fieldsOf_empty rfl) (ProtoEntity.fieldsOf_empty rfl) (by simpa using hI) hfit

theorem bi_mono {bd : proto.Builder} {p p' c u L : Nat} (h : BI bd p c u L) (hp : p ≤ p') :
    BI bd p' c u L :=
  ⟨by have := h.keys; omega, by have := h.cnt; omega, h.poff1, h.eoff, h.pc, h.tg, h.po, h.pcv,
    h.seg, h.st⟩

/-! ### The packer's limits from the input -/

/-- Fields whose values nest at most 128 deep, each with a bound on its packed bytes plus 13
    plus its key bytes. -/
def FB (ws : List (Fld × Nat)) : Prop :=
  ∀ w ∈ ws, ∀ n m, MeasP w.1.2 n m → n ≤ 128 ∧ 13 + w.1.1.length + m ≤ w.2

theorem fb_insert {fs fs' : alloc.vec.Vec Fld} {kv : Fld} {ws : List (Fld × Nat)} {c : Nat}
    (hw : ws.map Prod.fst = fs.val) (hb : FB ws) (hkv : ProtoSize.MB kv 128 c)
    (h : proto.insert_field fs kv = ok (true, fs')) :
    ∃ ws', ws'.map Prod.fst = fs'.val ∧ FB ws' ∧
      (ws'.map Prod.snd).sum = c + (ws.map Prod.snd).sum := by
  obtain ⟨j, hj, hfs1, -, -⟩ := ProtoRec.insert_field_ok h
  have hwl : ws.length = fs.val.length := by rw [← hw, List.length_map]
  have hp := List.perm_insertIdx (kv, c) ws (i := j) (by omega)
  refine ⟨ws.insertIdx j (kv, c), by rw [ProtoSize.map_insertIdx', hw, hfs1],
    ?_, ProtoSize.sum_insertIdx ws j _ (by omega)⟩
  intro w hw' n m hm
  rcases List.mem_cons.mp (hp.mem_iff.mp hw') with rfl | hw'
  · have := hkv n m hm
    dsimp only
    omega
  · exact hb w hw' n m hm

theorem map_entry_mb (b : Slice Std.U8) {o q2 : Std.Usize} (hoq : o.val ≤ q2.val)
    (hq : q2.val ≤ b.length) {kv : Fld} (h : proto.map_entry b o q2 0#u32 = ok (.Ok kv)) :
    ProtoSize.MB kv 128 (10 * (q2.val - o.val)) := by
  have h0 := ProtoSize.map_entry_size b o q2 hoq hq 0#u32 (by simp) kv h
  have : (0#u32).val = 0 := rfl
  rw [this] at h0
  exact h0

/-- The fields that `entity_loop` collects from `b[p..e]` add at most `10 * (e - p)` to the
    bounds of the fields read before. -/
theorem collE_size (b : Slice Std.U8) (e : Std.Usize) (he : e.val ≤ b.length) :
    ∀ {p : Std.Usize} {a t fa ft : alloc.vec.Vec Fld}, CollE b e p a t fa ft → p.val ≤ e.val →
      ∀ (wa wt : List (Fld × Nat)), wa.map Prod.fst = a.val → wt.map Prod.fst = t.val →
      FB wa → FB wt →
      ∃ wa' wt', wa'.map Prod.fst = fa.val ∧ wt'.map Prod.fst = ft.val ∧ FB wa' ∧ FB wt' ∧
        (wa'.map Prod.snd).sum + (wt'.map Prod.snd).sum ≤
          (wa.map Prod.snd).sum + (wt.map Prod.snd).sum + 10 * (e.val - p.val) := by
  intro p a t fa ft hc
  induction hc with
  | done _ =>
    intro _ wa wt h1 h2 h3 h4
    exact ⟨wa, wt, h1, h2, h3, h4, by omega⟩
  | @attr p a t f wt q o q2 kv a' fa ft hp htg _ hs hme hins _ ih =>
    intro hpe wa wt0 h1 h2 h3 h4
    obtain ⟨hpq, hqe, -, -⟩ := ok_of_spec (tag_spec b p e he) htg f wt q rfl
    obtain ⟨-, hqo, hoq2, hq2e, -⟩ := ok_of_spec (sub_spec b q e wt he) hs o q2 rfl
    obtain ⟨wa1, e1, f1, s1⟩ := fb_insert h1 h3 (map_entry_mb b hoq2 (by omega) hme) hins
    obtain ⟨wa', wt', x1, x2, x3, x4, x5⟩ := ih hq2e wa1 wt0 e1 h2 f1 h4
    exact ⟨wa', wt', x1, x2, x3, x4, by omega⟩
  | @tagf p a t f wt q o q2 kv t' fa ft hp htg _ hs hme hins _ ih =>
    intro hpe wa wt0 h1 h2 h3 h4
    obtain ⟨hpq, hqe, -, -⟩ := ok_of_spec (tag_spec b p e he) htg f wt q rfl
    obtain ⟨-, hqo, hoq2, hq2e, -⟩ := ok_of_spec (sub_spec b q e wt he) hs o q2 rfl
    obtain ⟨wt1, e1, f1, s1⟩ := fb_insert h2 h4 (map_entry_mb b hoq2 (by omega) hme) hins
    obtain ⟨wa', wt', x1, x2, x3, x4, x5⟩ := ih hq2e wa wt1 h1 e1 h3 f1
    exact ⟨wa', wt', x1, x2, x3, x4, by omega⟩
  | @uid p a t f wt q o q2 fa ft hp htg _ hs _ ih =>
    intro hpe wa wt0 h1 h2 h3 h4
    obtain ⟨hpq, hqe, -, -⟩ := ok_of_spec (tag_spec b p e he) htg f wt q rfl
    obtain ⟨-, hqo, hoq2, hq2e, -⟩ := ok_of_spec (sub_spec b q e wt he) hs o q2 rfl
    obtain ⟨wa', wt', x1, x2, x3, x4, x5⟩ := ih hq2e wa wt0 h1 h2 h3 h4
    exact ⟨wa', wt', x1, x2, x3, x4, by omega⟩
  | @skip p a t f wt q p' fa ft hp htg _ _ _ _ hsk _ ih =>
    intro hpe wa wt0 h1 h2 h3 h4
    obtain ⟨hpq, hqe, -, -⟩ := ok_of_spec (tag_spec b p e he) htg f wt q rfl
    obtain ⟨hq3, hq3e, -⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hsk p' rfl
    obtain ⟨wa', wt', x1, x2, x3, x4, x5⟩ := ih hq3e wa wt0 h1 h2 h3 h4
    exact ⟨wa', wt', x1, x2, x3, x4, by omega⟩

/-- The attribute and tag records that the loader collects from the `Entity` message `b[s..e]`
    nest at most 129 deep and pack at most `10 + 10 * (e - s)` bytes. -/
theorem collE_fit (b : Slice Std.U8) (e : Std.Usize) (he : e.val ≤ b.length) {s : Std.Usize}
    {fa ft : alloc.vec.Vec Fld} (hc : CollE b e s (alloc.vec.Vec.new Fld) (alloc.vec.Vec.new Fld) fa ft)
    (hse : s.val ≤ e.val) :
    ∀ na la nt lt, MeasP (.Record fa) na la → MeasP (.Record ft) nt lt →
      na ≤ 129 ∧ nt ≤ 129 ∧ la + lt ≤ 10 + 10 * (e.val - s.val) := by
  obtain ⟨wa, wt, h1, h2, h3, h4, h5⟩ := collE_size b e he hc hse [] [] rfl rfl
    (fun _ h => by cases h) (fun _ h => by cases h)
  intro na la nt lt hma hmt
  have ra := ProtoSize.sb_record h1 h3 na la hma
  have rt := ProtoSize.sb_record h2 h4 nt lt hmt
  simp only [List.map_nil, List.sum_nil] at h5
  omega

/-- The loop of `entities` on a message the model accepts, with `10 * (e - p) ≤ L`. -/
theorem entities_loop_complete (hplat : System.Platform.numBits = 64) (b : Slice Std.U8)
    (e : Std.Usize) (he : e.val ≤ b.length) (hbl : b.length < 2^30) :
    ∀ (n : Nat) (bd : proto.Builder) (attrs tags : alloc.vec.Vec Fld) (p : Std.Usize) (L : Nat),
      p.val ≤ e.val → entsGo (sBytes b) e.val n p.val = some () → BI bd p.val 0 0 L →
      10 * (e.val - p.val) ≤ L →
      proto.entities_loop b bd attrs tags e p ⦃ r => r.1 = .Ok () ∧ ∃ L', BI r.2 e.val 0 0 L' ⦄ := by
  intro n
  induction n with
  | zero =>
    intro bd attrs tags p L hpe hm hI hf
    simp only [entsGo] at hm
    have hp : ¬ p < e := by
      intro hh; have : p.val < e.val := hh; simp [this] at hm
    unfold proto.entities_loop
    simp only [hp, ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, L, bi_mono hI hpe⟩
  | succ n ih =>
    intro bd attrs tags p L hpe hm hI hf
    unfold proto.entities_loop
    by_cases hp : p < e
    swap
    · simp only [hp, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, L, bi_mono hI hpe⟩
    have hpv : p.val < e.val := hp
    simp only [entsGo, hpv, ↓reduceIte] at hm
    rcases htag : tag (sBytes b) p.val e.val with _ | ⟨f, wt, q⟩
    · simp [htag] at hm
    simp only [htag] at hm
    obtain ⟨hpq, hqe⟩ := tag_pos htag
    obtain ⟨r0, hr0, f', wt', q', rfl, hf', hwt, hq⟩ := of_spec (tag_ok b p e he htag)
    simp only [hp, ↓reduceIte]
    rw [hr0]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
    by_cases hf1 : f = 1
    · have hk1 : f' = 1#u32 := UScalar.eq_of_val_eq (by rw [hf', hf1]; rfl)
      simp only [hk1, ↓reduceIte]
      simp only [hf1, ↓reduceIte] at hm
      rcases hs : sub (sBytes b) q e.val wt with _ | ⟨o, q2⟩
      · simp [hs] at hm
      simp only [hs] at hm
      rcases hen : entityS (sBytes b) o q2 with _ | _
      · simp [hen] at hm
      simp only [hen] at hm
      obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
      obtain ⟨r1, hr1, o', q2', rfl, ho, hq2⟩ :=
        of_spec (sub_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
      rw [hr1]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
      -- the limits of this entity
      have hfE : ∀ fa ft, CollE b q2' o' (alloc.vec.Vec.new Fld) (alloc.vec.Vec.new Fld) fa ft →
          ∀ na la nt lt, MeasP (.Record fa) na la → MeasP (.Record ft) nt lt →
            na ≤ 256 ∧ nt ≤ 256 ∧ la + lt ≤ L ∧ 10 * (e.val - q2'.val) ≤ L - (la + lt) := by
        intro fa ft hc na la nt lt hma hmt
        obtain ⟨x1, x2, x3⟩ := collE_fit b q2' (by omega) hc (by omega) na la nt lt hma hmt
        refine ⟨by omega, by omega, by omega, by omega⟩
      have hI' : BI bd o'.val 1 0 L :=
        ⟨by have := hI.keys; omega, by have := hI.cnt; omega, hI.poff1, by simpa using hI.eoff,
          hI.pc, hI.tg, hI.po, hI.pcv, hI.seg, hI.st⟩
      apply WP.spec_bind (entity_complete hplat b o' q2' (by omega) (by omega) hbl
        (fun L' => 10 * (e.val - q2'.val) ≤ L') bd attrs tags L (by rw [ho, hq2]; exact hen) hI' hfE)
      rintro ⟨r2, bd1, a1, t1⟩ ⟨hr2, L', hQ, hI2⟩
      dsimp only at hr2 hI2
      subst hr2
      simp only [Std.bind_ok, uncurry_apply_pair]
      exact ih bd1 a1 t1 q2' L' (by omega) (by rw [hq2]; exact hm) hI2 hQ
    have hk1 : ¬ f' = 1#u32 := fun hh => hf1 (by rw [← hf', hh]; rfl)
    simp only [hk1, ↓reduceIte]
    simp only [hf1, ↓reduceIte] at hm
    rcases hs : skip (sBytes b) q e.val wt with _ | p'
    · simp [hs] at hm
    simp only [hs] at hm
    obtain ⟨hb1, hb2⟩ := skip_bound hs
    obtain ⟨r1, hr1, p'', rfl, hp''⟩ :=
      of_spec (skip_complete b q' e wt' he (by omega) (by rw [hq, hwt]; exact hs))
    rw [hr1]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    have hfS : 10 * (e.val - p''.val) ≤ L := by omega
    exact ih bd attrs tags p'' L (by omega) (by rw [hp'']; exact hm) (bi_mono hI (by omega)) hfS

theorem push_shifted_loop_total (v : alloc.vec.Vec Std.U32) (d : Std.U32)
    (hv : ∀ x ∈ v.val, x.val + d.val ≤ 4294967295) :
    ∀ (m : Nat) (out : alloc.vec.Vec Std.U32) (i : Std.Usize), v.length - i.val ≤ m →
      out.length + (v.length - i.val) < Usize.max →
      proto.push_shifted_loop out v d i true ⦃ r =>
        r.1 = true ∧ r.2.length = out.length + (v.length - i.val) ⦄ := by
  intro m
  induction m with
  | zero =>
    intro out i hm hl
    unfold proto.push_shifted_loop
    have : ¬ i < alloc.vec.Vec.len v := by
      intro hh
      have : i.val < (alloc.vec.Vec.len v).val := hh
      simp [alloc.vec.Vec.len, alloc.vec.Vec.length] at this hm; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, by simp only [alloc.vec.Vec.length] at hm ⊢; omega⟩
  | succ m ih =>
    intro out i hm hl
    unfold proto.push_shifted_loop
    by_cases hi : i < alloc.vec.Vec.len v
    swap
    · simp only [hi, ↓reduceIte, WP.spec_ok]
      have : ¬ i.val < v.length := by
        intro hh; apply hi
        show i.val < (alloc.vec.Vec.len v).val
        simpa [alloc.vec.Vec.len, alloc.vec.Vec.length] using hh
      exact ⟨trivial, by omega⟩
    simp only [hi, ↓reduceIte]
    have hi' : i.val < v.length := by
      have : i.val < (alloc.vec.Vec.len v).val := hi
      simpa [alloc.vec.Vec.len, alloc.vec.Vec.length] using this
    step*
    have hmem : i2 ∈ v.val := by rw [i2_post]; exact List.getElem_mem _
    have hb := hv i2 hmem
    have hx : ¬ x > 4294967295#u64 := by
      have e3 : i3.val = i2.val := by rw [i3_post, UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
      have e4 : i4.val = d.val := by rw [i4_post, UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
      scalar_tac
    simp only [hx, ↓reduceIte, lift, Std.bind_ok]
    obtain ⟨o2, ho2, ho2e⟩ := of_spec (alloc.vec.Vec.push_spec out (UScalar.cast .U32 x)
      (by simp only [alloc.vec.Vec.length] at hl; omega))
    rw [ho2]
    simp only [Std.bind_ok, uncurry_apply_pair]
    step as ⟨i5, hi5⟩
    have ev : v.length = v.val.length := rfl
    have eo : out.length = out.val.length := rfl
    have hi5' : i5.val = i.val + 1 := by scalar_tac
    have eo2 : o2.length = out.val.length + 1 := by
      simp [alloc.vec.Vec.length, ho2e]
    refine WP.spec_mono (ih o2 i5 (by omega) (by omega)) ?_
    rintro r ⟨h1, h2⟩
    exact ⟨h1, by omega⟩


/-- Completeness of `load_entities`. On an `Entities` message `b` that the model accepts
    (`entitiesS`), with `10 * b.length ≤ 2^30`, `load_entities` returns `Ok`. The size bound keeps
    the key buffers, the offsets and the counts in `u32`, and the packed records within
    `SEG_MAX`. -/
theorem load_entities_complete (hplat : System.Platform.numBits = 64) (b : Slice Std.U8)
    (hm : entitiesS (sBytes b) = some ()) (hsz : 10 * b.length ≤ 2^30) :
    proto.load_entities b ⦃ r => ∃ bf fe, r = .Ok (bf, fe) ∧ fe.buf.length ≤ 4 * b.length ∧
      fe.off.length ≤ b.length + 1 ⦄ := by
  have hU := usize_max_of hplat
  have hbl : b.length < 2^30 := by omega
  have hlb : (Slice.len b).val = b.length := by simp [Slice.len, Slice.length]
  unfold proto.load_entities
  have hn : ¬ Slice.len b > 4294967295#usize := by scalar_tac
  simp only [hn, ↓reduceIte]
  obtain ⟨v, hv, hve⟩ := of_spec (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.U32) 0#u32
    (by simp [alloc.vec.Vec.new]; omega))
  rw [hv]
  simp only [Std.bind_ok]
  have hvl : v.length = 1 := by simp [alloc.vec.Vec.length, hve, alloc.vec.Vec.new]
  have hvm : ∀ x ∈ v.val, x.val = 0 := by
    intro x hx; simp [hve, alloc.vec.Vec.new] at hx; subst hx; rfl
  have hI0 : BI (proto.Builder.mk (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) v
      (alloc.vec.Vec.new Std.U8) v v (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new Std.U32)
      (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new Std.U8)) 0 0 0 (2^30) := by
    have e8 : (alloc.vec.Vec.new Std.U8).length = 0 := rfl
    have e32 : (alloc.vec.Vec.new Std.U32).length = 0 := rfl
    refine ⟨by simp only [e8]; omega, by simp only [e32, hvl]; omega, by simp only [hvl]; omega,
      by simp only [e32, hvl], by simp only [e32, hvl], by simp only [e32],
      fun x hx => by rw [hvm x hx]; simp, fun x hx => by rw [hvm x hx, hvl], by simp only [e8]; omega,
      e32⟩
  have hm' : entsGo (sBytes b) (Slice.len b).val b.length (0#usize).val = some () := by
    rw [hlb]; unfold entitiesS at hm; rw [sBytes_size] at hm; exact hm
  unfold proto.entities
  apply WP.spec_bind (entities_loop_complete hplat b (Slice.len b) (by omega) hbl b.length _
    (alloc.vec.Vec.new Fld) (alloc.vec.Vec.new Fld) 0#usize (2^30) (by simp) hm' hI0 (by rw [hlb]; simp; omega))
  rintro ⟨r, bd⟩ ⟨hr, L', hI⟩
  dsimp only at hr hI
  subst hr
  simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  have hk := hI.keys
  have hc := hI.cnt
  rw [hlb] at hk hc
  have q1 : bd.ekeys.length = bd.ekeys.val.length := rfl
  have q2 : bd.pkeys.length = bd.pkeys.val.length := rfl
  have q3 : bd.attrs.length = bd.attrs.val.length := rfl
  have q4 : (alloc.vec.Vec.len bd.pkeys).val = bd.pkeys.val.length := by
    simp [alloc.vec.Vec.len]
  have hne : ¬ alloc.vec.Vec.len bd.attrs > 4294967295#usize := len_not_gt _ (by omega)
  have hsh : ¬ alloc.vec.Vec.len bd.ekeys > 4294967295#usize := len_not_gt _ (by omega)
  simp only [hne, hsh, ↓reduceIte]
  have hdl : (alloc.vec.Vec.deref bd.pkeys).length = bd.pkeys.length := by
    simp [alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.length]
  have hpl : (alloc.vec.Vec.len bd.pkeys).val = bd.pkeys.length := by
    simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
  obtain ⟨buf, hbuf, -, hbufl⟩ := of_spec (push_range_total bd.ekeys (alloc.vec.Vec.deref bd.pkeys)
    0#usize (alloc.vec.Vec.len bd.pkeys) (by simp) (by rw [hdl, hpl])
    (by rw [hpl]; simp; omega))
  rw [hbuf]
  simp only [Std.bind_ok, lift]
  have hsv : (UScalar.cast .U32 (alloc.vec.Vec.len bd.ekeys) : Std.U32).val = bd.ekeys.length := by
    rw [cast_u32_of (by simp [alloc.vec.Vec.len, alloc.vec.Vec.length]; omega)]
    simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
  have hpo := hI.po
  obtain ⟨⟨b1, off⟩, hoff, hb1, hoffl⟩ := of_spec (push_shifted_loop_total bd.poff
    (UScalar.cast .U32 (alloc.vec.Vec.len bd.ekeys))
    (fun x hx => by rw [hsv]; have := hpo x hx; omega) bd.poff.length bd.eoff 1#usize
    (by simp) (by have := hI.eoff; simp only [alloc.vec.Vec.length] at *; omega))
  dsimp only at hb1 hoffl
  subst hb1
  simp only [proto.push_shifted]
  rw [hoff]
  simp only [Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
  have hnv : (UScalar.cast .U32 (alloc.vec.Vec.len bd.attrs) : Std.U32).val = bd.attrs.length := by
    rw [cast_u32_of (by simp [alloc.vec.Vec.len, alloc.vec.Vec.length]; omega)]
    simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
  have hpcv := hI.pcv
  obtain ⟨⟨b2, pst⟩, hpst, hb2, -⟩ := of_spec (push_shifted_loop_total bd.pcount
    (UScalar.cast .U32 (alloc.vec.Vec.len bd.attrs))
    (fun x hx => by rw [hnv]; have := hpcv x hx; omega) bd.pcount.length
    (alloc.vec.Vec.new Std.U32) 0#usize (by simp)
    (by have := hI.pc; simp only [alloc.vec.Vec.length, alloc.vec.Vec.new] at *; simp; omega))
  dsimp only at hb2
  subst hb2
  rw [hpst]
  simp only [Std.bind_ok, uncurry_apply_pair, ↓reduceIte, WP.spec_ok]
  have heo := hI.eoff
  have hp1 := hI.poff1
  refine ⟨_, _, rfl, ?_, ?_⟩
  · dsimp only; rw [hbufl, hpl]; simp; omega
  · dsimp only; rw [hoffl]
    have : (1#usize).val = 1 := rfl
    omega


end CedarxProofs.ProtoStrict
