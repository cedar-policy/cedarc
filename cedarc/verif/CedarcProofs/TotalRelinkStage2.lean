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

import CedarcProofs.TotalRelinkStage1

/-!
# Totality of the second stage of `compileRelink`

The converse of `Wire.lean` and `RelinkCheck.lean` for the writers of the second stage:
`encode_policies`, `sections_body`, `encode_sections`, `encode_metadata`, `with_section`,
`enc_raw_template(s)`, `encode_link(_rows)`, `encode_raw_links`, `encode_header`,
`relink_header`.
-/
open Aeneas Aeneas.Std Result
open CommonProofs (usub_ok uadd_ok)
open Cedarx.Packed
open Cedarc Cedarc.Read Cedarc.Proof Cedarc.Schema
open cedarc_kernel

namespace CedarcProofs

theorem effect_code_ex (e : types.Effect) : ∃ c, wire.effect_code e = ok c := by
  unfold wire.effect_code; cases e <;> exact ⟨_, rfl⟩

theorem kind_code_ex (k : bytecode.Kind) : ∃ c, wire.kind_code k = ok c := by
  unfold wire.kind_code; cases k <;> exact ⟨_, rfl⟩

theorem slot_test_code_ex (t : bytecode.SlotTest) : ∃ c, wire.slot_test_code t = ok c := by
  unfold wire.slot_test_code; cases t <;> exact ⟨_, rfl⟩

theorem foldE_len_le {β : Type} (f : ByteArray → β → Except String ByteArray)
    (hf : ∀ b y z, f b y = .ok z → b.size + 1 ≤ z.size) :
    ∀ (l : List β) b z, foldE f b l = .ok z → b.size + l.length ≤ z.size := by
  intro l
  induction l with
  | nil => intro b z h; simp only [foldE, Except.ok.injEq] at h; subst h; simp
  | cons y ys ih =>
    intro b z h
    simp only [foldE] at h
    cases hy : f b y with
    | error e => rw [hy] at h; simp [Except.bind] at h
    | ok b1 =>
      rw [hy] at h
      have := hf b y b1 hy
      have := ih b1 z h
      simp only [List.length_cons]; omega

theorem foldE_mem_le {β : Type} (f : ByteArray → β → Except String ByteArray) (g : β → Nat)
    (hf : ∀ b y z, f b y = .ok z → b.size + g y ≤ z.size) (hg : Grows f) :
    ∀ (l : List β) b z, foldE f b l = .ok z → ∀ y ∈ l, g y ≤ z.size := by
  intro l
  induction l with
  | nil => intro b z h y hy; cases hy
  | cons x xs ih =>
    intro b z h y hy
    simp only [foldE] at h
    cases hx : f b x with
    | error e => rw [hx] at h; simp [Except.bind] at h
    | ok b1 =>
      rw [hx] at h
      cases hy with
      | head =>
        have := hf b x b1 hx
        have := foldE_grows f hg xs b1 z h
        omega
      | tail _ hy => exact ih b1 z h y hy

theorem polStep_ge : ∀ b x z, polStep b x = .ok z → b.size + 1 ≤ z.size := by
  intro b x z h
  simp only [polStep] at h
  cases h1 : (wire% str) b x.1 with
  | error e => rw [h1] at h; simp [Except.bind] at h
  | ok y =>
    rw [h1] at h
    simp only [Except.bind, Except.ok.injEq] at h
    subst h
    have := str_grows _ _ _ h1
    simp [size_pushU8]; omega

theorem polStep_grows : Grows polStep := fun b x z h => by have := polStep_ge b x z h; omega

theorem secStep_ge : ∀ b x z, secStep b x = .ok z → b.size + x.2.size ≤ z.size := by
  intro b x z h
  simp only [secStep] at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h
    simp [size_pushBytes, size_pushU32]; omega
  · simp at h

theorem secStep_grows : Grows secStep := fun b x z h => by have := secStep_ge b x z h; omega

theorem encode_policies_total_w {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ps : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Effect)} {ps' : List (Cedar.Spec.PolicyID × Cedar.Spec.Effect)}
    (hp : List.Forall₂ RHeader ps.val ps') {y : ByteArray} (h : foldE polStep b' ps' = .ok y)
    (hy : y.size ≤ Usize.max) :
    ∃ r, wire.encode_policies b ps = ok (.Ok r) ∧ RBytes r y := by
  have := loop_tot hp polStep polStep_grows (fun b i => wire.encode_policies_loop ps b i) (by
      intro b i hi
      rw [wire.encode_policies_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; omega
      simp [this]) (by
      intro b b' i hi y z hb hy hz hzs
      obtain ⟨⟨v, e⟩, hxe⟩ : ∃ x, ps.val[i.val] = x := ⟨_, rfl⟩
      rw [hxe] at hy
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨y1, y2⟩ := y
      simp only [polStep] at hz
      cases hz1 : (wire% str) b' y1 with
      | error e => rw [hz1] at hz; simp [Except.bind] at hz
      | ok z1 =>
        rw [hz1] at hz
        simp only [Except.bind, Except.ok.injEq] at hz
        subst hz
        have hzs' := hzs
        rw [size_pushU8] at hzs'
        obtain ⟨r1, hr1, e1⟩ := str_total_w hb hy1 hz1 (by omega)
        obtain ⟨c, hc⟩ := effect_code_ex e
        rw [rbytes_size e1] at hzs'
        obtain ⟨r2, hr2, -⟩ := spec_ok_exists (push_u8_spec r1 c (by omega))
        have e2 : RBytes r2 (pushU8 z1 ((wire% effectCode) y2)) := by
          have := push_u8_lit e1 hr2 _ (effect_code_rel hc)
          have hy2' : absEffect e = y2 := hy2
          rw [← hy2']; exact this
        obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le ps; omega)
        refine ⟨r2, i1, e2, ei1, fun r hr => ?_⟩
        have hi' : i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; exact hi
        have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) ps i = ok (v, e) := by
          rw [index_ok ps i hi]; exact congrArg ok hxe
        rw [wire.encode_policies_loop.eq_1]
        simp only [hi', ↓reduceIte, hidx, Std.bind_ok, Std.uncurry_apply_pair, hr1, hc, hr2, hi1, hr])
    ps.val.length b b' 0#usize y (by simp) hb (by simpa using h) hy
  obtain ⟨r, hr, e⟩ := this
  exact ⟨r, hr, e⟩

theorem sections_body_total_w {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)} {ss' : List (UInt32 × ByteArray)}
    (hs : List.Forall₂ RSection ss.val ss') {y : ByteArray} (h : foldE secStep b' ss' = .ok y)
    (hy : y.size ≤ Usize.max) :
    ∃ r, wire.sections_body b ss = ok (.Ok r) ∧ RBytes r y := by
  have := loop_tot hs secStep secStep_grows (fun b i => wire.sections_body_loop ss b i) (by
      intro b i hi
      rw [wire.sections_body_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len ss := by rw [usize_lt_len]; omega
      simp [this]) (by
      intro b b' i hi y z hb hy hz hzs
      obtain ⟨⟨x1, v⟩, hxe⟩ : ∃ x, ss.val[i.val] = x := ⟨_, rfl⟩
      rw [hxe] at hy
      obtain ⟨hy1, hy2⟩ := hy
      have hy1' : x1.bv = y.1.toBitVec := hy1
      have hy2' : RBytes v y.2 := hy2
      simp only [secStep] at hz
      split at hz
      swap
      · simp at hz
      rename_i hlt
      simp only [Except.ok.injEq] at hz
      subst hz
      have hsz : y.2.size = v.val.length := rbytes_size hy2'
      have hlv : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
      have hle : alloc.vec.Vec.len v ≤ 4294967295#usize := by
        rw [UScalar.le_equiv, hlv]; simp; omega
      rw [size_pushBytes, size_pushU32, size_pushU32, rbytes_size hb, hsz] at hzs
      obtain ⟨v1, hv1, ev1⟩ := spec_ok_exists (push_u32_spec b x1 (by omega))
      obtain ⟨v2, hv2, ev2⟩ := spec_ok_exists (push_u32_spec v1 (UScalar.cast .U32 (alloc.vec.Vec.len v))
        (by omega))
      obtain ⟨v3, hv3, ev3⟩ := spec_ok_exists (push_bytes_spec v2 v (by omega))
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le ss; omega)
      have e3 := rbytes_push_bytes (rbytes_push_u32 (rbytes_push_u32 hb hv1 _ hy1'.symm) hv2 _
        (cast32_toBitVec (alloc.vec.Vec.len v) y.2.size (by rw [hlv, hsz]))) hy2' hv3
      refine ⟨v3, i1, e3, ei1, fun r hr => ?_⟩
      have hi' : i < alloc.vec.Vec.len ss := by rw [usize_lt_len]; exact hi
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) ss i = ok (x1, v) := by
        rw [index_ok ss i hi]; exact congrArg ok hxe
      rw [wire.sections_body_loop.eq_1]
      simp only [hi', ↓reduceIte, hidx, Std.bind_ok, Std.uncurry_apply_pair, hle, hv1, lift, hv2, hv3,
        hi1, hr])
    ss.val.length b b' 0#usize y (by simp) hb (by simpa using h) hy
  obtain ⟨r, hr, e⟩ := this
  exact ⟨r, hr, e⟩

theorem encode_sections_total_w {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)} {ss' : List (UInt32 × ByteArray)}
    (hs : List.Forall₂ RSection ss.val ss') {y : ByteArray} (h : Wire.encodeSections b' ss' = .ok y)
    (hy : y.size ≤ Usize.max) :
    ∃ r, wire.encode_sections b ss = ok (.Ok r) ∧ RBytes r y := by
  unfold Wire.encodeSections at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  rw [sectionsBody_eq] at h
  have hg := foldE_grows secStep secStep_grows _ _ _ h
  have hlen : (alloc.vec.Vec.len ss).val = ss'.length := by simp [alloc.vec.Vec.len, hs.length_eq]
  obtain ⟨r1, hr1, e1⟩ := u32_total_w hb hlen hv (by omega)
  obtain ⟨r2, hr2, e2⟩ := sections_body_total_w e1 hs h hy
  refine ⟨r2, ?_, e2⟩
  unfold wire.encode_sections
  simp only [hr1, Std.bind_ok]
  exact hr2

theorem encode_metadata_total_w {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {md : bytecode.Metadata} {md' : Wire.Metadata} (hm : RMetadata md md') {y : ByteArray}
    (h : Wire.encodeMetadata b' md' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, wire.encode_metadata b md = ok (.Ok r) ∧ RBytes r y := by
  obtain ⟨hh, hs, hp, hsec⟩ := hm
  unfold Wire.encodeMetadata at h
  split at h
  swap
  · simp at h
  rename_i hc
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  have g1 := str_grows _ _ _ hv
  have g2 : v.size ≤ y.size := by
    unfold Wire.encodeSections at h
    obtain ⟨w, hw, h2⟩ := bind_ok_ex h
    rw [sectionsBody_eq] at h2
    have := u32_grows _ _ _ hw
    have := foldE_grows secStep secStep_grows _ _ _ h2
    omega
  have hsz := str_size_ge hv
  have hhl : md.hash.val.length = Wire.hashSize := by rw [← rbytes_size hh]; exact hc1
  have hsl : md.schema_id.val.length = Wire.hashSize := by rw [← rbytes_size hs]; exact hc2
  have hh32 : alloc.vec.Vec.len md.hash = wire.HASH_SIZE := by
    apply UScalar.eq_of_val_eq
    simp [alloc.vec.Vec.len, cedarc_kernel.wire.HASH_SIZE, hhl, Wire.hashSize]
  have hs32 : alloc.vec.Vec.len md.schema_id = wire.HASH_SIZE := by
    apply UScalar.eq_of_val_eq
    simp [alloc.vec.Vec.len, cedarc_kernel.wire.HASH_SIZE, hsl, Wire.hashSize]
  have hv32 : (wire.VERSION).bv = Wire.version.toBitVec := by
    simp [cedarc_kernel.wire.VERSION, Wire.version]
  have hvs : v.size = (pushBytes (pushBytes (pushU32 b' Wire.version) md'.hash) md'.schemaId).size
      + 4 + md'.payload.toUTF8.size := by
    wire_unfold_at str at hv
    obtain ⟨w, hw, hv2⟩ := bind_ok_ex hv
    simp only [Except.ok.injEq] at hv2; subst hv2
    wire_unfold_at u32 at hw
    split at hw
    · simp only [Except.ok.injEq] at hw; subst hw; simp [size_pushBytes, size_pushU32]
    · simp at hw
  rw [size_pushBytes, size_pushBytes, size_pushU32] at hvs
  have hb' := rbytes_size hb
  have hv4 : (Wire.version.toNat = 1) := by simp [Wire.version]
  obtain ⟨v1, hv1, ev1⟩ := spec_ok_exists (push_u32_spec b wire.VERSION (by omega))
  obtain ⟨v2, hv2, ev2⟩ := spec_ok_exists (push_bytes_spec v1 md.hash (by omega))
  obtain ⟨b1, hb1, eb1⟩ := spec_ok_exists (push_bytes_spec v2 md.schema_id (by omega))
  have e3 := rbytes_push_bytes (rbytes_push_bytes (rbytes_push_u32 hb hv1 Wire.version hv32.symm) hh hv2) hs hb1
  obtain ⟨r1, hr1, e4⟩ := str_total_w e3 hp hv (by omega)
  obtain ⟨r2, hr2, e5⟩ := encode_sections_total_w e4 hsec h hy
  refine ⟨r2, ?_, e5⟩
  unfold wire.encode_metadata
  simp only [hh32, hs32, ↓reduceIte, hv1, hv2, hb1, hr1, Std.bind_ok]
  exact hr2

theorem str_eq_size {b : ByteArray} {s : String} {y : ByteArray} (h : (wire% str) b s = .ok y) :
    y.size = b.size + 4 + s.toUTF8.size := by
  wire_unfold_at str at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  simp only [Except.ok.injEq] at h; subst h
  wire_unfold_at u32 at hv
  split at hv
  · simp only [Except.ok.injEq] at hv; subst hv
    simp [size_pushBytes, size_pushU32]
  · simp at hv

theorem encRawTemplate_ge : ∀ b t z, (rl% encRawTemplate) b t = .ok z → b.size + t.block.size + 8 ≤ z.size := by
  intro b t z h
  rl_unfold_at encRawTemplate at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  have g1 := str_eq_size hv
  obtain ⟨w, hw, h⟩ := bind_ok_ex h
  simp only [Except.ok.injEq] at h; subst h
  wire_unfold_at u32 at hw
  split at hw
  · simp only [Except.ok.injEq] at hw; subst hw
    simp [size_pushBytes, size_pushU32, size_pushU8]; omega
  · simp at hw

theorem encRawTemplate_grows : Grows (rl% encRawTemplate) :=
  fun b t z h => by have := encRawTemplate_ge b t z h; omega

theorem enc_raw_template_total_w {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {t : relink.RawTemplate} {t' : RawTemplate} (ht : RRawTemplate t t') {z : ByteArray}
    (h : (rl% encRawTemplate) b' t' = .ok z) (hz : z.size ≤ Usize.max) :
    ∃ r, relink.enc_raw_template b t = ok (.Ok r) ∧ RBytes r z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht
  have hge := encRawTemplate_ge b' t' z h
  rl_unfold_at encRawTemplate at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  have g1 := str_eq_size hv
  obtain ⟨w, hw, h⟩ := bind_ok_ex h
  simp only [Except.ok.injEq] at h; subst h
  have hw' := hw
  wire_unfold_at u32 at hw'
  split at hw'
  swap
  · simp at hw'
  rename_i hlt
  simp only [Except.ok.injEq] at hw'
  have hwsz : w.size = v.size + 3 + 4 := by rw [← hw']; simp [size_pushU32, size_pushU8]
  have hzsz : (pushBytes w t'.block).size = w.size + t'.block.size := size_pushBytes _ _
  obtain ⟨r1, hr1, e1⟩ := str_total_w hb h1 hv (by omega)
  obtain ⟨c1, hc1⟩ := effect_code_ex t.effect
  obtain ⟨c2, hc2⟩ := slot_test_code_ex t.ptest
  obtain ⟨c3, hc3⟩ := slot_test_code_ex t.rtest
  have hr1s := rbytes_size e1
  obtain ⟨r2, hr2, er2⟩ := spec_ok_exists (push_u8_spec r1 c1 (by omega))
  obtain ⟨r3, hr3, er3⟩ := spec_ok_exists (push_u8_spec r2 c2 (by omega))
  obtain ⟨r4, hr4, er4⟩ := spec_ok_exists (push_u8_spec r3 c3 (by omega))
  have ec1 : toU8 c1 = (wire% effectCode) t'.effect := by rw [← h2]; exact effect_code_rel hc1
  have ec2 : toU8 c2 = Wire.slotTestCode t'.ptest := by rw [← h3]; exact slot_test_code_rel hc2
  have ec3 : toU8 c3 = Wire.slotTestCode t'.rtest := by rw [← h4]; exact slot_test_code_rel hc3
  have e4 := push_u8_lit (push_u8_lit (push_u8_lit e1 hr2 _ ec1) hr3 _ ec2) hr4 _ ec3
  have hbl : (alloc.vec.Vec.len t.block).val = t'.block.size := by
    rw [rbytes_size h5]; simp [alloc.vec.Vec.len]
  obtain ⟨r5, hr5, e5⟩ := u32_total_w e4 hbl hw (by omega)
  have hr5s := rbytes_size e5
  obtain ⟨r6, hr6, er6⟩ := spec_ok_exists (push_bytes_spec r5 t.block (by
    have := rbytes_size h5; omega))
  refine ⟨r6, ?_, rbytes_push_bytes e5 h5 hr6⟩
  unfold relink.enc_raw_template
  simp only [hr1, Std.bind_ok, hc1, hr2, hc2, hr3, hc3, hr4, hr5, hr6]

theorem linkStep_ge : ∀ b l z, linkStep b l = .ok z → b.size + 8 ≤ z.size := by
  intro b l z h
  simp only [linkStep] at h
  cases h1 : (wire% str) b l.id with
  | error e => rw [h1] at h; simp [Except.bind] at h
  | ok z1 =>
    rw [h1] at h; simp only [Except.bind] at h
    cases h2 : (wire% u32) z1 l.tpl with
    | error e => rw [h2] at h; simp [Except.bind] at h
    | ok z2 =>
      rw [h2] at h; simp only [Except.bind] at h
      have := str_eq_size h1
      have g3 := foldE_grows uidStep uidStep_grows _ _ _ h
      wire_unfold_at u32 at h2
      split at h2
      · simp only [Except.ok.injEq] at h2; subst h2; simp [size_pushU32] at g3; omega
      · simp at h2

theorem linkStep_grows : Grows linkStep := fun b l z h => by have := linkStep_ge b l z h; omega

theorem encode_link_total_w {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {l : bytecode.PLink} {l' : PLink} (hl : RPLink l l') {z : ByteArray} (h : linkStep b' l' = .ok z)
    (hz : z.size ≤ Usize.max) : ∃ r, wire.encode_link b l = ok (.Ok r) ∧ RBytes r z := by
  obtain ⟨h1, h2, h3⟩ := hl
  simp only [linkStep] at h
  cases e1 : (wire% str) b' l'.id with
  | error e => rw [e1] at h; simp [Except.bind] at h
  | ok z1 =>
    rw [e1] at h; simp only [Except.bind] at h
    cases e2 : (wire% u32) z1 l'.tpl with
    | error e => rw [e2] at h; simp [Except.bind] at h
    | ok z2 =>
      rw [e2] at h; simp only [Except.bind] at h
      have g1 := str_grows _ _ _ e1
      have g2 := u32_grows _ _ _ e2
      have g3 := foldE_grows uidStep uidStep_grows _ _ _ h
      obtain ⟨r1, hr1, c1⟩ := str_total_w hb h1 e1 (by omega)
      obtain ⟨r2, hr2, c2⟩ := u32_total_w c1 h2 e2 (by omega)
      obtain ⟨r3, hr3, c3⟩ := encode_uids_total_w c2 h3 h hz
      refine ⟨r3, ?_, c3⟩
      unfold wire.encode_link
      simp only [hr1, hr2, Std.bind_ok]
      exact hr3

theorem encode_link_rows_total_w {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ls : alloc.vec.Vec bytecode.PLink} {ls' : List PLink} (hl : List.Forall₂ RPLink ls.val ls')
    {z : ByteArray} (h : foldE linkStep b' ls' = .ok z) (hz : z.size ≤ Usize.max) :
    ∃ r, wire.encode_link_rows b ls = ok (.Ok r) ∧ RBytes r z := by
  have := loop_tot hl linkStep linkStep_grows (fun b i => wire.encode_link_rows_loop ls b i) (by
      intro b i hi
      rw [wire.encode_link_rows_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len ls := by rw [usize_lt_len]; omega
      simp [this]) (by
      intro b b' i hi y z hb hy hz hzs
      obtain ⟨r1, hr1, e1⟩ := encode_link_total_w hb hy hz hzs
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le ls; omega)
      refine ⟨r1, i1, e1, ei1, fun r hr => ?_⟩
      have hi' : i < alloc.vec.Vec.len ls := by rw [usize_lt_len]; exact hi
      rw [wire.encode_link_rows_loop.eq_1]
      simp only [hi', ↓reduceIte, index_ok ls i hi, Std.bind_ok, hr1, hi1, hr])
    ls.val.length b b' 0#usize z (by simp) hb (by simpa using h) hz
  obtain ⟨r, hr, e⟩ := this
  exact ⟨r, hr, e⟩

theorem enc_raw_templates_total_w {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ts : alloc.vec.Vec relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts') {z : ByteArray}
    (h : foldE (rl% encRawTemplate) b' ts' = .ok z) (hz : z.size ≤ Usize.max) :
    ∃ r, relink.enc_raw_templates b ts = ok (.Ok r) ∧ RBytes r z := by
  have := loop_tot ht (rl% encRawTemplate) encRawTemplate_grows
    (fun b i => relink.enc_raw_templates_loop ts b i) (by
      intro b i hi
      rw [relink.enc_raw_templates_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len ts := by rw [usize_lt_len]; omega
      simp [this]) (by
      intro b b' i hi y z hb hy hz hzs
      obtain ⟨r1, hr1, e1⟩ := enc_raw_template_total_w hb hy hz hzs
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le ts; omega)
      refine ⟨r1, i1, e1, ei1, fun r hr => ?_⟩
      have hi' : i < alloc.vec.Vec.len ts := by rw [usize_lt_len]; exact hi
      rw [relink.enc_raw_templates_loop.eq_1]
      simp only [hi', ↓reduceIte, index_ok ts i hi, Std.bind_ok, hr1, hi1, hr])
    ts.val.length b b' 0#usize z (by simp) hb (by simpa using h) hz
  obtain ⟨r, hr, e⟩ := this
  exact ⟨r, hr, e⟩

theorem encode_raw_links_total_w {d f : alloc.vec.Vec Std.U8} {d' f' : ByteArray}
    (hd : RBytes d d') {ts : alloc.vec.Vec relink.RawTemplate} {tl : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val tl) {rows : alloc.vec.Vec bytecode.PLink} {rl : List PLink}
    (hr : List.Forall₂ RPLink rows.val rl) (hf : RBytes f f') {z : ByteArray}
    (h : (rl% encodeRawLinks) d' tl rl f' = .ok z) (hz : z.size ≤ Usize.max) :
    ∃ r, relink.encode_raw_links d ts rows f = ok (.Ok r) ∧ RBytes r z := by
  rl_unfold_at encodeRawLinks at h
  split at h
  · exfalso
    revert h
    simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
  rename_i hsz
  have hsz' : d'.size = Wire.hashSize := by simpa using hsz
  obtain ⟨b1, hb1, h⟩ := bind_ok_ex h
  obtain ⟨b2, hb2, h⟩ := bind_ok_ex h
  obtain ⟨b3, hb3, h⟩ := bind_ok_ex h
  obtain ⟨b4, hb4, h⟩ := bind_ok_ex h
  simp only [Except.ok.injEq] at h; subst h
  rw [foldlM_foldE] at hb2
  have hb4' : foldE linkStep b3 rl = .ok b4 := by
    rw [← foldlM_foldE]
    rw [show (rl% encRow) = linkStep from funext fun b => funext fun l => encRow_eq b l] at hb4
    exact hb4
  have g1 := u32_grows _ _ _ hb1
  have g2 := foldE_grows _ encRawTemplate_grows _ _ _ hb2
  have g3 := u32_grows _ _ _ hb3
  have g4 := foldE_grows linkStep linkStep_grows _ _ _ hb4'
  have hdsz := rbytes_size hd
  have hfsz := rbytes_size hf
  have hdl : (alloc.vec.Vec.len d) = wire.HASH_SIZE := by
    apply UScalar.eq_of_val_eq
    simp [alloc.vec.Vec.len, cedarc_kernel.wire.HASH_SIZE, ← hdsz, hsz', Wire.hashSize]
  have hmax := vec_len_le d
  have hzs' : (pushBytes b4 f').size = b4.size + f'.size := size_pushBytes _ _
  have e0 : RBytes (alloc.vec.Vec.new Std.U8) ByteArray.empty := rfl
  obtain ⟨v, hv, -⟩ := spec_ok_exists (push_bytes_spec (alloc.vec.Vec.new Std.U8) d (by simpa using hmax))
  have ev : RBytes v (pushBytes ByteArray.empty d') := rbytes_push_bytes e0 hd hv
  have hl1 : (alloc.vec.Vec.len ts).val = tl.length := by simp [alloc.vec.Vec.len, ht.length_eq]
  have hl2 : (alloc.vec.Vec.len rows).val = rl.length := by simp [alloc.vec.Vec.len, hr.length_eq]
  obtain ⟨r1, hr1, e1⟩ := u32_total_w ev hl1 hb1 (by omega)
  obtain ⟨r2, hr2, e2⟩ := enc_raw_templates_total_w e1 ht hb2 (by omega)
  obtain ⟨r3, hr3, e3⟩ := u32_total_w e2 hl2 hb3 (by omega)
  obtain ⟨r4, hr4, e4⟩ := encode_link_rows_total_w e3 hr hb4' (by omega)
  have hr4s := rbytes_size e4
  have hfs := rbytes_size hf
  obtain ⟨r5, hr5, -⟩ := spec_ok_exists (push_bytes_spec r4 f (by omega))
  refine ⟨r5, ?_, rbytes_push_bytes e4 hf hr5⟩
  unfold relink.encode_raw_links
  have hne : (alloc.vec.Vec.len d != wire.HASH_SIZE) = false := by
    rw [bne_eq_false_iff_eq]; exact hdl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hv, Std.bind_ok, hr1, hr2, hr3, hr4, hr5]

theorem encode_header_total_w {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ps : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Effect)}
    {ps' : List (Cedar.Spec.PolicyID × Cedar.Spec.Effect)} (hp : List.Forall₂ RHeader ps.val ps')
    {z : ByteArray} (h : (rl% encodeHeader) b' ps' = .ok z) (hz : z.size ≤ Usize.max) :
    ∃ r, relink.encode_header b ps = ok (.Ok r) ∧ RBytes r z := by
  rl_unfold_at encodeHeader at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_ex h
  rw [foldlM_foldE] at h
  have g1 := foldE_grows polStep polStep_grows _ _ _ h
  have hl : (alloc.vec.Vec.len ps).val = ps'.length := by simp [alloc.vec.Vec.len, hp.length_eq]
  obtain ⟨r1, hr1, e1⟩ := u32_total_w hb hl hb1 (by omega)
  obtain ⟨r2, hr2, e2⟩ := encode_policies_total_w e1 hp h hz
  refine ⟨r2, ?_, e2⟩
  unfold relink.encode_header
  simp only [hr1, Std.bind_ok]
  exact hr2

theorem encode_header_ge {b : ByteArray} {ps : List (Cedar.Spec.PolicyID × Cedar.Spec.Effect)} {z : ByteArray}
    (h : (rl% encodeHeader) b ps = .ok z) : ps.length ≤ z.size := by
  rl_unfold_at encodeHeader at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_ex h
  rw [foldlM_foldE] at h
  have := foldE_len_le polStep polStep_ge _ _ _ h
  omega

theorem relink_header_loop0_spec (ps : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Effect)) (ns : Usize)
    (out : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Effect)) (i : Usize)
    (ho : out.val.length ≤ i.val) (hon : out.val.length ≤ ns.val) (hile : i.val ≤ ps.val.length) :
    relink.relink_header_loop0 ps ns out i ⦃ r => r.val.length ≤ ns.val ∧ r.val.length ≤ ps.val.length ⦄ := by
  have hmax := vec_len_le ps
  induction hm : ps.val.length - i.val generalizing out i with
  | zero =>
    rw [relink.relink_header_loop0.eq_1]
    have : ¬ i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; omega
    simp [this]; omega
  | succ n ih =>
    have hi : i.val < ps.val.length := by omega
    have hi' : i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; exact hi
    rw [relink.relink_header_loop0.eq_1]
    simp only [hi', ↓reduceIte]
    by_cases hk : i < ns
    · have hk' : i.val < ns.val := hk
      simp only [hk, ↓reduceIte]
      obtain ⟨⟨v, e⟩, hxe⟩ : ∃ x, ps.val[i.val] = x := ⟨_, rfl⟩
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) ps i = ok (v, e) := by
        rw [index_ok ps i hi]; exact congrArg ok hxe
      obtain ⟨v1, hv1, -⟩ := spec_ok_exists (clone_bytes_spec v)
      obtain ⟨e1, he1, -⟩ : ∃ e1, clone.clone_effect e = ok e1 ∧ True := by
        unfold clone.clone_effect; cases e <;> exact ⟨_, rfl, trivial⟩
      obtain ⟨o1, ho1, eo1⟩ := push_ok out (v1, e1) (by omega)
      obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
      simp only [hidx, Std.bind_ok, Std.uncurry_apply_pair, hv1, he1, ho1, hi2]
      exact ih o1 i2 (by rw [eo1]; simp; omega) (by rw [eo1]; simp; omega) (by omega) (by omega)
    · have : ¬ i.val < ns.val := hk
      simp only [hk, ↓reduceIte]
      simp; omega

theorem relink_header_loop1_spec (ts : alloc.vec.Vec relink.RawTemplate) (rows : alloc.vec.Vec bytecode.PLink)
    (R : Nat) (hsum : R + rows.val.length ≤ Usize.max)
    (out : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Effect)) (j : Usize)
    (ho : out.val.length ≤ R + j.val) :
    relink.relink_header_loop1 ts rows out j ⦃ _ => True ⦄ := by
  have hmax := vec_len_le rows
  have hrow : ∀ r : bytecode.PLink, ∃ e, relink.row_effect ts r = ok e := row_effect_ex ts
  induction hm : rows.val.length - j.val generalizing out j with
  | zero => rw [relink.relink_header_loop1.eq_1]; tot
  | succ n ih =>
    have hj : j.val < rows.val.length := by omega
    have hj' : j < alloc.vec.Vec.len rows := by rw [usize_lt_len]; exact hj
    rw [relink.relink_header_loop1.eq_1]
    simp only [hj', ↓reduceIte, index_ok rows j hj, Std.bind_ok]
    obtain ⟨v, hv, -⟩ := spec_ok_exists (clone_bytes_spec (rows.val[j.val]'hj).id)
    obtain ⟨e, he⟩ := hrow (rows.val[j.val]'hj)
    obtain ⟨o1, ho1, eo1⟩ := push_ok out (v, e) (by omega)
    obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
    simp only [hv, he, Std.bind_ok, ho1, hj1]
    exact ih o1 j1 (by rw [eo1]; simp; omega) (by omega)

theorem relink_header_total (ps : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Effect)) (ns : Usize)
    (ts : alloc.vec.Vec relink.RawTemplate) (rows : alloc.vec.Vec bytecode.PLink)
    (hsum : min ns.val ps.val.length + rows.val.length ≤ Usize.max) :
    ∃ r, relink.relink_header ps ns ts rows = ok r := by
  unfold relink.relink_header
  obtain ⟨out, hout, ho1, ho2⟩ := spec_ok_exists (relink_header_loop0_spec ps ns (alloc.vec.Vec.new _) 0#usize
    (by simp) (by simp) (by simp))
  obtain ⟨r, hr, -⟩ := spec_ok_exists (relink_header_loop1_spec ts rows (min ns.val ps.val.length) hsum out 0#usize
    (by simp; omega))
  exact ⟨r, by simp only [hout, Std.bind_ok, hr]⟩

theorem clone_sections_loop_spec (ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8))
    (out : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)) (i : Usize) (ho : out.val.length ≤ i.val)
    (hi : i.val ≤ ss.val.length) :
    wire.clone_sections_loop ss out i ⦃ r => r.val.length = out.val.length + (ss.val.length - i.val) ⦄ := by
  have := vec_len_le ss
  induction hm : ss.val.length - i.val generalizing out i with
  | zero => rw [wire.clone_sections_loop.eq_1]; tot
  | succ n ih => rw [wire.clone_sections_loop.eq_1]; tot
attribute [step] clone_sections_loop_spec

theorem with_section_ex (md : bytecode.Metadata) (id : Std.U32) (s : alloc.vec.Vec Std.U8)
    (hs : md.sections.val.length + 1 ≤ Usize.max) : ∃ m, wire.with_section md id s = ok m := by
  unfold wire.with_section wire.clone_sections
  obtain ⟨c, hc, ec⟩ := spec_ok_exists (clone_sections_loop_spec md.sections (alloc.vec.Vec.new _) 0#usize
    (by simp) (by simp))
  obtain ⟨c1, hc1, ec1⟩ := push_ok c (id, s) (by simp at ec; omega)
  obtain ⟨v, hv, -⟩ := spec_ok_exists (clone_bytes_spec md.hash)
  obtain ⟨v1, hv1, -⟩ := spec_ok_exists (clone_bytes_spec md.schema_id)
  obtain ⟨v2, hv2, -⟩ := spec_ok_exists (clone_bytes_spec md.payload)
  exact ⟨({ hash := v, schema_id := v1, payload := v2, sections := c1 } : bytecode.Metadata), by
    simp only [hc, Std.bind_ok, hc1, hv, hv1, hv2]⟩

theorem secStep_ge8 : ∀ b x z, secStep b x = .ok z → b.size + 8 ≤ z.size := by
  intro b x z h
  simp only [secStep] at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h
    simp [size_pushBytes, size_pushU32] <;> omega
  · simp at h

theorem encodeMetadata_sections_le {b : ByteArray} {md : Wire.Metadata} {y : ByteArray}
    (h : Wire.encodeMetadata b md = .ok y) :
    md.sections.length ≤ y.size ∧ ∀ s ∈ md.sections, s.2.size ≤ y.size := by
  unfold Wire.encodeMetadata at h
  split at h
  swap
  · simp at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  unfold Wire.encodeSections at h
  obtain ⟨w, hw, h2⟩ := bind_ok_ex h
  rw [sectionsBody_eq] at h2
  exact ⟨by have := foldE_len_le secStep (fun b y z h => by have := secStep_ge8 b y z h; omega) _ _ _ h2; omega,
    foldE_mem_le secStep (fun x => x.2.size) secStep_ge secStep_grows _ _ _ h2⟩

end CedarcProofs
