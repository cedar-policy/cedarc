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
import CedarcProofs.Total.WireTypes

/-!
# Totality of the links section writer

`encode_uid`, `encode_uids`, `encode_link`, `encode_link_rows` and `encode_links` (`wire.rs`):
when `Wire.encodeLinks` returns bytes of at most `Usize.max` bytes, `encode_links` returns
`ok (.Ok _)` on a related set. The names end in `_wtot` to keep them apart from the totality of
the digest rows, which uses `encode_uid` as well.
-/
open Aeneas Aeneas.Std Result
open Cedarx Cedarx.Packed
open Cedar.Spec (EntityUID)
namespace CedarcProofs

theorem uidStep_grows_art : Grows uidStep := by
  intro b u y h
  simp only [uidStep] at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_ex h
  have := wire_str_grows _ _ _ hy1
  have := wire_str_grows _ _ _ h
  omega

theorem encode_uid_wtot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {u : cedarc_kernel.types.Uid} {u' : EntityUID} (hu : RUid u u') {y : ByteArray}
    (h : uidStep b' u' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.encode_uid b u = ok (.Ok r) := by
  simp only [uidStep] at h
  obtain ⟨y1, hy1, h2⟩ := bind_ok_ex h
  have s1 := wire_str_size hy1
  have g2 := wire_str_grows _ _ _ h2
  obtain ⟨v, hv⟩ := enc_name_total hu.1 (by omega)
  obtain ⟨r1, hr1⟩ := wire_str_total hb (enc_name_rel hu.1 hv) hy1 (by omega)
  obtain ⟨_, he1, hr1'⟩ := str_wrel hb (enc_name_rel hu.1 hv) hr1
  rw [hy1] at he1
  simp only [Except.ok.injEq] at he1; subst he1
  obtain ⟨r2, hr2⟩ := wire_str_total hr1' hu.2 h2 hy
  refine ⟨r2, ?_⟩
  unfold cedarc_kernel.wire.encode_uid
  simp only [hv, hr1, hr2, Std.bind_ok, deref_bind]

theorem encode_uids_wtot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {us : alloc.vec.Vec cedarc_kernel.types.Uid} {us' : List EntityUID}
    (hu : List.Forall₂ RUid us.val us') {y : ByteArray}
    (h : foldE uidStep b' us' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.encode_uids b us = ok (.Ok r) := by
  have := loop_total hu uidStep uidStep_grows_art core.result.Result.Ok
    (fun b i => cedarc_kernel.wire.encode_uids_loop us b i) (by
      intro b i b' hi y z hb hy hz hzs
      rw [cedarc_kernel.wire.encode_uids_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len us := by rw [usize_lt_len]; exact hi
      rw [ite_eq_left hlt, index_ok _ _ hi, Std.bind_ok]
      obtain ⟨r1, hr1⟩ := encode_uid_wtot hb hy hz hzs
      obtain ⟨_, he, hr⟩ := encode_uid_wrel hb hy hr1
      rw [hz] at he
      simp only [Except.ok.injEq] at he; subst he
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le us; omega)
      refine ⟨r1, i1, hr, ei1, ?_⟩
      simp only [hr1, hi1, Std.bind_ok])
    (by
      intro b i hi
      rw [cedarc_kernel.wire.encode_uids_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len us := by rw [usize_lt_len]; omega
      simp only [this, ↓reduceIte]) b 0#usize b' y hb (by simp) (by simpa using h) hy
  obtain ⟨r, hr, -⟩ := this
  exact ⟨r, by unfold cedarc_kernel.wire.encode_uids; exact hr⟩

theorem linkStep_grows_art : Grows linkStep := by
  intro b l y h
  simp only [linkStep] at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_ex h
  obtain ⟨y2, hy2, h⟩ := bind_ok_ex h
  have := wire_str_grows _ _ _ hy1
  have := wire_u32_grows _ _ _ hy2
  have := foldE_grows_art uidStep_grows_art _ _ _ h
  omega

theorem encode_link_wtot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {l : cedarc_kernel.bytecode.PLink} {l' : PLink} (hl : RPLink l l') {y : ByteArray}
    (h : linkStep b' l' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.encode_link b l = ok (.Ok r) := by
  obtain ⟨h1, h2, h3⟩ := hl
  simp only [linkStep] at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_ex h
  obtain ⟨y2, hy2, h⟩ := bind_ok_ex h
  have g1 := wire_str_grows _ _ _ hy1
  have g2 := wire_u32_grows _ _ _ hy2
  have g3 := foldE_grows_art uidStep_grows_art _ _ _ h
  obtain ⟨r1, hr1⟩ := wire_str_total hb h1 hy1 (by omega)
  obtain ⟨_, he1, hr1'⟩ := str_wrel hb h1 hr1
  rw [hy1] at he1
  simp only [Except.ok.injEq] at he1; subst he1
  obtain ⟨r2, hr2⟩ := wire_u32_total hr1' (n := l.tpl) (by rw [h2]; exact hy2) (by omega)
  obtain ⟨_, he2, hr2'⟩ := u32_wrel hr1' h2 hr2
  rw [hy2] at he2
  simp only [Except.ok.injEq] at he2; subst he2
  obtain ⟨r3, hr3⟩ := encode_uids_wtot hr2' h3 h hy
  refine ⟨r3, ?_⟩
  unfold cedarc_kernel.wire.encode_link
  simp only [hr1, hr2, hr3, Std.bind_ok]

theorem encode_link_rows_wtot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ls : alloc.vec.Vec cedarc_kernel.bytecode.PLink} {ls' : List PLink}
    (hl : List.Forall₂ RPLink ls.val ls') {y : ByteArray}
    (h : foldE linkStep b' ls' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.encode_link_rows b ls = ok (.Ok r) := by
  have := loop_total hl linkStep linkStep_grows_art core.result.Result.Ok
    (fun b i => cedarc_kernel.wire.encode_link_rows_loop ls b i) (by
      intro b i b' hi y z hb hy hz hzs
      rw [cedarc_kernel.wire.encode_link_rows_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len ls := by rw [usize_lt_len]; exact hi
      rw [ite_eq_left hlt, index_ok _ _ hi, Std.bind_ok]
      obtain ⟨r1, hr1⟩ := encode_link_wtot hb hy hz hzs
      obtain ⟨_, he, hr⟩ := encode_link_wrel hb hy hr1
      rw [hz] at he
      simp only [Except.ok.injEq] at he; subst he
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le ls; omega)
      refine ⟨r1, i1, hr, ei1, ?_⟩
      simp only [hr1, hi1, Std.bind_ok])
    (by
      intro b i hi
      rw [cedarc_kernel.wire.encode_link_rows_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len ls := by rw [usize_lt_len]; omega
      simp only [this, ↓reduceIte]) b 0#usize b' y hb (by simp) (by simpa using h) hy
  obtain ⟨r, hr, -⟩ := this
  exact ⟨r, by unfold cedarc_kernel.wire.encode_link_rows; exact hr⟩

theorem encodeProg_grows (b : ByteArray) (p : PProg) (y : ByteArray)
    (h : Wire.encodeProg b p = .ok y) : b.size ≤ y.size := by
  unfold Wire.encodeProg at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  have := wire_u32_grows _ _ _ hv
  have := encodeProgram_grows _ _ _ _ h
  omega

theorem linksTail_grows (cps : PCompiledPolicySet) (b y : ByteArray)
    (h : linksTail cps b = .ok y) : b.size ≤ y.size := by
  unfold linksTail at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h; omega
  · exact encodeProg_grows _ _ _ h
  · simp at h

theorem encode_links_wtot {cps : cedarc_kernel.bytecode.PCompiledPolicySet}
    {cps' : PCompiledPolicySet} (hc : RPCompiledPolicySet cps cps') {y : ByteArray}
    (h : Wire.encodeLinks cps' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.encode_links cps = ok (.Ok r) := by
  obtain ⟨hk, -, -, ht, hl, hf, hd⟩ := hc
  have hd' : cps'.linksDigest.size = Wire.hashSize := by
    by_contra hne
    unfold Wire.encodeLinks at h
    simp [hne, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  rw [encodeLinks_eq cps' hd'] at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_ex h
  obtain ⟨y2, hy2, h⟩ := bind_ok_ex h
  obtain ⟨y3, hy3, h⟩ := bind_ok_ex h
  obtain ⟨y4, hy4, h⟩ := bind_ok_ex h
  have g1 := wire_u32_grows _ _ _ hy1
  have g2 := foldE_grows_art tplStep_grows _ _ _ hy2
  have g3 := wire_u32_grows _ _ _ hy3
  have g4 := foldE_grows_art linkStep_grows_art _ _ _ hy4
  have g5 := linksTail_grows _ _ _ h
  have hl1 : (alloc.vec.Vec.len cps.templates).val = cps'.templates.length := by
    simp [alloc.vec.Vec.len, ht.length_eq]
  have hl2 : (alloc.vec.Vec.len cps.links).val = cps'.links.length := by
    simp [alloc.vec.Vec.len, hl.length_eq]
  have hdl : (alloc.vec.Vec.len cps.links_digest).val = cps'.linksDigest.size := by
    rw [rbytes_size hd]; simp [alloc.vec.Vec.len]
  have hne : ¬ (alloc.vec.Vec.len cps.links_digest != cedarc_kernel.wire.HASH_SIZE) = true := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not]
    apply UScalar.eq_of_val_eq
    rw [hdl, hd']
    simp [Wire.hashSize, cedarc_kernel.wire.HASH_SIZE]
  have hb0 : RBytes (alloc.vec.Vec.new Std.U8) ByteArray.empty := by simp [RBytes, alloc.vec.Vec.new]
  have hs0 := rbytes_size hd
  obtain ⟨b, hbk, -⟩ := spec_ok_exists (push_bytes_spec (alloc.vec.Vec.new Std.U8) cps.links_digest (by
    simp [alloc.vec.Vec.new]))
  have e0 : RBytes b (pushBytes ByteArray.empty cps'.linksDigest) :=
    rbytes_push_bytes hb0 hd hbk
  obtain ⟨r1, hr1⟩ := wire_u32_total e0 (n := alloc.vec.Vec.len cps.templates) (by rw [hl1]; exact hy1) (by omega)
  obtain ⟨_, he1, e1⟩ := u32_wrel e0 hl1 hr1
  rw [hy1] at he1
  simp only [Except.ok.injEq] at he1; subst he1
  obtain ⟨r2, hr2⟩ := encode_templates_total e1 ht hy2 (by omega)
  obtain ⟨_, he2, e2⟩ := encode_templates_wrel e1 ht hr2
  rw [hy2] at he2
  simp only [Except.ok.injEq] at he2; subst he2
  obtain ⟨r3, hr3⟩ := wire_u32_total e2 (n := alloc.vec.Vec.len cps.links) (by rw [hl2]; exact hy3) (by omega)
  obtain ⟨_, he3, e3⟩ := u32_wrel e2 hl2 hr3
  rw [hy3] at he3
  simp only [Except.ok.injEq] at he3; subst he3
  obtain ⟨r4, hr4⟩ := encode_link_rows_wtot e3 hl hy4 (by omega)
  obtain ⟨_, he4, e4⟩ := encode_link_rows_wrel e3 hl hr4
  rw [hy4] at he4
  simp only [Except.ok.injEq] at he4; subst he4
  unfold cedarc_kernel.wire.encode_links
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  simp only [hbk, hr1, hr2, hr3, hr4, Std.bind_ok]
  cases hkk : cps.kind with
  | Full => exact ⟨r4, rfl⟩
  | Decision =>
    have hk' : cps'.kind = Kind.decision := by rw [← hk, hkk]; rfl
    generalize hF : cps.forbids = F at hf
    cases F with
    | none =>
      exfalso
      cases hF' : cps'.forbids with
      | none => simp [linksTail, hk', hF'] at h
      | some f' => rw [hF'] at hf; simp [ROpt] at hf
    | some f =>
      cases hF' : cps'.forbids with
      | none => rw [hF'] at hf; simp [ROpt] at hf
      | some f' =>
        rw [hF'] at hf
        have h' : Wire.encodeProg y4 f' = .ok y := by
          simpa [linksTail, hk', hF'] using h
        obtain ⟨r5, hr5⟩ := encode_prog_total e4 hf h' hy
        exact ⟨r5, hr5⟩

end CedarcProofs
