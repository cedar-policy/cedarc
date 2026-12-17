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

import KernelProofs.TotalRelinkRows
import KernelProofs.WireLinks

/-!
# Totality of the writers of `wire.rs` used by `relink.rs`

The converse of `Wire.lean` and `WireLinks.lean` for `wire::u32`, `wire::str`, `encode_uid(s)`,
`digest_row` and `links_digest_input_rows`: when the Lean writer returns bytes of at most
`Usize.max` bytes, the kernel writer returns `Ok` with the same bytes. `loop_tot` is the converse
of `loop_rel` for a loop over a vector that threads a buffer through `foldE f`.
-/
open Aeneas Aeneas.Std Result
open CommonProofs (usub_ok uadd_ok)
open Cedarx.Packed
open Cedarc Cedarc.Read Cedarc.Proof Cedarc.Schema
open cedarc_kernel

namespace KernelProofs

open Lean Elab Tactic in
elab "wire_unfold_at" i:ident "at" h:ident : tactic => do
  let n := (Lean.Name.mkNum `_private.CedarxSpec.Exec.Wire 0) ++ `Cedarx.Packed.Wire ++ i.getId
  evalTactic (← `(tactic| unfold $(mkIdent n):ident at $h:ident))

theorem rbytes_of_wrel {r : alloc.vec.Vec Std.U8} {x : Except String ByteArray} {y : ByteArray}
    (h : WRel r x) (hx : x = .ok y) : RBytes r y := by
  obtain ⟨y', e, hr⟩ := h; rw [hx] at e; simp only [Except.ok.injEq] at e; subst e; exact hr

theorem foldE_grows {β : Type} (f : ByteArray → β → Except String ByteArray)
    (hf : ∀ b y z, f b y = .ok z → b.size ≤ z.size) :
    ∀ (l : List β) b z, foldE f b l = .ok z → b.size ≤ z.size := by
  intro l
  induction l with
  | nil => intro b z h; simp only [foldE, Except.ok.injEq] at h; subst h; exact Nat.le_refl _
  | cons y ys ih =>
    intro b z h
    simp only [foldE] at h
    cases hy : f b y with
    | error e => rw [hy] at h; simp [Except.bind] at h
    | ok b1 =>
      rw [hy] at h
      exact Nat.le_trans (hf b y b1 hy) (ih b1 z h)

theorem u32_grows : Grows (wire% u32) := by
  intro b n y h
  wire_unfold_at u32 at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h; simp [size_pushU32]
  · simp at h

theorem str_grows : Grows (wire% str) := by
  intro b s y h
  wire_unfold_at str at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  simp only [Except.ok.injEq] at h; subst h
  have := u32_grows _ _ _ hv
  simp [size_pushBytes]; omega

theorem u32_total_w {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') {n : Usize}
    {n' : Nat} (hn : n.val = n') {y : ByteArray} (h : (wire% u32) b' n' = .ok y)
    (hy : y.size ≤ Usize.max) : ∃ r, wire.u32 b n = ok (.Ok r) ∧ RBytes r y := by
  have hh := h
  wire_unfold_at u32 at h
  split at h
  · rename_i hlt
    simp only [Except.ok.injEq] at h; subst h
    rw [size_pushU32, rbytes_size hb] at hy
    unfold wire.u32
    have hle : n ≤ 4294967295#usize := by
      rw [UScalar.le_equiv]; simp; omega
    simp only [hle, ↓reduceIte, lift, Std.bind_ok]
    obtain ⟨v, hv, -⟩ := spec_ok_exists (push_u32_spec b (UScalar.cast .U32 n) hy)
    refine ⟨v, by rw [hv, Std.bind_ok], ?_⟩
    have := u32_wrel hb hn (r := v) (by unfold wire.u32; simp only [hle, ↓reduceIte, lift, Std.bind_ok, hv])
    rw [hh] at this
    obtain ⟨y', e, hr⟩ := this
    simp only [Except.ok.injEq] at e; subst e; exact hr
  · simp at h

theorem str_total_w {b s : alloc.vec.Vec Std.U8} {b' : ByteArray} {s' : String} (hb : RBytes b b')
    (hs : RStr s s') {y : ByteArray} (h : (wire% str) b' s' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, wire.str b s = ok (.Ok r) ∧ RBytes r y := by
  have hh := h
  wire_unfold_at str at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  simp only [Except.ok.injEq] at h; subst h
  have hsz : (alloc.vec.Vec.len s).val = s'.toUTF8.size := by
    rw [size_of_rstr hs]; simp [alloc.vec.Vec.len]
  rw [size_pushBytes] at hy
  obtain ⟨r1, hr1, e1⟩ := u32_total_w hb hsz hv (by omega)
  rw [rbytes_size e1] at hy
  have : s.val.length = s'.toUTF8.size := by rw [← hsz]; simp [alloc.vec.Vec.len]
  obtain ⟨v1, hv1, -⟩ := spec_ok_exists (push_bytes_spec r1 s (by omega))
  refine ⟨v1, by unfold wire.str; simp only [hr1, hv1, Std.bind_ok], ?_⟩
  exact rbytes_push_bytes e1 hs hv1

/-- The converse of `loop_rel`. -/
theorem loop_tot {α β : Type} {xs : alloc.vec.Vec α} {ys : List β} {R : α → β → Prop}
    (hR : List.Forall₂ R xs.val ys) (f : ByteArray → β → Except String ByteArray)
    (hg : ∀ b y z, f b y = .ok z → b.size ≤ z.size) {E : Type}
    (loop : alloc.vec.Vec Std.U8 → Usize → Std.Result (core.result.Result (alloc.vec.Vec Std.U8) E))
    (hbase : ∀ b i, xs.val.length ≤ i.val → loop b i = ok (.Ok b))
    (hstep : ∀ (b b' : _) (i : Usize), (hi : i.val < xs.val.length) → ∀ y z, RBytes b b' →
      R xs.val[i.val] y → f b' y = .ok z → z.size ≤ Usize.max →
      ∃ b1 i1, RBytes b1 z ∧ i1.val = i.val + 1 ∧
        ∀ r, loop b1 i1 = ok (.Ok r) → loop b i = ok (.Ok r)) :
    ∀ (n : Nat) b b' (i : Usize) y, xs.val.length - i.val = n → RBytes b b' →
      foldE f b' (ys.drop i.val) = .ok y → y.size ≤ Usize.max →
      ∃ r, loop b i = ok (.Ok r) ∧ RBytes r y := by
  have hlen := hR.length_eq
  intro n
  induction n with
  | zero =>
    intro b b' i y hn hb h hy
    rw [List.drop_eq_nil_of_le (by omega)] at h
    simp only [foldE, Except.ok.injEq] at h; subst h
    exact ⟨b, hbase b i (by omega), hb⟩
  | succ n ih =>
    intro b b' i y hn hb h hy
    have hi : i.val < xs.val.length := by omega
    have hyl : i.val < ys.length := by omega
    rw [List.drop_eq_getElem_cons hyl] at h
    have hr := hR.get hi hyl
    simp only [List.get_eq_getElem] at hr
    simp only [foldE] at h
    cases hz : f b' ys[i.val] with
    | error e => rw [hz] at h; simp [Except.bind] at h
    | ok z =>
      rw [hz] at h
      simp only [Except.bind] at h
      have hzy := foldE_grows f hg _ _ _ h
      obtain ⟨b1, i1, hb1, hi1, hl⟩ := hstep b b' i hi _ z hb hr hz (by omega)
      obtain ⟨r, hr', hrr⟩ := ih b1 z i1 y (by omega) hb1 (by rw [hi1]; exact h) hy
      exact ⟨r, hl r hr', hrr⟩

theorem str_size_ge {b : ByteArray} {s : String} {y : ByteArray} (h : (wire% str) b s = .ok y) :
    s.toUTF8.size ≤ y.size := by
  wire_unfold_at str at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  simp only [Except.ok.injEq] at h; subst h
  simp [size_pushBytes]

theorem uidStep_grows : Grows uidStep := by
  intro b u y h
  simp only [uidStep] at h
  cases h1 : (wire% str) b (encName u.ty) with
  | error e => rw [h1] at h; simp [Except.bind] at h
  | ok z =>
    rw [h1] at h
    simp only [Except.bind] at h
    exact Nat.le_trans (str_grows _ _ _ h1) (str_grows _ _ _ h)

theorem encode_uid_total_w {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {u : types.Uid} {u' : Cedar.Spec.EntityUID} (hu : RUid u u') {y : ByteArray} (h : uidStep b' u' = .ok y)
    (hy : y.size ≤ Usize.max) : ∃ r, wire.encode_uid b u = ok (.Ok r) ∧ RBytes r y := by
  simp only [uidStep] at h
  cases h1 : (wire% str) b' (encName u'.ty) with
  | error e => rw [h1] at h; simp [Except.bind] at h
  | ok z =>
    rw [h1] at h
    simp only [Except.bind] at h
    have hz : z.size ≤ Usize.max := Nat.le_trans (str_grows _ _ _ h) hy
    have hsz := str_size_ge h1
    obtain ⟨v, hv⟩ := enc_name_total hu.1 (by omega)
    have rv := enc_name_rel hu.1 hv
    obtain ⟨r1, hr1, e1⟩ := str_total_w hb rv h1 hz
    obtain ⟨r2, hr2, e2⟩ := str_total_w e1 hu.2 h hy
    refine ⟨r2, ?_, e2⟩
    unfold wire.encode_uid
    simp only [hv, Std.bind_ok, hr1, hr2, deref_bind]

theorem encode_uids_total_w {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {us : alloc.vec.Vec types.Uid} {us' : List Cedar.Spec.EntityUID} (hu : List.Forall₂ RUid us.val us')
    {y : ByteArray} (h : foldE uidStep b' us' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, wire.encode_uids b us = ok (.Ok r) ∧ RBytes r y := by
  have := loop_tot hu uidStep uidStep_grows (fun b i => wire.encode_uids_loop us b i) (by
      intro b i hi
      rw [wire.encode_uids_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len us := by rw [usize_lt_len]; omega
      simp [this]) (by
      intro b b' i hi y z hb hy hz hzs
      obtain ⟨r1, hr1, e1⟩ := encode_uid_total_w hb hy hz hzs
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le us; omega)
      refine ⟨r1, i1, e1, ei1, fun r hr => ?_⟩
      have hi' : i < alloc.vec.Vec.len us := by rw [usize_lt_len]; exact hi
      rw [wire.encode_uids_loop.eq_1]
      simp only [hi', ↓reduceIte, index_ok us i hi, Std.bind_ok, hr1, hi1, hr])
    us.val.length b b' 0#usize y (by simp) hb (by simpa using h) hy
  obtain ⟨r, hr, e⟩ := this
  exact ⟨r, hr, e⟩

theorem rowStep_grows : Grows rowStep := by
  intro b x y h
  obtain ⟨id, tid, uids⟩ := x
  simp only [rowStep] at h
  cases h1 : (wire% str) b id with
  | error e => rw [h1] at h; simp [Except.bind] at h
  | ok z1 =>
    rw [h1] at h; simp only [Except.bind] at h
    cases h2 : (wire% str) z1 tid with
    | error e => rw [h2] at h; simp [Except.bind] at h
    | ok z2 =>
      rw [h2] at h; simp only [Except.bind] at h
      cases h3 : (wire% u32) z2 uids.length with
      | error e => rw [h3] at h; simp [Except.bind] at h
      | ok z3 =>
        rw [h3] at h; simp only [Except.bind] at h
        have := foldE_grows uidStep uidStep_grows _ _ _ h
        have := str_grows _ _ _ h1
        have := str_grows _ _ _ h2
        have := u32_grows _ _ _ h3
        omega

theorem digest_row_total_w {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {id tid : alloc.vec.Vec Std.U8} {us : alloc.vec.Vec types.Uid}
    {x : String × String × List Cedar.Spec.EntityUID} (hx : RRow (id, tid, us) x) {y : ByteArray}
    (h : rowStep b' x = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, wire.digest_row b id tid us = ok (.Ok r) ∧ RBytes r y := by
  obtain ⟨id', tid', uids'⟩ := x
  obtain ⟨h1, h2, h3⟩ := hx
  simp only [rowStep] at h
  cases e1 : (wire% str) b' id' with
  | error e => rw [e1] at h; simp [Except.bind] at h
  | ok z1 =>
    rw [e1] at h; simp only [Except.bind] at h
    cases e2 : (wire% str) z1 tid' with
    | error e => rw [e2] at h; simp [Except.bind] at h
    | ok z2 =>
      rw [e2] at h; simp only [Except.bind] at h
      cases e3 : (wire% u32) z2 uids'.length with
      | error e => rw [e3] at h; simp [Except.bind] at h
      | ok z3 =>
        rw [e3] at h; simp only [Except.bind] at h
        have g1 := str_grows _ _ _ e1
        have g2 := str_grows _ _ _ e2
        have g3 := u32_grows _ _ _ e3
        have g4 := foldE_grows uidStep uidStep_grows _ _ _ h
        obtain ⟨r1, hr1, c1⟩ := str_total_w hb h1 e1 (by omega)
        obtain ⟨r2, hr2, c2⟩ := str_total_w c1 h2 e2 (by omega)
        have hl : (alloc.vec.Vec.len us).val = uids'.length := by
          simp [alloc.vec.Vec.len, h3.length_eq]
        obtain ⟨r3, hr3, c3⟩ := u32_total_w c2 hl e3 (by omega)
        obtain ⟨r4, hr4, c4⟩ := encode_uids_total_w c3 h3 h hy
        refine ⟨r4, ?_, c4⟩
        unfold wire.digest_row
        simp only [hr1, hr2, hr3, Std.bind_ok]
        exact hr4

theorem links_digest_input_rows_total_w
    {rows : alloc.vec.Vec (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec types.Uid)}
    {rows' : List (String × String × List Cedar.Spec.EntityUID)} (hr : List.Forall₂ RRow rows.val rows')
    {y : ByteArray} (h : (Wire.linksDigestInputRows rows') = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, wire.links_digest_input_rows rows = ok (.Ok r) ∧ RBytes r y := by
  rw [linksDigestInputRows_eq] at h
  have := loop_tot hr rowStep rowStep_grows (fun b i => wire.links_digest_input_rows_loop rows b i) (by
      intro b i hi
      rw [wire.links_digest_input_rows_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len rows := by rw [usize_lt_len]; omega
      simp [this]) (by
      intro b b' i hi y z hb hy hz hzs
      obtain ⟨⟨v, v1, v2⟩, hxe⟩ : ∃ x, rows.val[i.val] = x := ⟨_, rfl⟩
      rw [hxe] at hy
      obtain ⟨r1, hr1, e1⟩ := digest_row_total_w hb hy hz hzs
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le rows; omega)
      refine ⟨r1, i1, e1, ei1, fun r hr => ?_⟩
      have hi' : i < alloc.vec.Vec.len rows := by rw [usize_lt_len]; exact hi
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) rows i = ok (v, v1, v2) := by
        rw [index_ok rows i hi]; exact congrArg ok hxe
      rw [wire.links_digest_input_rows_loop.eq_1]
      simp only [hi', ↓reduceIte, hidx, Std.bind_ok, Std.uncurry_apply_pair, hr1, hi1, hr])
    rows.val.length (alloc.vec.Vec.new _) ByteArray.empty 0#usize y (by simp) rfl (by simpa using h) hy
  obtain ⟨r, hr, e⟩ := this
  exact ⟨r, hr, e⟩

end KernelProofs
