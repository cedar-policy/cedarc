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

import CedarcProofs.Templates

/-!
# The links writers

Refinement of the template part of `kernel/src/wire.rs` against
`CedarxSpec/Exec/Wire.lean:298-393`: `encode_uid`, `encode_uids`, `digest_row`,
`links_digest_input_rows`, `digest_rows`, `links_digest_input` against the steps and the
`mapM` of `linksDigestInputRows` and `linksDigestInput`; `bytes_le`, `dedup_adj`,
`sigs_bytes`, `push_all`, `link_types_entry`, `encode_link_types` against `bytesLe`,
`dedupAdj` and `encodeLinkTypes`; `encode_template(s)`, `encode_link(_rows)`, `encode_links`
against `encodeLinks`; and `encode_policy_set_t_rel`, `encode_policy_set` against
`encodePolicySet` on a set with or without templates.

The `for` loops and `foldlM` of the Lean writers are `foldE` of their bodies (`foldlM_foldE`,
`forIn_foldE` of `Wire.lean`). A byte string of `encodeLinkTypes` is a `List UInt8`, related
to a Rust `Vec u8` by `RBL`.
-/

open Aeneas Aeneas.Std Result
open CommonProofs (toU8_toNat)
open Cedar.Spec Cedar.Data
open Cedarx Cedarx.Packed

namespace CedarcProofs

/-- `foldlM` in `Except` is `foldE`. -/
theorem foldlM_foldE {β : Type} (f : ByteArray → β → Except String ByteArray) :
    ∀ (l : List β) (b : ByteArray), l.foldlM f b = foldE f b l
  | [], b => rfl
  | y :: l, b => by
    simp only [List.foldlM_cons, foldE]
    cases f b y with
    | error e => rfl
    | ok x => exact foldlM_foldE f l x

/-! ### The links digest input -/

def uidStep (b : ByteArray) (u : EntityUID) : Except String ByteArray :=
  ((wire% str) b (encName u.ty)).bind (fun b => (wire% str) b u.eid)

theorem encode_uid_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {u : cedarc_kernel.types.Uid} {u' : EntityUID} (hu : RUid u u')
    (h : cedarc_kernel.wire.encode_uid b u = ok (.Ok r)) : WRel r (uidStep b' u') := by
  unfold cedarc_kernel.wire.encode_uid at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  wok h b1 hb1
  obtain ⟨y, hy, e1⟩ := str_wrel hb (enc_name_rel hu.1 hv) hb1
  simp only [uidStep, hy, Except.bind]
  simp only [deref_bind] at h
  exact str_wrel e1 hu.2 h

theorem encode_uids_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {us : alloc.vec.Vec cedarc_kernel.types.Uid} {us' : List EntityUID}
    (hu : List.Forall₂ RUid us.val us')
    (h : cedarc_kernel.wire.encode_uids b us = ok (.Ok r)) : WRel r (foldE uidStep b' us') := by
  have := loop_rel hu uidStep (fun g r => g = .Ok r)
    (fun b i => cedarc_kernel.wire.encode_uids_loop us b i) (by
      intro b i g r h he
      subst he
      rw [cedarc_kernel.wire.encode_uids_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        wok h1 b1 hb1
        obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        exact Or.inl ⟨hi, b1, i1, fun y b' hy hb => encode_uid_wrel hb hy hb1, add1_eq_ok hi1, h2⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) b 0#usize _ r b' h rfl hb
  simpa using this

/-- A row of the links digest input: a link id, a template id and the link's uids. -/
def RRow (p : alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec cedarc_kernel.types.Uid)
    (q : String × String × List EntityUID) : Prop :=
  RStr p.1 q.1 ∧ RStr p.2.1 q.2.1 ∧ List.Forall₂ RUid p.2.2.val q.2.2

def rowStep (b : ByteArray) (x : String × String × List EntityUID) : Except String ByteArray :=
  ((wire% str) b x.1).bind fun b => ((wire% str) b x.2.1).bind fun b =>
    ((wire% u32) b x.2.2.length).bind fun b => foldE uidStep b x.2.2

theorem digest_row_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {id tid : alloc.vec.Vec Std.U8} {us : alloc.vec.Vec cedarc_kernel.types.Uid}
    {x : String × String × List EntityUID} (hx : RRow (id, tid, us) x)
    (h : cedarc_kernel.wire.digest_row b id tid us = ok (.Ok r)) : WRel r (rowStep b' x) := by
  obtain ⟨h1, h2, h3⟩ := hx
  unfold cedarc_kernel.wire.digest_row at h
  wok h b1 hb1
  wok h b2 hb2
  wok h b3 hb3
  obtain ⟨y1, hy1, e1⟩ := str_wrel hb h1 hb1
  obtain ⟨y2, hy2, e2⟩ := str_wrel e1 h2 hb2
  have hl : (alloc.vec.Vec.len us).val = x.2.2.length := by
    simp [alloc.vec.Vec.len, h3.length_eq]
  obtain ⟨y3, hy3, e3⟩ := u32_wrel e2 hl hb3
  simp only [rowStep, hy1, hy2, hy3, Except.bind]
  exact encode_uids_wrel e3 h3 h

theorem linksDigestInputRows_eq (rows : List (String × String × List EntityUID)) :
    Wire.linksDigestInputRows rows = foldE rowStep ByteArray.empty rows := by
  unfold Wire.linksDigestInputRows
  rw [← foldlM_foldE]
  congr 1
  funext b x
  obtain ⟨id, tid, us⟩ := x
  simp only [rowStep, Bind.bind]
  cases (wire% str) b id with
  | error e => rfl
  | ok b =>
    simp only [Except.bind]
    cases (wire% str) b tid with
    | error e => rfl
    | ok b =>
      dsimp only
      cases (wire% u32) b us.length with
      | error e => rfl
      | ok b =>
        dsimp only
        rw [← foldlM_foldE]
        rfl

theorem links_digest_input_rows_wrel
    {rows : alloc.vec.Vec (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 ×
      alloc.vec.Vec cedarc_kernel.types.Uid)}
    {rows' : List (String × String × List EntityUID)} (hr : List.Forall₂ RRow rows.val rows') {r}
    (h : cedarc_kernel.wire.links_digest_input_rows rows = ok (.Ok r)) :
    WRel r (Wire.linksDigestInputRows rows') := by
  rw [linksDigestInputRows_eq]
  have := loop_rel hr rowStep (fun g r => g = .Ok r)
    (fun b i => cedarc_kernel.wire.links_digest_input_rows_loop rows b i) (by
      intro b i g r h he
      subst he
      rw [cedarc_kernel.wire.links_digest_input_rows_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨⟨v, v1, v2⟩, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, hxe⟩ := index_eq_ok hx
        wok h1 b1 hb1
        obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        refine Or.inl ⟨hi, b1, i1, fun y b' hy hb => ?_, add1_eq_ok hi1, h2⟩
        rw [← hxe] at hy
        exact digest_row_wrel hb hy hb1
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize _ r ByteArray.empty h rfl (by simp [RBytes, alloc.vec.Vec.new])
  simpa using this

/-- The row of a link in `linksDigestInput` (`Wire.lean:311-313`). -/
def digestRowOf (cps : PCompiledPolicySet) (l : PLink) :
    Except String (String × String × List EntityUID) :=
  match cps.templates[l.tpl]? with
  | some t => .ok (l.id, t.id, l.uids)
  | none => .error s!"link {l.id}: template index {l.tpl} out of range"

theorem digest_rows_rel {cps : cedarc_kernel.bytecode.PCompiledPolicySet}
    {cps' : PCompiledPolicySet} (hc : RPCompiledPolicySet cps cps') {r}
    (h : cedarc_kernel.wire.digest_rows cps = ok (.Ok r)) :
    ∃ rows', cps'.links.mapM (digestRowOf cps') = .ok rows' ∧ List.Forall₂ RRow r.val rows' := by
  obtain ⟨-, -, -, ht, hl, -, -⟩ := hc
  have htl := ht.length_eq
  have hll := hl.length_eq
  obtain ⟨ys0, ys, hr, hys, hf⟩ := mapM_loop_ok RRow cps'.links (digestRowOf cps')
    (fun o i => cedarc_kernel.wire.digest_rows_loop cps o i) (by
      intro out i r h
      rw [cedarc_kernel.wire.digest_rows_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨p, hp, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hp
        have hli := hl.get hi (by omega)
        simp only [List.get_eq_getElem] at hli
        obtain ⟨hl1, hl2, hl3⟩ := hli
        dsimp only at h1
        split at h1
        · rename_i htp
          have htp' : (cps.links.val[i.val]).tpl.val < cps.templates.val.length := by
            simpa [alloc.vec.Vec.len] using htp
          obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
          obtain ⟨p1, hp1, h3⟩ := bind_eq_ok h2
          obtain ⟨_, rfl⟩ := index_eq_ok hp1
          obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
          obtain ⟨v2, hv2, h5⟩ := bind_eq_ok h4
          obtain ⟨out1, ho, h6⟩ := bind_eq_ok h5
          obtain ⟨i1, hi1, h7⟩ := bind_eq_ok h6
          rw [clone_bytes_ok _ _ hv] at ho
          rw [clone_bytes_ok _ _ hv1] at ho
          rw [clone_uids_ok _ _ hv2] at ho
          have htk := ht.get htp' (by omega)
          simp only [List.get_eq_getElem] at htk
          have hi' : i.val < cps'.links.length := by omega
          refine Or.inl ⟨hi', _, (cps'.links[i.val].id,
            (cps'.templates[cps'.links[i.val].tpl]'(by omega)).id, cps'.links[i.val].uids), ?_,
            ⟨hl1, ?_, hl3⟩, out1, i1, push_eq_ok ho, add1_eq_ok hi1, h7⟩
          · simp only [digestRowOf]
            rw [List.getElem?_eq_getElem (by omega)]
          · simp only [← hl2]; exact htk.1
        · obtain ⟨v, -, h2⟩ := bind_eq_ok h1; simp at h2
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  refine ⟨ys, by simpa using hys, ?_⟩
  simp only [alloc.vec.Vec.new] at hr
  rw [hr]; exact hf

/-- `links_digest_input` writes the bytes of `linksDigestInput` (`Wire.lean:310`). -/
theorem links_digest_input_rel {cps : cedarc_kernel.bytecode.PCompiledPolicySet}
    {cps' : PCompiledPolicySet} (hc : RPCompiledPolicySet cps cps') {r}
    (h : cedarc_kernel.wire.links_digest_input cps = ok (.Ok r)) :
    WRel r (Wire.linksDigestInput cps') := by
  unfold cedarc_kernel.wire.links_digest_input at h
  obtain ⟨g, hg, h1⟩ := bind_eq_ok h
  cases g with
  | Err _ => simp at h1
  | Ok rows =>
    dsimp only at h1
    obtain ⟨rows', hm, hr⟩ := digest_rows_rel hc hg
    have e : Wire.linksDigestInput cps' =
        (cps'.links.mapM (digestRowOf cps')).bind Wire.linksDigestInputRows := rfl
    rw [e, hm]
    exact links_digest_input_rows_wrel hr h1

/-! ### The link types section -/

/-- `v` holds the bytes `x`. -/
def RBL (v : alloc.vec.Vec Std.U8) (x : List UInt8) : Prop := v.val.map toU8 = x

theorem bytes_le_loop_ok (a b : alloc.vec.Vec Std.U8) :
    ∀ (i : Usize) r, cedarc_kernel.wire.bytes_le_loop a b i = ok r →
      r = Wire.bytesLe ((a.val.map toU8).drop i.val) ((b.val.map toU8).drop i.val) := by
  intro i r h
  induction hm : a.val.length - i.val generalizing i with
  | zero =>
    rw [cedarc_kernel.wire.bytes_le_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
  | succ m ih =>
    rw [cedarc_kernel.wire.bytes_le_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      have ha : i.val < (a.val.map toU8).length := by simpa using hi
      rw [List.drop_eq_getElem_cons ha]
      dsimp only at h
      split at h
      · rename_i hb
        simp only [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len, Usize.ofNatCore_val_eq] at hb
        simp only [Result.ok.injEq] at h; subst h
        have hb0 : (b.val.map toU8).length ≤ i.val := by simp; omega
        rw [List.drop_eq_nil_of_le hb0]; rfl
      · rename_i hb
        simp only [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len, Usize.ofNatCore_val_eq,
          not_le] at hb
        have hb' : i.val < (b.val.map toU8).length := by simpa using hb
        rw [List.drop_eq_getElem_cons hb']
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
        obtain ⟨_, rfl⟩ := index_eq_ok hy
        simp only [Wire.bytesLe, List.getElem_map]
        have hlt : (toU8 a.val[i.val] < toU8 b.val[i.val]) ↔ a.val[i.val].val < b.val[i.val].val := by
          rw [UInt8.lt_iff_toNat_lt, toU8_toNat, toU8_toNat]
        have heq : (toU8 a.val[i.val] = toU8 b.val[i.val]) ↔ a.val[i.val] = b.val[i.val] :=
          ⟨fun e => toU8_inj e, fun e => by rw [e]⟩
        split at h2
        · rename_i hl
          simp only [UScalar.lt_equiv] at hl
          simp only [Result.ok.injEq] at h2; subst h2
          simp [hlt.mpr hl]
        · rename_i hl
          simp only [UScalar.lt_equiv, not_lt] at hl
          split at h2
          · rename_i hne
            simp only [Result.ok.injEq] at h2; subst h2
            have : ¬ (toU8 a.val[i.val] < toU8 b.val[i.val]) := by rw [hlt]; omega
            have hne' : a.val[i.val] ≠ b.val[i.val] := by simpa using hne
            simp [this, heq, hne']
          · rename_i hne
            have he : a.val[i.val] = b.val[i.val] :=
              (UScalar.eq_equiv _ _).mpr (by simpa using hne)
            obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
            have e := ih i1 h3 (by have := add1_eq_ok hi1; omega)
            have : ¬ (toU8 a.val[i.val] < toU8 b.val[i.val]) := by rw [hlt]; omega
            rw [add1_eq_ok hi1] at e
            rw [e]
            simp [he]
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem bytes_le_lerel :
    LeRel cedarc_kernel.wire.BytesLe.Insts.Cedarc_kernelSortLeVecU8 () RBL Wire.bytesLe := by
  refine ⟨fun x' y' x y b hx hy h => ?_, fun x' x z hx h => ?_⟩
  · simp only [cedarc_kernel.wire.BytesLe.Insts.Cedarc_kernelSortLeVecU8.le,
      cedarc_kernel.wire.bytes_le] at h
    have := bytes_le_loop_ok x' y' 0#usize b h
    simp only [RBL] at hx hy
    rw [← hx, ← hy]; simpa using this
  · simp only [cedarc_kernel.wire.BytesLe.Insts.Cedarc_kernelSortLeVecU8.dup] at h
    rw [clone_bytes_ok _ _ h]; exact hx

theorem dedup_adj_loop_ok {xs : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {xl : List (List UInt8)}
    (hx : List.Forall₂ RBL xs.val xl) :
    ∀ out (i : Usize) r, cedarc_kernel.wire.dedup_adj_loop xs out i = ok r →
      ∃ ys, r.val = out.val ++ ys ∧ List.Forall₂ RBL ys ((wire% dedupAdj) (xl.drop i.val)) := by
  have hlen := hx.length_eq
  intro out i r h
  induction hm : xs.val.length - i.val generalizing out i with
  | zero =>
    rw [cedarc_kernel.wire.dedup_adj_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨[], by simp, by simp only [List.forall₂_nil_left_iff]; rfl⟩
  | succ m ih =>
    rw [cedarc_kernel.wire.dedup_adj_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨i2, hi2, h1⟩ := bind_eq_ok h
      have e2 := add1_eq_ok hi2
      have hxi := hx.get hi (by omega)
      simp only [List.get_eq_getElem] at hxi
      dsimp only at h1
      obtain ⟨out1, ho, h2⟩ := bind_eq_ok h1
      obtain ⟨ys, hr, hys⟩ := ih out1 i2 h2 (by omega)
      rw [e2] at hys
      split at ho
      · rename_i hn; rw [usize_lt_len, e2] at hn
        have hxn := hx.get hn (by omega)
        simp only [List.get_eq_getElem] at hxn
        obtain ⟨v, hv, h3⟩ := bind_eq_ok ho
        obtain ⟨_, rfl⟩ := index_eq_ok hv
        obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
        obtain ⟨_, rfl⟩ := index_eq_ok hv1
        obtain ⟨c, hc, h5⟩ := bind_eq_ok h4
        have hc' := bytes_eq_ok _ _ c hc
        simp only [e2] at hc'
        have hA : i.val < xl.length := by omega
        have hB : i.val + 1 < xl.length := by omega
        have d1 : ∀ (a b : List UInt8) (r : List (List UInt8)), (wire% dedupAdj) (a :: b :: r) =
            if a == b then (wire% dedupAdj) (b :: r) else a :: (wire% dedupAdj) (b :: r) :=
          fun _ _ _ => rfl
        rw [List.drop_eq_getElem_cons hB] at hys
        rw [List.drop_eq_getElem_cons hA, List.drop_eq_getElem_cons hB, d1]
        have heq : (xl[i.val] == xl[i.val + 1]) = c := by
          rw [← hxi, ← hxn]
          cases c
          · simp only [Bool.false_eq_true, false_iff] at hc'
            simp only [beq_eq_false_iff_ne, ne_eq]
            intro e; exact hc' (List.map_injective_iff.mpr toU8_inj e)
          · simp only [true_iff] at hc'
            simp [hc']
        rw [heq]
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte] at h5
          obtain ⟨v2, hv2, h6⟩ := bind_eq_ok h5
          rw [clone_bytes_ok _ _ hv2] at h6
          refine ⟨xs.val[i.val] :: ys, by rw [hr, push_eq_ok h6]; simp, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact List.Forall₂.cons hxi hys
        · simp only [↓reduceIte, Result.ok.injEq] at h5; subst h5
          exact ⟨ys, hr, by simpa using hys⟩
      · rename_i hn; rw [usize_lt_len, e2] at hn
        obtain ⟨v, hv, h3⟩ := bind_eq_ok ho
        obtain ⟨_, rfl⟩ := index_eq_ok hv
        obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
        rw [clone_bytes_ok _ _ hv1] at h4
        rw [List.drop_eq_nil_of_le (by omega)] at hys
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
        have d2 : ∀ (a : List UInt8), (wire% dedupAdj) [a] = [a] := fun _ => rfl
        rw [d2]
        refine ⟨xs.val[i.val] :: ys, by rw [hr, push_eq_ok h4]; simp, ?_⟩
        have d3 : (wire% dedupAdj) [] = [] := rfl
        rw [d3] at hys
        exact List.Forall₂.cons hxi hys
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem dedup_adj_rel {xs : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {xl : List (List UInt8)}
    (hx : List.Forall₂ RBL xs.val xl) {r} (h : cedarc_kernel.wire.dedup_adj xs = ok r) :
    List.Forall₂ RBL r.val ((wire% dedupAdj) xl) := by
  obtain ⟨ys, hr, hys⟩ := dedup_adj_loop_ok hx _ 0#usize r h
  simp only [alloc.vec.Vec.new] at hr
  rw [hr]; simpa using hys

theorem sigs_bytes_rel {sigs : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))}
    {sigs' : List (List String)}
    (hs : List.Forall₂ (fun (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) l => List.Forall₂ RStr v.val l)
      sigs.val sigs') {r}
    (h : cedarc_kernel.wire.sigs_bytes sigs = ok (.Ok r)) :
    ∃ bs, sigs'.mapM (fun (tys : List String) => tys.foldlM (wire% str) ByteArray.empty) = .ok bs ∧
      List.Forall₂ RBytes r.val bs := by
  have hlen := hs.length_eq
  obtain ⟨ys0, ys, hr, hys, hf⟩ := mapM_loop_ok RBytes sigs'
    (fun (tys : List String) => tys.foldlM (wire% str) ByteArray.empty)
    (fun o i => cedarc_kernel.wire.sigs_bytes_loop sigs o i) (by
      intro out i r h
      rw [cedarc_kernel.wire.sigs_bytes_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨v, hv, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hv
        obtain ⟨g, hg, h2⟩ := bind_eq_ok h1
        cases g with
        | Err _ => simp at h2
        | Ok x =>
          dsimp only at h2
          obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
          obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
          have hsi := hs.get hi (by omega)
          simp only [List.get_eq_getElem] at hsi
          obtain ⟨y, hy, e⟩ := strs_body_wrel (b' := ByteArray.empty)
            (by simp [RBytes, alloc.vec.Vec.new]) hsi hg
          refine Or.inl ⟨by omega, x, y, by rw [foldlM_foldE]; exact hy, e, out1, i1,
            push_eq_ok ho, add1_eq_ok hi1, h4⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  refine ⟨ys, by simpa using hys, ?_⟩
  simp only [alloc.vec.Vec.new] at hr
  rw [hr]; exact hf

theorem foldE_ok_foldl {β : Type} (g : ByteArray → β → ByteArray) :
    ∀ (l : List β) (b : ByteArray), foldE (fun b x => .ok (g b x)) b l = .ok (l.foldl g b)
  | [], _ => rfl
  | x :: l, b => foldE_ok_foldl g l (g b x)

theorem push_all_rel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {xs : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {xl : List (List UInt8)}
    (hx : List.Forall₂ RBL xs.val xl) (h : cedarc_kernel.wire.push_all b xs = ok r) :
    RBytes r (xl.foldl (fun b x => pushBytes b ⟨x.toArray⟩) b') := by
  have := loop_rel hx (fun b x => .ok (pushBytes b ⟨x.toArray⟩)) (fun g r => g = r)
    (fun b i => cedarc_kernel.wire.push_all_loop xs b i) (by
      intro b i g r h he
      subst he
      rw [cedarc_kernel.wire.push_all_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨v, hv, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hv
        obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
        obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        refine Or.inl ⟨hi, b1, i1, fun y b' hy hb => wrel_ok (rbytes_push_bytes hb ?_ hb1),
          add1_eq_ok hi1, h3⟩
        simp only [RBytes]; exact hy
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) b 0#usize _ r b' h rfl hb
  rw [foldE_ok_foldl] at this
  obtain ⟨y, hy, e⟩ := this
  cases hy; exact e

/-- An entry of `encodeLinkTypes`: a template's slot ids and its signatures. -/
def RLTEntry (p : alloc.vec.Vec (alloc.vec.Vec Std.U8) × alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    (q : List String × List (List String)) : Prop :=
  List.Forall₂ RStr p.1.val q.1 ∧
    List.Forall₂ (fun (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) l => List.Forall₂ RStr v.val l)
      p.2.val q.2

/-- The body of the loop of `encodeLinkTypes` (`Wire.lean:334-339`). -/
def ltStep (b : ByteArray) (e : List String × List (List String)) : Except String ByteArray :=
  (foldE (wire% str) b e.1).bind fun b =>
  (e.2.mapM fun (tys : List String) => tys.foldlM (wire% str) ByteArray.empty).bind fun bs =>
  let sorted := (wire% dedupAdj) ((bs.map (·.data.toList)).mergeSort Wire.bytesLe)
  ((wire% u32) b sorted.length).bind fun b =>
    .ok (sorted.foldl (fun b x => pushBytes b ⟨x.toArray⟩) b)

theorem forIn_pushBytes : ∀ (l : List (List UInt8)) (b : ByteArray),
    forIn (m := Except String) l b (fun x s => pure (ForInStep.yield (pushBytes s ⟨x.toArray⟩))) =
      .ok (l.foldl (fun b x => pushBytes b ⟨x.toArray⟩) b)
  | [], b => rfl
  | x :: l, b => by
    rw [List.forIn_cons]
    exact forIn_pushBytes l _

theorem encodeLinkTypes_eq (es : List (List String × List (List String))) :
    Wire.encodeLinkTypes es =
      ((wire% u32) ByteArray.empty es.length).bind fun b => foldE ltStep b es := by
  unfold Wire.encodeLinkTypes
  cases (wire% u32) ByteArray.empty es.length with
  | error e => rfl
  | ok b =>
    simp only [Bind.bind, Except.bind]
    rw [forIn_foldE ltStep _ (by
      rintro ⟨slots, sigs⟩ b
      simp only
      rw [forIn_foldE (wire% str) _ (by intro y b; cases (wire% str) b y <;> rfl)]
      simp only [ltStep]
      cases foldE (wire% str) b slots with
      | error e => rfl
      | ok b =>
        simp only [Except.bind]
        cases (sigs.mapM fun tys => tys.foldlM (wire% str) ByteArray.empty) with
        | error e => rfl
        | ok bs =>
          simp only
          cases (wire% u32) b _ with
          | error e => rfl
          | ok b => simp only [forIn_pushBytes]; rfl)]
    cases foldE ltStep b es <;> rfl

theorem link_types_entry_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {slots : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {sigs : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))}
    {e : List String × List (List String)} (he : RLTEntry (slots, sigs) e)
    (h : cedarc_kernel.wire.link_types_entry b slots sigs = ok (.Ok r)) :
    WRel r (ltStep b' e) := by
  obtain ⟨h1, h2⟩ := he
  unfold cedarc_kernel.wire.link_types_entry at h
  wok h b1 hb1
  obtain ⟨g, hg, h⟩ := bind_eq_ok h
  cases g with
  | Err _ => simp at h
  | Ok bs =>
  dsimp only at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨sorted, hsorted, h⟩ := bind_eq_ok h
  wok h b2 hb2
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  have := okOk_inj h; subst this
  obtain ⟨y1, hy1, e1⟩ := strs_body_wrel hb h1 hb1
  obtain ⟨bs', hbs', ebs⟩ := sigs_bytes_rel h2 hg
  have ebl : List.Forall₂ RBL bs.val (bs'.map (·.data.toList)) := by
    rw [List.forall₂_map_right_iff]
    exact ebs.imp (fun a b hab => hab)
  have es := dedup_adj_rel (merge_sort_rel bytes_le_lerel ebl hv) hsorted
  have hl : (alloc.vec.Vec.len sorted).val =
      ((wire% dedupAdj) ((bs'.map (·.data.toList)).mergeSort Wire.bytesLe)).length := by
    simp [alloc.vec.Vec.len, es.length_eq]
  obtain ⟨y2, hy2, e2⟩ := u32_wrel e1 hl hb2
  simp only [ltStep, hy1, hbs', Except.bind]
  rw [hy2]
  exact wrel_ok (push_all_rel e2 es hv1)

/-- `encode_link_types` writes the bytes of `encodeLinkTypes` (`Wire.lean:331`). -/
theorem encode_link_types_wrel
    {es : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8) ×
      alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))}
    {es' : List (List String × List (List String))} (he : List.Forall₂ RLTEntry es.val es') {r}
    (h : cedarc_kernel.wire.encode_link_types es = ok (.Ok r)) :
    WRel r (Wire.encodeLinkTypes es') := by
  unfold cedarc_kernel.wire.encode_link_types at h
  wok h b0 hb0
  rw [encodeLinkTypes_eq]
  have hl : (alloc.vec.Vec.len es).val = es'.length := by simp [alloc.vec.Vec.len, he.length_eq]
  obtain ⟨y0, hy0, e0⟩ := u32_wrel (b' := ByteArray.empty) (by simp [RBytes, alloc.vec.Vec.new]) hl hb0
  rw [hy0]
  simp only [Except.bind]
  have := loop_rel he ltStep (fun g r => g = .Ok r)
    (fun b i => cedarc_kernel.wire.encode_link_types_loop es b i) (by
      intro b i g r h he
      subst he
      rw [cedarc_kernel.wire.encode_link_types_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨⟨v, v1⟩, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, hxe⟩ := index_eq_ok hx
        wok h1 b1 hb1
        obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        refine Or.inl ⟨hi, b1, i1, fun y b' hy hb => ?_, add1_eq_ok hi1, h2⟩
        rw [← hxe] at hy
        exact link_types_entry_wrel hb hy hb1
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) b0 0#usize _ r y0 h rfl e0
  simpa using this

/-! ### The links section -/

theorem slot_test_code_rel {t : cedarc_kernel.bytecode.SlotTest} {c : Std.U8}
    (h : cedarc_kernel.wire.slot_test_code t = ok c) : toU8 c = Wire.slotTestCode (absSlotTest t) := by
  unfold cedarc_kernel.wire.slot_test_code at h
  cases t <;> simp only [Result.ok.injEq] at h <;> subst h <;> rfl

/-- One template of `encodeLinks` (`Wire.lean:356-360`). -/
def tplStep (b : ByteArray) (t : PTemplate) : Except String ByteArray :=
  ((wire% str) b t.id).bind fun b =>
  let b := pushU8 (pushU8 (pushU8 b ((wire% effectCode) t.effect)) (Wire.slotTestCode t.ptest))
    (Wire.slotTestCode t.rtest)
  (Wire.encodeProg ByteArray.empty t.prog).bind fun pb =>
  ((wire% u32) b pb.size).bind fun b => .ok (pushBytes b pb)

/-- One link of `encodeLinks` (`Wire.lean:363-367`). -/
def linkStep (b : ByteArray) (l : PLink) : Except String ByteArray :=
  ((wire% str) b l.id).bind fun b => ((wire% u32) b l.tpl).bind fun b => foldE uidStep b l.uids

/-- The end of `encodeLinks` (`Wire.lean:368-371`). -/
def linksTail (cps : PCompiledPolicySet) (b : ByteArray) : Except String ByteArray :=
  match cps.kind, cps.forbids with
  | .full, _ => .ok b
  | .decision, some f => Wire.encodeProg b f
  | .decision, none => .error "a decision set with templates and no forbids program"

theorem encodeLinks_eq (cps : PCompiledPolicySet) (hd : cps.linksDigest.size = Wire.hashSize) :
    Wire.encodeLinks cps =
      ((wire% u32) (pushBytes ByteArray.empty cps.linksDigest) cps.templates.length).bind fun b =>
      (foldE tplStep b cps.templates).bind fun b =>
      ((wire% u32) b cps.links.length).bind fun b =>
      (foldE linkStep b cps.links).bind (linksTail cps) := by
  unfold Wire.encodeLinks
  simp only [hd, ne_eq, not_true_eq_false, ↓reduceIte]
  cases (wire% u32) (pushBytes ByteArray.empty cps.linksDigest) cps.templates.length with
  | error e => rfl
  | ok b =>
    simp only [Bind.bind, Except.bind]
    rw [forIn_foldE tplStep _ (by
      intro t b
      simp only [tplStep]
      cases (wire% str) b t.id with
      | error e => rfl
      | ok b =>
        dsimp only [Except.bind]
        cases Wire.encodeProg ByteArray.empty t.prog with
        | error e => rfl
        | ok pb =>
          dsimp only [Except.bind]
          cases (wire% u32) (pushU8 (pushU8 (pushU8 b ((wire% effectCode) t.effect))
            (Wire.slotTestCode t.ptest)) (Wire.slotTestCode t.rtest)) pb.size <;> rfl)]
    cases foldE tplStep b cps.templates with
    | error e => rfl
    | ok b =>
      dsimp only [Except.bind]
      cases (wire% u32) b cps.links.length with
      | error e => rfl
      | ok b =>
        dsimp only [Except.bind]
        rw [forIn_foldE linkStep _ (by
          intro l b
          simp only [linkStep]
          cases (wire% str) b l.id with
          | error e => rfl
          | ok b =>
            dsimp only [Except.bind]
            cases (wire% u32) b l.tpl with
            | error e => rfl
            | ok b =>
              dsimp only [Except.bind]
              rw [forIn_foldE uidStep _ (by
                intro u b
                simp only [uidStep]
                cases (wire% str) b (encName u.ty) with
                | error e => rfl
                | ok b => dsimp only [Except.bind]; cases (wire% str) b u.eid <;> rfl)]
              cases foldE uidStep b l.uids <;> rfl)]
        cases foldE linkStep b cps.links with
        | error e => rfl
        | ok b => rfl

theorem encode_template_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {t : cedarc_kernel.bytecode.PTemplate} {t' : PTemplate} (ht : RPTemplate t t')
    (h : cedarc_kernel.wire.encode_template b t = ok (.Ok r)) : WRel r (tplStep b' t') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht
  unfold cedarc_kernel.wire.encode_template at h
  wok h b1 hb1
  obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨c3, hc3, h⟩ := bind_eq_ok h
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  wok h pb hpb
  wok h b3 hb3
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  have := okOk_inj h; subst this
  obtain ⟨y1, hy1, e1⟩ := str_wrel hb h1 hb1
  have e2 := push_u8_lit (push_u8_lit (push_u8_lit e1 hv _ (effect_code_rel hc1)) hv1 _
    (slot_test_code_rel hc2)) hb2 _ (slot_test_code_rel hc3)
  obtain ⟨y3, hy3, e3⟩ := encode_prog_wrel (b' := ByteArray.empty)
    (by simp [RBytes, alloc.vec.Vec.new]) h5 hpb
  have hl : (alloc.vec.Vec.len pb).val = y3.size := by
    rw [rbytes_size e3]; simp [alloc.vec.Vec.len]
  obtain ⟨y4, hy4, e4⟩ := u32_wrel e2 hl hb3
  simp only [tplStep, hy1, Except.bind]
  rw [← h2, ← h3, ← h4, hy3]
  dsimp only
  rw [hy4]
  exact wrel_ok (rbytes_push_bytes e4 e3 hv2)

theorem encode_templates_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ts : alloc.vec.Vec cedarc_kernel.bytecode.PTemplate} {ts' : List PTemplate}
    (ht : List.Forall₂ RPTemplate ts.val ts')
    (h : cedarc_kernel.wire.encode_templates b ts = ok (.Ok r)) : WRel r (foldE tplStep b' ts') := by
  have := loop_rel ht tplStep (fun g r => g = .Ok r)
    (fun b i => cedarc_kernel.wire.encode_templates_loop ts b i) (by
      intro b i g r h he
      subst he
      rw [cedarc_kernel.wire.encode_templates_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        wok h1 b1 hb1
        obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        exact Or.inl ⟨hi, b1, i1, fun y b' hy hb => encode_template_wrel hb hy hb1, add1_eq_ok hi1, h2⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) b 0#usize _ r b' h rfl hb
  simpa using this

theorem encode_link_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {l : cedarc_kernel.bytecode.PLink} {l' : PLink} (hl : RPLink l l')
    (h : cedarc_kernel.wire.encode_link b l = ok (.Ok r)) : WRel r (linkStep b' l') := by
  obtain ⟨h1, h2, h3⟩ := hl
  unfold cedarc_kernel.wire.encode_link at h
  wok h b1 hb1
  wok h b2 hb2
  obtain ⟨y1, hy1, e1⟩ := str_wrel hb h1 hb1
  obtain ⟨y2, hy2, e2⟩ := u32_wrel e1 h2 hb2
  simp only [linkStep, hy1, hy2, Except.bind]
  exact encode_uids_wrel e2 h3 h

theorem encode_link_rows_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ls : alloc.vec.Vec cedarc_kernel.bytecode.PLink} {ls' : List PLink}
    (hl : List.Forall₂ RPLink ls.val ls')
    (h : cedarc_kernel.wire.encode_link_rows b ls = ok (.Ok r)) : WRel r (foldE linkStep b' ls') := by
  have := loop_rel hl linkStep (fun g r => g = .Ok r)
    (fun b i => cedarc_kernel.wire.encode_link_rows_loop ls b i) (by
      intro b i g r h he
      subst he
      rw [cedarc_kernel.wire.encode_link_rows_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        wok h1 b1 hb1
        obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        exact Or.inl ⟨hi, b1, i1, fun y b' hy hb => encode_link_wrel hb hy hb1, add1_eq_ok hi1, h2⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) b 0#usize _ r b' h rfl hb
  simpa using this

/-- `encode_links` writes the bytes of `encodeLinks` (`Wire.lean:350`). -/
theorem encode_links_wrel {cps : cedarc_kernel.bytecode.PCompiledPolicySet}
    {cps' : PCompiledPolicySet} (hc : RPCompiledPolicySet cps cps') {r}
    (h : cedarc_kernel.wire.encode_links cps = ok (.Ok r)) : WRel r (Wire.encodeLinks cps') := by
  obtain ⟨hk, -, -, ht, hl, hf, hd⟩ := hc
  unfold cedarc_kernel.wire.encode_links at h
  dsimp only at h
  split at h
  · simp at h
  rename_i hsz
  have hsz' : cps'.linksDigest.size = Wire.hashSize := by
    rw [rbytes_size hd]
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hsz
    have := congrArg (·.val) hsz
    simp [alloc.vec.Vec.len, cedarc_kernel.wire.HASH_SIZE] at this
    simp [this, Wire.hashSize]
  rw [encodeLinks_eq cps' hsz']
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have e0 : RBytes b (pushBytes ByteArray.empty cps'.linksDigest) :=
    rbytes_push_bytes (by simp [RBytes, alloc.vec.Vec.new]) hd hb
  wok h b1 hb1
  wok h b2 hb2
  wok h b3 hb3
  wok h b4 hb4
  have hl1 : (alloc.vec.Vec.len cps.templates).val = cps'.templates.length := by
    simp [alloc.vec.Vec.len, ht.length_eq]
  have hl2 : (alloc.vec.Vec.len cps.links).val = cps'.links.length := by
    simp [alloc.vec.Vec.len, hl.length_eq]
  obtain ⟨y1, hy1, e1⟩ := u32_wrel e0 hl1 hb1
  obtain ⟨y2, hy2, e2⟩ := encode_templates_wrel e1 ht hb2
  obtain ⟨y3, hy3, e3⟩ := u32_wrel e2 hl2 hb3
  obtain ⟨y4, hy4, e4⟩ := encode_link_rows_wrel e3 hl hb4
  simp only [hy1, hy2, hy3, hy4, Except.bind, linksTail]
  rw [← hk]
  cases hkk : cps.kind with
  | Full =>
    rw [hkk] at h
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
    exact wrel_ok e4
  | Decision =>
    rw [hkk] at h
    dsimp only at h
    generalize hF : cps.forbids = F at h hf
    cases F with
    | none => simp at h
    | some f =>
      cases hF' : cps'.forbids with
      | none => rw [hF'] at hf; simp [ROpt] at hf
      | some f' =>
        rw [hF'] at hf
        exact encode_prog_wrel e4 hf h

/-! ### The policy set with templates -/

theorem clone_sections_ok {ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)} {r}
    (h : cedarc_kernel.wire.clone_sections ss = ok r) : r.val = ss.val := by
  have := push_loop ss.val (fun x => [x]) (fun o i => cedarc_kernel.wire.clone_sections_loop ss o i)
    (by
      intro out i r h
      rw [cedarc_kernel.wire.clone_sections_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨⟨x1, v⟩, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, hxe⟩ := index_eq_ok hx
        obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        rw [clone_bytes_ok _ _ hv1] at ho
        refine Or.inl ⟨hi, out1, i1, ?_, add1_eq_ok hi1, h4⟩
        rw [push_eq_ok ho, hxe]
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ 0#usize r rfl h
  rw [flatMap_one_map] at this
  simpa using this

theorem with_section_rel {md : cedarc_kernel.bytecode.Metadata} {md' : Wire.Metadata}
    (hm : RMetadata md md') {id : Std.U32} {id' : UInt32} (hid : id.bv = id'.toBitVec)
    {s : alloc.vec.Vec Std.U8} {s' : ByteArray} (hs : RBytes s s') {r}
    (h : cedarc_kernel.wire.with_section md id s = ok r) :
    RMetadata r { md' with sections := md'.sections ++ [(id', s')] } := by
  obtain ⟨h1, h2, h3, h4⟩ := hm
  unfold cedarc_kernel.wire.with_section at h
  obtain ⟨ss, hss, h⟩ := bind_eq_ok h
  obtain ⟨ss1, hss1, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  simp only [Result.ok.injEq] at h; subst h
  rw [clone_bytes_ok _ _ hv, clone_bytes_ok _ _ hv1, clone_bytes_ok _ _ hv2]
  refine ⟨h1, h2, h3, ?_⟩
  dsimp only
  rw [push_eq_ok hss1, clone_sections_ok hss]
  exact List.rel_append h4 (List.Forall₂.cons ⟨hid, hs⟩ List.Forall₂.nil)

/-- The part of `encodePolicySet` after the links section (`Wire.lean:388-393`). -/
def setBody (md : Wire.Metadata) (cps : PCompiledPolicySet) : Except String ByteArray :=
  (Wire.encodeMetadata "CEPA".toUTF8 md).bind fun b =>
  ((wire% u32) b cps.policies.length).bind fun b =>
  (foldE polStep b cps.policies).bind fun b =>
  Wire.encodeProg (pushU8 b (Wire.kindCode cps.kind)) cps.prog

theorem encode_set_body_wrel {md : cedarc_kernel.bytecode.Metadata} {md' : Wire.Metadata}
    (hm : RMetadata md md') {cps : cedarc_kernel.bytecode.PCompiledPolicySet}
    {cps' : PCompiledPolicySet} (hc : RPCompiledPolicySet cps cps') {r : alloc.vec.Vec Std.U8}
    (h : cedarc_kernel.wire.encode_set_body md cps = ok (.Ok r)) : WRel r (setBody md' cps') := by
  obtain ⟨hk, hp, hps, -, -, -, -⟩ := hc
  unfold cedarc_kernel.wire.encode_set_body at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  wok h b1 hb1
  wok h b2 hb2
  wok h b3 hb3
  obtain ⟨c, hcd, h⟩ := bind_eq_ok h
  obtain ⟨b4, hb4, h⟩ := bind_eq_ok h
  obtain ⟨y0, hy0, e0⟩ := encode_metadata_wrel (magic_rel hv) hm hb1
  have hl : (alloc.vec.Vec.len cps.policies).val = cps'.policies.length := by
    simp [alloc.vec.Vec.len, hps.length_eq]
  obtain ⟨y1, hy1, e1⟩ := u32_wrel e0 hl hb2
  obtain ⟨y3, hy3, e3⟩ := encode_policies_wrel e1 hps hb3
  simp only [setBody, hy0, hy1, hy3, Except.bind]
  rw [← hk]
  exact encode_prog_wrel (push_u8_lit e3 hb4 _ (kind_code_rel hcd)) hp h

theorem encodePolicySet_eq (md : Wire.Metadata) (cps : PCompiledPolicySet)
    (hnc : md.sections.any (fun s => decide (Wire.sectionCritical ≤ s.1)) = false) :
    Wire.encodePolicySet md cps =
      (if cps.templates.isEmpty then setBody md cps
      else (Wire.encodeLinks cps).bind fun lb =>
        setBody { md with sections := md.sections ++ [(Wire.sectionLinks, lb)] } cps).bind
      Wire.checkPolicySetSize := by
  unfold Wire.encodePolicySet
  simp only [hnc, Bool.false_eq_true, ↓reduceIte, pure_bind]
  split
  · simp only [setBody, Bind.bind]
    cases Wire.encodeMetadata "CEPA".toUTF8 md with
    | error e => rfl
    | ok b =>
      dsimp only [Except.bind]
      cases (wire% u32) b cps.policies.length with
      | error e => rfl
      | ok b =>
          dsimp only
          rw [forIn_foldE polStep _ (by
            intro y b; simp only [polStep]; cases (wire% str) b y.1 <;> rfl)]
          cases foldE polStep b cps.policies <;> rfl
  · simp only [setBody, Bind.bind]
    cases Wire.encodeLinks cps with
    | error e => rfl
    | ok lb =>
      dsimp only [Except.bind, pure, Except.pure]
      cases Wire.encodeMetadata "CEPA".toUTF8 _ with
      | error e => rfl
      | ok b =>
        dsimp only
        cases (wire% u32) b cps.policies.length with
        | error e => rfl
        | ok b =>
          dsimp only
          rw [forIn_foldE polStep _ (by
            intro y b; simp only [polStep]; cases (wire% str) b y.1 <;> rfl)]
          cases foldE polStep b cps.policies <;> rfl

/-- `encode_policy_set` writes the bytes of `encodePolicySet` (`Wire.lean:382`), with or
    without templates. -/
theorem encode_policy_set_t_rel {md : cedarc_kernel.bytecode.Metadata} {md' : Wire.Metadata}
    (hm : RMetadata md md') {cps : cedarc_kernel.bytecode.PCompiledPolicySet}
    {cps' : PCompiledPolicySet} (hc : RPCompiledPolicySet cps cps') {r : alloc.vec.Vec Std.U8}
    (h : cedarc_kernel.wire.encode_policy_set md cps = ok (.Ok r)) :
    WRel r (Wire.encodePolicySet md' cps') := by
  have ht := hc.2.2.2.1
  unfold cedarc_kernel.wire.encode_policy_set at h
  obtain ⟨crit, hcrit, h⟩ := bind_eq_ok h
  cases crit
  case true => simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [encodePolicySet_eq md' cps' (any_critical_false hm.2.2.2 hcrit)]
  split at h
  · rename_i hlen
    have hne : cps'.templates.isEmpty = false := by
      cases hT : cps'.templates with
      | nil =>
        rw [hT] at ht
        have := List.forall₂_nil_right_iff.mp ht
        simp [alloc.vec.Vec.len, this] at hlen
      | cons _ _ => rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    wok h lb hlb
    obtain ⟨m, hm1, h⟩ := bind_eq_ok h
    obtain ⟨y, hy, e⟩ := encode_links_wrel hc hlb
    wok h b1 hb1
    rw [hy]
    exact wrel_bind (encode_set_body_wrel (with_section_rel hm (by
      simp [cedarc_kernel.wire.SECTION_LINKS, Wire.sectionLinks]) e hm1) hc hb1)
      (fun _ hz => check_policy_set_size_wrel hz h)
  · rename_i hlen
    have hT : cps'.templates = [] := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlen
      have := congrArg (·.val) hlen
      simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq] at this
      have hl := ht.length_eq
      simp at this
      rw [this] at hl
      exact List.eq_nil_of_length_eq_zero hl.symm
    simp only [hT, List.isEmpty_nil, ↓reduceIte]
    wok h b1 hb1
    exact wrel_bind (encode_set_body_wrel hm hc hb1) (fun _ hz => check_policy_set_size_wrel hz h)

end CedarcProofs
