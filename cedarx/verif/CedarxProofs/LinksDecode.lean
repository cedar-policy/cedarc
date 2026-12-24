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

import CedarxProofs.Artifact
import CedarxProofs.Shift
import CedarxProofs.LinksRun
import CedarxProofs.Build

/-!
# The kernel decoder on the links section

`Wire.encodeLinks` writes the links section of a set compiled with templates: the links digest,
the templates (each its id, effect, two slot test bytes and its block), the rows (each the link's
id, the index of its template and the UIDs of the template's slot tests) and, on the decision
kind, the forbids program. `artifact.rd_links` decodes it.

* `encodeLinks_ok`: the section as recursive functions (`tplF`, `linkF`, `uidF`).
* `rd_uid_enc`, `rd_templates_loop_enc`, `rd_rows_loop_enc`, `rd_links_enc`: the decoder on
  those bytes, after any prefix `X` of the artifact (`Shift`).
* `decode_policy_set_correct_t`: `decode_policy_set` on the bytes of `compileArtifactT`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation

namespace CedarxProofs.LinksDecode

open CedarxProofs CedarxProofs.DecodeInstr CedarxProofs.Decode CedarxProofs.Artifact
open CedarxProofs.Shift CedarxProofs.Links CedarxProofs.Pack

/-! ### `encodeLinks` as recursive functions -/

/-- One template of the links section: its block is the length of its program, then the
    program. -/
def tplF (t : PTemplate) (b : ByteArray) : Except String ByteArray :=
  ((wire% str) b t.id).bind fun b =>
    (Wire.encodeProg ByteArray.empty t.prog).bind fun pb =>
      ((wire% u32) (pushU8 (pushU8 (pushU8 b ((wire% effectCode) t.effect))
        (Wire.slotTestCode t.ptest)) (Wire.slotTestCode t.rtest)) pb.size).bind fun b =>
          .ok (pushBytes b pb)

/-- One UID of a row. -/
def uidF (u : EntityUID) (b : ByteArray) : Except String ByteArray :=
  ((wire% str) b (encName u.ty)).bind fun b => (wire% str) b u.eid

/-- One row of the links section. -/
def linkF (l : PLink) (b : ByteArray) : Except String ByteArray :=
  ((wire% str) b l.id).bind fun b => ((wire% u32) b l.tpl).bind (foldEx uidF l.uids)

/-- The end of the links section: the forbids program on the decision kind. -/
def forbF (cps : PCompiledPolicySet) (b : ByteArray) : Except String ByteArray :=
  match cps.kind, cps.forbids with
  | .full, _ => .ok b
  | .decision, some f => Wire.encodeProg b f
  | .decision, none => .error "a decision set with templates and no forbids program"

theorem encodeLinks_ok {cps : PCompiledPolicySet} {s : ByteArray}
    (h : Wire.encodeLinks cps = .ok s) :
    cps.linksDigest.size = Wire.hashSize ∧ ∃ b1 b2 b3 b4,
      (wire% u32) (pushBytes ByteArray.empty cps.linksDigest) cps.templates.length = .ok b1 ∧
      foldEx tplF cps.templates b1 = .ok b2 ∧
      (wire% u32) b2 cps.links.length = .ok b3 ∧
      foldEx linkF cps.links b3 = .ok b4 ∧
      forbF cps b4 = .ok s := by
  rw [Wire.encodeLinks] at h
  by_cases hd : cps.linksDigest.size = Wire.hashSize
  swap
  · simp only [ne_eq, hd, not_false_eq_true, ↓reduceIte] at h; cases h
  simp only [ne_eq, hd, not_true_eq_false, ↓reduceIte] at h
  refine ⟨hd, ?_⟩
  obtain ⟨b1, hb1, h⟩ := except_bind_ok h
  obtain ⟨b2, hb2, h⟩ := except_bind_ok h
  obtain ⟨b3, hb3, h⟩ := except_bind_ok h
  obtain ⟨b4, hb4, h⟩ := except_bind_ok h
  have hb2' := foldEx_of_forIn tplF _ (by
    intro t s r hr
    obtain ⟨y, hy, hr⟩ := except_bind_ok hr
    obtain ⟨z, hz, hr⟩ := except_bind_ok hr
    obtain ⟨w, hw, hr⟩ := except_bind_ok hr
    simp only [pure, Except.pure, Except.ok.injEq] at hr
    subst hr
    exact ⟨_, rfl, by simp only [tplF, hy, Except.bind, hz, hw]⟩) _ _ _ hb2
  have hb4' := foldEx_of_forIn linkF _ (by
    intro l s r hr
    obtain ⟨y, hy, hr⟩ := except_bind_ok hr
    obtain ⟨z, hz, hr⟩ := except_bind_ok hr
    obtain ⟨w, hw, hr⟩ := except_bind_ok hr
    simp only [pure, Except.pure, Except.ok.injEq] at hr
    subst hr
    have hw' := foldEx_of_forIn uidF _ (by
      intro u s r hr
      obtain ⟨y, hy, hr⟩ := except_bind_ok hr
      obtain ⟨z, hz, hr⟩ := except_bind_ok hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr
      subst hr
      exact ⟨_, rfl, by simp only [uidF, hy, Except.bind, hz]⟩) _ _ _ hw
    exact ⟨_, rfl, by simp only [linkF, hy, Except.bind, hz, hw']⟩) _ _ _ hb4
  refine ⟨b1, b2, b3, b4, hb1, hb2', hb3, hb4', ?_⟩
  unfold forbF
  exact h

/-! ### After a prefix -/

theorem foldEx_shift {α : Type} {f : α → ByteArray → Except String ByteArray}
    (hf : ∀ a X b, f a (X ++ b) = (X ++ ·) <$> f a b) :
    ∀ (l : List α) (X b : ByteArray), foldEx f l (X ++ b) = (X ++ ·) <$> foldEx f l b
  | [], X, b => rfl
  | a :: l, X, b => by
    simp only [foldEx, hf, bind_map_except, map_bind_except]
    congr 1; funext c; exact foldEx_shift hf l X c

theorem uidF_shift (u : EntityUID) (X b : ByteArray) :
    uidF u (X ++ b) = (X ++ ·) <$> uidF u b := by
  simp only [uidF, str_shift, bind_map_except, map_bind_except]

theorem linkF_shift (l : PLink) (X b : ByteArray) :
    linkF l (X ++ b) = (X ++ ·) <$> linkF l b := by
  simp only [linkF, str_shift, u32_shift, bind_map_except, map_bind_except]
  congr 1; funext c; congr 1; funext d; exact foldEx_shift (fun a => uidF_shift a) _ X d

theorem tplF_shift (t : PTemplate) (X b : ByteArray) :
    tplF t (X ++ b) = (X ++ ·) <$> tplF t b := by
  simp only [tplF, str_shift, bind_map_except, map_bind_except, pushU8_shift]
  congr 1; funext c; congr 1; funext pb
  rw [u32_shift, bind_map_except]
  congr 1; funext d
  simp only [pushBytes_shift]; rfl

/-- A program encoded from an empty buffer, appended to `X`, is its encoding after `X`. -/
theorem encodeProg_of_empty {p : PProg} {pb : ByteArray}
    (h : Wire.encodeProg ByteArray.empty p = .ok pb) (X : ByteArray) :
    Wire.encodeProg X p = .ok (pushBytes X pb) := by
  have := shift_ok (f := fun b => Wire.encodeProg b p) (fun X b => encodeProg_shift X b p) h X
  rwa [ByteArray.append_empty] at this

theorem forbF_shift (cps : PCompiledPolicySet) (X b : ByteArray) :
    forbF cps (X ++ b) = (X ++ ·) <$> forbF cps b := by
  unfold forbF
  split
  · rfl
  · exact encodeProg_shift X b _
  · rfl

/-! ### The encoders only append -/

theorem uidF_ext {u : EntityUID} {b b' : ByteArray} (h : uidF u b = .ok b') : BExt b b' := by
  obtain ⟨y, hy, h⟩ := except_bind_ok h
  exact (str_ext hy).trans (str_ext h)

theorem encodeProg_ext {b b' : ByteArray} {p : PProg} (h : Wire.encodeProg b p = .ok b') :
    BExt b b' := by
  unfold Wire.encodeProg at h
  obtain ⟨y, hy, h⟩ := except_bind_ok h
  exact (u32_ext hy).trans (encodeProgram_ext h)

theorem tplF_ext {t : PTemplate} {b b' : ByteArray} (h : tplF t b = .ok b') : BExt b b' := by
  obtain ⟨y, hy, h⟩ := except_bind_ok h
  obtain ⟨pb, -, h⟩ := except_bind_ok h
  obtain ⟨z, hz, h⟩ := except_bind_ok h
  cases h
  exact (str_ext hy).trans ((((BExt.pushU8 _ _).trans (BExt.pushU8 _ _)).trans
    (BExt.pushU8 _ _)).trans ((u32_ext hz).trans (BExt.pushBytes _ _)))

theorem linkF_ext {l : PLink} {b b' : ByteArray} (h : linkF l b = .ok b') : BExt b b' := by
  obtain ⟨y, hy, h⟩ := except_bind_ok h
  obtain ⟨z, hz, h⟩ := except_bind_ok h
  exact ((str_ext hy).trans (u32_ext hz)).trans (foldEx_ext (fun a b b' h => uidF_ext h) h)

theorem forbF_ext {cps : PCompiledPolicySet} {b b' : ByteArray} (h : forbF cps b = .ok b') :
    BExt b b' := by
  unfold forbF at h
  split at h
  · cases h; exact BExt.refl _
  · exact encodeProg_ext h
  · cases h

/-! ### UIDs -/

theorem enc_name_ok_loop_spec (b : alloc.vec.Vec Std.U8) (e : Std.Usize) (he : e.val ≤ b.length) :
    ∀ (m : Nat) (i : Std.Usize), e.val - i.val ≤ m →
      artifact.enc_name_ok_loop b e i ⦃ _ => True ⦄ := by
  intro m
  induction m with
  | zero =>
    intro i hm
    rw [artifact.enc_name_ok_loop]
    have : ¬ (i < e) := by scalar_tac
    simp [this]
  | succ m ih =>
    intro i hm
    rw [artifact.enc_name_ok_loop]
    by_cases hlt : i < e
    swap
    · simp [hlt]
    simp only [hlt, ↓reduceIte]
    step as ⟨x, hx⟩
    split
    · step as ⟨d, hd⟩
      split
      · simp
      step as ⟨j, hj⟩
      step as ⟨c, hc⟩
      split
      · split
        · simp
        · step as ⟨j2, hj2⟩
          exact ih j2 (by scalar_tac)
      · step as ⟨j2, hj2⟩
        exact ih j2 (by scalar_tac)
    · step as ⟨j, hj⟩
      exact ih j (by scalar_tac)

theorem enc_name_ok_spec (b : alloc.vec.Vec Std.U8) (o n : Std.Usize)
    (h : o.val + n.val ≤ b.length) : artifact.enc_name_ok b o n ⦃ _ => True ⦄ := by
  unfold artifact.enc_name_ok
  step as ⟨e, he⟩
  exact enc_name_ok_loop_spec b e (by scalar_tac) _ o (Nat.le_refl _)

/-- `rd_uid` on the bytes of a UID (`uidF`): it appends the UID in the layout of the arena to
    `out`, where it is held at the address of its offset (`Holds`, segment 2). -/
theorem rd_uid_enc (hplat : System.Platform.numBits = 64) (u : EntityUID) {b b' : ByteArray}
    (h : uidF u b = .ok b') {v : alloc.vec.Vec Std.U8} (hpre : Pre b' v) (pos : Std.Usize)
    (hp : pos.val = b.size) (out : alloc.vec.Vec Std.U8)
    (hout : out.length + (b'.size - b.size) + 1 ≤ Usize.max) :
    artifact.rd_uid v pos out ⦃ r => ∀ q, r.1 = .Ok q → q.val = b'.size ∧
      (∃ xs, r.2.val = out.val ++ xs) ∧ r.2.val.length = out.val.length + (b'.size - b.size) + 1 ∧
      (out.val.length < 2^30 →
        Holds 2 (toBytes r.2) (.prim (.entityUID u)) (toU32 (uidAddr out.val.length))) ⦄ := by
  obtain ⟨b1, hb1, hb2⟩ := except_bind_ok h
  have e1 : BExt b1 b' := str_ext hb2
  obtain ⟨hsz1, -⟩ := str_ok hb1
  obtain ⟨hsz2, -⟩ := str_ok hb2
  unfold artifact.rd_uid
  apply WP.spec_bind (rd_str_enc hb1 (hpre.of_ext e1) pos hp)
  rintro r hr
  rcases r with ⟨to', tn, q⟩ | e
  swap
  · simp only [WP.spec_ok]; intro q h; cases h
  obtain ⟨hto, htn, hq, hbytes, hle⟩ := hr _ _ _ rfl
  simp only
  apply WP.spec_bind (enc_name_ok_spec v to' tn hle)
  intro ok' _
  split
  swap
  · simp only [WP.spec_ok]; intro q h; cases h
  apply WP.spec_bind (rd_str_enc hb2 hpre q hq)
  rintro r hr
  rcases r with ⟨eo, en, q2⟩ | e
  swap
  · simp only [WP.spec_ok]; intro q h; cases h
  obtain ⟨heo, hen, hq2, hbytes2, hle2⟩ := hr _ _ _ rfl
  simp only
  have hvl := hpre.size_le
  obtain ⟨-, rfl⟩ := str_ok hb1
  obtain ⟨-, rfl⟩ := str_ok hb2
  simp only [size_pushBytes, size_pushU32] at hout hq2
  have hB : out.val.length + 9 + tn.val + en.val ≤ Usize.max := by
    simp only [alloc.vec.Vec.length] at hout; omega
  step with alloc.vec.Vec.push_spec out mem.TAG_UID (by omega)
    as ⟨o1, ho1⟩
  have l1 : o1.val.length = out.val.length + 1 := by rw [ho1]; simp
  step as ⟨w1, hw1⟩
  step with push_u32_spec o1 w1 (by simp only [alloc.vec.Vec.length]; omega) as ⟨o2, xs1, ho2, hxs1⟩
  have hxl1 : xs1.length = 4 := by have := congrArg List.length hxs1; simpa [le32] using this
  have l2 : o2.val.length = out.val.length + 5 := by rw [ho2]; simp [l1, hxl1] <;> omega
  step with push_bytes_spec o2 v to' tn (by simp only [alloc.vec.Vec.length]; omega)
    (by simp only [alloc.vec.Vec.length]; omega) as ⟨o3, ho3⟩
  have l3 : o3.val.length = out.val.length + 5 + tn.val := by
    rw [ho3]; simp only [List.length_append, List.length_take, List.length_drop, l2]
    simp only [alloc.vec.Vec.length] at hle; omega
  step as ⟨w2, hw2⟩
  step with push_u32_spec o3 w2 (by simp only [alloc.vec.Vec.length]; omega) as ⟨o4, xs2, ho4, hxs2⟩
  have hxl2 : xs2.length = 4 := by have := congrArg List.length hxs2; simpa [le32] using this
  have l4 : o4.val.length = out.val.length + 9 + tn.val := by rw [ho4]; simp [l3, hxl2] <;> omega
  step with push_bytes_spec o4 v eo en (by simp only [alloc.vec.Vec.length]; omega)
    (by simp only [alloc.vec.Vec.length]; omega) as ⟨o5, ho5⟩
  intro q' hq'
  simp only [core.result.Result.Ok.injEq] at hq'
  subst hq'
  refine ⟨by rw [hq2]; simp only [size_pushBytes, size_pushU32],
    ⟨mem.TAG_UID :: (xs1 ++ ((v.val.drop to'.val).take tn.val ++
      (xs2 ++ (v.val.drop eo.val).take en.val))), by rw [ho5, ho4, ho3, ho2, ho1]; simp⟩,
    by rw [ho5]; simp only [List.length_append, List.length_take, List.length_drop, l4, size_pushBytes,
      size_pushU32]; simp only [alloc.vec.Vec.length] at hle2; omega,
    fun hl => ?_⟩
  let ty : alloc.vec.Vec Std.U8 := alloc.vec.Vec.from ((v.val.drop to'.val).take tn.val) (by
    simp only [List.length_take]; scalar_tac)
  let ei : alloc.vec.Vec Std.U8 := alloc.vec.Vec.from ((v.val.drop eo.val).take en.val) (by
    simp only [List.length_take]; scalar_tac)
  have htyl : ty.length = tn.val := by
    simp only [ty, alloc.vec.Vec.length, alloc.vec.Vec.from_val, List.length_take, List.length_drop]
    simp only [alloc.vec.Vec.length] at hle; omega
  have heil : ei.length = en.val := by
    simp only [ei, alloc.vec.Vec.length, alloc.vec.Vec.from_val, List.length_take, List.length_drop]
    simp only [alloc.vec.Vec.length] at hle2; omega
  have hw1v : (toU32 w1).toNat = ty.length := by
    rw [toU32_toNat, hw1, UScalar.cast_val_eq, htyl]; scalar_tac
  have hw2v : (toU32 w2).toNat = ei.length := by
    rw [toU32_toNat, hw2, UScalar.cast_val_eq, heil]; scalar_tac
  refine holds_uid (buf := out) (ty := ty) (eid := ei) (ys1 := xs1) (ys2 := xs2) (w1 := toU32 w1)
    (w2 := toU32 w2) (uidAddr_val hl) hl ?_ hxs1 hw1v hxs2 hw2v ?_ ?_
  · rw [ho5, ho4, ho3, ho2, ho1]
    simp only [ty, ei, alloc.vec.Vec.from_val, List.append_assoc, List.cons_append,
      List.nil_append, List.singleton_append]
  · simp only [ty, alloc.vec.Vec.from_val]; exact hbytes
  · simp only [ei, alloc.vec.Vec.from_val]; exact hbytes2

/-! ### Programs of the links section -/

/-- The packed program `compileProg` makes of the assembled `cp`, with `n` result slots. -/
def progOf (ets : EntitySchema) (cp : CompiledProg) (n : Nat) : PProg :=
  { prog := (toPackedProg (resolveHints ets cp)).1, arena := (toPackedProg (resolveHints ets cp)).2,
    nres := n }

/-- The literal kinds of the resolved `cp` (`Decode.decode_correct`'s hypothesis). -/
def LitKinds (ets : EntitySchema) (cp : CompiledProg) : Prop :=
  ∀ i ∈ (resolveHints ets cp).instrs.toList, LitKind (resolveHints ets cp).lits i

/-- `p` is the packed program of some assembled program. -/
def ProgSrc (ets : EntitySchema) (p : PProg) : Prop :=
  ∃ cp, p = progOf ets cp p.nres ∧ LitKinds ets cp

/-- What a decoded program `rp` of the links section is, for every assembled `cp` the packed
    program `p` is made of. -/
def ProgFor (ets : EntitySchema) (p : PProg) (rp : prog.Program) : Prop :=
  ∀ cp, p = progOf ets cp p.nres → LitKinds ets cp → ProgOK (resolveHints ets cp) rp

theorem encodeProg_progOf {ets : EntitySchema} {cp : CompiledProg} {n : Nat} {b b' : ByteArray}
    (h : Wire.encodeProg b (progOf ets cp n) = .ok b') :
    n < 2^32 ∧ Wire.encodeProgram (pushU32 b n.toUInt32)
      (toPacked ⟨(resolveHints ets cp).instrs, (resolveHints ets cp).lits⟩).1
      (toPacked ⟨(resolveHints ets cp).instrs, (resolveHints ets cp).lits⟩).2 = .ok b' := by
  unfold Wire.encodeProg at h
  obtain ⟨c1, hc1, h⟩ := except_bind_ok h
  obtain ⟨hn, rfl⟩ := u32_ok hc1
  exact ⟨hn, h⟩

/-- `rd_prog` on the bytes of a program of the links section. -/
theorem rd_prog_src (hplat : System.Platform.numBits = 64) {ets : EntitySchema} {p : PProg}
    {b b' : ByteArray} (henc : Wire.encodeProg b p = .ok b') (hsrc : ProgSrc ets p)
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size)
    (nresU : Std.Usize) (hnu : nresU.val = p.nres) :
    artifact.rd_prog v pos nresU ⦃ r => ∀ rp q, r = .Ok (rp, q) →
      q.val = b'.size ∧ ProgFor ets p rp ⦄ := by
  obtain ⟨cp0, hcp0, hk0⟩ := hsrc
  have henc0 := henc
  rw [hcp0] at henc0
  obtain ⟨hn, henc'⟩ := encodeProg_progOf henc0
  obtain ⟨x, hx, hpost⟩ := of_spec (rd_prog_enc hplat (cp := resolveHints ets cp0) hk0 henc' hn h
    pos hp nresU hnu)
  rw [hx, WP.spec_ok]
  intro rp q hr
  obtain ⟨hq, -⟩ := hpost rp q hr
  refine ⟨hq, fun cp hcp hk => ?_⟩
  rw [hcp] at henc
  obtain ⟨hn', henc''⟩ := encodeProg_progOf henc
  have h2 := rd_prog_enc hplat (cp := resolveHints ets cp) hk henc'' hn' h pos hp nresU hnu
  rw [hx, WP.spec_ok] at h2
  exact (h2 rp q hr).2

/-! ### Templates -/

/-- The decoded template `kt` is the compiled template `ct`: its effect, its slot tests, and its
    block (`ProgFor`). -/
def TplR (ets : EntitySchema) (ct : PTemplate) (kt : links.KTemplate) : Prop :=
  kt.effect.val = effNat ct.effect ∧ KTestR kt ct ∧ ProgFor ets ct.prog kt.prog

theorem slotTestCode_toNat (t : SlotTest) : (Wire.slotTestCode t).toNat = testNat t := by
  cases t <;> rfl

theorem testNat_le (t : SlotTest) : testNat t ≤ 2 := by cases t <;> simp [testNat]

theorem rd_templates_loop_enc (hplat : System.Platform.numBits = 64) (ets : EntitySchema)
    (v : alloc.vec.Vec Std.U8) (n : Std.Usize) :
    ∀ (qs : List PTemplate) (b b' : ByteArray) (ts : alloc.vec.Vec links.KTemplate) (pp i : Std.Usize),
    foldEx tplF qs b = .ok b' → Pre b' v → pp.val = b.size →
    n.val = i.val + qs.length → ts.val.length = i.val →
    (∀ ct ∈ qs, ct.prog.nres = 1 ∧ ProgSrc ets ct.prog) →
    artifact.rd_templates_loop v n ts pp i ⦃ r => ∀ ts' q, r = .Ok (ts', q) →
      q.val = b'.size ∧ ∃ new, ts'.val = ts.val ++ new ∧ List.Forall₂ (TplR ets) qs new ⦄
  | [], b, b', ts, pp, i, henc, h, hp, hn, hts, _ => by
    cases henc
    unfold artifact.rd_templates_loop
    ite_else
    simp only [WP.spec_ok]
    intro ts' q hq; cases hq
    exact ⟨hp, [], by simp, .nil⟩
  | ct :: qs, b, b', ts, pp, i, henc, h, hp, hn, hts, hsrc => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    have h1 : Pre b1 v := h.of_ext (foldEx_ext (fun a b b' h => tplF_ext h) hr)
    unfold tplF at hb1
    obtain ⟨b0, hb0, hb1'⟩ := except_bind_ok hb1
    obtain ⟨pb, hpb, hb1'⟩ := except_bind_ok hb1'
    obtain ⟨bu, hbu, hb1'⟩ := except_bind_ok hb1'
    obtain ⟨hpbs, rfl⟩ := u32_ok hbu
    cases hb1'
    have hprog := encodeProg_of_empty hpb (pushU32 (pushU8 (pushU8 (pushU8 b0
      ((wire% effectCode) ct.effect)) (Wire.slotTestCode ct.ptest)) (Wire.slotTestCode ct.rtest))
      pb.size.toUInt32)
    have eP : BExt (pushU8 (pushU8 (pushU8 b0 ((wire% effectCode) ct.effect))
        (Wire.slotTestCode ct.ptest)) (Wire.slotTestCode ct.rtest))
        (pushBytes (pushU32 (pushU8 (pushU8 (pushU8 b0 ((wire% effectCode) ct.effect))
          (Wire.slotTestCode ct.ptest)) (Wire.slotTestCode ct.rtest)) pb.size.toUInt32) pb) :=
      (BExt.pushU32 _ _).trans (BExt.pushBytes _ _)
    simp at hn
    obtain ⟨hn1, hsrc1⟩ := hsrc ct (by simp)
    unfold artifact.rd_templates_loop
    ite_then
    apply WP.spec_bind (rd_string_enc hb0 (h1.of_ext ((((BExt.pushU8 _ _).trans (BExt.pushU8 _ _)).trans
      (BExt.pushU8 _ _)).trans eP)) pp hp)
    rintro r hr1
    rcases r with ⟨bs, q⟩ | e
    swap
    · rsimp; intro ts' q h; cases h
    obtain ⟨-, hq⟩ := hr1 _ _ rfl
    rsimp
    apply WP.spec_bind (rd_byte_enc (h1.of_ext (((BExt.pushU8 _ _).trans (BExt.pushU8 _ _)).trans eP)) q hq)
    rintro r ⟨y, q2, rfl, hy, hq2⟩
    rsimp
    have hyv : y.val = effNat ct.effect := by rw [toU8_val hy, effectCode_toNat]
    have hle : effNat ct.effect ≤ 1 := by cases ct.effect <;> simp [effNat]
    ite_else
    apply WP.spec_bind (rd_byte_enc (h1.of_ext ((BExt.pushU8 _ _).trans eP)) q2
      (by rw [hq2, size_pushU8]))
    rintro r ⟨y2, q3, rfl, hy2, hq3⟩
    rsimp
    have hy2v : y2.val = testNat ct.ptest := by rw [toU8_val hy2, slotTestCode_toNat]
    have hIN : links.TEST_IN.val = 2 := by unfold links.TEST_IN; rfl
    have := testNat_le ct.ptest
    ite_else
    apply WP.spec_bind (rd_byte_enc (h1.of_ext eP) q3 (by simp only [hq3, size_pushU8]))
    rintro r ⟨y3, q4, rfl, hy3, hq4⟩
    rsimp
    have hy3v : y3.val = testNat ct.rtest := by rw [toU8_val hy3, slotTestCode_toNat]
    have hrt : artifact.rtest_ok y2 y3 ⦃ _ => True ⦄ := by
      unfold artifact.rtest_ok; split
      · split <;> simp
      · simp
    apply WP.spec_bind hrt
    intro ok' _
    split
    swap
    · simp only [WP.spec_ok]; intro ts' q h; cases h
    apply WP.spec_bind (rd_word_enc (h1.of_ext (BExt.pushBytes _ _)) q4
      (by simp only [hq4, size_pushU8]))
    rintro r ⟨yl, ql, rfl, hyl, hql⟩
    rsimp
    have hylv : yl.val = pb.size := by rw [toU32_val hyl]; exact UInt32.toNat_ofNat_of_lt' hpbs
    have hvl := h1.size_le
    simp only [size_pushBytes, size_pushU32, size_pushU8] at hvl hql
    simp only [lift, Std.bind_ok]
    have hcast : (UScalar.cast .Usize yl : Std.Usize).val = pb.size := by
      rw [U32.cast_Usize_val_eq, hylv]
    step as ⟨d, hd⟩
    ite_else
    apply WP.spec_bind (rd_prog_src hplat (ets := ets) hprog hsrc1 h1 ql
      (by simp only [hql, size_pushU32, size_pushU8]) 1#usize (by rw [hn1]; rfl))
    rintro r hr2
    rcases r with ⟨rp, q5⟩ | e
    swap
    · rsimp; intro ts' q h; cases h
    obtain ⟨hq5, hrp⟩ := hr2 rp q5 rfl
    rsimp
    simp only [size_pushBytes, size_pushU32, size_pushU8] at hq5
    step as ⟨e5, he5⟩
    ite_else
    have hl : ts.length < Usize.max := by scalar_tac
    step with alloc.vec.Vec.push_spec ts _ hl as ⟨ts1, hts1⟩
    step as ⟨i1, hi1⟩
    apply spec_mono (rd_templates_loop_enc hplat ets v n qs _ b' ts1 q5 i1 hr h
      (by simp only [hq5, size_pushBytes, size_pushU32, size_pushU8]) (by scalar_tac)
      (by simp [hts1, hts]; scalar_tac) (fun c hc => hsrc c (by simp [hc])))
    intro r hr' ts' q' hq'
    obtain ⟨e1, new, e2, e3⟩ := hr' ts' q' hq'
    refine ⟨e1, { id := bs, effect := y, ptest := y2, rtest := y3, prog := rp } :: new,
      by rw [e2, hts1]; simp, .cons ⟨hyv, ⟨hy2v, hy3v⟩, hrp⟩ e3⟩

/-! ### Rows -/

/-- The UIDs of a row: one for each slot test of its template, principal first. -/
def RowShape (ct : PTemplate) (row : PLink) : Prop :=
  ∃ pu ru : Option EntityUID, row.uids = pu.toList ++ ru.toList ∧
    (pu.isSome ↔ ct.ptest ≠ .none) ∧ (ru.isSome ↔ ct.rtest ≠ .none)

theorem puOf_shape {ct : PTemplate} {row : PLink} {pu ru : Option EntityUID}
    (h : row.uids = pu.toList ++ ru.toList) (hp : pu.isSome ↔ ct.ptest ≠ .none) :
    puOf ct row = pu := by
  unfold puOf
  split
  · rename_i he
    cases pu with
    | none => rfl
    | some p => exact absurd he (hp.1 rfl)
  · rename_i he
    cases pu with
    | none => exact absurd (hp.2 he) (by simp)
    | some p => simp [h]

theorem ruOf_shape {ct : PTemplate} {row : PLink} {pu ru : Option EntityUID}
    (h : row.uids = pu.toList ++ ru.toList) (hp : pu.isSome ↔ ct.ptest ≠ .none) :
    ruOf ct row = ru := by
  unfold ruOf
  split
  · rename_i he
    cases pu with
    | none => cases ru <;> simp [h]
    | some p => exact absurd he (hp.1 rfl)
  · rename_i he
    cases pu with
    | none => exact absurd (hp.2 he) (by simp)
    | some p => cases ru <;> simp [h]

/-- The decoded link `kl` is the row `row`: its template index and its UIDs. -/
def RowR (tps : List PTemplate) (row : PLink) (kl : links.KLink) : Prop :=
  kl.tpl.val = row.tpl ∧ ∃ ct, tps[row.tpl]? = some ct ∧ KLinkR kl ct row

theorem foldEx_append {α : Type} (f : α → ByteArray → Except String ByteArray) :
    ∀ (l1 l2 : List α) (b : ByteArray), foldEx f (l1 ++ l2) b = (foldEx f l1 b).bind (foldEx f l2)
  | [], l2, b => rfl
  | a :: l1, l2, b => by
    simp only [List.cons_append, foldEx]
    cases f a b with
    | error e => rfl
    | ok c => exact foldEx_append f l1 l2 c

/-- `rd_slot_uid` on the UID of a slot test, or on nothing for `TEST_NONE`. -/
theorem rd_slot_uid_enc (hplat : System.Platform.numBits = 64) (T : SlotTest) (test : Std.U8)
    (ht : test.val = testNat T) (o : Option EntityUID) (ho : o.isSome ↔ T ≠ .none)
    {b b' : ByteArray} (h : foldEx uidF o.toList b = .ok b') {v : alloc.vec.Vec Std.U8}
    (hpre : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size) (out : alloc.vec.Vec Std.U8)
    (hout : out.length + (b'.size - b.size) + 1 ≤ Usize.max) :
    artifact.rd_slot_uid v pos test out ⦃ r => ∀ q, r.1 = .Ok q → q.val = b'.size ∧
      (∃ xs, r.2.val = out.val ++ xs) ∧
      r.2.val.length ≤ out.val.length + (b'.size - b.size) + 1 ∧
      (∀ u, o = some u → out.val.length < 2^30 →
        Holds 2 (toBytes r.2) (.prim (.entityUID u)) (toU32 (uidAddr out.val.length))) ⦄ := by
  unfold artifact.rd_slot_uid
  cases o with
  | none =>
    have hT : T = .none := by simpa using ho
    rw [ite_eq_left_of_eq_true _ _ (eq_true ((test_none_iff ht).2 hT))]
    simp only [Option.toList_none, foldEx] at h
    cases h
    simp only [WP.spec_ok]
    intro q hq
    simp only [core.result.Result.Ok.injEq] at hq
    subst hq
    exact ⟨hp, ⟨[], by simp⟩, by omega, fun u hu => by cases hu⟩
  | some u =>
    have hT : T ≠ .none := by simpa using ho
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hT ((test_none_iff ht).1 e)))]
    simp only [Option.toList_some, foldEx] at h
    obtain ⟨c, hc, hcc⟩ := except_bind_ok h
    cases hcc
    apply WP.spec_mono (rd_uid_enc hplat u hc hpre pos hp out hout)
    intro r hr q hq
    obtain ⟨e1, e2, e3, e4⟩ := hr q hq
    exact ⟨e1, e2, by omega, fun u' hu' hl => by cases hu'; exact e4 hl⟩

theorem vec_eq_spec (a b : alloc.vec.Vec Std.U8) : artifact.vec_eq a b ⦃ _ => True ⦄ := by
  unfold artifact.vec_eq
  dsimp only
  split
  · exact WP.spec_mono (bytes_eq_spec a 0#usize b 0#usize _) (fun _ _ => True.intro)
  · simp

theorem rd_rows_loop_enc (hplat : System.Platform.numBits = 64) (ets : EntitySchema)
    (v : alloc.vec.Vec Std.U8) (n : Std.Usize) (ts : alloc.vec.Vec links.KTemplate)
    (tps : List PTemplate) (hts : List.Forall₂ (TplR ets) tps ts.val)
    (ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (effects : alloc.vec.Vec Std.U8) (base : Std.Usize)
    (hbn : base.val + n.val ≤ ids.val.length) (heff : effects.val.length = ids.val.length) :
    ∀ (qs : List PLink) (b b' : ByteArray) (ls : alloc.vec.Vec links.KLink) (pp k : Std.Usize),
    foldEx linkF qs b = .ok b' → Pre b' v → pp.val = b.size →
    n.val = k.val + qs.length → ls.val.length = k.val →
    (∀ row ∈ qs, ∃ ct, tps[row.tpl]? = some ct ∧ RowShape ct row) →
    artifact.rd_rows_loop v n ts ids effects base ls pp k ⦃ r => ∀ ls' q, r = .Ok (ls', q) →
      q.val = b'.size ∧ ∃ new, ls'.val = ls.val ++ new ∧ List.Forall₂ (RowR tps) qs new ⦄
  | [], b, b', ls, pp, k, henc, h, hp, hn, hls, _ => by
    cases henc
    unfold artifact.rd_rows_loop
    ite_else
    simp only [WP.spec_ok]
    intro ls' q hq; cases hq
    exact ⟨hp, [], by simp, .nil⟩
  | row :: qs, b, b', ls, pp, k, henc, h, hp, hn, hls, hrows => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    have h1 : Pre b1 v := h.of_ext (foldEx_ext (fun a b b' h => linkF_ext h) hr)
    unfold linkF at hb1
    obtain ⟨b0, hb0, hb1'⟩ := except_bind_ok hb1
    obtain ⟨b2, hb2, hb3⟩ := except_bind_ok hb1'
    obtain ⟨hl2, rfl⟩ := u32_ok hb2
    have eU : BExt (pushU32 b0 row.tpl.toUInt32) b1 := foldEx_ext (fun a b b' h => uidF_ext h) hb3
    simp at hn
    obtain ⟨ct, hct, pu, ru, hshape, hpu, hru⟩ := hrows row (by simp)
    obtain ⟨kt, hkt, hTR⟩ := Cedarc.Proof.forall₂_getElem? hts hct
    have hb0' := (str_ok hb0).2
    unfold artifact.rd_rows_loop
    ite_then
    apply WP.spec_bind (rd_string_enc hb0 (h1.of_ext ((BExt.pushU32 _ _).trans eU)) pp hp)
    rintro r hr1
    rcases r with ⟨bs, q⟩ | e
    swap
    · rsimp; intro ls' q h; cases h
    obtain ⟨-, hq⟩ := hr1 _ _ rfl
    rsimp
    apply WP.spec_bind (rd_word_enc (h1.of_ext eU) q hq)
    rintro r ⟨y, q1, rfl, hy, hq1⟩
    rsimp
    have hyv : y.val = row.tpl := by rw [toU32_val hy]; exact UInt32.toNat_ofNat_of_lt' hl2
    have htl : row.tpl < ts.val.length := by
      have := (List.getElem?_eq_some_iff.1 hkt).1; exact this
    simp only [lift, Std.bind_ok]
    have hcast : (UScalar.cast .Usize y : Std.Usize).val = row.tpl := by
      rw [U32.cast_Usize_val_eq, hyv]
    ite_else
    step as ⟨t, htt⟩
    have hkt' : t = kt := by
      rw [htt]; have := List.getElem?_eq_some_iff.1 hkt
      simp only [hcast]; exact this.2
    subst hkt'
    obtain ⟨-, hKT, -⟩ := hTR
    have hb1size := (h1.size_le)
    rw [hshape, foldEx_append] at hb3
    obtain ⟨bA, hbA, hbB⟩ := except_bind_ok hb3
    have eA : BExt bA b1 := foldEx_ext (fun a b b' h => uidF_ext h) hbB
    have e0A : BExt (pushU32 b0 row.tpl.toUInt32) bA := foldEx_ext (fun a b b' h => uidF_ext h) hbA
    have hb0s : 8 ≤ (pushU32 b0 row.tpl.toUInt32).size := by
      rw [size_pushU32, hb0', size_pushBytes, size_pushU32]; omega
    have hvl := h1.size_le
    have hAl := e0A.size_le
    have hBl := eA.size_le
    have hvmax : v.val.length ≤ Usize.max := v.property
    simp only [alloc.vec.Vec.length] at hvl
    apply WP.spec_bind (rd_slot_uid_enc hplat ct.ptest t.ptest hKT.1 pu hpu hbA (h1.of_ext eA) q1
      (by rw [hq1, size_pushU32]) (alloc.vec.Vec.new Std.U8)
      (by have : (alloc.vec.Vec.new Std.U8).length = 0 := rfl
          omega))
    rintro ⟨r2, uidsA⟩ hr2
    rcases r2 with qA | e
    swap
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    obtain ⟨eqA, ⟨xsA, hxsA⟩, hlenA, hholdA⟩ := hr2 qA rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
    have hnew : (alloc.vec.Vec.new Std.U8).val = [] := rfl
    simp only [hnew, List.nil_append, List.length_nil, Nat.zero_add] at hxsA hlenA hholdA
    have hres : ∃ rs : Std.Usize, (if t.rtest != links.TEST_NONE then
        Std.Result.ok (alloc.vec.Vec.len uidsA) else Std.Result.ok 0#usize) = Std.Result.ok rs ∧
        (ct.rtest ≠ .none → rs.val = uidsA.val.length) := by
      split
      · exact ⟨_, rfl, fun _ => by simp⟩
      · rename_i hne
        refine ⟨_, rfl, fun hr => absurd ?_ hne⟩
        simp only [bne_iff_ne, ne_eq]
        exact fun e => hr ((test_none_iff hKT.2).1 e)
    obtain ⟨rs, hrs, hrsv⟩ := hres
    rw [hrs, Std.bind_ok]
    apply WP.spec_bind (rd_slot_uid_enc hplat ct.rtest t.rtest hKT.2 ru hru hbB h1 qA eqA uidsA
      (by simp only [alloc.vec.Vec.length] at hlenA ⊢; omega))
    rintro ⟨r3, uids1⟩ hr3
    rcases r3 with qB | e
    swap
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    obtain ⟨eqB, ⟨xsB, hxsB⟩, hlenB, hholdB⟩ := hr3 qB rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
    rw [seg_max_eq, Std.bind_ok]
    split
    · simp only [WP.spec_ok]; intro ls' q h; cases h
    rename_i hseg
    have hseg' : uids1.val.length < 2^30 := by
      have h' := hseg
      simp only [ge_iff_le, not_le] at h'
      scalar_tac
    have hAlt : uidsA.val.length < 2^30 := by
      have : uids1.val.length = uidsA.val.length + xsB.length := by rw [hxsB]; simp
      omega
    step as ⟨i5, hi5⟩
    step as ⟨vv, hvv⟩
    apply WP.spec_bind (vec_eq_spec vv bs)
    intro bq _
    split
    swap
    · simp only [WP.spec_ok]; intro ls' q h; cases h
    step as ⟨ef, hef⟩
    split
    · simp only [WP.spec_ok]; intro ls' q h; cases h
    have hl : ls.length < Usize.max := by scalar_tac
    step with alloc.vec.Vec.push_spec ls _ hl as ⟨ls1, hls1⟩
    step as ⟨k1, hk1⟩
    apply spec_mono (rd_rows_loop_enc hplat ets v n ts tps hts ids effects base hbn heff qs _ b' ls1 qB k1
      hr h eqB (by scalar_tac) (by simp [hls1, hls]; scalar_tac)
      (fun r hr => hrows r (by simp [hr])))
    intro r hr' ls' q' hq'
    obtain ⟨e1, new, e2, e3⟩ := hr' ls' q' hq'
    refine ⟨e1, { tpl := y, uids := uids1, principal := 0#usize, resource := rs } :: new,
      by rw [e2, hls1]; simp, .cons ⟨hyv, ct, hct, ?_, ?_⟩ e3⟩
    · intro hp
      obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.1 (hpu.2 hp)
      refine ⟨p, by rw [puOf_shape hshape hpu, hp'], by simp, ?_⟩
      exact Holds.app (by decide) (hholdA p hp' (by decide)) hxsB
    · intro hr
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 (hru.2 hr)
      refine ⟨r', by rw [ruOf_shape hshape hpu, hr'], ?_, ?_⟩
      · rw [hrsv hr]; exact hAlt
      · simp only [hrsv hr]; exact hholdB r' hr' hAlt

/-! ### The links section -/

/-- The decoded links `lk` are those of the compiled set `cps`: its templates (`TplR`), its rows
    (`RowR`) and, on the decision kind, its forbids program. -/
def LinksOK (ets : EntitySchema) (cps : PCompiledPolicySet) (lk : links.KLinks) : Prop :=
  List.Forall₂ (TplR ets) cps.templates lk.templates.val ∧
  List.Forall₂ (RowR cps.templates) cps.links lk.links.val ∧
  (match cps.kind with
   | .full => lk.forbids = none
   | .decision => ∃ f kf, cps.forbids = some f ∧ lk.forbids = some kf ∧ ProgFor ets f kf)

theorem kind_byte_decision (k : Kind) :
    (⟨BitVec.ofNat 8 (kindNat k)⟩ : Std.U8) = artifact.KIND_DECISION ↔ k = .decision := by
  have hD : artifact.KIND_DECISION.val = 1 := by unfold artifact.KIND_DECISION; rfl
  cases k
  · constructor
    · intro e; have := congrArg UScalar.val e; rw [hD] at this; exact absurd this (by decide)
    · intro e; cases e
  · constructor
    · intro _; rfl
    · intro _; apply UScalar.eq_of_val_eq; rw [hD]; rfl

theorem rd_forbids_enc (hplat : System.Platform.numBits = 64) (ets : EntitySchema)
    {cps : PCompiledPolicySet} {b b' : ByteArray} (h : forbF cps b = .ok b')
    (hsrc : ∀ f, cps.forbids = some f → f.nres = 1 ∧ ProgSrc ets f)
    {v : alloc.vec.Vec Std.U8} (hpre : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size) :
    artifact.rd_forbids v pos ⟨BitVec.ofNat 8 (kindNat cps.kind)⟩ ⦃ r => ∀ fo q, r = .Ok (fo, q) →
      q.val = b'.size ∧
      (match cps.kind with
       | .full => fo = none
       | .decision => ∃ f kf, cps.forbids = some f ∧ fo = some kf ∧ ProgFor ets f kf) ⦄ := by
  unfold artifact.rd_forbids
  unfold forbF at h
  cases hk : cps.kind with
  | full =>
    rw [hk] at h
    have : ¬ ((⟨BitVec.ofNat 8 (kindNat .full)⟩ : Std.U8) = artifact.KIND_DECISION) :=
      fun e => by have := (kind_byte_decision .full).1 e; cases this
    simp only at h; cases h
    simp only [this, ↓reduceIte, WP.spec_ok]
    intro fo q hq
    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact ⟨hp, rfl⟩
  | decision =>
    rw [hk] at h
    have : (⟨BitVec.ofNat 8 (kindNat .decision)⟩ : Std.U8) = artifact.KIND_DECISION :=
      (kind_byte_decision .decision).2 rfl
    simp only [this, ↓reduceIte]
    cases hf : cps.forbids with
    | none => rw [hf] at h; cases h
    | some f =>
      rw [hf] at h
      simp only at h
      obtain ⟨hn1, hs⟩ := hsrc f hf
      apply WP.spec_bind (rd_prog_src hplat h hs hpre pos hp 1#usize (by rw [hn1]; rfl))
      rintro r hr
      rcases r with ⟨rp, q⟩ | e
      · obtain ⟨hq, hrp⟩ := hr rp q rfl
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair,
          WP.spec_ok]
        intro fo q' hq'
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hq'
        obtain ⟨rfl, rfl⟩ := hq'
        exact ⟨hq, f, rp, rfl, rfl, hrp⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]

theorem empty_pushBytes (d : ByteArray) : pushBytes ByteArray.empty d = d := by
  apply ByteArray.ext; simp [pushBytes, ByteArray.data_append]

/-- **The links section.** `rd_links` on the bytes `encodeLinks cps` writes, after the bytes `X`
    of the artifact before them, returns the links of `cps` (`LinksOK`), if it returns. -/
theorem rd_links_enc (hplat : System.Platform.numBits = 64) (ets : EntitySchema)
    {cps : PCompiledPolicySet} {s : ByteArray} (hs : Wire.encodeLinks cps = .ok s)
    (hsrcT : ∀ ct ∈ cps.templates, ct.prog.nres = 1 ∧ ProgSrc ets ct.prog)
    (hrows : ∀ row ∈ cps.links, ∃ ct, cps.templates[row.tpl]? = some ct ∧ RowShape ct row)
    (hsrcF : ∀ f, cps.forbids = some f → f.nres = 1 ∧ ProgSrc ets f)
    {X : ByteArray} (hX : 8 ≤ X.size) {v : alloc.vec.Vec Std.U8} (hpre : Pre (X ++ s) v)
    (o n : Std.Usize) (ho : o.val = X.size) (hn : n.val = s.size)
    (ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (effs : alloc.vec.Vec Std.U8)
    (heffs : effs.val.length = ids.val.length) :
    artifact.rd_links v o n ⟨BitVec.ofNat 8 (kindNat cps.kind)⟩ ids effs ⦃ r => ∀ lk, r = .Ok lk →
      LinksOK ets cps lk ∧ lk.links.val.length = cps.links.length ⦄ := by
  obtain ⟨hdg, b1, b2, b3, b4, hb1, hb2, hb3, hb4, hb5⟩ := encodeLinks_ok hs
  rw [empty_pushBytes] at hb1
  -- after the prefix
  have a1 := shift_ok (f := fun b => (wire% u32) b cps.templates.length)
    (fun X b => u32_shift X b _) hb1 X
  have a2 := shift_ok (f := foldEx tplF cps.templates)
    (fun X b => foldEx_shift (fun a => tplF_shift a) _ X b) hb2 X
  have a3 := shift_ok (f := fun b => (wire% u32) b cps.links.length)
    (fun X b => u32_shift X b _) hb3 X
  have a4 := shift_ok (f := foldEx linkF cps.links)
    (fun X b => foldEx_shift (fun a => linkF_shift a) _ X b) hb4 X
  have a5 := shift_ok (f := forbF cps) (fun X b => forbF_shift cps X b) hb5 X
  have e5 : BExt (X ++ b4) (X ++ s) := forbF_ext a5
  have e4 : BExt (X ++ b3) (X ++ s) := (foldEx_ext (fun a b b' h => linkF_ext h) a4).trans e5
  have e3 : BExt (X ++ b2) (X ++ s) := (u32_ext a3).trans e4
  have e2 : BExt (X ++ b1) (X ++ s) := (foldEx_ext (fun a b b' h => tplF_ext h) a2).trans e3
  obtain ⟨hl1, hb1'⟩ := u32_ok a1
  obtain ⟨hl3, hb3'⟩ := u32_ok a3
  have hd32 : cps.linksDigest.size = 32 := hdg
  have hXs : (X ++ s).size = X.size + s.size := by simp [ByteArray.size_append]
  have hsl := (hpre.size_le)
  have hsb : 36 ≤ s.size := by
    have := e2.size_le; rw [hb1', size_pushU32, ByteArray.size_append, hd32] at this
    rw [hXs] at this; omega
  have hvmax : v.val.length ≤ Usize.max := v.property
  unfold artifact.rd_links
  have hLn : artifact.HASH_LEN.val = 32 := by unfold artifact.HASH_LEN; rfl
  ite_else
  simp only [with_capacity_eq_new]
  step with push_bytes_spec (alloc.vec.Vec.new Std.U8) v o artifact.HASH_LEN
    (by simp only [alloc.vec.Vec.length] at hsl ⊢; rw [hXs] at hsl; omega)
    (by have : (alloc.vec.Vec.new Std.U8).length = 0 := rfl
        rw [this, hLn]; scalar_tac) as ⟨dg, hdgv⟩
  step as ⟨i, hi⟩
  have hi' : i.val = (X ++ cps.linksDigest).size := by
    rw [hi, ho, hLn, ByteArray.size_append, hd32]
  rw [hb1'] at e2
  apply WP.spec_bind (rd_count_enc (hpre.of_ext e2) i hi')
  rintro r hr
  rcases r with ⟨nt, p⟩ | e
  swap
  · rsimp; intro lk h; cases h
  obtain ⟨hnt, hp⟩ := hr _ _ rfl
  rsimp
  split
  · simp only [WP.spec_ok]; intro lk h; cases h
  have hnt' : nt.val = cps.templates.length := by rw [hnt]; exact UInt32.toNat_ofNat_of_lt' hl1
  apply WP.spec_bind (rd_templates_loop_enc hplat ets v nt cps.templates (X ++ b1) (X ++ b2)
    (alloc.vec.Vec.new _) p 0#usize a2 (hpre.of_ext e3)
    (by rw [hp, hb1', size_pushU32]) (by have h0 : (0#usize : Std.Usize).val = 0 := rfl; omega)
    (by simp) hsrcT)
  rintro r hr
  rcases r with ⟨ts, p1⟩ | e
  swap
  · rsimp; intro lk h; cases h
  obtain ⟨hp1, newT, hts, hFT⟩ := hr _ _ rfl
  simp only [alloc.vec.Vec.new, List.nil_append] at hts
  rsimp
  rw [hb3'] at e4
  apply WP.spec_bind (rd_count_enc (hpre.of_ext e4) p1 hp1)
  rintro r hr
  rcases r with ⟨nl, p2⟩ | e
  swap
  · rsimp; intro lk h; cases h
  obtain ⟨hnl, hp2⟩ := hr _ _ rfl
  rsimp
  have hnl' : nl.val = cps.links.length := by rw [hnl]; exact UInt32.toNat_ofNat_of_lt' hl3
  split
  · simp only [WP.spec_ok]; intro lk h; cases h
  rename_i hnle
  unfold artifact.rd_rows
  have hle' : nl.val ≤ ids.val.length := by
    have := hnle; simp only [gt_iff_lt, not_lt] at this
    have h2 : (alloc.vec.Vec.len ids).val = ids.val.length := by simp
    have h3 : nl.val ≤ (alloc.vec.Vec.len ids).val := this
    omega
  step as ⟨base, hbase⟩
  have hbase' : base.val + nl.val ≤ ids.val.length := by
    have h2 : (alloc.vec.Vec.len ids).val = ids.val.length := by simp
    omega
  have hFT' : List.Forall₂ (TplR ets) cps.templates ts.val := by rw [hts]; exact hFT
  apply WP.spec_bind (rd_rows_loop_enc hplat ets v nl ts cps.templates hFT' ids effs base
    hbase' heffs cps.links (X ++ b3) (X ++ b4) (alloc.vec.Vec.new _) p2 0#usize
    a4 (hpre.of_ext e5) (by rw [hp2, hb3', size_pushU32])
    (by have h0 : (0#usize : Std.Usize).val = 0 := rfl; omega) (by simp) hrows)
  rintro r hr
  rcases r with ⟨ls, p3⟩ | e
  swap
  · rsimp; intro lk h; cases h
  obtain ⟨hp3, newL, hls, hFL⟩ := hr _ _ rfl
  simp only [alloc.vec.Vec.new, List.nil_append] at hls
  rsimp
  apply WP.spec_bind (rd_forbids_enc hplat ets a5 hsrcF hpre p3 hp3)
  rintro r hr
  rcases r with ⟨fo, p4⟩ | e
  swap
  · rsimp; intro lk h; cases h
  obtain ⟨hp4, hfo⟩ := hr _ _ rfl
  rsimp
  step as ⟨i2, hi2⟩
  split
  · simp only [WP.spec_ok]; intro lk h; cases h
  simp only [WP.spec_ok]
  intro lk hlk
  cases hlk
  refine ⟨⟨hFT', by rw [hls]; exact hFL, ?_⟩, by rw [hls]; exact hFL.length_eq.symm⟩
  exact hfo

/-! ### The programs `compileSetT` writes -/

/-- The main program of `compilePolicySet`: the code of `kind` assembles to `cp`, and the program
    is the packed `cp`. -/
theorem compilePolicySet_pathOK {ps : Policies} {schema : Schema} {kind : Kind} {c : PCompiledPolicySet}
    (h : compilePolicySet ps schema kind .dispatch = .ok c) :
    ∃ cp, PathOK schema ps kind cp ∧ c.prog = progOf schema.ets cp (nresOf ps kind) := by
  obtain ⟨-, -, ms, hms, hprog⟩ := Proof.compilePolicySet_inv h
  cases kind with
  | full =>
    obtain ⟨cpF, hasF, -, hFeq⟩ := Proof.compileProg_inv (Proof.fullProg_det hprog)
    exact ⟨cpF, ⟨ms, hms, hasF⟩, hFeq⟩
  | decision =>
    obtain ⟨cpD, hasD, -, hDeq⟩ := Proof.compileProg_inv (Proof.decisionProg_det hprog)
    exact ⟨cpD, ⟨ms, hms, hasD⟩, hDeq⟩

/-- The code of the block of the template `x` assembles to `cp`: the full code of its trueified
    form over `envsLive` (full kind), or the decision code of it as a permit (decision kind),
    after `normMerged`. -/
def BlockCode (schema : Schema) : Kind → TemplateID × Template → CompiledProg → Prop
  | .full, x, cp => ∃ m, mergedIn (trueified x.1 x.2) (envsLive x.2 schema) = .ok m ∧
      assembleProg 1 (FullPath.codeOf (envsLive x.2 schema) .dispatch
        [Normalize.normMerged (trueified x.1 x.2) m]) = .ok cp
  | .decision, x, cp => ∃ m, mergedIn { trueified x.1 x.2 with effect := .permit }
        (envsLive x.2 schema) = .ok m ∧
      assembleProg 1 (DecisionPath.codeOf (envsLive x.2 schema)
        [Normalize.normMerged { trueified x.1 x.2 with effect := .permit } m]) = .ok cp

theorem blockCode_assemble {schema : Schema} {kind : Kind} {x : TemplateID × Template}
    {cp : CompiledProg} (h : BlockCode schema kind x cp) : ∃ c, assembleProg 1 c = .ok cp := by
  cases kind with
  | full => obtain ⟨_, _, h⟩ := h; exact ⟨_, h⟩
  | decision => obtain ⟨_, _, h⟩ := h; exact ⟨_, h⟩

theorem compileTemplate_blockCode {x : TemplateID × Template} {schema : Schema} {kind : Kind}
    {ct : PTemplate} (h : compileTemplate x.1 x.2 schema kind .dispatch = .ok ct) :
    ∃ cp, ct.prog = progOf schema.ets cp 1 ∧ BlockCode schema kind x cp := by
  obtain ⟨-, -, -, -, -, -, -, hprog⟩ := Proof.compileTemplate_inv h
  cases kind with
  | full =>
    simp only at hprog
    unfold templateBlock at hprog
    simp only [Bind.bind, Except.bind] at hprog
    cases hm : mergedIn (trueified x.1 x.2) (envsLive x.2 schema) with
    | error e => rw [hm] at hprog; cases hprog
    | ok m =>
      rw [hm] at hprog
      obtain ⟨cp, has, -, heq⟩ := Proof.compileProg_inv hprog
      exact ⟨cp, heq, m, hm, has⟩
  | decision =>
    simp only at hprog
    unfold templateDecisionBlock at hprog
    simp only [Bind.bind, Except.bind] at hprog
    split at hprog
    · cases hprog
    · rename_i m hm
      obtain ⟨cp, has, -, heq⟩ := Proof.compileProg_inv hprog
      exact ⟨cp, heq, m, hm, has⟩

/-- The code of the forbids program: the decision code of the static forbids as permits, from
    their merged typings. -/
theorem forbidsProg_pathOK {ps : Policies} {ms : List Merged.MTypedExpr} {schema : Schema} {f : PProg}
    (hty : typePolicies ps schema = .ok ms) (h : forbidsProg ps ms schema = .ok f) :
    ∃ cp ms', f = progOf schema.ets cp 1 ∧
      List.Forall₂ (fun q m => mergedIn q schema.environments = .ok m)
        ((ps.filter (·.effect == .forbid)).map fun p => { p with effect := .permit }) ms' ∧
      assembleProg 1 (DecisionPath.codeOf schema.environments
        (((ps.filter (·.effect == .forbid)).map fun p => { p with effect := .permit }).zip ms')) =
        .ok cp := by
  obtain ⟨ms', hF, hz⟩ := Proof.forbids_typed (Proof.typePolicies_inv hty).2.2
  unfold forbidsProg at h
  rw [hz] at h
  obtain ⟨cp, has, -, heq⟩ := Proof.compileProg_inv h
  exact ⟨cp, ms', heq, hF, has⟩

theorem progSrc_of {ets : EntitySchema} {cp : CompiledProg} {c : IR.Code}
    (h : assembleProg 1 c = .ok cp) : ProgSrc ets (progOf ets cp 1) :=
  ⟨cp, rfl, resolveHints_litKind (assembleProg_litKind h)⟩

/-- The rows of `compileSetT` have one UID per slot test of their template. -/
theorem rowShape_of {inp : TInput} {schema : Schema} {kind : Kind} {tps : List PTemplate}
    (hF1 : List.Forall₂ (fun x ct => compileTemplate x.1 x.2 schema kind .dispatch = .ok ct)
      inp.templates tps)
    {l : TemplateLinkedPolicy} {row : PLink} (hrow : linkRow inp.templates l = .ok row) :
    ∃ ct, tps[row.tpl]? = some ct ∧ RowShape ct row := by
  obtain ⟨-, x, -, hxi, ps, rs, htp, htr, huids, hbp, hbr⟩ := Proof.linkRow_inv hrow
  obtain ⟨ct, hct, hcomp⟩ := Proof.forall₂_getElem? hF1 hxi
  obtain ⟨-, ps', rs', htp', htr', hpt, hrt, -⟩ := Proof.compileTemplate_inv hcomp
  rw [htp] at htp'; cases htp'
  rw [htr] at htr'; cases htr'
  refine ⟨ct, hct, _, _, huids, ?_, ?_⟩
  · rw [hpt]
    rcases Proof.scope_cases l.slotEnv ps with ⟨hs₁, hs₂, -⟩ | ⟨s, hs₁, ⟨hs₂, -⟩ | ⟨hs₂, -⟩⟩
    · simp [hs₁, hs₂]
    all_goals
      rw [hs₂, hs₁]
      have := hbp s hs₁
      simp [this]
  · rw [hrt]
    rcases Proof.scope_cases l.slotEnv rs with ⟨hs₁, hs₂, -⟩ | ⟨s, hs₁, ⟨hs₂, -⟩ | ⟨hs₂, -⟩⟩
    · simp [hs₁, hs₂]
    all_goals
      rw [hs₂, hs₁]
      have := hbr s hs₁
      simp [this]

/-! ### The sections with the links section -/

theorem sectionsBody_append : ∀ (b : ByteArray) (l1 l2 : List (UInt32 × ByteArray)),
    Wire.sectionsBody b (l1 ++ l2) = (Wire.sectionsBody b l1).bind (fun b => Wire.sectionsBody b l2)
  | b, [], l2 => by simp [Wire.sectionsBody, Except.bind]
  | b, (i, s) :: l1, l2 => by
    simp only [List.cons_append, Wire.sectionsBody]
    split
    · exact sectionsBody_append _ l1 l2
    · rfl

theorem lsOf_append_links : ∀ (b : ByteArray) (qs : List (UInt32 × ByteArray)) (s : ByteArray)
    (bq : ByteArray) (ls : Option (Nat × Nat)), Wire.sectionsBody b qs = .ok bq →
    lsOf b (qs ++ [(Wire.sectionLinks, s)]) ls =
      some ((pushU32 (pushU32 bq Wire.sectionLinks) s.size.toUInt32).size, s.size)
  | b, [], s, bq, ls, h => by
    simp only [Wire.sectionsBody] at h; cases h
    simp [lsOf]
  | b, (i, s') :: qs, s, bq, ls, h => by
    simp only [Wire.sectionsBody] at h
    split at h
    · simp only [List.cons_append, lsOf]
      exact lsOf_append_links _ qs s bq _ h
    · cases h

theorem filter_links_last (qs : List (UInt32 × ByteArray)) (s : ByteArray)
    (h : ∀ x ∈ qs, x.1 < Wire.sectionCritical) :
    (qs ++ [(Wire.sectionLinks, s)]).filter (fun x => x.1 ≠ Wire.sectionLinks) = qs := by
  rw [List.filter_append, filter_noLinks qs h]
  simp

/-! ### The artifact with templates -/

-- The sections add one more level of reads to a long proof; the default heartbeats do not
-- cover it.
set_option maxHeartbeats 1000000 in
/-- **The decoder on a set with templates.** `decode_policy_set` on the bytes of
    `compileArtifactT inp schema kind md ld` returns (no panic, no divergence), and if it returns
    `kps`: the set `cps` that `compileSetT` compiled has the header `kps` reads (the static
    policies, then the links), its main program is the code of the static policies
    (`ArtifactOK`), and either it has no template and `kps` has no links, or `kps.links` holds its
    templates, rows and forbids program (`LinksOK`). -/
theorem decode_policy_set_correct_t (hplat : System.Platform.numBits = 64) {schema : Schema}
    {inp : TInput} {kind : Kind} {md : Wire.Metadata} {ld bytes : ByteArray}
    (h : Cedarc.compileArtifactT inp schema kind md ld = .ok bytes) (v : alloc.vec.Vec Std.U8)
    (hv : v.val.map toU8 = bytes.data.toList) :
    artifact.decode_policy_set v ⦃ r => ∀ kps, r = .Ok kps → ∃ cps,
      Cedarc.compileSetT inp schema kind = .ok cps ∧ cps.policies.length < 2^32 ∧
      ((v.val.drop 8).take 32).map toU8 = md.hash.data.toList ∧
      ((v.val.drop 40).take 32).map toU8 = md.schemaId.data.toList ∧
      kps.payload.val.map toU8 = utf8 md.payload ∧
      kps.version.val = Wire.version.toNat ∧
      secL v kps.sections = secW md.sections ∧
      kps.ids.val.map (fun x => x.val.map toU8) = cps.policies.map (fun x => utf8 x.1) ∧
      kps.effects.val.map (fun x => x.val) = cps.policies.map (fun x => effNat x.2) ∧
      kps.kind.val = kindNat kind ∧
      ArtifactOK schema inp.statics kind kps.prog ∧
      ((cps.templates = [] ∧ kps.links.templates.val = [] ∧ kps.links.links.val = []) ∨
       (cps.templates ≠ [] ∧ cps.templates.length < 2^32 ∧ LinksOK schema.ets cps kps.links)) ⦄ := by
  unfold Cedarc.compileArtifactT at h
  obtain ⟨cps0, hcps0, h⟩ := except_bind_ok h
  obtain ⟨c, hc, -, ⟨lps, hlps⟩, hlv, hcases⟩ := Proof.compileSetT_inv hcps0
  obtain ⟨hk, hpol, -⟩ := Proof.compilePolicySet_inv hc
  rcases hcases with ⟨ht, hceq⟩ | ⟨hne, tps, rows, fb, hF1, hF2, hfb, hcpsEq⟩
  · -- no template: the artifact of `compileArtifact`
    rw [hceq] at h hcps0
    have hte : c.templates.isEmpty = true := by
      rw [Proof.compilePolicySet_templates hc]; rfl
    simp only [hte, ↓reduceIte] at h
    have h' : Cedarc.compileArtifact inp.statics schema kind md = .ok bytes := by
      unfold Cedarc.compileArtifact; rw [hc]; exact h
    apply WP.spec_mono (decode_policy_set_correct hplat h' v hv)
    intro r hr kps hk'
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := hr kps hk'
    obtain ⟨-, -, -, hlen, -⟩ := compileArtifact_ok h'
    refine ⟨c, hcps0, by rw [hpol]; simpa using hlen, e1, e2, e3, e4, e5, ?_, ?_, e8, e9,
      .inl ⟨Proof.compilePolicySet_templates hc, e10, e11⟩⟩
    · rw [e6, hpol, List.map_map]; rfl
    · rw [e7, hpol, List.map_map]; rfl
  -- with templates
  have htps : tps ≠ [] := by
    intro e; subst e
    exact hne (List.eq_nil_of_length_eq_zero (by simpa using hF1.length_eq))
  set cps := { cps0 with linksDigest := ld } with hcps
  have hte : cps0.templates.isEmpty = false := by
    rw [hcpsEq]; cases tps with
    | nil => exact absurd rfl htps
    | cons => rfl
  simp only [hte, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨hcrit, secs, b0, b2, hsecs, hmd, hl1, hb2, hb3⟩ := encodePolicySet_ok h
  have htc : cps.templates = tps := by rw [hcps, hcpsEq]
  rcases hsecs with ⟨hte', -⟩ | ⟨-, s, hs, rfl⟩
  · rw [htc] at hte'; cases tps with
    | nil => exact absurd rfl htps
    | cons => cases hte'
  obtain ⟨cp, hpath, hcp⟩ := compilePolicySet_pathOK hc
  have hprog : cps.prog = c.prog := by rw [hcps, hcpsEq]
  have hkind : cps.kind = kind := by rw [hcps, hcpsEq]; exact hk
  rw [hprog, hcp, hkind] at hb3
  obtain ⟨hnr, hb3'⟩ := encodeProg_progOf hb3
  obtain ⟨_, _, hasm⟩ := hpath.assemble
  have hlk := resolveHints_litKind (ets := schema.ets) (assembleProg_litKind hasm)
  have hpolc : cps.policies = c.policies ++ rows.map fun l =>
      (l.id, (tps[l.tpl]?.map (·.effect)).getD .permit) := by rw [hcps, hcpsEq]
  have hlinks : cps.links = rows := by rw [hcps, hcpsEq]
  have hnlen : cps.links.length ≤ cps.policies.length := by
    rw [hlinks, hpolc]; simp
  have hnres : nresOf inp.statics kind = slotsOf cps.policies.length cps.links.length kind := by
    cases kind with
    | full => simp [nresOf, slotsOf, hpolc, hpol, hlinks]
    | decision => rfl
  -- the prerequisites of the decoder of the links section
  have hsrcT : ∀ ct ∈ cps.templates, ct.prog.nres = 1 ∧ ProgSrc schema.ets ct.prog := by
    intro ct hct
    rw [htc] at hct
    obtain ⟨x, -, hcomp⟩ := Proof.forall₂_mem_right hF1 hct
    obtain ⟨cpT, hcpT, hbp⟩ := compileTemplate_blockCode hcomp
    obtain ⟨cT, hcT⟩ := blockCode_assemble hbp
    rw [hcpT]
    exact ⟨rfl, progSrc_of hcT⟩
  have hrows : ∀ row ∈ cps.links, ∃ ct, cps.templates[row.tpl]? = some ct ∧ RowShape ct row := by
    intro row hrow
    rw [hlinks] at hrow
    rw [htc]
    obtain ⟨l, -, hlrow⟩ := Proof.forall₂_mem_right hF2 hrow
    exact rowShape_of hF1 hlrow
  have hsrcF : ∀ f, cps.forbids = some f → f.nres = 1 ∧ ProgSrc schema.ets f := by
    intro f hf
    have hf' : fb = some f := by rw [← hf, hcps, hcpsEq]
    cases kind with
    | full => simp only at hfb; rw [hfb] at hf'; cases hf'
    | decision =>
      obtain ⟨ms, f', hty, hf'', rfl⟩ := hfb
      cases hf'
      obtain ⟨cpF, ms', hfeq, -, hasF⟩ := forbidsProg_pathOK hty hf''
      rw [hfeq]
      exact ⟨rfl, progSrc_of hasF⟩
  have hcrit' : ∀ x ∈ md.sections ++ [(Wire.sectionLinks, s)],
      x.1 < Wire.sectionCritical ∨ x.1 = Wire.sectionLinks := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact .inl (hcrit x hx)
    · simp at hx; exact .inr (by rw [hx])
  have eB : BExt b0 bytes :=
    (BExt.pushU32 _ _).trans ((foldEx_ext pairF_ext hb2).trans ((BExt.pushU8 _ _).trans
      ((BExt.pushU32 _ _).trans (encodeProgram_ext hb3'))))
  have H := decode_gen hplat (md := md) (secs := md.sections ++ [(Wire.sectionLinks, s)])
    (hdr := cps.policies) (kind := kind) (cp := resolveHints schema.ets cp)
    (nres := nresOf inp.statics kind) (nl := cps.links.length) hmd hcrit' hl1 hb2 hlk hb3' hnres
    hnlen v hv (fun lk => LinksOK schema.ets cps lk)
    (fun b1 hb1 lsec ids effs hls hids heffs => by
      obtain ⟨-, -, b1', hpay', hsl', hsec'⟩ := encodeMetadata_ok hmd
      simp only at hpay' hsl' hsec'
      rw [hb1] at hpay'; cases hpay'
      rw [sectionsBody_append] at hsec'
      obtain ⟨bq, hbq, hlast⟩ := except_bind_ok hsec'
      rw [lsOf_append_links _ _ _ _ _ hbq] at hls
      simp only [Wire.sectionsBody] at hlast
      split at hlast
      swap
      · cases hlast
      cases hlast
      cases lsec with
      | none => cases hls
      | some x =>
        obtain ⟨o, n⟩ := x
        simp only [lsN, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hls
        obtain ⟨ho, hn⟩ := hls
        unfold artifact.rd_links_at
        simp only
        have heffl : effs.val.length = ids.val.length := by
          have a := congrArg List.length hids
          have b := congrArg List.length heffs
          simp only [List.length_map] at a b; omega
        have hpre : Pre (pushU32 (pushU32 bq Wire.sectionLinks) s.size.toUInt32 ++ s) v :=
          (show Pre bytes v by rw [DecodeInstr.Pre, hv]).of_ext eB
        have hX : 8 ≤ (pushU32 (pushU32 bq Wire.sectionLinks) s.size.toUInt32).size := by
          simp only [size_pushU32]; omega
        have hkb : (⟨BitVec.ofNat 8 (kindNat kind)⟩ : Std.U8) =
            ⟨BitVec.ofNat 8 (kindNat cps.kind)⟩ := by rw [hkind]
        rw [hkb]
        exact rd_links_enc hplat schema.ets hs hsrcT hrows hsrcF hX hpre o n ho hn ids effs heffl)
  apply WP.spec_mono H
  intro r hr kps hk'
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hr kps hk'
  obtain ⟨-, b1', -, -, -, hb1', -⟩ := encodeLinks_ok hs
  refine ⟨cps0, hcps0, hl1, e1, e2, e3, e4, ?_, e6, e7, e8, ⟨cp, hpath, e9⟩,
    .inr ⟨?_, (u32_ok hb1').1, e10⟩⟩
  · rw [e5, filter_links_last _ _ hcrit]
  · rw [hcpsEq]; exact htps

end CedarxProofs.LinksDecode
