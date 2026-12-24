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

import CedarxProofs.ProtoStrictEnt

/-!
# Requests in the strict decoder

`requestS` describes the `Request` messages that `load_request` (`kernel/src/proto.rs`) accepts:
the principal, the action and the resource once each and accepted by `uidParts`, context map
entries accepted by `mapEntry` with keys that are all different, and other fields skipped.

`load_request_complete` has one size hypothesis: `13 * b.length + 32 ≤ 2^30`. The context
record that the loader collects (`CollR`, stated with the Rust functions themselves) nests at most
129 deep, below `MAX_DEPTH` (256), and packs at most `5 + 10 * b.length` bytes (`collR_size`).
With the three UIDs, whose packed bytes are at most `27 + 3 * b.length`, the request segment
stays within `SEG_MAX` (`2^30`), so the packer returns `Ok` (`reqFits_of`).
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

/-- The loop of `load_request`: which of the principal, the action and the resource were read,
    and the keys of the context read so far. -/
def reqGo (d : ByteArray) (e : Nat) :
    Nat → Bool → Bool → Bool → List (List UInt8) → Nat → Option Unit
  | 0, s1, s2, s3, _, p => if p < e then none else if s1 && s2 && s3 then some () else none
  | n + 1, s1, s2, s3, ks, p =>
    if p < e then
      match tag d p e with
      | none => none
      | some (f, wt, q) =>
        if f = 1 then
          if s1 then none
          else match sub d q e wt with
            | none => none
            | some (o, q2) =>
              match uidParts d o q2 with
              | none => none
              | some _ => reqGo d e n true s2 s3 ks q2
        else if f = 2 then
          if s2 then none
          else match sub d q e wt with
            | none => none
            | some (o, q2) =>
              match uidParts d o q2 with
              | none => none
              | some _ => reqGo d e n s1 true s3 ks q2
        else if f = 3 then
          if s3 then none
          else match sub d q e wt with
            | none => none
            | some (o, q2) =>
              match uidParts d o q2 with
              | none => none
              | some _ => reqGo d e n s1 s2 true ks q2
        else if f = 4 then
          match sub d q e wt with
          | none => none
          | some (o, q2) =>
            match mapEntry d o q2 0 with
            | none => none
            | some k => if k ∈ ks then none else reqGo d e n s1 s2 s3 (k :: ks) q2
        else
          match skip d q e wt with
          | none => none
          | some p' => reqGo d e n s1 s2 s3 ks p'
    else if s1 && s2 && s3 then some () else none

/-- The `Request` message `d`. -/
def requestS (d : ByteArray) : Option Unit := reqGo d d.size d.size false false false [] 0

/-- `CollR b e p c fc`: from the position `p` of a `Request` message that ends at `e`, with the
    context fields `c` read so far, `load_request_loop` collects the context fields `fc` (the
    fields it then packs). -/
inductive CollR (b : Slice Std.U8) (e : Std.Usize) :
    Std.Usize → alloc.vec.Vec Fld → alloc.vec.Vec Fld → Prop
  | done {p c} : ¬ p < e → CollR b e p c c
  | ctx {p c f wt q o q2 kv c' fc} : p < e → proto.tag b p e = ok (.Ok (f, wt, q)) →
      f = 4#u32 → proto.sub b q e wt = ok (.Ok (o, q2)) →
      proto.map_entry b o q2 0#u32 = ok (.Ok kv) → proto.insert_field c kv = ok (true, c') →
      CollR b e q2 c' fc → CollR b e p c fc
  | uid {p c f wt q o q2 fc} : p < e → proto.tag b p e = ok (.Ok (f, wt, q)) →
      (f = 1#u32 ∨ f = 2#u32 ∨ f = 3#u32) → proto.sub b q e wt = ok (.Ok (o, q2)) →
      CollR b e q2 c fc → CollR b e p c fc
  | skip {p c f wt q p' fc} : p < e → proto.tag b p e = ok (.Ok (f, wt, q)) →
      f ≠ 1#u32 → f ≠ 2#u32 → f ≠ 3#u32 → f ≠ 4#u32 → proto.skip b q e wt = ok (.Ok p') →
      CollR b e p' c fc → CollR b e p c fc

/-- The context record that `load_request` collects from `b` nests at most `MAX_DEPTH` (256)
    deep, and the bytes `MeasP` bounds for it fit in the request segment after
    `27 + 3 * b.length` bytes (a bound on the three UIDs). `reqFits_of` proves it from the size
    of `b`. -/
def ReqFits (b : Slice Std.U8) : Prop :=
  ∀ fc, CollR b (Slice.len b) 0#usize (alloc.vec.Vec.new Fld) fc → ∀ n l,
    MeasP (.Record fc) n l → n ≤ 256 ∧ 27 + 3 * b.length + l ≤ 2^30

/-- The context fields that `load_request_loop` collects from `b[p..e]` add at most
    `10 * (e - p)` to the bounds of the fields read before. -/
theorem collR_size (b : Slice Std.U8) (e : Std.Usize) (he : e.val ≤ b.length) :
    ∀ {p : Std.Usize} {c fc : alloc.vec.Vec Fld}, CollR b e p c fc → p.val ≤ e.val →
      ∀ (w : List (Fld × Nat)), w.map Prod.fst = c.val → FB w →
      ∃ w', w'.map Prod.fst = fc.val ∧ FB w' ∧
        (w'.map Prod.snd).sum ≤ (w.map Prod.snd).sum + 10 * (e.val - p.val) := by
  intro p c fc hc
  induction hc with
  | done _ =>
    intro _ w h1 h2
    exact ⟨w, h1, h2, by omega⟩
  | @ctx p c f wt q o q2 kv c' fc hp htg _ hs hme hins _ ih =>
    intro hpe w h1 h2
    obtain ⟨hpq, hqe, -, -⟩ := ok_of_spec (tag_spec b p e he) htg f wt q rfl
    obtain ⟨-, hqo, hoq2, hq2e, -⟩ := ok_of_spec (sub_spec b q e wt he) hs o q2 rfl
    obtain ⟨w1, e1, f1, s1⟩ := fb_insert h1 h2 (map_entry_mb b hoq2 (by omega) hme) hins
    obtain ⟨w', x1, x2, x3⟩ := ih hq2e w1 e1 f1
    exact ⟨w', x1, x2, by omega⟩
  | @uid p c f wt q o q2 fc hp htg _ hs _ ih =>
    intro hpe w h1 h2
    obtain ⟨hpq, hqe, -, -⟩ := ok_of_spec (tag_spec b p e he) htg f wt q rfl
    obtain ⟨-, hqo, hoq2, hq2e, -⟩ := ok_of_spec (sub_spec b q e wt he) hs o q2 rfl
    obtain ⟨w', x1, x2, x3⟩ := ih hq2e w h1 h2
    exact ⟨w', x1, x2, by omega⟩
  | @skip p c f wt q p' fc hp htg _ _ _ _ hsk _ ih =>
    intro hpe w h1 h2
    obtain ⟨hpq, hqe, -, -⟩ := ok_of_spec (tag_spec b p e he) htg f wt q rfl
    obtain ⟨hq3, hq3e, -⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hsk p' rfl
    obtain ⟨w', x1, x2, x3⟩ := ih hq3e w h1 h2
    exact ⟨w', x1, x2, by omega⟩

/-- `ReqFits b` holds when `13 * b.length + 32 ≤ 2^30`: the context record nests at most 129 deep
    and packs at most `5 + 10 * b.length` bytes. -/
theorem reqFits_of (b : Slice Std.U8) (hsz : 13 * b.length + 32 ≤ 2^30) : ReqFits b := by
  have hlb : (Slice.len b).val = b.length := by simp [Slice.len, Slice.length]
  intro fc hc n l hm
  obtain ⟨w, h1, h2, h3⟩ := collR_size b (Slice.len b) (by omega) hc (by simp) [] rfl
    (fun _ h => by cases h)
  have := ProtoSize.sb_record h1 h2 n l hm
  simp only [List.map_nil, List.sum_nil] at h3
  rw [hlb] at h3
  have : (0#usize).val = 0 := rfl
  omega

/-- `pack_uid` with the length of what it appends. -/
theorem pack_uid_total (hplat : System.Platform.numBits = 64) (buf ty eid : alloc.vec.Vec Std.U8)
    (seg : Std.U32) (hs : seg.val < 4) (hsz : buf.length + (9 + ty.length + eid.length) ≤ 2^30) :
    pack.pack_uid buf seg ty eid ⦃ r buf' => ∃ a, r = .Ok a ∧
      buf'.length = buf.length + (9 + ty.length + eid.length) ⦄ := by
  refine WP.spec_mono (Pack.pack_uid_complete hplat buf ty eid seg hs hsz) ?_
  intro x hx
  obtain ⟨r, buf'⟩ := x
  simp only [WP.uncurry'_pair] at hx ⊢
  obtain ⟨a, h1, -, ys1, w1, ys2, w2, hb, h3, -, h5, -⟩ := hx
  refine ⟨a, h1, ?_⟩
  have l1 : ys1.length = 4 := by
    have := congrArg List.length h3; simpa [CedarxProofs.le32] using this
  have l2 : ys2.length = 4 := by
    have := congrArg List.length h5; simpa [CedarxProofs.le32] using this
  simp only [alloc.vec.Vec.length, hb, List.length_append, List.length_cons]
  omega

/-- The UIDs read so far: their type bytes and id ranges have at most three bytes per input
    byte. -/
def TI (p : Nat) (e : Nat) (ty1 ty2 ty3 : alloc.vec.Vec Std.U8) (i i1 i2 i3 i4 i5 : Std.Usize) :
    Prop :=
  i.val ≤ i1.val ∧ i1.val ≤ e ∧ i2.val ≤ i3.val ∧ i3.val ≤ e ∧ i4.val ≤ i5.val ∧ i5.val ≤ e ∧
    ty1.length + (i1.val - i.val) + ty2.length + (i3.val - i2.val) + ty3.length +
      (i5.val - i4.val) ≤ 3 * p

/-- The end of `load_request_loop`: the three UIDs and the context are packed. -/
theorem request_end_complete (hplat : System.Platform.numBits = 64) (b : Slice Std.U8)
    (e : Std.Usize) (he : e.val = b.length) (ty1 ty2 ty3 : alloc.vec.Vec Std.U8)
    (i i1 i2 i3 i4 i5 : Std.Usize) (ctx : alloc.vec.Vec Fld) (a : Array (String × Value))
    (p : Std.Usize) (hp : ¬ p < e) (hpe : p.val ≤ e.val)
    (hT : TI p.val e.val ty1 ty2 ty3 i i1 i2 i3 i4 i5) (hc : FieldsOf a ctx)
    (hfit : ∀ n l, MeasP (.Record ctx) n l → n ≤ 256 ∧ 27 + 3 * b.length + l ≤ 2^30) :
    proto.load_request_loop b e ty1 ty2 ty3 i i1 i2 i3 i4 i5 true true true ctx p ⦃ r =>
      ∃ rq vars, r = .Ok (rq, vars) ⦄ := by
  have hU := usize_max_of hplat
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hT
  obtain ⟨ls, hp1, hs1, hr1⟩ := hc
  have v1 := ProtoRec.vr_record hp1 hs1 hr1
  obtain ⟨n, l, hma⟩ := Pack.meas_exists v1.1
  obtain ⟨hn, hl⟩ := hfit n l hma.2
  have hnl : (alloc.vec.Vec.new Std.U8).length = 0 := rfl
  unfold proto.load_request_loop
  simp only [hp, ↓reduceIte]
  obtain ⟨id1, hid1, -, hl1⟩ := of_spec (push_range_total (alloc.vec.Vec.new Std.U8) b i i1 h1
    (by omega) (by rw [hnl]; omega))
  rw [hid1]
  simp only [Std.bind_ok]
  obtain ⟨id2, hid2, -, hl2⟩ := of_spec (push_range_total (alloc.vec.Vec.new Std.U8) b i2 i3 h3
    (by omega) (by rw [hnl]; omega))
  rw [hid2]
  simp only [Std.bind_ok]
  obtain ⟨id3, hid3, -, hl3⟩ := of_spec (push_range_total (alloc.vec.Vec.new Std.U8) b i4 i5 h5
    (by omega) (by rw [hnl]; omega))
  rw [hid3]
  simp only [Std.bind_ok]
  rw [hnl] at hl1 hl2 hl3
  obtain ⟨⟨r1, sg1⟩, hp1', a1, rfl, hsg1⟩ := of_spec (pack_uid_total hplat
    (alloc.vec.Vec.new Std.U8) ty1 id1 1#u32 (by simp) (by rw [hnl]; omega))
  rw [hp1']
  simp only [Std.bind_ok, uncurry_apply_pair]
  obtain ⟨⟨r2, sg2⟩, hp2', a2, rfl, hsg2⟩ := of_spec (pack_uid_total hplat sg1 ty2 id2 1#u32
    (by simp) (by rw [hnl] at hsg1; omega))
  rw [hp2']
  simp only [Std.bind_ok, uncurry_apply_pair]
  obtain ⟨⟨r3, sg3⟩, hp3', a3, rfl, hsg3⟩ := of_spec (pack_uid_total hplat sg2 ty3 id3 1#u32
    (by simp) (by rw [hnl] at hsg1; omega))
  rw [hp3']
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [hnl] at hsg1
  have c1 := Pack.pack_value_in_compOK hplat v1.1 (Cedarx.Packed.erase_canonical v1.2.1) hma.2
    sg3 1#u32 0#u32 (alloc.vec.Vec.new Std.U32) (by simp) (Or.inr (by simp; omega)) (by omega)
    (by simp [alloc.vec.Vec.new, alloc.vec.Vec.length]; omega)
  rw [pack.pack_value_in] at c1
  obtain ⟨r4, hr4, a4, buf4, rfl, -, -⟩ := of_spec c1
  rw [hr4]
  simp only [Std.bind_ok, uncurry_apply_pair, WP.spec_ok]
  exact ⟨_, _, rfl⟩

/-- `request_uid` on a UID field that the model accepts. -/
theorem request_uid_complete (hplat : System.Platform.numBits = 64) (b : Slice Std.U8)
    (p q e : Std.Usize) (wt : Std.U8) (he : e.val ≤ b.length) (hbl : b.length < 2^30)
    (ty : alloc.vec.Vec Std.U8) (hty : ty.length ≤ 2^34) {o q2 : Nat} {t : List UInt8}
    {eo eq : Nat} (hs : sub (sBytes b) q.val e.val wt.val = some (o, q2))
    (hu : uidParts (sBytes b) o q2 = some (t, eo, eq)) :
    proto.request_uid b p q e wt false ty ⦃ r => ∃ eo' eq' q2', r.1 = .Ok (eo', eq', q2') ∧
      eo'.val = eo ∧ eq'.val = eq ∧ q2'.val = q2 ∧ r.2.length ≤ ty.length + 2 * (q2 - o) ⦄ := by
  have hU := usize_max_of hplat
  obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
  unfold proto.request_uid
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨r1, hr1, o', q2', rfl, ho, hq2⟩ := of_spec (sub_complete b q e wt he hs)
  rw [hr1]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
  have hu' : uidParts (sBytes b) o'.val q2'.val = some (t, eo, eq) := by rw [ho, hq2]; exact hu
  obtain ⟨⟨r2, ty'⟩, hr2, a, c, out', heq, ha, hc, -, hlen⟩ := of_spec (uid_parts_complete b o' q2'
    (by omega) (by omega) ty (by omega) hu')
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  rw [hr2]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair,
    WP.spec_ok]
  exact ⟨a, c, q2', rfl, ha, hc, hq2, by rw [ho, hq2] at hlen; exact hlen⟩

/-- The loop of `load_request` on a message the model accepts, whose context fits (`hfit`). -/
theorem request_loop_complete (hplat : System.Platform.numBits = 64) (b : Slice Std.U8)
    (e : Std.Usize) (he : e.val = b.length) (hbl : b.length < 2^30) :
    ∀ (n : Nat) (ty1 ty2 ty3 : alloc.vec.Vec Std.U8) (i i1 i2 i3 i4 i5 : Std.Usize)
      (s1 s2 s3 : Bool) (ctx : alloc.vec.Vec Fld) (ks : List (List UInt8)) (p : Std.Usize)
      (a : Array (String × Value)),
      p.val ≤ e.val → reqGo (sBytes b) e.val n s1 s2 s3 ks p.val = some () →
      TI p.val e.val ty1 ty2 ty3 i i1 i2 i3 i4 i5 →
      (∀ k, k ∈ ks ↔ k ∈ keysOf ctx) → (keysOf ctx).Pairwise (· < ·) → ctx.length ≤ p.val →
      FieldsOf a ctx →
      (∀ fc, CollR b e p ctx fc → ∀ n l, MeasP (.Record fc) n l →
        n ≤ 256 ∧ 27 + 3 * b.length + l ≤ 2^30) →
      proto.load_request_loop b e ty1 ty2 ty3 i i1 i2 i3 i4 i5 s1 s2 s3 ctx p ⦃ r =>
        ∃ rq vars, r = .Ok (rq, vars) ⦄ := by
  have hU := usize_max_of hplat
  have hsz : 4 * b.length + 2 ≤ Usize.max := by omega
  have hME := (val_both_complete b hsz 128 0 (by omega) (by omega)).2.2
  intro n
  induction n with
  | zero =>
    intro ty1 ty2 ty3 i i1 i2 i3 i4 i5 s1 s2 s3 ctx ks p a hpe hm hT hks hsc hcl hc hfit
    simp only [reqGo] at hm
    have hp : ¬ p < e := by
      intro hh; have : p.val < e.val := hh; simp [this] at hm
    have hpv : ¬ p.val < e.val := hp
    simp only [hpv, ↓reduceIte] at hm
    cases s1 <;> cases s2 <;> cases s3 <;> simp at hm
    exact request_end_complete hplat b e he ty1 ty2 ty3 i i1 i2 i3 i4 i5 ctx a p hp hpe hT hc
      (hfit ctx (.done hp))
  | succ n ih =>
    intro ty1 ty2 ty3 i i1 i2 i3 i4 i5 s1 s2 s3 ctx ks p a hpe hm hT hks hsc hcl hc hfit
    by_cases hp : p < e
    swap
    · have hpv : ¬ p.val < e.val := hp
      simp only [reqGo, hpv, ↓reduceIte] at hm
      cases s1 <;> cases s2 <;> cases s3 <;> simp at hm
      exact request_end_complete hplat b e he ty1 ty2 ty3 i i1 i2 i3 i4 i5 ctx a p hp hpe hT hc
        (hfit ctx (.done hp))
    have hpv : p.val < e.val := hp
    simp only [reqGo, hpv, ↓reduceIte] at hm
    rcases htag : tag (sBytes b) p.val e.val with _ | ⟨f, wt, q⟩
    · simp [htag] at hm
    simp only [htag] at hm
    obtain ⟨hpq, hqe⟩ := tag_pos htag
    obtain ⟨r0, hr0, f', wt', q', rfl, hf, hwt, hq⟩ := of_spec (tag_ok b p e (by omega) htag)
    unfold proto.load_request_loop
    simp only [hp, ↓reduceIte]
    rw [hr0]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hT
    by_cases hf1 : f = 1
    · have hk1 : f' = 1#u32 := UScalar.eq_of_val_eq (by rw [hf, hf1]; rfl)
      simp only [hk1, ↓reduceIte]
      simp only [hf1, ↓reduceIte] at hm
      cases s1
      swap
      · simp at hm
      simp only [Bool.false_eq_true, ↓reduceIte] at hm
      rcases hs : sub (sBytes b) q e.val wt with _ | ⟨o, q2⟩
      · simp [hs] at hm
      simp only [hs] at hm
      rcases hu : uidParts (sBytes b) o q2 with _ | ⟨t, eo, eq⟩
      · simp [hu] at hm
      simp only [hu] at hm
      obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
      have hs' : sub (sBytes b) q'.val e.val wt'.val = some (o, q2) := by rw [hq, hwt]; exact hs
      obtain ⟨r1, hr1, o', q2', rfl, ho, hq2⟩ := of_spec (sub_complete b q' e wt' (by omega) hs')
      have hu' : uidParts (sBytes b) o'.val q2'.val = some (t, eo, eq) := by rw [ho, hq2]; exact hu
      obtain ⟨-, hlo, hle, hqe2⟩ := uidParts_bound b o' q2' (by omega) (by omega) hplat (by omega)
        hu'
      apply WP.spec_bind (request_uid_complete hplat b p q' e wt' (by omega) hbl ty1
        (by omega) hs' hu)
      rintro ⟨r2, ty1'⟩ ⟨eo', eq', q2'', hr2, heo, heq, hq2', hl⟩
      dsimp only at hr2 hl
      subst hr2
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
      have e2 : q2'' = q2' := UScalar.eq_of_val_eq (by rw [hq2', hq2])
      subst e2
      exact ih ty1' ty2 ty3 eo' eq' i2 i3 i4 i5 true s2 s3 ctx ks q2'' a (by omega)
        (by rw [hq2]; exact hm) ⟨by omega, by omega, h3, h4, h5, h6, by omega⟩ hks hsc
        (by omega) hc (fun fc hcr => hfit fc (.uid hp hr0 (Or.inl hk1) hr1 hcr))
    have hk1 : ¬ f' = 1#u32 := fun hh => hf1 (by rw [← hf, hh]; rfl)
    simp only [hk1, ↓reduceIte]
    simp only [hf1, ↓reduceIte] at hm
    by_cases hf2 : f = 2
    · have hk2 : f' = 2#u32 := UScalar.eq_of_val_eq (by rw [hf, hf2]; rfl)
      simp only [hk2, ↓reduceIte]
      simp only [hf2, ↓reduceIte] at hm
      cases s2
      swap
      · simp at hm
      simp only [Bool.false_eq_true, ↓reduceIte] at hm
      rcases hs : sub (sBytes b) q e.val wt with _ | ⟨o, q2⟩
      · simp [hs] at hm
      simp only [hs] at hm
      rcases hu : uidParts (sBytes b) o q2 with _ | ⟨t, eo, eq⟩
      · simp [hu] at hm
      simp only [hu] at hm
      obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
      have hs' : sub (sBytes b) q'.val e.val wt'.val = some (o, q2) := by rw [hq, hwt]; exact hs
      obtain ⟨r1, hr1, o', q2', rfl, ho, hq2⟩ := of_spec (sub_complete b q' e wt' (by omega) hs')
      have hu' : uidParts (sBytes b) o'.val q2'.val = some (t, eo, eq) := by rw [ho, hq2]; exact hu
      obtain ⟨-, hlo, hle, hqe2⟩ := uidParts_bound b o' q2' (by omega) (by omega) hplat (by omega)
        hu'
      apply WP.spec_bind (request_uid_complete hplat b p q' e wt' (by omega) hbl ty2
        (by omega) hs' hu)
      rintro ⟨r2, ty2'⟩ ⟨eo', eq', q2'', hr2, heo, heq, hq2', hl⟩
      dsimp only at hr2 hl
      subst hr2
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
      have e2 : q2'' = q2' := UScalar.eq_of_val_eq (by rw [hq2', hq2])
      subst e2
      exact ih ty1 ty2' ty3 i i1 eo' eq' i4 i5 s1 true s3 ctx ks q2'' a (by omega)
        (by rw [hq2]; exact hm) ⟨h1, h2, by omega, by omega, h5, h6, by omega⟩ hks hsc
        (by omega) hc (fun fc hcr => hfit fc (.uid hp hr0 (Or.inr (Or.inl hk2)) hr1 hcr))
    have hk2 : ¬ f' = 2#u32 := fun hh => hf2 (by rw [← hf, hh]; rfl)
    simp only [hk2, ↓reduceIte]
    simp only [hf2, ↓reduceIte] at hm
    by_cases hf3 : f = 3
    · have hk3 : f' = 3#u32 := UScalar.eq_of_val_eq (by rw [hf, hf3]; rfl)
      simp only [hk3, ↓reduceIte]
      simp only [hf3, ↓reduceIte] at hm
      cases s3
      swap
      · simp at hm
      simp only [Bool.false_eq_true, ↓reduceIte] at hm
      rcases hs : sub (sBytes b) q e.val wt with _ | ⟨o, q2⟩
      · simp [hs] at hm
      simp only [hs] at hm
      rcases hu : uidParts (sBytes b) o q2 with _ | ⟨t, eo, eq⟩
      · simp [hu] at hm
      simp only [hu] at hm
      obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
      have hs' : sub (sBytes b) q'.val e.val wt'.val = some (o, q2) := by rw [hq, hwt]; exact hs
      obtain ⟨r1, hr1, o', q2', rfl, ho, hq2⟩ := of_spec (sub_complete b q' e wt' (by omega) hs')
      have hu' : uidParts (sBytes b) o'.val q2'.val = some (t, eo, eq) := by rw [ho, hq2]; exact hu
      obtain ⟨-, hlo, hle, hqe2⟩ := uidParts_bound b o' q2' (by omega) (by omega) hplat (by omega)
        hu'
      apply WP.spec_bind (request_uid_complete hplat b p q' e wt' (by omega) hbl ty3
        (by omega) hs' hu)
      rintro ⟨r2, ty3'⟩ ⟨eo', eq', q2'', hr2, heo, heq, hq2', hl⟩
      dsimp only at hr2 hl
      subst hr2
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
      have e2 : q2'' = q2' := UScalar.eq_of_val_eq (by rw [hq2', hq2])
      subst e2
      exact ih ty1 ty2 ty3' i i1 i2 i3 eo' eq' s1 s2 true ctx ks q2'' a (by omega)
        (by rw [hq2]; exact hm) ⟨h1, h2, h3, h4, by omega, by omega, by omega⟩ hks hsc
        (by omega) hc (fun fc hcr => hfit fc (.uid hp hr0 (Or.inr (Or.inr hk3)) hr1 hcr))
    have hk3 : ¬ f' = 3#u32 := fun hh => hf3 (by rw [← hf, hh]; rfl)
    simp only [hk3, ↓reduceIte]
    simp only [hf3, ↓reduceIte] at hm
    by_cases hf4 : f = 4
    · have hk4 : f' = 4#u32 := UScalar.eq_of_val_eq (by rw [hf, hf4]; rfl)
      simp only [hk4, ↓reduceIte]
      simp only [hf4, ↓reduceIte] at hm
      rcases hs : sub (sBytes b) q e.val wt with _ | ⟨o, q2⟩
      · simp [hs] at hm
      simp only [hs] at hm
      rcases hme : mapEntry (sBytes b) o q2 0 with _ | k
      · simp [hme] at hm
      simp only [hme] at hm
      by_cases hka : k ∈ ks
      · simp [hka] at hm
      simp only [hka, ↓reduceIte] at hm
      obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
      obtain ⟨r1, hr1, o', q2', rfl, ho, hq2⟩ :=
        of_spec (sub_complete b q' e wt' (by omega) (by rw [hq, hwt]; exact hs))
      rw [hr1]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
      obtain ⟨r2, hr2, kv, rfl, hkv⟩ := of_spec (hME o' q2' 0#u32 k rfl (by omega) (by omega)
        (by rw [ho, hq2]; exact hme))
      rw [hr2]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
      have hnew : kb kv.1 ∉ keysOf ctx := by rw [hkv, ← hks]; exact hka
      obtain ⟨⟨b1, ctx1⟩, hr3, hb1t, hl1, hs1, hm1⟩ :=
        of_spec (insert_field_complete ctx kv hsc hnew (by omega))
      dsimp only at hb1t hl1 hs1 hm1
      subst hb1t
      rw [hr3]
      simp only [Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
      obtain ⟨k', x, -, hkk, hvr⟩ := ProtoEntity.map_entry_val_ok b ProtoExpr.ext_agree o' q2'
        (by omega) (by omega) b.length (by omega) kv hr2
      exact ih ty1 ty2 ty3 i i1 i2 i3 i4 i5 s1 s2 s3 ctx1 (k :: ks) q2' (a ++ #[(k', x)])
        (by omega) (by rw [hq2]; exact hm) ⟨h1, h2, h3, h4, h5, h6, by omega⟩
        (fun k2 => by rw [List.mem_cons, hm1, hkv, hks]) hs1 (by omega)
        (ProtoEntity.fieldsOf_insert hc hkk hvr hr3)
        (fun fc hcr => hfit fc (.ctx hp hr0 hk4 hr1 hr2 hr3 hcr))
    have hk4 : ¬ f' = 4#u32 := fun hh => hf4 (by rw [← hf, hh]; rfl)
    simp only [hk4, ↓reduceIte]
    simp only [hf4, ↓reduceIte] at hm
    rcases hs : skip (sBytes b) q e.val wt with _ | p'
    · simp [hs] at hm
    simp only [hs] at hm
    obtain ⟨hb1, hb2⟩ := skip_bound hs
    obtain ⟨r1, hr1, p'', rfl, hp''⟩ :=
      of_spec (skip_complete b q' e wt' (by omega) (by omega) (by rw [hq, hwt]; exact hs))
    rw [hr1]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    exact ih ty1 ty2 ty3 i i1 i2 i3 i4 i5 s1 s2 s3 ctx ks p'' a (by omega)
      (by rw [hp'']; exact hm) ⟨h1, h2, h3, h4, h5, h6, by omega⟩ hks hsc (by omega) hc
      (fun fc hcr => hfit fc (.skip hp hr0 hk1 hk2 hk3 hk4 hr1 hcr))

/-- Completeness of `load_request`. On a `Request` message `b` that the model accepts
    (`requestS`), with `13 * b.length + 32 ≤ 2^30`, `load_request` returns `Ok`. -/
theorem load_request_complete (hplat : System.Platform.numBits = 64) (b : Slice Std.U8)
    (hm : requestS (sBytes b) = some ()) (hsz : 13 * b.length + 32 ≤ 2^30) :
    proto.load_request b ⦃ r => ∃ rq vars, r = .Ok (rq, vars) ⦄ := by
  have hbl : b.length < 2^30 := by omega
  have hfit := reqFits_of b hsz
  have hlb : (Slice.len b).val = b.length := by simp [Slice.len, Slice.length]
  unfold proto.load_request
  have hn : ¬ Slice.len b > 4294967295#usize := by scalar_tac
  simp only [hn, ↓reduceIte]
  have hk0 : keysOf (alloc.vec.Vec.new Fld) = [] := rfl
  have hnl : (alloc.vec.Vec.new Std.U8).length = 0 := rfl
  exact request_loop_complete hplat b (Slice.len b) hlb hbl b.length _ _ _ _ _ _ _ _ _
    false false false (alloc.vec.Vec.new Fld) [] 0#usize #[] (by simp)
    (by rw [hlb]; unfold requestS at hm; rw [sBytes_size] at hm; exact hm)
    ⟨le_rfl, by simp, le_rfl, by simp, le_rfl, by simp, by simp [hnl]⟩
    (by simp [hk0]) (by simp [hk0]) (by simp [alloc.vec.Vec.new, alloc.vec.Vec.length])
    (ProtoEntity.fieldsOf_empty rfl) hfit


end CedarxProofs.ProtoStrict
