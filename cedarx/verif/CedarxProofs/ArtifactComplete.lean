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
import CedarxProofs.DecodeProgComplete
import CedarxProofs.HeightsDischarge
import CedarxProofs.JmpActAsm

/-!
# The decoder of the compiled policy set returns `Ok` on the encoder's bytes

The completeness versions of the loops of `Artifact.lean`: `rd_policies_loop_complete`,
`rd_sections_loop_complete`, and `rd_prog_complete`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation

namespace CedarxProofs.ArtifactComplete

open CedarxProofs CedarxProofs.DecodeInstr CedarxProofs.DecodeComplete CedarxProofs.Artifact

theorem rd_policies_loop_complete (v : alloc.vec.Vec Std.U8) (n : Std.Usize) :
    ∀ (qs : List (PolicyID × Effect)) (b b' : ByteArray) (ids : alloc.vec.Vec (alloc.vec.Vec Std.U8))
      (effs : alloc.vec.Vec Std.U8) (pp i : Std.Usize),
    foldEx pairF qs b = .ok b' → Pre b' v → pp.val = b.size →
    n.val = i.val + qs.length → ids.length = i.val → effs.length = i.val →
    cepa.rd_policies_loop v n ids effs pp i ⦃ r => ∃ ids' effs' q,
      r = .Ok (ids', effs', q) ∧
      ids'.val.map (fun x => x.val.map toU8) =
        ids.val.map (fun x => x.val.map toU8) ++ qs.map (fun p => utf8 p.1) ∧
      effs'.val.map (fun x => x.val) = effs.val.map (fun x => x.val) ++ qs.map (fun p => effNat p.2) ∧
      q.val = b'.size ⦄
  | [], b, b', ids, effs, pp, i, henc, h, hp, hn, hids, heffs => by
    cases henc
    unfold cepa.rd_policies_loop
    ite_else
    simp only [WP.spec_ok]
    exact ⟨_, _, _, rfl, by simp, by simp, hp⟩
  | p :: qs, b, b', ids, effs, pp, i, henc, h, hp, hn, hids, heffs => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    have h1 : Pre b1 v := h.of_ext (foldEx_ext pairF_ext hr)
    unfold pairF at hb1
    obtain ⟨b0, hb0, hb1'⟩ := except_bind_ok hb1
    cases hb1'
    simp at hn
    unfold cepa.rd_policies_loop
    ite_then
    apply WP.spec_bind (rd_string_complete hb0 (h1.of_ext (BExt.pushU8 _ _)) pp hp)
    rintro r ⟨bs, q, rfl, hbs, hq⟩
    rsimp
    apply WP.spec_bind (rd_byte_enc h1 q hq)
    rintro r ⟨y, q2, rfl, hy, hq2⟩
    rsimp
    have hyv : y.val = effNat p.2 := by
      rw [toU8_val hy, effectCode_toNat]
    have hle : effNat p.2 ≤ 1 := by cases p.2 <;> simp [effNat]
    ite_else
    have hl1 : ids.length < Usize.max := by scalar_tac
    have hl2 : effs.length < Usize.max := by scalar_tac
    step with alloc.vec.Vec.push_spec ids _ hl1 as ⟨ids1, hids1⟩
    step with alloc.vec.Vec.push_spec effs _ hl2 as ⟨effs1, heffs1⟩
    step as ⟨i1, hi1⟩
    apply spec_mono (rd_policies_loop_complete v n qs _ b' ids1 effs1 q2 i1 hr h
      (by rw [hq2, size_pushU8]) (by scalar_tac)
      (by have : ids1.length = ids.length + 1 := by simp [alloc.vec.Vec.length, hids1]
          scalar_tac)
      (by have : effs1.length = effs.length + 1 := by simp [alloc.vec.Vec.length, heffs1]
          scalar_tac))
    rintro r ⟨ids', effs', q', rfl, e1, e2, e5⟩
    refine ⟨ids', effs', q', rfl, ?_, ?_, e5⟩
    · rw [e1, hids1]; simp [hbs]
    · rw [e2, heffs1]; simp [hyv]

/-- The ids of the sections `qs` are above `last` and strictly increasing. -/
def Incr (last : Nat) : List (UInt32 × ByteArray) → Prop
  | [] => True
  | x :: xs => last < x.1.toNat ∧ Incr x.1.toNat xs

theorem rd_sections_loop_complete (v : alloc.vec.Vec Std.U8) (n : Std.Usize) :
    ∀ (qs : List (UInt32 × ByteArray)) (b b' : ByteArray)
      (ss : alloc.vec.Vec (Std.U32 × Std.Usize × Std.Usize)) (ls : Option (Std.Usize × Std.Usize))
      (pp : Std.Usize) (last : Std.U32) (i : Std.Usize),
    Wire.sectionsBody b qs = .ok b' → Pre b' v → pp.val = b.size →
    n.val = i.val + qs.length → ss.length ≤ i.val →
    Incr last.val qs → (∀ x ∈ qs, x.1 < Wire.sectionCritical ∨ x.1 = Wire.sectionLinks) →
    cepa.rd_sections_loop v n ss ls pp last i ⦃ r => ∃ ss' ls' q, r = .Ok (ss', ls', q) ∧
      secL v ss' = secL v ss ++ secW (qs.filter (fun x => x.1 ≠ Wire.sectionLinks)) ∧
      q.val = b'.size ∧ lsN ls' = lsOf b qs (lsN ls) ⦄
  | [], b, b', ss, ls, pp, last, i, henc, h, hp, hn, hss, hinc, hcrit => by
    simp only [Wire.sectionsBody] at henc
    cases henc
    unfold cepa.rd_sections_loop
    ite_else
    simp only [WP.spec_ok]
    exact ⟨_, _, _, rfl, by simp [secW], hp, rfl⟩
  | (id, s) :: qs, b, b', ss, ls, pp, last, i, henc, h, hp, hn, hss, hinc, hcrit => by
    simp only [Wire.sectionsBody] at henc
    split at henc
    · rename_i hsz
      have h1 : Pre (pushBytes (pushU32 (pushU32 b id) s.size.toUInt32) s) v :=
        h.of_ext (sectionsBody_ext henc)
      simp only [List.length_cons] at hn
      unfold cepa.rd_sections_loop
      ite_then
      apply WP.spec_bind (rd_word_enc (h1.of_ext ((BExt.pushU32 _ _).trans (BExt.pushBytes _ _)))
        pp hp)
      rintro r ⟨y, q, rfl, hy, hq⟩
      rsimp
      have hlinks := section_links_iff hy
      have hyv : y.val = id.toNat := by rw [toU32_val hy]
      have hcr := hcrit (id, s) List.mem_cons_self
      have hCR : cepa.SECTION_CRITICAL.val = 2147483648 := by
        unfold cepa.SECTION_CRITICAL; rfl
      have hinc1 : last.val < id.toNat := hinc.1
      have hno : ¬ y ≤ last := by scalar_tac
      simp only [hno, ↓reduceIte]
      have hl1 := h1.size_le
      simp only [size_pushBytes, size_pushU32] at hl1
      have hq2' : ∀ q2 : Std.Usize, q2.val = (pushU32 b id).size + 4 →
          q2.val = (pushU32 (pushU32 b id) s.size.toUInt32).size := by
        intro q2 h2; simp only [h2, size_pushU32]
      have body : (do
            let r1 ← decode.rd_word v q
            match r1 with
            | core.result.Result.Ok x1 =>
              let (len, q1) := x1
              let len1 ← lift (UScalar.cast .Usize len)
              let i1 := alloc.vec.Vec.len v
              let i2 ← i1 - q1
              if len1 > i2
              then
                ok (core.result.Result.Err (cepa.CepaError.Decode
                  (decode.DecodeError.End q1)))
              else
                let (ss1, ls1) ←
                  if y = cepa.SECTION_LINKS
                  then ok (ss, some (q1, len1))
                  else
                    do
                    let ss2 ← alloc.vec.Vec.push ss (y, q1, len1)
                    ok (ss2, ls)
                let p1 ← q1 + len1
                let i3 ← i + 1#usize
                cepa.rd_sections_loop v n ss1 ls1 p1 y i3
            | core.result.Result.Err e =>
              ok (core.result.Result.Err (cepa.CepaError.Decode e))) ⦃ r =>
            ∃ ss' ls' q, r = .Ok (ss', ls', q) ∧
              secL v ss' = secL v ss ++
                secW (((id, s) :: qs).filter (fun x => x.1 ≠ Wire.sectionLinks)) ∧
              q.val = b'.size ∧ lsN ls' = lsOf b ((id, s) :: qs) (lsN ls) ⦄ := by
        apply WP.spec_bind (rd_word_enc (h1.of_ext (BExt.pushBytes _ _)) q
          (by rw [hq, size_pushU32]))
        rintro r ⟨y2, q2, rfl, hy2, hq2⟩
        rsimp
        have hy2v : y2.val = s.size := by
          rw [toU32_val hy2]; exact UInt32.toNat_ofNat_of_lt' hsz
        have hq2'' := hq2' q2 hq2
        simp only [lift, Std.bind_ok]
        have hqv : q2.val ≤ (alloc.vec.Vec.len v).val := by
          simp only [alloc.vec.Vec.len_val]; simp only [size_pushU32] at hq2''; scalar_tac
        step as ⟨i2, hi2⟩
        have hcast : (UScalar.cast .Usize y2 : Std.Usize).val = s.size := by
          rw [U32.cast_Usize_val_eq, hy2v]
        have hnot : ¬ (UScalar.cast .Usize y2 : Std.Usize) > i2 := by
          simp only [size_pushU32] at hq2''
          have : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
          scalar_tac
        simp only [hnot, ↓reduceIte]
        have hbs := h1.bytes_append
        have hinc' : Incr id.toNat qs := hinc.2
        by_cases hyl : y = cepa.SECTION_LINKS
        · have hidl : id = Wire.sectionLinks := hlinks.1 hyl
          rw [ite_eq_left hyl]
          simp only [Std.bind_ok]
          step as ⟨p1, hp1⟩
          step as ⟨i3, hi3⟩
          apply spec_mono (rd_sections_loop_complete v n qs _ b' ss _ p1 y i3 henc h
            (by simp only [hp1, hq2'', hcast, size_pushBytes]) (by scalar_tac) (by scalar_tac)
            (by rw [hyv]; exact hinc') (fun x hx => hcrit x (List.mem_cons_of_mem _ hx)))
          rintro r ⟨ss', ls', q', rfl, e1, e2, e3⟩
          refine ⟨ss', ls', q', rfl, ?_, e2, ?_⟩
          · rw [e1]; simp [hidl]
          · rw [e3]; simp only [lsOf, hidl, ↓reduceIte, lsN, Option.map_some, hq2'', hcast]
        · have hidl : ¬ id = Wire.sectionLinks := fun e => hyl (hlinks.2 e)
          simp only [hyl, ↓reduceIte]
          have hl : ss.length < Usize.max := by scalar_tac
          step with alloc.vec.Vec.push_spec ss _ hl as ⟨ss1, hss1⟩
          step as ⟨p1, hp1⟩
          step as ⟨i3, hi3⟩
          apply spec_mono (rd_sections_loop_complete v n qs _ b' ss1 ls p1 y i3 henc h
            (by simp only [hp1, hq2'', hcast, size_pushBytes]) (by scalar_tac)
            (by have : ss1.length = ss.length + 1 := by simp [alloc.vec.Vec.length, hss1]
                scalar_tac)
            (by rw [hyv]; exact hinc') (fun x hx => hcrit x (List.mem_cons_of_mem _ hx)))
          rintro r ⟨ss', ls', q', rfl, e1, e2, e3⟩
          refine ⟨ss', ls', q', rfl, ?_, e2, ?_⟩
          · rw [e1, secL, secL, hss1]
            simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, secW,
              List.singleton_append, List.filter_cons, hidl, ne_eq, not_false_eq_true,
              decide_true, ↓reduceIte]
            congr 2
            rw [hq2'', hcast, toU32_val hy]
            rw [← hbs, List.map_take, List.map_drop]
          · rw [e3]; simp only [lsOf, hidl, ↓reduceIte]
      split
      · split
        · exfalso
          rename_i hc hne
          have hne' : ¬ y = cepa.SECTION_LINKS := by simpa using hne
          rcases hcr with hc2 | hc2
          · have : id.toNat < Wire.sectionCritical.toNat := hc2
            have h2 : Wire.sectionCritical.toNat = 2147483648 := by decide
            scalar_tac
          · exact hne' (hlinks.2 hc2)
        · exact body
      · exact body
    · cases henc

open CedarxProofs.HBlk in
/-- `rd_prog` on the bytes of one program of the compiled policy set: the count of result slots,
    then the program. -/
theorem rd_prog_complete (hplat : System.Platform.numBits = 64) {cp : CompiledProg} {nres : Nat}
    {b b' : ByteArray}
    (hk : ∀ i ∈ cp.instrs.toList, Decode.LitKind cp.lits i)
    (hsorted : (cp.lits.toList.flatMap DecodeLits.litBytes).length ≤ 2^30 → ∀ i ∈ cp.instrs.toList,
      DecodeProgComplete.SortOK (seedLits cp.lits).2 (seedLits cp.lits).1.data.data.toList i)
    (hheights : Closed 0 cp.instrs.toList (0 + cp.instrs.size) (fun _ => False) ∧
      Hw 0 cp.instrs.toList (some 0) none)
    (henc : Wire.encodeProgram (pushU32 b nres.toUInt32) (toPacked ⟨cp.instrs, cp.lits⟩).1
      (toPacked ⟨cp.instrs, cp.lits⟩).2 = .ok b') (hn : nres < 2^32)
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (hv : v.val.length ≤ 2^30) (pos : Std.Usize)
    (hp : pos.val = b.size) (nresU : Std.Usize) (hnu : nresU.val = nres) :
    cepa.rd_prog v pos nresU ⦃ r => ∃ rp q, r = .Ok (rp, q) ∧ q.val = b'.size ⦄ := by
  unfold cepa.rd_prog
  apply WP.spec_bind (rd_word_enc (h.of_ext (encodeProgram_ext henc)) pos hp)
  rintro r ⟨y, q, rfl, hy, hq⟩
  rsimp
  have hyv : y.val = nres := by rw [toU32_val hy]; exact UInt32.toNat_ofNat_of_lt' hn
  have hc : (UScalar.cast .Usize y : Std.Usize) = nresU := by
    apply UScalar.eq_of_val_eq; rw [U32.cast_Usize_val_eq, hyv, hnu]
  simp only [lift, Std.bind_ok, hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (DecodeProgComplete.decode_program_complete hplat (c := ⟨cp.instrs, cp.lits⟩)
    hk hsorted hheights henc h hv q (by rw [hq, size_pushU32]))
  rintro r ⟨rp, p3, rfl, hp3⟩
  rsimp
  exact ⟨_, _, rfl, hp3⟩

theorem sectionsBody_size : ∀ {ss : List (UInt32 × ByteArray)} {b b' : ByteArray},
    Wire.sectionsBody b ss = .ok b' → b.size + ss.length ≤ b'.size
  | [], b, b', h => by simp only [Wire.sectionsBody] at h; cases h; simp
  | (i, s) :: ss, b, b', h => by
    simp only [Wire.sectionsBody] at h
    split at h
    · have := sectionsBody_size h
      simp only [size_pushBytes, size_pushU32, List.length_cons] at this ⊢
      omega
    · cases h

theorem foldEx_pairF_size : ∀ {qs : List (PolicyID × Effect)} {b b' : ByteArray},
    foldEx pairF qs b = .ok b' → b.size + qs.length ≤ b'.size
  | [], b, b', h => by cases h; simp
  | p :: qs, b, b', h => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok h
    unfold pairF at hb1
    obtain ⟨b0, hb0, hb1'⟩ := except_bind_ok hb1
    cases hb1'
    obtain ⟨hlt, rfl⟩ := str_ok hb0
    have := foldEx_pairF_size hr
    simp only [size_pushU8, size_pushBytes, size_pushU32, List.length_cons] at this ⊢
    omega

set_option maxHeartbeats 800000 in
/-- `decode_policy_set` returns `Ok` on bytes written as `encodePolicySet` writes them: the
    sections `secs` (their ids strictly increasing, each below `sectionCritical` or the id of the
    links section), the policy table `hdr`, the kind `kind` and a program `cp` with `nres` result
    slots, `nres = slotsOf hdr.length nl kind`, when the reader of the links section returns `Ok`
    with `nl` links (`hlinks`). -/
theorem decode_gen_complete_l (hplat : System.Platform.numBits = 64) {md : Wire.Metadata}
    {secs : List (UInt32 × ByteArray)} {hdr : List (PolicyID × Effect)} {kind : Kind}
    {cp : CompiledProg} {nres nl : Nat} {b0 b2 bytes : ByteArray}
    (hmd : Wire.encodeMetadata "CEPA".toUTF8 { md with sections := secs } = .ok b0)
    (hcrit' : ∀ x ∈ secs, x.1 < Wire.sectionCritical ∨ x.1 = Wire.sectionLinks)
    (hord : Incr 0 secs)
    (hl1 : hdr.length < 2^32)
    (hb2 : foldEx pairF hdr (pushU32 b0 hdr.length.toUInt32) = .ok b2)
    (hlk : ∀ i ∈ cp.instrs.toList, Decode.LitKind cp.lits i)
    (hsorted : (cp.lits.toList.flatMap DecodeLits.litBytes).length ≤ 2^30 → ∀ i ∈ cp.instrs.toList,
      DecodeProgComplete.SortOK (seedLits cp.lits).2 (seedLits cp.lits).1.data.data.toList i)
    (hheights : CedarxProofs.HBlk.Closed 0 cp.instrs.toList (0 + cp.instrs.size) (fun _ => False) ∧
      CedarxProofs.HBlk.Hw 0 cp.instrs.toList (some 0) none)
    (hb3 : Wire.encodeProgram (pushU32 (pushU8 b2 (Wire.kindCode kind)) nres.toUInt32)
      (toPacked ⟨cp.instrs, cp.lits⟩).1 (toPacked ⟨cp.instrs, cp.lits⟩).2 = .ok bytes)
    (hnres : nres = slotsOf hdr.length nl kind) (hnl : nl ≤ hdr.length)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    (hvb : v.val.length ≤ 2^30)
    (hlinks : ∀ b1, (wire% str) (pushBytes (pushBytes (pushU32 "CEPA".toUTF8 Wire.version) md.hash)
        md.schemaId) md.payload = .ok b1 →
      ∀ (lsec : Option (Std.Usize × Std.Usize)) (ids : alloc.vec.Vec (alloc.vec.Vec Std.U8))
        (effs : alloc.vec.Vec Std.U8),
      lsN lsec = lsOf (pushU32 b1 secs.length.toUInt32) secs none →
      ids.val.map (fun x => x.val.map toU8) = hdr.map (fun x => utf8 x.1) →
      effs.val.map (fun x => x.val) = hdr.map (fun x => effNat x.2) →
      cepa.rd_links_at v lsec ⟨BitVec.ofNat 8 (kindNat kind)⟩ ids effs ⦃ r =>
        ∃ lk, r = .Ok lk ∧ lk.links.val.length = nl ⦄) :
    cepa.decode_policy_set v ⦃ r => ∃ kps, r = .Ok kps ⦄ := by
  obtain ⟨hhs, hsid, b1, hpay, hsl, hsec⟩ := encodeMetadata_ok hmd
  simp only at hhs hsid hpay hsl hsec
  have hpre : Pre bytes v := by rw [DecodeInstr.Pre, hv]
  have e4 : BExt (pushU8 b2 (Wire.kindCode kind)) bytes :=
    (BExt.pushU32 _ _).trans (encodeProgram_ext hb3)
  have e2 : BExt b2 bytes := (BExt.pushU8 _ _).trans e4
  have e1 : BExt (pushU32 b0 hdr.length.toUInt32) bytes :=
    (foldEx_ext pairF_ext hb2).trans e2
  have eP : BExt b0 bytes := (BExt.pushU32 _ _).trans e1
  have eS : BExt (pushU32 b1 secs.length.toUInt32) bytes :=
    (sectionsBody_ext hsec).trans eP
  have eB1 : BExt b1 bytes := (BExt.pushU32 _ _).trans eS
  have eI : BExt (pushBytes (pushBytes (pushU32 "CEPA".toUTF8 Wire.version) md.hash) md.schemaId)
      bytes := (str_ext hpay).trans eB1
  have eH : BExt (pushBytes (pushU32 "CEPA".toUTF8 Wire.version) md.hash) bytes :=
    (BExt.pushBytes _ _).trans eI
  have e0 : BExt (pushU32 "CEPA".toUTF8 Wire.version) bytes := (BExt.pushBytes _ _).trans eH
  have hvlen : v.length = bytes.size := by
    have := congrArg List.length hv
    simp only [List.length_map] at this
    rw [DecodeLits.size_eq_length]; exact this
  -- The first 8 bytes of the input.
  have hhead : (v.val.map toU8).take 8 = [67, 69, 80, 65, 1, 0, 0, 0] := by
    obtain ⟨t, ht⟩ := e0
    rw [hv, ← ht, header_bytes]; rfl
  have hbyte : ∀ (i : Nat) (x : UInt8), i < 8 →
      ([67, 69, 80, 65, 1, 0, 0, 0] : List UInt8)[i]? = some x →
      ∃ hi : i < v.val.length, v.val[i].val = x.toNat := by
    intro i x hi hx
    have hlen : 8 ≤ v.val.length := by
      have := congrArg List.length hhead; simp at this; omega
    refine ⟨by omega, ?_⟩
    have := congrArg (fun l => l[i]?) hhead
    simp only [List.getElem?_take, hi, ite_true, List.getElem?_map,
      List.getElem?_eq_getElem (show i < v.val.length by omega), Option.map_some] at this
    rw [hx] at this
    exact toU8_val (Option.some.inj this)
  obtain ⟨_, h0⟩ := hbyte 0 67 (by omega) rfl
  obtain ⟨_, h1⟩ := hbyte 1 69 (by omega) rfl
  obtain ⟨_, h2⟩ := hbyte 2 80 (by omega) rfl
  obtain ⟨_, h3⟩ := hbyte 3 65 (by omega) rfl
  unfold cepa.decode_policy_set
  dsimp only
  have hmx : ¬ (alloc.vec.Vec.len v > cepa.POLICY_SET_MAX) := by
    simp only [cepa.POLICY_SET_MAX]; scalar_tac
  rw [ite_eq_right_of_eq_false _ _ (eq_false hmx)]
  have hn4 : ¬ (alloc.vec.Vec.len v < 4#usize) := by scalar_tac
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn4)]
  simp only [UInt8.toNat_ofNat] at h0 h1 h2 h3
  step as ⟨i1, hi1⟩
  split
  · exfalso
    have := ‹(i1 != 67#u8) = true›
    simp only [bne_iff_ne, ne_eq] at this
    scalar_tac
  step as ⟨i2, hi2⟩
  split
  · exfalso
    have := ‹(i2 != 69#u8) = true›
    simp only [bne_iff_ne, ne_eq] at this
    scalar_tac
  step as ⟨i3, hi3⟩
  split
  · exfalso
    have := ‹(i3 != 80#u8) = true›
    simp only [bne_iff_ne, ne_eq] at this
    scalar_tac
  step as ⟨i4, hi4⟩
  split
  · exfalso
    have := ‹(i4 != 65#u8) = true›
    simp only [bne_iff_ne, ne_eq] at this
    scalar_tac
  -- The version.
  apply WP.spec_bind (rd_word_enc (hpre.of_ext e0) 4#usize (by rw [cepa_size]; rfl))
  rintro r ⟨y, q, rfl, hy, hq⟩
  rsimp
  have hy1 : y.val = 1 := by rw [toU32_val hy]; rfl
  have hA : cepa.CEPA_VERSION.val = 1 := by unfold cepa.CEPA_VERSION; rfl
  have hM : cepa.CEPA_MIN_VERSION.val = 1 := by unfold cepa.CEPA_MIN_VERSION; rfl
  split
  · exfalso; scalar_tac
  split
  · exfalso; scalar_tac
  -- The hash and the payload.
  have hH : (pushU32 "CEPA".toUTF8 Wire.version).size = 8 := by
    rw [size_pushU32, cepa_size]
  have hAt : cepa.SCHEMA_ID_AT.val = 40 := by unfold cepa.SCHEMA_ID_AT; rfl
  have hLn : cepa.HASH_LEN.val = 32 := by unfold cepa.HASH_LEN; rfl
  have hhs' : md.hash.size = 32 := hhs
  have hsid' : md.schemaId.size = 32 := hsid
  have hhash : ((v.val.drop 8).take 32).map toU8 = md.hash.data.toList := by
    have := (hpre.of_ext eH).bytes_append
    rw [hH, hhs'] at this
    exact this
  have hsidb : ((v.val.drop 40).take 32).map toU8 = md.schemaId.data.toList := by
    have := (hpre.of_ext eI).bytes_append
    rw [size_pushBytes, hH, hhs', hsid'] at this
    exact this
  have hlH := (hpre.of_ext eI).size_le
  simp only [size_pushBytes, hH, hhs', hsid'] at hlH
  step as ⟨i6, hi6⟩
  split
  · exfalso; scalar_tac
  have hqh : i6.val =
      (pushBytes (pushBytes (pushU32 "CEPA".toUTF8 Wire.version) md.hash) md.schemaId).size := by
    rw [hi6, size_pushBytes, size_pushBytes, hH, hhs', hsid', hAt, hLn]
  apply WP.spec_bind (rd_string_complete hpay (hpre.of_ext eB1) i6 hqh)
  rintro r ⟨pl, qp, rfl, hpl, hqp⟩
  rsimp
  -- The sections.
  have hsecsz := sectionsBody_size hsec
  have hsl' : secs.length.toUInt32.toNat = secs.length := UInt32.toNat_ofNat_of_lt' hsl
  have hbsz : bytes.size = v.length := hvlen.symm
  have hsB := eP.size_le
  apply WP.spec_bind (rd_count_complete (hpre.of_ext eS) qp hqp (by
    rw [hsl']; simp only [size_pushU32] at hsecsz hsB; omega))
  rintro r ⟨ns, qs, rfl, hns, hqs⟩
  rsimp
  have hns' : ns.val = secs.length := by rw [hns]; exact UInt32.toNat_ofNat_of_lt' hsl
  apply WP.spec_bind (rd_sections_loop_complete v ns secs _ b0 (alloc.vec.Vec.new _) none qs 0#u32
    0#usize hsec (hpre.of_ext eP) (by rw [hqs, size_pushU32]) (by simp [hns'])
    (by simp [alloc.vec.Vec.length]) (by simpa using hord) hcrit')
  rintro r ⟨secs', lsec, qs2, rfl, hsecs, hqs2, hlsec⟩
  rsimp
  -- The policy table.
  have hpsz := foldEx_pairF_size hb2
  have hl1' : hdr.length.toUInt32.toNat = hdr.length := UInt32.toNat_ofNat_of_lt' hl1
  have hb1sz := e2.size_le
  apply WP.spec_bind (rd_count_complete (hpre.of_ext e1) qs2 hqs2 (by
    rw [hl1']; simp only [size_pushU32] at hpsz hb1sz; omega))
  rintro r ⟨n, q1, rfl, hn, hq1⟩
  rsimp
  have hn' : n.val = hdr.length := by rw [hn]; exact UInt32.toNat_ofNat_of_lt' hl1
  apply WP.spec_bind (rd_policies_loop_complete v n hdr _ b2
    (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) q1 0#usize hb2 (hpre.of_ext e2)
    (by rw [hq1]; simp only [size_pushU32])
    (by simp [hn']) (by simp [alloc.vec.Vec.length]) (by simp [alloc.vec.Vec.length]))
  rintro r ⟨ids, effs, p2, rfl, hids, heffs, hp2⟩
  simp only [alloc.vec.Vec.new] at hids heffs
  rsimp
  -- The kind byte.
  apply WP.spec_bind (rd_byte_enc (hpre.of_ext e4) p2 hp2)
  rintro r ⟨y, p3, rfl, hy, hp3⟩
  rsimp
  have hyv : y.val = kindNat kind := by rw [toU8_val hy, kindCode_toNat]
  have hyk : y = ⟨BitVec.ofNat 8 (kindNat kind)⟩ := by
    apply UScalar.eq_of_val_eq; rw [hyv]
    show kindNat kind = (BitVec.ofNat 8 (kindNat kind)).toNat
    rw [BitVec.toNat_ofNat]; cases kind <;> rfl
  have hp3' : p3.val = (pushU8 b2 (Wire.kindCode kind)).size := by
    rw [hp3, size_pushU8]
  have hkok : cepa.kind_ok y = Result.ok true := by
    unfold cepa.kind_ok
    have hF : cepa.KIND_FULL.val = 0 := by unfold cepa.KIND_FULL; rfl
    have hD : cepa.KIND_DECISION.val = 1 := by unfold cepa.KIND_DECISION; rfl
    cases kind with
    | full =>
      have : y = cepa.KIND_FULL := UScalar.eq_of_val_eq (by rw [hyv, hF]; rfl)
      simp [this]
    | decision =>
      have h1 : ¬ y = cepa.KIND_FULL := by
        intro e; have := congrArg UScalar.val e; rw [hyv, hF] at this; simp [kindNat] at this
      have h2 : y = cepa.KIND_DECISION := UScalar.eq_of_val_eq (by rw [hyv, hD]; rfl)
      simp [h2]
  rw [hkok, Std.bind_ok]
  simp only [↓reduceIte]
  -- The links section.
  rw [hyk]
  apply WP.spec_bind (hlinks b1 hpay lsec ids effs (by simpa [lsN] using hlsec) hids heffs)
  rintro r ⟨lk, rfl, hnlk⟩
  rsimp
  -- The number of result slots of the program.
  have hslots : cepa.prog_slots ⟨BitVec.ofNat 8 (kindNat kind)⟩ n (alloc.vec.Vec.len lk.links)
      ⦃ r => r.val = nres ⦄ := by
    unfold cepa.prog_slots
    have hF : cepa.KIND_FULL.val = 0 := by unfold cepa.KIND_FULL; rfl
    cases kind with
    | full =>
      have : (⟨BitVec.ofNat 8 (kindNat .full)⟩ : Std.U8) = cepa.KIND_FULL :=
        UScalar.eq_of_val_eq (by rw [hF]; rfl)
      simp only [this, ↓reduceIte]
      have hnlk' : lk.links.length = nl := hnlk
      have hle : (alloc.vec.Vec.len lk.links).val ≤ n.val := by
        simp only [alloc.vec.Vec.len_val]; omega
      step as ⟨z, hz⟩
      rw [hz, hnres, hn']; simp only [alloc.vec.Vec.len_val, slotsOf]
      omega
    | decision =>
      have : ¬ (⟨BitVec.ofNat 8 (kindNat .decision)⟩ : Std.U8) = cepa.KIND_FULL := by
        intro e; have := congrArg UScalar.val e; rw [hF] at this; exact absurd this (by decide)
      simp only [this, ↓reduceIte, WP.spec_ok]
      rw [hnres]; rfl
  apply WP.spec_bind hslots
  rintro nresU hnu
  have hnr : nres < 2^32 := by
    rw [hnres]; cases kind <;> simp only [slotsOf] <;> omega
  -- The program, then no trailing bytes.
  apply WP.spec_bind (rd_prog_complete hplat (cp := cp) hlk hsorted hheights hb3 hnr hpre hvb
    p3 hp3' nresU hnu)
  rintro r ⟨rp, p4, rfl, hp4⟩
  rsimp
  split
  · exfalso
    have := ‹(p4 != alloc.vec.Vec.len v) = true›
    simp only [bne_iff_ne, ne_eq] at this
    clear * - this hp4 hvlen
    scalar_tac
  · simp only [WP.spec_ok]
    exact ⟨_, rfl⟩


set_option maxHeartbeats 800000 in
/-- `decode_policy_set` returns `Ok` on bytes written as `encodePolicySet` writes them for a set
    without links: the sections `secs` (their ids below `sectionCritical` and strictly
    increasing), the policy table `hdr`, the kind `kind` and a program `cp` with `nres` result
    slots, `nres = slotsOf hdr.length 0 kind`. -/
theorem decode_gen_complete (hplat : System.Platform.numBits = 64) {md : Wire.Metadata}
    {secs : List (UInt32 × ByteArray)} {hdr : List (PolicyID × Effect)} {kind : Kind}
    {cp : CompiledProg} {nres : Nat} {b0 b2 bytes : ByteArray}
    (hmd : Wire.encodeMetadata "CEPA".toUTF8 { md with sections := secs } = .ok b0)
    (hcrit' : ∀ x ∈ secs, x.1 < Wire.sectionCritical ∨ x.1 = Wire.sectionLinks)
    (hcrit'' : ∀ x ∈ secs, x.1 < Wire.sectionCritical)
    (hord : Incr 0 secs)
    (hl1 : hdr.length < 2^32)
    (hb2 : foldEx pairF hdr (pushU32 b0 hdr.length.toUInt32) = .ok b2)
    (hlk : ∀ i ∈ cp.instrs.toList, Decode.LitKind cp.lits i)
    (hsorted : (cp.lits.toList.flatMap DecodeLits.litBytes).length ≤ 2^30 → ∀ i ∈ cp.instrs.toList,
      DecodeProgComplete.SortOK (seedLits cp.lits).2 (seedLits cp.lits).1.data.data.toList i)
    (hheights : CedarxProofs.HBlk.Closed 0 cp.instrs.toList (0 + cp.instrs.size) (fun _ => False) ∧
      CedarxProofs.HBlk.Hw 0 cp.instrs.toList (some 0) none)
    (hb3 : Wire.encodeProgram (pushU32 (pushU8 b2 (Wire.kindCode kind)) nres.toUInt32)
      (toPacked ⟨cp.instrs, cp.lits⟩).1 (toPacked ⟨cp.instrs, cp.lits⟩).2 = .ok bytes)
    (hnres : nres = slotsOf hdr.length 0 kind)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    (hvb : v.val.length ≤ 2^30) :
    cepa.decode_policy_set v ⦃ r => ∃ kps, r = .Ok kps ⦄ := by
  refine decode_gen_complete_l hplat hmd hcrit' hord hl1 hb2 hlk hsorted hheights hb3 hnres
    (Nat.zero_le _) v hv hvb ?_
  intro b1 _ lsec ids effs hls _ _
  have hls0 : lsec = none := by
    rw [lsOf_noLinks _ _ _ hcrit''] at hls
    cases lsec with
    | none => rfl
    | some _ => simp [lsN] at hls
  subst hls0
  unfold cepa.rd_links_at links.no_links
  simp only [Std.bind_ok, WP.spec_ok]
  exact ⟨_, rfl, rfl⟩

/-- The program of a compiled policy set without templates has heights:
    `HDischarge.decisionProg_heights` and `fullProg_heights` for the code that `PathOK` assembles.
    -/
theorem pathOK_heights {schema : Schema} {ps : Policies} {kind : Kind} {cp : CompiledProg}
    (h : PathOK schema ps kind cp) :
    CedarxProofs.HDischarge.HeightsAssembled schema.ets cp := by
  cases kind with
  | full =>
    obtain ⟨ms, hms, ha⟩ := h
    exact HDischarge.fullProg_heights hms ha
  | decision =>
    obtain ⟨ms, hms, ha⟩ := h
    exact HDischarge.decisionProg_heights hms ha

/-- Every vector `v` that holds the bytes of a compiled policy set returned by `encodePolicySet`
    has at most `2^30` elements: `encodePolicySet` rejects a larger result (`policySetMax`). -/
theorem length_le_of_encodePolicySet {md : Wire.Metadata} {cps : PCompiledPolicySet}
    {bytes : ByteArray} (h : Wire.encodePolicySet md cps = .ok bytes) (v : alloc.vec.Vec Std.U8)
    (hv : v.val.map toU8 = bytes.data.toList) : v.val.length ≤ 2^30 := by
  have hs := Cedarc.Proof.encodePolicySet_size_le h
  have := congrArg List.length hv
  simp only [List.length_map] at this
  rw [this, ← DecodeLits.size_eq_length]
  exact hs

/-- **`decode_policy_set` returns `Ok` on the bytes of
    `compilePolicySetEncoded ps schema kind md`.** Hypothesis: the sections of `md` have strictly
    increasing ids (`hord`; the decoder rejects a compiled policy set whose section ids do not
    increase, and `encodePolicySet` does not check it). The bound of `2^30` bytes that the decoder
    checks is given by `encodePolicySet` (`length_le_of_encodePolicySet`). The `jmpact` tables are
    sorted by construction (`JmpActAsm.sortOK_of_assembled`). -/
theorem decode_policy_set_complete (hplat : System.Platform.numBits = 64) {schema : Schema}
    {ps : Policies} {kind : Kind} {md : Wire.Metadata} {bytes : ByteArray}
    (h : Cedarc.compilePolicySetEncoded ps schema kind md = .ok bytes) (hord : Incr 0 md.sections)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList) :
    cepa.decode_policy_set v ⦃ r => ∃ kps, r = .Ok kps ⦄ := by
  have hvb : v.val.length ≤ 2^30 := by
    have h' := h
    unfold Cedarc.compilePolicySetEncoded at h'
    obtain ⟨_, -, he⟩ := except_bind_ok h'
    exact length_le_of_encodePolicySet he v hv
  obtain ⟨cp, b2, hpath, hl1, ⟨b0, hmd, hb2⟩, hb3, hcrit⟩ := compilePolicySetEncoded_ok h
  obtain ⟨_, _, hasm⟩ := hpath.assemble
  have hlk := Decode.resolveHints_litKind (ets := schema.ets) (Decode.assembleProg_litKind hasm)
  rw [← foldEx_pairF] at hb2
  have hmd' : Wire.encodeMetadata "CEPA".toUTF8 { md with sections := md.sections } = .ok b0 := hmd
  exact decode_gen_complete hplat (secs := md.sections) (hdr := ps.map fun p => (p.id, p.effect))
    hmd' (fun x hx => .inl (hcrit x hx)) hcrit hord (by simpa using hl1)
    (by simpa using hb2) hlk (fun hsz => JmpActAsm.sortOK_of_assembled hasm hsz) (pathOK_heights hpath) hb3
    (by cases kind <;> simp [nresOf, slotsOf]) v hv hvb

/-- What `decode_policy_set_correct` states of the set `kps` decoded from the bytes `v` of
    `compilePolicySetEncoded ps schema kind md`. -/
abbrev DecodedArtifact (schema : Schema) (ps : Policies) (kind : Kind) (md : Wire.Metadata)
    (v : alloc.vec.Vec Std.U8) (kps : cepa.KPolicySet) : Prop :=
  ((v.val.drop 8).take 32).map toU8 = md.hash.data.toList ∧
  ((v.val.drop 40).take 32).map toU8 = md.schemaId.data.toList ∧
  kps.payload.val.map toU8 = utf8 md.payload ∧
  kps.version.val = Wire.version.toNat ∧
  secL v kps.sections = secW md.sections ∧
  kps.ids.val.map (fun x => x.val.map toU8) = ps.map (fun p => utf8 p.id) ∧
  kps.effects.val.map (fun x => x.val) = ps.map (fun p => effNat p.effect) ∧
  kps.kind.val = kindNat kind ∧
  ArtifactOK schema ps kind kps.prog ∧
  kps.links.templates.val = [] ∧ kps.links.links.val = []

/-- **Compiled policy set roundtrip.** The decoder returns `Ok` on the bytes of
    `compilePolicySetEncoded`, and the decoded set is the compiled one (`DecodedArtifact`). The
    hypotheses are those of `decode_policy_set_complete`. -/
theorem artifact_roundtrip (hplat : System.Platform.numBits = 64) {schema : Schema}
    {ps : Policies} {kind : Kind} {md : Wire.Metadata} {bytes : ByteArray}
    (h : Cedarc.compilePolicySetEncoded ps schema kind md = .ok bytes) (hord : Incr 0 md.sections)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList) :
    ∃ kps, cepa.decode_policy_set v = Result.ok (.Ok kps) ∧ DecodedArtifact schema ps kind md v kps := by
  obtain ⟨r, hr, kps, rfl⟩ := of_spec (decode_policy_set_complete hplat h hord v hv)
  exact ⟨kps, hr, ok_of_spec (decode_policy_set_correct hplat h v hv) hr kps rfl⟩

end CedarxProofs.ArtifactComplete
