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

import CedarxProofs.LinksDecode
import CedarxProofs.ArtifactComplete
import CedarxProofs.ProtoName


/-!
# The decoder returns `Ok` on a compiled policy set with templates

The completeness versions of the readers of `LinksDecode.lean`. `rd_uid_ok`, `rd_slot_uid_ok`,
`rd_templates_loop_ok`, `rd_rows_loop_ok`, `rd_forbids_ok` and `rd_links_ok` state that each
reader returns `Ok` on the bytes that `Wire.encodeLinks` writes; the facts about the values they
return are those of the soundness lemmas of `LinksDecode.lean`, which the proofs reuse.

* The type names of the UIDs of the rows pass `enc_name_ok` with no hypothesis: `encName`
  doubles each `:` of a component and ends each component with `:/` (`colOk_encName`).
* A template passes `rtest_ok` because `compileSetT` rejects a template without a slot
  (`compileSetT_hasSlot`).
* The programs of the templates and the forbids program are assembled programs with heights
  (`ProgC`, from `HDischarge.templateBlock_heights`, `templateDecisionBlock_heights` and
  `forbidsProg_heights`), so `rd_prog` returns `Ok` on them (`rd_prog_c`).

`decode_policy_set_complete_t` composes them with `ArtifactComplete.decode_gen_complete_l`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation

namespace CedarxProofs.LinksComplete

open CedarxProofs CedarxProofs.DecodeInstr CedarxProofs.Decode CedarxProofs.Artifact
open CedarxProofs.Shift CedarxProofs.Links CedarxProofs.Pack CedarxProofs.LinksDecode
open CommonProofs (escB)

/-- The bytes `l` pass the test of `enc_name_ok`: every byte `58` (`:`) is followed by `58` or
    `47` (`/`). -/
def colOk : List UInt8 → Bool
  | [] => true
  | x :: r =>
    if x = 58 then
      match r with
      | y :: r' => (y == 58 || y == 47) && colOk r'
      | [] => false
    else colOk r

theorem colOk_ne {x : UInt8} (hx : x ≠ 58) (r : List UInt8) : colOk (x :: r) = colOk r := by
  cases r <;> simp [colOk, hx]

theorem colOk_58_cons (y : UInt8) (r : List UInt8) :
    colOk (58 :: y :: r) = ((y == 58 || y == 47) && colOk r) := by
  simp [colOk]

theorem colOk_58_nil : colOk [58] = false := by simp [colOk]

theorem colOk_append : ∀ (a b : List UInt8), colOk a = true → colOk (a ++ b) = colOk b
  | [], _, _ => rfl
  | x :: r, b, h => by
    by_cases hx : x = 58
    · subst hx
      cases r with
      | nil => simp [colOk_58_nil] at h
      | cons y r' =>
        rw [colOk_58_cons, Bool.and_eq_true] at h
        rw [List.cons_append, List.cons_append, colOk_58_cons, colOk_append r' b h.2, h.1]; simp
    · rw [colOk_ne hx] at h
      rw [List.cons_append, colOk_ne hx]
      exact colOk_append r b h

theorem colOk_escB : ∀ (l : List UInt8), colOk (escB l) = true
  | [] => rfl
  | x :: r => by
    simp only [escB]
    split
    · rw [colOk_58_cons]; simp only [beq_self_eq_true, Bool.true_or, Bool.true_and]
      exact colOk_escB r
    · rename_i h
      rw [colOk_ne h]
      exact colOk_escB r

theorem colOk_encB (path : List String) (id : String) : colOk (ProtoName.encB path id) = true := by
  unfold ProtoName.encB
  induction path with
  | nil => simpa using colOk_escB _
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    rw [colOk_append _ _ (colOk_escB _), List.cons_append, List.cons_append, List.nil_append,
      colOk_58_cons]
    simpa using ih

theorem colOk_encName (n : Name) : colOk (utf8 (encName n)) = true := by
  unfold encName
  rw [ProtoName.utf8_encComps]
  exact colOk_encB _ _

theorem slice_cons (v : alloc.vec.Vec Std.U8) {i e : Nat} (hi : i < e) (he : e ≤ v.val.length) :
    ((v.val.drop i).take (e - i)).map toU8 =
      toU8 (v.val[i]'(by omega)) :: ((v.val.drop (i + 1)).take (e - (i + 1))).map toU8 := by
  rw [List.drop_eq_getElem_cons (by omega), show e - i = (e - (i + 1)) + 1 by omega,
    List.take_succ_cons, List.map_cons]

theorem enc_name_ok_loop_true (b : alloc.vec.Vec Std.U8) (e : Std.Usize) (he : e.val ≤ b.length) :
    ∀ (m : Nat) (i : Std.Usize), e.val - i.val ≤ m →
      colOk (((b.val.drop i.val).take (e.val - i.val)).map toU8) = true →
      cepa.enc_name_ok_loop b e i ⦃ r => r = true ⦄ := by
  intro m
  induction m with
  | zero =>
    intro i hm _
    rw [cepa.enc_name_ok_loop]
    have : ¬ (i < e) := by scalar_tac
    simp [this]
  | succ m ih =>
    intro i hm hc
    rw [cepa.enc_name_ok_loop]
    by_cases hlt : i < e
    swap
    · simp [hlt]
    simp only [hlt, ↓reduceIte]
    have hlt' : i.val < e.val := by scalar_tac
    have hel : e.val ≤ b.val.length := he
    rw [slice_cons b hlt' hel] at hc
    step as ⟨x, hx⟩
    have hx' : b.val[i.val]'(by omega) = x := by simp [hx]
    rw [hx'] at hc
    split
    · rename_i h58
      have ht : toU8 x = 58 := by rw [h58]; rfl
      have hi1 : i.val + 1 < e.val := by
        by_contra hno
        rw [show e.val - (i.val + 1) = 0 by omega] at hc
        rw [ht] at hc; simp [colOk_58_nil] at hc
      rw [slice_cons b hi1 hel, ht, colOk_58_cons] at hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
      step as ⟨d, hd⟩
      have hnot : ¬ (d < 2#usize) := by scalar_tac
      simp only [hnot, ↓reduceIte]
      step as ⟨j, hj⟩
      step as ⟨c, hc'⟩
      have hcv : b.val[i.val + 1]'(by omega) = c := by simp [hc', hj]
      rw [hcv] at hc
      obtain ⟨hcc, hrest⟩ := hc
      have hrec : ∀ j2 : Std.Usize, j2.val = i.val + 2 →
          cepa.enc_name_ok_loop b e j2 ⦃ r => r = true ⦄ := fun j2 hj2 =>
        ih j2 (by scalar_tac) (by rw [show j2.val = i.val + 1 + 1 by omega]; exact hrest)
      split
      · split
        · exfalso
          rename_i h1 h2
          rcases hcc with h | h
          · apply (by simpa using h1 : c ≠ 58#u8); exact toU8_inj (by rw [h]; rfl)
          · apply (by simpa using h2 : c ≠ 47#u8); exact toU8_inj (by rw [h]; rfl)
        · step as ⟨j2, hj2⟩
          exact hrec j2 (by scalar_tac)
      · step as ⟨j2, hj2⟩
        exact hrec j2 (by scalar_tac)
    · rename_i h58
      have ht : toU8 x ≠ 58 := fun e => h58 (toU8_inj (by rw [e]; rfl))
      rw [colOk_ne ht] at hc
      step as ⟨j, hj⟩
      exact ih j (by scalar_tac) (by rw [show j.val = i.val + 1 by scalar_tac]; exact hc)

theorem enc_name_ok_true (b : alloc.vec.Vec Std.U8) (o n : Std.Usize)
    (h : o.val + n.val ≤ b.length)
    (hc : colOk (((b.val.drop o.val).take n.val).map toU8) = true) :
    cepa.enc_name_ok b o n ⦃ r => r = true ⦄ := by
  unfold cepa.enc_name_ok
  step as ⟨e, he⟩
  exact enc_name_ok_loop_true b e (by scalar_tac) _ o (Nat.le_refl _)
    (by rw [show e.val - o.val = n.val by scalar_tac]; exact hc)

/-! ### UIDs -/

/-- `rd_uid` returns `Ok` on the bytes of a UID (`uidF`). -/
theorem rd_uid_ok (u : EntityUID) {b b' : ByteArray}
    (h : uidF u b = .ok b') {v : alloc.vec.Vec Std.U8} (hpre : Pre b' v) (pos : Std.Usize)
    (hp : pos.val = b.size) (out : alloc.vec.Vec Std.U8)
    (hout : out.length + (b'.size - b.size) + 1 ≤ Usize.max) :
    cepa.rd_uid v pos out ⦃ r => ∃ q, r.1 = .Ok q ⦄ := by
  obtain ⟨b1, hb1, hb2⟩ := except_bind_ok h
  have e1 : BExt b1 b' := str_ext hb2
  unfold cepa.rd_uid
  apply WP.spec_bind (DecodeComplete.rd_str_complete hb1 (hpre.of_ext e1) pos hp)
  rintro r ⟨to', tn, q, rfl, hto, htn, hq, hbytes, hle⟩
  simp only
  apply WP.spec_bind (enc_name_ok_true v to' tn hle (by rw [hbytes]; exact colOk_encName u.ty))
  rintro ok' rfl
  simp only [↓reduceIte]
  apply WP.spec_bind (DecodeComplete.rd_str_complete hb2 hpre q hq)
  rintro r ⟨eo, en, q2, rfl, heo, hen, hq2, hbytes2, hle2⟩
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
  have l2 : o2.val.length = out.val.length + 5 := by rw [ho2]; simp [l1, hxl1]
  step with push_bytes_spec o2 v to' tn (by simp only [alloc.vec.Vec.length]; omega)
    (by simp only [alloc.vec.Vec.length]; omega) as ⟨o3, ho3⟩
  have l3 : o3.val.length = out.val.length + 5 + tn.val := by
    rw [ho3]; simp only [List.length_append, List.length_take, List.length_drop, l2]
    simp only [alloc.vec.Vec.length] at hle; omega
  step as ⟨w2, hw2⟩
  step with push_u32_spec o3 w2 (by simp only [alloc.vec.Vec.length]; omega) as ⟨o4, xs2, ho4, hxs2⟩
  have hxl2 : xs2.length = 4 := by have := congrArg List.length hxs2; simpa [le32] using this
  have l4 : o4.val.length = out.val.length + 9 + tn.val := by rw [ho4]; simp [l3, hxl2]; omega
  step with push_bytes_spec o4 v eo en (by simp only [alloc.vec.Vec.length]; omega)
    (by simp only [alloc.vec.Vec.length]; omega) as ⟨o5, ho5⟩
  exact ⟨_, rfl⟩

/-- `rd_slot_uid` returns `Ok` on the UID of a slot test, or on nothing for `TEST_NONE`. -/
theorem rd_slot_uid_ok (T : SlotTest) (test : Std.U8)
    (ht : test.val = testNat T) (o : Option EntityUID) (ho : o.isSome ↔ T ≠ .none)
    {b b' : ByteArray} (h : foldEx uidF o.toList b = .ok b') {v : alloc.vec.Vec Std.U8}
    (hpre : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size) (out : alloc.vec.Vec Std.U8)
    (hout : out.length + (b'.size - b.size) + 1 ≤ Usize.max) :
    cepa.rd_slot_uid v pos test out ⦃ r => ∃ q, r.1 = .Ok q ⦄ := by
  unfold cepa.rd_slot_uid
  cases o with
  | none =>
    have hT : T = .none := by simpa using ho
    rw [ite_eq_left_of_eq_true _ _ (eq_true ((test_none_iff ht).2 hT))]
    simp
  | some u =>
    have hT : T ≠ .none := by simpa using ho
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hT ((test_none_iff ht).1 e)))]
    simp only [Option.toList_some, foldEx] at h
    obtain ⟨c, hc, hcc⟩ := except_bind_ok h
    cases hcc
    exact rd_uid_ok u hc hpre pos hp out hout

/-! ### Programs of the links section -/

/-- `p` is the packed program of an assembled program that has heights. -/
def ProgC (ets : EntitySchema) (p : PProg) : Prop :=
  ∃ cp c, p = progOf ets cp p.nres ∧ assembleProg 1 c = .ok cp ∧
    HDischarge.HeightsAssembled ets cp

/-- `rd_prog` returns `Ok` on the bytes of a program of the links section. -/
theorem rd_prog_c (hplat : System.Platform.numBits = 64) {ets : EntitySchema} {p : PProg}
    {b b' : ByteArray} (henc : Wire.encodeProg b p = .ok b') (hc : ProgC ets p)
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (hv : v.val.length ≤ 2^30) (pos : Std.Usize)
    (hp : pos.val = b.size) (nresU : Std.Usize) (hnu : nresU.val = p.nres) :
    cepa.rd_prog v pos nresU ⦃ r => ∃ rp q, r = .Ok (rp, q) ∧ q.val = b'.size ⦄ := by
  obtain ⟨cp, c, hp', has, hh⟩ := hc
  rw [hp'] at henc
  obtain ⟨hn, henc'⟩ := encodeProg_progOf henc
  exact ArtifactComplete.rd_prog_complete hplat (cp := resolveHints ets cp)
    (resolveHints_litKind (assembleProg_litKind has)) (JmpActAsm.sortOK_of_assembled has) hh
    henc' hn h hv pos hp nresU hnu

/-! ### Templates -/

/-- The conditions on a compiled template under which `rd_templates` accepts it: its block has
    one result slot and is a program with heights, and it has a slot test. -/
def TplC (ets : EntitySchema) (ct : PTemplate) : Prop :=
  ct.prog.nres = 1 ∧ ProgC ets ct.prog ∧ (ct.ptest ≠ .none ∨ ct.rtest ≠ .none)

theorem rd_templates_loop_ok (hplat : System.Platform.numBits = 64) (ets : EntitySchema)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.length ≤ 2^30) (n : Std.Usize) :
    ∀ (qs : List PTemplate) (b b' : ByteArray) (ts : alloc.vec.Vec links.KTemplate) (pp i : Std.Usize),
    foldEx tplF qs b = .ok b' → Pre b' v → pp.val = b.size →
    n.val = i.val + qs.length → ts.val.length = i.val →
    (∀ ct ∈ qs, TplC ets ct) →
    cepa.rd_templates_loop v n ts pp i ⦃ r => ∃ ts' q, r = .Ok (ts', q) ∧ q.val = b'.size ⦄
  | [], b, b', ts, pp, i, henc, h, hp, hn, hts, _ => by
    cases henc
    unfold cepa.rd_templates_loop
    ite_else
    simp only [WP.spec_ok]
    exact ⟨_, _, rfl, hp⟩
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
    obtain ⟨hn1, hsrc1, hslot⟩ := hsrc ct (by simp)
    unfold cepa.rd_templates_loop
    ite_then
    apply WP.spec_bind (DecodeComplete.rd_string_complete hb0 (h1.of_ext ((((BExt.pushU8 _ _).trans
      (BExt.pushU8 _ _)).trans (BExt.pushU8 _ _)).trans eP)) pp hp)
    rintro r ⟨bs, q, rfl, -, hq⟩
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
    have := testNat_le ct.rtest
    have hrt : cepa.rtest_ok y2 y3 ⦃ r => r = true ⦄ := by
      unfold cepa.rtest_ok
      have hr2 : y3 ≤ links.TEST_IN := by scalar_tac
      simp only [hr2, ↓reduceIte]
      split
      · simp
      · rename_i hne
        have hp0 : y2 = links.TEST_NONE := by
          have := hne; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this; exact this
        have hpn : ct.ptest = .none := (test_none_iff hy2v).1 hp0
        have hrn : ct.rtest ≠ .none := by
          rcases hslot with h' | h'
          · exact absurd hpn h'
          · exact h'
        simp only [WP.spec_ok, bne_iff_ne, ne_eq]
        exact fun e => hrn ((test_none_iff hy3v).1 e)
    apply WP.spec_bind hrt
    rintro ok' rfl
    simp only [↓reduceIte]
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
    apply WP.spec_bind (rd_prog_c hplat (ets := ets) hprog hsrc1 h1 hv ql
      (by simp only [hql, size_pushU32, size_pushU8]) 1#usize (by rw [hn1]; rfl))
    rintro r ⟨rp, q5, rfl, hq5⟩
    rsimp
    simp only [size_pushBytes, size_pushU32, size_pushU8] at hq5
    step as ⟨e5, he5⟩
    ite_else
    have hl : ts.length < Usize.max := by scalar_tac
    step with alloc.vec.Vec.push_spec ts _ hl as ⟨ts1, hts1⟩
    step as ⟨i1, hi1⟩
    exact rd_templates_loop_ok hplat ets v hv n qs _ b' ts1 q5 i1 hr h
      (by simp only [hq5, size_pushBytes, size_pushU32, size_pushU8]) (by scalar_tac)
      (by simp [hts1, hts]; scalar_tac) (fun c hc => hsrc c (by simp [hc]))

/-! ### Rows -/

theorem map_toU8_inj : ∀ {a b : List Std.U8}, a.map toU8 = b.map toU8 → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: a, y :: b, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [toU8_inj h.1, map_toU8_inj h.2]

theorem vec_eq_true {a b : alloc.vec.Vec Std.U8} (h : a.val.map toU8 = b.val.map toU8) :
    cepa.vec_eq a b ⦃ r => r = true ⦄ := by
  have e := map_toU8_inj h
  unfold cepa.vec_eq
  have hl : alloc.vec.Vec.len a = alloc.vec.Vec.len b := by
    apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, e]
  simp only [hl, ↓reduceIte]
  apply WP.spec_mono (bytes_eq_spec a 0#usize b 0#usize _)
  intro r hr
  apply hr.2
  simp only [alloc.vec.Vec.len, alloc.vec.Vec.length] at hl ⊢
  refine ⟨by simp [e], by simp, by simp [e]⟩

/-- `rd_rows` returns `Ok` on the bytes of the rows `qs`, whose ids and effects are the entries
    `base + k`, ... of the policy table `ids`, `effects` (`hI`, `hE`). -/
theorem rd_rows_loop_ok (hplat : System.Platform.numBits = 64) (ets : EntitySchema)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.length ≤ 2^30) (n : Std.Usize)
    (ts : alloc.vec.Vec links.KTemplate)
    (tps : List PTemplate) (hts : List.Forall₂ (TplR ets) tps ts.val)
    (ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (effects : alloc.vec.Vec Std.U8) (base : Std.Usize)
    (hbn : base.val + n.val ≤ ids.val.length) (heff : effects.val.length = ids.val.length) :
    ∀ (qs : List PLink) (b b' : ByteArray) (ls : alloc.vec.Vec links.KLink) (pp k : Std.Usize),
    foldEx linkF qs b = .ok b' → Pre b' v → pp.val = b.size →
    n.val = k.val + qs.length → ls.val.length = k.val →
    (∀ row ∈ qs, ∃ ct, tps[row.tpl]? = some ct ∧ RowShape ct row) →
    (∀ j (hj : j < qs.length) (hi : base.val + k.val + j < ids.val.length),
      (ids.val[base.val + k.val + j]).val.map toU8 = utf8 qs[j].id) →
    (∀ j (hj : j < qs.length) (hi : base.val + k.val + j < effects.val.length),
      (effects.val[base.val + k.val + j]).val =
        effNat ((tps[qs[j].tpl]?.map (·.effect)).getD .permit)) →
    cepa.rd_rows_loop v n ts ids effects base ls pp k ⦃ r => ∃ ls' q, r = .Ok (ls', q) ∧
      q.val = b'.size ⦄
  | [], b, b', ls, pp, k, henc, h, hp, hn, hls, _, _, _ => by
    cases henc
    unfold cepa.rd_rows_loop
    ite_else
    simp only [WP.spec_ok]
    exact ⟨_, _, rfl, hp⟩
  | row :: qs, b, b', ls, pp, k, henc, h, hp, hn, hls, hrows, hI, hE => by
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
    unfold cepa.rd_rows_loop
    ite_then
    apply WP.spec_bind (DecodeComplete.rd_string_complete hb0 (h1.of_ext ((BExt.pushU32 _ _).trans eU)) pp hp)
    rintro r ⟨bs, q, rfl, hbs, hq⟩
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
    obtain ⟨hTe, hKT, -⟩ := hTR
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
    have hnew0 : (alloc.vec.Vec.new Std.U8).length = 0 := rfl
    obtain ⟨xA, hxA, hsA⟩ := of_spec (rd_slot_uid_enc hplat ct.ptest t.ptest hKT.1 pu hpu hbA
      (h1.of_ext eA) q1 (by rw [hq1, size_pushU32]) (alloc.vec.Vec.new Std.U8) (by omega))
    have hcA := rd_slot_uid_ok ct.ptest t.ptest hKT.1 pu hpu hbA
      (h1.of_ext eA) q1 (by rw [hq1, size_pushU32]) (alloc.vec.Vec.new Std.U8) (by omega)
    rw [hxA, WP.spec_ok] at hcA
    obtain ⟨qA, hqA⟩ := hcA
    obtain ⟨xA1, uidsA⟩ := xA
    simp only at hqA
    subst hqA
    obtain ⟨eqA, ⟨xsA, hxsA⟩, hlenA, -⟩ := hsA qA rfl
    rw [hxA]
    simp only [Std.bind_ok, uncurry_apply_pair]
    have hnew : (alloc.vec.Vec.new Std.U8).val = [] := rfl
    simp only [hnew, List.nil_append, List.length_nil, Nat.zero_add] at hxsA hlenA
    have hres : ∃ rs : Std.Usize, (if t.rtest != links.TEST_NONE then
        Std.Result.ok (alloc.vec.Vec.len uidsA) else Std.Result.ok 0#usize) = Std.Result.ok rs := by
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨rs, hrs⟩ := hres
    rw [hrs, Std.bind_ok]
    obtain ⟨xB, hxB, hsB⟩ := of_spec (rd_slot_uid_enc hplat ct.rtest t.rtest hKT.2 ru hru hbB h1 qA
      eqA uidsA (by simp only [alloc.vec.Vec.length] at hlenA ⊢; omega))
    have hcB := rd_slot_uid_ok ct.rtest t.rtest hKT.2 ru hru hbB h1 qA eqA uidsA
      (by simp only [alloc.vec.Vec.length] at hlenA ⊢; omega)
    rw [hxB, WP.spec_ok] at hcB
    obtain ⟨qB, hqB⟩ := hcB
    obtain ⟨xB1, uids1⟩ := xB
    simp only at hqB
    subst hqB
    obtain ⟨eqB, ⟨xsB, hxsB⟩, hlenB, -⟩ := hsB qB rfl
    rw [hxB]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [seg_max_eq, Std.bind_ok]
    have hseg : ¬ (alloc.vec.Vec.len uids1 ≥ 1073741824#usize) := by
      scalar_tac
    simp only [hseg, ↓reduceIte]
    have hk0 : base.val + k.val + 0 < ids.val.length := by omega
    step as ⟨i5, hi5⟩
    step as ⟨vv, hvv⟩
    have hid := hI 0 (by simp) hk0
    simp only [List.getElem_cons_zero, Nat.add_zero] at hid
    have hidj : ∀ (j : Nat) (hj : j < ids.val.length), j = base.val + k.val →
        (ids.val[j]).val.map toU8 = utf8 row.id := by
      intro j hj e; subst e; exact hid
    have hvv' : vv.val.map toU8 = bs.val.map toU8 := by
      rw [hbs, hvv]; exact hidj _ _ (by scalar_tac)
    apply WP.spec_bind (vec_eq_true hvv')
    rintro bq rfl
    simp only [↓reduceIte]
    step as ⟨ef, hef⟩
    have hef' := hE 0 (by simp) (by omega)
    simp only [List.getElem_cons_zero, Nat.add_zero, hct, Option.map_some, Option.getD_some] at hef'
    have hefj : ∀ (j : Nat) (hj : j < effects.val.length), j = base.val + k.val →
        (effects.val[j]).val = effNat ct.effect := by
      intro j hj e; subst e; exact hef'
    have hefe : ef = t.effect := by
      apply UScalar.eq_of_val_eq
      rw [hTe, hef]; exact hefj _ _ (by scalar_tac)
    simp only [hefe, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hl : ls.length < Usize.max := by scalar_tac
    step with alloc.vec.Vec.push_spec ls _ hl as ⟨ls1, hls1⟩
    step as ⟨k1, hk1⟩
    exact rd_rows_loop_ok hplat ets v hv n ts tps hts ids effects base hbn heff qs _ b' ls1 qB k1
      hr h eqB (by scalar_tac) (by simp [hls1, hls]; scalar_tac)
      (fun r hr => hrows r (by simp [hr]))
      (fun j hj hi' => by
        have e : base.val + k1.val + j = base.val + k.val + (j + 1) := by scalar_tac
        have := hI (j + 1) (by simp; omega) (by omega)
        simp only [List.getElem_cons_succ] at this
        have e2 : ids.val[base.val + k1.val + j] = ids.val[base.val + k.val + (j + 1)] := by
          simp only [e]
        rw [e2]; exact this)
      (fun j hj hi' => by
        have e : base.val + k1.val + j = base.val + k.val + (j + 1) := by scalar_tac
        have := hE (j + 1) (by simp; omega) (by omega)
        simp only [List.getElem_cons_succ] at this
        have e2 : effects.val[base.val + k1.val + j] = effects.val[base.val + k.val + (j + 1)] := by
          simp only [e]
        rw [e2]; exact this)

/-! ### The links section -/

theorem spec_and' {α : Type} {m : Std.Result α} {P Q : α → Prop} (h1 : m ⦃ P ⦄) (h2 : m ⦃ Q ⦄) :
    m ⦃ fun x => P x ∧ Q x ⦄ := by
  obtain ⟨x, hx, hp⟩ := of_spec h1
  rw [hx, WP.spec_ok] at h2 ⊢
  exact ⟨hp, h2⟩

theorem foldEx_size {α : Type} {f : α → ByteArray → Except String ByteArray}
    (hf : ∀ a b b', f a b = .ok b' → b.size + 1 ≤ b'.size) :
    ∀ (l : List α) (b b' : ByteArray), foldEx f l b = .ok b' → b.size + l.length ≤ b'.size
  | [], b, b', h => by cases h; simp
  | a :: l, b, b', h => by
    obtain ⟨c, hc, hr⟩ := except_bind_ok h
    have := hf a b c hc
    have := foldEx_size hf l c b' hr
    simp only [List.length_cons]; omega

theorem str_size {b b' : ByteArray} {s : String} (h : (wire% str) b s = .ok b') :
    b.size + 4 ≤ b'.size := by
  obtain ⟨-, rfl⟩ := str_ok h; simp only [size_pushBytes, size_pushU32]; omega

theorem tplF_size (t : PTemplate) (b b' : ByteArray) (h : tplF t b = .ok b') : b.size + 1 ≤ b'.size := by
  unfold tplF at h
  obtain ⟨b0, hb0, h⟩ := except_bind_ok h
  have := str_size hb0
  obtain ⟨pb, hpb, h⟩ := except_bind_ok h
  obtain ⟨bu, hbu, h⟩ := except_bind_ok h
  obtain ⟨-, rfl⟩ := u32_ok hbu
  cases h
  simp only [size_pushBytes, size_pushU32, size_pushU8]; omega

theorem linkF_size (l : PLink) (b b' : ByteArray) (h : linkF l b = .ok b') : b.size + 1 ≤ b'.size := by
  unfold linkF at h
  obtain ⟨b0, hb0, h⟩ := except_bind_ok h
  have := str_size hb0
  have := (linkF_ext (l := l) (b := b) (b' := b') (by
    unfold linkF; rw [hb0]; exact h)).size_le
  obtain ⟨b2, hb2, h3⟩ := except_bind_ok h
  obtain ⟨-, rfl⟩ := u32_ok hb2
  have := (foldEx_ext (fun a b b' h => uidF_ext h) h3).size_le
  simp only [size_pushU32] at this; omega

theorem rd_forbids_ok (hplat : System.Platform.numBits = 64) (ets : EntitySchema)
    {cps : PCompiledPolicySet} {b b' : ByteArray} (h : forbF cps b = .ok b')
    (hsrc : ∀ f, cps.forbids = some f → f.nres = 1 ∧ ProgC ets f)
    {v : alloc.vec.Vec Std.U8} (hpre : Pre b' v) (hv : v.val.length ≤ 2^30) (pos : Std.Usize)
    (hp : pos.val = b.size) :
    cepa.rd_forbids v pos ⟨BitVec.ofNat 8 (kindNat cps.kind)⟩ ⦃ r => ∃ fo q, r = .Ok (fo, q) ⦄ := by
  unfold cepa.rd_forbids
  unfold forbF at h
  cases hk : cps.kind with
  | full =>
    have : ¬ ((⟨BitVec.ofNat 8 (kindNat .full)⟩ : Std.U8) = cepa.KIND_DECISION) :=
      fun e => by have := (kind_byte_decision .full).1 e; cases this
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨_, _, rfl⟩
  | decision =>
    rw [hk] at h
    have : (⟨BitVec.ofNat 8 (kindNat .decision)⟩ : Std.U8) = cepa.KIND_DECISION :=
      (kind_byte_decision .decision).2 rfl
    simp only [this, ↓reduceIte]
    cases hf : cps.forbids with
    | none => rw [hf] at h; cases h
    | some f =>
      rw [hf] at h
      simp only at h
      obtain ⟨hn1, hs⟩ := hsrc f hf
      apply WP.spec_bind (rd_prog_c hplat h hs hpre hv pos hp 1#usize (by rw [hn1]; rfl))
      rintro r ⟨rp, q, rfl, -⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair,
        WP.spec_ok]
      exact ⟨_, _, rfl⟩

theorem map_eq_append_get {α β γ : Type} {l : List α} {f : α → γ} {A B : List β} {g : β → γ}
    (h : l.map f = (A ++ B).map g) (j : Nat) (hj : j < B.length) (hi : A.length + j < l.length) :
    f l[A.length + j] = g B[j] := by
  have := congrArg (·[A.length + j]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at this
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at this
  exact this

theorem progSrc_of_c {ets : EntitySchema} {p : PProg} (h : ProgC ets p) : ProgSrc ets p := by
  obtain ⟨cp, c, hp, has, -⟩ := h
  exact ⟨cp, hp, resolveHints_litKind (assembleProg_litKind has)⟩

/-- **The links section.** `rd_links` returns `Ok` on the bytes `encodeLinks cps` writes, after
    the bytes `X` of the compiled policy set before them, when the policy table `ids`, `effs` ends
    with the rows of `cps` (`hpol`). -/
theorem rd_links_ok (hplat : System.Platform.numBits = 64) (ets : EntitySchema)
    {cps : PCompiledPolicySet} {s : ByteArray} (hs : Wire.encodeLinks cps = .ok s)
    (hT : ∀ ct ∈ cps.templates, TplC ets ct) (hne : cps.templates ≠ [])
    (hrows : ∀ row ∈ cps.links, ∃ ct, cps.templates[row.tpl]? = some ct ∧ RowShape ct row)
    (hsrcF : ∀ f, cps.forbids = some f → f.nres = 1 ∧ ProgC ets f)
    {X : ByteArray} {v : alloc.vec.Vec Std.U8} (hpre : Pre (X ++ s) v)
    (hv : v.val.length ≤ 2^30)
    (o n : Std.Usize) (ho : o.val = X.size) (hn : n.val = s.size)
    (ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (effs : alloc.vec.Vec Std.U8)
    (heffs : effs.val.length = ids.val.length)
    (pre : List (PolicyID × Effect))
    (hids : ids.val.map (fun x => x.val.map toU8) = (pre ++ cps.links.map fun l =>
      (l.id, (cps.templates[l.tpl]?.map (·.effect)).getD .permit)).map (fun x => utf8 x.1))
    (heffv : effs.val.map (fun x => x.val) = (pre ++ cps.links.map fun l =>
      (l.id, (cps.templates[l.tpl]?.map (·.effect)).getD .permit)).map (fun x => effNat x.2)) :
    cepa.rd_links v o n ⟨BitVec.ofNat 8 (kindNat cps.kind)⟩ ids effs ⦃ r => ∃ lk, r = .Ok lk ⦄ := by
  obtain ⟨hdg, b1, b2, b3, b4, hb1, hb2, hb3, hb4, hb5⟩ := encodeLinks_ok hs
  rw [empty_pushBytes] at hb1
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
  have hvlen : (X ++ s).size ≤ v.val.length := hsl
  have hT2 := foldEx_size tplF_size _ _ _ a2
  have hL4 := foldEx_size linkF_size _ _ _ a4
  have he3 := e3.size_le
  have he5 := e5.size_le
  unfold cepa.rd_links
  have hLn : cepa.HASH_LEN.val = 32 := by unfold cepa.HASH_LEN; rfl
  ite_else
  simp only [with_capacity_eq_new]
  step with push_bytes_spec (alloc.vec.Vec.new Std.U8) v o cepa.HASH_LEN
    (by simp only [alloc.vec.Vec.length] at hsl ⊢; rw [hXs] at hsl; omega)
    (by have : (alloc.vec.Vec.new Std.U8).length = 0 := rfl
        rw [this, hLn]; scalar_tac) as ⟨dg, hdgv⟩
  step as ⟨i, hi⟩
  have hi' : i.val = (X ++ cps.linksDigest).size := by
    rw [hi, ho, hLn, ByteArray.size_append, hd32]
  rw [hb1'] at e2 a2 hT2
  apply WP.spec_bind (DecodeComplete.rd_count_complete (hpre.of_ext e2) i hi' (by
    rw [UInt32.toNat_ofNat_of_lt' hl1]
    simp only [ByteArray.size_append, size_pushU32] at hT2 he3 ⊢
    simp only [alloc.vec.Vec.length]; omega))
  rintro r ⟨nt, p, rfl, hnt, hp⟩
  rsimp
  have hnt' : nt.val = cps.templates.length := by rw [hnt]; exact UInt32.toNat_ofNat_of_lt' hl1
  have hnt0 : ¬ nt = 0#usize := by
    intro e; have := congrArg UScalar.val e
    rw [hnt'] at this; exact hne (List.eq_nil_of_length_eq_zero this)
  simp only [hnt0, ↓reduceIte]
  apply WP.spec_bind (spec_and' (rd_templates_loop_enc hplat ets v nt cps.templates _ (X ++ b2)
    (alloc.vec.Vec.new _) p 0#usize a2 (hpre.of_ext e3)
    (by rw [hp]; simp [size_pushU32, ByteArray.size_append])
    (by have h0 : (0#usize : Std.Usize).val = 0 := rfl; omega)
    (by simp) (fun ct hct => ⟨(hT ct hct).1, progSrc_of_c (hT ct hct).2.1⟩))
    (rd_templates_loop_ok hplat ets v hv nt cps.templates _ (X ++ b2)
    (alloc.vec.Vec.new _) p 0#usize a2 (hpre.of_ext e3)
    (by rw [hp]; simp [size_pushU32, ByteArray.size_append])
    (by have h0 : (0#usize : Std.Usize).val = 0 := rfl; omega)
    (by simp) hT))
  rintro r ⟨hS, ts, p1, rfl, hp1⟩
  obtain ⟨-, newT, hts, hFT⟩ := hS ts p1 rfl
  simp only [alloc.vec.Vec.new] at hts
  rsimp
  rw [hb3'] at e4 a4 hL4
  apply WP.spec_bind (DecodeComplete.rd_count_complete (hpre.of_ext e4) p1 hp1 (by
    rw [UInt32.toNat_ofNat_of_lt' hl3]
    simp only [ByteArray.size_append, size_pushU32] at hL4 he5 ⊢
    simp only [alloc.vec.Vec.length]; omega))
  rintro r ⟨nl, p2, rfl, hnl, hp2⟩
  rsimp
  have hnl' : nl.val = cps.links.length := by rw [hnl]; exact UInt32.toNat_ofNat_of_lt' hl3
  have hidl : ids.val.length = pre.length + cps.links.length := by
    have := congrArg List.length hids; simpa using this
  have hnle : ¬ nl > alloc.vec.Vec.len ids := by
    have h2 : (alloc.vec.Vec.len ids).val = ids.val.length := by simp
    intro hgt
    have h3 : (alloc.vec.Vec.len ids).val < nl.val := hgt
    omega
  simp only [hnle, ↓reduceIte]
  unfold cepa.rd_rows
  step as ⟨base, hbase⟩
  have hbv : base.val = pre.length := by
    have h2 : (alloc.vec.Vec.len ids).val = ids.val.length := by simp
    omega
  have hbase' : base.val + nl.val ≤ ids.val.length := by omega
  have hFT' : List.Forall₂ (TplR ets) cps.templates ts.val := by rw [hts]; exact hFT
  apply WP.spec_bind (rd_rows_loop_ok hplat ets v hv nl ts cps.templates hFT' ids effs base
    hbase' heffs cps.links _ (X ++ b4)
    (alloc.vec.Vec.new _) p2 0#usize
    a4 (hpre.of_ext e5) (by rw [hp2]; simp [size_pushU32, ByteArray.size_append])
    (by have h0 : (0#usize : Std.Usize).val = 0 := rfl; omega) (by simp) hrows
    (fun j hj hi => by
      have h0 : (0#usize : Std.Usize).val = 0 := rfl
      have e : base.val + (0#usize : Std.Usize).val + j = pre.length + j := by omega
      have e2 : ids.val[base.val + (0#usize : Std.Usize).val + j] = ids.val[pre.length + j] := by
        simp only [e]
      rw [e2]
      have := map_eq_append_get hids j (by simpa using hj) (by omega)
      simpa using this)
    (fun j hj hi => by
      have h0 : (0#usize : Std.Usize).val = 0 := rfl
      have e : base.val + (0#usize : Std.Usize).val + j = pre.length + j := by omega
      have e2 : effs.val[base.val + (0#usize : Std.Usize).val + j] = effs.val[pre.length + j] := by
        simp only [e]
      rw [e2]
      have := map_eq_append_get heffv j (by simpa using hj) (by omega)
      simpa using this))
  rintro r ⟨ls, p3, rfl, hp3⟩
  rsimp
  apply WP.spec_bind (spec_and' (rd_forbids_enc hplat ets a5
    (fun f hf => ⟨(hsrcF f hf).1, progSrc_of_c (hsrcF f hf).2⟩) hpre p3 hp3)
    (rd_forbids_ok hplat ets a5 hsrcF hpre hv p3 hp3))
  rintro r ⟨hS4, fo, p4, rfl⟩
  obtain ⟨hp4, -⟩ := hS4 fo p4 rfl
  rsimp
  step as ⟨i2, hi2⟩
  have hp4e : ¬ (p4 != i2) = true := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not]
    apply UScalar.eq_of_val_eq; rw [hp4, hi2, ho, hn, hXs]
  simp only [hp4e, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  exact ⟨_, rfl⟩

/-! ### The compiled policy set with templates -/

theorem incr_append : ∀ (last : Nat) (l : List (UInt32 × ByteArray)) (x : UInt32 × ByteArray),
    ArtifactComplete.Incr last l → last < x.1.toNat → (∀ y ∈ l, y.1.toNat < x.1.toNat) →
    ArtifactComplete.Incr last (l ++ [x])
  | _, [], _, _, h, _ => ⟨h, trivial⟩
  | last, y :: l, x, hi, hx, hl => by
    refine ⟨hi.1, incr_append _ l x hi.2 (hl y (by simp)) (fun z hz => hl z (by simp [hz]))⟩

theorem templates_tplC {inp : TInput} {schema : Schema} {kind : Kind} {tps : List PTemplate}
    {cps : PCompiledPolicySet} (hcps : compileSetT inp schema kind .dispatch = .ok cps)
    (hF1 : List.Forall₂ (fun x ct => compileTemplate x.1 x.2 schema kind .dispatch = .ok ct)
      inp.templates tps) :
    ∀ ct ∈ tps, TplC schema.ets ct := by
  intro ct hct
  obtain ⟨x, hx, hcomp⟩ := Proof.forall₂_mem_right hF1 hct
  obtain ⟨cpT, hcpT, hbp⟩ := compileTemplate_blockCode hcomp
  refine ⟨by rw [hcpT]; rfl, ?_, ?_⟩
  · cases kind with
    | full =>
      obtain ⟨m, hm, has⟩ := hbp
      exact ⟨cpT, _, by rw [hcpT]; rfl, has, HDischarge.templateBlock_heights hm has⟩
    | decision =>
      obtain ⟨m, hm, has⟩ := hbp
      exact ⟨cpT, _, by rw [hcpT]; rfl, has, HDischarge.templateDecisionBlock_heights hm has⟩
  · obtain ⟨-, ps, rs, htp, htr, hp, hr, -⟩ := Proof.compileTemplate_inv hcomp
    have := Proof.compileSetT_hasSlot hcps x hx
    obtain ⟨id, ⟨e, ⟨ps'⟩, a, ⟨rs'⟩, cd⟩⟩ := x
    simp only [PrincipalScopeTemplate.principalScope.injEq,
      ResourceScopeTemplate.resourceScope.injEq] at htp htr
    subst htp htr
    simp only [hasSlot, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    rw [hp, hr]
    exact this

set_option maxHeartbeats 1000000 in
/-- **`decode_policy_set` returns `Ok` on the bytes of `compilePolicySetEncodedT`.** Hypothesis:
    the sections of `md` have strictly increasing ids (`hord`). The bound of `2^30` bytes that the
    decoder checks is given by `encodePolicySet` (`length_le_of_encodePolicySet`). -/
theorem decode_policy_set_complete_t (hplat : System.Platform.numBits = 64) {schema : Schema}
    {inp : TInput} {kind : Kind} {md : Wire.Metadata} {ld bytes : ByteArray}
    (h : Cedarc.compilePolicySetEncodedT inp schema kind md ld = .ok bytes)
    (hord : ArtifactComplete.Incr 0 md.sections)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList) :
    cepa.decode_policy_set v ⦃ r => ∃ kps, r = .Ok kps ⦄ := by
  unfold Cedarc.compilePolicySetEncodedT at h
  have hvb : v.val.length ≤ 2^30 := by
    obtain ⟨_, -, he⟩ := except_bind_ok h
    exact ArtifactComplete.length_le_of_encodePolicySet he v hv
  obtain ⟨cps0, hcps0, h⟩ := except_bind_ok h
  obtain ⟨c, hc, -, ⟨lps, hlps⟩, hlv, hcases⟩ := Proof.compileSetT_inv hcps0
  obtain ⟨hk, hpol, -⟩ := Proof.compilePolicySet_inv hc
  rcases hcases with ⟨ht, hceq⟩ | ⟨hne, tps, rows, fb, hF1, hF2, hfb, hcpsEq⟩
  · rw [hceq] at h hcps0
    have hte : c.templates.isEmpty = true := by
      rw [Proof.compilePolicySet_templates hc]; rfl
    simp only [hte, ↓reduceIte] at h
    have h' : Cedarc.compilePolicySetEncoded inp.statics schema kind md = .ok bytes := by
      unfold Cedarc.compilePolicySetEncoded; rw [hc]; exact h
    exact ArtifactComplete.decode_policy_set_complete hplat h' hord v hv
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
  have hT : ∀ ct ∈ cps.templates, TplC schema.ets ct := by
    rw [htc]; exact templates_tplC hcps0 hF1
  have hsrcT : ∀ ct ∈ cps.templates, ct.prog.nres = 1 ∧ ProgSrc schema.ets ct.prog :=
    fun ct hct => ⟨(hT ct hct).1, progSrc_of_c (hT ct hct).2.1⟩
  have hrows : ∀ row ∈ cps.links, ∃ ct, cps.templates[row.tpl]? = some ct ∧ RowShape ct row := by
    intro row hrow
    rw [hlinks] at hrow
    rw [htc]
    obtain ⟨l, -, hlrow⟩ := Proof.forall₂_mem_right hF2 hrow
    exact rowShape_of hF1 hlrow
  have hsrcF : ∀ f, cps.forbids = some f → f.nres = 1 ∧ ProgC schema.ets f := by
    intro f hf
    have hf' : fb = some f := by rw [← hf, hcps, hcpsEq]
    cases kind with
    | full => simp only at hfb; rw [hfb] at hf'; cases hf'
    | decision =>
      obtain ⟨ms, f', hty, hf'', rfl⟩ := hfb
      cases hf'
      unfold forbidsProg at hf''
      obtain ⟨cpF, hasF, -, hFeq⟩ := Proof.compileProg_inv hf''
      rw [hFeq]
      exact ⟨rfl, cpF, _, rfl, hasF, HDischarge.forbidsProg_heights hty hasF⟩
  have hsrcF' : ∀ f, cps.forbids = some f → f.nres = 1 ∧ ProgSrc schema.ets f :=
    fun f hf => ⟨(hsrcF f hf).1, progSrc_of_c (hsrcF f hf).2⟩
  have hcrit' : ∀ x ∈ md.sections ++ [(Wire.sectionLinks, s)],
      x.1 < Wire.sectionCritical ∨ x.1 = Wire.sectionLinks := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact .inl (hcrit x hx)
    · simp at hx; exact .inr (by rw [hx])
  have hord' : ArtifactComplete.Incr 0 (md.sections ++ [(Wire.sectionLinks, s)]) := by
    refine incr_append 0 _ _ hord (by show 0 < Wire.sectionLinks.toNat; decide) (fun y hy => ?_)
    have := hcrit y hy
    have h1 : y.1.toNat < Wire.sectionCritical.toNat := this
    have h2 : Wire.sectionCritical.toNat = 2147483648 := by decide
    have h3 : (Wire.sectionLinks, s).1.toNat = 2147483649 := by
      show Wire.sectionLinks.toNat = 2147483649; decide
    omega
  have eB : BExt b0 bytes :=
    (BExt.pushU32 _ _).trans ((foldEx_ext pairF_ext hb2).trans ((BExt.pushU8 _ _).trans
      ((BExt.pushU32 _ _).trans (encodeProgram_ext hb3'))))
  exact ArtifactComplete.decode_gen_complete_l hplat (md := md)
    (secs := md.sections ++ [(Wire.sectionLinks, s)])
    (hdr := cps.policies) (kind := kind) (cp := resolveHints schema.ets cp)
    (nres := nresOf inp.statics kind) (nl := cps.links.length) hmd hcrit' hord' hl1 hb2 hlk
    (JmpActAsm.sortOK_of_assembled hasm) (ArtifactComplete.pathOK_heights hpath) hb3' hnres
    hnlen v hv hvb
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
        unfold cepa.rd_links_at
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
        have hpre' : cps.policies = c.policies ++ cps.links.map fun l =>
            (l.id, (cps.templates[l.tpl]?.map (·.effect)).getD .permit) := by
          rw [hpolc, hlinks, htc]
        rw [hpre'] at hids heffs
        have hA := rd_links_enc hplat schema.ets hs hsrcT hrows hsrcF' hX hpre o n ho hn ids effs heffl
        have hB := rd_links_ok hplat schema.ets hs hT (by rw [htc]; exact htps) hrows hsrcF hpre
          hvb o n ho hn ids effs heffl c.policies hids heffs
        apply WP.spec_mono (spec_and' hA hB)
        rintro r ⟨hA', lk, rfl⟩
        exact ⟨lk, rfl, (hA' lk rfl).2⟩)

end CedarxProofs.LinksComplete
