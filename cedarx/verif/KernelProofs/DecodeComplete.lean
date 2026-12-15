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
import KernelProofs.DecodeInstr
import KernelProofs.DecodeLits

/-!
# The readers return `Ok` on the encoder's bytes

The statements of `DecodeInstr.lean` are of the form "if the reader returns `Ok x`, then ...".
Here each reader is stated as "the reader returns `Ok x` and ...", on the bytes that the encoder
writes (`Pre X v`: the bytes of `X` are a prefix of the input).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec

namespace KernelProofs.DecodeComplete

open KernelProofs KernelProofs.DecodeInstr
open KernelProofs.DecodeLits (litBytes readU8_split readU32_split bytesAt_split toBytes_toList)

theorem rd_count_complete {b : ByteArray} {x : UInt32} {v : alloc.vec.Vec Std.U8}
    (h : Pre (pushU32 b x) v) (pos : Std.Usize) (hp : pos.val = b.size)
    (hx : x.toNat + (b.size + 4) ≤ v.length) :
    decode.rd_count v pos ⦃ r => ∃ n q, r = .Ok (n, q) ∧ n.val = x.toNat ∧ q.val = b.size + 4 ⦄ := by
  unfold decode.rd_count
  apply WP.spec_bind (rd_word_enc h pos hp)
  rintro r ⟨y, q, rfl, hy, hq⟩
  have hl := h.size_le
  rw [size_pushU32] at hl
  rsimp
  have hyv : y.val = x.toNat := toU32_val hy
  step*

theorem rd_str_complete {b b' : ByteArray} {s : String} (hs : (wire% str) b s = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size) :
    decode.rd_str v pos ⦃ r => ∃ o n q, r = .Ok (o, n, q) ∧
      o.val = b.size + 4 ∧ n.val = s.toUTF8.size ∧ q.val = b'.size ∧
      ((v.val.drop o.val).take n.val).map toU8 = utf8 s ∧ o.val + n.val ≤ v.length ⦄ := by
  obtain ⟨hsz, rfl⟩ := str_ok hs
  have hl := h.size_le
  simp only [size_pushBytes, size_pushU32] at hl
  have hb := h.bytes_append
  simp only [pushBytes] at h hb
  unfold decode.rd_str
  apply WP.spec_bind (rd_word_enc h.of_append pos hp)
  rintro r ⟨y, q, rfl, hy, hq⟩
  rsimp
  have hyv : y.val = s.toUTF8.size := by
    have : (toU32 y).toNat = s.toUTF8.size.toUInt32.toNat := by rw [hy]
    rw [toU32_toNat] at this; rw [this]; exact UInt32.toNat_ofNat_of_lt' hsz
  have hn : (UScalar.cast UScalarTy.Usize y : Std.Usize).val = s.toUTF8.size := by
    rw [U32.cast_Usize_val_eq, hyv]
  step as ⟨n1, hn1⟩
  step as ⟨i1, hi1, hi1'⟩
  have hn1v : n1.val = s.toUTF8.size := by rw [hn1, hn]
  ite_else
  have hbytes : ((v.val.drop q.val).take n1.val).map toU8 = utf8 s := by
    rw [hn1v, hq, ← size_pushU32 b s.toUTF8.size.toUInt32]; exact hb
  apply WP.spec_bind (utf8_ok_enc v q n1 s hbytes (by scalar_tac))
  intro b1 hb1
  subst hb1
  simp only [↓reduceIte]
  step as ⟨i2, hi2⟩
  refine ⟨_, _, _, rfl, hq, hn1v, ?_, hbytes, by scalar_tac⟩
  simp only [size_pushBytes, size_pushU32]
  scalar_tac

theorem rd_string_complete {b b' : ByteArray} {s : String} (hs : (wire% str) b s = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size) :
    decode.rd_string v pos ⦃ r => ∃ bs q, r = .Ok (bs, q) ∧
      bs.val.map toU8 = utf8 s ∧ q.val = b'.size ⦄ := by
  unfold decode.rd_string
  simp only [with_capacity_eq_new]
  apply WP.spec_bind (rd_str_complete hs h pos hp)
  rintro r ⟨o, n, q, rfl, ho, hn, hq, hby, hle⟩
  rsimp
  step*

theorem rd_pattern_loop_complete (v : alloc.vec.Vec Std.U8) : ∀ (p : Pattern) (b b' : ByteArray)
    (acc : alloc.vec.Vec prog.PatElem) (pp i k : Std.Usize), patL b p = .ok b' → Pre b' v →
    pp.val = b.size → k.val = i.val + p.length → acc.length = i.val →
    decode.rd_pattern_loop v k acc pp i ⦃ r => ∃ pat q, r = .Ok (pat, q) ∧
      pat.val = acc.val ++ p.map Like.ofPE ∧ q.val = b'.size ⦄
  | [], b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    cases henc
    unfold decode.rd_pattern_loop
    ite_else
    simp only [WP.spec_ok]
    exact ⟨_, _, rfl, by simp, hp⟩
  | .star :: p, b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    have h1 : Pre (pushU8 b 0) v := h.of_ext (patL_ext (p := p) henc)
    unfold decode.rd_pattern_loop
    simp at hk
    ite_then
    apply WP.spec_bind (rd_byte_enc h1 pp hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    have hyv := toU8_val hy; simp at hyv
    rsimp
    ite_then
    have hl : acc.length < Usize.max := by scalar_tac
    step with alloc.vec.Vec.push_spec acc _ hl as ⟨acc1, hacc1⟩
    step as ⟨i1, hi1⟩
    apply spec_mono (rd_pattern_loop_complete v p (pushU8 b 0) b' acc1 q i1 k henc h
      (by rw [size_pushU8]; exact hq) (by scalar_tac)
      (by have : acc1.length = acc.length + 1 := by simp [alloc.vec.Vec.length, hacc1]
          scalar_tac))
    rintro r ⟨pat, q', rfl, e1, e2⟩
    refine ⟨pat, q', rfl, ?_, e2⟩
    rw [e1, hacc1]; simp [Like.ofPE]
  | .justChar c :: p, b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    obtain ⟨hlt, rfl⟩ := u32_ok hb1
    have h2 : Pre (pushU32 (pushU8 b 1) c.val.toNat.toUInt32) v := h.of_ext (patL_ext hr)
    have h1 : Pre (pushU8 b 1) v := h2.of_ext (BExt.pushU32 _ _)
    unfold decode.rd_pattern_loop
    simp at hk
    ite_then
    apply WP.spec_bind (rd_byte_enc h1 pp hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    have hyv := toU8_val hy; simp at hyv
    rsimp
    ite_else
    ite_then
    apply WP.spec_bind (rd_word_enc h2 q (by rw [size_pushU8]; exact hq))
    rintro r ⟨cw, q2, rfl, hcw, hq2⟩
    rsimp
    have hcw' : cw = ⟨c.val.toBitVec⟩ := by
      have hc : toU32 cw = c.val := by rw [hcw]; exact UInt32.ofNat_toNat
      rcases cw with ⟨cb⟩
      simp only [toU32] at hc
      rw [← hc]
    apply WP.spec_bind (hcw' ▸ is_scalar_char c)
    intro sc hsc
    subst hsc
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hl : acc.length < Usize.max := by scalar_tac
    step with alloc.vec.Vec.push_spec acc _ hl as ⟨acc1, hacc1⟩
    step as ⟨i1, hi1⟩
    apply spec_mono (rd_pattern_loop_complete v p _ b' acc1 q2 i1 k hr h
      (by rw [hq2, size_pushU32]) (by scalar_tac)
      (by have : acc1.length = acc.length + 1 := by simp [alloc.vec.Vec.length, hacc1]
          scalar_tac))
    rintro r ⟨pat, q', rfl, e1, e2⟩
    refine ⟨pat, q', rfl, ?_, e2⟩
    rw [e1, hacc1]
    simp [Like.ofPE, hcw']

theorem strsL_size : ∀ {b b' : ByteArray} {ss : List String}, strsL b ss = .ok b' →
    b.size + ss.length ≤ b'.size
  | b, b', [], h => by cases h; simp
  | b, b', s :: ss, h => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok h
    obtain ⟨hlt, rfl⟩ := str_ok hb1
    have := strsL_size hr
    simp only [size_pushBytes, size_pushU32, List.length_cons] at this ⊢
    omega

theorem rd_strings_loop_complete (v : alloc.vec.Vec Std.U8) : ∀ (ss : List String) (b b' : ByteArray)
    (acc : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (pp i k : Std.Usize), strsL b ss = .ok b' →
    Pre b' v → pp.val = b.size → k.val = i.val + ss.length → acc.length = i.val →
    decode.rd_strings_loop v k acc pp i ⦃ r => ∃ ch q, r = .Ok (ch, q) ∧
      ch.val.map (fun x => x.val.map toU8) = acc.val.map (fun x => x.val.map toU8) ++ ss.map utf8 ∧
      q.val = b'.size ⦄
  | [], b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    cases henc
    unfold decode.rd_strings_loop
    ite_else
    simp only [WP.spec_ok]
    exact ⟨_, _, rfl, by simp, hp⟩
  | s :: ss, b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    have h1 : Pre b1 v := h.of_ext (strsL_ext hr)
    simp at hk
    unfold decode.rd_strings_loop
    ite_then
    apply WP.spec_bind (rd_string_complete hb1 h1 pp hp)
    rintro r ⟨bs, q, rfl, hbs, hq⟩
    rsimp
    have hl : acc.length < Usize.max := by scalar_tac
    step with alloc.vec.Vec.push_spec acc _ hl as ⟨acc1, hacc1⟩
    step as ⟨i1, hi1⟩
    apply spec_mono (rd_strings_loop_complete v ss b1 b' acc1 q i1 k hr h hq (by scalar_tac)
      (by have : acc1.length = acc.length + 1 := by simp [alloc.vec.Vec.length, hacc1]
          scalar_tac))
    rintro r ⟨ch, q', rfl, e1, e2⟩
    refine ⟨ch, q', rfl, ?_, e2⟩
    rw [e1, hacc1]; simp [hbs]

theorem rd_chain_complete {b b' : ByteArray} {ss : List String} (hne : ss ≠ [])
    (henc : (wire% strs) b ss = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size) :
    decode.rd_chain v pos ⦃ r => ∃ ch q, r = .Ok (ch, q) ∧
      ch.val.map (fun x => x.val.map toU8) = ss.map utf8 ∧ q.val = b'.size ⦄ := by
  rw [strs_eq] at henc
  obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
  obtain ⟨hlt, rfl⟩ := u32_ok hb1
  unfold decode.rd_chain
  have hsz := strsL_size hr
  have hle := h.size_le
  simp only [size_pushU32] at hsz hle
  have hlen : ss.length.toUInt32.toNat = ss.length := UInt32.toNat_ofNat_of_lt' hlt
  apply WP.spec_bind (rd_count_complete (h.of_ext (strsL_ext hr)) pos hp (by rw [hlen]; omega))
  rintro r ⟨k, q, rfl, hk, hq⟩
  rsimp
  rw [hlen] at hk
  split
  · rename_i h0
    have : ss.length = 0 := by rw [← hk, h0]; rfl
    exact absurd (List.length_eq_zero_iff.1 this) hne
  · unfold decode.rd_strings
    apply spec_mono (rd_strings_loop_complete v ss _ b' _ q 0#usize k hr h (by rw [hq, size_pushU32])
      (by simp only [hk]; simp) (by simp [alloc.vec.Vec.length]))
    rintro r ⟨ch, q', rfl, e1, e2⟩
    exact ⟨ch, q', rfl, by simpa using e1, e2⟩

theorem rd_ref_complete {b : ByteArray} {t : UInt8} {x : UInt32} {v : alloc.vec.Vec Std.U8}
    (h : Pre (pushU32 (pushU8 b t) x) v) (pos : Std.Usize) (hp : pos.val = b.size)
    (tags : alloc.vec.Vec Std.U8) (htag : ∃ t', tags.val[x.toNat]? = some t' ∧ toU8 t' = t)
    (hnt : t ≠ 255) :
    decode.rd_ref v pos tags ⦃ r => ∃ op q, r = .Ok (op, q) ∧ q.val = b.size + 5 ∧
      ∃ t' a, op = .PushRef t' a ∧ toU8 t' = t ∧ toU32 a = ((2 : UInt32) <<< 30) ||| x ⦄ := by
  unfold decode.rd_ref
  apply WP.spec_bind (rd_byte_enc (h.of_ext (BExt.pushU32 _ _)) pos hp)
  rintro r ⟨y, q, rfl, hy, hq⟩
  rsimp
  apply WP.spec_bind (rd_word_enc h q (by rw [hq, size_pushU8]))
  rintro r ⟨off, q2, rfl, hoff, hq2⟩
  rsimp
  have h30 : mem.SEG_SHIFT.val = 30 := by simp [mem.SEG_SHIFT]
  have h2 : mem.SEG_LITS.val = 2 := by simp [mem.SEG_LITS]
  obtain ⟨t', ht', htt⟩ := htag
  have hlt' := (List.getElem?_eq_some_iff.1 ht').1
  have hyv : y.val = t.toNat := toU8_val hy
  have hxo : (UScalar.cast UScalarTy.Usize off : Std.Usize).val = x.toNat := by
    rw [U32.cast_Usize_val_eq, toU32_val hoff]
  have hNT : decode.NO_TAG.val = 255 := by simp [decode.NO_TAG]
  step*
  · exfalso
    rename_i hne
    have : o.val = x.toNat := by rw [o_post, hxo]
    have e : tags.val[o.val]'(by scalar_tac) = t' := by
      have h5 : tags.val[o.val]? = some t' := by rw [this]; exact ht'
      exact (List.getElem?_eq_some_iff.1 h5).2
    have hi1 : i1 = t' := by rw [i1_post]; simpa using e
    have : i1 = y := by
      apply (UScalar.eq_equiv _ _).mpr
      rw [hi1, toU8_val htt, hyv]
    simp [this] at hne
  · refine ⟨_, _, rfl, by rw [hq2, size_pushU8], _, _, rfl, hy, ?_⟩
    have hi2 : toU32 i2 = (2 : UInt32) <<< 30 := by
      apply UInt32.toNat_inj.1
      have : i2.val = 2 ^ 31 := by rw [i2_post]; norm_num
      rw [toU32_toNat, this]
      decide
    apply UInt32.toBitVec_inj.mp
    subst hoff
    have e := i3_post1
    simp only [toU32, UInt32.toBitVec_or]
    have h2' : i2.bv = ((2 : UInt32) <<< 30).toBitVec := by
      have := hi2; simp only [toU32] at this; exact congrArg UInt32.toBitVec this
    exact e.trans (congrArg (fun z => z ||| off.bv) h2')

theorem patL_size : ∀ {b b' : ByteArray} {p : Pattern}, patL b p = .ok b' → b.size + p.length ≤ b'.size
  | b, b', [], h => by cases h; simp
  | b, b', .star :: p, h => by
    have := patL_size (b := pushU8 b 0) h
    simp only [size_pushU8, List.length_cons] at this ⊢
    omega
  | b, b', .justChar c :: p, h => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok h
    obtain ⟨hlt, rfl⟩ := u32_ok hb1
    have := patL_size hr
    simp only [size_pushU8, size_pushU32, List.length_cons] at this ⊢
    omega

theorem var_complete (vv : Var) (p : Std.Usize) (c : Std.U8)
    (hc : c.val = ((wire% varCode) vv).toNat) :
    decode.var p c ⦃ r => ∃ x, r = .Ok x ∧ toVar x = vv ⦄ := by
  revert hc; wire_delta varCode
  cases vv <;> intro hc <;> simp at hc <;> have := u8_mk hc <;> subst this <;>
    simp (config := {decide := true}) [decode.var, toVar]

theorem cedar_error_complete (e : Cedar.Spec.Error) (he : isAstError e) (p : Std.Usize) (c : Std.U8)
    (hc : c.val = ((wire% errCode) e).toNat) :
    decode.cedar_error p c ⦃ r => ∃ x, r = .Ok x ∧ toCedarError x = e ⦄ := by
  revert hc; wire_delta errCode
  cases e
  case cstError => simp [isAstError] at he
  all_goals intro hc; simp at hc; have := u8_mk hc; subst this
  all_goals simp (config := {decide := true}) [decode.cedar_error, toCedarError]

/-! ### One instruction -/

/-- The tag of the literal arena at the offset of the literal that `pushStr`, `pushUid` and
    `pushIp` name is that of the instruction (`scan_lits`'s `tags`). -/
def TagOk (refs : Array Ref) (tags : alloc.vec.Vec Std.U8) : Instr → Prop
  | .pushStr l => ∃ t', tags.val[(refs[l]!).toNat]? = some t' ∧ toU8 t' = TAG_STR
  | .pushUid l => ∃ t', tags.val[(refs[l]!).toNat]? = some t' ∧ toU8 t' = TAG_UID
  | .pushIp l => ∃ t', tags.val[(refs[l]!).toNat]? = some t' ∧ toU8 t' = TAG_IP
  | _ => True

set_option hygiene false in
/-- An instruction without operands. -/
macro "noargc" n:num "," c:term : tactic => `(tactic| (
  simp only [toPInstr, Wire.encodeInstr, Except.ok.injEq] at henc
  subst henc
  open_op h, $n
  simp only [WP.spec_ok]
  exact ⟨_, _, rfl, by rw [hq, size_pushU8], (by trivial), fun _ _ _ => $c⟩))

set_option hygiene false in
/-- An instruction with one `u32` operand. -/
macro "u32argc" n:num "," c:term : tactic => `(tactic| (
  simp only [toPInstr, Wire.encodeInstr] at henc
  obtain ⟨hlt, rfl⟩ := u32_ok henc
  open_op (h.of_ext (BExt.pushU32 _ _)), $n
  apply WP.spec_bind (rd_word_enc h q (by rw [hq, size_pushU8]))
  rintro r ⟨y2, q2, rfl, hy2, hq2⟩
  rsimp
  refine ⟨_, _, rfl, by rw [hq2, size_pushU32, size_pushU8], (by trivial), fun _ _ _ => ?_⟩
  rw [← (toU32_val hy2).trans (UInt32.toNat_ofNat_of_lt' hlt)]; exact $c y2))

set_option maxHeartbeats 0 in
/-- `decode_instr` on an instruction other than `mkRecord` and `jmpAct`, whose literal
    references have the tags of the instruction: it returns `Ok`, the arena is unchanged. -/
theorem decode_instr_core_complete (refs : Array Ref) (i : Instr) (href : RefOk refs i)
    (htag : TagOk refs tags i)
    (hnj : ∀ vv tbl d, i ≠ .jmpAct vv tbl d) (hmk : ∀ ks, i ≠ .mkRecord ks)
    {b b' : ByteArray} (henc : Wire.encodeInstr b (toPInstr refs i) = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size)
    (lits : alloc.vec.Vec Std.U8) :
    decode.decode_instr v pos tags lits ⦃ r lits1 => ∃ op q, r = .Ok (op, q) ∧
      q.val = b'.size ∧ lits1 = lits ∧
      ∀ li : alloc.vec.Vec Std.U8, lits1.val <+: li.val → li.length ≤ 2^30 →
        OpRel li (litAddrs refs) i op ⦄ := by
  unfold decode.decode_instr
  cases i with
  | jmpAct vv tbl d => exact absurd rfl (hnj vv tbl d)
  | not => noargc 8, .not
  | neg => noargc 9, .neg
  | isEmpty => noargc 10, .isEmpty
  | ret => noargc 7, .ret
  | eq => noargc 13, .eq
  | less => noargc 14, .less
  | lessEq => noargc 15, .lessEq
  | add => noargc 16, .add
  | sub => noargc 17, .sub
  | mul => noargc 18, .mul
  | mem => noargc 19, .mem
  | contains => noargc 20, .contains
  | containsAll => noargc 21, .containsAll
  | containsAny => noargc 22, .containsAny
  | hasTag => noargc 23, .hasTag
  | getTag => noargc 24, .getTag
  | ext e =>
    cases e with
    | offset => noargc 30, .offset
    | durationSince => noargc 31, .durationSince
    | decimalLt => noargc 32, .decimalLt
    | decimalLe => noargc 33, .decimalLe
    | decimalGt => noargc 34, .decimalGt
    | decimalGe => noargc 35, .decimalGe
    | toMilliseconds => noargc 58, .toMilliseconds
    | toSeconds => noargc 36, .toSeconds
    | toMinutes => noargc 37, .toMinutes
    | toHours => noargc 38, .toHours
    | toDays => noargc 39, .toDays
    | toTime => noargc 40, .toTime
    | toDate => noargc 41, .toDate
    | isIpv4 => noargc 42, .isIpv4
    | isIpv6 => noargc 43, .isIpv6
    | isLoopback => noargc 44, .isLoopback
    | isMulticast => noargc 45, .isMulticast
    | isInRange n => u32argc 46, .isInRange
  | pushBool bb =>
    simp only [toPInstr, Wire.encodeInstr, Except.ok.injEq] at henc
    subst henc
    open_op (h.of_ext (BExt.pushU8 _ _)), 0
    apply WP.spec_bind (rd_byte_enc h q (by rw [hq, size_pushU8]))
    rintro r ⟨y2, q2, rfl, hy2, hq2⟩
    rsimp
    have hyb := toU8_val hy2
    have hle : ¬ y2 > 1#u8 := by cases bb <;> simp at hyb <;> scalar_tac
    simp only [hle, ↓reduceIte]
    simp only [WP.spec_ok]
    refine ⟨_, _, rfl, by simp [hq2, size_pushU8], (by trivial), fun _ _ _ => ?_⟩
    have : decide (y2 = 1#u8) = bb := by
      cases bb <;> simp at hyb ⊢ <;> scalar_tac
    rw [this]; exact .pushBool bb
  | pushInt k =>
    simp only [toPInstr, Wire.encodeInstr, Except.ok.injEq] at henc
    subst henc
    open_op (h.of_ext (BExt.pushU64 _ _)), 1
    apply WP.spec_bind (rd_i64_enc h q (by rw [hq, size_pushU8]))
    rintro r ⟨y2, q2, rfl, hy2, hq2⟩
    rsimp
    refine ⟨_, _, rfl, by rw [hq2]; simp [pushI64, size_pushU64, size_pushU8], (by trivial), fun _ _ _ => ?_⟩
    rw [← hy2]; exact .pushInt y2
  | pushNum kd k =>
    simp only [toPInstr, Wire.encodeInstr, Except.ok.injEq] at henc
    subst henc
    open_op (h.of_ext ((BExt.pushU8 _ _).trans (BExt.pushU64 _ _))), 57
    apply WP.spec_bind (rd_byte_enc (h.of_ext (BExt.pushU64 _ _)) q (by rw [hq, size_pushU8]))
    rintro r ⟨t, q2, rfl, ht, hq2⟩
    rsimp
    have hfin : ∀ (y2 : Std.I64) (q3 : Std.Usize), toI64 y2 = k →
        q3.val = (pushU8 (pushU8 b 57) kd.tag).size + 8 →
        q3.val = (pushI64 (pushU8 (pushU8 b 57) kd.tag) k).size ∧ lits = lits ∧
        ∀ li : alloc.vec.Vec Std.U8, lits.val <+: li.val → li.length ≤ 2^30 →
          OpRel li (litAddrs refs) (.pushNum kd k) (.PushNum t y2) := by
      intro y2 q3 hy2 hq3
      refine ⟨by rw [hq3]; simp [pushI64, size_pushU64, size_pushU8], (by trivial), fun _ _ _ => ?_⟩
      rw [← hy2]; exact .pushNum kd t y2 ht
    cases kd
    all_goals
      simp only [Cedarx.NumKind.tag] at ht
      first
        | (have e : t = mem.TAG_DEC := toU8_inj (ht.trans toU8_TAG_DEC.symm))
        | (have e : t = mem.TAG_DT := toU8_inj (ht.trans toU8_TAG_DT.symm))
        | (have e : t = mem.TAG_DUR := toU8_inj (ht.trans toU8_TAG_DUR.symm))
      subst e
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        show (mem.TAG_DT != mem.TAG_DEC) = true by simp [mem.TAG_DT, mem.TAG_DEC],
        show (mem.TAG_DUR != mem.TAG_DEC) = true by simp [mem.TAG_DUR, mem.TAG_DEC],
        show (mem.TAG_DUR != mem.TAG_DT) = true by simp [mem.TAG_DUR, mem.TAG_DT]]
      apply WP.spec_bind (rd_i64_enc h q2 (by rw [hq2, size_pushU8, size_pushU8, size_pushU8]))
      rintro r ⟨y2, q3, rfl, hy2, hq3⟩
      rsimp
      have H := hfin y2 q3 hy2 hq3
      exact ⟨_, _, rfl, H.1, trivial, H.2.2⟩
  | pushStr l =>
    simp only [toPInstr, Wire.encodeInstr, Except.ok.injEq] at henc
    subst henc
    open_op (h.of_ext ((BExt.pushU8 _ _).trans (BExt.pushU32 _ _))), 2
    apply WP.spec_bind (rd_ref_complete h q (by rw [hq, size_pushU8]) tags htag (by decide))
    rintro r ⟨op, q', rfl, e1, t', a, rfl, ht, ha⟩
    rsimp
    refine ⟨_, _, rfl, by rw [e1]; simp [size_pushU32, size_pushU8], (by trivial), fun _ _ _ => ?_⟩
    have : t' = mem.TAG_STR := by
      apply (UScalar.eq_equiv _ _).mpr; rw [toU8_val ht]; simp [mem.TAG_STR]; rfl
    rw [this]; exact .pushStr l a (litAddrs_get href ha)
  | pushUid l =>
    simp only [toPInstr, Wire.encodeInstr, Except.ok.injEq] at henc
    subst henc
    open_op (h.of_ext ((BExt.pushU8 _ _).trans (BExt.pushU32 _ _))), 2
    apply WP.spec_bind (rd_ref_complete h q (by rw [hq, size_pushU8]) tags htag (by decide))
    rintro r ⟨op, q', rfl, e1, t', a, rfl, ht, ha⟩
    rsimp
    refine ⟨_, _, rfl, by rw [e1]; simp [size_pushU32, size_pushU8], (by trivial), fun _ _ _ => ?_⟩
    have : t' = mem.TAG_UID := by
      apply (UScalar.eq_equiv _ _).mpr; rw [toU8_val ht]; simp [mem.TAG_UID]; rfl
    rw [this]; exact .pushUid l a (litAddrs_get href ha)
  | pushIp l =>
    simp only [toPInstr, Wire.encodeInstr, Except.ok.injEq] at henc
    subst henc
    open_op (h.of_ext ((BExt.pushU8 _ _).trans (BExt.pushU32 _ _))), 2
    apply WP.spec_bind (rd_ref_complete h q (by rw [hq, size_pushU8]) tags htag (by decide))
    rintro r ⟨op, q', rfl, e1, t', a, rfl, ht, ha⟩
    rsimp
    refine ⟨_, _, rfl, by rw [e1]; simp [size_pushU32, size_pushU8], (by trivial), fun _ _ _ => ?_⟩
    have : t' = mem.TAG_IP := by
      apply (UScalar.eq_equiv _ _).mpr; rw [toU8_val ht]; simp [mem.TAG_IP]; rfl
    rw [this]; exact .pushIp l a (litAddrs_get href ha)
  | loadVar vv =>
    simp only [toPInstr, Wire.encodeInstr, Except.ok.injEq] at henc
    subst henc
    open_op (h.of_ext (BExt.pushU8 _ _)), 3
    apply WP.spec_bind (rd_byte_enc h q (by rw [hq, size_pushU8]))
    rintro r ⟨y2, q2, rfl, hy2, hq2⟩
    rsimp
    apply WP.spec_bind (var_complete vv q2 y2 (toU8_val hy2))
    rintro r ⟨x, rfl, hx⟩
    rsimp
    refine ⟨_, _, rfl, by simp [hq2, size_pushU8], (by trivial), fun _ _ _ => ?_⟩
    rw [← hx]; exact .loadVar x
  | tryEnd => noargc 51, .tryEnd
  | halt => noargc 53, .halt
  | setRes n => u32argc 48, .setRes
  | setErr n => u32argc 49, .setErr
  | tryBeg n => u32argc 50, .tryBeg
  | pick n => u32argc 52, .pick
  | dup n => u32argc 54, .dup
  | nip => noargc 55, .nip
  | raise err =>
    simp only [toPInstr, Wire.encodeInstr] at henc
    split at henc
    case isFalse => cases henc
    rename_i hast
    simp only [Except.ok.injEq] at henc
    subst henc
    open_op (h.of_ext (BExt.pushU8 _ _)), 47
    apply WP.spec_bind (rd_byte_enc h q (by rw [hq, size_pushU8]))
    rintro r ⟨y2, q2, rfl, hy2, hq2⟩
    rsimp
    apply WP.spec_bind (cedar_error_complete err hast q2 y2 (toU8_val hy2))
    rintro r ⟨x, rfl, hx⟩
    rsimp
    refine ⟨_, _, rfl, by simp [hq2, size_pushU8], (by trivial), fun _ _ _ => ?_⟩
    rw [← hx]; exact .raise x
  | jmp t => u32argc 4, .jmp
  | jmpIfFalse t => u32argc 5, .jmpIfFalse
  | jmpIfTrue t => u32argc 6, .jmpIfTrue
  | mkSet n => u32argc 28, .mkSet
  | isType ety =>
    simp only [toPInstr, Wire.encodeInstr] at henc
    open_op (h.of_ext (str_ext henc)), 11
    apply WP.spec_bind (rd_string_complete henc h q (by rw [hq, size_pushU8]))
    rintro r ⟨bs, q2, rfl, hbs, hq2⟩
    rsimp
    exact ⟨_, _, rfl, hq2, (by trivial), fun _ _ _ => .isType ety bs hbs⟩
  | getAttr a hint =>
    simp only [toPInstr, Wire.encodeInstr] at henc
    obtain ⟨b1, hb1, hb2⟩ := except_bind_ok henc
    obtain ⟨hlt, rfl⟩ := u32_ok hb2
    open_op (h.of_ext ((str_ext hb1).trans (BExt.pushU32 _ _))), 25
    apply WP.spec_bind (rd_string_complete hb1 (h.of_ext (BExt.pushU32 _ _)) q (by rw [hq, size_pushU8]))
    rintro r ⟨bs, q2, rfl, hbs, hq2⟩
    rsimp
    apply WP.spec_bind (rd_word_enc h q2 hq2)
    rintro r ⟨y2, q3, rfl, -, hq3⟩
    rsimp
    exact ⟨_, _, rfl, by rw [hq3, size_pushU32], (by trivial), fun _ _ _ => .getAttr a hint bs y2 hbs⟩
  | hasAttr a =>
    simp only [toPInstr, Wire.encodeInstr] at henc
    open_op (h.of_ext (str_ext henc)), 26
    apply WP.spec_bind (rd_string_complete henc h q (by rw [hq, size_pushU8]))
    rintro r ⟨bs, q2, rfl, hbs, hq2⟩
    rsimp
    exact ⟨_, _, rfl, hq2, (by trivial), fun _ _ _ => .hasAttr a bs hbs⟩
  | hasAttrs a as' =>
    simp only [toPInstr, Wire.encodeInstr] at henc
    open_op (h.of_ext (strs_ext henc)), 27
    apply WP.spec_bind (rd_chain_complete (List.cons_ne_nil a as') henc h q (by rw [hq, size_pushU8]))
    rintro r ⟨ch, q2, rfl, hch, hq2⟩
    rsimp
    exact ⟨_, _, rfl, hq2, (by trivial), fun _ _ _ => .hasAttrs a as' ch hch⟩
  | like pt =>
    simp only [toPInstr, Wire.encodeInstr] at henc
    have hext := pattern_ext henc
    rw [pattern_eq] at henc
    obtain ⟨b1, hb1, hr2⟩ := except_bind_ok henc
    obtain ⟨hlt, rfl⟩ := u32_ok hb1
    open_op (h.of_ext hext), 12
    have hsz := patL_size hr2
    have hle := h.size_le
    simp only [size_pushU32, size_pushU8] at hsz
    have hlen : pt.length.toUInt32.toNat = pt.length := UInt32.toNat_ofNat_of_lt' hlt
    apply WP.spec_bind (rd_count_complete (h.of_ext (patL_ext hr2)) q (by rw [hq, size_pushU8])
      (by rw [hlen, size_pushU8]; omega))
    rintro r ⟨k, p1, rfl, hk, hp1⟩
    rsimp
    apply WP.spec_bind (rd_pattern_loop_complete v pt _ b' _ p1 0#usize k hr2 h
      (by rw [hp1, size_pushU32]) (by rw [hk, hlen]; simp)
      (by simp [alloc.vec.Vec.length]))
    rintro r ⟨pat, p2, rfl, hpat, hp2⟩
    rsimp
    exact ⟨_, _, rfl, hp2, (by trivial), fun _ _ _ => .like pt pat (by simpa [Like.PatCorr] using hpat)⟩
  | mkRecord ks => exact absurd rfl (hmk ks)

/-! ### Record keys -/

theorem rd_keys_loop_complete (v : alloc.vec.Vec Std.U8) : ∀ (rest done : List (Option String))
    (b b' : ByteArray) (keys : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32)) (pp i k : Std.Usize),
    optL b rest = .ok b' → Pre b' v → pp.val = b.size → k.val = i.val + rest.length →
    i.val = done.length → k.val < 2^32 → ((done ++ rest).filterMap id).Nodup →
    List.Forall₂ (DecodeInstr.KeyAt v) keys.val (presentFrom 0 done) →
    decode.rd_keys_loop v k keys pp i ⦃ r => ∃ ks q, r = .Ok (ks, q) ∧
      List.Forall₂ (DecodeInstr.KeyAt v) ks.val (presentFrom 0 (done ++ rest)) ∧ q.val = b'.size ⦄
  | [], done, b, b', keys, pp, i, k, henc, h, hp, hk, hi, hk32, hnd, hkeys => by
    cases henc
    unfold decode.rd_keys_loop
    ite_else
    simp only [WP.spec_ok]
    exact ⟨_, _, rfl, by simpa using hkeys, hp⟩
  | none :: rest, done, b, b', keys, pp, i, k, henc, h, hp, hk, hi, hk32, hnd, hkeys => by
    have h1 : Pre (pushU8 b 0) v := h.of_ext (optL_ext (ks := rest) henc)
    simp at hk
    unfold decode.rd_keys_loop
    ite_then
    apply WP.spec_bind (rd_byte_enc h1 pp hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    have hyv := toU8_val hy; simp at hyv
    rsimp
    ite_then
    step as ⟨i1, hi1⟩
    apply spec_mono (rd_keys_loop_complete v rest (done ++ [none]) (pushU8 b 0) b' keys q i1 k henc h
      (by rw [size_pushU8]; exact hq) (by scalar_tac) (by simp; scalar_tac) hk32
      (by simpa using hnd) (by rw [presentFrom_append]; simpa [presentFrom] using hkeys))
    rintro r ⟨ks, q', rfl, e1, e2⟩
    exact ⟨ks, q', rfl, by simpa using e1, e2⟩
  | some s :: rest, done, b, b', keys, pp, i, k, henc, h, hp, hk, hi, hk32, hnd, hkeys => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    have h2 : Pre b1 v := h.of_ext (optL_ext hr)
    have h1 : Pre (pushU8 b 1) v := h2.of_ext (str_ext hb1)
    simp at hk
    unfold decode.rd_keys_loop
    ite_then
    apply WP.spec_bind (rd_byte_enc h1 pp hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    have hyv := toU8_val hy; simp at hyv
    rsimp
    ite_else
    ite_then
    apply WP.spec_bind (rd_str_complete hb1 h2 q (by rw [size_pushU8]; exact hq))
    rintro r ⟨o, n, q2, rfl, ho, hn, hq2, hby, hle⟩
    rsimp
    have hnd' : s ∉ done.filterMap id := by
      have := hnd; simp only [List.filterMap_append, List.filterMap_cons, id] at this
      exact fun hm => (List.nodup_append.mp this).2.2 s hm s List.mem_cons_self rfl
    step as ⟨seen, hseen⟩
    split
    · exfalso
      obtain ⟨kk, hkk, hkn, hkb⟩ := hseen ‹_›
      obtain ⟨e, he, hke⟩ := List.forall₂_implies_all_left hkeys _ hkk
      have : e.1 = s := by
        apply utf8_inj
        rw [← hke.2.1, ← hby, hkn, hkb]
      apply hnd'
      rw [← presentFrom_fst 0 done, ← this]
      exact List.mem_map_of_mem he
    · have hlen : keys.val.length = (presentFrom 0 done).length := hkeys.length_eq
      have hl : keys.val.length < Usize.max := by
        have := presentFrom_length_le 0 done; scalar_tac
      step as ⟨i1, hi1⟩
      step with alloc.vec.Vec.push_spec keys _ hl as ⟨keys1, hkeys1⟩
      step as ⟨i2, hi2⟩
      apply spec_mono (rd_keys_loop_complete v rest (done ++ [some s]) b1 b' keys1 q2 i2 k hr h hq2
        (by scalar_tac) (by simp; scalar_tac) hk32 (by simpa using hnd) ?_)
      · rintro r ⟨ks, q', rfl, e1, e2⟩
        exact ⟨ks, q', rfl, by simpa using e1, e2⟩
      · rw [hkeys1, presentFrom_append]
        refine List.rel_append hkeys (.cons ⟨hle, hby, ?_⟩ .nil)
        simp only [Nat.zero_add]
        rw [hi1, UScalar.cast_val_eq]; scalar_tac

theorem optL_size : ∀ {b b' : ByteArray} {ks : List (Option String)}, optL b ks = .ok b' →
    b.size + ks.length ≤ b'.size
  | b, b', [], h => by cases h; simp
  | b, b', none :: ks, h => by
    have := optL_size (b := pushU8 b 0) h
    simp only [size_pushU8, List.length_cons] at this ⊢
    omega
  | b, b', some s :: ks, h => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok h
    obtain ⟨hlt, rfl⟩ := str_ok hb1
    have := optL_size hr
    simp only [size_pushBytes, size_pushU32, size_pushU8, List.length_cons] at this ⊢
    omega

theorem rd_mkrec_complete {b b' : ByteArray} {ks : List Attr}
    (henc : (wire% optStrs) b (keepFirst [] ks) = .ok b') {v : alloc.vec.Vec Std.U8}
    (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size) (lits : alloc.vec.Vec Std.U8)
    (hroom : lits.val.length + v.val.length * (5 + v.val.length) ≤ Usize.max) :
    decode.rd_mkrec v pos lits ⦃ x => ∃ m q, x.1 = .Ok (m, q) ⦄ := by
  set opts := keepFirst [] ks with hopts
  have hol : opts.length = ks.length := DecodeInstr.keepFirst_length [] ks
  have henc' := henc
  rw [optStrs_eq] at henc'
  obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc'
  obtain ⟨hlt, rfl⟩ := u32_ok hb1
  rw [hol] at hlt
  have hsz := optL_size hr
  have hle := h.size_le
  simp only [size_pushU32] at hsz
  have hlen : opts.length.toUInt32.toNat = opts.length := UInt32.toNat_ofNat_of_lt' (by rw [hol]; exact hlt)
  unfold decode.rd_mkrec
  apply WP.spec_bind (rd_count_complete (h.of_ext (optL_ext hr)) pos hp
    (by rw [hlen]; omega))
  rintro r ⟨k, p0, rfl, hk, hp0⟩
  rsimp
  apply WP.spec_bind (rd_keys_loop_complete v opts [] _ b' (alloc.vec.Vec.new (Std.Usize × Std.Usize × Std.U32)) p0 0#usize k hr h
    (by rw [hp0, size_pushU32]) (by simp [hk, hlen]) (by simp) (by rw [hk, hlen]; omega)
    (by simpa using (DecodeInstr.keepFirst_nodup [] ks).1) (by simp [DecodeInstr.presentFrom]))
  rintro r ⟨keys, p1, rfl, hkd, hp1⟩
  rsimp
  obtain ⟨keys1, hks1, hks1'⟩ := of_spec (DecodeLits.sort_keys_loop_term v keys 1#usize)
  rw [show decode.sort_keys v keys = decode.sort_keys_loop v keys 1#usize from rfl, hks1, bind_ok]
  simp only [lift, bind_ok]
  unfold decode.push_keys
  have hkl : keys.val.length ≤ opts.length := by
    rw [hkd.length_eq]; exact DecodeInstr.presentFrom_length_le _ _
  have hm : keys1.val.length * (5 + v.val.length) ≤ v.val.length * (5 + v.val.length) :=
    Nat.mul_le_mul_right _ (by
      rw [hks1']
      have : v.length = v.val.length := rfl
      omega)
  obtain ⟨r2, hr2, _⟩ := of_spec (DecodeLits.push_keys_loop_term v keys1 lits
    (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new Std.U32) 0#usize (by simp) (by simp)
    (by simp) (by simp; omega))
  rw [hr2, bind_ok]
  obtain ⟨l, x, y⟩ := r2
  simp

/-- `decode_instr` on `mkRecord ks`: it returns `Ok` (`rd_mkrec_complete`), and what the
    soundness theorem `decode_instr_enc` says about the result holds. The arena must have room
    for the keys (`hroom`, `hroom'`). -/
theorem decode_instr_mk_complete (HK : MkRecHyp) (refs : Array Ref) (ks : List Attr)
    {b b' : ByteArray} (henc : Wire.encodeInstr b (toPInstr refs (.mkRecord ks)) = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size)
    (tags lits : alloc.vec.Vec Std.U8) (hroom : lits.val.length + (b'.size - b.size) ≤ Usize.max)
    (hroom' : lits.val.length + v.val.length * (5 + v.val.length) ≤ Usize.max) :
    decode.decode_instr v pos tags lits ⦃ r lits1 => ∃ op q, r = .Ok (op, q) ∧
      q.val = b'.size ∧
      (lits.val <+: lits1.val ∧ lits1.val.length ≤ lits.val.length + (b'.size - b.size)) ∧
      ∀ li : alloc.vec.Vec Std.U8, lits1.val <+: li.val → li.length ≤ 2^30 →
        OpRel li (litAddrs refs) (.mkRecord ks) op ⦄ := by
  unfold decode.decode_instr
  simp only [toPInstr, Wire.encodeInstr] at henc
  have hext := optStrs_ext henc
  have hle := hext.size_le
  rw [size_pushU8] at hle
  open_op (h.of_ext hext), 29
  apply WP.spec_bind (WP.spec_and
    (rd_mkrec_complete henc h q (by rw [hq, size_pushU8]) lits hroom')
    (HK henc h q (by rw [hq, size_pushU8]) lits (by rw [size_pushU8]; omega)))
  rintro ⟨r, lits1⟩ ⟨⟨m, p1, hr⟩, hr'⟩
  simp only at hr
  subst hr
  obtain ⟨e1, ⟨e2, e2'⟩, e3⟩ := hr' _ _ rfl
  rsimp
  refine ⟨_, _, rfl, e1, ⟨e2, by rw [size_pushU8] at e2'; omega⟩, fun li h1 h2 => ?_⟩
  exact .mkRecord ks m (e3 li h1 h2)

/-! ### The order check of `jmpact` -/

open KernelProofs.JmpAct KernelProofs.Index in
/-- `uid_key` returns the key of the UID at `o`, when the key is in range. -/
theorem uid_key_exact (hplat : System.Platform.numBits = 64) (s : alloc.vec.Vec Std.U8)
    (o : Std.Usize) (h : o.val < 2^30)
    (hin : o.val + 9 + uidTl s o.val + uidEl s o.val ≤ s.length) :
    mem.uid_key s o ⦃ p n => p.val = o.val + 1 ∧ n.val = 8 + uidTl s o.val + uidEl s o.val ⦄ := by
  unfold mem.uid_key
  have hm := usize_max_of hplat
  step*
  refine ⟨i_post, ?_⟩
  have htl : tl.val = uidTl s o.val := by
    simp only [uidTl]
    rw [← i_post, ← i1_post (by omega), toU32_toNat, tl_post, U32.cast_Usize_val_eq]
  have hel : el.val = uidEl s o.val := by
    simp only [uidEl]
    rw [← htl, ← i2_post, ← i3_post, ← i4_post (by omega), toU32_toNat, el_post,
      U32.cast_Usize_val_eq]
  omega

open KernelProofs.JmpAct KernelProofs.Index in
/-- `act_sorted` accepts a table that is `TblSorted`: the keys are in range, of at least 8
    bytes, strictly increasing in the key order, and each entry stores `fpHi` of its key. -/
theorem act_sorted_loop_complete (hplat : System.Platform.numBits = 64) (lits : alloc.vec.Vec Std.U8)
    (rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (ks : List (List UInt8))
    (hK : List.Forall₂ (fun r k => KeyIn lits r.1 k) rt.val ks)
    (hF : List.Forall₂ (fun r k => r.2.2.val = fpHi k) rt.val ks)
    (hs : ∀ j (h : j + 1 < ks.length), kview ks[j] < kview ks[j + 1]) :
    ∀ (i : Std.Usize), i.val ≤ rt.val.length →
      decode.act_sorted_loop lits rt i ⦃ b => b = true ⦄ := by
  have hlen : rt.val.length = ks.length := hK.length_eq
  intro i
  induction hn : rt.val.length - i.val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
  intro hi
  rw [decode.act_sorted_loop.eq_1]
  split
  · rename_i hlt
    have hil : i.val < rt.val.length := by simpa [alloc.vec.Vec.len] using hlt
    have hikl : i.val < ks.length := by omega
    have hKi := (List.forall₂_iff_get.mp hK).2 i.val hil hikl
    have hFi := (List.forall₂_iff_get.mp hF).2 i.val hil hikl
    step as ⟨a, x, fa, hax⟩
    have hax' : rt.val[i.val] = (a, x, fa) := by
      rw [← hax]
    simp only [List.get_eq_getElem, hax'] at hKi hFi
    obtain ⟨o, hof, hin0, hkb⟩ := hKi
    simp only [hof, bind_ok]
    have ho : o.val = a.val % 2^30 := by
      have := off_spec a; rw [hof, WP.spec_ok] at this; exact this
    have hlt30 : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
    obtain ⟨⟨ka, na⟩, eu, hu⟩ := of_spec (uid_key_exact hplat lits o hlt30 hin0)
    simp only [WP.uncurry'] at hu
    obtain ⟨hka, hna⟩ := hu
    simp only [eu, bind_ok, uncurry_apply_pair]
    have hl : lits.length = lits.val.length := rfl
    split
    · exfalso; scalar_tac
    split
    · exfalso; scalar_tac
    step as ⟨i5, hi5⟩
    split
    · exfalso; scalar_tac
    have hin' : ka.val + na.val ≤ lits.length := by omega
    have hkcur : ks[i.val] = vbytes lits ka.val na.val := by rw [hkb, hka, hna]
    have hrec : ∀ i9 : Std.Usize, i9.val = i.val + 1 →
        decode.act_sorted_loop lits rt i9 ⦃ b => b = true ⦄ := by
      intro i9 hi9
      exact ih (rt.val.length - i9.val) (by omega) i9 rfl (by omega)
    split
    · rename_i hpos
      step as ⟨i6, hi6⟩
      step as ⟨c, y, fc, hcy⟩
      have hi6v : i6.val = i.val - 1 := by scalar_tac
      have hcy' : rt.val[i6.val] = (c, y, fc) := by rw [← hcy]
      have hprev : i6.val < ks.length := by omega
      have hKp := (List.forall₂_iff_get.mp hK).2 i6.val (by omega) hprev
      have hFp := (List.forall₂_iff_get.mp hF).2 i6.val (by omega) hprev
      simp only [List.get_eq_getElem, hcy'] at hKp hFp
      split
      · obtain ⟨o', p', n', hof', hu', hpn', hn8', hkv'⟩ := keyIn_uid_key hplat hKp
        simp only [hof', bind_ok, hu', uncurry_apply_pair]
        step with key_cmp_spec lits p' n' lits ka na hpn' hn8' hin' (by omega) as ⟨c8, hc8⟩
        have hlt' : kview ks[i6.val] < kview ks[i.val] := by
          have := hs i6.val (by omega)
          have e : i6.val + 1 = i.val := by omega
          simpa [e] using this
        have hc0 : c8.val = 0 := by
          rw [hc8, hkv', ← hkcur]
          exact cmpN_eq_zero.mpr hlt'
        split
        · exfalso
          rename_i hne
          have : c8 = 0#u8 := by scalar_tac
          simp [this] at hne
        step as ⟨i9, hi9⟩
        exact hrec i9 (by scalar_tac)
      · step as ⟨i7, hi7⟩
        exact hrec i7 (by scalar_tac)
    · step as ⟨i9, hi9⟩
      exact hrec i9 (by scalar_tac)
  · simp

/-- The address `SEG_LITS << SEG_SHIFT | off`, from the value of the shift. -/
theorem lit_addr' {i3 i4 off : Std.U32} (h3 : i3.val = 2 * 2 ^ 30)
    (h4 : i4.bv = i3.bv ||| off.bv) : toU32 i4 = ((2 : UInt32) <<< 30) ||| toU32 off := by
  have hi2 : toU32 i3 = (2 : UInt32) <<< 30 := by
    apply UInt32.toNat_inj.1
    rw [toU32_toNat, h3]
    decide
  apply UInt32.toBitVec_inj.mp
  simp only [toU32, UInt32.toBitVec_or]
  have h2' : i3.bv = ((2 : UInt32) <<< 30).toBitVec := by
    have := hi2; simp only [toU32] at this; exact congrArg UInt32.toBitVec this
  exact h4.trans (congrArg (fun z => z ||| off.bv) h2')

open KernelProofs.JmpAct KernelProofs.Index in
/-- The entries of a `jmpact` from entry `i`, then the default `d` and the check of the order. `hE`:
    each entry names an offset below `SEG_MAX` whose tag is `TAG_UID`. `hsort`: the keys of the
    whole table, once decoded, are in range and strictly increasing. -/
theorem rd_table_loop_complete (hplat : System.Platform.numBits = 64) (v tags lits : alloc.vec.Vec Std.U8)
    (d : Nat) : ∀ (es : List (Ref × Nat)) (b b1 b' : ByteArray)
    (acc : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (pp i n : Std.Usize),
    Wire.entries b es = .ok b1 → (wire% u32) b1 d = .ok b' → Pre b' v →
    pp.val = b.size → n.val = i.val + es.length → acc.length = i.val →
    (∀ y ∈ acc.val, FpAt lits y) →
    (∀ e ∈ es, e.1.toNat < 2^30 ∧ ∃ t', tags.val[e.1.toNat]? = some t' ∧ toU8 t' = TAG_UID) →
    (∀ ys : List (Std.U32 × Std.U32 × Std.U32),
      List.Forall₂ (fun e y => toU32 y.1 = ((2 : UInt32) <<< 30) ||| e.1 ∧ y.2.1.val = e.2) es ys →
      (∀ y ∈ ys, FpAt lits y) →
      ∃ ks, List.Forall₂ (fun r k => KeyIn lits r.1 k) (acc.val ++ ys) ks ∧
        ∀ j (h : j + 1 < ks.length), kview ks[j] < kview ks[j + 1]) →
    decode.rd_table_loop v tags lits n acc pp i ⦃ r => ∃ op q, r = .Ok (op, q) ∧
      q.val = b'.size ∧ ∃ rt rd, op = .JmpAct rt rd ∧ rd.val = d ∧ TblSorted lits rt.val ∧
        ∃ ys, rt.val = acc.val ++ ys ∧
          List.Forall₂ (fun e y => toU32 y.1 = ((2 : UInt32) <<< 30) ||| e.1 ∧ y.2.1.val = e.2 ∧
            y.1.val / 2^30 = 2) es ys ⦄
  | [], b, b1, b', acc, pp, i, n, he, hd, h, hp, hn, hacc, hfa, hE, hsort => by
    simp only [Wire.entries, Except.ok.injEq] at he
    subst he
    obtain ⟨hlt, rfl⟩ := u32_ok hd
    rw [decode.rd_table_loop.eq_1]
    ite_else
    apply WP.spec_bind (rd_word_enc h pp hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    rsimp
    obtain ⟨ks, hK, hs⟩ := hsort [] .nil (by simp)
    simp only [List.append_nil] at hK
    have hF : List.Forall₂ (fun r k => r.2.2.val = fpHi k) acc.val ks := by
      refine List.forall₂_iff_get.mpr ⟨hK.length_eq, fun j h1 h2 => ?_⟩
      exact hfa _ (List.getElem_mem _) _ ((List.forall₂_iff_get.mp hK).2 j h1 h2)
    apply WP.spec_bind (act_sorted_loop_complete hplat lits acc ks hK hF hs 0#usize (by simp))
    intro bs hbs
    subst hbs
    simp only [↓reduceIte]
    simp only [WP.spec_ok]
    refine ⟨_, _, rfl, by rw [hq, size_pushU32], acc, y, rfl, ?_, ⟨ks, hK, hF, hs⟩, [], by simp, .nil⟩
    have e := congrArg UInt32.toNat hy
    rw [toU32_toNat] at e
    rw [e]
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  | (r, t) :: es, b, b1, b', acc, pp, i, n, he, hd, h, hp, hn, hacc, hfa, hE, hsort => by
    simp only [Wire.entries] at he
    split at he
    · rename_i ht
      have h2 : Pre (pushU32 (pushU32 b r) t.toUInt32) v :=
        h.of_ext ((entries_ext he).trans (u32_ext hd))
      have h1 : Pre (pushU32 b r) v := h2.of_ext (BExt.pushU32 _ _)
      simp only [List.length_cons] at hn
      obtain ⟨hr30, t', ht', htt⟩ := hE (r, t) (by simp)
      have hr30 : r.toNat < 2^30 := hr30
      have ht' : tags.val[r.toNat]? = some t' := ht'
      rw [decode.rd_table_loop.eq_1]
      ite_then
      apply WP.spec_bind (rd_word_enc h1 pp hp)
      rintro rr ⟨off, q, rfl, hoff, hq⟩
      rsimp
      step as ⟨o, ho⟩
      apply WP.spec_bind seg_max_spec
      intro smax hsmax
      have hoffv : off.val = r.toNat := toU32_val hoff
      have hov : o.val = off.val := by rw [ho]; scalar_tac
      have hl : tags.length = tags.val.length := rfl
      have hlt' := (List.getElem?_eq_some_iff.1 ht').1
      split
      · exfalso; scalar_tac
      rename_i hos
      have hoff30 : off.val < 2^30 := by omega
      split
      · exfalso; scalar_tac
      step as ⟨tg, htg⟩
      split
      · exfalso
        rename_i hne
        have e : tags.val[o.val]'(by scalar_tac) = t' := by
          have h5 : tags.val[o.val]? = some t' := by rw [hov, hoffv]; exact ht'
          exact (List.getElem?_eq_some_iff.1 h5).2
        have hi1 : tg = t' := by rw [htg]; simpa using e
        have : tg = mem.TAG_UID := by
          apply (UScalar.eq_equiv _ _).mpr
          rw [hi1, toU8_val htt]; simp [mem.TAG_UID]; rfl
        simp [this] at hne
      apply WP.spec_bind (rd_word_enc h2 q (by rw [hq, size_pushU32]))
      rintro rr ⟨tw, q1, rfl, htw, hq1⟩
      rsimp
      have h30 : mem.SEG_SHIFT.val = 30 := by simp [mem.SEG_SHIFT]
      step as ⟨i3, h3v⟩
      step as ⟨i4, h4v, h4b⟩
      step with JmpAct.uid_fp_spec hplat lits o (by omega) as ⟨fp, hfp⟩
      have ha4 := lit_addr' h3v h4b
      have hfpat : JmpAct.FpAt lits (i4, tw, fp) := by
        intro k hk
        obtain ⟨o', p', n', hof', hu', hpn', -, hkv'⟩ := JmpAct.keyIn_uid_key hplat hk
        have ho' : o'.val = o.val := by
          have := off_spec i4; rw [hof', WP.spec_ok] at this
          rw [this, hov, lit_off ha4 (by rw [toU32_toNat]; exact hoff30), toU32_toNat]
        have e : o' = o := by scalar_tac
        subst e
        rw [← hkv']; exact hfp p' n' hu' hpn'
      rename_i hin
      have hin' : i.val < n.val := by scalar_tac
      have hl : acc.length < Usize.max := by
        have h1' := n.hmax
        have e : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
          rw [Usize.max_def]; simp [Usize.numBits]
        rw [e, hacc]
        generalize 2 ^ UScalarTy.Usize.numBits = N at *
        omega
      step with alloc.vec.Vec.push_spec acc _ hl as ⟨acc1, hacc1⟩
      have hl1 : acc1.length = acc.length + 1 := by
        simp only [alloc.vec.Vec.length, hacc1, List.length_append, List.length_singleton]
      step as ⟨i5, hi5⟩
      have ha4' := ha4
      rw [hoff] at ha4'
      have hes : ∀ e ∈ es, e.1.toNat < 2^30 ∧ ∃ t', tags.val[e.1.toNat]? = some t' ∧ toU8 t' = TAG_UID :=
        fun e he' => hE e (List.mem_cons_of_mem _ he')
      have htwv : t = tw.val := by
        have e := congrArg UInt32.toNat htw
        rw [toU32_toNat] at e
        rw [e]
        simp only [Nat.toUInt32, UInt32.toNat_ofNat']
        exact (Nat.mod_eq_of_lt (by omega)).symm
      apply spec_mono (rd_table_loop_complete hplat v tags lits d es _ b1 b' acc1 q1 i5 n he hd h
        (by rw [hq1]; simp only [size_pushU32]) (by omega) (by omega) (by
          intro y hy
          rw [hacc1] at hy
          rcases List.mem_append.1 hy with hy | hy
          · exact hfa y hy
          · rw [List.mem_singleton.1 hy]; exact hfpat) hes (by
          intro ys hys hfys
          obtain ⟨ks, hK, hs⟩ := hsort ((i4, tw, fp) :: ys)
            (.cons ⟨ha4', htwv.symm⟩ hys)
            (by
              intro y hy
              rcases List.mem_cons.1 hy with rfl | hy
              · exact hfpat
              · exact hfys y hy)
          refine ⟨ks, ?_, hs⟩
          rw [hacc1]
          simpa using hK))
      rintro r ⟨op, q', rfl, e1, rt, rd, rfl, e3, e4, ys, e5, e6⟩
      refine ⟨_, _, rfl, e1, rt, rd, rfl, e3, e4, (i4, tw, fp) :: ys, by rw [e5, hacc1]; simp, .cons ⟨ha4', ?_,
        seg_two ha4' (by rw [← hoff, toU32_toNat]; exact hoff30)⟩ e6⟩
      exact htwv.symm
    · cases he

theorem entries_size : ∀ {b b' : ByteArray} {es : List (Ref × Nat)}, Wire.entries b es = .ok b' →
    b.size + es.length ≤ b'.size
  | b, b', [], h => by
    simp only [Wire.entries, Except.ok.injEq] at h; subst h; simp
  | b, b', (r, t) :: es, h => by
    simp only [Wire.entries] at h
    split at h
    · have := entries_size h
      simp only [size_pushU32, List.length_cons] at this ⊢
      omega
    · cases h

open KernelProofs.JmpAct KernelProofs.Index in
/-- `rd_table` on the operands of `jmpact`. -/
theorem rd_table_complete (hplat : System.Platform.numBits = 64) {b a c b' : ByteArray}
    {es : List (Ref × Nat)} {d : Nat} (ha : (wire% u32) b es.length = .ok a)
    (hc : Wire.entries a es = .ok c) (hd : (wire% u32) c d = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size)
    (tags lits : alloc.vec.Vec Std.U8)
    (hE : ∀ e ∈ es, e.1.toNat < 2^30 ∧ ∃ t', tags.val[e.1.toNat]? = some t' ∧ toU8 t' = TAG_UID)
    (hsort : ∀ ys : List (Std.U32 × Std.U32 × Std.U32),
      List.Forall₂ (fun e y => toU32 y.1 = ((2 : UInt32) <<< 30) ||| e.1 ∧ y.2.1.val = e.2) es ys →
      (∀ y ∈ ys, FpAt lits y) →
      ∃ ks, List.Forall₂ (fun r k => KeyIn lits r.1 k) ys ks ∧
        ∀ j (h : j + 1 < ks.length), kview ks[j] < kview ks[j + 1]) :
    decode.rd_table v pos tags lits ⦃ r => ∃ op q, r = .Ok (op, q) ∧
      q.val = b'.size ∧ ∃ rt rd, op = .JmpAct rt rd ∧ rd.val = d ∧ TblSorted lits rt.val ∧
        List.Forall₂ (fun e y => toU32 y.1 = ((2 : UInt32) <<< 30) ||| e.1 ∧ y.2.1.val = e.2 ∧
          y.1.val / 2^30 = 2) es rt.val ⦄ := by
  obtain ⟨hlt, rfl⟩ := u32_ok ha
  have hext : BExt (pushU32 b es.length.toUInt32) b' := (entries_ext hc).trans (u32_ext hd)
  have hsz := entries_size hc
  have hsz2 : c.size ≤ b'.size := (u32_ext hd).size_le
  have hle := h.size_le
  simp only [size_pushU32] at hsz
  have hlen : es.length.toUInt32.toNat = es.length := UInt32.toNat_ofNat_of_lt' hlt
  unfold decode.rd_table
  apply WP.spec_bind (rd_count_complete (h.of_ext hext) pos hp (by rw [hlen]; omega))
  rintro r ⟨n, p1, rfl, hn, hp1⟩
  have hn' : n.val = es.length := by rw [hn]; exact hlen
  rsimp
  step as ⟨room, hroom⟩
  have key := rd_table_loop_complete hplat v tags lits d es _ c b' (alloc.vec.Vec.new _) p1 0#usize n
    hc hd h (by rw [hp1, size_pushU32]) (by simp [hn']) (by simp) (by simp [alloc.vec.Vec.new])
    hE (by
      intro ys hys hfys
      obtain ⟨ks, hK, hs⟩ := hsort ys hys hfys
      exact ⟨ks, by simpa [alloc.vec.Vec.new] using hK, hs⟩)
  have key' : decode.rd_table_loop v tags lits n (alloc.vec.Vec.new _) p1 0#usize ⦃ r =>
      ∃ op q, r = .Ok (op, q) ∧ q.val = b'.size ∧ ∃ rt rd, op = .JmpAct rt rd ∧ rd.val = d ∧
        TblSorted lits rt.val ∧
        List.Forall₂ (fun e y => toU32 y.1 = ((2 : UInt32) <<< 30) ||| e.1 ∧ y.2.1.val = e.2 ∧
          y.1.val / 2^30 = 2) es rt.val ⦄ := by
    apply WP.spec_mono key
    rintro r ⟨op, q, rfl, e1, rt, rd, e2, e3, e4, ys, e5, e6⟩
    simp only [alloc.vec.Vec.new] at e5
    exact ⟨op, q, rfl, e1, rt, rd, e2, e3, e4, by rw [e5]; simpa using e6⟩
  split <;> simpa only [bind_ok, with_capacity_eq_new] using key'

open KernelProofs.JmpAct KernelProofs.Index in
/-- `decode_instr` on `jmpAct`: it returns `Ok` and the arena is unchanged. The entries name
    UIDs of the arena (`hE`) whose keys, in the table order, are in range and strictly
    increasing (`hsort`). -/
theorem decode_instr_jmp_complete (hplat : System.Platform.numBits = 64) (refs : Array Ref)
    (vv : Var) (tbl : List (Nat × Nat)) (d : Nat) (href : ∀ e ∈ tbl, e.1 < refs.size)
    (hnc : vv ≠ .context)
    {b b' : ByteArray} (henc : Wire.encodeInstr b (toPInstr refs (.jmpAct vv tbl d)) = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size)
    (tags lits : alloc.vec.Vec Std.U8)
    (hE : ∀ e ∈ tbl, (refs[e.1]!).toNat < 2^30 ∧
      ∃ t', tags.val[(refs[e.1]!).toNat]? = some t' ∧ toU8 t' = TAG_UID)
    (hsort : ∀ ys : List (Std.U32 × Std.U32 × Std.U32),
      List.Forall₂ (fun e y => toU32 y.1 = ((2 : UInt32) <<< 30) ||| e.1 ∧ y.2.1.val = e.2)
        (tbl.map fun (l, t) => (refs[l]!, t)) ys →
      (∀ y ∈ ys, FpAt lits y) →
      ∃ ks, List.Forall₂ (fun r k => KeyIn lits r.1 k) ys ks ∧
        ∀ j (h : j + 1 < ks.length), kview ks[j] < kview ks[j + 1]) :
    decode.decode_instr v pos tags lits ⦃ r lits1 => ∃ op q, r = .Ok (op, q) ∧
      q.val = b'.size ∧ lits1 = lits ∧
      ∀ li : alloc.vec.Vec Std.U8, lits1.val <+: li.val → li.length ≤ 2^30 →
        OpRel li (litAddrs refs) (.jmpAct vv tbl d) op ⦄ := by
  unfold decode.decode_instr
  have hE' : ∀ e ∈ tbl.map (fun (l, t) => (refs[l]!, t)),
      e.1.toNat < 2^30 ∧ ∃ t', tags.val[e.1.toNat]? = some t' ∧ toU8 t' = TAG_UID := by
    intro e he
    obtain ⟨⟨l, t⟩, hm, rfl⟩ := List.mem_map.1 he
    exact hE (l, t) hm
  by_cases hva : vv = .action
  · subst hva
    simp only [toPInstr, Wire.encodeInstr] at henc
    obtain ⟨a, ha, hr⟩ := except_bind_ok henc
    obtain ⟨c, hc, hr2⟩ := except_bind_ok hr
    have hext := ((u32_ext ha).trans (entries_ext hc)).trans (u32_ext hr2)
    open_op (h.of_ext hext), 56
    apply WP.spec_bind (rd_table_complete hplat (by simpa using ha) hc hr2 h q
      (by rw [hq, size_pushU8]) tags lits hE' hsort)
    rintro r ⟨op, q', rfl, e1, rt, rd, rfl, hrd, hS, hF⟩
    rsimp
    refine ⟨_, _, rfl, e1, (by trivial), fun li hli _ => ?_⟩
    rw [← hrd]
    exact .jmpAct tbl rt rd (forall₂_lits href hF) (hS.mono hli)
  · have hvv : vv = .principal ∨ vv = .resource := by cases vv <;> simp_all
    simp only [toPInstr] at henc
    have henc' : (Wire.encodeInstr b (.jmpact vv (tbl.map fun (l, t) => (refs[l]!, t)) d)) = .ok b' := by
      simpa [toPInstr] using henc
    rcases hvv with rfl | rfl <;>
    · simp only [Wire.encodeInstr] at henc'
      obtain ⟨a, ha, hr⟩ := except_bind_ok henc'
      obtain ⟨c, hc, hr2⟩ := except_bind_ok hr
      have hext := ((u32_ext ha).trans (entries_ext hc)).trans (u32_ext hr2)
      have h1 := h.of_ext ((BExt.pushU8 _ _).trans hext)
      have h2 := h.of_ext hext
      open_op h1, 61
      apply WP.spec_bind (rd_byte_enc h2 q (by rw [hq, size_pushU8]))
      rintro r ⟨y2, q2, rfl, hy2, hq2⟩
      rsimp
      apply WP.spec_bind (var_complete _ q2 y2 (toU8_val hy2))
      rintro r ⟨x, rfl, hx⟩
      rsimp
      cases x <;> simp only [toVar] at hx <;> try (exfalso; cases hx; done)
      all_goals
        rsimp
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (rd_table_complete hplat (by simpa using ha) hc hr2 h q2
          (by rw [hq2]; simp only [size_pushU8]) tags lits hE' hsort)
        rintro r ⟨op, q', rfl, e1, rt, rd, rfl, hrd, hS, hF⟩
        rsimp
        refine ⟨_, _, rfl, e1, (by trivial), fun li hli _ => ?_⟩
        rw [← hrd]
        first
          | exact .jmpUid .Principal tbl rt rd (.inl rfl) (forall₂_lits href hF) (hS.mono hli)
          | exact .jmpUid .Resource tbl rt rd (.inr rfl) (forall₂_lits href hF) (hS.mono hli)

open KernelProofs.JmpAct KernelProofs.Index in
/-- What a `jmpAct` needs of the arena for `decode_instr` to accept it: its entries name UIDs
    of the arena below `SEG_MAX`, and their keys are in range and strictly increasing. -/
def JmpOK (refs : Array Ref) (tags lits : alloc.vec.Vec Std.U8) : Instr → Prop
  | .jmpAct _ tbl _ =>
    (∀ e ∈ tbl, (refs[e.1]!).toNat < 2^30 ∧
      ∃ t', tags.val[(refs[e.1]!).toNat]? = some t' ∧ toU8 t' = TAG_UID) ∧
    (∀ ys : List (Std.U32 × Std.U32 × Std.U32),
      List.Forall₂ (fun e y => toU32 y.1 = ((2 : UInt32) <<< 30) ||| e.1 ∧ y.2.1.val = e.2)
        (tbl.map fun (l, t) => (refs[l]!, t)) ys →
      (∀ y ∈ ys, FpAt lits y) →
      ∃ ks, List.Forall₂ (fun r k => KeyIn lits r.1 k) ys ks ∧
        ∀ j (h : j + 1 < ks.length), kview ks[j] < kview ks[j + 1])
  | _ => True

/-- One instruction `encodeInstr b (toPInstr refs i)` decodes to an `op` with
    `OpRel li (litAddrs refs) i op`, for the arena `lits` whose tags and keys are those the
    instruction names (`TagOk`, `JmpOK`) and that has room for the keys of a `mkrec_`
    (`hroom`, `hroom'`). -/
theorem decode_instr_complete (hplat : System.Platform.numBits = 64) (HK : MkRecHyp)
    (refs : Array Ref) (i : Instr) (href : RefOk refs i)
    {b b' : ByteArray} (henc : Wire.encodeInstr b (toPInstr refs i) = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size)
    (tags lits : alloc.vec.Vec Std.U8) (htag : TagOk refs tags i) (hjmp : JmpOK refs tags lits i)
    (hroom : lits.val.length + (b'.size - b.size) ≤ Usize.max)
    (hroom' : lits.val.length + v.val.length * (5 + v.val.length) ≤ Usize.max) :
    decode.decode_instr v pos tags lits ⦃ r lits1 => ∃ op q, r = .Ok (op, q) ∧
      q.val = b'.size ∧
      (lits.val <+: lits1.val ∧ lits1.val.length ≤ lits.val.length + (b'.size - b.size)) ∧
      ∀ li : alloc.vec.Vec Std.U8, lits1.val <+: li.val → li.length ≤ 2^30 →
        OpRel li (litAddrs refs) i op ⦄ := by
  by_cases hmk : ∃ ks, i = .mkRecord ks
  · obtain ⟨ks, rfl⟩ := hmk
    exact decode_instr_mk_complete HK refs ks henc h pos hp tags lits hroom hroom'
  by_cases hj : ∃ vv tbl d, i = .jmpAct vv tbl d
  · obtain ⟨vv, tbl, d, rfl⟩ := hj
    have hnc : vv ≠ .context := by
      rintro rfl
      simp [toPInstr, Wire.encodeInstr] at henc
    obtain ⟨hE, hsort⟩ := hjmp
    apply spec_mono (decode_instr_jmp_complete hplat refs vv tbl d href hnc henc h pos hp tags lits
      hE hsort)
    rintro ⟨r, lits1⟩ ⟨op, q, rfl, e1, rfl, e3⟩
    exact ⟨op, q, rfl, e1, ⟨List.prefix_refl _, Nat.le_add_right _ _⟩, e3⟩
  · have hmk' : ∀ ks, i ≠ .mkRecord ks := fun ks he => hmk ⟨ks, he⟩
    have hj' : ∀ vv tbl d, i ≠ .jmpAct vv tbl d := fun vv tbl d he => hj ⟨vv, tbl, d, he⟩
    apply spec_mono (decode_instr_core_complete refs i href htag hj' hmk' henc h pos hp lits)
    rintro ⟨r, lits1⟩ ⟨op, q, rfl, e1, rfl, e3⟩
    exact ⟨op, q, rfl, e1, ⟨List.prefix_refl _, Nat.le_add_right _ _⟩, e3⟩

/-! ### The instruction loop -/

theorem decode_instrs_loop_complete (hplat : System.Platform.numBits = 64) (HK : MkRecHyp)
    (refs : Array Ref) (v tags : alloc.vec.Vec Std.U8) (hv : v.val.length ≤ 2^30) :
    ∀ (rest : List Instr) (done : List Instr) (b b' : ByteArray) (ops : alloc.vec.Vec prog.Op)
    (lits : alloc.vec.Vec Std.U8) (pp i n : Std.Usize),
    instrsL b (rest.map (toPInstr refs)) = .ok b' → Pre b' v → pp.val = b.size →
    n.val = i.val + rest.length → ops.length = i.val → (∀ x ∈ rest, RefOk refs x) →
    lits.val.length ≤ pp.val →
    List.Forall₂ (OpR (litAddrs refs) lits) done ops.val →
    (∀ x ∈ rest, TagOk refs tags x) →
    (∀ x ∈ rest, ∀ l : alloc.vec.Vec Std.U8, lits.val <+: l.val → JmpOK refs tags l x) →
    decode.decode_instrs_loop v n tags lits ops pp i ⦃ r lits1 => ∃ ops' q, r = .Ok (ops', q) ∧
      q.val = b'.size ∧ lits.val <+: lits1.val ∧
      lits1.val.length ≤ lits.val.length + (b'.size - b.size) ∧
      List.Forall₂ (OpR (litAddrs refs) lits1) (done ++ rest) ops'.val ⦄
  | [], done, b, b', ops, lits, pp, i, n, henc, h, hp, hn, hops, hrefs, hlen, hrel, htag, hjmp => by
    cases henc
    unfold decode.decode_instrs_loop
    ite_else
    simp only [WP.spec_ok]
    exact ⟨_, _, rfl, by simp [hp], List.prefix_refl _, by simp, by simpa using hrel⟩
  | x :: rest, done, b, b', ops, lits, pp, i, n, henc, h, hp, hn, hops, hrefs, hlen, hrel, htag, hjmp => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    simp at hn
    have h1 : Pre b1 v := h.of_ext (instrsL_ext hr)
    have hb1v := h1.size_le
    have hbb1 := (encodeInstr_ext hb1).size_le
    have hvmax : v.length ≤ Usize.max := v.property
    have hm := usize_max_of hplat
    have hvl : v.length = v.val.length := rfl
    unfold decode.decode_instrs_loop
    ite_then
    apply WP.spec_bind (decode_instr_complete hplat HK refs x (hrefs x List.mem_cons_self) hb1
      h1 pp hp tags lits (htag x List.mem_cons_self) (hjmp x List.mem_cons_self lits (List.prefix_refl _))
      (by omega) (by
        have : v.val.length * (5 + v.val.length) ≤ 2^30 * (5 + 2^30) :=
          Nat.mul_le_mul hv (by omega)
        omega))
    rintro ⟨r, lits1⟩ ⟨op, q, rfl, hq, ⟨hpre, hlen1⟩, hop⟩
    rsimp
    have hl : ops.length < Usize.max := by scalar_tac
    step with alloc.vec.Vec.push_spec ops _ hl as ⟨ops1, hops1⟩
    step as ⟨i1, hi1⟩
    apply spec_mono (decode_instrs_loop_complete hplat HK refs v tags hv rest (done ++ [x]) b1 b' ops1 lits1 q
      i1 n hr h hq (by scalar_tac)
      (by have : ops1.length = ops.length + 1 := by simp [alloc.vec.Vec.length, hops1]
          scalar_tac)
      (fun y hy => hrefs y (List.mem_cons_of_mem _ hy)) (by omega)
      (by rw [hops1]
          exact List.rel_append (hrel.imp fun _ _ h => h.mono hpre) (.cons hop .nil))
      (fun y hy => htag y (List.mem_cons_of_mem _ hy))
      (fun y hy l hl => hjmp y (List.mem_cons_of_mem _ hy) l (hpre.trans hl)))
    rintro ⟨r, lits2⟩ ⟨ops', q', rfl, e1, e2, e2', e3⟩
    have hbb : b.size ≤ b1.size := (encodeInstr_ext hb1).size_le
    have hb1b' : b1.size ≤ b'.size := (instrsL_ext hr).size_le
    exact ⟨ops', q', rfl, e1, hpre.trans e2, by omega, by simpa using e3⟩

/-! ### `scan_lits` -/

theorem lit_end_str (hplat : System.Platform.numBits = 64) (lits : alloc.vec.Vec Std.U8) (o : Std.Usize)
    (s : String) (P Q : List UInt8)
    (hb : lits.val.map toU8 = P ++ (litBytes (.str s) ++ Q)) (ho : o.val = P.length)
    (hl : lits.length ≤ 2^30) :
    decode.lit_end lits o ⦃ r => ∃ e, r = .Ok e ∧ e.val = o.val + (litBytes (.str s)).length ⦄ := by
  have hm := usize_max_of hplat
  have hbl : (toBytes lits).data.toList = P ++ (litBytes (.str s) ++ Q) := by rw [toBytes_toList, hb]
  have hX : litBytes (.str s) = TAG_STR :: (le32 (utf8 s).length.toUInt32 ++ utf8 s) := rfl
  have hL : (litBytes (.str s)).length = 5 + (utf8 s).length := by
    rw [hX]; simp [le32_length]; omega
  have hlenL : lits.val.length = P.length + (5 + (utf8 s).length) + Q.length := by
    have := congrArg List.length hb; simp [hL] at this; omega
  have hlen' : lits.length = lits.val.length := rfl
  have hsl : (utf8 s).length < 2^32 := by omega
  have htagb : readU8 (toBytes lits) o.val = TAG_STR := by
    rw [ho]; apply readU8_split (Q := le32 (utf8 s).length.toUInt32 ++ (utf8 s ++ Q))
    rw [hbl, hX]; simp
  have hn32 : readU32 (toBytes lits) (o.val + 1) = (utf8 s).length.toUInt32 := by
    have : (toBytes lits).data.toList = (P ++ [TAG_STR]) ++ (le32 (utf8 s).length.toUInt32 ++ (utf8 s ++ Q)) := by
      rw [hbl, hX]; simp
    have e := readU32_split this
    simpa [ho] using e
  have hbytes : ((lits.val.drop (o.val + 5)).take (utf8 s).length).map toU8 = utf8 s := by
    have h2 : (toBytes lits).data.toList = (P ++ [TAG_STR] ++ le32 (utf8 s).length.toUInt32) ++ (utf8 s ++ Q) := by
      rw [hbl, hX]; simp
    have e := bytesAt_split h2
    rw [bytesAt_toBytes] at e
    simpa [ho, le32_length] using e
  unfold decode.lit_end
  step as ⟨t, ht⟩
  have ht' : t = mem.TAG_STR := by
    apply toU8_inj
    rw [toU8_TAG_STR, ← htagb, readU8, toBytes_get! lits o.val (by omega), ht]
  subst ht'
  simp only [↓reduceIte]
  step as ⟨i, hi, hi'⟩
  ite_else
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2, hi2'⟩
  step as ⟨n, hn⟩
  have hn32' : n.val = (utf8 s).length := by
    have e := hi2 (by omega)
    rw [hi1, hn32] at e
    have e2 := congrArg UInt32.toNat e
    rw [toU32_toNat] at e2
    rw [hn, U32.cast_Usize_val_eq, e2]
    exact UInt32.toNat_ofNat_of_lt' hsl
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4, hi4'⟩
  ite_else
  have hu : ((lits.val.drop i3.val).take n.val).map toU8 = utf8 s := by
    rw [hi3, hn32']; exact hbytes
  apply WP.spec_bind (utf8_ok_enc lits i3 n s hu (by omega))
  intro b hb
  subst hb
  simp only [↓reduceIte]
  step as ⟨i5, hi5⟩
  exact ⟨_, rfl, by rw [hi5, hi3, hn32', hL]; omega⟩

theorem lit_end_uid (hplat : System.Platform.numBits = 64) (lits : alloc.vec.Vec Std.U8) (o : Std.Usize)
    (u : EntityUID) (P Q : List UInt8)
    (hb : lits.val.map toU8 = P ++ (litBytes (.uid u) ++ Q)) (ho : o.val = P.length)
    (hl : lits.length ≤ 2^30) :
    decode.lit_end lits o ⦃ r => ∃ e, r = .Ok e ∧ e.val = o.val + (litBytes (.uid u)).length ⦄ := by
  have hm := usize_max_of hplat
  have hbl : (toBytes lits).data.toList = P ++ (litBytes (.uid u) ++ Q) := by rw [toBytes_toList, hb]
  set ty := encName u.ty with hty
  have hX : litBytes (.uid u) = TAG_UID :: (le32 (utf8 ty).length.toUInt32 ++ utf8 ty ++
      le32 (utf8 u.eid).length.toUInt32 ++ utf8 u.eid) := rfl
  have hL : (litBytes (.uid u)).length = 9 + (utf8 ty).length + (utf8 u.eid).length := by
    rw [hX]; simp [le32_length]; omega
  have hlenL : lits.val.length = P.length + (9 + (utf8 ty).length + (utf8 u.eid).length) + Q.length := by
    have := congrArg List.length hb; simp [hL] at this; omega
  have hlen' : lits.length = lits.val.length := rfl
  have hsl : (utf8 ty).length < 2^32 := by omega
  have hse : (utf8 u.eid).length < 2^32 := by omega
  have htagb : readU8 (toBytes lits) o.val = TAG_UID := by
    rw [ho]; apply readU8_split (Q := le32 (utf8 ty).length.toUInt32 ++ utf8 ty ++
      le32 (utf8 u.eid).length.toUInt32 ++ utf8 u.eid ++ Q)
    rw [hbl, hX]; simp
  have htl32 : readU32 (toBytes lits) (o.val + 1) = (utf8 ty).length.toUInt32 := by
    have : (toBytes lits).data.toList = (P ++ [TAG_UID]) ++ (le32 (utf8 ty).length.toUInt32 ++
        (utf8 ty ++ le32 (utf8 u.eid).length.toUInt32 ++ utf8 u.eid ++ Q)) := by
      rw [hbl, hX]; simp
    have e := readU32_split this
    simpa [ho] using e
  have htybytes : ((lits.val.drop (o.val + 5)).take (utf8 ty).length).map toU8 = utf8 ty := by
    have h2 : (toBytes lits).data.toList = (P ++ [TAG_UID] ++ le32 (utf8 ty).length.toUInt32) ++
        (utf8 ty ++ (le32 (utf8 u.eid).length.toUInt32 ++ utf8 u.eid ++ Q)) := by
      rw [hbl, hX]; simp
    have e := bytesAt_split h2
    rw [bytesAt_toBytes] at e
    simpa [ho, le32_length] using e
  have hel32 : readU32 (toBytes lits) (o.val + 5 + (utf8 ty).length) = (utf8 u.eid).length.toUInt32 := by
    have : (toBytes lits).data.toList = (P ++ [TAG_UID] ++ le32 (utf8 ty).length.toUInt32 ++ utf8 ty) ++
        (le32 (utf8 u.eid).length.toUInt32 ++ (utf8 u.eid ++ Q)) := by
      rw [hbl, hX]; simp
    have e := readU32_split this
    have hidx : (P ++ [TAG_UID] ++ le32 (utf8 ty).length.toUInt32 ++ utf8 ty).length =
        o.val + 5 + (utf8 ty).length := by simp [le32_length, ho]; omega
    rw [hidx] at e; exact e
  have heidbytes : ((lits.val.drop (o.val + 9 + (utf8 ty).length)).take (utf8 u.eid).length).map toU8 =
      utf8 u.eid := by
    have h2 : (toBytes lits).data.toList = (P ++ [TAG_UID] ++ le32 (utf8 ty).length.toUInt32 ++ utf8 ty ++
        le32 (utf8 u.eid).length.toUInt32) ++ (utf8 u.eid ++ Q) := by
      rw [hbl, hX]; simp
    have e := bytesAt_split h2
    rw [bytesAt_toBytes] at e
    have hh : (P ++ [TAG_UID] ++ le32 (utf8 ty).length.toUInt32 ++ utf8 ty ++
        le32 (utf8 u.eid).length.toUInt32).length = o.val + 9 + (utf8 ty).length := by
      simp [le32_length, ho]; omega
    rw [hh] at e
    exact e
  unfold decode.lit_end
  step as ⟨t, ht⟩
  have ht' : t ≠ mem.TAG_STR ∧ t = mem.TAG_UID := by
    have : t = mem.TAG_UID := by
      apply toU8_inj
      rw [toU8_TAG_UID, ← htagb, readU8, toBytes_get! lits o.val (by omega), ht]
    refine ⟨?_, this⟩
    rw [this]
    intro h
    have := congrArg toU8 h
    rw [toU8_TAG_UID, toU8_TAG_STR] at this
    simp [TAG_UID, TAG_STR] at this
  obtain ⟨hne, rfl⟩ := ht'
  simp only [hne, ↓reduceIte]
  step as ⟨i, hi, hi'⟩
  ite_else
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2, hi2'⟩
  step as ⟨tl, htl⟩
  have htl' : tl.val = (utf8 ty).length := by
    have e := hi2 (by omega)
    rw [hi1, htl32] at e
    have e2 := congrArg UInt32.toNat e
    rw [toU32_toNat] at e2
    rw [htl, U32.cast_Usize_val_eq, e2]
    exact UInt32.toNat_ofNat_of_lt' hsl
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4, hi4'⟩
  ite_else
  have hu : ((lits.val.drop i3.val).take tl.val).map toU8 = utf8 ty := by
    rw [hi3, htl']; exact htybytes
  apply WP.spec_bind (utf8_ok_enc lits i3 tl ty hu (by omega))
  intro b hb
  subst hb
  simp only [↓reduceIte]
  step as ⟨p, hp⟩
  step as ⟨i5, hi5, hi5'⟩
  ite_else
  step as ⟨i6, hi6, hi6'⟩
  step as ⟨el, hel⟩
  have hel' : el.val = (utf8 u.eid).length := by
    have e := hi6 (by omega)
    have hpv : p.val = o.val + 5 + (utf8 ty).length := by rw [hp, hi3, htl']
    rw [hpv, hel32] at e
    have e2 := congrArg UInt32.toNat e
    rw [toU32_toNat] at e2
    rw [hel, U32.cast_Usize_val_eq, e2]
    exact UInt32.toNat_ofNat_of_lt' hse
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8, hi8'⟩
  ite_else
  have hu2 : ((lits.val.drop i7.val).take el.val).map toU8 = utf8 u.eid := by
    have hpv : p.val = o.val + 5 + (utf8 ty).length := by rw [hp, hi3, htl']
    rw [hi7, hel', hpv]
    have : o.val + 5 + (utf8 ty).length + 4 = o.val + 9 + (utf8 ty).length := by omega
    rw [this]; exact heidbytes
  apply WP.spec_bind (utf8_ok_enc lits i7 el u.eid hu2 (by omega))
  intro b hb
  subst hb
  simp only [↓reduceIte]
  step as ⟨i9, hi9⟩
  exact ⟨_, rfl, by rw [hi9, hi7, hel', hp, hi3, htl', hL]; omega⟩

theorem ipFields_range (ip : IPAddr) :
    ((ipFields ip).1 = false ∧ (ipFields ip).2.1.toNat ≤ 32) ∨
    ((ipFields ip).1 = true ∧ (ipFields ip).2.1.toNat ≤ 128) := by
  cases ip with
  | V4 c =>
    left
    refine ⟨rfl, ?_⟩
    simp only [ipFields]
    have : c.pre.toNat ≤ 32 := by
      cases hp : c.pre with
      | none => simp [Ext.IPAddr.IPNetPrefix.toNat, Ext.IPAddr.ADDR_SIZE, Ext.IPAddr.V4_WIDTH]
      | some bv =>
        have := bv.isLt
        simp only [Ext.IPAddr.V4_WIDTH] at this
        simp only [Ext.IPAddr.IPNetPrefix.toNat]
        omega
    rw [Nat.toUInt8, UInt8.toNat_ofNat']
    omega
  | V6 c =>
    right
    refine ⟨rfl, ?_⟩
    simp only [ipFields]
    have : c.pre.toNat ≤ 128 := by
      cases hp : c.pre with
      | none => simp [Ext.IPAddr.IPNetPrefix.toNat, Ext.IPAddr.ADDR_SIZE, Ext.IPAddr.V6_WIDTH]
      | some bv =>
        have := bv.isLt
        simp only [Ext.IPAddr.V6_WIDTH] at this
        simp only [Ext.IPAddr.IPNetPrefix.toNat]
        omega
    rw [Nat.toUInt8, UInt8.toNat_ofNat']
    omega

theorem tagIp_ne : mem.TAG_IP ≠ mem.TAG_STR ∧ mem.TAG_IP ≠ mem.TAG_UID := by
  constructor <;> intro h <;> have := congrArg toU8 h <;>
    simp [toU8_TAG_IP, toU8_TAG_STR, toU8_TAG_UID, TAG_IP, TAG_STR, TAG_UID] at this

theorem lit_end_ip (hplat : System.Platform.numBits = 64) (lits : alloc.vec.Vec Std.U8) (o : Std.Usize)
    (ip : IPAddr) (P Q : List UInt8)
    (hb : lits.val.map toU8 = P ++ (litBytes (.ip ip) ++ Q)) (ho : o.val = P.length)
    (hl : lits.length ≤ 2^30) :
    decode.lit_end lits o ⦃ r => ∃ e, r = .Ok e ∧ e.val = o.val + (litBytes (.ip ip)).length ⦄ := by
  have hm := usize_max_of hplat
  have hbl : (toBytes lits).data.toList = P ++ (litBytes (.ip ip) ++ Q) := by rw [toBytes_toList, hb]
  have hL : (litBytes (.ip ip)).length = 19 := by
    simp [DecodeLits.litBytes, KernelProofs.ipBytes_length]
  have hlenL : lits.val.length = P.length + 19 + Q.length := by
    have := congrArg List.length hb; simp [hL] at this; omega
  have hlen' : lits.length = lits.val.length := rfl
  obtain ⟨v6, pre, hi, lo, hfields⟩ : ∃ v6 pre hi lo, ipFields ip = (v6, pre, hi, lo) := ⟨_, _, _, _, rfl⟩
  have hrange := ipFields_range ip
  rw [hfields] at hrange
  have hX : litBytes (.ip ip) = TAG_IP :: ([if v6 then 1 else 0, pre] ++ le64 hi ++ le64 lo) := by
    simp only [DecodeLits.litBytes, KernelProofs.ipBytes, hfields]
  have htagb : readU8 (toBytes lits) o.val = TAG_IP := by
    rw [ho]; apply readU8_split (Q := ([if v6 then 1 else 0, pre] ++ le64 hi ++ le64 lo) ++ Q)
    rw [hbl, hX]; simp
  have hv6b : readU8 (toBytes lits) (o.val + 1) = if v6 then 1 else 0 := by
    have : (toBytes lits).data.toList = (P ++ [TAG_IP]) ++ ((if v6 then 1 else 0) :: ([pre] ++ le64 hi ++ le64 lo ++ Q)) := by
      rw [hbl, hX]; simp
    have e := readU8_split this
    simpa [ho] using e
  have hpreb : readU8 (toBytes lits) (o.val + 2) = pre := by
    have : (toBytes lits).data.toList = (P ++ [TAG_IP, if v6 then 1 else 0]) ++ (pre :: (le64 hi ++ le64 lo ++ Q)) := by
      rw [hbl, hX]; simp
    have e := readU8_split this
    simpa [ho] using e
  unfold decode.lit_end
  step as ⟨t, ht⟩
  have ht' : t = mem.TAG_IP := by
    apply toU8_inj
    rw [toU8_TAG_IP, ← htagb, readU8, toBytes_get! lits o.val (by omega), ht]
  subst ht'
  simp only [tagIp_ne.1, tagIp_ne.2, ↓reduceIte]
  step as ⟨i, hi, hi'⟩
  ite_else
  step as ⟨i1, hi1⟩
  step as ⟨v6', hv6'⟩
  step as ⟨i2, hi2⟩
  step as ⟨pre', hpre'⟩
  have hv6v : toU8 v6' = if v6 then 1 else 0 := by
    have e : toU8 v6' = readU8 (toBytes lits) i1.val := by
      rw [readU8, toBytes_get! lits i1.val (by omega), hv6']
    rw [hi1] at e; rw [e, hv6b]
  have hprev : toU8 pre' = pre := by
    have e : toU8 pre' = readU8 (toBytes lits) i2.val := by
      rw [readU8, toBytes_get! lits i2.val (by omega), hpre']
    rw [hi2] at e; rw [e, hpreb]
  have hpn : pre'.val = pre.toNat := toU8_val hprev
  have hvn : v6'.val = if v6 then 1 else 0 := by
    have := toU8_val hv6v
    cases v6 <;> simpa using this
  cases hv : v6 with
  | false =>
    have h0 : v6'.val = 0 := by rw [hvn, hv]; rfl
    have hne : ¬ v6' = 1#u8 := by intro h; subst h; simp at h0
    have hle : ¬ v6' > 1#u8 := by scalar_tac
    have hp32 : pre.toNat ≤ 32 := by rcases hrange with ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all
    simp only [hne, ↓reduceIte, hle]
    simp only [bind_ok, lift]
    have hpm : ¬ pre' > 32#u8 := by scalar_tac
    simp only [hpm, ↓reduceIte]
    step as ⟨i3, hi3⟩
    exact ⟨_, rfl, by rw [hi3, hL]⟩
  | true =>
    have h1 : v6'.val = 1 := by rw [hvn, hv]; rfl
    have he : v6' = 1#u8 := by apply (UScalar.eq_equiv _ _).mpr; simpa using h1
    have hle : ¬ v6' > 1#u8 := by scalar_tac
    have hp128 : pre.toNat ≤ 128 := by rcases hrange with ⟨h, _⟩ | ⟨_, h⟩ <;> simp_all
    simp only [he, ↓reduceIte, hle]
    have hle' : ¬ (1#u8) > 1#u8 := by decide
    simp only [hle', ↓reduceIte, bind_ok, lift]
    have hpm : ¬ pre' > 128#u8 := by scalar_tac
    simp only [hpm, ↓reduceIte]
    step as ⟨i3, hi3⟩
    exact ⟨_, rfl, by rw [hi3, hL]⟩

theorem lit_end_complete (hplat : System.Platform.numBits = 64) (lits : alloc.vec.Vec Std.U8)
    (o : Std.Usize) (lit : Cedarx.Lit) (P Q : List UInt8)
    (hb : lits.val.map toU8 = P ++ (litBytes lit ++ Q)) (ho : o.val = P.length)
    (hl : lits.length ≤ 2^30) :
    decode.lit_end lits o ⦃ r => ∃ e, r = .Ok e ∧ e.val = o.val + (litBytes lit).length ⦄ := by
  cases lit with
  | str s => exact lit_end_str hplat lits o s P Q hb ho hl
  | uid u => exact lit_end_uid hplat lits o u P Q hb ho hl
  | ip net => exact lit_end_ip hplat lits o net P Q hb ho hl

theorem scan_lits_loop_complete (hplat : System.Platform.numBits = 64) (lits : alloc.vec.Vec Std.U8)
    (hl : lits.length ≤ 2^30) :
    ∀ (ls : List Cedarx.Lit) (P : List UInt8) (tags : alloc.vec.Vec Std.U8) (o : Std.Usize),
    lits.val.map toU8 = P ++ ls.flatMap litBytes → o.val = P.length →
    tags.val.length = lits.val.length →
    decode.scan_lits_loop lits tags o ⦃ r => ∃ tags', r = .Ok tags' ∧
      tags'.val.length = tags.val.length ∧
      (∀ j, (¬ ∃ ls₁ l ls₂, ls = ls₁ ++ l :: ls₂ ∧ j = P.length + (ls₁.flatMap litBytes).length) →
        tags'.val[j]? = tags.val[j]?) ∧
      (∀ ls₁ l ls₂, ls = ls₁ ++ l :: ls₂ →
        tags'.val[P.length + (ls₁.flatMap litBytes).length]? =
          lits.val[P.length + (ls₁.flatMap litBytes).length]?) ⦄ := by
  intro ls
  induction ls with
  | nil =>
    intro P tags o hb ho ht
    rw [decode.scan_lits_loop.eq_1]
    dsimp only
    have hlen : lits.val.length = P.length := by
      have := congrArg List.length hb; simpa using this
    split
    · rename_i hlt
      exfalso
      have : o.val < lits.val.length := by simpa [alloc.vec.Vec.len] using hlt
      omega
    · simp only [WP.spec_ok]
      refine ⟨tags, rfl, rfl, fun _ _ => rfl, ?_⟩
      intro ls₁ l ls₂ h
      exact absurd h (by simp)
  | cons l ls ih =>
    intro P tags o hb ho ht
    rw [decode.scan_lits_loop.eq_1]
    dsimp only
    have hb' : lits.val.map toU8 = P ++ (litBytes l ++ ls.flatMap litBytes) := by
      simpa [List.flatMap_cons, List.append_assoc] using hb
    have hbl : 0 < (litBytes l).length := by cases l <;> simp [DecodeLits.litBytes]
    have hlenL : lits.val.length = P.length + (litBytes l).length + (ls.flatMap litBytes).length := by
      have := congrArg List.length hb'; simp only [List.length_map, List.length_append] at this; omega
    split
    · rename_i hlt
      have hol : o.val < lits.length := by simpa [alloc.vec.Vec.len] using hlt
      apply WP.spec_bind (lit_end_complete hplat lits o l P (ls.flatMap litBytes) hb' ho hl)
      rintro r ⟨e, rfl, he⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hlo : o.val < lits.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hto : o.val < tags.val.length := by omega
      rw [idx_some (List.getElem?_eq_getElem hlo), bind_ok, idx_mut_of hto, bind_ok]
      simp only [uncurry_apply_pair]
      have hb2 : lits.val.map toU8 = (P ++ litBytes l) ++ ls.flatMap litBytes := by
        rw [hb']; simp [List.append_assoc]
      apply spec_mono (ih (P ++ litBytes l) (alloc.vec.Vec.set tags o lits.val[o.val]) e hb2
        (by rw [he, ho]; simp) (by simp [alloc.vec.Vec.set_val_eq]; omega))
      rintro r ⟨tags', rfl, hlen', H1, H2⟩
      refine ⟨tags', rfl, by simpa using hlen', ?_, ?_⟩
      · intro j hj
        have hjn : j ≠ o.val := by
          intro h; apply hj; exact ⟨[], l, ls, by simp, by simp [ho, h]⟩
        have hj' : ¬ ∃ ls₁ l' ls₂, ls = ls₁ ++ l' :: ls₂ ∧
            j = (P ++ litBytes l).length + (ls₁.flatMap litBytes).length := by
          rintro ⟨ls₁, l', ls₂, h1, h2⟩
          apply hj
          exact ⟨l :: ls₁, l', ls₂, by simp [h1], by simp [h2]; omega⟩
        rw [H1 j hj']
        simp [alloc.vec.Vec.set_val_eq, List.getElem?_set, Ne.symm hjn]
      · intro ls₁ l' ls₂ hls
        cases ls₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hls
          obtain ⟨rfl, rfl⟩ := hls
          have hj' : ¬ ∃ ls₁ l'' ls₂, ls = ls₁ ++ l'' :: ls₂ ∧
              o.val = (P ++ litBytes l).length + (ls₁.flatMap litBytes).length := by
            rintro ⟨ls₁, l'', ls₂, h1, h2⟩
            simp at h2; omega
          have e0 : P.length + (List.flatMap litBytes []).length = o.val := by simp [ho]
          rw [e0, H1 o.val hj']
          simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hto]
          rw [List.getElem?_eq_getElem hlo]
        | cons a ls₁ =>
          simp only [List.cons_append, List.cons.injEq] at hls
          obtain ⟨rfl, hls⟩ := hls
          have := H2 ls₁ l' ls₂ hls
          simpa [List.append_assoc, Nat.add_assoc] using this
    · exfalso
      rename_i hge
      have : ¬ o.val < lits.val.length := by simpa [alloc.vec.Vec.len] using hge
      omega

/-- `scan_lits` accepts the arena of `ls` and tags the start of every literal with its byte. -/
theorem scan_lits_complete (hplat : System.Platform.numBits = 64) (lits : alloc.vec.Vec Std.U8)
    (ls : List Cedarx.Lit) (hb : lits.val.map toU8 = ls.flatMap litBytes)
    (hl : lits.length ≤ 2^30) :
    decode.scan_lits lits ⦃ r => ∃ tags, r = .Ok tags ∧ tags.val.length = lits.val.length ∧
      ∀ ls₁ l ls₂, ls = ls₁ ++ l :: ls₂ →
        tags.val[(ls₁.flatMap litBytes).length]? = lits.val[(ls₁.flatMap litBytes).length]? ⦄ := by
  unfold decode.scan_lits
  dsimp only
  apply WP.spec_bind (DecodeInstr.no_tags_spec (alloc.vec.Vec.len lits))
  intro tags ht
  have hlen : tags.val.length = lits.val.length := by
    have e : (alloc.vec.Vec.len lits).val = lits.val.length := by
      simp [alloc.vec.Vec.len]
    have : tags.length = tags.val.length := rfl
    omega
  apply spec_mono (scan_lits_loop_complete hplat lits hl ls [] tags 0#usize (by simpa using hb)
    (by simp) hlen)
  rintro r ⟨tags', rfl, hlen', H1, H2⟩
  refine ⟨tags', rfl, by omega, fun ls₁ l ls₂ h => ?_⟩
  simpa using H2 ls₁ l ls₂ h

theorem grow {b b' : ByteArray} {x : UInt8} (h : BExt (pushU8 b x) b') : b.size + 1 ≤ b'.size := by
  have := h.size_le; simpa [size_pushU8] using this

theorem encodeInstr_pos {b b' : ByteArray} {pi : PInstr} (h : Wire.encodeInstr b pi = .ok b') :
    b.size + 1 ≤ b'.size := by
  by_cases hj : ∃ v tbl d, pi = .jmpact v tbl d
  · obtain ⟨v, tbl, d, rfl⟩ := hj
    cases v
    case context => simp [Wire.encodeInstr] at h
    all_goals
      simp only [Wire.encodeInstr] at h
      obtain ⟨a, ha, hr⟩ := except_bind_ok h
      obtain ⟨c, hc, hr2⟩ := except_bind_ok hr
    case action =>
      exact grow (((u32_ext ha).trans (entries_ext hc)).trans (u32_ext hr2))
    all_goals
      exact grow ((((BExt.pushU8 _ _).trans (u32_ext ha)).trans (entries_ext hc)).trans (u32_ext hr2))
  cases pi <;> first | exact absurd ⟨_, _, _, rfl⟩ hj | skip
  case errhlt e =>
    simp only [Wire.encodeInstr] at h
    split at h
    · simp only [Except.ok.injEq] at h; subst h
      simp [size_pushU8]
    · cases h
  all_goals simp only [Wire.encodeInstr, Except.ok.injEq] at h
  all_goals first
    | (subst h; simp [size_pushU8, size_pushU32, pushI64, size_pushU64]; try omega)
    | exact grow (u32_ext h)
    | exact grow (str_ext h)
    | exact grow (pattern_ext h)
    | exact grow (strs_ext h)
    | exact grow (optStrs_ext h)
    | (obtain ⟨a, ha, hr⟩ := except_bind_ok h
       exact grow ((str_ext ha).trans (u32_ext hr)))

theorem instrsL_size : ∀ {b b' : ByteArray} {is : List PInstr}, instrsL b is = .ok b' →
    b.size + is.length ≤ b'.size
  | b, b', [], h => by cases h; simp
  | b, b', i :: is, h => by
    obtain ⟨a, ha, hr⟩ := except_bind_ok h
    have h1 := encodeInstr_pos ha
    have h2 := instrsL_size hr
    simp only [List.length_cons]; omega

end KernelProofs.DecodeComplete
