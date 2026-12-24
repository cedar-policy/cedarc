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

import CedarxKernel
import CedarxProofs.Readers
import CedarxProofs.Utf8
import CedarxProofs.Run
import CedarxProofs.Like
import CedarxProofs.Heights
import CedarxSpec.Exec.Wire
import CedarcSpec.Exec.Authorizer
import CedarxSpec.Thm.VM.ByteLemmas

/-!
# The kernel decoder inverts the Lean encoder: the instruction stream

`decode.rs` reads what `encodeProgram` (`CedarxSpec/Exec/Wire.lean`) writes. All statements are about the
decoder's input `v : Vec U8` and the bytes `X` of an encoded piece through `Pre X v` (the bytes
of `X` are a prefix of `v`): every encoder only appends (`BExt`, `Mem.lean`), so the bytes of each encoded
piece are a prefix of the whole compiled policy set. `toVec X` is the input made of `X` (`pre_toVec`,
`toBytes_toVec`).

* Readers: `rd_byte_enc`, `rd_word_enc`, `rd_i64_enc`, `rd_count_enc` (`pushU8`/`pushU32`/
  `pushI64`), `rd_str_enc`, `rd_string_enc` (`Wire.str`: the bytes are `utf8 s`), `rd_chain_enc`
  (`Wire.strs`), `rd_pattern_loop_enc` (`Wire.pattern`, `Like.PatCorr`), `rd_keys_loop_enc`
  (`Wire.optStrs` of `keepFirst [] ks`: `KeysDecoded`), `rd_ref_enc`.
* Completeness facts asked for alongside: `utf8_ok_enc` (`Utf8.lean`: `utf8_ok` accepts `utf8 s`) and
  `is_scalar_char` (`is_scalar` accepts every `Char`). The soundness statements below do not use
  them.
* `decode_instr_enc`: one instruction `encodeInstr b (toPInstr refs i)` decodes to an `op` with
  `OpRel li (litAddrs refs) i op` for every final literal segment `li`
  extending the arena; the arena grows by at most the bytes of the instruction.
* `decode_program_enc`: if `decode_program` returns `Ok (rp, q)` on the bytes of
  `encodeProgram b ⟨id, effect, (toPacked c).1, (toPacked c).2⟩`, then `WfP rp`,
  `ProgSim c rp (litAddrs (seedLits c.lits).2)`, `q` is the end of the program, the arena of
  `toPacked c` is a prefix of `rp.lits`, and `rp.lits` has at most `SEG_MAX` bytes.

The statements here take two hypotheses: `MkRecHyp` (the spec of `rd_mkrec`) and `RefOk`
(literal indices of `pushStr`/`pushUid`/`pushIp` are in the table). `Decode.lean` proves both
(`Decode.mkRecHyp`, `Decode.compile_refOk`). All statements are `⦃ ⦄` specs, so they also say
the decoder does not panic or diverge on these inputs; `scan_lits_spec` proves this for
`scan_lits`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec

namespace CedarxProofs.DecodeInstr

/-! ### The private encoders of `CedarxSpec/Exec/Wire.lean`

`u32`, `str`, `pattern`, `strs` and `optStrs` are private to `CedarxSpec.Exec.Wire`;
`wire% f` names `f` and `wire_delta f` unfolds it in the goal. -/

open Lean Elab Meta in
private def wireN (i : Lean.Name) : Lean.Name :=
  (Lean.Name.mkNum `_private.CedarxSpec.Exec.Wire 0) ++
    `Cedarx.Packed.Wire ++ i

open Lean Elab Meta in
elab "wire%" i:ident : term => return mkConst (wireN i.getId)

open Lean Elab Meta Tactic in
elab "wire_delta" i:ident : tactic => Lean.Elab.Tactic.deltaTarget #[wireN i.getId]

theorem u32_ok {b b' : ByteArray} {n : Nat} (h : (wire% u32) b n = .ok b') :
    n < 2^32 ∧ b' = pushU32 b n.toUInt32 := by
  revert h; wire_delta u32
  split
  · intro h; cases h; exact ⟨by omega, rfl⟩
  · intro h; cases h

theorem str_ok {b b' : ByteArray} {s : String} (h : (wire% str) b s = .ok b') :
    s.toUTF8.size < 2^32 ∧ b' = pushBytes (pushU32 b s.toUTF8.size.toUInt32) s.toUTF8 := by
  revert h; wire_delta str
  intro h
  cases hu : (wire% u32) b s.toUTF8.size with
  | error e => simp only [Bind.bind, Except.bind, hu] at h; cases h
  | ok b1 =>
    simp only [Bind.bind, Except.bind, hu] at h
    obtain ⟨h1, rfl⟩ := u32_ok hu
    cases h
    exact ⟨h1, rfl⟩

/-! ### Prefixes of the input -/

/-- The bytes of `X` are a prefix of `v`. -/
def Pre (X : ByteArray) (v : alloc.vec.Vec Std.U8) : Prop :=
  X.data.toList <+: v.val.map toU8

theorem Pre.size_le {X : ByteArray} {v : alloc.vec.Vec Std.U8} (h : Pre X v) :
    X.size ≤ v.length := by
  have h1 := h.length_le
  rw [List.length_map, Array.length_toList, ByteArray.size_data] at h1
  exact h1

theorem Pre.getElem {X : ByteArray} {v : alloc.vec.Vec Std.U8} (h : Pre X v) {i : Nat}
    (hi : i < X.size) : ∃ hv : i < v.val.length, toU8 v.val[i] = X.data[i]'(by
      rw [ByteArray.size_data]; exact hi) := by
  have hl := h.size_le
  have hv : i < v.val.length := Nat.lt_of_lt_of_le hi hl
  refine ⟨hv, ?_⟩
  obtain ⟨r, hr⟩ := h
  have := congrArg (fun l => l[i]?) hr
  have hi' : i < X.data.toList.length := by
    rw [Array.length_toList, ByteArray.size_data]; exact hi
  rw [List.getElem?_append_left hi', List.getElem?_map, List.getElem?_eq_getElem hv,
    Array.getElem?_toList, Array.getElem?_eq_getElem] at this
  exact (Option.some.inj this).symm

theorem Pre.get! {X : ByteArray} {v : alloc.vec.Vec Std.U8} (h : Pre X v) {i : Nat}
    (hi : i < X.size) : (toBytes v).get! i = X.get! i := by
  obtain ⟨hv, he⟩ := h.getElem hi
  rw [toBytes_get! _ _ hv, he]
  simp only [ByteArray.get!]
  rw [getElem!_pos X.data i (by rw [ByteArray.size_data]; exact hi)]

/-- `X ++ Y` has `X` as prefix. -/
theorem Pre.of_append {X Y : ByteArray} {v : alloc.vec.Vec Std.U8} (h : Pre (X ++ Y) v) :
    Pre X v := by
  refine List.IsPrefix.trans ?_ h
  rw [ByteArray.data_append, Array.toList_append]
  exact List.prefix_append _ _

theorem Pre.trans {X Y : ByteArray} {v : alloc.vec.Vec Std.U8} (hXY : X.data.toList <+: Y.data.toList)
    (h : Pre Y v) : Pre X v := hXY.trans h

/-- A `ByteArray` as the decoder's input (truncated at `Usize.max` bytes); the inverse of
    `toBytes` (`toBytes_toVec`). -/
def toVec (X : ByteArray) : alloc.vec.Vec Std.U8 :=
  alloc.vec.Vec.from ((X.data.toList.map (fun x : UInt8 => (⟨x.toBitVec⟩ : Std.U8))).take Usize.max)
    (by simp)

theorem toVec_val (X : ByteArray) : (toVec X).val =
    (X.data.toList.map (fun x : UInt8 => (⟨x.toBitVec⟩ : Std.U8))).take Usize.max := by
  simp [toVec, alloc.vec.Vec.from_val]

theorem toVec_map (X : ByteArray) (h : X.size ≤ Usize.max) :
    (toVec X).val.map toU8 = X.data.toList := by
  rw [toVec_val, List.take_of_length_le (by simpa [ByteArray.size_data] using h)]
  simp [Function.comp_def, toU8]

theorem toBytes_toVec (X : ByteArray) (h : X.size ≤ Usize.max) : toBytes (toVec X) = X := by
  simp only [toBytes, toVec_map X h]

theorem pre_toVec (X : ByteArray) (h : X.size ≤ Usize.max) : Pre X (toVec X) := by
  rw [Pre, toVec_map X h]

theorem readU32_pre {X : ByteArray} {v : alloc.vec.Vec Std.U8} (h : Pre X v) {o : Nat}
    (ho : o + 4 ≤ X.size) : readU32 (toBytes v) o = readU32 X o := by
  simp only [readU32, h.get! (show o < X.size by omega), h.get! (show o + 1 < X.size by omega),
    h.get! (show o + 2 < X.size by omega), h.get! (show o + 3 < X.size by omega)]

theorem readU64_pre {X : ByteArray} {v : alloc.vec.Vec Std.U8} (h : Pre X v) {o : Nat}
    (ho : o + 8 ≤ X.size) : readU64 (toBytes v) o = readU64 X o := by
  simp only [readU64, h.get! (show o < X.size by omega), h.get! (show o + 1 < X.size by omega),
    h.get! (show o + 2 < X.size by omega), h.get! (show o + 3 < X.size by omega),
    h.get! (show o + 4 < X.size by omega), h.get! (show o + 5 < X.size by omega),
    h.get! (show o + 6 < X.size by omega), h.get! (show o + 7 < X.size by omega)]

/-! ### The encoders as recursive functions -/

def patL : ByteArray → Pattern → Except String ByteArray
  | b, [] => .ok b
  | b, .star :: p => patL (pushU8 b 0) p
  | b, .justChar c :: p => ((wire% u32) (pushU8 b 1) c.val.toNat).bind (fun b => patL b p)

def strsL : ByteArray → List String → Except String ByteArray
  | b, [] => .ok b
  | b, s :: ss => ((wire% str) b s).bind (fun b => strsL b ss)

def optL : ByteArray → List (Option String) → Except String ByteArray
  | b, [] => .ok b
  | b, none :: ks => optL (pushU8 b 0) ks
  | b, some s :: ks => ((wire% str) (pushU8 b 1) s).bind (fun b => optL b ks)

theorem pattern_eq (b : ByteArray) (p : Pattern) :
    (wire% pattern) b p = ((wire% u32) b p.length).bind (fun b => patL b p) := by
  wire_delta pattern
  cases (wire% u32) b p.length with
  | error e => rfl
  | ok b =>
    simp only [Bind.bind, Except.bind]
    induction p generalizing b with
    | nil => rfl
    | cons e p ih =>
      cases e with
      | star => simp only [List.forIn_cons, patL]; exact ih _
      | justChar c =>
        simp only [List.forIn_cons, patL]
        cases (wire% u32) (pushU8 b 1) c.val.toNat with
        | error e => rfl
        | ok b' => exact ih b'

theorem strs_eq (b : ByteArray) (ss : List String) :
    (wire% strs) b ss = ((wire% u32) b ss.length).bind (fun b => strsL b ss) := by
  wire_delta strs
  cases (wire% u32) b ss.length with
  | error e => rfl
  | ok b =>
    simp only [Bind.bind, Except.bind]
    induction ss generalizing b with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.forIn_cons, strsL]
      cases (wire% str) b s with
      | error e => rfl
      | ok b' => exact ih b'

theorem optStrs_eq (b : ByteArray) (ks : List (Option String)) :
    (wire% optStrs) b ks = ((wire% u32) b ks.length).bind (fun b => optL b ks) := by
  wire_delta optStrs
  cases (wire% u32) b ks.length with
  | error e => rfl
  | ok b =>
    simp only [Bind.bind, Except.bind]
    induction ks generalizing b with
    | nil => rfl
    | cons k ks ih =>
      cases k with
      | none => simp only [List.forIn_cons, optL]; exact ih _
      | some s =>
        simp only [List.forIn_cons, optL]
        cases (wire% str) (pushU8 b 1) s with
        | error e => rfl
        | ok b' => exact ih b'

def instrsL : ByteArray → List PInstr → Except String ByteArray
  | b, [] => .ok b
  | b, i :: is => (Wire.encodeInstr b i).bind (fun b => instrsL b is)

theorem encodeProgram_eq (b : ByteArray) (prog : PProgram) (arena : Arena) :
    Wire.encodeProgram b prog arena = ((wire% u32) b arena.data.size).bind (fun b =>
      ((wire% u32) (pushBytes b arena.data) prog.size).bind (fun b => instrsL b prog.toList)) := by
  unfold Wire.encodeProgram
  cases (wire% u32) b arena.data.size with
  | error e => rfl
  | ok b =>
    simp only [Bind.bind, Except.bind]
    cases (wire% u32) (pushBytes b arena.data) prog.size with
    | error e => rfl
    | ok b =>
      simp only
      rw [← Array.forIn_toList]
      generalize prog.toList = l
      induction l generalizing b with
      | nil => rfl
      | cons i is ih =>
        simp only [List.forIn_cons, instrsL]
        cases Wire.encodeInstr b i with
        | error e => rfl
        | ok b' => exact ih b'

/-! ### Encoders only append -/

theorem Pre.of_ext {X Y : ByteArray} {v : alloc.vec.Vec Std.U8} (hXY : BExt X Y) (h : Pre Y v) :
    Pre X v := List.IsPrefix.trans hXY h

theorem u32_ext {b b' : ByteArray} {n : Nat} (h : (wire% u32) b n = .ok b') : BExt b b' := by
  obtain ⟨-, rfl⟩ := u32_ok h; exact BExt.pushU32 _ _

theorem str_ext {b b' : ByteArray} {s : String} (h : (wire% str) b s = .ok b') : BExt b b' := by
  obtain ⟨-, rfl⟩ := str_ok h; exact (BExt.pushU32 _ _).trans (BExt.pushBytes _ _)

theorem except_bind_ok {α β ε} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : x.bind f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem patL_ext : ∀ {b b' : ByteArray} {p : Pattern}, patL b p = .ok b' → BExt b b'
  | b, b', [], h => by cases h; exact BExt.refl _
  | b, b', .star :: p, h => (BExt.pushU8 _ _).trans (patL_ext (p := p) h)
  | b, b', .justChar c :: p, h => by
    obtain ⟨a, ha, hr⟩ := except_bind_ok h
    exact ((BExt.pushU8 _ _).trans (u32_ext ha)).trans (patL_ext hr)

theorem entries_ext : ∀ {b b' : ByteArray} {es : List (Ref × Nat)}, Wire.entries b es = .ok b' →
    BExt b b'
  | b, b', [], h => by simp only [Wire.entries, Except.ok.injEq] at h; subst h; exact BExt.refl _
  | b, b', (r, t) :: es, h => by
    simp only [Wire.entries] at h
    split at h
    · exact ((BExt.pushU32 _ _).trans (BExt.pushU32 _ _)).trans (entries_ext h)
    · cases h

theorem strsL_ext : ∀ {b b' : ByteArray} {ss : List String}, strsL b ss = .ok b' → BExt b b'
  | b, b', [], h => by cases h; exact BExt.refl _
  | b, b', s :: ss, h => by
    obtain ⟨a, ha, hr⟩ := except_bind_ok h
    exact (str_ext ha).trans (strsL_ext hr)

theorem optL_ext : ∀ {b b' : ByteArray} {ks : List (Option String)}, optL b ks = .ok b' → BExt b b'
  | b, b', [], h => by cases h; exact BExt.refl _
  | b, b', none :: ks, h => (BExt.pushU8 _ _).trans (optL_ext (ks := ks) h)
  | b, b', some s :: ks, h => by
    obtain ⟨a, ha, hr⟩ := except_bind_ok h
    exact ((BExt.pushU8 _ _).trans (str_ext ha)).trans (optL_ext hr)

/-! ### Readers -/

/-- Take the `then` branch of an `if` whose condition `scalar_tac` proves. -/
macro "ite_then" : tactic => `(tactic| (split; on_goal 2 => (exfalso; scalar_tac)))
/-- Take the `else` branch of an `if` whose condition `scalar_tac` refutes. -/
macro "ite_else" : tactic => `(tactic| (split; on_goal 1 => (exfalso; scalar_tac)))

theorem rd_byte_enc {b : ByteArray} {x : UInt8} {v : alloc.vec.Vec Std.U8} (h : Pre (pushU8 b x) v)
    (pos : Std.Usize) (hp : pos.val = b.size) :
    decode.rd_byte v pos ⦃ r => ∃ y q, r = .Ok (y, q) ∧ toU8 y = x ∧ q.val = b.size + 1 ⦄ := by
  have hl := h.size_le
  rw [size_pushU8] at hl
  obtain ⟨hv, he⟩ := h.getElem (i := b.size) (by rw [size_pushU8]; omega)
  unfold decode.rd_byte
  step*
  refine ⟨_, _, rfl, ?_, by omega⟩
  rw [i1_post]
  simp only [hp] at he ⊢
  rw [he]
  simp [pushU8, ByteArray.data_push, Array.getElem_push, ← ByteArray.size_data]

theorem rd_word_enc {b : ByteArray} {x : UInt32} {v : alloc.vec.Vec Std.U8} (h : Pre (pushU32 b x) v)
    (pos : Std.Usize) (hp : pos.val = b.size) :
    decode.rd_word v pos ⦃ r => ∃ y q, r = .Ok (y, q) ∧ toU32 y = x ∧ q.val = b.size + 4 ⦄ := by
  have hl := h.size_le
  rw [size_pushU32] at hl
  unfold decode.rd_word
  step*
  refine ⟨_, _, rfl, ?_, by omega⟩
  rw [i3_post (by omega), hp, readU32_pre h (by rw [size_pushU32]), readU32_pushU32_at _ _ rfl]

theorem rd_i64_enc {b : ByteArray} {x : Int64} {v : alloc.vec.Vec Std.U8} (h : Pre (pushI64 b x) v)
    (pos : Std.Usize) (hp : pos.val = b.size) :
    decode.rd_i64 v pos ⦃ r => ∃ y q, r = .Ok (y, q) ∧ toI64 y = x ∧ q.val = b.size + 8 ⦄ := by
  have hl := h.size_le
  simp only [pushI64] at hl h
  rw [size_pushU64] at hl
  unfold decode.rd_i64
  step*
  refine ⟨_, _, rfl, ?_, by omega⟩
  have h3 := i3_post (by omega)
  rw [hp, readU64_pre h (by rw [size_pushU64]), readU64_pushU64_at _ _ rfl] at h3
  have hb : i3.bv = x.toBitVec := by
    have := congrArg UInt64.toBitVec h3; simpa [toU64] using this
  simp only [toI64, i4_post]
  simp [hb]

theorem rd_count_enc {b : ByteArray} {x : UInt32} {v : alloc.vec.Vec Std.U8}
    (h : Pre (pushU32 b x) v) (pos : Std.Usize) (hp : pos.val = b.size) :
    decode.rd_count v pos ⦃ r => ∀ n q, r = .Ok (n, q) → n.val = x.toNat ∧ q.val = b.size + 4 ⦄ := by
  unfold decode.rd_count
  apply WP.spec_bind (rd_word_enc h pos hp)
  rintro r ⟨y, q, rfl, hy, hq⟩
  have hl := h.size_le
  rw [size_pushU32] at hl
  rsimp
  step*
  intro n q' h'
  cases h'
  refine ⟨?_, hq⟩
  rw [i3_post, U32.cast_Usize_val_eq, ← hy]; rfl

/-! ### Strings -/

@[step]
theorem push_bytes_spec (dst src : alloc.vec.Vec Std.U8) (o n : Std.Usize)
    (h : o.val + n.val ≤ src.length) (hd : dst.length + n.val ≤ Usize.max) :
    decode.push_bytes dst src o n ⦃ r => r.val = dst.val ++ (src.val.drop o.val).take n.val ⦄ := by
  unfold decode.push_bytes
  step*
  · scalar_tac
  · rw [r_post, s_post, List.slice, i3_post, Nat.add_sub_cancel_left]

/-- The bytes of `Y` in `v`, after those of `X`. -/
theorem Pre.bytes_append {X Y : ByteArray} {v : alloc.vec.Vec Std.U8} (h : Pre (X ++ Y) v) :
    ((v.val.drop X.size).take Y.size).map toU8 = Y.data.toList := by
  obtain ⟨r, hr⟩ := h
  rw [List.map_take, List.map_drop, ← hr, ByteArray.data_append, Array.toList_append,
    List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp)]

theorem rd_str_enc {b b' : ByteArray} {s : String} (hs : (wire% str) b s = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size) :
    decode.rd_str v pos ⦃ r => ∀ o n q, r = .Ok (o, n, q) →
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
  step*
  · intro o n q' h'; cases h'
    simp only [size_pushU32, pushBytes, ByteArray.size_append]
    refine ⟨hq, ?_, ?_, ?_, ?_⟩
    · rw [n1_post, U32.cast_Usize_val_eq, hyv]
    · scalar_tac
    · rw [n1_post, U32.cast_Usize_val_eq, hyv, hq, ← size_pushU32 b s.toUTF8.size.toUInt32]
      exact hb
    · scalar_tac

theorem rd_string_enc {b b' : ByteArray} {s : String} (hs : (wire% str) b s = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size) :
    decode.rd_string v pos ⦃ r => ∀ bs q, r = .Ok (bs, q) →
      bs.val.map toU8 = utf8 s ∧ q.val = b'.size ⦄ := by
  unfold decode.rd_string
  simp only [with_capacity_eq_new]
  apply WP.spec_bind (rd_str_enc hs h pos hp)
  rintro r hr
  rcases r with ⟨o, n, q⟩ | e
  · obtain ⟨ho, hn, hq, hby, hle⟩ := hr _ _ _ rfl
    rsimp
    step*
  · rsimp
    intro bs q h; cases h

/-! ### Patterns -/

/-- Every `Char` passes `is_scalar` (`Char.valid`). -/
theorem is_scalar_char (c : Char) : decode.is_scalar ⟨c.val.toBitVec⟩ ⦃ r => r = true ⦄ := by
  have hv := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at hv
  have hlt : c.val.toNat < 1114112 := by rcases hv with h | ⟨_, h⟩ <;> omega
  unfold decode.is_scalar
  have e : (⟨c.val.toBitVec⟩ : Std.U32).val = c.val.toNat := rfl
  split
  · split
    · simp only [WP.spec_ok, bind_ok, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not]
      intro hle
      rename_i h1 h2
      have : 55296 ≤ c.val.toNat := by scalar_tac
      have : c.val.toNat ≤ 57343 := by scalar_tac
      omega
    · simp
  · exfalso; rename_i h1; scalar_tac

@[step]
theorem is_scalar_spec (c : Std.U32) : decode.is_scalar c ⦃ _ => True ⦄ := by
  unfold decode.is_scalar
  split
  · split <;> simp
  · simp

theorem toU8_val {y : Std.U8} {x : UInt8} (h : toU8 y = x) : y.val = x.toNat := by
  rw [← h, toU8_toNat]

theorem toU32_val {y : Std.U32} {x : UInt32} (h : toU32 y = x) : y.val = x.toNat := by
  rw [← h, toU32_toNat]

theorem rd_pattern_loop_enc (v : alloc.vec.Vec Std.U8) : ∀ (p : Pattern) (b b' : ByteArray)
    (acc : alloc.vec.Vec prog.PatElem) (pp i k : Std.Usize), patL b p = .ok b' → Pre b' v →
    pp.val = b.size → k.val = i.val + p.length → acc.length = i.val →
    decode.rd_pattern_loop v k acc pp i ⦃ r => ∀ pat q, r = .Ok (pat, q) →
      pat.val = acc.val ++ p.map Like.ofPE ∧ q.val = b'.size ⦄
  | [], b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    cases henc
    unfold decode.rd_pattern_loop
    ite_else
    simp only [WP.spec_ok]
    intro pat q hq; cases hq
    simp [hp]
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
    apply spec_mono (rd_pattern_loop_enc v p (pushU8 b 0) b' acc1 q i1 k henc h
      (by rw [size_pushU8]; exact hq) (by scalar_tac)
      (by have : acc1.length = acc.length + 1 := by simp [alloc.vec.Vec.length, hacc1]
          scalar_tac))
    intro r hr pat q' hpq
    obtain ⟨e1, e2⟩ := hr pat q' hpq
    refine ⟨?_, e2⟩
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
    step as ⟨bs⟩
    split
    · have hl : acc.length < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec acc _ hl as ⟨acc1, hacc1⟩
      step as ⟨i1, hi1⟩
      apply spec_mono (rd_pattern_loop_enc v p _ b' acc1 q2 i1 k hr h
        (by rw [hq2, size_pushU32]) (by scalar_tac)
        (by have : acc1.length = acc.length + 1 := by simp [alloc.vec.Vec.length, hacc1]
            scalar_tac))
      intro r hr' pat q' hpq
      obtain ⟨e1, e2⟩ := hr' pat q' hpq
      refine ⟨?_, e2⟩
      rw [e1, hacc1]
      have : cw = ⟨c.val.toBitVec⟩ := by
        have hc : toU32 cw = c.val := by rw [hcw]; exact UInt32.ofNat_toNat
        rcases cw with ⟨cb⟩
        simp only [toU32] at hc
        rw [← hc]
      simp [Like.ofPE, this]
    · simp only [WP.spec_ok]; intro pat q h; cases h

theorem rd_strings_loop_enc (v : alloc.vec.Vec Std.U8) : ∀ (ss : List String) (b b' : ByteArray)
    (acc : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (pp i k : Std.Usize), strsL b ss = .ok b' →
    Pre b' v → pp.val = b.size → k.val = i.val + ss.length → acc.length = i.val →
    decode.rd_strings_loop v k acc pp i ⦃ r => ∀ ch q, r = .Ok (ch, q) →
      ch.val.map (fun x => x.val.map toU8) = acc.val.map (fun x => x.val.map toU8) ++ ss.map utf8 ∧
      q.val = b'.size ⦄
  | [], b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    cases henc
    unfold decode.rd_strings_loop
    ite_else
    simp only [WP.spec_ok]
    intro ch q hq; cases hq
    simp [hp]
  | s :: ss, b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    have h1 : Pre b1 v := h.of_ext (strsL_ext hr)
    simp at hk
    unfold decode.rd_strings_loop
    ite_then
    apply WP.spec_bind (rd_string_enc hb1 h1 pp hp)
    rintro r hr1
    rcases r with ⟨bs, q⟩ | e
    · obtain ⟨hbs, hq⟩ := hr1 _ _ rfl
      rsimp
      have hl : acc.length < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec acc _ hl as ⟨acc1, hacc1⟩
      step as ⟨i1, hi1⟩
      apply spec_mono (rd_strings_loop_enc v ss b1 b' acc1 q i1 k hr h hq (by scalar_tac)
        (by have : acc1.length = acc.length + 1 := by simp [alloc.vec.Vec.length, hacc1]
            scalar_tac))
      intro r hr' ch q' hpq
      obtain ⟨e1, e2⟩ := hr' ch q' hpq
      refine ⟨?_, e2⟩
      rw [e1, hacc1]; simp [hbs]
    · rsimp
      intro ch q h; cases h

theorem rd_chain_enc {b b' : ByteArray} {ss : List String} (henc : (wire% strs) b ss = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size) :
    decode.rd_chain v pos ⦃ r => ∀ ch q, r = .Ok (ch, q) →
      ch.val.map (fun x => x.val.map toU8) = ss.map utf8 ∧ q.val = b'.size ⦄ := by
  rw [strs_eq] at henc
  obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
  obtain ⟨hlt, rfl⟩ := u32_ok hb1
  unfold decode.rd_chain
  apply WP.spec_bind (rd_count_enc (h.of_ext (strsL_ext hr)) pos hp)
  rintro r hr1
  rcases r with ⟨k, q⟩ | e
  · obtain ⟨hk, hq⟩ := hr1 _ _ rfl
    rsimp
    split
    · simp only [WP.spec_ok]; intro ch q h; cases h
    · unfold decode.rd_strings
      apply spec_mono (rd_strings_loop_enc v ss _ b' _ q 0#usize k hr h (by rw [hq, size_pushU32])
        (by simp only [hk]; simp; omega) (by simp [alloc.vec.Vec.length]))
      intro r hr' ch q' hpq
      simpa using hr' ch q' hpq
  · rsimp
    intro ch q h; cases h

/-! ### Record keys -/

@[step]
theorem key_eq_loop_spec (v : alloc.vec.Vec Std.U8) (o1 o2 n i : Std.Usize)
    (h1 : o1.val + n.val ≤ v.length) (h2 : o2.val + n.val ≤ v.length) (hi : i.val ≤ n.val) :
    decode.key_eq_loop v o1 o2 n i ⦃ r => r = true →
      ∀ j, i.val ≤ j → j < n.val → v.val[o1.val + j]! = v.val[o2.val + j]! ⦄ := by
  unfold decode.key_eq_loop
  step*
  have heq : i2 = i4 := by
    have h := ‹¬(i2 != i4) = true›; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h; exact h
  rcases Nat.eq_or_lt_of_le j_post with hj | hj
  · subst hj
    rw [getElem!_pos v.val _ (by scalar_tac), getElem!_pos v.val _ (by scalar_tac)]
    rw [i2_post, i4_post] at heq
    simpa [i1_post, i3_post] using heq
  · exact r_post r_post1 j (by scalar_tac) j_post1
termination_by n.val - i.val
decreasing_by scalar_decr_tac

@[step]
theorem key_eq_spec (v : alloc.vec.Vec Std.U8) (o1 o2 n : Std.Usize) :
    decode.key_eq v o1 o2 n ⦃ r => r = true → o1.val + n.val ≤ v.length ∧
      o2.val + n.val ≤ v.length ∧
      (v.val.drop o1.val).take n.val = (v.val.drop o2.val).take n.val ⦄ := by
  unfold decode.key_eq
  step*
  have hr1 : o1.val + n.val ≤ v.length := by scalar_tac
  have hr2 : o2.val + n.val ≤ v.length := by scalar_tac
  refine ⟨hr1, hr2, ?_⟩
  have := r_post r_post1
  exact (range_eq_iff _ _ _ _ _ hr1 hr2).mp (fun k _ hk => this k (Nat.zero_le _) hk)

theorem key_seen_loop_spec (v : alloc.vec.Vec Std.U8)
    (keys : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32)) (o n j : Std.Usize) :
    decode.key_seen_loop v keys o n j ⦃ r => r = true → ∃ k ∈ keys.val, k.2.1 = n ∧
      (v.val.drop k.1.val).take n.val = (v.val.drop o.val).take n.val ⦄ := by
  unfold decode.key_seen_loop
  step*
  intro _
  have hj : j.val < keys.val.length := by scalar_tac
  refine ⟨keys.val[j.val], List.getElem_mem hj, ?_, ?_⟩
  · rwa [← o2_post]
  · rw [← o2_post]; exact (b1_post ‹_›).2.2
termination_by keys.length - j.val
decreasing_by all_goals scalar_decr_tac

/-- The present keys of an `optStrs` list with their positions, from position `i`. -/
def presentFrom : Nat → List (Option String) → List (String × Nat)
  | _, [] => []
  | i, none :: ks => presentFrom (i + 1) ks
  | i, some s :: ks => (s, i) :: presentFrom (i + 1) ks

/-- The keys of `mkrec_` that `rd_keys` returns: the present keys of `keepFirst [] ks` with
    their operand indices. -/
def present (ks : List Attr) : List (String × Nat) := presentFrom 0 (keepFirst [] ks)

theorem presentFrom_append : ∀ (i : Nat) (l1 l2 : List (Option String)),
    presentFrom i (l1 ++ l2) = presentFrom i l1 ++ presentFrom (i + l1.length) l2
  | i, [], l2 => by simp [presentFrom]
  | i, none :: l1, l2 => by
    simp only [List.cons_append, presentFrom, presentFrom_append (i + 1) l1 l2, List.length_cons]
    rw [Nat.add_assoc, Nat.add_comm 1]
  | i, some s :: l1, l2 => by
    simp only [List.cons_append, presentFrom, presentFrom_append (i + 1) l1 l2, List.length_cons,
      List.cons_append]
    rw [Nat.add_assoc, Nat.add_comm 1]

theorem presentFrom_fst : ∀ (i : Nat) (l : List (Option String)),
    (presentFrom i l).map Prod.fst = l.filterMap id
  | _, [] => rfl
  | i, none :: l => by simp [presentFrom, presentFrom_fst (i + 1) l]
  | i, some s :: l => by simp [presentFrom, presentFrom_fst (i + 1) l]

theorem keepFirst_length : ∀ (seen ks : List String), (keepFirst seen ks).length = ks.length
  | _, [] => rfl
  | seen, k :: ks => by
    simp only [keepFirst]; split <;> simp [keepFirst_length]

/-- The kept keys are distinct and not in `seen`. -/
theorem keepFirst_nodup : ∀ (seen ks : List String),
    ((keepFirst seen ks).filterMap id).Nodup ∧ ∀ s ∈ (keepFirst seen ks).filterMap id, s ∉ seen
  | _, [] => by simp [keepFirst]
  | seen, k :: ks => by
    simp only [keepFirst]
    split
    · simpa using keepFirst_nodup seen ks
    · rename_i hk
      obtain ⟨h1, h2⟩ := keepFirst_nodup (k :: seen) ks
      simp only [List.filterMap_cons, id, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
      refine ⟨⟨fun hm => h2 k hm (List.mem_cons_self), h1⟩, ?_, fun s hs => ?_⟩
      · simpa using hk
      · have := h2 s hs; simp at this; exact this.2

/-- A decoded key `k` of `rd_keys` is the key `e` (bytes and operand index). -/
def KeyAt (v : alloc.vec.Vec Std.U8) (k : Std.Usize × Std.Usize × Std.U32) (e : String × Nat) : Prop :=
  k.1.val + k.2.1.val ≤ v.length ∧ ((v.val.drop k.1.val).take k.2.1.val).map toU8 = utf8 e.1 ∧
    k.2.2.val = e.2

/-- What `rd_keys` returns on the operands of `mkrec_ (keepFirst [] ks)`. -/
def KeysDecoded (v : alloc.vec.Vec Std.U8) (ks : List Attr)
    (keys : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32)) : Prop :=
  List.Forall₂ (KeyAt v) keys.val (present ks)

theorem presentFrom_length_le : ∀ (i : Nat) (l : List (Option String)),
    (presentFrom i l).length ≤ l.length
  | _, [] => le_refl _
  | i, none :: l => by simp only [presentFrom, List.length_cons]; have := presentFrom_length_le (i+1) l; omega
  | i, some s :: l => by simp only [presentFrom, List.length_cons]; have := presentFrom_length_le (i+1) l; omega

@[step]
theorem key_seen_spec (v : alloc.vec.Vec Std.U8)
    (keys : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32)) (o n : Std.Usize) :
    decode.key_seen v keys o n ⦃ r => r = true → ∃ k ∈ keys.val, k.2.1 = n ∧
      (v.val.drop k.1.val).take n.val = (v.val.drop o.val).take n.val ⦄ :=
  key_seen_loop_spec v keys o n 0#usize

theorem rd_keys_loop_enc (v : alloc.vec.Vec Std.U8) : ∀ (rest done : List (Option String))
    (b b' : ByteArray) (keys : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32)) (pp i k : Std.Usize),
    optL b rest = .ok b' → Pre b' v → pp.val = b.size → k.val = i.val + rest.length →
    i.val = done.length → k.val < 2^32 → ((done ++ rest).filterMap id).Nodup →
    List.Forall₂ (KeyAt v) keys.val (presentFrom 0 done) →
    decode.rd_keys_loop v k keys pp i ⦃ r => ∀ ks q, r = .Ok (ks, q) →
      List.Forall₂ (KeyAt v) ks.val (presentFrom 0 (done ++ rest)) ∧ q.val = b'.size ⦄
  | [], done, b, b', keys, pp, i, k, henc, h, hp, hk, hi, hk32, hnd, hkeys => by
    cases henc
    unfold decode.rd_keys_loop
    ite_else
    simp only [WP.spec_ok]
    intro ks q hq; cases hq
    simp [hp, hkeys]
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
    apply spec_mono (rd_keys_loop_enc v rest (done ++ [none]) (pushU8 b 0) b' keys q i1 k henc h
      (by rw [size_pushU8]; exact hq) (by scalar_tac) (by simp; scalar_tac) hk32
      (by simpa using hnd) (by rw [presentFrom_append]; simpa [presentFrom] using hkeys))
    intro r hr ks q' hpq
    simpa using hr ks q' hpq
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
    apply WP.spec_bind (rd_str_enc hb1 h2 q (by rw [size_pushU8]; exact hq))
    rintro r hr1
    rcases r with ⟨o, n, q2⟩ | e
    · obtain ⟨ho, hn, hq2, hby, hle⟩ := hr1 _ _ _ rfl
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
        apply spec_mono (rd_keys_loop_enc v rest (done ++ [some s]) b1 b' keys1 q2 i2 k hr h hq2
          (by scalar_tac) (by simp; scalar_tac) hk32 (by simpa using hnd) ?_)
        · intro r hr ks q' hpq
          simpa using hr ks q' hpq
        · rw [hkeys1, presentFrom_append]
          refine List.rel_append hkeys (.cons ⟨hle, hby, ?_⟩ .nil)
          simp only [Nat.zero_add]
          rw [hi1, UScalar.cast_val_eq]; scalar_tac
    · rsimp
      intro ks q h; cases h

theorem u8_mk {y : Std.U8} {k : Nat} (h : y.val = k) :
    y = @UScalar.mk UScalarTy.U8 (BitVec.ofNat 8 k) := by
  rcases y with ⟨bv⟩
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hk : k < 256 := by rw [← h]; exact bv.isLt
  simp only [UScalar.val] at h
  simp [h, Nat.mod_eq_of_lt hk]

/-! ### `mkrec_`: the interface with the literal arena

`rd_mkrec` reads the keys (`rd_keys`), sorts them (`sort_keys`) and appends them to the literal
arena as `str` values (`push_keys`). Its spec on the operands of `mkrec_ (keepFirst [] ks)` is
the hypothesis `MkRecHyp`, proved in `Decode.lean` (`Decode.mkRecHyp`) from the lemmas of
`DecodeLits.lean`: when the arena has room for the operand bytes (`lits.length + (b'.size -
b.size) ≤ Usize.max`), `rd_mkrec` returns; on success it grows the arena by at most the operand
bytes, and the record `m` satisfies `MkRecW ks m li` (`StepMore.lean`) for every final arena
`li` that extends the arena it returns and has at most `SEG_MAX`
bytes (`decode_program` checks the bound after the last instruction). `rd_keys_loop_enc`
(`KeysDecoded`) above is the first step of `rd_mkrec` on its own; `MkRecHyp` does not use it. -/

def MkRecHyp : Prop :=
  ∀ {b b' : ByteArray} {ks : List Attr}, (wire% optStrs) b (keepFirst [] ks) = .ok b' →
    ∀ {v : alloc.vec.Vec Std.U8}, Pre b' v → ∀ (pos : Std.Usize), pos.val = b.size →
    ∀ (lits : alloc.vec.Vec Std.U8), lits.val.length + (b'.size - b.size) ≤ Usize.max →
    decode.rd_mkrec v pos lits ⦃ r lits1 => ∀ m q, r = .Ok (m, q) → q.val = b'.size ∧
      (lits.val <+: lits1.val ∧ lits1.val.length ≤ lits.val.length + (b'.size - b.size)) ∧
      ∀ li : alloc.vec.Vec Std.U8, lits1.val <+: li.val → li.length ≤ 2^30 →
        MkRecW ks m li ⦄

/-! ### Operands of one instruction -/

theorem pattern_ext {b b' : ByteArray} {p : Pattern} (h : (wire% pattern) b p = .ok b') :
    BExt b b' := by
  rw [pattern_eq] at h
  obtain ⟨a, ha, hr⟩ := except_bind_ok h
  exact (u32_ext ha).trans (patL_ext hr)

theorem strs_ext {b b' : ByteArray} {ss : List String} (h : (wire% strs) b ss = .ok b') :
    BExt b b' := by
  rw [strs_eq] at h
  obtain ⟨a, ha, hr⟩ := except_bind_ok h
  exact (u32_ext ha).trans (strsL_ext hr)

theorem optStrs_ext {b b' : ByteArray} {ks : List (Option String)}
    (h : (wire% optStrs) b ks = .ok b') : BExt b b' := by
  rw [optStrs_eq] at h
  obtain ⟨a, ha, hr⟩ := except_bind_ok h
  exact (u32_ext ha).trans (optL_ext hr)

theorem var_enc (vv : Var) (p : Std.Usize) (c : Std.U8)
    (hc : c.val = ((wire% varCode) vv).toNat) :
    decode.var p c ⦃ r => ∀ x, r = .Ok x → toVar x = vv ⦄ := by
  revert hc; wire_delta varCode
  cases vv <;> intro hc <;> simp at hc <;> have := u8_mk hc <;> subst this <;>
    simp (config := {decide := true}) [decode.var, toVar]

theorem cedar_error_enc (e : Cedar.Spec.Error) (he : isAstError e) (p : Std.Usize) (c : Std.U8)
    (hc : c.val = ((wire% errCode) e).toNat) :
    decode.cedar_error p c ⦃ r => ∀ x, r = .Ok x → toCedarError x = e ⦄ := by
  revert hc; wire_delta errCode
  cases e
  case cstError => simp [isAstError] at he
  all_goals intro hc; simp at hc; have := u8_mk hc; subst this
  all_goals simp (config := {decide := true}) [decode.cedar_error, toCedarError]

theorem rd_ref_enc {b : ByteArray} {t : UInt8} {x : UInt32} {v : alloc.vec.Vec Std.U8}
    (h : Pre (pushU32 (pushU8 b t) x) v) (pos : Std.Usize) (hp : pos.val = b.size)
    (tags : alloc.vec.Vec Std.U8) :
    decode.rd_ref v pos tags ⦃ r => ∀ op q, r = .Ok (op, q) → q.val = b.size + 5 ∧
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
  step*
  intro op q' h'
  cases h'
  refine ⟨by rw [hq2, size_pushU8], _, _, rfl, hy, ?_⟩
  apply UInt32.toBitVec_inj.mp
  subst hoff
  have hl : mem.SEG_LITS.bv = 2#32 := by simp [mem.SEG_LITS]
  have e := i3_post1
  rw [i2_post1, hl, h30] at e
  exact e.trans (by simp only [toU32, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft]; rfl)

/-- An address of the literal segment, for an offset below `2^30`. -/
theorem seg_two {a : Std.U32} {x : UInt32} (ha : toU32 a = ((2 : UInt32) <<< 30) ||| x)
    (hx : x.toNat < 2^30) : a.val / 2^30 = 2 := by
  have e : a.val = (toU32 a).toNat := rfl
  rw [e, ha, UInt32.toNat_or]
  have h2 : ((2 : UInt32) <<< 30).toNat = 2^31 := by decide
  rw [h2, show (2:Nat)^31 = 2^30 * 2 by norm_num,
    ← Nat.two_pow_add_eq_or_of_lt hx]
  omega

theorem lit_off {a : Std.U32} {x : UInt32} (ha : toU32 a = ((2 : UInt32) <<< 30) ||| x)
    (hx : x.toNat < 2^30) : a.val % 2^30 = x.toNat := by
  have e : a.val = (toU32 a).toNat := rfl
  rw [e, ha, UInt32.toNat_or]
  have h2 : ((2 : UInt32) <<< 30).toNat = 2^31 := by decide
  rw [h2, show (2:Nat)^31 = 2^30 * 2 by norm_num,
    ← Nat.two_pow_add_eq_or_of_lt hx]
  omega

/-- The address `SEG_LITS << SEG_SHIFT | off`. -/
theorem lit_addr {i3 i4 off : Std.U32} (h3 : i3.bv = mem.SEG_LITS.bv <<< mem.SEG_SHIFT.val)
    (h4 : i4.bv = i3.bv ||| off.bv) : toU32 i4 = ((2 : UInt32) <<< 30) ||| toU32 off := by
  apply UInt32.toBitVec_inj.mp
  have h30 : mem.SEG_SHIFT.val = 30 := by simp [mem.SEG_SHIFT]
  have hl : mem.SEG_LITS.bv = 2#32 := by simp [mem.SEG_LITS]
  rw [h3, hl, h30] at h4
  exact h4.trans (by simp only [toU32, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft]; rfl)

/-- The entries of a `jmpact` from entry `i` (the encoded `es`), then the default `d` and the
    check of the order: the table is `acc` and the decoded `es`, each entry's literal address in
    the literal segment. -/
theorem rd_table_loop_enc (hplat : System.Platform.numBits = 64) (v tags lits : alloc.vec.Vec Std.U8)
    (d : Nat) : ∀ (es : List (Ref × Nat)) (b b1 b' : ByteArray)
    (acc : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (pp i n : Std.Usize),
    Wire.entries b es = .ok b1 → (wire% u32) b1 d = .ok b' → Pre b' v →
    pp.val = b.size → n.val = i.val + es.length → acc.length = i.val →
    (∀ y ∈ acc.val, JmpAct.FpAt lits y) →
    decode.rd_table_loop v tags lits n acc pp i ⦃ r => ∀ op q, r = .Ok (op, q) →
      q.val = b'.size ∧ ∃ rt rd, op = .JmpAct rt rd ∧ rd.val = d ∧ JmpAct.TblSorted lits rt.val ∧
        ∃ ys, rt.val = acc.val ++ ys ∧
          List.Forall₂ (fun e y => toU32 y.1 = ((2 : UInt32) <<< 30) ||| e.1 ∧ y.2.1.val = e.2 ∧
            y.1.val / 2^30 = 2) es ys ⦄
  | [], b, b1, b', acc, pp, i, n, he, hd, h, hp, hn, hacc, hfa => by
    simp only [Wire.entries, Except.ok.injEq] at he
    subst he
    obtain ⟨hlt, rfl⟩ := u32_ok hd
    rw [decode.rd_table_loop.eq_1]
    ite_else
    apply WP.spec_bind (rd_word_enc h pp hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    rsimp
    apply WP.spec_bind (JmpAct.act_sorted_spec hplat lits acc hfa)
    intro bs hbs
    split
    · rename_i hb
      rsimp
      intro op q' h'
      cases h'
      refine ⟨by rw [hq, size_pushU32], acc, y, rfl, ?_, hbs hb, [], by simp, .nil⟩
      have e := congrArg UInt32.toNat hy
      rw [toU32_toNat] at e
      rw [e]
      simp only [Nat.toUInt32, UInt32.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    · rsimp; intro op q' h'; cases h'
  | (r, t) :: es, b, b1, b', acc, pp, i, n, he, hd, h, hp, hn, hacc, hfa => by
    simp only [Wire.entries] at he
    split at he
    · rename_i ht
      have h2 : Pre (pushU32 (pushU32 b r) t.toUInt32) v :=
        h.of_ext ((entries_ext he).trans (u32_ext hd))
      have h1 : Pre (pushU32 b r) v := h2.of_ext (BExt.pushU32 _ _)
      simp only [List.length_cons] at hn
      rw [decode.rd_table_loop.eq_1]
      ite_then
      apply WP.spec_bind (rd_word_enc h1 pp hp)
      rintro rr ⟨off, q, rfl, hoff, hq⟩
      rsimp
      step as ⟨o, ho⟩
      apply WP.spec_bind seg_max_spec
      intro smax hsmax
      split
      · rsimp; intro op q' h'; cases h'
      rename_i hos
      have hoff30 : off.val < 2^30 := by
        have : o.val = off.val := by rw [ho]; scalar_tac
        scalar_tac
      split
      · rsimp; intro op q' h'; cases h'
      step as ⟨tg, htg⟩
      split
      · rsimp; intro op q' h'; cases h'
      apply WP.spec_bind (rd_word_enc h2 q (by rw [hq, size_pushU32]))
      rintro rr ⟨tw, q1, rfl, htw, hq1⟩
      rsimp
      have h30 : mem.SEG_SHIFT.val = 30 := by simp [mem.SEG_SHIFT]
      step as ⟨i3, h3v, h3b⟩
      step as ⟨i4, h4v, h4b⟩
      have hov : o.val = off.val := by rw [ho]; scalar_tac
      step with JmpAct.uid_fp_spec hplat lits o (by omega) as ⟨fp, hfp⟩
      have ha4 := lit_addr h3b h4b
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
      apply spec_mono (rd_table_loop_enc hplat v tags lits d es _ b1 b' acc1 q1 i5 n he hd h
        (by rw [hq1]; simp only [size_pushU32]) (by omega) (by omega) (by
          intro y hy
          rw [hacc1] at hy
          rcases List.mem_append.1 hy with hy | hy
          · exact hfa y hy
          · rw [List.mem_singleton.1 hy]; exact hfpat))
      intro res hres op q' hop
      obtain ⟨e1, rt, rd, rfl, e3, e4, ys, e5, e6⟩ := hres op q' hop
      rw [hoff] at ha4
      refine ⟨e1, rt, rd, rfl, e3, e4, (i4, tw, fp) :: ys, by rw [e5, hacc1]; simp, .cons ⟨ha4, ?_,
        seg_two ha4 (by rw [← hoff, toU32_toNat]; exact hoff30)⟩ e6⟩
      have e := congrArg UInt32.toNat htw
      rw [toU32_toNat] at e
      rw [e]
      simp only [Nat.toUInt32, UInt32.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    · cases he

/-- The literal table of `ProgSim` for the refs `refs` of `seedLits`: each ref with the tag of
    the literal segment (`SEG_LITS << SEG_SHIFT`). -/
def litAddrs (refs : Array Ref) : Array UInt32 := refs.map (fun r => ((2 : UInt32) <<< 30) ||| r)

/-- The literal indices of the instruction are in the table. -/
def RefOk (refs : Array Ref) : Instr → Prop
  | .pushStr l | .pushUid l | .pushIp l => l < refs.size
  | .jmpAct _ tbl _ => ∀ e ∈ tbl, e.1 < refs.size
  | _ => True

theorem litAddrs_get {refs : Array Ref} {l : Nat} (hl : l < refs.size) {a : Std.U32}
    (ha : toU32 a = ((2 : UInt32) <<< 30) ||| refs[l]!) : (litAddrs refs)[l]? = some (toU32 a) := by
  rw [ha, getElem!_pos refs l hl]
  simp [litAddrs, hl]

/-- `rd_table` on the operands of `jmpact`: the count, the entries `es`, the default `d`. -/
theorem rd_table_enc (hplat : System.Platform.numBits = 64) {b a c b' : ByteArray}
    {es : List (Ref × Nat)} {d : Nat} (ha : (wire% u32) b es.length = .ok a)
    (hc : Wire.entries a es = .ok c) (hd : (wire% u32) c d = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size)
    (tags lits : alloc.vec.Vec Std.U8) :
    decode.rd_table v pos tags lits ⦃ r => ∀ op q, r = .Ok (op, q) →
      q.val = b'.size ∧ ∃ rt rd, op = .JmpAct rt rd ∧ rd.val = d ∧ JmpAct.TblSorted lits rt.val ∧
        List.Forall₂ (fun e y => toU32 y.1 = ((2 : UInt32) <<< 30) ||| e.1 ∧ y.2.1.val = e.2 ∧
          y.1.val / 2^30 = 2) es rt.val ⦄ := by
  obtain ⟨hlt, rfl⟩ := u32_ok ha
  have hext : BExt (pushU32 b es.length.toUInt32) b' := (entries_ext hc).trans (u32_ext hd)
  unfold decode.rd_table
  apply WP.spec_bind (rd_count_enc (h.of_ext hext) pos hp)
  rintro r hr
  rcases r with ⟨n, p1⟩ | e
  · obtain ⟨hn, hp1⟩ := hr _ _ rfl
    have hn' : n.val = es.length := by rw [hn]; exact UInt32.toNat_ofNat_of_lt' hlt
    have hpl : p1.val ≤ v.length := by
      have := (h.of_ext hext).size_le; rw [size_pushU32] at this; omega
    rsimp
    step as ⟨room, hroom⟩
    have key := rd_table_loop_enc hplat v tags lits d es _ c b' (alloc.vec.Vec.new _) p1 0#usize n
      hc hd h (by rw [hp1, size_pushU32]) (by simp [hn']) (by simp) (by simp [alloc.vec.Vec.new])
    have key' : decode.rd_table_loop v tags lits n (alloc.vec.Vec.new _) p1 0#usize ⦃ r =>
        ∀ op q, r = .Ok (op, q) → q.val = b'.size ∧ ∃ rt rd, op = .JmpAct rt rd ∧ rd.val = d ∧
          JmpAct.TblSorted lits rt.val ∧
          List.Forall₂ (fun e y => toU32 y.1 = ((2 : UInt32) <<< 30) ||| e.1 ∧ y.2.1.val = e.2 ∧
            y.1.val / 2^30 = 2) es rt.val ⦄ := by
      apply WP.spec_mono key
      intro r hr op q hop
      obtain ⟨e1, rt, rd, e2, e3, e4, ys, e5, e6⟩ := hr op q hop
      simp only [alloc.vec.Vec.new] at e5
      exact ⟨e1, rt, rd, e2, e3, e4, by rw [e5]; exact e6⟩
    split <;> simpa only [bind_ok, with_capacity_eq_new] using key'
  · rsimp; intro op q h; cases h

/-- The decoded table of `jmpact`, against the literal indices of the abstract table. -/
theorem forall₂_lits {refs : Array Ref} :
    ∀ {tbl : List (Nat × Nat)} {ys : List (Std.U32 × Std.U32 × Std.U32)}, (∀ e ∈ tbl, e.1 < refs.size) →
      List.Forall₂ (fun e y => toU32 y.1 = ((2 : UInt32) <<< 30) ||| e.1 ∧ y.2.1.val = e.2 ∧
        y.1.val / 2^30 = 2) (tbl.map fun (l, t) => (refs[l]!, t)) ys →
      List.Forall₂ (fun e r => (litAddrs refs)[e.1]? = some (toU32 r.1) ∧ r.2.1.val = e.2 ∧
        r.1.val / 2^30 = 2) tbl ys
  | [], [], _, .nil => .nil
  | (l, t) :: tbl, y :: ys, href, .cons ⟨h1, h2, h3⟩ hr =>
    .cons ⟨litAddrs_get (href (l, t) (by simp)) h1, h2, h3⟩
      (forall₂_lits (fun e he => href e (List.mem_cons_of_mem _ he)) hr)

/-- Reduce the opcode test of `decode_instr` and the opcode `match` of `decode_lo` (below 30)
    or `decode_hi` (from 30) on the opcode `n`, with their equations. -/
macro "match_op" n:num : tactic =>
  if n.getNat < 30 then `(tactic| rw [ite_eq_left (by decide), decode.decode_lo])
  else `(tactic| rw [ite_eq_right (by decide), decode.decode_hi])

set_option hygiene false in
/-- Read the opcode `n` with `rd_byte` (`h1 : Pre (pushU8 b n) v`) and select its branch. -/
macro "open_op" h1:term "," n:num : tactic => `(tactic| (
  apply WP.spec_bind (rd_byte_enc $h1 _ ‹_›)
  rintro r ⟨y, q, rfl, hy, hq⟩
  have hyv := toU8_val hy; simp at hyv
  rsimp
  have := u8_mk hyv
  subst this
  match_op $n))

set_option hygiene false in
/-- An instruction without operands. -/
macro "noarg" n:num "," c:term : tactic => `(tactic| (
  simp only [toPInstr, Wire.encodeInstr, Except.ok.injEq] at henc
  subst henc
  open_op h, $n
  simp only [WP.spec_ok]
  intro op q' hq'; cases hq'
  exact ⟨by rw [hq, size_pushU8], (by trivial), fun _ _ _ => $c⟩))

set_option hygiene false in
/-- An instruction with one `u32` operand. -/
macro "u32arg" n:num "," c:term : tactic => `(tactic| (
  simp only [toPInstr, Wire.encodeInstr] at henc
  obtain ⟨hlt, rfl⟩ := u32_ok henc
  open_op (h.of_ext (BExt.pushU32 _ _)), $n
  apply WP.spec_bind (rd_word_enc h q (by rw [hq, size_pushU8]))
  rintro r ⟨y2, q2, rfl, hy2, hq2⟩
  rsimp
  intro op q' hq'; cases hq'
  refine ⟨by rw [hq2, size_pushU32, size_pushU8], (by trivial), fun _ _ _ => ?_⟩
  rw [← (toU32_val hy2).trans (UInt32.toNat_ofNat_of_lt' hlt)]; exact $c y2))

set_option maxHeartbeats 0 in
/-- `decode_instr_enc` on an instruction other than `mkRecord`: the arena is unchanged. -/
theorem decode_instr_core (hplat : System.Platform.numBits = 64) (refs : Array Ref) (i : Instr) (href : RefOk refs i)
    (hmk : ∀ ks, i ≠ .mkRecord ks) {b b' : ByteArray} (henc : Wire.encodeInstr b (toPInstr refs i) = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size)
    (tags lits : alloc.vec.Vec Std.U8) :
    decode.decode_instr v pos tags lits ⦃ r lits1 => ∀ op q, r = .Ok (op, q) →
      q.val = b'.size ∧ lits1 = lits ∧
      ∀ li : alloc.vec.Vec Std.U8, lits1.val <+: li.val → li.length ≤ 2^30 →
        OpRel li (litAddrs refs) i op ⦄ := by
  unfold decode.decode_instr
  cases i with
  | jmpAct vv tbl d =>
    by_cases hva : vv = .action
    · subst hva
      simp only [toPInstr, Wire.encodeInstr] at henc
      obtain ⟨a, ha, hr⟩ := except_bind_ok henc
      obtain ⟨c, hc, hr2⟩ := except_bind_ok hr
      have hext := ((u32_ext ha).trans (entries_ext hc)).trans (u32_ext hr2)
      open_op (h.of_ext hext), 56
      apply WP.spec_bind (rd_table_enc hplat (by simpa using ha) hc hr2 h q
        (by rw [hq, size_pushU8]) tags lits)
      rintro r hr3
      rsimp
      intro op q' hq'
      obtain ⟨e1, rt, rd, rfl, hrd, hS, hF⟩ := hr3 op q' hq'
      refine ⟨e1, (by trivial), fun li hli _ => ?_⟩
      rw [← hrd]
      exact .jmpAct tbl rt rd (forall₂_lits href hF) (hS.mono hli)
    by_cases hvc : vv = .context
    · subst hvc
      simp [toPInstr, Wire.encodeInstr] at henc
    have hvv : vv = .principal ∨ vv = .resource := by cases vv <;> simp_all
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
      apply WP.spec_bind (var_enc _ q2 y2 (toU8_val hy2))
      rintro r hr3
      rcases r with x | e
      · have hxv := hr3 x rfl
        cases x <;> simp only [toVar] at hxv <;> try (exfalso; cases hxv; done)
        all_goals
          rsimp
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply WP.spec_bind (rd_table_enc hplat (by simpa using ha) hc hr2 h q2
            (by rw [hq2]; simp only [size_pushU8]) tags lits)
          rintro r hr4
          rcases r with ⟨o, p2⟩ | e
          · obtain ⟨e1, rt, rd, rfl, hrd, hS, hF⟩ := hr4 _ _ rfl
            rsimp
            intro op q' hq'
            cases hq'
            refine ⟨e1, (by trivial), fun li hli _ => ?_⟩
            rw [← hrd]
            first
              | exact .jmpUid .Principal tbl rt rd (.inl rfl) (forall₂_lits href hF) (hS.mono hli)
              | exact .jmpUid .Resource tbl rt rd (.inr rfl) (forall₂_lits href hF) (hS.mono hli)
          · rsimp; intro op q' hq'; cases hq'
      · rsimp; intro op q' hq'; cases hq'
  | not => noarg 8, .not
  | neg => noarg 9, .neg
  | isEmpty => noarg 10, .isEmpty
  | ret => noarg 7, .ret
  | eq => noarg 13, .eq
  | less => noarg 14, .less
  | lessEq => noarg 15, .lessEq
  | add => noarg 16, .add
  | sub => noarg 17, .sub
  | mul => noarg 18, .mul
  | mem => noarg 19, .mem
  | contains => noarg 20, .contains
  | containsAll => noarg 21, .containsAll
  | containsAny => noarg 22, .containsAny
  | hasTag => noarg 23, .hasTag
  | getTag => noarg 24, .getTag
  | ext e =>
    cases e with
    | offset => noarg 30, .offset
    | durationSince => noarg 31, .durationSince
    | decimalLt => noarg 32, .decimalLt
    | decimalLe => noarg 33, .decimalLe
    | decimalGt => noarg 34, .decimalGt
    | decimalGe => noarg 35, .decimalGe
    | toMilliseconds => noarg 58, .toMilliseconds
    | toSeconds => noarg 36, .toSeconds
    | toMinutes => noarg 37, .toMinutes
    | toHours => noarg 38, .toHours
    | toDays => noarg 39, .toDays
    | toTime => noarg 40, .toTime
    | toDate => noarg 41, .toDate
    | isIpv4 => noarg 42, .isIpv4
    | isIpv6 => noarg 43, .isIpv6
    | isLoopback => noarg 44, .isLoopback
    | isMulticast => noarg 45, .isMulticast
    | isInRange n => u32arg 46, .isInRange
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
    intro op q' hq'; cases hq'
    refine ⟨by simp [hq2, size_pushU8], (by trivial), fun _ _ _ => ?_⟩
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
    intro op q' hq'; cases hq'
    refine ⟨by rw [hq2]; simp [pushI64, size_pushU64, size_pushU8], (by trivial),
      fun _ _ _ => ?_⟩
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
      refine ⟨by rw [hq3]; simp [pushI64, size_pushU64, size_pushU8], rfl, fun _ _ _ => ?_⟩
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
      intro op q' hq'; cases hq'
      have H := hfin y2 q3 hy2 hq3
      exact ⟨H.1, trivial, H.2.2⟩
  | pushStr l =>
    simp only [toPInstr, Wire.encodeInstr, Except.ok.injEq] at henc
    subst henc
    open_op (h.of_ext ((BExt.pushU8 _ _).trans (BExt.pushU32 _ _))), 2
    apply WP.spec_bind (rd_ref_enc h q (by rw [hq, size_pushU8]) tags)
    intro r hr
    rsimp
    intro op q' hq'
    obtain ⟨e1, t', a, rfl, ht, ha⟩ := hr op q' hq'
    refine ⟨by rw [e1]; simp [size_pushU32, size_pushU8], (by trivial),
      fun _ _ _ => ?_⟩
    have : t' = mem.TAG_STR := by
      apply (UScalar.eq_equiv _ _).mpr; rw [toU8_val ht]; simp [mem.TAG_STR]; rfl
    rw [this]; exact .pushStr l a (litAddrs_get href ha)
  | pushUid l =>
    simp only [toPInstr, Wire.encodeInstr, Except.ok.injEq] at henc
    subst henc
    open_op (h.of_ext ((BExt.pushU8 _ _).trans (BExt.pushU32 _ _))), 2
    apply WP.spec_bind (rd_ref_enc h q (by rw [hq, size_pushU8]) tags)
    intro r hr
    rsimp
    intro op q' hq'
    obtain ⟨e1, t', a, rfl, ht, ha⟩ := hr op q' hq'
    refine ⟨by rw [e1]; simp [size_pushU32, size_pushU8], (by trivial),
      fun _ _ _ => ?_⟩
    have : t' = mem.TAG_UID := by
      apply (UScalar.eq_equiv _ _).mpr; rw [toU8_val ht]; simp [mem.TAG_UID]; rfl
    rw [this]; exact .pushUid l a (litAddrs_get href ha)
  | pushIp l =>
    simp only [toPInstr, Wire.encodeInstr, Except.ok.injEq] at henc
    subst henc
    open_op (h.of_ext ((BExt.pushU8 _ _).trans (BExt.pushU32 _ _))), 2
    apply WP.spec_bind (rd_ref_enc h q (by rw [hq, size_pushU8]) tags)
    intro r hr
    rsimp
    intro op q' hq'
    obtain ⟨e1, t', a, rfl, ht, ha⟩ := hr op q' hq'
    refine ⟨by rw [e1]; simp [size_pushU32, size_pushU8], (by trivial),
      fun _ _ _ => ?_⟩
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
    apply WP.spec_bind (var_enc vv q2 y2 (toU8_val hy2))
    rintro r hr
    rcases r with x | e
    · rsimp
      intro op q' hq'; cases hq'
      refine ⟨by simp [hq2, size_pushU8], (by trivial), fun _ _ _ => ?_⟩
      rw [← hr x rfl]; exact .loadVar x
    · rsimp; intro op q' hq'; cases hq'
  | tryEnd => noarg 51, .tryEnd
  | halt => noarg 53, .halt
  | setRes n => u32arg 48, .setRes
  | setErr n => u32arg 49, .setErr
  | tryBeg n => u32arg 50, .tryBeg
  | pick n => u32arg 52, .pick
  | dup n => u32arg 54, .dup
  | nip => noarg 55, .nip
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
    apply WP.spec_bind (cedar_error_enc err hast q2 y2 (toU8_val hy2))
    rintro r hr
    rcases r with x | e
    · rsimp
      intro op q' hq'; cases hq'
      refine ⟨by simp [hq2, size_pushU8], (by trivial), fun _ _ _ => ?_⟩
      rw [← hr x rfl]; exact .raise x
    · rsimp; intro op q' hq'; cases hq'
  | jmp t => u32arg 4, .jmp
  | jmpIfFalse t => u32arg 5, .jmpIfFalse
  | jmpIfTrue t => u32arg 6, .jmpIfTrue
  | mkSet n => u32arg 28, .mkSet
  | isType ety =>
    simp only [toPInstr, Wire.encodeInstr] at henc
    open_op (h.of_ext (str_ext henc)), 11
    apply WP.spec_bind (rd_string_enc henc h q (by rw [hq, size_pushU8]))
    rintro r hr
    rcases r with ⟨bs, q2⟩ | e
    · obtain ⟨hbs, hq2⟩ := hr _ _ rfl
      rsimp
      intro op q' hq'; cases hq'
      exact ⟨hq2, (by trivial), fun _ _ _ => .isType ety bs hbs⟩
    · rsimp; intro op q' hq'; cases hq'
  | getAttr a hint =>
    simp only [toPInstr, Wire.encodeInstr] at henc
    obtain ⟨b1, hb1, hb2⟩ := except_bind_ok henc
    obtain ⟨hlt, rfl⟩ := u32_ok hb2
    open_op (h.of_ext ((str_ext hb1).trans (BExt.pushU32 _ _))), 25
    apply WP.spec_bind (rd_string_enc hb1 (h.of_ext (BExt.pushU32 _ _)) q (by rw [hq, size_pushU8]))
    rintro r hr
    rcases r with ⟨bs, q2⟩ | e
    · obtain ⟨hbs, hq2⟩ := hr _ _ rfl
      rsimp
      apply WP.spec_bind (rd_word_enc h q2 hq2)
      rintro r ⟨y2, q3, rfl, -, hq3⟩
      rsimp
      intro op q' hq'; cases hq'
      exact ⟨by rw [hq3, size_pushU32], (by trivial), fun _ _ _ => .getAttr a hint bs y2 hbs⟩
    · rsimp; intro op q' hq'; cases hq'
  | hasAttr a =>
    simp only [toPInstr, Wire.encodeInstr] at henc
    open_op (h.of_ext (str_ext henc)), 26
    apply WP.spec_bind (rd_string_enc henc h q (by rw [hq, size_pushU8]))
    rintro r hr
    rcases r with ⟨bs, q2⟩ | e
    · obtain ⟨hbs, hq2⟩ := hr _ _ rfl
      rsimp
      intro op q' hq'; cases hq'
      exact ⟨hq2, (by trivial), fun _ _ _ => .hasAttr a bs hbs⟩
    · rsimp; intro op q' hq'; cases hq'
  | hasAttrs a as' =>
    simp only [toPInstr, Wire.encodeInstr] at henc
    open_op (h.of_ext (strs_ext henc)), 27
    apply WP.spec_bind (rd_chain_enc henc h q (by rw [hq, size_pushU8]))
    rintro r hr
    rcases r with ⟨ch, q2⟩ | e
    · obtain ⟨hch, hq2⟩ := hr _ _ rfl
      rsimp
      intro op q' hq'; cases hq'
      exact ⟨hq2, (by trivial), fun _ _ _ => .hasAttrs a as' ch hch⟩
    · rsimp; intro op q' hq'; cases hq'
  | like pt =>
    simp only [toPInstr, Wire.encodeInstr] at henc
    have hext := pattern_ext henc
    rw [pattern_eq] at henc
    obtain ⟨b1, hb1, hr2⟩ := except_bind_ok henc
    obtain ⟨hlt, rfl⟩ := u32_ok hb1
    open_op (h.of_ext hext), 12
    apply WP.spec_bind (rd_count_enc (h.of_ext (patL_ext hr2)) q (by rw [hq, size_pushU8]))
    rintro r hr
    rcases r with ⟨k, p1⟩ | e
    · obtain ⟨hk, hp1⟩ := hr _ _ rfl
      rsimp
      apply WP.spec_bind (rd_pattern_loop_enc v pt _ b' _ p1 0#usize k hr2 h
        (by rw [hp1, size_pushU32]) (by rw [hk]; simp; omega)
        (by simp [alloc.vec.Vec.length]))
      rintro r hr3
      rcases r with ⟨pat, p2⟩ | e
      · obtain ⟨hpat, hp2⟩ := hr3 _ _ rfl
        rsimp
        intro op q' hq'; cases hq'
        exact ⟨hp2, (by trivial), fun _ _ _ => .like pt pat (by simpa [Like.PatCorr] using hpat)⟩
      · rsimp; intro op q' hq'; cases hq'
    · rsimp; intro op q' hq'; cases hq'
  | mkRecord ks => exact absurd rfl (hmk ks)

/-- One instruction `encodeInstr b (toPInstr refs i)` decodes to an `op` with `OpRel li
    (litAddrs refs) i op` for every final literal segment `li` of at most
    `SEG_MAX` bytes extending the arena; the arena grows by at most the bytes of the
    instruction, provided it has room for them. -/
theorem decode_instr_enc (hplat : System.Platform.numBits = 64) (HK : MkRecHyp) (refs : Array Ref) (i : Instr) (href : RefOk refs i)
    {b b' : ByteArray} (henc : Wire.encodeInstr b (toPInstr refs i) = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size)
    (tags lits : alloc.vec.Vec Std.U8) (hroom : lits.val.length + (b'.size - b.size) ≤ Usize.max) :
    decode.decode_instr v pos tags lits ⦃ r lits1 => ∀ op q, r = .Ok (op, q) →
      q.val = b'.size ∧
      (lits.val <+: lits1.val ∧ lits1.val.length ≤ lits.val.length + (b'.size - b.size)) ∧
      ∀ li : alloc.vec.Vec Std.U8, lits1.val <+: li.val → li.length ≤ 2^30 →
        OpRel li (litAddrs refs) i op ⦄ := by
  by_cases hmk : ∃ ks, i = .mkRecord ks
  · obtain ⟨ks, rfl⟩ := hmk
    unfold decode.decode_instr
    simp only [toPInstr, Wire.encodeInstr] at henc
    have hext := optStrs_ext henc
    have hle := hext.size_le
    rw [size_pushU8] at hle
    open_op (h.of_ext hext), 29
    apply WP.spec_bind (HK henc h q (by rw [hq, size_pushU8]) lits (by rw [size_pushU8]; omega))
    rintro ⟨r, lits1⟩ hr
    rcases r with ⟨m, p1⟩ | e
    · obtain ⟨e1, ⟨e2, e2'⟩, e3⟩ := hr _ _ rfl
      rsimp
      intro op q' hq'; cases hq'
      refine ⟨e1, ⟨e2, by rw [size_pushU8] at e2'; omega⟩, fun li h1 h2 => ?_⟩
      exact .mkRecord ks m (e3 li h1 h2)
    · rsimp; intro op q' hq'; cases hq'
  · have hmk' : ∀ ks, i ≠ .mkRecord ks := fun ks he => hmk ⟨ks, he⟩
    apply spec_mono (decode_instr_core hplat refs i href hmk' henc h pos hp tags lits)
    rintro ⟨r, lits1⟩ hr op q hq
    obtain ⟨e1, rfl, e3⟩ := hr op q hq
    exact ⟨e1, ⟨List.prefix_refl _, Nat.le_add_right _ _⟩, e3⟩

/-! ### `scan_lits` returns

Only that it returns (no panic), which the `⦃ ⦄` statement of `decode_program` needs; what it
establishes about the arena is the literal side. -/

theorem no_tags_spec (n : Std.Usize) : decode.no_tags n ⦃ r => r.length = n.val ⦄ := by
  unfold decode.no_tags
  apply WP.spec_mono (alloc.vec.from_elem_spec core.clone.CloneU8 decode.NO_TAG n rfl)
  exact fun _ h => h.2

theorem lit_end_spec (lits : alloc.vec.Vec Std.U8) (o : Std.Usize) (ho : o.val < lits.length)
    (hl : lits.length ≤ 2^30) :
    decode.lit_end lits o ⦃ r => ∀ e, r = .Ok e → o.val < e.val ∧ e.val ≤ lits.length ⦄ := by
  unfold decode.lit_end
  step*
  all_goals first
    | (intro e he; cases he; scalar_tac)
    | (split <;> step*)

theorem scan_lits_loop_spec (lits tags : alloc.vec.Vec Std.U8) (o : Std.Usize)
    (ht : tags.length = lits.length) (ho : o.val ≤ lits.length) (hl : lits.length ≤ 2^30) :
    decode.scan_lits_loop lits tags o ⦃ _ => True ⦄ := by
  unfold decode.scan_lits_loop
  dsimp only
  split
  · apply WP.spec_bind (lit_end_spec lits o (by scalar_tac) hl)
    rintro r hr
    rcases r with e | err
    · obtain ⟨h1, h2⟩ := hr e rfl
      rsimp
      step as ⟨i1, hi1⟩
      step as ⟨x, back, hx, hback⟩
      refine scan_lits_loop_spec lits _ e ?_ h2 hl
      rw [hback]; simp [alloc.vec.Vec.length] at ht ⊢; exact ht
    · rsimp
  · simp
termination_by lits.length - o.val
decreasing_by scalar_decr_tac

theorem scan_lits_spec (lits : alloc.vec.Vec Std.U8) (hl : lits.length ≤ 2^30) :
    decode.scan_lits lits ⦃ _ => True ⦄ := by
  unfold decode.scan_lits
  simp only
  apply WP.spec_bind (no_tags_spec _)
  intro tags ht
  exact scan_lits_loop_spec lits tags 0#usize (by scalar_tac) (by simp) hl

/-! ### The instructions of a program -/

theorem encodeInstr_ext {b b' : ByteArray} {pi : PInstr} (h : Wire.encodeInstr b pi = .ok b') :
    BExt b b' := by
  by_cases hj : ∃ v tbl d, pi = .jmpact v tbl d
  · obtain ⟨v, tbl, d, rfl⟩ := hj
    cases v
    case context => simp [Wire.encodeInstr] at h
    all_goals
      simp only [Wire.encodeInstr] at h
      obtain ⟨a, ha, hr⟩ := except_bind_ok h
      obtain ⟨c, hc, hr2⟩ := except_bind_ok hr
    case action =>
      exact (((BExt.pushU8 _ _).trans (u32_ext ha)).trans (entries_ext hc)).trans (u32_ext hr2)
    all_goals
      exact ((((BExt.pushU8 _ _).trans (BExt.pushU8 _ _)).trans (u32_ext ha)).trans
        (entries_ext hc)).trans (u32_ext hr2)
  cases pi <;> first | exact absurd ⟨_, _, _, rfl⟩ hj | skip
  case errhlt e =>
    simp only [Wire.encodeInstr] at h
    split at h
    · simp only [Except.ok.injEq] at h; subst h
      exact (BExt.pushU8_of (BExt.pushU8_of (BExt.refl _)))
    · cases h
  all_goals simp only [Wire.encodeInstr, Except.ok.injEq] at h
  all_goals with_reducible first
    | (subst h
       repeat (first | apply BExt.pushU32_of | apply BExt.pushI64_of | apply BExt.pushU8_of)
       exact BExt.refl _)
    | exact (BExt.pushU8 _ _).trans (u32_ext h)
    | exact (BExt.pushU8 _ _).trans (str_ext h)
    | exact (BExt.pushU8 _ _).trans (pattern_ext h)
    | exact (BExt.pushU8 _ _).trans (strs_ext h)
    | exact (BExt.pushU8 _ _).trans (optStrs_ext h)
    | (obtain ⟨a, ha, hr⟩ := except_bind_ok h
       exact ((BExt.pushU8 _ _).trans (str_ext ha)).trans (u32_ext hr))

theorem instrsL_ext : ∀ {b b' : ByteArray} {is : List PInstr}, instrsL b is = .ok b' → BExt b b'
  | b, b', [], h => by cases h; exact BExt.refl _
  | b, b', i :: is, h => by
    obtain ⟨a, ha, hr⟩ := except_bind_ok h
    exact (encodeInstr_ext ha).trans (instrsL_ext hr)

/-- `op` is the decoding of `i` for every final literal arena that extends `lits` and has at
    most `SEG_MAX` bytes. -/
def OpR (la : Array UInt32) (lits : alloc.vec.Vec Std.U8) (i : Instr) (op : prog.Op) : Prop :=
  ∀ li : alloc.vec.Vec Std.U8, lits.val <+: li.val → li.length ≤ 2^30 →
    OpRel li la i op

theorem OpR.mono {la : Array UInt32} {lits lits1 : alloc.vec.Vec Std.U8} {i : Instr}
    {op : prog.Op} (h : OpR la lits i op) (hp : lits.val <+: lits1.val) : OpR la lits1 i op :=
  fun li h1 h2 => h li (hp.trans h1) h2

/-- `decode_instrs` is its loop from an empty vector: the capacity it reserves
    (at most the bytes left) is not part of the model. -/
theorem decode_instrs_eq (b tags lits : alloc.vec.Vec Std.U8) (pos n : Std.Usize)
    (hp : pos.val ≤ b.length) :
    decode.decode_instrs b pos n tags lits =
      decode.decode_instrs_loop b n tags lits (alloc.vec.Vec.new prog.Op) pos 0#usize := by
  unfold decode.decode_instrs
  dsimp only
  obtain ⟨r, hr, -⟩ := of_spec (Usize.sub_spec (x := alloc.vec.Vec.len b) (y := pos)
    (by scalar_tac))
  rw [hr, bind_ok]
  split <;> simp

theorem decode_instrs_loop_enc (hplat : System.Platform.numBits = 64) (HK : MkRecHyp) (refs : Array Ref) (v tags : alloc.vec.Vec Std.U8) :
    ∀ (rest : List Instr) (done : List Instr) (b b' : ByteArray) (ops : alloc.vec.Vec prog.Op)
    (lits : alloc.vec.Vec Std.U8) (pp i n : Std.Usize),
    instrsL b (rest.map (toPInstr refs)) = .ok b' → Pre b' v → pp.val = b.size →
    n.val = i.val + rest.length → ops.length = i.val → (∀ x ∈ rest, RefOk refs x) →
    lits.val.length ≤ pp.val →
    List.Forall₂ (OpR (litAddrs refs) lits) done ops.val →
    decode.decode_instrs_loop v n tags lits ops pp i ⦃ r lits1 => ∀ ops' q, r = .Ok (ops', q) →
      q.val = b'.size ∧ lits.val <+: lits1.val ∧
      List.Forall₂ (OpR (litAddrs refs) lits1) (done ++ rest) ops'.val ⦄
  | [], done, b, b', ops, lits, pp, i, n, henc, h, hp, hn, hops, hrefs, hlen, hrel => by
    cases henc
    unfold decode.decode_instrs_loop
    ite_else
    simp only [WP.spec_ok]
    intro ops' q hq; cases hq
    simp [hp, hrel]
  | x :: rest, done, b, b', ops, lits, pp, i, n, henc, h, hp, hn, hops, hrefs, hlen, hrel => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    simp at hn
    have h1 : Pre b1 v := h.of_ext (instrsL_ext hr)
    have hb1v := h1.size_le
    have hbb1 := (encodeInstr_ext hb1).size_le
    have hvmax : v.length ≤ Usize.max := v.property
    unfold decode.decode_instrs_loop
    ite_then
    apply WP.spec_bind (decode_instr_enc hplat HK refs x (hrefs x List.mem_cons_self) hb1
      h1 pp hp tags lits (by omega))
    rintro ⟨r, lits1⟩ hr1
    rcases r with ⟨op, q⟩ | e
    · obtain ⟨hq, ⟨hpre, hlen1⟩, hop⟩ := hr1 _ _ rfl
      rsimp
      have hl : ops.length < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec ops _ hl as ⟨ops1, hops1⟩
      step as ⟨i1, hi1⟩
      apply spec_mono (decode_instrs_loop_enc hplat HK refs v tags rest (done ++ [x]) b1 b' ops1 lits1 q
        i1 n hr h hq (by scalar_tac)
        (by have : ops1.length = ops.length + 1 := by simp [alloc.vec.Vec.length, hops1]
            scalar_tac)
        (fun y hy => hrefs y (List.mem_cons_of_mem _ hy)) (by omega)
        (by rw [hops1]
            exact List.rel_append (hrel.imp fun _ _ h => h.mono hpre) (.cons hop .nil)))
      rintro ⟨r, lits2⟩ hr2 ops' q' hq'
      obtain ⟨e1, e2, e3⟩ := hr2 ops' q' hq'
      exact ⟨e1, hpre.trans e2, by simpa using e3⟩
    · rsimp
      intro ops' q h; cases h

/-! ### The program -/

theorem toPacked_prog (c : Compiled) :
    (toPacked c).1.toList = c.instrs.toList.map (toPInstr (seedLits c.lits).2) := by
  simp [toPacked]

theorem toPacked_prog_size (c : Compiled) : (toPacked c).1.size = c.instrs.size := by
  simp [toPacked]

/-- The decoder inverts `encodeProgram` on the instruction stream: if `decode_program` accepts
    the bytes of `encodeProgram b (toPacked c).1 (toPacked c).2` (at the position after `b`), the
    program it returns is `WfP`, holds the arena of `toPacked c` at the start of its literal segment, and pairs instruction by
    instruction with `c` (`ProgSim`) for the literal table `litAddrs (seedLits c.lits).2`.

    Hypotheses: `MkRecHyp` (the spec of `rd_mkrec`) and `RefOk` (every
    `pushStr`/`pushUid`/`pushIp` index is in the table of `seedLits`); `Decode.lean` proves
    both. -/
theorem decode_program_enc (hplat : System.Platform.numBits = 64) (HK : MkRecHyp) (c : Compiled)
    (hrefs : ∀ i ∈ c.instrs.toList, RefOk (seedLits c.lits).2 i) {b b' : ByteArray}
    (henc : Wire.encodeProgram b (toPacked c).1 (toPacked c).2 = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size) :
    decode.decode_program v pos ⦃ r => ∀ rp q, r = .Ok (rp, q) →
      q.val = b'.size ∧ Heights.WfP rp ∧ ProgSim c rp (litAddrs (seedLits c.lits).2) ∧
      (toPacked c).2.data.data.toList <+: rp.lits.val.map toU8 ∧ rp.lits.length ≤ 2^30 ⦄ := by
  rw [encodeProgram_eq] at henc
  obtain ⟨b1, hb1, henc⟩ := except_bind_ok henc
  obtain ⟨hlt1, rfl⟩ := u32_ok hb1
  obtain ⟨b2, hb2, hr⟩ := except_bind_ok henc
  obtain ⟨hlt2, rfl⟩ := u32_ok hb2
  rw [toPacked_prog] at hr
  rw [toPacked_prog_size] at hlt2 hr
  set A := (toPacked c).2.data
  have h2 : Pre (pushU32 (pushBytes (pushU32 b A.size.toUInt32) A) c.instrs.size.toUInt32) v :=
    h.of_ext (instrsL_ext hr)
  have hA : Pre (pushBytes (pushU32 b A.size.toUInt32) A) v := h2.of_ext (BExt.pushU32 _ _)
  have hlA := hA.size_le
  rw [size_pushBytes, size_pushU32] at hlA
  have hbA := hA.bytes_append
  unfold decode.decode_program
  simp only [with_capacity_eq_new]
  apply WP.spec_bind (rd_word_enc (hA.of_ext (BExt.pushBytes _ _)) pos hp)
  rintro r ⟨alen, p, rfl, halen, hp1⟩
  have halv : alen.val = A.size := by
    rw [toU32_val halen]; exact UInt32.toNat_ofNat_of_lt' hlt1
  rsimp
  step as ⟨alen1, halen1⟩
  have ha1 : alen1.val = A.size := by rw [halen1, U32.cast_Usize_val_eq, halv]
  step as ⟨i1, hi1, hi1'⟩
  ite_else
  step as ⟨p1, hp1'⟩
  apply WP.spec_bind seg_max_spec
  intro smax hsmax
  split
  · simp only [WP.spec_ok]; intro rp q h; cases h
  · rename_i hsm
    have hAs : A.size ≤ 2^30 := by scalar_tac
    have hkr : decode.KEYS_ROOM.val = 64 := by unfold decode.KEYS_ROOM; rfl
    step as ⟨cap, hcap⟩
    apply WP.spec_bind (push_bytes_spec (alloc.vec.Vec.new Std.U8) v p alen1
      (by scalar_tac) (by simp [alloc.vec.Vec.length]; scalar_tac))
    intro lits hlits
    have hlitsA : lits.val.map toU8 = A.data.toList := by
      rw [hlits]; simp only [alloc.vec.Vec.new]
      rw [ha1, hp1]
      have := hbA
      rw [size_pushU32] at this
      simpa using this
    have hll : lits.length ≤ 2^30 := by
      have := congrArg List.length hlitsA
      simp [ByteArray.size_data] at this
      simp only [alloc.vec.Vec.length]; omega
    apply WP.spec_bind (scan_lits_spec lits hll)
    intro r _
    rcases r with tags | e
    · rsimp
      apply WP.spec_bind (rd_count_enc h2 p1 (by
        rw [hp1', hp1, ha1, size_pushBytes, size_pushU32]))
      rintro r hr2
      rcases r with ⟨n, p2⟩ | e
      · obtain ⟨hn, hp2⟩ := hr2 _ _ rfl
        rsimp
        rw [decode_instrs_eq _ _ _ _ _ (by
          have := h2.size_le; rw [hp2]; simp only [size_pushU32] at this ⊢; omega)]
        apply WP.spec_bind (decode_instrs_loop_enc hplat HK _ v tags c.instrs.toList [] _ b' _ lits p2
          0#usize n hr h (by rw [hp2, size_pushU32])
          (by rw [hn]; simp; omega)
          (by simp [alloc.vec.Vec.length]) hrefs
          (by
            have := congrArg List.length hlitsA
            simp only [List.length_map, Array.length_toList, ByteArray.size_data] at this
            rw [this]; simp only [hp2, size_pushBytes, size_pushU32]; omega)
          (by simp))
        rintro ⟨r, lits1⟩ hr3
        rcases r with ⟨ops, p3⟩ | e
        · obtain ⟨hp3, hpre, hrel⟩ := hr3 _ _ rfl
          rsimp
          split
          · simp only [WP.spec_ok]; intro rp q h; cases h
          · rename_i hl1
            have hl1' : lits1.length ≤ 2^30 := by scalar_tac
            apply WP.spec_bind (Heights.verify_wf ops lits1)
            rintro r hr4
            rcases r with rp | e
            · obtain ⟨hwf, hops, hlits⟩ := hr4 rp rfl
              simp only [WP.spec_ok]
              intro rp' q h; cases h
              refine ⟨hp3, hwf, ⟨?_, ?_⟩, ?_, by rw [hlits]; exact hl1'⟩
              · rw [hops, ← Array.length_toList]
                simpa using hrel.length_eq
              · intro pc i op hi hop
                rw [hops] at hop
                rw [← Array.getElem?_toList] at hi
                simp only [List.nil_append] at hrel
                obtain ⟨hpc, rfl⟩ := List.getElem?_eq_some_iff.mp hi
                obtain ⟨hpc', rfl⟩ := List.getElem?_eq_some_iff.mp hop
                rw [hlits]
                exact (List.forall₂_iff_get.mp hrel).2 pc hpc hpc' lits1 (List.prefix_refl _) hl1'
              · rw [hlits, ← hlitsA]
                exact (List.IsPrefix.map toU8 hpre)
            · simp only [WP.spec_ok]; intro rp q h; cases h
        · rsimp; intro rp q h; cases h
      · rsimp; intro rp q h; cases h
    · simp only [WP.spec_ok]; intro rp q h; cases h

end CedarxProofs.DecodeInstr
