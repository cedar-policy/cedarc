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

import CedarxProofs.SchemaCheck
import CedarxProofs.DecodeInstr
import CedarcSpec.Thm.SchemaSorted

/-!
# The schema decoder

`decode_schema_correct`: on the bytes `Cedarc.Schema.encodeSchema sid cs` returns, `decode_schema`
(`kernel/src/schema.rs`), if it returns `Ok ks`, returns tables `ks` related to `cs` by
`SchemaCheck.KSR`. The decoders are specified, as in `DecodeInstr.lean`, by what they return
on a buffer that starts with the encoder's output (`Pre`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Data
open Cedarc.Schema

namespace CedarxProofs.SchemaDecode

open CedarxProofs CedarxProofs.SchemaCheck CedarxProofs.DecodeInstr
open CedarxProofs.Index (ukb)

/-! ### The writers are those of the compiled policy set -/

theorem wu32_eq : Cedarc.Schema.wu32 = (wire% u32) := by
  funext b n; unfold Cedarc.Schema.wu32; wire_delta u32; rfl

theorem wstr_eq : Cedarc.Schema.wstr = (wire% str) := by
  funext b s; unfold Cedarc.Schema.wstr; wire_delta str; rw [wu32_eq]

theorem wu32_ok {b b' : ByteArray} {n : Nat} (h : Cedarc.Schema.wu32 b n = .ok b') :
    n < 2^32 ∧ b' = pushU32 b n.toUInt32 := u32_ok (wu32_eq ▸ h)

theorem wu32_ext {b b' : ByteArray} {n : Nat} (h : Cedarc.Schema.wu32 b n = .ok b') : BExt b b' := by
  obtain ⟨-, rfl⟩ := wu32_ok h; exact BExt.pushU32 _ _

theorem wstr_ext {b b' : ByteArray} {s : String} (h : Cedarc.Schema.wstr b s = .ok b') : BExt b b' :=
  str_ext (wstr_eq ▸ h)

theorem witems_ext {α} {f : ByteArray → α → Except String ByteArray}
    (hf : ∀ b b' x, f b x = .ok b' → BExt b b') :
    ∀ {b b' : ByteArray} {xs : List α}, witems f b xs = .ok b' → BExt b b'
  | b, b', [], h => by cases h; exact BExt.refl _
  | b, b', x :: xs, h => by
    obtain ⟨a, ha, hr⟩ := except_bind_ok h
    exact (hf _ _ _ ha).trans (witems_ext hf hr)

theorem wlist_ext {α} {f : ByteArray → α → Except String ByteArray}
    (hf : ∀ b b' x, f b x = .ok b' → BExt b b') {b b' : ByteArray} {xs : List α}
    (h : wlist b xs f = .ok b') : BExt b b' := by
  obtain ⟨a, ha, hr⟩ := except_bind_ok h
  exact (wu32_ext ha).trans (witems_ext hf hr)

theorem weids_ext {b b' : ByteArray} {e : Eids} (h : weids b e = .ok b') : BExt b b' := by
  cases e with
  | any => cases h; exact BExt.pushU8 _ _
  | oneOf es => exact (BExt.pushU8 _ _).trans (wlist_ext (fun _ _ _ h => wstr_ext h) h)

theorem wfield_ext {b b' : ByteArray} {f : Attr × Bool × Nat} (h : wfield b f = .ok b') :
    BExt b b' := by
  obtain ⟨a, ha, hr⟩ := except_bind_ok h
  exact ((wstr_ext ha).trans (BExt.pushU8 _ _)).trans (wu32_ext hr)

theorem wnode_ext {b b' : ByteArray} {n : Node} (h : wnode b n = .ok b') : BExt b b' := by
  cases n <;> simp only [wnode] at h
  all_goals first
    | (cases h; exact BExt.pushU8 _ _)
    | exact (BExt.pushU8 _ _).trans (wu32_ext h)
    | exact (BExt.pushU8 _ _).trans (wlist_ext (fun _ _ _ h => wfield_ext h) h)
    | (obtain ⟨a, ha, hr⟩ := except_bind_ok h
       exact ((BExt.pushU8 _ _).trans (wstr_ext ha)).trans (weids_ext hr))

theorem wuid_ext {b b' : ByteArray} {u : EntityUID} (h : wuid b u = .ok b') : BExt b b' := by
  obtain ⟨a, ha, hr⟩ := except_bind_ok h
  exact (wstr_ext ha).trans (wstr_ext hr)

theorem wentry_ext {b b' : ByteArray} {e : Cedarc.Schema.EntityEntry} (h : wentry b e = .ok b') :
    BExt b b' := by
  unfold wentry at h
  obtain ⟨a1, h1, h⟩ := except_bind_ok h
  obtain ⟨a2, h2, h⟩ := except_bind_ok h
  obtain ⟨a3, h3, h⟩ := except_bind_ok h
  obtain ⟨a4, h4, h⟩ := except_bind_ok h
  have e4 := (((wstr_ext h1).trans (weids_ext h2)).trans (wu32_ext h3)).trans
    (wlist_ext (fun _ _ _ h => wu32_ext h) h4)
  cases ht : e.tags with
  | some t => rw [ht] at h; exact e4.trans ((BExt.pushU8 _ _).trans (wu32_ext h))
  | none => rw [ht] at h; cases h; exact e4.trans (BExt.pushU8 _ _)

theorem waction_ext {b b' : ByteArray} {a : Cedarc.Schema.ActionEntry} (h : waction b a = .ok b') :
    BExt b b' := by
  unfold waction at h
  obtain ⟨a1, h1, h⟩ := except_bind_ok h
  obtain ⟨a2, h2, h⟩ := except_bind_ok h
  obtain ⟨a3, h3, h⟩ := except_bind_ok h
  obtain ⟨a4, h4, h⟩ := except_bind_ok h
  exact ((((wuid_ext h1).trans (wlist_ext (fun _ _ _ h => wuid_ext h) h2)).trans
    (wlist_ext (fun _ _ _ h => wu32_ext h) h3)).trans
    (wlist_ext (fun _ _ _ h => wu32_ext h) h4)).trans (wu32_ext h)

/-! ### Each item takes a byte

A counted list of `n` items takes at least `n` bytes after its count, which is what `rd_count`
checks. -/

theorem wu32_size {b b' : ByteArray} {n : Nat} (h : Cedarc.Schema.wu32 b n = .ok b') :
    b.size + 4 ≤ b'.size := by
  obtain ⟨-, rfl⟩ := wu32_ok h; rw [size_pushU32]

theorem wstr_size {b b' : ByteArray} {s : String} (h : Cedarc.Schema.wstr b s = .ok b') :
    b.size + 4 ≤ b'.size := by
  obtain ⟨-, rfl⟩ := str_ok (wstr_eq ▸ h)
  rw [size_pushBytes, size_pushU32]; omega

theorem wfield_size {b b' : ByteArray} {f : Attr × Bool × Nat} (h : wfield b f = .ok b') :
    b.size + 1 ≤ b'.size := by
  obtain ⟨a, ha, hr⟩ := except_bind_ok h
  have h1 := wstr_size ha
  have h2 := ((BExt.pushU8 _ _).trans (wu32_ext hr)).size_le
  omega

theorem wnode_size {b b' : ByteArray} {n : Node} (h : wnode b n = .ok b') :
    b.size + 1 ≤ b'.size := by
  have key : ∀ c, BExt (pushU8 b c) b' → b.size + 1 ≤ b'.size := fun c e => by
    have := e.size_le; rw [size_pushU8] at this; exact this
  cases n <;> simp only [wnode] at h
  all_goals first
    | (cases h; exact key _ (BExt.refl _))
    | exact key _ (wu32_ext h)
    | exact key _ (wlist_ext (fun _ _ _ h => wfield_ext h) h)
    | (obtain ⟨a, ha, hr⟩ := except_bind_ok h
       exact key _ ((wstr_ext ha).trans (weids_ext hr)))

theorem wuid_size {b b' : ByteArray} {u : EntityUID} (h : wuid b u = .ok b') :
    b.size + 1 ≤ b'.size := by
  obtain ⟨a, ha, hr⟩ := except_bind_ok h
  have h1 := wstr_size ha
  have h2 := (wstr_ext hr).size_le
  omega

theorem wentry_size {b b' : ByteArray} {e : Cedarc.Schema.EntityEntry} (h : wentry b e = .ok b') :
    b.size + 1 ≤ b'.size := by
  unfold wentry at h
  obtain ⟨a1, h1, h⟩ := except_bind_ok h
  obtain ⟨a2, h2, h⟩ := except_bind_ok h
  obtain ⟨a3, h3, h⟩ := except_bind_ok h
  obtain ⟨a4, h4, h⟩ := except_bind_ok h
  have e1 := wstr_size h1
  have e4 := ((weids_ext h2).trans (wu32_ext h3)).trans
    (wlist_ext (fun _ _ _ h => wu32_ext h) h4)
  have e2 : BExt a1 b' := by
    cases ht : e.tags with
    | some t => rw [ht] at h; exact e4.trans ((BExt.pushU8 _ _).trans (wu32_ext h))
    | none => rw [ht] at h; cases h; exact e4.trans (BExt.pushU8 _ _)
  have := e2.size_le
  omega

theorem waction_size {b b' : ByteArray} {a : Cedarc.Schema.ActionEntry} (h : waction b a = .ok b') :
    b.size + 1 ≤ b'.size := by
  unfold waction at h
  obtain ⟨a1, h1, h⟩ := except_bind_ok h
  obtain ⟨a2, h2, h⟩ := except_bind_ok h
  obtain ⟨a3, h3, h⟩ := except_bind_ok h
  obtain ⟨a4, h4, h⟩ := except_bind_ok h
  have e1 := wuid_size h1
  have e2 := ((wlist_ext (fun _ _ _ h => wuid_ext h) h2).trans
    ((wlist_ext (fun _ _ _ h => wu32_ext h) h3).trans
      ((wlist_ext (fun _ _ _ h => wu32_ext h) h4).trans (wu32_ext h)))).size_le
  omega

theorem witems_size {α} {f : ByteArray → α → Except String ByteArray}
    (hf : ∀ b b' x, f b x = .ok b' → b.size + 1 ≤ b'.size) :
    ∀ {b b' : ByteArray} {xs : List α}, witems f b xs = .ok b' → b.size + xs.length ≤ b'.size
  | b, b', [], h => by cases h; simp
  | b, b', x :: xs, h => by
    obtain ⟨a, ha, hr⟩ := except_bind_ok h
    have h1 := hf _ _ _ ha
    have h2 := witems_size hf hr
    simp only [List.length_cons]; omega

/-- The count of a list that takes at least one byte per item is at most the bytes after it. -/
theorem count_le {α} {f : ByteArray → α → Except String ByteArray}
    (hf : ∀ b b' x, f b x = .ok b' → b.size + 1 ≤ b'.size) {b b' : ByteArray} {x : UInt32}
    {xs : List α} {v : alloc.vec.Vec Std.U8} (hr : witems f (pushU32 b x) xs = .ok b')
    (h : Pre b' v) (hx : x.toNat = xs.length) : x.toNat ≤ v.length - (b.size + 4) := by
  have h1 := witems_size hf hr
  have h2 := h.size_le
  rw [size_pushU32] at h1
  omega

/-! ### Reading what the writers wrote -/

theorem rd_u8_enc {b : ByteArray} {x : UInt8} {v : alloc.vec.Vec Std.U8} (h : Pre (pushU8 b x) v)
    (pos : Std.Usize) (hp : pos.val = b.size) :
    schema.rd_u8 v pos ⦃ r => ∃ y q, r = .Ok (y, q) ∧ toU8 y = x ∧ q.val = b.size + 1 ⦄ := by
  unfold schema.rd_u8
  apply WP.spec_bind (rd_byte_enc h pos hp)
  rintro r ⟨y, q, rfl, hy, hq⟩
  simp only [WP.spec_ok]; exact ⟨y, q, rfl, hy, hq⟩

theorem rd_u32w_enc {b : ByteArray} {x : UInt32} {v : alloc.vec.Vec Std.U8}
    (h : Pre (pushU32 b x) v) (pos : Std.Usize) (hp : pos.val = b.size) :
    schema.rd_u32w v pos ⦃ r => ∃ y q, r = .Ok (y, q) ∧ toU32 y = x ∧ q.val = b.size + 4 ⦄ := by
  unfold schema.rd_u32w
  apply WP.spec_bind (rd_word_enc h pos hp)
  rintro r ⟨y, q, rfl, hy, hq⟩
  simp only [WP.spec_ok]; exact ⟨y, q, rfl, hy, hq⟩

theorem rd_count_enc_complete {b : ByteArray} {x : UInt32} {v : alloc.vec.Vec Std.U8}
    (h : Pre (pushU32 b x) v) (pos : Std.Usize) (hp : pos.val = b.size)
    (hn : x.toNat ≤ v.length - (b.size + 4)) :
    decode.rd_count v pos ⦃ r => ∃ n q, r = .Ok (n, q) ∧ n.val = x.toNat ∧ q.val = b.size + 4 ⦄ := by
  unfold decode.rd_count
  apply WP.spec_bind (rd_word_enc h pos hp)
  rintro r ⟨y, q, rfl, hy, hq⟩
  have hl := h.size_le
  rw [size_pushU32] at hl
  have hyv : y.val = x.toNat := by rw [← toU32_toNat, hy]
  rsimp
  step*

/-- `rd_n` returns the count, if the bytes after it are at least that many. -/
theorem rd_n_enc {b : ByteArray} {x : UInt32} {v : alloc.vec.Vec Std.U8}
    (h : Pre (pushU32 b x) v) (pos : Std.Usize) (hp : pos.val = b.size)
    (hn : x.toNat ≤ v.length - (b.size + 4)) :
    schema.rd_n v pos ⦃ r => ∃ n q, r = .Ok (n, q) ∧ n.val = x.toNat ∧ q.val = b.size + 4 ⦄ := by
  unfold schema.rd_n
  apply WP.spec_bind (rd_count_enc_complete h pos hp hn)
  rintro r ⟨n, q, rfl, hn', hq⟩
  simp only [WP.spec_ok]
  exact ⟨n, q, rfl, hn', hq⟩

theorem wstr_toList {b b' : ByteArray} {s : String} (hs : Cedarc.Schema.wstr b s = .ok b') :
    b'.data.toList = b.data.toList ++ (le32 (utf8 s).length.toUInt32 ++ utf8 s) ∧
      (utf8 s).length < 2^32 := by
  obtain ⟨hsz, rfl⟩ := str_ok (wstr_eq ▸ hs)
  have hu : (utf8 s).length = s.toUTF8.size := by simp [utf8, ByteArray.size_data]
  refine ⟨?_, by rw [hu]; exact hsz⟩
  simp only [pushBytes, ByteArray.data_append, Array.toList_append, pushU32_toList, utf8,
    List.append_assoc, Array.length_toList, ByteArray.size_data]

theorem toList_length (b : ByteArray) : b.data.toList.length = b.size := by
  simp [ByteArray.size_data]

/-- The bytes `X` an encoder appended to `b` are in `v` from `b.size`. -/
theorem pre_vbytes {b b' : ByteArray} {X : List UInt8} {v : alloc.vec.Vec Std.U8} (h : Pre b' v)
    (hb : b'.data.toList = b.data.toList ++ X) :
    b.size + X.length ≤ v.length ∧ vbytes v b.size X.length = X ∧ b'.size = b.size + X.length := by
  have hsz : b'.size = b.size + X.length := by
    rw [← toList_length, ← toList_length, hb, List.length_append]
  refine ⟨by have := h.size_le; omega, ?_, hsz⟩
  obtain ⟨r, hr⟩ := h
  rw [hb] at hr
  simp only [vbytes, List.map_take, List.map_drop, ← hr, List.append_assoc]
  rw [List.drop_left' (toList_length b), List.take_left' rfl]

theorem rd_str_enc {b b' : ByteArray} {s : String} (hs : Cedarc.Schema.wstr b s = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size) :
    schema.rd_str v pos ⦃ r => ∃ x q, r = .Ok (x, q) ∧
      SpR v x (utf8 s) ∧ x.o.val = b.size + 4 ∧ q.val = b'.size ⦄ := by
  obtain ⟨hb', hlt⟩ := wstr_toList hs
  obtain ⟨hsz, rfl⟩ := str_ok (wstr_eq ▸ hs)
  have hu : (utf8 s).length = s.toUTF8.size := by simp [utf8, ByteArray.size_data]
  have hP : Pre (pushU32 b s.toUTF8.size.toUInt32) v := h.of_ext (BExt.pushBytes _ _)
  have hb2 : (pushBytes (pushU32 b s.toUTF8.size.toUInt32) s.toUTF8).data.toList =
      (pushU32 b s.toUTF8.size.toUInt32).data.toList ++ utf8 s := by
    simp only [pushBytes, ByteArray.data_append, Array.toList_append, utf8]
  obtain ⟨hin, hby, hsz'⟩ := pre_vbytes h hb2
  rw [size_pushU32] at hin hby hsz'
  unfold schema.rd_str
  apply WP.spec_bind (rd_u32w_enc hP pos hp)
  rintro r ⟨y, q, rfl, hy, hq⟩
  rsimp
  have hyv : y.val = s.toUTF8.size := by
    have : (toU32 y).toNat = s.toUTF8.size.toUInt32.toNat := by rw [hy]
    rw [toU32_toNat] at this; rw [this]; exact UInt32.toNat_ofNat_of_lt' hsz
  split
  · exfalso; scalar_tac
  · step as ⟨i1, hi1⟩
    step as ⟨i3, hi3⟩
    split
    · exfalso; rename_i hgt
      have : i1.val = s.toUTF8.size := by rw [hi1, U32.cast_Usize_val_eq, hyv]
      scalar_tac
    · step as ⟨i2, hi2⟩
      have hi1v : i1.val = (utf8 s).length := by rw [hi1, U32.cast_Usize_val_eq, hyv, hu]
      refine ⟨_, _, rfl, ⟨?_, ?_⟩, hq, ?_⟩
      · simp only; rw [hq, hi1v]; exact hin
      · simp only [sb]; rw [hq, hi1v]; exact hby
      · rw [hi2, hq, hi1v, hsz']

theorem rd_lstr_enc {b b' : ByteArray} {s : String} (hs : Cedarc.Schema.wstr b s = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size) :
    schema.rd_lstr v pos ⦃ r => ∃ x q, r = .Ok (x, q) ∧
      SpR v x (le32 (utf8 s).length.toUInt32 ++ utf8 s) ∧ x.o.val = b.size ∧ q.val = b'.size ⦄ := by
  obtain ⟨hb', hlt⟩ := wstr_toList hs
  obtain ⟨hin, hby, hsz⟩ := pre_vbytes h hb'
  unfold schema.rd_lstr
  apply WP.spec_bind (rd_str_enc hs h pos hp)
  rintro r ⟨x, q, rfl, -, -, hq⟩
  rsimp
  step as ⟨i, hi⟩
  refine ⟨_, _, rfl, ⟨?_, ?_⟩, hp, hq⟩
  · simp only; rw [hi, hq, hp]; omega
  · simp only [sb]; rw [hi, hq, hp, hsz, Nat.add_sub_cancel_left]; exact hby

theorem wuid_toList {b b' : ByteArray} {u : EntityUID} (hs : wuid b u = .ok b') :
    b'.data.toList = b.data.toList ++ ukb u ∧ (utf8 (encName u.ty)).length < 2^32 := by
  unfold wuid at hs
  obtain ⟨b0, hb0, hb1⟩ := except_bind_ok hs
  obtain ⟨h0, l0⟩ := wstr_toList hb0
  obtain ⟨h1, -⟩ := wstr_toList hb1
  refine ⟨?_, l0⟩
  rw [h1, h0]
  simp [ukb, uidKeyBytes, List.append_assoc]

theorem rd_uid_enc {b b' : ByteArray} {u : EntityUID} (hs : wuid b u = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size) :
    schema.rd_uid v pos ⦃ r => ∃ x q, r = .Ok (x, q) ∧
      SpR v x (ukb u) ∧ (utf8 (encName u.ty)).length < 2^32 ∧ q.val = b'.size ⦄ := by
  obtain ⟨hb', hlt⟩ := wuid_toList hs
  obtain ⟨hin, hby, hsz⟩ := pre_vbytes h hb'
  unfold wuid at hs
  obtain ⟨b0, hb0, hb1⟩ := except_bind_ok hs
  unfold schema.rd_uid
  apply WP.spec_bind (rd_lstr_enc hb0 (h.of_ext (wstr_ext hb1)) pos hp)
  rintro r ⟨x, q, rfl, -, -, hq⟩
  rsimp
  apply WP.spec_bind (rd_lstr_enc hb1 h q hq)
  rintro r ⟨x2, q2, rfl, -, -, hq2⟩
  rsimp
  step as ⟨i, hi⟩
  refine ⟨_, _, rfl, ⟨?_, ?_⟩, hlt, hq2⟩
  · simp only; rw [hi, hq2, hp]; omega
  · simp only [sb]; rw [hi, hq2, hp, hsz, Nat.add_sub_cancel_left]; exact hby

theorem utf8_length_lt {b b' : ByteArray} {s : String} (hs : Cedarc.Schema.wstr b s = .ok b') :
    (utf8 s).length < 2^32 := (wstr_toList hs).2

theorem rd_words_loop_enc (v : alloc.vec.Vec Std.U8) : ∀ (ns : List Nat) (b b' : ByteArray)
    (acc : alloc.vec.Vec Std.U32) (pp i k : Std.Usize), witems Cedarc.Schema.wu32 b ns = .ok b' →
    Pre b' v → pp.val = b.size → k.val = i.val + ns.length → acc.length = i.val →
    schema.rd_words_loop v k acc pp i ⦃ r => ∃ ws q, r = .Ok (ws, q) ∧
      ws.val.map (·.val) = acc.val.map (·.val) ++ ns ∧ q.val = b'.size ⦄
  | [], b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    cases henc
    unfold schema.rd_words_loop
    ite_else
    simp only [WP.spec_ok]
    exact ⟨_, _, rfl, by simp, hp⟩
  | n :: ns, b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    obtain ⟨hlt, rfl⟩ := wu32_ok hb1
    have h1 : Pre (pushU32 b n.toUInt32) v := h.of_ext (witems_ext (fun _ _ _ h => wu32_ext h) hr)
    simp at hk
    unfold schema.rd_words_loop
    ite_then
    apply WP.spec_bind (rd_u32w_enc h1 pp hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    rsimp
    have hl : acc.length < Usize.max := by scalar_tac
    step with alloc.vec.Vec.push_spec acc _ hl as ⟨acc1, hacc1⟩
    step as ⟨i1, hi1⟩
    apply WP.spec_mono (rd_words_loop_enc v ns _ b' acc1 q i1 k hr h
      (by rw [hq, size_pushU32]) (by scalar_tac)
      (by have : acc1.length = acc.length + 1 := by simp [alloc.vec.Vec.length, hacc1]
          scalar_tac))
    rintro r ⟨ws, q', rfl, e1, e2⟩
    refine ⟨ws, q', rfl, ?_, e2⟩
    have hy' : y.val = n := by
      rw [← toU32_toNat, hy]; simp; omega
    rw [e1, hacc1]; simp [hy']

theorem rd_word_list_enc {b b' : ByteArray} {ns : List Nat}
    (henc : wlist b ns Cedarc.Schema.wu32 = .ok b') {v : alloc.vec.Vec Std.U8} (h : Pre b' v)
    (pos : Std.Usize) (hp : pos.val = b.size) :
    schema.rd_word_list v pos ⦃ r => ∃ ws q, r = .Ok (ws, q) ∧ ws.val.map (·.val) = ns ∧
      q.val = b'.size ⦄ := by
  obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
  obtain ⟨hlt, rfl⟩ := wu32_ok hb1
  unfold schema.rd_word_list
  apply WP.spec_bind (rd_n_enc (h.of_ext (witems_ext (fun _ _ _ h => wu32_ext h) hr)) pos hp
    (count_le (fun _ _ _ h => by have := wu32_size h; omega) hr h (by simp; omega)))
  rintro r ⟨n, q, rfl, hn, hq⟩
  rsimp
  unfold schema.rd_words
  apply WP.spec_mono (rd_words_loop_enc v ns _ b' _ q 0#usize n hr h (by rw [hq, size_pushU32])
    (by simp only [hn]; simp; omega) (by simp [alloc.vec.Vec.length]))
  rintro r ⟨ws, q', rfl, e1, e2⟩
  exact ⟨ws, q', rfl, by simpa using e1, e2⟩

theorem rd_eid_keys_loop_enc (v : alloc.vec.Vec Std.U8) :
    ∀ (es : List String) (b b' : ByteArray) (acc : alloc.vec.Vec schema.Span) (pp i k : Std.Usize),
    witems Cedarc.Schema.wstr b es = .ok b' →
    Pre b' v → pp.val = b.size → k.val = i.val + es.length → acc.length = i.val →
    schema.rd_eid_keys_loop v k acc pp i ⦃ r => ∃ ks q, r = .Ok (ks, q) ∧
      (∃ ys, ks.val = acc.val ++ ys ∧ List.Forall₂ (fun k e => SpR v k (eidKey e)) ys es) ∧
      q.val = b'.size ⦄
  | [], b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    cases henc
    unfold schema.rd_eid_keys_loop
    ite_else
    simp only [WP.spec_ok]
    exact ⟨_, _, rfl, ⟨[], by simp, .nil⟩, hp⟩
  | e :: es, b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    have h1 : Pre b1 v := h.of_ext (witems_ext (fun _ _ _ h => wstr_ext h) hr)
    simp at hk
    unfold schema.rd_eid_keys_loop
    ite_then
    apply WP.spec_bind (rd_lstr_enc hb1 h1 pp hp)
    rintro r ⟨x, q, rfl, hx, -, hq⟩
    rsimp
    have hl : acc.length < Usize.max := by scalar_tac
    step with alloc.vec.Vec.push_spec acc _ hl as ⟨acc1, hacc1⟩
    step as ⟨i1, hi1⟩
    apply WP.spec_mono (rd_eid_keys_loop_enc v es b1 b' acc1 q i1 k hr h hq
      (by scalar_tac)
      (by have : acc1.length = acc.length + 1 := by simp [alloc.vec.Vec.length, hacc1]
          scalar_tac))
    rintro r ⟨ws, q', rfl, ⟨ys, e1, e2⟩, e3⟩
    exact ⟨ws, q', rfl, ⟨_ :: ys, by rw [e1, hacc1, List.append_assoc]; rfl, .cons hx e2⟩, e3⟩

/-- A list of strings is strictly increasing if each one is below the next. -/
theorem pairwise_iff_succ {es : List String} :
    es.Pairwise (· < ·) ↔ ∀ (m : Nat) (hm : m + 1 < es.length), es[m] < es[m + 1] := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h m hm; exact h m (m + 1) (by omega) hm (by omega)
  · intro h i j hi hj hij
    induction j, hij using Nat.le_induction with
    | base => exact h i hj
    | succ k hk ih =>
      exact Cedarc.Schema.Thm.str_lt_trans (ih (by omega)) (h k hj)

/-- `eids_sorted_loop` from `i`: whether each eid from `ks[i - 1]` is below the next. -/
theorem eids_sorted_loop_spec {v : alloc.vec.Vec Std.U8} {ks : alloc.vec.Vec schema.Span}
    {es : List String} (hF : List.Forall₂ (fun k e => SpR v k (eidKey e)) ks.val es)
    (i : Std.Usize) (hi : 1 ≤ i.val) :
    schema.eids_sorted_loop v ks i ⦃ r => (r = true ↔
      ∀ (m : Nat) (hm : m + 1 < es.length), i.val ≤ m + 1 → es[m] < es[m + 1]) ⦄ := by
  have hl := hF.length_eq
  have hsp : ∀ (x : Nat) (hx : x < ks.length), SpR v (ks.val[x]'(by scalar_tac))
      (eidKey (es[x]'(by scalar_tac))) := fun x hx =>
    (List.forall₂_iff_get.mp hF).2 x (by scalar_tac) (by scalar_tac)
  unfold schema.eids_sorted_loop
  dsimp only
  split
  swap
  · simp only [WP.spec_ok, true_iff]
    intro m hm him; exfalso; scalar_tac
  rename_i hil
  step as ⟨i2, hi2⟩
  step as ⟨k, hk⟩
  step as ⟨k1, hk1⟩
  have hi2l : i2.val < ks.length := by scalar_tac
  have hil' : i.val < ks.length := by scalar_tac
  have hke : k = ks.val[i2.val]'(by scalar_tac) := by rw [hk]
  have hk1e : k1 = ks.val[i.val]'(by scalar_tac) := by rw [hk1]
  obtain ⟨h4a, hba⟩ := eid_bytes (hsp i2.val hi2l)
  obtain ⟨h4b, hbb⟩ := eid_bytes (hsp i.val hil')
  have hra := (hsp i2.val hi2l).1
  have hrb := (hsp i.val hil').1
  step with eid_cmp_spec as ⟨c, hc⟩
  have hc' : c.val = cmpBytes (utf8 (es[i2.val]'(by scalar_tac))) (utf8 (es[i.val]'(by scalar_tac))) := by
    subst hke hk1e
    rw [hc h4a h4b hra hrb, hba, hbb]
  have hi2v : i2.val = i.val - 1 := by scalar_tac
  have hlt_iff : es[i2.val]'(by scalar_tac) < es[i.val]'(by scalar_tac) ↔ c.val = 0 := by
    rw [hc', cmpBytes_eq_zero, ← utf8_lt_iff]
  split
  · rename_i hne
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro hall
    have := hall i2.val (by scalar_tac) (by omega)
    have e : es[i2.val + 1]'(by scalar_tac) = es[i.val]'(by scalar_tac) := by
      congr 1; omega
    rw [e, hlt_iff] at this
    apply (bne_iff_ne).mp hne
    exact UScalar.eq_of_val_eq (by rw [this]; rfl)
  · rename_i heq
    have hc0 : c.val = 0 := by simpa using heq
    step as ⟨i4, hi4⟩
    apply WP.spec_mono (eids_sorted_loop_spec hF i4 (by omega))
    intro r hr
    rw [hr]
    constructor
    · intro h m hm him
      rcases Nat.lt_or_ge (m + 1) i4.val with h1 | h1
      · have em : m = i2.val := by omega
        subst em
        have e : es[i2.val + 1]'(by scalar_tac) = es[i.val]'(by scalar_tac) := by
          congr 1; omega
        rw [e, hlt_iff]; exact hc0
      · exact h m hm h1
    · intro h m hm him; exact h m hm (by omega)
termination_by ks.length - i.val
decreasing_by scalar_tac

/-- A reader result `Ok (x, q)` satisfies both halves of the form of the reader lemmas below. -/
theorem ok_both {α : Type} {r : core.result.Result (α × Std.Usize) schema.SchemaError} {x : α}
    {q : Std.Usize} {P : α → Std.Usize → Prop} {S : Prop} (hr : r = .Ok (x, q)) (hp : P x q) :
    (∀ x' q', r = .Ok (x', q') → P x' q') ∧ (S → ∃ x' q', r = .Ok (x', q')) := by
  subst hr
  exact ⟨fun _ _ h => (by cases h; exact hp), fun _ => ⟨_, _, rfl⟩⟩

/-- A reader result `Err e` satisfies both halves of the form of the reader lemmas below when
    the premise `S` of the completeness half is false. -/
theorem err_both {α : Type} {e : schema.SchemaError} {P : α → Std.Usize → Prop} {S : Prop}
    (hS : S → False) :
    (∀ x' q', (.Err e : core.result.Result (α × Std.Usize) schema.SchemaError) = .Ok (x', q') →
      P x' q') ∧
    (S → ∃ x' q', (.Err e : core.result.Result (α × Std.Usize) schema.SchemaError) =
      .Ok (x', q')) :=
  ⟨fun _ _ h => (by cases h), fun h => (hS h).elim⟩

/-- `rd_eids` on the encoding of `e`: if it returns `Ok`, the decoded list is related to `e`
    (soundness), and if the eids of `e` are strictly increasing, it returns `Ok` (completeness). -/
theorem rd_eids_enc {b b' : ByteArray} {e : Eids}
    (henc : weids b e = .ok b') {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize)
    (hp : pos.val = b.size) (ety : EntityType) :
    schema.rd_eids v pos ⦃ r =>
      (∀ ke q, r = .Ok (ke, q) → EidsR v ety ke e ∧ q.val = b'.size) ∧
      (Cedarc.Schema.Thm.EidsSorted e → ∃ ke q, r = .Ok (ke, q)) ⦄ := by
  unfold schema.rd_eids
  cases e with
  | any =>
    cases henc
    apply WP.spec_bind (rd_u8_enc h pos hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    rsimp
    have hy0 : y = 0#u8 := by
      apply UScalar.eq_of_val_eq; rw [← toU8_toNat, hy]; rfl
    subst hy0
    simp only [↓reduceIte, WP.spec_ok]
    exact ⟨fun ke q' hk => (by cases hk; exact ⟨trivial, by rw [hq, size_pushU8]⟩),
      fun _ => ⟨_, _, rfl⟩⟩
  | oneOf es =>
    simp only [weids] at henc
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    obtain ⟨hlt, rfl⟩ := wu32_ok hb1
    have hP : Pre (pushU32 (pushU8 b 1) es.length.toUInt32) v :=
      h.of_ext (witems_ext (fun _ _ _ h => wstr_ext h) hr)
    apply WP.spec_bind (rd_u8_enc (hP.of_ext (BExt.pushU32 _ _)) pos hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    rsimp
    have hy1 : y = 1#u8 := by
      apply UScalar.eq_of_val_eq; rw [← toU8_toNat, hy]; rfl
    subst hy1
    simp only [show ¬ (1#u8 : Std.U8) = 0#u8 by decide, ↓reduceIte]
    apply WP.spec_bind (rd_n_enc hP q (by rw [hq, size_pushU8])
      (count_le (fun _ _ _ h => by have := wstr_size h; omega) hr h (by simp; omega)))
    rintro r ⟨n, q2, rfl, hn, hq2⟩
    rsimp
    unfold schema.rd_eid_keys
    apply WP.spec_bind (rd_eid_keys_loop_enc v es _ b' _ q2 0#usize
      n hr h (by rw [hq2, size_pushU32]) (by simp only [hn]; simp; omega)
      (by simp [alloc.vec.Vec.length]))
    rintro r ⟨ks, q3, rfl, ⟨ys, e1, e2⟩, hq3⟩
    rsimp
    have hF : List.Forall₂ (fun k e => SpR v k (eidKey e)) ks.val es := by
      rw [e1]; simpa using e2
    apply WP.spec_bind (eids_sorted_loop_spec hF 1#usize (by simp))
    rintro c hc
    split
    · rename_i hct
      simp only [WP.spec_ok]
      refine ⟨fun ke q' hk => ?_, fun _ => ⟨_, _, rfl⟩⟩
      cases hk
      exact ⟨⟨hF, pairwise_iff_succ.mpr (fun m hm => hc.mp hct m hm (by simp))⟩, hq3⟩
    · rename_i hcf
      simp only [WP.spec_ok]
      refine ⟨fun ke q' hk => (by cases hk), fun hs => ?_⟩
      exact absurd (hc.mpr (fun m hm _ => pairwise_iff_succ.mp hs m hm)) hcf

theorem rd_fields_loop_enc (v : alloc.vec.Vec Std.U8) : ∀ (fs : List (Attr × Bool × Nat))
    (b b' : ByteArray) (acc : alloc.vec.Vec schema.SField) (pp i k : Std.Usize),
    witems wfield b fs = .ok b' →
    Pre b' v → pp.val = b.size → k.val = i.val + fs.length → acc.length = i.val →
    schema.rd_fields_loop v k acc pp i ⦃ r => ∃ ws q, r = .Ok (ws, q) ∧
      (∃ ys, ws.val = acc.val ++ ys ∧ List.Forall₂ (FieldR v) ys fs) ∧ q.val = b'.size ⦄
  | [], b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    cases henc
    unfold schema.rd_fields_loop
    ite_else
    simp only [WP.spec_ok]
    exact ⟨_, _, rfl, ⟨[], by simp, .nil⟩, hp⟩
  | f :: fs, b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    have h1 : Pre b1 v := h.of_ext (witems_ext (fun _ _ _ h => wfield_ext h) hr)
    simp only [wfield] at hb1
    obtain ⟨b2, hb2, hb3⟩ := except_bind_ok hb1
    obtain ⟨hlt, rfl⟩ := wu32_ok hb3
    simp at hk
    unfold schema.rd_fields_loop
    ite_then
    apply WP.spec_bind (rd_str_enc hb2 ((h1.of_ext (BExt.pushU32 _ _)).of_ext (BExt.pushU8 _ _)) pp hp)
    rintro r ⟨key, q1, rfl, hkey, -, hq1⟩
    rsimp
    apply WP.spec_bind (rd_u8_enc (h1.of_ext (BExt.pushU32 _ _)) q1 hq1)
    rintro r ⟨y, q2, rfl, hy, hq2⟩
    rsimp
    have hyv : y.val = if f.2.1 then 1 else 0 := by
      rw [← toU8_toNat, hy]; split <;> rfl
    split
    · exfalso; rename_i hgt; split at hyv <;> scalar_tac
    apply WP.spec_bind (rd_u32w_enc h1 q2 (by rw [hq2, size_pushU8]))
    rintro r ⟨nd, q3, rfl, hnd, hq3⟩
    rsimp
    have hl : acc.length < Usize.max := by scalar_tac
    step with alloc.vec.Vec.push_spec acc _ hl as ⟨acc1, hacc1⟩
    step as ⟨i1, hi1⟩
    apply WP.spec_mono (rd_fields_loop_enc v fs _ b' acc1 q3 i1 k hr h
      (by rw [hq3, size_pushU32]) (by scalar_tac)
      (by have : acc1.length = acc.length + 1 := by simp [alloc.vec.Vec.length, hacc1]
          scalar_tac))
    rintro r ⟨ws, q', rfl, ⟨ys, e1, e2⟩, e3⟩
    refine ⟨ws, q', rfl, ⟨_ :: ys, by rw [e1, hacc1, List.append_assoc]; rfl, .cons ?_ e2⟩, e3⟩
    refine ⟨hkey, ?_, ?_⟩
    · show decide (y = 1#u8) = f.2.1
      cases hb : f.2.1
      · rw [hb] at hyv; simp only [Bool.false_eq_true, ↓reduceIte] at hyv
        have : y ≠ 1#u8 := fun e => by rw [e] at hyv; simp at hyv
        simp [this]
      · rw [hb] at hyv; simp only [↓reduceIte] at hyv
        have : y = 1#u8 := UScalar.eq_of_val_eq (by rw [hyv]; rfl)
        simp [this]
    · simp only
      rw [← toU32_toNat, hnd]; simp; omega

macro "codes" : tactic => `(tactic| simp (config := { decide := true }) only [↓reduceIte, WP.spec_ok])

theorem rd_node_enc (hplat : System.Platform.numBits = 64) {b b' : ByteArray} {n : Node}
    (henc : wnode b n = .ok b') {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize)
    (hp : pos.val = b.size) :
    schema.rd_node v pos ⦃ r =>
      (∀ x q, r = .Ok (x, q) → NodeR v x n ∧ q.val = b'.size) ∧
      ((∀ t e, n = .entity t e → Cedarc.Schema.Thm.EidsSorted e) → ∃ x q, r = .Ok (x, q)) ⦄ := by
  have hm := usize_max_of hplat
  unfold schema.rd_node
  cases n with
  | entity t e =>
    simp only [wnode] at henc
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    have hP1 : Pre b1 v := h.of_ext (weids_ext hr)
    have hP0 : Pre (pushU8 b 5) v := hP1.of_ext (wstr_ext hb1)
    apply WP.spec_bind (rd_u8_enc hP0 pos hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    rsimp
    obtain rfl : y = 5#u8 := UScalar.eq_of_val_eq (by rw [← toU8_toNat, hy]; rfl)
    codes
    apply WP.spec_bind (rd_lstr_enc hb1 hP1 q (by rw [hq, size_pushU8]))
    rintro r ⟨tyk, q1, rfl, hty, -, hq1⟩
    rsimp
    apply WP.spec_bind (rd_eids_enc hr h q1 hq1 t)
    rintro r ⟨hs, hc⟩
    rcases r with ⟨ke, q2⟩ | er
    · obtain ⟨hke, hq2⟩ := hs _ _ rfl
      rsimp
      exact ok_both rfl ⟨⟨utf8_length_lt hb1, hty, hke⟩, hq2⟩
    · rsimp
      exact err_both (fun hS => by obtain ⟨_, _, hk⟩ := hc (hS t e rfl); cases hk)
  | set i =>
    simp only [wnode] at henc
    obtain ⟨hlt, rfl⟩ := wu32_ok henc
    apply WP.spec_bind (rd_u8_enc (h.of_ext (BExt.pushU32 _ _)) pos hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    rsimp
    obtain rfl : y = 6#u8 := UScalar.eq_of_val_eq (by rw [← toU8_toNat, hy]; rfl)
    codes
    apply WP.spec_bind (rd_u32w_enc h q (by rw [hq, size_pushU8]))
    rintro r ⟨j, q1, rfl, hj, hq1⟩
    rsimp
    refine ok_both rfl ⟨?_, by rw [hq1, size_pushU32, size_pushU8]⟩
    show j.val = i
    rw [← toU32_toNat, hj]; simp; omega
  | record fs =>
    simp only [wnode, wlist] at henc
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    obtain ⟨hlt, rfl⟩ := wu32_ok hb1
    have hP1 : Pre (pushU32 (pushU8 b 7) fs.length.toUInt32) v :=
      h.of_ext (witems_ext (fun _ _ _ h => wfield_ext h) hr)
    apply WP.spec_bind (rd_u8_enc (hP1.of_ext (BExt.pushU32 _ _)) pos hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    rsimp
    obtain rfl : y = 7#u8 := UScalar.eq_of_val_eq (by rw [← toU8_toNat, hy]; rfl)
    codes
    apply WP.spec_bind (rd_n_enc hP1 q (by rw [hq, size_pushU8])
      (count_le (fun _ _ _ h => wfield_size h) hr h (by simp; omega)))
    rintro r ⟨k, q1, rfl, hk, hq1⟩
    rsimp
    unfold schema.rd_fields
    apply WP.spec_bind (rd_fields_loop_enc v fs _ b' _ q1 0#usize k hr h
      (by rw [hq1, size_pushU32]) (by simp only [hk]; simp; omega) (by simp [alloc.vec.Vec.length]))
    rintro r ⟨ws, q2, rfl, ⟨ys, e1, e2⟩, hq2⟩
    rsimp
    refine ok_both rfl ⟨?_, hq2⟩
    show List.Forall₂ (FieldR v) ws.val fs
    rw [e1]; simpa using e2
  | boolAny =>
    simp only [wnode] at henc
    cases henc
    apply WP.spec_bind (rd_u8_enc h pos hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    rsimp
    obtain rfl : y = 0#u8 := UScalar.eq_of_val_eq (by rw [← toU8_toNat, hy]; rfl)
    codes
    exact ok_both rfl ⟨trivial, by rw [hq, size_pushU8]⟩
  | boolTrue =>
    simp only [wnode] at henc
    cases henc
    apply WP.spec_bind (rd_u8_enc h pos hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    rsimp
    obtain rfl : y = 1#u8 := UScalar.eq_of_val_eq (by rw [← toU8_toNat, hy]; rfl)
    codes
    exact ok_both rfl ⟨trivial, by rw [hq, size_pushU8]⟩
  | boolFalse =>
    simp only [wnode] at henc
    cases henc
    apply WP.spec_bind (rd_u8_enc h pos hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    rsimp
    obtain rfl : y = 2#u8 := UScalar.eq_of_val_eq (by rw [← toU8_toNat, hy]; rfl)
    codes
    exact ok_both rfl ⟨trivial, by rw [hq, size_pushU8]⟩
  | long =>
    simp only [wnode] at henc
    cases henc
    apply WP.spec_bind (rd_u8_enc h pos hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    rsimp
    obtain rfl : y = 3#u8 := UScalar.eq_of_val_eq (by rw [← toU8_toNat, hy]; rfl)
    codes
    exact ok_both rfl ⟨trivial, by rw [hq, size_pushU8]⟩
  | string =>
    simp only [wnode] at henc
    cases henc
    apply WP.spec_bind (rd_u8_enc h pos hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    rsimp
    obtain rfl : y = 4#u8 := UScalar.eq_of_val_eq (by rw [← toU8_toNat, hy]; rfl)
    codes
    exact ok_both rfl ⟨trivial, by rw [hq, size_pushU8]⟩
  | decimal =>
    simp only [wnode] at henc
    cases henc
    apply WP.spec_bind (rd_u8_enc h pos hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    rsimp
    obtain rfl : y = 8#u8 := UScalar.eq_of_val_eq (by rw [← toU8_toNat, hy]; rfl)
    codes
    exact ok_both rfl ⟨trivial, by rw [hq, size_pushU8]⟩
  | datetime =>
    simp only [wnode] at henc
    cases henc
    apply WP.spec_bind (rd_u8_enc h pos hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    rsimp
    obtain rfl : y = 9#u8 := UScalar.eq_of_val_eq (by rw [← toU8_toNat, hy]; rfl)
    codes
    exact ok_both rfl ⟨trivial, by rw [hq, size_pushU8]⟩
  | duration =>
    simp only [wnode] at henc
    cases henc
    apply WP.spec_bind (rd_u8_enc h pos hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    rsimp
    obtain rfl : y = 10#u8 := UScalar.eq_of_val_eq (by rw [← toU8_toNat, hy]; rfl)
    codes
    exact ok_both rfl ⟨trivial, by rw [hq, size_pushU8]⟩
  | ipaddr =>
    simp only [wnode] at henc
    cases henc
    apply WP.spec_bind (rd_u8_enc h pos hp)
    rintro r ⟨y, q, rfl, hy, hq⟩
    rsimp
    obtain rfl : y = 11#u8 := UScalar.eq_of_val_eq (by rw [← toU8_toNat, hy]; rfl)
    codes
    exact ok_both rfl ⟨trivial, by rw [hq, size_pushU8]⟩

theorem rd_nodes_loop_enc (hplat : System.Platform.numBits = 64) (v : alloc.vec.Vec Std.U8) :
    ∀ (ns : List Node) (b b' : ByteArray) (acc : alloc.vec.Vec schema.SNode) (pp i k : Std.Usize),
    witems wnode b ns = .ok b' →
    Pre b' v → pp.val = b.size → k.val = i.val + ns.length → acc.length = i.val →
    schema.rd_nodes_loop v k acc pp i ⦃ r =>
      (∀ ws q, r = .Ok (ws, q) →
        (∃ ys, ws.val = acc.val ++ ys ∧ List.Forall₂ (NodeR v) ys ns) ∧ q.val = b'.size) ∧
      ((∀ n ∈ ns, ∀ t e, n = .entity t e → Cedarc.Schema.Thm.EidsSorted e) →
        ∃ ws q, r = .Ok (ws, q)) ⦄
  | [], b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    cases henc
    unfold schema.rd_nodes_loop
    ite_else
    simp only [WP.spec_ok]
    exact ok_both rfl ⟨⟨[], by simp, .nil⟩, hp⟩
  | n :: ns, b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    have h1 : Pre b1 v := h.of_ext (witems_ext (fun _ _ _ h => wnode_ext h) hr)
    simp at hk
    unfold schema.rd_nodes_loop
    ite_then
    apply WP.spec_bind (rd_node_enc hplat hb1 h1 pp hp)
    rintro r ⟨hs, hc⟩
    rcases r with ⟨x, q⟩ | er
    swap
    · rsimp
      exact err_both (fun hS => by obtain ⟨_, _, hk⟩ := hc (hS n (by simp)); cases hk)
    obtain ⟨hx, hq⟩ := hs _ _ rfl
    rsimp
    have hl : acc.length < Usize.max := by scalar_tac
    step with alloc.vec.Vec.push_spec acc _ hl as ⟨acc1, hacc1⟩
    step as ⟨i1, hi1⟩
    apply WP.spec_mono (rd_nodes_loop_enc hplat v ns _ b' acc1 q i1 k hr h hq (by scalar_tac)
      (by have : acc1.length = acc.length + 1 := by simp [alloc.vec.Vec.length, hacc1]
          scalar_tac))
    rintro r ⟨hs2, hc2⟩
    refine ⟨fun ws q' hw => ?_, fun hS => hc2 (fun m hm => hS m (by simp [hm]))⟩
    obtain ⟨⟨ys, e1, e2⟩, e3⟩ := hs2 ws q' hw
    exact ⟨⟨_ :: ys, by rw [e1, hacc1, List.append_assoc]; rfl, .cons hx e2⟩, e3⟩

theorem rd_entry_enc (hplat : System.Platform.numBits = 64) {b b' : ByteArray}
    {e : Cedarc.Schema.EntityEntry} (henc : wentry b e = .ok b') {v : alloc.vec.Vec Std.U8}
    (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size) :
    schema.rd_entry v pos ⦃ r =>
      (∀ x q, r = .Ok (x, q) → EntryR v x e ∧ q.val = b'.size) ∧
      (Cedarc.Schema.Thm.EidsSorted e.eids → ∃ x q, r = .Ok (x, q)) ⦄ := by
  unfold wentry at henc
  obtain ⟨b1, hb1, h2⟩ := except_bind_ok henc
  obtain ⟨b2, hb2, h3⟩ := except_bind_ok h2
  obtain ⟨b3, hb3, h4⟩ := except_bind_ok h3
  obtain ⟨b4, hb4, h5⟩ := except_bind_ok h4
  obtain ⟨hlt3, rfl⟩ := wu32_ok hb3
  have hE4 : BExt b4 b' := by
    cases ht : e.tags with
    | some t => rw [ht] at h5; exact (BExt.pushU8 _ _).trans (wu32_ext h5)
    | none => rw [ht] at h5; cases h5; exact BExt.pushU8 _ _
  have hP4 : Pre b4 v := h.of_ext hE4
  have hP3 : Pre (pushU32 b2 e.attrs.toUInt32) v :=
    hP4.of_ext (wlist_ext (fun _ _ _ h => wu32_ext h) hb4)
  have hP2 : Pre b2 v := hP3.of_ext (BExt.pushU32 _ _)
  have hP1 : Pre b1 v := hP2.of_ext (weids_ext hb2)
  unfold schema.rd_entry
  apply WP.spec_bind (rd_lstr_enc hb1 hP1 pos hp)
  rintro r ⟨tyk, q1, rfl, hty, -, hq1⟩
  rsimp
  apply WP.spec_bind (rd_eids_enc hb2 hP2 q1 hq1 e.ety)
  rintro r ⟨hs, hc⟩
  rcases r with ⟨ke, q2⟩ | er
  swap
  · rsimp
    exact err_both (fun hS => by obtain ⟨_, _, hk⟩ := hc hS; cases hk)
  obtain ⟨hke, hq2⟩ := hs _ _ rfl
  rsimp
  apply WP.spec_bind (rd_u32w_enc hP3 q2 hq2)
  rintro r ⟨at', q3, rfl, hat, hq3⟩
  rsimp
  apply WP.spec_bind (rd_word_list_enc hb4 hP4 q3 (by rw [hq3, size_pushU32]))
  rintro r ⟨anc, q4, rfl, hanc, hq4⟩
  rsimp
  have hatv : at'.val = e.attrs := by rw [← toU32_toNat, hat]; simp; omega
  cases ht : e.tags with
  | none =>
    rw [ht] at h5; cases h5
    apply WP.spec_bind (rd_u8_enc h q4 hq4)
    rintro r ⟨f, q5, rfl, hf, hq5⟩
    rsimp
    obtain rfl : f = 0#u8 := UScalar.eq_of_val_eq (by rw [← toU8_toNat, hf]; rfl)
    simp only [↓reduceIte, WP.spec_ok]
    exact ok_both rfl ⟨⟨utf8_length_lt hb1, hty, hke, hatv, hanc, by rw [ht]; rfl⟩,
      by rw [hq5, size_pushU8]⟩
  | some t =>
    rw [ht] at h5
    obtain ⟨hlt5, rfl⟩ := wu32_ok h5
    apply WP.spec_bind (rd_u8_enc (h.of_ext (BExt.pushU32 _ _)) q4 hq4)
    rintro r ⟨f, q5, rfl, hf, hq5⟩
    rsimp
    obtain rfl : f = 1#u8 := UScalar.eq_of_val_eq (by rw [← toU8_toNat, hf]; rfl)
    simp only [show ¬ (1#u8 : Std.U8) = 0#u8 by decide, ↓reduceIte]
    apply WP.spec_bind (rd_u32w_enc h q5 (by rw [hq5, size_pushU8]))
    rintro r ⟨tt, q6, rfl, htt, hq6⟩
    rsimp
    have httv : tt.val = t := by rw [← toU32_toNat, htt]; simp; omega
    exact ok_both rfl ⟨⟨utf8_length_lt hb1, hty, hke, hatv, hanc, by rw [ht]; simp [httv]⟩,
      by rw [hq6, size_pushU32, size_pushU8]⟩

theorem rd_entries_loop_enc (hplat : System.Platform.numBits = 64) (v : alloc.vec.Vec Std.U8) :
    ∀ (es : List Cedarc.Schema.EntityEntry) (b b' : ByteArray) (acc : alloc.vec.Vec schema.SEntry)
    (pp i k : Std.Usize), witems wentry b es = .ok b' →
    Pre b' v → pp.val = b.size → k.val = i.val + es.length → acc.length = i.val →
    schema.rd_entries_loop v k acc pp i ⦃ r =>
      (∀ ws q, r = .Ok (ws, q) →
        (∃ ys, ws.val = acc.val ++ ys ∧ List.Forall₂ (EntryR v) ys es) ∧ q.val = b'.size) ∧
      ((∀ x ∈ es, Cedarc.Schema.Thm.EidsSorted x.eids) → ∃ ws q, r = .Ok (ws, q)) ⦄
  | [], b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    cases henc
    unfold schema.rd_entries_loop
    ite_else
    simp only [WP.spec_ok]
    exact ok_both rfl ⟨⟨[], by simp, .nil⟩, hp⟩
  | e :: es, b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    have h1 : Pre b1 v := h.of_ext (witems_ext (fun _ _ _ h => wentry_ext h) hr)
    simp at hk
    unfold schema.rd_entries_loop
    ite_then
    apply WP.spec_bind (rd_entry_enc hplat hb1 h1 pp hp)
    rintro r ⟨hs, hc⟩
    rcases r with ⟨x, q⟩ | er
    swap
    · rsimp
      exact err_both (fun hS => by obtain ⟨_, _, hk⟩ := hc (hS e (by simp)); cases hk)
    obtain ⟨hx, hq⟩ := hs _ _ rfl
    rsimp
    have hl : acc.length < Usize.max := by scalar_tac
    step with alloc.vec.Vec.push_spec acc _ hl as ⟨acc1, hacc1⟩
    step as ⟨i1, hi1⟩
    apply WP.spec_mono (rd_entries_loop_enc hplat v es _ b' acc1 q i1 k hr h hq (by scalar_tac)
      (by have : acc1.length = acc.length + 1 := by simp [alloc.vec.Vec.length, hacc1]
          scalar_tac))
    rintro r ⟨hs2, hc2⟩
    refine ⟨fun ws q' hw => ?_, fun hS => hc2 (fun m hm => hS m (by simp [hm]))⟩
    obtain ⟨⟨ys, e1, e2⟩, e3⟩ := hs2 ws q' hw
    exact ⟨⟨_ :: ys, by rw [e1, hacc1, List.append_assoc]; rfl, .cons hx e2⟩, e3⟩

theorem rd_uid_keys_loop_enc (v : alloc.vec.Vec Std.U8) :
    ∀ (us : List EntityUID) (b b' : ByteArray) (acc : alloc.vec.Vec schema.Span)
    (pp i k : Std.Usize), witems wuid b us = .ok b' →
    Pre b' v → pp.val = b.size → k.val = i.val + us.length → acc.length = i.val →
    schema.rd_uid_keys_loop v k acc pp i ⦃ r => ∃ ws q, r = .Ok (ws, q) ∧
      (∃ ys, ws.val = acc.val ++ ys ∧ List.Forall₂ (fun k u => SpR v k (ukb u) ∧
        (utf8 (encName u.ty)).length < 2^32) ys us) ∧ q.val = b'.size ⦄
  | [], b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    cases henc
    unfold schema.rd_uid_keys_loop
    ite_else
    simp only [WP.spec_ok]
    exact ⟨_, _, rfl, ⟨[], by simp, .nil⟩, hp⟩
  | u :: us, b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    have h1 : Pre b1 v := h.of_ext (witems_ext (fun _ _ _ h => wuid_ext h) hr)
    simp at hk
    unfold schema.rd_uid_keys_loop
    ite_then
    apply WP.spec_bind (rd_uid_enc hb1 h1 pp hp)
    rintro r ⟨x, q, rfl, hx, hlt, hq⟩
    rsimp
    have hl : acc.length < Usize.max := by scalar_tac
    step with alloc.vec.Vec.push_spec acc _ hl as ⟨acc1, hacc1⟩
    step as ⟨i1, hi1⟩
    apply WP.spec_mono (rd_uid_keys_loop_enc v us _ b' acc1 q i1 k hr h hq
      (by scalar_tac)
      (by have : acc1.length = acc.length + 1 := by simp [alloc.vec.Vec.length, hacc1]
          scalar_tac))
    rintro r ⟨ws, q', rfl, ⟨ys, e1, e2⟩, e3⟩
    exact ⟨ws, q', rfl, ⟨_ :: ys, by rw [e1, hacc1, List.append_assoc]; rfl, .cons ⟨hx, hlt⟩ e2⟩, e3⟩

theorem rd_action_enc (hplat : System.Platform.numBits = 64) {b b' : ByteArray}
    {a : Cedarc.Schema.ActionEntry} (henc : waction b a = .ok b') {v : alloc.vec.Vec Std.U8}
    (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size) :
    schema.rd_action v pos ⦃ r => ∃ x q, r = .Ok (x, q) ∧ ActR v x a ∧ q.val = b'.size ⦄ := by
  unfold waction at henc
  obtain ⟨b1, hb1, h2⟩ := except_bind_ok henc
  obtain ⟨b2, hb2, h3⟩ := except_bind_ok h2
  obtain ⟨b3, hb3, h4⟩ := except_bind_ok h3
  obtain ⟨b4, hb4, h5⟩ := except_bind_ok h4
  obtain ⟨hlt5, rfl⟩ := wu32_ok h5
  have hP4 : Pre b4 v := h.of_ext (BExt.pushU32 _ _)
  have hP3 : Pre b3 v := hP4.of_ext (wlist_ext (fun _ _ _ h => wu32_ext h) hb4)
  have hP2 : Pre b2 v := hP3.of_ext (wlist_ext (fun _ _ _ h => wu32_ext h) hb3)
  have hP1 : Pre b1 v := hP2.of_ext (wlist_ext (fun _ _ _ h => wuid_ext h) hb2)
  obtain ⟨c2, hc2, hr2⟩ := except_bind_ok hb2
  obtain ⟨hlt2, rfl⟩ := wu32_ok hc2
  have hPc : Pre (pushU32 b1 a.ancestors.length.toUInt32) v :=
    hP2.of_ext (witems_ext (fun _ _ _ h => wuid_ext h) hr2)
  unfold schema.rd_action
  apply WP.spec_bind (rd_uid_enc hb1 hP1 pos hp)
  rintro r ⟨key, q2, rfl, hkey, hlt, hq2⟩
  rsimp
  apply WP.spec_bind (rd_n_enc hPc q2 hq2
    (count_le (fun _ _ _ h => wuid_size h) hr2 hP2 (by simp; omega)))
  rintro r ⟨n, q3, rfl, hn, hq3⟩
  rsimp
  unfold schema.rd_uid_keys
  apply WP.spec_bind (rd_uid_keys_loop_enc v a.ancestors _ b2 _ q3 0#usize n hr2 hP2
    (by rw [hq3, size_pushU32]) (by simp only [hn]; simp; omega)
    (by simp [alloc.vec.Vec.length]))
  rintro r ⟨anc, q4, rfl, ⟨ys, e1, e2⟩, hq4⟩
  rsimp
  apply WP.spec_bind (rd_word_list_enc hb3 hP3 q4 hq4)
  rintro r ⟨ps, q5, rfl, hps, hq5⟩
  rsimp
  apply WP.spec_bind (rd_word_list_enc hb4 hP4 q5 hq5)
  rintro r ⟨rs, q6, rfl, hrs, hq6⟩
  rsimp
  apply WP.spec_bind (rd_u32w_enc h q6 hq6)
  rintro r ⟨cx, q7, rfl, hcx, hq7⟩
  rsimp
  refine ⟨_, _, rfl, ⟨hlt, hkey, ?_, hps, hrs, ?_⟩, by rw [hq7, size_pushU32]⟩
  · simpa [e1] using e2
  · show cx.val = a.context
    rw [← toU32_toNat, hcx]; simp; omega

theorem rd_actions_loop_enc (hplat : System.Platform.numBits = 64) (v : alloc.vec.Vec Std.U8) :
    ∀ (acs : List Cedarc.Schema.ActionEntry) (b b' : ByteArray) (acc : alloc.vec.Vec schema.SAction)
    (pp i k : Std.Usize), witems waction b acs = .ok b' →
    Pre b' v → pp.val = b.size → k.val = i.val + acs.length → acc.length = i.val →
    schema.rd_actions_loop v k acc pp i ⦃ r => ∃ ws q, r = .Ok (ws, q) ∧
      (∃ ys, ws.val = acc.val ++ ys ∧ List.Forall₂ (ActR v) ys acs) ∧ q.val = b'.size ⦄
  | [], b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    cases henc
    unfold schema.rd_actions_loop
    ite_else
    simp only [WP.spec_ok]
    exact ⟨_, _, rfl, ⟨[], by simp, .nil⟩, hp⟩
  | a :: acs, b, b', acc, pp, i, k, henc, h, hp, hk, hacc => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    have h1 : Pre b1 v := h.of_ext (witems_ext (fun _ _ _ h => waction_ext h) hr)
    simp at hk
    unfold schema.rd_actions_loop
    ite_then
    apply WP.spec_bind (rd_action_enc hplat hb1 h1 pp hp)
    rintro r ⟨x, q, rfl, hx, hq⟩
    rsimp
    have hl : acc.length < Usize.max := by scalar_tac
    step with alloc.vec.Vec.push_spec acc _ hl as ⟨acc1, hacc1⟩
    step as ⟨i1, hi1⟩
    apply WP.spec_mono (rd_actions_loop_enc hplat v acs _ b' acc1 q i1 k hr h hq (by scalar_tac)
      (by have : acc1.length = acc.length + 1 := by simp [alloc.vec.Vec.length, hacc1]
          scalar_tac))
    rintro r ⟨ws, q', rfl, ⟨ys, e1, e2⟩, e3⟩
    exact ⟨ws, q', rfl, ⟨_ :: ys, by rw [e1, hacc1, List.append_assoc]; rfl, .cons hx e2⟩, e3⟩

/-- A counted list read by `rd_n` and a loop of `k` items. -/
theorem wlist_parts {α} {f : ByteArray → α → Except String ByteArray} {b b' : ByteArray}
    {xs : List α} (h : wlist b xs f = .ok b') :
    xs.length < 2^32 ∧ witems f (pushU32 b xs.length.toUInt32) xs = .ok b' := by
  obtain ⟨b1, hb1, hr⟩ := except_bind_ok h
  obtain ⟨hlt, rfl⟩ := wu32_ok hb1
  exact ⟨hlt, hr⟩

/-- The tables `decode_tables` reads, with the bytes, are related to `cs` (first conjunct), and
    on the exact bytes it returns them if every eid list of the entity nodes and of the entity
    type entries of `cs` is strictly increasing (second conjunct: the trailing check needs
    `v.length = bytes.size`, and `rd_eids` rejects a list that is not strictly increasing). -/
theorem decode_tables_enc_both (hplat : System.Platform.numBits = 64) {sid : ByteArray}
    {cs : CompiledSchema}
    {bytes : ByteArray} (henc : encodeSchema sid cs = .ok bytes) {v : alloc.vec.Vec Std.U8}
    (h : Pre bytes v) :
    schema.decode_tables v ⦃ r =>
      (∀ ns ets acts order, r = .Ok (ns, ets, acts, order) →
        KSR { bytes := v, nodes := ns, ets, acts, order } cs ∧
        order.val.map (·.val) = actionOrder cs.acts) ∧
      (v.length = bytes.size →
        ((∀ (i : Nat) (t : EntityType) (e : Eids), cs.nodes[i]? = some (.entity t e) →
          Cedarc.Schema.Thm.EidsSorted e) ∧ (∀ x ∈ cs.ets, Cedarc.Schema.Thm.EidsSorted x.eids)) →
        ∃ ns ets acts order, r = .Ok (ns, ets, acts, order) ∧
        KSR { bytes := v, nodes := ns, ets, acts, order } cs) ⦄ := by
  have hm := usize_max_of hplat
  unfold encodeSchema at henc
  split at henc
  swap
  · cases henc
  rename_i hsid
  obtain ⟨b0, hb0, h1⟩ := except_bind_ok henc
  obtain ⟨h1, -⟩ := checkSchemaSize_bind h1
  unfold encodeTables at h1
  obtain ⟨b1, hb1, h2⟩ := except_bind_ok h1
  obtain ⟨b2, hb2, h3⟩ := except_bind_ok h2
  obtain ⟨b3, hb3, h4⟩ := except_bind_ok h3
  obtain ⟨-, rfl⟩ := wu32_ok hb0
  obtain ⟨hl1, hi1⟩ := wlist_parts hb1
  obtain ⟨hl2, hi2⟩ := wlist_parts hb2
  obtain ⟨hl3, hi3⟩ := wlist_parts hb3
  have hP3 : Pre b3 v := h.of_ext (wlist_ext (fun _ _ _ h => wu32_ext h) h4)
  have hP2 : Pre b2 v := hP3.of_ext (wlist_ext (fun _ _ _ h => waction_ext h) hb3)
  have hP1 : Pre b1 v := hP2.of_ext (wlist_ext (fun _ _ _ h => wentry_ext h) hb2)
  have hPI : Pre (pushBytes (pushU32 "CESC".toUTF8 (version.toUInt32)) sid) v :=
    hP1.of_ext (wlist_ext (fun _ _ _ h => wnode_ext h) hb1)
  have hP0 : Pre (pushU32 "CESC".toUTF8 (version.toUInt32)) v := hPI.of_ext (BExt.pushBytes _ _)
  have hsz : "CESC".toUTF8.size = 4 := by decide
  have hP00 : Pre "CESC".toUTF8 v := hP0.of_ext (BExt.pushU32 _ _)
  have m0 : ∃ hv : 0 < v.val.length, v.val[0].val = 67 := by
    obtain ⟨hv, he⟩ := hP00.getElem (i := 0) (by rw [hsz]; omega)
    exact ⟨hv, by rw [← toU8_toNat, he]; rfl⟩
  have m1 : ∃ hv : 1 < v.val.length, v.val[1].val = 69 := by
    obtain ⟨hv, he⟩ := hP00.getElem (i := 1) (by rw [hsz]; omega)
    exact ⟨hv, by rw [← toU8_toNat, he]; rfl⟩
  have m2 : ∃ hv : 2 < v.val.length, v.val[2].val = 83 := by
    obtain ⟨hv, he⟩ := hP00.getElem (i := 2) (by rw [hsz]; omega)
    exact ⟨hv, by rw [← toU8_toNat, he]; rfl⟩
  have m3 : ∃ hv : 3 < v.val.length, v.val[3].val = 67 := by
    obtain ⟨hv, he⟩ := hP00.getElem (i := 3) (by rw [hsz]; omega)
    exact ⟨hv, by rw [← toU8_toNat, he]; rfl⟩
  unfold schema.decode_tables
  dsimp only
  -- the magic: the four first bytes are those of `CESC`
  have hl := hP0.size_le
  rw [size_pushU32, hsz] at hl
  split
  · exfalso; scalar_tac
  obtain ⟨hv0, hc0⟩ := m0
  obtain ⟨hv1, hc1⟩ := m1
  obtain ⟨hv2, hc2⟩ := m2
  obtain ⟨hv3, hc3⟩ := m3
  step as ⟨i1, hi1'⟩
  split
  · exfalso; rename_i hne
    have e : i1 = 67#u8 := UScalar.eq_of_val_eq (by rw [hi1']; exact hc0)
    exact absurd hne (by rw [e]; decide)
  step as ⟨i2, hi2'⟩
  split
  · exfalso; rename_i hne
    have e : i2 = 69#u8 := UScalar.eq_of_val_eq (by rw [hi2']; exact hc1)
    exact absurd hne (by rw [e]; decide)
  step as ⟨i3, hi3'⟩
  split
  · exfalso; rename_i hne
    have e : i3 = 83#u8 := UScalar.eq_of_val_eq (by rw [hi3']; exact hc2)
    exact absurd hne (by rw [e]; decide)
  step as ⟨i4, hi4'⟩
  split
  · exfalso; rename_i hne
    have e : i4 = 67#u8 := UScalar.eq_of_val_eq (by rw [hi4']; exact hc3)
    exact absurd hne (by rw [e]; decide)
  apply WP.spec_bind (rd_u32w_enc hP0 4#usize (by rw [hsz]; rfl))
  rintro r ⟨ver, q0, rfl, hver, hq0⟩
  rsimp
  have hver1 : ver.val = 1 := by rw [← toU32_toNat, hver]; rfl
  have hSV : schema.SCHEMA_VERSION.val = 1 := by unfold schema.SCHEMA_VERSION; rfl
  have hSM : schema.SCHEMA_MIN_VERSION.val = 1 := by unfold schema.SCHEMA_MIN_VERSION; rfl
  split
  · exfalso; scalar_tac
  split
  · exfalso; scalar_tac
  -- the schema id: `sid` has `idSize` bytes, which the input holds
  have hlI := hPI.size_le
  rw [size_pushBytes, size_pushU32, hsz] at hlI
  have hidl : idSize = 32 := rfl
  have hlen : v.length = v.val.length := rfl
  have hIL : schema.SCHEMA_ID_LEN.val = 32 := by unfold schema.SCHEMA_ID_LEN; rfl
  step as ⟨i6, hi6⟩
  split
  · exfalso
    scalar_tac
  step as ⟨i7, hi7⟩
  apply WP.spec_bind (rd_n_enc (hP1.of_ext (witems_ext (fun _ _ _ h => wnode_ext h) hi1)) i7
    (by simp only [hi7, hq0, size_pushBytes, size_pushU32, hsz, hsid, hIL, hidl])
    (count_le (fun _ _ _ h => wnode_size h) hi1 hP1 (by simp; omega)))
  rintro r ⟨nn, q1, rfl, hnn, hq1⟩
  rsimp
  unfold schema.rd_nodes
  apply WP.spec_bind (rd_nodes_loop_enc hplat v cs.nodes.toList _ b1 _ q1 0#usize nn hi1 hP1
    (by rw [hq1, size_pushU32]) (by simp only [hnn]; simp; omega) (by simp [alloc.vec.Vec.length]))
  rintro r ⟨hs, hc⟩
  rcases r with ⟨nodes, q2⟩ | er
  swap
  · rsimp
    refine ⟨fun _ _ _ _ h => (by cases h), fun _ => ?_⟩
    have key : (∀ (i : Nat) (t : EntityType) (e : Eids), cs.nodes[i]? = some (.entity t e) →
        Cedarc.Schema.Thm.EidsSorted e) → False := fun hN => by
      obtain ⟨_, _, hk⟩ := hc (fun n hn t e hne => by
        subst hne
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hn
        exact hN i t e (by simpa using hi))
      cases hk
    exact fun hN _ => (key hN).elim
  obtain ⟨⟨ys, e1, e2⟩, hq2⟩ := hs _ _ rfl
  rsimp
  apply WP.spec_bind (rd_n_enc (hP2.of_ext (witems_ext (fun _ _ _ h => wentry_ext h) hi2)) q2 hq2
    (count_le (fun _ _ _ h => wentry_size h) hi2 hP2 (by simp; omega)))
  rintro r ⟨ne, q3, rfl, hne, hq3⟩
  rsimp
  unfold schema.rd_entries
  apply WP.spec_bind (rd_entries_loop_enc hplat v cs.ets _ b2 _ q3 0#usize ne hi2 hP2
    (by rw [hq3, size_pushU32]) (by simp only [hne]; simp; omega)
    (by simp [alloc.vec.Vec.length]))
  rintro r ⟨hs, hc⟩
  rcases r with ⟨ets, q4⟩ | er
  swap
  · rsimp
    refine ⟨fun _ _ _ _ h => (by cases h), fun _ => ?_⟩
    have key : (∀ x ∈ cs.ets, Cedarc.Schema.Thm.EidsSorted x.eids) → False := fun hE => by
      obtain ⟨_, _, hk⟩ := hc hE
      cases hk
    exact fun _ hE => (key hE).elim
  obtain ⟨⟨ys2, f1, f2⟩, hq4⟩ := hs _ _ rfl
  rsimp
  apply WP.spec_bind (rd_n_enc (hP3.of_ext (witems_ext (fun _ _ _ h => waction_ext h) hi3))
    q4 hq4 (count_le (fun _ _ _ h => waction_size h) hi3 hP3 (by simp; omega)))
  rintro r ⟨na, q5, rfl, hna, hq5⟩
  rsimp
  unfold schema.rd_actions
  apply WP.spec_bind (rd_actions_loop_enc hplat v cs.acts _ b3 _ q5 0#usize na hi3 hP3
    (by rw [hq5, size_pushU32]) (by simp only [hna]; simp; omega)
    (by simp [alloc.vec.Vec.length]))
  rintro r ⟨acts, q6, rfl, ⟨ys3, g1, g2⟩, hq6⟩
  rsimp
  apply WP.spec_bind (rd_word_list_enc h4 h q6 hq6)
  rintro r ⟨order, q7, rfl, hord, hq7⟩
  rsimp
  have hK : KSR { bytes := v, nodes := nodes, ets := ets, acts := acts, order := order } cs := by
    refine ⟨?_, ?_, ?_⟩
    · show List.Forall₂ (NodeR v) nodes.val cs.nodes.toList
      simpa [e1] using e2
    · simpa [f1] using f2
    · simpa [g1] using g2
  split
  · refine (WP.spec_ok _).mpr ⟨fun _ _ _ _ h => (by cases h), fun hl => ?_⟩
    exfalso; rename_i hne
    have e : q7 = alloc.vec.Vec.len v := UScalar.eq_of_val_eq (by rw [hq7, ← hl]; rfl)
    exact absurd hne (by rw [e]; simp)
  · refine (WP.spec_ok _).mpr ⟨fun _ _ _ _ hk => (by cases hk; exact ⟨hK, hord⟩),
      fun _ _ _ => ⟨_, _, _, _, rfl, hK⟩⟩

/-- The tables `decode_tables` reads, with the bytes, are related to `cs`. -/
theorem decode_tables_enc (hplat : System.Platform.numBits = 64) {sid : ByteArray}
    {cs : CompiledSchema}
    {bytes : ByteArray} (henc : encodeSchema sid cs = .ok bytes) {v : alloc.vec.Vec Std.U8}
    (h : Pre bytes v) :
    schema.decode_tables v ⦃ r => ∀ ns ets acts order, r = .Ok (ns, ets, acts, order) →
      KSR { bytes := v, nodes := ns, ets, acts, order } cs ⦄ :=
  WP.spec_mono (decode_tables_enc_both hplat henc h)
    (fun _ hr ns ets acts order he => (hr.1 ns ets acts order he).1)

/-- On the exact bytes of `encodeSchema sid cs`, for a `cs` whose eid lists (of the entity nodes
    and of the entity type entries) are strictly increasing, `decode_tables` returns `Ok`, with
    tables related to `cs`. -/
theorem decode_tables_enc_complete (hplat : System.Platform.numBits = 64) {sid : ByteArray}
    {cs : CompiledSchema}
    (hs : (∀ (i : Nat) (t : EntityType) (e : Eids), cs.nodes[i]? = some (.entity t e) →
        Cedarc.Schema.Thm.EidsSorted e) ∧ (∀ x ∈ cs.ets, Cedarc.Schema.Thm.EidsSorted x.eids))
    {bytes : ByteArray} (henc : encodeSchema sid cs = .ok bytes) {v : alloc.vec.Vec Std.U8}
    (hv : v.val.map toU8 = bytes.data.toList) :
    schema.decode_tables v ⦃ r => ∃ ns ets acts order, r = .Ok (ns, ets, acts, order) ∧
      KSR { bytes := v, nodes := ns, ets, acts, order } cs ⦄ := by
  have hP : Pre bytes v := by
    show bytes.data.toList <+: v.val.map toU8
    rw [hv]
  have hlen : v.length = bytes.size := by
    have := congrArg List.length hv
    simpa [alloc.vec.Vec.length, toList_length] using this
  exact WP.spec_mono (decode_tables_enc_both hplat henc hP) (fun _ hr => hr.2 hlen hs)

/-- **The decoder.** On the bytes `encodeSchema sid cs` returns, for any schema id `sid`, `decode_schema` returns, if `Ok
    ks`, tables related to `cs`, which keep the bytes. -/
theorem decode_schema_enc (hplat : System.Platform.numBits = 64) {sid : ByteArray}
    {cs : CompiledSchema}
    {bytes : ByteArray} (henc : encodeSchema sid cs = .ok bytes) {v : alloc.vec.Vec Std.U8}
    (h : Pre bytes v) :
    schema.decode_schema v ⦃ r => ∀ ks, r = .Ok ks → KSR ks cs ∧ ks.bytes = v ⦄ := by
  unfold schema.decode_schema
  apply WP.spec_bind (decode_tables_enc hplat henc h)
  rintro r hr
  rcases r with ⟨ns, ets, acts, order⟩ | e
  · rsimp
    intro ks hk; cases hk
    exact ⟨hr _ _ _ _ rfl, rfl⟩
  · rsimp; intro ks h; cases h

/-- **Completeness of the decoder.** For every compiled schema `cs` whose eid lists (those of
    its entity nodes and of its entity type entries) are strictly increasing (`hs`), every schema
    id `sid` and the exact bytes `encodeSchema sid cs` returns, `decode_schema` returns `Ok ks`,
    with tables related to `cs`, which keep the bytes. `compileSchema` writes such a `cs` for a
    schema with a request environment (`Cedarc.Schema.Thm.compileSchema_eids_sorted`). -/
theorem decode_schema_enc_complete (hplat : System.Platform.numBits = 64) {sid : ByteArray}
    {cs : CompiledSchema}
    (hs : (∀ (i : Nat) (t : EntityType) (e : Eids), cs.nodes[i]? = some (.entity t e) →
        Cedarc.Schema.Thm.EidsSorted e) ∧ (∀ x ∈ cs.ets, Cedarc.Schema.Thm.EidsSorted x.eids))
    {bytes : ByteArray} (henc : encodeSchema sid cs = .ok bytes) {v : alloc.vec.Vec Std.U8}
    (hv : v.val.map toU8 = bytes.data.toList) :
    schema.decode_schema v ⦃ r => ∃ ks, r = .Ok ks ∧ KSR ks cs ∧ ks.bytes = v ⦄ := by
  unfold schema.decode_schema
  apply WP.spec_bind (decode_tables_enc_complete hplat hs henc hv)
  rintro r ⟨ns, ets, acts, order, rfl, hK⟩
  rsimp
  exact ⟨_, rfl, hK, rfl⟩

/-- `decode_schema_enc` with the order of the actions: on the bytes `encodeSchema sid cs`
    returns, the decoded `ks.order` is `actionOrder cs.acts`, the order `cedarc` writes. -/
theorem decode_schema_enc_order (hplat : System.Platform.numBits = 64) {sid : ByteArray}
    {cs : CompiledSchema}
    {bytes : ByteArray} (henc : encodeSchema sid cs = .ok bytes) {v : alloc.vec.Vec Std.U8}
    (h : Pre bytes v) :
    schema.decode_schema v ⦃ r => ∀ ks, r = .Ok ks →
      KSR ks cs ∧ ks.order.val.map (·.val) = actionOrder cs.acts ⦄ := by
  unfold schema.decode_schema
  apply WP.spec_bind (WP.spec_mono (decode_tables_enc_both hplat henc h) (fun _ hr => hr.1))
  rintro r hr
  rcases r with ⟨ns, ets, acts, order⟩ | e
  · rsimp
    intro ks hk; cases hk
    exact hr _ _ _ _ rfl
  · rsimp; intro ks h; cases h

theorem witems_mem {α} {f : ByteArray → α → Except String ByteArray} :
    ∀ {b b' : ByteArray} {xs : List α}, witems f b xs = .ok b' →
      ∀ x ∈ xs, ∃ b1 b2, f b1 x = .ok b2
  | _, _, [], _, _, hx => absurd hx List.not_mem_nil
  | b, b', y :: ys, h, x, hx => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, b1, hb1⟩
    · exact witems_mem hr x hx

theorem wlist_mem {α} {f : ByteArray → α → Except String ByteArray} {b b' : ByteArray}
    {xs : List α} (h : wlist b xs f = .ok b') : ∀ x ∈ xs, ∃ b1 b2, f b1 x = .ok b2 :=
  witems_mem (wlist_parts h).2

/-- The ids of the ancestors of the actions that `encodeSchema` writes have fewer than `2^32`
    bytes: `wstr` writes their length as a `u32`. -/
theorem encodeSchema_anc_eid {sid : ByteArray} {cs : CompiledSchema} {bytes : ByteArray}
    (henc : encodeSchema sid cs = .ok bytes) :
    ∀ a ∈ cs.acts, ∀ w ∈ a.ancestors, (utf8 w.eid).length < 2^32 := by
  intro a ha w hw
  unfold encodeSchema at henc
  split at henc
  swap
  · cases henc
  obtain ⟨b0, -, h1⟩ := except_bind_ok henc
  obtain ⟨h1, -⟩ := checkSchemaSize_bind h1
  unfold encodeTables at h1
  obtain ⟨b1, -, h2⟩ := except_bind_ok h1
  obtain ⟨b2, -, h3⟩ := except_bind_ok h2
  obtain ⟨b3, hb3, -⟩ := except_bind_ok h3
  obtain ⟨c1, c2, hc⟩ := wlist_mem hb3 a ha
  unfold waction at hc
  obtain ⟨d1, -, hd⟩ := except_bind_ok hc
  obtain ⟨d2, hd2, -⟩ := except_bind_ok hd
  obtain ⟨e1, e2, he⟩ := wlist_mem hd2 w hw
  unfold wuid at he
  obtain ⟨f1, -, hf⟩ := except_bind_ok he
  exact utf8_length_lt hf

end CedarxProofs.SchemaDecode
