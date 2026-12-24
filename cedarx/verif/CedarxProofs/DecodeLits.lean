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
import CedarxProofs.Mem
import CedarxProofs.Eq
import CedarxProofs.Rec
import CedarxProofs.Build
import CedarxProofs.StepMore
import CedarxSpec.Thm.VM.SeedWF
import CedarxSpec.Thm.VM.SimFrame

/-!
# The kernel decoder inverts the Lean encoder: the literal arena

`decode.rs` reads the literal arena that `seedLits` (`CedarxSpec/Exec/Load.lean`) writes, checks it with
`scan_lits`, checks every `pshref` against the tags `scan_lits` returns, and appends the keys of
every `mkrec_` to the arena as `str` values.

* Part 1, `seedLits_ocorr`: every literal `lits[l]` is held, as `OCorr`, at the literal-segment
  address `litAddr refs[l]` (`(2 << 30) | refs[l]`) of any memory whose literal segment starts with
  the seeded arena. `pushRef_corr` gives what `OpRel.pushStr`/`pushUid`/`pushIp` (Run.lean) needs
  with `la = refs.map litAddr`.
* Part 2, `scan_lits_ok`, `scan_lits_tag`, `rd_ref_ok`: when `scan_lits` succeeds, an entry of
  `tags` other than `NO_TAG` is the tag byte of the arena at that offset, a `str`, `uid` or `ip` tag,
  and `lit_end` accepts the literal there. `rd_ref` builds `PushRef t a` with `tags[off] = t` and
  `a = litAddr off`.
* Part 3, `rd_mkrec_ok`: on the operands `optStrs` writes for `.mkRecord ks`, the `MkRec` that
  `rd_mkrec` returns satisfies `MkRecW ks` (StepMore.lean) in every literal segment of at most
  `SEG_MAX` bytes extending the arena it returns. The key handling is modelled on lists: the
  dedup by `key_seen` (`KeysInv`), the insertion sort (`insR`, `insert_key_loop_ok`,
  `sort_keys_loop_ok`), and the appended `str` values (`PK`, `push_keys_loop_ok`). The byte order
  of `key_lt` becomes `String`'s `<` by `utf8_lt_iff`.

The theorems about successful runs are proved by fixpoint induction on the `partial_fixpoint`
loops, so they do not need termination. Termination is proved separately (`scan_lits_term`,
`rd_ref_term`, `rd_mkrec_term`), and `scan_lits_spec`, `rd_ref_spec`, `rd_mkrec_spec` combine the two.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace CedarxProofs.DecodeLits

open CedarxProofs

/-! ### The bytes of the seeded literal arena -/

/-- The bytes `seedLitsList` appends for a literal (`pushStr`, `pushUid`, `pushIpNet`). -/
def litBytes : Cedarx.Lit → List UInt8
  | .str s => TAG_STR :: (le32 (utf8 s).length.toUInt32 ++ utf8 s)
  | .uid u => TAG_UID :: uidKeyBytes (encName u.ty) u.eid
  | .ip net => TAG_IP :: ipBytes net

theorem pushU64_toList (b : ByteArray) (w : UInt64) :
    (pushU64 b w).data.toList = b.data.toList ++ le64 w := by
  simp only [pushU64, push_toList, le64, List.append_assoc, List.cons_append, List.nil_append]

theorem pushStr_toList (a : Arena) (s : String) :
    (a.pushStr s).1.data.data.toList = a.data.data.toList ++ litBytes (.str s) ∧
      (a.pushStr s).2 = a.data.size.toUInt32 := by
  simp only [Arena.pushStr, pushBytes_toList, pushU32_toList, pushU8, push_toList, litBytes,
    List.append_assoc, List.cons_append, List.nil_append, and_true]
  rw [utf8_length]; rfl

theorem pushUid_toList (a : Arena) (ty eid : String) :
    (a.pushUid ty eid).1.data.data.toList = a.data.data.toList ++ (TAG_UID :: uidKeyBytes ty eid) ∧
      (a.pushUid ty eid).2 = a.data.size.toUInt32 := by
  simp only [Arena.pushUid, pushBytes_toList, pushU32_toList, pushU8, push_toList, uidKeyBytes,
    List.append_assoc, List.cons_append, List.nil_append, and_true]
  rw [utf8_length, utf8_length]; rfl

theorem pushIpNet_toList (a : Arena) (ip : IPAddr) :
    (a.pushIpNet ip).1.data.data.toList = a.data.data.toList ++ (TAG_IP :: ipBytes ip) ∧
      (a.pushIpNet ip).2 = a.data.size.toUInt32 := by
  simp only [Arena.pushIpNet, ipBytes]
  rcases ipFields ip with ⟨v6, pre, hi, lo⟩
  simp only [Arena.pushIp, pushU64_toList, pushU8, push_toList, List.append_assoc,
    List.cons_append, List.nil_append, and_true]

/-- The offsets `seedLitsList` records for `ls`, from the arena size `n`. -/
def offs (n : Nat) : List Cedarx.Lit → List UInt32
  | [] => []
  | l :: ls => n.toUInt32 :: offs (n + (litBytes l).length) ls

theorem seedLitsList_toList (a : Arena) (refs : Array Ref) (ls : List Cedarx.Lit) :
    (seedLitsList a refs ls).1.data.data.toList = a.data.data.toList ++ ls.flatMap litBytes ∧
      (seedLitsList a refs ls).2.toList = refs.toList ++ offs a.data.size ls := by
  induction ls generalizing a refs with
  | nil => simp [seedLitsList, offs]
  | cons l ls ih =>
    cases l with
    | str s =>
      obtain ⟨h1, h2⟩ := pushStr_toList a s
      obtain ⟨ih1, ih2⟩ := ih (a.pushStr s).1 (refs.push (a.pushStr s).2)
      have hs : (a.pushStr s).1.data.size = a.data.size + (litBytes (.str s)).length := by
        simp only [ByteArray.size, ← Array.length_toList, h1, List.length_append]
      simp only [seedLitsList]
      refine ⟨by rw [ih1, h1]; simp, ?_⟩
      rw [ih2, hs, h2]; simp [offs]
    | uid u =>
      obtain ⟨h1, h2⟩ := pushUid_toList a (encName u.ty) u.eid
      obtain ⟨ih1, ih2⟩ := ih (a.pushUid (encName u.ty) u.eid).1
        (refs.push (a.pushUid (encName u.ty) u.eid).2)
      have hs : (a.pushUid (encName u.ty) u.eid).1.data.size =
          a.data.size + (litBytes (.uid u)).length := by
        simp only [ByteArray.size, ← Array.length_toList, h1, List.length_append]; simp [litBytes]
      simp only [seedLitsList]
      refine ⟨by rw [ih1, h1]; simp [litBytes], ?_⟩
      rw [ih2, hs, h2]; simp [offs]
    | ip net =>
      obtain ⟨h1, h2⟩ := pushIpNet_toList a net
      obtain ⟨ih1, ih2⟩ := ih (a.pushIpNet net).1 (refs.push (a.pushIpNet net).2)
      have hs : (a.pushIpNet net).1.data.size = a.data.size + (litBytes (.ip net)).length := by
        simp only [ByteArray.size, ← Array.length_toList, h1, List.length_append]; simp [litBytes]
      simp only [seedLitsList]
      refine ⟨by rw [ih1, h1]; simp [litBytes], ?_⟩
      rw [ih2, hs, h2]; simp [offs]

theorem length_offs (n : Nat) (ls : List Cedarx.Lit) :
    (offs n ls).length = ls.length := by
  induction ls generalizing n with
  | nil => rfl
  | cons l ls ih => simp [offs, ih]

theorem getElem_offs (n : Nat) (ls : List Cedarx.Lit) (l : Nat)
    (hl : l < (offs n ls).length) :
    (offs n ls)[l] = (n + ((ls.take l).flatMap litBytes).length).toUInt32 := by
  induction ls generalizing n l with
  | nil => simp [offs] at hl
  | cons x ls ih =>
    cases l with
    | zero => simp [offs]
    | succ l =>
      simp only [offs, List.getElem_cons_succ]
      rw [ih]
      simp [Nat.add_assoc]

theorem flatMap_split {α β} (f : α → List β) (ls : List α) (l : Nat) (hl : l < ls.length) :
    ls.flatMap f = (ls.take l).flatMap f ++ f ls[l] ++ (ls.drop (l + 1)).flatMap f := by
  have h := List.take_append_drop l ls
  rw [List.drop_eq_getElem_cons hl] at h
  conv => lhs; rw [← h]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-! ### Addresses of the literal segment -/

/-- The address of offset `o` of the literal segment (`(SEG_LITS << SEG_SHIFT) | o`). -/
def litAddr (r : UInt32) : UInt32 := ((2 : UInt32) <<< 30) ||| r

theorem litAddr_toNat (r : UInt32) (h : r.toNat < 2^30) : (litAddr r).toNat = 2^31 + r.toNat := by
  rw [litAddr, UInt32.toNat_or]
  have e : ((2 : UInt32) <<< 30).toNat = 2^30 * 2 := rfl
  rw [e, ← Nat.two_pow_add_eq_or_of_lt h 2]
  omega

theorem seg_litAddr (m : Mem) (r : UInt32) (h : r.toNat < 2^30) : m.seg (litAddr r) = m.li := by
  simp only [Mem.seg, litAddr_toNat r h]
  rw [show (2^31 + r.toNat) / 2^30 = 2 by omega]
  simp

theorem off_litAddr (r : UInt32) (h : r.toNat < 2^30) : Mem.off (litAddr r) = r.toNat := by
  simp only [Mem.off, litAddr_toNat r h]; omega

/-! ### Reading a literal from its bytes -/

theorem size_eq_length (b : ByteArray) : b.size = b.data.toList.length :=
  Array.length_toList.symm

theorem get!_split {b : ByteArray} {P X : List UInt8} (h : b.data.toList = P ++ X) {k : Nat}
    (hk : k < X.length) : b.get! (P.length + k) = X[k]! := by
  rcases b with ⟨d⟩
  have hs : P.length + k < d.size := by
    rw [← Array.length_toList]; simp only at h; rw [h]; simp; omega
  show d[P.length + k]! = X[k]!
  rw [getElem!_pos d _ hs, getElem!_pos X _ hk, ← Array.getElem_toList]
  simp only at h
  simp only [h]
  rw [List.getElem_append_right (by omega)]
  simp

theorem readU8_split {b : ByteArray} {P Q : List UInt8} {c : UInt8} (h : b.data.toList = P ++ c :: Q) :
    readU8 b P.length = c := by
  have := get!_split h (k := 0) (by simp)
  simpa [readU8] using this

theorem readU32_split {b : ByteArray} {P Q : List UInt8} {w : UInt32}
    (h : b.data.toList = P ++ (le32 w ++ Q)) : readU32 b P.length = w := by
  apply readU32_of_get!
  intro k hk
  rw [get!_split h (by simp [le32]; omega)]
  rw [getElem!_pos _ _ (by simp [le32]; omega), getElem!_pos _ _ (by simp [le32]; omega)]
  rw [List.getElem_append_left (by simp [le32]; omega)]

theorem bytesAt_split {b : ByteArray} {P X Q : List UInt8} (h : b.data.toList = P ++ (X ++ Q)) :
    bytesAt b P.length X.length = X := by
  simp [bytesAt, h]

theorem toUInt32_toNat_of_lt {n : Nat} (h : n < 2^32) : n.toUInt32.toNat = n := by
  rw [Nat.toUInt32]; exact UInt32.toNat_ofNat_of_lt' h

/-- A literal whose bytes `litBytes lit` are at offset `P.length` of the literal segment is
    held at its address. -/
theorem ocorr_lit {m : Mem} {P Q : List UInt8} {lit : Cedarx.Lit}
    (h : m.li.data.toList = P ++ (litBytes lit ++ Q)) (hsz : P.length + (litBytes lit).length ≤ 2^30) :
    OCorr m (Cedarx.Simulate.litValue lit) (litAddr P.length.toUInt32) := by
  have hl0 : 0 < (litBytes lit).length := by cases lit <;> simp [litBytes]
  have hP : P.length.toUInt32.toNat = P.length := toUInt32_toNat_of_lt (by omega)
  have hr : P.length.toUInt32.toNat < 2^30 := by omega
  have hsize : m.size (litAddr P.length.toUInt32) = P.length + (litBytes lit).length + Q.length := by
    simp only [Mem.size, seg_litAddr m _ hr, size_eq_length, h, List.length_append]; omega
  have hseg := seg_litAddr m _ hr
  have hoff : Mem.off (litAddr P.length.toUInt32) = P.length := by rw [off_litAddr _ hr, hP]
  cases lit with
  | str s =>
    simp only [litBytes, List.length_cons, List.length_append, le32_length] at hsz hsize
    have hlen : (utf8 s).length < 2^32 := by omega
    simp only [Cedarx.Simulate.litValue, OCorr, MCorr, Mem.tag, hseg, hoff]
    simp only [litBytes, List.cons_append, List.append_assoc] at h
    have htag := readU8_split h
    have h1 : m.li.data.toList = (P ++ [TAG_STR]) ++ (le32 (utf8 s).length.toUInt32 ++ (utf8 s ++ Q)) := by
      simp [h]
    have hlen' := readU32_split h1
    have h2 : m.li.data.toList = (P ++ [TAG_STR] ++ le32 (utf8 s).length.toUInt32) ++ (utf8 s ++ Q) := by
      simp [h]
    have hb := bytesAt_split h2
    simp only [List.length_append, List.length_singleton, le32_length] at hlen' hb
    refine ⟨htag, ?_, ?_⟩
    · simp only [Mem.strLen, hseg, hoff, hlen', toUInt32_toNat_of_lt hlen, hsize]; omega
    · simp only [Mem.strLen, hseg, hoff, hlen', toUInt32_toNat_of_lt hlen]
      rw [show P.length + 1 + 4 = P.length + 5 by omega] at hb
      exact hb
  | uid u =>
    simp only [litBytes, uidKeyBytes, List.length_cons, List.length_append, le32_length] at hsz hsize
    have hlt : (utf8 (encName u.ty)).length < 2^32 := by omega
    have hle : (utf8 u.eid).length < 2^32 := by omega
    simp only [Cedarx.Simulate.litValue, OCorr, MCorr, Mem.tag, hseg, hoff]
    simp only [litBytes, uidKeyBytes, List.cons_append, List.append_assoc] at h
    have htag := readU8_split h
    have h1 : m.li.data.toList = (P ++ [TAG_UID]) ++ (le32 (utf8 (encName u.ty)).length.toUInt32 ++
        (utf8 (encName u.ty) ++ le32 (utf8 u.eid).length.toUInt32 ++ utf8 u.eid ++ Q)) := by
      simp [h]
    have htl := readU32_split h1
    have h2 : m.li.data.toList = (P ++ [TAG_UID] ++ le32 (utf8 (encName u.ty)).length.toUInt32 ++
        utf8 (encName u.ty)) ++ (le32 (utf8 u.eid).length.toUInt32 ++ (utf8 u.eid ++ Q)) := by
      simp [h]
    have hel := readU32_split h2
    have h3 : m.li.data.toList = (P ++ [TAG_UID]) ++ ((le32 (utf8 (encName u.ty)).length.toUInt32 ++
        utf8 (encName u.ty) ++ le32 (utf8 u.eid).length.toUInt32 ++ utf8 u.eid) ++ Q) := by
      simp [h]
    have hb := bytesAt_split h3
    simp only [List.length_append, List.length_singleton, le32_length] at htl hel hb
    have etl : m.uidTl (litAddr P.length.toUInt32) = (utf8 (encName u.ty)).length := by
      simp only [Mem.uidTl, hseg, hoff, htl, toUInt32_toNat_of_lt hlt]
    have eel : m.uidEl (litAddr P.length.toUInt32) = (utf8 u.eid).length := by
      simp only [Mem.uidEl, hseg, hoff, etl]
      rw [show P.length + 5 + (utf8 (encName u.ty)).length =
        P.length + 1 + 4 + (utf8 (encName u.ty)).length by omega, hel, toUInt32_toNat_of_lt hle]
    refine ⟨htag, ?_, etl, eel, ?_⟩
    · simp only [Mem.uidKeyLen, etl, eel, hoff, hsize]; omega
    · simp only [Mem.uidKeyLen, etl, eel, hseg, hoff, uidKeyBytes]
      rw [show 8 + (utf8 (encName u.ty)).length + (utf8 u.eid).length =
        4 + (utf8 (encName u.ty)).length + 4 + (utf8 u.eid).length by omega]
      simpa only [List.append_assoc] using hb
  | ip net =>
    simp only [litBytes, List.length_cons, ipBytes_length] at hsz hsize
    simp only [Cedarx.Simulate.litValue, OCorr, Mem.tag, hseg, hoff]
    simp only [litBytes, List.cons_append] at h
    have htag := readU8_split h
    have h1 : m.li.data.toList = (P ++ [TAG_IP]) ++ (ipBytes net ++ Q) := by simp [h]
    have hb := bytesAt_split h1
    simp only [List.length_append, List.length_singleton, ipBytes_length] at hb
    exact ⟨htag, by rw [hsize]; omega, hb⟩

/-! ### Part 1: the seeded arena holds the literals -/

theorem empty_toList : ({} : Arena).data.data.toList = [] := rfl

theorem empty_size : ({} : Arena).data.size = 0 := rfl

theorem seedLits_toList (lits : Array Cedarx.Lit) {arena : Arena} {refs : Array Ref}
    (h : seedLits lits = (arena, refs)) :
    arena.data.data.toList = lits.toList.flatMap litBytes ∧ refs.toList = offs 0 lits.toList := by
  have := seedLitsList_toList {} #[] lits.toList
  simp only [seedLits] at h
  rw [h] at this
  rw [empty_toList, empty_size] at this
  simpa using this

theorem seedLits_size (lits : Array Cedarx.Lit) {arena : Arena} {refs : Array Ref}
    (h : seedLits lits = (arena, refs)) : refs.size = lits.size := by
  have := congrArg List.length (seedLits_toList lits h).2
  simpa [length_offs] using this

/-- Every literal `lits[l]` is held at the literal-segment address of `refs[l]`, in any memory
    whose literal segment starts with the seeded arena. -/
theorem seedLits_ocorr (lits : Array Cedarx.Lit) {arena : Arena} {refs : Array Ref}
    (h : seedLits lits = (arena, refs)) (hsz : arena.data.size ≤ 2^30)
    {m : Mem} {more : List UInt8} (hli : m.li.data.toList = arena.data.data.toList ++ more)
    {l : Nat} {lit : Cedarx.Lit} (hl : lits[l]? = some lit) :
    ∃ r, refs[l]? = some r ∧ r.toNat < 2^30 ∧
      OCorr m (Cedarx.Simulate.litValue lit) (litAddr r) := by
  obtain ⟨hd, hr⟩ := seedLits_toList lits h
  have hll : l < lits.toList.length := by
    have := (Array.getElem?_eq_some_iff.mp hl).1; simpa using this
  have hlit : lits.toList[l] = lit := by
    obtain ⟨_, h2⟩ := Array.getElem?_eq_some_iff.mp hl; simpa using h2
  have hsplit := flatMap_split litBytes lits.toList l hll
  rw [hlit] at hsplit
  have hrl : l < refs.toList.length := by rw [hr, length_offs]; exact hll
  have hrefs : refs[l]? = some ((((lits.toList.take l).flatMap litBytes).length).toUInt32) := by
    rw [← Array.getElem?_toList, List.getElem?_eq_getElem hrl]
    simp only [hr, getElem_offs, Nat.zero_add]
  have hlen : ((lits.toList.take l).flatMap litBytes).length + (litBytes lit).length ≤ 2^30 := by
    have := congrArg List.length hd
    rw [hsplit] at this
    simp only [List.length_append] at this
    have : arena.data.size = arena.data.data.toList.length := size_eq_length _
    omega
  refine ⟨_, hrefs, ?_, ?_⟩
  · rw [toUInt32_toNat_of_lt (by omega)]
    have : 0 < (litBytes lit).length := by cases lit <;> simp [litBytes]
    omega
  · apply ocorr_lit (Q := (lits.toList.drop (l + 1)).flatMap litBytes ++ more) _ hlen
    rw [hli, hd, hsplit]; simp

/-! ### Inverting the Aeneas primitives -/

/-! ### Part 2: `scan_lits` -/

/-- `no_tags n` is `n` copies of `NO_TAG`. -/
theorem no_tags_ok {n : Std.Usize} {r : alloc.vec.Vec Std.U8} (h : decode.no_tags n = ok r) :
    r.length = n.val ∧ ∀ x ∈ r.val, x = decode.NO_TAG := by
  unfold decode.no_tags at h
  have hr := from_elem_ok rfl h
  refine ⟨by simp [alloc.vec.Vec.length, hr], fun x hx => ?_⟩
  rw [hr] at hx
  exact List.eq_of_mem_replicate hx

/-- The literal at offset `o` is well formed (`lit_end` accepts it). -/
def LitOK (lits : alloc.vec.Vec Std.U8) (o : Nat) : Prop :=
  ∃ (u : Std.Usize) (e : Std.Usize), u.val = o ∧ decode.lit_end lits u = ok (.Ok e)

/-- Every entry of `tags` is `NO_TAG`, or the byte of `lits` at its offset, where a well-formed
    literal starts. -/
def TagsOK (lits tags : alloc.vec.Vec Std.U8) : Prop :=
  ∀ j (hj : j < tags.val.length), tags.val[j] = decode.NO_TAG ∨
    (tags.val[j] = lits.val[j]! ∧ LitOK lits j)

theorem scan_lits_loop_ok (lits : alloc.vec.Vec Std.U8) : ∀ tags o r,
    decode.scan_lits_loop lits tags o = ok r → ∀ tags', r = .Ok tags' →
    TagsOK lits tags → TagsOK lits tags' ∧ tags'.length = tags.length := by
  refine decode.scan_lits_loop.fixpoint_induct lits
    (fun f => ∀ tags o r, f tags o = ok r → ∀ tags', r = .Ok tags' →
      TagsOK lits tags → TagsOK lits tags' ∧ tags'.length = tags.length) (adm2 _) ?_
  intro f ih tags o r hr tags' hr' hT
  dsimp only at hr
  split at hr
  · obtain ⟨e, he, hr⟩ := bind_eq_ok.mp hr
    cases e with
    | Err err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hr
      simp at hr; subst hr; cases hr'
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hr
      obtain ⟨i1, hi1, hr⟩ := bind_eq_ok.mp hr
      obtain ⟨x, hx, hr⟩ := bind_eq_ok.mp hr
      obtain ⟨_, back⟩ := x
      obtain ⟨hlt, hback⟩ := idx_mut_ok hx
      simp only at hback hr
      subst hback
      have hi1' := idx_ok hi1
      have hT1 : TagsOK lits (alloc.vec.Vec.set tags o i1) := by
        intro j hj
        simp only [alloc.vec.Vec.set_val_eq, List.length_set] at hj ⊢
        by_cases hjo : j = o.val
        · subst hjo
          right
          rw [List.getElem_set_self]
          refine ⟨?_, o, val, rfl, he⟩
          rw [getElem!_def, hi1']
        · rw [List.getElem_set_ne (Ne.symm hjo)]
          exact hT j hj
      obtain ⟨h1, h2⟩ := ih _ val r hr tags' hr' hT1
      exact ⟨h1, by rw [h2]; try simp⟩
  · obtain rfl := ok_inj hr; cases hr'
    exact ⟨hT, rfl⟩

/-- `scan_lits` soundness: on success, `tags` has an entry per byte of the arena, and an entry
    other than `NO_TAG` is the tag byte of a literal that `lit_end` accepts. -/
theorem scan_lits_ok {lits tags : alloc.vec.Vec Std.U8}
    (h : decode.scan_lits lits = ok (.Ok tags)) :
    tags.length = lits.length ∧ ∀ j (hj : j < tags.val.length), tags.val[j] ≠ decode.NO_TAG →
      ∃ hl : j < lits.val.length, tags.val[j] = lits.val[j] ∧ LitOK lits j := by
  unfold decode.scan_lits at h
  obtain ⟨t0, ht0, h⟩ := bind_eq_ok.mp h
  obtain ⟨hl0, hn0⟩ := no_tags_ok ht0
  have hT0 : TagsOK lits t0 := fun j hj => .inl (hn0 _ (List.getElem_mem hj))
  obtain ⟨hT, hl⟩ := scan_lits_loop_ok lits t0 0#usize _ h tags rfl hT0
  have hlen : tags.length = lits.length := by
    rw [hl]; simp only [alloc.vec.Vec.length] at hl0 ⊢; rw [hl0]; simp [alloc.vec.Vec.len]
  refine ⟨hlen, fun j hj hne => ?_⟩
  have hjl : j < lits.val.length := by
    simp only [alloc.vec.Vec.length] at hlen; omega
  rcases hT j hj with h1 | ⟨h1, h2⟩
  · exact absurd h1 hne
  · exact ⟨hjl, by rw [h1, getElem!_pos lits.val j hjl], h2⟩

/-- A literal `lit_end` accepts starts with the tag of a string, a UID or an IP address. -/
theorem lit_end_tag {lits : alloc.vec.Vec Std.U8} {u e : Std.Usize}
    (h : decode.lit_end lits u = ok (.Ok e)) :
    ∃ hu : u.val < lits.val.length, lits.val[u.val] = mem.TAG_STR ∨ lits.val[u.val] = mem.TAG_UID ∨
      lits.val[u.val] = mem.TAG_IP := by
  unfold decode.lit_end at h
  obtain ⟨t, ht, h⟩ := bind_eq_ok.mp h
  have ht' := idx_ok ht
  obtain ⟨hu, hut⟩ := List.getElem?_eq_some_iff.mp ht'
  refine ⟨hu, ?_⟩
  rw [hut]
  by_cases hS : t = mem.TAG_STR
  · exact .inl hS
  by_cases hU : t = mem.TAG_UID
  · exact .inr (.inl hU)
  by_cases hI : t = mem.TAG_IP
  · exact .inr (.inr hI)
  simp only [hS, hU, hI, ↓reduceIte] at h
  simp at h

/-- The `pshref` check: `tags[o] = t` with `t ≠ NO_TAG` means that `lits[o] = t`, `t` is the
    tag of a string, a UID or an IP address, and `lit_end` accepts the literal at `o`. -/
theorem scan_lits_tag {lits tags : alloc.vec.Vec Std.U8}
    (h : decode.scan_lits lits = ok (.Ok tags)) {o : Nat} {t : Std.U8}
    (ht : tags.val[o]? = some t) (hne : t ≠ decode.NO_TAG) :
    lits.val[o]? = some t ∧ (t = mem.TAG_STR ∨ t = mem.TAG_UID ∨ t = mem.TAG_IP) ∧
      LitOK lits o := by
  obtain ⟨_, hs⟩ := scan_lits_ok h
  obtain ⟨ho, hot⟩ := List.getElem?_eq_some_iff.mp ht
  obtain ⟨hl, heq, hok⟩ := hs o ho (by rw [hot]; exact hne)
  rw [hot] at heq
  refine ⟨by rw [List.getElem?_eq_getElem hl, heq], ?_, hok⟩
  obtain ⟨u, e, hu, he⟩ := hok
  obtain ⟨_, htag⟩ := lit_end_tag he
  subst hu
  rw [heq]; exact htag

/-! ### `pshref` -/

@[step]
theorem seg_lits_spec : mem.SEG_LITS <<< mem.SEG_SHIFT ⦃ r => r.val = 2 * 2^30 ⦄ := by
  simp only [mem.SEG_LITS, mem.SEG_SHIFT]
  step*

theorem seg_lits_ok {x : Std.U32} (h : mem.SEG_LITS <<< mem.SEG_SHIFT = ok x) : x.val = 2 * 2^30 := by
  obtain ⟨y, hy, hy'⟩ := of_spec seg_lits_spec
  rw [h] at hy; obtain rfl := ok_inj hy; exact hy'

theorem toU32_or_lits {x off : Std.U32} (hx : x.val = 2 * 2^30) :
    toU32 (x ||| off) = litAddr (toU32 off) := by
  apply UInt32.toNat_inj.mp
  rw [toU32_toNat, UScalar.val_or, litAddr, UInt32.toNat_or, toU32_toNat, hx]
  rfl

/-- What a successful `rd_ref` read: a tag byte `t` and an offset `off`, with `tags[off] = t`
    and `t ≠ NO_TAG`, and the address of `off` in the literal segment. -/
theorem rd_ref_ok {b : alloc.vec.Vec Std.U8} {pos : Std.Usize} {tags : alloc.vec.Vec Std.U8}
    {op : prog.Op} {p : Std.Usize} (h : decode.rd_ref b pos tags = ok (.Ok (op, p))) :
    ∃ t off p1 a, decode.rd_byte b pos = ok (.Ok (t, p1)) ∧ decode.rd_word b p1 = ok (.Ok (off, p)) ∧
      op = .PushRef t a ∧ toU32 a = litAddr (toU32 off) ∧ t ≠ decode.NO_TAG ∧
      tags.val[off.val]? = some t := by
  unfold decode.rd_ref at h
  obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
  cases r1 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  | Ok v1 =>
    obtain ⟨t, p1⟩ := v1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
    cases r2 with
    | Err e => simp [
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at h
    | Ok v2 =>
      obtain ⟨off, p2⟩ := v2
      simp only [bind_ok, lift] at h
      by_cases hn : t = decode.NO_TAG
      · simp [hn] at h
      simp only [hn, ↓reduceIte] at h
      change (if UScalar.cast .Usize off ≥ tags.len then _ else _) = _ at h
      split at h
      · simp at h
      rename_i hlt
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
      split at h
      · simp at h
      rename_i heq
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨t, off, p1, _, hr1, hr2, rfl, toU32_or_lits (seg_lits_ok hi2), hn, ?_⟩
      have := idx_ok hi1
      simp only [U32.cast_Usize_val_eq] at this
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
      rw [this, heq]

/-- `pushRef` in `OpRel` (Run.lean): with `la` the literal-segment addresses of the seeded refs,
    the address the decoder builds from the wire offset `refs[l]!` is `la[l]`, and it holds the
    literal (part 1). -/
theorem pushRef_corr (lits : Array Cedarx.Lit) {arena : Arena} {refs : Array Ref}
    (h : seedLits lits = (arena, refs)) (hsz : arena.data.size ≤ 2^30)
    {m : Mem} {more : List UInt8} (hli : m.li.data.toList = arena.data.data.toList ++ more)
    {l : Nat} {lit : Cedarx.Lit} (hl : lits[l]? = some lit)
    {off a : Std.U32} (hoff : toU32 off = refs[l]!) (ha : toU32 a = litAddr (toU32 off)) :
    (refs.map litAddr)[l]? = some (toU32 a) ∧
      OCorr m (Cedarx.Simulate.litValue lit) (toU32 a) := by
  obtain ⟨r, hr, _, hc⟩ := seedLits_ocorr lits h hsz hli hl
  have hr! : refs[l]! = r := by rw [getElem!_def, hr]
  rw [ha, hoff, hr!]
  refine ⟨?_, hc⟩
  rw [Array.getElem?_map, hr]; rfl

/-! ### Part 3: the keys of `mkrec_`

#### `keepFirst` -/

theorem length_keepFirst : ∀ (seen ks : List String), (keepFirst seen ks).length = ks.length
  | _, [] => rfl
  | seen, k :: ks => by
    simp only [keepFirst]; split <;> simp [length_keepFirst]

/-- A kept key is the key at its position, and its first occurrence. -/
theorem keepFirst_some : ∀ (seen ks : List String) (j : Nat) (s : String),
    (keepFirst seen ks)[j]? = some (some s) →
    ks[j]? = some s ∧ s ∉ seen ∧ ∀ j' < j, ks[j']? ≠ some s
  | _, [], j, s, h => by simp [keepFirst] at h
  | seen, k :: ks, j, s, h => by
    simp only [keepFirst] at h
    split at h
    · rename_i hk
      cases j with
      | zero => simp at h
      | succ j =>
        simp only [List.getElem?_cons_succ] at h
        obtain ⟨h1, h2, h3⟩ := keepFirst_some seen ks j s h
        refine ⟨by simpa using h1, h2, fun j' hj' => ?_⟩
        cases j' with
        | zero =>
          simp only [List.getElem?_cons_zero, ne_eq, Option.some.injEq]
          rintro rfl; exact h2 (by simpa using hk)
        | succ j' => simpa using h3 j' (by omega)
    · rename_i hk
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨rfl, by simpa using hk, fun j' hj' => by omega⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at h
        obtain ⟨h1, h2, h3⟩ := keepFirst_some (k :: seen) ks j s h
        refine ⟨by simpa using h1, fun hs => h2 (List.mem_cons_of_mem _ hs), fun j' hj' => ?_⟩
        cases j' with
        | zero =>
          simp only [List.getElem?_cons_zero, ne_eq, Option.some.injEq]
          rintro rfl; exact h2 List.mem_cons_self
        | succ j' => simpa using h3 j' (by omega)

/-- The first occurrence of a key not in `seen` is kept. -/
theorem keepFirst_first : ∀ (seen ks : List String) (j : Nat) (s : String),
    ks[j]? = some s → s ∉ seen → (∀ j' < j, ks[j']? ≠ some s) →
    (keepFirst seen ks)[j]? = some (some s)
  | _, [], j, s, h, _, _ => by simp at h
  | seen, k :: ks, j, s, h, hs, hf => by
    simp only [keepFirst]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [hs]
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      have hk : k ≠ s := fun e => hf 0 (by omega) (by simp [e])
      have hf' : ∀ j' < j, ks[j']? ≠ some s := fun j' hj' => by
        simpa using hf (j' + 1) (by omega)
      split
      · simpa using keepFirst_first seen ks j s h hs hf'
      · simp only [List.getElem?_cons_succ]
        refine keepFirst_first (k :: seen) ks j s h ?_ hf'
        simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hk, hs⟩

/-- Every key of `ks` has a first occurrence, which `keepFirst [] ks` keeps. -/
theorem keepFirst_cover (ks : List String) (j : Nat) (hj : j < ks.length) :
    ∃ j0 ≤ j, (keepFirst [] ks)[j0]? = some (some ks[j]) := by
  classical
  have hex : ∃ n, ks[n]? = some ks[j] := ⟨j, by simp [hj]⟩
  let j0 := Nat.find hex
  have h0 : ks[j0]? = some ks[j] := Nat.find_spec hex
  have hle : j0 ≤ j := Nat.find_min' hex (by simp [hj])
  refine ⟨j0, hle, keepFirst_first [] ks j0 ks[j] h0 (by simp) fun j' hj' => ?_⟩
  exact Nat.find_min hex hj'

/-! #### Insertion into a sorted list, on lists

`insR f x R` inserts `x` into `R`, a list sorted by decreasing `f`, scanning from the head: it is
the reversed form of `insert_key`, which moves `keys[j]` down past the larger keys before it. -/

section InsSort
variable {α : Type} (f : α → List UInt8)

def insR (x : α) : List α → List α
  | [] => [x]
  | y :: R => if f x < f y then y :: insR x R else x :: y :: R

theorem insR_perm (x : α) : ∀ R, (insR f x R).Perm (x :: R)
  | [] => List.Perm.refl _
  | y :: R => by
    simp only [insR]
    split
    · exact ((insR_perm x R).cons y).trans (List.Perm.swap x y R)
    · exact List.Perm.refl _

theorem insR_desc (x : α) : ∀ R, R.Pairwise (fun a b => f b < f a) → (∀ y ∈ R, f x ≠ f y) →
    (insR f x R).Pairwise (fun a b => f b < f a)
  | [], _, _ => List.pairwise_singleton _ _
  | y :: R, hR, hx => by
    simp only [insR]
    obtain ⟨hy, hR'⟩ := List.pairwise_cons.mp hR
    split
    · rename_i hlt
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, insR_desc x R hR' fun z hz => hx z (List.mem_cons_of_mem _ hz)⟩
      rcases List.mem_cons.mp ((insR_perm f x R).mem_iff.mp hz) with rfl | hz
      · exact hlt
      · exact hy z hz
    · rename_i hnlt
      have hyx : f y < f x := Std.lt_of_le_of_ne (List.not_lt.mp hnlt) (Ne.symm (hx y List.mem_cons_self))
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hR⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hyx
      · exact List.lt_trans (hy z hz) hyx

end InsSort

/-! #### Comparing keys (`key_eq`, `key_lt`) -/

theorem key_lt_loop_spec (s : alloc.vec.Vec Std.U8) (o1 n1 o2 n2 n i : Std.Usize)
    (h1 : o1.val + n1.val ≤ s.length) (h2 : o2.val + n2.val ≤ s.length)
    (hn : n.val = min n1.val n2.val) (hi : i.val ≤ n.val) :
    decode.key_lt_loop s o1 n1 o2 n2 n i ⦃ r =>
      (r = true ↔ vbytes s (o1.val + i.val) (n1.val - i.val) <
        vbytes s (o2.val + i.val) (n2.val - i.val)) ⦄ := by
  rw [decode.key_lt_loop.eq_1]
  split
  · step as ⟨j1, hj1⟩
    step as ⟨x, hx⟩
    step as ⟨j2, hj2⟩
    step as ⟨y, hy⟩
    have e1 := vbytes_cons s (o1.val + i.val) (n1.val - i.val) (by scalar_tac) (by scalar_tac)
    have e2 := vbytes_cons s (o2.val + i.val) (n2.val - i.val) (by scalar_tac) (by scalar_tac)
    rw [e1, e2, List.cons_lt_cons_iff]
    have ex : toU8 s.val[o1.val + i.val]! = toU8 x := by
      rw [hx, ← hj1, getElem!_pos s.val _ (by scalar_tac)]
    have ey : toU8 s.val[o2.val + i.val]! = toU8 y := by
      rw [hy, ← hj2, getElem!_pos s.val _ (by scalar_tac)]
    simp only [ex, ey, toU8_lt_iff]
    split
    · rename_i hne
      simp only [WP.spec_ok, decide_eq_true_eq]
      have : toU8 x ≠ toU8 y := fun h => by
        have := toU8_inj h; simp [this] at hne
      simp [this]
    · rename_i heq
      have hxy : x = y := UScalar.eq_of_val_eq (by simpa using heq)
      step as ⟨i3, hi3⟩
      apply WP.spec_mono (key_lt_loop_spec s o1 n1 o2 n2 n i3 h1 h2 hn (by scalar_tac))
      intro r hr
      rw [hr, hi3, hxy]
      simp only [lt_self_iff_false, true_and, false_or, Nat.sub_sub, Nat.add_assoc]
  · rename_i hge
    have hin : n.val ≤ i.val := by scalar_tac
    simp only [WP.spec_ok, decide_eq_true_eq]
    by_cases hlt : n1.val < n2.val
    · have e1 : n1.val - i.val = 0 := by scalar_tac
      rw [e1, vbytes_zero]
      obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil
        (vbytes_ne_nil s (o2.val + i.val) (n2.val - i.val) (by scalar_tac) (by scalar_tac))
      rw [hb]
      simp only [List.nil_lt_cons, iff_true]
      scalar_tac
    · have e2 : n2.val - i.val = 0 := by scalar_tac
      rw [e2, vbytes_zero]
      simp only [List.not_lt_nil, iff_false]
      scalar_tac
termination_by n.val - i.val
decreasing_by scalar_decr_tac

theorem key_lt_ok {s : alloc.vec.Vec Std.U8} {o1 n1 o2 n2 : Std.Usize} {r : Bool}
    (h1 : o1.val + n1.val ≤ s.length) (h2 : o2.val + n2.val ≤ s.length)
    (h : decode.key_lt s o1 n1 o2 n2 = ok r) :
    (r = true ↔ vbytes s o1.val n1.val < vbytes s o2.val n2.val) := by
  unfold decode.key_lt at h
  simp only [alloc.vec.Vec.len, gt_iff_lt] at h
  rw [ite_eq_right (by scalar_tac)] at h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
  have := sub_ok hi2
  rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)] at h
  obtain ⟨i5, hi5, h⟩ := bind_eq_ok.mp h
  have := sub_ok hi5
  rw [ite_eq_right (by scalar_tac)] at h
  split at h
  · obtain ⟨y, hy, hy'⟩ := of_spec (key_lt_loop_spec s o1 n1 o2 n2 n1 0#usize h1 h2
      (by scalar_tac) (by scalar_tac))
    simp only [bind_ok] at h
    rw [h] at hy; obtain rfl := ok_inj hy; simpa using hy'
  · obtain ⟨y, hy, hy'⟩ := of_spec (key_lt_loop_spec s o1 n1 o2 n2 n2 0#usize h1 h2
      (by scalar_tac) (by scalar_tac))
    simp only [bind_ok] at h
    rw [h] at hy; obtain rfl := ok_inj hy; simpa using hy'

theorem key_eq_loop_spec (s : alloc.vec.Vec Std.U8) (o1 o2 n i : Std.Usize)
    (h1 : o1.val + n.val ≤ s.length) (h2 : o2.val + n.val ≤ s.length) (hi : i.val ≤ n.val) :
    decode.key_eq_loop s o1 o2 n i ⦃ b => (b = true ↔
      ∀ k, i.val ≤ k → k < n.val → s.val[o1.val + k]! = s.val[o2.val + k]!) ⦄ := by
  unfold decode.key_eq_loop
  step*
  · rename_i hne
    have e1 : s.val[o1.val + i.val]! = i2 := by
      rw [i2_post, ← i1_post]; exact getElem!_pos s.val _ (by scalar_tac)
    have e2 : s.val[o2.val + i.val]! = i4 := by
      rw [i4_post, ← i3_post]; exact getElem!_pos s.val _ (by scalar_tac)
    simp only [Bool.false_eq_true, false_iff]
    intro hk
    have := hk i.val (Nat.le_refl _) (by scalar_tac)
    rw [e1, e2] at this
    simp [this] at hne
  · have e1 : s.val[o1.val + i.val]! = i2 := by
      rw [i2_post, ← i1_post]; exact getElem!_pos s.val _ (by scalar_tac)
    have e2 : s.val[o2.val + i.val]! = i4 := by
      rw [i4_post, ← i3_post]; exact getElem!_pos s.val _ (by scalar_tac)
    have heq : i2 = i4 := by
      have := ‹¬(i2 != i4) = true›; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this; exact this
    rw [b_post]
    constructor
    · intro hk k hik hkn
      rcases Nat.eq_or_lt_of_le hik with h | h
      · subst h; rw [e1, e2, heq]
      · exact hk k (by omega) hkn
    · intro hk k hik hkn; exact hk k (by omega) hkn
termination_by n.val - i.val
decreasing_by scalar_decr_tac

theorem key_eq_ok {s : alloc.vec.Vec Std.U8} {o1 o2 n : Std.Usize} {r : Bool}
    (h1 : o1.val + n.val ≤ s.length) (h2 : o2.val + n.val ≤ s.length)
    (h : decode.key_eq s o1 o2 n = ok r) :
    (r = true ↔ vbytes s o1.val n.val = vbytes s o2.val n.val) := by
  unfold decode.key_eq at h
  simp only [alloc.vec.Vec.len, gt_iff_lt] at h
  rw [ite_eq_right (by scalar_tac)] at h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
  have := sub_ok hi2
  rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)] at h
  obtain ⟨i5, hi5, h⟩ := bind_eq_ok.mp h
  have := sub_ok hi5
  rw [ite_eq_right (by scalar_tac)] at h
  obtain ⟨y, hy, hy'⟩ := of_spec (key_eq_loop_spec s o1 o2 n 0#usize h1 h2 (by scalar_tac))
  rw [h] at hy; obtain rfl := ok_inj hy
  rw [hy']
  have hr := range_eq_iff s.val s.val o1.val o2.val n.val (by scalar_tac) (by scalar_tac)
  simp only [vbytes]
  constructor
  · intro hk; rw [hr.mp (fun k _ hk' => hk k (by simp) hk')]
  · intro he k _ hk
    exact hr.mpr (map_toU8_inj he) k (Nat.zero_le _) hk

/-! #### The keys of `rd_keys`: `(offset, length, operand index)` -/

abbrev Key := Std.Usize × Std.Usize × Std.U32

/-- The bytes of a key. -/
def kb (b : alloc.vec.Vec Std.U8) (x : Key) : List UInt8 := vbytes b x.1.val x.2.1.val

/-- The bytes of a key are in the input. -/
def InR (b : alloc.vec.Vec Std.U8) (x : Key) : Prop := x.1.val + x.2.1.val ≤ b.length

theorem key_seen_loop_ok (b : alloc.vec.Vec Std.U8) (keys : alloc.vec.Vec Key) (o n : Std.Usize)
    (hk : ∀ x ∈ keys.val, InR b x) (hon : o.val + n.val ≤ b.length) :
    ∀ j r, decode.key_seen_loop b keys o n j = ok r →
      (r = true ↔ ∃ x ∈ keys.val.drop j.val, kb b x = vbytes b o.val n.val) := by
  refine decode.key_seen_loop.fixpoint_induct b keys o n
    (fun f => ∀ j r, f j = ok r →
      (r = true ↔ ∃ x ∈ keys.val.drop j.val, kb b x = vbytes b o.val n.val)) (adm_fun _) ?_
  intro f ih j r hr
  dsimp only at hr
  split at hr
  · rename_i hj
    have hj' : j.val < keys.val.length := by scalar_tac
    obtain ⟨x, hx, hr⟩ := bind_eq_ok.mp hr
    have hx' := idx_ok hx
    rw [List.getElem?_eq_getElem hj', Option.some.injEq] at hx'
    have hdrop : keys.val.drop j.val = x :: keys.val.drop (j.val + 1) := by
      rw [List.drop_eq_getElem_cons hj', hx']
    obtain ⟨o2, n2, i2⟩ := x
    have hin : InR b (o2, n2, i2) := hk _ (by rw [← hx']; exact List.getElem_mem hj')
    simp only [InR] at hin
    rw [hdrop]
    simp only [List.mem_cons, exists_eq_or_imp]
    change (if n2 = n then _ else _) = _ at hr
    split at hr
    · rename_i hn2
      subst hn2
      obtain ⟨b1, hb1, hr⟩ := bind_eq_ok.mp hr
      have he := key_eq_ok hin hon hb1
      split at hr
      · obtain rfl := ok_inj hr
        simp only [true_iff]; left; simp only [kb]; exact he.mp ‹_›
      · rename_i hb
        obtain ⟨j1, hj1, hr⟩ := bind_eq_ok.mp hr
        have := add_ok hj1
        rw [ih j1 r hr, this]
        simp only [kb] at he ⊢
        constructor
        · intro h; exact .inr (by simpa using h)
        · rintro (h | h)
          · exact absurd (he.mpr h) hb
          · simpa using h
    · rename_i hn2
      obtain ⟨j1, hj1, hr⟩ := bind_eq_ok.mp hr
      have := add_ok hj1
      rw [ih j1 r hr, this]
      have hne : kb b (o2, n2, i2) ≠ vbytes b o.val n.val := by
        intro h
        have := congrArg List.length h
        simp only [kb] at this
        rw [vbytes_len hin, vbytes_len hon] at this
        exact hn2 (UScalar.eq_of_val_eq this)
      constructor
      · intro h; exact .inr (by simpa using h)
      · rintro (h | h)
        · exact absurd h hne
        · simpa using h
  · obtain rfl := ok_inj hr
    rename_i hj
    have : keys.val.drop j.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this]

/-! #### The readers, inverted -/

theorem rd_byte_ok {b : alloc.vec.Vec Std.U8} {pos : Std.Usize} {t : Std.U8} {q : Std.Usize}
    (h : decode.rd_byte b pos = ok (.Ok (t, q))) :
    pos.val < b.length ∧ b.val[pos.val]? = some t ∧ q.val = pos.val + 1 := by
  unfold decode.rd_byte at h
  dsimp only at h
  split at h
  · simp at h
  rename_i hp
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨by scalar_tac, idx_ok hi1, add_ok hi2⟩

theorem rd_word_ok {b : alloc.vec.Vec Std.U8} {pos : Std.Usize} {w : Std.U32} {q : Std.Usize}
    (h : decode.rd_word b pos = ok (.Ok (w, q))) :
    pos.val + 4 ≤ b.length ∧ toU32 w = readU32 (toBytes b) pos.val ∧ q.val = pos.val + 4 := by
  unfold decode.rd_word at h
  dsimp only at h
  split at h
  · simp at h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
  have e2 := sub_ok hi2
  split at h
  · simp at h
  rename_i h1 h2
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
  obtain ⟨i4, hi4, h⟩ := bind_eq_ok.mp h
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hl : pos.val + 4 ≤ b.length := by scalar_tac
  obtain ⟨y, hy, hy'⟩ := of_spec (rd_u32_spec b pos)
  rw [hi3] at hy; obtain rfl := ok_inj hy
  exact ⟨hl, hy'.1 hl, add_ok hi4⟩

theorem rd_count_ok {b : alloc.vec.Vec Std.U8} {pos : Std.Usize} {n q : Std.Usize}
    (h : decode.rd_count b pos = ok (.Ok (n, q))) :
    pos.val + 4 ≤ b.length ∧ n.val = (readU32 (toBytes b) pos.val).toNat ∧ q.val = pos.val + 4 := by
  unfold decode.rd_count at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
  cases r with
  | Err e => qsimp at h; simp at h
  | Ok v =>
    obtain ⟨w, q'⟩ := v
    qsimp at h
    obtain ⟨hl, hw, hq⟩ := rd_word_ok hr
    simp only [lift, bind_ok] at h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
    split at h
    · simp at h
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hl, ?_, hq⟩
    rw [U32.cast_Usize_val_eq, ← hw, toU32_toNat]

theorem rd_str_ok {b : alloc.vec.Vec Std.U8} {pos : Std.Usize} {o n q : Std.Usize}
    (h : decode.rd_str b pos = ok (.Ok (o, n, q))) :
    pos.val + 4 ≤ b.length ∧ o.val = pos.val + 4 ∧ n.val = (readU32 (toBytes b) pos.val).toNat ∧
      o.val + n.val ≤ b.length ∧ q.val = o.val + n.val := by
  unfold decode.rd_str at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
  cases r with
  | Err e => qsimp at h; simp at h
  | Ok v =>
    obtain ⟨w, o'⟩ := v
    qsimp at h
    obtain ⟨hl, hw, hq⟩ := rd_word_ok hr
    simp only [lift, bind_ok] at h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
    have e1 := sub_ok hi1
    split at h
    · simp at h
    rename_i hn
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
    split at h
    · obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨hl, hq, ?_, by scalar_tac, add_ok hi2⟩
      rw [U32.cast_Usize_val_eq, ← hw, toU32_toNat]
    · obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
      simp at h

/-! #### Appending to the literal arena -/

theorem push_bytes_ok {dst src r : alloc.vec.Vec Std.U8} {o n : Std.Usize}
    (hr : o.val + n.val ≤ src.length) (h : decode.push_bytes dst src o n = ok r) :
    r.val = dst.val ++ (src.val.drop o.val).take n.val := by
  unfold decode.push_bytes at h
  dsimp only at h
  rw [ite_eq_right (by scalar_tac)] at h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
  have := sub_ok hi2
  rw [ite_eq_right (by scalar_tac)] at h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok.mp h
  rw [extend_from_slice_ok h, (slice_range_ok hsl).1]
  simp [add_ok hi3]

/-! #### `insert_key` and `sort_keys` -/

theorem decomp2 {α} (L : List α) (m : Nat) (h : m + 1 < L.length) :
    L = L.take m ++ L[m] :: L[m+1] :: L.drop (m+2) := by
  conv => lhs; rw [← List.take_append_drop m L, List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega)]

theorem swap_eq {α} (A D : List α) (x y : α) :
    ((A ++ y :: x :: D).set (A.length + 1) y).set A.length x = A ++ x :: y :: D := by
  simp [List.set_append_right]

theorem insert_key_loop_ok (b : alloc.vec.Vec Std.U8) : ∀ keys i r,
    decode.insert_key_loop b keys i = ok r → (∀ x ∈ keys.val, InR b x) →
    ∀ hi : i.val < keys.val.length,
      r.val = (insR (kb b) (keys.val[i.val]'hi) (keys.val.take i.val).reverse).reverse ++
        keys.val.drop (i.val + 1) := by
  refine decode.insert_key_loop.fixpoint_induct b
    (fun f => ∀ keys i r, f keys i = ok r → (∀ x ∈ keys.val, InR b x) →
      ∀ hi : i.val < keys.val.length,
        r.val = (insR (kb b) (keys.val[i.val]'hi) (keys.val.take i.val).reverse).reverse ++
          keys.val.drop (i.val + 1)) (adm2 _) ?_
  intro f ih keys i r h hk hi
  dsimp only at h
  split at h
  · rename_i hpos
    obtain ⟨x, hx, h⟩ := bind_eq_ok.mp h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
    obtain ⟨y, hy, h⟩ := bind_eq_ok.mp h
    have e1 := sub_ok hi1
    have hx' := idx_ok hx
    have hy' := idx_ok hy
    obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by scalar_tac⟩
    have hm1 : i1.val = m := by rw [e1.1]; simp; omega
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hx'
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hy'
    have hdec := decomp2 keys.val m (by omega)
    have hxm : keys.val[m+1] = x := by simp only [← hm]; exact hx'
    have hym : keys.val[m] = y := by simp only [← hm1]; exact hy'
    rw [hxm, hym] at hdec
    have hinx : InR b x := hk _ (by rw [← hx']; exact List.getElem_mem hi)
    have hiny : InR b y := hk _ (by rw [← hy']; exact List.getElem_mem _)
    rw [hx']
    generalize hA : keys.val.take m = A at hdec
    generalize hD : keys.val.drop (m + 2) = D at hdec
    have hAl : A.length = m := by rw [← hA]; simp; omega
    subst hAl
    have htake : keys.val.take i.val = A ++ [y] := by
      rw [hdec, hm, List.take_append, List.take_of_length_le (by omega)]; simp
    have hdrop : keys.val.drop (i.val + 1) = D := by
      rw [hdec, hm, show A.length + 1 + 1 = A.length + 2 by omega, List.drop_append,
        List.drop_of_length_le (by omega)]; simp
    rw [htake, hdrop, List.reverse_append, List.reverse_singleton, List.singleton_append]
    obtain ⟨o1, n1, j1⟩ := x
    obtain ⟨o2, n2, j2⟩ := y
    simp only [uncurry_apply_pair] at h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
    have hlt := key_lt_ok hinx hiny hb1
    split at h
    · rename_i hb
      obtain ⟨⟨_, back⟩, hb2, h⟩ := bind_eq_ok.mp h
      obtain ⟨_, hback⟩ := idx_mut_ok hb2
      simp only at hback h; subst hback
      obtain ⟨⟨_, back1⟩, hb3, h⟩ := bind_eq_ok.mp h
      obtain ⟨_, hback1⟩ := idx_mut_ok hb3
      simp only at hback1 h; subst hback1
      have hk2 : (alloc.vec.Vec.set (alloc.vec.Vec.set keys i (o2, n2, j2)) i1 (o1, n1, j1)).val =
          A ++ (o1, n1, j1) :: (o2, n2, j2) :: D := by
        simp only [alloc.vec.Vec.set_val_eq, hm, hm1, hdec]
        exact swap_eq _ _ _ _
      have hk2' : ∀ z ∈ (alloc.vec.Vec.set (alloc.vec.Vec.set keys i (o2, n2, j2)) i1
          (o1, n1, j1)).val, InR b z := by
        intro z hz; rw [hk2] at hz; apply hk; rw [hdec]
        simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
      have hi1' : i1.val < (alloc.vec.Vec.set (alloc.vec.Vec.set keys i (o2, n2, j2)) i1
          (o1, n1, j1)).val.length := by rw [hk2]; simp; omega
      rw [ih _ i1 r h hk2' hi1']
      have e2 : (alloc.vec.Vec.set (alloc.vec.Vec.set keys i (o2, n2, j2)) i1
          (o1, n1, j1)).val[i1.val]'hi1' = (o1, n1, j1) := by
        simp only [hk2, hm1]; simp
      rw [e2]
      simp only [hk2, hm1]
      have hlt' : kb b (o1, n1, j1) < kb b (o2, n2, j2) := hlt.mp hb
      simp only [insR, hlt', ↓reduceIte, List.reverse_cons, List.append_assoc, List.singleton_append]
      simp
    · rename_i hb
      obtain rfl := ok_inj h
      have hlt' : ¬ kb b (o1, n1, j1) < kb b (o2, n2, j2) := fun h' => hb (hlt.mpr h')
      simp only [insR, hlt', ↓reduceIte, List.reverse_cons, List.reverse_reverse, List.append_assoc,
        List.singleton_append]
      exact hdec
  · rename_i hz
    obtain rfl := ok_inj h
    have hi0 : i.val = 0 := by scalar_tac
    simp only [hi0, List.take_zero, List.reverse_nil, insR, List.reverse_singleton,
      List.singleton_append, zero_add]
    have := List.drop_eq_getElem_cons (l := keys.val) (i := 0) (by omega)
    simp only [List.drop_zero] at this
    conv => lhs; rw [this]

theorem sort_keys_loop_ok (b : alloc.vec.Vec Std.U8) : ∀ keys j r,
    decode.sort_keys_loop b keys j = ok r → (∀ x ∈ keys.val, InR b x) →
    keys.val.Pairwise (fun x y => kb b x ≠ kb b y) →
    (keys.val.take j.val).Pairwise (fun x y => kb b x < kb b y) →
    r.val.Perm keys.val ∧ r.val.Pairwise (fun x y => kb b x < kb b y) := by
  refine decode.sort_keys_loop.fixpoint_induct b
    (fun f => ∀ keys j r, f keys j = ok r → (∀ x ∈ keys.val, InR b x) →
      keys.val.Pairwise (fun x y => kb b x ≠ kb b y) →
      (keys.val.take j.val).Pairwise (fun x y => kb b x < kb b y) →
      r.val.Perm keys.val ∧ r.val.Pairwise (fun x y => kb b x < kb b y)) (adm2 _) ?_
  intro f ih keys j r h hk hd hs
  dsimp only at h
  split at h
  · rename_i hj
    have hj' : j.val < keys.val.length := by scalar_tac
    obtain ⟨keys1, hk1, h⟩ := bind_eq_ok.mp h
    obtain ⟨j1, hj1, h⟩ := bind_eq_ok.mp h
    have e1 := add_ok hj1
    have hins := insert_key_loop_ok b keys j keys1 hk1 hk hj'
    set x := keys.val[j.val]'hj' with hxdef
    have hsplit : keys.val = keys.val.take j.val ++ x :: keys.val.drop (j.val + 1) := by
      conv => lhs; rw [← List.take_append_drop j.val keys.val, List.drop_eq_getElem_cons hj']
    have hperm1 : (insR (kb b) x (keys.val.take j.val).reverse).reverse.Perm
        (keys.val.take j.val ++ [x]) := by
      refine (List.reverse_perm _).trans ?_
      refine (insR_perm (kb b) x _).trans ?_
      refine ((List.reverse_perm _).cons x).trans ?_
      exact List.perm_append_singleton x _ |>.symm
    have hperm : keys1.val.Perm keys.val := by
      rw [hins]
      conv => rhs; rw [hsplit]
      rw [← List.singleton_append (l := keys.val.drop _), ← List.append_assoc]
      exact hperm1.append_right _
    have hk' : ∀ z ∈ keys1.val, InR b z := fun z hz => hk z (hperm.mem_iff.mp hz)
    have hsym : ∀ {u v : Key}, kb b u ≠ kb b v → kb b v ≠ kb b u := fun h e => h e.symm
    have hd' : keys1.val.Pairwise (fun x y => kb b x ≠ kb b y) :=
      (hperm.pairwise_iff hsym).mpr hd
    have hxR : ∀ y ∈ (keys.val.take j.val).reverse, kb b x ≠ kb b y := by
      intro y hy
      rw [List.mem_reverse] at hy
      have hd2 := hd
      rw [hsplit, List.pairwise_append] at hd2
      exact hsym (hd2.2.2 y hy x List.mem_cons_self)
    have hdesc := insR_desc (kb b) x _ (List.pairwise_reverse.mpr hs) hxR
    have hs' : (keys1.val.take j1.val).Pairwise (fun x y => kb b x < kb b y) := by
      have hl : (insR (kb b) x (keys.val.take j.val).reverse).reverse.length = j1.val := by
        rw [hperm1.length_eq, e1]; simp; omega
      rw [hins, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      exact List.pairwise_reverse.mpr hdesc
    obtain ⟨h1, h2⟩ := ih keys1 j1 r h hk' hd' hs'
    exact ⟨h1.trans hperm, h2⟩
  · obtain rfl := ok_inj h
    rename_i hj
    rw [List.take_of_length_le (by scalar_tac)] at hs
    exact ⟨List.Perm.refl _, hs⟩

/-! #### `rd_keys` -/

/-- The bytes of an optional record key (`optStrs` in `CedarxSpec/Exec/Wire.lean`). -/
def optKeyBytes : Option String → List UInt8
  | none => [0]
  | some s => 1 :: (le32 (utf8 s).length.toUInt32 ++ utf8 s)

theorem drop_add_of {α} {l X T : List α} {p : Nat} (h : l.drop p = X ++ T) :
    l.drop (p + X.length) = T := by
  rw [← List.drop_drop, h]; simp

theorem getElem?_of_drop {α} {l T : List α} {c : α} {p : Nat} (h : l.drop p = c :: T) :
    l[p]? = some c := by
  have := congrArg (fun l => l[0]?) h
  simpa using this

theorem drop_succ_of {α} {l T : List α} {c : α} {p : Nat} (h : l.drop p = c :: T) :
    l.drop (p + 1) = T := by
  have := drop_add_of (X := [c]) (T := T) (by simpa using h)
  simpa using this

theorem length_le_of_drop {α} {l X T : List α} {p : Nat} (h : l.drop p = X ++ T) (hX : X ≠ []) :
    p + X.length ≤ l.length := by
  have hp : p < l.length := by
    by_contra hc; rw [List.drop_eq_nil_of_le (by omega)] at h
    exact hX (List.append_eq_nil_iff.mp h.symm).1
  have := congrArg List.length h
  simp at this
  omega

theorem readU32_of_drop {b : alloc.vec.Vec Std.U8} {q : Nat} {w : UInt32} {T : List UInt8}
    (h : (b.val.map toU8).drop q = le32 w ++ T) : readU32 (toBytes b) q = w := by
  have hq := length_le_of_drop h (by simp [le32])
  have hsplit : (toBytes b).data.toList = (b.val.map toU8).take q ++ (le32 w ++ T) := by
    rw [← h]; simp [toBytes]
  have hl : ((b.val.map toU8).take q).length = q := by simp at hq ⊢; omega
  have := readU32_split hsplit
  rwa [hl] at this

theorem vbytes_of_drop {b : alloc.vec.Vec Std.U8} {o : Nat} {X T : List UInt8}
    (h : (b.val.map toU8).drop o = X ++ T) : vbytes b o X.length = X := by
  simp only [vbytes, List.map_take, List.map_drop, h]; simp

/-- What `rd_keys` has read after `i` operands: the present keys, with their first positions
    and distinct bytes, covering every kept key read so far. -/
structure KeysInv (b : alloc.vec.Vec Std.U8) (opts : List (Option String)) (keys : List Key)
    (i : Nat) : Prop where
  good : ∀ x ∈ keys, InR b x ∧ x.2.2.val < i ∧ ∃ s, opts[x.2.2.val]? = some (some s) ∧ kb b x = utf8 s
  dist : keys.Pairwise (fun x y => kb b x ≠ kb b y)
  cover : ∀ j < i, ∀ s, opts[j]? = some (some s) → ∃ x ∈ keys, kb b x = utf8 s
  len : keys.length ≤ i

theorem rd_keys_loop_ok (b : alloc.vec.Vec Std.U8) (k : Std.Usize) (opts : List (Option String))
    (Q : List UInt8) (hk : k.val = opts.length) (hk32 : k.val < 2^32)
    (hs32 : ∀ s, some s ∈ opts → (utf8 s).length < 2^32) :
    ∀ keys p i r, decode.rd_keys_loop b k keys p i = ok r → ∀ keys' p', r = .Ok (keys', p') →
      KeysInv b opts keys.val i.val → i.val ≤ opts.length →
      (b.val.map toU8).drop p.val = (opts.drop i.val).flatMap optKeyBytes ++ Q →
      KeysInv b opts keys'.val opts.length ∧ (b.val.map toU8).drop p'.val = Q := by
  refine decode.rd_keys_loop.fixpoint_induct b k
    (fun f => ∀ keys p i r, f keys p i = ok r → ∀ keys' p', r = .Ok (keys', p') →
      KeysInv b opts keys.val i.val → i.val ≤ opts.length →
      (b.val.map toU8).drop p.val = (opts.drop i.val).flatMap optKeyBytes ++ Q →
      KeysInv b opts keys'.val opts.length ∧ (b.val.map toU8).drop p'.val = Q) (adm3 _) ?_
  intro f ih keys p i r h keys' p' hr hI hi hB
  dsimp only at h
  split at h
  · rename_i hik
    have hio : i.val < opts.length := by scalar_tac
    have hdrop : opts.drop i.val = opts[i.val] :: opts.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hio
    rw [hdrop, List.flatMap_cons, List.append_assoc] at hB
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok.mp h
    cases r0 with
    | Err e => qsimp at h; simp at h; subst h; cases hr
    | Ok v =>
      obtain ⟨fl, q⟩ := v
      qsimp at h
      obtain ⟨hpl, hfl, hq⟩ := rd_byte_ok hr0
      have hcases : ∀ c T, (b.val.map toU8).drop p.val = c :: T → toU8 fl = c := by
        intro c T hc
        have := getElem?_of_drop hc
        rw [List.getElem?_map, hfl] at this
        simpa using this
      cases ho : opts[i.val] with
      | none =>
        rw [ho] at hB
        simp only [optKeyBytes, List.singleton_append] at hB
        have hf0 := hcases _ _ hB
        have hf : fl = 0#u8 := toU8_inj (by rw [hf0]; rfl)
        rw [ite_eq_left hf] at h
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
        have e1 := add_ok hi1
        have hB' : (b.val.map toU8).drop q.val = (opts.drop i1.val).flatMap optKeyBytes ++ Q := by
          have := drop_succ_of hB
          rw [hq, e1]; exact this
        refine ih keys q i1 r h keys' p' hr ?_ (by scalar_tac) hB'
        refine ⟨fun x hx => ?_, hI.dist, fun j hj s hs => ?_, by have := hI.len; scalar_tac⟩
        · obtain ⟨h1, h2, h3⟩ := hI.good x hx; exact ⟨h1, by scalar_tac, h3⟩
        · rcases Nat.lt_or_ge j i.val with hj' | hj'
          · exact hI.cover j hj' s hs
          · have : j = i.val := by scalar_tac
            subst this; rw [List.getElem?_eq_getElem hio, ho] at hs; simp at hs
      | some s =>
        rw [ho] at hB
        simp only [optKeyBytes, List.cons_append, List.append_assoc] at hB
        have hf1 := hcases _ _ hB
        have hf : ¬ fl = 0#u8 := fun e => by subst e; simp [toU8] at hf1; exact absurd hf1 (by decide)
        have hf' : fl = 1#u8 := toU8_inj (by rw [hf1]; rfl)
        rw [ite_eq_right hf, ite_eq_left hf'] at h
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        have hBq : (b.val.map toU8).drop q.val =
            le32 (utf8 s).length.toUInt32 ++ (utf8 s ++ ((opts.drop (i.val + 1)).flatMap optKeyBytes ++ Q)) := by
          have := drop_succ_of hB
          rw [hq]; exact this
        cases r1 with
        | Err e => qsimp at h; simp at h; subst h; cases hr
        | Ok v1 =>
          obtain ⟨o, n, q2⟩ := v1
          qsimp at h
          obtain ⟨hql, ho', hn, hon, hq2⟩ := rd_str_ok hr1
          have hs : some s ∈ opts := by rw [← ho]; exact List.getElem_mem hio
          have hlen32 := hs32 s hs
          rw [readU32_of_drop hBq, toUInt32_toNat_of_lt hlen32] at hn
          have hBo : (b.val.map toU8).drop o.val =
              utf8 s ++ ((opts.drop (i.val + 1)).flatMap optKeyBytes ++ Q) := by
            have := drop_add_of hBq
            rw [ho']; simpa [le32_length] using this
          have hkb : vbytes b o.val n.val = utf8 s := by rw [hn]; exact vbytes_of_drop hBo
          have hB2 : (b.val.map toU8).drop q2.val = (opts.drop (i.val + 1)).flatMap optKeyBytes ++ Q := by
            have := drop_add_of hBo
            rw [hq2, hn]; exact this
          obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
          have hseen := key_seen_loop_ok b keys o n (fun x hx => (hI.good x hx).1) hon 0#usize b1 hb1
          have h0 : (0#usize : Std.Usize).val = 0 := rfl
          rw [h0, List.drop_zero] at hseen
          obtain ⟨keys1, hk1, h⟩ := bind_eq_ok.mp h
          obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
          have e1 := add_ok hi1
          have hI1 : KeysInv b opts keys1.val i1.val := by
            split at hk1
            · rename_i hb
              obtain rfl := ok_inj hk1
              obtain ⟨x, hx, hxe⟩ := hseen.mp hb
              refine ⟨fun x hx => ?_, hI.dist, fun j hj s' hs' => ?_, by have := hI.len; scalar_tac⟩
              · obtain ⟨h1, h2, h3⟩ := hI.good x hx; exact ⟨h1, by scalar_tac, h3⟩
              · rcases Nat.lt_or_ge j i.val with hj' | hj'
                · exact hI.cover j hj' s' hs'
                · have : j = i.val := by scalar_tac
                  subst this; rw [List.getElem?_eq_getElem hio, ho] at hs'
                  simp only [Option.some.injEq] at hs'; subst hs'
                  exact ⟨x, hx, by rw [hxe, hkb]⟩
            · rename_i hb
              obtain ⟨i2, hi2, hk1⟩ := bind_eq_ok.mp hk1
              have e2 : i2.val = i.val := by
                simp only [lift, Result.ok.injEq] at hi2; subst hi2
                rw [UScalar.cast_val_eq]; simp; scalar_tac
              have hkv := push_ok hk1
              have hnew : InR b (o, n, i2) ∧ i2.val < i1.val ∧
                  ∃ s', opts[i2.val]? = some (some s') ∧ kb b (o, n, i2) = utf8 s' :=
                ⟨hon, by rw [e2, e1]; simp, s, by rw [e2, List.getElem?_eq_getElem hio, ho], hkb⟩
              refine ⟨fun x hx => ?_, ?_, fun j hj s' hs' => ?_, ?_⟩
              · rw [hkv] at hx
                rcases List.mem_append.mp hx with hx | hx
                · obtain ⟨h1, h2, h3⟩ := hI.good x hx; exact ⟨h1, by scalar_tac, h3⟩
                · rw [List.mem_singleton] at hx; subst hx; exact hnew
              · rw [hkv, List.pairwise_append]
                refine ⟨hI.dist, by simp, fun x hx y hy => ?_⟩
                rw [List.mem_singleton] at hy; subst hy
                intro he
                exact hb (hseen.mpr ⟨x, hx, by rw [he]; rfl⟩)
              · rw [hkv]
                rcases Nat.lt_or_ge j i.val with hj' | hj'
                · obtain ⟨x, hx, hxe⟩ := hI.cover j hj' s' hs'
                  exact ⟨x, List.mem_append_left _ hx, hxe⟩
                · have : j = i.val := by scalar_tac
                  subst this; rw [List.getElem?_eq_getElem hio, ho] at hs'
                  simp only [Option.some.injEq] at hs'; subst hs'
                  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hkb⟩
              · rw [hkv]; have := hI.len; simp; scalar_tac
          refine ih keys1 q2 i1 r h keys' p' hr hI1 (by scalar_tac) ?_
          rw [e1]; exact hB2
  · obtain rfl := ok_inj h
    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rename_i hge
    have hio : i.val = opts.length := by scalar_tac
    rw [hio] at hI hB
    simp at hB
    exact ⟨hI, hB⟩

/-! #### `push_keys` -/

/-- The bytes of a `str` value with UTF-8 bytes `X`. -/
def strB (X : List UInt8) : List UInt8 := TAG_STR :: (le32 X.length.toUInt32 ++ X)

theorem strB_utf8 (s : String) : strB (utf8 s) = litBytes (.str s) := rfl

/-- What `push_keys` has written after `j` keys: the address `v[i]` and the operand index
    `v1[i]` of key `i`, whose `str` value is in `lits` at the offset of the address. -/
def PK (b : alloc.vec.Vec Std.U8) (keys : List Key) (lits : alloc.vec.Vec Std.U8)
    (v v1 : alloc.vec.Vec Std.U32) (j : Nat) : Prop :=
  v.val.length = j ∧ v1.val.length = j ∧ ∀ i (hi : i < j) (hk : i < keys.length),
    v1.val[i]? = some keys[i].2.2 ∧ ∃ P R a, lits.val.map toU8 = P ++ (strB (kb b keys[i]) ++ R) ∧
      v.val[i]? = some a ∧ toU32 a = litAddr ((P.length % 2^30).toUInt32)

theorem mask30 (n : Std.Usize) {i4 : Std.Usize} (h : i4 = n &&& 1073741823#usize) :
    i4.val = n.val % 2^30 := by
  rw [h, UScalar.val_and, show (1073741823#usize : Std.Usize).val = 2^30 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem mask32 (n : Std.Usize) {i4 : Std.Usize} (h : i4 = n &&& 4294967295#usize) :
    i4.val = n.val % 2^32 := by
  rw [h, UScalar.val_and, show (4294967295#usize : Std.Usize).val = 2^32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem toU32_eq_toUInt32 {x : Std.U32} {n : Nat} (h : x.val = n % 2^32) : toU32 x = n.toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [toU32_toNat, h, Nat.toUInt32, UInt32.toNat_ofNat']

theorem push_keys_loop_ok (b : alloc.vec.Vec Std.U8) (keys : alloc.vec.Vec Key)
    (hk : ∀ x ∈ keys.val, InR b x) : ∀ lits v v1 j r,
    decode.push_keys_loop b keys lits v v1 j = ok r → j.val ≤ keys.val.length →
    PK b keys.val lits v v1 j.val →
    PK b keys.val r.1 r.2.1 r.2.2 keys.val.length ∧ ∃ xs, r.1.val = lits.val ++ xs := by
  refine decode.push_keys_loop.fixpoint_induct b keys
    (fun f => ∀ lits v v1 j r, f lits v v1 j = ok r → j.val ≤ keys.val.length →
      PK b keys.val lits v v1 j.val →
      PK b keys.val r.1 r.2.1 r.2.2 keys.val.length ∧ ∃ xs, r.1.val = lits.val ++ xs)
    (adm4 _) ?_
  intro f ih lits v v1 j r h hj hP
  dsimp only at h
  split at h
  · rename_i hlt
    have hj' : j.val < keys.val.length := by scalar_tac
    obtain ⟨x, hx, h⟩ := bind_eq_ok.mp h
    have hx' := idx_ok hx
    rw [List.getElem?_eq_getElem hj', Option.some.injEq] at hx'
    have hin : InR b x := hk x (by rw [← hx']; exact List.getElem_mem hj')
    obtain ⟨o, len, i1⟩ := x
    simp only [uncurry_apply_pair] at h
    simp only [InR] at hin
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
    simp only [lift, bind_ok] at h
    obtain ⟨lits1, hl1, h⟩ := bind_eq_ok.mp h
    obtain ⟨lits2, hl2, h⟩ := bind_eq_ok.mp h
    obtain ⟨lits3, hl3, h⟩ := bind_eq_ok.mp h
    obtain ⟨v2, hv2, h⟩ := bind_eq_ok.mp h
    obtain ⟨v3, hv3, h⟩ := bind_eq_ok.mp h
    obtain ⟨j1, hj1, h⟩ := bind_eq_ok.mp h
    have e1 := push_ok hl1
    obtain ⟨xs, e2, hxs⟩ := push_u32_ok hl2
    have e3 := push_bytes_ok hin hl3
    have ev2 := push_ok hv2
    have ev3 := push_ok hv3
    have ej : j1.val = j.val + 1 := add_ok hj1
    -- the bytes appended to the literal arena
    have hkb : kb b (o, len, i1) = ((b.val.drop o.val).take len.val).map toU8 := rfl
    have hkl : (kb b (o, len, i1)).length = len.val := vbytes_len hin
    have h7 : toU32 (UScalar.cast .U32 (len &&& 4294967295#usize)) = len.val.toUInt32 := by
      apply toU32_eq_toUInt32
      rw [UScalar.cast_val_eq, mask32 len rfl]; simp
    have hbytes : lits3.val.map toU8 = lits.val.map toU8 ++ strB (kb b (o, len, i1)) := by
      rw [e3, e2, e1, strB, hkl, hkb]
      simp only [List.map_append, List.map_cons, hxs, h7, toU8_TAG_STR,
        List.append_assoc, List.cons_append, List.nil_append]
    have haddr : toU32 (i2 ||| UScalar.cast .U32 (alloc.vec.Vec.len lits &&& 1073741823#usize)) =
        litAddr (((lits.val.map toU8).length % 2^30).toUInt32) := by
      rw [toU32_or_lits (seg_lits_ok hi2)]
      congr 1
      apply toU32_eq_toUInt32
      rw [UScalar.cast_val_eq, mask30 _ rfl]
      simp only [alloc.vec.Vec.len_val, List.length_map]
      simp only [UScalarTy.numBits]
    obtain ⟨hvl, hv1l, hPi⟩ := hP
    have hP3 : PK b keys.val lits3 v2 v3 j1.val := by
      refine ⟨by rw [ev2, ej]; simp [hvl], by rw [ev3, ej]; simp [hv1l], fun i hi hik => ?_⟩
      rcases Nat.lt_or_ge i j.val with hij | hij
      · obtain ⟨h1, P, R, a, hPR, ha, haa⟩ := hPi i hij hik
        refine ⟨by rw [ev3, List.getElem?_append_left (by omega)]; exact h1,
          P, R ++ strB (kb b (o, len, i1)), a, ?_, by rw [ev2, List.getElem?_append_left (by omega)]; exact ha, haa⟩
        rw [hbytes, hPR]; simp
      · have hij' : i = j.val := by rw [ej] at hi; omega
        subst hij'
        have hxk : keys.val[j.val] = (o, len, i1) := hx'
        refine ⟨?_, lits.val.map toU8, [], _, ?_, ?_, haddr⟩
        · rw [ev3, List.getElem?_append_right (by omega), hv1l, hxk]; simp
        · rw [hbytes, hxk]; simp
        · rw [ev2, List.getElem?_append_right (by omega), hvl]; simp
    obtain ⟨hr1, xs', hr2⟩ := ih lits3 v2 v3 j1 r h (by rw [ej]; omega) hP3
    refine ⟨hr1, [mem.TAG_STR] ++ xs ++ ((b.val.drop o.val).take len.val) ++ xs', ?_⟩
    rw [hr2, e3, e2, e1]; simp
  · obtain rfl := ok_inj h
    rename_i hge
    have : j.val = keys.val.length := by scalar_tac
    rw [this] at hP
    exact ⟨hP, [], by simp⟩

/-! #### Key addresses -/

theorem toBytes_toList (v : alloc.vec.Vec Std.U8) : (toBytes v).data.toList = v.val.map toU8 := by
  simp [toBytes]

/-! #### `rd_mkrec` -/

theorem pairwise_sortedBy : ∀ {l : List String}, l.Pairwise (· < ·) → l.SortedBy id
  | [], _ => List.SortedBy.nil
  | _ :: _, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    exact List.sortedBy_cons (pairwise_sortedBy h2) (fun y hy => h1 y hy)

/-- A kept key `s` at position `j` of `keepFirst [] ks`. -/
theorem kept {ks : List String} {j : Nat} {s : String} (h : (keepFirst [] ks)[j]? = some (some s)) :
    j < ks.length ∧ ks[j]! = s ∧ ∀ j' < j, ks[j']! ≠ s := by
  obtain ⟨h1, _, h3⟩ := keepFirst_some [] ks j s h
  have hj : j < ks.length := (List.getElem?_eq_some_iff.mp h1).1
  refine ⟨hj, by rw [getElem!_def, h1], fun j' hj' he => h3 j' hj' ?_⟩
  rw [List.getElem?_eq_getElem (by omega)]
  rw [getElem!_pos ks j' (by omega)] at he
  rw [he]

/-- The decoded `MkRec` of `.mkRecord ks`. The operands of `mkrec_` at `pos` are those `optStrs`
    writes for `keepFirst [] ks` (`le32` count, then a flag and a `str` per optional key).
    When `rd_mkrec` succeeds, it appends to the literal arena, and in every literal segment
    `li` that extends the result and has at most `SEG_MAX` bytes, the `MkRec` satisfies
    `MkRecW ks`. -/
theorem rd_mkrec_ok {b : alloc.vec.Vec Std.U8} {pos : Std.Usize} {lits lits' : alloc.vec.Vec Std.U8}
    {mk : prog.MkRec} {p : Std.Usize} (ks : List String) (Q : List UInt8)
    (hb : (b.val.map toU8).drop pos.val =
      le32 ks.length.toUInt32 ++ ((keepFirst [] ks).flatMap optKeyBytes ++ Q))
    (hks : ks.length < 2^32) (hs32 : ∀ s ∈ ks, (utf8 s).length < 2^32)
    (h : decode.rd_mkrec b pos lits = ok (.Ok (mk, p), lits')) :
    (∃ xs, lits'.val = lits.val ++ xs) ∧ (b.val.map toU8).drop p.val = Q ∧
      ∀ li : alloc.vec.Vec Std.U8, lits'.val <+: li.val → li.length ≤ 2^30 → MkRecW ks mk li := by
  set opts := keepFirst [] ks with hopts
  have hol : opts.length = ks.length := length_keepFirst [] ks
  unfold decode.rd_mkrec at h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok.mp h
  cases r0 with
  | Err e => qsimp at h; simp at h
  | Ok v0 =>
  obtain ⟨k, p0⟩ := v0
  qsimp at h
  obtain ⟨_, hk, hp0⟩ := rd_count_ok hr0
  rw [readU32_of_drop hb, toUInt32_toNat_of_lt hks] at hk
  obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
  cases r1 with
  | Err e => qsimp at h; simp at h
  | Ok v1 =>
  obtain ⟨keys, p1⟩ := v1
  qsimp at h
  obtain ⟨keys1, hks1, h⟩ := bind_eq_ok.mp h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨mr, lits1⟩, hpk, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  -- `rd_keys`
  have hB0 : (b.val.map toU8).drop p0.val = (opts.drop (0#usize : Std.Usize).val).flatMap optKeyBytes ++ Q := by
    have := drop_add_of hb
    rw [hp0]; simpa [le32_length] using this
  have hs32' : ∀ s, some s ∈ opts → (utf8 s).length < 2^32 := by
    intro s hs
    obtain ⟨j, hj, hjs⟩ := List.getElem_of_mem hs
    exact hs32 s (List.mem_of_getElem? (keepFirst_some [] ks j s (by rw [List.getElem?_eq_getElem hj, hjs])).1)
  have hI0 : KeysInv b opts (alloc.vec.Vec.new Key).val (0#usize : Std.Usize).val :=
    ⟨by simp, by simp, fun j hj => by simp at hj, by simp⟩
  obtain ⟨hI, hQ⟩ := rd_keys_loop_ok b k opts Q (by rw [hk, hol]) (by rw [hk]; exact hks) hs32'
    _ _ _ _ hr1 keys p1 rfl hI0 (by simp) hB0
  rw [hol] at hI
  -- `sort_keys`
  have hin : ∀ x ∈ keys.val, InR b x := fun x hx => (hI.good x hx).1
  have h1p : (keys.val.take (1#usize : Std.Usize).val).Pairwise (fun x y => kb b x < kb b y) := by
    rw [show (1#usize : Std.Usize).val = 1 from rfl]
    rcases keys.val with _ | ⟨x, t⟩
    · simp
    · simp
  obtain ⟨hperm, hsorted⟩ := sort_keys_loop_ok b keys 1#usize keys1 hks1 hin hI.dist h1p
  have hin1 : ∀ x ∈ keys1.val, InR b x := fun x hx => hin x (hperm.mem_iff.mp hx)
  -- `push_keys`
  unfold decode.push_keys at hpk
  obtain ⟨⟨lits2, v, w⟩, hpl, hpk⟩ := bind_eq_ok.mp hpk
  simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at hpk
  obtain ⟨rfl, rfl⟩ := hpk
  obtain ⟨hPKall, xs, hxs⟩ := push_keys_loop_ok b keys1 hin1 _ _ _ _ _ hpl (by simp)
    ⟨by simp, by simp, fun i hi => by simp at hi⟩
  have hPKc := hPKall
  obtain ⟨hvl, hwl, hPK⟩ := hPKc
  refine ⟨⟨xs, hxs⟩, hQ, fun li hli hlen => ⟨?_, fun st rq wk => ?_⟩⟩
  · simp only [UScalar.cast_val_eq, UScalarTy.numBits]; rw [hk]; omega
  -- the key facts of every pushed key
  have hgood : ∀ x ∈ keys1.val, x.2.2.val < ks.length ∧
      kb b x = utf8 ks[x.2.2.val]! ∧ ∀ j' < x.2.2.val, ks[j']! ≠ ks[x.2.2.val]! := by
    intro x hx
    obtain ⟨_, _, s, hs, hkb⟩ := hI.good x (hperm.mem_iff.mp hx)
    obtain ⟨h1, h2, h3⟩ := kept hs
    rw [h2]; exact ⟨h1, hkb, h3⟩
  have hwval : w.val = keys1.val.map (fun x => x.2.2) := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < keys1.val.length
    · rw [(hPK i hi hi).1, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
    · rw [List.getElem?_eq_none (by simp at hwl; omega),
        List.getElem?_eq_none (by simp; omega)]
  have hm : (Mem.ofVecs st rq li wk).li.data.toList = li.val.map toU8 := toBytes_toList li
  obtain ⟨more, hmore⟩ := hli
  have hkl : keys1.val.length ≤ ks.length := by
    rw [hperm.length_eq]; exact hI.len
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show w.val.length = v.val.length
    rw [hvl, hwl]
  · intro i hi
    simp only [hwval, List.getElem_map]
    simp only [hwval, List.length_map] at hi
    exact (hgood _ (List.getElem_mem hi)).1
  · intro i hi hi'
    simp only [hwval, List.length_map] at hi'
    simp only [hwval, List.getElem_map]
    obtain ⟨_, P, R, a, hPR, ha, haa⟩ := hPK i hi' hi'
    have hva : v.val[i] = a := by
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at ha; exact ha
    rw [hva, haa]
    obtain ⟨_, hkb, _⟩ := hgood _ (List.getElem_mem hi')
    rw [hkb, strB_utf8] at hPR
    have hli' : li.val.map toU8 = P ++ (litBytes (.str ks[keys1.val[i].2.2.val]!) ++ (R ++ more.map toU8)) := by
      rw [← hmore, List.map_append, hPR]; simp
    have hsz : P.length + (litBytes (.str ks[keys1.val[i].2.2.val]!)).length ≤ 2^30 := by
      have := congrArg List.length hli'
      simp only [List.length_map, List.length_append] at this
      have : li.length = li.val.length := rfl
      omega
    have hP : P.length % 2^30 = P.length := by
      have : 0 < (litBytes (.str ks[keys1.val[i].2.2.val]!)).length := by simp [litBytes]
      apply Nat.mod_eq_of_lt; omega
    rw [hP]
    exact ocorr_lit (by rw [hm, hli']) hsz
  · intro i hi j hj
    simp only [hwval, List.getElem_map] at hj ⊢
    simp only [hwval, List.length_map] at hi
    exact (hgood _ (List.getElem_mem hi)).2.2 j hj
  · intro j hj
    obtain ⟨j0, _, hj0⟩ := keepFirst_cover ks j hj
    obtain ⟨x, hx, hxe⟩ := hI.cover j0 (by rw [← hol]; exact (List.getElem?_eq_some_iff.mp hj0).1)
      ks[j] hj0
    obtain ⟨i, hi, hix⟩ := List.getElem_of_mem (hperm.mem_iff.mpr hx)
    refine ⟨i, by simp [hwval]; exact hi, ?_⟩
    simp only [hwval, List.getElem_map, hix]
    obtain ⟨_, hkb, _⟩ := hgood x (hperm.mem_iff.mpr hx)
    rw [getElem!_pos ks j hj]
    exact utf8_inj (hkb.symm.trans hxe)
  · simp only [mkKeys, hwval, List.map_map]
    apply pairwise_sortedBy
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hsorted
    intro x y hx hy hxy
    obtain ⟨_, hkx, _⟩ := hgood x hx
    obtain ⟨_, hky, _⟩ := hgood y hy
    simp only [Function.comp]
    rw [utf8_lt_iff, ← hkx, ← hky]; exact hxy
  · show v.val.length < 2^32
    rw [hvl]; omega

/-! ### Termination of `rd_mkrec`

`rd_mkrec_ok` is stated on a successful run. The specs below show that `rd_mkrec` returns
(`ok`, possibly with a decode error), provided the literal arena has room for the keys. -/

@[step]
theorem rd_byte_term (b : alloc.vec.Vec Std.U8) (pos : Std.Usize) :
    decode.rd_byte b pos ⦃ r => ∀ t q, r = .Ok (t, q) → q.val ≤ b.length ⦄ := by
  unfold decode.rd_byte
  step*

@[step]
theorem rd_word_term (b : alloc.vec.Vec Std.U8) (pos : Std.Usize) :
    decode.rd_word b pos ⦃ r => ∀ w q, r = .Ok (w, q) → q.val ≤ b.length ⦄ := by
  unfold decode.rd_word
  step*

@[step]
theorem rd_str_term (b : alloc.vec.Vec Std.U8) (pos : Std.Usize) :
    decode.rd_str b pos ⦃ _ => True ⦄ := by
  unfold decode.rd_str
  obtain ⟨r, hr, hpost⟩ := of_spec (rd_word_term b pos)
  rw [hr]
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok v =>
    obtain ⟨n, o⟩ := v
    have := hpost n o rfl
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair]
    step*

@[step]
theorem rd_count_term (b : alloc.vec.Vec Std.U8) (pos : Std.Usize) :
    decode.rd_count b pos ⦃ r => ∀ n q, r = .Ok (n, q) → n.val ≤ b.length ⦄ := by
  unfold decode.rd_count
  obtain ⟨r, hr, hpost⟩ := of_spec (rd_word_term b pos)
  rw [hr]
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok v =>
    obtain ⟨n, o⟩ := v
    have := hpost n o rfl
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair]
    step*

@[step]
theorem key_eq_term (b : alloc.vec.Vec Std.U8) (o1 o2 n : Std.Usize) :
    decode.key_eq b o1 o2 n ⦃ _ => True ⦄ := by
  unfold decode.key_eq
  step*
  obtain ⟨y, hy, _⟩ := of_spec (key_eq_loop_spec b o1 o2 n 0#usize (by scalar_tac)
    (by scalar_tac) (by simp))
  rw [hy]; simp

@[step]
theorem key_lt_term (b : alloc.vec.Vec Std.U8) (o1 n1 o2 n2 : Std.Usize) :
    decode.key_lt b o1 n1 o2 n2 ⦃ _ => True ⦄ := by
  unfold decode.key_lt
  step*
  split
  · simp only [bind_ok]
    obtain ⟨y, hy, _⟩ := of_spec (key_lt_loop_spec b o1 n1 o2 n2 n1 0#usize (by scalar_tac)
        (by scalar_tac) (by scalar_tac) (by simp)); rw [hy]; simp
  · simp only [bind_ok]
    obtain ⟨y, hy, _⟩ := of_spec (key_lt_loop_spec b o1 n1 o2 n2 n2 0#usize (by scalar_tac)
        (by scalar_tac) (by scalar_tac) (by simp)); rw [hy]; simp

theorem add1_ex (j : Std.Usize) (h : j.val < Usize.max) : ∃ j1, j + 1#usize = ok j1 ∧ j1.val = j.val + 1 := by
  obtain ⟨y, hy, hy'⟩ := of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
  exact ⟨y, hy, by simpa using hy'⟩

theorem push_ex {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.length < Usize.max) :
    ∃ v', v.push x = ok v' ∧ v'.val = v.val ++ [x] :=
  of_spec (alloc.vec.Vec.push_spec v x h)

theorem key_seen_loop_term (b : alloc.vec.Vec Std.U8) (keys : alloc.vec.Vec Key) (o n : Std.Usize) :
    ∀ j, decode.key_seen_loop b keys o n j ⦃ _ => True ⦄ := by
  intro j
  rw [decode.key_seen_loop.eq_1]
  split
  · rename_i hj
    have hj' : j.val < keys.val.length := by scalar_tac
    rw [idx_some (List.getElem?_eq_getElem hj'), bind_ok]
    obtain ⟨o2, n2, i2⟩ := keys.val[j.val]
    simp only [uncurry_apply_pair]
    obtain ⟨j1, hj1, _⟩ := add1_ex j (by have := keys.property; scalar_tac)
    split
    · obtain ⟨b1, hb1, _⟩ := of_spec (key_eq_term b o2 o n)
      rw [hb1, bind_ok]
      split
      · simp
      · rw [hj1, bind_ok]; exact key_seen_loop_term b keys o n j1
    · rw [hj1, bind_ok]; exact key_seen_loop_term b keys o n j1
  · simp
termination_by j => keys.val.length - j.val
decreasing_by all_goals scalar_tac

/-- Unfold the `?` operator in the goal. -/
macro "qgoal" : tactic => `(tactic| simp only [bind_ok,
  core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame.from, uncurry_apply_pair])

theorem rd_keys_loop_term (b : alloc.vec.Vec Std.U8) (k : Std.Usize) : ∀ keys p i,
    keys.val.length ≤ i.val → i.val ≤ k.val →
    decode.rd_keys_loop b k keys p i ⦃ r => ∀ keys' p', r = .Ok (keys', p') →
      keys'.val.length ≤ k.val ⦄ := by
  intro keys p i hk hi
  rw [decode.rd_keys_loop.eq_1]
  split
  · rename_i hik
    obtain ⟨j1, hj1, hj1'⟩ := add1_ex i (by scalar_tac)
    obtain ⟨r0, hr0, _⟩ := of_spec (rd_byte_term b p)
    rw [hr0, bind_ok]
    cases r0 with
    | Err e => qgoal; simp
    | Ok v =>
      obtain ⟨fl, q⟩ := v
      qgoal
      split
      · rw [hj1, bind_ok]
        exact rd_keys_loop_term b k keys q j1 (by omega) (by scalar_tac)
      · split
        · obtain ⟨r1, hr1, _⟩ := of_spec (rd_str_term b q)
          rw [hr1, bind_ok]
          cases r1 with
          | Err e => qgoal; simp
          | Ok v1 =>
            obtain ⟨o, n, q2⟩ := v1
            qgoal
            obtain ⟨b1, hb1, _⟩ := of_spec (key_seen_loop_term b keys o n 0#usize)
            rw [show decode.key_seen b keys o n = decode.key_seen_loop b keys o n 0#usize from rfl,
              hb1, bind_ok]
            split
            · rw [bind_ok, hj1, bind_ok]
              exact rd_keys_loop_term b k keys q2 j1 (by omega) (by scalar_tac)
            · simp only [lift, bind_ok]
              obtain ⟨keys1, hk1, hk1'⟩ := push_ex keys (o, n, UScalar.cast .U32 i)
                (by show keys.val.length < Usize.max; scalar_tac)
              rw [hk1, bind_ok, hj1, bind_ok]
              exact rd_keys_loop_term b k keys1 q2 j1 (by rw [hk1']; simp; omega) (by scalar_tac)
        · simp
  · simp only [WP.spec_ok]
    rintro keys' p' h
    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    omega
termination_by keys p i => k.val - i.val
decreasing_by all_goals scalar_tac

theorem sub1_ex (j : Std.Usize) (h : 0 < j.val) : ∃ j1, j - 1#usize = ok j1 ∧ j1.val = j.val - 1 := by
  obtain ⟨y, hy, hy'⟩ := of_spec (Usize.sub_spec (x := j) (y := 1#usize) (by scalar_tac))
  exact ⟨y, hy, by simp at hy'; exact hy'.1⟩

theorem insert_key_loop_term (b : alloc.vec.Vec Std.U8) : ∀ keys i, i.val < keys.val.length →
    decode.insert_key_loop b keys i ⦃ r => r.val.length = keys.val.length ⦄ := by
  intro keys i hi
  rw [decode.insert_key_loop.eq_1]
  split
  · rename_i hpos
    obtain ⟨i1, hi1, hi1'⟩ := sub1_ex i (by scalar_tac)
    rw [idx_some (List.getElem?_eq_getElem hi), bind_ok, hi1, bind_ok,
      idx_some (List.getElem?_eq_getElem (show i1.val < keys.val.length by omega)), bind_ok]
    obtain ⟨o1, n1, j1⟩ := keys.val[i.val]
    obtain ⟨o2, n2, j2⟩ := keys.val[i1.val]
    simp only [uncurry_apply_pair]
    obtain ⟨b1, hb1, _⟩ := of_spec (key_lt_term b o1 n1 o2 n2)
    rw [hb1, bind_ok]
    split
    · rw [idx_mut_of hi, bind_ok]
      simp only [uncurry_apply_pair]
      rw [idx_mut_of (by simp; omega), bind_ok]
      simp only [uncurry_apply_pair]
      apply WP.spec_mono (insert_key_loop_term b _ i1 (by simp; omega))
      intro r hr; rw [hr]; simp
    · simp
  · simp
termination_by keys i => i.val
decreasing_by scalar_tac

theorem sort_keys_loop_term (b : alloc.vec.Vec Std.U8) : ∀ keys j,
    decode.sort_keys_loop b keys j ⦃ r => r.val.length = keys.val.length ⦄ := by
  intro keys j
  rw [decode.sort_keys_loop.eq_1]
  split
  · rename_i hj
    have hj' : j.val < keys.val.length := by scalar_tac
    obtain ⟨k1, hk1, hk1'⟩ := of_spec (insert_key_loop_term b keys j hj')
    rw [show decode.insert_key b keys j = decode.insert_key_loop b keys j from rfl, hk1, bind_ok]
    obtain ⟨j1, hj1, hj1'⟩ := add1_ex j (by have := keys.property; scalar_tac)
    rw [hj1, bind_ok]
    apply WP.spec_mono (sort_keys_loop_term b k1 j1)
    intro r hr; rw [hr, hk1']
  · simp
termination_by keys j => keys.val.length - j.val
decreasing_by all_goals scalar_tac

theorem push_bytes_term (dst src : alloc.vec.Vec Std.U8) (o n : Std.Usize)
    (h : dst.val.length + src.val.length ≤ Usize.max) :
    decode.push_bytes dst src o n ⦃ r => r.val.length ≤ dst.val.length + src.val.length ⦄ := by
  unfold decode.push_bytes
  dsimp only
  split
  · simp
  · rename_i ho
    obtain ⟨i2, hi2, hi2'⟩ := of_spec (Usize.sub_spec (x := alloc.vec.Vec.len src) (y := o)
      (by scalar_tac))
    rw [hi2, bind_ok]
    split
    · simp
    · rename_i hn
      obtain ⟨i3, hi3, hi3'⟩ := of_spec (Usize.add_spec (x := o) (y := n) (by scalar_tac))
      rw [hi3, bind_ok]
      obtain ⟨sl, hsl, hsl', hsl''⟩ := of_spec (alloc.vec.Vec.index_Range_spec src
        { start := o, «end» := i3 } (by simp; scalar_tac) (by simp; scalar_tac))
      rw [hsl, bind_ok]
      apply WP.spec_mono (extend_from_slice_spec dst sl (by
        simp only [alloc.vec.Vec.length] at hsl'' ⊢; scalar_tac))
      intro r hr; rw [hr]; simp only [List.length_append]
      have : sl.val.length = sl.length := rfl
      scalar_tac

theorem push_keys_loop_term (b : alloc.vec.Vec Std.U8) (keys : alloc.vec.Vec Key) :
    ∀ lits v v1 j, j.val ≤ keys.val.length → v.val.length = j.val → v1.val.length = j.val →
    lits.val.length + (keys.val.length - j.val) * (5 + b.val.length) ≤ Usize.max →
    decode.push_keys_loop b keys lits v v1 j ⦃ _ => True ⦄ := by
  intro lits v v1 j hj hv hv1 hl
  rw [decode.push_keys_loop.eq_1]
  split
  · rename_i hlt
    have hj' : j.val < keys.val.length := by scalar_tac
    have hc : (keys.val.length - j.val) * (5 + b.val.length) =
        (keys.val.length - (j.val + 1)) * (5 + b.val.length) + (5 + b.val.length) := by
      rw [show keys.val.length - j.val = (keys.val.length - (j.val + 1)) + 1 by omega, Nat.succ_mul]
    rw [idx_some (List.getElem?_eq_getElem hj'), bind_ok]
    obtain ⟨o, len, i1⟩ := keys.val[j.val]
    simp only [uncurry_apply_pair]
    obtain ⟨i2, hi2, _⟩ := of_spec seg_lits_spec
    rw [hi2, bind_ok]
    simp only [lift, bind_ok]
    obtain ⟨l1, hl1, hl1'⟩ := push_ex lits mem.TAG_STR (by show lits.val.length < Usize.max; omega)
    rw [hl1, bind_ok]
    obtain ⟨l2, hl2, xs, hl2', hxs⟩ := of_spec (push_u32_spec l1 (UScalar.cast .U32
      (len &&& 4294967295#usize)) (by show l1.val.length + 4 ≤ Usize.max; rw [hl1']; simp; omega))
    have hxl : xs.length = 4 := by have := congrArg List.length hxs; simpa [le32] using this
    rw [hl2, bind_ok]
    obtain ⟨l3, hl3, hl3'⟩ := of_spec (push_bytes_term l2 b o len
      (by rw [hl2', hl1']; simp; omega))
    rw [hl3, bind_ok]
    obtain ⟨v2, hv2, hv2'⟩ := push_ex v (i2 ||| UScalar.cast .U32 (alloc.vec.Vec.len lits &&&
      1073741823#usize)) (by show v.val.length < Usize.max; have := keys.property; scalar_tac)
    obtain ⟨v3, hv3, hv3'⟩ := push_ex v1 i1 (by show v1.val.length < Usize.max; have := keys.property; scalar_tac)
    obtain ⟨j1, hj1, hj1'⟩ := add1_ex j (by have := keys.property; scalar_tac)
    rw [hv2, bind_ok, hv3, bind_ok, hj1, bind_ok]
    apply push_keys_loop_term b keys l3 v2 v3 j1 (by omega) (by rw [hv2']; simp; omega)
      (by rw [hv3']; simp; omega)
    have : l3.val.length ≤ lits.val.length + 5 + b.val.length := by
      rw [hl2', hl1'] at hl3'; simp at hl3'; omega
    rw [hj1']
    omega
  · simp
termination_by lits v v1 j => keys.val.length - j.val
decreasing_by scalar_tac

/-- `rd_mkrec` returns (`ok`) when the literal arena has room for every key the operands can
    hold: `b.length` keys of at most `5 + b.length` bytes each. -/
theorem rd_mkrec_term (b : alloc.vec.Vec Std.U8) (pos : Std.Usize) (lits : alloc.vec.Vec Std.U8)
    (h : lits.val.length + b.val.length * (5 + b.val.length) ≤ Usize.max) :
    decode.rd_mkrec b pos lits ⦃ _ => True ⦄ := by
  unfold decode.rd_mkrec
  obtain ⟨r0, hr0, hp0⟩ := of_spec (rd_count_term b pos)
  rw [hr0, bind_ok]
  cases r0 with
  | Err e => qgoal; simp
  | Ok v0 =>
    obtain ⟨k, p0⟩ := v0
    have hk := hp0 k p0 rfl
    qgoal
    obtain ⟨r1, hr1, hp1⟩ := of_spec (rd_keys_loop_term b k (alloc.vec.Vec.new Key) p0
      0#usize (by simp) (by simp))
    rw [show decode.rd_keys b p0 k = decode.rd_keys_loop b k (alloc.vec.Vec.new Key) p0 0#usize
      from rfl, hr1, bind_ok]
    cases r1 with
    | Err e => qgoal; simp
    | Ok v1 =>
      obtain ⟨keys, p1⟩ := v1
      have hkl := hp1 keys p1 rfl
      qgoal
      obtain ⟨keys1, hks1, hks1'⟩ := of_spec (sort_keys_loop_term b keys 1#usize)
      rw [show decode.sort_keys b keys = decode.sort_keys_loop b keys 1#usize from rfl, hks1,
        bind_ok]
      simp only [lift, bind_ok]
      unfold decode.push_keys
      have hm : keys1.val.length * (5 + b.val.length) ≤ b.val.length * (5 + b.val.length) :=
        Nat.mul_le_mul_right _ (by rw [hks1']; have : b.length = b.val.length := rfl; omega)
      obtain ⟨r2, hr2, _⟩ := of_spec (push_keys_loop_term b keys1 lits
        (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new Std.U32) 0#usize (by simp) (by simp)
        (by simp) (by simp; omega))
      rw [hr2, bind_ok]
      obtain ⟨l, x, y⟩ := r2
      simp

/-- `rd_mkrec_ok` with termination, in the `⦃ ⦄` form: on the operands of `.mkRecord ks`,
    `rd_mkrec` returns, and if it returns a `MkRec`, that `MkRec` satisfies `MkRecW ks` in
    every literal segment of at most `SEG_MAX` bytes that extends the arena it returns. -/
theorem rd_mkrec_spec {b : alloc.vec.Vec Std.U8} {pos : Std.Usize} {lits : alloc.vec.Vec Std.U8}
    (ks : List String) (Q : List UInt8)
    (hb : (b.val.map toU8).drop pos.val =
      le32 ks.length.toUInt32 ++ ((keepFirst [] ks).flatMap optKeyBytes ++ Q))
    (hks : ks.length < 2^32) (hs32 : ∀ s ∈ ks, (utf8 s).length < 2^32)
    (hroom : lits.val.length + b.val.length * (5 + b.val.length) ≤ Usize.max) :
    decode.rd_mkrec b pos lits ⦃ x => ∀ mk p, x.1 = .Ok (mk, p) →
      (∃ xs, x.2.val = lits.val ++ xs) ∧ (b.val.map toU8).drop p.val = Q ∧
      ∀ li : alloc.vec.Vec Std.U8, x.2.val <+: li.val → li.length ≤ 2^30 → MkRecW ks mk li ⦄ := by
  obtain ⟨⟨r, lits'⟩, hx, _⟩ := of_spec (rd_mkrec_term b pos lits hroom)
  rw [hx]
  simp only [WP.spec_ok]
  intro mk p hr
  subst hr
  exact rd_mkrec_ok ks Q hb hks hs32 hx

/-! ### Termination of `scan_lits` -/

@[step]
theorem lit_end_term (lits : alloc.vec.Vec Std.U8) (o : Std.Usize) (ho : o.val < lits.length) :
    decode.lit_end lits o ⦃ r => ∀ e, r = .Ok e → o.val < e.val ∧ e.val ≤ lits.length ⦄ := by
  unfold decode.lit_end
  step*
  all_goals try
    intro e he
    simp only [core.result.Result.Ok.injEq] at he
    subst he
    constructor <;> scalar_tac
  all_goals
    split <;> simp only [bind_ok] <;> step*

theorem no_tags_term (n : Std.Usize) : decode.no_tags n ⦃ r => r.val.length = n.val ⦄ := by
  unfold decode.no_tags
  apply WP.spec_mono (alloc.vec.from_elem_spec core.clone.CloneU8 decode.NO_TAG n rfl)
  exact fun _ h => h.2

theorem scan_lits_loop_term (lits : alloc.vec.Vec Std.U8) : ∀ tags o,
    tags.val.length = lits.val.length → o.val ≤ lits.val.length →
    decode.scan_lits_loop lits tags o ⦃ _ => True ⦄ := by
  intro tags o ht ho
  rw [decode.scan_lits_loop.eq_1]
  dsimp only
  split
  · rename_i hlt
    have hol : o.val < lits.length := by scalar_tac
    obtain ⟨r, hr, hp⟩ := of_spec (lit_end_term lits o hol)
    rw [hr, bind_ok]
    cases r with
    | Err e => qgoal; simp
    | Ok e =>
      obtain ⟨h1, h2⟩ := hp e rfl
      qgoal
      rw [idx_some (List.getElem?_eq_getElem (show o.val < lits.val.length by scalar_tac)),
        bind_ok, idx_mut_of (show o.val < tags.val.length by scalar_tac), bind_ok]
      simp only [uncurry_apply_pair]
      exact scan_lits_loop_term lits _ e (by simp [ht]) (by scalar_tac)
  · simp
termination_by tags o => lits.val.length - o.val
decreasing_by scalar_tac

/-- `scan_lits` returns. -/
theorem scan_lits_term (lits : alloc.vec.Vec Std.U8) : decode.scan_lits lits ⦃ _ => True ⦄ := by
  unfold decode.scan_lits
  dsimp only
  obtain ⟨t, ht, hl⟩ := of_spec (no_tags_term (alloc.vec.Vec.len lits))
  rw [ht, bind_ok]
  exact scan_lits_loop_term lits t 0#usize (by rw [hl]; simp) (by simp)

/-- `scan_lits` returns, and on success its tags are those of `scan_lits_tag`. -/
theorem scan_lits_spec (lits : alloc.vec.Vec Std.U8) :
    decode.scan_lits lits ⦃ r => ∀ tags, r = .Ok tags → tags.length = lits.length ∧
      ∀ (o : Nat) t, tags.val[o]? = some t → t ≠ decode.NO_TAG →
        lits.val[o]? = some t ∧ (t = mem.TAG_STR ∨ t = mem.TAG_UID ∨ t = mem.TAG_IP) ∧
          LitOK lits o ⦄ := by
  obtain ⟨r, hr, _⟩ := of_spec (scan_lits_term lits)
  rw [hr]
  simp only [WP.spec_ok]
  intro tags ht
  subst ht
  exact ⟨(scan_lits_ok hr).1, fun o t h1 h2 => scan_lits_tag hr h1 h2⟩

theorem rd_ref_term (b : alloc.vec.Vec Std.U8) (pos : Std.Usize) (tags : alloc.vec.Vec Std.U8) :
    decode.rd_ref b pos tags ⦃ _ => True ⦄ := by
  unfold decode.rd_ref
  obtain ⟨r0, hr0, _⟩ := of_spec (rd_byte_term b pos)
  rw [hr0, bind_ok]
  cases r0 with
  | Err e => qgoal; simp
  | Ok v =>
    obtain ⟨t, p⟩ := v
    qgoal
    obtain ⟨r1, hr1, _⟩ := of_spec (rd_word_term b p)
    rw [hr1, bind_ok]
    cases r1 with
    | Err e => qgoal; simp
    | Ok v1 =>
      obtain ⟨off, p1⟩ := v1
      qgoal
      simp only [lift, bind_ok]
      split
      · simp
      · split
        · simp
        · rename_i hlt
          rw [idx_some (List.getElem?_eq_getElem (show (UScalar.cast .Usize off).val <
            tags.val.length by scalar_tac)), bind_ok]
          split
          · simp
          · obtain ⟨i2, hi2, _⟩ := of_spec seg_lits_spec
            rw [hi2, bind_ok]; simp

/-- `rd_ref` returns, and on success it is `rd_ref_ok`. -/
theorem rd_ref_spec (b : alloc.vec.Vec Std.U8) (pos : Std.Usize) (tags : alloc.vec.Vec Std.U8) :
    decode.rd_ref b pos tags ⦃ r => ∀ op p, r = .Ok (op, p) →
      ∃ t off p1 a, decode.rd_byte b pos = ok (.Ok (t, p1)) ∧
        decode.rd_word b p1 = ok (.Ok (off, p)) ∧ op = .PushRef t a ∧
        toU32 a = litAddr (toU32 off) ∧ t ≠ decode.NO_TAG ∧ tags.val[off.val]? = some t ⦄ := by
  obtain ⟨r, hr, _⟩ := of_spec (rd_ref_term b pos tags)
  rw [hr]
  simp only [WP.spec_ok]
  intro op p h
  subst h
  exact rd_ref_ok hr

end CedarxProofs.DecodeLits
