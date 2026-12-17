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

import CommonProofs.Basic
import Batteries.Data.String.Lemmas
import Std.Data.String.ToNat
import Cedar.Spec.Ext.Util

/-!
# UTF-8 bytes and the string functions of the extension parsers

`RStr v s` says the bytes of the vector `v` are the UTF-8 encoding of `s`, `enc s.toList`; `bs s`
is the bytes of a slice. The parsers of
`Cedar/Spec/Ext` work on characters, the kernel's (`kernel/src/ext/util.rs`) on bytes. A
character below 128 is encoded as the one byte of its code, every other character as bytes of
at least 128 (`utf8EncodeChar_ascii`, `utf8EncodeChar_high`). So splitting the bytes at an
ASCII byte splits the characters at that character (`splitOnP_enc`), and a byte string is a
string of ASCII digits exactly when the characters are (`enc_digits`, `enc_digit_bytes`).

The Lean functions are first stated on character lists (`toNat?'_eq`, `toInt?'_eq`, through
`natL` and `intL`); the kernel functions are then related to those (`to_nat_rel`,
`to_int_rel`). The parsers take the pieces between separators as subslices: `find_split` and
`find_pieces` give the pieces of `List.splitOnP` from the index `find` returns. The kernel's `to_nat` saturates at `natSat` (`10^17`,
`NAT_SAT` of `util.rs:85`), so `to_nat_rel` gives `min n natSat` for Lean's `n`.
-/

open Aeneas Aeneas.Std Result

namespace CommonProofs

/-! ### Encoding -/

/-- The UTF-8 bytes of a list of characters. -/
def enc (cs : List Char) : List UInt8 := cs.flatMap String.utf8EncodeChar

@[simp] theorem enc_nil : enc [] = [] := rfl
@[simp] theorem enc_cons (c : Char) (cs : List Char) :
    enc (c :: cs) = String.utf8EncodeChar c ++ enc cs := by simp [enc]
@[simp] theorem enc_append (cs ds : List Char) : enc (cs ++ ds) = enc cs ++ enc ds := by
  simp [enc]

theorem toUTF8_toList (s : String) : s.toUTF8.data.toList = enc s.toList := by
  rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList]; simp [List.utf8Encode, enc]

theorem rstr_iff (v : alloc.vec.Vec Std.U8) (s : String) : RStr v s ↔ v.val.map toU8 = enc s.toList := by
  rw [RStr, toUTF8_toList]

theorem enc_inj {cs ds : List Char} (h : enc cs = enc ds) : cs = ds := by
  have hc := List.utf8Decode?_utf8Encode (l := cs)
  have hd := List.utf8Decode?_utf8Encode (l := ds)
  have : cs.utf8Encode = ds.utf8Encode := by
    simp only [List.utf8Encode]; rw [show cs.flatMap _ = ds.flatMap _ from h]
  rw [this, hd] at hc
  simpa using hc.symm

theorem enc_eq_nil {cs : List Char} : enc cs = [] ↔ cs = [] := by
  cases cs with
  | nil => simp
  | cons c cs => simp [String.utf8EncodeChar_ne_nil]

theorem utf8EncodeChar_ascii {c : Char} (h : c.toNat < 128) :
    String.utf8EncodeChar c = [c.toNat.toUInt8] := by
  have h' : c.val ≤ 127 := by
    rw [UInt32.le_iff_toNat_le]; exact Nat.lt_succ_iff.1 h
  rw [String.utf8EncodeChar_eq_singleton (Char.utf8Size_eq_one_iff.2 h')]
  rfl

theorem or80_ge (x : UInt8) : 128 ≤ (x ||| 0x80).toNat := by
  rw [UInt8.toNat_or]; exact Nat.le_trans (by decide) (Nat.right_le_or)

theorem orC0_ge (x : UInt8) : 128 ≤ (x ||| 0xc0).toNat := by
  rw [UInt8.toNat_or]; exact Nat.le_trans (by decide) (Nat.right_le_or)

theorem orE0_ge (x : UInt8) : 128 ≤ (x ||| 0xe0).toNat := by
  rw [UInt8.toNat_or]; exact Nat.le_trans (by decide) (Nat.right_le_or)

theorem orF0_ge (x : UInt8) : 128 ≤ (x ||| 0xf0).toNat := by
  rw [UInt8.toNat_or]; exact Nat.le_trans (by decide) (Nat.right_le_or)

theorem utf8EncodeChar_high {c : Char} (h : 128 ≤ c.toNat) :
    ∀ b ∈ String.utf8EncodeChar c, 128 ≤ b.toNat := by
  have h1 : c.utf8Size ≠ 1 := by
    rw [Ne, Char.utf8Size_eq_one_iff, UInt32.le_iff_toNat_le]
    change 128 ≤ c.val.toNat at h
    have : (127 : UInt32).toNat = 127 := rfl
    omega
  rcases c.utf8Size_eq with e | e | e | e
  · exact absurd e h1
  · rw [String.utf8EncodeChar_eq_cons_cons e]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl) <;> first | exact orC0_ge _ | exact or80_ge _
  · rw [String.utf8EncodeChar_eq_cons_cons_cons e]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl) <;> first | exact orE0_ge _ | exact or80_ge _
  · rw [String.utf8EncodeChar_eq_cons_cons_cons_cons e]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl | rfl) <;> first | exact orF0_ge _ | exact or80_ge _

/-- The encoding of a character, when it contains an ASCII byte `a`, is `[a]`, and the
character's code is `a`. -/
theorem utf8EncodeChar_mem_ascii {c : Char} {a : UInt8} (ha : a.toNat < 128)
    (h : a ∈ String.utf8EncodeChar c) : String.utf8EncodeChar c = [a] ∧ c.toNat = a.toNat := by
  rcases Nat.lt_or_ge c.toNat 128 with hc | hc
  · rw [utf8EncodeChar_ascii hc] at h ⊢
    simp only [List.mem_singleton] at h; subst h
    refine ⟨rfl, ?_⟩
    simp [Nat.toUInt8]; omega
  · have := utf8EncodeChar_high hc a h; omega

/-! ### Splitting -/

theorem splitOnP_append_nosep {α} (p : α → Bool) (u r : List α) (hu : ∀ x ∈ u, p x = false) :
    List.splitOnP p (u ++ r) = (List.splitOnP p r).modifyHead (u ++ ·) := by
  induction u with
  | nil => simp only [List.nil_append]; cases List.splitOnP p r <;> rfl
  | cons x u ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hu
    rw [List.cons_append, List.splitOnP_cons_eq_ite_modifyHead, ite_eq_right (by simp [hu.1]), ih hu.2]
    cases List.splitOnP p r <;> simp

/-- Splitting the encoding at the bytes `pb` accepts is encoding the pieces of the characters
split at the characters `pc` accepts, when a separator character is encoded as one separator
byte and no byte of another character is a separator. -/
theorem splitOnP_enc (pc : Char → Bool) (pb : UInt8 → Bool)
    (hsep : ∀ c, pc c = true → ∃ b, String.utf8EncodeChar c = [b] ∧ pb b = true)
    (hno : ∀ c, pc c = false → ∀ b ∈ String.utf8EncodeChar c, pb b = false) :
    ∀ cs : List Char, List.splitOnP pb (enc cs) = (List.splitOnP pc cs).map enc := by
  intro cs
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [enc_cons, List.splitOnP_cons_eq_ite_modifyHead]
    cases hc : pc c
    · rw [splitOnP_append_nosep pb _ _ (hno c hc), ih, ite_eq_right (by simp)]
      cases List.splitOnP pc cs <;> simp
    · obtain ⟨b, hb, hpb⟩ := hsep c hc
      rw [hb, List.singleton_append, List.splitOnP_cons_eq_ite_modifyHead, ite_eq_left hpb, ih]
      simp

/-- `splitOnP_enc` for one ASCII separator. -/
theorem splitOnP_enc_ascii (sep : Char) (a : UInt8) (ha : a.toNat < 128) (hs : sep.toNat = a.toNat)
    (cs : List Char) :
    List.splitOnP (· == a) (enc cs) = (List.splitOnP (fun c => decide (c = sep)) cs).map enc := by
  apply splitOnP_enc
  · intro c hc
    simp only [decide_eq_true_eq] at hc; subst hc
    refine ⟨a, ?_, by simp⟩
    rw [utf8EncodeChar_ascii (by omega)]
    congr 1; apply UInt8.toNat_inj.1; simp [Nat.toUInt8]; omega
  · intro c hc b hb
    simp only [decide_eq_false_iff_not] at hc
    simp only [beq_eq_false_iff_ne, ne_eq]
    rintro rfl
    have := (utf8EncodeChar_mem_ascii ha hb).2
    exact hc (Char.ext (by
      apply UInt32.toNat_inj.1
      change c.toNat = sep.toNat; omega))

/-! ### The kernel's separator searches -/

/-- The bytes of a slice, as `RStr` sees them. -/
abbrev bs (v : Slice Std.U8) : List UInt8 := v.val.map toU8

theorem bs_length (v : Slice Std.U8) : (bs v).length = v.val.length := by simp [bs]

/-- The bytes of a subslice `&s[a..b]`. -/
theorem bs_sub {s t : Slice Std.U8} {a b : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
      { start := a, «end» := b } = ok t) :
    a.val ≤ b.val ∧ b.val ≤ s.val.length ∧ bs t = ((bs s).take b.val).drop a.val := by
  obtain ⟨h1, h2, h3⟩ := ssub_eq_ok h
  exact ⟨h1, h2, by simp [bs, h3, List.map_drop, List.map_take]⟩

/-- The subslice `&b[o..q]` an entry point takes. -/
theorem bs_entry {b s : Slice Std.U8} {o q : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
      { start := o, «end» := q } = ok s) :
    bs s = (b.val.slice o.val q.val).map toU8 := by
  obtain ⟨-, -, h3⟩ := ssub_eq_ok h
  simp [bs, h3, List.slice, List.drop_take, List.map_take, List.map_drop]

/-- The bytes of `b[o..q]` are those of `str`: the hypothesis of the entry points. -/
theorem entry_rel {b s : Slice Std.U8} {o q : Usize} {str : String}
    (hs : (b.val.slice o.val q.val).map toU8 = str.toUTF8.data.toList)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
      { start := o, «end» := q } = ok s) :
    bs s = enc str.toList := by
  rw [bs_entry h, hs, toUTF8_toList]

/-- A vector holding the bytes of `str`, passed whole as `(&v, 0, v.len())`: the hypothesis of
the entry points. -/
theorem rstr_entry {v : alloc.vec.Vec Std.U8} {str : String} (h : RStr v str) :
    ((alloc.vec.Vec.deref v).val.slice (0#usize).val (alloc.vec.Vec.len v).val).map toU8 =
      str.toUTF8.data.toList := by
  rw [← h]
  rw [alloc.vec.Vec.deref, Slice.from_val]
  simp [List.slice, alloc.vec.Vec.len]

/-- `j` is the first index at or after `i` whose byte `p` accepts, or the length of `l`. -/
def Found (p : UInt8 → Bool) (l : List UInt8) (i j : Nat) : Prop :=
  i ≤ j ∧ j ≤ l.length ∧ (∀ k (hk : k < l.length), i ≤ k → k < j → p l[k] = false) ∧
    (∀ hj : j < l.length, p l[j] = true)

/-- The piece of `splitOnP p` that starts at `i` ends at the index `Found` gives. -/
theorem splitOnP_found {p : UInt8 → Bool} {l : List UInt8} {i j : Nat} (h : Found p l i j) :
    List.splitOnP p (l.drop i) = (l.take j).drop i ::
      (if j < l.length then List.splitOnP p (l.drop (j + 1)) else []) := by
  obtain ⟨hij, hjl, hno, hyes⟩ := h
  have e : l.drop i = (l.take j).drop i ++ l.drop j := by
    conv => lhs; rw [← List.take_append_drop j l]
    rw [List.drop_append_of_le_length (by simp; omega)]
  rw [e, splitOnP_append_nosep]
  · split
    · rename_i hj
      rw [List.drop_eq_getElem_cons hj, List.splitOnP_cons_eq_ite_modifyHead, ite_eq_left (hyes hj)]
      simp
    · rename_i hj
      have : l.drop j = [] := List.drop_eq_nil_of_le (by omega)
      rw [this]
      simp
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    simp only [List.getElem_drop, List.getElem_take]
    simp only [List.length_drop, List.length_take] at hk
    exact hno _ _ (by omega) (by omega)

theorem toU8_beq (x c : Std.U8) : (toU8 x == toU8 c) = decide (x = c) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact ⟨fun e => toU8_inj e, fun e => by rw [e]⟩

theorem find_loop_ok (s : Slice Std.U8) (c : Std.U8) (i : Nat) :
    ∀ (j r : Usize), i ≤ j.val → j.val ≤ s.val.length →
      (∀ k (hk : k < (bs s).length), i ≤ k → k < j.val → ((bs s)[k] == toU8 c) = false) →
      cedar_common_kernel.ext.util.find_loop s c j = ok r →
      Found (· == toU8 c) (bs s) i r.val := by
  intro j r hij hjl hno h
  induction hm : s.val.length - j.val generalizing j with
  | zero =>
    rw [cedar_common_kernel.ext.util.find_loop.eq_1] at h
    split at h
    · rename_i hlt; rw [susize_lt_len] at hlt; omega
    · simp only [Result.ok.injEq] at h; subst h
      exact ⟨hij, by simp [bs]; omega, hno, fun hj => by simp [bs] at hj; omega⟩
  | succ m ih =>
    rw [cedar_common_kernel.ext.util.find_loop.eq_1] at h
    split at h
    · rename_i hlt; rw [susize_lt_len] at hlt
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨hix, rfl⟩ := sindex_eq_ok hx
      split at h1
      · rename_i heq
        simp only [Result.ok.injEq] at h1; subst h1
        refine ⟨hij, by simp [bs]; omega, hno, fun hj => ?_⟩
        simp [bs, heq]
      · rename_i hne
        obtain ⟨j1, hj1, h2⟩ := bind_eq_ok h1
        have e1 := add1_eq_ok hj1
        refine ih j1 (by omega) (by omega) (fun k hk h1 h2 => ?_) h2 (by omega)
        rcases Nat.lt_or_ge k j.val with h3 | h3
        · exact hno k hk h1 h3
        · have : k = j.val := by omega
          subst this
          simp [bs, toU8_beq, hne]
    · rename_i hlt; rw [susize_lt_len] at hlt; omega

/-- The kernel's `find` (`util.rs`). -/
theorem find_ok {s : Slice Std.U8} {i : Usize} {c : Std.U8} {j : Usize} (hi : i.val ≤ s.val.length)
    (h : cedar_common_kernel.ext.util.find s i c = ok j) : Found (· == toU8 c) (bs s) i.val j.val :=
  find_loop_ok s c i.val i j (Nat.le_refl _) hi (fun _ _ h1 h2 => absurd h2 (by omega)) h

/-- `splitOnP_found` for `find`, with the bounds. -/
theorem find_split {s : Slice Std.U8} {i : Usize} {c : Std.U8} {j : Usize} (hi : i.val ≤ s.val.length)
    (h : cedar_common_kernel.ext.util.find s i c = ok j) :
    i.val ≤ j.val ∧ j.val ≤ s.val.length ∧
    List.splitOnP (· == toU8 c) ((bs s).drop i.val) = ((bs s).take j.val).drop i.val ::
      (if j.val < s.val.length then List.splitOnP (· == toU8 c) ((bs s).drop (j.val + 1)) else []) := by
  have hf := find_ok hi h
  refine ⟨hf.1, by have := hf.2.1; simpa [bs] using this, ?_⟩
  rw [splitOnP_found hf, bs_length]

/-- `find_split` from the start of the slice. -/
theorem find_split0 {s : Slice Std.U8} {c : Std.U8} {j : Usize}
    (h : cedar_common_kernel.ext.util.find s 0#usize c = ok j) :
    j.val ≤ s.val.length ∧
    List.splitOnP (· == toU8 c) (bs s) = (bs s).take j.val ::
      (if j.val < s.val.length then List.splitOnP (· == toU8 c) ((bs s).drop (j.val + 1)) else []) := by
  obtain ⟨-, h1, h2⟩ := find_split (by simp) h
  simpa using And.intro h1 h2

/-- The first piece of `cs` split at the ASCII character `sep`, from `find` at 0, and what the
other pieces encode to. -/
theorem find_pieces {s : Slice Std.U8} {cs : List Char} (hs : bs s = enc cs) {c : Std.U8}
    (sep : Char) (hc : (toU8 c).toNat < 128) (hsep : sep.toNat = (toU8 c).toNat) {j : Usize}
    (hj : cedar_common_kernel.ext.util.find s 0#usize c = ok j) :
    j.val ≤ s.val.length ∧ ∃ x rest, List.splitOnP (fun y => decide (y = sep)) cs = x :: rest ∧
      (bs s).take j.val = enc x ∧
      rest.map enc = (if j.val < s.val.length
        then List.splitOnP (· == toU8 c) ((bs s).drop (j.val + 1)) else []) := by
  obtain ⟨hjl, ej⟩ := find_split0 hj
  have ep := splitOnP_enc_ascii sep (toU8 c) hc hsep cs
  rw [← hs, ej] at ep
  refine ⟨hjl, ?_⟩
  obtain ⟨x, rest, hL⟩ := List.exists_cons_of_ne_nil (List.splitOnP_ne_nil (fun y => decide (y = sep)) cs)
  rw [hL, List.map_cons, List.cons.injEq] at ep
  exact ⟨x, rest, hL, ep.1, ep.2.symm⟩

/-- The next piece, from `find` at `i`, of pieces that encode to the split of `(bs s).drop i`. -/
theorem find_pieces_from {s : Slice Std.U8} {c : Std.U8} {i j : Usize} {rest : List (List Char)}
    (hi : i.val ≤ s.val.length) (hj : cedar_common_kernel.ext.util.find s i c = ok j)
    (hr : rest.map enc = List.splitOnP (· == toU8 c) ((bs s).drop i.val)) :
    i.val ≤ j.val ∧ j.val ≤ s.val.length ∧ ∃ x rest', rest = x :: rest' ∧
      ((bs s).take j.val).drop i.val = enc x ∧
      rest'.map enc = (if j.val < s.val.length
        then List.splitOnP (· == toU8 c) ((bs s).drop (j.val + 1)) else []) := by
  obtain ⟨h1, h2, ej⟩ := find_split hi hj
  rw [ej] at hr
  refine ⟨h1, h2, ?_⟩
  match rest, hr with
  | x :: rest', hr =>
    rw [List.map_cons, List.cons.injEq] at hr
    exact ⟨x, rest', rfl, hr.1.symm, hr.2⟩

/-! ### Digits -/

theorem isDigit_iff (c : Char) : c.isDigit = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  unfold Char.isDigit
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  rw [UInt32.le_iff_toNat_le, UInt32.le_iff_toNat_le]; rfl

/-- `toNat?` and `toNat?'` on a character list: the value of the digits, when the list is a
nonempty list of ASCII digits. -/
def natL (cs : List Char) : Option Nat :=
  if cs ≠ [] ∧ ∀ c ∈ cs, c.isDigit = true then some (Nat.ofDigitChars 10 cs 0) else none

theorem toNat?_of_no_us (s : String) (h : '_' ∉ s.toList) : s.toNat? = natL s.toList := by
  unfold natL
  split
  · rename_i hd
    have hne : s ≠ "" := fun e => hd.1 (String.toList_eq_nil_iff.2 e)
    rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit hne hd.2),
      List.filter_eq_self.2 (fun c hc => by
        have : c ≠ '_' := fun e => h (e ▸ hc)
        simpa using this)]
  · rename_i hd
    apply String.toNat?_eq_none
    cases hn : s.isNat
    · rfl
    · exfalso; apply hd
      obtain ⟨hne, hall, -⟩ := String.isNat_iff.1 hn
      refine ⟨fun e => hne (String.toList_eq_nil_iff.1 e), fun c hc => ?_⟩
      rcases hall c hc with h1 | h1
      · exact h1
      · exact absurd (h1 ▸ hc) h

theorem natL_us {cs : List Char} (h : '_' ∈ cs) : natL cs = none := by
  unfold natL
  split
  · rename_i hd; have := hd.2 _ h; simp at this
  · rfl

theorem toNat?'_eq (s : String) : Cedar.Spec.Ext.toNat?' s = natL s.toList := by
  unfold Cedar.Spec.Ext.toNat?'
  rw [String.contains_char_eq]
  by_cases h : '_' ∈ s.toList
  · simp [h, natL_us h]
  · simp [h, toNat?_of_no_us s h]

/-- `toInt?'` on a character list: a leading `-` negates. -/
def intL (cs : List Char) : Option Int :=
  if cs.head? = some '-' then (natL cs.tail).map (fun n => -(n : Int))
  else (natL cs).map Int.ofNat

theorem toInt?'_eq (s : String) : Cedar.Spec.Ext.toInt?' s = intL s.toList := by
  unfold Cedar.Spec.Ext.toInt?' intL
  rw [String.contains_char_eq]
  by_cases hu : '_' ∈ s.toList
  · simp only [hu, decide_true, ite_true]
    cases hl : s.toList with
    | nil => simp [hl] at hu
    | cons c t =>
      rw [hl] at hu
      by_cases hc : c = '-'
      · subst hc
        have : '_' ∈ t := by simpa using hu
        simp [natL_us this]
      · simp [hc, natL_us hu]
  · simp only [hu, decide_false, Bool.false_eq_true, ite_false]
    change s.toSlice.toInt? = _
    unfold String.Slice.toInt?
    split
    · rename_i rest hr
      have e := String.Slice.eq_append_of_dropPrefix?_char_eq_some hr
      rw [String.copy_toSlice] at e
      have hl : s.toList = '-' :: rest.copy.toList := by rw [e]; simp
      rw [hl] at hu ⊢
      have hu' : '_' ∉ rest.copy.toList := fun h => hu (List.mem_cons_of_mem _ h)
      rw [← String.Slice.toNat?_copy, toNat?_of_no_us _ hu']
      simp only [List.head?_cons, List.tail_cons, ite_true]
      cases natL rest.copy.toList <;> simp [Int.negOfNat_eq, Int.ofNat_eq_natCast]
    · rename_i hr
      have hs := (String.Slice.dropPrefix?_eq_none_iff).1 hr
      rw [String.Slice.startsWith_char_eq_head?, String.copy_toSlice] at hs
      have hh : ¬ s.toList.head? = some '-' := by simpa using hs
      simp [hh, toNat?_of_no_us s hu]

/-- The encoding of digits is their codes. -/
theorem enc_digits {cs : List Char} (h : ∀ c ∈ cs, c.isDigit = true) :
    enc cs = cs.map (fun c => c.toNat.toUInt8) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have := (isDigit_iff c).1 h.1
    rw [enc_cons, utf8EncodeChar_ascii (by omega), ih h.2]; rfl

/-- A byte of the encoding is an ASCII digit only if its character is. -/
theorem enc_digit_bytes {cs : List Char} (h : ∀ b ∈ enc cs, 48 ≤ b.toNat ∧ b.toNat ≤ 57) :
    ∀ c ∈ cs, c.isDigit = true := by
  intro c hc
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (String.utf8EncodeChar_ne_nil (c := c))
  have hb' : b ∈ enc cs := List.mem_flatMap.2 ⟨c, hc, hb⟩
  have := h b hb'
  rw [isDigit_iff, (utf8EncodeChar_mem_ascii (by omega) hb).2]
  exact this

/-! ### The kernel's `to_nat`, `to_int` and `starts_with` -/

theorem toU8_toNat (x : Std.U8) : (toU8 x).toNat = x.val := rfl

theorem uadd_ok {ty} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y; rw [h] at this; exact this.2.1

theorem umul_ok {ty} {x y z : UScalar ty} (h : x * y = ok z) : z.val = x.val * y.val := by
  have := UScalar.mul_equiv x y; simp only [HMul.hMul] at h; rw [h] at this; exact this.2.1

theorem usub_ok {ty} {x y z : UScalar ty} (h : x - y = ok z) : z.val + y.val = x.val := by
  have := UScalar.sub_equiv x y; rw [h] at this; exact this.2.1.symm

theorem isub_ok {ty} {x y z : IScalar ty} (h : x - y = ok z) : z.val = x.val - y.val := by
  have := IScalar.sub_equiv x y; rw [h] at this; exact this.2.1

/-- `NAT_SAT` (`util.rs:85`). -/
abbrev natSat : Nat := 100000000000000000

theorem NAT_SAT_val : cedar_common_kernel.ext.util.NAT_SAT.val = natSat := by
  unfold cedar_common_kernel.ext.util.NAT_SAT; rfl

/-- One digit of the kernel's `to_nat`, saturated at `natSat`. -/
def satStep (a d : Nat) : Nat := min (10 * a + d) natSat

theorem nat_step_ok {acc : Std.U64} {d : Std.U8} {n : Std.U64}
    (h : cedar_common_kernel.ext.util.nat_step acc d = ok n) : n.val = satStep acc.val d.val := by
  unfold cedar_common_kernel.ext.util.nat_step at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
  obtain ⟨m, hm, h3⟩ := bind_eq_ok h2
  simp only [lift, Result.ok.injEq] at hi1; subst hi1
  have e := umul_ok hi
  have e1 := uadd_ok hm
  rw [UScalar.cast_val_eq] at e1
  have hd : d.val < 2 ^ UScalarTy.U64.numBits := by
    have := d.hBounds; simp at this ⊢; omega
  rw [Nat.mod_eq_of_lt hd] at e1
  unfold satStep
  split at h3
  · rename_i hlt; rw [UScalar.lt_equiv, NAT_SAT_val] at hlt
    simp only [Result.ok.injEq] at h3; subst h3
    simp at e; omega
  · rename_i hlt; rw [UScalar.lt_equiv, NAT_SAT_val] at hlt
    simp only [Result.ok.injEq] at h3; subst h3
    rw [NAT_SAT_val]; simp at e; omega

/-- The bytes are ASCII digits. -/
def allDigB (l : List UInt8) : Prop := ∀ x ∈ l, 48 ≤ x.toNat ∧ x.toNat ≤ 57

instance (l : List UInt8) : Decidable (allDigB l) := by unfold allDigB; infer_instance

theorem to_nat_loop_ok (s : Slice Std.U8) :
    ∀ (acc : Std.U64) (i : Usize) (o : Option Std.U64),
      cedar_common_kernel.ext.util.to_nat_loop s acc i = ok o →
      o.map (·.val) = if allDigB ((bs s).drop i.val)
        then some (((bs s).drop i.val).foldl (fun a x => satStep a (x.toNat - 48)) acc.val)
        else none := by
  intro acc i o h
  induction hm : s.val.length - i.val generalizing acc i with
  | zero =>
    rw [cedar_common_kernel.ext.util.to_nat_loop.eq_1] at h
    split at h
    · rename_i hlt; rw [susize_lt_len] at hlt; omega
    · rename_i hlt; rw [susize_lt_len] at hlt
      simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      simp [allDigB]
  | succ m ih =>
    rw [cedar_common_kernel.ext.util.to_nat_loop.eq_1] at h
    split at h
    · rename_i hlt; rw [susize_lt_len] at hlt
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨hix, rfl⟩ := sindex_eq_ok hx
      have hd : (bs s).drop i.val = toU8 s.val[i.val] :: (bs s).drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
      rw [hd]
      split at h1
      · rename_i hc; rw [UScalar.lt_equiv] at hc
        simp only [Result.ok.injEq] at h1; subst h1
        rw [ite_eq_right]; · rfl
        intro hall; have := (hall _ List.mem_cons_self).1
        rw [toU8_toNat] at this; simp at hc; omega
      · rename_i hc; rw [UScalar.lt_equiv] at hc
        split at h1
        · rename_i hc'; rw [gt_iff_lt, UScalar.lt_equiv] at hc'
          simp only [Result.ok.injEq] at h1; subst h1
          rw [ite_eq_right]; · rfl
          intro hall; have := (hall _ List.mem_cons_self).2
          rw [toU8_toNat] at this; simp at hc'; omega
        · rename_i hc'; rw [gt_iff_lt, UScalar.lt_equiv] at hc'
          obtain ⟨d, hd2, h2⟩ := bind_eq_ok h1
          obtain ⟨acc1, ha1, h3⟩ := bind_eq_ok h2
          obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
          have ed := usub_ok hd2
          have ea := nat_step_ok ha1
          have e3 := add1_eq_ok hi3
          rw [ih acc1 i3 h4 (by omega), e3, ea]
          simp only [List.foldl_cons, toU8_toNat]
          simp at hc hc' ed
          have hdv : d.val = s.val[i.val].val - 48 := by omega
          rw [hdv]
          by_cases hall : allDigB ((bs s).drop (i.val + 1))
          · rw [ite_eq_left hall, ite_eq_left]
            intro y hy
            rcases List.mem_cons.1 hy with rfl | hy
            · rw [toU8_toNat]; omega
            · exact hall y hy
          · rw [ite_eq_right hall, ite_eq_right]
            intro h'; exact hall (fun y hy => h' y (List.mem_cons_of_mem _ hy))
    · rename_i hlt; rw [susize_lt_len] at hlt; omega

theorem foldl_sat (cs : List Char) (h : ∀ c ∈ cs, c.isDigit = true) : ∀ a,
    cs.foldl (fun a c => satStep a ((c.toNat.toUInt8).toNat - 48)) (min a natSat) =
      min (cs.foldl (fun a c => 10 * a + (c.toNat - '0'.toNat)) a) natSat := by
  induction cs with
  | nil => intro a; rfl
  | cons c cs ih =>
    intro a
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have hc := (isDigit_iff c).1 h.1
    have e : (c.toNat.toUInt8).toNat = c.toNat := by simp [Nat.toUInt8]; omega
    simp only [List.foldl_cons]
    rw [← ih h.2, e]
    congr 1
    unfold satStep
    have : '0'.toNat = 48 := rfl
    omega

theorem digits_allDigB {cs : List Char} (h : ∀ c ∈ cs, c.isDigit = true) : allDigB (enc cs) := by
  rw [enc_digits h]
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  have := (isDigit_iff c).1 (h c hc)
  simp [Nat.toUInt8]; omega

/-- The kernel's `to_nat` is `toNat?'` saturated at `natSat`. -/
theorem to_nat_rel {s : Slice Std.U8} {cs : List Char} (hs : bs s = enc cs)
    {o : Option Std.U64} (h : cedar_common_kernel.ext.util.to_nat s = ok o) :
    o.map (·.val) = (natL cs).map (min · natSat) := by
  unfold cedar_common_kernel.ext.util.to_nat at h
  dsimp only at h
  split at h
  · rename_i h0
    simp only [Result.ok.injEq] at h; subst h
    have : s.val = [] := by
      have := congrArg UScalar.val h0; simpa using this
    have hc : cs = [] := enc_eq_nil.1 (by rw [← hs]; simp [bs, this])
    subst hc; simp [natL]
  · rename_i h0
    have hne : cs ≠ [] := by
      rintro rfl
      apply h0; apply UScalar.eq_of_val_eq
      have : s.val.length = 0 := by simpa [bs] using congrArg List.length hs
      simpa using this
    rw [to_nat_loop_ok s _ _ o h, show (0#usize).val = 0 from rfl, List.drop_zero]
    unfold natL
    by_cases hd : ∀ c ∈ cs, c.isDigit = true
    · rw [hs, ite_eq_left (digits_allDigB hd), ite_eq_left ⟨hne, hd⟩, enc_digits hd]
      simp only [Option.map_some, Option.some.injEq]
      rw [List.foldl_map, Nat.ofDigitChars_eq_foldl]
      exact foldl_sat cs hd 0
    · have hb : ¬ allDigB (bs s) := fun hb => hd (enc_digit_bytes (hs ▸ hb))
      have hc : ¬ (cs ≠ [] ∧ ∀ c ∈ cs, c.isDigit = true) := fun h => hd h.2
      rw [ite_eq_right hb, ite_eq_right hc]; rfl

theorem starts_with_ok {s : Slice Std.U8} {c : Std.U8} {r : Bool}
    (h : cedar_common_kernel.ext.util.starts_with s c = ok r) : r = ((bs s).head? == some (toU8 c)) := by
  unfold cedar_common_kernel.ext.util.starts_with at h
  dsimp only at h
  split at h
  · rename_i hl
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hi, rfl⟩ := sindex_eq_ok hx
    simp only [Result.ok.injEq] at h1; subst h1
    obtain ⟨y, l, hy⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hi)
    simp only [hy, bs, List.map_cons, List.head?_cons]
    cases hc : decide (y = c) <;> simp_all [toU8_inj.eq_iff]
  · rename_i hl
    simp only [Result.ok.injEq] at h; subst h
    rcases hs0 : s.val with _ | ⟨y, l⟩
    · simp [bs, hs0]
    · exfalso; apply hl; rw [gt_iff_lt, UScalar.lt_equiv]; simp [hs0]

/-- The encoding starts with the ASCII byte `a` exactly when the characters start with the
character of code `a`. -/
theorem enc_head {cs : List Char} {sep : Char} {a : UInt8} (ha : a.toNat < 128)
    (hs : sep.toNat = a.toNat) : (enc cs).head? = some a ↔ cs.head? = some sep := by
  cases cs with
  | nil => simp
  | cons c cs =>
    simp only [enc_cons, List.head?_cons, Option.some.injEq]
    rcases Nat.lt_or_ge c.toNat 128 with hc | hc
    · rw [utf8EncodeChar_ascii hc]
      simp only [List.cons_append, List.head?_cons, Option.some.injEq]
      constructor
      · intro e
        apply Char.ext; apply UInt32.toNat_inj.1
        change c.toNat = sep.toNat
        have := congrArg UInt8.toNat e
        simp [Nat.toUInt8] at this; omega
      · rintro rfl
        apply UInt8.toNat_inj.1; simp [Nat.toUInt8]; omega
    · obtain ⟨b, l, hb⟩ := List.exists_cons_of_ne_nil (String.utf8EncodeChar_ne_nil (c := c))
      have := utf8EncodeChar_high hc b (by rw [hb]; exact List.mem_cons_self)
      rw [hb]
      simp only [List.cons_append, List.head?_cons, Option.some.injEq]
      constructor
      · rintro rfl; omega
      · rintro rfl; omega

theorem toU8_45 : toU8 45#u8 = 45 := rfl

/-- The kernel's `to_int` is `toInt?'` with the sign apart and the magnitude saturated. -/
theorem to_int_rel {s : Slice Std.U8} {cs : List Char} (hs : bs s = enc cs)
    {o : Option (Bool × Std.U64)} (h : cedar_common_kernel.ext.util.to_int s = ok o) :
    o.map (fun p => (p.1, p.2.val)) =
      if cs.head? = some '-' then (natL cs.tail).map (fun n => (true, min n natSat))
      else (natL cs).map (fun n => (false, min n natSat)) := by
  unfold cedar_common_kernel.ext.util.to_int at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  have eb := starts_with_ok hb
  rw [toU8_45, hs] at eb
  have hmin : (enc cs).head? = some 45 ↔ cs.head? = some '-' := enc_head (by decide) rfl
  split at h1
  · rename_i hbt
    rw [hbt] at eb
    have hh : cs.head? = some '-' := hmin.1 (by simpa using eb.symm)
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨t, rfl⟩ : ∃ t, cs = '-' :: t := by
      cases cs with
      | nil => simp at hh
      | cons c t => simp at hh; exact ⟨t, by rw [hh]⟩
    have hvt : bs v = enc t := by
      rw [(bs_sub hv).2.2, Slice.len_val, List.take_of_length_le (by simp [bs]), hs]; rfl
    have := to_nat_rel hvt ho1
    rw [ite_eq_left hh]
    simp only [List.tail_cons]
    split at h3 <;> simp only [Result.ok.injEq] at h3 <;> subst h3
    · simp at this; simp [this]
    · cases hnl : natL t <;> simp_all
  · rename_i hbt
    have hb' : b = false := by simpa using hbt
    rw [hb'] at eb
    have hh : ¬ cs.head? = some '-' := fun e => by
      have := hmin.2 e; rw [this] at eb; simp at eb
    obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h1
    have := to_nat_rel hs ho1
    rw [ite_eq_right hh]
    split at h3 <;> simp only [Result.ok.injEq] at h3 <;> subst h3
    · simp at this; simp [this]
    · cases hnl : natL cs <;> simp_all

/-- The value of `k` digits is below `10 ^ k`. -/
theorem ofDigitChars_lt (cs : List Char) (h : ∀ c ∈ cs, c.isDigit = true) :
    ∀ a, Nat.ofDigitChars 10 cs a < (a + 1) * 10 ^ cs.length := by
  induction cs with
  | nil => intro a; simp
  | cons c cs ih =>
    intro a
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have hc := (isDigit_iff c).1 h.1
    rw [Nat.ofDigitChars_cons]
    have := ih h.2 (10 * a + (c.toNat - '0'.toNat))
    have h0 : '0'.toNat = 48 := rfl
    have h1 : 10 * a + (c.toNat - '0'.toNat) + 1 ≤ 10 * (a + 1) := by omega
    have h2 := Nat.mul_le_mul_right (10 ^ cs.length) h1
    rw [List.length_cons, Nat.pow_succ]
    calc _ < _ := this
      _ ≤ 10 * (a + 1) * 10 ^ cs.length := h2
      _ = (a + 1) * (10 ^ cs.length * 10) := by ring

theorem natL_some {cs : List Char} {n : Nat} (h : natL cs = some n) :
    cs ≠ [] ∧ (∀ c ∈ cs, c.isDigit = true) ∧ n = Nat.ofDigitChars 10 cs 0 := by
  unfold natL at h
  split at h
  · rename_i hd; simp only [Option.some.injEq] at h; exact ⟨hd.1, hd.2, h.symm⟩
  · simp at h

/-- The four little-endian bytes of `w`, as `pushU32` appends them. -/
def le32 (w : UInt32) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

theorem le32_length (w : UInt32) : (le32 w).length = 4 := rfl

/-- The eight little-endian bytes of `w`. -/
def le64 (w : UInt64) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
   (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]

/-- Double every `:` byte. -/
def escB : List UInt8 → List UInt8
  | [] => []
  | x :: xs => if x = 58 then 58 :: 58 :: escB xs else x :: escB xs

theorem escB_append (a b : List UInt8) : escB (a ++ b) = escB a ++ escB b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, escB]; split <;> simp [ih]

theorem escB_of_not_mem : ∀ {l : List UInt8}, 58 ∉ l → escB l = l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [escB, Ne.symm h.1, ↓reduceIte, escB_of_not_mem h.2]

end CommonProofs
