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

import CommonProofs.Decimal
import Cedar.Spec.Ext.Datetime

/-!
# The kernel's `duration` parser is Cedar's

`duration_parse_rel`: when the bytes of `b[o..q]` are those of `str` and the kernel's
`datetime::duration_parse b o q` (`kernel/src/ext/datetime.rs`) returns `ok w`, the value of `w`
is the value of `Duration.parse str` (`Cedar/Spec/Ext/Datetime.lean:249`).

The functions `Duration.parse` calls are not public. `DurC` restates their bodies
(`DurC.parse_eq` checks the copy by `rfl`). `puL` and `durL` state `parseUnit?` and
`Duration.parse` on character lists (`parseUnit_eq`, `duration_parse_eq`); the kernel
functions are then related to those.

The kernel works on bytes where Lean works on characters. The unit suffixes and digits are
ASCII, and every byte of a non-ASCII character is at least 128, so a suffix test on the bytes
is the suffix test on the characters (`enc_suffix_ascii`), and the trailing digit bytes are the
encoding of the trailing digit characters (`tdB_enc`). The kernel's `dur_nat` saturates at
`durSat = 2^63 + 1`, a magnitude that `Int64.ofInt?` rejects with either sign, as it rejects
every larger one; `duration_units_ok` takes the saturated value `min n durSat` and gives the
result for `n`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec.Ext Cedar.Spec.Ext.Datetime Cedar.Data

namespace CommonProofs

/-! ### Copies of the functions of `Datetime.lean` (lines 197-251) -/

namespace DurC

def durationUnits? (n: Int) (suffix: String) : Option Int :=
  match Int64.ofInt? n with
  | none => none
  | some i =>
    match suffix with
    | "ms" => some i
    | "s" => some (i * MILLISECONDS_PER_SECOND)
    | "m" => some (i * MILLISECONDS_PER_MINUTE)
    | "h" => some (i * MILLISECONDS_PER_HOUR)
    | "d" => some (i * MILLISECONDS_PER_DAY)
    | _ => none

def isNegativeDuration (str: String) : Bool × String :=
  match str.front with
  | '-' => (true, str.drop 1|>.copy)
  | _   => (false, str)

def parseUnit? (isNegative : Bool) (str : String) (suffix : String) : Option (Int × String) :=
  if str.endsWith suffix
  then
    let newStr := str.dropEnd suffix.length
    let newStrList := newStr.copy.toList
    let digits := ((newStrList.reverse).takeWhile Char.isDigit).reverse
    if digits.isEmpty
    then none
    else do
      let nUnsignedUnits ← toNat?' (String.ofList digits)
      let units ← if isNegative
        then durationUnits? (Int.negOfNat nUnsignedUnits) suffix
        else durationUnits? (Int.ofNat nUnsignedUnits) suffix
      some (units, newStr.dropEnd digits.length|>.copy)
  else
    some (0, str)

def parseDuration? (isNegative : Bool) (str : String) : Option Duration := do
  if str.isEmpty then failure
  let (milliseconds, restStr) ← parseUnit? isNegative str "ms"
  let (seconds, restStr) ← parseUnit? isNegative restStr "s"
  let (minutes, restStr) ← parseUnit? isNegative restStr "m"
  let (hours, restStr) ← parseUnit? isNegative restStr "h"
  let (days, restStr) ← parseUnit? isNegative restStr "d"
  if restStr.isEmpty
  then duration? (days + hours + minutes + seconds + milliseconds)
  else none

def parse (str : String) : Option Duration :=
  let (isNegative, restStr) := isNegativeDuration str
  parseDuration? isNegative restStr

theorem parse_eq (s : String) : Duration.parse s = parse s := by
  unfold Duration.parse; rfl

end DurC

/-! ### On character lists -/

/-- The kernel's units. -/
abbrev DU := cedar_common_kernel.ext.datetime.Unit

/-- The suffix of a unit. -/
def sufS : DU → String
  | .Ms => "ms" | .S => "s" | .M => "m" | .H => "h" | .D => "d"

/-- The milliseconds of one unit. -/
def mulU : DU → Int
  | .Ms => 1 | .S => 1000 | .M => 60000 | .H => 3600000 | .D => 86400000

theorem durationUnits_eq (n : Int) (u : DU) :
    DurC.durationUnits? n (sufS u) = (decInt n).map (· * mulU u) := by
  rw [← ofInt?_map]
  unfold DurC.durationUnits?
  cases Int64.ofInt? n <;> cases u <;>
    simp [sufS, mulU, MILLISECONDS_PER_SECOND, MILLISECONDS_PER_MINUTE,
      MILLISECONDS_PER_HOUR, MILLISECONDS_PER_DAY]

/-- The digits that end a character list. -/
def tdL (ns : List Char) : List Char := (ns.reverse.takeWhile Char.isDigit).reverse

/-- `parseUnit?` on a character list. -/
def puL (neg : Bool) (cs : List Char) (u : DU) : Option (Int × List Char) :=
  if (sufS u).toList <:+ cs then
    let ns := cs.take (cs.length - (sufS u).length)
    if tdL ns = [] then none
    else
      match natL (tdL ns) with
      | none => none
      | some n => (decSigned neg n).map
          (fun i => (i * mulU u, ns.take (ns.length - (tdL ns).length)))
  else some (0, cs)

theorem parseUnit_eq (neg : Bool) (s : String) (u : DU) :
    DurC.parseUnit? neg s (sufS u) = (puL neg s.toList u).map (fun p => (p.1, String.ofList p.2)) := by
  unfold DurC.parseUnit? puL
  have he : s.endsWith (sufS u) = true ↔ (sufS u).toList <:+ s.toList := by
    simp [← String.endsWith_toSlice]
  by_cases hs : (sufS u).toList <:+ s.toList
  · rw [ite_eq_left (he.2 hs), ite_eq_left hs]
    simp only [String.toList_copy_dropEnd, ← String.length_toList]
    set ns := List.take (s.toList.length - (sufS u).toList.length) s.toList with hns
    change (if (tdL ns).isEmpty = true then none else _) = _
    by_cases hd : tdL ns = []
    · rw [hd]; simp
    · rw [ite_eq_right (by simpa using hd), ite_eq_right hd]
      rw [toNat?'_eq, String.toList_ofList]
      rw [show (List.takeWhile Char.isDigit ns.reverse).reverse = tdL ns from rfl]
      cases natL (tdL ns) with
      | none => rfl
      | some n =>
        have hstr : ((s.dropEnd (sufS u).toList.length).dropEnd
            (List.takeWhile Char.isDigit ns.reverse).length).copy =
            String.ofList (List.take (ns.length - (List.takeWhile Char.isDigit ns.reverse).length) ns) := by
          rw [← String.toList_inj]
          simp [String.Slice.toList_copy_dropEnd, String.toList_copy_dropEnd, hns]
        unfold decSigned
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases neg
        · simp only [Bool.false_eq_true, ite_false, Int.ofNat_eq_natCast, durationUnits_eq]
          generalize decInt _ = o
          cases o <;> simp [tdL, hstr]
        · simp only [ite_true, Int.negOfNat_eq, durationUnits_eq]
          generalize decInt _ = o
          cases o <;> simp [tdL, hstr]
  · rw [ite_eq_right (fun h => hs (he.1 h)), ite_eq_right hs]
    simp

/-- `parseDuration?` on a character list. -/
def durB (neg : Bool) (r : List Char) : Option Int :=
  if r = [] then none else do
  let (ms, r1) ← puL neg r .Ms
  let (sec, r2) ← puL neg r1 .S
  let (mi, r3) ← puL neg r2 .M
  let (h, r4) ← puL neg r3 .H
  let (d, r5) ← puL neg r4 .D
  if r5 = [] then decInt (d + h + mi + sec + ms) else none

/-- `Duration.parse` on a character list. -/
def durL (cs : List Char) : Option Int :=
  if cs.head? = some '-' then durB true (cs.drop 1) else durB false cs

theorem parseDuration_eq (neg : Bool) (r : String) :
    (DurC.parseDuration? neg r).map (·.val.toInt) = durB neg r.toList := by
  have eMs : ∀ t, DurC.parseUnit? neg t "ms" =
      (puL neg t.toList .Ms).map (fun p => (p.1, String.ofList p.2)) := fun t => parseUnit_eq neg t .Ms
  have eS : ∀ t, DurC.parseUnit? neg t "s" =
      (puL neg t.toList .S).map (fun p => (p.1, String.ofList p.2)) := fun t => parseUnit_eq neg t .S
  have eM : ∀ t, DurC.parseUnit? neg t "m" =
      (puL neg t.toList .M).map (fun p => (p.1, String.ofList p.2)) := fun t => parseUnit_eq neg t .M
  have eH : ∀ t, DurC.parseUnit? neg t "h" =
      (puL neg t.toList .H).map (fun p => (p.1, String.ofList p.2)) := fun t => parseUnit_eq neg t .H
  have eD : ∀ t, DurC.parseUnit? neg t "d" =
      (puL neg t.toList .D).map (fun p => (p.1, String.ofList p.2)) := fun t => parseUnit_eq neg t .D
  unfold DurC.parseDuration? durB
  by_cases h0 : r.toList = []
  · have : r.isEmpty = true := by simpa using h0
    simp [this, h0]
  · have : r.isEmpty = false := by simpa using h0
    simp only [this, h0, ite_false, Bool.false_eq_true, eMs, eS, eM, eH, eD]
    simp only [Option.bind_eq_bind]
    cases puL neg r.toList .Ms with
    | none => rfl
    | some p1 =>
    simp only [Option.map_some, Option.bind_some, String.toList_ofList]
    cases puL neg p1.2 .S with
    | none => rfl
    | some p2 =>
    simp only [Option.map_some, Option.bind_some, String.toList_ofList]
    cases puL neg p2.2 .M with
    | none => rfl
    | some p3 =>
    simp only [Option.map_some, Option.bind_some, String.toList_ofList]
    cases puL neg p3.2 .H with
    | none => rfl
    | some p4 =>
    simp only [Option.map_some, Option.bind_some, String.toList_ofList]
    cases puL neg p4.2 .D with
    | none => rfl
    | some p5 =>
    simp only [Option.map_some, Option.bind_some]
    by_cases h5 : p5.2 = []
    · have : (String.ofList p5.2).isEmpty = true := by simp [h5]
      rw [ite_eq_left this, ite_eq_left h5, duration?, ← ofInt?_map]
      cases Int64.ofInt? _ <;> rfl
    · have : (String.ofList p5.2).isEmpty = false := by simp [h5]
      rw [ite_eq_right (by simp [this]), ite_eq_right h5]; rfl

theorem duration_parse_eq (s : String) :
    (Duration.parse s).map (·.val.toInt) = durL s.toList := by
  rw [DurC.parse_eq]
  unfold DurC.parse DurC.isNegativeDuration durL
  have hf : s.front = '-' ↔ s.toList.head? = some '-' := by
    rw [String.front_eq, String.front?_eq]
    cases s.toList.head? <;> simp
  by_cases hm : s.toList.head? = some '-'
  · rw [ite_eq_left hm]
    have e : (match s.front with | '-' => (true, (s.drop 1).copy) | _ => (false, s)) =
        (true, (s.drop 1).copy) := by
      rw [hf.2 hm]; rfl
    rw [e]
    simp only
    rw [parseDuration_eq, String.toList_copy_drop]
  · rw [ite_eq_right hm]
    have e : (match s.front with | '-' => (true, (s.drop 1).copy) | _ => (false, s)) =
        (false, s) := by
      split
      · rename_i h; exact absurd (hf.1 h) hm
      · rfl
    rw [e]
    exact parseDuration_eq false s

/-! ### Bytes and characters at the end of a string -/

theorem snoc_suffix_snoc {α} {a b : List α} {x y : α} : a ++ [x] <:+ b ++ [y] ↔ x = y ∧ a <:+ b := by
  rw [← List.reverse_prefix]; simp

theorem suffix_nil_iff {α} {a : List α} : a <:+ [] ↔ a = [] :=
  ⟨List.eq_nil_of_suffix_nil, fun h => h ▸ List.suffix_refl _⟩

/-- The last byte of the encoding of a character of code at least 128 is at least 128. -/
theorem enc_high_last {c : Char} (hc : 128 ≤ c.toNat) :
    ∃ l z, String.utf8EncodeChar c = l ++ [z] ∧ 128 ≤ z.toNat := by
  obtain ⟨l, z, e⟩ := List.eq_nil_or_concat (String.utf8EncodeChar c) |>.resolve_left
    String.utf8EncodeChar_ne_nil
  rw [List.concat_eq_append] at e
  exact ⟨l, z, e, utf8EncodeChar_high hc z (by rw [e]; simp)⟩

theorem ascii_byte_inj {c x : Char} (hc : c.toNat < 128) (hx : x.toNat < 128) :
    c.toNat.toUInt8 = x.toNat.toUInt8 ↔ c = x := by
  constructor
  · intro e
    have := congrArg UInt8.toNat e
    simp [Nat.toUInt8] at this
    apply Char.ext; apply UInt32.toNat_inj.1
    change c.toNat = x.toNat; omega
  · rintro rfl; rfl

/-- On an ASCII suffix, a suffix test on the encoding is the suffix test on the characters. -/
theorem enc_suffix_ascii (a : List Char) (ha : ∀ c ∈ a, c.toNat < 128) :
    ∀ cs : List Char, enc a <:+ enc cs ↔ a <:+ cs := by
  intro cs
  induction cs using List.reverseRecOn generalizing a with
  | nil =>
    simp only [enc_nil, suffix_nil_iff, enc_eq_nil]
  | append_singleton cs c ih =>
    induction a using List.reverseRecOn with
    | nil => simp
    | append_singleton a x _ =>
      have hx : x.toNat < 128 := ha x (by simp)
      have ha' : ∀ c ∈ a, c.toNat < 128 := fun c h => ha c (by simp [h])
      have ex : enc (a ++ [x]) = enc a ++ [x.toNat.toUInt8] := by
        simp [enc_append, utf8EncodeChar_ascii hx]
      rw [ex, snoc_suffix_snoc]
      rcases Nat.lt_or_ge c.toNat 128 with hc | hc
      · have ec : enc (cs ++ [c]) = enc cs ++ [c.toNat.toUInt8] := by
          simp [enc_append, utf8EncodeChar_ascii hc]
        rw [ec, snoc_suffix_snoc, ascii_byte_inj hx hc, ih a ha']
      · obtain ⟨l, z, el, hz⟩ := enc_high_last hc
        have ec : enc (cs ++ [c]) = (enc cs ++ l) ++ [z] := by
          simp [enc_append, el]
        rw [ec, snoc_suffix_snoc]
        constructor
        · rintro ⟨e, -⟩; have := congrArg UInt8.toNat e; simp [Nat.toUInt8] at this; omega
        · rintro ⟨rfl, -⟩; omega

/-- The bytes are an ASCII digit. -/
def isDigB (x : UInt8) : Bool := decide (48 ≤ x.toNat ∧ x.toNat ≤ 57)

/-- The number of digit bytes at the end of a byte list. -/
def tdB (l : List UInt8) : Nat := (l.reverse.takeWhile isDigB).length

theorem isDigB_ascii {c : Char} (hc : c.toNat < 128) : isDigB c.toNat.toUInt8 = c.isDigit := by
  unfold isDigB
  have : (c.toNat.toUInt8).toNat = c.toNat := by simp [Nat.toUInt8]; omega
  rw [this]
  cases h : c.isDigit
  · simp only [decide_eq_false_iff_not]; intro h'; rw [(isDigit_iff c).2 h'] at h; simp at h
  · simpa using (isDigit_iff c).1 h

theorem tdB_enc (ns : List Char) : tdB (enc ns) = (tdL ns).length := by
  unfold tdB tdL
  rw [List.length_reverse]
  induction ns using List.reverseRecOn with
  | nil => rfl
  | append_singleton ns c ih =>
    rw [enc_append, List.reverse_append, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    rcases Nat.lt_or_ge c.toNat 128 with hc | hc
    · simp only [enc_cons, enc_nil, List.append_nil, utf8EncodeChar_ascii hc, List.reverse_singleton,
        List.singleton_append, List.takeWhile_cons, isDigB_ascii hc]
      cases c.isDigit <;> simp [ih]
    · obtain ⟨l, z, el, hz⟩ := enc_high_last hc
      have hz' : isDigB z = false := by unfold isDigB; simp; omega
      have hcd : c.isDigit = false := by
        cases h : c.isDigit
        · rfl
        · have := (isDigit_iff c).1 h; omega
      simp [enc_cons, el, hz', hcd]

/-- The trailing digits are a suffix: the characters are the part before them, then them. -/
theorem tdL_split (ns : List Char) : ns = ns.take (ns.length - (tdL ns).length) ++ tdL ns := by
  have : tdL ns <:+ ns := by
    unfold tdL
    rw [← List.reverse_prefix, List.reverse_reverse]
    exact List.takeWhile_prefix _
  exact ((List.suffix_iff_eq_append).1 this).symm

theorem tdL_digits (ns : List Char) : ∀ c ∈ tdL ns, c.isDigit = true := by
  intro c hc
  unfold tdL at hc
  rw [List.mem_reverse] at hc
  have := (List.all_eq_true.1 (List.all_takeWhile (p := Char.isDigit) (l := ns.reverse))) c hc
  exact this

/-- Below the length of the `takeWhile`, `p` holds; at it, `p` fails. -/
theorem takeWhile_len_iff {α} (p : α → Bool) :
    ∀ (l : List α) (k : Nat) (hk : k < l.length), k ≤ (l.takeWhile p).length →
      (p l[k] = true ↔ k < (l.takeWhile p).length) := by
  intro l
  induction l with
  | nil => intro k hk; simp at hk
  | cons x l ih =>
    intro k hk hle
    cases hp : p x with
    | false =>
      simp only [List.takeWhile_cons, hp, Bool.false_eq_true, ite_false, List.length_nil] at hle ⊢
      have : k = 0 := by omega
      subst this; simp [hp]
    | true =>
      simp only [List.takeWhile_cons, hp, ite_true, List.length_cons] at hle ⊢
      cases k with
      | zero => simp [hp]
      | succ k =>
        simp only [List.getElem_cons_succ]
        rw [ih k (by simp at hk; omega) (by omega)]; omega

/-! ### The kernel side -/

theorem iadd_ok {ty} {x y z : IScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := IScalar.add_equiv x y; rw [h] at this; exact this.2.1

theorem imul_ok {ty} {x y z : IScalar ty} (h : x * y = ok z) : z.val = x.val * y.val := by
  have := IScalar.mul_equiv x y; simp only [HMul.hMul] at h; rw [h] at this; exact this.2.2.1

theorem bs_getElem (s : Slice Std.U8) (i : Nat) (hi : i < s.val.length) :
    (bs s)[i]'(by simp [bs]; exact hi) = toU8 s.val[i] := by
  simp [bs]

theorem is_digit_ok {c : Std.U8} {b : Bool} (h : cedar_common_kernel.ext.datetime.is_digit c = ok b) :
    b = isDigB (toU8 c) := by
  unfold cedar_common_kernel.ext.datetime.is_digit at h
  unfold isDigB
  rw [toU8_toNat]
  split at h <;> simp only [Result.ok.injEq] at h <;> subst h <;> rename_i hc
  · rw [UScalar.le_equiv] at hc; simp at hc ⊢; omega
  · rw [UScalar.le_equiv] at hc; simp at hc ⊢; omega

theorem suffix_one_iff {α} (L : List α) (a : α) (i : Nat) (hi : i + 1 = L.length) :
    [a] <:+ L ↔ L[i]'(by omega) = a := by
  rw [List.suffix_iff_eq_drop, List.length_singleton, show L.length - 1 = i by omega,
    List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  simp only [List.cons.injEq, and_true]
  exact ⟨fun e => e.symm, fun e => e.symm⟩

theorem suffix_two_iff {α} (L : List α) (a b : α) (i : Nat) (hi : i + 2 = L.length) :
    [a, b] <:+ L ↔ L[i]'(by omega) = a ∧ L[i + 1]'(by omega) = b := by
  rw [List.suffix_iff_eq_drop, List.length_cons, List.length_singleton,
    show L.length - (1 + 1) = i by omega,
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_nil_of_le (by omega)]
  simp only [List.cons.injEq, and_true]
  exact ⟨fun e => ⟨e.1.symm, e.2.symm⟩, fun e => ⟨e.1.symm, e.2.symm⟩⟩

/-- The bytes of a unit's suffix. -/
def sufB : DU → List UInt8
  | .Ms => [109, 115] | .S => [115] | .M => [109] | .H => [104] | .D => [100]

theorem enc_sufS (u : DU) : enc (sufS u).toList = sufB u := by
  cases u <;> rfl

theorem ascii_sufS (u : DU) : ∀ c ∈ (sufS u).toList, c.toNat < 128 := by
  intro c hc
  cases u <;> simp [sufS] at hc <;> rcases hc with rfl | rfl <;> decide

theorem toU8_eq_iff (x : Std.U8) (n : Nat) (hn : n < 256) : toU8 x = n.toUInt8 ↔ x.val = n := by
  constructor
  · intro e; have := congrArg UInt8.toNat e; rw [toU8_toNat] at this; simp [Nat.toUInt8] at this; omega
  · intro e; apply UInt8.toNat_inj.1; rw [toU8_toNat]; simp [Nat.toUInt8]; omega

theorem ends_with_unit_ok {s : Slice Std.U8} {u : DU} {b : Bool}
    (h : cedar_common_kernel.ext.datetime.ends_with_unit s u = ok b) :
    (b = true ↔ sufB u <:+ bs s) := by
  unfold cedar_common_kernel.ext.datetime.ends_with_unit at h
  have hl : (bs s).length = s.val.length := by simp [bs]
  have hlen : (Slice.len s).val = s.val.length := by simp
  cases u <;> simp only at h
  case Ms =>
    split at h
    · rename_i hn
      rw [ge_iff_le, UScalar.le_equiv, hlen] at hn
      obtain ⟨i, hi, h1⟩ := bind_eq_ok h
      obtain ⟨x, hx, h2⟩ := bind_eq_ok h1
      obtain ⟨hix, rfl⟩ := sindex_eq_ok hx
      have ei := usub_ok hi; rw [hlen] at ei
      have e2 : (2#usize).val = 2 := rfl
      simp only [sufB]
      rw [suffix_two_iff (bs s) 109 115 i.val (by omega)]
      simp only [bs, List.getElem_map]
      split at h2
      · rename_i hx1
        obtain ⟨j, hj, h3⟩ := bind_eq_ok h2
        obtain ⟨y, hy, h4⟩ := bind_eq_ok h3
        obtain ⟨hjy, rfl⟩ := sindex_eq_ok hy
        have ej := usub_ok hj; rw [hlen] at ej
        have ej' : j.val = i.val + 1 := by have : (1#usize).val = 1 := rfl; omega
        simp only [Result.ok.injEq] at h4; subst h4
        simp only [← ej', hx1]
        rw [show (109 : UInt8) = toU8 109#u8 from rfl, show (115 : UInt8) = toU8 115#u8 from rfl]
        simp [toU8_inj.eq_iff]
      · rename_i hx1
        simp only [Result.ok.injEq] at h2; subst h2
        rw [show (109 : UInt8) = toU8 109#u8 from rfl]
        simp [toU8_inj.eq_iff, hx1]
    · rename_i hn
      rw [ge_iff_le, UScalar.le_equiv, hlen] at hn
      simp only [Result.ok.injEq] at h; subst h
      simp only [Bool.false_eq_true, false_iff]
      intro hs; have := hs.length_le
      simp [sufB, hl] at this; have : (2#usize).val = 2 := rfl; omega
  all_goals
    split at h
    · rename_i hn
      rw [ge_iff_le, UScalar.le_equiv, hlen] at hn
      obtain ⟨i, hi, h1⟩ := bind_eq_ok h
      obtain ⟨x, hx, h2⟩ := bind_eq_ok h1
      obtain ⟨hix, rfl⟩ := sindex_eq_ok hx
      have ei := usub_ok hi; rw [hlen] at ei
      have e1 : (1#usize).val = 1 := rfl
      simp only [sufB]
      rw [suffix_one_iff (bs s) _ i.val (by omega)]
      simp only [bs, List.getElem_map]
      simp only [Result.ok.injEq] at h2; subst h2
      first
        | rw [show (115 : UInt8) = toU8 115#u8 from rfl]
        | rw [show (109 : UInt8) = toU8 109#u8 from rfl]
        | rw [show (104 : UInt8) = toU8 104#u8 from rfl]
        | rw [show (100 : UInt8) = toU8 100#u8 from rfl]
      simp [toU8_inj.eq_iff]
    · rename_i hn
      rw [ge_iff_le, UScalar.le_equiv, hlen] at hn
      simp only [Result.ok.injEq] at h; subst h
      simp only [Bool.false_eq_true, false_iff]
      intro hs; have := hs.length_le
      simp [sufB, hl] at this; have : (1#usize).val = 1 := rfl; omega

theorem trailing_digits_loop_ok (s : Slice Std.U8) (e : Usize) (he : e.val ≤ s.val.length) :
    ∀ (k r : Usize), cedar_common_kernel.ext.datetime.trailing_digits_loop s e k = ok r →
      k.val ≤ tdB ((bs s).take e.val) → r.val = tdB ((bs s).take e.val) := by
  intro k r h hk
  have hlt : tdB ((bs s).take e.val) ≤ e.val := by
    unfold tdB
    have h1 := (List.takeWhile_prefix isDigB (l := ((bs s).take e.val).reverse)).length_le
    simp [bs] at h1 ⊢; omega
  induction hm : e.val - k.val generalizing k with
  | zero =>
    rw [cedar_common_kernel.ext.datetime.trailing_digits_loop.eq_1] at h
    split at h
    · rename_i hc; rw [UScalar.lt_equiv] at hc; omega
    · simp only [Result.ok.injEq] at h; subst h; omega
  | succ m ih =>
    rw [cedar_common_kernel.ext.datetime.trailing_digits_loop.eq_1] at h
    split at h
    · rename_i hc; rw [UScalar.lt_equiv] at hc
      obtain ⟨i, hi, h1⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
      obtain ⟨x, hx, h3⟩ := bind_eq_ok h2
      obtain ⟨b, hb, h4⟩ := bind_eq_ok h3
      obtain ⟨hix, rfl⟩ := sindex_eq_ok hx
      have ei := usub_ok hi
      have ei1 := usub_ok hi1
      have e1 : (1#usize).val = 1 := rfl
      have eb := is_digit_ok hb
      have hrev : ((bs s).take e.val).reverse[k.val]'(by simp [bs]; omega) = toU8 s.val[i1.val] := by
        rw [List.getElem_reverse]
        simp only [bs, List.getElem_take, List.getElem_map, List.length_take, List.length_map]
        congr 2; rw [e1] at ei; omega
      have key := takeWhile_len_iff isDigB ((bs s).take e.val).reverse k.val
        (by simp [bs]; omega) hk
      rw [hrev, ← eb] at key
      unfold tdB at ih hk ⊢
      split at h4
      · rename_i hbt
        obtain ⟨k1, hk1, h5⟩ := bind_eq_ok h4
        have ek := add1_eq_ok hk1
        exact ih k1 h5 (by rw [ek]; exact key.1 hbt) (by omega)
      · rename_i hbt
        simp only [Result.ok.injEq] at h4; subst h4
        have : ¬ k.val < (List.takeWhile isDigB ((bs s).take e.val).reverse).length :=
          fun h' => hbt (key.2 h')
        omega
    · rename_i hc; rw [UScalar.lt_equiv] at hc; omega

/-- `DUR_SAT` (`datetime.rs:593`). -/
abbrev durSat : Nat := 9223372036854775809

theorem DUR_SAT_val : cedar_common_kernel.ext.datetime.DUR_SAT.val = durSat := by
  unfold cedar_common_kernel.ext.datetime.DUR_SAT; rfl

/-- One digit of the kernel's `dur_nat`, saturated at `durSat`. -/
def durStep (a d : Nat) : Nat := min (10 * a + d) durSat

theorem dur_step_ok {acc : Std.U64} {d : Std.U8} {n : Std.U64} (hd : d.val ≤ 9)
    (h : cedar_common_kernel.ext.datetime.dur_step acc d = ok n) : n.val = durStep acc.val d.val := by
  unfold cedar_common_kernel.ext.datetime.dur_step at h
  unfold durStep
  have hS : cedar_common_kernel.ext.datetime.DUR_SAT.val = durSat := DUR_SAT_val
  have hc : (922337203685477580#u64).val = 922337203685477580 := rfl
  split at h
  · rename_i hgt; rw [gt_iff_lt, UScalar.lt_equiv, hc] at hgt
    simp only [Result.ok.injEq] at h; subst h
    rw [hS]; have : durSat = 9223372036854775809 := rfl
    omega
  · rename_i hle; rw [gt_iff_lt, UScalar.lt_equiv, hc] at hle
    obtain ⟨i, hi, h1⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
    simp only [lift, Result.ok.injEq] at hi1; subst hi1
    have e := umul_ok hi
    have e1 := uadd_ok h2
    simp only [UScalar.cast_val_eq] at e1
    have hdb : d.val < 2 ^ UScalarTy.U64.numBits := by
      have := d.hBounds; simp at this ⊢; omega
    rw [Nat.mod_eq_of_lt hdb] at e1
    have e10 : (10#u64).val = 10 := rfl
    rw [e10] at e
    have : durSat = 9223372036854775809 := rfl
    omega

/-- The step of the kernel's `dur_nat` loop: a digit byte counts, another byte is skipped. -/
def durStepB (a : Nat) (x : UInt8) : Nat := if isDigB x then durStep a (x.toNat - 48) else a

theorem dur_nat_loop_ok (s : Slice Std.U8) (hi : Usize) :
    ∀ (acc : Std.U64) (i : Usize) (r : Std.U64),
      cedar_common_kernel.ext.datetime.dur_nat_loop s hi acc i = ok r →
      r.val = (((bs s).take hi.val).drop i.val).foldl durStepB acc.val := by
  intro acc i r h
  induction hm : hi.val - i.val generalizing acc i with
  | zero =>
    rw [cedar_common_kernel.ext.datetime.dur_nat_loop.eq_1] at h
    split at h
    · rename_i hc; rw [UScalar.lt_equiv] at hc; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by simp [bs]; omega)]; rfl
  | succ m ih =>
    rw [cedar_common_kernel.ext.datetime.dur_nat_loop.eq_1] at h
    split at h
    · rename_i hc; rw [UScalar.lt_equiv] at hc
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      obtain ⟨acc1, ha1, h3⟩ := bind_eq_ok h2
      obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
      obtain ⟨hix, rfl⟩ := sindex_eq_ok hx
      have eb := is_digit_ok hb
      have e2 := add1_eq_ok hi2
      have hd : ((bs s).take hi.val).drop i.val = toU8 s.val[i.val] :: ((bs s).take hi.val).drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [bs]; omega)]; simp [bs]
      rw [ih acc1 i2 h4 (by omega), e2, hd, List.foldl_cons]
      congr 1
      unfold durStepB
      rw [← eb]
      split at ha1
      · rename_i hbt
        obtain ⟨d, hd2, h5⟩ := bind_eq_ok ha1
        have ed := usub_ok hd2
        have hd9 : d.val ≤ 9 := by
          have h1 := eb; rw [hbt] at h1; unfold isDigB at h1; rw [toU8_toNat] at h1
          simp at h1 ed; omega
        rw [dur_step_ok hd9 h5, ite_eq_left hbt]
        rw [toU8_toNat]; congr 1; simp at ed; omega
      · rename_i hbt
        simp only [Result.ok.injEq] at ha1; subst ha1
        rw [ite_eq_right hbt]
    · rename_i hc; rw [UScalar.lt_equiv] at hc; omega

theorem foldl_dur (cs : List Char) (h : ∀ c ∈ cs, c.isDigit = true) : ∀ a,
    (enc cs).foldl durStepB (min a durSat) =
      min (cs.foldl (fun a c => 10 * a + (c.toNat - '0'.toNat)) a) durSat := by
  rw [enc_digits h]
  induction cs with
  | nil => intro a; rfl
  | cons c cs ih =>
    intro a
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have hc := (isDigit_iff c).1 h.1
    have e : (c.toNat.toUInt8).toNat = c.toNat := by simp [Nat.toUInt8]; omega
    have hdb : isDigB c.toNat.toUInt8 = true := by unfold isDigB; rw [e]; simp; omega
    simp only [List.map_cons, List.foldl_cons]
    rw [← ih h.2]
    congr 1
    unfold durStepB durStep
    rw [ite_eq_left hdb, e]
    have : '0'.toNat = 48 := rfl
    omega

theorem mul_unit_ok {i r : Std.I128} {u : DU} (h : cedar_common_kernel.ext.datetime.mul_unit i u = ok r) :
    r.val = i.val * mulU u := by
  unfold cedar_common_kernel.ext.datetime.mul_unit at h
  cases u <;> simp only at h
  · simp only [Result.ok.injEq] at h; subst h; simp [mulU]
  all_goals rw [imul_ok h]; rfl

theorem duration_units_ok {neg : Bool} {m : Std.U64} {n : Nat} (hm : m.val = min n durSat) {u : DU}
    {o : Option Std.I128} (h : cedar_common_kernel.ext.datetime.duration_units neg m u = ok o) :
    o.map (·.val) = (decSigned neg n).map (· * mulU u) := by
  unfold cedar_common_kernel.ext.datetime.duration_units at h
  unfold decSigned decInt
  simp only [Int64.MIN, Int64.MAX]
  have hS : durSat = 9223372036854775809 := rfl
  rw [hS] at hm
  cases neg
  · simp only [Bool.false_eq_true, ite_false] at h ⊢
    split at h
    · rename_i hlt; rw [UScalar.lt_equiv] at hlt; simp at hlt
      obtain ⟨i, hi, h1⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
      simp only [lift, Result.ok.injEq] at hi h2; subst hi h2
      rw [ite_eq_left (by omega)]
      simp only [Option.map_some, Option.some.injEq]
      rw [mul_unit_ok hi1, UScalar.hcast_val_eq, Int.bmod_eq_of_le] <;> simp <;> omega
    · rename_i hlt; rw [UScalar.lt_equiv] at hlt; simp at hlt
      simp only [Result.ok.injEq] at h; subst h
      rw [ite_eq_right (by omega)]; rfl
  · simp only [ite_true] at h ⊢
    split at h
    · rename_i hle; rw [UScalar.le_equiv] at hle; simp at hle
      obtain ⟨i, hi, h1⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
      obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
      simp only [lift, Result.ok.injEq] at hi h3; subst hi h3
      rw [ite_eq_left (by omega)]
      simp only [Option.map_some, Option.some.injEq]
      rw [mul_unit_ok hi2, isub_ok hi1, UScalar.hcast_val_eq, Int.bmod_eq_of_le] <;> simp <;> omega
    · rename_i hle; rw [UScalar.le_equiv] at hle; simp at hle
      simp only [Result.ok.injEq] at h; subst h
      rw [ite_eq_right (by omega)]; rfl

theorem sufB_len (u : DU) : (sufB u).length = (sufS u).toList.length := by
  cases u <;> rfl

theorem unit_len_ok {u : DU} {r : Usize} (h : cedar_common_kernel.ext.datetime.unit_len u = ok r) :
    r.val = (sufB u).length := by
  unfold cedar_common_kernel.ext.datetime.unit_len at h
  cases u <;> simp only [Result.ok.injEq] at h <;> subst h <;> rfl

theorem natL_tdL {ns : List Char} (h : tdL ns ≠ []) :
    natL (tdL ns) = some (Nat.ofDigitChars 10 (tdL ns) 0) := by
  unfold natL; rw [ite_eq_left ⟨h, tdL_digits ns⟩]

/-- The kernel's `parse_unit` is `parseUnit?` on the characters. -/
theorem parse_unit_rel {s : Slice Std.U8} {cs : List Char} (hs : bs s = enc cs)
    {neg : Bool} {u : DU} {o : Option (Std.I128 × Usize)}
    (h : cedar_common_kernel.ext.datetime.parse_unit neg s u = ok o) :
    o.map (fun p => (p.1.val, (bs s).take p.2.val)) = (puL neg cs u).map (fun p => (p.1, enc p.2)) := by
  unfold cedar_common_kernel.ext.datetime.parse_unit at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  have eb := ends_with_unit_ok hb
  rw [hs, ← enc_sufS, enc_suffix_ascii _ (ascii_sufS u)] at eb
  have hlen : (Slice.len s).val = (enc cs).length := by
    rw [← hs]; simp [bs]
  unfold puL
  split at h1
  · rename_i hbt
    have hsuf := eb.1 hbt
    rw [ite_eq_left hsuf]
    set suf := (sufS u).toList with hsuf_def
    have hsl : (sufS u).length = suf.length := by rw [hsuf_def, String.length_toList]
    rw [hsl]
    set ns := cs.take (cs.length - suf.length) with hns
    have hcs : cs = ns ++ suf := ((List.suffix_iff_eq_append).1 hsuf).symm
    have hencs : enc cs = enc ns ++ sufB u := by rw [hcs, enc_append, hsuf_def, enc_sufS]
    have hlsuf : (sufB u).length = suf.length := by rw [hsuf_def, sufB_len]
    obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
    obtain ⟨e, he, h3⟩ := bind_eq_ok h2
    obtain ⟨k, hk, h4⟩ := bind_eq_ok h3
    have eu := unit_len_ok hi1
    have ee := usub_ok he
    have hev : e.val = (enc ns).length := by
      rw [hlen, hencs, List.length_append] at ee; omega
    have hbl : (bs s).length = s.val.length := by simp [bs]
    have htake : (bs s).take e.val = enc ns := by rw [hs, hencs, List.take_left' hev.symm]
    have ek := trailing_digits_loop_ok s e (by
        have : (bs s).length = (enc cs).length := by rw [hs]
        rw [hencs, List.length_append] at this; omega) 0#usize k hk (by simp)
    rw [htake, tdB_enc] at ek
    set td := tdL ns with htd
    set pre := ns.take (ns.length - td.length) with hpre
    have hnsp : ns = pre ++ td := tdL_split ns
    have hencns : enc ns = enc pre ++ enc td := by rw [hnsp, enc_append]
    have htdl : (enc td).length = td.length := by rw [enc_digits (tdL_digits ns), List.length_map]
    split at h4
    · rename_i hk0
      simp only [Result.ok.injEq] at h4; subst h4
      have : td = [] := by
        rw [← List.length_eq_zero_iff, ← ek, hk0]; rfl
      rw [ite_eq_left this]; rfl
    · rename_i hk0
      have htd0 : td ≠ [] := by
        intro e0; apply hk0; apply UScalar.eq_of_val_eq; rw [ek, e0]; rfl
      rw [ite_eq_right htd0, natL_tdL htd0]
      simp only
      rw [← htd, ← hpre]
      obtain ⟨i2, hi2, h5⟩ := bind_eq_ok h4
      obtain ⟨i3, hi3, h6⟩ := bind_eq_ok h5
      obtain ⟨o1, ho1, h7⟩ := bind_eq_ok h6
      have ei2 := usub_ok hi2
      have hi2v : i2.val = (enc pre).length := by
        rw [hev, hencns, List.length_append] at ei2; omega
      have ed := dur_nat_loop_ok s e 0#u64 i2 i3 hi3
      rw [htake, hencns, List.drop_left' hi2v.symm] at ed
      have hm : i3.val = min (Nat.ofDigitChars 10 td 0) durSat := by
        rw [ed, show (0#u64).val = min 0 durSat from rfl, foldl_dur td (tdL_digits ns) 0,
          Nat.ofDigitChars_eq_foldl]
      have du := duration_units_ok hm ho1
      cases o1 with
      | none =>
        simp only [Result.ok.injEq] at h7; subst h7
        cases hd : decSigned neg (Nat.ofDigitChars 10 td 0) with
        | none => rfl
        | some w => rw [hd] at du; simp at du
      | some units =>
        simp only [Result.ok.injEq] at h7; subst h7
        have hvb : (bs s).take i2.val = enc pre := by
          rw [hs, hencs, hencns, List.append_assoc, List.take_left' hi2v.symm]
        cases hd : decSigned neg (Nat.ofDigitChars 10 td 0) with
        | none => rw [hd] at du; simp at du
        | some w =>
          rw [hd] at du
          simp only [Option.map_some, Option.some.injEq] at du ⊢
          rw [du, hvb]
  · rename_i hbt
    have hns : ¬ (sufS u).toList <:+ cs := fun h' => hbt (eb.2 h')
    rw [ite_eq_right hns]
    simp only [Result.ok.injEq] at h1; subst h1
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    rw [← hs, Slice.len_val, List.take_of_length_le (by simp [bs])]

/-- The length `parse_unit` returns is at most that of the string. -/
theorem parse_unit_le {s : Slice Std.U8} {neg : Bool} {u : DU} {a : Std.I128} {n : Usize}
    (h : cedar_common_kernel.ext.datetime.parse_unit neg s u = ok (some (a, n))) :
    n.val ≤ s.val.length := by
  unfold cedar_common_kernel.ext.datetime.parse_unit at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  split at h1
  · obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
    obtain ⟨e, he, h3⟩ := bind_eq_ok h2
    obtain ⟨k, hk, h4⟩ := bind_eq_ok h3
    have ee := usub_ok he
    split at h4
    · simp at h4
    obtain ⟨i2, hi2, h5⟩ := bind_eq_ok h4
    have ei2 := usub_ok hi2
    obtain ⟨i3, hi3, h6⟩ := bind_eq_ok h5
    obtain ⟨o1, ho1, h7⟩ := bind_eq_ok h6
    cases o1 with
    | none => simp at h7
    | some x =>
      simp only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h7
      obtain ⟨-, rfl⟩ := h7
      simp at ee; omega
  · simp only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    simp

/-- The pieces `parse_duration` reads: `s[0..n]` of a prefix `(bs s).take n` that encodes `l`. -/
theorem unit_piece {s s1 : Slice Std.U8} {n : Usize} {l : List Char} (hn : (bs s).take n.val = enc l)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
      { start := 0#usize, «end» := n } = ok s1) : bs s1 = enc l := by
  rw [(bs_sub h).2.2]; simpa using hn

theorem map_enc_some {o : Option (Int × List Char)} {a : Int} {w : List UInt8}
    (h : some (a, w) = o.map (fun p => (p.1, enc p.2))) : ∃ l, o = some (a, l) ∧ w = enc l := by
  cases o with
  | none => simp at h
  | some p =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨p.2, by rw [h.1], h.2⟩

theorem duration_of_ok {v : Std.I128} {o : Option Std.I64}
    (h : cedar_common_kernel.ext.datetime.duration_of v = ok o) : o.map (·.val) = decInt v.val := by
  unfold cedar_common_kernel.ext.datetime.duration_of at h
  unfold decInt
  have hmn : Int64.MIN = -9223372036854775808 := rfl
  have hmx : Int64.MAX = 9223372036854775807 := rfl
  split at h
  · rename_i h1; rw [IScalar.le_equiv] at h1; simp at h1
    split at h
    · rename_i h2; rw [IScalar.le_equiv] at h2; simp at h2
      obtain ⟨i, hi, h3⟩ := bind_eq_ok h
      simp only [lift, Result.ok.injEq] at hi h3; subst hi h3
      rw [ite_eq_left (by rw [hmn, hmx]; omega)]
      simp only [Option.map_some, Option.some.injEq]
      rw [IScalar.cast_val_eq, Int.bmod_eq_of_le] <;> simp <;> omega
    · rename_i h2; rw [IScalar.le_equiv] at h2; simp at h2
      simp only [Result.ok.injEq] at h; subst h
      rw [ite_eq_right (by rw [hmn, hmx]; omega)]; rfl
  · rename_i h1; rw [IScalar.le_equiv] at h1; simp at h1
    simp only [Result.ok.injEq] at h; subst h
    rw [ite_eq_right (by rw [hmn, hmx]; omega)]; rfl

theorem vec_len_zero {v : Slice Std.U8} : Slice.len v = 0#usize ↔ bs v = [] := by
  constructor
  · intro e; have := congrArg UScalar.val e; simp [bs] at this ⊢; exact this
  · intro e; apply UScalar.eq_of_val_eq; simp [bs] at e ⊢; exact e

/-- The kernel's `parse_duration` is `parseDuration?` on the characters. -/
theorem parse_duration_rel {s : Slice Std.U8} {cs : List Char} (hs : bs s = enc cs)
    {neg : Bool} {o : Option Std.I64} (h : cedar_common_kernel.ext.datetime.parse_duration neg s = ok o) :
    o.map (·.val) = durB neg cs := by
  unfold cedar_common_kernel.ext.datetime.parse_duration at h
  unfold durB
  dsimp only at h
  split at h
  · rename_i h0
    simp only [Result.ok.injEq] at h; subst h
    rw [vec_len_zero, hs, enc_eq_nil] at h0
    rw [ite_eq_left h0]; rfl
  · rename_i h0
    rw [vec_len_zero, hs, enc_eq_nil] at h0
    rw [ite_eq_right h0]
    simp only [Option.bind_eq_bind]
    obtain ⟨o1, ho1, h1⟩ := bind_eq_ok h
    have r1 := parse_unit_rel hs ho1
    rcases o1 with _ | ⟨a1, n1⟩
    · simp only [Result.ok.injEq] at h1; subst h1
      cases hp : puL neg cs .Ms with
      | none => rfl
      | some p => rw [hp] at r1; simp at r1
    obtain ⟨l1, hp1, e1⟩ := map_enc_some r1
    simp only at e1
    simp only [hp1, Option.bind_some]
    simp only at h1
    obtain ⟨s1, hs1, h1⟩ := bind_eq_ok h1
    have b1 := unit_piece e1 hs1
    have q1 := (bs_sub hs1).2.2
    have L1 : s1.val.length = n1.val := by
      have := congrArg List.length q1; have := (bs_sub hs1).2.1; simp [bs] at *; omega
    obtain ⟨o2, ho2, h2⟩ := bind_eq_ok h1
    have r2 := parse_unit_rel b1 ho2
    rcases o2 with _ | ⟨a2, n2⟩
    · simp only [Result.ok.injEq] at h2; subst h2
      cases hp : puL neg l1 .S with
      | none => rfl
      | some p => rw [hp] at r2; simp at r2
    have le2 := parse_unit_le ho2
    obtain ⟨l2, hp2, e2⟩ := map_enc_some r2
    simp only at e2
    simp only [hp2, Option.bind_some]
    simp only at h2
    obtain ⟨s2, hs2, h2⟩ := bind_eq_ok h2
    have t2 : (bs s).take n2.val = enc l2 := by
      rw [← e2, q1]
      have : n2.val ≤ n1.val := L1 ▸ le2
      simp [List.take_take, Nat.min_eq_left this]
    have b2 := unit_piece t2 hs2
    have q2 := (bs_sub hs2).2.2
    have L2 : s2.val.length = n2.val := by
      have := congrArg List.length q2; have := (bs_sub hs2).2.1; simp [bs] at *; omega
    obtain ⟨o3, ho3, h3⟩ := bind_eq_ok h2
    have r3 := parse_unit_rel b2 ho3
    rcases o3 with _ | ⟨a3, n3⟩
    · simp only [Result.ok.injEq] at h3; subst h3
      cases hp : puL neg l2 .M with
      | none => rfl
      | some p => rw [hp] at r3; simp at r3
    have le3 := parse_unit_le ho3
    obtain ⟨l3, hp3, e3⟩ := map_enc_some r3
    simp only at e3
    simp only [hp3, Option.bind_some]
    simp only at h3
    obtain ⟨s3, hs3, h3⟩ := bind_eq_ok h3
    have t3 : (bs s).take n3.val = enc l3 := by
      rw [← e3, q2]
      have : n3.val ≤ n2.val := L2 ▸ le3
      simp [List.take_take, Nat.min_eq_left this]
    have b3 := unit_piece t3 hs3
    have q3 := (bs_sub hs3).2.2
    have L3 : s3.val.length = n3.val := by
      have := congrArg List.length q3; have := (bs_sub hs3).2.1; simp [bs] at *; omega
    obtain ⟨o4, ho4, h4⟩ := bind_eq_ok h3
    have r4 := parse_unit_rel b3 ho4
    rcases o4 with _ | ⟨a4, n4⟩
    · simp only [Result.ok.injEq] at h4; subst h4
      cases hp : puL neg l3 .H with
      | none => rfl
      | some p => rw [hp] at r4; simp at r4
    have le4 := parse_unit_le ho4
    obtain ⟨l4, hp4, e4⟩ := map_enc_some r4
    simp only at e4
    simp only [hp4, Option.bind_some]
    simp only at h4
    obtain ⟨s4, hs4, h4⟩ := bind_eq_ok h4
    have t4 : (bs s).take n4.val = enc l4 := by
      rw [← e4, q3]
      have : n4.val ≤ n3.val := L3 ▸ le4
      simp [List.take_take, Nat.min_eq_left this]
    have b4 := unit_piece t4 hs4
    obtain ⟨o5, ho5, h5⟩ := bind_eq_ok h4
    have r5 := parse_unit_rel b4 ho5
    rcases o5 with _ | ⟨a5, n5⟩
    · simp only [Result.ok.injEq] at h5; subst h5
      cases hp : puL neg l4 .D with
      | none => rfl
      | some p => rw [hp] at r5; simp at r5
    have le5 := parse_unit_le ho5
    obtain ⟨l5, hp5, e5⟩ := map_enc_some r5
    simp only at e5
    simp only [hp5, Option.bind_some]
    change (if n5 = 0#usize then (do
      let i11 ← a5 + a4
      let i12 ← i11 + a3
      let i13 ← i12 + a2
      let i14 ← i13 + a1
      cedar_common_kernel.ext.datetime.duration_of i14) else ok none) = ok o at h5
    have hz5 : n5 = 0#usize ↔ l5 = [] := by
      rw [← enc_eq_nil, ← e5]
      constructor
      · rintro rfl; simp
      · intro e; apply UScalar.eq_of_val_eq
        have := congrArg List.length e
        rw [List.length_take, bs_length] at this
        simp only [List.length_nil] at this
        have : n5.val = 0 := by omega
        simpa using this
    split at h5
    · rename_i hz
      rw [hz5] at hz
      rw [ite_eq_left hz]
      obtain ⟨i7, hi7, h6⟩ := bind_eq_ok h5
      obtain ⟨i8, hi8, h7⟩ := bind_eq_ok h6
      obtain ⟨i9, hi9, h8⟩ := bind_eq_ok h7
      obtain ⟨i10, hi10, h9⟩ := bind_eq_ok h8
      rw [duration_of_ok h9, iadd_ok hi10, iadd_ok hi9, iadd_ok hi8, iadd_ok hi7]
    · rename_i hz
      rw [hz5] at hz
      rw [ite_eq_right hz]
      simp only [Result.ok.injEq] at h5; subst h5; rfl

/-- The kernel's `duration` parser of `b[o..q]` is `Duration.parse` (`Datetime.lean:249`) on
the value, when the bytes of `b[o..q]` are those of `str`. -/
theorem duration_parse_rel {b : Slice Std.U8} {o q : Usize} {str : String}
    (hv : (b.val.slice o.val q.val).map toU8 = str.toUTF8.data.toList)
    {w : Option Std.I64} (h : cedar_common_kernel.ext.datetime.duration_parse b o q = ok w) :
    w.map (·.val) = (Duration.parse str).map (·.val.toInt) := by
  rw [duration_parse_eq]
  unfold cedar_common_kernel.ext.datetime.duration_parse at h
  obtain ⟨s, hsl, h0⟩ := bind_eq_ok h
  clear h
  have hs := entry_rel hv hsl
  generalize str.toList = cs at hs
  obtain ⟨b1, hb1, h1⟩ := bind_eq_ok h0
  have eb := starts_with_ok hb1
  rw [toU8_45, hs] at eb
  have hmin : (enc cs).head? = some 45 ↔ cs.head? = some '-' := enc_head (by decide) rfl
  unfold durL
  split at h1
  · rename_i hbt
    rw [hbt] at eb
    have hh : cs.head? = some '-' := hmin.1 (by simpa using eb.symm)
    obtain ⟨t, rfl⟩ : ∃ t, cs = '-' :: t := by
      cases cs with
      | nil => simp at hh
      | cons c t => simp at hh; exact ⟨t, by rw [hh]⟩
    obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
    have hst : bs s1 = enc t := by
      rw [(bs_sub hs1).2.2, Slice.len_val, List.take_of_length_le (by simp [bs]), hs]; rfl
    rw [ite_eq_left hh]
    simpa using parse_duration_rel hst h2
  · rename_i hbt
    have hb' : b1 = false := by simpa using hbt
    rw [hb'] at eb
    have hh : ¬ cs.head? = some '-' := fun e => by
      have := hmin.2 e; rw [this] at eb; simp at eb
    rw [ite_eq_right hh]
    simpa using parse_duration_rel hs h1

end CommonProofs
