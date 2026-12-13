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

import CommonProofs.Datetime
import Cedar.Thm.Ext.Datetime.Corollaries

/-!
# The kernel's `datetime` parser is Cedar's

`datetime_parse_rel`: when the bytes of `b[o..q]` are those of `str` and the kernel's
`datetime::parse b o q` (`kernel/src/ext/datetime.rs`) returns `ok w`, the value of `w` is the
value of
`Datetime.parse str` (`Cedar/Spec/Ext/Datetime.lean:119`).

The proof does not evaluate `Std.Time`'s `GenericFormat.parse`. Cedar proves
`parse_eq_some_iff_isDatetimeValue` (`Cedar/Thm/Ext/Datetime/Corollaries.lean`, public):
`Datetime.parse str = some d` iff `IsDatetimeValue str d.val.toInt`, a grammar
(`Cedar/Thm/Ext/Datetime/Grammar.lean`) saying that `str` is the rendering `c.asString` of
components `c` with fixed-width digit fields (`syntaxWf`) and numeric bounds (`constraintsWf`),
and that the value is `c.toMillis`. The kernel is related to that grammar in three steps.

- The kernel functions are related to functions on the list of byte values `nv s` (namespace
  `DtF`): `formats_ok` (`formatsL`, the five formats) and `build_ok` (`buildL`, the day check,
  the offset check and the timestamp, with Cedar's `epochDays`; `to_epoch_day_ok`).
- Completeness (`formatsL_complete`): on the codes of `c.asString`, `formatsL` returns the
  fields `Fc c`, and `buildL (Fc c)` is `c.toMillis` (`buildL_Fc`).
- Soundness (`formatsL_sound`): when `formatsL l` returns fields, `l` is the codes of the
  rendering of some `c` with those fields (`Sound`), or (`Bad3`) `l` is the codes of a string
  that `checkOffsetLen` rejects. The second case is the offset with three digits: the kernel's
  `offset_part`, like `parseOffset` in `Std.Time`, reads one or two minute digits, so
  `+123` passes the formats and only `checkOffsetLen` rejects it.

The kernel's `formats` runs one format, chosen by the length and the bytes at 19 and 23, and
the offset formats only at the length of a four-digit offset (`DtF.formatsN`). It does not run
the three checks of `Datetime.parse`. `formatsN_sound`: what it accepts is a rendering (`Sound`;
the `Bad3` case has a shorter length). `formatsN_of_formatsL`: on a string that is not `Bad3`,
it returns what `formatsL` returns.

`datetime_parse_rel` then splits on the kernel's result. If it is `some z`, `formatsN_sound`
gives `c`, `str = c.asString` (`str_of_codes`: both encode to the same bytes), and
`parse_complete`. If it is `none` and `Datetime.parse str = some d`, `parse_sound` gives `c`,
`str` is ASCII (`asc_asString`) and passes `checkOffsetLen` (`dtc_checks`), so its codes are not
`Bad3` (`not_bad3`), `formatsN` returns `Fc c` and `buildL` returns `some`, a contradiction.
-/

open Aeneas Aeneas.Std Result
open cedar_common_kernel

namespace CommonProofs

/-- The byte values of `s`. -/
abbrev nv (s : Slice Std.U8) : List Nat := s.val.map (·.val)

/-! ### The formats and `build` on byte values -/

namespace DtF

/-- `digit`. -/
def dg (l : List Nat) (i : Nat) : Option Nat :=
  match l[i]? with
  | some x => if 48 ≤ x ∧ x ≤ 57 then some (x - 48) else none
  | none => none

def n2 (l : List Nat) (i : Nat) : Option Nat := do
  let a ← dg l i; let b ← dg l (i + 1); pure (a * 10 + b)

def n3 (l : List Nat) (i : Nat) : Option Nat := do
  let a ← n2 l i; let b ← dg l (i + 2); pure (a * 10 + b)

def n4 (l : List Nat) (i : Nat) : Option Nat := do
  let a ← n2 l i; let b ← n2 l (i + 2); pure (a * 100 + b)

def lt (l : List Nat) (i c : Nat) : Bool := l[i]? == some c

def bd2 (l : List Nat) (i lo hi : Nat) : Option Nat := do
  let d ← n2 l i; if lo ≤ d ∧ d ≤ hi then some d else none

def oot (l : List Nat) (i : Nat) : Option (Nat × Nat) :=
  (dg l i).map fun a =>
    match dg l (i + 1) with
    | none => (a, i + 1)
    | some b => (a * 10 + b, i + 2)

def offAt (l : List Nat) (i : Nat) (neg : Bool) : Option (Int × Nat) :=
  match oot l (i + 1) with
  | none => none
  | some (h, j) =>
    if h > 23 then none else
    match oot l j with
    | none => none
    | some (m, k) =>
      if m > 59 then none else
      some (if neg then -((h * 3600 + m * 60 : Nat) : Int) else ((h * 3600 + m * 60 : Nat) : Int), k)

def off (l : List Nat) (i : Nat) : Option (Int × Nat) :=
  if lt l i 45 then offAt l i true else if lt l i 43 then offAt l i false else none

def dateL (l : List Nat) : Option (Nat × Nat × Nat) :=
  (n4 l 0).bind fun y =>
    if lt l 4 45 then (bd2 l 5 1 12).bind fun m =>
      if lt l 7 45 then (bd2 l 8 1 31).map fun d => (y, m, d) else none
    else none

def timeL (l : List Nat) : Option (Nat × Nat × Nat) :=
  if lt l 10 84 then (bd2 l 11 0 23).bind fun h =>
    if lt l 13 58 then (bd2 l 14 0 59).bind fun m =>
      if lt l 16 58 then (bd2 l 17 0 59).map fun sec => (h, m, sec) else none
    else none
  else none

def millisL (l : List Nat) : Option Nat := if lt l 19 46 then n3 l 20 else none

/-- The fields of `Fields`, as numbers. -/
structure F where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  milli : Nat
  offset : Int
deriving DecidableEq

def mk (d t : Nat × Nat × Nat) (ms : Nat) (o : Int) : F :=
  ⟨d.1, d.2.1, d.2.2, t.1, t.2.1, t.2.2, ms, o⟩

def dateOnlyL (l : List Nat) : Option F :=
  (dateL l).bind fun d => if l.length = 10 then some (mk d (0, 0, 0) 0 0) else none

def dateUtcL (l : List Nat) : Option F :=
  (dateL l).bind fun d => (timeL l).bind fun t =>
    if lt l 19 90 then (if l.length = 20 then some (mk d t 0 0) else none) else none

def dateUtcMsL (l : List Nat) : Option F :=
  (dateL l).bind fun d => (timeL l).bind fun t => (millisL l).bind fun ms =>
    if lt l 23 90 then (if l.length = 24 then some (mk d t ms 0) else none) else none

def dateOffL (l : List Nat) : Option F :=
  (dateL l).bind fun d => (timeL l).bind fun t => (off l 19).bind fun o =>
    if o.2 = l.length then some (mk d t 0 o.1) else none

def dateOffMsL (l : List Nat) : Option F :=
  (dateL l).bind fun d => (timeL l).bind fun t => (millisL l).bind fun ms =>
    (off l 23).bind fun o => if o.2 = l.length then some (mk d t ms o.1) else none

def formatsL (l : List Nat) : Option F :=
  match dateOnlyL l with
  | some f => some f
  | none =>
    match dateUtcL l with
    | some f => some f
    | none =>
      match dateUtcMsL l with
      | some f => some f
      | none =>
        match dateOffL l with
        | some f => some f
        | none => dateOffMsL l

/-- The kernel's `formats`: the format the bytes at 19 and 23 and the length select. It is
`formatsL` on the strings `checkOffsetLen` accepts (`formatsN_of_formatsL`). -/
def formatsN (l : List Nat) : Option F :=
  if l.length = 10 then dateOnlyL l
  else if lt l 19 90 then dateUtcL l
  else if lt l 19 46 then
    (if lt l 23 90 then dateUtcMsL l else if l.length = 28 then dateOffMsL l else none)
  else if l.length = 24 then dateOffL l else none

/-- `month_days`. -/
def mdays (leap : Bool) (m : Nat) : Nat :=
  if m = 2 then (if leap then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

def buildL (f : F) : Option Int :=
  if f.day > mdays (Cedar.Thm.Datetime.isLeapYear f.year) f.month then none
  else if f.offset < 86400 ∧ -f.offset < 86400 then
    some ((Cedar.Thm.Datetime.epochDays f.year f.month f.day * 86400 + f.hour * 3600 +
      f.minute * 60 + f.second - f.offset) * 1000 + f.milli)
  else none

end DtF

def v3 (t : Std.U32 × Std.U32 × Std.U32) : Nat × Nat × Nat := (t.1.val, t.2.1.val, t.2.2.val)

def fF (f : ext.datetime.Fields) : DtF.F :=
  ⟨f.year.val, f.month.val, f.day.val, f.hour.val, f.minute.val, f.second.val, f.milli.val,
    f.offset.val⟩

theorem uadd_k {x z : Usize} {k : Nat} {y : Usize} (hy : y.val = k) (h : x + y = ok z) :
    z.val = x.val + k := by rw [uadd_ok h, hy]

theorem digit_ok {s : Slice Std.U8} {i : Usize} {o : Option Std.U32}
    (h : ext.datetime.digit s i = ok o) : o.map (·.val) = DtF.dg (nv s) i.val := by
  unfold ext.datetime.digit at h; dsimp only at h
  unfold DtF.dg
  split at h
  · rename_i hlt
    rw [UScalar.lt_equiv] at hlt; simp only [Slice.len_val] at hlt
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hix, rfl⟩ := sindex_eq_ok hx
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have eb := is_digit_ok hb
    simp only [nv, List.getElem?_map, List.getElem?_eq_getElem hix, Option.map_some]
    unfold isDigB at eb; rw [toU8_toNat] at eb
    split at h2
    · rename_i hb'
      subst eb
      obtain ⟨y, hy, h3⟩ := bind_eq_ok h2
      obtain ⟨z, hz, h4⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq] at h4; subst h4
      simp only [decide_eq_true_eq] at hb'
      simp only [hb', and_self, ↓reduceIte]
      have ez := usub_ok hz
      simp only [lift, Result.ok.injEq] at hy; subst hy
      simp only [Option.map_some]
      rw [UScalar.cast_val_eq] at ez
      have : (48#u32).val = 48 := rfl
      have hxb : (s.val[i.val]).val < 2 ^ UScalarTy.U32.numBits := by
        have := (s.val[i.val]).hBounds; simp at this ⊢; omega
      rw [Nat.mod_eq_of_lt hxb] at ez
      simp only [Option.some.injEq]; omega
    · rename_i hb'
      subst eb
      simp only [Result.ok.injEq] at h2; subst h2
      simp only [decide_eq_true_eq] at hb'
      simp only [hb', ↓reduceIte]; rfl
  · rename_i hlt
    rw [UScalar.lt_equiv] at hlt; simp only [Slice.len_val] at hlt
    simp only [Result.ok.injEq] at h; subst h
    have : s.length = s.val.length := rfl
    simp only [nv, List.getElem?_map, List.getElem?_eq_none (show s.val.length ≤ i.val by omega)]
    rfl

theorem num2_ok {s : Slice Std.U8} {i : Usize} {o : Option Std.U32}
    (h : ext.datetime.num2 s i = ok o) : o.map (·.val) = DtF.n2 (nv s) i.val := by
  unfold ext.datetime.num2 at h
  obtain ⟨a, ha, h1⟩ := bind_eq_ok h
  have ea := digit_ok ha
  unfold DtF.n2
  cases a with
  | none => simp only [Result.ok.injEq] at h1; subst h1; simp [← ea]
  | some a =>
    simp only at h1
    obtain ⟨j, hj, h2⟩ := bind_eq_ok h1
    obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
    have eb := digit_ok hb; rw [add1_eq_ok hj] at eb
    cases b with
    | none => simp only [Result.ok.injEq] at h3; subst h3; simp [← ea, ← eb]
    | some b =>
      simp only at h3
      obtain ⟨c, hc, h4⟩ := bind_eq_ok h3
      obtain ⟨d, hd, h5⟩ := bind_eq_ok h4
      simp only [Result.ok.injEq] at h5; subst h5
      simp [← ea, ← eb, uadd_ok hd, umul_ok hc]

theorem num3_ok {s : Slice Std.U8} {i : Usize} {o : Option Std.U32}
    (h : ext.datetime.num3 s i = ok o) : o.map (·.val) = DtF.n3 (nv s) i.val := by
  unfold ext.datetime.num3 at h
  obtain ⟨a, ha, h1⟩ := bind_eq_ok h
  have ea := num2_ok ha
  unfold DtF.n3
  cases a with
  | none => simp only [Result.ok.injEq] at h1; subst h1; simp [← ea]
  | some a =>
    simp only at h1
    obtain ⟨j, hj, h2⟩ := bind_eq_ok h1
    obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
    have eb := digit_ok hb; rw [uadd_k (k := 2) rfl hj] at eb
    cases b with
    | none => simp only [Result.ok.injEq] at h3; subst h3; simp [← ea, ← eb]
    | some b =>
      simp only at h3
      obtain ⟨c, hc, h4⟩ := bind_eq_ok h3
      obtain ⟨d, hd, h5⟩ := bind_eq_ok h4
      simp only [Result.ok.injEq] at h5; subst h5
      simp [← ea, ← eb, uadd_ok hd, umul_ok hc]

theorem num4_ok {s : Slice Std.U8} {i : Usize} {o : Option Std.U32}
    (h : ext.datetime.num4 s i = ok o) : o.map (·.val) = DtF.n4 (nv s) i.val := by
  unfold ext.datetime.num4 at h
  obtain ⟨a, ha, h1⟩ := bind_eq_ok h
  have ea := num2_ok ha
  unfold DtF.n4
  cases a with
  | none => simp only [Result.ok.injEq] at h1; subst h1; simp [← ea]
  | some a =>
    simp only at h1
    obtain ⟨j, hj, h2⟩ := bind_eq_ok h1
    obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
    have eb := num2_ok hb; rw [uadd_k (k := 2) rfl hj] at eb
    cases b with
    | none => simp only [Result.ok.injEq] at h3; subst h3; simp [← ea, ← eb]
    | some b =>
      simp only at h3
      obtain ⟨c, hc, h4⟩ := bind_eq_ok h3
      obtain ⟨d, hd, h5⟩ := bind_eq_ok h4
      simp only [Result.ok.injEq] at h5; subst h5
      simp [← ea, ← eb, uadd_ok hd, umul_ok hc]

theorem lit_ok {s : Slice Std.U8} {i : Usize} {c : Std.U8} {b : Bool}
    (h : ext.datetime.lit s i c = ok b) : b = DtF.lt (nv s) i.val c.val := by
  unfold ext.datetime.lit at h; dsimp only at h
  unfold DtF.lt
  have : s.length = s.val.length := rfl
  split at h
  · rename_i hlt
    rw [UScalar.lt_equiv] at hlt; simp only [Slice.len_val] at hlt
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hix, rfl⟩ := sindex_eq_ok hx
    simp only [Result.ok.injEq] at h1; subst h1
    simp only [nv, List.getElem?_map, List.getElem?_eq_getElem hix, Option.map_some]
    by_cases e : (s.val[i.val]).val = c.val <;> simp [u8_eq_iff, e]
  · rename_i hlt
    rw [UScalar.lt_equiv] at hlt; simp only [Slice.len_val] at hlt
    simp only [Result.ok.injEq] at h; subst h
    simp only [nv, List.getElem?_map, List.getElem?_eq_none (show s.val.length ≤ i.val by omega)]
    rfl

theorem bounded2_ok {s : Slice Std.U8} {i : Usize} {lo hi : Std.U32} {o : Option Std.U32}
    (h : ext.datetime.bounded2 s i lo hi = ok o) :
    o.map (·.val) = DtF.bd2 (nv s) i.val lo.val hi.val := by
  unfold ext.datetime.bounded2 at h
  obtain ⟨a, ha, h1⟩ := bind_eq_ok h
  have ea := num2_ok ha
  unfold DtF.bd2
  cases a with
  | none => simp only [Result.ok.injEq] at h1; subst h1; simp [← ea]
  | some a =>
    simp only at h1
    rw [← ea]
    split at h1 <;> rename_i h2 <;> rw [UScalar.le_equiv] at h2
    · split at h1 <;> rename_i h3 <;> rw [UScalar.le_equiv] at h3 <;>
        simp only [Result.ok.injEq] at h1 <;> subst h1 <;> simp [h2, h3]
    · simp only [Result.ok.injEq] at h1; subst h1; simp; omega

theorem one_or_two_ok {s : Slice Std.U8} {i : Usize} {o : Option (Std.U32 × Usize)}
    (h : ext.datetime.one_or_two s i = ok o) :
    o.map (fun p => (p.1.val, p.2.val)) = DtF.oot (nv s) i.val := by
  unfold ext.datetime.one_or_two at h
  obtain ⟨a, ha, h1⟩ := bind_eq_ok h
  have ea := digit_ok ha
  unfold DtF.oot
  cases a with
  | none => simp only [Result.ok.injEq] at h1; subst h1; simp [← ea]
  | some a =>
    simp only at h1
    obtain ⟨j, hj, h2⟩ := bind_eq_ok h1
    obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
    have ej := add1_eq_ok hj
    have eb := digit_ok hb; rw [ej] at eb
    cases b with
    | none => simp only [Result.ok.injEq] at h3; subst h3; simp [← ea, ← eb, ej]
    | some b =>
      simp only at h3
      obtain ⟨c, hc, h4⟩ := bind_eq_ok h3
      obtain ⟨d, hd, h5⟩ := bind_eq_ok h4
      obtain ⟨k, hk, h6⟩ := bind_eq_ok h5
      simp only [Result.ok.injEq] at h6; subst h6
      simp [← ea, ← eb, uadd_ok hd, umul_ok hc, uadd_k (k := 2) rfl hk]

theorem hcast_u32 {x : Std.U32} : (UScalar.hcast .I64 x).val = (x.val : Int) := by
  have := x.hBounds
  rw [UScalar.hcast_val_eq, Int.bmod_eq_of_le] <;> simp at this ⊢; omega

/-- The two sign branches of `offset_part`. -/
macro "offset_tac" h:ident : tactic => `(tactic| (
    obtain ⟨j, hj, h1⟩ := bind_eq_ok $h
    obtain ⟨a, ha, h2⟩ := bind_eq_ok h1
    have ea := one_or_two_ok ha; rw [add1_eq_ok hj] at ea
    unfold DtF.offAt
    rw [← ea]
    cases a with
    | none => simp only [Result.ok.injEq] at h2; subst h2; rfl
    | some a =>
      obtain ⟨hh, j2⟩ := a
      simp only [uncurry_apply_pair] at h2
      by_cases hgt : hh > 23#u32
      · simp only [hgt, ↓reduceIte, Result.ok.injEq] at h2; subst h2
        rw [gt_iff_lt, UScalar.lt_equiv] at hgt
        have hgt' : 23 < hh.val := hgt
        simp [hgt']
      · simp only [hgt, ↓reduceIte] at h2
        rw [gt_iff_lt, UScalar.lt_equiv] at hgt
        obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
        have eb := one_or_two_ok hb
        simp only [Option.map_some, show ¬ hh.val > 23 from hgt, ↓reduceIte]
        rw [← eb]
        cases b with
        | none => simp only [Result.ok.injEq] at h3; subst h3; rfl
        | some b =>
          obtain ⟨mm, k⟩ := b
          simp only [uncurry_apply_pair] at h3
          by_cases hgt2 : mm > 59#u32
          · simp only [hgt2, ↓reduceIte, Result.ok.injEq] at h3; subst h3
            rw [gt_iff_lt, UScalar.lt_equiv] at hgt2
            have hgt2' : 59 < mm.val := hgt2
            simp [hgt2']
          · simp only [hgt2, ↓reduceIte] at h3
            rw [gt_iff_lt, UScalar.lt_equiv] at hgt2
            simp only [Option.map_some, show ¬ mm.val > 59 from hgt2, ↓reduceIte]
            obtain ⟨c6, h6, h4⟩ := bind_eq_ok h3
            obtain ⟨c7, h7, h5⟩ := bind_eq_ok h4
            obtain ⟨c8, h8, h9⟩ := bind_eq_ok h5
            obtain ⟨c9, h10, h11⟩ := bind_eq_ok h9
            obtain ⟨sc, h12, h13⟩ := bind_eq_ok h11
            simp only [lift, Result.ok.injEq] at h6 h8; subst h6 h8
            have esc : sc.val = ((hh.val * 3600 + mm.val * 60 : Nat) : Int) := by
              rw [iadd_ok h12, imul_ok h7, imul_ok h10, hcast_u32, hcast_u32]; simp
            first
            | (simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h13; subst h13
               simp [esc])
            | (try simp only [↓reduceIte] at h13
               obtain ⟨c10, h14, h15⟩ := bind_eq_ok h13
               simp only [Result.ok.injEq] at h15; subst h15
               simp only [Option.map_some, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
               rw [isub_ok h14, esc]; simp)
))

theorem offset_part_ok {s : Slice Std.U8} {i : Usize} {o : Option (Std.I64 × Usize)}
    (h : ext.datetime.offset_part s i = ok o) :
    o.map (fun p => (p.1.val, p.2.val)) = DtF.off (nv s) i.val := by
  unfold ext.datetime.offset_part at h
  obtain ⟨neg, hneg, h1⟩ := bind_eq_ok h
  have en := lit_ok hneg
  unfold DtF.off
  have e45 : (45#u8).val = 45 := rfl
  have e43 : (43#u8).val = 43 := rfl
  rw [e45] at en
  cases neg
  · rw [← en]; simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have eb := lit_ok hb; rw [e43] at eb; rw [← eb]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h2 ⊢; subst h2; rfl
    · simp only [↓reduceIte] at h2 ⊢; offset_tac h2
  · rw [← en]; simp only [↓reduceIte] at h1 ⊢; offset_tac h1

/-- Rewrite the goal with the pure form of a kernel call, literal arguments as numbers. -/
macro "krw" e:term : tactic => `(tactic| (
  have e := $e; try simp only [UScalar.ofNatCore_val_eq] at e
  rw [← e]))

theorem date_part_ok {s : Slice Std.U8} {o : Option (Std.U32 × Std.U32 × Std.U32)}
    (h : ext.datetime.date_part s = ok o) : o.map v3 = DtF.dateL (nv s) := by
  unfold ext.datetime.date_part at h
  unfold DtF.dateL
  obtain ⟨a, ha, h1⟩ := bind_eq_ok h
  krw num4_ok ha
  cases a with
  | none => simp only [Result.ok.injEq] at h1; subst h1; rfl
  | some y =>
    simp only [Option.map_some, Option.bind_some]
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    krw lit_ok hb
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h2 ⊢; subst h2; rfl
    simp only [↓reduceIte] at h2 ⊢
    obtain ⟨m, hm, h3⟩ := bind_eq_ok h2
    krw bounded2_ok hm
    cases m with
    | none => simp only [Result.ok.injEq] at h3; subst h3; rfl
    | some m =>
    simp only [Option.map_some, Option.bind_some] at h3 ⊢
    obtain ⟨b, hb, h4⟩ := bind_eq_ok h3
    krw lit_ok hb
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h4 ⊢; subst h4; rfl
    simp only [↓reduceIte] at h4 ⊢
    obtain ⟨d, hd, h5⟩ := bind_eq_ok h4
    krw bounded2_ok hd
    cases d with
    | none => simp only [Result.ok.injEq] at h5; subst h5; rfl
    | some d => simp only [Result.ok.injEq] at h5; subst h5; rfl

theorem time_part_ok {s : Slice Std.U8} {o : Option (Std.U32 × Std.U32 × Std.U32)}
    (h : ext.datetime.time_part s = ok o) : o.map v3 = DtF.timeL (nv s) := by
  unfold ext.datetime.time_part at h
  unfold DtF.timeL
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  krw lit_ok hb
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h1 ⊢; subst h1; rfl
  simp only [↓reduceIte] at h1 ⊢
  obtain ⟨a, ha, h2⟩ := bind_eq_ok h1
  krw bounded2_ok ha
  cases a with
  | none => simp only [Result.ok.injEq] at h2; subst h2; rfl
  | some hr =>
  simp only [Option.map_some, Option.bind_some] at h2 ⊢
  obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
  krw lit_ok hb
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h3 ⊢; subst h3; rfl
  simp only [↓reduceIte] at h3 ⊢
  obtain ⟨m, hm, h4⟩ := bind_eq_ok h3
  krw bounded2_ok hm
  cases m with
  | none => simp only [Result.ok.injEq] at h4; subst h4; rfl
  | some m =>
  simp only [Option.map_some, Option.bind_some] at h4 ⊢
  obtain ⟨b, hb, h5⟩ := bind_eq_ok h4
  krw lit_ok hb
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h5 ⊢; subst h5; rfl
  simp only [↓reduceIte] at h5 ⊢
  obtain ⟨sc, hsc, h6⟩ := bind_eq_ok h5
  krw bounded2_ok hsc
  cases sc with
  | none => simp only [Result.ok.injEq] at h6; subst h6; rfl
  | some sc => simp only [Result.ok.injEq] at h6; subst h6; rfl

theorem millis_part_ok {s : Slice Std.U8} {o : Option Std.U32}
    (h : ext.datetime.millis_part s = ok o) : o.map (·.val) = DtF.millisL (nv s) := by
  unfold ext.datetime.millis_part at h
  unfold DtF.millisL
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  krw lit_ok hb
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h1 ⊢; subst h1; rfl
  simp only [↓reduceIte] at h1 ⊢
  exact num3_ok h1

theorem fields_of_ok {d t : Std.U32 × Std.U32 × Std.U32} {ms : Std.U32} {o : Std.I64}
    {f : ext.datetime.Fields} (h : ext.datetime.fields_of d t ms o = ok f) :
    fF f = DtF.mk (v3 d) (v3 t) ms.val o.val := by
  unfold ext.datetime.fields_of at h
  obtain ⟨d1, d2, d3⟩ := d; obtain ⟨t1, t2, t3⟩ := t
  simp only [uncurry_apply_pair, Result.ok.injEq] at h; subst h; rfl

theorem len_eq_iff {α} (s : Slice α) (n : Usize) :
    Slice.len s = n ↔ s.val.length = n.val := by
  rw [u8_eq_iff, Slice.len_val]

theorem nv_len (s : Slice Std.U8) : (nv s).length = s.val.length := by simp [nv]

/-- The end of a format: the length test, then `fields_of`. -/
theorem fmt_end {s : Slice Std.U8} {n : Usize} {k : Nat} (hn : n.val = k)
    {d t : Std.U32 × Std.U32 × Std.U32} {ms : Std.U32} {off : Std.I64} {o : Option ext.datetime.Fields}
    (h : (if Slice.len s = n then do
            let f ← ext.datetime.fields_of d t ms off
            ok (some f)
          else ok none : Result (Option ext.datetime.Fields)) = ok o) :
    o.map fF = if (nv s).length = k then some (DtF.mk (v3 d) (v3 t) ms.val off.val) else none := by
  rw [nv_len, ← hn]
  split at h
  · rename_i e; rw [len_eq_iff] at e
    obtain ⟨f, hf, h2⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h2; subst h2
    simp [e, fields_of_ok hf]
  · rename_i e; rw [len_eq_iff] at e
    simp only [Result.ok.injEq] at h; subst h
    simp [e]

theorem date_only_ok {s : Slice Std.U8} {o : Option ext.datetime.Fields}
    (h : ext.datetime.date_only s = ok o) : o.map fF = DtF.dateOnlyL (nv s) := by
  unfold ext.datetime.date_only at h
  unfold DtF.dateOnlyL
  obtain ⟨d, hd, h1⟩ := bind_eq_ok h
  krw date_part_ok hd
  cases d with
  | none => simp only [Result.ok.injEq] at h1; subst h1; rfl
  | some d =>
  simp only [Option.map_some, Option.bind_some] at h1 ⊢
  exact fmt_end rfl h1

theorem date_utc_ok {s : Slice Std.U8} {o : Option ext.datetime.Fields}
    (h : ext.datetime.date_utc s = ok o) : o.map fF = DtF.dateUtcL (nv s) := by
  unfold ext.datetime.date_utc at h
  unfold DtF.dateUtcL
  obtain ⟨d, hd, h1⟩ := bind_eq_ok h
  krw date_part_ok hd
  cases d with
  | none => simp only [Result.ok.injEq] at h1; subst h1; rfl
  | some d =>
  simp only [Option.map_some, Option.bind_some] at h1 ⊢
  obtain ⟨t, ht, h2⟩ := bind_eq_ok h1
  krw time_part_ok ht
  cases t with
  | none => simp only [Result.ok.injEq] at h2; subst h2; rfl
  | some t =>
  simp only [Option.map_some, Option.bind_some] at h2 ⊢
  obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
  krw lit_ok hb
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h3 ⊢; subst h3; rfl
  simp only [↓reduceIte] at h3 ⊢
  exact fmt_end rfl h3

theorem date_utc_millis_ok {s : Slice Std.U8} {o : Option ext.datetime.Fields}
    (h : ext.datetime.date_utc_millis s = ok o) : o.map fF = DtF.dateUtcMsL (nv s) := by
  unfold ext.datetime.date_utc_millis at h
  unfold DtF.dateUtcMsL
  obtain ⟨d, hd, h1⟩ := bind_eq_ok h
  krw date_part_ok hd
  cases d with
  | none => simp only [Result.ok.injEq] at h1; subst h1; rfl
  | some d =>
  simp only [Option.map_some, Option.bind_some] at h1 ⊢
  obtain ⟨t, ht, h2⟩ := bind_eq_ok h1
  krw time_part_ok ht
  cases t with
  | none => simp only [Result.ok.injEq] at h2; subst h2; rfl
  | some t =>
  simp only [Option.map_some, Option.bind_some] at h2 ⊢
  obtain ⟨ms, hms, h3⟩ := bind_eq_ok h2
  krw millis_part_ok hms
  cases ms with
  | none => simp only [Result.ok.injEq] at h3; subst h3; rfl
  | some ms =>
  simp only [Option.map_some, Option.bind_some] at h3 ⊢
  obtain ⟨b, hb, h4⟩ := bind_eq_ok h3
  krw lit_ok hb
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h4 ⊢; subst h4; rfl
  simp only [↓reduceIte] at h4 ⊢
  exact fmt_end rfl h4

/-- The end of an offset format: the offset, the end test, then `fields_of`. -/
theorem fmt_off_end {s : Slice Std.U8} {k : Usize}
    {d t : Std.U32 × Std.U32 × Std.U32} {ms : Std.U32} {o : Option ext.datetime.Fields}
    (h : (do
          let o2 ← ext.datetime.offset_part s k
          match o2 with
          | none => ok none
          | some o3 =>
            let (i, i1) := o3
            let i2 := Slice.len s
            if i1 = i2 then do
              let f ← ext.datetime.fields_of d t ms i
              ok (some f)
            else ok none : Result (Option ext.datetime.Fields)) = ok o) :
    o.map fF = (DtF.off (nv s) k.val).bind fun p =>
      if p.2 = (nv s).length then some (DtF.mk (v3 d) (v3 t) ms.val p.1) else none := by
  obtain ⟨a, ha, h1⟩ := bind_eq_ok h
  rw [← offset_part_ok ha]
  cases a with
  | none => simp only [Result.ok.injEq] at h1; subst h1; rfl
  | some a =>
  obtain ⟨off, j⟩ := a
  simp only [uncurry_apply_pair] at h1
  simp only [Option.map_some, Option.bind_some, nv_len]
  split at h1
  · rename_i e; have e' := congrArg UScalar.val e; rw [Slice.len_val] at e'
    obtain ⟨f, hf, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    simp [e', fields_of_ok hf]
  · rename_i e
    have e' : j.val ≠ s.val.length := fun x => e (by rw [u8_eq_iff, Slice.len_val]; exact x)
    simp only [Result.ok.injEq] at h1; subst h1
    simp [e']

theorem date_offset_ok {s : Slice Std.U8} {o : Option ext.datetime.Fields}
    (h : ext.datetime.date_offset s = ok o) : o.map fF = DtF.dateOffL (nv s) := by
  unfold ext.datetime.date_offset at h
  unfold DtF.dateOffL
  obtain ⟨d, hd, h1⟩ := bind_eq_ok h
  krw date_part_ok hd
  cases d with
  | none => simp only [Result.ok.injEq] at h1; subst h1; rfl
  | some d =>
  simp only [Option.map_some, Option.bind_some] at h1 ⊢
  obtain ⟨t, ht, h2⟩ := bind_eq_ok h1
  krw time_part_ok ht
  cases t with
  | none => simp only [Result.ok.injEq] at h2; subst h2; rfl
  | some t =>
  simp only [Option.map_some, Option.bind_some] at h2 ⊢
  exact fmt_off_end h2

theorem date_offset_millis_ok {s : Slice Std.U8} {o : Option ext.datetime.Fields}
    (h : ext.datetime.date_offset_millis s = ok o) : o.map fF = DtF.dateOffMsL (nv s) := by
  unfold ext.datetime.date_offset_millis at h
  unfold DtF.dateOffMsL
  obtain ⟨d, hd, h1⟩ := bind_eq_ok h
  krw date_part_ok hd
  cases d with
  | none => simp only [Result.ok.injEq] at h1; subst h1; rfl
  | some d =>
  simp only [Option.map_some, Option.bind_some] at h1 ⊢
  obtain ⟨t, ht, h2⟩ := bind_eq_ok h1
  krw time_part_ok ht
  cases t with
  | none => simp only [Result.ok.injEq] at h2; subst h2; rfl
  | some t =>
  simp only [Option.map_some, Option.bind_some] at h2 ⊢
  obtain ⟨ms, hms, h3⟩ := bind_eq_ok h2
  krw millis_part_ok hms
  cases ms with
  | none => simp only [Result.ok.injEq] at h3; subst h3; rfl
  | some ms =>
  simp only [Option.map_some, Option.bind_some] at h3 ⊢
  exact fmt_off_end h3

theorem formats_ok {s : Slice Std.U8} {o : Option ext.datetime.Fields}
    (h : ext.datetime.formats s = ok o) : o.map fF = DtF.formatsN (nv s) := by
  unfold ext.datetime.formats at h
  unfold DtF.formatsN
  dsimp only at h
  rw [nv_len]
  split at h
  · rename_i e; rw [len_eq_iff] at e
    rw [ite_eq_left (by simpa using e)]; exact date_only_ok h
  rename_i e; rw [len_eq_iff] at e
  rw [ite_eq_right (by simpa using e)]
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  have eb := lit_ok hb
  rw [show (90#u8).val = 90 from rfl, show (19#usize).val = 19 from rfl] at eb
  rw [← eb]
  cases b
  swap; · simp only [↓reduceIte] at h1 ⊢; exact date_utc_ok h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
  obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
  have eb1 := lit_ok hb1
  rw [show (46#u8).val = 46 from rfl, show (19#usize).val = 19 from rfl] at eb1
  rw [← eb1]
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    split at h2
    · rename_i e2; rw [len_eq_iff] at e2
      rw [ite_eq_left (by simpa using e2)]; exact date_offset_ok h2
    · rename_i e2; rw [len_eq_iff] at e2
      rw [ite_eq_right (by simpa using e2)]; simp only [Result.ok.injEq] at h2; subst h2; rfl
  simp only [↓reduceIte] at h2 ⊢
  obtain ⟨b2, hb2, h3⟩ := bind_eq_ok h2
  have eb2 := lit_ok hb2
  rw [show (90#u8).val = 90 from rfl, show (23#usize).val = 23 from rfl] at eb2
  rw [← eb2]
  cases b2
  swap; · simp only [↓reduceIte] at h3 ⊢; exact date_utc_millis_ok h3
  simp only [Bool.false_eq_true, ↓reduceIte] at h3 ⊢
  split at h3
  · rename_i e3; rw [len_eq_iff] at e3
    rw [ite_eq_left (by simpa using e3)]; exact date_offset_millis_ok h3
  · rename_i e3; rw [len_eq_iff] at e3
    rw [ite_eq_right (by simpa using e3)]; simp only [Result.ok.injEq] at h3; subst h3; rfl

theorem idiv_ok {ty} {x y z : IScalar ty} (hy : y.val ≠ 0) (hm : y.val ≠ -1) (h : x / y = ok z) :
    z.val = Int.tdiv x.val y.val := by
  obtain ⟨w, hw, e⟩ := IScalar.div_spec hy (fun c => hm c.2)
  rw [h, Result.ok.injEq] at hw; subst hw; exact e

theorem umod_ok {ty} {x y z : UScalar ty} (hy : y.val ≠ 0) (h : x % y = ok z) :
    z.val = x.val % y.val := by
  have := UScalar.rem_spec x hy
  rw [h, WP.spec_ok] at this; exact this

theorem is_leap_ok {y : Std.U32} {b : Bool} (h : ext.datetime.is_leap y = ok b) :
    b = Cedar.Thm.Datetime.isLeapYear y.val := by
  unfold ext.datetime.is_leap at h
  unfold Cedar.Thm.Datetime.isLeapYear
  obtain ⟨a, ha, h1⟩ := bind_eq_ok h
  have ea := umod_ok (by decide) ha
  have e4 : (4#u32).val = 4 := rfl
  rw [e4] at ea
  split at h1
  · rename_i e; rw [u8_eq_iff] at e
    have e0 : y.val % 4 = 0 := by rw [← ea, e]; rfl
    obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
    have ec := umod_ok (by decide) hc
    have e100 : (100#u32).val = 100 := rfl
    rw [e100] at ec
    split at h2
    · rename_i e'
      have : y.val % 100 ≠ 0 := by
        intro x
        have : c = 0#u32 := by rw [u8_eq_iff, ec, x]; rfl
        simp [this] at e'
      simp only [Result.ok.injEq] at h2; subst h2
      simp [e0, this]
    · rename_i e'
      have hc0 : c = 0#u32 := by rw [u8_eq_iff]; simpa using e'
      have : y.val % 100 = 0 := by rw [← ec, hc0]; rfl
      obtain ⟨d, hd, h3⟩ := bind_eq_ok h2
      have ed := umod_ok (by decide) hd
      have e400 : (400#u32).val = 400 := rfl
      rw [e400] at ed
      simp only [Result.ok.injEq] at h3; subst h3
      simp only [e0, this, u8_eq_iff, ed]
      by_cases e : y.val % 400 = 0 <;> simp [e]
  · rename_i e
    have : y.val % 4 ≠ 0 := by intro x; apply e; rw [u8_eq_iff, ea, x]; rfl
    simp only [Result.ok.injEq] at h1; subst h1
    simp [this]

theorem month_days_ok {leap : Bool} {m : Std.U32} {r : Std.U32}
    (h : ext.datetime.month_days leap m = ok r) : r.val = DtF.mdays leap m.val := by
  unfold ext.datetime.month_days at h
  unfold DtF.mdays
  simp only [u8_eq_iff] at h
  have e2 : (2#u32).val = 2 := rfl
  have e4 : (4#u32).val = 4 := rfl
  have e6 : (6#u32).val = 6 := rfl
  have e9 : (9#u32).val = 9 := rfl
  have e11 : (11#u32).val = 11 := rfl
  rw [e2, e4, e6, e9, e11] at h
  by_cases h2 : m.val = 2
  · simp only [h2, ↓reduceIte] at h ⊢
    cases leap <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h ⊢ <;>
      subst h <;> rfl
  · simp only [h2, ↓reduceIte] at h ⊢
    by_cases h4 : m.val = 4 ∨ m.val = 6 ∨ m.val = 9 ∨ m.val = 11
    · rw [ite_eq_left h4]
      rcases h4 with h4 | h4 | h4 | h4 <;> simp [h4] at h <;> subst h <;> rfl
    · rw [ite_eq_right h4]
      simp only [not_or] at h4
      simp only [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, ↓reduceIte, Result.ok.injEq] at h
      subst h; rfl

theorem udiv_ok {ty} {x y z : UScalar ty} (hy : y.val ≠ 0) (h : x / y = ok z) :
    z.val = x.val / y.val := by
  obtain ⟨w, hw, e⟩ := UScalar.div_spec x hy
  rw [h, Result.ok.injEq] at hw; subst hw; exact e

set_option maxHeartbeats 800000 in
theorem to_epoch_day_ok {y m d : Std.U32} {r : Std.I64}
    (h : ext.datetime.to_epoch_day y m d = ok r) :
    r.val = Cedar.Thm.Datetime.epochDays y.val m.val d.val := by
  unfold ext.datetime.to_epoch_day at h
  unfold Cedar.Thm.Datetime.epochDays
  obtain ⟨yy, hyy, h1⟩ := bind_eq_ok h
  obtain ⟨era, hera, h2⟩ := bind_eq_ok h1
  obtain ⟨c1, hc1, h3⟩ := bind_eq_ok h2
  obtain ⟨yoe, hyoe, h4⟩ := bind_eq_ok h3
  obtain ⟨mp, hmp, h5⟩ := bind_eq_ok h4
  obtain ⟨i1, hi1, h6⟩ := bind_eq_ok h5
  obtain ⟨i2, hi2, h7⟩ := bind_eq_ok h6
  obtain ⟨i3, hi3, h8⟩ := bind_eq_ok h7
  obtain ⟨i4, hi4, h9⟩ := bind_eq_ok h8
  obtain ⟨doy, hdoy, h10⟩ := bind_eq_ok h9
  obtain ⟨i5, hi5, h11⟩ := bind_eq_ok h10
  obtain ⟨i6, hi6, h12⟩ := bind_eq_ok h11
  obtain ⟨i7, hi7, h13⟩ := bind_eq_ok h12
  obtain ⟨i8, hi8, h14⟩ := bind_eq_ok h13
  obtain ⟨i9, hi9, h15⟩ := bind_eq_ok h14
  obtain ⟨doe, hdoe, h16⟩ := bind_eq_ok h15
  obtain ⟨i10, hi10, h17⟩ := bind_eq_ok h16
  obtain ⟨i11, hi11, h18⟩ := bind_eq_ok h17
  obtain ⟨i12, hi12, h19⟩ := bind_eq_ok h18
  obtain ⟨i13, hi13, h20⟩ := bind_eq_ok h19
  have e2 : (2#u32).val = 2 := rfl
  have e3 : (3#u32).val = 3 := rfl
  have e9 : (9#u32).val = 9 := rfl
  have e399 : (399#u32).val = 399 := rfl
  have e400 : (400#u32).val = 400 := rfl
  have eyy : yy.val = if 2 < m.val then y.val + 400 else y.val + 399 := by
    split at hyy
    · rename_i hm; rw [gt_iff_lt, UScalar.lt_equiv, e2] at hm
      rw [ite_eq_left hm, uadd_ok hyy, e400]
    · rename_i hm; rw [gt_iff_lt, UScalar.lt_equiv, e2] at hm
      rw [ite_eq_right hm, uadd_ok hyy, e399]
  have emp : mp.val = if 2 < m.val then m.val - 3 else m.val + 9 := by
    split at hmp
    · rename_i hm; rw [gt_iff_lt, UScalar.lt_equiv, e2] at hm
      rw [ite_eq_left hm]; have := usub_ok hmp; omega
    · rename_i hm; rw [gt_iff_lt, UScalar.lt_equiv, e2] at hm
      rw [ite_eq_right hm, uadd_ok hmp, e9]
  have eera := udiv_ok (by decide) hera
  have ec1 := umul_ok hc1
  have eyoe := usub_ok hyoe
  have ei1 := umul_ok hi1
  have ei2 := uadd_ok hi2
  have ei3 := udiv_ok (by decide) hi3
  have ei4 := uadd_ok hi4
  have edoy := usub_ok hdoy
  have ei5 := umul_ok hi5
  have ei6 := udiv_ok (by decide) hi6
  have ei7 := uadd_ok hi7
  have ei8 := udiv_ok (by decide) hi8
  have ei9 := usub_ok hi9
  have edoe := uadd_ok hdoe
  simp only [lift, Result.ok.injEq] at hi10 hi12; subst hi10 hi12
  rw [isub_ok h20, iadd_ok hi13, imul_ok hi11, hcast_u32, hcast_u32]
  clear h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 hyy hera hc1 hyoe hmp hi1 hi2 hi3 hi4 hdoy hi5 hi6 hi7 hi8 hi9 hdoe hi11 hi13
  have e153 : (153#u32).val = 153 := rfl
  have e365 : (365#u32).val = 365 := rfl
  have e4 : (4#u32).val = 4 := rfl
  have e5 : (5#u32).val = 5 := rfl
  have e100 : (100#u32).val = 100 := rfl
  have e1 : (1#u32).val = 1 := rfl
  have e146097 : (146097#i64).val = 146097 := rfl
  have e865565 : (865565#i64).val = 865565 := rfl
  simp only [e2, e1, e4, e5, e100, e153, e365, e400, e146097, e865565] at eera ec1 ei1 ei2 ei3 edoy ei5 ei6 ei8 ⊢
  by_cases hm : 2 < m.val
  · have hmI : (m.val : Int) > 2 := by omega
    simp only [hm, ↓reduceIte] at eyy emp
    simp only [hmI, ↓reduceIte, ge_iff_le, Int.natCast_nonneg]
    simp (disch := omega) only [Int.tdiv_eq_ediv]
    omega
  · have hmI : ¬ (m.val : Int) > 2 := by omega
    simp only [hm, ↓reduceIte] at eyy emp
    simp only [hmI, ↓reduceIte]
    by_cases hy0 : y.val = 0
    · rw [hy0] at eyy ⊢
      simp (disch := omega) only [Int.tdiv_eq_ediv]
      simp
      omega
    · have : (0 : Int) ≤ (y.val : Int) - 1 := by omega
      simp only [ge_iff_le, this, ↓reduceIte]
      simp (disch := omega) only [Int.tdiv_eq_ediv]
      omega

theorem build_ok {f : ext.datetime.Fields} {o : Option Std.I64} (h : ext.datetime.build f = ok o) :
    o.map (·.val) = DtF.buildL (fF f) := by
  unfold ext.datetime.build at h
  unfold DtF.buildL
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  obtain ⟨n, hn, h2⟩ := bind_eq_ok h1
  have en := month_days_ok hn
  rw [is_leap_ok hb] at en
  split at h2
  · rename_i hd; rw [gt_iff_lt, UScalar.lt_equiv] at hd
    simp only [Result.ok.injEq] at h2; subst h2
    have : (fF f).day > DtF.mdays (Cedar.Thm.Datetime.isLeapYear (fF f).year) (fF f).month := by
      simp only [fF]; omega
    simp only [this, ↓reduceIte, Option.map_none]
  · rename_i hd; rw [gt_iff_lt, UScalar.lt_equiv] at hd
    have : ¬ (fF f).day > DtF.mdays (Cedar.Thm.Datetime.isLeapYear (fF f).year) (fF f).month := by
      simp only [fF]; omega
    simp only [this, ↓reduceIte]
    have eM : ext.datetime.MAX_OFFSET_SECONDS.val = 86400 := by
      unfold ext.datetime.MAX_OFFSET_SECONDS; rfl
    split at h2
    · rename_i ho; rw [IScalar.lt_equiv, eM] at ho
      obtain ⟨c, hc, h3⟩ := bind_eq_ok h2
      have ec := isub_ok hc
      split at h3
      · rename_i ho2; rw [IScalar.lt_equiv, eM, ec] at ho2
        have : (fF f).offset < 86400 ∧ -(fF f).offset < 86400 := ⟨ho, by simp only [fF]; simpa using ho2⟩
        simp only [this, and_self, ↓reduceIte]
        obtain ⟨days, hdays, h4⟩ := bind_eq_ok h3
        obtain ⟨c2, hc2, h5⟩ := bind_eq_ok h4
        obtain ⟨c3, hc3, h6⟩ := bind_eq_ok h5
        obtain ⟨c4, hc4, h7⟩ := bind_eq_ok h6
        obtain ⟨c5, hc5, h8⟩ := bind_eq_ok h7
        obtain ⟨c6, hc6, h9⟩ := bind_eq_ok h8
        obtain ⟨c7, hc7, h10⟩ := bind_eq_ok h9
        obtain ⟨c8, hc8, h11⟩ := bind_eq_ok h10
        obtain ⟨c9, hc9, h12⟩ := bind_eq_ok h11
        obtain ⟨c10, hc10, h13⟩ := bind_eq_ok h12
        obtain ⟨sc, hsc, h14⟩ := bind_eq_ok h13
        obtain ⟨c11, hc11, h15⟩ := bind_eq_ok h14
        obtain ⟨c12, hc12, h16⟩ := bind_eq_ok h15
        obtain ⟨c13, hc13, h17⟩ := bind_eq_ok h16
        simp only [lift, Result.ok.injEq] at hc3 hc6 hc9 hc12 h17; subst hc3 hc6 hc9 hc12 h17
        simp only [Option.map_some, Option.some.injEq, fF]
        rw [iadd_ok hc13, imul_ok hc11, isub_ok hsc, iadd_ok hc10, iadd_ok hc8, imul_ok hc7,
          iadd_ok hc5, imul_ok hc4, imul_ok hc2, to_epoch_day_ok hdays, hcast_u32, hcast_u32,
          hcast_u32, hcast_u32]
        rfl
      · rename_i ho2; rw [IScalar.lt_equiv, eM, ec] at ho2
        simp only [Result.ok.injEq] at h3; subst h3
        have : ¬ ((fF f).offset < 86400 ∧ -(fF f).offset < 86400) := by
          have : (0#i64).val = 0 := rfl
          simp only [fF]; omega
        simp only [this, ↓reduceIte, Option.map_none]
    · rename_i ho; rw [IScalar.lt_equiv, eM] at ho
      simp only [Result.ok.injEq] at h2; subst h2
      have : ¬ ((fF f).offset < 86400 ∧ -(fF f).offset < 86400) := by
        simp only [fF]; omega
      simp only [this, ↓reduceIte, Option.map_none]

/-! ### `buildL` on grammar components -/

open Cedar.Thm.Datetime in
/-- The fields the formats read from the rendering of `c`. -/
def Fc (c : DatetimeComponents) : DtF.F :=
  match c.time with
  | none => ⟨String.natOf c.date.year, String.natOf c.date.month, String.natOf c.date.day, 0, 0, 0, 0, 0⟩
  | some tp =>
    ⟨String.natOf c.date.year, String.natOf c.date.month, String.natOf c.date.day, String.natOf tp.time.hours,
      String.natOf tp.time.minutes, String.natOf tp.time.seconds,
      (match tp.millis with | none => 0 | some sss => String.natOf sss), tp.zone.offsetSeconds⟩

theorem mdays_eq (y m : Nat) :
    DtF.mdays (Cedar.Thm.Datetime.isLeapYear y) m = Cedar.Thm.Datetime.daysInMonth y m := by
  unfold DtF.mdays Cedar.Thm.Datetime.daysInMonth
  by_cases h2 : m = 2
  · subst h2; simp
  · by_cases h : m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11
    · rcases h with h | h | h | h <;> subst h <;> simp
    · simp only [h2, ↓reduceIte, h]
      simp only [not_or] at h
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2, h2]

open Cedar.Thm.Datetime in
/-- The offset of a zone whose hours and minutes are in bounds is below a day. -/
theorem offset_lt (z : Zone) (h : z.constraintsWf) :
    z.offsetSeconds < 86400 ∧ -z.offsetSeconds < 86400 := by
  cases z with
  | utc => simp [Zone.offsetSeconds]
  | offset o =>
    simp only [Zone.constraintsWf, OffsetComponents.constraintsWf] at h
    simp only [Zone.offsetSeconds, OffsetComponents.seconds]
    split <;> omega

open Cedar.Thm.Datetime in
/-- With the zone in bounds, `buildL` of the fields of `c` is `c.toMillis` when the day is in
its month, `none` otherwise. -/
theorem buildL_Fc (c : DatetimeComponents)
    (hz : match c.time with | none => True | some tp => tp.zone.constraintsWf) :
    DtF.buildL (Fc c) =
      if String.natOf c.date.day ≤ daysInMonth (String.natOf c.date.year) (String.natOf c.date.month)
      then some c.toMillis else none := by
  unfold DtF.buildL Fc DatetimeComponents.toMillis DateComponents.toMillis
  cases ht : c.time with
  | none =>
    simp only [mdays_eq]
    by_cases hd : String.natOf c.date.day ≤ daysInMonth (String.natOf c.date.year) (String.natOf c.date.month)
    · simp only [gt_iff_lt, Nat.not_lt.2 hd, ↓reduceIte, hd]
      simp; ring
    · simp only [gt_iff_lt, Nat.lt_of_not_le hd, ↓reduceIte, hd]
  | some tp =>
    rw [ht] at hz
    simp only [mdays_eq]
    have ho := offset_lt tp.zone hz
    by_cases hd : String.natOf c.date.day ≤ daysInMonth (String.natOf c.date.year) (String.natOf c.date.month)
    · simp only [gt_iff_lt, Nat.not_lt.2 hd, ↓reduceIte, hd, ho, and_self]
      simp only [TimePart.toMillis, Option.some.injEq]
      cases tp.millis <;> simp <;> ring
    · simp only [gt_iff_lt, Nat.lt_of_not_le hd, ↓reduceIte, hd]


/-! ### The formats on the rendering of grammar components -/

theorem daysInMonth_le_31 (y m : Nat) : Cedar.Thm.Datetime.daysInMonth y m ≤ 31 := by
  unfold Cedar.Thm.Datetime.daysInMonth; split
  · omega
  · split
    · split <;> omega
    · omega

theorem natOf_digits {s : String} {cs : List Char} (h : s.toList = cs)
    (hd : ∀ c ∈ cs, c.isDigit = true) (hne : cs ≠ []) :
    String.natOf s = Nat.ofDigitChars 10 cs 0 := by
  unfold String.natOf
  rw [toNat?'_eq, h]; unfold natL; rw [ite_eq_left ⟨hne, hd⟩]; rfl

theorem fd_list {n : Nat} {s : String} (h : String.IsFixedDigits n s) :
    s.toList.length = n ∧ ∀ c ∈ s.toList, c.isDigit = true := by
  obtain ⟨⟨_, hall⟩, hl⟩ := h
  exact ⟨by rw [String.length_toList]; exact hl, hall⟩

/-- A digit: its code is between 48 and 57. -/
abbrev Dg (c : Char) : Prop := 48 ≤ c.toNat ∧ c.toNat ≤ 57

theorem fd2 {s : String} (h : String.IsFixedDigits 2 s) : ∃ a b, s.toList = [a, b] ∧ Dg a ∧ Dg b ∧
    String.natOf s = (a.toNat - 48) * 10 + (b.toNat - 48) := by
  obtain ⟨hl, hall⟩ := fd_list h
  match e : s.toList, hl with
  | [a, b], _ =>
    rw [e] at hall
    refine ⟨a, b, rfl, (isDigit_iff _).1 (hall a (by simp)), (isDigit_iff _).1 (hall b (by simp)), ?_⟩
    rw [natOf_digits e hall (by simp)]; simp [Nat.ofDigitChars]; omega

theorem fd3 {s : String} (h : String.IsFixedDigits 3 s) : ∃ a b c, s.toList = [a, b, c] ∧
    Dg a ∧ Dg b ∧ Dg c ∧
    String.natOf s = ((a.toNat - 48) * 10 + (b.toNat - 48)) * 10 + (c.toNat - 48) := by
  obtain ⟨hl, hall⟩ := fd_list h
  match e : s.toList, hl with
  | [a, b, c], _ =>
    rw [e] at hall
    refine ⟨a, b, c, rfl, (isDigit_iff _).1 (hall a (by simp)), (isDigit_iff _).1 (hall b (by simp)),
      (isDigit_iff _).1 (hall c (by simp)), ?_⟩
    rw [natOf_digits e hall (by simp)]; simp [Nat.ofDigitChars]; omega

theorem fd4 {s : String} (h : String.IsFixedDigits 4 s) : ∃ a b c d, s.toList = [a, b, c, d] ∧
    Dg a ∧ Dg b ∧ Dg c ∧ Dg d ∧
    String.natOf s = ((a.toNat - 48) * 10 + (b.toNat - 48)) * 100 +
      ((c.toNat - 48) * 10 + (d.toNat - 48)) := by
  obtain ⟨hl, hall⟩ := fd_list h
  match e : s.toList, hl with
  | [a, b, c, d], _ =>
    rw [e] at hall
    refine ⟨a, b, c, d, rfl, (isDigit_iff _).1 (hall a (by simp)), (isDigit_iff _).1 (hall b (by simp)),
      (isDigit_iff _).1 (hall c (by simp)), (isDigit_iff _).1 (hall d (by simp)), ?_⟩
    rw [natOf_digits e hall (by simp)]; simp [Nat.ofDigitChars]; ring

open Cedar.Thm.Datetime in
theorem formatsL_dateOnly (d : DateComponents) (hs : d.syntaxWf) (hc : d.constraintsWf) :
    DtF.formatsL ((DatetimeComponents.asString ⟨d, none⟩).toList.map Char.toNat) =
      some (Fc ⟨d, none⟩) := by
  obtain ⟨hy, hm, hd⟩ := hs
  obtain ⟨y0, y1, y2, y3, ey, gy0, gy1, gy2, gy3, ny⟩ := fd4 hy
  obtain ⟨m0, m1, em, gm0, gm1, nm⟩ := fd2 hm
  obtain ⟨d0, d1, ed, gd0, gd1, nd⟩ := fd2 hd
  unfold DateComponents.constraintsWf at hc
  simp only [Fc, DatetimeComponents.asString, DateComponents.asString, String.toList_append, ey, em, ed]
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have c5 := daysInMonth_le_31 (String.natOf d.year) (String.natOf d.month)
  simp [DtF.formatsL, DtF.dateOnlyL, DtF.dateL, DtF.n4, DtF.n2, DtF.dg, DtF.lt, DtF.bd2, DtF.mk,
    gy0, gy1, gy2, gy3, gm0, gm1, gd0, gd1]
  simp only [← ny, ← nm, ← nd]
  simp [c1, c2, c3, show String.natOf d.day ≤ 31 by omega]

open Cedar.Thm.Datetime in
theorem formatsL_time (d : DateComponents) (tp : TimePart) (hs : d.syntaxWf) (hc : d.constraintsWf)
    (hts : tp.syntaxWf) (htc : tp.constraintsWf) :
    DtF.formatsL ((DatetimeComponents.asString ⟨d, some tp⟩).toList.map Char.toNat) =
      some (Fc ⟨d, some tp⟩) := by
  obtain ⟨hy, hm, hd⟩ := hs
  obtain ⟨y0, y1, y2, y3, ey, gy0, gy1, gy2, gy3, ny⟩ := fd4 hy
  obtain ⟨m0, m1, em, gm0, gm1, nm⟩ := fd2 hm
  obtain ⟨d0, d1, ed, gd0, gd1, nd⟩ := fd2 hd
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have c5 := daysInMonth_le_31 (String.natOf d.year) (String.natOf d.month)
  have c6 : String.natOf d.day ≤ 31 := by omega
  obtain ⟨tm, ms, z⟩ := tp
  obtain ⟨⟨hh, hmi, hse⟩, hms, hz⟩ := hts
  obtain ⟨⟨ch, cmi, cse⟩, hzc⟩ := htc
  obtain ⟨h0, h1, eh, gh0, gh1, nh⟩ := fd2 hh
  obtain ⟨i0, i1, ei, gi0, gi1, ni⟩ := fd2 hmi
  obtain ⟨s0, s1, es, gs0, gs1, ns⟩ := fd2 hse
  simp only at ch cmi cse
  cases ms with
  | none =>
    cases z with
    | utc =>
      simp only [Fc, DatetimeComponents.asString, DateComponents.asString, TimePart.asString,
        TimeComponents.asString, Zone.asString, String.toList_append, ey, em, ed, eh, ei, es]
      simp [DtF.formatsL, DtF.dateOnlyL, DtF.dateUtcL, DtF.dateL, DtF.timeL, DtF.n4, DtF.n2,
        DtF.dg, DtF.lt, DtF.bd2, DtF.mk, gy0, gy1, gy2, gy3, gm0, gm1, gd0, gd1, gh0, gh1, gi0,
        gi1, gs0, gs1]
      simp only [← ny, ← nm, ← nd, ← nh, ← ni, ← ns]
      simp [c1, c2, c3, c6, ch, cmi, cse, Zone.offsetSeconds]
    | offset o =>
      simp only [Zone.syntaxWf, OffsetComponents.syntaxWf] at hz
      simp only [Zone.constraintsWf, OffsetComponents.constraintsWf] at hzc
      obtain ⟨neg, oh, om⟩ := o
      obtain ⟨ho, hmo⟩ := hz
      obtain ⟨cp, cq⟩ := hzc
      obtain ⟨p0, p1, ep, gp0, gp1, np⟩ := fd2 ho
      obtain ⟨q0, q1, eq, gq0, gq1, nq⟩ := fd2 hmo
      simp only at ep eq np nq cp cq
      cases neg <;>
      simp only [Fc, DatetimeComponents.asString, DateComponents.asString, TimePart.asString,
        TimeComponents.asString, Zone.asString, OffsetComponents.asString, String.toList_append,
        Bool.false_eq_true, ↓reduceIte, ey, em, ed, eh, ei, es, ep, eq] <;>
      simp [DtF.formatsL, DtF.dateOnlyL, DtF.dateUtcL, DtF.dateUtcMsL, DtF.dateOffL, DtF.dateOffMsL,
        DtF.dateL, DtF.timeL, DtF.millisL, DtF.off, DtF.offAt, DtF.oot, DtF.n4, DtF.n2,
        DtF.dg, DtF.lt, DtF.bd2, DtF.mk, gy0, gy1, gy2, gy3, gm0, gm1, gd0, gd1, gh0, gh1, gi0,
        gi1, gs0, gs1, gp0, gp1, gq0, gq1] <;>
      simp only [← ny, ← nm, ← nd, ← nh, ← ni, ← ns, ← np, ← nq] <;>
      simp only [np, nq] at cp cq <;>
      simp [c1, c2, c3, c6, ch, cmi, cse, Nat.not_lt.2 cp, Nat.not_lt.2 cq, Zone.offsetSeconds,
        OffsetComponents.seconds, np, nq] <;>
      omega
  | some sss =>
    simp only [Cedar.Thm.Datetime.IsWfOptionalMillis] at hms
    obtain ⟨t0, t1, t2, et, gt0, gt1, gt2, nt⟩ := fd3 hms
    cases z with
    | utc =>
      simp only [Fc, DatetimeComponents.asString, DateComponents.asString, TimePart.asString,
        TimeComponents.asString, Zone.asString, String.toList_append, ey, em, ed, eh, ei, es, et]
      simp [DtF.formatsL, DtF.dateOnlyL, DtF.dateUtcL, DtF.dateUtcMsL, DtF.dateOffL, DtF.dateOffMsL,
        DtF.dateL, DtF.timeL, DtF.millisL, DtF.off, DtF.n4, DtF.n3, DtF.n2,
        DtF.dg, DtF.lt, DtF.bd2, DtF.mk, gy0, gy1, gy2, gy3, gm0, gm1, gd0, gd1, gh0, gh1, gi0,
        gi1, gs0, gs1, gt0, gt1, gt2]
      simp only [← ny, ← nm, ← nd, ← nh, ← ni, ← ns, ← nt]
      simp [c1, c2, c3, c6, ch, cmi, cse, Zone.offsetSeconds]
    | offset o =>
      simp only [Zone.syntaxWf, OffsetComponents.syntaxWf] at hz
      simp only [Zone.constraintsWf, OffsetComponents.constraintsWf] at hzc
      obtain ⟨neg, oh, om⟩ := o
      obtain ⟨ho, hmo⟩ := hz
      obtain ⟨cp, cq⟩ := hzc
      obtain ⟨p0, p1, ep, gp0, gp1, np⟩ := fd2 ho
      obtain ⟨q0, q1, eq, gq0, gq1, nq⟩ := fd2 hmo
      simp only at ep eq np nq cp cq
      cases neg <;>
      simp only [Fc, DatetimeComponents.asString, DateComponents.asString, TimePart.asString,
        TimeComponents.asString, Zone.asString, OffsetComponents.asString, String.toList_append,
        Bool.false_eq_true, ↓reduceIte, ey, em, ed, eh, ei, es, et, ep, eq] <;>
      simp [DtF.formatsL, DtF.dateOnlyL, DtF.dateUtcL, DtF.dateUtcMsL, DtF.dateOffL, DtF.dateOffMsL,
        DtF.dateL, DtF.timeL, DtF.millisL, DtF.off, DtF.offAt, DtF.oot, DtF.n4, DtF.n3, DtF.n2,
        DtF.dg, DtF.lt, DtF.bd2, DtF.mk, gy0, gy1, gy2, gy3, gm0, gm1, gd0, gd1, gh0, gh1, gi0,
        gi1, gs0, gs1, gt0, gt1, gt2, gp0, gp1, gq0, gq1] <;>
      simp only [← ny, ← nm, ← nd, ← nh, ← ni, ← ns, ← nt, ← np, ← nq] <;>
      simp only [np, nq] at cp cq <;>
      simp [c1, c2, c3, c6, ch, cmi, cse, Nat.not_lt.2 cp, Nat.not_lt.2 cq, Zone.offsetSeconds,
        OffsetComponents.seconds, np, nq] <;>
      omega

/-! ### Grammar components from a successful format -/

theorem ofNat_toNat_lt {n : Nat} (h : n < 128) : (Char.ofNat n).toNat = n := by
  unfold Char.ofNat
  rw [dite_eq_left_of_eq_true (eq_true (by unfold Nat.isValidChar; omega))]
  simp [Char.ofNatAux, Char.toNat]

/-- The string of the characters with codes `ds`. -/
def S (ds : List Nat) : String := String.ofList (ds.map Char.ofNat)

abbrev Dn (x : Nat) : Prop := 48 ≤ x ∧ x ≤ 57

theorem S_toList (ds : List Nat) : (S ds).toList = ds.map Char.ofNat := by simp [S]

theorem ofNat_dg {x : Nat} (h : Dn x) : (Char.ofNat x).toNat = x := ofNat_toNat_lt (by omega)

theorem S_fixed {ds : List Nat} (h : ∀ x ∈ ds, Dn x) (hn : ds ≠ []) :
    String.IsFixedDigits ds.length (S ds) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← String.length_toList, S_toList]; simp; exact List.length_pos_iff.2 hn
  · rw [S_toList]; intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    rw [isDigit_iff, ofNat_dg (h x hx)]; exact h x hx
  · rw [← String.length_toList, S_toList]; simp

theorem S_natOf {ds : List Nat} (h : ∀ x ∈ ds, Dn x) (hn : ds ≠ []) :
    String.natOf (S ds) = Nat.ofDigitChars 10 (ds.map Char.ofNat) 0 := by
  apply natOf_digits (S_toList ds) _ (by simpa using hn)
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  rw [isDigit_iff, ofNat_dg (h x hx)]; exact h x hx

theorem S2 {a b : Nat} (ha : Dn a) (hb : Dn b) :
    String.IsFixedDigits 2 (S [a, b]) ∧ String.natOf (S [a, b]) = (a - 48) * 10 + (b - 48) := by
  have h : ∀ x ∈ [a, b], Dn x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  refine ⟨S_fixed h (by simp), ?_⟩
  rw [S_natOf h (by simp)]; simp [Nat.ofDigitChars, ofNat_dg ha, ofNat_dg hb]; omega

theorem S3 {a b c : Nat} (ha : Dn a) (hb : Dn b) (hc : Dn c) :
    String.IsFixedDigits 3 (S [a, b, c]) ∧
      String.natOf (S [a, b, c]) = ((a - 48) * 10 + (b - 48)) * 10 + (c - 48) := by
  have h : ∀ x ∈ [a, b, c], Dn x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  refine ⟨S_fixed h (by simp), ?_⟩
  rw [S_natOf h (by simp)]; simp [Nat.ofDigitChars, ofNat_dg ha, ofNat_dg hb, ofNat_dg hc]; omega

theorem S4 {a b c d : Nat} (ha : Dn a) (hb : Dn b) (hc : Dn c) (hd : Dn d) :
    String.IsFixedDigits 4 (S [a, b, c, d]) ∧
      String.natOf (S [a, b, c, d]) =
        ((a - 48) * 10 + (b - 48)) * 100 + ((c - 48) * 10 + (d - 48)) := by
  have h : ∀ x ∈ [a, b, c, d], Dn x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  refine ⟨S_fixed h (by simp), ?_⟩
  rw [S_natOf h (by simp)]
  simp [Nat.ofDigitChars, ofNat_dg ha, ofNat_dg hb, ofNat_dg hc, ofNat_dg hd]; ring

/-- Close the goals `x = (Char.ofNat x).toNat` and `(Char.ofNat x).toNat < 128` left by `simp`
on a rendering, for `x` with bounds in the context. -/
macro "ofnat_tac" : tactic => `(tactic| (
  and_intros
  all_goals first
    | exact (ofNat_toNat_lt (by omega)).symm
    | (rw [ofNat_toNat_lt (by omega)]; omega)))

open Cedar.Thm.Datetime in
/-- The bounds the formats check: all of `constraintsWf` but the day's upper bound, which
`buildL` checks. -/
def PreWf (c : DatetimeComponents) : Prop :=
  1 ≤ String.natOf c.date.month ∧ String.natOf c.date.month ≤ 12 ∧ 1 ≤ String.natOf c.date.day ∧
  (match c.time with | none => True | some tp => tp.constraintsWf)

/-- `l` holds the codes of the rendering of well-formed components whose fields are `F`. -/
def Sound (l : List Nat) (F : DtF.F) : Prop :=
  ∃ c : Cedar.Thm.Datetime.DatetimeComponents, c.syntaxWf ∧ PreWf c ∧
    Asc c.asString.toList ∧ l = c.asString.toList.map Char.toNat ∧ F = Fc c

open Cedar.Thm.Datetime in
theorem dateOnlyL_sound {l : List Nat} {F : DtF.F} (h : DtF.dateOnlyL l = some F) : Sound l F := by
  have hl : l.length = 10 := by
    unfold DtF.dateOnlyL at h
    cases hd : DtF.dateL l <;> simp [hd] at h; exact h.1
  match l, hl with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9], _ =>
    simp [DtF.dateOnlyL, DtF.dateL, DtF.n4, DtF.n2, DtF.dg, DtF.lt, DtF.bd2, DtF.mk,
      Option.bind_eq_some_iff] at h
    obtain ⟨g0, g0', g1, g1', g2, g2', g3, g3', rfl, g5, g5', g6, g6', b1, b2, rfl, g8, g8', g9, g9',
      b3, b4, rfl⟩ := h
    obtain ⟨fy, ny⟩ := S4 ⟨g0, g0'⟩ ⟨g1, g1'⟩ ⟨g2, g2'⟩ ⟨g3, g3'⟩
    obtain ⟨fm, nm⟩ := S2 ⟨g5, g5'⟩ ⟨g6, g6'⟩
    obtain ⟨fd, nd⟩ := S2 ⟨g8, g8'⟩ ⟨g9, g9'⟩
    refine ⟨⟨⟨S [x0, x1, x2, x3], S [x5, x6], S [x8, x9]⟩, none⟩, ⟨⟨fy, fm, fd⟩, trivial⟩, ?_, ?_, ?_, ?_⟩
    · simp only [PreWf, nm, nd]; exact ⟨b1, b2, b3, trivial⟩
    · simp [Asc, DatetimeComponents.asString, DateComponents.asString, S]
      ofnat_tac
    · simp [DatetimeComponents.asString, DateComponents.asString, S]
      ofnat_tac
    · simp [Fc, ny, nm, nd]

/-- Take apart the conjunction `simp` leaves of a successful format, and substitute the
literal bytes and the fields. -/
macro "fmt_facts" h:ident : tactic => `(tactic| (
  repeat (obtain ⟨_, $h:ident⟩ := $h:ident)
  subst_vars))

/-- The string and field goals of a soundness proof. -/
macro "sound_tail" : tactic => `(tactic| (
  all_goals first
    | (simp [Asc, DatetimeComponents.asString, DateComponents.asString, TimePart.asString,
        TimeComponents.asString, Zone.asString, OffsetComponents.asString, S]; ofnat_tac)
    | skip))

open Cedar.Thm.Datetime in
theorem dateUtcL_sound {l : List Nat} {F : DtF.F} (h : DtF.dateUtcL l = some F) : Sound l F := by
  have hl : l.length = 20 := by
    simp [DtF.dateUtcL, Option.bind_eq_some_iff] at h
    rcases h with ⟨_, _, _, _, _, _, _, _, _, hl, _⟩; exact hl
  match l, hl with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19], _ =>
    simp [DtF.dateUtcL, DtF.dateL, DtF.timeL, DtF.n4, DtF.n2, DtF.dg, DtF.lt, DtF.bd2, DtF.mk, Option.bind_eq_some_iff] at h
    fmt_facts h
    obtain ⟨fy, ny⟩ := S4 (a := x0) (b := x1) (c := x2) (d := x3) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    obtain ⟨fm, nm⟩ := S2 (a := x5) (b := x6) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    obtain ⟨fd, nd⟩ := S2 (a := x8) (b := x9) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    obtain ⟨fh, nh⟩ := S2 (a := x11) (b := x12) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    obtain ⟨fi, ni⟩ := S2 (a := x14) (b := x15) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    obtain ⟨fs, ns⟩ := S2 (a := x17) (b := x18) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    refine ⟨⟨⟨S [x0, x1, x2, x3], S [x5, x6], S [x8, x9]⟩,
      some ⟨⟨S [x11, x12], S [x14, x15], S [x17, x18]⟩, none, .utc⟩⟩,
      ⟨⟨fy, fm, fd⟩, ⟨fh, fi, fs⟩, trivial, trivial⟩, ?_, ?_, ?_, ?_⟩
    · simp only [PreWf, TimePart.constraintsWf, TimeComponents.constraintsWf, Zone.constraintsWf,
        nm, nd, nh, ni, ns]
      and_intros <;> trivial
    · simp [Asc, DatetimeComponents.asString, DateComponents.asString, TimePart.asString,
        TimeComponents.asString, Zone.asString, S]; ofnat_tac
    · simp [DatetimeComponents.asString, DateComponents.asString, TimePart.asString,
        TimeComponents.asString, Zone.asString, S]; ofnat_tac
    · simp [Fc, ny, nm, nd, nh, ni, ns, Zone.offsetSeconds]

open Cedar.Thm.Datetime in
theorem dateUtcMsL_sound {l : List Nat} {F : DtF.F} (h : DtF.dateUtcMsL l = some F) : Sound l F := by
  have hl : l.length = 24 := by
    simp [DtF.dateUtcMsL, Option.bind_eq_some_iff] at h
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hl, _⟩; exact hl
  match l, hl with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23], _ =>
    simp [DtF.dateUtcMsL, DtF.dateL, DtF.timeL, DtF.millisL, DtF.n4, DtF.n3, DtF.n2, DtF.dg, DtF.lt, DtF.bd2, DtF.mk, Option.bind_eq_some_iff] at h
    fmt_facts h
    obtain ⟨fy, ny⟩ := S4 (a := x0) (b := x1) (c := x2) (d := x3) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    obtain ⟨fm, nm⟩ := S2 (a := x5) (b := x6) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    obtain ⟨fd, nd⟩ := S2 (a := x8) (b := x9) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    obtain ⟨fh, nh⟩ := S2 (a := x11) (b := x12) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    obtain ⟨fi, ni⟩ := S2 (a := x14) (b := x15) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    obtain ⟨fs, ns⟩ := S2 (a := x17) (b := x18) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    obtain ⟨ft, nt⟩ := S3 (a := x20) (b := x21) (c := x22) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩
    refine ⟨⟨⟨S [x0, x1, x2, x3], S [x5, x6], S [x8, x9]⟩,
      some ⟨⟨S [x11, x12], S [x14, x15], S [x17, x18]⟩, some (S [x20, x21, x22]), .utc⟩⟩,
      ⟨⟨fy, fm, fd⟩, ⟨fh, fi, fs⟩, ft, trivial⟩, ?_, ?_, ?_, ?_⟩
    · simp only [PreWf, TimePart.constraintsWf, TimeComponents.constraintsWf, Zone.constraintsWf,
        nm, nd, nh, ni, ns]
      and_intros <;> trivial
    · simp [Asc, DatetimeComponents.asString, DateComponents.asString, TimePart.asString,
        TimeComponents.asString, Zone.asString, S]; ofnat_tac
    · simp [DatetimeComponents.asString, DateComponents.asString, TimePart.asString,
        TimeComponents.asString, Zone.asString, S]; ofnat_tac
    · simp [Fc, ny, nm, nd, nh, ni, ns, nt, Zone.offsetSeconds]

theorem oot_pos {l : List Nat} {i a j : Nat} (h : DtF.oot l i = some (a, j)) :
    (j = i + 1 ∧ DtF.dg l (i + 1) = none) ∨ j = i + 2 := by
  unfold DtF.oot at h
  cases e : DtF.dg l i <;> rw [e] at h
  · simp at h
  · cases e2 : DtF.dg l (i + 1) <;> simp [e2] at h
    · exact Or.inl ⟨h.2.symm, rfl⟩
    · exact Or.inr h.2.symm

theorem oot_dg {l : List Nat} {i : Nat} {p : Nat × Nat} (h : DtF.oot l i = some p) :
    DtF.dg l i ≠ none := by
  unfold DtF.oot at h; intro e; rw [e] at h; simp at h

theorem offAt_pos {l : List Nat} {i : Nat} {neg : Bool} {o : Int} {k : Nat}
    (h : DtF.offAt l i neg = some (o, k)) : k = i + 4 ∨ k = i + 5 := by
  unfold DtF.offAt at h
  cases e1 : DtF.oot l (i + 1) with
  | none => rw [e1] at h; simp at h
  | some p =>
    obtain ⟨hh, j⟩ := p
    rw [e1] at h
    simp only at h
    split at h
    · simp at h
    cases e2 : DtF.oot l j with
    | none => rw [e2] at h; simp at h
    | some q =>
      obtain ⟨mm, k'⟩ := q
      rw [e2] at h
      simp only at h
      split at h
      · simp at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rcases oot_pos e1 with ⟨rfl, hn⟩ | rfl
      · exact absurd hn (oot_dg e2)
      · rcases oot_pos e2 with ⟨rfl, -⟩ | rfl
        · left; omega
        · right; omega

theorem off_pos {l : List Nat} {i : Nat} {o : Int} {k : Nat} (h : DtF.off l i = some (o, k)) :
    k = i + 4 ∨ k = i + 5 := by
  unfold DtF.off at h
  split at h
  · exact offAt_pos h
  split at h
  · exact offAt_pos h
  · simp at h

theorem dig_ne {x : Nat} (h : Dn x) (c : Char) (hc : c.toNat < 48 ∨ 57 < c.toNat) :
    ¬ (Char.ofNat x = c) := by
  intro e; have := congrArg Char.toNat e; rw [ofNat_dg h] at this; omega

theorem dig_ne_T {x : Nat} (h1 : 48 ≤ x) (h2 : x ≤ 57) : ¬ (Char.ofNat x = 'T') :=
  dig_ne ⟨h1, h2⟩ _ (by decide)
theorem dig_ne_plus {x : Nat} (h1 : 48 ≤ x) (h2 : x ≤ 57) : ¬ (Char.ofNat x = '+') :=
  dig_ne ⟨h1, h2⟩ _ (by decide)
theorem dig_ne_minus {x : Nat} (h1 : 48 ≤ x) (h2 : x ≤ 57) : ¬ (Char.ofNat x = '-') :=
  dig_ne ⟨h1, h2⟩ _ (by decide)

theorem dg_some {l : List Nat} {i a : Nat} (h : DtF.dg l i = some a) :
    ∃ x, l[i]? = some x ∧ Dn x ∧ a = x - 48 := by
  unfold DtF.dg at h
  cases e : l[i]? with
  | none => rw [e] at h; simp at h
  | some x =>
    rw [e] at h; simp only at h
    split at h
    · simp only [Option.some.injEq] at h; exact ⟨x, rfl, by assumption, h.symm⟩
    · simp at h

theorem lt_true {l : List Nat} {i c : Nat} (h : DtF.lt l i c = true) : l[i]? = some c := by
  unfold DtF.lt at h; simpa using h

/-- What a successful `off l i` reads: a sign at `i`, two hour digits, then one or two minute
digits. -/
def OffF (l : List Nat) (i : Nat) (o : Int) (k : Nat) : Prop :=
  ∃ sg a b c, l[i]? = some sg ∧ (sg = 45 ∨ sg = 43) ∧ l[i + 1]? = some a ∧ l[i + 2]? = some b ∧
    l[i + 3]? = some c ∧ Dn a ∧ Dn b ∧ Dn c ∧ (a - 48) * 10 + (b - 48) ≤ 23 ∧
    ((k = i + 4 ∧ DtF.dg l (i + 4) = none ∧ c - 48 ≤ 59) ∨
     (k = i + 5 ∧ ∃ d, l[i + 4]? = some d ∧ Dn d ∧ (c - 48) * 10 + (d - 48) ≤ 59 ∧
       o = (if sg = 45 then -1 else 1) *
         ((((a - 48) * 10 + (b - 48)) * 3600 + ((c - 48) * 10 + (d - 48)) * 60 : Nat) : Int)))

theorem off_facts {l : List Nat} {i : Nat} {o : Int} {k : Nat} (h : DtF.off l i = some (o, k)) :
    OffF l i o k := by
  have key : ∀ neg sg, l[i]? = some sg → (sg = 45 ∨ sg = 43) → (neg = true ↔ sg = 45) →
      DtF.offAt l i neg = some (o, k) → OffF l i o k := by
    intro neg sg hsg hs hneg h
    unfold DtF.offAt at h
    cases e1 : DtF.oot l (i + 1) with
    | none => rw [e1] at h; simp at h
    | some p =>
    obtain ⟨hh, j⟩ := p
    rw [e1] at h; simp only at h
    split at h
    · simp at h
    rename_i hh23
    cases e2 : DtF.oot l j with
    | none => rw [e2] at h; simp at h
    | some q =>
    obtain ⟨mm, k'⟩ := q
    rw [e2] at h; simp only at h
    split at h
    · simp at h
    rename_i mm59
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold DtF.oot at e1 e2
    cases g1 : DtF.dg l (i + 1) with
    | none => rw [g1] at e1; simp at e1
    | some a' =>
    rw [g1] at e1
    cases g2 : DtF.dg l (i + 1 + 1) with
    | none =>
      rw [g2] at e1; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨-, rfl⟩ := e1
      rw [g2] at e2; simp at e2
    | some b' =>
    rw [g2] at e1; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    cases g3 : DtF.dg l (i + 1 + 2) with
    | none => rw [g3] at e2; simp at e2
    | some c' =>
    rw [g3] at e2
    obtain ⟨a, ea, da, rfl⟩ := dg_some g1
    obtain ⟨b, eb, db, rfl⟩ := dg_some g2
    obtain ⟨c, ec, dc, rfl⟩ := dg_some g3
    refine ⟨sg, a, b, c, hsg, hs, ea, by simpa using eb, by simpa [show i + 1 + 2 = i + 3 by omega] using ec,
      da, db, dc, by omega, ?_⟩
    cases g4 : DtF.dg l (i + 1 + 2 + 1) with
    | none =>
      rw [g4] at e2; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      left; exact ⟨by omega, by simp [show i + 1 + 2 + 1 = i + 4 by omega] at g4 ⊢, by omega⟩
    | some d' =>
      rw [g4] at e2; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      obtain ⟨d, ed, dd, rfl⟩ := dg_some g4
      right
      refine ⟨by omega, d, by simpa [show i + 1 + 2 + 1 = i + 4 by omega] using ed, dd, by omega, ?_⟩
      cases neg
      · have : sg ≠ 45 := fun x => by simp [x] at hneg
        simp [this]
      · have : sg = 45 := hneg.1 rfl
        simp [this]
  unfold DtF.off at h
  split at h
  · rename_i e; exact key true 45 (lt_true e) (Or.inl rfl) (by simp) h
  split at h
  · rename_i e e'; exact key false 43 (lt_true e') (Or.inr rfl) (by simp) h
  · simp at h

/-- `l` holds the codes of an ASCII string that `checkOffsetLen` rejects. -/
def Bad3 (l : List Nat) : Prop := ∃ cs : List Char, Asc cs ∧ l = cs.map Char.toNat ∧ colL cs = false

theorem bad3_intro {l : List Nat} (ha : ∀ x ∈ l, x < 128) (hc : colL (l.map Char.ofNat) = false) :
    Bad3 l := by
  refine ⟨l.map Char.ofNat, ?_, ?_, hc⟩
  · intro c hc'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc'
    rw [ofNat_toNat_lt (ha x hx)]; exact ha x hx
  · rw [List.map_map]
    conv => lhs; rw [← List.map_id l]
    apply List.map_congr_left
    intro x hx; exact (ofNat_toNat_lt (ha x hx)).symm

set_option maxHeartbeats 1000000 in
open Cedar.Thm.Datetime in
theorem dateOffL_sound {l : List Nat} {F : DtF.F} (h : DtF.dateOffL l = some F) :
    (l.length = 24 ∧ Sound l F) ∨ (l.length = 23 ∧ Bad3 l) := by
  simp only [DtF.dateOffL, Option.bind_eq_some_iff] at h
  obtain ⟨dd, hd, tt, ht, h⟩ := h
  obtain ⟨⟨o, k⟩, ho, h⟩ := h
  split at h
  swap; · simp at h
  rename_i hk
  simp only [Option.some.injEq] at h; subst h
  obtain ⟨sg, a, b, c, e0, hsg, e1, e2, e3, da, db, dc, hab, hk'⟩ := off_facts ho
  rcases hk' with ⟨hk', hn, hc⟩ | ⟨hk', d, e4, dd', hcd, ho'⟩
  · right
    have hl : l.length = 23 := by omega
    refine ⟨hl, ?_⟩
    match l, hl with
    | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22], _ =>
      simp at e0 e1 e2 e3; subst e0 e1 e2 e3
      simp [DtF.dateL, DtF.timeL, DtF.n4, DtF.n2, DtF.dg, DtF.lt, DtF.bd2, Option.bind_eq_some_iff] at hd ht; fmt_facts hd; fmt_facts ht
      rcases hsg with rfl | rfl <;>
      · apply bad3_intro
        · simp; and_intros <;> omega
        · simp [colL, colPart, List.splitOnP_cons_eq_ite_modifyHead, List.splitOnP_nil, dig_ne_T, dig_ne_plus,
            dig_ne_minus, *]
  · left
    have hl : l.length = 24 := by omega
    refine ⟨hl, ?_⟩
    match l, hl with
    | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23], _ =>
      simp at e0 e1 e2 e3 e4; subst e0 e1 e2 e3 e4 ho'
      simp [DtF.dateL, DtF.timeL, DtF.n4, DtF.n2, DtF.dg, DtF.lt, DtF.bd2, Option.bind_eq_some_iff] at hd ht; fmt_facts hd; fmt_facts ht
      obtain ⟨fy, ny⟩ := S4 (a := x0) (b := x1) (c := x2) (d := x3) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      obtain ⟨fm, nm⟩ := S2 (a := x5) (b := x6) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      obtain ⟨fd, nd⟩ := S2 (a := x8) (b := x9) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      obtain ⟨fh, nh⟩ := S2 (a := x11) (b := x12) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      obtain ⟨fi, ni⟩ := S2 (a := x14) (b := x15) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      obtain ⟨fs, ns⟩ := S2 (a := x17) (b := x18) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      obtain ⟨fp, np⟩ := S2 da db
      obtain ⟨fq, nq⟩ := S2 dc dd'
      have hsg' : x19 = 45 ∨ x19 = 43 := hsg
      refine ⟨⟨⟨S [x0, x1, x2, x3], S [x5, x6], S [x8, x9]⟩,
        some ⟨⟨S [x11, x12], S [x14, x15], S [x17, x18]⟩, none,
          .offset ⟨decide (x19 = 45), S [x20, x21], S [x22, x23]⟩⟩⟩,
        ⟨⟨fy, fm, fd⟩, ⟨fh, fi, fs⟩, trivial, fp, fq⟩, ?_, ?_, ?_, ?_⟩
      · simp only [PreWf, TimePart.constraintsWf, TimeComponents.constraintsWf, Zone.constraintsWf,
          OffsetComponents.constraintsWf, nm, nd, nh, ni, ns, np, nq]
        and_intros <;> trivial
      all_goals rcases hsg' with e | e <;> simp only [e] <;> simp only [decide_true, decide_false,
        show ¬ (43 = 45) by decide, ↓reduceIte]
      · simp [Asc, DatetimeComponents.asString, DateComponents.asString, TimePart.asString,
          TimeComponents.asString, Zone.asString, OffsetComponents.asString, S]; ofnat_tac
      · simp [Asc, DatetimeComponents.asString, DateComponents.asString, TimePart.asString,
          TimeComponents.asString, Zone.asString, OffsetComponents.asString, S]; ofnat_tac
      · simp [DatetimeComponents.asString, DateComponents.asString, TimePart.asString,
          TimeComponents.asString, Zone.asString, OffsetComponents.asString, S]; ofnat_tac
      · simp [DatetimeComponents.asString, DateComponents.asString, TimePart.asString,
          TimeComponents.asString, Zone.asString, OffsetComponents.asString, S]
        ofnat_tac
      · simp [Fc, ny, nm, nd, nh, ni, ns, np, nq, Zone.offsetSeconds, OffsetComponents.seconds, DtF.mk]
      · simp [Fc, ny, nm, nd, nh, ni, ns, np, nq, Zone.offsetSeconds, OffsetComponents.seconds, DtF.mk]

set_option maxHeartbeats 1000000 in
open Cedar.Thm.Datetime in
theorem dateOffMsL_sound {l : List Nat} {F : DtF.F} (h : DtF.dateOffMsL l = some F) :
    (l.length = 28 ∧ Sound l F) ∨ (l.length = 27 ∧ Bad3 l) := by
  simp only [DtF.dateOffMsL, Option.bind_eq_some_iff] at h
  obtain ⟨dd, hd, tt, ht, h⟩ := h
  obtain ⟨mm, hms, h⟩ := h
  obtain ⟨⟨o, k⟩, ho, h⟩ := h
  split at h
  swap; · simp at h
  rename_i hk
  simp only [Option.some.injEq] at h; subst h
  obtain ⟨sg, a, b, c, e0, hsg, e1, e2, e3, da, db, dc, hab, hk'⟩ := off_facts ho
  rcases hk' with ⟨hk', hn, hc⟩ | ⟨hk', d, e4, dd', hcd, ho'⟩
  · right
    have hl : l.length = 27 := by omega
    refine ⟨hl, ?_⟩
    match l, hl with
    | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26], _ =>
      simp at e0 e1 e2 e3; subst e0 e1 e2 e3
      simp [DtF.dateL, DtF.timeL, DtF.n4, DtF.n2, DtF.dg, DtF.lt, DtF.bd2, Option.bind_eq_some_iff] at hd ht; fmt_facts hd; fmt_facts ht
      simp [DtF.millisL, DtF.n3, DtF.n2, DtF.dg, DtF.lt, Option.bind_eq_some_iff] at hms; fmt_facts hms
      rcases hsg with rfl | rfl <;>
      · apply bad3_intro
        · simp; and_intros <;> omega
        · simp [colL, colPart, List.splitOnP_cons_eq_ite_modifyHead, List.splitOnP_nil, dig_ne_T, dig_ne_plus,
            dig_ne_minus, *]
  · left
    have hl : l.length = 28 := by omega
    refine ⟨hl, ?_⟩
    match l, hl with
    | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], _ =>
      simp at e0 e1 e2 e3 e4; subst e0 e1 e2 e3 e4 ho'
      simp [DtF.dateL, DtF.timeL, DtF.n4, DtF.n2, DtF.dg, DtF.lt, DtF.bd2, Option.bind_eq_some_iff] at hd ht; fmt_facts hd; fmt_facts ht
      simp [DtF.millisL, DtF.n3, DtF.n2, DtF.dg, DtF.lt, Option.bind_eq_some_iff] at hms; fmt_facts hms
      obtain ⟨fy, ny⟩ := S4 (a := x0) (b := x1) (c := x2) (d := x3) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      obtain ⟨fm, nm⟩ := S2 (a := x5) (b := x6) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      obtain ⟨fd, nd⟩ := S2 (a := x8) (b := x9) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      obtain ⟨fh, nh⟩ := S2 (a := x11) (b := x12) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      obtain ⟨fi, ni⟩ := S2 (a := x14) (b := x15) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      obtain ⟨fs, ns⟩ := S2 (a := x17) (b := x18) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      obtain ⟨ft, nt⟩ := S3 (a := x20) (b := x21) (c := x22) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      obtain ⟨fp, np⟩ := S2 da db
      obtain ⟨fq, nq⟩ := S2 dc dd'
      have hsg' : x23 = 45 ∨ x23 = 43 := hsg
      refine ⟨⟨⟨S [x0, x1, x2, x3], S [x5, x6], S [x8, x9]⟩,
        some ⟨⟨S [x11, x12], S [x14, x15], S [x17, x18]⟩, some (S [x20, x21, x22]),
          .offset ⟨decide (x23 = 45), S [x24, x25], S [x26, x27]⟩⟩⟩,
        ⟨⟨fy, fm, fd⟩, ⟨fh, fi, fs⟩, ft, fp, fq⟩, ?_, ?_, ?_, ?_⟩
      · simp only [PreWf, TimePart.constraintsWf, TimeComponents.constraintsWf, Zone.constraintsWf,
          OffsetComponents.constraintsWf, nm, nd, nh, ni, ns, np, nq]
        and_intros <;> trivial
      all_goals rcases hsg' with e | e <;> simp only [e] <;> simp only [decide_true, decide_false,
        show ¬ (43 = 45) by decide, ↓reduceIte]
      · simp [Asc, DatetimeComponents.asString, DateComponents.asString, TimePart.asString,
          TimeComponents.asString, Zone.asString, OffsetComponents.asString, S]; ofnat_tac
      · simp [Asc, DatetimeComponents.asString, DateComponents.asString, TimePart.asString,
          TimeComponents.asString, Zone.asString, OffsetComponents.asString, S]; ofnat_tac
      · simp [DatetimeComponents.asString, DateComponents.asString, TimePart.asString,
          TimeComponents.asString, Zone.asString, OffsetComponents.asString, S]; ofnat_tac
      · simp [DatetimeComponents.asString, DateComponents.asString, TimePart.asString,
          TimeComponents.asString, Zone.asString, OffsetComponents.asString, S]; ofnat_tac
      · simp [Fc, ny, nm, nd, nh, ni, ns, nt, np, nq, Zone.offsetSeconds, OffsetComponents.seconds, DtF.mk]
      · simp [Fc, ny, nm, nd, nh, ni, ns, nt, np, nq, Zone.offsetSeconds, OffsetComponents.seconds, DtF.mk]

/-! ### `datetime::parse` is `Datetime.parse` -/

theorem formatsL_sound {l : List Nat} {F : DtF.F} (h : DtF.formatsL l = some F) :
    Sound l F ∨ Bad3 l := by
  unfold DtF.formatsL at h
  cases h1 : DtF.dateOnlyL l with
  | some f => rw [h1] at h; cases h; exact Or.inl (dateOnlyL_sound h1)
  | none =>
  rw [h1] at h; simp only at h
  cases h2 : DtF.dateUtcL l with
  | some f => rw [h2] at h; cases h; exact Or.inl (dateUtcL_sound h2)
  | none =>
  rw [h2] at h; simp only at h
  cases h3 : DtF.dateUtcMsL l with
  | some f => rw [h3] at h; cases h; exact Or.inl (dateUtcMsL_sound h3)
  | none =>
  rw [h3] at h; simp only at h
  cases h4 : DtF.dateOffL l with
  | some f => rw [h4] at h; cases h; exact (dateOffL_sound h4).imp And.right And.right
  | none =>
  rw [h4] at h; simp only at h
  exact (dateOffMsL_sound h).imp And.right And.right

theorem lt_other {l : List Nat} {i a b : Nat} (h : DtF.lt l i a = true) (hab : a ≠ b) :
    DtF.lt l i b = false := by
  have := lt_true h
  unfold DtF.lt; rw [this]; simpa using hab

theorem lt_sign {l : List Nat} {i c : Nat} {o : Int} {k : Nat} (h : DtF.off l i = some (o, k))
    (hc : c ≠ 45 ∧ c ≠ 43) : DtF.lt l i c = false := by
  obtain ⟨sg, -, -, -, e0, hsg, -⟩ := off_facts h
  unfold DtF.lt; rw [e0]; simp only [Option.some_beq_some, beq_eq_false_iff_ne]; omega

theorem dateOnlyL_len {l : List Nat} {F : DtF.F} (h : DtF.dateOnlyL l = some F) : l.length = 10 := by
  simp only [DtF.dateOnlyL, Option.bind_eq_some_iff] at h
  obtain ⟨d, -, h⟩ := h
  split at h
  · assumption
  · simp at h

theorem dateUtcL_facts {l : List Nat} {F : DtF.F} (h : DtF.dateUtcL l = some F) :
    l.length = 20 ∧ DtF.lt l 19 90 = true := by
  simp only [DtF.dateUtcL, Option.bind_eq_some_iff] at h
  obtain ⟨d, -, t, -, h⟩ := h
  split at h
  · rename_i hz
    split at h
    · exact ⟨by assumption, hz⟩
    · simp at h
  · simp at h

theorem millisL_lt {l : List Nat} {ms : Nat} (h : DtF.millisL l = some ms) : DtF.lt l 19 46 = true := by
  unfold DtF.millisL at h
  split at h
  · assumption
  · simp at h

theorem dateUtcMsL_facts {l : List Nat} {F : DtF.F} (h : DtF.dateUtcMsL l = some F) :
    l.length = 24 ∧ DtF.lt l 19 46 = true ∧ DtF.lt l 23 90 = true := by
  simp only [DtF.dateUtcMsL, Option.bind_eq_some_iff] at h
  obtain ⟨d, -, t, -, ms, hms, h⟩ := h
  split at h
  · rename_i hz
    split at h
    · exact ⟨by assumption, millisL_lt hms, hz⟩
    · simp at h
  · simp at h

theorem dateOffL_lt {l : List Nat} {F : DtF.F} (h : DtF.dateOffL l = some F) {c : Nat}
    (hc : c ≠ 45 ∧ c ≠ 43) : DtF.lt l 19 c = false := by
  simp only [DtF.dateOffL, Option.bind_eq_some_iff] at h
  obtain ⟨d, -, t, -, ⟨o, k⟩, ho, -⟩ := h
  exact lt_sign ho hc

theorem dateOffMsL_facts {l : List Nat} {F : DtF.F} (h : DtF.dateOffMsL l = some F) :
    DtF.lt l 19 46 = true ∧ DtF.lt l 23 90 = false := by
  simp only [DtF.dateOffMsL, Option.bind_eq_some_iff] at h
  obtain ⟨d, -, t, -, ms, hms, ⟨o, k⟩, ho, -⟩ := h
  exact ⟨millisL_lt hms, lt_sign ho (by decide)⟩

/-- A string the kernel's `formats` accepts is the rendering of grammar components. -/
theorem formatsN_sound {l : List Nat} {F : DtF.F} (h : DtF.formatsN l = some F) : Sound l F := by
  unfold DtF.formatsN at h
  split at h
  · exact dateOnlyL_sound h
  split at h
  · exact dateUtcL_sound h
  split at h
  · split at h
    · exact dateUtcMsL_sound h
    split at h
    · rename_i hl
      rcases dateOffMsL_sound h with ⟨-, hs⟩ | ⟨hl', -⟩
      · exact hs
      · omega
    · simp at h
  · split at h
    · rename_i hl
      rcases dateOffL_sound h with ⟨-, hs⟩ | ⟨hl', -⟩
      · exact hs
      · omega
    · simp at h

/-- On a string that `checkOffsetLen` does not reject (`Bad3`), the kernel's `formats` is the
`<|>` of the five formats. -/
theorem formatsN_of_formatsL {l : List Nat} {F : DtF.F} (h : DtF.formatsL l = some F)
    (hb : ¬ Bad3 l) : DtF.formatsN l = some F := by
  unfold DtF.formatsL at h
  unfold DtF.formatsN
  cases h1 : DtF.dateOnlyL l with
  | some f => rw [h1] at h; cases h; rw [ite_eq_left (dateOnlyL_len h1)]
  | none =>
  rw [h1] at h; simp only at h
  cases h2 : DtF.dateUtcL l with
  | some f =>
    rw [h2] at h; cases h
    obtain ⟨hl, hz⟩ := dateUtcL_facts h2
    rw [ite_eq_right (by omega), ite_eq_left hz]
  | none =>
  rw [h2] at h; simp only at h
  cases h3 : DtF.dateUtcMsL l with
  | some f =>
    rw [h3] at h; cases h
    obtain ⟨hl, h46, h90⟩ := dateUtcMsL_facts h3
    rw [ite_eq_right (by omega), lt_other h46 (by decide)]
    simp only [Bool.false_eq_true, ↓reduceIte, h46, h90]
  | none =>
  rw [h3] at h; simp only at h
  cases h4 : DtF.dateOffL l with
  | some f =>
    rw [h4] at h; cases h
    have hl : l.length = 24 := by
      rcases dateOffL_sound h4 with ⟨hl, -⟩ | ⟨-, hb'⟩
      · exact hl
      · exact absurd hb' hb
    rw [ite_eq_right (by omega), dateOffL_lt h4 (by decide), dateOffL_lt h4 (by decide)]
    simp only [Bool.false_eq_true, ↓reduceIte, hl]
  | none =>
  rw [h4] at h; simp only at h
  have hl : l.length = 28 := by
    rcases dateOffMsL_sound h with ⟨hl, -⟩ | ⟨-, hb'⟩
    · exact hl
    · exact absurd hb' hb
  obtain ⟨h46, h90⟩ := dateOffMsL_facts h
  rw [ite_eq_right (by omega), lt_other h46 (by decide)]
  simp only [Bool.false_eq_true, ↓reduceIte, h46, h90, hl]; exact h

/-- The codes of an ASCII string that `checkOffsetLen` accepts are not `Bad3`. -/
theorem not_bad3 {cs : List Char} (hc : colL cs = true) : ¬ Bad3 (cs.map Char.toNat) := by
  rintro ⟨ds, -, heq, hf⟩
  have : ds = cs := by
    have hinj : Function.Injective Char.toNat := fun a b e => Char.ext (UInt32.toNat_inj.1 e)
    exact (List.map_injective_iff.mpr hinj) heq.symm
  rw [this, hc] at hf; exact Bool.noConfusion hf

open Cedar.Thm.Datetime in
theorem formatsL_complete (c : DatetimeComponents) (hs : c.syntaxWf) (hc : c.constraintsWf) :
    DtF.formatsL (c.asString.toList.map Char.toNat) = some (Fc c) := by
  obtain ⟨d, t⟩ := c
  cases t with
  | none => exact formatsL_dateOnly d hs.1 hc.1
  | some tp => exact formatsL_time d tp hs.1 hc.1 hs.2 hc.2

theorem asc_append {a b : List Char} : Asc (a ++ b) ↔ Asc a ∧ Asc b := by
  simp only [Asc, List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩,
    fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

theorem asc_fd {n : Nat} {s : String} (h : String.IsFixedDigits n s) : Asc s.toList := by
  intro c hc; have := (isDigit_iff c).1 (h.1.2 c hc); omega

open Cedar.Thm.Datetime in
theorem asc_asString {c : DatetimeComponents} (hs : c.syntaxWf) : Asc c.asString.toList := by
  obtain ⟨d, t⟩ := c
  obtain ⟨⟨hy, hm, hd⟩, ht⟩ := hs
  have hdate : Asc (DateComponents.asString d).toList := by
    simp only [DateComponents.asString, String.toList_append, asc_append]
    exact ⟨⟨⟨⟨asc_fd hy, by simp [Asc]⟩, asc_fd hm⟩, by simp [Asc]⟩, asc_fd hd⟩
  cases t with
  | none => simpa [DatetimeComponents.asString] using hdate
  | some tp =>
    obtain ⟨⟨hh, hmi, hse⟩, hms, hz⟩ := ht
    simp only [DatetimeComponents.asString, TimePart.asString, TimeComponents.asString,
      String.toList_append, asc_append]
    refine ⟨hdate, ⟨⟨⟨by simp [Asc], ⟨⟨⟨⟨asc_fd hh, by simp [Asc]⟩, asc_fd hmi⟩,
      by simp [Asc]⟩, asc_fd hse⟩⟩, ?_⟩, ?_⟩⟩
    · cases e : tp.millis with
      | none => simp [Asc]
      | some sss =>
        rw [e] at hms
        simp only [String.toList_append, asc_append]
        exact ⟨by simp [Asc], asc_fd hms⟩
    · cases e : tp.zone with
      | utc => unfold Asc; simp [Zone.asString]
      | offset o =>
        rw [e] at hz
        simp only [Zone.asString, OffsetComponents.asString, String.toList_append, asc_append]
        refine ⟨⟨?_, asc_fd hz.1⟩, asc_fd hz.2⟩
        cases o.negative <;> simp [Asc]

theorem nv_of_asc {v : Slice Std.U8} {str : String} (hs : bs v = enc str.toList)
    (ha : Asc str.toList) : nv v = str.toList.map Char.toNat := by
  rw [enc_asc ha] at hs
  have := congrArg (List.map UInt8.toNat) hs
  simp only [bs, List.map_map] at this
  simp only [nv]
  rw [show (fun x : Std.U8 => x.val) = UInt8.toNat ∘ toU8 from funext fun x => (toU8_toNat x).symm,
    this]
  apply List.map_congr_left
  intro c hc; have := ha c hc; simp [Nat.toUInt8]; omega

theorem str_of_codes {v : Slice Std.U8} {str : String} {cs : List Char} (hs : bs v = enc str.toList)
    (ha : Asc cs) (hn : nv v = cs.map Char.toNat) : str.toList = cs := by
  apply enc_inj
  rw [← hs, enc_asc ha]
  have : bs v = (nv v).map Nat.toUInt8 := by
    simp only [bs, nv, List.map_map]
    apply List.map_congr_left
    intro x _; apply UInt8.toNat_inj.1; rw [toU8_toNat]; simp [Nat.toUInt8]
  rw [this, hn, List.map_map]; rfl

theorem dtc_checks {str : String} {d : Cedar.Spec.Ext.Datetime} (h : DtC.parse str = some d) :
    DtC.dateContainsLeapSeconds str = false ∧ DtC.checkOffsetLen str = true ∧
      DtC.tzOffsetMinsLt60 str = true := by
  unfold DtC.parse at h
  cases e1 : DtC.dateContainsLeapSeconds str <;> simp [e1] at h
  cases e2 : DtC.checkOffsetLen str <;> simp [e2] at h
  cases e3 : DtC.tzOffsetMinsLt60 str <;> simp [e3] at h
  exact ⟨rfl, rfl, rfl⟩

open Cedar.Thm.Datetime in
/-- When the bytes of `b[o..q]` are those of `str` and the kernel's `datetime::parse`
(`kernel/src/ext/datetime.rs`) returns `ok w`, the value of `w` is the value of
`Datetime.parse str` (`Cedar/Spec/Ext/Datetime.lean:119`). -/
theorem datetime_parse_rel {b : Slice Std.U8} {o q : Usize} {str : String}
    (hv : (b.val.slice o.val q.val).map toU8 = str.toUTF8.data.toList)
    {w : Option Std.I64} (h : ext.datetime.parse b o q = ok w) :
    w.map (·.val) = (Cedar.Spec.Ext.Datetime.parse str).map (·.val.toInt) := by
  unfold ext.datetime.parse at h
  obtain ⟨s, hsl, h0⟩ := bind_eq_ok h
  have hbs := entry_rel hv hsl
  clear h hv hsl
  obtain ⟨fo, hfo, h4⟩ := bind_eq_ok h0
  have ef := formats_ok hfo
  cases w with
  | some z =>
    cases fo with
    | none => simp at h4
    | some f =>
    simp only at h4
    have eb := build_ok h4
    simp only [Option.map_some] at ef eb
    obtain ⟨c, hs, hp, ha, hn, hF⟩ := formatsN_sound ef.symm
    have hstr : str = c.asString := String.toList_inj.1 (str_of_codes hbs ha hn)
    obtain ⟨p1, p2, p3, p4⟩ := hp
    have hz : match c.time with | none => True | some tp => tp.zone.constraintsWf := by
      cases e : c.time with
      | none => trivial
      | some tp => rw [e] at p4; exact p4.2
    rw [hF, buildL_Fc c hz] at eb
    split at eb
    swap; · simp at eb
    rename_i hday
    simp only [Option.some.injEq] at eb
    have hval : IsDatetimeValue str (Int64.ofInt z.val).toInt := by
      rw [Int64.toInt_ofInt_of_le (by have := z.hmin; simpa using this)
        (by have := z.hmax; simpa using this)]
      exact ⟨c, ⟨hs, ⟨⟨p1, p2, p3, hday⟩, p4⟩, hstr⟩, eb⟩
    rw [parse_complete str ⟨Int64.ofInt z.val⟩ hval]
    simp only [Option.map_some]
    rw [Int64.toInt_ofInt_of_le (by have := z.hmin; simpa using this)
        (by have := z.hmax; simpa using this)]
  | none =>
    simp only [Option.map_none]
    symm
    cases hp : Cedar.Spec.Ext.Datetime.parse str with
    | none => rfl
    | some d =>
    exfalso
    obtain ⟨c, ⟨hs, hc, hstr⟩, hval⟩ := parse_sound str d hp
    have ha : Asc str.toList := by rw [hstr]; exact asc_asString hs
    obtain ⟨-, k2, -⟩ := dtc_checks ((DtC.parse_eq str).symm.trans hp)
    have hcol : colL str.toList = true := by rw [← checkOffsetLen_eq]; exact k2
    have hL := formatsL_complete c hs hc
    rw [← hstr] at hL
    have hN := formatsN_of_formatsL hL (not_bad3 hcol)
    rw [nv_of_asc hbs ha, hN] at ef
    cases fo with
    | none => simp at ef
    | some f =>
    simp only [Option.map_some, Option.some.injEq] at ef h4
    have eb := build_ok h4
    obtain ⟨⟨_, _, _, hday⟩, ht⟩ := hc
    have hz : match c.time with | none => True | some tp => tp.zone.constraintsWf := by
      cases e : c.time with
      | none => trivial
      | some tp => rw [e] at ht; exact ht.2
    rw [ef, buildL_Fc c hz, ite_eq_left hday] at eb
    simp at eb

end CommonProofs
