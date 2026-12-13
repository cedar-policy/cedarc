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

import CommonProofs.Duration

/-!
# The checks of `Datetime.parse` before its formats

`Datetime.parse` (`Cedar/Spec/Ext/Datetime.lean:119`) runs three checks before its five
`Std.Time` formats: `dateContainsLeapSeconds` (83), `checkOffsetLen` (109) and
`tzOffsetMinsLt60` (92). None of these functions is public in Cedar's module. `DtC` restates
them, the five formats and `Datetime.parse`; `DtC.parse_eq` checks the copy by `rfl`.

The kernel's `datetime::parse` does not run the checks: of the strings its formats accept, the
checks reject only those with an offset of fewer than four digits, and the kernel's `formats`
tries the offset formats only at the length of a four-digit offset (`DatetimeFmt.lean`). This
file keeps what that argument needs: `Asc` (ASCII strings, on which bytes and characters agree)
and `checkOffsetLen` on character lists (`colL`, `checkOffsetLen_eq`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec.Ext Cedar.Spec.Ext.Datetime Cedar.Data

namespace CommonProofs

namespace DtC

def MAX_OFFSET_SECONDS: Nat := 86400

def DateOnly : Std.Time.GenericFormat .any := datespec("yyyy-MM-dd")
def DateUTC : Std.Time.GenericFormat .any := datespec("yyyy-MM-dd'T'HH:mm:ss'Z'")
def DateUTCWithMillis : Std.Time.GenericFormat .any := datespec("yyyy-MM-dd'T'HH:mm:ss.SSS'Z'")
def DateWithOffset : Std.Time.GenericFormat .any := datespec("yyyy-MM-dd'T'HH:mm:ssxx")
def DateWithOffsetAndMillis : Std.Time.GenericFormat .any := datespec("yyyy-MM-dd'T'HH:mm:ss.SSSxx")

def dateContainsLeapSeconds (str: String) : Bool :=
  str.length >= 20 && String.Pos.Raw.get? str ⟨17⟩ == some '6' && String.Pos.Raw.get? str ⟨18⟩ == some '0'

def tzOffsetMinsLt60 (str : String) : Bool :=
  str.length <= 10 ||
  str.endsWith "Z" ||
  match (str.takeEnd 2).toNat? with
  | .some minsOffset => minsOffset < 60
  | .none => false

def checkOffsetLen (str : String) : Bool :=
  match str.splitToList (· == 'T') with
  | [_] => true
  | [_, timeMsOffset] =>
    match timeMsOffset.splitToList (λ c => c == '+' || c == '-') with
    | [_] => true
    | [_, offset] => offset.length == 4 && offset.all Char.isDigit
    | _ => false
  | _ => false

def parse (str: String) : Option Datetime := do
  if dateContainsLeapSeconds str then failure
  if !checkOffsetLen str then failure
  if !tzOffsetMinsLt60 str then failure
  let val :=
    DateOnly.parse str <|>
    DateUTC.parse str <|>
    DateUTCWithMillis.parse str <|>
    DateWithOffset.parse str <|>
    DateWithOffsetAndMillis.parse str

  let zonedTime ← val.toOption
  if zonedTime.timezone.offset.second.val.natAbs < MAX_OFFSET_SECONDS
  then datetime? zonedTime.toTimestamp.toMillisecondsSinceUnixEpoch.toInt
  else none

theorem parse_eq (s : String) : Datetime.parse s = parse s := by
  unfold Datetime.parse; rfl

end DtC

/-! ### ASCII strings -/

/-- Every character is ASCII. -/
def Asc (cs : List Char) : Prop := ∀ c ∈ cs, c.toNat < 128

theorem enc_asc {cs : List Char} (h : Asc cs) : enc cs = cs.map (fun c => c.toNat.toUInt8) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc : c.toNat < 128 := h c (by simp)
    rw [enc_cons, utf8EncodeChar_ascii hc, ih (fun d hd => h d (by simp [hd]))]; rfl

theorem u8_eq_iff {ty} {x y : UScalar ty} : x = y ↔ x.val = y.val :=
  ⟨congrArg _, UScalar.eq_of_val_eq⟩

/-! ### `checkOffsetLen` -/

/-- The inner `match` of `checkOffsetLen` on a character list. -/
def colPart (cs : List Char) : Bool :=
  match List.splitOnP (fun c => c == '+' || c == '-') cs with
  | [_] => true
  | [_, o] => o.length == 4 && o.all Char.isDigit
  | _ => false

/-- `checkOffsetLen` (`Datetime.lean:109`) on a character list. -/
def colL (cs : List Char) : Bool :=
  match List.splitOnP (· == 'T') cs with
  | [_] => true
  | [_, t] => colPart t
  | _ => false

theorem colPart_eq (t : String) :
    (match t.splitToList (λ c => c == '+' || c == '-') with
      | [_] => true
      | [_, offset] => offset.length == 4 && offset.all Char.isDigit
      | _ => false) = colPart t.toList := by
  unfold colPart
  rw [String.splitToList_of_valid]
  rcases List.splitOnP (fun c => c == '+' || c == '-') t.toList with _ | ⟨l, _ | ⟨o, _ | ⟨x, r⟩⟩⟩
  · rfl
  · rfl
  · simp [← String.length_toList, String.all_bool_eq]
  · rfl

theorem checkOffsetLen_eq (str : String) : DtC.checkOffsetLen str = colL str.toList := by
  unfold DtC.checkOffsetLen colL
  rw [String.splitToList_of_valid]
  rcases List.splitOnP (· == 'T') str.toList with _ | ⟨l, _ | ⟨t, _ | ⟨x, r⟩⟩⟩
  · rfl
  · rfl
  · simp only [List.map_cons, List.map_nil]
    rw [colPart_eq, String.toList_ofList]
  · rfl

end CommonProofs
