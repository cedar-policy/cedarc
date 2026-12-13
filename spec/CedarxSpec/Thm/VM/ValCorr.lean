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

/-
  CedarxSpec.Thm.VM.ValCorr — which Cedar value an arena ref holds.

  `VCorr a v r`: the arena `a` holds the (erased) Cedar value `v` at ref `r`.
  It is defined by recursion on `v`, so no decoder and no fuel are needed:

  * scalars: the tag, the bytes the readers touch are in range, and the reader
    returns the value (`readStr`, `readUidType` = `encName ty`, `readUidEid`,
    the four IP fields = `ipFields`);
  * `decimal`/`datetime`/`duration`: as `int`, with their own tags;
  * sets: the element table is in range, every element ref is below `r`, the
    count is `vs.length`, every value of `vs` is held by some element ref
    (`AllIn`) and every element ref holds some value of `vs` (`InVals`). For a
    canonical (sorted, duplicate-free) `vs` this makes the arena elements a
    permutation of `vs`, which is what the count-then-subset equality of
    `refEq` needs;
  * records: the same for fields, where a field `(k, v)` is a key ref whose
    string is `k` and a value ref holding `v`.

  Definitions only. The lemmas are in Thm/VM/ValCorrBasic.lean (extension,
  builders, uniqueness), Thm/VM/ValCorrEq.lean (equality and set/record helpers),
  Thm/VM/ValCorrCopy.lean (copy and constructors) and Thm/VM/StoreCorr.lean.
-/
module

public import CedarxSpec.Thm.VM.ArenaWF

namespace Cedarx.Packed

open Cedar.Spec
open Cedar.Data

/-- The element refs of a set, in arena order. -/
public def Arena.setElems (a : Arena) (r : Ref) : List Ref :=
  (List.range (a.setCount r)).map (a.setElem r)

/-- The `(key ref, value ref)` fields of a record, in arena order. -/
public def Arena.recFields (a : Arena) (r : Ref) : List (Ref × Ref) :=
  (List.range (a.recCount r)).map (a.recField r)

/-- The string at `r` is in range and reads as `s`. (The tag is not checked:
    record keys are read with `readStr` without a tag test.) -/
public def StrAt (a : Arena) (r : Ref) (s : String) : Prop :=
  (a.strView r).1 + (a.strView r).2 ≤ a.size ∧ a.readStr r = s

/-- The UID at `r` is in range and reads as type string `ty` and eid `eid`. -/
public def UidAt (a : Arena) (r : Ref) (ty eid : String) : Prop :=
  (a.uidTypeView r).1 + (a.uidTypeView r).2 + 4 ≤ a.size ∧
  (a.uidEidView r).1 + (a.uidEidView r).2 ≤ a.size ∧
  a.readUidType r = ty ∧ a.readUidEid r = eid

mutual
/-- The arena `a` holds the Cedar value `v` at ref `r`. -/
public def VCorr (a : Arena) : Value → Ref → Prop
  | .prim (.bool b), r =>
    a.tag r = TAG_BOOL ∧ r.toNat + 2 ≤ a.size ∧ a.readBool r = b
  | .prim (.int i), r =>
    a.tag r = TAG_INT ∧ r.toNat + 9 ≤ a.size ∧ a.readInt r = i
  | .prim (.string s), r =>
    a.tag r = TAG_STR ∧ StrAt a r s
  | .prim (.entityUID u), r =>
    a.tag r = TAG_UID ∧ UidAt a r (encName u.ty) u.eid
  | .ext (.ipaddr ip), r =>
    a.tag r = TAG_IP ∧ r.toNat + 19 ≤ a.size ∧
    (a.ipIsV6 r, a.ipPre r, a.ipHi r, a.ipLo r) = ipFields ip
  | .ext (.decimal d), r =>
    a.tag r = TAG_DEC ∧ r.toNat + 9 ≤ a.size ∧ a.readInt r = d
  | .ext (.datetime d), r =>
    a.tag r = TAG_DT ∧ r.toNat + 9 ≤ a.size ∧ a.readInt r = d.val
  | .ext (.duration d), r =>
    a.tag r = TAG_DUR ∧ r.toNat + 9 ≤ a.size ∧ a.readInt r = d.val
  | .set (.mk vs), r =>
    a.tag r = TAG_SET ∧ r.toNat + 5 + 4 * a.setCount r ≤ a.size ∧
    a.setCount r = vs.length ∧ (∀ e ∈ a.setElems r, e < r) ∧
    AllIn a vs (a.setElems r) ∧ (∀ e ∈ a.setElems r, InVals a vs e)
  | .record (.mk kvs), r =>
    a.tag r = TAG_REC ∧ r.toNat + 5 + 8 * a.recCount r ≤ a.size ∧
    a.recCount r = kvs.length ∧ (∀ f ∈ a.recFields r, f.1 < r ∧ f.2 < r) ∧
    FieldsIn a kvs (a.recFields r) ∧ (∀ f ∈ a.recFields r, InFields a kvs f)

/-- Every value of the list is held by some ref of `refs`. -/
public def AllIn (a : Arena) : List Value → List Ref → Prop
  | [], _ => True
  | v :: vs, refs => (∃ e ∈ refs, VCorr a v e) ∧ AllIn a vs refs

/-- The ref `e` holds some value of the list. -/
public def InVals (a : Arena) : List Value → Ref → Prop
  | [], _ => False
  | v :: vs, e => VCorr a v e ∨ InVals a vs e

/-- Every field of the list is held by some field of `fs`. -/
public def FieldsIn (a : Arena) : List (Attr × Value) → List (Ref × Ref) → Prop
  | [], _ => True
  | (k, v) :: kvs, fs => (∃ f ∈ fs, StrAt a f.1 k ∧ VCorr a v f.2) ∧ FieldsIn a kvs fs

/-- The arena field `f` holds some field of the list. -/
public def InFields (a : Arena) : List (Attr × Value) → Ref × Ref → Prop
  | [], _ => False
  | (k, v) :: kvs, f => (StrAt a f.1 k ∧ VCorr a v f.2) ∨ InFields a kvs f
end

end Cedarx.Packed
