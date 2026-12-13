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
  CedarxSpec.Thm.VM.ValEq — total structural value equality over the
  packed arena.

  Mirror of the fast non-total `refEq` family in `Exec/VM.lean`, but total:
  the composite-equality recursions descend into element refs, and `ValidAt`
  guarantees every element ref is strictly below the offset of its containing
  composite. The decreasing measure is lexicographic: first the sum of the two
  ref offsets (as `Nat`), then a phase number ordering refEq > subset > mem, then
  the remaining-index count for the index-advancing recursions.

  The `ValidAt` proofs are erased `Prop` arguments, so this has the same shape as
  the non-total family; they exist for the refinement proofs, not the hot path.
-/
module

public import CedarxSpec.Exec.Arena
public import CedarxSpec.Thm.VM.ArenaWF

namespace Cedarx.Packed

open Cedar.Spec
open Cedar.Data

/-- Find a record field by key. Total: self-recursion on `i`, bounded by `n`.
    Mirrors `recFind` in `VM.lean`. -/
def recFindWF (a : Arena) (r : Ref) (n : Nat) (key : String) (i : Nat) : Option Ref :=
  if _h : i >= n then none
  else
    let (k, v) := a.recField r i
    if a.readStr k == key then some v else recFindWF a r n key (i + 1)
termination_by n - i
decreasing_by simp_wf; omega

/-- `ValidAt`-aware record find: when `r` is a valid record, any returned value
    ref is a record-field value, hence strictly below `r` and itself `ValidAt`
    by `ValidAt.rec`. The returned ref is packaged with that bound and validity
    so the equality recursion can use it as a decrease witness and recurse.
    Self-recursion on `i`, bounded by `a.recCount r`. -/
def recFindLtWF (a : Arena) (r : Ref) (h : ValidAt a r) (hrec : a.tag r = TAG_REC)
    (key : String) (i : Nat) : Option { v : Ref // v < r ∧ ValidAt a v } :=
  if hi : i < a.recCount r then
    let kv := a.recField r i
    if a.readStr kv.1 == key then
      some ⟨kv.2, ⟨(ValidAt.rec h hrec hi).2.1, (ValidAt.rec h hrec hi).2.2⟩⟩
    else recFindLtWF a r h hrec key (i + 1)
  else none
termination_by a.recCount r - i
decreasing_by simp_wf; omega

/- Total structural value equality, terminating via `ValidAt`.

   Each function carries the arena `a` and per-ref validity proofs `ValidAt a r`.
   Tag tests on the composite ref use a dependent `if hset : a.tag r = TAG_SET` so
   the tag-equality hypothesis is in scope for `ValidAt.set`/`ValidAt.rec`. The
   index guards are written against the recomputed count `a.setCount r₁`/
   `a.recCount r₁` (not the opaque `n₁` parameter) so the accessor's
   `i < a.setCount r₁` matches directly; the `n` parameters are kept for
   signature fidelity but the element bound comes from the recomputed count. -/
mutual

/-- Structural equality of two packed values `(t₁,r₁)` and `(t₂,r₂)`. -/
def refEqWF (a : Arena) (t₁ : UInt8) (r₁ : Ref) (t₂ : UInt8) (r₂ : Ref)
    (h₁ : ValidAt a r₁) (h₂ : ValidAt a r₂) : Bool :=
  if t₁ != t₂ then false
  else if t₁ == TAG_BOOL then a.readBool r₁ == a.readBool r₂
  else if t₁ == TAG_INT then a.readInt r₁ == a.readInt r₂
  else if t₁ == TAG_STR then a.readStr r₁ == a.readStr r₂
  else if t₁ == TAG_UID then
    a.readUidType r₁ == a.readUidType r₂ && a.readUidEid r₁ == a.readUidEid r₂
  else if t₁ == TAG_SET then
    let n₁ := a.setCount r₁; let n₂ := a.setCount r₂
    n₁ == n₂ && setSubsetWF a r₁ n₁ r₂ n₂ 0 h₁ h₂
  else if t₁ == TAG_REC then
    let n₁ := a.recCount r₁; let n₂ := a.recCount r₂
    n₁ == n₂ && recSubsetWF a r₁ n₁ r₂ n₂ 0 h₁ h₂
  else false
termination_by (r₁.toNat + r₂.toNat, 3, 0)

/-- Every element of set `r₁` (indices `i..`) is found in set `r₂`. -/
def setSubsetWF (a : Arena) (r₁ : Ref) (n₁ : Nat) (r₂ : Ref) (n₂ i : Nat)
    (h₁ : ValidAt a r₁) (h₂ : ValidAt a r₂) : Bool :=
  if hset : a.tag r₁ = TAG_SET then
    if hi : i < a.setCount r₁ then
      let e := a.setElem r₁ i
      if setMemWF a e (a.tag e) r₂ n₂ 0 (ValidAt.set h₁ hset hi).2 h₂ then
        setSubsetWF a r₁ n₁ r₂ n₂ (i + 1) h₁ h₂
      else false
    else true
  else true
termination_by (r₁.toNat + r₂.toNat, 2, a.setCount r₁ - i)
decreasing_by
  · -- → setMemWF: e = a.setElem r₁ i < r₁ ⇒ e.toNat + r₂.toNat < r₁.toNat + r₂.toNat
    have hlt : a.setElem r₁ i < r₁ := (ValidAt.set h₁ hset hi).1
    have : (a.setElem r₁ i).toNat < r₁.toNat := by
      simpa [UInt32.lt_iff_toNat_lt] using hlt
    exact Prod.Lex.left _ _ (by omega)
  · -- → setSubsetWF (i → i+1): same primary, same phase, index drops
    exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

/-- Is element `(te,re)` in set `r₂` (indices `j..`)? -/
def setMemWF (a : Arena) (re : Ref) (te : UInt8) (r₂ : Ref) (n₂ j : Nat)
    (hre : ValidAt a re) (h₂ : ValidAt a r₂) : Bool :=
  if hset : a.tag r₂ = TAG_SET then
    if hj : j < a.setCount r₂ then
      let e := a.setElem r₂ j
      if refEqWF a te re (a.tag e) e hre (ValidAt.set h₂ hset hj).2 then true
      else setMemWF a re te r₂ n₂ (j + 1) hre h₂
    else false
  else false
termination_by (re.toNat + r₂.toNat, 1, a.setCount r₂ - j)
decreasing_by
  · -- → refEqWF: e = a.setElem r₂ j < r₂ ⇒ re.toNat + e.toNat < re.toNat + r₂.toNat
    have hlt : a.setElem r₂ j < r₂ := (ValidAt.set h₂ hset hj).1
    have : (a.setElem r₂ j).toNat < r₂.toNat := by
      simpa [UInt32.lt_iff_toNat_lt] using hlt
    exact Prod.Lex.left _ _ (by omega)
  · -- → setMemWF (j → j+1): same primary, same phase, index drops
    exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

/-- Every field of record `r₁` (indices `i..`) has a matching key+value in `r₂`. -/
def recSubsetWF (a : Arena) (r₁ : Ref) (n₁ : Nat) (r₂ : Ref) (n₂ i : Nat)
    (h₁ : ValidAt a r₁) (h₂ : ValidAt a r₂) : Bool :=
  if hrec : a.tag r₁ = TAG_REC then
    if hi : i < a.recCount r₁ then
      let kv := a.recField r₁ i
      let v₁ := kv.2
      let kStr := a.readStr kv.1
      if hrec₂ : a.tag r₂ = TAG_REC then
        match recFindLtWF a r₂ h₂ hrec₂ kStr 0 with
        | some v₂ =>
          if refEqWF a (a.tag v₁) v₁ (a.tag v₂.1) v₂.1
              (ValidAt.rec h₁ hrec hi).2.2 v₂.2.2 then
            recSubsetWF a r₁ n₁ r₂ n₂ (i + 1) h₁ h₂
          else false
        | none => false
      else false
    else true
  else true
termination_by (r₁.toNat + r₂.toNat, 2, a.recCount r₁ - i)
decreasing_by
  all_goals
    first
    | -- → refEqWF: (a.recField r₁ i).2 < r₁ and v₂.1 < r₂ ⇒ primary sum drops
      (have hv1 : ((a.recField r₁ i).2).toNat < r₁.toNat := by
         simpa [UInt32.lt_iff_toNat_lt] using (ValidAt.rec h₁ hrec hi).2.1
       have hv2 : (v₂.1).toNat < r₂.toNat := by
         simpa [UInt32.lt_iff_toNat_lt] using v₂.2.1
       exact Prod.Lex.left _ _ (by omega))
    | -- → recSubsetWF (i → i+1): same primary, same phase, index drops
      exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

end

/- Deep-copy a value from `src` into `dst`, total via `ValidAt`.

   Mirrors `copyValue` in `VM.lean`: scalars are a couple of appends; sets and
   records recurse into element refs. The index loops (`copySetWF`/`copyRecWF`)
   are split out as mutual siblings so each recursive copy of an element ref
   `src.setElem sr i < sr` / `(src.recField sr i) < sr` drops the primary measure
   `sr.toNat`, while the index advance (same `sr`) drops the remaining-index
   count. Phase orders copyValue > loop. -/
mutual

def copyValueWF (src : Arena) (sr : Ref) (dst : Arena) (h : ValidAt src sr) : Arena × Ref :=
  let t := src.tag sr
  if t == TAG_BOOL then dst.pushBool (src.readBool sr)
  else if t == TAG_INT then dst.pushInt (src.readInt sr)
  else if t == TAG_STR then dst.pushStr (src.readStr sr)
  else if t == TAG_UID then dst.pushUid (src.readUidType sr) (src.readUidEid sr)
  else if hset : src.tag sr = TAG_SET then
    let (dst, refs) := copySetWF src sr hset dst 0 [] h
    dst.pushSet refs
  else if hrec : src.tag sr = TAG_REC then
    let (dst, fields) := copyRecWF src sr hrec dst 0 [] h
    dst.pushRec fields
  else (dst, 0)
termination_by (sr.toNat, 1, 0)

/-- Copy set elements `[i..)` of `sr` into `dst`, accumulating refs (reversed). -/
def copySetWF (src : Arena) (sr : Ref) (hset : src.tag sr = TAG_SET)
    (dst : Arena) (i : Nat) (acc : List Ref) (h : ValidAt src sr) : Arena × List Ref :=
  if hi : i < src.setCount sr then
    let (dst, r) := copyValueWF src (src.setElem sr i) dst (ValidAt.set h hset hi).2
    copySetWF src sr hset dst (i + 1) (r :: acc) h
  else (dst, acc.reverse)
termination_by (sr.toNat, 0, src.setCount sr - i)
decreasing_by
  · -- → copyValueWF on element: src.setElem sr i < sr ⇒ primary drops
    have : (src.setElem sr i).toNat < sr.toNat := by
      simpa [UInt32.lt_iff_toNat_lt] using (ValidAt.set h hset hi).1
    exact Prod.Lex.left _ _ (by omega)
  · -- → copySetWF (i → i+1): same primary, same phase, index drops
    exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

/-- Copy record fields `[i..)` of `sr` into `dst`, accumulating (keyRef,valRef). -/
def copyRecWF (src : Arena) (sr : Ref) (hrec : src.tag sr = TAG_REC)
    (dst : Arena) (i : Nat) (acc : List (Ref × Ref)) (h : ValidAt src sr) : Arena × List (Ref × Ref) :=
  if hi : i < src.recCount sr then
    let kv := src.recField sr i
    let (dst, kr) := dst.pushStr (src.readStr kv.1)
    let (dst, vr) := copyValueWF src kv.2 dst (ValidAt.rec h hrec hi).2.2
    copyRecWF src sr hrec dst (i + 1) ((kr, vr) :: acc) h
  else (dst, acc.reverse)
termination_by (sr.toNat, 0, src.recCount sr - i)
decreasing_by
  · -- → copyValueWF on value ref: (src.recField sr i).2 < sr ⇒ primary drops
    have : ((src.recField sr i).2).toNat < sr.toNat := by
      simpa [UInt32.lt_iff_toNat_lt] using (ValidAt.rec h hrec hi).2.1
    exact Prod.Lex.left _ _ (by omega)
  · -- → copyRecWF (i → i+1): same primary, same phase, index drops
    exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

end

/-- Equality of two stack cells, total version. Scalars compare inline; composites
    go through `refEqWF`. Mirrors `cellEq` in `VM.lean`. -/
public def cellEqWF (a : Arena) (t₁ : UInt8) (p₁ : UInt64) (t₂ : UInt8) (p₂ : UInt64)
    (h₁ : ValidAt a p₁.toUInt32) (h₂ : ValidAt a p₂.toUInt32) : Bool :=
  if t₁ != t₂ then false
  else if t₁ == TAG_BOOL then (p₁ != 0) == (p₂ != 0)
  else if t₁ == TAG_INT then p₁ == p₂
  else refEqWF a t₁ p₁.toUInt32 t₂ p₂.toUInt32 h₁ h₂

/-- Any element of set `rb` (count `nb`) is in set `ra`. Total: decreasing on
    `nb - j`; the inner membership is `setMemWF`. Mirrors `anyInSet` in `VM.lean`.

    The computational shape is identical to the original (global-WF) version: the
    only guard is
    `j >= nb`, and every `j < nb` unconditionally reads `a.setElem rb j` and runs
    `setMemWF`. Element validity is supplied by the erased hypotheses
    `htag : a.tag rb = TAG_SET` and `hcount : nb ≤ a.setCount rb`: from `j < nb`
    these give `j < a.setCount rb`, so `ValidAt.set hb htag` yields the element's
    `ValidAt`. No new runtime branch. -/
public def anyInSetWF (a : Arena) (rb : Ref) (nb : Nat) (ra : Ref) (na j : Nat)
    (hb : ValidAt a rb) (ha : ValidAt a ra)
    (htag : a.tag rb = TAG_SET) (hcount : nb ≤ a.setCount rb) : Bool :=
  if hj : j >= nb then false
  else
    let e := a.setElem rb j
    if setMemWF a e (a.tag e) ra na 0
        (ValidAt.set hb htag (by omega : j < a.setCount rb)).2 ha then true
    else anyInSetWF a rb nb ra na (j + 1) hb ha htag hcount
termination_by nb - j
decreasing_by simp_wf; omega

end Cedarx.Packed
