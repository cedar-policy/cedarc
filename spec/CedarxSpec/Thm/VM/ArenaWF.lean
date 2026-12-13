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
  CedarxSpec.Thm.VM.ArenaWF — allocation-aware well-formedness for
  the packed arena, and the fact that the appenders preserve/establish it.

  The global `Arena.WF` (a flat `∀ r, …`) is NOT establishable by the builders:
  after appending a scalar, a ref pointing *into* the scalar's payload bytes can
  read `tag = TAG_SET` and then `setElem` reads garbage with no `< r` bound. So
  the invariant must only constrain *allocated value starts*, and the recursion
  must carry "this ref is a valid value start". `ValidAt a r` is that predicate,
  defined by well-founded recursion on the offset `r.toNat`: a set's/record's
  element refs are strictly below `r` (true because the arena is append-only, so
  elements were written earlier) and are themselves `ValidAt`.

  `ValidAt` is a `Prop`: an erased argument. Threading it through the equality/
  copy/run functions does not change compiled code.
-/
module

public import CedarxSpec.Exec.Arena
public import CedarxSpec.Thm.VM.ByteLemmas
import all CedarxSpec.Exec.Arena
import all CedarxSpec.Exec.Bytes

namespace Cedarx.Packed

open Cedar.Spec

/-- `r` is a valid value start in arena `a`: `r` is in bounds, its tag is one of
    the seven legal tags, its reader byte-range is within `a.size`, and if it is a
    set/record then every element ref is strictly below `r` (so the recursion
    terminates on the offset) and is itself valid.

    The in-bounds clauses (`… ≤ a.size`) are what lets `ValidAt` transfer across
    an append: every byte `ValidAt` reads lies in `[0, a.size)`, which an append
    leaves untouched. Well-founded on `r.toNat`; recursive calls are on element
    refs `< r`, guarded by a dependent `if`. -/
public def ValidAt (a : Arena) (r : Ref) : Prop :=
  r.toNat < a.size ∧
  (a.tag r = TAG_BOOL ∨ isNum (a.tag r) ∨ a.tag r = TAG_STR ∨
   a.tag r = TAG_UID ∨ a.tag r = TAG_SET ∨ a.tag r = TAG_REC ∨ a.tag r = TAG_IP) ∧
  (a.tag r = TAG_SET →
     r.toNat + 5 + 4 * a.setCount r ≤ a.size ∧
     ∀ i, i < a.setCount r →
       a.setElem r i < r ∧
       (if _ : a.setElem r i < r then ValidAt a (a.setElem r i) else True)) ∧
  (a.tag r = TAG_REC →
     r.toNat + 5 + 8 * a.recCount r ≤ a.size ∧
     ∀ i, i < a.recCount r →
       (a.recField r i).1 < r ∧ (a.recField r i).2 < r ∧
       (if _ : (a.recField r i).2 < r then ValidAt a (a.recField r i).2 else True))
termination_by r.toNat
decreasing_by
  all_goals (simp_wf; simp_all [UInt32.lt_iff_toNat_lt])

/-! ### `ValidAt` accessors (unfold the well-founded definition once) -/

/-- The tag of a valid ref is one of the seven legal tags. -/
public theorem ValidAt.tag_legal {a : Arena} {r : Ref} (h : ValidAt a r) :
    a.tag r = TAG_BOOL ∨ isNum (a.tag r) ∨ a.tag r = TAG_STR ∨
    a.tag r = TAG_UID ∨ a.tag r = TAG_SET ∨ a.tag r = TAG_REC ∨ a.tag r = TAG_IP := by
  rw [ValidAt] at h; exact h.2.1

/-- A valid ref is in bounds. -/
public theorem ValidAt.lt_size {a : Arena} {r : Ref} (h : ValidAt a r) :
    r.toNat < a.size := by
  rw [ValidAt] at h; exact h.1

/-- A set element of a valid set ref is strictly below it and itself valid. -/
public theorem ValidAt.set {a : Arena} {r : Ref} (h : ValidAt a r)
    (ht : a.tag r = TAG_SET) {i : Nat} (hi : i < a.setCount r) :
    a.setElem r i < r ∧ ValidAt a (a.setElem r i) := by
  rw [ValidAt] at h
  have hb := (h.2.2.1 ht).2 i hi
  refine ⟨hb.1, ?_⟩
  have := hb.2
  simp only [hb.1, dite_eq_left] at this
  exact this

/-- The set table of a valid set ref is within bounds. -/
public theorem ValidAt.set_bound {a : Arena} {r : Ref} (h : ValidAt a r)
    (ht : a.tag r = TAG_SET) : r.toNat + 5 + 4 * a.setCount r ≤ a.size := by
  rw [ValidAt] at h; exact (h.2.2.1 ht).1

/-- A record field of a valid record ref: key and value refs are below it and
    the value ref is itself valid. -/
public theorem ValidAt.rec {a : Arena} {r : Ref} (h : ValidAt a r)
    (ht : a.tag r = TAG_REC) {i : Nat} (hi : i < a.recCount r) :
    (a.recField r i).1 < r ∧ (a.recField r i).2 < r ∧ ValidAt a (a.recField r i).2 := by
  rw [ValidAt] at h
  have hb := (h.2.2.2 ht).2 i hi
  refine ⟨hb.1, hb.2.1, ?_⟩
  have := hb.2.2
  simp only [hb.2.1, dite_eq_left] at this
  exact this

/-- The record table of a valid record ref is within bounds. -/
public theorem ValidAt.rec_bound {a : Arena} {r : Ref} (h : ValidAt a r)
    (ht : a.tag r = TAG_REC) : r.toNat + 5 + 8 * a.recCount r ≤ a.size := by
  rw [ValidAt] at h; exact (h.2.2.2 ht).1

/-! ### Append extension: `a'` keeps every byte of `a` and is at least as long -/

/-- `a'` extends `a`: it is at least as long and agrees on every old byte. Every
    appender produces such an extension (it only adds bytes at the end). -/
public def Extends (a a' : Arena) : Prop :=
  a.size ≤ a'.size ∧ ∀ i, i < a.size → a'.data.get! i = a.data.get! i

public theorem Extends.refl (a : Arena) : Extends a a := ⟨Nat.le_refl _, fun _ _ => Eq.refl _⟩

/-- Readers at an in-bounds offset are invariant under an extension. The
    `readU8`/`readU32` of the arena only touch bytes `< a.size`, which `Extends`
    preserves. -/
theorem readU8_ext {a a' : Arena} (he : Extends a a') {off : Nat} (h : off < a.size) :
    readU8 a'.data off = readU8 a.data off := by
  simp only [readU8]; exact he.2 off h

theorem readU32_ext {a a' : Arena} (he : Extends a a') {off : Nat} (h : off + 4 ≤ a.size) :
    readU32 a'.data off = readU32 a.data off := by
  simp only [readU32]
  rw [he.2 off (by omega), he.2 (off+1) (by omega),
      he.2 (off+2) (by omega), he.2 (off+3) (by omega)]

theorem readU64_ext {a a' : Arena} (he : Extends a a') {off : Nat} (h : off + 8 ≤ a.size) :
    readU64 a'.data off = readU64 a.data off := by
  simp only [readU64]
  rw [he.2 off (by omega), he.2 (off+1) (by omega), he.2 (off+2) (by omega),
      he.2 (off+3) (by omega), he.2 (off+4) (by omega), he.2 (off+5) (by omega),
      he.2 (off+6) (by omega), he.2 (off+7) (by omega)]

/-- `tag` agrees under an extension for an in-bounds ref. -/
theorem tag_ext {a a' : Arena} (he : Extends a a') {r : Ref} (h : r.toNat < a.size) :
    a'.tag r = a.tag r := by
  simp only [Arena.tag]; exact readU8_ext he h

theorem setCount_ext {a a' : Arena} (he : Extends a a') {r : Ref}
    (h : r.toNat + 5 ≤ a.size) : a'.setCount r = a.setCount r := by
  simp only [Arena.setCount]; rw [readU32_ext he (by omega)]

theorem recCount_ext {a a' : Arena} (he : Extends a a') {r : Ref}
    (h : r.toNat + 5 ≤ a.size) : a'.recCount r = a.recCount r := by
  simp only [Arena.recCount]; rw [readU32_ext he (by omega)]

theorem setElem_ext {a a' : Arena} (he : Extends a a') {r : Ref} {i : Nat}
    (h : r.toNat + 5 + 4 * i + 4 ≤ a.size) : a'.setElem r i = a.setElem r i := by
  simp only [Arena.setElem]; rw [readU32_ext he (by omega)]

theorem recField_ext {a a' : Arena} (he : Extends a a') {r : Ref} {i : Nat}
    (h : r.toNat + 5 + 8 * i + 8 ≤ a.size) : a'.recField r i = a.recField r i := by
  simp only [Arena.recField]; rw [readU32_ext he (by omega), readU32_ext he (by omega)]

/-- `ValidAt` transfers along an extension: everything it reads is in `[0,a.size)`,
    which `a'` preserves. Strong induction on `r.toNat` (sub-elements are `< r`). -/
public theorem ValidAt.extend {a a' : Arena} (he : Extends a a') (r : Ref)
    (h : ValidAt a r) : ValidAt a' r := by
  -- strong induction on the offset
  have hmeasure : ∀ n : Nat, ∀ r : Ref, r.toNat = n → ValidAt a r → ValidAt a' r := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro r hr hv
      have hlt : r.toNat < a.size := hv.lt_size
      have hsize : a.size ≤ a'.size := he.1
      have htag : a'.tag r = a.tag r := tag_ext he hlt
      rw [ValidAt]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · -- tag legal
        rw [htag]; exact hv.tag_legal
      · -- set branch
        intro hset'
        have hset : a.tag r = TAG_SET := by rw [← htag]; exact hset'
        have hbound : r.toNat + 5 + 4 * a.setCount r ≤ a.size := hv.set_bound hset
        have hcount : a'.setCount r = a.setCount r := setCount_ext he (by omega)
        refine ⟨?_, ?_⟩
        · rw [hcount]; omega
        · intro i hi'
          have hi : i < a.setCount r := by rw [← hcount]; exact hi'
          have helem : a'.setElem r i = a.setElem r i :=
            setElem_ext he (by have := hv.set_bound hset; omega)
          have hs := hv.set hset hi
          rw [helem]
          refine ⟨hs.1, ?_⟩
          have hlt2 : a.setElem r i < r := hs.1
          have : (a.setElem r i).toNat < n := by
            rw [← hr]; exact (UInt32.lt_iff_toNat_lt).mp hlt2
          have hrec := ih _ this (a.setElem r i) rfl hs.2
          simp only [hs.1, dite_eq_left]
          exact hrec
      · -- rec branch
        intro hrec'
        have hrect : a.tag r = TAG_REC := by rw [← htag]; exact hrec'
        have hbound : r.toNat + 5 + 8 * a.recCount r ≤ a.size := hv.rec_bound hrect
        have hcount : a'.recCount r = a.recCount r := recCount_ext he (by omega)
        refine ⟨?_, ?_⟩
        · rw [hcount]; omega
        · intro i hi'
          have hi : i < a.recCount r := by rw [← hcount]; exact hi'
          have hfield : a'.recField r i = a.recField r i :=
            recField_ext he (by have := hv.rec_bound hrect; omega)
          have hf := hv.rec hrect hi
          rw [hfield]
          refine ⟨hf.1, hf.2.1, ?_⟩
          have hlt2 : (a.recField r i).2 < r := hf.2.1
          have : ((a.recField r i).2).toNat < n := by
            rw [← hr]; exact (UInt32.lt_iff_toNat_lt).mp hlt2
          have hv2 := ih _ this (a.recField r i).2 rfl hf.2.2
          simp only [hf.2.1, dite_eq_left]
          exact hv2
  exact hmeasure r.toNat r rfl h

/-! ### Appenders preserve and establish `ValidAt`

Two groups below. First, every appender `Extends` the arena it was given: it
only adds bytes at the end, so old bytes and the old size are preserved. Second,
each scalar appender establishes `ValidAt` at the fresh ref it returns.

The appenders write through `pushU8`/`pushU32`/`pushU64`/`pushBytes`, so the
`Extends` proofs are a chain of single-writer preservation facts. I state that
chain at the buffer level as `ExtendsData`, which is `Extends` with the arena
wrapper peeled off, so it composes transitively without re-deriving the arena
size equalities at each step. -/

/-- Buffer-level restatement of `Extends`: `b'` keeps every byte of `b` below
    `b.size` and is at least as long. Appenders chain several of these. -/
private def ExtendsData (b b' : ByteArray) : Prop :=
  b.size ≤ b'.size ∧ ∀ i, i < b.size → b'.get! i = b.get! i

private theorem edata_refl (b : ByteArray) : ExtendsData b b :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem edata_trans {b b' b'' : ByteArray}
    (h1 : ExtendsData b b') (h2 : ExtendsData b' b'') : ExtendsData b b'' := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun i hi => ?_⟩
  rw [h2.2 i (Nat.lt_of_lt_of_le hi h1.1), h1.2 i hi]

private theorem edata_pushU8 (b : ByteArray) (v : UInt8) : ExtendsData b (pushU8 b v) := by
  constructor
  · unfold pushU8; simp only [ByteArray.size_push]; omega
  · intro i hi; simp only [pushU8]; exact getElem!_push_lt b v i hi

private theorem edata_pushU32 (b : ByteArray) (w : UInt32) : ExtendsData b (pushU32 b w) := by
  constructor
  · unfold pushU32; simp only [ByteArray.size_push]; omega
  · intro i hi
    have := readU8_pushU32_lt b w i hi
    simpa only [readU8] using this

private theorem edata_pushU64 (b : ByteArray) (w : UInt64) : ExtendsData b (pushU64 b w) := by
  constructor
  · unfold pushU64; simp only [ByteArray.size_push]; omega
  · intro i hi
    have := readU8_pushU64_lt b w i hi
    simpa only [readU8] using this

private theorem edata_pushI64 (b : ByteArray) (v : Int64) : ExtendsData b (pushI64 b v) := by
  unfold pushI64; exact edata_pushU64 b v.toUInt64

private theorem edata_pushBytes (b c : ByteArray) : ExtendsData b (pushBytes b c) := by
  constructor
  · unfold pushBytes; simp only [ByteArray.size_append]; omega
  · intro i hi
    have := readU8_pushBytes_lt b c i hi
    simpa only [readU8, pushBytes] using this

/-- The set/record writers end in a `foldl` of `pushU32`; the fold only appends,
    so the pre-fold buffer is preserved. -/
private theorem edata_foldl_pushU32 (d : ByteArray) (elems : List Ref) :
    ExtendsData d (elems.foldl (fun d r => pushU32 d r) d) := by
  induction elems generalizing d with
  | nil => exact edata_refl d
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact edata_trans (edata_pushU32 d x) (ih (pushU32 d x))

private theorem edata_foldl_pushRec (d : ByteArray) (fields : List (Ref × Ref)) :
    ExtendsData d (fields.foldl (fun d (k, v) => pushU32 (pushU32 d k) v) d) := by
  induction fields generalizing d with
  | nil => exact edata_refl d
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.foldl_cons]
    exact edata_trans (edata_trans (edata_pushU32 d k) (edata_pushU32 (pushU32 d k) v))
      (ih (pushU32 (pushU32 d k) v))

private theorem extends_of_data {a a' : Arena} (h : ExtendsData a.data a'.data) :
    Extends a a' := ⟨h.1, h.2⟩

/-! #### Appenders extend the arena -/

/-- `pushBool` only appends, so it extends `a`. -/
public theorem pushBool_extends (a : Arena) (v : Bool) : Extends a (a.pushBool v).1 := by
  apply extends_of_data; unfold Arena.pushBool
  exact edata_trans (edata_pushU8 a.data TAG_BOOL) (edata_pushU8 _ (if v then 1 else 0))

/-- `pushNum` only appends, so it extends `a`. -/
public theorem pushNum_extends (a : Arena) (t : UInt8) (v : Int64) : Extends a (a.pushNum t v).1 := by
  apply extends_of_data; unfold Arena.pushNum
  exact edata_trans (edata_pushU8 a.data t) (edata_pushI64 _ v)

/-- `pushInt` only appends, so it extends `a`. -/
public theorem pushInt_extends (a : Arena) (v : Int64) : Extends a (a.pushInt v).1 :=
  pushNum_extends a TAG_INT v

/-- `pushStr` only appends, so it extends `a`. -/
public theorem pushStr_extends (a : Arena) (s : String) : Extends a (a.pushStr s).1 := by
  apply extends_of_data; unfold Arena.pushStr
  exact edata_trans (edata_pushU8 a.data TAG_STR)
    (edata_trans (edata_pushU32 _ s.toUTF8.size.toUInt32) (edata_pushBytes _ s.toUTF8))

/-- `pushUid` only appends, so it extends `a`. -/
public theorem pushUid_extends (a : Arena) (ty eid : String) :
    Extends a (a.pushUid ty eid).1 := by
  apply extends_of_data; unfold Arena.pushUid
  exact edata_trans (edata_pushU8 a.data TAG_UID)
    (edata_trans (edata_pushU32 _ ty.toUTF8.size.toUInt32)
      (edata_trans (edata_pushBytes _ ty.toUTF8)
        (edata_trans (edata_pushU32 _ eid.toUTF8.size.toUInt32)
          (edata_pushBytes _ eid.toUTF8))))

/-- `pushIp` only appends, so it extends `a`. -/
public theorem pushIp_extends (a : Arena) (v6 : Bool) (pre : UInt8) (hi lo : UInt64) :
    Extends a (a.pushIp v6 pre hi lo).1 := by
  apply extends_of_data; unfold Arena.pushIp
  exact edata_trans (edata_pushU8 a.data TAG_IP)
    (edata_trans (edata_pushU8 _ _) (edata_trans (edata_pushU8 _ pre)
      (edata_trans (edata_pushU64 _ hi) (edata_pushU64 _ lo))))

public theorem pushIpNet_extends (a : Arena) (ip : IPAddr) : Extends a (a.pushIpNet ip).1 := by
  unfold Arena.pushIpNet; exact pushIp_extends a _ _ _ _

/-- `pushSet` only appends, so it extends `a`. -/
public theorem pushSet_extends (a : Arena) (elems : List Ref) :
    Extends a (a.pushSet elems).1 := by
  apply extends_of_data; unfold Arena.pushSet
  exact edata_trans (edata_pushU8 a.data TAG_SET)
    (edata_trans (edata_pushU32 _ elems.length.toUInt32) (edata_foldl_pushU32 _ elems))

/-- `pushRec` only appends, so it extends `a`. -/
public theorem pushRec_extends (a : Arena) (fields : List (Ref × Ref)) :
    Extends a (a.pushRec fields).1 := by
  apply extends_of_data; unfold Arena.pushRec
  exact edata_trans (edata_pushU8 a.data TAG_REC)
    (edata_trans (edata_pushU32 _ fields.length.toUInt32) (edata_foldl_pushRec _ fields))

/-! #### Scalar appenders establish `ValidAt` at the fresh ref

For a scalar, the only hard part is that the tag reads back as the right value:
the tag byte is written first, at the old cursor `a.data.size`, then the payload
bytes are appended after it. Reading the tag is therefore a read at an old
offset relative to the later appends, which `ExtendsData` preserves, composed
with the fact that the first `pushU8` put it there. The set/record branches of
`ValidAt` are vacuous because the tag is not `TAG_SET`/`TAG_REC`. -/

/-- `(n.toUInt32).toNat = n` as long as `n < 2^32`; the size-bound hypotheses of
    the `*_validAt` lemmas exist only to supply this. `UInt32.size = 2^32`. -/
private theorem toNat_size_toUInt32 (n : Nat) (h : n < UInt32.size) :
    (n.toUInt32).toNat = n := by
  have : n < 4294967296 := by unfold UInt32.size at h; omega
  exact UInt32.toNat_ofNat_of_lt' this

/-- The tag byte written first at the cursor is still there after the rest of
    the value's bytes are appended. -/
private theorem tag_fresh {a : Arena} {tag : UInt8} {b' : ByteArray}
    (hb : ExtendsData (pushU8 a.data tag) b') :
    readU8 b' a.data.size = tag := by
  have hlt : a.data.size < (pushU8 a.data tag).size := by
    unfold pushU8; simp only [ByteArray.size_push]; omega
  have := hb.2 a.data.size hlt
  simp only [readU8]
  rw [this]
  have := readU8_push_at a.data tag
  simpa only [readU8] using this

/-- `pushBool` establishes `ValidAt` at its fresh ref. -/
public theorem pushBool_validAt (a : Arena) (v : Bool)
    (hsz : a.data.size + 2 < UInt32.size) :
    ValidAt (a.pushBool v).1 (a.pushBool v).2 := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushBool v).2 = a.data.size.toUInt32 := rfl
  have hdata : (a.pushBool v).1.data
      = pushU8 (pushU8 a.data TAG_BOOL) (if v then 1 else 0) := rfl
  have htag : (a.pushBool v).1.tag (a.pushBool v).2 = TAG_BOOL := by
    simp only [Arena.tag, hrv, hr, hdata]
    exact tag_fresh (a := a) (tag := TAG_BOOL)
      (b' := pushU8 (pushU8 a.data TAG_BOOL) (if v then 1 else 0))
      (edata_pushU8 (pushU8 a.data TAG_BOOL) (if v then 1 else 0))
  have hsize : (a.pushBool v).1.size = a.data.size + 2 := by
    simp only [Arena.size, hdata]; unfold pushU8; simp only [ByteArray.size_push]
  rw [ValidAt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrv, hr, hsize]; omega
  · left; exact htag
  · intro h; rw [htag] at h; exact absurd h (by decide)
  · intro h; rw [htag] at h; exact absurd h (by decide)

@[simp] public theorem isNum_bool : isNum TAG_BOOL = false := by decide
@[simp] public theorem isNum_int : isNum TAG_INT = true := by decide
@[simp] public theorem isNum_str : isNum TAG_STR = false := by decide
@[simp] public theorem isNum_uid : isNum TAG_UID = false := by decide
@[simp] public theorem isNum_set : isNum TAG_SET = false := by decide
@[simp] public theorem isNum_rec : isNum TAG_REC = false := by decide
@[simp] public theorem isNum_ip : isNum TAG_IP = false := by decide
@[simp] public theorem isNum_dec : isNum TAG_DEC = true := by decide
@[simp] public theorem isNum_dt : isNum TAG_DT = true := by decide
@[simp] public theorem isNum_dur : isNum TAG_DUR = true := by decide

/-- A number tag is not the tag of a set or a record. -/
public theorem isNum_ne_set {t : UInt8} (h : isNum t = true) : t ≠ TAG_SET := by
  intro e; rw [e] at h; exact absurd h (by decide)

public theorem isNum_ne_rec {t : UInt8} (h : isNum t = true) : t ≠ TAG_REC := by
  intro e; rw [e] at h; exact absurd h (by decide)

/-- `pushNum` of a number tag establishes `ValidAt` at its fresh ref. -/
public theorem pushNum_validAt (a : Arena) {t : UInt8} (ht : isNum t = true) (v : Int64)
    (hsz : a.data.size + 9 < UInt32.size) :
    ValidAt (a.pushNum t v).1 (a.pushNum t v).2 := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushNum t v).2 = a.data.size.toUInt32 := rfl
  have hdata : (a.pushNum t v).1.data = pushI64 (pushU8 a.data t) v := rfl
  have htag : (a.pushNum t v).1.tag (a.pushNum t v).2 = t := by
    simp only [Arena.tag, hrv, hr, hdata]
    exact tag_fresh (a := a) (tag := t) (b' := pushI64 (pushU8 a.data t) v)
      (edata_pushI64 (pushU8 a.data t) v)
  have hsize : (a.pushNum t v).1.size = a.data.size + 9 := by
    simp only [Arena.size, hdata]; unfold pushI64 pushU64 pushU8
    simp only [ByteArray.size_push]
  rw [ValidAt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrv, hr, hsize]; omega
  · right; left; rw [htag]; exact ht
  · intro h; rw [htag] at h; exact absurd h (isNum_ne_set ht)
  · intro h; rw [htag] at h; exact absurd h (isNum_ne_rec ht)

/-- `pushInt` establishes `ValidAt` at its fresh ref. -/
public theorem pushInt_validAt (a : Arena) (v : Int64)
    (hsz : a.data.size + 9 < UInt32.size) :
    ValidAt (a.pushInt v).1 (a.pushInt v).2 :=
  pushNum_validAt a (t := TAG_INT) (by decide) v hsz

/-- `pushIp` establishes `ValidAt` at its fresh ref. -/
public theorem pushIp_validAt (a : Arena) (v6 : Bool) (pre : UInt8) (hi lo : UInt64)
    (hsz : a.data.size + 19 < UInt32.size) :
    ValidAt (a.pushIp v6 pre hi lo).1 (a.pushIp v6 pre hi lo).2 := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushIp v6 pre hi lo).2 = a.data.size.toUInt32 := rfl
  have hdata : (a.pushIp v6 pre hi lo).1.data = pushU64 (pushU64 (pushU8 (pushU8
      (pushU8 a.data TAG_IP) (if v6 then 1 else 0)) pre) hi) lo := rfl
  have htag : (a.pushIp v6 pre hi lo).1.tag (a.pushIp v6 pre hi lo).2 = TAG_IP := by
    simp only [Arena.tag, hrv, hr, hdata]
    exact tag_fresh (a := a) (tag := TAG_IP)
      (edata_trans (edata_pushU8 _ _) (edata_trans (edata_pushU8 _ pre)
        (edata_trans (edata_pushU64 _ hi) (edata_pushU64 _ lo))))
  have hsize : (a.pushIp v6 pre hi lo).1.size = a.data.size + 19 := by
    simp only [Arena.size, hdata]; unfold pushU64 pushU8
    simp only [ByteArray.size_push]
  rw [ValidAt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrv, hr, hsize]; omega
  · right; right; right; right; right; right; exact htag
  · intro h; rw [htag] at h; exact absurd h (by decide)
  · intro h; rw [htag] at h; exact absurd h (by decide)

/-- `pushStr` establishes `ValidAt` at its fresh ref. -/
public theorem pushStr_validAt (a : Arena) (s : String)
    (hsz : a.data.size + 5 + s.toUTF8.size < UInt32.size) :
    ValidAt (a.pushStr s).1 (a.pushStr s).2 := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushStr s).2 = a.data.size.toUInt32 := rfl
  have hdata : (a.pushStr s).1.data
      = pushBytes (pushU32 (pushU8 a.data TAG_STR) s.toUTF8.size.toUInt32) s.toUTF8 := rfl
  have htag : (a.pushStr s).1.tag (a.pushStr s).2 = TAG_STR := by
    simp only [Arena.tag, hrv, hr, hdata]
    exact tag_fresh (a := a) (tag := TAG_STR)
      (b' := pushBytes (pushU32 (pushU8 a.data TAG_STR) s.toUTF8.size.toUInt32) s.toUTF8)
      (edata_trans (edata_pushU32 (pushU8 a.data TAG_STR) s.toUTF8.size.toUInt32)
        (edata_pushBytes _ s.toUTF8))
  have hsize : (a.pushStr s).1.size = a.data.size + 5 + s.toUTF8.size := by
    simp only [Arena.size, hdata]; unfold pushBytes pushU32 pushU8
    simp only [ByteArray.size_append, ByteArray.size_push]
  rw [ValidAt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrv, hr, hsize]; omega
  · right; right; left; exact htag
  · intro h; rw [htag] at h; exact absurd h (by decide)
  · intro h; rw [htag] at h; exact absurd h (by decide)

/-- `pushUid` establishes `ValidAt` at its fresh ref. -/
public theorem pushUid_validAt (a : Arena) (ty eid : String)
    (hsz : a.data.size + 9 + ty.toUTF8.size + eid.toUTF8.size < UInt32.size) :
    ValidAt (a.pushUid ty eid).1 (a.pushUid ty eid).2 := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushUid ty eid).2 = a.data.size.toUInt32 := rfl
  have hdata : (a.pushUid ty eid).1.data
      = pushBytes (pushU32 (pushBytes (pushU32 (pushU8 a.data TAG_UID)
          ty.toUTF8.size.toUInt32) ty.toUTF8) eid.toUTF8.size.toUInt32) eid.toUTF8 := rfl
  have htag : (a.pushUid ty eid).1.tag (a.pushUid ty eid).2 = TAG_UID := by
    simp only [Arena.tag, hrv, hr, hdata]
    refine tag_fresh (a := a) (tag := TAG_UID) ?_
    exact edata_trans (edata_pushU32 (pushU8 a.data TAG_UID) ty.toUTF8.size.toUInt32)
      (edata_trans (edata_pushBytes _ ty.toUTF8)
        (edata_trans (edata_pushU32 _ eid.toUTF8.size.toUInt32)
          (edata_pushBytes _ eid.toUTF8)))
  have hsize : (a.pushUid ty eid).1.size
      = a.data.size + 9 + ty.toUTF8.size + eid.toUTF8.size := by
    simp only [Arena.size, hdata]; unfold pushBytes pushU32 pushU8
    simp only [ByteArray.size_append, ByteArray.size_push]; omega
  rw [ValidAt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrv, hr, hsize]; omega
  · right; right; right; left; exact htag
  · intro h; rw [htag] at h; exact absurd h (by decide)
  · intro h; rw [htag] at h; exact absurd h (by decide)

/-! #### `foldl pushU32` size and indexing

The set/record payload is `List.foldl pushU32 d elems`. Three facts about it:
its size grows by `4 * length`, a read wholly below `d.size` is preserved, and
the `i`-th word reads back `elems[i]` at `d.size + 4*i`. -/

/-- The `foldl pushU32` payload grows by `4 * length`. -/
private theorem size_foldl_pushU32 (d : ByteArray) (elems : List Ref) :
    (elems.foldl (fun d r => pushU32 d r) d).size = d.size + 4 * elems.length := by
  induction elems generalizing d with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (pushU32 d x), size_pushU32]
    omega

/-- A read wholly below `d.size` is preserved through the `foldl pushU32`. -/
private theorem readU32_foldl_pushU32_lt (d : ByteArray) (elems : List Ref)
    (off : Nat) (h : off + 4 ≤ d.size) :
    readU32 (elems.foldl (fun d r => pushU32 d r) d) off = readU32 d off := by
  induction elems generalizing d with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (pushU32 d x) (by rw [size_pushU32]; omega), readU32_pushU32_lt d x off h]

/-- The `i`-th word of the `foldl pushU32` reads back `elems[i]` at
    `d.size + 4*i`. The `i`-th `pushU32` lands at `d.size + 4*i`; later pushes
    preserve it (they only touch `≥` that offset's end). -/
private theorem readU32_foldl_pushU32_at (d : ByteArray) (elems : List Ref)
    (i : Nat) (hi : i < elems.length) :
    readU32 (elems.foldl (fun d r => pushU32 d r) d) (d.size + 4 * i)
      = elems[i]! := by
  induction elems generalizing d i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.foldl_cons]
    match i with
    | 0 =>
      simp only [Nat.mul_zero, Nat.add_zero, List.getElem!_cons_zero]
      -- read at d.size: x was written by (pushU32 d x) at d.size, preserved by xs
      rw [readU32_foldl_pushU32_lt (pushU32 d x) xs d.size (by rw [size_pushU32]; omega)]
      exact readU32_pushU32_at d x rfl
    | k + 1 =>
      have hk : k < xs.length := by simp only [List.length_cons] at hi; omega
      have := ih (pushU32 d x) k hk
      rw [size_pushU32] at this
      simp only [List.getElem!_cons_succ]
      have harith : d.size + 4 * (k + 1) = d.size + 4 + 4 * k := by omega
      rw [harith]
      exact this

/-! #### `pushSet_validAt`

`pushSet` writes `[TAG_SET][u32 count][count × u32 elem]`. Establishing `ValidAt`
at the fresh ref `R = a.data.size.toUInt32`:
- tag reads back `TAG_SET` (the first byte, preserved by the later appends);
- `setCount R = elems.length` (the count word, round-tripped, `.toNat` of the
  length under the size bound);
- `setElem R i = elems[i]` (the `i`-th word of the `foldl`, by the indexing
  lemma `readU32_foldl_pushU32_at`);
- each `elems[i] < R` and `ValidAt a' elems[i]` (from `hv`, lifted by
  `ValidAt.extend` along `pushSet_extends`). -/
public theorem pushSet_validAt (a : Arena) (elems : List Ref)
    (hsz : a.data.size + 5 + 4 * elems.length < UInt32.size)
    (hv : ∀ r ∈ elems, r < a.data.size.toUInt32 ∧ ValidAt a r) :
    ValidAt (a.pushSet elems).1 (a.pushSet elems).2 := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushSet elems).2 = a.data.size.toUInt32 := rfl
  -- payload decomposition
  have hdata : (a.pushSet elems).1.data
      = elems.foldl (fun d r => pushU32 d r)
          (pushU32 (pushU8 a.data TAG_SET) elems.length.toUInt32) := rfl
  -- base buffer before the element fold: [tag][count]
  have hbasesize : (pushU32 (pushU8 a.data TAG_SET) elems.length.toUInt32).size
      = a.data.size + 5 := by
    rw [size_pushU32]; simp only [pushU8, ByteArray.size_push]
  -- final size
  have hsize : (a.pushSet elems).1.size = a.data.size + 5 + 4 * elems.length := by
    simp only [Arena.size, hdata]
    rw [size_foldl_pushU32, hbasesize]
  -- the extension, for lifting element validity
  have hext : Extends a (a.pushSet elems).1 := pushSet_extends a elems
  -- tag reads back TAG_SET
  have htag : (a.pushSet elems).1.tag (a.pushSet elems).2 = TAG_SET := by
    simp only [Arena.tag, hrv, hr, hdata]
    refine tag_fresh (a := a) (tag := TAG_SET) ?_
    exact edata_trans (edata_pushU32 (pushU8 a.data TAG_SET) elems.length.toUInt32)
      (edata_foldl_pushU32 _ elems)
  -- count reads back elems.length
  have hcount : (a.pushSet elems).1.setCount (a.pushSet elems).2 = elems.length := by
    simp only [Arena.setCount, hrv, hr, hdata]
    -- read at a.data.size + 1 : preserved by the fold, then round-trip on base
    rw [readU32_foldl_pushU32_lt _ elems (a.data.size + 1) (by rw [hbasesize]; omega)]
    -- base = pushU32 (pushU8 a.data TAG_SET) len; its count word is at (pushU8 ..).size
    have hpos : a.data.size + 1 = (pushU8 a.data TAG_SET).size := by
      simp only [pushU8, ByteArray.size_push]
    rw [hpos, readU32_pushU32_at _ _ rfl]
    exact toNat_size_toUInt32 _ (by omega)
  -- elements read back
  have helem : ∀ i, i < elems.length →
      (a.pushSet elems).1.setElem (a.pushSet elems).2 i = elems[i]! := by
    intro i hi
    simp only [Arena.setElem, hrv, hr, hdata]
    have hpos : a.data.size + 5 + i * 4
        = (pushU32 (pushU8 a.data TAG_SET) elems.length.toUInt32).size + 4 * i := by
      rw [hbasesize]; omega
    rw [hpos, readU32_foldl_pushU32_at _ elems i hi]
  -- assemble
  rw [ValidAt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrv, hr, hsize]; omega
  · right; right; right; right; left; exact htag
  · intro _
    refine ⟨?_, ?_⟩
    · rw [hcount, hsize, hrv, hr]; omega
    · intro i hi
      rw [hcount] at hi
      have hge : elems[i]! = elems[i]'hi := getElem!_pos elems i hi
      have hmem : elems[i]! ∈ elems := by rw [hge]; exact List.getElem_mem hi
      have hvi := hv elems[i]! hmem
      have helemi := helem i hi
      have hlt : (a.pushSet elems).1.setElem (a.pushSet elems).2 i < (a.pushSet elems).2 := by
        rw [helemi, hrv]; exact hvi.1
      refine ⟨hlt, ?_⟩
      simp only [hlt, dite_eq_left]
      rw [helemi]
      exact ValidAt.extend hext elems[i]! hvi.2
  · intro h; rw [htag] at h; exact absurd h (by decide)

/-! #### `pushRec_validAt`

`pushRec` writes `[TAG_REC][u32 count][count × (u32 key, u32 val)]`. The payload
is `List.foldl (fun d (k,v) => pushU32 (pushU32 d k) v) base fields`, 8 bytes per
field. The size/preservation/indexing lemmas mirror the set case but step by two
words; indexing splits into the key word at `d.size + 8*i` and the value word at
`d.size + 8*i + 4`. -/

/-- The pair `foldl` grows by `8 * length`. -/
private theorem size_foldl_pushRec (d : ByteArray) (fields : List (Ref × Ref)) :
    (fields.foldl (fun d (k, v) => pushU32 (pushU32 d k) v) d).size
      = d.size + 8 * fields.length := by
  induction fields generalizing d with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (pushU32 (pushU32 d k) v), size_pushU32, size_pushU32]
    omega

/-- A read wholly below `d.size` is preserved through the pair `foldl`. -/
private theorem readU32_foldl_pushRec_lt (d : ByteArray) (fields : List (Ref × Ref))
    (off : Nat) (h : off + 4 ≤ d.size) :
    readU32 (fields.foldl (fun d (k, v) => pushU32 (pushU32 d k) v) d) off = readU32 d off := by
  induction fields generalizing d with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.foldl_cons]
    rw [ih (pushU32 (pushU32 d k) v) (by rw [size_pushU32, size_pushU32]; omega),
        readU32_pushU32_lt (pushU32 d k) v off (by rw [size_pushU32]; omega),
        readU32_pushU32_lt d k off h]

/-- The `i`-th key word of the pair `foldl` reads back `fields[i].1` at
    `d.size + 8*i`; the value word reads back `fields[i].2` at `d.size + 8*i+4`. -/
private theorem readU32_foldl_pushRec_at (d : ByteArray) (fields : List (Ref × Ref))
    (i : Nat) (hi : i < fields.length) :
    readU32 (fields.foldl (fun d (k, v) => pushU32 (pushU32 d k) v) d) (d.size + 8 * i)
        = fields[i]!.1 ∧
    readU32 (fields.foldl (fun d (k, v) => pushU32 (pushU32 d k) v) d) (d.size + 8 * i + 4)
        = fields[i]!.2 := by
  induction fields generalizing d i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.foldl_cons]
    match i with
    | 0 =>
      simp only [Nat.mul_zero, Nat.add_zero, List.getElem!_cons_zero]
      -- key word at d.size, value word at d.size+4; both preserved by xs fold
      constructor
      · rw [readU32_foldl_pushRec_lt (pushU32 (pushU32 d k) v) xs d.size
              (by rw [size_pushU32, size_pushU32]; omega)]
        rw [readU32_pushU32_lt (pushU32 d k) v d.size (by rw [size_pushU32]; omega)]
        exact readU32_pushU32_at d k rfl
      · rw [readU32_foldl_pushRec_lt (pushU32 (pushU32 d k) v) xs (d.size + 4)
              (by rw [size_pushU32, size_pushU32]; omega)]
        have hpos : d.size + 4 = (pushU32 d k).size := by rw [size_pushU32]
        rw [hpos]
        exact readU32_pushU32_at (pushU32 d k) v rfl
    | j + 1 =>
      have hj : j < xs.length := by simp only [List.length_cons] at hi; omega
      have := ih (pushU32 (pushU32 d k) v) j hj
      simp only [size_pushU32] at this
      simp only [List.getElem!_cons_succ]
      have harith1 : d.size + 8 * (j + 1) = d.size + 4 + 4 + 8 * j := by omega
      have harith2 : d.size + 8 * (j + 1) + 4 = d.size + 4 + 4 + 8 * j + 4 := by omega
      refine ⟨?_, ?_⟩
      · rw [harith1]; exact this.1
      · rw [harith2]; exact this.2

public theorem pushRec_validAt (a : Arena) (fields : List (Ref × Ref))
    (hsz : a.data.size + 5 + 8 * fields.length < UInt32.size)
    (hv : ∀ p ∈ fields, p.1 < a.data.size.toUInt32 ∧ p.2 < a.data.size.toUInt32 ∧ ValidAt a p.2) :
    ValidAt (a.pushRec fields).1 (a.pushRec fields).2 := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushRec fields).2 = a.data.size.toUInt32 := rfl
  have hdata : (a.pushRec fields).1.data
      = fields.foldl (fun d (k, v) => pushU32 (pushU32 d k) v)
          (pushU32 (pushU8 a.data TAG_REC) fields.length.toUInt32) := rfl
  have hbasesize : (pushU32 (pushU8 a.data TAG_REC) fields.length.toUInt32).size
      = a.data.size + 5 := by
    rw [size_pushU32]; simp only [pushU8, ByteArray.size_push]
  have hsize : (a.pushRec fields).1.size = a.data.size + 5 + 8 * fields.length := by
    simp only [Arena.size, hdata]
    rw [size_foldl_pushRec, hbasesize]
  have hext : Extends a (a.pushRec fields).1 := pushRec_extends a fields
  have htag : (a.pushRec fields).1.tag (a.pushRec fields).2 = TAG_REC := by
    simp only [Arena.tag, hrv, hr, hdata]
    refine tag_fresh (a := a) (tag := TAG_REC) ?_
    exact edata_trans (edata_pushU32 (pushU8 a.data TAG_REC) fields.length.toUInt32)
      (edata_foldl_pushRec _ fields)
  have hcount : (a.pushRec fields).1.recCount (a.pushRec fields).2 = fields.length := by
    simp only [Arena.recCount, hrv, hr, hdata]
    rw [readU32_foldl_pushRec_lt _ fields (a.data.size + 1) (by rw [hbasesize]; omega)]
    have hpos : a.data.size + 1 = (pushU8 a.data TAG_REC).size := by
      simp only [pushU8, ByteArray.size_push]
    rw [hpos, readU32_pushU32_at _ _ rfl]
    exact toNat_size_toUInt32 _ (by omega)
  have hfield : ∀ i, i < fields.length →
      (a.pushRec fields).1.recField (a.pushRec fields).2 i = fields[i]! := by
    intro i hi
    simp only [Arena.recField, hrv, hr, hdata]
    have hpos1 : a.data.size + 5 + i * 8
        = (pushU32 (pushU8 a.data TAG_REC) fields.length.toUInt32).size + 8 * i := by
      rw [hbasesize]; omega
    have hidx := readU32_foldl_pushRec_at
      (pushU32 (pushU8 a.data TAG_REC) fields.length.toUInt32) fields i hi
    rw [hbasesize] at hidx
    -- recField base = a.data.size+5+i*8; its +4 is key? layout: key then val → first is key
    rw [show a.data.size + 5 + i * 8 = a.data.size + 5 + 8 * i from by omega]
    rw [hidx.1, hidx.2]
  rw [ValidAt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrv, hr, hsize]; omega
  · right; right; right; right; right; left; exact htag
  · intro h; rw [htag] at h; exact absurd h (by decide)
  · intro _
    refine ⟨?_, ?_⟩
    · rw [hcount, hsize, hrv, hr]; omega
    · intro i hi
      rw [hcount] at hi
      have hge : fields[i]! = fields[i]'hi := getElem!_pos fields i hi
      have hmem : fields[i]! ∈ fields := by rw [hge]; exact List.getElem_mem hi
      have hvi := hv fields[i]! hmem
      have hfi := hfield i hi
      have hlt1 : ((a.pushRec fields).1.recField (a.pushRec fields).2 i).1
          < (a.pushRec fields).2 := by rw [hfi, hrv]; exact hvi.1
      have hlt2 : ((a.pushRec fields).1.recField (a.pushRec fields).2 i).2
          < (a.pushRec fields).2 := by rw [hfi, hrv]; exact hvi.2.1
      refine ⟨hlt1, hlt2, ?_⟩
      simp only [hlt2, dite_eq_left]
      rw [hfi]
      exact ValidAt.extend hext fields[i]!.2 hvi.2.2

/-! #### `eraseP_validAt`

Erasing a spec `Value` into the arena produces a `ValidAt` ref, provided the
final arena stays under `UInt32.size` (needed so each `pushSet`/`pushRec` size
bound holds: every intermediate arena is a prefix of the final one).

The proof is a mutual induction on `Value`/`List Value`/`List (String × Value)`,
threading for lists the fact that each produced ref is `< a'.data.size.toUInt32`
and `ValidAt a'` at the list's *result* arena, together with `Extends`. -/

/-- `Extends` composes. -/
public theorem Extends.trans {a a' a'' : Arena}
    (h1 : Extends a a') (h2 : Extends a' a'') : Extends a a'' := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun i hi => ?_⟩
  rw [h2.2 i (Nat.lt_of_lt_of_le hi h1.1), h1.2 i hi]

/-- Size component of `Extends`, as a lemma stated on `data.size` (so callers in
    other modules need not project through the `Extends` def nor unfold
    `Arena.size`, neither of which is reducible across the module boundary). -/
public theorem Extends.size_le {a a' : Arena} (h : Extends a a') :
    a.data.size ≤ a'.data.size := h.1

/-- A ref below one arena's cursor is below a longer arena's cursor, as `UInt32`,
    as long as the longer cursor is in range. -/
private theorem ref_lt_of_extends {a a' : Arena} {r : Ref}
    (hlt : r < a.data.size.toUInt32) (hle : a.data.size ≤ a'.data.size)
    (hbound : a'.data.size < UInt32.size) (hbound0 : a.data.size < UInt32.size) :
    r < a'.data.size.toUInt32 := by
  rw [UInt32.lt_iff_toNat_lt] at hlt ⊢
  rw [toNat_size_toUInt32 _ hbound] at *
  rw [toNat_size_toUInt32 _ hbound0] at hlt
  omega

/-- `pushSet`'s result size. -/
private theorem pushSet_size (a : Arena) (elems : List Ref) :
    (a.pushSet elems).1.data.size = a.data.size + 5 + 4 * elems.length := by
  have hdata : (a.pushSet elems).1.data
      = elems.foldl (fun d r => pushU32 d r)
          (pushU32 (pushU8 a.data TAG_SET) elems.length.toUInt32) := rfl
  rw [hdata, size_foldl_pushU32, size_pushU32]
  simp only [pushU8, ByteArray.size_push]

/-- `pushRec`'s result size. -/
private theorem pushRec_size (a : Arena) (fields : List (Ref × Ref)) :
    (a.pushRec fields).1.data.size = a.data.size + 5 + 8 * fields.length := by
  have hdata : (a.pushRec fields).1.data
      = fields.foldl (fun d (k, v) => pushU32 (pushU32 d k) v)
          (pushU32 (pushU8 a.data TAG_REC) fields.length.toUInt32) := rfl
  rw [hdata, size_foldl_pushRec, size_pushU32]
  simp only [pushU8, ByteArray.size_push]

/-! #### Leaf size formulas (for the `UInt32`-bound side conditions) -/

private theorem pushBool_size (a : Arena) (v : Bool) :
    (a.pushBool v).1.data.size = a.data.size + 2 := by
  show (pushU8 (pushU8 a.data TAG_BOOL) (if v then 1 else 0)).size = _
  simp only [pushU8, ByteArray.size_push]

private theorem pushNum_size (a : Arena) (t : UInt8) (v : Int64) :
    (a.pushNum t v).1.data.size = a.data.size + 9 := by
  show (pushI64 (pushU8 a.data t) v).size = _
  unfold pushI64 pushU64 pushU8; simp only [ByteArray.size_push]

private theorem pushInt_size (a : Arena) (v : Int64) :
    (a.pushInt v).1.data.size = a.data.size + 9 := pushNum_size a TAG_INT v

public theorem pushIpNet_size (a : Arena) (ip : IPAddr) :
    (a.pushIpNet ip).1.data.size = a.data.size + 19 := by
  unfold Arena.pushIpNet Arena.pushIp
  show (pushU64 (pushU64 (pushU8 (pushU8 (pushU8 a.data TAG_IP) _) _) _) _).size = _
  unfold pushU64 pushU8; simp only [ByteArray.size_push]

public theorem pushIpNet_validAt (a : Arena) (ip : IPAddr)
    (hsz : a.data.size + 19 < UInt32.size) :
    ValidAt (a.pushIpNet ip).1 (a.pushIpNet ip).2 := by
  unfold Arena.pushIpNet; exact pushIp_validAt a _ _ _ _ hsz

public theorem pushStr_size (a : Arena) (s : String) :
    (a.pushStr s).1.data.size = a.data.size + 5 + s.toUTF8.size := by
  show (pushBytes (pushU32 (pushU8 a.data TAG_STR) s.toUTF8.size.toUInt32) s.toUTF8).size = _
  unfold pushBytes pushU32 pushU8; simp only [ByteArray.size_append, ByteArray.size_push]

public theorem pushUid_size (a : Arena) (ty eid : String) :
    (a.pushUid ty eid).1.data.size = a.data.size + 9 + ty.toUTF8.size + eid.toUTF8.size := by
  show (pushBytes (pushU32 (pushBytes (pushU32 (pushU8 a.data TAG_UID)
      ty.toUTF8.size.toUInt32) ty.toUTF8) eid.toUTF8.size.toUInt32) eid.toUTF8).size = _
  unfold pushBytes pushU32 pushU8; simp only [ByteArray.size_append, ByteArray.size_push]; omega

/-- The fresh ref of any appender equals the pre-append cursor as a `UInt32`, and
    for a leaf that cursor is strictly below the result size. We only need the
    `< result.size.toUInt32` consequence, packaged per appender. -/
private theorem leaf_ref_lt {a a' : Arena} {r : Ref}
    (hrv : r = a.data.size.toUInt32) (hlt : a.data.size < a'.data.size)
    (hbound : a'.data.size < UInt32.size) :
    r < a'.data.size.toUInt32 := by
  have hbound0 : a.data.size < UInt32.size := Nat.lt_trans hlt hbound
  rw [hrv, UInt32.lt_iff_toNat_lt, toNat_size_toUInt32 _ hbound0, toNat_size_toUInt32 _ hbound]
  exact hlt

/-! #### `eraseP_validAt` — mutual induction over `Value` -/

/-- Project a `some`-pair equation into its component equalities, oriented so the
    bound variables `a'`/`r` can be `subst`. -/
private theorem proj_some_pair {α β : Type} {p : α × β} {x : α} {y : β}
    (h : some p = some (x, y)) : x = p.1 ∧ y = p.2 := by
  rw [Option.some.injEq] at h
  exact ⟨by rw [h], by rw [h]⟩

mutual
public theorem eraseP_validAt (a : Arena) (v : Value) {a' : Arena} {r : Ref}
    (he : eraseP a v = some (a', r)) (hbound : a'.data.size < UInt32.size) :
    Extends a a' ∧ r < a'.data.size.toUInt32 ∧ ValidAt a' r := by
  cases v with
  | prim p =>
    cases p with
    | bool b =>
      rw [eraseP] at he
      obtain ⟨ha', hr⟩ := proj_some_pair he
      subst ha'; subst hr
      have hsz : a.data.size + 2 < UInt32.size := by rw [← pushBool_size a b]; exact hbound
      refine ⟨pushBool_extends a b, ?_, pushBool_validAt a b hsz⟩
      exact leaf_ref_lt rfl (by rw [pushBool_size]; omega) hbound
    | int i =>
      rw [eraseP] at he
      obtain ⟨ha', hr⟩ := proj_some_pair he
      subst ha'; subst hr
      have hsz : a.data.size + 9 < UInt32.size := by rw [← pushInt_size a i]; exact hbound
      refine ⟨pushInt_extends a i, ?_, pushInt_validAt a i hsz⟩
      exact leaf_ref_lt rfl (by rw [pushInt_size]; omega) hbound
    | string s =>
      rw [eraseP] at he
      obtain ⟨ha', hr⟩ := proj_some_pair he
      subst ha'; subst hr
      have hsz : a.data.size + 5 + s.toUTF8.size < UInt32.size := by
        rw [← pushStr_size a s]; exact hbound
      refine ⟨pushStr_extends a s, ?_, pushStr_validAt a s hsz⟩
      exact leaf_ref_lt rfl (by rw [pushStr_size]; omega) hbound
    | entityUID uid =>
      rw [eraseP] at he
      obtain ⟨ha', hr⟩ := proj_some_pair he
      subst ha'; subst hr
      have hsz : a.data.size + 9 + (encName uid.ty).toUTF8.size + uid.eid.toUTF8.size
          < UInt32.size := by rw [← pushUid_size a (encName uid.ty) uid.eid]; exact hbound
      refine ⟨pushUid_extends a _ _, ?_, pushUid_validAt a _ _ hsz⟩
      exact leaf_ref_lt rfl (by rw [pushUid_size]; omega) hbound
  | ext x =>
    cases x with
    | decimal d =>
      rw [eraseP] at he
      obtain ⟨ha', hr⟩ := proj_some_pair he
      subst ha'; subst hr
      have hsz : a.data.size + 9 < UInt32.size := by rw [← pushNum_size a TAG_DEC d]; exact hbound
      refine ⟨pushNum_extends a TAG_DEC d, ?_, pushNum_validAt a (by decide) d hsz⟩
      exact leaf_ref_lt rfl (by rw [pushNum_size]; omega) hbound
    | datetime dt =>
      rw [eraseP] at he
      obtain ⟨ha', hr⟩ := proj_some_pair he
      subst ha'; subst hr
      have hsz : a.data.size + 9 < UInt32.size := by rw [← pushNum_size a TAG_DT dt.val]; exact hbound
      refine ⟨pushNum_extends a TAG_DT dt.val, ?_, pushNum_validAt a (by decide) dt.val hsz⟩
      exact leaf_ref_lt rfl (by rw [pushNum_size]; omega) hbound
    | duration dur =>
      rw [eraseP] at he
      obtain ⟨ha', hr⟩ := proj_some_pair he
      subst ha'; subst hr
      have hsz : a.data.size + 9 < UInt32.size := by rw [← pushNum_size a TAG_DUR dur.val]; exact hbound
      refine ⟨pushNum_extends a TAG_DUR dur.val, ?_, pushNum_validAt a (by decide) dur.val hsz⟩
      exact leaf_ref_lt rfl (by rw [pushNum_size]; omega) hbound
    | ipaddr ip =>
      rw [eraseP] at he
      obtain ⟨ha', hr⟩ := proj_some_pair he
      subst ha'; subst hr
      have hsz : a.data.size + 19 < UInt32.size := by rw [← pushIpNet_size a ip]; exact hbound
      refine ⟨pushIpNet_extends a ip, ?_, pushIpNet_validAt a ip hsz⟩
      exact leaf_ref_lt rfl (by rw [pushIpNet_size]; omega) hbound
  | set s =>
    cases s with
    | mk vs =>
      -- eraseP a (.set (.mk vs)) = do let (a1,refs) ← eraseListP a vs; some (a1.pushSet refs)
      rw [eraseP] at he
      cases hel : eraseListP a vs with
      | none => rw [hel] at he; simp at he
      | some p =>
        obtain ⟨a1, refs⟩ := p
        rw [hel] at he
        obtain ⟨ha', hr⟩ := proj_some_pair he
        subst ha'; subst hr
        -- a' = (a1.pushSet refs).1 ; r = (a1.pushSet refs).2
        have hsize' : (a1.pushSet refs).1.data.size = a1.data.size + 5 + 4 * refs.length :=
          pushSet_size a1 refs
        have hbound1 : a1.data.size < UInt32.size := by
          have := hbound; rw [hsize'] at this; omega
        have hil := eraseListP_validAt a vs hel hbound1
        have hext1 : Extends a a1 := hil.1
        have hv : ∀ rr ∈ refs, rr < a1.data.size.toUInt32 ∧ ValidAt a1 rr := hil.2
        have hszSet : a1.data.size + 5 + 4 * refs.length < UInt32.size := by
          rw [← hsize']; exact hbound
        have hvalid := pushSet_validAt a1 refs hszSet hv
        have hextSet : Extends a1 (a1.pushSet refs).1 := pushSet_extends a1 refs
        refine ⟨Extends.trans hext1 hextSet, ?_, hvalid⟩
        exact leaf_ref_lt (show ((a1.pushSet refs).2 : Ref) = a1.data.size.toUInt32 from rfl)
          (by rw [hsize']; omega) hbound
  | record rc =>
    cases rc with
    | mk kvs =>
      rw [eraseP] at he
      cases hef : eraseFieldsP a kvs with
      | none => rw [hef] at he; simp at he
      | some p =>
        obtain ⟨a1, fields⟩ := p
        rw [hef] at he
        obtain ⟨ha', hr⟩ := proj_some_pair he
        subst ha'; subst hr
        have hsize' : (a1.pushRec fields).1.data.size = a1.data.size + 5 + 8 * fields.length :=
          pushRec_size a1 fields
        have hbound1 : a1.data.size < UInt32.size := by
          have := hbound; rw [hsize'] at this; omega
        have hif := eraseFieldsP_validAt a kvs hef hbound1
        have hext1 : Extends a a1 := hif.1
        have hv : ∀ pp ∈ fields, pp.1 < a1.data.size.toUInt32 ∧ pp.2 < a1.data.size.toUInt32
            ∧ ValidAt a1 pp.2 := hif.2
        have hszRec : a1.data.size + 5 + 8 * fields.length < UInt32.size := by
          rw [← hsize']; exact hbound
        have hvalid := pushRec_validAt a1 fields hszRec hv
        have hextRec : Extends a1 (a1.pushRec fields).1 := pushRec_extends a1 fields
        refine ⟨Extends.trans hext1 hextRec, ?_, hvalid⟩
        exact leaf_ref_lt (show ((a1.pushRec fields).2 : Ref) = a1.data.size.toUInt32 from rfl)
          (by rw [hsize']; omega) hbound

public theorem eraseListP_validAt (a : Arena) (vs : List Value) {a' : Arena} {refs : List Ref}
    (he : eraseListP a vs = some (a', refs)) (hbound : a'.data.size < UInt32.size) :
    Extends a a' ∧ ∀ r ∈ refs, r < a'.data.size.toUInt32 ∧ ValidAt a' r := by
  cases vs with
  | nil =>
    rw [eraseListP] at he
    obtain ⟨ha', hr⟩ := proj_some_pair he
    subst hr; rw [ha']
    exact ⟨Extends.refl a, by intro r hr; simp at hr⟩
  | cons v vs =>
    rw [eraseListP] at he
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at he
    obtain ⟨a1, r1, he1, a2, rs, he2, heq⟩ := he
    -- heq : some (a2, r1 :: rs) = some (a', refs)
    obtain ⟨ha', hr⟩ := proj_some_pair heq
    subst ha'
    -- a2 eliminated to a' ; refs = r1 :: rs
    have hirest := eraseListP_validAt a1 vs he2 hbound
    have hext_rest : Extends a1 a' := hirest.1
    have hbound1 : a1.data.size < UInt32.size :=
      Nat.lt_of_le_of_lt hext_rest.1 hbound
    have hihead := eraseP_validAt a v he1 hbound1
    have hext_head : Extends a a1 := hihead.1
    refine ⟨Extends.trans hext_head hext_rest, ?_⟩
    intro r hrmem
    rw [hr] at hrmem
    simp only [List.mem_cons] at hrmem
    cases hrmem with
    | inl heq =>
      subst heq
      -- r = r1 : valid at a1, lift to a2
      refine ⟨?_, ?_⟩
      · exact ref_lt_of_extends hihead.2.1 hext_rest.1 hbound hbound1
      · exact ValidAt.extend hext_rest r hihead.2.2
    | inr hmem =>
      exact hirest.2 r hmem

public theorem eraseFieldsP_validAt (a : Arena) (kvs : List (String × Value))
    {a' : Arena} {fields : List (Ref × Ref)}
    (he : eraseFieldsP a kvs = some (a', fields)) (hbound : a'.data.size < UInt32.size) :
    Extends a a' ∧ ∀ p ∈ fields, p.1 < a'.data.size.toUInt32 ∧ p.2 < a'.data.size.toUInt32
      ∧ ValidAt a' p.2 := by
  cases kvs with
  | nil =>
    rw [eraseFieldsP] at he
    obtain ⟨ha', hr⟩ := proj_some_pair he
    subst hr; rw [ha']
    exact ⟨Extends.refl a, by intro p hp; simp at hp⟩
  | cons kv kvs =>
    obtain ⟨k, v⟩ := kv
    rw [eraseFieldsP] at he
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at he
    obtain ⟨a1, vr, hev, a2, rest, her, heq⟩ := he
    -- heq : some (a2, ((a.pushStr k).2, vr) :: rest) = some (a', fields)
    obtain ⟨ha', hr⟩ := proj_some_pair heq
    subst ha'
    have hirest := eraseFieldsP_validAt a1 kvs her hbound
    have hext_rest : Extends a1 a' := hirest.1
    have hbound1 : a1.data.size < UInt32.size :=
      Nat.lt_of_le_of_lt hext_rest.1 hbound
    have hihead := eraseP_validAt (a.pushStr k).1 v hev hbound1
    have hext_val : Extends (a.pushStr k).1 a1 := hihead.1
    have hextStr : Extends a (a.pushStr k).1 := pushStr_extends a k
    have hkr_lt0 : (a.pushStr k).2 < (a.pushStr k).1.data.size.toUInt32 :=
      leaf_ref_lt (show ((a.pushStr k).2 : Ref) = a.data.size.toUInt32 from rfl)
        (by rw [pushStr_size]; omega)
        (Nat.lt_of_le_of_lt hext_val.1 hbound1)
    refine ⟨Extends.trans hextStr (Extends.trans hext_val hext_rest), ?_⟩
    intro p hpmem
    rw [hr] at hpmem
    simp only [List.mem_cons] at hpmem
    cases hpmem with
    | inl hpeq =>
      subst hpeq
      refine ⟨?_, ?_, ?_⟩
      · -- key ref < a'.size
        exact ref_lt_of_extends hkr_lt0 (Nat.le_trans hext_val.1 hext_rest.1) hbound
          (Nat.lt_of_le_of_lt hext_val.1 hbound1)
      · -- val ref < a'.size
        exact ref_lt_of_extends hihead.2.1 hext_rest.1 hbound hbound1
      · -- ValidAt a' val
        exact ValidAt.extend hext_rest vr hihead.2.2
    | inr hmem =>
      exact hirest.2 p hmem
end

/-! #### Unconditional `Extends` for the erasers

`eraseP_validAt` bundles `Extends a a'`, but it requires the final-size bound.
The arena growth alone does not: every appender extends unconditionally
(`push*_extends`), so erasure extends the arena regardless of the `UInt32`
bound. These are the bound-free `Extends` facts, used to derive the per-step
size bounds in `ofEntitiesList_wf`. -/
mutual
public theorem eraseP_extends (a : Arena) (v : Value) {a' : Arena} {r : Ref}
    (he : eraseP a v = some (a', r)) : Extends a a' := by
  cases v with
  | prim p =>
    cases p with
    | bool b =>
      rw [eraseP] at he; obtain ⟨ha', _⟩ := proj_some_pair he
      subst ha'; exact pushBool_extends a b
    | int i =>
      rw [eraseP] at he; obtain ⟨ha', _⟩ := proj_some_pair he
      subst ha'; exact pushInt_extends a i
    | string s =>
      rw [eraseP] at he; obtain ⟨ha', _⟩ := proj_some_pair he
      subst ha'; exact pushStr_extends a s
    | entityUID uid =>
      rw [eraseP] at he; obtain ⟨ha', _⟩ := proj_some_pair he
      subst ha'; exact pushUid_extends a _ _
  | ext x =>
    cases x with
    | decimal d =>
      rw [eraseP] at he; obtain ⟨ha', _⟩ := proj_some_pair he
      subst ha'; exact pushNum_extends a TAG_DEC d
    | datetime dt =>
      rw [eraseP] at he; obtain ⟨ha', _⟩ := proj_some_pair he
      subst ha'; exact pushNum_extends a TAG_DT dt.val
    | duration dur =>
      rw [eraseP] at he; obtain ⟨ha', _⟩ := proj_some_pair he
      subst ha'; exact pushNum_extends a TAG_DUR dur.val
    | ipaddr ip =>
      rw [eraseP] at he; obtain ⟨ha', _⟩ := proj_some_pair he
      subst ha'; exact pushIpNet_extends a ip
  | set s =>
    cases s with
    | mk vs =>
      rw [eraseP] at he
      cases hel : eraseListP a vs with
      | none => rw [hel] at he; simp at he
      | some p =>
        obtain ⟨a1, refs⟩ := p
        rw [hel] at he
        obtain ⟨ha', _⟩ := proj_some_pair he
        subst ha'
        exact Extends.trans (eraseListP_extends a vs hel) (pushSet_extends a1 refs)
  | record rc =>
    cases rc with
    | mk kvs =>
      rw [eraseP] at he
      cases hef : eraseFieldsP a kvs with
      | none => rw [hef] at he; simp at he
      | some p =>
        obtain ⟨a1, fields⟩ := p
        rw [hef] at he
        obtain ⟨ha', _⟩ := proj_some_pair he
        subst ha'
        exact Extends.trans (eraseFieldsP_extends a kvs hef) (pushRec_extends a1 fields)

public theorem eraseListP_extends (a : Arena) (vs : List Value) {a' : Arena} {refs : List Ref}
    (he : eraseListP a vs = some (a', refs)) : Extends a a' := by
  cases vs with
  | nil =>
    rw [eraseListP] at he; obtain ⟨ha', _⟩ := proj_some_pair he
    rw [ha']; exact Extends.refl a
  | cons v vs =>
    rw [eraseListP] at he
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at he
    obtain ⟨a1, r1, he1, a2, rs, he2, heq⟩ := he
    obtain ⟨ha', _⟩ := proj_some_pair heq
    subst ha'
    exact Extends.trans (eraseP_extends a v he1) (eraseListP_extends a1 vs he2)

public theorem eraseFieldsP_extends (a : Arena) (kvs : List (String × Value))
    {a' : Arena} {fields : List (Ref × Ref)}
    (he : eraseFieldsP a kvs = some (a', fields)) : Extends a a' := by
  cases kvs with
  | nil =>
    rw [eraseFieldsP] at he; obtain ⟨ha', _⟩ := proj_some_pair he
    rw [ha']; exact Extends.refl a
  | cons kv kvs =>
    obtain ⟨k, v⟩ := kv
    rw [eraseFieldsP] at he
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at he
    obtain ⟨a1, vr, hev, a2, rest, her, heq⟩ := he
    obtain ⟨ha', _⟩ := proj_some_pair heq
    subst ha'
    exact Extends.trans (pushStr_extends a k)
      (Extends.trans (eraseP_extends (a.pushStr k).1 v hev) (eraseFieldsP_extends a1 kvs her))
end

/-- `Arena.fits` is the `UInt32`-offset bound. -/
public theorem Arena.fits_lt {a : Arena} (h : a.fits = true) : a.data.size < UInt32.size := by
  unfold Arena.fits Arena.size at h
  have := of_decide_eq_true h
  simp only [UInt32.size]; omega

end Cedarx.Packed

