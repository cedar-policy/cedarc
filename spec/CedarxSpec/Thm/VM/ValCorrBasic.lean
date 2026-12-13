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
  CedarxSpec.Thm.VM.ValCorrBasic — basic lemmas about `VCorr`.

  * `VCorr.extend` (and `StrAt`/`UidAt`/`AllIn`/`InVals`/`FieldsIn`/`InFields`):
    `VCorr` only reads bytes it proves in range, so it transfers along `Extends`.
  * `pushBool_corr`, `pushInt_corr`, `pushNum_corr`, `pushStr_corr`, `pushUid_corr`,
    `pushIpNet_corr`: each scalar appender holds the pushed value at its fresh ref.
  * `pushSet_corr`/`pushRec_corr` (and the `_of_rel` forms on a pointwise
    relation `ListRel`): a pushed set/record holds `.set (.mk vs)` /
    `.record (.mk kvs)` when its refs hold exactly the members of `vs`/`kvs`.
  * `eraseP_corr`: `eraseP` extends the arena and holds `InstrSem.erase v`, under
    `EraseNodup v` (inside every set, the erased elements are distinct).
  * `Canonical` (every nested set and record is `WellFormed`), `VCorr.unique`: a
    ref holds at most one canonical value, and `erase_canonical`: `erase v` is
    canonical when the records of `v` have sorted keys (`RecSorted v`).
  * `valTag`/`VCorr.tag`, `VCorr.size`, and list helpers shared by the other
    `ValCorr*` modules and `StoreCorr`: `ListRel`, `nodup_of_sortedBy`,
    `nodup_length_eq`.

  The read-after-write facts for the writers (`readU32_pushU32_at`,
  `readU64_pushU64_at`) are in Thm/VM/ByteLemmas.lean and the `foldl` indexing
  lemmas in Thm/VM/ArenaWF.lean; none relies on native evaluation.
-/
module

public import CedarxSpec.Thm.VM.ValCorr
public import CedarxSpec.Semantics.InstrSem
public import Cedar.Thm.Data.Set
public import Cedar.Thm.Data.Map
public import Cedar.Thm.Data.LT
import all CedarxSpec.Semantics.InstrSem
import CedarxSpec.Thm.VM.NameEnc
import CedarxSpec.Thm.VM.IpOps
import all CedarxSpec.Thm.VM.ValCorr
import all CedarxSpec.Thm.VM.ArenaWF
import all CedarxSpec.Thm.VM.ByteLemmas
import all CedarxSpec.Exec.Arena
import all CedarxSpec.Exec.Bytes

namespace Cedarx.Packed

open Cedar.Spec
open Cedar.Data

/-! ### Readers in unfolded form -/

theorem readStr_eq (a : Arena) (r : Ref) :
    a.readStr r = String.fromUTF8! (a.data.extract (r.toNat + 5)
      (r.toNat + 5 + (readU32 a.data (r.toNat + 1)).toNat)) := rfl

theorem readUidType_eq (a : Arena) (r : Ref) :
    a.readUidType r = String.fromUTF8! (a.data.extract (r.toNat + 5)
      (r.toNat + 5 + (readU32 a.data (r.toNat + 1)).toNat)) := rfl

theorem readUidEid_eq (a : Arena) (r : Ref) :
    a.readUidEid r = String.fromUTF8! (a.data.extract
      (r.toNat + 5 + (readU32 a.data (r.toNat + 1)).toNat + 4)
      (r.toNat + 5 + (readU32 a.data (r.toNat + 1)).toNat + 4 +
        (readU32 a.data (r.toNat + 5 + (readU32 a.data (r.toNat + 1)).toNat)).toNat)) := rfl

/-! ### `extract` is stable under an extension -/

theorem get!_eq_getElem' (b : ByteArray) (i : Nat) (h : i < b.size) : b.get! i = b[i] := by
  rw [get!_eq_getElem!, getElem!_pos b i h]

/-- An `extract` that ends inside the old arena reads only old bytes. -/
theorem extract_ext {a a' : Arena} (he : Extends a a') {i j : Nat} (hj : j ≤ a.size) :
    a'.data.extract i j = a.data.extract i j := by
  have hs : a.data.size ≤ a'.data.size := he.1
  have hj' : j ≤ a.data.size := hj
  apply ByteArray.ext_getElem
  · simp only [ByteArray.size_extract]; omega
  · intro k hk hk'
    rw [ByteArray.getElem_extract, ByteArray.getElem_extract]
    have h1 := ByteArray.getElem_extract_aux hk'
    have h2 := ByteArray.getElem_extract_aux hk
    rw [← get!_eq_getElem' _ _ h1, ← get!_eq_getElem' _ _ h2]
    exact he.2 (i + k) h1

/-! ### Reader stability for the composite readers -/

theorem setElems_ext {a a' : Arena} (he : Extends a a') {r : Ref}
    (h : r.toNat + 5 + 4 * a.setCount r ≤ a.size) : a'.setElems r = a.setElems r := by
  simp only [Arena.setElems]
  rw [setCount_ext he (by omega)]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  exact setElem_ext he (by
    have : 4 * i + 4 ≤ 4 * a.setCount r := by omega
    omega)

theorem recFields_ext {a a' : Arena} (he : Extends a a') {r : Ref}
    (h : r.toNat + 5 + 8 * a.recCount r ≤ a.size) : a'.recFields r = a.recFields r := by
  simp only [Arena.recFields]
  rw [recCount_ext he (by omega)]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  exact recField_ext he (by
    have : 8 * i + 8 ≤ 8 * a.recCount r := by omega
    omega)

public theorem StrAt.extend {a a' : Arena} (he : Extends a a') {r : Ref} {s : String}
    (h : StrAt a r s) : StrAt a' r s := by
  obtain ⟨hb, hs⟩ := h
  simp only [Arena.strView] at hb
  have hu : readU32 a'.data (r.toNat + 1) = readU32 a.data (r.toNat + 1) :=
    readU32_ext he (by omega)
  refine ⟨?_, ?_⟩
  · simp only [Arena.strView, hu]; have := he.1; omega
  · rw [readStr_eq, hu, extract_ext he (by omega), ← readStr_eq]; exact hs

public theorem UidAt.extend {a a' : Arena} (he : Extends a a') {r : Ref} {ty eid : String}
    (h : UidAt a r ty eid) : UidAt a' r ty eid := by
  obtain ⟨hb1, hb2, ht, hi⟩ := h
  simp only [Arena.uidTypeView, Arena.uidEidView] at hb1 hb2
  have hu : readU32 a'.data (r.toNat + 1) = readU32 a.data (r.toNat + 1) :=
    readU32_ext he (by omega)
  have hu2 : readU32 a'.data (r.toNat + 5 + (readU32 a.data (r.toNat + 1)).toNat)
      = readU32 a.data (r.toNat + 5 + (readU32 a.data (r.toNat + 1)).toNat) :=
    readU32_ext he (by omega)
  have hs := he.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Arena.uidTypeView, hu]; omega
  · simp only [Arena.uidEidView, hu, hu2]; omega
  · rw [readUidType_eq, hu, extract_ext he (by omega), ← readUidType_eq]; exact ht
  · rw [readUidEid_eq, hu, hu2, extract_ext he (by omega), ← readUidEid_eq]; exact hi

/-! ### `VCorr.extend` -/

mutual
public theorem VCorr.extend {a a' : Arena} (he : Extends a a') :
    ∀ (v : Value) (r : Ref), VCorr a v r → VCorr a' v r
  | .prim (.bool b), r, h => by
    simp only [VCorr] at h ⊢
    obtain ⟨ht, hb, hv⟩ := h
    refine ⟨by rw [tag_ext he (by omega)]; exact ht, by have := he.1; omega, ?_⟩
    simp only [Arena.readBool] at hv ⊢
    rw [readU8_ext he (by omega)]; exact hv
  | .prim (.int i), r, h => by
    simp only [VCorr] at h ⊢
    obtain ⟨ht, hb, hv⟩ := h
    refine ⟨by rw [tag_ext he (by omega)]; exact ht, by have := he.1; omega, ?_⟩
    simp only [Arena.readInt, readI64] at hv ⊢
    rw [readU64_ext he (by omega)]; exact hv
  | .prim (.string s), r, h => by
    simp only [VCorr] at h ⊢
    obtain ⟨ht, hs⟩ := h
    have hb := hs.1
    simp only [Arena.strView] at hb
    exact ⟨by rw [tag_ext he (by omega)]; exact ht, hs.extend he⟩
  | .prim (.entityUID u), r, h => by
    simp only [VCorr] at h ⊢
    obtain ⟨ht, hs⟩ := h
    have hb := hs.1
    simp only [Arena.uidTypeView] at hb
    exact ⟨by rw [tag_ext he (by omega)]; exact ht, hs.extend he⟩
  | .ext (.ipaddr ip), r, h => by
    simp only [VCorr] at h ⊢
    obtain ⟨ht, hb, hv⟩ := h
    refine ⟨by rw [tag_ext he (by omega)]; exact ht, by have := he.1; omega, ?_⟩
    simp only [Arena.ipIsV6, Arena.ipPre, Arena.ipHi, Arena.ipLo] at hv ⊢
    rw [readU8_ext he (by omega), readU8_ext he (by omega), readU64_ext he (by omega),
      readU64_ext he (by omega)]
    exact hv
  | .ext (.decimal _), r, h => by
    simp only [VCorr] at h ⊢
    obtain ⟨ht, hb, hv⟩ := h
    refine ⟨by rw [tag_ext he (by omega)]; exact ht, by have := he.1; omega, ?_⟩
    simp only [Arena.readInt, readI64] at hv ⊢
    rw [readU64_ext he (by omega)]; exact hv
  | .ext (.datetime _), r, h => by
    simp only [VCorr] at h ⊢
    obtain ⟨ht, hb, hv⟩ := h
    refine ⟨by rw [tag_ext he (by omega)]; exact ht, by have := he.1; omega, ?_⟩
    simp only [Arena.readInt, readI64] at hv ⊢
    rw [readU64_ext he (by omega)]; exact hv
  | .ext (.duration _), r, h => by
    simp only [VCorr] at h ⊢
    obtain ⟨ht, hb, hv⟩ := h
    refine ⟨by rw [tag_ext he (by omega)]; exact ht, by have := he.1; omega, ?_⟩
    simp only [Arena.readInt, readI64] at hv ⊢
    rw [readU64_ext he (by omega)]; exact hv
  | .set (.mk vs), r, h => by
    simp only [VCorr] at h ⊢
    obtain ⟨ht, hb, hc, hlt, hall, hin⟩ := h
    have hel := setElems_ext he hb
    rw [tag_ext he (by omega), setCount_ext he (by omega), hel]
    refine ⟨ht, by have := he.1; omega, hc, hlt, AllIn.extend he vs _ hall,
      fun e he' => InVals.extend he vs e (hin e he')⟩
  | .record (.mk kvs), r, h => by
    simp only [VCorr] at h ⊢
    obtain ⟨ht, hb, hc, hlt, hall, hin⟩ := h
    have hel := recFields_ext he hb
    rw [tag_ext he (by omega), recCount_ext he (by omega), hel]
    refine ⟨ht, by have := he.1; omega, hc, hlt, FieldsIn.extend he kvs _ hall,
      fun f hf => InFields.extend he kvs f (hin f hf)⟩

public theorem AllIn.extend {a a' : Arena} (he : Extends a a') :
    ∀ (vs : List Value) (refs : List Ref), AllIn a vs refs → AllIn a' vs refs
  | [], _, _ => by simp only [AllIn]
  | v :: vs, refs, h => by
    simp only [AllIn] at h ⊢
    obtain ⟨⟨e, hm, hv⟩, hr⟩ := h
    exact ⟨⟨e, hm, VCorr.extend he v e hv⟩, AllIn.extend he vs refs hr⟩

public theorem InVals.extend {a a' : Arena} (he : Extends a a') :
    ∀ (vs : List Value) (e : Ref), InVals a vs e → InVals a' vs e
  | [], _, h => by simp only [InVals] at h
  | v :: vs, e, h => by
    simp only [InVals] at h ⊢
    rcases h with h | h
    · exact Or.inl (VCorr.extend he v e h)
    · exact Or.inr (InVals.extend he vs e h)

public theorem FieldsIn.extend {a a' : Arena} (he : Extends a a') :
    ∀ (kvs : List (Attr × Value)) (fs : List (Ref × Ref)), FieldsIn a kvs fs → FieldsIn a' kvs fs
  | [], _, _ => by simp only [FieldsIn]
  | (k, v) :: kvs, fs, h => by
    simp only [FieldsIn] at h ⊢
    obtain ⟨⟨f, hm, hk, hv⟩, hr⟩ := h
    exact ⟨⟨f, hm, hk.extend he, VCorr.extend he v f.2 hv⟩, FieldsIn.extend he kvs fs hr⟩

public theorem InFields.extend {a a' : Arena} (he : Extends a a') :
    ∀ (kvs : List (Attr × Value)) (f : Ref × Ref), InFields a kvs f → InFields a' kvs f
  | [], _, h => by simp only [InFields] at h
  | (k, v) :: kvs, f, h => by
    simp only [InFields] at h ⊢
    rcases h with ⟨hk, hv⟩ | h
    · exact Or.inl ⟨hk.extend he, VCorr.extend he v f.2 hv⟩
    · exact Or.inr (InFields.extend he kvs f h)
end

/-- Buffer-level `extract_ext`. -/
theorem extract_edata {b b' : ByteArray} (he : ExtendsData b b') {i j : Nat}
    (hj : j ≤ b.size) : b'.extract i j = b.extract i j :=
  extract_ext (a := ⟨b⟩) (a' := ⟨b'⟩) he hj

/-- `String.fromUTF8!` inverts `String.toUTF8`. -/
public theorem fromUTF8!_toUTF8 (s : String) : String.fromUTF8! s.toUTF8 = s := by
  rw [String.toUTF8_eq_toByteArray]
  unfold String.fromUTF8!
  split
  · rfl
  · exact absurd s.isValidUTF8 ‹_›

/-! ### Scalar appenders establish `VCorr` at the fresh ref -/

public theorem pushBool_corr (a : Arena) (v : Bool) (hsz : a.data.size + 2 < UInt32.size) :
    VCorr (a.pushBool v).1 (.prim (.bool v)) (a.pushBool v).2 := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushBool v).2 = a.data.size.toUInt32 := rfl
  have hdata : (a.pushBool v).1.data
      = pushU8 (pushU8 a.data TAG_BOOL) (if v then 1 else 0) := rfl
  simp only [VCorr, Arena.tag, Arena.readBool, Arena.size, hrv, hr, hdata]
  refine ⟨?_, ?_, ?_⟩
  · rw [readU8_push_lt _ _ _ (by rw [size_pushU8]; omega), readU8_push_at]
  · rw [size_pushU8, size_pushU8]; omega
  · simp only [readU8, pushU8]
    rw [get!_push_at _ _ (by simp)]; cases v <;> decide

/-- What `pushNum t v` writes: tag `t`, in range, reading back `v`. -/
public theorem pushNum_at (a : Arena) (t : UInt8) (v : Int64) (hsz : a.data.size + 9 < UInt32.size) :
    (a.pushNum t v).1.tag (a.pushNum t v).2 = t ∧ (a.pushNum t v).2.toNat + 9 ≤ (a.pushNum t v).1.size ∧
    (a.pushNum t v).1.readInt (a.pushNum t v).2 = v := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushNum t v).2 = a.data.size.toUInt32 := rfl
  have hdata : (a.pushNum t v).1.data = pushU64 (pushU8 a.data t) v.toUInt64 := rfl
  simp only [Arena.tag, Arena.readInt, readI64, Arena.size, hrv, hr, hdata]
  refine ⟨?_, ?_, ?_⟩
  · rw [readU8_pushU64_lt _ _ _ (by rw [size_pushU8]; omega), readU8_push_at]
  · rw [size_pushU64, size_pushU8]; omega
  · rw [readU64_pushU64_at _ _ (by rw [size_pushU8]), Int64.toInt64_toUInt64]

public theorem pushInt_corr (a : Arena) (v : Int64) (hsz : a.data.size + 9 < UInt32.size) :
    VCorr (a.pushInt v).1 (.prim (.int v)) (a.pushInt v).2 := by
  simp only [VCorr]; exact pushNum_at a TAG_INT v hsz

/-- `pushNum` of the tag of a number kind holds the number. -/
public theorem pushNum_corr (a : Arena) (k : NumKind) (v : Int64) (hsz : a.data.size + 9 < UInt32.size) :
    VCorr (a.pushNum k.tag v).1 (k.value v) (a.pushNum k.tag v).2 := by
  cases k <;> simp only [VCorr, NumKind.value, NumKind.tag] <;> exact pushNum_at a _ v hsz

public theorem pushStr_corr (a : Arena) (s : String)
    (hsz : a.data.size + 5 + s.toUTF8.size < UInt32.size) :
    VCorr (a.pushStr s).1 (.prim (.string s)) (a.pushStr s).2 := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushStr s).2 = a.data.size.toUInt32 := rfl
  have hdata : (a.pushStr s).1.data
      = pushBytes (pushU32 (pushU8 a.data TAG_STR) s.toUTF8.size.toUInt32) s.toUTF8 := rfl
  have hX : (pushU32 (pushU8 a.data TAG_STR) s.toUTF8.size.toUInt32).size = a.data.size + 5 := by
    rw [size_pushU32, size_pushU8]
  have hlen : (readU32 (a.pushStr s).1.data (a.data.size + 1)).toNat = s.toUTF8.size := by
    rw [hdata, readU32_pushBytes_lt _ _ _ (by omega),
      readU32_pushU32_at _ _ (by rw [size_pushU8])]
    exact toNat_size_toUInt32 _ (by omega)
  simp only [VCorr, StrAt, Arena.tag, Arena.strView, Arena.size, hrv, hr]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdata, readU8_pushBytes_lt _ _ _ (by omega),
      readU8_pushU32_lt _ _ _ (by rw [size_pushU8]; omega), readU8_push_at]
  · rw [hlen, hdata, size_pushBytes, hX]; omega
  · rw [readStr_eq, hr, hlen, hdata]
    simp only [pushBytes]
    rw [ByteArray.extract_append_eq_right hX.symm (by rw [hX]), fromUTF8!_toUTF8]

public theorem pushUid_uidAt (a : Arena) (ty eid : String)
    (hsz : a.data.size + 9 + ty.toUTF8.size + eid.toUTF8.size < UInt32.size) :
    UidAt (a.pushUid ty eid).1 (a.pushUid ty eid).2 ty eid ∧
    (a.pushUid ty eid).1.tag (a.pushUid ty eid).2 = TAG_UID := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushUid ty eid).2 = a.data.size.toUInt32 := rfl
  have hdata : (a.pushUid ty eid).1.data
      = pushBytes (pushU32 (pushBytes (pushU32 (pushU8 a.data TAG_UID)
          ty.toUTF8.size.toUInt32) ty.toUTF8) eid.toUTF8.size.toUInt32) eid.toUTF8 := rfl
  have h2 : (pushU32 (pushU8 a.data TAG_UID) ty.toUTF8.size.toUInt32).size
      = a.data.size + 5 := by rw [size_pushU32, size_pushU8]
  have h3 : (pushBytes (pushU32 (pushU8 a.data TAG_UID) ty.toUTF8.size.toUInt32)
      ty.toUTF8).size = a.data.size + 5 + ty.toUTF8.size := by rw [size_pushBytes, h2]
  have h4 : (pushU32 (pushBytes (pushU32 (pushU8 a.data TAG_UID) ty.toUTF8.size.toUInt32)
      ty.toUTF8) eid.toUTF8.size.toUInt32).size = a.data.size + 9 + ty.toUTF8.size := by
    rw [size_pushU32, h3]; omega
  have htl : (readU32 (a.pushUid ty eid).1.data (a.data.size + 1)).toNat = ty.toUTF8.size := by
    rw [hdata, readU32_pushBytes_lt _ _ _ (by omega), readU32_pushU32_lt _ _ _ (by omega),
      readU32_pushBytes_lt _ _ _ (by omega), readU32_pushU32_at _ _ (by rw [size_pushU8])]
    exact toNat_size_toUInt32 _ (by omega)
  have hel : (readU32 (a.pushUid ty eid).1.data (a.data.size + 5 + ty.toUTF8.size)).toNat
      = eid.toUTF8.size := by
    rw [hdata, readU32_pushBytes_lt _ _ _ (by omega), readU32_pushU32_at _ _ h3.symm]
    exact toNat_size_toUInt32 _ (by omega)
  have hext3 : ExtendsData (pushBytes (pushU32 (pushU8 a.data TAG_UID)
      ty.toUTF8.size.toUInt32) ty.toUTF8) (a.pushUid ty eid).1.data := by
    rw [hdata]; exact edata_trans (edata_pushU32 _ _) (edata_pushBytes _ _)
  refine ⟨?_, ?_⟩
  · simp only [UidAt, Arena.uidTypeView, Arena.uidEidView, Arena.size, hrv, hr]
    rw [htl, hel]
    have hsz' : (a.pushUid ty eid).1.data.size
        = a.data.size + 9 + ty.toUTF8.size + eid.toUTF8.size := by
      rw [hdata, size_pushBytes, h4]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [readUidType_eq, hr, htl, extract_edata hext3 (by omega)]
      simp only [pushBytes]
      rw [ByteArray.extract_append_eq_right h2.symm (by rw [h2]), fromUTF8!_toUTF8]
    · rw [readUidEid_eq, hr, htl, hel, hdata]
      simp only [pushBytes]
      rw [ByteArray.extract_append_eq_right (by simp only [pushBytes] at h4; rw [h4]; omega)
        (by simp only [pushBytes] at h4; rw [h4]; omega), fromUTF8!_toUTF8]
  · simp only [Arena.tag, hrv, hr, hdata]
    rw [readU8_pushBytes_lt _ _ _ (by omega), readU8_pushU32_lt _ _ _ (by omega),
      readU8_pushBytes_lt _ _ _ (by omega),
      readU8_pushU32_lt _ _ _ (by rw [size_pushU8]; omega), readU8_push_at]

public theorem pushUid_corr (a : Arena) (u : EntityUID)
    (hsz : a.data.size + 9 + (encName u.ty).toUTF8.size + u.eid.toUTF8.size < UInt32.size) :
    VCorr (a.pushUid (encName u.ty) u.eid).1 (.prim (.entityUID u))
      (a.pushUid (encName u.ty) u.eid).2 := by
  have h := pushUid_uidAt a (encName u.ty) u.eid hsz
  simp only [VCorr]
  exact ⟨h.2, h.1⟩

public theorem pushIp_fields (a : Arena) (v6 : Bool) (pre : UInt8) (hi lo : UInt64)
    (hsz : a.data.size + 19 < UInt32.size) :
    (a.pushIp v6 pre hi lo).1.tag (a.pushIp v6 pre hi lo).2 = TAG_IP ∧
    (a.pushIp v6 pre hi lo).2.toNat + 19 ≤ (a.pushIp v6 pre hi lo).1.size ∧
    ((a.pushIp v6 pre hi lo).1.ipIsV6 (a.pushIp v6 pre hi lo).2,
     (a.pushIp v6 pre hi lo).1.ipPre (a.pushIp v6 pre hi lo).2,
     (a.pushIp v6 pre hi lo).1.ipHi (a.pushIp v6 pre hi lo).2,
     (a.pushIp v6 pre hi lo).1.ipLo (a.pushIp v6 pre hi lo).2) = (v6, pre, hi, lo) := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushIp v6 pre hi lo).2 = a.data.size.toUInt32 := rfl
  have hdata : (a.pushIp v6 pre hi lo).1.data = pushU64 (pushU64 (pushU8 (pushU8
      (pushU8 a.data TAG_IP) (if v6 then 1 else 0)) pre) hi) lo := rfl
  simp only [Arena.tag, Arena.ipIsV6, Arena.ipPre, Arena.ipHi, Arena.ipLo, Arena.size,
    hrv, hr, hdata]
  refine ⟨?_, ?_, ?_⟩
  · simp only [readU8, pushU8, pushU64, get!_push_ite, ByteArray.size_push]; push_ofs
  · simp only [size_pushU64, size_pushU8]; omega
  · have e1 : readU8 (pushU64 (pushU64 (pushU8 (pushU8 (pushU8 a.data TAG_IP)
        (if v6 then 1 else 0)) pre) hi) lo) (a.data.size + 1) = if v6 then 1 else 0 := by
      simp only [readU8, pushU8, pushU64, get!_push_ite, ByteArray.size_push]; push_ofs
    have e2 : readU8 (pushU64 (pushU64 (pushU8 (pushU8 (pushU8 a.data TAG_IP)
        (if v6 then 1 else 0)) pre) hi) lo) (a.data.size + 2) = pre := by
      simp only [readU8, pushU8, pushU64, get!_push_ite, ByteArray.size_push]; push_ofs
    rw [e1, e2, readU64_pushU64_lt _ _ _ (by simp only [size_pushU64, size_pushU8]; omega),
      readU64_pushU64_at _ _ (by simp only [size_pushU8]),
      readU64_pushU64_at _ _ (by simp only [size_pushU64, size_pushU8])]
    cases v6 <;> rfl

public theorem pushIpNet_corr (a : Arena) (ip : IPAddr) (hsz : a.data.size + 19 < UInt32.size) :
    VCorr (a.pushIpNet ip).1 (.ext (.ipaddr ip)) (a.pushIpNet ip).2 := by
  have hp : a.pushIpNet ip = a.pushIp (ipFields ip).1 (ipFields ip).2.1 (ipFields ip).2.2.1
      (ipFields ip).2.2.2 := rfl
  have h := pushIp_fields a (ipFields ip).1 (ipFields ip).2.1 (ipFields ip).2.2.1
      (ipFields ip).2.2.2 hsz
  simp only [VCorr, hp]
  exact ⟨h.1, h.2.1, h.2.2⟩

/-! ### `VCorr` refs are in bounds -/

public theorem StrAt.lt_size {a : Arena} {r : Ref} {s : String} (h : StrAt a r s) :
    r.toNat + 5 ≤ a.data.size := by
  have := h.1; simp only [Arena.strView, Arena.size] at this; omega

/-- A ref holding a value is at least two bytes below the arena end. -/
public theorem VCorr.size {a : Arena} {v : Value} {r : Ref} (h : VCorr a v r) :
    r.toNat + 2 ≤ a.size := by
  rcases v with ⟨p⟩ | ⟨⟨vs⟩⟩ | ⟨⟨kvs⟩⟩ | ⟨x⟩
  · cases p <;> simp [VCorr, StrAt, UidAt, Arena.strView, Arena.uidTypeView] at h <;> omega
  · simp [VCorr] at h; omega
  · simp [VCorr] at h; omega
  · cases x <;> (simp [VCorr] at h; omega)

public theorem VCorr.lt_size {a : Arena} {v : Value} {r : Ref} (h : VCorr a v r) :
    r.toNat < a.data.size := by
  have := h.size; simp only [Arena.size] at this; omega

/-! ### Membership forms of `AllIn`/`InVals`/`FieldsIn`/`InFields` -/

public theorem AllIn_iff {a : Arena} {refs : List Ref} :
    ∀ {vs : List Value}, AllIn a vs refs ↔ ∀ v ∈ vs, ∃ e ∈ refs, VCorr a v e
  | [] => by simp only [AllIn, List.not_mem_nil, false_implies, implies_true]
  | v :: vs => by
    simp only [AllIn, List.mem_cons, forall_eq_or_imp, AllIn_iff (vs := vs)]

public theorem InVals_iff {a : Arena} {e : Ref} :
    ∀ {vs : List Value}, InVals a vs e ↔ ∃ v ∈ vs, VCorr a v e
  | [] => by simp only [InVals, List.not_mem_nil, false_and, exists_false]
  | v :: vs => by
    simp only [InVals, List.mem_cons, exists_eq_or_imp, InVals_iff (vs := vs)]

public theorem FieldsIn_iff {a : Arena} {fs : List (Ref × Ref)} :
    ∀ {kvs : List (Attr × Value)}, FieldsIn a kvs fs ↔
      ∀ kv ∈ kvs, ∃ f ∈ fs, StrAt a f.1 kv.1 ∧ VCorr a kv.2 f.2
  | [] => by simp only [FieldsIn, List.not_mem_nil, false_implies, implies_true]
  | (k, v) :: kvs => by
    simp only [FieldsIn, List.mem_cons, forall_eq_or_imp, FieldsIn_iff (kvs := kvs)]

public theorem InFields_iff {a : Arena} {f : Ref × Ref} :
    ∀ {kvs : List (Attr × Value)}, InFields a kvs f ↔
      ∃ kv ∈ kvs, StrAt a f.1 kv.1 ∧ VCorr a kv.2 f.2
  | [] => by simp only [InFields, List.not_mem_nil, false_and, exists_false]
  | (k, v) :: kvs => by
    simp only [InFields, List.mem_cons, exists_eq_or_imp, InFields_iff (kvs := kvs)]

/-! ### Elementwise relation between two lists -/

/-- `R` holds pointwise between two lists of the same length. -/
public def ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | x :: xs, y :: ys => R x y ∧ ListRel R xs ys
  | _, _ => False

public theorem ListRel.length_eq {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListRel R xs ys → xs.length = ys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [ListRel] at h; simp only [List.length_cons, h.2.length_eq]
  | [], _ :: _, h => by simp only [ListRel] at h
  | _ :: _, [], h => by simp only [ListRel] at h

public theorem ListRel.mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListRel R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | [], [], _, _, hx => by simp at hx
  | x :: xs, y :: ys, h, z, hz => by
    simp only [ListRel] at h
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨y, List.mem_cons_self, h.1⟩
    · obtain ⟨w, hw, hr⟩ := h.2.mem_left z hz
      exact ⟨w, List.mem_cons_of_mem _ hw, hr⟩
  | [], _ :: _, h, _, _ => by simp only [ListRel] at h
  | _ :: _, [], h, _, _ => by simp only [ListRel] at h

public theorem ListRel.mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListRel R xs ys → ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | [], [], _, _, hy => by simp at hy
  | x :: xs, y :: ys, h, z, hz => by
    simp only [ListRel] at h
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨x, List.mem_cons_self, h.1⟩
    · obtain ⟨w, hw, hr⟩ := h.2.mem_right z hz
      exact ⟨w, List.mem_cons_of_mem _ hw, hr⟩
  | [], _ :: _, h, _, _ => by simp only [ListRel] at h
  | _ :: _, [], h, _, _ => by simp only [ListRel] at h

public theorem ListRel.imp {α β : Type} {R S : α → β → Prop} (hRS : ∀ x y, R x y → S x y) :
    ∀ {xs : List α} {ys : List β}, ListRel R xs ys → ListRel S xs ys
  | [], [], _ => by simp only [ListRel]
  | _ :: _, _ :: _, h => by
    simp only [ListRel] at h ⊢; exact ⟨hRS _ _ h.1, h.2.imp hRS⟩
  | [], _ :: _, h => by simp only [ListRel] at h
  | _ :: _, [], h => by simp only [ListRel] at h

public theorem ListRel.append {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {xs' : List α} {ys' : List β},
      ListRel R xs ys → ListRel R xs' ys' → ListRel R (xs ++ xs') (ys ++ ys')
  | [], [], _, _, _, h' => by simpa using h'
  | x :: xs, y :: ys, _, _, h, h' => by
    simp only [ListRel] at h
    simp only [List.cons_append, ListRel]
    exact ⟨h.1, ListRel.append h.2 h'⟩
  | [], _ :: _, _, _, h, _ => by simp only [ListRel] at h
  | _ :: _, [], _, _, h, _ => by simp only [ListRel] at h

/-! ### `pushSet` / `pushRec` establish `VCorr` -/

/-- The count word of a pushed set. -/
public theorem pushSet_count (a : Arena) (es : List Ref)
    (hsz : a.data.size + 5 + 4 * es.length < UInt32.size) :
    (a.pushSet es).1.setCount (a.pushSet es).2 = es.length := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushSet es).2 = a.data.size.toUInt32 := rfl
  have hdata : (a.pushSet es).1.data
      = es.foldl (fun d r => pushU32 d r) (pushU32 (pushU8 a.data TAG_SET) es.length.toUInt32) :=
    rfl
  have hbase : (pushU32 (pushU8 a.data TAG_SET) es.length.toUInt32).size = a.data.size + 5 := by
    rw [size_pushU32, size_pushU8]
  simp only [Arena.setCount, hrv, hr, hdata]
  rw [readU32_foldl_pushU32_lt _ es (a.data.size + 1) (by rw [hbase]; omega),
    readU32_pushU32_at _ _ (by rw [size_pushU8])]
  exact toNat_size_toUInt32 _ (by omega)

/-- The element refs of a pushed set are the given refs, in order. -/
public theorem pushSet_elems (a : Arena) (es : List Ref)
    (hsz : a.data.size + 5 + 4 * es.length < UInt32.size) :
    (a.pushSet es).1.setElems (a.pushSet es).2 = es := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushSet es).2 = a.data.size.toUInt32 := rfl
  have hdata : (a.pushSet es).1.data
      = es.foldl (fun d r => pushU32 d r) (pushU32 (pushU8 a.data TAG_SET) es.length.toUInt32) :=
    rfl
  have hbase : (pushU32 (pushU8 a.data TAG_SET) es.length.toUInt32).size = a.data.size + 5 := by
    rw [size_pushU32, size_pushU8]
  have hc := pushSet_count a es hsz
  apply List.ext_getElem
  · simp only [Arena.setElems, List.length_map, List.length_range, hc]
  · intro i h1 h2
    simp only [Arena.setElems, List.getElem_map, List.getElem_range]
    simp only [Arena.setElem, hrv, hr, hdata]
    rw [show a.data.size + 5 + i * 4
        = (pushU32 (pushU8 a.data TAG_SET) es.length.toUInt32).size + 4 * i by rw [hbase]; omega,
      readU32_foldl_pushU32_at _ es i h2, getElem!_pos es i h2]

public theorem pushSet_tag (a : Arena) (es : List Ref)
    (hsz : a.data.size + 5 + 4 * es.length < UInt32.size) :
    (a.pushSet es).1.tag (a.pushSet es).2 = TAG_SET := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushSet es).2 = a.data.size.toUInt32 := rfl
  have hdata : (a.pushSet es).1.data
      = es.foldl (fun d r => pushU32 d r) (pushU32 (pushU8 a.data TAG_SET) es.length.toUInt32) :=
    rfl
  simp only [Arena.tag, hrv, hr, hdata]
  exact tag_fresh (a := a) (tag := TAG_SET)
    (edata_trans (edata_pushU32 _ _) (edata_foldl_pushU32 _ es))

/-- `pushSet` holds the set `vs` when the refs hold exactly the values of `vs`
    and there are as many refs as values. -/
public theorem pushSet_corr (a : Arena) (es : List Ref) (vs : List Value)
    (hsz : a.data.size + 5 + 4 * es.length < UInt32.size)
    (hlen : es.length = vs.length)
    (hlt : ∀ e ∈ es, e.toNat < a.data.size)
    (hall : AllIn a vs es) (hin : ∀ e ∈ es, InVals a vs e) :
    VCorr (a.pushSet es).1 (.set (.mk vs)) (a.pushSet es).2 := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushSet es).2 = a.data.size.toUInt32 := rfl
  have hext := pushSet_extends a es
  have hsize : (a.pushSet es).1.data.size = a.data.size + 5 + 4 * es.length := pushSet_size a es
  simp only [VCorr]
  rw [pushSet_tag a es hsz, pushSet_count a es hsz, pushSet_elems a es hsz]
  refine ⟨rfl, ?_, hlen, ?_, AllIn.extend hext vs es hall,
    fun e he => InVals.extend hext vs e (hin e he)⟩
  · simp only [Arena.size, hsize, hrv, hr]; omega
  · intro e he
    rw [UInt32.lt_iff_toNat_lt, hrv, hr]; exact hlt e he

/-- The count word of a pushed record. -/
public theorem pushRec_count (a : Arena) (fs : List (Ref × Ref))
    (hsz : a.data.size + 5 + 8 * fs.length < UInt32.size) :
    (a.pushRec fs).1.recCount (a.pushRec fs).2 = fs.length := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushRec fs).2 = a.data.size.toUInt32 := rfl
  have hdata : (a.pushRec fs).1.data
      = fs.foldl (fun d (k, v) => pushU32 (pushU32 d k) v)
          (pushU32 (pushU8 a.data TAG_REC) fs.length.toUInt32) := rfl
  have hbase : (pushU32 (pushU8 a.data TAG_REC) fs.length.toUInt32).size = a.data.size + 5 := by
    rw [size_pushU32, size_pushU8]
  simp only [Arena.recCount, hrv, hr, hdata]
  rw [readU32_foldl_pushRec_lt _ fs (a.data.size + 1) (by rw [hbase]; omega),
    readU32_pushU32_at _ _ (by rw [size_pushU8])]
  exact toNat_size_toUInt32 _ (by omega)

/-- The fields of a pushed record are the given pairs, in order. -/
public theorem pushRec_fields (a : Arena) (fs : List (Ref × Ref))
    (hsz : a.data.size + 5 + 8 * fs.length < UInt32.size) :
    (a.pushRec fs).1.recFields (a.pushRec fs).2 = fs := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushRec fs).2 = a.data.size.toUInt32 := rfl
  have hdata : (a.pushRec fs).1.data
      = fs.foldl (fun d (k, v) => pushU32 (pushU32 d k) v)
          (pushU32 (pushU8 a.data TAG_REC) fs.length.toUInt32) := rfl
  have hbase : (pushU32 (pushU8 a.data TAG_REC) fs.length.toUInt32).size = a.data.size + 5 := by
    rw [size_pushU32, size_pushU8]
  have hc := pushRec_count a fs hsz
  apply List.ext_getElem
  · simp only [Arena.recFields, List.length_map, List.length_range, hc]
  · intro i h1 h2
    simp only [Arena.recFields, List.getElem_map, List.getElem_range]
    simp only [Arena.recField, hrv, hr, hdata]
    have hidx := readU32_foldl_pushRec_at
      (pushU32 (pushU8 a.data TAG_REC) fs.length.toUInt32) fs i h2
    rw [hbase] at hidx
    rw [show a.data.size + 5 + i * 8 = a.data.size + 5 + 8 * i by omega, hidx.1, hidx.2,
      getElem!_pos fs i h2]

public theorem pushRec_tag (a : Arena) (fs : List (Ref × Ref))
    (hsz : a.data.size + 5 + 8 * fs.length < UInt32.size) :
    (a.pushRec fs).1.tag (a.pushRec fs).2 = TAG_REC := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushRec fs).2 = a.data.size.toUInt32 := rfl
  have hdata : (a.pushRec fs).1.data
      = fs.foldl (fun d (k, v) => pushU32 (pushU32 d k) v)
          (pushU32 (pushU8 a.data TAG_REC) fs.length.toUInt32) := rfl
  simp only [Arena.tag, hrv, hr, hdata]
  exact tag_fresh (a := a) (tag := TAG_REC)
    (edata_trans (edata_pushU32 _ _) (edata_foldl_pushRec _ fs))

/-- `pushRec` holds the record `kvs` when the fields hold exactly the entries of
    `kvs` and there are as many fields as entries. -/
public theorem pushRec_corr (a : Arena) (fs : List (Ref × Ref)) (kvs : List (Attr × Value))
    (hsz : a.data.size + 5 + 8 * fs.length < UInt32.size)
    (hlen : fs.length = kvs.length)
    (hlt : ∀ f ∈ fs, f.1.toNat < a.data.size ∧ f.2.toNat < a.data.size)
    (hall : FieldsIn a kvs fs) (hin : ∀ f ∈ fs, InFields a kvs f) :
    VCorr (a.pushRec fs).1 (.record (.mk kvs)) (a.pushRec fs).2 := by
  have hr : (a.data.size.toUInt32).toNat = a.data.size := toNat_size_toUInt32 _ (by omega)
  have hrv : (a.pushRec fs).2 = a.data.size.toUInt32 := rfl
  have hext := pushRec_extends a fs
  have hsize : (a.pushRec fs).1.data.size = a.data.size + 5 + 8 * fs.length := pushRec_size a fs
  simp only [VCorr]
  rw [pushRec_tag a fs hsz, pushRec_count a fs hsz, pushRec_fields a fs hsz]
  refine ⟨rfl, ?_, hlen, ?_, FieldsIn.extend hext kvs fs hall,
    fun f hf => InFields.extend hext kvs f (hin f hf)⟩
  · simp only [Arena.size, hsize, hrv, hr]; omega
  · intro f hf
    rw [UInt32.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, hrv, hr]; exact hlt f hf

/-- `pushSet_corr` from a pointwise relation: the refs `es` hold the values `ws`
    elementwise, and `vs` has the same members and the same length as `ws`. -/
public theorem pushSet_corr_of_rel (a : Arena) (es : List Ref) (ws vs : List Value)
    (hsz : a.data.size + 5 + 4 * es.length < UInt32.size)
    (hrel : ListRel (VCorr a) ws es)
    (hmem : ∀ x, x ∈ vs ↔ x ∈ ws) (hlen : ws.length = vs.length) :
    VCorr (a.pushSet es).1 (.set (.mk vs)) (a.pushSet es).2 := by
  apply pushSet_corr a es vs hsz (by rw [← hlen]; exact hrel.length_eq.symm)
  · intro e he
    obtain ⟨_, _, h⟩ := hrel.mem_right e he
    exact h.lt_size
  · rw [AllIn_iff]
    intro v hv
    exact hrel.mem_left v ((hmem v).1 hv)
  · intro e he
    rw [InVals_iff]
    obtain ⟨w, hw, h⟩ := hrel.mem_right e he
    exact ⟨w, (hmem w).2 hw, h⟩

/-- `pushRec_corr` from a pointwise relation between the entries and the fields. -/
public theorem pushRec_corr_of_rel (a : Arena) (fs : List (Ref × Ref)) (kvs : List (Attr × Value))
    (hsz : a.data.size + 5 + 8 * fs.length < UInt32.size)
    (hrel : ListRel (fun kv f => StrAt a f.1 kv.1 ∧ VCorr a kv.2 f.2) kvs fs) :
    VCorr (a.pushRec fs).1 (.record (.mk kvs)) (a.pushRec fs).2 := by
  apply pushRec_corr a fs kvs hsz hrel.length_eq.symm
  · intro f hf
    obtain ⟨_, _, h1, h2⟩ := hrel.mem_right f hf
    have := h1.lt_size
    exact ⟨by omega, h2.lt_size⟩
  · rw [FieldsIn_iff]
    intro kv hkv
    exact hrel.mem_left kv hkv
  · intro f hf
    rw [InFields_iff]
    exact hrel.mem_right f hf

/-! ### Erasure establishes `VCorr`

`eraseP` pushes the elements of a set in their original order, one ref per
element, while `InstrSem.erase` rebuilds the set with `Set.make`, which sorts
and removes duplicates. `VCorr` requires the arena count to equal the length of
the erased element list, so `eraseP_corr` needs, inside every set, that the
erased element list `eraseList vs` has no duplicates. This is also necessary:
`(Set.make l).elts` has the same members as `l`, so it has length `l.length`
iff `l` is duplicate-free. It fails, for example, for a non-canonical
`Set.mk [1, 1]`.

No well-formedness of the input is needed otherwise: `VCorr` relates a set to
its arena elements by membership and count only, so the input order does not
matter, and records are compared field by field in order (`erase` keeps the
key list as is, and so does `eraseFieldsP`). -/

mutual
/-- Inside every set of `v`, the erased elements are pairwise distinct. -/
public def EraseNodup : Value → Prop
  | .prim _ => True
  | .ext _ => True
  | .set (.mk vs) => (InstrSem.eraseList vs).Nodup ∧ EraseNodupList vs
  | .record (.mk kvs) => EraseNodupFields kvs

public def EraseNodupList : List Value → Prop
  | [] => True
  | v :: vs => EraseNodup v ∧ EraseNodupList vs

public def EraseNodupFields : List (Attr × Value) → Prop
  | [] => True
  | (_, v) :: kvs => EraseNodup v ∧ EraseNodupFields kvs
end

/-- A list strictly sorted by some key has no duplicates. -/
public theorem nodup_of_sortedBy {α β} [LT β] [StrictLT β] {f : α → β} :
    ∀ {xs : List α}, xs.SortedBy f → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    refine List.nodup_cons.mpr ⟨?_, nodup_of_sortedBy (List.tail_sortedBy h)⟩
    intro hx
    exact StrictLT.irreflexive (f x) (List.sortedBy_implies_head_lt_tail h x hx)

/-- Two duplicate-free lists with the same members have the same length. -/
public theorem nodup_length_eq {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (h : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.length = ys.length :=
  ((List.perm_ext_iff_of_nodup hx hy).2 h).length_eq

/-- `Set.make` keeps every element of a duplicate-free list: its element list
    has the same members and the same length. -/
public theorem make_mem_length {α : Type} [LT α] [DecidableLT α] [StrictLT α]
    {l ws : List α} (hl : l.Nodup) (hs : Set.make l = Set.mk ws) :
    (∀ x, x ∈ ws ↔ x ∈ l) ∧ l.length = ws.length := by
  have hmem : ∀ x, x ∈ ws ↔ x ∈ l := by
    intro x
    rw [Set.mem_set_iff_mem_mk, ← hs, Set.mem_make]
  refine ⟨hmem, ?_⟩
  have hwf := Set.make_wf l
  rw [hs, Set.wf_iff_sorted] at hwf
  exact nodup_length_eq hl (nodup_of_sortedBy hwf) (fun x => (hmem x).symm)

mutual
theorem eraseP_corr_aux : ∀ (v : Value) (a a' : Arena) (r : Ref),
    EraseNodup v → eraseP a v = some (a', r) → a'.data.size < UInt32.size →
    VCorr a' (InstrSem.erase v) r
  | .prim (.bool b), a, a', r, _, he, hb => by
    rw [eraseP] at he
    obtain ⟨rfl, rfl⟩ := proj_some_pair he
    rw [InstrSem.erase]
    exact pushBool_corr a b (by rw [← pushBool_size a b]; exact hb)
  | .prim (.int i), a, a', r, _, he, hb => by
    rw [eraseP] at he
    obtain ⟨rfl, rfl⟩ := proj_some_pair he
    rw [InstrSem.erase]
    exact pushInt_corr a i (by rw [← pushInt_size a i]; exact hb)
  | .prim (.string s), a, a', r, _, he, hb => by
    rw [eraseP] at he
    obtain ⟨rfl, rfl⟩ := proj_some_pair he
    rw [InstrSem.erase]
    exact pushStr_corr a s (by rw [← pushStr_size a s]; exact hb)
  | .prim (.entityUID u), a, a', r, _, he, hb => by
    rw [eraseP] at he
    obtain ⟨rfl, rfl⟩ := proj_some_pair he
    rw [InstrSem.erase]
    exact pushUid_corr a u (by rw [← pushUid_size a _ _]; exact hb)
  | .ext (.decimal d), a, a', r, _, he, hb => by
    rw [eraseP] at he
    obtain ⟨rfl, rfl⟩ := proj_some_pair he
    rw [InstrSem.erase]
    exact pushNum_corr a .decimal d (by rw [← pushNum_size a _ d]; exact hb)
  | .ext (.datetime dt), a, a', r, _, he, hb => by
    rw [eraseP] at he
    obtain ⟨rfl, rfl⟩ := proj_some_pair he
    rw [InstrSem.erase]
    exact pushNum_corr a .datetime dt.val (by rw [← pushNum_size a _ dt.val]; exact hb)
  | .ext (.duration dur), a, a', r, _, he, hb => by
    rw [eraseP] at he
    obtain ⟨rfl, rfl⟩ := proj_some_pair he
    rw [InstrSem.erase]
    exact pushNum_corr a .duration dur.val (by rw [← pushNum_size a _ dur.val]; exact hb)
  | .ext (.ipaddr ip), a, a', r, _, he, hb => by
    rw [eraseP] at he
    obtain ⟨rfl, rfl⟩ := proj_some_pair he
    rw [InstrSem.erase]
    exact pushIpNet_corr a ip (by rw [← pushIpNet_size a ip]; exact hb)
  | .set (.mk vs), a, a', r, hn, he, hb => by
    simp only [EraseNodup] at hn
    rw [eraseP] at he
    cases hel : eraseListP a vs with
    | none => rw [hel] at he; simp at he
    | some p =>
      obtain ⟨a1, refs⟩ := p
      rw [hel] at he
      obtain ⟨rfl, rfl⟩ := proj_some_pair he
      have hsize := pushSet_size a1 refs
      have hb1 : a1.data.size < UInt32.size := by omega
      have hrel := eraseListP_corr_aux vs a a1 refs hn.2 hel hb1
      rw [InstrSem.erase]
      generalize hs : Set.make (InstrSem.eraseList vs) = S
      obtain ⟨ws⟩ := S
      have ⟨hmem, hlen⟩ := make_mem_length hn.1 hs
      exact pushSet_corr_of_rel a1 refs _ ws (by omega) hrel hmem hlen
  | .record (.mk kvs), a, a', r, hn, he, hb => by
    simp only [EraseNodup] at hn
    rw [eraseP] at he
    cases hef : eraseFieldsP a kvs with
    | none => rw [hef] at he; simp at he
    | some p =>
      obtain ⟨a1, fs⟩ := p
      rw [hef] at he
      obtain ⟨rfl, rfl⟩ := proj_some_pair he
      have hsize := pushRec_size a1 fs
      have hb1 : a1.data.size < UInt32.size := by omega
      have hrel := eraseFieldsP_corr_aux kvs a a1 fs hn hef hb1
      rw [InstrSem.erase]
      exact pushRec_corr_of_rel a1 fs _ (by omega) hrel

theorem eraseListP_corr_aux : ∀ (vs : List Value) (a a' : Arena) (refs : List Ref),
    EraseNodupList vs → eraseListP a vs = some (a', refs) → a'.data.size < UInt32.size →
    ListRel (VCorr a') (InstrSem.eraseList vs) refs
  | [], a, a', refs, _, he, _ => by
    rw [eraseListP] at he
    obtain ⟨_, rfl⟩ := proj_some_pair he
    simp only [InstrSem.eraseList, ListRel]
  | v :: vs, a, a', refs, hn, he, hb => by
    simp only [EraseNodupList] at hn
    rw [eraseListP] at he
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at he
    obtain ⟨a1, r1, he1, a2, rs, he2, heq⟩ := he
    obtain ⟨rfl, rfl⟩ := proj_some_pair heq
    have hext := eraseListP_extends a1 vs he2
    have hb1 : a1.data.size < UInt32.size := Nat.lt_of_le_of_lt hext.size_le hb
    have hhead := eraseP_corr_aux v a a1 r1 hn.1 he1 hb1
    have hrest := eraseListP_corr_aux vs a1 a' rs hn.2 he2 hb
    simp only [InstrSem.eraseList, ListRel]
    exact ⟨VCorr.extend hext _ _ hhead, hrest⟩

theorem eraseFieldsP_corr_aux : ∀ (kvs : List (Attr × Value)) (a a' : Arena)
    (fs : List (Ref × Ref)),
    EraseNodupFields kvs → eraseFieldsP a kvs = some (a', fs) → a'.data.size < UInt32.size →
    ListRel (fun kv f => StrAt a' f.1 kv.1 ∧ VCorr a' kv.2 f.2) (InstrSem.eraseFields kvs) fs
  | [], a, a', fs, _, he, _ => by
    rw [eraseFieldsP] at he
    obtain ⟨_, rfl⟩ := proj_some_pair he
    simp only [InstrSem.eraseFields, ListRel]
  | (k, v) :: kvs, a, a', fs, hn, he, hb => by
    simp only [EraseNodupFields] at hn
    rw [eraseFieldsP] at he
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at he
    obtain ⟨a1, vr, hev, a2, rest, her, heq⟩ := he
    obtain ⟨rfl, rfl⟩ := proj_some_pair heq
    have hext2 := eraseFieldsP_extends a1 kvs her
    have hext1 := eraseP_extends (a.pushStr k).1 v hev
    have hb1 : a1.data.size < UInt32.size := Nat.lt_of_le_of_lt hext2.size_le hb
    have hb0 : (a.pushStr k).1.data.size < UInt32.size :=
      Nat.lt_of_le_of_lt hext1.size_le hb1
    have hkey : StrAt (a.pushStr k).1 (a.pushStr k).2 k := by
      have h := pushStr_corr a k (by rw [← pushStr_size a k]; exact hb0)
      simp only [VCorr] at h
      exact h.2
    have hval := eraseP_corr_aux v (a.pushStr k).1 a1 vr hn.1 hev hb1
    have hrest := eraseFieldsP_corr_aux kvs a1 a' rest hn.2 her hb
    simp only [InstrSem.eraseFields, ListRel]
    exact ⟨⟨(hkey.extend hext1).extend hext2, VCorr.extend hext2 _ _ hval⟩, hrest⟩
end

/-- Erasing a value into the arena extends it and leaves a ref that holds the
    erased value, if the erased elements inside every set are distinct and the
    final arena fits `UInt32` offsets. -/
public theorem eraseP_corr {a : Arena} {v : Value} {a' : Arena} {r : Ref}
    (hn : EraseNodup v) (he : eraseP a v = some (a', r))
    (hb : a'.data.size < UInt32.size) :
    Extends a a' ∧ VCorr a' (InstrSem.erase v) r :=
  ⟨eraseP_extends a v he, eraseP_corr_aux v a a' r hn he hb⟩

public theorem eraseListP_corr {a : Arena} {vs : List Value} {a' : Arena} {refs : List Ref}
    (hn : EraseNodupList vs) (he : eraseListP a vs = some (a', refs))
    (hb : a'.data.size < UInt32.size) :
    Extends a a' ∧ ListRel (VCorr a') (InstrSem.eraseList vs) refs :=
  ⟨eraseListP_extends a vs he, eraseListP_corr_aux vs a a' refs hn he hb⟩

public theorem eraseFieldsP_corr {a : Arena} {kvs : List (Attr × Value)} {a' : Arena}
    {fs : List (Ref × Ref)}
    (hn : EraseNodupFields kvs) (he : eraseFieldsP a kvs = some (a', fs))
    (hb : a'.data.size < UInt32.size) :
    Extends a a' ∧
    ListRel (fun kv f => StrAt a' f.1 kv.1 ∧ VCorr a' kv.2 f.2) (InstrSem.eraseFields kvs) fs :=
  ⟨eraseFieldsP_extends a kvs he, eraseFieldsP_corr_aux kvs a a' fs hn he hb⟩

/-! ### Functional uniqueness of `VCorr`

`VCorr a v r` determines `v` among canonical values: scalars are determined by
the bytes the readers return; a set is determined by its members (every member
of `v` is held by an element ref, every element ref holds a member of `w`), and
two strictly sorted lists with the same members are equal; a record likewise,
with keys strictly sorted. `Canonical` asks every nested set and record to be
`WellFormed`, which is strict sortedness (`Set.wf_iff_sorted`,
`Map.wf_iff_sorted`). -/

mutual
/-- Every set and record inside the value is well-formed (sorted, no
    duplicates / duplicate keys), as Cedar's evaluator produces them. -/
public def Canonical : Value → Prop
  | .set (.mk vs)     => (Set.mk vs).WellFormed ∧ CanonicalList vs
  | .record (.mk kvs) => (Map.mk kvs).WellFormed ∧ CanonicalFields kvs
  | _ => True

public def CanonicalList : List Value → Prop
  | [] => True
  | v :: vs => Canonical v ∧ CanonicalList vs

public def CanonicalFields : List (Attr × Value) → Prop
  | [] => True
  | (_, v) :: kvs => Canonical v ∧ CanonicalFields kvs
end

public theorem CanonicalList_iff : ∀ {vs : List Value}, CanonicalList vs ↔ ∀ x ∈ vs, Canonical x
  | [] => by simp only [CanonicalList, List.not_mem_nil, false_implies, implies_true]
  | v :: vs => by
    simp only [CanonicalList, List.mem_cons, forall_eq_or_imp, CanonicalList_iff (vs := vs)]

public theorem CanonicalFields_iff :
    ∀ {kvs : List (Attr × Value)}, CanonicalFields kvs ↔ ∀ kv ∈ kvs, Canonical kv.2
  | [] => by simp only [CanonicalFields, List.not_mem_nil, false_implies, implies_true]
  | (k, v) :: kvs => by
    simp only [CanonicalFields, List.mem_cons, forall_eq_or_imp, CanonicalFields_iff (kvs := kvs)]

/-- `Map.make` of canonical values is canonical. -/
public theorem canonical_make_rec {l : List (Attr × Value)} (hc : ∀ kv ∈ l, Canonical kv.2) :
    Canonical (.record (Map.make l)) := by
  have hwf := Map.make_wf l
  have hmem : ∀ x, x ∈ (Map.make l).toList → x ∈ l := fun _ hx => Map.mem_make_mem_list hx
  generalize Map.make l = M at hwf hmem
  rcases M with ⟨kvs⟩
  simp only [Canonical]
  exact ⟨hwf, CanonicalFields_iff.mpr fun kv hkv => hc kv (hmem kv (by simpa using hkv))⟩

/-- A value found in a canonical record is canonical. -/
public theorem canonical_find {m : Map Attr Value} {a : Attr} {w : Value}
    (hc : Canonical (.record m)) (h : m.find? a = some w) : Canonical w := by
  rcases m with ⟨kvs⟩
  simp only [Canonical] at hc
  exact CanonicalFields_iff.mp hc.2 (a, w) (by simpa using Map.find?_mem_toList h)

/-- A primitive is canonical. -/
public theorem canonical_prim (p : Prim) : Canonical (.prim p) := by simp [Canonical]

/-- The arena tag of a value kind. -/
public def valTag : Value → UInt8
  | .prim (.bool _)      => TAG_BOOL
  | .prim (.int _)       => TAG_INT
  | .prim (.string _)    => TAG_STR
  | .prim (.entityUID _) => TAG_UID
  | .set _               => TAG_SET
  | .record _            => TAG_REC
  | .ext (.ipaddr _)     => TAG_IP
  | .ext (.decimal _)    => TAG_DEC
  | .ext (.datetime _)   => TAG_DT
  | .ext (.duration _)   => TAG_DUR

/-- The tag of a ref holding a value. -/
public theorem VCorr.tag {a : Arena} :
    ∀ {v : Value} {r : Ref}, VCorr a v r → a.tag r = valTag v
  | .prim (.bool _), _, h => by simp only [VCorr] at h; exact h.1
  | .prim (.int _), _, h => by simp only [VCorr] at h; exact h.1
  | .prim (.string _), _, h => by simp only [VCorr] at h; exact h.1
  | .prim (.entityUID _), _, h => by simp only [VCorr] at h; exact h.1
  | .ext (.ipaddr _), _, h => by simp only [VCorr] at h; exact h.1
  | .ext (.decimal _), _, h => by simp only [VCorr] at h; exact h.1
  | .ext (.datetime _), _, h => by simp only [VCorr] at h; exact h.1
  | .ext (.duration _), _, h => by simp only [VCorr] at h; exact h.1
  | .set (.mk _), _, h => by simp only [VCorr] at h; exact h.1
  | .record (.mk _), _, h => by simp only [VCorr] at h; exact h.1

mutual
theorem VCorr.unique_aux (a : Arena) : ∀ (v w : Value) (r : Ref),
    Canonical v → Canonical w → VCorr a v r → VCorr a w r → v = w
  | .prim (.bool b), w, r, _, _, hv, hw => by
    have ht := hw.tag; rw [hv.tag] at ht
    rcases w with ((b'|b'|b'|b') | ⟨⟨b'⟩⟩ | ⟨⟨b'⟩⟩ | (b'|b'|b'|b'))
    all_goals (try (first | (simp only [valTag] at ht; done) | (simp only [valTag] at ht; exfalso; revert ht; decide) | (simp only [VCorr] at hw; done)))
    simp only [VCorr] at hv hw
    rw [← hv.2.2, ← hw.2.2]
  | .prim (.int i), w, r, _, _, hv, hw => by
    have ht := hw.tag; rw [hv.tag] at ht
    rcases w with ((i'|i'|i'|i') | ⟨⟨i'⟩⟩ | ⟨⟨i'⟩⟩ | (i'|i'|i'|i'))
    all_goals (try (first | (simp only [valTag] at ht; done) | (simp only [valTag] at ht; exfalso; revert ht; decide) | (simp only [VCorr] at hw; done)))
    simp only [VCorr] at hv hw
    rw [← hv.2.2, ← hw.2.2]
  | .prim (.string s), w, r, _, _, hv, hw => by
    have ht := hw.tag; rw [hv.tag] at ht
    rcases w with ((s'|s'|s'|s') | ⟨⟨s'⟩⟩ | ⟨⟨s'⟩⟩ | (s'|s'|s'|s'))
    all_goals (try (first | (simp only [valTag] at ht; done) | (simp only [valTag] at ht; exfalso; revert ht; decide) | (simp only [VCorr] at hw; done)))
    simp only [VCorr] at hv hw
    rw [← hv.2.2, ← hw.2.2]
  | .prim (.entityUID u), w, r, _, _, hv, hw => by
    have ht := hw.tag; rw [hv.tag] at ht
    rcases w with ((u'|u'|u'|u') | ⟨⟨u'⟩⟩ | ⟨⟨u'⟩⟩ | (u'|u'|u'|u'))
    all_goals (try (first | (simp only [valTag] at ht; done) | (simp only [valTag] at ht; exfalso; revert ht; decide) | (simp only [VCorr] at hw; done)))
    simp only [VCorr, UidAt] at hv hw
    have hty : u.ty = u'.ty := encName_inj (hv.2.2.2.1.symm.trans hw.2.2.2.1)
    have heid : u.eid = u'.eid := hv.2.2.2.2.symm.trans hw.2.2.2.2
    cases u; cases u'
    simp only at hty heid
    rw [hty, heid]
  | .ext (.ipaddr ip), w, r, _, _, hv, hw => by
    have ht := hw.tag; rw [hv.tag] at ht
    rcases w with ((ip'|ip'|ip'|ip') | ⟨⟨ip'⟩⟩ | ⟨⟨ip'⟩⟩ | (ip'|ip'|ip'|ip'))
    all_goals (try (first | (simp only [valTag] at ht; done) | (simp only [valTag] at ht; exfalso; revert ht; decide) | (simp only [VCorr] at hw; done)))
    simp only [VCorr] at hv hw
    rw [IpOps.ipFields_inj (hv.2.2.symm.trans hw.2.2)]
  | .ext (.decimal i), w, r, _, _, hv, hw => by
    have ht := hw.tag; rw [hv.tag] at ht
    rcases w with ((i'|i'|i'|i') | ⟨⟨i'⟩⟩ | ⟨⟨i'⟩⟩ | (i'|i'|i'|i'))
    all_goals (try (first | (simp only [valTag] at ht; done) | (simp only [valTag] at ht; exfalso; revert ht; decide) | (simp only [VCorr] at hw; done)))
    simp only [VCorr] at hv hw
    rw [← hv.2.2, ← hw.2.2]
  | .ext (.datetime ⟨i⟩), w, r, _, _, hv, hw => by
    have ht := hw.tag; rw [hv.tag] at ht
    rcases w with ((i'|i'|i'|i') | ⟨⟨i'⟩⟩ | ⟨⟨i'⟩⟩ | (i'|i'|i'|i'))
    all_goals (try (first | (simp only [valTag] at ht; done) | (simp only [valTag] at ht; exfalso; revert ht; decide) | (simp only [VCorr] at hw; done)))
    obtain ⟨j⟩ := i'
    simp only [VCorr] at hv hw
    rw [← hv.2.2, ← hw.2.2]
  | .ext (.duration ⟨i⟩), w, r, _, _, hv, hw => by
    have ht := hw.tag; rw [hv.tag] at ht
    rcases w with ((i'|i'|i'|i') | ⟨⟨i'⟩⟩ | ⟨⟨i'⟩⟩ | (i'|i'|i'|i'))
    all_goals (try (first | (simp only [valTag] at ht; done) | (simp only [valTag] at ht; exfalso; revert ht; decide) | (simp only [VCorr] at hw; done)))
    obtain ⟨j⟩ := i'
    simp only [VCorr] at hv hw
    rw [← hv.2.2, ← hw.2.2]
  | .set (.mk vs), w, r, hcv, hcw, hv, hw => by
    have ht := hw.tag; rw [hv.tag] at ht
    rcases w with ((ws|ws|ws|ws) | ⟨⟨ws⟩⟩ | ⟨⟨ws⟩⟩ | (ws|ws|ws|ws))
    all_goals (try (first | (simp only [valTag] at ht; done) | (simp only [valTag] at ht; exfalso; revert ht; decide) | (simp only [VCorr] at hw; done)))
    simp only [Canonical] at hcv hcw
    simp only [VCorr] at hv hw
    obtain ⟨_, _, _, _, hallv, hinv⟩ := hv
    obtain ⟨_, _, _, _, hallw, hinw⟩ := hw
    rw [AllIn_iff] at hallv hallw
    have hcws := CanonicalList_iff.1 hcw.2
    have hsub1 : vs ⊆ ws := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := hallv x hx
      obtain ⟨y, hy, hye⟩ := InVals_iff.1 (hinw e he)
      rw [unique_list a vs hcv.2 x hx y e (hcws y hy) hxe hye]; exact hy
    have hsub2 : ws ⊆ vs := by
      intro y hy
      obtain ⟨e, he, hye⟩ := hallw y hy
      obtain ⟨x, hx, hxe⟩ := InVals_iff.1 (hinv e he)
      rw [← unique_list a vs hcv.2 x hx y e (hcws y hy) hxe hye]; exact hx
    have hs1 : List.SortedBy id vs := (Set.wf_iff_sorted _).mp hcv.1
    have hs2 : List.SortedBy id ws := (Set.wf_iff_sorted _).mp hcw.1
    rw [List.sortedBy_equiv_implies_eq id hs1 hs2 ⟨hsub1, hsub2⟩]
  | .record (.mk kvs), w, r, hcv, hcw, hv, hw => by
    have ht := hw.tag; rw [hv.tag] at ht
    rcases w with ((kws|kws|kws|kws) | ⟨⟨kws⟩⟩ | ⟨⟨kws⟩⟩ | (kws|kws|kws|kws))
    all_goals (try (first | (simp only [valTag] at ht; done) | (simp only [valTag] at ht; exfalso; revert ht; decide) | (simp only [VCorr] at hw; done)))
    simp only [Canonical] at hcv hcw
    simp only [VCorr] at hv hw
    obtain ⟨_, _, _, _, hallv, hinv⟩ := hv
    obtain ⟨_, _, _, _, hallw, hinw⟩ := hw
    rw [FieldsIn_iff] at hallv hallw
    have hcws := CanonicalFields_iff.1 hcw.2
    have hsub1 : kvs ⊆ kws := by
      intro kv hkv
      obtain ⟨f, hf, hk, hx⟩ := hallv kv hkv
      obtain ⟨kw, hkw, hk', hy⟩ := InFields_iff.1 (hinw f hf)
      have h1 : kv.1 = kw.1 := hk.2.symm.trans hk'.2
      have h2 : kv.2 = kw.2 := unique_fields a kvs hcv.2 kv hkv kw.2 f.2 (hcws kw hkw) hx hy
      rw [Prod.ext h1 h2]; exact hkw
    have hsub2 : kws ⊆ kvs := by
      intro kw hkw
      obtain ⟨f, hf, hk', hy⟩ := hallw kw hkw
      obtain ⟨kv, hkv, hk, hx⟩ := InFields_iff.1 (hinv f hf)
      have h1 : kv.1 = kw.1 := hk.2.symm.trans hk'.2
      have h2 : kv.2 = kw.2 := unique_fields a kvs hcv.2 kv hkv kw.2 f.2 (hcws kw hkw) hx hy
      rw [← Prod.ext h1 h2]; exact hkv
    have hs1 : List.SortedBy Prod.fst kvs := by
      simpa only [Map.toList_mk_id] using Map.wf_iff_sorted.mp hcv.1
    have hs2 : List.SortedBy Prod.fst kws := by
      simpa only [Map.toList_mk_id] using Map.wf_iff_sorted.mp hcw.1
    rw [List.sortedBy_equiv_implies_eq Prod.fst hs1 hs2 ⟨hsub1, hsub2⟩]

theorem unique_list (a : Arena) : ∀ (vs : List Value), CanonicalList vs →
    ∀ x ∈ vs, ∀ (w : Value) (e : Ref), Canonical w → VCorr a x e → VCorr a w e → x = w
  | [], _, _, hx, _, _, _, _, _ => by simp at hx
  | v :: vs, hc, x, hx, w, e, hw, h1, h2 => by
    simp only [CanonicalList] at hc
    rcases List.mem_cons.1 hx with hxv | hx'
    · rw [hxv] at h1 ⊢
      exact VCorr.unique_aux a v w e hc.1 hw h1 h2
    · exact unique_list a vs hc.2 x hx' w e hw h1 h2

theorem unique_fields (a : Arena) : ∀ (kvs : List (Attr × Value)), CanonicalFields kvs →
    ∀ kv ∈ kvs, ∀ (w : Value) (e : Ref), Canonical w → VCorr a kv.2 e → VCorr a w e → kv.2 = w
  | [], _, _, hx, _, _, _, _, _ => by simp at hx
  | (k, v) :: kvs, hc, kv, hx, w, e, hw, h1, h2 => by
    simp only [CanonicalFields] at hc
    rcases List.mem_cons.1 hx with hxv | hx'
    · rw [hxv] at h1 ⊢
      exact VCorr.unique_aux a v w e hc.1 hw h1 h2
    · exact unique_fields a kvs hc.2 kv hx' w e hw h1 h2
end

/-- A ref holds at most one canonical value. -/
public theorem VCorr.unique {a : Arena} {v w : Value} {r : Ref}
    (hv : VCorr a v r) (hw : VCorr a w r) (hcv : Canonical v) (hcw : Canonical w) : v = w :=
  VCorr.unique_aux a v w r hcv hcw hv hw

/-! ### Erased values are canonical

`erase` rebuilds sets with `Set.make`, which sorts them, and keeps the entry list
of a record as is. So `erase v` is canonical as soon as every record inside `v`
has strictly sorted keys (`Map.WellFormed`). Sets of `v` need not be sorted. -/

mutual
/-- Every record inside `v` has strictly sorted keys. -/
public def RecSorted : Value → Prop
  | .prim _ => True
  | .ext _ => True
  | .set (.mk vs) => RecSortedList vs
  | .record (.mk kvs) => List.SortedBy Prod.fst kvs ∧ RecSortedFields kvs

public def RecSortedList : List Value → Prop
  | [] => True
  | v :: vs => RecSorted v ∧ RecSortedList vs

public def RecSortedFields : List (Attr × Value) → Prop
  | [] => True
  | (_, v) :: kvs => RecSorted v ∧ RecSortedFields kvs
end

theorem eraseFields_map_fst :
    ∀ (kvs : List (Attr × Value)), (InstrSem.eraseFields kvs).map Prod.fst = kvs.map Prod.fst
  | [] => by simp only [InstrSem.eraseFields, List.map_nil]
  | (k, v) :: kvs => by
    simp only [InstrSem.eraseFields, List.map_cons, eraseFields_map_fst kvs]

mutual
theorem erase_canonical_aux : ∀ (v : Value), RecSorted v → Canonical (InstrSem.erase v)
  | .prim p, _ => by rw [InstrSem.erase]; simp only [Canonical]
  | .ext (.decimal _), _ => by rw [InstrSem.erase]; simp only [Canonical]
  | .ext (.datetime _), _ => by rw [InstrSem.erase]; simp only [Canonical]
  | .ext (.duration _), _ => by rw [InstrSem.erase]; simp only [Canonical]
  | .ext (.ipaddr _), _ => by rw [InstrSem.erase]; simp only [Canonical]
  | .set (.mk vs), h => by
    simp only [RecSorted] at h
    rw [InstrSem.erase]
    have hl := erase_canonical_list vs h
    have hwf := Set.make_wf (InstrSem.eraseList vs)
    generalize hs : Set.make (InstrSem.eraseList vs) = S at hwf
    obtain ⟨ws⟩ := S
    simp only [Canonical]
    refine ⟨hwf, CanonicalList_iff.2 fun x hx => hl x ?_⟩
    rw [Set.mem_set_iff_mem_mk, ← hs, Set.mem_make] at hx
    exact hx
  | .record (.mk kvs), h => by
    simp only [RecSorted] at h
    rw [InstrSem.erase]
    simp only [Canonical]
    refine ⟨Map.wf_iff_sorted.mpr ?_, erase_canonical_fields kvs h.2⟩
    simpa only [Map.toList_mk_id] using
      (List.map_eq_implies_sortedBy (eraseFields_map_fst kvs)).2 h.1


theorem erase_canonical_list : ∀ (vs : List Value), RecSortedList vs →
    ∀ x ∈ InstrSem.eraseList vs, Canonical x
  | [], _, x, hx => by simp only [InstrSem.eraseList, List.not_mem_nil] at hx
  | v :: vs, h, x, hx => by
    simp only [RecSortedList] at h
    simp only [InstrSem.eraseList, List.mem_cons] at hx
    rcases hx with hx | hx
    · rw [hx]; exact erase_canonical_aux v h.1
    · exact erase_canonical_list vs h.2 x hx

theorem erase_canonical_fields : ∀ (kvs : List (Attr × Value)), RecSortedFields kvs →
    CanonicalFields (InstrSem.eraseFields kvs)
  | [], _ => by simp only [InstrSem.eraseFields, CanonicalFields]
  | (k, v) :: kvs, h => by
    simp only [RecSortedFields] at h
    simp only [InstrSem.eraseFields, CanonicalFields]
    exact ⟨erase_canonical_aux v h.1, erase_canonical_fields kvs h.2⟩
end

/-- `erase v` is canonical when every record inside `v` has strictly sorted keys. -/
public theorem erase_canonical {v : Value} (h : RecSorted v) : Canonical (InstrSem.erase v) :=
  erase_canonical_aux v h

end Cedarx.Packed
