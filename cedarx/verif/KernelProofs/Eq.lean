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

import KernelProofs.Readers
import KernelProofs.Mem
import CedarxSpec.Thm.VM.ValCorrEq

/-!
# Structural equality and set membership in the Rust VM

The analog of `Cedarc/Thm/VM/ValCorrEq.lean` for the Rust kernel:
`mem.ref_eq` (with `mem.set_eq`, `mem.set_has`, `mem.rec_eq`), `mem.set_mem`, `exec.cell_eq`,
`exec.cell_eq_ref` decide Cedar equality and set membership on canonical values.

`MCorr` (Mem.lean) is not strong enough for the Rust `ref_eq`, for two reasons:

* `rec_eq` compares the fields of two records index by index, so it needs field `i` in
  memory to hold the `i`-th field of the (sorted) Cedar map. `MCorr` only says that the
  fields in memory and in the map are the same as sets.
* `ref_eq` compares two IP addresses by their 18 payload bytes, so it needs the `is_v6` byte
  to be `0` or `1`. `MCorr` only constrains it through `!= 0`.

`OCorr` is `MCorr` with these two clauses strengthened: records are related field by field
in order (`OFields`), and an IP address is related by its bytes (`ipBytes`).
`OCorr.mcorr` shows `OCorr` implies `MCorr`.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace KernelProofs

/-- `(∃ j', j1 ≤ j' ∧ …) ↔ (∃ j', j ≤ j' ∧ …)` for `j1 = j + 1`, the case `j' = j` by
    `simp_all`. -/
local macro "from_succ_iff" : tactic => `(tactic| (
  constructor
  · rintro ⟨j', h1, h2, h3⟩; exact ⟨j', by omega, h2, h3⟩
  · rintro ⟨j', h1, h2, h3⟩
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h; simp_all
    · exact ⟨j', by omega, h2, h3⟩))

/-! ### The ordered value relation -/

/-- The eight little-endian bytes of `w` (`pushU64`). -/
def le64 (w : UInt64) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
   (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]

/-- The 18 payload bytes of an IP address: `[is_v6 as 0/1][prefix][u64 hi][u64 lo]`. -/
def ipBytes (ip : IPAddr) : List UInt8 :=
  match ipFields ip with
  | (v6, pre, hi, lo) => [if v6 then 1 else 0, pre] ++ le64 hi ++ le64 lo

mutual
/-- `MCorr` with records related field by field in order and IP addresses by their bytes. -/
def OCorr (m : Mem) : Value → UInt32 → Prop
  | .prim p, a => MCorr m (.prim p) a
  | .ext (.ipaddr ip), a =>
    m.tag a = TAG_IP ∧ Mem.off a + 19 ≤ m.size a ∧
    bytesAt (m.seg a) (Mem.off a + 1) 18 = ipBytes ip
  | .ext (.decimal d), a => MCorr m (.ext (.decimal d)) a
  | .ext (.datetime d), a => MCorr m (.ext (.datetime d)) a
  | .ext (.duration d), a => MCorr m (.ext (.duration d)) a
  | .set (.mk vs), a =>
    m.tag a = TAG_SET ∧ Mem.off a + 5 + 4 * m.count a ≤ m.size a ∧
    m.count a = vs.length ∧ (∀ e ∈ m.setElems a, e < a) ∧
    OAllIn m vs (m.setElems a) ∧ (∀ e ∈ m.setElems a, OInVals m vs e)
  | .record (.mk kvs), a =>
    m.tag a = TAG_REC ∧ Mem.off a + 5 + 8 * m.count a ≤ m.size a ∧
    m.count a = kvs.length ∧ (∀ f ∈ m.recFields a, f.2 < a) ∧
    OFields m kvs (m.recFields a)

def OAllIn (m : Mem) : List Value → List UInt32 → Prop
  | [], _ => True
  | v :: vs, refs => (∃ e ∈ refs, OCorr m v e) ∧ OAllIn m vs refs

def OInVals (m : Mem) : List Value → UInt32 → Prop
  | [], _ => False
  | v :: vs, e => OCorr m v e ∨ OInVals m vs e

/-- The `i`-th field of the list is held by the `i`-th field of `fs`. -/
def OFields (m : Mem) : List (Attr × Value) → List (UInt32 × UInt32) → Prop
  | [], [] => True
  | (k, v) :: kvs, f :: fs => (MStrAt m f.1 k ∧ OCorr m v f.2) ∧ OFields m kvs fs
  | _, _ => False
end

/-! ### List forms of the helper relations -/

theorem OAllIn_iff {m : Mem} {refs : List UInt32} :
    ∀ {vs : List Value}, OAllIn m vs refs ↔ ∀ v ∈ vs, ∃ e ∈ refs, OCorr m v e
  | [] => by simp [OAllIn]
  | v :: vs => by simp only [OAllIn, OAllIn_iff (vs := vs), List.mem_cons, forall_eq_or_imp]

theorem OInVals_iff {m : Mem} {e : UInt32} :
    ∀ {vs : List Value}, OInVals m vs e ↔ ∃ v ∈ vs, OCorr m v e
  | [] => by simp [OInVals]
  | v :: vs => by simp only [OInVals, OInVals_iff (vs := vs), List.mem_cons, exists_eq_or_imp]

theorem OFields_iff {m : Mem} :
    ∀ {kvs : List (Attr × Value)} {fs : List (UInt32 × UInt32)},
    OFields m kvs fs ↔ ∃ h : fs.length = kvs.length, ∀ i (hi : i < kvs.length),
      MStrAt m fs[i].1 kvs[i].1 ∧ OCorr m kvs[i].2 fs[i].2
  | [], [] => by simp [OFields]
  | [], _ :: _ => by simp [OFields]
  | _ :: _, [] => by simp [OFields]
  | (k, v) :: kvs, f :: fs => by
    simp only [OFields, OFields_iff (kvs := kvs) (fs := fs), List.length_cons]
    constructor
    · rintro ⟨h0, hl, hi⟩
      refine ⟨by omega, fun i hi' => ?_⟩
      cases i with
      | zero => exact h0
      | succ i => exact hi i (by simp at hi'; omega)
    · rintro ⟨hl, hi⟩
      exact ⟨hi 0 (by simp), ⟨by omega, fun i hi' => hi (i+1) (by simp; omega)⟩⟩

theorem MAllIn_iff {m : Mem} {refs : List UInt32} :
    ∀ {vs : List Value}, MAllIn m vs refs ↔ ∀ v ∈ vs, ∃ e ∈ refs, MCorr m v e
  | [] => by simp [MAllIn]
  | v :: vs => by simp only [MAllIn, MAllIn_iff (vs := vs), List.mem_cons, forall_eq_or_imp]

theorem MInVals_iff {m : Mem} {e : UInt32} :
    ∀ {vs : List Value}, MInVals m vs e ↔ ∃ v ∈ vs, MCorr m v e
  | [] => by simp [MInVals]
  | v :: vs => by simp only [MInVals, MInVals_iff (vs := vs), List.mem_cons, exists_eq_or_imp]

theorem MFieldsIn_iff {m : Mem} {fs : List (UInt32 × UInt32)} :
    ∀ {kvs : List (Attr × Value)},
    MFieldsIn m kvs fs ↔ ∀ kv ∈ kvs, ∃ f ∈ fs, MStrAt m f.1 kv.1 ∧ MCorr m kv.2 f.2
  | [] => by simp [MFieldsIn]
  | (k, v) :: kvs => by
    simp only [MFieldsIn, MFieldsIn_iff (kvs := kvs), List.mem_cons, forall_eq_or_imp]

theorem MInFields_iff {m : Mem} {f : UInt32 × UInt32} :
    ∀ {kvs : List (Attr × Value)},
    MInFields m kvs f ↔ ∃ kv ∈ kvs, MStrAt m f.1 kv.1 ∧ MCorr m kv.2 f.2
  | [] => by simp [MInFields]
  | (k, v) :: kvs => by
    simp only [MInFields, MInFields_iff (kvs := kvs), List.mem_cons, exists_eq_or_imp]

theorem length_recFields (m : Mem) (a : UInt32) : (m.recFields a).length = m.count a := by
  simp [Mem.recFields]

theorem getElem_recFields (m : Mem) (a : UInt32) (i : Nat) (h : i < (m.recFields a).length) :
    (m.recFields a)[i] = m.recField a i := by
  simp [Mem.recFields]

theorem mem_setElems {m : Mem} {a e : UInt32} :
    e ∈ m.setElems a ↔ ∃ i, i < m.count a ∧ m.setElem a i = e := by
  simp [Mem.setElems]

/-! ### Bytes -/

theorem get!_of_bytesAt {b : ByteArray} {p n : Nat} {l : List UInt8}
    (h : bytesAt b p n = l) (hb : p + n ≤ b.size) (k : Nat) (hk : k < n) :
    b.get! (p + k) = l[k]! := by
  subst h
  have hs : b.data.size = b.size := rfl
  simp only [bytesAt]
  rw [getElem!_pos _ _ (by simp; omega)]
  simp only [List.getElem_take, List.getElem_drop, Array.getElem_toList]
  unfold ByteArray.get!
  simp
  rw [getElem!_pos _ _ (by omega)]

theorem le64_inj {w1 w2 : UInt64} (h : le64 w1 = le64 w2) : w1 = w2 := by
  rw [← le_roundtrip_UInt64 w1, ← le_roundtrip_UInt64 w2]
  simp only [le64, List.cons.injEq, and_true] at h
  obtain ⟨a, b, c, d, e, f, g, i⟩ := h
  rw [a, b, c, d, e, f, g, i]

theorem readU64_of_get! {b : ByteArray} {o : Nat} {w : UInt64}
    (h : ∀ k, k < 8 → b.get! (o + k) = (le64 w)[k]!) : readU64 b o = w := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [readU64, h0, h1, h2, h3, h4, h5, h6, h7]
  exact le_roundtrip_UInt64 w

theorem ipBytes_inj {ip1 ip2 : IPAddr} (h : ipBytes ip1 = ipBytes ip2) : ip1 = ip2 := by
  apply IpOps.ipFields_inj
  revert h
  simp only [ipBytes]
  rcases ipFields ip1 with ⟨v1, p1, h1, l1⟩
  rcases ipFields ip2 with ⟨v2, p2, h2, l2⟩
  intro h
  simp only [List.cons_append, List.cons.injEq] at h
  obtain ⟨hv, hp, h⟩ := h
  obtain ⟨hh, hl⟩ := List.append_inj h (by simp [le64])
  have hv' : v1 = v2 := by cases v1 <;> cases v2 <;> simp_all
  rw [hv', hp, le64_inj hh, le64_inj hl]

theorem ipBytes_length (ip : IPAddr) : (ipBytes ip).length = 18 := by
  simp only [ipBytes]; rcases ipFields ip with ⟨_, _, _, _⟩; simp [le64]

/-- The `MCorr` fields of an IP address from its bytes. -/
theorem ip_mcorr_of_bytes {m : Mem} {a : UInt32} {ip : IPAddr} (hb : Mem.off a + 19 ≤ m.size a)
    (h : bytesAt (m.seg a) (Mem.off a + 1) 18 = ipBytes ip) :
    (m.ipIsV6 a, m.ipPre a, m.ipHi a, m.ipLo a) = ipFields ip := by
  have hg := get!_of_bytesAt h (by simp only [Mem.size] at hb; omega)
  simp only [Mem.ipIsV6, Mem.ipPre, Mem.ipHi, Mem.ipLo, readU8]
  revert hg
  simp only [ipBytes]
  rcases ipFields ip with ⟨v6, pre, hi, lo⟩
  intro hg
  simp only [le64, List.cons_append, List.nil_append] at hg
  have e0 := hg 0 (by omega)
  have e1 := hg 1 (by omega)
  simp only [Nat.add_zero] at e0
  rw [e0, show Mem.off a + 2 = Mem.off a + 1 + 1 by omega, e1]
  have ehi : readU64 (m.seg a) (Mem.off a + 3) = hi := by
    apply readU64_of_get!; intro k hk
    have := hg (2 + k) (by omega)
    rw [show Mem.off a + 1 + (2 + k) = Mem.off a + 3 + k by omega] at this
    rw [this]
    rcases k with _|_|_|_|_|_|_|_|k <;> first | omega | simp [le64]
  have elo : readU64 (m.seg a) (Mem.off a + 11) = lo := by
    apply readU64_of_get!; intro k hk
    have := hg (10 + k) (by omega)
    rw [show Mem.off a + 1 + (10 + k) = Mem.off a + 11 + k by omega] at this
    rw [this]
    rcases k with _|_|_|_|_|_|_|_|k <;> first | omega | simp [le64]
  rw [ehi, elo]
  cases v6 <;> simp

/-! ### `OCorr` implies `MCorr` -/

theorem sizeOf_lt_set {x : Value} {vs : List Value} (h : x ∈ vs) :
    sizeOf x < sizeOf (Value.set (Set.mk vs)) := by
  simp only [Value.set.sizeOf_spec, Set.mk.sizeOf_spec]
  have := List.sizeOf_lt_of_mem h; omega

theorem sizeOf_lt_rec {kv : Attr × Value} {kvs : List (Attr × Value)} (h : kv ∈ kvs) :
    sizeOf kv.2 < sizeOf (Value.record (Map.mk kvs)) := by
  simp only [Value.record.sizeOf_spec, Map.mk.sizeOf_spec]
  have := List.sizeOf_lt_of_mem h
  rcases kv with ⟨k, x⟩
  simp only [Prod.mk.sizeOf_spec] at this ⊢; omega

theorem OCorr.mcorr_aux (m : Mem) :
    ∀ n (v : Value), sizeOf v < n → ∀ a, OCorr m v a → MCorr m v a := by
  intro n
  induction n with
  | zero => intro v h; omega
  | succ n ih =>
  intro v hs a h
  rcases v with ⟨p⟩ | ⟨⟨vs⟩⟩ | ⟨⟨kvs⟩⟩ | ⟨x⟩
  · simpa only [OCorr] using h
  · simp only [OCorr] at h
    simp only [MCorr]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨h1, h2, h3, h4, MAllIn_iff.mpr ?_, fun e he => MInVals_iff.mpr ?_⟩
    · intro v hv
      obtain ⟨e, he, hve⟩ := OAllIn_iff.mp h5 v hv
      exact ⟨e, he, ih v (by have := sizeOf_lt_set hv; omega) e hve⟩
    · obtain ⟨v, hv, hve⟩ := OInVals_iff.mp (h6 e he)
      exact ⟨v, hv, ih v (by have := sizeOf_lt_set hv; omega) e hve⟩
  · simp only [OCorr] at h
    simp only [MCorr]
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    obtain ⟨hl, hf⟩ := OFields_iff.mp h5
    refine ⟨h1, h2, h3, h4, MFieldsIn_iff.mpr ?_, fun f hfm => MInFields_iff.mpr ?_⟩
    · intro kv hkv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hkv
      obtain ⟨hk, hv⟩ := hf i hi
      exact ⟨_, List.getElem_mem (by omega), hk,
        ih _ (by have := sizeOf_lt_rec hkv; omega) _ hv⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfm
      obtain ⟨hk, hv⟩ := hf i (by omega)
      have hmem : kvs[i] ∈ kvs := List.getElem_mem _
      exact ⟨_, hmem, hk, ih _ (by have := sizeOf_lt_rec hmem; omega) _ hv⟩
  · rcases x with _ | ip | _ | _ <;> simp only [OCorr] at h <;> try exact h
    simp only [MCorr]
    exact ⟨h.1, h.2.1, ip_mcorr_of_bytes h.2.1 h.2.2⟩

theorem OCorr.mcorr {m : Mem} {v : Value} {a : UInt32} (h : OCorr m v a) : MCorr m v a :=
  OCorr.mcorr_aux m (sizeOf v + 1) v (by omega) a h

theorem OCorr.tag {m : Mem} {v : Value} {a : UInt32} (h : OCorr m v a) : m.tag a = valTag v :=
  h.mcorr.tag

/-- An address holding a number: its tag, its range and its `Int64`. -/
theorem ocorr_num_iff {m : Mem} {v : Value} {a : UInt32} {i : Int64} (hi : numOf v = some i) :
    OCorr m v a ↔ m.tag a = valTag v ∧ Mem.off a + 9 ≤ m.size a ∧ m.readInt a = i := by
  rcases v with ⟨q⟩ | _ | _ | ⟨x⟩
  all_goals (try cases q) <;> (try cases x)
  all_goals simp [numOf] at hi
  all_goals (subst hi; simp only [OCorr, MCorr, valTag])

/-! ### Uniqueness of the value at an address -/

theorem MStrAt.unique {m : Mem} {a : UInt32} {s s' : String} (h : MStrAt m a s)
    (h' : MStrAt m a s') : s = s' :=
  utf8_inj (h.2.symm.trans h'.2)

theorem MUidAt.unique {m : Mem} {a : UInt32} {ty eid ty' eid' : String} (h : MUidAt m a ty eid)
    (h' : MUidAt m a ty' eid') : ty = ty' ∧ eid = eid' := by
  have l1 : m.uidTl a < 2^32 := UInt32.toNat_lt _
  exact uidKeyBytes_inj (by rw [← h.2.1]; exact l1) (by rw [← h'.2.1]; exact l1)
    (h.2.2.2.symm.trans h'.2.2.2)

theorem OCorr.unique_aux (m : Mem) :
    ∀ n (v : Value), sizeOf v < n → ∀ w a, Canonical v → Canonical w →
      OCorr m v a → OCorr m w a → v = w := by
  intro n
  induction n with
  | zero => intro v h; omega
  | succ n ih =>
  intro v hs w a hcv hcw hv hw
  have ht := hw.tag; rw [hv.tag] at ht
  rcases v with ⟨p⟩ | ⟨⟨vs⟩⟩ | ⟨⟨kvs⟩⟩ | ⟨x⟩ <;>
    rcases w with ⟨q⟩ | ⟨⟨ws⟩⟩ | ⟨⟨kws⟩⟩ | ⟨y⟩
  all_goals (try cases p)
  all_goals (try cases q)
  all_goals (try cases x)
  all_goals (try cases y)
  all_goals (try (first | (simp only [valTag] at ht; done) |
    (simp only [valTag] at ht; exfalso; revert ht; decide) |
    (simp only [OCorr] at hv; done) | (simp only [OCorr] at hw; done)))
  case prim.prim.bool.bool =>
    simp only [OCorr, MCorr] at hv hw; rw [← hv.2.2, ← hw.2.2]
  case prim.prim.int.int =>
    simp only [OCorr, MCorr] at hv hw; rw [← hv.2.2, ← hw.2.2]
  case prim.prim.string.string =>
    simp only [OCorr, MCorr] at hv hw; rw [hv.2.unique hw.2]
  case prim.prim.entityUID.entityUID =>
    rename_i u u'
    simp only [OCorr, MCorr] at hv hw
    obtain ⟨h1, h2⟩ := hv.2.unique hw.2
    have := encName_inj h1
    cases u; cases u'; simp_all
  case ext.ext.ipaddr.ipaddr =>
    simp only [OCorr] at hv hw
    rw [ipBytes_inj (hv.2.2.symm.trans hw.2.2)]
  case ext.ext.decimal.decimal =>
    simp only [OCorr, MCorr] at hv hw; rw [← hv.2.2, ← hw.2.2]
  case ext.ext.datetime.datetime =>
    rename_i d d'
    cases d; cases d'
    simp only [OCorr, MCorr] at hv hw; rw [← hv.2.2, ← hw.2.2]
  case ext.ext.duration.duration =>
    rename_i d d'
    cases d; cases d'
    simp only [OCorr, MCorr] at hv hw; rw [← hv.2.2, ← hw.2.2]
  case set.set =>
    simp only [Canonical] at hcv hcw
    simp only [OCorr] at hv hw
    obtain ⟨_, _, _, _, hallv, hinv⟩ := hv
    obtain ⟨_, _, _, _, hallw, hinw⟩ := hw
    rw [OAllIn_iff] at hallv hallw
    have hcvs := CanonicalList_iff.1 hcv.2
    have hcws := CanonicalList_iff.1 hcw.2
    have hsub1 : vs ⊆ ws := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := hallv x hx
      obtain ⟨y, hy, hye⟩ := OInVals_iff.1 (hinw e he)
      rw [ih x (by have := sizeOf_lt_set hx; omega) y e (hcvs x hx) (hcws y hy) hxe hye]
      exact hy
    have hsub2 : ws ⊆ vs := by
      intro y hy
      obtain ⟨e, he, hye⟩ := hallw y hy
      obtain ⟨x, hx, hxe⟩ := OInVals_iff.1 (hinv e he)
      rw [← ih x (by have := sizeOf_lt_set hx; omega) y e (hcvs x hx) (hcws y hy) hxe hye]
      exact hx
    have hs1 : List.SortedBy id vs := (Set.wf_iff_sorted _).mp hcv.1
    have hs2 : List.SortedBy id ws := (Set.wf_iff_sorted _).mp hcw.1
    rw [List.sortedBy_equiv_implies_eq id hs1 hs2 ⟨hsub1, hsub2⟩]
  case record.record =>
    simp only [Canonical] at hcv hcw
    simp only [OCorr] at hv hw
    obtain ⟨_, _, _, _, hfv⟩ := hv
    obtain ⟨_, _, _, _, hfw⟩ := hw
    obtain ⟨hl1, hf1⟩ := OFields_iff.mp hfv
    obtain ⟨hl2, hf2⟩ := OFields_iff.mp hfw
    have hcvs := CanonicalFields_iff.1 hcv.2
    have hcws := CanonicalFields_iff.1 hcw.2
    congr 2
    apply List.ext_getElem (by omega)
    intro i h1 h2
    obtain ⟨k1, v1⟩ := hf1 i h1
    obtain ⟨k2, v2⟩ := hf2 i h2
    have hm1 : kvs[i] ∈ kvs := List.getElem_mem _
    have hm2 : kws[i] ∈ kws := List.getElem_mem _
    apply Prod.ext
    · exact k1.unique k2
    · exact ih _ (by have := sizeOf_lt_rec hm1; omega) _ _ (hcvs _ hm1) (hcws _ hm2) v1 v2

/-- On canonical values, `OCorr m · a` is functional. -/
theorem OCorr.unique {m : Mem} {v w : Value} {a : UInt32} (hcv : Canonical v) (hcw : Canonical w)
    (hv : OCorr m v a) (hw : OCorr m w a) : v = w :=
  OCorr.unique_aux m (sizeOf v + 1) v (by omega) w a hcv hcw hv hw

/-! ### Loops -/

section Loops
variable (st rq li wk : alloc.vec.Vec Std.U8)

theorem setElem_ofVecs (b : Std.U32) (j : Nat) :
    (Mem.ofVecs st rq li wk).setElem (toU32 b) j =
      readU32 (toBytes (segOf st rq li wk b)) (b.val % 2^30 + 5 + j * 4) := by
  simp only [Mem.setElem, seg_ofVecs, off_toU32]

theorem mod_lt30 (x : Std.U32) : x.val % 2^30 < 2^30 := Nat.mod_lt _ (by decide)

/-- `set_has_loop` from `j` finds an index `j' ≥ j` where the body holds. -/
theorem set_has_loop_spec (hplat : System.Platform.numBits = 64) (e n b : Std.U32) (ob : Std.Usize) (P : Nat → Prop)
    (hob : ob.val = b.val % 2^30)
    (hn : ob.val + 5 + 4 * n.val ≤ (segOf st rq li wk b).length)
    (H : ∀ j, j < n.val → ∀ x : Std.U32, toU32 x = (Mem.ofVecs st rq li wk).setElem (toU32 b) j →
      mem.ref_eq st rq li wk e x ⦃ r => (r = true ↔ P j) ⦄) (j : Std.U32) :
    mem.set_has_loop st rq li wk e n (segOf st rq li wk b) ob j ⦃ r =>
      (r = true ↔ ∃ j', j.val ≤ j' ∧ j' < n.val ∧ P j') ⦄ := by
  rw [mem.set_has_loop.eq_1]
  split
  · have hob' : ob.val < 2^30 := by rw [hob]; exact mod_lt30 b
    step with set_elem_spec hplat _ ob j hob' as ⟨x, hx⟩
    have hx' : toU32 x = (Mem.ofVecs st rq li wk).setElem (toU32 b) j.val := by
      rw [setElem_ofVecs, ← hob]; exact hx (by scalar_tac)
    step with H j.val (by scalar_tac) x hx' as ⟨r, hr⟩
    split
    · simp only [WP.spec_ok, true_iff]
      exact ⟨j.val, Nat.le_refl _, by scalar_tac, hr.mp ‹_›⟩
    · step as ⟨j1, hj1⟩
      apply WP.spec_mono (set_has_loop_spec hplat e n b ob P hob hn H j1)
      intro r' hr'
      rw [hr']
      from_succ_iff
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j' h1 h2; scalar_tac
termination_by n.val - j.val
decreasing_by scalar_decr_tac

theorem toU32_lt_iff (x y : Std.U32) : toU32 x < toU32 y ↔ x.val < y.val := by
  rw [UInt32.lt_iff_toNat_lt, toU32_toNat, toU32_toNat]

/-- `set_eq_loop` from `i` checks the body at every index `i' ≥ i`. -/
theorem set_eq_loop_spec (hplat : System.Platform.numBits = 64) (a b n : Std.U32) (oa : Std.Usize)
    (Q : Nat → Prop) (hoa : oa.val = a.val % 2^30)
    (hn : oa.val + 5 + 4 * n.val ≤ (segOf st rq li wk a).length)
    (hlt : ∀ i, i < n.val → (Mem.ofVecs st rq li wk).setElem (toU32 a) i < toU32 a)
    (H : ∀ i, i < n.val → ∀ x : Std.U32, toU32 x = (Mem.ofVecs st rq li wk).setElem (toU32 a) i →
      mem.set_has st rq li wk x b n ⦃ r => (r = true ↔ Q i) ⦄) (i : Std.U32) :
    mem.set_eq_loop st rq li wk a b n (segOf st rq li wk a) oa i ⦃ r =>
      (r = true ↔ ∀ i', i.val ≤ i' → i' < n.val → Q i') ⦄ := by
  rw [mem.set_eq_loop.eq_1]
  split
  · have hoa' : oa.val < 2^30 := by rw [hoa]; exact mod_lt30 a
    step with set_elem_spec hplat _ oa i hoa' as ⟨x, hx⟩
    have hx' : toU32 x = (Mem.ofVecs st rq li wk).setElem (toU32 a) i.val := by
      rw [setElem_ofVecs, ← hoa]; exact hx (by scalar_tac)
    have hxa : x.val < a.val := by
      rw [← toU32_lt_iff, hx']; exact hlt i.val (by scalar_tac)
    split
    · exfalso; scalar_tac
    step with H i.val (by scalar_tac) x hx' as ⟨r, hr⟩
    split
    · step as ⟨i1, hi1⟩
      apply WP.spec_mono (set_eq_loop_spec hplat a b n oa Q hoa hn hlt H i1)
      intro r' hr'
      rw [hr']
      constructor
      · intro hall i' h1 h2
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h; exact hr.mp ‹_›
        · exact hall i' (by omega) h2
      · intro hall i' h1 h2; exact hall i' (by omega) h2
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      intro hall
      exact ‹¬r = true› (hr.mpr (hall i.val (Nat.le_refl _) (by scalar_tac)))
  · simp only [WP.spec_ok, true_iff]
    intro i' h1 h2; scalar_tac
termination_by n.val - i.val
decreasing_by scalar_decr_tac

theorem recField_ofVecs (b : Std.U32) (j : Nat) :
    (Mem.ofVecs st rq li wk).recField (toU32 b) j =
      (readU32 (toBytes (segOf st rq li wk b)) (b.val % 2^30 + 5 + j * 8),
       readU32 (toBytes (segOf st rq li wk b)) (b.val % 2^30 + 5 + j * 8 + 4)) := by
  simp only [Mem.recField, seg_ofVecs, off_toU32]

/-- `rec_eq_loop` from `i` checks, at every index `i' ≥ i`, that the keys are equal and the
    body holds. -/
theorem rec_eq_loop_spec (hplat : System.Platform.numBits = 64) (a b n : Std.U32)
    (oa ob : Std.Usize) (K1 K2 : Nat → String) (V : Nat → Prop)
    (hoa : oa.val = a.val % 2^30) (hob : ob.val = b.val % 2^30)
    (hna : oa.val + 5 + 8 * n.val ≤ (segOf st rq li wk a).length)
    (hnb : ob.val + 5 + 8 * n.val ≤ (segOf st rq li wk b).length)
    (hlt : ∀ i, i < n.val → ((Mem.ofVecs st rq li wk).recField (toU32 a) i).2 < toU32 a)
    (hk1 : ∀ i, i < n.val →
      MStrAt (Mem.ofVecs st rq li wk) ((Mem.ofVecs st rq li wk).recField (toU32 a) i).1 (K1 i))
    (hk2 : ∀ i, i < n.val →
      MStrAt (Mem.ofVecs st rq li wk) ((Mem.ofVecs st rq li wk).recField (toU32 b) i).1 (K2 i))
    (H : ∀ i, i < n.val → ∀ x y : Std.U32,
      toU32 x = ((Mem.ofVecs st rq li wk).recField (toU32 a) i).2 →
      toU32 y = ((Mem.ofVecs st rq li wk).recField (toU32 b) i).2 →
      mem.ref_eq st rq li wk x y ⦃ r => (r = true ↔ V i) ⦄) (i : Std.U32) :
    mem.rec_eq_loop st rq li wk a n (segOf st rq li wk a) (segOf st rq li wk b) oa ob i ⦃ r =>
      (r = true ↔ ∀ i', i.val ≤ i' → i' < n.val → K1 i' = K2 i' ∧ V i') ⦄ := by
  rw [mem.rec_eq_loop.eq_1]
  split
  · have hoa' : oa.val < 2^30 := by rw [hoa]; exact mod_lt30 a
    have hob' : ob.val < 2^30 := by rw [hob]; exact mod_lt30 b
    step with rec_field_spec hplat _ oa i hoa' as ⟨ka, va, hka⟩
    step with rec_field_spec hplat _ ob i hob' as ⟨kb, vb, hkb⟩
    obtain ⟨hka1, hka2⟩ := hka (by scalar_tac)
    obtain ⟨hkb1, hkb2⟩ := hkb (by scalar_tac)
    have hfa := recField_ofVecs st rq li wk a i.val
    have hfb := recField_ofVecs st rq li wk b i.val
    rw [← hoa] at hfa; rw [← hob] at hfb
    have hva : toU32 va = ((Mem.ofVecs st rq li wk).recField (toU32 a) i.val).2 := by
      rw [hfa, hka2]
    have hvb : toU32 vb = ((Mem.ofVecs st rq li wk).recField (toU32 b) i.val).2 := by
      rw [hfb, hkb2]
    have hkaS : MStrAt (Mem.ofVecs st rq li wk) (toU32 ka) (K1 i.val) := by
      have := hk1 i.val (by scalar_tac); rwa [hfa, ← hka1] at this
    have hkbS : MStrAt (Mem.ofVecs st rq li wk) (toU32 kb) (K2 i.val) := by
      have := hk2 i.val (by scalar_tac); rwa [hfb, ← hkb1] at this
    have hvaa : va.val < a.val := by
      rw [← toU32_lt_iff, hva]; exact hlt i.val (by scalar_tac)
    split
    · exfalso; scalar_tac
    step as ⟨sa', hsa'⟩
    step as ⟨oa', hoa''⟩
    step as ⟨sb', hsb'⟩
    step as ⟨ob', hob''⟩
    subst hsa' hsb'
    step with key_str_eq_corr st rq li wk ka kb oa' ob' _ _ hoa'' hob'' hkaS hkbS as ⟨c, hc⟩
    split
    · step with H i.val (by scalar_tac) va vb hva hvb as ⟨d, hd⟩
      split
      · step as ⟨i1, hi1⟩
        apply WP.spec_mono (rec_eq_loop_spec hplat a b n oa ob K1 K2 V hoa hob hna hnb hlt hk1 hk2
          H i1)
        intro r' hr'
        rw [hr']
        constructor
        · intro hall i' h1 h2
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · subst h; exact ⟨hc.mp ‹_›, hd.mp ‹_›⟩
          · exact hall i' (by omega) h2
        · intro hall i' h1 h2; exact hall i' (by omega) h2
      · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        intro hall
        exact ‹¬d = true› (hd.mpr (hall i.val (Nat.le_refl _) (by scalar_tac)).2)
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      intro hall
      exact ‹¬c = true› (hc.mpr (hall i.val (Nat.le_refl _) (by scalar_tac)).1)
  · simp only [WP.spec_ok, true_iff]
    intro i' h1 h2; scalar_tac
termination_by n.val - i.val
decreasing_by scalar_decr_tac

end Loops

/-! ### Tags -/

theorem toU8_TAG_STR : toU8 mem.TAG_STR = TAG_STR := by simp [mem.TAG_STR]; rfl
theorem toU8_TAG_UID : toU8 mem.TAG_UID = TAG_UID := by simp [mem.TAG_UID]; rfl
theorem toU8_TAG_SET : toU8 mem.TAG_SET = TAG_SET := by simp [mem.TAG_SET]; rfl
theorem toU8_TAG_REC : toU8 mem.TAG_REC = TAG_REC := by simp [mem.TAG_REC]; rfl
theorem toU8_TAG_IP : toU8 mem.TAG_IP = TAG_IP := by simp [mem.TAG_IP]; rfl

theorem toU64_inj {x y : Std.U64} (h : toU64 x = toU64 y) : x = y := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩; simp only [toU64] at h; cases h; rfl

theorem toInt64_inj {x y : UInt64} (h : x.toInt64 = y.toInt64) : x = y := by
  simpa using congrArg Int64.toUInt64 h

theorem ne_of_valTag {v w : Value} (h : valTag v ≠ valTag w) : v ≠ w := by
  intro e; subst e; exact h rfl

theorem valTag_str {v : Value} (h : valTag v = TAG_STR) : ∃ s, v = .prim (.string s) := by
  rcases v with ⟨p⟩ | _ | _ | ⟨x⟩
  · cases p
    case string => exact ⟨_, rfl⟩
    all_goals (simp only [valTag] at h; exact absurd h (by decide))
  · simp only [valTag] at h; exact absurd h (by decide)
  · simp only [valTag] at h; exact absurd h (by decide)
  · cases x <;> (simp only [valTag] at h; exact absurd h (by decide))

theorem valTag_uid {v : Value} (h : valTag v = TAG_UID) : ∃ u, v = .prim (.entityUID u) := by
  rcases v with ⟨p⟩ | _ | _ | ⟨x⟩
  · cases p
    case entityUID => exact ⟨_, rfl⟩
    all_goals (simp only [valTag] at h; exact absurd h (by decide))
  · simp only [valTag] at h; exact absurd h (by decide)
  · simp only [valTag] at h; exact absurd h (by decide)
  · cases x <;> (simp only [valTag] at h; exact absurd h (by decide))

theorem valTag_set {v : Value} (h : valTag v = TAG_SET) : ∃ ws, v = .set (.mk ws) := by
  rcases v with ⟨p⟩ | ⟨⟨ws⟩⟩ | _ | ⟨x⟩
  · cases p <;> (simp only [valTag] at h; exact absurd h (by decide))
  · exact ⟨_, rfl⟩
  · simp only [valTag] at h; exact absurd h (by decide)
  · cases x <;> (simp only [valTag] at h; exact absurd h (by decide))

theorem valTag_rec {v : Value} (h : valTag v = TAG_REC) : ∃ kvs, v = .record (.mk kvs) := by
  rcases v with ⟨p⟩ | _ | ⟨⟨kvs⟩⟩ | ⟨x⟩
  · cases p <;> (simp only [valTag] at h; exact absurd h (by decide))
  · simp only [valTag] at h; exact absurd h (by decide)
  · exact ⟨_, rfl⟩
  · cases x <;> (simp only [valTag] at h; exact absurd h (by decide))

theorem valTag_ip {v : Value} (h : valTag v = TAG_IP) : ∃ ip, v = .ext (.ipaddr ip) := by
  rcases v with ⟨p⟩ | _ | _ | ⟨x⟩
  · cases p <;> (simp only [valTag] at h; exact absurd h (by decide))
  · simp only [valTag] at h; exact absurd h (by decide)
  · simp only [valTag] at h; exact absurd h (by decide)
  · cases x
    case ipaddr ip => exact ⟨ip, rfl⟩
    all_goals (simp only [valTag] at h; exact absurd h (by decide))

/-! ### Equality -/

/-- `ref_eq` from `a` decides equality with the value `x` against every canonical value held
    anywhere. -/
def RefEqOk (st rq li wk : alloc.vec.Vec Std.U8) (x : Value) (a : Std.U32) : Prop :=
  ∀ w (b : Std.U32), Canonical w → OCorr (Mem.ofVecs st rq li wk) w (toU32 b) →
    mem.ref_eq st rq li wk a b ⦃ r => (r = true ↔ x = w) ⦄

section RefEq
variable (st rq li wk : alloc.vec.Vec Std.U8)

/-- `set_has` decides the membership of the value held at `e` in the set at `b`. -/
theorem set_has_spec (hplat : System.Platform.numBits = 64) {x : Value} {e b n : Std.U32}
    {ws : List Value} (hcx : Canonical x) (hx : OCorr (Mem.ofVecs st rq li wk) x (toU32 e))
    (hxok : RefEqOk st rq li wk x e)
    (hw : OCorr (Mem.ofVecs st rq li wk) (.set (.mk ws)) (toU32 b)) (hcw : CanonicalList ws)
    (hn : n.val = ws.length) :
    mem.set_has st rq li wk e b n ⦃ r => (r = true ↔ x ∈ ws) ⦄ := by
  have hcw' := CanonicalList_iff.mp hcw
  have hw' := hw
  simp only [OCorr] at hw'
  obtain ⟨-, hbd, hc, -, hall, hin⟩ := hw'
  rw [mem.set_has.eq_1]
  step as ⟨sb, hsb⟩
  step as ⟨ob, hob⟩
  subst hsb
  let P : Nat → Prop := fun j =>
    ∃ y ∈ ws, OCorr (Mem.ofVecs st rq li wk) y ((Mem.ofVecs st rq li wk).setElem (toU32 b) j) ∧
      x = y
  have hbd' := hbd
  rw [size_ofVecs, off_toU32] at hbd'
  have H : ∀ j, j < n.val → ∀ x' : Std.U32,
      toU32 x' = (Mem.ofVecs st rq li wk).setElem (toU32 b) j →
      mem.ref_eq st rq li wk e x' ⦃ r => (r = true ↔ P j) ⦄ := by
    intro j hj x' hx'
    have hmem : (Mem.ofVecs st rq li wk).setElem (toU32 b) j ∈
        (Mem.ofVecs st rq li wk).setElems (toU32 b) := mem_setElems.mpr ⟨j, by omega, rfl⟩
    obtain ⟨y, hy, hyv⟩ := OInVals_iff.mp (hin _ hmem)
    rw [← hx'] at hyv
    apply WP.spec_mono (hxok y x' (hcw' y hy) hyv)
    intro r hr
    rw [hr]
    constructor
    · intro hxy; exact ⟨y, hy, hx' ▸ hyv, hxy⟩
    · rintro ⟨y', hy', hy'v, rfl⟩
      exact OCorr.unique (hcw' _ hy') (hcw' _ hy) hy'v (hx' ▸ hyv)
  apply WP.spec_mono (set_has_loop_spec st rq li wk hplat e n b ob P hob
    (by rw [hob, hn, ← hc]; exact hbd') H 0#u32)
  intro r hr
  rw [hr]
  constructor
  · rintro ⟨j, -, -, y, hy, -, rfl⟩; exact hy
  · intro hxw
    obtain ⟨e', he', hxe'⟩ := OAllIn_iff.mp hall x hxw
    obtain ⟨j, hj, rfl⟩ := mem_setElems.mp he'
    exact ⟨j, by simp, by omega, x, hxw, hxe', rfl⟩

/-- Two well-formed sets of the same size, the first included in the second, are equal. -/
theorem set_eq_of_subset {vs ws : List Value} (h₁ : (Set.mk vs).WellFormed)
    (h₂ : (Set.mk ws).WellFormed) (hl : vs.length = ws.length) :
    (∀ x ∈ vs, x ∈ ws) ↔ vs = ws := by
  constructor
  · intro hs
    have hs1 : List.SortedBy id vs := (Set.wf_iff_sorted _).mp h₁
    have hs2 : List.SortedBy id ws := (Set.wf_iff_sorted _).mp h₂
    have hs' := Cedarx.Packed.subset_of_nodup_length (nodup_of_sortedBy hs1) hs (by omega)
    exact List.sortedBy_equiv_implies_eq id hs1 hs2 ⟨fun x hx => hs x hx, fun x hx => hs' x hx⟩
  · rintro rfl; exact fun _ hx => hx

theorem ref_eq_ok_aux (hplat : System.Platform.numBits = 64) :
    ∀ n (v : Value), sizeOf v < n → Canonical v → ∀ a : Std.U32,
      OCorr (Mem.ofVecs st rq li wk) v (toU32 a) → RefEqOk st rq li wk v a := by
  intro n
  induction n with
  | zero => intro v h; omega
  | succ n ih =>
  intro v hs hcv a hv w b hcw hw
  rw [mem.ref_eq.eq_1]
  by_cases hab : a = b
  · rw [ite_eq_left hab]
    subst hab
    simp only [WP.spec_ok, true_iff]
    exact OCorr.unique hcv hcw hv hw
  rw [ite_eq_right hab]
  step as ⟨sa, hsa⟩
  step as ⟨sb, hsb⟩
  step as ⟨oa, hoa⟩
  step as ⟨ob, hob⟩
  subst hsa hsb
  step as ⟨t, ht, _⟩
  step as ⟨t', ht', _⟩
  have htv : toU8 t = valTag v := by
    rw [ht, hoa, ← tag_ofVecs]; exact hv.tag
  have htw : toU8 t' = valTag w := by
    rw [ht', hob, ← tag_ofVecs]; exact hw.tag
  by_cases hne : (t != t') = true
  · rw [ite_eq_left hne]
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    apply ne_of_valTag
    rw [← htv, ← htw]
    intro e; apply (bne_iff_ne.mp hne); exact toU8_inj e
  rw [ite_eq_right hne]
  have htt : t = t' := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne; exact hne
  subst htt
  have hvw : valTag v = valTag w := htv.symm.trans htw
  have hoa' : oa.val < 2^30 := by rw [hoa]; exact mod_lt30 a
  have hob' : ob.val < 2^30 := by rw [hob]; exact mod_lt30 b
  simp only [is_num_eq, bind_ok]

  -- the numbers: the same `Int64` (one case for the four tags)
  by_cases hnum : isNum (valTag v) = true
  · have hb : ¬ t = mem.TAG_BOOL := by
      intro e; rw [e, toU8_TAG_BOOL] at htv; rw [← htv] at hnum; exact absurd hnum (by decide)
    rw [ite_eq_right hb, htv, ite_eq_left hnum]
    obtain ⟨i1, hi1⟩ := Option.isSome_iff_exists.mp (isNum_valTag.mp hnum)
    obtain ⟨i2, hi2⟩ := Option.isSome_iff_exists.mp (isNum_valTag.mp (hvw ▸ hnum))
    obtain ⟨hsz1, hrd1⟩ := hv.mcorr.num hi1
    obtain ⟨hsz2, hrd2⟩ := hw.mcorr.num hi2
    simp only [Mem.readInt, seg_ofVecs, off_toU32, size_ofVecs, readI64] at hsz1 hrd1 hsz2 hrd2
    step as ⟨p1, hp1⟩
    step as ⟨r1, hr1, _⟩
    step as ⟨p2, hp2⟩
    step as ⟨r2, hr2, _⟩
    have e1 := hr1 (by omega)
    have e2 := hr2 (by omega)
    rw [hp1, hoa] at e1
    rw [hp2, hob] at e2
    simp only [decide_eq_true_eq]
    rw [← beq_iff_eq (a := v), numOf_beq hvw hi1 hi2, beq_iff_eq, ← hrd1, ← hrd2, ← e1, ← e2]
    constructor
    · rintro rfl; rfl
    · intro h; exact toU64_inj (toInt64_inj h)
  have hnum' : isNum (toU8 t) = false := by rw [htv]; simpa using hnum
  rw [hnum']
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases v with ⟨⟨b1⟩ | ⟨i1⟩ | ⟨s1⟩ | ⟨u1⟩⟩ | ⟨⟨vs⟩⟩ | ⟨⟨kvs⟩⟩ | ⟨x⟩
  · -- booleans
    obtain ⟨b2, rfl⟩ := valTag_bool hvw.symm
    have htb : t = mem.TAG_BOOL := toU8_inj (htv.trans toU8_TAG_BOOL.symm)
    subst htb
    simp only [↓reduceIte]
    step as ⟨c1, hc1⟩
    step as ⟨c2, hc2⟩
    simp only [OCorr, MCorr, Mem.readBool, seg_ofVecs, off_toU32] at hv hw
    simp only [decide_eq_true_eq, Value.prim.injEq, Prim.bool.injEq]
    rw [hc1, hc2, hoa, hob, hv.2.2, hw.2.2]
  · simp [valTag] at hnum
  · -- strings
    obtain ⟨s2, rfl⟩ := valTag_str hvw.symm
    have hts : t = mem.TAG_STR := toU8_inj (htv.trans toU8_TAG_STR.symm)
    subst hts
    rw [ite_eq_right (by simp [mem.TAG_STR, mem.TAG_BOOL]), ite_eq_left rfl]
    exact str_eq_mcorr st rq li wk a b oa ob s1 s2 hoa hob hv.mcorr hw.mcorr
  · -- entity UIDs
    obtain ⟨u2, rfl⟩ := valTag_uid hvw.symm
    have htu : t = mem.TAG_UID := toU8_inj (htv.trans toU8_TAG_UID.symm)
    subst htu
    rw [ite_eq_right (by simp [mem.TAG_UID, mem.TAG_BOOL]), ite_eq_right (by simp [mem.TAG_UID, mem.TAG_STR]), ite_eq_left rfl]
    exact uid_eq_mcorr hplat st rq li wk a b oa ob u1 u2 hoa hob hv.mcorr hw.mcorr
  · -- sets: same count, and every element of the first is in the second
    obtain ⟨ws, rfl⟩ := valTag_set hvw.symm
    have htS : t = mem.TAG_SET := toU8_inj (htv.trans toU8_TAG_SET.symm)
    subst htS
    rw [ite_eq_right (by simp [mem.TAG_SET, mem.TAG_BOOL]), ite_eq_right (by simp [mem.TAG_SET, mem.TAG_STR]), ite_eq_right (by simp [mem.TAG_SET, mem.TAG_UID]),
      ite_eq_right (by simp [mem.TAG_SET, mem.TAG_IP]), ite_eq_left rfl]
    have hv' := hv
    have hw' := hw
    simp only [OCorr] at hv' hw'
    obtain ⟨-, hbv, hcv', hltv, hallv, hinv⟩ := hv'
    obtain ⟨-, hbw, hcw', -, -, -⟩ := hw'
    simp only [Canonical] at hcv hcw
    have hcvs := CanonicalList_iff.mp hcv.2
    rw [size_ofVecs, off_toU32] at hbv hbw
    have hca : (Mem.ofVecs st rq li wk).count (toU32 a) =
        (readU32 (toBytes (segOf st rq li wk a)) (a.val % 2^30 + 1)).toNat := by
      simp only [Mem.count, seg_ofVecs, off_toU32]
    have hcb : (Mem.ofVecs st rq li wk).count (toU32 b) =
        (readU32 (toBytes (segOf st rq li wk b)) (b.val % 2^30 + 1)).toNat := by
      simp only [Mem.count, seg_ofVecs, off_toU32]
    step as ⟨n1, hn1⟩
    step as ⟨n2, hn2⟩
    have e1 : n1.val = vs.length := by
      rw [← hcv', hca, ← hoa, ← hn1 (by omega), toU32_toNat]
    have e2 : n2.val = ws.length := by
      rw [← hcw', hcb, ← hob, ← hn2 (by omega), toU32_toNat]
    split
    · rename_i hnn
      have hl : vs.length = ws.length := by rw [← e1, ← e2, hnn]
      rw [mem.set_eq.eq_1]
      step as ⟨sa2, hsa2⟩
      step as ⟨oa2, hoa2⟩
      subst hsa2
      let Q : Nat → Prop := fun i => ∃ x ∈ vs,
        OCorr (Mem.ofVecs st rq li wk) x ((Mem.ofVecs st rq li wk).setElem (toU32 a) i) ∧ x ∈ ws
      have H : ∀ i, i < n1.val → ∀ x' : Std.U32,
          toU32 x' = (Mem.ofVecs st rq li wk).setElem (toU32 a) i →
          mem.set_has st rq li wk x' b n1 ⦃ r => (r = true ↔ Q i) ⦄ := by
        intro i hi x' hx'
        have hmem : (Mem.ofVecs st rq li wk).setElem (toU32 a) i ∈
            (Mem.ofVecs st rq li wk).setElems (toU32 a) := mem_setElems.mpr ⟨i, by omega, rfl⟩
        obtain ⟨x, hx, hxv⟩ := OInVals_iff.mp (hinv _ hmem)
        rw [← hx'] at hxv
        have hcx := hcvs x hx
        apply WP.spec_mono (set_has_spec st rq li wk hplat hcx hxv
          (ih x (by have := sizeOf_lt_set hx; omega) hcx x' hxv) hw hcw.2 (by omega))
        intro r hr
        rw [hr]
        constructor
        · intro h; exact ⟨x, hx, hx' ▸ hxv, h⟩
        · rintro ⟨x2, hx2, hx2v, hx2w⟩
          rw [OCorr.unique hcx (hcvs x2 hx2) hxv (hx' ▸ hx2v)]; exact hx2w
      have hlt : ∀ i, i < n1.val →
          (Mem.ofVecs st rq li wk).setElem (toU32 a) i < toU32 a := fun i hi =>
        hltv _ (mem_setElems.mpr ⟨i, by omega, rfl⟩)
      apply WP.spec_mono (set_eq_loop_spec st rq li wk hplat a b n1 oa2 Q hoa2
        (by rw [hoa2, e1, ← hcv']; exact hbv) hlt H 0#u32)
      intro r hr
      rw [hr]
      rw [show (Value.set (Set.mk vs) = Value.set (Set.mk ws)) ↔ vs = ws by simp,
        ← set_eq_of_subset hcv.1 hcw.1 hl]
      constructor
      · intro hall x hx
        obtain ⟨e, he, hxe⟩ := OAllIn_iff.mp hallv x hx
        obtain ⟨i, hi, rfl⟩ := mem_setElems.mp he
        obtain ⟨x', hx', hx'v, hx'w⟩ := hall i (Nat.zero_le _) (by omega)
        rw [OCorr.unique (hcvs x hx) (hcvs x' hx') hxe hx'v]; exact hx'w
      · intro hall i _ hi
        obtain ⟨x, hx, hxv⟩ := OInVals_iff.mp (hinv _ (mem_setElems.mpr ⟨i, by omega, rfl⟩))
        exact ⟨x, hx, hxv, hall x hx⟩
    · rename_i hnn
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      intro h
      simp only [Value.set.injEq, Set.mk.injEq] at h
      subst h
      exact hnn ((UScalar.eq_equiv _ _).mpr (by omega))
  · -- records: same count, and the fields are equal index by index
    obtain ⟨kws, rfl⟩ := valTag_rec hvw.symm
    have htR : t = mem.TAG_REC := toU8_inj (htv.trans toU8_TAG_REC.symm)
    subst htR
    rw [ite_eq_right (by simp [mem.TAG_REC, mem.TAG_BOOL]), ite_eq_right (by simp [mem.TAG_REC, mem.TAG_STR]), ite_eq_right (by simp [mem.TAG_REC, mem.TAG_UID]),
      ite_eq_right (by simp [mem.TAG_REC, mem.TAG_IP]), ite_eq_right (by simp [mem.TAG_REC, mem.TAG_SET]),
      ite_eq_left rfl]
    have hv' := hv
    have hw' := hw
    simp only [OCorr] at hv' hw'
    obtain ⟨-, hbv, hcv', hltv, hfv⟩ := hv'
    obtain ⟨-, hbw, hcw', -, hfw⟩ := hw'
    obtain ⟨_, hf1⟩ := OFields_iff.mp hfv
    obtain ⟨_, hf2⟩ := OFields_iff.mp hfw
    simp only [Canonical] at hcv hcw
    have hcvs := CanonicalFields_iff.mp hcv.2
    have hcws := CanonicalFields_iff.mp hcw.2
    rw [size_ofVecs, off_toU32] at hbv hbw
    have hca : (Mem.ofVecs st rq li wk).count (toU32 a) =
        (readU32 (toBytes (segOf st rq li wk a)) (a.val % 2^30 + 1)).toNat := by
      simp only [Mem.count, seg_ofVecs, off_toU32]
    have hcb : (Mem.ofVecs st rq li wk).count (toU32 b) =
        (readU32 (toBytes (segOf st rq li wk b)) (b.val % 2^30 + 1)).toNat := by
      simp only [Mem.count, seg_ofVecs, off_toU32]
    step as ⟨n1, hn1⟩
    step as ⟨n2, hn2⟩
    have e1 : n1.val = kvs.length := by
      rw [← hcv', hca, ← hoa, ← hn1 (by omega), toU32_toNat]
    have e2 : n2.val = kws.length := by
      rw [← hcw', hcb, ← hob, ← hn2 (by omega), toU32_toNat]
    split
    · rename_i hnn
      have hl : kvs.length = kws.length := by rw [← e1, ← e2, hnn]
      rw [mem.rec_eq.eq_1]
      step as ⟨sa2, hsa2⟩
      step as ⟨sb2, hsb2⟩
      step as ⟨oa2, hoa2⟩
      step as ⟨ob2, hob2⟩
      subst hsa2 hsb2
      have hfa : ∀ i (hi : i < kvs.length),
          MStrAt (Mem.ofVecs st rq li wk) ((Mem.ofVecs st rq li wk).recField (toU32 a) i).1
            kvs[i].1 ∧
          OCorr (Mem.ofVecs st rq li wk) kvs[i].2
            ((Mem.ofVecs st rq li wk).recField (toU32 a) i).2 := by
        intro i hi
        have := hf1 i hi
        rwa [getElem_recFields] at this
      have hfb : ∀ i (hi : i < kws.length),
          MStrAt (Mem.ofVecs st rq li wk) ((Mem.ofVecs st rq li wk).recField (toU32 b) i).1
            kws[i].1 ∧
          OCorr (Mem.ofVecs st rq li wk) kws[i].2
            ((Mem.ofVecs st rq li wk).recField (toU32 b) i).2 := by
        intro i hi
        have := hf2 i hi
        rwa [getElem_recFields] at this
      have hlt : ∀ i, i < n1.val →
          ((Mem.ofVecs st rq li wk).recField (toU32 a) i).2 < toU32 a := by
        intro i hi
        apply hltv
        rw [← getElem_recFields _ _ _ (by rw [length_recFields]; omega)]
        exact List.getElem_mem _
      have H : ∀ i, i < n1.val → ∀ x y : Std.U32,
          toU32 x = ((Mem.ofVecs st rq li wk).recField (toU32 a) i).2 →
          toU32 y = ((Mem.ofVecs st rq li wk).recField (toU32 b) i).2 →
          mem.ref_eq st rq li wk x y ⦃ r => (r = true ↔ kvs[i]!.2 = kws[i]!.2) ⦄ := by
        intro i hi x y hx hy
        have hi1 : i < kvs.length := by omega
        have hi2 : i < kws.length := by omega
        rw [getElem!_pos kvs i hi1, getElem!_pos kws i hi2]
        have hm1 : kvs[i] ∈ kvs := List.getElem_mem _
        have hm2 : kws[i] ∈ kws := List.getElem_mem _
        have hxv := (hfa i hi1).2
        have hyv := (hfb i hi2).2
        rw [← hx] at hxv
        rw [← hy] at hyv
        exact ih _ (by have := sizeOf_lt_rec hm1; omega) (hcvs _ hm1) x hxv _ y (hcws _ hm2) hyv
      apply WP.spec_mono (rec_eq_loop_spec st rq li wk hplat a b n1 oa2 ob2
        (fun i => kvs[i]!.1) (fun i => kws[i]!.1) (fun i => kvs[i]!.2 = kws[i]!.2) hoa2 hob2
        (by rw [hoa2, e1, ← hcv']; exact hbv) (by rw [hob2, e1, hl, ← hcw']; exact hbw) hlt
        (fun i hi => by
          rw [getElem!_pos kvs i (by omega)]; exact (hfa i (by omega)).1)
        (fun i hi => by
          rw [getElem!_pos kws i (by omega)]; exact (hfb i (by omega)).1)
        H 0#u32)
      intro r hr
      rw [hr]
      constructor
      · intro hall
        congr 2
        apply List.ext_getElem hl
        intro i h1 h2
        obtain ⟨hk, hv⟩ := hall i (Nat.zero_le _) (by omega)
        rw [getElem!_pos kvs i h1, getElem!_pos kws i h2] at hk hv
        exact Prod.ext hk hv
      · intro h
        simp only [Value.record.injEq, Map.mk.injEq] at h
        subst h
        intro i _ _
        exact ⟨rfl, rfl⟩
    · rename_i hnn
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      intro h
      simp only [Value.record.injEq, Map.mk.injEq] at h
      subst h
      exact hnn ((UScalar.eq_equiv _ _).mpr (by omega))
  · -- extension values: only IP addresses are held
    rcases x with _ | ip1 | _ | _
    case decimal | datetime | duration => simp [valTag] at hnum
    obtain ⟨ip2, rfl⟩ := valTag_ip hvw.symm
    have htp : t = mem.TAG_IP := toU8_inj (htv.trans toU8_TAG_IP.symm)
    subst htp
    rw [ite_eq_right (by simp [mem.TAG_IP, mem.TAG_BOOL]), ite_eq_right (by simp [mem.TAG_IP, mem.TAG_STR]), ite_eq_right (by simp [mem.TAG_IP, mem.TAG_UID]),
      ite_eq_left rfl]
    step as ⟨p1, hp1⟩
    step as ⟨p2, hp2⟩
    apply WP.spec_mono (bytes_eq_spec _ p1 _ p2 18#usize)
    intro r hr
    rw [hr]
    simp only [OCorr, seg_ofVecs, off_toU32, size_ofVecs, bytesAt_toBytes] at hv hw
    have hp1' : p1.val = a.val % 2^30 + 1 := by rw [hp1, hoa]
    have hp2' : p2.val = b.val % 2^30 + 1 := by rw [hp2, hob]
    have h18 : (18#usize : Std.Usize).val = 18 := rfl
    rw [h18, hp1', hp2']
    constructor
    · rintro ⟨-, -, he⟩
      have := ipBytes_inj (hv.2.2.symm.trans (he ▸ hw.2.2))
      rw [this]
    · intro h
      simp only [Value.ext.injEq, Ext.ipaddr.injEq] at h
      subst h
      exact ⟨by omega, by omega, map_toU8_inj (hv.2.2.trans hw.2.2.symm)⟩

/-- `ref_eq` decides the equality of two canonical values. -/
theorem ref_eq_corr (hplat : System.Platform.numBits = 64) {v w : Value} {a b : Std.U32}
    (hcv : Canonical v) (hcw : Canonical w)
    (hv : OCorr (Mem.ofVecs st rq li wk) v (toU32 a))
    (hw : OCorr (Mem.ofVecs st rq li wk) w (toU32 b)) :
    mem.ref_eq st rq li wk a b ⦃ r => (r = true ↔ v = w) ⦄ :=
  ref_eq_ok_aux st rq li wk hplat (sizeOf v + 1) v (by omega) hcv a hv w b hcw hw

/-- `ref_eq_fast` decides the equality of two canonical values: `ref_eq`, with the strings
    and the UIDs compared in place. -/
theorem ref_eq_fast_corr (hplat : System.Platform.numBits = 64) {v w : Value} {a b : Std.U32}
    (hcv : Canonical v) (hcw : Canonical w)
    (hv : OCorr (Mem.ofVecs st rq li wk) v (toU32 a))
    (hw : OCorr (Mem.ofVecs st rq li wk) w (toU32 b)) :
    mem.ref_eq_fast st rq li wk a b ⦃ r => (r = true ↔ v = w) ⦄ := by
  unfold mem.ref_eq_fast
  by_cases hab : a = b
  · rw [ite_eq_left hab]
    subst hab
    simp only [WP.spec_ok, true_iff]
    exact OCorr.unique hcv hcw hv hw
  rw [ite_eq_right hab]
  step as ⟨sa, hsa⟩
  step as ⟨sb, hsb⟩
  step as ⟨oa, hoa⟩
  step as ⟨ob, hob⟩
  subst hsa hsb
  step as ⟨t, ht, _⟩
  step as ⟨t', ht', _⟩
  have htv : toU8 t = valTag v := by
    rw [ht, hoa, ← tag_ofVecs]; exact hv.tag
  have htw : toU8 t' = valTag w := by
    rw [ht', hob, ← tag_ofVecs]; exact hw.tag
  by_cases hne : (t != t') = true
  · rw [ite_eq_left hne]
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    apply ne_of_valTag
    rw [← htv, ← htw]
    intro e; apply (bne_iff_ne.mp hne); exact toU8_inj e
  rw [ite_eq_right hne]
  have htt : t = t' := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne; exact hne
  subst htt
  have hvw : valTag v = valTag w := htv.symm.trans htw
  by_cases hs : t = mem.TAG_STR
  · rw [ite_eq_left hs]
    subst hs
    have hvS : valTag v = TAG_STR := htv.symm.trans toU8_TAG_STR
    obtain ⟨s1, rfl⟩ := valTag_str hvS
    obtain ⟨s2, rfl⟩ := valTag_str (hvw.symm.trans hvS)
    exact str_eq_mcorr st rq li wk a b oa ob s1 s2 hoa hob hv.mcorr hw.mcorr
  rw [ite_eq_right hs]
  by_cases hu : t = mem.TAG_UID
  · rw [ite_eq_left hu]
    subst hu
    have hvU : valTag v = TAG_UID := htv.symm.trans toU8_TAG_UID
    obtain ⟨u1, rfl⟩ := valTag_uid hvU
    obtain ⟨u2, rfl⟩ := valTag_uid (hvw.symm.trans hvU)
    exact uid_eq_mcorr hplat st rq li wk a b oa ob u1 u2 hoa hob hv.mcorr hw.mcorr
  rw [ite_eq_right hu]
  exact ref_eq_corr st rq li wk hplat hcv hcw hv hw

/-- `set_mem e s` decides the membership of the value held at `e` in the set held at `s`. -/
theorem set_mem_corr (hplat : System.Platform.numBits = 64) {x : Value} {sv : Cedar.Data.Set Value}
    {e s : Std.U32} (hcx : Canonical x) (hcs : Canonical (.set sv))
    (hx : OCorr (Mem.ofVecs st rq li wk) x (toU32 e))
    (hs : OCorr (Mem.ofVecs st rq li wk) (.set sv) (toU32 s)) :
    mem.set_mem st rq li wk e s ⦃ r => (r = true ↔ x ∈ sv) ⦄ := by
  rcases sv with ⟨ws⟩
  have hs' := hs
  simp only [OCorr] at hs'
  obtain ⟨-, hb, hc, -, -, -⟩ := hs'
  rw [size_ofVecs, off_toU32] at hb
  simp only [Canonical] at hcs
  unfold mem.set_mem
  step as ⟨sg, hsg⟩
  step as ⟨o, ho⟩
  subst hsg
  step as ⟨n, hn⟩
  have e1 : n.val = ws.length := by
    rw [← hc, ← toU32_toNat, hn (by omega), ho]
    simp only [Mem.count, seg_ofVecs, off_toU32]
  apply WP.spec_mono (set_has_spec st rq li wk hplat hcx hx
    (ref_eq_ok_aux st rq li wk hplat (sizeOf x + 1) x (by omega) hcx e hx) hs hcs.2 e1)
  intro r hr
  rw [hr, ← Set.mem_set_iff_mem_mk]

end RefEq

/-! ### Cells -/

/-- `CellR` with `OCorr` for the values held by address. -/
def CellO (m : Mem) : Value → prog.Cell → Prop
  | .prim (.bool b), c => CellR m (.prim (.bool b)) c
  | .prim (.int i), c => CellR m (.prim (.int i)) c
  | .ext (.decimal d), c => CellR m (.ext (.decimal d)) c
  | .ext (.datetime d), c => CellR m (.ext (.datetime d)) c
  | .ext (.duration d), c => CellR m (.ext (.duration d)) c
  | v, c => c.pay.val < 2^32 ∧ toU8 c.tag = valTag v ∧ OCorr m v c.pay.val.toUInt32

theorem CellO.cellR {m : Mem} {v : Value} {c : prog.Cell} (h : CellO m v c) : CellR m v c := by
  rcases v with ⟨⟨b⟩ | ⟨i⟩ | _ | _⟩ | _ | _ | ⟨_ | _ | _ | _⟩
  all_goals (try exact h)
  all_goals (simp only [CellO] at h; simp only [CellR]; exact ⟨h.1, h.2.1, h.2.2.mcorr⟩)

/-- A number cell is a `CellO`. -/
theorem cellO_of_num {m : Mem} {v : Value} {c : prog.Cell} {i : Int64} (hi : numOf v = some i)
    (h : CellR m v c) : CellO m v c := by
  rcases v with ⟨q⟩ | _ | _ | ⟨x⟩
  all_goals (try cases q) <;> (try cases x)
  all_goals simp [numOf] at hi
  all_goals exact h

theorem CellO.tag {m : Mem} {v : Value} {c : prog.Cell} (h : CellO m v c) :
    toU8 c.tag = valTag v := by
  rcases v with ⟨⟨b⟩ | ⟨i⟩ | _ | _⟩ | _ | _ | ⟨_ | _ | _ | _⟩
  · simp only [CellO, CellR] at h
    apply UInt8.toNat_inj.mp; rw [toU8_toNat, h.1]; rfl
  · simp only [CellO, CellR] at h
    apply UInt8.toNat_inj.mp; rw [toU8_toNat, h.1]; rfl
  all_goals (try (simp only [CellO] at h; exact h.2.1))
  all_goals (simp only [CellO, CellR] at h
             apply UInt8.toNat_inj.mp; rw [toU8_toNat, h.1]; rfl)

/-- A cell holding a value other than a boolean or a number, by address. -/
theorem CellO.ref {m : Mem} {v : Value} {c : prog.Cell} (h : CellO m v c)
    (hb : valTag v ≠ TAG_BOOL) (hi : isNum (valTag v) = false) :
    c.pay.val < 2^32 ∧ OCorr m v c.pay.val.toUInt32 := by
  rcases v with ⟨⟨b⟩ | ⟨i⟩ | _ | _⟩ | _ | _ | ⟨_ | _ | _ | _⟩
  · exact absurd rfl hb
  all_goals (try (simp [valTag] at hi; done))
  all_goals (simp only [CellO] at h; exact ⟨h.1, h.2.2⟩)

theorem toU32_addr {c : prog.Cell} (h : c.pay.val < 2^32) :
    toU32 (UScalar.cast .U32 c.pay) = c.pay.val.toUInt32 := by
  rw [← toU32_eq_toUInt32]
  congr 1
  have : (UScalar.cast UScalarTy.U32 c.pay).val = c.pay.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
  rw [this]

section Cells
variable (st rq li wk : alloc.vec.Vec Std.U8)

/-- `cell_eq` decides the equality of the values two cells hold. -/
theorem cell_eq_corr (hplat : System.Platform.numBits = 64) {v w : Value} {c1 c2 : prog.Cell}
    (hcv : Canonical v) (hcw : Canonical w)
    (h1 : CellO (Mem.ofVecs st rq li wk) v c1) (h2 : CellO (Mem.ofVecs st rq li wk) w c2) :
    exec.cell_eq st rq li wk c1 c2 ⦃ r => (r = true ↔ v = w) ⦄ := by
  have ht1 := h1.tag
  have ht2 := h2.tag
  unfold exec.cell_eq
  split
  · rename_i hne
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    apply ne_of_valTag
    rw [← ht1, ← ht2]
    intro e; exact (bne_iff_ne.mp hne) (toU8_inj e)
  rename_i heq
  have htt : c1.tag = c2.tag := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq; exact heq
  have hvw : valTag v = valTag w := ht1.symm.trans (htt ▸ ht2)
  split
  · rename_i hb
    have hvb : valTag v = TAG_BOOL := by rw [← ht1, hb, toU8_TAG_BOOL]
    obtain ⟨b1, rfl⟩ := valTag_bool hvb
    obtain ⟨b2, rfl⟩ := valTag_bool (hvw ▸ hvb)
    simp only [CellO, CellR] at h1 h2
    simp only [WP.spec_ok, decide_eq_true_eq, Value.prim.injEq, Prim.bool.injEq]
    have e1 : (c1.pay != 0#u64) = b1 := by
      cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 <;>
        simp [bne, UScalar.eq_equiv, h1.2]
    have e2 : (c2.pay != 0#u64) = b2 := by
      cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 <;>
        simp [bne, UScalar.eq_equiv, h2.2]
    rw [e1, e2]
  rename_i hnb
  simp only [is_num_eq, bind_ok]
  have hvb : valTag v ≠ TAG_BOOL := by
    intro e; apply hnb; apply toU8_inj; rw [ht1, e, toU8_TAG_BOOL]
  split
  · rename_i hn
    rw [ht1] at hn
    obtain ⟨i1, hi1⟩ := Option.isSome_iff_exists.mp (isNum_valTag.mp hn)
    obtain ⟨i2, hi2⟩ := Option.isSome_iff_exists.mp (isNum_valTag.mp (hvw ▸ hn))
    obtain ⟨-, e1⟩ := h1.cellR.num hi1
    obtain ⟨-, e2⟩ := h2.cellR.num hi2
    simp only [WP.spec_ok, decide_eq_true_eq]
    rw [← beq_iff_eq (a := v), numOf_beq hvw hi1 hi2, beq_iff_eq]
    constructor
    · intro h
      have := congrArg toU64 h
      rw [e1, e2] at this
      simpa using congrArg UInt64.toInt64 this
    · rintro rfl
      exact toU64_inj (e1.trans e2.symm)
  · rename_i hni
    have hvi : isNum (valTag v) = false := by rw [← ht1]; simpa using hni
    obtain ⟨hp1, hv⟩ := h1.ref hvb hvi
    obtain ⟨hp2, hw⟩ := h2.ref (hvw ▸ hvb) (hvw ▸ hvi)
    simp only [exec.addr_of, bind_ok]
    rw [← toU32_addr hp1] at hv
    rw [← toU32_addr hp2] at hw
    exact ref_eq_fast_corr st rq li wk hplat hcv hcw hv hw

/-- `cell_eq_ref c a` decides the equality of the value the cell `c` holds and the value held
    at `a`. -/
theorem cell_eq_ref_corr (hplat : System.Platform.numBits = 64) {v w : Value} {c : prog.Cell}
    {a : Std.U32} (hcv : Canonical v) (hcw : Canonical w)
    (h1 : CellO (Mem.ofVecs st rq li wk) v c) (h2 : OCorr (Mem.ofVecs st rq li wk) w (toU32 a)) :
    exec.cell_eq_ref st rq li wk c a ⦃ r => (r = true ↔ v = w) ⦄ := by
  have ht1 := h1.tag
  have htw := h2.tag
  rw [tag_ofVecs] at htw
  have hoa' : (a.val % 2^30) < 2^30 := mod_lt30 a
  unfold exec.cell_eq_ref
  split
  · rename_i hb
    have hvb : valTag v = TAG_BOOL := by rw [← ht1, hb, toU8_TAG_BOOL]
    obtain ⟨b1, rfl⟩ := valTag_bool hvb
    step as ⟨sg, hsg⟩
    step as ⟨o, ho⟩
    subst hsg
    step as ⟨t, ht, _⟩
    rw [ho, htw] at ht
    split
    · rename_i hne
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      apply ne_of_valTag
      rw [← ht1, ← ht]
      intro e; exact (bne_iff_ne.mp hne) (toU8_inj e).symm
    rename_i heq
    have htt : t = c.tag := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq; exact heq
    obtain ⟨b2, rfl⟩ := valTag_bool (show valTag w = 0 by rw [← ht, htt, ht1]; rfl)
    step as ⟨d, hd⟩
    simp only [CellO, CellR] at h1
    simp only [OCorr, MCorr, Mem.readBool, seg_ofVecs, off_toU32] at h2
    have e1 : (c.pay != 0#u64) = b1 := by
      cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 <;>
        simp [bne, UScalar.eq_equiv, h1.2]
    simp only [decide_eq_true_eq, Value.prim.injEq, Prim.bool.injEq]
    rw [hd, ho, h2.2.2, e1]
    exact eq_comm
  rename_i hnb
  simp only [is_num_eq, bind_ok]
  have hvb : valTag v ≠ TAG_BOOL := by
    intro e; apply hnb; apply toU8_inj; rw [ht1, e, toU8_TAG_BOOL]
  split
  · rename_i hn
    rw [ht1] at hn
    obtain ⟨i1, hi1⟩ := Option.isSome_iff_exists.mp (isNum_valTag.mp hn)
    obtain ⟨-, e1⟩ := h1.cellR.num hi1
    step as ⟨sg, hsg⟩
    step as ⟨o, ho⟩
    subst hsg
    step as ⟨t, ht, _⟩
    rw [ho, htw] at ht
    split
    · rename_i hne
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      apply ne_of_valTag
      rw [← ht1, ← ht]
      intro e; exact (bne_iff_ne.mp hne) (toU8_inj e).symm
    rename_i heq
    have htt : t = c.tag := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq; exact heq
    have hvw : valTag v = valTag w := by rw [← ht1, ← htt, ht]
    obtain ⟨i2, hi2⟩ := Option.isSome_iff_exists.mp (isNum_valTag.mp (hvw ▸ hn))
    obtain ⟨hsz, hrd⟩ := h2.mcorr.num hi2
    simp only [Mem.readInt, seg_ofVecs, off_toU32, size_ofVecs] at hsz hrd
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    have ej : toI64 j = i2 := by rw [hj (by rw [ho]; omega), ho]; exact hrd
    simp only [decide_eq_true_eq]
    rw [← beq_iff_eq (a := v), numOf_beq hvw hi1 hi2, beq_iff_eq]
    constructor
    · intro h
      have := congrArg toU64 h
      rw [hk, toU64_hcast, ej, e1] at this
      simpa using (congrArg UInt64.toInt64 this).symm
    · rintro rfl
      apply toU64_inj
      rw [hk, toU64_hcast, ej, e1]
  · rename_i hni
    have hvi : isNum (valTag v) = false := by rw [← ht1]; simpa using hni
    obtain ⟨hp1, hv⟩ := h1.ref hvb hvi
    simp only [exec.addr_of, bind_ok]
    rw [← toU32_addr hp1] at hv
    exact ref_eq_corr st rq li wk hplat hcv hcw hv h2

/-! ### Set operators: `contains`, `containsAll`, `containsAny` -/

/-- `op_contains_loop` from `j` finds an index `j' ≥ j` where the body holds. -/
theorem op_contains_loop_spec (hplat : System.Platform.numBits = 64) (c2 : prog.Cell)
    (n s : Std.U32) (o : Std.Usize) (P : Nat → Prop)
    (ho : o.val = s.val % 2^30) (hn : o.val + 5 + 4 * n.val ≤ (segOf st rq li wk s).length)
    (H : ∀ j, j < n.val → ∀ x : Std.U32, toU32 x = (Mem.ofVecs st rq li wk).setElem (toU32 s) j →
      exec.cell_eq_ref st rq li wk c2 x ⦃ r => (r = true ↔ P j) ⦄) (j : Std.U32) :
    exec.op_contains_loop st rq li wk c2.tag c2.pay (segOf st rq li wk s) o n j ⦃ r =>
      (r = true ↔ ∃ j', j.val ≤ j' ∧ j' < n.val ∧ P j') ⦄ := by
  rw [exec.op_contains_loop.eq_1]
  split
  · have ho' : o.val < 2^30 := by rw [ho]; exact mod_lt30 s
    step with set_elem_spec hplat _ o j ho' as ⟨x, hx⟩
    have hx' : toU32 x = (Mem.ofVecs st rq li wk).setElem (toU32 s) j.val := by
      rw [setElem_ofVecs, ← ho]; exact hx (by scalar_tac)
    step with H j.val (by scalar_tac) x hx' as ⟨r, hr⟩
    split
    · simp only [WP.spec_ok, true_iff]
      exact ⟨j.val, Nat.le_refl _, by scalar_tac, hr.mp ‹_›⟩
    · step as ⟨j1, hj1⟩
      apply WP.spec_mono (op_contains_loop_spec hplat c2 n s o P ho hn H j1)
      intro r' hr'
      rw [hr']
      from_succ_iff
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j' h1 h2; scalar_tac
termination_by n.val - j.val
decreasing_by scalar_decr_tac

/-- `contains_ref_loop` from `j` finds an index `j' ≥ j` where the body holds. -/
theorem contains_ref_loop_spec (hplat : System.Platform.numBits = 64) (a2 : Std.U32)
    (n s : Std.U32) (o : Std.Usize) (P : Nat → Prop)
    (ho : o.val = s.val % 2^30) (hn : o.val + 5 + 4 * n.val ≤ (segOf st rq li wk s).length)
    (H : ∀ j, j < n.val → ∀ x : Std.U32, toU32 x = (Mem.ofVecs st rq li wk).setElem (toU32 s) j →
      mem.ref_eq_fast st rq li wk a2 x ⦃ r => (r = true ↔ P j) ⦄) (j : Std.U32) :
    exec.contains_ref_loop st rq li wk a2 (segOf st rq li wk s) o n j ⦃ r =>
      (r = true ↔ ∃ j', j.val ≤ j' ∧ j' < n.val ∧ P j') ⦄ := by
  rw [exec.contains_ref_loop.eq_1]
  split
  · have ho' : o.val < 2^30 := by rw [ho]; exact mod_lt30 s
    step with set_elem_spec hplat _ o j ho' as ⟨x, hx⟩
    have hx' : toU32 x = (Mem.ofVecs st rq li wk).setElem (toU32 s) j.val := by
      rw [setElem_ofVecs, ← ho]; exact hx (by scalar_tac)
    step with H j.val (by scalar_tac) x hx' as ⟨r, hr⟩
    split
    · simp only [WP.spec_ok, true_iff]
      exact ⟨j.val, Nat.le_refl _, by scalar_tac, hr.mp ‹_›⟩
    · step as ⟨j1, hj1⟩
      apply WP.spec_mono (contains_ref_loop_spec hplat a2 n s o P ho hn H j1)
      intro r' hr'
      rw [hr']
      from_succ_iff
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j' h1 h2; scalar_tac
termination_by n.val - j.val
decreasing_by scalar_decr_tac

/-- `op_contains_set_loop` from `i`: with `all`, the body holds at every index `i' ≥ i`;
    without, at some index `i' ≥ i`. -/
theorem op_contains_set_loop_spec (hplat : System.Platform.numBits = 64) (all : Bool)
    (a1 s2 n : Std.U32) (o2 : Std.Usize) (P : Nat → Prop)
    (ho : o2.val = s2.val % 2^30) (hn : o2.val + 5 + 4 * n.val ≤ (segOf st rq li wk s2).length)
    (H : ∀ i, i < n.val → ∀ x : Std.U32,
      toU32 x = (Mem.ofVecs st rq li wk).setElem (toU32 s2) i →
      mem.set_mem st rq li wk x a1 ⦃ r => (r = true ↔ P i) ⦄) (i : Std.U32) :
    exec.op_contains_set_loop st rq li wk all a1 (segOf st rq li wk s2) o2 n i ⦃ r =>
      (r = true ↔ if all then ∀ i', i.val ≤ i' → i' < n.val → P i'
        else ∃ i', i.val ≤ i' ∧ i' < n.val ∧ P i') ⦄ := by
  rw [exec.op_contains_set_loop.eq_1]
  split
  · have ho' : o2.val < 2^30 := by rw [ho]; exact mod_lt30 s2
    step with set_elem_spec hplat _ o2 i ho' as ⟨x, hx⟩
    have hx' : toU32 x = (Mem.ofVecs st rq li wk).setElem (toU32 s2) i.val := by
      rw [setElem_ofVecs, ← ho]; exact hx (by scalar_tac)
    step with H i.val (by scalar_tac) x hx' as ⟨mb, hmb⟩
    cases all
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · simp only [WP.spec_ok, true_iff]
        exact ⟨i.val, Nat.le_refl _, by scalar_tac, hmb.mp ‹_›⟩
      · step as ⟨i1, hi1⟩
        apply WP.spec_mono (op_contains_set_loop_spec hplat false a1 s2 n o2 P ho hn H i1)
        intro r' hr'
        rw [hr']
        simp only [Bool.false_eq_true, ↓reduceIte]
        from_succ_iff
    · simp only [↓reduceIte]
      split
      · step as ⟨i1, hi1⟩
        apply WP.spec_mono (op_contains_set_loop_spec hplat true a1 s2 n o2 P ho hn H i1)
        intro r' hr'
        rw [hr']
        simp only [↓reduceIte]
        constructor
        · intro hall i' h1 h2
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · subst h; exact hmb.mp ‹_›
          · exact hall i' (by omega) h2
        · intro hall i' h1 h2; exact hall i' (by omega) h2
      · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        intro hall
        exact ‹¬mb = true› (hmb.mpr (hall i.val (Nat.le_refl _) (by scalar_tac)))
  · cases all
    · simp only [WP.spec_ok, Bool.false_eq_true, ↓reduceIte, false_iff, not_exists, not_and]
      intro j' h1 h2; scalar_tac
    · simp only [WP.spec_ok, ↓reduceIte, true_iff]
      intro j' h1 h2; scalar_tac
termination_by n.val - i.val
decreasing_by all_goals scalar_tac

end Cells

/-- The result of a Rust instruction returning a boolean, `Ok b` or `Err` of a stop, and the
    result of the Cedar operation it computes correspond: `.ok` of the boolean `b`, or Cedar's
    `typeError` and the Rust's `Fault`. -/
def BoolR : Cedar.Spec.Result Value → core.result.Result Bool exec.Stop → Prop
  | .ok v, .Ok b => v = .prim (.bool b)
  | .error .typeError, .Err (.Vm .Fault) => True
  | _, _ => False

theorem apply₂_contains_nonset {v1 : Value} (h : valTag v1 ≠ TAG_SET) (v2 : Value)
    (es : Entities) : apply₂ .contains v1 v2 es = .error .typeError := by
  rcases v1 with _ | _ | _ | _ <;> simp_all [apply₂, valTag]

theorem apply₂_containsAll_nonset {v1 v2 : Value} (h : valTag v1 ≠ TAG_SET ∨ valTag v2 ≠ TAG_SET)
    (es : Entities) : apply₂ .containsAll v1 v2 es = .error .typeError := by
  rcases v1 with _ | _ | _ | _ <;> rcases v2 with _ | _ | _ | _ <;> simp_all [apply₂, valTag]

theorem apply₂_containsAny_nonset {v1 v2 : Value} (h : valTag v1 ≠ TAG_SET ∨ valTag v2 ≠ TAG_SET)
    (es : Entities) : apply₂ .containsAny v1 v2 es = .error .typeError := by
  rcases v1 with _ | _ | _ | _ <;> rcases v2 with _ | _ | _ | _ <;> simp_all [apply₂, valTag]

theorem tag_set_iff {m : Mem} {v : Value} {c : prog.Cell} (h : CellO m v c) :
    c.tag = mem.TAG_SET ↔ valTag v = TAG_SET := by
  rw [← h.tag]
  constructor
  · rintro e; rw [e, toU8_TAG_SET]
  · intro e; exact toU8_inj (e.trans toU8_TAG_SET.symm)

section SetOps
variable (st rq li wk : alloc.vec.Vec Std.U8)

/-- `op_contains` is Cedar's `contains`. -/
theorem op_contains_corr (hplat : System.Platform.numBits = 64) {v1 v2 : Value}
    {c1 c2 : prog.Cell} (es : Entities) (hcv1 : Canonical v1) (hcv2 : Canonical v2)
    (h1 : CellO (Mem.ofVecs st rq li wk) v1 c1) (h2 : CellO (Mem.ofVecs st rq li wk) v2 c2) :
    exec.op_contains st rq li wk c1 c2 ⦃ r => BoolR (apply₂ .contains v1 v2 es) r ⦄ := by
  unfold exec.op_contains exec.need
  by_cases hs : valTag v1 = TAG_SET
  case neg =>
    have : ¬ c1.tag = mem.TAG_SET := fun e => hs ((tag_set_iff h1).mp e)
    simp only [this, ↓reduceIte, exec.fault, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rw [apply₂_contains_nonset hs]
    simp [BoolR]
  have hc : c1.tag = mem.TAG_SET := (tag_set_iff h1).mpr hs
  obtain ⟨ws, rfl⟩ := valTag_set hs
  obtain ⟨hp1, hv1⟩ := h1.ref (by simp only [valTag]; decide) (by simp only [valTag]; decide)
  simp only [hc, ↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, exec.addr_of]
  rw [← toU32_addr hp1] at hv1
  generalize UScalar.cast UScalarTy.U32 c1.pay = a at hv1 ⊢
  have hv' := hv1
  simp only [OCorr] at hv'
  obtain ⟨-, hb, hcnt, -, hall, hin⟩ := hv'
  rw [size_ofVecs, off_toU32] at hb
  simp only [Canonical] at hcv1
  have hcws := CanonicalList_iff.mp hcv1.2
  step as ⟨sg, hsg⟩
  step as ⟨o, ho⟩
  subst hsg
  step as ⟨n, hn⟩
  have e1 : n.val = ws.length := by
    rw [← hcnt, ← toU32_toNat, hn (by omega), ho]
    simp only [Mem.count, seg_ofVecs, off_toU32]
  let P : Nat → Prop := fun j => ∃ y ∈ ws,
    OCorr (Mem.ofVecs st rq li wk) y ((Mem.ofVecs st rq li wk).setElem (toU32 a) j) ∧ v2 = y
  have H : ∀ j, j < n.val → ∀ x : Std.U32,
      toU32 x = (Mem.ofVecs st rq li wk).setElem (toU32 a) j →
      exec.cell_eq_ref st rq li wk c2 x ⦃ r => (r = true ↔ P j) ⦄ := by
    intro j hj x hx
    have hmem : (Mem.ofVecs st rq li wk).setElem (toU32 a) j ∈
        (Mem.ofVecs st rq li wk).setElems (toU32 a) := mem_setElems.mpr ⟨j, by omega, rfl⟩
    obtain ⟨y, hy, hyv⟩ := OInVals_iff.mp (hin _ hmem)
    rw [← hx] at hyv
    apply WP.spec_mono (cell_eq_ref_corr st rq li wk hplat hcv2 (hcws y hy) h2 hyv)
    intro r hr
    rw [hr]
    constructor
    · intro hxy; exact ⟨y, hy, hx ▸ hyv, hxy⟩
    · rintro ⟨y', hy', hy'v, rfl⟩
      exact OCorr.unique (hcws _ hy') (hcws _ hy) hy'v (hx ▸ hyv)
  have hn' : o.val + 5 + 4 * n.val ≤ (segOf st rq li wk a).length := by
    rw [ho, e1, ← hcnt]; exact hb
  have tail : ∀ r : Bool, (r = true ↔ ∃ j', (0#u32).val ≤ j' ∧ j' < n.val ∧ P j') →
      BoolR (apply₂ BinaryOp.contains (Value.set (Set.mk ws)) v2 es) (core.result.Result.Ok r) := by
    intro r hr
    simp only [BoolR, apply₂, Value.prim.injEq, Prim.bool.injEq]
    apply Bool.eq_iff_iff.mpr
    rw [Set.contains_prop_bool_equiv, ← Set.mem_set_iff_mem_mk, hr]
    constructor
    · intro hx
      obtain ⟨e', he', hxe'⟩ := OAllIn_iff.mp hall v2 hx
      obtain ⟨j, hj, rfl⟩ := mem_setElems.mp he'
      exact ⟨j, by simp, by omega, v2, hx, hxe', rfl⟩
    · rintro ⟨j, -, -, y, hy, -, rfl⟩; exact hy
  have fast : valTag v2 = TAG_STR ∨ valTag v2 = TAG_UID →
      exec.contains_ref st rq li wk (UScalar.cast UScalarTy.U32 c2.pay) (segOf st rq li wk a) o n ⦃ r =>
        BoolR (apply₂ BinaryOp.contains (Value.set (Set.mk ws)) v2 es)
          (core.result.Result.Ok r) ⦄ := by
    intro hfv
    have hvb : valTag v2 ≠ TAG_BOOL := by rcases hfv with e | e <;> rw [e] <;> decide
    have hvi : isNum (valTag v2) = false := by rcases hfv with e | e <;> rw [e] <;> decide
    obtain ⟨hp2, hv2⟩ := h2.ref hvb hvi
    rw [← toU32_addr hp2] at hv2
    have H' : ∀ j, j < n.val → ∀ x : Std.U32,
        toU32 x = (Mem.ofVecs st rq li wk).setElem (toU32 a) j →
        mem.ref_eq_fast st rq li wk (UScalar.cast UScalarTy.U32 c2.pay) x ⦃ r => (r = true ↔ P j) ⦄ := by
      intro j hj x hx
      have hmem : (Mem.ofVecs st rq li wk).setElem (toU32 a) j ∈
          (Mem.ofVecs st rq li wk).setElems (toU32 a) := mem_setElems.mpr ⟨j, by omega, rfl⟩
      obtain ⟨y, hy, hyv⟩ := OInVals_iff.mp (hin _ hmem)
      rw [← hx] at hyv
      apply WP.spec_mono (ref_eq_fast_corr st rq li wk hplat hcv2 (hcws y hy) hv2 hyv)
      intro r hr
      rw [hr]
      constructor
      · intro hxy; exact ⟨y, hy, hx ▸ hyv, hxy⟩
      · rintro ⟨y', hy', hy'v, rfl⟩
        exact OCorr.unique (hcws _ hy') (hcws _ hy) hy'v (hx ▸ hyv)
    unfold exec.contains_ref
    apply WP.spec_mono (contains_ref_loop_spec st rq li wk hplat _ n a o P ho hn' H' 0#u32)
    intro r hr
    exact tail r hr
  split
  · rename_i hts
    have hv : valTag v2 = TAG_STR := by rw [← h2.tag, hts, toU8_TAG_STR]
    step with fast (.inl hv) as ⟨r, hr⟩
    exact hr
  split
  · rename_i _ htu
    have hv : valTag v2 = TAG_UID := by rw [← h2.tag, htu, toU8_TAG_UID]
    step with fast (.inr hv) as ⟨r, hr⟩
    exact hr
  · step with op_contains_loop_spec st rq li wk hplat c2 n a o P ho hn' H 0#u32 as ⟨r, hr⟩
    exact tail r hr

/-- `op_contains_set c1 c2 true` is Cedar's `containsAll`, `op_contains_set c1 c2 false` is
    Cedar's `containsAny`. -/
theorem op_contains_set_corr (hplat : System.Platform.numBits = 64) {v1 v2 : Value}
    {c1 c2 : prog.Cell} (all : Bool) (es : Entities) (hcv1 : Canonical v1) (hcv2 : Canonical v2)
    (h1 : CellO (Mem.ofVecs st rq li wk) v1 c1) (h2 : CellO (Mem.ofVecs st rq li wk) v2 c2) :
    exec.op_contains_set st rq li wk c1 c2 all ⦃ r =>
      BoolR (apply₂ (if all then .containsAll else .containsAny) v1 v2 es) r ⦄ := by
  unfold exec.op_contains_set exec.need
  have hnon : valTag v1 ≠ TAG_SET ∨ valTag v2 ≠ TAG_SET →
      apply₂ (if all then .containsAll else .containsAny) v1 v2 es = .error .typeError := by
    intro h
    cases all
    · exact apply₂_containsAny_nonset h es
    · exact apply₂_containsAll_nonset h es
  by_cases hs1 : valTag v1 = TAG_SET
  case neg =>
    have : ¬ c1.tag = mem.TAG_SET := fun e => hs1 ((tag_set_iff h1).mp e)
    simp only [this, ↓reduceIte, exec.fault, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rw [hnon (.inl hs1)]
    simp [BoolR]
  by_cases hs2 : valTag v2 = TAG_SET
  case neg =>
    have hc1 : c1.tag = mem.TAG_SET := (tag_set_iff h1).mpr hs1
    have : ¬ c2.tag = mem.TAG_SET := fun e => hs2 ((tag_set_iff h2).mp e)
    simp only [hc1, this, ↓reduceIte, exec.fault, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rw [hnon (.inr hs2)]
    simp [BoolR]
  have hc1 : c1.tag = mem.TAG_SET := (tag_set_iff h1).mpr hs1
  have hc2 : c2.tag = mem.TAG_SET := (tag_set_iff h2).mpr hs2
  obtain ⟨us, rfl⟩ := valTag_set hs1
  obtain ⟨vs, rfl⟩ := valTag_set hs2
  obtain ⟨hp1, hv1⟩ := h1.ref (by simp only [valTag]; decide) (by simp only [valTag]; decide)
  obtain ⟨hp2, hv2⟩ := h2.ref (by simp only [valTag]; decide) (by simp only [valTag]; decide)
  simp only [hc1, hc2, ↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    exec.addr_of]
  rw [← toU32_addr hp1] at hv1
  rw [← toU32_addr hp2] at hv2
  generalize UScalar.cast UScalarTy.U32 c1.pay = a1 at hv1 ⊢
  generalize UScalar.cast UScalarTy.U32 c2.pay = a2 at hv2 ⊢
  have hv' := hv2
  simp only [OCorr] at hv'
  obtain ⟨-, hb, hcnt, -, hall, hin⟩ := hv'
  rw [size_ofVecs, off_toU32] at hb
  have hcv1' := hcv1
  simp only [Canonical] at hcv1' hcv2
  have hcvs := CanonicalList_iff.mp hcv2.2
  step as ⟨sg, hsg⟩
  step as ⟨o, ho⟩
  subst hsg
  step as ⟨n, hn⟩
  have e1 : n.val = vs.length := by
    rw [← hcnt, ← toU32_toNat, hn (by omega), ho]
    simp only [Mem.count, seg_ofVecs, off_toU32]
  let P : Nat → Prop := fun i => ∃ x ∈ vs,
    OCorr (Mem.ofVecs st rq li wk) x ((Mem.ofVecs st rq li wk).setElem (toU32 a2) i) ∧ x ∈ us
  have H : ∀ i, i < n.val → ∀ x' : Std.U32,
      toU32 x' = (Mem.ofVecs st rq li wk).setElem (toU32 a2) i →
      mem.set_mem st rq li wk x' a1 ⦃ r => (r = true ↔ P i) ⦄ := by
    intro i hi x' hx'
    have hmem : (Mem.ofVecs st rq li wk).setElem (toU32 a2) i ∈
        (Mem.ofVecs st rq li wk).setElems (toU32 a2) := mem_setElems.mpr ⟨i, by omega, rfl⟩
    obtain ⟨x, hx, hxv⟩ := OInVals_iff.mp (hin _ hmem)
    rw [← hx'] at hxv
    apply WP.spec_mono (set_mem_corr st rq li wk hplat (hcvs x hx) hcv1 hxv hv1)
    intro r hr
    rw [hr, ← Set.mem_set_iff_mem_mk]
    constructor
    · intro h; exact ⟨x, hx, hx' ▸ hxv, h⟩
    · rintro ⟨x2, hx2, hx2v, hx2u⟩
      rw [OCorr.unique (hcvs x hx) (hcvs x2 hx2) hxv (hx' ▸ hx2v)]; exact hx2u
  step with op_contains_set_loop_spec st rq li wk hplat all a1 a2 n o P ho
    (by rw [ho, e1, ← hcnt]; exact hb) H 0#u32 as ⟨r, hr⟩
  have hallP : (∀ i', 0 ≤ i' → i' < n.val → P i') ↔ ∀ x ∈ vs, x ∈ us := by
    constructor
    · intro hall' x hx
      obtain ⟨e, he, hxe⟩ := OAllIn_iff.mp hall x hx
      obtain ⟨i, hi, rfl⟩ := mem_setElems.mp he
      obtain ⟨x', hx', hx'v, hx'u⟩ := hall' i (Nat.zero_le _) (by omega)
      rw [OCorr.unique (hcvs x hx) (hcvs x' hx') hxe hx'v]; exact hx'u
    · intro hall' i _ hi
      obtain ⟨x, hx, hxv⟩ := OInVals_iff.mp (hin _ (mem_setElems.mpr ⟨i, by omega, rfl⟩))
      exact ⟨x, hx, hxv, hall' x hx⟩
  have hanyP : (∃ i', 0 ≤ i' ∧ i' < n.val ∧ P i') ↔ ∃ x ∈ vs, x ∈ us := by
    constructor
    · rintro ⟨i, -, -, x, hx, -, hxu⟩; exact ⟨x, hx, hxu⟩
    · rintro ⟨x, hx, hxu⟩
      obtain ⟨e, he, hxe⟩ := OAllIn_iff.mp hall x hx
      obtain ⟨i, hi, rfl⟩ := mem_setElems.mp he
      exact ⟨i, Nat.zero_le _, by omega, x, hx, hxe, hxu⟩
  cases all
  · simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢
    simp only [BoolR, apply₂, Value.prim.injEq, Prim.bool.injEq]
    apply Bool.eq_iff_iff.mpr
    rw [Set.intersects_iff_exists, hr, hanyP]
    simp only [← Set.mem_set_iff_mem_mk]
    constructor
    · rintro ⟨x, hxu, hxv⟩; exact ⟨x, hxv, hxu⟩
    · rintro ⟨x, hxv, hxu⟩; exact ⟨x, hxu, hxv⟩
  · simp only [↓reduceIte] at hr ⊢
    simp only [BoolR, apply₂, Value.prim.injEq, Prim.bool.injEq]
    apply Bool.eq_iff_iff.mpr
    rw [hr, hallP]
    show (Set.mk vs ⊆ Set.mk us) ↔ _
    rw [Cedar.Data.Set.subset_def]
    simp only [← Set.mem_set_iff_mem_mk]

end SetOps

end KernelProofs
