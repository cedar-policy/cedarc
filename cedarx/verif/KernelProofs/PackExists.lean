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

import KernelProofs.EndToEnd
import KernelProofs.PackComplete
import KernelProofs.SchemaCheck

/-!
# A canonical Cedar value for a packed value that the packer accepts

`PW pv` says that `pv` is a packer argument that the main crate can build: strings, record keys
and entity ids are UTF-8, the type of a UID is `encName` of a `Name`, and an IP value has the
fields of an `IPAddr` (`ipFields`). `PSorted pv` says that every record in `pv` has its keys
strictly increasing in byte order, which is what `pack_record_in` checks.

* `pack_value_in_sorted`: if `pack_value_in` returns `Ok` on a `PW` value, the value is `PSorted`.
* `vr_exists`: a `PW` and `PSorted` value is related by `VR` to a canonical Cedar value that
  `InstrSem.erase` leaves unchanged.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace KernelProofs.Pack

/-! ### The predicates -/

/-- The packer argument `pv` has the shape of what the main crate builds. -/
inductive PW : pack.PValue → Prop
  | bool (b : Bool) : PW (.Bool b)
  | long (i : Std.I64) : PW (.Long i)
  | dec (i : Std.I64) : PW (.Decimal i)
  | dt (i : Std.I64) : PW (.Datetime i)
  | dur (i : Std.I64) : PW (.Duration i)
  | str (bs : alloc.vec.Vec Std.U8) (h : ∃ s : String, bs.val.map toU8 = utf8 s) : PW (.Str bs)
  | uid (ty eid : alloc.vec.Vec Std.U8) (ht : ∃ n : Name, ty.val.map toU8 = utf8 (encName n))
      (he : ∃ s : String, eid.val.map toU8 = utf8 s) : PW (.Uid ty eid)
  | ip (v6 : Bool) (pre : Std.U8) (hi lo : Std.U64)
      (h4 : v6 = false → hi.val = 0 ∧ lo.val < 2 ^ 32 ∧ pre.val ≤ 32)
      (h6 : v6 = true → pre.val ≤ 128) : PW (.Ip v6 pre hi lo)
  | set (es : alloc.vec.Vec pack.PValue) (h : ∀ i (hi : i < es.length), PW es.val[i]) : PW (.Set es)
  | record (fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue))
      (hk : ∀ i (hi : i < fs.length), ∃ s : String, fs.val[i].1.val.map toU8 = utf8 s)
      (hv : ∀ i (hi : i < fs.length), PW fs.val[i].2) : PW (.Record fs)

/-- Every record in `pv` has its keys strictly increasing in byte order. -/
inductive PSorted : pack.PValue → Prop
  | atom (pv : pack.PValue) (hs : ∀ es, pv ≠ .Set es) (hr : ∀ fs, pv ≠ .Record fs) : PSorted pv
  | set (es : alloc.vec.Vec pack.PValue) (h : ∀ i (hi : i < es.length), PSorted es.val[i]) :
      PSorted (.Set es)
  | record (fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue))
      (hk : ∀ i (hi : i < fs.length) (hi1 : i + 1 < fs.length),
        fs.val[i].1.val.map toU8 < fs.val[i + 1].1.val.map toU8)
      (hv : ∀ i (hi : i < fs.length), PSorted fs.val[i].2) : PSorted (.Record fs)

/-- The spec of `pack_value_in` on `pv` for sortedness. -/
def SortOK (pv : pack.PValue) : Prop :=
  ∀ (buf : alloc.vec.Vec Std.U8) (seg depth : Std.U32) (st : alloc.vec.Vec Std.U32) (a : Std.U32)
    (buf' : alloc.vec.Vec Std.U8) (st' : alloc.vec.Vec Std.U32),
    pack.pack_value_in buf seg pv depth st = ok (.Ok a, buf', st') → PSorted pv

/-! ### Sortedness of an accepted packing -/

theorem pack_set_loop_sorted {es : alloc.vec.Vec pack.PValue}
    (hv : ∀ j (h : j < es.length), SortOK es.val[j]) (seg depth : Std.U32)
    (n : Std.Usize) (hn : n.val = es.length) :
    ∀ (i : Std.Usize) (buf : alloc.vec.Vec Std.U8) (st : alloc.vec.Vec Std.U32)
      (refs : alloc.vec.Vec Std.U32) (a : Std.U32) (buf' : alloc.vec.Vec Std.U8)
      (st' : alloc.vec.Vec Std.U32),
      i.val ≤ n.val →
      pack.pack_set_in_loop buf seg es depth st n refs i = ok (.Ok a, buf', st') →
      ∀ j (h : j < es.length), i.val ≤ j → PSorted es.val[j] := by
  intro i
  induction hkk : n.val - i.val generalizing i with
  | zero =>
    intro buf st refs a buf' st' hi h j hj hij
    omega
  | succ kk ih =>
    intro buf st refs a buf' st' hi h j hj hij
    rw [pack.pack_set_in_loop] at h
    have hlt : i < n := by scalar_tac
    simp only [hlt, ite_true] at h
    obtain ⟨p, hp, h⟩ := bind_eq_ok.mp h
    have hp' := idx_ok hp
    have hif : i.val < es.length := by omega
    rw [List.getElem?_eq_getElem hif, Option.some.injEq] at hp'
    obtain ⟨i1, -, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨r, buf1, st1⟩, hr, h⟩ := bind_eq_ok.mp h
    rcases r with va | e
    swap
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok.mp h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    rw [← hcf] at h
    obtain ⟨refs1, -, h⟩ := bind_eq_ok.mp h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
    have ei2 := add_ok hi2
    simp only [UScalar.ofNatCore_val_eq] at ei2
    have hs := ih i2 (by omega) buf1 st1 refs1 a buf' st' (by omega) h
    by_cases hji : j = i.val
    · subst hji
      exact hv i.val hif _ _ _ _ _ _ _ (by rw [hp']; exact hr)
    · exact hs j hj (by omega)

theorem pack_record_loop_sorted {fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)}
    (hv : ∀ j (h : j < fs.length), SortOK fs.val[j].2) (seg depth : Std.U32)
    (base n : Std.Usize) (hn : n.val = fs.length) :
    ∀ (i : Std.Usize) (buf : alloc.vec.Vec Std.U8) (st : alloc.vec.Vec Std.U32)
      (a : Std.U32) (buf' : alloc.vec.Vec Std.U8) (st' : alloc.vec.Vec Std.U32),
      i.val ≤ n.val →
      pack.pack_record_in_loop buf seg fs depth st base n i = ok (.Ok a, buf', st') →
      (∀ j (h : j < fs.length), i.val ≤ j → PSorted fs.val[j].2) ∧
      (∀ j (h : j < fs.length) (h1 : j + 1 < fs.length), i.val ≤ j + 1 →
        fs.val[j].1.val.map toU8 < fs.val[j + 1].1.val.map toU8) := by
  intro i
  induction hkk : n.val - i.val generalizing i with
  | zero =>
    intro buf st a buf' st' hi h
    exact ⟨fun j hj hij => by omega, fun j hj hj' hij => by omega⟩
  | succ kk ih =>
    intro buf st a buf' st' hi h
    rw [pack.pack_record_in_loop] at h
    have hlt : i < n := by scalar_tac
    simp only [hlt, ite_true] at h
    obtain ⟨⟨k, p⟩, hkp, h⟩ := bind_eq_ok.mp h
    have hkp' := idx_ok hkp
    have hif : i.val < fs.length := by omega
    rw [List.getElem?_eq_getElem hif, Option.some.injEq] at hkp'
    split at h
    case' isTrue =>
      rename_i hgt
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
      have ei1 := sub_ok hi1
      obtain ⟨⟨p1, q1⟩, hp1, h⟩ := bind_eq_ok.mp h
      have hp1' := idx_ok hp1
      obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
      have hb' := ok_of_spec (key_lt_spec p1 k) hb
      split at h
      case' isFalse => simp at h
      rename_i hbt
      have hkf : ∀ j (hj : j < fs.length) (hj1 : j + 1 < fs.length), j + 1 = i.val →
          fs.val[j].1.val.map toU8 < fs.val[j + 1].1.val.map toU8 := by
        intro j hj hj1' hji
        have hj1 : i1.val = j := by
          simp only [UScalar.ofNatCore_val_eq] at ei1; omega
        rw [hj1, List.getElem?_eq_getElem hj, Option.some.injEq] at hp1'
        have e1 : p1 = fs.val[j].1 := by rw [hp1']
        have e2 : k = fs.val[j + 1].1 := by
          have : fs.val[j + 1] = fs.val[i.val] := by simp [hji]
          rw [this, hkp']
        rw [← e1, ← e2]
        exact hb'.mp hbt
    case' isFalse =>
      have hkf : ∀ j (hj : j < fs.length) (hj1 : j + 1 < fs.length), j + 1 = i.val →
          fs.val[j].1.val.map toU8 < fs.val[j + 1].1.val.map toU8 := by
        intro j hj hj1' hji
        rename_i hn0
        have : ¬ (0 < i.val) := fun h0 => hn0 (by scalar_tac)
        omega
    all_goals
      obtain ⟨⟨r, buf1⟩, hr, h⟩ := bind_eq_ok.mp h
      rcases r with ka | e
      swap
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok.mp h
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
      rw [← hcf] at h
      obtain ⟨i2, -, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨r1, buf2, st1⟩, hr1, h⟩ := bind_eq_ok.mp h
      rcases r1 with va | e
      swap
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok.mp h
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
      rw [← hcf] at h
      obtain ⟨st2, -, h⟩ := bind_eq_ok.mp h
      obtain ⟨st3, -, h⟩ := bind_eq_ok.mp h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
      have ei3 := add_ok hi3
      simp only [UScalar.ofNatCore_val_eq] at ei3
      have hpv : PSorted fs.val[i.val].2 :=
        hv i.val hif _ _ _ _ _ _ _ (by rw [hkp']; exact hr1)
      obtain ⟨h1, h2⟩ := ih i3 (by omega) buf2 st3 a buf' st' (by omega) h
      refine ⟨fun j hj hij => ?_, fun j hj hj' hij => ?_⟩
      · by_cases hji : j = i.val
        · subst hji; exact hpv
        · exact h1 j hj (by omega)
      · by_cases hji : j + 1 = i.val
        · exact hkf j hj hj' hji
        · exact h2 j hj hj' (by omega)

theorem pack_value_in_sorted : ∀ {pv : pack.PValue}, PW pv → SortOK pv := by
  intro pv h
  induction h with
  | bool b => intro _ _ _ _ _ _ _ _; exact .atom _ (by simp) (by simp)
  | long i => intro _ _ _ _ _ _ _ _; exact .atom _ (by simp) (by simp)
  | dec i => intro _ _ _ _ _ _ _ _; exact .atom _ (by simp) (by simp)
  | dt i => intro _ _ _ _ _ _ _ _; exact .atom _ (by simp) (by simp)
  | dur i => intro _ _ _ _ _ _ _ _; exact .atom _ (by simp) (by simp)
  | str bs _ => intro _ _ _ _ _ _ _ _; exact .atom _ (by simp) (by simp)
  | uid ty eid _ _ => intro _ _ _ _ _ _ _ _; exact .atom _ (by simp) (by simp)
  | ip v6 pre hi lo _ _ => intro _ _ _ _ _ _ _ _; exact .atom _ (by simp) (by simp)
  | set es _ ih =>
    intro buf seg depth st a buf' st' h
    rw [pack.pack_value_in] at h
    unfold pack.pack_set_in at h
    split at h
    · simp at h
    exact .set es (fun j hj =>
      pack_set_loop_sorted ih seg depth _ rfl 0#usize buf st _ a buf' st' (by simp) h j hj (by simp))
  | record fs _ _ ih =>
    intro buf seg depth st a buf' st' h
    rw [pack.pack_value_in] at h
    unfold pack.pack_record_in at h
    split at h
    · simp at h
    obtain ⟨h1, h2⟩ := pack_record_loop_sorted ih seg depth _ _ rfl 0#usize buf st a buf' st'
      (by simp) h
    exact .record fs (fun j hj hj' => h2 j hj hj' (by simp)) (fun j hj => h1 j hj (by simp))

/-! ### A Cedar value for a well-formed packed value -/

theorem natToUInt8_eq (x : Std.U8) (n : Nat) (h : n % 2 ^ 8 = x.val) : n.toUInt8 = toU8 x := by
  apply UInt8.toNat_inj.mp
  rw [toU8_toNat, Nat.toUInt8_eq, UInt8.toNat_ofNat', h]

theorem natToUInt64_eq (x : Std.U64) (n : Nat) (h : n % 2 ^ 64 = x.val) :
    n.toUInt64 = toU64 x := by
  apply UInt64.toNat_inj.mp
  rw [toU64_toNat, Nat.toUInt64_eq, UInt64.toNat_ofNat', h]

theorem ip_exists (v6 : Bool) (pre : Std.U8) (hi lo : Std.U64)
    (h4 : v6 = false → hi.val = 0 ∧ lo.val < 2 ^ 32 ∧ pre.val ≤ 32)
    (h6 : v6 = true → pre.val ≤ 128) :
    ∃ ip : IPAddr, ipFields ip = (v6, toU8 pre, toU64 hi, toU64 lo) := by
  have hpre := pre.hBounds
  have hlo := lo.hBounds
  have hhi := hi.hBounds
  simp only [UScalarTy.numBits] at hpre hlo hhi
  cases v6
  · obtain ⟨hh, hl, hp⟩ := h4 rfl
    refine ⟨.V4 ⟨BitVec.ofNat _ lo.val,
      if pre.val < 32 then some (BitVec.ofNat _ pre.val) else none⟩, ?_⟩
    simp only [ipFields, Prod.mk.injEq, true_and]
    refine ⟨natToUInt8_eq _ _ ?_, ?_, natToUInt64_eq _ _ ?_⟩
    · by_cases c : pre.val < 32
      · simp [c, Cedar.Spec.Ext.IPAddr.IPNetPrefix.toNat,
          Cedar.Spec.Ext.IPAddr.V4_WIDTH]
        omega
      · simp [c, Cedar.Spec.Ext.IPAddr.IPNetPrefix.toNat, Cedar.Spec.Ext.IPAddr.ADDR_SIZE,
          Cedar.Spec.Ext.IPAddr.V4_WIDTH]
        omega
    · apply UInt64.toNat_inj.mp; rw [toU64_toNat, hh]; rfl
    · simp [Cedar.Spec.Ext.IPAddr.ADDR_SIZE, Cedar.Spec.Ext.IPAddr.V4_WIDTH]
      omega
  · have hp := h6 rfl
    refine ⟨.V6 ⟨BitVec.ofNat _ (hi.val * 2 ^ 64 + lo.val),
      if pre.val < 128 then some (BitVec.ofNat _ pre.val) else none⟩, ?_⟩
    simp only [ipFields, Prod.mk.injEq, true_and]
    have hb : (BitVec.ofNat (Cedar.Spec.Ext.IPAddr.ADDR_SIZE Cedar.Spec.Ext.IPAddr.V6_WIDTH)
        (hi.val * 2 ^ 64 + lo.val)).toNat = hi.val * 2 ^ 64 + lo.val := by
      rw [BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      simp only [Cedar.Spec.Ext.IPAddr.ADDR_SIZE, Cedar.Spec.Ext.IPAddr.V6_WIDTH]
      omega
    refine ⟨natToUInt8_eq _ _ ?_, natToUInt64_eq _ _ ?_, natToUInt64_eq _ _ ?_⟩
    · by_cases c : pre.val < 128
      · simp [c, Cedar.Spec.Ext.IPAddr.IPNetPrefix.toNat,
          Cedar.Spec.Ext.IPAddr.V6_WIDTH]
        omega
      · simp [c, Cedar.Spec.Ext.IPAddr.IPNetPrefix.toNat, Cedar.Spec.Ext.IPAddr.ADDR_SIZE,
          Cedar.Spec.Ext.IPAddr.V6_WIDTH]
        omega
    · rw [hb, Nat.shiftRight_eq_div_pow]
      omega
    · rw [hb]; omega

theorem utf8_lt_string {bs bt : alloc.vec.Vec Std.U8} {s t : String}
    (hs : bs.val.map toU8 = utf8 s) (ht : bt.val.map toU8 = utf8 t)
    (h : bs.val.map toU8 < bt.val.map toU8) : s < t := by
  rw [hs, ht] at h
  exact utf8_lt_iff.mpr h

theorem VR.record_inv {v : Value} {fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)}
    (h : VR v (.Record fs)) : ∃ kvs, v = .record (.mk kvs) := by
  cases h with
  | record kvs _ _ _ _ => exact ⟨kvs, rfl⟩

theorem sortedBy_of_consec {α β : Type} [LT β] (f : α → β) :
    ∀ (l : List α), (∀ i (h : i + 1 < l.length), f l[i] < f l[i + 1]) → l.SortedBy f
  | [], _ => List.SortedBy.nil
  | [_], _ => List.SortedBy.cons_nil
  | x :: y :: l, h =>
    List.SortedBy.cons_cons (h 0 (by simp))
      (sortedBy_of_consec f (y :: l) (fun i hi => h (i + 1) (by simp at hi ⊢; omega)))

theorem vr_exists_aux : ∀ {pv : pack.PValue}, PW pv → PSorted pv →
    ∃ v, VR v pv ∧ Canonical v := by
  intro pv hw
  induction hw with
  | bool b => intro _; exact ⟨_, .bool b, trivial⟩
  | long i => intro _; exact ⟨_, .long i, trivial⟩
  | dec i => intro _; exact ⟨_, .dec i, trivial⟩
  | dt i => intro _; exact ⟨_, .dt i, trivial⟩
  | dur i => intro _; exact ⟨_, .dur i, trivial⟩
  | str bs h =>
    intro _
    obtain ⟨s, hs⟩ := h
    exact ⟨_, .str s bs hs, trivial⟩
  | uid ty eid ht he =>
    intro _
    obtain ⟨n, hn⟩ := ht
    obtain ⟨s, hs⟩ := he
    exact ⟨_, .uid ⟨n, s⟩ ty eid hn hs, trivial⟩
  | ip v6 pre hi lo h4 h6 =>
    intro _
    obtain ⟨ip, hip⟩ := ip_exists v6 pre hi lo h4 h6
    exact ⟨_, .ip ip v6 pre hi lo hip, trivial⟩
  | set es hw ih =>
    intro hs
    rcases hs with ⟨_, h1, _⟩ | ⟨_, hs⟩
    · exact absurd rfl (h1 es)
    obtain ⟨ws, hl, hq⟩ := exists_list_of_forall es.length
      (fun i (w : Value) => ∃ h : i < es.length, VR w es.val[i] ∧ Canonical w)
      (fun i hi => by
        obtain ⟨w, hw1, hw2⟩ := ih i hi (hs i hi)
        exact ⟨w, hi, hw1, hw2⟩)
    refine ⟨.set (Set.make ws), VR.set (Set.make ws).elts ws es hl
      (fun i h1 h2 => (hq i h1).choose_spec.1) (fun x => ?_), Cedarc.Compiler.canonical_set_make (fun x hx => ?_)⟩
    · exact ((Set.mem_make x ws).symm.trans (Set.mem_elts_iff_mem_set x _).symm)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact (hq i hi).choose_spec.2
  | record fs hk hv ih =>
    intro hs
    cases hs with
    | atom _ _ h1 => exact absurd rfl (h1 fs)
    | record _ hsk hsv =>
      obtain ⟨kvs, hl, hq⟩ := exists_list_of_forall fs.length
        (fun i (kv : Attr × Value) => ∃ h : i < fs.length,
          fs.val[i].1.val.map toU8 = utf8 kv.1 ∧ VR kv.2 fs.val[i].2 ∧ Canonical kv.2)
        (fun i hi => by
          obtain ⟨s, hs⟩ := hk i hi
          obtain ⟨w, hw1, hw2⟩ := ih i hi (hsv i hi)
          exact ⟨(s, w), hi, hs, hw1, hw2⟩)
      refine ⟨.record (.mk kvs), VR.record kvs fs hl.symm
        (fun i h1 h2 => (hq i h2).choose_spec.1) (fun i h1 h2 => (hq i h2).choose_spec.2.1), ?_, ?_⟩
      · refine Map.wf_iff_sorted.mpr (sortedBy_of_consec Prod.fst kvs (fun i hi => ?_))
        have hi' : i < fs.length := by omega
        have hi1 : i + 1 < fs.length := by omega
        have e0 := (hq i (by omega)).choose_spec.1
        have e1 := (hq (i + 1) hi).choose_spec.1
        exact utf8_lt_iff.mpr (by rw [← e0, ← e1]; exact hsk i hi' hi1)
      · exact CanonicalFields_iff.mpr (fun kv hkv => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hkv
          exact (hq i hi).choose_spec.2.2)

theorem vr_exists {pv : pack.PValue} (hw : PW pv) (hs : PSorted pv) :
    ∃ v, VR v pv ∧ Canonical v ∧ Cedarx.InstrSem.erase v = v := by
  obtain ⟨v, h1, h2⟩ := vr_exists_aux hw hs
  exact ⟨v, h1, h2, KernelProofs.SchemaCheck.erase_of_canonical v h2⟩

end KernelProofs.Pack

/-! ### A request for a packed request -/

namespace KernelProofs.EndToEnd

open KernelProofs
open KernelProofs.Pack

/-- `MainCrateRequest` with the packer arguments stated on the bytes the main crate builds, not
    on a Cedar request: the type bytes of the principal, the action and the resource are
    `encName` of a `Name`, the id bytes are UTF-8, and the context fields are a `PW` record. The
    four packer calls are those of `MainCrateRequest`. -/
structure MainCrateRequestP (rq : alloc.vec.Vec Std.U8) (vars : exec.Vars) : Prop where
  args : ∃ (pt pe at' ae rt re : alloc.vec.Vec Std.U8)
      (ctx : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue))
      (b1 b2 b3 : alloc.vec.Vec Std.U8) (stk stk' : alloc.vec.Vec Std.U32),
    (∃ n : Name, pt.val.map toU8 = utf8 (encName n)) ∧
    (∃ s : String, pe.val.map toU8 = utf8 s) ∧
    (∃ n : Name, at'.val.map toU8 = utf8 (encName n)) ∧
    (∃ s : String, ae.val.map toU8 = utf8 s) ∧
    (∃ n : Name, rt.val.map toU8 = utf8 (encName n)) ∧
    (∃ s : String, re.val.map toU8 = utf8 s) ∧
    PW (.Record ctx) ∧
    pack.pack_uid (alloc.vec.Vec.new Std.U8) 1#u32 pt pe = Result.ok (.Ok vars.principal, b1) ∧
    pack.pack_uid b1 1#u32 at' ae = Result.ok (.Ok vars.action, b2) ∧
    pack.pack_uid b2 1#u32 rt re = Result.ok (.Ok vars.resource, b3) ∧
    pack.pack_record_in b3 1#u32 ctx 0#u32 stk = Result.ok (.Ok vars.context, rq, stk')

/-- A request that `MainCrateRequestP` packed exists: the principal, the action and the resource
    come from the type and id bytes, and the context from `vr_exists` on the accepted context
    fields. Its context is canonical. -/
theorem request_exists {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    (h : MainCrateRequestP rq vars) :
    ∃ req : Request, Canonical (.record req.context) ∧ MainCrateRequest req rq vars := by
  obtain ⟨pt, pe, at', ae, rt, re, ctx, b1, b2, b3, stk, stk', ⟨np, hpt⟩, ⟨sp, hpe⟩, ⟨na, hat⟩,
    ⟨sa, hae⟩, ⟨nr, hrt⟩, ⟨sr, hre⟩, hw, h1, h2, h3, h4⟩ := h.args
  have hs : PSorted (.Record ctx) :=
    pack_value_in_sorted hw b3 1#u32 0#u32 stk vars.context rq stk'
      (by rw [pack.pack_value_in]; exact h4)
  obtain ⟨v, hv, hc, he⟩ := vr_exists hw hs
  obtain ⟨kvs, rfl⟩ := VR.record_inv hv
  refine ⟨⟨⟨np, sp⟩, ⟨na, sa⟩, ⟨nr, sr⟩, .mk kvs⟩, hc, ⟨pt, pe, at', ae, rt, re, ctx, b1, b2, b3, stk,
    stk', ⟨hpt, hpe, hat, hae, hrt, hre, ?_, ?_⟩, h1, h2, h3, h4⟩⟩
  · show VR (Cedarx.InstrSem.erase (.record (.mk kvs))) _
    rw [he]; exact hv
  · show Canonical (Cedarx.InstrSem.erase (.record (.mk kvs)))
    rw [he]; exact hc

end KernelProofs.EndToEnd

