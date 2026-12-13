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

import KernelProofs.Index
import KernelProofs.Step

/-!
# `jmpact`: the bisection on the action

`exec.jmp_act` searches the table of a `jmpact` (triples of a UID literal address, a target,
and the high half of the fingerprint of the UID's key, `fpHi`) for the key of the request's
action. The decoder checks that the keys are in the literal segment, have at least 8 bytes, and
are strictly increasing in the key order of the index (`kview`: fingerprint, length, words;
`index.key_cmp`; `decode.act_sorted`), and stores `fpHi` of each key (`index.uid_fp`);
`TblSorted` is that fact, with the keys `ks` of the entries. A stored half below another orders
the keys the same way (`kview_lt_of_fpHi`), so the bisection reads a key only when the halves
are equal.

* `key_cmp_spec`: `key_cmp` is `cmpN` on the views of two keys in range.
* `jmp_act_loop_spec`: between `lo` and `hi`, the bisection returns the target of the entry
  whose key is the query, or the default when no key is the query.
* `act_match`: on a table whose literals are UIDs in memory (`EnvR`), the target
  `InstrSem.actTarget` finds is that of an entry whose key is the action's, or the default
  when no entry's key is.
* `stepSim_jmpAct`: the simulation obligation of `jmpact`.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open KernelProofs.Index

namespace KernelProofs.JmpAct

/-- The key `k` of the UID at the literal address `r`, as `jmp_act` reads it with `uid_key`
    at `off r` in `li`: `[u32 tl][ty][u32 el][eid]`, in range. -/
def KeyIn (li : alloc.vec.Vec Std.U8) (r : Std.U32) (k : List UInt8) : Prop :=
  ∃ o : Std.Usize, mem.off r = ok o ∧ o.val + 9 + uidTl li o.val + uidEl li o.val ≤ li.length ∧
    k = vbytes li (o.val + 1) (8 + uidTl li o.val + uidEl li o.val)

/-- `uid_key`, with the length of the key whenever the key is in range. -/
theorem uid_key_spec2 (hplat : System.Platform.numBits = 64) (s : alloc.vec.Vec Std.U8)
    (o : Std.Usize) (h : o.val < 2^30) :
    mem.uid_key s o ⦃ p n => p.val = o.val + 1 ∧
      (p.val + n.val ≤ s.length → n.val = 8 + uidTl s o.val + uidEl s o.val) ⦄ := by
  unfold mem.uid_key
  have hm := usize_max_of hplat
  step*
  refine ⟨i_post, fun hr => ?_⟩
  have htl : tl.val = uidTl s o.val := by
    simp only [uidTl]
    rw [← i_post, ← i1_post (by omega), toU32_toNat, tl_post, U32.cast_Usize_val_eq]
  have hel : el.val = uidEl s o.val := by
    simp only [uidEl]
    rw [← htl, ← i2_post, ← i3_post, ← i4_post (by omega), toU32_toNat, el_post,
      U32.cast_Usize_val_eq]
  omega

/-- The key of `KeyIn` is what `uid_key` returns. -/
theorem keyIn_uid_key (hplat : System.Platform.numBits = 64) {li : alloc.vec.Vec Std.U8}
    {r : Std.U32} {k : List UInt8} (hk : KeyIn li r k) :
    ∃ o p n : Std.Usize, mem.off r = ok o ∧ mem.uid_key li o = ok (p, n) ∧
      p.val + n.val ≤ li.length ∧ 8 ≤ n.val ∧ vbytes li p.val n.val = k := by
  obtain ⟨o, hof, hin, rfl⟩ := hk
  have ho : o.val = r.val % 2^30 := by
    have := off_spec r; rw [hof, WP.spec_ok] at this; exact this
  have hlt : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
  have hs := uid_key_spec hplat li o hlt
  obtain ⟨⟨p, n⟩, e, hs'⟩ := of_spec hs
  simp only [WP.uncurry'] at hs'
  obtain ⟨hp, hn⟩ := hs'
  have hn' : n.val = 8 + uidTl li o.val + uidEl li o.val := hn (by omega)
  exact ⟨o, p, n, hof, e, by omega, by omega, by rw [hp, hn']⟩

/-- The high half of the fingerprint of a key, which the entries of a table store
    (`index.uid_fp`). -/
def fpHi (k : List UInt8) : Nat := (fpOf k).toNat / 2^32

/-- The table `rt` has the keys `ks` (`KeyIn`), strictly increasing in the key order, and each
    entry stores `fpHi` of its key. -/
def TblSorted (li : alloc.vec.Vec Std.U8) (rt : List (Std.U32 × Std.U32 × Std.U32)) : Prop :=
  ∃ ks : List (List UInt8), List.Forall₂ (fun r k => KeyIn li r.1 k) rt ks ∧
    List.Forall₂ (fun r k => r.2.2.val = fpHi k) rt ks ∧
    ∀ j (h : j + 1 < ks.length), kview ks[j] < kview ks[j + 1]

/-- The entry `y` stores `fpHi` of its key in `lits`, whatever that key is. -/
def FpAt (lits : alloc.vec.Vec Std.U8) (y : Std.U32 × Std.U32 × Std.U32) : Prop :=
  ∀ k, KeyIn lits y.1 k → y.2.2.val = fpHi k

theorem kview_lt_of_fpHi {a b : List UInt8} (h : fpHi a < fpHi b) : kview a < kview b := by
  have : (fpOf a).toNat < (fpOf b).toNat := by
    by_contra hc
    exact absurd (Nat.div_le_div_right (c := 2^32) (Nat.le_of_not_lt hc)) (by unfold fpHi at h; omega)
  simp only [kview]
  exact List.cons_lt_cons_iff.mpr (.inl this)

theorem sorted_lt {ks : List (List UInt8)}
    (hs : ∀ j (h : j + 1 < ks.length), kview ks[j] < kview ks[j + 1]) :
    ∀ {i j : Nat} (hij : i < j) (hj : j < ks.length), kview ks[i] < kview ks[j]
  | _, 0, hij, _ => by omega
  | i, j + 1, hij, hj => by
    have h1 := hs j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with e | e
    · subst e; exact h1
    · exact List.lt_trans (sorted_lt hs e (by omega)) h1

/-- `key_cmp` on two keys in range, of at least 8 bytes. -/
theorem key_cmp_spec (s1 : alloc.vec.Vec Std.U8) (o1 n1 : Std.Usize) (s2 : alloc.vec.Vec Std.U8)
    (o2 n2 : Std.Usize) (h1 : o1.val + n1.val ≤ s1.length) (h18 : 8 ≤ n1.val)
    (h2 : o2.val + n2.val ≤ s2.length) (h28 : 8 ≤ n2.val) :
    index.key_cmp s1 o1 n1 s2 o2 n2 ⦃ r =>
      r.val = cmpN (kview (vbytes s1 o1.val n1.val)) (kview (vbytes s2 o2.val n2.val)) ⦄ := by
  unfold index.key_cmp
  step with fingerprint_spec s1 o1 n1 h1 as ⟨f1, hf1⟩
  step with fingerprint_spec s2 o2 n2 h2 as ⟨f2, hf2⟩
  have hl1 := vbytes_len h1
  have hl2 := vbytes_len h2
  have key : cmpN (kview (vbytes s1 o1.val n1.val)) (kview (vbytes s2 o2.val n2.val)) =
      if f1.val < f2.val then 0 else if f2.val < f1.val then 2 else
      if n1.val < n2.val then 0 else if n2.val < n1.val then 2 else
      cmpN ((words (vbytes s1 o1.val n1.val)).map UInt64.toNat)
        ((words (vbytes s2 o2.val n2.val)).map UInt64.toNat) := by
    simp only [kview, cmpN_cons, hl1, hl2, hf1, hf2]
  simp only [key]
  by_cases c1 : f1 < f2
  · rw [ite_eq_left c1]; simp only [WP.spec_ok]; rw [ite_eq_left (by scalar_tac)]; rfl
  rw [ite_eq_right c1]
  by_cases c2 : f1 > f2
  · rw [ite_eq_left c2]; simp only [WP.spec_ok]; rw [ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac)]; rfl
  rw [ite_eq_right c2]
  by_cases c3 : n1 < n2
  · rw [ite_eq_left c3]; simp only [WP.spec_ok]
    rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac)]; rfl
  rw [ite_eq_right c3]
  by_cases c4 : n1 > n2
  · rw [ite_eq_left c4]; simp only [WP.spec_ok]
    rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac)]; rfl
  rw [ite_eq_right c4]
  have he : n1.val = n2.val := by scalar_tac
  apply WP.spec_mono (words_cmp_spec s1 o1 s2 o2 n1 h1 (by omega) h18)
  intro r hr
  rw [hr, ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac), ite_eq_right (by omega), ite_eq_right (by omega), he]

/-- `fingerprint` does not fail. -/
theorem fingerprint_ok (s : alloc.vec.Vec Std.U8) (o n : Std.Usize) :
    ∃ q, index.fingerprint s o n = ok q := by
  have h : index.fingerprint s o n ⦃ _ => True ⦄ := by
    unfold index.fingerprint
    step*
  obtain ⟨q, e, -⟩ := of_spec h
  exact ⟨q, e⟩

/-- `uid_fp` is `fpHi` of the key `uid_key` reads, when that key is in range. -/
theorem uid_fp_spec (hplat : System.Platform.numBits = 64) (s : alloc.vec.Vec Std.U8)
    (o : Std.Usize) (h : o.val < 2^30) :
    index.uid_fp s o ⦃ f => ∀ p n : Std.Usize, mem.uid_key s o = ok (p, n) →
      p.val + n.val ≤ s.length → f.val = fpHi (vbytes s p.val n.val) ⦄ := by
  unfold index.uid_fp
  obtain ⟨⟨p, n⟩, e, -⟩ := of_spec (uid_key_spec2 hplat s o h)
  simp only [e, bind_ok, uncurry_apply_pair]
  by_cases hin : p.val + n.val ≤ s.length
  · step with fingerprint_spec s p n hin as ⟨q, hq⟩
    step as ⟨i1, h1, _⟩
    intro p' n' e1 e2 _
    subst e1 e2
    simp only [UScalar.cast_val_eq, UScalarTy.numBits, h1, Nat.shiftRight_eq_div_pow, fpHi, ← hq]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by scalar_tac))
  · obtain ⟨q, hq⟩ := fingerprint_ok s p n
    simp only [hq, bind_ok]
    step as ⟨i1, _, _⟩
    intro p' n' e1 e2 h'
    subst e1 e2
    exact absurd h' hin

/-- The bisection between `lo` and `hi`: every key below `lo` is smaller than the query, every
    key from `hi` greater. An entry's stored half (`fpHi` of its key) below or above the query's
    `fa` orders its key below or above the query without reading it. -/
theorem jmp_act_loop_spec (hplat : System.Platform.numBits = 64) (li : alloc.vec.Vec Std.U8)
    (rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32))
    (d : Std.U32) (sa : alloc.vec.Vec Std.U8) (ka na : Std.Usize) (fa : Std.U32)
    (ks : List (List UInt8))
    (hK : List.Forall₂ (fun r k => KeyIn li r.1 k) rt.val ks)
    (hP : List.Forall₂ (fun r k => r.2.2.val = fpHi k) rt.val ks)
    (hs : ∀ j (h : j + 1 < ks.length), kview ks[j] < kview ks[j + 1])
    (hq : ka.val + na.val ≤ sa.length) (hq8 : 8 ≤ na.val)
    (hfa : fa.val = fpHi (vbytes sa ka.val na.val))
    (lo hi : Std.Usize) (hhi : hi.val ≤ ks.length)
    (hL : ∀ j (h : j < ks.length), j < lo.val → kview ks[j] < kview (vbytes sa ka.val na.val))
    (hR : ∀ j (h : j < ks.length), hi.val ≤ j → kview (vbytes sa ka.val na.val) < kview ks[j]) :
    exec.jmp_act_loop li rt d sa ka na fa lo hi ⦃ r =>
      (∃ j, ∃ h : j < ks.length, ∃ h' : j < rt.val.length,
        ks[j] = vbytes sa ka.val na.val ∧ r = (rt.val[j]).2.1) ∨
      ((∀ k ∈ ks, k ≠ vbytes sa ka.val na.val) ∧ r = d) ⦄ := by
  have hlen : rt.val.length = ks.length := hK.length_eq
  rw [exec.jmp_act_loop.eq_1]
  split
  · rename_i hlt
    step as ⟨i, hi'⟩
    step as ⟨i1, hi1⟩
    step as ⟨mid, hmid⟩
    have hm1 : lo.val ≤ mid.val := by scalar_tac
    have hm2 : mid.val < hi.val := by scalar_tac
    have hmK : mid.val < ks.length := by omega
    have hmR : mid.val < rt.val.length := by omega
    step as ⟨rr, t, f, hrt⟩
    have hrt' : rt.val[mid.val] = (rr, t, f) := by
      rw [← hrt]
    have hPm := Forall₂.getElem' hP mid.val hmR hmK
    rw [hrt'] at hPm
    simp only at hPm
    -- the key at `mid` is below the query
    have goLeft : kview ks[mid.val] < kview (vbytes sa ka.val na.val) →
        ∀ lo1 : Std.Usize, lo1.val = mid.val + 1 →
        exec.jmp_act_loop li rt d sa ka na fa lo1 hi ⦃ r =>
          (∃ j, ∃ h : j < ks.length, ∃ h' : j < rt.val.length,
            ks[j] = vbytes sa ka.val na.val ∧ r = (rt.val[j]).2.1) ∨
          ((∀ k ∈ ks, k ≠ vbytes sa ka.val na.val) ∧ r = d) ⦄ := by
      intro hlt' lo1 hlo1
      apply jmp_act_loop_spec hplat li rt d sa ka na fa ks hK hP hs hq hq8 hfa lo1 hi hhi _ hR
      intro j hj hjl
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (hlo1 ▸ hjl)) with e | e
      · subst e; exact hlt'
      · exact List.lt_trans (sorted_lt hs e hmK) hlt'
    -- the key at `mid` is above the query
    have goRight : kview (vbytes sa ka.val na.val) < kview ks[mid.val] →
        exec.jmp_act_loop li rt d sa ka na fa lo mid ⦃ r =>
          (∃ j, ∃ h : j < ks.length, ∃ h' : j < rt.val.length,
            ks[j] = vbytes sa ka.val na.val ∧ r = (rt.val[j]).2.1) ∨
          ((∀ k ∈ ks, k ≠ vbytes sa ka.val na.val) ∧ r = d) ⦄ := by
      intro hgt
      apply jmp_act_loop_spec hplat li rt d sa ka na fa ks hK hP hs hq hq8 hfa lo mid (by omega) hL
      intro j hj hjm
      rcases Nat.eq_or_lt_of_le hjm with e | e
      · subst e; exact hgt
      · exact List.lt_trans hgt (sorted_lt hs e hj)
    split
    · rename_i hf
      step as ⟨lo1, hlo1⟩
      exact goLeft (kview_lt_of_fpHi (by rw [← hPm, ← hfa]; scalar_tac)) lo1 hlo1
    split
    · rename_i _ hf
      exact goRight (kview_lt_of_fpHi (by rw [← hPm, ← hfa]; scalar_tac))
    obtain ⟨o, p, n, hof, hu, hpn, hn8, hk⟩ :=
      keyIn_uid_key hplat (Forall₂.getElem' hK mid.val hmR hmK)
    rw [hrt'] at hof
    simp only [hof, bind_ok, hu]
    step with key_cmp_spec li p n sa ka na hpn hn8 hq hq8 as ⟨c, hc⟩
    rw [hk] at hc
    split
    · rename_i hc1
      have he : kview ks[mid.val] = kview (vbytes sa ka.val na.val) :=
        cmpN_eq_one.mp (by rw [← hc, hc1]; rfl)
      have he' := kview_inj (by rw [← hk, vbytes_len hpn]; exact hn8) he
      simp only [WP.spec_ok]
      exact .inl ⟨mid.val, hmK, hmR, he', by rw [hrt']⟩
    split
    · rename_i _ hc0
      step as ⟨lo1, hlo1⟩
      exact goLeft (cmpN_eq_zero.mp (by rw [← hc, hc0]; rfl)) lo1 hlo1
    split
    · rename_i _ _ hc2
      exact goRight (cmpN_eq_two.mp (by rw [← hc, hc2]; rfl))
    · rename_i hc1 hc0 hc2
      exfalso
      have := cmpN_lt (kview ks[mid.val]) (kview (vbytes sa ka.val na.val))
      have : c.val ≠ 0 := fun e => hc0 (by scalar_tac)
      have : c.val ≠ 1 := fun e => hc1 (by scalar_tac)
      have : c.val ≠ 2 := fun e => hc2 (by scalar_tac)
      omega
  · rename_i hge
    simp only [WP.spec_ok]
    refine .inr ⟨fun k hk => ?_, by simp⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
    by_cases hjl : j < lo.val
    · exact kview_ne (hL j hj hjl)
    · exact (kview_ne (hR j hj (by scalar_tac))).symm
termination_by hi.val - lo.val
decreasing_by all_goals scalar_decr_tac

/-- The UTF-8 type name of a UID in memory has fewer than `2^32` bytes. -/
theorem mcorr_uid_tl {m : Mem} {u : EntityUID} {a : UInt32}
    (h : MCorr m (.prim (.entityUID u)) a) : (utf8 (encName u.ty)).length < 2^32 := by
  simp only [MCorr, MUidAt] at h
  obtain ⟨_, _, htl, _⟩ := h
  rw [← htl]
  exact UInt32.toNat_lt _

/-- Two UIDs in memory with the same key bytes are equal. -/
theorem ukb_eq {m m' : Mem} {u v : EntityUID} {a b : UInt32}
    (hu : MCorr m (.prim (.entityUID u)) a) (hv : MCorr m' (.prim (.entityUID v)) b)
    (h : ukb u = ukb v) : u = v := by
  obtain ⟨e1, e2⟩ := uidKeyBytes_inj (mcorr_uid_tl hu) (mcorr_uid_tl hv) h
  have := encName_inj e1
  cases u; cases v; simp_all

/-- The key of an entry whose literal is the UID `w` in the literal segment is the key bytes
    of `w`. -/
theorem keyIn_uid (hplat : System.Platform.numBits = 64) {st rq li wk : alloc.vec.Vec Std.U8}
    {r : Std.U32} {k : List UInt8} {w : EntityUID} (hk : KeyIn li r k) (hseg : r.val / 2^30 = 2)
    (hm : MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID w)) (toU32 r)) : k = ukb w := by
  obtain ⟨o, p, n, hof, hu, -, -, hkv⟩ := keyIn_uid_key hplat hk
  have ho : o.val = r.val % 2^30 := by
    have := off_spec r; rw [hof, WP.spec_ok] at this; exact this
  have hs : segOf st rq li wk r = li := by
    unfold segOf
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hseg]
  have := uid_key_at st rq li wk hplat r o w ho hm
  rw [hs, hu, WP.spec_ok] at this
  simp only [WP.uncurry'] at this
  obtain ⟨-, e⟩ := this
  rw [← hkv, e]

/-- On a table whose literals are UIDs in memory, the target `actTarget` finds is the target of
    an entry whose key is the action's, or the default when no entry's key is. -/
theorem act_match (hplat : System.Platform.numBits = 64) {st rq li wk : alloc.vec.Vec Std.U8}
    {lits : Array Cedarx.Lit} {la : Array UInt32}
    (hlits : ∀ (l : Nat) (lit : Cedarx.Lit), lits[l]? = some lit →
      ∃ a, la[l]? = some a ∧ OCorr (Mem.ofVecs st rq li wk) (Cedarx.Simulate.litValue lit) a)
    (a : EntityUID) {ra : UInt32} (hra : MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID a)) ra) :
    ∀ (tbl : List (Nat × Nat)) (rtl : List (Std.U32 × Std.U32 × Std.U32)) (ks : List (List UInt8)) (d t : Nat),
      List.Forall₂ (fun e r => la[e.1]? = some (toU32 r.1) ∧ r.2.1.val = e.2 ∧ r.1.val / 2^30 = 2)
        tbl rtl →
      List.Forall₂ (fun r k => KeyIn li r.1 k) rtl ks →
      Cedarx.InstrSem.actTarget lits a tbl d = some t →
      (∃ j, ∃ h : j < ks.length, ∃ h' : j < rtl.length, ks[j] = ukb a ∧ t = (rtl[j]).2.1.val) ∨
      ((∀ k ∈ ks, k ≠ ukb a) ∧ t = d)
  | [], [], [], d, t, .nil, .nil, h => by
    simp only [Cedarx.InstrSem.actTarget, Option.some.injEq] at h
    exact .inr ⟨by simp, h.symm⟩
  | (l, t') :: tbl, r :: rtl, k :: ks, d, t, .cons ⟨hla, hrt, hseg⟩ hF, .cons hk hG, h => by
    simp only [Cedarx.InstrSem.actTarget] at h
    cases hl : lits[l]? with
    | none => simp [hl] at h
    | some lit =>
      cases lit with
      | str _ => simp [hl] at h
      | ip _ => simp [hl] at h
      | uid w =>
        simp only [hl] at h
        obtain ⟨a', ha', hoc⟩ := hlits l _ hl
        rw [hla] at ha'
        cases ha'
        have hmw := hoc.mcorr
        simp only [Cedarx.Simulate.litValue] at hmw
        have hkw : k = ukb w := keyIn_uid hplat hk hseg hmw
        by_cases hwa : w = a
        · subst hwa
          simp only [↓reduceIte, Option.some.injEq] at h
          exact .inl ⟨0, by simp, by simp, by simpa using hkw, by simp [← h, hrt]⟩
        · simp only [hwa, ↓reduceIte] at h
          rcases act_match hplat hlits a hra tbl rtl ks d t hF hG h with
            ⟨j, hj, hj', e1, e2⟩ | ⟨hn, e⟩
          · exact .inl ⟨j + 1, by simp; omega, by simp; omega, by simpa using e1, by simpa using e2⟩
          · refine .inr ⟨fun k' hk' => ?_, e⟩
            rcases List.mem_cons.1 hk' with rfl | hk'
            · rw [hkw]; exact fun e => hwa (ukb_eq hmw hra e)
            · exact hn k' hk'

/-- `jmp_act` on the action `u` in memory: the target of the entry whose key is `u`'s, or the
    default when no entry's key is. -/
theorem jmp_act_spec (hplat : System.Platform.numBits = 64) (st rq li wk : alloc.vec.Vec Std.U8)
    (a : Std.U32) (u : EntityUID)
    (hm : MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) (toU32 a))
    (rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (d : Std.U32) (ks : List (List UInt8))
    (hK : List.Forall₂ (fun r k => KeyIn li r.1 k) rt.val ks)
    (hP : List.Forall₂ (fun r k => r.2.2.val = fpHi k) rt.val ks)
    (hs : ∀ j (h : j + 1 < ks.length), kview ks[j] < kview ks[j + 1]) :
    exec.jmp_act st rq li wk a rt d ⦃ r =>
      (∃ j, ∃ h : j < ks.length, ∃ h' : j < rt.val.length, ks[j] = ukb u ∧ r = (rt.val[j]).2.1) ∨
      ((∀ k ∈ ks, k ≠ ukb u) ∧ r = d) ⦄ := by
  have hlen : rt.val.length = ks.length := hK.length_eq
  unfold exec.jmp_act
  step with seg_spec st rq li wk a as ⟨sa, hsa⟩
  step as ⟨o, ho⟩
  subst hsa
  have hlt : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
  obtain ⟨⟨ka, na⟩, eu, hka⟩ := of_spec (uid_key_at st rq li wk hplat a o u ho hm)
  simp only [WP.uncurry'] at hka
  simp only [eu, bind_ok, uncurry_apply_pair]
  obtain ⟨hq, hkb⟩ := hka
  have hq8 : 8 ≤ na.val := by
    have := ukb_length u
    rw [← vbytes_len hq, hkb]; exact this
  step with uid_fp_spec hplat (segOf st rq li wk a) o hlt as ⟨fa, hfa⟩
  have hfa' := hfa ka na eu hq
  apply WP.spec_mono (jmp_act_loop_spec hplat li rt d (segOf st rq li wk a) ka na fa ks hK hP hs
    hq hq8 hfa' 0#usize (alloc.vec.Vec.len rt) (by simp [alloc.vec.Vec.len, hlen])
    (by intro j _ hj; simp at hj)
    (by intro j hj hle; simp [alloc.vec.Vec.len] at hle; omega))
  intro r hr
  rw [hkb] at hr
  exact hr

/-- The target of the table of `jmpact`, whose search `jmp_act_spec` returns, is the one
    `InstrSem.actTarget` finds. -/
theorem jmp_target_eq (hplat : System.Platform.numBits = 64) {st rq li wk : alloc.vec.Vec Std.U8}
    {lits : Array Cedarx.Lit} {la : Array UInt32}
    (hlits : ∀ (l : Nat) (lit : Cedarx.Lit), lits[l]? = some lit →
      ∃ a, la[l]? = some a ∧ OCorr (Mem.ofVecs st rq li wk) (Cedarx.Simulate.litValue lit) a)
    (u : EntityUID) {ra : UInt32} (hra : MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) ra)
    (tbl : List (Nat × Nat)) (rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (rd : Std.U32)
    (ks : List (List UInt8)) (t : Nat)
    (hF : List.Forall₂ (fun e r => la[e.1]? = some (toU32 r.1) ∧ r.2.1.val = e.2 ∧ r.1.val / 2^30 = 2)
      tbl rt.val)
    (hK : List.Forall₂ (fun r k => KeyIn li r.1 k) rt.val ks)
    (hs : ∀ j (h : j + 1 < ks.length), kview ks[j] < kview ks[j + 1])
    (ht : Cedarx.InstrSem.actTarget lits u tbl rd.val = some t) (r : Std.U32)
    (hr : (∃ j, ∃ h : j < ks.length, ∃ h' : j < rt.val.length, ks[j] = ukb u ∧ r = (rt.val[j]).2.1) ∨
      ((∀ k ∈ ks, k ≠ ukb u) ∧ r = rd)) : r.val = t := by
  have hm := act_match hplat hlits u hra tbl rt.val ks rd.val t hF hK ht
  rcases hr with ⟨j, hj, hj', e1, e2⟩ | ⟨hn, e⟩
  · rcases hm with ⟨j', hj2, hj2', e1', e2'⟩ | ⟨hn', _⟩
    · have hjj : j = j' := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact kview_ne (sorted_lt hs h hj2) (e1.trans e1'.symm)
        · exact kview_ne (sorted_lt hs h hj) (e1'.trans e1.symm)
      subst hjj; rw [e2, e2']
    · exact absurd e1 (hn' _ (List.getElem_mem _))
  · rcases hm with ⟨j', hj2, hj2', e1', e2'⟩ | ⟨hn', e'⟩
    · exact absurd e1' (hn _ (List.getElem_mem _))
    · rw [e, e']

/-- The simulation obligation of `jmpact`, for tables whose entries are the literals of the
    abstract table (`la`) in the literal segment, with the abstract targets, and sorted. -/
theorem stepSim_jmpAct (hplat : System.Platform.numBits = 64) (tbl : List (Nat × Nat))
    (rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (rd : Std.U32) :
    StepSimW (fun li la =>
      List.Forall₂ (fun e r => la[e.1]? = some (toU32 r.1) ∧ r.2.1.val = e.2 ∧ r.1.val / 2^30 = 2)
        tbl rt.val ∧ TblSorted li rt.val)
      (.jmpAct .action tbl rd.val) (.JmpAct rt rd) := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp hW hE hop hwf hrel hnf
  obtain ⟨hF, ks, hK, hP, hs⟩ := hW
  rw [exec.exec_step, idx_some hop, bind_ok]
  cases ht : Cedarx.InstrSem.actTarget env.lits env.req.action tbl rd.val with
  | none => exfalso; apply hnf; simp [Cedarx.InstrSem.exec1, Cedarx.varUid, ht]
  | some t =>
  have hra := hE.action.mcorr
  apply WP.spec_bind (jmp_act_spec hplat st rq p.lits wk vars.action env.req.action hra rt rd ks hK hP hs)
  intro r hr
  have hrt : r.val = t := jmp_target_eq hplat hE.lits env.req.action hra tbl rt rd ks t hF hK hs ht r hr
  obtain ⟨hpc, hsp, hle, hst⟩ := hrel
  simp only [lift, bind_ok, WP.spec_ok, Cedarx.InstrSem.exec1, Cedarx.varUid, ht, StepR]
  exact ⟨⟨by rw [U32.cast_Usize_val_eq, hrt], hsp, hle, hst⟩, grows_same⟩

/-- `jmp_uid` on the UID `u` of the variable `v` (the principal or the resource) in memory:
    `jmp_act`'s result. -/
theorem jmp_uid_spec (hplat : System.Platform.numBits = 64) (st rq li wk : alloc.vec.Vec Std.U8)
    (vars : exec.Vars) (v : prog.Var) (a : Std.U32) (ha : (v = .Principal ∧ a = vars.principal) ∨
      (v = .Resource ∧ a = vars.resource)) (u : EntityUID)
    (hm : MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) (toU32 a))
    (rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (d : Std.U32) (ks : List (List UInt8))
    (hK : List.Forall₂ (fun r k => KeyIn li r.1 k) rt.val ks)
    (hP : List.Forall₂ (fun r k => r.2.2.val = fpHi k) rt.val ks)
    (hs : ∀ j (h : j + 1 < ks.length), kview ks[j] < kview ks[j + 1]) :
    exec.jmp_uid st rq li wk vars v rt d ⦃ r =>
      (∃ j, ∃ h : j < ks.length, ∃ h' : j < rt.val.length, ks[j] = ukb u ∧ r = (rt.val[j]).2.1) ∨
      ((∀ k ∈ ks, k ≠ ukb u) ∧ r = d) ⦄ := by
  unfold exec.jmp_uid
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact jmp_act_spec hplat st rq li wk _ u hm rt d ks hK hP hs
  · exact jmp_act_spec hplat st rq li wk _ u hm rt d ks hK hP hs

/-- The simulation obligation of `jmpuid` on the principal or the resource. -/
theorem stepSim_jmpUid (hplat : System.Platform.numBits = 64) (v : prog.Var)
    (hv : v = .Principal ∨ v = .Resource) (tbl : List (Nat × Nat))
    (rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (rd : Std.U32) :
    StepSimW (fun li la =>
      List.Forall₂ (fun e r => la[e.1]? = some (toU32 r.1) ∧ r.2.1.val = e.2 ∧ r.1.val / 2^30 = 2)
        tbl rt.val ∧ TblSorted li rt.val)
      (.jmpAct (toVar v) tbl rd.val) (.JmpUid v rt rd) := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp hW hE hop hwf hrel hnf
  obtain ⟨hF, ks, hK, hP, hs⟩ := hW
  rw [exec.exec_step, idx_some hop, bind_ok]
  -- the UID of the variable, and its address
  obtain ⟨u, a, hu, hadr, hra⟩ : ∃ (u : EntityUID) (a : Std.U32), Cedarx.varUid env.req (toVar v) = some u ∧
      ((v = .Principal ∧ a = vars.principal) ∨ (v = .Resource ∧ a = vars.resource)) ∧
      MCorr (Mem.ofVecs st rq p.lits wk) (.prim (.entityUID u)) (toU32 a) := by
    rcases hv with rfl | rfl
    · exact ⟨env.req.principal, vars.principal, rfl, .inl ⟨rfl, rfl⟩, hE.principal.mcorr⟩
    · exact ⟨env.req.resource, vars.resource, rfl, .inr ⟨rfl, rfl⟩, hE.resource.mcorr⟩
  cases ht : Cedarx.InstrSem.actTarget env.lits u tbl rd.val with
  | none => exfalso; apply hnf; simp [Cedarx.InstrSem.exec1, hu, ht]
  | some t =>
  apply WP.spec_bind (jmp_uid_spec hplat st rq p.lits wk vars v a hadr u hra rt rd ks hK hP hs)
  intro r hr
  have hrt : r.val = t := jmp_target_eq hplat hE.lits u hra tbl rt rd ks t hF hK hs ht r hr
  obtain ⟨hpc, hsp, hle, hst⟩ := hrel
  simp only [lift, bind_ok, WP.spec_ok, Cedarx.InstrSem.exec1, hu, ht, StepR]
  exact ⟨⟨by rw [U32.cast_Usize_val_eq, hrt], hsp, hle, hst⟩, grows_same⟩

/-! ### The check of the decoder, and the literal segment growing after it -/

/-- `act_sorted` from entry `i`, with the keys `ks` of the entries before it, on a table whose
    entries store `fpHi` of their keys (`FpAt`, from `rd_table`). -/
theorem act_sorted_loop_spec (hplat : System.Platform.numBits = 64) (lits : alloc.vec.Vec Std.U8)
    (rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (hfp : ∀ y ∈ rt.val, FpAt lits y) :
    ∀ (i : Std.Usize) (ks : List (List UInt8)), i.val ≤ rt.val.length → ks.length = i.val →
      (∀ j (h : j < ks.length) (h' : j < rt.val.length), KeyIn lits (rt.val[j]).1 ks[j]) →
      (∀ j (h : j + 1 < ks.length), kview ks[j] < kview ks[j + 1]) →
      decode.act_sorted_loop lits rt i ⦃ b => b = true → TblSorted lits rt.val ⦄ := by
  intro i ks hi hks hK hs
  rw [decode.act_sorted_loop.eq_1]
  split
  · rename_i hlt
    have hil : i.val < rt.val.length := by simpa [alloc.vec.Vec.len] using hlt
    step as ⟨a, x, fa, hax⟩
    have hax' : rt.val[i.val] = (a, x, fa) := by
      rw [← hax]
    obtain ⟨o, hof, ho⟩ := off_eq a
    simp only [hof, bind_ok]
    have hlt30 : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
    obtain ⟨⟨ka, na⟩, eu, hu⟩ := of_spec (uid_key_spec2 hplat lits o hlt30)
    simp only [WP.uncurry'] at hu
    obtain ⟨hka, hna⟩ := hu
    simp only [eu, bind_ok, uncurry_apply_pair]
    split
    · simp only [WP.spec_ok]; intro h; cases h
    split
    · simp only [WP.spec_ok]; intro h; cases h
    step as ⟨i5, hi5⟩
    split
    · simp only [WP.spec_ok]; intro h; cases h
    rename_i h8 hk1 hk2
    have hin : ka.val + na.val ≤ lits.length := by
      simp [alloc.vec.Vec.len] at hk1 hk2 hi5; scalar_tac
    have hn' := hna hin
    have hkey : KeyIn lits a (vbytes lits ka.val na.val) :=
      ⟨o, hof, by omega, by rw [hka, hn']⟩
    have hfa : fa.val = fpHi (vbytes lits ka.val na.val) := by
      have := hfp _ (List.mem_of_getElem hax') _ hkey
      simpa using this
    have hK' : ∀ j (h : j < (ks ++ [vbytes lits ka.val na.val]).length) (h' : j < rt.val.length),
        KeyIn lits (rt.val[j]).1 (ks ++ [vbytes lits ka.val na.val])[j] := by
      intro j h h'
      by_cases hj : j < ks.length
      · rw [List.getElem_append_left hj]; exact hK j hj h'
      · have : j = ks.length := by simp at h; omega
        subst this
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        have : ks.length = i.val := hks
        simp only [this, hax']; exact hkey
    split
    · rename_i hpos
      step as ⟨i6, hi6⟩
      step as ⟨c, y, fc, hcy⟩
      have hi6v : i6.val = i.val - 1 := by scalar_tac
      have hcy' : rt.val[i6.val] = (c, y, fc) := by
        rw [← hcy]
      have hprev : i6.val < ks.length := by scalar_tac
      have hKp := hK i6.val hprev (by omega)
      have hfc : fc.val = fpHi ks[i6.val] := by
        have := hfp _ (List.mem_of_getElem hcy') _ (by rw [hcy'] at hKp; exact hKp)
        simpa using this
      have hnext : ∀ (hlt' : kview ks[i6.val] < kview (vbytes lits ka.val na.val)) (i9 : Std.Usize),
          i9.val = i.val + 1 →
          decode.act_sorted_loop lits rt i9 ⦃ b => b = true → TblSorted lits rt.val ⦄ := by
        intro hlt' i9 hi9
        apply act_sorted_loop_spec hplat lits rt hfp i9 (ks ++ [vbytes lits ka.val na.val])
          (by scalar_tac) (by simp; scalar_tac) hK'
        intro j hj
        by_cases hjk : j + 1 < ks.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hjk]; exact hs j hjk
        · have : j = i6.val := by simp at hj; omega
          subst this
          rw [List.getElem_append_left hprev, List.getElem_append_right (by omega)]
          simpa using hlt'
      split
      · obtain ⟨o', p', n', hof', hu', hpn', hn8', hkv'⟩ := keyIn_uid_key hplat hKp
        rw [hcy'] at hof'
        simp only [hof', bind_ok, hu', uncurry_apply_pair]
        step with key_cmp_spec lits p' n' lits ka na hpn' hn8' hin (by omega) as ⟨c8, hc8⟩
        split
        · simp only [WP.spec_ok]; intro h; cases h
        rename_i hc0
        have hlt' : kview ks[i6.val] < kview (vbytes lits ka.val na.val) := by
          rw [← hkv']; exact cmpN_eq_zero.mp (by rw [← hc8]; scalar_tac)
        step as ⟨i9, hi9⟩
        exact hnext hlt' i9 (by scalar_tac)
      · rename_i hfl
        have hlt' : kview ks[i6.val] < kview (vbytes lits ka.val na.val) :=
          kview_lt_of_fpHi (by rw [← hfc, ← hfa]; scalar_tac)
        step as ⟨i9, hi9⟩
        exact hnext hlt' i9 (by scalar_tac)
    · rename_i hz
      step as ⟨i6, hi6⟩
      apply act_sorted_loop_spec hplat lits rt hfp i6 (ks ++ [vbytes lits ka.val na.val])
        (by scalar_tac) (by simp; scalar_tac) hK'
      intro j hj
      have : i.val = 0 := by scalar_tac
      simp at hj; omega
  · rename_i hge
    simp only [WP.spec_ok]
    intro _
    have hl : rt.val.length = ks.length := by simp [alloc.vec.Vec.len] at hge; scalar_tac
    have hK2 : List.Forall₂ (fun r k => KeyIn lits r.1 k) rt.val ks :=
      List.forall₂_iff_get.mpr ⟨hl, fun j h1 h2 => by simpa using hK j h2 h1⟩
    refine ⟨ks, hK2, List.forall₂_iff_get.mpr ⟨hl, fun j h1 h2 => ?_⟩, hs⟩
    exact hfp _ (List.getElem_mem _) _ (by simpa using hK j h2 h1)
termination_by i => rt.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem act_sorted_spec (hplat : System.Platform.numBits = 64) (lits : alloc.vec.Vec Std.U8)
    (rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (hfp : ∀ y ∈ rt.val, FpAt lits y) :
    decode.act_sorted lits rt ⦃ b => b = true → TblSorted lits rt.val ⦄ :=
  act_sorted_loop_spec hplat lits rt hfp 0#usize [] (by simp) (by simp) (by simp) (by simp)

theorem readU32_prefix {s s' : alloc.vec.Vec Std.U8} (hp : s.val <+: s'.val) {k : Nat}
    (hk : k + 4 ≤ s.length) : readU32 (toBytes s') k = readU32 (toBytes s) k := by
  have hl : s.length ≤ s'.length := by simpa [alloc.vec.Vec.length] using hp.length_le
  have e : ∀ j, j < s.length → (toBytes s').get! j = (toBytes s).get! j := by
    intro j hj
    rw [toBytes_get! s' j (by omega), toBytes_get! s j hj]
    congr 1
    exact (hp.getElem (by simpa [alloc.vec.Vec.length] using hj)).symm
  simp only [readU32, e k (by omega), e (k + 1) (by omega), e (k + 2) (by omega),
    e (k + 3) (by omega)]

theorem vbytes_prefix {s s' : alloc.vec.Vec Std.U8} (hp : s.val <+: s'.val) {o n : Nat}
    (h : o + n ≤ s.length) : vbytes s' o n = vbytes s o n := by
  obtain ⟨t, ht⟩ := hp
  simp only [alloc.vec.Vec.length] at h
  simp only [vbytes, ← ht]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem keyIn_mono {s s' : alloc.vec.Vec Std.U8} (hp : s.val <+: s'.val) {r : Std.U32}
    {k : List UInt8} (h : KeyIn s r k) : KeyIn s' r k := by
  obtain ⟨o, hof, hin, rfl⟩ := h
  have hl : s.length ≤ s'.length := by simpa [alloc.vec.Vec.length] using hp.length_le
  have htl : uidTl s' o.val = uidTl s o.val := by
    simp only [uidTl]; rw [readU32_prefix hp (by omega)]
  have hel : uidEl s' o.val = uidEl s o.val := by
    simp only [uidEl, htl]; rw [readU32_prefix hp (by simp only [uidTl] at hin ⊢; omega)]
  refine ⟨o, hof, by rw [htl, hel]; omega, ?_⟩
  rw [htl, hel, vbytes_prefix hp (by omega)]

theorem TblSorted.mono {s s' : alloc.vec.Vec Std.U8} (hp : s.val <+: s'.val)
    {rt : List (Std.U32 × Std.U32 × Std.U32)} (h : TblSorted s rt) : TblSorted s' rt := by
  obtain ⟨ks, hK, hP, hs⟩ := h
  exact ⟨ks, hK.imp (fun _ _ h => keyIn_mono hp h), hP, hs⟩

end KernelProofs.JmpAct
