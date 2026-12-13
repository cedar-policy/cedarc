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

import CedarzProofs.Terms

/-!
# Hashes of values

The kernel hashes a literal by the value it holds (`term::vhash_at`), so that equal values in
different places, or in a working arena that grew, get one hash. `H v` is that hash as a
function of the Cedar value: a set adds the hashes of its elements (in any order), a record
mixes its fields in order. `vhash_at_spec` says the kernel computes `H v` at every address that
holds the canonical value `v`.
-/

open Aeneas Aeneas.Std Result
open cedarz_kernel cedarx_kernel
open Cedar.Spec Cedar.Data
open Cedarz (Term)
open Cedarx Cedarx.Packed
open KernelProofs

namespace CedarzProofs

/-- The value of a computation that returns one. -/
def valOf {α : Type} [Inhabited α] (m : Std.Result α) : α :=
  match m.match with
  | .ok r => r
  | _ => default

theorem valOf_ok {α : Type} [Inhabited α] {m : Std.Result α} {r : α} (h : m = ok r) : valOf m = r := by
  subst h; simp [valOf, Result.match.ok]

/-- A total computation returns its `valOf`. -/
theorem spec_valOf {α : Type} [Inhabited α] {m : Std.Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    m = ok (valOf m) ∧ P (valOf m) := by
  obtain ⟨r, hr, hp⟩ := spec_exists h
  rw [valOf_ok hr]; exact ⟨hr, hp⟩

theorem mix_total (h x : Std.U64) : term.mix h x ⦃ _ => True ⦄ := by
  unfold term.mix
  step*

/-- `mix` as a function. -/
noncomputable def mixL (h x : Std.U64) : Std.U64 := valOf (term.mix h x)

@[step]
theorem mix_spec (h x : Std.U64) : term.mix h x ⦃ r => r = mixL h x ⦄ := by
  rw [(spec_valOf (mix_total h x)).1]; simp [mixL]

/-! ### Bytes -/

theorem rd_u8_in (s : alloc.vec.Vec Std.U8) (p : Std.Usize) (h : p.val < s.val.length) :
    mem.rd_u8 s p = ok (s.val[p.val]) := by
  unfold mem.rd_u8
  simp only [(lt_len s p).mpr h, ↓reduceIte, index_ok s p h]

/-- One step of `bytes_hash`. -/
noncomputable def hstep (r : Std.U64) (b : Std.U8) : Std.U64 := mixL r (UScalar.cast .U64 b)

/-- `bytes_hash` on the bytes `bs`, whose count is `n`. -/
noncomputable def bytesHashL (h : Std.U64) (n : Std.Usize) (bs : List Std.U8) : Std.U64 :=
  bs.foldl hstep (mixL h (UScalar.cast .U64 n))

theorem bytes_hash_loop_spec (s : alloc.vec.Vec Std.U8) (o n : Std.Usize)
    (hn : o.val + n.val ≤ s.val.length) :
    ∀ (k : Nat) (i : Std.Usize) (r : Std.U64), n.val - i.val = k → i.val ≤ n.val →
      term.bytes_hash_loop s o n r i ⦃ r' =>
        r' = ((s.val.drop (o.val + i.val)).take (n.val - i.val)).foldl hstep r ⦄ := by
  have hmax : s.val.length ≤ Usize.max := s.property
  intro k
  induction k with
  | zero =>
    intro i r hk hi
    rw [term.bytes_hash_loop]
    have : ¬ i < n := by rw [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [show n.val - i.val = 0 by omega]; simp
  | succ k ih =>
    intro i r hk hi
    rw [term.bytes_hash_loop]
    have hlt : i < n := by rw [UScalar.lt_equiv]; omega
    simp only [hlt, ↓reduceIte]
    have hM : (core.num.Usize.MAX).val = Usize.max := by simp [core.num.Usize.MAX]
    step as ⟨i1, hi1⟩
    have hle : o ≤ i1 := by rw [UScalar.le_equiv]; omega
    simp only [hle, ↓reduceIte]
    step as ⟨p, hp⟩
    have hp' : p.val < s.val.length := by omega
    rw [rd_u8_in s p hp', bind_ok]
    simp only [lift, bind_ok]
    step as ⟨r1, hr1⟩
    step as ⟨i4, hi4⟩
    apply WP.spec_mono (ih i4 r1 (by omega) (by omega))
    intro r' hr'
    rw [hr', hr1]
    have e : (s.val.drop (o.val + i.val)).take (n.val - i.val) =
        s.val[p.val] :: (s.val.drop (o.val + i4.val)).take (n.val - i4.val) := by
      rw [show n.val - i.val = (n.val - i4.val) + 1 by omega, List.drop_eq_getElem_cons
        (show o.val + i.val < s.val.length by omega)]
      simp only [List.take_succ_cons]
      congr 2
      · simp [hp]
      · congr 1; omega
    rw [e]; rfl

theorem bytes_hash_spec (h : Std.U64) (s : alloc.vec.Vec Std.U8) (o n : Std.Usize)
    (hn : o.val + n.val ≤ s.val.length) :
    term.bytes_hash h s o n ⦃ r => r = bytesHashL h n ((s.val.drop o.val).take n.val) ⦄ := by
  unfold term.bytes_hash
  simp only [lift, bind_ok]
  step as ⟨r, hr⟩
  apply WP.spec_mono (bytes_hash_loop_spec s o n hn _ 0#usize r rfl (by simp))
  intro r' hr'
  rw [hr', hr]; simp [bytesHashL]

end CedarzProofs

namespace CedarzProofs

/-! ### `H`, the hash of a value -/

def ofU8 (b : UInt8) : Std.U8 := ⟨b.toBitVec⟩

theorem ofU8_toU8 (x : Std.U8) : ofU8 (toU8 x) = x := rfl

theorem map_ofU8 {xs : List Std.U8} {bs : List UInt8} (h : xs.map toU8 = bs) :
    xs = bs.map ofU8 := by
  subst h; simp [Function.comp_def, ofU8_toU8]

/-- A length as a `u64`. -/
def lenU64 (k : Nat) : Std.U64 := ⟨BitVec.ofNat 64 k⟩

/-- The hash of a list of bytes, from `h`: the length, then each byte. -/
noncomputable def bytesH (h : Std.U64) (bs : List UInt8) : Std.U64 :=
  (bs.map ofU8).foldl hstep (mixL h (lenU64 bs.length))

def tag64 (t : Std.U8) : Std.U64 := UScalar.cast .U64 t

/-- The wrapping sum of a list. -/
def sumH (l : List Std.U64) : Std.U64 := l.foldl core.num.U64.wrapping_add 0#u64

mutual
/-- The hash of a value, as `vhash_at` computes it at an address that holds it. -/
noncomputable def H : Value → Std.U64
  | .prim (.bool b) => mixL (tag64 mem.TAG_BOOL) (if b then 1#u64 else 0#u64)
  | .prim (.int i) => mixL (tag64 mem.TAG_INT) ⟨i.toUInt64.toBitVec⟩
  | .prim (.string s) => bytesH (tag64 mem.TAG_STR) (utf8 s)
  | .prim (.entityUID u) => bytesH (tag64 mem.TAG_UID) (uidKeyBytes (encName u.ty) u.eid)
  | .ext (.ipaddr ip) => bytesH (tag64 mem.TAG_IP) (ipBytes ip)
  | .ext (.decimal d) => mixL (tag64 mem.TAG_DEC) ⟨d.toUInt64.toBitVec⟩
  | .ext (.datetime d) => mixL (tag64 mem.TAG_DT) ⟨d.val.toUInt64.toBitVec⟩
  | .ext (.duration d) => mixL (tag64 mem.TAG_DUR) ⟨d.val.toUInt64.toBitVec⟩
  | .set (.mk vs) => mixL (mixL (tag64 mem.TAG_SET) (lenU64 vs.length)) (sumH (Hs vs))
  | .record (.mk kvs) => Hf kvs (mixL (tag64 mem.TAG_REC) (lenU64 kvs.length))

/-- The hashes of a list of values. -/
noncomputable def Hs : List Value → List Std.U64
  | [] => []
  | v :: vs => H v :: Hs vs

/-- The hash of the fields of a record, in order, from `h`. -/
noncomputable def Hf : List (Attr × Value) → Std.U64 → Std.U64
  | [], h => h
  | (k, v) :: kvs, h => Hf kvs (mixL (bytesH h (utf8 k)) (H v))
end

/-- The hash of a number, from the cell that holds it. -/
theorem H_cellR_num {M : KernelProofs.Mem} {v : Value} {c : prog.Cell} {i : Int64}
    (hi : numOf v = some i) (h : CellR M v c) : H v = mixL (UScalar.cast .U64 c.tag) c.pay := by
  rcases v with ⟨q⟩ | _ | _ | ⟨x⟩
  all_goals (try cases q) <;> (try cases x)
  all_goals simp [numOf] at hi
  all_goals
    obtain ⟨h1, h2⟩ := h
    have ep : c.pay = ⟨(toU64 c.pay).toBitVec⟩ := by rcases c.pay with ⟨bv⟩; rfl
    rw [ep, h2]
    first
      | (have et : c.tag = mem.TAG_INT := UScalar.eq_of_val_eq (by rw [h1]; simp [mem.TAG_INT])
         rw [et]; rfl)
      | (have et : c.tag = mem.TAG_DEC := UScalar.eq_of_val_eq (by rw [h1]; simp [mem.TAG_DEC])
         rw [et]; rfl)
      | (have et : c.tag = mem.TAG_DT := UScalar.eq_of_val_eq (by rw [h1]; simp [mem.TAG_DT])
         rw [et]; rfl)
      | (have et : c.tag = mem.TAG_DUR := UScalar.eq_of_val_eq (by rw [h1]; simp [mem.TAG_DUR])
         rw [et]; rfl)

theorem Hs_eq : ∀ vs : List Value, Hs vs = vs.map H
  | [] => by simp [Hs]
  | v :: vs => by simp [Hs, Hs_eq vs]

theorem Hf_eq : ∀ (kvs : List (Attr × Value)) (h : Std.U64),
    Hf kvs h = kvs.foldl (fun h kv => mixL (bytesH h (utf8 kv.1)) (H kv.2)) h
  | [], h => by simp [Hf]
  | (k, v) :: kvs, h => by simp [Hf, Hf_eq kvs]

theorem H_record (kvs : List (Attr × Value)) :
    H (.record (.mk kvs)) = kvs.foldl (fun h kv => mixL (bytesH h (utf8 kv.1)) (H kv.2))
      (mixL (tag64 mem.TAG_REC) (lenU64 kvs.length)) := by
  simp only [H, Hf_eq]

theorem H_set (vs : List Value) :
    H (.set (.mk vs)) = mixL (mixL (tag64 mem.TAG_SET) (lenU64 vs.length)) (sumH (vs.map H)) := by
  simp only [H, Hs_eq]

end CedarzProofs

namespace CedarzProofs

/-! ### `vhash_at` computes `H` -/

section VHash
variable (m : term.Mem) (wk : alloc.vec.Vec Std.U8)

/-- The tag the kernel reads at `a`. -/
theorem tag_read {a : Std.U32} {t : Std.U8} {o : Std.Usize}
    (ho : o.val = a.val % 2^30)
    (ht : toU8 t = readU8 (toBytes (segOf m.st m.rq m.li wk a)) o.val) :
    toU8 t = (memOf m wk).tag (toU32 a) := by
  rw [ht, ho, tag_ofVecs]

theorem tags_ne : mem.TAG_BOOL ≠ mem.TAG_INT ∧ mem.TAG_BOOL ≠ mem.TAG_STR ∧
    mem.TAG_BOOL ≠ mem.TAG_UID ∧ mem.TAG_BOOL ≠ mem.TAG_IP ∧ mem.TAG_BOOL ≠ mem.TAG_SET ∧
    mem.TAG_BOOL ≠ mem.TAG_REC ∧ mem.TAG_INT ≠ mem.TAG_STR ∧ mem.TAG_INT ≠ mem.TAG_UID ∧
    mem.TAG_INT ≠ mem.TAG_IP ∧ mem.TAG_INT ≠ mem.TAG_SET ∧ mem.TAG_INT ≠ mem.TAG_REC ∧
    mem.TAG_STR ≠ mem.TAG_UID ∧ mem.TAG_STR ≠ mem.TAG_IP ∧ mem.TAG_STR ≠ mem.TAG_SET ∧
    mem.TAG_STR ≠ mem.TAG_REC ∧ mem.TAG_UID ≠ mem.TAG_IP ∧ mem.TAG_UID ≠ mem.TAG_SET ∧
    mem.TAG_UID ≠ mem.TAG_REC ∧ mem.TAG_IP ≠ mem.TAG_SET ∧ mem.TAG_IP ≠ mem.TAG_REC ∧
    mem.TAG_SET ≠ mem.TAG_REC := by
  simp only [mem.TAG_BOOL, mem.TAG_INT, mem.TAG_STR, mem.TAG_UID, mem.TAG_IP, mem.TAG_SET,
    mem.TAG_REC]
  decide

theorem isNum_STR : isNum (toU8 mem.TAG_STR) = false := by rw [toU8_TAG_STR]; decide
theorem isNum_UID : isNum (toU8 mem.TAG_UID) = false := by rw [toU8_TAG_UID]; decide
theorem isNum_IP : isNum (toU8 mem.TAG_IP) = false := by rw [toU8_TAG_IP]; decide
theorem isNum_SET : isNum (toU8 mem.TAG_SET) = false := by rw [toU8_TAG_SET]; decide
theorem isNum_REC : isNum (toU8 mem.TAG_REC) = false := by rw [toU8_TAG_REC]; decide

theorem vhash_bool (a : Std.U32) (b : Bool)
    (hv : OCorr (memOf m wk) (.prim (.bool b)) (toU32 a)) :
    term.vhash_at m wk a ⦃ r => r = H (.prim (.bool b)) ⦄ := by
  simp only [OCorr, MCorr] at hv
  obtain ⟨htag, hsz, hb⟩ := hv
  rw [term.vhash_at]
  step as ⟨s, hs⟩
  step as ⟨o, ho⟩
  step as ⟨t, ht, _⟩
  have ht' := tag_read m wk ho (hs ▸ ht)
  rw [htag] at ht'
  have := toU8_inj (ht'.trans toU8_TAG_BOOL.symm); subst this
  simp only [↓reduceIte, lift, bind_ok]
  have hsz' : o.val + 2 ≤ s.length := by
    rw [hs]; rw [size_ofVecs, off_toU32] at hsz; omega
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3, _⟩
  have hb' : (i3 != 0#u8) = b := by
    rw [toU8_bne, hi3, hi2, ← hb]
    simp only [Mem.readBool, seg_ofVecs, off_toU32, hs, ho]
  rw [hb']
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> step as ⟨r, hr⟩ <;>
    simp [hr, H, tag64]

theorem take_drop_map (s : alloc.vec.Vec Std.U8) (p n : Nat) :
    ((s.val.drop p).take n).map toU8 = bytesAt (toBytes s) p n := by
  simp [bytesAt, toBytes, List.map_drop, List.map_take]

theorem cast_len (n : Std.Usize) (k : Nat) (h : n.val = k) : UScalar.cast .U64 n = lenU64 k := by
  apply UScalar.eq_of_val_eq
  have hn : n.val < 2^64 := by
    have := n.hBounds; simp [UScalarTy.numBits] at this
    rcases System.Platform.numBits_eq with e | e <;> simp [e] at this <;> omega
  rw [UScalar.cast_val_eq]; simp only [lenU64, UScalarTy.numBits, UScalar.val]
  simp [BitVec.toNat_ofNat]; omega

theorem bytesHashL_eq (h : Std.U64) (n : Std.Usize) (L : List Std.U8) (bs : List UInt8)
    (hL : L.map toU8 = bs) (hn : n.val = bs.length) : bytesHashL h n L = bytesH h bs := by
  unfold bytesHashL bytesH
  rw [map_ofU8 hL, cast_len n bs.length hn]

/-- `bytes_hash` on bytes of a segment that are those of `bs`. -/
theorem bytes_hash_of (h : Std.U64) (s : alloc.vec.Vec Std.U8) (p n : Std.Usize) (bs : List UInt8)
    (hn : p.val + n.val ≤ s.val.length) (hb : bytesAt (toBytes s) p.val n.val = bs) :
    term.bytes_hash h s p n ⦃ r => r = bytesH h bs ⦄ := by
  apply WP.spec_mono (bytes_hash_spec h s p n hn)
  intro r hr
  rw [hr]
  apply bytesHashL_eq
  · rw [take_drop_map]; exact hb
  · rw [← hb]; simp [bytesAt, toBytes]; omega

/-- A number: an integer, a decimal, a datetime or a duration. -/
theorem vhash_num (a : Std.U32) (v : Value) (i : Int64) (hi : numOf v = some i)
    (hv : OCorr (memOf m wk) v (toU32 a)) :
    term.vhash_at m wk a ⦃ r => r = H v ⦄ := by
  have hm := hv.mcorr
  have htag := hm.tag
  obtain ⟨hsz, hri⟩ := hm.num hi
  have hn : isNum (valTag v) = true := isNum_valTag.mpr (by simp [hi])
  have hH : ∃ t : Std.U8, toU8 t = valTag v ∧
      H v = mixL (UScalar.cast .U64 t) ⟨i.toUInt64.toBitVec⟩ := by
    rcases v with ⟨q⟩ | _ | _ | ⟨x⟩
    all_goals (try cases q) <;> (try cases x)
    all_goals simp [numOf] at hi
    all_goals subst hi
    · exact ⟨mem.TAG_INT, toU8_TAG_INT, rfl⟩
    · exact ⟨mem.TAG_DEC, toU8_TAG_DEC, rfl⟩
    · exact ⟨mem.TAG_DT, toU8_TAG_DT, rfl⟩
    · exact ⟨mem.TAG_DUR, toU8_TAG_DUR, rfl⟩
  obtain ⟨t0, ht0, hH⟩ := hH
  rw [term.vhash_at]
  step as ⟨s, hs⟩
  step as ⟨o, ho⟩
  step as ⟨t, ht, _⟩
  have ht' := tag_read m wk ho (hs ▸ ht)
  rw [htag] at ht'
  have := toU8_inj (ht'.trans ht0.symm); subst this
  have hb : t ≠ mem.TAG_BOOL := by
    intro h; rw [h, toU8_TAG_BOOL] at ht'; rw [← ht'] at hn; exact absurd hn (by decide)
  simp only [hb, ↓reduceIte, is_num_eq, ht', hn, lift, bind_ok]
  have hsz' : o.val + 9 ≤ s.length := by
    rw [hs]; rw [size_ofVecs, off_toU32] at hsz; omega
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4, _⟩
  have e : i4 = ⟨i.toUInt64.toBitVec⟩ := by
    have h1 := hi4 (by omega)
    rw [hi3] at h1
    have h2 : readU64 (toBytes s) (o.val + 1) = i.toUInt64 := by
      rw [← hri]; simp only [Mem.readInt, readI64, seg_ofVecs, off_toU32, hs, ho]; simp
    rw [h2] at h1
    rcases i4 with ⟨bv⟩
    simp only [toU64] at h1
    rw [← h1]
  rw [e]
  step as ⟨r, hr⟩
  rw [hr, hH]

theorem vhash_str (a : Std.U32) (str : String)
    (hv : OCorr (memOf m wk) (.prim (.string str)) (toU32 a)) :
    term.vhash_at m wk a ⦃ r => r = H (.prim (.string str)) ⦄ := by
  simp only [OCorr, MCorr, MStrAt] at hv
  obtain ⟨htag, hsz, hbytes⟩ := hv
  rw [term.vhash_at]
  step as ⟨s, hs⟩
  step as ⟨o, ho⟩
  step as ⟨t, ht, _⟩
  have ht' := tag_read m wk ho (hs ▸ ht)
  rw [htag] at ht'
  have := toU8_inj (ht'.trans toU8_TAG_STR.symm); subst this
  simp only [tags_ne.2.1.symm, ↓reduceIte, is_num_eq, isNum_STR,
    Bool.false_eq_true, lift, bind_ok]
  have ho' : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
  rw [size_ofVecs, off_toU32] at hsz
  rw [seg_ofVecs, off_toU32] at hbytes
  simp only [Mem.strLen, seg_ofVecs, off_toU32] at hsz hbytes
  step with str_view_spec s o ho' as ⟨p, n, hp, hn⟩
  have hn' := hn (by rw [hs]; omega)
  rw [← hs, ← ho] at hsz hbytes
  simp only [H]
  apply bytes_hash_of _ s p n _ (by rw [hp, hn']; omega)
  rw [hp, hn']; exact hbytes

theorem vhash_uid (hplat : System.Platform.numBits = 64) (a : Std.U32) (u : EntityUID)
    (hv : OCorr (memOf m wk) (.prim (.entityUID u)) (toU32 a)) :
    term.vhash_at m wk a ⦃ r => r = H (.prim (.entityUID u)) ⦄ := by
  simp only [OCorr, MCorr, MUidAt] at hv
  obtain ⟨htag, hsz, htl, _, hbytes⟩ := hv
  rw [term.vhash_at]
  step as ⟨s, hs⟩
  step as ⟨o, ho⟩
  step as ⟨t, ht, _⟩
  have ht' := tag_read m wk ho (hs ▸ ht)
  rw [htag] at ht'
  have := toU8_inj (ht'.trans toU8_TAG_UID.symm); subst this
  simp only [tags_ne.2.2.1.symm,
    tags_ne.2.2.2.2.2.2.2.2.2.2.2.1.symm, ↓reduceIte, is_num_eq, isNum_UID, Bool.false_eq_true,
    lift, bind_ok]
  have ho' : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
  rw [size_ofVecs, off_toU32] at hsz
  rw [seg_ofVecs, off_toU32] at hbytes
  simp only [Mem.uidKeyLen, Mem.uidTl, Mem.uidEl, seg_ofVecs, off_toU32] at hsz hbytes
  step with uid_key_spec hplat s o ho' as ⟨p, n, hp, hn⟩
  have hn' := hn (by rw [hs, ho]; simp only [uidTl]; omega)
  simp only [uidTl, uidEl] at hn'
  rw [← hs, ← ho] at hsz hbytes
  simp only [H]
  apply bytes_hash_of _ s p n _ (by rw [hp, hn']; omega)
  rw [hp, hn']; exact hbytes

theorem vhash_ip (a : Std.U32) (ip : IPAddr)
    (hv : OCorr (memOf m wk) (.ext (.ipaddr ip)) (toU32 a)) :
    term.vhash_at m wk a ⦃ r => r = H (.ext (.ipaddr ip)) ⦄ := by
  simp only [OCorr] at hv
  obtain ⟨htag, hsz, hbytes⟩ := hv
  rw [term.vhash_at]
  step as ⟨s, hs⟩
  step as ⟨o, ho⟩
  step as ⟨t, ht, _⟩
  have ht' := tag_read m wk ho (hs ▸ ht)
  rw [htag] at ht'
  have := toU8_inj (ht'.trans toU8_TAG_IP.symm); subst this
  simp only [tags_ne.2.2.2.1.symm,
    tags_ne.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, tags_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    ↓reduceIte, is_num_eq, isNum_IP, Bool.false_eq_true, lift, bind_ok]
  rw [size_ofVecs, off_toU32] at hsz
  rw [seg_ofVecs, off_toU32] at hbytes
  rw [← hs, ← ho] at hsz hbytes
  step as ⟨i6, hi6⟩
  simp only [H]
  apply bytes_hash_of _ s i6 18#usize _ (by rw [hi6]; simp; omega)
  rw [hi6]; exact hbytes

/-! #### Sets -/

/-- The wrapping sum is the sum of the bit vectors. -/
theorem foldl_wadd (l : List Std.U64) (acc : Std.U64) :
    l.foldl core.num.U64.wrapping_add acc = ⟨acc.bv + (l.map (·.bv)).sum⟩ := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    simp only [core.num.U64.wrapping_add, UScalar.wrapping_add]
    congr 1
    show (acc.bv + x.bv) + _ = _
    ac_rfl

theorem sumH_perm {l l' : List Std.U64} (h : l.Perm l') : sumH l = sumH l' := by
  simp only [sumH, foldl_wadd, (h.map (·.bv)).sum_eq]

theorem set_sum_loop_spec (hplat : System.Platform.numBits = 64) (a n : Std.U32)
    (s : alloc.vec.Vec Std.U8) (o : Std.Usize) (F : Nat → Std.U64)
    (hs : s = segOf m.st m.rq m.li wk a) (ho : o.val = a.val % 2^30)
    (hn : o.val + 5 + 4 * n.val ≤ s.val.length)
    (hF : ∀ j, j < n.val → ∀ e : Std.U32, toU32 e = (memOf m wk).setElem (toU32 a) j →
      e < a ∧ term.vhash_at m wk e ⦃ r => r = F j ⦄) :
    ∀ (k : Nat) (i : Std.U32) (sum : Std.U64), n.val - i.val = k → i.val ≤ n.val →
      term.set_sum_loop m.st m.rq m.li wk a n s o sum i ⦃ r =>
        r = ((List.range' i.val (n.val - i.val)).map F).foldl core.num.U64.wrapping_add sum ⦄ := by
  have ho' : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
  intro k
  induction k with
  | zero =>
    intro i sum hk hi
    rw [term.set_sum_loop]
    have : ¬ i < n := by rw [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [show n.val - i.val = 0 by omega]; simp
  | succ k ih =>
    intro i sum hk hi
    rw [term.set_sum_loop]
    have hlt : i < n := by rw [UScalar.lt_equiv]; omega
    simp only [hlt, ↓reduceIte]
    have hn2 : o.val + 5 + 4 * n.val ≤ s.length := hn
    step with set_elem_spec hplat s o i ho' as ⟨e, he⟩
    have he' : toU32 e = (memOf m wk).setElem (toU32 a) i.val := by
      rw [he (by omega)]
      simp only [Mem.setElem, seg_ofVecs, off_toU32, hs, ho]
    obtain ⟨hea, hve⟩ := hF i.val (by omega) e he'
    simp only [hea, ↓reduceIte]
    step with hve as ⟨x, hx⟩
    step as ⟨i1, hi1⟩
    apply WP.spec_mono (ih i1 _ (by omega) (by omega))
    intro r hr
    rw [hr, hx]
    rw [show n.val - i.val = (n.val - i1.val) + 1 by omega, List.range'_succ]
    simp only [List.map_cons, List.foldl_cons]
    rw [show i.val + 1 = i1.val by omega]

/-- A list as long as a duplicate-free list, with the same members, is a permutation of it. -/
theorem perm_of_cover {α : Type} [DecidableEq α] {l vs : List α} (hlen : l.length = vs.length)
    (hnd : vs.Nodup) (hsub : ∀ x ∈ l, x ∈ vs) (hcov : ∀ v ∈ vs, v ∈ l) : l.Perm vs := by
  have h1 : vs.length ≤ l.dedup.length :=
    hnd.length_le_of_subset (fun v hv => List.mem_dedup.mpr (hcov v hv))
  have h2 : l.dedup.length ≤ l.length := (List.dedup_sublist l).length_le
  have he : l.dedup = l := (List.dedup_sublist l).eq_of_length (by omega)
  have hl : l.Nodup := he ▸ List.nodup_dedup l
  exact (List.perm_ext_iff_of_nodup hl hnd).mpr (fun x => ⟨hsub x, hcov x⟩)

/-! #### Records -/

theorem rec_hash_loop_spec (hplat : System.Platform.numBits = 64) (a n : Std.U32)
    (s : alloc.vec.Vec Std.U8) (o : Std.Usize) (K : Nat → String) (G : Nat → Std.U64)
    (hs : s = segOf m.st m.rq m.li wk a) (ho : o.val = a.val % 2^30)
    (hn : o.val + 5 + 8 * n.val ≤ s.val.length)
    (hF : ∀ j, j < n.val → ∀ k v : Std.U32, toU32 k = ((memOf m wk).recField (toU32 a) j).1 →
      toU32 v = ((memOf m wk).recField (toU32 a) j).2 →
      v < a ∧ MStrAt (memOf m wk) (toU32 k) (K j) ∧ term.vhash_at m wk v ⦃ r => r = G j ⦄) :
    ∀ (k : Nat) (i : Std.U32) (h : Std.U64), n.val - i.val = k → i.val ≤ n.val →
      term.rec_hash_loop m.st m.rq m.li wk a n s o h i ⦃ r =>
        r = (List.range' i.val (n.val - i.val)).foldl
          (fun h j => mixL (bytesH h (utf8 (K j))) (G j)) h ⦄ := by
  have ho' : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
  intro k
  induction k with
  | zero =>
    intro i h hk hi
    rw [term.rec_hash_loop]
    have : ¬ i < n := by rw [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [show n.val - i.val = 0 by omega]; simp
  | succ k ih =>
    intro i h hk hi
    rw [term.rec_hash_loop]
    have hlt : i < n := by rw [UScalar.lt_equiv]; omega
    simp only [hlt, ↓reduceIte]
    have hn2 : o.val + 5 + 8 * n.val ≤ s.length := hn
    step with rec_field_spec hplat s o i ho' as ⟨kk, vv, hkv⟩
    obtain ⟨hk1, hv1⟩ := hkv (by omega)
    have hk' : toU32 kk = ((memOf m wk).recField (toU32 a) i.val).1 := by
      rw [hk1]; simp only [Mem.recField, seg_ofVecs, off_toU32, hs, ho]
    have hv' : toU32 vv = ((memOf m wk).recField (toU32 a) i.val).2 := by
      rw [hv1]; simp only [Mem.recField, seg_ofVecs, off_toU32, hs, ho]
    obtain ⟨hva, hkey, hvh⟩ := hF i.val (by omega) kk vv hk' hv'
    step as ⟨ks, hks⟩
    step as ⟨ok', hok⟩
    have hok' : ok'.val < 2^30 := by rw [hok]; exact Nat.mod_lt _ (by decide)
    simp only [MStrAt, Mem.strLen, seg_ofVecs, off_toU32, size_ofVecs] at hkey
    obtain ⟨hksz, hkb⟩ := hkey
    step with str_view_spec ks ok' hok' as ⟨p, kn, hp, hkn⟩
    have hkn' := hkn (by rw [hks, hok]; omega)
    rw [← hks, ← hok] at hksz hkb
    step with bytes_hash_of h ks p kn (utf8 (K i.val)) (by rw [hp, hkn']; omega)
      (by rw [hp, hkn']; exact hkb) as ⟨h1, hh1⟩
    simp only [hva, ↓reduceIte]
    step with hvh as ⟨x, hx⟩
    step as ⟨h2, hh2⟩
    have hU : i.val + (1#u32).val ≤ U32.max := by scalar_tac
    step as ⟨j1, hj1⟩
    have hj1' : j1.val = i.val + 1 := by simpa using hj1
    apply WP.spec_mono (ih j1 _ (by omega) (by omega))
    intro r hr
    rw [hr, hh2, hh1, hx]
    rw [show n.val - i.val = (n.val - j1.val) + 1 by omega, List.range'_succ]
    simp only [List.foldl_cons]
    rw [show i.val + 1 = j1.val by omega]

theorem foldl_range'_getD {α β : Type} [Inhabited α] (f : β → α → β) :
    ∀ (l : List α) (s : Nat) (L : List α) (h0 : β), L.drop s = l →
      (List.range' s l.length).foldl (fun h j => f h (L.getD j default)) h0 = l.foldl f h0
  | [], _, _, _, _ => by simp
  | x :: l, s, L, h0, hL => by
    have hx : L.getD s default = x := by
      have : L[s]? = some x := by
        have := congrArg (·[0]?) hL; simpa [List.getElem?_drop] using this
      simp [List.getD, this]
    have hL' : L.drop (s + 1) = l := by
      rw [← List.drop_drop, hL]; rfl
    simp only [List.length_cons, List.range'_succ, List.foldl_cons, hx]
    exact foldl_range'_getD f l (s + 1) L _ hL'

theorem cast_len32 (n : Std.U32) (k : Nat) (h : n.val = k) : UScalar.cast .U64 n = lenU64 k := by
  apply UScalar.eq_of_val_eq
  have hn : n.val < 2^32 := by have := n.hBounds; simpa using this
  rw [UScalar.cast_val_eq]; simp only [lenU64, UScalarTy.numBits, UScalar.val]
  simp [BitVec.toNat_ofNat]; omega

theorem vhash_at_aux (hplat : System.Platform.numBits = 64) :
    ∀ (N : Nat) (v : Value), sizeOf v < N → ∀ (a : Std.U32), Canonical v →
      OCorr (memOf m wk) v (toU32 a) → term.vhash_at m wk a ⦃ r => r = H v ⦄ := by
  intro N
  induction N with
  | zero => intro v hv; omega
  | succ N ih =>
  intro v hN a hc hv
  cases v with
  | prim p =>
    cases p with
    | bool b => exact vhash_bool m wk a b hv
    | int i => exact vhash_num m wk a _ i rfl hv
    | string str => exact vhash_str m wk a str hv
    | entityUID u => exact vhash_uid m wk hplat a u hv
  | ext x =>
    cases x with
    | ipaddr ip => exact vhash_ip m wk a ip hv
    | decimal d => exact vhash_num m wk a _ d rfl hv
    | datetime d => exact vhash_num m wk a _ d.val rfl hv
    | duration d => exact vhash_num m wk a _ d.val rfl hv
  | set sv =>
    rcases sv with ⟨vs⟩
    have hv' := hv
    simp only [OCorr] at hv'
    obtain ⟨htag, hsz, hcnt, hlt, hall, hin⟩ := hv'
    have hcnt0 := hcnt
    simp only [Canonical] at hc
    have hnd : vs.Nodup := nodup_of_sortedBy ((Set.wf_iff_sorted _).mp hc.1)
    have hcs := CanonicalList_iff.mp hc.2
    have hsize : ∀ x ∈ vs, sizeOf x < N := by
      intro x hx
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.set.sizeOf_spec, Set.mk.sizeOf_spec] at hN; omega
    rw [term.vhash_at]
    step as ⟨s, hs⟩
    step as ⟨o, ho⟩
    step as ⟨t, ht, _⟩
    have ht' := tag_read m wk ho (hs ▸ ht)
    rw [htag] at ht'
    have := toU8_inj (ht'.trans toU8_TAG_SET.symm); subst this
    simp only [tags_ne.2.2.2.2.1.symm,
      tags_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, tags_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      tags_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, ↓reduceIte, is_num_eq, isNum_SET,
      Bool.false_eq_true, lift, bind_ok]
    have ho' : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
    rw [size_ofVecs, off_toU32] at hsz
    simp only [Mem.count, seg_ofVecs, off_toU32] at hsz hcnt
    rw [← hs, ← ho] at hsz hcnt
    step with count_spec s o ho' as ⟨n, hn⟩
    have hn' : n.val = vs.length := by
      rw [← hcnt, ← hn (by omega), toU32_toNat]
    step as ⟨i8, hi8⟩
    rw [term.set_sum]
    step as ⟨s2, hs2⟩
    step as ⟨o2, ho2⟩
    have hex : ∀ j, j < vs.length →
        ∃ x ∈ vs, OCorr (memOf m wk) x ((memOf m wk).setElem (toU32 a) j) := fun j hj =>
      OInVals_iff.mp (hin _ (mem_setElems.mpr ⟨j, by rw [hcnt0]; exact hj, rfl⟩))
    classical
    let w : Nat → Value := fun j => if h : j < vs.length then Classical.choose (hex j h) else default
    have hw : ∀ j (h : j < vs.length),
        w j ∈ vs ∧ OCorr (memOf m wk) (w j) ((memOf m wk).setElem (toU32 a) j) := by
      intro j h; simp only [w, h, _root_.dite_true]; exact Classical.choose_spec (hex j h)
    have hF : ∀ j, j < n.val → ∀ e : Std.U32, toU32 e = (memOf m wk).setElem (toU32 a) j →
        e < a ∧ term.vhash_at m wk e ⦃ r => r = H (w j) ⦄ := by
      intro j hj e he
      obtain ⟨hwm, hwo⟩ := hw j (by omega)
      have hmem : toU32 e ∈ (memOf m wk).setElems (toU32 a) :=
        mem_setElems.mpr ⟨j, by rw [hcnt0]; omega, he.symm⟩
      refine ⟨?_, ?_⟩
      · have := (toU32_lt_iff e a).mp (hlt _ hmem); rw [UScalar.lt_equiv]; exact this
      · exact ih (w j) (hsize _ hwm) e (hcs _ hwm) (he ▸ hwo)
    step with set_sum_loop_spec m wk hplat a n s2 o2 (fun j => H (w j)) hs2 ho2
      (by have : s.length = s.val.length := rfl
          rw [hn', ho2, ← ho, hs2, ← hs]; omega) hF _ 0#u32 0#u64 rfl (by simp) as ⟨r9, hr9⟩
    step as ⟨r, hr⟩
    rw [hr, hr9, hi8, H_set]
    rw [cast_len32 n vs.length hn']
    congr 1
    have hperm : ((List.range vs.length).map w).Perm vs := by
      apply perm_of_cover (by simp) hnd
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        exact (hw j (List.mem_range.mp hj)).1
      · intro x hx
        obtain ⟨e, he, hxe⟩ := OAllIn_iff.mp hall x hx
        obtain ⟨j, hj, rfl⟩ := mem_setElems.mp he
        have hj' : j < vs.length := by rw [← hcnt0]; exact hj
        obtain ⟨hwm, hwo⟩ := hw j hj'
        have : w j = x := OCorr.unique (hcs _ hwm) (hcs _ hx) hwo hxe
        exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj', this⟩
    have e1 : (List.range' 0 (n.val - (0#u32).val)).map (fun j => H (w j)) =
        ((List.range vs.length).map w).map H := by
      simp [hn', List.range_eq_range', Function.comp_def]
    show sumH ((List.range' 0 (n.val - (0#u32).val)).map (fun j => H (w j))) = _
    rw [e1]
    exact sumH_perm (hperm.map H)
  | record rv =>
    rcases rv with ⟨kvs⟩
    have hv' := hv
    simp only [OCorr] at hv'
    obtain ⟨htag, hsz, hcnt, hlt, hfs⟩ := hv'
    have hcnt0 := hcnt
    simp only [Canonical] at hc
    have hcs := CanonicalFields_iff.mp hc.2
    have hsize : ∀ kv ∈ kvs, sizeOf kv.2 < N := by
      intro kv hkv
      have := List.sizeOf_lt_of_mem hkv
      have : sizeOf kv.2 < sizeOf kv := by rcases kv with ⟨_, _⟩; simp
      simp only [Value.record.sizeOf_spec, Map.mk.sizeOf_spec] at hN; omega
    obtain ⟨hfl, hfi⟩ := OFields_iff.mp hfs
    rw [term.vhash_at]
    step as ⟨s, hs⟩
    step as ⟨o, ho⟩
    step as ⟨t, ht, _⟩
    have ht' := tag_read m wk ho (hs ▸ ht)
    rw [htag] at ht'
    have := toU8_inj (ht'.trans toU8_TAG_REC.symm); subst this
    simp only [tags_ne.2.2.2.2.2.1.symm,
      tags_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      tags_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      tags_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      tags_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm, ↓reduceIte, is_num_eq, isNum_REC,
      Bool.false_eq_true, bind_ok]
    have ho' : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
    rw [size_ofVecs, off_toU32] at hsz
    simp only [Mem.count, seg_ofVecs, off_toU32] at hsz hcnt
    rw [← hs, ← ho] at hsz hcnt
    step with count_spec s o ho' as ⟨n, hn⟩
    have hn' : n.val = kvs.length := by
      rw [← hcnt, ← hn (by omega), toU32_toNat]
    rw [term.rec_hash]
    step as ⟨s2, hs2⟩
    step as ⟨o2, ho2⟩
    simp only [lift, bind_ok]
    step as ⟨h0, hh0⟩
    let K : Nat → String := fun j => (kvs.getD j default).1
    let G : Nat → Std.U64 := fun j => H (kvs.getD j default).2
    have hF : ∀ j, j < n.val → ∀ k v : Std.U32, toU32 k = ((memOf m wk).recField (toU32 a) j).1 →
        toU32 v = ((memOf m wk).recField (toU32 a) j).2 →
        v < a ∧ MStrAt (memOf m wk) (toU32 k) (K j) ∧ term.vhash_at m wk v ⦃ r => r = G j ⦄ := by
      intro j hj k v hk hv
      have hj' : j < kvs.length := by omega
      have hfl' : j < ((memOf m wk).recFields (toU32 a)).length := by rw [hfl]; exact hj'
      have hrf : ((memOf m wk).recFields (toU32 a))[j] = (memOf m wk).recField (toU32 a) j := by
        simp [Mem.recFields]
      obtain ⟨h1, h2⟩ := hfi j hj'
      rw [hrf] at h1 h2
      have hkv : kvs.getD j default = kvs[j] := by simp [List.getD, hj']
      have hmem : (memOf m wk).recField (toU32 a) j ∈ (memOf m wk).recFields (toU32 a) := by
        rw [← hrf]; exact List.getElem_mem _
      refine ⟨?_, ?_, ?_⟩
      · have := (toU32_lt_iff v a).mp (hv ▸ hlt _ hmem); rw [UScalar.lt_equiv]; exact this
      · simp only [K, hkv]; rw [hk]; exact h1
      · simp only [G, hkv]
        exact ih kvs[j].2 (hsize _ (List.getElem_mem _)) v (hcs _ (List.getElem_mem _)) (hv ▸ h2)
    step with rec_hash_loop_spec m wk hplat a n s2 o2 K G hs2 ho2
      (by have : s.length = s.val.length := rfl
          rw [hn', ho2, ← ho, hs2, ← hs]; omega) hF _ 0#u32 h0 rfl (by simp) as ⟨r, hr⟩
    rw [hr, hh0, H_record]
    rw [cast_len32 n kvs.length hn']
    simp only [Nat.sub_zero]
    rw [hn']
    have hfold := foldl_range'_getD (fun h kv => mixL (bytesH h (utf8 kv.1)) (H kv.2)) kvs 0 kvs
      (mixL (tag64 mem.TAG_REC) (lenU64 kvs.length)) rfl
    exact hfold

/-- `vhash_at` computes `H` at every address holding a canonical value. -/
theorem vhash_at_spec (hplat : System.Platform.numBits = 64) (v : Value) (a : Std.U32)
    (hc : Canonical v) (hv : OCorr (memOf m wk) v (toU32 a)) :
    term.vhash_at m wk a ⦃ r => r = H v ⦄ :=
  vhash_at_aux m wk hplat (sizeOf v + 1) v (by omega) a hc hv

end VHash

end CedarzProofs
