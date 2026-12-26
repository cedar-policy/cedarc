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
import CedarxProofs.Index
import CedarxProofs.Decode
import CedarcSpec.Thm.Program.Assemble

/-!
# The key order of the `jmpact` tables

The assembler sorts the table of a `jmpact` by `keyView` (`canonTbl`, `Assemble.lean`), and the
kernel checks it with the key order `kview` of the index (`act_sorted`). `kview_keyView` says
they are the same list, `canonTbl_sorted` that the keys of the entries of `canonTbl lits tbl`
are strictly increasing in it.
-/

open Cedarx Cedarx.Packed Cedarc
open CedarxProofs CedarxProofs.Index


namespace CedarxProofs.JmpActSorted

theorem or_shl (x y k : Nat) (hx : x < 2^k) : x ||| (y <<< k) = x + y * 2^k := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]
  omega

theorem w64_toNat_8 (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) :
    (w64 [a0, a1, a2, a3, a4, a5, a6, a7]).toNat = IR.le64 [a0, a1, a2, a3, a4, a5, a6, a7] := by
  simp only [w64, readU64, bget_toArray]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Nat.zero_add]
  simp only [IR.le64, List.take_succ_cons, List.take_zero, List.foldr_cons, List.foldr_nil]
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64]
  have h0 := a0.toNat_lt; have h1 := a1.toNat_lt; have h2 := a2.toNat_lt; have h3 := a3.toNat_lt
  have h4 := a4.toNat_lt; have h5 := a5.toNat_lt; have h6 := a6.toNat_lt; have h7 := a7.toNat_lt
  have e8 : UInt64.toNat 8 % 64 = 8 := by decide
  have e16 : UInt64.toNat 16 % 64 = 16 := by decide
  have e24 : UInt64.toNat 24 % 64 = 24 := by decide
  have e32 : UInt64.toNat 32 % 64 = 32 := by decide
  have e40 : UInt64.toNat 40 % 64 = 40 := by decide
  have e48 : UInt64.toNat 48 % 64 = 48 := by decide
  have e56 : UInt64.toNat 56 % 64 = 56 := by decide
  rw [e8, e16, e24, e32, e40, e48, e56]
  have m : ∀ (y k : Nat), y < 256 → k ≤ 56 → y <<< k % 2^64 = y <<< k := by
    intro y k hy hk
    apply Nat.mod_eq_of_lt
    rw [Nat.shiftLeft_eq]
    calc y * 2^k < 2^8 * 2^k := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 2^(8+k) := by rw [← Nat.pow_add]
      _ ≤ 2^64 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [m _ 8 h1 (by omega), m _ 16 h2 (by omega), m _ 24 h3 (by omega), m _ 32 h4 (by omega),
    m _ 40 h5 (by omega), m _ 48 h6 (by omega), m _ 56 h7 (by omega)]
  rw [or_shl _ _ _ (by omega : a0.toNat < 2^8)]
  rw [or_shl _ _ _ (by omega : a0.toNat + a1.toNat * 2^8 < 2^16)]
  rw [or_shl _ _ _ (by omega : a0.toNat + a1.toNat * 2^8 + a2.toNat * 2^16 < 2^24)]
  rw [or_shl _ _ _ (by omega : a0.toNat + a1.toNat * 2^8 + a2.toNat * 2^16 + a3.toNat * 2^24 < 2^32)]
  rw [or_shl _ _ _ (by omega : a0.toNat + a1.toNat * 2^8 + a2.toNat * 2^16 + a3.toNat * 2^24 +
    a4.toNat * 2^32 < 2^40)]
  rw [or_shl _ _ _ (by omega : a0.toNat + a1.toNat * 2^8 + a2.toNat * 2^16 + a3.toNat * 2^24 +
    a4.toNat * 2^32 + a5.toNat * 2^40 < 2^48)]
  rw [or_shl _ _ _ (by omega : a0.toNat + a1.toNat * 2^8 + a2.toNat * 2^16 + a3.toNat * 2^24 +
    a4.toNat * 2^32 + a5.toNat * 2^40 + a6.toNat * 2^48 < 2^56)]
  omega

theorem w64_le64 (l : List UInt8) (h : l.length = 8) : (w64 l).toNat = IR.le64 l := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact w64_toNat_8 a0 a1 a2 a3 a4 a5 a6 a7

theorem words_map : ∀ (n : Nat) (l : List UInt8), l.length = n →
    (words l).map UInt64.toNat = IR.words64 l
  | n, l, hn => by
    induction n using Nat.strong_induction_on generalizing l with
    | _ n ih =>
      rw [words, IR.words64]
      split
      · rename_i h8
        rw [List.map_cons, ih (l.drop 8).length (by simp only [List.length_drop]; omega) _ rfl]
        have e : (w64 (l.take 8)).toNat = IR.le64 l := by
          rw [w64_le64 _ (by simp; omega)]
          simp only [IR.le64, List.take_take]
          rfl
        rw [e]
      · rfl

theorem kview_keyView (l : List UInt8) : kview l = IR.keyView l := by
  unfold kview IR.keyView fpOf
  rw [words_map l.length l rfl]
  split
  · rename_i h8
    rw [w64_le64 _ (by simp; omega)]
  · rfl

theorem natsLe_iff : ∀ (xs ys : List Nat), IR.natsLe xs ys = true ↔ xs < ys ∨ xs = ys
  | [], [] => by simp [IR.natsLe]
  | [], _ :: _ => by simp [IR.natsLe]
  | _ :: _, [] => by simp [IR.natsLe]
  | a :: xs, b :: ys => by
    have ih := natsLe_iff xs ys
    simp only [IR.natsLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
      ih, List.cons_lt_cons_iff, List.cons.injEq]
    constructor
    · rintro (h | ⟨e, h | h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨e, h⟩)
      · exact Or.inr ⟨e, h⟩
    · rintro ((h | ⟨e, h⟩) | ⟨e, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, Or.inl h⟩
      · exact Or.inr ⟨e, Or.inr h⟩

theorem natsLe_total : ∀ (xs ys : List Nat), (IR.natsLe xs ys || IR.natsLe ys xs) = true
  | [], _ => by simp [IR.natsLe]
  | _ :: _, [] => by simp [IR.natsLe]
  | a :: xs, b :: ys => by
    have ih := natsLe_total xs ys
    rcases Nat.lt_trichotomy a b with h | rfl | h
    · simp [IR.natsLe, h]
    · simp only [IR.natsLe, Nat.lt_irrefl, decide_false, beq_self_eq_true, Bool.true_and, Bool.false_or]
      simpa using ih
    · have h' : ¬ a < b := by omega
      simp [IR.natsLe, h, h']

theorem natsLe_trans {xs ys zs : List Nat} (h1 : IR.natsLe xs ys = true) (h2 : IR.natsLe ys zs = true) :
    IR.natsLe xs zs = true := by
  rw [natsLe_iff] at *
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (List.lt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem uidKey_eq (u : Cedar.Spec.EntityUID) : IR.uidKey u = uidKeyBytes (encName u.ty) u.eid := by
  simp only [IR.uidKey, uidKeyBytes, pushBytes_toList, pushU32_toList, ByteArray.empty,
    utf8]
  have h0 : (ByteArray.emptyWithCapacity 0).data.toList = [] := rfl
  have e1 : ∀ b : ByteArray, b.size = b.data.toList.length := fun b => Array.length_toList.symm
  rw [h0, List.nil_append, e1 (encName u.ty).toUTF8, e1 u.eid.toUTF8]

theorem firstEntries_notin (lits : Array Lit) :
    ∀ (seen : List Cedar.Spec.EntityUID) (es : List (Nat × Nat)) (y : Nat × Nat),
      y ∈ IR.firstEntries lits seen es → ∀ u ∈ seen, IR.entryUid lits y ≠ some u
  | seen, [], y, h, u, hu => by simp [IR.firstEntries] at h
  | seen, e :: es, y, h, u, hu => by
    simp only [IR.firstEntries] at h
    split at h
    · rename_i u0 he
      split at h
      · exact firstEntries_notin lits seen es y h u hu
      · rename_i hn
        rcases List.mem_cons.1 h with rfl | h
        · rw [he]; intro e; cases e; exact hn hu
        · exact firstEntries_notin lits (u0 :: seen) es y h u (List.mem_cons_of_mem _ hu)
    · rename_i he
      rcases List.mem_cons.1 h with rfl | h
      · rw [he]; simp
      · exact firstEntries_notin lits seen es y h u hu

theorem firstEntries_pairwise' (lits : Array Lit) :
    ∀ (seen : List Cedar.Spec.EntityUID) (es : List (Nat × Nat)),
      (IR.firstEntries lits seen es).Pairwise
        (fun x y => ∀ u, IR.entryUid lits x = some u → IR.entryUid lits y ≠ some u)
  | seen, [] => by simp [IR.firstEntries]
  | seen, e :: es => by
    simp only [IR.firstEntries]
    split
    · rename_i u0 he
      split
      · exact firstEntries_pairwise' lits seen es
      · refine List.Pairwise.cons ?_ (firstEntries_pairwise' lits (u0 :: seen) es)
        intro y hy u hu
        rw [he] at hu; cases hu
        exact firstEntries_notin lits _ es y hy u0 List.mem_cons_self
    · rename_i he
      refine List.Pairwise.cons ?_ (firstEntries_pairwise' lits seen es)
      intro y hy u hu
      rw [he] at hu; cases hu

theorem uidKey_length (u : Cedar.Spec.EntityUID) : 8 ≤ (IR.uidKey u).length := by
  rw [uidKey_eq]; simp [uidKeyBytes, le32_length]; omega

theorem uidKey_inj {u v : Cedar.Spec.EntityUID} (hu : (utf8 (encName u.ty)).length < 2^32)
    (hv : (utf8 (encName v.ty)).length < 2^32) (h : IR.uidKey u = IR.uidKey v) : u = v := by
  rw [uidKey_eq, uidKey_eq] at h
  obtain ⟨h1, h2⟩ := uidKeyBytes_inj hu hv h
  have := encName_inj h1
  cases u; cases v; simp_all

/-- The keys of the entries of `canonTbl lits tbl` are strictly increasing in the key order of
    the index, for a table of UIDs. -/
theorem canonTbl_sorted (lits : Array Lit) (tbl : List (Nat × Nat))
    (hall : ∀ e ∈ tbl, (IR.entryUid lits e).isSome = true)
    (hb : ∀ e ∈ tbl, ∀ u, IR.entryUid lits e = some u → (utf8 (encName u.ty)).length < 2^32) :
    (IR.canonTbl lits tbl).Pairwise
      (fun x y => kview (IR.entryKey lits x) < kview (IR.entryKey lits y)) := by
  unfold IR.canonTbl
  rw [ite_eq_left (by simpa using hall)]
  have hle := List.pairwise_mergeSort (l := IR.firstEntries lits [] tbl)
    (le := fun x y => IR.natsLe (IR.keyView (IR.entryKey lits x)) (IR.keyView (IR.entryKey lits y)))
    (fun a b c h1 h2 => by simpa using natsLe_trans (by simpa using h1) (by simpa using h2))
    (fun a b => by simpa using natsLe_total _ _)
  have hperm := List.mergeSort_perm (IR.firstEntries lits [] tbl)
    (fun x y => IR.natsLe (IR.keyView (IR.entryKey lits x)) (IR.keyView (IR.entryKey lits y)))
  have hdist := (hperm.pairwise_iff (fun {x y} h u hy hx => h u hx hy)).2
    (firstEntries_pairwise' lits [] tbl)
  refine List.Pairwise.imp_of_mem (fun {x y} hx hy hr => ?_) (hle.and hdist)
  obtain ⟨h1, h2⟩ := hr
  have hxm : x ∈ tbl := IR.mem_firstEntries (hperm.mem_iff.1 hx)
  have hym : y ∈ tbl := IR.mem_firstEntries (hperm.mem_iff.1 hy)
  obtain ⟨ux, hux⟩ := Option.isSome_iff_exists.1 (hall x hxm)
  obtain ⟨uy, huy⟩ := Option.isSome_iff_exists.1 (hall y hym)
  have kx : IR.entryKey lits x = IR.uidKey ux := by simp [IR.entryKey, hux]
  have ky : IR.entryKey lits y = IR.uidKey uy := by simp [IR.entryKey, huy]
  rw [kview_keyView, kview_keyView]
  rcases (natsLe_iff _ _).1 (by simpa using h1) with hlt | heq
  · exact hlt
  · exfalso
    have e1 := (by rw [← kview_keyView, ← kview_keyView] at heq; exact heq :
      kview (IR.entryKey lits x) = kview (IR.entryKey lits y))
    have e2 : IR.entryKey lits x = IR.entryKey lits y :=
      kview_inj (by rw [kx]; exact uidKey_length ux) e1
    rw [kx, ky] at e2
    have e3 := uidKey_inj (hb x hxm ux hux) (hb y hym uy huy) e2
    subst e3
    exact h2 ux hux huy

end CedarxProofs.JmpActSorted
