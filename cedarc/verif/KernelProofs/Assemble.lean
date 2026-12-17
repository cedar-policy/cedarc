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

import KernelProofs.Arena
import KernelProofs.Sort
import KernelProofs.Compiler
import CedarcSpec.Exec.Assemble

/-!
# The assembler

Refinement of `kernel/src/assemble.rs` against `CedarcSpec/Exec/Assemble.lean`: the sort key of
a `jmpAct` entry (`uid_key`, `le64`, `words64`, `key_view`, `nats_le` against `uidKey`, `le64`,
`words64`, `keyView`, `natsLe`), the table of a `jmpAct` (`canon_tbl` against `canonTbl`, through
`merge_sort_rel`), and `asm_x_acc`, `asm_head_acc`, `asm_x`, `asm`, `assemble` against `asmX`,
`asm`, `assemble`.

A key view is related by the values of its `u64`s (the Lean view is a `List Nat`); a table
entry by `RNatPair`. `canon_tbl` sorts the entries paired with their key views (`KeyLe`); the
relation `RKeyed` of a pair to a Lean entry says the view is the view of the entry's key, so the
Rust comparator computes the Lean one (`key_le_rel`) and `merge_sort_rel` applies with the Lean
comparator of `canonTbl` as is. The Rust `first_entries` keeps the UIDs met so far in order of
appearance, Lean conses them; the invariant relates the Rust list to the reverse of Lean's.

The Rust assembler appends to an accumulator `out` (`asm_x_acc`, `asm_head_acc` and one
function per case), from the index `off + out.len()`; a forward jump is pushed as a placeholder
and set (`set_instr`) once its target is known. `asm_x_acc` is proved by induction on the Rust
`Code`, with the invariant that the result is `out` followed by the code of `asmX` from that
index (`XA`); `asm_head_acc` (`asmX` on `b + headLen c`, then `withHead`) is `asm_x_acc` after a
placeholder for the `jmpAct` of a `uidIn`, and each case uses it on the children. `asm_x` and
`asm` are the `_acc` functions from an empty `out`.
-/

open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec Cedar.Data

namespace KernelProofs

open Cedarc Cedarc.IR

/-! ### Arithmetic -/

theorem add_ok {i j k : Usize} (h : (i + j : Aeneas.Std.Result Usize) = ok k) : k.val = i.val + j.val := by
  have := UScalar.add_equiv i j
  rw [h] at this
  simpa using this.2.1

theorem sub_ok {i j k : Usize} (h : (i - j : Aeneas.Std.Result Usize) = ok k) : k.val = i.val - j.val := by
  have := UScalar.sub_equiv i j
  rw [h] at this
  simp at this
  omega

theorem mul_ok64 {i j k : Std.U64} (h : (i * j : Aeneas.Std.Result Std.U64) = ok k) : k.val = i.val * j.val := by
  have := UScalar.mul_equiv i j
  rw [show (i * j : Aeneas.Std.Result Std.U64) = UScalar.mul i j from rfl] at h
  rw [h] at this
  simpa using this.2.1

theorem usize_lt_2_64 (x : Usize) : x.val < 2 ^ 64 := by
  have := x.hBounds
  have h : UScalarTy.Usize.numBits ≤ 64 := by
    simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with e | e <;> simp [e]
  exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) h)

/-! ### Key views -/

/-- The little-endian value of a byte list (the `foldr` of `le64`). -/
def leF (l : List UInt8) : Nat := l.foldr (fun b n => b.toNat + 256 * n) 0

theorem leF_append (a : List UInt8) (x : UInt8) :
    leF (a ++ [x]) = leF a + 256 ^ a.length * x.toNat := by
  induction a with
  | nil => simp [leF]
  | cons y a ih =>
    simp only [leF, List.cons_append, List.foldr_cons] at *
    rw [ih, List.length_cons, pow_succ]; ring

theorem leF_lt (a : List UInt8) : leF a < 256 ^ a.length := by
  induction a with
  | nil => simp [leF]
  | cons y a ih =>
    simp only [leF, List.foldr_cons, List.length_cons, pow_succ] at *
    have := y.toNat_lt
    omega

theorem le64_eq (L : List UInt8) : IR.le64 L = leF (L.take 8) := rfl

theorem le64_loop_ok (l : alloc.vec.Vec Std.U8) (off : Usize) (hoff : off.val ≤ l.val.length) :
    ∀ m (n : Std.U64) (k : Usize) r, 8 - k.val = m → k.val ≤ 8 →
      n.val = leF (((l.val.map toU8).drop off.val).take k.val) →
      cedarc_kernel.assemble.le64_loop l off n k = ok r →
      r.val = IR.le64 ((l.val.map toU8).drop off.val) := by
  intro m
  induction m with
  | zero =>
    intro n k r hm hk hn h
    rw [cedarc_kernel.assemble.le64_loop.eq_1] at h
    split at h
    · rename_i hk8; rw [UScalar.lt_equiv] at hk8; simp at hk8; omega
    simp only [Result.ok.injEq] at h; subst h
    rw [hn, le64_eq, show k.val = 8 by omega]
  | succ m ih =>
    intro n k r hm hk hn h
    rw [cedarc_kernel.assemble.le64_loop.eq_1] at h
    split at h
    swap; · rename_i hk8; rw [UScalar.lt_equiv] at hk8; simp at hk8; omega
    rename_i hk8; rw [UScalar.lt_equiv] at hk8; simp at hk8
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have ei1 := sub_ok hi1
    rw [len_val] at ei1
    split at h
    · rename_i hk1
      rw [UScalar.lt_equiv] at hk1
      simp only [lift, Std.bind_ok] at h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      obtain ⟨hlt, rfl⟩ := index_eq_ok hi3
      obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
      obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
      obtain ⟨k1, hk1', h⟩ := bind_eq_ok h
      have e2 := add_ok hi2
      have e6 := mul_ok64 hi6
      have e1 := add1_eq_ok hk1'
      rw [UScalar.cast_val_eq] at e6
      have hks : k.val < 2 ^ 64 := usize_lt_2_64 k
      simp only [UScalarTy.numBits] at e6
      rw [Nat.mod_eq_of_lt (by omega)] at e6
      have e6' : i6.val = 8 * k.val := by simpa using e6
      have h7 := (ok_of_spec (UScalar.ShiftLeft_spec (UScalar.cast .U64 l.val[i2.val])
        i6 _ (by simp only [UScalarTy.numBits, e6']; omega) rfl) hi7).1
      refine ih _ k1 r (by omega) (by omega) ?_ h
      have hb := (l.val[i2.val]).hBounds
      simp only [UScalarTy.numBits] at hb
      have hlen : k.val < ((l.val.map toU8).drop off.val).length := by simp; omega
      have hx : ((l.val.map toU8).drop off.val)[k.val]'hlen = toU8 l.val[i2.val] := by
        simp only [List.getElem_drop, List.getElem_map]; congr 2; omega
      have hF := leF_lt (((l.val.map toU8).drop off.val).take k.val)
      have htl : (((l.val.map toU8).drop off.val).take k.val).length = k.val := by simp; omega
      rw [htl, ← hn] at hF
      rw [e1, List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, leF_append, hx,
        toU8_toNat, htl, ← hn, UScalar.val_or, h7, UScalar.cast_val_eq,
        Nat.mod_eq_of_lt (show l.val[i2.val].val < 2 ^ UScalarTy.U64.numBits by
          simp only [UScalarTy.numBits]; omega), e6']
      have hpow : (256 : Nat) ^ k.val = 2 ^ (8 * k.val) := by rw [pow_mul]; norm_num
      rw [hpow] at hF ⊢
      have hsh : l.val[i2.val].val <<< (8 * k.val) < 2 ^ 64 := by
        rw [Nat.shiftLeft_eq]
        calc l.val[i2.val].val * 2 ^ (8 * k.val) < 2 ^ 8 * 2 ^ (8 * k.val) :=
              Nat.mul_lt_mul_of_pos_right hb (by positivity)
          _ = 2 ^ (8 + 8 * k.val) := by rw [pow_add]
          _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [show UScalar.size UScalarTy.U64 = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.mod_eq_of_lt hsh, Nat.lor_comm,
        ← Nat.shiftLeft_add_eq_or_of_lt hF, Nat.shiftLeft_eq]
      ring
    · rename_i hk1
      rw [UScalar.lt_equiv] at hk1
      simp only [Result.ok.injEq] at h; subst h
      rw [hn, le64_eq]
      congr 1
      rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]

theorem le64_ok {l : alloc.vec.Vec Std.U8} {off : Usize} (hoff : off.val ≤ l.val.length) {r}
    (h : cedarc_kernel.assemble.le64 l off = ok r) :
    r.val = IR.le64 ((l.val.map toU8).drop off.val) :=
  le64_loop_ok l off hoff _ _ 0#usize r rfl (by simp) (by simp [leF]) h

/-- The values of a vector of `u64`. -/
def vals (v : alloc.vec.Vec Std.U64) : List Nat := v.val.map (·.val)

theorem words64_loop_ok (l : alloc.vec.Vec Std.U8) :
    ∀ m (out : alloc.vec.Vec Std.U64) (i : Usize) r, l.val.length - i.val = m → i.val ≤ l.val.length →
      cedarc_kernel.assemble.words64_loop l out i = ok r →
      vals r = vals out ++ IR.words64 ((l.val.map toU8).drop i.val) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro out i r hm hi h
  rw [cedarc_kernel.assemble.words64_loop.eq_1] at h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  have e2 := sub_ok hi2
  rw [len_val] at e2
  rw [IR.words64]
  split at h
  · rename_i h8
    rw [UScalar.le_equiv] at h8; simp at h8
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨out1, ho1, h⟩ := bind_eq_ok h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    have e4 := add_ok hi4
    simp only [show (8#usize : Usize).val = 8 from rfl] at e4
    rw [ih _ (by omega) out1 i4 r rfl (by omega) h, ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega)), vals, push_eq_ok ho1]
    simp only [vals, List.map_append, List.map_cons, List.map_nil, le64_ok hi hi3, e4,
      List.drop_drop, List.append_assoc, List.cons_append, List.nil_append, Nat.add_comm]
  · rename_i h8
    rw [UScalar.le_equiv] at h8; simp at h8
    simp only [Result.ok.injEq] at h; subst h
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]; simp

theorem words64_ok {l : alloc.vec.Vec Std.U8} {r} (h : cedarc_kernel.assemble.words64 l = ok r) :
    vals r = IR.words64 (l.val.map toU8) := by
  simpa [vals] using words64_loop_ok l _ _ 0#usize r rfl (by simp) h

theorem key_view_ok {l : alloc.vec.Vec Std.U8} {r} (h : cedarc_kernel.assemble.key_view l = ok r) :
    vals r = keyView (l.val.map toU8) := by
  unfold cedarc_kernel.assemble.key_view at h
  obtain ⟨out, hout, h⟩ := bind_eq_ok h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨out1, ho1, h⟩ := bind_eq_ok h
  obtain ⟨ws, hws, h⟩ := bind_eq_ok h
  have hl := push_loop ws.val (fun x => [x]) (fun o i => cedarc_kernel.assemble.key_view_loop o ws i)
    (by
      intro out i r h
      rw [cedarc_kernel.assemble.key_view_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨out1, ho, h2⟩ := bind_eq_ok h1
        obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inl ⟨hi, out1, i1, push_eq_ok ho, add1_eq_ok hi1, h3⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ out1 0#usize r rfl h
  rw [flatMap_one_map, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.map_id'] at hl
  have hw := words64_ok hws
  have hlen := usize_lt_2_64 (alloc.vec.Vec.len l)
  rw [len_val] at hlen
  unfold keyView
  simp only [vals, hl, List.map_append] at hw ⊢
  rw [hw, push_eq_ok ho1]
  simp only [List.map_append, List.map_cons, List.map_nil, UScalar.cast_val_eq, len_val,
    UScalarTy.numBits, Nat.mod_eq_of_lt hlen, List.length_map]
  split at hout
  · rename_i h8; rw [UScalar.le_equiv, len_val] at h8; simp at h8
    obtain ⟨i2, hi2, h1⟩ := bind_eq_ok hout
    obtain ⟨i3, hi3, h2⟩ := bind_eq_ok h1
    have e2 := sub_ok hi2
    rw [len_val] at e2
    have e3 := le64_ok (by simp at e2 ⊢; omega) hi3
    rw [push_eq_ok h2, ite_eq_left_of_eq_true _ _ (eq_true h8)]
    simp [e3, e2]
  · rename_i h8; rw [UScalar.le_equiv, len_val] at h8; simp at h8
    rw [push_eq_ok hout, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    simp

theorem nats_le_ok {a b : alloc.vec.Vec Std.U64} {r} (h : cedarc_kernel.assemble.nats_le a b = ok r) :
    r = natsLe (vals a) (vals b) := by
  have : ∀ m (i : Usize) r, a.val.length - i.val = m →
      cedarc_kernel.assemble.nats_le_loop a b i = ok r →
      r = natsLe ((vals a).drop i.val) ((vals b).drop i.val) := by
    intro m
    induction m with
    | zero =>
      intro i r hm h
      rw [cedarc_kernel.assemble.nats_le_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi; omega
      · simp only [Result.ok.injEq] at h; subst h
        rw [List.drop_eq_nil_of_le (by simp [vals]; omega)]; rfl
    | succ m ih =>
      intro i r hm h
      rw [cedarc_kernel.assemble.nats_le_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        have ha : i.val < (vals a).length := by simp [vals]; omega
        rw [List.drop_eq_getElem_cons ha]
        simp only at h
        split at h
        · rename_i hb
          rw [ge_iff_le, UScalar.le_equiv] at hb; simp only [len_val] at hb
          simp only [Result.ok.injEq] at h; subst h
          have hd : (vals b).drop i.val = [] := List.drop_eq_nil_of_le (by simp [vals]; omega)
          rw [hd]; rfl
        · rename_i hb
          rw [ge_iff_le, UScalar.le_equiv] at hb; simp only [len_val] at hb
          have hb' : i.val < (vals b).length := by simp [vals]; omega
          rw [List.drop_eq_getElem_cons hb']
          obtain ⟨x, hx, h1⟩ := bind_eq_ok h
          obtain ⟨_, rfl⟩ := index_eq_ok hx
          obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
          obtain ⟨_, rfl⟩ := index_eq_ok hy
          simp only [natsLe, vals, List.getElem_map]
          split at h2
          · rename_i hlt; rw [UScalar.lt_equiv] at hlt
            simp only [Result.ok.injEq] at h2; subst h2; simp [hlt]
          · rename_i hlt; rw [UScalar.lt_equiv] at hlt
            split at h2
            · rename_i hne
              simp only [Result.ok.injEq] at h2; subst h2
              have : a.val[i.val].val ≠ b.val[i.val].val := by
                intro e; simp only [bne_iff_ne, ne_eq] at hne; exact hne (UScalar.eq_of_val_eq e)
              simp [hlt, this]
            · rename_i hne
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
              obtain ⟨i5, hi5, h3⟩ := bind_eq_ok h2
              rw [ih i5 r (by have := add1_eq_ok hi5; omega) h3, add1_eq_ok hi5]
              simp [hne, vals]
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h; subst h
        rw [List.drop_eq_nil_of_le (by simp [vals]; omega)]; rfl
  simpa using this _ 0#usize r rfl h

/-! ### Table entries -/

/-- A literal table and its Lean array. -/
abbrev RLits (lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit) (lits' : Array Cedarx.Lit) : Prop :=
  List.Forall₂ RLit lits.val lits'.toList

theorem entry_uid_rel {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit}
    (hl : RLits lits lits') {e : Usize × Usize} {e' : Nat × Nat} (he : RNatPair e e') {o}
    (h : cedarc_kernel.assemble.entry_uid lits e = ok o) : ROpt RUid o (entryUid lits' e') := by
  obtain ⟨i, j⟩ := e
  obtain ⟨i', j'⟩ := e'
  obtain ⟨rfl, rfl⟩ := he
  unfold cedarc_kernel.assemble.entry_uid at h
  unfold entryUid
  have hlen := hl.length_eq
  simp only [Array.length_toList] at hlen
  change (if i < alloc.vec.Vec.len lits then _ else _) = ok o at h
  dsimp only
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hx
    have hi' : i.val < lits'.size := by omega
    rw [Array.getElem?_eq_getElem hi']
    have hr := hl.get hi (by simpa using hi')
    simp only [List.get_eq_getElem, Array.getElem_toList] at hr
    generalize lits.val[i.val] = x at hr h1
    generalize lits'[i.val] = y at hr ⊢
    cases x <;> cases y <;> simp only [RLit] at hr <;> simp only [Result.ok.injEq] at h1 <;>
      subst h1 <;> simp [ROpt, hr]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h; subst h
    rw [Array.getElem?_eq_none (by omega)]; trivial

theorem uid_mem_rel {u : cedarc_kernel.types.Uid} {u' : EntityUID} (hu : RUid u u')
    {seen : alloc.vec.Vec cedarc_kernel.types.Uid} {S : List EntityUID} (hs : List.Forall₂ RUid seen.val S)
    {b} (h : cedarc_kernel.assemble.uid_mem u seen = ok b) : b = decide (u' ∈ S) := by
  have hlen := hs.length_eq
  have := any_loop seen.val.length (fun j => ∃ h : j < S.length, S[j] = u')
    (cedarc_kernel.assemble.uid_mem_loop u seen) (by
      intro i r h
      rw [cedarc_kernel.assemble.uid_mem_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
        have hr := hs.get hi (by omega)
        simp only [List.get_eq_getElem] at hr
        have e := uid_eq_rel hu hr hc
        refine Or.inl ⟨hi, ?_⟩
        split at h2
        · simp only [Result.ok.injEq] at h2; subst h2
          exact Or.inl ⟨⟨by omega, by simp_all⟩, rfl⟩
        · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
          refine Or.inr ⟨fun ⟨_, e'⟩ => by simp_all, i1, add1_eq_ok hi1, h3⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize b h
  rw [show (0#usize : Usize).val = 0 from rfl] at this
  rw [Bool.eq_iff_iff, this]
  simp only [decide_eq_true_eq, List.mem_iff_getElem]
  constructor
  · rintro ⟨j, -, hj, hj', e⟩; exact ⟨j, hj', e⟩
  · rintro ⟨j, hj, e⟩; exact ⟨j, Nat.zero_le _, by omega, hj, e⟩

theorem first_entry_rel {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit}
    (hl : RLits lits lits') {seen : alloc.vec.Vec cedarc_kernel.types.Uid} {S : List EntityUID}
    (hs : List.Forall₂ RUid seen.val S) {out : alloc.vec.Vec (Usize × Usize)} {O : List (Nat × Nat)}
    (ho : List.Forall₂ RNatPair out.val O) {e : Usize × Usize} {e' : Nat × Nat} (he : RNatPair e e')
    {r} (h : cedarc_kernel.assemble.first_entry lits seen out e = ok r) :
    ∃ S1 O1, List.Forall₂ RUid r.1.val S1 ∧ List.Forall₂ RNatPair r.2.val O1 ∧
      ∀ rest, O ++ firstEntries lits' S.reverse (e' :: rest) =
        O1 ++ firstEntries lits' S1.reverse rest := by
  unfold cedarc_kernel.assemble.first_entry at h
  obtain ⟨o, hoe, h1⟩ := bind_eq_ok h
  have hr := entry_uid_rel hl he hoe
  generalize ho' : entryUid lits' e' = o' at hr
  cases o <;> cases o' <;> simp only [ROpt] at hr
  · obtain ⟨out1, ho1, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    refine ⟨S, O ++ [e'], hs, ?_, fun rest => ?_⟩
    · rw [push_eq_ok ho1]; exact List.rel_append ho (List.Forall₂.cons he List.Forall₂.nil)
    · simp [firstEntries, ho']
  · rename_i u u'
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    rw [uid_mem_rel hr hs hb] at h2
    split at h2
    · rename_i hm
      simp only [Result.ok.injEq] at h2; subst h2
      refine ⟨S, O, hs, ho, fun rest => ?_⟩
      simp only [decide_eq_true_eq] at hm
      simp [firstEntries, ho', hm]
    · rename_i hm
      simp only [decide_eq_true_eq] at hm
      obtain ⟨u1, hu1, h3⟩ := bind_eq_ok h2
      rw [clone_uid_ok _ _ hu1] at h3
      obtain ⟨seen1, hs1, h4⟩ := bind_eq_ok h3
      obtain ⟨out1, ho1, h5⟩ := bind_eq_ok h4
      simp only [Result.ok.injEq] at h5; subst h5
      refine ⟨S ++ [u'], O ++ [e'], ?_, ?_, fun rest => ?_⟩
      · rw [push_eq_ok hs1]; exact List.rel_append hs (List.Forall₂.cons hr List.Forall₂.nil)
      · rw [push_eq_ok ho1]; exact List.rel_append ho (List.Forall₂.cons he List.Forall₂.nil)
      · simp [firstEntries, ho', hm]

theorem first_entries_rel {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit}
    (hl : RLits lits lits') {tbl : alloc.vec.Vec (Usize × Usize)} {tbl' : List (Nat × Nat)}
    (ht : List.Forall₂ RNatPair tbl.val tbl') {r}
    (h : cedarc_kernel.assemble.first_entries lits tbl = ok r) :
    List.Forall₂ RNatPair r.val (firstEntries lits' [] tbl') := by
  have hlen := ht.length_eq
  have : ∀ m seen (S : List EntityUID) out (O : List (Nat × Nat)) (i : Usize) r,
      tbl.val.length - i.val = m → List.Forall₂ RUid seen.val S → List.Forall₂ RNatPair out.val O →
      cedarc_kernel.assemble.first_entries_loop lits tbl seen out i = ok r →
      List.Forall₂ RNatPair r.val (O ++ firstEntries lits' S.reverse (tbl'.drop i.val)) := by
    intro m
    induction m with
    | zero =>
      intro seen S out O i r hm hs ho h
      rw [cedarc_kernel.assemble.first_entries_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi; omega
      · simp only [Result.ok.injEq] at h; subst h
        rw [List.drop_eq_nil_of_le (by omega)]; simpa [firstEntries] using ho
    | succ m ih =>
      intro seen S out O i r hm hs ho h
      rw [cedarc_kernel.assemble.first_entries_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨p, hp, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hp
        obtain ⟨⟨s1, o1⟩, hf, h2⟩ := bind_eq_ok h1
        obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
        have he := ht.get hi (by omega)
        simp only [List.get_eq_getElem] at he
        obtain ⟨S1, O1, hs1, ho1, heq⟩ := first_entry_rel hl hs ho he hf
        rw [List.drop_eq_getElem_cons (by omega), heq, ← add1_eq_ok hi2]
        exact ih s1 S1 o1 O1 i2 r (by have := add1_eq_ok hi2; omega) hs1 ho1 h3
      · rename_i hi; rw [usize_lt_len] at hi; omega
  simpa using this _ _ [] _ [] 0#usize r rfl List.Forall₂.nil List.Forall₂.nil h

/-! ### Keys -/

theorem uid_key_rel {u : cedarc_kernel.types.Uid} {u' : EntityUID} (hu : RUid u u') {r}
    (h : cedarc_kernel.assemble.uid_key u = ok r) : r.val.map toU8 = uidKey u' := by
  unfold cedarc_kernel.assemble.uid_key at h
  simp only [lift, Std.bind_ok, deref_bind] at h
  obtain ⟨tb, htb, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  have et := enc_name_rel hu.1 htb
  unfold uidKey
  simp only [pushBytes_toList, pushU32_toList]
  rw [push_bytes_ok h, List.map_append,
    push_u32_ok hb2 _ (cast32_toBitVec _ u'.eid.toUTF8.size
      (by rw [len_val]; exact (size_of_rstr hu.2).symm)),
    push_bytes_ok hb1, List.map_append,
    push_u32_ok hb _ (cast32_toBitVec _ (Cedarx.Packed.encName u'.ty).toUTF8.size
      (by rw [len_val]; exact (size_of_rstr et).symm))]
  rw [show (Cedarx.Packed.encName u'.ty).toUTF8.data.toList = tb.val.map toU8 from et.symm,
    show u'.eid.toUTF8.data.toList = u.eid.val.map toU8 from hu.2.symm]
  simp [alloc.vec.Vec.new, ByteArray.empty, ByteArray.emptyWithCapacity]
  rfl

theorem entry_key_rel {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit}
    (hl : RLits lits lits') {e : Usize × Usize} {e' : Nat × Nat} (he : RNatPair e e') {r}
    (h : cedarc_kernel.assemble.entry_key lits e = ok r) : r.val.map toU8 = entryKey lits' e' := by
  unfold cedarc_kernel.assemble.entry_key at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  have hr := entry_uid_rel hl he ho
  unfold entryKey
  generalize entryUid lits' e' = o' at hr ⊢
  cases o <;> cases o' <;> simp only [ROpt] at hr
  · simp only [Result.ok.injEq] at h1; subst h1; rfl
  · exact uid_key_rel hr h1

/-! ### The table of a `jmpAct` -/

/-- An entry paired with its key view, and a Lean entry: the view is the view of the key of the
    Lean entry. -/
def RKeyed (lits' : Array Cedarx.Lit) (x : alloc.vec.Vec Std.U64 × (Usize × Usize)) (e : Nat × Nat) :
    Prop :=
  vals x.1 = keyView (entryKey lits' e) ∧ RNatPair x.2 e

/-- The comparator of `canonTbl`. -/
def keyF (lits' : Array Cedarx.Lit) (x y : Nat × Nat) : Bool :=
  natsLe (keyView (entryKey lits' x)) (keyView (entryKey lits' y))

theorem copy_loop_ok {α : Type} (xs : alloc.vec.Vec α)
    (L : alloc.vec.Vec α → Usize → Aeneas.Std.Result (alloc.vec.Vec α))
    (hL : ∀ out i, L out i = if i < alloc.vec.Vec.len xs then (do
        let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) xs i
        let out1 ← alloc.vec.Vec.push out x
        let i1 ← i + 1#usize
        L out1 i1) else ok out)
    {r} (h : L (alloc.vec.Vec.new α) 0#usize = ok r) : r.val = xs.val := by
  have := push_loop xs.val (fun x => [x]) L (by
      intro out i r h
      rw [hL] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨out1, ho, h2⟩ := bind_eq_ok h1
        obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inl ⟨hi, out1, i1, push_eq_ok ho, add1_eq_ok hi1, h3⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ 0#usize r rfl h
  rw [flatMap_one_map] at this
  simpa using this

theorem clone_u64s_ok {xs : alloc.vec.Vec Std.U64} {r}
    (h : cedarc_kernel.assemble.clone_u64s xs = ok r) : r.val = xs.val :=
  copy_loop_ok xs (fun o i => cedarc_kernel.assemble.clone_u64s_loop xs o i)
    (fun _ _ => cedarc_kernel.assemble.clone_u64s_loop.eq_1 _ _ _) h

theorem clone_tbl_ok {xs : alloc.vec.Vec (Usize × Usize)} {r}
    (h : cedarc_kernel.assemble.clone_tbl xs = ok r) : r.val = xs.val :=
  copy_loop_ok xs (fun o i => cedarc_kernel.assemble.clone_tbl_loop xs o i)
    (fun _ _ => cedarc_kernel.assemble.clone_tbl_loop.eq_1 _ _ _) h

theorem key_le_rel (lits' : Array Cedarx.Lit) :
    LeRel cedarc_kernel.assemble.KeyLe.Insts.Cedarc_kernelSortLePairVecU64PairUsizeUsize ()
      (RKeyed lits') (keyF lits') := by
  refine ⟨fun x' y' x y b hx hy h => ?_, fun x' x z hx h => ?_⟩
  · obtain ⟨v, p⟩ := x'
    obtain ⟨w, q⟩ := y'
    have e := nats_le_ok h
    rw [e, hx.1, hy.1]; rfl
  · obtain ⟨v, p⟩ := x'
    simp only [cedarc_kernel.assemble.KeyLe.Insts.Cedarc_kernelSortLePairVecU64PairUsizeUsize.dup] at h
    obtain ⟨v1, hv1, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    exact ⟨by rw [vals, clone_u64s_ok hv1]; exact hx.1, hx.2⟩

theorem is_uid_entry_rel {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit}
    (hl : RLits lits lits') {e : Usize × Usize} {e' : Nat × Nat} (he : RNatPair e e') {b}
    (h : cedarc_kernel.assemble.is_uid_entry lits e = ok b) : b = (entryUid lits' e').isSome := by
  unfold cedarc_kernel.assemble.is_uid_entry at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  have hr := entry_uid_rel hl he ho
  generalize entryUid lits' e' = o' at hr ⊢
  cases o <;> cases o' <;> simp only [ROpt] at hr <;> simp only [Result.ok.injEq] at h1 <;>
    subst h1 <;> rfl

theorem all_uids_rel {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit}
    (hl : RLits lits lits') {tbl : alloc.vec.Vec (Usize × Usize)} {tbl' : List (Nat × Nat)}
    (ht : List.Forall₂ RNatPair tbl.val tbl') {b}
    (h : cedarc_kernel.assemble.all_uids lits tbl = ok b) :
    b = tbl'.all (fun e => (entryUid lits' e).isSome) := by
  have hlen := ht.length_eq
  exact all_idx_rel tbl' _ (cedarc_kernel.assemble.all_uids_loop lits tbl) (by
    intro i r h
    rw [cedarc_kernel.assemble.all_uids_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨p, hp, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hp
      obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
      have he := ht.get hi (by omega)
      simp only [List.get_eq_getElem] at he
      have e := is_uid_entry_rel hl he hc
      refine Or.inl ⟨by omega, ?_⟩
      split at h2
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inr ⟨by simp_all, i1, add1_eq_ok hi1, h3⟩
      · simp only [Result.ok.injEq] at h2; subst h2
        exact Or.inl ⟨by simp_all, rfl⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) h

theorem sort_tbl_rel {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit}
    (hl : RLits lits lits') {tbl : alloc.vec.Vec (Usize × Usize)} {tbl' : List (Nat × Nat)}
    (ht : List.Forall₂ RNatPair tbl.val tbl') {r}
    (h : cedarc_kernel.assemble.sort_tbl lits tbl = ok r) :
    List.Forall₂ RNatPair r.val ((firstEntries lits' [] tbl').mergeSort (keyF lits')) := by
  unfold cedarc_kernel.assemble.sort_tbl at h
  obtain ⟨fe, hfe, h1⟩ := bind_eq_ok h
  obtain ⟨keyed, hk, h2⟩ := bind_eq_ok h1
  obtain ⟨sorted, hs, h3⟩ := bind_eq_ok h2
  have hfe' := first_entries_rel hl ht hfe
  generalize firstEntries lits' [] tbl' = FE at hfe' ⊢
  have hlen := hfe'.length_eq
  -- the entries paired with their key views
  have hk' : List.Forall₂ (RKeyed lits') keyed.val FE := by
    obtain ⟨ys, hys, hq⟩ := map_loop fe.val.length
      (fun j y => ∃ h : j < FE.length, RKeyed lits' y FE[j])
      (fun o i => cedarc_kernel.assemble.sort_tbl_loop0 lits fe o i) (by
        intro out i r h
        rw [cedarc_kernel.assemble.sort_tbl_loop0.eq_1] at h
        split at h
        · rename_i hi; rw [usize_lt_len] at hi
          obtain ⟨p, hp, h1⟩ := bind_eq_ok h
          obtain ⟨_, rfl⟩ := index_eq_ok hp
          obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
          obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
          obtain ⟨out1, ho, h4⟩ := bind_eq_ok h3
          obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
          have he := hfe'.get hi (by omega)
          simp only [List.get_eq_getElem] at he
          refine Or.inl ⟨hi, _, out1, i1, ⟨by omega, ?_, he⟩, push_eq_ok ho, add1_eq_ok hi1, h5⟩
          rw [key_view_ok hv1, entry_key_rel hl he hv]
        · rename_i hi; rw [usize_lt_len] at hi
          simp only [Result.ok.injEq] at h
          exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize keyed hk
    simp only [alloc.vec.Vec.new] at hys
    rw [hys]
    rw [hlen] at hq
    exact map_loop_forall₂ (by simpa using hq) (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; exact hy)
  have hs' := merge_sort_rel (key_le_rel lits') hk' hs
  generalize FE.mergeSort (keyF lits') = M at hs' ⊢
  have hlen' := hs'.length_eq
  obtain ⟨ys, hys, hq⟩ := map_loop sorted.val.length
    (fun j y => ∃ h : j < M.length, RNatPair y M[j])
    (fun o i => cedarc_kernel.assemble.sort_tbl_loop1 sorted o i) (by
      intro out i r h
      rw [cedarc_kernel.assemble.sort_tbl_loop1.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨⟨k, p⟩, hp, h1⟩ := bind_eq_ok h
        obtain ⟨_, e⟩ := index_eq_ok hp
        obtain ⟨out1, ho, h2⟩ := bind_eq_ok h1
        obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        have he := hs'.get hi (by omega)
        simp only [List.get_eq_getElem, ← e] at he
        exact Or.inl ⟨hi, _, out1, i1, ⟨by omega, he.2⟩, push_eq_ok ho, add1_eq_ok hi1, h3⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h3
  simp only [alloc.vec.Vec.new] at hys
  rw [hys]
  rw [hlen'] at hq
  exact map_loop_forall₂ (by simpa using hq) (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; exact hy)

/-- `canon_tbl` is `canonTbl` (`Assemble.lean:126`). -/
theorem canon_tbl_rel {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit}
    (hl : RLits lits lits') {tbl : alloc.vec.Vec (Usize × Usize)} {tbl' : List (Nat × Nat)}
    (ht : List.Forall₂ RNatPair tbl.val tbl') {r}
    (h : cedarc_kernel.assemble.canon_tbl lits tbl = ok r) :
    List.Forall₂ RNatPair r.val (canonTbl lits' tbl') := by
  unfold cedarc_kernel.assemble.canon_tbl at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [all_uids_rel hl ht hb] at h1
  unfold canonTbl
  split at h1
  · rename_i ha; rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]; exact sort_tbl_rel hl ht h1
  · rename_i ha; rw [ite_eq_right_of_eq_false _ _ (eq_false ha), clone_tbl_ok h1]; exact ht

/-! ### Heads -/

theorem head_len_rel {c : cedarc_kernel.ir.Code} {c' : Code} (hc : RCode c c') {n}
    (h : cedarc_kernel.assemble.head_len c = ok n) : n.val = headLen c' := by
  cases c <;> cases c' <;> simp only [RCode] at hc <;>
    simp only [cedarc_kernel.assemble.head_len, Result.ok.injEq] at h <;> subst h <;> rfl

theorem head_var_is_rel {e : cedarc_kernel.ir.Code} {e' : Code} (he : RCode e e')
    (v : cedarc_kernel.types.Var) {b} (h : cedarc_kernel.assemble.head_var_is e v = ok b) :
    b = (headVar e' == some (absVar v)) := by
  cases e <;> cases e' <;> simp only [RCode] at he <;>
    simp only [cedarc_kernel.assemble.head_var_is, Result.ok.injEq] at h
  all_goals try (subst h; rfl)
  rename_i w _ _ _ w' _ _ _
  rw [var_eq_ok _ _ h, ← he.1]
  simp [headVar, beq_eq_decide]

theorem with_head_rel {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit}
    (hl : RLits lits lits') {c : cedarc_kernel.ir.Code} {c' : Code} (hc : RCode c c')
    {tbl : alloc.vec.Vec (Usize × Usize)} {tbl' : List (Nat × Nat)}
    (ht : List.Forall₂ RNatPair tbl.val tbl') (d : Usize)
    {body : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {body' : List Cedarx.Instr}
    (hb : List.Forall₂ RInstr body.val body') {r}
    (h : cedarc_kernel.assemble.with_head lits c tbl d body = ok r) :
    List.Forall₂ RInstr r.val (withHead lits' c' tbl' d.val body') := by
  cases c <;> cases c' <;> simp only [RCode] at hc <;>
    simp only [cedarc_kernel.assemble.with_head] at h
  all_goals try (simp only [Result.ok.injEq] at h; subst h; exact hb)
  obtain ⟨v1, hv1, h1⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h2⟩ := bind_eq_ok h1
  obtain ⟨out, ho, h3⟩ := bind_eq_ok h2
  rw [clone_var_ok _ _ hv1] at ho
  rw [push_instrs_ok h3, push_instr_ok ho]
  simp only [withHead, alloc.vec.Vec.new]
  exact List.Forall₂.cons ⟨hc.1, canon_tbl_rel hl ht hv2, rfl⟩ hb

theorem tbl_of_rel {ur : alloc.vec.Vec Usize} (b : Usize) {et : alloc.vec.Vec (Usize × Usize)}
    {et' : List (Nat × Nat)} (het : List.Forall₂ RNatPair et.val et') {r}
    (h : cedarc_kernel.assemble.tbl_of ur b et = ok r) :
    List.Forall₂ RNatPair r.val ((ur.val.map (·.val)).map (·, b.val) ++ et') := by
  unfold cedarc_kernel.assemble.tbl_of at h
  obtain ⟨out, ho, h1⟩ := bind_eq_ok h
  have e0 := push_loop ur.val (fun x => [(x, b)])
    (fun o i => cedarc_kernel.assemble.tbl_of_loop0 ur b o i) (by
      intro out i r h
      rw [cedarc_kernel.assemble.tbl_of_loop0.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨out1, ho, h2⟩ := bind_eq_ok h1
        obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inl ⟨hi, out1, i1, push_eq_ok ho, add1_eq_ok hi1, h3⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ 0#usize out rfl ho
  have e1 := push_loop et.val (fun x => [x])
    (fun o i => cedarc_kernel.assemble.tbl_of_loop1 et o i) (by
      intro out i r h
      rw [cedarc_kernel.assemble.tbl_of_loop1.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨out1, ho, h2⟩ := bind_eq_ok h1
        obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inl ⟨hi, out1, i1, push_eq_ok ho, add1_eq_ok hi1, h3⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ 0#usize r rfl h1
  rw [flatMap_one_map] at e0 e1
  rw [e1, e0, show (alloc.vec.Vec.new (Usize × Usize)).val = [] from rfl]
  simp only [List.nil_append, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.map_id']
  refine List.rel_append ?_ het
  rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr (fun x _ => ⟨rfl, rfl⟩)

theorem intern_lit_a_rel {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit}
    (hl : RLits lits lits') {l : cedarc_kernel.bytecode.Lit} {l' : Cedarx.Lit} (hx : RLit l l') {r}
    (h : cedarc_kernel.compiler.intern_lit_a lits l = ok r) :
    RLits r.1 (internLitA lits' l').1 ∧ r.2.val = (internLitA lits' l').2 := by
  unfold cedarc_kernel.compiler.intern_lit_a at h
  obtain ⟨⟨c, k⟩, hc, h1⟩ := bind_eq_ok h
  change ok (c.lits, k) = ok r at h1
  simp only [Result.ok.injEq] at h1; subst h1
  exact intern_lit_rel (c' := ⟨lits'⟩) hl hx hc

theorem intern_uids_rel {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit}
    (hl : RLits lits lits') {us : alloc.vec.Vec cedarc_kernel.types.Uid} {us' : List EntityUID}
    (hu : List.Forall₂ RUid us.val us') {r}
    (h : cedarc_kernel.assemble.intern_uids lits us = ok r) :
    RLits r.1 (internUids lits' us').1 ∧ r.2.val.map (·.val) = (internUids lits' us').2 := by
  have hlen := hu.length_eq
  have : ∀ m (lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit) (L : Array Cedarx.Lit)
      (rs : alloc.vec.Vec Usize) (i : Usize) r, us.val.length - i.val = m → RLits lits L →
      cedarc_kernel.assemble.intern_uids_loop us lits rs i = ok r →
      RLits r.1 (internUids L (us'.drop i.val)).1 ∧
        r.2.val.map (·.val) = rs.val.map (·.val) ++ (internUids L (us'.drop i.val)).2 := by
    intro m
    induction m with
    | zero =>
      intro lits L rs i r hm hl h
      rw [cedarc_kernel.assemble.intern_uids_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi; omega
      · simp only [Result.ok.injEq] at h; subst h
        rw [List.drop_eq_nil_of_le (by omega)]; exact ⟨hl, by simp [internUids]⟩
    | succ m ih =>
      intro lits L rs i r hm hl h
      rw [cedarc_kernel.assemble.intern_uids_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨u, hu', h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hu'
        obtain ⟨u1, hu1, h2⟩ := bind_eq_ok h1
        rw [clone_uid_ok _ _ hu1] at h2
        obtain ⟨⟨l1, k⟩, hk, h3⟩ := bind_eq_ok h2
        obtain ⟨rs1, hrs1, h4⟩ := bind_eq_ok h3
        obtain ⟨i2, hi2, h5⟩ := bind_eq_ok h4
        have hr := hu.get hi (by omega)
        simp only [List.get_eq_getElem] at hr
        obtain ⟨e1, e2⟩ := intern_lit_a_rel hl (l := .Uid us.val[i.val]) (l' := .uid us'[i.val])
          (by exact hr) hk
        obtain ⟨f1, f2⟩ := ih l1 _ rs1 i2 r (by have := add1_eq_ok hi2; omega) e1 h5
        rw [List.drop_eq_getElem_cons (by omega)]
        simp only [internUids]
        rw [← add1_eq_ok hi2]
        refine ⟨f1, ?_⟩
        rw [f2, push_eq_ok hrs1, ← e2]
        simp
      · rename_i hi; rw [usize_lt_len] at hi; omega
  have := this _ lits lits' (alloc.vec.Vec.new Usize) 0#usize r rfl hl h
  simpa using this

/-! ### `asmX` -/

/-- A result of `asmX`: the literal table, the table and default of the head, the body. -/
def RAsm (p : alloc.vec.Vec cedarc_kernel.bytecode.Lit × alloc.vec.Vec (Usize × Usize) × Usize ×
      alloc.vec.Vec cedarc_kernel.bytecode.Instr)
    (q : Array Cedarx.Lit × List (Nat × Nat) × Nat × List Cedarx.Instr) : Prop :=
  RLits p.1 q.1 ∧ List.Forall₂ RNatPair p.2.1.val q.2.1 ∧ p.2.2.1.val = q.2.2.1 ∧
    List.Forall₂ RInstr p.2.2.2.val q.2.2.2

/-- A result of an `_acc` function of the assembler: `asmX lits' base c'`, with the body
    appended to `out`. -/
def XA (c' : Code) (lits' : Array Cedarx.Lit) (base : Nat)
    (out : alloc.vec.Vec cedarc_kernel.bytecode.Instr)
    (r : alloc.vec.Vec cedarc_kernel.bytecode.Lit × alloc.vec.Vec (Usize × Usize) × Usize ×
      alloc.vec.Vec cedarc_kernel.bytecode.Instr) : Prop :=
  ∃ q, asmX lits' base c' = .ok q ∧ RLits r.1 q.1 ∧ List.Forall₂ RNatPair r.2.1.val q.2.1 ∧
    r.2.2.1.val = q.2.2.1 ∧ ∃ L, r.2.2.2.val = out.val ++ L ∧ List.Forall₂ RInstr L q.2.2.2

/-- `asm_x_acc` appends `asmX` from `off + out.len()` to `out`. -/
def PXA (c : cedarc_kernel.ir.Code) : Prop :=
  ∀ (c' : Code) lits lits' (off : Usize) out r, RCode c c' → RLits lits lits' →
    cedarc_kernel.assemble.asm_x_acc lits off c out = ok (.Ok r) →
    XA c' lits' (off.val + out.val.length) out r

/-- `asm_head_acc` appends `asmX` from `off + out.len() + headLen c`, with its head. -/
def PHA (c : cedarc_kernel.ir.Code) : Prop :=
  ∀ (c' : Code) lits lits' (off : Usize) out r, RCode c c' → RLits lits lits' →
    cedarc_kernel.assemble.asm_head_acc lits off c out = ok (.Ok r) →
    ∃ q, asmX lits' (off.val + out.val.length + headLen c') c' = .ok q ∧ RLits r.1 q.1 ∧
      ∃ L, r.2.val = out.val ++ L ∧ List.Forall₂ RInstr L (withHead q.1 c' q.2.1 q.2.2.1 q.2.2.2)

theorem okOk_inj {α ε : Type} {a b : α}
    (h : (ok (core.result.Result.Ok a) : Aeneas.Std.Result (core.result.Result α ε)) = ok (.Ok b)) :
    a = b := by
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; exact h

theorem two_val : (2#usize : Usize).val = 2 := rfl
theorem three_val : (3#usize : Usize).val = 3 := rfl

/-- `asm_head_acc` is `asm_x_acc`, after a placeholder for the head of a `uidIn` that is set
    to its `jmpAct` at the end. -/
theorem head_acc_rel (c : cedarc_kernel.ir.Code) (hx : PXA c) : PHA c := by
  intro c' lits lits' off out r hc hl h
  rw [cedarc_kernel.assemble.asm_head_acc.eq_def] at h
  cases c
  case UidIn v us t e =>
    zs h
    obtain ⟨out1, ho1, h1⟩ := bind_eq_ok h
    obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
    cases r1 with
    | Err _ => simp at h2
    | Ok p =>
    obtain ⟨l1, t1, d, out2⟩ := p
    obtain ⟨⟨l1', t1', d', b1'⟩, hq, hl1, ht1, hd, L, hL, hLq⟩ := hx c' lits lits' off out1 _ hc hl hr1
    dsimp only at *
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
    obtain ⟨v2, hv2, h4⟩ := bind_eq_ok h3
    obtain ⟨r2, hr2, h5⟩ := bind_eq_ok h4
    cases r2 with
    | Err _ => simp at h5
    | Ok out3 =>
    zs h5
    have := okOk_inj h5; subst this
    rw [clone_var_ok _ _ hv1] at hr2
    rw [push_instr_ok ho1] at hL hq
    have hout3 := set_instr_at hL (len_val _) hr2
    rw [List.length_append, List.length_singleton, ← Nat.add_assoc] at hq
    cases c' <;> simp only [RCode] at hc
    refine ⟨_, hq, hl1, .JmpAct v v2 d :: L, by rw [hout3]; simp, ?_⟩
    exact .cons ⟨hc.1, canon_tbl_rel hl1 ht1 hv2, hd⟩ hLq
  all_goals
    zs h
    obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => simp at h1
    | Ok p =>
    obtain ⟨l1, t1, d, o1⟩ := p
    zs h1
    have := okOk_inj h1; subst this
    obtain ⟨q, hq, hl1, -, -, L, hL, hLq⟩ := hx c' lits lits' off out _ hc hl hr1
    cases c' <;> simp only [RCode] at hc
    exact ⟨q, hq, hl1, L, hL, hLq⟩

/-- The cases of `asm_x_acc` with one instruction. -/
theorem one_acc_case {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit}
    (hl : RLits lits lits') {off b : Usize} {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr}
    (hb : b.val = off.val + out.val.length) {i : cedarc_kernel.bytecode.Instr} {i' : Cedarx.Instr}
    (hi : RInstr i i') {r}
    (h : (do
      let v ← cedarc_kernel.compiler.push_instr out i
      ok (core.result.Result.Ok (lits, alloc.vec.Vec.new (Usize × Usize), b, v)) :
        Aeneas.Std.Result (core.result.Result _ cedarc_kernel.err.CompileErr)) = ok (.Ok r)) :
    RLits r.1 lits' ∧ List.Forall₂ RNatPair r.2.1.val [] ∧ r.2.2.1.val = off.val + out.val.length ∧
      ∃ L, r.2.2.2.val = out.val ++ L ∧ List.Forall₂ RInstr L [i'] := by
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  have := okOk_inj h1; subst this
  exact ⟨hl, List.Forall₂.nil, hb, [i], push_instr_ok hv, .cons hi .nil⟩

/-- `asm_branch_acc`: `t`, a `jmp` placeholder, `e`, with the placeholder `x` in front of `t`
    set to the `jmpIfFalse` of the start of `e`. -/
theorem asm_branch_acc_rel {t e : cedarc_kernel.ir.Code} (iht : PHA t) (ihe : PHA e)
    {t' e' : Code} (ht : RCode t t') (he : RCode e e')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    {off p : Usize} {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {A x}
    (hout : out.val = A ++ [x]) (hp : p.val = A.length) {r}
    (h : cedarc_kernel.assemble.asm_branch_acc lits off p t e out = ok (.Ok r)) :
    ∃ qt qe, asmX lits' (off.val + out.val.length + headLen t') t' = .ok qt ∧
      asmX qt.1 (off.val + out.val.length + (withHead qt.1 t' qt.2.1 qt.2.2.1 qt.2.2.2).length + 1 +
        headLen e') e' = .ok qe ∧ RLits r.1 qe.1 ∧
      ∃ L, r.2.val = A ++ L ∧ List.Forall₂ RInstr L
        (.jmpIfFalse (off.val + out.val.length + (withHead qt.1 t' qt.2.1 qt.2.2.1 qt.2.2.2).length + 1) ::
          (withHead qt.1 t' qt.2.1 qt.2.2.1 qt.2.2.2 ++
            .jmp (off.val + out.val.length + (withHead qt.1 t' qt.2.1 qt.2.2.1 qt.2.2.2).length + 1 +
              (withHead qe.1 e' qe.2.1 qe.2.2.1 qe.2.2.2).length) ::
            withHead qe.1 e' qe.2.1 qe.2.2.1 qe.2.2.2)) := by
  rw [cedarc_kernel.assemble.asm_branch_acc.eq_def] at h
  obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
  cases r1 with
  | Err _ => simp at h1
  | Ok p1 =>
  obtain ⟨l1, out1⟩ := p1
  obtain ⟨⟨l1', tt, td, tb⟩, hq1, hl1, Lt, hLt, hti⟩ := iht t' lits lits' off out _ ht hl hr1
  dsimp only at *
  zs h1
  obtain ⟨out2, ho2, h2⟩ := bind_eq_ok h1
  obtain ⟨r2, hr2, h3⟩ := bind_eq_ok h2
  rcases add_nat_ok hr2 with ⟨le, rfl, hle⟩ | rfl
  swap; · simp at h3
  zs h3
  obtain ⟨r3, hr3, h4⟩ := bind_eq_ok h3
  cases r3 with
  | Err _ => simp at h4
  | Ok out3 =>
  zs h4
  obtain ⟨r4, hr4, h5⟩ := bind_eq_ok h4
  cases r4 with
  | Err _ => simp at h5
  | Ok p2 =>
  obtain ⟨l2, out4⟩ := p2
  obtain ⟨⟨l2', et, ed, eb⟩, hq2, hl2, Le, hLe, hei⟩ := ihe e' l1 l1' off out3 _ he hl1 hr4
  dsimp only at *
  obtain ⟨r5, hr5, h6⟩ := bind_eq_ok h5
  rcases add_nat_ok hr5 with ⟨lend, rfl, hlend⟩ | rfl
  swap; · simp at h6
  zs h6
  obtain ⟨r6, hr6, h7⟩ := bind_eq_ok h6
  cases r6 with
  | Err _ => simp at h7
  | Ok out5 =>
  have := okOk_inj h7; subst this
  have hout2 : out2.val = A ++ [x] ++ (Lt ++ [.Halt]) := by
    rw [push_instr_ok ho2, hLt, hout]; simp
  have hout3 := set_instr_at hout2 hp hr3
  have hout5 := set_instr_at (A := A ++ [.JmpIfFalse le] ++ Lt) (L := Le) (x := .Halt) (by rw [hLe, hout3]; simp)
    (by rw [len_val, hLt, hout]; simp) hr6
  have nt := hti.length_eq
  have ne := hei.length_eq
  have hlen3 : out3.val.length = out.val.length + Lt.length + 1 := by rw [hout3, hout]; simp; omega
  rw [len_val, push_instr_ok ho2, hLt] at hle
  rw [len_val, hLe] at hlend
  simp only [List.length_append, List.length_singleton] at hle hlend
  have e2 : off.val + out3.val.length =
      off.val + out.val.length + (withHead l1' t' tt td tb).length + 1 := by omega
  rw [e2] at hq2
  refine ⟨(l1', tt, td, tb), (l2', et, ed, eb), hq1, hq2, hl2,
    [.JmpIfFalse le] ++ Lt ++ [.Jmp lend] ++ Le, by rw [hout5]; simp, ?_⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine .cons (show le.val = _ by omega) (List.rel_append hti (.cons ?_ hei))
  show lend.val = _
  omega

/-- The `uidIn v us t e` case of `asm_x_acc`. -/
theorem asm_uid_in_acc_rel {v : cedarc_kernel.types.Var} {us t e} (iht : PHA t) (ihe : PHA e)
    (ihex : PXA e) {us' t' e'} (hus : List.Forall₂ RUid us.val us') (ht : RCode t t') (he : RCode e e')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    {off b : Usize} {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {r}
    (hb : b.val = off.val + out.val.length)
    (h : cedarc_kernel.assemble.asm_uid_in_acc lits off b v us t e out = ok (.Ok r)) :
    XA (.uidIn (absVar v) us' t' e') lits' (off.val + out.val.length) out r := by
  rw [cedarc_kernel.assemble.asm_uid_in_acc.eq_def] at h
  obtain ⟨⟨l1, ur⟩, hiu, h0⟩ := bind_eq_ok h
  obtain ⟨hl1, hur⟩ := intern_uids_rel hl hus hiu
  obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h0
  cases r1 with
  | Err _ => simp at h1
  | Ok p =>
  obtain ⟨l2, out1⟩ := p
  obtain ⟨⟨l2', tt, td, tb⟩, hq1, hl2, Lt, hLt, hti⟩ := iht t' l1 _ off out _ ht hl1 hr1
  dsimp only at *
  obtain ⟨out2, ho2, h2⟩ := bind_eq_ok h1
  obtain ⟨c1, hc1, h3⟩ := bind_eq_ok h2
  rw [head_var_is_rel he v hc1] at h3
  have hout2 : out2.val = out.val ++ Lt ++ [.Halt] := by rw [push_instr_ok ho2, hLt]
  have nt := hti.length_eq
  have e1 : off.val + out2.val.length =
      off.val + out.val.length + (withHead l2' t' tt td tb).length + 1 := by
    rw [hout2]; simp only [List.length_append, List.length_singleton]; omega
  unfold XA
  rw [asmX]; simp only [hq1, eok_bind]
  split at h3
  · rename_i hhv
    simp only [hhv, ↓reduceIte]
    obtain ⟨r4, hr4, h5⟩ := bind_eq_ok h3
    cases r4 with
    | Err _ => simp at h5
    | Ok p =>
    obtain ⟨l3, et, ed, out3⟩ := p
    obtain ⟨⟨l3', et', ed', eb'⟩, hq2, hl3, het, hed, Le, hLe, heb⟩ :=
      ihex e' l2 l2' off out2 _ he hl2 hr4
    dsimp only at *
    rw [e1] at hq2
    rw [hq2]; simp only [eok_bind]
    zs h5
    obtain ⟨r5, hr5, h6⟩ := bind_eq_ok h5
    rcases add_nat_ok hr5 with ⟨lend, rfl, hlend⟩ | rfl
    swap; · simp at h6
    zs h6
    obtain ⟨r6, hr6, h7⟩ := bind_eq_ok h6
    cases r6 with
    | Err _ => simp at h7
    | Ok out4 =>
    zs h7
    obtain ⟨v1, hv1, h8⟩ := bind_eq_ok h7
    have := okOk_inj h8; subst this
    have hout4 := set_instr_at (A := out.val ++ Lt) (L := Le) (by rw [hLe, hout2])
      (by rw [len_val, hLt]) hr6
    have ne := heb.length_eq
    rw [len_val, hLe, List.length_append] at hlend
    refine ⟨_, rfl, hl3, ?_, hed, Lt ++ [.Jmp lend] ++ Le, by rw [hout4]; simp, ?_⟩
    · have := tbl_of_rel b het hv1
      rw [hur, hb] at this; exact this
    · refine List.rel_append (List.rel_append hti (.cons ?_ .nil)) heb
      show lend.val = _
      omega
  · rename_i hhv
    simp only [Bool.not_eq_true] at hhv
    simp only [hhv, Bool.false_eq_true, ↓reduceIte]
    zs h3
    obtain ⟨r4, hr4, h5⟩ := bind_eq_ok h3
    rcases add_nat_ok hr4 with ⟨le, rfl, hle⟩ | rfl
    swap; · simp at h5
    zs h5
    obtain ⟨r5, hr5, h6⟩ := bind_eq_ok h5
    cases r5 with
    | Err _ => simp at h6
    | Ok p =>
    obtain ⟨l3, out3⟩ := p
    obtain ⟨⟨l3', et', ed', eb'⟩, hq2, hl3, Le, hLe, hei⟩ := ihe e' l2 l2' off out2 _ he hl2 hr5
    dsimp only at *
    rw [e1] at hq2
    rw [hq2]; simp only [eok_bind]
    obtain ⟨r6, hr6, h7⟩ := bind_eq_ok h6
    rcases add_nat_ok hr6 with ⟨lend, rfl, hlend⟩ | rfl
    swap; · simp at h7
    zs h7
    obtain ⟨r7, hr7, h8⟩ := bind_eq_ok h7
    cases r7 with
    | Err _ => simp at h8
    | Ok out4 =>
    zs h8
    obtain ⟨v1, hv1, h9⟩ := bind_eq_ok h8
    have := okOk_inj h9; subst this
    have hout4 := set_instr_at (A := out.val ++ Lt) (L := Le) (by rw [hLe, hout2])
      (by rw [len_val, hLt]) hr7
    have ne := hei.length_eq
    rw [len_val] at hle
    rw [len_val, hLe, List.length_append] at hlend
    refine ⟨_, rfl, hl3, ?_, ?_, Lt ++ [.Jmp lend] ++ Le, by rw [hout4]; simp, ?_⟩
    · have := tbl_of_rel b (et' := []) List.Forall₂.nil hv1
      rw [hur, List.append_nil, hb] at this; exact this
    · show le.val = _
      dsimp only
      omega
    · refine List.rel_append (List.rel_append hti (.cons ?_ .nil)) hei
      show lend.val = _
      omega

/-- The `typeIs v ety t e` case of `asm_x_acc`. -/
theorem asm_type_is_acc_rel {v : cedarc_kernel.types.Var} {ety t e} (iht : PHA t) (ihe : PHA e)
    {ety' t' e'} (hety : RName ety ety') (ht : RCode t t') (he : RCode e e')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    {off b : Usize} {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {r}
    (hb : b.val = off.val + out.val.length)
    (h : cedarc_kernel.assemble.asm_type_is_acc lits off b v ety t e out = ok (.Ok r)) :
    XA (.typeIs (absVar v) ety' t' e') lits' (off.val + out.val.length) out r := by
  rw [cedarc_kernel.assemble.asm_type_is_acc.eq_def] at h
  obtain ⟨w1, hw1, h1⟩ := bind_eq_ok h
  obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h1
  obtain ⟨w2, hw2, h3⟩ := bind_eq_ok h2
  obtain ⟨o2, ho2, h4⟩ := bind_eq_ok h3
  zs h4
  obtain ⟨o3, ho3, h5⟩ := bind_eq_ok h4
  obtain ⟨r1, hr1, h6⟩ := bind_eq_ok h5
  cases r1 with
  | Err _ => simp at h6
  | Ok p =>
  obtain ⟨l1, out4⟩ := p
  zs h6
  have := okOk_inj h6; subst this
  rw [clone_var_ok _ _ hw1] at ho1
  rw [clone_name_ok _ _ hw2] at ho2
  have hA : o3.val = (out.val ++ [.LoadVar v, .IsType ety]) ++ [.Halt] := by
    rw [push_instr_ok ho3, push_instr_ok ho2, push_instr_ok ho1]; simp
  obtain ⟨⟨l1', tt, td, tb⟩, ⟨l2', et, ed, eb⟩, hq1, hq2, hl2, L, hL, hLq⟩ :=
    asm_branch_acc_rel iht ihe ht he hl hA
      (by rw [len_val, push_instr_ok ho2, push_instr_ok ho1]; simp) hr1
  dsimp only at *
  have e0 : off.val + o3.val.length = off.val + out.val.length + 3 := by
    rw [hA]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [e0] at hq1 hq2 hLq
  unfold XA
  rw [asmX]; simp only [hq1, eok_bind]; rw [hq2]; simp only [eok_bind]
  refine ⟨_, rfl, hl2, List.Forall₂.nil, hb, [.LoadVar v, .IsType ety] ++ L, by rw [hL]; simp, ?_⟩
  simp only [List.nil_append, List.append_assoc, List.cons_append]
  exact .cons rfl (.cons hety hLq)

/-- The `guard m t` case of `asm_x_acc`. -/
theorem asm_guard_acc_rel {m t} (iht : PHA t) {m' t'} (hm : RMExpr m m') (ht : RCode t t')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    {off b : Usize} {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {r}
    (hb : b.val = off.val + out.val.length)
    (h : cedarc_kernel.assemble.asm_guard_acc lits off b m t out = ok (.Ok r)) :
    XA (.guard m' t') lits' (off.val + out.val.length) out r := by
  rw [cedarc_kernel.assemble.asm_guard_acc.eq_def] at h
  obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
  cases r1 with
  | Err _ => simp at h1
  | Ok p =>
  obtain ⟨l1, o1⟩ := p
  obtain ⟨⟨l1', ci'⟩, hq1, hl1, Lc, hLc, hci⟩ := compile_expr_acc_rel hl off hm hr1
  dsimp only at *
  zs h1
  obtain ⟨o2, ho2, h3⟩ := bind_eq_ok h1
  obtain ⟨r2, hr2, h4⟩ := bind_eq_ok h3
  cases r2 with
  | Err _ => simp at h4
  | Ok p =>
  obtain ⟨l2, o3⟩ := p
  obtain ⟨⟨l2', tt, td, tb⟩, hq2, hl2, Lt, hLt, hti⟩ := iht t' l1 l1' off o2 _ ht hl1 hr2
  dsimp only at *
  obtain ⟨r3, hr3, h5⟩ := bind_eq_ok h4
  rcases add_nat_ok hr3 with ⟨lend, rfl, hlend⟩ | rfl
  swap; · simp at h5
  zs h5
  obtain ⟨r4, hr4, h6⟩ := bind_eq_ok h5
  cases r4 with
  | Err _ => simp at h6
  | Ok o4 =>
  have := okOk_inj h6; subst this
  have ho2v : o2.val = out.val ++ Lc ++ [.Halt] := by rw [push_instr_ok ho2, hLc]
  have ho4 := set_instr_at (A := out.val ++ Lc) (L := Lt) (by rw [hLt, ho2v])
    (by rw [len_val, hLc]) hr4
  have nc := hci.length_eq
  have nt := hti.length_eq
  have e1 : off.val + o2.val.length = off.val + out.val.length + ci'.length + 1 := by
    rw [ho2v]; simp only [List.length_append, List.length_singleton]; omega
  rw [e1] at hq2
  rw [len_val, hLt, List.length_append] at hlend
  unfold XA
  rw [asmX]; simp only [hq1, eok_bind]; rw [hq2]; simp only [eok_bind]
  refine ⟨_, rfl, hl2, List.Forall₂.nil, hb, Lc ++ [.JmpIfFalse lend] ++ Lt,
    by rw [ho4]; simp, ?_⟩
  refine List.rel_append (List.rel_append hci (.cons ?_ .nil)) hti
  show lend.val = _
  omega

/-- The `seq x y` case of `asm_x_acc`. -/
theorem asm_seq_acc_rel {x y : cedarc_kernel.ir.Code} (ihx : PHA x) (ihy : PHA y) {x' y' : Code}
    (hx : RCode x x') (hy : RCode y y')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    {off b : Usize} {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {r}
    (hb : b.val = off.val + out.val.length)
    (h : cedarc_kernel.assemble.asm_seq_acc lits off b x y out = ok (.Ok r)) :
    XA (.seq x' y') lits' (off.val + out.val.length) out r := by
  rw [cedarc_kernel.assemble.asm_seq_acc.eq_def] at h
  obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
  cases r1 with
  | Err _ => simp at h1
  | Ok p =>
  obtain ⟨l1, out1⟩ := p
  obtain ⟨⟨l1', xt, xd, xb⟩, hq1, hl1, Lx, hLx, hxi⟩ := ihx x' lits lits' off out _ hx hl hr1
  dsimp only at *
  obtain ⟨r2, hr2, h2⟩ := bind_eq_ok h1
  cases r2 with
  | Err _ => simp at h2
  | Ok p =>
  obtain ⟨l2, out2⟩ := p
  obtain ⟨⟨l2', yt, yd, yb⟩, hq2, hl2, Ly, hLy, hyi⟩ := ihy y' l1 l1' off out1 _ hy hl1 hr2
  dsimp only at *
  have := okOk_inj h2; subst this
  have nx := hxi.length_eq
  have e1 : off.val + out1.val.length = off.val + out.val.length + (withHead l1' x' xt xd xb).length := by
    rw [hLx, List.length_append]; omega
  rw [e1] at hq2
  unfold XA
  rw [asmX]; simp only [hq1, eok_bind]; rw [hq2]; simp only [eok_bind]
  exact ⟨_, rfl, hl2, List.Forall₂.nil, hb, Lx ++ Ly, by rw [hLy, hLx, List.append_assoc],
    List.rel_append hxi hyi⟩

/-- The `cond t e` case of `asm_x_acc`. -/
theorem asm_cond_acc_rel {t e : cedarc_kernel.ir.Code} (iht : PHA t) (ihe : PHA e) {t' e' : Code}
    (ht : RCode t t') (he : RCode e e')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    {off b : Usize} {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {r}
    (hb : b.val = off.val + out.val.length)
    (h : cedarc_kernel.assemble.asm_cond_acc lits off b t e out = ok (.Ok r)) :
    XA (.cond t' e') lits' (off.val + out.val.length) out r := by
  rw [cedarc_kernel.assemble.asm_cond_acc.eq_def] at h
  zs h
  obtain ⟨o1, ho1, h1⟩ := bind_eq_ok h
  obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
  cases r1 with
  | Err _ => simp at h2
  | Ok p =>
  obtain ⟨l1, out2⟩ := p
  zs h2
  have := okOk_inj h2; subst this
  have hA : o1.val = out.val ++ [.Halt] := push_instr_ok ho1
  obtain ⟨⟨l1', tt, td, tb⟩, ⟨l2', et, ed, eb⟩, hq1, hq2, hl2, L, hL, hLq⟩ :=
    asm_branch_acc_rel iht ihe ht he hl hA (len_val _) hr1
  dsimp only at *
  have e0 : off.val + o1.val.length = off.val + out.val.length + 1 := by
    rw [hA, List.length_append, List.length_singleton]; omega
  rw [e0] at hq1 hq2 hLq
  unfold XA
  rw [asmX]; simp only [hq1, eok_bind]; rw [hq2]; simp only [eok_bind]
  refine ⟨_, rfl, hl2, List.Forall₂.nil, hb, L, hL, ?_⟩
  simp only [List.nil_append, List.append_assoc, List.cons_append]
  exact hLq

/-- The `handle x h` case of `asm_x_acc`. -/
theorem asm_handle_acc_rel {x y : cedarc_kernel.ir.Code} (ihx : PHA x) (ihy : PHA y) {x' y' : Code}
    (hx : RCode x x') (hy : RCode y y')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    {off b : Usize} {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {r}
    (hb : b.val = off.val + out.val.length)
    (h : cedarc_kernel.assemble.asm_handle_acc lits off b x y out = ok (.Ok r)) :
    XA (.handle x' y') lits' (off.val + out.val.length) out r := by
  rw [cedarc_kernel.assemble.asm_handle_acc.eq_def] at h
  zs h
  obtain ⟨o1, ho1, h1⟩ := bind_eq_ok h
  obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
  cases r1 with
  | Err _ => simp at h2
  | Ok p =>
  obtain ⟨l1, o2⟩ := p
  obtain ⟨⟨l1', xt, xd, xb⟩, hq1, hl1, Lx, hLx, hxi⟩ := ihx x' lits lits' off o1 _ hx hl hr1
  dsimp only at *
  obtain ⟨o3, ho3, h3⟩ := bind_eq_ok h2
  obtain ⟨o4, ho4, h4⟩ := bind_eq_ok h3
  obtain ⟨r2, hr2, h5⟩ := bind_eq_ok h4
  rcases add_nat_ok hr2 with ⟨lh, rfl, hlh⟩ | rfl
  swap; · simp at h5
  zs h5
  obtain ⟨r3, hr3, h6⟩ := bind_eq_ok h5
  cases r3 with
  | Err _ => simp at h6
  | Ok o5 =>
  zs h6
  obtain ⟨r4, hr4, h7⟩ := bind_eq_ok h6
  cases r4 with
  | Err _ => simp at h7
  | Ok p =>
  obtain ⟨l2, o6⟩ := p
  obtain ⟨⟨l2', yt, yd, yb⟩, hq2, hl2, Ly, hLy, hyi⟩ := ihy y' l1 l1' off o5 _ hy hl1 hr4
  dsimp only at *
  obtain ⟨r5, hr5, h8⟩ := bind_eq_ok h7
  rcases add_nat_ok hr5 with ⟨lend, rfl, hlend⟩ | rfl
  swap; · simp at h8
  zs h8
  obtain ⟨r6, hr6, h9⟩ := bind_eq_ok h8
  cases r6 with
  | Err _ => simp at h9
  | Ok o7 =>
  have := okOk_inj h9; subst this
  have ho1v := push_instr_ok ho1
  have ho4v : o4.val = out.val ++ [.Halt] ++ (Lx ++ [.TryEnd, .Halt]) := by
    rw [push_instr_ok ho4, push_instr_ok ho3, hLx, ho1v]; simp
  have ho5 := set_instr_at ho4v (len_val _) hr3
  have ho7 := set_instr_at (A := out.val ++ [.TryBeg lh] ++ Lx ++ [.TryEnd]) (L := Ly) (x := .Halt)
    (by rw [hLy, ho5]; simp) (by rw [len_val, push_instr_ok ho3, hLx, ho1v]; simp) hr6
  have nx := hxi.length_eq
  have ny := hyi.length_eq
  rw [len_val, ho4v] at hlh
  rw [len_val, hLy, ho5] at hlend
  simp only [List.length_append, List.length_cons, List.length_nil] at hlh hlend
  have e0 : off.val + o1.val.length = off.val + out.val.length + 1 := by
    rw [ho1v, List.length_append, List.length_singleton]; omega
  have e1 : off.val + o5.val.length =
      off.val + out.val.length + 1 + (withHead l1' x' xt xd xb).length + 2 := by
    rw [ho5]; simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  rw [e0] at hq1
  rw [e1] at hq2
  unfold XA
  rw [asmX]; simp only [hq1, eok_bind]; rw [hq2]; simp only [eok_bind]
  refine ⟨_, rfl, hl2, List.Forall₂.nil, hb, [.TryBeg lh] ++ Lx ++ [.TryEnd, .Jmp lend] ++ Ly,
    by rw [ho7]; simp, ?_⟩
  simp only [List.nil_append, List.append_assoc, List.cons_append]
  refine .cons (show lh.val = _ by omega) (List.rel_append hxi (.cons trivial (.cons ?_ hyi)))
  show lend.val = _
  omega

theorem asm_x_acc_all (c : cedarc_kernel.ir.Code) : PXA c := by
  induction c with
  | Expr m =>
    intro c' lits lits' off out r hc hl h
    cases c' <;> simp only [RCode] at hc
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def] at h; zs h
    obtain ⟨r0, hr0, h0⟩ := bind_eq_ok h
    rcases add_nat_ok hr0 with ⟨b, rfl, hb⟩ | rfl
    swap; · simp at h0
    zs h0
    rw [len_val] at hb
    obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h0
    cases r1 with
    | Err _ => simp at h1
    | Ok p =>
    obtain ⟨l1, o1⟩ := p
    obtain ⟨⟨l1', ci'⟩, hq, hl1, L, hL, hLq⟩ := compile_expr_acc_rel hl off hc hr1
    dsimp only at *
    have := okOk_inj h1; subst this
    unfold XA; rw [asmX, hq]
    exact ⟨_, rfl, hl1, List.Forall₂.nil, hb, L, hL, hLq⟩
  | ActionEq uid =>
    intro c' lits lits' off out r hc hl h
    cases c' <;> simp only [RCode] at hc
    rename_i uid'
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def] at h; zs h
    obtain ⟨r0, hr0, h0⟩ := bind_eq_ok h
    rcases add_nat_ok hr0 with ⟨b, rfl, hb⟩ | rfl
    swap; · simp at h0
    zs h0
    rw [len_val] at hb
    obtain ⟨u1, hu1, h1⟩ := bind_eq_ok h0
    rw [clone_uid_ok _ _ hu1] at h1
    obtain ⟨⟨l1, k⟩, hk, h2⟩ := bind_eq_ok h1
    obtain ⟨e1, e2⟩ := intern_lit_a_rel hl (l := .Uid uid) (l' := .uid uid') (by exact hc) hk
    obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨o2, ho2, h4⟩ := bind_eq_ok h3
    obtain ⟨o3, ho3, h5⟩ := bind_eq_ok h4
    have := okOk_inj h5; subst this
    refine ⟨((internLitA lits' (.uid uid')).1, [], off.val + out.val.length,
      [.loadVar .action, .pushUid (internLitA lits' (.uid uid')).2, .eq]),
      by rw [asmX], e1, List.Forall₂.nil, hb, [.LoadVar .Action, .PushUid k, .Eq], ?_, ?_⟩
    · rw [push_instr_ok ho3, push_instr_ok ho2, push_instr_ok ho1]; simp
    · exact .cons rfl (.cons e2 (.cons trivial .nil))
  | UidIn v us t e iht ihe =>
    intro c' lits lits' off out r hc hl h
    cases c' <;> simp only [RCode] at hc
    rename_i v' us' t' e'
    obtain ⟨rfl, hus, ht, he⟩ := hc
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def] at h; zs h
    obtain ⟨r0, hr0, h0⟩ := bind_eq_ok h
    rcases add_nat_ok hr0 with ⟨b, rfl, hb⟩ | rfl
    swap; · simp at h0
    zs h0
    rw [len_val] at hb
    exact asm_uid_in_acc_rel (head_acc_rel t iht) (head_acc_rel e ihe) ihe hus ht he hl hb h0
  | TypeIs v ety t e iht ihe =>
    intro c' lits lits' off out r hc hl h
    cases c' <;> simp only [RCode] at hc
    rename_i v' ety' t' e'
    obtain ⟨rfl, hety, ht, he⟩ := hc
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def] at h; zs h
    obtain ⟨r0, hr0, h0⟩ := bind_eq_ok h
    rcases add_nat_ok hr0 with ⟨b, rfl, hb⟩ | rfl
    swap; · simp at h0
    zs h0
    rw [len_val] at hb
    exact asm_type_is_acc_rel (head_acc_rel t iht) (head_acc_rel e ihe) hety ht he hl hb h0
  | Lit v =>
    intro c' lits lits' off out r hc hl h
    cases c' <;> simp only [RCode] at hc
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def] at h; zs h
    obtain ⟨r0, hr0, h0⟩ := bind_eq_ok h
    rcases add_nat_ok hr0 with ⟨b, rfl, hb⟩ | rfl
    swap; · simp at h0
    zs h0
    rw [len_val] at hb
    subst hc
    unfold XA; rw [asmX]
    exact ⟨_, rfl, one_acc_case hl hb (i := .PushBool v) (i' := .pushBool v) rfl h0⟩
  | Pick d =>
    intro c' lits lits' off out r hc hl h
    cases c' <;> simp only [RCode] at hc
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def] at h; zs h
    obtain ⟨r0, hr0, h0⟩ := bind_eq_ok h
    rcases add_nat_ok hr0 with ⟨b, rfl, hb⟩ | rfl
    swap; · simp at h0
    zs h0
    rw [len_val] at hb
    unfold XA; rw [asmX]
    exact ⟨_, rfl, one_acc_case hl hb (i := .Pick d) (i' := .pick _) hc h0⟩
  | SetRes k =>
    intro c' lits lits' off out r hc hl h
    cases c' <;> simp only [RCode] at hc
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def] at h; zs h
    obtain ⟨r0, hr0, h0⟩ := bind_eq_ok h
    rcases add_nat_ok hr0 with ⟨b, rfl, hb⟩ | rfl
    swap; · simp at h0
    zs h0
    rw [len_val] at hb
    unfold XA; rw [asmX]
    exact ⟨_, rfl, one_acc_case hl hb (i := .SetRes k) (i' := .setRes _) hc h0⟩
  | SetErr k =>
    intro c' lits lits' off out r hc hl h
    cases c' <;> simp only [RCode] at hc
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def] at h; zs h
    obtain ⟨r0, hr0, h0⟩ := bind_eq_ok h
    rcases add_nat_ok hr0 with ⟨b, rfl, hb⟩ | rfl
    swap; · simp at h0
    zs h0
    rw [len_val] at hb
    unfold XA; rw [asmX]
    exact ⟨_, rfl, one_acc_case hl hb (i := .SetErr k) (i' := .setErr _) hc h0⟩
  | Seq x y ihx ihy =>
    intro c' lits lits' off out r hc hl h
    cases c' <;> simp only [RCode] at hc
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def] at h; zs h
    obtain ⟨r0, hr0, h0⟩ := bind_eq_ok h
    rcases add_nat_ok hr0 with ⟨b, rfl, hb⟩ | rfl
    swap; · simp at h0
    zs h0
    rw [len_val] at hb
    exact asm_seq_acc_rel (head_acc_rel x ihx) (head_acc_rel y ihy) hc.1 hc.2 hl hb h0
  | Cond t e iht ihe =>
    intro c' lits lits' off out r hc hl h
    cases c' <;> simp only [RCode] at hc
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def] at h; zs h
    obtain ⟨r0, hr0, h0⟩ := bind_eq_ok h
    rcases add_nat_ok hr0 with ⟨b, rfl, hb⟩ | rfl
    swap; · simp at h0
    zs h0
    rw [len_val] at hb
    exact asm_cond_acc_rel (head_acc_rel t iht) (head_acc_rel e ihe) hc.1 hc.2 hl hb h0
  | Handle x y ihx ihy =>
    intro c' lits lits' off out r hc hl h
    cases c' <;> simp only [RCode] at hc
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def] at h; zs h
    obtain ⟨r0, hr0, h0⟩ := bind_eq_ok h
    rcases add_nat_ok hr0 with ⟨b, rfl, hb⟩ | rfl
    swap; · simp at h0
    zs h0
    rw [len_val] at hb
    exact asm_handle_acc_rel (head_acc_rel x ihx) (head_acc_rel y ihy) hc.1 hc.2 hl hb h0
  | Guard m t iht =>
    intro c' lits lits' off out r hc hl h
    cases c' <;> simp only [RCode] at hc
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def] at h; zs h
    obtain ⟨r0, hr0, h0⟩ := bind_eq_ok h
    rcases add_nat_ok hr0 with ⟨b, rfl, hb⟩ | rfl
    swap; · simp at h0
    zs h0
    rw [len_val] at hb
    exact asm_guard_acc_rel (head_acc_rel t iht) hc.1 hc.2 hl hb h0
  | Halt =>
    intro c' lits lits' off out r hc hl h
    cases c' <;> simp only [RCode] at hc
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def] at h; zs h
    obtain ⟨r0, hr0, h0⟩ := bind_eq_ok h
    rcases add_nat_ok hr0 with ⟨b, rfl, hb⟩ | rfl
    swap; · simp at h0
    zs h0
    rw [len_val] at hb
    unfold XA; rw [asmX]
    exact ⟨_, rfl, one_acc_case hl hb (i := .Halt) (i' := .halt) trivial h0⟩
  | Skip =>
    intro c' lits lits' off out r hc hl h
    cases c' <;> simp only [RCode] at hc
    rw [cedarc_kernel.assemble.asm_x_acc.eq_def] at h; zs h
    obtain ⟨r0, hr0, h0⟩ := bind_eq_ok h
    rcases add_nat_ok hr0 with ⟨b, rfl, hb⟩ | rfl
    swap; · simp at h0
    zs h0
    rw [len_val] at hb
    have := okOk_inj h0; subst this
    unfold XA; rw [asmX]
    exact ⟨_, rfl, hl, List.Forall₂.nil, hb, [], by simp, List.Forall₂.nil⟩

/-- `asm_x_acc` appends `asmX` (`Assemble.lean:157`) from `off + out.len()` to `out`. -/
theorem asm_x_acc_rel {c : cedarc_kernel.ir.Code} {c' : Code} (hc : RCode c c')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    (off : Usize) (out : alloc.vec.Vec cedarc_kernel.bytecode.Instr) {r}
    (h : cedarc_kernel.assemble.asm_x_acc lits off c out = ok (.Ok r)) :
    XA c' lits' (off.val + out.val.length) out r :=
  asm_x_acc_all c c' lits lits' off out r hc hl h

/-- `asm_head_acc` appends `asmX` from `off + out.len() + headLen c` with its head. -/
theorem asm_head_acc_rel {c : cedarc_kernel.ir.Code} {c' : Code} (hc : RCode c c')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    (off : Usize) (out : alloc.vec.Vec cedarc_kernel.bytecode.Instr) {r}
    (h : cedarc_kernel.assemble.asm_head_acc lits off c out = ok (.Ok r)) :
    ∃ q, asmX lits' (off.val + out.val.length + headLen c') c' = .ok q ∧ RLits r.1 q.1 ∧
      ∃ L, r.2.val = out.val ++ L ∧ List.Forall₂ RInstr L (withHead q.1 c' q.2.1 q.2.2.1 q.2.2.2) :=
  head_acc_rel c (asm_x_acc_all c) c' lits lits' off out r hc hl h

/-- `asm_x` is `asmX` (`Assemble.lean:157`): the literal table, the table and default of the
    head, and the body. -/
theorem asm_x_rel {c : cedarc_kernel.ir.Code} {c' : Code} (hc : RCode c c')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    (b : Usize) {r} (h : cedarc_kernel.assemble.asm_x lits b c = ok (.Ok r)) :
    ∃ q, asmX lits' b.val c' = .ok q ∧ RAsm r q := by
  unfold cedarc_kernel.assemble.asm_x at h
  obtain ⟨q, hq, h1, h2, h3, L, hL, hLq⟩ := asm_x_acc_all c c' lits lits' b _ r hc hl h
  exact ⟨q, hq, h1, h2, h3, by rw [hL]; exact hLq⟩

/-- `asm` is `asm` (`Assemble.lean:217`). -/
theorem asm_rel {c : cedarc_kernel.ir.Code} {c' : Code} (hc : RCode c c')
    {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit} (hl : RLits lits lits')
    (base : Usize) {r} (h : cedarc_kernel.assemble.asm lits base c = ok (.Ok r)) :
    ∃ q, IR.asm lits' base.val c' = .ok q ∧ RLits r.1 q.1 ∧ List.Forall₂ RInstr r.2.val q.2 := by
  unfold cedarc_kernel.assemble.asm at h
  obtain ⟨⟨l1, t1, d1, b1⟩, hq, hl1, L, hL, hi⟩ :=
    head_acc_rel c (asm_x_acc_all c) c' lits lits' base _ r hc hl h
  have e : base.val + (alloc.vec.Vec.new cedarc_kernel.bytecode.Instr).val.length = base.val := rfl
  rw [e] at hq
  unfold IR.asm
  rw [hq]
  exact ⟨_, rfl, hl1, by rw [hL]; exact hi⟩

/-- `assemble` is `assemble` (`Assemble.lean:222`). -/
theorem assemble_rel {c : cedarc_kernel.ir.Code} {c' : Code} (hc : RCode c c') (nres : Usize) {r}
    (h : cedarc_kernel.assemble.assemble nres c = ok (.Ok r)) :
    ∃ q, IR.assemble nres.val c' = .ok q ∧ RCompiledProg r q := by
  unfold cedarc_kernel.assemble.assemble at h
  obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
  cases r1 with
  | Err _ => simp at h1
  | Ok p =>
  obtain ⟨lits, instrs⟩ := p
  have := okOk_inj h1; subst this
  obtain ⟨⟨l', is'⟩, hq, hl1, hi⟩ :=
    asm_rel hc (lits' := #[]) (show RLits (alloc.vec.Vec.new _) #[] from List.Forall₂.nil) 0#usize hr1
  rw [show (0#usize : Usize).val = 0 from rfl] at hq
  unfold IR.assemble
  rw [hq]
  exact ⟨_, rfl, by simpa using hi, hl1, rfl⟩

end KernelProofs
