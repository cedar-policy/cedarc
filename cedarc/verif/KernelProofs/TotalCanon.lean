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
import KernelProofs.TotalProg
import KernelProofs.Canon

/-!
# Totality of the canonical order of record types

`canon.rs`: `canon_pos`, `insert_canonical` and `canonicalize`. `insert_canonical` returns a
vector of at most one more field than its argument, so it needs the argument to have fewer than
`Usize.max` fields; `canonicalize` keeps that invariant.
-/
open Aeneas Aeneas.Std Result
namespace KernelProofs
open cedarc_kernel

@[step] theorem clone_field_spec (f : types.Field) : clone.clone_field f ⦃ r => r = f ⦄ := by
  unfold clone.clone_field
  obtain ⟨a, req, t⟩ := f
  simp only [clone_bytes_total, clone_cty_total, Std.bind_ok, WP.spec_ok]
  rfl

theorem clone_field_spec_eq (f : types.Field) : clone.clone_field f = ok f := by
  unfold clone.clone_field
  obtain ⟨a, req, t⟩ := f
  simp only [clone_bytes_total, clone_cty_total, Std.bind_ok]
  rfl

@[step] theorem canon_bytes_lt_spec (a b : alloc.vec.Vec Std.U8) :
    canon.bytes_lt a b ⦃ _ => True ⦄ := by
  unfold canon.bytes_lt; exact bytes_lt_loop_spec a b 0#usize

theorem canon_pos_loop_tot (xs : alloc.vec.Vec types.Field) (a : alloc.vec.Vec Std.U8) :
    ∀ (n : Nat) (j : Usize), xs.val.length - j.val = n → j.val ≤ xs.val.length →
      canon.canon_pos_loop xs a j ⦃ r => r.val ≤ xs.val.length ⦄ := by
  have := vec_len_le xs
  clear canon_pos_loop_tot
  intro n
  induction n with
  | zero => intro j hn hj; rw [canon.canon_pos_loop.eq_1]; tot3
  | succ n ih => intro j hn hj; rw [canon.canon_pos_loop.eq_1]; tot3

@[step] theorem canon_pos_spec (xs : alloc.vec.Vec types.Field) (a : alloc.vec.Vec Std.U8) :
    canon.canon_pos xs a ⦃ r => r.val ≤ xs.val.length ⦄ := by
  unfold canon.canon_pos; exact canon_pos_loop_tot xs a _ 0#usize rfl (by simp)

theorem insert_canonical_loop0_tot (xs : alloc.vec.Vec types.Field) (j : Usize) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Field) (i : Usize), j.val - i.val = n → i.val ≤ j.val →
      j.val ≤ xs.val.length → out.val.length = i.val →
      canon.insert_canonical_loop0 xs j out i ⦃ r => r.val.length = j.val ⦄ := by
  have := vec_len_le xs
  clear insert_canonical_loop0_tot
  intro n
  induction n with
  | zero => intro out i hn hi hj ho; rw [canon.insert_canonical_loop0.eq_1]; tot3
  | succ n ih => intro out i hn hi hj ho; rw [canon.insert_canonical_loop0.eq_1]; tot3

theorem insert_canonical_loop1_tot (xs : alloc.vec.Vec types.Field) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Field) (k : Usize), xs.val.length - k.val = n →
      k.val ≤ xs.val.length → out.val.length + (xs.val.length - k.val) ≤ Usize.max →
      canon.insert_canonical_loop1 xs out k ⦃ r => r.val.length = out.val.length + (xs.val.length - k.val) ⦄ := by
  have := vec_len_le xs
  clear insert_canonical_loop1_tot
  intro n
  induction n with
  | zero => intro out k hn hk ho; rw [canon.insert_canonical_loop1.eq_1]; tot3
  | succ n ih => intro out k hn hk ho; rw [canon.insert_canonical_loop1.eq_1]; tot3

theorem insert_canonical_spec (x : types.Field) (xs : alloc.vec.Vec types.Field)
    (hlen : xs.val.length < Usize.max) :
    canon.insert_canonical x xs ⦃ r => r.val.length ≤ xs.val.length + 1 ⦄ := by
  unfold canon.insert_canonical
  obtain ⟨j, hj, ej⟩ := spec_ok_exists (canon_pos_spec xs x.attr)
  rw [hj, Std.bind_ok]
  obtain ⟨out, hout, eout⟩ := spec_ok_exists
    (insert_canonical_loop0_tot xs j _ (alloc.vec.Vec.new _) 0#usize rfl (by simp) ej (by simp))
  rw [hout, Std.bind_ok, clone_field_spec_eq, Std.bind_ok]
  obtain ⟨out1, hout1, eout1⟩ := push_ok out x (by omega)
  rw [hout1, Std.bind_ok]
  by_cases hjl : j < alloc.vec.Vec.len xs
  · have hjl' : j.val < xs.val.length := by rw [usize_lt_len] at hjl; exact hjl
    simp only [hjl, ↓reduceIte]
    rw [index_ok _ _ hjl', Std.bind_ok]
    obtain ⟨b, hb, -⟩ := spec_ok_exists (canon_bytes_lt_spec x.attr xs.val[j.val].attr)
    rw [hb, Std.bind_ok]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k, hk, ek⟩ := add1_ok j (by omega)
      rw [hk, Std.bind_ok]
      have := insert_canonical_loop1_tot xs _ out1 k rfl (by omega) (by rw [eout1]; simp; omega)
      obtain ⟨r, hr, er⟩ := spec_ok_exists this
      rw [hr, WP.spec_ok]; simp only [eout1, eout] at er; simp at er; omega
    · simp only [↓reduceIte, Std.bind_ok]
      have := insert_canonical_loop1_tot xs _ out1 j rfl (by omega) (by rw [eout1]; simp; omega)
      obtain ⟨r, hr, er⟩ := spec_ok_exists this
      rw [hr, WP.spec_ok]; simp only [eout1, eout] at er; simp at er; omega
  · have hjl' : ¬ j.val < xs.val.length := by rw [usize_lt_len] at hjl; exact hjl
    simp only [hjl, ↓reduceIte, Std.bind_ok]
    have := insert_canonical_loop1_tot xs _ out1 j rfl (by omega) (by rw [eout1]; simp; omega)
    obtain ⟨r, hr, er⟩ := spec_ok_exists this
    rw [hr, WP.spec_ok]; simp only [eout1, eout] at er; simp at er; omega

theorem canonicalize_loop_tot (xs : alloc.vec.Vec types.Field) :
    ∀ (n : Nat) (acc : alloc.vec.Vec types.Field) (i : Usize), i.val = n → i.val ≤ xs.val.length →
      acc.val.length + i.val ≤ xs.val.length →
      canon.canonicalize_loop xs acc i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  clear canonicalize_loop_tot
  intro n
  induction n with
  | zero =>
    intro acc i hn hi ha
    rw [canon.canonicalize_loop.eq_1]
    have : ¬ i > 0#usize := by
      intro h; have := (UScalar.lt_equiv 0#usize i).mp h; simp at this; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro acc i hn hi ha
    rw [canon.canonicalize_loop.eq_1]
    have hpos : i > 0#usize := by
      rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    simp only [hpos, ↓reduceIte]
    obtain ⟨i1, hi1, ei1⟩ := spec_ok_exists (UScalar.sub_spec (x := i) (y := 1#usize) (by simp; omega))
    simp at ei1
    rw [hi1, Std.bind_ok, index_ok _ _ (by omega), Std.bind_ok]
    obtain ⟨acc1, hacc, eacc⟩ := spec_ok_exists (insert_canonical_spec xs.val[i1.val] acc (by omega))
    rw [hacc, Std.bind_ok]
    exact ih acc1 i1 (by omega) (by omega) (by omega)

theorem canonicalize_spec (xs : alloc.vec.Vec types.Field) : canon.canonicalize xs ⦃ _ => True ⦄ := by
  unfold canon.canonicalize
  exact canonicalize_loop_tot xs _ (alloc.vec.Vec.new _) _ rfl (by simp [alloc.vec.Vec.len]) (by simp [alloc.vec.Vec.len])

end KernelProofs
