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

import CedarcProofs.Eq

/-!
# The order on strings is the order on their UTF-8 bytes

In Lean v4.36.0, `s < t` on `String` is `s.toByteArray < t.toByteArray`
(`Init/Data/String/Compare.lean:16`), the lexicographic order on the byte arrays
(`Init/Data/ByteArray/Lex.lean:23`). `string_lt_iff` states it on the byte lists that `RStr`
relates, and `bytes_lt_rel` says the kernel's `bytes_lt` decides it.
-/

open Aeneas Aeneas.Std Result

namespace CedarcProofs

theorem string_lt_iff (s t : String) : s < t ↔ s.toUTF8.data.toList < t.toUTF8.data.toList := by
  rw [String.toUTF8_eq_toByteArray, Array.lt_toList]; rfl

theorem toU8_lt (x y : Std.U8) : toU8 x < toU8 y ↔ x < y := by
  change x.bv < y.bv ↔ x < y
  rw [BitVec.lt_def, UScalar.lt_equiv]; rfl

theorem bytes_lt_loop_ok (a b : alloc.vec.Vec Std.U8) :
    ∀ (i : Usize) (r : Bool), cedarc_kernel.canon.bytes_lt_loop a b i = ok r →
      (r = true ↔ (a.val.drop i.val).map toU8 < (b.val.drop i.val).map toU8) := by
  intro i r h
  induction hm : a.val.length - i.val generalizing i with
  | zero =>
    rw [cedarc_kernel.canon.bytes_lt_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega), List.map_nil, decide_eq_true_iff, usize_lt_len]
      rcases Nat.lt_or_ge i.val b.val.length with hb | hb
      · rw [List.drop_eq_getElem_cons hb, List.map_cons]
        exact ⟨fun _ => List.nil_lt_cons _ _, fun _ => hb⟩
      · rw [List.drop_eq_nil_of_le hb]
        exact ⟨fun h => by omega, fun h => absurd h (List.not_lt_nil _)⟩
  | succ m ih =>
    rw [cedarc_kernel.canon.bytes_lt_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      rw [List.drop_eq_getElem_cons hi, List.map_cons]
      dsimp only at h
      split at h
      · rename_i hb
        simp only [ge_iff_le, alloc.vec.Vec.len, UScalar.le_equiv] at hb
        simp only [Result.ok.injEq] at h; subst h
        have hd : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using hb)
        rw [hd, List.map_nil]
        simp only [Bool.false_eq_true, false_iff]; exact List.not_lt_nil _
      · rename_i hb
        simp only [ge_iff_le, alloc.vec.Vec.len, UScalar.le_equiv, not_le] at hb
        have hb' : i.val < b.val.length := by simpa using hb
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨_, rfl⟩ := index_eq_ok hy
        rw [List.drop_eq_getElem_cons hb', List.map_cons, List.cons_lt_cons_iff]
        split at h2
        · rename_i hne
          simp only [Result.ok.injEq] at h2; subst h2
          simp only [bne_iff_ne, ne_eq] at hne
          have hne' : ¬ toU8 a.val[i.val] = toU8 b.val[i.val] := fun e => hne (toU8_inj e)
          simp [hne', toU8_lt]
        · rename_i hne
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
          obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
          have hi1' := add1_eq_ok hi1
          rw [ih i1 h3 (by omega), hi1', hne]
          simp
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem bytes_lt_rel {a b : alloc.vec.Vec Std.U8} {s t : String} (ha : RStr a s) (hb : RStr b t)
    {r : Bool} (h : cedarc_kernel.canon.bytes_lt a b = ok r) : r = decide (s < t) := by
  have := bytes_lt_loop_ok a b 0#usize r h
  have h0 : (0#usize).val = 0 := rfl
  simp only [h0, List.drop_zero] at this
  rw [ha, hb, ← string_lt_iff] at this
  cases r <;> simp_all

end CedarcProofs
