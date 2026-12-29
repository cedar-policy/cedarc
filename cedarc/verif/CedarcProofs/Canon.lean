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

import CedarcProofs.Order
import CedarcProofs.Types

/-!
# `canonicalize` is `List.canonicalize Prod.fst`

`insert_canonical x xs` copies the fields of `xs` before the first one whose attribute is not
smaller than `x`'s (index `j`, `canon_pos`), then `x`, then the rest of `xs` from `j`, or from
`j + 1` if the field at `j` has `x`'s attribute. `insertCanonical_at_lt` and
`insertCanonical_at_ge` say Lean's recursive `List.insertCanonical` (`Cedar/Data/List.lean`)
gives the same list. `canonicalize` inserts the fields from the last to the first, as
`List.canonicalize` (`Cedar/Data/List.lean`) does by its recursion on the tail.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open cedarc_kernel.canon

namespace CedarcProofs

theorem clone_field_ok (f : cedarc_kernel.types.Field) (r) (h : cedarc_kernel.clone.clone_field f = ok r) :
    r = f := by
  unfold cedarc_kernel.clone.clone_field at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨t, ht, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq] at h2; subst h2
  rw [clone_bytes_ok _ _ hv, clone_cty_ok' _ _ ht]; cases f; rfl

theorem forall₂_idx {α β} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {k : Nat} (hk : k < l.length) : ∃ hk' : k < l'.length, R l[k] l'[k] := by
  have hl := h.length_eq
  exact ⟨by omega, (List.forall₂_iff_get.mp h).2 k hk (by omega)⟩

/-! ## The Lean side -/

theorem insertCanonical_at_lt {β} (p : Attr × β) :
    ∀ (l : List (Attr × β)) (j : Nat) (hj : j ≤ l.length),
      (∀ k (hk : k < j), (l[k]'(by omega)).1 < p.1) →
      (∀ hj' : j < l.length, p.1 < l[j].1) →
      List.insertCanonical Prod.fst p l = l.take j ++ p :: l.drop j
  | [], j, hj, _, _ => by simp at hj; subst hj; simp [List.insertCanonical]
  | hd :: tl, 0, _, _, hge => by
    have := hge (by simp)
    simp only [List.getElem_cons_zero] at this
    simp [List.insertCanonical, this]
  | hd :: tl, j + 1, hj, hlt, hge => by
    have h0 := hlt 0 (by omega)
    simp only [List.getElem_cons_zero] at h0
    have hn : ¬ p.1 < hd.1 := Std.not_gt_of_lt h0
    simp only [List.insertCanonical, hn, ite_false, gt_iff_lt, h0, ite_true, List.take_succ_cons,
      List.drop_succ_cons, List.cons_append]
    rw [insertCanonical_at_lt p tl j (by simp at hj; omega)
      (fun k hk => by simpa using hlt (k + 1) (by omega))
      (fun hj' => by have := hge (by simp; omega); rwa [List.getElem_cons_succ] at this)]

theorem insertCanonical_at_ge {β} (p : Attr × β) :
    ∀ (l : List (Attr × β)) (j : Nat) (hj : j < l.length),
      (∀ k (hk : k < j), (l[k]'(by omega)).1 < p.1) →
      ¬ l[j].1 < p.1 → ¬ p.1 < l[j].1 →
      List.insertCanonical Prod.fst p l = l.take j ++ p :: l.drop (j + 1)
  | [], _, hj, _, _, _ => by simp at hj
  | hd :: tl, 0, _, _, h1, h2 => by
    simp only [List.getElem_cons_zero] at h1 h2
    simp [List.insertCanonical, h1, h2]
  | hd :: tl, j + 1, hj, hlt, h1, h2 => by
    have h0 := hlt 0 (by omega)
    simp only [List.getElem_cons_zero] at h0
    have hn : ¬ p.1 < hd.1 := Std.not_gt_of_lt h0
    simp only [List.insertCanonical, hn, ite_false, gt_iff_lt, h0, ite_true, List.take_succ_cons,
      List.drop_succ_cons, List.cons_append]
    rw [insertCanonical_at_ge p tl j (by simp at hj; omega)
      (fun k hk => by simpa using hlt (k + 1) (by omega)) (by simpa using h1) (by simpa using h2)]

/-! ## The Rust side -/

theorem canon_pos_loop_ok (xs : alloc.vec.Vec cedarc_kernel.types.Field) (a : alloc.vec.Vec Std.U8)
    {l : List (Attr × QualifiedType)} {s : String} (hl : List.Forall₂ RFieldP xs.val l) (ha : RStr a s) :
    ∀ (j r : Usize), canon_pos_loop xs a j = ok r → j.val ≤ xs.val.length →
      j.val ≤ r.val ∧ r.val ≤ l.length ∧
      (∀ k (hk : k < l.length), j.val ≤ k → k < r.val → l[k].1 < s) ∧
      (∀ hr : r.val < l.length, ¬ l[r.val].1 < s) := by
  have hlen := hl.length_eq
  intro j r h hj
  induction hm : xs.val.length - j.val generalizing j with
  | zero =>
    rw [canon_pos_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      refine ⟨le_refl _, by omega, fun k hk h1 h2 => by omega, fun hr => by omega⟩
  | succ m ih =>
    rw [canon_pos_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨f, hf, h1⟩ := bind_eq_ok h
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hf
      obtain ⟨hk', hR⟩ := forall₂_idx hl hi
      rw [bytes_lt_rel hR.1 ha hb] at h2
      split at h2
      · rename_i hlt
        obtain ⟨j1, hj1, h3⟩ := bind_eq_ok h2
        have hj1' := add1_eq_ok hj1
        obtain ⟨r1, r2, r3, r4⟩ := ih j1 h3 (by omega) (by omega)
        refine ⟨by omega, r2, fun k hk h1 h2 => ?_, r4⟩
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · subst e; simpa using hlt
        · exact r3 k hk (by omega) h2
      · rename_i hlt
        simp only [Result.ok.injEq] at h2; subst h2
        refine ⟨le_refl _, by omega, fun k hk h1 h2 => by omega, fun hr => by simpa using hlt⟩
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem insert_canonical_loop0_ok (xs : alloc.vec.Vec cedarc_kernel.types.Field) (j : Usize) :
    ∀ (out : alloc.vec.Vec cedarc_kernel.types.Field) (i : Usize) r,
      insert_canonical_loop0 xs j out i = ok r → i.val ≤ j.val → j.val ≤ xs.val.length →
      r.val = out.val ++ (xs.val.take j.val).drop i.val := by
  intro out i r h hij hj
  induction hm : j.val - i.val generalizing out i with
  | zero =>
    rw [insert_canonical_loop0.eq_1] at h
    split at h
    · rename_i hi; rw [UScalar.lt_equiv] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by simp; omega)]; simp
  | succ m ih =>
    rw [insert_canonical_loop0.eq_1] at h
    split at h
    · rename_i hi; rw [UScalar.lt_equiv] at hi
      obtain ⟨f, hf, h1⟩ := bind_eq_ok h
      obtain ⟨f1, hf1, h2⟩ := bind_eq_ok h1
      obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
      obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
      obtain ⟨hlt, rfl⟩ := index_eq_ok hf
      have hi1' := add1_eq_ok hi1
      have hlt2 : i.val < (xs.val.take j.val).length := by simp; omega
      rw [ih out1 i1 h4 (by omega) (by omega), push_eq_ok ho, clone_field_ok _ _ hf1, hi1',
        List.drop_eq_getElem_cons hlt2]
      simp
    · rename_i hi; rw [UScalar.lt_equiv] at hi; omega

theorem insert_canonical_loop1_ok (xs : alloc.vec.Vec cedarc_kernel.types.Field) :
    ∀ (out : alloc.vec.Vec cedarc_kernel.types.Field) (k : Usize) r,
      insert_canonical_loop1 xs out k = ok r → r.val = out.val ++ xs.val.drop k.val := by
  intro out k r h
  induction hm : xs.val.length - k.val generalizing out k with
  | zero =>
    rw [insert_canonical_loop1.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ m ih =>
    rw [insert_canonical_loop1.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨f, hf, h1⟩ := bind_eq_ok h
      obtain ⟨f1, hf1, h2⟩ := bind_eq_ok h1
      obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
      obtain ⟨k1, hk1, h4⟩ := bind_eq_ok h3
      obtain ⟨hlt, rfl⟩ := index_eq_ok hf
      have hk1' := add1_eq_ok hk1
      rw [ih out1 k1 h4 (by omega), push_eq_ok ho, clone_field_ok _ _ hf1, hk1',
        List.drop_eq_getElem_cons hi]
      simp
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem insert_canonical_rel {x : cedarc_kernel.types.Field} {xs : alloc.vec.Vec cedarc_kernel.types.Field}
    {p : Attr × QualifiedType} {l : List (Attr × QualifiedType)} (hx : RFieldP x p)
    (hl : List.Forall₂ RFieldP xs.val l) {r} (h : insert_canonical x xs = ok r) :
    List.Forall₂ RFieldP r.val (List.insertCanonical Prod.fst p l) := by
  have hlen := hl.length_eq
  unfold insert_canonical at h
  obtain ⟨j, hj, h1⟩ := bind_eq_ok h
  obtain ⟨j1, j2, j3, j4⟩ := canon_pos_loop_ok xs x.attr hl hx.1 0#usize j hj (by simp)
  obtain ⟨out, ho, h2⟩ := bind_eq_ok h1
  have ho' := insert_canonical_loop0_ok xs j _ 0#usize out ho (by simp) (by omega)
  simp only [alloc.vec.Vec.new] at ho'
  have h0 : (0#usize).val = 0 := rfl
  rw [h0, List.drop_zero] at ho'
  obtain ⟨f, hf, h3⟩ := bind_eq_ok h2
  obtain ⟨out1, ho1, h4⟩ := bind_eq_ok h3
  rw [clone_field_ok _ _ hf] at ho1
  have ho1' := push_eq_ok ho1
  obtain ⟨k, hk, h5⟩ := bind_eq_ok h4
  have hr := insert_canonical_loop1_ok xs out1 k r h5
  rw [ho1', ho'] at hr
  have hlt : ∀ k (hk : k < j.val), (l[k]'(by omega)).1 < p.1 := fun k hk => j3 k (by omega) (by omega) hk
  -- the rest of `xs` is copied from `k`
  have hrel : ∀ kk : Nat, kk = k.val →
      List.insertCanonical Prod.fst p l = l.take j.val ++ p :: l.drop kk →
      List.Forall₂ RFieldP r.val (List.insertCanonical Prod.fst p l) := by
    intro kk hkk e
    rw [hr, e, hkk, List.append_assoc, List.singleton_append]
    exact List.rel_append (List.forall₂_take _ hl) (List.Forall₂.cons hx (List.forall₂_drop _ hl))
  split at hk
  · rename_i hjl; rw [usize_lt_len] at hjl
    obtain ⟨f1, hf1, hk1⟩ := bind_eq_ok hk
    obtain ⟨_, rfl⟩ := index_eq_ok hf1
    obtain ⟨b, hb, hk2⟩ := bind_eq_ok hk1
    obtain ⟨hjl', hR⟩ := forall₂_idx hl hjl
    rw [bytes_lt_rel hx.1 hR.1 hb] at hk2
    split at hk2
    · rename_i hpl
      simp only [Result.ok.injEq] at hk2; subst hk2
      exact hrel j.val rfl (insertCanonical_at_lt p l j.val (by omega) hlt
        (fun _ => by simpa using hpl))
    · rename_i hpl
      exact hrel (j.val + 1) (add1_eq_ok hk2).symm (insertCanonical_at_ge p l j.val (by omega) hlt
        (j4 (by omega)) (by simpa using hpl))
  · rename_i hjl; rw [usize_lt_len] at hjl
    simp only [Result.ok.injEq] at hk; subst hk
    exact hrel j.val rfl (insertCanonical_at_lt p l j.val (by omega) hlt (fun h => by omega))

theorem canonicalize_loop_ok (xs : alloc.vec.Vec cedarc_kernel.types.Field) {l : List (Attr × QualifiedType)}
    (hl : List.Forall₂ RFieldP xs.val l) :
    ∀ (acc : alloc.vec.Vec cedarc_kernel.types.Field) (i : Usize) r,
      canonicalize_loop xs acc i = ok r → i.val ≤ xs.val.length →
      List.Forall₂ RFieldP acc.val ((l.drop i.val).canonicalize Prod.fst) →
      List.Forall₂ RFieldP r.val (l.canonicalize Prod.fst) := by
  have hlen := hl.length_eq
  intro acc i r h hi hacc
  induction hm : i.val generalizing acc i with
  | zero =>
    rw [canonicalize_loop.eq_1] at h
    split at h
    · rename_i hi0; rw [gt_iff_lt, UScalar.lt_equiv] at hi0; simp at hi0; omega
    · simp only [Result.ok.injEq] at h; subst h
      simpa [hm] using hacc
  | succ m ih =>
    rw [canonicalize_loop.eq_1] at h
    split at h
    · obtain ⟨i1, hi1, h1⟩ := bind_eq_ok h
      have hi1' : i.val = i1.val + 1 := by
        have := UScalar.sub_equiv (x := i) (y := 1#usize); rw [hi1] at this; simpa using this.2.1
      obtain ⟨f, hf, h2⟩ := bind_eq_ok h1
      obtain ⟨acc1, ha1, h3⟩ := bind_eq_ok h2
      obtain ⟨hlt, rfl⟩ := index_eq_ok hf
      obtain ⟨hlt', hR⟩ := forall₂_idx hl hlt
      refine ih acc1 i1 h3 (by omega) ?_ (by omega)
      rw [List.drop_eq_getElem_cons hlt']
      simp only [List.canonicalize]
      refine insert_canonical_rel hR ?_ ha1
      rw [← hi1']; exact hacc
    · rename_i hi0; rw [gt_iff_lt, UScalar.lt_equiv] at hi0; simp at hi0; omega

theorem canonicalize_rel {xs : alloc.vec.Vec cedarc_kernel.types.Field} {l : List (Attr × QualifiedType)}
    (hl : RFields xs.val l) {r} (h : canonicalize xs = ok r) :
    RFields r.val (l.canonicalize Prod.fst) := by
  rw [RFields_iff] at hl ⊢
  unfold canonicalize at h
  refine canonicalize_loop_ok xs hl _ _ r h (by simp [alloc.vec.Vec.len]) ?_
  rw [List.drop_eq_nil_of_le (by simp [alloc.vec.Vec.len, hl.length_eq])]
  simp [List.canonicalize, alloc.vec.Vec.new]

/-- The record type of a record literal (the `.record` case of `typeOf`, `Typechecker.lean`). -/
theorem canonicalize_make_rel {xs : alloc.vec.Vec cedarc_kernel.types.Field} {l : List (Attr × QualifiedType)}
    (hl : RFields xs.val l) {r} (h : canonicalize xs = ok r) :
    RTy (.Record r) (.record (Map.make l)) := by
  simp only [RTy, Map.make, Map.toList]
  exact canonicalize_rel hl h

end CedarcProofs
