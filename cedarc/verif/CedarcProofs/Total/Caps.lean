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
import CedarcProofs.Total.Eq
import CedarcProofs.Total.Clone

/-!
# Totality of the capabilities and reads

`caps.rs`. The searches only read. `caps_inter` and `unguarded` push at most one item per item of
their first argument. `caps_union` and `append_reads` push the items of both arguments, so they
need the sum of the two lengths to fit in a `Vec`; `cat_reads` and `and_reads` carry that
hypothesis for the two vectors they append.
-/
open Aeneas Aeneas.Std Result
namespace CedarcProofs
open cedarc_kernel

@[step] theorem clone_cap_spec_step (c : types.Cap) : clone.clone_cap c ⦃ r => r = c ⦄ := by
  rw [clone_cap_total, WP.spec_ok]

@[step] theorem clone_read_spec_step (c : types.Read) : clone.clone_read c ⦃ r => r = c ⦄ := by
  rw [clone_read_total, WP.spec_ok]

theorem cap_mem_from_loop_tot (cs : alloc.vec.Vec types.Cap) (x : types.Cap) :
    ∀ (n : Nat) (i : Usize), cs.val.length - i.val = n → caps.cap_mem_from_loop cs x i ⦃ _ => True ⦄ := by
  have := vec_len_le cs
  clear cap_mem_from_loop_tot
  intro n
  induction n with
  | zero => intro i hn; rw [caps.cap_mem_from_loop.eq_1]; tot3
  | succ n ih => intro i hn; rw [caps.cap_mem_from_loop.eq_1]; tot3

@[step] theorem cap_mem_from_spec (cs : alloc.vec.Vec types.Cap) (x : types.Cap) (i : Usize) :
    caps.cap_mem_from cs x i ⦃ _ => True ⦄ := by
  unfold caps.cap_mem_from; exact cap_mem_from_loop_tot cs x _ i rfl

@[step] theorem cap_is_attr_spec (c : types.Cap) (x : types.Expr) (a : alloc.vec.Vec Std.U8) :
    caps.cap_is_attr c x a ⦃ _ => True ⦄ := by
  unfold caps.cap_is_attr; obtain ⟨e, k⟩ := c; cases k <;> tot2

@[step] theorem cap_is_tag_spec (c : types.Cap) (x t : types.Expr) :
    caps.cap_is_tag c x t ⦃ _ => True ⦄ := by
  unfold caps.cap_is_tag; obtain ⟨e, k⟩ := c; cases k <;> tot2

theorem caps_has_attr_loop_tot (cs : alloc.vec.Vec types.Cap) (x : types.Expr) (a : alloc.vec.Vec Std.U8) :
    ∀ (n : Nat) (i : Usize), cs.val.length - i.val = n →
      caps.caps_has_attr_loop cs x a i ⦃ _ => True ⦄ := by
  have := vec_len_le cs
  clear caps_has_attr_loop_tot
  intro n
  induction n with
  | zero => intro i hn; rw [caps.caps_has_attr_loop.eq_1]; tot3
  | succ n ih => intro i hn; rw [caps.caps_has_attr_loop.eq_1]; tot3

@[step] theorem caps_has_attr_spec (cs : alloc.vec.Vec types.Cap) (x : types.Expr) (a : alloc.vec.Vec Std.U8) :
    caps.caps_has_attr cs x a ⦃ _ => True ⦄ := by
  unfold caps.caps_has_attr; exact caps_has_attr_loop_tot cs x a _ 0#usize rfl

theorem caps_has_tag_loop_tot (cs : alloc.vec.Vec types.Cap) (x t : types.Expr) :
    ∀ (n : Nat) (i : Usize), cs.val.length - i.val = n →
      caps.caps_has_tag_loop cs x t i ⦃ _ => True ⦄ := by
  have := vec_len_le cs
  clear caps_has_tag_loop_tot
  intro n
  induction n with
  | zero => intro i hn; rw [caps.caps_has_tag_loop.eq_1]; tot3
  | succ n ih => intro i hn; rw [caps.caps_has_tag_loop.eq_1]; tot3

@[step] theorem caps_has_tag_spec (cs : alloc.vec.Vec types.Cap) (x t : types.Expr) :
    caps.caps_has_tag cs x t ⦃ _ => True ⦄ := by
  unfold caps.caps_has_tag; exact caps_has_tag_loop_tot cs x t _ 0#usize rfl

theorem reads_contains_loop_tot (g : alloc.vec.Vec types.Read) (p : types.Read) :
    ∀ (n : Nat) (i : Usize), g.val.length - i.val = n →
      caps.reads_contains_loop g p i ⦃ _ => True ⦄ := by
  have := vec_len_le g
  clear reads_contains_loop_tot
  intro n
  induction n with
  | zero => intro i hn; rw [caps.reads_contains_loop.eq_1]; tot3
  | succ n ih => intro i hn; rw [caps.reads_contains_loop.eq_1]; tot3

@[step] theorem reads_contains_spec (g : alloc.vec.Vec types.Read) (p : types.Read) :
    caps.reads_contains g p ⦃ _ => True ⦄ := by
  unfold caps.reads_contains; exact reads_contains_loop_tot g p _ 0#usize rfl


theorem caps_inter_loop_tot (c1 c2 : alloc.vec.Vec types.Cap) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Cap) (i : Usize), c1.val.length - i.val = n →
      i.val ≤ c1.val.length → out.val.length ≤ i.val →
      caps.caps_inter_loop c1 c2 out i ⦃ o => o.val.length ≤ c1.val.length ⦄ := by
  have := vec_len_le c1
  clear caps_inter_loop_tot
  intro n
  induction n with
  | zero =>
    intro out i hn hi ho
    rw [caps.caps_inter_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len c1 := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]; omega
  | succ n ih =>
    intro out i hn hi ho
    rw [caps.caps_inter_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len c1 := by rw [usize_lt_len]; omega
    have hlt' : i.val < c1.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨b, hb, -⟩ := spec_ok_exists (cap_mem_from_spec c2 c1.val[i.val] 0#usize)
    rw [hb, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
      rw [hi1, Std.bind_ok]
      exact ih out i1 (by omega) (by omega) (by omega)
    · simp only [↓reduceIte]
      rw [clone_cap_total, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out c1.val[i.val] (by omega)
      rw [ho1, Std.bind_ok, hi1, Std.bind_ok]
      exact ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega)

@[step] theorem caps_inter_spec (c1 c2 : alloc.vec.Vec types.Cap) :
    caps.caps_inter c1 c2 ⦃ o => o.val.length ≤ c1.val.length ⦄ := by
  unfold caps.caps_inter; exact caps_inter_loop_tot c1 c2 _ _ 0#usize rfl (by simp) (by simp)

theorem unguarded_loop_tot (g r : alloc.vec.Vec types.Read) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Read) (i : Usize), r.val.length - i.val = n →
      i.val ≤ r.val.length → out.val.length ≤ i.val →
      caps.unguarded_loop g r out i ⦃ o => o.val.length ≤ r.val.length ⦄ := by
  have := vec_len_le r
  clear unguarded_loop_tot
  intro n
  induction n with
  | zero =>
    intro out i hn hi ho
    rw [caps.unguarded_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len r := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]; omega
  | succ n ih =>
    intro out i hn hi ho
    rw [caps.unguarded_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len r := by rw [usize_lt_len]; omega
    have hlt' : i.val < r.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨b, hb, -⟩ := spec_ok_exists (reads_contains_spec g r.val[i.val])
    rw [hb, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [clone_read_total, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out r.val[i.val] (by omega)
      rw [ho1, Std.bind_ok, hi1, Std.bind_ok]
      exact ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega)
    · simp only [↓reduceIte, Std.bind_ok]
      rw [hi1, Std.bind_ok]
      exact ih out i1 (by omega) (by omega) (by omega)

theorem unguarded_spec (g r : alloc.vec.Vec types.Read) :
    caps.unguarded g r ⦃ o => o.val.length ≤ r.val.length ⦄ := by
  unfold caps.unguarded; exact unguarded_loop_tot g r _ _ 0#usize rfl (by simp) (by simp)

theorem caps_union_loop0_tot (c1 c2 : alloc.vec.Vec types.Cap) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Cap) (i : Usize), c1.val.length - i.val = n →
      i.val ≤ c1.val.length → out.val.length ≤ i.val →
      caps.caps_union_loop0 c1 c2 out i ⦃ o => o.val.length ≤ c1.val.length ⦄ := by
  have := vec_len_le c1
  clear caps_union_loop0_tot
  intro n
  induction n with
  | zero =>
    intro out i hn hi ho
    rw [caps.caps_union_loop0.eq_1]
    have : ¬ i < alloc.vec.Vec.len c1 := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]; omega
  | succ n ih =>
    intro out i hn hi ho
    rw [caps.caps_union_loop0.eq_1]
    have hlt : i < alloc.vec.Vec.len c1 := by rw [usize_lt_len]; omega
    have hlt' : i.val < c1.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
    rw [hi2, Std.bind_ok]
    obtain ⟨b, hb, -⟩ := spec_ok_exists (cap_mem_from_spec c1 c1.val[i.val] i2)
    rw [hb, Std.bind_ok]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b1, hb1, -⟩ := spec_ok_exists (cap_mem_from_spec c2 c1.val[i.val] 0#usize)
      rw [hb1, Std.bind_ok]
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [clone_cap_total, Std.bind_ok]
        obtain ⟨o1, ho1, eo1⟩ := push_ok out c1.val[i.val] (by omega)
        rw [ho1, Std.bind_ok]
        exact ih o1 i2 (by omega) (by omega) (by rw [eo1]; simp; omega)
      · simp only [↓reduceIte, Std.bind_ok]
        exact ih out i2 (by omega) (by omega) (by omega)
    · simp only [↓reduceIte, Std.bind_ok]
      exact ih out i2 (by omega) (by omega) (by omega)

theorem caps_union_loop1_tot (c2 : alloc.vec.Vec types.Cap) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Cap) (j : Usize), c2.val.length - j.val = n →
      j.val ≤ c2.val.length → out.val.length + (c2.val.length - j.val) ≤ Usize.max →
      caps.caps_union_loop1 c2 out j ⦃ r => r.val.length = out.val.length + (c2.val.length - j.val) ⦄ := by
  have := vec_len_le c2
  clear caps_union_loop1_tot
  intro n
  induction n with
  | zero => intro out j hn hj ho; rw [caps.caps_union_loop1.eq_1]; tot3
  | succ n ih => intro out j hn hj ho; rw [caps.caps_union_loop1.eq_1]; tot3

theorem caps_union_spec (c1 c2 : alloc.vec.Vec types.Cap)
    (h : c1.val.length + c2.val.length ≤ Usize.max) :
    caps.caps_union c1 c2 ⦃ o => o.val.length ≤ c1.val.length + c2.val.length ⦄ := by
  unfold caps.caps_union
  obtain ⟨out, hout, eout⟩ := spec_ok_exists
    (caps_union_loop0_tot c1 c2 _ (alloc.vec.Vec.new _) 0#usize rfl (by simp) (by simp))
  rw [hout, Std.bind_ok]
  refine WP.spec_mono (caps_union_loop1_tot c2 _ out 0#usize rfl (by simp) (by simp; omega)) ?_
  intro r hr; simp at hr; omega

theorem append_reads_loop_tot (b : alloc.vec.Vec types.Read) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Read) (i : Usize), b.val.length - i.val = n →
      i.val ≤ b.val.length → out.val.length + (b.val.length - i.val) ≤ Usize.max →
      caps.append_reads_loop b out i ⦃ r => r.val.length = out.val.length + (b.val.length - i.val) ⦄ := by
  have := vec_len_le b
  clear append_reads_loop_tot
  intro n
  induction n with
  | zero => intro out i hn hi ho; rw [caps.append_reads_loop.eq_1]; tot3
  | succ n ih => intro out i hn hi ho; rw [caps.append_reads_loop.eq_1]; tot3

theorem append_reads_spec (a b : alloc.vec.Vec types.Read)
    (h : a.val.length + b.val.length ≤ Usize.max) :
    caps.append_reads a b ⦃ r => r.val.length = a.val.length + b.val.length ⦄ := by
  unfold caps.append_reads
  rw [clone_reads_total, Std.bind_ok]
  refine WP.spec_mono (append_reads_loop_tot b _ a 0#usize rfl (by simp) (by simp; omega)) ?_
  intro r hr; simp at hr; omega

/-- The length of an optional read list: `0` for `none`. -/
def rlen : Option (alloc.vec.Vec types.Read) → Nat
  | none => 0
  | some a => a.val.length

theorem cat_reads_spec (r1 r2 : Option (alloc.vec.Vec types.Read))
    (h : ∀ a b, r1 = some a → r2 = some b → a.val.length + b.val.length ≤ Usize.max) :
    caps.cat_reads r1 r2 ⦃ o => rlen o ≤ rlen r1 + rlen r2 ⦄ := by
  unfold caps.cat_reads
  cases r1 with
  | none => simp [rlen]
  | some a =>
    cases r2 with
    | none => simp [rlen]
    | some b =>
      dsimp only
      obtain ⟨v, hv, ev⟩ := spec_ok_exists (append_reads_spec a b (h a b rfl rfl))
      rw [hv, Std.bind_ok, WP.spec_ok]; simp [rlen, ev]

theorem and_reads_spec (r1 r2 : Option (alloc.vec.Vec types.Read)) (g : alloc.vec.Vec types.Read)
    (h : ∀ a b, r1 = some a → r2 = some b → a.val.length + b.val.length ≤ Usize.max) :
    caps.and_reads r1 r2 g ⦃ o => rlen o ≤ rlen r1 + rlen r2 ⦄ := by
  unfold caps.and_reads
  cases r2 with
  | none => simp [rlen]
  | some b =>
    dsimp only
    obtain ⟨v, hv, ev⟩ := spec_ok_exists (unguarded_spec g b)
    rw [hv, Std.bind_ok]
    refine WP.spec_mono (cat_reads_spec r1 (some v) (fun a b' ha hb' => by
      have := h a b ha rfl
      simp only [Option.some.injEq] at hb'; subst hb'; omega)) ?_
    intro o ho; simp [rlen] at ho ⊢; omega

end CedarcProofs
