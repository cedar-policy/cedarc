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
import KernelProofs.TotalEq

/-!
# Totality of the least upper bound of types

`lub.rs`: `lub` recurses on the first type, by the size `tsz` of `Clone.lean`; `lub_fields`
pushes one field per field of its argument.
-/
open Aeneas Aeneas.Std Result
namespace KernelProofs
open cedarc_kernel

theorem cty_eq_spec_lub (a b : types.CedarType) : eq.cty_eq a b ⦃ _ => True ⦄ :=
  cty_eq_total (tsz a + 1) a b (by omega)

@[step] theorem lub_bool_spec (a b : types.BoolType) : lub.lub_bool a b ⦃ _ => True ⦄ := by
  unfold lub.lub_bool
  obtain ⟨c, hc, -⟩ := spec_ok_exists (bt_eq_spec a b)
  rw [hc, Std.bind_ok]
  cases c
  · simp
  · simp only [↓reduceIte]; rw [clone_bt_total, WP.spec_ok]; trivial

@[step] theorem lub_eq_spec (a b : types.CedarType) : lub.lub_eq a b ⦃ _ => True ⦄ := by
  unfold lub.lub_eq
  obtain ⟨c, hc, -⟩ := spec_ok_exists (cty_eq_spec_lub a b)
  rw [hc, Std.bind_ok]
  cases c
  · simp
  · simp only [↓reduceIte]; rw [clone_cty_total, Std.bind_ok, WP.spec_ok]; trivial

theorem lub_fields_loop_tot (a b : alloc.vec.Vec types.Field) (hl : a.val.length = b.val.length)
    (hc : ∀ j (hj : j < a.val.length) y, lub.lub a.val[j].ty y ⦃ _ => True ⦄) :
    ∀ (m : Nat) (out : alloc.vec.Vec types.Field) (i : Usize), a.val.length - i.val = m →
      out.val.length ≤ i.val → lub.lub_fields_loop a b out i ⦃ _ => True ⦄ := by
  have := vec_len_le a
  clear lub_fields_loop_tot
  intro m
  induction m with
  | zero =>
    intro out i hm ho
    rw [lub.lub_fields_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len a := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ m ihm =>
    intro out i hm ho
    rw [lub.lub_fields_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len a := by rw [usize_lt_len]; omega
    have hlt' : i.val < a.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok, index_ok _ _ (by omega), Std.bind_ok]
    obtain ⟨b1, hb1, -⟩ := spec_ok_exists (bytes_eq_spec a.val[i.val].attr b.val[i.val].attr)
    rw [hb1, Std.bind_ok]
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    · simp only [↓reduceIte]
      by_cases hr : (a.val[i.val].required != b.val[i.val].required) = true
      · simp [hr]
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨o, ho', -⟩ := spec_ok_exists (hc i.val hlt' b.val[i.val].ty)
        rw [ho', Std.bind_ok]
        cases o with
        | none => simp
        | some t =>
          dsimp only
          rw [clone_bytes_total, Std.bind_ok]
          obtain ⟨o1, hpo, eo⟩ := push_ok out (types.Field.mk a.val[i.val].attr a.val[i.val].required t)
            (by omega)
          obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
          rw [hpo, Std.bind_ok, hi1, Std.bind_ok]
          exact ihm o1 i1 (by omega) (by rw [eo]; simp; omega)

theorem lub_tot (n : Nat) : ∀ (a b : types.CedarType), tsz a < n → lub.lub a b ⦃ _ => True ⦄ := by
  clear lub_tot
  induction n with
  | zero => intro a b h; omega
  | succ n ih =>
    intro a b hn
    rw [lub.lub.eq_def]
    cases a <;> cases b <;> try (exact lub_eq_spec _ _)
    case Bool.Bool x y =>
      dsimp only
      obtain ⟨c, hc, -⟩ := spec_ok_exists (lub_bool_spec x y)
      rw [hc, Std.bind_ok]; simp
    case Set.Set x y =>
      dsimp only
      obtain ⟨o, ho, -⟩ := spec_ok_exists (ih x y (by simp only [tsz] at hn; omega))
      rw [ho, Std.bind_ok]
      cases o <;> simp
    case Record.Record x y =>
      dsimp only
      obtain ⟨v, hv, ev⟩ := spec_ok_exists (rc_deref_spec alloc.alloc.Global x)
      obtain ⟨v1, hv1, ev1⟩ := spec_ok_exists (rc_deref_spec alloc.alloc.Global y)
      rw [hv, Std.bind_ok, hv1, Std.bind_ok]
      rw [ev, ev1]
      have hfields : lub.lub_fields x y ⦃ _ => True ⦄ := by
        unfold lub.lub_fields
        by_cases h : alloc.vec.Vec.len x != alloc.vec.Vec.len y
        · simp [h]
        · simp only [h, Bool.false_eq_true, ↓reduceIte]
          have hl : x.val.length = y.val.length := by
            simp [alloc.vec.Vec.len] at h; exact h
          exact lub_fields_loop_tot x y hl (fun j hj z =>
            ih _ z (by have := tsz_get x j hj; simp only [tsz] at this hn ⊢; omega)) _ _ 0#usize rfl (by simp)
      obtain ⟨o, ho, -⟩ := spec_ok_exists hfields
      rw [ho, Std.bind_ok]
      cases o with
      | none => simp
      | some fs => simp [rc_new_spec]

@[step] theorem lub_spec (a b : types.CedarType) : lub.lub a b ⦃ _ => True ⦄ :=
  lub_tot (tsz a + 1) a b (by omega)

@[step] theorem subty_spec (a b : types.CedarType) : lub.subty a b ⦃ _ => True ⦄ := by
  unfold lub.subty
  obtain ⟨o, ho, -⟩ := spec_ok_exists (lub_spec a b)
  rw [ho, Std.bind_ok]
  cases o with
  | none => simp
  | some t => exact cty_eq_spec_lub t b

@[step] theorem as_bool_spec (t : types.CedarType) : lub.as_bool t ⦃ _ => True ⦄ := by
  unfold lub.as_bool; cases t <;> simp [clone_bt_total]

@[step] theorem is_record_ty_spec (t : types.CedarType) : lub.is_record_ty t ⦃ _ => True ⦄ := by
  unfold lub.is_record_ty; cases t <;> simp

@[step] theorem is_entity_ty_spec (t : types.CedarType) : lub.is_entity_ty t ⦃ _ => True ⦄ := by
  unfold lub.is_entity_ty; cases t <;> simp

end KernelProofs
