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
import CedarcProofs.Total.Subst

/-!
# Totality of `check_entities`

`validate.rs`: `check_entities` walks an expression and looks each entity uid and entity type
up in the schema. It pushes nothing, so it returns `ok` for every schema and expression. The
recursion is by induction on a bound `n` with `esz x < n`; `check_entities2` takes two siblings
and `check_entities_list`, `check_entities_rec` the elements of a `Set`, `Call` or `Record`.
-/
open Aeneas Aeneas.Std Result
namespace CedarcProofs
open cedarc_kernel

theorem check_entities_list_loop_spec (schema : types.Schema) (xs : alloc.vec.Vec types.Expr)
    (IH : ∀ j (h : j < xs.val.length), validate.check_entities schema xs.val[j] ⦃ _ => True ⦄) :
    ∀ (n : Nat) (i : Usize), xs.val.length - i.val = n →
      validate.check_entities_list_loop schema xs i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  intro n
  induction n with
  | zero =>
    intro i hn
    rw [validate.check_entities_list_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro i hn
    rw [validate.check_entities_list_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    have hlt' : i.val < xs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨r, hr, -⟩ := spec_ok_exists (IH i.val hlt')
    rw [hr, Std.bind_ok]
    cases r with
    | Ok _ =>
      obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
      simp only [hi2, Std.bind_ok]
      exact ih i2 (by omega)
    | Err _ => simp

theorem check_entities_rec_loop_spec (schema : types.Schema)
    (axs : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × types.Expr))
    (IH : ∀ j (h : j < axs.val.length), validate.check_entities schema axs.val[j].2 ⦃ _ => True ⦄) :
    ∀ (n : Nat) (i : Usize), axs.val.length - i.val = n →
      validate.check_entities_rec_loop schema axs i ⦃ _ => True ⦄ := by
  have := vec_len_le axs
  intro n
  induction n with
  | zero =>
    intro i hn
    rw [validate.check_entities_rec_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len axs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro i hn
    rw [validate.check_entities_rec_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len axs := by rw [usize_lt_len]; omega
    have hlt' : i.val < axs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    have hI := IH i.val hlt'
    rcases hpe : axs.val[i.val] with ⟨v, e⟩
    rw [hpe] at hI
    dsimp only at hI
    obtain ⟨r, hr, -⟩ := spec_ok_exists hI
    simp [hr]
    cases r with
    | Ok _ =>
      obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
      simp only [hi2, Std.bind_ok]
      exact ih i2 (by omega)
    | Err _ => simp

theorem check_entities_tot_n (schema : types.Schema) :
    ∀ (n : Nat) (x : types.Expr), esz x < n → validate.check_entities schema x ⦃ _ => True ⦄
  | 0, _, h => by omega
  | n + 1, x, hn => by
    have ih : ∀ y, esz y < n → validate.check_entities schema y ⦃ _ => True ⦄ :=
      fun y hy => check_entities_tot_n schema n y hy
    have ih2 : ∀ y z, esz y < n → esz z < n → validate.check_entities2 schema y z ⦃ _ => True ⦄ := by
      intro y z hy hz
      unfold validate.check_entities2
      have h1 := ih y hy; have h2 := ih z hz
      step*
    rw [validate.check_entities.eq_def]
    cases x with
    | Lit p =>
      cases p <;> step*
    | Var v => simp
    | Ite a b c =>
      simp only [esz] at hn
      have h1 := ih a (by omega); have h2 := ih b (by omega); have h3 := ih c (by omega)
      step*
    | And a b =>
      simp only [esz] at hn
      have h1 := ih2 a b (by omega) (by omega)
      step*
    | Or a b =>
      simp only [esz] at hn
      have h1 := ih2 a b (by omega) (by omega)
      step*
    | UnaryApp o a =>
      simp only [esz] at hn
      have h1 := ih a (by omega)
      cases o <;> step*
    | BinaryApp o a b =>
      simp only [esz] at hn
      have h1 := ih2 a b (by omega) (by omega)
      step*
    | GetAttr a s =>
      simp only [esz] at hn
      have h1 := ih a (by omega)
      step*
    | HasAttr a s =>
      simp only [esz] at hn
      have h1 := ih a (by omega)
      step*
    | ExtHasAttr a s l =>
      simp only [esz] at hn
      have h1 := ih a (by omega)
      step*
    | Set xs =>
      simp only [esz] at hn
      dsimp only
      rw [validate.check_entities_list.eq_1]
      exact check_entities_list_loop_spec schema xs
        (fun j hj => ih _ (by have := evsz_get xs j hj; omega)) _ 0#usize rfl
    | Record axs =>
      simp only [esz] at hn
      dsimp only
      rw [validate.check_entities_rec.eq_1]
      exact check_entities_rec_loop_spec schema axs
        (fun j hj => ih _ (by have := avsz_get axs j hj; omega)) _ 0#usize rfl
    | Call f xs =>
      simp only [esz] at hn
      dsimp only
      rw [validate.check_entities_list.eq_1]
      exact check_entities_list_loop_spec schema xs
        (fun j hj => ih _ (by have := evsz_get xs j hj; omega)) _ 0#usize rfl

@[step] theorem check_entities_spec (schema : types.Schema) (x : types.Expr) :
    validate.check_entities schema x ⦃ _ => True ⦄ := check_entities_tot_n schema (esz x + 1) x (by omega)

@[step] theorem check_entities2_spec (schema : types.Schema) (x1 x2 : types.Expr) :
    validate.check_entities2 schema x1 x2 ⦃ _ => True ⦄ := by
  unfold validate.check_entities2; step*

@[step] theorem check_entities_list_spec (schema : types.Schema) (xs : alloc.vec.Vec types.Expr) :
    validate.check_entities_list schema xs ⦃ _ => True ⦄ := by
  rw [validate.check_entities_list.eq_1]
  exact check_entities_list_loop_spec schema xs (fun j _ => check_entities_spec schema _) _ 0#usize rfl

@[step] theorem check_entities_rec_spec (schema : types.Schema)
    (axs : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × types.Expr)) :
    validate.check_entities_rec schema axs ⦃ _ => True ⦄ := by
  rw [validate.check_entities_rec.eq_1]
  exact check_entities_rec_loop_spec schema axs (fun j _ => check_entities_spec schema _) _ 0#usize rfl

end CedarcProofs
