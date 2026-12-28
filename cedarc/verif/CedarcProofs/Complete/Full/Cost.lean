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
import CedarcProofs.Complete.Full.PathLoops

/-!
# Totality of the cost and the occurrence count of an expression

`normalize::cost_e x` and `compiler::occ_e e x` sum `usize`s with `add_nat`, which returns
`Err Overflow` on a carry. Both sums are at most `exprBound x = 12 * xsz x + 4`: a node costs at
most `4` more than its children (`GetAttr`), a node has at most three children, and `xsz` counts
the inner nodes. So both return `Ok` when `exprBound x` fits in a `usize`.
-/

open Aeneas Aeneas.Std Result
namespace CedarcProofs.CF
open CedarcProofs cedarc_kernel

/-- The bound on `cost_e x` and on `occ_e e x`. -/
def exprBound (x : types.Expr) : Nat := 12 * xsz x + 4

theorem sum_drop_succ {α : Type} (f : α → Nat) (l : List α) (i : Nat) (h : i < l.length) :
    ((l.drop i).map f).sum = f l[i] + ((l.drop (i + 1)).map f).sum := by
  rw [List.drop_eq_getElem_cons h, List.map_cons, List.sum_cons]

theorem sum_bound_le : ∀ l : List types.Expr, (l.map exprBound).sum ≤ 12 * xsum l
  | [] => by simp
  | x :: l => by have := sum_bound_le l; simp [xsum, exprBound] at *; omega

theorem asum_bound_le : ∀ l : List (alloc.vec.Vec Std.U8 × types.Expr),
    (l.map (fun p => exprBound p.2)).sum ≤ 12 * xasum l
  | [] => by simp
  | (_, x) :: l => by have := asum_bound_le l; simp [xasum, exprBound] at *; omega

theorem cost_e_ok_n : ∀ (n : Nat) (x : types.Expr), xsz x < n → exprBound x ≤ Usize.max →
    normalize.cost_e x ⦃ r => OkP (fun k => k.val ≤ exprBound x) r ⦄ := by
  intro n
  induction n with
  | zero => intro x h; omega
  | succ n ih =>
    intro x hn hb
    have hplus : ∀ (m : Usize) (a : types.Expr), xsz a < n → m.val + exprBound a ≤ Usize.max →
        normalize.cost_plus m a ⦃ r => OkP (fun k => k.val ≤ m.val + exprBound a) r ⦄ := by
      intro m a ha hab
      rw [normalize.cost_plus.eq_def]
      obtain ⟨k, hk, hkb⟩ := okP_exists (ih a ha (by omega))
      rw [hk, Std.bind_ok]
      obtain ⟨r, hr, hr2⟩ := spec_ok_exists (compiler_add_nat_spec m k (by omega))
      simp only [hr, WP.spec_ok]
      cases r <;> simp_all
    have hplus2 : ∀ (m : Usize) (a b : types.Expr), xsz a < n → xsz b < n →
        m.val + exprBound a + exprBound b ≤ Usize.max →
        normalize.cost_plus2 m a b ⦃ r => OkP (fun k => k.val ≤ m.val + exprBound a + exprBound b) r ⦄ := by
      intro m a b ha hb' hab
      rw [normalize.cost_plus2.eq_def]
      obtain ⟨k, hk, hkb⟩ := okP_exists (hplus m a ha (by omega))
      rw [hk, Std.bind_ok]
      dsimp only
      obtain ⟨r, hr, hr2⟩ := okP_exists (hplus k b hb' (by omega))
      simp only [hr, WP.spec_ok, okP_ok]; omega
    have hlist : ∀ (xs : alloc.vec.Vec types.Expr), (∀ y ∈ xs.val, xsz y < n) →
        ∀ (k : Nat) (m i : Usize), xs.val.length - i.val = k → i.val ≤ xs.val.length →
        m.val + ((xs.val.drop i.val).map exprBound).sum ≤ Usize.max →
        normalize.cost_e_list_loop xs m i ⦃ r => OkP (fun k =>
          k.val ≤ m.val + ((xs.val.drop i.val).map exprBound).sum) r ⦄ := by
      intro xs hxs k
      induction k with
      | zero =>
        intro m i hk hi hm
        rw [normalize.cost_e_list_loop.eq_1]
        have : ¬ i < alloc.vec.Vec.len xs := by scalar_tac
        simp only [this, ↓reduceIte, WP.spec_ok, okP_ok]; omega
      | succ k ihk =>
        intro m i hk hi hm
        rw [normalize.cost_e_list_loop.eq_1]
        have hlt : i < alloc.vec.Vec.len xs := by scalar_tac
        have hlt' : i.val < xs.val.length := by scalar_tac
        simp only [hlt, ↓reduceIte]
        rw [index_ok _ _ hlt', Std.bind_ok]
        rw [sum_drop_succ _ _ _ hlt'] at hm ⊢
        obtain ⟨c, hc, hcb⟩ := okP_exists (hplus m xs.val[i.val] (hxs _ (List.getElem_mem _)) (by omega))
        rw [hc, Std.bind_ok]
        dsimp only
        obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by scalar_tac)
        rw [hi2, Std.bind_ok]
        have := ihk c i2 (by omega) (by omega) (by rw [ei2]; omega)
        rw [ei2] at this
        obtain ⟨r, hr, hrb⟩ := okP_exists this
        simp only [hr, WP.spec_ok, okP_ok]; omega
    have hrec : ∀ (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Expr)),
        (∀ a y, (a, y) ∈ axs.val → xsz y < n) →
        ∀ (k : Nat) (m i : Usize), axs.val.length - i.val = k → i.val ≤ axs.val.length →
        m.val + ((axs.val.drop i.val).map (fun p => exprBound p.2)).sum ≤ Usize.max →
        normalize.cost_e_rec_loop axs m i ⦃ r => OkP (fun k =>
          k.val ≤ m.val + ((axs.val.drop i.val).map (fun p => exprBound p.2)).sum) r ⦄ := by
      intro axs hxs k
      induction k with
      | zero =>
        intro m i hk hi hm
        rw [normalize.cost_e_rec_loop.eq_1]
        have : ¬ i < alloc.vec.Vec.len axs := by scalar_tac
        simp only [this, ↓reduceIte, WP.spec_ok, okP_ok]; omega
      | succ k ihk =>
        intro m i hk hi hm
        rw [normalize.cost_e_rec_loop.eq_1]
        have hlt : i < alloc.vec.Vec.len axs := by scalar_tac
        have hlt' : i.val < axs.val.length := by scalar_tac
        simp only [hlt, ↓reduceIte]
        rw [index_ok _ _ hlt', Std.bind_ok]
        rw [sum_drop_succ _ _ _ hlt'] at hm ⊢
        have hmem := List.getElem_mem hlt'
        rcases heq : axs.val[i.val] with ⟨a, y⟩
        rw [heq] at hm hmem
        obtain ⟨c, hc, hcb⟩ := okP_exists (hplus m y (hxs a y hmem) (by simp only at hm; omega))
        simp only [Std.uncurry]
        rw [hc, Std.bind_ok]
        dsimp only
        obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by scalar_tac)
        rw [hi2, Std.bind_ok]
        have := ihk c i2 (by omega) (by omega) (by rw [ei2]; simp only at hm hcb; omega)
        rw [ei2] at this
        obtain ⟨r, hr, hrb⟩ := okP_exists this
        simp only [hr, WP.spec_ok, okP_ok]; omega
    rw [normalize.cost_e.eq_def]
    cases x with
    | Lit _ => simp [exprBound]
    | Var _ => simp [exprBound]
    | Ite a b c =>
      simp only [xsz, exprBound] at hn hb ⊢
      simp only [rc_deref_eq, Std.bind_ok]
      obtain ⟨k, hk, hkb⟩ := okP_exists (hplus2 1#usize a b (by omega) (by omega) (by simp [exprBound]; omega))
      rw [hk, Std.bind_ok]
      dsimp only
      obtain ⟨k2, hk2, hkb2⟩ := okP_exists (hplus k c (by omega) (by simp [exprBound] at hkb ⊢; omega))
      rw [hk2]; simp only [WP.spec_ok, okP_ok]; simp [exprBound] at hkb hkb2; omega
    | And a b | Or a b | BinaryApp _ a b =>
      simp only [xsz, exprBound] at hn hb ⊢
      simp only [rc_deref_eq, Std.bind_ok]
      obtain ⟨k, hk, hkb⟩ := okP_exists (hplus2 1#usize a b (by omega) (by omega) (by simp [exprBound]; omega))
      rw [hk]; simp only [WP.spec_ok, okP_ok]; simp [exprBound] at hkb; omega
    | UnaryApp _ a =>
      simp only [xsz, exprBound] at hn hb ⊢
      simp only [rc_deref_eq, Std.bind_ok]
      obtain ⟨k, hk, hkb⟩ := okP_exists (hplus 1#usize a (by omega) (by simp [exprBound]; omega))
      rw [hk]; simp only [WP.spec_ok, okP_ok]; simp [exprBound] at hkb; omega
    | GetAttr a _ =>
      simp only [xsz, exprBound] at hn hb ⊢
      simp only [rc_deref_eq, Std.bind_ok]
      obtain ⟨r, hr, hrb⟩ := okP_exists (hplus 4#usize a (by omega) (by simp [exprBound]; omega))
      simp only [exprBound] at hrb
      have h0 : ∀ v, xsz (types.Expr.Var v) = 0 := fun _ => rfl
      rw [normalize.cost_get_attr.eq_def]
      cases a with
      | Var v => cases v <;> simp only [hr, WP.spec_ok, okP_ok] <;> simp [h0] at hrb ⊢ <;> omega
      | _ => simp only [hr, WP.spec_ok, okP_ok]; simp at hrb ⊢; omega
    | HasAttr a _ =>
      simp only [xsz, exprBound] at hn hb ⊢
      simp only [rc_deref_eq, Std.bind_ok]
      obtain ⟨k, hk, hkb⟩ := okP_exists (hplus 2#usize a (by omega) (by simp [exprBound]; omega))
      rw [hk]; simp only [WP.spec_ok, okP_ok]; simp [exprBound] at hkb; omega
    | ExtHasAttr a _ _ =>
      simp only [xsz, exprBound] at hn hb ⊢
      simp only [rc_deref_eq, Std.bind_ok]
      obtain ⟨k, hk, hkb⟩ := okP_exists (hplus 2#usize a (by omega) (by simp [exprBound]; omega))
      rw [hk]; simp only [WP.spec_ok, okP_ok]; simp [exprBound] at hkb; omega
    | Set xs =>
      simp only [xsz, exprBound] at hn hb ⊢
      have hs := sum_bound_le xs.val
      rw [xvsz_eq] at hn hb ⊢
      have hl := hlist xs (fun y hy => by have := xsum_lt hy; omega) _ 0#usize 0#usize rfl (by simp)
        (by simp; omega)
      obtain ⟨k, hk, hkb⟩ := okP_exists hl
      have hk' : normalize.cost_e_list xs = ok (.Ok k) := by rw [normalize.cost_e_list.eq_def]; exact hk
      rw [hk', Std.bind_ok]
      dsimp only
      obtain ⟨r, hr, hr2⟩ := okP_exists (compiler_add_nat_spec 1#usize k (by simp at hkb ⊢; omega))
      rw [hr]; simp only [WP.spec_ok, okP_ok]; simp at hkb hr2; omega
    | Call _ xs =>
      simp only [xsz, exprBound] at hn hb ⊢
      have hs := sum_bound_le xs.val
      rw [xvsz_eq] at hn hb ⊢
      have hl := hlist xs (fun y hy => by have := xsum_lt hy; omega) _ 0#usize 0#usize rfl (by simp)
        (by simp; omega)
      obtain ⟨k, hk, hkb⟩ := okP_exists hl
      have hk' : normalize.cost_e_list xs = ok (.Ok k) := by rw [normalize.cost_e_list.eq_def]; exact hk
      rw [hk', Std.bind_ok]
      dsimp only
      obtain ⟨r, hr, hr2⟩ := okP_exists (compiler_add_nat_spec 1#usize k (by simp at hkb ⊢; omega))
      rw [hr]; simp only [WP.spec_ok, okP_ok]; simp at hkb hr2; omega
    | Record axs =>
      simp only [xsz, exprBound] at hn hb ⊢
      have hs := asum_bound_le axs.val
      rw [xavsz_eq] at hn hb ⊢
      have hl := hrec axs (fun a y hy => by have := xasum_lt hy; omega) _ 0#usize 0#usize rfl (by simp)
        (by simp; omega)
      obtain ⟨k, hk, hkb⟩ := okP_exists hl
      have hk' : normalize.cost_e_rec axs = ok (.Ok k) := by rw [normalize.cost_e_rec.eq_def]; exact hk
      rw [hk', Std.bind_ok]
      dsimp only
      obtain ⟨r, hr, hr2⟩ := okP_exists (compiler_add_nat_spec 1#usize k (by simp at hkb ⊢; omega))
      rw [hr]; simp only [WP.spec_ok, okP_ok]; simp at hkb hr2; omega

theorem cost_e_ok (x : types.Expr) (hb : exprBound x ≤ Usize.max) :
    normalize.cost_e x ⦃ r => OkP (fun k => k.val ≤ exprBound x) r ⦄ :=
  cost_e_ok_n (xsz x + 1) x (by omega) hb

theorem occ_self_spec (e x : types.Expr) : compiler.occ_self e x ⦃ r => r.val ≤ 1 ⦄ := by
  unfold compiler.occ_self
  obtain ⟨b, hb, -⟩ := spec_ok_exists (expr_eq_tot (esz x + 1) x e (by omega))
  rw [hb, Std.bind_ok]; split <;> simp

theorem occ_e_ok_n (e : types.Expr) : ∀ (n : Nat) (x : types.Expr), xsz x < n → exprBound x ≤ Usize.max →
    compiler.occ_e e x ⦃ r => OkP (fun k => k.val ≤ exprBound x) r ⦄ := by
  intro n
  induction n with
  | zero => intro x h; omega
  | succ n ih =>
    intro x hn hb
    have hplus : ∀ (m : Usize) (a : types.Expr), xsz a < n → m.val + exprBound a ≤ Usize.max →
        compiler.occ_e1 e m a ⦃ r => OkP (fun k => k.val ≤ m.val + exprBound a) r ⦄ := by
      intro m a ha hab
      rw [compiler.occ_e1.eq_def]
      obtain ⟨k, hk, hkb⟩ := okP_exists (ih a ha (by omega))
      rw [hk, Std.bind_ok]
      obtain ⟨r, hr, hr2⟩ := spec_ok_exists (compiler_add_nat_spec m k (by omega))
      simp only [hr, WP.spec_ok]
      cases r <;> simp_all
    have hplus2 : ∀ (m : Usize) (a b : types.Expr), xsz a < n → xsz b < n →
        m.val + exprBound a + exprBound b ≤ Usize.max →
        compiler.occ_e2 e m a b ⦃ r => OkP (fun k => k.val ≤ m.val + exprBound a + exprBound b) r ⦄ := by
      intro m a b ha hb' hab
      rw [compiler.occ_e2.eq_def]
      obtain ⟨k, hk, hkb⟩ := okP_exists (hplus m a ha (by omega))
      rw [hk, Std.bind_ok]
      dsimp only
      obtain ⟨r, hr, hr2⟩ := okP_exists (hplus k b hb' (by omega))
      simp only [hr, WP.spec_ok, okP_ok]; omega
    have hlist : ∀ (xs : alloc.vec.Vec types.Expr), (∀ y ∈ xs.val, xsz y < n) →
        ∀ (k : Nat) (m i : Usize), xs.val.length - i.val = k → i.val ≤ xs.val.length →
        m.val + ((xs.val.drop i.val).map exprBound).sum ≤ Usize.max →
        compiler.occ_e_list_loop e xs m i ⦃ r => OkP (fun k =>
          k.val ≤ m.val + ((xs.val.drop i.val).map exprBound).sum) r ⦄ := by
      intro xs hxs k
      induction k with
      | zero =>
        intro m i hk hi hm
        rw [compiler.occ_e_list_loop.eq_1]
        have : ¬ i < alloc.vec.Vec.len xs := by scalar_tac
        simp only [this, ↓reduceIte, WP.spec_ok, okP_ok]; omega
      | succ k ihk =>
        intro m i hk hi hm
        rw [compiler.occ_e_list_loop.eq_1]
        have hlt : i < alloc.vec.Vec.len xs := by scalar_tac
        have hlt' : i.val < xs.val.length := by scalar_tac
        simp only [hlt, ↓reduceIte]
        rw [index_ok _ _ hlt', Std.bind_ok]
        rw [sum_drop_succ _ _ _ hlt'] at hm ⊢
        obtain ⟨c, hc, hcb⟩ := okP_exists (hplus m xs.val[i.val] (hxs _ (List.getElem_mem _)) (by omega))
        rw [hc, Std.bind_ok]
        dsimp only
        obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by scalar_tac)
        rw [hi2, Std.bind_ok]
        have := ihk c i2 (by omega) (by omega) (by rw [ei2]; omega)
        rw [ei2] at this
        obtain ⟨r, hr, hrb⟩ := okP_exists this
        simp only [hr, WP.spec_ok, okP_ok]; omega
    have hrec : ∀ (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Expr)),
        (∀ a y, (a, y) ∈ axs.val → xsz y < n) →
        ∀ (k : Nat) (m i : Usize), axs.val.length - i.val = k → i.val ≤ axs.val.length →
        m.val + ((axs.val.drop i.val).map (fun p => exprBound p.2)).sum ≤ Usize.max →
        compiler.occ_e_rec_loop e axs m i ⦃ r => OkP (fun k =>
          k.val ≤ m.val + ((axs.val.drop i.val).map (fun p => exprBound p.2)).sum) r ⦄ := by
      intro axs hxs k
      induction k with
      | zero =>
        intro m i hk hi hm
        rw [compiler.occ_e_rec_loop.eq_1]
        have : ¬ i < alloc.vec.Vec.len axs := by scalar_tac
        simp only [this, ↓reduceIte, WP.spec_ok, okP_ok]; omega
      | succ k ihk =>
        intro m i hk hi hm
        rw [compiler.occ_e_rec_loop.eq_1]
        have hlt : i < alloc.vec.Vec.len axs := by scalar_tac
        have hlt' : i.val < axs.val.length := by scalar_tac
        simp only [hlt, ↓reduceIte]
        rw [index_ok _ _ hlt', Std.bind_ok]
        rw [sum_drop_succ _ _ _ hlt'] at hm ⊢
        have hmem := List.getElem_mem hlt'
        rcases heq : axs.val[i.val] with ⟨a, y⟩
        rw [heq] at hm hmem
        obtain ⟨c, hc, hcb⟩ := okP_exists (hplus m y (hxs a y hmem) (by simp only at hm; omega))
        simp only [Std.uncurry]
        rw [hc, Std.bind_ok]
        dsimp only
        obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by scalar_tac)
        rw [hi2, Std.bind_ok]
        have := ihk c i2 (by omega) (by omega) (by rw [ei2]; simp only at hm hcb; omega)
        rw [ei2] at this
        obtain ⟨r, hr, hrb⟩ := okP_exists this
        simp only [hr, WP.spec_ok, okP_ok]; omega
    obtain ⟨n0, hn0, hn0b⟩ := spec_ok_exists (occ_self_spec e x)
    rw [compiler.occ_e.eq_def, hn0, Std.bind_ok]
    cases x with
    | Lit _ => simp [exprBound]; omega
    | Var _ => simp [exprBound]; omega
    | Ite a b c =>
      simp only [xsz, exprBound] at hn hb ⊢
      simp only [rc_deref_eq, Std.bind_ok]
      obtain ⟨k, hk, hkb⟩ := okP_exists (hplus2 n0 a b (by omega) (by omega) (by simp [exprBound]; omega))
      rw [hk, Std.bind_ok]
      dsimp only
      obtain ⟨k2, hk2, hkb2⟩ := okP_exists (hplus k c (by omega) (by simp [exprBound] at hkb ⊢; omega))
      rw [hk2]; simp only [WP.spec_ok, okP_ok]; simp [exprBound] at hkb hkb2; omega
    | And a b | Or a b | BinaryApp _ a b =>
      simp only [xsz, exprBound] at hn hb ⊢
      simp only [rc_deref_eq, Std.bind_ok]
      obtain ⟨k, hk, hkb⟩ := okP_exists (hplus2 n0 a b (by omega) (by omega) (by simp [exprBound]; omega))
      rw [hk]; simp only [WP.spec_ok, okP_ok]; simp [exprBound] at hkb; omega
    | UnaryApp _ a | GetAttr a _ | HasAttr a _ =>
      simp only [xsz, exprBound] at hn hb ⊢
      simp only [rc_deref_eq, Std.bind_ok]
      obtain ⟨k, hk, hkb⟩ := okP_exists (hplus n0 a (by omega) (by simp [exprBound]; omega))
      rw [hk]; simp only [WP.spec_ok, okP_ok]; simp [exprBound] at hkb; omega
    | ExtHasAttr a _ _ =>
      simp only [xsz, exprBound] at hn hb ⊢
      simp only [rc_deref_eq, Std.bind_ok]
      obtain ⟨k, hk, hkb⟩ := okP_exists (hplus n0 a (by omega) (by simp [exprBound]; omega))
      rw [hk]; simp only [WP.spec_ok, okP_ok]; simp [exprBound] at hkb; omega
    | Set xs | Call _ xs =>
      simp only [xsz, exprBound] at hn hb ⊢
      have hs := sum_bound_le xs.val
      rw [xvsz_eq] at hn hb ⊢
      have hl := hlist xs (fun y hy => by have := xsum_lt hy; omega) _ 0#usize 0#usize rfl (by simp)
        (by simp; omega)
      obtain ⟨k, hk, hkb⟩ := okP_exists hl
      have hk' : compiler.occ_e_list e xs = ok (.Ok k) := by rw [compiler.occ_e_list.eq_def]; exact hk
      rw [hk', Std.bind_ok]
      dsimp only
      obtain ⟨r, hr, hr2⟩ := okP_exists (compiler_add_nat_spec n0 k (by simp at hkb ⊢; omega))
      rw [hr]; simp only [WP.spec_ok, okP_ok]; simp at hkb hr2; omega
    | Record axs =>
      simp only [xsz, exprBound] at hn hb ⊢
      have hs := asum_bound_le axs.val
      rw [xavsz_eq] at hn hb ⊢
      have hl := hrec axs (fun a y hy => by have := xasum_lt hy; omega) _ 0#usize 0#usize rfl (by simp)
        (by simp; omega)
      obtain ⟨k, hk, hkb⟩ := okP_exists hl
      have hk' : compiler.occ_e_rec e axs = ok (.Ok k) := by rw [compiler.occ_e_rec.eq_def]; exact hk
      rw [hk', Std.bind_ok]
      dsimp only
      obtain ⟨r, hr, hr2⟩ := okP_exists (compiler_add_nat_spec n0 k (by simp at hkb ⊢; omega))
      rw [hr]; simp only [WP.spec_ok, okP_ok]; simp at hkb hr2; omega

theorem occ_e_ok (e x : types.Expr) (hb : exprBound x ≤ Usize.max) :
    compiler.occ_e e x ⦃ r => OkP (fun k => k.val ≤ exprBound x) r ⦄ :=
  occ_e_ok_n e (xsz x + 1) x (by omega) hb

end CedarcProofs.CF
