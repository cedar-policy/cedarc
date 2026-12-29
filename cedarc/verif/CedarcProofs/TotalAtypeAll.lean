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
import CedarcProofs.Total.Walk

/-!
# Totality of `atype_all`

`atype_all x envs sts` types `x` in every environment of `sts` at once. The result has one
`Out` per environment, and every list in it (capabilities, reads, guards) has at most `xsz x`
entries, provided the capabilities of the inputs have at most `I` entries and `I + xsz x` fits in a
`Vec` (`AtypeAllSpec`). The proof is by induction on `n` with `xsz x < n`, as in
`clone_expr_total_n` (`Total/Clone.lean`). The loops over the elements of a set, call or record take
the specification of their elements as a hypothesis.

The second input of `ite` and `and` carries the first result's capabilities
(`caps_union c c1`), so its bound is `I + xsz x1`. This is why the bound on a node is the
sum over its children and not the maximum.
-/
open Aeneas Aeneas.Std Result
namespace CedarcProofs
open cedarc_kernel

/-- `atype_all x` returns one result per environment, bounded by `xsz x`. -/
def AtypeAllSpec (x : types.Expr) : Prop :=
  ∀ (envs : alloc.vec.Vec types.Env) (sts : alloc.vec.Vec types.In) (I : Nat),
    envs.val.length = sts.val.length → AllInCap I sts.val → I + xsz x ≤ Usize.max →
    walk.atype_all x envs sts ⦃ r =>
      r.2.val.length = sts.val.length ∧ AllOutLe (xsz x) r.2.val ⦄

theorem xsz_sum_le : ∀ (xs : List types.Expr), (xs.map xsz).sum ≤ xsum xs
  | [] => by simp [xsum]
  | x :: xs => by have := xsz_sum_le xs; simp [xsum]; omega

theorem xasz_sum_le : ∀ (axs : List (alloc.vec.Vec U8 × types.Expr)),
    (axs.map (fun p => xsz p.2)).sum ≤ xasum axs
  | [] => by simp [xasum]
  | (a, x) :: xs => by have := xasz_sum_le xs; simp [xasum]; omega

theorem AllOptLe.mono {N M : Nat} {l : List (Option (alloc.vec.Vec types.Out))}
    (h : AllOptLe N l) (hNM : N ≤ M) : AllOptLe M l :=
  fun r hr rs hrs => Nat.le_trans (h r hr rs hrs) hNM

theorem AllRecLe.mono {N M : Nat} {l : List (Option (alloc.vec.Vec (alloc.vec.Vec U8 × types.Out)))}
    (h : AllRecLe N l) (hNM : N ≤ M) : AllRecLe M l :=
  fun r hr rs hrs => Nat.le_trans (h r hr rs hrs) hNM

/-! ## Loops over the elements of a set, call or record -/

theorem atype_all_list_loop_le (xs : alloc.vec.Vec types.Expr) (envs : alloc.vec.Vec types.Env)
    (sts : alloc.vec.Vec types.In) {I : Nat} (he : envs.val.length = sts.val.length)
    (hs : AllInCap I sts.val) (hI : ∀ x ∈ xs.val, I + xsz x ≤ Usize.max)
    (IH : ∀ x ∈ xs.val, AtypeAllSpec x) :
    ∀ (n : Nat) (ms : alloc.vec.Vec types.MTypedExpr)
      (cols : alloc.vec.Vec (alloc.vec.Vec types.Out)) (j : Usize),
      xs.val.length - j.val = n → j.val ≤ xs.val.length → ms.val.length = j.val →
      cols.val.length = j.val → ColsAt sts.val.length (xs.val.map xsz) cols.val →
      walk.atype_all_list_loop xs envs sts ms cols j ⦃ r =>
        ColsOK sts.val.length (xs.val.map xsz) r.2.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro ms cols j hn hj hm hc hca
    rw [walk.atype_all_list_loop.eq_1]
    have : ¬ j < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by simp; omega, hca⟩
  | succ n ih =>
    intro ms cols j hn hj hm hc hca
    rw [walk.atype_all_list_loop.eq_1]
    have hlt : j < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    have hlt' : j.val < xs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le xs
    rw [index_ok xs j hlt']
    simp only [Std.bind_ok, clone_expr_total]
    obtain ⟨v, hv, hvl, hvc⟩ := spec_ok_exists (elem_ins_le false j sts hs)
    simp only [hv, Std.bind_ok]
    have hmem : xs.val[j.val]'hlt' ∈ xs.val := List.getElem_mem _
    obtain ⟨⟨m, rs⟩, hat, hrl, hrb⟩ := spec_ok_exists
      (IH _ hmem envs v I (by omega) hvc (hI _ hmem))
    dsimp only at hrl hrb
    simp only [hat, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨ms1, hms1, ems1⟩ := push_ok ms m (by omega)
    obtain ⟨cols1, hcols1, ecols1⟩ := push_ok cols rs (by omega)
    obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
    simp only [hms1, hcols1, hj1, Std.bind_ok]
    refine ih ms1 cols1 j1 (by omega) (by omega) (by rw [ems1]; simp; omega)
      (by rw [ecols1]; simp; omega) ?_
    rw [ecols1]
    refine hca.push rs (by omega) ?_
    rw [hc, List.getD_eq_getElem _ _ (by simpa using hlt'), List.getElem_map]
    exact hrb

theorem atype_all_list_le (xs : alloc.vec.Vec types.Expr) (envs : alloc.vec.Vec types.Env)
    (sts : alloc.vec.Vec types.In) {I : Nat} (he : envs.val.length = sts.val.length)
    (hs : AllInCap I sts.val) (hI : ∀ x ∈ xs.val, I + xsz x ≤ Usize.max)
    (IH : ∀ x ∈ xs.val, AtypeAllSpec x) :
    walk.atype_all_list xs envs sts ⦃ r => ColsOK sts.val.length (xs.val.map xsz) r.2.val ⦄ := by
  rw [walk.atype_all_list.eq_1]
  generalize hw : alloc.vec.Vec.with_capacity types.MTypedExpr _ = ms0
  generalize hw' : alloc.vec.Vec.with_capacity (alloc.vec.Vec types.Out) _ = cols0
  have h0 : ms0.val = [] := by rw [← hw]; simp [alloc.vec.Vec.with_capacity]
  have h1 : cols0.val = [] := by rw [← hw']; simp [alloc.vec.Vec.with_capacity]
  exact atype_all_list_loop_le xs envs sts he hs hI IH xs.val.length ms0 cols0 0#usize
    (by simp) (by simp) (by simp [h0])
    (by simp [h1]) (by simp [h1, ColsAt])

theorem atype_all_rec_loop_le (axs : alloc.vec.Vec (alloc.vec.Vec U8 × types.Expr))
    (envs : alloc.vec.Vec types.Env) (sts : alloc.vec.Vec types.In) {I : Nat}
    (he : envs.val.length = sts.val.length) (hs : AllInCap I sts.val)
    (hI : ∀ a x, (a, x) ∈ axs.val → I + xsz x ≤ Usize.max)
    (IH : ∀ a x, (a, x) ∈ axs.val → AtypeAllSpec x) :
    ∀ (n : Nat) (ms : alloc.vec.Vec (alloc.vec.Vec U8 × types.MTypedExpr))
      (cols : alloc.vec.Vec (alloc.vec.Vec types.Out)) (j : Usize),
      axs.val.length - j.val = n → j.val ≤ axs.val.length → ms.val.length = j.val →
      cols.val.length = j.val → ColsAt sts.val.length (axs.val.map (fun p => xsz p.2)) cols.val →
      walk.atype_all_rec_loop axs envs sts ms cols j ⦃ r =>
        ColsOK sts.val.length (axs.val.map (fun p => xsz p.2)) r.2.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro ms cols j hn hj hm hc hca
    rw [walk.atype_all_rec_loop.eq_1]
    have : ¬ j < alloc.vec.Vec.len axs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by simp; omega, hca⟩
  | succ n ih =>
    intro ms cols j hn hj hm hc hca
    rw [walk.atype_all_rec_loop.eq_1]
    have hlt : j < alloc.vec.Vec.len axs := by rw [usize_lt_len]; omega
    have hlt' : j.val < axs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le axs
    rw [index_ok axs j hlt']
    rcases hpe : axs.val[j.val]'hlt' with ⟨a, x⟩
    simp only [Std.bind_ok, uncurry_apply_pair, clone_expr_total]
    obtain ⟨v, hv, hvl, hvc⟩ := spec_ok_exists (elem_ins_le true j sts hs)
    simp only [hv, Std.bind_ok]
    have hmem : (a, x) ∈ axs.val := by rw [← hpe]; exact List.getElem_mem _
    obtain ⟨⟨m, rs⟩, hat, hrl, hrb⟩ := spec_ok_exists
      (IH a x hmem envs v I (by omega) hvc (hI a x hmem))
    dsimp only at hrl hrb
    obtain ⟨a2, ha2, hae⟩ := spec_ok_exists (clone_bytes_spec a)
    simp only [hat, ha2, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨ms1, hms1, ems1⟩ := push_ok ms (a2, m) (by omega)
    obtain ⟨cols1, hcols1, ecols1⟩ := push_ok cols rs (by omega)
    obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
    simp only [hms1, hcols1, hj1, Std.bind_ok]
    refine ih ms1 cols1 j1 (by omega) (by omega) (by rw [ems1]; simp; omega)
      (by rw [ecols1]; simp; omega) ?_
    rw [ecols1]
    refine hca.push rs (by omega) ?_
    rw [hc, List.getD_eq_getElem _ _ (by simpa using hlt'), List.getElem_map, hpe]
    exact hrb

theorem atype_all_rec_le (axs : alloc.vec.Vec (alloc.vec.Vec U8 × types.Expr))
    (envs : alloc.vec.Vec types.Env) (sts : alloc.vec.Vec types.In) {I : Nat}
    (he : envs.val.length = sts.val.length) (hs : AllInCap I sts.val)
    (hI : ∀ a x, (a, x) ∈ axs.val → I + xsz x ≤ Usize.max)
    (IH : ∀ a x, (a, x) ∈ axs.val → AtypeAllSpec x) :
    walk.atype_all_rec axs envs sts ⦃ r =>
      ColsOK sts.val.length (axs.val.map (fun p => xsz p.2)) r.2.val ⦄ := by
  rw [walk.atype_all_rec.eq_1]
  generalize hw : alloc.vec.Vec.with_capacity (alloc.vec.Vec U8 × types.MTypedExpr) _ = ms0
  generalize hw' : alloc.vec.Vec.with_capacity (alloc.vec.Vec types.Out) _ = cols0
  have h0 : ms0.val = [] := by rw [← hw]; simp [alloc.vec.Vec.with_capacity]
  have h1 : cols0.val = [] := by rw [← hw']; simp [alloc.vec.Vec.with_capacity]
  exact atype_all_rec_loop_le axs envs sts he hs hI IH axs.val.length ms0 cols0 0#usize
    (by simp) (by simp) (by simp [h0])
    (by simp [h1]) (by simp [h1, ColsAt])

/-! ## The recursion -/

theorem atype_all_total_n : ∀ (n : Nat) (x : types.Expr), xsz x < n → AtypeAllSpec x
  | 0, _, h => by omega
  | n + 1, x, hn => by
    have ih : ∀ y, xsz y < n → AtypeAllSpec y := fun y hy => atype_all_total_n n y hy
    intro envs sts I he hs hI
    rw [walk.atype_all.eq_def]
    cases x with
  | Lit p =>
    simp only [xsz] at hn hI ⊢
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (lit_outs_le p envs sts he)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_of_le rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨hrl, hrb⟩
  | Var v =>
    simp only [xsz] at hn hI ⊢
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (var_outs_le v envs sts he)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_of_le rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨hrl, hrb⟩
  | Ite a b c =>
    simp only [xsz] at hn hI ⊢
    simp only [rc_deref_bind, clone_expr_total, Std.bind_ok]
    obtain ⟨v1, hv1, vl1, vc1⟩ := spec_ok_exists (down_le 0#u8 sts hs)
    simp only [hv1, Std.bind_ok]
    obtain ⟨⟨m1, rs1⟩, hat1, l1, b1⟩ := spec_ok_exists
      (ih a (by omega) envs v1 (I) (by omega) vc1 (by omega))
    dsimp only at l1 b1
    simp only [hat1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨v2, hv2, vl2, vc2⟩ := spec_ok_exists (ff_ins_le 1#u8 sts rs1 hs (by omega) (by omega) b1)
    simp only [hv2, Std.bind_ok]
    obtain ⟨⟨m2, rs2⟩, hat2, l2, b2⟩ := spec_ok_exists
      (ih b (by omega) envs v2 (I + xsz a) (by omega) vc2 (by omega))
    dsimp only at l2 b2
    simp only [hat2, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨v3, hv3, vl3, vc3⟩ := spec_ok_exists (tt_ins_le 2#u8 sts rs1 hs (by omega))
    simp only [hv3, Std.bind_ok]
    obtain ⟨⟨m3, rs3⟩, hat3, l3, b3⟩ := spec_ok_exists
      (ih c (by omega) envs v3 (I) (by omega) vc3 (by omega))
    dsimp only at l3 b3
    simp only [hat3, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (ite_outs_le sts (by omega) rs1 rs2 rs3 (by omega) b1 (by omega) b2 (by omega) b3)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_of_le rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | And a b =>
    simp only [xsz] at hn hI ⊢
    simp only [rc_deref_bind, clone_expr_total, Std.bind_ok]
    obtain ⟨v1, hv1, vl1, vc1⟩ := spec_ok_exists (down_le 0#u8 sts hs)
    simp only [hv1, Std.bind_ok]
    obtain ⟨⟨m1, rs1⟩, hat1, l1, b1⟩ := spec_ok_exists
      (ih a (by omega) envs v1 (I) (by omega) vc1 (by omega))
    dsimp only at l1 b1
    simp only [hat1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨v2, hv2, vl2, vc2⟩ := spec_ok_exists (ff_ins_le 1#u8 sts rs1 hs (by omega) (by omega) b1)
    simp only [hv2, Std.bind_ok]
    obtain ⟨⟨m2, rs2⟩, hat2, l2, b2⟩ := spec_ok_exists
      (ih b (by omega) envs v2 (I + xsz a) (by omega) vc2 (by omega))
    dsimp only at l2 b2
    simp only [hat2, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (and_outs_le sts (by omega) rs1 rs2 (by omega) b1 (by omega) b2)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_of_le rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | Or a b =>
    simp only [xsz] at hn hI ⊢
    simp only [rc_deref_bind, clone_expr_total, Std.bind_ok]
    obtain ⟨v1, hv1, vl1, vc1⟩ := spec_ok_exists (down_le 0#u8 sts hs)
    simp only [hv1, Std.bind_ok]
    obtain ⟨⟨m1, rs1⟩, hat1, l1, b1⟩ := spec_ok_exists
      (ih a (by omega) envs v1 (I) (by omega) vc1 (by omega))
    dsimp only at l1 b1
    simp only [hat1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨v2, hv2, vl2, vc2⟩ := spec_ok_exists (tt_ins_le 1#u8 sts rs1 hs (by omega))
    simp only [hv2, Std.bind_ok]
    obtain ⟨⟨m2, rs2⟩, hat2, l2, b2⟩ := spec_ok_exists
      (ih b (by omega) envs v2 (I) (by omega) vc2 (by omega))
    dsimp only at l2 b2
    simp only [hat2, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (or_outs_le sts (by omega) rs1 rs2 (by omega) b1 (by omega) b2)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_of_le rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | UnaryApp op a =>
    simp only [xsz] at hn hI ⊢
    simp only [rc_deref_bind, clone_expr_total, Std.bind_ok]
    obtain ⟨v1, hv1, vl1, vc1⟩ := spec_ok_exists (down_le 0#u8 sts hs)
    simp only [hv1, Std.bind_ok]
    obtain ⟨⟨m1, rs1⟩, hat1, l1, b1⟩ := spec_ok_exists
      (ih a (by omega) envs v1 (I) (by omega) vc1 (by omega))
    dsimp only at l1 b1
    simp only [hat1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (unary_outs_le op sts rs1 (by omega) b1)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_of_le rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | BinaryApp op a b =>
    simp only [xsz] at hn hI ⊢
    simp only [rc_deref_bind, clone_expr_total, Std.bind_ok]
    obtain ⟨v1, hv1, vl1, vc1⟩ := spec_ok_exists (down_le 0#u8 sts hs)
    simp only [hv1, Std.bind_ok]
    obtain ⟨⟨m1, rs1⟩, hat1, l1, b1⟩ := spec_ok_exists
      (ih a (by omega) envs v1 (I) (by omega) vc1 (by omega))
    dsimp only at l1 b1
    simp only [hat1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨v2, hv2, vl2, vc2⟩ := spec_ok_exists (down_le 1#u8 sts hs)
    simp only [hv2, Std.bind_ok]
    obtain ⟨⟨m2, rs2⟩, hat2, l2, b2⟩ := spec_ok_exists
      (ih b (by omega) envs v2 (I) (by omega) vc2 (by omega))
    dsimp only at l2 b2
    simp only [hat2, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (binary_outs_le op envs sts (by omega) he rs1 rs2 (by omega) b1 (by omega) b2)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_of_le rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | GetAttr a nm =>
    simp only [xsz] at hn hI ⊢
    simp only [rc_deref_bind, clone_expr_total, Std.bind_ok]
    obtain ⟨v1, hv1, vl1, vc1⟩ := spec_ok_exists (down_le 0#u8 sts hs)
    simp only [hv1, Std.bind_ok]
    obtain ⟨⟨m1, rs1⟩, hat1, l1, b1⟩ := spec_ok_exists
      (ih a (by omega) envs v1 (I) (by omega) vc1 (by omega))
    dsimp only at l1 b1
    simp only [hat1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (get_attr_outs_le nm envs sts (by omega) he rs1 (by omega) b1)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_of_le rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | HasAttr a nm =>
    simp only [xsz] at hn hI ⊢
    simp only [rc_deref_bind, clone_expr_total, Std.bind_ok]
    obtain ⟨v1, hv1, vl1, vc1⟩ := spec_ok_exists (down_le 0#u8 sts hs)
    simp only [hv1, Std.bind_ok]
    obtain ⟨⟨m1, rs1⟩, hat1, l1, b1⟩ := spec_ok_exists
      (ih a (by omega) envs v1 (I) (by omega) vc1 (by omega))
    dsimp only at l1 b1
    simp only [hat1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (has_attr_outs_le nm envs sts he rs1 (by omega) b1)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_of_le rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | ExtHasAttr a nm rest =>
    simp only [xsz] at hn hI ⊢
    simp only [rc_deref_bind, clone_expr_total, Std.bind_ok]
    obtain ⟨v1, hv1, vl1, vc1⟩ := spec_ok_exists (down_le 0#u8 sts hs)
    simp only [hv1, Std.bind_ok]
    obtain ⟨⟨m1, rs1⟩, hat1, l1, b1⟩ := spec_ok_exists
      (ih a (by omega) envs v1 (I) (by omega) vc1 (by omega))
    dsimp only at l1 b1
    simp only [hat1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists (ext_has_attr_outs_le nm rest envs sts hs (by omega) he rs1 (by omega) b1)
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_of_le rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | Set xs =>
    have hN : xsz (types.Expr.Set xs) = xsum xs.val + 1 := by simp [xsz, xvsz_eq]
    rw [hN] at hn hI ⊢
    obtain ⟨⟨ms, cols⟩, hat, hc⟩ := spec_ok_exists
      (atype_all_list_le xs envs sts he hs (fun y hy => by have := xsum_lt hy; omega)
        (fun y hy => ih y (by have := xsum_lt hy; omega)))
    dsimp only at hc
    simp only [hat, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rss, hrss, hl, hb⟩ := spec_ok_exists (list_rss_le sts cols _ hc)
    simp only [hrss, Std.bind_ok]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists
      (set_outs_le (N := xsum xs.val + 1) (by omega) rss
        (hb.mono (by have := xsz_sum_le xs.val; omega)))
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_of_le rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩
  | Call f xs =>
    have hN : xsz (types.Expr.Call f xs) = xsum xs.val + 1 := by simp [xsz, xvsz_eq]
    rw [hN] at hn hI ⊢
    obtain ⟨⟨ms, cols⟩, hat, hc⟩ := spec_ok_exists
      (atype_all_list_le xs envs sts he hs (fun y hy => by have := xsum_lt hy; omega)
        (fun y hy => ih y (by have := xsum_lt hy; omega)))
    dsimp only at hc
    simp only [hat, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rss, hrss, hl, hb⟩ := spec_ok_exists (list_rss_le sts cols _ hc)
    simp only [hrss, Std.bind_ok]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists
      (call_outs_le (N := xsum xs.val + 1) f sts rss hl
        (hb.mono (by have := xsz_sum_le xs.val; omega)) (by omega))
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_of_le rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨hrl, hrb⟩
  | Record axs =>
    have hN : xsz (types.Expr.Record axs) = xasum axs.val + 1 := by simp [xsz, xavsz_eq]
    rw [hN] at hn hI ⊢
    obtain ⟨⟨ms, cols⟩, hat, hc⟩ := spec_ok_exists
      (atype_all_rec_le axs envs sts he hs (fun a y hy => by have := xasum_lt hy; omega)
        (fun a y hy => ih y (by have := xasum_lt hy; omega)))
    dsimp only at hc
    simp only [hat, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨rss, hrss, hl, hb⟩ := spec_ok_exists
      (rec_rss_le sts axs cols _ (by simp) hc)
    simp only [hrss, Std.bind_ok]
    obtain ⟨rs, hrs, hrl, hrb⟩ := spec_ok_exists
      (record_outs_le (N := xasum axs.val + 1) rss
        (hb.mono (by have := xasz_sum_le axs.val; omega)) (by omega))
    obtain ⟨an, han, -⟩ := spec_ok_exists (anns_of_le rs)
    simp only [hrs, han, Std.bind_ok, WP.spec_ok]
    exact ⟨by omega, hrb⟩

/-- `atype_all x` returns `ok` for any expression whose size plus the capabilities of the inputs
fits in a `Vec`, with one result per environment and every list of every result of length at
most `xsz x`. -/
@[step] theorem atype_all_spec (x : types.Expr) (envs : alloc.vec.Vec types.Env)
    (sts : alloc.vec.Vec types.In) (I : Nat) (he : envs.val.length = sts.val.length)
    (hs : AllInCap I sts.val) (h : I + xsz x ≤ Usize.max) :
    walk.atype_all x envs sts ⦃ r =>
      r.2.val.length = sts.val.length ∧ AllOutLe (xsz x) r.2.val ⦄ :=
  atype_all_total_n (xsz x + 1) x (by omega) envs sts I he hs h

end CedarcProofs
