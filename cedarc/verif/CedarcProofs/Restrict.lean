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

import CedarcProofs.CompilerBasic

/-!
# A merged typing restricted to some of its environments

Refinement of `kernel/src/restrict.rs` against `Merged.pick`, `Merged.restrict`,
`Merged.restrictList` and `Merged.restrictRec` (`MergedTyping.lean:531-563`), and the clones of
`Ann` and `MTypedExpr` (identities). The positions to keep are the same list on both sides
(`keep.val = K`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open cedarc_kernel.restrict

namespace CedarcProofs

open Cedarc

/-! ### The clones -/

theorem clone_ann_ok (a : cedarc_kernel.types.Ann) (r) (h : clone_ann a = ok r) : r = a := by
  unfold clone_ann at h
  cases a with
  | Dead => simpa using h.symm
  | Error => simpa using h.symm
  | Typed s =>
    simp only [rc_clone_bind, Result.ok.injEq] at h; exact h.symm

theorem clone_anns_ok (a : alloc.vec.Vec cedarc_kernel.types.Ann) (r) (h : clone_anns a = ok r) :
    r = a :=
  clone_loop a clone_ann (fun _ _ y h => clone_ann_ok _ y h) (clone_anns_loop a)
    (fun out i => by rw [clone_anns_loop.eq_1]) r h

theorem clone_mexpr_ok_n : ∀ (n : Nat) (m : cedarc_kernel.types.MTypedExpr), msz m < n →
    ∀ r, clone_mexpr m = ok r → r = m
  | 0, _, h, _, _ => by omega
  | n + 1, m, hn, r, h => by
    rw [clone_mexpr.eq_def] at h
    cases m with
    | Lit p a =>
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨w, hw, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_prim_ok _ _ hv, clone_anns_ok _ _ hw]
    | Var v a =>
      obtain ⟨v1, hv, h1⟩ := bind_eq_ok h
      obtain ⟨w, hw, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_var_ok _ _ hv, clone_anns_ok _ _ hw]
    | Ite x y z a =>
      simp only [msz] at hn
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
      obtain ⟨e2, he2, h3⟩ := bind_eq_ok h2
      obtain ⟨w, hw, h4⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq] at h4; subst h4
      rw [clone_mexpr_ok_n n x (by omega) _ he, clone_mexpr_ok_n n y (by omega) _ he1,
        clone_mexpr_ok_n n z (by omega) _ he2, clone_anns_ok _ _ hw]
    | And x y a =>
      simp only [msz] at hn
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
      obtain ⟨w, hw, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      rw [clone_mexpr_ok_n n x (by omega) _ he, clone_mexpr_ok_n n y (by omega) _ he1,
        clone_anns_ok _ _ hw]
    | Or x y a =>
      simp only [msz] at hn
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
      obtain ⟨w, hw, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      rw [clone_mexpr_ok_n n x (by omega) _ he, clone_mexpr_ok_n n y (by omega) _ he1,
        clone_anns_ok _ _ hw]
    | UnaryApp o x a =>
      simp only [msz] at hn
      obtain ⟨o1, ho, h1⟩ := bind_eq_ok h
      obtain ⟨e, he, h2⟩ := bind_eq_ok h1
      obtain ⟨w, hw, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      rw [clone_unary_op_ok _ _ ho, clone_mexpr_ok_n n x (by omega) _ he, clone_anns_ok _ _ hw]
    | BinaryApp o x y a =>
      simp only [msz] at hn
      obtain ⟨o1, ho, h1⟩ := bind_eq_ok h
      obtain ⟨e, he, h2⟩ := bind_eq_ok h1
      obtain ⟨e1, he1, h3⟩ := bind_eq_ok h2
      obtain ⟨w, hw, h4⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq] at h4; subst h4
      rw [clone_binary_op_ok _ _ ho, clone_mexpr_ok_n n x (by omega) _ he,
        clone_mexpr_ok_n n y (by omega) _ he1, clone_anns_ok _ _ hw]
    | GetAttr x s a =>
      simp only [msz] at hn
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      obtain ⟨w, hw, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      rw [clone_mexpr_ok_n n x (by omega) _ he, clone_bytes_ok _ _ hv, clone_anns_ok _ _ hw]
    | HasAttr x s a =>
      simp only [msz] at hn
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      obtain ⟨w, hw, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      rw [clone_mexpr_ok_n n x (by omega) _ he, clone_bytes_ok _ _ hv, clone_anns_ok _ _ hw]
    | ExtHasAttr x s l a =>
      simp only [msz] at hn
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
      obtain ⟨w, hw, h4⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq] at h4; subst h4
      rw [clone_mexpr_ok_n n x (by omega) _ he, clone_bytes_ok _ _ hv, clone_path_ok _ _ hv1,
        clone_anns_ok _ _ hw]
    | Set xs a =>
      simp only [msz] at hn
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨w, hw, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_mexprs.eq_1] at hv
      rw [clone_anns_ok _ _ hw, clone_loop xs clone_mexpr
        (fun j hj y hy => clone_mexpr_ok_n n _ (by have := mvsz_get xs j hj; omega) _ hy)
        (clone_mexprs_loop xs) (fun out i => by rw [clone_mexprs_loop.eq_1]) v hv]
    | Call f xs a =>
      simp only [msz] at hn
      obtain ⟨f1, hf, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      obtain ⟨w, hw, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      rw [clone_mexprs.eq_1] at hv
      rw [clone_ext_fun_ok _ _ hf, clone_anns_ok _ _ hw, clone_loop xs clone_mexpr
        (fun j hj y hy => clone_mexpr_ok_n n _ (by have := mvsz_get xs j hj; omega) _ hy)
        (clone_mexprs_loop xs) (fun out i => by rw [clone_mexprs_loop.eq_1]) v hv]
    | Record axs a =>
      simp only [msz] at hn
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨w, hw, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_mexpr_rec.eq_1] at hv
      rw [clone_anns_ok _ _ hw, clone_loop axs
        (fun p => do
          let v1 ← cedarc_kernel.clone.clone_bytes p.1
          let e1 ← clone_mexpr p.2
          ok (v1, e1))
        (fun j hj y hy => by
          obtain ⟨v, hv, h1⟩ := bind_eq_ok hy
          obtain ⟨e, he, h2⟩ := bind_eq_ok h1
          simp only [Result.ok.injEq] at h2; subst h2
          have := mavsz_get axs j hj
          rw [clone_bytes_ok _ _ hv, clone_mexpr_ok_n n _ (by omega) _ he])
        (clone_mexpr_rec_loop axs)
        (fun out i => by
          rw [clone_mexpr_rec_loop.eq_1]
          split
          · congr 1; funext p; obtain ⟨_, _⟩ := p; simp
          · rfl) v hv]

theorem clone_mexpr_ok (m : cedarc_kernel.types.MTypedExpr) (r) (h : clone_mexpr m = ok r) : r = m :=
  clone_mexpr_ok_n (msz m + 1) m (by omega) r h

theorem clone_mexprs_ok (xs v : alloc.vec.Vec cedarc_kernel.types.MTypedExpr) (h : clone_mexprs xs = ok v) :
    v = xs := by
  rw [clone_mexprs.eq_1] at h
  exact clone_loop xs clone_mexpr (fun j hj y hy => clone_mexpr_ok _ _ hy) (clone_mexprs_loop xs)
    (fun out i => by rw [clone_mexprs_loop.eq_1]) v h

/-! ### `pick` -/

theorem pick_nil_left {α : Type} (l : List α) : Merged.pick [] l = [] := by
  simp [Merged.pick]

theorem pick_nil_right {α : Type} (K : List Bool) : Merged.pick K ([] : List α) = [] := by
  simp [Merged.pick]

theorem pick_cons {α : Type} (b : Bool) (K : List Bool) (a : α) (l : List α) :
    Merged.pick (b :: K) (a :: l) = if b then a :: Merged.pick K l else Merged.pick K l := by
  cases b <;> simp [Merged.pick]

theorem pick_loop_rel (keep : alloc.vec.Vec Bool) (l : alloc.vec.Vec cedarc_kernel.types.Ann)
    (L : List Merged.Ann) (hl : List.Forall₂ RAnn l.val L) :
    ∀ out i r, pick_loop keep l out i = ok r →
      ∃ ys, r.val = out.val ++ ys ∧
        List.Forall₂ RAnn ys (Merged.pick (keep.val.drop i.val) (L.drop i.val)) := by
  intro out i r h
  have hlen := hl.length_eq
  induction hm : keep.val.length - i.val generalizing out i with
  | zero =>
    rw [pick_loop.eq_1] at h
    have : ¬ (i < alloc.vec.Vec.len keep) := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte] at h
    simp only [Result.ok.injEq] at h; subst h
    refine ⟨[], by simp, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega), pick_nil_left]; exact List.Forall₂.nil
  | succ k ih =>
    rw [pick_loop.eq_1] at h
    have hk : i < alloc.vec.Vec.len keep := by rw [usize_lt_len]; omega
    simp only [hk, ↓reduceIte] at h
    split at h
    · rename_i hli
      rw [usize_lt_len] at hli
      obtain ⟨b, hb, h1⟩ := bind_eq_ok h
      obtain ⟨hb1, rfl⟩ := index_eq_ok hb
      obtain ⟨out1, ho, h2⟩ := bind_eq_ok h1
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      have hi1' := add1_eq_ok hi1
      obtain ⟨ys, hr, hf⟩ := ih out1 i1 h3 (by omega)
      rw [List.drop_eq_getElem_cons hb1, List.drop_eq_getElem_cons (show i.val < L.length by omega),
        pick_cons]
      rw [hi1'] at hf
      split at ho
      · rename_i hbt
        obtain ⟨a, ha, h4⟩ := bind_eq_ok ho
        obtain ⟨_, rfl⟩ := index_eq_ok ha
        obtain ⟨a1, ha1, h5⟩ := bind_eq_ok h4
        have h5' := push_eq_ok h5
        rw [clone_ann_ok _ _ ha1] at h5'
        refine ⟨l.val[i.val] :: ys, by simp [hr, h5'], ?_⟩
        simp only [hbt, ↓reduceIte]
        exact List.Forall₂.cons ((List.forall₂_iff_get.mp hl).2 _ _ _) hf
      · rename_i hbt
        simp only [Result.ok.injEq] at ho; subst ho
        refine ⟨ys, hr, ?_⟩
        simp only [hbt]; exact hf
    · rename_i hli
      rw [usize_lt_len] at hli
      simp only [Result.ok.injEq] at h; subst h
      refine ⟨[], by simp, ?_⟩
      rw [List.drop_eq_nil_of_le (show L.length ≤ i.val by omega), pick_nil_right]; exact List.Forall₂.nil

theorem pick_rel {keep : alloc.vec.Vec Bool} {l : alloc.vec.Vec cedarc_kernel.types.Ann}
    {L : List Merged.Ann} (hl : RAnns l L) {r} (h : pick keep l = ok r) :
    RAnns r (Merged.pick keep.val L) := by
  unfold pick at h
  simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at h
  obtain ⟨ys, hr, hf⟩ := pick_loop_rel keep l L hl _ _ r h
  unfold RAnns; rw [hr]; simpa using hf

/-! ### `restrict` -/

theorem restrictList_eq (K : List Bool) :
    ∀ (l : List Merged.MTypedExpr), Merged.restrictList K l = l.map (Merged.restrict K)
  | [] => rfl
  | x :: xs => by simp [Merged.restrictList, restrictList_eq K xs]

theorem restrictRec_eq (K : List Bool) : ∀ (l : List (Attr × Merged.MTypedExpr)),
    Merged.restrictRec K l = l.map (fun p => (p.1, Merged.restrict K p.2))
  | [] => rfl
  | (a, x) :: xs => by simp [Merged.restrictRec, restrictRec_eq K xs]

theorem restrict_rel_n (keep : alloc.vec.Vec Bool) : ∀ (n : Nat) (m : cedarc_kernel.types.MTypedExpr),
    msz m < n → ∀ {m' : Merged.MTypedExpr}, RMExpr m m' → ∀ {r}, restrict keep m = ok r →
      RMExpr r (Merged.restrict keep.val m')
  | 0, _, h, _, _, _, _ => by omega
  | n + 1, m, hn, m', hm, r, h => by
    rw [restrict.eq_def] at h
    have hlist : ∀ (xs : alloc.vec.Vec cedarc_kernel.types.MTypedExpr) (xs' : List Merged.MTypedExpr),
        mvsz xs < n + 1 → RMExprs xs.val xs' → ∀ {v}, restrict_list keep xs = ok v →
        RMExprs v.val (Merged.restrictList keep.val xs') := by
      intro xs xs' hs hx v hv
      rw [RMExprs_iff] at hx
      rw [RMExprs_iff, restrictList_eq]
      rw [restrict_list.eq_1] at hv
      exact map_vec_rel xs xs' hx.length_eq (restrict keep) RMExpr (Merged.restrict keep.val)
        (fun j hj hj' y hy => restrict_rel_n keep n _ (by have := mvsz_get xs j hj; omega)
          (by have := hx.get hj hj'; simpa using this) hy)
        (restrict_list_loop keep xs) (fun out i => by rw [restrict_list_loop.eq_1]) v hv
    cases m with
    | Lit p a =>
      cases m' <;> simp only [RMExpr] at hm
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨w, hw, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      simp only [Merged.restrict, RMExpr]; rw [clone_prim_ok _ _ hv]
      exact ⟨hm.1, pick_rel hm.2 hw⟩
    | Var v a =>
      cases m' <;> simp only [RMExpr] at hm
      obtain ⟨v1, hv, h1⟩ := bind_eq_ok h
      obtain ⟨w, hw, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      simp only [Merged.restrict, RMExpr]; rw [clone_var_ok _ _ hv]
      exact ⟨hm.1, pick_rel hm.2 hw⟩
    | Ite x y z a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
      obtain ⟨e2, he2, h3⟩ := bind_eq_ok h2
      obtain ⟨w, hw, h4⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq] at h4; subst h4
      simp only [Merged.restrict, RMExpr]
      exact ⟨restrict_rel_n keep n x (by omega) hm.1 he, restrict_rel_n keep n y (by omega) hm.2.1 he1,
        restrict_rel_n keep n z (by omega) hm.2.2.1 he2, pick_rel hm.2.2.2 hw⟩
    | And x y a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
      obtain ⟨w, hw, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      simp only [Merged.restrict, RMExpr]
      exact ⟨restrict_rel_n keep n x (by omega) hm.1 he, restrict_rel_n keep n y (by omega) hm.2.1 he1,
        pick_rel hm.2.2 hw⟩
    | Or x y a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
      obtain ⟨w, hw, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      simp only [Merged.restrict, RMExpr]
      exact ⟨restrict_rel_n keep n x (by omega) hm.1 he, restrict_rel_n keep n y (by omega) hm.2.1 he1,
        pick_rel hm.2.2 hw⟩
    | UnaryApp o x a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      obtain ⟨o1, ho, h1⟩ := bind_eq_ok h
      obtain ⟨e, he, h2⟩ := bind_eq_ok h1
      obtain ⟨w, hw, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      simp only [Merged.restrict, RMExpr]; rw [clone_unary_op_ok _ _ ho]
      exact ⟨hm.1, restrict_rel_n keep n x (by omega) hm.2.1 he, pick_rel hm.2.2 hw⟩
    | BinaryApp o x y a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      obtain ⟨o1, ho, h1⟩ := bind_eq_ok h
      obtain ⟨e, he, h2⟩ := bind_eq_ok h1
      obtain ⟨e1, he1, h3⟩ := bind_eq_ok h2
      obtain ⟨w, hw, h4⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq] at h4; subst h4
      simp only [Merged.restrict, RMExpr]; rw [clone_binary_op_ok _ _ ho]
      exact ⟨hm.1, restrict_rel_n keep n x (by omega) hm.2.1 he,
        restrict_rel_n keep n y (by omega) hm.2.2.1 he1, pick_rel hm.2.2.2 hw⟩
    | GetAttr x s a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      obtain ⟨w, hw, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      simp only [Merged.restrict, RMExpr]; rw [clone_bytes_ok _ _ hv]
      exact ⟨restrict_rel_n keep n x (by omega) hm.1 he, hm.2.1, pick_rel hm.2.2 hw⟩
    | HasAttr x s a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      obtain ⟨w, hw, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      simp only [Merged.restrict, RMExpr]; rw [clone_bytes_ok _ _ hv]
      exact ⟨restrict_rel_n keep n x (by omega) hm.1 he, hm.2.1, pick_rel hm.2.2 hw⟩
    | ExtHasAttr x s l a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
      obtain ⟨w, hw, h4⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq] at h4; subst h4
      simp only [Merged.restrict, RMExpr]; rw [clone_bytes_ok _ _ hv, clone_path_ok _ _ hv1]
      exact ⟨restrict_rel_n keep n x (by omega) hm.1 he, hm.2.1, hm.2.2.1, pick_rel hm.2.2.2 hw⟩
    | Set xs a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨w, hw, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      simp only [Merged.restrict, RMExpr]
      exact ⟨hlist xs _ (by omega) hm.1 hv, pick_rel hm.2 hw⟩
    | Call f xs a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      obtain ⟨f1, hf, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      obtain ⟨w, hw, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      simp only [Merged.restrict, RMExpr]; rw [clone_ext_fun_ok _ _ hf]
      exact ⟨hm.1, hlist xs _ (by omega) hm.2.1 hv, pick_rel hm.2.2 hw⟩
    | Record axs a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      rename_i axs' a'
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨w, hw, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      have hx := (RAttrMExprs_iff _ _).mp hm.1
      simp only [Merged.restrict, RMExpr]
      refine ⟨?_, pick_rel hm.2 hw⟩
      rw [RAttrMExprs_iff, restrictRec_eq]
      rw [restrict_rec.eq_1] at hv
      exact map_vec_rel axs axs' hx.length_eq
        (fun p => do
          let v1 ← cedarc_kernel.clone.clone_bytes p.1
          let e1 ← restrict keep p.2
          ok (v1, e1)) RAttrMExpr (fun p => (p.1, Merged.restrict keep.val p.2))
        (fun j hj hj' y hy => by
          obtain ⟨w, hw, h1⟩ := bind_eq_ok hy
          obtain ⟨e, he, h2⟩ := bind_eq_ok h1
          simp only [Result.ok.injEq] at h2; subst h2
          have hs := mavsz_get axs j hj
          have ec := hx.get hj hj'
          simp only [List.get_eq_getElem] at ec
          rw [clone_bytes_ok _ _ hw]
          exact ⟨ec.1, restrict_rel_n keep n _ (by omega) ec.2 he⟩)
        (restrict_rec_loop keep axs)
        (fun out i => by
          rw [restrict_rec_loop.eq_1]
          split
          · congr 1; funext p; obtain ⟨_, _⟩ := p; simp
          · rfl) v hv

/-- `restrict` refines `Merged.restrict`: on related typings, if the Rust returns, its result is
    related to `Merged.restrict keep m'`. -/
theorem restrict_rel {keep : alloc.vec.Vec Bool} {m : cedarc_kernel.types.MTypedExpr}
    {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r} (h : restrict keep m = ok r) :
    RMExpr r (Merged.restrict keep.val m') :=
  restrict_rel_n keep (msz m + 1) m (by omega) hm h

end CedarcProofs
