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
import CedarcProofs.Complete.Defs
import CedarcProofs.Total.ArtifactH
import CedarcProofs.Total.Clone
import CedarcProofs.Total.WellFormed

/-!
# Totality of `restrict.rs` and `schedule.rs`

`restrict` (a merged typing restricted to some of its environments), `clone_mexpr` and
`schedule` return on every argument: each loop of `restrict.rs` pushes at most one value per
element of its argument, so no vector grows past the length of a vector that exists.
-/

open Aeneas Aeneas.Std Result
open cedarc_kernel

namespace CedarcProofs

theorem wc_len_le {α β : Type} (a : alloc.vec.Vec α) :
    (alloc.vec.Vec.with_capacity β a.len).val.length + a.val.length ≤ Usize.max := by
  have := vec_len_le a; simp [alloc.vec.Vec.with_capacity]

theorem new_len_le {α β : Type} (a : alloc.vec.Vec α) :
    (alloc.vec.Vec.new β).val.length + a.val.length ≤ Usize.max := by
  have := vec_len_le a; simp

/-- Returns a result for every annotation: `clone_ann` copies a reference-counted pointer. -/
theorem clone_ann_total (a : types.Ann) : restrict.clone_ann a = ok a := by
  unfold restrict.clone_ann
  cases a <;> simp only [rc_clone_bind]

theorem clone_anns_total (a : alloc.vec.Vec types.Ann) : ∃ r, restrict.clone_anns a = ok r := by
  unfold restrict.clone_anns
  exact map_push_loop_total a restrict.clone_ann (fun j _ => ⟨_, clone_ann_total _⟩)
    (restrict.clone_anns_loop a) (fun out i => by rw [restrict.clone_anns_loop.eq_1]) _
    (wc_len_le a)

theorem pick_loop_total (keep : alloc.vec.Vec Bool) (l : alloc.vec.Vec types.Ann)
    (out : alloc.vec.Vec types.Ann) (i : Usize) (ho : out.val.length ≤ i.val) :
    ∃ r, restrict.pick_loop keep l out i = ok r := by
  have hl := vec_len_le l
  induction hm : l.val.length - i.val generalizing out i with
  | zero =>
    rw [restrict.pick_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len l := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte]
    split <;> exact ⟨_, rfl⟩
  | succ k ih =>
    rw [restrict.pick_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len l := by rw [usize_lt_len]; omega
    have hlt' : i.val < l.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    split
    · rename_i hk
      have hk' : i.val < keep.val.length := by rw [usize_lt_len] at hk; exact hk
      rw [index_ok _ _ hk', Std.bind_ok]
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      split
      · rw [index_ok _ _ hlt', Std.bind_ok, clone_ann_total, Std.bind_ok]
        obtain ⟨o1, ho1, eo1⟩ := push_ok out l.val[i.val] (by omega)
        rw [ho1, Std.bind_ok, hi1, Std.bind_ok]
        exact ih o1 i1 (by rw [eo1, ei1]; simp; omega) (by omega)
      · rw [Std.bind_ok, hi1, Std.bind_ok]
        exact ih out i1 (by omega) (by omega)
    · exact ⟨_, rfl⟩

theorem pick_total (keep : alloc.vec.Vec Bool) (l : alloc.vec.Vec types.Ann) :
    ∃ r, restrict.pick keep l = ok r := by
  unfold restrict.pick
  exact pick_loop_total _ _ _ _ (by simp [alloc.vec.Vec.with_capacity])

theorem clone_mexpr_total_n : ∀ (n : Nat) (m : types.MTypedExpr), msz m < n →
    ∃ r, restrict.clone_mexpr m = ok r
  | 0, _, h => by omega
  | n + 1, m, hn => by
    rw [restrict.clone_mexpr.eq_def]
    have hA := clone_anns_total
    cases m with
    | Lit p a =>
      obtain ⟨w, hw⟩ := hA a
      simp only [clone_prim_total, hw, Std.bind_ok]; exact ⟨_, rfl⟩
    | Var v a =>
      obtain ⟨w, hw⟩ := hA a
      simp only [clone_var_total, hw, Std.bind_ok]; exact ⟨_, rfl⟩
    | Ite x y z a =>
      simp only [msz] at hn
      obtain ⟨w, hw⟩ := hA a
      obtain ⟨e, he⟩ := clone_mexpr_total_n n x (by omega)
      obtain ⟨e1, he1⟩ := clone_mexpr_total_n n y (by omega)
      obtain ⟨e2, he2⟩ := clone_mexpr_total_n n z (by omega)
      simp only [he, he1, he2, hw, Std.bind_ok]; exact ⟨_, rfl⟩
    | And x y a | Or x y a =>
      simp only [msz] at hn
      obtain ⟨w, hw⟩ := hA a
      obtain ⟨e, he⟩ := clone_mexpr_total_n n x (by omega)
      obtain ⟨e1, he1⟩ := clone_mexpr_total_n n y (by omega)
      simp only [he, he1, hw, Std.bind_ok]; exact ⟨_, rfl⟩
    | UnaryApp o x a =>
      simp only [msz] at hn
      obtain ⟨w, hw⟩ := hA a
      obtain ⟨e, he⟩ := clone_mexpr_total_n n x (by omega)
      simp only [clone_unary_op_total, he, hw, Std.bind_ok]; exact ⟨_, rfl⟩
    | BinaryApp o x y a =>
      simp only [msz] at hn
      obtain ⟨w, hw⟩ := hA a
      obtain ⟨e, he⟩ := clone_mexpr_total_n n x (by omega)
      obtain ⟨e1, he1⟩ := clone_mexpr_total_n n y (by omega)
      simp only [clone_binary_op_total, he, he1, hw, Std.bind_ok]; exact ⟨_, rfl⟩
    | GetAttr x s a | HasAttr x s a =>
      simp only [msz] at hn
      obtain ⟨w, hw⟩ := hA a
      obtain ⟨e, he⟩ := clone_mexpr_total_n n x (by omega)
      simp only [clone_bytes_total, he, hw, Std.bind_ok]; exact ⟨_, rfl⟩
    | ExtHasAttr x s l a =>
      simp only [msz] at hn
      obtain ⟨w, hw⟩ := hA a
      obtain ⟨e, he⟩ := clone_mexpr_total_n n x (by omega)
      simp only [clone_bytes_total, clone_path_total, he, hw, Std.bind_ok]; exact ⟨_, rfl⟩
    | Set xs a | Call _ xs a =>
      simp only [msz] at hn
      obtain ⟨w, hw⟩ := hA a
      dsimp only
      rw [restrict.clone_mexprs.eq_1]
      obtain ⟨v, hv⟩ := map_push_loop_total xs restrict.clone_mexpr
        (fun j hj => clone_mexpr_total_n n _ (by have := mvsz_get xs j hj; omega))
        (restrict.clone_mexprs_loop xs) (fun out i => by rw [restrict.clone_mexprs_loop.eq_1]) _
        (wc_len_le xs)
      first
        | (rw [hv]; simp only [hw, Std.bind_ok]; exact ⟨_, rfl⟩)
        | (simp only [clone_ext_fun_total, Std.bind_ok]; rw [hv]; simp only [hw, Std.bind_ok]
           exact ⟨_, rfl⟩)
    | Record axs a =>
      simp only [msz] at hn
      obtain ⟨w, hw⟩ := hA a
      dsimp only
      rw [restrict.clone_mexpr_rec.eq_1]
      obtain ⟨v, hv⟩ := map_push_loop_total axs
        (fun p => do
          let v1 ← clone.clone_bytes p.1
          let e1 ← restrict.clone_mexpr p.2
          ok (v1, e1))
        (fun j hj => by
          obtain ⟨e, he⟩ := clone_mexpr_total_n n axs.val[j].2 (by have := mavsz_get axs j hj; omega)
          simp only [clone_bytes_total, he, Std.bind_ok]; exact ⟨_, rfl⟩)
        (restrict.clone_mexpr_rec_loop axs)
        (fun out i => by
          rw [restrict.clone_mexpr_rec_loop.eq_1]
          split
          · congr 1; funext p; obtain ⟨_, _⟩ := p; simp
          · rfl) _ (new_len_le axs)
      rw [hv]; simp only [hw, Std.bind_ok]; exact ⟨_, rfl⟩

theorem clone_mexpr_total (m : types.MTypedExpr) : ∃ r, restrict.clone_mexpr m = ok r :=
  clone_mexpr_total_n (msz m + 1) m (by omega)

theorem restrict_total_n (keep : alloc.vec.Vec Bool) : ∀ (n : Nat) (m : types.MTypedExpr),
    msz m < n → ∃ r, restrict.restrict keep m = ok r
  | 0, _, h => by omega
  | n + 1, m, hn => by
    rw [restrict.restrict.eq_def]
    have hA := pick_total keep
    cases m with
    | Lit p a =>
      obtain ⟨w, hw⟩ := hA a
      simp only [clone_prim_total, hw, Std.bind_ok]; exact ⟨_, rfl⟩
    | Var v a =>
      obtain ⟨w, hw⟩ := hA a
      simp only [clone_var_total, hw, Std.bind_ok]; exact ⟨_, rfl⟩
    | Ite x y z a =>
      simp only [msz] at hn
      obtain ⟨w, hw⟩ := hA a
      obtain ⟨e, he⟩ := restrict_total_n keep n x (by omega)
      obtain ⟨e1, he1⟩ := restrict_total_n keep n y (by omega)
      obtain ⟨e2, he2⟩ := restrict_total_n keep n z (by omega)
      simp only [he, he1, he2, hw, Std.bind_ok]; exact ⟨_, rfl⟩
    | And x y a | Or x y a =>
      simp only [msz] at hn
      obtain ⟨w, hw⟩ := hA a
      obtain ⟨e, he⟩ := restrict_total_n keep n x (by omega)
      obtain ⟨e1, he1⟩ := restrict_total_n keep n y (by omega)
      simp only [he, he1, hw, Std.bind_ok]; exact ⟨_, rfl⟩
    | UnaryApp o x a =>
      simp only [msz] at hn
      obtain ⟨w, hw⟩ := hA a
      obtain ⟨e, he⟩ := restrict_total_n keep n x (by omega)
      simp only [clone_unary_op_total, he, hw, Std.bind_ok]; exact ⟨_, rfl⟩
    | BinaryApp o x y a =>
      simp only [msz] at hn
      obtain ⟨w, hw⟩ := hA a
      obtain ⟨e, he⟩ := restrict_total_n keep n x (by omega)
      obtain ⟨e1, he1⟩ := restrict_total_n keep n y (by omega)
      simp only [clone_binary_op_total, he, he1, hw, Std.bind_ok]; exact ⟨_, rfl⟩
    | GetAttr x s a | HasAttr x s a =>
      simp only [msz] at hn
      obtain ⟨w, hw⟩ := hA a
      obtain ⟨e, he⟩ := restrict_total_n keep n x (by omega)
      simp only [clone_bytes_total, he, hw, Std.bind_ok]; exact ⟨_, rfl⟩
    | ExtHasAttr x s l a =>
      simp only [msz] at hn
      obtain ⟨w, hw⟩ := hA a
      obtain ⟨e, he⟩ := restrict_total_n keep n x (by omega)
      simp only [clone_bytes_total, clone_path_total, he, hw, Std.bind_ok]; exact ⟨_, rfl⟩
    | Set xs a | Call _ xs a =>
      simp only [msz] at hn
      obtain ⟨w, hw⟩ := hA a
      dsimp only
      rw [restrict.restrict_list.eq_1]
      obtain ⟨v, hv⟩ := map_push_loop_total xs (restrict.restrict keep)
        (fun j hj => restrict_total_n keep n _ (by have := mvsz_get xs j hj; omega))
        (restrict.restrict_list_loop keep xs)
        (fun out i => by rw [restrict.restrict_list_loop.eq_1]) _ (new_len_le xs)
      first
        | (rw [hv]; simp only [hw, Std.bind_ok]; exact ⟨_, rfl⟩)
        | (simp only [clone_ext_fun_total, Std.bind_ok]; rw [hv]; simp only [hw, Std.bind_ok]
           exact ⟨_, rfl⟩)
    | Record axs a =>
      simp only [msz] at hn
      obtain ⟨w, hw⟩ := hA a
      dsimp only
      rw [restrict.restrict_rec.eq_1]
      obtain ⟨v, hv⟩ := map_push_loop_total axs
        (fun p => do
          let v1 ← clone.clone_bytes p.1
          let e1 ← restrict.restrict keep p.2
          ok (v1, e1))
        (fun j hj => by
          obtain ⟨e, he⟩ := restrict_total_n keep n axs.val[j].2
            (by have := mavsz_get axs j hj; omega)
          simp only [clone_bytes_total, he, Std.bind_ok]; exact ⟨_, rfl⟩)
        (restrict.restrict_rec_loop keep axs)
        (fun out i => by
          rw [restrict.restrict_rec_loop.eq_1]
          split
          · congr 1; funext p; obtain ⟨_, _⟩ := p; simp
          · rfl) _ (new_len_le axs)
      rw [hv]; simp only [hw, Std.bind_ok]; exact ⟨_, rfl⟩

theorem restrict_total (keep : alloc.vec.Vec Bool) (m : types.MTypedExpr) :
    ∃ r, restrict.restrict keep m = ok r :=
  restrict_total_n keep (msz m + 1) m (by omega)

theorem schedule_total (t : tree.Tree) : schedule.schedule t = ok t := by
  unfold schedule.schedule schedule.map_leaves; rfl

/-- `restrict.restrict`, `restrict.clone_mexpr` and `schedule.schedule` return on every
    argument. -/
theorem dec_total : DecTotal :=
  ⟨restrict_total, clone_mexpr_total, fun t => ⟨t, schedule_total t⟩⟩

end CedarcProofs
