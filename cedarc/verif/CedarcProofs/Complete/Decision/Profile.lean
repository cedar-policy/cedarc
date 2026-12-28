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
import CedarcProofs.Complete.Decision.Loops

/-!
# Completeness of the profiles and the conjuncts of `decision_path.rs`

`profile_into m acc` pushes one profile per node of `m` onto `acc`, and `mflat_into` one typing
per conjunct. Each succeeds when the list it builds fits in a `Vec`: the length of `acc` plus the
length of the Lean `profile m'` (or `mflat m'`) is at most `Usize.max`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.DecisionPath

namespace CedarcProofs.Dec
open CedarcProofs

/-- A loop that threads `acc` through `g` over the elements of `xs` from `i` succeeds when each
    call of `g` succeeds where its result fits, and the whole result fits. -/
theorem thread_vec_complete {A T U B : Type} (xs : alloc.vec.Vec T) (L : List U)
    (R : T → U → Prop) (hx : List.Forall₂ R xs.val L) (sel : T → A) (F : U → List B)
    (g : A → alloc.vec.Vec B → Aeneas.Std.Result (alloc.vec.Vec B))
    (hg : ∀ j (hj : j < xs.val.length) (hj' : j < L.length) (acc : alloc.vec.Vec B),
      acc.val.length + (F L[j]).length ≤ Usize.max →
      ∃ r, g (sel xs.val[j]) acc = ok r ∧ r.val = acc.val ++ F L[j])
    (Lp : alloc.vec.Vec B → Usize → Aeneas.Std.Result (alloc.vec.Vec B))
    (hL : ∀ acc i, Lp acc i = if i < alloc.vec.Vec.len xs then (do
        let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) xs i
        let acc1 ← g (sel a) acc
        let i2 ← i + 1#usize
        Lp acc1 i2) else ok acc) :
    ∀ (acc : alloc.vec.Vec B) (i : Usize),
      acc.val.length + ((L.drop i.val).flatMap F).length ≤ Usize.max → ∃ r, Lp acc i = ok r := by
  have hl := hx.length_eq
  have hxl := vec_len_le xs
  intro acc i hb
  induction hm : xs.val.length - i.val generalizing acc i with
  | zero =>
    rw [hL]
    have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    rw [ite_eq_right this]; exact ⟨_, rfl⟩
  | succ k ih =>
    rw [hL]
    have hlt : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    rw [ite_eq_left hlt]
    have hlt' : i.val < xs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    rw [index_ok _ _ hlt', Std.bind_ok]
    have e : (L.drop i.val).flatMap F = F L[i.val] ++ (L.drop (i.val + 1)).flatMap F := by
      rw [List.drop_eq_getElem_cons (by omega), List.flatMap_cons]
    rw [e, List.length_append] at hb
    obtain ⟨r, hr, er⟩ := hg i.val hlt' (by omega) acc (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rw [hr, Std.bind_ok, hi1, Std.bind_ok]
    exact ih r i1 (by rw [er, ei1, List.length_append]; omega) (by omega)

theorem profile_into_complete_n : ∀ (n : Nat) (m : cedarc_kernel.types.MTypedExpr), msz m < n →
    ∀ {m' : Merged.MTypedExpr}, RMExpr m m' → ∀ (acc : alloc.vec.Vec (Bool × Bool × Bool)),
      acc.val.length + (profile m').length ≤ Usize.max →
      ∃ r, cedarc_kernel.decision_path.profile_into m acc = ok r
  | 0, _, h, _, _, _, _ => by omega
  | n + 1, m, hn, m', hm, acc, hb => by
    have IH : ∀ (x : cedarc_kernel.types.MTypedExpr) (x' : Merged.MTypedExpr), msz x < n →
        RMExpr x x' → ∀ (acc : alloc.vec.Vec (Bool × Bool × Bool)),
        acc.val.length + (profile x').length ≤ Usize.max →
        ∃ r, cedarc_kernel.decision_path.profile_into x acc = ok r ∧
          r.val = acc.val ++ profile x' := by
      intro x x' hx hr acc hb
      obtain ⟨r, h⟩ := profile_into_complete_n n x hx hr acc hb
      exact ⟨r, h, profile_into_rel_n (msz x + 1) x (by omega) hr h⟩
    have hlist : ∀ (xs : alloc.vec.Vec cedarc_kernel.types.MTypedExpr) (xs' : List Merged.MTypedExpr),
        mvsz xs < n → RMExprs xs.val xs' → ∀ (acc : alloc.vec.Vec (Bool × Bool × Bool)),
        acc.val.length + (profileList xs').length ≤ Usize.max →
        ∃ r, cedarc_kernel.decision_path.profile_list_into xs acc = ok r := by
      intro xs xs' hs hx acc hb
      rw [RMExprs_iff] at hx
      rw [profileList_eq] at hb
      rw [cedarc_kernel.decision_path.profile_list_into.eq_1]
      exact thread_vec_complete xs xs' RMExpr hx id profile cedarc_kernel.decision_path.profile_into
        (fun j hj hj' acc hb => IH _ _ (by have := mvsz_get xs j hj; simp only [id_eq]; omega)
          (by have := hx.get hj hj'; simpa using this) acc hb)
        (cedarc_kernel.decision_path.profile_list_into_loop xs)
        (fun acc i => by rw [cedarc_kernel.decision_path.profile_list_into_loop.eq_1]; rfl)
        acc 0#usize (by simpa using hb)
    rw [cedarc_kernel.decision_path.profile_into.eq_def]
    obtain ⟨t, ht, -⟩ := spec_ok_exists (node_profile_spec m)
    have hp1 : 1 ≤ (profile m').length := by
      cases m' <;> simp [profile]
    obtain ⟨acc1, hacc1, eacc1⟩ := push_ok acc t (by omega)
    rw [ht, Std.bind_ok, hacc1, Std.bind_ok]
    have hb1 : ∀ L : List (Bool × Bool × Bool), profile m' = nodeProfile m' :: L →
        acc1.val.length + L.length ≤ Usize.max := by
      intro L hL; rw [hL] at hb; rw [eacc1]; simp at hb ⊢; omega
    cases m <;> cases m' <;> simp only [RMExpr] at hm <;> simp only [msz] at hn
    all_goals try exact ⟨_, rfl⟩
    · -- ite
      have hb' := hb1 _ rfl; simp only [List.length_append] at hb'
      obtain ⟨v, hv, ev⟩ := IH _ _ (by omega) hm.1 acc1 (by omega)
      obtain ⟨v1, hv1, ev1⟩ := IH _ _ (by omega) hm.2.1 v (by rw [ev]; simp; omega)
      obtain ⟨v2, hv2, -⟩ := IH _ _ (by omega) hm.2.2.1 v1 (by rw [ev1, ev]; simp; omega)
      exact ⟨v2, by simp only [hv, hv1, hv2, Std.bind_ok]⟩
    · -- and
      have hb' := hb1 _ rfl; simp only [List.length_append] at hb'
      obtain ⟨v, hv, ev⟩ := IH _ _ (by omega) hm.1 acc1 (by omega)
      obtain ⟨v1, hv1, -⟩ := IH _ _ (by omega) hm.2.1 v (by rw [ev]; simp; omega)
      exact ⟨v1, by simp only [hv, hv1, Std.bind_ok]⟩
    · -- or
      have hb' := hb1 _ rfl; simp only [List.length_append] at hb'
      obtain ⟨v, hv, ev⟩ := IH _ _ (by omega) hm.1 acc1 (by omega)
      obtain ⟨v1, hv1, -⟩ := IH _ _ (by omega) hm.2.1 v (by rw [ev]; simp; omega)
      exact ⟨v1, by simp only [hv, hv1, Std.bind_ok]⟩
    · -- unaryApp
      have hb' := hb1 _ rfl
      obtain ⟨v, hv, -⟩ := IH _ _ (by omega) hm.2.1 acc1 (by omega)
      exact ⟨v, hv⟩
    · -- binaryApp
      have hb' := hb1 _ rfl; simp only [List.length_append] at hb'
      obtain ⟨v, hv, ev⟩ := IH _ _ (by omega) hm.2.1 acc1 (by omega)
      obtain ⟨v1, hv1, -⟩ := IH _ _ (by omega) hm.2.2.1 v (by rw [ev]; simp; omega)
      exact ⟨v1, by simp only [hv, hv1, Std.bind_ok]⟩
    · have hb' := hb1 _ rfl
      obtain ⟨v, hv, -⟩ := IH _ _ (by omega) hm.1 acc1 (by omega); exact ⟨v, hv⟩
    · have hb' := hb1 _ rfl
      obtain ⟨v, hv, -⟩ := IH _ _ (by omega) hm.1 acc1 (by omega); exact ⟨v, hv⟩
    · have hb' := hb1 _ rfl
      obtain ⟨v, hv, -⟩ := IH _ _ (by omega) hm.1 acc1 (by omega); exact ⟨v, hv⟩
    · -- set
      exact hlist _ _ (by omega) hm.1 acc1 (hb1 _ rfl)
    · -- record
      rename_i axs a axs' a'
      have hx := (RAttrMExprs_iff _ _).mp hm.1
      dsimp only
      rw [cedarc_kernel.decision_path.profile_rec_into.eq_1]
      have hb' := hb1 _ rfl
      rw [profileRec_eq] at hb'
      exact thread_vec_complete axs axs' RAttrMExpr hx (·.2) (fun p => profile p.2)
        cedarc_kernel.decision_path.profile_into
        (fun j hj hj' acc hb => IH _ _ (by have := mavsz_get axs j hj; omega)
          (by have := hx.get hj hj'; simpa using this.2) acc hb)
        (cedarc_kernel.decision_path.profile_rec_into_loop axs)
        (fun acc i => by
          rw [cedarc_kernel.decision_path.profile_rec_into_loop.eq_1]
          split
          · congr 1
          · rfl) acc1 0#usize (by simpa using hb')
    · -- call
      exact hlist _ _ (by omega) hm.2.1 acc1 (hb1 _ rfl)

/-- `profile m` succeeds when the Lean profile fits in a `Vec`. -/
theorem profile_complete {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr}
    (hm : RMExpr m m') (hb : (profile m').length ≤ Usize.max) :
    ∃ r, cedarc_kernel.decision_path.profile m = ok r ∧ r.val = profile m' := by
  unfold cedarc_kernel.decision_path.profile
  obtain ⟨r, hr⟩ := profile_into_complete_n (msz m + 1) m (by omega) hm (alloc.vec.Vec.new _)
    (by simpa using hb)
  exact ⟨r, hr, by simpa using profile_into_rel_n (msz m + 1) m (by omega) hm hr⟩

end CedarcProofs.Dec
