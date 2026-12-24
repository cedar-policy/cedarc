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

import CedarcProofs.FullPath
import CedarcProofs.Sort
import CedarcProofs.Assemble
import CedarcSpec.Exec.DecisionPath

/-!
# The decision program

Refinement of `kernel/src/decision_path.rs` against `CedarcSpec/Exec/DecisionPath.lean:84-339`.
A profile is a Rust triple of booleans, equal to the Lean one. The Rust `sort_by_cost` sorts the
items paired with their `blockCost` (`RCost`), with `merge_sort_rel` at the comparator on the
costs. The instances of the generic functions of `IR.lean`, `Tree.lean` and `Schedule.lean` are
discharged here: `PhaseRel` at `DecisionPhase`, `SplitRel` at `BranchSplit`, `RawSplit` and
`FallSplit`, `LowerRel` at `DecisionLower`, `ClassRel` at `ActionKeyClass` and `SizeRel` at
`ActionClassSize`. `decision_path_code_of_rel` is the refinement of `codeOf`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace CedarcProofs

open Cedarc Cedarc.IR Cedarc.Pass Cedarc.DecisionPath

/-! ### Items over some of the environments -/

theorem all_ann_ff_rel {xs : alloc.vec.Vec cedarc_kernel.types.Ann} {L : List Merged.Ann}
    (hx : RAnns xs L) {b} (h : cedarc_kernel.decision_path.all_ann_ff xs = ok b) :
    b = L.all annFF :=
  all_vec_rel RAnn hx cedarc_kernel.structure.ann_ff annFF
    (fun j hj hj' b hb => ann_ff_rel (by have e := hx.get hj hj'; simpa using e) hb)
    (cedarc_kernel.decision_path.all_ann_ff_loop xs)
    (fun i => by rw [cedarc_kernel.decision_path.all_ann_ff_loop.eq_1]) h

/-- `restrict_item` refines `restrictItem`. -/
theorem restrict_item_rel (keep : alloc.vec.Vec Bool) {it : cedarc_kernel.tree.Item} {it' : Item}
    (hi : RItem it it') {o} (h : cedarc_kernel.decision_path.restrict_item keep it = ok o) :
    ROpt RItem o (restrictItem keep.val it') := by
  unfold cedarc_kernel.decision_path.restrict_item at h
  unfold restrictItem
  simp only [deref_bind, rc_clone_bind, rc_new_bind] at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
  rw [all_ann_ff_rel (pick_rel (anns_rel hi.2.2 hv) hv1) hb] at h3
  split at h3
  · rename_i hA; rw [if_pos hA]
    simp only [Result.ok.injEq] at h3; subst h3; trivial
  · rename_i hA; rw [if_neg hA]
    obtain ⟨m, hm, h4⟩ := bind_eq_ok h3
    simp only [Result.ok.injEq] at h4; subst h4
    exact ⟨hi.1, hi.2.1, restrict_rel hi.2.2 hm⟩

theorem refine_item_rel (keep : alloc.vec.Vec Bool) (genvs : alloc.vec.Vec cedarc_kernel.types.Env)
    (genvs' : List TypeEnv) {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it') {o}
    (h : cedarc_kernel.decision_path.refine_item keep genvs it = ok o) :
    ROpt RItem o (refineItem keep.val genvs' it') :=
  restrict_item_rel keep hi h

/-! ### Profiles -/

theorem node_profile_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {p}
    (h : cedarc_kernel.decision_path.node_profile m = ok p) : p = nodeProfile m' := by
  unfold cedarc_kernel.decision_path.node_profile at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
  obtain ⟨b1, hb1, h3⟩ := bind_eq_ok h2
  obtain ⟨b2, hb2, h4⟩ := bind_eq_ok h3
  simp only [Result.ok.injEq] at h4; subst h4
  have hx := anns_rel hm hv
  rw [dead_everywhere_rel hm hb, all_ann_is_rel true hx hb1, all_ann_is_rel false hx hb2]
  rfl

theorem profileList_eq : ∀ (l : List Merged.MTypedExpr), profileList l = l.flatMap profile
  | [] => rfl
  | x :: xs => by simp [profileList, profileList_eq xs]

theorem profileRec_eq : ∀ (l : List (Attr × Merged.MTypedExpr)),
    profileRec l = l.flatMap (fun p => profile p.2)
  | [] => rfl
  | (a, x) :: xs => by simp [profileRec, profileRec_eq xs]

/-- A loop over a vector of typings that threads `acc` through `g`, which appends what is
    related to `F` of the element. -/
theorem thread_vec_rel {A T U B : Type} (xs : alloc.vec.Vec T) (L : List U)
    (R : T → U → Prop) (hx : List.Forall₂ R xs.val L) (sel : T → A) (F : U → List B)
    (g : A → alloc.vec.Vec B → Aeneas.Std.Result (alloc.vec.Vec B))
    (hg : ∀ j (hj : j < xs.val.length) (hj' : j < L.length) acc r, g (sel xs.val[j]) acc = ok r →
      r.val = acc.val ++ F L[j])
    (Lp : alloc.vec.Vec B → Usize → Aeneas.Std.Result (alloc.vec.Vec B))
    (hL : ∀ acc i, Lp acc i = if i < alloc.vec.Vec.len xs then (do
        let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) xs i
        let acc1 ← g (sel a) acc
        let i2 ← i + 1#usize
        Lp acc1 i2) else ok acc)
    {acc r} (h : Lp acc 0#usize = ok r) : r.val = acc.val ++ L.flatMap F := by
  have hl := hx.length_eq
  have := acc_loop (fun (a : alloc.vec.Vec B) a' => a.val = a') L F Lp (fun acc acc' i r ha h => ?_)
    acc acc.val 0#usize r rfl h
  · simpa using this
  rw [hL] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨a, ha1, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok ha1
    obtain ⟨acc1, hacc1, h2⟩ := bind_eq_ok h1
    obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
    refine Or.inl ⟨by omega, acc1, i2, add1_eq_ok hi2, ?_, h3⟩
    rw [hg _ hi (by omega) _ _ hacc1, ha]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem profile_into_rel_n : ∀ (n : Nat) (m : cedarc_kernel.types.MTypedExpr), msz m < n →
    ∀ {m' : Merged.MTypedExpr}, RMExpr m m' → ∀ {acc r},
      cedarc_kernel.decision_path.profile_into m acc = ok r → r.val = acc.val ++ profile m'
  | 0, _, h, _, _, _, _, _ => by omega
  | n + 1, m, hn, m', hm, acc, r, h => by
    rw [cedarc_kernel.decision_path.profile_into.eq_def] at h
    obtain ⟨t, ht, h1⟩ := bind_eq_ok h
    obtain ⟨acc1, hacc1, h2⟩ := bind_eq_ok h1
    have et := node_profile_rel hm ht
    have ea := push_eq_ok hacc1
    have hlist : ∀ (xs : alloc.vec.Vec cedarc_kernel.types.MTypedExpr) (xs' : List Merged.MTypedExpr),
        mvsz xs < n + 1 → RMExprs xs.val xs' → ∀ {acc r},
        cedarc_kernel.decision_path.profile_list_into xs acc = ok r →
        r.val = acc.val ++ profileList xs' := by
      intro xs xs' hs hx acc r hr
      rw [RMExprs_iff] at hx
      rw [profileList_eq]
      rw [cedarc_kernel.decision_path.profile_list_into.eq_1] at hr
      exact thread_vec_rel xs xs' RMExpr hx id profile cedarc_kernel.decision_path.profile_into
        (fun j hj hj' acc r hr => profile_into_rel_n n _
          (by have := mvsz_get xs j hj; simp only [id_eq]; omega)
          (by have := hx.get hj hj'; simpa using this) hr)
        (cedarc_kernel.decision_path.profile_list_into_loop xs)
        (fun acc i => by rw [cedarc_kernel.decision_path.profile_list_into_loop.eq_1]; rfl) hr
    cases m <;> cases m' <;> simp only [RMExpr] at hm <;> simp only [msz] at hn
    all_goals try (simp only [Result.ok.injEq] at h2; subst h2; rw [ea, et]; rfl)
    · -- ite
      obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
      obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
      rw [profile_into_rel_n n _ (by omega) hm.2.2.1 h4, profile_into_rel_n n _ (by omega) hm.2.1 hv1,
        profile_into_rel_n n _ (by omega) hm.1 hv, ea, et]
      simp [profile]
    · -- and
      obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
      rw [profile_into_rel_n n _ (by omega) hm.2.1 h3, profile_into_rel_n n _ (by omega) hm.1 hv, ea, et]
      simp [profile]
    · -- or
      obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
      rw [profile_into_rel_n n _ (by omega) hm.2.1 h3, profile_into_rel_n n _ (by omega) hm.1 hv, ea, et]
      simp [profile]
    · -- unaryApp
      rw [profile_into_rel_n n _ (by omega) hm.2.1 h2, ea, et]
      simp [profile]
    · -- binaryApp
      obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
      rw [profile_into_rel_n n _ (by omega) hm.2.2.1 h3, profile_into_rel_n n _ (by omega) hm.2.1 hv,
        ea, et]
      simp [profile]
    · rw [profile_into_rel_n n _ (by omega) hm.1 h2, ea, et]; simp [profile]
    · rw [profile_into_rel_n n _ (by omega) hm.1 h2, ea, et]; simp [profile]
    · rw [profile_into_rel_n n _ (by omega) hm.1 h2, ea, et]; simp [profile]
    · -- set
      rw [hlist _ _ (by omega) hm.1 h2, ea, et]; simp [profile]
    · -- record
      rename_i axs a axs' a'
      have hx := (RAttrMExprs_iff _ _).mp hm.1
      dsimp only at h2
      rw [cedarc_kernel.decision_path.profile_rec_into.eq_1] at h2
      rw [thread_vec_rel axs axs' RAttrMExpr hx (·.2) (fun p => profile p.2)
        cedarc_kernel.decision_path.profile_into
        (fun j hj hj' acc r hr => profile_into_rel_n n _ (by have := mavsz_get axs j hj; omega)
          (by have := hx.get hj hj'; simpa using this.2) hr)
        (cedarc_kernel.decision_path.profile_rec_into_loop axs)
        (fun acc i => by
          rw [cedarc_kernel.decision_path.profile_rec_into_loop.eq_1]
          split
          · congr 1
          · rfl) h2, ea, et]
      simp [profile, profileRec_eq]
    · -- call
      rw [hlist _ _ (by omega) hm.2.1 h2, ea, et]; simp [profile]

theorem profile_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : cedarc_kernel.decision_path.profile m = ok r) : r.val = profile m' := by
  unfold cedarc_kernel.decision_path.profile at h
  have := profile_into_rel_n (msz m + 1) m (by omega) hm h
  simpa [alloc.vec.Vec.new] using this

/-! ### Conjuncts and savings -/

theorem mflat_into_rel_n : ∀ (n : Nat) (m : cedarc_kernel.types.MTypedExpr), msz m < n →
    ∀ {m' : Merged.MTypedExpr}, RMExpr m m' → ∀ {acc : alloc.vec.Vec cedarc_kernel.types.MTypedExpr} {A r},
      List.Forall₂ RMExpr acc.val A →
      cedarc_kernel.decision_path.mflat_into m acc = ok r → List.Forall₂ RMExpr r.val (A ++ mflat m')
  | 0, _, h, _, _, _, _, _, _, _ => by omega
  | n + 1, m, hn, m', hm, acc, A, r, ha, h => by
    rw [cedarc_kernel.decision_path.mflat_into.eq_def] at h
    have hm0 := hm
    cases m <;> cases m' <;> simp only [RMExpr] at hm <;> simp only [msz] at hn <;> dsimp only at h
    all_goals try (
      obtain ⟨m1, hm1, h1⟩ := bind_eq_ok h
      rw [push_eq_ok h1, clone_mexpr_ok _ _ hm1]
      exact List.rel_append ha (.cons hm0 .nil))
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    have := mflat_into_rel_n n _ (by omega) hm.2.1 (mflat_into_rel_n n _ (by omega) hm.1 ha hv) h1
    simpa [mflat] using this

theorem mflat_into_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    {acc : alloc.vec.Vec cedarc_kernel.types.MTypedExpr} {A r} (ha : List.Forall₂ RMExpr acc.val A)
    (h : cedarc_kernel.decision_path.mflat_into m acc = ok r) :
    List.Forall₂ RMExpr r.val (A ++ mflat m') :=
  mflat_into_rel_n (msz m + 1) m (by omega) hm ha h

theorem conj4_rel {p a r c : cedarc_kernel.types.MTypedExpr} {p' a' r' c' : Merged.MTypedExpr}
    (hp : RMExpr p p') (ha : RMExpr a a') (hr : RMExpr r r') (hc : RMExpr c c') {v}
    (h : cedarc_kernel.decision_path.conj4 p a r c = ok v) :
    List.Forall₂ RMExpr v.val (p' :: a' :: r' :: mflat c') := by
  unfold cedarc_kernel.decision_path.conj4 at h
  obtain ⟨m, hm, h1⟩ := bind_eq_ok h
  obtain ⟨acc, hacc, h2⟩ := bind_eq_ok h1
  obtain ⟨m1, hm1, h3⟩ := bind_eq_ok h2
  obtain ⟨acc1, hacc1, h4⟩ := bind_eq_ok h3
  obtain ⟨m2, hm2, h5⟩ := bind_eq_ok h4
  obtain ⟨acc2, hacc2, h6⟩ := bind_eq_ok h5
  have e : acc2.val = [m, m1, m2] := by
    rw [push_eq_ok hacc2, push_eq_ok hacc1, push_eq_ok hacc]; simp [alloc.vec.Vec.new]
  rw [clone_mexpr_ok _ _ hm, clone_mexpr_ok _ _ hm1, clone_mexpr_ok _ _ hm2] at e
  have := mflat_into_rel hc (A := [p', a', r']) (by rw [e]; exact .cons hp (.cons ha (.cons hr .nil))) h6
  simpa using this

theorem conjuncts_m_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {v}
    (h : cedarc_kernel.decision_path.conjuncts_m m = ok v) :
    List.Forall₂ RMExpr v.val (conjunctsM m') := by
  unfold cedarc_kernel.decision_path.conjuncts_m at h
  cases m <;> cases m' <;> simp only [RMExpr] at hm <;> dsimp only at h
  all_goals try (simp only [Result.ok.injEq] at h; subst h; exact .nil)
  rename_i p x _ p' x' _
  have hx := hm.2.1
  unfold cedarc_kernel.decision_path.conjuncts_a at h
  cases x <;> cases x' <;> simp only [RMExpr] at hx <;> dsimp only at h
  all_goals try (simp only [Result.ok.injEq] at h; subst h; exact .nil)
  rename_i a y _ a' y' _
  have hy := hx.2.1
  unfold cedarc_kernel.decision_path.conjuncts_r at h
  cases y <;> cases y' <;> simp only [RMExpr] at hy <;> dsimp only at h
  all_goals try (simp only [Result.ok.injEq] at h; subst h; exact .nil)
  exact conj4_rel hm.1 hx.1 hy.1 hy.2.1 h

/-- `kept_conj` refines `keptConj`. -/
theorem kept_conj_rel {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it') {v}
    (h : cedarc_kernel.decision_path.kept_conj it = ok v) : v.val = keptConj it' := by
  unfold cedarc_kernel.decision_path.kept_conj at h
  simp only [deref_bind] at h
  obtain ⟨cs, hcs, h1⟩ := bind_eq_ok h
  have hc := conjuncts_m_rel hi.2.2 hcs
  have hn := hc.length_eq
  have := imap_loop cs.val.length (keptConj it') (by simp [keptConj, hn]) (fun b b' => b = b') _
    (fun out i r h => ?_) v h1
  · exact List.forall₂_eq_eq_eq ▸ this
  rw [cedarc_kernel.decision_path.kept_conj_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h2⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    obtain ⟨xs, hxs, h3⟩ := bind_eq_ok h2
    obtain ⟨b, hb, h4⟩ := bind_eq_ok h3
    obtain ⟨out1, ho1, h5⟩ := bind_eq_ok h4
    obtain ⟨i2, hi2, h6⟩ := bind_eq_ok h5
    have e := hc.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    refine Or.inl ⟨hi, _, out1, i2, ⟨by simp [keptConj]; omega, ?_⟩, push_eq_ok ho1, add1_eq_ok hi2, h6⟩
    simp only [keptConj, List.getElem_map]
    rw [all_ann_is_rel true (anns_rel e hxs) hb]
    cases (conjunctsM it'.2.2)[i.val].anns.all (Compiler.annIs true) <;> rfl
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem saved_nil_left (ks : List Bool) : saved [] ks = 0 := by simp [saved]
theorem saved_nil_right (ko : List Bool) : saved ko [] = 0 := by simp [saved]
theorem saved_cons (a b : Bool) (ko ks : List Bool) :
    saved (a :: ko) (b :: ks) = if b then 0 else (if a then 1 else 0) + saved ko ks := by
  cases a <;> cases b <;> simp [saved] <;> omega

theorem saved_loop_rel (ko ks : alloc.vec.Vec Bool) : ∀ (m : Nat) (n i : Usize) r,
    ko.val.length - i.val = m → cedarc_kernel.decision_path.saved_loop ko ks n i = ok r →
    r.val = n.val + saved (ko.val.drop i.val) (ks.val.drop i.val) := by
  intro m
  induction m with
  | zero =>
    intro n i r hm h
    rw [cedarc_kernel.decision_path.saved_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega), saved_nil_left]; rfl
  | succ m ih =>
    intro n i r hm h
    rw [cedarc_kernel.decision_path.saved_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      dsimp only at h
      split at h
      · rename_i hk; rw [usize_lt_len] at hk
        obtain ⟨b, hb, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hb
        rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hk, saved_cons]
        split at h1
        · rename_i hT; simp only [Result.ok.injEq] at h1; subst h1; simp [hT]
        · rename_i hT
          obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
          obtain ⟨_, rfl⟩ := index_eq_ok hb1
          obtain ⟨n1, hn1, h3⟩ := bind_eq_ok h2
          obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
          have e3 := add1_eq_ok hi3
          have := ih n1 i3 r (by omega) h4
          rw [e3] at this
          simp only [hT, Bool.false_eq_true, ↓reduceIte]
          split at hn1
          · rename_i hA; rw [add1_eq_ok hn1] at this; simp [hA]; omega
          · rename_i hA; simp only [Result.ok.injEq] at hn1; subst hn1; simp [hA]; omega
      · rename_i hk; rw [usize_lt_len] at hk
        simp only [Result.ok.injEq] at h; subst h
        rw [List.drop_eq_nil_of_le (show ks.val.length ≤ i.val by omega), saved_nil_right]; rfl
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem saved_rel (ko ks : alloc.vec.Vec Bool) {r}
    (h : cedarc_kernel.decision_path.saved ko ks = ok r) : r.val = saved ko.val ks.val := by
  have := saved_loop_rel ko ks _ 0#usize 0#usize r rfl h
  simpa using this

/-- `saving` refines `saving`. -/
theorem saving_rel {o s : Option cedarc_kernel.tree.Item} {o' s' : Option Item}
    (ho : ROpt RItem o o') (hs : ROpt RItem s s') {n}
    (h : cedarc_kernel.decision_path.saving o s = ok (.Ok n)) :
    n.val = DecisionPath.saving o' s' := by
  unfold cedarc_kernel.decision_path.saving at h
  cases o <;> cases o' <;> simp only [ROpt] at ho
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h; rfl
  rename_i x x'
  cases s <;> cases s' <;> simp only [ROpt] at hs
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h; rfl
  rename_i y y'
  dsimp only at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  obtain ⟨k, hk, h3⟩ := bind_eq_ok h2
  obtain ⟨q, hq, h4⟩ := bind_eq_ok h3
  split at h4
  · simp at h4
  · obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h5; subst h5
    have := UScalar.mul_equiv 3#usize k
    rw [show (3#usize * k : Aeneas.Std.Result Usize) = UScalar.mul 3#usize k from rfl] at hi1
    rw [hi1] at this
    simp only [DecisionPath.saving, ← kept_conj_rel ho hv, ← kept_conj_rel hs hv1, ← saved_rel _ _ hk]
    simpa using this.2.1

/-! ### `pays` -/

/-- An item of a branch and what a group makes of it. -/
def RPair (p : Option cedarc_kernel.tree.Item × Option cedarc_kernel.tree.Item)
    (q : Option Item × Option Item) : Prop :=
  ROpt RItem p.1 q.1 ∧ ROpt RItem p.2 q.2

theorem clone_opt_item_ok (x : Option cedarc_kernel.tree.Item) {r}
    (h : cedarc_kernel.decision_path.clone_opt_item x = ok r) : r = x := by
  unfold cedarc_kernel.decision_path.clone_opt_item at h
  cases x with
  | none => simp only [Result.ok.injEq] at h; exact h.symm
  | some it =>
    obtain ⟨y, hy, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    rw [clone_item_ok _ hy]

theorem filterMap_ite_map {U V : Type} (l : List U) (p : U → Bool) (g : U → V) :
    l.filterMap (fun x => if p x then some (g x) else none) = (l.filter p).map g := by
  induction l with
  | nil => rfl
  | cons x l ih => cases hp : p x <;> simp [hp, ih]

theorem exec_with_effect_rel (a : Bool) {ll : alloc.vec.Vec cedarc_kernel.tree.Item} {L : List Item}
    (hll : List.Forall₂ RItem ll.val L) {l : alloc.vec.Vec (Option cedarc_kernel.tree.Item)}
    {l' : List (Option Item)} (hl : List.Forall₂ (ROpt RItem) l.val l')
    {out : alloc.vec.Vec (Option cedarc_kernel.tree.Item × Option cedarc_kernel.tree.Item)}
    {acc : List (Option Item × Option Item)} (ho : List.Forall₂ RPair out.val acc) {r}
    (h : cedarc_kernel.decision_path.exec_with_effect a ll l out = ok r) :
    List.Forall₂ RPair r.val
      (acc ++ ((L.zip l').filter fun x => allowOf x.1 == a).map fun x => (some x.1, x.2)) := by
  have h1 := hll.length_eq
  have h2 := hl.length_eq
  have := fm_loop RPair (L.zip l') (fun x => if allowOf x.1 == a then some (some x.1, x.2) else none)
    (fun out i => cedarc_kernel.decision_path.exec_with_effect_loop a ll l out i)
    (fun out i r h => ?_) out 0#usize r acc ho h
  · rw [filterMap_ite_map] at this; simpa using this
  rw [cedarc_kernel.decision_path.exec_with_effect_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    dsimp only at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk
      obtain ⟨x, hx, h3⟩ := bind_eq_ok h
      obtain ⟨hxl, rfl⟩ := index_eq_ok hx
      obtain ⟨b, hb, h4⟩ := bind_eq_ok h3
      obtain ⟨out1, ho1, h5⟩ := bind_eq_ok h4
      obtain ⟨i4, hi4, h6⟩ := bind_eq_ok h5
      have e := hll.get hxl (by omega)
      simp only [List.get_eq_getElem] at e
      have e2 := hl.get hk (by omega)
      simp only [List.get_eq_getElem] at e2
      have eb := allow_of_rel e hb
      have hz : i.val < (L.zip l').length := by simp; omega
      refine Or.inl ⟨hz, i4, add1_eq_ok hi4, ?_⟩
      simp only [List.getElem_zip]
      split at ho1
      · rename_i hba
        obtain ⟨y, hy, h7⟩ := bind_eq_ok ho1
        obtain ⟨o, hol, h8⟩ := bind_eq_ok h7
        obtain ⟨_, rfl⟩ := index_eq_ok hol
        obtain ⟨o1, ho1', h9⟩ := bind_eq_ok h8
        rw [clone_item_ok _ hy, clone_opt_item_ok _ ho1'] at h9
        refine Or.inr ⟨(some L[i.val], l'[i.val]), (some ll.val[i.val], l.val[i.val]), out1, ?_,
          ⟨(e : ROpt RItem (some _) (some _)), e2⟩, push_eq_ok h9, h6⟩
        rw [if_pos (by rw [← eb, hba]; simp)]
      · rename_i hba
        simp only [Result.ok.injEq] at ho1; subst ho1
        refine Or.inl ⟨?_, h6⟩
        rw [if_neg (by rw [← eb]; simpa using hba)]
    · rename_i hk; rw [usize_lt_len] at hk
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by simp; omega, h.symm⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by simp; omega, h.symm⟩

/-- `exec_order` refines `execOrder`. -/
theorem exec_order_rel {ll : alloc.vec.Vec cedarc_kernel.tree.Item} {L : List Item}
    (hll : List.Forall₂ RItem ll.val L) {l : alloc.vec.Vec (Option cedarc_kernel.tree.Item)}
    {l' : List (Option Item)} (hl : List.Forall₂ (ROpt RItem) l.val l') {r}
    (h : cedarc_kernel.decision_path.exec_order ll l = ok r) :
    List.Forall₂ RPair r.val (execOrder L l') := by
  unfold cedarc_kernel.decision_path.exec_order at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  have e1 := exec_with_effect_rel false hll hl (acc := []) (by simp [alloc.vec.Vec.new]) hv
  have e2 := exec_with_effect_rel true hll hl e1 h1
  simp only [beq_false, beq_true, List.nil_append] at e2
  simpa [execOrder, List.map_append] using e2

theorem is_none_item_rel {o : Option cedarc_kernel.tree.Item} {o' : Option Item} (ho : ROpt RItem o o')
    {b} (h : cedarc_kernel.decision_path.is_none_item o = ok b) : b = o'.isNone := by
  unfold cedarc_kernel.decision_path.is_none_item at h
  cases o <;> cases o' <;> simp only [ROpt] at ho <;> simp only [Result.ok.injEq] at h <;> subst h <;>
    rfl

theorem covers_loop_rel (tc : Usize)
    {xs : alloc.vec.Vec (Option cedarc_kernel.tree.Item × Option cedarc_kernel.tree.Item)}
    {xs' : List (Option Item × Option Item)} (hx : List.Forall₂ RPair xs.val xs') :
    ∀ (m : Nat) (acc i : Usize) b, xs.val.length - i.val = m →
      cedarc_kernel.decision_path.covers_loop tc xs acc i = ok (.Ok b) →
      b = covers tc.val (xs'.drop i.val) acc.val := by
  have hn := hx.length_eq
  intro m
  induction m with
  | zero =>
    intro acc i b hm h
    rw [cedarc_kernel.decision_path.covers_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      simp only [covers]; rfl
  | succ m ih =>
    intro acc i b hm h
    rw [cedarc_kernel.decision_path.covers_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨⟨o, o1⟩, hp, h1⟩ := bind_eq_ok h
      obtain ⟨_, hpe⟩ := index_eq_ok hp
      have e := hx.get hi (by omega)
      simp only [List.get_eq_getElem, ← hpe] at e
      rw [List.drop_eq_getElem_cons (by omega)]
      generalize xs'[i.val] = q at e
      obtain ⟨o', s'⟩ := q
      obtain ⟨r, hr, h2⟩ := bind_eq_ok h1
      cases r with
      | Err _ => simp at h2
      | Ok s =>
        have es := saving_rel e.1 e.2 hr
        dsimp only at h2
        obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
        split at h3
        · simp at h3
        · obtain ⟨acc1, hacc1, h4⟩ := bind_eq_ok h3
          have ea := add_eq_ok' hacc1
          obtain ⟨b1, hb1, h5⟩ := bind_eq_ok h4
          have eb := is_none_item_rel e.1 hb1
          simp only [covers]
          rw [← es, ← ea, ← eb]
          split at h5
          · rename_i hN
            obtain ⟨i3, hi3, h6⟩ := bind_eq_ok h5
            have := ih acc1 i3 b (by have := add1_eq_ok hi3; omega) h6
            rw [add1_eq_ok hi3] at this
            simp [hN, this]
          · rename_i hN
            split at h5
            · rename_i hT
              obtain ⟨i3, hi3, h6⟩ := bind_eq_ok h5
              have := ih acc1 i3 b (by have := add1_eq_ok hi3; omega) h6
              rw [add1_eq_ok hi3] at this
              have hT' : tc.val ≤ acc1.val := hT
              simp [hN, this, hT']
            · rename_i hT
              simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h5; subst h5
              have hT' : ¬ tc.val ≤ acc1.val := hT
              simp [hN, hT']
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem pays_iff (L : List Item) (grp : List ((EntityType × List TypeEnv) × List (Option Item))) :
    DecisionPath.pays L grp = true ↔
      ∀ j (hj : j < grp.length), covers (testCost j grp.length) (execOrder L grp[j].2) 0 = true := by
  unfold DecisionPath.pays
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    have hm := List.getElem_mem (l := grp.zipIdx) (by simpa using hj)
    have := h _ hm
    simpa [List.getElem_zipIdx] using this
  · intro h x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_zipIdx] at hj
    simpa [List.getElem_zipIdx] using h j hj

theorem pays_loop_rel {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l')
    {grp : alloc.vec.Vec ((cedarc_kernel.types.Name × alloc.vec.Vec cedarc_kernel.types.Env) ×
      alloc.vec.Vec (Option cedarc_kernel.tree.Item))}
    {grp' : List ((EntityType × List TypeEnv) × List (Option Item))}
    (hg : List.Forall₂ RGrp grp.val grp') :
    ∀ (n : Nat) (k : Usize) b, grp.val.length - k.val = n →
      cedarc_kernel.decision_path.pays_loop l grp k = ok (.Ok b) →
      (b = true ↔ ∀ j (hj : j < grp'.length), k.val ≤ j →
        covers (testCost j grp'.length) (execOrder l' grp'[j].2) 0 = true) := by
  have hn := hg.length_eq
  intro n
  induction n with
  | zero =>
    intro k b hm h
    rw [cedarc_kernel.decision_path.pays_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      simp only [true_iff]
      intro j hj hkj; omega
  | succ n ih =>
    intro k b hm h
    rw [cedarc_kernel.decision_path.pays_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk
      obtain ⟨r, hr, h1⟩ := bind_eq_ok h
      cases r with
      | Err e => simp at h1
      | Ok c =>
        have ec := test_cost_rel _ _ hr
        rw [len_val, hn] at ec
        dsimp only at h1
        obtain ⟨⟨g0, v⟩, hx, h2⟩ := bind_eq_ok h1
        obtain ⟨_, hxe⟩ := index_eq_ok hx
        have eg := hg.get hk (by omega)
        simp only [List.get_eq_getElem, ← hxe] at eg
        obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
        have ev := exec_order_rel hl eg.2 hv1
        obtain ⟨r1, hr1, h4⟩ := bind_eq_ok h3
        cases r1 with
        | Err e => simp at h4
        | Ok s =>
          have es : s = covers c.val (execOrder l' grp'[k.val].2) 0 := by
            simpa using covers_loop_rel c ev _ 0#usize 0#usize s rfl hr1
          dsimp only at h4
          split at h4
          · rename_i hcs
            obtain ⟨k1, hk1, h5⟩ := bind_eq_ok h4
            have e1 := add1_eq_ok hk1
            rw [ih k1 b (by omega) h5, e1]
            constructor
            · intro hall j hj hkj
              rcases Nat.lt_or_eq_of_le hkj with hlt | heq
              · exact hall j hj (by omega)
              · subst heq; rw [← ec, ← es]; exact hcs
            · intro hall j hj hkj; exact hall j hj (by omega)
          · rename_i hcs
            simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h4; subst h4
            simp only [Bool.not_eq_true] at hcs
            rw [hcs]
            simp only [Bool.false_eq_true, false_iff, not_forall]
            refine ⟨k.val, by omega, Nat.le_refl _, ?_⟩
            rw [← ec, ← es, hcs]; simp
    · rename_i hk; rw [usize_lt_len] at hk; omega

/-- `pays` refines `DecisionPath.pays`. -/
theorem pays_rel {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l')
    {grp : alloc.vec.Vec ((cedarc_kernel.types.Name × alloc.vec.Vec cedarc_kernel.types.Env) ×
      alloc.vec.Vec (Option cedarc_kernel.tree.Item))}
    {grp' : List ((EntityType × List TypeEnv) × List (Option Item))}
    (hg : List.Forall₂ RGrp grp.val grp') {b}
    (h : cedarc_kernel.decision_path.pays l grp = ok (.Ok b)) : b = DecisionPath.pays l' grp' := by
  have := pays_loop_rel hl hg _ 0#usize b rfl h
  apply Bool.eq_iff_iff.mpr
  rw [this, pays_iff]
  constructor
  · intro hall j hj; exact hall j hj (Nat.zero_le _)
  · intro hall j hj _; exact hall j hj

/-! ### `sortByCost` -/

/-- `block_cost` refines `blockCost` where the block assembles. -/
theorem block_cost_rel {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it') {c}
    (h : cedarc_kernel.decision_path.block_cost it = ok (.Ok c)) : c.val = blockCost it' := by
  unfold cedarc_kernel.decision_path.block_cost at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  obtain ⟨r, hr, h2⟩ := bind_eq_ok h1
  cases r with
  | Err _ => simp at h2
  | Ok p =>
    obtain ⟨l1, is⟩ := p
    simp at h2; subst h2
    obtain ⟨⟨l', is'⟩, hq, _, hi'⟩ := asm_rel (decision_block_rel hi hb) (lits' := #[])
      (show RLits (alloc.vec.Vec.new _) #[] from List.Forall₂.nil) 0#usize hr
    rw [show (0#usize : Usize).val = 0 from rfl] at hq
    unfold blockCost
    rw [hq]
    simpa [alloc.vec.Vec.len] using hi'.length_eq

/-- An item with its cost, and the Lean item. -/
def RCost (p : Usize × cedarc_kernel.tree.Item) (it : Item) : Prop :=
  p.1.val = blockCost it ∧ RItem p.2 it

theorem with_costs_rel {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.decision_path.with_costs l = ok (.Ok r)) : List.Forall₂ RCost r.val l' := by
  have hn := hl.length_eq
  refine rimap_rel _ RCost (cedarc_kernel.decision_path.with_costs_loop l) (fun out i r h => ?_) r h
  rw [cedarc_kernel.decision_path.with_costs_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    have e := hl.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    obtain ⟨rc, hrc, h2⟩ := bind_eq_ok h1
    cases rc with
    | Ok c =>
      dsimp only at h2
      obtain ⟨y, hy, h3⟩ := bind_eq_ok h2
      obtain ⟨out1, ho1, h4⟩ := bind_eq_ok h3
      obtain ⟨i4, hi4, h5⟩ := bind_eq_ok h4
      rw [clone_item_ok _ hy] at ho1
      exact Or.inl ⟨by omega, _, out1, i4, ⟨block_cost_rel e hrc, e⟩, push_eq_ok ho1,
        add1_eq_ok hi4, h5⟩
    | Err _ => simp at h2
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem cost_le_rel :
    LeRel cedarc_kernel.decision_path.CostLe.Insts.Cedarc_kernelSortLePairUsizeItem ()
      RCost (fun a b => blockCost a ≤ blockCost b) := by
  refine ⟨fun x' y' x y b hx hy h => ?_, fun x' x z hx h => ?_⟩
  · obtain ⟨c, it⟩ := x'
    obtain ⟨d, jt⟩ := y'
    change ok (decide (c ≤ d)) = ok b at h
    simp only [Result.ok.injEq] at h; subst h
    show _ = decide (blockCost x ≤ blockCost y)
    rw [← hx.1, ← hy.1]
    simp only [decide_eq_decide]
    exact Iff.rfl
  · obtain ⟨c, it⟩ := x'
    change (do
      let i2 ← cedarc_kernel.tree.clone_item it
      ok (c, i2)) = ok z at h
    obtain ⟨y, hy, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    rw [clone_item_ok _ hy]; exact hx

theorem costed_items_rel {xs : alloc.vec.Vec (Usize × cedarc_kernel.tree.Item)} {l' : List Item}
    (hx : List.Forall₂ RCost xs.val l') {r}
    (h : cedarc_kernel.decision_path.costed_items xs = ok r) : List.Forall₂ RItem r.val l' := by
  have hn := hx.length_eq
  refine imap_loop xs.val.length _ (by simp [hn]) RItem _ (fun out i r h => ?_) r h
  rw [cedarc_kernel.decision_path.costed_items_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨c, x⟩, hx1, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, hxe⟩ := index_eq_ok hx1
    have e := hx.get hxl (by omega)
    simp only [List.get_eq_getElem, ← hxe] at e
    obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i4, hi4, h4⟩ := bind_eq_ok h3
    rw [clone_item_ok _ hy] at ho1
    exact Or.inl ⟨hi, _, out1, i4, ⟨by omega, e.2⟩, push_eq_ok ho1, add1_eq_ok hi4, h4⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-- `sort_by_cost` refines `sortByCost`. -/
theorem sort_by_cost_rel {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.decision_path.sort_by_cost l = ok (.Ok r)) :
    List.Forall₂ RItem r.val (sortByCost l') := by
  unfold cedarc_kernel.decision_path.sort_by_cost at h
  obtain ⟨rc, hrc, h1⟩ := bind_eq_ok h
  cases rc with
  | Ok xs =>
    dsimp only at h1
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
    exact costed_items_rel (merge_sort_rel cost_le_rel (with_costs_rel hl hrc) hv) hv1
  | Err _ => simp at h1

/-! ### Leaves and splits -/

theorem decision_phase_rel :
    PhaseRel cedarc_kernel.decision_path.DecisionPhase.Insts.Cedarc_kernelSchedulePhase ()
      allowOf stops :=
  ⟨fun _ _ _ hi h => allow_of_rel hi h, fun _ _ _ hi h => stops_rel hi h⟩

/-- `branch_tree` refines `branchTree (·.2.1) allowOf stops`. -/
theorem branch_tree_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Item} (hl : List.Forall₂ RItem l.val l') {t}
    (h : cedarc_kernel.decision_path.branch_tree envs l = ok (.Ok t)) :
    RTree t (branchTree (fun it : Item => it.2.1) allowOf stops envs' l') := by
  unfold cedarc_kernel.decision_path.branch_tree at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  obtain ⟨rf, hrf, h3⟩ := bind_eq_ok h2
  cases rf with
  | Ok f =>
    dsimp only at h3
    obtain ⟨v2, hv2, h4⟩ := bind_eq_ok h3
    obtain ⟨rp, hrp, h5⟩ := bind_eq_ok h4
    cases rp with
    | Ok p =>
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h5; subst h5
      have ef := phase_tree_rel he v (run_forbids_rel decision_phase_rel hl hv1) hrf
      have ep := phase_tree_rel he v (run_permits_rel decision_phase_rel hl hv2) hrp
      simp only [pin_vars_rel hv, show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at ef ep
      exact ⟨ef, ep, trivial⟩
    | Err _ => simp at h5
  | Err _ => simp at h3

/-- `branch_fall` refines `branchFall (·.2.1) allowOf stops`. -/
theorem branch_fall_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Item} (hl : List.Forall₂ RItem l.val l') {t}
    (h : cedarc_kernel.decision_path.branch_fall envs l = ok (.Ok t)) :
    RTree t (branchFall (fun it : Item => it.2.1) allowOf stops envs' l') := by
  unfold cedarc_kernel.decision_path.branch_fall at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  obtain ⟨rf, hrf, h3⟩ := bind_eq_ok h2
  cases rf with
  | Ok f =>
    dsimp only at h3
    obtain ⟨v2, hv2, h4⟩ := bind_eq_ok h3
    obtain ⟨rp, hrp, h5⟩ := bind_eq_ok h4
    cases rp with
    | Ok p =>
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h5; subst h5
      have ef := phase_tree_rel he v (run_forbids_rel decision_phase_rel hl hv1) hrf
      have ep := phase_tree_rel he v (run_permits_rel decision_phase_rel hl hv2) hrp
      simp only [pin_vars_rel hv, show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at ef ep
      exact ⟨ef, ep⟩
    | Err _ => simp at h5
  | Err _ => simp at h3

theorem refine_ok_rel {keep : alloc.vec.Vec Bool} {genvs : alloc.vec.Vec cedarc_kernel.types.Env}
    {genvs' : List TypeEnv} {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it') {o}
    (h : (do
      let o ← cedarc_kernel.decision_path.refine_item keep genvs it
      ok (core.result.Result.Ok o)) = (ok (.Ok o) : Aeneas.Std.Result
        (core.result.Result (Option cedarc_kernel.tree.Item) cedarc_kernel.err.CompileErr))) :
    ROpt RItem o (refineItem keep.val genvs' it') := by
  obtain ⟨o1, ho1, h1⟩ := bind_eq_ok h
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
  exact refine_item_rel keep genvs genvs' hi ho1

theorem branch_split_rel :
    SplitRel cedarc_kernel.decision_path.BranchSplit.Insts.Cedarc_kernelTreeSplit ()
      (fun envs L => branchTree (fun it : Item => it.2.1) allowOf stops envs (sortByCost L))
      refineItem DecisionPath.pays := by
  refine ⟨fun envs envs' l l' t he hl h => ?_, fun keep genvs genvs' it it' o he hi h =>
    refine_ok_rel hi h, fun l l' grp grp' b hl hg h => pays_rel hl hg h⟩
  change (do
    let r ← cedarc_kernel.decision_path.sort_by_cost l
    match r with
    | core.result.Result.Ok s => cedarc_kernel.decision_path.branch_tree envs s
    | core.result.Result.Err e => ok (core.result.Result.Err e)) = ok _ at h
  obtain ⟨rs, hrs, h1⟩ := bind_eq_ok h
  cases rs with
  | Ok s => exact branch_tree_rel he (sort_by_cost_rel hl hrs) h1
  | Err _ => simp at h1

theorem raw_split_rel :
    SplitRel cedarc_kernel.decision_path.RawSplit.Insts.Cedarc_kernelTreeSplit ()
      (fun envs L => .leaf envs L) refineItem DecisionPath.pays := by
  refine ⟨fun envs envs' l l' t he hl h => ?_, fun keep genvs genvs' it it' o he hi h =>
    refine_ok_rel hi h, fun l l' grp grp' b hl hg h => pays_rel hl hg h⟩
  change (do
    let v ← cedarc_kernel.irhelp.clone_envs envs
    let v1 ← cedarc_kernel.tree.clone_items l
    ok (core.result.Result.Ok (cedarc_kernel.tree.Tree.Leaf v v1))) = ok _ at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
  rw [clone_envs_ok _ hv, clone_items_ok _ hv1]
  exact ⟨he, hl⟩

theorem positions_contain_rel {s : alloc.vec.Vec Usize} {S : List Nat} (hs : RPos s S) (n : Usize) {b}
    (h : cedarc_kernel.decision_path.positions_contain s n = ok b) : b = S.contains n.val := by
  have hl : s.val.length = S.length := by rw [← hs]; simp
  rw [List.contains_eq_any_beq]
  refine any_rel S _ (cedarc_kernel.decision_path.positions_contain_loop s n) (fun i r h => ?_) h
  rw [cedarc_kernel.decision_path.positions_contain_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < S.length := by omega
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hx
    have ex : S[i.val] = s.val[i.val].val := by subst hs; simp
    refine Or.inl ⟨hil, ?_⟩
    split at h1
    · rename_i heq
      simp only [Result.ok.injEq] at h1; subst h1
      exact Or.inl ⟨by rw [ex, heq]; simp, rfl⟩
    · rename_i heq
      obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
      refine Or.inr ⟨?_, i1, add1_eq_ok hi1, h2⟩
      rw [ex]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro e; exact heq (UScalar.eq_of_val_eq e.symm)
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem at_positions_rel (b : Bool) {s : alloc.vec.Vec Usize} {S : List Nat} (hs : RPos s S)
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item} (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.decision_path.at_positions b s l = ok r) :
    List.Forall₂ RItem r.val (l'.filter fun it => S.contains it.1 == b) := by
  have hn := hl.length_eq
  have := fm_loop RItem l' (fun it => if S.contains it.1 == b then some it else none)
    (fun out i => cedarc_kernel.decision_path.at_positions_loop b s l out i) (fun out i r h => ?_) _
    0#usize r [] (by simp) h
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
      filterMap_ite] at this
    exact this
  rw [cedarc_kernel.decision_path.at_positions_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
    have e := hl.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    have eb := positions_contain_rel hs _ hb1
    rw [e.1] at eb
    refine Or.inl ⟨by omega, i3, add1_eq_ok hi3, ?_⟩
    split at ho1
    · rename_i hbt
      obtain ⟨y, hy, h5⟩ := bind_eq_ok ho1
      rw [clone_item_ok _ hy] at h5
      refine Or.inr ⟨_, _, out1, ?_, e, push_eq_ok h5, h4⟩
      rw [if_pos (by rw [← eb, hbt]; simp)]
    · rename_i hbt
      simp only [Result.ok.injEq] at ho1; subst ho1
      refine Or.inl ⟨?_, h4⟩
      rw [if_neg (by rw [← eb]; simpa using hbt)]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem fall_split_rel (sp : cedarc_kernel.decision_path.FallSplit) {S : List Nat} (hs : RPos sp.s S) :
    SplitRel cedarc_kernel.decision_path.FallSplit.Insts.Cedarc_kernelTreeSplit sp
      (fun envs L => branchFall (fun it : Item => it.2.1) allowOf stops envs
        (sortByCost (L.filter fun it => !S.contains it.1)))
      refineItem DecisionPath.pays := by
  refine ⟨fun envs envs' l l' t he hl h => ?_, fun keep genvs genvs' it it' o he hi h =>
    refine_ok_rel hi h, fun l l' grp grp' b hl hg h => pays_rel hl hg h⟩
  change (do
    let v ← cedarc_kernel.decision_path.at_positions false sp.s l
    let r ← cedarc_kernel.decision_path.sort_by_cost v
    match r with
    | core.result.Result.Ok s => cedarc_kernel.decision_path.branch_fall envs s
    | core.result.Result.Err e => ok (core.result.Result.Err e)) = ok _ at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  have ev := at_positions_rel false hs hl hv
  simp only [beq_false] at ev
  obtain ⟨rs, hrs, h2⟩ := bind_eq_ok h1
  cases rs with
  | Ok s => exact branch_fall_rel he (sort_by_cost_rel ev hrs) h2
  | Err _ => simp at h2

/-- `split_branch` refines `splitBranch splitVars`. -/
theorem split_branch_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Item} (hl : List.Forall₂ RItem l.val l') {t}
    (h : cedarc_kernel.decision_path.split_branch envs l = ok (.Ok t)) :
    RTree t (splitBranch splitVars envs' l') := by
  unfold cedarc_kernel.decision_path.split_branch at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  have := split_tree_rel branch_split_rel v _ 0#usize rfl he hl h1
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, split_vars_rel hv] at this
  exact this

/-- `raw_branch` refines `rawBranch splitVars`. -/
theorem raw_branch_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Item} (hl : List.Forall₂ RItem l.val l') {t}
    (h : cedarc_kernel.decision_path.raw_branch envs l = ok (.Ok t)) :
    RTree t (rawBranch splitVars envs' l') := by
  unfold cedarc_kernel.decision_path.raw_branch at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  have := split_tree_rel raw_split_rel v _ 0#usize rfl he hl h1
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, split_vars_rel hv] at this
  exact this

/-- `split_fall` refines `splitFall S splitVars`. -/
theorem split_fall_rel (sp : cedarc_kernel.decision_path.FallSplit) {S : List Nat} (hs : RPos sp.s S)
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Item} (hl : List.Forall₂ RItem l.val l') {t}
    (h : cedarc_kernel.decision_path.split_fall sp envs l = ok (.Ok t)) :
    RTree t (splitFall S splitVars envs' l') := by
  unfold cedarc_kernel.decision_path.split_fall at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  have := split_tree_rel (fall_split_rel sp hs) v _ 0#usize rfl he hl h1
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, split_vars_rel hv] at this
  exact this

theorem decision_lower_rel :
    LowerRel cedarc_kernel.decision_path.DecisionLower.Insts.Cedarc_kernelTreeLower ()
      (fun _ => block) block := by
  refine ⟨fun us us' it it' c hu hi h => ?_, fun it it' c hi h => ?_⟩
  · change (do
      let c ← cedarc_kernel.structure.decision_block it
      ok (core.result.Result.Ok c)) = ok _ at h
    obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
    exact decision_block_rel hi hc1
  · change (do
      let c ← cedarc_kernel.structure.decision_block it
      ok (core.result.Result.Ok c)) = ok _ at h
    obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
    exact decision_block_rel hi hc1

/-! ### Classes of actions -/

/-- An action with its items. -/
def RAI (p : cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item)
    (q : EntityUID × List Item) : Prop :=
  RUid p.1 q.1 ∧ List.Forall₂ RItem p.2.val q.2

/-- A class of actions with their items. -/
def RAClass (g : alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item))
    (g' : List (EntityUID × List Item)) : Prop :=
  List.Forall₂ RAI g.val g'

theorem forall₂_map_iff {α β : Type} (f : α → β) : ∀ (a : List α) (b : List β),
    List.Forall₂ (fun y x => f y = x) a b ↔ a.map f = b
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | y :: a, x :: b => by rw [List.forall₂_cons, forall₂_map_iff f a b]; simp

theorem restrict_items_rel (keep : alloc.vec.Vec Bool) {all : alloc.vec.Vec cedarc_kernel.tree.Item}
    {all' : List Item} (hl : List.Forall₂ RItem all.val all') {r}
    (h : cedarc_kernel.decision_path.restrict_items keep all = ok r) :
    List.Forall₂ RItem r.val (all'.filterMap (restrictItem keep.val)) := by
  have hn := hl.length_eq
  have := fm_loop RItem all' (restrictItem keep.val)
    (fun out i => cedarc_kernel.decision_path.restrict_items_loop keep all out i)
    (fun out i r h => ?_) _ 0#usize r [] (by simp) h
  · simpa using this
  rw [cedarc_kernel.decision_path.restrict_items_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
    have e := hl.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    have eo := restrict_item_rel keep e ho
    refine Or.inl ⟨by omega, i3, add1_eq_ok hi3, ?_⟩
    cases o with
    | none =>
      simp only [Result.ok.injEq] at ho1; subst ho1
      cases hq : restrictItem keep.val all'[i.val] <;> rw [hq] at eo <;> simp only [ROpt] at eo
      exact Or.inl ⟨rfl, h4⟩
    | some it =>
      cases hq : restrictItem keep.val all'[i.val] <;> rw [hq] at eo <;> simp only [ROpt] at eo
      exact Or.inr ⟨_, _, out1, rfl, eo, push_eq_ok ho1, h4⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem class_uids_rel {g : alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item)}
    {g' : List (EntityUID × List Item)} (hg : RAClass g g') {r}
    (h : cedarc_kernel.decision_path.class_uids g = ok r) :
    List.Forall₂ RUid r.val (g'.map Prod.fst) := by
  have hn := hg.length_eq
  refine imap_loop g.val.length _ (by simp [hn]) RUid _ (fun out i r h => ?_) r h
  rw [cedarc_kernel.decision_path.class_uids_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨u, v⟩, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, hxe⟩ := index_eq_ok hx
    have e := hg.get hxl (by omega)
    simp only [List.get_eq_getElem, ← hxe] at e
    obtain ⟨u1, hu1, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    rw [show u1 = u from clone_uid_ok _ _ hu1] at ho1
    refine Or.inl ⟨hi, _, out1, i2, ⟨by simp; omega, ?_⟩, push_eq_ok ho1, add1_eq_ok hi2, h4⟩
    simp only [List.getElem_map]; exact e.1
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem classItems_ne (envs : List TypeEnv) (all : List Item) (g : List (EntityUID × List Item))
    (hg : g.length ≠ 1) :
    classItems envs all g =
      all.filterMap (restrictItem (envs.map fun env => (g.map Prod.fst).contains env.reqty.action)) := by
  match g, hg with
  | [], _ => rfl
  | _ :: _ :: _, _ => rfl

/-- `class_items` refines `classItems`. -/
theorem class_items_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {all : alloc.vec.Vec cedarc_kernel.tree.Item}
    {all' : List Item} (hl : List.Forall₂ RItem all.val all')
    {g : alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item)}
    {g' : List (EntityUID × List Item)} (hg : RAClass g g') {r}
    (h : cedarc_kernel.decision_path.class_items envs all g = ok r) :
    List.Forall₂ RItem r.val (classItems envs' all' g') := by
  have hn := hg.length_eq
  unfold cedarc_kernel.decision_path.class_items at h
  dsimp only at h
  split at h
  · rename_i h1
    have h1' : g.val.length = 1 := by have := congrArg UScalar.val h1; simpa using this
    obtain ⟨⟨u, v⟩, hx, h2⟩ := bind_eq_ok h
    obtain ⟨hxl, hxe⟩ := index_eq_ok hx
    have e := hg.get hxl (by omega)
    simp only [List.get_eq_getElem, ← hxe] at e
    rw [clone_items_ok _ h2]
    obtain ⟨⟨u', L'⟩, rfl⟩ := List.length_eq_one_iff.mp (show g'.length = 1 by omega)
    exact e.2
  · rename_i h1
    have h1' : g.val.length ≠ 1 := by
      intro e; apply h1; apply UScalar.eq_of_val_eq; simpa using e
    rw [classItems_ne _ _ _ (by omega)]
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
    have := restrict_items_rel v1 hl h3
    rwa [class_keep_rel he (class_uids_rel hg hv) hv1] at this

/-- `per_action` refines `perAction`. -/
theorem per_action_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {all : alloc.vec.Vec cedarc_kernel.tree.Item}
    {all' : List Item} (hl : List.Forall₂ RItem all.val all') {r}
    (h : cedarc_kernel.decision_path.per_action envs all = ok r) :
    RAClass r (perAction envs' all') := by
  unfold cedarc_kernel.decision_path.per_action at h
  obtain ⟨acts, hacts, h1⟩ := bind_eq_ok h
  have ea := env_actions_rel he hacts
  have hn := ea.length_eq
  refine imap_loop acts.val.length _ (by simp [perAction, hn]) RAI _ (fun out i r h => ?_) r h1
  rw [cedarc_kernel.decision_path.per_action_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨u, hu, h2⟩ := bind_eq_ok h
    obtain ⟨hul, rfl⟩ := index_eq_ok hu
    obtain ⟨u1, hu1, h3⟩ := bind_eq_ok h2
    obtain ⟨v, hv, h4⟩ := bind_eq_ok h3
    obtain ⟨keep, hkeep, h5⟩ := bind_eq_ok h4
    obtain ⟨u2, hu2, h6⟩ := bind_eq_ok h5
    obtain ⟨v1, hv1, h7⟩ := bind_eq_ok h6
    obtain ⟨out1, ho1, h8⟩ := bind_eq_ok h7
    obtain ⟨i2, hi2, h9⟩ := bind_eq_ok h8
    have e := ea.get hul (by omega)
    simp only [List.get_eq_getElem] at e
    rw [show u1 = acts.val[i.val] from clone_uid_ok _ _ hu1] at hv
    rw [show u2 = acts.val[i.val] from clone_uid_ok _ _ hu2] at ho1
    unfold cedarc_kernel.irhelp.singleton_uid at hv
    have hv' : List.Forall₂ RUid v.val [(envActions envs')[i.val]] := by
      rw [push_eq_ok hv]; simpa [alloc.vec.Vec.new] using e
    have ek := class_keep_rel he hv' hkeep
    refine Or.inl ⟨hi, _, out1, i2, ⟨by simp [perAction]; omega, ?_⟩, push_eq_ok ho1,
      add1_eq_ok hi2, h9⟩
    simp only [perAction, List.getElem_map]
    refine ⟨e, ?_⟩
    have := restrict_items_rel keep hl hv1
    rwa [ek] at this
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-! ### Class keys -/

/-- An element of a class key. -/
def absKE (e : Usize × Bool × alloc.vec.Vec (Bool × Bool × Bool)) : Nat × Bool × List (Bool × Bool × Bool) :=
  (e.1.val, e.2.1, e.2.2.val)

/-- A Rust class key and the Lean one. -/
def RCK (k : alloc.vec.Vec (Usize × Bool × alloc.vec.Vec (Bool × Bool × Bool)))
    (k' : List (Nat × Bool × List (Bool × Bool × Bool))) : Prop :=
  k.val.map absKE = k'

/-- `class_key` refines `classKey`. -/
theorem class_key_rel {its : alloc.vec.Vec cedarc_kernel.tree.Item} {its' : List Item}
    (hl : List.Forall₂ RItem its.val its') {r}
    (h : cedarc_kernel.decision_path.class_key its = ok r) : RCK r (classKey its') := by
  have hn := hl.length_eq
  have := imap_loop its.val.length (classKey its') (by simp [classKey, hn])
    (fun y x => absKE y = x) _ (fun out i r h => ?_) r h
  · exact (forall₂_map_iff absKE _ _).mp this
  rw [cedarc_kernel.decision_path.class_key_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    simp only [deref_bind] at h1
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
    obtain ⟨out1, ho1, h4⟩ := bind_eq_ok h3
    obtain ⟨i3, hi3, h5⟩ := bind_eq_ok h4
    have e := hl.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    refine Or.inl ⟨hi, _, out1, i3, ⟨by simp [classKey]; omega, ?_⟩, push_eq_ok ho1,
      add1_eq_ok hi3, h5⟩
    simp only [classKey, List.getElem_map, absKE]
    rw [e.1, safe_item_rel e hb, profile_rel e.2.2 hv]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem clone_profs_ok (xs : alloc.vec.Vec (Bool × Bool × Bool)) {r}
    (h : cedarc_kernel.decision_path.clone_profs xs = ok r) : r = xs := by
  have := imap_loop xs.val.length xs.val rfl (fun y x => y = x) _ (fun out i r h => ?_) r h
  · exact (alloc.vec.Vec.eq_iff _ _).mpr (List.forall₂_eq_eq_eq ▸ this)
  rw [cedarc_kernel.decision_path.clone_profs_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨b, b1, b2⟩, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, hxe⟩ := index_eq_ok hx
    obtain ⟨out1, ho1, h2⟩ := bind_eq_ok h1
    obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
    exact Or.inl ⟨hi, _, out1, i2, ⟨hi, hxe⟩, push_eq_ok ho1, add1_eq_ok hi2, h3⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem clone_class_key_ok (k : alloc.vec.Vec (Usize × Bool × alloc.vec.Vec (Bool × Bool × Bool))) {r}
    (h : cedarc_kernel.decision_path.clone_class_key k = ok r) : r = k := by
  have := imap_loop k.val.length k.val rfl (fun y x => y = x) _ (fun out i r h => ?_) r h
  · exact (alloc.vec.Vec.eq_iff _ _).mpr (List.forall₂_eq_eq_eq ▸ this)
  rw [cedarc_kernel.decision_path.clone_class_key_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨n, b, v⟩, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, hxe⟩ := index_eq_ok hx
    obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    rw [clone_profs_ok _ hv1] at ho1
    exact Or.inl ⟨hi, _, out1, i2, ⟨hi, hxe⟩, push_eq_ok ho1, add1_eq_ok hi2, h4⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem prof_eq_ok (a b : Bool × Bool × Bool) {r}
    (h : cedarc_kernel.decision_path.prof_eq a b = ok r) : r = (a == b) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  unfold cedarc_kernel.decision_path.prof_eq at h
  simp at h
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  split at h
  · split at h
    · simp only [Result.ok.injEq] at h; subst h; simp_all
    · simp only [Result.ok.injEq] at h; subst h; simp_all
  · simp only [Result.ok.injEq] at h; subst h; simp_all

theorem profs_eq_ok (a b : alloc.vec.Vec (Bool × Bool × Bool)) {r}
    (h : cedarc_kernel.decision_path.profs_eq a b = ok r) : r = (a.val == b.val) := by
  unfold cedarc_kernel.decision_path.profs_eq at h
  dsimp only at h
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  split at h
  · rename_i hne
    simp only [Result.ok.injEq] at h; subst h
    rw [usize_ne_len] at hne
    simp only [Bool.false_eq_true, false_iff]; intro h; exact hne (by rw [h])
  · rename_i hne
    have hl : a.val.length = b.val.length := by
      by_contra hc; exact hne ((usize_ne_len a b).mpr hc)
    have := all_loop a.val.length (fun j => a.val[j]? = b.val[j]?)
      (cedarc_kernel.decision_path.profs_eq_loop a b)
      (by
        intro i r h
        rw [cedarc_kernel.decision_path.profs_eq_loop.eq_1] at h
        split at h
        · rename_i hi; rw [usize_lt_len] at hi
          obtain ⟨x, hx, h1⟩ := bind_eq_ok h
          obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
          obtain ⟨_, rfl⟩ := index_eq_ok hx
          obtain ⟨hlt', rfl⟩ := index_eq_ok hy
          obtain ⟨c, hc, h3⟩ := bind_eq_ok h2
          have ec := prof_eq_ok _ _ hc
          refine Or.inl ⟨hi, ?_⟩
          rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt']
          split at h3
          · rename_i hct
            obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
            rw [ec, beq_iff_eq] at hct
            exact Or.inr ⟨by rw [hct], i1, add1_eq_ok hi1, h4⟩
          · rename_i hct
            simp only [Result.ok.injEq] at h3; subst h3
            rw [ec, beq_iff_eq] at hct
            refine Or.inl ⟨?_, rfl⟩
            intro e; simp only [Option.some.injEq] at e; exact hct e
        · rename_i hi; rw [usize_lt_len] at hi
          simp only [Result.ok.injEq] at h
          exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
    rw [this, list_eq_iff]
    simp [hl]

theorem absKE_inj : ∀ (a b : List (Usize × Bool × alloc.vec.Vec (Bool × Bool × Bool))),
    a.map absKE = b.map absKE → a = b := by
  apply List.map_injective_iff.mpr
  rintro ⟨n, b, v⟩ ⟨n', b', v'⟩ e
  simp only [absKE, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  rw [UScalar.eq_of_val_eq e1, e2, (alloc.vec.Vec.eq_iff _ _).mpr e3]

theorem class_key_eq_ok (a b : alloc.vec.Vec (Usize × Bool × alloc.vec.Vec (Bool × Bool × Bool))) {r}
    (h : cedarc_kernel.decision_path.class_key_eq a b = ok r) : r = (a.val == b.val) := by
  unfold cedarc_kernel.decision_path.class_key_eq at h
  dsimp only at h
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  split at h
  · rename_i hne
    simp only [Result.ok.injEq] at h; subst h
    rw [usize_ne_len] at hne
    simp only [Bool.false_eq_true, false_iff]; intro h; exact hne (by rw [h])
  · rename_i hne
    have hl : a.val.length = b.val.length := by
      by_contra hc; exact hne ((usize_ne_len a b).mpr hc)
    have := all_loop a.val.length (fun j => a.val[j]? = b.val[j]?)
      (cedarc_kernel.decision_path.class_key_eq_loop a b)
      (by
        intro i r h
        rw [cedarc_kernel.decision_path.class_key_eq_loop.eq_1] at h
        split at h
        · rename_i hi; rw [usize_lt_len] at hi
          obtain ⟨x, hx, h1⟩ := bind_eq_ok h
          obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
          obtain ⟨_, rfl⟩ := index_eq_ok hx
          obtain ⟨hlt', rfl⟩ := index_eq_ok hy
          refine Or.inl ⟨hi, ?_⟩
          rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt']
          generalize a.val[i.val] = x at h2
          generalize b.val[i.val] = y at h2
          obtain ⟨n, c, v⟩ := x
          obtain ⟨n', c', v'⟩ := y
          simp at h2
          split at h2
          · rename_i e1
            split at h2
            · rename_i e2
              obtain ⟨d, hd, h3⟩ := bind_eq_ok h2
              have ed := profs_eq_ok _ _ hd
              split at h3
              · rename_i hdt
                obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
                rw [ed, beq_iff_eq] at hdt
                refine Or.inr ⟨?_, i1, add1_eq_ok hi1, h4⟩
                rw [e1, e2, (alloc.vec.Vec.eq_iff _ _).mpr hdt]
              · rename_i hdt
                simp only [Result.ok.injEq] at h3; subst h3
                rw [ed, beq_iff_eq] at hdt
                refine Or.inl ⟨?_, rfl⟩
                intro e; simp only [Option.some.injEq, Prod.mk.injEq] at e
                exact hdt (by rw [e.2.2])
            · rename_i e2
              simp only [Result.ok.injEq] at h2; subst h2
              refine Or.inl ⟨?_, rfl⟩
              intro e; simp only [Option.some.injEq, Prod.mk.injEq] at e; exact e2 e.2.1
          · rename_i e1
            simp only [Result.ok.injEq] at h2; subst h2
            refine Or.inl ⟨?_, rfl⟩
            intro e; simp only [Option.some.injEq, Prod.mk.injEq] at e; exact e1 e.1
        · rename_i hi; rw [usize_lt_len] at hi
          simp only [Result.ok.injEq] at h
          exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
    rw [this, list_eq_iff]
    simp [hl]

theorem class_key_eq_rel {a b : alloc.vec.Vec (Usize × Bool × alloc.vec.Vec (Bool × Bool × Bool))}
    {a' b' : List (Nat × Bool × List (Bool × Bool × Bool))} (ha : RCK a a') (hb : RCK b b') {r}
    (h : cedarc_kernel.decision_path.class_key_eq a b = ok r) : r = (a' == b') := by
  rw [class_key_eq_ok a b h]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  rw [← ha, ← hb]
  exact ⟨fun e => by rw [e], absKE_inj _ _⟩

theorem clone_action_items_ok (x : cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item) {r}
    (h : cedarc_kernel.decision_path.clone_action_items x = ok r) : r = x := by
  obtain ⟨u, v⟩ := x
  unfold cedarc_kernel.decision_path.clone_action_items at h
  obtain ⟨u1, hu1, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq] at h2; subst h2
  rw [show u1 = u from clone_uid_ok _ _ hu1, clone_items_ok _ hv1]

theorem clone_action_class_ok (g : alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item))
    {r} (h : cedarc_kernel.decision_path.clone_action_class g = ok r) : r = g :=
  clone_loop g cedarc_kernel.decision_path.clone_action_items (fun _ _ y hy => clone_action_items_ok _ hy)
    (cedarc_kernel.decision_path.clone_action_class_loop g)
    (fun out i => by rw [cedarc_kernel.decision_path.clone_action_class_loop.eq_1]) r h

theorem action_key_class_rel :
    ClassRel cedarc_kernel.decision_path.ActionKeyClass.Insts.Cedarc_kernelIrhelpClassVecTupleUsizeBoolVecTupleBoolBoolBoolPairUidVecItem
      () RCK RAI := by
  refine ⟨fun a a' b b' r ha hb h => class_key_eq_rel ha hb h, fun k k' z hk h => ?_,
    fun x x' z hx h => ?_⟩
  · rw [clone_class_key_ok _ h]; exact hk
  · rw [clone_action_items_ok _ h]; exact hx

theorem action_class_size_rel :
    SizeRel cedarc_kernel.decision_path.ActionClassSize.Insts.Cedarc_kernelIrhelpSizeOfPairVecTupleUsizeBoolVecTupleBoolBoolBoolVecPairUidVecItem
      () (RGroup RCK RAI) (·.2.length) := by
  refine ⟨fun x x' n hx h => ?_, fun x x' z hx h => ?_⟩
  · obtain ⟨k, v⟩ := x
    change ok (alloc.vec.Vec.len v) = ok n at h
    simp only [Result.ok.injEq] at h; subst h
    simpa [alloc.vec.Vec.len] using hx.2.length_eq
  · obtain ⟨k, v⟩ := x
    change (do
      let v2 ← cedarc_kernel.decision_path.clone_class_key k
      let v3 ← cedarc_kernel.decision_path.clone_action_class v
      ok (v2, v3)) = ok z at h
    obtain ⟨v2, hv2, h1⟩ := bind_eq_ok h
    obtain ⟨v3, hv3, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    rw [clone_class_key_ok _ hv2, clone_action_class_ok _ hv3]; exact hx

theorem class_keys_rel {ps : alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item)}
    {ps' : List (EntityUID × List Item)} (hp : RAClass ps ps') {r}
    (h : cedarc_kernel.decision_path.class_keys ps = ok r) :
    List.Forall₂ RCK r.val (ps'.map fun p => classKey p.2) := by
  have hn := hp.length_eq
  refine imap_loop ps.val.length _ (by simp [hn]) RCK _ (fun out i r h => ?_) r h
  rw [cedarc_kernel.decision_path.class_keys_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨u, v⟩, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, hxe⟩ := index_eq_ok hx
    have e := hp.get hxl (by omega)
    simp only [List.get_eq_getElem, ← hxe] at e
    obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    refine Or.inl ⟨hi, _, out1, i2, ⟨by simp; omega, ?_⟩, push_eq_ok ho1, add1_eq_ok hi2, h4⟩
    simp only [List.getElem_map]; exact class_key_rel e.2 hv1
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem class_groups_rel
    {gs : alloc.vec.Vec (alloc.vec.Vec (Usize × Bool × alloc.vec.Vec (Bool × Bool × Bool)) ×
      alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item))}
    {gs' : List (List (Nat × Bool × List (Bool × Bool × Bool)) × List (EntityUID × List Item))}
    (hg : List.Forall₂ (RGroup RCK RAI) gs.val gs') {r}
    (h : cedarc_kernel.decision_path.class_groups gs = ok r) :
    List.Forall₂ RAClass r.val (gs'.map (·.2)) := by
  have hn := hg.length_eq
  refine imap_loop gs.val.length _ (by simp [hn]) RAClass _ (fun out i r h => ?_) r h
  rw [cedarc_kernel.decision_path.class_groups_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨k, v⟩, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, hxe⟩ := index_eq_ok hx
    have e := hg.get hxl (by omega)
    simp only [List.get_eq_getElem, ← hxe] at e
    obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    rw [clone_action_class_ok _ hv1] at ho1
    refine Or.inl ⟨hi, _, out1, i2, ⟨by simp; omega, ?_⟩, push_eq_ok ho1, add1_eq_ok hi2, h4⟩
    simp only [List.getElem_map]; exact e.2
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-- `class_list` refines `classList`. -/
theorem class_list_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {all : alloc.vec.Vec cedarc_kernel.tree.Item}
    {all' : List Item} (hl : List.Forall₂ RItem all.val all') {r}
    (h : cedarc_kernel.decision_path.class_list envs all = ok r) :
    List.Forall₂ RAClass r.val (classList envs' all') := by
  unfold cedarc_kernel.decision_path.class_list at h
  obtain ⟨pa, hpa, h1⟩ := bind_eq_ok h
  obtain ⟨keys, hkeys, h2⟩ := bind_eq_ok h1
  obtain ⟨gs, hgs, h3⟩ := bind_eq_ok h2
  obtain ⟨v, hv, h4⟩ := bind_eq_ok h3
  have ep := per_action_rel he hl hpa
  have ek := class_keys_rel ep hkeys
  have eg := group_by_key_rel action_key_class_rel _ ek ep hgs
  have el := largest_last_rel action_class_size_rel eg hv
  exact class_groups_rel el h4

/-! ### The items every class shares -/

theorem no_ann_ff_rel {xs : alloc.vec.Vec cedarc_kernel.types.Ann} {L : List Merged.Ann}
    (hx : RAnns xs L) {b} (h : cedarc_kernel.decision_path.no_ann_ff xs = ok b) :
    b = L.all fun a => !annFF a := by
  have hl := hx.length_eq
  refine all_rel L _ (cedarc_kernel.decision_path.no_ann_ff_loop xs) (fun i r h => ?_) h
  rw [cedarc_kernel.decision_path.no_ann_ff_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨a, ha, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok ha
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have e := hx.get hi (by omega)
    simp only [List.get_eq_getElem] at e
    have eb := ann_ff_rel e hb
    refine Or.inl ⟨by omega, ?_⟩
    split at h2
    · rename_i hbt
      simp only [Result.ok.injEq] at h2
      exact Or.inl ⟨by rw [← eb, hbt]; rfl, h2.symm⟩
    · rename_i hbt
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      exact Or.inr ⟨by rw [← eb]; simpa using hbt, i1, add1_eq_ok hi1, h3⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-- `hoistable` refines `hoistable`. -/
theorem hoistable_rel {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it') {b}
    (h : cedarc_kernel.decision_path.hoistable it = ok b) : b = hoistable it' := by
  unfold cedarc_kernel.decision_path.hoistable at h
  simp only [deref_bind] at h
  unfold hoistable
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨b0, hb0, h2⟩ := bind_eq_ok h1
  rw [no_ann_ff_rel (anns_rel hi.2.2 hv) hb0] at h2
  split at h2
  · rename_i hA
    obtain ⟨b1, hb1, h3⟩ := bind_eq_ok h2
    rw [stops_rel hi hb1] at h3
    split at h3
    · rename_i hS; simp only [Result.ok.injEq] at h3; subst h3; simp [hA, hS]
    · rename_i hS
      obtain ⟨b2, hb2, h4⟩ := bind_eq_ok h3
      rw [allow_of_rel hi hb2] at h4
      simp only [Result.ok.injEq] at h4; subst h4; simp [hA, hS]
  · rename_i hA; simp only [Result.ok.injEq] at h2; subst h2; simp [hA]

theorem permits_before_rel {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') (n : Usize) {b}
    (h : cedarc_kernel.decision_path.permits_before l n = ok b) :
    b = l'.all fun o => !allowOf o || decide (o.1 ≤ n.val) := by
  have hn := hl.length_eq
  refine all_rel l' _ (cedarc_kernel.decision_path.permits_before_loop l n) (fun i r h => ?_) h
  rw [cedarc_kernel.decision_path.permits_before_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hx
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have e := hl.get hi (by omega)
    simp only [List.get_eq_getElem] at e
    have eb := allow_of_rel e hb
    refine Or.inl ⟨by omega, ?_⟩
    split at h2
    · rename_i hbt
      split at h2
      · rename_i hle
        have hle' : l.val[i.val].pos.val ≤ n.val := hle
        obtain ⟨i3, hi3, h3⟩ := bind_eq_ok h2
        refine Or.inr ⟨?_, i3, add1_eq_ok hi3, h3⟩
        rw [← e.1]; simp [hle']
      · rename_i hle
        have hle' : ¬ l.val[i.val].pos.val ≤ n.val := hle
        simp only [Result.ok.injEq] at h2
        refine Or.inl ⟨?_, h2.symm⟩
        rw [← e.1, ← eb, hbt]; simp [hle']
    · rename_i hbt
      obtain ⟨i3, hi3, h3⟩ := bind_eq_ok h2
      refine Or.inr ⟨?_, i3, add1_eq_ok hi3, h3⟩
      rw [← eb]; simp at hbt; simp [hbt]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem permits_before_all_rel {leaves : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.tree.Item)}
    {leaves' : List (List Item)} (hL : RLeaves leaves leaves') (n : Usize) {b}
    (h : cedarc_kernel.decision_path.permits_before_all leaves n = ok b) :
    b = leaves'.all fun l => l.all fun o => !allowOf o || decide (o.1 ≤ n.val) :=
  all_vec_rel (fun (x : alloc.vec.Vec cedarc_kernel.tree.Item) (y : List Item) => List.Forall₂ RItem x.val y)
    (show List.Forall₂ _ leaves.val leaves' from hL)
    (fun v => cedarc_kernel.decision_path.permits_before v n) _
    (fun j hj hj' b hb => permits_before_rel (by have e := hL.get hj hj'; simpa using e) n hb)
    (cedarc_kernel.decision_path.permits_before_all_loop leaves n)
    (fun i => by rw [cedarc_kernel.decision_path.permits_before_all_loop.eq_1]) h

/-- `hoistable_last` refines `hoistableLast`. -/
theorem hoistable_last_rel {leaves : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.tree.Item)}
    {leaves' : List (List Item)} (hL : RLeaves leaves leaves') {it : cedarc_kernel.tree.Item}
    {it' : Item} (hi : RItem it it') {b}
    (h : cedarc_kernel.decision_path.hoistable_last leaves it = ok b) : b = hoistableLast leaves' it' := by
  unfold cedarc_kernel.decision_path.hoistable_last at h
  simp only [deref_bind] at h
  unfold hoistableLast
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨b0, hb0, h2⟩ := bind_eq_ok h1
  rw [no_ann_ff_rel (anns_rel hi.2.2 hv) hb0] at h2
  split at h2
  · rename_i hA
    obtain ⟨b1, hb1, h3⟩ := bind_eq_ok h2
    rw [stops_rel hi hb1] at h3
    split at h3
    · rename_i hS; simp only [Result.ok.injEq] at h3; subst h3; simp [hA, hS]
    · rename_i hS
      obtain ⟨b2, hb2, h4⟩ := bind_eq_ok h3
      rw [allow_of_rel hi hb2] at h4
      split at h4
      · rename_i hP
        rw [permits_before_all_rel hL _ h4, hi.1]; simp [hA, hS, hP]
      · rename_i hP
        simp only [Result.ok.injEq] at h4; subst h4; simp [hA, hS, hP]
  · rename_i hA; simp only [Result.ok.injEq] at h2; subst h2; simp [hA]

theorem code_key_rel {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it') {p}
    (h : cedarc_kernel.decision_path.code_key it = ok p) : (p.1, p.2.val) = codeKey it' := by
  unfold cedarc_kernel.decision_path.code_key at h
  simp only [deref_bind] at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq] at h2; subst h2
  simp only [codeKey]
  rw [safe_item_rel hi hb, profile_rel hi.2.2 hv]

theorem code_key_eq_ok (a b : Bool × alloc.vec.Vec (Bool × Bool × Bool)) {r}
    (h : cedarc_kernel.decision_path.code_key_eq a b = ok r) :
    r = ((a.1, a.2.val) == (b.1, b.2.val)) := by
  obtain ⟨a1, v⟩ := a
  obtain ⟨b1, w⟩ := b
  unfold cedarc_kernel.decision_path.code_key_eq at h
  simp at h
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  split at h
  · rename_i e
    rw [profs_eq_ok _ _ h]; simp [e]
  · rename_i e
    simp only [Result.ok.injEq] at h; subst h; simp [e]

theorem leaf_has_rel {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') (n : Usize) (k : Bool × alloc.vec.Vec (Bool × Bool × Bool))
    {b} (h : cedarc_kernel.decision_path.leaf_has l n k = ok b) :
    b = l'.any fun it => it.1 == n.val && codeKey it == (k.1, k.2.val) := by
  have hn := hl.length_eq
  refine any_rel l' _ (cedarc_kernel.decision_path.leaf_has_loop l n k) (fun i r h => ?_) h
  rw [cedarc_kernel.decision_path.leaf_has_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hx
    have e := hl.get hi (by omega)
    simp only [List.get_eq_getElem] at e
    refine Or.inl ⟨by omega, ?_⟩
    split at h1
    · rename_i hpos
      have hp : l'[i.val].1 = n.val := by rw [← e.1, hpos]
      obtain ⟨p, hp1, h2⟩ := bind_eq_ok h1
      obtain ⟨c, hc, h3⟩ := bind_eq_ok h2
      have ec := code_key_eq_ok _ _ hc
      rw [code_key_rel e hp1] at ec
      split at h3
      · rename_i hct
        simp only [Result.ok.injEq] at h3
        exact Or.inl ⟨by rw [← ec, hct]; simp [hp], h3.symm⟩
      · rename_i hct
        obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
        exact Or.inr ⟨by rw [← ec]; simpa [hp] using hct, i3, add1_eq_ok hi3, h4⟩
    · rename_i hpos
      have hp : l'[i.val].1 ≠ n.val := by
        rw [← e.1]; intro h; exact hpos (UScalar.eq_of_val_eq h)
      obtain ⟨i3, hi3, h2⟩ := bind_eq_ok h1
      exact Or.inr ⟨by simp [hp], i3, add1_eq_ok hi3, h2⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem in_every_leaf_rel {leaves : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.tree.Item)}
    {leaves' : List (List Item)} (hL : RLeaves leaves leaves') {a : cedarc_kernel.tree.Item}
    {a' : Item} (ha : RItem a a') {b}
    (h : cedarc_kernel.decision_path.in_every_leaf leaves a = ok b) :
    b = leaves'.all fun l => l.any fun it => it.1 == a'.1 && codeKey it == codeKey a' := by
  unfold cedarc_kernel.decision_path.in_every_leaf at h
  obtain ⟨k, hk, h1⟩ := bind_eq_ok h
  have ek := code_key_rel ha hk
  rw [← ek, ← ha.1]
  exact all_vec_rel (fun (x : alloc.vec.Vec cedarc_kernel.tree.Item) (y : List Item) => List.Forall₂ RItem x.val y)
    (show List.Forall₂ _ leaves.val leaves' from hL)
    (fun v => cedarc_kernel.decision_path.leaf_has v a.pos k) _
    (fun j hj hj' b hb => leaf_has_rel (by have e := hL.get hj hj'; simpa using e) _ k hb)
    (cedarc_kernel.decision_path.in_every_leaf_loop leaves a k)
    (fun i => by rw [cedarc_kernel.decision_path.in_every_leaf_loop.eq_1]) h1

theorem shared_in_rel {leaves : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.tree.Item)}
    {leaves' : List (List Item)} (hL : RLeaves leaves leaves')
    {all : alloc.vec.Vec cedarc_kernel.tree.Item} {all' : List Item}
    (hl : List.Forall₂ RItem all.val all') {r}
    (h : cedarc_kernel.decision_path.shared_in leaves all = ok r) :
    RPos r ((all'.filter fun a => (hoistable a || hoistableLast leaves' a) &&
      leaves'.all fun l => l.any fun it => it.1 == a.1 && codeKey it == codeKey a).map (·.1)) := by
  have hn := hl.length_eq
  have := fm_loop (fun (y : Usize) (x : Nat) => y.val = x) all'
    (fun a => if (hoistable a || hoistableLast leaves' a) &&
      leaves'.all (fun l => l.any fun it => it.1 == a.1 && codeKey it == codeKey a) then some a.1
      else none)
    (fun out i => cedarc_kernel.decision_path.shared_in_loop leaves all out i)
    (fun out i r h => ?_) _ 0#usize r [] (by simp) h
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
      filterMap_ite_map] at this
    rw [RPos, ← forall₂_val_iff]; exact this
  rw [cedarc_kernel.decision_path.shared_in_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
    have e := hl.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    have eb := hoistable_rel e hb
    refine Or.inl ⟨by omega, i3, add1_eq_ok hi3, ?_⟩
    split at ho1
    · rename_i hbt
      obtain ⟨b1, hb1, h5⟩ := bind_eq_ok ho1
      have e1 := in_every_leaf_rel hL e hb1
      split at h5
      · rename_i hie
        refine Or.inr ⟨_, _, out1, ?_, e.1, push_eq_ok h5, h4⟩
        rw [if_pos (by rw [← eb, ← e1, hbt, hie]; rfl)]
      · rename_i hie
        simp only [Result.ok.injEq] at h5; subst h5
        refine Or.inl ⟨?_, h4⟩
        simp only [Bool.not_eq_true] at hie
        rw [if_neg (by rw [← e1, hie]; simp)]
    · rename_i hbt
      obtain ⟨b1, hb1, h5⟩ := bind_eq_ok ho1
      have el := hoistable_last_rel hL e hb1
      split at h5
      · rename_i hlt
        obtain ⟨b2, hb2, h6⟩ := bind_eq_ok h5
        have e1 := in_every_leaf_rel hL e hb2
        split at h6
        · rename_i hie
          refine Or.inr ⟨_, _, out1, ?_, e.1, push_eq_ok h6, h4⟩
          rw [if_pos (by rw [← el, ← e1, hlt, hie]; simp)]
        · rename_i hie
          simp only [Result.ok.injEq] at h6; subst h6
          refine Or.inl ⟨?_, h4⟩
          simp only [Bool.not_eq_true] at hie
          rw [if_neg (by rw [← e1, hie]; simp)]
      · rename_i hlt
        simp only [Result.ok.injEq] at h5; subst h5
        refine Or.inl ⟨?_, h4⟩
        rw [if_neg (by rw [← eb, ← el]; simp at hbt hlt; simp [hbt, hlt])]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-- The tree of the items of a class split by type, with the items of its leaves as they are:
    `rawBranch` on the class `g`. -/
def rawOf (envs : List TypeEnv) (all : List Item) (g : List (EntityUID × List Item)) :
    Pass.Tree Item :=
  rawBranch splitVars (envsOf envs (g.map Prod.fst)) (classItems envs all g)

theorem class_leaves_loop_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {all : alloc.vec.Vec cedarc_kernel.tree.Item}
    {all' : List Item} (hl : List.Forall₂ RItem all.val all')
    {cs : alloc.vec.Vec (alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item))}
    {cs' : List (List (EntityUID × List Item))} (hc : List.Forall₂ RAClass cs.val cs') :
    ∀ (m : Nat) acc acc' (i : Usize) r, cs.val.length - i.val = m → RLeaves acc acc' →
      cedarc_kernel.decision_path.class_leaves_loop envs all cs acc i = ok (.Ok r) →
      RLeaves r (acc' ++ (cs'.drop i.val).flatMap fun g => leafItems (rawOf envs' all' g)) := by
  have hn := hc.length_eq
  intro m
  induction m with
  | zero =>
    intro acc acc' i r hm ha h
    rw [cedarc_kernel.decision_path.class_leaves_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]; simpa using ha
  | succ m ih =>
    intro acc acc' i r hm ha h
    rw [cedarc_kernel.decision_path.class_leaves_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨hvl, rfl⟩ := index_eq_ok hv
      have e := hc.get hvl (by omega)
      simp only [List.get_eq_getElem] at e
      obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
      obtain ⟨v2, hv2, h3⟩ := bind_eq_ok h2
      obtain ⟨v3, hv3, h4⟩ := bind_eq_ok h3
      obtain ⟨rt, hrt, h5⟩ := bind_eq_ok h4
      cases rt with
      | Ok t =>
        dsimp only at h5
        obtain ⟨acc1, hacc1, h6⟩ := bind_eq_ok h5
        obtain ⟨i2, hi2, h7⟩ := bind_eq_ok h6
        have et := raw_branch_rel (envs_of_rel he (class_uids_rel e hv1) hv2)
          (class_items_rel he hl e hv3) hrt
        have ea := leaf_items_into_rel_n (trsz t + 1) t (by omega) et ha hacc1
        have := ih acc1 _ i2 r (by have := add1_eq_ok hi2; omega) ea h7
        rw [add1_eq_ok hi2] at this
        rw [List.drop_eq_getElem_cons (by omega), List.flatMap_cons, ← List.append_assoc]
        exact this
      | Err _ => simp at h5
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem flatMap_rawOf (envs : List TypeEnv) (all : List Item) :
    ∀ cs : List (List (EntityUID × List Item)),
      (cs.map fun g => rawBranch splitVars (envsOf envs (g.map Prod.fst)) (classItems envs all g)).flatMap
        leafItems = cs.flatMap fun g => leafItems (rawOf envs all g)
  | [] => rfl
  | g :: cs => by simp [flatMap_rawOf envs all cs, rawOf]

/-- `shared_positions` refines `sharedPositions`. -/
theorem shared_positions_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {all : alloc.vec.Vec cedarc_kernel.tree.Item}
    {all' : List Item} (hl : List.Forall₂ RItem all.val all')
    {cs : alloc.vec.Vec (alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item))}
    {cs' : List (List (EntityUID × List Item))} (hc : List.Forall₂ RAClass cs.val cs') {r}
    (h : cedarc_kernel.decision_path.shared_positions envs all cs = ok (.Ok r)) :
    RPos r (sharedPositions envs' all' cs') := by
  have hn := hc.length_eq
  unfold cedarc_kernel.decision_path.shared_positions at h
  unfold sharedPositions
  dsimp only at h
  split at h
  · rename_i h2
    have h2' : cs'.length < 2 := by rw [← hn]; have := h2; rw [UScalar.lt_equiv] at this; simpa using this
    rw [if_pos h2']
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
    simp [RPos, alloc.vec.Vec.new]
  · rename_i h2
    have h2' : ¬ cs'.length < 2 := by
      rw [← hn]; intro c; apply h2; rw [UScalar.lt_equiv]; simpa using c
    rw [if_neg h2']
    obtain ⟨rl, hrl, h1⟩ := bind_eq_ok h
    cases rl with
    | Ok leaves =>
      dsimp only at h1
      obtain ⟨v, hv, h3⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
      have eL := class_leaves_loop_rel he hl hc _ _ [] 0#usize leaves rfl
        (by simp [RLeaves, alloc.vec.Vec.new]) hrl
      simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append] at eL
      rw [← flatMap_rawOf] at eL
      exact shared_in_rel eL hl hv
    | Err _ => simp at h1

/-! ### The dispatch tree -/

theorem fall_classes_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {all : alloc.vec.Vec cedarc_kernel.tree.Item}
    {all' : List Item} (hl : List.Forall₂ RItem all.val all')
    (sp : cedarc_kernel.decision_path.FallSplit) {S : List Nat} (hs : RPos sp.s S)
    {cs : alloc.vec.Vec (alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item))}
    {cs' : List (List (EntityUID × List Item))} (hc : List.Forall₂ RAClass cs.val cs') {ts}
    (h : cedarc_kernel.decision_path.fall_classes envs all sp cs = ok (.Ok ts)) :
    List.Forall₂ RTClass ts.val (cs'.map fun g => (g.map Prod.fst,
      splitFall S splitVars (envsOf envs' (g.map Prod.fst)) (classItems envs' all' g))) := by
  have hn := hc.length_eq
  refine rimap_rel _ RTClass (cedarc_kernel.decision_path.fall_classes_loop envs all sp cs)
    (fun out i r h => ?_) ts h
  rw [cedarc_kernel.decision_path.fall_classes_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    obtain ⟨hvl, rfl⟩ := index_eq_ok hv
    have e := hc.get hvl (by omega)
    simp only [List.get_eq_getElem] at e
    obtain ⟨us, hus, h2⟩ := bind_eq_ok h1
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
    obtain ⟨v2, hv2, h4⟩ := bind_eq_ok h3
    obtain ⟨rt, hrt, h5⟩ := bind_eq_ok h4
    cases rt with
    | Ok t =>
      dsimp only at h5
      obtain ⟨out1, ho1, h6⟩ := bind_eq_ok h5
      obtain ⟨i2, hi2, h7⟩ := bind_eq_ok h6
      have eu := class_uids_rel e hus
      refine Or.inl ⟨by simp; omega, _, out1, i2, ?_, push_eq_ok ho1, add1_eq_ok hi2, h7⟩
      simp only [List.getElem_map, RTClass]
      exact ⟨eu, split_fall_rel sp hs (envs_of_rel he eu hv1) (class_items_rel he hl e hv2) hrt⟩
    | Err _ => simp at h5
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
    exact Or.inr ⟨by simp; omega, h.symm⟩

theorem branch_classes_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {all : alloc.vec.Vec cedarc_kernel.tree.Item}
    {all' : List Item} (hl : List.Forall₂ RItem all.val all')
    {cs : alloc.vec.Vec (alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item))}
    {cs' : List (List (EntityUID × List Item))} (hc : List.Forall₂ RAClass cs.val cs') {ts}
    (h : cedarc_kernel.decision_path.branch_classes envs all cs = ok (.Ok ts)) :
    List.Forall₂ RTClass ts.val (cs'.map fun g => (g.map Prod.fst,
      splitBranch splitVars (envsOf envs' (g.map Prod.fst)) (classItems envs' all' g))) := by
  have hn := hc.length_eq
  refine rimap_rel _ RTClass (cedarc_kernel.decision_path.branch_classes_loop envs all cs)
    (fun out i r h => ?_) ts h
  rw [cedarc_kernel.decision_path.branch_classes_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    obtain ⟨hvl, rfl⟩ := index_eq_ok hv
    have e := hc.get hvl (by omega)
    simp only [List.get_eq_getElem] at e
    obtain ⟨us, hus, h2⟩ := bind_eq_ok h1
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
    obtain ⟨v2, hv2, h4⟩ := bind_eq_ok h3
    obtain ⟨rt, hrt, h5⟩ := bind_eq_ok h4
    cases rt with
    | Ok t =>
      dsimp only at h5
      obtain ⟨out1, ho1, h6⟩ := bind_eq_ok h5
      obtain ⟨i2, hi2, h7⟩ := bind_eq_ok h6
      have eu := class_uids_rel e hus
      refine Or.inl ⟨by simp; omega, _, out1, i2, ?_, push_eq_ok ho1, add1_eq_ok hi2, h7⟩
      simp only [List.getElem_map, RTClass]
      exact ⟨eu, split_branch_rel (envs_of_rel he eu hv1) (class_items_rel he hl e hv2) hrt⟩
    | Err _ => simp at h5
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
    exact Or.inr ⟨by simp; omega, h.symm⟩

/-- `factored_tree` refines `factoredTree`. -/
theorem factored_tree_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {all : alloc.vec.Vec cedarc_kernel.tree.Item}
    {all' : List Item} (hl : List.Forall₂ RItem all.val all') {s : alloc.vec.Vec Usize}
    {S : List Nat} (hs : RPos s S)
    {cs : alloc.vec.Vec (alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item))}
    {cs' : List (List (EntityUID × List Item))} (hc : List.Forall₂ RAClass cs.val cs') {t}
    (h : cedarc_kernel.decision_path.factored_tree envs all s cs = ok (.Ok t)) :
    RTree t (factoredTree envs' all' S cs') := by
  unfold cedarc_kernel.decision_path.factored_tree at h
  obtain ⟨hh, hhh, h1⟩ := bind_eq_ok h
  have eH := at_positions_rel true hs hl hhh
  simp only [beq_true] at eH
  obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
  rw [clone_positions_ok _ hv] at h2
  obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
  obtain ⟨v2, hv2, h4⟩ := bind_eq_ok h3
  obtain ⟨rf, hrf, h5⟩ := bind_eq_ok h4
  cases rf with
  | Ok f =>
    dsimp only at h5
    obtain ⟨rc, hrc, h6⟩ := bind_eq_ok h5
    cases rc with
    | Ok ts =>
      dsimp only at h6
      obtain ⟨v3, hv3, h7⟩ := bind_eq_ok h6
      obtain ⟨rp, hrp, h8⟩ := bind_eq_ok h7
      cases rp with
      | Ok p =>
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h8; subst h8
        have ef := phase_tree_rel he v1 (run_forbids_rel decision_phase_rel eH hv2) hrf
        have ep := phase_tree_rel he v1 (run_permits_rel decision_phase_rel eH hv3) hrp
        simp only [pin_vars_rel hv1, show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at ef ep
        have ec := fall_classes_rel he hl { s := s } hs hc hrc
        refine ⟨ef, ?_, ep, trivial⟩
        simp only [RTree]; rw [RTClasses_iff]; exact ec
      | Err _ => simp at h8
    | Err _ => simp at h6
  | Err _ => simp at h5

/-- `decision_tree` refines `decisionTree`. -/
theorem decision_tree_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {all : alloc.vec.Vec cedarc_kernel.tree.Item}
    {all' : List Item} (hl : List.Forall₂ RItem all.val all') {t}
    (h : cedarc_kernel.decision_path.decision_tree envs all = ok (.Ok t)) :
    RTree t (decisionTree envs' all') := by
  unfold cedarc_kernel.decision_path.decision_tree at h
  unfold decisionTree
  obtain ⟨cs, hcs, h1⟩ := bind_eq_ok h
  have ec := class_list_rel he hl hcs
  obtain ⟨rs, hrs, h2⟩ := bind_eq_ok h1
  cases rs with
  | Ok s =>
    have es := shared_positions_rel he hl ec hrs
    have hsl : s.val.length = (sharedPositions envs' all' (classList envs' all')).length := by
      rw [← es]; simp
    dsimp only at h2
    split at h2
    · rename_i h0
      rw [len_eq_zero] at h0
      rw [if_pos (by rw [List.isEmpty_iff, ← List.length_eq_zero_iff]; omega)]
      obtain ⟨rt, hrt, h3⟩ := bind_eq_ok h2
      cases rt with
      | Ok ts =>
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
        simp only [RTree]; rw [RTClasses_iff]; exact branch_classes_rel he hl ec hrt
      | Err _ => simp at h3
    · rename_i h0
      rw [len_eq_zero] at h0
      rw [if_neg (by rw [List.isEmpty_iff, ← List.length_eq_zero_iff]; omega)]
      exact factored_tree_rel he hl es ec h2
  | Err _ => simp at h2

/-- `lower_items` refines `DecisionPath.lowerItems`. -/
theorem decision_path_lower_items_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env}
    {envs' : List TypeEnv} (he : List.Forall₂ REnv envs.val envs')
    {its : alloc.vec.Vec cedarc_kernel.tree.Item} {its' : List Item}
    (hi : List.Forall₂ RItem its.val its') {c}
    (h : cedarc_kernel.decision_path.lower_items envs its = ok (.Ok c)) :
    RCode c (lowerItems envs' its') := by
  unfold cedarc_kernel.decision_path.lower_items at h
  obtain ⟨rt, hrt, h2⟩ := bind_eq_ok h
  cases rt with
  | Ok t =>
    dsimp only at h2
    have et := decision_tree_rel he hi hrt
    exact lower_tree_rel decision_lower_rel (cls := none) (cur := block) rfl et h2
  | Err _ => simp at h2

/-- `code_of_items` refines `DecisionPath.codeOfItems`: on items related to `its'` by `RItem`, if
    the Rust returns `Ok c`, `c` is related to `codeOfItems envs' its'`. -/
theorem decision_path_code_of_items_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env}
    {envs' : List TypeEnv} (he : List.Forall₂ REnv envs.val envs')
    {its : alloc.vec.Vec cedarc_kernel.tree.Item} {its' : List Item}
    (hi : List.Forall₂ RItem its.val its') {c}
    (h : cedarc_kernel.decision_path.code_of_items envs its = ok (.Ok c)) :
    RCode c (codeOfItems envs' its') := by
  unfold cedarc_kernel.decision_path.code_of_items at h
  obtain ⟨rc, hrc, h3⟩ := bind_eq_ok h
  cases rc with
  | Ok c1 =>
    dsimp only at h3
    obtain ⟨c2, hc2, h4⟩ := bind_eq_ok h3
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h4; subst h4
    exact merge_action_rel c1 _ _ (decision_path_lower_items_rel he hi hrc) hc2
  | Err _ => simp at h3

/-- `code_of` refines `DecisionPath.codeOf`: on policies related to `ps'` by `RPM`, if the Rust
    returns `Ok c`, `c` is related to `codeOf envs' ps'`. -/
theorem decision_path_code_of_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs')
    {ps : alloc.vec.Vec (cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr)}
    {ps' : List (Policy × Merged.MTypedExpr)} (hp : List.Forall₂ RPM ps.val ps') {c}
    (h : cedarc_kernel.decision_path.code_of envs ps = ok (.Ok c)) :
    RCode c (codeOf envs' ps') := by
  unfold cedarc_kernel.decision_path.code_of at h
  obtain ⟨ri, hri, h1⟩ := bind_eq_ok h
  cases ri with
  | Ok items =>
    dsimp only at h1
    exact decision_path_code_of_items_rel he (index_rel 0#usize hp hri) h1
  | Err _ => simp at h1

end CedarcProofs
