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
import CedarcProofs.Complete.Decision.Profile

/-!
# Completeness of `pays` of the decision path

`pays l grp` computes, for each group, `test_cost k grp.len()` and the running sum of the
savings of the items of the branch in execution order (`covers`). Both return `Overflow` when a
number does not fit in a `usize`. We define the measure `paysMeas L grp` on the Lean arguments: the
maximum of `3 * grp.length`, `2 * L.length` (the pairs `exec_order` builds), the number of
conjuncts of each item `saving` reads, and the sum of the savings of each group. `pays`
succeeds when `paysMeas L grp ≤ Usize.max` (`pays_complete`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.DecisionPath

namespace CedarcProofs.Dec
open CedarcProofs

/-- The maximum of a list of numbers, `0` for the empty list. -/
def lmax (l : List Nat) : Nat := l.foldr max 0

theorem le_lmax {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ lmax l := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    simp only [lmax, List.foldr_cons] at *
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem lmax_le {l : List Nat} {b : Nat} (h : lmax l ≤ b) {x : Nat} (hx : x ∈ l) : x ≤ b :=
  Nat.le_trans (le_lmax hx) h

/-- The number of conjuncts of an optional item that `saving` reads, `0` for `none`. -/
def optConj : Option Item → Nat
  | none => 0
  | some it => (conjunctsM it.2.2).length

/-- The sum of the savings of the pairs, as `covers` adds them. -/
def coversSum (xs : List (Option Item × Option Item)) : Nat :=
  (xs.map fun p => DecisionPath.saving p.1 p.2).sum

/-- The measure of `pays L grp`: `3 * grp.length` (`test_cost`), `2 * L.length` (the pairs of
    `exec_order`), the conjuncts of every item of every pair, and the sum of the savings of each
    group. -/
def paysMeas (L : List Item) (grp : List ((EntityType × List TypeEnv) × List (Option Item))) : Nat :=
  max (3 * grp.length) <| max (2 * L.length) <|
    lmax (grp.map fun g => max (coversSum (execOrder L g.2))
      (lmax ((execOrder L g.2).map fun p => max (optConj p.1) (optConj p.2))))

/-! ### Conjuncts -/

theorem mflat_into_complete_n : ∀ (n : Nat) (m : cedarc_kernel.types.MTypedExpr), msz m < n →
    ∀ {m' : Merged.MTypedExpr}, RMExpr m m' → ∀ (acc : alloc.vec.Vec cedarc_kernel.types.MTypedExpr),
      acc.val.length + (mflat m').length ≤ Usize.max →
      ∃ r, cedarc_kernel.decision_path.mflat_into m acc = ok r ∧
        r.val.length = acc.val.length + (mflat m').length
  | 0, _, h, _, _, _, _ => by omega
  | n + 1, m, hn, m', hm, acc, hb => by
    rw [cedarc_kernel.decision_path.mflat_into.eq_def]
    cases m <;> cases m' <;> simp only [RMExpr] at hm <;> simp only [msz] at hn <;> dsimp only
    all_goals first
      | (rename_i a b _ a' b' _
         simp only [mflat, List.length_append] at hb ⊢
         obtain ⟨v, hv, ev⟩ := mflat_into_complete_n n a (by omega) hm.1 acc (by omega)
         obtain ⟨v1, hv1, ev1⟩ := mflat_into_complete_n n b (by omega) hm.2.1 v (by omega)
         exact ⟨v1, by rw [hv, Std.bind_ok, hv1], by omega⟩)
      | (simp only [mflat, List.length_singleton] at hb ⊢
         obtain ⟨c, hc⟩ := clone_mexpr_total _
         obtain ⟨w, hw, ew⟩ := push_ok acc c (by omega)
         exact ⟨w, by rw [hc, Std.bind_ok, hw], by rw [ew]; simp⟩)

theorem conjuncts_m_complete {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr}
    (hm : RMExpr m m') (hb : (conjunctsM m').length ≤ Usize.max) :
    ∃ v, cedarc_kernel.decision_path.conjuncts_m m = ok v := by
  unfold cedarc_kernel.decision_path.conjuncts_m
  cases m <;> cases m' <;> simp only [RMExpr] at hm <;> dsimp only
  all_goals try exact ⟨_, rfl⟩
  rename_i p x _ p' x' _
  have hx := hm.2.1
  unfold cedarc_kernel.decision_path.conjuncts_a
  cases x <;> cases x' <;> simp only [RMExpr] at hx <;> dsimp only
  all_goals try exact ⟨_, rfl⟩
  rename_i a y _ a' y' _
  have hy := hx.2.1
  unfold cedarc_kernel.decision_path.conjuncts_r
  cases y <;> cases y' <;> simp only [RMExpr] at hy <;> dsimp only
  all_goals try exact ⟨_, rfl⟩
  rename_i r c _ r' c' _
  simp only [conjunctsM, List.length_cons] at hb
  unfold cedarc_kernel.decision_path.conj4
  obtain ⟨c1, hc1⟩ := clone_mexpr_total p
  obtain ⟨c2, hc2⟩ := clone_mexpr_total a
  obtain ⟨c3, hc3⟩ := clone_mexpr_total r
  obtain ⟨w1, hw1, ew1⟩ := push_ok (alloc.vec.Vec.new cedarc_kernel.types.MTypedExpr) c1
    (by simp; omega)
  obtain ⟨w2, hw2, ew2⟩ := push_ok w1 c2 (by rw [ew1]; simp; omega)
  obtain ⟨w3, hw3, ew3⟩ := push_ok w2 c3 (by rw [ew2, ew1]; simp; omega)
  obtain ⟨v, hv, -⟩ := mflat_into_complete_n (msz c + 1) c (by omega) hy.2.1 w3
    (by rw [ew3, ew2, ew1]; simp; omega)
  exact ⟨v, by rw [hc1, Std.bind_ok, hw1, Std.bind_ok, hc2, Std.bind_ok, hw2, Std.bind_ok, hc3,
    Std.bind_ok, hw3, Std.bind_ok, hv]⟩

theorem kept_conj_complete {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it')
    (hb : (conjunctsM it'.2.2).length ≤ Usize.max) :
    ∃ v, cedarc_kernel.decision_path.kept_conj it = ok v ∧ v.val = keptConj it' := by
  suffices h : ∃ v, cedarc_kernel.decision_path.kept_conj it = ok v from
    let ⟨v, hv⟩ := h; ⟨v, hv, kept_conj_rel hi hv⟩
  unfold cedarc_kernel.decision_path.kept_conj
  simp only [deref_bind]
  obtain ⟨cs, hcs⟩ := conjuncts_m_complete hi.2.2 hb
  rw [hcs, Std.bind_ok]
  have := vec_len_le cs
  have key : ∀ (out : alloc.vec.Vec Bool) (i : Usize), out.val.length ≤ i.val →
      ∃ v, cedarc_kernel.decision_path.kept_conj_loop cs out i = ok v := by
    intro out i ho
    have h := (show cedarc_kernel.decision_path.kept_conj_loop cs out i ⦃ _ => True ⦄ by
      loop_tot_out cs i out cedarc_kernel.decision_path.kept_conj_loop.eq_1)
    obtain ⟨v, hv, -⟩ := spec_ok_exists h
    exact ⟨v, hv⟩
  exact key _ _ (by simp)

theorem saved_loop_spec (ko ks : alloc.vec.Vec Bool) (n i : Usize) (hn : n.val ≤ i.val) :
    cedarc_kernel.decision_path.saved_loop ko ks n i ⦃ _ => True ⦄ := by
  have := vec_len_le ko
  induction hm : ko.val.length - i.val generalizing n i with
  | zero =>
    rw [cedarc_kernel.decision_path.saved_loop.eq_1]
    split
    · exfalso; simp_all; scalar_tac
    · simp
  | succ k ih =>
    rw [cedarc_kernel.decision_path.saved_loop.eq_1]
    split
    · dsimp only
      split
      · tot3
      · simp
    · simp

theorem saving_complete {o s : Option cedarc_kernel.tree.Item} {o' s' : Option Item}
    (ho : ROpt RItem o o') (hs : ROpt RItem s s') (hbo : optConj o' ≤ Usize.max)
    (hbs : optConj s' ≤ Usize.max) (hb : DecisionPath.saving o' s' ≤ Usize.max) :
    ∃ n, cedarc_kernel.decision_path.saving o s = ok (.Ok n) := by
  unfold cedarc_kernel.decision_path.saving
  cases o <;> cases o' <;> simp only [ROpt] at ho
  · exact ⟨_, rfl⟩
  rename_i x x'
  cases s <;> cases s' <;> simp only [ROpt] at hs
  · exact ⟨_, rfl⟩
  rename_i y y'
  dsimp only
  obtain ⟨v, hv, ev⟩ := kept_conj_complete ho hbo
  obtain ⟨v1, hv1, ev1⟩ := kept_conj_complete hs hbs
  obtain ⟨k, hk, -⟩ := spec_ok_exists (saved_loop_spec v v1 0#usize 0#usize (by simp))
  have ek := saved_rel v v1 hk
  simp only [cedarc_kernel.decision_path.saved]
  rw [hv, Std.bind_ok, hv1, Std.bind_ok, hk, Std.bind_ok]
  simp only [DecisionPath.saving] at hb
  rw [← ev, ← ev1, ← ek] at hb
  obtain ⟨q, hq, eq⟩ := UScalar.div_spec core.num.Usize.MAX (y := 3#usize) (by simp)
  rw [hq, Std.bind_ok]
  have eq' : q.val = Usize.max / 3 := by rw [eq]; simp
  have hnot : ¬ k > q := by
    intro h; have : q.val < k.val := h; omega
  simp only [hnot, ↓reduceIte]
  obtain ⟨p, hp, -⟩ := spec_ok_exists (Usize.mul_spec (x := 3#usize) (y := k) (by simp; omega))
  rw [hp, Std.bind_ok]; exact ⟨_, rfl⟩

/-! ### `covers`, `exec_order`, `test_cost` and `pays` -/

theorem coversSum_drop (xs : List (Option Item × Option Item)) (i : Nat) (h : i < xs.length) :
    coversSum (xs.drop i) = DecisionPath.saving xs[i].1 xs[i].2 + coversSum (xs.drop (i + 1)) := by
  unfold coversSum
  rw [List.drop_eq_getElem_cons h, List.map_cons, List.sum_cons]

theorem covers_loop_complete (tc : Usize)
    {xs : alloc.vec.Vec (Option cedarc_kernel.tree.Item × Option cedarc_kernel.tree.Item)}
    {xs' : List (Option Item × Option Item)} (hx : List.Forall₂ RPair xs.val xs')
    (hc : ∀ p ∈ xs', optConj p.1 ≤ Usize.max ∧ optConj p.2 ≤ Usize.max) :
    ∀ (acc i : Usize), acc.val + coversSum (xs'.drop i.val) ≤ Usize.max →
      ∃ b, cedarc_kernel.decision_path.covers_loop tc xs acc i = ok (.Ok b) := by
  have hn := hx.length_eq
  have hxl := vec_len_le xs
  intro acc i hb
  induction hm : xs.val.length - i.val generalizing acc i with
  | zero =>
    rw [cedarc_kernel.decision_path.covers_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    rw [ite_eq_right this]; exact ⟨_, rfl⟩
  | succ k ih =>
    rw [cedarc_kernel.decision_path.covers_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    rw [ite_eq_left hlt]
    have hlt' : i.val < xs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    rw [index_ok _ _ hlt', Std.bind_ok]
    have e := hx.get hlt' (by omega)
    simp only [List.get_eq_getElem] at e
    have hm' : xs'[i.val] ∈ xs' := List.getElem_mem _
    rw [coversSum_drop _ _ (by omega)] at hb
    generalize hp : xs.val[i.val] = p at e ⊢
    obtain ⟨o, o1⟩ := p
    obtain ⟨n, hn1⟩ := saving_complete e.1 e.2 (hc _ hm').1 (hc _ hm').2 (by omega)
    have en := saving_rel e.1 e.2 hn1
    simp only at hn1
    simp only [Aeneas.Std.uncurry]
    rw [hn1, Std.bind_ok]
    dsimp only
    obtain ⟨q, hq, eq⟩ := spec_ok_exists (Usize.sub_spec (x := core.num.Usize.MAX) (y := n)
      (by simp; scalar_tac))
    rw [hq, Std.bind_ok]
    have hnot : ¬ acc > q := by
      intro h; have : q.val < acc.val := h; simp at eq; omega
    simp only [hnot, ↓reduceIte]
    obtain ⟨a1, ha1, ea1⟩ := spec_ok_exists (Usize.add_spec (x := acc) (y := n) (by omega))
    rw [ha1, Std.bind_ok]
    obtain ⟨b0, hb0, -⟩ := spec_ok_exists (show cedarc_kernel.decision_path.is_none_item o ⦃ _ => True ⦄ by
      unfold cedarc_kernel.decision_path.is_none_item; cases o <;> simp)
    rw [hb0, Std.bind_ok]
    obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by omega)
    have hrec := ih a1 i3 (by rw [ea1, ei3]; omega) (by omega)
    split
    · rw [hi3, Std.bind_ok]; exact hrec
    · split
      · rw [hi3, Std.bind_ok]; exact hrec
      · exact ⟨_, rfl⟩

theorem exec_with_effect_loop_spec (a : Bool) (ll : alloc.vec.Vec cedarc_kernel.tree.Item)
    (l : alloc.vec.Vec (Option cedarc_kernel.tree.Item))
    (out : alloc.vec.Vec (Option cedarc_kernel.tree.Item × Option cedarc_kernel.tree.Item))
    (i : Usize) (hb : out.val.length + (ll.val.length - i.val) ≤ Usize.max) :
    cedarc_kernel.decision_path.exec_with_effect_loop a ll l out i
      ⦃ r => r.val.length ≤ out.val.length + (ll.val.length - i.val) ⦄ := by
  have := vec_len_le ll
  induction hm : ll.val.length - i.val generalizing out i with
  | zero =>
    rw [cedarc_kernel.decision_path.exec_with_effect_loop.eq_1]
    split
    · exfalso; simp_all; scalar_tac
    · simp
  | succ k ih =>
    rw [cedarc_kernel.decision_path.exec_with_effect_loop.eq_1]
    split
    · dsimp only
      split
      · rename_i h1 h2
        have h1' : i.val < ll.val.length := by simp_all
        have h2' : i.val < l.val.length := by simp_all
        rw [index_ok _ _ h1', Std.bind_ok]
        obtain ⟨b, hb', -⟩ := spec_ok_exists (allow_of_spec ll.val[i.val])
        rw [hb', Std.bind_ok]
        obtain ⟨i4, hi4, ei4⟩ := add1_ok i (by omega)
        split
        · obtain ⟨c, hc, -⟩ := spec_ok_exists (clone_item_spec ll.val[i.val])
          rw [hc, Std.bind_ok, index_ok _ _ h2', Std.bind_ok]
          obtain ⟨c1, hc1⟩ : ∃ c1, cedarc_kernel.decision_path.clone_opt_item l.val[i.val] = ok c1 := by
            unfold cedarc_kernel.decision_path.clone_opt_item
            cases l.val[i.val] with
            | none => exact ⟨_, rfl⟩
            | some it =>
              obtain ⟨c, hc, -⟩ := spec_ok_exists (clone_item_spec it)
              exact ⟨_, by simp only [hc, Std.bind_ok]; rfl⟩
          rw [hc1, Std.bind_ok]
          obtain ⟨o1, ho1, eo1⟩ := push_ok out (some c, c1) (by omega)
          rw [ho1, Std.bind_ok, hi4, Std.bind_ok]
          refine WP.spec_mono (ih o1 i4 (by rw [eo1, ei4]; simp; omega) (by omega)) ?_
          intro r hr; rw [eo1] at hr; simp at hr; omega
        · rw [Std.bind_ok, hi4, Std.bind_ok]
          refine WP.spec_mono (ih out i4 (by omega) (by omega)) ?_
          intro r hr; omega
      · simp
    · simp

theorem exec_order_complete (ll : alloc.vec.Vec cedarc_kernel.tree.Item)
    (l : alloc.vec.Vec (Option cedarc_kernel.tree.Item)) (hb : 2 * ll.val.length ≤ Usize.max) :
    ∃ r, cedarc_kernel.decision_path.exec_order ll l = ok r := by
  unfold cedarc_kernel.decision_path.exec_order cedarc_kernel.decision_path.exec_with_effect
  obtain ⟨v, hv, ev⟩ := spec_ok_exists (exec_with_effect_loop_spec false ll l (alloc.vec.Vec.new _)
    0#usize (by simp only [vec_new_val, List.length_nil]; omega))
  rw [hv, Std.bind_ok]
  simp at ev
  obtain ⟨r, hr, -⟩ := spec_ok_exists (exec_with_effect_loop_spec true ll l v 0#usize (by simp; omega))
  exact ⟨r, hr⟩

theorem test_cost_complete (k n : Usize) (hk : k.val < n.val) (hn : 3 * n.val ≤ Usize.max) :
    ∃ c, cedarc_kernel.irhelp.test_cost k n = ok (.Ok c) := by
  unfold cedarc_kernel.irhelp.test_cost cedarc_kernel.irhelp.pred cedarc_kernel.irhelp.min_succ
  have hn0 : n ≠ 0#usize := by intro h; subst h; simp at hk
  simp only [hn0, ↓reduceIte]
  obtain ⟨p, hp, ep⟩ := spec_ok_exists (Usize.sub_spec (x := n) (y := 1#usize) (by simp; omega))
  rw [hp, Std.bind_ok]
  simp at ep
  have key : ∀ m : Usize, m.val ≤ n.val → ∃ c, (do
      let i1 ← core.num.Usize.MAX / 3#usize
      if m > i1 then ok (core.result.Result.Err cedarc_kernel.err.CompileErr.Overflow)
      else do
        let i2 ← 3#usize * m
        ok (core.result.Result.Ok i2)) = ok (core.result.Result.Ok c) := by
    intro m hm
    obtain ⟨q, hq, eq⟩ := UScalar.div_spec core.num.Usize.MAX (y := 3#usize) (by simp)
    rw [hq, Std.bind_ok]
    have eq' : q.val = Usize.max / 3 := by rw [eq]; simp
    have hnot : ¬ m > q := by intro h; have : q.val < m.val := h; omega
    simp only [hnot, ↓reduceIte]
    obtain ⟨r, hr, -⟩ := spec_ok_exists (Usize.mul_spec (x := 3#usize) (y := m) (by simp; omega))
    rw [hr, Std.bind_ok]; exact ⟨_, rfl⟩
  split
  · obtain ⟨m, hm, em⟩ := add1_ok k (by scalar_tac)
    rw [hm, Std.bind_ok]
    rename_i h; have : k.val < p.val := h
    exact key m (by omega)
  · rw [Std.bind_ok]; exact key p (by omega)

theorem pays_loop_complete {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l')
    {grp : alloc.vec.Vec ((cedarc_kernel.types.Name × alloc.vec.Vec cedarc_kernel.types.Env) ×
      alloc.vec.Vec (Option cedarc_kernel.tree.Item))}
    {grp' : List ((EntityType × List TypeEnv) × List (Option Item))}
    (hg : List.Forall₂ RGrp grp.val grp') (hb : paysMeas l' grp' ≤ Usize.max) :
    ∀ k : Usize, ∃ b, cedarc_kernel.decision_path.pays_loop l grp k = ok (.Ok b) := by
  have hn := hg.length_eq
  have hln := hl.length_eq
  have hgl := vec_len_le grp
  simp only [paysMeas, Nat.max_le] at hb
  obtain ⟨hb1, hb2, hb3⟩ := hb
  intro k
  induction hm : grp.val.length - k.val generalizing k with
  | zero =>
    rw [cedarc_kernel.decision_path.pays_loop.eq_1]
    have : ¬ k < alloc.vec.Vec.len grp := by rw [usize_lt_len]; omega
    rw [ite_eq_right this]; exact ⟨_, rfl⟩
  | succ j ih =>
    rw [cedarc_kernel.decision_path.pays_loop.eq_1]
    have hlt : k < alloc.vec.Vec.len grp := by rw [usize_lt_len]; omega
    rw [ite_eq_left hlt]
    have hlt' : k.val < grp.val.length := by rw [usize_lt_len] at hlt; exact hlt
    obtain ⟨c, hc⟩ := test_cost_complete k (alloc.vec.Vec.len grp) (by simpa using hlt')
      (by simp; omega)
    dsimp only
    rw [hc, Std.bind_ok]
    dsimp only
    rw [index_ok _ _ hlt', Std.bind_ok]
    have e := hg.get hlt' (by omega)
    simp only [List.get_eq_getElem] at e
    have hmem : grp'[k.val] ∈ grp' := List.getElem_mem _
    have hg3 := lmax_le hb3 (List.mem_map_of_mem (f := fun g => max (coversSum (execOrder l' g.2))
      (lmax ((execOrder l' g.2).map fun p => max (optConj p.1) (optConj p.2)))) hmem)
    simp only [Nat.max_le] at hg3
    generalize hq : grp.val[k.val] = q at e ⊢
    obtain ⟨⟨nm, ge⟩, v⟩ := q
    simp only [Aeneas.Std.uncurry]
    obtain ⟨v1, hv1⟩ := exec_order_complete l v (by omega)
    rw [hv1, Std.bind_ok]
    have ex := exec_order_rel hl e.2 hv1
    obtain ⟨r1, hr1⟩ := covers_loop_complete c ex
      (fun p hp => by
        have := lmax_le hg3.2 (List.mem_map_of_mem (f := fun p => max (optConj p.1) (optConj p.2)) hp)
        simp only [Nat.max_le] at this; exact this)
      0#usize 0#usize (by simpa using hg3.1)
    simp only [cedarc_kernel.decision_path.covers] at *
    rw [hr1, Std.bind_ok]
    dsimp only
    split
    · obtain ⟨k1, hk1, ek1⟩ := add1_ok k (by omega)
      rw [hk1, Std.bind_ok]
      exact ih k1 (by omega)
    · exact ⟨_, rfl⟩

/-- `pays l grp` succeeds when `paysMeas` of the Lean arguments fits in a `usize`. -/
theorem pays_complete {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l')
    {grp : alloc.vec.Vec ((cedarc_kernel.types.Name × alloc.vec.Vec cedarc_kernel.types.Env) ×
      alloc.vec.Vec (Option cedarc_kernel.tree.Item))}
    {grp' : List ((EntityType × List TypeEnv) × List (Option Item))}
    (hg : List.Forall₂ RGrp grp.val grp') (hb : paysMeas l' grp' ≤ Usize.max) :
    ∃ b, cedarc_kernel.decision_path.pays l grp = ok (.Ok b) :=
  pays_loop_complete hl hg hb 0#usize

end CedarcProofs.Dec
