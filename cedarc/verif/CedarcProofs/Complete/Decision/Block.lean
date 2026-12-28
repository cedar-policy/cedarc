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
import CedarcProofs.Complete.Decision.Classes
import CedarcProofs.Total.Eq

/-!
# Totality of `structure.decision_block`

`decision_block it` (a helper of the full part) returns on every item: it reads the annotations
of the typing (`stops`, `safe_item`, `compiler.is_true`) and copies typings into the code
(`peel`, by induction on the typing). This is a local copy (`Complete/Defs.lean`) of the
totality that the full part proves; it closes `DecisionBlockTotal`.
-/

open Aeneas Aeneas.Std Result
open cedarc_kernel

namespace CedarcProofs.Dec
open CedarcProofs

@[step] theorem fold_b_spec (m : types.MTypedExpr) : compiler.fold_b m ⦃ _ => True ⦄ := by
  unfold compiler.fold_b; tot2

@[step] theorem fold_b_is_spec (m : types.MTypedExpr) (b : Bool) :
    compiler.fold_b_is m b ⦃ _ => True ⦄ := by
  unfold compiler.fold_b_is; tot2

@[step] theorem is_true_spec (m : types.MTypedExpr) : compiler.is_true m ⦃ _ => True ⦄ := by
  unfold compiler.is_true
  cases m with
  | Lit p a => cases p <;> tot2
  | _ => tot2

@[step] theorem stop_spec (b : Bool) : structure.stop b ⦃ _ => True ⦄ := by
  unfold structure.stop; tot2

@[step] theorem apply_tail_spec (t : structure.Tail) (m : types.MTypedExpr) :
    structure.apply_tail t m ⦃ _ => True ⦄ := by
  unfold structure.apply_tail
  cases t with
  | Res k => unfold structure.handled_res; tot2
  | Stop b => unfold structure.handled_stop; tot2

theorem peel_total_n (t : structure.Tail) : ∀ (n : Nat) (m : types.MTypedExpr), msz m < n →
    ∃ c, structure.peel t m = ok c
  | 0, _, h => by omega
  | n + 1, m, hn => by
    rw [structure.peel.eq_def]
    cases m with
    | And ml mr a =>
      simp only [msz] at hn
      obtain ⟨b, hb, -⟩ := spec_ok_exists (is_true_spec ml)
      obtain ⟨c, hc⟩ := peel_total_n t n mr (by omega)
      dsimp only
      rw [hb, Std.bind_ok]
      split
      · exact ⟨c, hc⟩
      · obtain ⟨b1, hb1, -⟩ := spec_ok_exists (safe_anns_spec ml)
        rw [hb1, Std.bind_ok]
        split
        · obtain ⟨me, hme⟩ := clone_mexpr_total ml
          rw [hme, Std.bind_ok]
          simp only [alloc.rc.Rc.new, Std.bind_ok]
          rw [hc, Std.bind_ok]; exact ⟨_, rfl⟩
        · obtain ⟨c1, hc1, -⟩ := spec_ok_exists (apply_tail_spec t (.And ml mr a))
          exact ⟨c1, hc1⟩
    | _ =>
      dsimp only
      obtain ⟨c1, hc1, -⟩ := spec_ok_exists (apply_tail_spec t _)
      exact ⟨c1, hc1⟩

/-- `structure.decision_block` returns on every item. -/
theorem decision_block_total : DecisionBlockTotal := by
  intro it
  unfold structure.decision_block
  obtain ⟨b, hb, -⟩ := spec_ok_exists (stops_spec it)
  rw [hb, Std.bind_ok]
  split
  · obtain ⟨b1, hb1, -⟩ := spec_ok_exists (allow_of_spec it)
    obtain ⟨c, hc, -⟩ := spec_ok_exists (stop_spec b1)
    exact ⟨c, by rw [hb1, Std.bind_ok, hc]⟩
  · obtain ⟨b1, hb1, -⟩ := spec_ok_exists (safe_item_spec it)
    rw [hb1, Std.bind_ok]
    obtain ⟨b2, hb2, -⟩ := spec_ok_exists (allow_of_spec it)
    split
    · obtain ⟨c, hc, -⟩ := spec_ok_exists (stop_spec b2)
      simp only [rc_clone_bind]
      rw [hb2, Std.bind_ok, hc, Std.bind_ok]; exact ⟨_, rfl⟩
    · rw [hb2, Std.bind_ok]
      simp only [deref_bind]
      exact peel_total_n _ (msz it.typing + 1) _ (by omega)

/-! ### `rewrite.drop_dom` -/

@[step] theorem kind_eq_spec (a b : types.ConditionKind) : rewrite.kind_eq a b ⦃ _ => True ⦄ := by
  unfold rewrite.kind_eq; cases a <;> cases b <;> simp

@[step] theorem cond_eq_spec (a b : types.Condition) : rewrite.cond_eq a b ⦃ _ => True ⦄ := by
  unfold rewrite.cond_eq; tot2

theorem mem_cond_loop_spec (c : types.Condition) (l : alloc.vec.Vec types.Condition) (i : Usize) :
    rewrite.mem_cond_loop c l i ⦃ _ => True ⦄ := by
  loop_tot l i rewrite.mem_cond_loop.eq_1

attribute [step] mem_cond_loop_spec

theorem conds_sub_loop_spec (q p : alloc.vec.Vec types.Condition) (i : Usize) :
    rewrite.conds_sub_loop q p i ⦃ _ => True ⦄ := by
  loop_tot q i rewrite.conds_sub_loop.eq_1

attribute [step] conds_sub_loop_spec

@[step] theorem effect_eq_spec (a b : types.Effect) : rewrite.effect_eq a b ⦃ _ => True ⦄ := by
  unfold rewrite.effect_eq; cases a <;> cases b <;> simp

@[step] theorem scope_eq_spec (a b : types.Scope) : rewrite.scope_eq a b ⦃ _ => True ⦄ := by
  unfold rewrite.scope_eq; cases a <;> cases b <;> tot2

@[step] theorem action_scope_eq_spec (a b : types.ActionScope) :
    rewrite.action_scope_eq a b ⦃ _ => True ⦄ := by
  unfold rewrite.action_scope_eq; cases a <;> cases b <;> tot2

@[step] theorem dominates_spec (q p : types.Policy) : rewrite.dominates q p ⦃ _ => True ⦄ := by
  unfold rewrite.dominates; tot2

theorem dominated_before_loop_spec (its : alloc.vec.Vec tree.Item) (i j : Usize)
    (hi : i.val < its.val.length) : rewrite.dominated_before_loop its i j ⦃ _ => True ⦄ := by
  induction hm : i.val - j.val generalizing j with
  | zero =>
    rw [rewrite.dominated_before_loop.eq_1]
    have : ¬ j < i := by intro h; have : j.val < i.val := h; omega
    rw [ite_eq_right this]; simp
  | succ k ih =>
    rw [rewrite.dominated_before_loop.eq_1]
    have hlt : j < i := by have : j.val < i.val := by omega
                           exact this
    rw [ite_eq_left hlt]
    have hj : j.val < its.val.length := by have : j.val < i.val := hlt; omega
    rw [index_ok _ _ hj, Std.bind_ok, index_ok _ _ hi]
    simp only [deref_bind, Std.bind_ok]
    obtain ⟨b, hb, -⟩ := spec_ok_exists (dominates_spec its.val[j.val].policy its.val[i.val].policy)
    rw [hb, Std.bind_ok]
    split
    · simp
    · obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by have := vec_len_le its; omega)
      rw [hj1, Std.bind_ok]; exact ih j1 (by omega)

theorem drop_dom_total (its : alloc.vec.Vec tree.Item) : ∃ r, rewrite.drop_dom its = ok r := by
  unfold rewrite.drop_dom
  have := vec_len_le its
  have key : ∀ (out : alloc.vec.Vec tree.Item) (i : Usize), out.val.length ≤ i.val →
      ∃ r, rewrite.drop_dom_loop its out i = ok r := by
    intro out i ho
    induction hm : its.val.length - i.val generalizing out i with
    | zero =>
      rw [rewrite.drop_dom_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len its := by rw [usize_lt_len]; omega
      rw [ite_eq_right this]; exact ⟨_, rfl⟩
    | succ k ih =>
      rw [rewrite.drop_dom_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len its := by rw [usize_lt_len]; omega
      rw [ite_eq_left hlt]
      have hlt' : i.val < its.val.length := by rw [usize_lt_len] at hlt; exact hlt
      obtain ⟨b, hb, -⟩ := spec_ok_exists (dominated_before_loop_spec its i 0#usize hlt')
      simp only [rewrite.dominated_before]
      rw [hb, Std.bind_ok]
      obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
      split
      · rw [Std.bind_ok, hi2, Std.bind_ok]; exact ih out i2 (by omega) (by omega)
      · rw [index_ok _ _ hlt', Std.bind_ok]
        obtain ⟨c, hc, -⟩ := spec_ok_exists (clone_item_spec its.val[i.val])
        obtain ⟨o1, ho1, eo1⟩ := push_ok out c (by omega)
        rw [hc, Std.bind_ok, ho1, Std.bind_ok, hi2, Std.bind_ok]
        exact ih o1 i2 (by rw [eo1, ei2]; simp; omega) (by omega)
  exact key _ _ (by simp)

end CedarcProofs.Dec
