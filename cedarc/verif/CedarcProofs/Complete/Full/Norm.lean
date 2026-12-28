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
import CedarcProofs.Complete.Full.Cost

/-!
# Totality of `normalize::norm_merged`

The re-association of the conditions (`rassoc_policy`, `rassoc_policy_m`) and the cut after the
safe prefix (`policy_cut`, `split_policy`, `split_policy_m`). The sums of `cost_e` and `occ_e` are
bounded by `exprBound` (`Complete/Full/Cost.lean`) of a sub-expression of a condition body; the
vectors of conjuncts (`spine_list`) are no longer than `xsz` of the body plus one; the counter of
`spine_safe` is the first component of the Lean `spineSafe` of the related typing.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc

namespace CedarcProofs.CF
open CedarcProofs cedarc_kernel

@[step] theorem clone_condition_kind_spec' (x : types.ConditionKind) :
    clone.clone_condition_kind x ⦃ r => r = x ⦄ := by rw [clone_condition_kind_total]; simp
@[step] theorem clone_condition_spec' (x : types.Condition) :
    clone.clone_condition x ⦃ r => r = x ⦄ := by rw [clone_condition_total]; simp

theorem normalize_is_unless_spec (k : types.ConditionKind) :
    normalize.is_unless k ⦃ _ => True ⦄ := by
  unfold normalize.is_unless; tot4
attribute [step] normalize_is_unless_spec

theorem spine_list_ok_n : ∀ (n : Nat) (b : types.Expr), xsz b < n → xsz b + 1 ≤ Usize.max →
    normalize.spine_list b ⦃ r => 1 ≤ r.val.length ∧ r.val.length ≤ xsz b + 1 ∧ ∀ y ∈ r.val, xsz y ≤ xsz b ⦄ := by
  intro n
  induction n with
  | zero => intro b h; omega
  | succ n ih =>
    intro b hn hb
    rw [normalize.spine_list.eq_def]
    cases b
    case And a c =>
      simp only [xsz] at hn hb ⊢
      have hia := ih a (by omega) (by omega)
      tot4
      refine ⟨by omega, fun y hy => ?_⟩
      rcases hy with hy | rfl
      · have := ‹∀ y ∈ _, xsz y ≤ xsz a› y hy; omega
      · omega
    all_goals tot4

theorem normalize_spine_list_spec (b : types.Expr) (hb : xsz b + 1 ≤ Usize.max) :
    normalize.spine_list b ⦃ r => 1 ≤ r.val.length ∧ r.val.length ≤ xsz b + 1 ∧ ∀ y ∈ r.val, xsz y ≤ xsz b ⦄ :=
  spine_list_ok_n (xsz b + 1) b (by omega) hb
attribute [step] normalize_spine_list_spec

theorem normalize_rassoc_count_spec (i : Std.Usize) (b : types.Expr) (hb : xsz b + 1 ≤ Usize.max) :
    normalize.rassoc_count i b ⦃ r => r.val ≤ xsz b + 1 ⦄ := by
  unfold normalize.rassoc_count; tot4
attribute [step] normalize_rassoc_count_spec

theorem normalize_merged_not_slim_spec (s : types.Slim) :
    normalize.merged_not_slim s ⦃ _ => True ⦄ := by
  unfold normalize.merged_not_slim; tot4
attribute [step] normalize_merged_not_slim_spec

theorem normalize_not_ann_spec (a : types.Ann) :
    normalize.not_ann a ⦃ _ => True ⦄ := by
  unfold normalize.not_ann; tot4
attribute [step] normalize_not_ann_spec

theorem normalize_not_anns_loop_spec (a : alloc.vec.Vec types.Ann) (out : alloc.vec.Vec types.Ann) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ a.val.length) :
    normalize.not_anns_loop a out i ⦃ r => r.val.length ≤ out.val.length + (a.val.length - i.val) ⦄ := by
  have := vec_len_le a
  ltot a i normalize.not_anns_loop.eq_1 out
attribute [step] normalize_not_anns_loop_spec

theorem normalize_not_anns_spec (a : alloc.vec.Vec types.Ann) :
    normalize.not_anns a ⦃ _ => True ⦄ := by
  unfold normalize.not_anns; simp only [alloc.vec.Vec.with_capacity]; tot4
attribute [step] normalize_not_anns_spec

theorem normalize_not_m_spec (a : types.MTypedExpr) :
    normalize.not_m a ⦃ _ => True ⦄ := by
  unfold normalize.not_m; tot4
attribute [step] normalize_not_m_spec

theorem normalize_conj_any_loop_spec (l : alloc.vec.Vec types.Expr) (lo : Std.Usize) (j : Std.Usize) (acc : types.Expr)
    (hj : j.val ≤ l.val.length) :
    normalize.conj_any_loop l lo j acc ⦃ _ => True ⦄ := by
  induction hm : j.val generalizing j acc with
  | zero =>
    rw [normalize.conj_any_loop.eq_1]
    have : ¬ (j > lo) := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ k ih =>
    rw [normalize.conj_any_loop.eq_1]
    split
    · tot4
    · simp
attribute [step] normalize_conj_any_loop_spec

theorem normalize_conj_any_spec (l : alloc.vec.Vec types.Expr) (lo : Std.Usize) (h : 1 ≤ l.val.length) :
    normalize.conj_any l lo ⦃ _ => True ⦄ := by
  unfold normalize.conj_any; tot4
attribute [step] normalize_conj_any_spec

theorem normalize_fold_and_loop_spec (l : alloc.vec.Vec types.Expr) (hi : Std.Usize) (acc : types.Expr) (j : Std.Usize) (hhi : hi.val ≤ l.val.length) :
    normalize.fold_and_loop l hi acc j ⦃ _ => True ⦄ := by
  induction hm : hi.val - j.val generalizing j acc with
  | zero =>
    rw [normalize.fold_and_loop.eq_1]
    have : ¬ (j < hi) := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ k ih =>
    rw [normalize.fold_and_loop.eq_1]
    have : j < hi := by scalar_tac
    simp only [this, ↓reduceIte]
    tot4
attribute [step] normalize_fold_and_loop_spec

theorem normalize_fold_and_spec (l : alloc.vec.Vec types.Expr) (hi : Std.Usize) (h : 1 ≤ l.val.length) (hhi : hi.val ≤ l.val.length) :
    normalize.fold_and l hi ⦃ _ => True ⦄ := by
  unfold normalize.fold_and; tot4
attribute [step] normalize_fold_and_spec

theorem normalize_rassoc_at_spec (i : Std.Usize) (b : types.Expr) (hb : xsz b + 1 ≤ Usize.max) :
    normalize.rassoc_at i b ⦃ _ => True ⦄ := by
  unfold normalize.rassoc_at; tot4
attribute [step] normalize_rassoc_at_spec

theorem normalize_split_policy_loop_spec (k : Std.Usize) (cs : alloc.vec.Vec types.Condition) (out : alloc.vec.Vec types.Condition) (i : Std.Usize) (ho_out : out.val.length ≤ i.val) (hi : i.val ≤ cs.val.length) (hb : ∀ c ∈ cs.val, xsz c.body + 1 ≤ Usize.max) :
    normalize.split_policy_loop k cs out i ⦃ r => r.val.length ≤ out.val.length + (cs.val.length - i.val) ⦄ := by
  have := vec_len_le cs
  ltot cs i normalize.split_policy_loop.eq_1 out
attribute [step] normalize_split_policy_loop_spec

@[step] theorem with_conditions_spec (p : types.Policy) (cs : alloc.vec.Vec types.Condition) :
    clone.with_conditions p cs ⦃ _ => True ⦄ := by rw [with_conditions_total]; simp

theorem normalize_split_policy_spec (k : Std.Usize) (p : types.Policy) (hb : ∀ c ∈ p.condition.val, xsz c.body + 1 ≤ Usize.max) :
    normalize.split_policy k p ⦃ _ => True ⦄ := by
  unfold normalize.split_policy; tot4
attribute [step] normalize_split_policy_spec

theorem normalize_first_body_of_spec (n : Std.Usize) (mc : types.MTypedExpr) :
    normalize.first_body_of n mc ⦃ _ => True ⦄ := by
  unfold normalize.first_body_of; tot4
attribute [step] normalize_first_body_of_spec

theorem normalize_and_right_spec (m : types.MTypedExpr) :
    normalize.and_right m ⦃ _ => True ⦄ := by
  unfold normalize.and_right; tot4
attribute [step] normalize_and_right_spec

theorem normalize_first_body_m_spec (p : types.Policy) (m : types.MTypedExpr) :
    normalize.first_body_m p m ⦃ _ => True ⦄ := by
  unfold normalize.first_body_m; tot4
attribute [step] normalize_first_body_m_spec

theorem normalize_worth_e_spec (x : types.Expr) :
    normalize.worth_e x ⦃ _ => True ⦄ := by
  unfold normalize.worth_e; tot4
attribute [step] normalize_worth_e_spec

theorem normalize_take_mexpr_spec (ms : alloc.vec.Vec types.MTypedExpr) (i : Std.Usize) (h : i.val < ms.val.length) :
    normalize.take_mexpr ms i ⦃ _ ms1 => ms1.val.length = ms.val.length ⦄ := by
  unfold normalize.take_mexpr; tot4
attribute [step] normalize_take_mexpr_spec

/-! ### The functions that can return `Err` -/

theorem left_child_ok (x : types.Expr) :
    normalize.left_child_e x ⦃ o => ∀ a, o = some a → xsz a < xsz x ⦄ := by
  rw [normalize.left_child_e.eq_def]
  cases x with
  | Set xs | Call _ xs =>
    dsimp only
    split
    · have h0 : 0 < xs.val.length := by scalar_tac
      have := xsum_lt (List.getElem_mem h0)
      rw [index_ok _ 0#usize (by simpa using h0), Std.bind_ok]
      simp only [WP.spec_ok, Option.some.injEq]
      rintro a rfl
      simp [xsz, xvsz_eq]; omega
    · simp
  | Record axs =>
    dsimp only
    split
    · have h0 : 0 < axs.val.length := by scalar_tac
      rw [index_ok _ 0#usize (by simpa using h0), Std.bind_ok]
      have hm := List.getElem_mem h0
      rcases heq : axs.val[0] with ⟨n, y⟩
      rw [heq] at hm
      have := xasum_lt hm
      simp only [Std.uncurry, WP.spec_ok, Option.some.injEq]
      rintro a rfl
      simp [xsz, xavsz_eq, heq]; omega
    · simp
  | Ite _ _ _ => simp [xsz]; omega
  | _ => simp [xsz]

section
variable (B : Nat) (hB : 12 * B + 4 ≤ Usize.max)
include hB

theorem occurs_later_loop_ok (s : types.Expr) (l : alloc.vec.Vec types.Expr)
    (hl : ∀ z ∈ l.val, xsz z ≤ B) (i : Usize) (hi : i.val ≤ l.val.length) :
    normalize.occurs_later_loop s l i ⦃ r => OkP (fun _ => True) r ⦄ := by
  have := vec_len_le l
  have hocc := fun z (hz : xsz z ≤ B) => occ_e_ok s z (by unfold exprBound; omega)
  ltot l i normalize.occurs_later_loop.eq_1

theorem cand_here_ok (s : types.Expr) (l : alloc.vec.Vec types.Expr) (fr : Usize)
    (hs : xsz s ≤ B) (hl : ∀ z ∈ l.val, xsz z ≤ B) :
    normalize.cand_here s l fr ⦃ r => OkP (fun _ => True) r ⦄ := by
  unfold normalize.cand_here
  have hc := cost_e_ok s (by unfold exprBound; omega)
  have ho : ∀ fr, fr.val ≤ l.val.length → normalize.occurs_later s l fr ⦃ r => OkP (fun _ => True) r ⦄ :=
    fun fr h => occurs_later_loop_ok B hB s l hl fr h
  obtain ⟨b, hb, -⟩ := spec_ok_exists (normalize_worth_e_spec s)
  rw [hb, Std.bind_ok]
  split
  · obtain ⟨c, hc1, -⟩ := okP_exists hc
    rw [hc1, Std.bind_ok]
    dsimp only
    split
    · by_cases hfr : fr.val ≤ l.val.length
      · exact ho fr hfr
      · unfold normalize.occurs_later
        rw [normalize.occurs_later_loop.eq_1]
        have : ¬ fr < alloc.vec.Vec.len l := by scalar_tac
        simp [this]
    · simp
  · simp

theorem cand_e_ok (l : alloc.vec.Vec types.Expr) (fr : Usize) (hl : ∀ z ∈ l.val, xsz z ≤ B) :
    ∀ (n : Nat) (y : types.Expr), xsz y < n → xsz y ≤ B →
      normalize.cand_e y l fr ⦃ r => OkP (fun _ => True) r ⦄ := by
  intro n
  induction n with
  | zero => intro y h; omega
  | succ n ih =>
    intro y hn hy
    rw [normalize.cand_e.eq_1]
    obtain ⟨b, hb, -⟩ := okP_exists (cand_here_ok B hB y l fr hy hl)
    rw [hb, Std.bind_ok]
    dsimp only
    split
    · simp
    · obtain ⟨o, ho, hoa⟩ := spec_ok_exists (left_child_ok y)
      rw [ho, Std.bind_ok]
      cases o with
      | none => simp
      | some a =>
        have := hoa a rfl
        exact ih a (by omega) (by omega)

theorem share_idx_loop_ok (l : alloc.vec.Vec types.Expr) (hl : ∀ z ∈ l.val, xsz z ≤ B)
    (i : Usize) (hi : i.val ≤ l.val.length) :
    normalize.share_idx_loop l i ⦃ r => OkP (fun _ => True) r ⦄ := by
  have := vec_len_le l
  have hc := fun fr y (hy : xsz y ≤ B) => cand_e_ok B hB l fr hl (xsz y + 1) y (by omega) hy
  ltot l i normalize.share_idx_loop.eq_1

theorem rassoc_body_ok (b : types.Expr) (hb : xsz b ≤ B) :
    normalize.rassoc_body b ⦃ r => OkP (fun _ => True) r ⦄ := by
  unfold normalize.rassoc_body
  obtain ⟨l, hl, h1, h2, h3⟩ := spec_ok_exists (normalize_spine_list_spec b (by omega))
  rw [hl, Std.bind_ok]
  obtain ⟨o, ho, -⟩ := okP_exists (show normalize.share_idx l ⦃ r => OkP (fun _ => True) r ⦄ by
    unfold normalize.share_idx
    exact share_idx_loop_ok B hB l (fun z hz => le_trans (h3 z hz) hb) _ (by simp))
  rw [ho, Std.bind_ok]
  have := normalize_rassoc_at_spec
  cases o <;> tot4

theorem rassoc_body_n_ok (b : types.Expr) (hb : xsz b ≤ B) :
    normalize.rassoc_body_n b ⦃ r => OkP (fun n => n.val ≤ xsz b + 1) r ⦄ := by
  unfold normalize.rassoc_body_n
  obtain ⟨l, hl, h1, h2, h3⟩ := spec_ok_exists (normalize_spine_list_spec b (by omega))
  rw [hl, Std.bind_ok]
  obtain ⟨o, ho, -⟩ := okP_exists (show normalize.share_idx l ⦃ r => OkP (fun _ => True) r ⦄ by
    unfold normalize.share_idx
    exact share_idx_loop_ok B hB l (fun z hz => le_trans (h3 z hz) hb) _ (by simp))
  rw [ho, Std.bind_ok]
  have := fun i => normalize_rassoc_count_spec i b (by omega)
  cases o <;> tot4

theorem rassoc_conditions_loop_ok (cs : alloc.vec.Vec types.Condition)
    (hc : ∀ c ∈ cs.val, xsz c.body ≤ B) (out : alloc.vec.Vec types.Condition) (i : Usize)
    (ho : out.val.length ≤ i.val) (hi : i.val ≤ cs.val.length) :
    normalize.rassoc_conditions_loop cs out i ⦃ r => OkP (fun _ => True) r ⦄ := by
  have := vec_len_le cs
  have hr := fun b (hb : xsz b ≤ B) => rassoc_body_ok B hB b hb
  ltot cs i normalize.rassoc_conditions_loop.eq_1 out

theorem rassoc_cond_fs_loop_ok (cs : alloc.vec.Vec types.Condition)
    (hc : ∀ c ∈ cs.val, xsz c.body ≤ B) (out : alloc.vec.Vec normalize.CondF) (i : Usize)
    (ho : out.val.length ≤ i.val) (hi : i.val ≤ cs.val.length) (hout : ∀ f ∈ out.val, f.n.val ≤ B + 1) :
    normalize.rassoc_cond_fs_loop cs out i ⦃ r => OkP (fun r => ∀ f ∈ r.val, f.n.val ≤ B + 1) r ⦄ := by
  have := vec_len_le cs
  induction hm : cs.val.length - i.val generalizing out i with
  | zero =>
    rw [normalize.rassoc_cond_fs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len cs := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, okP_ok]; exact hout
  | succ k ih =>
    rw [normalize.rassoc_cond_fs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len cs := by scalar_tac
    have hlt' : i.val < cs.val.length := by scalar_tac
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    have hcb := hc _ (List.getElem_mem hlt')
    obtain ⟨n, hn, hnb⟩ := okP_exists (rassoc_body_n_ok B hB _ hcb)
    rw [hn, Std.bind_ok]
    dsimp only
    obtain ⟨u, hu, -⟩ := spec_ok_exists (normalize_is_unless_spec cs.val[i.val].kind)
    rw [hu, Std.bind_ok]
    obtain ⟨o1, ho1, eo1⟩ := push_ok out ({ «unless» := u, n } : normalize.CondF) (by scalar_tac)
    rw [ho1, Std.bind_ok]
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by scalar_tac)
    rw [hi2, Std.bind_ok]
    refine ih o1 i2 (by rw [eo1]; simp; omega) (by omega) ?_ (by omega)
    intro f hf
    rw [eo1] at hf
    rcases List.mem_append.1 hf with hf | hf
    · exact hout f hf
    · simp at hf; subst hf; simp only; omega

theorem rassoc_policy_ok (p : types.Policy) (hc : ∀ c ∈ p.condition.val, xsz c.body ≤ B) :
    normalize.rassoc_policy p ⦃ r => OkP (fun _ => True) r ⦄ := by
  unfold normalize.rassoc_policy
  obtain ⟨cs, hcs, -⟩ := okP_exists (show normalize.rassoc_conditions p.condition ⦃ r => OkP (fun _ => True) r ⦄ by
    unfold normalize.rassoc_conditions
    exact rassoc_conditions_loop_ok B hB p.condition hc _ _ (by simp) (by simp))
  rw [hcs, Std.bind_ok]
  tot4

theorem rassoc_cond_fs_ok (cs : alloc.vec.Vec types.Condition) (hc : ∀ c ∈ cs.val, xsz c.body ≤ B) :
    normalize.rassoc_cond_fs cs ⦃ r => OkP (fun r => ∀ f ∈ r.val, f.n.val ≤ B + 1) r ⦄ := by
  unfold normalize.rassoc_cond_fs
  exact rassoc_cond_fs_loop_ok B hB cs hc _ _ (by simp) (by simp) (by simp)

end

/-! ### `spine_safe` -/

theorem spine_safe_ok_n : ∀ (n : Nat) (m : types.MTypedExpr), msz m < n → ∀ {m' : Merged.MTypedExpr},
    RMExpr m m' → (Normalize.spineSafe m').1 ≤ Usize.max →
    normalize.spine_safe m ⦃ r => OkP (fun _ => True) r ⦄ := by
  intro n
  induction n with
  | zero => intro m h; omega
  | succ n ih =>
    intro m hn m' hm hb
    have hm0 := hm
    rw [normalize.spine_safe.eq_def]
    cases m <;> cases m' <;> simp only [RMExpr] at hm0
    case And.and a b an a' b' an' =>
      dsimp only
      simp only [msz] at hn
      simp only [Normalize.spineSafe] at hb
      have hsa : (Normalize.spineSafe a').1 + 1 ≤ Usize.max := by split at hb <;> simpa using hb
      obtain ⟨r1, hr1, -⟩ := okP_exists (ih a (by omega) hm0.1 (by omega))
      have e1 := spine_safe_rel hm0.1 hr1
      rw [hr1, Std.bind_ok]
      dsimp only
      obtain ⟨x1, x2⟩ := r1
      simp only [Std.uncurry_apply_pair]
      have e1' := congrArg Prod.fst e1
      simp only at e1'
      obtain ⟨k, hk, -⟩ := okP_exists (compiler_add_nat_spec x1 1#usize (by simp; omega))
      rw [hk, Std.bind_ok]
      dsimp only
      tot4
    all_goals tot4

theorem cut_idx_ok {m : types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    (hb : (Normalize.spineSafe m').1 ≤ Usize.max) :
    normalize.cut_idx m ⦃ r => OkP (fun _ => True) r ⦄ := by
  unfold normalize.cut_idx
  obtain ⟨r, hr, -⟩ := okP_exists (spine_safe_ok_n (msz m + 1) m (by omega) hm hb)
  rw [hr, Std.bind_ok]
  dsimp only
  obtain ⟨x1, x2⟩ := r
  simp only [Std.uncurry_apply_pair]
  tot4

/-- The first component of `spineSafe` at the typing of the first body of `p`, or `0`. -/
def cutMeas (p : Policy) (m : Merged.MTypedExpr) : Nat :=
  match Normalize.firstBodyM p m with
  | some b => (Normalize.spineSafe b).1
  | none => 0

theorem policy_cut_ok {p : types.Policy} {p' : Policy} (hp : RPolicy p p')
    {m : types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    (hb : cutMeas p' m' ≤ Usize.max) :
    normalize.policy_cut p m ⦃ r => OkP (fun _ => True) r ⦄ := by
  unfold normalize.policy_cut
  dsimp only
  split
  · simp
  · have h0 : 0 < p.condition.val.length := by scalar_tac
    rw [index_ok _ 0#usize (by simpa using h0), Std.bind_ok]
    split
    · obtain ⟨o, ho, -⟩ := spec_ok_exists (normalize_first_body_m_spec p m)
      rw [ho, Std.bind_ok]
      have eo := first_body_m_rel hp hm ho
      cases o with
      | none => simp
      | some b =>
        cases hfb : Normalize.firstBodyM p' m' <;> rw [hfb] at eo <;> simp only [ROptM] at eo
        unfold cutMeas at hb; rw [hfb] at hb
        exact cut_idx_ok eo hb
    · simp

end CedarcProofs.CF
