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
import CedarcProofs.Complete.Full.NormM
import CedarcProofs.Complete.Decision.Dedup

/-!
# Totality of `rewrite::dedup_conj`

`dedup_policy` collects the expressions already seen (`seen`): the three scopes, and for each
condition its expression and its conjuncts. The number of these expressions is at most twice the
size of the expression of the policy (`Dec.dedup_policy_spec`). `dedup_conj` then types the
rewritten policy (`typing::merged_in`), which needs the size of its expression to fit in a
`usize`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc

namespace CedarcProofs.CF
open CedarcProofs cedarc_kernel

theorem rewrite_kind_eq_spec (a : types.ConditionKind) (b : types.ConditionKind) :
    rewrite.kind_eq a b ⦃ _ => True ⦄ := by
  unfold rewrite.kind_eq; tot4
attribute [step] rewrite_kind_eq_spec

theorem rewrite_cond_eq_spec (a : types.Condition) (b : types.Condition) :
    rewrite.cond_eq a b ⦃ _ => True ⦄ := by
  unfold rewrite.cond_eq; tot4
attribute [step] rewrite_cond_eq_spec

theorem rewrite_conds_eq_loop_spec (a : alloc.vec.Vec types.Condition) (b : alloc.vec.Vec types.Condition) (i : Std.Usize) (hi : i.val ≤ a.val.length) (hab : a.val.length = b.val.length) :
    rewrite.conds_eq_loop a b i ⦃ _ => True ⦄ := by
  have := vec_len_le a
  ltot a i rewrite.conds_eq_loop.eq_1
attribute [step] rewrite_conds_eq_loop_spec

theorem rewrite_conds_eq_spec (a : alloc.vec.Vec types.Condition) (b : alloc.vec.Vec types.Condition) :
    rewrite.conds_eq a b ⦃ _ => True ⦄ := by
  unfold rewrite.conds_eq; tot4
attribute [step] rewrite_conds_eq_spec

theorem merged_in_ok (i : Usize) (p : types.Policy) (envs : alloc.vec.Vec types.Env)
    (h : polMeas p ≤ Usize.max) : typing.merged_in i p envs ⦃ _ => True ⦄ := by
  unfold typing.merged_in
  obtain ⟨⟨m, rs⟩, hr, -⟩ := spec_ok_exists (type_all_in_spec p envs h)
  rw [hr, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  exact merged_in_loop_spec i m rs _ 0#usize rfl (by simp)

/-- The bound of `dedup_conj` on the Lean policy `p`: twice the size `P` of the expression of
    `p`. It bounds the vector `seen` of `dedup_policy` (`Dec.dedup_policy_spec`), and the size of
    the expression of the rewritten policy for the typing, which is at most `P`
    (`dedupPolicy_size`). -/
def dedupMeas (p : Policy) : Nat := 2 * exprMeas p.toExpr

theorem dedup_conj_ok {p : types.Policy} {p' : Policy} (hp : RPolicy p p') (m : types.MTypedExpr)
    (envs : alloc.vec.Vec types.Env) (h : dedupMeas p' ≤ Usize.max) :
    rewrite.dedup_conj envs (p, m) ⦃ r => OkP (fun _ => True) r ⦄ := by
  unfold dedupMeas at h
  have hd := dedupPolicy_size p'
  rw [← polMeas_eq hp] at h hd
  unfold rewrite.dedup_conj
  simp only [Std.uncurry_apply_pair]
  obtain ⟨q, hq, -⟩ := spec_ok_exists (Dec.dedup_policy_spec p h)
  rw [hq, Std.bind_ok]
  have eq := dedup_policy_rel hp hq
  have hqm := polMeas_eq eq
  obtain ⟨b, hb, -⟩ := spec_ok_exists (rewrite_conds_eq_spec q.condition p.condition)
  rw [hb, Std.bind_ok]
  split
  · simp
  · obtain ⟨r, hr, -⟩ := spec_ok_exists (merged_in_ok 0#usize q envs (by omega))
    rw [hr, Std.bind_ok]
    cases r <;> simp

/-! ### `steps::full_policies` -/

/-- The bounds of `full_policy` on a Lean policy with its typing: those of `dedup_conj`, and those
    of `norm_merged` on the result of the Lean `retypeWith`. -/
def policyMeas (envs : List TypeEnv) (a : Policy × Merged.MTypedExpr) : Nat :=
  max (dedupMeas a.1) (normMergedBound (Rewrite.retypeWith envs a).1 (Rewrite.retypeWith envs a).2)

theorem full_policy_ok {envs : alloc.vec.Vec types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {p : types.Policy} {p' : Policy} (hp : RPolicy p p')
    {m : types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    (h : policyMeas envs' (p', m') ≤ Usize.max) :
    steps.full_policy envs (p, m) ⦃ r => OkP (fun _ => True) r ⦄ := by
  unfold policyMeas at h
  simp only at h
  unfold steps.full_policy
  obtain ⟨b, hb, -⟩ := okP_exists (dedup_conj_ok hp m envs (by omega))
  rw [hb, Std.bind_ok]
  dsimp only
  have eb := dedup_conj_rel .status he (a' := (p', m')) ⟨hp, hm⟩ hb
  obtain ⟨b1, b2⟩ := b
  obtain ⟨eb1, eb2⟩ := eb
  unfold steps.norm_step
  simp only [Std.uncurry_apply_pair]
  exact norm_merged_ok eb1 eb2 (by
    change normMergedBound (Rewrite.retypeWith envs' (p', m')).1 (Rewrite.retypeWith envs' (p', m')).2 ≤ Usize.max
    omega)

theorem full_policies_loop_ok {envs : alloc.vec.Vec types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {ps : alloc.vec.Vec types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms0 : alloc.vec.Vec types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms0.val ms')
    (hfit : ∀ j (h1 : j < ps'.length) (h2 : j < ms'.length), policyMeas envs' (ps'[j], ms'[j]) ≤ Usize.max) :
    ∀ (k : Nat) (ms : alloc.vec.Vec types.MTypedExpr) (out : alloc.vec.Vec (types.Policy × types.MTypedExpr))
      (i : Usize), ps.val.length - i.val = k → RFrom i.val ms ms0 → out.val.length ≤ i.val →
      steps.full_policies_loop envs ps ms out i ⦃ r => OkP (fun _ => True) r ⦄ := by
  have hpl := hp.length_eq
  have hml := hm.length_eq
  have := vec_len_le ps
  intro k
  induction k with
  | zero =>
    intro ms out i hk hf ho
    rw [steps.full_policies_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len ps := by scalar_tac
    simp [this]
  | succ k ih =>
    intro ms out i hk hf ho
    rw [steps.full_policies_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len ps := by scalar_tac
    have hlt' : i.val < ps.val.length := by scalar_tac
    simp only [hlt, ↓reduceIte]
    split
    · rename_i hms
      have hms' : i.val < ms.val.length := by scalar_tac
      rw [index_ok _ _ hlt', Std.bind_ok, clone_policy_total, Std.bind_ok]
      obtain ⟨⟨o, ms1⟩, ht, -⟩ := spec_ok_exists (normalize_take_mexpr_spec ms i hms')
      rw [ht, Std.bind_ok]
      simp only [Std.uncurry_apply_pair]
      obtain ⟨hi0, rfl, hf1⟩ := take_mexpr_from hf ht
      have ep := hp.get hlt' (by omega)
      have em := hm.get hi0 (by omega)
      simp only [List.get_eq_getElem] at ep em
      obtain ⟨pm, hpm, -⟩ := okP_exists (full_policy_ok he ep em (hfit i.val (by omega) (by omega)))
      rw [hpm, Std.bind_ok]
      dsimp only
      obtain ⟨o1, ho1, eo1⟩ := push_ok out pm (by scalar_tac)
      rw [ho1, Std.bind_ok]
      obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by scalar_tac)
      rw [hi3, Std.bind_ok]
      exact ih ms1 o1 i3 (by omega) (by rw [ei3]; exact hf1) (by rw [eo1]; simp; omega)
    · simp

end CedarcProofs.CF
