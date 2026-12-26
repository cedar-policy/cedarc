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

import CedarcProofs.Structure
import CedarcProofs.Typing
import CedarcSpec.Exec.Cost

/-!
# The cost model of the split of the full path

Refinement of `kernel/src/cost.rs` against `CedarcSpec/Exec/Cost.lean:51-76`. The Rust
`pays_full l grp` reads the groups of `splitTree` in place: it is `paysFull L (grp.map Prod.fst)`
(`pays_full_rel`). `skippedSum L envs` is the sum of `paysFull` for one group; `paysFull_iff`
writes `paysFull` as a statement on the indices of the groups, the form of the Rust loop.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace CedarcProofs

open Cedarc Cedarc.IR Cedarc.Pass

theorem scope_ff_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env')
    {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p') {b}
    (h : cedarc_kernel.cost.scope_ff env p = ok b) : b = scopeFF env' p' := by
  obtain ⟨_, _, hps, _, hrs, _⟩ := hp
  unfold cedarc_kernel.cost.scope_ff at h
  unfold scopeFF
  obtain ⟨e, he0, h1⟩ := bind_eq_ok h
  obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
  obtain ⟨b1, hb1, h3⟩ := bind_eq_ok h2
  have ep : RExpr e p'.principalScope.toExpr := by
    unfold cedarc_kernel.policy.principal_scope_to_expr at he0
    simpa [principalScope_toExpr, absVar] using scope_to_expr_rel hps _ he0
  rw [is_ff_rel (type_in_rel he ep ho) hb1] at h3
  split at h3
  · rename_i hF
    simp only [Result.ok.injEq] at h3; subst h3
    simp [hF]
  · rename_i hF
    obtain ⟨e1, he1, h4⟩ := bind_eq_ok h3
    obtain ⟨o1, ho1, h5⟩ := bind_eq_ok h4
    have er : RExpr e1 p'.resourceScope.toExpr := by
      unfold cedarc_kernel.policy.resource_scope_to_expr at he1
      simpa [resourceScope_toExpr, absVar] using scope_to_expr_rel hrs _ he1
    rw [is_ff_rel (type_in_rel he er ho1) h5]
    simp [hF]

/-- `live_for` refines `Pass.liveFor`. -/
theorem live_for_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {it : cedarc_kernel.tree.Item} {it' : Item}
    (hi : RItem it it') {b} (h : cedarc_kernel.cost.live_for envs it = ok b) :
    b = liveFor envs' it' := by
  have hl := he.length_eq
  have := any_rel envs' (fun env => !scopeFF env it'.2.1) (cedarc_kernel.cost.live_for_loop envs it)
    (fun i r h => ?_) h
  · rw [this, liveFor, Bool.eq_iff_iff]; simp
  rw [cedarc_kernel.cost.live_for_loop.eq_1] at h
  split at h
  · rename_i hk; rw [usize_lt_len] at hk
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hx
    simp only [deref_bind] at h1
    obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
    have ee := he.get hk (by omega)
    simp only [List.get_eq_getElem] at ee
    have e := scope_ff_rel ee hi.2.1 hb1
    refine Or.inl ⟨by omega, ?_⟩
    split at h2
    · rename_i hc
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      exact Or.inr ⟨by rw [← e]; simpa using hc, i1, add1_eq_ok hi1, h3⟩
    · rename_i hc
      simp only [Result.ok.injEq] at h2
      exact Or.inl ⟨by rw [← e]; simpa using hc, h2.symm⟩
  · rename_i hk; rw [usize_lt_len] at hk
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-- `block_min` refines `Pass.blockMin`. -/
theorem block_min_rel {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it') {r}
    (h : cedarc_kernel.cost.block_min it = ok r) : r.val = blockMin it' := by
  unfold cedarc_kernel.cost.block_min at h
  simp only [deref_bind] at h
  unfold blockMin
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [needs_handler_rel false hi.2.1 hb] at h1
  split at h1
  · rename_i hN
    obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
    rw [safe_anns_rel hi.2.2 hb1] at h2
    split at h2 <;> rename_i hS <;> simp only [Result.ok.injEq] at h2 <;> subst h2 <;> simp [hN, hS]
  · rename_i hN
    simp only [Result.ok.injEq] at h1; subst h1
    simp [hN]

/-- The steps of the blocks that a group with the environments `envs` skips (`paysFull`). -/
def skippedSum (L : List Item) (envs : List TypeEnv) : Nat :=
  ((L.filter fun it => !liveFor envs it).map blockMin).sum

theorem skipped_cost_loop_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Item} (hl : List.Forall₂ RItem l.val l') :
    ∀ (n : Nat) (sum i : Usize) r, l.val.length - i.val = n →
      cedarc_kernel.cost.skipped_cost_loop l envs sum i = ok (.Ok r) →
      r.val = sum.val + skippedSum (l'.drop i.val) envs' := by
  have hn := hl.length_eq
  intro n
  induction n with
  | zero =>
    intro sum i r hm h
    rw [cedarc_kernel.cost.skipped_cost_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]; simp [skippedSum]
  | succ n ih =>
    intro sum i r hm h
    rw [cedarc_kernel.cost.skipped_cost_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hx
      have ei := hl.get hi (by omega)
      simp only [List.get_eq_getElem] at ei
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      rw [live_for_rel he ei hb] at h2
      rw [List.drop_eq_getElem_cons (by omega : i.val < l'.length)]
      split at h2
      · rename_i hL
        obtain ⟨i3, hi3, h3⟩ := bind_eq_ok h2
        have e3 := add1_eq_ok hi3
        rw [ih sum i3 r (by omega) h3, e3]
        simp only [skippedSum, List.filter_cons, hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · rename_i hL
        obtain ⟨b1, hb1, h3⟩ := bind_eq_ok h2
        obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
        split at h4
        · simp at h4
        · obtain ⟨sum1, hs1, h5⟩ := bind_eq_ok h4
          obtain ⟨i4, hi4, h6⟩ := bind_eq_ok h5
          have e4 := add1_eq_ok hi4
          rw [ih sum1 i4 r (by omega) h6, e4, add_eq_ok' hs1, block_min_rel ei hb1]
          have hL' : (!liveFor envs' l'[i.val]) = true := by simpa using hL
          simp only [skippedSum, List.filter_cons, hL', ↓reduceIte, List.map_cons, List.sum_cons]
          omega
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]; simp [skippedSum]

/-- `skipped_cost` computes the steps of the blocks a group skips. -/
theorem skipped_cost_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Item} (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.cost.skipped_cost l envs = ok (.Ok r)) : r.val = skippedSum l' envs' := by
  have := skipped_cost_loop_rel he hl _ 0#usize 0#usize r rfl h
  simpa using this

theorem paysFull_iff (L : List Item) (gs : List (EntityType × List TypeEnv)) :
    paysFull L gs = true ↔ ∀ j (hj : j < gs.length), testCost j gs.length ≤ skippedSum L gs[j].2 := by
  unfold paysFull skippedSum
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    have hm := List.getElem_mem (l := gs.zipIdx) (by simpa using hj)
    have := h _ hm
    simpa [List.getElem_zipIdx] using this
  · intro h x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_zipIdx] at hj
    simpa [List.getElem_zipIdx] using h j hj

theorem pays_full_loop_rel {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l')
    {grp : alloc.vec.Vec ((cedarc_kernel.types.Name × alloc.vec.Vec cedarc_kernel.types.Env) ×
      alloc.vec.Vec (Option cedarc_kernel.tree.Item))}
    {grp' : List ((EntityType × List TypeEnv) × List (Option Item))}
    (hg : List.Forall₂ RGrp grp.val grp') :
    ∀ (n : Nat) (k : Usize) b, grp.val.length - k.val = n →
      cedarc_kernel.cost.pays_full_loop l grp k = ok (.Ok b) →
      (b = true ↔ ∀ j (hj : j < grp'.length), k.val ≤ j →
        testCost j grp'.length ≤ skippedSum l' grp'[j].1.2) := by
  have hn := hg.length_eq
  intro n
  induction n with
  | zero =>
    intro k b hm h
    rw [cedarc_kernel.cost.pays_full_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      simp only [true_iff]
      intro j hj hkj; omega
  | succ n ih =>
    intro k b hm h
    rw [cedarc_kernel.cost.pays_full_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk
      obtain ⟨r, hr, h1⟩ := bind_eq_ok h
      cases r with
      | Err e => simp at h1
      | Ok c =>
        have ec := test_cost_rel _ _ hr
        rw [len_val, hn] at ec
        dsimp only at h1
        obtain ⟨⟨⟨nm, v⟩, its⟩, hx, h2⟩ := bind_eq_ok h1
        obtain ⟨_, hxe⟩ := index_eq_ok hx
        have eg := hg.get hk (by omega)
        simp only [List.get_eq_getElem, ← hxe] at eg
        obtain ⟨r1, hr1, h3⟩ := bind_eq_ok h2
        cases r1 with
        | Err e => simp at h3
        | Ok s =>
          have es := skipped_cost_rel eg.1.2 hl hr1
          dsimp only at h3
          split at h3
          · rename_i hcs
            have hcs' : c.val ≤ s.val := hcs
            obtain ⟨k1, hk1, h4⟩ := bind_eq_ok h3
            have e1 := add1_eq_ok hk1
            rw [ih k1 b (by omega) h4, e1]
            constructor
            · intro hall j hj hkj
              rcases Nat.lt_or_eq_of_le hkj with hlt | heq
              · exact hall j hj (by omega)
              · subst heq; rw [← ec, ← es]; exact hcs'
            · intro hall j hj hkj; exact hall j hj (by omega)
          · rename_i hcs
            have hcs' : ¬ c.val ≤ s.val := hcs
            simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
            simp only [Bool.false_eq_true, false_iff, not_forall]
            refine ⟨k.val, by omega, Nat.le_refl _, ?_⟩
            rw [← ec, ← es]; exact hcs'
    · rename_i hk; rw [usize_lt_len] at hk; omega

/-- `pays_full` refines `Pass.paysFull` on the environment groups of the groups `grp`. -/
theorem pays_full_rel {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l')
    {grp : alloc.vec.Vec ((cedarc_kernel.types.Name × alloc.vec.Vec cedarc_kernel.types.Env) ×
      alloc.vec.Vec (Option cedarc_kernel.tree.Item))}
    {grp' : List ((EntityType × List TypeEnv) × List (Option Item))}
    (hg : List.Forall₂ RGrp grp.val grp') {b}
    (h : cedarc_kernel.cost.pays_full l grp = ok (.Ok b)) : b = paysFull l' (grp'.map Prod.fst) := by
  have := pays_full_loop_rel hl hg _ 0#usize b rfl h
  apply Bool.eq_iff_iff.mpr
  rw [this, paysFull_iff]
  simp only [List.length_map, List.getElem_map]
  constructor
  · intro hall j hj; exact hall j hj (Nat.zero_le _)
  · intro hall j hj _; exact hall j hj

end CedarcProofs
