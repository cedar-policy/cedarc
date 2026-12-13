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

import KernelProofs.Schedule
import KernelProofs.ActionHolds
import CedarcSpec.Exec.Structure

/-!
# The blocks of the full and the decision program

Refinement of `kernel/src/structure.rs` against `CedarcSpec/Exec/Structure.lean:64-188`. The
function argument `tail` of `Pass.peel` is the Rust data `Tail`; `LTail t` is the Lean function
it stands for (`handledRes k` or `DecisionPath.handledStop allow`). `annSafe` and `safeAnns` are
proved in `NormalizeM.lean` (`ann_safe_rel`, `safe_anns_rel`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace KernelProofs

open Cedarc Cedarc.IR Cedarc.Pass

/-! ### Loops over a vector that stop at the first `false` -/

/-- A loop that returns `false` at the first index where `f` returns `false`, and `true` at the
    end, computes `L.all p` when `f` computes `p` on related elements. -/
theorem all_vec_rel {α β : Type} (R : α → β → Prop) {xs : alloc.vec.Vec α} {L : List β}
    (hx : List.Forall₂ R xs.val L) (f : α → Aeneas.Std.Result Bool) (p : β → Bool)
    (hf : ∀ j (hj : j < xs.val.length) (hj' : j < L.length) b, f xs.val[j] = ok b → b = p L[j])
    (Lp : Usize → Aeneas.Std.Result Bool)
    (hL : ∀ i, Lp i = if i < alloc.vec.Vec.len xs then (do
        let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) xs i
        let b ← f a
        if b then (do let i2 ← i + 1#usize; Lp i2) else ok false) else ok true)
    {r} (h : Lp 0#usize = ok r) : r = L.all p := by
  have hl := hx.length_eq
  refine all_rel L p Lp (fun i r h => ?_) h
  rw [hL] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨a, ha, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok ha
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have e := hf _ hi (by omega) b hb
    refine Or.inl ⟨by omega, ?_⟩
    split at h2
    · rename_i hb1
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      exact Or.inr ⟨by rw [← e]; exact hb1, i1, add1_eq_ok hi1, h3⟩
    · rename_i hb1
      simp only [Result.ok.injEq] at h2
      exact Or.inl ⟨by rw [← e]; simpa using hb1, h2.symm⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-! ### Policies -/

theorem clone_conditions_ok (cs : alloc.vec.Vec cedarc_kernel.types.Condition) {r}
    (h : cedarc_kernel.clone.clone_conditions cs = ok r) : r = cs :=
  clone_loop cs cedarc_kernel.clone.clone_condition (fun j _ y hy => clone_condition_ok _ _ hy)
    (cedarc_kernel.clone.clone_conditions_loop cs)
    (fun out i => by rw [cedarc_kernel.clone.clone_conditions_loop.eq_1]) r h

theorem scope_only_rel {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p') {b}
    (h : cedarc_kernel.structure.scope_only p = ok b) : b = scopeOnly p' := by
  obtain ⟨_, _, _, has, _, hcs⟩ := hp
  have hl := hcs.length_eq
  unfold cedarc_kernel.structure.scope_only at h
  unfold scopeOnly
  dsimp only at h
  by_cases h0 : p.condition.len = 0#usize
  · rw [if_pos h0] at h
    rw [usize_eq_iff, len_val] at h0
    have hc : p'.condition = [] := List.eq_nil_of_length_eq_zero
      (by have : (0#usize : Usize).val = 0 := rfl; omega)
    rw [hc]
    cases hs : p.action_scope <;> cases hs' : p'.actionScope <;> rw [hs, hs'] at has <;>
      simp only [RActionScope] at has <;> rw [hs] at h <;> simp only [Result.ok.injEq] at h <;>
      subst h <;> simp
  · rw [if_neg h0] at h
    rw [usize_eq_iff, len_val] at h0
    simp only [Result.ok.injEq] at h; subst h
    cases hc : p'.condition with
    | nil => rw [hc] at hl; have : (0#usize : Usize).val = 0 := rfl; rw [List.length_nil] at hl; omega
    | cons _ _ => simp

theorem drop_action_rel {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p') {q}
    (h : cedarc_kernel.structure.drop_action p = ok q) : RPolicy q (dropAction p') := by
  unfold cedarc_kernel.structure.drop_action at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨e, he, h2⟩ := bind_eq_ok h1
  obtain ⟨s, hs, h3⟩ := bind_eq_ok h2
  obtain ⟨s1, hs1, h4⟩ := bind_eq_ok h3
  obtain ⟨v1, hv1, h5⟩ := bind_eq_ok h4
  simp only [Result.ok.injEq] at h5; subst h5
  rw [clone_bytes_ok _ _ hv, clone_effect_ok _ _ he, clone_scope_ok _ _ hs, clone_scope_ok _ _ hs1,
    clone_conditions_ok _ hv1]
  obtain ⟨h1, h2, h3, _, h5, h6⟩ := hp
  exact ⟨h1, h2, h3, by simp [RActionScope, RScope, dropAction], h5, h6⟩

theorem needs_handler_rel (decided : Bool) {p : cedarc_kernel.types.Policy} {p' : Policy}
    (hp : RPolicy p p') {b} (h : cedarc_kernel.structure.needs_handler decided p = ok b) :
    b = needsHandler decided p' := by
  unfold cedarc_kernel.structure.needs_handler at h
  unfold needsHandler
  cases decided
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨c, hc, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    rw [scope_only_rel hp hc]; simp
  · simp only [↓reduceIte] at h ⊢
    obtain ⟨q, hq, h1⟩ := bind_eq_ok h
    obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    rw [scope_only_rel (drop_action_rel hp hq) hc]; simp

/-! ### `peel` and its tails -/

/-- The Lean function the Rust `Tail` stands for. -/
def LTail : cedarc_kernel.structure.Tail → (Merged.MTypedExpr → Code)
  | .Res k => handledRes k.val
  | .Stop allow => DecisionPath.handledStop allow

theorem stop_rel (allow : Bool) {c} (h : cedarc_kernel.structure.stop allow = ok c) :
    RCode c (DecisionPath.stop allow) := by
  unfold cedarc_kernel.structure.stop at h
  cases allow <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h <;> subst h <;>
    simp [DecisionPath.stop, RCode]

theorem handled_res_rel (k : Usize)
    {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {c}
    (h : cedarc_kernel.structure.handled_res k m = ok c) : RCode c (handledRes k.val m') := by
  unfold cedarc_kernel.structure.handled_res at h
  obtain ⟨m1, hm1, h2⟩ := bind_eq_ok h
  simp only [Result.ok.injEq] at h2; subst h2
  rw [clone_mexpr_ok _ _ hm1]
  simp [handledRes, RCode, hm]

theorem handled_stop_rel (allow : Bool)
    {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {c}
    (h : cedarc_kernel.structure.handled_stop allow m = ok c) :
    RCode c (DecisionPath.handledStop allow m') := by
  unfold cedarc_kernel.structure.handled_stop at h
  obtain ⟨m1, hm1, h2⟩ := bind_eq_ok h
  obtain ⟨s, hs, h3⟩ := bind_eq_ok h2
  simp only [Result.ok.injEq] at h3; subst h3
  rw [clone_mexpr_ok _ _ hm1]
  simp [DecisionPath.handledStop, RCode, hm, stop_rel allow hs]

theorem apply_tail_rel (t : cedarc_kernel.structure.Tail)
    {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {c}
    (h : cedarc_kernel.structure.apply_tail t m = ok c) : RCode c (LTail t m') := by
  unfold cedarc_kernel.structure.apply_tail at h
  cases t with
  | Res k => exact handled_res_rel k hm h
  | Stop allow => exact handled_stop_rel allow hm h

theorem peel_tail {tail : Merged.MTypedExpr → Code} {m' : Merged.MTypedExpr}
    (h : ∀ c d e, m' = .and c d e → False) :
    Pass.peel tail m' = tail m' := by
  unfold Pass.peel
  split
  · rename_i ml mr a
    exact absurd (h ml mr a rfl) id
  · rfl

theorem peel_rel_n (t : cedarc_kernel.structure.Tail) : ∀ (n : Nat) (m : cedarc_kernel.types.MTypedExpr),
    msz m < n → ∀ (m' : Merged.MTypedExpr) c,
    RMExpr m m' → cedarc_kernel.structure.peel t m = ok c →
    RCode c (Pass.peel (LTail t) m')
  | 0, _, hn, _, _, _, _ => by omega
  | n + 1, m, hn, m', c, hm, h => by
    rw [cedarc_kernel.structure.peel.eq_def] at h
    cases m <;> try (
      rw [peel_tail (by intro c d e hc; subst hc; simp [RMExpr] at hm)]
      exact apply_tail_rel t hm h)
    rename_i ml mr a
    have hm0 := hm
    cases m' <;> simp only [RMExpr] at hm
    rename_i ml' mr' a'
    obtain ⟨hml, hmr, -⟩ := hm
    simp only [Pass.peel]
    simp only [msz] at hn
    obtain ⟨b, hb, h1⟩ := bind_eq_ok h
    rw [is_true_rel hml hb] at h1
    split at h1
    · rename_i hT; rw [if_pos hT]
      exact peel_rel_n t n mr (by omega) mr' c hmr h1
    · rename_i hT; rw [if_neg hT]
      obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
      rw [safe_anns_rel hml hb1] at h2
      split at h2
      · rename_i hS; rw [if_pos hS]
        obtain ⟨m1, hm1, h4⟩ := bind_eq_ok h2
        obtain ⟨c1, hc1, h5⟩ := bind_eq_ok h4
        simp only [Result.ok.injEq] at h5; subst h5
        rw [clone_mexpr_ok _ _ hm1]
        exact ⟨hml, peel_rel_n t n mr (by omega) mr' c1 hmr hc1⟩
      · rename_i hS; rw [if_neg hS]
        exact apply_tail_rel t hm0 h2

/-- `peel` refines `Pass.peel` at the tail `LTail t`. -/
theorem peel_rel (t : cedarc_kernel.structure.Tail)
    {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {c}
    (h : cedarc_kernel.structure.peel t m = ok c) : RCode c (Pass.peel (LTail t) m') :=
  peel_rel_n t (msz m + 1) m (by omega) m' c hm h

/-! ### Blocks of the full program -/

theorem expr_set_res_rel {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it')
    {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {c}
    (h : (do
      let m1 ← cedarc_kernel.restrict.clone_mexpr m
      ok (cedarc_kernel.ir.Code.Seq (.Expr m1) (.SetRes it.pos))) = ok c) :
    RCode c (.seq (.expr m') (.setRes it'.1)) := by
  obtain ⟨m1, hm1, h2⟩ := bind_eq_ok h
  simp only [Result.ok.injEq] at h2; subst h2
  rw [clone_mexpr_ok _ _ hm1]
  exact ⟨hm, hi.1⟩

/-- `block` refines `Pass.block`. -/
theorem block_rel (decided : Bool) {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it')
    {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {c}
    (h : cedarc_kernel.structure.block decided it m = ok c) : RCode c (Pass.block decided it' m') := by
  unfold cedarc_kernel.structure.block at h
  simp only [deref_bind] at h
  unfold Pass.block
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [needs_handler_rel decided hi.2.1 hb] at h1
  split at h1
  · rename_i hN
    obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
    rw [safe_anns_rel hm hb1] at h2
    split at h2
    · rename_i hS; rw [if_neg (by simp [hN, hS])]; exact expr_set_res_rel hi hm h2
    · rename_i hS; rw [if_pos (by simp [hN, hS])]
      have := peel_rel (.Res it.pos) hm h2
      simpa [LTail, hi.1] using this
  · rename_i hN; rw [if_neg (by simp [hN])]; exact expr_set_res_rel hi hm h1

/-- `full_block` refines `Pass.fullBlock`. -/
theorem full_block_rel {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it') {c}
    (h : cedarc_kernel.structure.full_block it = ok c) : RCode c (fullBlock it') := by
  unfold cedarc_kernel.structure.full_block at h
  simp only [deref_bind] at h
  exact block_rel false hi hi.2.2 h

theorem class_keep_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {us : alloc.vec.Vec cedarc_kernel.types.Uid}
    {us' : List EntityUID} (hu : List.Forall₂ RUid us.val us') {r}
    (h : cedarc_kernel.structure.class_keep envs us = ok r) :
    r.val = envs'.map fun env => us'.contains env.reqty.action := by
  have hn := he.length_eq
  have := imap_loop envs.val.length (envs'.map fun env => us'.contains env.reqty.action)
    (by simp [hn]) (fun b b' => b = b') _ (fun out i r h => ?_) r h
  · exact List.forall₂_eq_eq_eq ▸ this
  rw [cedarc_kernel.structure.class_keep_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    simp only [deref_bind] at h1
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
    have e := he.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    refine Or.inl ⟨hi, b, out1, i3, ⟨by simp; omega, ?_⟩, push_eq_ok ho1, add1_eq_ok hi3, h4⟩
    simp only [List.getElem_map]
    rw [uids_contain_rel hu e.2.2.2.1 hb]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-- `class_typing` refines `Pass.classTyping`. -/
theorem class_typing_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {us : alloc.vec.Vec cedarc_kernel.types.Uid}
    {us' : List EntityUID} (hu : List.Forall₂ RUid us.val us') {m : cedarc_kernel.types.MTypedExpr}
    {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : cedarc_kernel.structure.class_typing envs us m = ok r) :
    RMExpr r (classTyping envs' us' m') := by
  unfold cedarc_kernel.structure.class_typing at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  have := restrict_rel hm h1
  rw [class_keep_rel he hu hv] at this
  exact this

theorem all_must_hold_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {us : alloc.vec.Vec cedarc_kernel.types.Uid}
    {us' : List EntityUID} (hu : List.Forall₂ RUid us.val us') {p : cedarc_kernel.types.Policy}
    (it : Item) (hp : RPolicy p it.2.1) {r}
    (h : cedarc_kernel.structure.all_must_hold envs us p = ok r) :
    r = us'.all (mustHold envs' · it) :=
  all_vec_rel RUid hu (fun u => cedarc_kernel.action_holds.must_hold envs u p) _
    (fun j hj hj' b hb => by
      have e := hu.get hj hj'
      simp only [List.get_eq_getElem] at e
      exact must_hold_rel he e it hp hb)
    (cedarc_kernel.structure.all_must_hold_loop envs us p)
    (fun i => by rw [cedarc_kernel.structure.all_must_hold_loop.eq_1]) h

/-- `class_block` refines `Pass.classBlock`. -/
theorem class_block_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {us : alloc.vec.Vec cedarc_kernel.types.Uid}
    {us' : List EntityUID} (hu : List.Forall₂ RUid us.val us') {it : cedarc_kernel.tree.Item}
    {it' : Item} (hi : RItem it it') {c}
    (h : cedarc_kernel.structure.class_block envs us it = ok c) : RCode c (classBlock envs' us' it') := by
  unfold cedarc_kernel.structure.class_block at h
  simp only [deref_bind] at h
  unfold classBlock
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [all_must_hold_rel he hu it' hi.2.1 hb] at h1
  split at h1
  · rename_i hA; rw [if_pos hA]
    obtain ⟨m, hm, h2⟩ := bind_eq_ok h1
    exact block_rel true hi (class_typing_rel he hu hi.2.2 hm) h2
  · rename_i hA; rw [if_neg hA]; exact full_block_rel hi h1

/-! ### Blocks of the decision program -/

theorem ann_ff_rel {a : cedarc_kernel.types.Ann} {a' : Merged.Ann} (ha : RAnn a a') {b}
    (h : cedarc_kernel.structure.ann_ff a = ok b) : b = DecisionPath.annFF a' := by
  unfold cedarc_kernel.structure.ann_ff at h
  simp only [deref_bind] at h
  rcases a' with _ | (_ | s') <;> cases a <;> simp only [RAnn] at ha <;> dsimp only at h <;>
    try (simp only [Result.ok.injEq] at h; subst h; rfl)
  rename_i s
  have hty := ha.1
  simp only [DecisionPath.annFF]
  rcases s with ⟨ty, _, _, _⟩
  rcases s' with ⟨ty', _, _, _⟩
  simp only at hty h ⊢
  cases ty <;> cases ty' <;> simp only [RTy] at hty <;> simp only [Result.ok.injEq] at h <;>
    try (subst h; rfl)
  rename_i bt bt'
  subst hty
  cases bt <;> simp only [Result.ok.injEq] at h <;> subst h <;> rfl

theorem anns_all_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    (f : cedarc_kernel.types.Ann → Aeneas.Std.Result Bool) (p : Merged.Ann → Bool)
    (hf : ∀ a a' b, RAnn a a' → f a = ok b → b = p a')
    (Lp : alloc.vec.Vec cedarc_kernel.types.Ann → Usize → Aeneas.Std.Result Bool)
    (hL : ∀ xs i, Lp xs i = if i < alloc.vec.Vec.len xs then (do
        let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice cedarc_kernel.types.Ann) xs i
        let b ← f a
        if b then (do let i2 ← i + 1#usize; Lp xs i2) else ok false) else ok true)
    {r} (h : (do let xs ← cedarc_kernel.compiler.anns m; Lp xs 0#usize) = ok r) :
    r = m'.anns.all p := by
  obtain ⟨xs, hxs, h1⟩ := bind_eq_ok h
  have hx := anns_rel hm hxs
  exact all_vec_rel RAnn hx f p
    (fun j hj hj' b hb => hf _ _ b (by have e := hx.get hj hj'; simpa using e) hb)
    (Lp xs) (hL xs) h1

/-- `dropped` refines `DecisionPath.dropped`. -/
theorem dropped_rel {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it') {b}
    (h : cedarc_kernel.structure.dropped it = ok b) : b = DecisionPath.dropped it' := by
  unfold cedarc_kernel.structure.dropped at h
  simp only [deref_bind] at h
  exact anns_all_rel hi.2.2 _ _ (fun _ _ _ ha hb => ann_ff_rel ha hb) _
    (fun xs i => by rw [cedarc_kernel.structure.dropped_loop.eq_1]) h

/-- `stops` refines `DecisionPath.stops`. -/
theorem stops_rel {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it') {b}
    (h : cedarc_kernel.structure.stops it = ok b) : b = DecisionPath.stops it' := by
  unfold cedarc_kernel.structure.stops at h
  simp only [deref_bind] at h
  exact anns_all_rel hi.2.2 _ _ (fun _ _ _ ha hb => ann_is_rel true ha hb) _
    (fun xs i => by rw [cedarc_kernel.structure.stops_loop.eq_1]) h

theorem safe_item_rel {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it') {b}
    (h : cedarc_kernel.structure.safe_item it = ok b) : b = DecisionPath.safeItem it' := by
  unfold cedarc_kernel.structure.safe_item at h
  simp only [deref_bind] at h
  exact safe_anns_rel hi.2.2 h

theorem allow_of_rel {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it') {b}
    (h : cedarc_kernel.structure.allow_of it = ok b) : b = DecisionPath.allowOf it' := by
  unfold cedarc_kernel.structure.allow_of at h
  simp only [deref_bind] at h
  unfold DecisionPath.allowOf
  have he := hi.2.1.2.1
  rw [← he]
  cases hk : it.policy.effect <;> rw [hk] at h <;> simp only [Result.ok.injEq] at h <;> subst h <;>
    rfl

/-- `decision_block` refines `DecisionPath.block`. -/
theorem decision_block_rel {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it') {c}
    (h : cedarc_kernel.structure.decision_block it = ok c) : RCode c (DecisionPath.block it') := by
  unfold cedarc_kernel.structure.decision_block at h
  simp only [deref_bind] at h
  unfold DecisionPath.block
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [stops_rel hi hb] at h1
  split at h1
  · rename_i hT; rw [if_pos hT]
    obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
    rw [allow_of_rel hi hb1] at h2
    exact stop_rel _ h2
  · rename_i hT; rw [if_neg hT]
    obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
    rw [safe_item_rel hi hb1] at h2
    split at h2
    · rename_i hS; rw [if_pos hS]
      obtain ⟨m, hm, h4⟩ := bind_eq_ok h2
      obtain ⟨b2, hb2, h5⟩ := bind_eq_ok h4
      obtain ⟨c1, hc1, h6⟩ := bind_eq_ok h5
      simp only [Result.ok.injEq] at h6; subst h6
      rw [clone_mexpr_ok _ _ hm, allow_of_rel hi hb2] at *
      exact ⟨hi.2.2, stop_rel _ hc1, trivial⟩
    · rename_i hS; rw [if_neg hS]
      obtain ⟨b2, hb2, h3⟩ := bind_eq_ok h2
      rw [allow_of_rel hi hb2] at h3
      have := peel_rel (.Stop _) hi.2.2 h3
      simpa [LTail] using this

end KernelProofs
