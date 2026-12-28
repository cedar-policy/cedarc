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

import CedarcProofs.ActionHolds
import CedarcProofs.WellFormed

/-!
# The IR helpers

Refinement of `kernel/src/irhelp.rs` against `CedarcSpec/Exec/IR.lean:92-223`: the chains
(`seqs`, `dispatchIn`, `uidChain`, `typeChain`), the classes (`addToClass`, `groupByKey`,
`largestLast`), the pinned groups (`pinOf`, `pinnedGroups`), the groups of environments
(`varType`, `groupsOf`, `envActions`, `envsOf`), `paysPinned`, `testCost`, `pinVars` and
`splitVars`. The generic Rust functions take a trait instance (`Class`, `SizeOf`) and the key
values precomputed (`keys[i]` is `key xs[i]`); their statements hold for any instance whose
methods compute the Lean functions on related arguments (`ClassRel`, `SizeRel`) and for any
relations `RK` on keys and `RA` on elements.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace CedarcProofs

open Cedarc Cedarc.IR

theorem usize_pos (i : Usize) : (i > 0#usize) ↔ 0 < i.val := by
  rw [gt_iff_lt, UScalar.lt_equiv]; simp

/-! ### Chains

The chains are built from the last element to the first. Each loop moves the code of
`cs[i - 1]` out of the vector (`take_code_in`), so the invariant constrains only the elements
below `i`, and `out` is the chain of the suffix that starts at `i`. -/

/-- A class of a dispatch on actions. -/
def RClass (p : alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code)
    (q : List EntityUID × Code) : Prop :=
  List.Forall₂ RUid p.1.val q.1 ∧ RCode p.2 q.2

theorem take_code_ok {cs : alloc.vec.Vec cedarc_kernel.ir.Code} {i : Usize} {x cs1}
    (h : cedarc_kernel.irhelp.take_code cs i = ok (x, cs1)) :
    ∃ hi : i.val < cs.val.length, x = cs.val[i.val] ∧ cs1.val = cs.val.set i.val .Skip := by
  unfold cedarc_kernel.irhelp.take_code at h
  obtain ⟨⟨c, back⟩, hm, h1⟩ := bind_eq_ok h
  obtain ⟨hi, rfl, hback⟩ := index_mut_eq_ok hm
  simp only [core.mem.swap] at h1
  change ok (cs.val[i.val], back .Skip) = ok (x, cs1) at h1
  simp only [Result.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨h1a, h1b⟩ := h1
  subst h1a h1b
  exact ⟨hi, rfl, hback _⟩

theorem take_code_in_ok {A : Type} {cs : alloc.vec.Vec (A × cedarc_kernel.ir.Code)} {i : Usize} {x cs1}
    (h : cedarc_kernel.irhelp.take_code_in cs i = ok (x, cs1)) :
    ∃ hi : i.val < cs.val.length, x = cs.val[i.val].2 ∧
      cs1.val = cs.val.set i.val (cs.val[i.val].1, .Skip) := by
  unfold cedarc_kernel.irhelp.take_code_in at h
  obtain ⟨⟨⟨t, c⟩, back⟩, hm, h1⟩ := bind_eq_ok h
  obtain ⟨hi, hx, hback⟩ := index_mut_eq_ok hm
  simp only [core.mem.swap] at h1
  change ok (c, back (t, .Skip)) = ok (x, cs1) at h1
  simp only [Result.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨h1a, h1b⟩ := h1
  subst h1a h1b
  have ht : t = cs.val[i.val].1 := congrArg Prod.fst hx
  refine ⟨hi, congrArg Prod.snd hx, ?_⟩
  rw [hback, ht]

/-- The loop of `seqs`: the codes below `i` are still those of the input, and `out` is the
`seqs` of the suffix that starts at `i`. -/
theorem seqs_loop_rel {cs' : List Code} : ∀ (n : Nat) (i : Usize) (cs1 : alloc.vec.Vec cedarc_kernel.ir.Code) out r,
    i.val = n → i.val ≤ cs'.length → cs1.val.length = cs'.length →
    (∀ j (h1 : j < cs1.val.length) (h2 : j < cs'.length), j < i.val → RCode cs1.val[j] cs'[j]) →
    RCode out (seqs (cs'.drop i.val)) →
    cedarc_kernel.irhelp.seqs_loop cs1 out i = ok r → RCode r (seqs cs')
  | 0, i, cs1, out, r, hm, _, _, _, hr, h => by
    rw [cedarc_kernel.irhelp.seqs_loop.eq_1] at h
    rw [ite_eq_right (by rw [usize_pos]; omega)] at h
    simp only [Result.ok.injEq] at h; subst h
    rw [hm] at hr; simpa using hr
  | n + 1, i, cs1, out, r, hm, hn, hl, hc, hr, h => by
    rw [cedarc_kernel.irhelp.seqs_loop.eq_1] at h
    rw [ite_eq_left ((usize_pos i).mpr (by omega))] at h
    obtain ⟨i1, hi1, h1⟩ := bind_eq_ok h
    obtain ⟨⟨c, cs2⟩, hc1, h2⟩ := bind_eq_ok h1
    have ei1 : i1.val = i.val - 1 := by have := sub_ok hi1; simpa using this
    obtain ⟨hil, rfl, ecs⟩ := take_code_ok hc1
    have hj : i1.val < cs'.length := by omega
    refine seqs_loop_rel n i1 cs2 _ r (by omega) (by omega) (by rw [ecs]; simpa using hl) ?_ ?_ h2
    · intro j h1 h2 hji
      have e : cs2.val[j] = cs1.val[j]'(by omega) := by
        simp only [ecs]; rw [List.getElem_set_ne (by omega)]
      rw [e]; exact hc j _ h2 (by omega)
    · rw [List.drop_eq_getElem_cons hj]
      simp only [seqs, RCode]
      exact ⟨hc _ _ hj (by omega), by rw [show i1.val + 1 = i.val by omega]; exact hr⟩

theorem seqs_rel {cs : alloc.vec.Vec cedarc_kernel.ir.Code} {cs' : List Code}
    (hc : List.Forall₂ RCode cs.val cs') {r} (h : cedarc_kernel.irhelp.seqs cs = ok r) :
    RCode r (seqs cs') := by
  have hl := hc.length_eq
  unfold cedarc_kernel.irhelp.seqs at h
  dsimp only at h
  refine seqs_loop_rel _ _ cs _ r rfl (by rw [alloc.vec.Vec.len_val]; simp; omega) hl
    (fun j h1 h2 _ => by have := hc.get h1 h2; simpa using this) ?_ h
  rw [alloc.vec.Vec.len_val, List.drop_eq_nil_of_le (by simp; omega)]; simp [seqs, RCode]

theorem dispatchIn_cons2 (x b : List EntityUID × Code) (rest : List (List EntityUID × Code)) :
    dispatchIn (x :: b :: rest) = .uidIn .action x.1 x.2 (dispatchIn (b :: rest)) := by
  cases x; rfl

theorem typeChain_cons2 (v : Var) (x b : EntityType × Code) (rest : List (EntityType × Code)) :
    typeChain v (x :: b :: rest) = .typeIs v x.1 x.2 (typeChain v (b :: rest)) := by
  cases x; rfl

theorem drop_cons_of_lt {α} {l : List α} {i : Nat} (h : i < l.length) :
    ∃ b rest, l.drop i = b :: rest := ⟨_, _, List.drop_eq_getElem_cons h⟩

/-- The loop of `dispatchIn`: the classes below `i` are still those of the input, and `out`
is the `dispatchIn` of the suffix that starts at `i`. -/
theorem dispatch_in_loop_rel {cs' : List (List EntityUID × Code)} :
    ∀ (n : Nat) (i : Usize)
      (cs1 : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code)) out r,
    i.val = n → i.val < cs'.length → cs1.val.length = cs'.length →
    (∀ j (h1 : j < cs1.val.length) (h2 : j < cs'.length), j < i.val → RClass cs1.val[j] cs'[j]) →
    RCode out (dispatchIn (cs'.drop i.val)) →
    cedarc_kernel.irhelp.dispatch_in_loop cs1 i out = ok r → RCode r (dispatchIn cs')
  | 0, i, cs1, out, r, hm, _, _, _, hr, h => by
    rw [cedarc_kernel.irhelp.dispatch_in_loop.eq_1] at h
    rw [ite_eq_right (by rw [usize_pos]; omega)] at h
    simp only [Result.ok.injEq] at h; subst h
    rw [hm] at hr; simpa using hr
  | n + 1, i, cs1, out, r, hm, hn, hl, hc, hr, h => by
    rw [cedarc_kernel.irhelp.dispatch_in_loop.eq_1] at h
    rw [ite_eq_left ((usize_pos i).mpr (by omega))] at h
    obtain ⟨i1, hi1, h1⟩ := bind_eq_ok h
    obtain ⟨⟨c, cs2⟩, hc1, h2⟩ := bind_eq_ok h1
    obtain ⟨p, hp, h3⟩ := bind_eq_ok h2
    obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
    have ei1 : i1.val = i.val - 1 := by have := sub_ok hi1; simpa using this
    obtain ⟨hil, rfl, ecs⟩ := take_code_in_ok hc1
    obtain ⟨hil2, rfl⟩ := index_eq_ok hp
    have hj : i1.val < cs'.length := by omega
    have hv : cs2.val[i1.val].1 = cs1.val[i1.val].1 := by
      simp only [ecs]; rw [List.getElem_set_self]
    rw [clone_uids_ok _ _ hv1] at h4
    refine dispatch_in_loop_rel n i1 cs2 _ r (by omega) (by omega) (by rw [ecs]; simpa using hl) ?_ ?_ h4
    · intro j h1 h2 hji
      have e : cs2.val[j] = cs1.val[j]'(by omega) := by
        simp only [ecs]; rw [List.getElem_set_ne (by omega)]
      rw [e]; exact hc j _ h2 (by omega)
    · obtain ⟨b, rest, hbr⟩ := drop_cons_of_lt (show i.val < cs'.length by omega)
      rw [List.drop_eq_getElem_cons hj, show i1.val + 1 = i.val by omega, hbr, dispatchIn_cons2]
      rw [hbr] at hr
      have e := hc i1.val (by omega) hj (by omega)
      refine ⟨rfl, ?_, e.2, hr⟩
      rw [hv]; exact e.1

theorem dispatch_in_rel {cs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code)}
    {cs' : List (List EntityUID × Code)} (hc : List.Forall₂ RClass cs.val cs') {r}
    (h : cedarc_kernel.irhelp.dispatch_in cs = ok r) : RCode r (dispatchIn cs') := by
  have hl := hc.length_eq
  unfold cedarc_kernel.irhelp.dispatch_in at h
  dsimp only at h
  split at h
  · rename_i h0
    rw [len_eq_zero] at h0
    simp only [Result.ok.injEq] at h; subst h
    rw [List.length_eq_zero_iff.mp (by omega : cs'.length = 0)]; simp [dispatchIn, RCode]
  · rename_i h0
    rw [len_eq_zero] at h0
    obtain ⟨i2, hi2, h1⟩ := bind_eq_ok h
    obtain ⟨⟨out, cs1⟩, hp, h2⟩ := bind_eq_ok h1
    have ei2 : i2.val = cs.val.length - 1 := by have := sub_ok hi2; simpa using this
    obtain ⟨hil, rfl, ecs⟩ := take_code_in_ok hp
    refine dispatch_in_loop_rel _ i2 cs1 _ r rfl (by omega) (by rw [ecs]; simpa using hl) ?_ ?_ h2
    · intro j h1 h2 hji
      have e : cs1.val[j] = cs.val[j]'(by omega) := by
        simp only [ecs]; rw [List.getElem_set_ne (by omega)]
      rw [e]; have := hc.get (by omega) h2; simpa using this
    · have hj : i2.val < cs'.length := by omega
      rw [List.drop_eq_getElem_cons hj, List.drop_eq_nil_of_le (show cs'.length ≤ i2.val + 1 by omega)]
      have e := hc.get hil hj
      simp only [List.get_eq_getElem] at e
      rw [show cs'[i2.val] = (cs'[i2.val].1, cs'[i2.val].2) from rfl]
      simp only [dispatchIn]
      exact e.2

/-- The loop of `uidChain`. -/
theorem uid_chain_loop_rel (v : cedarc_kernel.types.RequestVar) {gs' : List (EntityUID × Code)} :
    ∀ (n : Nat) (i : Usize)
      (gs1 : alloc.vec.Vec (cedarc_kernel.types.Uid × cedarc_kernel.ir.Code)) out r,
    i.val = n → i.val ≤ gs'.length → gs1.val.length = gs'.length →
    (∀ j (h1 : j < gs1.val.length) (h2 : j < gs'.length), j < i.val →
      RUid gs1.val[j].1 gs'[j].1 ∧ RCode gs1.val[j].2 gs'[j].2) →
    RCode out (uidChain (absVar v) (gs'.drop i.val)) →
    cedarc_kernel.irhelp.uid_chain_loop v gs1 out i = ok r → RCode r (uidChain (absVar v) gs')
  | 0, i, gs1, out, r, hm, _, _, _, hr, h => by
    rw [cedarc_kernel.irhelp.uid_chain_loop.eq_1] at h
    rw [ite_eq_right (by rw [usize_pos]; omega)] at h
    simp only [Result.ok.injEq] at h; subst h
    rw [hm] at hr; simpa using hr
  | n + 1, i, gs1, out, r, hm, hn, hl, hc, hr, h => by
    rw [cedarc_kernel.irhelp.uid_chain_loop.eq_1] at h
    rw [ite_eq_left ((usize_pos i).mpr (by omega))] at h
    obtain ⟨i1, hi1, h1⟩ := bind_eq_ok h
    obtain ⟨⟨c, gs2⟩, hc1, h2⟩ := bind_eq_ok h1
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
    obtain ⟨p, hp, h4⟩ := bind_eq_ok h3
    obtain ⟨u1, hu1, h5⟩ := bind_eq_ok h4
    obtain ⟨v2, hv2, h6⟩ := bind_eq_ok h5
    have ei1 : i1.val = i.val - 1 := by have := sub_ok hi1; simpa using this
    obtain ⟨hil, rfl, ecs⟩ := take_code_in_ok hc1
    obtain ⟨hil2, rfl⟩ := index_eq_ok hp
    have hj : i1.val < gs'.length := by omega
    have hu : gs2.val[i1.val].1 = gs1.val[i1.val].1 := by
      simp only [ecs]; rw [List.getElem_set_self]
    rw [clone_var_ok _ _ hv1] at h6
    rw [clone_uid_ok _ _ hu1] at hv2
    unfold cedarc_kernel.irhelp.singleton_uid at hv2
    have ev2 := push_eq_ok hv2
    refine uid_chain_loop_rel v n i1 gs2 _ r (by omega) (by omega) (by rw [ecs]; simpa using hl) ?_ ?_ h6
    · intro j h1 h2 hji
      have e : gs2.val[j] = gs1.val[j]'(by omega) := by
        simp only [ecs]; rw [List.getElem_set_ne (by omega)]
      rw [e]; exact hc j _ h2 (by omega)
    · rw [List.drop_eq_getElem_cons hj, show i1.val + 1 = i.val by omega]
      have e := hc i1.val (by omega) hj (by omega)
      rw [show gs'[i1.val] = (gs'[i1.val].1, gs'[i1.val].2) from rfl]
      simp only [uidChain, RCode]
      refine ⟨by trivial, ?_, e.2, hr⟩
      rw [ev2, hu]; simpa using e.1

theorem uid_chain_rel (v : cedarc_kernel.types.RequestVar)
    {gs : alloc.vec.Vec (cedarc_kernel.types.Uid × cedarc_kernel.ir.Code)}
    {gs' : List (EntityUID × Code)}
    (hc : List.Forall₂ (fun p q => RUid p.1 q.1 ∧ RCode p.2 q.2) gs.val gs') {r}
    (h : cedarc_kernel.irhelp.uid_chain v gs = ok r) : RCode r (uidChain (absVar v) gs') := by
  have hl := hc.length_eq
  unfold cedarc_kernel.irhelp.uid_chain at h
  dsimp only at h
  refine uid_chain_loop_rel v _ _ gs _ r rfl (by rw [alloc.vec.Vec.len_val]; show gs.val.length ≤ gs'.length; omega)
    hl (fun j h1 h2 _ => by have := hc.get h1 h2; simpa using this) ?_ h
  rw [alloc.vec.Vec.len_val, List.drop_eq_nil_of_le (by simp; omega)]; simp [uidChain, RCode]

/-- The loop of `typeChain`. -/
theorem type_chain_loop_rel (v : cedarc_kernel.types.RequestVar) {cs' : List (EntityType × Code)} :
    ∀ (n : Nat) (i : Usize)
      (cs1 : alloc.vec.Vec (cedarc_kernel.types.Name × cedarc_kernel.ir.Code)) out r,
    i.val = n → i.val < cs'.length → cs1.val.length = cs'.length →
    (∀ j (h1 : j < cs1.val.length) (h2 : j < cs'.length), j < i.val →
      RName cs1.val[j].1 cs'[j].1 ∧ RCode cs1.val[j].2 cs'[j].2) →
    RCode out (typeChain (absVar v) (cs'.drop i.val)) →
    cedarc_kernel.irhelp.type_chain_loop v cs1 i out = ok r → RCode r (typeChain (absVar v) cs')
  | 0, i, cs1, out, r, hm, _, _, _, hr, h => by
    rw [cedarc_kernel.irhelp.type_chain_loop.eq_1] at h
    rw [ite_eq_right (by rw [usize_pos]; omega)] at h
    simp only [Result.ok.injEq] at h; subst h
    rw [hm] at hr; simpa using hr
  | n + 1, i, cs1, out, r, hm, hn, hl, hc, hr, h => by
    rw [cedarc_kernel.irhelp.type_chain_loop.eq_1] at h
    rw [ite_eq_left ((usize_pos i).mpr (by omega))] at h
    obtain ⟨i1, hi1, h1⟩ := bind_eq_ok h
    obtain ⟨⟨c, cs2⟩, hc1, h2⟩ := bind_eq_ok h1
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
    obtain ⟨p, hp, h4⟩ := bind_eq_ok h3
    obtain ⟨n1, hn1, h5⟩ := bind_eq_ok h4
    have ei1 : i1.val = i.val - 1 := by have := sub_ok hi1; simpa using this
    obtain ⟨hil, rfl, ecs⟩ := take_code_in_ok hc1
    obtain ⟨hil2, rfl⟩ := index_eq_ok hp
    have hj : i1.val < cs'.length := by omega
    have hu : cs2.val[i1.val].1 = cs1.val[i1.val].1 := by
      simp only [ecs]; rw [List.getElem_set_self]
    rw [clone_var_ok _ _ hv1, clone_name_ok _ _ hn1] at h5
    refine type_chain_loop_rel v n i1 cs2 _ r (by omega) (by omega) (by rw [ecs]; simpa using hl) ?_ ?_ h5
    · intro j h1 h2 hji
      have e : cs2.val[j] = cs1.val[j]'(by omega) := by
        simp only [ecs]; rw [List.getElem_set_ne (by omega)]
      rw [e]; exact hc j _ h2 (by omega)
    · obtain ⟨b, rest, hbr⟩ := drop_cons_of_lt (show i.val < cs'.length by omega)
      rw [List.drop_eq_getElem_cons hj, show i1.val + 1 = i.val by omega, hbr, typeChain_cons2]
      rw [hbr] at hr
      have e := hc i1.val (by omega) hj (by omega)
      refine ⟨rfl, ?_, e.2, hr⟩
      rw [hu]; exact e.1

theorem type_chain_rel (v : cedarc_kernel.types.RequestVar)
    {cs : alloc.vec.Vec (cedarc_kernel.types.Name × cedarc_kernel.ir.Code)}
    {cs' : List (EntityType × Code)}
    (hc : List.Forall₂ (fun p q => RName p.1 q.1 ∧ RCode p.2 q.2) cs.val cs') {r}
    (h : cedarc_kernel.irhelp.type_chain v cs = ok r) : RCode r (typeChain (absVar v) cs') := by
  have hl := hc.length_eq
  unfold cedarc_kernel.irhelp.type_chain at h
  dsimp only at h
  split at h
  · rename_i h0
    rw [len_eq_zero] at h0
    simp only [Result.ok.injEq] at h; subst h
    rw [List.length_eq_zero_iff.mp (by omega : cs'.length = 0)]; simp [typeChain, RCode]
  · rename_i h0
    rw [len_eq_zero] at h0
    obtain ⟨i2, hi2, h1⟩ := bind_eq_ok h
    obtain ⟨⟨out, cs1⟩, hp, h2⟩ := bind_eq_ok h1
    have ei2 : i2.val = cs.val.length - 1 := by have := sub_ok hi2; simpa using this
    obtain ⟨hil, rfl, ecs⟩ := take_code_in_ok hp
    refine type_chain_loop_rel v _ i2 cs1 _ r rfl (by omega) (by rw [ecs]; simpa using hl) ?_ ?_ h2
    · intro j h1 h2 hji
      have e : cs1.val[j] = cs.val[j]'(by omega) := by
        simp only [ecs]; rw [List.getElem_set_ne (by omega)]
      rw [e]; have := hc.get (by omega) h2; simpa using this
    · have hj : i2.val < cs'.length := by omega
      rw [List.drop_eq_getElem_cons hj, List.drop_eq_nil_of_le (show cs'.length ≤ i2.val + 1 by omega)]
      have e := hc.get hil hj
      simp only [List.get_eq_getElem] at e
      rw [show cs'[i2.val] = (cs'[i2.val].1, cs'[i2.val].2) from rfl]
      simp only [typeChain]
      exact e.2

/-! ### Constants and small functions -/

theorem pin_vars_rel {r} (h : cedarc_kernel.irhelp.pin_vars = ok r) : r.val.map absVar = pinVars := by
  unfold cedarc_kernel.irhelp.pin_vars at h
  obtain ⟨v1, h1, h2⟩ := bind_eq_ok h
  have := push_eq_ok h2
  rw [this, push_eq_ok h1]; rfl

theorem split_vars_rel {r} (h : cedarc_kernel.irhelp.split_vars = ok r) :
    r.val.map absVar = splitVars := by
  unfold cedarc_kernel.irhelp.split_vars at h
  obtain ⟨v1, h1, h2⟩ := bind_eq_ok h
  have := push_eq_ok h2
  rw [this, push_eq_ok h1]; rfl

theorem pin_of_rel (v : cedarc_kernel.types.RequestVar) {p : cedarc_kernel.types.Policy} {p' : Policy}
    (hp : RPolicy p p') {r} (h : cedarc_kernel.irhelp.pin_of v p = ok r) :
    ROpt RUid r (pinOf (absVar v) p') := by
  obtain ⟨_, _, hps, _, hrs, _⟩ := hp
  obtain ⟨id, eff, ⟨ps⟩, asc, ⟨rs⟩, cs⟩ := p'
  simp only [PrincipalScope.scope, ResourceScope.scope] at hps hrs
  unfold cedarc_kernel.irhelp.pin_of at h
  cases v <;> simp only [absVar, pinOf]
  · cases hs : p.principal_scope <;> rw [hs] at h hps <;> cases ps <;> simp only [RScope] at hps <;>
      dsimp only at h <;> try (simp only [Result.ok.injEq] at h; subst h; simp [ROpt])
    obtain ⟨u1, hu1, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    rw [clone_uid_ok _ _ hu1]; exact hps
  · simp only [Result.ok.injEq] at h; subst h; simp [ROpt]
  · cases hs : p.resource_scope <;> rw [hs] at h hrs <;> cases rs <;> simp only [RScope] at hrs <;>
      dsimp only at h <;> try (simp only [Result.ok.injEq] at h; subst h; simp [ROpt])
    obtain ⟨u1, hu1, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    rw [clone_uid_ok _ _ hu1]; exact hrs
  · simp only [Result.ok.injEq] at h; subst h; simp [ROpt]

theorem var_type_rel (v : cedarc_kernel.types.RequestVar) {env : cedarc_kernel.types.Env} {env' : TypeEnv}
    (he : REnv env env') {r} (h : cedarc_kernel.irhelp.var_type v env = ok r) :
    RName r (varType (absVar v) env') := by
  unfold cedarc_kernel.irhelp.var_type at h
  cases v <;> simp only [deref_bind] at h <;> simp only [absVar, varType] <;> rw [clone_name_ok _ _ h]
  · exact he.2.2.1
  · exact he.2.2.2.1.1
  · exact he.2.2.2.2.1
  · exact he.2.2.2.2.1

theorem test_cost_rel (k n : Usize) {r : Usize}
    (h : cedarc_kernel.irhelp.test_cost k n = ok (.Ok r)) : r.val = testCost k.val n.val := by
  unfold cedarc_kernel.irhelp.test_cost at h
  obtain ⟨p, hp, h1⟩ := bind_eq_ok h
  obtain ⟨m, hm, h2⟩ := bind_eq_ok h1
  obtain ⟨d, hd, h3⟩ := bind_eq_ok h2
  have ep : p.val = n.val - 1 := by
    unfold cedarc_kernel.irhelp.pred at hp
    split at hp
    · rename_i h0; simp only [Result.ok.injEq] at hp; subst hp
      have := congrArg UScalar.val h0; simp at this; simp [this]
    · have := sub_ok hp; simpa using this
  have em : m.val = min (k.val + 1) p.val := by
    unfold cedarc_kernel.irhelp.min_succ at hm
    split at hm
    · rename_i hlt; rw [UScalar.lt_equiv] at hlt
      have := add1_eq_ok hm; omega
    · rename_i hlt; rw [UScalar.lt_equiv] at hlt
      simp only [Result.ok.injEq] at hm; subst hm; omega
  split at h3
  · simp at h3
  · obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h4; subst h4
    have := UScalar.mul_equiv 3#usize m
    rw [show (3#usize * m : Aeneas.Std.Result Usize) = UScalar.mul 3#usize m from rfl] at hi2
    rw [hi2] at this
    simp only [testCost, ← ep, ← em]
    simpa using this.2.1

theorem sum_lens_rel {A B : Type} {gs : alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec A)}
    {gl : List (EntityUID × List B)}
    (hg : List.Forall₂ (fun p q => p.2.val.length = q.2.length) gs.val gl) :
    ∀ (m : Nat) (n i : Usize) (r : Usize), gs.val.length - i.val = m → i.val ≤ gs.val.length →
      n.val = ((gl.take i.val).map (·.2.length)).sum →
      cedarc_kernel.irhelp.sum_lens_loop gs n i = ok (.Ok r) → r.val = (gl.map (·.2.length)).sum := by
  have hl := hg.length_eq
  intro m
  induction m with
  | zero =>
    intro n i r hm hi hn h
    rw [cedarc_kernel.irhelp.sum_lens_loop.eq_1] at h
    rw [ite_eq_right (by rw [usize_lt_len]; omega)] at h
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
    rw [hn, List.take_of_length_le (by omega)]
  | succ m ih =>
    intro n i r hm hi hn h
    rw [cedarc_kernel.irhelp.sum_lens_loop.eq_1] at h
    rw [ite_eq_left (by rw [usize_lt_len]; omega)] at h
    obtain ⟨p, hp, h1⟩ := bind_eq_ok h
    obtain ⟨hil, rfl⟩ := index_eq_ok hp
    obtain ⟨a, ha, h2⟩ := bind_eq_ok h1
    rcases add_nat_ok ha with ⟨n1, rfl, hn1⟩ | rfl
    · obtain ⟨i3, hi3, h3⟩ := bind_eq_ok h2
      have ei3 := add1_eq_ok hi3
      refine ih n1 i3 r (by omega) (by omega) ?_ h3
      have hj : i.val < gl.length := by omega
      rw [ei3, List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append, ← hn, hn1]
      have e := hg.get hil hj
      simp only [List.get_eq_getElem] at e
      simp [e]
    · simp at h2

theorem all_far_rel {A B : Type} {gs : alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec A)}
    {gl : List (EntityUID × List B)}
    (hg : List.Forall₂ (fun p q => p.2.val.length = q.2.length) gs.val gl) (n : Usize) {r}
    (h : cedarc_kernel.irhelp.all_far gs n = ok r) :
    r = gl.all fun g => 4 ≤ 2 * (n.val - g.2.length) := by
  have hl := hg.length_eq
  refine all_rel gl _ (cedarc_kernel.irhelp.all_far_loop gs n) (fun j r h => ?_) h
  rw [cedarc_kernel.irhelp.all_far_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hj : j.val < gl.length := by omega
    obtain ⟨p, hp, h1⟩ := bind_eq_ok h
    obtain ⟨hil, rfl⟩ := index_eq_ok hp
    have e := hg.get hil hj
    simp only [List.get_eq_getElem] at e
    refine Or.inl ⟨hj, ?_⟩
    rcases hq : (↑gs : List _)[j.val] with ⟨u, w⟩
    rw [hq] at h1 e
    simp only at e
    change (if alloc.vec.Vec.len w > n then ok false else _) = ok r at h1
    split at h1
    · rename_i hgt; rw [gt_iff_lt, UScalar.lt_equiv] at hgt
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hgt
      simp only [Result.ok.injEq] at h1; subst h1
      refine Or.inl ⟨?_, rfl⟩
      simp only [decide_eq_false_iff_not]; rw [← e]; simp only at *; omega
    · rename_i hgt; rw [gt_iff_lt, UScalar.lt_equiv] at hgt
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hgt
      obtain ⟨d, hd, h2⟩ := bind_eq_ok h1
      have ed := sub_ok hd
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at ed
      split at h2
      · rename_i hlt; rw [UScalar.lt_equiv] at hlt
        simp only [Result.ok.injEq] at h2; subst h2
        refine Or.inl ⟨?_, rfl⟩
        simp only [decide_eq_false_iff_not]; rw [← e]; simp at hlt; simp only at *; omega
      · rename_i hlt; rw [UScalar.lt_equiv] at hlt
        obtain ⟨j1, hj1, h3⟩ := bind_eq_ok h2
        refine Or.inr ⟨?_, j1, add1_eq_ok hj1, h3⟩
        simp only [decide_eq_true_eq]; rw [← e]; simp at hlt; simp only at *; omega
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem pays_pinned_rel {A B : Type} {gs : alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec A)}
    {gl : List (EntityUID × List B)}
    (hg : List.Forall₂ (fun p q => p.2.val.length = q.2.length) gs.val gl) {b : Bool}
    (h : cedarc_kernel.irhelp.pays_pinned gs = ok (.Ok b)) : b = paysPinned gl := by
  unfold cedarc_kernel.irhelp.pays_pinned at h
  obtain ⟨s, hs, h1⟩ := bind_eq_ok h
  unfold paysPinned
  cases s with
  | Ok n =>
    unfold cedarc_kernel.irhelp.sum_lens at hs
    have en := sum_lens_rel hg _ 0#usize 0#usize n rfl (by simp) (by simp) hs
    dsimp only at h1
    split at h1
    · rename_i h8; rw [UScalar.le_equiv] at h8
      obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
      rw [all_far_rel hg n hb1, ← en]
      simp at h8; simp [h8]
    · rename_i h8; rw [UScalar.le_equiv] at h8
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
      simp at h8; rw [← en]; simp; omega
  | Err e => simp at h1

/-! ### Loops that push

`fm_loop`: a loop over the indices of `l` that pushes an element related to `v` when
`f l[i] = some v` and nothing when it is `none` computes `l.filterMap f`; filters and maps are
the instances `filterMap_ite` and `filterMap_some`. `dedup_loop`: a loop that pushes `l[i]`
when it is not in what it pushed so far computes `l.eraseDups`. -/

theorem fm_loop {T U V : Type} (R : T → V → Prop) (l : List U) (f : U → Option V)
    (L : alloc.vec.Vec T → Usize → Aeneas.Std.Result (alloc.vec.Vec T))
    (step : ∀ out i r, L out i = ok r →
      (∃ hi : i.val < l.length, ∃ i1 : Usize, i1.val = i.val + 1 ∧
        ((f l[i.val] = none ∧ L out i1 = ok r) ∨
         (∃ v y out1, f l[i.val] = some v ∧ R y v ∧ out1.val = out.val ++ [y] ∧ L out1 i1 = ok r))) ∨
      (l.length ≤ i.val ∧ r = out)) :
    ∀ out i r acc, List.Forall₂ R out.val acc → L out i = ok r →
      List.Forall₂ R r.val (acc ++ (l.drop i.val).filterMap f) := by
  intro out i r acc ho h
  induction hm : l.length - i.val generalizing out i acc with
  | zero =>
    rcases step out i r h with ⟨hi, _⟩ | ⟨hi, rfl⟩
    · omega
    · rw [List.drop_eq_nil_of_le hi]; simpa using ho
  | succ m ih =>
    rcases step out i r h with ⟨hi, i1, hi1, ⟨hf, h1⟩ | ⟨v, y, out1, hf, hy, ho1, h1⟩⟩ | ⟨hi, rfl⟩
    · have := ih out i1 acc ho h1 (by omega)
      rwa [List.drop_eq_getElem_cons hi, List.filterMap_cons, hf, ← hi1]
    · have := ih out1 i1 (acc ++ [v]) (by rw [ho1]; exact List.rel_append ho (.cons hy .nil)) h1
        (by omega)
      rw [List.drop_eq_getElem_cons hi, List.filterMap_cons, hf, ← hi1, List.append_assoc] at *; assumption
    · omega

theorem filterMap_ite {U : Type} (l : List U) (p : U → Bool) :
    l.filterMap (fun x => if p x then some x else none) = l.filter p := by
  induction l with
  | nil => rfl
  | cons x l ih => cases hp : p x <;> simp [hp, ih]

theorem filterMap_some {U V : Type} (l : List U) (g : U → V) :
    l.filterMap (fun x => some (g x)) = l.map g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem eraseDups_take_succ {U : Type} [DecidableEq U] (l : List U) {i : Nat} (hi : i < l.length) :
    (l.take (i + 1)).eraseDups =
      if (l.take i).eraseDups.elem l[i] then (l.take i).eraseDups
      else (l.take i).eraseDups ++ [l[i]] := by
  rw [List.take_succ_eq_append_getElem hi, List.eraseDups_append]
  by_cases hmem : l[i] ∈ l.take i <;> simp [List.cons_removeAll, hmem, List.eraseDups_cons]

theorem dedup_loop {T U : Type} [DecidableEq U] (R : T → U → Prop) (l : List U)
    (L : alloc.vec.Vec T → Usize → Aeneas.Std.Result (alloc.vec.Vec T))
    (step : ∀ out acc i r, List.Forall₂ R out.val acc → L out i = ok r →
      (∃ hi : i.val < l.length, ∃ i1 : Usize, i1.val = i.val + 1 ∧
        ((acc.elem l[i.val] = true ∧ L out i1 = ok r) ∨
         (acc.elem l[i.val] = false ∧ ∃ y out1, R y l[i.val] ∧ out1.val = out.val ++ [y] ∧
            L out1 i1 = ok r))) ∨
      (l.length ≤ i.val ∧ r = out)) :
    ∀ out i r, i.val ≤ l.length → List.Forall₂ R out.val (l.take i.val).eraseDups →
      L out i = ok r → List.Forall₂ R r.val l.eraseDups := by
  intro out i r hil ho h
  induction hm : l.length - i.val generalizing out i with
  | zero =>
    rcases step out _ i r ho h with ⟨hi, _⟩ | ⟨hi, rfl⟩
    · omega
    · rwa [List.take_of_length_le hi] at ho
  | succ m ih =>
    rcases step out _ i r ho h with ⟨hi, i1, hi1, ⟨he, h1⟩ | ⟨he, y, out1, hy, ho1, h1⟩⟩ | ⟨hi, rfl⟩
    · refine ih out i1 (by omega) ?_ h1 (by omega)
      rw [hi1, eraseDups_take_succ l hi, ite_eq_left he]; exact ho
    · refine ih out1 i1 (by omega) ?_ h1 (by omega)
      rw [hi1, eraseDups_take_succ l hi, ite_eq_right (by rw [he]; exact Bool.false_ne_true), ho1]
      exact List.rel_append ho (.cons hy .nil)
    · omega

/-! ### Duplicates, filters and maps -/

theorem erase_dups_uids_rel {us : alloc.vec.Vec cedarc_kernel.types.Uid} {us' : List EntityUID}
    (hu : List.Forall₂ RUid us.val us') {r} (h : cedarc_kernel.irhelp.erase_dups_uids us = ok r) :
    List.Forall₂ RUid r.val us'.eraseDups := by
  have hl := hu.length_eq
  refine dedup_loop RUid us' (fun out i => cedarc_kernel.irhelp.erase_dups_uids_loop us out i)
    (fun out acc i r ho h => ?_) _ 0#usize r (by simp) (by simp) h
  rw [cedarc_kernel.irhelp.erase_dups_uids_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < us'.length := by omega
    obtain ⟨u, hu1, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hu1
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have e := hu.get hi hil
    simp only [List.get_eq_getElem] at e
    have eb := uids_contain_rel ho e hb
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    refine Or.inl ⟨hil, i2, add1_eq_ok hi2, ?_⟩
    split at ho1
    · simp only [Result.ok.injEq] at ho1; subst ho1
      exact Or.inl ⟨by rw [← eb]; assumption, h4⟩
    · obtain ⟨u1, hu2, h5⟩ := bind_eq_ok ho1
      rw [clone_uid_ok _ _ hu2] at h5
      exact Or.inr ⟨by rw [← eb]; simpa using ‹¬ b = true›, _, out1, e, push_eq_ok h5, h4⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem irhelp_names_contain_rel {ns : alloc.vec.Vec cedarc_kernel.types.Name} {ns' : List Name}
    (hu : List.Forall₂ RName ns.val ns') {n : cedarc_kernel.types.Name} {n' : Name} (hx : RName n n')
    {r : Bool} (h : cedarc_kernel.irhelp.names_contain ns n = ok r) : r = ns'.elem n' := by
  rw [elem_eq_any]
  refine any_rel ns' _ (cedarc_kernel.irhelp.names_contain_loop ns n) (fun i r h => ?_) h
  have hll := hu.length_eq
  rw [cedarc_kernel.irhelp.names_contain_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < ns'.length := by omega
    obtain ⟨c, hc, h1⟩ := bind_eq_ok h
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    obtain ⟨_, rfl⟩ := index_eq_ok hc
    have ec := hu.get hi hil
    simp only [List.get_eq_getElem] at ec
    have ee := name_eq_rel ec hx hb
    refine Or.inl ⟨hil, ?_⟩
    split at h2
    · simp only [Result.ok.injEq] at h2; subst h2
      exact Or.inl ⟨by simpa [ee] using ‹b = true›, rfl⟩
    · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      exact Or.inr ⟨by simpa [ee] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem erase_dups_names_rel {ns : alloc.vec.Vec cedarc_kernel.types.Name} {ns' : List Name}
    (hu : List.Forall₂ RName ns.val ns') {r} (h : cedarc_kernel.irhelp.erase_dups_names ns = ok r) :
    List.Forall₂ RName r.val ns'.eraseDups := by
  have hl := hu.length_eq
  refine dedup_loop RName ns' (fun out i => cedarc_kernel.irhelp.erase_dups_names_loop ns out i)
    (fun out acc i r ho h => ?_) _ 0#usize r (by simp) (by simp) h
  rw [cedarc_kernel.irhelp.erase_dups_names_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < ns'.length := by omega
    obtain ⟨u, hu1, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hu1
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have e := hu.get hi hil
    simp only [List.get_eq_getElem] at e
    have eb := irhelp_names_contain_rel ho e hb
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    refine Or.inl ⟨hil, i2, add1_eq_ok hi2, ?_⟩
    split at ho1
    · simp only [Result.ok.injEq] at ho1; subst ho1
      exact Or.inl ⟨by rw [← eb]; assumption, h4⟩
    · obtain ⟨u1, hu2, h5⟩ := bind_eq_ok ho1
      rw [clone_name_ok _ _ hu2] at h5
      exact Or.inr ⟨by rw [← eb]; simpa using ‹¬ b = true›, _, out1, e, push_eq_ok h5, h4⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem envs_of_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {us : alloc.vec.Vec cedarc_kernel.types.Uid}
    {us' : List EntityUID} (hu : List.Forall₂ RUid us.val us') {r}
    (h : cedarc_kernel.irhelp.envs_of envs us = ok r) :
    List.Forall₂ REnv r.val (envsOf envs' us') := by
  have hl := he.length_eq
  have := fm_loop REnv envs' (fun env => if us'.contains env.reqty.action then some env else none)
    (fun out i => cedarc_kernel.irhelp.envs_of_loop envs us out i) (fun out i r h => ?_) _ 0#usize r []
    (by simp) h
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
      filterMap_ite] at this
    exact this
  rw [cedarc_kernel.irhelp.envs_of_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < envs'.length := by omega
    obtain ⟨e, he1, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok he1
    have ee := he.get hi hil
    simp only [List.get_eq_getElem] at ee
    simp only [deref_bind] at h1
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have eb := uids_contain_rel hu ee.2.2.2.1 hb
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    refine Or.inl ⟨hil, i2, add1_eq_ok hi2, ?_⟩
    split at ho1
    · obtain ⟨e1, he2, h5⟩ := bind_eq_ok ho1
      rw [clone_env_ok _ _ he2] at h5
      refine Or.inr ⟨_, _, out1, ?_, ee, push_eq_ok h5, h4⟩
      rw [ite_eq_left (by simpa [eb] using ‹b = true›)]
    · simp only [Result.ok.injEq] at ho1; subst ho1
      refine Or.inl ⟨?_, h4⟩
      rw [ite_eq_right (by simpa [eb] using ‹¬ b = true›)]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem envs_of_type_rel (v : cedarc_kernel.types.RequestVar) {envs : alloc.vec.Vec cedarc_kernel.types.Env}
    {envs' : List TypeEnv} (he : List.Forall₂ REnv envs.val envs') {t : cedarc_kernel.types.Name}
    {t' : EntityType} (ht : RName t t') {r}
    (h : cedarc_kernel.irhelp.envs_of_type v envs t = ok r) :
    List.Forall₂ REnv r.val (envs'.filter (varType (absVar v) · == t')) := by
  have hl := he.length_eq
  have := fm_loop REnv envs' (fun env => if varType (absVar v) env == t' then some env else none)
    (fun out i => cedarc_kernel.irhelp.envs_of_type_loop v envs t out i) (fun out i r h => ?_) _
    0#usize r [] (by simp) h
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
      filterMap_ite] at this
    exact this
  rw [cedarc_kernel.irhelp.envs_of_type_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < envs'.length := by omega
    obtain ⟨e, he1, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok he1
    have ee := he.get hi hil
    simp only [List.get_eq_getElem] at ee
    obtain ⟨n, hn, h2⟩ := bind_eq_ok h1
    have en := var_type_rel v ee hn
    obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
    have eb := name_eq_rel en ht hb
    obtain ⟨out1, ho1, h4⟩ := bind_eq_ok h3
    obtain ⟨i2, hi2, h5⟩ := bind_eq_ok h4
    refine Or.inl ⟨hil, i2, add1_eq_ok hi2, ?_⟩
    split at ho1
    · obtain ⟨e1, he2, h6⟩ := bind_eq_ok ho1
      rw [clone_env_ok _ _ he2] at h6
      refine Or.inr ⟨_, _, out1, ?_, ee, push_eq_ok h6, h5⟩
      rw [ite_eq_left (by rw [beq_eq_decide, ← eb]; assumption)]
    · simp only [Result.ok.injEq] at ho1; subst ho1
      refine Or.inl ⟨?_, h5⟩
      rw [ite_eq_right (by rw [beq_eq_decide, ← eb]; assumption)]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem env_actions_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {r}
    (h : cedarc_kernel.irhelp.env_actions envs = ok r) :
    List.Forall₂ RUid r.val (envActions envs') := by
  have hl := he.length_eq
  unfold cedarc_kernel.irhelp.env_actions at h
  obtain ⟨acts, ha, h1⟩ := bind_eq_ok h
  have := fm_loop RUid envs' (fun env => some env.reqty.action)
    (fun out i => cedarc_kernel.irhelp.env_actions_loop envs out i) (fun out i r h => ?_) _
    0#usize acts [] (by simp) ha
  · simp only [List.drop_zero, List.nil_append, show (0#usize : Usize).val = 0 from rfl,
      filterMap_some] at this
    exact erase_dups_uids_rel this h1
  rw [cedarc_kernel.irhelp.env_actions_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < envs'.length := by omega
    obtain ⟨e, he1, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok he1
    have ee := he.get hi hil
    simp only [List.get_eq_getElem] at ee
    simp only [deref_bind] at h1
    obtain ⟨u, hu, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    rw [clone_uid_ok _ _ hu] at ho1
    exact Or.inl ⟨hil, i2, add1_eq_ok hi2, Or.inr ⟨_, _, out1, rfl, ee.2.2.2.1, push_eq_ok ho1, h4⟩⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-! ### `largestLast` -/

section
variable {S T U : Type} (SI : cedarc_kernel.irhelp.SizeOf S T) (s : S) (R : T → U → Prop)
  (size : U → Nat)

/-- The Rust `size` computes `size` on related elements, and `dup` keeps the relation. -/
def SizeRel : Prop :=
  (∀ x x' n, R x x' → SI.size s x = ok n → n.val = size x') ∧
  (∀ x x' z, R x x' → SI.dup s x = ok z → R z x')

variable {SI s R size}

theorem largestLast_cons2 (a b : U) (l : List U) :
    largestLast size (a :: b :: l) =
      if size b < size a then b :: largestLast size (a :: l) else a :: largestLast size (b :: l) := by
  rw [largestLast]

theorem largest_last_loop_rel (hs : SizeRel SI s R size) {xs : alloc.vec.Vec T} {xl : List U}
    (hx : List.Forall₂ R xs.val xl) :
    ∀ (m : Nat) (out : alloc.vec.Vec T) (acc : List U) (cur j : Usize) (a : U) o (c' : Usize),
      xs.val.length - j.val = m → j.val ≤ xs.val.length → cur.val < j.val →
      xl[cur.val]? = some a → List.Forall₂ R out.val acc →
      cedarc_kernel.irhelp.largest_last_loop SI s xs out cur j = ok (o, c') →
      ∃ acc' a', xl[c'.val]? = some a' ∧ List.Forall₂ R o.val acc' ∧
        acc' ++ [a'] = acc ++ largestLast size (a :: xl.drop j.val) := by
  have hl := hx.length_eq
  intro m
  induction m with
  | zero =>
    intro out acc cur j a o c' hm hj hc ha ho h
    rw [cedarc_kernel.irhelp.largest_last_loop.eq_1] at h
    rw [ite_eq_right (by rw [usize_lt_len]; omega)] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨acc, a, ha, ho, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]; simp [largestLast]
  | succ m ih =>
    intro out acc cur j a o c' hm hj hc ha ho h
    rw [cedarc_kernel.irhelp.largest_last_loop.eq_1] at h
    rw [ite_eq_left (by rw [usize_lt_len]; omega)] at h
    have hjl : j.val < xl.length := by omega
    have hcl : cur.val < xl.length := by omega
    have ea : a = xl[cur.val] := by
      rw [List.getElem?_eq_getElem hcl] at ha; exact (Option.some.inj ha).symm
    subst ea
    obtain ⟨t, ht, h1⟩ := bind_eq_ok h
    obtain ⟨hjx, rfl⟩ := index_eq_ok ht
    obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
    obtain ⟨t1, ht1, h3⟩ := bind_eq_ok h2
    obtain ⟨hcx, rfl⟩ := index_eq_ok ht1
    obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    obtain ⟨⟨out1, cur1⟩, hp, h5⟩ := bind_eq_ok h4
    obtain ⟨j1, hj1, h6⟩ := bind_eq_ok h5
    have ej1 := add1_eq_ok hj1
    have ej := hx.get hjx hjl
    have ec := hx.get hcx hcl
    simp only [List.get_eq_getElem] at ej ec
    have e1 := hs.1 _ _ _ ej hi1
    have e2 := hs.1 _ _ _ ec hi2
    rw [List.drop_eq_getElem_cons hjl, largestLast_cons2]
    split at hp
    · rename_i hlt; rw [UScalar.lt_equiv] at hlt
      obtain ⟨t2, ht2, h7⟩ := bind_eq_ok hp
      obtain ⟨out2, ho2, h8⟩ := bind_eq_ok h7
      simp only [Result.ok.injEq, Prod.mk.injEq] at h8
      obtain ⟨rfl, rfl⟩ := h8
      have := ih _ (acc ++ [xl[j.val]]) cur j1 xl[cur.val] o c' (by omega) (by omega) (by omega)
        (List.getElem?_eq_getElem hcl) (by rw [push_eq_ok ho2]; exact List.rel_append ho (.cons (hs.2 _ _ _ ej ht2) .nil)) h6
      rw [ite_eq_left (by omega)]
      obtain ⟨acc', a', h1', h2', h3'⟩ := this
      refine ⟨acc', a', h1', h2', ?_⟩
      rw [h3', ej1]; simp
    · rename_i hlt; rw [UScalar.lt_equiv] at hlt
      obtain ⟨t2, ht2, h7⟩ := bind_eq_ok hp
      obtain ⟨out2, ho2, h8⟩ := bind_eq_ok h7
      simp only [Result.ok.injEq, Prod.mk.injEq] at h8
      obtain ⟨rfl, rfl⟩ := h8
      have := ih _ (acc ++ [xl[cur.val]]) j j1 xl[j.val] o c' (by omega) (by omega) (by omega)
        (List.getElem?_eq_getElem hjl) (by rw [push_eq_ok ho2]; exact List.rel_append ho (.cons (hs.2 _ _ _ ec ht2) .nil)) h6
      rw [ite_eq_right (by omega)]
      obtain ⟨acc', a', h1', h2', h3'⟩ := this
      refine ⟨acc', a', h1', h2', ?_⟩
      rw [h3', ej1]; simp

theorem largest_last_rel (hs : SizeRel SI s R size) {xs : alloc.vec.Vec T} {xl : List U}
    (hx : List.Forall₂ R xs.val xl) {r}
    (h : cedarc_kernel.irhelp.largest_last SI s xs = ok r) :
    List.Forall₂ R r.val (largestLast size xl) := by
  have hl := hx.length_eq
  unfold cedarc_kernel.irhelp.largest_last at h
  dsimp only at h
  split at h
  · rename_i h0; rw [len_eq_zero] at h0
    simp only [Result.ok.injEq] at h; subst h
    rw [List.length_eq_zero_iff.mp (by omega : xl.length = 0)]; simp [largestLast]
  · rename_i h0; rw [len_eq_zero] at h0
    obtain ⟨⟨out, cur⟩, hp, h1⟩ := bind_eq_ok h
    obtain ⟨t, ht, h2⟩ := bind_eq_ok h1
    obtain ⟨hcx, rfl⟩ := index_eq_ok ht
    obtain ⟨t1, ht1, h3⟩ := bind_eq_ok h2
    have hx0 : 0 < xl.length := by omega
    obtain ⟨acc', a', h1', h2', h3'⟩ := largest_last_loop_rel hs hx _ _ [] 0#usize 1#usize xl[0] out cur
      rfl (by simp; omega) (by simp) (by simp [List.getElem?_eq_getElem hx0]) (by simp) hp
    have ec := hx.get hcx (by omega)
    simp only [List.get_eq_getElem] at ec
    rw [List.getElem?_eq_getElem (by omega)] at h1'
    have ea := Option.some.inj h1'; subst ea
    rw [push_eq_ok h3]
    have ex : xl = xl[0] :: xl.drop 1 := by
      have := List.drop_eq_getElem_cons hx0; simpa using this
    have e : largestLast size xl = acc' ++ [xl[cur.val]] := by
      rw [h3']
      exact (congrArg (largestLast size) ex).trans (by simp)
    rw [e]; exact List.rel_append h2' (.cons (hs.2 _ _ _ ec ht1) .nil)

end

/-! ### Classes -/

section
variable {C K A κ α : Type} [BEq κ] (CI : cedarc_kernel.irhelp.Class C K A) (c : C)
  (RK : K → κ → Prop) (RA : A → α → Prop)

/-- The Rust key equality computes `==` on related keys, and the copies keep the relations. -/
def ClassRel : Prop :=
  (∀ a a' b b' r, RK a a' → RK b b' → CI.key_eq c a b = ok r → r = (a' == b')) ∧
  (∀ k k' z, RK k k' → CI.dup_key c k = ok z → RK z k') ∧
  (∀ x x' z, RA x x' → CI.dup c x = ok z → RA z x')

/-- A class: its key and its elements. -/
def RGroup (p : K × alloc.vec.Vec A) (q : κ × List α) : Prop :=
  RK p.1 q.1 ∧ List.Forall₂ RA p.2.val q.2

variable {CI c RK RA}

theorem addToClass_none (k : κ) (x : α) :
    ∀ gl : List (κ × List α), (∀ j (hj : j < gl.length), (gl[j].1 == k) = false) →
      addToClass k x gl = gl ++ [(k, [x])]
  | [], _ => rfl
  | (k', xs) :: gs, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    simp only [addToClass, h0, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.cons.injEq,
      true_and]
    exact addToClass_none k x gs (fun j hj => by
      have := h (j + 1) (by simp; omega); simpa only [List.getElem_cons_succ] using this)

theorem addToClass_some (k : κ) (x : α) :
    ∀ (gl : List (κ × List α)) (j : Nat) (hj : j < gl.length), (gl[j].1 == k) = true →
      (∀ i (hi : i < j), (gl[i].1 == k) = false) →
      addToClass k x gl = gl.set j (gl[j].1, gl[j].2 ++ [x])
  | [], _, hj, _, _ => by simp at hj
  | (k', xs) :: gs, 0, _, hk, _ => by
    simp only [List.getElem_cons_zero] at hk
    simp [addToClass, hk]
  | (k', xs) :: gs, j + 1, hj, hk, hb => by
    have h0 := hb 0 (by omega)
    simp only [List.getElem_cons_zero] at h0
    simp only [addToClass, h0, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ,
      List.set_cons_succ, List.cons.injEq, true_and]
    exact addToClass_some k x gs j (by simpa using hj) (by simpa using hk)
      (fun i hi => by simpa using hb (i + 1) (by omega))

theorem forall₂_set {β γ : Type} {R : β → γ → Prop} {l : List β} {l' : List γ}
    (h : List.Forall₂ R l l') : ∀ (j : Nat) {y y'}, R y y' → List.Forall₂ R (l.set j y) (l'.set j y') := by
  induction h with
  | nil => intro j y y' _; simp
  | cons hab _ ih =>
    intro j y y' hy
    cases j with
    | zero => exact .cons hy ‹_›
    | succ j => exact .cons hab (ih j hy)

theorem add_to_class_rel (hc : ClassRel CI c RK RA) {gs : alloc.vec.Vec (K × alloc.vec.Vec A)}
    {gl : List (κ × List α)} (hg : List.Forall₂ (RGroup RK RA) gs.val gl) {k : K} {k' : κ}
    (hk : RK k k') {x : A} {x' : α} (hx : RA x x') {r}
    (h : cedarc_kernel.irhelp.add_to_class CI c k x gs = ok r) :
    List.Forall₂ (RGroup RK RA) r.val (addToClass k' x' gl) := by
  have hl := hg.length_eq
  unfold cedarc_kernel.irhelp.add_to_class at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  have := find_loop gl.length (fun j => ∃ hj : j < gl.length, (gl[j].1 == k') = true)
    (cedarc_kernel.irhelp.find_class_loop CI c k gs) (by
      intro j r h
      rw [cedarc_kernel.irhelp.find_class_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        have hj : j.val < gl.length := by omega
        obtain ⟨p, hp, h2⟩ := bind_eq_ok h
        obtain ⟨hpx, rfl⟩ := index_eq_ok hp
        obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
        have e := hg.get hpx hj
        simp only [List.get_eq_getElem] at e
        have eb := hc.1 _ _ _ _ _ e.1 hk hb
        refine Or.inl ⟨hj, ?_⟩
        split at h3
        · simp only [Result.ok.injEq] at h3; subst h3
          exact Or.inl ⟨⟨hj, by rw [← eb]; assumption⟩, rfl⟩
        · obtain ⟨j1, hj1, h4⟩ := bind_eq_ok h3
          exact Or.inr ⟨fun ⟨_, h⟩ => by simp_all, j1, add1_eq_ok hj1, h4⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize o ho
  obtain ⟨hnone, hsome⟩ := this
  cases o with
  | none =>
    have hn := hnone rfl
    rw [addToClass_none k' x' gl (fun j hj => by
      have := hn j (by simp) hj
      cases e : (gl[j].1 == k') <;> simp_all)]
    obtain ⟨xs, hxs, h2⟩ := bind_eq_ok h1
    rw [push_eq_ok h2]
    refine List.rel_append hg (.cons ⟨hk, ?_⟩ .nil)
    rw [push_eq_ok hxs]; exact .cons hx .nil
  | some j =>
    obtain ⟨_, hjl, ⟨_, hjk⟩, hbefore⟩ := hsome j rfl
    rw [addToClass_some k' x' gl j hjl hjk (fun i hi => by
      have := hbefore i (by simp) hi
      cases e : (gl[i].1 == k') <;> simp_all)]
    obtain ⟨⟨⟨t, v⟩, back⟩, hm, h2⟩ := bind_eq_ok h1
    obtain ⟨hjx, et, hback⟩ := index_mut_eq_ok hm
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
    simp only [Result.ok.injEq] at h3; subst h3
    have e := hg.get hjx hjl
    simp only [List.get_eq_getElem] at e
    rw [← et] at e
    rw [hback]
    refine forall₂_set hg j ⟨e.1, ?_⟩
    rw [push_eq_ok hv1]; exact List.rel_append e.2 (.cons hx .nil)

theorem group_by_key_rel (hc : ClassRel CI c RK RA) {keys : alloc.vec.Vec K}
    {xs : alloc.vec.Vec A} {xl : List α} (key : α → κ)
    (hk : List.Forall₂ RK keys.val (xl.map key)) (hx : List.Forall₂ RA xs.val xl) {r}
    (h : cedarc_kernel.irhelp.group_by_key CI c keys xs = ok r) :
    List.Forall₂ (RGroup RK RA) r.val (groupByKey key xl) := by
  have hl := hx.length_eq
  have hkl := hk.length_eq
  simp only [List.length_map] at hkl
  suffices H : ∀ (m : Nat) (gs : alloc.vec.Vec (K × alloc.vec.Vec A)) (i : Usize) r,
      xl.length - i.val = m → i.val ≤ xl.length →
      List.Forall₂ (RGroup RK RA) gs.val ((xl.take i.val).foldl (fun gs x => addToClass (key x) x gs) []) →
      cedarc_kernel.irhelp.group_by_key_loop CI c keys xs gs i = ok r →
      List.Forall₂ (RGroup RK RA) r.val (groupByKey key xl) from
    H _ _ 0#usize r rfl (by simp) (by simp) h
  intro m
  induction m with
  | zero =>
    intro gs i r hm hi hg h
    rw [cedarc_kernel.irhelp.group_by_key_loop.eq_1] at h
    rw [ite_eq_right (by rw [usize_lt_len]; omega)] at h
    simp only [Result.ok.injEq] at h; subst h
    rwa [List.take_of_length_le (by omega)] at hg
  | succ m ih =>
    intro gs i r hm hi hg h
    rw [cedarc_kernel.irhelp.group_by_key_loop.eq_1] at h
    rw [ite_eq_left (by rw [usize_lt_len]; omega), ite_eq_left (by rw [usize_lt_len]; omega)] at h
    have hil : i.val < xl.length := by omega
    obtain ⟨t, ht, h1⟩ := bind_eq_ok h
    obtain ⟨htx, rfl⟩ := index_eq_ok ht
    obtain ⟨t1, ht1, h2⟩ := bind_eq_ok h1
    obtain ⟨t2, ht2, h3⟩ := bind_eq_ok h2
    obtain ⟨hxx, rfl⟩ := index_eq_ok ht2
    obtain ⟨t3, ht3, h4⟩ := bind_eq_ok h3
    obtain ⟨gs1, hgs1, h5⟩ := bind_eq_ok h4
    obtain ⟨i3, hi3, h6⟩ := bind_eq_ok h5
    have ek := hk.get htx (by simp; omega)
    have ex := hx.get hxx hil
    simp only [List.get_eq_getElem, List.getElem_map] at ek ex
    refine ih gs1 i3 r (by have := add1_eq_ok hi3; omega) (by have := add1_eq_ok hi3; omega) ?_ h6
    rw [add1_eq_ok hi3, List.take_succ_eq_append_getElem hil, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact add_to_class_rel hc hg (hc.2.1 _ _ _ ek ht1) (hc.2.2 _ _ _ ex ht3) hgs1

end

/-! ### Pinned groups and groups of environments -/

theorem key_is_rel {o : Option cedarc_kernel.types.Uid} {o' : Option EntityUID} (ho : ROpt RUid o o')
    {u : cedarc_kernel.types.Uid} {u' : EntityUID} (hu : RUid u u') {r}
    (h : cedarc_kernel.irhelp.key_is o u = ok r) : r = (o' == some u') := by
  unfold cedarc_kernel.irhelp.key_is at h
  cases o <;> cases o' <;> simp only [ROpt] at ho
  · simp only [Result.ok.injEq] at h; subst h; rfl
  · rename_i x y
    rw [uid_eq_rel ho hu h]
    by_cases e : y = u' <;> simp [e]

theorem with_key_rel {C A α : Type} {CI : cedarc_kernel.irhelp.Class C cedarc_kernel.types.Uid A}
    {c : C} {RA : A → α → Prop} (hd : ∀ x x' z, RA x x' → CI.dup c x = ok z → RA z x')
    (key : α → Option EntityUID) {keys : alloc.vec.Vec (Option cedarc_kernel.types.Uid)}
    {xs : alloc.vec.Vec A} {xl : List α}
    (hk : List.Forall₂ (ROpt RUid) keys.val (xl.map key)) (hx : List.Forall₂ RA xs.val xl)
    {u : cedarc_kernel.types.Uid} {u' : EntityUID} (hu : RUid u u') {r}
    (h : cedarc_kernel.irhelp.with_key CI c keys xs u = ok r) :
    List.Forall₂ RA r.val (xl.filter fun x => key x == some u') := by
  have hl := hx.length_eq
  have hkl := hk.length_eq
  simp only [List.length_map] at hkl
  have := fm_loop RA xl (fun x => if key x == some u' then some x else none)
    (fun out i => cedarc_kernel.irhelp.with_key_loop CI c keys xs u out i) (fun out i r h => ?_) _
    0#usize r [] (by simp) h
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
      filterMap_ite] at this
    exact this
  rw [cedarc_kernel.irhelp.with_key_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    rw [ite_eq_left (by rw [usize_lt_len]; omega)] at h
    have hil : i.val < xl.length := by omega
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    obtain ⟨hox, rfl⟩ := index_eq_ok ho
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have ek := hk.get hox (by simp; omega)
    simp only [List.get_eq_getElem, List.getElem_map] at ek
    have eb := key_is_rel ek hu hb
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
    refine Or.inl ⟨hil, i3, add1_eq_ok hi3, ?_⟩
    split at ho1
    · obtain ⟨t, ht, h5⟩ := bind_eq_ok ho1
      obtain ⟨htx, rfl⟩ := index_eq_ok ht
      obtain ⟨t1, ht1, h6⟩ := bind_eq_ok h5
      have ex := hx.get htx hil
      simp only [List.get_eq_getElem] at ex
      refine Or.inr ⟨_, _, out1, ?_, hd _ _ _ ex ht1, push_eq_ok h6, h4⟩
      rw [ite_eq_left (by rw [← eb]; assumption)]
    · simp only [Result.ok.injEq] at ho1; subst ho1
      refine Or.inl ⟨?_, h4⟩
      rw [ite_eq_right (by rw [← eb]; assumption)]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem pinned_groups_rel {C A α : Type} {CI : cedarc_kernel.irhelp.Class C cedarc_kernel.types.Uid A}
    {c : C} {RA : A → α → Prop} (hd : ∀ x x' z, RA x x' → CI.dup c x = ok z → RA z x')
    (key : α → Option EntityUID) {keys : alloc.vec.Vec (Option cedarc_kernel.types.Uid)}
    {xs : alloc.vec.Vec A} {xl : List α}
    (hk : List.Forall₂ (ROpt RUid) keys.val (xl.map key)) (hx : List.Forall₂ RA xs.val xl) {r}
    (h : cedarc_kernel.irhelp.pinned_groups CI c keys xs = ok r) :
    List.Forall₂ (RGroup RUid RA) r.val (pinnedGroups key xl) := by
  have hkl := hk.length_eq
  unfold cedarc_kernel.irhelp.pinned_groups at h
  obtain ⟨some1, hs1, h1⟩ := bind_eq_ok h
  obtain ⟨ks, hks, h2⟩ := bind_eq_ok h1
  have e1 := fm_loop RUid (xl.map key) (fun o => o)
    (fun out i => cedarc_kernel.irhelp.pinned_groups_loop0 keys out i) (fun out i r h => ?_) _
    0#usize some1 [] (by simp) hs1
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
      List.filterMap_map] at e1
    change List.Forall₂ RUid some1.val (xl.filterMap key) at e1
    have e2 := erase_dups_uids_rel e1 hks
    have hl2 := e2.length_eq
    have e3 := fm_loop (RGroup RUid RA) (xl.filterMap key).eraseDups
      (fun k => some (k, xl.filter fun x => key x == some k))
      (fun out j => cedarc_kernel.irhelp.pinned_groups_loop1 CI c keys xs ks out j)
      (fun out j r h => ?_) _ 0#usize r [] (by simp) h2
    · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
        filterMap_some] at e3
      exact e3
    rw [cedarc_kernel.irhelp.pinned_groups_loop1.eq_1] at h
    split at h
    · rename_i hj; rw [usize_lt_len] at hj
      have hjl : j.val < (xl.filterMap key).eraseDups.length := by omega
      obtain ⟨u, hu, h3⟩ := bind_eq_ok h
      obtain ⟨hux, rfl⟩ := index_eq_ok hu
      obtain ⟨u1, hu1, h4⟩ := bind_eq_ok h3
      obtain ⟨w, hw, h5⟩ := bind_eq_ok h4
      obtain ⟨out1, ho1, h6⟩ := bind_eq_ok h5
      obtain ⟨j1, hj1, h7⟩ := bind_eq_ok h6
      have eu := e2.get hux hjl
      simp only [List.get_eq_getElem] at eu
      rw [clone_uid_ok _ _ hu1] at ho1
      exact Or.inl ⟨hjl, j1, add1_eq_ok hj1, Or.inr ⟨_, _, out1, rfl,
        ⟨eu, with_key_rel hd key hk hx eu hw⟩, push_eq_ok ho1, h7⟩⟩
    · rename_i hj; rw [usize_lt_len] at hj
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩
  rw [cedarc_kernel.irhelp.pinned_groups_loop0.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < (xl.map key).length := by omega
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    obtain ⟨hox, rfl⟩ := index_eq_ok ho
    have ek := hk.get hox hil
    simp only [List.get_eq_getElem] at ek
    obtain ⟨out1, ho1, h2⟩ := bind_eq_ok h1
    obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
    refine Or.inl ⟨hil, i2, add1_eq_ok hi2, ?_⟩
    revert ek ho1
    cases (↑keys : List _)[i.val] <;> cases (xl.map key)[i.val] <;> intro ek ho1 <;>
      simp only [ROpt] at ek
    · simp only [Result.ok.injEq] at ho1; subst ho1; exact Or.inl ⟨rfl, h3⟩
    · obtain ⟨u, hu, h4⟩ := bind_eq_ok ho1
      rw [clone_uid_ok _ _ hu] at h4
      exact Or.inr ⟨_, _, out1, rfl, ek, push_eq_ok h4, h3⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem clone_envs_ok (envs : alloc.vec.Vec cedarc_kernel.types.Env) {r}
    (h : cedarc_kernel.irhelp.clone_envs envs = ok r) : r = envs := by
  have := fm_loop (fun y x => y = x) envs.val (fun x => some x)
    (fun out i => cedarc_kernel.irhelp.clone_envs_loop envs out i) (fun out i r h => ?_) _
    0#usize r [] (by simp) h
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
      List.filterMap_some, List.forall₂_eq_eq_eq] at this
    exact (alloc.vec.Vec.eq_iff _ _).mpr this
  rw [cedarc_kernel.irhelp.clone_envs_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨e, he, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok he
    obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    rw [clone_env_ok _ _ he1] at ho1
    exact Or.inl ⟨hi, i2, add1_eq_ok hi2, Or.inr ⟨_, _, out1, rfl, rfl, push_eq_ok ho1, h4⟩⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-- A group of environments: its entity type and its environments. -/
def REnvGroup (p : cedarc_kernel.types.Name × alloc.vec.Vec cedarc_kernel.types.Env)
    (q : EntityType × List TypeEnv) : Prop :=
  RName p.1 q.1 ∧ List.Forall₂ REnv p.2.val q.2

theorem env_group_size_rel :
    SizeRel cedarc_kernel.irhelp.EnvGroupSize.Insts.Cedarc_kernelIrhelpSizeOfPairNameVecEnv ()
      REnvGroup (·.2.length) := by
  refine ⟨fun x x' n hx h => ?_, fun x x' z hx h => ?_⟩
  · rcases x with ⟨xn, xv⟩
    change ok (alloc.vec.Vec.len xv) = ok n at h
    simp only [Result.ok.injEq] at h; subst h
    simpa using hx.2.length_eq
  · rcases x with ⟨xn, xv⟩
    change (do
      let n1 ← cedarc_kernel.clone.clone_name xn
      let v1 ← cedarc_kernel.irhelp.clone_envs xv
      ok (n1, v1)) = ok z at h
    obtain ⟨n1, hn1, h1⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    rw [clone_name_ok _ _ hn1, clone_envs_ok _ hv1]; exact hx

theorem groups_of_rel (v : cedarc_kernel.types.RequestVar) {envs : alloc.vec.Vec cedarc_kernel.types.Env}
    {envs' : List TypeEnv} (he : List.Forall₂ REnv envs.val envs') {r}
    (h : cedarc_kernel.irhelp.groups_of v envs = ok r) :
    List.Forall₂ REnvGroup r.val (groupsOf (absVar v) envs') := by
  have hl := he.length_eq
  unfold cedarc_kernel.irhelp.groups_of at h
  obtain ⟨tys, htys, h1⟩ := bind_eq_ok h
  obtain ⟨ts, hts, h2⟩ := bind_eq_ok h1
  obtain ⟨gs, hgs, h3⟩ := bind_eq_ok h2
  have e1 := fm_loop RName envs' (fun env => some (varType (absVar v) env))
    (fun out i => cedarc_kernel.irhelp.groups_of_loop0 v envs out i) (fun out i r h => ?_) _
    0#usize tys [] (by simp) htys
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
      filterMap_some] at e1
    have e2 := erase_dups_names_rel e1 hts
    have hl2 := e2.length_eq
    have e3 := fm_loop REnvGroup (envs'.map (varType (absVar v))).eraseDups
      (fun t => some (t, envs'.filter (varType (absVar v) · == t)))
      (fun out j => cedarc_kernel.irhelp.groups_of_loop1 v envs ts out j)
      (fun out j r h => ?_) _ 0#usize gs [] (by simp) hgs
    · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
        filterMap_some] at e3
      exact largest_last_rel env_group_size_rel e3 h3
    rw [cedarc_kernel.irhelp.groups_of_loop1.eq_1] at h
    split at h
    · rename_i hj; rw [usize_lt_len] at hj
      have hjl : j.val < (envs'.map (varType (absVar v))).eraseDups.length := by omega
      obtain ⟨n, hn, h4⟩ := bind_eq_ok h
      obtain ⟨hnx, rfl⟩ := index_eq_ok hn
      obtain ⟨n1, hn1, h5⟩ := bind_eq_ok h4
      obtain ⟨w, hw, h6⟩ := bind_eq_ok h5
      obtain ⟨out1, ho1, h7⟩ := bind_eq_ok h6
      obtain ⟨j1, hj1, h8⟩ := bind_eq_ok h7
      have en := e2.get hnx hjl
      simp only [List.get_eq_getElem] at en
      rw [clone_name_ok _ _ hn1] at ho1
      exact Or.inl ⟨hjl, j1, add1_eq_ok hj1, Or.inr ⟨_, _, out1, rfl,
        ⟨en, envs_of_type_rel v he en hw⟩, push_eq_ok ho1, h8⟩⟩
    · rename_i hj; rw [usize_lt_len] at hj
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩
  rw [cedarc_kernel.irhelp.groups_of_loop0.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < envs'.length := by omega
    obtain ⟨e, he1, h1⟩ := bind_eq_ok h
    obtain ⟨hex, rfl⟩ := index_eq_ok he1
    have ee := he.get hex hil
    simp only [List.get_eq_getElem] at ee
    obtain ⟨n, hn, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    exact Or.inl ⟨hil, i2, add1_eq_ok hi2, Or.inr ⟨_, _, out1, rfl, var_type_rel v ee hn,
      push_eq_ok ho1, h4⟩⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

end CedarcProofs
