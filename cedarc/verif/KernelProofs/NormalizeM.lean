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

import KernelProofs.Normalize
import KernelProofs.Comb
import KernelProofs.Assemble

/-!
# The typing of the re-associated policy

Refinement of `kernel/src/normalize.rs` against `CedarcSpec/Exec/Normalize.lean:139-292` (the
typing side: `annRes` … `normMerged`, ending in `norm_merged_rel`) and of `kernel/src/structure.rs`
against `annSafe` and `safeAnns` (`CedarcSpec/Exec/Structure.lean:86-97`). The function
arguments of `condM`, `condsM`, `policyM` and `andR` are data in Rust (`CondF`, `CondsF`);
`condFn` and `condsFn` are the Lean functions they stand for, and each Rust function that applies
one is related to the Lean function applied to the related typing. `policyD 3 f` is `policyM f`
(`policyM_eq`). An `Err` result (a count that does not fit in a `usize`) is outside these
statements.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open cedarc_kernel.normalize

namespace KernelProofs

open Cedarc Cedarc.Normalize

/-- The record `mk ty` of `Merged.andSlim`. -/
def andMk (s1' s2' : Merged.Slim) (ty : BoolType) : Merged.Slim :=
  { ty := .bool ty, safe := s1'.safe && s2'.safe,
    reads := andReads s1'.reads s2'.reads s1'.guards, guards := s1'.guards ++ s2'.guards }

/-- A Rust `Option Slim` against a Lean `Except Unit Slim`: `None` is `.error ()`. -/
def ROSlim : Option cedarc_kernel.types.Slim → Except Unit Merged.Slim → Prop
  | none, .error () => True
  | some s, .ok s' => RSlim s s'
  | _, _ => False

/-! ### Slim annotations -/

theorem and_slim_rel' {s1 s2 : cedarc_kernel.types.Slim} {s1' s2' : Merged.Slim}
    (h1 : RSlim s1 s1') (h2 : RSlim s2 s2') (bt : cedarc_kernel.types.BoolType) {s}
    (h : cedarc_kernel.comb.and_slim s1 s2 bt = ok s) :
    RSlim s (andMk s1' s2' (absBT bt)) := by
  unfold cedarc_kernel.comb.and_slim at h
  obtain ⟨t, ht', h4⟩ := bind_eq_ok h
  have e : t = (s2, s1.safe && s2.safe) := by
    revert ht'; cases s1.safe <;> simp <;> try (intro h; exact h.symm)
  subst e
  try dsimp only at h4
  obtain ⟨o, ho, h5⟩ := bind_eq_ok h4
  obtain ⟨v, hv, h6⟩ := bind_eq_ok h5
  simp only [Result.ok.injEq] at h6; subst h6
  refine ⟨by simp [andMk, RTy], ?_, and_reads_rel h1.2.2.1 h2.2.2.1 h1.2.2.2 ho,
    append_reads_rel h1.2.2.2 h2.2.2.2 hv⟩
  simp [andMk, h1.2.1, h2.2.1]

theorem merged_and_slim_rel {s1 : cedarc_kernel.types.Slim} {s1' : Merged.Slim} (h1 : RSlim s1 s1')
    {r2 : Option cedarc_kernel.types.Slim} {r2' : Except Unit Merged.Slim} (h2 : ROSlim r2 r2') {o}
    (h : merged_and_slim s1 r2 = ok o) : ROSlim o (Merged.andSlim s1' r2') := by
  have ht := h1.1
  unfold merged_and_slim at h
  unfold Merged.andSlim
  have mk : ∀ {s2 : cedarc_kernel.types.Slim} {s2' : Merged.Slim}, RSlim s2 s2' →
      ∀ bt s, cedarc_kernel.comb.and_slim s1 s2 bt = ok s →
      ROSlim (some s) (.ok (andMk s1' s2' (absBT bt))) :=
    fun hs bt s hs' => and_slim_rel' h1 hs bt hs'
  generalize s1.ty = t at h ht
  generalize s1'.ty = t' at ht
  cases t <;> cases t' <;> simp only [RTy] at ht <;> simp only [Result.ok.injEq] at h <;>
    try (subst h; simp [ROSlim])
  rename_i b b'
  subst ht
  cases b with
  | FF =>
    dsimp only at h
    obtain ⟨s, hs, h3⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h3; subst h3
    rw [clone_slim_ok _ _ hs]; simpa [absBT, ROSlim] using h1
  | _ =>
    cases r2 <;> cases r2' <;> simp only [ROSlim] at h2 <;> simp only [absBT] <;> dsimp only at h
    · simp only [Result.ok.injEq] at h; subst h; simp [ROSlim]
    rename_i s2 s2'
    have ht2 := h2.1
    cases hst : s2.ty <;> rw [hst] at h ht2 <;> cases hst' : s2'.ty <;> rw [hst'] at ht2 <;>
      simp only [RTy] at ht2 <;> simp only [Result.ok.injEq] at h <;>
      try (subst h; simp [ROSlim])
    rename_i c c'
    subst ht2
    have fin : ∀ bt, (do let s ← cedarc_kernel.comb.and_slim s1 s2 bt; ok (some s)) = ok o →
        ROSlim o (.ok (andMk s1' s2' (absBT bt))) := by
      intro bt h
      obtain ⟨s, hs, h3⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h3; subst h3
      exact mk h2 _ _ hs
    cases c <;> dsimp only at h
    · exact fin _ h
    · obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
      rw [clone_bt_ok _ _ hb2] at h; exact fin _ h
    · exact fin _ h

theorem merged_not_slim_rel {s : cedarc_kernel.types.Slim} {s' : Merged.Slim} (hs : RSlim s s') {o}
    (h : merged_not_slim s = ok o) : ROSlim o (Merged.notSlim (.ok s')) := by
  have ht := hs.1
  unfold merged_not_slim at h
  unfold Merged.notSlim
  dsimp only
  cases hst : s.ty <;> rw [hst] at h ht <;> cases hst' : s'.ty <;> rw [hst'] at ht <;>
    dsimp only at h ⊢ <;> simp only [RTy] at ht <;> (try simp only [Result.ok.injEq] at h) <;>
    try (subst h; simp [ROSlim])
  rename_i b b'
  subst ht
  obtain ⟨bt, hbt, h1⟩ := bind_eq_ok h
  obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq] at h2; subst h2
  rw [clone_reads_opt_ok _ _ ho1]
  unfold cedarc_kernel.comb.bt_not at hbt
  simp only [ROSlim]
  refine ⟨?_, hs.2.1, hs.2.2.1, by simp [RReads]⟩
  cases b <;> simp only [Result.ok.injEq] at hbt <;> subst hbt <;> simp [RTy, absBT, BoolType.not]

/-! ### Annotations -/

theorem ann_res_rel {a : cedarc_kernel.types.Ann} {a' : Merged.Ann} (ha : RAnn a a') {o}
    (h : ann_res a = ok o) : ROSlim o (annRes a') := by
  unfold ann_res at h
  simp only [deref_bind, rc_new_bind] at h
  cases a <;> cases a' <;> simp only [RAnn] at ha <;> simp only [Result.ok.injEq] at h <;> subst h
  all_goals (try rename_i r; cases r) <;> simp_all [ROSlim, annRes]

theorem and_ann_rel {a b : cedarc_kernel.types.Ann} {a' b' : Merged.Ann} (ha : RAnn a a')
    (hb : RAnn b b') {o} (h : and_ann a b = ok o) : RAnn o (andAnn a' b') := by
  unfold and_ann at h
  simp only [deref_bind, rc_new_bind] at h
  rcases a' with _ | (_ | s') <;> cases a <;> simp only [RAnn] at ha <;> dsimp only at h
  · simp only [Result.ok.injEq] at h; subst h; simp [RAnn, andAnn]
  · simp only [Result.ok.injEq] at h; subst h; simp [RAnn, andAnn]
  · rename_i s
    obtain ⟨o1, ho1, h1⟩ := bind_eq_ok h
    obtain ⟨o2, ho2, h2⟩ := bind_eq_ok h1
    have := merged_and_slim_rel ha (ann_res_rel hb ho1) ho2
    simp only [andAnn]
    generalize Merged.andSlim s' (annRes b') = e at this
    cases o2 <;> dsimp only at h2 <;> simp only [Result.ok.injEq] at h2 <;> subst h2 <;>
      rcases e with ⟨⟩ | e <;> simp_all [ROSlim, RAnn]

theorem not_ann_rel {a : cedarc_kernel.types.Ann} {a' : Merged.Ann} (ha : RAnn a a') {o}
    (h : not_ann a = ok o) : RAnn o (notAnn a') := by
  unfold not_ann at h
  simp only [deref_bind, rc_new_bind] at h
  rcases a' with _ | (_ | s') <;> cases a <;> simp only [RAnn] at ha <;> dsimp only at h
  · simp only [Result.ok.injEq] at h; subst h; simp [RAnn, notAnn]
  · simp only [Result.ok.injEq] at h; subst h; simp [RAnn, notAnn, Merged.notSlim]
  · rename_i s
    obtain ⟨o1, ho1, h1⟩ := bind_eq_ok h
    have := merged_not_slim_rel ha ho1
    simp only [notAnn]
    generalize Merged.notSlim (.ok s') = e at this
    cases o1 <;> dsimp only at h1 <;> simp only [Result.ok.injEq] at h1 <;> subst h1 <;>
      rcases e with ⟨⟩ | e <;> simp_all [ROSlim, RAnn]

theorem and_anns_rel {a b : alloc.vec.Vec cedarc_kernel.types.Ann} {a' b' : List Merged.Ann}
    (ha : RAnns a a') (hb : RAnns b b') {o} (h : and_anns a b = ok o) :
    RAnns o (List.zipWith andAnn a' b') := by
  have la := ha.length_eq
  have lb := hb.length_eq
  obtain ⟨zs, hzs, hg⟩ := map_loop (min a.val.length b.val.length)
    (fun j y => ∃ x, (List.zipWith andAnn a' b')[j]? = some x ∧ RAnn y x)
    (and_anns_loop a b) (by
      intro out i r h
      rw [and_anns_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        dsimp only at h
        split at h
        · rename_i hi2; rw [usize_lt_len] at hi2
          obtain ⟨x, hx, h1⟩ := bind_eq_ok h
          obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
          obtain ⟨z, hz, h3⟩ := bind_eq_ok h2
          obtain ⟨out1, ho1, h4⟩ := bind_eq_ok h3
          obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
          obtain ⟨_, rfl⟩ := index_eq_ok hx
          obtain ⟨_, rfl⟩ := index_eq_ok hy
          have e1 := ha.get hi (by omega)
          have e2 := hb.get hi2 (by omega)
          simp only [List.get_eq_getElem] at e1 e2
          refine Or.inl ⟨by omega, z, out1, i1, ⟨andAnn a'[i.val] b'[i.val], ?_, and_ann_rel e1 e2 hz⟩,
            push_eq_ok ho1, add1_eq_ok hi1, h5⟩
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_zipWith]
        · rename_i hi2; rw [usize_lt_len] at hi2
          simp only [Result.ok.injEq] at h
          exact Or.inr ⟨by omega, h.symm⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ o h
  have e := forall₂_of_range (List.zipWith andAnn a' b')
    (by simpa [show (0#usize : Usize).val = 0 from rfl, la, lb] using hg)
  unfold RAnns
  rw [hzs]; simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using e

theorem not_anns_rel {a : alloc.vec.Vec cedarc_kernel.types.Ann} {a' : List Merged.Ann}
    (ha : RAnns a a') {o} (h : not_anns a = ok o) : RAnns o (a'.map notAnn) :=
  map_vec_rel a a' ha.length_eq not_ann RAnn notAnn
    (fun j hj hj' y hy => not_ann_rel (by have := ha.get hj hj'; simpa using this) hy)
    (not_anns_loop a) (fun out i => by rw [not_anns_loop.eq_1]) o h

/-! ### Typings -/

theorem and_m_rel {a b : cedarc_kernel.types.MTypedExpr} {a' b' : Merged.MTypedExpr} (ha : RMExpr a a')
    (hb : RMExpr b b') {r} (h : and_m a b = ok r) : RMExpr r (Normalize.andM a' b') := by
  unfold and_m at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  obtain ⟨an, han, h3⟩ := bind_eq_ok h2
  simp only [Result.ok.injEq] at h3; subst h3
  simp only [Normalize.andM, RMExpr]
  exact ⟨ha, hb, and_anns_rel (anns_rel ha hv) (anns_rel hb hv1) han⟩

theorem not_m_rel {a : cedarc_kernel.types.MTypedExpr} {a' : Merged.MTypedExpr} (ha : RMExpr a a') {r}
    (h : not_m a = ok r) : RMExpr r (Normalize.notM a') := by
  unfold not_m at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨an, han, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq] at h2; subst h2
  simp only [Normalize.notM, RMExpr, RUnaryOp]
  exact ⟨trivial, ha, not_anns_rel (anns_rel ha hv) han⟩

theorem rot_r_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : rot_r m = ok r) : RMExpr r (rotR m') := by
  unfold rot_r at h
  cases m <;> cases m' <;> simp only [RMExpr] at hm <;> dsimp only at h <;>
    try (simp only [Result.ok.injEq] at h; subst h; simpa [rotR, RMExpr] using hm)
  rename_i x c an x' c' an'
  obtain ⟨hx, hc, han⟩ := hm
  cases x <;> cases x' <;> simp only [RMExpr] at hx <;> dsimp only at h <;>
    try (simp only [Result.ok.injEq] at h; subst h; simp only [rotR, RMExpr]; tauto)
  obtain ⟨ha, hb, _⟩ := hx
  obtain ⟨m1, hm1, h1⟩ := bind_eq_ok h
  simp only [rotR]
  exact and_m_rel ha (and_m_rel hb hc hm1) h1

theorem rotN_succ' : ∀ (k : Nat) (m : Merged.MTypedExpr), rotN (k + 1) m = rotN k (rotR m)
  | 0, _ => rfl
  | k + 1, m => by
    show rotR (rotN (k + 1) m) = rotR (rotN k (rotR m))
    rw [rotN_succ' k m]

theorem rot_n_rel (n : Usize) {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    {r} (h : rot_n n m = ok r) : RMExpr r (rotN n.val m') := by
  have key : ∀ (k : Nat) (i : Usize) (m : cedarc_kernel.types.MTypedExpr) (m' : Merged.MTypedExpr),
      n.val - i.val = k → RMExpr m m' → ∀ {r}, rot_n_loop n m i = ok r →
      RMExpr r (rotN (n.val - i.val) m') := by
    intro k
    induction k with
    | zero =>
      intro i m m' hk hm r h
      rw [rot_n_loop.eq_1] at h
      split at h
      · rename_i hi; have := (UScalar.lt_equiv i n).mp hi; omega
      · simp only [Result.ok.injEq] at h; subst h; rw [hk]; exact hm
    | succ k ih =>
      intro i m m' hk hm r h
      rw [rot_n_loop.eq_1] at h
      split at h
      · obtain ⟨m1, hm1, h1⟩ := bind_eq_ok h
        obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        have := add1_eq_ok hi1
        have := ih i1 m1 (rotR m') (by omega) (rot_r_rel hm hm1) h2
        rw [hk, rotN_succ']
        rwa [show n.val - i1.val = k by omega] at this
      · rename_i hi
        have : ¬ i.val < n.val := fun h' => hi ((UScalar.lt_equiv i n).mpr h')
        omega
  simpa using key _ 0#usize m m' rfl hm h

/-- The Lean function `Normalize.condM c.kind (rotN n)` the Rust `CondF` stands for. -/
def condFn (f : CondF) : Merged.MTypedExpr → Merged.MTypedExpr :=
  Normalize.condM (if f.unless then .unless else .when) (rotN f.n.val)

theorem not_r_rel (n : Usize) {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    {r} (h : not_r n m = ok r) : RMExpr r (notR (rotN n.val) m') := by
  unfold not_r at h
  cases m <;> cases m' <;> simp only [RMExpr] at hm <;> dsimp only at h <;>
    try (simp only [Result.ok.injEq] at h; subst h; simpa [notR, RMExpr] using hm)
  rename_i o a an o' a' an'
  obtain ⟨ho, ha, han⟩ := hm
  cases o <;> cases o' <;> simp only [RUnaryOp] at ho <;> dsimp only at h <;>
    try (simp only [Result.ok.injEq] at h; subst h; simp only [notR, RMExpr, RUnaryOp]; tauto)
  obtain ⟨m1, hm1, h1⟩ := bind_eq_ok h
  simp only [notR]
  exact not_m_rel (rot_n_rel n ha hm1) h1

theorem cond_m_rel (f : CondF) {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    {r} (h : cond_m f m = ok r) : RMExpr r (condFn f m') := by
  unfold cond_m at h
  unfold condFn
  cases hf : f.unless <;> rw [hf] at h <;> simp only [Normalize.condM, Bool.false_eq_true, ite_true, ite_false]
  · exact rot_n_rel _ hm h
  · exact not_r_rel _ hm h

theorem usize_eq_iff (a b : Usize) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

/-- `conds_m fs i` applies `condsM` to the functions of `fs` from index `i`. -/
theorem conds_m_rel (fs : alloc.vec.Vec CondF) : ∀ (k : Nat) (i : Usize)
    (m : cedarc_kernel.types.MTypedExpr) (m' : Merged.MTypedExpr), fs.val.length - i.val = k →
    RMExpr m m' → ∀ {r}, conds_m fs i m = ok r →
    RMExpr r (Normalize.condsM ((fs.val.drop i.val).map condFn) m') := by
  intro k
  induction k with
  | zero =>
    intro i m m' hk hm r h
    rw [conds_m.eq_1] at h
    split at h
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]; simpa [Normalize.condsM] using hm
    · rename_i hi; rw [ge_iff_le, UScalar.le_equiv, len_val] at hi; omega
  | succ k ih =>
    intro i m m' hk hm r h
    rw [conds_m.eq_1] at h
    split at h
    · rename_i hi; rw [ge_iff_le, UScalar.le_equiv, len_val] at hi; omega
    · rename_i hi; rw [ge_iff_le, UScalar.le_equiv, len_val] at hi
      have hil : i.val < fs.val.length := by omega
      obtain ⟨i2, hi2, h1⟩ := bind_eq_ok h
      have e2 := add1_eq_ok hi2
      dsimp only at h1
      rw [List.drop_eq_getElem_cons hil, List.map_cons]
      split at h1
      · rename_i heq; rw [usize_eq_iff, len_val] at heq
        obtain ⟨cf, hcf, h2⟩ := bind_eq_ok h1
        obtain ⟨_, rfl⟩ := index_eq_ok hcf
        rw [List.drop_eq_nil_of_le (by omega)]
        simpa [Normalize.condsM] using cond_m_rel _ hm h2
      · rename_i hne; rw [usize_eq_iff, len_val] at hne
        have hil2 : i.val + 1 < fs.val.length := by omega
        rw [List.drop_eq_getElem_cons hil2, List.map_cons]
        simp only [Normalize.condsM]
        rw [← List.map_cons, ← List.drop_eq_getElem_cons hil2]
        cases m <;> cases m' <;> simp only [RMExpr] at hm <;> dsimp only at h1 <;>
          try (simp only [Result.ok.injEq] at h1; subst h1; simpa [Normalize.andR, RMExpr] using hm)
        obtain ⟨ha, hb, _⟩ := hm
        obtain ⟨cf, hcf, h2⟩ := bind_eq_ok h1
        obtain ⟨_, rfl⟩ := index_eq_ok hcf
        obtain ⟨m1, hm1, h3⟩ := bind_eq_ok h2
        obtain ⟨m2, hm2, h4⟩ := bind_eq_ok h3
        have r2 := ih i2 _ _ (by omega) hb hm2
        rw [e2] at r2
        simp only [Normalize.andR]
        exact and_m_rel (cond_m_rel _ ha hm1) r2 h4

/-- The Lean function the Rust `CondsF` stands for. -/
def condsFn : CondsF → Merged.MTypedExpr → Merged.MTypedExpr
  | .Conds fs => Normalize.condsM (fs.val.map condFn)
  | .Head f => Normalize.andR (condFn f) id

theorem apply_conds_rel (cf : CondsF) {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr}
    (hm : RMExpr m m') {r} (h : apply_conds cf m = ok r) : RMExpr r (condsFn cf m') := by
  unfold apply_conds at h
  cases cf with
  | Conds fs => simpa [condsFn] using conds_m_rel fs _ 0#usize m m' rfl hm h
  | Head f =>
    simp only [condsFn]
    cases m <;> cases m' <;> simp only [RMExpr] at hm <;> dsimp only at h <;>
      try (simp only [Result.ok.injEq] at h; subst h; simpa [Normalize.andR, RMExpr] using hm)
    obtain ⟨ha, hb, _⟩ := hm
    obtain ⟨m1, hm1, h1⟩ := bind_eq_ok h
    simp only [Normalize.andR, id]
    exact and_m_rel (cond_m_rel _ ha hm1) hb h1

/-- `andR id` `d` times around `f`; `policyM f` is `policyD 3 f`. -/
def policyD : Nat → (Merged.MTypedExpr → Merged.MTypedExpr) → Merged.MTypedExpr → Merged.MTypedExpr
  | 0, f => f
  | d + 1, f => Normalize.andR id (policyD d f)

theorem policyM_eq (f : Merged.MTypedExpr → Merged.MTypedExpr) : Normalize.policyM f = policyD 3 f := rfl

theorem policy_m_rel (cf : CondsF) : ∀ (k : Nat) (d : Usize), d.val = k →
    ∀ {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr}, RMExpr m m' → ∀ {r},
    policy_m d cf m = ok r → RMExpr r (policyD k (condsFn cf) m') := by
  intro k
  induction k with
  | zero =>
    intro d hd m m' hm r h
    rw [policy_m.eq_def] at h
    split at h
    · exact apply_conds_rel cf hm h
    · rename_i hne; exact absurd ((usize_eq_iff _ _).mpr hd) hne
  | succ k ih =>
    intro d hd m m' hm r h
    rw [policy_m.eq_def] at h
    split at h
    · rename_i heq; rw [usize_eq_iff] at heq; simp at heq; omega
    · simp only [policyD]
      cases m <;> cases m' <;> simp only [RMExpr] at hm <;> dsimp only at h <;>
        try (simp only [Result.ok.injEq] at h; subst h; simpa [Normalize.andR, RMExpr] using hm)
      obtain ⟨ha, hb, _⟩ := hm
      obtain ⟨i, hi, h1⟩ := bind_eq_ok h
      obtain ⟨m1, hm1, h2⟩ := bind_eq_ok h1
      have := sub_ok hi
      simp only [Normalize.andR, id]
      exact and_m_rel ha (ih i (by simp at this; omega) hb hm1) h2

/-! ### `rassocPolicyM` -/

theorem rassoc_count_rel {b : cedarc_kernel.types.Expr} {b' : Expr} (hb : RExpr b b') (i : Usize)
    {n} (h : rassoc_count i b = ok n) : n.val = Normalize.rassocCount i.val b' := by
  unfold rassoc_count at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  have hlen := (spine_list_rel' hb hv).length_eq
  unfold Normalize.rassocCount
  rw [show (Normalize.spineE b').1 :: (Normalize.spineE b').2 = spineL b' from rfl]
  dsimp only at h1 ⊢
  split at h1
  · rename_i hi; rw [usize_lt_len] at hi
    rw [List.drop_eq_getElem_cons (by omega)]
    dsimp only
    obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
    obtain ⟨s, hs, h3⟩ := bind_eq_ok h2
    have e1 := sub_ok hi1
    have e2 := sub_ok hs
    simp only [len_val] at e1
    simp at e2
    split at h3
    · rename_i hi0; rw [usize_eq_iff] at hi0; simp at hi0
      rw [hi0, List.take_zero]
      dsimp only
      split at h3
      · have := sub_ok h3; simp at this; rw [List.length_drop]; omega
      · simp only [Result.ok.injEq] at h3; subst h3
        rename_i hs1; rw [ge_iff_le, UScalar.le_equiv] at hs1; simp at hs1
        rw [List.length_drop]; simp; omega
    · rename_i hi0; rw [usize_eq_iff] at hi0; simp at hi0
      obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
      obtain ⟨y, ys, hy⟩ : ∃ y ys, spineL b' = y :: ys := ⟨_, _, rfl⟩
      rw [hy] at hlen ⊢
      rw [hk, List.take_succ_cons]
      dsimp only
      simp only [Result.ok.injEq] at h3; subst h3
      rw [List.length_drop]; omega
  · rename_i hi; rw [usize_lt_len] at hi
    rw [List.drop_eq_nil_of_le (by omega)]
    simp only [Result.ok.injEq] at h1; subst h1; rfl

theorem rassoc_body_n_rel {b : cedarc_kernel.types.Expr} {b' : Expr} (hb : RExpr b b') {n}
    (h : rassoc_body_n b = ok (.Ok n)) : rotN n.val = rassocBodyM b' := by
  unfold rassoc_body_n at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  have hL := spine_list_rel' hb hv
  obtain ⟨r, hr, h2⟩ := bind_eq_ok h1
  unfold rassocBodyM
  rw [show (Normalize.spineE b').1 :: (Normalize.spineE b').2 = spineL b' from rfl]
  cases r with
  | Ok o =>
    have es := share_idx_rel hL hr
    rw [← es]
    cases o with
    | none =>
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
      funext x; rfl
    | some i =>
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
      simp only [Option.map_some, rassocAtM]
      rw [rassoc_count_rel hb i hi1]
  | Err _ => simp at h2

theorem is_unless_ok (k : cedarc_kernel.types.ConditionKind) {b} (h : is_unless k = ok b) :
    (if b then ConditionKind.unless else .when) = absKind k := by
  unfold is_unless at h; cases k <;> simp only [Result.ok.injEq] at h <;> subst h <;> rfl

theorem rassoc_cond_fs_rel {cs : alloc.vec.Vec cedarc_kernel.types.Condition}
    {cs' : List Condition} (hc : List.Forall₂ RCondition cs.val cs') {fs}
    (h : rassoc_cond_fs cs = ok (.Ok fs)) :
    fs.val.map condFn = cs'.map fun c => Normalize.condM c.kind (rassocBodyM c.body) := by
  have hlen := hc.length_eq
  have key : ∀ (m : Nat) (out : alloc.vec.Vec CondF) (i : Usize) {r},
      cs.val.length - i.val = m → rassoc_cond_fs_loop cs out i = ok (.Ok r) →
      ∃ ys, r.val = out.val ++ ys ∧
        ys.map condFn = (cs'.drop i.val).map fun c => Normalize.condM c.kind (rassocBodyM c.body) := by
    intro m
    induction m with
    | zero =>
      intro out i r hm h
      rw [rassoc_cond_fs_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi; omega
      · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
        refine ⟨[], by simp, ?_⟩
        rw [List.drop_eq_nil_of_le (by omega)]; rfl
    | succ m ih =>
      intro out i r hm h
      rw [rassoc_cond_fs_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨c, hcx, h2⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hcx
        obtain ⟨r1, hr1, h3⟩ := bind_eq_ok h2
        have hil : i.val < cs'.length := by omega
        have ec := hc.get hi hil
        simp only [List.get_eq_getElem] at ec
        cases r1 with
        | Ok n =>
          obtain ⟨bu, hbu, h4⟩ := bind_eq_ok h3
          obtain ⟨out1, ho, h5⟩ := bind_eq_ok h4
          obtain ⟨i1, hi1, h6⟩ := bind_eq_ok h5
          obtain ⟨ys, hr, hf⟩ := ih out1 i1 (by have := add1_eq_ok hi1; omega) h6
          rw [add1_eq_ok hi1] at hf
          refine ⟨{ «unless» := bu, n } :: ys, by rw [hr, push_eq_ok ho]; simp, ?_⟩
          rw [List.drop_eq_getElem_cons hil, List.map_cons, List.map_cons, hf]
          congr 1
          simp only [condFn]
          rw [is_unless_ok _ hbu, ec.1, rassoc_body_n_rel ec.2 hr1]
        | Err _ => simp at h3
      · rename_i hi; rw [usize_lt_len] at hi; omega
  obtain ⟨ys, hr, hf⟩ := key _ _ 0#usize rfl h
  simp only [alloc.vec.Vec.new] at hr
  rw [hr]; simpa using hf

theorem rassoc_policy_m_rel {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p')
    {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : rassoc_policy_m p m = ok (.Ok r)) : RMExpr r (rassocPolicyM p' m') := by
  unfold rassoc_policy_m at h
  obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
  cases r1 with
  | Ok fs =>
    obtain ⟨m1, hm1, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
    have := policy_m_rel _ 3 3#usize rfl hm hm1
    unfold rassocPolicyM
    rw [policyM_eq, ← rassoc_cond_fs_rel hp.2.2.2.2.2 hr1]
    exact this
  | Err _ => simp at h1

theorem norm_merged_share_rel {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p')
    {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : norm_merged_share p m = ok (.Ok r)) :
    RPolicy r.1 (normMergedShare p' m').1 ∧ RMExpr r.2 (normMergedShare p' m').2 := by
  unfold norm_merged_share at h
  obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
  cases r1 with
  | Ok q =>
    obtain ⟨r2, hr2, h2⟩ := bind_eq_ok h1
    cases r2 with
    | Ok m1 =>
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
      exact ⟨rassoc_policy_rel hp hr1, rassoc_policy_m_rel hp hm hr2⟩
    | Err _ => simp at h2
  | Err _ => simp at h1

/-! ### Safe typings (`Structure.lean:86-97`) -/

theorem ann_safe_rel {a : cedarc_kernel.types.Ann} {a' : Merged.Ann} (ha : RAnn a a') {b}
    (h : cedarc_kernel.structure.ann_safe a = ok b) : b = Pass.annSafe a' := by
  unfold cedarc_kernel.structure.ann_safe at h
  simp only [deref_bind, rc_new_bind] at h
  rcases a' with _ | (_ | s') <;> cases a <;> simp only [RAnn] at ha <;> dsimp only at h <;>
    try (simp only [Result.ok.injEq] at h; subst h; rfl)
  rename_i s
  have hr := ha.2.2.1
  simp only [Pass.annSafe]
  cases hs : s.reads <;> cases hs' : s'.reads <;> rw [hs, hs'] at hr <;> simp only [ROptReads] at hr <;>
    rw [hs] at h <;> dsimp only at h <;> simp only [Result.ok.injEq] at h <;> subst h
  · rfl
  · rename_i r l
    have hl := hr.length_eq
    cases l with
    | nil => simp [usize_eq_iff, len_val, hl]
    | cons _ _ => simp [usize_eq_iff, len_val, hl]

theorem safe_anns_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {b}
    (h : cedarc_kernel.structure.safe_anns m = ok b) : b = Pass.safeAnns m' := by
  unfold cedarc_kernel.structure.safe_anns at h
  obtain ⟨xs, hxs, h1⟩ := bind_eq_ok h
  have hx := anns_rel hm hxs
  have hl := hx.length_eq
  have := all_loop xs.val.length (fun j => ∃ hj : j < m'.anns.length, Pass.annSafe m'.anns[j] = true)
    (cedarc_kernel.structure.safe_anns_loop xs) (by
      intro i r h
      rw [cedarc_kernel.structure.safe_anns_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨a, ha, h2⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok ha
        obtain ⟨c, hc, h3⟩ := bind_eq_ok h2
        have ec := hx.get hi (by omega)
        simp only [List.get_eq_getElem] at ec
        have e := ann_safe_rel ec hc
        refine Or.inl ⟨hi, ?_⟩
        split at h3
        · rename_i hc1
          obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
          exact Or.inr ⟨⟨by omega, by rw [← e]; exact hc1⟩, i1, add1_eq_ok hi1, h4⟩
        · rename_i hc1
          simp only [Result.ok.injEq] at h3
          refine Or.inl ⟨fun ⟨_, h'⟩ => hc1 (by rw [e]; exact h'), h3.symm⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize b h1
  unfold Pass.safeAnns
  apply Bool.eq_iff_iff.mpr
  rw [this, List.all_eq_true]
  constructor
  · intro hall x hx'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx'
    obtain ⟨_, h'⟩ := hall j (Nat.zero_le _) (by omega)
    exact h'
  · intro hall j _ hj
    exact ⟨by omega, hall _ (List.getElem_mem _)⟩

/-! ### The cut of the first condition -/

theorem spine_safe_rel_n : ∀ (n : Nat) (m : cedarc_kernel.types.MTypedExpr), msz m < n →
    ∀ {m' : Merged.MTypedExpr}, RMExpr m m' → ∀ {r}, spine_safe m = ok (.Ok r) →
    (r.1.val, r.2.val) = spineSafe m'
  | 0, _, h, _, _, _, _ => by omega
  | n + 1, m, hn, m', hm, r, h => by
    have hm0 := hm
    rw [spine_safe.eq_def] at h
    cases m <;> cases m' <;> simp only [RMExpr] at hm0 <;> dsimp only at h
    case And.and a b an a' b' an' =>
      simp only [msz] at hn
      obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
      cases r1 with
      | Ok r1 =>
        have e1 := spine_safe_rel_n n a (by omega) hm0.1 hr1
        obtain ⟨r2, hr2, h2⟩ := bind_eq_ok h1
        rcases add_nat_ok hr2 with ⟨k, rfl, hk⟩ | rfl
        · obtain ⟨c, hc, h3⟩ := bind_eq_ok h2
          have ec := safe_anns_rel hm hc
          simp only [spineSafe, ← e1, ← ec]
          split at h3 <;> simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3 <;> subst h3 <;>
            simp_all
        · simp at h2
      | Err _ => simp at h1
    all_goals
      obtain ⟨c, hc, h3⟩ := bind_eq_ok h
      have ec := safe_anns_rel hm hc
      simp only [spineSafe, ← ec]
      split at h3 <;> simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3 <;> subst h3 <;>
        simp_all

theorem spine_safe_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : spine_safe m = ok (.Ok r)) : (r.1.val, r.2.val) = spineSafe m' :=
  spine_safe_rel_n (msz m + 1) m (by omega) hm h

theorem cut_idx_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {o}
    (h : cut_idx m = ok (.Ok o)) : o.map (·.val) = cutIdx m' := by
  unfold cut_idx at h
  obtain ⟨r, hr, h1⟩ := bind_eq_ok h
  cases r with
  | Ok r =>
    have e := spine_safe_rel hm hr
    unfold cutIdx
    rw [← e]
    obtain ⟨i, i1⟩ := r
    simp only at e ⊢
    change (if 1#usize ≤ i1 then _ else _) = _ at h1
    split at h1
    · rename_i c1; rw [UScalar.le_equiv] at c1; simp at c1
      split at h1
      · rename_i c2; rw [UScalar.le_equiv] at c2; simp at c2
        obtain ⟨i2, hi2, h2⟩ := bind_eq_ok h1
        have := sub_ok hi2; simp at this
        split at h2
        · rename_i c3; rw [UScalar.le_equiv] at c3
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
          simp; omega
        · rename_i c3; rw [UScalar.le_equiv] at c3
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
          simp; omega
      · rename_i c2; rw [UScalar.le_equiv] at c2; simp at c2
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
        simp; omega
    · rename_i c1; rw [UScalar.le_equiv] at c1; simp at c1
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
      simp; omega
  | Err _ => simp at h1

def ROptM : Option cedarc_kernel.types.MTypedExpr → Option Merged.MTypedExpr → Prop
  | none, none => True
  | some m, some m' => RMExpr m m'
  | _, _ => False

/-- The right operand of an `&&` typing. -/
def andRight : Merged.MTypedExpr → Option Merged.MTypedExpr
  | .and _ b _ => some b
  | _ => none

/-- The left operand of an `&&` typing. -/
def andLeft : Merged.MTypedExpr → Option Merged.MTypedExpr
  | .and a _ _ => some a
  | _ => none

/-- The match on `p.condition` of `firstBodyM`, at its length. -/
def firstBodyOf (n : Nat) (mc : Merged.MTypedExpr) : Option Merged.MTypedExpr :=
  if n = 1 then some mc else if 2 ≤ n then andLeft mc else none

theorem firstBodyM_eq (p : Policy) (m : Merged.MTypedExpr) :
    firstBodyM p m =
      Option.bind (((andRight m).bind andRight).bind andRight) (firstBodyOf p.condition.length) := by
  cases m <;> simp only [andRight, Option.bind] <;> try rfl
  rename_i x _
  cases x <;> simp only [andRight, Option.bind] <;> try rfl
  rename_i y _
  cases y <;> simp only [andRight, Option.bind] <;> try rfl
  rename_i mc _
  unfold firstBodyM firstBodyOf
  rcases p.condition with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp
  cases mc <;> rfl

theorem and_right_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {o}
    (h : and_right m = ok o) : ROptM o (andRight m') := by
  unfold and_right at h
  cases m <;> cases m' <;> simp only [RMExpr] at hm <;> simp only [Result.ok.injEq] at h <;>
    subst h <;> simp only [ROptM, andRight] <;> first | trivial | exact hm.2.1

theorem first_body_of_rel (n : Usize) {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr}
    (hm : RMExpr m m') {o} (h : first_body_of n m = ok o) : ROptM o (firstBodyOf n.val m') := by
  unfold first_body_of at h
  unfold firstBodyOf
  split at h
  · rename_i h1; rw [usize_eq_iff] at h1; simp at h1
    simp only [Result.ok.injEq] at h; subst h; simpa [h1, ROptM] using hm
  · rename_i h1; rw [usize_eq_iff] at h1; simp at h1
    split at h
    · rename_i h2; rw [ge_iff_le, UScalar.le_equiv] at h2; simp at h2
      simp only [h1, h2, ↓reduceIte]
      cases m <;> cases m' <;> simp only [RMExpr] at hm <;> simp only [Result.ok.injEq] at h <;>
        subst h <;> simp only [ROptM, andLeft] <;> first | trivial | exact hm.1
    · rename_i h2; rw [ge_iff_le, UScalar.le_equiv] at h2; simp at h2
      simp only [Result.ok.injEq] at h; subst h
      rw [if_neg h1, if_neg (by omega)]; trivial

theorem first_body_m_rel {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p')
    {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {o}
    (h : first_body_m p m = ok o) : ROptM o (firstBodyM p' m') := by
  have hlen := hp.2.2.2.2.2.length_eq
  unfold first_body_m at h
  rw [firstBodyM_eq]
  obtain ⟨o1, ho1, h1⟩ := bind_eq_ok h
  have e1 := and_right_rel hm ho1
  cases o1 <;> cases hr1 : andRight m' <;> rw [hr1] at e1 <;> simp only [ROptM] at e1 <;>
    dsimp only at h1
  · simp only [Result.ok.injEq] at h1; subst h1; simp [ROptM]
  rename_i x x'
  obtain ⟨o2, ho2, h2⟩ := bind_eq_ok h1
  have e2 := and_right_rel e1 ho2
  simp only [Option.bind]
  cases o2 <;> cases hr2 : andRight x' <;> rw [hr2] at e2 <;> simp only [ROptM] at e2 <;>
    dsimp only at h2
  · simp only [Result.ok.injEq] at h2; subst h2; simp [ROptM]
  rename_i y y'
  obtain ⟨o3, ho3, h3⟩ := bind_eq_ok h2
  have e3 := and_right_rel e2 ho3
  cases o3 <;> cases hr3 : andRight y' <;> rw [hr3] at e3 <;> simp only [ROptM] at e3 <;>
    dsimp only at h3
  · simp only [Result.ok.injEq] at h3; subst h3; simp [ROptM, hr3]
  have := first_body_of_rel _ e3 h3
  simp only [Option.bind, hr3]
  simpa [hlen] using this

theorem policy_cut_rel {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p')
    {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {o}
    (h : policy_cut p m = ok (.Ok o)) : o.map (·.val) = policyCut p' m' := by
  have hc := hp.2.2.2.2.2
  have hlen := hc.length_eq
  unfold policy_cut at h
  unfold policyCut
  dsimp only at h
  split at h
  · rename_i h0; rw [usize_eq_iff, len_val, show ((0#usize : Usize).val) = 0 from rfl] at h0
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
    rw [show p'.condition = [] from List.eq_nil_of_length_eq_zero (by omega)]; rfl
  · rename_i h0; rw [usize_eq_iff, len_val, show ((0#usize : Usize).val) = 0 from rfl] at h0
    obtain ⟨c, hc0, h1⟩ := bind_eq_ok h
    obtain ⟨hi, rfl⟩ := index_eq_ok hc0
    obtain ⟨c', cs', hcs⟩ : ∃ c' cs', p'.condition = c' :: cs' := by
      cases hq : p'.condition with
      | nil => rw [hq, List.length_nil] at hlen; omega
      | cons c' cs' => exact ⟨c', cs', rfl⟩
    have ec := hc.get (i := 0) (by omega) (by rw [hcs]; simp)
    simp only [List.get_eq_getElem, hcs, List.getElem_cons_zero] at ec
    rw [hcs]; dsimp only
    rw [← ec.1]
    simp only [show ((0#usize : Usize).val) = 0 from rfl] at h1
    cases hk : p.condition.val[0].kind <;> rw [hk] at h1 <;> dsimp only at h1 <;> simp only [absKind]
    · obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h1
      have e := first_body_m_rel hp hm ho1
      cases o1 <;> cases hf : firstBodyM p' m' <;> rw [hf] at e <;> simp only [ROptM] at e <;>
        dsimp only at h2
      · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2; rfl
      · simp only [Option.bind]; exact cut_idx_rel e h2
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1; rfl

/-- The conditions of `splitPolicy k p`. -/
def splitConds (k : Nat) : List Condition → List Condition
  | c :: cs => { c with body := Normalize.rassocAt k c.body } :: cs
  | [] => []

theorem splitConds_get (k : Nat) : ∀ (L : List Condition) (j : Nat) (h0 : j ≠ 0) (hj : j < L.length),
    (splitConds k L)[j]? = some L[j]
  | [], _, _, hj => by simp at hj
  | c :: cs, j + 1, _, _ => by simp [splitConds]
  | _ :: _, 0, h0, _ => absurd rfl h0

theorem splitPolicy_eq (k : Nat) (p : Policy) :
    splitPolicy k p = { p with condition := splitConds k p.condition } := by
  unfold splitPolicy
  cases hc : p.condition with
  | nil => simp only [splitConds]; cases p; simp_all
  | cons c cs => rfl

theorem clone_condition_ok (c : cedarc_kernel.types.Condition) (r)
    (h : cedarc_kernel.clone.clone_condition c = ok r) : r = c := by
  unfold cedarc_kernel.clone.clone_condition at h
  obtain ⟨k, hk, h1⟩ := bind_eq_ok h
  obtain ⟨e, he, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq] at h2; subst h2
  rw [clone_condition_kind_ok _ _ hk, clone_expr_ok _ _ he]

theorem split_policy_rel (k : Usize) {p : cedarc_kernel.types.Policy} {p' : Policy}
    (hp : RPolicy p p') {q} (h : split_policy k p = ok q) : RPolicy q (splitPolicy k.val p') := by
  have hc := hp.2.2.2.2.2
  have hlen := hc.length_eq
  unfold split_policy at h
  obtain ⟨out, ho, h1⟩ := bind_eq_ok h
  have hsl : (splitConds k.val p'.condition).length = p'.condition.length := by
    cases p'.condition <;> rfl
  obtain ⟨zs, hzs, hg⟩ := map_loop p.condition.val.length
    (fun j y => ∃ x, (splitConds k.val p'.condition)[j]? = some x ∧ RCondition y x)
    (split_policy_loop k p.condition) (by
      intro out i r h
      rw [split_policy_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨out1, ho1, h2⟩ := bind_eq_ok h
        obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
        have ec := hc.get hi (by omega)
        simp only [List.get_eq_getElem] at ec
        split at ho1
        · rename_i hi0; rw [usize_eq_iff] at hi0
          obtain ⟨c, hcx, h4⟩ := bind_eq_ok ho1
          obtain ⟨_, rfl⟩ := index_eq_ok hcx
          obtain ⟨ck, hck, h5⟩ := bind_eq_ok h4
          obtain ⟨e, he, h6⟩ := bind_eq_ok h5
          rw [clone_condition_kind_ok _ _ hck] at h6
          have hi0' : i.val = 0 := hi0
          refine Or.inl ⟨hi, _, out1, i2, ?_, push_eq_ok h6, add1_eq_ok hi2, h3⟩
          obtain ⟨c', cs', hcs⟩ : ∃ c' cs', p'.condition = c' :: cs' := by
            cases hq : p'.condition with
            | nil => rw [hq, List.length_nil] at hlen; omega
            | cons c' cs' => exact ⟨c', cs', rfl⟩
          have ec := hc.get (i := 0) (by omega) (by omega)
          simp only [List.get_eq_getElem, hcs, List.getElem_cons_zero] at ec
          refine ⟨{ c' with body := Normalize.rassocAt k.val c'.body }, by simp [hi0', hcs, splitConds], ?_⟩
          exact ⟨ec.1, rassoc_at_rel ec.2 k he⟩
        · rename_i hi0; rw [usize_eq_iff] at hi0
          have hi0' : i.val ≠ 0 := hi0
          obtain ⟨c, hcx, h4⟩ := bind_eq_ok ho1
          obtain ⟨_, rfl⟩ := index_eq_ok hcx
          obtain ⟨c1, hc1, h5⟩ := bind_eq_ok h4
          rw [clone_condition_ok _ _ hc1] at h5
          refine Or.inl ⟨hi, _, out1, i2, ⟨p'.condition[i.val], ?_, ec⟩, push_eq_ok h5,
            add1_eq_ok hi2, h3⟩
          exact splitConds_get k.val _ _ hi0' (by omega)
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ out ho
  have e := forall₂_of_range (splitConds k.val p'.condition)
    (by simpa [show (0#usize : Usize).val = 0 from rfl, hlen, hsl] using hg)
  rw [splitPolicy_eq]
  refine with_conditions_rel hp ?_ h1
  rw [hzs]; simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using e

theorem split_policy_m_rel (k : Usize) {p : cedarc_kernel.types.Policy} {p' : Policy}
    (hp : RPolicy p p') {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : split_policy_m k p m = ok r) : RMExpr r (splitPolicyM k.val p' m') := by
  have hc := hp.2.2.2.2.2
  have hlen := hc.length_eq
  unfold split_policy_m at h
  unfold splitPolicyM
  dsimp only at h
  split at h
  · rename_i h0; rw [usize_eq_iff, len_val, show ((0#usize : Usize).val) = 0 from rfl] at h0
    simp only [Result.ok.injEq] at h; subst h
    rw [show p'.condition = [] from List.eq_nil_of_length_eq_zero (by omega)]; exact hm
  · rename_i h0; rw [usize_eq_iff, len_val, show ((0#usize : Usize).val) = 0 from rfl] at h0
    obtain ⟨c, hc0, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hc0
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    obtain ⟨i, hi, h3⟩ := bind_eq_ok h2
    obtain ⟨c', cs', hcs⟩ : ∃ c' cs', p'.condition = c' :: cs' := by
      cases hq : p'.condition with
      | nil => rw [hq, List.length_nil] at hlen; omega
      | cons c' cs' => exact ⟨c', cs', rfl⟩
    have ec := hc.get (i := 0) (by omega) (by rw [hcs]; simp)
    simp only [List.get_eq_getElem, hcs, List.getElem_cons_zero,
      show ((0#usize : Usize).val) = 0 from rfl] at ec hb hi
    have ef : condFn { «unless» := b, n := i } = Normalize.condM c'.kind (rassocAtM k.val c'.body) := by
      simp only [condFn, rassocAtM]
      rw [is_unless_ok _ hb, ec.1, rassoc_count_rel ec.2 k hi]
    rw [hcs]
    split at h3
    · rename_i h1'; rw [usize_eq_iff, len_val, show ((1#usize : Usize).val) = 1 from rfl] at h1'
      obtain ⟨fs, hfs, h4⟩ := bind_eq_ok h3
      have hcs' : cs' = [] := by
        rw [hcs] at hlen; simp at hlen; exact List.eq_nil_of_length_eq_zero (by omega)
      subst hcs'
      dsimp only
      have := policy_m_rel _ 3 3#usize rfl hm h4
      rw [policyM_eq]
      have hfs' : fs.val = [{ «unless» := b, n := i }] := by
        rw [push_eq_ok hfs]; simp [alloc.vec.Vec.new]
      simpa [condsFn, hfs', Normalize.condsM, ef] using this
    · rename_i h1'; rw [usize_eq_iff, len_val, show ((1#usize : Usize).val) = 1 from rfl] at h1'
      obtain ⟨c2, cs2, hcs2⟩ : ∃ c2 cs2, cs' = c2 :: cs2 := by
        cases hq : cs' with
        | nil => rw [hcs, hq] at hlen; simp at hlen; omega
        | cons c2 cs2 => exact ⟨c2, cs2, rfl⟩
      subst hcs2
      dsimp only
      have := policy_m_rel _ 3 3#usize rfl hm h3
      rw [policyM_eq]
      simpa [condsFn, ef] using this

/-! ### `normMerged` -/

theorem norm_merged_rel {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p')
    {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : norm_merged p m = ok (.Ok r)) :
    RPolicy r.1 (normMerged p' m').1 ∧ RMExpr r.2 (normMerged p' m').2 := by
  unfold norm_merged at h
  obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
  cases r1 with
  | Ok qm =>
    obtain ⟨q, m1⟩ := qm
    obtain ⟨eq, em⟩ := norm_merged_share_rel hp hm hr1
    simp only [normMergedShare] at eq em
    unfold normMerged
    simp only [normMergedShare]
    simp only at h1
    obtain ⟨r2, hr2, h2⟩ := bind_eq_ok h1
    cases r2 with
    | Ok o =>
      have ec := policy_cut_rel eq em hr2
      cases o with
      | none =>
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
        rw [← ec]; exact ⟨eq, em⟩
      | some k =>
        obtain ⟨q2, hq2, h3⟩ := bind_eq_ok h2
        obtain ⟨m2, hm2, h4⟩ := bind_eq_ok h3
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h4; subst h4
        rw [← ec]
        exact ⟨split_policy_rel k eq hq2, split_policy_m_rel k eq em hm2⟩
    | Err _ => simp at h2
  | Err _ => simp at h1

/-- A policy and its typing against a Lean pair. -/
def RPM (a : cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr) (b : Policy × Merged.MTypedExpr) :
    Prop :=
  RPolicy a.1 b.1 ∧ RMExpr a.2 b.2

/-- `take_mexpr` moves `b[i]` out of `a`, which agrees with `b` from `i` on. -/
theorem take_mexpr_from {a b : alloc.vec.Vec cedarc_kernel.types.MTypedExpr} {i : Usize} {o a'}
    (hab : RFrom i.val a b) (h : cedarc_kernel.normalize.take_mexpr a i = ok (o, a')) :
    ∃ hi : i.val < b.val.length, o = b.val[i.val] ∧ RFrom (i.val + 1) a' b := by
  unfold cedarc_kernel.normalize.take_mexpr at h
  obtain ⟨⟨p, back⟩, hm, h1⟩ := bind_eq_ok h
  simp only [core.mem.swap] at h1
  change ok (p, back _) = ok (o, a') at h1
  simp only [Result.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact index_mut_from hab hm _

end KernelProofs
