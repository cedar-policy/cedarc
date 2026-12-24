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

import CedarcProofs.IR
import CedarcSpec.Exec.Simplify

/-!
# The merge of the classes of a dispatch on actions

Refinement of `kernel/src/simplify.rs` against `CedarcSpec/Exec/Simplify.lean:52-109`:
`Code.same`, `chainOf`, `chainBuild`, `pairwiseDisj`, `mergeEq` (well-founded on the number of
classes; the Rust loop runs `merge_step` while classes are left), `mergeChain` and
`mergeAction`. The classes are related by `RClass` (`CedarcProofs/IR.lean`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace CedarcProofs

open Cedarc Cedarc.IR

theorem uids_eq_rel {a b : alloc.vec.Vec cedarc_kernel.types.Uid} {s t : List EntityUID}
    (ha : List.Forall₂ RUid a.val s) (hb : List.Forall₂ RUid b.val t)
    {r : Bool} (h : cedarc_kernel.eq.uids_eq a b = ok r) : r = decide (s = t) := by
  have hla := ha.length_eq
  have hlb := hb.length_eq
  unfold cedarc_kernel.eq.uids_eq at h
  dsimp only at h
  split at h
  · rename_i hne
    simp only [Result.ok.injEq] at h; subst h
    rw [usize_ne_len] at hne
    simp only [false_eq_decide_iff]; intro h; subst h; exact hne (by omega)
  · rename_i hne
    have hl : a.val.length = b.val.length := by
      by_contra hc; exact hne ((usize_ne_len a b).mpr hc)
    have := all_loop a.val.length (fun j => s[j]? = t[j]?) (cedarc_kernel.eq.uids_eq_loop a b)
      (by
        intro i r h
        rw [cedarc_kernel.eq.uids_eq_loop.eq_1] at h
        split at h
        · rename_i hi; rw [usize_lt_len] at hi
          obtain ⟨x, hx, h1⟩ := bind_eq_ok h
          obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
          obtain ⟨b1, hb1, h3⟩ := bind_eq_ok h2
          obtain ⟨_, rfl⟩ := index_eq_ok hx
          obtain ⟨hlt', rfl⟩ := index_eq_ok hy
          have ea := ha.get hi (by omega)
          have eb := hb.get hlt' (by omega)
          have hd := uid_eq_rel ea eb hb1
          rw [List.getElem?_eq_getElem (by omega : i.val < s.length),
            List.getElem?_eq_getElem (by omega : i.val < t.length)]
          refine Or.inl ⟨hi, ?_⟩
          split at h3
          · rename_i hb2
            obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
            refine Or.inr ⟨?_, i1, add1_eq_ok hi1, h4⟩
            subst hd; simpa using hb2
          · rename_i hb2
            simp only [Result.ok.injEq] at h3; subst h3
            refine Or.inl ⟨?_, rfl⟩
            subst hd; simpa using hb2
        · rename_i hi; rw [usize_lt_len] at hi
          simp only [Result.ok.injEq] at h
          exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
    have : r = true ↔ s = t := by
      rw [this, list_eq_iff s t]; simp [← hla, ← hlb, hl]
    cases r <;> simp_all

/-! ### `Code.same` -/

theorem and_ok_rel {x y : Aeneas.Std.Result Bool} {p q : Bool} {r : Bool}
    (hx : ∀ b, x = ok b → b = p) (hy : ∀ b, y = ok b → b = q)
    (h : (do let b ← x; if b then y else ok false) = ok r) : r = (p && q) := by
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [hx b hb] at h1
  cases p
  · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h1; simp [← h1]
  · simp only [↓reduceIte] at h1; rw [hy r h1]; simp

theorem code_same_rel (a : cedarc_kernel.ir.Code) :
    ∀ (b : cedarc_kernel.ir.Code) (a' b' : Code), RCode a a' → RCode b b' → ∀ r,
      cedarc_kernel.simplify.code_same a b = ok r → r = a'.same b' := by
  induction a with
  | Expr m =>
    intro b a' b' ha hb r h
    cases a' <;> simp only [RCode] at ha
    unfold cedarc_kernel.simplify.code_same at h
    simp only [Result.ok.injEq] at h; subst h; simp [Code.same]
  | ActionEq u =>
    intro b a' b' ha hb r h
    cases a' <;> simp only [RCode] at ha
    unfold cedarc_kernel.simplify.code_same at h
    cases b <;> cases b' <;> simp only [RCode] at hb <;> dsimp only at h <;>
      try (simp only [Result.ok.injEq] at h; subst h; simp [Code.same])
    rw [uid_eq_rel ha hb h]; simp [Code.same]
  | UidIn v us t e iht ihe =>
    intro b a' b' ha hb r h
    cases a' <;> simp only [RCode] at ha
    unfold cedarc_kernel.simplify.code_same at h
    cases b <;> cases b' <;> simp only [RCode] at hb <;> dsimp only at h <;>
      try (simp only [Result.ok.injEq] at h; subst h; simp [Code.same])
    obtain ⟨hv, hus, ht, he⟩ := ha
    obtain ⟨hv2, hus2, ht2, he2⟩ := hb
    simp only [Code.same]
    rw [and_ok_rel (fun b hb => var_eq_ok _ _ hb)
      (fun b hb => and_ok_rel (fun b hb => uids_eq_rel hus hus2 hb)
        (fun b hb => and_ok_rel (fun b hb => iht _ _ _ ht ht2 b hb)
          (fun b hb => ihe _ _ _ he he2 b hb) hb) hb) h]
    subst hv hv2; simp [Bool.and_assoc]
  | TypeIs v ty t e iht ihe =>
    intro b a' b' ha hb r h
    cases a' <;> simp only [RCode] at ha
    unfold cedarc_kernel.simplify.code_same at h
    cases b <;> cases b' <;> simp only [RCode] at hb <;> dsimp only at h <;>
      try (simp only [Result.ok.injEq] at h; subst h; simp [Code.same])
    obtain ⟨hv, hty, ht, he⟩ := ha
    obtain ⟨hv2, hty2, ht2, he2⟩ := hb
    simp only [Code.same]
    rw [and_ok_rel (fun b hb => var_eq_ok _ _ hb)
      (fun b hb => and_ok_rel (fun b hb => name_eq_rel hty hty2 hb)
        (fun b hb => and_ok_rel (fun b hb => iht _ _ _ ht ht2 b hb)
          (fun b hb => ihe _ _ _ he he2 b hb) hb) hb) h]
    subst hv hv2; simp [Bool.and_assoc]
  | Lit x | Pick x | SetRes x | SetErr x =>
    intro b a' b' ha hb r h
    cases a' <;> simp only [RCode] at ha
    unfold cedarc_kernel.simplify.code_same at h
    cases b <;> cases b' <;> simp only [RCode] at hb <;> dsimp only at h <;>
      simp only [Result.ok.injEq] at h <;> subst h <;> simp [Code.same];
      subst_vars; simp [UScalar.eq_equiv]
  | Seq x y ihx ihy | Cond x y ihx ihy | Handle x y ihx ihy =>
    intro b a' b' ha hb r h
    cases a' <;> simp only [RCode] at ha
    unfold cedarc_kernel.simplify.code_same at h
    cases b <;> cases b' <;> simp only [RCode] at hb <;> dsimp only at h <;>
      try (simp only [Result.ok.injEq] at h; subst h; simp [Code.same])
    simp only [Code.same]
    exact and_ok_rel (fun b h1 => ihx _ _ _ ha.1 hb.1 b h1) (fun b h1 => ihy _ _ _ ha.2 hb.2 b h1) h
  | Guard m t iht =>
    intro b a' b' ha hb r h
    cases a' <;> simp only [RCode] at ha
    unfold cedarc_kernel.simplify.code_same at h
    simp only [Result.ok.injEq] at h; subst h; simp [Code.same]
  | Halt | Skip =>
    intro b a' b' ha hb r h
    cases a' <;> simp only [RCode] at ha
    unfold cedarc_kernel.simplify.code_same at h
    cases b <;> cases b' <;> simp only [RCode] at hb <;> dsimp only at h <;>
      simp only [Result.ok.injEq] at h <;> subst h <;> simp [Code.same]

/-! ### Moving classes out of a vector -/

theorem usize_lt (i n : Usize) : (i < n) ↔ i.val < n.val := by
  rw [UScalar.lt_equiv]

theorem take_class_ok {bs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code)}
    {i : Usize} {x bs1} (h : cedarc_kernel.simplify.take_class bs i = ok (x, bs1)) :
    ∃ hi : i.val < bs.val.length, x = bs.val[i.val] ∧
      bs1.val = bs.val.set i.val (alloc.vec.Vec.new cedarc_kernel.types.Uid, .Skip) := by
  unfold cedarc_kernel.simplify.take_class at h
  obtain ⟨⟨p, back⟩, hm, h1⟩ := bind_eq_ok h
  obtain ⟨hi, rfl, hback⟩ := index_mut_eq_ok hm
  simp only [core.mem.swap] at h1
  change ok (bs.val[i.val], back (alloc.vec.Vec.new cedarc_kernel.types.Uid, .Skip)) =
    ok (x, bs1) at h1
  simp only [Result.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨h1a, h1b⟩ := h1
  subst h1a h1b
  exact ⟨hi, rfl, hback _⟩

/-- The classes of `a` at the indices that satisfy `P` are related to those of `b`; the
    others may have been moved out (`take_class`). -/
def RAt (P : Nat → Prop) (a : List (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code))
    (b : List (List EntityUID × Code)) : Prop :=
  a.length = b.length ∧ ∀ j x y, P j → a[j]? = some x → b[j]? = some y → RClass x y

theorem rAt_of_forall₂ {a b} (P : Nat → Prop) (h : List.Forall₂ RClass a b) : RAt P a b := by
  refine ⟨h.length_eq, fun j x y _ hx hy => ?_⟩
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hy
  have := h.get hj hj'
  simpa only [List.get_eq_getElem] using this

theorem rAt_get {P a b} (h : RAt P a b) {j : Nat} (hP : P j) (hj : j < b.length) :
    RClass (a[j]'(by have := h.1; omega)) b[j] :=
  h.2 j _ _ hP (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)

theorem rAt_set {P a b} (h : RAt P a b) (Q : Nat → Prop) {i : Nat} (hQ : ∀ j, Q j → P j ∧ j ≠ i) (d) :
    RAt Q (a.set i d) b := by
  refine ⟨by simp [h.1], fun j x y hq hx hy => ?_⟩
  obtain ⟨hp, hne⟩ := hQ j hq
  rw [List.getElem?_set_ne (Ne.symm hne)] at hx
  exact h.2 j x y hp hx hy

/-! ### Chains -/

theorem chain_into_rel (c : cedarc_kernel.ir.Code) :
    ∀ (c' : Code) out acc r, RCode c c' → List.Forall₂ RClass out.val acc →
      cedarc_kernel.simplify.chain_into c out = ok r →
      List.Forall₂ RClass r.1.val (acc ++ (chainOf c').1) ∧ RCode r.2 (chainOf c').2 := by
  induction c with
  | UidIn v us t e iht ihe =>
    intro c' out acc r hc ho h
    have hc0 := hc
    cases c' <;> simp only [RCode] at hc
    rename_i v' us' t' e'
    obtain ⟨hv, hus, ht, he⟩ := hc
    rw [cedarc_kernel.simplify.chain_into.eq_def] at h
    dsimp only at h
    obtain ⟨b, hb, h1⟩ := bind_eq_ok h
    unfold cedarc_kernel.simplify.is_action at hb
    cases v <;> simp only [Result.ok.injEq] at hb <;> subst hb <;> subst hv <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
    case Action =>
      obtain ⟨out1, ho1, h4⟩ := bind_eq_ok h1
      have hacc : List.Forall₂ RClass out1.val (acc ++ [(us', t')]) := by
        rw [push_eq_ok ho1]; exact List.rel_append ho (.cons ⟨hus, ht⟩ .nil)
      have := ihe e' out1 (acc ++ [(us', t')]) r he hacc h4
      simpa [chainOf, absVar] using this
    all_goals
      simp only [Result.ok.injEq] at h1; subst h1
      simpa [chainOf, absVar] using ⟨ho, hc0⟩
  | Expr _ | ActionEq _ | TypeIs _ _ _ _ _ _ | Lit _ | Pick _ | SetRes _ | SetErr _ | Seq _ _ _ _
  | Cond _ _ _ _ | Handle _ _ _ _ | Guard _ _ _ | Halt | Skip =>
    intro c' out acc r hc ho h
    have hc0 := hc
    rw [cedarc_kernel.simplify.chain_into.eq_def] at h
    dsimp only at h
    simp only [Result.ok.injEq] at h; subst h
    cases c' <;> simp only [RCode] at hc; simpa [chainOf] using ⟨ho, hc0⟩

theorem chain_of_rel {c : cedarc_kernel.ir.Code} {c' : Code} (hc : RCode c c') {r}
    (h : cedarc_kernel.simplify.chain_of c = ok r) :
    List.Forall₂ RClass r.1.val (chainOf c').1 ∧ RCode r.2 (chainOf c').2 := by
  have := chain_into_rel c c' _ [] r hc (by simp) h
  simpa using this

theorem chainBuild_cons (x : List EntityUID × Code) (bs : List (List EntityUID × Code)) (f : Code) :
    chainBuild (x :: bs) f = .uidIn .action x.1 x.2 (chainBuild bs f) := by
  cases x; rfl

/-- A chain is rebuilt from its classes (the `else` branch of `merge_chain`). -/
theorem chainBuild_chainOf (c : Code) : chainBuild (chainOf c).1 (chainOf c).2 = c := by
  induction c with
  | uidIn v us t e _ ihe =>
    cases v
    case action => simp only [chainOf, chainBuild_cons]; rw [ihe]
    all_goals rfl
  | _ => rfl

theorem chain_build_rel {bs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code)}
    {bs' : List (List EntityUID × Code)} (hb : List.Forall₂ RClass bs.val bs')
    {f : cedarc_kernel.ir.Code} {f' : Code} (hf : RCode f f') {r}
    (h : cedarc_kernel.simplify.chain_build bs f = ok r) : RCode r (chainBuild bs' f') := by
  have hl := hb.length_eq
  unfold cedarc_kernel.simplify.chain_build at h
  suffices H : ∀ (m : Nat) bs1 out (i : Usize) r, i.val = m → i.val ≤ bs'.length →
      RAt (· < i.val) bs1.val bs' → RCode out (chainBuild (bs'.drop i.val) f') →
      cedarc_kernel.simplify.chain_build_loop bs1 out i = ok r → RCode r (chainBuild bs' f') by
    refine H _ bs f _ r rfl (by simp [hl]) (rAt_of_forall₂ _ hb) ?_ h
    rw [alloc.vec.Vec.len_val, List.drop_eq_nil_of_le (by simp; omega)]; simpa [chainBuild]
  intro m
  induction m with
  | zero =>
    intro bs1 out i r hm _ _ ho h
    rw [cedarc_kernel.simplify.chain_build_loop.eq_1, ite_eq_right (by rw [usize_pos]; omega)] at h
    simp only [Result.ok.injEq] at h; subst h
    simpa [hm] using ho
  | succ m ih =>
    intro bs1 out i r hm hi ht ho h
    rw [cedarc_kernel.simplify.chain_build_loop.eq_1, ite_eq_left ((usize_pos i).mpr (by omega))] at h
    obtain ⟨i1, hi1, h1⟩ := bind_eq_ok h
    obtain ⟨⟨⟨v, c⟩, bs2⟩, hp, h2⟩ := bind_eq_ok h1
    have ei1 : i1.val = i.val - 1 := by have := sub_ok hi1; simpa using this
    obtain ⟨hil, ex, eb2⟩ := take_class_ok hp
    have hj : i1.val < bs'.length := by omega
    have e := rAt_get ht (by omega) hj
    rw [← ex] at e
    refine ih bs2 _ i1 r (by omega) (by omega) ?_ ?_ h2
    · rw [eb2]; exact rAt_set ht _ (fun j hj => ⟨by omega, by omega⟩) _
    · rw [List.drop_eq_getElem_cons hj, show i1.val + 1 = i.val by omega, chainBuild_cons]
      exact ⟨rfl, e.1, e.2, ho⟩

/-! ### Disjoint classes -/

/-- No UID of the class `b` is in the class `b'`. -/
def disjD (b b' : List EntityUID × Code) : Bool := b.1.all fun u => !b'.1.contains u

theorem all_drop_iff {β : Type} (l : List β) (f : β → Bool) (k : Nat) :
    (l.drop k).all f = true ↔ ∀ j, k ≤ j → ∀ hj : j < l.length, f l[j] = true := by
  rw [List.all_eq_true]
  constructor
  · intro h j hk hj
    apply h
    rw [List.mem_iff_getElem]
    exact ⟨j - k, by simp; omega, by simp [show k + (j - k) = j by omega]⟩
  · intro h x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [List.getElem_drop]
    exact h _ (by omega) _

theorem pairwiseDisj_iff (l : List (List EntityUID × Code)) :
    pairwiseDisj l = true ↔ ∀ j (hj : j < l.length), (l.drop (j + 1)).all (disjD l[j]) = true := by
  induction l with
  | nil => simp [pairwiseDisj]
  | cons b rest ih =>
    simp only [pairwiseDisj, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, h1⟩ j hj
      cases j with
      | zero => simpa [disjD] using h0
      | succ j => simpa only [List.getElem_cons_succ, List.drop_succ_cons] using h1 j (by simp at hj; omega)
    · intro h
      have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero] at h0
      refine ⟨by simpa [disjD] using h0, fun j hj => ?_⟩
      have h1 := h (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, List.drop_succ_cons] at h1
      exact h1

theorem disjoint_rel {us us2 : alloc.vec.Vec cedarc_kernel.types.Uid} {l l2 : List EntityUID}
    (hu : List.Forall₂ RUid us.val l) (hu2 : List.Forall₂ RUid us2.val l2) {r}
    (h : cedarc_kernel.simplify.disjoint us us2 = ok r) : r = l.all fun u => !l2.contains u := by
  have hl := hu.length_eq
  refine all_rel l _ (cedarc_kernel.simplify.disjoint_loop us us2) (fun i r h => ?_) h
  rw [cedarc_kernel.simplify.disjoint_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < l.length := by omega
    obtain ⟨u, hu1, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hu1
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have e := hu.get hi hil
    simp only [List.get_eq_getElem] at e
    have eb := uids_contain_rel hu2 e hb
    refine Or.inl ⟨hil, ?_⟩
    split at h2
    · simp only [Result.ok.injEq] at h2; subst h2
      exact Or.inl ⟨by simpa [eb] using ‹b = true›, rfl⟩
    · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      exact Or.inr ⟨by simpa [eb] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem disjoint_from_rel {bs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code)}
    {bs' : List (List EntityUID × Code)} (hb : List.Forall₂ RClass bs.val bs') {i : Usize}
    (hi : i.val < bs'.length) {r} (h : cedarc_kernel.simplify.disjoint_from bs i = ok r) :
    r = (bs'.drop (i.val + 1)).all (disjD bs'[i.val]) := by
  have hl := hb.length_eq
  unfold cedarc_kernel.simplify.disjoint_from at h
  obtain ⟨j0, hj0, h1⟩ := bind_eq_ok h
  have := all_loop bs'.length (fun j => ∃ hj : j < bs'.length, disjD bs'[i.val] bs'[j] = true)
    (cedarc_kernel.simplify.disjoint_from_loop bs i) (by
      intro j r h
      rw [cedarc_kernel.simplify.disjoint_from_loop.eq_1] at h
      split at h
      · rename_i hj; rw [usize_lt_len] at hj
        have hjl : j.val < bs'.length := by omega
        obtain ⟨p, hp, h2⟩ := bind_eq_ok h
        obtain ⟨hpx, rfl⟩ := index_eq_ok hp
        obtain ⟨q, hq, h3⟩ := bind_eq_ok h2
        obtain ⟨hqx, rfl⟩ := index_eq_ok hq
        obtain ⟨b, hb1, h4⟩ := bind_eq_ok h3
        have ep := hb.get hpx hi
        have eq := hb.get hqx hjl
        simp only [List.get_eq_getElem] at ep eq
        have eb := disjoint_rel ep.1 eq.1 hb1
        refine Or.inl ⟨hjl, ?_⟩
        split at h4
        · obtain ⟨j1, hj1, h5⟩ := bind_eq_ok h4
          exact Or.inr ⟨⟨hjl, by rw [disjD, ← eb]; assumption⟩, j1, add1_eq_ok hj1, h5⟩
        · simp only [Result.ok.injEq] at h4; subst h4
          exact Or.inl ⟨fun ⟨_, h'⟩ => by rw [disjD, ← eb] at h'; simp_all, rfl⟩
      · rename_i hj; rw [usize_lt_len] at hj
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) j0 r h1
  have ej0 := add1_eq_ok hj0
  rw [ej0] at this
  apply Bool.eq_iff_iff.mpr
  rw [this, all_drop_iff]
  constructor
  · intro h j hk hj; exact (h j hk hj).2
  · intro h j hk hj; exact ⟨hj, h j hk hj⟩

theorem pairwise_disj_rel {bs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code)}
    {bs' : List (List EntityUID × Code)} (hb : List.Forall₂ RClass bs.val bs') {r}
    (h : cedarc_kernel.simplify.pairwise_disj bs = ok r) : r = pairwiseDisj bs' := by
  have hl := hb.length_eq
  have := all_loop bs'.length
    (fun j => ∃ hj : j < bs'.length, (bs'.drop (j + 1)).all (disjD bs'[j]) = true)
    (cedarc_kernel.simplify.pairwise_disj_loop bs) (by
      intro i r h
      rw [cedarc_kernel.simplify.pairwise_disj_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        have hil : i.val < bs'.length := by omega
        obtain ⟨b, hb1, h1⟩ := bind_eq_ok h
        have eb := disjoint_from_rel hb hil hb1
        refine Or.inl ⟨hil, ?_⟩
        split at h1
        · obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
          exact Or.inr ⟨⟨hil, by rw [← eb]; assumption⟩, i1, add1_eq_ok hi1, h2⟩
        · simp only [Result.ok.injEq] at h1; subst h1
          exact Or.inl ⟨fun ⟨_, h⟩ => by simp_all, rfl⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
  apply Bool.eq_iff_iff.mpr
  rw [this, pairwiseDisj_iff]
  constructor
  · intro h j hj; exact (h j (Nat.zero_le _) hj).2
  · intro h j _ hj; exact ⟨hj, h j hj⟩

/-! ### `mergeEq` -/

theorem push_uids_rel {vs : alloc.vec.Vec cedarc_kernel.types.Uid} {vl : List EntityUID}
    (hv : List.Forall₂ RUid vs.val vl) :
    ∀ us acc (k : Usize) r, List.Forall₂ RUid us.val acc →
      cedarc_kernel.simplify.merge_step_loop0_loop0 us vs k = ok r →
      List.Forall₂ RUid r.val (acc ++ vl.drop k.val) := by
  have hl := hv.length_eq
  intro us acc k r hu h
  have := fm_loop RUid vl (fun x => some x)
    (fun out k => cedarc_kernel.simplify.merge_step_loop0_loop0 out vs k) (fun out i r h => ?_) us
    k r acc hu h
  · simpa using this
  rw [cedarc_kernel.simplify.merge_step_loop0_loop0.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < vl.length := by omega
    obtain ⟨u, hu1, h1⟩ := bind_eq_ok h
    obtain ⟨hux, rfl⟩ := index_eq_ok hu1
    obtain ⟨u1, hu2, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    rw [clone_uid_ok _ _ hu2] at ho1
    have e := hv.get hux hil
    simp only [List.get_eq_getElem] at e
    exact Or.inl ⟨hil, i2, add1_eq_ok hi2, Or.inr ⟨_, _, out1, rfl, e, push_eq_ok ho1, h4⟩⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem merge_step_loop_rel {bl : List (List EntityUID × Code)} (h0 : 0 < bl.length)
    {c0 : cedarc_kernel.ir.Code} (hc0 : RCode c0 bl[0].2) {n : Usize} (hn : n.val = bl.length) :
    ∀ (m : Nat) bs us nots (j : Usize) accU accN r,
      bl.length - j.val = m → RAt (j.val ≤ ·) bs.val bl →
      List.Forall₂ RUid us.val accU → List.Forall₂ RClass nots.val accN →
      cedarc_kernel.simplify.merge_step_loop0 n bs us c0 nots j = ok r →
      List.Forall₂ RUid r.1.val
          (accU ++ ((bl.drop j.val).filter fun b => bl[0].2.same b.2).flatMap (·.1)) ∧
        List.Forall₂ RClass r.2.val (accN ++ (bl.drop j.val).filter fun b => !bl[0].2.same b.2) := by
  intro m
  induction m with
  | zero =>
    intro bs us nots j accU accN r hm hb hu hn' h
    rw [cedarc_kernel.simplify.merge_step_loop0.eq_1] at h
    rw [ite_eq_right (by rw [usize_lt]; omega)] at h
    simp only [Result.ok.injEq] at h; subst h
    rw [List.drop_eq_nil_of_le (by omega)]; simpa using ⟨hu, hn'⟩
  | succ m ih =>
    intro bs us nots j accU accN r hm hb hu hn' h
    have hl := hb.1
    rw [cedarc_kernel.simplify.merge_step_loop0.eq_1] at h
    rw [ite_eq_left (by rw [usize_lt]; omega)] at h
    have hjl : j.val < bl.length := by omega
    obtain ⟨pj, hpj, h2⟩ := bind_eq_ok h
    obtain ⟨hjx, rfl⟩ := index_eq_ok hpj
    obtain ⟨b, hb1, h3⟩ := bind_eq_ok h2
    have ej := rAt_get hb (Nat.le_refl _) hjl
    have eb := code_same_rel _ _ _ _ hc0 ej.2 b hb1
    rw [List.drop_eq_getElem_cons hjl, List.filter_cons, List.filter_cons]
    split at h3
    · rename_i hbt
      obtain ⟨us1, hus1, h4⟩ := bind_eq_ok h3
      obtain ⟨j1, hj1, h5⟩ := bind_eq_ok h4
      have eu := push_uids_rel ej.1 us accU 0#usize us1 hu hus1
      simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at eu
      have hj1 := add1_eq_ok hj1
      have := ih bs us1 nots j1 (accU ++ bl[j.val].1) accN r (by omega)
        ⟨hl, fun k x y hk => hb.2 k x y (by omega)⟩ eu hn' h5
      rw [hj1] at this
      rw [← eb, hbt]
      simpa using this
    · rename_i hbt
      obtain ⟨⟨p, bs1⟩, hp, h4⟩ := bind_eq_ok h3
      obtain ⟨hpl, ep, ebs1⟩ := take_class_ok hp
      obtain ⟨nots1, hn1, h6⟩ := bind_eq_ok h4
      obtain ⟨j1, hj1, h7⟩ := bind_eq_ok h6
      have hj1 := add1_eq_ok hj1
      have en : List.Forall₂ RClass nots1.val (accN ++ [bl[j.val]]) := by
        rw [push_eq_ok hn1, ep]; exact List.rel_append hn' (.cons ej .nil)
      have := ih bs1 us nots1 j1 accU (accN ++ [bl[j.val]]) r (by omega)
        (by rw [ebs1]; exact rAt_set hb _ (fun k hk => ⟨by omega,
          by omega⟩) _) hu en h7
      rw [hj1] at this
      rw [← eb]
      simp only [Bool.not_eq_true] at hbt
      simpa [hbt] using this

theorem merge_step_rel {bs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code)}
    {bl : List (List EntityUID × Code)} (hb : List.Forall₂ RClass bs.val bl) (h0 : 0 < bl.length) {r}
    (h : cedarc_kernel.simplify.merge_step bs = ok r) :
    RClass r.1 (bl[0].1 ++ ((bl.drop 1).filter fun b => bl[0].2.same b.2).flatMap (·.1), bl[0].2) ∧
      List.Forall₂ RClass r.2.val ((bl.drop 1).filter fun b => !bl[0].2.same b.2) := by
  have hl := hb.length_eq
  have e0 := hb.get (by omega) h0
  simp only [List.get_eq_getElem] at e0
  unfold cedarc_kernel.simplify.merge_step at h
  obtain ⟨⟨⟨us, c0⟩, bs1⟩, hp0, h1⟩ := bind_eq_ok h
  obtain ⟨_, ep, ebs1⟩ := take_class_ok hp0
  have ep' : (us, c0) = bs.val[0] := by simpa using ep
  rw [← ep'] at e0
  obtain ⟨⟨us1, nots⟩, hl1, h3⟩ := bind_eq_ok h1
  change ok ((us1, c0), nots) = ok r at h3
  simp only [Result.ok.injEq] at h3; subst h3
  have ha : RAt (fun k => (1#usize : Usize).val ≤ k) bs1.val bl := by
    rw [ebs1]
    exact rAt_set (rAt_of_forall₂ (fun _ => True) hb) _ (fun k hk => ⟨trivial, by
      have : (1#usize : Usize).val = 1 := rfl
      have : (0#usize : Usize).val = 0 := rfl
      omega⟩) _
  have hn : (alloc.vec.Vec.len bs).val = bl.length := by simp [hl]
  have := merge_step_loop_rel h0 e0.2 hn _ bs1 us _ 1#usize bl[0].1 [] _ rfl ha e0.1 (by simp) hl1
  simp only [show (1#usize : Usize).val = 1 from rfl, List.nil_append] at this
  exact ⟨⟨this.1, e0.2⟩, this.2⟩

theorem mergeEq_cons (x : List EntityUID × Code) (rest : List (List EntityUID × Code)) :
    mergeEq (x :: rest) =
      (x.1 ++ (rest.filter fun b => x.2.same b.2).flatMap (·.1), x.2) ::
        mergeEq (rest.filter fun b => !x.2.same b.2) := by
  cases x; rw [mergeEq]

theorem merge_eq_loop_rel :
    ∀ (n : Nat) (bl : List (List EntityUID × Code))
      (out rest : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code))
      (acc : List (List EntityUID × Code)) r,
      bl.length < n → List.Forall₂ RClass rest.val bl → List.Forall₂ RClass out.val acc →
      cedarc_kernel.simplify.merge_eq_loop out rest = ok r →
      List.Forall₂ RClass r.val (acc ++ mergeEq bl) := by
  intro n
  induction n with
  | zero => intro bl _ _ _ _ hn; omega
  | succ n ih =>
    intro bl out rest acc r hn hb ho h
    have hl := hb.length_eq
    rw [cedarc_kernel.simplify.merge_eq_loop.eq_1] at h
    split at h
    · rename_i hpos; simp only [usize_pos, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hpos
      have h0 : 0 < bl.length := by omega
      obtain ⟨⟨p, rest1⟩, hs, h1⟩ := bind_eq_ok h
      obtain ⟨out1, ho1, h2⟩ := bind_eq_ok h1
      obtain ⟨hp, hr⟩ := merge_step_rel hb h0 hs
      obtain ⟨x, xs, rfl⟩ : ∃ x xs, bl = x :: xs := List.exists_cons_of_length_pos h0
      simp only [List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero] at hp hr
      have := ih _ out1 rest1 (acc ++ [_]) r
        (by simp at hn; have := List.length_filter_le (fun b => !x.2.same b.2) xs; omega) hr
        (by rw [push_eq_ok ho1]; exact List.rel_append ho (.cons hp .nil)) h2
      rw [mergeEq_cons]; simpa using this
    · rename_i hpos; simp only [usize_pos, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hpos
      simp only [Result.ok.injEq] at h; subst h
      rw [List.length_eq_zero_iff.mp (by omega : bl.length = 0)]
      simp [mergeEq]; exact ho

theorem merge_eq_rel {bs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code)}
    {bl : List (List EntityUID × Code)} (hb : List.Forall₂ RClass bs.val bl) {r}
    (h : cedarc_kernel.simplify.merge_eq bs = ok r) : List.Forall₂ RClass r.val (mergeEq bl) := by
  unfold cedarc_kernel.simplify.merge_eq at h
  have := merge_eq_loop_rel (bl.length + 1) bl _ bs [] r (by omega) hb (by simp) h
  simpa using this

/-! ### `mergeChain` and `mergeAction` -/

theorem drop_same_rel {bs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.ir.Code)}
    {bl : List (List EntityUID × Code)} (hb : List.Forall₂ RClass bs.val bl)
    {f : cedarc_kernel.ir.Code} {f' : Code} (hf : RCode f f') {r}
    (h : cedarc_kernel.simplify.drop_same bs f = ok r) :
    List.Forall₂ RClass r.val (bl.filter fun b => !b.2.same f') := by
  have hl := hb.length_eq
  unfold cedarc_kernel.simplify.drop_same at h
  suffices H : ∀ (m : Nat) bs1 out (i : Usize) acc r, bl.length - i.val = m →
      RAt (i.val ≤ ·) bs1.val bl → List.Forall₂ RClass out.val acc →
      cedarc_kernel.simplify.drop_same_loop f (alloc.vec.Vec.len bs) bs1 out i = ok r →
      List.Forall₂ RClass r.val (acc ++ (bl.drop i.val).filter fun b => !b.2.same f') by
    have := H _ bs _ 0#usize [] r rfl (rAt_of_forall₂ _ hb) (by simp) h
    simpa using this
  have hn : (alloc.vec.Vec.len bs).val = bl.length := by simp [hl]
  intro m
  induction m with
  | zero =>
    intro bs1 out i acc r hm _ ho h
    rw [cedarc_kernel.simplify.drop_same_loop.eq_1, ite_eq_right (by rw [usize_lt]; omega)] at h
    simp only [Result.ok.injEq] at h; subst h
    rw [List.drop_eq_nil_of_le (by omega)]; simpa using ho
  | succ m ih =>
    intro bs1 out i acc r hm ht ho h
    have hl1 := ht.1
    rw [cedarc_kernel.simplify.drop_same_loop.eq_1, ite_eq_left (by rw [usize_lt]; omega)] at h
    have hil : i.val < bl.length := by omega
    obtain ⟨p, hp, h1⟩ := bind_eq_ok h
    obtain ⟨hpx, rfl⟩ := index_eq_ok hp
    have e := rAt_get ht (Nat.le_refl _) hil
    obtain ⟨b, hb1, h2⟩ := bind_eq_ok h1
    have eb := code_same_rel _ _ _ _ e.2 hf b hb1
    obtain ⟨⟨bs2, out2⟩, hif, h3⟩ := bind_eq_ok h2
    obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    have hi2 := add1_eq_ok hi2
    rw [List.drop_eq_getElem_cons hil, List.filter_cons]
    split at hif
    · rename_i hbt
      simp only [Result.ok.injEq, Prod.mk.injEq] at hif; obtain ⟨rfl, rfl⟩ := hif
      have := ih bs1 out i2 acc r (by omega)
        ⟨hl1, fun k x y hk => ht.2 k x y (by omega)⟩ ho h4
      rw [hi2] at this
      rw [← eb, hbt]; simpa using this
    · rename_i hbt
      obtain ⟨⟨q, bs3⟩, hq, h5⟩ := bind_eq_ok hif
      obtain ⟨_, eq, ebs3⟩ := take_class_ok hq
      obtain ⟨out3, ho3, h6⟩ := bind_eq_ok h5
      simp only [Result.ok.injEq, Prod.mk.injEq] at h6; obtain ⟨rfl, rfl⟩ := h6
      have := ih bs3 out3 i2 (acc ++ [bl[i.val]]) r (by omega)
        (by rw [ebs3]; exact rAt_set ht _ (fun k hk => ⟨by omega,
          by omega⟩) _)
        (by rw [push_eq_ok ho3, eq]; exact List.rel_append ho (.cons e .nil)) h4
      rw [hi2] at this
      rw [← eb]; simp only [Bool.not_eq_true] at hbt; simpa [hbt] using this

theorem merge_chain_rel {c : cedarc_kernel.ir.Code} {c' : Code} (hc : RCode c c') {r}
    (h : cedarc_kernel.simplify.merge_chain c = ok r) : RCode r (mergeChain c') := by
  unfold cedarc_kernel.simplify.merge_chain at h
  obtain ⟨⟨v, c1⟩, hv, h1⟩ := bind_eq_ok h
  obtain ⟨e1, e2⟩ := chain_of_rel hc hv
  obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
  have eb := pairwise_disj_rel e1 hb
  unfold mergeChain
  rw [← eb]
  split at h2
  · rename_i hbt
    rw [ite_eq_left hbt]
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
    obtain ⟨bs, hbs, h4⟩ := bind_eq_ok h3
    exact chain_build_rel (merge_eq_rel (drop_same_rel e1 e2 hv1) hbs) e2 h4
  · rename_i hbt
    rw [ite_eq_right hbt]
    have := chain_build_rel e1 e2 h2
    rwa [chainBuild_chainOf] at this

theorem merge_action_rel (c : cedarc_kernel.ir.Code) :
    ∀ (c' : Code) r, RCode c c' → cedarc_kernel.simplify.merge_action c = ok r →
      RCode r (mergeAction c') := by
  induction c with
  | Seq a b iha ihb =>
    intro c' r hc h
    cases c' <;> simp only [RCode] at hc
    unfold cedarc_kernel.simplify.merge_action at h
    obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
    obtain ⟨c2, hc2, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    simp only [mergeAction, RCode]
    exact ⟨iha _ _ hc.1 hc1, ihb _ _ hc.2 hc2⟩
  | UidIn v us t e iht ihe =>
    intro c' r hc h
    have hc0 := hc
    cases c' <;> simp only [RCode] at hc
    obtain ⟨hv, _, _, _⟩ := hc
    unfold cedarc_kernel.simplify.merge_action at h
    obtain ⟨b, hb, h1⟩ := bind_eq_ok h
    unfold cedarc_kernel.simplify.is_action at hb
    cases v <;> simp only [Result.ok.injEq] at hb <;> subst hb <;> subst hv <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
    case Action => simp only [absVar, mergeAction]; exact merge_chain_rel hc0 h1
    all_goals
      simp only [Result.ok.injEq] at h1; subst h1; simpa [mergeAction, absVar] using hc0
  | Expr _ | ActionEq _ | TypeIs _ _ _ _ _ _ | Lit _ | Pick _ | SetRes _ | SetErr _
  | Cond _ _ _ _ | Handle _ _ _ _ | Guard _ _ _ | Halt | Skip =>
    intro c' r hc h
    have hc0 := hc
    unfold cedarc_kernel.simplify.merge_action at h
    simp only [Result.ok.injEq] at h; subst h
    cases c' <;> simp only [RCode] at hc; simpa [mergeAction] using hc0

end CedarcProofs
