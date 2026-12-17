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

import KernelProofs.Walk
import KernelProofs.Subst
import KernelProofs.Lists
import KernelProofs.Types
import CedarcSpec.Thm.MergedTyping.Classes

/-!
# The classes of environments: `vars_of`, `vtree_of`, `env_ids`, `canon_tab`, `caps_eq`,
`group_first_fit`

The kernel (`cedarc/kernel/src/classes.rs`) refines the definitions of the section "Classes of
environments" of `spec/CedarcSpec/Exec/MergedTyping.lean`:

* `vars_of`, `vars_of_list`, `vars_of_rec` are `varsOf`, `varsOfList`, `varsOfRec`
  (`vars_of_rel`). `vtree_of` builds a tree with `varsOf` at every node (`RVT`, `vtree_of_rel`).
* `canon_of_envs` is `canonTab` (`canon_of_envs_rel`): the fields of the request types are
  interned to numbers (`env_ids_rel`), and the rows are first fit over the numbers.
* `caps_eq` is `capsEq` (`caps_eq_rel`).
* `group_first_fit` is `groupFirstFit` of the keys `keysOf (canonRow canon vs) sts idx`
  (`group_first_fit_rel`). The loop invariant is that of the first-fit fold
  (`ffFold`, equal to `groupFirstFit` by `ffFold_eq`), together with the invariant of the slot
  table: `slot[n]` is the first class whose entries have canon number `n` (`SlotInv`), and of the
  class of the dead entries (`DeadInv`).
* `subst_vt` is `Merged.subst` (`subst_vt_rel`): a subtree whose set has no `action` is kept,
  and `substituteAction` keeps an expression without an `action` variable (`mapOnVars_noact_n`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.Merged

namespace KernelProofs

/-! ### Variable sets -/

/-- The set of fields of the kernel's `VarSet`. -/
def absVS (v : cedarc_kernel.classes.VarSet) : Cedarc.Merged.VarSet :=
  ⟨v.principal, v.action, v.resource, v.context⟩

theorem VarSet_union_comm (a b : Cedarc.Merged.VarSet) : a.union b = b.union a := by
  rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
  simp [Cedarc.Merged.VarSet.union, Bool.or_comm]

theorem VarSet_union_assoc (a b c : Cedarc.Merged.VarSet) :
    (a.union b).union c = a.union (b.union c) := by
  rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
  simp [Cedarc.Merged.VarSet.union, Bool.or_assoc]

theorem VarSet_union_empty (a : Cedarc.Merged.VarSet) : Cedarc.Merged.VarSet.empty.union a = a := by
  rcases a with ⟨a1, a2, a3, a4⟩
  simp [Cedarc.Merged.VarSet.union, Cedarc.Merged.VarSet.empty]

theorem vs_empty_ok : cedarc_kernel.classes.vs_empty = ok ⟨false, false, false, false⟩ := rfl

theorem vs_union_ok (a b : cedarc_kernel.classes.VarSet) :
    cedarc_kernel.classes.vs_union a b = ok ⟨a.principal || b.principal, a.action || b.action,
      a.resource || b.resource, a.context || b.context⟩ := by
  rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
  unfold cedarc_kernel.classes.vs_union
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> simp

theorem vs_union_abs {a b r : cedarc_kernel.classes.VarSet}
    (h : cedarc_kernel.classes.vs_union a b = ok r) : absVS r = (absVS a).union (absVS b) := by
  rw [vs_union_ok] at h
  simp only [Result.ok.injEq] at h; subst h; rfl

theorem vs_empty_abs {r : cedarc_kernel.classes.VarSet}
    (h : cedarc_kernel.classes.vs_empty = ok r) : absVS r = Cedarc.Merged.VarSet.empty := by
  rw [vs_empty_ok] at h
  simp only [Result.ok.injEq] at h; subst h; rfl

/-! ### Arithmetic on `usize` -/

theorem usize_add_ok {a b c : Usize} (h : (a + b : Aeneas.Std.Result Usize) = ok c) : c.val = a.val + b.val := by
  have := UScalar.add_equiv a b
  rw [h] at this
  simpa using this.2.1

theorem usize_sub_ok {a b c : Usize} (h : (a - b : Aeneas.Std.Result Usize) = ok c) : c.val + b.val = a.val := by
  have := UScalar.sub_equiv a b
  rw [h] at this
  simpa using this.2.1.symm

theorem usize_div_ok {a b c : Usize} (hb : b.val ≠ 0) (h : (a / b : Aeneas.Std.Result Usize) = ok c) :
    c.val = a.val / b.val := by
  obtain ⟨z, hz, hv⟩ := UScalar.div_spec a hb
  rw [hz] at h
  simp only [Result.ok.injEq] at h; subst h; exact hv

theorem usize_rem_ok {a b c : Usize} (hb : b.val ≠ 0) (h : (a % b : Aeneas.Std.Result Usize) = ok c) :
    c.val = a.val % b.val := by
  have := ok_of_spec (UScalar.rem_spec a hb) h
  simpa using this

theorem vs_code_abs (v : cedarc_kernel.classes.VarSet) {r : Usize}
    (h : cedarc_kernel.classes.vs_code v = ok r) : r.val = (absVS v).code := by
  rcases v with ⟨a, b, c, d⟩
  unfold cedarc_kernel.classes.vs_code at h
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [Cedarc.Merged.VarSet.code, absVS] at h ⊢ <;> simp at h ⊢ <;>
    first | (have := usize_add_ok h; simpa using this) | skip

/-! ### Folds over the elements of a vector -/

/-- A loop that carries a state `s`, abstracted to `abs s`, and folds `F` over `l` from `i`. -/
theorem fold_loop_abs {σ τ γ : Type} (n : Nat) (l : List γ) (hn : n = l.length) (abs : σ → τ)
    (F : τ → γ → τ) (L : σ → Usize → Aeneas.Std.Result σ)
    (step : ∀ s i r, L s i = ok r →
      (i.val < n ∧ ∃ s1 i1, (∃ h : i.val < l.length, abs s1 = F (abs s) l[i.val]) ∧
        i1.val = i.val + 1 ∧ L s1 i1 = ok r) ∨
      (n ≤ i.val ∧ r = s)) :
    ∀ s i r, L s i = ok r → abs r = (l.drop i.val).foldl F (abs s) := by
  intro s i r h
  induction hm : n - i.val generalizing s i with
  | zero =>
    rcases step s i r h with ⟨hi, _⟩ | ⟨hi, rfl⟩
    · omega
    · rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ m ih =>
    rcases step s i r h with ⟨hi, s1, i1, ⟨hl, hs⟩, hi1, h1⟩ | ⟨hi, rfl⟩
    · have := ih s1 i1 h1 (by omega)
      rw [this, List.drop_eq_getElem_cons hl, List.foldl_cons, hs, hi1]
    · omega

theorem foldl_union_varsOf (l : List Expr) (s : Cedarc.Merged.VarSet) :
    l.foldl (fun a x => a.union (varsOf x)) s = s.union (varsOfList l) := by
  induction l generalizing s with
  | nil =>
    simp only [List.foldl_nil, varsOfList]
    rcases s with ⟨a, b, c, d⟩
    simp [Cedarc.Merged.VarSet.union, Cedarc.Merged.VarSet.empty]
  | cons x xs ih => rw [List.foldl_cons, ih, varsOfList, VarSet_union_assoc]

theorem foldl_union_varsOfRec (l : List (Attr × Expr)) (s : Cedarc.Merged.VarSet) :
    l.foldl (fun a p => a.union (varsOf p.2)) s = s.union (varsOfRec l) := by
  induction l generalizing s with
  | nil =>
    simp only [List.foldl_nil, varsOfRec]
    rcases s with ⟨a, b, c, d⟩
    simp [Cedarc.Merged.VarSet.union, Cedarc.Merged.VarSet.empty]
  | cons p xs ih =>
    obtain ⟨a, x⟩ := p
    rw [List.foldl_cons, ih, varsOfRec, VarSet_union_assoc]

/-! ### `vars_of` -/

theorem vs_of_var_abs (v : cedarc_kernel.types.Var) {r : cedarc_kernel.classes.VarSet}
    (h : cedarc_kernel.classes.vs_of_var v = ok r) : absVS r = varsOf (.var (absVar v)) := by
  cases v <;> simp only [cedarc_kernel.classes.vs_of_var, Result.ok.injEq] at h <;> subst h <;>
    simp [absVS, varsOf, absVar]

theorem vars_of_list_rel (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' →
      ∀ r, cedarc_kernel.classes.vars_of x = ok r → absVS r = varsOf x')
    (xs : alloc.vec.Vec cedarc_kernel.types.Expr) (hn : evsz xs < n) {xs' : List Expr}
    (hx : RExprs xs.val xs') {r} (h : cedarc_kernel.classes.vars_of_list xs = ok r) :
    absVS r = varsOfList xs' := by
  rw [RExprs_iff] at hx
  unfold cedarc_kernel.classes.vars_of_list at h
  obtain ⟨v0, hv0, h1⟩ := bind_eq_ok h
  have e0 := vs_empty_abs hv0
  have := fold_loop_abs xs.val.length xs' hx.length_eq absVS
    (fun a x => a.union (varsOf x)) (cedarc_kernel.classes.vars_of_list_loop xs) (by
    intro s i r h
    rw [cedarc_kernel.classes.vars_of_list_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨vs1, hvs1, h2⟩ := bind_eq_ok h1
      obtain ⟨vs2, hvs2, h3⟩ := bind_eq_ok h2
      obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
      obtain ⟨_, rfl⟩ := index_eq_ok he
      have hi' : i.val < xs'.length := by rw [← hx.length_eq]; exact hi
      have ex := ih xs.val[i.val] (by have := evsz_get xs i.val hi; omega) (forall₂_get hx i.val hi hi')
        _ hvs1
      refine Or.inl ⟨hi, vs2, i2, ⟨hi', ?_⟩, add1_eq_ok hi2, h4⟩
      rw [vs_union_abs hvs2, ex]
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) v0 0#usize r h1
  rw [this, foldl_union_varsOf] <;> simp [e0, VarSet_union_empty]

theorem vars_of_rec_rel (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' →
      ∀ r, cedarc_kernel.classes.vars_of x = ok r → absVS r = varsOf x')
    (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr)) (hn : avsz axs < n)
    {axs' : List (Attr × Expr)} (hx : RAttrExprs axs.val axs') {r}
    (h : cedarc_kernel.classes.vars_of_rec axs = ok r) : absVS r = varsOfRec axs' := by
  rw [RAttrExprs_iff] at hx
  unfold cedarc_kernel.classes.vars_of_rec at h
  obtain ⟨v0, hv0, h1⟩ := bind_eq_ok h
  have e0 := vs_empty_abs hv0
  have := fold_loop_abs axs.val.length axs' hx.length_eq absVS
    (fun a p => a.union (varsOf p.2)) (cedarc_kernel.classes.vars_of_rec_loop axs) (by
    intro s i r h
    rw [cedarc_kernel.classes.vars_of_rec_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨p, hp, h1⟩ := bind_eq_ok h
      obtain ⟨vs1, hvs1, h2⟩ := bind_eq_ok h1
      obtain ⟨vs2, hvs2, h3⟩ := bind_eq_ok h2
      obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
      obtain ⟨_, hpe⟩ := index_eq_ok hp
      have hi' : i.val < axs'.length := by rw [← hx.length_eq]; exact hi
      have hR := forall₂_get hx i.val hi hi'
      have hsz := avsz_get axs i.val hi
      obtain ⟨a0, e0'⟩ := p
      rw [← hpe] at hR hsz
      have ex := ih e0' (by simp only at hsz; omega) hR.2 _ hvs1
      refine Or.inl ⟨hi, vs2, i2, ⟨hi', ?_⟩, add1_eq_ok hi2, h4⟩
      rw [vs_union_abs hvs2, ex]
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) v0 0#usize r h1
  rw [this, foldl_union_varsOfRec] <;> simp [e0, VarSet_union_empty]

theorem vars_of_rel_n : ∀ (n : Nat) (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr},
    RExpr x x' → ∀ r, cedarc_kernel.classes.vars_of x = ok r → absVS r = varsOf x'
  | 0, _, h, _, _, _, _ => by omega
  | n + 1, x, hn, x', hx, r, h => by
    rw [cedarc_kernel.classes.vars_of.eq_def] at h
    cases x <;> cases x' <;> simp only [RExpr] at hx <;> simp only [esz] at hn <;> dsimp only at h
    case Lit.lit p p' => simpa [varsOf] using vs_empty_abs h
    case Var.var v v' => subst hx; exact vs_of_var_abs v h
    case Ite.ite a b c a' b' c' =>
      simp only [deref_bind] at h
      obtain ⟨va, hva, h1⟩ := bind_eq_ok h
      obtain ⟨vb, hvb, h2⟩ := bind_eq_ok h1
      obtain ⟨vab, hvab, h3⟩ := bind_eq_ok h2
      obtain ⟨vc, hvc, h4⟩ := bind_eq_ok h3
      have ea := vars_of_rel_n n a (by omega) hx.1 _ hva
      have eb := vars_of_rel_n n b (by omega) hx.2.1 _ hvb
      have ec := vars_of_rel_n n c (by omega) hx.2.2 _ hvc
      rw [vs_union_abs h4, vs_union_abs hvab, ea, eb, ec]; rfl
    case And.and a b a' b' =>
      simp only [deref_bind] at h
      obtain ⟨va, hva, h1⟩ := bind_eq_ok h
      obtain ⟨vb, hvb, h2⟩ := bind_eq_ok h1
      have ea := vars_of_rel_n n a (by omega) hx.1 _ hva
      have eb := vars_of_rel_n n b (by omega) hx.2 _ hvb
      rw [vs_union_abs h2, ea, eb]; rfl
    case Or.or a b a' b' =>
      simp only [deref_bind] at h
      obtain ⟨va, hva, h1⟩ := bind_eq_ok h
      obtain ⟨vb, hvb, h2⟩ := bind_eq_ok h1
      have ea := vars_of_rel_n n a (by omega) hx.1 _ hva
      have eb := vars_of_rel_n n b (by omega) hx.2 _ hvb
      rw [vs_union_abs h2, ea, eb]; rfl
    case UnaryApp.unaryApp o a o' a' =>
      simp only [deref_bind] at h
      exact vars_of_rel_n n a (by omega) hx.2 _ h
    case BinaryApp.binaryApp o a b o' a' b' =>
      simp only [deref_bind] at h
      obtain ⟨va, hva, h1⟩ := bind_eq_ok h
      obtain ⟨vb, hvb, h2⟩ := bind_eq_ok h1
      have ea := vars_of_rel_n n a (by omega) hx.2.1 _ hva
      have eb := vars_of_rel_n n b (by omega) hx.2.2 _ hvb
      rw [vs_union_abs h2, ea, eb]; rfl
    case GetAttr.getAttr a s a' s' =>
      simp only [deref_bind] at h
      exact vars_of_rel_n n a (by omega) hx.1 _ h
    case HasAttr.hasAttr a s a' s' =>
      simp only [deref_bind] at h
      exact vars_of_rel_n n a (by omega) hx.1 _ h
    case ExtHasAttr.extHasAttr a s l a' s' l' =>
      simp only [deref_bind] at h
      exact vars_of_rel_n n a (by omega) hx.1 _ h
    case Set.set xs xs' =>
      exact vars_of_list_rel n (vars_of_rel_n n) xs (by omega) hx h
    case Record.record axs axs' =>
      exact vars_of_rec_rel n (vars_of_rel_n n) axs (by omega) hx h
    case Call.call f xs f' xs' =>
      exact vars_of_list_rel n (vars_of_rel_n n) xs (by omega) hx.2 h

/-- `vars_of` is `varsOf`. -/
theorem vars_of_rel {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {r}
    (h : cedarc_kernel.classes.vars_of x = ok r) : absVS r = varsOf x' :=
  vars_of_rel_n (esz x + 1) x (by omega) hx r h

/-! ### `vtree_of` -/

mutual
/-- The tree `vt` is the `varsOf` tree of `x'`: its set is `varsOf x'` and its children are those
    of `x'`, in order (the operands, the elements of a set or call, the values of a record). -/
def RVT : cedarc_kernel.classes.VTree → Expr → Prop
  | vt, .lit p => absVS vt.vs = varsOf (.lit p) ∧ vt.kids.val = []
  | vt, .var v => absVS vt.vs = varsOf (.var v) ∧ vt.kids.val = []
  | vt, .ite a b c => absVS vt.vs = varsOf (.ite a b c) ∧
    ∃ ka kb kc, vt.kids.val = [ka, kb, kc] ∧ RVT ka a ∧ RVT kb b ∧ RVT kc c
  | vt, .and a b => absVS vt.vs = varsOf (.and a b) ∧
    ∃ ka kb, vt.kids.val = [ka, kb] ∧ RVT ka a ∧ RVT kb b
  | vt, .or a b => absVS vt.vs = varsOf (.or a b) ∧
    ∃ ka kb, vt.kids.val = [ka, kb] ∧ RVT ka a ∧ RVT kb b
  | vt, .binaryApp op a b => absVS vt.vs = varsOf (.binaryApp op a b) ∧
    ∃ ka kb, vt.kids.val = [ka, kb] ∧ RVT ka a ∧ RVT kb b
  | vt, .unaryApp op a => absVS vt.vs = varsOf (.unaryApp op a) ∧
    ∃ ka, vt.kids.val = [ka] ∧ RVT ka a
  | vt, .hasAttr a at' => absVS vt.vs = varsOf (.hasAttr a at') ∧
    ∃ ka, vt.kids.val = [ka] ∧ RVT ka a
  | vt, .extHasAttr a at' as' => absVS vt.vs = varsOf (.extHasAttr a at' as') ∧
    ∃ ka, vt.kids.val = [ka] ∧ RVT ka a
  | vt, .getAttr a at' => absVS vt.vs = varsOf (.getAttr a at') ∧
    ∃ ka, vt.kids.val = [ka] ∧ RVT ka a
  | vt, .set xs => absVS vt.vs = varsOf (.set xs) ∧ RVTs vt.kids.val xs
  | vt, .call f xs => absVS vt.vs = varsOf (.call f xs) ∧ RVTs vt.kids.val xs
  | vt, .record axs => absVS vt.vs = varsOf (.record axs) ∧ RVTr vt.kids.val axs

def RVTs : List cedarc_kernel.classes.VTree → List Expr → Prop
  | [], [] => True
  | k :: ks, x :: xs => RVT k x ∧ RVTs ks xs
  | _, _ => False

def RVTr : List cedarc_kernel.classes.VTree → List (Attr × Expr) → Prop
  | [], [] => True
  | k :: ks, (_, x) :: axs => RVT k x ∧ RVTr ks axs
  | _, _ => False
end

theorem RVT_vs {vt : cedarc_kernel.classes.VTree} {x : Expr} (h : RVT vt x) :
    absVS vt.vs = varsOf x := by
  cases x <;> simp only [RVT] at h <;> first | exact h.1 | skip

theorem RVTs_iff : ∀ (ks : List cedarc_kernel.classes.VTree) (xs : List Expr),
    RVTs ks xs ↔ List.Forall₂ RVT ks xs
  | [], [] => by simp [RVTs]
  | [], _ :: _ => by simp [RVTs]
  | _ :: _, [] => by simp [RVTs]
  | k :: ks, x :: xs => by
    rw [RVTs, List.forall₂_cons, RVTs_iff ks xs]

theorem RVTr_iff : ∀ (ks : List cedarc_kernel.classes.VTree) (axs : List (Attr × Expr)),
    RVTr ks axs ↔ List.Forall₂ (fun k (p : Attr × Expr) => RVT k p.2) ks axs
  | [], [] => by simp [RVTr]
  | [], _ :: _ => by simp [RVTr]
  | _ :: _, [] => by simp [RVTr]
  | k :: ks, (a, x) :: axs => by
    rw [RVTr, List.forall₂_cons, RVTr_iff ks axs]

theorem foldl_vs_kids : ∀ (ks : List cedarc_kernel.classes.VTree) (xs : List Expr), RVTs ks xs →
    ∀ s : Cedarc.Merged.VarSet, ks.foldl (fun a k => a.union (absVS k.vs)) s = s.union (varsOfList xs)
  | [], [], _, s => by
    simp only [List.foldl_nil, varsOfList]
    rcases s with ⟨a, b, c, d⟩
    simp [Cedarc.Merged.VarSet.union, Cedarc.Merged.VarSet.empty]
  | k :: ks, x :: xs, h, s => by
    rw [RVTs] at h
    rw [List.foldl_cons, foldl_vs_kids ks xs h.2, varsOfList, VarSet_union_assoc, RVT_vs h.1]
  | [], _ :: _, h, _ => by simp [RVTs] at h
  | _ :: _, [], h, _ => by simp [RVTs] at h

theorem foldl_vs_kids_rec : ∀ (ks : List cedarc_kernel.classes.VTree) (axs : List (Attr × Expr)),
    RVTr ks axs → ∀ s : Cedarc.Merged.VarSet,
      ks.foldl (fun a k => a.union (absVS k.vs)) s = s.union (varsOfRec axs)
  | [], [], _, s => by
    simp only [List.foldl_nil, varsOfRec]
    rcases s with ⟨a, b, c, d⟩
    simp [Cedarc.Merged.VarSet.union, Cedarc.Merged.VarSet.empty]
  | k :: ks, (a, x) :: axs, h, s => by
    rw [RVTr] at h
    rw [List.foldl_cons, foldl_vs_kids_rec ks axs h.2, varsOfRec, VarSet_union_assoc, RVT_vs h.1]
  | [], _ :: _, h, _ => by simp [RVTr] at h
  | _ :: _, [], h, _ => by simp [RVTr] at h

theorem vs_of_kids_abs (kids : alloc.vec.Vec cedarc_kernel.classes.VTree) {r}
    (h : cedarc_kernel.classes.vs_of_kids kids = ok r) :
    absVS r = kids.val.foldl (fun a k => a.union (absVS k.vs)) Cedarc.Merged.VarSet.empty := by
  unfold cedarc_kernel.classes.vs_of_kids at h
  obtain ⟨v0, hv0, h1⟩ := bind_eq_ok h
  have e0 := vs_empty_abs hv0
  have := fold_loop_abs kids.val.length kids.val rfl absVS
    (fun a k => a.union (absVS k.vs)) (cedarc_kernel.classes.vs_of_kids_loop kids) (by
    intro s i r h
    rw [cedarc_kernel.classes.vs_of_kids_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨vs1, hvs1, h2⟩ := bind_eq_ok h1
      obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
      obtain ⟨_, rfl⟩ := index_eq_ok hv
      refine Or.inl ⟨hi, vs1, i2, ⟨hi, ?_⟩, add1_eq_ok hi2, h3⟩
      rw [vs_union_abs hvs1]
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) v0 0#usize r h1
  rw [this, e0]; rfl

theorem vt_node_spec (kids : alloc.vec.Vec cedarc_kernel.classes.VTree) {vt}
    (h : cedarc_kernel.classes.vt_node kids = ok vt) :
    vt.kids = kids ∧
    absVS vt.vs = kids.val.foldl (fun a k => a.union (absVS k.vs)) Cedarc.Merged.VarSet.empty := by
  unfold cedarc_kernel.classes.vt_node at h
  obtain ⟨vs, hvs, h1⟩ := bind_eq_ok h
  simp only [Result.ok.injEq] at h1; subst h1
  exact ⟨rfl, vs_of_kids_abs kids hvs⟩

theorem vt_leaf_spec (vs : cedarc_kernel.classes.VarSet) {vt}
    (h : cedarc_kernel.classes.vt_leaf vs = ok vt) : vt.vs = vs ∧ vt.kids.val = [] := by
  unfold cedarc_kernel.classes.vt_leaf at h
  simp only [Result.ok.injEq] at h; subst h
  exact ⟨rfl, rfl⟩

theorem vt_one_spec (a : cedarc_kernel.classes.VTree) {vt}
    (h : cedarc_kernel.classes.vt_one a = ok vt) :
    vt.kids.val = [a] ∧ absVS vt.vs = absVS a.vs := by
  unfold cedarc_kernel.classes.vt_one at h
  obtain ⟨k1, hk1, h1⟩ := bind_eq_ok h
  have e1 := push_eq_ok hk1
  obtain ⟨hk, hv⟩ := vt_node_spec _ h1
  simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
    List.nil_append] at e1
  rw [hk, e1]
  refine ⟨rfl, ?_⟩
  rw [hv, e1]; simp [VarSet_union_empty]

theorem vt_two_spec (a b : cedarc_kernel.classes.VTree) {vt}
    (h : cedarc_kernel.classes.vt_two a b = ok vt) :
    vt.kids.val = [a, b] ∧ absVS vt.vs = (absVS a.vs).union (absVS b.vs) := by
  unfold cedarc_kernel.classes.vt_two at h
  obtain ⟨k1, hk1, h1⟩ := bind_eq_ok h
  obtain ⟨k2, hk2, h2⟩ := bind_eq_ok h1
  have e1 := push_eq_ok hk1
  have e2 := push_eq_ok hk2
  obtain ⟨hk, hv⟩ := vt_node_spec _ h2
  simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
    List.nil_append] at e1
  rw [hk, e2, e1]
  refine ⟨rfl, ?_⟩
  rw [hv, e2, e1]; simp [VarSet_union_empty]

theorem vt_three_spec (a b c : cedarc_kernel.classes.VTree) {vt}
    (h : cedarc_kernel.classes.vt_three a b c = ok vt) :
    vt.kids.val = [a, b, c] ∧
      absVS vt.vs = ((absVS a.vs).union (absVS b.vs)).union (absVS c.vs) := by
  unfold cedarc_kernel.classes.vt_three at h
  obtain ⟨k1, hk1, h1⟩ := bind_eq_ok h
  obtain ⟨k2, hk2, h2⟩ := bind_eq_ok h1
  obtain ⟨k3, hk3, h3⟩ := bind_eq_ok h2
  have e1 := push_eq_ok hk1
  have e2 := push_eq_ok hk2
  have e3 := push_eq_ok hk3
  obtain ⟨hk, hv⟩ := vt_node_spec _ h3
  simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
    List.nil_append] at e1
  rw [hk, e3, e2, e1]
  refine ⟨rfl, ?_⟩
  rw [hv, e3, e2, e1]; simp [VarSet_union_empty]

theorem vtrees_of_rel_n (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' →
      ∀ vt, cedarc_kernel.classes.vtree_of x = ok vt → RVT vt x')
    (xs : alloc.vec.Vec cedarc_kernel.types.Expr) (hn : evsz xs < n) {xs' : List Expr}
    (hx : RExprs xs.val xs') {r} (h : cedarc_kernel.classes.vtrees_of xs = ok r) :
    List.Forall₂ RVT r.val xs' := by
  rw [RExprs_iff] at hx
  unfold cedarc_kernel.classes.vtrees_of at h
  simp only [alloc.vec.Vec.with_capacity] at h
  refine rel_loop xs xs' hx.length_eq RVT (cedarc_kernel.classes.vtrees_of_loop xs) ?_ r h
  intro out i r h
  rw [cedarc_kernel.classes.vtrees_of_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨e, he, h1⟩ := bind_eq_ok h
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
    obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    obtain ⟨_, rfl⟩ := index_eq_ok he
    have hi' : i.val < xs'.length := by rw [← hx.length_eq]; exact hi
    exact Or.inl ⟨hi, v, out1, i2, ih _ (by have := evsz_get xs i.val hi; omega)
      (forall₂_get hx i.val hi hi') _ hv, push_eq_ok ho, add1_eq_ok hi2, h4⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem vtrees_of_rec_rel_n (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' →
      ∀ vt, cedarc_kernel.classes.vtree_of x = ok vt → RVT vt x')
    (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr)) (hn : avsz axs < n)
    {axs' : List (Attr × Expr)} (hx : RAttrExprs axs.val axs') {r}
    (h : cedarc_kernel.classes.vtrees_of_rec axs = ok r) :
    List.Forall₂ (fun k (p : Attr × Expr) => RVT k p.2) r.val axs' := by
  rw [RAttrExprs_iff] at hx
  unfold cedarc_kernel.classes.vtrees_of_rec at h
  simp only [alloc.vec.Vec.with_capacity] at h
  refine rel_loop axs axs' hx.length_eq (fun k (p : Attr × Expr) => RVT k p.2)
    (cedarc_kernel.classes.vtrees_of_rec_loop axs) ?_ r h
  intro out i r h
  rw [cedarc_kernel.classes.vtrees_of_rec_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨p, hp, h1⟩ := bind_eq_ok h
    obtain ⟨_, hpe⟩ := index_eq_ok hp
    obtain ⟨a0, e0⟩ := p
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
    obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
    have hi' : i.val < axs'.length := by rw [← hx.length_eq]; exact hi
    have hR := forall₂_get hx i.val hi hi'
    have hsz := avsz_get axs i.val hi
    rw [← hpe] at hR hsz
    exact Or.inl ⟨hi, v, out1, i2, ih e0 (by simp only at hsz; omega) hR.2 _ hv, push_eq_ok ho,
      add1_eq_ok hi2, h4⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem vtree_of_rel_n : ∀ (n : Nat) (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr},
    RExpr x x' → ∀ vt, cedarc_kernel.classes.vtree_of x = ok vt → RVT vt x'
  | 0, _, h, _, _, _, _ => by omega
  | n + 1, x, hn, x', hx, vt, h => by
    rw [cedarc_kernel.classes.vtree_of.eq_def] at h
    cases x <;> cases x' <;> simp only [RExpr] at hx <;> simp only [esz] at hn <;> dsimp only at h
    case Lit.lit p p' =>
      obtain ⟨vs, hvs, h1⟩ := bind_eq_ok h
      obtain ⟨h2, h3⟩ := vt_leaf_spec _ h1
      simp only [RVT]
      exact ⟨by rw [h2, vs_empty_abs hvs]; rfl, h3⟩
    case Var.var v v' =>
      subst hx
      obtain ⟨vs, hvs, h1⟩ := bind_eq_ok h
      obtain ⟨h2, h3⟩ := vt_leaf_spec _ h1
      simp only [RVT]
      exact ⟨by rw [h2, vs_of_var_abs _ hvs], h3⟩
    case Ite.ite a b c a' b' c' =>
      simp only [deref_bind] at h
      obtain ⟨va, hva, h1⟩ := bind_eq_ok h
      obtain ⟨vb, hvb, h2⟩ := bind_eq_ok h1
      obtain ⟨vc, hvc, h3⟩ := bind_eq_ok h2
      obtain ⟨hk, hv⟩ := vt_three_spec _ _ _ h3
      have ea := vtree_of_rel_n n a (by omega) hx.1 _ hva
      have eb := vtree_of_rel_n n b (by omega) hx.2.1 _ hvb
      have ec := vtree_of_rel_n n c (by omega) hx.2.2 _ hvc
      simp only [RVT]
      exact ⟨by rw [hv, RVT_vs ea, RVT_vs eb, RVT_vs ec]; rfl, _, _, _, hk, ea, eb, ec⟩
    case And.and a b a' b' =>
      simp only [deref_bind] at h
      obtain ⟨va, hva, h1⟩ := bind_eq_ok h
      obtain ⟨vb, hvb, h2⟩ := bind_eq_ok h1
      obtain ⟨hk, hv⟩ := vt_two_spec _ _ h2
      have ea := vtree_of_rel_n n a (by omega) hx.1 _ hva
      have eb := vtree_of_rel_n n b (by omega) hx.2 _ hvb
      simp only [RVT]
      exact ⟨by rw [hv, RVT_vs ea, RVT_vs eb]; rfl, _, _, hk, ea, eb⟩
    case Or.or a b a' b' =>
      simp only [deref_bind] at h
      obtain ⟨va, hva, h1⟩ := bind_eq_ok h
      obtain ⟨vb, hvb, h2⟩ := bind_eq_ok h1
      obtain ⟨hk, hv⟩ := vt_two_spec _ _ h2
      have ea := vtree_of_rel_n n a (by omega) hx.1 _ hva
      have eb := vtree_of_rel_n n b (by omega) hx.2 _ hvb
      simp only [RVT]
      exact ⟨by rw [hv, RVT_vs ea, RVT_vs eb]; rfl, _, _, hk, ea, eb⟩
    case BinaryApp.binaryApp o a b o' a' b' =>
      simp only [deref_bind] at h
      obtain ⟨va, hva, h1⟩ := bind_eq_ok h
      obtain ⟨vb, hvb, h2⟩ := bind_eq_ok h1
      obtain ⟨hk, hv⟩ := vt_two_spec _ _ h2
      have ea := vtree_of_rel_n n a (by omega) hx.2.1 _ hva
      have eb := vtree_of_rel_n n b (by omega) hx.2.2 _ hvb
      simp only [RVT]
      exact ⟨by rw [hv, RVT_vs ea, RVT_vs eb]; rfl, _, _, hk, ea, eb⟩
    case UnaryApp.unaryApp o a o' a' =>
      simp only [deref_bind] at h
      obtain ⟨va, hva, h1⟩ := bind_eq_ok h
      obtain ⟨hk, hv⟩ := vt_one_spec _ h1
      have ea := vtree_of_rel_n n a (by omega) hx.2 _ hva
      simp only [RVT]
      exact ⟨by rw [hv, RVT_vs ea]; rfl, _, hk, ea⟩
    case GetAttr.getAttr a s a' s' =>
      simp only [deref_bind] at h
      obtain ⟨va, hva, h1⟩ := bind_eq_ok h
      obtain ⟨hk, hv⟩ := vt_one_spec _ h1
      have ea := vtree_of_rel_n n a (by omega) hx.1 _ hva
      simp only [RVT]
      exact ⟨by rw [hv, RVT_vs ea]; rfl, _, hk, ea⟩
    case HasAttr.hasAttr a s a' s' =>
      simp only [deref_bind] at h
      obtain ⟨va, hva, h1⟩ := bind_eq_ok h
      obtain ⟨hk, hv⟩ := vt_one_spec _ h1
      have ea := vtree_of_rel_n n a (by omega) hx.1 _ hva
      simp only [RVT]
      exact ⟨by rw [hv, RVT_vs ea]; rfl, _, hk, ea⟩
    case ExtHasAttr.extHasAttr a s l a' s' l' =>
      simp only [deref_bind] at h
      obtain ⟨va, hva, h1⟩ := bind_eq_ok h
      obtain ⟨hk, hv⟩ := vt_one_spec _ h1
      have ea := vtree_of_rel_n n a (by omega) hx.1 _ hva
      simp only [RVT]
      exact ⟨by rw [hv, RVT_vs ea]; rfl, _, hk, ea⟩
    case Set.set xs xs' =>
      obtain ⟨ks, hks, h1⟩ := bind_eq_ok h
      obtain ⟨hk, hv⟩ := vt_node_spec _ h1
      have ek := vtrees_of_rel_n n (vtree_of_rel_n n) xs (by omega) hx hks
      have ek' := (RVTs_iff _ _).2 ek
      simp only [RVT]
      rw [hk]
      refine ⟨?_, ek'⟩
      rw [hv, foldl_vs_kids _ _ ek']; simp [VarSet_union_empty, varsOf]
    case Record.record axs axs' =>
      obtain ⟨ks, hks, h1⟩ := bind_eq_ok h
      obtain ⟨hk, hv⟩ := vt_node_spec _ h1
      have ek := vtrees_of_rec_rel_n n (vtree_of_rel_n n) axs (by omega) hx hks
      have ek' := (RVTr_iff _ _).2 ek
      simp only [RVT]
      rw [hk]
      refine ⟨?_, ek'⟩
      rw [hv, foldl_vs_kids_rec _ _ ek']; simp [VarSet_union_empty, varsOf]
    case Call.call f xs f' xs' =>
      obtain ⟨ks, hks, h1⟩ := bind_eq_ok h
      obtain ⟨hk, hv⟩ := vt_node_spec _ h1
      have ek := vtrees_of_rel_n n (vtree_of_rel_n n) xs (by omega) hx.2 hks
      have ek' := (RVTs_iff _ _).2 ek
      simp only [RVT]
      rw [hk]
      refine ⟨?_, ek'⟩
      rw [hv, foldl_vs_kids _ _ ek']; simp [VarSet_union_empty, varsOf]

/-- `vtree_of` builds the tree of `varsOf`. -/
theorem vtree_of_rel {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {vt}
    (h : cedarc_kernel.classes.vtree_of x = ok vt) : RVT vt x' :=
  vtree_of_rel_n (esz x + 1) x (by omega) hx vt h

/-! ### The numbers of the fields of the request types, and `canon_of_envs` -/


/-- The field `w` of a request type, as one type. -/
inductive FK where
  | name (n : Name)
  | uid (u : EntityUID)
  | ctx (m : Cedar.Data.Map Attr QualifiedType)
deriving DecidableEq

/-- Field `w` of the request type of `e`: 0 principal, 1 action, 2 resource, otherwise context. -/
def fk (w : Nat) (e : TypeEnv) : FK :=
  if w = 0 then .name e.reqty.principal
  else if w = 1 then .uid e.reqty.action
  else if w = 2 then .name e.reqty.resource
  else .ctx e.reqty.context

theorem fields_eq_dec_rel {x y : alloc.vec.Vec cedarc_kernel.types.Field} {m m' : RecordType}
    (hx : RFields x.val m.toList) (hy : RFields y.val m'.toList) {b : Bool}
    (h : cedarc_kernel.eq.fields_eq x y = ok b) : b = decide (m = m') := by
  have h' : cedarc_kernel.eq.cty_eq (.Record x) (.Record y) = ok b := by
    rw [cedarc_kernel.eq.cty_eq.eq_def]; dsimp only; simp only [deref_bind]; exact h
  have := cty_eq_rel' (a' := .record m) (b' := .record m')
    (show RTy (.Record x) (.record m) from hx) (show RTy (.Record y) (.record m') from hy) h'
  rw [this, decide_eq_decide, record_eq_iff]
  cases m; cases m'; simp [Map.toList]

theorem field_eq_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {E : List TypeEnv}
    (he : List.Forall₂ REnv envs.val E) {which i r : Usize} (hw : which.val < 4)
    (hi : i.val < envs.val.length) (hr : r.val < envs.val.length) {b}
    (h : cedarc_kernel.classes.field_eq envs which i r = ok b) :
    b = decide (fk which.val (E.getD i.val default) = fk which.val (E.getD r.val default)) := by
  have hiE : i.val < E.length := by rw [← he.length_eq]; exact hi
  have hrE : r.val < E.length := by rw [← he.length_eq]; exact hr
  have ei := forall₂_get he i.val hi hiE
  have er := forall₂_get he r.val hr hrE
  rw [List.getD_eq_getElem _ _ hiE, List.getD_eq_getElem _ _ hrE]
  unfold cedarc_kernel.classes.field_eq at h
  simp only [deref_bind] at h
  split at h
  · rename_i h0
    have hw0 : which.val = 0 := by have := congrArg UScalar.val h0; simpa using this
    obtain ⟨e, he1, h1⟩ := bind_eq_ok h
    obtain ⟨e1, he2, h2⟩ := bind_eq_ok h1
    obtain ⟨_, rfl⟩ := index_eq_ok he1
    obtain ⟨_, rfl⟩ := index_eq_ok he2
    rw [name_eq_rel ei.2.2.1 er.2.2.1 h2, hw0]
    simp [fk]
  · rename_i h0
    split at h
    · rename_i h1'
      have hw0 : which.val = 1 := by have := congrArg UScalar.val h1'; simpa using this
      obtain ⟨e, he1, h1⟩ := bind_eq_ok h
      obtain ⟨e1, he2, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok he1
      obtain ⟨_, rfl⟩ := index_eq_ok he2
      rw [uid_eq_rel ei.2.2.2.1 er.2.2.2.1 h2, hw0]
      simp [fk]
    · rename_i h1'
      split at h
      · rename_i h2'
        have hw0 : which.val = 2 := by have := congrArg UScalar.val h2'; simpa using this
        obtain ⟨e, he1, h1⟩ := bind_eq_ok h
        obtain ⟨e1, he2, h2⟩ := bind_eq_ok h1
        obtain ⟨_, rfl⟩ := index_eq_ok he1
        obtain ⟨_, rfl⟩ := index_eq_ok he2
        rw [name_eq_rel ei.2.2.2.2.1 er.2.2.2.2.1 h2, hw0]
        simp [fk]
      · rename_i h2'
        have hw0 : which.val = 3 := by
          have a0 : which.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
          have a1 : which.val ≠ 1 := fun e => h1' (UScalar.eq_of_val_eq (by simpa using e))
          have a2 : which.val ≠ 2 := fun e => h2' (UScalar.eq_of_val_eq (by simpa using e))
          omega
        obtain ⟨e, he1, h1⟩ := bind_eq_ok h
        obtain ⟨e1, he2, h2⟩ := bind_eq_ok h1
        obtain ⟨_, rfl⟩ := index_eq_ok he1
        obtain ⟨_, rfl⟩ := index_eq_ok he2
        rw [fields_eq_dec_rel ei.2.2.2.2.2 er.2.2.2.2.2 h2, hw0]
        simp [fk]

theorem getD_mem' {α : Type} (l : List α) (k : Nat) (d : α) (hk : k < l.length) : l.getD k d ∈ l := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

theorem vec_len_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v).val = v.val.length := by
  simp [alloc.vec.Vec.len]

/-- Environment `k < i` has number `I[k]`, whose representative `R[I[k]]` has an equal field; the
    representatives are earlier environments with distinct fields. -/
def InvF (w : Nat) (E : List TypeEnv) (i : Nat) (I R : List Nat) : Prop :=
  I.length = i ∧ (∀ r ∈ R, r < i) ∧
  (∀ k, k < i → I.getD k 0 < R.length ∧
    fk w (E.getD (R.getD (I.getD k 0) 0) default) = fk w (E.getD k default)) ∧
  (∀ j j', j < R.length → j' < R.length →
    fk w (E.getD (R.getD j 0) default) = fk w (E.getD (R.getD j' 0) default) → j = j')

theorem intern_loop_spec {envs : alloc.vec.Vec cedarc_kernel.types.Env} {E : List TypeEnv}
    (he : List.Forall₂ REnv envs.val E) {which i : Usize} (hw : which.val < 4)
    (hi : i.val < envs.val.length) {R : List Nat} (hR : ∀ r ∈ R, r < i.val)
    {reps : alloc.vec.Vec Usize} (hreps : reps.val.map (·.val) = R) :
    ∀ (m : Nat) (j : Usize) r, R.length - j.val = m →
      cedarc_kernel.classes.intern_loop envs which i reps j = ok r →
      (∃ q, j.val ≤ q ∧ q < R.length ∧
        fk which.val (E.getD (R.getD q 0) default) = fk which.val (E.getD i.val default) ∧
        r.1.val = q ∧ r.2 = reps) ∨
      ((∀ q, j.val ≤ q → q < R.length →
        fk which.val (E.getD (R.getD q 0) default) ≠ fk which.val (E.getD i.val default)) ∧
        r.1.val = R.length ∧ r.2.val.map (·.val) = R ++ [i.val]) := by
  have hlen : reps.val.length = R.length := by rw [← hreps]; simp
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro j r hm h
  rw [cedarc_kernel.classes.intern_loop.eq_1] at h
  split at h
  · rename_i hj; rw [usize_lt_len] at hj
    obtain ⟨rr, hrr, h1⟩ := bind_eq_ok h
    obtain ⟨hjl, hrr'⟩ := index_eq_ok hrr
    have hRj : R.getD j.val 0 = rr.val := by
      rw [← hreps, List.getD_eq_getElem _ _ (by simpa using hj)]; simp [hrr']
    have hrlt : rr.val < i.val := hR _ (by rw [← hRj]; exact getD_mem' _ _ _ (by omega))
    have hrv : rr.val < envs.val.length := by omega
    dsimp only at h1
    split at h1
    · rename_i hrl
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      have eb := field_eq_rel he hw hi hrv hb
      split at h2
      · rename_i hbt
        subst hbt
        simp only [Result.ok.injEq] at h2; subst h2
        refine Or.inl ⟨j.val, Nat.le_refl _, by omega, ?_, rfl, rfl⟩
        rw [hRj]; exact (of_decide_eq_true eb.symm).symm
      · rename_i hbf
        have hbf' : b = false := by simpa using hbf
        subst hbf'
        obtain ⟨j1, hj1, h3⟩ := bind_eq_ok h2
        have hj1v := add1_eq_ok hj1
        rcases ihm (R.length - j1.val) (by omega) j1 r rfl h3 with ⟨q, hq1, hq2, hq3, hq4, hq5⟩ | ⟨hq1, hq2, hq3⟩
        · exact Or.inl ⟨q, by omega, hq2, hq3, hq4, hq5⟩
        · refine Or.inr ⟨fun q hq1' hq2' => ?_, hq2, hq3⟩
          rcases Nat.eq_or_lt_of_le hq1' with e | e
          · subst e; rw [hRj]; exact fun e' => of_decide_eq_false eb.symm e'.symm
          · exact hq1 q (by omega) hq2'
    · rename_i hrl
      exfalso; rw [usize_lt_len] at hrl; omega
  · rename_i hj; rw [usize_lt_len] at hj
    obtain ⟨reps1, hp, h1⟩ := bind_eq_ok h
    obtain ⟨j1, hj1, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have e1 := push_eq_ok hp
    have e2 := usize_sub_ok hj1
    rw [vec_len_val, e1] at e2
    simp only [List.length_append, List.length_singleton] at e2
    refine Or.inr ⟨fun q hq1 hq2 => by omega, by simp at e2 ⊢; omega, by rw [e1]; simp [hreps]⟩

theorem getD_snoc {α : Type} (l : List α) (a d : α) : (l ++ [a]).getD l.length d = a := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)]; simp

theorem intern_spec {envs : alloc.vec.Vec cedarc_kernel.types.Env} {E : List TypeEnv}
    (he : List.Forall₂ REnv envs.val E) {which i : Usize} (hw : which.val < 4)
    (hi : i.val < envs.val.length) {I R : List Nat} (hinv : InvF which.val E i.val I R)
    {reps : alloc.vec.Vec Usize} (hreps : reps.val.map (·.val) = R) {r}
    (h : cedarc_kernel.classes.intern envs which i reps = ok r) :
    InvF which.val E (i.val + 1) (I ++ [r.1.val]) (r.2.val.map (·.val)) := by
  obtain ⟨hI, hR, hk, hd⟩ := hinv
  unfold cedarc_kernel.classes.intern at h
  rcases intern_loop_spec he hw hi hR hreps _ 0#usize r rfl h with
    ⟨q, _, hq2, hq3, hq4, hq5⟩ | ⟨hq1, hq2, hq3⟩
  · rw [hq5, hreps]
    refine ⟨by simp [hI], fun r' hr' => by have := hR r' hr'; omega, fun k hk' => ?_, hd⟩
    rw [hq4]
    by_cases hki : k < i.val
    · rw [List.getD_append _ _ _ _ (by omega)]; exact hk k hki
    · have hke : k = i.val := by omega
      have e1 : (I ++ [q]).getD i.val 0 = q := by have := getD_snoc I q 0; rwa [hI] at this
      rw [hke, e1]
      exact ⟨hq2, hq3⟩
  · rw [hq3, hq2]
    have hlen : (R ++ [i.val]).length = R.length + 1 := by simp
    refine ⟨by simp [hI], fun r' hr' => ?_, fun k hk' => ?_, fun j j' hj hj' hjj => ?_⟩
    · rcases List.mem_append.1 hr' with h1 | h1
      · have := hR r' h1; omega
      · simp at h1; omega
    · by_cases hki : k < i.val
      · rw [List.getD_append _ _ _ _ (by omega)]
        obtain ⟨h1, h2⟩ := hk k hki
        rw [List.getD_append _ _ _ _ h1]
        exact ⟨by omega, h2⟩
      · have hke : k = i.val := by omega
        have e1 : (I ++ [R.length]).getD i.val 0 = R.length := by
          have := getD_snoc I R.length 0; rwa [hI] at this
        rw [hke, e1, getD_snoc]
        exact ⟨by omega, rfl⟩
    · rw [hlen] at hj hj'
      by_cases c1 : j < R.length <;> by_cases c2 : j' < R.length
      · rw [List.getD_append _ _ _ _ c1, List.getD_append _ _ _ _ c2] at hjj
        exact hd j j' c1 c2 hjj
      · have e2 : j' = R.length := by omega
        subst e2
        rw [List.getD_append _ _ _ _ c1, getD_snoc] at hjj
        exact absurd hjj (hq1 j (Nat.zero_le _) c1)
      · have e2 : j = R.length := by omega
        subst e2
        rw [List.getD_append _ _ _ _ c2, getD_snoc] at hjj
        exact absurd hjj.symm (hq1 j' (Nat.zero_le _) c2)
      · omega

/-- The numbers `ids` of field `w`: equal numbers exactly for equal fields. -/
def REqIds (w : Nat) (E : List TypeEnv) (ids : alloc.vec.Vec Usize) : Prop :=
  ids.val.length = E.length ∧ ∀ k k', k < E.length → k' < E.length →
    ((ids.val.map (·.val)).getD k 0 = (ids.val.map (·.val)).getD k' 0 ↔
      fk w (E.getD k default) = fk w (E.getD k' default))

theorem invF_iff {w : Nat} {E : List TypeEnv} {I R : List Nat} (h : InvF w E E.length I R) :
    ∀ k k', k < E.length → k' < E.length →
      (I.getD k 0 = I.getD k' 0 ↔ fk w (E.getD k default) = fk w (E.getD k' default)) := by
  obtain ⟨_, _, hk, hd⟩ := h
  intro k k' hk1 hk2
  obtain ⟨a1, a2⟩ := hk k hk1
  obtain ⟨b1, b2⟩ := hk k' hk2
  constructor
  · intro e; rw [← a2, ← b2, e]
  · intro e
    exact hd _ _ a1 b1 (by rw [a2, b2]; exact e)

theorem env_ids_loop_spec {envs : alloc.vec.Vec cedarc_kernel.types.Env} {E : List TypeEnv}
    (he : List.Forall₂ REnv envs.val E) :
    ∀ (m : Nat) (i : Usize) (v v1 v2 v3 rp ra rr rc : alloc.vec.Vec Usize) r,
      envs.val.length - i.val = m → i.val ≤ envs.val.length →
      (∃ I0 I1 I2 I3 R0 R1 R2 R3 : List Nat,
        v.val.map (·.val) = I0 ∧ v1.val.map (·.val) = I1 ∧ v2.val.map (·.val) = I2 ∧
        v3.val.map (·.val) = I3 ∧ rp.val.map (·.val) = R0 ∧ ra.val.map (·.val) = R1 ∧
        rr.val.map (·.val) = R2 ∧ rc.val.map (·.val) = R3 ∧
        InvF 0 E i.val I0 R0 ∧ InvF 1 E i.val I1 R1 ∧ InvF 2 E i.val I2 R2 ∧ InvF 3 E i.val I3 R3) →
      cedarc_kernel.classes.env_ids_loop envs v v1 v2 v3 rp ra rr rc i = ok r →
      ∃ I0 I1 I2 I3 R0 R1 R2 R3 : List Nat,
        r.1.val.map (·.val) = I0 ∧ r.2.1.val.map (·.val) = I1 ∧ r.2.2.1.val.map (·.val) = I2 ∧
        r.2.2.2.val.map (·.val) = I3 ∧
        InvF 0 E E.length I0 R0 ∧ InvF 1 E E.length I1 R1 ∧ InvF 2 E E.length I2 R2 ∧
        InvF 3 E E.length I3 R3 := by
  have hn := he.length_eq
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro i v v1 v2 v3 rp ra rr rc r hm hile hinv h
  obtain ⟨I0, I1, I2, I3, R0, R1, R2, R3, e0, e1, e2, e3, f0, f1, f2, f3, g0, g1, g2, g3⟩ := hinv
  rw [cedarc_kernel.classes.env_ids_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨p, rp1⟩, hp, h1⟩ := bind_eq_ok h
    obtain ⟨⟨a, ra1⟩, ha, h2⟩ := bind_eq_ok h1
    obtain ⟨⟨r0, rr1⟩, hr0, h3⟩ := bind_eq_ok h2
    obtain ⟨⟨c, rc1⟩, hc, h4⟩ := bind_eq_ok h3
    obtain ⟨v4, hv4, h5⟩ := bind_eq_ok h4
    obtain ⟨v5, hv5, h6⟩ := bind_eq_ok h5
    obtain ⟨v6, hv6, h7⟩ := bind_eq_ok h6
    obtain ⟨v7, hv7, h8⟩ := bind_eq_ok h7
    obtain ⟨i2, hi2, h9⟩ := bind_eq_ok h8
    have s0 := intern_spec he (which := 0#usize) (by simp) hi g0 f0 hp
    have s1 := intern_spec he (which := 1#usize) (by simp) hi g1 f1 ha
    have s2 := intern_spec he (which := 2#usize) (by simp) hi g2 f2 hr0
    have s3 := intern_spec he (which := 3#usize) (by simp) hi g3 f3 hc
    have hi2v := add1_eq_ok hi2
    refine ihm (envs.val.length - i2.val) (by omega) i2 v4 v5 v6 v7 rp1 ra1 rr1 rc1 r rfl (by omega)
      ⟨I0 ++ [p.val], I1 ++ [a.val], I2 ++ [r0.val], I3 ++ [c.val], _, _, _, _, ?_, ?_, ?_, ?_,
        rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ h9
    · rw [push_eq_ok hv4, List.map_append, e0]; rfl
    · rw [push_eq_ok hv5, List.map_append, e1]; rfl
    · rw [push_eq_ok hv6, List.map_append, e2]; rfl
    · rw [push_eq_ok hv7, List.map_append, e3]; rfl
    · rw [hi2v]; exact s0
    · rw [hi2v]; exact s1
    · rw [hi2v]; exact s2
    · rw [hi2v]; exact s3
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h; subst h
    have hie : i.val = E.length := by omega
    rw [hie] at g0 g1 g2 g3
    exact ⟨I0, I1, I2, I3, R0, R1, R2, R3, e0, e1, e2, e3, g0, g1, g2, g3⟩

theorem env_ids_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {E : List TypeEnv}
    (he : List.Forall₂ REnv envs.val E) {ids : cedarc_kernel.classes.EnvIds}
    (h : cedarc_kernel.classes.env_ids envs = ok ids) :
    REqIds 0 E ids.principal ∧ REqIds 1 E ids.action ∧ REqIds 2 E ids.resource ∧
      REqIds 3 E ids.context := by
  unfold cedarc_kernel.classes.env_ids at h
  obtain ⟨⟨v4, v5, v6, v7⟩, hl, h1⟩ := bind_eq_ok h
  change ok ({ principal := v4, action := v5, resource := v6, context := v7 } : cedarc_kernel.classes.EnvIds) = ok ids at h1
  simp only [Result.ok.injEq] at h1; subst h1
  have hn := he.length_eq
  obtain ⟨I0, I1, I2, I3, R0, R1, R2, R3, e0, e1, e2, e3, g0, g1, g2, g3⟩ :=
    env_ids_loop_spec he _ 0#usize _ _ _ _ _ _ _ _ _ rfl (by simp) ⟨[], [], [], [], [], [], [], [],
      by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new], by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new],
      by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new], by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new],
      by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new],
      by simp [alloc.vec.Vec.new],
      ⟨rfl, by simp, by simp, by simp⟩, ⟨rfl, by simp, by simp, by simp⟩,
      ⟨rfl, by simp, by simp, by simp⟩, ⟨rfl, by simp, by simp, by simp⟩⟩ hl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := g0.1; simp [← e0] at this; exact this
  · rw [e0]; exact invF_iff g0
  · have := g1.1; simp [← e1] at this; exact this
  · rw [e1]; exact invF_iff g1
  · have := g2.1; simp [← e2] at this; exact this
  · rw [e2]; exact invF_iff g2
  · have := g3.1; simp [← e3] at this; exact this
  · rw [e3]; exact invF_iff g3

/-! ### The row of `canonTab` -/

theorem get0_val {v : alloc.vec.Vec Usize} {i x : Usize}
    (h : cedarc_kernel.classes.get0 v i = ok x) : x.val = (v.val.map (·.val)).getD i.val 0 := by
  unfold cedarc_kernel.classes.get0 at h
  dsimp only at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨_, rfl⟩ := index_eq_ok h
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h; subst h
    rw [List.getD_eq_default _ _ (by simpa using hi)]; rfl

/-- The environments agree on the fields of `vs`. -/
def PAk (vs : Cedarc.Merged.VarSet) (a b : TypeEnv) : Prop :=
  (vs.principal = true → fk 0 a = fk 0 b) ∧ (vs.action = true → fk 1 a = fk 1 b) ∧
  (vs.resource = true → fk 2 a = fk 2 b) ∧ (vs.context = true → fk 3 a = fk 3 b)

theorem PAk.refl (vs : Cedarc.Merged.VarSet) (a : TypeEnv) : PAk vs a a :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem PAk.symm {vs : Cedarc.Merged.VarSet} {a b : TypeEnv} (h : PAk vs a b) : PAk vs b a :=
  ⟨fun hv => (h.1 hv).symm, fun hv => (h.2.1 hv).symm, fun hv => (h.2.2.1 hv).symm,
    fun hv => (h.2.2.2 hv).symm⟩

theorem PAk.trans {vs : Cedarc.Merged.VarSet} {a b c : TypeEnv} (h : PAk vs a b) (h' : PAk vs b c) :
    PAk vs a c :=
  ⟨fun hv => (h.1 hv).trans (h'.1 hv), fun hv => (h.2.1 hv).trans (h'.2.1 hv),
    fun hv => (h.2.2.1 hv).trans (h'.2.2.1 hv), fun hv => (h.2.2.2 hv).trans (h'.2.2.2 hv)⟩

theorem projAgree_iff_fk (vs : Cedarc.Merged.VarSet) (a b : TypeEnv) :
    projAgree vs a b = true ↔ PAk vs a b := by
  rcases vs with ⟨p, ac, r, c⟩
  cases p <;> cases ac <;> cases r <;> cases c <;> simp [projAgree, PAk, fk]

theorem ids_agree_one_val {ids : alloc.vec.Vec Usize} {on : Bool} {i j : Usize} {b : Bool}
    (h : cedarc_kernel.classes.ids_agree_one ids on i j = ok b) :
    b = true ↔ (on = true → (ids.val.map (·.val)).getD i.val 0 = (ids.val.map (·.val)).getD j.val 0) := by
  unfold cedarc_kernel.classes.ids_agree_one at h
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h; subst h; simp
  · simp only [↓reduceIte] at h
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    have vx := get0_val hx
    have vy := get0_val hy
    simp only [decide_eq_true_eq, forall_const]
    constructor
    · intro e; rw [← vx, ← vy, e]
    · intro e; apply UScalar.eq_of_val_eq; rw [vx, vy]; exact e

theorem ids_agree_val {E : List TypeEnv} {ids : cedarc_kernel.classes.EnvIds}
    (h0 : REqIds 0 E ids.principal) (h1 : REqIds 1 E ids.action) (h2 : REqIds 2 E ids.resource)
    (h3 : REqIds 3 E ids.context) {vs : cedarc_kernel.classes.VarSet} {i j : Usize}
    (hi : i.val < E.length) (hj : j.val < E.length) {b}
    (h : cedarc_kernel.classes.ids_agree ids vs i j = ok b) :
    b = true ↔ PAk (absVS vs) (E.getD i.val default) (E.getD j.val default) := by
  unfold cedarc_kernel.classes.ids_agree at h
  obtain ⟨b0, hb0, ha⟩ := bind_eq_ok h
  have e0 := (ids_agree_one_val hb0).trans (imp_congr_right fun _ => h0.2 i.val j.val hi hj)
  cases b0
  · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at ha; subst ha
    simp only [Bool.false_eq_true, false_iff] at e0 ⊢
    exact fun hp => e0 hp.1
  · simp only [↓reduceIte] at ha
    obtain ⟨b1, hb1, hb⟩ := bind_eq_ok ha
    have e1 := (ids_agree_one_val hb1).trans (imp_congr_right fun _ => h1.2 i.val j.val hi hj)
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hb; subst hb
      simp only [Bool.false_eq_true, false_iff] at e1 ⊢
      exact fun hp => e1 hp.2.1
    · simp only [↓reduceIte] at hb
      obtain ⟨b2, hb2, hc⟩ := bind_eq_ok hb
      have e2 := (ids_agree_one_val hb2).trans (imp_congr_right fun _ => h2.2 i.val j.val hi hj)
      cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hc; subst hc
        simp only [Bool.false_eq_true, false_iff] at e2 ⊢
        exact fun hp => e2 hp.2.2.1
      · simp only [↓reduceIte] at hc
        have e3 := (ids_agree_one_val hc).trans (imp_congr_right fun _ => h3.2 i.val j.val hi hj)
        rw [e3]
        simp only [true_iff] at e0 e1 e2
        exact ⟨fun h => ⟨e0, e1, e2, h⟩, fun h => h.2.2.2⟩

theorem usize_eq_iff_val (a b : Usize) : a = b ↔ a.val = b.val :=
  ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩

theorem vs_of_code_abs {c : Usize} {vs : cedarc_kernel.classes.VarSet}
    (h : cedarc_kernel.classes.vs_of_code c = ok vs) :
    absVS vs = Cedarc.Merged.VarSet.ofCode c.val := by
  unfold cedarc_kernel.classes.vs_of_code at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
  obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
  obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
  obtain ⟨i4, hi4, h5⟩ := bind_eq_ok h4
  obtain ⟨i5, hi5, h6⟩ := bind_eq_ok h5
  obtain ⟨i6, hi6, h7⟩ := bind_eq_ok h6
  simp only [Result.ok.injEq] at h7; subst h7
  have v := usize_rem_ok (by simp) hi
  have v1 := usize_div_ok (by simp) hi1
  have v2 := usize_rem_ok (by simp) hi2
  have v3 := usize_div_ok (by simp) hi3
  have v4 := usize_rem_ok (by simp) hi4
  have v5 := usize_div_ok (by simp) hi5
  have v6 := usize_rem_ok (by simp) hi6
  simp only [absVS, Cedarc.Merged.VarSet.ofCode, usize_eq_iff_val, v, v2, v4, v6, v1, v3, v5]
  simp only [Cedarc.Merged.VarSet.mk.injEq]
  simp
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The first environment of `E` that agrees with `E[k]` on `vs`. -/
def fF (vs : Cedarc.Merged.VarSet) (E : List TypeEnv) (k : Nat) : Nat :=
  E.findIdx (projAgree vs (E.getD k default))

theorem fF_spec (vs : Cedarc.Merged.VarSet) (E : List TypeEnv) (k : Nat) (hk : k < E.length) :
    fF vs E k < E.length ∧ PAk vs (E.getD k default) (E.getD (fF vs E k) default) ∧
      ∀ p, p < fF vs E k → ¬ PAk vs (E.getD k default) (E.getD p default) := by
  have hex : ∃ a ∈ E, projAgree vs (E.getD k default) a = true :=
    ⟨E.getD k default, getD_mem' _ _ _ hk, (projAgree_iff_fk _ _ _).2 (PAk.refl _ _)⟩
  have hlt : fF vs E k < E.length := List.findIdx_lt_length_of_exists hex
  refine ⟨hlt, ?_, fun p hp hpa => ?_⟩
  · rw [List.getD_eq_getElem _ _ hlt]
    exact (projAgree_iff_fk _ _ _).1 (List.findIdx_getElem (w := hlt))
  · have := List.not_of_lt_findIdx (p := projAgree vs (E.getD k default)) (xs := E) hp
    have hpE : p < E.length := by omega
    have hpa' : PAk vs (E.getD k default) E[p] := by
      rw [← List.getD_eq_getElem E default hpE]; exact hpa
    have ht := (projAgree_iff_fk _ _ _).2 hpa'
    rw [this] at ht
    exact Bool.false_ne_true ht

theorem fF_le (vs) (E : List TypeEnv) (k : Nat) (hk : k < E.length) : fF vs E k ≤ k := by
  obtain ⟨h1, h2, h3⟩ := fF_spec vs E k hk
  by_contra hc
  exact h3 k (by omega) (PAk.refl _ _)

theorem fF_min (vs) (E : List TypeEnv) (k p : Nat) (hk : k < E.length)
    (hp : PAk vs (E.getD k default) (E.getD p default)) : fF vs E k ≤ p := by
  obtain ⟨h1, h2, h3⟩ := fF_spec vs E k hk
  by_contra hc
  exact h3 p (by omega) hp

theorem fF_idem (vs) (E : List TypeEnv) (k : Nat) (hk : k < E.length) :
    fF vs E (fF vs E k) = fF vs E k := by
  obtain ⟨h1, h2, h3⟩ := fF_spec vs E k hk
  obtain ⟨g1, g2, g3⟩ := fF_spec vs E (fF vs E k) h1
  have := fF_le vs E (fF vs E k) h1
  by_contra hc
  exact h3 _ (by omega) (h2.trans g2)

theorem canon_row_inner_spec {E : List TypeEnv} {ids : cedarc_kernel.classes.EnvIds}
    (h0 : REqIds 0 E ids.principal) (h1 : REqIds 1 E ids.action) (h2 : REqIds 2 E ids.resource)
    (h3 : REqIds 3 E ids.context) {vs : cedarc_kernel.classes.VarSet}
    {reps : alloc.vec.Vec Usize} {i found : Usize} (hi : i.val < E.length)
    (hR : ∀ r ∈ reps.val.map (·.val), r < E.length) :
    ∀ (m : Nat) (j : Usize) r, reps.val.length - j.val = m →
      cedarc_kernel.classes.canon_row_loop0_loop0 ids vs reps i found j = ok r →
      (∃ q, j.val ≤ q ∧ q < reps.val.length ∧
        PAk (absVS vs) (E.getD i.val default) (E.getD ((reps.val.map (·.val)).getD q 0) default) ∧
        (∀ q', j.val ≤ q' → q' < q →
          ¬ PAk (absVS vs) (E.getD i.val default) (E.getD ((reps.val.map (·.val)).getD q' 0) default)) ∧
        r.1.val = (reps.val.map (·.val)).getD q 0 ∧ r.2 = false) ∨
      ((∀ q, j.val ≤ q → q < reps.val.length →
        ¬ PAk (absVS vs) (E.getD i.val default) (E.getD ((reps.val.map (·.val)).getD q 0) default)) ∧
        r = (found, true)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro j r hm h
  rw [cedarc_kernel.classes.canon_row_loop0_loop0.eq_1] at h
  split at h
  · rename_i hj; rw [usize_lt_len] at hj
    obtain ⟨i2, hi2, h1'⟩ := bind_eq_ok h
    obtain ⟨hjl, hi2'⟩ := index_eq_ok hi2
    have hRj : (reps.val.map (·.val)).getD j.val 0 = i2.val := by
      rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp [hi2']
    have hrlt : i2.val < E.length := hR _ (by rw [← hRj]; exact getD_mem' _ _ _ (by simpa using hj))
    obtain ⟨b, hb, h2'⟩ := bind_eq_ok h1'
    have eb := ids_agree_val h0 h1 h2 h3 hi hrlt hb
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h2'
      obtain ⟨j1, hj1, h3'⟩ := bind_eq_ok h2'
      have hj1v := add1_eq_ok hj1
      rcases ihm (reps.val.length - j1.val) (by omega) j1 r rfl h3' with
        ⟨q, hq1, hq2, hq3, hq4, hq5, hq6⟩ | ⟨hq1, hq2⟩
      · refine Or.inl ⟨q, by omega, hq2, hq3, fun q' hq1' hq2' => ?_, hq5, hq6⟩
        rcases Nat.eq_or_lt_of_le hq1' with e | e
        · subst e; rw [hRj]; simpa using eb
        · exact hq4 q' (by omega) hq2'
      · refine Or.inr ⟨fun q hq1' hq2' => ?_, hq2⟩
        rcases Nat.eq_or_lt_of_le hq1' with e | e
        · subst e; rw [hRj]; simpa using eb
        · exact hq1 q (by omega) hq2'
    · simp only [↓reduceIte, Result.ok.injEq] at h2'; subst h2'
      refine Or.inl ⟨j.val, Nat.le_refl _, hj, ?_, fun q' h1' h2' => by omega, hRj.symm, rfl⟩
      rw [hRj]; exact eb.1 rfl
  · rename_i hj
    simp only [Result.ok.injEq] at h; subst h
    exact Or.inr ⟨fun q hq1 hq2 => by rw [usize_lt_len] at hj; omega, rfl⟩

theorem filter_range_pairwise (p : Nat → Bool) (n : Nat) :
    ((List.range n).filter p).Pairwise (· < ·) :=
  List.Pairwise.sublist List.filter_sublist (List.pairwise_lt_range)

theorem canon_row_loop_spec {E : List TypeEnv} {ids : cedarc_kernel.classes.EnvIds}
    (h0 : REqIds 0 E ids.principal) (h1 : REqIds 1 E ids.action) (h2 : REqIds 2 E ids.resource)
    (h3 : REqIds 3 E ids.context) {n : Usize} (hn : n.val = E.length)
    {vs : cedarc_kernel.classes.VarSet} :
    ∀ (m : Nat) (i : Usize) (row reps : alloc.vec.Vec Usize) r, n.val - i.val = m → i.val ≤ n.val →
      row.val.map (·.val) = (List.range i.val).map (fF (absVS vs) E) →
      reps.val.map (·.val) = (List.range i.val).filter (fun k => fF (absVS vs) E k == k) →
      cedarc_kernel.classes.canon_row_loop0 ids n vs row reps i = ok r →
      r.val.map (·.val) = (List.range n.val).map (fF (absVS vs) E) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro i row reps r hm hile hrow hreps h
  rw [cedarc_kernel.classes.canon_row_loop0.eq_1] at h
  split at h
  · rename_i hi
    rw [UScalar.lt_equiv] at hi
    have hiE : i.val < E.length := by omega
    obtain ⟨⟨found, is_new⟩, hl, h1'⟩ := bind_eq_ok h
    obtain ⟨reps1, hr1, h2'⟩ := bind_eq_ok h1'
    obtain ⟨row1, hrow1, h3'⟩ := bind_eq_ok h2'
    obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3'
    have hi1v := add1_eq_ok hi1
    have hR : ∀ r ∈ reps.val.map (·.val), r < E.length := by
      intro r hr; rw [hreps] at hr
      have := (List.mem_range.1 (List.mem_filter.1 hr).1); omega
    have fs := fF_spec (absVS vs) E i.val hiE
    have hres := canon_row_inner_spec h0 h1 h2 h3 hiE hR _ 0#usize (found, is_new) rfl hl
    -- `fF i` is a representative when it is below `i`
    have hmem : fF (absVS vs) E i.val < i.val →
        ∃ q, q < reps.val.length ∧ (reps.val.map (·.val)).getD q 0 = fF (absVS vs) E i.val := by
      intro hlt
      have hm : fF (absVS vs) E i.val ∈ reps.val.map (·.val) := by
        rw [hreps]
        refine List.mem_filter.2 ⟨List.mem_range.2 hlt, ?_⟩
        simp [fF_idem _ _ _ hiE]
      obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.1 hm
      refine ⟨q, by simpa using hq, ?_⟩
      rw [List.getD_eq_getElem _ _ hq]; exact hqe
    have hfi : found.val = fF (absVS vs) E i.val ∧ (is_new = true ↔ fF (absVS vs) E i.val = i.val) := by
      rcases hres with ⟨q, _, hq, hag, hmin, hfound, hnew⟩ | ⟨hnone, he⟩
      · have hfound : found.val = (reps.val.map (·.val)).getD q 0 := hfound
        have hnew : is_new = false := hnew
        subst hnew
        have hall : ∀ x ∈ reps.val.map (·.val), x < i.val := by
          intro x hx; rw [hreps] at hx
          exact List.mem_range.1 (List.mem_filter.1 hx).1
        have hrq1' : (reps.val.map (·.val)).getD q 0 < i.val :=
          hall _ (getD_mem' _ _ _ (by simpa using hq))
        have hle := fF_min _ E _ _ hiE hag
        have hlt : fF (absVS vs) E i.val < i.val := by omega
        obtain ⟨q0, hq0, hq0e⟩ := hmem hlt
        have hqq0 : q ≤ q0 := by
          by_contra hc
          exact hmin q0 (Nat.zero_le _) (by omega) (by rw [hq0e]; exact fs.2.1)
        have hs := filter_range_pairwise (fun k => fF (absVS vs) E k == k) i.val
        rw [← hreps] at hs
        have hsrt : (reps.val.map (·.val)).getD q 0 ≤ (reps.val.map (·.val)).getD q0 0 := by
          rcases Nat.eq_or_lt_of_le hqq0 with e | e
          · rw [e]
          · have := List.pairwise_iff_getElem.1 hs q q0 (by simpa using hq) (by simpa using hq0) e
            rw [List.getD_eq_getElem _ _ (by simpa using hq), List.getD_eq_getElem _ _ (by simpa using hq0)]
            omega
        rw [hq0e] at hsrt
        refine ⟨hfound.trans (Nat.le_antisymm hsrt hle), ?_⟩
        constructor
        · intro h; exact absurd h (by decide)
        · intro h; omega
      · simp only [Prod.mk.injEq] at he
        obtain ⟨he1, he2⟩ := he
        subst he2
        have : fF (absVS vs) E i.val = i.val := by
          by_contra hc
          have hlt : fF (absVS vs) E i.val < i.val := by have := fF_le (absVS vs) E i.val hiE; omega
          obtain ⟨q0, hq0, hq0e⟩ := hmem hlt
          exact hnone q0 (Nat.zero_le _) hq0 (by rw [hq0e]; exact fs.2.1)
        exact ⟨by rw [he1]; exact this.symm, by simp [this]⟩
    have frow : row1.val.map (·.val) = (List.range (i.val + 1)).map (fF (absVS vs) E) := by
      rw [push_eq_ok hrow1, List.map_append, hrow, List.range_succ, List.map_append]
      simp [hfi.1]
    have frep : reps1.val.map (·.val) =
        (List.range (i.val + 1)).filter (fun k => fF (absVS vs) E k == k) := by
      rw [List.range_succ, List.filter_append]
      by_cases hnew : is_new = true
      · subst hnew
        simp only [↓reduceIte] at hr1
        rw [push_eq_ok hr1, List.map_append, hreps]
        have := hfi.2.1 rfl
        simp [this]
      · have hnew' : is_new = false := by simpa using hnew
        subst hnew'
        simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hr1; subst hr1
        have : ¬ fF (absVS vs) E i.val = i.val := fun e => hnew (hfi.2.2 e)
        simp [hreps, this]
    clear hres hmem
    exact ihm (n.val - i1.val) (by omega) i1 row1 reps1 r rfl (by omega) (by rw [hi1v]; exact frow)
      (by rw [hi1v]; exact frep) h4
  · rename_i hi
    simp only [Result.ok.injEq] at h; subst h
    have : i.val = n.val := by rw [UScalar.lt_equiv] at hi; omega
    rw [← this]; exact hrow

theorem map_range_getD {α β : Type} [Inhabited α] (E : List α) (g : α → β) :
    (List.range E.length).map (fun k => g (E.getD k default)) = E.map g := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h2)]

theorem canon_row_rel {E : List TypeEnv} {ids : cedarc_kernel.classes.EnvIds}
    (h0 : REqIds 0 E ids.principal) (h1 : REqIds 1 E ids.action) (h2 : REqIds 2 E ids.resource)
    (h3 : REqIds 3 E ids.context) {n code : Usize} (hn : n.val = E.length) {row}
    (h : cedarc_kernel.classes.canon_row ids code n = ok row) :
    row.val.map (·.val) =
      E.map (fun env => E.findIdx (projAgree (Cedarc.Merged.VarSet.ofCode code.val) env)) := by
  unfold cedarc_kernel.classes.canon_row at h
  obtain ⟨vs, hvs, h'⟩ := bind_eq_ok h
  have ev := vs_of_code_abs hvs
  have := canon_row_loop_spec h0 h1 h2 h3 hn (vs := vs) _ 0#usize _ _ row rfl (by simp) (by
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) (by
    simp [alloc.vec.Vec.new]) h'
  rw [this, hn, ev]
  exact map_range_getD E (fun env => E.findIdx (projAgree (Cedarc.Merged.VarSet.ofCode code.val) env))

theorem forall₂_map_eq {α β γ : Type} {F : α → γ} {G : β → γ} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ (fun a b => F a = G b) l l' → l.map F = l'.map G
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp [h, forall₂_map_eq t]

/-- The kernel's table is `canonTab`, in numbers. -/
def RCanon (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (canon' : List (List Nat)) : Prop :=
  canon.val.map (fun row => row.val.map (·.val)) = canon'

theorem canon_tab_rel {E : List TypeEnv} {ids : cedarc_kernel.classes.EnvIds}
    (h0 : REqIds 0 E ids.principal) (h1 : REqIds 1 E ids.action) (h2 : REqIds 2 E ids.resource)
    (h3 : REqIds 3 E ids.context) {n : Usize} (hn : n.val = E.length) {canon}
    (h : cedarc_kernel.classes.canon_tab ids n = ok canon) : RCanon canon (canonTab E) := by
  unfold cedarc_kernel.classes.canon_tab at h
  simp only [alloc.vec.Vec.with_capacity] at h
  have := imap_loop 16 (List.range 16) (by simp)
    (fun (y : alloc.vec.Vec Usize) (c : Nat) =>
      y.val.map (·.val) = E.map (fun env => E.findIdx (projAgree (Cedarc.Merged.VarSet.ofCode c) env)))
    (cedarc_kernel.classes.canon_tab_loop ids n) (by
    intro out c r h
    rw [cedarc_kernel.classes.canon_tab_loop.eq_1] at h
    split at h
    · rename_i hc
      rw [UScalar.lt_equiv] at hc
      obtain ⟨v, hv, h2'⟩ := bind_eq_ok h
      obtain ⟨out1, ho, h3'⟩ := bind_eq_ok h2'
      obtain ⟨c1, hc1, h4⟩ := bind_eq_ok h3'
      refine Or.inl ⟨by simpa using hc, v, out1, c1, ⟨by simpa using hc, ?_⟩, push_eq_ok ho,
        add1_eq_ok hc1, h4⟩
      have := canon_row_rel h0 h1 h2 h3 hn hv
      simpa using this
    · rename_i hc
      rw [UScalar.lt_equiv] at hc
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by simp at hc ⊢; omega, h.symm⟩) canon h
  unfold RCanon canonTab
  exact forall₂_map_eq (F := fun (row : alloc.vec.Vec Usize) => row.val.map (·.val))
    (G := fun c => E.map fun env => E.findIdx (projAgree (Cedarc.Merged.VarSet.ofCode c) env))
    this

theorem canon_of_envs_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {E : List TypeEnv}
    (he : List.Forall₂ REnv envs.val E) {canon}
    (h : cedarc_kernel.classes.canon_of_envs envs = ok canon) : RCanon canon (canonTab E) := by
  unfold cedarc_kernel.classes.canon_of_envs at h
  obtain ⟨ids, hids, h1⟩ := bind_eq_ok h
  obtain ⟨h0, h1', h2, h3⟩ := env_ids_rel he hids
  exact canon_tab_rel h0 h1' h2 h3 (by rw [vec_len_val, he.length_eq]) h1

/-! ### `caps_eq` -/

theorem capsEq_iff (c c' : Capabilities) : capsEq c c' = true ↔ c = c' := by
  simp [capsEq]

theorem caps_eq_rel {a b : alloc.vec.Vec cedarc_kernel.types.Cap} {a' b' : Capabilities}
    (ha : RCaps a a') (hb : RCaps b b') {r : Bool} (h : cedarc_kernel.classes.caps_eq a b = ok r) :
    r = true ↔ a' = b' := by
  have hla := ha.length_eq
  have hlb := hb.length_eq
  unfold cedarc_kernel.classes.caps_eq at h
  dsimp only at h
  split at h
  · rename_i hne
    simp only [Result.ok.injEq] at h; subst h
    rw [usize_ne_len] at hne
    simp only [Bool.false_eq_true, false_iff]
    intro e; rw [e] at hla; exact hne (by omega)
  · rename_i hne
    have hl : a.val.length = b.val.length := by
      by_contra hc; exact hne ((usize_ne_len a b).mpr hc)
    have := all_loop a.val.length (fun j => a'[j]? = b'[j]?)
      (cedarc_kernel.classes.caps_eq_loop a b) (by
        intro i r h
        rw [cedarc_kernel.classes.caps_eq_loop.eq_1] at h
        split at h
        · rename_i hi; rw [usize_lt_len] at hi
          obtain ⟨c, hc, h1⟩ := bind_eq_ok h
          obtain ⟨c1, hc1, h2⟩ := bind_eq_ok h1
          obtain ⟨b1, hb1, h3⟩ := bind_eq_ok h2
          obtain ⟨_, rfl⟩ := index_eq_ok hc
          obtain ⟨hlt', rfl⟩ := index_eq_ok hc1
          have ea := ha.get hi (by omega)
          have eb := hb.get hlt' (by omega)
          simp only [List.get_eq_getElem] at ea eb
          have e := cap_eq_rel ea eb hb1
          rw [List.getElem?_eq_getElem (by omega : i.val < a'.length),
            List.getElem?_eq_getElem (by omega : i.val < b'.length), Option.some.injEq]
          refine Or.inl ⟨hi, ?_⟩
          cases b1
          · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h3; subst h3
            exact Or.inl ⟨of_decide_eq_false e.symm, rfl⟩
          · simp only [↓reduceIte] at h3
            obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
            exact Or.inr ⟨of_decide_eq_true e.symm, i1, add1_eq_ok hi1, h4⟩
        · rename_i hi; rw [usize_lt_len] at hi
          simp only [Result.ok.injEq] at h
          exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
    rw [this, list_eq_iff a' b']
    simp [← hla, ← hlb, hl]


/-! ### The first-fit scan -/


theorem ckeyEq_iff' (a b : CKey) : ckeyEq a b = true ↔ a = b := by
  rcases a with _ | ⟨n, c⟩ <;> rcases b with _ | ⟨n', c'⟩ <;> simp [ckeyEq, capsEq]

/-- The first position with the key of position `k`. -/
def lf (K : List CKey) (k : Nat) : Nat := K.findIdx (ckeyEq (K.getD k none))

theorem lf_spec (K : List CKey) (k : Nat) (hk : k < K.length) :
    lf K k < K.length ∧ K.getD (lf K k) none = K.getD k none ∧
      ∀ p, p < lf K k → K.getD p none ≠ K.getD k none := by
  have hex : ∃ a ∈ K, ckeyEq (K.getD k none) a = true :=
    ⟨K.getD k none, getD_mem' _ _ _ hk, (ckeyEq_iff' _ _).2 rfl⟩
  have hlt : lf K k < K.length := List.findIdx_lt_length_of_exists hex
  refine ⟨hlt, ?_, fun p hp hpa => ?_⟩
  · rw [List.getD_eq_getElem _ _ hlt]
    exact ((ckeyEq_iff' _ _).1 (List.findIdx_getElem (w := hlt))).symm
  · have := List.not_of_lt_findIdx (p := ckeyEq (K.getD k none)) (xs := K) hp
    have hpE : p < K.length := by omega
    rw [List.getD_eq_getElem _ _ hpE] at hpa
    have ht := (ckeyEq_iff' _ _).2 hpa.symm
    rw [this] at ht
    exact Bool.false_ne_true ht

theorem lf_le (K : List CKey) (k : Nat) (hk : k < K.length) : lf K k ≤ k := by
  obtain ⟨h1, h2, h3⟩ := lf_spec K k hk
  by_contra hc
  exact h3 k (by omega) rfl

theorem lf_min (K : List CKey) (k p : Nat) (hk : k < K.length) (hp : K.getD p none = K.getD k none) :
    lf K k ≤ p := by
  obtain ⟨h1, h2, h3⟩ := lf_spec K k hk
  by_contra hc
  exact h3 p (by omega) hp

theorem lf_idem (K : List CKey) (k : Nat) (hk : k < K.length) : lf K (lf K k) = lf K k := by
  obtain ⟨h1, h2, h3⟩ := lf_spec K k hk
  obtain ⟨g1, g2, g3⟩ := lf_spec K (lf K k) h1
  have := lf_le K (lf K k) h1
  by_contra hc
  exact h3 _ (by omega) (g2.trans h2)

theorem firstOcc_getD' (K : List CKey) (k : Nat) (hk : k < K.length) : (firstOcc K).getD k 0 = lf K k := by
  rw [List.getD_eq_getElem _ _ (by simp [firstOcc]; exact hk)]
  simp [firstOcc, lf, List.getElem?_eq_getElem hk]

/-- One step of the first-fit scan: entry `i` joins the first class with its key, or starts a new
    one. -/
def ffStep (K : List CKey) (st : List Nat × List Nat) (i : Nat) : List Nat × List Nat :=
  match st.1.findIdx? (fun r => ckeyEq (K.getD r none) (K.getD i none)) with
  | some j => (st.1, st.2 ++ [j])
  | none => (st.1 ++ [i], st.2 ++ [st.1.length])

def ffFold (K : List CKey) : Nat → List Nat × List Nat
  | 0 => ([], [])
  | i + 1 => ffStep K (ffFold K i) i

theorem ffFold_inv (K : List CKey) : ∀ i, i ≤ K.length →
    (ffFold K i).1 = (List.range i).filter (fun p => lf K p == p) ∧
    (ffFold K i).2 = (List.range i).map (fun p => (ffFold K i).1.findIdx (· == lf K p))
  | 0, _ => by simp [ffFold]
  | i + 1, hi => by
    have hiN : i < K.length := by omega
    obtain ⟨hR, hO⟩ := ffFold_inv K i (by omega)
    have hsorted := filter_range_pairwise (fun p => lf K p == p) i
    rw [← hR] at hsorted
    have hmemR : ∀ x, x ∈ (ffFold K i).1 ↔ x < i ∧ lf K x = x := by
      intro x; rw [hR]; simp [List.mem_filter, List.mem_range]
    have hlfR : ∀ p, p < i → lf K p ∈ (ffFold K i).1 := by
      intro p hp
      rw [hmemR]
      exact ⟨by have := lf_le K p (by omega); omega, lf_idem K p (by omega)⟩
    simp only [ffFold, ffStep]
    by_cases hlt : lf K i < i
    · obtain ⟨j0, hj0, hj0e⟩ := List.mem_iff_getElem.1 ((hmemR _).2 ⟨hlt, lf_idem K i hiN⟩)
      have hfind : (ffFold K i).1.findIdx? (fun r => ckeyEq (K.getD r none) (K.getD i none)) = some j0 := by
        rw [List.findIdx?_eq_some_iff_getElem]
        refine ⟨hj0, ?_, fun j hj => ?_⟩
        · rw [hj0e]; exact (ckeyEq_iff' _ _).2 (lf_spec K i hiN).2.1
        · intro hc
          have hc' := (ckeyEq_iff' _ _).1 hc
          have h1 := lf_min K i _ hiN hc'
          have h2 := List.pairwise_iff_getElem.1 hsorted j j0 (by omega) hj0 hj
          rw [hj0e] at h2
          omega
      rw [hfind]
      simp only
      have hne : ¬ lf K i = i := by omega
      have hfilter : (List.range (i + 1)).filter (fun p => lf K p == p) = (ffFold K i).1 := by
        rw [List.range_succ, List.filter_append, ← hR]
        simp [hne]
      refine ⟨by rw [hfilter], ?_⟩
      rw [List.range_succ, List.map_append, ← hO]
      congr 1
      simp only [List.map_cons, List.map_nil]
      congr 1
      symm
      rw [List.findIdx_eq hj0]
      refine ⟨by rw [hj0e]; simp, fun j hj => ?_⟩
      have h2 := List.pairwise_iff_getElem.1 hsorted j j0 (by omega) hj0 hj
      rw [hj0e] at h2
      simp only [beq_eq_false_iff_ne, ne_eq]
      omega
    · have heq : lf K i = i := by have := lf_le K i hiN; omega
      have hfind : (ffFold K i).1.findIdx? (fun r => ckeyEq (K.getD r none) (K.getD i none)) = none := by
        rw [List.findIdx?_eq_none_iff]
        intro x hx
        rw [hmemR] at hx
        by_contra hc
        have hc' := (ckeyEq_iff' _ _).1 (by simpa using hc)
        have := lf_min K i x hiN hc'
        omega
      rw [hfind]
      simp only
      have hfilter : (List.range (i + 1)).filter (fun p => lf K p == p) = (ffFold K i).1 ++ [i] := by
        rw [List.range_succ, List.filter_append, ← hR]
        simp [heq]
      refine ⟨by rw [hfilter], ?_⟩
      rw [List.range_succ, List.map_append]
      congr 1
      · have : (List.range i).map (fun p => List.findIdx (fun x => x == lf K p) ((ffFold K i).1 ++ [i])) =
            (List.range i).map (fun p => List.findIdx (fun x => x == lf K p) (ffFold K i).1) := by
          apply List.map_congr_left
          intro p hp
          have hp' := List.mem_range.1 hp
          have hlt' : List.findIdx (fun x => x == lf K p) (ffFold K i).1 < (ffFold K i).1.length :=
            List.findIdx_lt_length.2 ⟨lf K p, hlfR p hp', by simp⟩
          rw [List.findIdx_append, if_pos hlt']
        rw [this, ← hO]
      · simp only [List.map_cons, List.map_nil, heq]
        have hnot : ¬ List.findIdx (fun x => x == i) (ffFold K i).1 < (ffFold K i).1.length := by
          rw [List.findIdx_lt_length]
          rintro ⟨x, hx, hxe⟩
          have := ((hmemR x).1 hx).1
          simp at hxe; omega
        rw [List.findIdx_append, if_neg hnot]
        have := (List.findIdx_eq_length (p := fun x => x == i) (xs := (ffFold K i).1)).2 (by
          intro x hx; have := ((hmemR x).1 hx).1; simp only [beq_eq_false_iff_ne, ne_eq]; omega)
        simp [this]

theorem ffFold_eq (K : List CKey) : ffFold K K.length = groupFirstFit K := by
  obtain ⟨hR, hO⟩ := ffFold_inv K K.length (Nat.le_refl _)
  have hlen : (firstOcc K).length = K.length := by simp [firstOcc]
  have hreps : repsOf (firstOcc K) = (ffFold K K.length).1 := by
    rw [hR, repsOf, hlen]
    apply List.filter_congr
    intro p hp
    rw [firstOcc_getD' K p (List.mem_range.1 hp)]
  apply Prod.ext
  · exact hreps.symm
  · show (ffFold K K.length).2 = (firstOcc K).map fun f => (repsOf (firstOcc K)).findIdx (· == f)
    rw [hO, hreps]
    apply List.ext_getElem
    · simp [hlen]
    · intro k h1 h2
      simp only [List.getElem_map, List.getElem_range]
      have hk : k < K.length := by simpa using h1
      have : (firstOcc K)[k] = lf K k := by
        have := firstOcc_getD' K k hk
        rwa [List.getD_eq_getElem _ _ (by omega)] at this
      rw [this]


/-! ### `group_first_fit` -/


/-- The keys of the entries `ins` at the environments `idx`, with canon numbers from `row`. -/
def keysI (row : List Nat) (ins : List (Option (Expr × Capabilities))) (idx : List Nat) : List CKey :=
  (ins.zip idx).map fun (s, i) => s.map fun (_, c) => (row.getD i 0, c)

theorem keysOf_eq_keysI (row : List Nat) (sts : List (AIn Expr)) (idx : List Nat) :
    keysOf row sts idx = keysI row (sts.map (·.2)) idx := by
  simp only [keysOf, keysI, List.zip_map_left, List.map_map]
  rfl

/-- The kernel's input and the Lean input have the same liveness and capabilities. -/
def RInK : cedarc_kernel.types.In → Option (Expr × Capabilities) → Prop
  | .Dead, none => True
  | .Live _ cs, some (_, c) => RCaps cs c
  | _, _ => False

theorem RIn.toK {st : cedarc_kernel.types.In} {s : Option (Expr × Capabilities)} (h : RIn st s) :
    RInK st s := by
  cases st <;> cases s <;> simp_all [RIn, RInK]

theorem keysI_len (row : List Nat) (ins : List (Option (Expr × Capabilities))) (idx : List Nat)
    (h : idx.length = ins.length) : (keysI row ins idx).length = ins.length := by
  simp [keysI]; omega

theorem keysI_getD (row : List Nat) (ins : List (Option (Expr × Capabilities))) (idx : List Nat)
    (h : idx.length = ins.length) (r : Nat) (hr : r < ins.length) :
    (keysI row ins idx).getD r none =
      (ins.getD r none).map fun (_, c) => (row.getD (idx.getD r 0) 0, c) := by
  have e1 : (keysI row ins idx).getD r none = (keysI row ins idx)[r]'(by rw [keysI_len row ins idx h]; exact hr) :=
    List.getD_eq_getElem _ _ _
  rw [e1]
  simp [keysI, List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ (by omega : r < idx.length),
    List.getElem?_eq_getElem hr, List.getElem?_eq_getElem (by omega : r < idx.length)]

theorem canon_getD {canon : alloc.vec.Vec (alloc.vec.Vec Usize)} {canon' : List (List Nat)}
    (hc : RCanon canon canon') (code : Nat) (hlt : code < canon.val.length) :
    canon'.getD code [] = (canon.val[code]'hlt).val.map (·.val) := by
  rw [← hc]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

theorem canon_at_val {canon : alloc.vec.Vec (alloc.vec.Vec Usize)} {canon' : List (List Nat)}
    (hc : RCanon canon canon') {code k v : Usize}
    (h : cedarc_kernel.classes.canon_at canon code k = ok v) :
    v.val = (canon'.getD code.val []).getD k.val 0 := by
  unfold cedarc_kernel.classes.canon_at at h
  dsimp only at h
  split at h
  · rename_i hlt; rw [usize_lt_len] at hlt
    obtain ⟨row, hrow, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hrow
    rw [get0_val h1, canon_getD hc code.val hlt]
  · rename_i hlt; rw [usize_lt_len] at hlt
    simp only [Result.ok.injEq] at h; subst h
    have e : canon'.getD code.val [] = [] := by
      rw [← hc]; exact List.getD_eq_default _ _ (by simpa using hlt)
    rw [e]; simp

theorem same_key_spec {canon : alloc.vec.Vec (alloc.vec.Vec Usize)} {canon' : List (List Nat)}
    (hc : RCanon canon canon') {code : Usize} {idx : alloc.vec.Vec Usize} {idx' : List Nat}
    (hidx : idx.val.map (·.val) = idx') {sts : alloc.vec.Vec cedarc_kernel.types.In}
    {ins : List (Option (Expr × Capabilities))} (hs : List.Forall₂ RInK sts.val ins)
    (hl : idx'.length = ins.length) {r n : Usize} {c : alloc.vec.Vec cedarc_kernel.types.Cap}
    {c' : Capabilities} (hcc : RCaps c c') {b}
    (h : cedarc_kernel.classes.same_key canon code idx sts r n c = ok b) :
    b = true ↔ (keysI (canon'.getD code.val []) ins idx').getD r.val none = some (n.val, c') := by
  have hsl := hs.length_eq
  unfold cedarc_kernel.classes.same_key at h
  dsimp only at h
  split at h
  · rename_i hr; rw [usize_lt_len] at hr
    obtain ⟨st, hst, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hst
    have hrI : r.val < ins.length := by omega
    rw [keysI_getD _ _ _ hl _ hrI]
    have e := forall₂_get hs r.val hr hrI
    rw [← List.getD_eq_getElem ins none hrI] at e
    generalize sts.val[r.val] = st0 at e h1
    generalize ins.getD r.val none = s0 at e
    cases st0 <;> cases s0 <;> simp only [RInK] at e
    · simp only [Result.ok.injEq] at h1; subst h1; simp
    · rename_i y cs p
      obtain ⟨y', c2'⟩ := p
      obtain ⟨i2, hi2, h2⟩ := bind_eq_ok h1
      obtain ⟨i3, hi3, h3⟩ := bind_eq_ok h2
      have v2 := get0_val hi2
      have v3 := canon_at_val hc hi3
      rw [hidx] at v2
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      split at h3
      · rename_i heq
        have hn : i3.val = n.val := by rw [heq]
        have hrow : (canon'.getD code.val []).getD (idx'.getD r.val 0) 0 = n.val := by
          rw [← v2, ← v3, hn]
        rw [caps_eq_rel hcc e h3, hrow]
        simp [eq_comm]
      · rename_i hne
        simp only [Result.ok.injEq] at h3; subst h3
        have hrow : ¬ (canon'.getD code.val []).getD (idx'.getD r.val 0) 0 = n.val := by
          rw [← v2, ← v3]; intro e'; exact hne (UScalar.eq_of_val_eq e')
        constructor
        · intro h'; exact absurd h' (by decide)
        · rintro ⟨h1, _⟩; exact absurd h1 hrow
  · rename_i hr; rw [usize_lt_len] at hr
    simp only [Result.ok.injEq] at h; subst h
    rw [List.getD_eq_default _ _ (by rw [keysI_len _ _ _ hl]; omega)]
    simp

/-- What `same_key` and the scans read: the canon table, the environment positions and the
    entries, against the Lean keys. -/
structure GC (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (code : Usize) (idx : alloc.vec.Vec Usize)
    (sts : alloc.vec.Vec cedarc_kernel.types.In) (canon' : List (List Nat)) (idx' : List Nat)
    (ins : List (Option (Expr × Capabilities))) : Prop where
  hc : RCanon canon canon'
  hidx : idx.val.map (·.val) = idx'
  hs : List.Forall₂ RInK sts.val ins
  hl : idx'.length = ins.length

/-- The keys of the entries. -/
def GC.K (canon' : List (List Nat)) (code : Usize) (idx' : List Nat)
    (ins : List (Option (Expr × Capabilities))) : List CKey :=
  keysI (canon'.getD code.val []) ins idx'

theorem scan_classes_spec {canon canon' code idx idx' sts ins} (g : GC canon code idx sts canon' idx' ins)
    {reps : alloc.vec.Vec Usize} (hR : ∀ r ∈ reps.val.map (·.val), r < ins.length)
    {n : Usize} {c : alloc.vec.Vec cedarc_kernel.types.Cap} {c' : Capabilities} (hcc : RCaps c c')
    {o} (h : cedarc_kernel.classes.scan_classes canon code idx sts reps n c = ok o) :
    (o = none → ∀ j, j < reps.val.length →
      (GC.K canon' code idx' ins).getD ((reps.val.map (·.val)).getD j 0) none ≠ some (n.val, c')) ∧
    (∀ k, o = some k → k.val < reps.val.length ∧
      (GC.K canon' code idx' ins).getD ((reps.val.map (·.val)).getD k.val 0) none = some (n.val, c') ∧
      ∀ j, j < k.val →
        (GC.K canon' code idx' ins).getD ((reps.val.map (·.val)).getD j 0) none ≠ some (n.val, c')) := by
  unfold cedarc_kernel.classes.scan_classes at h
  have := find_loop reps.val.length
    (fun j => (GC.K canon' code idx' ins).getD ((reps.val.map (·.val)).getD j 0) none = some (n.val, c'))
    (cedarc_kernel.classes.scan_classes_loop canon code idx sts reps n c) (by
      intro j r h
      rw [cedarc_kernel.classes.scan_classes_loop.eq_1] at h
      split at h
      · rename_i hj; rw [usize_lt_len] at hj
        obtain ⟨i1, hi1, h1⟩ := bind_eq_ok h
        obtain ⟨hjl, hi1e⟩ := index_eq_ok hi1
        obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
        have hRj : (reps.val.map (·.val)).getD j.val 0 = i1.val := by
          rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp [hi1e]
        have eb := same_key_spec g.hc g.hidx g.hs g.hl hcc hb
        rw [hRj] at *
        refine Or.inl ⟨hj, ?_⟩
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at h2
          obtain ⟨j1, hj1, h3⟩ := bind_eq_ok h2
          refine Or.inr ⟨fun hp => ?_, j1, add1_eq_ok hj1, h3⟩
          exact absurd (eb.2 hp) (by decide)
        · simp only [↓reduceIte, Result.ok.injEq] at h2; subst h2
          exact Or.inl ⟨by rw [hRj]; exact eb.1 rfl, rfl⟩
      · rename_i hj; rw [usize_lt_len] at hj
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize o h
  obtain ⟨h1, h2⟩ := this
  refine ⟨fun hn j hj => h1 hn j (Nat.zero_le _) hj, fun k hk => ?_⟩
  obtain ⟨a, b, c, d⟩ := h2 k hk
  exact ⟨b, c, fun j hj => d j (Nat.zero_le _) hj⟩

/-- `slot[n]` is the first class whose key has canon number `n`, and `none` when there is none. -/
def SlotInv (K : List CKey) (R : List Nat) (slot : List (Option Nat)) : Prop :=
  (∀ n, n < slot.length → slot.getD n none = none →
      ∀ j, j < R.length → ∀ c, K.getD (R.getD j 0) none ≠ some (n, c)) ∧
  (∀ n h, slot.getD n none = some h → n < slot.length ∧ h < R.length ∧
      (∃ c, K.getD (R.getD h 0) none = some (n, c)) ∧
      ∀ j, j < h → ∀ c, K.getD (R.getD j 0) none ≠ some (n, c))

/-- The class of the dead entries, if there is one: the first class with the key `none`. -/
def DeadInv (K : List CKey) (R : List Nat) : Option Nat → Prop
  | none => ∀ j, j < R.length → K.getD (R.getD j 0) none ≠ none
  | some k => k < R.length ∧ K.getD (R.getD k 0) none = none ∧
      ∀ j, j < k → K.getD (R.getD j 0) none ≠ none

def slotL (slot : alloc.vec.Vec (Option Usize)) : List (Option Nat) :=
  slot.val.map (·.map (·.val))

theorem find_hit_spec {canon canon' code idx idx' sts ins} (g : GC canon code idx sts canon' idx' ins)
    {reps : alloc.vec.Vec Usize} (hR : ∀ r ∈ reps.val.map (·.val), r < ins.length)
    {slot : alloc.vec.Vec (Option Usize)}
    (hslot : SlotInv (GC.K canon' code idx' ins) (reps.val.map (·.val)) (slotL slot))
    {n : Usize} {c : alloc.vec.Vec cedarc_kernel.types.Cap} {c' : Capabilities} (hcc : RCaps c c')
    {r} (h : cedarc_kernel.classes.find_hit canon code idx sts reps slot n c = ok r) :
    (r.1 = none → ∀ j, j < reps.val.length →
      (GC.K canon' code idx' ins).getD ((reps.val.map (·.val)).getD j 0) none ≠ some (n.val, c')) ∧
    (∀ k, r.1 = some k → k.val < reps.val.length ∧
      (GC.K canon' code idx' ins).getD ((reps.val.map (·.val)).getD k.val 0) none = some (n.val, c') ∧
      ∀ j, j < k.val →
        (GC.K canon' code idx' ins).getD ((reps.val.map (·.val)).getD j 0) none ≠ some (n.val, c')) ∧
    (r.2 = true ↔ n.val < (slotL slot).length ∧ (slotL slot).getD n.val none = none) := by
  unfold cedarc_kernel.classes.find_hit at h
  dsimp only at h
  have hlen : reps.val.length = (reps.val.map (·.val)).length := by simp
  split at h
  · rename_i hn; rw [usize_lt_len] at hn
    obtain ⟨sl, hsl, h1⟩ := bind_eq_ok h
    obtain ⟨_, hsle⟩ := index_eq_ok hsl
    have hsl' : (slotL slot).getD n.val none = sl.map (·.val) := by
      rw [slotL, List.getD_eq_getElem _ _ (by simpa using hn)]; simp [hsle]
    cases sl with
    | none =>
      simp only [Result.ok.injEq] at h1; subst h1
      refine ⟨fun _ j hj => ?_, fun k hk => by simp at hk, ⟨fun _ => ⟨by simpa [slotL] using hn, by simpa using hsl'⟩, fun _ => rfl⟩⟩
      simp only [Option.map_none] at hsl'
      intro hc
      exact hslot.1 n.val (by simpa [slotL] using hn) hsl' j (by simpa using hj) c' hc
    | some hh =>
      simp only [Option.map_some] at hsl'
      obtain ⟨_, hh1, ⟨cc, hcc'⟩, hmin⟩ := hslot.2 n.val hh.val hsl'
      have hhl : hh.val < reps.val.length := by simpa using hh1
      dsimp only at h1
      split at h1
      · rename_i hhl'
        obtain ⟨i2, hi2, h2⟩ := bind_eq_ok h1
        obtain ⟨hi2l, hi2e⟩ := index_eq_ok hi2
        obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
        have hRj : (reps.val.map (·.val)).getD hh.val 0 = i2.val := by
          rw [List.getD_eq_getElem _ _ (by simpa using hhl)]; simp [hi2e]
        have eb := same_key_spec g.hc g.hidx g.hs g.hl hcc hb
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at h3
          obtain ⟨o, ho, h4⟩ := bind_eq_ok h3
          simp only [Result.ok.injEq] at h4; subst h4
          have := scan_classes_spec g hR hcc ho
          exact ⟨this.1, this.2, ⟨fun hb => by simp at hb, fun hb => absurd hb.2 (by rw [hsl']; simp)⟩⟩
        · simp only [↓reduceIte, Result.ok.injEq] at h3; subst h3
          refine ⟨fun hn' => by simp at hn', fun k hk => ?_, ⟨fun hb => by simp at hb, fun hb => absurd hb.2 (by rw [hsl']; simp)⟩⟩
          simp only [Option.some.injEq] at hk
          subst hk
          refine ⟨hhl, ?_, fun j hj => ?_⟩
          · rw [hRj]; exact eb.1 rfl
          · intro hc
            exact hmin j hj c' hc
      · rename_i hhl'
        exfalso; rw [usize_lt_len] at hhl'; exact hhl' hhl
  · rename_i hn; rw [usize_lt_len] at hn
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    have := scan_classes_spec g hR hcc ho
    exact ⟨this.1, this.2, ⟨fun hb => by simp at hb, fun hb => by have := hb.1; simp [slotL] at this; omega⟩⟩

theorem getD_snoc_lt {α : Type} (l : List α) (a d : α) (j : Nat) (h : j < l.length) :
    (l ++ [a]).getD j d = l.getD j d := List.getD_append _ _ _ _ h

theorem slotInv_push {K : List CKey} {R : List Nat} {sl : List (Option Nat)} (i : Nat)
    (hinv : SlotInv K R sl)
    (hnew : ∀ n, n < sl.length → sl.getD n none = none → ∀ c, K.getD i none ≠ some (n, c)) :
    SlotInv K (R ++ [i]) sl := by
  obtain ⟨hA, hB⟩ := hinv
  refine ⟨fun n hn hnone j hj c => ?_, fun n h hh => ?_⟩
  · rw [List.length_append, List.length_singleton] at hj
    by_cases hjl : j < R.length
    · rw [getD_snoc_lt _ _ _ _ hjl]; exact hA n hn hnone j hjl c
    · have : j = R.length := by omega
      subst this; rw [getD_snoc]; exact hnew n hn hnone c
  · obtain ⟨h1, h2, ⟨c, h3⟩, h4⟩ := hB n h hh
    refine ⟨h1, by simp; omega, ⟨c, by rw [getD_snoc_lt _ _ _ _ h2]; exact h3⟩, fun j hj c' => ?_⟩
    rw [getD_snoc_lt _ _ _ _ (by omega)]; exact h4 j hj c'

theorem slotInv_set {K : List CKey} {R : List Nat} {sl : List (Option Nat)} (i n : Nat)
    (hinv : SlotInv K R sl) (hn : n < sl.length) (hnone : sl.getD n none = none)
    (hKi : ∃ c, K.getD i none = some (n, c)) :
    SlotInv K (R ++ [i]) (sl.set n (some R.length)) := by
  obtain ⟨hA, hB⟩ := hinv
  obtain ⟨c0, hc0⟩ := hKi
  have hlen : (sl.set n (some R.length)).length = sl.length := by simp
  have hget : ∀ m, (sl.set n (some R.length)).getD m none =
      if m = n ∧ m < sl.length then some R.length else sl.getD m none := by
    intro m
    by_cases hm : m = n ∧ m < sl.length
    · obtain ⟨rfl, hm2⟩ := hm
      simp [List.getD_eq_getElem?_getD, hm2]
    · rw [if_neg hm]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
      by_cases e : n = m
      · subst e; simp at hm
        simp [show ¬ n < sl.length by omega]
      · simp [e]
  refine ⟨fun m hm hmn j hj c => ?_, fun m h hh => ?_⟩
  · rw [hlen] at hm
    rw [hget] at hmn
    have hmne : ¬ (m = n ∧ m < sl.length) := by
      intro hh; rw [if_pos hh] at hmn; simp at hmn
    rw [if_neg hmne] at hmn
    rw [List.length_append, List.length_singleton] at hj
    by_cases hjl : j < R.length
    · rw [getD_snoc_lt _ _ _ _ hjl]; exact hA m hm hmn j hjl c
    · have : j = R.length := by omega
      subst this; rw [getD_snoc, hc0]
      intro e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      exact hmne ⟨e.1.symm, hm⟩
  · rw [hget] at hh
    by_cases hmm : m = n ∧ m < sl.length
    · rw [if_pos hmm] at hh
      simp only [Option.some.injEq] at hh
      subst hh
      obtain ⟨rfl, _⟩ := hmm
      refine ⟨by omega, by simp, ⟨c0, ?_⟩, fun j hj c => ?_⟩
      · rw [getD_snoc, hc0]
      · rw [getD_snoc_lt _ _ _ _ hj]; exact hA m hn hnone j hj c
    · rw [if_neg hmm] at hh
      obtain ⟨h1, h2, ⟨c, h3⟩, h4⟩ := hB m h hh
      refine ⟨by omega, by simp; omega, ⟨c, by rw [getD_snoc_lt _ _ _ _ h2]; exact h3⟩, fun j hj c' => ?_⟩
      rw [getD_snoc_lt _ _ _ _ (by omega)]; exact h4 j hj c'

theorem deadInv_push {K : List CKey} {R : List Nat} (i : Nat) (d : Option Nat) (hd : DeadInv K R d)
    (hne : d = none → K.getD i none ≠ none) : DeadInv K (R ++ [i]) d := by
  cases d with
  | none =>
    simp only [DeadInv] at hd ⊢
    intro j hj
    rw [List.length_append, List.length_singleton] at hj
    by_cases hjl : j < R.length
    · rw [getD_snoc_lt _ _ _ _ hjl]; exact hd j hjl
    · have : j = R.length := by omega
      subst this; rw [getD_snoc]; exact hne rfl
  | some d =>
    simp only [DeadInv] at hd ⊢
    obtain ⟨d1, d2, d3⟩ := hd
    refine ⟨by simp; omega, ?_, fun j hj => ?_⟩
    · rw [getD_snoc_lt _ _ _ _ d1]; exact d2
    · rw [getD_snoc_lt _ _ _ _ (by omega)]; exact d3 j hj

/-- The scan predicate: the key of entry `r` is that of entry `i`. -/
def FP (K : List CKey) (i : Nat) (r : Nat) : Bool := ckeyEq (K.getD r none) (K.getD i none)

theorem findIdx?_first {K : List CKey} {R : List Nat} {i k : Nat} (hk : k < R.length)
    (hP : K.getD (R.getD k 0) none = K.getD i none)
    (hmin : ∀ j, j < k → K.getD (R.getD j 0) none ≠ K.getD i none) :
    R.findIdx? (FP K i) = some k := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hk, ?_, fun j hj hc => ?_⟩
  · simp only [FP]; rw [← List.getD_eq_getElem R 0 hk]; exact (ckeyEq_iff' _ _).2 hP
  · simp only [FP] at hc
    have := (ckeyEq_iff' _ _).1 hc
    rw [← List.getD_eq_getElem R 0 (by omega)] at this
    exact hmin j hj this

theorem findIdx?_none' {K : List CKey} {R : List Nat} {i : Nat}
    (hP : ∀ j, j < R.length → K.getD (R.getD j 0) none ≠ K.getD i none) :
    R.findIdx? (FP K i) = none := by
  rw [List.findIdx?_eq_none_iff]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  by_contra hc
  simp only [FP] at hc
  have := (ckeyEq_iff' _ _).1 (by simpa using hc)
  rw [← List.getD_eq_getElem R 0 hj] at this
  exact hP j hj this

theorem class_of_spec {canon canon' code idx idx' sts ins} (g : GC canon code idx sts canon' idx' ins)
    {i : Usize} (hi : i.val < ins.length) {reps : alloc.vec.Vec Usize}
    (hR : ∀ r ∈ reps.val.map (·.val), r < ins.length) {slot : alloc.vec.Vec (Option Usize)}
    {dead : Option Usize}
    (hslot : SlotInv (GC.K canon' code idx' ins) (reps.val.map (·.val)) (slotL slot))
    (hdead : DeadInv (GC.K canon' code idx' ins) (reps.val.map (·.val)) (dead.map (·.val)))
    {k slot1 dead1}
    (h : cedarc_kernel.classes.class_of canon code idx sts i reps slot dead = ok (k, slot1, dead1)) :
    slot1.val.length = slot.val.length ∧
    (((reps.val.map (·.val)).findIdx? (FP (GC.K canon' code idx' ins) i.val) = some k.val ∧
        slot1 = slot ∧ dead1 = dead) ∨
    ((reps.val.map (·.val)).findIdx? (FP (GC.K canon' code idx' ins) i.val) = none ∧
        k.val = reps.val.length ∧
        SlotInv (GC.K canon' code idx' ins) (reps.val.map (·.val) ++ [i.val]) (slotL slot1) ∧
        DeadInv (GC.K canon' code idx' ins) (reps.val.map (·.val) ++ [i.val]) (dead1.map (·.val)))) := by
  have hsl := g.hs.length_eq
  have hlenR : (reps.val.map (·.val)).length = reps.val.length := by simp
  unfold cedarc_kernel.classes.class_of at h
  obtain ⟨st, hst, h1⟩ := bind_eq_ok h
  obtain ⟨hi', rfl⟩ := index_eq_ok hst
  have e := forall₂_get g.hs i.val hi' hi
  have hKi := keysI_getD (canon'.getD code.val []) ins idx' g.hl i.val hi
  rw [List.getD_eq_getElem ins none hi] at hKi
  change (GC.K canon' code idx' ins).getD i.val none = _ at hKi
  generalize hs0 : sts.val[i.val] = st0 at e h1
  generalize hi0 : ins[i.val] = s0 at e hKi
  cases st0 with
  | Dead =>
    cases s0 with
    | some _ => exact e.elim
    | none =>
      simp only [Option.map_none] at hKi
      cases dead with
      | none =>
        simp only [Result.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl, rfl⟩ := h1
        have hv := vec_len_val reps
        refine ⟨rfl, Or.inr ⟨findIdx?_none' (fun j hj => ?_), hv, ?_, ?_⟩⟩
        · rw [hKi]; exact hdead j hj
        · refine slotInv_push i.val hslot (fun n _ _ c => ?_)
          rw [hKi]; simp
        · simp only [Option.map_some]
          refine ⟨by simp [hv], ?_, fun j hj => ?_⟩
          · rw [hv, ← hlenR, getD_snoc, hKi]
          · rw [getD_snoc_lt _ _ _ _ (by simpa [hv] using hj)]
            exact hdead j (by simpa [hv] using hj)
      | some d =>
        simp only [Result.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl, rfl⟩ := h1
        obtain ⟨hd1, hd2, hd3⟩ := hdead
        refine ⟨rfl, Or.inl ⟨findIdx?_first hd1 (by rw [hd2, hKi]) (fun j hj => by rw [hKi]; exact hd3 j hj), rfl, rfl⟩⟩
  | Live y cs =>
    cases s0 with
    | none => exact e.elim
    | some p =>
      obtain ⟨y', c'⟩ := p
      simp only [RInK] at e
      simp only [Option.map_some] at hKi
      obtain ⟨i2, hi2, h2⟩ := bind_eq_ok h1
      obtain ⟨n, hn, h3⟩ := bind_eq_ok h2
      obtain ⟨⟨hit, fresh⟩, hhit, h4⟩ := bind_eq_ok h3
      have v2 := get0_val hi2
      rw [g.hidx] at v2
      have v3 := canon_at_val g.hc hn
      have hnv : n.val = (canon'.getD code.val []).getD (idx'.getD i.val 0) 0 := by rw [v3, v2]
      have hKi' : (GC.K canon' code idx' ins).getD i.val none = some (n.val, c') := by rw [hKi, hnv]
      have fh := find_hit_spec g hR hslot e hhit
      simp only at fh
      obtain ⟨fh1, fh2, fh3⟩ := fh
      clear h h1 h2 h3 hst
      rcases Option.eq_none_or_eq_some hit with hh | ⟨kk, hh⟩
      swap
      · rw [hh] at h4
        change ok (kk, slot, dead) = ok (k, slot1, dead1) at h4
        simp only [Result.ok.injEq, Prod.mk.injEq] at h4
        obtain ⟨e1, e2, e3⟩ := h4
        subst e1 e2 e3
        obtain ⟨a1, a2, a3⟩ := fh2 kk hh
        refine ⟨rfl, Or.inl ⟨findIdx?_first (by simpa using a1) (by rw [a2, hKi']) (fun j hj => ?_), rfl, rfl⟩⟩
        rw [hKi']; exact a3 j hj
      · rw [hh] at h4
        have a1 := fh1 hh
        change (do
          let slot1 ← (if fresh = true then
              (if n < alloc.vec.Vec.len slot then do
                let (_, index_mut_back) ← alloc.vec.Vec.index_mut
                  (core.slice.index.SliceIndexUsizeSlice (Option Usize)) slot n
                ok (index_mut_back (some (alloc.vec.Vec.len reps)))
              else ok slot)
            else ok slot)
          ok (alloc.vec.Vec.len reps, slot1, dead)) = ok (k, slot1, dead1) at h4
        obtain ⟨slot1', hs1, h5⟩ := bind_eq_ok h4
        simp only [Result.ok.injEq, Prod.mk.injEq] at h5
        obtain ⟨rfl, rfl, rfl⟩ := h5
        have hv := vec_len_val reps
        have hnone : (reps.val.map (·.val)).findIdx? (FP (GC.K canon' code idx' ins) i.val) = none :=
          findIdx?_none' (fun j hj => by rw [hKi']; exact a1 j (by simpa using hj))
        have hdead' : DeadInv (GC.K canon' code idx' ins) (reps.val.map (·.val) ++ [i.val])
            (dead.map (·.val)) :=
          deadInv_push i.val _ hdead (fun _ => by rw [hKi']; simp)
        by_cases hf : fresh = true
        · obtain ⟨hn1, hn2⟩ := fh3.1 hf
          rw [hf] at hs1
          simp only [↓reduceIte] at hs1
          have hn1' : n.val < slot.val.length := by simpa [slotL] using hn1
          rw [if_pos (by rw [usize_lt_len]; exact hn1')] at hs1
          obtain ⟨⟨_, back⟩, hm, h6⟩ := bind_eq_ok hs1
          change ok (back (some (alloc.vec.Vec.len reps))) = ok slot1' at h6
          simp only [Result.ok.injEq] at h6
          subst h6
          obtain ⟨_, _, hback⟩ := index_mut_eq_ok hm
          have hsl1 : slotL (back (some (alloc.vec.Vec.len reps))) =
              (slotL slot).set n.val (some (reps.val.map (·.val)).length) := by
            simp only [slotL, hback, List.map_set, Option.map_some, hv, hlenR]
          refine ⟨by rw [hback]; simp, Or.inr ⟨hnone, by simpa using hv, ?_, hdead'⟩⟩
          rw [hsl1]
          exact slotInv_set i.val n.val hslot hn1 hn2 ⟨c', hKi'⟩
        · have hf' : fresh = false := by simpa using hf
          rw [hf'] at hs1
          simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hs1
          subst hs1
          refine ⟨rfl, Or.inr ⟨hnone, by simpa using hv, ?_, hdead'⟩⟩
          refine slotInv_push i.val hslot (fun m hm hmn c hc => ?_)
          rw [hKi'] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, _⟩ := hc
          exact hf (fh3.2 ⟨hm, hmn⟩)

theorem ffFold_reps_lt (K : List CKey) (i : Nat) (hi : i ≤ K.length) :
    ∀ r ∈ (ffFold K i).1, r < i := by
  intro r hr
  rw [(ffFold_inv K i hi).1] at hr
  exact List.mem_range.1 (List.mem_filter.1 hr).1

theorem ffFold_succ_len (K : List CKey) (i : Nat) : (ffFold K i).2.length = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [ffFold, ffStep]
    split <;> simp [ih]

theorem gff_loop_spec {canon canon' code idx idx' sts ins} (g : GC canon code idx sts canon' idx' ins) :
    ∀ (m : Nat) (i : Usize) (slot : alloc.vec.Vec (Option Usize)) (reps own : alloc.vec.Vec Usize)
      (dead : Option Usize) r, ins.length - i.val = m → i.val ≤ ins.length →
      reps.val.map (·.val) = (ffFold (GC.K canon' code idx' ins) i.val).1 →
      own.val.map (·.val) = (ffFold (GC.K canon' code idx' ins) i.val).2 →
      SlotInv (GC.K canon' code idx' ins) (reps.val.map (·.val)) (slotL slot) →
      DeadInv (GC.K canon' code idx' ins) (reps.val.map (·.val)) (dead.map (·.val)) →
      cedarc_kernel.classes.group_first_fit_loop1 canon idx sts code slot reps own dead i = ok r →
      r.1.val.map (·.val) = (ffFold (GC.K canon' code idx' ins) ins.length).1 ∧
      r.2.val.map (·.val) = (ffFold (GC.K canon' code idx' ins) ins.length).2 := by
  have hsl := g.hs.length_eq
  have hKl : (GC.K canon' code idx' ins).length = ins.length := keysI_len _ _ _ g.hl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro i slot reps own dead r hm hile hreps hown hslot hdead h
  rw [cedarc_kernel.classes.group_first_fit_loop1.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hiI : i.val < ins.length := by omega
    obtain ⟨⟨k, slot1, dead1⟩, hc, h1⟩ := bind_eq_ok h
    obtain ⟨own1, ho1, h2⟩ := bind_eq_ok h1
    obtain ⟨reps1, hr1, h3⟩ := bind_eq_ok h2
    obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
    have hi3v := add1_eq_ok hi3
    have hR : ∀ r ∈ reps.val.map (·.val), r < ins.length := by
      intro r hr; rw [hreps] at hr
      have := ffFold_reps_lt _ i.val (by omega) r hr; omega
    have hlenR : (reps.val.map (·.val)).length = reps.val.length := by simp
    obtain ⟨_, hcase⟩ := class_of_spec g hiI hR hslot hdead hc
    have hstep : ffFold (GC.K canon' code idx' ins) (i.val + 1) =
        ffStep (GC.K canon' code idx' ins) (ffFold (GC.K canon' code idx' ins) i.val) i.val := rfl
    rcases hcase with ⟨hf, e1, e2⟩ | ⟨hf, hk, hs1, hd1⟩
    · subst e1 e2
      have hf' : (ffFold (GC.K canon' code idx' ins) i.val).1.findIdx?
          (fun r => ckeyEq ((GC.K canon' code idx' ins).getD r none)
            ((GC.K canon' code idx' ins).getD i.val none)) = some k.val := by rw [← hreps]; exact hf
      have hst : ffFold (GC.K canon' code idx' ins) (i.val + 1) =
          ((ffFold (GC.K canon' code idx' ins) i.val).1,
            (ffFold (GC.K canon' code idx' ins) i.val).2 ++ [k.val]) := by
        show ffStep _ _ _ = _; unfold ffStep; rw [hf']
      have hklt : k.val < reps.val.length := by
        have := (List.findIdx?_eq_some_iff_findIdx_eq.1 hf).1; simpa using this
      have hne : ¬ k = alloc.vec.Vec.len reps := by
        intro e; have := congrArg UScalar.val e; rw [vec_len_val] at this; omega
      rw [if_neg hne] at hr1
      simp only [Result.ok.injEq] at hr1; subst hr1
      refine ihm (ins.length - i3.val) (by omega) i3 slot1 reps own1 dead1 r rfl (by omega) ?_ ?_ hslot hdead h4
      · rw [hi3v, hst]; exact hreps
      · rw [hi3v, hst, push_eq_ok ho1, List.map_append, hown]; rfl
    · have hf' : (ffFold (GC.K canon' code idx' ins) i.val).1.findIdx?
          (fun r => ckeyEq ((GC.K canon' code idx' ins).getD r none)
            ((GC.K canon' code idx' ins).getD i.val none)) = none := by rw [← hreps]; exact hf
      have hst : ffFold (GC.K canon' code idx' ins) (i.val + 1) =
          ((ffFold (GC.K canon' code idx' ins) i.val).1 ++ [i.val],
            (ffFold (GC.K canon' code idx' ins) i.val).2 ++ [(ffFold (GC.K canon' code idx' ins) i.val).1.length]) := by
        show ffStep _ _ _ = _; unfold ffStep; rw [hf']
      have heq : k = alloc.vec.Vec.len reps := by
        apply UScalar.eq_of_val_eq; rw [hk, vec_len_val]
      rw [if_pos heq] at hr1
      refine ihm (ins.length - i3.val) (by omega) i3 slot1 reps1 own1 dead1 r rfl (by omega) ?_ ?_ ?_ ?_ h4
      · rw [hi3v, hst, push_eq_ok hr1, List.map_append, hreps]; rfl
      · rw [hi3v, hst, push_eq_ok ho1, List.map_append, hown, ← hreps, hlenR, ← hk]; rfl
      · rw [push_eq_ok hr1, List.map_append]; exact hs1
      · rw [push_eq_ok hr1, List.map_append]; exact hd1
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h; subst h
    have : i.val = ins.length := by omega
    rw [this] at hreps hown
    exact ⟨hreps, hown⟩

theorem gff_loop0_spec (ns : Usize) :
    ∀ (m : Nat) (s : Usize) (slot : alloc.vec.Vec (Option Usize)) r, ns.val - s.val = m →
      (∀ x ∈ slot.val, x = none) →
      cedarc_kernel.classes.group_first_fit_loop0 ns slot s = ok r → ∀ x ∈ r.val, x = none := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro s slot r hm hall h
  rw [cedarc_kernel.classes.group_first_fit_loop0.eq_1] at h
  split at h
  · rename_i hs
    rw [UScalar.lt_equiv] at hs
    obtain ⟨slot1, hp, h1⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
    have := add1_eq_ok hs1
    refine ihm (ns.val - s1.val) (by omega) s1 slot1 r rfl ?_ h2
    rw [push_eq_ok hp]
    intro x hx
    rcases List.mem_append.1 hx with h' | h'
    · exact hall x h'
    · simpa using h'
  · simp only [Result.ok.injEq] at h; subst h; exact hall

theorem slotInv_empty (K : List CKey) {sl : List (Option Nat)} (h : ∀ x ∈ sl, x = none) :
    SlotInv K [] sl := by
  have hn : ∀ n, sl.getD n none = none := by
    intro n
    by_cases hn : n < sl.length
    · rw [List.getD_eq_getElem _ _ hn]; exact h _ (List.getElem_mem hn)
    · exact List.getD_eq_default _ _ (by omega)
  refine ⟨fun n _ _ j hj => by simp at hj, fun n hh e => ?_⟩
  rw [hn] at e; simp at e

/-- `group_first_fit` is `groupFirstFit` of the keys of the entries (`keysOf`), with the canon
    numbers of the row of `vs`. -/
theorem group_first_fit_rel {canon : alloc.vec.Vec (alloc.vec.Vec Usize)} {canon' : List (List Nat)}
    (hc : RCanon canon canon') {vs : cedarc_kernel.classes.VarSet} {nenv : Usize}
    {idx : alloc.vec.Vec Usize} {idx' : List Nat} (hidx : idx.val.map (·.val) = idx')
    {sts : alloc.vec.Vec cedarc_kernel.types.In} {sts' : List (AIn Expr)}
    (hs : List.Forall₂ RInK sts.val (sts'.map (·.2))) (hl : idx'.length = sts'.length) {r}
    (h : cedarc_kernel.classes.group_first_fit vs canon nenv idx sts = ok r) :
    r.1.val.map (·.val) = (groupFirstFit (keysOf (canonRow canon' (absVS vs)) sts' idx')).1 ∧
    r.2.val.map (·.val) = (groupFirstFit (keysOf (canonRow canon' (absVS vs)) sts' idx')).2 := by
  unfold cedarc_kernel.classes.group_first_fit at h
  obtain ⟨code, hcode, h1⟩ := bind_eq_ok h
  obtain ⟨ns, hns, h2⟩ := bind_eq_ok h1
  obtain ⟨slot1, hsl1, h3⟩ := bind_eq_ok h2
  have g : GC canon code idx sts canon' idx' (sts'.map (·.2)) :=
    ⟨hc, hidx, hs, by simpa using hl⟩
  have hK : GC.K canon' code idx' (sts'.map (·.2)) = keysOf (canonRow canon' (absVS vs)) sts' idx' := by
    rw [keysOf_eq_keysI, GC.K, canonRow, vs_code_abs vs hcode]
  have hKl : (GC.K canon' code idx' (sts'.map (·.2))).length = (sts'.map (·.2)).length :=
    keysI_len _ _ _ (by simpa using hl)
  have hall := gff_loop0_spec ns _ 0#usize _ slot1 rfl
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) hsl1
  have hsi : SlotInv (GC.K canon' code idx' (sts'.map (·.2))) [] (slotL slot1) :=
    slotInv_empty _ (by
      intro x hx; simp only [slotL, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx; rw [hall y hy]; rfl)
  have e0 : ((alloc.vec.Vec.with_capacity Usize (alloc.vec.Vec.len sts)).val.map (·.val) : List Nat) = [] := by
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  have := gff_loop_spec g _ 0#usize slot1 _ _ none r rfl (by simp) (by rw [e0]; rfl) (by rw [e0]; rfl)
    (by rw [e0]; exact hsi) (by rw [e0]; simp [DeadInv]) h3
  rw [← hKl, ffFold_eq, hK] at this
  exact this


/-! ### `subst_vt` -/

section
open cedarc_kernel.clone cedarc_kernel.subst



theorem union_action (a b : Cedarc.Merged.VarSet) :
    (a.union b).action = (a.action || b.action) := rfl

theorem varsOfList_action_cons (x : Expr) (xs : List Expr) :
    (varsOfList (x :: xs)).action = ((varsOf x).action || (varsOfList xs).action) := rfl

/-- Without an `action` variable, `substituteAction` keeps the expression. -/
theorem mapOnVars_noact_n (u : EntityUID) : ∀ (n : Nat) (x : cedarc_kernel.types.Expr), esz x < n →
    ∀ {x' : Expr}, RExpr x x' → (varsOf x').action = false → mapOnVars (substF u) x' = x'
  | 0, _, h, _, _, _ => by omega
  | n + 1, x, hn, x', hx, ha => by
    cases x <;> cases x' <;> simp only [RExpr] at hx <;> simp only [esz] at hn
    case Lit.lit p p' => simp [mapOnVars]
    case Var.var v v' =>
      subst hx; cases v <;> simp_all [varsOf, absVar, mapOnVars, substF]
    case Ite.ite a b c a' b' c' =>
      simp only [varsOf, union_action, Bool.or_eq_false_iff] at ha
      simp only [mapOnVars, mapOnVars_noact_n u n a (by omega) hx.1 ha.1.1,
        mapOnVars_noact_n u n b (by omega) hx.2.1 ha.1.2, mapOnVars_noact_n u n c (by omega) hx.2.2 ha.2]
    case And.and a b a' b' =>
      simp only [varsOf, union_action, Bool.or_eq_false_iff] at ha
      simp only [mapOnVars, mapOnVars_noact_n u n a (by omega) hx.1 ha.1,
        mapOnVars_noact_n u n b (by omega) hx.2 ha.2]
    case Or.or a b a' b' =>
      simp only [varsOf, union_action, Bool.or_eq_false_iff] at ha
      simp only [mapOnVars, mapOnVars_noact_n u n a (by omega) hx.1 ha.1,
        mapOnVars_noact_n u n b (by omega) hx.2 ha.2]
    case UnaryApp.unaryApp o a o' a' =>
      simp only [varsOf] at ha
      simp only [mapOnVars, mapOnVars_noact_n u n a (by omega) hx.2 ha]
    case BinaryApp.binaryApp o a b o' a' b' =>
      simp only [varsOf, union_action, Bool.or_eq_false_iff] at ha
      simp only [mapOnVars, mapOnVars_noact_n u n a (by omega) hx.2.1 ha.1,
        mapOnVars_noact_n u n b (by omega) hx.2.2 ha.2]
    case GetAttr.getAttr a s a' s' =>
      simp only [varsOf] at ha
      simp only [mapOnVars, mapOnVars_noact_n u n a (by omega) hx.1 ha]
    case HasAttr.hasAttr a s a' s' =>
      simp only [varsOf] at ha
      simp only [mapOnVars, mapOnVars_noact_n u n a (by omega) hx.1 ha]
    case ExtHasAttr.extHasAttr a s l a' s' l' =>
      simp only [varsOf] at ha
      simp only [mapOnVars, mapOnVars_noact_n u n a (by omega) hx.1 ha]
    case Set.set xs xs' =>
      simp only [varsOf] at ha
      simp only [mapOnVars, List.map₁_eq_map (mapOnVars (substF u))]
      congr 1
      exact list_noact n (mapOnVars_noact_n u n) xs (by omega) hx ha
    case Call.call f xs f' xs' =>
      simp only [varsOf] at ha
      simp only [mapOnVars, List.map₁_eq_map (mapOnVars (substF u))]
      congr 1
      exact list_noact n (mapOnVars_noact_n u n) xs (by omega) hx.2 ha
    case Record.record axs axs' =>
      simp only [varsOf] at ha
      simp only [mapOnVars, List.map₂_eq_map_snd (mapOnVars (substF u))]
      congr 1
      exact rec_noact n (mapOnVars_noact_n u n) axs (by omega) hx ha
where
  list_noact (n : Nat) (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n →
      ∀ {x' : Expr}, RExpr x x' → (varsOf x').action = false → mapOnVars (substF u) x' = x')
      (xs : alloc.vec.Vec cedarc_kernel.types.Expr) (hn : evsz xs < n) {xs' : List Expr}
      (hx : RExprs xs.val xs') (ha : (varsOfList xs').action = false) :
      xs'.map (mapOnVars (substF u)) = xs' := by
    rw [RExprs_iff] at hx
    have key : ∀ (l : List cedarc_kernel.types.Expr) (l' : List Expr), List.Forall₂ RExpr l l' →
        (∀ y ∈ l, esz y < n) → (varsOfList l').action = false → l'.map (mapOnVars (substF u)) = l' := by
      intro l l' h
      induction h with
      | nil => intro _ _; rfl
      | cons hxy _ ihl =>
        intro hsz ha'
        rw [varsOfList_action_cons, Bool.or_eq_false_iff] at ha'
        simp only [List.map_cons]
        rw [ih _ (hsz _ List.mem_cons_self) hxy ha'.1,
          ihl (fun y hy => hsz y (List.mem_cons_of_mem _ hy)) ha'.2]
    exact key _ _ hx (fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
      have := evsz_get xs j hj; omega) ha
  rec_noact (n : Nat) (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n →
      ∀ {x' : Expr}, RExpr x x' → (varsOf x').action = false → mapOnVars (substF u) x' = x')
      (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr)) (hn : avsz axs < n)
      {axs' : List (Attr × Expr)} (hx : RAttrExprs axs.val axs') (ha : (varsOfRec axs').action = false) :
      axs'.map (fun (a, x) => (a, mapOnVars (substF u) x)) = axs' := by
    rw [RAttrExprs_iff] at hx
    have key : ∀ (l : List (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr)) (l' : List (Attr × Expr)),
        List.Forall₂ RAttrExpr l l' → (∀ y ∈ l, esz y.2 < n) → (varsOfRec l').action = false →
        l'.map (fun (a, x) => (a, mapOnVars (substF u) x)) = l' := by
      intro l l' h
      induction h with
      | nil => intro _ _; rfl
      | @cons p p' _ _ hxy _ ihl =>
        intro hsz ha'
        obtain ⟨a', x'⟩ := p'
        simp only [varsOfRec, union_action, Bool.or_eq_false_iff] at ha'
        simp only [List.map_cons]
        rw [ih _ (hsz _ List.mem_cons_self) hxy.2 ha'.1,
          ihl (fun y hy => hsz y (List.mem_cons_of_mem _ hy)) ha'.2]
    exact key _ _ hx (fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
      have := avsz_get axs j hj; omega) ha

theorem vt_at_eq {vts : alloc.vec.Vec cedarc_kernel.classes.VTree} {k : Usize}
    {leaf r : cedarc_kernel.classes.VTree} (hk : k.val < vts.val.length)
    (h : cedarc_kernel.classes.vt_at vts k leaf = ok r) : r = vts.val[k.val] := by
  unfold cedarc_kernel.classes.vt_at at h
  dsimp only at h
  rw [if_pos (by rw [usize_lt_len]; exact hk)] at h
  obtain ⟨_, rfl⟩ := index_eq_ok h; rfl

theorem vt_kid_eq {vt : cedarc_kernel.classes.VTree} {l : List cedarc_kernel.classes.VTree}
    (hl : vt.kids.val = l) {k : Usize} (hk : k.val < l.length) {leaf r}
    (h : cedarc_kernel.classes.vt_kid vt k leaf = ok r) : r = l[k.val] := by
  unfold cedarc_kernel.classes.vt_kid at h
  have := vt_at_eq (by rw [hl]; exact hk) h
  subst this; simp [hl]

theorem leaf_ok {β : Type} {f : cedarc_kernel.classes.VTree → Aeneas.Std.Result β}
    {y : β} (h : (do let vs ← cedarc_kernel.classes.vs_empty; let leaf ← cedarc_kernel.classes.vt_leaf vs; f leaf) = ok y) :
    f (cedarc_kernel.classes.VTree.mk ⟨false, false, false, false⟩ (alloc.vec.Vec.new _)) = ok y := by
  simpa [cedarc_kernel.classes.vs_empty, cedarc_kernel.classes.vt_leaf] using h

theorem sub_action_list_vt_rel {uid : cedarc_kernel.types.Uid} {u : EntityUID} (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' →
      ∀ vt, RVT vt x' → ∀ o, sub_action_vt uid x vt = ok o → RExpr (o.getD x) (mapOnVars (substF u) x'))
    (xs : alloc.vec.Vec cedarc_kernel.types.Expr) (hn : evsz xs < n) {xs' : List Expr}
    (hx : RExprs xs.val xs') {vts : alloc.vec.Vec cedarc_kernel.classes.VTree}
    (hv : List.Forall₂ RVT vts.val xs') (o) (h : sub_action_list_vt uid xs vts = ok o) :
    RExprs (o.getD xs).val (xs'.map (mapOnVars (substF u))) := by
  rw [RExprs_iff] at hx ⊢
  rw [sub_action_list_vt.eq_1] at h
  replace h := leaf_ok h
  obtain ⟨⟨out1, any⟩, hl, h1⟩ := bind_eq_ok h
  obtain ⟨hF, hA⟩ := ch_loop xs (xs'.map (mapOnVars (substF u))) (by simp [hx.length_eq])
    RExpr (sub_action_list_vt_loop uid xs vts _) (by
    intro out any i r h
    rw [sub_action_list_vt_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv1, h1'⟩ := bind_eq_ok h1
      obtain ⟨o, ho, h2⟩ := bind_eq_ok h1'
      obtain ⟨⟨out2, any2⟩, hm, h3⟩ := bind_eq_ok h2
      obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
      obtain ⟨_, rfl⟩ := index_eq_ok he
      have hlt' : i.val < xs'.length := by rw [← hx.length_eq]; exact hi
      have hvl : i.val < vts.val.length := by rw [hv.length_eq]; exact hlt'
      obtain rfl := vt_at_eq hvl hv1
      have hmain := ih xs.val[i.val] (by have := evsz_get xs i.val hi; omega)
        (by simpa using hx.get hi hlt') _ (forall₂_get hv i.val hvl hlt') o ho
      refine Or.inl ⟨hi, ?_⟩
      cases o with
      | none =>
        simp only at hm
        obtain ⟨e1, he1, hm2⟩ := bind_eq_ok hm
        obtain ⟨out3, ho3, hm3⟩ := bind_eq_ok hm2
        simp only [Result.ok.injEq, Prod.mk.injEq] at hm3
        obtain ⟨rfl, rfl⟩ := hm3
        obtain rfl := clone_expr_ok _ _ he1
        refine ⟨_, false, out3, i2, ?_, fun _ => rfl, push_eq_ok ho3, add1_eq_ok hi2, ?_⟩
        · simpa using hmain
        · simpa using h4
      | some e1 =>
        simp only [Result.ok.injEq, Prod.mk.injEq] at hm
        obtain ⟨out3, ho3, hm3⟩ := bind_eq_ok hm
        simp only [Result.ok.injEq, Prod.mk.injEq] at hm3
        obtain ⟨rfl, rfl⟩ := hm3
        refine ⟨e1, true, out3, i2, ?_, fun h => by simp at h, push_eq_ok ho3, add1_eq_ok hi2, ?_⟩
        · simpa using hmain
        · simpa using h4
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ _ hl
  simp only at hF hA
  change (if any = true then ok (some out1) else ok none) = ok _ at h1
  by_cases hany : any = true
  · rw [if_pos hany] at h1
    simp only [Result.ok.injEq] at h1; subst h1
    exact hF
  · rw [if_neg hany] at h1
    simp only [Result.ok.injEq] at h1; subst h1
    obtain rfl : out1 = xs := hA (by simpa using hany)
    exact hF

theorem sub_action_rec_vt_rel {uid : cedarc_kernel.types.Uid} {u : EntityUID} (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' →
      ∀ vt, RVT vt x' → ∀ o, sub_action_vt uid x vt = ok o → RExpr (o.getD x) (mapOnVars (substF u) x'))
    (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr)) (hn : avsz axs < n)
    {axs' : List (Attr × Expr)} (hx : RAttrExprs axs.val axs') {vts : alloc.vec.Vec cedarc_kernel.classes.VTree}
    (hv : List.Forall₂ (fun k (p : Attr × Expr) => RVT k p.2) vts.val axs') (o)
    (h : sub_action_rec_vt uid axs vts = ok o) :
    RAttrExprs (o.getD axs).val (axs'.map fun (a, x) => (a, mapOnVars (substF u) x)) := by
  rw [RAttrExprs_iff] at hx ⊢
  rw [sub_action_rec_vt.eq_1] at h
  replace h := leaf_ok h
  obtain ⟨⟨out1, any⟩, hl, h1⟩ := bind_eq_ok h
  obtain ⟨hF, hA⟩ := ch_loop axs (axs'.map fun (a, x) => (a, mapOnVars (substF u) x))
    (by simp [hx.length_eq]) RAttrExpr (sub_action_rec_vt_loop uid axs vts _) (by
    intro out any i r h
    rw [sub_action_rec_vt_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨p, hp, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hp
      obtain ⟨v, hv1, h1'⟩ := bind_eq_ok h1
      obtain ⟨o, ho, h2⟩ := bind_eq_ok h1'
      obtain ⟨⟨out2, any2⟩, hm, h3⟩ := bind_eq_ok h2
      obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
      have hlt' : i.val < axs'.length := by rw [← hx.length_eq]; exact hi
      have hvl : i.val < vts.val.length := by rw [hv.length_eq]; exact hlt'
      obtain rfl := vt_at_eq hvl hv1
      have hR := hx.get hi hlt'
      simp only [List.get_eq_getElem] at hR
      have hmain := ih axs.val[i.val].2 (by have := avsz_get axs i.val hi; omega) hR.2 _
        (forall₂_get hv i.val hvl hlt') o ho
      refine Or.inl ⟨hi, ?_⟩
      cases o with
      | none =>
        simp only at hm
        obtain ⟨v1, hv1', hm2⟩ := bind_eq_ok hm
        obtain ⟨e1, he1, hm3⟩ := bind_eq_ok hm2
        obtain ⟨out3, ho3, hm4⟩ := bind_eq_ok hm3
        simp only [Result.ok.injEq, Prod.mk.injEq] at hm4
        obtain ⟨rfl, rfl⟩ := hm4
        obtain rfl := clone_bytes_ok _ _ hv1'
        obtain rfl := clone_expr_ok _ _ he1
        refine ⟨_, false, out3, i2, ?_, fun _ => rfl, push_eq_ok ho3, add1_eq_ok hi2, ?_⟩
        · simp only [List.getElem_map]; exact ⟨hR.1, by simpa using hmain⟩
        · simpa using h4
      | some e1 =>
        simp only at hm
        obtain ⟨v1, hv1', hm2⟩ := bind_eq_ok hm
        obtain ⟨out3, ho3, hm3⟩ := bind_eq_ok hm2
        simp only [Result.ok.injEq, Prod.mk.injEq] at hm3
        obtain ⟨rfl, rfl⟩ := hm3
        obtain rfl := clone_bytes_ok _ _ hv1'
        refine ⟨_, true, out3, i2, ?_, fun h => by simp at h, push_eq_ok ho3, add1_eq_ok hi2, ?_⟩
        · simp only [List.getElem_map]; exact ⟨hR.1, by simpa using hmain⟩
        · simpa using h4
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ _ hl
  simp only at hF hA
  change (if any = true then ok (some out1) else ok none) = ok _ at h1
  by_cases hany : any = true
  · rw [if_pos hany] at h1
    simp only [Result.ok.injEq] at h1; subst h1
    exact hF
  · rw [if_neg hany] at h1
    simp only [Result.ok.injEq] at h1; subst h1
    obtain rfl : out1 = axs := hA (by simpa using hany)
    exact hF

theorem vt_kid0 {vt : cedarc_kernel.classes.VTree} {l : List cedarc_kernel.classes.VTree} {a}
    (hl : vt.kids.val = a :: l) {leaf r} (h : cedarc_kernel.classes.vt_kid vt 0#usize leaf = ok r) : r = a := by
  have := vt_kid_eq hl (k := 0#usize) (by simp) h; simpa using this

theorem vt_kid1 {vt : cedarc_kernel.classes.VTree} {l : List cedarc_kernel.classes.VTree} {a b}
    (hl : vt.kids.val = a :: b :: l) {leaf r} (h : cedarc_kernel.classes.vt_kid vt 1#usize leaf = ok r) : r = b := by
  have := vt_kid_eq hl (k := 1#usize) (by simp) h; simpa using this

theorem vt_kid2 {vt : cedarc_kernel.classes.VTree} {l : List cedarc_kernel.classes.VTree} {a b c}
    (hl : vt.kids.val = a :: b :: c :: l) {leaf r} (h : cedarc_kernel.classes.vt_kid vt 2#usize leaf = ok r) :
    r = c := by
  have := vt_kid_eq hl (k := 2#usize) (by simp) h; simpa using this

theorem sub_action_vt_rel_n {uid : cedarc_kernel.types.Uid} {u : EntityUID} (hu : RUid uid u) :
    ∀ (n : Nat) (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' →
      ∀ vt, RVT vt x' → ∀ o, sub_action_vt uid x vt = ok o → RExpr (o.getD x) (mapOnVars (substF u) x')
  | 0, _, h, _, _, _, _, _, _ => by omega
  | n + 1, x, hn, x', hx, vt, hvt, o, h => by
    rw [sub_action_vt.eq_def] at h
    split at h
    case isFalse hact =>
      simp only [Result.ok.injEq] at h; subst h
      have ha : (varsOf x').action = false := by
        rw [← RVT_vs hvt]; simpa [absVS] using hact
      rw [mapOnVars_noact_n u (esz x + 1) x (by omega) hx ha]
      exact hx
    case isTrue hact =>
    replace h := leaf_ok h
    cases x <;> cases x' <;> simp only [RExpr] at hx <;> simp only [esz] at hn <;> simp only [RVT] at hvt
    case Lit.lit p p' =>
      simp only [Result.ok.injEq] at h; subst h
      simpa [mapOnVars, RExpr] using hx
    case Var.var v v' =>
      subst hx
      cases v
      · simp only [Result.ok.injEq] at h; subst h; simp [mapOnVars, substF, absVar, RExpr]
      · obtain ⟨e, he, h1⟩ := bind_eq_ok h
        simp only [Result.ok.injEq] at h1; subst h1
        simpa [mapOnVars] using subst_var_rel hu _ he
      · simp only [Result.ok.injEq] at h; subst h; simp [mapOnVars, substF, absVar, RExpr]
      · simp only [Result.ok.injEq] at h; subst h; simp [mapOnVars, substF, absVar, RExpr]
    case Ite.ite a b c a' b' c' =>
      obtain ⟨_, ka, kb, kc, hk, rka, rkb, rkc⟩ := hvt
      simp only [deref_bind] at h
      obtain ⟨va, hva, h0⟩ := bind_eq_ok h
      obtain ⟨ra, hra, h1⟩ := bind_eq_ok h0
      obtain ⟨vb, hvb, h1'⟩ := bind_eq_ok h1
      obtain ⟨rb, hrb, h2⟩ := bind_eq_ok h1'
      obtain ⟨vc, hvc, h2'⟩ := bind_eq_ok h2
      obtain ⟨rc, hrc, h3⟩ := bind_eq_ok h2'
      obtain ⟨t, ht, h4⟩ := bind_eq_ok h3
      obtain rfl := vt_kid0 hk hva
      obtain rfl := vt_kid1 hk hvb
      obtain rfl := vt_kid2 hk hvc
      obtain ⟨hn0, hs⟩ := rc3_spec ht
      have ea := sub_action_vt_rel_n hu n a (by omega) hx.1 _ rka _ hra
      have eb := sub_action_vt_rel_n hu n b (by omega) hx.2.1 _ rkb _ hrb
      have ec := sub_action_vt_rel_n hu n c (by omega) hx.2.2 _ rkc _ hrc
      cases t with
      | none =>
        obtain ⟨rfl, rfl, rfl⟩ := hn0 rfl
        simp only [Result.ok.injEq] at h4; subst h4
        simp only [Option.getD_none, mapOnVars, RExpr] at ea eb ec ⊢
        exact ⟨ea, eb, ec⟩
      | some p =>
        obtain ⟨a1, b1, c1⟩ := p
        have e := hs _ rfl
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        simp at h4; subst h4
        simp only [Option.getD_some, mapOnVars, RExpr]
        exact ⟨ea, eb, ec⟩
    case And.and a b a' b' =>
      obtain ⟨_, ka, kb, hk, rka, rkb⟩ := hvt
      simp only [deref_bind] at h
      obtain ⟨va, hva, h0⟩ := bind_eq_ok h
      obtain ⟨ra, hra, h1⟩ := bind_eq_ok h0
      obtain ⟨vb, hvb, h1'⟩ := bind_eq_ok h1
      obtain ⟨rb, hrb, h2⟩ := bind_eq_ok h1'
      obtain ⟨t, ht, h3⟩ := bind_eq_ok h2
      obtain rfl := vt_kid0 hk hva
      obtain rfl := vt_kid1 hk hvb
      obtain ⟨hn0, hs⟩ := rc2_spec ht
      have ea := sub_action_vt_rel_n hu n a (by omega) hx.1 _ rka _ hra
      have eb := sub_action_vt_rel_n hu n b (by omega) hx.2 _ rkb _ hrb
      cases t with
      | none =>
        obtain ⟨rfl, rfl⟩ := hn0 rfl
        simp only [Result.ok.injEq] at h3; subst h3
        simp only [Option.getD_none, mapOnVars, RExpr] at ea eb ⊢
        exact ⟨ea, eb⟩
      | some p =>
        obtain ⟨a1, b1⟩ := p
        have e := hs _ rfl
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp at h3; subst h3
        simp only [Option.getD_some, mapOnVars, RExpr]
        exact ⟨ea, eb⟩
    case Or.or a b a' b' =>
      obtain ⟨_, ka, kb, hk, rka, rkb⟩ := hvt
      simp only [deref_bind] at h
      obtain ⟨va, hva, h0⟩ := bind_eq_ok h
      obtain ⟨ra, hra, h1⟩ := bind_eq_ok h0
      obtain ⟨vb, hvb, h1'⟩ := bind_eq_ok h1
      obtain ⟨rb, hrb, h2⟩ := bind_eq_ok h1'
      obtain ⟨t, ht, h3⟩ := bind_eq_ok h2
      obtain rfl := vt_kid0 hk hva
      obtain rfl := vt_kid1 hk hvb
      obtain ⟨hn0, hs⟩ := rc2_spec ht
      have ea := sub_action_vt_rel_n hu n a (by omega) hx.1 _ rka _ hra
      have eb := sub_action_vt_rel_n hu n b (by omega) hx.2 _ rkb _ hrb
      cases t with
      | none =>
        obtain ⟨rfl, rfl⟩ := hn0 rfl
        simp only [Result.ok.injEq] at h3; subst h3
        simp only [Option.getD_none, mapOnVars, RExpr] at ea eb ⊢
        exact ⟨ea, eb⟩
      | some p =>
        obtain ⟨a1, b1⟩ := p
        have e := hs _ rfl
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp at h3; subst h3
        simp only [Option.getD_some, mapOnVars, RExpr]
        exact ⟨ea, eb⟩
    case UnaryApp.unaryApp o' a o'' a' =>
      obtain ⟨_, ka, hk, rka⟩ := hvt
      simp only [deref_bind] at h
      obtain ⟨va, hva, h0⟩ := bind_eq_ok h
      obtain ⟨ra, hra, h1⟩ := bind_eq_ok h0
      obtain rfl := vt_kid0 hk hva
      have ea := sub_action_vt_rel_n hu n a (by omega) hx.2 _ rka _ hra
      simp only [mapOnVars, RExpr]
      cases ra with
      | none =>
        simp only [Result.ok.injEq] at h1; subst h1; exact ⟨hx.1, ea⟩
      | some e1 =>
        simp only [rc_new_bind] at h1
        obtain ⟨uo, huo, h2⟩ := bind_eq_ok h1
        simp only [Result.ok.injEq] at h2; subst h2
        rw [clone_unary_op_ok _ _ huo]; exact ⟨hx.1, ea⟩
    case BinaryApp.binaryApp o' a b o'' a' b' =>
      obtain ⟨_, ka, kb, hk, rka, rkb⟩ := hvt
      simp only [deref_bind] at h
      obtain ⟨va, hva, h0⟩ := bind_eq_ok h
      obtain ⟨ra, hra, h1⟩ := bind_eq_ok h0
      obtain ⟨vb, hvb, h1'⟩ := bind_eq_ok h1
      obtain ⟨rb, hrb, h2⟩ := bind_eq_ok h1'
      obtain ⟨t, ht, h3⟩ := bind_eq_ok h2
      obtain rfl := vt_kid0 hk hva
      obtain rfl := vt_kid1 hk hvb
      obtain ⟨hn0, hs⟩ := rc2_spec ht
      have ea := sub_action_vt_rel_n hu n a (by omega) hx.2.1 _ rka _ hra
      have eb := sub_action_vt_rel_n hu n b (by omega) hx.2.2 _ rkb _ hrb
      cases t with
      | none =>
        obtain ⟨rfl, rfl⟩ := hn0 rfl
        simp only [Result.ok.injEq] at h3; subst h3
        simp only [Option.getD_none, mapOnVars, RExpr] at ea eb ⊢
        exact ⟨hx.1, ea, eb⟩
      | some p =>
        obtain ⟨a1, b1⟩ := p
        have e := hs _ rfl
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp only at h3
        obtain ⟨bo, hbo, h4⟩ := bind_eq_ok h3
        simp only [Result.ok.injEq] at h4; subst h4
        rw [clone_binary_op_ok _ _ hbo]
        simp only [Option.getD_some, mapOnVars, RExpr]
        exact ⟨hx.1, ea, eb⟩
    case GetAttr.getAttr a s a' s' =>
      obtain ⟨_, ka, hk, rka⟩ := hvt
      simp only [deref_bind] at h
      obtain ⟨va, hva, h0⟩ := bind_eq_ok h
      obtain ⟨ra, hra, h1⟩ := bind_eq_ok h0
      obtain rfl := vt_kid0 hk hva
      have ea := sub_action_vt_rel_n hu n a (by omega) hx.1 _ rka _ hra
      simp only [mapOnVars, RExpr]
      cases ra with
      | none => simp only [Result.ok.injEq] at h1; subst h1; exact ⟨ea, hx.2⟩
      | some e1 =>
        simp only [rc_new_bind] at h1
        obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
        simp only [Result.ok.injEq] at h2; subst h2
        rw [clone_bytes_ok _ _ hv]; exact ⟨ea, hx.2⟩
    case HasAttr.hasAttr a s a' s' =>
      obtain ⟨_, ka, hk, rka⟩ := hvt
      simp only [deref_bind] at h
      obtain ⟨va, hva, h0⟩ := bind_eq_ok h
      obtain ⟨ra, hra, h1⟩ := bind_eq_ok h0
      obtain rfl := vt_kid0 hk hva
      have ea := sub_action_vt_rel_n hu n a (by omega) hx.1 _ rka _ hra
      simp only [mapOnVars, RExpr]
      cases ra with
      | none => simp only [Result.ok.injEq] at h1; subst h1; exact ⟨ea, hx.2⟩
      | some e1 =>
        simp only [rc_new_bind] at h1
        obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
        simp only [Result.ok.injEq] at h2; subst h2
        rw [clone_bytes_ok _ _ hv]; exact ⟨ea, hx.2⟩
    case ExtHasAttr.extHasAttr a s l a' s' l' =>
      obtain ⟨_, ka, hk, rka⟩ := hvt
      simp only [deref_bind] at h
      obtain ⟨va, hva, h0⟩ := bind_eq_ok h
      obtain ⟨ra, hra, h1⟩ := bind_eq_ok h0
      obtain rfl := vt_kid0 hk hva
      have ea := sub_action_vt_rel_n hu n a (by omega) hx.1 _ rka _ hra
      simp only [mapOnVars, RExpr]
      cases ra with
      | none => simp only [Result.ok.injEq] at h1; subst h1; exact ⟨ea, hx.2.1, hx.2.2⟩
      | some e1 =>
        simp only [rc_new_bind] at h1
        obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
        obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
        simp only [Result.ok.injEq] at h3; subst h3
        rw [clone_bytes_ok _ _ hv, clone_path_ok _ _ hv1]; exact ⟨ea, hx.2.1, hx.2.2⟩
    case Set.set xs xs' =>
      obtain ⟨_, hk⟩ := hvt
      obtain ⟨ro, hro, h1⟩ := bind_eq_ok h
      have el := sub_action_list_vt_rel n (sub_action_vt_rel_n hu n) xs (by omega) hx
        ((RVTs_iff _ _).1 hk) ro hro
      simp only [mapOnVars, List.map₁_eq_map (mapOnVars (substF u)), RExpr]
      cases ro with
      | none => simp only [Result.ok.injEq] at h1; subst h1; exact el
      | some v => simp only [Result.ok.injEq] at h1; subst h1; exact el
    case Record.record axs axs' =>
      obtain ⟨_, hk⟩ := hvt
      obtain ⟨ro, hro, h1⟩ := bind_eq_ok h
      have el := sub_action_rec_vt_rel n (sub_action_vt_rel_n hu n) axs (by omega) hx
        ((RVTr_iff _ _).1 hk) ro hro
      simp only [mapOnVars, List.map₂_eq_map_snd (mapOnVars (substF u)), RExpr]
      cases ro with
      | none => simp only [Result.ok.injEq] at h1; subst h1; exact el
      | some v => simp only [Result.ok.injEq] at h1; subst h1; exact el
    case Call.call f xs f' xs' =>
      obtain ⟨_, hk⟩ := hvt
      obtain ⟨ro, hro, h1⟩ := bind_eq_ok h
      have el := sub_action_list_vt_rel n (sub_action_vt_rel_n hu n) xs (by omega) hx.2
        ((RVTs_iff _ _).1 hk) ro hro
      simp only [mapOnVars, List.map₁_eq_map (mapOnVars (substF u)), RExpr]
      cases ro with
      | none => simp only [Result.ok.injEq] at h1; subst h1; exact ⟨hx.1, el⟩
      | some v =>
        obtain ⟨ef, hef, h2⟩ := bind_eq_ok h1
        simp only [Result.ok.injEq] at h2; subst h2
        rw [clone_ext_fun_ok _ _ hef]; exact ⟨hx.1, el⟩

/-- `subst_vt env x vt` is `Merged.subst env x`, for the tree `vt` of `x`. -/
theorem subst_vt_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env')
    {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {vt} (hvt : RVT vt x') {r}
    (h : subst_vt env x vt = ok r) : RExpr r (Cedarc.Merged.subst env' x') := by
  unfold subst_vt at h
  simp only [deref_bind] at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  have := sub_action_vt_rel_n he.2.2.2.1 (esz x + 1) x (by omega) hx vt hvt o ho
  unfold Cedarc.Merged.subst
  rw [substituteAction_eq]
  cases o with
  | none =>
    obtain rfl := clone_expr_ok _ _ h1
    exact this
  | some e => simp only [Result.ok.injEq] at h1; subst h1; exact this


end

end KernelProofs
