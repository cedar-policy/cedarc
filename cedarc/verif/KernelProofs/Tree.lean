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

import KernelProofs.Simplify
import KernelProofs.Walk
import CedarcSpec.Exec.Tree
import CedarcSpec.Thm.Pass.Tree

/-!
# The dispatch tree

Refinement of `kernel/src/tree.rs` against `CedarcSpec/Exec/Tree.lean:70-188`: the items of a
policy set (`index`), the relation of a Rust `Tree` to a Lean `Tree Item` (`RTree`), the lowering
(`lowerTree`), the items of the leaves (`leafItems`), and the trees `indexTree` and `splitTree`
build. The Rust `lower_tree` and `split_tree` take a trait instance (`Lower`, `Split`); their
statements hold for any instance whose methods compute Lean functions on related arguments
(`LowerRel`, `SplitRel`). `indexTree` is stated at `pol = (·.2.1)`, the instance the Rust has.
The recursion through the vectors of a tree is by induction on `trsz`, a size of the Rust tree.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace KernelProofs

open Cedarc Cedarc.IR Cedarc.Pass

/-! ### Loops -/

/-- A loop that pushes, at index `i`, an element related to `l[i]`, or returns an `Err`. -/
theorem rimap_loop {β γ E : Type} (l : List γ) (R : β → γ → Prop)
    (L : alloc.vec.Vec β → Usize → Aeneas.Std.Result (core.result.Result (alloc.vec.Vec β) E))
    (step : ∀ out i r, L out i = ok (.Ok r) →
      (∃ hi : i.val < l.length, ∃ y out1 i1, R y l[i.val] ∧ out1.val = out.val ++ [y] ∧
          i1.val = i.val + 1 ∧ L out1 i1 = ok (.Ok r)) ∨
      (l.length ≤ i.val ∧ r = out)) :
    ∀ out i r, L out i = ok (.Ok r) →
      ∃ ys, r.val = out.val ++ ys ∧ List.Forall₂ R ys (l.drop i.val) := by
  intro out i r h
  induction hm : l.length - i.val generalizing out i with
  | zero =>
    rcases step out i r h with ⟨hi, _⟩ | ⟨hi, rfl⟩
    · omega
    · exact ⟨[], by simp, by rw [List.drop_eq_nil_of_le hi]; exact .nil⟩
  | succ m ih =>
    rcases step out i r h with ⟨hi, y, out1, i1, hy, ho, hi1, h1⟩ | ⟨hi, rfl⟩
    · obtain ⟨ys, hr, hf⟩ := ih out1 i1 h1 (by omega)
      refine ⟨y :: ys, by simp [hr, ho], ?_⟩
      rw [List.drop_eq_getElem_cons hi, ← hi1]
      exact .cons hy hf
    · omega

theorem rimap_rel {β γ E : Type} (l : List γ) (R : β → γ → Prop)
    (L : alloc.vec.Vec β → Usize → Aeneas.Std.Result (core.result.Result (alloc.vec.Vec β) E))
    (step : ∀ out i r, L out i = ok (.Ok r) →
      (∃ hi : i.val < l.length, ∃ y out1 i1, R y l[i.val] ∧ out1.val = out.val ++ [y] ∧
          i1.val = i.val + 1 ∧ L out1 i1 = ok (.Ok r)) ∨
      (l.length ≤ i.val ∧ r = out)) :
    ∀ r, L (alloc.vec.Vec.new β) 0#usize = ok (.Ok r) → List.Forall₂ R r.val l := by
  intro r h
  obtain ⟨ys, hr, hf⟩ := rimap_loop l R L step _ _ r h
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append,
    show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hr hf
  rw [hr]; exact hf

/-- A loop that threads an accumulator related to `acc'`, and at index `i` appends what is
    related to `F xs[i]`. -/
theorem acc_loop {A B T : Type} (R : A → List B → Prop) (xs : List T) (F : T → List B)
    (L : A → Usize → Aeneas.Std.Result A)
    (step : ∀ acc acc' (i : Usize) r, R acc acc' → L acc i = ok r →
      (∃ hi : i.val < xs.length, ∃ acc1, ∃ i1 : Usize, i1.val = i.val + 1 ∧
          R acc1 (acc' ++ F xs[i.val]) ∧ L acc1 i1 = ok r) ∨
      (xs.length ≤ i.val ∧ r = acc)) :
    ∀ acc acc' i r, R acc acc' → L acc i = ok r → R r (acc' ++ (xs.drop i.val).flatMap F) := by
  intro acc acc' i r ha h
  induction hm : xs.length - i.val generalizing acc acc' i with
  | zero =>
    rcases step acc acc' i r ha h with ⟨hi, _⟩ | ⟨hi, rfl⟩
    · omega
    · rw [List.drop_eq_nil_of_le hi]; simpa using ha
  | succ m ih =>
    rcases step acc acc' i r ha h with ⟨hi, acc1, i1, hi1, ha1, h1⟩ | ⟨hi, rfl⟩
    · have := ih acc1 _ i1 ha1 h1 (by omega)
      rw [List.drop_eq_getElem_cons hi, List.flatMap_cons, ← List.append_assoc, ← hi1]
      exact this
    · omega

theorem add_eq_ok' {k i j : Usize} (h : (k + i : Aeneas.Std.Result Usize) = ok j) :
    j.val = k.val + i.val := by
  have := UScalar.add_equiv (x := k) (y := i)
  rw [h] at this
  simpa using this.2.1

/-! ### Items -/

theorem clone_policy_ok (p : cedarc_kernel.types.Policy) {q}
    (h : cedarc_kernel.clone.clone_policy p = ok q) : q = p := by
  unfold cedarc_kernel.clone.clone_policy at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  have ev : v = p.condition := clone_loop p.condition cedarc_kernel.clone.clone_condition
    (fun j _ y hy => clone_condition_ok _ _ hy) (cedarc_kernel.clone.clone_conditions_loop p.condition)
    (fun out i => by rw [cedarc_kernel.clone.clone_conditions_loop.eq_1]) v hv
  subst ev
  unfold cedarc_kernel.clone.with_conditions at h1
  obtain ⟨a, ha, h2⟩ := bind_eq_ok h1
  obtain ⟨e, he, h3⟩ := bind_eq_ok h2
  obtain ⟨s, hs, h4⟩ := bind_eq_ok h3
  obtain ⟨b, hb, h5⟩ := bind_eq_ok h4
  obtain ⟨s1, hs1, h6⟩ := bind_eq_ok h5
  simp only [Result.ok.injEq] at h6; subst h6
  rw [clone_bytes_ok _ _ ha, clone_effect_ok _ _ he, clone_scope_ok _ _ hs,
    clone_action_scope_ok _ _ hb, clone_scope_ok _ _ hs1]

theorem clone_item_ok (it : cedarc_kernel.tree.Item) {r}
    (h : cedarc_kernel.tree.clone_item it = ok r) : r = it := by
  unfold cedarc_kernel.tree.clone_item at h
  simp only [rc_clone_bind, Result.ok.injEq] at h; subst h; rfl

theorem clone_items_ok (xs : alloc.vec.Vec cedarc_kernel.tree.Item) {r}
    (h : cedarc_kernel.tree.clone_items xs = ok r) : r = xs :=
  clone_loop xs cedarc_kernel.tree.clone_item (fun _ _ y hy => clone_item_ok _ hy)
    (cedarc_kernel.tree.clone_items_loop xs)
    (fun out i => by rw [cedarc_kernel.tree.clone_items_loop.eq_1]) r h

/-- An item: its position, its policy and its merged typing. -/
def RItem (it : cedarc_kernel.tree.Item) (it' : Pass.Item) : Prop :=
  it.pos.val = it'.1 ∧ RPolicy it.policy it'.2.1 ∧ RMExpr it.typing it'.2.2

theorem index_length : ∀ (k : Nat) (ps : List (Policy × Merged.MTypedExpr)),
    (Pass.index k ps).length = ps.length
  | _, [] => rfl
  | k, _ :: ps => by simp [Pass.index, index_length (k + 1) ps]

theorem index_getElem : ∀ (k : Nat) (ps : List (Policy × Merged.MTypedExpr)) (j : Nat) (h : j < ps.length),
    (Pass.index k ps)[j]'(by rw [index_length]; exact h) = (k + j, ps[j].1, ps[j].2)
  | _, [], _, h => by simp at h
  | k, p :: ps, 0, _ => by simp [Pass.index]
  | k, p :: ps, j + 1, h => by
    simp only [Pass.index, List.getElem_cons_succ]
    rw [index_getElem (k + 1) ps j (by simpa using h)]
    simp only [Prod.mk.injEq, and_true]; omega

section
variable (k : Usize) {ps : alloc.vec.Vec (cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr)}
  {ps' : List (Policy × Merged.MTypedExpr)}

/-- `take_pm` moves `b[i]` out of `a`, which agrees with `b` from `i` on. -/
theorem take_pm_from {a b : alloc.vec.Vec (cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr)}
    {i : Usize} {o a'} (hab : RFrom i.val a b) (h : cedarc_kernel.tree.take_pm a i = ok (o, a')) :
    ∃ hi : i.val < b.val.length, o = b.val[i.val] ∧ RFrom (i.val + 1) a' b := by
  unfold cedarc_kernel.tree.take_pm at h
  obtain ⟨d, hd, h1⟩ := bind_eq_ok h
  obtain ⟨⟨p, back⟩, hm, h2⟩ := bind_eq_ok h1
  simp only [core.mem.swap] at h2
  change ok (p, back d) = ok (o, a') at h2
  simp only [Result.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact index_mut_from hab hm d

theorem index_loop0_rel (hp : List.Forall₂ RPM ps.val ps') {r}
    (h : cedarc_kernel.tree.index_loop0 k ps (alloc.vec.Vec.new _) 0#usize = ok r) :
    List.Forall₂ RItem r.val (Pass.index k.val ps') := by
  have hl := hp.length_eq
  refine imap_loop_st ps.val.length (Pass.index k.val ps') (by rw [index_length]; exact hl) RItem
    (fun j s => RFrom j s ps) (cedarc_kernel.tree.index_loop0 k) (fun s out i r hI h => ?_) ps r
    (RFrom.refl ps) h
  rw [cedarc_kernel.tree.index_loop0.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨⟨p, m⟩, s1⟩, hpm, h2⟩ := bind_eq_ok h
    obtain ⟨hpx, hq, hF⟩ := take_pm_from hI hpm
    have ep := hp.get hpx (by have := hp.length_eq; omega)
    simp only [List.get_eq_getElem] at ep
    rw [← hq] at ep
    obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
    simp only [rc_new_bind] at h3
    obtain ⟨out1, ho1, h4⟩ := bind_eq_ok h3
    obtain ⟨i3, hi3, h5⟩ := bind_eq_ok h4
    refine Or.inl ⟨hpx, _, s1, out1, i3, ⟨by rw [index_length]; omega, ?_⟩, push_eq_ok ho1,
      add1_eq_ok hi3, by rw [add1_eq_ok hi3]; exact hF, h5⟩
    rw [index_getElem _ _ _ (by omega)]
    exact ⟨by simp [add_eq_ok' hi2], ep.1, ep.2⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by have := hI.1; omega, h.symm⟩

theorem index_loop1_rel (hp : List.Forall₂ RPM ps.val ps') {r}
    (h : cedarc_kernel.tree.index_loop1 k ps (alloc.vec.Vec.new _) 0#usize = ok r) :
    List.Forall₂ RItem r.val (Pass.index k.val ps') := by
  have hl := hp.length_eq
  refine imap_loop_st ps.val.length (Pass.index k.val ps') (by rw [index_length]; exact hl) RItem
    (fun j s => RFrom j s ps) (cedarc_kernel.tree.index_loop1 k) (fun s out i r hI h => ?_) ps r
    (RFrom.refl ps) h
  rw [cedarc_kernel.tree.index_loop1.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨⟨p, m⟩, s1⟩, hpm, h2⟩ := bind_eq_ok h
    obtain ⟨hpx, hq, hF⟩ := take_pm_from hI hpm
    have ep := hp.get hpx (by have := hp.length_eq; omega)
    simp only [List.get_eq_getElem] at ep
    rw [← hq] at ep
    obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
    simp only [rc_new_bind] at h3
    obtain ⟨out1, ho1, h4⟩ := bind_eq_ok h3
    obtain ⟨i3, hi3, h5⟩ := bind_eq_ok h4
    refine Or.inl ⟨hpx, _, s1, out1, i3, ⟨by rw [index_length]; omega, ?_⟩, push_eq_ok ho1,
      add1_eq_ok hi3, by rw [add1_eq_ok hi3]; exact hF, h5⟩
    rw [index_getElem _ _ _ (by omega)]
    exact ⟨by simp [add_eq_ok' hi2], ep.1, ep.2⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by have := hI.1; omega, h.symm⟩

/-- `index` refines `Pass.index`. -/
theorem index_rel (hp : List.Forall₂ RPM ps.val ps') {v}
    (h : cedarc_kernel.tree.index k ps = ok (.Ok v)) :
    List.Forall₂ RItem v.val (Pass.index k.val ps') := by
  unfold cedarc_kernel.tree.index at h
  dsimp only at h
  split at h
  · obtain ⟨i2, _, h1⟩ := bind_eq_ok h
    obtain ⟨i3, _, h2⟩ := bind_eq_ok h1
    split at h2
    · simp at h2
    · obtain ⟨out, ho, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
      exact index_loop0_rel k hp ho
  · obtain ⟨out, ho, h3⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
    exact index_loop1_rel k hp ho

end

/-! ### Trees -/

section
open Aeneas.Data.ListN

/-! A size of a Rust `Tree`, for the recursion through its vectors. -/

mutual
def trsz : cedarc_kernel.tree.Tree → Nat
  | .Leaf _ _ | .Halt => 0
  | .Action cs => cvsz cs + 1
  | .TypeIs _ cs => nvsz cs + 1
  | .Uid _ gs r => uvsz gs + trsz r + 1
  | .Seq a b => trsz a + trsz b + 1
def cvsz : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.tree.Tree) → Nat
  | ⟨s⟩ => cssz s
def cssz : Slice (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.tree.Tree) → Nat
  | ⟨_, l, _⟩ => clsz l
def clsz : {n : Nat} → ListN (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.tree.Tree) n → Nat
  | _, .nil => 0
  | _, .cons (_, x) l => trsz x + clsz l + 1
def nvsz : alloc.vec.Vec (cedarc_kernel.types.Name × cedarc_kernel.tree.Tree) → Nat
  | ⟨s⟩ => nssz s
def nssz : Slice (cedarc_kernel.types.Name × cedarc_kernel.tree.Tree) → Nat
  | ⟨_, l, _⟩ => nlsz l
def nlsz : {n : Nat} → ListN (cedarc_kernel.types.Name × cedarc_kernel.tree.Tree) n → Nat
  | _, .nil => 0
  | _, .cons (_, x) l => trsz x + nlsz l + 1
def uvsz : alloc.vec.Vec (cedarc_kernel.types.Uid × cedarc_kernel.tree.Tree) → Nat
  | ⟨s⟩ => ussz s
def ussz : Slice (cedarc_kernel.types.Uid × cedarc_kernel.tree.Tree) → Nat
  | ⟨_, l, _⟩ => ulsz l
def ulsz : {n : Nat} → ListN (cedarc_kernel.types.Uid × cedarc_kernel.tree.Tree) n → Nat
  | _, .nil => 0
  | _, .cons (_, x) l => trsz x + ulsz l + 1
end

theorem clsz_get : ∀ {n} (l : ListN (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.tree.Tree) n)
    (j : Nat) (h : j < l.toList.length), trsz l.toList[j].2 < clsz l
  | _, .nil, _, h => by simp [ListN.toList] at h
  | _, .cons (_, x) l, 0, _ => by simp [ListN.toList, clsz]
  | _, .cons p l, j + 1, h => by
    have := clsz_get l j (by simpa [ListN.toList] using h)
    obtain ⟨_, _⟩ := p
    simp [ListN.toList, clsz]; omega

theorem nlsz_get : ∀ {n} (l : ListN (cedarc_kernel.types.Name × cedarc_kernel.tree.Tree) n)
    (j : Nat) (h : j < l.toList.length), trsz l.toList[j].2 < nlsz l
  | _, .nil, _, h => by simp [ListN.toList] at h
  | _, .cons (_, x) l, 0, _ => by simp [ListN.toList, nlsz]
  | _, .cons p l, j + 1, h => by
    have := nlsz_get l j (by simpa [ListN.toList] using h)
    obtain ⟨_, _⟩ := p
    simp [ListN.toList, nlsz]; omega

theorem ulsz_get : ∀ {n} (l : ListN (cedarc_kernel.types.Uid × cedarc_kernel.tree.Tree) n)
    (j : Nat) (h : j < l.toList.length), trsz l.toList[j].2 < ulsz l
  | _, .nil, _, h => by simp [ListN.toList] at h
  | _, .cons (_, x) l, 0, _ => by simp [ListN.toList, ulsz]
  | _, .cons p l, j + 1, h => by
    have := ulsz_get l j (by simpa [ListN.toList] using h)
    obtain ⟨_, _⟩ := p
    simp [ListN.toList, ulsz]; omega

theorem cvsz_get (xs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.tree.Tree))
    (j : Nat) (h : j < xs.val.length) : trsz xs.val[j].2 < cvsz xs := by
  obtain ⟨⟨n, l, b⟩⟩ := xs
  exact clsz_get l j h

theorem nvsz_get (xs : alloc.vec.Vec (cedarc_kernel.types.Name × cedarc_kernel.tree.Tree))
    (j : Nat) (h : j < xs.val.length) : trsz xs.val[j].2 < nvsz xs := by
  obtain ⟨⟨n, l, b⟩⟩ := xs
  exact nlsz_get l j h

theorem uvsz_get (xs : alloc.vec.Vec (cedarc_kernel.types.Uid × cedarc_kernel.tree.Tree))
    (j : Nat) (h : j < xs.val.length) : trsz xs.val[j].2 < uvsz xs := by
  obtain ⟨⟨n, l, b⟩⟩ := xs
  exact ulsz_get l j h

end

mutual
/-- A Rust tree and a Lean tree of items: the same nodes, related labels and related items. -/
def RTree : cedarc_kernel.tree.Tree → Pass.Tree Pass.Item → Prop
  | .Leaf envs items, .leaf envs' items' =>
    List.Forall₂ REnv envs.val envs' ∧ List.Forall₂ RItem items.val items'
  | .Action cs, .action cs' => RTClasses cs.val cs'
  | .TypeIs v cs, .typeIs v' cs' => absVar v = v' ∧ RTCases cs.val cs'
  | .Uid v gs r, .uid v' gs' r' => absVar v = v' ∧ RTGroups gs.val gs' ∧ RTree r r'
  | .Seq a b, .seq a' b' => RTree a a' ∧ RTree b b'
  | .Halt, .halt => True
  | _, _ => False

def RTClasses : List (alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.tree.Tree) →
    List (List EntityUID × Pass.Tree Pass.Item) → Prop
  | [], [] => True
  | (us, t) :: cs, (us', t') :: cs' => List.Forall₂ RUid us.val us' ∧ RTree t t' ∧ RTClasses cs cs'
  | _, _ => False

def RTCases : List (cedarc_kernel.types.Name × cedarc_kernel.tree.Tree) →
    List (EntityType × Pass.Tree Pass.Item) → Prop
  | [], [] => True
  | (n, t) :: cs, (n', t') :: cs' => RName n n' ∧ RTree t t' ∧ RTCases cs cs'
  | _, _ => False

def RTGroups : List (cedarc_kernel.types.Uid × cedarc_kernel.tree.Tree) →
    List (EntityUID × Pass.Tree Pass.Item) → Prop
  | [], [] => True
  | (u, t) :: gs, (u', t') :: gs' => RUid u u' ∧ RTree t t' ∧ RTGroups gs gs'
  | _, _ => False
end

def RTClass (p : alloc.vec.Vec cedarc_kernel.types.Uid × cedarc_kernel.tree.Tree)
    (q : List EntityUID × Pass.Tree Pass.Item) : Prop :=
  List.Forall₂ RUid p.1.val q.1 ∧ RTree p.2 q.2

def RTCase (p : cedarc_kernel.types.Name × cedarc_kernel.tree.Tree)
    (q : EntityType × Pass.Tree Pass.Item) : Prop :=
  RName p.1 q.1 ∧ RTree p.2 q.2

def RTGroup (p : cedarc_kernel.types.Uid × cedarc_kernel.tree.Tree)
    (q : EntityUID × Pass.Tree Pass.Item) : Prop :=
  RUid p.1 q.1 ∧ RTree p.2 q.2

theorem RTClasses_iff : ∀ l l', RTClasses l l' ↔ List.Forall₂ RTClass l l'
  | [], [] => by simp [RTClasses]
  | [], _ :: _ => by simp [RTClasses]
  | _ :: _, [] => by simp [RTClasses]
  | (_, _) :: xs, (_, _) :: xs' => by
    simp only [RTClasses, List.forall₂_cons, RTClasses_iff xs xs', RTClass, and_assoc]

theorem RTCases_iff : ∀ l l', RTCases l l' ↔ List.Forall₂ RTCase l l'
  | [], [] => by simp [RTCases]
  | [], _ :: _ => by simp [RTCases]
  | _ :: _, [] => by simp [RTCases]
  | (_, _) :: xs, (_, _) :: xs' => by
    simp only [RTCases, List.forall₂_cons, RTCases_iff xs xs', RTCase, and_assoc]

theorem RTGroups_iff : ∀ l l', RTGroups l l' ↔ List.Forall₂ RTGroup l l'
  | [], [] => by simp [RTGroups]
  | [], _ :: _ => by simp [RTGroups]
  | _ :: _, [] => by simp [RTGroups]
  | (_, _) :: xs, (_, _) :: xs' => by
    simp only [RTGroups, List.forall₂_cons, RTGroups_iff xs xs', RTGroup, and_assoc]

/-! ### `lowerTree` -/

theorem lowerClasses_eq {α : Type} (codeIn : List EntityUID → α → Code) :
    ∀ cs : List (List EntityUID × Pass.Tree α),
      lowerClasses codeIn cs = cs.map fun p => (p.1, lowerTree codeIn (codeIn p.1) p.2)
  | [] => by simp [lowerClasses]
  | (_, _) :: cs => by simp [lowerClasses, lowerClasses_eq codeIn cs]

theorem lowerCases_eq {α : Type} (codeIn : List EntityUID → α → Code) (code : α → Code) :
    ∀ cs : List (EntityType × Pass.Tree α),
      lowerCases codeIn code cs = cs.map fun p => (p.1, lowerTree codeIn code p.2)
  | [] => by simp [lowerCases]
  | (_, _) :: cs => by simp [lowerCases, lowerCases_eq codeIn code cs]

theorem lowerGroups_eq {α : Type} (codeIn : List EntityUID → α → Code) (code : α → Code) :
    ∀ gs : List (EntityUID × Pass.Tree α),
      lowerGroups codeIn code gs = gs.map fun p => (p.1, lowerTree codeIn code p.2)
  | [] => by simp [lowerGroups]
  | (_, _) :: gs => by simp [lowerGroups, lowerGroups_eq codeIn code gs]

section
variable {L : Type} (LI : cedarc_kernel.tree.Lower L) (l : L)
  (codeIn : List EntityUID → Pass.Item → Code) (code : Pass.Item → Code)

/-- The Rust `code_in` and `code` compute `codeIn` and `code` on related arguments. -/
def LowerRel : Prop :=
  (∀ us us' it it' c, List.Forall₂ RUid us.val us' → RItem it it' →
      LI.code_in l us it = ok (.Ok c) → RCode c (codeIn us' it')) ∧
  (∀ it it' c, RItem it it' → LI.code l it = ok (.Ok c) → RCode c (code it'))

/-- The current class of the Rust lowering and the code function of the Lean one: `code`
    outside any class, `codeIn us'` under the class `us`. -/
def RCls : Option (alloc.vec.Vec cedarc_kernel.types.Uid) → (Pass.Item → Code) → Prop
  | none, cur => cur = code
  | some us, cur => ∃ us', List.Forall₂ RUid us.val us' ∧ cur = codeIn us'

variable {LI l codeIn code}

theorem item_code_rel (hL : LowerRel LI l codeIn code) {cls cur} (hc : RCls codeIn code cls cur)
    {it it'} (hi : RItem it it') {c} (h : cedarc_kernel.tree.item_code LI l cls it = ok (.Ok c)) :
    RCode c (cur it') := by
  unfold cedarc_kernel.tree.item_code at h
  cases cls with
  | none => simp only [RCls] at hc; subst hc; exact hL.2 _ _ _ hi h
  | some us => obtain ⟨us', hu, rfl⟩ := hc; exact hL.1 _ _ _ _ _ hu hi h

theorem lower_items_rel (hL : LowerRel LI l codeIn code) {cls cur} (hc : RCls codeIn code cls cur)
    {items : alloc.vec.Vec cedarc_kernel.tree.Item} {items' : List Pass.Item}
    (hi : List.Forall₂ RItem items.val items') {cs}
    (h : cedarc_kernel.tree.lower_items LI l cls items = ok (.Ok cs)) :
    List.Forall₂ RCode cs.val (items'.map cur) := by
  have hl := hi.length_eq
  refine rimap_rel (items'.map cur) RCode (cedarc_kernel.tree.lower_items_loop LI l cls items)
    (fun out i r h => ?_) cs h
  rw [cedarc_kernel.tree.lower_items_loop.eq_1] at h
  split at h
  · rename_i hlt; rw [usize_lt_len] at hlt
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    obtain ⟨rc, hrc, h2⟩ := bind_eq_ok h1
    cases rc with
    | Ok c =>
      dsimp only at h2
      obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
      obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
      have e := hi.get hxl (by omega)
      simp only [List.get_eq_getElem] at e
      refine Or.inl ⟨by simp; omega, c, out1, i3, ?_, push_eq_ok ho, add1_eq_ok hi3, h4⟩
      simp only [List.getElem_map]; exact item_code_rel hL hc e hrc
    | Err _ => simp at h2
  · rename_i hlt; rw [usize_lt_len] at hlt
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
    exact Or.inr ⟨by simp; omega, h.symm⟩

theorem lower_tree_rel_n (hL : LowerRel LI l codeIn code) : ∀ (n : Nat) (t : cedarc_kernel.tree.Tree),
    trsz t < n → ∀ {cls cur t'}, RCls codeIn code cls cur → RTree t t' → ∀ {c},
      cedarc_kernel.tree.lower_tree LI l cls t = ok (.Ok c) → RCode c (lowerTree codeIn cur t')
  | 0, _, h, _, _, _, _, _, _, _ => by omega
  | n + 1, t, hn, cls, cur, t', hc, ht, c, h => by
    rw [cedarc_kernel.tree.lower_tree.eq_def] at h
    cases t with
    | Leaf envs items =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      obtain ⟨-, hi⟩ := ht
      obtain ⟨cs, hcs, h1⟩ := bind_eq_ok h
      cases cs with
      | Ok cs =>
        dsimp only at h1
        obtain ⟨c1, hc1, h2⟩ := bind_eq_ok h1
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
        simp only [lowerTree]
        exact seqs_rel (lower_items_rel hL hc hi hcs) hc1
      | Err _ => simp at h1
    | Action cs =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      rename_i cs'
      rw [RTClasses_iff] at ht
      have hl := ht.length_eq
      simp only [trsz] at hn
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      cases x with
      | Ok x =>
        dsimp only at h1
        obtain ⟨c1, hc1, h2⟩ := bind_eq_ok h1
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
        simp only [lowerTree, lowerClasses_eq]
        refine dispatch_in_rel ?_ hc1
        rw [cedarc_kernel.tree.lower_classes.eq_1] at hx
        refine rimap_rel _ RClass (cedarc_kernel.tree.lower_classes_loop LI l cs)
          (fun out i r h => ?_) x hx
        rw [cedarc_kernel.tree.lower_classes_loop.eq_1] at h
        split at h
        · rename_i hlt; rw [usize_lt_len] at hlt
          obtain ⟨p, hp, h1⟩ := bind_eq_ok h
          obtain ⟨hpl, rfl⟩ := index_eq_ok hp
          have e := ht.get hpl (by omega)
          have hsz := cvsz_get cs i.val hpl
          simp only [List.get_eq_getElem] at e
          generalize cs.val[i.val] = q at h1 e hsz
          obtain ⟨us, tt⟩ := q
          simp only [RTClass] at e hsz
          try dsimp only at h1
          obtain ⟨rc, hrc, h2⟩ := bind_eq_ok h1
          cases rc with
          | Ok c =>
            dsimp only at h2
            obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
            obtain ⟨out1, ho, h4⟩ := bind_eq_ok h3
            obtain ⟨i2, hi2, h5⟩ := bind_eq_ok h4
            rw [clone_uids_ok _ _ hv1] at ho
            refine Or.inl ⟨by simp; omega, _, out1, i2, ?_, push_eq_ok ho, add1_eq_ok hi2, h5⟩
            simp only [List.getElem_map]
            exact ⟨e.1, lower_tree_rel_n hL n tt (by omega) (cls := some us) (cur := codeIn _) ⟨_, e.1, rfl⟩ e.2 hrc⟩
          | Err _ => simp at h2
        · rename_i hlt; rw [usize_lt_len] at hlt
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
          exact Or.inr ⟨by simp; omega, h.symm⟩
      | Err _ => simp at h1
    | TypeIs v cs =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      rename_i v' cs'
      obtain ⟨rfl, ht⟩ := ht
      rw [RTCases_iff] at ht
      have hl := ht.length_eq
      simp only [trsz] at hn
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      cases x with
      | Ok x =>
        dsimp only at h1
        obtain ⟨c1, hc1, h2⟩ := bind_eq_ok h1
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
        simp only [lowerTree, lowerCases_eq]
        refine type_chain_rel v ?_ hc1
        rw [cedarc_kernel.tree.lower_cases.eq_1] at hx
        refine rimap_rel _ (fun (p : cedarc_kernel.types.Name × cedarc_kernel.ir.Code) (q : EntityType × Code) => RName p.1 q.1 ∧ RCode p.2 q.2)
          (cedarc_kernel.tree.lower_cases_loop LI l cls cs) (fun out i r h => ?_) x hx
        rw [cedarc_kernel.tree.lower_cases_loop.eq_1] at h
        split at h
        · rename_i hlt; rw [usize_lt_len] at hlt
          obtain ⟨p, hp, h1⟩ := bind_eq_ok h
          obtain ⟨hpl, rfl⟩ := index_eq_ok hp
          have e := ht.get hpl (by omega)
          have hsz := nvsz_get cs i.val hpl
          simp only [List.get_eq_getElem] at e
          generalize cs.val[i.val] = q at h1 e hsz
          obtain ⟨nm, tt⟩ := q
          simp only [RTCase] at e hsz
          try dsimp only at h1
          obtain ⟨rc, hrc, h2⟩ := bind_eq_ok h1
          cases rc with
          | Ok c =>
            dsimp only at h2
            obtain ⟨n1, hn1, h3⟩ := bind_eq_ok h2
            obtain ⟨out1, ho, h4⟩ := bind_eq_ok h3
            obtain ⟨i2, hi2, h5⟩ := bind_eq_ok h4
            rw [clone_name_ok _ _ hn1] at ho
            refine Or.inl ⟨by simp; omega, _, out1, i2, ?_, push_eq_ok ho, add1_eq_ok hi2, h5⟩
            simp only [List.getElem_map]
            exact ⟨e.1, lower_tree_rel_n hL n tt (by omega) hc e.2 hrc⟩
          | Err _ => simp at h2
        · rename_i hlt; rw [usize_lt_len] at hlt
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
          exact Or.inr ⟨by simp; omega, h.symm⟩
      | Err _ => simp at h1
    | Uid v gs rest =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      rename_i v' gs' rest'
      obtain ⟨rfl, hg, hr⟩ := ht
      rw [RTGroups_iff] at hg
      have hl := hg.length_eq
      simp only [trsz] at hn
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      cases x with
      | Ok r1 =>
        dsimp only at h1
        obtain ⟨x2, hx2, h2⟩ := bind_eq_ok h1
        cases x2 with
        | Ok x2 =>
          dsimp only at h2
          obtain ⟨c1, hc1, h3⟩ := bind_eq_ok h2
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
          simp only [lowerTree, lowerGroups_eq, RCode]
          refine ⟨lower_tree_rel_n hL n rest (by omega) hc hr hx, uid_chain_rel v ?_ hc1⟩
          rw [cedarc_kernel.tree.lower_groups.eq_1] at hx2
          refine rimap_rel _ (fun (p : cedarc_kernel.types.Uid × cedarc_kernel.ir.Code) (q : EntityUID × Code) => RUid p.1 q.1 ∧ RCode p.2 q.2)
            (cedarc_kernel.tree.lower_groups_loop LI l cls gs) (fun out i r h => ?_) x2 hx2
          rw [cedarc_kernel.tree.lower_groups_loop.eq_1] at h
          split at h
          · rename_i hlt; rw [usize_lt_len] at hlt
            obtain ⟨p, hp, h1⟩ := bind_eq_ok h
            obtain ⟨hpl, rfl⟩ := index_eq_ok hp
            have e := hg.get hpl (by omega)
            have hsz := uvsz_get gs i.val hpl
            simp only [List.get_eq_getElem] at e
            generalize gs.val[i.val] = q at h1 e hsz
            obtain ⟨u, tt⟩ := q
            simp only [RTGroup] at e hsz
            try dsimp only at h1
            obtain ⟨rc, hrc, h2⟩ := bind_eq_ok h1
            cases rc with
            | Ok c =>
              dsimp only at h2
              obtain ⟨u1, hu1, h3⟩ := bind_eq_ok h2
              obtain ⟨out1, ho, h4⟩ := bind_eq_ok h3
              obtain ⟨i2, hi2, h5⟩ := bind_eq_ok h4
              rw [clone_uid_ok _ _ hu1] at ho
              refine Or.inl ⟨by simp; omega, _, out1, i2, ?_, push_eq_ok ho, add1_eq_ok hi2, h5⟩
              simp only [List.getElem_map]
              exact ⟨e.1, lower_tree_rel_n hL n tt (by omega) hc e.2 hrc⟩
            | Err _ => simp at h2
          · rename_i hlt; rw [usize_lt_len] at hlt
            simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
            exact Or.inr ⟨by simp; omega, h.symm⟩
        | Err _ => simp at h2
      | Err _ => simp at h1
    | Seq a b =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      rename_i a' b'
      obtain ⟨ha, hb⟩ := ht
      simp only [trsz] at hn
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      cases x with
      | Ok ca =>
        dsimp only at h1
        obtain ⟨x2, hx2, h2⟩ := bind_eq_ok h1
        cases x2 with
        | Ok cb =>
          dsimp only at h2
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
          simp only [lowerTree, RCode]
          exact ⟨lower_tree_rel_n hL n a (by omega) hc ha hx,
            lower_tree_rel_n hL n b (by omega) hc hb hx2⟩
        | Err _ => simp at h2
      | Err _ => simp at h1
    | Halt =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      simp [lowerTree, RCode]

/-- `lower_tree` refines `lowerTree`: under the class `cls`, the code function is `cur`. -/
theorem lower_tree_rel (hL : LowerRel LI l codeIn code) {cls cur} (hc : RCls codeIn code cls cur)
    {t t'} (ht : RTree t t') {c} (h : cedarc_kernel.tree.lower_tree LI l cls t = ok (.Ok c)) :
    RCode c (lowerTree codeIn cur t') :=
  lower_tree_rel_n hL (trsz t + 1) t (by omega) hc ht h

end

/-! ### `leafItems` -/

theorem leafItemsClasses_eq {α : Type} : ∀ cs : List (List EntityUID × Pass.Tree α),
    leafItemsClasses cs = cs.flatMap fun p => leafItems p.2
  | [] => by simp [leafItemsClasses]
  | (_, _) :: cs => by simp [leafItemsClasses, leafItemsClasses_eq cs]

theorem leafItemsCases_eq {α : Type} : ∀ cs : List (EntityType × Pass.Tree α),
    leafItemsCases cs = cs.flatMap fun p => leafItems p.2
  | [] => by simp [leafItemsCases]
  | (_, _) :: cs => by simp [leafItemsCases, leafItemsCases_eq cs]

theorem leafItemsGroups_eq {α : Type} : ∀ gs : List (EntityUID × Pass.Tree α),
    leafItemsGroups gs = gs.flatMap fun p => leafItems p.2
  | [] => by simp [leafItemsGroups]
  | (_, _) :: gs => by simp [leafItemsGroups, leafItemsGroups_eq gs]

/-- The items of the leaves, leaf by leaf. -/
def RLeaves (a : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.tree.Item)) (b : List (List Pass.Item)) :
    Prop :=
  List.Forall₂ (fun x y => List.Forall₂ RItem x.val y) a.val b

theorem leaf_items_into_rel_n : ∀ (n : Nat) (t : cedarc_kernel.tree.Tree), trsz t < n →
    ∀ {t' acc acc' r}, RTree t t' → RLeaves acc acc' →
      cedarc_kernel.tree.leaf_items_into t acc = ok r → RLeaves r (acc' ++ leafItems t')
  | 0, _, h, _, _, _, _, _, _, _ => by omega
  | n + 1, t, hn, t', acc, acc', r, ht, ha, h => by
    rw [cedarc_kernel.tree.leaf_items_into.eq_def] at h
    cases t with
    | Leaf envs items =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      obtain ⟨-, hi⟩ := ht
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      rw [clone_items_ok _ hv] at h1
      simp only [leafItems, RLeaves]
      rw [push_eq_ok h1]
      exact List.rel_append ha (.cons hi .nil)
    | Action cs =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      rename_i cs'
      rw [RTClasses_iff] at ht
      have hl := ht.length_eq
      simp only [trsz] at hn
      rw [cedarc_kernel.tree.leaf_items_classes.eq_1] at h
      simp only [leafItems, leafItemsClasses_eq]
      have := acc_loop RLeaves cs' (fun p => leafItems p.2)
        (cedarc_kernel.tree.leaf_items_classes_loop cs) (fun acc acc' i r ha h => ?_) acc acc' 0#usize r
        ha h
      · simpa using this
      rw [cedarc_kernel.tree.leaf_items_classes_loop.eq_1] at h
      split at h
      · rename_i hlt; rw [usize_lt_len] at hlt
        obtain ⟨p, hp, h1⟩ := bind_eq_ok h
        obtain ⟨hpl, rfl⟩ := index_eq_ok hp
        have e := ht.get hpl (by omega)
        have hsz := cvsz_get cs i.val hpl
        simp only [List.get_eq_getElem] at e
        generalize cs.val[i.val] = q at h1 e hsz
        obtain ⟨us, tt⟩ := q
        simp only [RTClass] at e hsz
        try dsimp only at h1
        obtain ⟨acc1, hacc, h2⟩ := bind_eq_ok h1
        obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
        exact Or.inl ⟨by omega, acc1, i2, add1_eq_ok hi2,
          leaf_items_into_rel_n n tt (by omega) e.2 ha hacc, h3⟩
      · rename_i hlt; rw [usize_lt_len] at hlt
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩
    | TypeIs v cs =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      rename_i v' cs'
      obtain ⟨-, ht⟩ := ht
      rw [RTCases_iff] at ht
      have hl := ht.length_eq
      simp only [trsz] at hn
      rw [cedarc_kernel.tree.leaf_items_cases.eq_1] at h
      simp only [leafItems, leafItemsCases_eq]
      have := acc_loop RLeaves cs' (fun p => leafItems p.2)
        (cedarc_kernel.tree.leaf_items_cases_loop cs) (fun acc acc' i r ha h => ?_) acc acc' 0#usize r
        ha h
      · simpa using this
      rw [cedarc_kernel.tree.leaf_items_cases_loop.eq_1] at h
      split at h
      · rename_i hlt; rw [usize_lt_len] at hlt
        obtain ⟨p, hp, h1⟩ := bind_eq_ok h
        obtain ⟨hpl, rfl⟩ := index_eq_ok hp
        have e := ht.get hpl (by omega)
        have hsz := nvsz_get cs i.val hpl
        simp only [List.get_eq_getElem] at e
        generalize cs.val[i.val] = q at h1 e hsz
        obtain ⟨nm, tt⟩ := q
        simp only [RTCase] at e hsz
        try dsimp only at h1
        obtain ⟨acc1, hacc, h2⟩ := bind_eq_ok h1
        obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
        exact Or.inl ⟨by omega, acc1, i2, add1_eq_ok hi2,
          leaf_items_into_rel_n n tt (by omega) e.2 ha hacc, h3⟩
      · rename_i hlt; rw [usize_lt_len] at hlt
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩
    | Uid v gs rest =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      rename_i v' gs' rest'
      obtain ⟨-, hg, hr⟩ := ht
      rw [RTGroups_iff] at hg
      have hl := hg.length_eq
      simp only [trsz] at hn
      obtain ⟨acc0, hacc0, h0⟩ := bind_eq_ok h
      have ha0 := leaf_items_into_rel_n n rest (by omega) hr ha hacc0
      rw [cedarc_kernel.tree.leaf_items_groups.eq_1] at h0
      simp only [leafItems, leafItemsGroups_eq, ← List.append_assoc]
      have := acc_loop RLeaves gs' (fun p => leafItems p.2)
        (cedarc_kernel.tree.leaf_items_groups_loop gs) (fun acc acc' i r ha h => ?_) acc0 _ 0#usize r
        ha0 h0
      · simpa using this
      rw [cedarc_kernel.tree.leaf_items_groups_loop.eq_1] at h
      split at h
      · rename_i hlt; rw [usize_lt_len] at hlt
        obtain ⟨p, hp, h1⟩ := bind_eq_ok h
        obtain ⟨hpl, rfl⟩ := index_eq_ok hp
        have e := hg.get hpl (by omega)
        have hsz := uvsz_get gs i.val hpl
        simp only [List.get_eq_getElem] at e
        generalize gs.val[i.val] = q at h1 e hsz
        obtain ⟨u, tt⟩ := q
        simp only [RTGroup] at e hsz
        try dsimp only at h1
        obtain ⟨acc1, hacc, h2⟩ := bind_eq_ok h1
        obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
        exact Or.inl ⟨by omega, acc1, i2, add1_eq_ok hi2,
          leaf_items_into_rel_n n tt (by omega) e.2 ha hacc, h3⟩
      · rename_i hlt; rw [usize_lt_len] at hlt
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩
    | Seq a b =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      rename_i a' b'
      obtain ⟨ha', hb'⟩ := ht
      simp only [trsz] at hn
      obtain ⟨acc1, hacc, h1⟩ := bind_eq_ok h
      have e1 := leaf_items_into_rel_n n a (by omega) ha' ha hacc
      have e2 := leaf_items_into_rel_n n b (by omega) hb' e1 h1
      simpa [leafItems, List.append_assoc] using e2
    | Halt =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      simp only [Result.ok.injEq] at h; subst h
      simpa [leafItems] using ha

/-- `leaf_items` refines `leafItems`. -/
theorem leaf_items_rel {t t'} (ht : RTree t t') {r} (h : cedarc_kernel.tree.leaf_items t = ok r) :
    RLeaves r (leafItems t') := by
  have := leaf_items_into_rel_n (trsz t + 1) t (by omega) ht (acc' := [])
    (by simp [RLeaves, alloc.vec.Vec.new, alloc.vec.Vec.from_val]) h
  simpa using this

/-! ### `indexTree` -/

theorem item_class_rel :
    ClassRel cedarc_kernel.tree.ItemClass.Insts.Cedarc_kernelIrhelpClassUidItem () RUid RItem := by
  refine ⟨fun a a' b b' r ha hb h => ?_, fun k k' z hk h => ?_, fun x x' z hx h => ?_⟩
  · rw [uid_eq_rel ha hb h]; by_cases e : a' = b' <;> simp [e]
  · rw [show z = k from clone_uid_ok _ _ h]; exact hk
  · rw [show z = x from clone_item_ok _ h]; exact hx

theorem pins_rel (v : cedarc_kernel.types.Var) {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Pass.Item} (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.tree.pins v l = ok r) :
    List.Forall₂ (ROpt RUid) r.val (l'.map fun it => pinOf (absVar v) it.2.1) := by
  have hn := hl.length_eq
  refine imap_loop l.val.length _ (by simp [hn]) (ROpt RUid) _ (fun out i r h => ?_) r h
  rw [cedarc_kernel.tree.pins_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    simp only [deref_bind] at h1
    obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
    have e := hl.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    refine Or.inl ⟨hi, o, out1, i3, ⟨by simp; omega, ?_⟩, push_eq_ok ho1, add1_eq_ok hi3, h4⟩
    simp only [List.getElem_map]; exact pin_of_rel v e.2.1 ho
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem unpinned_rel (v : cedarc_kernel.types.Var) {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Pass.Item} (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.tree.unpinned v l = ok r) :
    List.Forall₂ RItem r.val (l'.filter fun it => (pinOf (absVar v) it.2.1).isNone) := by
  have hn := hl.length_eq
  have := fm_loop RItem l' (fun it => if (pinOf (absVar v) it.2.1).isNone then some it else none)
    (fun out i => cedarc_kernel.tree.unpinned_loop v l out i) (fun out i r h => ?_) _
    0#usize r [] (by simp) h
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append,
      filterMap_ite] at this
    exact this
  rw [cedarc_kernel.tree.unpinned_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    simp only [deref_bind] at h1
    obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
    obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
    obtain ⟨out1, ho1, h4⟩ := bind_eq_ok h3
    obtain ⟨i3, hi3, h5⟩ := bind_eq_ok h4
    have e := hl.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    have eo := pin_of_rel v e.2.1 ho
    have eb : b = (pinOf (absVar v) l'[i.val].2.1).isNone := by
      unfold cedarc_kernel.tree.is_none_uid at hb
      revert hb; revert eo
      cases o <;> cases pinOf (absVar v) l'[i.val].2.1 <;> intro eo hb <;> try simp only [ROpt] at eo
      all_goals simpa using hb.symm
    refine Or.inl ⟨by omega, i3, add1_eq_ok hi3, ?_⟩
    split at ho1
    · rename_i hbt
      obtain ⟨y, hy, h6⟩ := bind_eq_ok ho1
      rw [clone_item_ok _ hy] at h6
      refine Or.inr ⟨_, _, out1, ?_, e, push_eq_ok h6, h5⟩
      rw [if_pos (by rw [← eb]; exact hbt)]
    · rename_i hbt
      simp only [Result.ok.injEq] at ho1; subst ho1
      refine Or.inl ⟨?_, h5⟩
      rw [if_neg (by rw [← eb]; exact hbt)]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem pinned_leaves_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs')
    {gs : alloc.vec.Vec (cedarc_kernel.types.Uid × alloc.vec.Vec cedarc_kernel.tree.Item)}
    {gs' : List (EntityUID × List Pass.Item)} (hg : List.Forall₂ (RGroup RUid RItem) gs.val gs') {r}
    (h : cedarc_kernel.tree.pinned_leaves envs gs = ok r) :
    List.Forall₂ RTGroup r.val (gs'.map fun g => (g.1, .leaf envs' g.2)) := by
  have hn := hg.length_eq
  refine imap_loop gs.val.length _ (by simp [hn]) RTGroup _ (fun out i r h => ?_) r h
  rw [cedarc_kernel.tree.pinned_leaves_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    have e := hg.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    generalize gs.val[i.val] = q at h1 e
    obtain ⟨u, its⟩ := q
    simp only [RGroup] at e
    try dsimp only at h1
    obtain ⟨u1, hu1, h2⟩ := bind_eq_ok h1
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
    obtain ⟨v2, hv2, h4⟩ := bind_eq_ok h3
    obtain ⟨out1, ho1, h5⟩ := bind_eq_ok h4
    obtain ⟨i3, hi3, h6⟩ := bind_eq_ok h5
    rw [clone_uid_ok _ _ hu1, clone_envs_ok _ hv1, clone_items_ok _ hv2] at ho1
    refine Or.inl ⟨hi, _, out1, i3, ⟨by simp; omega, ?_⟩, push_eq_ok ho1, add1_eq_ok hi3, h6⟩
    simp only [List.getElem_map, RTGroup, RTree]
    exact ⟨e.1, he, e.2⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem drop_map_cons {α β : Type} (f : α → β) (l : List α) (i : Nat) (h : i < l.length) :
    (l.map f).drop i = f l[i] :: (l.map f).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]; simp

theorem index_tree_base {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Pass.Item} (hl : List.Forall₂ RItem l.val l') {t}
    (h : (do
      let v ← cedarc_kernel.irhelp.clone_envs envs
      let v1 ← cedarc_kernel.tree.clone_items l
      ok (core.result.Result.Ok (cedarc_kernel.tree.Tree.Leaf v v1)) :
        Aeneas.Std.Result (core.result.Result cedarc_kernel.tree.Tree cedarc_kernel.err.CompileErr)) =
      ok (.Ok t)) :
    RTree t (.leaf envs' l') := by
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
  rw [clone_envs_ok _ hv, clone_items_ok _ hv1]
  exact ⟨he, hl⟩

/-- `index_tree envs vs i` refines `indexTree (·.2.1) envs (vs.drop i)`. -/
theorem index_tree_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') (vs : alloc.vec.Vec cedarc_kernel.types.Var) :
    ∀ (m : Nat) (i : Usize), vs.val.length - i.val = m →
      ∀ {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Pass.Item},
        List.Forall₂ RItem l.val l' → ∀ {t},
        cedarc_kernel.tree.index_tree envs vs i l = ok (.Ok t) →
        RTree t (indexTree (fun it : Pass.Item => it.2.1) envs' ((vs.val.map absVar).drop i.val) l') := by
  intro m
  induction m with
  | zero =>
    intro i hm l l' hl t h
    rw [cedarc_kernel.tree.index_tree.eq_1] at h
    split at h
    · rw [List.drop_eq_nil_of_le (by simp; omega)]
      exact index_tree_base he hl h
    · rename_i hge; rw [usize_ge_len] at hge; omega
  | succ m ih =>
    intro i hm l l' hl t h
    rw [cedarc_kernel.tree.index_tree.eq_1] at h
    split at h
    · rename_i hge; rw [usize_ge_len] at hge; omega
    · rename_i hge; rw [usize_ge_len] at hge
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨hvl, rfl⟩ := index_eq_ok hv
      obtain ⟨keys, hk, h2⟩ := bind_eq_ok h1
      obtain ⟨gs, hgs, h3⟩ := bind_eq_ok h2
      obtain ⟨rb, hrb, h4⟩ := bind_eq_ok h3
      have ek := pins_rel vs.val[i.val] hl hk
      have eg := pinned_groups_rel item_class_rel.2.2 _ ek hl hgs
      rw [drop_map_cons absVar vs.val i.val hvl]
      simp only [indexTree]
      cases rb with
      | Ok b =>
        have eb := pays_pinned_rel (eg.imp fun _ _ e => e.2.length_eq) hrb
        dsimp only at h4
        split at h4
        · rename_i hb
          rw [if_pos (by rw [← eb]; exact hb)]
          obtain ⟨i2, hi2, h5⟩ := bind_eq_ok h4
          obtain ⟨u, hu, h6⟩ := bind_eq_ok h5
          obtain ⟨rr, hrr, h7⟩ := bind_eq_ok h6
          cases rr with
          | Ok rest =>
            dsimp only at h7
            obtain ⟨v2, hv2, h8⟩ := bind_eq_ok h7
            obtain ⟨v3, hv3, h9⟩ := bind_eq_ok h8
            simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h9; subst h9
            have ei2 := add1_eq_ok hi2
            have er := ih i2 (by omega) (unpinned_rel _ hl hu) hrr
            rw [ei2] at er
            simp only [RTree]
            refine ⟨by rw [clone_var_ok _ _ hv2], ?_, er⟩
            rw [RTGroups_iff]; exact pinned_leaves_rel he eg hv3
          | Err _ => simp at h7
        · rename_i hb
          rw [if_neg (by rw [← eb]; simpa using hb)]
          obtain ⟨i2, hi2, h5⟩ := bind_eq_ok h4
          have := ih i2 (by have := add1_eq_ok hi2; omega) hl h5
          rwa [add1_eq_ok hi2] at this
      | Err _ => simp at h4

/-! ### `splitTree` -/

/-- A group of `splitTree`: a type with its environments, and what `refine` makes of each item. -/
def RGrp (p : (cedarc_kernel.types.Name × alloc.vec.Vec cedarc_kernel.types.Env) ×
      alloc.vec.Vec (Option cedarc_kernel.tree.Item))
    (q : (EntityType × List TypeEnv) × List (Option Pass.Item)) : Prop :=
  REnvGroup p.1 q.1 ∧ List.Forall₂ (ROpt RItem) p.2.val q.2

section
variable {S : Type} (SI : cedarc_kernel.tree.Split S) (s : S)
  (base : List TypeEnv → List Pass.Item → Pass.Tree Pass.Item)
  (refine : List Bool → List TypeEnv → Pass.Item → Option Pass.Item)
  (pays : List Pass.Item → List ((EntityType × List TypeEnv) × List (Option Pass.Item)) → Bool)

/-- The Rust `base`, `refine` and `pays` compute the Lean functions on related arguments. -/
def SplitRel : Prop :=
  (∀ envs envs' l l' t, List.Forall₂ REnv envs.val envs' → List.Forall₂ RItem l.val l' →
      SI.base s envs l = ok (.Ok t) → RTree t (base envs' l')) ∧
  (∀ keep genvs genvs' it it' o, List.Forall₂ REnv genvs.val genvs' → RItem it it' →
      SI.refine s keep genvs it = ok (.Ok o) → ROpt RItem o (refine keep.val genvs' it')) ∧
  (∀ l l' grp grp' b, List.Forall₂ RItem l.val l' → List.Forall₂ RGrp grp.val grp' →
      SI.pays s l grp = ok (.Ok b) → b = pays l' grp')

variable {SI s base refine pays}

theorem keep_of_type_rel (v : cedarc_kernel.types.Var) {envs : alloc.vec.Vec cedarc_kernel.types.Env}
    {envs' : List TypeEnv} (he : List.Forall₂ REnv envs.val envs') {t : cedarc_kernel.types.Name}
    {t' : EntityType} (ht : RName t t') {r} (h : cedarc_kernel.tree.keep_of_type v envs t = ok r) :
    r.val = envs'.map (varType (absVar v) · == t') := by
  have hn := he.length_eq
  have := imap_loop envs.val.length (envs'.map (varType (absVar v) · == t')) (by simp [hn])
    (fun b b' => b = b') _ (fun out i r h => ?_) r h
  · exact List.forall₂_eq_eq_eq ▸ this
  rw [cedarc_kernel.tree.keep_of_type_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    obtain ⟨n, hn1, h2⟩ := bind_eq_ok h1
    obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
    obtain ⟨out1, ho1, h4⟩ := bind_eq_ok h3
    obtain ⟨i3, hi3, h5⟩ := bind_eq_ok h4
    have e := he.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    refine Or.inl ⟨hi, b, out1, i3, ⟨by simp; omega, ?_⟩, push_eq_ok ho1, add1_eq_ok hi3, h5⟩
    simp only [List.getElem_map]
    rw [name_eq_rel (var_type_rel v e hn1) ht hb]
    by_cases q : varType (absVar v) envs'[i.val] = t' <;> simp [q]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem refine_all_rel (hS : SplitRel SI s base refine pays) (keep : alloc.vec.Vec Bool)
    {genvs : alloc.vec.Vec cedarc_kernel.types.Env} {genvs' : List TypeEnv}
    (hg : List.Forall₂ REnv genvs.val genvs') {l : alloc.vec.Vec cedarc_kernel.tree.Item}
    {l' : List Pass.Item} (hl : List.Forall₂ RItem l.val l') {r}
    (h : cedarc_kernel.tree.refine_all SI s keep genvs l = ok (.Ok r)) :
    List.Forall₂ (ROpt RItem) r.val (l'.map (refine keep.val genvs')) := by
  have hn := hl.length_eq
  refine rimap_rel _ (ROpt RItem) (cedarc_kernel.tree.refine_all_loop SI s keep genvs l)
    (fun out i r h => ?_) r h
  rw [cedarc_kernel.tree.refine_all_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    obtain ⟨ro, hro, h2⟩ := bind_eq_ok h1
    cases ro with
    | Ok o =>
      dsimp only at h2
      obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
      obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
      have e := hl.get hxl (by omega)
      simp only [List.get_eq_getElem] at e
      refine Or.inl ⟨by simp; omega, o, out1, i3, ?_, push_eq_ok ho1, add1_eq_ok hi3, h4⟩
      simp only [List.getElem_map]; exact hS.2.1 _ _ _ _ _ _ hg e hro
    | Err _ => simp at h2
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
    exact Or.inr ⟨by simp; omega, h.symm⟩

theorem split_groups_rel (hS : SplitRel SI s base refine pays) (v : cedarc_kernel.types.Var)
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs')
    {gs : alloc.vec.Vec (cedarc_kernel.types.Name × alloc.vec.Vec cedarc_kernel.types.Env)}
    {gs' : List (EntityType × List TypeEnv)} (hg : List.Forall₂ REnvGroup gs.val gs')
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Pass.Item} (hl : List.Forall₂ RItem l.val l')
    {r} (h : cedarc_kernel.tree.split_groups SI s v envs gs l = ok (.Ok r)) :
    List.Forall₂ RGrp r.val
      (gs'.map fun g => (g, l'.map (refine (envs'.map (varType (absVar v) · == g.1)) g.2))) := by
  have hn := hg.length_eq
  refine rimap_rel _ RGrp (cedarc_kernel.tree.split_groups_loop SI s v envs gs l)
    (fun out i r h => ?_) r h
  rw [cedarc_kernel.tree.split_groups_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hxl, rfl⟩ := index_eq_ok hx
    have e := hg.get hxl (by omega)
    simp only [List.get_eq_getElem] at e
    generalize gs.val[i.val] = q at h1 e
    obtain ⟨n, genvs⟩ := q
    simp only [REnvGroup] at e
    try dsimp only at h1
    obtain ⟨keep, hk, h2⟩ := bind_eq_ok h1
    obtain ⟨ro, hro, h3⟩ := bind_eq_ok h2
    cases ro with
    | Ok o =>
      dsimp only at h3
      obtain ⟨n1, hn1, h4⟩ := bind_eq_ok h3
      obtain ⟨v2, hv2, h5⟩ := bind_eq_ok h4
      obtain ⟨out1, ho1, h6⟩ := bind_eq_ok h5
      obtain ⟨i3, hi3, h7⟩ := bind_eq_ok h6
      rw [clone_name_ok _ _ hn1, clone_envs_ok _ hv2] at ho1
      refine Or.inl ⟨by simp; omega, _, out1, i3, ?_, push_eq_ok ho1, add1_eq_ok hi3, h7⟩
      simp only [List.getElem_map, RGrp, REnvGroup]
      refine ⟨⟨e.1, e.2⟩, ?_⟩
      have := refine_all_rel hS keep e.2 hl hro
      rwa [keep_of_type_rel v he e.1 hk] at this
    | Err _ => simp at h3
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
    exact Or.inr ⟨by simp; omega, h.symm⟩

theorem somes_rel {xs : alloc.vec.Vec (Option cedarc_kernel.tree.Item)} {ys : List (Option Pass.Item)}
    (hx : List.Forall₂ (ROpt RItem) xs.val ys) {r} (h : cedarc_kernel.tree.somes xs = ok r) :
    List.Forall₂ RItem r.val (ys.filterMap id) := by
  have hn := hx.length_eq
  have := fm_loop RItem ys id (fun out i => cedarc_kernel.tree.somes_loop xs out i)
    (fun out i r h => ?_) _ 0#usize r [] (by simp) h
  · simpa using this
  rw [cedarc_kernel.tree.somes_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    obtain ⟨hol, rfl⟩ := index_eq_ok ho
    obtain ⟨out1, ho1, h2⟩ := bind_eq_ok h1
    obtain ⟨i3, hi3, h3⟩ := bind_eq_ok h2
    have e := hx.get hol (by omega)
    simp only [List.get_eq_getElem] at e
    refine Or.inl ⟨by omega, i3, add1_eq_ok hi3, ?_⟩
    generalize xs.val[i.val] = ox at e ho1
    generalize ys[i.val] = oy at e ⊢
    cases ox with
    | none =>
      cases oy with
      | none =>
        simp only [Result.ok.injEq] at ho1; subst ho1
        exact Or.inl ⟨rfl, h3⟩
      | some _ => simp [ROpt] at e
    | some it =>
      obtain ⟨y, hy, h4⟩ := bind_eq_ok ho1
      rw [clone_item_ok _ hy] at h4
      cases oy with
      | none => simp [ROpt] at e
      | some it' => exact Or.inr ⟨it', it, out1, rfl, e, push_eq_ok h4, h3⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-- `split_tree vs i envs l` refines `splitTree base refine pays (vs.drop i) envs l`. -/
theorem split_tree_rel (hS : SplitRel SI s base refine pays) (vs : alloc.vec.Vec cedarc_kernel.types.Var) :
    ∀ (m : Nat) (i : Usize), vs.val.length - i.val = m →
      ∀ {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv},
        List.Forall₂ REnv envs.val envs' →
      ∀ {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Pass.Item},
        List.Forall₂ RItem l.val l' → ∀ {t},
        cedarc_kernel.tree.split_tree SI s vs i envs l = ok (.Ok t) →
        RTree t (splitTree base refine pays ((vs.val.map absVar).drop i.val) envs' l') := by
  intro m
  induction m with
  | zero =>
    intro i hm envs envs' he l l' hl t h
    rw [cedarc_kernel.tree.split_tree.eq_1] at h
    split at h
    · rw [List.drop_eq_nil_of_le (by simp; omega)]
      simp only [splitTree]
      exact hS.1 _ _ _ _ _ he hl h
    · rename_i hge; rw [usize_ge_len] at hge; omega
  | succ m ih =>
    intro i hm envs envs' he l l' hl t h
    rw [cedarc_kernel.tree.split_tree.eq_1] at h
    split at h
    · rename_i hge; rw [usize_ge_len] at hge; omega
    · rename_i hge; rw [usize_ge_len] at hge
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨hvl, rfl⟩ := index_eq_ok hv
      obtain ⟨gs, hgs, h2⟩ := bind_eq_ok h1
      have eg := groups_of_rel vs.val[i.val] he hgs
      have hgl := eg.length_eq
      rw [drop_map_cons absVar vs.val i.val hvl]
      simp only [splitTree]
      dsimp only at h2
      split at h2
      · rename_i hle
        rw [UScalar.le_equiv] at hle; simp at hle
        rw [if_pos (by omega)]
        obtain ⟨i3, hi3, h3⟩ := bind_eq_ok h2
        have := ih i3 (by have := add1_eq_ok hi3; omega) he hl h3
        rwa [add1_eq_ok hi3] at this
      · rename_i hle
        rw [UScalar.le_equiv] at hle; simp at hle
        rw [if_neg (by omega)]
        obtain ⟨rg, hrg, h3⟩ := bind_eq_ok h2
        cases rg with
        | Ok grp =>
          have egr := split_groups_rel hS _ he eg hl hrg
          dsimp only at h3
          obtain ⟨rb, hrb, h4⟩ := bind_eq_ok h3
          cases rb with
          | Ok b =>
            have eb := hS.2.2 _ _ _ _ _ hl egr hrb
            dsimp only at h4
            split at h4
            · rename_i hb
              rw [if_pos (by rw [← eb]; exact hb)]
              obtain ⟨i3, hi3, h5⟩ := bind_eq_ok h4
              have ei3 := add1_eq_ok hi3
              obtain ⟨rc, hrc, h6⟩ := bind_eq_ok h5
              cases rc with
              | Ok cs =>
                dsimp only at h6
                obtain ⟨v1, hv1, h7⟩ := bind_eq_ok h6
                simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h7; subst h7
                simp only [RTree]
                refine ⟨by rw [clone_var_ok _ _ hv1], ?_⟩
                rw [RTCases_iff]
                have hgn := egr.length_eq
                rw [cedarc_kernel.tree.split_cases.eq_1] at hrc
                refine rimap_rel _ RTCase (cedarc_kernel.tree.split_cases_loop SI s vs i3 grp)
                  (fun out j r h => ?_) cs hrc
                rw [cedarc_kernel.tree.split_cases_loop.eq_1] at h
                split at h
                · rename_i hj; rw [usize_lt_len] at hj
                  obtain ⟨x, hx, h1⟩ := bind_eq_ok h
                  obtain ⟨hxl, rfl⟩ := index_eq_ok hx
                  have e := egr.get hxl (by omega)
                  simp only [List.get_eq_getElem, List.getElem_map] at e
                  generalize grp.val[j.val] = q at h1 e
                  obtain ⟨⟨n, genvs⟩, os⟩ := q
                  simp only [RGrp, REnvGroup] at e
                  try dsimp only at h1
                  obtain ⟨its, hits, h2⟩ := bind_eq_ok h1
                  obtain ⟨rt, hrt, h3⟩ := bind_eq_ok h2
                  cases rt with
                  | Ok tt =>
                    dsimp only at h3
                    obtain ⟨n1, hn1, h4⟩ := bind_eq_ok h3
                    obtain ⟨out1, ho1, h5⟩ := bind_eq_ok h4
                    obtain ⟨j1, hj1, h6⟩ := bind_eq_ok h5
                    rw [clone_name_ok _ _ hn1] at ho1
                    refine Or.inl ⟨by simp only [List.length_map] at hgn ⊢; omega, _, out1, j1, ?_, push_eq_ok ho1, add1_eq_ok hj1, h6⟩
                    simp only [List.getElem_map, RTCase]
                    refine ⟨e.1.1, ?_⟩
                    have := ih i3 (by omega) e.1.2 (somes_rel e.2 hits) hrt
                    rwa [ei3] at this
                  | Err _ => simp at h3
                · rename_i hj; rw [usize_lt_len] at hj
                  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
                  exact Or.inr ⟨by simp only [List.length_map] at hgn ⊢; omega, h.symm⟩
              | Err _ => simp at h6
            · rename_i hb
              rw [if_neg (by rw [← eb]; simpa using hb)]
              obtain ⟨i3, hi3, h5⟩ := bind_eq_ok h4
              have := ih i3 (by have := add1_eq_ok hi3; omega) he hl h5
              rwa [add1_eq_ok hi3] at this
          | Err _ => simp at h4
        | Err _ => simp at h3

end

/-! ### `dropEmpty` (the level 2 pass) and `phaseTree` -/

theorem dropEmptyClasses_eq {α : Type} : ∀ cs : List (List EntityUID × Pass.Tree α),
    dropEmptyClasses cs = cs.map fun p => (p.1, dropEmpty p.2)
  | [] => by simp [dropEmptyClasses]
  | (_, _) :: cs => by simp [dropEmptyClasses, dropEmptyClasses_eq cs]

theorem dropEmptyCases_eq {α : Type} : ∀ cs : List (EntityType × Pass.Tree α),
    dropEmptyCases cs = cs.map fun p => (p.1, dropEmpty p.2)
  | [] => by simp [dropEmptyCases]
  | (_, _) :: cs => by simp [dropEmptyCases, dropEmptyCases_eq cs]

theorem dropEmptyGroups_eq {α : Type} : ∀ gs : List (EntityUID × Pass.Tree α),
    dropEmptyGroups gs = gs.map fun p => (p.1, dropEmpty p.2)
  | [] => by simp [dropEmptyGroups]
  | (_, _) :: gs => by simp [dropEmptyGroups, dropEmptyGroups_eq gs]

/-- `is_empty_leaf` says whether the Lean tree is a leaf with no item. -/
theorem is_empty_leaf_rel {x : cedarc_kernel.tree.Tree} {x' : Pass.Tree Pass.Item} (hx : RTree x x')
    {b} (h : cedarc_kernel.tree.is_empty_leaf x = ok b) :
    (b = true ∧ ∃ envs', x' = .leaf envs' []) ∨ (b = false ∧ ∀ envs', x' ≠ .leaf envs' []) := by
  unfold cedarc_kernel.tree.is_empty_leaf at h
  cases x <;> cases x' <;> simp only [RTree] at hx
  · rename_i envs items envs' items'
    simp only [Result.ok.injEq] at h
    obtain ⟨-, hi⟩ := hx
    have hl := hi.length_eq
    by_cases h0 : items.val.length = 0
    · have : items' = [] := List.length_eq_zero_iff.1 (by omega)
      have hb : b = true := by
        rw [← h]; simpa [len_eq_zero] using h0
      exact Or.inl ⟨hb, envs', by rw [this]⟩
    · have hb : b = false := by
        rw [← h]; simpa [len_eq_zero] using h0
      refine Or.inr ⟨hb, fun e he => ?_⟩
      simp only [Tree.leaf.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact h0 (by simpa using hl)
  all_goals first
    | (simp only [Result.ok.injEq] at h; subst h; exact Or.inr ⟨rfl, fun _ => by simp⟩)
    | skip

theorem drop_empty_rel_n : ∀ (n : Nat) (t : cedarc_kernel.tree.Tree), trsz t < n →
    ∀ {t'}, RTree t t' → ∀ {r}, cedarc_kernel.tree.drop_empty t = ok r → RTree r (dropEmpty t')
  | 0, _, h, _, _, _, _ => by omega
  | n + 1, t, hn, t', ht, r, h => by
    rw [cedarc_kernel.tree.drop_empty.eq_def] at h
    cases t with
    | Leaf envs items =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      obtain ⟨he, hi⟩ := ht
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_envs_ok _ hv, clone_items_ok _ hv1]
      simp only [dropEmpty, RTree]
      exact ⟨he, hi⟩
    | Action cs =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      rename_i cs'
      rw [RTClasses_iff] at ht
      have hl := ht.length_eq
      simp only [trsz] at hn
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1
      simp only [dropEmpty, dropEmptyClasses_eq, RTree]
      rw [RTClasses_iff]
      rw [cedarc_kernel.tree.drop_empty_classes.eq_1] at hx
      refine imap_loop cs.val.length _ (by simp [hl]) RTClass
        (cedarc_kernel.tree.drop_empty_classes_loop cs) (fun out i r h => ?_) x hx
      rw [cedarc_kernel.tree.drop_empty_classes_loop.eq_1] at h
      split at h
      · rename_i hlt; rw [usize_lt_len] at hlt
        obtain ⟨p, hp, h1⟩ := bind_eq_ok h
        obtain ⟨hpl, rfl⟩ := index_eq_ok hp
        have e := ht.get hpl (by omega)
        have hsz := cvsz_get cs i.val hpl
        simp only [List.get_eq_getElem] at e
        generalize cs.val[i.val] = q at h1 e hsz
        obtain ⟨us, tt⟩ := q
        simp only [RTClass] at e hsz
        try dsimp only at h1
        obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
        obtain ⟨t1, ht1, h3⟩ := bind_eq_ok h2
        obtain ⟨out1, ho, h4⟩ := bind_eq_ok h3
        obtain ⟨i2, hi2, h5⟩ := bind_eq_ok h4
        rw [clone_uids_ok _ _ hv1] at ho
        refine Or.inl ⟨hlt, _, out1, i2, ⟨by simp only [List.length_map]; omega, ?_⟩, push_eq_ok ho, add1_eq_ok hi2, h5⟩
        simp only [List.getElem_map, RTClass]
        exact ⟨e.1, drop_empty_rel_n n tt (by omega) e.2 ht1⟩
      · rename_i hlt; rw [usize_lt_len] at hlt
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩
    | TypeIs v cs =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      rename_i v' cs'
      obtain ⟨rfl, ht⟩ := ht
      rw [RTCases_iff] at ht
      have hl := ht.length_eq
      simp only [trsz] at hn
      obtain ⟨v1, hv1, h1⟩ := bind_eq_ok h
      obtain ⟨x, hx, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_var_ok _ _ hv1]
      simp only [dropEmpty, dropEmptyCases_eq, RTree, true_and]
      rw [RTCases_iff]
      rw [cedarc_kernel.tree.drop_empty_cases.eq_1] at hx
      refine imap_loop cs.val.length _ (by simp [hl]) RTCase
        (cedarc_kernel.tree.drop_empty_cases_loop cs) (fun out i r h => ?_) x hx
      rw [cedarc_kernel.tree.drop_empty_cases_loop.eq_1] at h
      split at h
      · rename_i hlt; rw [usize_lt_len] at hlt
        obtain ⟨p, hp, h1⟩ := bind_eq_ok h
        obtain ⟨hpl, rfl⟩ := index_eq_ok hp
        have e := ht.get hpl (by omega)
        have hsz := nvsz_get cs i.val hpl
        simp only [List.get_eq_getElem] at e
        generalize cs.val[i.val] = q at h1 e hsz
        obtain ⟨nm, tt⟩ := q
        simp only [RTCase] at e hsz
        try dsimp only at h1
        obtain ⟨n1, hn1, h2⟩ := bind_eq_ok h1
        obtain ⟨t1, ht1, h3⟩ := bind_eq_ok h2
        obtain ⟨out1, ho, h4⟩ := bind_eq_ok h3
        obtain ⟨i2, hi2, h5⟩ := bind_eq_ok h4
        rw [clone_name_ok _ _ hn1] at ho
        refine Or.inl ⟨hlt, _, out1, i2, ⟨by simp only [List.length_map]; omega, ?_⟩, push_eq_ok ho, add1_eq_ok hi2, h5⟩
        simp only [List.getElem_map, RTCase]
        exact ⟨e.1, drop_empty_rel_n n tt (by omega) e.2 ht1⟩
      · rename_i hlt; rw [usize_lt_len] at hlt
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩
    | Uid v gs rest =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      rename_i v' gs' rest'
      obtain ⟨rfl, hg, hr⟩ := ht
      rw [RTGroups_iff] at hg
      have hl := hg.length_eq
      simp only [trsz] at hn
      obtain ⟨v1, hv1, h1⟩ := bind_eq_ok h
      obtain ⟨x, hx, h2⟩ := bind_eq_ok h1
      obtain ⟨t1, ht1, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      rw [clone_var_ok _ _ hv1]
      simp only [dropEmpty, dropEmptyGroups_eq, RTree, true_and]
      refine ⟨?_, drop_empty_rel_n n rest (by omega) hr ht1⟩
      rw [RTGroups_iff]
      rw [cedarc_kernel.tree.drop_empty_groups.eq_1] at hx
      refine imap_loop gs.val.length _ (by simp [hl]) RTGroup
        (cedarc_kernel.tree.drop_empty_groups_loop gs) (fun out i r h => ?_) x hx
      rw [cedarc_kernel.tree.drop_empty_groups_loop.eq_1] at h
      split at h
      · rename_i hlt; rw [usize_lt_len] at hlt
        obtain ⟨p, hp, h1⟩ := bind_eq_ok h
        obtain ⟨hpl, rfl⟩ := index_eq_ok hp
        have e := hg.get hpl (by omega)
        have hsz := uvsz_get gs i.val hpl
        simp only [List.get_eq_getElem] at e
        generalize gs.val[i.val] = q at h1 e hsz
        obtain ⟨u, tt⟩ := q
        simp only [RTGroup] at e hsz
        try dsimp only at h1
        obtain ⟨u1, hu1, h2⟩ := bind_eq_ok h1
        obtain ⟨t2, ht2, h3⟩ := bind_eq_ok h2
        obtain ⟨out1, ho, h4⟩ := bind_eq_ok h3
        obtain ⟨i2, hi2, h5⟩ := bind_eq_ok h4
        rw [clone_uid_ok _ _ hu1] at ho
        refine Or.inl ⟨hlt, _, out1, i2, ⟨by simp only [List.length_map]; omega, ?_⟩, push_eq_ok ho, add1_eq_ok hi2, h5⟩
        simp only [List.getElem_map, RTGroup]
        exact ⟨e.1, drop_empty_rel_n n tt (by omega) e.2 ht2⟩
      · rename_i hlt; rw [usize_lt_len] at hlt
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩
    | Seq a b =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      rename_i a' b'
      obtain ⟨ha, hb⟩ := ht
      simp only [trsz] at hn
      obtain ⟨ra, hra, h1⟩ := bind_eq_ok h
      obtain ⟨rb, hrb, h2⟩ := bind_eq_ok h1
      obtain ⟨b1, hb1, h3⟩ := bind_eq_ok h2
      have era := drop_empty_rel_n n a (by omega) ha hra
      have erb := drop_empty_rel_n n b (by omega) hb hrb
      simp only [dropEmpty]
      rcases is_empty_leaf_rel era hb1 with ⟨rfl, envs', he⟩ | ⟨rfl, hne⟩
      · simp only [ite_true, Result.ok.injEq] at h3; subst h3
        rw [he, dropEmptyLeaf_left]; exact erb
      · simp only [Bool.false_eq_true, ite_false] at h3
        obtain ⟨b2, hb2, h4⟩ := bind_eq_ok h3
        rcases is_empty_leaf_rel erb hb2 with ⟨rfl, envs'', he⟩ | ⟨rfl, hne2⟩
        · simp only [ite_true, Result.ok.injEq] at h4; subst h4
          rw [he, dropEmptyLeaf_right _ _ hne]; exact era
        · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at h4; subst h4
          rw [dropEmptyLeaf_keep _ _ hne hne2]; exact ⟨era, erb⟩
    | Halt =>
      dsimp only at h
      cases t' <;> simp only [RTree] at ht
      simp only [Result.ok.injEq] at h; subst h
      simp [dropEmpty, RTree]

/-- `drop_empty` refines `dropEmpty`. -/
theorem drop_empty_rel {t t'} (ht : RTree t t') {r} (h : cedarc_kernel.tree.drop_empty t = ok r) :
    RTree r (dropEmpty t') :=
  drop_empty_rel_n (trsz t + 1) t (by omega) ht h

/-- `phase_tree envs vs` refines `phaseTree (·.2.1) envs vs`: `index_tree`, then `dropEmpty`. -/
theorem phase_tree_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') (vs : alloc.vec.Vec cedarc_kernel.types.Var)
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Pass.Item}
    (hl : List.Forall₂ RItem l.val l') {t}
    (h : cedarc_kernel.tree.phase_tree envs vs l = ok (.Ok t)) :
    RTree t (phaseTree (fun it : Pass.Item => it.2.1) envs' (vs.val.map absVar) l') := by
  unfold cedarc_kernel.tree.phase_tree at h
  obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
  cases r1 with
  | Ok t0 =>
    dsimp only at h1
    obtain ⟨t1, ht1, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
    have := index_tree_rel he vs _ 0#usize rfl hl hr1
    simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at this
    exact drop_empty_rel this ht1
  | Err _ => simp at h1


end KernelProofs
