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

import CedarcProofs.CombAttr

/-!
# The combinators of set and record literals

The bodies of `setOut` and `recordOut` (`MergedTyping.lean:427-436`): `rs.mapM justType`, then
`typeOfSet` (`Typechecker.lean:328`) for a set, the record type `Map.make` of the fields for a
record. The Rust `type_of_set` and `type_of_record` take the elements' results as a `Vec<Out>`
(a dead element is an error, as `resOf` makes it) and read the typed ones with the loops
`outs_typed`, `outs_safe`, `outs_reads`, `outs_exprs`, `outs_lub`, `rec_outs` and `rec_parts`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.Merged

namespace CedarcProofs

/-- A loop that returns `false` at the first index of `l` where `p` fails is `l.all p`. -/
theorem all_rel {β : Type} (l : List β) (p : β → Bool) (L : Usize → Aeneas.Std.Result Bool)
    (step : ∀ i r, L i = ok r →
      (∃ hi : i.val < l.length, (p l[i.val] = false ∧ r = false) ∨
        (p l[i.val] = true ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ L i1 = ok r)) ∨
      (l.length ≤ i.val ∧ r = true))
    {r} (h : L 0#usize = ok r) : r = l.all p := by
  have := all_loop l.length (fun j => ∃ hj : j < l.length, p l[j] = true) L (by
    intro i r h
    rcases step i r h with ⟨hi, ⟨hp, hr⟩ | ⟨hp, i1, hi1, h1⟩⟩ | hd
    · exact Or.inl ⟨hi, Or.inl ⟨fun ⟨_, h⟩ => by simp_all, hr⟩⟩
    · exact Or.inl ⟨hi, Or.inr ⟨⟨hi, hp⟩, i1, hi1, h1⟩⟩
    · exact Or.inr hd) 0#usize r h
  have e : (l.all p = true) ↔ ∀ j, (0#usize : Usize).val ≤ j → j < l.length →
      ∃ hj : j < l.length, p l[j] = true := by
    rw [List.all_eq_true]
    constructor
    · intro hall j _ hj
      exact ⟨hj, hall _ (List.getElem_mem hj)⟩
    · intro hall x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨_, hp⟩ := hall j (Nat.zero_le _) hj
      exact hp
  exact Bool.eq_iff_iff.mpr (this.trans e.symm)

/-- A typed element: its slim annotation and expression. -/
def RTyped : cedarc_kernel.types.Out → TypedExpr → Prop
  | .Typed s e _, tx => RSlim s (slimT tx) ∧ RExpr e tx.toExpr
  | _, _ => False

def isTypedOut : cedarc_kernel.types.Out → Bool
  | .Typed _ _ _ => true
  | _ => false

def outSafe : cedarc_kernel.types.Out → Bool
  | .Typed s _ _ => s.safe
  | _ => true

/-! ### `rs.mapM justType` -/

theorem mapM_justType_ok : ∀ {l : List cedarc_kernel.types.Out} {l' : List ResultType},
    List.Forall₂ RRes l l' → l.all isTypedOut = true →
    ∃ tys, l'.mapM justType = .ok tys ∧ List.Forall₂ RTyped l tys
  | [], [], _, _ => ⟨[], rfl, .nil⟩
  | o :: l, r :: l', .cons ho hl, ha => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨tys, htys, hf⟩ := mapM_justType_ok hl ha2
    cases o <;> simp only [isTypedOut, Bool.false_eq_true] at ha1
    rcases r with _ | ⟨tx, c⟩ <;> simp only [RRes] at ho
    refine ⟨tx :: tys, ?_, .cons ⟨ho.1, ho.2.1⟩ hf⟩
    simp [List.mapM_cons, htys, justType, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem mapM_justType_err : ∀ {l : List cedarc_kernel.types.Out} {l' : List ResultType},
    List.Forall₂ RRes l l' → l.all isTypedOut = false → ∃ e, l'.mapM justType = .error e
  | [], [], _, ha => by simp at ha
  | o :: l, r :: l', .cons ho hl, ha => by
    simp only [List.all_cons, Bool.and_eq_false_iff] at ha
    rcases ha with ha | ha
    · cases o <;> simp only [isTypedOut, reduceCtorEq] at ha <;>
        rcases r with e' | ⟨tx, c⟩ <;> simp only [RRes] at ho <;>
        exact ⟨e', by simp [List.mapM_cons, justType, Except.map, Bind.bind, Except.bind]⟩
    · obtain ⟨e, he⟩ := mapM_justType_err hl ha
      rcases r with e' | ⟨tx, c⟩
      · exact ⟨e', by simp [List.mapM_cons, justType, Except.map, Bind.bind, Except.bind]⟩
      · exact ⟨e, by simp [List.mapM_cons, he, justType, Except.map, Bind.bind, Except.bind]⟩

/-! ### The loops over the elements -/

theorem outs_typed_ok (rs : alloc.vec.Vec cedarc_kernel.types.Out) {b}
    (h : cedarc_kernel.comb_attr.outs_typed rs = ok b) : b = rs.val.all isTypedOut := by
  refine all_rel rs.val _ (cedarc_kernel.comb_attr.outs_typed_loop rs) (fun i r h => ?_) h
  rw [cedarc_kernel.comb_attr.outs_typed_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok ho
    refine Or.inl ⟨hi, ?_⟩
    split at h1 <;> rename_i heq <;> simp only [heq, isTypedOut]
    · simp only [Result.ok.injEq] at h1; exact Or.inl ⟨trivial, h1.symm⟩
    · simp only [Result.ok.injEq] at h1; exact Or.inl ⟨trivial, h1.symm⟩
    · obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
      exact Or.inr ⟨trivial, i1, add1_eq_ok hi1, h2⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem outs_safe_ok (rs : alloc.vec.Vec cedarc_kernel.types.Out) {b}
    (h : cedarc_kernel.comb_attr.outs_safe rs = ok b) : b = rs.val.all outSafe := by
  refine all_rel rs.val _ (cedarc_kernel.comb_attr.outs_safe_loop rs) (fun i r h => ?_) h
  rw [cedarc_kernel.comb_attr.outs_safe_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok ho
    refine Or.inl ⟨hi, ?_⟩
    split at h1 <;> rename_i heq <;> simp only [heq, outSafe]
    · obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
      exact Or.inr ⟨trivial, i1, add1_eq_ok hi1, h2⟩
    · obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
      exact Or.inr ⟨trivial, i1, add1_eq_ok hi1, h2⟩
    · simp only [deref_bind] at h1
      split at h1 <;> rename_i hs
      · obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        exact Or.inr ⟨hs, i1, add1_eq_ok hi1, h2⟩
      · simp only [Result.ok.injEq] at h1
        exact Or.inl ⟨by simpa using hs, h1.symm⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem all_outSafe_eq : ∀ {l : List cedarc_kernel.types.Out} {tys : List TypedExpr},
    List.Forall₂ RTyped l tys → l.all outSafe = safeTs tys
  | [], [], _ => by simp [safeTs]
  | o :: l, tx :: tys, .cons ho hl => by
    cases o <;> simp only [RTyped] at ho
    simp only [List.all_cons, outSafe, safeTs, all_outSafe_eq hl]
    obtain ⟨⟨_, hsafe, _⟩, _⟩ := ho
    simp only [slimT] at hsafe
    rw [hsafe]

theorem outs_reads_inner_ok (out r : alloc.vec.Vec cedarc_kernel.types.Read) {res}
    (h : cedarc_kernel.comb_attr.outs_reads_loop0_loop0 out r 0#usize = ok res) :
    res.val = out.val ++ r.val := by
  obtain ⟨ys, hys, hf⟩ := map_loop r.val.length
    (fun j y => ∃ hj : j < r.val.length, y = r.val[j])
    (fun out j => cedarc_kernel.comb_attr.outs_reads_loop0_loop0 out r j) (by
      intro out i q h
      rw [cedarc_kernel.comb_attr.outs_reads_loop0_loop0.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h3⟩ := bind_eq_ok h
        obtain ⟨y, hy, h4⟩ := bind_eq_ok h3
        obtain ⟨out1, ho1, h5⟩ := bind_eq_ok h4
        obtain ⟨i1, hi1, h6⟩ := bind_eq_ok h5
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        rw [clone_read_ok _ _ hy] at ho1
        exact Or.inl ⟨hi, _, out1, i1, ⟨hi, rfl⟩, push_eq_ok ho1, add1_eq_ok hi1, h6⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ res h
  have h3 : List.Forall₂ Eq ys r.val :=
    map_loop_forall₂ (Q := fun j y => ∃ hj : j < r.val.length, y = r.val[j]) (R := Eq)
      (l := r.val) (by simpa using hf) (fun j hj y hq => by obtain ⟨_, hy⟩ := hq; exact hy)
  rw [List.forall₂_eq_eq_eq] at h3
  rw [hys, h3]

theorem catReads_some_assoc (a b : List (Expr × Attr)) (r : Option (List (Expr × Attr))) :
    catReads (some a) (catReads (some b) r) = catReads (some (a ++ b)) r := by
  cases r <;> simp [catReads]

theorem outs_reads_loop_rel {rs : alloc.vec.Vec cedarc_kernel.types.Out} {tys : List TypedExpr}
    (ht : List.Forall₂ RTyped rs.val tys) :
    ∀ (k : Nat) (i : Usize), rs.val.length - i.val = k →
    ∀ (out : alloc.vec.Vec cedarc_kernel.types.Read) (acc : List (Expr × Attr)), RReads out acc → ∀ r,
      cedarc_kernel.comb_attr.outs_reads_loop0 rs out i = ok r →
      ROptReads r (catReads (some acc) (readsTs (tys.drop i.val))) := by
  have hl := ht.length_eq
  intro k
  induction k with
  | zero =>
    intro i hk out acc hacc r h
    rw [cedarc_kernel.comb_attr.outs_reads_loop0.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      simpa [readsTs, catReads, ROptReads] using hacc
  | succ k ih =>
    intro i hk out acc hacc r h
    rw [cedarc_kernel.comb_attr.outs_reads_loop0.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨o, ho, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok ho
      obtain ⟨hi', hR⟩ := forall₂_idx ht hi
      rw [List.drop_eq_getElem_cons hi', readsTs]
      revert h1 hR
      cases rs.val[i.val] <;> intro h1 hR <;> simp only [RTyped] at hR
      rename_i s e cs
      simp only [deref_bind] at h1
      obtain ⟨⟨_, _, hreads, _⟩, _⟩ := hR
      simp only [slimT] at hreads
      revert h1 hreads
      cases s.reads <;> cases readsT tys[i.val] <;> intro h1 hreads <;> simp only [ROptReads] at hreads
      · simp only [Result.ok.injEq] at h1; subst h1; simp [catReads, ROptReads]
      · rename_i rr rr'
        obtain ⟨out1, ho1, h2⟩ := bind_eq_ok h1
        obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        have e1 : RReads out1 (acc ++ rr') := by
          simp only [RReads, outs_reads_inner_ok _ _ ho1]
          exact List.rel_append hacc hreads
        have := ih i1 (by rw [add1_eq_ok hi1]; omega) out1 _ e1 r h3
        rw [add1_eq_ok hi1] at this
        rw [catReads_some_assoc]; exact this
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem outs_reads_rel {rs : alloc.vec.Vec cedarc_kernel.types.Out} {tys : List TypedExpr}
    (ht : List.Forall₂ RTyped rs.val tys) {r} (h : cedarc_kernel.comb_attr.outs_reads rs = ok r) :
    ROptReads r (readsTs tys) := by
  have := outs_reads_loop_rel ht _ 0#usize rfl _ [] RReads_nil r h
  cases hr : readsTs tys <;> simp_all [catReads]

theorem outs_exprs_rel {rs : alloc.vec.Vec cedarc_kernel.types.Out} {tys : List TypedExpr}
    (ht : List.Forall₂ RTyped rs.val tys) {v} (h : cedarc_kernel.comb_attr.outs_exprs rs = ok v) :
    List.Forall₂ RExpr v.val (tys.map TypedExpr.toExpr) := by
  have hl := ht.length_eq
  obtain ⟨ys, hys, hf⟩ := map_loop rs.val.length
    (fun j y => ∃ x, (tys.map TypedExpr.toExpr)[j]? = some x ∧ RExpr y x)
    (cedarc_kernel.comb_attr.outs_exprs_loop rs) (by
      intro out i q h
      rw [cedarc_kernel.comb_attr.outs_exprs_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨o, ho, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok ho
        obtain ⟨hi', hR⟩ := forall₂_idx ht hi
        revert h1 hR
        cases rs.val[i.val] <;> intro h1 hR <;> simp only [RTyped] at hR
        rename_i s e cs
        obtain ⟨out1, ho1, h2⟩ := bind_eq_ok h1
        obtain ⟨e1, he1, ho2⟩ := bind_eq_ok ho1
        obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        rw [clone_expr_ok _ _ he1] at ho2
        exact Or.inl ⟨hi, e, out1, i1, ⟨tys[i.val].toExpr, by simp [hi'], hR.2⟩, push_eq_ok ho2,
          add1_eq_ok hi1, h3⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ v h
  rw [hys]
  exact forall₂_of_range (tys.map TypedExpr.toExpr) (by simpa [hl] using hf)

/-- `take_exprs`: the expressions of the typed results, moved out. -/
theorem take_exprs_rel {rs : alloc.vec.Vec cedarc_kernel.types.Out} {tys : List TypedExpr}
    (ht : List.Forall₂ RTyped rs.val tys) {v} (h : cedarc_kernel.comb_attr.take_exprs rs = ok v) :
    List.Forall₂ RExpr v.val (tys.map TypedExpr.toExpr) := by
  have hl := ht.length_eq
  refine imap_loop_st rs.val.length _ (by simp [hl]) RExpr (fun j s => RFrom j s rs)
    (fun s => cedarc_kernel.comb_attr.take_exprs_loop s) ?_ rs v (RFrom.refl _) h
  intro a out i r f h
  rw [cedarc_kernel.comb_attr.take_exprs_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨o, a'⟩, ho, h1⟩ := bind_eq_ok h
    obtain ⟨hi', rfl, g⟩ := take_out_from' f ho
    obtain ⟨hit, hR⟩ := forall₂_idx ht hi'
    revert h1 hR
    cases rs.val[i.val] <;> intro h1 hR <;> simp only [RTyped] at hR
    rename_i s e cs
    obtain ⟨out1, ho1, h2⟩ := bind_eq_ok h1
    obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
    have hi1v := add1_eq_ok hi1
    refine Or.inl ⟨by have := f.1; omega, e, a', out1, i1, ⟨by simpa using hit, by simpa using hR.2⟩,
      push_eq_ok ho1, hi1v, hi1v ▸ g, h3⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by have := f.1; omega, h.symm⟩

theorem outs_lub_loop_rel {rs : alloc.vec.Vec cedarc_kernel.types.Out} {tys : List TypedExpr}
    (ht : List.Forall₂ RTyped rs.val tys) :
    ∀ (k : Nat) (i : Usize), rs.val.length - i.val = k →
    ∀ (acc : cedarc_kernel.types.CedarType) (acc' : CedarType), RTy acc acc' → ∀ r,
      cedarc_kernel.comb_attr.outs_lub_loop rs acc i = ok r →
      ROptTy r (((tys.drop i.val).map TypedExpr.typeOf).foldlM lub? acc') := by
  have hl := ht.length_eq
  intro k
  induction k with
  | zero =>
    intro i hk acc acc' hacc r h
    rw [cedarc_kernel.comb_attr.outs_lub_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact hacc
  | succ k ih =>
    intro i hk acc acc' hacc r h
    rw [cedarc_kernel.comb_attr.outs_lub_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨o, ho, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok ho
      obtain ⟨hi', hR⟩ := forall₂_idx ht hi
      rw [List.drop_eq_getElem_cons hi', List.map_cons, List.foldlM_cons]
      revert h1 hR
      cases rs.val[i.val] <;> intro h1 hR <;> simp only [RTyped] at hR
      rename_i s e cs
      simp only [deref_bind] at h1
      obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h1
      have el := lub_rel' hacc hR.1.1 ho1
      simp only [slimT] at el
      revert el h2
      cases o1 <;> cases lub? acc' tys[i.val].typeOf <;> intro h2 el <;> simp only [ROptTy] at el <;>
        dsimp only at h2
      · simp only [Result.ok.injEq] at h2; subst h2; simp [ROptTy, Bind.bind, Option.bind]
      · rename_i t t'
        obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        have := ih i1 (by rw [add1_eq_ok hi1]; omega) t t' el r h3
        rw [add1_eq_ok hi1] at this
        simpa [Bind.bind, Option.bind] using this
    · rename_i hi; rw [usize_lt_len] at hi; omega

/-- The type `typeOfSet` computes for the elements `tys`, if any. -/
def setTy : List TypedExpr → Option CedarType
  | [] => none
  | hd :: tl => (tl.map TypedExpr.typeOf).foldlM lub? hd.typeOf

theorem outs_lub_rel {rs : alloc.vec.Vec cedarc_kernel.types.Out} {tys : List TypedExpr}
    (ht : List.Forall₂ RTyped rs.val tys) {r} (h : cedarc_kernel.comb_attr.outs_lub rs = ok r) :
    ROptTy r (setTy tys) := by
  have hl := ht.length_eq
  unfold cedarc_kernel.comb_attr.outs_lub at h
  dsimp only at h
  split at h
  · rename_i h0
    have : rs.val.length = 0 := by
      have := congrArg UScalar.val h0; simpa [alloc.vec.Vec.len] using this
    simp only [Result.ok.injEq] at h; subst h
    rw [this] at hl
    rw [List.eq_nil_of_length_eq_zero hl.symm]; trivial
  · rename_i h0
    have hpos : 0 < rs.val.length := by
      rcases Nat.eq_zero_or_pos rs.val.length with h' | h'
      · exact absurd (UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.len, h'])) h0
      · exact h'
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok ho
    obtain ⟨hi', hR⟩ := forall₂_idx (k := (0#usize : Usize).val) ht hpos
    cases tys with
    | nil => simp at hi'
    | cons hd tl => ?_
    generalize rs.val[(0#usize : Usize).val] = x at h1 hR
    cases x <;> simp only [RTyped] at hR
    simp only [deref_bind] at h1
    rename_i s e cs
    obtain ⟨acc, hacc, h2⟩ := bind_eq_ok h1
    rw [clone_cty_ok' _ _ hacc] at h2
    have := outs_lub_loop_rel ht _ 1#usize rfl _ _ hR.1.1 r h2
    simp only [slimT] at this
    simpa [setTy, show (1#usize : Usize).val = 1 from rfl] using this

theorem typeOfSet_eq (tys : List TypedExpr) :
    typeOfSet tys = match setTy tys with
      | some ty => .ok (.set tys (.set ty), ∅)
      | none => .error (match tys with
        | [] => .emptySetErr
        | hd :: tl => .incompatibleSetTypes (hd.typeOf :: tl.map TypedExpr.typeOf)) := by
  cases tys with
  | nil => rfl
  | cons hd tl =>
    simp only [typeOfSet, setTy]
    cases (tl.map TypedExpr.typeOf).foldlM lub? hd.typeOf <;> rfl

theorem slimT_set (tys : List TypedExpr) (ty : CedarType) :
    slimT (.set tys ty) = ⟨ty, safeTs tys, readsTs tys, []⟩ := by
  simp [slimT, TypedExpr.typeOf, safeT, readsT, guardsT]

/-- The body of `setOut` (`MergedTyping.lean:427`). -/
theorem type_of_set_rel {rs : alloc.vec.Vec cedarc_kernel.types.Out} {rs' : List ResultType}
    (hr : List.Forall₂ RRes rs.val rs') {o} (h : cedarc_kernel.comb_attr.type_of_set rs = ok o) :
    ROut o (some (do let tys ← rs'.mapM justType; typeOfSet tys)) := by
  unfold cedarc_kernel.comb_attr.type_of_set at h
  simp only [rc_new_bind] at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [outs_typed_ok _ hb] at h1
  cases hall : rs.val.all isTypedOut <;> rw [hall] at h1 <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
  · simp only [Result.ok.injEq] at h1; subst h1
    obtain ⟨e, he⟩ := mapM_justType_err hr hall
    simp [he, Bind.bind, Except.bind, ROut]
  · obtain ⟨tys, htys, ht⟩ := mapM_justType_ok hr hall
    simp only [htys, Bind.bind, Except.bind]
    obtain ⟨ol, hol, h2⟩ := bind_eq_ok h1
    have el := outs_lub_rel ht hol
    rw [typeOfSet_eq]
    revert el h2
    cases ol <;> cases setTy tys <;> intro h2 el <;> simp only [ROptTy] at el <;> dsimp only at h2
    · simp only [Result.ok.injEq] at h2; subst h2; trivial
    · rename_i ty ty'
      obtain ⟨bs, hbs, h3⟩ := bind_eq_ok h2
      obtain ⟨rd, hrd, h4⟩ := bind_eq_ok h3
      obtain ⟨v, hv, h5⟩ := bind_eq_ok h4
      simp only [Result.ok.injEq] at h5; subst h5
      rw [outs_safe_ok _ hbs, all_outSafe_eq ht]
      simp only [ROut, slimT_set, TypedExpr.toExpr, List.map₁_eq_map TypedExpr.toExpr, RExpr]
      exact ⟨⟨el, rfl, outs_reads_rel ht hrd, RReads_nil⟩, (RExprs_iff _ _).mpr (take_exprs_rel ht hv),
        RCaps_nil⟩

/-! ### Record literals -/

/-- A field of a record literal: its name and its value's result. -/
def RFieldRes (p : alloc.vec.Vec Std.U8 × cedarc_kernel.types.Out) (q : Attr × ResultType) : Prop :=
  RStr p.1 q.1 ∧ RRes p.2 q.2

/-- A typed field of a record literal. -/
def RFieldTyped (p : alloc.vec.Vec Std.U8 × cedarc_kernel.types.Out) (q : Attr × TypedExpr) : Prop :=
  RStr p.1 q.1 ∧ RTyped p.2 q.2

theorem rec_outs_ok (ars : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Out)) {rs}
    (h : cedarc_kernel.comb_attr.rec_outs ars = ok rs) : rs.val = ars.val.map Prod.snd := by
  obtain ⟨ys, hys, hf⟩ := map_loop ars.val.length
    (fun j y => ∃ hj : j < ars.val.length, y = ars.val[j].2)
    (cedarc_kernel.comb_attr.rec_outs_loop ars) (by
      intro out i q h
      rw [cedarc_kernel.comb_attr.rec_outs_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨p, hp, h1⟩ := bind_eq_ok h
        obtain ⟨a0, o0⟩ := p
        obtain ⟨_, hp'⟩ := index_eq_ok hp
        have e2 : o0 = ars.val[i.val].2 := by rw [← hp']
        obtain ⟨out1, ho1, h2⟩ := bind_eq_ok h1
        obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        refine Or.inl ⟨hi, o0, out1, i1, ⟨hi, e2⟩, ?_, add1_eq_ok hi1, h3⟩
        cases o0 <;> dsimp only at ho1
        · exact push_eq_ok ho1
        · exact push_eq_ok ho1
        · simp only [rc_clone_bind] at ho1
          obtain ⟨e1, he1, ho3⟩ := bind_eq_ok ho1
          obtain ⟨v, hv, ho4⟩ := bind_eq_ok ho3
          rw [clone_expr_ok _ _ he1, clone_caps_ok _ _ hv] at ho4
          exact push_eq_ok ho4
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ rs h
  have h3 : List.Forall₂ Eq ys (ars.val.map Prod.snd) :=
    map_loop_forall₂ (Q := fun j y => ∃ hj : j < ars.val.length, y = ars.val[j].2) (R := Eq)
      (l := ars.val.map Prod.snd) (by simpa using hf)
      (fun j hj y hq => by obtain ⟨_, hy⟩ := hq; simpa using hy)
  rw [List.forall₂_eq_eq_eq] at h3
  rw [hys, h3]; simp [alloc.vec.Vec.new]

theorem forall₂_map_snd {l : List (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Out)} {l' : List (Attr × ResultType)}
    (h : List.Forall₂ RFieldRes l l') : List.Forall₂ RRes (l.map Prod.snd) (l'.map Prod.snd) := by
  induction h with
  | nil => exact .nil
  | cons hp _ ih => exact .cons hp.2 ih

theorem forall₂_typed_snd {l : List (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Out)} {l' : List (Attr × TypedExpr)}
    (h : List.Forall₂ RFieldTyped l l') : List.Forall₂ RTyped (l.map Prod.snd) (l'.map Prod.snd) := by
  induction h with
  | nil => exact .nil
  | cons hp _ ih => exact .cons hp.2 ih

theorem mapM_field_ok : ∀ {l : List (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Out)}
    {l' : List (Attr × ResultType)},
    List.Forall₂ RFieldRes l l' → (l.map Prod.snd).all isTypedOut = true →
    ∃ atys, (l'.mapM fun ((a₁, r) : Attr × ResultType) => r.map fun ((ty, _) : TypedExpr × Capabilities) => (a₁, ty)) = .ok atys ∧
      List.Forall₂ RFieldTyped l atys
  | [], [], _, _ => ⟨[], rfl, .nil⟩
  | (a, o) :: l, (a', r) :: l', .cons ho hl, ha => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at ha
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨atys, hatys, hf⟩ := mapM_field_ok hl ha2
    cases o <;> simp only [isTypedOut, Bool.false_eq_true] at ha1
    obtain ⟨hn, ho⟩ := ho
    rcases r with _ | ⟨tx, c⟩ <;> simp only [RRes] at ho
    refine ⟨(a', tx) :: atys, ?_, .cons ⟨hn, ho.1, ho.2.1⟩ hf⟩
    rw [List.mapM_cons, hatys]; rfl

theorem mapM_field_err : ∀ {l : List (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Out)}
    {l' : List (Attr × ResultType)},
    List.Forall₂ RFieldRes l l' → (l.map Prod.snd).all isTypedOut = false →
    ∃ e, (l'.mapM fun ((a₁, r) : Attr × ResultType) => r.map fun ((ty, _) : TypedExpr × Capabilities) => (a₁, ty)) = .error e
  | [], [], _, ha => by simp at ha
  | (a, o) :: l, (a', r) :: l', .cons ho hl, ha => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_false_iff] at ha
    obtain ⟨_, ho⟩ := ho
    rcases ha with ha | ha
    · cases o <;> simp only [isTypedOut, reduceCtorEq] at ha <;>
        rcases r with e' | ⟨tx, c⟩ <;> simp only [RRes] at ho <;>
        exact ⟨e', by simp [List.mapM_cons, Except.map, Bind.bind, Except.bind]⟩
    · obtain ⟨e, he⟩ := mapM_field_err hl ha
      rcases r with e' | ⟨tx, c⟩
      · exact ⟨e', by simp [List.mapM_cons, Except.map, Bind.bind, Except.bind]⟩
      · exact ⟨e, by rw [List.mapM_cons, he]; rfl⟩

theorem rec_parts_loop_rel {ars : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Out)}
    {atys : List (Attr × TypedExpr)} (ht : List.Forall₂ RFieldTyped ars.val atys) :
    ∀ (k : Nat) (i : Usize), ars.val.length - i.val = k →
    ∀ es fs (es' : List (Attr × Expr)) (fs' : List (Attr × QualifiedType)),
      List.Forall₂ RAttrExpr es.val es' → List.Forall₂ RFieldP fs.val fs' → ∀ r,
      cedarc_kernel.comb_attr.rec_parts_loop ars es fs i = ok r →
      List.Forall₂ RAttrExpr r.1.val (es' ++ (atys.drop i.val).map fun (a, tx) => (a, tx.toExpr)) ∧
      List.Forall₂ RFieldP r.2.val (fs' ++ (atys.drop i.val).map fun (a, tx) => (a, .required tx.typeOf)) := by
  have hl := ht.length_eq
  intro k
  induction k with
  | zero =>
    intro i hk es fs es' fs' hes hfs r h
    rw [cedarc_kernel.comb_attr.rec_parts_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      simpa using ⟨hes, hfs⟩
  | succ k ih =>
    intro i hk es fs es' fs' hes hfs r h
    rw [cedarc_kernel.comb_attr.rec_parts_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨p, hp, h1⟩ := bind_eq_ok h
      obtain ⟨a0, o0⟩ := p
      obtain ⟨_, hp'⟩ := index_eq_ok hp
      obtain ⟨hi', hR⟩ := forall₂_idx ht hi
      rw [← hp'] at hR
      obtain ⟨hn, hR⟩ := hR
      simp only at hn hR
      rw [List.drop_eq_getElem_cons hi']
      revert h1 hR
      cases o0 <;> intro h1 hR <;> simp only [RTyped] at hR
      rename_i s e cs
      simp only [deref_bind] at h1
      obtain ⟨q, hq, h2⟩ := bind_eq_ok h1
      obtain ⟨v1, hv1, hq1⟩ := bind_eq_ok hq
      obtain ⟨e1, he1, hq2⟩ := bind_eq_ok hq1
      obtain ⟨es2, hes2, hq3⟩ := bind_eq_ok hq2
      obtain ⟨v2, hv2, hq4⟩ := bind_eq_ok hq3
      obtain ⟨ct, hct, hq5⟩ := bind_eq_ok hq4
      obtain ⟨fs2, hfs2, hq6⟩ := bind_eq_ok hq5
      simp only [Result.ok.injEq] at hq6; subst hq6
      rw [clone_bytes_ok _ _ hv1, clone_expr_ok _ _ he1] at hes2
      rw [clone_bytes_ok _ _ hv2, clone_cty_ok' _ _ hct] at hfs2
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      have := ih i1 (by rw [add1_eq_ok hi1]; omega) es2 fs2
        (es' ++ [(atys[i.val].1, atys[i.val].2.toExpr)])
        (fs' ++ [(atys[i.val].1, .required atys[i.val].2.typeOf)])
        (by rw [push_eq_ok hes2]; exact List.rel_append hes (.cons ⟨hn, hR.2⟩ .nil))
        (by rw [push_eq_ok hfs2]; exact List.rel_append hfs (.cons ⟨hn, hR.1.1⟩ .nil)) r h3
      rw [add1_eq_ok hi1] at this
      simp only [List.map_cons, List.append_assoc, List.singleton_append] at this ⊢
      exact this
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem safeTr_eq : ∀ (axs : List (Attr × TypedExpr)), safeTr axs = safeTs (axs.map Prod.snd)
  | [] => by simp [safeTr, safeTs]
  | (_, x) :: axs => by simp [safeTr, safeTs, safeTr_eq axs]

theorem readsTr_eq : ∀ (axs : List (Attr × TypedExpr)), readsTr axs = readsTs (axs.map Prod.snd)
  | [] => by simp [readsTr, readsTs]
  | (_, x) :: axs => by simp [readsTr, readsTs, readsTr_eq axs]

theorem slimT_record (axs : List (Attr × TypedExpr)) (ty : CedarType) :
    slimT (.record axs ty) = ⟨ty, safeTr axs, readsTr axs, []⟩ := by
  simp [slimT, TypedExpr.typeOf, safeT, readsT, guardsT]

/-- The body of `recordOut` (`MergedTyping.lean:432`). -/
theorem type_of_record_rel {ars : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Out)}
    {ars' : List (Attr × ResultType)} (hr : List.Forall₂ RFieldRes ars.val ars') {o}
    (h : cedarc_kernel.comb_attr.type_of_record ars = ok o) :
    ROut o (some (do
      let atys ← ars'.mapM fun ((a₁, r) : Attr × ResultType) => r.map fun ((ty, _) : TypedExpr × Capabilities) => (a₁, ty)
      Cedar.Validation.ok (.record atys (.record (Cedar.Data.Map.make
        (atys.map fun (a, ty) => (a, .required ty.typeOf))))))) := by
  unfold cedarc_kernel.comb_attr.type_of_record at h
  simp only [rc_new_bind] at h
  obtain ⟨rs, hrs, h1⟩ := bind_eq_ok h
  have ers := rec_outs_ok _ hrs
  obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
  rw [outs_typed_ok _ hb, ers] at h2
  cases hall : (ars.val.map Prod.snd).all isTypedOut <;> rw [hall] at h2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
  · simp only [Result.ok.injEq] at h2; subst h2
    obtain ⟨e, he⟩ := mapM_field_err hr hall
    simp [he, Bind.bind, Except.bind, ROut]
  · obtain ⟨atys, hatys, ht⟩ := mapM_field_ok hr hall
    simp only [hatys, Bind.bind, Except.bind]
    have hts : List.Forall₂ RTyped rs.val (atys.map Prod.snd) := by
      rw [ers]; exact forall₂_typed_snd ht
    obtain ⟨p, hp, h3⟩ := bind_eq_ok h2
    obtain ⟨es, fs⟩ := p
    have ep := rec_parts_loop_rel ht _ 0#usize rfl _ _ [] [] .nil .nil _ hp
    simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.nil_append] at ep
    obtain ⟨v, hv, h4⟩ := bind_eq_ok h3
    obtain ⟨bs, hbs, h5⟩ := bind_eq_ok h4
    obtain ⟨rd, hrd, h6⟩ := bind_eq_ok h5
    simp only [Result.ok.injEq] at h6; subst h6
    have ety := canonicalize_make_rel ((RFields_iff _ _).mpr ep.2) hv
    rw [outs_safe_ok _ hbs, all_outSafe_eq hts, ← safeTr_eq]
    have erd := outs_reads_rel hts hrd
    rw [← readsTr_eq] at erd
    simp only [Cedar.Validation.ok, ROut, slimT_record, TypedExpr.toExpr,
      List.map₂_eq_map_snd TypedExpr.toExpr, RExpr]
    exact ⟨⟨ety, rfl, erd, RReads_nil⟩, (RAttrExprs_iff _ _).mpr ep.1, RCaps_nil⟩

theorem setOut_some (rs : List ResultType) :
    setOut (some rs) = some (do let tys ← rs.mapM justType; typeOfSet tys) := by
  simp only [setOut, Option.map_some]

theorem recordOut_some (ars : List (Attr × ResultType)) :
    recordOut (some ars) = some (do
      let atys ← ars.mapM fun ((a₁, r) : Attr × ResultType) =>
        r.map fun ((ty, _) : TypedExpr × Capabilities) => (a₁, ty)
      Cedar.Validation.ok (.record atys (.record (Cedar.Data.Map.make
        (atys.map fun (a, ty) => (a, .required ty.typeOf)))))) := by
  simp only [recordOut, Option.map_some]

end CedarcProofs
