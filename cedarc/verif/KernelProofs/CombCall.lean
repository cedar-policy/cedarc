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

import KernelProofs.CombSet
import CommonProofs.IpAddr
import CommonProofs.DatetimeFmt

/-!
# The combinators of extension calls

The body of `callOut` (`MergedTyping.lean:438`): `rs.mapM justType`, then `typeOfCall`
(`Typechecker.lean:356`), with `typeOfConstructor` (340) and `typeOfIsInRange` (348), and the
slim annotation of the call through `safeCall` and `litStr` (`CedarcSpec/Exec/Safe.lean:54,42`).
`justType` is the test of `outs_typed` (`CombSet.lean`).

`typeOfCall_eq` restates `typeOfCall` through `callTy`, a Lean function in the shape of the
Rust `call_ty`: the type of the call, or `none` where Cedar returns `.extensionErr`. The
constructors' parsers are related by `decimal_parse_rel`, `ip_rel`, `datetime_parse_rel` and
`duration_parse_rel`, of which only `isSome` is used here.
-/

open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.Merged

namespace KernelProofs

theorem isSome_of_map_eq {α β γ : Type} {o : Option α} {p : Option β} {g : α → γ} {g' : β → γ}
    (h : o.map g = p.map g') : o.isSome = p.isSome := by
  rw [← Option.isSome_map (f := g), h, Option.isSome_map]

theorem beq_dec {α : Type} [DecidableEq α] (a b : α) : (a == b) = decide (a = b) := rfl

theorem len_ne_one {α} (a : alloc.vec.Vec α) :
    (alloc.vec.Vec.len a != 1#usize) = true ↔ a.val.length ≠ 1 := by
  simp only [bne_iff_ne, ne_eq, alloc.vec.Vec.len]
  constructor
  · intro h h'; apply h; apply UScalar.eq_of_val_eq; simpa using h'
  · intro h h'; apply h; have := congrArg UScalar.val h'; simpa using this

theorem len_eq_n {α} (a : alloc.vec.Vec α) (n : Usize) :
    alloc.vec.Vec.len a = n ↔ a.val.length = n.val := by
  simp only [alloc.vec.Vec.len]
  constructor
  · intro h; have := congrArg UScalar.val h; simpa using this
  · intro h; apply UScalar.eq_of_val_eq; simpa using h

/-! ### Constructors on a string literal -/

/-- `(mk s).isSome` for the parser `mk` of the constructor `f` in `typeOfCall`; `false` if `f`
    is not a constructor. -/
def ctorAccepts : ExtFun → String → Bool
  | .decimal, s => (Cedar.Spec.Ext.Decimal.parse s).isSome
  | .ip, s => (Cedar.Spec.Ext.IPAddr.ip s).isSome
  | .datetime, s => (Cedar.Spec.Ext.Datetime.parse s).isSome
  | .duration, s => (Cedar.Spec.Ext.Datetime.Duration.parse s).isSome
  | _, _ => false

/-- The string of a one-element list holding a string literal. -/
def litE : List Expr → Option String
  | [.lit (.string s)] => some s
  | _ => none

/-- `typeOfConstructor`'s test on the arguments `xs`, for the parser of `f`. -/
def ctorE (f : ExtFun) (xs : List Expr) : Bool :=
  match litE xs with
  | some s => ctorAccepts f s
  | none => false

def ROptStr : Option (alloc.vec.Vec Std.U8) → Option String → Prop
  | none, none => True
  | some v, some s => RStr v s
  | _, _ => False

/-- The string of a kernel string literal. -/
def litK : cedarc_kernel.types.Expr → Option (alloc.vec.Vec Std.U8)
  | .Lit (.Str s) => some s
  | _ => none

theorem litK_rel {x : cedarc_kernel.types.Expr} {x' : Expr} (hR : RExpr x x') :
    ROptStr (litK x) (litE [x']) := by
  cases x <;> cases x' <;> simp only [RExpr] at hR <;> simp only [litK, litE, ROptStr]
  rename_i p p'
  cases p <;> cases p' <;> simp_all [RPrim]

theorem litE_ne_one {xs : List Expr} (h : xs.length ≠ 1) : litE xs = none := by
  rcases xs with _ | ⟨x, _ | ⟨y, l⟩⟩
  · rfl
  · simp at h
  · cases x <;> try rfl
    rename_i p; cases p <;> rfl

theorem one_rel {α β} {R : α → β → Prop} {xs : List α} {xs' : List β}
    (hx : List.Forall₂ R xs xs') (h1 : xs.length = 1) :
    ∃ x x', xs = [x] ∧ xs' = [x'] ∧ R x x' := by
  rcases hx with _ | @⟨x, x', l, l', hR, hl⟩
  · simp at h1
  · simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at h1
    subst h1
    cases hl
    exact ⟨x, x', rfl, rfl, hR⟩

theorem two_rel {α β} {R : α → β → Prop} {xs : List α} {xs' : List β}
    (hx : List.Forall₂ R xs xs') (h1 : xs.length = 2) :
    ∃ x y x' y', xs = [x, y] ∧ xs' = [x', y'] ∧ R x x' ∧ R y y' := by
  rcases hx with _ | @⟨x, x', l, l', hR, hl⟩
  · simp at h1
  rcases hl with _ | @⟨y, y', l, l', hR', hl'⟩
  · simp at h1
  simp only [List.length_cons] at h1
  have : l.length = 0 := by omega
  rw [List.length_eq_zero_iff] at this; subst this; cases hl'
  exact ⟨x, y, x', y', rfl, rfl, hR, hR'⟩

theorem len_lt_n {α} (a : alloc.vec.Vec α) (n : Usize) :
    (alloc.vec.Vec.len a < n) ↔ a.val.length < n.val := by
  simp only [alloc.vec.Vec.len]
  rw [UScalar.lt_equiv]; simp

theorem ctor_accepts_ok (f : cedarc_kernel.types.ExtFun) {v : alloc.vec.Vec Std.U8} {s : String}
    (hv : RStr v s) {b} (h : cedarc_kernel.comb_call.ctor_accepts f v = ok b) :
    b = ctorAccepts (absExtFun f) s := by
  unfold cedarc_kernel.comb_call.ctor_accepts at h
  cases f
  case Decimal =>
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    have := isSome_of_map_eq (decimal_parse_rel (rstr_entry hv) ho)
    cases o <;> simp only [Result.ok.injEq] at h1 <;> subst h1 <;> exact this
  case Ip =>
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    have := isSome_of_map_eq (ip_rel (rstr_entry hv) ho)
    cases o <;> simp only [Result.ok.injEq] at h1 <;> subst h1 <;> exact this
  case Datetime =>
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    have := isSome_of_map_eq (datetime_parse_rel (rstr_entry hv) ho)
    cases o <;> simp only [Result.ok.injEq] at h1 <;> subst h1 <;> exact this
  case Duration =>
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    have := isSome_of_map_eq (duration_parse_rel (rstr_entry hv) ho)
    cases o <;> simp only [Result.ok.injEq] at h1 <;> subst h1 <;> exact this
  all_goals (simp only [Result.ok.injEq] at h; subst h; rfl)

theorem lit_str_ok {xs : alloc.vec.Vec cedarc_kernel.types.Expr} {xs' : List Expr}
    (hx : List.Forall₂ RExpr xs.val xs') {o} (h : cedarc_kernel.comb_call.lit_str xs = ok o) :
    ROptStr o (litE xs') := by
  unfold cedarc_kernel.comb_call.lit_str at h
  dsimp only at h
  split at h
  · rename_i hne
    simp only [Result.ok.injEq] at h; subst h
    rw [litE_ne_one (by rw [← hx.length_eq]; exact (len_ne_one xs).1 hne)]
    trivial
  · rename_i hne
    have h1 : xs.val.length = 1 := by
      have := (len_ne_one xs).not.1 hne; omega
    obtain ⟨x, x', hxs, rfl, hR⟩ := one_rel hx h1
    obtain ⟨e, he, h2⟩ := bind_eq_ok h
    obtain ⟨hi0, rfl⟩ := index_eq_ok he
    have hk := litK_rel hR
    have e0 : xs.val[(0#usize : Usize).val]'hi0 = x := by
      simp only [show (0#usize : Usize).val = 0 from rfl]; simp [hxs]
    rw [e0] at h2
    cases x <;> try (simp only [Result.ok.injEq] at h2; subst h2; exact hk)
    rename_i p
    cases p <;> try (simp only [Result.ok.injEq] at h2; subst h2; exact hk)
    rename_i s
    simp only [deref_bind] at h2
    obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
    simp only [Result.ok.injEq] at h3; subst h3
    rw [clone_bytes_ok _ _ hv]; exact hk

theorem ctorE_of {f : ExtFun} {xs : List Expr} {o : Option (alloc.vec.Vec Std.U8)}
    (ho : ROptStr o (litE xs)) {b : Bool} (f' : cedarc_kernel.types.ExtFun) (hf : absExtFun f' = f)
    (hb : ∀ v, o = some v → cedarc_kernel.comb_call.ctor_accepts f' v = ok b)
    (hn : o = none → b = false) : b = ctorE f xs := by
  unfold ctorE
  revert ho
  cases o <;> cases hl : litE xs <;> intro ho <;> simp only [ROptStr] at ho
  · exact hn rfl
  · rename_i v s
    rw [← hf]; exact ctor_accepts_ok f' ho (hb v rfl)

theorem type_of_constructor_ok (f : cedarc_kernel.types.ExtFun)
    {xs : alloc.vec.Vec cedarc_kernel.types.Expr} {xs' : List Expr}
    (hx : List.Forall₂ RExpr xs.val xs') {b}
    (h : cedarc_kernel.comb_call.type_of_constructor f xs = ok b) :
    b = ctorE (absExtFun f) xs' := by
  unfold cedarc_kernel.comb_call.type_of_constructor at h
  dsimp only at h
  split at h
  · rename_i hne
    simp only [Result.ok.injEq] at h; subst h
    simp [ctorE, litE_ne_one (by rw [← hx.length_eq]; exact (len_ne_one xs).1 hne)]
  · rename_i hne
    have h1 : xs.val.length = 1 := by
      have := (len_ne_one xs).not.1 hne; omega
    obtain ⟨x, x', hxs, rfl, hR⟩ := one_rel hx h1
    obtain ⟨e, he, h2⟩ := bind_eq_ok h
    obtain ⟨hi0, rfl⟩ := index_eq_ok he
    have hk := litK_rel hR
    have e0 : xs.val[(0#usize : Usize).val]'hi0 = x := by
      simp only [show (0#usize : Usize).val = 0 from rfl]; simp [hxs]
    rw [e0] at h2
    refine ctorE_of hk f rfl (fun v hv => ?_) (fun hv => ?_)
    · cases x <;> simp only [litK, reduceCtorEq] at hv
      rename_i p; cases p <;> simp only [reduceCtorEq, Option.some.injEq] at hv
      subst hv; simp only [deref_bind] at h2; exact h2
    · cases x <;> try (simp only [Result.ok.injEq] at h2; exact h2.symm)
      rename_i p; cases p <;> try (simp only [Result.ok.injEq] at h2; exact h2.symm)
      simp [litK] at hv

theorem safe_ctor_ok (f : cedarc_kernel.types.ExtFun)
    {xs : alloc.vec.Vec cedarc_kernel.types.Expr} {xs' : List Expr}
    (hx : List.Forall₂ RExpr xs.val xs') {b}
    (h : cedarc_kernel.comb_call.safe_ctor f xs = ok b) :
    b = ctorE (absExtFun f) xs' := by
  unfold cedarc_kernel.comb_call.safe_ctor at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  refine ctorE_of (lit_str_ok hx ho) f rfl (fun v hv => ?_) (fun hv => ?_)
  · subst hv; exact h1
  · subst hv; simp only [Result.ok.injEq] at h1; exact h1.symm

/-- `typeOfConstructor`'s test on the arguments `xs`, for the parser `mk`. -/
def litOk {α : Type} (mk : String → Option α) (xs : List Expr) : Bool :=
  match litE xs with
  | some s => (mk s).isSome
  | none => false

theorem typeOfConstructor_eq {α : Type} (mk : String → Option α) (xs : List Expr) (ty : CedarType) :
    typeOfConstructor mk xs ty =
      if litOk mk xs then .ok (ty, ∅) else .error (.extensionErr xs) := by
  rcases xs with _ | ⟨x, _ | ⟨y, l⟩⟩
  · rfl
  · cases x <;> try rfl
    rename_i p
    cases p <;> try rfl
    rename_i s
    simp only [typeOfConstructor, litE, litOk]
    split <;> simp_all [Cedar.Validation.ok, Cedar.Validation.err]
  · cases x <;> try rfl
    rename_i p
    cases p <;> rfl

theorem litStr_eq (tys : List TypedExpr) : litStr tys = litE (tys.map TypedExpr.toExpr) := by
  rcases tys with _ | ⟨tx, _ | ⟨ty, l⟩⟩
  · rfl
  · cases tx <;> (try cases ‹Prim›) <;> simp [litStr, litE, TypedExpr.toExpr]
  · cases tx <;> (try cases ‹Prim›) <;> simp [litStr, litE, TypedExpr.toExpr]

theorem safeCall_eq (f : ExtFun) (tys : List TypedExpr) :
    safeCall f tys = match f with
      | .decimal | .ip | .datetime | .duration => ctorE f (tys.map TypedExpr.toExpr)
      | .offset | .durationSince | .toDate => false
      | _ => true := by
  cases f <;> simp only [safeCall, ctorE, litStr_eq] <;> cases litE (tys.map TypedExpr.toExpr) <;> rfl

theorem safe_call_ok (f : cedarc_kernel.types.ExtFun)
    {es : alloc.vec.Vec cedarc_kernel.types.Expr} {tys : List TypedExpr}
    (he : List.Forall₂ RExpr es.val (tys.map TypedExpr.toExpr)) {b}
    (h : cedarc_kernel.comb_call.safe_call f es = ok b) :
    b = safeCall (absExtFun f) tys := by
  rw [safeCall_eq]
  unfold cedarc_kernel.comb_call.safe_call at h
  cases f
  case Decimal => exact safe_ctor_ok _ he h
  case Ip => exact safe_ctor_ok _ he h
  case Datetime => exact safe_ctor_ok _ he h
  case Duration => exact safe_ctor_ok _ he h
  all_goals (simp only [Result.ok.injEq] at h; subst h; rfl)

/-! ### The types of the arguments -/

theorem ty_ext_ok {o : cedarc_kernel.types.Out} {tx : TypedExpr} (ht : RTyped o tx)
    (e : cedarc_kernel.types.ExtType) {b} (h : cedarc_kernel.comb_call.ty_ext o e = ok b) :
    b = (tx.typeOf == .ext (absExt e)) := by
  cases o <;> simp only [RTyped] at ht
  rename_i s _ _
  have hty : RTy s.ty tx.typeOf := ht.1.1
  unfold cedarc_kernel.comb_call.ty_ext at h
  simp only [deref_bind] at h
  generalize tx.typeOf = t' at hty
  cases hs : s.ty <;> rw [hs] at h hty <;> cases t' <;> simp only [RTy] at hty <;>
    simp only [Result.ok.injEq] at h <;> try (subst h; simp)
  rename_i k e'
  rw [ext_eq_ok _ _ h, ← hty, beq_dec]
  simp

theorem args1_ok {rs : alloc.vec.Vec cedarc_kernel.types.Out} {tys : List TypedExpr}
    (ht : List.Forall₂ RTyped rs.val tys) (e : cedarc_kernel.types.ExtType) {b}
    (h : cedarc_kernel.comb_call.args1 rs e = ok b) :
    b = (tys.map TypedExpr.typeOf == [.ext (absExt e)]) := by
  have hl := ht.length_eq
  unfold cedarc_kernel.comb_call.args1 at h
  dsimp only at h
  split at h
  · rename_i h1
    rw [len_eq_n] at h1
    obtain ⟨o, tx, hrs, rfl, hR⟩ := one_rel ht h1
    obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h
    obtain ⟨hi0, rfl⟩ := index_eq_ok ho1
    have e0 : rs.val[(0#usize : Usize).val]'hi0 = o := by
      simp only [show (0#usize : Usize).val = 0 from rfl]; simp [hrs]
    rw [e0] at h2
    rw [ty_ext_ok hR e h2]
    simp only [beq_dec]; simp; rfl
  · rename_i h1
    rw [len_eq_n] at h1
    simp only [Result.ok.injEq] at h; subst h
    symm; simp only [beq_eq_false_iff_ne, ne_eq]
    intro h2
    have := congrArg List.length h2
    simp only [List.length_map, List.length_singleton] at this
    exact h1 (by simp; omega)

theorem args2_ok {rs : alloc.vec.Vec cedarc_kernel.types.Out} {tys : List TypedExpr}
    (ht : List.Forall₂ RTyped rs.val tys) (e1 e2 : cedarc_kernel.types.ExtType) {b}
    (h : cedarc_kernel.comb_call.args2 rs e1 e2 = ok b) :
    b = (tys.map TypedExpr.typeOf == [.ext (absExt e1), .ext (absExt e2)]) := by
  have hl := ht.length_eq
  unfold cedarc_kernel.comb_call.args2 at h
  dsimp only at h
  split at h
  · rename_i h1
    rw [len_eq_n] at h1
    obtain ⟨o, o', tx, tx', hrs, rfl, hR, hR'⟩ := two_rel ht h1
    obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h
    obtain ⟨hi0, rfl⟩ := index_eq_ok ho1
    have e0 : rs.val[(0#usize : Usize).val]'hi0 = o := by
      simp only [show (0#usize : Usize).val = 0 from rfl]; simp [hrs]
    rw [e0] at h2
    obtain ⟨c, hc, h3⟩ := bind_eq_ok h2
    rw [ty_ext_ok hR e1 hc] at h3
    simp only [List.map_cons, List.map_nil]
    cases h0 : (tx.typeOf == .ext (absExt e1)) <;> simp only [h0] at h3 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h3
    · subst h3; simp only [beq_dec] at h0 ⊢; simp at h0; simp [h0]
    · obtain ⟨o2, ho2, h4⟩ := bind_eq_ok h3
      obtain ⟨hi1, rfl⟩ := index_eq_ok ho2
      have e1 : rs.val[(1#usize : Usize).val]'hi1 = o' := by
        simp only [show (1#usize : Usize).val = 1 from rfl]; simp [hrs]
      rw [e1] at h4
      rw [ty_ext_ok hR' e2 h4]
      simp only [beq_dec] at h0 ⊢; simp at h0; simp [h0]; rfl
  · rename_i h1
    rw [len_eq_n] at h1
    simp only [Result.ok.injEq] at h; subst h
    symm; simp only [beq_eq_false_iff_ne, ne_eq]
    intro h2
    have := congrArg List.length h2
    simp only [List.length_map, List.length_cons, List.length_nil] at this
    exact h1 (by simp; omega)

/-- `typeOfIsInRange`'s test on the argument types, in the shape of the Rust. -/
def inRangeB (ts : List CedarType) : Bool :=
  decide (2 ≤ ts.length) && ts.all (· == .ext .ipAddr)

theorem type_of_is_in_range_ok {rs : alloc.vec.Vec cedarc_kernel.types.Out} {tys : List TypedExpr}
    (ht : List.Forall₂ RTyped rs.val tys) {b}
    (h : cedarc_kernel.comb_call.type_of_is_in_range rs = ok b) :
    b = inRangeB (tys.map TypedExpr.typeOf) := by
  have hl := ht.length_eq
  unfold cedarc_kernel.comb_call.type_of_is_in_range at h
  dsimp only at h
  split at h
  · rename_i h1
    rw [len_lt_n] at h1
    simp only [Result.ok.injEq] at h; subst h
    simp only [inRangeB, List.length_map]
    have : ¬ 2 ≤ tys.length := by simp at h1; omega
    simp [this]
  · rename_i h1
    rw [len_lt_n] at h1
    have h2 : 2 ≤ rs.val.length := by simp at h1; omega
    have h2' : 2 ≤ tys.length := by omega
    obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h
    obtain ⟨hi0, rfl⟩ := index_eq_ok ho1
    obtain ⟨hk0, hR0⟩ := forall₂_idx (k := (0#usize : Usize).val) ht hi0
    obtain ⟨c, hc, h4⟩ := bind_eq_ok h3
    rw [ty_ext_ok hR0 _ hc] at h4
    simp only [absExt, show (0#usize : Usize).val = 0 from rfl] at h4
    have key : (inRangeB (tys.map TypedExpr.typeOf) = true) ↔
        ∀ j (hj : j < tys.length), tys[j].typeOf = .ext .ipAddr := by
      simp only [inRangeB, List.length_map, h2', decide_true, Bool.true_and, List.all_eq_true,
        List.mem_map, beq_iff_eq]
      constructor
      · intro ha j hj; exact ha _ ⟨tys[j], List.getElem_mem _, rfl⟩
      · rintro ha t ⟨tx, hm, rfl⟩
        obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hm
        exact ha j hj'
    rw [Bool.eq_iff_iff, key]
    by_cases h0 : tys[0].typeOf = .ext .ipAddr
    · have hb0 : (tys[0].typeOf == .ext .ipAddr) = true := beq_iff_eq.mpr h0
      simp only [hb0, ↓reduceIte] at h4
      have := all_loop rs.val.length
        (fun j => ∃ hj : j < tys.length, (tys[j].typeOf == .ext .ipAddr) = true)
        (cedarc_kernel.comb_call.type_of_is_in_range_loop rs) (by
          intro i r h
          rw [cedarc_kernel.comb_call.type_of_is_in_range_loop.eq_1] at h
          split at h
          · rename_i hi; rw [usize_lt_len] at hi
            obtain ⟨o, ho, h1⟩ := bind_eq_ok h
            obtain ⟨_, rfl⟩ := index_eq_ok ho
            obtain ⟨hi', hR⟩ := forall₂_idx ht hi
            obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
            rw [ty_ext_ok hR _ hc] at h2
            simp only [absExt] at h2
            refine Or.inl ⟨hi, ?_⟩
            cases hc' : (tys[i.val].typeOf == .ext .ipAddr) <;> simp only [hc'] at h2 <;>
              simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h2
            · exact Or.inl ⟨fun ⟨_, h⟩ => by simp_all, h2.symm⟩
            · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
              exact Or.inr ⟨⟨hi', hc'⟩, i1, add1_eq_ok hi1, h3⟩
          · rename_i hi; rw [usize_lt_len] at hi
            simp only [Result.ok.injEq] at h
            exact Or.inr ⟨by omega, h.symm⟩) 1#usize b h4
      rw [this]
      simp only [show (1#usize : Usize).val = 1 from rfl]
      constructor
      · intro ha j hj
        cases j with
        | zero => exact h0
        | succ j =>
          obtain ⟨_, hp⟩ := ha (j + 1) (by omega) (by omega)
          exact beq_iff_eq.mp hp
      · intro ha j _ hj
        exact ⟨by omega, beq_iff_eq.mpr (ha j (by omega))⟩
    · have hb0 : (tys[0].typeOf == .ext .ipAddr) = false := by
        rw [beq_dec]; simpa using h0
      simp only [hb0, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h4
      subst h4
      simp only [Bool.false_eq_true, false_iff, Classical.not_forall]
      exact ⟨0, by omega, h0⟩

theorem typeOfIsInRange_eq (tys : List TypedExpr) (xs : List Expr) :
    typeOfIsInRange tys xs = if inRangeB (tys.map TypedExpr.typeOf)
      then .ok (.call .isInRange tys (.bool .anyBool), ∅) else .error (.extensionErr xs) := by
  unfold typeOfIsInRange
  generalize tys.map TypedExpr.typeOf = ts
  rcases ts with _ | ⟨t, _ | ⟨u, r⟩⟩
  · rfl
  · cases t <;> (try cases ‹ExtType›) <;> rfl
  · cases t <;> (try cases ‹ExtType›) <;> simp [inRangeB, Cedar.Validation.ok, Cedar.Validation.err]

/-! ### `typeOfCall` -/

def ifTy (b : Bool) (ty : CedarType) : Option CedarType := if b then some ty else none

/-- The type of `typeOfCall f tys xs` (`Typechecker.lean:356`), `ts` the types of `tys`, in the
    shape of the Rust `call_ty`; `none` for `.extensionErr xs`. -/
def callTy (f : ExtFun) (ts : List CedarType) (xs : List Expr) : Option CedarType :=
  match f with
  | .decimal => ifTy (ctorE .decimal xs) (.ext .decimal)
  | .ip => ifTy (ctorE .ip xs) (.ext .ipAddr)
  | .datetime => ifTy (ctorE .datetime xs) (.ext .datetime)
  | .duration => ifTy (ctorE .duration xs) (.ext .duration)
  | .lessThan | .lessThanOrEqual | .greaterThan | .greaterThanOrEqual =>
    ifTy (ts == [.ext .decimal, .ext .decimal]) (.bool .anyBool)
  | .isIpv4 | .isIpv6 | .isLoopback | .isMulticast => ifTy (ts == [.ext .ipAddr]) (.bool .anyBool)
  | .isInRange => ifTy (inRangeB ts) (.bool .anyBool)
  | .offset => ifTy (ts == [.ext .datetime, .ext .duration]) (.ext .datetime)
  | .durationSince => ifTy (ts == [.ext .datetime, .ext .datetime]) (.ext .duration)
  | .toDate => ifTy (ts == [.ext .datetime]) (.ext .datetime)
  | .toTime => ifTy (ts == [.ext .datetime]) (.ext .duration)
  | .toMilliseconds | .toSeconds | .toMinutes | .toHours | .toDays =>
    ifTy (ts == [.ext .duration]) .int

theorem typeOfCall_eq (f : ExtFun) (tys : List TypedExpr) (xs : List Expr) :
    typeOfCall f tys xs = match callTy f (tys.map TypedExpr.typeOf) xs with
      | some ty => .ok (.call f tys ty, ∅)
      | none => .error (.extensionErr xs) := by
  cases f
  case decimal =>
    simp only [typeOfCall, callTy, typeOfConstructor_eq, ifTy]
    have : ctorE .decimal xs = litOk Cedar.Spec.Ext.Decimal.decimal xs := by
      unfold ctorE litOk; cases litE xs <;> rfl
    rw [this]; cases litOk _ xs <;> rfl
  case ip =>
    simp only [typeOfCall, callTy, typeOfConstructor_eq, ifTy]
    have : ctorE .ip xs = litOk Cedar.Spec.Ext.IPAddr.ip xs := by
      unfold ctorE litOk; cases litE xs <;> rfl
    rw [this]; cases litOk _ xs <;> rfl
  case datetime =>
    simp only [typeOfCall, callTy, typeOfConstructor_eq, ifTy]
    have : ctorE .datetime xs = litOk Cedar.Spec.Ext.Datetime.parse xs := by
      unfold ctorE litOk; cases litE xs <;> rfl
    rw [this]; cases litOk _ xs <;> rfl
  case duration =>
    simp only [typeOfCall, callTy, typeOfConstructor_eq, ifTy]
    have : ctorE .duration xs = litOk Cedar.Spec.Ext.Datetime.Duration.parse xs := by
      unfold ctorE litOk; cases litE xs <;> rfl
    rw [this]; cases litOk _ xs <;> rfl
  case isInRange =>
    simp only [typeOfCall, callTy, typeOfIsInRange_eq, ifTy]
    split <;> rfl
  all_goals (simp only [typeOfCall, callTy, ifTy]
             split <;> simp_all [Cedar.Validation.ok, Cedar.Validation.err, beq_iff_eq])
  -- left: the last arm of `typeOfCall` for the one-argument functions
  all_goals (rename_i hn
             rw [ite_eq_right (by
               simp only [beq_iff_eq, List.map_eq_singleton_iff, not_exists, not_and]
               intro x hx; exact hn x hx)])

theorem ty_if_rel {b : Bool} {t : cedarc_kernel.types.CedarType} {t' : CedarType} (ht : RTy t t') {o}
    (h : cedarc_kernel.comb_call.ty_if b t = ok o) : ROptTy o (ifTy b t') := by
  unfold cedarc_kernel.comb_call.ty_if at h
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h <;> subst h <;>
    simp [ifTy, ROptTy, ht]

/-- The Rust `call_ty` is `callTy`, the arguments typed `tys`. -/
theorem call_ty_ok (f : cedarc_kernel.types.ExtFun) {rs : alloc.vec.Vec cedarc_kernel.types.Out}
    {tys : List TypedExpr} (ht : List.Forall₂ RTyped rs.val tys)
    {xs : alloc.vec.Vec cedarc_kernel.types.Expr} {xs' : List Expr}
    (hx : List.Forall₂ RExpr xs.val xs') {o}
    (h : cedarc_kernel.comb_call.call_ty f rs xs = ok o) :
    ROptTy o (callTy (absExtFun f) (tys.map TypedExpr.typeOf) xs') := by
  unfold cedarc_kernel.comb_call.call_ty at h
  cases f <;> obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  all_goals first
    | (rw [type_of_constructor_ok _ hx hb] at h1; exact ty_if_rel (by simp [RTy, absExt]) h1)
    | (rw [args1_ok ht _ hb] at h1; exact ty_if_rel (by simp [RTy, absExt, absBT]) h1)
    | (rw [args2_ok ht _ _ hb] at h1; exact ty_if_rel (by simp [RTy, absExt, absBT]) h1)
    | (rw [type_of_is_in_range_ok ht hb] at h1; exact ty_if_rel (by simp [RTy, absBT]) h1)

theorem slimT_call (f : ExtFun) (tys : List TypedExpr) (ty : CedarType) :
    slimT (.call f tys ty) =
      ⟨ty, safeCall f tys && safeTs tys, if safeCall f tys then readsTs tys else none, []⟩ := by
  simp [slimT, TypedExpr.typeOf, safeT, readsT, guardsT]

theorem call_slim_rel (f : cedarc_kernel.types.ExtFun) {rs : alloc.vec.Vec cedarc_kernel.types.Out}
    {tys : List TypedExpr} (ht : List.Forall₂ RTyped rs.val tys)
    {es : alloc.vec.Vec cedarc_kernel.types.Expr}
    (he : List.Forall₂ RExpr es.val (tys.map TypedExpr.toExpr))
    {ty : cedarc_kernel.types.CedarType} {ty' : CedarType} (hty : RTy ty ty') {s}
    (h : cedarc_kernel.comb_call.call_slim f rs es ty = ok s) :
    RSlim s (slimT (.call (absExtFun f) tys ty')) := by
  unfold cedarc_kernel.comb_call.call_slim at h
  obtain ⟨ok1, hok, h1⟩ := bind_eq_ok h
  have hok' := safe_call_ok f he hok
  obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
  obtain ⟨rd, hrd, h3⟩ := bind_eq_ok h2
  obtain ⟨o1, ho1, h4⟩ := bind_eq_ok h3
  simp only [Result.ok.injEq] at h4; subst h4
  have hb' : b = (ok1 && rs.val.all outSafe) := by
    cases ok1 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hb
    · simp [hb]
    · rw [outs_safe_ok _ hb]; simp
  have hr := opt_reads_rel (outs_reads_rel ht hrd) ok1 ho1
  rw [slimT_call]
  subst hok'
  refine ⟨hty, ?_, hr, RReads_nil⟩
  rw [hb', all_outSafe_eq ht]

/-- The body of `callOut` (`MergedTyping.lean:438`). -/
theorem type_of_call_rel (f : cedarc_kernel.types.ExtFun) {rs : alloc.vec.Vec cedarc_kernel.types.Out}
    {rs' : List ResultType} (hr : List.Forall₂ RRes rs.val rs')
    {xs : alloc.vec.Vec cedarc_kernel.types.Expr} {xs' : List Expr}
    (hx : List.Forall₂ RExpr xs.val xs') {o}
    (h : cedarc_kernel.comb_call.type_of_call f rs xs = ok o) :
    ROut o (some (do let tys ← rs'.mapM justType; typeOfCall (absExtFun f) tys xs')) := by
  unfold cedarc_kernel.comb_call.type_of_call at h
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
    obtain ⟨ot, hot, h2⟩ := bind_eq_ok h1
    have el := call_ty_ok f ht hx hot
    rw [typeOfCall_eq]
    revert el h2
    cases ot <;> cases callTy (absExtFun f) (tys.map TypedExpr.typeOf) xs' <;> intro h2 el <;>
      simp only [ROptTy] at el <;> dsimp only at h2
    · simp only [Result.ok.injEq] at h2; subst h2; trivial
    · rename_i ty ty'
      obtain ⟨es, hes, h3⟩ := bind_eq_ok h2
      obtain ⟨s, hs, h4⟩ := bind_eq_ok h3
      obtain ⟨ef, hef, h5⟩ := bind_eq_ok h4
      simp only [Result.ok.injEq] at h5; subst h5
      rw [clone_ext_fun_ok _ _ hef]
      have he := outs_exprs_rel ht hes
      simp only [ROut, TypedExpr.toExpr, List.map₁_eq_map TypedExpr.toExpr, RExpr]
      exact ⟨call_slim_rel f ht he el hs, ⟨trivial, (RExprs_iff _ _).mpr he⟩, RCaps_nil⟩

theorem callOut_some (xfn : ExtFun) (env : TypeEnv) (y : Expr) (c : Capabilities)
    (rs : List ResultType) :
    callOut xfn (env, some (y, c)) (some rs) =
      some (do let tys ← rs.mapM justType; typeOfCall xfn tys (elemsE y)) := rfl

end KernelProofs
