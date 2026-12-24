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

import CedarcProofs.Lub
import CedarcProofs.Lookup

/-!
# The combinators on slim results

Each Rust combinator, given the slim annotations, expressions and capabilities of the typed
arguments, returns the slim annotation, expression and capabilities of the result of Cedar's
combinator (`typeOfLit`, `typeOfVar`, `typeOfIf`, `typeOfAnd`, `typeOfGetAttr`). The Lean side
needs no lemma beyond unfolding: `slimT` of a node built by a combinator is computed from the
`slimT` of its children by `safeT`, `readsT` and `guardsT` (`Exec/Safe.lean`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.Merged

namespace CedarcProofs

/-- A combinator argument: the result of a child, a dead child counting as an error (`resOf`). -/
def RRes : cedarc_kernel.types.Out → ResultType → Prop
  | .Dead, .error _ => True
  | .Error, .error _ => True
  | .Typed s e cs, .ok (tx, c) => RSlim s (slimT tx) ∧ RExpr e tx.toExpr ∧ RCaps cs c
  | _, _ => False

theorem RRes_resOf {o : cedarc_kernel.types.Out} {r : Option ResultType} (h : ROut o r) : RRes o (resOf r) := by
  cases o <;> rcases r with _ | _ | ⟨tx, c⟩ <;> simp_all [ROut, RRes, resOf]

theorem RSlim_ty {s} {tx : TypedExpr} (h : RSlim s (slimT tx)) : RTy s.ty tx.typeOf := h.1

def boolOf : CedarType → Option BoolType
  | .bool b => some b
  | _ => none

theorem as_bool_rel {t : cedarc_kernel.types.CedarType} {t' : CedarType} (ht : RTy t t') {o}
    (h : cedarc_kernel.lub.as_bool t = ok o) : o.map absBT = boolOf t' := by
  unfold cedarc_kernel.lub.as_bool at h
  cases t <;> cases t' <;> simp only [RTy] at ht <;> dsimp only at h <;>
    (try (simp only [Result.ok.injEq] at h; subst h; rfl))
  all_goals try (simp only [Result.ok.injEq] at h; subst h; simp [boolOf])
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  simp only [Result.ok.injEq] at h1; subst h1
  rw [clone_bt_ok _ _ hb]; simp [ht, boolOf]

theorem is_record_ty_rel {t : cedarc_kernel.types.CedarType} {t' : CedarType} (ht : RTy t t') {b}
    (h : cedarc_kernel.lub.is_record_ty t = ok b) : b = isRecordTy t' := by
  unfold cedarc_kernel.lub.is_record_ty at h
  cases t <;> cases t' <;> simp only [RTy] at ht <;> dsimp only at h <;>
    simp only [Result.ok.injEq] at h <;> subst h <;> rfl

theorem RCaps_nil : RCaps (alloc.vec.Vec.new cedarc_kernel.types.Cap) ∅ := by
  simp [RCaps]

theorem RReads_nil : RReads (alloc.vec.Vec.new cedarc_kernel.types.Read) [] := by
  simp [RReads]

theorem leaf_slim_rel {t : cedarc_kernel.types.CedarType} {t' : CedarType} (ht : RTy t t') {s}
    (h : cedarc_kernel.comb.leaf_slim t = ok s) :
    RSlim s ⟨t', true, some [], []⟩ := by
  unfold cedarc_kernel.comb.leaf_slim at h
  simp only [Result.ok.injEq] at h; subst h
  exact ⟨ht, rfl, RReads_nil, RReads_nil⟩

theorem slimT_lit (p : Prim) (t : CedarType) : slimT (.lit p t) = ⟨t, true, some [], []⟩ := by
  simp [slimT, TypedExpr.typeOf, safeT, readsT, guardsT]

theorem slimT_var (v : Var) (t : CedarType) : slimT (.var v t) = ⟨t, true, some [], []⟩ := by
  simp [slimT, TypedExpr.typeOf, safeT, readsT, guardsT]

/-! ### `typeOfLit` and `typeOfVar` -/

theorem type_of_lit_rel {p : cedarc_kernel.types.Prim} {p' : Prim} (hp : RPrim p p')
    {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env') {o}
    (h : cedarc_kernel.comb.type_of_lit p env = ok o) : ROut o (some (typeOfLit p' env')) := by
  unfold cedarc_kernel.comb.type_of_lit at h
  simp only [rc_new_bind, deref_bind] at h
  cases p <;> cases p' <;> simp only [RPrim] at hp
  · rename_i b b'
    subst hp
    obtain ⟨bt, hbt, h1⟩ := bind_eq_ok h
    obtain ⟨s, hs, h2⟩ := bind_eq_ok h1
    obtain ⟨p1, hp1, h3⟩ := bind_eq_ok h2
    simp only [Result.ok.injEq] at h3; subst h3
    rw [clone_prim_ok _ _ hp1]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hbt <;> subst hbt <;>
      simp only [typeOfLit, Function.comp, Cedar.Validation.ok, ROut, slimT_lit, TypedExpr.toExpr,
        RExpr, RPrim] <;>
      exact ⟨leaf_slim_rel (t' := .bool _) (by simp [RTy, absBT]) hs, trivial, RCaps_nil⟩
  · obtain ⟨s, hs, h2⟩ := bind_eq_ok h
    obtain ⟨p1, hp1, h3⟩ := bind_eq_ok h2
    simp only [Result.ok.injEq] at h3; subst h3
    rw [clone_prim_ok _ _ hp1]
    simp only [typeOfLit, Function.comp, Cedar.Validation.ok, ROut, slimT_lit, TypedExpr.toExpr, RExpr,
      RPrim]
    exact ⟨leaf_slim_rel (t' := .int) (by simp [RTy]) hs, hp, RCaps_nil⟩
  · obtain ⟨s, hs, h2⟩ := bind_eq_ok h
    obtain ⟨p1, hp1, h3⟩ := bind_eq_ok h2
    simp only [Result.ok.injEq] at h3; subst h3
    rw [clone_prim_ok _ _ hp1]
    simp only [typeOfLit, Function.comp, Cedar.Validation.ok, ROut, slimT_lit, TypedExpr.toExpr, RExpr,
      RPrim]
    exact ⟨leaf_slim_rel (t' := .string) (by simp [RTy]) hs, hp, RCaps_nil⟩
  · rename_i u u'
    simp only [deref_bind] at h
    obtain ⟨b, hb, h1⟩ := bind_eq_ok h
    have eb := valid_uid_rel he.1 hp hb
    have hok : ∀ o, (do
        let n ← cedarc_kernel.clone.clone_name u.ty
        let s ← cedarc_kernel.comb.leaf_slim (cedarc_kernel.types.CedarType.Entity n)
        let p1 ← cedarc_kernel.clone.clone_prim (cedarc_kernel.types.Prim.Uid u)
        ok (cedarc_kernel.types.Out.Typed s (cedarc_kernel.types.Expr.Lit p1) (alloc.vec.Vec.new cedarc_kernel.types.Cap))) = ok o →
        ROut o (some (.ok (TypedExpr.lit (.entityUID u') (.entity u'.ty), ∅))) := by
      intro o h
      obtain ⟨n, hn, h2⟩ := bind_eq_ok h
      obtain ⟨s, hs, h3⟩ := bind_eq_ok h2
      obtain ⟨p1, hp1, h4⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq] at h4; subst h4
      rw [clone_prim_ok _ _ hp1]
      rw [clone_name_ok _ _ hn] at hs
      simp only [ROut, slimT_lit, TypedExpr.toExpr, RExpr, RPrim]
      exact ⟨leaf_slim_rel (t' := .entity u'.ty) (by simpa [RTy] using hp.1) hs, hp, RCaps_nil⟩
    simp only [typeOfLit, Function.comp, Cedar.Validation.ok, Cedar.Validation.err]
    split at h1
    · rename_i hb'
      subst eb
      simp only [hb', Bool.true_or, ↓reduceIte]
      exact hok o h1
    · obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
      have eb1 := acts_contain_rel he.2.1 hp hb1
      split at h2
      · rename_i hb2
        subst eb1
        simp only [hb2, Bool.or_true, ↓reduceIte]
        exact hok o h2
      · simp only [Result.ok.injEq] at h2; subst h2
        rename_i hb' hb2
        subst eb eb1
        simp only [Bool.not_eq_true] at hb2 hb'
        simp [hb', hb2, ROut]

theorem type_of_var_rel (v : cedarc_kernel.types.RequestVar) {env : cedarc_kernel.types.Env} {env' : TypeEnv}
    (he : REnv env env') {o} (h : cedarc_kernel.comb.type_of_var v env = ok o) :
    ROut o (some (typeOfVar (absVar v) env')) := by
  unfold cedarc_kernel.comb.type_of_var at h
  simp only [rc_new_bind] at h
  obtain ⟨ty, hty, h1⟩ := bind_eq_ok h
  obtain ⟨s, hs, h2⟩ := bind_eq_ok h1
  obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
  simp only [Result.ok.injEq] at h3; subst h3
  rw [clone_var_ok _ _ hv1]
  obtain ⟨_, _, hpr, hac, hre, hctx⟩ := he
  cases v <;> simp only [deref_bind] at hty <;> obtain ⟨n, hn, h4⟩ := bind_eq_ok hty <;>
    simp only [Result.ok.injEq] at h4 <;> subst h4 <;>
    simp only [typeOfVar, absVar, Function.comp, Cedar.Validation.ok, ROut, slimT_var, TypedExpr.toExpr,
      RExpr] <;> refine ⟨?_, trivial, RCaps_nil⟩
  · rw [clone_name_ok _ _ hn] at hs; exact leaf_slim_rel (by simpa [RTy] using hpr) hs
  · rw [clone_name_ok _ _ hn] at hs; exact leaf_slim_rel (by simpa [RTy] using hac.1) hs
  · rw [clone_name_ok _ _ hn] at hs; exact leaf_slim_rel (by simpa [RTy] using hre) hs
  · simp only [alloc.rc.Rc.Insts.CoreCloneClone.clone, Result.ok.injEq] at hn; subst hn
    exact leaf_slim_rel (by simpa [RTy] using hctx) hs


/-! ### `typeOfIf` and `typeOfAnd` -/

theorem slimT_ite_any (a b c : TypedExpr) (ty : CedarType) (h1 : a.typeOf ≠ .bool .tt)
    (h2 : a.typeOf ≠ .bool .ff) :
    slimT (.ite a b c ty) = ⟨ty, safeT a && safeT b && safeT c,
      catReads (andReads (readsT a) (readsT b) (guardsT a)) (readsT c), []⟩ := by
  simp only [slimT, TypedExpr.typeOf, safeT, readsT, guardsT]
  split <;> simp_all [TypedExpr.typeOf]

theorem slimT_ite_tt (a b c : TypedExpr) (ty : CedarType) (h : a.typeOf = .bool .tt) :
    slimT (.ite a b c ty) = ⟨ty, safeT a && safeT b && safeT c,
      andReads (readsT a) (readsT b) (guardsT a), []⟩ := by
  simp only [slimT, TypedExpr.typeOf, safeT, readsT, guardsT]
  split <;> simp_all [TypedExpr.typeOf]

theorem slimT_ite_ff (a b c : TypedExpr) (ty : CedarType) (h : a.typeOf = .bool .ff) :
    slimT (.ite a b c ty) = ⟨ty, safeT a && safeT b && safeT c,
      catReads (readsT a) (readsT c), []⟩ := by
  simp only [slimT, TypedExpr.typeOf, safeT, readsT, guardsT]
  split <;> simp_all [TypedExpr.typeOf]

theorem slimT_and (a b : TypedExpr) (ty : CedarType) :
    slimT (.and a b ty) = ⟨ty, safeT a && safeT b, andReads (readsT a) (readsT b) (guardsT a),
      guardsT a ++ guardsT b⟩ := by
  simp [slimT, TypedExpr.typeOf, safeT, readsT, guardsT]

theorem ite_slim_rel {s1 s2 s3 : cedarc_kernel.types.Slim} {a b c : TypedExpr}
    (h1 : RSlim s1 (slimT a)) (h2 : RSlim s2 (slimT b)) (h3 : RSlim s3 (slimT c))
    (h1' : a.typeOf ≠ .bool .tt) (h2' : a.typeOf ≠ .bool .ff)
    {ty : cedarc_kernel.types.CedarType} {ty' : CedarType} (ht : RTy ty ty') {s}
    (h : cedarc_kernel.comb.ite_slim s1 s2 s3 ty = ok s) : RSlim s (slimT (.ite a b c ty')) := by
  unfold cedarc_kernel.comb.ite_slim at h
  obtain ⟨t, ht', h4⟩ := bind_eq_ok h
  have e : t = (s2, s3, s1.safe && s2.safe && s3.safe) := by
    revert ht'; cases s1.safe <;> cases s2.safe <;> simp <;> try (intro h; exact h.symm)
  subst e
  try dsimp only at h4
  obtain ⟨o, ho, h5⟩ := bind_eq_ok h4
  obtain ⟨o1, ho1, h6⟩ := bind_eq_ok h5
  simp only [Result.ok.injEq] at h6; subst h6
  rw [slimT_ite_any _ _ _ _ h1' h2']
  have := and_reads_rel h1.2.2.1 h2.2.2.1 h1.2.2.2 ho
  refine ⟨ht, ?_, cat_reads_rel this h3.2.2.1 ho1, RReads_nil⟩
  simp only [slimT] at h1 h2 h3
  simp [h1.2.1, h2.2.1, h3.2.1]

theorem ite_slim_tt_rel {s1 s2 : cedarc_kernel.types.Slim} {a b : TypedExpr}
    (h1 : RSlim s1 (slimT a)) (h2 : RSlim s2 (slimT b)) (ha : a.typeOf = .bool .tt)
    {ty : cedarc_kernel.types.CedarType} {ty' : CedarType} (ht : RTy ty ty') {s}
    (h : cedarc_kernel.comb.ite_slim_tt s1 s2 ty = ok s) : RSlim s (slimT (.ite a b b ty')) := by
  unfold cedarc_kernel.comb.ite_slim_tt at h
  obtain ⟨t, ht', h4⟩ := bind_eq_ok h
  have e : t = (s2, s1.safe && s2.safe) := by
    revert ht'; cases s1.safe <;> cases s2.safe <;> simp <;> try (intro h; exact h.symm)
  subst e
  try dsimp only at h4
  obtain ⟨o, ho, h5⟩ := bind_eq_ok h4
  simp only [Result.ok.injEq] at h5; subst h5
  rw [slimT_ite_tt _ _ _ _ ha]
  refine ⟨ht, ?_, and_reads_rel h1.2.2.1 h2.2.2.1 h1.2.2.2 ho, RReads_nil⟩
  simp only [slimT] at h1 h2
  simp [h1.2.1, h2.2.1]

theorem ite_slim_ff_rel {s1 s3 : cedarc_kernel.types.Slim} {a c : TypedExpr}
    (h1 : RSlim s1 (slimT a)) (h3 : RSlim s3 (slimT c)) (ha : a.typeOf = .bool .ff)
    {ty : cedarc_kernel.types.CedarType} {ty' : CedarType} (ht : RTy ty ty') {s}
    (h : cedarc_kernel.comb.ite_slim_ff s1 s3 ty = ok s) : RSlim s (slimT (.ite a c c ty')) := by
  unfold cedarc_kernel.comb.ite_slim_ff at h
  obtain ⟨t, ht', h4⟩ := bind_eq_ok h
  have e : t = (s3, s1.safe && s3.safe) := by
    revert ht'; cases s1.safe <;> cases s3.safe <;> simp <;> try (intro h; exact h.symm)
  subst e
  try dsimp only at h4
  obtain ⟨o, ho, h5⟩ := bind_eq_ok h4
  simp only [Result.ok.injEq] at h5; subst h5
  rw [slimT_ite_ff _ _ _ _ ha]
  refine ⟨ht, ?_, cat_reads_rel h1.2.2.1 h3.2.2.1 ho, RReads_nil⟩
  simp only [slimT] at h1 h3
  simp [h1.2.1, h3.2.1]

theorem and_slim_rel {s1 s2 : cedarc_kernel.types.Slim} {a b : TypedExpr}
    (h1 : RSlim s1 (slimT a)) (h2 : RSlim s2 (slimT b)) (bt : cedarc_kernel.types.BoolType) {s}
    (h : cedarc_kernel.comb.and_slim s1 s2 bt = ok s) : RSlim s (slimT (.and a b (.bool (absBT bt)))) := by
  unfold cedarc_kernel.comb.and_slim at h
  obtain ⟨t, ht', h4⟩ := bind_eq_ok h
  have e : t = (s2, s1.safe && s2.safe) := by
    revert ht'; cases s1.safe <;> simp <;> try (intro h; exact h.symm)
  subst e
  try dsimp only at h4
  obtain ⟨o, ho, h5⟩ := bind_eq_ok h4
  obtain ⟨v, hv, h6⟩ := bind_eq_ok h5
  simp only [Result.ok.injEq] at h6; subst h6
  rw [slimT_and]
  refine ⟨by simp [RTy], ?_, and_reads_rel h1.2.2.1 h2.2.2.1 h1.2.2.2 ho,
    append_reads_rel h1.2.2.2 h2.2.2.2 hv⟩
  simp only [slimT] at h1 h2
  simp [h1.2.1, h2.2.1]

theorem ite_expr_rel {a b c : cedarc_kernel.types.Expr} {a' b' c' : Expr} (ha : RExpr a a') (hb : RExpr b b')
    (hc : RExpr c c') {e} (h : cedarc_kernel.comb.ite_expr a b c = ok e) : RExpr e (.ite a' b' c') := by
  unfold cedarc_kernel.comb.ite_expr at h
  simp only [rc_new_bind, Result.ok.injEq] at h; subst h
  exact ⟨ha, hb, hc⟩

theorem and_expr_rel {a b : cedarc_kernel.types.Expr} {a' b' : Expr} (ha : RExpr a a') (hb : RExpr b b')
    {e} (h : cedarc_kernel.comb.and_expr a b = ok e) : RExpr e (.and a' b') := by
  unfold cedarc_kernel.comb.and_expr at h
  simp only [rc_new_bind, Result.ok.injEq] at h; subst h
  exact ⟨ha, hb⟩

theorem type_of_if_rel {s1 : cedarc_kernel.types.Slim} {e1 : cedarc_kernel.types.Expr}
    {c1 : alloc.vec.Vec cedarc_kernel.types.Cap} {tx1 : TypedExpr} {c₁ : Capabilities}
    (hs : RSlim s1 (slimT tx1)) (he : RExpr e1 tx1.toExpr) (hc : RCaps c1 c₁)
    {r2 r3 : cedarc_kernel.types.Out} {r₂ r₃ : ResultType} (h2 : RRes r2 r₂) (h3 : RRes r3 r₃) {o}
    (h : cedarc_kernel.comb.type_of_if s1 e1 c1 r2 r3 = ok o) :
    ROut o (some (typeOfIf (tx1, c₁) r₂ r₃)) := by
  unfold cedarc_kernel.comb.type_of_if at h
  simp only [rc_new_bind, deref_bind] at h
  obtain ⟨ob, hob, h1⟩ := bind_eq_ok h
  have eb := as_bool_rel hs.1 hob
  simp only [slimT] at eb
  unfold typeOfIf
  simp only
  generalize hty : tx1.typeOf = t at eb ⊢
  cases ob with
  | none =>
    simp only [Result.ok.injEq] at h1; subst h1
    cases t <;> simp [boolOf] at eb <;> simp [Cedar.Validation.err, ROut]
  | some bt =>
    cases t <;> simp [boolOf] at eb
    rename_i bt'
    subst eb
    cases bt <;> simp only [absBT] <;> dsimp only at h1
    · -- anyBool
      cases r2 <;> cases r₂ <;> simp only [RRes] at h2 <;> dsimp only at h1 <;>
        (try (simp only [Result.ok.injEq] at h1; subst h1; simp [ROut]; done))
      rename_i s2 e2 cs2 p2
      obtain ⟨tx2, c₂⟩ := p2
      cases r3 <;> cases r₃ <;> simp only [RRes] at h3 <;> dsimp only at h1 <;>
        (try (simp only [Result.ok.injEq] at h1; subst h1; simp [ROut]; done))
      rename_i s3 e3 cs3 p3
      obtain ⟨tx3, c₃⟩ := p3
      obtain ⟨o1, ho1, h4⟩ := bind_eq_ok h1
      have el := lub_rel' h2.1.1 h3.1.1 ho1
      simp only [slimT] at el
      simp only [Bind.bind, Except.bind]
      cases o1 <;> cases hl : (tx2.typeOf ⊔ tx3.typeOf) <;> rw [hl] at el <;> simp only [ROptTy] at el <;>
        dsimp only at h4
      · simp only [Result.ok.injEq] at h4; subst h4; simp [Cedar.Validation.err, ROut]
      · rename_i ty ty'
        obtain ⟨s, hs', h5⟩ := bind_eq_ok h4
        obtain ⟨e, he', h6⟩ := bind_eq_ok h5
        obtain ⟨v, hv, h7⟩ := bind_eq_ok h6
        obtain ⟨v1, hv1, h8⟩ := bind_eq_ok h7
        simp only [Result.ok.injEq] at h8; subst h8
        simp only [Cedar.Validation.ok, ROut, TypedExpr.toExpr]
        exact ⟨ite_slim_rel hs h2.1 h3.1 (by rw [hty]; simp [absBT]) (by rw [hty]; simp [absBT]) el hs', ite_expr_rel he h2.2.1 h3.2.1 he',
          caps_inter_rel (caps_union_rel hc h2.2.2 hv) h3.2.2 hv1⟩
    · -- tt
      cases r2 <;> cases r₂ <;> simp only [RRes] at h2 <;> dsimp only at h1 <;>
        (try (simp only [Result.ok.injEq] at h1; subst h1; simp [ROut, Bind.bind, Except.bind]; done))
      rename_i s2 e2 cs2 p2
      obtain ⟨tx2, c₂⟩ := p2
      obtain ⟨ct, hct, h4⟩ := bind_eq_ok h1
      obtain ⟨s, hs', h5⟩ := bind_eq_ok h4
      obtain ⟨e0, he0, h5'⟩ := bind_eq_ok h5
      obtain ⟨e, he', h6⟩ := bind_eq_ok h5'
      obtain ⟨v, hv, h7⟩ := bind_eq_ok h6
      simp only [Result.ok.injEq] at h7; subst h7
      rw [clone_cty_ok' _ _ hct] at hs'
      rw [clone_expr_ok _ _ he0] at he'
      simp only [Bind.bind, Except.bind, Cedar.Validation.ok, ROut, TypedExpr.toExpr]
      exact ⟨ite_slim_tt_rel hs h2.1 (by simpa [absBT] using hty) h2.1.1 hs', ite_expr_rel he h2.2.1 h2.2.1 he',
        caps_union_rel hc h2.2.2 hv⟩
    · -- ff
      cases r3 <;> cases r₃ <;> simp only [RRes] at h3 <;> dsimp only at h1 <;>
        (try (simp only [Result.ok.injEq] at h1; subst h1; simp [ROut, Bind.bind, Except.bind]; done))
      rename_i s3 e3 cs3 p3
      obtain ⟨tx3, c₃⟩ := p3
      obtain ⟨ct, hct, h4⟩ := bind_eq_ok h1
      obtain ⟨s, hs', h5⟩ := bind_eq_ok h4
      obtain ⟨e0, he0, h5'⟩ := bind_eq_ok h5
      obtain ⟨e, he', h6⟩ := bind_eq_ok h5'
      simp only [Result.ok.injEq] at h6; subst h6
      rw [clone_cty_ok' _ _ hct] at hs'
      rw [clone_expr_ok _ _ he0] at he'
      simp only [Bind.bind, Except.bind, Cedar.Validation.ok, ROut, TypedExpr.toExpr]
      exact ⟨ite_slim_ff_rel hs h3.1 (by simpa [absBT] using hty) h3.1.1 hs', ite_expr_rel he h3.2.1 h3.2.1 he', h3.2.2⟩


theorem type_of_and_rel {s1 : cedarc_kernel.types.Slim} {e1 : cedarc_kernel.types.Expr}
    {c1 : alloc.vec.Vec cedarc_kernel.types.Cap} {tx1 : TypedExpr} {c₁ : Capabilities}
    (hs : RSlim s1 (slimT tx1)) (he : RExpr e1 tx1.toExpr) (hc : RCaps c1 c₁)
    {r2 : cedarc_kernel.types.Out} {r₂ : ResultType} (h2 : RRes r2 r₂) {o}
    (h : cedarc_kernel.comb.type_of_and s1 e1 c1 r2 = ok o) :
    ROut o (some (typeOfAnd (tx1, c₁) r₂)) := by
  unfold cedarc_kernel.comb.type_of_and at h
  simp only [rc_new_bind, deref_bind] at h
  obtain ⟨ob, hob, h1⟩ := bind_eq_ok h
  have eb := as_bool_rel hs.1 hob
  simp only [slimT] at eb
  unfold typeOfAnd
  simp only
  generalize hty : tx1.typeOf = t at eb ⊢
  cases ob with
  | none =>
    simp only [Result.ok.injEq] at h1; subst h1
    cases t <;> simp [boolOf] at eb <;> simp [Cedar.Validation.err, ROut]
  | some bt =>
    cases t <;> simp [boolOf] at eb
    rename_i bt'
    subst eb
    cases bt <;> simp only [absBT] <;> (try dsimp only at h1)
    case FF =>
      simp only [Result.ok.injEq] at h1; subst h1
      simp only [Cedar.Validation.ok, ROut]
      exact ⟨hs, he, RCaps_nil⟩
    all_goals
      cases r2 <;> cases r₂ <;> simp only [RRes] at h2 <;> (try dsimp only at h1) <;>
        (try (simp only [Result.ok.injEq] at h1; subst h1; simp [ROut, Bind.bind, Except.bind]; done))
      rename_i s2 e2 cs2 p2
      obtain ⟨tx2, c₂⟩ := p2
      obtain ⟨ob2, hob2, h3⟩ := bind_eq_ok h1
      have eb2 := as_bool_rel h2.1.1 hob2
      simp only [slimT] at eb2
      simp only [Bind.bind, Except.bind]
      generalize hty2 : tx2.typeOf = t2 at eb2 ⊢
      cases ob2 with
      | none =>
        simp only [Result.ok.injEq] at h3; subst h3
        cases t2 <;> simp [boolOf] at eb2 <;> simp [Cedar.Validation.err, ROut]
      | some bt2 =>
        cases t2 <;> simp [boolOf] at eb2
        subst eb2
        cases bt2 <;> simp only [absBT] <;> (try dsimp only at h3)
        all_goals
          obtain ⟨s, hs', h4⟩ := bind_eq_ok h3
          obtain ⟨e, he', h5⟩ := bind_eq_ok h4
        all_goals first
          | (obtain ⟨v, hv, h6⟩ := bind_eq_ok h5
             simp only [Result.ok.injEq] at h6; subst h6
             simp only [Cedar.Validation.ok, ROut, TypedExpr.toExpr]
             exact ⟨and_slim_rel hs h2.1 _ hs', and_expr_rel he h2.2.1 he', caps_union_rel hc h2.2.2 hv⟩)
          | (simp only [Result.ok.injEq] at h5; subst h5
             simp only [Cedar.Validation.ok, ROut, TypedExpr.toExpr]
             exact ⟨and_slim_rel hs h2.1 _ hs', and_expr_rel he h2.2.1 he', RCaps_nil⟩)

/-! ### `typeOfGetAttr` -/

theorem slimT_getAttr (x : TypedExpr) (a : Attr) (ty : CedarType) :
    slimT (.getAttr x a ty) = ⟨ty, isRecordTy x.typeOf && safeT x,
      (readsT x).map (fun r => if isRecordTy x.typeOf then r else (x.toExpr, a) :: r), []⟩ := by
  simp [slimT, TypedExpr.typeOf, safeT, readsT, guardsT]

theorem get_attr_slim_rel {s1 : cedarc_kernel.types.Slim} {e1 : cedarc_kernel.types.Expr} {tx1 : TypedExpr}
    (hs : RSlim s1 (slimT tx1)) (he : RExpr e1 tx1.toExpr) {a : alloc.vec.Vec Std.U8} {a' : Attr}
    (ha : RStr a a') {ty : cedarc_kernel.types.CedarType} {ty' : CedarType} (ht : RTy ty ty') {s}
    (h : cedarc_kernel.comb.get_attr_slim s1 e1 a ty = ok s) : RSlim s (slimT (.getAttr tx1 a' ty')) := by
  unfold cedarc_kernel.comb.get_attr_slim at h
  obtain ⟨rc, hrc, h1⟩ := bind_eq_ok h
  have erc := is_record_ty_rel hs.1 hrc
  simp only [slimT] at erc
  rw [slimT_getAttr]
  obtain ⟨_, hsafe, hreads, _⟩ := hs
  simp only [slimT] at hsafe hreads
  have hb : ∀ b, (if rc = true then ok s1.safe else ok false : Aeneas.Std.Result Bool) = ok b →
      b = (isRecordTy tx1.typeOf && safeT tx1) := by
    intro b hb; subst erc; cases hr : isRecordTy tx1.typeOf <;> simp_all
  revert h1
  revert hreads
  cases s1.reads <;> cases readsT tx1 <;> intro hreads h1 <;> simp only [ROptReads] at hreads <;>
    (try dsimp only at h1)
  · obtain ⟨b, hb', h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    exact ⟨ht, hb b hb', trivial, RReads_nil⟩
  · rename_i r r'
    split at h1
    · rename_i hrc'
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      obtain ⟨b, hb', h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      rw [clone_reads_ok _ _ hv]
      refine ⟨ht, hb b (by simp only [hrc', ↓reduceIte]; exact hb'), ?_, RReads_nil⟩
      have hrc'' : isRecordTy tx1.typeOf = true := by rw [← erc]; exact hrc'
      simp only [ROptReads, Option.map_some, hrc'', ↓reduceIte]
      exact hreads
    · rename_i hrc'
      obtain ⟨e, he', h2⟩ := bind_eq_ok h1
      obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
      obtain ⟨out, ho, h4⟩ := bind_eq_ok h3
      obtain ⟨out1, ho1, h5⟩ := bind_eq_ok h4
      obtain ⟨b, hb', h6⟩ := bind_eq_ok h5
      simp only [Result.ok.injEq] at h6; subst h6
      rw [clone_expr_ok _ _ he', clone_bytes_ok _ _ hv] at ho
      refine ⟨ht, hb b (by simp only [hrc', Bool.false_eq_true, ↓reduceIte]; exact hb'), ?_, RReads_nil⟩
      have hl := hreads.length_eq
      obtain ⟨zs, hzs, hg⟩ := map_loop r.val.length (fun j y => ∃ x, r'[j]? = some x ∧ RRead y x)
        (cedarc_kernel.comb.get_attr_slim_loop r) (by
          intro out i q h
          rw [cedarc_kernel.comb.get_attr_slim_loop.eq_1] at h
          split at h
          · rename_i hi; rw [usize_lt_len] at hi
            obtain ⟨c, hc, h4⟩ := bind_eq_ok h
            obtain ⟨c1', hc1, h5⟩ := bind_eq_ok h4
            obtain ⟨out1, ho1, h6⟩ := bind_eq_ok h5
            obtain ⟨i1, hi1, h7⟩ := bind_eq_ok h6
            obtain ⟨_, rfl⟩ := index_eq_ok hc
            rw [clone_read_ok _ _ hc1] at ho1
            have ec := hreads.get hi (by omega)
            simp only [List.get_eq_getElem] at ec
            exact Or.inl ⟨hi, _, out1, i1, ⟨r'[i.val], List.getElem?_eq_getElem (by omega), ec⟩,
              push_eq_ok ho1, add1_eq_ok hi1, h7⟩
          · rename_i hi; rw [usize_lt_len] at hi
            simp only [Result.ok.injEq] at h
            exact Or.inr ⟨by omega, h.symm⟩) _ _ out1 ho1
      have e2 := forall₂_of_range r' (by simpa [show (0#usize : Usize).val = 0 from rfl, hl] using hg)
      have hrc'' : isRecordTy tx1.typeOf = false := by subst erc; simpa using hrc'
      simp only [ROptReads, Option.map_some, hrc'', Bool.false_eq_true, ↓reduceIte, RReads]
      rw [hzs, push_eq_ok ho]
      exact List.Forall₂.cons ⟨he, ha⟩ (by simpa using e2)

theorem get_attr_in_record_rel {s1 : cedarc_kernel.types.Slim} {e1 : cedarc_kernel.types.Expr} {tx1 : TypedExpr}
    (hs : RSlim s1 (slimT tx1)) (he : RExpr e1 tx1.toExpr)
    {rty : alloc.vec.Vec cedarc_kernel.types.Field} {rty' : RecordType} (hr : RFields rty.val rty'.toList)
    {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {a : alloc.vec.Vec Std.U8} {a' : Attr}
    (ha : RStr a a') {c : alloc.vec.Vec cedarc_kernel.types.Cap} {c' : Capabilities} (hc : RCaps c c')
    (T : CedarType) {o} (h : cedarc_kernel.comb.get_attr_in_record s1 e1 rty x a c = ok o) :
    (o = .Error ∧ ∃ err, getAttrInRecord T rty' x' a' c' = .error err) ∨
    (∃ ty', getAttrInRecord T rty' x' a' c' = .ok (ty', ∅) ∧
      ROut o (some (.ok (TypedExpr.getAttr tx1 a' ty', ∅)))) := by
  rw [RFields_iff] at hr
  unfold cedarc_kernel.comb.get_attr_in_record at h
  simp only [rc_new_bind] at h
  obtain ⟨of, hof, h1⟩ := bind_eq_ok h
  unfold getAttrInRecord
  rw [map_find?_eq]
  rcases find_field_rel hr ha hof with ⟨rfl, hn⟩ | ⟨j, rfl, hj, hs'⟩
  · simp only [Result.ok.injEq] at h1; subst h1
    simp [hn, Cedar.Validation.err]
  · rw [hs']
    dsimp only at h1
    obtain ⟨f, hf, h2⟩ := bind_eq_ok h1
    obtain ⟨hj', rfl⟩ := index_eq_ok hf
    have ef := hr.get hj' hj
    simp only [List.get_eq_getElem] at ef
    obtain ⟨_, hq⟩ := ef
    rw [RQual_iff] at hq
    simp only [Option.map_some]
    have hok : ∀ o, (do
        let ct ← cedarc_kernel.clone.clone_cty rty.val[j.val].ty
        let s ← cedarc_kernel.comb.get_attr_slim s1 e1 a ct
        let v ← cedarc_kernel.clone.clone_bytes a
        ok (cedarc_kernel.types.Out.Typed s (cedarc_kernel.types.Expr.GetAttr e1 v) (alloc.vec.Vec.new cedarc_kernel.types.Cap))) =
          ok o → ROut o (some (.ok (TypedExpr.getAttr tx1 a' (qty rty'.toList[j.val].2), ∅))) := by
      intro o h
      obtain ⟨ct, hct, h3⟩ := bind_eq_ok h
      obtain ⟨s, hs2, h4⟩ := bind_eq_ok h3
      obtain ⟨v, hv, h6⟩ := bind_eq_ok h4
      simp only [Result.ok.injEq] at h6; subst h6
      rw [clone_cty_ok' _ _ hct] at hs2
      rw [clone_bytes_ok _ _ hv]
      exact ⟨get_attr_slim_rel hs he ha hq.1 hs2, by simp only [TypedExpr.toExpr, RExpr]; exact ⟨he, ha⟩,
        RCaps_nil⟩
    rw [hq.2]
    split at h2
    · rename_i hreq
      simp only [hreq, ↓reduceIte, Cedar.Validation.ok]
      exact Or.inr ⟨_, rfl, hok o h2⟩
    · rename_i hreq
      simp only [Bool.not_eq_true] at hreq
      simp only [hreq, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
      have eb := caps_has_attr_rel hc hx ha hb
      split at h3
      · rename_i hb'
        subst eb
        simp only [decide_eq_true_eq] at hb'
        simp only [hb', ↓reduceIte, Cedar.Validation.ok]
        exact Or.inr ⟨_, rfl, hok o h3⟩
      · rename_i hb'
        subst eb
        simp only [decide_eq_true_eq] at hb'
        simp only [Result.ok.injEq] at h3; subst h3
        simp [hb', Cedar.Validation.err]

theorem type_of_get_attr_rel {s1 : cedarc_kernel.types.Slim} {e1 : cedarc_kernel.types.Expr} {tx1 : TypedExpr}
    (hs : RSlim s1 (slimT tx1)) (he : RExpr e1 tx1.toExpr)
    {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {a : alloc.vec.Vec Std.U8} {a' : Attr}
    (ha : RStr a a') {c : alloc.vec.Vec cedarc_kernel.types.Cap} {c' : Capabilities} (hc : RCaps c c')
    {env : cedarc_kernel.types.Env} {env' : TypeEnv} (henv : REnv env env') {o}
    (h : cedarc_kernel.comb.type_of_get_attr s1 e1 x a c env = ok o) :
    ROut o (some (typeOfGetAttr tx1 x' a' c' env')) := by
  have hty := hs.1
  simp only [slimT] at hty
  unfold cedarc_kernel.comb.type_of_get_attr at h
  unfold typeOfGetAttr
  simp only
  revert h
  revert hty
  generalize s1.ty = t
  generalize tx1.typeOf = t'
  intro hty h
  cases t <;> cases t' <;> simp only [RTy] at hty <;> (try dsimp only at h) <;> (try dsimp only) <;>
    (try (simp only [Result.ok.injEq] at h; subst h; simp [Cedar.Validation.err, ROut]; done))
  · -- entity
    rename_i ety ety'
    simp only [deref_bind] at h
    obtain ⟨oi, hoi, h1⟩ := bind_eq_ok h
    unfold EntitySchema.attrs?
    rw [map_find?_eq]
    rcases find_ets_rel henv.1 hty hoi with ⟨rfl, hn⟩ | ⟨i, rfl, hi, hs'⟩
    · simp only [Result.ok.injEq] at h1; subst h1; simp [hn, Cedar.Validation.err, ROut]
    · rw [hs']
      dsimp only at h1
      obtain ⟨ee, hee, h2⟩ := bind_eq_ok h1
      obtain ⟨hi', rfl⟩ := index_eq_ok hee
      have ec := henv.1.get hi' hi
      simp only [List.get_eq_getElem] at ec
      obtain ⟨_, hen⟩ := ec
      simp only [Option.map_some]
      revert h2 hen
      cases env.ets.val[i.val].entry <;> cases env'.ets.toList[i.val].2 <;> intro h2 hen <;>
        simp only [REntry] at hen <;> (try dsimp only at h2)
      · rename_i rty sty
        simp only [EntitySchemaEntry.attrs]
        rcases get_attr_in_record_rel hs he hen.2.1 hx ha hc (.entity ety') h2 with
          ⟨rfl, err, herr⟩ | ⟨ty', hok, hro⟩
        · simp [herr, Bind.bind, Except.bind, ROut]
        · simp only [hok, Bind.bind, Except.bind, Cedar.Validation.ok]; exact hro
      · simp only [Result.ok.injEq] at h2; subst h2
        simp only [EntitySchemaEntry.attrs]
        simp [getAttrInRecord, Map.find?, Map.empty, Map.toList, Cedar.Validation.err, Bind.bind,
          Except.bind, ROut]
  · -- record
    rename_i rty rty'
    simp only [deref_bind] at h
    rcases get_attr_in_record_rel hs he hty hx ha hc (.record rty') h with
      ⟨rfl, err, herr⟩ | ⟨ty', hok, hro⟩
    · simp [herr, Bind.bind, Except.bind, ROut]
    · simp only [hok, Bind.bind, Except.bind, Cedar.Validation.ok]; exact hro

end CedarcProofs
