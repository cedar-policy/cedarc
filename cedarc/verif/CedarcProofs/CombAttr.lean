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

import CedarcProofs.CombBinary
import CedarcProofs.Canon

/-!
# The combinators of `||`, `has`, the `has` chain, sets and records

`typeOfOr`, `hasAttrInRecord`, `typeOfHasAttr`, `typeOfExtHasAttr` and `typeOfSet`
(`Typechecker.lean:107-334`), and the bodies of `extHasAttrOut`, `setOut` and `recordOut`
(`MergedTyping.lean:415-436`). The Rust `has_attr_ty`, `get_attr_ty` and
`type_of_ext_has_attr` work on the operand's type; `hasAttrTy`, `getAttrTy` and `extHasAttrTy`
are Lean functions in that shape with Cedar's error values, and `typeOfHasAttr_eq`,
`typeOfGetAttr_eq` and `typeOfExtHasAttr_eq` state Cedar's combinators through them.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.Merged

namespace CedarcProofs

/-! ### `typeOfOr` -/

theorem slimT_or (a b : TypedExpr) (ty : CedarType) :
    slimT (.or a b ty) = ⟨ty, safeT a && safeT b, catReads (readsT a) (readsT b), []⟩ := by
  simp [slimT, TypedExpr.typeOf, safeT, readsT, guardsT]

theorem or_slim_rel {s1 s2 : cedarc_kernel.types.Slim} {a b : TypedExpr}
    (h1 : RSlim s1 (slimT a)) (h2 : RSlim s2 (slimT b))
    {ty : cedarc_kernel.types.CedarType} {ty' : CedarType} (ht : RTy ty ty') {s}
    (h : cedarc_kernel.comb_attr.or_slim s1 s2 ty = ok s) : RSlim s (slimT (.or a b ty')) := by
  unfold cedarc_kernel.comb_attr.or_slim at h
  obtain ⟨t, ht', h4⟩ := bind_eq_ok h
  have e : t = (s2, s1.safe && s2.safe) := by
    revert ht'; cases s1.safe <;> simp <;> intro h <;> exact h.symm
  subst e
  obtain ⟨o, ho, h5⟩ := bind_eq_ok h4
  simp only [Result.ok.injEq] at h5; subst h5
  rw [slimT_or]
  refine ⟨ht, ?_, cat_reads_rel h1.2.2.1 h2.2.2.1 ho, RReads_nil⟩
  simp only [slimT] at h1 h2
  simp [h1.2.1, h2.2.1]

theorem or_expr_rel {a b : cedarc_kernel.types.Expr} {a' b' : Expr} (ha : RExpr a a') (hb : RExpr b b')
    {e} (h : cedarc_kernel.comb_attr.or_expr a b = ok e) : RExpr e (.or a' b') := by
  unfold cedarc_kernel.comb_attr.or_expr at h
  simp only [rc_new_bind, Result.ok.injEq] at h; subst h
  exact ⟨ha, hb⟩

theorem type_of_or_rel {s1 : cedarc_kernel.types.Slim} {e1 : cedarc_kernel.types.Expr}
    {c1 : alloc.vec.Vec cedarc_kernel.types.Cap} {tx1 : TypedExpr} {c₁ : Capabilities}
    (hs : RSlim s1 (slimT tx1)) (he : RExpr e1 tx1.toExpr) (hc : RCaps c1 c₁)
    {r2 : cedarc_kernel.types.Out} {r₂ : ResultType} (h2 : RRes r2 r₂) {o}
    (h : cedarc_kernel.comb_attr.type_of_or s1 e1 c1 r2 = ok o) :
    ROut o (some (typeOfOr (tx1, c₁) r₂)) := by
  unfold cedarc_kernel.comb_attr.type_of_or at h
  simp only [rc_new_bind, deref_bind] at h
  obtain ⟨ob, hob, h1⟩ := bind_eq_ok h
  have eb := as_bool_rel hs.1 hob
  simp only [slimT] at eb
  unfold typeOfOr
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
    case TT =>
      simp only [Result.ok.injEq] at h1; subst h1
      simp only [Cedar.Validation.ok, ROut]
      exact ⟨hs, he, RCaps_nil⟩
    all_goals
      cases r2 <;> cases r₂ <;> simp only [RRes] at h2 <;> dsimp only at h1 <;>
        (try (simp only [Result.ok.injEq] at h1; subst h1; simp [ROut, Bind.bind, Except.bind]))
      rename_i s2 e2 cs2 p2
      obtain ⟨tx2, c₂⟩ := p2
      obtain ⟨ob2, hob2, h3⟩ := bind_eq_ok h1
      have eb2 := as_bool_rel h2.1.1 hob2
      have ht2 := h2.1.1
      simp only [slimT] at eb2 ht2
      simp only [Bind.bind, Except.bind]
      generalize hty2 : tx2.typeOf = t2 at eb2 ht2 ⊢
      cases ob2 with
      | none =>
        simp only [Result.ok.injEq] at h3; subst h3
        cases t2 <;> simp [boolOf] at eb2 <;> simp [Cedar.Validation.err, ROut]
      | some bt2 =>
        cases t2 <;> simp [boolOf] at eb2
        subst eb2
        cases bt2 <;> simp only [absBT] <;> dsimp only at h3
        all_goals first
          | (obtain ⟨ct, hct, h4⟩ := bind_eq_ok h3
             obtain ⟨s, hs', h5⟩ := bind_eq_ok h4
             obtain ⟨e, he', h6⟩ := bind_eq_ok h5
             simp only [Result.ok.injEq] at h6; subst h6
             rw [clone_cty_ok' _ _ hct] at hs'
             simp only [Cedar.Validation.ok, ROut, TypedExpr.toExpr]
             exact ⟨or_slim_rel hs h2.1 ht2 hs', or_expr_rel he h2.2.1 he', h2.2.2⟩)
          | (obtain ⟨s, hs', h4⟩ := bind_eq_ok h3
             obtain ⟨e, he', h5⟩ := bind_eq_ok h4
             first
               | (obtain ⟨v, hv, h6⟩ := bind_eq_ok h5
                  simp only [Result.ok.injEq] at h6; subst h6
                  simp only [Cedar.Validation.ok, ROut, TypedExpr.toExpr]
                  first
                    | exact ⟨or_slim_rel hs h2.1 (ty := .Bool _) (ty' := .bool _) rfl hs', or_expr_rel he h2.2.1 he',
                        caps_inter_rel hc h2.2.2 hv⟩
                    | (rw [clone_caps_ok _ _ hv]
                       exact ⟨or_slim_rel hs h2.1 (ty := .Bool _) (ty' := .bool _) rfl hs', or_expr_rel he h2.2.1 he', hc⟩))
               | (simp only [Result.ok.injEq] at h5; subst h5
                  simp only [Cedar.Validation.ok, ROut, TypedExpr.toExpr]
                  exact ⟨or_slim_rel hs h2.1 (ty := .Bool _) (ty' := .bool _) rfl hs', or_expr_rel he h2.2.1 he', RCaps_nil⟩))

/-! ### `hasAttrInRecord`, `typeOfHasAttr` and the types of `has` and `.` -/

/-- The type and capabilities `typeOfHasAttr` gives an operand of type `t` (`has_attr_ty` in
    Rust). -/
def hasAttrTy (t : CedarType) (x : Expr) (a : Attr) (c : Capabilities) (env : TypeEnv) :
    Except TypeError (CedarType × Capabilities) :=
  match t with
  | .record rty => hasAttrInRecord rty x a c true
  | .entity ety =>
    match env.ets.attrs? ety with
    | .some rty => hasAttrInRecord rty x a c false
    | .none => if env.acts.actionType? ety then .ok (.bool .ff, ∅) else .error (.unknownEntity ety)
  | _ => .error (.unexpectedType t)

/-- The type and capabilities `typeOfGetAttr` gives an operand of type `t` (`get_attr_ty` in
    Rust, which returns the type only: the capabilities are always empty). -/
def getAttrTy (t : CedarType) (x : Expr) (a : Attr) (c : Capabilities) (env : TypeEnv) :
    Except TypeError (CedarType × Capabilities) :=
  match t with
  | .record rty => getAttrInRecord t rty x a c
  | .entity ety =>
    match env.ets.attrs? ety with
    | .some rty => getAttrInRecord t rty x a c
    | .none => .error (.unknownEntity ety)
  | _ => .error (.unexpectedType t)

theorem typeOfHasAttr_eq (tx : TypedExpr) (x : Expr) (a : Attr) (c : Capabilities) (env : TypeEnv) :
    typeOfHasAttr tx x a c env =
      (hasAttrTy tx.typeOf x a c env).map (fun p => (.hasAttr tx a p.1, p.2)) := by
  unfold typeOfHasAttr hasAttrTy
  generalize tx.typeOf = t
  cases t <;> (try rfl)
  · rename_i ety
    dsimp only
    cases hA : env.ets.attrs? ety
    · cases hB : env.acts.actionType? ety <;> rfl
    · simp only [bind_pair_eq_map]

theorem typeOfGetAttr_eq (tx : TypedExpr) (x : Expr) (a : Attr) (c : Capabilities) (env : TypeEnv) :
    typeOfGetAttr tx x a c env =
      (getAttrTy tx.typeOf x a c env).map (fun p => (.getAttr tx a p.1, p.2)) := by
  unfold typeOfGetAttr getAttrTy
  generalize tx.typeOf = t
  cases t <;> (try rfl)
  · rename_i ety
    dsimp only
    cases hA : env.ets.attrs? ety
    · rfl
    · simp only [bind_pair_eq_map]

/-- A Rust type, `None` for a type error, against Cedar's result (capabilities ignored). -/
def RTyE : Option cedarc_kernel.types.CedarType → Except TypeError (CedarType × Capabilities) → Prop
  | none, .error _ => True
  | some t, .ok (t', _) => RTy t t'
  | _, _ => False

theorem has_attr_in_record_rel {rty : alloc.vec.Vec cedarc_kernel.types.Field} {rty' : RecordType}
    (hr : RFields rty.val rty'.toList) {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x')
    {a : alloc.vec.Vec Std.U8} {a' : Attr} (ha : RStr a a')
    {c : alloc.vec.Vec cedarc_kernel.types.Cap} {c' : Capabilities} (hc : RCaps c c') (known : Bool) {o}
    (h : cedarc_kernel.comb_attr.has_attr_in_record rty x a c known = ok o) :
    RTyCaps (some o) (hasAttrInRecord rty' x' a' c' known) := by
  rw [RFields_iff] at hr
  unfold cedarc_kernel.comb_attr.has_attr_in_record at h
  obtain ⟨of, hof, h1⟩ := bind_eq_ok h
  unfold hasAttrInRecord
  rw [map_find?_eq]
  rcases find_field_rel hr ha hof with ⟨rfl, hn⟩ | ⟨j, rfl, hj, hs'⟩
  · simp only [Result.ok.injEq] at h1; subst h1
    simp only [hn, Option.map_none, Cedar.Validation.ok]
    exact ⟨rfl, RCaps_nil⟩
  · rw [hs']
    dsimp only at h1
    simp only [Option.map_some]
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have eb := caps_has_attr_rel hc hx ha hb
    subst eb
    have hsing : ∀ o, (do
        let e ← cedarc_kernel.clone.clone_expr x
        let v ← cedarc_kernel.clone.clone_bytes a
        let cs ← alloc.vec.Vec.push (alloc.vec.Vec.new cedarc_kernel.types.Cap)
          ({ e, k := (cedarc_kernel.types.Key.Attr v) } : cedarc_kernel.types.Cap)
        ok (cedarc_kernel.types.CedarType.Bool cedarc_kernel.types.BoolType.AnyBool, cs)) = ok o →
        RTyCaps (some o) (.ok (.bool .anyBool, Capabilities.singleton x' (.attr a'))) := by
      intro o h
      obtain ⟨e, he, h3⟩ := bind_eq_ok h
      obtain ⟨v, hv, h4⟩ := bind_eq_ok h3
      obtain ⟨cs, hcs, h5⟩ := bind_eq_ok h4
      simp only [Result.ok.injEq] at h5; subst h5
      rw [clone_expr_ok _ _ he, clone_bytes_ok _ _ hv] at hcs
      refine ⟨rfl, ?_⟩
      simp only [RCaps, push_eq_ok hcs, Capabilities.singleton]
      exact List.Forall₂.cons ⟨hx, ha⟩ List.Forall₂.nil
    split at h2
    · rename_i hm
      simp only [Result.ok.injEq] at h2; subst h2
      simp only [decide_eq_true_eq] at hm
      simp only [hm, decide_true, Bool.true_or, ↓reduceIte, Cedar.Validation.ok]
      exact ⟨rfl, RCaps_nil⟩
    · rename_i hm
      simp only [decide_eq_true_eq] at hm
      obtain ⟨f, hf, h3⟩ := bind_eq_ok h2
      obtain ⟨hj', rfl⟩ := index_eq_ok hf
      have ef := hr.get hj' hj
      simp only [List.get_eq_getElem] at ef
      obtain ⟨_, hq⟩ := ef
      rw [RQual_iff] at hq
      rw [hq.2]
      simp only [hm, decide_false, Bool.false_or]
      split at h3
      · rename_i hreq
        simp only [hreq, ↓reduceIte, Qualified.isRequired, Bool.true_and]
        split at h3
        · rename_i hk
          simp only [Result.ok.injEq] at h3; subst h3
          simp only [hk, ↓reduceIte, Cedar.Validation.ok]
          exact ⟨rfl, RCaps_nil⟩
        · rename_i hk
          simp only [Bool.not_eq_true] at hk
          simp only [hk, Bool.false_eq_true, ↓reduceIte, Cedar.Validation.ok]
          exact hsing o h3
      · rename_i hreq
        simp only [Bool.not_eq_true] at hreq
        simp only [hreq, Bool.false_eq_true, ↓reduceIte, Qualified.isRequired,
          Bool.false_and, Cedar.Validation.ok]
        exact hsing o h3

theorem has_attr_ty_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (henv : REnv env env')
    {t : cedarc_kernel.types.CedarType} {t' : CedarType} (ht : RTy t t')
    {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x')
    {a : alloc.vec.Vec Std.U8} {a' : Attr} (ha : RStr a a')
    {c : alloc.vec.Vec cedarc_kernel.types.Cap} {c' : Capabilities} (hc : RCaps c c') {o}
    (h : cedarc_kernel.comb_attr.has_attr_ty t x a c env = ok o) :
    RTyCaps o (hasAttrTy t' x' a' c' env') := by
  unfold cedarc_kernel.comb_attr.has_attr_ty at h
  cases t <;> cases t' <;> simp only [RTy] at ht <;> dsimp only at h <;>
    (try (simp only [Result.ok.injEq] at h; subst h; trivial))
  · -- entity
    rename_i ety ety'
    simp only [hasAttrTy]
    simp only [deref_bind] at h
    obtain ⟨oi, hoi, h1⟩ := bind_eq_ok h
    unfold EntitySchema.attrs?
    rw [map_find?_eq]
    rcases find_ets_rel henv.1 ht hoi with ⟨rfl, hn⟩ | ⟨i, rfl, hi, hs'⟩
    · simp only [hn, Option.map_none]
      dsimp only at h1
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      rw [action_type_rel henv.2.1 ht hb] at h2
      split at h2 <;> rename_i hb' <;> simp only [Result.ok.injEq] at h2 <;> subst h2
      · simp only [hb', ↓reduceIte]
        exact ⟨rfl, RCaps_nil⟩
      · simp only [Bool.not_eq_true] at hb'
        simp only [hb', Bool.false_eq_true, ↓reduceIte]
        trivial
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
        simp only [REntry] at hen <;> dsimp only at h2
      · simp only [EntitySchemaEntry.attrs]
        obtain ⟨p, hp, h3⟩ := bind_eq_ok h2
        simp only [Result.ok.injEq] at h3; subst h3
        exact has_attr_in_record_rel hen.2.1 hx ha hc false hp
      · simp only [Result.ok.injEq] at h2; subst h2
        simp only [EntitySchemaEntry.attrs]
        simp only [hasAttrInRecord, Map.find?, Map.empty, Map.toList, List.find?_nil, Cedar.Validation.ok]
        exact ⟨rfl, RCaps_nil⟩
  · -- record
    simp only [hasAttrTy]
    simp only [deref_bind] at h
    obtain ⟨p, hp, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    exact has_attr_in_record_rel ht hx ha hc true hp

theorem slimT_hasAttr (x : TypedExpr) (a : Attr) (ty : CedarType) :
    slimT (.hasAttr x a ty) = ⟨ty, safeT x, readsT x, [(x.toExpr, a)]⟩ := by
  simp [slimT, TypedExpr.typeOf, safeT, readsT, guardsT]

theorem has_attr_slim_rel {s1 : cedarc_kernel.types.Slim} {e1 : cedarc_kernel.types.Expr} {tx1 : TypedExpr}
    (hs : RSlim s1 (slimT tx1)) (he : RExpr e1 tx1.toExpr) {a : alloc.vec.Vec Std.U8} {a' : Attr}
    (ha : RStr a a') {ty : cedarc_kernel.types.CedarType} {ty' : CedarType} (ht : RTy ty ty') {s}
    (h : cedarc_kernel.comb_attr.has_attr_slim s1 e1 a ty = ok s) :
    RSlim s (slimT (.hasAttr tx1 a' ty')) := by
  unfold cedarc_kernel.comb_attr.has_attr_slim at h
  obtain ⟨e, he', h1⟩ := bind_eq_ok h
  obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
  obtain ⟨g, hg, h3⟩ := bind_eq_ok h2
  obtain ⟨r, hr, h4⟩ := bind_eq_ok h3
  simp only [Result.ok.injEq] at h4; subst h4
  rw [clone_expr_ok _ _ he', clone_bytes_ok _ _ hv] at hg
  rw [clone_reads_opt_ok _ _ hr, slimT_hasAttr]
  obtain ⟨_, hsafe, hreads, _⟩ := hs
  simp only [slimT] at hsafe hreads
  refine ⟨ht, hsafe, hreads, ?_⟩
  simp only [RReads, push_eq_ok hg]
  exact List.Forall₂.cons ⟨he, ha⟩ List.Forall₂.nil

theorem type_of_has_attr_rel {s1 : cedarc_kernel.types.Slim} {e1 : cedarc_kernel.types.Expr} {tx1 : TypedExpr}
    (hs : RSlim s1 (slimT tx1)) (he : RExpr e1 tx1.toExpr)
    {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {a : alloc.vec.Vec Std.U8} {a' : Attr}
    (ha : RStr a a') {c : alloc.vec.Vec cedarc_kernel.types.Cap} {c' : Capabilities} (hc : RCaps c c')
    {env : cedarc_kernel.types.Env} {env' : TypeEnv} (henv : REnv env env') {o}
    (h : cedarc_kernel.comb_attr.type_of_has_attr s1 e1 x a c env = ok o) :
    ROut o (some (typeOfHasAttr tx1 x' a' c' env')) := by
  unfold cedarc_kernel.comb_attr.type_of_has_attr at h
  simp only [rc_new_bind] at h
  obtain ⟨ob, hob, h1⟩ := bind_eq_ok h
  have eb := has_attr_ty_rel henv hs.1 hx ha hc hob
  simp only [slimT] at eb
  rw [typeOfHasAttr_eq]
  revert eb h1
  generalize hasAttrTy tx1.typeOf x' a' c' env' = B
  rcases ob with _ | ⟨ty, cs⟩ <;> rcases B with _ | ⟨ty', cs'⟩ <;> intro h1 eb <;>
    simp only [RTyCaps] at eb <;> dsimp only at h1
  · simp only [Result.ok.injEq] at h1; subst h1; trivial
  · obtain ⟨s, hs', h2⟩ := bind_eq_ok h1
    obtain ⟨v, hv, h4⟩ := bind_eq_ok h2
    simp only [Result.ok.injEq] at h4; subst h4
    rw [clone_bytes_ok _ _ hv]
    exact ⟨has_attr_slim_rel hs he ha eb.1 hs', by simpa [TypedExpr.toExpr, RExpr] using ⟨he, ha⟩, eb.2⟩

theorem get_attr_in_record_ty_rel {rty : alloc.vec.Vec cedarc_kernel.types.Field} {rty' : RecordType}
    (hr : RFields rty.val rty'.toList) {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x')
    {a : alloc.vec.Vec Std.U8} {a' : Attr} (ha : RStr a a')
    {c : alloc.vec.Vec cedarc_kernel.types.Cap} {c' : Capabilities} (hc : RCaps c c') (T : CedarType) {o}
    (h : cedarc_kernel.comb_attr.get_attr_in_record_ty rty x a c = ok o) :
    RTyE o (getAttrInRecord T rty' x' a' c') := by
  rw [RFields_iff] at hr
  unfold cedarc_kernel.comb_attr.get_attr_in_record_ty at h
  obtain ⟨of, hof, h1⟩ := bind_eq_ok h
  unfold getAttrInRecord
  rw [map_find?_eq]
  rcases find_field_rel hr ha hof with ⟨rfl, hn⟩ | ⟨j, rfl, hj, hs'⟩
  · simp only [Result.ok.injEq] at h1; subst h1
    simp [hn, Cedar.Validation.err, RTyE]
  · rw [hs']
    dsimp only at h1
    obtain ⟨f, hf, h2⟩ := bind_eq_ok h1
    obtain ⟨hj', rfl⟩ := index_eq_ok hf
    have ef := hr.get hj' hj
    simp only [List.get_eq_getElem] at ef
    obtain ⟨_, hq⟩ := ef
    rw [RQual_iff] at hq
    simp only [Option.map_some]
    rw [hq.2]
    split at h2
    · rename_i hreq
      simp only [hreq, ↓reduceIte, Cedar.Validation.ok]
      obtain ⟨ct, hct, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      rw [clone_cty_ok' _ _ hct]; exact hq.1
    · rename_i hreq
      simp only [Bool.not_eq_true] at hreq
      simp only [hreq, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
      have eb := caps_has_attr_rel hc hx ha hb
      subst eb
      split at h3
      · rename_i hb'
        simp only [decide_eq_true_eq] at hb'
        simp only [hb', ↓reduceIte, Cedar.Validation.ok]
        obtain ⟨ct, hct, h4⟩ := bind_eq_ok h3
        simp only [Result.ok.injEq] at h4; subst h4
        rw [clone_cty_ok' _ _ hct]; exact hq.1
      · rename_i hb'
        simp only [decide_eq_true_eq] at hb'
        simp only [Result.ok.injEq] at h3; subst h3
        simp [hb', Cedar.Validation.err, RTyE]

theorem get_attr_ty_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (henv : REnv env env')
    {t : cedarc_kernel.types.CedarType} {t' : CedarType} (ht : RTy t t')
    {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x')
    {a : alloc.vec.Vec Std.U8} {a' : Attr} (ha : RStr a a')
    {c : alloc.vec.Vec cedarc_kernel.types.Cap} {c' : Capabilities} (hc : RCaps c c') {o}
    (h : cedarc_kernel.comb_attr.get_attr_ty t x a c env = ok o) :
    RTyE o (getAttrTy t' x' a' c' env') := by
  unfold cedarc_kernel.comb_attr.get_attr_ty at h
  cases t <;> cases t' <;> simp only [RTy] at ht <;> dsimp only at h <;>
    (try (simp only [Result.ok.injEq] at h; subst h; trivial))
  · -- entity
    rename_i ety ety'
    simp only [getAttrTy]
    simp only [deref_bind] at h
    obtain ⟨oi, hoi, h1⟩ := bind_eq_ok h
    unfold EntitySchema.attrs?
    rw [map_find?_eq]
    rcases find_ets_rel henv.1 ht hoi with ⟨rfl, hn⟩ | ⟨i, rfl, hi, hs'⟩
    · simp only [Result.ok.injEq] at h1; subst h1
      simp only [hn, Option.map_none]
      trivial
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
        simp only [REntry] at hen <;> dsimp only at h2
      · simp only [EntitySchemaEntry.attrs]
        exact get_attr_in_record_ty_rel hen.2.1 hx ha hc _ h2
      · simp only [Result.ok.injEq] at h2; subst h2
        simp only [EntitySchemaEntry.attrs]
        simp [getAttrInRecord, Map.find?, Map.empty, Map.toList, Cedar.Validation.err, RTyE]
  · -- record
    simp only [getAttrTy]
    simp only [deref_bind] at h
    exact get_attr_in_record_ty_rel ht hx ha hc _ h

/-! ### `typeOfExtHasAttr` -/

/-- The boolean type of a type, `anyBool` if it is not one. -/
def boolOf' : CedarType → BoolType
  | .bool b => b
  | _ => .anyBool

/-- `typeOfExtHasAttr` on the type of its operand (`type_of_ext_has_attr` in Rust). -/
def extHasAttrTy (t : CedarType) (x : Expr) (attrs : List Attr) (c : Capabilities) (env : TypeEnv) :
    Except TypeError (BoolType × Capabilities) :=
  match attrs with
  | [] => .ok (.anyBool, ∅)
  | [a] => do
    let (tyHas, ci) ← hasAttrTy t x a c env
    match tyHas with
    | .bool bty => .ok (bty, ci)
    | _ => .ok (.anyBool, ci)
  | a :: rest => do
    let (tyHas, ci) ← hasAttrTy t x a c env
    match tyHas with
    | .bool .ff => .ok (.ff, ci)
    | _ =>
      let (tyNext, _) ← getAttrTy t x a (c ∪ ci) env
      let (bty, c') ← extHasAttrTy tyNext (.getAttr x a) rest (c ∪ ci) env
      match bty with
      | .ff => .ok (.ff, ∅)
      | .tt =>
        match tyHas with
        | .bool hasBty => .ok (hasBty, ci ∪ c')
        | _ => .ok (.anyBool, ci ∪ c')
      | .anyBool => .ok (.anyBool, ci ∪ c')

theorem typeOfExtHasAttr_eq (attrs : List Attr) :
    ∀ (tx : TypedExpr) (x : Expr) (c : Capabilities) (env : TypeEnv),
      typeOfExtHasAttr tx x attrs c env = extHasAttrTy tx.typeOf x attrs c env := by
  induction attrs with
  | nil => intro tx x c env; rfl
  | cons a rest ih =>
    intro tx x c env
    cases rest with
    | nil =>
      simp only [typeOfExtHasAttr, extHasAttrTy, typeOfHasAttr_eq]
      cases hasAttrTy tx.typeOf x a c env <;> rfl
    | cons b rest' =>
      simp only [typeOfExtHasAttr, extHasAttrTy, typeOfHasAttr_eq, typeOfGetAttr_eq]
      generalize hasAttrTy tx.typeOf x a c env = H
      rcases H with e | ⟨tyHas, ci⟩
      · rfl
      · simp only [Except.map, Bind.bind, Except.bind]
        generalize getAttrTy tx.typeOf x a (c ∪ ci) env = G
        rcases G with e | ⟨tyNext, cn⟩
        · rfl
        · simp only
          rw [ih (.getAttr tx a tyNext) (.getAttr x a) (c ∪ ci) env]
          rfl

theorem extHasAttrTy_one (t : CedarType) (x : Expr) (a : Attr) (c : Capabilities) (env : TypeEnv) :
    extHasAttrTy t x [a] c env = (do
      let (tyHas, ci) ← hasAttrTy t x a c env
      .ok (boolOf' tyHas, ci)) := by
  simp only [extHasAttrTy]
  cases hasAttrTy t x a c env with
  | error e => rfl
  | ok p => obtain ⟨tyHas, ci⟩ := p; cases tyHas <;> rfl

theorem extHasAttrTy_cons (t : CedarType) (x : Expr) (a b : Attr) (rest : List Attr) (c : Capabilities)
    (env : TypeEnv) :
    extHasAttrTy t x (a :: b :: rest) c env = (do
      let (tyHas, ci) ← hasAttrTy t x a c env
      if tyHas = .bool .ff then .ok (.ff, ci) else do
        let (tyNext, _) ← getAttrTy t x a (c ∪ ci) env
        let (bty, c') ← extHasAttrTy tyNext (.getAttr x a) (b :: rest) (c ∪ ci) env
        match bty with
        | .ff => .ok (.ff, ∅)
        | .tt => .ok (boolOf' tyHas, ci ∪ c')
        | .anyBool => .ok (.anyBool, ci ∪ c')) := by
  rw [extHasAttrTy]
  swap; · exact List.cons_ne_nil _ _
  cases hasAttrTy t x a c env with
  | error e => rfl
  | ok p =>
    obtain ⟨tyHas, ci⟩ := p
    simp only [Bind.bind, Except.bind]
    rcases tyHas with b' | _ | _ | _ | _ | _ | _
    · cases b' <;> simp only [reduceCtorEq, ↓reduceIte, CedarType.bool.injEq] <;> rfl
    all_goals simp only [reduceCtorEq, ↓reduceIte]; rfl

/-- A Rust boolean type and capabilities, `None` for a type error, against Cedar's result. -/
def RBoolCaps : Option (cedarc_kernel.types.BoolType × alloc.vec.Vec cedarc_kernel.types.Cap) →
    Except TypeError (BoolType × Capabilities) → Prop
  | none, .error _ => True
  | some (b, cs), .ok (b', c) => absBT b = b' ∧ RCaps cs c
  | _, _ => False

theorem bool_of'_rel {t : cedarc_kernel.types.CedarType} {t' : CedarType} (ht : RTy t t') {o}
    (h : cedarc_kernel.lub.as_bool t = ok o) :
    absBT (match o with | some b => b | none => .AnyBool) = boolOf' t' ∧
    (o = some .FF ↔ t' = .bool .ff) := by
  have e := as_bool_rel ht h
  cases o <;> cases t' <;> simp only [boolOf, Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at e <;> simp [boolOf', absBT]
  rename_i b b'
  subst e
  cases b <;> simp [absBT]

theorem len_eq_of_val {α} (a : alloc.vec.Vec α) (j : Usize) (h : j.val = a.val.length) :
    j = alloc.vec.Vec.len a := by
  apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, h]

theorem not_ge_len {α} (a : alloc.vec.Vec α) (i : Usize) (h : i.val < a.val.length) :
    ¬ (i ≥ alloc.vec.Vec.len a) := by
  rw [ge_iff_le, UScalar.le_equiv]; simp [alloc.vec.Vec.len]; omega

theorem type_of_ext_has_attr_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (henv : REnv env env')
    {attrs : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {attrs' : List Attr}
    (hat : List.Forall₂ RStr attrs.val attrs') :
    ∀ (k : Nat) (i : Usize), attrs.val.length - i.val = k →
    ∀ (t : cedarc_kernel.types.CedarType) (t' : CedarType), RTy t t' →
    ∀ (x : cedarc_kernel.types.Expr) (x' : Expr), RExpr x x' →
    ∀ (c : alloc.vec.Vec cedarc_kernel.types.Cap) (c' : Capabilities), RCaps c c' → ∀ o,
      cedarc_kernel.comb_attr.type_of_ext_has_attr t x attrs i c env = ok o →
      RBoolCaps o (extHasAttrTy t' x' (attrs'.drop i.val) c' env') := by
  have hl := hat.length_eq
  intro k
  induction k with
  | zero =>
    intro i hk t t' ht x x' hx c c' hc o h
    rw [cedarc_kernel.comb_attr.type_of_ext_has_attr.eq_1] at h
    split at h
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨rfl, RCaps_nil⟩
    · rename_i hge
      exact absurd (by rw [ge_iff_le, UScalar.le_equiv]; simp [alloc.vec.Vec.len]; omega) hge
  | succ k ih =>
    intro i hk t t' ht x x' hx c c' hc o h
    have hi : i.val < attrs.val.length := by omega
    rw [cedarc_kernel.comb_attr.type_of_ext_has_attr.eq_1] at h
    simp only [not_ge_len _ _ hi, ↓reduceIte] at h
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hv
    obtain ⟨hi', hR⟩ := forall₂_idx hat hi
    rw [List.drop_eq_getElem_cons hi']
    obtain ⟨oh, hoh, h2⟩ := bind_eq_ok h1
    have eh := has_attr_ty_rel henv ht hx hR hc hoh
    cases hd : attrs'.drop (i.val + 1) with
    | nil =>
      have hlen : i.val + 1 = attrs.val.length := by
        have := List.drop_eq_nil_iff.mp hd; omega
      rw [extHasAttrTy_one]
      revert eh h2
      generalize hasAttrTy t' x' attrs'[i.val] c' env' = H
      rcases oh with _ | ⟨tyh, ci⟩ <;> rcases H with e | ⟨tyh', ci'⟩ <;> intro h2 eh <;>
        simp only [RTyCaps] at eh <;> dsimp only at h2
      · simp only [Result.ok.injEq] at h2; subst h2; trivial
      · obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
        have hc3 : i2 = alloc.vec.Vec.len attrs := len_eq_of_val _ _ (by rw [add1_eq_ok hi2]; exact hlen)
        simp only [hc3, ↓reduceIte] at h3
        obtain ⟨o1, ho1, h4⟩ := bind_eq_ok h3
        have eb := bool_of'_rel eh.1 ho1
        simp only [Bind.bind, Except.bind]
        cases o1 <;> simp only [Result.ok.injEq] at h4 <;> subst h4 <;> exact ⟨eb.1, eh.2⟩
    | cons b rest =>
      have hlen : i.val + 1 < attrs.val.length := by
        have := congrArg List.length hd; simp at this; omega
      rw [extHasAttrTy_cons, ← hd]
      revert eh h2
      generalize hasAttrTy t' x' attrs'[i.val] c' env' = H
      rcases oh with _ | ⟨tyh, ci⟩ <;> rcases H with e | ⟨tyh', ci'⟩ <;> intro h2 eh <;>
        simp only [RTyCaps] at eh <;> dsimp only at h2
      · simp only [Result.ok.injEq] at h2; subst h2; trivial
      · obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
        have hc3 : ¬ i2 = alloc.vec.Vec.len attrs := by
          intro he; have h1 := add1_eq_ok hi2; have := congrArg UScalar.val he
          simp [alloc.vec.Vec.len] at this; omega
        simp only [hc3, ↓reduceIte] at h3
        obtain ⟨o1, ho1, h4⟩ := bind_eq_ok h3
        have eb := bool_of'_rel eh.1 ho1
        simp only [Bind.bind, Except.bind]
        -- the `ff` case
        by_cases hff : o1 = some .FF
        · subst hff
          dsimp only at h4
          simp only [Result.ok.injEq] at h4; subst h4
          simp only [eb.2.mp rfl, ↓reduceIte]
          exact ⟨rfl, eh.2⟩
        have hff' : tyh' ≠ .bool .ff := fun e => hff (eb.2.mpr e)
        simp only [hff', ↓reduceIte]
        have hrest : cedarc_kernel.comb_attr.ext_has_attr_rest t x attrs i tyh ci c env = ok o := by
          rcases o1 with _ | ⟨_ | _ | _⟩ <;> first | exact h4 | exact absurd rfl hff
        rw [cedarc_kernel.comb_attr.ext_has_attr_rest.eq_1] at hrest
        simp only [not_ge_len _ _ hi, ↓reduceIte] at hrest
        obtain ⟨v', hv', h5⟩ := bind_eq_ok hrest
        obtain ⟨_, rfl⟩ := index_eq_ok hv'
        obtain ⟨c2, hc2, h6⟩ := bind_eq_ok h5
        have ec2 := caps_union_rel hc eh.2 hc2
        obtain ⟨og, hog, h7⟩ := bind_eq_ok h6
        have eg := get_attr_ty_rel henv ht hx hR ec2 hog
        revert eg h7
        generalize getAttrTy t' x' attrs'[i.val] (c' ∪ ci') env' = G
        rcases og with _ | tyn <;> rcases G with e | ⟨tyn', cn'⟩ <;> intro h7 eg <;>
          simp only [RTyE] at eg <;> dsimp only at h7
        · simp only [Result.ok.injEq] at h7; subst h7; trivial
        · obtain ⟨ex, hex, h8⟩ := bind_eq_ok h7
          try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h8
          obtain ⟨vb, hvb, h9⟩ := bind_eq_ok h8
          obtain ⟨i3, hi3, h10⟩ := bind_eq_ok h9
          obtain ⟨o3, ho3, h11⟩ := bind_eq_ok h10
          rw [clone_expr_ok _ _ hex, clone_bytes_ok _ _ hvb] at ho3
          have er := ih i3 (by rw [add1_eq_ok hi3]; omega) _ _ eg (.GetAttr x attrs.val[i.val])
            (.getAttr x' attrs'[i.val]) ⟨hx, hR⟩ _ _ ec2 _ ho3
          rw [add1_eq_ok hi3] at er
          simp only
          revert er h11
          generalize extHasAttrTy tyn' (.getAttr x' attrs'[i.val]) (attrs'.drop (i.val + 1)) (c' ∪ ci') env' = E
          rcases o3 with _ | ⟨bty, c3⟩ <;> rcases E with e | ⟨bty', c3'⟩ <;> intro h11 er <;>
            simp only [RBoolCaps] at er <;> dsimp only at h11
          · simp only [Result.ok.injEq] at h11; subst h11; simp [RBoolCaps]
          · obtain ⟨hb, hc3⟩ := er
            subst hb
            cases bty <;> simp only [absBT]
            · obtain ⟨u, hu, h12⟩ := bind_eq_ok h11
              simp only [Result.ok.injEq] at h12; subst h12
              exact ⟨rfl, caps_union_rel eh.2 hc3 hu⟩
            · obtain ⟨o4, ho4, h12⟩ := bind_eq_ok h11
              have eb4 := bool_of'_rel eh.1 ho4
              cases o4 <;> dsimp only at h12 <;> obtain ⟨u, hu, h13⟩ := bind_eq_ok h12 <;>
                simp only [Result.ok.injEq] at h13 <;> subst h13 <;>
                exact ⟨eb4.1, caps_union_rel eh.2 hc3 hu⟩
            · have h11' : (ok (some (cedarc_kernel.types.BoolType.FF,
                  alloc.vec.Vec.new cedarc_kernel.types.Cap)) : Aeneas.Std.Result _) = ok o := h11
              simp only [Result.ok.injEq] at h11'; subst h11'
              exact ⟨rfl, RCaps_nil⟩

theorem cons_attr_ok (a : alloc.vec.Vec Std.U8) (rest : alloc.vec.Vec (alloc.vec.Vec Std.U8)) {r}
    (h : cedarc_kernel.comb_attr.cons_attr a rest = ok r) : r.val = a :: rest.val := by
  unfold cedarc_kernel.comb_attr.cons_attr at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨out, ho, h2⟩ := bind_eq_ok h1
  rw [clone_bytes_ok _ _ hv] at ho
  obtain ⟨ys, hys, hf⟩ := map_loop rest.val.length
    (fun j y => ∃ hj : j < rest.val.length, y = rest.val[j])
    (cedarc_kernel.comb_attr.cons_attr_loop rest) (by
      intro out i r h
      rw [cedarc_kernel.comb_attr.cons_attr_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h3⟩ := bind_eq_ok h
        obtain ⟨y, hy, h4⟩ := bind_eq_ok h3
        obtain ⟨out1, ho1, h5⟩ := bind_eq_ok h4
        obtain ⟨i1, hi1, h6⟩ := bind_eq_ok h5
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        rw [clone_bytes_ok _ _ hy] at ho1
        exact Or.inl ⟨hi, _, out1, i1, ⟨hi, rfl⟩, push_eq_ok ho1, add1_eq_ok hi1, h6⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ r h2
  have h3 : List.Forall₂ Eq ys rest.val :=
    map_loop_forall₂ (Q := fun j y => ∃ hj : j < rest.val.length, y = rest.val[j]) (R := Eq)
      (l := rest.val) (by simpa using hf) (fun j hj y hq => by obtain ⟨_, hy⟩ := hq; exact hy)
  rw [List.forall₂_eq_eq_eq] at h3
  rw [hys, push_eq_ok ho, h3]; simp

theorem slimT_extHasAttr (x : TypedExpr) (a : Attr) (l : List Attr) (ty : CedarType) :
    slimT (.extHasAttr x a l ty) = ⟨ty, safeT x, readsT x, []⟩ := by
  simp [slimT, TypedExpr.typeOf, safeT, readsT, guardsT]

/-- The body of `extHasAttrOut` (`MergedTyping.lean:415`) once the operand is typed. -/
theorem type_of_ext_has_attr_node_rel {s1 : cedarc_kernel.types.Slim} {e1 : cedarc_kernel.types.Expr}
    {tx1 : TypedExpr} (hs : RSlim s1 (slimT tx1)) (he : RExpr e1 tx1.toExpr)
    {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {a : alloc.vec.Vec Std.U8} {a' : Attr}
    (ha : RStr a a') {rest : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {rest' : List Attr}
    (hrest : List.Forall₂ RStr rest.val rest')
    {c : alloc.vec.Vec cedarc_kernel.types.Cap} {c' : Capabilities} (hc : RCaps c c')
    {env : cedarc_kernel.types.Env} {env' : TypeEnv} (henv : REnv env env') {o}
    (h : cedarc_kernel.comb_attr.type_of_ext_has_attr_node s1 e1 x a rest c env = ok o) :
    ROut o (some (do
      let (bty, c'') ← typeOfExtHasAttr tx1 x' (a' :: rest') c' env'
      Cedar.Validation.ok (TypedExpr.extHasAttr tx1 a' rest' (.bool bty)) c'')) := by
  unfold cedarc_kernel.comb_attr.type_of_ext_has_attr_node at h
  simp only [rc_new_bind] at h
  obtain ⟨attrs, hattrs, h1⟩ := bind_eq_ok h
  have hat : List.Forall₂ RStr attrs.val (a' :: rest') := by
    rw [cons_attr_ok _ _ hattrs]; exact List.Forall₂.cons ha hrest
  obtain ⟨ob, hob, h2⟩ := bind_eq_ok h1
  have eb := type_of_ext_has_attr_rel henv hat _ 0#usize rfl _ _ hs.1 _ _ hx _ _ hc _ hob
  simp only [slimT, show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at eb
  rw [typeOfExtHasAttr_eq]
  revert eb h2
  generalize extHasAttrTy tx1.typeOf x' (a' :: rest') c' env' = B
  rcases ob with _ | ⟨bty, cs⟩ <;> rcases B with _ | ⟨bty', cs'⟩ <;> intro h2 eb <;>
    simp only [RBoolCaps] at eb <;> dsimp only at h2
  · simp only [Result.ok.injEq] at h2; subst h2; trivial
  · obtain ⟨r, hr, h3⟩ := bind_eq_ok h2
    obtain ⟨v, hv, h5⟩ := bind_eq_ok h3
    obtain ⟨v1, hv1, h6⟩ := bind_eq_ok h5
    simp only [Result.ok.injEq] at h6; subst h6
    rw [clone_reads_opt_ok _ _ hr, clone_bytes_ok _ _ hv, clone_path_ok _ _ hv1]
    obtain ⟨_, hsafe, hreads, _⟩ := hs
    simp only [slimT] at hsafe hreads
    simp only [Bind.bind, Except.bind, Cedar.Validation.ok, ROut, slimT_extHasAttr, TypedExpr.toExpr]
    exact ⟨⟨eb.1, hsafe, hreads, RReads_nil⟩, ⟨he, ha, hrest⟩, eb.2⟩

end CedarcProofs
