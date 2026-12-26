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

import CedarcProofs.CombUnary

/-!
# The binary-application combinators

`typeOfHasTag`, `typeOfGetTag`, `ifLubThenBool` and `typeOfBinaryApp`
(`Typechecker.lean:185-237`), with the tests they use: `(x, .tag t) ∈ c`,
`ActionSchema.actionType?` and `EntitySchema.tags?` (`Types.lean:168,180`). The type and
capabilities the Rust `binary_ty` returns are those of `binaryTy`, a Lean function written here
in the shape of the Rust; `typeOfBinaryApp_eq` states Cedar's combinator through it.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.Merged

namespace CedarcProofs

/-- A Rust type and capabilities, `None` for a type error, against Cedar's result. -/
def RTyCaps : Option (cedarc_kernel.types.CedarType × alloc.vec.Vec cedarc_kernel.types.Cap) →
    Except TypeError (CedarType × Capabilities) → Prop
  | none, .error _ => True
  | some (t, cs), .ok (t', c) => RTy t t' ∧ RCaps cs c
  | _, _ => False

theorem no_caps_rel {t : cedarc_kernel.types.CedarType} {t' : CedarType} (ht : RTy t t') {o}
    (h : cedarc_kernel.comb.no_caps t = ok o) : RTyCaps o (.ok (t', ∅)) := by
  unfold cedarc_kernel.comb.no_caps at h
  simp only [Result.ok.injEq] at h; subst h
  exact ⟨ht, RCaps_nil⟩

/-! ### Tag capabilities, action types, entity tags -/

theorem cap_is_tag_rel {c : cedarc_kernel.types.Cap} {c' : Expr × Key} (hc : RCap c c')
    {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {t : cedarc_kernel.types.Expr}
    {t' : Expr} (ht : RExpr t t') {r : Bool} (h : cedarc_kernel.caps.cap_is_tag c x t = ok r) :
    r = decide (c' = (x', .tag t')) := by
  obtain ⟨ce, ck⟩ := c
  obtain ⟨ce', ck'⟩ := c'
  obtain ⟨he, hk⟩ := hc
  simp only at he hk
  unfold cedarc_kernel.caps.cap_is_tag at h
  cases ck <;> cases ck' <;> simp only [RKey] at hk <;> dsimp only at h
  · simp only [Result.ok.injEq] at h; subst h; simp
  · obtain ⟨b1, hb1, h1⟩ := bind_eq_ok h
    have e1 := expr_eq_rel _ _ _ _ he hx b1 hb1
    split at h1
    · have e2 := expr_eq_rel _ _ _ _ hk ht r h1
      subst e1 e2; simp_all
    · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all

theorem caps_has_tag_rel {cs : alloc.vec.Vec cedarc_kernel.types.Cap} {l : Capabilities} (hl : RCaps cs l)
    {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {t : cedarc_kernel.types.Expr}
    {t' : Expr} (ht : RExpr t t') {r : Bool} (h : cedarc_kernel.caps.caps_has_tag cs x t = ok r) :
    r = decide ((x', Key.tag t') ∈ l) := by
  have hll := hl.length_eq
  have := any_loop cs.val.length (fun j => l[j]? = some (x', .tag t'))
    (cedarc_kernel.caps.caps_has_tag_loop cs x t) (by
    intro i r h
    rw [cedarc_kernel.caps.caps_has_tag_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨c, hc, h1⟩ := bind_eq_ok h
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hc
      have ec := hl.get hi (by omega)
      simp only [List.get_eq_getElem] at ec
      have e := cap_is_tag_rel ec hx ht hb
      rw [List.getElem?_eq_getElem (by omega : i.val < l.length), Option.some.injEq]
      refine Or.inl ⟨hi, ?_⟩
      split at h2
      · simp only [Result.ok.injEq] at h2; subst h2
        exact Or.inl ⟨by simpa [e] using ‹b = true›, rfl⟩
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inr ⟨by simpa [e] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
  rw [hll, show (0#usize : Usize).val = 0 from rfl, exists_idx_iff_mem_drop, List.drop_zero] at this
  cases r <;> simp_all

theorem action_type_rel {acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {acts' : ActionSchema}
    (ha : RActs acts acts') {n : cedarc_kernel.types.Name} {n' : Name} (hn : RName n n') {r : Bool}
    (h : cedarc_kernel.lookup.action_type acts n = ok r) : r = acts'.actionType? n' := by
  have e : acts'.actionType? n' = acts'.toList.any (fun p => p.1.ty == n') := by
    unfold ActionSchema.actionType? Map.keys Set.any
    show (List.map Prod.fst acts'.toList).any _ = _
    rw [List.any_map]; rfl
  rw [e]
  refine any_rel acts'.toList _ (cedarc_kernel.lookup.action_type_loop acts n) (fun i r h => ?_) h
  have hll := ha.length_eq
  rw [cedarc_kernel.lookup.action_type_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < acts'.toList.length := by omega
    obtain ⟨c, hc, h1⟩ := bind_eq_ok h
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    obtain ⟨_, rfl⟩ := index_eq_ok hc
    have ec := ha.get hi hil
    simp only [List.get_eq_getElem] at ec
    have ee := name_eq_rel ec.1.1 hn hb
    refine Or.inl ⟨hil, ?_⟩
    split at h2
    · simp only [Result.ok.injEq] at h2; subst h2
      exact Or.inl ⟨by simpa [ee] using ‹b = true›, rfl⟩
    · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      exact Or.inr ⟨by simpa [ee] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

def ROptOptTy : Option (Option cedarc_kernel.types.CedarType) → Option (Option CedarType) → Prop
  | none, none => True
  | some o, some o' => ROptTy o o'
  | _, _ => False

theorem ets_tags_rel {ets : alloc.vec.Vec cedarc_kernel.types.EtsEntry} {ets' : EntitySchema}
    (he : REts ets ets') {n : cedarc_kernel.types.Name} {n' : Name} (hn : RName n n') {r}
    (h : cedarc_kernel.comb.ets_tags ets n = ok r) : ROptOptTy r (ets'.tags? n') := by
  unfold cedarc_kernel.comb.ets_tags at h
  unfold EntitySchema.tags?
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  rw [map_find?_eq]
  rcases find_ets_rel he hn ho with ⟨rfl, hn'⟩ | ⟨i, rfl, hi, hs⟩
  · simp only [Result.ok.injEq] at h1; subst h1; simp [hn', ROptOptTy]
  · rw [hs]
    dsimp only at h1
    obtain ⟨ee, hee, h2⟩ := bind_eq_ok h1
    obtain ⟨hi', rfl⟩ := index_eq_ok hee
    have ec := he.get hi' hi
    simp only [List.get_eq_getElem] at ec
    obtain ⟨_, hen⟩ := ec
    simp only [Option.map_some]
    revert h2 hen
    cases ets.val[i.val].entry <;> cases ets'.toList[i.val].2 <;> intro h2 hen <;>
      simp only [REntry] at hen <;> dsimp only at h2
    · rename_i se se'
      obtain ⟨_, _, ht⟩ := hen
      simp only [EntitySchemaEntry.tags?, ROptOptTy]
      revert h2 ht
      cases se.tags <;> cases se'.tags <;> intro h2 ht <;> simp only [ROptTy] at ht <;>
        dsimp only at h2
      · simp only [Result.ok.injEq] at h2; subst h2; trivial
      · obtain ⟨ct, hct, h3⟩ := bind_eq_ok h2
        simp only [Result.ok.injEq] at h3; subst h3
        rw [clone_cty_ok' _ _ hct]; exact ht
    · simp only [Result.ok.injEq] at h2; subst h2
      simp [EntitySchemaEntry.tags?, ROptOptTy, ROptTy]

/-! ### `typeOfHasTag`, `typeOfGetTag`, `ifLubThenBool` -/

theorem type_of_has_tag_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env')
    {ety : cedarc_kernel.types.Name} {ety' : Name} (hn : RName ety ety')
    {x t : cedarc_kernel.types.Expr} {x' t' : Expr} (hx : RExpr x x') (ht : RExpr t t')
    {c : alloc.vec.Vec cedarc_kernel.types.Cap} {c' : Capabilities} (hc : RCaps c c') {o}
    (h : cedarc_kernel.comb.type_of_has_tag ety x t c env = ok o) :
    RTyCaps o (typeOfHasTag ety' x' t' c' env') := by
  unfold cedarc_kernel.comb.type_of_has_tag at h
  unfold typeOfHasTag
  simp only [deref_bind] at h
  obtain ⟨ot, hot, h1⟩ := bind_eq_ok h
  have e := ets_tags_rel he.1 hn hot
  revert e h1
  generalize env'.ets.tags? ety' = T
  rcases ot with _ | _ | ty <;> rcases T with _ | _ | ty' <;> intro h1 e <;>
    simp only [ROptOptTy, ROptTy] at e <;> dsimp only at h1
  · obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    rw [action_type_rel he.2.1 hn hb] at h2
    split at h2 <;> rename_i hb' <;> simp only [Result.ok.injEq] at h2 <;> subst h2
    · simp only [hb', ↓reduceIte, Cedar.Validation.ok]
      exact ⟨rfl, RCaps_nil⟩
    · simp only [Bool.not_eq_true] at hb'
      simp only [hb', Bool.false_eq_true, ↓reduceIte, Cedar.Validation.err]
      trivial
  · simp only [Result.ok.injEq] at h1; subst h1
    exact ⟨rfl, RCaps_nil⟩
  · obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    rw [caps_has_tag_rel hc hx ht hb] at h2
    split at h2
    · rename_i hm
      simp only [Result.ok.injEq] at h2; subst h2
      simp only [decide_eq_true_eq] at hm
      simp only [hm, ↓reduceIte, Cedar.Validation.ok]
      exact ⟨rfl, RCaps_nil⟩
    · rename_i hm
      simp only [decide_eq_true_eq] at hm
      simp only [hm, ↓reduceIte, Cedar.Validation.ok, Capabilities.singleton]
      obtain ⟨e1, he1, h3⟩ := bind_eq_ok h2
      obtain ⟨e2, he2, h4⟩ := bind_eq_ok h3
      obtain ⟨cs, hcs, h5⟩ := bind_eq_ok h4
      simp only [Result.ok.injEq] at h5; subst h5
      rw [clone_expr_ok _ _ he1, clone_expr_ok _ _ he2] at hcs
      refine ⟨rfl, ?_⟩
      simp only [RCaps, push_eq_ok hcs]
      exact List.Forall₂.cons ⟨hx, ht⟩ List.Forall₂.nil

theorem type_of_get_tag_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env')
    {ety : cedarc_kernel.types.Name} {ety' : Name} (hn : RName ety ety')
    {x t : cedarc_kernel.types.Expr} {x' t' : Expr} (hx : RExpr x x') (ht : RExpr t t')
    {c : alloc.vec.Vec cedarc_kernel.types.Cap} {c' : Capabilities} (hc : RCaps c c') {o}
    (h : cedarc_kernel.comb.type_of_get_tag ety x t c env = ok o) :
    RTyCaps o (typeOfGetTag ety' x' t' c' env') := by
  unfold cedarc_kernel.comb.type_of_get_tag at h
  unfold typeOfGetTag
  simp only [deref_bind] at h
  obtain ⟨ot, hot, h1⟩ := bind_eq_ok h
  have e := ets_tags_rel he.1 hn hot
  revert e h1
  generalize env'.ets.tags? ety' = T
  rcases ot with _ | _ | ty <;> rcases T with _ | _ | ty' <;> intro h1 e <;>
    simp only [ROptOptTy, ROptTy] at e <;> dsimp only at h1
  · simp only [Result.ok.injEq] at h1; subst h1; trivial
  · simp only [Result.ok.injEq] at h1; subst h1; trivial
  · obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    rw [caps_has_tag_rel hc hx ht hb] at h2
    split at h2 <;> rename_i hm <;> simp only [decide_eq_true_eq] at hm <;>
      simp only [Result.ok.injEq] at h2 <;> subst h2
    · simp only [hm, ↓reduceIte, Cedar.Validation.ok]
      exact ⟨e, RCaps_nil⟩
    · simp only [hm, ↓reduceIte, Cedar.Validation.err]
      trivial

theorem if_lub_then_bool_rel {t1 t2 : cedarc_kernel.types.CedarType} {t1' t2' : CedarType}
    (ht1 : RTy t1 t1') (ht2 : RTy t2 t2') {o}
    (h : cedarc_kernel.comb.if_lub_then_bool t1 t2 = ok o) : RTyCaps o (ifLubThenBool t1' t2') := by
  unfold cedarc_kernel.comb.if_lub_then_bool at h
  unfold ifLubThenBool
  obtain ⟨ol, hol, h1⟩ := bind_eq_ok h
  have el := lub_rel' ht1 ht2 hol
  revert el h1
  generalize lub? t1' t2' = L
  cases ol <;> cases L <;> intro h1 el <;> simp only [ROptTy] at el <;> dsimp only at h1 <;>
    simp only [Result.ok.injEq] at h1 <;> subst h1
  · trivial
  · exact ⟨rfl, RCaps_nil⟩

/-! ### `typeOfBinaryApp` -/

/-- The type and capabilities `typeOfBinaryApp op` gives operands of types `t1`, `t2` and
    expressions `x1`, `x2` (`binary_ty` in Rust). -/
def binaryTy (op : BinaryOp) (t1 t2 : CedarType) (x1 x2 : Expr) (c : Capabilities) (env : TypeEnv) :
    Except TypeError (CedarType × Capabilities) :=
  match op, t1, t2 with
  | .eq, _, _ =>
    match eqTy t1 t2 x1 x2 with
    | some b => .ok (.bool b, ∅)
    | none => .error (.lubErr t1 t2)
  | .mem, .entity e1, .entity e2 => .ok (.bool (typeOfInₑ e1 e2 x1 x2 env), ∅)
  | .mem, .entity e1, .set (.entity e2) => .ok (.bool (typeOfInₛ e1 e2 x1 x2 env), ∅)
  | .hasTag, .entity e1, .string => typeOfHasTag e1 x1 x2 c env
  | .getTag, .entity e1, .string => typeOfGetTag e1 x1 x2 c env
  | .less, .int, .int => .ok (.bool .anyBool, ∅)
  | .less, .ext .datetime, .ext .datetime => .ok (.bool .anyBool, ∅)
  | .less, .ext .duration, .ext .duration => .ok (.bool .anyBool, ∅)
  | .lessEq, .int, .int => .ok (.bool .anyBool, ∅)
  | .lessEq, .ext .datetime, .ext .datetime => .ok (.bool .anyBool, ∅)
  | .lessEq, .ext .duration, .ext .duration => .ok (.bool .anyBool, ∅)
  | .add, .int, .int => .ok (.int, ∅)
  | .sub, .int, .int => .ok (.int, ∅)
  | .mul, .int, .int => .ok (.int, ∅)
  | .contains, .set t3, _ => ifLubThenBool t2 t3
  | .containsAll, .set t3, .set t4 => ifLubThenBool t3 t4
  | .containsAny, .set t3, .set t4 => ifLubThenBool t3 t4
  | _, _, _ => .error (.unexpectedType t1)

theorem bind_pair_eq_map {α : Type} (r : Except TypeError (CedarType × Capabilities))
    (g : CedarType → α) :
    (r >>= fun p => match p with | (ty, c) => Cedar.Validation.ok (g ty) c) =
      r.map (fun p => (g p.1, p.2)) := by
  cases r <;> rfl

theorem typeOfBinaryApp_eq (op : BinaryOp) (tx1 tx2 : TypedExpr) (x1 x2 : Expr) (c : Capabilities)
    (env : TypeEnv) :
    typeOfBinaryApp op tx1 tx2 x1 x2 c env =
      (binaryTy op tx1.typeOf tx2.typeOf x1 x2 c env).map
        (fun p => (.binaryApp op tx1 tx2 p.1, p.2)) := by
  cases op
  case eq =>
    simp only [typeOfBinaryApp, binaryTy, typeOfEq_eq]
    cases eqTy tx1.typeOf tx2.typeOf x1 x2 <;> rfl
  all_goals
    unfold typeOfBinaryApp binaryTy
    generalize tx1.typeOf = t1
    generalize tx2.typeOf = t2
    cases t1 <;> cases t2 <;> (try rfl) <;> simp only [bind_pair_eq_map] <;> (try rfl)
  all_goals
    rename_i a b
    first | (cases b <;> rfl) | (cases a <;> cases b <;> rfl)

def isOrd : CedarType → CedarType → Bool
  | .int, .int | .ext .datetime, .ext .datetime | .ext .duration, .ext .duration => true
  | _, _ => false

def isIntPair : CedarType → CedarType → Bool
  | .int, .int => true
  | _, _ => false

theorem binaryTy_less (t1 t2 : CedarType) (x1 x2 : Expr) (c : Capabilities) (env : TypeEnv) :
    binaryTy .less t1 t2 x1 x2 c env =
      (if isOrd t1 t2 then .ok (.bool .anyBool, ∅) else .error (.unexpectedType t1)) ∧
    binaryTy .lessEq t1 t2 x1 x2 c env =
      (if isOrd t1 t2 then .ok (.bool .anyBool, ∅) else .error (.unexpectedType t1)) := by
  rcases t1 with _ | _ | _ | _ | _ | _ | (_ | _ | _ | _) <;>
    rcases t2 with _ | _ | _ | _ | _ | _ | (_ | _ | _ | _) <;> exact ⟨rfl, rfl⟩

theorem binaryTy_arith (t1 t2 : CedarType) (x1 x2 : Expr) (c : Capabilities) (env : TypeEnv) :
    binaryTy .add t1 t2 x1 x2 c env =
      (if isIntPair t1 t2 then .ok (.int, ∅) else .error (.unexpectedType t1)) ∧
    binaryTy .sub t1 t2 x1 x2 c env =
      (if isIntPair t1 t2 then .ok (.int, ∅) else .error (.unexpectedType t1)) ∧
    binaryTy .mul t1 t2 x1 x2 c env =
      (if isIntPair t1 t2 then .ok (.int, ∅) else .error (.unexpectedType t1)) := by
  cases t1 <;> cases t2 <;> exact ⟨rfl, rfl, rfl⟩

theorem ordered_pair_rel {t1 t2 : cedarc_kernel.types.CedarType} {t1' t2' : CedarType}
    (ht1 : RTy t1 t1') (ht2 : RTy t2 t2') {b} (h : cedarc_kernel.comb.ordered_pair t1 t2 = ok b) :
    b = isOrd t1' t2' := by
  unfold cedarc_kernel.comb.ordered_pair at h
  cases t1 <;> cases t1' <;> simp only [RTy] at ht1 <;> cases t2 <;> cases t2' <;>
    simp only [RTy] at ht2 <;> dsimp only at h <;>
    (try (simp only [Result.ok.injEq] at h; subst h; rfl))
  all_goals subst ht1
  all_goals (try subst ht2)
  all_goals (repeat' split at h) <;> simp only [Result.ok.injEq] at h <;> subst h <;> rfl

theorem int_pair_rel {t1 t2 : cedarc_kernel.types.CedarType} {t1' t2' : CedarType}
    (ht1 : RTy t1 t1') (ht2 : RTy t2 t2') {b} (h : cedarc_kernel.comb.int_pair t1 t2 = ok b) :
    b = isIntPair t1' t2' := by
  unfold cedarc_kernel.comb.int_pair at h
  cases t1 <;> cases t1' <;> simp only [RTy] at ht1 <;> cases t2 <;> cases t2' <;>
    simp only [RTy] at ht2 <;> dsimp only at h <;>
    simp only [Result.ok.injEq] at h <;> subst h <;> rfl

theorem if_no_caps_rel {b : Bool} {t : cedarc_kernel.types.CedarType} {t' : CedarType} (ht : RTy t t')
    {o} (h : (if b then cedarc_kernel.comb.no_caps t else ok none) = ok o) (e : TypeError) :
    RTyCaps o (if b then .ok (t', ∅) else .error e) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h ⊢
  · subst h; trivial
  · exact no_caps_rel ht h

theorem mem_ty_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env')
    {t1 t2 : cedarc_kernel.types.CedarType} {t1' t2' : CedarType} (ht1 : RTy t1 t1') (ht2 : RTy t2 t2')
    {x1 x2 : cedarc_kernel.types.Expr} {x1' x2' : Expr} (hx1 : RExpr x1 x1') (hx2 : RExpr x2 x2')
    (c' : Capabilities) {o} (h : cedarc_kernel.comb.mem_ty t1 t2 x1 x2 env = ok o) :
    RTyCaps o (binaryTy .mem t1' t2' x1' x2' c' env') := by
  unfold cedarc_kernel.comb.mem_ty at h
  cases t1 <;> cases t1' <;> simp only [RTy] at ht1 <;> dsimp only at h <;>
    (try (simp only [Result.ok.injEq] at h; subst h; trivial))
  rename_i e1 e1'
  cases t2 <;> cases t2' <;> simp only [RTy] at ht2 <;> dsimp only at h <;>
    (try (simp only [Result.ok.injEq] at h; subst h; trivial))
  · rename_i e2 e2'
    obtain ⟨bt, hbt, h1⟩ := bind_eq_ok h
    exact no_caps_rel (t := .Bool bt) (t' := .bool _) (type_of_in_e_rel he ht1 ht2 hx1 hx2 hbt) h1
  · rename_i t3 t3'
    unfold cedarc_kernel.comb.mem_set_ty at h
    cases t3 <;> cases t3' <;> simp only [RTy] at ht2 <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; trivial))
    obtain ⟨bt, hbt, h1⟩ := bind_eq_ok h
    exact no_caps_rel (t := .Bool bt) (t' := .bool _) (type_of_in_s_rel he ht1 ht2 hx1 hx2 hbt) h1

theorem tag_ty_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env') (get : Bool)
    {t1 t2 : cedarc_kernel.types.CedarType} {t1' t2' : CedarType} (ht1 : RTy t1 t1') (ht2 : RTy t2 t2')
    {x1 x2 : cedarc_kernel.types.Expr} {x1' x2' : Expr} (hx1 : RExpr x1 x1') (hx2 : RExpr x2 x2')
    {c : alloc.vec.Vec cedarc_kernel.types.Cap} {c' : Capabilities} (hc : RCaps c c') {o}
    (h : cedarc_kernel.comb.tag_ty get t1 t2 x1 x2 c env = ok o) :
    RTyCaps o (binaryTy (if get then .getTag else .hasTag) t1' t2' x1' x2' c' env') := by
  unfold cedarc_kernel.comb.tag_ty at h
  cases t1 <;> cases t1' <;> simp only [RTy] at ht1 <;> dsimp only at h <;>
    (try (simp only [Result.ok.injEq] at h; subst h; cases get <;> trivial))
  cases t2 <;> cases t2' <;> simp only [RTy] at ht2 <;> dsimp only at h <;>
    (try (simp only [Result.ok.injEq] at h; subst h; cases get <;> trivial))
  cases get <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact type_of_has_tag_rel he ht1 hx1 hx2 hc h
  · exact type_of_get_tag_rel he ht1 hx1 hx2 hc h

theorem binary_ty_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env')
    (op : cedarc_kernel.types.BinaryOp)
    {t1 t2 : cedarc_kernel.types.CedarType} {t1' t2' : CedarType} (ht1 : RTy t1 t1') (ht2 : RTy t2 t2')
    {x1 x2 : cedarc_kernel.types.Expr} {x1' x2' : Expr} (hx1 : RExpr x1 x1') (hx2 : RExpr x2 x2')
    {c : alloc.vec.Vec cedarc_kernel.types.Cap} {c' : Capabilities} (hc : RCaps c c') {o}
    (h : cedarc_kernel.comb.binary_ty op t1 t2 x1 x2 c env = ok o) :
    RTyCaps o (binaryTy (absBinOp op) t1' t2' x1' x2' c' env') := by
  unfold cedarc_kernel.comb.binary_ty at h
  cases op <;> dsimp only at h <;> simp only [absBinOp]
  · obtain ⟨ob, hob, h1⟩ := bind_eq_ok h
    have eb := eq_ty_rel ht1 ht2 hx1 hx2 hob
    simp only [binaryTy, ← eb]
    cases ob with
    | none => simp only [Result.ok.injEq] at h1; subst h1; trivial
    | some b => exact no_caps_rel (t := .Bool b) (t' := .bool (absBT b)) rfl h1
  · exact mem_ty_rel he ht1 ht2 hx1 hx2 c' h
  · exact tag_ty_rel he false ht1 ht2 hx1 hx2 hc h
  · exact tag_ty_rel he true ht1 ht2 hx1 hx2 hc h
  · obtain ⟨b, hb, h1⟩ := bind_eq_ok h
    rw [(binaryTy_less ..).1, ← ordered_pair_rel ht1 ht2 hb]
    exact if_no_caps_rel (t := .Bool .AnyBool) (t' := .bool .anyBool) rfl h1 _
  · obtain ⟨b, hb, h1⟩ := bind_eq_ok h
    rw [(binaryTy_less ..).2, ← ordered_pair_rel ht1 ht2 hb]
    exact if_no_caps_rel (t := .Bool .AnyBool) (t' := .bool .anyBool) rfl h1 _
  · obtain ⟨b, hb, h1⟩ := bind_eq_ok h
    rw [(binaryTy_arith ..).1, ← int_pair_rel ht1 ht2 hb]
    exact if_no_caps_rel (t := .Int) (t' := .int) trivial h1 _
  · obtain ⟨b, hb, h1⟩ := bind_eq_ok h
    rw [(binaryTy_arith ..).2.1, ← int_pair_rel ht1 ht2 hb]
    exact if_no_caps_rel (t := .Int) (t' := .int) trivial h1 _
  · obtain ⟨b, hb, h1⟩ := bind_eq_ok h
    rw [(binaryTy_arith ..).2.2, ← int_pair_rel ht1 ht2 hb]
    exact if_no_caps_rel (t := .Int) (t' := .int) trivial h1 _
  · cases t1 <;> cases t1' <;> simp only [RTy] at ht1 <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; trivial))
    exact if_lub_then_bool_rel ht2 ht1 h
  all_goals
    unfold cedarc_kernel.comb.sets_ty at h
    cases t1 <;> cases t1' <;> simp only [RTy] at ht1 <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; trivial))
    cases t2 <;> cases t2' <;> simp only [RTy] at ht2 <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; trivial))
    exact if_lub_then_bool_rel ht1 ht2 h

theorem type_of_binary_app_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env')
    (op : cedarc_kernel.types.BinaryOp)
    {s1 s2 : cedarc_kernel.types.Slim} {e1 e2 : cedarc_kernel.types.Expr}
    {tx1 tx2 : TypedExpr} (hs1 : RSlim s1 (slimT tx1)) (he1 : RExpr e1 tx1.toExpr)
    (hs2 : RSlim s2 (slimT tx2)) (he2 : RExpr e2 tx2.toExpr)
    {x1 x2 : cedarc_kernel.types.Expr} {x1' x2' : Expr} (hx1 : RExpr x1 x1') (hx2 : RExpr x2 x2')
    {c : alloc.vec.Vec cedarc_kernel.types.Cap} {c' : Capabilities} (hc : RCaps c c') {o}
    (h : cedarc_kernel.comb.type_of_binary_app op s1 e1 s2 e2 x1 x2 c env = ok o) :
    ROut o (some (typeOfBinaryApp (absBinOp op) tx1 tx2 x1' x2' c' env')) := by
  unfold cedarc_kernel.comb.type_of_binary_app at h
  simp only [rc_new_bind] at h
  obtain ⟨ob, hob, h1⟩ := bind_eq_ok h
  have eb := binary_ty_rel he op hs1.1 hs2.1 hx1 hx2 hc hob
  simp only [slimT] at eb
  rw [typeOfBinaryApp_eq]
  revert eb h1
  generalize binaryTy (absBinOp op) tx1.typeOf tx2.typeOf x1' x2' c' env' = B
  rcases ob with _ | ⟨ty, cs⟩ <;> rcases B with _ | ⟨ty', cs'⟩ <;> intro h1 eb <;>
    simp only [RTyCaps] at eb <;> dsimp only at h1
  · simp only [Result.ok.injEq] at h1; subst h1; trivial
  · obtain ⟨s, hs', h2⟩ := bind_eq_ok h1
    obtain ⟨e, he', h3⟩ := bind_eq_ok h2
    simp only [Result.ok.injEq] at h3; subst h3
    exact ⟨binary_slim_rel _ hs1 hs2 eb.1 hs', by simpa [TypedExpr.toExpr] using binary_expr_rel _ he1 he2 he',
      eb.2⟩

end CedarcProofs
