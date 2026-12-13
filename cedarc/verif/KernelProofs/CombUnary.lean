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

import KernelProofs.Comb

/-!
# The unary, equality, `in` and subtyping combinators

`typeOfUnaryApp`, `typeOfEq`, `typeOfInₑ`, `typeOfInₛ` and `subty` (`Typechecker.lean:127-185`,
`Subtyping.lean:62`), with the tests they use: `entityUID?`, `entityUIDs?`, `actionUID?`,
`ActionSchema.descendentOf`, `TypeEnv.descendentOf` (`Types.lean:186,216`). The types the Rust
`unary_ty` and `eq_ty` return are those of `unaryTy` and `eqTy`, Lean functions written here in
the shape of the Rust; `typeOfUnaryApp_eq` and `typeOfEq_eq` state Cedar's combinators through
them.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.Merged

namespace KernelProofs

/-! ### Loops that return `true` at the first match -/

/-- A loop that returns `true` at the first index of `l` where `p` holds is `l.any p`. -/
theorem any_rel {β : Type} (l : List β) (p : β → Bool) (L : Usize → Aeneas.Std.Result Bool)
    (step : ∀ i r, L i = ok r →
      (∃ hi : i.val < l.length, (p l[i.val] = true ∧ r = true) ∨
        (p l[i.val] = false ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ L i1 = ok r)) ∨
      (l.length ≤ i.val ∧ r = false))
    {r} (h : L 0#usize = ok r) : r = l.any p := by
  have := any_loop l.length (fun j => ∃ hj : j < l.length, p l[j] = true) L (by
    intro i r h
    rcases step i r h with ⟨hi, ⟨hp, hr⟩ | ⟨hp, i1, hi1, h1⟩⟩ | hd
    · exact Or.inl ⟨hi, Or.inl ⟨⟨hi, hp⟩, hr⟩⟩
    · exact Or.inl ⟨hi, Or.inr ⟨fun ⟨_, h⟩ => by simp_all, i1, hi1, h1⟩⟩
    · exact Or.inr hd) 0#usize r h
  have e : (l.any p = true) ↔ ∃ j, (0#usize : Usize).val ≤ j ∧ j < l.length ∧
      ∃ hj : j < l.length, p l[j] = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x, hx, hpx⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact ⟨j, Nat.zero_le _, hj, hj, hpx⟩
    · rintro ⟨j, _, hj, _, hpx⟩
      exact ⟨l[j], List.getElem_mem hj, hpx⟩
  exact Bool.eq_iff_iff.mpr (this.trans e.symm)

theorem elem_eq_any {β} [DecidableEq β] (l : List β) (x : β) :
    l.elem x = l.any (fun y => decide (y = x)) := by
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true]

theorem uids_contain_rel {us : alloc.vec.Vec cedarc_kernel.types.Uid} {us' : List EntityUID}
    (hu : List.Forall₂ RUid us.val us') {u : cedarc_kernel.types.Uid} {u' : EntityUID} (hx : RUid u u')
    {r : Bool} (h : cedarc_kernel.lookup.uids_contain us u = ok r) : r = us'.elem u' := by
  rw [elem_eq_any]
  refine any_rel us' _ (cedarc_kernel.lookup.uids_contain_loop us u) (fun i r h => ?_) h
  have hll := hu.length_eq
  rw [cedarc_kernel.lookup.uids_contain_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < us'.length := by omega
    obtain ⟨c, hc, h1⟩ := bind_eq_ok h
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    obtain ⟨_, rfl⟩ := index_eq_ok hc
    have ec := hu.get hi hil
    simp only [List.get_eq_getElem] at ec
    have ee := uid_eq_rel ec hx hb
    refine Or.inl ⟨hil, ?_⟩
    split at h2
    · simp only [Result.ok.injEq] at h2; subst h2
      exact Or.inl ⟨by simpa [ee] using ‹b = true›, rfl⟩
    · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      exact Or.inr ⟨by simpa [ee] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem names_contain_rel {ns : alloc.vec.Vec cedarc_kernel.types.Name} {ns' : List Name}
    (hu : List.Forall₂ RName ns.val ns') {n : cedarc_kernel.types.Name} {n' : Name} (hx : RName n n')
    {r : Bool} (h : cedarc_kernel.lookup.names_contain ns n = ok r) : r = ns'.elem n' := by
  rw [elem_eq_any]
  refine any_rel ns' _ (cedarc_kernel.lookup.names_contain_loop ns n) (fun i r h => ?_) h
  have hll := hu.length_eq
  rw [cedarc_kernel.lookup.names_contain_loop.eq_1] at h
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

theorem uids_any_ty_rel {us : alloc.vec.Vec cedarc_kernel.types.Uid} {us' : List EntityUID}
    (hu : List.Forall₂ RUid us.val us') {n : cedarc_kernel.types.Name} {n' : Name} (hx : RName n n')
    {r : Bool} (h : cedarc_kernel.lookup.uids_any_ty us n = ok r) : r = us'.any (EntityUID.ty · == n') := by
  refine any_rel us' _ (cedarc_kernel.lookup.uids_any_ty_loop us n) (fun i r h => ?_) h
  have hll := hu.length_eq
  rw [cedarc_kernel.lookup.uids_any_ty_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < us'.length := by omega
    obtain ⟨c, hc, h1⟩ := bind_eq_ok h
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    obtain ⟨_, rfl⟩ := index_eq_ok hc
    have ec := hu.get hi hil
    simp only [List.get_eq_getElem] at ec
    have ee := name_eq_rel ec.1 hx hb
    refine Or.inl ⟨hil, ?_⟩
    split at h2
    · simp only [Result.ok.injEq] at h2; subst h2
      exact Or.inl ⟨by simpa [ee] using ‹b = true›, rfl⟩
    · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      exact Or.inr ⟨by simpa [ee] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-! ### Descendants -/

theorem find_acts_rel {acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {acts' : ActionSchema}
    (ha : RActs acts acts') {u : cedarc_kernel.types.Uid} {u' : EntityUID} (hu : RUid u u')
    {r} (h : cedarc_kernel.lookup.find_acts acts u = ok r) :
    (r = none ∧ acts'.toList.find? (fun p => p.1 == u') = none) ∨
    (∃ i : Usize, r = some i ∧ ∃ hi : i.val < acts'.toList.length,
      acts'.toList.find? (fun p => p.1 == u') = some acts'.toList[i.val]) :=
  find_rel acts.val acts'.toList u' ha.length_eq (cedarc_kernel.lookup.find_acts_loop acts u) (by
    intro i r h
    rw [cedarc_kernel.lookup.find_acts_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨c, hc, h1⟩ := bind_eq_ok h
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hc
      have hil : i.val < acts'.toList.length := by have := ha.length_eq; omega
      have ec := ha.get hi hil
      simp only [List.get_eq_getElem] at ec
      have e := uid_eq_rel ec.1 hu hb
      refine Or.inl ⟨hi, hil, ?_⟩
      split at h2
      · simp only [Result.ok.injEq] at h2; subst h2
        exact Or.inl ⟨by simpa [e] using ‹b = true›, rfl⟩
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inr ⟨by simpa [e] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) h

theorem act_descendent_of_rel {acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {acts' : ActionSchema}
    (ha : RActs acts acts') {u1 u2 : cedarc_kernel.types.Uid} {u1' u2' : EntityUID}
    (h1 : RUid u1 u1') (h2 : RUid u2 u2') {r : Bool}
    (h : cedarc_kernel.lookup.act_descendent_of acts u1 u2 = ok r) : r = acts'.descendentOf u1' u2' := by
  unfold cedarc_kernel.lookup.act_descendent_of at h
  unfold ActionSchema.descendentOf
  obtain ⟨b, hb, h3⟩ := bind_eq_ok h
  have eb := uid_eq_rel h1 h2 hb
  split at h3
  · rename_i hbt
    rw [eb] at hbt
    simp only [decide_eq_true_eq] at hbt
    simp only [Result.ok.injEq] at h3
    simp [hbt, ← h3]
  · rename_i hbt
    rw [eb] at hbt
    simp only [decide_eq_true_eq] at hbt
    simp only [hbt, beq_iff_eq, ite_false]
    obtain ⟨o, ho, h4⟩ := bind_eq_ok h3
    rw [map_find?_eq]
    rcases find_acts_rel ha h1 ho with ⟨rfl, hn⟩ | ⟨i, rfl, hi, hs⟩
    · simp only [Result.ok.injEq] at h4; subst h4; simp [hn]
    · rw [hs]
      dsimp only at h4
      obtain ⟨ae, hae, h5⟩ := bind_eq_ok h4
      obtain ⟨hi', rfl⟩ := index_eq_ok hae
      have ec := ha.get hi' hi
      simp only [List.get_eq_getElem] at ec
      simp only [Option.map_some, Set.contains]
      exact uids_contain_rel ec.2.2.2.1 h2 h5

theorem maybe_descendent_of_rel {acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {acts' : ActionSchema}
    (ha : RActs acts acts') {e1 e2 : cedarc_kernel.types.Name} {e1' e2' : Name}
    (h1 : RName e1 e1') (h2 : RName e2 e2') {r : Bool}
    (h : cedarc_kernel.lookup.maybe_descendent_of acts e1 e2 = ok r) : r = acts'.maybeDescendentOf e1' e2' := by
  unfold ActionSchema.maybeDescendentOf
  have hf : (fun (x : EntityUID × ActionSchemaEntry) => match x with
      | (act, entry) => decide (act.ty = e1') && entry.ancestors.any (EntityUID.ty · == e2')) =
      (fun x => decide (x.1.ty = e1') && x.2.ancestors.elts.any (EntityUID.ty · == e2')) := by
    funext ⟨a, b⟩; rfl
  rw [hf]
  refine any_rel acts'.toList _ (cedarc_kernel.lookup.maybe_descendent_of_loop acts e1 e2)
    (fun i r h => ?_) h
  have hll := ha.length_eq
  rw [cedarc_kernel.lookup.maybe_descendent_of_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < acts'.toList.length := by omega
    obtain ⟨c, hc, h3⟩ := bind_eq_ok h
    obtain ⟨b, hb, h4⟩ := bind_eq_ok h3
    obtain ⟨_, rfl⟩ := index_eq_ok hc
    have ec := ha.get hi hil
    simp only [List.get_eq_getElem] at ec
    have ee := name_eq_rel ec.1.1 h1 hb
    refine Or.inl ⟨hil, ?_⟩
    split at h4
    · rename_i hbt
      obtain ⟨b1, hb1, h5⟩ := bind_eq_ok h4
      have ee1 := uids_any_ty_rel ec.2.2.2.1 h2 hb1
      split at h5
      · simp only [Result.ok.injEq] at h5; subst h5
        exact Or.inl ⟨by simp_all, rfl⟩
      · obtain ⟨i1, hi1, h6⟩ := bind_eq_ok h5
        exact Or.inr ⟨by simp_all, i1, add1_eq_ok hi1, h6⟩
    · obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
      exact Or.inr ⟨by simp_all, i1, add1_eq_ok hi1, h5⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem env_descendent_of_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env')
    {e1 e2 : cedarc_kernel.types.Name} {e1' e2' : Name} (h1 : RName e1 e1') (h2 : RName e2 e2') {r : Bool}
    (h : cedarc_kernel.lookup.env_descendent_of env e1 e2 = ok r) : r = env'.descendentOf e1' e2' := by
  unfold cedarc_kernel.lookup.env_descendent_of at h
  unfold TypeEnv.descendentOf
  obtain ⟨b, hb, h3⟩ := bind_eq_ok h
  have eb := name_eq_rel h1 h2 hb
  split at h3
  · rename_i hbt
    rw [eb] at hbt
    simp only [decide_eq_true_eq] at hbt
    simp only [Result.ok.injEq] at h3
    simp [hbt, ← h3]
  · rename_i hbt
    rw [eb] at hbt
    simp only [decide_eq_true_eq] at hbt
    simp only [hbt, ite_false]
    simp only [deref_bind] at h3
    obtain ⟨o, ho, h4⟩ := bind_eq_ok h3
    rw [map_find?_eq]
    rcases find_ets_rel he.1 h1 ho with ⟨rfl, hn⟩ | ⟨i, rfl, hi, hs⟩
    · rw [hn]
      exact maybe_descendent_of_rel he.2.1 h1 h2 h4
    · rw [hs]
      dsimp only at h4
      obtain ⟨ee, hee, h5⟩ := bind_eq_ok h4
      obtain ⟨hi', rfl⟩ := index_eq_ok hee
      have ec := he.1.get hi' hi
      simp only [List.get_eq_getElem] at ec
      obtain ⟨_, hen⟩ := ec
      simp only [Option.map_some]
      revert h5 hen
      cases env.ets.val[i.val].entry <;> cases env'.ets.toList[i.val].2 <;> intro h5 hen <;>
        simp only [REntry] at hen <;> dsimp only at h5
      · simp only [EntitySchemaEntry.ancestors, Set.contains]
        exact names_contain_rel hen.1 h2 h5
      · simp only [Result.ok.injEq] at h5; subst h5
        simp [EntitySchemaEntry.ancestors, Set.contains, Set.empty]
        exact fun h => by cases h

/-! ### `entityUID?`, `entityUIDs?`, `actionUID?` -/

def ROptUid : Option cedarc_kernel.types.Uid → Option EntityUID → Prop
  | none, none => True
  | some u, some u' => RUid u u'
  | _, _ => False

def ROptUids : Option (alloc.vec.Vec cedarc_kernel.types.Uid) → Option (List EntityUID) → Prop
  | none, none => True
  | some us, some us' => List.Forall₂ RUid us.val us'
  | _, _ => False

theorem entity_uid_rel {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {r}
    (h : cedarc_kernel.comb.entity_uid x = ok r) : ROptUid r (entityUID? x') := by
  unfold cedarc_kernel.comb.entity_uid at h
  cases x <;> cases x' <;> simp only [RExpr] at hx <;> dsimp only at h <;>
    (try (simp only [Result.ok.injEq] at h; subst h; simp [ROptUid, entityUID?]))
  rename_i p p'
  cases p <;> cases p' <;> simp only [RPrim] at hx <;> dsimp only at h <;>
    (try (simp only [Result.ok.injEq] at h; subst h; simp [ROptUid, entityUID?]))
  obtain ⟨u, hu, h1⟩ := bind_eq_ok h
  simp only [Result.ok.injEq] at h1; subst h1
  rw [clone_uid_ok _ _ hu]
  exact hx

theorem entity_uids_list_loop_rel {xs : alloc.vec.Vec cedarc_kernel.types.Expr} {xs' : List Expr}
    (hx : List.Forall₂ RExpr xs.val xs') :
    ∀ (i : Usize) (out : alloc.vec.Vec cedarc_kernel.types.Uid) (us : List EntityUID),
      List.Forall₂ RUid out.val us → ∀ r, cedarc_kernel.comb.entity_uids_list_loop xs out i = ok r →
      ROptUids r (((xs'.drop i.val).mapM entityUID?).map (us ++ ·)) := by
  intro i out us hus r h
  have hll := hx.length_eq
  induction hm : xs.val.length - i.val generalizing i out us with
  | zero =>
    rw [cedarc_kernel.comb.entity_uids_list_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      simpa [ROptUids] using hus
  | succ m ih =>
    rw [cedarc_kernel.comb.entity_uids_list_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      have hil : i.val < xs'.length := by omega
      obtain ⟨c, hc, h1⟩ := bind_eq_ok h
      obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hc
      have ec := hx.get hi hil
      simp only [List.get_eq_getElem] at ec
      have eo := entity_uid_rel ec ho
      rw [List.drop_eq_getElem_cons hil, List.mapM_cons]
      revert eo h2
      cases o <;> cases entityUID? xs'[i.val] <;> intro h2 eo <;> simp only [ROptUid] at eo <;>
        dsimp only at h2
      · simp only [Result.ok.injEq] at h2; subst h2; simp [ROptUids]
      · rename_i u u'
        obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        have := ih i1 out1 (us ++ [u']) (by
          rw [push_eq_ok ho1]; exact List.rel_append hus (List.Forall₂.cons eo List.Forall₂.nil))
          h4 (by have := add1_eq_ok hi1; omega)
        rw [add1_eq_ok hi1] at this
        cases hm' : (xs'.drop (i.val + 1)).mapM entityUID? <;> rw [hm'] at this <;>
          simpa [ROptUids] using this
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem entity_uids_rel {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {r}
    (h : cedarc_kernel.comb.entity_uids x = ok r) : ROptUids r (entityUIDs? x') := by
  unfold cedarc_kernel.comb.entity_uids at h
  cases x <;> cases x' <;> simp only [RExpr] at hx <;> dsimp only at h <;>
    (try (simp only [Result.ok.injEq] at h; subst h; simp [ROptUids, entityUIDs?]))
  rename_i xs xs'
  rw [RExprs_iff] at hx
  have := entity_uids_list_loop_rel hx 0#usize _ [] (by simp) r h
  simpa [entityUIDs?] using this

theorem action_uid_rel {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x')
    {acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {acts' : ActionSchema} (ha : RActs acts acts')
    {r} (h : cedarc_kernel.comb.action_uid x acts = ok r) : ROptUid r (actionUID? x' acts') := by
  unfold cedarc_kernel.comb.action_uid at h
  unfold actionUID?
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  have eo := entity_uid_rel hx ho
  revert eo h1
  cases o <;> cases entityUID? x' <;> intro h1 eo <;> simp only [ROptUid] at eo <;> dsimp only at h1
  · simp only [Result.ok.injEq] at h1; subst h1; simp [ROptUid]
  · rename_i u u'
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have eb := acts_contain_rel ha eo hb
    subst eb
    split at h2 <;> simp only [Result.ok.injEq] at h2 <;> subst h2 <;> simp_all [ROptUid]

/-! ### `typeOfInₑ` and `typeOfInₛ` -/

theorem tt_if_ok (b : Bool) {r} (h : cedarc_kernel.comb.tt_if b = ok r) :
    absBT r = if b then .tt else .ff := by
  unfold cedarc_kernel.comb.tt_if at h
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h <;> subst h <;> rfl

theorem in_ety_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env')
    {e1 e2 : cedarc_kernel.types.Name} {e1' e2' : Name} (h1 : RName e1 e1') (h2 : RName e2 e2') {r}
    (h : cedarc_kernel.comb.in_ety env e1 e2 = ok r) :
    absBT r = if env'.descendentOf e1' e2' then .anyBool else .ff := by
  unfold cedarc_kernel.comb.in_ety at h
  obtain ⟨b, hb, h3⟩ := bind_eq_ok h
  rw [← env_descendent_of_rel he h1 h2 hb]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h3 <;> subst h3 <;> rfl

theorem type_of_in_e_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env')
    {e1 e2 : cedarc_kernel.types.Name} {e1' e2' : Name} (h1 : RName e1 e1') (h2 : RName e2 e2')
    {x1 x2 : cedarc_kernel.types.Expr} {x1' x2' : Expr} (hx1 : RExpr x1 x1') (hx2 : RExpr x2 x2') {r}
    (h : cedarc_kernel.comb.type_of_in_e e1 e2 x1 x2 env = ok r) :
    absBT r = typeOfInₑ e1' e2' x1' x2' env' := by
  unfold cedarc_kernel.comb.type_of_in_e at h
  unfold typeOfInₑ
  simp only [deref_bind] at h
  obtain ⟨o, ho, h3⟩ := bind_eq_ok h
  have eo := action_uid_rel hx1 he.2.1 ho
  revert eo h3
  cases o <;> cases actionUID? x1' env'.acts <;> intro h3 eo <;> simp only [ROptUid] at eo <;>
    dsimp only at h3
  · exact in_ety_rel he h1 h2 h3
  · rename_i u1 u1'
    obtain ⟨o1, ho1, h4⟩ := bind_eq_ok h3
    have eo1 := entity_uid_rel hx2 ho1
    revert eo1 h4
    cases o1 <;> cases entityUID? x2' <;> intro h4 eo1 <;> simp only [ROptUid] at eo1 <;>
      dsimp only at h4
    · exact in_ety_rel he h1 h2 h4
    · rename_i u2 u2'
      obtain ⟨b, hb, h5⟩ := bind_eq_ok h4
      rw [tt_if_ok b h5, act_descendent_of_rel he.2.1 eo eo1 hb]

theorem any_act_descendent_of_rel {acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {acts' : ActionSchema}
    (ha : RActs acts acts') {u1 : cedarc_kernel.types.Uid} {u1' : EntityUID} (h1 : RUid u1 u1')
    {us : alloc.vec.Vec cedarc_kernel.types.Uid} {us' : List EntityUID} (hu : List.Forall₂ RUid us.val us')
    {r : Bool} (h : cedarc_kernel.comb.any_act_descendent_of acts u1 us = ok r) :
    r = us'.any (acts'.descendentOf u1' ·) := by
  refine any_rel us' _ (cedarc_kernel.comb.any_act_descendent_of_loop acts u1 us) (fun i r h => ?_) h
  have hll := hu.length_eq
  rw [cedarc_kernel.comb.any_act_descendent_of_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    have hil : i.val < us'.length := by omega
    obtain ⟨c, hc, h3⟩ := bind_eq_ok h
    obtain ⟨b, hb, h4⟩ := bind_eq_ok h3
    obtain ⟨_, rfl⟩ := index_eq_ok hc
    have ec := hu.get hi hil
    simp only [List.get_eq_getElem] at ec
    have ee := act_descendent_of_rel ha h1 ec hb
    refine Or.inl ⟨hil, ?_⟩
    split at h4
    · simp only [Result.ok.injEq] at h4; subst h4
      exact Or.inl ⟨by simpa [ee] using ‹b = true›, rfl⟩
    · obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
      exact Or.inr ⟨by simpa [ee] using ‹¬ b = true›, i1, add1_eq_ok hi1, h5⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem type_of_in_s_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env')
    {e1 e2 : cedarc_kernel.types.Name} {e1' e2' : Name} (h1 : RName e1 e1') (h2 : RName e2 e2')
    {x1 x2 : cedarc_kernel.types.Expr} {x1' x2' : Expr} (hx1 : RExpr x1 x1') (hx2 : RExpr x2 x2') {r}
    (h : cedarc_kernel.comb.type_of_in_s e1 e2 x1 x2 env = ok r) :
    absBT r = typeOfInₛ e1' e2' x1' x2' env' := by
  unfold cedarc_kernel.comb.type_of_in_s at h
  unfold typeOfInₛ
  simp only [deref_bind] at h
  obtain ⟨o, ho, h3⟩ := bind_eq_ok h
  have eo := action_uid_rel hx1 he.2.1 ho
  revert eo h3
  cases o <;> cases actionUID? x1' env'.acts <;> intro h3 eo <;> simp only [ROptUid] at eo <;>
    dsimp only at h3
  · exact in_ety_rel he h1 h2 h3
  · rename_i u1 u1'
    obtain ⟨o1, ho1, h4⟩ := bind_eq_ok h3
    have eo1 := entity_uids_rel hx2 ho1
    revert eo1 h4
    cases o1 <;> cases entityUIDs? x2' <;> intro h4 eo1 <;> simp only [ROptUids] at eo1 <;>
      dsimp only at h4
    · exact in_ety_rel he h1 h2 h4
    · rename_i us us'
      obtain ⟨b, hb, h5⟩ := bind_eq_ok h4
      rw [tt_if_ok b h5, any_act_descendent_of_rel he.2.1 eo eo1 hb]

/-! ### `subty` -/

theorem subty_rel {a b : cedarc_kernel.types.CedarType} {a' b' : CedarType} (ha : RTy a a') (hb : RTy b b')
    {r : Bool} (h : cedarc_kernel.lub.subty a b = ok r) : r = subty a' b' := by
  unfold cedarc_kernel.lub.subty at h
  unfold subty
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  have el := lub_rel' ha hb ho
  revert el h1
  cases o <;> cases lub? a' b' <;> intro h1 el <;> simp only [ROptTy] at el <;> dsimp only at h1
  · simp only [Result.ok.injEq] at h1; exact h1.symm
  · exact cty_eq_rel' el hb h1

/-! ### Slim annotations of unary and binary applications -/

theorem slimT_unaryApp (op : UnaryOp) (x : TypedExpr) (ty : CedarType) :
    slimT (.unaryApp op x ty) =
      ⟨ty, safeOp₁ op && safeT x, if safeOp₁ op then readsT x else none, []⟩ := by
  simp [slimT, TypedExpr.typeOf, safeT, readsT, guardsT]

theorem slimT_binaryApp (op : BinaryOp) (a b : TypedExpr) (ty : CedarType) :
    slimT (.binaryApp op a b ty) =
      ⟨ty, safeOp₂ op && safeT a && safeT b,
        if safeOp₂ op then catReads (readsT a) (readsT b) else none, []⟩ := by
  simp [slimT, TypedExpr.typeOf, safeT, readsT, guardsT]

theorem safe_op1_rel {op : cedarc_kernel.types.UnaryOp} {op' : UnaryOp} (hop : RUnaryOp op op') {b}
    (h : cedarc_kernel.comb.safe_op1 op = ok b) : b = safeOp₁ op' := by
  unfold cedarc_kernel.comb.safe_op1 at h
  cases op <;> cases op' <;> simp only [RUnaryOp] at hop <;> simp only [Result.ok.injEq] at h <;>
    subst h <;> rfl

theorem safe_op2_ok (op : cedarc_kernel.types.BinaryOp) {b}
    (h : cedarc_kernel.comb.safe_op2 op = ok b) : b = safeOp₂ (absBinOp op) := by
  unfold cedarc_kernel.comb.safe_op2 at h
  cases op <;> simp only [Result.ok.injEq] at h <;> subst h <;> rfl

theorem opt_reads_rel {r : Option (alloc.vec.Vec cedarc_kernel.types.Read)} {r' : Option (List (Expr × Attr))}
    (hr : ROptReads r r') (b : Bool) {o} (h : cedarc_kernel.comb.opt_reads b r = ok o) :
    ROptReads o (if b then r' else none) := by
  unfold cedarc_kernel.comb.opt_reads at h
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h ⊢
  · subst h; trivial
  · rw [clone_reads_opt_ok _ _ h]; exact hr

theorem unary_slim_rel {op : cedarc_kernel.types.UnaryOp} {op' : UnaryOp} (hop : RUnaryOp op op')
    {s1 : cedarc_kernel.types.Slim} {tx : TypedExpr} (hs : RSlim s1 (slimT tx))
    {ty : cedarc_kernel.types.CedarType} {ty' : CedarType} (ht : RTy ty ty') {s}
    (h : cedarc_kernel.comb.unary_slim op s1 ty = ok s) : RSlim s (slimT (.unaryApp op' tx ty')) := by
  unfold cedarc_kernel.comb.unary_slim at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [safe_op1_rel hop hb] at h1
  rw [slimT_unaryApp]
  obtain ⟨_, hsafe, hreads, _⟩ := hs
  simp only [slimT] at hsafe hreads
  cases hso : safeOp₁ op' <;> rw [hso] at h1 <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 <;>
    obtain ⟨t, ht', h2⟩ := bind_eq_ok h1 <;> simp only [Result.ok.injEq] at ht' <;> subst ht' <;>
    obtain ⟨o, ho, h3⟩ := bind_eq_ok h2 <;> simp only [Result.ok.injEq] at h3 <;> subst h3
  · have := opt_reads_rel hreads false ho
    exact ⟨ht, by simp, by simpa using this, RReads_nil⟩
  · have := opt_reads_rel hreads true ho
    exact ⟨ht, by simp [hsafe], by simpa using this, RReads_nil⟩

theorem binary_slim_rel (op : cedarc_kernel.types.BinaryOp)
    {s1 s2 : cedarc_kernel.types.Slim} {a b : TypedExpr} (h1 : RSlim s1 (slimT a)) (h2 : RSlim s2 (slimT b))
    {ty : cedarc_kernel.types.CedarType} {ty' : CedarType} (ht : RTy ty ty') {s}
    (h : cedarc_kernel.comb.binary_slim op s1 s2 ty = ok s) :
    RSlim s (slimT (.binaryApp (absBinOp op) a b ty')) := by
  unfold cedarc_kernel.comb.binary_slim at h
  obtain ⟨k, hk, h3⟩ := bind_eq_ok h
  rw [safe_op2_ok op hk] at h3
  rw [slimT_binaryApp]
  obtain ⟨_, hsafe1, hreads1, _⟩ := h1
  obtain ⟨_, hsafe2, hreads2, _⟩ := h2
  simp only [slimT] at hsafe1 hreads1 hsafe2 hreads2
  obtain ⟨t, ht', h4⟩ := bind_eq_ok h3
  have e : t = (s1, s2, safeOp₂ (absBinOp op) && s1.safe && s2.safe) := by
    revert ht'
    cases safeOp₂ (absBinOp op) <;> cases s1.safe <;> simp <;> intro h <;> exact h.symm
  subst e
  obtain ⟨o, ho, h5⟩ := bind_eq_ok h4
  obtain ⟨o1, ho1, h6⟩ := bind_eq_ok h5
  simp only [Result.ok.injEq] at h6; subst h6
  exact ⟨ht, by simp [hsafe1, hsafe2],
    opt_reads_rel (cat_reads_rel hreads1 hreads2 ho) _ ho1, RReads_nil⟩

theorem unary_expr_rel {op : cedarc_kernel.types.UnaryOp} {op' : UnaryOp} (hop : RUnaryOp op op')
    {a : cedarc_kernel.types.Expr} {a' : Expr} (ha : RExpr a a') {e}
    (h : cedarc_kernel.comb.unary_expr op a = ok e) : RExpr e (.unaryApp op' a') := by
  unfold cedarc_kernel.comb.unary_expr at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  simp only [rc_new_bind, Result.ok.injEq] at h1; subst h1
  rw [clone_unary_op_ok _ _ ho]
  exact ⟨hop, ha⟩

theorem binary_expr_rel (op : cedarc_kernel.types.BinaryOp)
    {a b : cedarc_kernel.types.Expr} {a' b' : Expr} (ha : RExpr a a') (hb : RExpr b b') {e}
    (h : cedarc_kernel.comb.binary_expr op a b = ok e) : RExpr e (.binaryApp (absBinOp op) a' b') := by
  unfold cedarc_kernel.comb.binary_expr at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  simp only [rc_new_bind, Result.ok.injEq] at h1; subst h1
  rw [clone_binary_op_ok _ _ ho]
  exact ⟨rfl, ha, hb⟩

/-! ### `typeOfUnaryApp` -/

/-- The type `typeOfUnaryApp op` gives an operand of type `t`, if any (`unary_ty` in Rust). -/
def unaryTy : UnaryOp → CedarType → Option CedarType
  | .not, .bool x => some (.bool x.not)
  | .neg, .int => some .int
  | .isEmpty, .set _ => some (.bool .anyBool)
  | .like _, .string => some (.bool .anyBool)
  | .is ety₁, .entity ety₂ => some (.bool (if ety₁ = ety₂ then .tt else .ff))
  | _, _ => none

theorem typeOfUnaryApp_eq (op : UnaryOp) (tx : TypedExpr) :
    typeOfUnaryApp op tx = match unaryTy op tx.typeOf with
      | some ty => .ok (.unaryApp op tx ty, ∅)
      | none => .error (.unexpectedType tx.typeOf) := by
  unfold typeOfUnaryApp
  generalize tx.typeOf = t
  cases op <;> cases t <;> rfl

theorem unary_ty_rel {op : cedarc_kernel.types.UnaryOp} {op' : UnaryOp} (hop : RUnaryOp op op')
    {t : cedarc_kernel.types.CedarType} {t' : CedarType} (ht : RTy t t') {o}
    (h : cedarc_kernel.comb.unary_ty op t = ok o) : ROptTy o (unaryTy op' t') := by
  unfold cedarc_kernel.comb.unary_ty at h
  cases op <;> cases op' <;> simp only [RUnaryOp] at hop <;> cases t <;> cases t' <;>
    simp only [RTy] at ht <;> dsimp only at h <;>
    (try (simp only [Result.ok.injEq] at h; subst h; simp [ROptTy, unaryTy, RTy, absBT]))
  · rename_i x x'
    obtain ⟨bt, hbt, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    unfold cedarc_kernel.comb.bt_not at hbt
    subst ht
    cases x <;> simp only [Result.ok.injEq] at hbt <;> subst hbt <;> rfl
  · rename_i n n' e e'
    obtain ⟨b, hb, h1⟩ := bind_eq_ok h
    obtain ⟨bt, hbt, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    have eb := name_eq_rel hop ht hb
    have := tt_if_ok b hbt
    subst eb
    simp only [ROptTy, unaryTy, RTy, this, decide_eq_true_eq]

theorem type_of_unary_app_rel {op : cedarc_kernel.types.UnaryOp} {op' : UnaryOp} (hop : RUnaryOp op op')
    {s1 : cedarc_kernel.types.Slim} {e1 : cedarc_kernel.types.Expr} {tx1 : TypedExpr}
    (hs : RSlim s1 (slimT tx1)) (he : RExpr e1 tx1.toExpr) {o}
    (h : cedarc_kernel.comb.type_of_unary_app op s1 e1 = ok o) :
    ROut o (some (typeOfUnaryApp op' tx1)) := by
  unfold cedarc_kernel.comb.type_of_unary_app at h
  simp only [rc_new_bind] at h
  obtain ⟨ot, hot, h1⟩ := bind_eq_ok h
  have et := unary_ty_rel hop hs.1 hot
  simp only [slimT] at et
  rw [typeOfUnaryApp_eq]
  revert et h1
  cases ot <;> cases unaryTy op' tx1.typeOf <;> intro h1 et <;> simp only [ROptTy] at et <;>
    dsimp only at h1
  · simp only [Result.ok.injEq] at h1; subst h1; trivial
  · rename_i ty ty'
    obtain ⟨s, hs', h2⟩ := bind_eq_ok h1
    obtain ⟨e, he', h3⟩ := bind_eq_ok h2
    simp only [Result.ok.injEq] at h3; subst h3
    exact ⟨unary_slim_rel hop hs et hs', by simpa [TypedExpr.toExpr] using unary_expr_rel hop he he',
      RCaps_nil⟩

/-! ### `typeOfEq` -/

/-- The boolean type `typeOfEq` gives operands of types `t1`, `t2` that are not both literals
    (`eq_ty` in Rust, after `lit_pair_eq`). -/
def eqTyNL (t1 t2 : CedarType) : Option BoolType :=
  match lub? t1 t2 with
  | some _ => some .anyBool
  | none =>
    match t1, t2 with
    | .entity _, .entity _ => some .ff
    | _, _ => none

/-- The boolean type `typeOfEq` gives operands of types `t1`, `t2` and expressions `x1`, `x2`,
    if any (`eq_ty` in Rust). -/
def eqTy (t1 t2 : CedarType) (x1 x2 : Expr) : Option BoolType :=
  match x1, x2 with
  | .lit p1, .lit p2 => some (if p1 = p2 then .tt else .ff)
  | _, _ => eqTyNL t1 t2

theorem typeOfEq_eq (tx1 tx2 : TypedExpr) (x1 x2 : Expr) :
    typeOfEq tx1 tx2 x1 x2 = match eqTy tx1.typeOf tx2.typeOf x1 x2 with
      | some b => .ok (.binaryApp .eq tx1 tx2 (.bool b), ∅)
      | none => .error (.lubErr tx1.typeOf tx2.typeOf) := by
  unfold typeOfEq
  split
  · rename_i p1 p2
    by_cases hp : p1 = p2 <;> simp [eqTy, hp, Function.comp, Cedar.Validation.ok]
  · rename_i hn
    have e : eqTy tx1.typeOf tx2.typeOf x1 x2 = eqTyNL tx1.typeOf tx2.typeOf := by
      unfold eqTy
      split
      · exact (hn _ _ rfl rfl).elim
      · rfl
    rw [e]
    unfold eqTyNL
    generalize lub? tx1.typeOf tx2.typeOf = l
    cases l
    · generalize tx1.typeOf = t1
      generalize tx2.typeOf = t2
      cases t1 <;> cases t2 <;> rfl
    · rfl

theorem lit_pair_eq_rel {x1 x2 : cedarc_kernel.types.Expr} {x1' x2' : Expr} (hx1 : RExpr x1 x1')
    (hx2 : RExpr x2 x2') {o} (h : cedarc_kernel.comb.lit_pair_eq x1 x2 = ok o) :
    o = match x1', x2' with
      | .lit p1, .lit p2 => some (decide (p1 = p2))
      | _, _ => none := by
  unfold cedarc_kernel.comb.lit_pair_eq at h
  cases x1 <;> cases x1' <;> simp only [RExpr] at hx1 <;> dsimp only at h <;>
    (try (simp only [Result.ok.injEq] at h; exact h.symm))
  cases x2 <;> cases x2' <;> simp only [RExpr] at hx2 <;> dsimp only at h <;>
    (try (simp only [Result.ok.injEq] at h; exact h.symm))
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  simp only [Result.ok.injEq] at h1; subst h1
  rw [prim_eq_rel hx1 hx2 hb]

def isEnt : CedarType → Bool
  | .entity _ => true
  | _ => false

theorem eqTyNL_none {t1 t2 : CedarType} (h : lub? t1 t2 = none) :
    eqTyNL t1 t2 = if isEnt t1 && isEnt t2 then some .ff else none := by
  unfold eqTyNL
  rw [h]
  cases t1 <;> cases t2 <;> rfl

theorem is_entity_ty_rel {t : cedarc_kernel.types.CedarType} {t' : CedarType} (ht : RTy t t') {b}
    (h : cedarc_kernel.lub.is_entity_ty t = ok b) : b = isEnt t' := by
  unfold cedarc_kernel.lub.is_entity_ty at h
  cases t <;> cases t' <;> simp only [RTy] at ht <;> simp only [Result.ok.injEq] at h <;> subst h <;> rfl

theorem eq_ty_rel {t1 t2 : cedarc_kernel.types.CedarType} {t1' t2' : CedarType} (ht1 : RTy t1 t1')
    (ht2 : RTy t2 t2') {x1 x2 : cedarc_kernel.types.Expr} {x1' x2' : Expr} (hx1 : RExpr x1 x1')
    (hx2 : RExpr x2 x2') {o} (h : cedarc_kernel.comb.eq_ty t1 t2 x1 x2 = ok o) :
    o.map absBT = eqTy t1' t2' x1' x2' := by
  unfold cedarc_kernel.comb.eq_ty at h
  obtain ⟨ol, hol, h1⟩ := bind_eq_ok h
  have el := lit_pair_eq_rel hx1 hx2 hol
  cases ol with
  | some b =>
    unfold eqTy
    dsimp only at h1
    obtain ⟨bt, hbt, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    split at el
    · simp only [Option.some.injEq] at el; subst el
      simp [tt_if_ok _ hbt]
    · simp at el
  | none =>
    dsimp only at h1
    have e : eqTy t1' t2' x1' x2' = eqTyNL t1' t2' := by
      unfold eqTy
      split
      · simp at el
      · rfl
    rw [e]
    obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h1
    have eo1 := lub_rel' ht1 ht2 ho1
    generalize hl : lub? t1' t2' = L at eo1
    cases o1 <;> cases L <;> simp only [ROptTy] at eo1 <;> dsimp only at h2
    · rw [eqTyNL_none hl]
      obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
      have eb := is_entity_ty_rel ht1 hb
      subst eb
      revert h3
      cases isEnt t1' <;> intro h3 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and] at h3 ⊢
      · simp only [Result.ok.injEq] at h3; subst h3; rfl
      · obtain ⟨b1, hb1, h4⟩ := bind_eq_ok h3
        have eb1 := is_entity_ty_rel ht2 hb1
        subst eb1
        revert h4
        cases isEnt t2' <;> intro h4 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h4 ⊢ <;>
          subst h4 <;> rfl
    · simp only [Result.ok.injEq] at h2; subst h2
      unfold eqTyNL; rw [hl]; rfl

theorem type_of_eq_rel {s1 s2 : cedarc_kernel.types.Slim} {e1 e2 : cedarc_kernel.types.Expr}
    {tx1 tx2 : TypedExpr} (hs1 : RSlim s1 (slimT tx1)) (he1 : RExpr e1 tx1.toExpr)
    (hs2 : RSlim s2 (slimT tx2)) (he2 : RExpr e2 tx2.toExpr)
    {x1 x2 : cedarc_kernel.types.Expr} {x1' x2' : Expr} (hx1 : RExpr x1 x1') (hx2 : RExpr x2 x2') {o}
    (h : cedarc_kernel.comb.type_of_eq s1 e1 s2 e2 x1 x2 = ok o) :
    ROut o (some (typeOfEq tx1 tx2 x1' x2')) := by
  unfold cedarc_kernel.comb.type_of_eq at h
  simp only [rc_new_bind] at h
  obtain ⟨ob, hob, h1⟩ := bind_eq_ok h
  have eb := eq_ty_rel hs1.1 hs2.1 hx1 hx2 hob
  simp only [slimT] at eb
  rw [typeOfEq_eq, ← eb]
  cases ob with
  | none => simp only [Result.ok.injEq] at h1; subst h1; trivial
  | some b =>
    dsimp only at h1
    obtain ⟨s, hs', h2⟩ := bind_eq_ok h1
    obtain ⟨e, he', h3⟩ := bind_eq_ok h2
    simp only [Result.ok.injEq] at h3; subst h3
    exact ⟨binary_slim_rel _ hs1 hs2 (ty' := .bool (absBT b)) (by simp [RTy]) hs',
      by simpa [TypedExpr.toExpr, absBinOp] using binary_expr_rel _ he1 he2 he', RCaps_nil⟩

end KernelProofs

