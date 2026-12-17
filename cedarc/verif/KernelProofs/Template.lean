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

import KernelProofs.TInput
import CedarcSpec.Exec.Template

/-!
# Slot typing and link validity

Refinement of `kernel/src/template.rs` against `CedarcSpec/Exec/Template.lean:53-133`:
`trueify_scope`, `trueified`, `slot_uid_valid`, `scope_slot`, `scope_slot_valid`,
`slots_valid`, `slot_test`, `test_ff`, `slot_ff`, `fail_envs_of`, `fail_envs` against
`trueifyScope`, `trueified`, `slotUIDValid`, `scopeSlot`, `scopeSlotValid`, `slotsValid`,
`slotTest`, `testFF`, `slotFF`, `failEnvsOf`, `failEnvs`; and `root_types` (`typing.rs`)
against `rootTypes` (`Policy.lean:82`).

Then `Template.lean:135-229`: `template_info` (relation `RTemplateInfo`), `link_valid_with`,
`link_valid`, `fresh_eid`, `slot_candidates`, `candidate_envs`, `has_valid_link_with`,
`has_valid_link`, `slot_ids`, `slot_types`, `type_candidates`, `link_types_with`,
`link_types`, `link_type_check`. `utf8_length` counts the bytes that do not continue a code
point (`b &&& 0xC0 ≠ 0x80`); every character's UTF-8 encoding has exactly one such byte
(`countP_utf8EncodeChar`), so it is `String.length` (`utf8_length_rel`). `slot_env2` is
`Map.make` of two bindings: `List.canonicalize` of two pairs puts the smaller slot first and
keeps the first binding of two equal slots (`slot_env2_rel`, through `bytes_lt_rel`).
-/

open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.Merged

namespace KernelProofs

/-! ### The trueified template -/

theorem trueify_scope_rel {s : cedarc_kernel.tinput.ScopeTemplate} {s' : ScopeTemplate}
    (hs : RScopeTemplate s s') {r} (h : cedarc_kernel.template.trueify_scope s = ok r) :
    RScope r (trueifyScope s') := by
  unfold cedarc_kernel.template.trueify_scope at h
  rcases s with _ | (u | x) | (u | x) | n | ⟨n, u | x⟩ <;>
    rcases s' with _ | (u' | x') | (u' | x') | n' | ⟨n', u' | x'⟩ <;>
    (try simp only [RScopeTemplate, RUidOrSlot, and_false] at hs) <;> (try simp only [trueifyScope])
  all_goals first
    | (simp only [Result.ok.injEq] at h; subst h; trivial)
    | (obtain ⟨v, hv, h1⟩ := bind_eq_ok h
       obtain ⟨w, hw, h2⟩ := bind_eq_ok h1
       simp only [Result.ok.injEq] at h2; subst h2
       rw [clone_name_ok _ _ hv, clone_uid_ok _ _ hw]; exact hs)
    | (obtain ⟨v, hv, h1⟩ := bind_eq_ok h
       simp only [Result.ok.injEq] at h1; subst h1
       first
         | (rw [clone_uid_ok _ _ hv]; exact hs)
         | (rw [clone_name_ok _ _ hv]; exact hs.1)
         | (rw [clone_name_ok _ _ hv]; exact hs))

/-- `trueified` (`Template.lean:66`). -/
theorem trueified_rel {id : alloc.vec.Vec Std.U8} {id' : PolicyID} (hid : RStr id id')
    {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t') {r}
    (h : cedarc_kernel.template.trueified id t = ok r) : RPolicy r (trueified id' t') := by
  obtain ⟨hef, hps, has, hrs, hcs⟩ := ht
  unfold cedarc_kernel.template.trueified at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨ef, hef1, h2⟩ := bind_eq_ok h1
  obtain ⟨ps, hps1, h3⟩ := bind_eq_ok h2
  obtain ⟨as1, has1, h4⟩ := bind_eq_ok h3
  obtain ⟨rs, hrs1, h5⟩ := bind_eq_ok h4
  obtain ⟨cs, hcs1, h6⟩ := bind_eq_ok h5
  simp only [Result.ok.injEq] at h6; subst h6
  rw [clone_bytes_ok _ _ hv, clone_effect_ok _ _ hef1, clone_action_scope_ok _ _ has1,
    clone_conditions_ok _ hcs1]
  have ep := trueify_scope_rel hps hps1
  have er := trueify_scope_rel hrs hrs1
  obtain ⟨e', ⟨pst⟩, a', ⟨rst⟩, c'⟩ := t'
  exact ⟨hid, hef, ep, has, er, hcs⟩

theorem RStr_empty : RStr (alloc.vec.Vec.new Std.U8) (default : PolicyID) := by
  simp [RStr, alloc.vec.Vec.new]

/-! ### Slots -/

/-- `slot_uid_valid` (`Template.lean:76`). -/
theorem slot_uid_valid_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {u : cedarc_kernel.types.Uid} {u' : EntityUID} (hu : RUid u u') {r}
    (h : cedarc_kernel.template.slot_uid_valid u s = ok r) : r = slotUIDValid u' s' := by
  unfold cedarc_kernel.template.slot_uid_valid at h
  obtain ⟨u1, hu1, h1⟩ := bind_eq_ok h
  obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
  rw [clone_uid_ok _ _ hu1] at hc
  have e := check_entities_rel hs (show RExpr (.Lit (.Uid u)) (.lit (.entityUID u')) from hu) hc
  unfold slotUIDValid
  generalize checkEntities s' _ = c' at e
  rcases c with _ | n <;> rcases c' with _ | _ <;> simp only [RChk] at e <;>
    simp only [Result.ok.injEq] at h2 <;> subst h2 <;> rfl

/-- `scope_slot` (`Template.lean:80`). -/
theorem scope_slot_rel {st : cedarc_kernel.tinput.ScopeTemplate} {st' : ScopeTemplate}
    (hs : RScopeTemplate st st') {r} (h : cedarc_kernel.template.scope_slot st = ok r) :
    ROpt RStr r (scopeSlot st') := by
  unfold cedarc_kernel.template.scope_slot at h
  rcases st with _ | (u | x) | (u | x) | n | ⟨n, u | x⟩ <;>
    rcases st' with _ | (u' | x') | (u' | x') | n' | ⟨n', u' | x'⟩ <;>
    (try simp only [RScopeTemplate, RUidOrSlot, and_false] at hs) <;> (try simp only [scopeSlot])
  all_goals first
    | (simp only [Result.ok.injEq] at h; subst h; trivial)
    | (obtain ⟨v, hv, h1⟩ := bind_eq_ok h
       simp only [Result.ok.injEq] at h1; subst h1
       rw [clone_bytes_ok _ _ hv]; first | exact hs | exact hs.2)

/-- `scope_slot_valid` (`Template.lean:85`). -/
theorem scope_slot_valid_rel {env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid)}
    {σ : SlotEnv} (he : RSlotEnv env σ) {s : cedarc_kernel.types.Schema} {s' : Schema}
    (hs : RSchema s s') {st : cedarc_kernel.tinput.ScopeTemplate} {st' : ScopeTemplate}
    (hst : RScopeTemplate st st') {r} (h : cedarc_kernel.template.scope_slot_valid env s st = ok r) :
    r = scopeSlotValid σ s' st' := by
  unfold cedarc_kernel.template.scope_slot_valid at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  have e0 := scope_slot_rel hst ho
  unfold scopeSlotValid
  revert e0
  cases scopeSlot st' <;> rcases o with _ | x <;> simp only [ROpt, false_imp_iff] <;> intro e0
  · simp only [Result.ok.injEq] at h1; exact h1.symm
  · obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h1
    have e1 := slot_env_find_rel he e0 ho1
    revert e1
    cases σ.find? _ <;> rcases o1 with _ | u <;> simp only [ROpt, false_imp_iff] <;> intro e1
    · simp only [Result.ok.injEq] at h2; exact h2.symm
    · exact slot_uid_valid_rel hs e1 h2

/-- `slots_valid` (`Template.lean:93`). -/
theorem slots_valid_rel {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid)} {σ : SlotEnv}
    (he : RSlotEnv env σ) {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.template.slots_valid t env s = ok r) : r = slotsValid t' σ s' := by
  obtain ⟨e', ⟨pst⟩, a', ⟨rst⟩, c'⟩ := t'
  obtain ⟨_, hps, _, hrs, _⟩ := ht
  simp only [ptScope, rtScope] at hps hrs
  unfold cedarc_kernel.template.slots_valid at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [scope_slot_valid_rel he hs hps hb] at h1
  simp only [slotsValid]
  split at h1
  · rename_i hb1; rw [hb1, Bool.true_and]; exact scope_slot_valid_rel he hs hrs h1
  · rename_i hb1; simp only [Result.ok.injEq] at h1; subst h1; simp_all

/-- `slot_test` (`Template.lean:100`). -/
theorem slot_test_rel (v : cedarc_kernel.types.Var)
    {env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid)} {σ : SlotEnv}
    (he : RSlotEnv env σ) {st : cedarc_kernel.tinput.ScopeTemplate} {st' : ScopeTemplate}
    (hst : RScopeTemplate st st') {r} (h : cedarc_kernel.template.slot_test v env st = ok r) :
    ROpt RExpr r (slotTest (absVar v) σ st') := by
  unfold cedarc_kernel.template.slot_test at h
  rcases st with _ | (u | x) | (u | x) | n | ⟨n, u | x⟩ <;>
    rcases st' with _ | (u' | x') | (u' | x') | n' | ⟨n', u' | x'⟩ <;>
    (try simp only [RScopeTemplate, RUidOrSlot, and_false] at hst) <;> (try simp only [slotTest])
  all_goals try (simp only [Result.ok.injEq] at h; subst h; trivial)
  all_goals
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    have e1 := slot_env_find_rel he (by first | exact hst | exact hst.2) ho
    revert e1
    cases σ.find? _ <;> rcases o with _ | u <;> simp only [ROpt, false_imp_iff, Option.map] <;> intro e1
    · simp only [Result.ok.injEq] at h1; subst h1; trivial
    · obtain ⟨x1, hx1, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      first | exact var_eq_entity_uid_rel e1 hx1 | exact var_in_entity_uid_rel e1 hx1

/-! ### Slot tests typed `false` -/

/-- `test_ff` (`Template.lean:106`). -/
theorem test_ff_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env')
    {x : Option cedarc_kernel.types.Expr} {x' : Option Expr} (hx : ROpt RExpr x x') {r}
    (h : cedarc_kernel.template.test_ff env x = ok r) : r = testFF env' x' := by
  unfold cedarc_kernel.template.test_ff at h
  rcases x with _ | x <;> rcases x' with _ | x' <;> simp only [ROpt] at hx
  · simp only [Result.ok.injEq] at h; subst h; rfl
  · obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    exact is_ff_rel (type_in_rel he hx ho) h1

/-- `slot_ff` (`Template.lean:116`). -/
theorem slot_ff_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env')
    {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {senv : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid)} {σ : SlotEnv}
    (hσ : RSlotEnv senv σ) {r} (h : cedarc_kernel.template.slot_ff env t senv = ok r) :
    r = slotFF env' t' σ := by
  obtain ⟨e', ⟨pst⟩, a', ⟨rst⟩, c'⟩ := t'
  obtain ⟨_, hps, has, hrs, _⟩ := ht
  simp only [ptScope, rtScope] at hps hrs
  unfold cedarc_kernel.template.slot_ff at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
  rw [test_ff_rel he (slot_test_rel _ hσ hps ho) hb] at h2
  simp only [slotFF]
  split at h2
  · rename_i hb1; simp only [Result.ok.injEq] at h2; subst h2; simp [absVar] at hb1; simp [hb1]
  · rename_i hb1
    simp only [absVar, Bool.not_eq_true] at hb1
    rw [hb1, Bool.false_or]
    obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨b1, hb2, h4⟩ := bind_eq_ok h3
    rw [test_ff_rel he (slot_test_rel _ hσ hrs ho1) hb2] at h4
    split at h4
    · rename_i hb3
      simp only [absVar] at hb3
      rw [hb3, Bool.true_and]
      obtain ⟨s1, hs1, h5⟩ := bind_eq_ok h4
      simp only [rc_new_bind, deref_bind] at h5
      obtain ⟨e1, he1, h6⟩ := bind_eq_ok h5
      obtain ⟨e2, he2, h7⟩ := bind_eq_ok h6
      obtain ⟨o2, ho2, h8⟩ := bind_eq_ok h7
      have es := trueify_scope_rel hps hs1
      unfold cedarc_kernel.policy.principal_scope_to_expr at he1
      have ee1 : RExpr e1 ((trueifyScope pst).toExpr .principal) := by
        simpa [absVar] using scope_to_expr_rel es _ he1
      have ee2 := action_scope_to_expr_rel has he2
      have ea : RExpr (.And e1 e2) (.and ((trueifyScope pst).toExpr .principal) a'.toExpr) := by
        simp only [RExpr]; exact ⟨ee1, ee2⟩
      exact is_bool_rel (type_in_rel he ea ho2) h8
    · rename_i hb3
      simp only [Result.ok.injEq] at h4; subst h4
      simp only [absVar, Bool.not_eq_true] at hb3
      simp [hb3]

/-! ### `failEnvs` -/

/-- `fail_envs_of` refines `failEnvsOf p` for every `p` (`Template.lean:124`). -/
theorem fail_envs_of_rel (p : Policy) {envs : alloc.vec.Vec cedarc_kernel.types.Env}
    {envs' : List TypeEnv} (he : List.Forall₂ REnv envs.val envs')
    {rs : alloc.vec.Vec cedarc_kernel.types.Out} {rs' : List ResultType}
    (hr : List.Forall₂ RRes rs.val rs') {r} (h : cedarc_kernel.template.fail_envs_of envs rs = ok r) :
    List.Forall₂ REnv r.val (failEnvsOf p envs' rs') := by
  have hle := he.length_eq
  have hlr := hr.length_eq
  let l := envs'.zip rs'
  let q : TypeEnv × ResultType → Bool := fun er => !(checkRoot p er.1 er.2).isOk
  have := filter_loop l.length (idxKeep l q) (fun j y => ∃ x, l[j]? = some x ∧ REnv y x.1)
    (cedarc_kernel.template.fail_envs_of_loop envs rs) (by
      intro out i r h
      rw [cedarc_kernel.template.fail_envs_of_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        dsimp only at h
        split at h
        · rename_i hj; rw [usize_lt_len] at hj
          have hil : i.val < l.length := by simp [l]; omega
          obtain ⟨o, ho, h1⟩ := bind_eq_ok h
          obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
          obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
          obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
          obtain ⟨_, rfl⟩ := index_eq_ok ho
          have hl : l[i.val]? = some (envs'[i.val], rs'[i.val]) := by
            simp [l, List.getElem?_zip_eq_some, List.getElem?_eq_getElem (show i.val < envs'.length by omega),
              List.getElem?_eq_getElem (show i.val < rs'.length by omega)]
          have ec := check_root_rel p envs'[i.val] (forall₂_get hr i.val hj (by omega)) hc
          refine Or.inl ⟨hil, ?_⟩
          rcases c with u | x
          · simp only [Result.ok.injEq] at ho1; subst ho1
            have hk : idxKeep l q i.val = false := by
              simp only [idxKeep, hl, q]
              revert ec; cases checkRoot p _ _ <;> simp [RExc, Except.isOk, Except.toBool]
            exact Or.inr ⟨hk, i1, add1_eq_ok hi1, h4⟩
          · obtain ⟨e, hex, ho2⟩ := bind_eq_ok ho1
            obtain ⟨e1, he1, ho3⟩ := bind_eq_ok ho2
            obtain ⟨_, rfl⟩ := index_eq_ok hex
            rw [clone_env_ok _ _ he1] at ho3
            have hk : idxKeep l q i.val = true := by
              simp only [idxKeep, hl, q]
              revert ec; cases checkRoot p _ _ <;> simp [RExc, Except.isOk, Except.toBool]
            exact Or.inl ⟨hk, _, out1, i1, ⟨_, hl, forall₂_get he i.val hi (by omega)⟩,
              push_eq_ok ho3, add1_eq_ok hi1, h4⟩
        · rename_i hj; rw [usize_lt_len] at hj
          simp only [Result.ok.injEq] at h
          exact Or.inr ⟨by simp [l]; omega, h.symm⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by simp [l]; omega, h.symm⟩) _ 0#usize r h
  obtain ⟨ys, hr', hf⟩ := this
  simp only [alloc.vec.Vec.new] at hr'
  rw [hr']
  have := forall₂_filter_idx (R := fun y (x : TypeEnv × ResultType) => REnv y x.1) l q hf
  unfold failEnvsOf
  exact List.forall₂_map_right_iff.mpr this

/-- `root_types` refines `rootTypes` (`Policy.lean:82`). -/
theorem root_types_rel {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p')
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {r} (h : cedarc_kernel.typing.root_types p envs = ok r) :
    List.Forall₂ RRes r.val (rootTypes p' envs') := by
  unfold cedarc_kernel.typing.root_types at h
  obtain ⟨⟨m, rs⟩, hw, h1⟩ := bind_eq_ok h
  have h2 : (ok rs : Std.Result _) = ok r := h1
  simp only [Result.ok.injEq] at h2; subst h2
  exact (type_all_in_rel hp he hw).2

/-- `fail_envs` (`Template.lean:129`). -/
theorem fail_envs_rel {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.template.fail_envs t s = ok r) : List.Forall₂ REnv r.val (failEnvs t' s') := by
  unfold cedarc_kernel.template.fail_envs at h
  obtain ⟨p, hp, h1⟩ := bind_eq_ok h
  obtain ⟨envs, henvs, h2⟩ := bind_eq_ok h1
  obtain ⟨rs, hrs, h3⟩ := bind_eq_ok h2
  have ep := trueified_rel RStr_empty ht hp
  have ee := environments_rel hs henvs
  exact fail_envs_of_rel _ ee (root_types_rel ep ee hrs) h3

/-! ### `TemplateInfo` and link validity -/

def RTemplateInfo (i : cedarc_kernel.template.TemplateInfo) (i' : TemplateInfo) : Prop :=
  i.entities_ok = i'.entitiesOk ∧ List.Forall₂ REnv i.fail_envs.val i'.failEnvs

/-- `template_info` (`Template.lean:139`). -/
theorem template_info_rel {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.template.template_info t s = ok r) : RTemplateInfo r (templateInfo t' s') := by
  unfold cedarc_kernel.template.template_info at h
  obtain ⟨p, hp, h1⟩ := bind_eq_ok h
  obtain ⟨e, he, h2⟩ := bind_eq_ok h1
  obtain ⟨c, hc, h3⟩ := bind_eq_ok h2
  obtain ⟨b, hb, h4⟩ := bind_eq_ok h3
  obtain ⟨v, hv, h5⟩ := bind_eq_ok h4
  simp only [Result.ok.injEq] at h5; subst h5
  have ep := trueified_rel RStr_empty ht hp
  have ee := policy_to_expr_rel ep he
  have ec := check_entities_rel hs ee hc
  refine ⟨?_, fail_envs_rel ht hs hv⟩
  unfold cedarc_kernel.template.is_ok_entities at hb
  simp only [templateInfo]
  generalize checkEntities s' _ = c' at ec
  rcases c with _ | n <;> rcases c' with _ | _ <;> simp only [RChk] at ec <;>
    simp only [Result.ok.injEq] at hb <;> subst hb <;> rfl

theorem all_of_idx {α} (l : List α) (p : α → Bool) (r : Bool)
    (h : r = true ↔ ∀ j, 0 ≤ j → j < l.length → ∃ hj : j < l.length, p l[j] = true) :
    r = l.all p := by
  have e : l.all p = true ↔ ∀ j, 0 ≤ j → j < l.length → ∃ hj : j < l.length, p l[j] = true := by
    rw [List.all_eq_true]
    constructor
    · intro hx j _ hj; exact ⟨hj, hx _ (List.getElem_mem hj)⟩
    · intro hx x hm
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
      obtain ⟨_, e⟩ := hx j (Nat.zero_le _) hj
      exact e
  exact Bool.eq_iff_iff.mpr (h.trans e.symm)

theorem any_of_idx {α} (l : List α) (p : α → Bool) (r : Bool)
    (h : r = true ↔ ∃ j, 0 ≤ j ∧ j < l.length ∧ ∃ hj : j < l.length, p l[j] = true) :
    r = l.any p := by
  have e : l.any p = true ↔ ∃ j, 0 ≤ j ∧ j < l.length ∧ ∃ hj : j < l.length, p l[j] = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x, hm, hx⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
      exact ⟨j, Nat.zero_le _, hj, hj, hx⟩
    · rintro ⟨j, _, hj, _, hx⟩; exact ⟨_, List.getElem_mem hj, hx⟩
  exact Bool.eq_iff_iff.mpr (h.trans e.symm)

/-- `info.failEnvs.all (slotFF · t σ)` (`Template.lean:147`). -/
theorem all_slot_ff_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {t : cedarc_kernel.tinput.Template} {t' : Template}
    (ht : RTemplate t t') {senv : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid)}
    {σ : SlotEnv} (hσ : RSlotEnv senv σ) {r}
    (h : cedarc_kernel.template.all_slot_ff envs t senv = ok r) : r = envs'.all (slotFF · t' σ) := by
  have hl := he.length_eq
  apply all_of_idx
  exact all_loop envs'.length (fun j => ∃ hj : j < envs'.length, slotFF envs'[j] t' σ = true)
    (cedarc_kernel.template.all_slot_ff_loop envs t senv) (by
      intro i r h
      rw [cedarc_kernel.template.all_slot_ff_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨e, he1, h1⟩ := bind_eq_ok h
        obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
        obtain ⟨_, rfl⟩ := index_eq_ok he1
        have eb := slot_ff_rel (forall₂_get he i.val hi (by omega)) ht hσ hb
        refine Or.inl ⟨by omega, ?_⟩
        split at h2
        · rename_i hb1
          obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
          exact Or.inr ⟨⟨by omega, by rw [← eb]; exact hb1⟩, i1, add1_eq_ok hi1, h3⟩
        · rename_i hb1
          simp only [Result.ok.injEq] at h2; subst h2
          exact Or.inl ⟨fun ⟨_, hh⟩ => hb1 (by rw [eb]; exact hh), rfl⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h

/-- `link_valid_with` (`Template.lean:146`). -/
theorem link_valid_with_rel {i : cedarc_kernel.template.TemplateInfo} {i' : TemplateInfo}
    (hi : RTemplateInfo i i') {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {senv : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid)} {σ : SlotEnv}
    (hσ : RSlotEnv senv σ) {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.template.link_valid_with i t senv s = ok r) :
    r = linkValidWith i' t' σ s' := by
  obtain ⟨he, hf⟩ := hi
  unfold cedarc_kernel.template.link_valid_with at h
  simp only [linkValidWith, ← he]
  split at h
  · rename_i h0
    rw [h0, Bool.true_and]
    obtain ⟨b, hb, h1⟩ := bind_eq_ok h
    rw [← slots_valid_rel ht hσ hs hb]
    split at h1
    · rename_i h2; rw [h2, Bool.true_and]; exact all_slot_ff_rel hf ht hσ h1
    · rename_i h2; simp only [Result.ok.injEq] at h1; subst h1; simp [h2]
  · rename_i h0; simp only [Result.ok.injEq] at h; subst h; simp [h0]

/-- `link_valid` (`Template.lean:150`). -/
theorem link_valid_rel {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {senv : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid)} {σ : SlotEnv}
    (hσ : RSlotEnv senv σ) {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.template.link_valid t senv s = ok r) : r = linkValid t' σ s' := by
  unfold cedarc_kernel.template.link_valid at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  exact link_valid_with_rel (template_info_rel ht hs hi) ht hσ hs h1

/-! ### `freshEid` -/

/-- A byte that continues a UTF-8 code point. -/
def contB (b : UInt8) : Bool := b &&& 0xC0 == 0x80

theorem countP_utf8EncodeChar (c : Char) :
    (String.utf8EncodeChar c).countP (fun b => !contB b) = 1 := by
  have l1 : ∀ x : UInt8, x < 128 → (x &&& 0xc0) ≠ 0x80 := by decide
  have l2 : ∀ x : UInt8, ((x &&& 0x1f ||| 0xc0) &&& 0xc0) = 0xc0 := by decide
  have l3 : ∀ x : UInt8, ((x &&& 0x0f ||| 0xe0) &&& 0xc0) = 0xc0 := by decide
  have l4 : ∀ x : UInt8, ((x &&& 0x07 ||| 0xf0) &&& 0xc0) = 0xc0 := by decide
  have l5 : ∀ x : UInt8, ((x &&& 0x3f ||| 0x80) &&& 0xc0) = 0x80 := by decide
  rcases c.utf8Size_eq with e | e | e | e
  · rw [String.utf8EncodeChar_eq_singleton e]
    have hv : c.val ≤ 127 := Char.utf8Size_eq_one_iff.1 e
    have : c.val.toUInt8 < 128 := by
      rw [UInt32.le_iff_toNat_le] at hv
      rw [UInt8.lt_iff_toNat_lt]
      simp only [UInt32.toNat_toUInt8]
      have : (127 : UInt32).toNat = 127 := rfl
      have : (128 : UInt8).toNat = 128 := rfl
      omega
    simp [contB]
    exact l1 _ this
  · rw [String.utf8EncodeChar_eq_cons_cons e]; simp [contB, l2, l5]
  · rw [String.utf8EncodeChar_eq_cons_cons_cons e]; simp [contB, l3, l5]
  · rw [String.utf8EncodeChar_eq_cons_cons_cons_cons e]; simp [contB, l4, l5]

theorem countP_enc (cs : List Char) : (enc cs).countP (fun b => !contB b) = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [enc_cons, List.countP_append, countP_utf8EncodeChar, ih, List.length_cons]; omega

theorem cont_step (x : Std.U8) : ((x &&& 192#u8) != 128#u8) = !contB (toU8 x) := by
  have e : toU8 (x &&& 192#u8) = toU8 x &&& 0xC0 := rfl
  have e2 : toU8 128#u8 = 0x80 := rfl
  have h3 : (x &&& 192#u8 == 128#u8) = (toU8 x &&& 0xC0 == 0x80) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h; rw [← e, h, e2]
    · intro h; apply toU8_inj; rw [e, h, e2]
  simp only [contB, bne, h3]

theorem utf8_length_loop_ok (s : alloc.vec.Vec Std.U8) : ∀ (n i r : Usize),
    cedarc_kernel.template.utf8_length_loop s n i = ok r →
      r.val = n.val + ((s.val.drop i.val).map toU8).countP (fun b => !contB b) := by
  intro n i r h
  induction hm : s.val.length - i.val generalizing n i with
  | zero =>
    rw [cedarc_kernel.template.utf8_length_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      simp [List.drop_eq_nil_of_le (show s.val.length ≤ i.val by omega)]
  | succ m ih =>
    rw [cedarc_kernel.template.utf8_length_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hx
      obtain ⟨c3, hc3, h1⟩ := bind_eq_ok h1
      simp only [lift, Result.ok.injEq] at hc3; subst hc3
      obtain ⟨n1, hn1, h2⟩ := bind_eq_ok h1
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      have hi1' := add1_eq_ok hi1
      rw [ih n1 i1 h3 (by omega), List.drop_eq_getElem_cons hi, List.map_cons, List.countP_cons,
        ← cont_step, hi1']
      split at hn1
      · rename_i hc; rw [uadd_ok hn1, hc]; simp; omega
      · rename_i hc; simp only [Result.ok.injEq] at hn1; subst hn1
        simp only [Bool.not_eq_true] at hc; rw [hc]; simp
    · rename_i hi; rw [usize_lt_len] at hi; omega

/-- `utf8_length` is `String.length`. -/
theorem utf8_length_rel {v : alloc.vec.Vec Std.U8} {s : String} (hv : RStr v s) {r : Usize}
    (h : cedarc_kernel.template.utf8_length v = ok r) : r.val = s.length := by
  have := utf8_length_loop_ok v 0#usize 0#usize r h
  rw [rstr_iff] at hv
  rw [this, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, hv, countP_enc,
    String.length_toList]
  simp

theorem max_usize_ok {a b r : Usize} (h : cedarc_kernel.template.max_usize a b = ok r) :
    r.val = max a.val b.val := by
  unfold cedarc_kernel.template.max_usize at h
  split at h <;> simp only [Result.ok.injEq] at h <;> subst h <;> rename_i hab <;>
    simp only [UScalar.lt_equiv] at hab <;> omega

theorem max_len_strs_loop_ok {xs : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {xs' : List String}
    (hx : List.Forall₂ RStr xs.val xs') : ∀ (m i r : Usize),
    cedarc_kernel.template.max_len_strs_loop xs m i = ok r →
      r.val = (xs'.drop i.val).foldl (fun n s => max n s.length) m.val := by
  have hl := hx.length_eq
  intro m i r h
  induction hm : xs.val.length - i.val generalizing m i with
  | zero =>
    rw [cedarc_kernel.template.max_len_strs_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      simp [List.drop_eq_nil_of_le (show xs'.length ≤ i.val by omega)]
  | succ k ih =>
    rw [cedarc_kernel.template.max_len_strs_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨x, hx1, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hx1
      obtain ⟨n, hn, h2⟩ := bind_eq_ok h1
      obtain ⟨m1, hm1, h3⟩ := bind_eq_ok h2
      obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
      rw [ih m1 i1 h4 (by have := add1_eq_ok hi1; omega), add1_eq_ok hi1,
        List.drop_eq_getElem_cons (show i.val < xs'.length by omega), List.foldl_cons,
        max_usize_ok hm1, utf8_length_rel (forall₂_get hx i.val hi (by omega)) hn]
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem max_len_acts_loop_ok {acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry} {acts' : ActionSchema}
    (ha : RActs acts acts') : ∀ (m i r : Usize),
    cedarc_kernel.template.max_len_acts_loop acts m i = ok r →
      r.val = ((acts'.toList.drop i.val).map (·.1.eid)).foldl (fun n s => max n s.length) m.val := by
  have hl := ha.length_eq
  intro m i r h
  induction hm : acts.val.length - i.val generalizing m i with
  | zero =>
    rw [cedarc_kernel.template.max_len_acts_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      simp [List.drop_eq_nil_of_le (show acts'.toList.length ≤ i.val by omega)]
  | succ k ih =>
    rw [cedarc_kernel.template.max_len_acts_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨x, hx1, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hx1
      simp only [deref_bind] at h1
      obtain ⟨n, hn, h2⟩ := bind_eq_ok h1
      obtain ⟨m1, hm1, h3⟩ := bind_eq_ok h2
      obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
      have ea := forall₂_get ha i.val hi (by omega)
      rw [ih m1 i1 h4 (by have := add1_eq_ok hi1; omega), add1_eq_ok hi1,
        List.drop_eq_getElem_cons (show i.val < acts'.toList.length by omega), List.map_cons,
        List.foldl_cons, max_usize_ok hm1, utf8_length_rel ea.1.2 hn]
    · rename_i hi; rw [usize_lt_len] at hi; omega

/-- The eids of the enumerations of `ets`, as `freshEid` lists them. -/
def enumEids (ets : List (EntityType × EntitySchemaEntry)) : List String :=
  ets.flatMap fun (_, e) => match e with
    | .enum eids => eids.toList
    | .standard _ => []

theorem max_len_ets_loop_ok {ets : alloc.vec.Vec cedarc_kernel.types.EtsEntry} {ets' : EntitySchema}
    (he : REts ets ets') : ∀ (m i r : Usize),
    cedarc_kernel.template.max_len_ets_loop ets m i = ok r →
      r.val = (enumEids (ets'.toList.drop i.val)).foldl (fun n s => max n s.length) m.val := by
  have hl := he.length_eq
  intro m i r h
  induction hm : ets.val.length - i.val generalizing m i with
  | zero =>
    rw [cedarc_kernel.template.max_len_ets_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      simp [List.drop_eq_nil_of_le (show ets'.toList.length ≤ i.val by omega), enumEids]
  | succ k ih =>
    rw [cedarc_kernel.template.max_len_ets_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨x, hx1, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hx1
      obtain ⟨m1, hm1, h2⟩ := bind_eq_ok h1
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      have ee := forall₂_get he i.val hi (by omega)
      rw [ih m1 i1 h3 (by have := add1_eq_ok hi1; omega), add1_eq_ok hi1,
        List.drop_eq_getElem_cons (show i.val < ets'.toList.length by omega)]
      simp only [enumEids, List.flatMap_cons, List.foldl_append]
      obtain ⟨_, hen⟩ := ee
      revert hm1 hen
      cases ets.val[i.val].entry <;> cases ets'.toList[i.val].2 <;> intro hm1 hen <;>
        simp only [REntry] at hen
      · simp only [Result.ok.injEq] at hm1; subst hm1; rfl
      · rename_i es es'
        have := max_len_strs_loop_ok hen m 0#usize m1 hm1
        simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at this
        rw [this]; rfl
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem fresh_eid_loop_ok (n : Usize) : ∀ (out : alloc.vec.Vec Std.U8) (i : Usize) (r : alloc.vec.Vec Std.U8),
    cedarc_kernel.template.fresh_eid_loop n out i = ok r →
      r.val = out.val ++ List.replicate (n.val - i.val) 120#u8 := by
  intro out i r h
  induction hm : n.val - i.val generalizing out i with
  | zero =>
    rw [cedarc_kernel.template.fresh_eid_loop.eq_1] at h
    split at h
    · rename_i hi; rw [UScalar.lt_equiv] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h; simp
  | succ k ih =>
    rw [cedarc_kernel.template.fresh_eid_loop.eq_1] at h
    split at h
    · rename_i hi; rw [UScalar.lt_equiv] at hi
      obtain ⟨out1, ho, h1⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
      have hi1' := add1_eq_ok hi1
      rw [ih out1 i1 h2 (by omega), push_eq_ok ho, List.append_assoc, List.replicate_succ]
      rfl
    · rename_i hi; rw [UScalar.lt_equiv] at hi; omega

/-- `fresh_eid` (`Template.lean:155`). -/
theorem fresh_eid_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.template.fresh_eid s = ok r) : RStr r (freshEid s') := by
  unfold cedarc_kernel.template.fresh_eid at h
  obtain ⟨a, ha, h1⟩ := bind_eq_ok h
  obtain ⟨n, hn, h2⟩ := bind_eq_ok h1
  obtain ⟨out, ho, h3⟩ := bind_eq_ok h2
  have e1 := max_len_acts_loop_ok hs.2 0#usize 0#usize a ha
  have e2 := max_len_ets_loop_ok hs.1 a 0#usize n hn
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at e1 e2
  have e3 := fresh_eid_loop_ok n out 0#usize r h3
  rw [push_eq_ok ho] at e3
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at e3
  have hfold : (s'.acts.toList.map (·.1.eid) ++ enumEids s'.ets.toList).foldl
      (fun n s => max n s.length) 0 = n.val := by
    rw [List.foldl_append, ← e1, ← e2]
  have key : freshEid s' = String.ofList (List.replicate (n.val + 1) 'x') := by
    unfold freshEid
    rw [← hfold]
    rfl
  rw [rstr_iff, e3, key, String.toList_ofList]
  have hv : (alloc.vec.Vec.new Std.U8).val = [] := rfl
  rw [hv, List.nil_append, List.singleton_append, ← List.replicate_succ, List.map_replicate]
  generalize n.val + 1 = k
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.replicate_succ, enc_cons, ih]; rfl

/-! ### `slotCandidates` -/

theorem enum_uids_into_loop_ok {ty : cedarc_kernel.types.Name} {ty' : Name} (hty : RName ty ty')
    {eids : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {eids' : List String}
    (he : List.Forall₂ RStr eids.val eids') : ∀ out i r,
    cedarc_kernel.template.enum_uids_into_loop ty eids out i = ok r →
      ∃ ys, r.val = out.val ++ ys ∧
        List.Forall₂ RUid ys ((eids'.drop i.val).flatMap fun eid => [({ ty := ty', eid } : EntityUID)]) := by
  have hl := he.length_eq
  exact concat_loop eids' RUid (fun eid => [({ ty := ty', eid } : EntityUID)])
    (fun out i => cedarc_kernel.template.enum_uids_into_loop ty eids out i) (by
      intro out i r h
      rw [cedarc_kernel.template.enum_uids_into_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨n, hn, h1⟩ := bind_eq_ok h
        obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
        obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
        simp only [rc_new_bind] at h3
        obtain ⟨out1, ho, h4⟩ := bind_eq_ok h3
        obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
        obtain ⟨_, rfl⟩ := index_eq_ok hv
        rw [clone_name_ok _ _ hn, clone_bytes_ok _ _ hv1] at ho
        exact Or.inl ⟨by omega, _, out1, i1,
          List.Forall₂.cons ⟨hty, forall₂_get he i.val hi (by omega)⟩ List.Forall₂.nil,
          push_eq_ok ho, add1_eq_ok hi1, h5⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩)

/-- The candidates of one entry of the entity schema (`Template.lean:167`). -/
def candF (fresh : String) : EntityType × EntitySchemaEntry → List EntityUID
  | (ty, .standard _) => [({ ty, eid := fresh } : EntityUID)]
  | (ty, .enum eids) => eids.toList.map fun eid => ({ ty, eid } : EntityUID)

theorem slot_candidates_loop0_ok {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {fresh : alloc.vec.Vec Std.U8} {fresh' : String} (hf : RStr fresh fresh') : ∀ out i v r,
    cedarc_kernel.template.slot_candidates_loop0 s fresh out i = ok (v, r) →
      v = s.acts ∧ ∃ ys, r.val = out.val ++ ys ∧
        List.Forall₂ RUid ys ((s'.ets.toList.drop i.val).flatMap (candF fresh')) := by
  have hl := hs.1.length_eq
  intro out i v r h
  induction hm : s.ets.val.length - i.val generalizing out i with
  | zero =>
    rw [cedarc_kernel.template.slot_candidates_loop0.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, [], by simp, by simp [List.drop_eq_nil_of_le (show s'.ets.toList.length ≤ i.val by omega)]⟩
  | succ k ih =>
    rw [cedarc_kernel.template.slot_candidates_loop0.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨ee, hee, h1⟩ := bind_eq_ok h
      obtain ⟨out1, ho, h2⟩ := bind_eq_ok h1
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      obtain ⟨_, rfl⟩ := index_eq_ok hee
      have hi1' := add1_eq_ok hi1
      obtain ⟨hv, zs, hr, hz⟩ := ih out1 i1 h3 (by omega)
      refine ⟨hv, ?_⟩
      rw [List.drop_eq_getElem_cons (show i.val < s'.ets.toList.length by omega), List.flatMap_cons]
      have ee := forall₂_get hs.1 i.val hi (by omega)
      obtain ⟨hty, hen⟩ := ee
      rw [hi1'] at hz
      generalize s'.ets.toList[i.val] = p at hty hen
      obtain ⟨ty', e'⟩ := p
      revert ho hen
      cases s.ets.val[i.val].entry <;> cases e' <;> intro ho hen <;> simp only [REntry] at hen
      · obtain ⟨n, hn, h4⟩ := bind_eq_ok ho
        obtain ⟨v1, hv1, h5⟩ := bind_eq_ok h4
        simp only [alloc.rc.Rc.Insts.CoreCloneClone.clone, Result.ok.injEq] at hv1; subst hv1
        rw [clone_name_ok _ _ hn] at h5
        refine ⟨{ ty := s.ets.val[i.val].ty, eid := fresh } :: zs, by rw [hr, push_eq_ok h5]; simp, ?_⟩
        exact List.Forall₂.cons ⟨hty, hf⟩ hz
      · rename_i es es'
        obtain ⟨ys, hys, hy⟩ := enum_uids_into_loop_ok hty hen out 0#usize out1 ho
        simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, flatMap_single] at hy
        refine ⟨ys ++ zs, by rw [hr, hys, List.append_assoc], List.rel_append hy hz⟩
    · rename_i hi; rw [usize_lt_len] at hi; omega

/-- `slot_candidates` (`Template.lean:165`). -/
theorem slot_candidates_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.template.slot_candidates s = ok r) :
    List.Forall₂ RUid r.val (slotCandidates s') := by
  unfold cedarc_kernel.template.slot_candidates at h
  obtain ⟨fresh, hf, h1⟩ := bind_eq_ok h
  simp only [rc_new_bind] at h1
  obtain ⟨⟨v, out⟩, ho, h2⟩ := bind_eq_ok h1
  have ef := fresh_eid_rel hs hf
  obtain ⟨rfl, ys, hr, hy⟩ := slot_candidates_loop0_ok hs ef _ 0#usize v out ho
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hy
  have hal := hs.2.length_eq
  obtain ⟨zs, hr2, hz⟩ := concat_loop s'.acts.toList RUid (fun p => [p.1])
    (cedarc_kernel.template.slot_candidates_loop1 s.acts) (by
      intro out i r h
      rw [cedarc_kernel.template.slot_candidates_loop1.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨ae, hae, h1⟩ := bind_eq_ok h
        obtain ⟨u, hu, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        obtain ⟨_, rfl⟩ := index_eq_ok hae
        rw [clone_uid_ok _ _ hu] at ho
        exact Or.inl ⟨by omega, _, out1, i1,
          List.Forall₂.cons (forall₂_get hs.2 i.val hi (by omega)).1 List.Forall₂.nil,
          push_eq_ok ho, add1_eq_ok hi1, h4⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) out 0#usize r h2
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, flatMap_single] at hz
  have key : slotCandidates s' = s'.ets.toList.flatMap (candF (freshEid s')) ++
      s'.acts.toList.map (·.1) := by
    unfold slotCandidates
    dsimp only
    congr 2
    funext p
    obtain ⟨ty, e⟩ := p
    cases e <;> rfl
  rw [key, hr2, hr]
  simp only [alloc.vec.Vec.new]
  exact List.rel_append hy hz

/-! ### `candidateEnvs` -/

theorem RSlotEnv_empty : RSlotEnv (alloc.vec.Vec.new _) (Map.empty : SlotEnv) := by
  simp [RSlotEnv, alloc.vec.Vec.new, Map.empty, Map.toList]

/-- `slot_env1`: `Map.make [(s, u)]`. -/
theorem slot_env1_rel {s : alloc.vec.Vec Std.U8} {s' : SlotID} (hs : RStr s s')
    {u : cedarc_kernel.types.Uid} {u' : EntityUID} (hu : RUid u u') {r}
    (h : cedarc_kernel.template.slot_env1 s u = ok r) : RSlotEnv r (Map.make [(s', u')]) := by
  unfold cedarc_kernel.template.slot_env1 at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨u1, hu1, h2⟩ := bind_eq_ok h1
  rw [clone_bytes_ok _ _ hv, clone_uid_ok _ _ hu1] at h2
  simp only [RSlotEnv, push_eq_ok h2, Map.make, Map.toList, List.canonicalize, List.insertCanonical,
    alloc.vec.Vec.new]
  exact List.Forall₂.cons ⟨hs, hu⟩ List.Forall₂.nil

/-- `slot_env2`: `Map.make [(s, u), (s2, u2)]` (`Cedar/Data/List.lean:34,51`). -/
theorem slot_env2_rel {s : alloc.vec.Vec Std.U8} {s' : SlotID} (hs : RStr s s')
    {u : cedarc_kernel.types.Uid} {u' : EntityUID} (hu : RUid u u')
    {s2 : alloc.vec.Vec Std.U8} {s2' : SlotID} (hs2 : RStr s2 s2')
    {u2 : cedarc_kernel.types.Uid} {u2' : EntityUID} (hu2 : RUid u2 u2') {r}
    (h : cedarc_kernel.template.slot_env2 s u s2 u2 = ok r) :
    RSlotEnv r (Map.make [(s', u'), (s2', u2')]) := by
  unfold cedarc_kernel.template.slot_env2 at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [bytes_lt_rel hs hs2 hb] at h1
  simp only [RSlotEnv, Map.make, Map.toList, List.canonicalize, List.insertCanonical, gt_iff_lt]
  split at h1
  · rename_i hlt
    simp only [decide_eq_true_eq] at hlt
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    obtain ⟨u1, hu1, h3⟩ := bind_eq_ok h2
    obtain ⟨o, ho, h4⟩ := bind_eq_ok h3
    obtain ⟨v1, hv1, h5⟩ := bind_eq_ok h4
    obtain ⟨u3, hu3, h6⟩ := bind_eq_ok h5
    rw [clone_bytes_ok _ _ hv, clone_uid_ok _ _ hu1] at ho
    rw [clone_bytes_ok _ _ hv1, clone_uid_ok _ _ hu3] at h6
    rw [push_eq_ok h6, push_eq_ok ho]
    simp only [hlt, ↓reduceIte]
    simp only [alloc.vec.Vec.new]
    exact .cons ⟨hs, hu⟩ (.cons ⟨hs2, hu2⟩ .nil)
  · rename_i hlt
    simp only [decide_eq_true_eq] at hlt
    simp only [hlt, ↓reduceIte]
    obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
    rw [bytes_lt_rel hs2 hs hb1] at h2
    split at h2
    · rename_i hgt
      simp only [decide_eq_true_eq] at hgt
      obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
      obtain ⟨u1, hu1, h4⟩ := bind_eq_ok h3
      obtain ⟨o, ho, h5⟩ := bind_eq_ok h4
      obtain ⟨v1, hv1, h6⟩ := bind_eq_ok h5
      obtain ⟨u3, hu3, h7⟩ := bind_eq_ok h6
      rw [clone_bytes_ok _ _ hv, clone_uid_ok _ _ hu1] at ho
      rw [clone_bytes_ok _ _ hv1, clone_uid_ok _ _ hu3] at h7
      rw [push_eq_ok h7, push_eq_ok ho]
      simp only [hgt, ↓reduceIte]
      simp only [alloc.vec.Vec.new]
      exact .cons ⟨hs2, hu2⟩ (.cons ⟨hs, hu⟩ .nil)
    · rename_i hgt
      simp only [decide_eq_true_eq] at hgt
      obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
      obtain ⟨u1, hu1, h4⟩ := bind_eq_ok h3
      rw [clone_bytes_ok _ _ hv, clone_uid_ok _ _ hu1] at h4
      rw [push_eq_ok h4]
      simp only [hgt, ↓reduceIte]
      simp only [alloc.vec.Vec.new]
      exact .cons ⟨hs, hu⟩ .nil

/-- `slot_envs1`: `cs.map fun u => Map.make [(s, u)]`. -/
theorem slot_envs1_rel {s : alloc.vec.Vec Std.U8} {s' : SlotID} (hs : RStr s s')
    {cs : alloc.vec.Vec cedarc_kernel.types.Uid} {cs' : List EntityUID} (hc : List.Forall₂ RUid cs.val cs')
    {r} (h : cedarc_kernel.template.slot_envs1 s cs = ok r) :
    List.Forall₂ RSlotEnv r.val (cs'.map fun u => Map.make [(s', u)]) := by
  have hl := hc.length_eq
  obtain ⟨ys, hr, hy⟩ := concat_loop cs' RSlotEnv (fun u => [Map.make [(s', u)]])
    (cedarc_kernel.template.slot_envs1_loop s cs) (by
      intro out i r h
      rw [cedarc_kernel.template.slot_envs1_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨u, hu, h1⟩ := bind_eq_ok h
        obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        obtain ⟨_, rfl⟩ := index_eq_ok hu
        exact Or.inl ⟨by omega, _, out1, i1,
          .cons (slot_env1_rel hs (forall₂_get hc i.val hi (by omega)) hv) .nil,
          push_eq_ok ho, add1_eq_ok hi1, h4⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, flatMap_single] at hy
  simp only [alloc.vec.Vec.new] at hr
  rw [hr]; exact hy

theorem slot_envs2_into_rel {s : alloc.vec.Vec Std.U8} {s' : SlotID} (hs : RStr s s')
    {u : cedarc_kernel.types.Uid} {u' : EntityUID} (hu : RUid u u')
    {s2 : alloc.vec.Vec Std.U8} {s2' : SlotID} (hs2 : RStr s2 s2')
    {cs : alloc.vec.Vec cedarc_kernel.types.Uid} {cs' : List EntityUID} (hc : List.Forall₂ RUid cs.val cs')
    (acc : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid))) {r}
    (h : cedarc_kernel.template.slot_envs2_into acc s u s2 cs = ok r) :
    ∃ ys, r.val = acc.val ++ ys ∧
      List.Forall₂ RSlotEnv ys (cs'.map fun u2 => Map.make [(s', u'), (s2', u2)]) := by
  have hl := hc.length_eq
  obtain ⟨ys, hr, hy⟩ := concat_loop cs' RSlotEnv (fun u2 => [Map.make [(s', u'), (s2', u2)]])
    (cedarc_kernel.template.slot_envs2_into_loop s u s2 cs) (by
      intro out i r h
      rw [cedarc_kernel.template.slot_envs2_into_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨u1, hu1, h1⟩ := bind_eq_ok h
        obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        obtain ⟨_, rfl⟩ := index_eq_ok hu1
        exact Or.inl ⟨by omega, _, out1, i1,
          .cons (slot_env2_rel hs hu hs2 (forall₂_get hc i.val hi (by omega)) hv) .nil,
          push_eq_ok ho, add1_eq_ok hi1, h4⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) acc 0#usize r h
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, flatMap_single] at hy
  exact ⟨ys, hr, hy⟩

/-- `slot_envs2`: `cs.flatMap fun u => cs.map fun u2 => Map.make [(s, u), (s2, u2)]`. -/
theorem slot_envs2_rel {s : alloc.vec.Vec Std.U8} {s' : SlotID} (hs : RStr s s')
    {s2 : alloc.vec.Vec Std.U8} {s2' : SlotID} (hs2 : RStr s2 s2')
    {cs : alloc.vec.Vec cedarc_kernel.types.Uid} {cs' : List EntityUID} (hc : List.Forall₂ RUid cs.val cs')
    {r} (h : cedarc_kernel.template.slot_envs2 s s2 cs = ok r) :
    List.Forall₂ RSlotEnv r.val (cs'.flatMap fun u => cs'.map fun u2 => Map.make [(s', u), (s2', u2)]) := by
  have hl := hc.length_eq
  obtain ⟨ys, hr, hy⟩ := concat_loop cs' RSlotEnv (fun u => cs'.map fun u2 => Map.make [(s', u), (s2', u2)])
    (cedarc_kernel.template.slot_envs2_loop s s2 cs) (by
      intro out i r h
      rw [cedarc_kernel.template.slot_envs2_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨u1, hu1, h1⟩ := bind_eq_ok h
        obtain ⟨out1, ho, h2⟩ := bind_eq_ok h1
        obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        obtain ⟨_, rfl⟩ := index_eq_ok hu1
        obtain ⟨zs, hz, hzr⟩ := slot_envs2_into_rel hs (forall₂_get hc i.val hi (by omega)) hs2 hc out ho
        exact Or.inl ⟨by omega, zs, out1, i1, hzr, hz, add1_eq_ok hi1, h3⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hy
  simp only [alloc.vec.Vec.new] at hr
  rw [hr]; exact hy

/-- `candidate_envs` (`Template.lean:175`). -/
theorem candidate_envs_rel {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {cs : alloc.vec.Vec cedarc_kernel.types.Uid} {cs' : List EntityUID} (hc : List.Forall₂ RUid cs.val cs')
    {r} (h : cedarc_kernel.template.candidate_envs t cs = ok r) :
    List.Forall₂ RSlotEnv r.val (candidateEnvs t' cs') := by
  obtain ⟨e', ⟨pst⟩, a', ⟨rst⟩, c'⟩ := t'
  obtain ⟨_, hps, _, hrs, _⟩ := ht
  simp only [ptScope, rtScope] at hps hrs
  unfold cedarc_kernel.template.candidate_envs at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  have e0 := scope_slot_rel hps ho
  simp only [candidateEnvs]
  generalize scopeSlot pst = q at e0
  rcases o with _ | x <;> rcases q with _ | x' <;> simp only [ROpt] at e0 <;> dsimp only at h1 <;>
    obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h1 <;> have e1 := scope_slot_rel hrs ho1 <;>
    generalize scopeSlot rst = q2 at e1 <;>
    rcases o1 with _ | y <;> rcases q2 with _ | y' <;> simp only [ROpt] at e1 <;> dsimp only at h2
  · rw [push_eq_ok h2]; exact .cons RSlotEnv_empty .nil
  · exact slot_envs1_rel e1 hc h2
  · exact slot_envs1_rel e0 hc h2
  · exact slot_envs2_rel e0 e1 hc h2

/-! ### `hasValidLink` -/

/-- `(candidateEnvs …).any (linkValidWith info t · schema)`. -/
theorem any_link_valid_rel {i : cedarc_kernel.template.TemplateInfo} {i' : TemplateInfo}
    (hi : RTemplateInfo i i') {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {envs : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid))}
    {envs' : List SlotEnv} (he : List.Forall₂ RSlotEnv envs.val envs')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.template.any_link_valid i t envs s = ok r) :
    r = envs'.any (linkValidWith i' t' · s') := by
  have hl := he.length_eq
  apply any_of_idx
  exact any_loop envs'.length (fun j => ∃ hj : j < envs'.length, linkValidWith i' t' envs'[j] s' = true)
    (cedarc_kernel.template.any_link_valid_loop i t envs s) (by
      intro k r h
      rw [cedarc_kernel.template.any_link_valid_loop.eq_1] at h
      split at h
      · rename_i hk; rw [usize_lt_len] at hk
        obtain ⟨v, hv, h1⟩ := bind_eq_ok h
        obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
        obtain ⟨_, rfl⟩ := index_eq_ok hv
        have eb := link_valid_with_rel hi ht (forall₂_get he k.val hk (by omega)) hs hb
        refine Or.inl ⟨by omega, ?_⟩
        split at h2
        · rename_i hb1
          simp only [Result.ok.injEq] at h2; subst h2
          exact Or.inl ⟨⟨by omega, by rw [← eb]; exact hb1⟩, rfl⟩
        · rename_i hb1
          obtain ⟨k1, hk1, h3⟩ := bind_eq_ok h2
          exact Or.inr ⟨fun ⟨_, hh⟩ => hb1 (by rw [eb]; exact hh), k1, add1_eq_ok hk1, h3⟩
      · rename_i hk; rw [usize_lt_len] at hk
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h

/-- `has_valid_link_with` (`Template.lean:184`). -/
theorem has_valid_link_with_rel {i : cedarc_kernel.template.TemplateInfo} {i' : TemplateInfo}
    (hi : RTemplateInfo i i') {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.template.has_valid_link_with i t s = ok r) :
    r = hasValidLinkWith i' t' s' := by
  unfold cedarc_kernel.template.has_valid_link_with at h
  simp only [hasValidLinkWith, ← hi.1]
  split at h
  · rename_i h0
    rw [h0, Bool.true_and]
    obtain ⟨cs, hcs, h1⟩ := bind_eq_ok h
    obtain ⟨envs, henvs, h2⟩ := bind_eq_ok h1
    exact any_link_valid_rel hi ht (candidate_envs_rel ht (slot_candidates_rel hs hcs) henvs) hs h2
  · rename_i h0; simp only [Result.ok.injEq] at h; subst h; simp [h0]

/-- `has_valid_link` (`Template.lean:189`). -/
theorem has_valid_link_rel {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.template.has_valid_link t s = ok r) : r = hasValidLink t' s' := by
  unfold cedarc_kernel.template.has_valid_link at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  exact has_valid_link_with_rel (template_info_rel ht hs hi) ht hs h1

/-! ### The link types table -/

/-- `slot_ids` (`Template.lean:195`). -/
theorem slot_ids_rel {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t') {r}
    (h : cedarc_kernel.template.slot_ids t = ok r) : List.Forall₂ RStr r.val (slotIds t') := by
  obtain ⟨e', ⟨pst⟩, a', ⟨rst⟩, c'⟩ := t'
  obtain ⟨_, hps, _, hrs, _⟩ := ht
  simp only [ptScope, rtScope] at hps hrs
  unfold cedarc_kernel.template.slot_ids at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  obtain ⟨out, hout, h2⟩ := bind_eq_ok h1
  obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h2
  have e0 := scope_slot_rel hps ho
  have e1 := scope_slot_rel hrs ho1
  simp only [slotIds]
  generalize scopeSlot pst = q at e0
  generalize scopeSlot rst = q2 at e1
  have hv : (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)).val = [] := rfl
  rcases o with _ | x <;> rcases q with _ | x' <;> simp only [ROpt] at e0 <;>
    rcases o1 with _ | y <;> rcases q2 with _ | y' <;> simp only [ROpt] at e1 <;> dsimp only at hout h3
  · simp only [Result.ok.injEq] at hout h3; subst hout h3; simp [hv]
  · simp only [Result.ok.injEq] at hout; subst hout
    rw [push_eq_ok h3, hv]; exact .cons e1 .nil
  · simp only [Result.ok.injEq] at h3; subst h3
    rw [push_eq_ok hout, hv]; exact .cons e0 .nil
  · rw [push_eq_ok h3, push_eq_ok hout, hv]; exact .cons e0 (.cons e1 .nil)

theorem slot_types_loop_ok {senv : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid)}
    {σ : SlotEnv} (hσ : RSlotEnv senv σ) {ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {ids' : List SlotID} (hid : List.Forall₂ RStr ids.val ids') : ∀ out i r,
    cedarc_kernel.template.slot_types_loop senv ids out i = ok r →
      ROpt (fun (v : alloc.vec.Vec cedarc_kernel.types.Name) (l : List EntityType) =>
          ∃ ys, v.val = out.val ++ ys ∧ List.Forall₂ RName ys l) r
        ((ids'.drop i.val).mapM fun s => (σ.find? s).map (·.ty)) := by
  have hl := hid.length_eq
  intro out i r h
  induction hm : ids.val.length - i.val generalizing out i with
  | zero =>
    rw [cedarc_kernel.template.slot_types_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (show ids'.length ≤ i.val by omega)]
      exact ⟨[], by simp, .nil⟩
  | succ k ih =>
    rw [cedarc_kernel.template.slot_types_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hv
      have eo := slot_env_find_rel hσ (forall₂_get hid i.val hi (by omega)) ho
      rw [List.drop_eq_getElem_cons (show i.val < ids'.length by omega), List.mapM_cons]
      revert eo
      cases σ.find? ids'[i.val] <;> rcases o with _ | u <;> simp only [ROpt, false_imp_iff] <;> intro eo
      · simp only [Result.ok.injEq] at h2; subst h2; simp
      · rename_i u'
        obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        have ih' := ih out1 i1 h4 (by have := add1_eq_ok hi1; omega)
        rw [add1_eq_ok hi1] at ih'
        generalize (ids'.drop (i.val + 1)).mapM (fun s => (σ.find? s).map (·.ty)) = q at ih' ⊢
        rcases r with _ | w <;> rcases q with _ | l <;> simp only [ROpt] at ih'
        · simp
        · obtain ⟨ys, hw, hy⟩ := ih'
          show ∃ ys, w.val = out.val ++ ys ∧ List.Forall₂ RName ys (u'.ty :: l)
          refine ⟨u.ty :: ys, by rw [hw, push_eq_ok ho1]; simp, .cons eo.1 hy⟩
    · rename_i hi; rw [usize_lt_len] at hi; omega

/-- `slot_types` (`Template.lean:200`). -/
theorem slot_types_rel {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {senv : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid)} {σ : SlotEnv}
    (hσ : RSlotEnv senv σ) {r} (h : cedarc_kernel.template.slot_types t senv = ok r) :
    ROpt (fun (v : alloc.vec.Vec cedarc_kernel.types.Name) l => List.Forall₂ RName v.val l) r
      (slotTypes t' σ) := by
  unfold cedarc_kernel.template.slot_types at h
  obtain ⟨ids, hids, h1⟩ := bind_eq_ok h
  have := slot_types_loop_ok hσ (slot_ids_rel ht hids) _ 0#usize r h1
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at this
  unfold slotTypes
  generalize (slotIds t').mapM (fun s => (σ.find? s).map (·.ty)) = q at this ⊢
  rcases r with _ | w <;> rcases q with _ | l <;> simp only [ROpt] at this ⊢
  obtain ⟨ys, hw, hy⟩ := this
  simp only [alloc.vec.Vec.new] at hw
  rw [hw]; exact hy

/-- `valid_uids`: `cs.filter (slotUIDValid · schema)`. -/
theorem valid_uids_rel {cs : alloc.vec.Vec cedarc_kernel.types.Uid} {cs' : List EntityUID}
    (hc : List.Forall₂ RUid cs.val cs') {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {r} (h : cedarc_kernel.template.valid_uids cs s = ok r) :
    List.Forall₂ RUid r.val (cs'.filter (slotUIDValid · s')) := by
  have hl := hc.length_eq
  let q : EntityUID → Bool := (slotUIDValid · s')
  obtain ⟨ys, hr, hf⟩ := filter_loop cs'.length (idxKeep cs' q) (fun j y => ∃ x, cs'[j]? = some x ∧ RUid y x)
    (cedarc_kernel.template.valid_uids_loop cs s) (by
      intro out i r h
      rw [cedarc_kernel.template.valid_uids_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨u, hu, h1⟩ := bind_eq_ok h
        obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        obtain ⟨_, rfl⟩ := index_eq_ok hu
        have eu := forall₂_get hc i.val hi (by omega)
        have eb := slot_uid_valid_rel hs eu hb
        have hk : idxKeep cs' q i.val = b := by
          simp [idxKeep, q, List.getElem?_eq_getElem (show i.val < cs'.length by omega), eb]
        refine Or.inl ⟨by omega, ?_⟩
        split at ho
        · rename_i hb1
          obtain ⟨u1, hu1, h5⟩ := bind_eq_ok ho
          rw [clone_uid_ok _ _ hu1] at h5
          exact Or.inl ⟨by rw [hk, hb1], _, out1, i1,
            ⟨_, List.getElem?_eq_getElem (show i.val < cs'.length by omega), eu⟩,
            push_eq_ok h5, add1_eq_ok hi1, h4⟩
        · rename_i hb1
          simp only [Result.ok.injEq] at ho; subst ho
          exact Or.inr ⟨by rw [hk]; simpa using hb1, i1, add1_eq_ok hi1, h4⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  simp only [alloc.vec.Vec.new] at hr
  rw [hr]
  exact forall₂_filter_idx cs' q hf

/-- `any_same_ty`: `bs.any fun b => a.ty == b.ty`. -/
theorem any_same_ty_rel {bs : alloc.vec.Vec cedarc_kernel.types.Uid} {bs' : List EntityUID}
    (hb : List.Forall₂ RUid bs.val bs') {a : cedarc_kernel.types.Uid} {a' : EntityUID} (ha : RUid a a')
    {r} (h : cedarc_kernel.template.any_same_ty bs a = ok r) : r = bs'.any fun b => a'.ty == b.ty := by
  have hl := hb.length_eq
  apply any_of_idx
  exact any_loop bs'.length (fun j => ∃ hj : j < bs'.length, (a'.ty == bs'[j].ty) = true)
    (cedarc_kernel.template.any_same_ty_loop bs a) (by
      intro k r h
      rw [cedarc_kernel.template.any_same_ty_loop.eq_1] at h
      split at h
      · rename_i hk; rw [usize_lt_len] at hk
        obtain ⟨u, hu, h1⟩ := bind_eq_ok h
        obtain ⟨b, hb1, h2⟩ := bind_eq_ok h1
        obtain ⟨_, rfl⟩ := index_eq_ok hu
        have eb := name_eq_rel ha.1 (forall₂_get hb k.val hk (by omega)).1 hb1
        refine Or.inl ⟨by omega, ?_⟩
        split at h2
        · rename_i hb2
          simp only [Result.ok.injEq] at h2; subst h2
          refine Or.inl ⟨⟨by omega, ?_⟩, rfl⟩
          rw [eb] at hb2; simpa using hb2
        · rename_i hb2
          obtain ⟨k1, hk1, h3⟩ := bind_eq_ok h2
          refine Or.inr ⟨fun ⟨_, hh⟩ => hb2 ?_, k1, add1_eq_ok hk1, h3⟩
          rw [eb]; simpa using hh
      · rename_i hk; rw [usize_lt_len] at hk
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h

theorem erase_dups_ty_loop_ok {xs : alloc.vec.Vec cedarc_kernel.types.Uid} {xs' : List EntityUID}
    (hx : List.Forall₂ RUid xs.val xs') : ∀ out i (bs : List EntityUID) r,
    List.Forall₂ RUid out.val bs.reverse →
    cedarc_kernel.template.erase_dups_ty_loop xs out i = ok r →
      List.Forall₂ RUid r.val
        (List.eraseDupsBy.loop (fun a b => a.ty == b.ty) (xs'.drop i.val) bs) := by
  have hl := hx.length_eq
  intro out i bs r hb h
  induction hm : xs.val.length - i.val generalizing out i bs with
  | zero =>
    rw [cedarc_kernel.template.erase_dups_ty_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (show xs'.length ≤ i.val by omega), List.eraseDupsBy.loop]
      exact hb
  | succ k ih =>
    rw [cedarc_kernel.template.erase_dups_ty_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨u, hu, h1⟩ := bind_eq_ok h
      obtain ⟨b, hb1, h2⟩ := bind_eq_ok h1
      obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
      obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
      obtain ⟨_, rfl⟩ := index_eq_ok hu
      have eu := forall₂_get hx i.val hi (by omega)
      have eb := any_same_ty_rel hb eu hb1
      rw [List.any_reverse] at eb
      rw [List.drop_eq_getElem_cons (show i.val < xs'.length by omega), List.eraseDupsBy.loop, ← eb]
      have hi1' := add1_eq_ok hi1
      split at ho
      · rename_i hb2
        simp only [Result.ok.injEq] at ho; subst ho
        rw [hb2]; dsimp only
        have := ih out i1 bs hb h4 (by omega)
        rwa [hi1'] at this
      · rename_i hb2
        obtain ⟨u1, hu1, h5⟩ := bind_eq_ok ho
        rw [clone_uid_ok _ _ hu1] at h5
        simp only [Bool.not_eq_true] at hb2
        rw [hb2]; dsimp only
        have hb' : List.Forall₂ RUid out1.val (xs'[i.val] :: bs).reverse := by
          rw [push_eq_ok h5, List.reverse_cons]
          exact List.rel_append hb (.cons eu .nil)
        have := ih out1 i1 (xs'[i.val] :: bs) hb' h4 (by omega)
        rwa [hi1'] at this
    · rename_i hi; rw [usize_lt_len] at hi; omega

/-- `erase_dups_ty`: `xs.eraseDupsBy fun a b => a.ty == b.ty`. -/
theorem erase_dups_ty_rel {xs : alloc.vec.Vec cedarc_kernel.types.Uid} {xs' : List EntityUID}
    (hx : List.Forall₂ RUid xs.val xs') {r} (h : cedarc_kernel.template.erase_dups_ty xs = ok r) :
    List.Forall₂ RUid r.val (xs'.eraseDupsBy fun a b => a.ty == b.ty) := by
  have := erase_dups_ty_loop_ok hx _ 0#usize [] r (by simp [alloc.vec.Vec.new]) h
  simpa [List.eraseDupsBy] using this

/-- `type_candidates` (`Template.lean:205`). -/
theorem type_candidates_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.template.type_candidates s = ok r) :
    List.Forall₂ RUid r.val (typeCandidates s') := by
  unfold cedarc_kernel.template.type_candidates at h
  obtain ⟨cs, hcs, h1⟩ := bind_eq_ok h
  obtain ⟨vs, hvs, h2⟩ := bind_eq_ok h1
  exact erase_dups_ty_rel (valid_uids_rel (slot_candidates_rel hs hcs) hs hvs) h2

/-- A filter-map loop's elements, against `l.filterMap f`. -/
theorem forall₂_filterMap_idx {β γ δ : Type} {R : β → δ → Prop} (l : List γ) (f : γ → Option δ) :
    ∀ i {ys : List β},
      List.Forall₂ (fun j y => ∃ x, l[j]? = some x ∧ ∃ z, f x = some z ∧ R y z)
        ((List.range' i (l.length - i)).filter (idxKeep l fun x => (f x).isSome)) ys →
      List.Forall₂ R ys ((l.drop i).filterMap f) := by
  intro i ys h
  induction hm : l.length - i generalizing i ys with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega)]
    rw [show l.length - i = 0 from hm] at h
    cases h; exact .nil
  | succ m ih =>
    have e : l.length - i = (l.length - (i + 1)) + 1 := by omega
    rw [e, List.range'_succ, List.filter_cons] at h
    rw [List.drop_eq_getElem_cons (by omega), List.filterMap_cons]
    have hk : idxKeep l (fun x => (f x).isSome) i = (f l[i]).isSome := by
      simp [idxKeep, List.getElem?_eq_getElem (show i < l.length by omega)]
    rw [hk] at h
    have hm' : l.length - (i + 1) = m := by omega
    cases hf : f l[i] with
    | none => rw [hf] at h; simpa using ih (i + 1) h hm'
    | some z =>
      rw [hf] at h
      simp only [Option.isSome_some, ite_true] at h
      cases h with
      | cons hq hr =>
        obtain ⟨x, hx, z', hz', hr'⟩ := hq
        rw [List.getElem?_eq_getElem (show i < l.length by omega), Option.some.injEq] at hx
        subst hx
        rw [hf, Option.some.injEq] at hz'; subst hz'
        exact .cons hr' (ih (i + 1) hr hm')

/-- `link_types_with` (`Template.lean:210`). -/
theorem link_types_with_rel {i : cedarc_kernel.template.TemplateInfo} {i' : TemplateInfo}
    (hi : RTemplateInfo i i') {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.template.link_types_with i t s = ok r) :
    List.Forall₂ (fun (v : alloc.vec.Vec cedarc_kernel.types.Name) l => List.Forall₂ RName v.val l) r.val
      (linkTypesWith i' t' s') := by
  unfold cedarc_kernel.template.link_types_with at h
  obtain ⟨cs, hcs, h1⟩ := bind_eq_ok h
  obtain ⟨envs, henvs, h2⟩ := bind_eq_ok h1
  have he := candidate_envs_rel ht (type_candidates_rel hs hcs) henvs
  have hl := he.length_eq
  unfold linkTypesWith
  generalize candidateEnvs t' (typeCandidates s') = l at he hl ⊢
  let f : SlotEnv → Option (List EntityType) := fun σ =>
    if linkValidWith i' t' σ s' then slotTypes t' σ else none
  obtain ⟨ys, hr, hf⟩ := filter_loop l.length (idxKeep l fun x => (f x).isSome)
    (fun j y => ∃ x, l[j]? = some x ∧ ∃ z, f x = some z ∧ List.Forall₂ RName y.val z)
    (cedarc_kernel.template.link_types_with_loop i t s envs) (by
      intro out k r h
      rw [cedarc_kernel.template.link_types_with_loop.eq_1] at h
      split at h
      · rename_i hk; rw [usize_lt_len] at hk
        have hkl : k.val < l.length := by omega
        obtain ⟨v, hv, h3⟩ := bind_eq_ok h
        obtain ⟨b, hb, h4⟩ := bind_eq_ok h3
        obtain ⟨out1, ho, h5⟩ := bind_eq_ok h4
        obtain ⟨k1, hk1, h6⟩ := bind_eq_ok h5
        obtain ⟨_, rfl⟩ := index_eq_ok hv
        have eσ := forall₂_get he k.val hk (by omega)
        have eb := link_valid_with_rel hi ht eσ hs hb
        have hlk : l[k.val]? = some l[k.val] := List.getElem?_eq_getElem hkl
        have hkeep : idxKeep l (fun x => (f x).isSome) k.val = (f l[k.val]).isSome := by
          simp [idxKeep, hlk]
        refine Or.inl ⟨hkl, ?_⟩
        split at ho
        · rename_i hb1
          obtain ⟨o, hoo, h7⟩ := bind_eq_ok ho
          have eo := slot_types_rel ht eσ hoo
          have hfk : f l[k.val] = slotTypes t' l[k.val] := by
            simp only [f, ← eb, hb1, ↓reduceIte]
          rw [hfk] at hkeep
          revert eo
          generalize slotTypes t' l[k.val] = q at hfk hkeep
          rcases o with _ | w <;> rcases q with _ | z <;> simp only [ROpt, false_imp_iff] <;> intro eo
          · simp only [Result.ok.injEq] at h7; subst h7
            exact Or.inr ⟨by rw [hkeep]; rfl, k1, add1_eq_ok hk1, h6⟩
          · exact Or.inl ⟨by rw [hkeep]; rfl, w, out1, k1, ⟨_, hlk, z, hfk, eo⟩, push_eq_ok h7,
              add1_eq_ok hk1, h6⟩
        · rename_i hb1
          simp only [Result.ok.injEq] at ho; subst ho
          have hfk : f l[k.val] = none := by
            simp only [f, ← eb]; simp [hb1]
          exact Or.inr ⟨by rw [hkeep, hfk]; rfl, k1, add1_eq_ok hk1, h6⟩
      · rename_i hk; rw [usize_lt_len] at hk
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h2
  simp only [alloc.vec.Vec.new] at hr
  rw [hr]
  have := forall₂_filterMap_idx l f 0 hf
  rw [List.drop_zero] at this
  exact this

/-- `link_types` (`Template.lean:218`). -/
theorem link_types_rel {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.template.link_types t s = ok r) :
    List.Forall₂ (fun (v : alloc.vec.Vec cedarc_kernel.types.Name) l => List.Forall₂ RName v.val l) r.val
      (linkTypes t' s') := by
  unfold cedarc_kernel.template.link_types at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  exact link_types_with_rel (template_info_rel ht hs hi) ht hs h1

theorem names_eq_rel {a b : alloc.vec.Vec cedarc_kernel.types.Name} {l m : List EntityType}
    (ha : List.Forall₂ RName a.val l) (hb : List.Forall₂ RName b.val m) {r : Bool}
    (h : cedarc_kernel.eq.names_eq a b = ok r) : r = decide (l = m) := by
  unfold cedarc_kernel.eq.names_eq at h
  refine vec_eq_rel ha hb cedarc_kernel.eq.name_eq (fun j hj hj' c hc => ?_)
    (cedarc_kernel.eq.names_eq_loop a b) (fun i => by rw [cedarc_kernel.eq.names_eq_loop.eq_1]) h
  have hj1 : j < l.length := ha.length_eq ▸ hj
  have hj2 : j < m.length := hb.length_eq ▸ hj'
  rw [name_eq_rel (forall₂_get ha j hj hj1) (forall₂_get hb j hj' hj2) hc, getElem?_eq_iff hj1 hj2]
  simp

/-- `names_list_contains`: `tys.contains ts`. -/
theorem names_list_contains_rel {tys : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Name)}
    {tys' : List (List EntityType)}
    (htys : List.Forall₂ (fun (v : alloc.vec.Vec cedarc_kernel.types.Name) l => List.Forall₂ RName v.val l)
      tys.val tys')
    {ts : alloc.vec.Vec cedarc_kernel.types.Name} {ts' : List EntityType} (hts : List.Forall₂ RName ts.val ts')
    {r} (h : cedarc_kernel.template.names_list_contains tys ts = ok r) : r = tys'.contains ts' := by
  have hl := htys.length_eq
  have := any_loop tys'.length (fun j => ∃ hj : j < tys'.length, tys'[j] = ts')
    (cedarc_kernel.template.names_list_contains_loop tys ts) (by
      intro k r h
      rw [cedarc_kernel.template.names_list_contains_loop.eq_1] at h
      split at h
      · rename_i hk; rw [usize_lt_len] at hk
        obtain ⟨v, hv, h1⟩ := bind_eq_ok h
        obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
        obtain ⟨_, rfl⟩ := index_eq_ok hv
        have eb := names_eq_rel (forall₂_get htys k.val hk (by omega)) hts hb
        refine Or.inl ⟨by omega, ?_⟩
        split at h2
        · rename_i hb1
          simp only [Result.ok.injEq] at h2; subst h2
          rw [eb] at hb1
          exact Or.inl ⟨⟨by omega, by simpa using hb1⟩, rfl⟩
        · rename_i hb1
          obtain ⟨k1, hk1, h3⟩ := bind_eq_ok h2
          refine Or.inr ⟨fun ⟨_, hh⟩ => hb1 (by rw [eb]; simpa using hh), k1, add1_eq_ok hk1, h3⟩
      · rename_i hk; rw [usize_lt_len] at hk
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
  have e : tys'.contains ts' = true ↔ ∃ j, (0#usize : Usize).val ≤ j ∧ j < tys'.length ∧
      ∃ hj : j < tys'.length, tys'[j] = ts' := by
    rw [List.contains_iff_mem, List.mem_iff_getElem]
    constructor
    · rintro ⟨j, hj, e⟩; exact ⟨j, Nat.zero_le _, hj, hj, e⟩
    · rintro ⟨j, _, hj, _, e⟩; exact ⟨j, hj, e⟩
  exact Bool.eq_iff_iff.mpr (this.trans e.symm)

/-- `link_type_check` (`Template.lean:223`). -/
theorem link_type_check_rel {tys : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Name)}
    {tys' : List (List EntityType)}
    (htys : List.Forall₂ (fun (v : alloc.vec.Vec cedarc_kernel.types.Name) l => List.Forall₂ RName v.val l)
      tys.val tys')
    {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {senv : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid)} {σ : SlotEnv}
    (hσ : RSlotEnv senv σ) {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.template.link_type_check tys t senv s = ok r) :
    r = linkTypeCheck tys' t' σ s' := by
  unfold cedarc_kernel.template.link_type_check at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [slots_valid_rel ht hσ hs hb] at h1
  simp only [linkTypeCheck]
  split at h1
  · rename_i hb1
    rw [hb1, Bool.true_and]
    obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
    have eo := slot_types_rel ht hσ ho
    revert eo
    generalize slotTypes t' σ = q
    rcases o with _ | w <;> rcases q with _ | z <;> simp only [ROpt, false_imp_iff] <;> intro eo
    · simp only [Result.ok.injEq] at h2; exact h2.symm
    · exact names_list_contains_rel htys eo h2
  · rename_i hb1
    simp only [Result.ok.injEq] at h1; subst h1
    simp only [Bool.not_eq_true] at hb1; simp [hb1]

end KernelProofs
