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

import KernelProofs.Pipeline
import CedarcSpec.Exec.TInput
import CedarcSpec.Thm.Template.LinkScopes

/-!
# Links and the input with templates

Refinement of `kernel/src/tinput.rs` against `Cedar/Spec/Template.lean:83-120`
(`EntityUIDOrSlot.link?`, `ScopeTemplate.link?`, `Template.link?`, with `Map.find?` for
`slot_env_find`) and `CedarcSpec/Exec/TInput.lean:59-79` (`linkWith`, `TInput.linked`,
`TInput.ofLists`). A kernel `LinkErr` relates to any `.error` (`RExc`); the glue formats the
message.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc

namespace KernelProofs

/-! ### First match -/

/-- A loop that stops at the first index of `l` whose key is `k`: `S` holds of the
    `find?` of the rest of `l` and the result. -/
theorem first_loop {α β ρ : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (k : α)
    (S : Option (α × β) → ρ → Prop) (L : Usize → Aeneas.Std.Result ρ)
    (step : ∀ i r, L i = ok r →
      (∃ h : i.val < l.length, (l[i.val].1 = k ∧ S (some l[i.val]) r) ∨
        (l[i.val].1 ≠ k ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ L i1 = ok r)) ∨
      (l.length ≤ i.val ∧ S none r)) :
    ∀ i r, L i = ok r → S ((l.drop i.val).find? (fun p => p.1 == k)) r := by
  intro i r h
  induction hm : l.length - i.val generalizing i with
  | zero =>
    rcases step i r h with ⟨hi, _⟩ | ⟨hi, hs⟩
    · omega
    · rw [List.drop_eq_nil_of_le hi]; exact hs
  | succ m ih =>
    rcases step i r h with ⟨hi, ⟨hk, hs⟩ | ⟨hk, i1, hi1, h1⟩⟩ | ⟨hi, _⟩
    · rw [List.drop_eq_getElem_cons hi, List.find?_cons]; simp [hk, hs]
    · rw [List.drop_eq_getElem_cons hi, List.find?_cons]
      have hb : (l[i.val].1 == k) = false := by simpa using hk
      simp only [hb]
      have := ih i1 h1 (by omega)
      rwa [hi1] at this
    · omega

/-! ### `Map.find?` and `link?` -/

/-- `slot_env_find` is `Map.find?` (`Cedar/Data/Map.lean:62`). -/
theorem slot_env_find_rel {env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid)}
    {σ : SlotEnv} (he : RSlotEnv env σ) {s : alloc.vec.Vec Std.U8} {s' : SlotID} (hs : RStr s s')
    {r} (h : cedarc_kernel.tinput.slot_env_find env s = ok r) : ROpt RUid r (σ.find? s') := by
  have hl := he.length_eq
  have := first_loop σ.toList s' (fun o r => ROpt RUid r (o.map Prod.snd))
    (cedarc_kernel.tinput.slot_env_find_loop env s) (by
      intro i r h
      rw [cedarc_kernel.tinput.slot_env_find_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨⟨v, u⟩, hvu, h1⟩ := bind_eq_ok h
        obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
        obtain ⟨_, hx⟩ := index_eq_ok hvu
        have hil : i.val < σ.toList.length := by omega
        have ec := forall₂_get he i.val hi hil
        rw [← hx] at ec
        have e := bytes_eq_rel ec.1 hs hb
        refine Or.inl ⟨hil, ?_⟩
        split at h2
        · obtain ⟨u1, hu1, h3⟩ := bind_eq_ok h2
          simp only [Result.ok.injEq] at h3; subst h3
          rw [clone_uid_ok _ _ hu1]
          exact Or.inl ⟨by simpa [e] using ‹b = true›, ec.2⟩
        · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
          exact Or.inr ⟨by simpa [e] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h; subst h
        exact Or.inr ⟨by omega, trivial⟩) 0#usize r h
  rw [map_find?_eq]
  simpa using this

/-! ### `link?`

`ScopeTemplate.link?` and `EntityUIDOrSlot.link?` are not public in `Cedar/Spec/Template.lean`,
and this file cannot name them. The scopes are related through `scopeLink`, the same function
on `Option`, and `ScopeLink` (`CedarcSpec/Thm/Template/LinkScopes.lean`), which
`link_scopes` gives for `Template.link?`. -/

/-- A kernel result against an `Option`: `Ok a` to `some b` with `R a b`, `Err _` to
    `none`. -/
def ROk {α β ε : Type} (R : α → β → Prop) : core.result.Result α ε → Option β → Prop
  | .Ok a, some b => R a b
  | .Err _, none => True
  | _, _ => False

/-- `EntityUIDOrSlot.link?` as an `Option`. -/
def uidLink (σ : SlotEnv) : EntityUIDOrSlot → Option EntityUID
  | .entityUID u => some u
  | .slot x => σ.find? x

/-- `ScopeTemplate.link?` as an `Option`. -/
def scopeLink (σ : SlotEnv) : ScopeTemplate → Option Scope
  | .any => some .any
  | .eq e => (uidLink σ e).map .eq
  | .mem e => (uidLink σ e).map .mem
  | .is ety => some (.is ety)
  | .isMem ety e => (uidLink σ e).map (.isMem ety)

theorem scopeLink_of_ScopeLink {σ : SlotEnv} {st : ScopeTemplate} {s : Scope}
    (h : Cedarc.Proof.ScopeLink σ st s) : scopeLink σ st = some s := by
  cases h <;> simp_all [scopeLink, uidLink]

theorem scopeLink_bound {σ : SlotEnv} {st : ScopeTemplate} {s : Scope} (h : scopeLink σ st = some s) :
    ∀ x, scopeSlot st = some x → (σ.find? x).isSome := by
  intro x hx
  rcases st with _ | (_ | y) | (_ | y) | _ | ⟨_, _ | y⟩ <;> simp only [scopeSlot, reduceCtorEq] at hx <;>
    simp only [Option.some.injEq] at hx <;> subst hx <;>
    simp only [scopeLink, uidLink, Option.map_eq_some_iff] at h <;>
    obtain ⟨u, hu, _⟩ := h <;> simp [hu]

theorem scopeLink_unbound {σ : SlotEnv} {st : ScopeTemplate} (h : scopeLink σ st = none) :
    ∃ x, scopeSlot st = some x ∧ σ.find? x = none := by
  rcases st with _ | (_ | y) | (_ | y) | _ | ⟨_, _ | y⟩ <;>
    simp only [scopeLink, uidLink, Option.map_eq_none_iff, reduceCtorEq] at h <;>
    exact ⟨_, rfl, h⟩

theorem uid_or_slot_link_rel {env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid)}
    {σ : SlotEnv} (he : RSlotEnv env σ) {e : cedarc_kernel.tinput.UidOrSlot} {e' : EntityUIDOrSlot}
    (hr : RUidOrSlot e e') {r} (h : cedarc_kernel.tinput.uid_or_slot_link env e = ok r) :
    ROk RUid r (uidLink σ e') := by
  unfold cedarc_kernel.tinput.uid_or_slot_link at h
  cases e <;> cases e' <;> simp only [RUidOrSlot] at hr
  · obtain ⟨u1, hu1, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    rw [clone_uid_ok _ _ hu1]; exact hr
  · obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    have hf := slot_env_find_rel he hr ho
    simp only [uidLink]
    revert hf
    cases σ.find? _ <;> rcases o with _ | u <;> simp only [ROpt, false_imp_iff] <;>
      intro hf <;> simp only at h1
    · obtain ⟨v, _, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2; trivial
    · simp only [Result.ok.injEq] at h1; subst h1; exact hf

theorem scope_template_link_rel {env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid)}
    {σ : SlotEnv} (he : RSlotEnv env σ) {s : cedarc_kernel.tinput.ScopeTemplate} {s' : ScopeTemplate}
    (hs : RScopeTemplate s s') {r} (h : cedarc_kernel.tinput.scope_template_link env s = ok r) :
    ROk RScope r (scopeLink σ s') := by
  unfold cedarc_kernel.tinput.scope_template_link at h
  cases s <;> cases s' <;> simp only [RScopeTemplate] at hs
  · simp only [Result.ok.injEq] at h; subst h; trivial
  · obtain ⟨r0, hr0, h1⟩ := bind_eq_ok h
    have e0 := uid_or_slot_link_rel he hs hr0
    simp only [scopeLink]
    revert e0; cases uidLink σ _ <;> rcases r0 with u | x <;> simp only [ROk, false_imp_iff] <;>
      intro e0 <;> simp only [Result.ok.injEq] at h1 <;> subst h1 <;> simpa [ROk, RScope] using e0
  · obtain ⟨r0, hr0, h1⟩ := bind_eq_ok h
    have e0 := uid_or_slot_link_rel he hs hr0
    simp only [scopeLink]
    revert e0; cases uidLink σ _ <;> rcases r0 with u | x <;> simp only [ROk, false_imp_iff] <;>
      intro e0 <;> simp only [Result.ok.injEq] at h1 <;> subst h1 <;> simpa [ROk, RScope] using e0
  · obtain ⟨n1, hn1, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    rw [clone_name_ok _ _ hn1]; exact hs
  · obtain ⟨r0, hr0, h1⟩ := bind_eq_ok h
    have e0 := uid_or_slot_link_rel he hs.2 hr0
    simp only [scopeLink]
    revert e0; cases uidLink σ _ <;> rcases r0 with u | x <;> simp only [ROk, false_imp_iff] <;>
      intro e0
    · simp only [Result.ok.injEq] at h1; subst h1; trivial
    · obtain ⟨n1, hn1, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_name_ok _ _ hn1]; exact ⟨hs.1, e0⟩

theorem link_ok_of_scopeLink {t : Template} {id : PolicyID} {σ : SlotEnv} {ps rs : ScopeTemplate}
    (htp : t.principalScope = .principalScope ps) (htr : t.resourceScope = .resourceScope rs)
    {ps1 rs1 : Scope} (hp : scopeLink σ ps = some ps1) (hr : scopeLink σ rs = some rs1) :
    ∃ p, t.link? id σ = .ok p ∧ p.id = id ∧ p.effect = t.effect ∧
      p.principalScope = .principalScope ps1 ∧ p.actionScope = t.actionScope ∧
      p.resourceScope = .resourceScope rs1 ∧ p.condition = t.condition := by
  obtain ⟨p, hl⟩ := Cedarc.Proof.link_ok_of_bound id htp htr (scopeLink_bound hp) (scopeLink_bound hr)
  obtain ⟨ps0, rs0, ps', rs', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := Cedarc.Proof.link_scopes hl
  rw [htp] at h1; rw [htr] at h2
  simp only [PrincipalScopeTemplate.principalScope.injEq, ResourceScopeTemplate.resourceScope.injEq] at h1 h2
  subst h1 h2
  rw [scopeLink_of_ScopeLink h8] at hp; rw [scopeLink_of_ScopeLink h9] at hr
  simp only [Option.some.injEq] at hp hr; subst hp hr
  exact ⟨p, hl, h7, Cedarc.Proof.link_effect hl, h3, h5, h4, h6⟩

theorem link_err_of_scopeLink {t : Template} {id : PolicyID} {σ : SlotEnv} {ps rs : ScopeTemplate}
    (htp : t.principalScope = .principalScope ps) (htr : t.resourceScope = .resourceScope rs)
    (hn : scopeLink σ ps = none ∨ scopeLink σ rs = none) : ∃ e, t.link? id σ = .error e := by
  cases hl : t.link? id σ with
  | error e => exact ⟨e, rfl⟩
  | ok p =>
    obtain ⟨ps0, rs0, ps', rs', h1, h2, _, _, _, _, _, h8, h9⟩ := Cedarc.Proof.link_scopes hl
    rw [htp] at h1; rw [htr] at h2
    simp only [PrincipalScopeTemplate.principalScope.injEq, ResourceScopeTemplate.resourceScope.injEq] at h1 h2
    subst h1 h2
    rw [scopeLink_of_ScopeLink h8, scopeLink_of_ScopeLink h9] at hn
    simp at hn

/-- `template_link` refines `Template.link?` (`Cedar/Spec/Template.lean:110`). -/
theorem template_link_rel {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {id : alloc.vec.Vec Std.U8} {id' : PolicyID} (hid : RStr id id')
    {env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid)} {σ : SlotEnv}
    (he : RSlotEnv env σ) {r} (h : cedarc_kernel.tinput.template_link t id env = ok r) :
    RExc RPolicy r (t'.link? id' σ) := by
  obtain ⟨hef, hps, has, hrs, hcs⟩ := ht
  have htp : t'.principalScope = .principalScope (ptScope t'.principalScope) := by
    cases t'.principalScope; rfl
  have htr : t'.resourceScope = .resourceScope (rtScope t'.resourceScope) := by
    cases t'.resourceScope; rfl
  unfold cedarc_kernel.tinput.template_link at h
  obtain ⟨r0, hr0, h1⟩ := bind_eq_ok h
  have e0 := scope_template_link_rel he hps hr0
  rcases r0 with ps0 | x
  · obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
    have e1 := scope_template_link_rel he hrs hr1
    rcases r1 with rs0 | y
    · cases hp : scopeLink σ (ptScope t'.principalScope) with
      | none => rw [hp] at e0; simp [ROk] at e0
      | some ps1 =>
      cases hr : scopeLink σ (rtScope t'.resourceScope) with
      | none => rw [hr] at e1; simp [ROk] at e1
      | some rs1 =>
      rw [hp] at e0; rw [hr] at e1
      obtain ⟨p, hl, q1, q2, q3, q4, q5, q6⟩ := link_ok_of_scopeLink (id := id') htp htr hp hr
      rw [hl]
      obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
      obtain ⟨ef, hef1, h4⟩ := bind_eq_ok h3
      obtain ⟨as1, has1, h5⟩ := bind_eq_ok h4
      obtain ⟨cs, hcs1, h6⟩ := bind_eq_ok h5
      simp only [Result.ok.injEq] at h6; subst h6
      rw [clone_bytes_ok _ _ hv, clone_effect_ok _ _ hef1, clone_action_scope_ok _ _ has1,
        clone_conditions_ok _ hcs1]
      refine ⟨by rw [q1]; exact hid, by rw [q2]; exact hef, by rw [q3]; exact e0, by rw [q4]; exact has,
        by rw [q5]; exact e1, by rw [q6]; exact hcs⟩
    · simp only [Result.ok.injEq] at h2; subst h2
      cases hr : scopeLink σ (rtScope t'.resourceScope) with
      | some _ => rw [hr] at e1; simp [ROk] at e1
      | none =>
        obtain ⟨e, he'⟩ := link_err_of_scopeLink (id := id') htp htr (Or.inr hr)
        rw [he']; trivial
  · simp only [Result.ok.injEq] at h1; subst h1
    cases hp : scopeLink σ (ptScope t'.principalScope) with
    | some _ => rw [hp] at e0; simp [ROk] at e0
    | none =>
      obtain ⟨e, he'⟩ := link_err_of_scopeLink (id := id') htp htr (Or.inl hp)
      rw [he']; trivial

/-! ### `linkWith` and `TInput.linked` -/

/-- `link_with` refines `linkWith` (`TInput.lean:59`). -/
theorem link_with_rel {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {l : cedarc_kernel.tinput.TemplateLinkedPolicy} {l' : TemplateLinkedPolicy} (hl : RLink l l') {r}
    (h : cedarc_kernel.tinput.link_with ts l = ok r) : RExc RPolicy r (linkWith ts' l') := by
  have hlen := hts.length_eq
  have := first_loop ts' l'.templateId
    (fun o r => (o = none ∧ ∃ x, r = .Err x) ∨
      (∃ q, o = some q ∧ RExc RPolicy r (q.2.link? l'.id l'.slotEnv)))
    (cedarc_kernel.tinput.link_with_loop ts l) (by
      intro i r h
      rw [cedarc_kernel.tinput.link_with_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨⟨v, t⟩, hvt, h1⟩ := bind_eq_ok h
        obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
        obtain ⟨_, hx⟩ := index_eq_ok hvt
        have hil : i.val < ts'.length := by omega
        have ec := forall₂_get hts i.val hi hil
        rw [← hx] at ec
        have e := bytes_eq_rel ec.1 hl.2.1 hb
        refine Or.inl ⟨hil, ?_⟩
        split at h2
        · exact Or.inl ⟨by simpa [e] using ‹b = true›,
            Or.inr ⟨_, rfl, template_link_rel ec.2 hl.1 hl.2.2 h2⟩⟩
        · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
          exact Or.inr ⟨by simpa [e] using ‹¬ b = true›, i1, add1_eq_ok hi1, h3⟩
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨v, _, h1⟩ := bind_eq_ok h
        simp only [Result.ok.injEq] at h1; subst h1
        exact Or.inr ⟨by omega, Or.inl ⟨rfl, _, rfl⟩⟩) 0#usize r h
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at this
  unfold linkWith
  rcases this with ⟨ho, x, rfl⟩ | ⟨⟨id, t⟩, ho, hq⟩
  · rw [ho]; trivial
  · rw [ho]; exact hq

/-- `link_all` refines `ls.mapM (linkWith ts)`. -/
theorem link_all_rel {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {ls : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy} {ls' : TemplateLinkedPolicies}
    (hls : List.Forall₂ RLink ls.val ls') {r} (h : cedarc_kernel.tinput.link_all ts ls = ok r) :
    RExc (fun v ys => List.Forall₂ RPolicy v.val ys) r (ls'.mapM (linkWith ts')) := by
  have hlen := hls.length_eq
  have := mapM_loop RPolicy ls' (linkWith ts') (cedarc_kernel.tinput.link_all_loop ts ls) (by
    intro out i r h
    rw [cedarc_kernel.tinput.link_all_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hx
      have hil : i.val < ls'.length := by omega
      refine Or.inl ⟨hil, r0, link_with_rel hts (forall₂_get hls i.val hi hil) hr0, ?_⟩
      rcases r0 with p | x
      · obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        exact Or.inr ⟨p, rfl, out1, i1, push_eq_ok ho, add1_eq_ok hi1, h4⟩
      · simp only [Result.ok.injEq] at h2; exact Or.inl ⟨x, rfl, h2.symm⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at this
  revert this
  cases r <;> cases ls'.mapM (linkWith ts') <;> simp [RExc, alloc.vec.Vec.new]

/-- `tinput_linked` refines `TInput.linked` (`TInput.lean:66`). -/
theorem tinput_linked_rel {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput} (hi : RTInput inp inp')
    {r} (h : cedarc_kernel.tinput.tinput_linked inp = ok r) :
    RExc (fun v ys => List.Forall₂ RPolicy v.val ys) r inp'.linked :=
  link_all_rel hi.2.1 hi.2.2 h

/-! ### Clones -/

theorem clone_slot_env_ok (env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid)) {r}
    (h : cedarc_kernel.tinput.clone_slot_env env = ok r) : r = env := by
  have := map_loop env.val.length (fun j y => ∃ h : j < env.val.length, y = env.val[j])
    (cedarc_kernel.tinput.clone_slot_env_loop env) (by
      intro out i r h
      rw [cedarc_kernel.tinput.clone_slot_env_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨⟨v, u⟩, hx, h1⟩ := bind_eq_ok h
        obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
        obtain ⟨u1, hu1, h3⟩ := bind_eq_ok h2
        obtain ⟨out1, ho, h4⟩ := bind_eq_ok h3
        obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
        obtain ⟨_, hx'⟩ := index_eq_ok hx
        rw [clone_bytes_ok _ _ hv1, clone_uid_ok _ _ hu1] at ho
        exact Or.inl ⟨hi, _, out1, i1, ⟨hi, hx'⟩, push_eq_ok ho, add1_eq_ok hi1, h5⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  obtain ⟨ys, hr, hf⟩ := this
  have h2 : List.Forall₂ Eq ys env.val :=
    map_loop_forall₂ (Q := fun j y => ∃ h : j < env.val.length, y = env.val[j]) (R := Eq) (l := env.val)
      (by simpa using hf) (fun j hj y hq => by obtain ⟨_, hy⟩ := hq; exact hy)
  rw [List.forall₂_eq_eq_eq] at h2
  apply alloc.vec.Vec.ext
  simpa [h2] using hr

theorem clone_link_ok (l : cedarc_kernel.tinput.TemplateLinkedPolicy) {r}
    (h : cedarc_kernel.tinput.clone_link l = ok r) : r = l := by
  unfold cedarc_kernel.tinput.clone_link at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  obtain ⟨v2, hv2, h3⟩ := bind_eq_ok h2
  simp only [Result.ok.injEq] at h3; subst h3
  rw [clone_bytes_ok _ _ hv, clone_bytes_ok _ _ hv1, clone_slot_env_ok _ hv2]

theorem clone_uid_or_slot_ok (e : cedarc_kernel.tinput.UidOrSlot) {r}
    (h : cedarc_kernel.tinput.clone_uid_or_slot e = ok r) : r = e := by
  unfold cedarc_kernel.tinput.clone_uid_or_slot at h
  cases e <;> obtain ⟨v, hv, h1⟩ := bind_eq_ok h <;> simp only [Result.ok.injEq] at h1 <;> subst h1
  · rw [clone_uid_ok _ _ hv]
  · rw [clone_bytes_ok _ _ hv]

theorem clone_scope_template_ok (s : cedarc_kernel.tinput.ScopeTemplate) {r}
    (h : cedarc_kernel.tinput.clone_scope_template s = ok r) : r = s := by
  unfold cedarc_kernel.tinput.clone_scope_template at h
  cases s with
  | Any => simpa using h.symm
  | Eq e | Mem e =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_uid_or_slot_ok _ hv]
  | Is n =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_name_ok _ _ hv]
  | IsMem n e =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    obtain ⟨w, hw, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2; rw [clone_name_ok _ _ hv, clone_uid_or_slot_ok _ hw]

theorem clone_template_ok (t : cedarc_kernel.tinput.Template) {r}
    (h : cedarc_kernel.tinput.clone_template t = ok r) : r = t := by
  unfold cedarc_kernel.tinput.clone_template at h
  obtain ⟨e, he, h1⟩ := bind_eq_ok h
  obtain ⟨ps, hps, h2⟩ := bind_eq_ok h1
  obtain ⟨a, ha, h3⟩ := bind_eq_ok h2
  obtain ⟨rs, hrs, h4⟩ := bind_eq_ok h3
  obtain ⟨cs, hcs, h5⟩ := bind_eq_ok h4
  simp only [Result.ok.injEq] at h5; subst h5
  rw [clone_effect_ok _ _ he, clone_scope_template_ok _ hps, clone_action_scope_ok _ _ ha,
    clone_scope_template_ok _ hrs, clone_conditions_ok _ hcs]

/-! ### `TInput.ofLists` -/

/-- `filter_links ls b` is the filter of `ls` by `(l.id == l.templateId) == b`. -/
theorem filter_links_rel {ls : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy}
    {ls' : TemplateLinkedPolicies} (hls : List.Forall₂ RLink ls.val ls') (b : Bool) {r}
    (h : cedarc_kernel.tinput.filter_links ls b = ok r) :
    List.Forall₂ RLink r.val (ls'.filter fun l => (l.id == l.templateId) == b) := by
  have hlen := hls.length_eq
  let p : TemplateLinkedPolicy → Bool := fun l => (l.id == l.templateId) == b
  have := filter_loop ls'.length (idxKeep ls' p) (fun j y => ∃ x, ls'[j]? = some x ∧ RLink y x)
    (cedarc_kernel.tinput.filter_links_loop ls b) (by
      intro out i r h
      rw [cedarc_kernel.tinput.filter_links_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        have hil : i.val < ls'.length := by omega
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        have ec := forall₂_get hls i.val hi hil
        have e := bytes_eq_rel ec.1 ec.2.1 hc
        have hk : idxKeep ls' p i.val = (c == b) := by
          simp only [idxKeep, p, List.getElem?_eq_getElem hil, e]
          rfl
        refine Or.inl ⟨hil, ?_⟩
        split at ho
        · rename_i hcb
          obtain ⟨l1, hl1, ho1⟩ := bind_eq_ok ho
          rw [clone_link_ok _ hl1] at ho1
          exact Or.inl ⟨by simp [hk, hcb], _, out1, i1,
            ⟨_, List.getElem?_eq_getElem hil, ec⟩, push_eq_ok ho1, add1_eq_ok hi1, h4⟩
        · rename_i hcb
          simp only [Result.ok.injEq] at ho; subst ho
          exact Or.inr ⟨by simp [hk, hcb], i1, add1_eq_ok hi1, h4⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  obtain ⟨ys, hr, hf⟩ := this
  simp only [alloc.vec.Vec.new] at hr
  rw [hr]
  exact forall₂_filter_idx ls' p hf

/-- `any_template_id ls id` is `ls.any (·.templateId == id)`. -/
theorem any_template_id_rel {ls : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy}
    {ls' : TemplateLinkedPolicies} (hls : List.Forall₂ RLink ls.val ls')
    {id : alloc.vec.Vec Std.U8} {id' : TemplateID} (hid : RStr id id') {r}
    (h : cedarc_kernel.tinput.any_template_id ls id = ok r) : r = ls'.any (·.templateId == id') := by
  have hlen := hls.length_eq
  exact any_rel ls' (·.templateId == id') (cedarc_kernel.tinput.any_template_id_loop ls id) (by
    intro i r h
    rw [cedarc_kernel.tinput.any_template_id_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      have hil : i.val < ls'.length := by omega
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hx
      have e := bytes_eq_rel (forall₂_get hls i.val hi hil).2.1 hid hc
      refine Or.inl ⟨hil, ?_⟩
      split at h2
      · simp only [Result.ok.injEq] at h2; subst h2
        exact Or.inl ⟨by simpa [e] using ‹c = true›, rfl⟩
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inr ⟨by simpa [e] using ‹¬ c = true›, i1, add1_eq_ok hi1, h3⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) h

/-- `unused_templates ts sl` is `ts.filter fun t => !sl.any (·.templateId == t.1)`. -/
theorem unused_templates_rel {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {sl : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy} {sl' : TemplateLinkedPolicies}
    (hsl : List.Forall₂ RLink sl.val sl') {r} (h : cedarc_kernel.tinput.unused_templates ts sl = ok r) :
    RTemplates r (ts'.filter fun t => !sl'.any (·.templateId == t.1)) := by
  have hlen := hts.length_eq
  let p : TemplateID × Template → Bool := fun t => !sl'.any (·.templateId == t.1)
  have := filter_loop ts'.length (idxKeep ts' p)
    (fun j y => ∃ x, ts'[j]? = some x ∧ (RStr y.1 x.1 ∧ RTemplate y.2 x.2))
    (cedarc_kernel.tinput.unused_templates_loop ts sl) (by
      intro out i r h
      rw [cedarc_kernel.tinput.unused_templates_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        have hil : i.val < ts'.length := by omega
        obtain ⟨⟨v, t⟩, hx, h1⟩ := bind_eq_ok h
        obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        obtain ⟨_, hx'⟩ := index_eq_ok hx
        have ec := forall₂_get hts i.val hi hil
        rw [← hx'] at ec
        have e := any_template_id_rel hsl ec.1 hc
        have hk : idxKeep ts' p i.val = !c := by
          simp [idxKeep, p, List.getElem?_eq_getElem hil, e]
        refine Or.inl ⟨hil, ?_⟩
        split at ho
        · rename_i hcb
          simp only [Result.ok.injEq] at ho; subst ho
          exact Or.inr ⟨by simp [hk, hcb], i1, add1_eq_ok hi1, h4⟩
        · rename_i hcb
          obtain ⟨v1, hv1, ho1⟩ := bind_eq_ok ho
          obtain ⟨t1, ht1, ho2⟩ := bind_eq_ok ho1
          rw [clone_bytes_ok _ _ hv1, clone_template_ok _ ht1] at ho2
          exact Or.inl ⟨by simp [hk, hcb], _, out1, i1,
            ⟨_, List.getElem?_eq_getElem hil, ec⟩, push_eq_ok ho2, add1_eq_ok hi1, h4⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  obtain ⟨ys, hr, hf⟩ := this
  simp only [alloc.vec.Vec.new] at hr
  unfold RTemplates; rw [hr]
  exact forall₂_filter_idx ts' p hf

/-- `tinput_of_lists` refines `TInput.ofLists` (`TInput.lean:71`). -/
theorem tinput_of_lists_rel {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {ls : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy} {ls' : TemplateLinkedPolicies}
    (hls : List.Forall₂ RLink ls.val ls') {r} (h : cedarc_kernel.tinput.tinput_of_lists ts ls = ok r) :
    RExc RTInput r (TInput.ofLists ts' ls') := by
  unfold cedarc_kernel.tinput.tinput_of_lists at h
  obtain ⟨sl, hsl, h1⟩ := bind_eq_ok h
  obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
  have esl := filter_links_rel hls true hsl
  simp only [beq_true] at esl
  have e0 := link_all_rel hts esl hr0
  unfold TInput.ofLists
  simp only [Bind.bind, Except.bind]
  revert e0
  cases ls'.filter (fun l => l.id == l.templateId) |>.mapM (linkWith ts') <;>
    rcases r0 with v | x <;> simp only [RExc, false_imp_iff] <;> intro e0
  · simp only [Result.ok.injEq] at h2; subst h2; trivial
  · obtain ⟨ut, hut, h3⟩ := bind_eq_ok h2
    obtain ⟨nl, hnl, h4⟩ := bind_eq_ok h3
    simp only [Result.ok.injEq] at h4; subst h4
    have eu := unused_templates_rel hts esl hut
    have en := filter_links_rel hls false hnl
    simp only [beq_false] at en
    refine ⟨e0, eu, ?_⟩
    simpa [bne] using en

end KernelProofs
