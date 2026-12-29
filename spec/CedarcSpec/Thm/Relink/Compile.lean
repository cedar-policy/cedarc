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

/-
  CedarcSpec.Thm.Relink.Compile — what a compile of the relinked input
  `I.relinked A R` does, from a compile of `I`, and the link check of a relink.

  * `compileSetT_relinked`: the statics, the templates and the forbids program
    depend only on `I.statics` and `I.templates`, so the compile of the
    relinked input is the compile of `I` with the rows of the kept links, then
    the rows of `A`, and the header to match.
  * `relinked_ok`: it succeeds iff every link of `A` has a template of `I`,
    binds its slots and is `linkValid`.
  * `addedRow_ok_iff`: the check of an added link in `compileRelink`, from the
    link types section and the compiled schema, succeeds iff `linkRow` does and
    the link is `linkValid`, and then it returns the row `linkRow` returns.

  Not a `module`: it uses the lemmas of `Thm/Template/`.
-/
import CedarcSpec.Thm.Template.Compile
import CedarcSpec.Thm.Template.LinkTypes
import CedarcSpec.Thm.SchemaDecode
import CedarcSpec.Thm.Relink.Split
import CedarcSpec.Thm.Relink.LinkTypes

open Cedarx

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation Cedar.Data
open Cedarx.Packed

/-! ### Lists -/

theorem exc_ok_bind {α β : Type} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

theorem forall₂_functional {α β : Type} {f : α → Except String β} :
    ∀ {xs : List α} {ys zs : List β}, List.Forall₂ (fun x y => f x = .ok y) xs ys →
      List.Forall₂ (fun x y => f x = .ok y) xs zs → ys = zs
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h₁ r₁, .cons h₂ r₂ => by
    rw [h₁] at h₂
    cases h₂
    rw [forall₂_functional r₁ r₂]

theorem forall₂_ne_nil {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → xs ≠ [] → ys ≠ []
  | [], [], .nil, h => absurd rfl h
  | _ :: _, _ :: _, .cons _ _, _ => List.cons_ne_nil _ _

theorem forall₂_append_left {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {ys : List β}, List.Forall₂ R (l₁ ++ l₂) ys →
      ∃ y₁ y₂, ys = y₁ ++ y₂ ∧ List.Forall₂ R l₁ y₁ ∧ List.Forall₂ R l₂ y₂
  | [], _, ys, h => ⟨[], ys, rfl, .nil, h⟩
  | _ :: l₁, l₂, _ :: ys, .cons hr h => by
    obtain ⟨y₁, y₂, rfl, h₁, h₂⟩ := forall₂_append_left (l₁ := l₁) h
    exact ⟨_ :: y₁, y₂, rfl, .cons hr h₁, h₂⟩

theorem forall₂_append' {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {y₁ y₂ : List β}, List.Forall₂ R l₁ y₁ → List.Forall₂ R l₂ y₂ →
      List.Forall₂ R (l₁ ++ l₂) (y₁ ++ y₂)
  | [], _, [], _, .nil, h => h
  | _ :: _, _, _ :: _, _, .cons hr h₁, h₂ => .cons hr (forall₂_append' h₁ h₂)

theorem forall₂_filter {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ x y, R x y → p x = q y) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      List.Forall₂ R (xs.filter p) (ys.filter q)
  | [], [], .nil => .nil
  | x :: _, y :: _, .cons hr h => by
    simp only [List.filter_cons, hpq x y hr]
    split
    · exact .cons hr (forall₂_filter hpq h)
    · exact forall₂_filter hpq h

/-! ### The parts of a compiled template -/

theorem compileTemplate_id {id : String} {t : Template} {schema : Schema} {kind : Kind}
    {mode : FullPath.Mode} {ct : PTemplate} (h : compileTemplate id t schema kind mode = .ok ct) :
    ct.id = id := by
  unfold compileTemplate at h
  simp only [bind, Except.bind] at h
  obtain ⟨e, ⟨ps⟩, a, ⟨rs⟩, c⟩ := t
  cases kind with
  | full =>
    simp only at h
    cases hb : templateBlock id ⟨e, ⟨ps⟩, a, ⟨rs⟩, c⟩ schema mode with
    | error => rw [hb] at h; cases h
    | ok prog => rw [hb] at h; simp only [Except.ok.injEq] at h; subst h; rfl
  | decision =>
    simp only at h
    cases hb : templateDecisionBlock id ⟨e, ⟨ps⟩, a, ⟨rs⟩, c⟩ schema with
    | error => rw [hb] at h; cases h
    | ok prog => rw [hb] at h; simp only [Except.ok.injEq] at h; subst h; rfl

theorem slotTestOf_none_iff (st : ScopeTemplate) : slotTestOf st = .none ↔ scopeSlot st = none := by
  cases st with
  | eq x => cases x <;> simp [slotTestOf, scopeSlot]
  | mem x => cases x <;> simp [slotTestOf, scopeSlot]
  | isMem e x => cases x <;> simp [slotTestOf, scopeSlot]
  | _ => simp [slotTestOf, scopeSlot]

theorem count_slots (ps rs : ScopeTemplate) :
    (if slotTestOf ps = .none then 0 else 1) + (if slotTestOf rs = .none then 0 else 1) =
      ([scopeSlot ps, scopeSlot rs].filterMap id).length := by
  have one : ∀ st, (if slotTestOf st = .none then 0 else 1) = (scopeSlot st).toList.length := by
    intro st
    by_cases h : scopeSlot st = none
    · simp [(slotTestOf_none_iff st).2 h, h]
    · have h' : ¬ slotTestOf st = .none := fun h' => h ((slotTestOf_none_iff st).1 h')
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h
      simp [h', hs]
  rw [one, one]
  cases scopeSlot ps <;> cases scopeSlot rs <;> rfl

/-! ### The compile of the relinked input -/

theorem relinked_statics (I : TInput) (A : TemplateLinkedPolicies) (R : List PolicyID) :
    (I.relinked A R).statics = I.statics := rfl

theorem relinked_templates (I : TInput) (A : TemplateLinkedPolicies) (R : List PolicyID) :
    (I.relinked A R).templates = I.templates := rfl

theorem linkTypesSection_relinked (I : TInput) (schema : Schema) (A : TemplateLinkedPolicies)
    (R : List PolicyID) : linkTypesSection (I.relinked A R) schema = linkTypesSection I schema := rfl

/-- The compile of the relinked input is that of `I`, with the rows of the kept
    links, then those of `A`, and the header to match. -/
theorem compileSetT_relinked {I : TInput} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    {cps cps' : PCompiledPolicySet} {A : TemplateLinkedPolicies} {R : List PolicyID}
    (h : compileSetT I schema kind mode = .ok cps) (ht : I.templates ≠ [])
    (h' : compileSetT (I.relinked A R) schema kind mode = .ok cps') :
    ∃ added, A.mapM (linkRow I.templates) = .ok added ∧
      cps' = { cps with
        links := cps.links.filter (fun r => !R.contains r.id) ++ added,
        policies := I.statics.map (fun p => (p.id, p.effect)) ++
          (cps.links.filter (fun r => !R.contains r.id) ++ added).map (fun r =>
            (r.id, (cps.templates[r.tpl]?.map (·.effect)).getD .permit)) } := by
  obtain ⟨c, hc, -, -, -, hcases⟩ := compileSetT_inv h
  obtain ⟨c', hc', -, -, -, hcases'⟩ := compileSetT_inv h'
  rw [relinked_statics] at hc'
  rw [hc] at hc'
  cases hc'
  rcases hcases with ⟨ht', -⟩ | ⟨-, tps, rows, fb, hF1, hF2, hfb, rfl⟩
  · exact absurd ht' ht
  rcases hcases' with ⟨ht', -⟩ | ⟨-, tps', rows', fb', hF1', hF2', hfb', rfl⟩
  · exact absurd ht' ht
  rw [relinked_templates] at hF1' hF2'
  have htps : tps' = tps := forall₂_functional hF1' hF1
  subst htps
  have hfbe : fb' = fb := by
    cases kind with
    | full => rw [hfb, hfb']
    | decision =>
      obtain ⟨ms, f, hty, hf, rfl⟩ := hfb
      obtain ⟨ms', f', hty', hf', rfl⟩ := hfb'
      rw [relinked_statics] at hty' hf'
      rw [hty] at hty'
      cases hty'
      rw [hf] at hf'
      cases hf'
      rfl
  subst hfbe
  obtain ⟨y₁, y₂, rfl, h₁, h₂⟩ := forall₂_append_left hF2'
  have hk := forall₂_filter (p := fun l => !R.contains l.id) (q := fun r => !R.contains r.id)
    (fun l r hr => by rw [(linkRow_inv hr).1]) hF2
  rw [forall₂_functional h₁ hk]
  refine ⟨y₂, List.mapM_ok_iff_forall₂.2 h₂, ?_⟩
  rw [(compilePolicySet_inv hc).2.1]

/-- The compile of the relinked input succeeds iff every added link has a
    template of `I`, binds its slots and is valid. -/
theorem relinked_ok {I : TInput} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} {A : TemplateLinkedPolicies} {R : List PolicyID}
    (h : compileSetT I schema kind mode = .ok cps) :
    (∃ cps', compileSetT (I.relinked A R) schema kind mode = .ok cps') ↔
      ∀ a ∈ A, ∃ x, I.templates.find? (·.1 == a.templateId) = some x ∧
        (∃ p, x.2.link? a.id a.slotEnv = .ok p) ∧ linkValid x.2 a.slotEnv schema = true := by
  constructor
  · rintro ⟨cps', h'⟩ a ha
    obtain ⟨-, -, -, ⟨lps, hlps⟩, hlv, -⟩ := compileSetT_inv h'
    have hmem : a ∈ (I.relinked A R).links := by
      simp only [TInput.relinked, List.mem_append]; exact .inr ha
    obtain ⟨p, -, hp⟩ := forall₂_mem_left (List.mapM_ok_iff_forall₂.1 hlps) hmem
    obtain ⟨x, hx, hlink⟩ := linkWith_inv hp
    obtain ⟨x', hx', hv⟩ := hlv a hmem
    rw [hx] at hx'
    cases hx'
    exact ⟨x, hx, ⟨p, hlink⟩, hv⟩
  · intro hA
    obtain ⟨hw, hs, htp, lps, hlps, hv⟩ := compileSetT_accepted h
    obtain ⟨c, hc, -⟩ := compileSetT_inv h
    obtain ⟨-, -, ms, hms, -⟩ := compilePolicySet_inv hc
    have hnv := typePolicies_nonVacuous hms
    have hF := List.mapM_ok_iff_forall₂.1 hlps
    have hlA : ∀ a ∈ A, ∃ p, linkWith I.templates a = .ok p ∧ validatePolicy p schema = .ok () := by
      intro a ha
      obtain ⟨x, hx, ⟨p, hp⟩, hvl⟩ := hA a ha
      refine ⟨p, ?_, (linkValid_ok_iff hp).1 hvl⟩
      unfold linkWith
      rw [hx]
      exact hp
    obtain ⟨lps', hlps'⟩ : ∃ lps', (I.relinked A R).linked = .ok lps' := by
      refine mapM_ok_of_all fun l hl => ?_
      simp only [TInput.relinked, List.mem_append, List.mem_filter] at hl
      rcases hl with ⟨hl, -⟩ | hl
      · obtain ⟨p, -, hp⟩ := forall₂_mem_left hF hl
        exact ⟨p, hp⟩
      · obtain ⟨p, hp, -⟩ := hlA l hl
        exact ⟨p, hp⟩
    refine compileSetT_ok_of_accepted (lps := lps') hw hnv hs htp
      (by rw [relinked_templates]; exact compileSetT_slotCandidatesFit h) hlps' fun p hp => ?_
    obtain ⟨l, hl, hlp⟩ := forall₂_mem_right (List.mapM_ok_iff_forall₂.1 hlps') hp
    simp only [TInput.relinked, List.mem_append, List.mem_filter] at hl
    rcases hl with ⟨hl, -⟩ | hl
    · obtain ⟨p', hp', hlp'⟩ := forall₂_mem_left hF hl
      rw [relinked_templates, hlp'] at hlp
      cases hlp
      exact hv p hp'
    · obtain ⟨p', hlp', hvp⟩ := hlA l hl
      rw [relinked_templates, hlp'] at hlp
      cases hlp
      exact hvp

/-! ### The check of an added link -/

theorem findIdx_raw {k : String} : ∀ {tps : List (TemplateID × Template)} {ts : List RawTemplate},
    List.Forall₂ (fun x r => r.id = x.1) tps ts →
      ts.findIdx? (·.id == k) = tps.findIdx? (·.1 == k)
  | [], [], .nil => rfl
  | x :: _, r :: _, .cons hr h => by
    simp only [List.findIdx?_cons, hr]
    rw [findIdx_raw h]

theorem mapM_exc_opt {σ : SlotEnv} {F : SlotID → Except String EntityUID}
    (hF : ∀ s u, F s = .ok u ↔ σ.find? s = some u) :
    ∀ (l : List SlotID) (uids : List EntityUID), l.mapM F = .ok uids ↔ l.mapM σ.find? = some uids
  | [], uids => by simp [List.mapM_nil, pure, Except.pure]
  | s :: l, uids => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
    cases hs : σ.find? s with
    | none =>
      have : ∀ u, F s ≠ .ok u := fun u h => by rw [(hF s u).1 h] at hs; cases hs
      cases hFs : F s with
      | error e => simp [Bind.bind, Except.bind]
      | ok u => exact absurd hFs (this u)
    | some u =>
      rw [(hF s u).2 hs]
      simp only [Option.bind_some]
      cases hl : l.mapM F with
      | error e =>
        cases ho : l.mapM σ.find? with
        | none => simp [Bind.bind, Except.bind]
        | some us =>
          have := (mapM_exc_opt hF l us).2 ho
          rw [hl] at this; cases this
      | ok us =>
        rw [(mapM_exc_opt hF l us).1 hl]
        simp [Bind.bind, Except.bind, pure, Except.pure]

theorem slotTypes_of {t : Template} {σ : SlotEnv} {uids : List EntityUID}
    (h : (slotIds t).mapM σ.find? = some uids) : slotTypes t σ = some (uids.map (·.ty)) := by
  unfold slotTypes
  generalize slotIds t = l at h
  induction l generalizing uids with
  | nil => simp at h; subst h; rfl
  | cons s l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨u, hu, us, hus, rfl⟩ := h
    simp [List.mapM_cons, hu, ih hus]

theorem slotsValid_of {t : Template} {σ : SlotEnv} {schema : Schema} {uids : List EntityUID}
    (h : (slotIds t).mapM σ.find? = some uids) :
    slotsValid t σ schema = true ↔ ∀ u ∈ uids, slotUIDValid u schema = true := by
  obtain ⟨e, ⟨ps⟩, a, ⟨rs⟩, c⟩ := t
  simp only [slotIds] at h
  simp only [slotsValid, scopeSlotValid, Bool.and_eq_true]
  cases hp : scopeSlot ps <;> cases hr : scopeSlot rs <;>
    simp only [hp, hr, List.filterMap_cons, List.filterMap_nil, id, List.mapM_cons, List.mapM_nil,
      Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
  · subst h; simp
  · obtain ⟨u, hu, _, rfl, rfl⟩ := h
    simp [hu]
  · obtain ⟨u, hu, _, rfl, rfl⟩ := h
    simp [hu]
  · obtain ⟨u, hu, us, ⟨u', hu', _, rfl, rfl⟩, rfl⟩ := h
    simp [hu, hu']

/-- The check of an added link in `compileRelink`, from the link types `lt`
    decoded from section 2 and the decoded compiled schema `cs`, succeeds iff
    `linkRow` does and the link is `linkValid`, and returns `linkRow`'s row. -/
theorem addedRow_ok_iff {tps : List (TemplateID × Template)} {schema : Schema}
    {ts : List RawTemplate} {lt : List (List SlotID × List (List EntityType))}
    {cs : Schema.CompiledSchema}
    (hts : List.Forall₂ (fun x r => r.id = x.1) tps ts)
    (hlt : List.Forall₂ (fun x d => d.1 = slotIds x.2 ∧ ∀ Y, Y ∈ d.2 ↔ Y ∈ linkTypes x.2 schema)
      tps lt)
    (hcs : ∀ u, Schema.uidValidIn cs u = slotUIDValid u schema)
    (a : TemplateLinkedPolicy) (row : PLink) :
    addedRow ts lt cs a = .ok row ↔ linkRow tps a = .ok row ∧
      ∃ x, tps.find? (·.1 == a.templateId) = some x ∧ linkValid x.2 a.slotEnv schema = true := by
  unfold addedRow linkRow
  rw [findIdx_raw hts]
  cases hi : tps.findIdx? (·.1 == a.templateId) with
  | none => simp
  | some i =>
    obtain ⟨hil, -, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
    have hxi : tps[i]? = some tps[i] := List.getElem?_eq_getElem hil
    have hfind : tps.find? (·.1 == a.templateId) = some tps[i] := by
      rw [← find?_of_findIdx? hi, hxi]
    obtain ⟨d, hd, hd1, hd2⟩ := forall₂_getElem? hlt hxi
    generalize tps[i] = x at hxi hfind hd1 hd2
    obtain ⟨id, t⟩ := x
    obtain ⟨e, ⟨ps⟩, ac, ⟨rs⟩, c⟩ := t
    obtain ⟨slots, sigs⟩ := d
    dsimp only at hd1 hd2
    subst hd1
    simp only [hd, hxi, hfind, Option.some.injEq, exists_eq_left']
    cases hO : (slotIds ⟨e, .principalScope ps, ac, .resourceScope rs, c⟩).mapM a.slotEnv.find? with
    | none =>
      constructor
      · intro h
        obtain ⟨uids, hu, -⟩ := bind_ok h
        have h' := (mapM_exc_opt (σ := a.slotEnv) ?h1 _ _).1 hu
        · exact nomatch hO.symm.trans h'
        case h1 => intro s u; cases a.slotEnv.find? s <;> simp
      · intro ⟨h, _⟩
        obtain ⟨uids, hu, -⟩ := bind_ok h
        have h' := (mapM_exc_opt (σ := a.slotEnv) ?h2 _ _).1 hu
        · exact nomatch hO.symm.trans h'
        case h2 => intro s u; cases a.slotEnv.find? s <;> simp
    | some uids =>
      rw [(mapM_exc_opt (σ := a.slotEnv) ?h3 _ _).2 hO, exc_ok_bind]
      case h3 => intro s u; cases a.slotEnv.find? s <;> simp
      rw [(mapM_exc_opt (σ := a.slotEnv) ?h4
        (List.filterMap _root_.id [scopeSlot ps, scopeSlot rs]) uids).2 hO,
        exc_ok_bind]
      case h4 => intro s u; cases a.slotEnv.find? s <;> simp
      rw [← linkTypes_iff]
      unfold linkTypeCheck
      rw [slotTypes_of hO]
      simp only [Bool.and_eq_true, List.contains_iff_mem, ← hd2, slotsValid_of hO]
      cases hv : decide (∀ u ∈ uids, Schema.uidValidIn cs u = true) with
      | false =>
        have hnv : ¬ ∀ u ∈ uids, slotUIDValid u schema = true := by
          intro h'
          have : decide (∀ u ∈ uids, Schema.uidValidIn cs u = true) = true :=
            decide_eq_true (fun u hu => by rw [hcs]; exact h' u hu)
          rw [hv] at this; cases this
        have : uids.forM (fun u => if Schema.uidValidIn cs u = true then Except.ok ()
            else Except.error s!"link {a.id}: {reprStr u} is not a valid uid") ≠ .ok () := by
          intro h'
          refine hnv fun u hu => ?_
          have := (forM_ok_iff _ uids).1 h' u hu
          rw [← hcs]
          split at this
          · assumption
          · cases this
        constructor
        · intro h
          obtain ⟨w, hw, -⟩ := bind_ok h
          cases w
          exact (this hw).elim
        · rintro ⟨-, h, -⟩; exact absurd h hnv
      | true =>
        have hall : ∀ u ∈ uids, Schema.uidValidIn cs u = true := by simpa using hv
        have hfm : uids.forM (fun u => if Schema.uidValidIn cs u = true then Except.ok ()
            else Except.error s!"link {a.id}: {reprStr u} is not a valid uid") = .ok () :=
          (forM_ok_iff _ uids).2 fun u hu => by simp [hall u hu]
        rw [hfm, exc_ok_bind]
        have hall' : ∀ u ∈ uids, slotUIDValid u schema = true := fun u hu => by
          rw [← hcs]; exact hall u hu
        by_cases hm : List.map (fun x => x.ty) uids ∈ sigs
        · simp only [hm, ↓reduceIte, and_true]
          exact ⟨fun h => ⟨h, hall'⟩, fun h => h.1⟩
        · simp only [↓reduceIte, hm, and_false, iff_false]
          intro h; cases h

/-! ### The compiled policy set of the compile -/

theorem mapM_iff {α β : Type} {f g : α → Except String β} {P : α → Prop}
    (h : ∀ a y, f a = .ok y ↔ g a = .ok y ∧ P a) :
    ∀ (l : List α) (ys : List β), l.mapM f = .ok ys ↔ l.mapM g = .ok ys ∧ ∀ a ∈ l, P a
  | [], ys => by simp [List.mapM_nil, pure, Except.pure]
  | a :: l, ys => by
    simp only [List.mapM_cons]
    constructor
    · intro hf
      obtain ⟨y, hy, hf⟩ := bind_ok hf
      obtain ⟨ys', hys, hf⟩ := bind_ok hf
      cases hf
      obtain ⟨hg, hP⟩ := (h a y).1 hy
      obtain ⟨hgs, hPs⟩ := (mapM_iff h l ys').1 hys
      refine ⟨by rw [hg, exc_ok_bind, hgs]; rfl, ?_⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hP
      · exact hPs b hb
    · rintro ⟨hg, hP⟩
      obtain ⟨y, hy, hg⟩ := bind_ok hg
      obtain ⟨ys', hys, hg⟩ := bind_ok hg
      cases hg
      rw [(h a y).2 ⟨hy, hP a List.mem_cons_self⟩, exc_ok_bind,
        (mapM_iff h l ys').2 ⟨hys, fun b hb => hP b (List.mem_cons_of_mem _ hb)⟩]
      rfl

theorem forall₂_map_eq' {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    (hfg : ∀ x y, R x y → g y = f x) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ys.map g = xs.map f
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hr h => by simp [hfg _ _ hr, forall₂_map_eq' hfg h]

theorem linkRow_link {tps : List (TemplateID × Template)} {l : TemplateLinkedPolicy} {row : PLink}
    (h : linkRow tps l = .ok row) :
    ∃ x, tps.find? (·.1 == l.templateId) = some x ∧ ∃ p, x.2.link? l.id l.slotEnv = .ok p := by
  obtain ⟨-, x, hx, -, ps, rs, htp, htr, -, hbp, hbr⟩ := linkRow_inv h
  exact ⟨x, hx, link_ok_of_bound l.id htp htr hbp hbr⟩

theorem uids_length {st : ScopeTemplate} {σ : SlotEnv}
    (hb : ∀ s, scopeSlot st = some s → (σ.find? s).isSome) :
    ((scopeSlot st).bind σ.find?).toList.length = if slotTestOf st = .none then 0 else 1 := by
  by_cases h : scopeSlot st = none
  · simp [h, (slotTestOf_none_iff st).2 h]
  · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h
    have h' : ¬ slotTestOf st = .none := fun h' => h ((slotTestOf_none_iff st).1 h')
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hb s hs)
    simp [hs, hu, h']

/-- What a relink needs from the compile of `I` with templates: the compiled
    set, the link types section, the links digest, the encoded compiled policy set, its
    parts as `splitPolicySet` returns them, and the facts that relate the
    compiled set to `I`. -/
theorem relink_setup {I : TInput} {schema : Schema} {kind : Kind} {md : Wire.Metadata}
    {H : ByteArray → ByteArray} {art : ByteArray}
    (hc : compilePolicySetEncodedH I schema kind md H = .ok art) (ht : I.templates ≠ []) :
    ∃ cps ltb di0 ts fb P, compileSetT I schema kind = .ok cps ∧
      linkTypesSection I schema = .ok [(Wire.sectionLinkTypes, ltb)] ∧
      Wire.encodeLinkTypes (I.templates.map fun x =>
        (slotIds x.2, (linkTypes x.2 schema).map (·.map encName))) = .ok ltb ∧
      Wire.linksDigestInput cps = .ok di0 ∧
      Wire.encodePolicySet { md with sections := withLinkTypes md.sections [(Wire.sectionLinkTypes, ltb)] }
        { cps with linksDigest := H di0 } = .ok art ∧
      List.Forall₂ RawOf cps.templates ts ∧ FbOf cps fb ∧
      Wire.encodeProg ByteArray.empty cps.prog = .ok P ∧
      (∀ sp, splitPolicySet art = .ok sp →
        sp = ⟨{ md with sections := withLinkTypes md.sections [(Wire.sectionLinkTypes, ltb)] }, cps.policies,
          cps.kind, P, ⟨H di0, ts, cps.links, fb⟩⟩) ∧
      (md.sections = [] → splitPolicySet art =
        .ok ⟨{ md with sections := withLinkTypes md.sections [(Wire.sectionLinkTypes, ltb)] }, cps.policies,
          cps.kind, P, ⟨H di0, ts, cps.links, fb⟩⟩) ∧
      cps.templates ≠ [] ∧
      cps.policies = I.statics.map (fun p => (p.id, p.effect)) ++ cps.links.map (fun r =>
        (r.id, (cps.templates[r.tpl]?.map (·.effect)).getD .permit)) ∧
      List.Forall₂ (fun x ct => compileTemplate x.1 x.2 schema kind .dispatch = .ok ct)
        I.templates cps.templates ∧
      List.Forall₂ (fun l row => linkRow I.templates l = .ok row) I.links cps.links := by
  have hc := compilePolicySetEncodedH_body hc
  obtain ⟨cps, hcps, hc⟩ := bind_ok hc
  obtain ⟨lt, hlt, hc⟩ := bind_ok hc
  obtain ⟨c, hc0, -, -, -, hcases⟩ := compileSetT_inv hcps
  rcases hcases with ⟨ht', -⟩ | ⟨-, tps, rows, fb', hF1, hF2, -, rfl⟩
  · exact absurd ht' ht
  have hne : tps ≠ [] := forall₂_ne_nil hF1 ht
  have hne' : tps.isEmpty = false := by simpa using hne
  simp only [hne', Bool.false_eq_true, ↓reduceIte] at hc
  obtain ⟨di0, hdi0, hart⟩ := bind_ok hc
  have hlt0 := hlt
  unfold linkTypesSection at hlt
  simp only [ht, ↓reduceIte] at hlt
  obtain ⟨ltb, hltb, hlt⟩ := bind_ok hlt
  cases hlt
  have hpol0 := (compilePolicySet_inv hc0).2.1
  have hslot : ∀ t ∈ tps, t.ptest ≠ .none ∨ t.rtest ≠ .none := by
    intro t htm
    obtain ⟨x, hx, hct⟩ := forall₂_mem_right hF1 htm
    obtain ⟨-, ps, rs, htp, htr, hp, hr, -⟩ := compileTemplate_inv hct
    have := compileSetT_hasSlot hcps x hx
    obtain ⟨id, ⟨e, ⟨ps'⟩, a, ⟨rs'⟩, cd⟩⟩ := x
    simp only [PrincipalScopeTemplate.principalScope.injEq,
      ResourceScopeTemplate.resourceScope.injEq] at htp htr
    subst htp htr
    simp only [hasSlot, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    rw [hp, hr]
    exact this
  have hrows : ∀ r ∈ rows, ∃ t, tps[r.tpl]? = some t ∧
      r.uids.length = (if t.ptest = .none then 0 else 1) + (if t.rtest = .none then 0 else 1) := by
    intro r hr
    obtain ⟨l, -, hl⟩ := forall₂_mem_right hF2 hr
    obtain ⟨-, x, -, hxi, ps, rs, htp, htr, hu, hbp, hbr⟩ := linkRow_inv hl
    obtain ⟨ct, hct, hcomp⟩ := forall₂_getElem? hF1 hxi
    obtain ⟨-, ps', rs', htp', htr', hp, hr', -⟩ := compileTemplate_inv hcomp
    rw [htp] at htp'; rw [htr] at htr'
    cases htp'; cases htr'
    refine ⟨ct, hct, ?_⟩
    rw [hu, List.length_append, uids_length hbp, uids_length hbr, hp, hr']
  have hpol : ({ c with
        policies := c.policies ++ rows.map fun l => (l.id, (tps[l.tpl]?.map (·.effect)).getD .permit),
        templates := tps, links := rows, forbids := fb' } : PCompiledPolicySet).policies =
      I.statics.map (fun p => (p.id, p.effect)) ++ rows.map (fun r =>
        (r.id, (tps[r.tpl]?.map (·.effect)).getD .permit)) := by
    simp only [hpol0]
  obtain ⟨ts, fb, P, hts, hfb, hP, hsplit, hsplit'⟩ :=
    splitPolicySet_encode (ps := I.statics.map (fun p => (p.id, p.effect))) hart hne hslot hrows hpol
  refine ⟨_, ltb, di0, ts, fb, P, hcps, hlt0, hltb, hdi0, hart, hts, hfb, hP, hsplit,
    fun hmd => hsplit' ltb (by rw [hmd]; rfl), hne, hpol, hF1, hF2⟩

/-- A relink keeps the static policies and the templates, so the relinked input has the size of
    the input (`Limits.inputSize`). -/
theorem inputSize_relinked (I : TInput) (A : TemplateLinkedPolicies) (R : List PolicyID)
    (s : Schema) : Limits.inputSize (I.relinked A R) s = Limits.inputSize I s := rfl

/-- The relinked input is within the limits of `cedarc --policies` exactly when the input is. -/
theorem withinLimits_relinked (I : TInput) (A : TemplateLinkedPolicies) (R : List PolicyID)
    (s : Schema) : Limits.withinLimits (I.relinked A R) s = Limits.withinLimits I s := rfl

theorem compilePolicySetEncodedH_ok_iff {J : TInput} {schema : Schema} {kind : Kind} {md : Wire.Metadata}
    {H : ByteArray → ByteArray} {out : ByteArray} (ht : J.templates ≠ [])
    (hlim : Limits.withinLimits J schema = true)
    (hinc : sectionsIncreasing md.sections = true)
    (hno : ∀ x ∈ md.sections, x.1 ≠ Wire.sectionLinkTypes) :
    compilePolicySetEncodedH J schema kind md H = .ok out ↔ ∃ cps lt di,
      compileSetT J schema kind = .ok cps ∧ linkTypesSection J schema = .ok lt ∧
      Wire.linksDigestInput cps = .ok di ∧
      Wire.encodePolicySet { md with sections := withLinkTypes md.sections lt }
        { cps with linksDigest := H di } = .ok out := by
  have hne : ∀ {cps}, compileSetT J schema kind = .ok cps → cps.templates.isEmpty = false := by
    intro cps h
    obtain ⟨_, _, _, _, _, hcases⟩ := compileSetT_inv h
    rcases hcases with ⟨ht', -⟩ | ⟨-, tps, rows, fb, hF1, -, -, rfl⟩
    · exact absurd ht' ht
    · simpa using forall₂_ne_nil hF1 ht
  rw [compilePolicySetEncodedH_eq_of hlim hinc hno]
  constructor
  · intro h
    obtain ⟨cps, hcps, h⟩ := bind_ok h
    obtain ⟨lt, hlt, h⟩ := bind_ok h
    simp only [hne hcps, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨di, hdi, h⟩ := bind_ok h
    exact ⟨cps, lt, di, hcps, hlt, hdi, h⟩
  · rintro ⟨cps, lt, di, hcps, hlt, hdi, h⟩
    rw [hcps, exc_ok_bind, hlt, exc_ok_bind]
    simp only [hne hcps, Bool.false_eq_true, ↓reduceIte]
    rw [hdi, exc_ok_bind]
    exact h

theorem relink_split {art cesc : ByteArray} {H : ByteArray → ByteArray}
    {A : TemplateLinkedPolicies} {R : List PolicyID} {out : ByteArray}
    (h : compileRelink H art cesc A R = .ok out) : ∃ sp, splitPolicySet art = .ok sp := by
  unfold compileRelink at h
  obtain ⟨sp, hs, -⟩ := bind_ok h
  exact ⟨sp, hs⟩

theorem ids_templates {I : TInput} {schema : Schema} {kind : Kind} {cps : PCompiledPolicySet}
    (hF1 : List.Forall₂ (fun x ct => compileTemplate x.1 x.2 schema kind .dispatch = .ok ct)
      I.templates cps.templates) :
    cps.templates.map (·.id) = I.templates.map (·.1) :=
  forall₂_map_eq' (fun _ _ h => compileTemplate_id h) hF1

theorem ids_links {I : TInput} {cps : PCompiledPolicySet}
    (hF2 : List.Forall₂ (fun l row => linkRow I.templates l = .ok row) I.links cps.links)
    (R : List PolicyID) :
    cps.links.map (·.id) = I.links.map (·.id) ∧
      (cps.links.filter fun r => !R.contains r.id).map (·.id) =
        (I.links.filter fun l => !R.contains l.id).map (·.id) := by
  refine ⟨forall₂_map_eq' (f := TemplateLinkedPolicy.id) (g := PLink.id)
    (fun _ _ h => (linkRow_inv h).1) hF2, ?_⟩
  have hf := forall₂_filter (R := fun l row => linkRow I.templates l = .ok row)
    (p := fun l : TemplateLinkedPolicy => !R.contains l.id)
    (q := fun r : PLink => !R.contains r.id) (fun l r hr => by rw [(linkRow_inv hr).1]) hF2
  exact forall₂_map_eq' (f := TemplateLinkedPolicy.id) (g := PLink.id)
    (fun _ _ h => (linkRow_inv h).1) hf

theorem ids_raw {I : TInput} {schema : Schema} {kind : Kind} {cps : PCompiledPolicySet}
    {ts : List RawTemplate}
    (hF1 : List.Forall₂ (fun x ct => compileTemplate x.1 x.2 schema kind .dispatch = .ok ct)
      I.templates cps.templates)
    (hts : List.Forall₂ RawOf cps.templates ts) :
    List.Forall₂ (fun x r => r.id = x.1) I.templates ts ∧
      List.Forall₂ (fun x r => (if r.ptest = .none then 0 else 1) +
        (if r.rtest = .none then 0 else 1) = (slotIds x.2).length) I.templates ts := by
  have : ∀ {xs : List (TemplateID × Template)} {cs : List PTemplate} {rs : List RawTemplate},
      List.Forall₂ (fun x ct => compileTemplate x.1 x.2 schema kind .dispatch = .ok ct) xs cs →
      List.Forall₂ RawOf cs rs →
      List.Forall₂ (fun x r => r.id = x.1) xs rs ∧
        List.Forall₂ (fun x r => (if r.ptest = .none then 0 else 1) +
          (if r.rtest = .none then 0 else 1) = (slotIds x.2).length) xs rs := by
    intro xs cs rs h1 h2
    induction h1 generalizing rs with
    | nil => cases h2; exact ⟨.nil, .nil⟩
    | @cons x ct xs cs hx _ ih =>
      cases h2 with
      | cons hr h2 =>
        obtain ⟨a, b⟩ := ih h2
        obtain ⟨hid, -, hp, hr', -⟩ := hr
        obtain ⟨-, ps, rs, htp, htr, hpt, hrt, -⟩ := compileTemplate_inv hx
        refine ⟨.cons (by rw [hid, compileTemplate_id hx]) a, .cons ?_ b⟩
        obtain ⟨id, ⟨e, ⟨ps'⟩, ac, ⟨rs'⟩, cd⟩⟩ := x
        simp only [PrincipalScopeTemplate.principalScope.injEq,
          ResourceScopeTemplate.resourceScope.injEq] at htp htr
        subst htp htr
        rw [hp, hr', hpt, hrt, count_slots]
        rfl
  exact this hF1 hts

/-! ### The relink -/

theorem relink_eq {I : TInput} {schema : Schema} {kind : Kind} {md : Wire.Metadata}
    {H : ByteArray → ByteArray} {art cesc : ByteArray} {cs : Schema.CompiledSchema}
    {A : TemplateLinkedPolicies} {R : List PolicyID}
    (hmd : md.sections = []) (hc : compilePolicySetEncodedH I schema kind md H = .ok art)
    (ht : I.templates ≠ [])
    (hcs : Schema.compileSchema schema = .ok cs) (hk : Schema.encodeSchema md.schemaId cs = .ok cesc)
    (hR : ∀ r ∈ R, ∃ l ∈ I.links, l.id = r) (hA : FreshIds I R A) (out : ByteArray) :
    compileRelink H art cesc A R = .ok out ↔
      compilePolicySetEncodedH (I.relinked A R) schema kind md H = .ok out := by
  obtain ⟨cps, ltb, di0, ts, fb, P, hcps, hlts, henc, -, hart, hts, hfb, hP, -, hsplit, hne, hpol,
    hF1, hF2⟩ := relink_setup hc ht
  have hs := hsplit hmd
  have hcrit := encodePolicySet_crit hart
  rw [compileRelink_of_split (cps := { cps with linksDigest := H di0 }) hs hts hfb hP hcrit hne hpol
    H cesc A R out]
  rw [compilePolicySetEncodedH_ok_iff (J := I.relinked A R) ht
    (by rw [withinLimits_relinked]; exact compilePolicySetEncodedH_limits hc) (by rw [hmd]; rfl)
    (by rw [hmd]; simp)]
  obtain ⟨hids, hcnt⟩ := ids_raw hF1 hts
  obtain ⟨lt0, hlt0, hrel⟩ := decodeLinkTypes_encode henc hcnt
  have hdec := Thm.decodeSchema_encodeSchema hk
  have hcsu := Thm.uidValidIn_iff hcs
  have hadd := mapM_iff (addedRow_ok_iff (cs := cs) hids hrel hcsu) A
  have hfind : (({ md with sections := withLinkTypes md.sections [(Wire.sectionLinkTypes, ltb)] } :
      Wire.Metadata).sections.find? (·.1 == Wire.sectionLinkTypes)).map (·.2) = some ltb := by
    rw [hmd]; rfl
  obtain ⟨hlinks, hkept⟩ := ids_links hF2 R
  have htids := ids_templates hF1
  constructor
  · rintro ⟨lts, lt, sid, cs', added, di, hf, hlt, hsc, rfl, -, -, -, had, hdi, h⟩
    rw [hfind] at hf; cases hf
    rw [hlt0] at hlt; cases hlt
    rw [hdec] at hsc; cases hsc
    obtain ⟨hlr, hval⟩ := (hadd added).1 had
    obtain ⟨cps', hcps'⟩ := (relinked_ok (A := A) (R := R) hcps).2 fun a ha => by
      obtain ⟨x, hx, hv⟩ := hval a ha
      obtain ⟨row, -, hrow⟩ := forall₂_mem_left (List.mapM_ok_iff_forall₂.1 hlr) ha
      obtain ⟨x', hx', hp⟩ := linkRow_link hrow
      rw [hx] at hx'; cases hx'
      exact ⟨x, hx, hp, hv⟩
    obtain ⟨added', had', rfl⟩ := compileSetT_relinked hcps ht hcps'
    rw [hlr] at had'; cases had'
    refine ⟨_, _, di, hcps', by rw [linkTypesSection_relinked]; exact hlts, ?_, h⟩
    unfold Wire.linksDigestInput at hdi ⊢
    exact hdi
  · rintro ⟨cps', lt, di, hcps', hlts', hdi, h⟩
    rw [linkTypesSection_relinked, hlts] at hlts'; cases hlts'
    obtain ⟨added, hlr, rfl⟩ := compileSetT_relinked hcps ht hcps'
    have hval := (relinked_ok hcps).1 ⟨_, hcps'⟩
    have had := (hadd added).2 ⟨hlr, fun a ha => by
      obtain ⟨x, hx, -, hv⟩ := hval a ha; exact ⟨x, hx, hv⟩⟩
    refine ⟨ltb, lt0, md.schemaId, cs, added, di, hfind, hlt0, hdec, rfl, ?_, hA.1, ?_, had, ?_, h⟩
    · intro r hr
      obtain ⟨l, hl, rfl⟩ := hR r hr
      have : l.id ∈ cps.links.map (·.id) := by rw [hlinks]; exact List.mem_map_of_mem hl
      simpa using this
    · intro a ha
      obtain ⟨h1, h2, h3⟩ := hA.2 a ha
      refine ⟨by simpa [List.map_map] using h1, ?_, ?_⟩
      · show a.id ∉ cps.templates.map (·.id)
        rw [htids]; exact h2
      · show a.id ∉ (cps.links.filter fun r => !R.contains r.id).map (·.id)
        rw [hkept]; exact h3
    · unfold Wire.linksDigestInput at hdi ⊢
      exact hdi

/-- A relink of a compiled policy set `cedarc` wrote succeeds only if the removed ids are
    links of the input, the added ids are fresh, and the compiled schema is for
    the schema of the compiled policy set. -/
theorem relink_ok_facts {I : TInput} {schema : Schema} {kind : Kind} {md : Wire.Metadata}
    {H : ByteArray → ByteArray} {art cesc : ByteArray} {A : TemplateLinkedPolicies}
    {R : List PolicyID} {out : ByteArray}
    (hc : compilePolicySetEncodedH I schema kind md H = .ok art) (h : compileRelink H art cesc A R = .ok out) :
    (∀ r ∈ R, ∃ l ∈ I.links, l.id = r) ∧ FreshIds I R A ∧
      ∃ cs', Schema.decodeSchema cesc = .ok (md.schemaId, cs') := by
  obtain ⟨sp, hs⟩ := relink_split h
  by_cases ht : I.templates = []
  · exfalso
    have hc := compilePolicySetEncodedH_body hc
    obtain ⟨cps, hcps, hc⟩ := bind_ok hc
    obtain ⟨lt, -, hc⟩ := bind_ok hc
    obtain ⟨c, hc0, -, -, -, hcases⟩ := compileSetT_inv hcps
    rcases hcases with ⟨-, rfl⟩ | ⟨ht', -⟩
    · have hte : cps.templates.isEmpty = true := by simp [compilePolicySet_templates hc0]
      simp only [hte, ↓reduceIte] at hc
      exact (splitPolicySet_md hc hs).1 (compilePolicySet_templates hc0)
    · exact ht' ht
  obtain ⟨cps, ltb, di0, ts, fb, P, hcps, -, -, -, hart, hts, hfb, hP, hsplit, -, hne, hpol,
    hF1, hF2⟩ := relink_setup hc ht
  have hs' := hs
  rw [hsplit sp hs] at hs'
  have hcrit := encodePolicySet_crit hart
  obtain ⟨-, -, sid, cs, -, -, -, -, hsc, rfl, hR, hN, hF, -⟩ :=
    (compileRelink_of_split (cps := { cps with linksDigest := H di0 }) hs' hts hfb hP hcrit hne hpol
      H cesc A R out).1 h
  obtain ⟨hlinks, hkept⟩ := ids_links hF2 R
  have htids := ids_templates hF1
  refine ⟨fun r hr => ?_, ⟨hN, fun a ha => ?_⟩, cs, hsc⟩
  · obtain ⟨row, hrow, rfl⟩ := hR r hr
    have : row.id ∈ I.links.map (·.id) := by rw [← hlinks]; exact List.mem_map_of_mem hrow
    simpa using this
  · obtain ⟨h1, h2, h3⟩ := hF a ha
    refine ⟨by simpa [List.map_map] using h1, ?_, ?_⟩
    · have h2' : a.id ∉ cps.templates.map (·.id) := h2
      rw [htids] at h2'; exact h2'
    · have h3' : a.id ∉ (cps.links.filter fun r => !R.contains r.id).map (·.id) := h3
      rw [hkept] at h3'; exact h3'

/-- A relink fails on a compiled policy set without the link types section. -/
theorem relink_noLinkTypes {md : Wire.Metadata} {cps : PCompiledPolicySet} {art : ByteArray}
    (h : Wire.encodePolicySet md cps = .ok art) (hno : ∀ x ∈ md.sections, x.1 ≠ Wire.sectionLinkTypes)
    (H : ByteArray → ByteArray) (cesc : ByteArray) (A : TemplateLinkedPolicies) (R : List PolicyID)
    (out : ByteArray) : compileRelink H art cesc A R ≠ .ok out := by
  intro hr
  unfold compileRelink at hr
  obtain ⟨sp, hs, hr⟩ := bind_ok hr
  rw [(splitPolicySet_md h hs).2] at hr
  split at hr
  · rename_i fst lts hf
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [beq_iff_eq] at h1
    exact hno _ h2 h1
  · cases hr

end Cedarc.Proof
