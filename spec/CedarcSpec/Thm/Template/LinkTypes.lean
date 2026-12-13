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
  CedarcSpec.Thm.Template.LinkTypes — the link types table of a template
  (`linkTypes`) and the uid validity of the slots decide `linkValid`
  (`linkTypes_iff`).

  `linkValidWith` reads the slot uids through their validity and their entity
  types only (`linkValidWith_congr`), and `typeCandidates` holds a valid uid of
  every type that has one (`typeCandidate_of_valid`). So a link with valid slot
  uids passes `linkValid` iff some environment over `typeCandidates` with the
  same slot types does, which is what the table lists.

  Not a `module`: it uses the lemmas of `Thm/Template/HasValidLink.lean`.
-/
import CedarcSpec.Thm.Template.HasValidLink

open Cedarx

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation Cedar.Data

theorem mapM_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.mapM_cons]
    rw [h a (by simp), mapM_congr_mem (fun x hx => h x (by simp [hx]))]

theorem mapM_some_of_isSome {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → ∃ bs, l.mapM f = some bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (by simp))
    obtain ⟨bs, hbs⟩ := mapM_some_of_isSome (l := l) (fun x hx => h x (by simp [hx]))
    exact ⟨b :: bs, by simp [List.mapM_cons, hb, hbs]⟩

theorem mapM_some_pointwise {α β : Type} {f g : α → Option β} :
    ∀ {l : List α} {bs : List β}, l.mapM f = some bs → l.mapM g = some bs →
      ∀ a ∈ l, f a = g a
  | [], _, _, _, a, ha => by simp at ha
  | x :: l, bs, hf, hg, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hf hg
    obtain ⟨b, hb, bs₁, hbs₁, rfl⟩ := hf
    obtain ⟨b', hb', bs₂, hbs₂, he⟩ := hg
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [hb, hb']
    · exact mapM_some_pointwise hbs₁ hbs₂ a ha

/-- Each slot of the scope is bound in `σ` and in `σ'` to valid uids of the same
    type. -/
def SameSlot (schema : Schema) (σ σ' : SlotEnv) (st : ScopeTemplate) : Prop :=
  ∀ s, scopeSlot st = some s → ∃ u u', σ.find? s = some u ∧ σ'.find? s = some u' ∧
    u.ty = u'.ty ∧ slotUIDValid u schema = true ∧ slotUIDValid u' schema = true

theorem SameSlot.symm {schema : Schema} {σ σ' : SlotEnv} {st : ScopeTemplate}
    (h : SameSlot schema σ σ' st) : SameSlot schema σ' σ st := fun s hs => by
  obtain ⟨u, u', hu, hu', hty, hv, hv'⟩ := h s hs
  exact ⟨u', u, hu', hu, hty.symm, hv', hv⟩

theorem mem_slotIds {e : Effect} {ps rs : ScopeTemplate} {a : ActionScope} {c : Conditions}
    {s : SlotID} (h : s ∈ slotIds ⟨e, .principalScope ps, a, .resourceScope rs, c⟩) :
    scopeSlot ps = some s ∨ scopeSlot rs = some s := by
  simp only [slotIds, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at h
  obtain ⟨x, hx | hx, rfl⟩ := h
  · exact .inl (hx ▸ rfl)
  · exact .inr (hx ▸ rfl)

theorem slotTypes_eq_of_same {e : Effect} {ps rs : ScopeTemplate} {a : ActionScope}
    {c : Conditions} {σ σ' : SlotEnv} {schema : Schema}
    (hp : SameSlot schema σ σ' ps) (hr : SameSlot schema σ σ' rs) :
    slotTypes ⟨e, .principalScope ps, a, .resourceScope rs, c⟩ σ =
      slotTypes ⟨e, .principalScope ps, a, .resourceScope rs, c⟩ σ' := by
  unfold slotTypes
  refine mapM_congr_mem fun s hs => ?_
  rcases mem_slotIds hs with h | h
  · obtain ⟨u, u', hu, hu', hty, -⟩ := hp s h
    simp [hu, hu', hty]
  · obtain ⟨u, u', hu, hu', hty, -⟩ := hr s h
    simp [hu, hu', hty]

theorem slotTypes_some {e : Effect} {ps rs : ScopeTemplate} {a : ActionScope}
    {c : Conditions} {σ : SlotEnv} {schema : Schema}
    (h : slotsValid ⟨e, .principalScope ps, a, .resourceScope rs, c⟩ σ schema = true) :
    ∃ ts, slotTypes ⟨e, .principalScope ps, a, .resourceScope rs, c⟩ σ = some ts := by
  simp only [slotsValid, Bool.and_eq_true] at h
  unfold slotTypes
  refine mapM_some_of_isSome fun s hs => ?_
  rcases mem_slotIds hs with hs | hs
  · obtain ⟨u, hu, -⟩ := slot_of_valid h.1 s hs
    simp [hu]
  · obtain ⟨u, hu, -⟩ := slot_of_valid h.2 s hs
    simp [hu]

/-- Two valid slot environments with the same slot types bind each slot to valid
    uids of the same type. -/
theorem same_of_slotTypes {e : Effect} {ps rs : ScopeTemplate} {a : ActionScope}
    {c : Conditions} {σ σ' : SlotEnv} {schema : Schema}
    (hv : slotsValid ⟨e, .principalScope ps, a, .resourceScope rs, c⟩ σ schema = true)
    (hv' : slotsValid ⟨e, .principalScope ps, a, .resourceScope rs, c⟩ σ' schema = true)
    (ht : slotTypes ⟨e, .principalScope ps, a, .resourceScope rs, c⟩ σ =
      slotTypes ⟨e, .principalScope ps, a, .resourceScope rs, c⟩ σ') :
    SameSlot schema σ σ' ps ∧ SameSlot schema σ σ' rs := by
  obtain ⟨ts, hts⟩ := slotTypes_some hv
  have hpt := mapM_some_pointwise hts (ht ▸ hts)
  have hv₀ := hv
  have hv₀' := hv'
  simp only [slotsValid, Bool.and_eq_true] at hv₀ hv₀'
  have one : ∀ st, scopeSlotValid σ schema st = true → scopeSlotValid σ' schema st = true →
      (∀ s, scopeSlot st = some s →
        s ∈ slotIds ⟨e, .principalScope ps, a, .resourceScope rs, c⟩) →
      SameSlot schema σ σ' st := fun st h h' hmem s hs => by
    obtain ⟨u, hu, hvu⟩ := slot_of_valid h s hs
    obtain ⟨u', hu', hvu'⟩ := slot_of_valid h' s hs
    have := hpt s (hmem s hs)
    simp only [hu, hu', Option.map_some, Option.some.injEq] at this
    exact ⟨u, u', hu, hu', this, hvu, hvu'⟩
  refine ⟨one ps hv₀.1 hv₀'.1 fun s hs => ?_, one rs hv₀.2 hv₀'.2 fun s hs => ?_⟩
  · simp only [slotIds, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id]
    exact ⟨_, .inl rfl, hs⟩
  · simp only [slotIds, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id]
    exact ⟨_, .inr rfl, hs⟩

/-- `eraseDupsBy` on entity types keeps, of every element, one of the same type. -/
theorem eraseDupsBy_ty : ∀ (l : List EntityUID) (c : EntityUID), c ∈ l →
    ∃ r ∈ l.eraseDupsBy (fun a b => a.ty == b.ty), r ∈ l ∧ r.ty = c.ty
  | [], c, h => by simp at h
  | a :: xs, c, h => by
    rw [List.eraseDupsBy_cons]
    by_cases hc : c.ty = a.ty
    · exact ⟨a, by simp, by simp, hc.symm⟩
    · have hc' : c ∈ xs := by
        rcases List.mem_cons.1 h with rfl | h
        · exact absurd rfl hc
        · exact h
      have hf : c ∈ xs.filter (fun b => decide ((b.ty == a.ty) = false)) := by
        simp [hc', hc]
      obtain ⟨r, hr, hrl, hty⟩ := eraseDupsBy_ty _ c hf
      exact ⟨r, List.mem_cons_of_mem _ hr, List.mem_cons_of_mem _ (List.mem_filter.1 hrl).1, hty⟩
termination_by l => l.length
decreasing_by simp only [List.length_cons]; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Every valid slot uid has a valid uid of the same type in `typeCandidates`. -/
theorem typeCandidate_of_valid {u : EntityUID} {schema : Schema}
    (h : slotUIDValid u schema = true) :
    ∃ c ∈ typeCandidates schema, c.ty = u.ty ∧ slotUIDValid c schema = true := by
  obtain ⟨c₀, hc₀, hty₀, hv₀⟩ := candidate_of_valid h
  obtain ⟨r, hr, hrl, hty⟩ :=
    eraseDupsBy_ty ((slotCandidates schema).filter (slotUIDValid · schema)) c₀
      (List.mem_filter.2 ⟨hc₀, hv₀⟩)
  exact ⟨r, hr, hty.trans hty₀, (List.mem_filter.1 hrl).2⟩

theorem mem_linkTypes {t : Template} {schema : Schema} {ts : List EntityType} :
    ts ∈ linkTypes t schema ↔ ∃ σ ∈ candidateEnvs t (typeCandidates schema),
      linkValidWith (templateInfo t schema) t σ schema = true ∧ slotTypes t σ = some ts := by
  unfold linkTypes linkTypesWith
  simp only [List.mem_filterMap]
  refine exists_congr fun σ => and_congr_right fun _ => ?_
  by_cases h : linkValidWith (templateInfo t schema) t σ schema = true <;> simp [h]

/-- The link types table and the uid validity of the slots decide `linkValid`. -/
theorem linkTypes_iff (t : Template) (σ : SlotEnv) (schema : Schema) :
    linkTypeCheck (linkTypes t schema) t σ schema = true ↔ linkValid t σ schema = true := by
  obtain ⟨e, ⟨ps⟩, a, ⟨rs⟩, c⟩ := t
  constructor
  · intro h
    unfold linkTypeCheck at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hsv, h⟩ := h
    cases hst : slotTypes ⟨e, .principalScope ps, a, .resourceScope rs, c⟩ σ with
    | none => rw [hst] at h; cases h
    | some ts =>
      rw [hst] at h
      have hmem : ts ∈ linkTypes ⟨e, .principalScope ps, a, .resourceScope rs, c⟩ schema := by
        simpa using h
      obtain ⟨σ₀, -, hv₀, hst₀⟩ := mem_linkTypes.1 hmem
      have hsv₀ : slotsValid ⟨e, .principalScope ps, a, .resourceScope rs, c⟩ σ₀ schema = true := by
        unfold linkValidWith at hv₀
        simp only [Bool.and_eq_true] at hv₀
        exact hv₀.1.2
      obtain ⟨hp, hr⟩ := same_of_slotTypes hsv₀ hsv (hst₀.trans hst.symm)
      exact linkValidWith_congr (failEnvs_sub _ schema) rfl rfl hp hr hv₀
  · intro hσ
    have hsv : slotsValid ⟨e, .principalScope ps, a, .resourceScope rs, c⟩ σ schema = true := by
      unfold linkValid linkValidWith at hσ
      simp only [Bool.and_eq_true] at hσ
      exact hσ.1.2
    obtain ⟨ts, hts⟩ := slotTypes_some hsv
    unfold linkTypeCheck
    rw [hsv, hts]
    simp only [Bool.true_and, List.contains_iff_mem]
    have key : ∀ σ₀ ∈ candidateEnvs ⟨e, .principalScope ps, a, .resourceScope rs, c⟩
        (typeCandidates schema), SameSlot schema σ σ₀ ps → SameSlot schema σ σ₀ rs →
        ts ∈ linkTypes ⟨e, .principalScope ps, a, .resourceScope rs, c⟩ schema :=
      fun σ₀ hmem hp hr => mem_linkTypes.2 ⟨σ₀, hmem,
        linkValidWith_congr (failEnvs_sub _ schema) rfl rfl hp hr hσ,
        (slotTypes_eq_of_same hp.symm hr.symm).trans hts⟩
    simp only [slotsValid, Bool.and_eq_true] at hsv
    have hgp := slot_of_valid hsv.1
    have hgr := slot_of_valid hsv.2
    cases hps : scopeSlot ps with
    | none =>
      cases hrs : scopeSlot rs with
      | none =>
        refine key Map.empty (by simp [candidateEnvs, hps, hrs])
          (fun s hs => by simp [hps] at hs) (fun s hs => by simp [hrs] at hs)
      | some s =>
        obtain ⟨u, hu, hv⟩ := hgr s hrs
        obtain ⟨c', hc, hty, hcv⟩ := typeCandidate_of_valid hv
        refine key (Map.make [(s, c')]) (by simp [candidateEnvs, hps, hrs]; exact ⟨c', hc, rfl⟩)
          (fun s' hs' => by simp [hps] at hs') (fun s' hs' => ?_)
        rw [hrs] at hs'; cases hs'
        exact ⟨u, c', hu, find?_make_one s c', hty.symm, hv, hcv⟩
    | some s =>
      obtain ⟨u, hu, hv⟩ := hgp s hps
      obtain ⟨c', hc, hty, hcv⟩ := typeCandidate_of_valid hv
      cases hrs : scopeSlot rs with
      | none =>
        refine key (Map.make [(s, c')]) (by simp [candidateEnvs, hps, hrs]; exact ⟨c', hc, rfl⟩)
          (fun s' hs' => ?_) (fun s' hs' => by simp [hrs] at hs')
        rw [hps] at hs'; cases hs'
        exact ⟨u, c', hu, find?_make_one s c', hty.symm, hv, hcv⟩
      | some s' =>
        obtain ⟨u', hu', hv'⟩ := hgr s' hrs
        obtain ⟨c'', hc', hty', hcv'⟩ := typeCandidate_of_valid hv'
        obtain ⟨h₁, h₂⟩ := find?_make_two s s' c' c''
        refine key (Map.make [(s, c'), (s', c'')])
          (by simp [candidateEnvs, hps, hrs]; exact ⟨c', hc, c'', hc', rfl⟩)
          (fun x hx => ?_) (fun x hx => ?_)
        · rw [hps] at hx; cases hx
          exact ⟨u, c', hu, h₁, hty.symm, hv, hcv⟩
        · rw [hrs] at hx; cases hx
          by_cases hss : s = s'
          · subst hss
            rw [hu] at hu'; cases hu'
            simp only [↓reduceIte] at h₂
            exact ⟨u, c', hu, h₂, hty.symm, hv, hcv⟩
          · simp only [hss, ↓reduceIte] at h₂
            exact ⟨u', c'', hu', h₂, hty'.symm, hv', hcv'⟩

/-- The link types table and the uid validity of the slots decide whether the
    linked policy passes `validatePolicy`. -/
theorem linkTypes_iff_validate {schema : Schema} {t : Template} {id : PolicyID} {σ : SlotEnv}
    {p : Policy} (hp : t.link? id σ = .ok p) :
    linkTypeCheck (linkTypes t schema) t σ schema = true ↔ validatePolicy p schema = .ok () := by
  rw [linkTypes_iff]
  exact linkValid_ok_iff hp

end Cedarc.Proof
