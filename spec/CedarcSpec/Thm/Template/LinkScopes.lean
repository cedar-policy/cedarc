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
  CedarcSpec.Thm.Template.LinkScopes — what `Template.link?` does to the scopes
  of a template. `ScopeTemplate.link?` is not public in `Cedar/Spec/Template.lean`,
  so this file is a `module` with `import all Cedar.Spec.Template`;
  `Thm/Template/Link.lean`, which needs Cedar's non-module theorems, uses
  `link_scopes` from here.
-/
module

public import CedarcSpec.Exec.Template
import all Cedar.Spec.Template
import all CedarcSpec.Exec.Template
import all Cedar.Data.Map

namespace Cedarc.Proof
open Cedar.Spec

/-- The scope `s` of a link of the scope template `st` in `σ`: a scope without a slot
    is kept, a slot is replaced by its uid in `σ`. -/
public inductive ScopeLink (σ : SlotEnv) : ScopeTemplate → Scope → Prop
  | any : ScopeLink σ .any .any
  | eqUID (u : EntityUID) : ScopeLink σ (.eq (.entityUID u)) (.eq u)
  | memUID (u : EntityUID) : ScopeLink σ (.mem (.entityUID u)) (.mem u)
  | is (ety : EntityType) : ScopeLink σ (.is ety) (.is ety)
  | isMemUID (ety : EntityType) (u : EntityUID) : ScopeLink σ (.isMem ety (.entityUID u)) (.isMem ety u)
  | eqSlot {x : SlotID} {u : EntityUID} : σ.find? x = some u → ScopeLink σ (.eq (.slot x)) (.eq u)
  | memSlot {x : SlotID} {u : EntityUID} : σ.find? x = some u → ScopeLink σ (.mem (.slot x)) (.mem u)
  | isMemSlot (ety : EntityType) {x : SlotID} {u : EntityUID} :
      σ.find? x = some u → ScopeLink σ (.isMem ety (.slot x)) (.isMem ety u)

theorem scope_link {σ : SlotEnv} {st : ScopeTemplate} {s : Scope}
    (h : ScopeTemplate.link? σ st = .ok s) : ScopeLink σ st s := by
  cases st with
  | any => cases h; exact .any
  | is ety => cases h; exact .is ety
  | eq e | mem e | isMem ety e =>
    cases e with
    | entityUID u =>
      simp only [ScopeTemplate.link?, EntityUIDOrSlot.link?, bind, Except.bind] at h
      cases h
      first | exact .eqUID u | exact .memUID u | exact .isMemUID ety u
    | slot x =>
      simp only [ScopeTemplate.link?, EntityUIDOrSlot.link?, Cedar.Data.Map.findOrErr,
        bind, Except.bind] at h
      cases hf : σ.find? x with
      | none => simp [hf] at h
      | some u =>
        simp only [hf, Except.ok.injEq] at h
        subst h
        first | exact .eqSlot hf | exact .memSlot hf | exact .isMemSlot ety hf

/-- A link has the template's effect, action scope and condition, and scopes that are
    links of the template's scopes. -/
public theorem link_scopes {t : Template} {id : PolicyID} {σ : SlotEnv} {p : Policy}
    (hp : t.link? id σ = .ok p) :
    ∃ ps rs ps' rs', t.principalScope = .principalScope ps ∧ t.resourceScope = .resourceScope rs ∧
      p.principalScope = .principalScope ps' ∧ p.resourceScope = .resourceScope rs' ∧
      p.actionScope = t.actionScope ∧ p.condition = t.condition ∧ p.id = id ∧
      ScopeLink σ ps ps' ∧ ScopeLink σ rs rs' := by
  obtain ⟨e, ⟨ps⟩, a, ⟨rs⟩, c⟩ := t
  simp only [Template.link?, PrincipalScopeTemplate.link?, ResourceScopeTemplate.link?,
    bind, Except.bind] at hp
  cases hps : ScopeTemplate.link? σ ps with
  | error => simp [hps] at hp
  | ok ps' =>
    cases hrs : ScopeTemplate.link? σ rs with
    | error => simp [hps, hrs] at hp
    | ok rs' =>
      simp only [hps, hrs, Except.ok.injEq] at hp
      subst hp
      exact ⟨ps, rs, ps', rs', rfl, rfl, rfl, rfl, rfl, rfl, rfl, scope_link hps, scope_link hrs⟩

theorem scope_link_ok {σ : SlotEnv} (st : ScopeTemplate)
    (h : ∀ s, scopeSlot st = some s → (σ.find? s).isSome) :
    ∃ s', ScopeTemplate.link? σ st = .ok s' := by
  have hs : ∀ x, scopeSlot st = some x → ∃ u, Cedar.Data.Map.findOrErr σ x
      s!"missing binding for slot {x}" = .ok u := by
    intro x hx
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (h x hx)
    exact ⟨u, by simp [Cedar.Data.Map.findOrErr, hu]⟩
  cases st with
  | any => exact ⟨_, rfl⟩
  | is => exact ⟨_, rfl⟩
  | eq e | mem e | isMem ety e =>
    cases e with
    | entityUID u => exact ⟨_, rfl⟩
    | slot x =>
      obtain ⟨u, hu⟩ := hs x rfl
      simp only [ScopeTemplate.link?, EntityUIDOrSlot.link?, hu, bind, Except.bind]
      exact ⟨_, rfl⟩

/-- A template links with every slot environment that binds its slots. -/
public theorem link_ok_of_bound {t : Template} (id : PolicyID) {σ : SlotEnv} {ps rs : ScopeTemplate}
    (htp : t.principalScope = .principalScope ps) (htr : t.resourceScope = .resourceScope rs)
    (hp : ∀ s, scopeSlot ps = some s → (σ.find? s).isSome)
    (hr : ∀ s, scopeSlot rs = some s → (σ.find? s).isSome) :
    ∃ p, t.link? id σ = .ok p := by
  obtain ⟨ps', hps⟩ := scope_link_ok ps hp
  obtain ⟨rs', hrs⟩ := scope_link_ok rs hr
  obtain ⟨e, pst, a, rst, c⟩ := t
  cases htp; cases htr
  simp only [Template.link?, PrincipalScopeTemplate.link?, ResourceScopeTemplate.link?,
    hps, hrs, bind, Except.bind]
  exact ⟨_, rfl⟩

/-- A link has the template's effect. -/
public theorem link_effect {t : Template} {id : PolicyID} {σ : SlotEnv} {p : Policy}
    (hp : t.link? id σ = .ok p) : p.effect = t.effect := by
  obtain ⟨e, ⟨ps⟩, a, ⟨rs⟩, c⟩ := t
  simp only [Template.link?, PrincipalScopeTemplate.link?, ResourceScopeTemplate.link?,
    bind, Except.bind] at hp
  cases hps : ScopeTemplate.link? σ ps with
  | error => simp [hps] at hp
  | ok ps' =>
    cases hrs : ScopeTemplate.link? σ rs with
    | error => simp [hps, hrs] at hp
    | ok rs' =>
      simp only [hps, hrs, Except.ok.injEq] at hp
      subst hp
      rfl

end Cedarc.Proof
