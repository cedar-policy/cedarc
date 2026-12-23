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
  The eid lists `compileSchema` writes are strictly increasing (`Exec/SchemaCheck.lean`).

  * `compileSchema_eids_sorted`: when the schema has an environment, the eids of every entity
    node and of every entity type entry of `compileSchema s` are strictly increasing in Lean's
    order on `String`. An entity node of type `t` lists `eidsOf s t`: the eids of an enum type
    (`Set.toList` of a well-formed set) or the eids of the actions of type `t` (in the order of
    the well-formed map `s.acts`); in an environment no type is both
    (`ActionSchema.validateWellFormed`). Without an environment `validateWellFormed` checks
    nothing, and the lists can be in any order.

  The cedarx decoder `schema::decode_schema` rejects a compiled schema with an eid list that is not
  strictly increasing, and the kernel searches each list by bisection (`schema::eid_in_sorted`).
  The conclusion of `compileSchema_eids_sorted` is the hypothesis `hs` of
  `decode_schema_enc_complete` (`cedarx/verif`, `KernelProofs/SchemaDecode.lean`), under which the
  decoder accepts the bytes of `compileSchemaArtifact`; `decode_schema_complete`
  (`KernelProofs/CheckedEndToEnd.lean`) obtains it from a request environment of the schema.
-/
import CedarcSpec.Exec.SchemaCheck
import CedarcSpec.Thm.SchemaCheck
import CedarcSpec.Thm.InsertActions
import Cedar.Thm.Data.Map
import Cedar.Thm.Data.Set
import Cedar.Thm.Data.List
import Cedar.Thm.Validation.EnvironmentValidation

namespace Cedarc.Schema.Thm
open Cedar.Spec Cedar.Validation Cedar.Data Cedarc.Schema

/-- The eids of `e` are strictly increasing. -/
def EidsSorted : Eids → Prop
  | .any => True
  | .oneOf es => es.Pairwise (· < ·)

/-! ### The entity nodes list `eidsOf` -/

/-- Every entity node of `ns` lists the eids `eidsOf s` gives its type. -/
def EntInv (s : Schema) (ns : Array Node) : Prop :=
  ∀ (i : Nat) (t : EntityType) (e : Eids), ns[i]? = some (.entity t e) → e = eidsOf s t

theorem EntInv.push {s : Schema} {ns : Array Node} {n : Node} (h : EntInv s ns)
    (hn : ∀ t e, n = .entity t e → e = eidsOf s t) : EntInv s (ns.push n) := by
  intro i t e hi
  rw [Array.getElem?_push] at hi
  split at hi
  · exact hn t e (Option.some.inj hi)
  · exact h i t e hi

theorem intern_inv {s : Schema} {t : Tbl} {n : Node} (h : EntInv s t.nodes)
    (hn : ∀ ty e, n = .entity ty e → e = eidsOf s ty) : EntInv s (intern t n).1.nodes := by
  have hp : EntInv s (push t n).1.nodes := by
    show EntInv s (t.nodes.push n)
    exact h.push hn
  unfold intern
  split
  · split
    · exact h
    · exact hp
  · exact hp

theorem compileFields_inv_of {s : Schema} {d : Nat}
    (hT : ∀ ns t r, EntInv s ns.nodes → compileType s ns d t = .ok r → EntInv s r.1.nodes) :
    ∀ l ns r, EntInv s ns.nodes → compileFields s ns d l = .ok r → EntInv s r.1.nodes
  | [], ns, r, hI, h => by
    simp only [compileFields, Except.ok.injEq] at h
    subst h; exact hI
  | (k, q) :: l, ns, r, hI, h => by
    simp only [compileFields, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r₁ h₁
      split at h
      · cases h
      · rename_i r₂ h₂
        simp only [Except.ok.injEq] at h
        subst h
        exact compileFields_inv_of hT l r₁.1 r₂ (hT ns q.getType r₁ hI h₁) h₂

theorem compileType_inv {s : Schema} :
    ∀ d ns t r, EntInv s ns.nodes → compileType s ns d t = .ok r → EntInv s r.1.nodes
  | 0, ns, t, r, _, h => by simp [compileType] at h
  | d + 1, ns, t, r, hI, h => by
    have leaf : ∀ (n : Node), (∀ ty e, n = .entity ty e → e = eidsOf s ty) → r = intern ns n →
        EntInv s r.1.nodes := by
      rintro n hn rfl; exact intern_inv hI hn
    cases t with
    | bool b =>
      cases b <;> simp only [compileType, Except.ok.injEq] at h <;>
        exact leaf _ (by intro _ _ h; cases h) h.symm
    | int =>
      simp only [compileType, Except.ok.injEq] at h
      exact leaf _ (by intro _ _ h; cases h) h.symm
    | string =>
      simp only [compileType, Except.ok.injEq] at h
      exact leaf _ (by intro _ _ h; cases h) h.symm
    | entity ety =>
      simp only [compileType, Except.ok.injEq] at h
      exact leaf _ (by intro _ _ h; cases h; rfl) h.symm
    | ext x =>
      cases x <;> simp only [compileType, Except.ok.injEq] at h <;>
        exact leaf _ (by intro _ _ h; cases h) h.symm
    | set t =>
      simp only [compileType, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i r₁ h₁
        simp only [Except.ok.injEq] at h
        subst h
        exact intern_inv (compileType_inv d ns t r₁ hI h₁) (by intro _ _ h; cases h)
    | record rty =>
      simp only [compileType, bind, Except.bind] at h
      split at h
      · split at h
        · cases h
        · rename_i r₁ h₁
          simp only [Except.ok.injEq] at h
          subst h
          exact intern_inv (compileFields_inv_of (fun ns t r hI h => compileType_inv d ns t r hI h)
            rty.toList ns r₁ hI h₁) (by intro _ _ h; cases h)
      · cases h

theorem entityNodes_inv (s : Schema) : ∀ (ns : Tbl) (ts : List EntityType),
    EntInv s ns.nodes → EntInv s (entityNodes s ns ts).1.nodes
  | ns, [], hI => hI
  | ns, t :: ts, hI => by
    simp only [entityNodes]
    exact entityNodes_inv s _ ts (intern_inv hI (by intro _ _ h; cases h; rfl))

theorem compileEntry_inv {s : Schema} {ns : Tbl} {ety : EntityType} {e : EntitySchemaEntry}
    {r : Tbl × EntityEntry} (hI : EntInv s ns.nodes) (h : compileEntry s ns ety e = .ok r) :
    EntInv s r.1.nodes := by
  simp only [compileEntry, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r₁ h₁
    have i₁ := compileType_inv _ _ _ _ hI h₁
    have i₂ := entityNodes_inv s r₁.1 e.ancestors.toList i₁
    split at h
    · cases h
    · rename_i r₃ h₃
      simp only [Except.ok.injEq] at h
      subst h
      revert h₃
      cases e.tags? with
      | some t =>
        simp only [compileTags, bind, Except.bind]
        intro h₃
        split at h₃
        · cases h₃
        · rename_i r₄ h₄
          simp only [pure, Except.pure, Except.ok.injEq] at h₃
          subst h₃
          exact compileType_inv _ _ _ _ i₂ h₄
      | none =>
        simp only [compileTags, pure, Except.pure, Except.ok.injEq]
        rintro rfl
        exact i₂

theorem compileAction_inv {s : Schema} {ns : Tbl} {u : EntityUID} {a : ActionSchemaEntry}
    {r : Tbl × ActionEntry} (hI : EntInv s ns.nodes) (h : compileAction s ns u a = .ok r) :
    EntInv s r.1.nodes := by
  simp only [compileAction, bind, Except.bind] at h
  have i₁ := entityNodes_inv s ns a.appliesToPrincipal.toList hI
  have i₂ := entityNodes_inv s _ a.appliesToResource.toList i₁
  split at h
  · cases h
  · rename_i r₃ h₃
    have i₃ := compileType_inv _ _ _ _ i₂ h₃
    split at h
    · simp only [Except.ok.injEq] at h
      subst h
      exact i₃
    · cases h

theorem compileEntries_inv (s : Schema) : ∀ (ns : Tbl) (l : List (EntityType × EntitySchemaEntry))
    (r : Tbl × List EntityEntry), EntInv s ns.nodes → compileEntries s ns l = .ok r →
    EntInv s r.1.nodes
  | ns, [], r, hI, h => by
    simp only [compileEntries, Except.ok.injEq] at h
    subst h; exact hI
  | ns, (ety, e) :: l, r, hI, h => by
    simp only [compileEntries, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r₁ h₁
      split at h
      · cases h
      · rename_i r₂ h₂
        simp only [Except.ok.injEq] at h
        subst h
        exact compileEntries_inv s _ l r₂ (compileEntry_inv hI h₁) h₂

theorem compileActions_inv (s : Schema) : ∀ (ns : Tbl) (l : List (EntityUID × ActionSchemaEntry))
    (r : Tbl × List ActionEntry), EntInv s ns.nodes → compileActions s ns l = .ok r →
    EntInv s r.1.nodes
  | ns, [], r, hI, h => by
    simp only [compileActions, Except.ok.injEq] at h
    subst h; exact hI
  | ns, (u, a) :: l, r, hI, h => by
    simp only [compileActions, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r₁ h₁
      split at h
      · cases h
      · rename_i r₂ h₂
        simp only [Except.ok.injEq] at h
        subst h
        exact compileActions_inv s _ l r₂ (compileAction_inv hI h₁) h₂

/-- Every entity node of `compileSchema s` lists `eidsOf s` of its type. -/
theorem compileSchema_entInv {s : Schema} {cs : CompiledSchema} (h : compileSchema s = .ok cs) :
    EntInv s cs.nodes := by
  simp only [compileSchema, compileTables, bind, Except.bind, Except.mapError] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i r₁ h₁
      split at h
      · cases h
      · rename_i r₂ h₂
        simp only [Except.ok.injEq] at h
        subst h
        have i₀ : EntInv s ({} : Tbl).nodes := by
          intro i t e hi; simp at hi
        exact compileActions_inv s _ _ _ (compileEntries_inv s _ _ _ i₀ h₁) h₂

/-! ### The eids are sorted -/

theorem sortedBy_pairwise' {α β} [LT β] [StrictLT β] {f : α → β} :
    ∀ {l : List α}, l.SortedBy f → l.Pairwise (fun a b => f a < f b)
  | [], _ => List.Pairwise.nil
  | _ :: _, h =>
    List.Pairwise.cons (fun y hy => List.sortedBy_implies_head_lt_tail h y hy)
      (sortedBy_pairwise' (List.tail_sortedBy h))

/-- The eids of a well-formed set are strictly increasing. -/
theorem set_toList_pairwise {es : Set String} (h : es.WellFormed) : es.toList.Pairwise (· < ·) :=
  sortedBy_pairwise' ((Set.wf_iff_sorted es).mp h)

/-- In an environment, `eidsOf` lists strictly increasing eids. -/
theorem eidsOf_sorted {s : Schema} {env : TypeEnv} (hwf : env.WellFormed)
    (hets : env.ets = s.ets) (hacts : env.acts = s.acts) (t : EntityType) :
    EidsSorted (eidsOf s t) := by
  have hwfA : Map.WellFormed s.acts := hacts ▸ hwf.2.1.1
  cases hf : s.ets.find? t with
  | none =>
    simp only [eidsOf, hf, List.nil_append, EidsSorted]
    have hs : (s.acts.toList.filterMap fun (x : EntityUID × ActionSchemaEntry) =>
        if x.1.ty == t then some x.1.eid else none).SortedBy
        (fun e => (⟨t, e⟩ : EntityUID)) := by
      apply List.filterMap_sortedBy _ (Map.wf_iff_sorted.mp hwfA)
      rintro ⟨u, a⟩ y hy
      simp only at hy
      split at hy
      · rename_i hty
        cases hy
        have : u.ty = t := by simpa using hty
        cases u; simp_all
      · cases hy
    have hp := sortedBy_pairwise' hs
    refine hp.imp ?_
    intro a b hab
    have : EntityUID.lt ⟨t, a⟩ ⟨t, b⟩ = true := hab
    simp only [EntityUID.lt, decide_eq_true_eq] at this
    rcases this with h | ⟨-, h⟩
    · exact absurd h (StrictLT.irreflexive t)
    · exact h
  | some entry =>
    cases entry with
    | standard _ => simp [eidsOf, hf, EidsSorted]
    | enum es =>
      simp only [eidsOf, hf, EidsSorted]
      have hnone : (s.acts.toList.filterMap fun (x : EntityUID × ActionSchemaEntry) =>
          if x.1.ty == t then some x.1.eid else none) = [] := by
        rw [List.filterMap_eq_nil_iff]
        rintro ⟨u, a⟩ hmem
        simp only
        split
        · rename_i hty
          exfalso
          have hty : u.ty = t := by simpa using hty
          have hc : env.acts.contains u = true := by
            rw [hacts]
            exact Map.contains_iff_some_find?.mpr ⟨_, (Map.in_list_iff_find?_some hwfA).mp hmem⟩
          apply hwf.2.1.2.2.1 u hc
          rw [hets, hty]
          exact Map.contains_iff_some_find?.mpr ⟨_, hf⟩
        · rfl
      rw [hnone, List.append_nil]
      have he := hwf.1.2 t (.enum es) (by rw [hets]; exact hf)
      exact set_toList_pairwise he.1

/-- **The eid lists of `compileSchema` are sorted.** When the schema has an environment, the
    eids of every entity node and of every entity type entry of `compileSchema s` are strictly
    increasing in Lean's order on `String`. -/
theorem compileSchema_eids_sorted {s : Schema} {cs : CompiledSchema}
    (hcs : compileSchema s = .ok cs) {env : TypeEnv} (henv : env ∈ s.environments) :
    (∀ (i : Nat) (t : EntityType) (e : Eids), cs.nodes[i]? = some (.entity t e) → EidsSorted e) ∧
    (∀ x ∈ cs.ets, EidsSorted x.eids) := by
  obtain ⟨hwfS, hE, -⟩ := compileSchema_ok hcs
  unfold Schema.validateWellFormed at hwfS
  have hok := (forM_ok_iff _ _).mp hwfS env henv
  have hwf := Cedar.Thm.env_validate_well_formed_is_sound hok
  obtain ⟨hets, hacts, -⟩ := Cedar.Thm.mem_environments henv
  refine ⟨?_, ?_⟩
  · intro i t e hi
    rw [compileSchema_entInv hcs i t e hi]
    exact eidsOf_sorted hwf hets hacts t
  · intro x hx
    obtain ⟨p, hmem, hr⟩ := forall₂_mem hE hx
    rw [hr.2.1]
    cases hp : p.2 with
    | standard _ => simp [eidsOfEntry, EidsSorted]
    | enum es =>
      simp only [eidsOfEntry, EidsSorted]
      have hwfE : Map.WellFormed s.ets := hets ▸ hwf.1.1
      have hfind : s.ets.find? p.1 = some (.enum es) := by
        rw [← hp]; exact (Map.in_list_iff_find?_some hwfE).mp hmem
      exact set_toList_pairwise (hwf.1.2 p.1 (.enum es) (by rw [hets]; exact hfind)).1

end Cedarc.Schema.Thm
