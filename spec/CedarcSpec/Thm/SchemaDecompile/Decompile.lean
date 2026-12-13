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
  CedarcSpec.Thm.SchemaDecompile.Decompile — lemmas of `Thm/SchemaDecompile.lean`: what a
  node denotes (`Den`, `Thm/SchemaCheck.lean`) is what `decType` returns for it, and the
  entries of `compileSchema` are read back into the entries of the schema.
-/
import CedarcSpec.Exec.SchemaDecompile
import CedarcSpec.Thm.SchemaCheck

namespace Cedarc.Schema.Thm.Decompile
open Cedar.Spec Cedar.Validation Cedar.Data Cedarc.Schema Cedarc.Schema.Thm

theorem set_eta {α} (a : Set α) : Set.mk a.toList = a := by cases a; rfl

theorem qualified_eta (q : QualifiedType) :
    (if q.isRequired then Qualified.required q.getType else Qualified.optional q.getType) = q := by
  cases q <;> rfl

theorem decFields_of {ns : Array Node} {d i : Nat} :
    ∀ {fs : List (Attr × Bool × Nat)} {rl : List (Attr × QualifiedType)},
    fs.length = rl.length →
    (∀ p ∈ fs.zip rl, p.1.1 = p.2.1 ∧ p.1.2.1 = p.2.2.isRequired ∧ p.1.2.2 < i) →
    (∀ p ∈ fs.zip rl, decType ns d p.1.2.2 = .ok p.2.2.getType) →
    decFields ns d i fs = .ok rl
  | [], [], _, _, _ => by simp [decFields]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | (k, r, j) :: fs, (k', q) :: rl, hl, hb, hd => by
    have hl' : fs.length = rl.length := by simpa using hl
    have h0 := hb ((k, r, j), (k', q)) (by simp)
    have h1 := hd ((k, r, j), (k', q)) (by simp)
    simp only at h0 h1
    obtain ⟨rfl, rfl, hj⟩ := h0
    have ih := decFields_of (ns := ns) (d := d) (i := i) hl'
      (fun p hp => hb p (List.mem_cons_of_mem _ hp))
      (fun p hp => hd p (List.mem_cons_of_mem _ hp))
    simp only [decFields, hj, ↓reduceIte, h1, ih, bind, Except.bind, qualified_eta]

theorem decType_of_den {s : Schema} {ns : Array Node} {i : Nat} {t : CedarType}
    (h : Den s ns i t) : ∀ d, i < d → decType ns d i = .ok t := by
  induction h with
  | boolAny h => intro d hd; obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩; simp [decType, h]
  | boolTrue h => intro d hd; obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩; simp [decType, h]
  | boolFalse h => intro d hd; obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩; simp [decType, h]
  | long h => intro d hd; obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩; simp [decType, h]
  | string h => intro d hd; obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩; simp [decType, h]
  | entity h => intro d hd; obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩; simp [decType, h]
  | decimal h => intro d hd; obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩; simp [decType, h]
  | datetime h => intro d hd; obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩; simp [decType, h]
  | duration h => intro d hd; obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩; simp [decType, h]
  | ipaddr h => intro d hd; obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩; simp [decType, h]
  | @set i j t h hj _ ih =>
    intro d hd
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have := ih d (by omega)
    simp [decType, h, hj, this, bind, Except.bind]
  | @record i fs rty h _ hl hb _ ih =>
    intro d hd
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have hf : decFields ns d i fs = .ok rty.toList :=
      decFields_of hl (fun p hp => (hb p hp)) (fun p hp => ih p hp d (by have := (hb p hp).2.2; omega))
    cases rty
    simp only [Map.toList] at hf
    simp [decType, h, hf, bind, Except.bind]

theorem decRecord_of {s : Schema} {ns : Array Node} {i : Nat} {rty : RecordType}
    (h : Den s ns i (.record rty)) : decRecord ns i = .ok rty := by
  simp [decRecord, decompileType, decType_of_den h (i + 1) (by omega)]

theorem entitiesOf_of {s : Schema} {ns : Array Node} :
    ∀ {is : List Nat} {ts : List EntityType}, EntNodes s ns is ts → entitiesOf ns is = .ok ts
  | _, _, .nil => by simp [entitiesOf]
  | _, _, .cons (a := i) (b := t) h hr => by
    have ih := entitiesOf_of hr
    simp [entitiesOf, entityOf, h, ih, bind, Except.bind]

theorem decTags_of {s : Schema} {ns : Array Node} {x : Option Nat} {t : Option CedarType}
    (h : TagsRel s ns x t) : decTags ns x = .ok t := by
  cases x <;> cases t <;> simp [TagsRel] at h
  · simp [decTags]
  · rename_i i t
    simp [decTags, decompileType, decType_of_den h (i + 1) (by omega), bind, Except.bind]

theorem decEntry_of {s : Schema} {ns : Array Node} {x : EntityEntry} {p : EntityType × EntitySchemaEntry}
    (h : EntryRel s ns x p) : decEntry ns x = .ok p := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨he, hx, ha, hn, ht⟩ := h
  simp only at he hx ha hn ht
  cases p2 with
  | enum es =>
    simp only [eidsOfEntry] at hx
    simp [decEntry, hx, he, set_eta]
  | standard e =>
    simp only [eidsOfEntry] at hx
    have h1 := decRecord_of ha
    have h2 := entitiesOf_of hn
    have h3 := decTags_of ht
    simp only [EntitySchemaEntry.attrs, EntitySchemaEntry.ancestors, EntitySchemaEntry.tags?] at h1 h2 h3
    cases e with
    | mk anc attrs tags =>
      simp [decEntry, hx, he, h1, h2, h3, set_eta, bind, Except.bind]

theorem decAction_of {s : Schema} {ns : Array Node} {x : ActionEntry} {p : EntityUID × ActionSchemaEntry}
    (h : ActRel s ns x p) : decAction ns x = .ok p := by
  obtain ⟨u, a⟩ := p
  obtain ⟨hu, hanc, hp, hr, hc, _⟩ := h
  simp only at hu hanc hp hr hc
  have h1 := entitiesOf_of hp
  have h2 := entitiesOf_of hr
  have h3 := decRecord_of hc
  cases a with
  | mk p r anc ctx =>
    simp only [Set.toList] at *
    simp [decAction, h1, h2, h3, hu, hanc, set_eta, bind, Except.bind]

theorem mapM_of_forall₂ {α β ε} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ (fun x y => f x = .ok y) xs ys → xs.mapM f = .ok ys
  | _, _, .nil => by simp [pure, Except.pure]
  | _, _, .cons h hr => by
    have ih := mapM_of_forall₂ hr
    simp [List.mapM_cons, h, ih, bind, Except.bind, pure, Except.pure]

/-- The schema of the tables of `compileSchema s` is `s`. -/
theorem decompileSchema_compileSchema {s : Schema} {cs : CompiledSchema}
    (h : compileSchema s = .ok cs) : decompileSchema cs = .ok s := by
  obtain ⟨_, he, ha⟩ := compileSchema_ok h
  have h1 := mapM_of_forall₂ (f := decEntry cs.nodes)
    (forall₂_imp (R := EntryRel s cs.nodes) (fun _ _ h => decEntry_of h) he)
  have h2 := mapM_of_forall₂ (f := decAction cs.nodes)
    (forall₂_imp (R := ActRel s cs.nodes) (fun _ _ h => decAction_of h) ha)
  obtain ⟨ets, acts⟩ := s
  cases ets; cases acts
  simp only [Map.toList] at h1 h2
  simp [decompileSchema, h1, h2, bind, Except.bind]

end Cedarc.Schema.Thm.Decompile
