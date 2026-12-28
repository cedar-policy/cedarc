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

import CedarcProofs.RustCompilerCompletenessSchema

/-!
# Completeness of the Rust `cedarc --schema` under a bound on the size of the schema

`rust_cedarc_schema_complete_size` is `rust_cedarc_schema_complete`
(`RustCompilerCompletenessSchema.lean`) with the bound on the size of the compiled schema,
`schemaMeas s ≤ 2^32 - 1`, replaced by a bound on the size of the input schema,
`56 + 2 * schemaSize s ≤ 2^32 - 1` (`SchOk.SchemaFitsS`). Its proof is the following bound.

`schemaMeas_le_schemaSize`: for every schema `s`, the size of the compiled schema
(`schemaMeas s`) is at most `56 + 2 * schemaSize s`, where `schemaSize s` is a size of the
input schema: the sum, over its entity types and actions, of the sizes of their names, eids,
ancestors, attribute, tag and context types and `appliesTo` lists (`entSz`, `actW`).

The bound is linear because `intern` shares equal nodes. Each entity node of the table holds
the eids of its type (`eidsOf`), the enum eids of the type and the eids of the actions of the
type; without sharing, every occurrence of an entity type in the schema would carry these eids.
We show that the table that `compileTables` builds has no two equal nodes (`J.nodup`), so each
entity type has at most one entity node, and the eids of all entity nodes together are at most
the enum eids and the action eids of the schema (`sum_partition`). Every other part of a node,
entry or action is charged to the occurrence of the type, entity type or action in the schema
that produces it.
-/

open Cedar.Spec Cedar.Validation Cedar.Data Cedarc.Schema Cedarx.Packed

namespace CedarcProofs.SchOk

/-! ### The size of the input schema -/

/-- Returns the size of the type `t`, counted up to the depth `d` (`compileType` compiles a type
    with the fuel `maxDepth`; on a type nested at most `d` deep, it is the size of the whole
    type): `6` plus the size of the name for an entity type, `5` plus the size of the element
    for a set, `5` plus, for each attribute, the size of its name, `5` and the size of its type
    for a record, and `1` for the other types. -/
def tySz : Nat → CedarType → Nat
  | 0, _ => 0
  | _ + 1, .entity ety => 6 + strSz (encName ety)
  | d + 1, .set t => 5 + tySz d t
  | d + 1, .record rty => 5 + (rty.toList.map fun x => strSz x.1 + 5 + tySz d x.2.getType).sum
  | _ + 1, .bool _ => 1
  | _ + 1, .int => 1
  | _ + 1, .string => 1
  | _ + 1, .ext _ => 1

/-- Returns the size of a list of entity types: `6` plus the size of the name of each. -/
def entNodesW (ts : List EntityType) : Nat := (ts.map fun t => 6 + strSz (encName t)).sum

/-- Returns the eids that `compileEntry` writes for the entity schema entry `e`. -/
def entryEids (e : EntitySchemaEntry) : Eids :=
  match e with
  | .standard _ => .any
  | .enum es => .oneOf es.toList

/-- Returns the size of the tag type of `e`, `0` if it has none. -/
def tagsW (e : EntitySchemaEntry) : Nat :=
  match e.tags? with
  | some t => tySz maxDepth t
  | none => 0

/-- Returns the size of the entity type `x.1` with its entry `x.2`: its name, its eids, its
    ancestors (each counted with `4 + 6` bytes and its name), its attribute type, its tag type,
    and `13`. -/
def entSz (x : EntityType × EntitySchemaEntry) : Nat :=
  strSz (encName x.1) + eidsSz (entryEids x.2) + 13 + 4 * x.2.ancestors.toList.length +
    entNodesW x.2.ancestors.toList + tySz maxDepth (.record x.2.attrs) + tagsW x.2

/-- Returns the size of the action `x.1` with its entry `x.2`: its UID, its ancestors, its
    principal and resource types (each counted with `4 + 6` bytes and its name), its context
    type, and `20`. -/
def actW (x : EntityUID × ActionSchemaEntry) : Nat :=
  uidSz x.1 + (x.2.ancestors.toList.map uidSz).sum + 20 +
    4 * x.2.appliesToPrincipal.toList.length + entNodesW x.2.appliesToPrincipal.toList +
    4 * x.2.appliesToResource.toList.length + entNodesW x.2.appliesToResource.toList +
    tySz maxDepth (.record x.2.context)

/-- Returns the size of the schema `s`: the sum of `entSz` over its entity types and of `actW`
    over its actions. -/
def schemaSize (s : Schema) : Nat :=
  (s.ets.toList.map entSz).sum + (s.acts.toList.map actW).sum

/-! ### The invariant of the node table -/

/-- The part of the size of the node `n` that is charged to the occurrence that interns it:
    for an entity node, `6` and the size of the name; for another node, its whole size. -/
def hd : Node → Nat
  | .entity t _ => 6 + strSz (encName t)
  | n => nodeSz n

/-- The sum of `hd` over the nodes of the table `t`. -/
def hdSum (t : Tbl) : Nat := (t.nodes.toList.map hd).sum

/-- An entity node of `n`, if any, holds the eids of its type in `s`. -/
def EntOk (s : Schema) (n : Node) : Prop := ∀ ety e, n = .entity ety e → e = eidsOf s ety

/-- The invariant of the tables that `compileTables s` builds: the positions in `idx` are
    positions of equal nodes, every node has a position in `idx`, the children of every node
    are below it, no two nodes are equal, and every entity node holds the eids of its type. -/
structure J (s : Schema) (t : Tbl) : Prop where
  idx : ∀ (n : Node) j, t.idx[n]? = some j → t.nodes[j]? = some n
  mem : ∀ n ∈ t.nodes.toList, ∃ j, t.idx[n]? = some j
  below : Inv t
  nodup : t.nodes.toList.Nodup
  ent : ∀ n ∈ t.nodes.toList, EntOk s n

theorem J_empty (s : Schema) : J s {} where
  idx := by intro n j h; simp at h
  mem := by intro n h; simp at h
  below := by intro k n h; simp at h
  nodup := by simp
  ent := by intro n h; simp at h

theorem push_J {s : Schema} {t : Tbl} {n : Node} (hj : J s t) (hm : n ∉ t.nodes.toList)
    (hb : Cedarc.Schema.Node.below t.nodes.size n = true) (he : EntOk s n) :
    J s (push t n).1 ∧ hdSum (push t n).1 = hdSum t + hd n := by
  refine ⟨⟨?_, ?_, push_inv hj.below hb, ?_, ?_⟩, ?_⟩
  · intro m j h
    simp only [push, Std.HashMap.getElem?_insert] at h ⊢
    split at h
    · rename_i hnm
      have : n = m := by simpa using hnm
      subst this; cases h; simp
    · have h1 := hj.idx m j h
      have hlt : j < t.nodes.size := (Array.getElem?_eq_some_iff.mp h1).1
      simp [Array.getElem?_push, Nat.ne_of_lt hlt, h1]
  · intro m h
    simp only [push, Array.toList_push, List.mem_append, List.mem_singleton] at h
    simp only [push, Std.HashMap.getElem?_insert]
    rcases h with h | rfl
    · obtain ⟨j, hj'⟩ := hj.mem m h
      split
      · exact ⟨_, rfl⟩
      · exact ⟨j, hj'⟩
    · exact ⟨t.nodes.size, by simp⟩
  · simp only [push, Array.toList_push]
    rw [List.nodup_append]
    refine ⟨hj.nodup, by simp, ?_⟩
    intro a ha b hb' hab
    simp only [List.mem_singleton] at hb'
    subst hb'; subst hab; exact hm ha
  · intro m h
    simp only [push, Array.toList_push, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact hj.ent m h
    · exact he
  · simp [hdSum, push, Array.toList_push]

/-- `intern` keeps the invariant, and adds at most `hd n` to the sum of `hd`. -/
theorem intern_J {s : Schema} {t : Tbl} {n : Node} (hj : J s t)
    (hb : Cedarc.Schema.Node.below t.nodes.size n = true) (he : EntOk s n) :
    J s (intern t n).1 ∧ hdSum (intern t n).1 ≤ hdSum t + hd n := by
  by_cases hm : n ∈ t.nodes.toList
  · obtain ⟨j, hj'⟩ := hj.mem n hm
    have h1 := hj.idx n j hj'
    have h2 := hj.below j n h1
    have : intern t n = (t, j) := by simp [intern, hj', h1, h2]
    rw [this]; exact ⟨hj, Nat.le_add_right _ _⟩
  · have hnone : t.idx[n]? = none := by
      cases h : t.idx[n]? with
      | none => rfl
      | some j =>
        have h1 := hj.idx n j h
        exact absurd (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h1)) hm
    have : intern t n = push t n := by simp [intern, hnone]
    rw [this]
    obtain ⟨a, b⟩ := push_J hj hm hb he
    exact ⟨a, by omega⟩

/-! ### The sum of `hd` over the table, bounded by the size of the schema -/

theorem compileFields_J {s : Schema} {d : Nat}
    (hT : ∀ ns t r, compileType s ns d t = .ok r → J s ns →
      J s r.1 ∧ hdSum r.1 ≤ hdSum ns + tySz d t) :
    ∀ l ns r, compileFields s ns d l = .ok r → J s ns →
      J s r.1 ∧ hdSum r.1 + (r.2.map fieldSz).sum ≤
        hdSum ns + (l.map fun (x : Attr × Qualified CedarType) => strSz x.1 + 5 + tySz d x.2.getType).sum
  | [], ns, r, h, hj => by
    simp only [compileFields, Except.ok.injEq] at h; subst h; exact ⟨hj, by simp⟩
  | (k, q) :: l, ns, r, h, hj => by
    simp only [compileFields, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r₁ h₁
      split at h
      · cases h
      · rename_i r₂ h₂
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨j₁, s₁⟩ := hT ns _ r₁ h₁ hj
        obtain ⟨j₂, s₂⟩ := compileFields_J hT l r₁.1 r₂ h₂ j₁
        refine ⟨j₂, ?_⟩
        simp only [List.map_cons, List.sum_cons, fieldSz]
        omega

theorem compileType_J {s : Schema} :
    ∀ d ns t r, compileType s ns d t = .ok r → J s ns → J s r.1 ∧ hdSum r.1 ≤ hdSum ns + tySz d t
  | 0, ns, t, r, h, _ => by simp [compileType] at h
  | d + 1, ns, t, r, h, hj => by
    have leaf : ∀ (n : Node), Cedarc.Schema.Node.below ns.nodes.size n = true → EntOk s n →
        r = intern ns n → hd n ≤ tySz (d + 1) t → J s r.1 ∧ hdSum r.1 ≤ hdSum ns + tySz (d + 1) t := by
      rintro n hb he rfl hn
      obtain ⟨a, b⟩ := intern_J hj hb he
      exact ⟨a, by omega⟩
    have ne : ∀ (n : Node), (∀ ety e, n ≠ .entity ety e) → EntOk s n :=
      fun n hn ety e h => absurd h (hn ety e)
    cases t with
    | bool b =>
      cases b <;> simp only [compileType, Except.ok.injEq] at h <;>
        exact leaf _ rfl (ne _ (by intro _ _ h; cases h)) h.symm (by simp [hd, nodeSz, tySz])
    | int => simp only [compileType, Except.ok.injEq] at h
             exact leaf _ rfl (ne _ (by intro _ _ h; cases h)) h.symm (by simp [hd, nodeSz, tySz])
    | string => simp only [compileType, Except.ok.injEq] at h
                exact leaf _ rfl (ne _ (by intro _ _ h; cases h)) h.symm (by simp [hd, nodeSz, tySz])
    | entity ety =>
      simp only [compileType, Except.ok.injEq] at h
      exact leaf _ rfl (by intro _ _ h; cases h; rfl) h.symm (by simp [hd, tySz])
    | ext x =>
      cases x <;> simp only [compileType, Except.ok.injEq] at h <;>
        exact leaf _ rfl (ne _ (by intro _ _ h; cases h)) h.symm (by simp [hd, nodeSz, tySz])
    | set t =>
      simp only [compileType, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i r₁ h₁
        simp only [Except.ok.injEq] at h
        obtain ⟨_, lt₁, _⟩ := Thm.compileType_ok d ns t r₁ h₁
        obtain ⟨j₁, s₁⟩ := compileType_J d ns t r₁ h₁ hj
        subst h
        obtain ⟨a, b⟩ := intern_J j₁ (n := .set r₁.2) (by simpa [Cedarc.Schema.Node.below] using lt₁)
          (ne _ (by intro _ _ h; cases h))
        refine ⟨a, ?_⟩
        simp only [hd, nodeSz, tySz] at b ⊢
        omega
    | record rty =>
      simp only [compileType, bind, Except.bind] at h
      split at h
      · split at h
        · cases h
        · rename_i r₁ h₁
          simp only [Except.ok.injEq] at h
          obtain ⟨_, _, _, _, lt₁⟩ :=
            Thm.compileFields_ok_of (fun ns t r h => Thm.compileType_ok d ns t r h) rty.toList ns r₁ h₁
          obtain ⟨j₁, s₁⟩ := compileFields_J (fun ns t r h => compileType_J d ns t r h)
            rty.toList ns r₁ h₁ hj
          subst h
          obtain ⟨a, b⟩ := intern_J j₁ (n := .record r₁.2)
            (by simpa [Cedarc.Schema.Node.below, List.all_eq_true] using lt₁)
            (ne _ (by intro _ _ h; cases h))
          refine ⟨a, ?_⟩
          simp only [hd, nodeSz, tySz] at b ⊢
          omega
      · cases h

theorem entityNodes_J (s : Schema) : ∀ (ns : Tbl) (ts : List EntityType), J s ns →
    J s (entityNodes s ns ts).1 ∧ hdSum (entityNodes s ns ts).1 ≤ hdSum ns + entNodesW ts ∧
      (entityNodes s ns ts).2.length = ts.length
  | ns, [], hj => ⟨hj, by simp [entityNodes, entNodesW], by simp [entityNodes]⟩
  | ns, t :: ts, hj => by
    obtain ⟨j₁, s₁⟩ := intern_J (n := .entity t (eidsOf s t)) hj rfl (by intro _ _ h; cases h; rfl)
    obtain ⟨j₂, s₂, l₂⟩ := entityNodes_J s _ ts j₁
    simp only [entityNodes]
    refine ⟨j₂, ?_, by simp [l₂]⟩
    simp only [entNodesW, List.map_cons, List.sum_cons] at s₂ ⊢
    simp only [hd] at s₁
    omega

theorem compileTags_J {s : Schema} {ns : Tbl} {e : EntitySchemaEntry} {r : Tbl × Option Nat}
    (h : compileTags s ns e.tags? = .ok r) (hj : J s ns) : J s r.1 ∧ hdSum r.1 ≤ hdSum ns + tagsW e := by
  unfold tagsW
  revert h
  cases e.tags? with
  | some t =>
    simp only [compileTags, bind, Except.bind]
    intro h
    split at h
    · cases h
    · rename_i r₄ h₄
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact compileType_J _ _ _ _ h₄ hj
  | none =>
    simp only [compileTags, pure, Except.pure, Except.ok.injEq]
    rintro rfl; exact ⟨hj, by simp⟩

theorem entrySz_le (x : Cedarc.Schema.EntityEntry) :
    entrySz x ≤ strSz (encName x.ety) + eidsSz x.eids + 13 + 4 * x.ancestors.length := by
  unfold entrySz; split <;> omega

theorem compileEntry_J {s : Schema} {ns : Tbl} {ety : EntityType} {e : EntitySchemaEntry}
    {r : Tbl × Cedarc.Schema.EntityEntry} (h : compileEntry s ns ety e = .ok r) (hj : J s ns) :
    J s r.1 ∧ hdSum r.1 + entrySz r.2 ≤ hdSum ns + entSz (ety, e) := by
  simp only [compileEntry, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r₁ h₁
    obtain ⟨j₁, s₁⟩ := compileType_J _ _ _ _ h₁ hj
    obtain ⟨j₂, s₂, l₂⟩ := entityNodes_J s r₁.1 e.ancestors.toList j₁
    split at h
    · cases h
    · rename_i r₃ h₃
      obtain ⟨j₃, s₃⟩ := compileTags_J h₃ j₂
      simp only [Except.ok.injEq] at h
      have ht := entrySz_le r.2
      subst h
      refine ⟨j₃, ?_⟩
      cases e <;> simp only [entSz, entryEids, l₂] at ht ⊢ <;> omega

theorem compileAction_J {s : Schema} {ns : Tbl} {u : EntityUID} {a : ActionSchemaEntry}
    {r : Tbl × Cedarc.Schema.ActionEntry} (h : compileAction s ns u a = .ok r) (hj : J s ns) :
    J s r.1 ∧ hdSum r.1 + actSz r.2 + 4 ≤ hdSum ns + actW (u, a) := by
  obtain ⟨j₁, s₁, l₁⟩ := entityNodes_J s ns a.appliesToPrincipal.toList hj
  obtain ⟨j₂, s₂, l₂⟩ := entityNodes_J s _ a.appliesToResource.toList j₁
  simp only [compileAction, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r₃ h₃
    obtain ⟨j₃, s₃⟩ := compileType_J _ _ _ _ h₃ j₂
    split at h
    · simp only [Except.ok.injEq] at h
      subst h
      refine ⟨j₃, ?_⟩
      simp only [actSz, actW, l₁, l₂]
      omega
    · cases h

theorem compileEntries_J (s : Schema) : ∀ (ns : Tbl) (l : List (EntityType × EntitySchemaEntry))
    (r : Tbl × List Cedarc.Schema.EntityEntry), compileEntries s ns l = .ok r → J s ns →
    J s r.1 ∧ hdSum r.1 + (r.2.map entrySz).sum ≤ hdSum ns + (l.map entSz).sum
  | ns, [], r, h, hj => by
    simp only [compileEntries, Except.ok.injEq] at h; subst h; exact ⟨hj, by simp⟩
  | ns, (u, a) :: l, r, h, hj => by
    simp only [compileEntries, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r₁ h₁
      split at h
      · cases h
      · rename_i r₂ h₂
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨j₁, s₁⟩ := compileEntry_J h₁ hj
        obtain ⟨j₂, s₂⟩ := compileEntries_J s _ l r₂ h₂ j₁
        refine ⟨j₂, ?_⟩
        simp only [List.map_cons, List.sum_cons]
        omega

theorem compileActions_J (s : Schema) : ∀ (ns : Tbl) (l : List (EntityUID × ActionSchemaEntry))
    (r : Tbl × List Cedarc.Schema.ActionEntry), compileActions s ns l = .ok r → J s ns →
    J s r.1 ∧ hdSum r.1 + (r.2.map actSz).sum + 4 * r.2.length ≤ hdSum ns + (l.map actW).sum
  | ns, [], r, h, hj => by
    simp only [compileActions, Except.ok.injEq] at h; subst h; exact ⟨hj, by simp⟩
  | ns, (u, a) :: l, r, h, hj => by
    simp only [compileActions, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r₁ h₁
      split at h
      · cases h
      · rename_i r₂ h₂
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨j₁, s₁⟩ := compileAction_J h₁ hj
        obtain ⟨j₂, s₂⟩ := compileActions_J s _ l r₂ h₂ j₁
        refine ⟨j₂, ?_⟩
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega

/-- The tables that `compileTables s` returns satisfy the invariant, and the sum of `hd` over
    their nodes, of `entrySz` over their entity entries and of `actSz` over their actions, with
    `4` per action, is at most `schemaSize s`. -/
theorem compileTables_J {s : Schema} {cs : Cedarc.Schema.CompiledSchema}
    (h : compileTables s = .ok cs) : ∃ t : Tbl, J s t ∧ t.nodes = cs.nodes ∧
      hdSum t + (cs.ets.map entrySz).sum + (cs.acts.map actSz).sum + 4 * cs.acts.length ≤
        schemaSize s := by
  simp only [compileTables, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r₁ h₁
    split at h
    · cases h
    · rename_i r₂ h₂
      simp only [Except.ok.injEq] at h
      subst h
      obtain ⟨j₁, s₁⟩ := compileEntries_J s _ _ r₁ h₁ (J_empty s)
      obtain ⟨j₂, s₂⟩ := compileActions_J s _ _ r₂ h₂ j₁
      refine ⟨r₂.1, j₂, rfl, ?_⟩
      have h0 : hdSum ({} : Tbl) = 0 := by simp [hdSum]
      simp only [schemaSize]
      omega

/-! ### The eids of the entity nodes -/

/-- Returns the size of the enum eids of the entity type `t` in `s`, `0` if `t` is not an enum
    type of `s`. -/
def enumW (s : Schema) (t : EntityType) : Nat :=
  match s.ets.find? t with
  | some (.enum es) => (es.toList.map strSz).sum
  | _ => 0

/-- Returns the size of the eids of the actions of `s` whose type is `t`. -/
def actEidW (s : Schema) (t : EntityType) : Nat :=
  ((s.acts.toList.filter fun x => x.1.ty == t).map fun x => strSz x.1.eid).sum

theorem filterMap_eid_sum (t : EntityType) : ∀ L : List (EntityUID × ActionSchemaEntry),
    ((L.filterMap fun x => if x.1.ty == t then some x.1.eid else none).map strSz).sum =
      ((L.filter fun x => x.1.ty == t).map fun x => strSz x.1.eid).sum
  | [] => rfl
  | x :: L => by
    have ih := filterMap_eid_sum t L
    cases h : x.1.ty == t <;>
      simp only [List.filterMap_cons, List.filter_cons, h, ↓reduceIte, Bool.false_eq_true,
        List.map_cons, List.sum_cons, ih]

theorem eidsOf_sz (s : Schema) (t : EntityType) :
    eidsSz (eidsOf s t) ≤ 5 + enumW s t + actEidW s t := by
  have hf := filterMap_eid_sum t s.acts.toList
  unfold eidsOf enumW actEidW
  cases h : s.ets.find? t with
  | none =>
    simp only [eidsSz, List.nil_append]
    rw [show (s.acts.toList.filterMap fun (u, _) => if u.ty == t then some u.eid else none) =
      s.acts.toList.filterMap fun x => if x.1.ty == t then some x.1.eid else none from rfl, hf]
  | some e =>
    cases e with
    | standard _ => simp only [eidsSz]; omega
    | enum es =>
      simp only [eidsSz, List.map_append, List.sum_append]
      rw [show (s.acts.toList.filterMap fun (u, _) => if u.ty == t then some u.eid else none) =
        s.acts.toList.filterMap fun x => if x.1.ty == t then some x.1.eid else none from rfl, hf]
      omega

/-- The entity type of an entity node. -/
def etyOf : Node → Option EntityType
  | .entity t _ => some t
  | _ => none

/-- The part of the size of the node `n` that is not in `hd n`: the enum and action eids of the
    type of an entity node, `0` for another node. -/
def tl (s : Schema) : Node → Nat
  | .entity t _ => enumW s t + actEidW s t
  | _ => 0

theorem nodeSz_le (s : Schema) (n : Node) (he : EntOk s n) : nodeSz n ≤ hd n + tl s n := by
  cases n with
  | entity t e =>
    have := he t e rfl; subst this
    have := eidsOf_sz s t
    simp only [nodeSz, hd, tl]; omega
  | _ => simp [nodeSz, hd, tl]

theorem sum_le_sum {α} {f g : α → Nat} : ∀ {L : List α}, (∀ x ∈ L, f x ≤ g x) →
    (L.map f).sum ≤ (L.map g).sum
  | [], _ => by simp
  | x :: L, h => by
    simp only [List.map_cons, List.sum_cons]
    have := h x (by simp)
    have := sum_le_sum (L := L) (fun y hy => h y (by simp [hy]))
    omega

theorem sum_add {α} (f g : α → Nat) : ∀ L : List α,
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum
  | [] => by simp
  | x :: L => by simp only [List.map_cons, List.sum_cons, sum_add f g L]; omega

theorem tl_sum (s : Schema) : ∀ L : List Node,
    (L.map (tl s)).sum = ((L.filterMap etyOf).map fun t => enumW s t + actEidW s t).sum
  | [] => by simp
  | n :: L => by
    have ih := tl_sum s L
    cases n <;> simp only [List.filterMap_cons, etyOf, tl, List.map_cons, List.sum_cons, ih] <;> omega

theorem etys_nodup (s : Schema) : ∀ L : List Node, L.Nodup → (∀ n ∈ L, EntOk s n) →
    (L.filterMap etyOf).Nodup
  | [], _, _ => by simp
  | n :: L, hd, he => by
    rw [List.nodup_cons] at hd
    have ih := etys_nodup s L hd.2 (fun m hm => he m (by simp [hm]))
    cases n with
    | entity t e =>
      simp only [List.filterMap_cons, etyOf, List.nodup_cons]
      refine ⟨fun ht => ?_, ih⟩
      obtain ⟨m, hm, hmt⟩ := List.mem_filterMap.1 ht
      cases m with
      | entity t' e' =>
        simp only [etyOf, Option.some.injEq] at hmt
        subst hmt
        have h1 := he _ (by simp) t' e rfl
        have h2 := he _ (by simp [hm]) t' e' rfl
        subst h1; subst h2
        exact hd.1 hm
      | _ => simp [etyOf] at hmt
    | _ => simp only [List.filterMap_cons, etyOf]; exact ih

theorem sum_ite_zero {β} [DecidableEq β] (k : β) (w : Nat) : ∀ T : List β, k ∉ T →
    (T.map fun t => if k = t then w else 0).sum = 0
  | [], _ => by simp
  | t :: T, h => by
    simp only [List.mem_cons, not_or] at h
    have := sum_ite_zero k w T h.2
    simp only [List.map_cons, List.sum_cons, this, h.1, ↓reduceIte]

theorem sum_ite_le {β} [DecidableEq β] (k : β) (w : Nat) : ∀ T : List β, T.Nodup →
    (T.map fun t => if k = t then w else 0).sum ≤ w
  | [], _ => by simp
  | t :: T, h => by
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.sum_cons]
    by_cases hk : k = t
    · subst hk
      rw [sum_ite_zero k w T h.1]; simp
    · have := sum_ite_le k w T h.2
      simp only [hk, ↓reduceIte]; omega

/-- For every list `T` of distinct keys and every list `L`, the sum over `T` of the weights of
    the elements of `L` with that key is at most the sum of the weights of `L`. -/
theorem sum_partition {α β} [DecidableEq β] (key : α → β) (w : α → Nat) (T : List β)
    (hT : T.Nodup) : ∀ L : List α,
    (T.map fun t => ((L.filter fun x => key x == t).map w).sum).sum ≤ (L.map w).sum
  | [] => by simp
  | a :: L => by
    have ih := sum_partition key w T hT L
    have e : (T.map fun t => (((a :: L).filter fun x => key x == t).map w).sum) =
        T.map fun t => (if key a = t then w a else 0) + ((L.filter fun x => key x == t).map w).sum := by
      apply List.map_congr_left
      intro t _
      by_cases h : key a = t <;> simp [h]
    rw [e, sum_add (fun t => if key a = t then w a else 0)]
    have := sum_ite_le (key a) (w a) T hT
    simp only [List.map_cons, List.sum_cons]
    omega

theorem find?_le {α} {p : α → Bool} {g : α → Nat} : ∀ {L : List α} {x : α}, L.find? p = some x →
    g x ≤ ((L.filter p).map g).sum
  | y :: L, x, h => by
    by_cases hp : p y
    · simp only [List.find?_cons, hp] at h
      cases h; simp [hp]
    · simp only [List.find?_cons, hp] at h
      have := find?_le (g := g) h
      simp [hp, this]

/-- Returns the size of the enum eids of an entity schema entry, `0` for a standard entry. -/
def enumOf : EntitySchemaEntry → Nat
  | .enum es => (es.toList.map strSz).sum
  | .standard _ => 0

theorem enumW_le (s : Schema) (t : EntityType) :
    enumW s t ≤ ((s.ets.toList.filter fun x => x.1 == t).map fun x => enumOf x.2).sum := by
  unfold enumW
  cases h : s.ets.find? t with
  | none => simp
  | some e =>
    cases e with
    | standard _ => simp
    | enum es =>
      simp only
      unfold Map.find? at h
      split at h
      · rename_i k v hf
        simp only [Option.some.injEq] at h
        subst h
        exact find?_le (g := fun x : EntityType × EntitySchemaEntry => enumOf x.2) hf
      · cases h

/-! ### The bound -/

theorem enumOf_le (x : EntityType × EntitySchemaEntry) : enumOf x.2 ≤ entSz x := by
  obtain ⟨t, e⟩ := x
  cases e <;> simp only [enumOf, entSz, entryEids, eidsSz] <;> omega

theorem eid_le_actW (x : EntityUID × ActionSchemaEntry) : strSz x.1.eid ≤ actW x := by
  simp only [actW, uidSz]; omega

/-- **The size of the compiled schema, bounded by the size of the schema.** For every schema
    `s`, the number of bytes of the compiled schema of `s` (`schemaMeas s`, the header and the
    tables that `compileTables` returns, `0` if it fails) is at most `56 + 2 * schemaSize s`. -/
theorem schemaMeas_le_schemaSize (s : Schema) : schemaMeas s ≤ 56 + 2 * schemaSize s := by
  unfold schemaMeas
  split
  · rename_i cs hcs
    obtain ⟨t, hj, hn, hb⟩ := compileTables_J hcs
    have h1 : (cs.nodes.toList.map nodeSz).sum ≤ hdSum t + (t.nodes.toList.map (tl s)).sum := by
      rw [← hn, hdSum, ← sum_add]
      exact sum_le_sum (fun n hn' => nodeSz_le s n (hj.ent n hn'))
    have hT := etys_nodup s _ hj.nodup hj.ent
    rw [tl_sum s, sum_add] at h1
    have h2 : ((t.nodes.toList.filterMap etyOf).map (enumW s)).sum ≤
        (s.ets.toList.map fun x => enumOf x.2).sum :=
      Nat.le_trans (sum_le_sum fun t _ => enumW_le s t)
        (sum_partition Prod.fst (fun x => enumOf x.2) _ hT _)
    have h3 : ((t.nodes.toList.filterMap etyOf).map (actEidW s)).sum ≤
        (s.acts.toList.map fun x => strSz x.1.eid).sum :=
      sum_partition (fun x : EntityUID × ActionSchemaEntry => x.1.ty) (fun x => strSz x.1.eid) _ hT
        s.acts.toList
    have h4 : (s.ets.toList.map fun x => enumOf x.2).sum ≤ (s.ets.toList.map entSz).sum :=
      sum_le_sum fun x _ => enumOf_le x
    have h5 : (s.acts.toList.map fun x => strSz x.1.eid).sum ≤ (s.acts.toList.map actW).sum :=
      sum_le_sum fun x _ => eid_le_actW x
    unfold tablesSize
    unfold schemaSize at hb ⊢
    omega
  · omega

/-- We say that the schema `s` *fits on its size* if every type of `s` is nested at most
    `maxDepth` deep (`SchemaDepthOk s`) and `56 + 2 * schemaSize s` is at most `2^32 - 1`. By
    `schemaMeas_le_schemaSize`, this implies `SchemaFits s`. -/
abbrev SchemaFitsS (s : Schema) : Prop := SchemaDepthOk s ∧ 56 + 2 * schemaSize s ≤ 2^32 - 1

/-- For every schema `s`, if `s` fits on its size (`SchemaFitsS s`), then `s` fits
    (`SchemaFits s`). -/
theorem SchemaFitsS.fits {s : Schema} (h : SchemaFitsS s) : SchemaFits s :=
  ⟨h.1, Nat.le_trans (schemaMeas_le_schemaSize s) h.2⟩

end CedarcProofs.SchOk

namespace CedarcProofs

/-- **Completeness of the Rust `cedarc --schema`, on the size of the schema.** This is
    `rust_cedarc_schema_complete` with `SchemaFits`, a bound on the compiled schema, replaced by
    `SchemaFitsS`, a bound on the size of the input schema: for every Rust schema `s` related to a
    Lean schema `s'`, if `s'` is well formed and non-vacuous, fits on its size
    (`SchOk.SchemaFitsS s'`), has at most `Usize.max` environments, and the hash `H` returns 32
    bytes on every input, then the Rust `cedarc --schema` returns bytes with the hash `H`.
    `SchemaFitsS` implies `SchemaFits` by `schemaMeas_le_schemaSize`. -/
theorem rust_cedarc_schema_complete_size {s : cedarc_kernel.types.Schema} {s' : Schema}
    (hs : RSchema s s') (hw : s'.validateWellFormed = .ok ()) (hnv : NonVacuous s')
    (hfits : SchOk.SchemaFitsS s')
    (henv : s'.environments.length ≤ Aeneas.Std.Usize.max) (H : ByteArray → ByteArray)
    (hH : HashOut32 H) :
    ∃ r, RustCompileSchema s H r :=
  rust_cedarc_schema_complete hs hw hnv hfits.fits henv H hH

end CedarcProofs
