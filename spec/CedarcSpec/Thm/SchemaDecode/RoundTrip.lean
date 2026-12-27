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
  CedarcSpec.Thm.SchemaDecode.RoundTrip — the readers of
  `Exec/SchemaDecode.lean` read back what the writers of `Exec/SchemaCheck.lean`
  write (`Reads`, `Thm/Read.lean`), one lemma per writer.
-/
module

public import CedarcSpec.Thm.Read
public import CedarcSpec.Exec.SchemaDecode
import all CedarcSpec.Exec.Read
import all CedarcSpec.Thm.Read
import all CedarcSpec.Exec.SchemaCheck
import all CedarcSpec.Exec.SchemaDecode
import all CedarxSpec.Exec.SchemaTables
import all CedarxSpec.Exec.Bytes
import CedarxSpec.Thm.VM.NameEnc
import CedarxSpec.Thm.VM.ByteLemmas
import all Cedar.Validation.Types
import all Cedar.Data.Set
import Cedar.Thm.Data.Map

namespace Cedarc.Proof
open Cedarc.Read Cedarc.Schema Cedarx.Packed Cedar.Spec

theorem name_reads (n : Name) : Reads (fun b n => wstr b (encName n)) rdName n := by
  intro b c h
  refine ⟨(str_reads _).ext h, fun rest => ?_⟩
  have h1 := (str_reads _).step h ⟨rest, rfl⟩
  simp only [rdName]
  rw [run_bind_ok (run_get _), run_bind_ok h1, decName_encName]
  rfl

theorem eids_reads (e : Eids) : Reads weids rdEids e := by
  intro b c h
  cases e with
  | any =>
    simp only [weids, Except.ok.injEq] at h; subst h
    refine ⟨Ext.pushU8 _ _, fun rest => ?_⟩
    simp only [rdEids]
    rw [run_bind_ok (u8_step ⟨rest, rfl⟩), size_pushU8]
    rfl
  | oneOf es =>
    simp only [weids] at h
    have hl := list_reads (r := str) es (fun s _ => str_reads s)
    refine ⟨(Ext.pushU8 _ _).trans (hl.ext h), fun rest => ?_⟩
    have hB : Ext c (c ++ rest) := ⟨rest, rfl⟩
    have h2 := hl.step h hB
    rw [size_pushU8] at h2
    simp only [rdEids]
    rw [run_bind_ok (u8_step ((hl.ext h).trans hB))]
    simp only
    rw [run_bind_ok h2]
    rfl

theorem field_reads (f : Attr × Bool × Nat) : Reads wfield rdField f := by
  obtain ⟨k, r, i⟩ := f
  intro b c h
  obtain ⟨b1, h1, h⟩ := bind_ok h
  have e1 := (str_reads k).ext h1
  have e2 := (u32_reads i).ext h
  refine ⟨e1.trans ((Ext.pushU8 _ _).trans e2), fun rest => ?_⟩
  have hB : Ext c (c ++ rest) := ⟨rest, rfl⟩
  have s3 := (u32_reads i).step h hB
  rw [size_pushU8] at s3
  simp only [rdField]
  rw [run_bind_ok ((str_reads k).step h1 (((Ext.pushU8 _ _).trans e2).trans hB)),
    run_bind_ok (u8_step (e2.trans hB))]
  cases r <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    rw [run_bind_ok (run_pure _ _), run_bind_ok s3] <;> rfl

theorem node_reads (n : Node) : Reads wnode rdNode n := by
  intro b c h
  cases n
  case entity t e =>
    simp only [wnode] at h
    obtain ⟨b1, h1, h⟩ := bind_ok h
    have e1 := (name_reads t).ext h1
    have e2 := (eids_reads e).ext h
    refine ⟨(Ext.pushU8 _ _).trans (e1.trans e2), fun rest => ?_⟩
    have hB : Ext c (c ++ rest) := ⟨rest, rfl⟩
    have s2 := (name_reads t).step h1 (e2.trans hB)
    rw [size_pushU8] at s2
    simp only [rdNode]
    rw [run_bind_ok (u8_step ((e1.trans e2).trans hB))]
    simp only
    rw [run_bind_ok s2, run_bind_ok ((eids_reads e).step h hB)]
    rfl
  case set i =>
    simp only [wnode] at h
    have e1 := (u32_reads i).ext h
    refine ⟨(Ext.pushU8 _ _).trans e1, fun rest => ?_⟩
    have hB : Ext c (c ++ rest) := ⟨rest, rfl⟩
    have s2 := (u32_reads i).step h hB
    rw [size_pushU8] at s2
    simp only [rdNode]
    rw [run_bind_ok (u8_step (e1.trans hB))]
    simp only
    rw [run_bind_ok s2]
    rfl
  case record fs =>
    simp only [wnode] at h
    have hl := list_reads (r := rdField) fs (fun f _ => field_reads f)
    have e1 := hl.ext h
    refine ⟨(Ext.pushU8 _ _).trans e1, fun rest => ?_⟩
    have hB : Ext c (c ++ rest) := ⟨rest, rfl⟩
    have s2 := hl.step h hB
    rw [size_pushU8] at s2
    simp only [rdNode]
    rw [run_bind_ok (u8_step (e1.trans hB))]
    simp only
    rw [run_bind_ok s2]
    rfl
  all_goals
    simp only [wnode, Except.ok.injEq] at h; subst h
    refine ⟨Ext.pushU8 _ _, fun rest => ?_⟩
    simp only [rdNode]
    rw [run_bind_ok (u8_step ⟨rest, rfl⟩), size_pushU8]
    rfl

theorem uid_reads (u : EntityUID) : Reads wuid rdUid u := by
  intro b c h
  obtain ⟨b1, h1, h⟩ := bind_ok h
  have e1 := (name_reads u.ty).ext h1
  have e2 := (str_reads u.eid).ext h
  refine ⟨e1.trans e2, fun rest => ?_⟩
  have hB : Ext c (c ++ rest) := ⟨rest, rfl⟩
  simp only [rdUid]
  rw [run_bind_ok ((name_reads u.ty).step h1 (e2.trans hB)),
    run_bind_ok ((str_reads u.eid).step h hB)]
  rfl

theorem entry_reads (e : Schema.EntityEntry) : Reads wentry rdEntry e := by
  intro b c h
  obtain ⟨b1, h1, h⟩ := bind_ok h
  obtain ⟨b2, h2, h⟩ := bind_ok h
  obtain ⟨b3, h3, h⟩ := bind_ok h
  obtain ⟨b4, h4, h⟩ := bind_ok h
  have hl := list_reads (r := u32) e.ancestors (fun i _ => u32_reads i)
  have e1 := (name_reads e.ety).ext h1
  have e2 := (eids_reads e.eids).ext h2
  have e3 := (u32_reads e.attrs).ext h3
  have e4 := hl.ext h4
  have e5 : Ext b4 c ∧ ∀ rest, (do
      let tags ← match ← u8 (c ++ rest) with
        | 0 => pure none
        | 1 => pure (some (← u32 (c ++ rest)))
        | t => throw s!"tags code {t}"
      pure ({ ety := e.ety, eids := e.eids, attrs := e.attrs, ancestors := e.ancestors, tags } :
        Schema.EntityEntry) : R Schema.EntityEntry).run b4.size = .ok (e, c.size) := by
    revert h
    cases ht : e.tags with
    | none =>
      intro h
      simp only [Except.ok.injEq] at h; subst h
      refine ⟨Ext.pushU8 _ _, fun rest => ?_⟩
      rw [run_bind_ok (u8_step ⟨rest, rfl⟩)]
      simp only
      rw [run_bind_ok (run_pure _ _), size_pushU8, ← ht]
      rfl
    | some t =>
      intro h
      have e6 := (u32_reads t).ext h
      refine ⟨(Ext.pushU8 _ _).trans e6, fun rest => ?_⟩
      have hB : Ext c (c ++ rest) := ⟨rest, rfl⟩
      have s6 := (u32_reads t).step h hB
      rw [size_pushU8] at s6
      rw [run_bind_ok (u8_step (e6.trans hB))]
      simp only
      rw [run_bind_ok s6, run_bind_ok (run_pure _ _), ← ht]
      rfl
  refine ⟨e1.trans (e2.trans (e3.trans (e4.trans e5.1))), fun rest => ?_⟩
  have hB : Ext c (c ++ rest) := ⟨rest, rfl⟩
  simp only [rdEntry]
  rw [run_bind_ok ((name_reads e.ety).step h1 ((e2.trans (e3.trans (e4.trans e5.1))).trans hB)),
    run_bind_ok ((eids_reads e.eids).step h2 ((e3.trans (e4.trans e5.1)).trans hB)),
    run_bind_ok ((u32_reads e.attrs).step h3 ((e4.trans e5.1).trans hB)),
    run_bind_ok (hl.step h4 (e5.1.trans hB))]
  exact e5.2 rest

theorem action_reads (a : ActionEntry) : Reads waction rdAction a := by
  intro b c h
  obtain ⟨b1, h1, h⟩ := bind_ok h
  obtain ⟨b2, h2, h⟩ := bind_ok h
  obtain ⟨b3, h3, h⟩ := bind_ok h
  obtain ⟨b4, h4, h⟩ := bind_ok h
  have l2 := list_reads (r := rdUid) a.ancestors (fun u _ => uid_reads u)
  have l3 := list_reads (r := u32) a.principals (fun i _ => u32_reads i)
  have l4 := list_reads (r := u32) a.resources (fun i _ => u32_reads i)
  have e1 := (uid_reads a.uid).ext h1
  have e2 := l2.ext h2
  have e3 := l3.ext h3
  have e4 := l4.ext h4
  have e5 := (u32_reads a.context).ext h
  refine ⟨e1.trans (e2.trans (e3.trans (e4.trans e5))), fun rest => ?_⟩
  have hB : Ext c (c ++ rest) := ⟨rest, rfl⟩
  simp only [rdAction]
  rw [run_bind_ok ((uid_reads a.uid).step h1 ((e2.trans (e3.trans (e4.trans e5))).trans hB)),
    run_bind_ok (l2.step h2 ((e3.trans (e4.trans e5)).trans hB)),
    run_bind_ok (l3.step h3 ((e4.trans e5).trans hB)),
    run_bind_ok (l4.step h4 (e5.trans hB)),
    run_bind_ok ((u32_reads a.context).step h hB)]
  rfl

theorem rdSchema_encodeSchema {id : ByteArray} {cs : CompiledSchema} {c : ByteArray}
    (h : encodeSchema id cs = .ok c) : (rdSchema c).run 0 = .ok ((id, cs), c.size) := by
  simp only [encodeSchema] at h
  split at h
  · next hid =>
    obtain ⟨b1, h1, h⟩ := bind_ok h
    obtain ⟨h, -⟩ := checkSchemaSize_bind h
    simp only [encodeTables] at h
    obtain ⟨b2, h2, h⟩ := bind_ok h
    obtain ⟨b3, h3, h⟩ := bind_ok h
    obtain ⟨b4, h4, h⟩ := bind_ok h
    have l1 := list_reads (r := rdNode) cs.nodes.toList (fun n _ => node_reads n)
    have l2 := list_reads (r := rdEntry) cs.ets (fun e _ => entry_reads e)
    have l3 := list_reads (r := rdAction) cs.acts (fun a _ => action_reads a)
    have l4 := list_reads (r := u32) (actionOrder cs.acts) (fun i _ => u32_reads i)
    have e1 := (u32_reads version).ext h1
    have e2 := l1.ext h2
    have e3 := l2.ext h3
    have e4 := l3.ext h4
    have e5 := l4.ext h
    have hB : Ext c c := Ext.refl c
    have hsz : "CESC".toUTF8.size = 4 := by
      rw [String.toUTF8_eq_toByteArray, String.size_toByteArray]; with_unfolding_all rfl
    have hmagic : (bytes c 4).run 0 = .ok ("CESC".toUTF8, 4) := by
      have hE : Ext (pushBytes .empty "CESC".toUTF8) c := by
        have : pushBytes ByteArray.empty "CESC".toUTF8 = "CESC".toUTF8 := by
          simp [Cedarx.Packed.pushBytes]
        rw [this]
        exact e1.trans ((Ext.pushBytes _ id).trans (e2.trans (e3.trans (e4.trans e5))))
      have := bytes_step hE
      rw [hsz] at this
      simpa using this
    have hv := (u32_reads version).step h1
      ((Ext.pushBytes _ id).trans (e2.trans (e3.trans (e4.trans e5))))
    rw [hsz] at hv
    have hidr := bytes_step (b := b1) (d := id) (B := c) (e2.trans (e3.trans (e4.trans e5)))
    rw [hid] at hidr
    have s2 := l1.step h2 (e3.trans (e4.trans e5))
    rw [size_pushBytes, hid] at s2
    have s3 := l2.step h3 (e4.trans e5)
    have s4 := l3.step h4 e5
    have s5 := l4.step h hB
    have hend : (atEnd c).run c.size = .ok ((), c.size) := by simp [atEnd, StateT.run]
    simp only [rdSchema]
    rw [run_bind_ok hmagic]
    simp only [beq_self_eq_true, ite_true]
    rw [run_bind_ok hv]
    simp only [beq_self_eq_true, ite_true]
    rw [run_bind_ok hidr, run_bind_ok s2, run_bind_ok s3, run_bind_ok s4, run_bind_ok s5]
    simp only [beq_self_eq_true, ite_true]
    rw [run_bind_ok hend]
    simp only [Array.toArray_toList]
    rfl
  · cases h

public theorem decodeSchema_ok {id : ByteArray} {cs : CompiledSchema} {c : ByteArray}
    (h : encodeSchema id cs = .ok c) : decodeSchema c = .ok (id, cs) := by
  have := rdSchema_encodeSchema h
  simp only [StateT.run] at this
  simp only [decodeSchema, StateT.run', this]
  rfl

/-! ### The uid check on the tables of a schema -/

open Cedar.Validation

/-- The eids of an entity type's entry, as `compileEntry` writes them. -/
def entryEids : EntitySchemaEntry → Eids
  | .standard _ => .any
  | .enum es => .oneOf es.toList

theorem compileEntry_eids {s : Schema} {ns ns' : Tbl} {ety : EntityType} {e : EntitySchemaEntry}
    {x : Schema.EntityEntry} (h : compileEntry s ns ety e = .ok (ns', x)) :
    x.ety = ety ∧ x.eids = entryEids e := by
  simp only [compileEntry, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      cases e <;> simp [entryEids]

theorem compileEntries_map {s : Schema} :
    ∀ {ns ns' : Tbl} {l : List (EntityType × EntitySchemaEntry)} {ets : List Schema.EntityEntry},
      compileEntries s ns l = .ok (ns', ets) →
      ets.map (fun x => (x.ety, x.eids)) = l.map (fun p => (p.1, entryEids p.2))
  | _, _, [], ets, h => by
    simp only [compileEntries, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; rfl
  | ns, ns', (ety, e) :: rest, ets, h => by
    simp only [compileEntries, bind, Except.bind] at h
    split at h
    · cases h
    · next r hr =>
      split at h
      · cases h
      · next r' hr' =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        obtain ⟨h1, h2⟩ := compileEntry_eids hr
        simp only [List.map_cons, h1, h2, compileEntries_map hr']

theorem compileAction_uid {s : Schema} {ns ns' : Tbl} {u : EntityUID} {a : ActionSchemaEntry}
    {x : ActionEntry} (h : compileAction s ns u a = .ok (ns', x)) : x.uid = u := by
  simp only [compileAction, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; rfl
    · cases h

theorem compileActions_map {s : Schema} :
    ∀ {ns ns' : Tbl} {l : List (EntityUID × ActionSchemaEntry)} {acts : List ActionEntry},
      compileActions s ns l = .ok (ns', acts) → acts.map (·.uid) = l.map (·.1)
  | _, _, [], acts, h => by
    simp only [compileActions, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; rfl
  | ns, ns', (u, a) :: rest, acts, h => by
    simp only [compileActions, bind, Except.bind] at h
    split at h
    · cases h
    · next r hr =>
      split at h
      · cases h
      · next r' hr' =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp only [List.map_cons, compileAction_uid hr, compileActions_map hr']

theorem compileSchema_tables {schema : Schema} {cs : CompiledSchema}
    (h : compileSchema schema = .ok cs) :
    cs.ets.map (fun x => (x.ety, x.eids)) = schema.ets.toList.map (fun p => (p.1, entryEids p.2)) ∧
    cs.acts.map (·.uid) = schema.acts.toList.map (·.1) := by
  replace h : compileTables schema = .ok cs := by
    simp only [compileSchema, bind, Except.bind] at h
    split at h
    · cases h
    · by_cases he : schema.environments.isEmpty
      · simp [he, throw, throwThe, MonadExceptOf.throw] at h
      · simpa only [he, Bool.false_eq_true, ↓reduceIte] using h
  simp only [compileTables, bind, Except.bind] at h
  split at h
  · cases h
  · next r hr =>
    split at h
    · cases h
    · next r' hr' =>
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨compileEntries_map hr, compileActions_map hr'⟩

/-- On the tables of a schema, `uidValidIn` is `isValidEntityUID` on the entity types
    or `contains` on the actions. -/
public theorem uidValidIn_schema {schema : Schema} {cs : CompiledSchema}
    (h : compileSchema schema = .ok cs) (u : EntityUID) :
    uidValidIn cs u = (schema.ets.isValidEntityUID u || schema.acts.contains u) := by
  obtain ⟨he, ha⟩ := compileSchema_tables h
  have hf : (cs.ets.find? (·.ety == u.ty)).map (fun x => (x.ety, x.eids)) =
      (schema.ets.toList.find? (·.1 == u.ty)).map (fun p => (p.1, entryEids p.2)) := by
    have A := List.find?_map (f := fun x : Schema.EntityEntry => (x.ety, x.eids)) (l := cs.ets)
      (p := fun q => q.1 == u.ty)
    rw [he, List.find?_map] at A
    exact A.symm
  have hl : (cs.ets.find? (·.ety == u.ty) |>.map (·.eids)) =
      (schema.ets.find? u.ty).map entryEids := by
    have := congrArg (Option.map Prod.snd) hf
    simp only [Option.map_map] at this
    rw [show (Prod.snd ∘ fun x : Schema.EntityEntry => (x.ety, x.eids)) = (·.eids) from rfl] at this
    rw [this, Cedar.Data.Map.find?_eq_toList_find?, Option.map_map]
    rfl
  have hact : cs.acts.any (·.uid == u) = schema.acts.contains u := by
    have : cs.acts.any (·.uid == u) = (cs.acts.map (·.uid)).any (· == u) := by
      simp [List.any_map]; rfl
    rw [this, ha, List.any_map]
    simp only [ActionSchema.contains, Cedar.Data.Map.find?_eq_toList_find?, Option.isSome_map]
    cases hfa : schema.acts.toList.find? (fun x => x.1 == u) with
    | none =>
      simp only [List.find?_eq_none] at hfa
      simp only [Option.isSome_none, List.any_eq_false]
      intro x hx; simpa using hfa x hx
    | some p =>
      obtain ⟨k, v⟩ := p
      have := List.find?_some hfa
      have hm := List.mem_of_find?_eq_some hfa
      simp only [Option.isSome_some, List.any_eq_true]
      exact ⟨_, hm, this⟩
  simp only [uidValidIn, hact]
  congr 1
  simp only [EntitySchema.isValidEntityUID]
  revert hl
  cases cs.ets.find? (·.ety == u.ty) <;> cases schema.ets.find? u.ty <;> simp
  next e ent =>
    intro hl; rw [hl]
    cases ent <;> simp [entryEids, eidOk, EntitySchemaEntry.isValidEntityEID,
      Cedar.Data.Set.contains, Cedar.Data.Set.toList]

end Cedarc.Proof
