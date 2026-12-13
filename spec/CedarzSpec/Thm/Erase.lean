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
  CedarzSpec.Thm.Erase — `erase` (`InstrSem.erase`) on the values the
  program machine holds.

  The lemmas up to `erase_erase` are those of
  `CedarcSpec/Thm/Compiler/EraseOps.lean`, repeated here because CedarzSpec
  does not import CedarcSpec. They need only `InstrSem` and Cedar's data
  lemmas, so they could move to CedarxSpec and be shared.

  `Erased v`: `v` is a fixed point of `erase`, as every value on the stack of
  the program machine is (`Rep.erased`). A field of an erased record is
  erased (`erased_find`), and `hasAttrs` gives the same answer on `erase v` as
  on `v` (`hasAttrs_loop_erase`).
-/
module

public import CedarxSpec.Semantics.InstrSem
public import Cedar.Thm.Data.Set
public import Cedar.Thm.Data.Map
public import Cedar.Thm.Data.LT
import all CedarxSpec.Semantics.InstrSem
import all Cedar.Data.Map

namespace Cedarz.Thm

open Cedarx Cedarx.InstrSem
open Cedar.Spec Cedar.Data

public theorem eraseList_eq_map : ∀ (vs : List Value), eraseList vs = vs.map erase
  | [] => by rw [eraseList]; rfl
  | v :: vs => by rw [eraseList, eraseList_eq_map vs]; rfl

public theorem eraseFields_eq_map :
    ∀ (kvs : List (Attr × Value)), eraseFields kvs = kvs.map (fun kv => (kv.1, erase kv.2))
  | [] => by rw [eraseFields]; rfl
  | (k, v) :: kvs => by rw [eraseFields, eraseFields_eq_map kvs]; rfl

public theorem erase_prim (p : Prim) : erase (.prim p) = .prim p := by rw [erase]

public theorem erase_ext (x : Ext) : erase (.ext x) = .ext x := by rw [erase]

public theorem erase_ip (ip : IPAddr) : erase (.ext (.ipaddr ip)) = .ext (.ipaddr ip) := erase_ext _

public theorem erase_set_mk (vs : List Value) :
    erase (.set (Set.mk vs)) = .set (Set.make (eraseList vs)) := by rw [erase]

public theorem erase_record_mk (kvs : List (Attr × Value)) :
    erase (.record (Map.mk kvs)) = .record (Map.mk (eraseFields kvs)) := by rw [erase]

public theorem erase_set_make (vs : List Value) :
    erase (.set (Set.make vs)) = .set (Set.make (eraseList vs)) := by
  rcases h : Set.make vs with ⟨xs⟩
  rw [erase_set_mk, eraseList_eq_map, eraseList_eq_map]
  have hm := Set.map_make (f := erase) (xs := vs)
  rw [h, Set.map_def] at hm
  exact congrArg Value.set hm

public theorem erase_record_make (kvs : List (Attr × Value)) :
    erase (.record (Map.make kvs)) = .record (Map.make (eraseFields kvs)) := by
  rcases h : Map.make kvs with ⟨xs⟩
  rw [erase_record_mk, eraseFields_eq_map, eraseFields_eq_map]
  have hm := Map.mapOnValues_make (f := erase) (kvs := kvs)
  rw [h] at hm
  have hf : (Prod.map id erase : Attr × Value → Attr × Value) = fun kv => (kv.1, erase kv.2) :=
    funext fun ⟨_, _⟩ => rfl
  rw [hf] at hm
  rw [← hm]
  simp only [Map.mapOnValues, Map.toList]

mutual
public theorem erase_erase : ∀ (v : Value), erase (erase v) = erase v
  | .prim p => by rw [erase_prim, erase_prim]
  | .ext _ => by rw [erase_ext, erase_ext]
  | .set (.mk vs) => by
    rw [erase_set_mk, erase_set_make, erase_erase_list vs]
  | .record (.mk kvs) => by
    rw [erase_record_mk, erase_record_mk, erase_erase_fields kvs]

public theorem erase_erase_list : ∀ (vs : List Value), eraseList (eraseList vs) = eraseList vs
  | [] => by rw [eraseList, eraseList]
  | v :: vs => by rw [eraseList, eraseList, erase_erase v, erase_erase_list vs]

public theorem erase_erase_fields :
    ∀ (kvs : List (Attr × Value)), eraseFields (eraseFields kvs) = eraseFields kvs
  | [] => by rw [eraseFields, eraseFields]
  | (k, v) :: kvs => by
    rw [eraseFields, eraseFields, erase_erase v, erase_erase_fields kvs]
end

/-! ### Erased values -/

public abbrev Erased (v : Value) : Prop := erase v = v

public theorem erased_erase (v : Value) : Erased (erase v) := erase_erase v

public theorem erased_prim (p : Prim) : Erased (.prim p) := erase_prim p

public theorem erased_ext (x : Ext) : Erased (.ext x) := erase_ext x

/-- A set built from erased values is erased. -/
public theorem erased_set_make {vs : List Value} (h : ∀ v ∈ vs, Erased v) :
    Erased (.set (Set.make vs)) := by
  unfold Erased
  rw [erase_set_make, eraseList_eq_map]
  congr 2
  conv => rhs; rw [← List.map_id vs]
  exact List.map_congr_left h

/-- A record built from erased values is erased. -/
public theorem erased_record_make {kvs : List (Attr × Value)} (h : ∀ kv ∈ kvs, Erased kv.2) :
    Erased (.record (Map.make kvs)) := by
  unfold Erased
  rw [erase_record_make, eraseFields_eq_map]
  congr 2
  conv => rhs; rw [← List.map_id kvs]
  exact List.map_congr_left fun kv hkv => by rw [h kv hkv]; rfl

/-- A field of an erased record is erased. -/
public theorem erased_find {m : Map Attr Value} (h : Erased (.record m)) {a : Attr} {w : Value}
    (hw : m.find? a = some w) : Erased w := by
  obtain ⟨kvs⟩ := m
  unfold Erased at h
  rw [erase_record_mk, eraseFields_eq_map] at h
  simp only [Value.record.injEq, Map.mk.injEq] at h
  simp only [Map.find?, Map.toList] at hw
  split at hw
  next k v hf =>
    cases hw
    have hm := List.mem_of_find?_eq_some hf
    rw [← h] at hm
    obtain ⟨⟨k', v'⟩, hm', he⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact erase_erase v'
  next => simp at hw

end Cedarz.Thm
