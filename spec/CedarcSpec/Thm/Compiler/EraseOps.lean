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
  CedarcSpec.Thm.Compiler.EraseOps — untyped facts about `InstrSem.erase`.

  * `eraseList_eq_map`, `eraseFields_eq_map`: the mutual helpers are `List.map`.
  * `erase_set_make`, `erase_record_make`: erasure commutes with `Set.make` and
    `Map.make` (`Map.make` canonicalizes by key and `erase` only changes values).
  * `erase_erase`: `erase` is idempotent.
  * `getAttr_erase`, `hasAttr_erase`, `hasAttrs_erase`: the attribute operators
    read only record keys and entity UIDs, which `erase` keeps. Results are
    compared after `Except.map erase`.
  * `EsCanonical`, `InputsCanonical`, and closure of `Canonical` under
    `Set.make`, `Map.make` and the Cedar operators.
  * `extOpsOf`: a public copy of the non-exposed `Compiler.extOpOf`, so that
    non-module files can state facts about it; `extOpOf_eq_extOpsOf` (visible
    with `import all`) connects the two.
-/
module

public import CedarxSpec.Semantics.InstrSem
public import CedarxSpec.Thm.VM.ValCorrBasic
public import Cedar.Thm.Data.Set
public import Cedar.Thm.Data.Map
public import Cedar.Thm.Data.LT
import all CedarxSpec.Semantics.InstrSem
import all CedarcSpec.Exec.Compiler
import all CedarxSpec.Thm.VM.ValCorrBasic
import all Cedar.Data.Map

namespace Cedarc.Compiler

open Cedarx Cedarx.InstrSem
open Cedar.Spec Cedar.Data
open Cedarx.Packed (Canonical CanonicalList CanonicalFields CanonicalList_iff
  CanonicalFields_iff)

/-! ### The mutual helpers are maps -/

public theorem eraseList_eq_map : ∀ (vs : List Value), eraseList vs = vs.map erase
  | [] => by rw [eraseList]; rfl
  | v :: vs => by rw [eraseList, eraseList_eq_map vs]; rfl

public theorem eraseFields_eq_map :
    ∀ (kvs : List (Attr × Value)), eraseFields kvs = kvs.map (fun kv => (kv.1, erase kv.2))
  | [] => by rw [eraseFields]; rfl
  | (k, v) :: kvs => by rw [eraseFields, eraseFields_eq_map kvs]; rfl

public theorem erase_prim (p : Prim) : erase (.prim p) = .prim p := by rw [erase]

public theorem erase_set_mk (vs : List Value) :
    erase (.set (Set.mk vs)) = .set (Set.make (eraseList vs)) := by rw [erase]

public theorem erase_record_mk (kvs : List (Attr × Value)) :
    erase (.record (Map.mk kvs)) = .record (Map.mk (eraseFields kvs)) := by rw [erase]

/-! ### `Set.make` and `Map.make` -/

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

/-! ### Idempotence -/

mutual
public theorem erase_erase : ∀ (v : Value), erase (erase v) = erase v
  | .prim p => by rw [erase_prim, erase_prim]
  | .ext (.decimal _) => by rw [erase, erase]
  | .ext (.datetime _) => by rw [erase, erase]
  | .ext (.duration _) => by rw [erase, erase]
  | .ext (.ipaddr _) => by rw [erase, erase]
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

/-! ### Attribute operators -/

public theorem find?_eraseFields (k : Attr) : ∀ (kvs : List (Attr × Value)),
    (Map.mk (eraseFields kvs)).find? k = ((Map.mk kvs).find? k).map erase
  | [] => by rw [eraseFields]; rfl
  | (k', v) :: kvs => by
    have ih := find?_eraseFields k kvs
    rw [eraseFields]
    simp only [Map.find?, Map.toList, List.find?_cons] at ih ⊢
    cases (k' == k) with
    | true => rfl
    | false => exact ih

public theorem getAttr_erase (v : Value) (a : Attr) (es : Entities) :
    (getAttr (erase v) a es).map erase = (getAttr v a es).map erase := by
  rcases v with ⟨p⟩ | ⟨⟨vs⟩⟩ | ⟨⟨kvs⟩⟩ | ⟨x⟩
  · rw [erase_prim]
  · rw [erase_set_mk]; rfl
  · rw [erase_record_mk]
    simp only [getAttr, attrsOf, bind, Except.bind, Map.findOrErr, find?_eraseFields]
    cases (Map.mk kvs).find? a with
    | none => rfl
    | some w => simp only [Option.map_some, Except.map, erase_erase]
  · rw [erase]

public theorem hasAttr_erase (v : Value) (a : Attr) (es : Entities) :
    hasAttr (erase v) a es = hasAttr v a es := by
  rcases v with ⟨p⟩ | ⟨⟨vs⟩⟩ | ⟨⟨kvs⟩⟩ | ⟨x⟩
  · rw [erase_prim]
  · rw [erase_set_mk]; rfl
  · rw [erase_record_mk]
    simp only [hasAttr, attrsOf, bind, Except.bind, Map.contains, find?_eraseFields,
      Option.isSome_map]
  · rw [erase]

/-- `hasAttrs.loop` only looks at record keys and entity UIDs, which `erase`
    keeps. -/
public theorem hasAttrs_loop_erase (es : Entities) : ∀ (as : List Attr) (v : Value),
    hasAttrs.loop (erase v) as es = hasAttrs.loop v as es
  | [], _ => by simp [hasAttrs.loop]
  | a :: as, v => by
    rcases v with ⟨p⟩ | ⟨⟨vs⟩⟩ | ⟨⟨kvs⟩⟩ | ⟨x⟩
    · rw [erase_prim]
    · rw [erase_set_mk]; simp [hasAttrs.loop, attrsOf]
    · rw [erase_record_mk]
      simp only [hasAttrs.loop, attrsOf, find?_eraseFields]
      cases (Map.mk kvs).find? a with
      | none => rfl
      | some v₁ => exact hasAttrs_loop_erase es as v₁
    · cases x <;> simp [erase, hasAttrs.loop, attrsOf]

public theorem hasAttrs_erase (v : Value) (a : Attr) (as : List Attr) (es : Entities) :
    hasAttrs (erase v) a as es = hasAttrs v a as es := by
  simp only [hasAttrs, hasAttrs_loop_erase]

/-! ### Canonical inputs -/

/-- Every entity's attribute and tag records are canonical. -/
public def EsCanonical (es : Entities) : Prop :=
  ∀ uid d, es.find? uid = some d → Canonical (.record d.attrs) ∧ Canonical (.record d.tags)

/-- The context and the entity store are canonical: the context and every
    entity's attributes and tags have well-formed sets and maps, recursively,
    and the entity map itself is well-formed (sorted by `EntityUID`, so every
    entry is the one `find?` returns). Cedar's `==` on sets and records is
    structural, so this cannot be dropped: on an unsorted set the compiled code
    and Cedar disagree. Inputs built through `Set.make`/`Map.make` (every Cedar
    frontend) satisfy it. -/
public def InputsCanonical (req : Request) (es : Entities) : Prop :=
  Canonical (.record req.context) ∧ EsCanonical es ∧ es.WellFormed

/-! ### `Canonical` closure -/

public theorem canonical_set_make {vs : List Value} (h : ∀ x ∈ vs, Canonical x) :
    Canonical (.set (Set.make vs)) := by
  have hwf := Set.make_wf vs
  have hmem : ∀ x, x ∈ Set.make vs → x ∈ vs := fun x hx => (Set.mem_make x vs).mp hx
  generalize Set.make vs = S at hwf hmem
  rcases S with ⟨ws⟩
  simp only [Canonical]
  exact ⟨hwf, CanonicalList_iff.mpr fun x hx => h x (hmem x ((Set.mem_set_iff_mem_mk x ws).mpr hx))⟩

public theorem canonical_getAttr {es : Entities} {v w : Value} {a : Attr}
    (hes : EsCanonical es) (hv : Canonical v) (h : getAttr v a es = .ok w) : Canonical w := by
  simp only [getAttr, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    rw [Map.findOrErr_ok_iff_find?_some] at h
    rcases v with ⟨p⟩ | ⟨⟨vs⟩⟩ | ⟨m⟩ | ⟨x⟩
    · cases p <;> simp only [attrsOf, reduceCtorEq] at hr
      rename_i uid
      simp only [Entities.attrs, bind, Except.bind] at hr
      split at hr
      · cases hr
      · rename_i d hd
        cases hr
        rw [Map.findOrErr_ok_iff_find?_some] at hd
        exact Cedarx.Packed.canonical_find (hes uid d hd).1 h
    · simp only [attrsOf, reduceCtorEq] at hr
    · simp only [attrsOf, Except.ok.injEq] at hr
      subst hr
      exact Cedarx.Packed.canonical_find hv h
    · simp only [attrsOf, reduceCtorEq] at hr

public theorem canonical_hasAttr {es : Entities} {v w : Value} {a : Attr}
    (h : hasAttr v a es = .ok w) : Canonical w := by
  simp only [hasAttr, bind, Except.bind] at h
  split at h
  · cases h
  · cases h; simp only [Canonical]

public theorem canonical_hasAttrs_loop {es : Entities} :
    ∀ {as : List Attr} {v w : Value}, hasAttrs.loop v as es = .ok w → Canonical w
  | [], _, _, h => by simp only [hasAttrs.loop, Except.ok.injEq] at h; subst h; simp [Canonical]
  | a :: as, v, w, h => by
    simp only [hasAttrs.loop] at h
    split at h
    · split at h
      · exact canonical_hasAttrs_loop h
      · cases h; simp only [Canonical]
    · cases h

public theorem canonical_hasAttrs {es : Entities} {v w : Value} {a : Attr} {as : List Attr}
    (h : hasAttrs v a as es = .ok w) : Canonical w :=
  canonical_hasAttrs_loop h

public theorem canonical_intOrErr {o : Option Int64} {w : Value} (h : intOrErr o = .ok w) :
    Canonical w := by
  cases o <;> simp only [intOrErr, reduceCtorEq, Except.ok.injEq] at h
  subst h; simp only [Canonical]

public theorem canonical_apply₁ {op : UnaryOp} {v w : Value} (h : apply₁ op v = .ok w) :
    Canonical w := by
  unfold apply₁ at h
  split at h
  all_goals first
    | (cases h; simp only [Canonical])
    | exact canonical_intOrErr h
    | cases h

public theorem canonical_apply₂ {op : BinaryOp} {v₁ v₂ w : Value} {es : Entities}
    (hes : EsCanonical es) (h : apply₂ op v₁ v₂ es = .ok w) : Canonical w := by
  unfold apply₂ at h
  split at h
  all_goals first
    | (cases h; simp only [Canonical])
    | exact canonical_intOrErr h
    | cases h
    | (simp only [inₛ, bind, Except.bind] at h
       split at h
       · cases h
       · cases h; simp only [Canonical])
    | (rename_i uid tag
       simp only [getTag, Entities.tags, bind, Except.bind] at h
       split at h
       · cases h
       · rename_i r hr
         split at hr
         · cases hr
         · rename_i d hd
           cases hr
           rw [Map.findOrErr_ok_iff_find?_some] at hd h
           exact Cedarx.Packed.canonical_find (hes uid d hd).2 h)

theorem canonical_res {α} [Coe α Ext] {o : Option α} {w : Value} (h : res o = .ok w) :
    Canonical w := by
  cases o <;> simp only [res, reduceCtorEq, Except.ok.injEq] at h
  subst h; simp only [Canonical]

/-- The variadic `isInRange` returns a bool when it succeeds. -/
public theorem call_isInRange_bool {vs : List Value} {w : Value}
    (h : call .isInRange vs = .ok w) : ∃ b, w = .prim (.bool b) := by
  rcases vs with _ | ⟨t, _ | ⟨r, rs⟩⟩
  · simp [call] at h
  · simp [call] at h
  simp only [call, bind, Except.bind] at h
  split at h <;> try cases h
  split at h <;> cases h
  exact ⟨_, rfl⟩

public theorem canonical_call {xfn : ExtFun} {vs : List Value} {w : Value}
    (h : call xfn vs = .ok w) : Canonical w := by
  by_cases hx : xfn = .isInRange
  · subst hx
    obtain ⟨b, rfl⟩ := call_isInRange_bool h
    simp only [Canonical]
  unfold call at h
  split at h
  all_goals first
    | exact canonical_res h
    | (cases h; simp only [Canonical])
    | cases h
    | simp_all

/-! ### Extension opcodes -/

/-- Public copy of `Compiler.extOpOf` (which is not exposed), for stating facts
    about the `.call` case of the compiler outside the module system. -/
public def extOpsOf : ExtFun → Nat → Option (List Instr)
  | .offset, _             => some [.ext .offset]
  | .durationSince, _      => some [.ext .durationSince]
  | .lessThan, _           => some [.ext .decimalLt]
  | .lessThanOrEqual, _    => some [.ext .decimalLe]
  | .greaterThan, _        => some [.ext .decimalGt]
  | .greaterThanOrEqual, _ => some [.ext .decimalGe]
  | .toMilliseconds, _     => some [.ext .toMilliseconds]
  | .toSeconds, _          => some [.ext .toSeconds]
  | .toMinutes, _          => some [.ext .toMinutes]
  | .toHours, _            => some [.ext .toHours]
  | .toDays, _             => some [.ext .toDays]
  | .toTime, _             => some [.ext .toTime]
  | .toDate, _             => some [.ext .toDate]
  | .isIpv4, _             => some [.ext .isIpv4]
  | .isIpv6, _             => some [.ext .isIpv6]
  | .isLoopback, _         => some [.ext .isLoopback]
  | .isMulticast, _        => some [.ext .isMulticast]
  | .isInRange, n          => some [.ext (.isInRange n)]
  | .decimal, _            => none
  | .datetime, _           => none
  | .duration, _           => none
  | .ip, _                 => none

/-- `Compiler.extOpOf` is `extOpsOf`. Not public: `Compiler.extOpOf` is not
    exposed; use it from a module that does `import all` of this one. -/
theorem extOpOf_eq_extOpsOf (xfn : ExtFun) (n : Nat) : Compiler.extOpOf xfn n = extOpsOf xfn n := by
  cases xfn <;> rfl

public theorem extOpsOf_cases {xfn : ExtFun} {n : Nat} {ops : List Instr} (h : extOpsOf xfn n = some ops) :
    ops = [] ∨ ∃ op, ops = [.ext op] := by
  cases xfn <;> simp only [extOpsOf, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp

end Cedarc.Compiler