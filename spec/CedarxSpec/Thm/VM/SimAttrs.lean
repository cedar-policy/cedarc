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
  CedarxSpec.Thm.VM.SimAttrs — `SimOK` for the attribute and tag
  opcodes: `getAttr` (`getatr`), `hasAttr` (`hasatr`), `hasAttrs` (`hasatc`),
  `hasTag` (`hastag`), `getTag` (`gettag`).

  * Record base: `recFind_vcorr` / `recFind_isSome_vcorr` relate `recFind` to
    `Map.find?` / `Map.contains`. `getAttr` pushes the found ref as a cell
    (`vcorr_cellFromRef`); the abstract side pushes `erase v₁`, which is `v₁`
    because a canonical value held by an arena is already erased (`erase_self`).
  * Entity base (`getAttr`, `getTag`): the `StoreCorr` query lemmas give the
    store ref of `erase v` for the raw Cedar value `v`; `erase v` is canonical
    because `v` is an attribute or tag of an entity of `env.es` (`EnvRel.ents`,
    `erase_canonical`). The ref is inlined (bool, int) or copied into the working
    arena (`fetch_rel`) with `copyValue_vcorr_sq`, whose `UInt32` bound on the
    result arena is the `Fits` hypothesis.
  * `hasAttrs`: `hasAttrChainP` walks the working arena and switches to the
    store arena (`hasAttrChainStoreP`) at the first entity. Cedar walks raw
    entity values, the store holds erased ones; `loop_erase` shows
    `hasAttrs.loop` is invariant under `erase` (it reads only record keys and
    UIDs). Where Cedar raises a type error (a non-record, non-entity value
    before the end of the chain) the abstract step faults, so the VM's `false`
    there is unconstrained.
-/
module

public import CedarxSpec.Thm.VM.SimFrame
import CedarxSpec.Thm.VM.SimScalar
import all CedarxSpec.Thm.VM.SimFrame
import all CedarxSpec.Semantics.InstrSem
import all CedarxSpec.Semantics.PackedSem
import all CedarxSpec.Exec.Load
import all CedarxSpec.Exec.VM
import all CedarxSpec.Exec.Arena
import all CedarxSpec.Exec.Store
import all CedarxSpec.Thm.VM.ValCorr
import all CedarxSpec.Thm.VM.ValCorrEq
import all CedarxSpec.Thm.VM.ValCorrBasic
import all CedarxSpec.Thm.VM.ValCorrCopy
import all CedarxSpec.Thm.VM.ArenaWF
import all CedarxSpec.Thm.VM.StoreCorr
import all Cedar.Spec.Evaluator
import all Cedar.Spec.Entities
import all Cedar.Data.Map
import Cedar.Thm.Data.Map
import Cedar.Thm.Data.Set

namespace Cedarx.Simulate

open Cedar.Spec
open Cedar.Data
open Cedarx.Packed
open Cedarx.InstrSem

/-! ### Cells from refs -/

/-- `cellFromRef` turns a ref holding `v` into a cell holding `v`. -/
private theorem vcorr_cellFromRef {a : Arena} {v : Value} {r : Ref} (h : VCorr a v r) :
    CellCorr a v (cellFromRef a r).1 (cellFromRef a r).2 := by
  have ht := h.tag
  by_cases hb : valTag v = TAG_BOOL
  · obtain ⟨b, rfl⟩ := tagOf_bool hb
    simp only [VCorr] at h
    simp [cellFromRef, CellCorr, h.1, h.2.2]
  cases hn : isNum (valTag v)
  case true =>
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (isNum_valTag.mp hn)
    have : cellFromRef a r = (valTag v, i.toUInt64) := by
      simp [cellFromRef, ht, hb, hn, h.num hi]
    rw [this]
    exact cell_of_num hi
  have : cellFromRef a r = (valTag v, r.toUInt64) := by
    simp [cellFromRef, ht, hb, hn]
  rw [this]
  exact cell_of_vcorr hb hn h

/-! ### Erasure on values already held by an arena -/

mutual
/-- A canonical value held by an arena is already erased. -/
private theorem erase_self (a : Arena) :
    ∀ (v : Value) (r : Ref), VCorr a v r → Canonical v → erase v = v
  | .prim p, _, _, _ => by simp [erase]
  | .ext (.ipaddr ip), _, _, _ => by simp [erase]
  | .ext (.decimal _), _, _, _ => by simp [erase]
  | .ext (.datetime _), _, _, _ => by simp [erase]
  | .ext (.duration _), _, _, _ => by simp [erase]
  | .set (.mk vs), r, h, hc => by
    simp only [Canonical] at hc
    have hall : AllIn a vs (a.setElems r) := by simp only [VCorr] at h; exact h.2.2.2.2.1
    rw [erase, eraseList_self a vs _ hall hc.2]
    exact congrArg Value.set (Set.make_elts hc.1)
  | .record (.mk kvs), r, h, hc => by
    simp only [Canonical] at hc
    have hall : FieldsIn a kvs (a.recFields r) := by simp only [VCorr] at h; exact h.2.2.2.2.1
    rw [erase, eraseFields_self a kvs _ hall hc.2]

private theorem eraseList_self (a : Arena) :
    ∀ (vs : List Value) (refs : List Ref), AllIn a vs refs → CanonicalList vs → eraseList vs = vs
  | [], _, _, _ => by simp [eraseList]
  | v :: vs, refs, h, hc => by
    simp only [AllIn] at h
    simp only [CanonicalList] at hc
    obtain ⟨e, _, he⟩ := h.1
    rw [eraseList, erase_self a v e he hc.1, eraseList_self a vs refs h.2 hc.2]

private theorem eraseFields_self (a : Arena) :
    ∀ (kvs : List (Attr × Value)) (fs : List (Ref × Ref)), FieldsIn a kvs fs →
      CanonicalFields kvs → eraseFields kvs = kvs
  | [], _, _, _ => by simp [eraseFields]
  | (k, v) :: kvs, fs, h, hc => by
    simp only [FieldsIn] at h
    simp only [CanonicalFields] at hc
    obtain ⟨f, _, _, hf⟩ := h.1
    rw [eraseFields, erase_self a v f.2 hf hc.1, eraseFields_self a kvs fs h.2 hc.2]
end

/-- A canonical record is well-formed. -/
private theorem canonical_wf {m : Map Attr Value} (hc : Canonical (.record m)) : m.WellFormed := by
  rcases m with ⟨kvs⟩
  simp only [Canonical] at hc
  exact hc.1

/-! ### Entity attribute and tag values satisfy `InputOK` -/

private theorem attr_inputOK {env : Env} {envP : SemEnv} (henv : EnvRel env envP)
    {u : EntityUID} {d : EntityData} {k : Attr} {v : Value}
    (hd : env.es.find? u = some d) (hv : d.attrs.find? k = some v) : InputOK v :=
  (henv.ents (u, d) (Map.find?_mem_toList hd)).1 (k, v) (Map.find?_mem_toList hv)

private theorem tag_inputOK {env : Env} {envP : SemEnv} (henv : EnvRel env envP)
    {u : EntityUID} {d : EntityData} {k : Tag} {v : Value}
    (hd : env.es.find? u = some d) (hv : d.tags.find? k = some v) : InputOK v :=
  (henv.ents (u, d) (Map.find?_mem_toList hd)).2 (k, v) (Map.find?_mem_toList hv)

private theorem getAttr_uid_ok {u : EntityUID} {k : Attr} {es : Entities} {v : Value}
    (h : getAttr (.prim (.entityUID u)) k es = .ok v) :
    ∃ d, es.find? u = some d ∧ d.attrs.find? k = some v := by
  rw [getAttr_uid] at h
  cases hd : es.find? u with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only [Map.findOrErr] at h
    split at h
    · next v' hv' => cases h; exact ⟨d, rfl, hv'⟩
    · cases h

private theorem getTag_ok {u : EntityUID} {k : Tag} {es : Entities} {v : Value}
    (h : getTag u k es = .ok v) :
    ∃ d, es.find? u = some d ∧ d.tags.find? k = some v := by
  rw [getTag_eq] at h
  cases hd : es.find? u with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only [Map.findOrErr] at h
    split at h
    · next v' hv' => cases h; exact ⟨d, rfl, hv'⟩
    · cases h

/-! ### Fetching a store value onto the stack -/

/-- The packed result of `getatr` (entity base) and `gettag` once the store ref
    `sr` is found, writing cell `k` and leaving height `k + 1`. -/
private def fetchOut (store : Store) (sr : Ref) (pc k : Nat) (tags : ByteArray)
    (pays : Array UInt64) (arena : Arena) : StepOut :=
  let st := store.arena.tag sr
  if st == TAG_BOOL then
    .next ⟨pc, k + 1, tags.set! k TAG_BOOL, pays.set! k (if store.arena.readBool sr then 1 else 0), arena⟩
  else if isNum st then
    .next ⟨pc, k + 1, tags.set! k st, pays.set! k (store.arena.readInt sr).toUInt64, arena⟩
  else
    match copyValue (store.arena.size * store.arena.size + 1) store.arena sr arena with
    | some (a2, r) =>
      if a2.fits then .next ⟨pc, k + 1, tags.set! k st, pays.set! k r.toUInt64, a2⟩
      else .halt .outOfMemory a2
    | none => .halt .outOfFuel default

/-- The common tail of `getatr` (entity base) and `gettag`: a store ref `sr`
    holding the canonical `w` is written into the cell at the height of `vs`,
    inline for booleans and numbers, copied into the working arena otherwise. -/
private theorem fetch_rel {cap pc : Nat} {lits : Array Lit} {refs : Array Ref} {tags : ByteArray}
    {pays : Array UInt64} {vs : List Value} {arena : Arena} {store : Store} {w : Value} {sr : Ref}
    (hts : tags.size = cap) (hps : pays.size = cap) (hlen : vs.length < cap)
    (hst : StackRel arena tags pays vs) (hl : LitsRel arena lits refs)
    (hw : VCorr store.arena w sr) (hc : Canonical w)
    (hfit : Fits (fetchOut store sr pc vs.length tags pays arena)) :
    StepRel cap lits refs (.next { pc := pc, stack := w :: vs })
      (fetchOut store sr pc vs.length tags pays arena) := by
  have ht := hw.tag
  simp only [fetchOut, ht] at hfit ⊢
  by_cases hb : valTag w = TAG_BOOL
  · obtain ⟨b, rfl⟩ := tagOf_bool hb
    simp only [VCorr] at hw
    simp only [hb, beq_self_eq_true, ite_true, StepRel]
    refine rel_put hts hps hlen hst hl ?_ hc
    rw [hw.2.2]; exact cell_bool b
  have hb' : (valTag w == TAG_BOOL) = false := by simpa using hb
  cases hn : isNum (valTag w)
  case true =>
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (isNum_valTag.mp hn)
    simp only [hb', Bool.false_eq_true, ite_false, ite_true, StepRel, hw.num hi]
    exact rel_put hts hps hlen hst hl (cell_of_num hi) hc
  simp only [hb', hn, Bool.false_eq_true, ite_false] at hfit ⊢
  obtain ⟨a', r', hcp, he, hv⟩ := copyValue_vcorr_sq (dst := arena) hw (Nat.le_refl _)
  rw [hcp] at hfit ⊢
  cases hf : a'.fits
  · simp only [hf, Bool.false_eq_true, ite_false, StepRel]
  simp only [hf, ite_true, Fits] at hfit
  simp only [hf, ite_true, StepRel]
  exact rel_put hts hps hlen (hst.extend he) (hl.extend he)
    (cell_of_vcorr hb hn (hv hfit)) hc

/-! ### `getAttr` -/

private theorem getAttr_other {v : Value} {k : Attr} {es : Entities}
    (hr : ∀ m, v ≠ .record m) (hu : ∀ u, v ≠ .prim (.entityUID u)) :
    getAttr v k es = .error .typeError := by
  unfold getAttr attrsOf
  split
  · next m => exact absurd rfl (hr m)
  · next u => exact absurd rfl (hu u)
  · rfl

private theorem getAttr_record (m : Map Attr Value) (k : Attr) (es : Entities) :
    getAttr (.record m) k es =
      (match m.find? k with | some v => .ok v | none => .error .attrDoesNotExist) := by
  cases h : m.find? k <;> simp [getAttr, attrsOf, Map.findOrErr, h, bind, Except.bind]

public theorem sim_getAttr (a : Attr) (h : AttrHint) : SimOK (.getAttr a h) := by
  sim_intro_env
  simp only [toPInstr, exec1] at hfit ⊢
  rcases stk with _ | ⟨v, rest⟩
  · simp [stepRel_fault]
  obtain ⟨h₁, hc₁, hrest⟩ := hst
  simp only [List.length_cons, stepInstr, Nat.add_sub_cancel] at hfit hlen ⊢
  by_cases hrec : ∃ m, v = .record m
  · obtain ⟨m, rfl⟩ := hrec
    simp only [CellCorr, valTag] at h₁
    obtain ⟨ht, hv⟩ := h₁
    have ⟨hnone, hsome⟩ := recFind_vcorr (k := a) (canonical_wf hc₁) hv
    simp only [ht, beq_self_eq_true, ite_true, getAttr_record] at hfit ⊢
    cases hfind : recFind arena (pays[rest.length]!).toUInt32
        (arena.recCount (pays[rest.length]!).toUInt32) a 0 with
    | none =>
      rw [hnone.mp hfind]
      simp only [finish, StepRel, OutRel]
    | some vr =>
      obtain ⟨v₁, hf, hv₁⟩ := hsome vr hfind
      have hc₂ := canonical_find hc₁ hf
      rw [hf]
      simp only [finish, StepRel, erase_self arena v₁ vr hv₁ hc₂]
      exact rel_put hts hps (by omega) hrest hl (vcorr_cellFromRef hv₁) hc₂
  by_cases huid : ∃ u, v = .prim (.entityUID u)
  · obtain ⟨u, rfl⟩ := huid
    simp only [CellCorr, valTag, VCorr, UidAt] at h₁
    obtain ⟨ht, -, -, -, hty, heid⟩ := h₁
    simp only [ht, hty, heid, show (TAG_UID == TAG_REC) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false] at hfit ⊢
    have hsc := henv.store
    cases hex : envP.store.exists? (encName u.ty) u.eid with
    | false =>
      rw [getAttr_missing hsc hex]
      simp [finish, StepRel, OutRel]
    | true =>
      simp only [hex, Bool.not_true, Bool.false_eq_true, ite_false] at hfit ⊢
      cases hr : envP.store.attrRef? (encName u.ty) u.eid a with
      | none =>
        rw [attrRef?_none hsc hex hr]
        simp [finish, StepRel, OutRel]
      | some sr =>
        obtain ⟨v₁, hg, hv₁⟩ := attrRef?_some hsc hr
        obtain ⟨d, hd, hf⟩ := getAttr_uid_ok hg
        have hc₂ := erase_canonical (attr_inputOK henv hd hf).2
        rw [hg]
        simp only [hr] at hfit
        simp only [finish]
        exact fetch_rel hts hps (by omega) hrest hl hv₁ hc₂ hfit
  rw [getAttr_other (fun m h => hrec ⟨m, h⟩) (fun u h => huid ⟨u, h⟩), finish_fault]
  exact stepRel_fault _

/-! ### `hasAttr` -/

private theorem hasAttr_record (m : Map Attr Value) (k : Attr) (es : Entities) :
    hasAttr (.record m) k es = .ok (.prim (.bool (m.contains k))) := by
  simp [hasAttr, attrsOf, bind, Except.bind]

private theorem hasAttr_uid (u : EntityUID) (k : Attr) (es : Entities) :
    hasAttr (.prim (.entityUID u)) k es = .ok (.prim (.bool ((es.attrsOrEmpty u).contains k))) := by
  simp [hasAttr, attrsOf, bind, Except.bind]

private theorem hasAttr_other {v : Value} {k : Attr} {es : Entities}
    (hr : ∀ m, v ≠ .record m) (hu : ∀ u, v ≠ .prim (.entityUID u)) :
    hasAttr v k es = .error .typeError := by
  unfold hasAttr attrsOf
  split
  · next m => exact absurd rfl (hr m)
  · next u => exact absurd rfl (hu u)
  · rfl

public theorem sim_hasAttr (a : Attr) : SimOK (.hasAttr a) := by
  sim_intro_env
  simp only [toPInstr, exec1]
  rcases stk with _ | ⟨v, rest⟩
  · simp [stepRel_fault]
  obtain ⟨h₁, hc₁, hrest⟩ := hst
  simp only [List.length_cons, stepInstr, Nat.add_sub_cancel] at hlen ⊢
  by_cases hrec : ∃ m, v = .record m
  · obtain ⟨m, rfl⟩ := hrec
    simp only [CellCorr, valTag] at h₁
    obtain ⟨ht, hv⟩ := h₁
    simp only [ht, beq_self_eq_true, ite_true, hasAttr_record, finish, erase_prim, StepRel,
      recFind_isSome_vcorr (canonical_wf hc₁) hv]
    exact rel_put hts hps (by omega) hrest hl (cell_bool _) (canonical_prim _)
  by_cases huid : ∃ u, v = .prim (.entityUID u)
  · obtain ⟨u, rfl⟩ := huid
    simp only [CellCorr, valTag, VCorr, UidAt] at h₁
    obtain ⟨ht, -, -, -, hty, heid⟩ := h₁
    simp only [ht, hty, heid, show (TAG_UID == TAG_REC) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false, hasAttr_uid, finish, erase_prim,
      StepRel, hasAttr_eq henv.store]
    exact rel_put hts hps (by omega) hrest hl (cell_bool _) (canonical_prim _)
  rw [hasAttr_other (fun m h => hrec ⟨m, h⟩) (fun u h => huid ⟨u, h⟩), finish_fault]
  exact stepRel_fault _

/-! ### `hasTag` and `getTag` -/

private theorem apply₂_tag_err {op : BinaryOp} (hop : op = .hasTag ∨ op = .getTag)
    {v₁ v₂ : Value} (es : Entities)
    (hn : ¬ ∃ u t, v₁ = .prim (.entityUID u) ∧ v₂ = .prim (.string t)) :
    apply₂ op v₁ v₂ es = .error .typeError := by
  rcases hop with rfl | rfl <;> (unfold apply₂; split <;> simp_all)

public theorem sim_hasTag : SimOK .hasTag := by
  sim_intro_env
  simp only [toPInstr, exec1, binary]
  sim_bin
  by_cases hut : ∃ u t, v₁ = .prim (.entityUID u) ∧ v₂ = .prim (.string t)
  case neg =>
    rw [apply₂_tag_err (op := .hasTag) (by simp) _ hut, finish_fault]
    exact stepRel_fault _
  obtain ⟨u, t, rfl, rfl⟩ := hut
  simp only [CellCorr, valTag, VCorr, UidAt, StrAt] at h₁ h₂
  obtain ⟨-, -, -, -, hty, heid⟩ := h₁
  obtain ⟨-, -, -, hstr⟩ := h₂
  simp only [apply₂, hasTag, stepInstr, Nat.add_sub_cancel, sub_two, hty, heid, hstr,
    hasTag_eq henv.store, finish, erase_prim, StepRel]
  exact rel_put hts hps (by omega) hrest hl (cell_bool _) (canonical_prim _)

public theorem sim_getTag : SimOK .getTag := by
  sim_intro_env
  simp only [toPInstr, exec1, binary] at hfit ⊢
  sim_bin
  by_cases hut : ∃ u t, v₁ = .prim (.entityUID u) ∧ v₂ = .prim (.string t)
  case neg =>
    rw [apply₂_tag_err (op := .getTag) (by simp) _ hut, finish_fault]
    exact stepRel_fault _
  obtain ⟨u, t, rfl, rfl⟩ := hut
  simp only [CellCorr, valTag, VCorr, UidAt, StrAt] at h₁ h₂
  obtain ⟨-, -, -, -, hty, heid⟩ := h₁
  obtain ⟨-, -, -, hstr⟩ := h₂
  simp only [apply₂, stepInstr, Nat.add_sub_cancel, sub_two, hty, heid, hstr] at hfit ⊢
  have hsc := henv.store
  cases hex : envP.store.exists? (encName u.ty) u.eid with
  | false =>
    rw [getTag_missing hsc hex]
    simp [finish, StepRel, OutRel]
  | true =>
    simp only [hex, Bool.not_true, Bool.false_eq_true, ite_false] at hfit ⊢
    cases hr : envP.store.tagRef? (encName u.ty) u.eid t with
    | none =>
      rw [tagRef?_none hsc hex hr]
      simp [finish, StepRel, OutRel]
    | some sr =>
      obtain ⟨v, hg, hv⟩ := tagRef?_some hsc hr
      obtain ⟨d, hd, hf⟩ := getTag_ok hg
      have hc := erase_canonical (tag_inputOK henv hd hf).2
      rw [hg]
      simp only [hr] at hfit
      simp only [finish]
      exact fetch_rel hts hps (by omega) hrest hl hv hc hfit

/-! ### `hasAttrs` -/

/-- `hasAttrs.loop` returns a boolean or a type error. -/
private theorem loop_cases (es : Entities) : ∀ (as : List Attr) (v : Value),
    (∃ b : Bool, hasAttrs.loop v as es = .ok (.prim (.bool b))) ∨
      hasAttrs.loop v as es = .error .typeError
  | [], _ => .inl ⟨true, by simp [hasAttrs.loop]⟩
  | a :: as, v => by
    simp only [hasAttrs.loop]
    split
    · split
      · exact loop_cases es as _
      · exact .inl ⟨false, rfl⟩
    · exact .inr rfl

private theorem loop_other {v : Value} {a : Attr} {as : List Attr} {es : Entities}
    (hr : ∀ m, v ≠ .record m) (hu : ∀ u, v ≠ .prim (.entityUID u)) :
    hasAttrs.loop v (a :: as) es = .error .typeError := by
  simp only [hasAttrs.loop]
  have : attrsOf v (fun uid => .ok (es.attrsOrEmpty uid)) = .error .typeError := by
    unfold attrsOf
    split
    · next m => exact absurd rfl (hr m)
    · next u => exact absurd rfl (hu u)
    · rfl
  rw [this]

private theorem find?_eraseFields (k : Attr) : ∀ kvs : List (Attr × Value),
    (Map.mk (eraseFields kvs)).find? k = ((Map.mk kvs).find? k).map erase
  | [] => rfl
  | (k', v) :: kvs => by
    have ih := find?_eraseFields k kvs
    simp only [Map.find?, Map.toList, eraseFields, List.find?_cons] at ih ⊢
    by_cases h : k' = k
    · subst h; simp
    · have h' : (k' == k) = false := by simpa using h
      simp only [h']
      exact ih

/-- `hasAttrs.loop` only looks at record keys and entity UIDs, which `erase`
    keeps. -/
private theorem loop_erase (es : Entities) : ∀ (as : List Attr) (v : Value),
    hasAttrs.loop (erase v) as es = hasAttrs.loop v as es
  | [], _ => by simp [hasAttrs.loop]
  | a :: as, v => by
    rcases v with ⟨p⟩ | ⟨⟨vs⟩⟩ | ⟨⟨kvs⟩⟩ | ⟨x⟩
    · simp [erase]
    · simp [erase, hasAttrs.loop, attrsOf]
    · rw [erase]
      simp only [hasAttrs.loop, attrsOf, find?_eraseFields]
      cases (Map.mk kvs).find? a with
      | none => rfl
      | some v₁ => exact loop_erase es as v₁
    · cases x <;> simp [erase, hasAttrs.loop, attrsOf]

/-- The store half of the chain: from a store ref holding a canonical `w`,
    `hasAttrChainStoreP` computes what `hasAttrs.loop` computes on `w`. -/
private theorem chainStore_ok {store : Store} {es : Entities} (hsc : StoreCorr store es)
    (hents : ∀ u d k v, es.find? u = some d → d.attrs.find? k = some v → RecSorted v) :
    ∀ (as : List Attr) (w : Value) (sr : Ref) (b : Bool), VCorr store.arena w sr → Canonical w →
      hasAttrs.loop w as es = .ok (.prim (.bool b)) →
      hasAttrChainStoreP store (store.arena.tag sr) sr as = b
  | [], w, sr, b, _, _, h => by
    simp only [hasAttrs.loop] at h
    cases h; simp [hasAttrChainStoreP]
  | a :: as, w, sr, b, hw, hc, h => by
    have ht := hw.tag
    by_cases hrec : ∃ m, w = .record m
    · obtain ⟨m, rfl⟩ := hrec
      rw [ht]
      simp only [valTag, hasAttrChainStoreP, beq_self_eq_true, ite_true]
      have ⟨hnone, hsome⟩ := recFind_vcorr (k := a) (canonical_wf hc) hw
      simp only [hasAttrs.loop, attrsOf] at h
      cases hfind : recFind store.arena sr (store.arena.recCount sr) a 0 with
      | none =>
        rw [hnone.mp hfind] at h
        cases h; rfl
      | some vr =>
        obtain ⟨v₁, hf, hv₁⟩ := hsome vr hfind
        rw [hf] at h
        exact chainStore_ok hsc hents as v₁ vr b hv₁ (canonical_find hc hf) h
    by_cases huid : ∃ u, w = .prim (.entityUID u)
    · obtain ⟨u, rfl⟩ := huid
      simp only [VCorr, UidAt] at hw
      rw [ht]
      simp only [valTag, hasAttrChainStoreP, show (TAG_UID == TAG_REC) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false, hw.2.2.2.1, hw.2.2.2.2]
      simp only [hasAttrs.loop, attrsOf, Entities.attrsOrEmpty] at h
      rcases hsc.cases u with ⟨h1, h2⟩ | ⟨e, d, h1, h2, hcorr⟩
      · rw [h2] at h
        have : store.attrRef? (encName u.ty) u.eid a = none := by
          unfold Store.attrRef?; rw [h1]
        rw [this]
        cases h; rfl
      · rw [h2] at h
        rw [attrRef?_eq_kvFind h1]
        rcases hcorr.2.1.cases a with ⟨k1, k2⟩ | ⟨r, v₁, k1, k2, hv₁⟩
        · rw [k1]; rw [k2] at h
          cases h; rfl
        · rw [k1]; rw [k2] at h
          simp only at h ⊢
          rw [← loop_erase] at h
          exact chainStore_ok hsc hents as (erase v₁) r b hv₁
            (erase_canonical (hents u d a v₁ h2 k2)) h
    rw [loop_other (fun m h => hrec ⟨m, h⟩) (fun u h => huid ⟨u, h⟩)] at h
    cases h

/-- The working-arena half of the chain. -/
private theorem chain_ok {arena : Arena} {store : Store} {es : Entities} (hsc : StoreCorr store es)
    (hents : ∀ u d k v, es.find? u = some d → d.attrs.find? k = some v → RecSorted v) :
    ∀ (as : List Attr) (w : Value) (pb : Ref) (b : Bool), VCorr arena w pb → Canonical w →
      hasAttrs.loop w as es = .ok (.prim (.bool b)) →
      hasAttrChainP arena store (arena.tag pb) pb as = b
  | [], w, sr, b, _, _, h => by
    simp only [hasAttrs.loop] at h
    cases h; simp [hasAttrChainP]
  | a :: as, w, pb, b, hw, hc, h => by
    have ht := hw.tag
    by_cases hrec : ∃ m, w = .record m
    · obtain ⟨m, rfl⟩ := hrec
      rw [ht]
      simp only [valTag, hasAttrChainP, beq_self_eq_true, ite_true]
      have ⟨hnone, hsome⟩ := recFind_vcorr (k := a) (canonical_wf hc) hw
      simp only [hasAttrs.loop, attrsOf] at h
      cases hfind : recFind arena pb (arena.recCount pb) a 0 with
      | none =>
        rw [hnone.mp hfind] at h
        cases h; rfl
      | some vr =>
        obtain ⟨v₁, hf, hv₁⟩ := hsome vr hfind
        rw [hf] at h
        exact chain_ok hsc hents as v₁ vr b hv₁ (canonical_find hc hf) h
    by_cases huid : ∃ u, w = .prim (.entityUID u)
    · obtain ⟨u, rfl⟩ := huid
      simp only [VCorr, UidAt] at hw
      rw [ht]
      simp only [valTag, hasAttrChainP, show (TAG_UID == TAG_REC) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false, hw.2.2.2.1, hw.2.2.2.2]
      simp only [hasAttrs.loop, attrsOf, Entities.attrsOrEmpty] at h
      rcases hsc.cases u with ⟨h1, h2⟩ | ⟨e, d, h1, h2, hcorr⟩
      · rw [h2] at h
        have : store.attrRef? (encName u.ty) u.eid a = none := by
          unfold Store.attrRef?; rw [h1]
        rw [this]
        cases h; rfl
      · rw [h2] at h
        rw [attrRef?_eq_kvFind h1]
        rcases hcorr.2.1.cases a with ⟨k1, k2⟩ | ⟨r, v₁, k1, k2, hv₁⟩
        · rw [k1]; rw [k2] at h
          cases h; rfl
        · rw [k1]; rw [k2] at h
          simp only at h ⊢
          rw [← loop_erase] at h
          exact chainStore_ok hsc hents as (erase v₁) r b hv₁
            (erase_canonical (hents u d a v₁ h2 k2)) h
    rw [loop_other (fun m h => hrec ⟨m, h⟩) (fun u h => huid ⟨u, h⟩)] at h
    cases h

public theorem sim_hasAttrs (a : Attr) (as : List Attr) : SimOK (.hasAttrs a as) := by
  sim_intro_env
  simp only [toPInstr, exec1]
  rcases stk with _ | ⟨v, rest⟩
  · simp [stepRel_fault]
  obtain ⟨h₁, hc₁, hrest⟩ := hst
  simp only [List.length_cons, stepInstr, Nat.add_sub_cancel] at hlen ⊢
  simp only [Cedar.Spec.hasAttrs]
  rcases loop_cases env.es (a :: as) v with ⟨b, hb⟩ | he
  case inr => rw [he, finish_fault]; exact stepRel_fault _
  have hvr : (∃ m, v = .record m) ∨ (∃ u, v = .prim (.entityUID u)) := by
    by_cases hrec : ∃ m, v = .record m
    · exact .inl hrec
    by_cases huid : ∃ u, v = .prim (.entityUID u)
    · exact .inr huid
    rw [loop_other (fun m h => hrec ⟨m, h⟩) (fun u h => huid ⟨u, h⟩)] at hb
    cases hb
  have hvc : VCorr arena v (pays[rest.length]!).toUInt32 ∧ tags.get! rest.length = valTag v := by
    rcases hvr with ⟨m, rfl⟩ | ⟨u, rfl⟩ <;> (simp only [CellCorr] at h₁; exact ⟨h₁.2, h₁.1⟩)
  have htag : tags.get! rest.length = arena.tag (pays[rest.length]!).toUInt32 := by
    rw [hvc.2, hvc.1.tag]
  have hch := chain_ok (arena := arena) henv.store
    (fun u d k v hd hv => (attr_inputOK henv hd hv).2) (a :: as) v _ b hvc.1 hc₁ hb
  rw [hb, htag, hch]
  simp only [finish, erase_prim, StepRel]
  exact rel_put hts hps (by omega) hrest hl (cell_bool _) (canonical_prim _)

end Cedarx.Simulate
