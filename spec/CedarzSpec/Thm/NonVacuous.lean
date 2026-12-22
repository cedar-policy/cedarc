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
  CedarzSpec.Thm.NonVacuous — the hypothesis `Consistent` of `runSym_sound`
  is satisfiable.

  * `concrete_consistent`: a concrete input, as a partial input with no hole
    and no open table (`PRequest.ofRequest`, `PStore.ofEntities`), is
    consistent with itself.
  * `Abstract`: one step that forgets part of a partial input: a request
    variable becomes a hole (`holeVar`), a UID of known type (`uidhVar`) or an
    open record (`orecVar`); a listed attribute or tag value becomes a hole
    (`holeAttr`, `holeTag`); an entity forgets its existence, opens a table and
    drops entries of it (`weakenEnt`); the store opens and drops entities
    (`weakenStore`); the store takes a compiled schema whose checks the entities
    pass (`addSchema`). A new hole is fresh, and the step states the value that `σ` gives it.
  * `abstract_consistent`: a step keeps consistency. So every partial input
    obtained from a concrete input by such steps (`Abstracts`) is consistent
    with that input (`abstracts_consistent`): its completion is the input it
    came from, and the input's well-typedness is unchanged.
-/
module

public import CedarzSpec.Thm.Defs
public import CedarzSpec.Thm.Reduce
public import Cedar.Thm.Data.Map
import all CedarzSpec.Thm.Defs
import all CedarzSpec.Exec.Input
import all CedarzSpec.Exec.Term
import all CedarzSpec.Exec.Reduce
import all CedarxSpec.Semantics.InstrSem
import all Cedar.Data.Map
import all Cedar.Data.Set
import all Cedar.Spec.Entities

namespace Cedarz.Thm

open Cedar.Spec Cedar.Data
open Cedarx Cedarx.InstrSem
open Cedarz

/-! ### A concrete input is consistent with itself -/

theorem find_map_snd {β γ : Type} (l : List (EntityUID × β)) (f : β → γ) (u : EntityUID) :
    ((l.map fun p => (p.1, f p.2)).find? (·.1 == u)).map (·.2) = ((l.find? (·.1 == u)).map (·.2)).map f := by
  rw [← List.find?_pair_map]; cases l.find? (·.1 == u) <;> rfl

theorem ofEntities_find (es : Entities) (u : EntityUID) :
    (PStore.ofEntities es).ents.find? u =
      (es.find? u).map fun d =>
        ({ attrs := d.attrs.toList.map (fun (k, v) => (k, .lit (erase v))),
           tags := d.tags.toList.map (fun (k, v) => (k, .lit (erase v))),
           ancestors := d.ancestors.toList } : PEntity) := by
  simp only [PStore.ofEntities, Map.make_find?_eq_list_find?, map_find_eq es u]
  exact find_map_snd (Map.toList es) (fun d =>
    ({ attrs := d.attrs.toList.map (fun (k, v) => (k, .lit (erase v))),
       tags := d.tags.toList.map (fun (k, v) => (k, .lit (erase v))),
       ancestors := d.ancestors.toList } : PEntity)) u

theorem mem_lits {m : Map Attr Value} (hw : m.WellFormed) {a : Attr} {t : Term}
    (h : (a, t) ∈ m.toList.map (fun (k, v) => (k, Term.lit (erase v)))) :
    ∃ v, m.find? a = some v ∧ t.eval σ es = erase v := by
  obtain ⟨⟨k, v⟩, hm, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨v, (Map.in_list_iff_find?_some hw).mp hm, rfl⟩

theorem lits_wf {m : Map Attr Value} {a : Attr} {t : Term}
    (h : (a, t) ∈ m.toList.map (fun (k, v) => (k, Term.lit (erase v)))) : WF σ es t := by
  obtain ⟨⟨k, v⟩, _, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact wf_lit _

theorem lits_closed {m : Map Attr Value} {a : Attr} (h : m.contains a = true) :
    ∃ t, (a, t) ∈ m.toList.map (fun (k, v) => (k, Term.lit (erase v))) := by
  obtain ⟨v, hv⟩ := Map.contains_iff_some_find?.mp h
  exact ⟨_, List.mem_map.mpr ⟨(a, v), Map.find?_mem_toList hv, rfl⟩⟩

/-- **A concrete input is consistent with itself**, as a partial input with
    no hole and no open table, for any `σ`. The attributes and tags of each
    entity are well-formed maps. -/
public theorem concrete_consistent (req : Request) (es : Entities) (σ : Nat → Value)
    (hwf : ∀ u d, es.find? u = some d → d.attrs.WellFormed ∧ d.tags.WellFormed) :
    Consistent σ es (PRequest.ofRequest req) (PStore.ofEntities es) req := by
  refine ⟨fun v => ?_, fun v => ?_, ⟨fun u pe hpe => ?_, fun u hpe _ => ?_, fun _ h => by cases h⟩⟩
  · cases v <;> rfl
  · cases v <;> exact wf_lit _
  · rw [ofEntities_find] at hpe
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hpe
    obtain ⟨hwa, hwt⟩ := hwf u d hd
    refine ⟨fun b hb => ?_, fun d' hd' a t ht => ?_, fun a t ht => lits_wf ht,
      fun d' hd' _ a hc => ?_, fun d' hd' a t ht => ?_, fun a t ht => lits_wf ht,
      fun d' hd' _ a hc => ?_, fun d' hd' v hv => ?_, fun d' hd' _ v hv => ?_⟩
    · simp only [Option.some.injEq] at hb; subst hb
      simp [Map.contains, hd]
    · rw [hd] at hd'; cases hd'; exact mem_lits hwa ht
    · rw [hd] at hd'; cases hd'; exact lits_closed hc
    · rw [hd] at hd'; cases hd'; exact mem_lits hwt ht
    · rw [hd] at hd'; cases hd'; exact lits_closed hc
    · rw [hd] at hd'; cases hd'
      simpa [Set.contains, Set.toList, List.elem_iff] using hv
    · rw [hd] at hd'; cases hd'
      simpa [Set.contains, Set.toList, List.elem_iff] using hv
  · rw [ofEntities_find] at hpe
    simpa using hpe

/-! ### Holes and freshness -/

mutual
/-- The holes of a term. -/
public def _root_.Cedarz.Term.holes : Term → List Nat
  | .lit _ => []
  | .hole n => [n]
  | .uidh n _ => [n]
  | .orec n fs => n :: Term.holesFields fs
  | .record fs => Term.holesFields fs
  | .set ts => Term.holesList ts
  | .app _ ts => Term.holesList ts
  | .fails _ ts _ => Term.holesList ts
  | .ite a b c => Term.holes a ++ Term.holes b ++ Term.holes c
  | .not a => Term.holes a
  | .and a b => Term.holes a ++ Term.holes b
  | .or a b => Term.holes a ++ Term.holes b

public def _root_.Cedarz.Term.holesList : List Term → List Nat
  | [] => []
  | t :: ts => Term.holes t ++ Term.holesList ts

public def _root_.Cedarz.Term.holesFields : List (String × Term) → List Nat
  | [] => []
  | (_, t) :: fs => Term.holes t ++ Term.holesFields fs
end

/-- `σ` with hole `n` set to `v`. -/
public def upd (σ : Nat → Value) (n : Nat) (v : Value) : Nat → Value :=
  fun m => if m = n then v else σ m

@[simp] theorem upd_same (σ : Nat → Value) (n : Nat) (v : Value) : upd σ n v n = v := by simp [upd]

theorem upd_ne {σ : Nat → Value} {n m : Nat} (v : Value) (h : m ≠ n) : upd σ n v m = σ m := by
  simp [upd, h]

mutual
theorem eval_upd {σ : Nat → Value} {n : Nat} (v : Value) :
    ∀ (t : Term), n ∉ t.holes → t.eval (upd σ n v) es = t.eval σ es
  | .lit _, _ => rfl
  | .hole m, h => by simp only [Term.holes, List.mem_singleton] at h; simp [Term.eval, upd_ne v (Ne.symm h)]
  | .uidh m _, h => by simp only [Term.holes, List.mem_singleton] at h; simp [Term.eval, upd_ne v (Ne.symm h)]
  | .orec m _, h => by
    simp only [Term.holes, List.mem_cons, not_or] at h; simp [Term.eval, upd_ne v (Ne.symm h.1)]
  | .record fs, h => by
    simp only [Term.holes] at h; simp only [Term.eval, evalFields_upd v fs h]
  | .set ts, h => by simp only [Term.holes] at h; simp only [Term.eval, evalList_upd v ts h]
  | .app _ ts, h => by simp only [Term.holes] at h; simp only [Term.eval, evalList_upd v ts h]
  | .fails _ ts _, h => by simp only [Term.holes] at h; simp only [Term.eval, evalList_upd v ts h]
  | .ite a b c, h => by
    simp only [Term.holes, List.mem_append, not_or] at h
    simp only [Term.eval, eval_upd v a h.1.1, eval_upd v b h.1.2, eval_upd v c h.2]
  | .not a, h => by simp only [Term.holes] at h; simp only [Term.eval, eval_upd v a h]
  | .and a b, h => by
    simp only [Term.holes, List.mem_append, not_or] at h
    simp only [Term.eval, eval_upd v a h.1, eval_upd v b h.2]
  | .or a b, h => by
    simp only [Term.holes, List.mem_append, not_or] at h
    simp only [Term.eval, eval_upd v a h.1, eval_upd v b h.2]

theorem evalList_upd {σ : Nat → Value} {n : Nat} (v : Value) :
    ∀ (ts : List Term), n ∉ Term.holesList ts → Term.evalList (upd σ n v) es ts = Term.evalList σ es ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Term.holesList, List.mem_append, not_or] at h
    simp only [Term.evalList, eval_upd v t h.1, evalList_upd v ts h.2]

theorem evalFields_upd {σ : Nat → Value} {n : Nat} (v : Value) :
    ∀ (fs : List (String × Term)), n ∉ Term.holesFields fs →
      Term.evalFields (upd σ n v) es fs = Term.evalFields σ es fs
  | [], _ => rfl
  | (k, t) :: fs, h => by
    simp only [Term.holesFields, List.mem_append, not_or] at h
    simp only [Term.evalFields, eval_upd v t h.1, evalFields_upd v fs h.2]
end

theorem holes_mem_fields {n : Nat} : ∀ {fs : List (String × Term)} {k : String} {t : Term},
    (k, t) ∈ fs → n ∉ Term.holesFields fs → n ∉ t.holes
  | [], _, _, h, _ => by simp at h
  | (k', t') :: fs, k, t, h, hn => by
    simp only [Term.holesFields, List.mem_append, not_or] at hn
    rcases List.mem_cons.mp h with h | h
    · cases h; exact hn.1
    · exact holes_mem_fields h hn.2

mutual
theorem wf_upd {σ : Nat → Value} {n : Nat} (v : Value) :
    ∀ (t : Term), n ∉ t.holes → WF σ es t → WF (upd σ n v) es t
  | .uidh m ty, h, hw => by
    simp only [Term.holes, List.mem_singleton] at h
    simp only [WF] at hw ⊢; rwa [upd_ne v (Ne.symm h)]
  | .orec m fs, h, hw => by
    simp only [Term.holes, List.mem_cons, not_or] at h
    simp only [WF] at hw ⊢
    obtain ⟨⟨mm, hm, hf⟩, hwf⟩ := hw
    refine ⟨⟨mm, by rw [upd_ne v (Ne.symm h.1)]; exact hm, fun k t hkt => ?_⟩, wfFields_upd v fs h.2 hwf⟩
    rw [eval_upd v t (holes_mem_fields hkt h.2)]; exact hf k t hkt
  | .record fs, h, hw => by
    simp only [Term.holes] at h; simp only [WF] at hw ⊢; exact wfFields_upd v fs h hw
  | .ite _ b c, h, hw => by
    simp only [Term.holes, List.mem_append, not_or] at h
    simp only [WF] at hw ⊢
    exact ⟨wf_upd v b h.1.2 hw.1, wf_upd v c h.2 hw.2⟩
  | .lit _, _, _ | .hole _, _, _ | .set _, _, _ | .app _ _, _, _ | .fails _ _ _, _, _
  | .not _, _, _ | .and _ _, _, _ | .or _ _, _, _ => by simp [WF]

theorem wfFields_upd {σ : Nat → Value} {n : Nat} (v : Value) :
    ∀ (fs : List (String × Term)), n ∉ Term.holesFields fs → WFFields σ es fs →
      WFFields (upd σ n v) es fs
  | [], _, _ => trivial
  | (k, t) :: fs, h, ⟨h1, h2⟩ => by
    simp only [Term.holesFields, List.mem_append, not_or] at h
    exact ⟨wf_upd v t h.1 h1, wfFields_upd v fs h.2 h2⟩
end

/-- Hole `n` occurs nowhere in the partial input. -/
public structure Fresh (n : Nat) (preq : PRequest) (pst : PStore) : Prop where
  req : ∀ v, n ∉ (preq.var v).holes
  attrs : ∀ u pe, pst.ents.find? u = some pe → ∀ a t, (a, t) ∈ pe.attrs → n ∉ t.holes
  tags : ∀ u pe, pst.ents.find? u = some pe → ∀ a t, (a, t) ∈ pe.tags → n ∉ t.holes

theorem entOK_upd {σ : Nat → Value} {n : Nat} (v : Value) {u : EntityUID} {pe : PEntity}
    (ha : ∀ a t, (a, t) ∈ pe.attrs → n ∉ t.holes) (ht : ∀ a t, (a, t) ∈ pe.tags → n ∉ t.holes)
    (h : EntOK σ es u pe) : EntOK (upd σ n v) es u pe :=
  ⟨h.exists_,
   fun d hd a t hm => by rw [eval_upd v t (ha a t hm)]; exact h.attrs d hd a t hm,
   fun a t hm => wf_upd v t (ha a t hm) (h.attrsWF a t hm),
   h.attrsClosed,
   fun d hd a t hm => by rw [eval_upd v t (ht a t hm)]; exact h.tags d hd a t hm,
   fun a t hm => wf_upd v t (ht a t hm) (h.tagsWF a t hm),
   h.tagsClosed, h.anc, h.ancClosed⟩

theorem storeOK_upd {σ : Nat → Value} {n : Nat} (v : Value) {preq : PRequest} {pst : PStore}
    (hn : Fresh n preq pst) (h : StoreOK σ es pst) : StoreOK (upd σ n v) es pst :=
  ⟨fun u pe hpe => entOK_upd v (hn.attrs u pe hpe) (hn.tags u pe hpe) (h.listed u pe hpe), h.unlisted,
   h.schema⟩

/-! ### Abstraction steps -/

/-- The partial request with variable `v` set to `t`. -/
public def _root_.Cedarz.PRequest.set (r : PRequest) (v : Var) (t : Term) : PRequest :=
  match v with
  | .principal => { r with principal := t }
  | .action => { r with action := t }
  | .resource => { r with resource := t }
  | .context => { r with context := t }

theorem set_var_same (r : PRequest) (v : Var) (t : Term) : (r.set v t).var v = t := by
  cases v <;> rfl

theorem set_var_ne (r : PRequest) {v w : Var} (t : Term) (h : w ≠ v) : (r.set v t).var w = r.var w := by
  cases v <;> cases w <;> simp_all [PRequest.set, PRequest.var]

/-- `pst'` is `pst` with the entry of `u` replaced by `pe'`. -/
public def StoreUpd (pst pst' : PStore) (u : EntityUID) (pe' : PEntity) : Prop :=
  pst'.isOpen = pst.isOpen ∧ (∀ u', pst'.ents.find? u' = if u' = u then some pe' else pst.ents.find? u') ∧
    pst'.schema = pst.schema

/-- `pe'` knows less than `pe`: it may forget the existence of the entity,
    and a table may open and lose entries. -/
public structure Weaker (pe pe' : PEntity) : Prop where
  exists_ : pe'.exists? = pe.exists? ∨ pe'.exists? = none
  attrs : ∀ x ∈ pe'.attrs, x ∈ pe.attrs
  attrsClosed : pe'.attrsOpen = false → pe.attrsOpen = false ∧ ∀ x ∈ pe.attrs, x ∈ pe'.attrs
  tags : ∀ x ∈ pe'.tags, x ∈ pe.tags
  tagsClosed : pe'.tagsOpen = false → pe.tagsOpen = false ∧ ∀ x ∈ pe.tags, x ∈ pe'.tags
  anc : ∀ x ∈ pe'.ancestors, x ∈ pe.ancestors
  ancClosed : pe'.ancOpen = false → pe.ancOpen = false ∧ ∀ x ∈ pe.ancestors, x ∈ pe'.ancestors

/-- One step that forgets part of a partial input, from `(σ, preq, pst)` to
    `(σ', preq', pst')`; a new hole `n` is fresh and `σ'` gives it the value of
    what it replaces. -/
public inductive Abstract (es : Entities) :
    (Nat → Value) → PRequest → PStore → (Nat → Value) → PRequest → PStore → Prop where
  | holeVar {σ preq pst} (v : Var) (n : Nat) (hn : Fresh n preq pst) :
    Abstract es σ preq pst (upd σ n ((preq.var v).eval σ es)) (preq.set v (.hole n)) pst
  | uidhVar {σ preq pst} (v : Var) (n : Nat) (u : EntityUID)
    (hu : preq.var v = .lit (.prim (.entityUID u))) (hn : Fresh n preq pst) :
    Abstract es σ preq pst (upd σ n (.prim (.entityUID u))) (preq.set v (.uidh n u.ty)) pst
  | orecVar {σ preq pst} (v : Var) (n : Nat) (m : Map Attr Value) (fs : List (Attr × Value))
    (hm : preq.var v = .lit (.record m)) (hfs : ∀ k w, (k, w) ∈ fs → m.find? k = some w)
    (hn : Fresh n preq pst) :
    Abstract es σ preq pst (upd σ n (.record m))
      (preq.set v (.orec n (fs.map fun (k, w) => (k, .lit w)))) pst
  | holeAttr {σ preq pst pst'} (u : EntityUID) (pe : PEntity) (i : Nat) (a : Attr) (t : Term) (n : Nat)
    (hpe : pst.ents.find? u = some pe) (hi : pe.attrs[i]? = some (a, t)) (hn : Fresh n preq pst)
    (hu : StoreUpd pst pst' u { pe with attrs := pe.attrs.set i (a, .hole n) }) :
    Abstract es σ preq pst (upd σ n (t.eval σ es)) preq pst'
  | holeTag {σ preq pst pst'} (u : EntityUID) (pe : PEntity) (i : Nat) (a : Tag) (t : Term) (n : Nat)
    (hpe : pst.ents.find? u = some pe) (hi : pe.tags[i]? = some (a, t)) (hn : Fresh n preq pst)
    (hu : StoreUpd pst pst' u { pe with tags := pe.tags.set i (a, .hole n) }) :
    Abstract es σ preq pst (upd σ n (t.eval σ es)) preq pst'
  | weakenEnt {σ preq pst pst'} (u : EntityUID) (pe pe' : PEntity)
    (hpe : pst.ents.find? u = some pe) (hw : Weaker pe pe') (hu : StoreUpd pst pst' u pe') :
    Abstract es σ preq pst σ preq pst'
  | weakenStore {σ preq pst pst'} (ho : pst'.isOpen = true)
    (hs : ∀ u pe, pst'.ents.find? u = some pe → pst.ents.find? u = some pe)
    (hsch : pst'.schema = pst.schema) :
    Abstract es σ preq pst σ preq pst'
  | addSchema {σ preq pst} (cs : Cedarc.Schema.CompiledSchema)
    (hc : Cedarc.Schema.checkEntities cs es = true) :
    Abstract es σ preq pst σ preq { pst with schema := some cs }

/-! ### A step keeps consistency -/

theorem storeUpd_find {pst pst' : PStore} {u : EntityUID} {pe' : PEntity} (h : StoreUpd pst pst' u pe')
    {u' : EntityUID} {pe : PEntity} (hf : pst'.ents.find? u' = some pe) :
    (u' = u ∧ pe = pe') ∨ (u' ≠ u ∧ pst.ents.find? u' = some pe) := by
  rw [h.2.1 u'] at hf
  by_cases hu : u' = u
  · simp only [hu, ite_true, Option.some.injEq] at hf; exact .inl ⟨hu, hf.symm⟩
  · simp only [hu, ite_false] at hf; exact .inr ⟨hu, hf⟩

theorem storeUpd_none {pst pst' : PStore} {u : EntityUID} {pe' : PEntity} (h : StoreUpd pst pst' u pe')
    {u' : EntityUID} (hf : pst'.ents.find? u' = none) : pst.ents.find? u' = none := by
  rw [h.2.1 u'] at hf
  by_cases hu : u' = u
  · simp [hu] at hf
  · simpa [hu] using hf

theorem key_in_set {l : List (String × Term)} {i : Nat} {a : String} {t : Term} (hi : l[i]? = some (a, t))
    {k : String} {x : Term} (h : (k, x) ∈ l) (y : Term) : ∃ x', (k, x') ∈ l.set i (a, y) := by
  obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp h
  by_cases hij : i = j
  · subst hij
    have : l[i] = (a, t) := by simpa [hj] using hi
    rw [this] at hjx; cases hjx
    exact ⟨y, List.mem_set (by omega) _⟩
  · refine ⟨x, List.mem_iff_getElem.mpr ⟨j, by simpa using hj, ?_⟩⟩
    rw [List.getElem_set_ne hij]; exact hjx

theorem consistent_upd {σ : Nat → Value} {n : Nat} (v : Value) {preq : PRequest} {pst : PStore}
    {req : Request} (hn : Fresh n preq pst) (h : Consistent σ es preq pst req) :
    Consistent (upd σ n v) es preq pst req :=
  ⟨fun w => by rw [eval_upd v _ (hn.req w)]; exact h.req w,
   fun w => wf_upd v _ (hn.req w) (h.reqWF w), storeOK_upd v hn h.store⟩

/-- The request after a variable step: `v` gets the term `t`, which
    evaluates to the variable's value and is well-formed under `σ'`. -/
theorem consistent_var {σ' : Nat → Value} {preq : PRequest} {pst : PStore} {req : Request}
    (v : Var) (t : Term) (hc : Consistent σ' es preq pst req)
    (ht : t.eval σ' es = varValue req v) (hw : WF σ' es t) :
    Consistent σ' es (preq.set v t) pst req := by
  refine ⟨fun w => ?_, fun w => ?_, hc.store⟩
  · by_cases hwv : w = v
    · subst hwv; rw [set_var_same]; exact ht
    · rw [set_var_ne _ _ hwv]; exact hc.req w
  · by_cases hwv : w = v
    · subst hwv; rw [set_var_same]; exact hw
    · rw [set_var_ne _ _ hwv]; exact hc.reqWF w

theorem weaker_entOK {σ : Nat → Value} {u : EntityUID} {pe pe' : PEntity} (hw : Weaker pe pe')
    (h : EntOK σ es u pe) : EntOK σ es u pe' := by
  refine ⟨fun b hb => ?_, fun d hd a t hm => h.attrs d hd a t (hw.attrs _ hm),
    fun a t hm => h.attrsWF a t (hw.attrs _ hm), fun d hd ho a hc => ?_,
    fun d hd a t hm => h.tags d hd a t (hw.tags _ hm), fun a t hm => h.tagsWF a t (hw.tags _ hm),
    fun d hd ho a hc => ?_, fun d hd x hx => h.anc d hd x (hw.anc _ hx), fun d hd ho x hx => ?_⟩
  · rcases hw.exists_ with he | he
    · rw [he] at hb; exact h.exists_ b hb
    · rw [he] at hb; cases hb
  · obtain ⟨hc', hsub⟩ := hw.attrsClosed ho
    obtain ⟨t, ht⟩ := h.attrsClosed d hd hc' a hc
    exact ⟨t, hsub _ ht⟩
  · obtain ⟨hc', hsub⟩ := hw.tagsClosed ho
    obtain ⟨t, ht⟩ := h.tagsClosed d hd hc' a hc
    exact ⟨t, hsub _ ht⟩
  · obtain ⟨hc', hsub⟩ := hw.ancClosed ho
    exact hsub _ (h.ancClosed d hd hc' x hx)

/-- **A step keeps consistency.** -/
public theorem abstract_consistent {σ σ' : Nat → Value} {preq preq' : PRequest} {pst pst' : PStore}
    {req : Request} (hs : Abstract es σ preq pst σ' preq' pst') (h : Consistent σ es preq pst req) :
    Consistent σ' es preq' pst' req := by
  cases hs with
  | holeVar v n hn =>
    refine consistent_var v _ (consistent_upd _ hn h) ?_ (by simp [WF])
    simp only [Term.eval, upd_same]; exact h.req v
  | uidhVar v n u hu hn =>
    refine consistent_var v _ (consistent_upd _ hn h) ?_ ⟨u.eid, by simp⟩
    simp only [Term.eval, upd_same]; rw [← h.req v, hu]; rfl
  | orecVar v n m fs hm hfs hn =>
    refine consistent_var v _ (consistent_upd _ hn h) ?_ ⟨⟨m, by simp, fun k t hkt => ?_⟩, ?_⟩
    · simp only [Term.eval, upd_same]; rw [← h.req v, hm]; rfl
    · obtain ⟨⟨k', w⟩, hkw, he⟩ := List.mem_map.mp hkt
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      exact hfs k' w hkw
    · clear hfs hm
      induction fs with
      | nil => trivial
      | cons p fs ih => exact ⟨wf_lit _, ih⟩
  | holeAttr u pe i a t n hpe hi hn hu =>
    have hc := consistent_upd (t.eval σ es) hn h
    refine ⟨hc.req, hc.reqWF, ⟨fun u' pe0 hf => ?_, fun u' hf ho => ?_,
      fun cs hcs => hc.store.schema cs (hu.2.2 ▸ hcs)⟩⟩
    · rcases storeUpd_find hu hf with ⟨rfl, rfl⟩ | ⟨_, hf'⟩
      · have hE := hc.store.listed u' pe hpe
        have hE₀ := h.store.listed u' pe hpe
        have hat : (a, t) ∈ pe.attrs := List.mem_of_getElem? hi
        refine ⟨hE.exists_, fun d hd a' t' hm => ?_, fun a' t' hm => ?_, fun d hd ho a' hc' => ?_,
          hE.tags, hE.tagsWF, hE.tagsClosed, hE.anc, hE.ancClosed⟩
        · rcases List.mem_or_eq_of_mem_set hm with hm | he
          · exact hE.attrs d hd a' t' hm
          · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
            simp only [Term.eval, upd_same]; exact hE₀.attrs d hd a' t hat
        · rcases List.mem_or_eq_of_mem_set hm with hm | he
          · exact hE.attrsWF a' t' hm
          · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [WF]
        · obtain ⟨x, hx⟩ := hE.attrsClosed d hd ho a' hc'
          exact key_in_set hi hx _
      · exact hc.store.listed u' pe0 hf'
    · rw [hu.1] at ho; exact hc.store.unlisted u' (storeUpd_none hu hf) ho
  | holeTag u pe i a t n hpe hi hn hu =>
    have hc := consistent_upd (t.eval σ es) hn h
    refine ⟨hc.req, hc.reqWF, ⟨fun u' pe0 hf => ?_, fun u' hf ho => ?_,
      fun cs hcs => hc.store.schema cs (hu.2.2 ▸ hcs)⟩⟩
    · rcases storeUpd_find hu hf with ⟨rfl, rfl⟩ | ⟨_, hf'⟩
      · have hE := hc.store.listed u' pe hpe
        have hE₀ := h.store.listed u' pe hpe
        have hat : (a, t) ∈ pe.tags := List.mem_of_getElem? hi
        refine ⟨hE.exists_, hE.attrs, hE.attrsWF, hE.attrsClosed, fun d hd a' t' hm => ?_,
          fun a' t' hm => ?_, fun d hd ho a' hc' => ?_, hE.anc, hE.ancClosed⟩
        · rcases List.mem_or_eq_of_mem_set hm with hm | he
          · exact hE.tags d hd a' t' hm
          · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
            simp only [Term.eval, upd_same]; exact hE₀.tags d hd a' t hat
        · rcases List.mem_or_eq_of_mem_set hm with hm | he
          · exact hE.tagsWF a' t' hm
          · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [WF]
        · obtain ⟨x, hx⟩ := hE.tagsClosed d hd ho a' hc'
          exact key_in_set hi hx _
      · exact hc.store.listed u' pe0 hf'
    · rw [hu.1] at ho; exact hc.store.unlisted u' (storeUpd_none hu hf) ho
  | weakenEnt u pe pe' hpe hw hu =>
    refine ⟨h.req, h.reqWF, ⟨fun u' pe0 hf => ?_, fun u' hf ho => ?_,
      fun cs hcs => h.store.schema cs (hu.2.2 ▸ hcs)⟩⟩
    · rcases storeUpd_find hu hf with ⟨rfl, rfl⟩ | ⟨_, hf'⟩
      · exact weaker_entOK hw (h.store.listed u' pe hpe)
      · exact h.store.listed u' pe0 hf'
    · rw [hu.1] at ho; exact h.store.unlisted u' (storeUpd_none hu hf) ho
  | weakenStore ho hs hsch =>
    refine ⟨h.req, h.reqWF, ⟨fun u pe hf => h.store.listed u pe (hs u pe hf), fun u _ ho' => ?_,
      fun cs hcs => h.store.schema cs (hsch ▸ hcs)⟩⟩
    rw [ho] at ho'; cases ho'
  | addSchema cs hc =>
    refine ⟨h.req, h.reqWF, ⟨h.store.listed, h.store.unlisted, fun cs' hcs => ?_⟩⟩
    cases hcs; exact hc

/-! ### Partial inputs abstracted from a concrete one -/

/-- Any number of abstraction steps. -/
public inductive Abstracts (es : Entities) (σ₀ : Nat → Value) (preq₀ : PRequest) (pst₀ : PStore) :
    (Nat → Value) → PRequest → PStore → Prop where
  | refl : Abstracts es σ₀ preq₀ pst₀ σ₀ preq₀ pst₀
  | step {σ σ' preq preq' pst pst'} : Abstracts es σ₀ preq₀ pst₀ σ preq pst →
    Abstract es σ preq pst σ' preq' pst' → Abstracts es σ₀ preq₀ pst₀ σ' preq' pst'

/-- **Non-vacuity.** A partial input obtained from a concrete input `(req, es)`
    by abstraction steps is consistent with `(req, es)`, with the values the
    steps gave the holes. So the hypothesis of `runSym_sound` holds for it,
    and the concrete input is well-typed exactly when it was before. -/
public theorem abstracts_consistent {req : Request} {σ₀ σ : Nat → Value} {preq : PRequest}
    {pst : PStore} (hwf : ∀ u d, es.find? u = some d → d.attrs.WellFormed ∧ d.tags.WellFormed)
    (h : Abstracts es σ₀ (PRequest.ofRequest req) (PStore.ofEntities es) σ preq pst) :
    Consistent σ es preq pst req := by
  induction h with
  | refl => exact concrete_consistent req es σ₀ hwf
  | step _ hs ih => exact abstract_consistent hs ih

end Cedarz.Thm
