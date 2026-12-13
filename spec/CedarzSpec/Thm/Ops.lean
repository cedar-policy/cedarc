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
  CedarzSpec.Thm.Ops — the operators of the symbolic VM against the
  operators of the program machine (`evalOp`).

  `OpOK σ es R r`: the result `R` of `symOp` against the concrete result `r`
  (unless `r` is a `typeError`, where the program machine faults): a value
  that evaluates to `r`, an error that `r` is, or error branches whose
  conditions are booleans, the first that holds giving `r`'s error
  (`SplitOK`).

  `symOp_ok`: on a store consistent with the entities and well-formed
  operands, `symOp` is `OpOK` against `evalOp` on the operands' values.
-/
module

public import CedarzSpec.Thm.Defs
public import CedarzSpec.Thm.Reduce
public import CedarzSpec.Thm.Erase
public import Cedar.Thm.Data.List
public import Cedar.Thm.Data.Map
public import CedarzSpec.Thm.Schema
import all CedarzSpec.Thm.Defs
import all CedarzSpec.Exec.VM
import all CedarzSpec.Exec.Term
import all CedarzSpec.Exec.Reduce
import all CedarzSpec.Exec.Input
import all CedarxSpec.Semantics.InstrSem
import all Cedar.Data.Map
import all Cedar.Data.Set
import all Cedar.Spec.Entities

namespace Cedarz.Thm

open Cedar.Spec Cedar.Data
open Cedarx Cedarx.Packed Cedarx.InstrSem Cedarx.ProgSem
open Cedarz

variable {σ : Nat → Value} {es : Entities}

/-- Error branches against a concrete result: the first condition that holds
    gives the error; if none does, the value. -/
public def SplitOK (σ : Nat → Value) (es : Entities) (t : Term) (r : Result Value) :
    List (Term × Error) → Prop
  | [] => r = .ok (t.eval σ es) ∧ WF σ es t
  | (c, e) :: more =>
    (c.eval σ es = .prim (.bool true) ∧ r = .error e) ∨
    (c.eval σ es = .prim (.bool false) ∧ SplitOK σ es t r more)

public def OpOK (σ : Nat → Value) (es : Entities) (R : OpRes) (r : Result Value) : Prop :=
  r ≠ .error .typeError →
  match R with
  | .val t => r = .ok (t.eval σ es) ∧ WF σ es t
  | .split t errs => SplitOK σ es t r errs
  | .err e => r = .error e
  | .fault => False

/-! ### The errors of an operator -/

theorem map_error {r : Result Value} {e : Error} (h : r.map erase = .error e) : r = .error e := by
  cases r <;> simp_all [Except.map]

theorem mapOrErr_error {α β : Type} [DecidableEq β] [LT β] [DecidableRel (α := β) (· < ·)]
    {f : α → Except Error β} {xs : Set α} {err e : Error}
    (h : Set.mapOrErr f xs err = .error e) : e = err := by
  unfold Set.mapOrErr at h; split at h <;> simp_all

theorem bind_error {α β : Type} {m : Except Error α} {k : α → Except Error β} {e : Error}
    (h : (m >>= k) = .error e) : m = .error e ∨ ∃ a, m = .ok a ∧ k a = .error e := by
  cases m <;> simp_all [bind, Except.bind]

theorem findOrErr_error {α β : Type} [BEq α] {m : Map α β} {k : α} {err e : Error}
    (h : m.findOrErr k err = .error e) : e = err := by
  unfold Map.findOrErr at h; split at h <;> simp_all

theorem apply₂_errors {op : BinaryOp} {a b : Value} {e : Error} (h : apply₂ op a b es = .error e) :
    e = .typeError ∨ ((op = .add ∨ op = .sub ∨ op = .mul) ∧ e = .arithBoundsError) ∨
      (op = .getTag ∧ (e = .entityDoesNotExist ∨ e = .tagDoesNotExist)) := by
  unfold apply₂ at h
  split at h <;> simp_all [intOrErr, inₛ, Cedar.Spec.hasTag, Cedar.Spec.getTag]
  all_goals first
    | (split at h <;> simp_all)
    | (rcases bind_error h with h | ⟨_, _, h⟩
       · exact mapOrErr_error h
       · simp at h)
    | (rcases bind_error h with h | ⟨_, _, h⟩
       · simp only [Entities.tags] at h
         rcases bind_error h with h | ⟨_, _, h⟩
         · exact .inr (.inl (findOrErr_error h))
         · simp at h
       · exact .inr (.inr (findOrErr_error h)))

theorem apply₁_errors {op : UnaryOp} {v : Value} {e : Error} (h : apply₁ op v = .error e) :
    e = .typeError ∨ (op = .neg ∧ e = .arithBoundsError) := by
  unfold apply₁ at h
  split at h <;> simp_all [intOrErr]
  split at h <;> simp_all

theorem getAttr_errors {v : Value} {a : Attr} {e : Error} (h : getAttr v a es = .error e) :
    e = .typeError ∨ e = .entityDoesNotExist ∨ e = .attrDoesNotExist := by
  simp only [getAttr] at h
  rcases bind_error h with h | ⟨_, _, h⟩
  · unfold attrsOf at h
    split at h
    · simp at h
    · simp only [Entities.attrs] at h
      rcases bind_error h with h | ⟨_, _, h⟩
      · exact .inr (.inl (findOrErr_error h))
      · simp at h
    · simp_all
  · exact .inr (.inr (findOrErr_error h))

theorem hasAttr_errors {v : Value} {a : Attr} {e : Error} (h : hasAttr v a es = .error e) :
    e = .typeError := by
  simp only [hasAttr] at h
  rcases bind_error h with h | ⟨_, _, h⟩
  · unfold attrsOf at h; split at h <;> simp_all
  · simp at h

theorem extCall_errors {op : ExtOp} {vs : List Value} {e : Error} (h : extCall op vs = .error e) :
    e = .typeError ∨ ((op = .offset ∨ op = .durationSince ∨ op = .toDate) ∧ e = .extensionError) := by
  unfold extCall at h
  generalize hf : op.fn = f at h
  unfold call at h
  split at h
  all_goals first
    | (simp at h; done)
    | (simp only [res] at h; split at h <;> simp only [reduceCtorEq, Except.error.injEq] at h
       subst h; cases op <;> simp_all [ExtOp.fn]; done)
    | (simp only [Except.error.injEq] at h; exact .inl h.symm)
    | skip
  all_goals
    split at h
    · rcases bind_error h with h | ⟨_, _, h⟩
      · simp at h
      · rcases bind_error h with h | ⟨_, _, h⟩
        · obtain ⟨x, _, hx⟩ := List.mapM_error_implies_exists_error h
          split at hx <;> simp_all
        · simp at h
    · rcases bind_error h with h | ⟨_, h, _⟩
      · simp at h; exact .inl h.symm
      · simp at h

/-- Besides `typeError`, an operator raises only the errors of `Op.errors`. -/
theorem evalOp_errors {o : Op} {vs : List Value} {e : Error} (h : evalOp es o vs = .error e) :
    e = .typeError ∨ e ∈ o.errors := by
  unfold evalOp at h
  split at h
  all_goals first
    | simp at h; done
    | (have h := apply₁_errors (map_error h); simp_all [Op.errors]; done)
    | (have h := apply₂_errors (map_error h); simp_all [Op.errors]; done)
    | (have h := getAttr_errors (map_error h); simp_all [Op.errors]; done)
    | (have h := hasAttr_errors (map_error h); simp_all [Op.errors]; done)
    | (have h := extCall_errors (map_error h); rename_i op _; cases op <;> simp_all [Op.errors]; done)
    | (simp_all [Op.errors]; done)
  all_goals done

/-- An operator's value is erased. -/
public theorem evalOp_erased {o : Op} {vs : List Value} {v : Value} (h : evalOp es o vs = .ok v) :
    Erased v := by
  have map_ok : ∀ {r : Result Value} {v : Value}, r.map erase = .ok v → Erased v := by
    intro r v h
    cases r with
    | ok w => simp only [Except.map, Except.ok.injEq] at h; subst h; exact erased_erase w
    | error e => simp [Except.map] at h
  unfold evalOp at h
  split at h <;> first
    | exact map_ok h
    | (simp only [Except.ok.injEq] at h; subst h; exact erased_prim _)
    | simp at h

/-! ### Operators that do not read the store -/

theorem apply₂_es {op : BinaryOp} (h : op ≠ .mem ∧ op ≠ .hasTag ∧ op ≠ .getTag) (a b : Value)
    (es es' : Entities) : apply₂ op a b es = apply₂ op a b es' := by
  cases op <;> simp at h <;> (unfold apply₂; split <;> simp_all)

theorem evalOp_pure {o : Op} (h : o.readsStore = false) (vs : List Value) (es' : Entities) :
    evalOp es o vs = evalOp es' o vs := by
  cases o <;> simp [Op.readsStore] at h <;> (unfold evalOp; split) <;>
    first
      | rfl
      | (congr 1; exact apply₂_es (by decide) _ _ _ _)
      | simp_all

/-! ### Generic and folded operators -/

public theorem lits?_eval : ∀ {ts : List Term} {vs : List Value}, Term.lits? ts = some vs →
    ts.map (·.eval σ es) = vs
  | [], vs, h => by simp [Term.lits?] at h; simp [h]
  | t :: ts, vs, h => by
    cases t with
    | lit v =>
      simp only [Term.lits?] at h
      cases h' : Term.lits? ts with
      | none => simp [h'] at h
      | some ws =>
        simp only [h', Option.map_some, Option.some.injEq] at h
        subst h
        simp [Term.eval, lits?_eval h']
    | _ => simp [Term.lits?] at h

public theorem evalList_eq : ∀ (ts : List Term), Term.evalList σ es ts = ts.map (·.eval σ es)
  | [] => rfl
  | t :: ts => by simp [Term.evalList, evalList_eq ts]

theorem eval_app (o : Op) (ts : List Term) :
    (Term.app o ts).eval σ es =
      match evalOp es o (ts.map (·.eval σ es)) with | .ok v => v | .error _ => default := by
  rw [Term.eval, evalList_eq]
  rfl

theorem eval_fails (o : Op) (ts : List Term) (e : Error) :
    (Term.fails o ts e).eval σ es =
      .prim (.bool (match evalOp es o (ts.map (·.eval σ es)) with
        | .error e' => e' == e | .ok _ => false)) := by
  simp only [Term.eval, evalList_eq]
  split <;> simp_all

theorem wf_app (o : Op) (ts : List Term) : WF σ es (.app o ts) := by simp [WF]

theorem splitOK_generic (o : Op) (ts : List Term) :
    ∀ (l : List Error), (∀ e, evalOp es o (ts.map (·.eval σ es)) = .error e → e ∈ l) →
      SplitOK σ es (.app o ts) (evalOp es o (ts.map (·.eval σ es))) (l.map fun e => (.fails o ts e, e))
  | [], h => by
    simp only [List.map_nil, SplitOK]
    refine ⟨?_, wf_app o ts⟩
    cases hr : evalOp es o (ts.map (·.eval σ es)) with
    | ok v => simp [eval_app, hr]
    | error e => exact absurd (h e hr) (by simp)
  | e' :: l, h => by
    simp only [List.map_cons, SplitOK]
    cases hr : evalOp es o (ts.map (·.eval σ es)) with
    | ok v =>
      refine .inr ⟨by simp [eval_fails, hr], ?_⟩
      have := splitOK_generic o ts l (fun e he => by rw [hr] at he; simp at he)
      rwa [hr] at this
    | error e =>
      by_cases he : e = e'
      · subst he; exact .inl ⟨by simp [eval_fails, hr], rfl⟩
      · refine .inr ⟨by simp [eval_fails, hr, he], ?_⟩
        have := splitOK_generic o ts l (fun e₂ he₂ => by
          rw [hr] at he₂; simp only [Except.error.injEq] at he₂; subst he₂
          have := h e hr
          simp only [List.mem_cons] at this
          exact this.resolve_left he)
        rwa [hr] at this

theorem generic_ok (o : Op) (ts : List Term) :
    OpOK σ es (generic o ts) (evalOp es o (ts.map (·.eval σ es))) := by
  intro hnt
  have herr : ∀ e, evalOp es o (ts.map (·.eval σ es)) = .error e → e ∈ o.errors := by
    intro e he
    rcases evalOp_errors he with rfl | h
    · exact absurd he hnt
    · exact h
  unfold generic
  cases hl : o.errors with
  | nil =>
    have := splitOK_generic o ts [] (by rw [← hl]; exact herr)
    simpa [SplitOK] using this
  | cons e l =>
    simp only
    have := splitOK_generic o ts o.errors herr
    rwa [hl] at this

theorem fold_ok {o : Op} {vs : List Value} :
    OpOK σ es (fold o vs) (evalOp Map.empty o vs) := by
  intro hnt
  unfold fold
  cases hv : evalOp Map.empty o vs with
  | ok v => exact ⟨by simp [Term.eval], wf_lit v⟩
  | error e =>
    cases e <;> simp_all

theorem pureOp_ok {o : Op} (h : o.readsStore = false) (ts : List Term) :
    OpOK σ es (pureOp o ts) (evalOp es o (ts.map (·.eval σ es))) := by
  unfold pureOp
  split
  next vs hl =>
    rw [lits?_eval hl, evalOp_pure h vs Map.empty]
    exact fold_ok
  next => exact generic_ok o ts

/-! ### Reads of a concrete entity -/

theorem contains_none {u : EntityUID} (h : es.find? u = none) : es.contains u = false := by
  simp [Map.contains, h]

theorem contains_of_find {β : Type} {m : Map String β} {k : String} {v : β} (h : m.find? k = some v) :
    m.contains k = true := by simp [Map.contains, h]

@[simp] theorem eval_lit' (v : Value) : (Term.lit v).eval σ es = v := rfl

theorem eval_uidT (u : EntityUID) : (PStore.uidT u).eval σ es = .prim (.entityUID u) := rfl

theorem eval_exists_app (u : EntityUID) :
    (Term.app .exists_ [PStore.uidT u]).eval σ es = .prim (.bool (es.contains u)) := by
  simp [eval_app, eval_uidT, evalOp]

theorem existsT_eval {st : PStore} (hst : StoreOK σ es st) (u : EntityUID) :
    (st.existsT u).eval σ es = .prim (.bool (es.contains u)) := by
  unfold PStore.existsT
  cases hpe : st.ents.find? u with
  | some pe =>
    simp only
    cases hx : pe.exists? with
    | some b => simp [(hst.listed u pe hpe).exists_ b hx]
    | none => exact eval_exists_app u
  | none =>
    simp only
    cases ho : st.isOpen with
    | true => exact eval_exists_app u
    | false => simp [contains_none (hst.unlisted u hpe ho)]

/-- `openT` evaluates to the boolean `P` of the concrete store, given that
    the read does and what the schema says of `P`. -/
theorem openT_eval {st : PStore} (hst : StoreOK σ es st) {u : EntityUID} {byTy : Option Bool}
    {op : Op} {args : List Term} {P : Bool}
    (happ : (Term.app op args).eval σ es = .prim (.bool P))
    (hnone : es.find? u = none → P = false)
    (hby : ∀ b, byTy = some b → ∀ d, es.find? u = some d → P = b) :
    (st.openT u byTy op args).eval σ es = .prim (.bool P) := by
  unfold PStore.openT
  split
  next h =>
    rw [existsT_eval hst]
    cases hf : es.find? u with
    | none => simp [contains_none hf, hnone hf]
    | some d => simp [Map.contains, hf, hby true rfl d hf]
  next h =>
    cases hf : es.find? u with
    | none => simp [hnone hf]
    | some d => simp [hby false rfl d hf]
  next => exact happ

/-- `entryT` evaluates to the boolean `P` of the concrete store, given what
    each of its cases says about `P`. -/
theorem entryT_eval {st : PStore} (hst : StoreOK σ es st) {u : EntityUID}
    {listed isOpen : PEntity → Bool} {byTy : Option Bool} {op : Op} {args : List Term} {P : Bool}
    (happ : (Term.app op args).eval σ es = .prim (.bool P))
    (hnone : es.find? u = none → P = false)
    (hlisted : ∀ pe, st.ents.find? u = some pe → listed pe = true → P = es.contains u)
    (hclosed : ∀ pe, st.ents.find? u = some pe → listed pe = false → isOpen pe = false → P = false)
    (hby : ∀ b, byTy = some b → ∀ d, es.find? u = some d → P = b) :
    (st.entryT u listed isOpen byTy op args).eval σ es = .prim (.bool P) := by
  have hex : es.contains u = false → P = false := by
    intro h
    cases hf : es.find? u with
    | none => exact hnone hf
    | some d => simp [Map.contains, hf] at h
  unfold PStore.entryT
  cases hpe : st.ents.find? u with
  | some pe =>
    simp only
    split
    next hx =>
      have := (hst.listed u pe hpe).exists_ false (by simpa using hx)
      simp [hex this]
    next =>
      split
      next hl => rw [existsT_eval hst, hlisted pe hpe hl]
      next hl =>
        split
        next => exact openT_eval hst happ hnone hby
        next ho => simp [hclosed pe hpe (by simpa using hl) (by simpa using ho)]
  | none =>
    simp only
    split
    next => exact openT_eval hst happ hnone hby
    next ho => simp [hnone (hst.unlisted u hpe (by simpa using ho))]

/-- What the store's schema says of an entity of `es`. -/
theorem schema_bind {st : PStore} (hst : StoreOK σ es st) {f : Cedarc.Schema.CompiledSchema → Option Bool}
    {b : Bool} (h : st.schema.bind f = some b) :
    ∃ cs, Cedarc.Schema.checkEntities cs es = true ∧ f cs = some b := by
  cases hs : st.schema with
  | none => rw [hs] at h; cases h
  | some cs => rw [hs] at h; exact ⟨cs, hst.schema cs hs, h⟩

theorem hasAttrT_eval {st : PStore} (hst : StoreOK σ es st) (u : EntityUID) (a : Attr) :
    (st.hasAttrT u a).eval σ es = .prim (.bool ((es.attrsOrEmpty u).contains a)) := by
  unfold PStore.hasAttrT
  apply entryT_eval hst
  · simp [eval_app, eval_uidT, evalOp, hasAttr, attrsOf, Except.map, erase, bind, Except.bind]
  · intro h; simp only [Entities.attrsOrEmpty, h]; rfl
  · intro pe hpe hl
    obtain ⟨⟨a', t⟩, hmem, ha⟩ := List.any_eq_true.mp hl
    simp only [beq_iff_eq] at ha; subst ha
    cases hf : es.find? u with
    | none => simp only [Entities.attrsOrEmpty, hf, contains_none hf]; rfl
    | some d =>
      obtain ⟨v, hv, _⟩ := (hst.listed u pe hpe).attrs d hf a' t hmem
      simp only [Entities.attrsOrEmpty, hf, contains_of_find hv]
      simp [Map.contains, hf]
  · intro pe hpe hl ho
    cases hf : es.find? u with
    | none => simp only [Entities.attrsOrEmpty, hf]; rfl
    | some d =>
      simp only [Entities.attrsOrEmpty, hf]
      cases hc : d.attrs.contains a with
      | false => rfl
      | true =>
        obtain ⟨t, ht⟩ := (hst.listed u pe hpe).attrsClosed d hf ho a hc
        have : pe.attrs.any (·.1 == a) = true := List.any_eq_true.mpr ⟨(a, t), ht, by simp⟩
        simp_all
  · intro b hb d hf
    obtain ⟨cs, hcs, hb⟩ := schema_bind hst hb
    simp only [Entities.attrsOrEmpty, hf]
    exact attrBy_sound hcs hf hb

theorem find_bind_some {u : EntityUID} {st : PStore} {f : PEntity → List (String × Term)} {a : String}
    {t : Term} (h : ((st.ents.find? u).bind fun e => ((f e).find? (·.1 == a)).map (·.2)) = some t) :
    ∃ pe, st.ents.find? u = some pe ∧ (a, t) ∈ f pe := by
  cases hpe : st.ents.find? u with
  | none => simp [hpe] at h
  | some pe =>
    simp only [hpe, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨⟨a', t'⟩, hf, rfl⟩ := h
    have hm := List.mem_of_find?_eq_some hf
    have ha := List.find?_some hf
    simp only [beq_iff_eq] at ha; subst ha
    exact ⟨pe, rfl, hm⟩

theorem attrT_eval {st : PStore} (hst : StoreOK σ es st) {u : EntityUID} {a : Attr} {d : EntityData}
    {v : Value} (hd : es.find? u = some d) (hv : d.attrs.find? a = some v) :
    (st.attrT u a).eval σ es = erase v := by
  unfold PStore.attrT
  split
  next t ht =>
    obtain ⟨pe, hpe, hm⟩ := find_bind_some ht
    obtain ⟨v', hv', he⟩ := (hst.listed u pe hpe).attrs d hd a t hm
    rw [hv] at hv'; cases hv'; exact he
  next =>
    simp [eval_app, eval_uidT, evalOp, getAttr, attrsOf, Entities.attrs, Map.findOrErr, hd, hv,
      Except.map, bind, Except.bind]

theorem attrT_wf {st : PStore} (hst : StoreOK σ es st) (u : EntityUID) (a : Attr) :
    WF σ es (st.attrT u a) := by
  unfold PStore.attrT
  split
  next t ht =>
    obtain ⟨pe, hpe, hm⟩ := find_bind_some ht
    exact (hst.listed u pe hpe).attrsWF a t hm
  next => exact wf_app _ _

theorem hasTagT_eval {st : PStore} (hst : StoreOK σ es st) (u : EntityUID) (k : Tag) :
    (st.hasTagT u k).eval σ es = .prim (.bool ((es.tagsOrEmpty u).contains k)) := by
  unfold PStore.hasTagT
  apply entryT_eval hst
  · simp [eval_app, eval_uidT, evalOp, apply₂, Cedar.Spec.hasTag, Except.map, erase]
  · intro h; simp only [Entities.tagsOrEmpty, h]; rfl
  · intro pe hpe hl
    obtain ⟨⟨a', t⟩, hmem, ha⟩ := List.any_eq_true.mp hl
    simp only [beq_iff_eq] at ha; subst ha
    cases hf : es.find? u with
    | none => simp only [Entities.tagsOrEmpty, hf, contains_none hf]; rfl
    | some d =>
      obtain ⟨v, hv, _⟩ := (hst.listed u pe hpe).tags d hf a' t hmem
      simp only [Entities.tagsOrEmpty, hf, contains_of_find hv]
      simp [Map.contains, hf]
  · intro pe hpe hl ho
    cases hf : es.find? u with
    | none => simp only [Entities.tagsOrEmpty, hf]; rfl
    | some d =>
      simp only [Entities.tagsOrEmpty, hf]
      cases hc : d.tags.contains k with
      | false => rfl
      | true =>
        obtain ⟨t, ht⟩ := (hst.listed u pe hpe).tagsClosed d hf ho k hc
        have : pe.tags.any (·.1 == k) = true := List.any_eq_true.mpr ⟨(k, t), ht, by simp⟩
        simp_all
  · intro b hb d hf
    obtain ⟨cs, hcs, hb⟩ := schema_bind hst hb
    simp only [Entities.tagsOrEmpty, hf]
    exact tagBy_sound hcs hf hb k

theorem tagT_eval {st : PStore} (hst : StoreOK σ es st) {u : EntityUID} {k : Tag} {d : EntityData}
    {v : Value} (hd : es.find? u = some d) (hv : d.tags.find? k = some v) :
    (st.tagT u k).eval σ es = erase v := by
  unfold PStore.tagT
  split
  next t ht =>
    obtain ⟨pe, hpe, hm⟩ := find_bind_some ht
    obtain ⟨v', hv', he⟩ := (hst.listed u pe hpe).tags d hd k t hm
    rw [hv] at hv'; cases hv'; exact he
  next =>
    simp [eval_app, eval_uidT, evalOp, apply₂, Cedar.Spec.getTag, Entities.tags, Map.findOrErr, hd, hv,
      Except.map, bind, Except.bind]

theorem tagT_wf {st : PStore} (hst : StoreOK σ es st) (u : EntityUID) (k : Tag) :
    WF σ es (st.tagT u k) := by
  unfold PStore.tagT
  split
  next t ht =>
    obtain ⟨pe, hpe, hm⟩ := find_bind_some ht
    exact (hst.listed u pe hpe).tagsWF k t hm
  next => exact wf_app _ _

theorem inT_eval {st : PStore} (hst : StoreOK σ es st) (u v : EntityUID) :
    (st.inT u v).eval σ es = .prim (.bool (inₑ u v es)) := by
  unfold PStore.inT
  split
  next h => simp [inₑ, h]
  next huv =>
    have hne : (u == v) = false := by simpa using huv
    apply entryT_eval hst
    · simp [eval_app, eval_uidT, evalOp, apply₂, Except.map, erase]
    · intro h; simp [inₑ, hne, Entities.ancestorsOrEmpty, h, Set.contains, Set.empty, Set.elts]
    · intro pe hpe hl
      cases hf : es.find? u with
      | none => simp [inₑ, hne, Entities.ancestorsOrEmpty, hf, contains_none hf, Set.contains, Set.empty, Set.elts]
      | some d =>
        have := (hst.listed u pe hpe).anc d hf v (by simpa using hl)
        simp [inₑ, hne, Entities.ancestorsOrEmpty, hf, this, Map.contains]
    · intro pe hpe hl ho
      cases hf : es.find? u with
      | none => simp [inₑ, hne, Entities.ancestorsOrEmpty, hf, Set.contains, Set.empty, Set.elts]
      | some d =>
        simp only [inₑ, hne, Bool.false_or, Entities.ancestorsOrEmpty, hf]
        cases hc : d.ancestors.contains v with
        | false => rfl
        | true =>
          have := (hst.listed u pe hpe).ancClosed d hf ho v hc
          simp_all
    · intro b hb d hf
      obtain ⟨cs, hcs, hb⟩ := schema_bind hst hb
      simp only [inₑ, hne, Bool.false_or, Entities.ancestorsOrEmpty, hf]
      exact ancBy_sound hcs hf hb

/-! ### Reads of a UID of known type, from the schema -/

theorem uidhHas_ok {st : PStore} (hst : StoreOK σ es st) {t : Term} (hw : WF σ es t) {a : Attr}
    {h : Term} (hh : uidhHas? st t a = some h) :
    ∃ u, t.eval σ es = .prim (.entityUID u) ∧
      h.eval σ es = .prim (.bool ((es.attrsOrEmpty u).contains a)) ∧ WF σ es h := by
  unfold uidhHas? at hh
  split at hh
  next n ty =>
    obtain ⟨eid, he⟩ := hw
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hh
    obtain ⟨cs, hc, hb⟩ := schema_bind hst hb
    have hex : (Term.app .exists_ [.uidh n ty]).eval σ es =
        .prim (.bool (es.contains { ty, eid })) := by
      simp [eval_app, evalList_eq, Term.eval, he, evalOp]
    refine ⟨{ ty, eid }, by simp [Term.eval, he], ?_, ?_⟩
    · cases hd : es.find? { ty, eid } with
      | none =>
        have : (es.attrsOrEmpty { ty, eid }).contains a = false := by
          simp only [Entities.attrsOrEmpty, hd]; rfl
        cases b <;> simp [this, hex, contains_none hd, eval_bool]
      | some d =>
        have := attrBy_sound hc hd hb
        have hc' : es.contains { ty, eid } = true := by simp [Map.contains, hd]
        cases b <;> simp [Entities.attrsOrEmpty, hd, this, hex, hc', eval_bool]
    · cases b
      · exact wf_bool _
      · exact wf_app _ _
  next => cases hh

theorem uidhTag_ok {st : PStore} (hst : StoreOK σ es st) {t : Term} (hw : WF σ es t) {h : Term}
    (hh : uidhTag? st t = some h) :
    h = Term.bool false ∧ ∃ u, t.eval σ es = .prim (.entityUID u) ∧
      ∀ k, (es.tagsOrEmpty u).contains k = false := by
  unfold uidhTag? at hh
  split at hh
  next n ty =>
    obtain ⟨eid, he⟩ := hw
    split at hh
    next hb =>
      cases hh
      obtain ⟨cs, hc, hb⟩ := schema_bind hst (by simpa using hb)
      refine ⟨rfl, { ty, eid }, by simp [Term.eval, he], fun k => ?_⟩
      cases hd : es.find? { ty, eid } with
      | none => simp only [Entities.tagsOrEmpty, hd]; rfl
      | some d =>
        simp only [Entities.tagsOrEmpty, hd]
        exact tagBy_sound hc hd hb k
    next => cases hh
  next => cases hh

theorem uidhIn_ok {st : PStore} (hst : StoreOK σ es st) {t : Term} (hw : WF σ es t) {v : EntityUID}
    {r : Term} (hr : uidhIn? st t v = some r) :
    ∃ u, t.eval σ es = .prim (.entityUID u) ∧ r.eval σ es = .prim (.bool (inₑ u v es)) ∧
      WF σ es r := by
  unfold uidhIn? at hr
  split at hr
  next n ty =>
    obtain ⟨eid, he⟩ := hw
    split at hr
    next hb =>
      cases hr
      obtain ⟨cs, hc, hb⟩ := schema_bind hst (by simpa using hb)
      have hanc : (es.ancestorsOrEmpty { ty, eid }).contains v = false := by
        cases hd : es.find? { ty, eid } with
        | none => simp [Entities.ancestorsOrEmpty, hd, Set.contains, Set.empty, Set.elts]
        | some d =>
          simp only [Entities.ancestorsOrEmpty, hd]
          exact ancBy_sound hc hd hb
      refine ⟨{ ty, eid }, by simp [Term.eval, he], ?_, ?_⟩
      · split
        next hty =>
          simp only [inₑ, hanc, Bool.or_false]
          simp [evalList_eq, Term.eval, he, evalOp, apply₂, Except.map, erase]
          by_cases h' : ({ ty := ty, eid := eid } : EntityUID) = v
          · subst h'; simp
          · have : (Value.prim (.entityUID { ty, eid }) == Value.prim (.entityUID v)) = false := by
              simpa using h'
            rw [this]; exact (beq_eq_false_iff_ne.mpr h').symm
        next hty =>
          have hne : ({ ty, eid } == v) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]
            intro h; subst h; simp at hty
          simp [inₑ, hanc, hne, eval_bool]
      · split
        · exact wf_app _ _
        · exact wf_bool _
    next => cases hr
  next => cases hr

/-! ### Reads of a record term -/

theorem wfFields_mem : ∀ {fs : List (String × Term)}, WFFields σ es fs → ∀ {k x}, (k, x) ∈ fs → WF σ es x
  | [], _, _, _, h => by simp at h
  | (_, t) :: fs, ⟨h1, h2⟩, k, x, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact h1
    · exact wfFields_mem h2 h

theorem wfFields_lits : ∀ (l : List (String × Value)),
    WFFields σ es (l.map fun (k, v) => (k, Term.lit v))
  | [] => by simp [WFFields]
  | (_, v) :: l => by simp only [List.map_cons, WFFields]; exact ⟨wf_lit v, wfFields_lits l⟩

theorem find_evalFields (a : String) : ∀ (fs : List (String × Term)),
    ((Term.evalFields σ es fs).find? (·.1 == a)).map (·.2) =
      ((fs.find? (·.1 == a)).map (·.2)).map (·.eval σ es)
  | [] => by simp [Term.evalFields]
  | (k, t) :: fs => by
    simp only [Term.evalFields, List.find?_cons]
    split <;> simp_all [find_evalFields a fs]

theorem find_litFields (a : String) (l : List (String × Value)) :
    (((l.map fun (k, v) => (k, Term.lit v)).find? (·.1 == a)).map (·.2)).map (·.eval σ es) =
      (l.find? (·.1 == a)).map (·.2) := by
  rw [← List.find?_pair_map]
  cases l.find? (·.1 == a) <;> rfl

/-- A term with known fields evaluates to a record that has them; a closed
    one has no others. -/
theorem fieldsOf_ok {t : Term} {fs : List (String × Term)} {isOpen : Bool}
    (h : fieldsOf? t = some (fs, isOpen)) (hw : WF σ es t) :
    ∃ m, t.eval σ es = .record m ∧ WFFields σ es fs ∧
      (∀ a x, (fs.find? (·.1 == a)).map (·.2) = some x → m.find? a = some (x.eval σ es)) ∧
      (isOpen = false → ∀ a, fs.find? (·.1 == a) = none → m.find? a = none) := by
  unfold fieldsOf? at h
  split at h
  next m =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨m, rfl, wfFields_lits _, fun a x hx => ?_, fun _ a hn => ?_⟩
    · have := find_litFields (σ := σ) (es := es) a m.toList
      rw [hx] at this
      rw [map_find_eq, ← this]; rfl
    · have := find_litFields (σ := σ) (es := es) a m.toList
      rw [hn] at this
      rw [map_find_eq, ← this]; rfl
  next fs' =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [WF] at hw
    refine ⟨_, rfl, hw, fun a x hx => ?_, fun _ a hn => ?_⟩
    · rw [Map.make_find?_eq_list_find?, find_evalFields, hx]; rfl
    · rw [Map.make_find?_eq_list_find?, find_evalFields, hn]; rfl
  next n fs' =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [WF] at hw
    obtain ⟨⟨m, hm, hf⟩, hwf⟩ := hw
    refine ⟨m, by simp [Term.eval, hm], hwf, fun a x hx => ?_, fun h => by simp at h⟩
    obtain ⟨⟨a', x'⟩, hfind, rfl⟩ := Option.map_eq_some_iff.mp hx
    have ha := List.find?_some hfind
    simp only [beq_iff_eq] at ha; subst ha
    exact hf a' x' (List.mem_of_find?_eq_some hfind)
  next => simp at h

/-! ### Per operator -/

theorem entityOf_some {t : Term} {u : EntityUID} (h : entityOf? t = some u) :
    t = .lit (.prim (.entityUID u)) := by
  unfold entityOf? at h; split at h <;> simp_all

theorem strOf_some {t : Term} {k : String} (h : strOf? t = some k) : t = .lit (.prim (.string k)) := by
  unfold strOf? at h; split at h <;> simp_all

theorem entityOf_none_lit {v : Value} (h : entityOf? (.lit v) = none) : ∀ u, v ≠ .prim (.entityUID u) := by
  intro u hv; subst hv; simp [entityOf?] at h

theorem wf_existsT (st : PStore) (u : EntityUID) : WF σ es (st.existsT u) := by
  unfold PStore.existsT; repeat' split
  all_goals first | exact wf_bool _ | exact wf_app _ _

theorem wf_openT (st : PStore) (u : EntityUID) (byTy : Option Bool) (op : Op)
    (args : List Term) : WF σ es (st.openT u byTy op args) := by
  unfold PStore.openT; split
  all_goals first | exact wf_bool _ | exact wf_app _ _ | exact wf_existsT _ _

theorem wf_entryT (st : PStore) (u : EntityUID) (listed isOpen : PEntity → Bool) (byTy : Option Bool)
    (op : Op) (args : List Term) : WF σ es (st.entryT u listed isOpen byTy op args) := by
  unfold PStore.entryT; repeat' split
  all_goals first | exact wf_bool _ | exact wf_openT _ _ _ _ _ | exact wf_existsT _ _

theorem attrsOf_indep {v : Value} (hv : ∀ u, v ≠ .prim (.entityUID u))
    (f g : EntityUID → Result (Map Attr Value)) : attrsOf v f = attrsOf v g := by
  unfold attrsOf; split <;> simp_all

theorem symExists_ok {st : PStore} (hst : StoreOK σ es st) (ts : List Term) :
    OpOK σ es (symExists st ts) (evalOp es .exists_ (ts.map (·.eval σ es))) := by
  unfold symExists
  split
  next t =>
    split
    next u hu =>
      rw [entityOf_some hu]
      intro _
      exact ⟨by simp [evalOp, existsT_eval hst], wf_existsT st u⟩
    next => exact generic_ok _ _
  next => exact generic_ok _ _

/-- `hasT` evaluates to Cedar's `hasAttr`. -/
theorem hasT_eval {st : PStore} (hst : StoreOK σ es st) {t : Term} (hw : WF σ es t) (a : Attr)
    {b : Bool} (h : hasAttr (t.eval σ es) a es = .ok (.prim (.bool b))) :
    (hasT st t a).eval σ es = .prim (.bool b) := by
  unfold hasT
  split
  next u hu =>
    rw [entityOf_some hu] at h
    simp [hasAttr, attrsOf, bind, Except.bind] at h
    rw [hasAttrT_eval hst, h]
  next =>
    split
    next fs isOpen hf =>
      obtain ⟨m, hm, _, hlisted, hclosed⟩ := fieldsOf_ok hf hw
      rw [hm] at h
      simp [hasAttr, attrsOf, bind, Except.bind] at h
      split
      next hany =>
        obtain ⟨⟨a', x⟩, hmem, ha⟩ := List.any_eq_true.mp hany
        simp only [beq_iff_eq] at ha; subst ha
        cases hfd : fs.find? (·.1 == a') with
        | none => have := List.find?_eq_none.mp hfd _ hmem; simp at this
        | some p =>
          have := hlisted a' p.2 (by simp [hfd])
          rw [← h]; simp [Map.contains, this]
      next hany =>
        split
        next => simp [eval_app, evalOp, hm, hasAttr, attrsOf, bind, Except.bind, Except.map, erase, h]
        next ho =>
          have hn : fs.find? (·.1 == a) = none := by
            rw [List.find?_eq_none]; intro x hx hxa
            exact hany (List.any_eq_true.mpr ⟨x, hx, hxa⟩)
          have := hclosed (by simpa using ho) a hn
          rw [← h]; simp [Map.contains, this]
    next =>
      split
      next r hr =>
        obtain ⟨u, hu, hre, -⟩ := uidhHas_ok hst hw hr
        rw [hu] at h
        simp [hasAttr, attrsOf, bind, Except.bind] at h
        rw [hre, h]
      next => simp [eval_app, evalOp, h, Except.map, erase]

theorem wf_uidhHas {st : PStore} {t : Term} {a : Attr} {h : Term} (hh : uidhHas? st t a = some h) :
    WF σ es h := by
  unfold uidhHas? at hh
  split at hh
  next =>
    obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp hh
    cases b
    · exact wf_bool _
    · exact wf_app _ _
  next => cases hh

theorem wf_hasT (st : PStore) (t : Term) (a : Attr) : WF σ es (hasT st t a) := by
  unfold hasT PStore.hasAttrT; repeat' split
  all_goals first | exact wf_bool _ | exact wf_app _ _ | exact wf_entryT _ _ _ _ _ _ _ | exact wf_uidhHas ‹_›

theorem getAttr_entity (u : EntityUID) (a : Attr) :
    getAttr (.prim (.entityUID u)) a es =
      match es.find? u with
      | none => .error .entityDoesNotExist
      | some d => d.attrs.findOrErr a .attrDoesNotExist := by
  simp only [getAttr, attrsOf, Entities.attrs, Map.findOrErr]
  cases es.find? u <;> simp [bind, Except.bind]

theorem getAttr_record (m : Map Attr Value) (a : Attr) :
    getAttr (.record m) a es = m.findOrErr a .attrDoesNotExist := by
  simp [getAttr, attrsOf, bind, Except.bind]

/-- `attrT` evaluates to the attribute, or its erasure. -/
theorem attrT_ok {st : PStore} (hst : StoreOK σ es st) {t : Term} (hw : WF σ es t) (a : Attr)
    {v : Value} (h : getAttr (t.eval σ es) a es = .ok v) :
    ((attrT st t a).eval σ es = erase v ∨ (attrT st t a).eval σ es = v) ∧ WF σ es (attrT st t a) := by
  unfold attrT
  split
  next u hu =>
    rw [entityOf_some hu, eval_lit', getAttr_entity] at h
    cases hd : es.find? u with
    | none => simp [hd] at h
    | some d =>
      simp only [hd, Map.findOrErr] at h
      cases hv : d.attrs.find? a with
      | none => simp [hv] at h
      | some w =>
        simp only [hv, Except.ok.injEq] at h; subst h
        exact ⟨.inl (attrT_eval hst hd hv), attrT_wf hst u a⟩
  next =>
    split
    next x hx =>
      cases hf : fieldsOf? t with
      | none => simp [hf] at hx
      | some p =>
        obtain ⟨fs, isOpen⟩ := p
        simp only [hf, Option.bind_eq_bind, Option.bind_some] at hx
        obtain ⟨m, hm, hwfs, hlisted, _⟩ := fieldsOf_ok hf hw
        have := hlisted a x hx
        rw [hm, getAttr_record] at h
        simp [Map.findOrErr, this] at h
        obtain ⟨⟨a', x'⟩, hfd, rfl⟩ := Option.map_eq_some_iff.mp hx
        exact ⟨.inr h, wfFields_mem hwfs (List.mem_of_find?_eq_some hfd)⟩
    next =>
      exact ⟨.inl (by simp [eval_app, evalOp, h, Except.map]), wf_app _ _⟩

theorem wf_attrT {st : PStore} (hst : StoreOK σ es st) {t : Term} (hw : WF σ es t) (a : Attr) :
    WF σ es (attrT st t a) := by
  unfold attrT
  split
  next u _ => exact attrT_wf hst u a
  next =>
    split
    next x hx =>
      cases hf : fieldsOf? t with
      | none => simp [hf] at hx
      | some p =>
        obtain ⟨fs, isOpen⟩ := p
        simp only [hf, Option.bind_eq_bind, Option.bind_some] at hx
        obtain ⟨m, _, hwfs, _, _⟩ := fieldsOf_ok hf hw
        obtain ⟨⟨a', x'⟩, hfd, rfl⟩ := Option.map_eq_some_iff.mp hx
        exact wfFields_mem hwfs (List.mem_of_find?_eq_some hfd)
    next => exact wf_app _ _

/-- A term with known fields: `hasT` and `attrT` on it. -/
theorem leaf_ok {st : PStore} (hst : StoreOK σ es st) (a : Attr) {t : Term}
    (hf : (fieldsOf? t).isSome = true) (hw : WF σ es t) :
    ∃ m, t.eval σ es = .record m ∧
      (hasT st t a).eval σ es = .prim (.bool (m.contains a)) ∧
      (∀ v, m.find? a = some v →
        (attrT st t a).eval σ es = erase v ∨ (attrT st t a).eval σ es = v) ∧
      WF σ es (attrT st t a) := by
  cases hfs : fieldsOf? t with
  | none => simp [hfs] at hf
  | some p =>
    obtain ⟨fs, isOpen⟩ := p
    obtain ⟨m, hm, _, _, _⟩ := fieldsOf_ok hfs hw
    refine ⟨m, hm, ?_, fun v hv => ?_, wf_attrT hst hw a⟩
    · exact hasT_eval hst hw a (by simp [hm, hasAttr, attrsOf, bind, Except.bind])
    · exact (attrT_ok hst hw a (by rw [hm, getAttr_record]; simp [Map.findOrErr, hv])).1

theorem hasTree_leaf {st : PStore} {a : Attr} {n : Nat} {t : Term}
    (h : ∀ k c x y, n = k + 1 → t = .ite c x y → False) : hasTree st a n t = hasT st t a := by
  unfold hasTree; split
  · next k c x y => exact (h k c x y rfl rfl).elim
  · rfl

theorem attrTree_leaf {st : PStore} {a : Attr} {n : Nat} {t : Term}
    (h : ∀ k c x y, n = k + 1 → t = .ite c x y → False) : attrTree st a n t = attrT st t a := by
  unfold attrTree; split
  · next k c x y => exact (h k c x y rfl rfl).elim
  · rfl

theorem wf_hasTree (st : PStore) (a : Attr) (n : Nat) (t : Term) : WF σ es (hasTree st a n t) := by
  fun_induction hasTree st a n t with
  | case1 _ c _ _ ihx ihy => exact wf_mkIte c ihx ihy
  | case2 _ t _ => exact wf_hasT st t a

/-- A tree of records (`recTree`) evaluates to a record; `hasTree` and
    `attrTree` read it. -/
theorem tree_ok {st : PStore} (hst : StoreOK σ es st) (a : Attr) (n : Nat) (t : Term) :
    recTree n t = true → WF σ es t →
      ∃ m, t.eval σ es = .record m ∧
        (hasTree st a n t).eval σ es = .prim (.bool (m.contains a)) ∧
        (∀ v, m.find? a = some v →
          (attrTree st a n t).eval σ es = erase v ∨ (attrTree st a n t).eval σ es = v) ∧
        WF σ es (attrTree st a n t) := by
  fun_induction recTree n t with
  | case1 n c x y ihx ihy =>
    intro hr hw
    simp only [Bool.and_eq_true] at hr
    simp only [WF] at hw
    obtain ⟨mx, hmx, hhx, hax, hwx⟩ := ihx hr.1 hw.1
    obtain ⟨my, hmy, hhy, hay, hwy⟩ := ihy hr.2 hw.2
    simp only [hasTree, attrTree]
    have hw' := wf_mkIte c hwx hwy
    cases hc : valBool (c.eval σ es)
    · refine ⟨my, by simp [Term.eval, hc, hmy], by rw [eval_mkIte_false _ _ hc]; exact hhy,
        fun v hv => by rw [eval_mkIte_false _ _ hc]; exact hay v hv, hw'⟩
    · refine ⟨mx, by simp [Term.eval, hc, hmx], by rw [eval_mkIte_true _ _ hc]; exact hhx,
        fun v hv => by rw [eval_mkIte_true _ _ hc]; exact hax v hv, hw'⟩
  | case2 n t h =>
    intro hr hw
    rw [hasTree_leaf h, attrTree_leaf h]
    exact leaf_ok hst a hr hw

/-- `hasTree` on any term: where `has` does not raise, it evaluates to it;
    an `ite` is read through its branch. -/
theorem hasTree_eval {st : PStore} (hst : StoreOK σ es st) (a : Attr) (n : Nat) (t : Term) :
    WF σ es t → ∀ {b : Bool}, hasAttr (t.eval σ es) a es = .ok (.prim (.bool b)) →
      (hasTree st a n t).eval σ es = .prim (.bool b) := by
  fun_induction hasTree st a n t with
  | case1 _ c x y ihx ihy =>
    intro hw _ h
    simp only [WF] at hw
    cases hc : valBool (c.eval σ es)
    · rw [eval_mkIte_false _ _ hc]
      exact ihy hw.2 (by simpa [Term.eval, hc] using h)
    · rw [eval_mkIte_true _ _ hc]
      exact ihx hw.1 (by simpa [Term.eval, hc] using h)
  | case2 _ t _ => exact fun hw _ h => hasT_eval hst hw a h

theorem wf_attrTree_of {st : PStore} (hst : StoreOK σ es st) (a : Attr) (n : Nat) (t : Term) :
    WF σ es t → WF σ es (attrTree st a n t) := by
  fun_induction attrTree st a n t with
  | case1 _ c _ _ ihx ihy =>
    intro hw
    simp only [WF] at hw
    exact wf_mkIte c (ihx hw.1) (ihy hw.2)
  | case2 _ t _ => exact fun hw => wf_attrT hst hw a

/-- `attrTree` on any term, where the read does not raise. -/
theorem attrTree_ok {st : PStore} (hst : StoreOK σ es st) (a : Attr) (n : Nat) (t : Term) :
    WF σ es t → ∀ {v : Value}, getAttr (t.eval σ es) a es = .ok v →
      ((attrTree st a n t).eval σ es = erase v ∨ (attrTree st a n t).eval σ es = v) ∧
        WF σ es (attrTree st a n t) := by
  fun_induction attrTree st a n t with
  | case1 n c x y ihx ihy =>
    intro hw v h
    simp only [WF] at hw
    cases hc : valBool (c.eval σ es)
    · have r := ihy hw.2 (v := v) (by simpa [Term.eval, hc] using h)
      refine ⟨?_, wf_mkIte c (wf_attrTree_of hst a n x hw.1) r.2⟩
      rw [eval_mkIte_false _ _ hc]; exact r.1
    · have r := ihx hw.1 (v := v) (by simpa [Term.eval, hc] using h)
      refine ⟨?_, wf_mkIte c r.2 (wf_attrTree_of hst a n y hw.2)⟩
      rw [eval_mkIte_true _ _ hc]; exact r.1
  | case2 _ t _ => exact fun hw _ h => attrT_ok hst hw a h

theorem symHasAttr_ok {st : PStore} (hst : StoreOK σ es st) (a : Attr) (ts : List Term)
    (hwf : ∀ t ∈ ts, WF σ es t) :
    OpOK σ es (symHasAttr st a ts) (evalOp es (.hasatr a) (ts.map (·.eval σ es))) := by
  unfold symHasAttr
  split
  next t =>
    have hw := hwf t (List.mem_singleton_self _)
    split
    next u hu =>
      rw [entityOf_some hu]
      intro _
      refine ⟨?_, wf_entryT _ _ _ _ _ _ _⟩
      simp [evalOp, hasAttr, attrsOf, bind, Except.bind, Except.map, erase, hasAttrT_eval hst]
    next hu =>
      split
      next v =>
        have hv := entityOf_none_lit hu
        have : evalOp es (.hasatr a) [v] = evalOp Map.empty (.hasatr a) [v] := by
          simp only [evalOp, hasAttr]
          rw [attrsOf_indep hv _ (fun uid => .ok (Entities.attrsOrEmpty Map.empty uid))]
        simp only [List.map_cons, List.map_nil, eval_lit']
        rw [this]; exact fold_ok
      next =>
        split
        next p hf =>
          intro hnt
          simp only [List.map_cons, List.map_nil] at hnt ⊢
          cases hr : hasAttr (t.eval σ es) a es with
          | error e =>
            have := hasAttr_errors hr; subst this
            simp [evalOp, hr, Except.map] at hnt
          | ok w =>
            obtain ⟨b, rfl⟩ := hasAttr_bool hr
            refine ⟨?_, wf_hasT st t a⟩
            simp [evalOp, hr, Except.map, erase, hasT_eval hst hw a hr]
        next =>
          split
          next hrt =>
            intro _
            obtain ⟨m, hm, hh, -, -⟩ := tree_ok hst a iteDepth t hrt hw
            refine ⟨?_, wf_hasTree st a iteDepth t⟩
            simp [evalOp, hm, hasAttr, attrsOf, bind, Except.bind, Except.map, erase, hh]
          next =>
            split
            next r hr =>
              intro _
              obtain ⟨u, hu, hre, hwr⟩ := uidhHas_ok hst hw hr
              refine ⟨?_, hwr⟩
              simp [evalOp, hu, hasAttr, attrsOf, bind, Except.bind, Except.map, erase, hre]
            next => exact generic_ok _ _
  next => exact generic_ok _ _

theorem uidhGet_ok {st : PStore} (hst : StoreOK σ es st) {t : Term} (hw : WF σ es t) {a : Attr}
    {v : Term} {errs : List (Term × Error)} (hg : uidhGet? st t a = some (v, errs)) :
    OpOK σ es (.split v errs) (evalOp es (.getatr a) [t.eval σ es]) := by
  unfold uidhGet? at hg
  split at hg
  next n ty =>
    obtain ⟨eid, he⟩ := hw
    obtain ⟨b, hb, hbe⟩ := Option.map_eq_some_iff.mp hg
    obtain ⟨cs, hc, hb⟩ := schema_bind hst hb
    simp only [Prod.mk.injEq] at hbe
    obtain ⟨rfl, rfl⟩ := hbe
    intro _
    have ht : Term.eval σ es (.uidh n ty) = .prim (.entityUID { ty, eid }) := by
      simp [Term.eval, he]
    have hex : (Term.app .exists_ [.uidh n ty]).eval σ es =
        .prim (.bool (es.contains { ty, eid })) := by
      simp [eval_app, evalList_eq, Term.eval, he, evalOp]
    rw [ht]
    cases hd : es.find? { ty, eid } with
    | none =>
      cases b <;> simp [SplitOK, eval_mkNot, hex, contains_none hd, evalOp, getAttr_entity, hd,
        Except.map]
    | some d =>
      have hab := attrBy_sound hc hd hb
      have hcon : es.contains { ty, eid } = true := by simp [Map.contains, hd]
      cases b with
      | true =>
        obtain ⟨w, hw'⟩ := Map.contains_iff_some_find?.mp hab
        refine .inr ⟨by simp [eval_mkNot, hex, hcon], ?_, wf_app _ _⟩
        simp [evalOp, getAttr_entity, hd, Map.findOrErr, hw', Except.map, eval_app, evalList_eq,
          Term.eval, he]
      | false =>
        have hn : d.attrs.find? a = none := by
          cases hf : d.attrs.find? a with
          | none => rfl
          | some w => simp [Map.contains, hf] at hab
        refine .inr ⟨by simp [eval_mkNot, hex, hcon], .inl ⟨by simp [eval_bool], ?_⟩⟩
        simp [evalOp, getAttr_entity, hd, Map.findOrErr, hn, Except.map]
  next => cases hg

theorem symGetAttr_ok {st : PStore} (hst : StoreOK σ es st) (a : Attr) (ts : List Term)
    (hwf : ∀ t ∈ ts, WF σ es t) (her : ∀ t ∈ ts, Erased (t.eval σ es)) :
    OpOK σ es (symGetAttr st a ts) (evalOp es (.getatr a) (ts.map (·.eval σ es))) := by
  unfold symGetAttr
  split
  next t =>
    have hw := hwf t (List.mem_singleton_self _)
    have he := her t (List.mem_singleton_self _)
    split
    next u hu =>
      rw [entityOf_some hu]
      intro _
      simp only [List.map_cons, List.map_nil, eval_lit', evalOp, getAttr_entity, SplitOK, eval_mkNot,
        existsT_eval hst, hasAttrT_eval hst, valBool_bool]
      cases hd : es.find? u with
      | none => simp [contains_none hd, Except.map]
      | some d =>
        have hc : es.contains u = true := by simp [Map.contains, hd]
        simp only [hc, Bool.not_true, Entities.attrsOrEmpty, hd, Map.findOrErr]
        cases hv : d.attrs.find? a with
        | none => simp [Map.contains, hv, Except.map]
        | some v =>
          simp only [Map.contains, hv, Option.isSome_some, Bool.not_true, Except.map]
          refine .inr ⟨by simp, .inr ⟨by simp, ?_, attrT_wf hst u a⟩⟩
          rw [attrT_eval hst hd hv]
    next hu =>
      split
      next v =>
        have hv := entityOf_none_lit hu
        have : evalOp es (.getatr a) [v] = evalOp Map.empty (.getatr a) [v] := by
          simp only [evalOp, getAttr]
          rw [attrsOf_indep hv _ (Entities.attrs Map.empty)]
        simp only [List.map_cons, List.map_nil, eval_lit']
        rw [this]; exact fold_ok
      next =>
        split
        next fs isOpen hf =>
          obtain ⟨m, hm, hwfs, hlisted, hclosed⟩ := fieldsOf_ok hf hw
          have hem : Erased (.record m) := hm ▸ he
          simp only [List.map_cons, List.map_nil, hm, evalOp, getAttr_record, Map.findOrErr]
          split
          next p x hx =>
            intro _
            have hfx := hlisted a x (by simp [hx])
            simp only [hfx, Except.map]
            refine ⟨by rw [erased_find hem hfx], ?_⟩
            exact wfFields_mem hwfs (List.mem_of_find?_eq_some hx)
          next hx =>
            split
            next =>
              intro _
              simp only [SplitOK, eval_fails, List.map_cons, List.map_nil, hm, evalOp, getAttr_record,
                Map.findOrErr]
              cases hfm : m.find? a with
              | none => simp [Except.map]
              | some w =>
                simp only [Except.map]
                refine .inr ⟨by simp, by simp [eval_app, evalOp, hm, getAttr_record, Map.findOrErr, hfm,
                  Except.map], wf_app _ _⟩
            next ho =>
              intro _
              have := hclosed (by simpa using ho) a hx
              simp [this, Except.map]
        next =>
          split
          next hrt =>
            obtain ⟨m, hm, hh, ha, hwa⟩ := tree_ok hst a iteDepth t hrt hw
            have hem : Erased (.record m) := hm ▸ he
            have hval : ∀ v, m.find? a = some v → (attrTree st a iteDepth t).eval σ es = v := by
              intro v hv
              rcases ha v hv with h | h
              · rw [h]; exact erased_find hem hv
              · exact h
            simp only [List.map_cons, List.map_nil, hm, evalOp, getAttr_record, Map.findOrErr]
            split
            next hb =>
              have hc := asBool?_eval (σ := σ) (es := es) hb
              rw [hh] at hc
              simp only [Value.prim.injEq, Prim.bool.injEq] at hc
              cases hv : m.find? a with
              | none => simp [Map.contains, hv] at hc
              | some v =>
                intro _
                simp only [Except.map]
                exact ⟨by rw [hval v hv, erased_find hem hv], hwa⟩
            next hb =>
              have hc := asBool?_eval (σ := σ) (es := es) hb
              rw [hh] at hc
              simp only [Value.prim.injEq, Prim.bool.injEq] at hc
              cases hv : m.find? a with
              | none => intro _; simp [Except.map]
              | some v => simp [Map.contains, hv] at hc
            next =>
              intro _
              simp only [SplitOK, eval_mkNot, hh, valBool_bool]
              cases hv : m.find? a with
              | none => simp [Map.contains, hv, Except.map]
              | some v =>
                simp only [Map.contains, hv, Option.isSome_some, Bool.not_true, Except.map]
                refine .inr ⟨by simp, by rw [hval v hv, erased_find hem hv], hwa⟩
          next =>
            split
            next v errs hg => exact uidhGet_ok hst hw hg
            next => exact generic_ok _ _
  next => exact generic_ok _ _

theorem symHasTag_ok {st : PStore} (hst : StoreOK σ es st) (ts : List Term)
    (hwf : ∀ t ∈ ts, WF σ es t) :
    OpOK σ es (symHasTag st ts) (evalOp es .hastag (ts.map (·.eval σ es))) := by
  unfold symHasTag
  split
  next t k =>
    split
    next u kk hu hk =>
      rw [entityOf_some hu, strOf_some hk]
      intro _
      refine ⟨?_, wf_entryT _ _ _ _ _ _ _⟩
      simp [evalOp, apply₂, Cedar.Spec.hasTag, Except.map, erase, hasTagT_eval hst]
    next =>
      split
      next r hr =>
        obtain ⟨rfl, u, hu, hno⟩ := uidhTag_ok hst (hwf t (by simp)) hr
        intro hnt
        refine ⟨?_, wf_bool _⟩
        simp only [List.map_cons, List.map_nil, hu, evalOp] at hnt ⊢
        cases hkv : k.eval σ es with
        | prim p =>
          cases p with
          | string s => simp [apply₂, Cedar.Spec.hasTag, hno, Except.map, erase, eval_bool]
          | _ => simp [hkv, apply₂, Except.map] at hnt
        | _ => simp [hkv, apply₂, Except.map] at hnt
      next => exact generic_ok _ _
  next => exact generic_ok _ _

theorem symGetTag_ok {st : PStore} (hst : StoreOK σ es st) (ts : List Term) :
    OpOK σ es (symGetTag st ts) (evalOp es .gettag (ts.map (·.eval σ es))) := by
  unfold symGetTag
  split
  next t k =>
    split
    next u kk hu hk =>
      rw [entityOf_some hu, strOf_some hk]
      intro _
      simp only [List.map_cons, List.map_nil, eval_lit', evalOp, apply₂, Cedar.Spec.getTag,
        Entities.tags, SplitOK, eval_mkNot, existsT_eval hst, hasTagT_eval hst, valBool_bool]
      cases hd : es.find? u with
      | none => simp [contains_none hd, Map.findOrErr, hd, bind, Except.bind, Except.map]
      | some d =>
        have hc : es.contains u = true := by simp [Map.contains, hd]
        simp only [hc, Bool.not_true, Entities.tagsOrEmpty, hd, Map.findOrErr, bind, Except.bind]
        cases hv : d.tags.find? kk with
        | none => simp [Map.contains, hv, Except.map]
        | some v =>
          simp only [Map.contains, hv, Option.isSome_some, Bool.not_true, Except.map]
          refine .inr ⟨by simp, .inr ⟨by simp, ?_, tagT_wf hst u kk⟩⟩
          rw [tagT_eval hst hd hv]
    next => exact generic_ok _ _
  next => exact generic_ok _ _

theorem wf_inT (st : PStore) (u v : EntityUID) : WF σ es (st.inT u v) := by
  unfold PStore.inT; split
  · exact wf_bool _
  · exact wf_entryT _ _ _ _ _ _ _

theorem inSetK_some {st : PStore} (hst : StoreOK σ es st) (u : EntityUID) :
    ∀ (vs : List Value) (k : Option Bool), inSetK st u vs = some k →
      ∃ uids : List EntityUID, vs.mapM Value.asEntityUID = .ok uids ∧
        ∀ b, k = some b → uids.any (inₑ u · es) = b
  | [], k, h => by
    simp only [inSetK, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, by simp⟩
  | v :: vs, k, h => by
    cases v with
    | prim p =>
      cases p with
      | entityUID w =>
        simp only [inSetK] at h
        cases hr : inSetK st u vs with
        | none => simp [hr] at h
        | some k' =>
          simp only [hr, Option.map_some, Option.some.injEq] at h
          obtain ⟨uids, hm, he⟩ := inSetK_some hst u vs k' hr
          have hw : ∀ c, (st.inT u w).asBool? = some c → inₑ u w es = c := by
            intro c hc
            have := (inT_eval hst u w).symm.trans (asBool?_eval hc)
            simpa using this
          refine ⟨w :: uids, ?_, ?_⟩
          · simp [List.mapM_cons, Value.asEntityUID, hm, bind, Except.bind, pure, Except.pure]
          · intro b hb
            subst h
            simp only [List.any_cons]
            revert hb hw
            generalize (st.inT u w).asBool? = x
            intro hw hb
            rcases x with _ | ⟨_ | _⟩ <;> rcases k' with _ | ⟨_ | _⟩ <;>
              simp_all
      | _ => simp [inSetK] at h
    | _ => simp [inSetK] at h

theorem inSetK_none {st : PStore} (u : EntityUID) :
    ∀ (vs : List Value), inSetK st u vs = none → ∃ e, vs.mapM Value.asEntityUID = .error e
  | [], h => by simp [inSetK] at h
  | v :: vs, h => by
    cases v with
    | prim p =>
      cases p with
      | entityUID w =>
        simp only [inSetK] at h
        cases hr : inSetK st u vs with
        | some _ => simp [hr] at h
        | none =>
          obtain ⟨e, he⟩ := inSetK_none u vs hr
          exact ⟨e, by simp [List.mapM_cons, Value.asEntityUID, he, bind, Except.bind]⟩
      | _ => exact ⟨.typeError, by simp [List.mapM_cons, Value.asEntityUID, bind, Except.bind]⟩
    | _ => exact ⟨.typeError, by simp [List.mapM_cons, Value.asEntityUID, bind, Except.bind]⟩

theorem symIn_ok {st : PStore} (hst : StoreOK σ es st) (ts : List Term)
    (hwf : ∀ t ∈ ts, WF σ es t) :
    OpOK σ es (symIn st ts) (evalOp es .inuids (ts.map (·.eval σ es))) := by
  unfold symIn
  split
  next t w =>
    split
    next u v hu =>
      rw [entityOf_some hu]
      intro _
      exact ⟨by simp [evalOp, apply₂, Except.map, erase, inT_eval hst], wf_inT _ _ _⟩
    next u vs hu =>
      rw [entityOf_some hu]
      split
      next b hr =>
        intro _
        obtain ⟨uids, hm, he⟩ := inSetK_some hst u vs.toList _ hr
        refine ⟨?_, wf_bool b⟩
        simp only [Set.toList] at hm
        simp [evalOp, apply₂, inₛ, Set.mapOrErr, hm, he b rfl, Term.bool, Term.eval, bind,
          Except.bind, Except.map, erase]
      next => exact generic_ok _ _
      next hr =>
        intro hnt
        obtain ⟨e, he⟩ := inSetK_none u vs.toList hr
        simp only [Set.toList] at he
        simp [evalOp, apply₂, inₛ, Set.mapOrErr, he, bind, Except.bind, Except.map] at hnt
    next v _ _ =>
      split
      next r hr =>
        obtain ⟨u, hu, hre, hwr⟩ := uidhIn_ok hst (hwf t (by simp)) hr
        intro _
        refine ⟨?_, hwr⟩
        simp [evalOp, hu, apply₂, Except.map, erase, hre]
      next => exact generic_ok _ _
    next => exact generic_ok _ _
  next => exact generic_ok _ _

theorem symIsType_ok (k : String) (ts : List Term) (hwf : ∀ t ∈ ts, WF σ es t) :
    OpOK σ es (symIsType k ts) (evalOp es (.istype k) (ts.map (·.eval σ es))) := by
  unfold symIsType
  split
  next n ty =>
    obtain ⟨eid, he⟩ := hwf _ (List.mem_singleton_self _)
    intro _
    exact ⟨by simp [Term.eval, he, evalOp], wf_bool _⟩
  next => exact pureOp_ok rfl _

theorem symEq_ok (ts : List Term) (hwf : ∀ t ∈ ts, WF σ es t) :
    OpOK σ es (symEq ts) (evalOp es .eqcell (ts.map (·.eval σ es))) := by
  unfold symEq
  split
  next a b =>
    have hwa := hwf a (by simp)
    have hwb := hwf b (by simp)
    split
    next hab =>
      rw [beq_eq hab]
      intro _
      exact ⟨by simp [evalOp, apply₂, Except.map, erase], wf_bool _⟩
    next =>
      split
      next u hu =>
        intro _
        obtain ⟨h1, h2⟩ := eqBoolLit?_sound (σ := σ) (es := es) hu
        refine ⟨?_, wf_of_isBool h2⟩
        rw [h1]; simp [evalOp, apply₂, Except.map, erase]
      next hu =>
        split
        next n ty u =>
          split
          next hty =>
            obtain ⟨eid, he⟩ := hwa
            intro _
            refine ⟨?_, wf_bool _⟩
            simp only [List.map_cons, List.map_nil, Term.eval, he, eval_lit', evalOp, apply₂, Except.map,
              erase_prim, eval_bool]
            congr 3
            simp only [beq_eq_false_iff_ne, ne_eq, Value.prim.injEq, Prim.entityUID.injEq]
            intro h; rw [← h] at hty; simp at hty
          next => exact generic_ok _ _
        next u n ty =>
          split
          next hty =>
            obtain ⟨eid, he⟩ := hwb
            intro _
            refine ⟨?_, wf_bool _⟩
            simp only [List.map_cons, List.map_nil, Term.eval, he, eval_lit', evalOp, apply₂, Except.map,
              erase_prim, eval_bool]
            congr 3
            simp only [beq_eq_false_iff_ne, ne_eq, Value.prim.injEq, Prim.entityUID.injEq]
            intro h; rw [h] at hty; simp at hty
          next => exact generic_ok _ _
        next n₁ ty₁ n₂ ty₂ =>
          split
          next hty =>
            obtain ⟨eid₁, he₁⟩ := hwa
            obtain ⟨eid₂, he₂⟩ := hwb
            intro _
            refine ⟨?_, wf_bool _⟩
            simp only [List.map_cons, List.map_nil, Term.eval, he₁, he₂, evalOp, apply₂, Except.map,
              erase_prim, eval_bool]
            congr 3
            simp only [beq_eq_false_iff_ne, ne_eq, Value.prim.injEq, Prim.entityUID.injEq]
            intro h; simp only [EntityUID.mk.injEq] at h; rw [h.1] at hty; simp at hty
          next => exact generic_ok _ _
        next => exact pureOp_ok rfl _
  next => exact pureOp_ok rfl _

/-! ### `hasatc` -/

theorem find_erase (kvs : List (Attr × Value)) (a : Attr) :
    (Map.mk (eraseFields kvs)).find? a = ((Map.mk kvs).find? a).map erase := by
  rw [eraseFields_eq_map]; exact Map.find?_mapOnValues erase (Map.mk kvs) a

/-- `hasAttrs` gives the same answer on `erase v` as on `v`. -/
theorem hasAttrs_loop_erase : ∀ (as : List Attr) (v : Value),
    hasAttrs.loop (erase v) as es = hasAttrs.loop v as es
  | [], v => by simp [hasAttrs.loop]
  | a :: as, v => by
    match v with
    | .record (.mk kvs) =>
      rw [erase_record_mk]
      simp only [hasAttrs.loop, attrsOf, find_erase]
      cases (Map.mk kvs).find? a with
      | none => rfl
      | some w => simp only [Option.map_some]; exact hasAttrs_loop_erase as w
    | .prim p => rw [erase_prim]
    | .set (.mk vs) => rw [erase_set_mk]; simp [hasAttrs.loop, attrsOf]
    | .ext (.decimal _) | .ext (.datetime _) | .ext (.duration _) | .ext (.ipaddr _) =>
      rw [erase]
      all_goals simp [hasAttrs.loop, attrsOf]

theorem eval_mkAnd_false {x y : Term} (hx : x.eval σ es = .prim (.bool false)) :
    (mkAnd x y).eval σ es = .prim (.bool false) := by
  unfold mkAnd
  split
  next => simp
  next => simp
  next _ _ h _ => rw [asBool?_eval h] at hx; cases hx
  next => exact hx
  next =>
    split; · simp
    split; · exact hx
    split
    · split; · simp
      split <;> simp [Term.eval, hx]
    · simp [Term.eval, hx]

theorem eval_mkAnd_true {x y : Term} {b : Bool} (hx : x.eval σ es = .prim (.bool true))
    (hy : y.eval σ es = .prim (.bool b)) : (mkAnd x y).eval σ es = .prim (.bool b) := by
  obtain ⟨c, hc⟩ := BV.mkAnd (show BV σ es x from ⟨true, hx⟩) (show BV σ es y from ⟨b, hy⟩)
  have := valBool_mkAnd (σ := σ) (es := es) x y
  rw [hc, hx, hy] at this; simp only [valBool_bool, Bool.true_and] at this
  rw [hc, this]

theorem getAttr_of_orEmpty {v : Value} {r : Map Attr Value} {a : Attr} {w : Value}
    (hr : attrsOf v (fun uid => .ok (es.attrsOrEmpty uid)) = .ok r) (hf : r.find? a = some w) :
    getAttr v a es = .ok w := by
  unfold attrsOf at hr
  split at hr
  next m =>
    simp only [Except.ok.injEq] at hr; subst hr
    simp [getAttr_record, Map.findOrErr, hf]
  next u =>
    simp only [Except.ok.injEq] at hr; subst hr
    rw [getAttr_entity]
    cases hd : es.find? u with
    | none => simp only [Entities.attrsOrEmpty, hd] at hf; simp [Map.empty, Map.find?] at hf
    | some d =>
      simp only [Entities.attrsOrEmpty, hd] at hf
      simp [Map.findOrErr, hf]
  next => simp at hr

theorem wf_hasChainT (st : PStore) : ∀ (t : Term) (as : List Attr), WF σ es (hasChainT st t as)
  | _, [] => wf_bool _
  | t, a :: as =>
    wf_mkAnd (wf_hasTree st a iteDepth t) (wf_hasChainT st (attrTree st a iteDepth t) as)

/-- `hasChainT` evaluates to Cedar's `hasAttrs`. -/
theorem hasChainT_ok {st : PStore} (hst : StoreOK σ es st) :
    ∀ (as : List Attr) (t : Term), WF σ es t →
      hasAttrs.loop (t.eval σ es) as es ≠ .error .typeError →
      ∃ b, hasAttrs.loop (t.eval σ es) as es = .ok (.prim (.bool b)) ∧
        (hasChainT st t as).eval σ es = .prim (.bool b)
  | [], t, _, _ => ⟨true, by simp [hasAttrs.loop], by simp [hasChainT]⟩
  | a :: as, t, hw, hnt => by
    simp only [hasChainT]
    cases hr : attrsOf (t.eval σ es) (fun uid => .ok (es.attrsOrEmpty uid)) with
    | error e => simp [hasAttrs.loop, hr] at hnt
    | ok r =>
      have hhas : hasAttr (t.eval σ es) a es = .ok (.prim (.bool (r.contains a))) := by
        simp [hasAttr, hr, bind, Except.bind]
      have hT := hasTree_eval hst a iteDepth t hw hhas
      cases hf : r.find? a with
      | none =>
        refine ⟨false, by simp [hasAttrs.loop, hr, hf], eval_mkAnd_false ?_⟩
        rw [hT]; simp [Map.contains, hf]
      | some w =>
        have hget : getAttr (t.eval σ es) a es = .ok w := getAttr_of_orEmpty hr hf
        obtain ⟨he, hwa⟩ := attrTree_ok hst a iteDepth t hw hget
        have hloop : hasAttrs.loop ((attrTree st a iteDepth t).eval σ es) as es = hasAttrs.loop w as es := by
          rcases he with he | he <;> rw [he]
          exact hasAttrs_loop_erase as w
        have hnt' : hasAttrs.loop ((attrTree st a iteDepth t).eval σ es) as es ≠ .error .typeError := by
          rw [hloop]; simpa [hasAttrs.loop, hr, hf] using hnt
        obtain ⟨b, hb, hc⟩ := hasChainT_ok hst as (attrTree st a iteDepth t) hwa hnt'
        refine ⟨b, ?_, eval_mkAnd_true ?_ hc⟩
        · rw [hloop] at hb
          simp only [hasAttrs.loop, hr, hf]
          exact hb
        · rw [hT]; simp [Map.contains, hf]

/-- `eqT a b` evaluates to `a == b`. -/
theorem eqT_eval {a b : Term} (ha : WF σ es a) (hb : WF σ es b) :
    (eqT a b).eval σ es = .prim (.bool (a.eval σ es == b.eval σ es)) := by
  unfold eqT
  split
  next t ht =>
    have hok := symEq_ok [a, b] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    rw [ht] at hok
    have := (hok (by simp [evalOp, apply₂, Except.map])).1
    simp [evalOp, apply₂, Except.map, erase_prim] at this
    exact this.symm
  next => exact eval_eqcell a b

theorem symNot_ok (ts : List Term) :
    OpOK σ es (symNot ts) (evalOp es .notbol (ts.map (·.eval σ es))) := by
  unfold symNot
  split
  · rename_i t
    split
    · rename_i u hu
      split
      · rename_i hb
        intro _
        obtain ⟨hbt, hv⟩ := negOf?_sound (σ := σ) (es := es) hu
        obtain ⟨c, hc⟩ := isBool_eval (σ := σ) (es := es) hb
        obtain ⟨d, hd⟩ := isBool_eval (σ := σ) (es := es) hbt
        rw [hd, hc] at hv; simp only [valBool_bool] at hv; subst hv
        refine ⟨?_, wf_of_isBool hb⟩
        simp [hd, hc, evalOp, apply₁, Except.map, erase]
      · exact pureOp_ok rfl _
    · exact pureOp_ok rfl _
  · exact pureOp_ok rfl _

public theorem symOp_ok {st : PStore} (hst : StoreOK σ es st) (o : Op) (ts : List Term)
    (hwf : ∀ t ∈ ts, WF σ es t) (her : ∀ t ∈ ts, Erased (t.eval σ es)) :
    OpOK σ es (symOp st o ts) (evalOp es o (ts.map (·.eval σ es))) := by
  unfold symOp
  split
  · exact symExists_ok hst ts
  · exact symHasAttr_ok hst _ ts hwf
  · exact symGetAttr_ok hst _ ts hwf her
  · exact symHasTag_ok hst ts hwf
  · exact symGetTag_ok hst ts
  · exact symIn_ok hst ts hwf
  · exact symIsType_ok _ ts hwf
  · exact symEq_ok ts hwf
  · exact symNot_ok ts
  · next o h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    apply pureOp_ok
    cases o <;> simp_all [Op.readsStore]

end Cedarz.Thm
