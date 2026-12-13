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
  CedarzSpec.Thm.Reduce — the reducer of `Exec/Reduce.lean` keeps values: the
  boolean terms and the rules on them (`isBool_eval`, `compl_sound`,
  `excl_sound`, `implies_sound`, `resolve_sound`, `strengthen_sound`), the
  builders evaluate as their connective (`valBool_mkAnd`, `valBool_mkOr`,
  `eval_mkNot`, `eval_mkIte_true/false`) and keep `WF`, the guard of a state
  holds exactly when its facts and `rest` do (`guard_holds`), and rewriting
  under facts that hold (`norm`) keeps the value of a term.
-/
module

public import CedarzSpec.Thm.Basic
import all CedarzSpec.Thm.Defs
import all CedarzSpec.Exec.VM
import all CedarzSpec.Exec.Reduce
import all CedarzSpec.Exec.Term
import all CedarxSpec.Semantics.InstrSem
import all Cedar.Spec.ExtFun

namespace Cedarz.Thm

open Cedar.Spec Cedar.Data
open Cedarx Cedarx.Packed Cedarx.InstrSem Cedarx.ProgSem
open Cedarz

variable {σ : Nat → Value} {es : Entities}

/-! ### Boolean terms -/

theorem erase_bool_of {r : Result Value} {v : Value} (h : r.map erase = .ok v)
    (hr : ∀ w, r = .ok w → ∃ b, w = .prim (.bool b)) : ∃ b, v = .prim (.bool b) := by
  cases hrr : r with
  | error e => rw [hrr] at h; simp [Except.map] at h
  | ok w =>
    rw [hrr] at h; simp only [Except.map, Except.ok.injEq] at h; subst h
    obtain ⟨b, rfl⟩ := hr w hrr; exact ⟨b, rfl⟩

theorem apply₂_bool {op : BinaryOp} (hop : op = .eq ∨ op = .mem) {a b w : Value}
    (hw : apply₂ op a b es = .ok w) : ∃ c, w = .prim (.bool c) := by
  rcases hop with rfl | rfl
  · simp [apply₂] at hw; exact ⟨_, hw.symm⟩
  · unfold apply₂ at hw
    rcases a with ⟨⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨u⟩⟩ | _ | _ | _ <;>
      rcases b with ⟨⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨u'⟩⟩ | s | _ | _ <;> simp at hw
    all_goals first | exact ⟨_, hw.symm⟩ | skip
    unfold inₛ at hw
    cases h : s.mapOrErr Value.asEntityUID Error.typeError <;> simp [h, bind, Except.bind] at hw
    exact ⟨_, hw.symm⟩

public theorem hasAttr_bool {a w : Value} {n : String} (hw : hasAttr a n es = .ok w) :
    ∃ c, w = .prim (.bool c) := by
  unfold hasAttr at hw
  cases h : attrsOf a (fun uid => .ok (es.attrsOrEmpty uid)) <;> simp [h, bind, Except.bind] at hw
  exact ⟨_, hw.symm⟩

theorem call_bool {f : ExtFun}
    (hf : f = .lessThan ∨ f = .lessThanOrEqual ∨ f = .greaterThan ∨ f = .greaterThanOrEqual ∨
      f = .isIpv4 ∨ f = .isIpv6 ∨ f = .isLoopback ∨ f = .isMulticast ∨ f = .isInRange)
    {vs : List Value} {w : Value} (h : call f vs = .ok w) : ∃ b, w = .prim (.bool b) := by
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold call at h <;> split at h <;> (try simp only [reduceCtorEq] at h) <;>
    (try (simp only [Except.ok.injEq] at h; exact ⟨_, h.symm⟩))
  all_goals (try contradiction)
  all_goals
    split at h <;> simp only [bind, Except.bind, reduceCtorEq] at h
    split at h <;> simp only [reduceCtorEq, Except.ok.injEq] at h
    exact ⟨_, h.symm⟩

theorem extCall_bool {op : ExtOp} (ho : (Op.ext op).boolRes = true) {vs : List Value}
    {w : Value} (h : InstrSem.extCall op vs = .ok w) : ∃ b, w = .prim (.bool b) := by
  cases op <;> simp only [Op.boolRes, Bool.false_eq_true] at ho <;>
    unfold InstrSem.extCall at h <;> exact call_bool (by simp [ExtOp.fn]) h

public theorem boolRes_ok {o : Op} (ho : o.boolRes = true) {vs : List Value} {v : Value}
    (h : evalOp es o vs = .ok v) : ∃ b, v = .prim (.bool b) := by
  cases o
  case ext op =>
    apply erase_bool_of h; intro w hw; exact extCall_bool ho hw
  all_goals simp only [Op.boolRes, Bool.false_eq_true] at ho
  all_goals
    rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp only [evalOp] at h
  all_goals first
    | (simp at h; done)
    | (rcases a with ⟨⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨u⟩⟩ | _ | _ | _ <;> simp at h
       exact ⟨_, h.symm⟩)
    | (apply erase_bool_of h; intro w hw; exact apply₂_bool (.inl rfl) hw)
    | (apply erase_bool_of h; intro w hw; exact apply₂_bool (.inr rfl) hw)
    | (apply erase_bool_of h; intro w hw; exact hasAttr_bool hw)
    | (apply erase_bool_of h; intro w hw
       simp only [apply₁, apply₂, hasTag] at hw
       split at hw <;> (try simp only [Except.ok.injEq] at hw) <;>
         (try (subst hw; exact ⟨_, rfl⟩)) <;> (try simp_all)
       done)

/-- A boolean term evaluates to a boolean. -/
public theorem isBool_eval {t : Term} (h : t.isBool = true) : ∃ b, t.eval σ es = .prim (.bool b) := by
  cases t <;> simp only [Term.isBool, Bool.false_eq_true] at h
  case lit v =>
    match v, h with
    | .prim (.bool b), _ => exact ⟨b, rfl⟩
  case app o ts =>
    simp only [Term.eval]; split
    · exact boolRes_ok h ‹_›
    · exact ⟨false, rfl⟩
  case fails o ts e => simp only [Term.eval]; split <;> exact ⟨_, rfl⟩
  all_goals exact ⟨_, rfl⟩

/-- `negOf?` is a negation, of a boolean term. -/
public theorem negOf?_sound {t u : Term} (h : t.negOf? = some u) :
    t.isBool = true ∧ valBool (t.eval σ es) = !valBool (u.eval σ es) := by
  unfold Term.negOf? at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp [Term.isBool, Term.eval]
  · rename_i v
    split at h
    · rename_i hv
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨b, hb⟩ := isBool_eval (σ := σ) (es := es) hv
      refine ⟨by simp [Term.isBool, Op.boolRes], ?_⟩
      cases b <;> simp [Term.eval, Term.evalList, hb, evalOp, apply₂, Except.map, erase]
    · simp at h
  · rename_i v
    split at h
    · rename_i hv
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨b, hb⟩ := isBool_eval (σ := σ) (es := es) hv
      refine ⟨by simp [Term.isBool, Op.boolRes], ?_⟩
      cases b <;> simp [Term.eval, Term.evalList, hb, evalOp, apply₁, Except.map, erase]
    · simp at h
  · simp at h

public theorem compl_sound {t u : Term} (h : compl t u = true) :
    valBool (t.eval σ es) = !valBool (u.eval σ es) := by
  unfold compl at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact (negOf?_sound h).2
  · rw [(negOf?_sound h).2]; simp

public theorem excl_sound {t u : Term} (h : excl t u = true) :
    (valBool (t.eval σ es) && valBool (u.eval σ es)) = false := by
  unfold excl at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [compl_sound h]; simp
  · split at h
    · rename_i o ts e p us f
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hne⟩ := h
      simp only [Term.eval]
      split <;> simp_all
    · simp at h

public theorem implies_sound {t u : Term} (h : implies t u = true)
    (ht : valBool (t.eval σ es) = true) : valBool (u.eval σ es) = true := by
  unfold implies at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [← beq_eq h]; exact ht
  · split at h
    · rename_i v hv
      rw [(negOf?_sound hv).2]
      have := excl_sound (σ := σ) (es := es) h
      rw [ht] at this; simpa using this
    · simp at h

/-! ### The spines -/

public theorem conjs_all : ∀ (n : Nat) (t : Term),
    valBool (t.eval σ es) = (conjs n t).all (fun c => valBool (c.eval σ es))
  | 0, t => by simp [conjs]
  | n + 1, t => by
    cases t <;> simp only [conjs, List.all_cons, List.all_nil, Bool.and_true]
    split
    · rename_i x y _
      simp only [List.all_cons]; rw [← conjs_all n y]; simp [Term.eval]
    · simp

public theorem disjs_any : ∀ (n : Nat) (t : Term),
    valBool (t.eval σ es) = (disjs n t).any (fun c => valBool (c.eval σ es))
  | 0, t => by simp [disjs]
  | n + 1, t => by
    cases t <;> simp only [disjs, List.any_cons, List.any_nil, Bool.or_false]
    split
    · rename_i x y _
      simp only [List.any_cons]; rw [← disjs_any n x]; simp [Term.eval, Bool.or_comm]
    · simp

/-- A conjunct is a boolean term, or the term itself. -/
public theorem mem_conjs : ∀ {n : Nat} {t c : Term}, c ∈ conjs n t → c.isBool = true ∨ c = t
  | 0, t, c, h => by simp [conjs] at h; exact .inr h
  | n + 1, t, c, h => by
    cases t <;> simp only [conjs, List.mem_singleton] at h <;> try exact .inr h
    split at h
    · rename_i x y hb
      simp only [Bool.and_eq_true] at hb
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact .inl hb.1
      · rcases mem_conjs h with h | rfl
        · exact .inl h
        · exact .inl hb.2
    · simp only [List.mem_singleton] at h; exact .inr h

public theorem mem_resolve : ∀ {xs ys cs : List Term}, resolve xs ys = some cs →
    ∀ c ∈ cs, c ∈ xs
  | x :: xs, y :: ys, cs, h, c, hc => by
    unfold resolve at h
    split at h
    · cases hr : resolve xs ys with
      | none => simp [hr] at h
      | some cs' =>
        simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
        simp only [List.mem_cons] at hc ⊢
        rcases hc with rfl | hc
        · exact .inl rfl
        · exact .inr (mem_resolve hr c hc)
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact List.mem_cons_of_mem _ hc
      · simp at h
  | [], _, _, h, _, _ => by simp [resolve] at h
  | _ :: _, [], _, h, _, _ => by simp [resolve] at h

public theorem resolve_sound : ∀ {xs ys cs : List Term}, resolve xs ys = some cs →
    (xs.all (fun c => valBool (c.eval σ es)) || ys.all (fun c => valBool (c.eval σ es))) =
      cs.all (fun c => valBool (c.eval σ es))
  | x :: xs, y :: ys, cs, h => by
    unfold resolve at h
    split at h
    · rename_i hxy
      cases hr : resolve xs ys with
      | none => simp [hr] at h
      | some cs' =>
        simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
        rw [← beq_eq hxy]
        simp only [List.all_cons, ← resolve_sound hr]
        cases valBool (x.eval σ es) <;> simp
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hc, rfl⟩ := hc
        simp only [Option.some.injEq] at h; subst h
        simp only [List.all_cons, compl_sound hc]
        cases valBool (y.eval σ es) <;> simp
      · simp at h
  | [], _, _, h => by simp [resolve] at h
  | _ :: _, [], _, h => by simp [resolve] at h

/-! ### The builders -/

/-- A value that is a boolean. -/
@[expose] public def BV (σ : Nat → Value) (es : Entities) (t : Term) : Prop :=
  ∃ b, t.eval σ es = .prim (.bool b)

public theorem BV.of_isBool {t : Term} (h : t.isBool = true) : BV σ es t := isBool_eval h

public theorem BV.bool (b : Bool) : BV σ es (Term.bool b) := ⟨b, by simp⟩

public theorem valBool_mkAnd (a b : Term) :
    valBool ((mkAnd a b).eval σ es) = (valBool (a.eval σ es) && valBool (b.eval σ es)) := by
  unfold mkAnd
  split
  next _ _ h => simp [asBool?_eval (σ := σ) (es := es) h]
  next _ _ h _ => simp [asBool?_eval (σ := σ) (es := es) h]
  next _ _ h _ => simp [asBool?_eval (σ := σ) (es := es) h]
  next _ _ h _ _ => simp [asBool?_eval (σ := σ) (es := es) h]
  next =>
    split
    · rename_i h; rw [excl_sound h]; simp
    split
    · rename_i h
      cases ha : valBool (a.eval σ es)
      · simp
      · simp [implies_sound h ha]
    split
    · rename_i b₁ b₂
      split
      · rename_i h
        have := excl_sound (σ := σ) (es := es) h
        simp only [Term.eval, valBool_bool]
        cases ha : valBool (a.eval σ es) <;> simp_all
      split
      · rename_i h
        simp only [Term.eval, valBool_bool]
        cases ha : valBool (a.eval σ es)
        · simp
        · simp [implies_sound h ha]
      · simp [Term.eval]
    · simp [Term.eval]

public theorem BV.mkAnd {a b : Term} (ha : BV σ es a) (hb : BV σ es b) : BV σ es (mkAnd a b) := by
  unfold Cedarz.mkAnd
  split
  · exact BV.bool _
  · exact BV.bool _
  · exact hb
  · exact ha
  · split; · exact BV.bool _
    split; · exact ha
    split
    · split; · exact BV.bool _
      split <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

public theorem valBool_mkAnds : ∀ (ts : List Term),
    valBool ((mkAnds ts).eval σ es) = ts.all (fun t => valBool (t.eval σ es))
  | [] => by simp [mkAnds]
  | [t] => by simp [mkAnds]
  | t :: u :: ts => by
    show valBool ((mkAnd t (mkAnds (u :: ts))).eval σ es) = _
    rw [valBool_mkAnd, valBool_mkAnds (u :: ts)]; simp

public theorem BV.mkAnds : ∀ {ts : List Term}, (∀ t ∈ ts, BV σ es t) → BV σ es (mkAnds ts)
  | [], _ => BV.bool true
  | [t], h => h t (by simp)
  | t :: u :: ts, h => by
    show BV σ es (Cedarz.mkAnd t (Cedarz.mkAnds (u :: ts)))
    exact BV.mkAnd (h t (by simp)) (BV.mkAnds (fun x hx => h x (by simp [hx])))

theorem any_compl_true {ds : List Term} {b : Term}
    (h : ds.any (compl · b) = true) (ha : ds.any (fun c => valBool (c.eval σ es)) = false) :
    valBool (b.eval σ es) = true := by
  simp only [List.any_eq_true] at h
  obtain ⟨d, hd, hc⟩ := h
  have hd' : valBool (d.eval σ es) = false := by
    simp only [List.any_eq_false] at ha; simpa using ha d hd
  rw [compl_sound hc] at hd'; simpa using hd'

theorem all_filter_compl {ds : List Term} (ha : ds.any (fun c => valBool (c.eval σ es)) = false) :
    ∀ cs : List Term, cs.all (fun c => valBool (c.eval σ es)) =
      (cs.filter fun c => !ds.any (compl · c)).all (fun c => valBool (c.eval σ es))
  | [] => rfl
  | c :: cs => by
    rw [List.filter_cons]
    cases hp : ds.any (compl · c)
    · simp [all_filter_compl ha cs]
    · simp [any_compl_true hp ha, all_filter_compl ha cs]

public theorem valBool_mkOrLast {ds : List Term} {a b : Term}
    (hd : valBool (a.eval σ es) = ds.any (fun c => valBool (c.eval σ es))) :
    valBool ((mkOrLast ds a b).eval σ es) = (valBool (a.eval σ es) || valBool (b.eval σ es)) := by
  unfold mkOrLast
  split
  · rename_i h; simp [asBool?_eval (σ := σ) (es := es) h]
  · rename_i h; simp [asBool?_eval (σ := σ) (es := es) h]
  · split
    · rename_i h
      cases ha : valBool (a.eval σ es)
      · rw [hd] at ha; simp [any_compl_true h ha]
      · simp
    · simp [Term.eval]

theorem all_eraseIdx {p : Term → Bool} :
    ∀ (l : List Term) (i : Nat) (hi : i < l.length), l.all p = (p l[i] && (l.eraseIdx i).all p)
  | _ :: _, 0, _ => by simp
  | x :: l, i + 1, hi => by
    have hi' : i < l.length := by simp at hi; omega
    simp only [List.all_cons, List.getElem_cons_succ, List.eraseIdx_cons_succ]
    rw [all_eraseIdx l i hi']
    cases p x <;> cases p l[i] <;> simp

theorem all_of_contains {p : Term → Bool} {xs ys : List Term}
    (hs : ys.all (xs.contains ·) = true) (hx : xs.all p = true) : ys.all p = true := by
  simp only [List.all_eq_true] at hs hx ⊢
  intro y hy
  obtain ⟨z, hz, e⟩ := List.contains_iff_exists_mem_beq.mp (hs y hy)
  rw [beq_eq e]; exact hx z hz

/-- `strengthen` keeps the value of the disjunction. -/
public theorem strengthen_sound {xs ys cs : List Term} (h : strengthen xs ys = some cs) :
    (xs.all (fun c => valBool (c.eval σ es)) || ys.all (fun c => valBool (c.eval σ es))) =
      (cs.all (fun c => valBool (c.eval σ es)) || ys.all (fun c => valBool (c.eval σ es))) := by
  unfold strengthen at h
  obtain ⟨i, hi, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨j, hj, h⟩ := List.exists_of_findSome?_eq_some h
  rw [List.mem_range] at hi hj
  unfold strengthenAt at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hc, hs⟩ := hc
    rw [getElem!_pos xs i hi, getElem!_pos ys j hj] at hc
    have hcv := compl_sound (σ := σ) (es := es) hc
    rw [all_eraseIdx xs i hi, all_eraseIdx ys j hj]
    have hsub := fun hx => all_of_contains (p := fun c => valBool (c.eval σ es)) hs hx
    revert hcv hsub
    cases valBool (xs[i].eval σ es) <;> cases valBool (ys[j].eval σ es) <;>
      cases (xs.eraseIdx i).all (fun c => valBool (c.eval σ es)) <;>
      cases (ys.eraseIdx j).all (fun c => valBool (c.eval σ es)) <;> simp
  · simp at h

public theorem valBool_mkOr1 (a b : Term) :
    valBool ((mkOr1 a b).eval σ es) = (valBool (a.eval σ es) || valBool (b.eval σ es)) := by
  unfold mkOr1
  split
  next _ _ h => simp [asBool?_eval (σ := σ) (es := es) h]
  next _ _ h _ => simp [asBool?_eval (σ := σ) (es := es) h]
  next _ _ h _ => simp [asBool?_eval (σ := σ) (es := es) h]
  next _ _ h _ _ => simp [asBool?_eval (σ := σ) (es := es) h]
  next =>
    have hd := disjs_any (σ := σ) (es := es) spine a
    simp only
    split
    · rename_i h
      cases ha : valBool (a.eval σ es)
      · rw [hd] at ha; simp [any_compl_true h ha]
      · simp
    split
    · rename_i h
      cases hb : valBool (b.eval σ es)
      · simp
      · simp [implies_sound h hb]
    split
    · rename_i h
      cases ha : valBool (a.eval σ es)
      · simp
      · simp [implies_sound h ha]
    split
    · rename_i cs h
      rw [valBool_mkAnds, ← resolve_sound h, ← conjs_all, ← conjs_all]
    · rename_i h
      split
      · rename_i hlt
        rw [valBool_mkOrLast hd, valBool_mkAnds]
        cases ha : valBool (a.eval σ es)
        · simp only [Bool.false_or]
          rw [conjs_all (σ := σ) (es := es) spine b]
          rw [hd] at ha
          exact (all_filter_compl ha _).symm
        · simp
      · have hdb := disjs_any (σ := σ) (es := es) spine b
        split
        · rw [valBool_mkOrLast hdb, valBool_mkAnds, Bool.or_comm]
          cases hb : valBool (b.eval σ es)
          · simp only [Bool.or_false]
            rw [conjs_all (σ := σ) (es := es) spine a]
            rw [hdb] at hb
            exact (all_filter_compl hb _).symm
          · simp
        · split
          · rename_i cs hs
            rw [valBool_mkOrLast hdb, valBool_mkAnds, Bool.or_comm,
              conjs_all (σ := σ) (es := es) spine a, conjs_all (σ := σ) (es := es) spine b,
              strengthen_sound hs]
          · split
            · rename_i cs hs
              rw [valBool_mkOrLast hd, valBool_mkAnds,
                conjs_all (σ := σ) (es := es) spine a, conjs_all (σ := σ) (es := es) spine b]
              have := strengthen_sound (σ := σ) (es := es) hs
              rw [Bool.or_comm] at this
              rw [this]; exact Bool.or_comm _ _
            · simp [Term.eval]


public theorem BV.mkOrLast {ds : List Term} {a b : Term} (ha : BV σ es a) :
    BV σ es (mkOrLast ds a b) := by
  unfold Cedarz.mkOrLast
  split
  · exact BV.bool _
  · exact ha
  · split
    · exact BV.bool _
    · exact ⟨_, rfl⟩

/-- A conjunct of a boolean value is one. -/
theorem BV.conj {n : Nat} {t c : Term} (ht : BV σ es t) (hc : c ∈ conjs n t) : BV σ es c := by
  rcases mem_conjs hc with h | rfl
  · exact BV.of_isBool h
  · exact ht

public theorem BV.mkOr1 {a b : Term} (ha : BV σ es a) (hb : BV σ es b) : BV σ es (mkOr1 a b) := by
  unfold Cedarz.mkOr1
  split
  · exact BV.bool _
  · exact BV.bool _
  · exact hb
  · exact ha
  · simp only
    split; · exact BV.bool _
    split; · exact ha
    split; · exact hb
    split
    · rename_i cs h
      exact BV.mkAnds fun c hc => BV.conj ha (mem_resolve h c hc)
    · split
      · exact BV.mkOrLast ha
      · split
        · exact BV.mkOrLast hb
        · split
          · exact BV.mkOrLast hb
          · split
            · exact BV.mkOrLast ha
            · exact ⟨_, rfl⟩

theorem all_filterIn (f : Term → Bool) (ys : List Term) : ∀ xs : List Term,
    xs.all f = ((filterIn xs ys true).all f && (filterIn xs ys false).all f)
  | [] => rfl
  | x :: xs => by
    have ih := all_filterIn f ys xs
    simp only [filterIn] at ih ⊢
    rw [List.filter_cons, List.filter_cons, List.all_cons, ih]
    have e1 : (false == true) = false := rfl
    have e2 : (false == false) = true := rfl
    have e3 : (true == true) = true := rfl
    have e4 : (true == false) = false := rfl
    cases ys.contains x <;>
      simp only [e1, e2, e3, e4, Bool.false_eq_true, ↓reduceIte, List.all_cons] <;>
      generalize (List.filter (fun x => ys.contains x == true) xs).all f = p <;>
      generalize (List.filter (fun x => ys.contains x == false) xs).all f = q <;>
      cases f x <;> cases p <;> cases q <;> rfl

theorem all_congr_mem {f : Term → Bool} {l₁ l₂ : List Term} (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.all f = l₂.all f := by
  rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
  exact ⟨fun H x hx => H x ((h x).mpr hx), fun H x hx => H x ((h x).mp hx)⟩

theorem mem_filterIn_true {xs ys : List Term} {x : Term} :
    x ∈ filterIn xs ys true ↔ x ∈ xs ∧ x ∈ ys := by
  simp [filterIn, List.mem_filter]

theorem all_eq_true_of_length {f : Term → Bool} {l : List Term} (h : l.length = 0) : l.all f = true := by
  rw [List.length_eq_zero_iff.mp h]; rfl

public theorem valBool_mkOr (a b : Term) :
    valBool ((mkOr a b).eval σ es) = (valBool (a.eval σ es) || valBool (b.eval σ es)) := by
  unfold mkOr
  split
  · simp only
    split
    · exact valBool_mkOr1 a b
    · have hA := conjs_all (σ := σ) (es := es) spine a
      have hB := conjs_all (σ := σ) (es := es) spine b
      rw [all_filterIn _ (conjs spine b)] at hA
      rw [all_filterIn _ (conjs spine a)] at hB
      rw [all_congr_mem (l₁ := filterIn (conjs spine b) (conjs spine a) true)
        (l₂ := filterIn (conjs spine a) (conjs spine b) true)
        (fun x => by simp only [mem_filterIn_true]; exact And.comm)] at hB
      rw [hA, hB]
      split
      · rename_i hr
        rw [valBool_mkAnds]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hr
        rcases hr with hr | hr
        · rw [all_eq_true_of_length hr]
          cases (filterIn (conjs spine a) (conjs spine b) true).all (fun c => valBool (c.eval σ es)) <;> simp
        · rw [all_eq_true_of_length hr]
          cases (filterIn (conjs spine a) (conjs spine b) true).all (fun c => valBool (c.eval σ es)) <;> simp
      · rw [valBool_mkAnd, valBool_mkOr1, valBool_mkAnds, valBool_mkAnds, valBool_mkAnds]
        cases (filterIn (conjs spine a) (conjs spine b) true).all (fun c => valBool (c.eval σ es)) <;> simp
  · exact valBool_mkOr1 a b

theorem BV.filterIn {n : Nat} {t : Term} (ht : BV σ es t) (ys : List Term) (k : Bool) :
    ∀ c ∈ Cedarz.filterIn (conjs n t) ys k, BV σ es c := by
  intro c hc
  exact BV.conj ht (List.mem_filter.mp hc).1

public theorem BV.mkOr {a b : Term} (ha : BV σ es a) (hb : BV σ es b) : BV σ es (mkOr a b) := by
  unfold Cedarz.mkOr
  split
  · simp only
    split
    · exact BV.mkOr1 ha hb
    · split
      · exact BV.mkAnds (BV.filterIn ha _ _)
      · exact BV.mkAnd (BV.mkOr1 (BV.mkAnds (BV.filterIn ha _ _)) (BV.mkAnds (BV.filterIn hb _ _)))
          (BV.mkAnds (BV.filterIn ha _ _))
  · exact BV.mkOr1 ha hb

public theorem eval_mkNot (a : Term) :
    (mkNot a).eval σ es = .prim (.bool (!valBool (a.eval σ es))) := by
  unfold mkNot
  split
  · simp [Term.eval, valBool]
  · split
    · rename_i u hu
      split
      · rename_i hb
        obtain ⟨b, hb'⟩ := isBool_eval (σ := σ) (es := es) hb
        rw [(negOf?_sound hu).2, hb']; simp
      · simp [Term.eval]
    · simp [Term.eval]

public theorem eval_iteBranch {c : Term} (b : Bool) (h : valBool (c.eval σ es) = b) (t : Term) :
    (iteBranch c b t).eval σ es = t.eval σ es := by
  unfold iteBranch
  split
  · rename_i c' t' e'
    split
    · rename_i hcc; rw [beq_eq hcc]; cases b <;> simp [Term.eval, h]
    · rfl
  · rfl

theorem eval_mkIte_none {c : Term} (t e : Term) (hc : c.asBool? = none) :
    (mkIte c t e).eval σ es =
      (if valBool (c.eval σ es) then (iteBranch c true t).eval σ es
       else (iteBranch c false e).eval σ es) := by
  unfold mkIte
  rw [hc]
  dsimp only
  cases hv : valBool (c.eval σ es)
  · have he := eval_iteBranch (σ := σ) (es := es) false hv e
    by_cases hte : (iteBranch c true t == iteBranch c false e) = true
    · rw [if_pos hte, beq_eq hte]; simp
    · rw [if_neg hte]
      rcases h1 : (iteBranch c true t).asBool? with _ | ⟨_ | _⟩ <;>
        rcases h2 : (iteBranch c false e).asBool? with _ | ⟨_ | _⟩ <;>
        simp only [Bool.false_eq_true, ↓reduceIte]
      all_goals first
        | (simp [Term.eval, hv]; done)
        | (rw [eval_mkNot, hv, asBool?_eval h2]; rfl)
        | (split
           · rename_i hb
             obtain ⟨b, hb'⟩ := isBool_eval (σ := σ) (es := es) hb
             rw [asBool?_eval h2, hb']; rw [hb'] at hv; simp at hv; simp [hv]
           · simp [Term.eval, hv])
  · by_cases hte : (iteBranch c true t == iteBranch c false e) = true
    · rw [if_pos hte]; simp
    · rw [if_neg hte]
      rcases h1 : (iteBranch c true t).asBool? with _ | ⟨_ | _⟩ <;>
        rcases h2 : (iteBranch c false e).asBool? with _ | ⟨_ | _⟩ <;>
        simp only [↓reduceIte]
      all_goals first
        | (simp [Term.eval, hv]; done)
        | (rw [eval_mkNot, hv, asBool?_eval h1]; rfl)
        | (split
           · rename_i hb
             obtain ⟨b, hb'⟩ := isBool_eval (σ := σ) (es := es) hb
             rw [asBool?_eval h1, hb']; rw [hb'] at hv; simp at hv; simp [hv]
           · simp [Term.eval, hv])

public theorem eval_mkIte_true {c : Term} (t e : Term) (h : valBool (c.eval σ es) = true) :
    (mkIte c t e).eval σ es = t.eval σ es := by
  cases hc : c.asBool? with
  | some b =>
    rw [asBool?_eval hc] at h; simp at h; subst h
    simp [mkIte, hc]
  | none => rw [eval_mkIte_none t e hc, h]; exact eval_iteBranch true h t

public theorem eval_mkIte_false {c : Term} (t e : Term) (h : valBool (c.eval σ es) = false) :
    (mkIte c t e).eval σ es = e.eval σ es := by
  cases hc : c.asBool? with
  | some b =>
    rw [asBool?_eval hc] at h; simp at h; subst h
    simp [mkIte, hc]
  | none => rw [eval_mkIte_none t e hc, h]; exact eval_iteBranch false h e

/-! ### Well-formed terms -/

public theorem wf_of_isBool {t : Term} (h : t.isBool = true) : WF σ es t := by
  cases t <;> simp_all [Term.isBool, WF]

public theorem wf_bool (b : Bool) : WF σ es (Term.bool b) := by simp [Term.bool, WF]

public theorem wf_mkNot (a : Term) : WF σ es (mkNot a) := by
  unfold mkNot
  split
  · exact wf_bool _
  · split
    · split
      · exact wf_of_isBool (by assumption)
      · simp [WF]
    · simp [WF]

theorem wf_iteBranch (c : Term) (b : Bool) {t : Term} (h : WF σ es t) :
    WF σ es (iteBranch c b t) := by
  unfold iteBranch
  split
  · simp only [WF] at h
    split
    · cases b
      · exact h.2
      · exact h.1
    · simp only [WF]; exact h
  · exact h

public theorem wf_mkIte (c : Term) {t e : Term} (ht : WF σ es t) (he : WF σ es e) :
    WF σ es (mkIte c t e) := by
  unfold mkIte
  have ht' := wf_iteBranch (σ := σ) (es := es) c true ht
  have he' := wf_iteBranch (σ := σ) (es := es) c false he
  split
  · exact ht
  · exact he
  · dsimp only
    repeat' split
    all_goals first
      | exact ht'
      | exact wf_of_isBool ‹_›
      | exact wf_mkNot _
      | (simp only [WF]; exact ⟨ht', he'⟩)

public theorem wf_mkAnd {a b : Term} (ha : WF σ es a) (hb : WF σ es b) : WF σ es (mkAnd a b) := by
  unfold mkAnd
  split
  · exact wf_bool _
  · exact wf_bool _
  · exact hb
  · exact ha
  · split; · exact wf_bool _
    split; · exact ha
    split
    · split; · exact wf_bool _
      split <;> simp [WF]
    · simp [WF]

public theorem wf_mkAnds : ∀ {ts : List Term}, (∀ t ∈ ts, WF σ es t) → WF σ es (mkAnds ts)
  | [], _ => wf_bool true
  | [t], h => h t (by simp)
  | t :: u :: ts, h => by
    show WF σ es (mkAnd t (mkAnds (u :: ts)))
    exact wf_mkAnd (h t (by simp)) (wf_mkAnds (fun x hx => h x (by simp [hx])))

theorem wf_conj {n : Nat} {t c : Term} (ht : WF σ es t) (hc : c ∈ conjs n t) : WF σ es c := by
  rcases mem_conjs hc with h | rfl
  · exact wf_of_isBool h
  · exact ht

theorem wf_mkOrLast {ds : List Term} {a b : Term} (ha : WF σ es a) : WF σ es (mkOrLast ds a b) := by
  unfold mkOrLast
  split
  · exact wf_bool _
  · exact ha
  · split
    · exact wf_bool _
    · simp [WF]

public theorem wf_mkOr1 {a b : Term} (ha : WF σ es a) (hb : WF σ es b) : WF σ es (mkOr1 a b) := by
  unfold mkOr1
  split
  · exact wf_bool _
  · exact wf_bool _
  · exact hb
  · exact ha
  · simp only
    split; · exact wf_bool _
    split; · exact ha
    split; · exact hb
    split
    · rename_i cs h
      exact wf_mkAnds fun c hc => wf_conj ha (mem_resolve h c hc)
    · split
      · unfold mkOrLast
        split
        · exact wf_bool _
        · exact ha
        · split
          · exact wf_bool _
          · simp [WF]
      · split
        · exact wf_mkOrLast hb
        · split
          · exact wf_mkOrLast hb
          · split
            · exact wf_mkOrLast ha
            · simp [WF]

theorem wf_filterIn {n : Nat} {t : Term} (ht : WF σ es t) (ys : List Term) (k : Bool) :
    ∀ c ∈ filterIn (conjs n t) ys k, WF σ es c := by
  intro c hc
  exact wf_conj ht (List.mem_filter.mp hc).1

public theorem wf_mkOr {a b : Term} (ha : WF σ es a) (hb : WF σ es b) : WF σ es (mkOr a b) := by
  unfold mkOr
  split
  · simp only
    split
    · exact wf_mkOr1 ha hb
    · split
      · exact wf_mkAnds (wf_filterIn ha _ _)
      · exact wf_mkAnd (wf_mkOr1 (wf_mkAnds (wf_filterIn ha _ _)) (wf_mkAnds (wf_filterIn hb _ _)))
          (wf_mkAnds (wf_filterIn ha _ _))
  · exact wf_mkOr1 ha hb

/-! ### The guard -/

public theorem eval_eqcell (a b : Term) :
    (Term.app .eqcell [a, b]).eval σ es = .prim (.bool (a.eval σ es == b.eval σ es)) := by
  simp [Term.eval, Term.evalList, evalOp, apply₂, Except.map, erase]

public theorem valBool_true_iff {v : Value} : valBool v = true ↔ v = .prim (.bool true) :=
  ⟨eq_of_valBool_true, fun h => by simp [h]⟩

public theorem eqBool?_sound {t u : Term} {b : Bool} (h : eqBool? t b = some u) :
    u.eval σ es = .prim (.bool (t.eval σ es == .prim (.bool b))) ∧ u.isBool = true := by
  cases b
  · simp only [eqBool?] at h
    split at h
    · rename_i v hv
      split at h
      · rename_i hb
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨c, hc⟩ := isBool_eval (σ := σ) (es := es) hb
        obtain ⟨ht, hval⟩ := negOf?_sound (σ := σ) (es := es) hv
        obtain ⟨d, hd⟩ := isBool_eval (σ := σ) (es := es) ht
        rw [hc, hd] at hval ⊢; simp at hval; subst hval
        exact ⟨by cases c <;> simp, hb⟩
      · simp at h
    · simp at h
  · simp only [eqBool?] at h
    split at h
    · rename_i hb
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨c, hc⟩ := isBool_eval (σ := σ) (es := es) hb
      rw [hc]; exact ⟨by cases c <;> simp, hb⟩
    · simp at h

public theorem eqBoolLit?_sound {a b u : Term} (h : eqBoolLit? a b = some u) :
    u.eval σ es = .prim (.bool (a.eval σ es == b.eval σ es)) ∧ u.isBool = true := by
  unfold eqBoolLit? at h
  split at h
  · rename_i c hc
    rw [asBool?_eval hc]; exact eqBool?_sound h
  · split at h
    · rename_i c hc
      rw [asBool?_eval hc]
      obtain ⟨h1, h2⟩ := eqBool?_sound (σ := σ) (es := es) h
      refine ⟨?_, h2⟩
      rw [h1]; congr 2
      exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)
    · simp at h

public theorem valBool_factTerm (f : Term × Bool) :
    valBool ((factTerm f).eval σ es) = true ↔ f.1.eval σ es = .prim (.bool f.2) := by
  obtain ⟨t, b⟩ := f
  cases b
  · try simp only [factTerm]
    split
    · rename_i u hu
      rw [(eqBool?_sound hu).1]; simp
    · simp [eval_eqcell]
  · simp [factTerm, valBool_true_iff]

public theorem valBool_guardOf (fs : List (Term × Bool)) (rest : Term) :
    valBool ((guardOf fs rest).eval σ es) =
      ((fs.map factTerm).all (fun t => valBool (t.eval σ es)) && valBool (rest.eval σ es)) := by
  simp [guardOf, valBool_mkAnds, List.all_append]

public theorem guard_holds (s : SState) :
    valBool (s.guard.eval σ es) = true ↔ Holds σ es s := by
  simp only [SState.guard, valBool_guardOf, Bool.and_eq_true, List.all_eq_true,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Holds, FactsHold,
    valBool_factTerm]

/-! ### Rewriting under facts -/

theorem eval_eqLit {facts : List (Term × Bool)} (hf : FactsHold σ es facts) {t a : Term}
    (h : facts.findSome? (eqLit? t) = some a) : a.eval σ es = t.eval σ es := by
  obtain ⟨f, hmem, hf'⟩ := List.exists_of_findSome?_eq_some h
  have hft := hf f hmem
  unfold eqLit? at hf'
  split at hf'
  next y v =>
    split at hf'
    next hy =>
      cases hf'
      rw [beq_eq hy] at hft
      simp only [eval_eqcell] at hft
      simp only [Value.prim.injEq, Prim.bool.injEq, beq_iff_eq] at hft
      simp [Term.eval, hft]
    next => simp at hf'
  next y v =>
    split at hf'
    next hy =>
      cases hf'
      rw [beq_eq hy] at hft
      simp only [eval_eqcell] at hft
      simp only [Value.prim.injEq, Prim.bool.injEq, beq_iff_eq] at hft
      simpa [Term.eval] using hft
    next => simp at hf'
  next => simp at hf'

public theorem eval_norm {facts : List (Term × Bool)} (hf : FactsHold σ es facts) (t : Term) :
    (norm facts t).eval σ es = t.eval σ es := by
  unfold norm
  split
  next => rfl
  next =>
    split
    next f b hfind =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hbeq := List.find?_some hfind
      simp only at hbeq
      have := hf _ hmem
      simp only [beq_eq hbeq] at this
      rw [eval_bool, this]
    next =>
      split
      next c =>
        split
        next f b hfind =>
          have hmem := List.mem_of_find?_eq_some hfind
          have hbeq := List.find?_some hfind
          simp only at hbeq
          have := hf _ hmem
          simp only [beq_eq hbeq] at this
          simp [Term.eval, this]
        next => rfl
      next =>
        split
        next a ha => exact eval_eqLit hf ha
        next => rfl

public theorem wf_lit (v : Value) : WF σ es (.lit v) := by simp [WF]


theorem wf_eqLit {facts : List (Term × Bool)} {t a : Term}
    (h : facts.findSome? (eqLit? t) = some a) : WF σ es a := by
  obtain ⟨f, _, hf'⟩ := List.exists_of_findSome?_eq_some h
  unfold eqLit? at hf'
  split at hf' <;> (try split at hf') <;> simp_all
  all_goals (cases hf'; exact wf_lit _)

public theorem wf_norm (facts : List (Term × Bool)) {t : Term} (h : WF σ es t) :
    WF σ es (norm facts t) := by
  unfold norm
  split
  next => exact h
  next =>
    split
    next => exact wf_bool _
    next =>
      split
      next c =>
        split
        next => exact wf_bool _
        next => exact h
      next =>
        split
        next a ha => exact wf_eqLit ha
        next => exact h

end Cedarz.Thm
