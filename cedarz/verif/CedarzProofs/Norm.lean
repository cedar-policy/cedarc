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

import CedarzProofs.Input

/-!
# Rewriting under the facts

`norm` on facts that decode to `lf` (oldest first, as the Rust vector) is the Lean `norm` on
`lf.reverse` (newest first). The search for a fact walks the vector from its end, which is the
Lean `find?` from the head; ids are compared where Lean compares terms, which the canonical
arena allows (`Canon.id_iff`).
-/

open Aeneas Aeneas.Std Result
open cedarz_kernel cedarx_kernel
open Cedar.Spec Cedar.Data
open Cedarz (Term)
open Cedarx Cedarx.Packed
open CedarxProofs

namespace CedarzProofs

variable {I : Type}

/-! ### Searching the facts -/

section Facts
variable {M : CedarxProofs.Mem} {nodes : List term.Node}

theorem FactsR.get {facts : List (Std.U32 × Bool)} {lf : List (Term × Bool)}
    (h : FactsR M nodes facts lf) {j : Nat} (hj : j < facts.length) :
    ∃ hj' : j < lf.length, TR M nodes facts[j].1.val lf[j].1 ∧ facts[j].2 = lf[j].2 := by
  have hl := h.length_eq
  refine ⟨by omega, ?_⟩
  have := List.Forall₂.get h hj (by omega)
  simpa using this

theorem take_reverse_succ {α : Type} (l : List α) {j : Nat} (hj : j < l.length) :
    (l.take (j + 1)).reverse = l[j] :: (l.take j).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]; simp

theorem find_fact_loop_ok (hC : Canon (TR M nodes)) (facts : alloc.vec.Vec (Std.U32 × Bool))
    {lf : List (Term × Bool)} (hF : FactsR M nodes facts.val lf) {x : Std.U32} {u : Term}
    (hx : TR M nodes x.val u) :
    ∀ (k : Nat) (i : Std.Usize) {r}, i.val = k → i.val ≤ facts.val.length →
      reduce.find_fact_loop facts x i = ok r →
      r = (((lf.take i.val).reverse.find? (·.1 == u)).map (·.2)) := by
  have hlen := hF.length_eq
  intro k
  induction k with
  | zero =>
    intro i r hk hi h
    rw [reduce.find_fact_loop] at h
    have : ¬ i > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h; rw [hk]; rfl
  | succ k ih =>
    intro i r hk hi h
    rw [reduce.find_fact_loop] at h
    have hpos : i > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    obtain ⟨j, hj, hjv⟩ := usize_pred i (by omega)
    have hjl : j.val < facts.val.length := by omega
    simp only [hpos, ↓reduceIte, hj, bind_ok, index_ok facts j hjl] at h
    obtain ⟨hj', hxj, hbj⟩ := hF.get hjl
    generalize hp : facts.val[j.val] = p at hxj hbj h
    obtain ⟨i2, b⟩ := p
    simp only [uncurry_apply_pair] at h
    rw [show i.val = j.val + 1 by omega, take_reverse_succ lf hj', List.find?_cons]
    have hiff := hC.id_iff hxj hx
    split at h
    · rename_i he
      simp only [ok.injEq] at h; subst h
      have : (lf[j.val].1 == u) = true := term_beq_iff.mpr (hiff.mp he)
      simp only [this]; simp only at hbj; simp [hbj]
    · rename_i hne
      have : (lf[j.val].1 == u) = false := term_beq_false.mpr (fun e => hne (hiff.mpr e))
      simp only [this]
      exact ih j (by omega) (by omega) h

theorem find_fact_ok (hC : Canon (TR M nodes)) {facts : alloc.vec.Vec (Std.U32 × Bool)}
    {lf : List (Term × Bool)} (hF : FactsR M nodes facts.val lf) {x : Std.U32} {u : Term}
    (hx : TR M nodes x.val u) {r} (h : reduce.find_fact facts x = ok r) :
    r = ((lf.reverse.find? (·.1 == u)).map (·.2)) := by
  unfold reduce.find_fact at h
  have := find_fact_loop_ok hC facts hF hx _ _ rfl (by simp [alloc.vec.Vec.len_val]) h
  rw [this, alloc.vec.Vec.len_val, show alloc.vec.Vec.length facts = lf.length from hF.length_eq,
    List.take_length]

/-- An optional id and an optional term: both absent, or the id decodes to the term. -/
def OptTR (M : CedarxProofs.Mem) (nodes : List term.Node) : Option Std.U32 → Option Term → Prop
  | some a, some ta => TR M nodes a.val ta
  | none, none => True
  | _, _ => False

theorem eq_lit_ok (hC : Canon (TR M nodes)) {t : term.Terms I} (ht : t.nodes.val = nodes)
    {x : Std.U32} {u : Term} (hx : TR M nodes x.val u) {f : Std.U32 × Bool} {tf : Term}
    (hf : TR M nodes f.1.val tf) {r} (h : reduce.eq_lit t x f = ok r) :
    OptTR M nodes r (Cedarz.eqLit? u (tf, f.2)) := by
  subst ht
  obtain ⟨i, b⟩ := f
  unfold reduce.eq_lit at h
  simp only [uncurry_apply_pair] at h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
    simp [Cedarz.eqLit?, OptTR]
  simp only [↓reduceIte] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have hea := eq_args_spec hf ho
  cases o with
  | none =>
    simp only [ok.injEq] at h; subst h
    simp only at hea
    unfold Cedarz.eqLit?
    split <;> (try trivial)
    all_goals (rename_i he; simp only [Prod.mk.injEq] at he; exact (hea _ _ he.1).elim)
  | some p =>
    obtain ⟨y, z⟩ := p
    simp only [uncurry_apply_pair] at hea h
    obtain ⟨ty, tz, rfl, hy, hz⟩ := hea
    rw [is_lit_eq hz, bind_ok] at h
    cases hzl : tz.isLit
    · simp only [hzl, Bool.false_eq_true, ↓reduceIte] at h
      rw [is_lit_eq hy, bind_ok] at h
      cases hyl : ty.isLit
      · simp only [hyl, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
        unfold Cedarz.eqLit?
        split
        · rename_i y' a he; cases he; simp [Term.isLit] at hzl
        · rename_i a y' he; cases he; simp [Term.isLit] at hyl
        · trivial
      · simp only [hyl, ↓reduceIte] at h
        obtain ⟨a, rfl⟩ : ∃ a, ty = .lit a := by
          cases ty <;> simp [Term.isLit] at hyl; exact ⟨_, rfl⟩
        have e1 : Cedarz.eqLit? u (.app .eqcell [.lit a, tz], true) =
            if tz == u then some (.lit a) else none := by
          cases tz <;> first | rfl | simp [Term.isLit] at hzl
        rw [e1]
        have hiff := hC.id_iff hz hx
        split at h
        · rename_i he
          simp only [ok.injEq] at h; subst h
          simp only [term_beq_iff.mpr (hiff.mp he), ↓reduceIte, OptTR]; exact hy
        · rename_i hne
          simp only [ok.injEq] at h; subst h
          simp only [term_beq_false.mpr (fun e => hne (hiff.mpr e)), Bool.false_eq_true,
            ↓reduceIte, OptTR]
    · simp only [hzl, ↓reduceIte] at h
      obtain ⟨a, rfl⟩ : ∃ a, tz = .lit a := by
        cases tz <;> simp [Term.isLit] at hzl; exact ⟨_, rfl⟩
      have e1 : Cedarz.eqLit? u (.app .eqcell [ty, .lit a], true) =
          if ty == u then some (.lit a) else none := rfl
      rw [e1]
      have hiff := hC.id_iff hy hx
      split at h
      · rename_i he
        simp only [ok.injEq] at h; subst h
        simp only [term_beq_iff.mpr (hiff.mp he), ↓reduceIte, OptTR]; exact hz
      · rename_i hne
        simp only [ok.injEq] at h; subst h
        simp only [term_beq_false.mpr (fun e => hne (hiff.mpr e)), Bool.false_eq_true,
          ↓reduceIte, OptTR]

theorem find_eq_lit_loop_ok (hC : Canon (TR M nodes)) {t : term.Terms I} (ht : t.nodes.val = nodes)
    (facts : alloc.vec.Vec (Std.U32 × Bool))
    {lf : List (Term × Bool)} (hF : FactsR M nodes facts.val lf) {x : Std.U32} {u : Term}
    (hx : TR M nodes x.val u) :
    ∀ (k : Nat) (i : Std.Usize) {r}, i.val = k → i.val ≤ facts.val.length →
      reduce.find_eq_lit_loop t facts x i = ok r →
      OptTR M nodes r ((lf.take i.val).reverse.findSome? (Cedarz.eqLit? u)) := by
  have hlen := hF.length_eq
  intro k
  induction k with
  | zero =>
    intro i r hk hi h
    rw [reduce.find_eq_lit_loop] at h
    have : ¬ i > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h; rw [hk]; trivial
  | succ k ih =>
    intro i r hk hi h
    rw [reduce.find_eq_lit_loop] at h
    have hpos : i > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    obtain ⟨j, hj, hjv⟩ := usize_pred i (by omega)
    have hjl : j.val < facts.val.length := by omega
    simp only [hpos, ↓reduceIte, hj, bind_ok, index_ok facts j hjl] at h
    obtain ⟨hj', hxj, hbj⟩ := hF.get hjl
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    have he := eq_lit_ok hC ht hx hxj ho
    rw [hbj] at he
    rw [show i.val = j.val + 1 by omega, take_reverse_succ lf hj', List.findSome?_cons]
    have hlj : lf[j.val] = (lf[j.val].1, lf[j.val].2) := rfl
    rw [hlj]
    cases o with
    | none =>
      simp only at h
      cases hq : Cedarz.eqLit? u (lf[j.val].1, lf[j.val].2) with
      | none => exact ih j (by omega) (by omega) h
      | some _ => rw [hq] at he; exact he.elim
    | some a =>
      simp only [ok.injEq] at h; subst h
      cases hq : Cedarz.eqLit? u (lf[j.val].1, lf[j.val].2) with
      | none => rw [hq] at he; exact he.elim
      | some ta => rw [hq] at he; exact he

theorem find_eq_lit_ok (hC : Canon (TR M nodes)) {t : term.Terms I} (ht : t.nodes.val = nodes)
    {facts : alloc.vec.Vec (Std.U32 × Bool)}
    {lf : List (Term × Bool)} (hF : FactsR M nodes facts.val lf) {x : Std.U32} {u : Term}
    (hx : TR M nodes x.val u) {r} (h : reduce.find_eq_lit t facts x = ok r) :
    OptTR M nodes r (lf.reverse.findSome? (Cedarz.eqLit? u)) := by
  unfold reduce.find_eq_lit at h
  have := find_eq_lit_loop_ok hC ht facts hF hx _ _ rfl (by simp [alloc.vec.Vec.len_val]) h
  rwa [alloc.vec.Vec.len_val, show alloc.vec.Vec.length facts = lf.length from hF.length_eq,
    List.take_length] at this

/-- `norm` is the Lean `norm`, on the facts newest first. -/
theorem norm_ok (hC : Canon (TR M nodes)) {t : term.Terms I} (ht : t.nodes.val = nodes)
    (htt : TR M nodes 0 (Term.bool true)) (hff : TR M nodes 1 (Term.bool false))
    {facts : alloc.vec.Vec (Std.U32 × Bool)}
    {lf : List (Term × Bool)} (hF : FactsR M nodes facts.val lf) {x : Std.U32} {u : Term}
    (hx : TR M nodes x.val u) {r} (h : reduce.norm t facts x = ok r) :
    TR M nodes r.val (Cedarz.norm lf.reverse u) := by
  have hb : ∀ b, TR M nodes (if b then term.TRUE else term.FALSE).val (Term.bool b) := by
    intro b; cases b
    · simpa [term.FALSE] using hff
    · simpa [term.TRUE] using htt
  have hx' : TR M t.nodes.val x.val u := ht ▸ hx
  unfold reduce.norm at h
  rw [is_lit_eq hx', bind_ok] at h
  unfold Cedarz.norm
  split at h
  · rename_i hl
    simp only [ok.injEq] at h; subst h
    simp only [hl, ↓reduceIte]; exact hx
  rename_i hl
  simp only [Bool.not_eq_true] at hl
  simp only [hl, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have hfo := find_fact_ok hC hF hx ho
  cases o with
  | some b1 =>
    simp only [tbool_ok, ok.injEq] at h; subst h
    obtain ⟨⟨tm, b⟩, hf, hb1⟩ := Option.map_eq_some_iff.mp hfo.symm
    simp only at hb1; subst hb1
    rw [hf]; exact hb b
  | none =>
    simp only at h
    have hfn : lf.reverse.find? (·.1 == u) = none := by
      cases hq : lf.reverse.find? (·.1 == u) with
      | none => rfl
      | some _ => rw [hq] at hfo; simp at hfo
    rw [hfn]; simp only
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok.mp h
    have hna := not_arg_spec hx' ho1
    cases o1 with
    | some c =>
      simp only at hna h
      obtain ⟨tc, rfl, hc⟩ := hna
      obtain ⟨o2, ho2, h⟩ := bind_eq_ok.mp h
      have hfo2 := find_fact_ok hC hF (ht ▸ hc) ho2
      simp only
      cases o2 with
      | some b1 =>
        simp only [tbool_ok, ok.injEq] at h; subst h
        obtain ⟨⟨tm, b⟩, hf, hb1⟩ := Option.map_eq_some_iff.mp hfo2.symm
        simp only at hb1; subst hb1
        rw [hf]; simp only
        have := hb (decide ¬b = true)
        cases b <;> simpa using this
      | none =>
        simp only [ok.injEq] at h; subst h
        have : lf.reverse.find? (·.1 == tc) = none := by
          cases hq : lf.reverse.find? (·.1 == tc) with
          | none => rfl
          | some _ => rw [hq] at hfo2; simp at hfo2
        rw [this]; exact hx
    | none =>
      simp only at hna h
      obtain ⟨o2, ho2, h⟩ := bind_eq_ok.mp h
      have hfe := find_eq_lit_ok hC ht hF hx ho2
      have hnn : ∀ c, u ≠ .not c := hna
      split
      · rename_i c; exact absurd rfl (hnn c)
      · cases o2 with
        | some a =>
          simp only [ok.injEq] at h; subst h
          cases hq : lf.reverse.findSome? (Cedarz.eqLit? u) with
          | none => rw [hq] at hfe; exact hfe.elim
          | some ta => rw [hq] at hfe; exact hfe
        | none =>
          simp only [ok.injEq] at h; subst h
          cases hq : lf.reverse.findSome? (Cedarz.eqLit? u) with
          | none => exact hx
          | some ta => rw [hq] at hfe; exact hfe.elim

end Facts

end CedarzProofs
