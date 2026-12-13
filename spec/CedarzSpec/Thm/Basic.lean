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
  CedarzSpec.Thm.Basic — lemmas on terms: `==` on terms is equality
  (`Term.eq_of_beq`), and the booleans of terms. The reducer's lemmas are in
  `Thm/Reduce.lean`.
-/
module

public import CedarzSpec.Thm.Defs
import all CedarzSpec.Thm.Defs
import all CedarzSpec.Exec.VM
import all CedarzSpec.Exec.Term
import all CedarxSpec.Semantics.InstrSem
import all Cedar.Spec.ExtFun

namespace Cedarz.Thm

open Cedar.Spec Cedar.Data
open Cedarx Cedarx.Packed Cedarx.InstrSem Cedarx.ProgSem
open Cedarz

variable {σ : Nat → Value} {es : Entities}

/-- `Map.find?` as a search of the list. -/
public theorem map_find_eq {α β : Type} [BEq α] (m : Map α β) (k : α) :
    m.find? k = (m.toList.find? (·.1 == k)).map (·.2) := by
  simp only [Map.find?]; cases m.toList.find? (·.1 == k) <;> rfl

/-! ### `==` on terms -/

mutual
public theorem Term.eq_of_beq : ∀ {a b : Term}, Term.beq a b = true → a = b
  | .lit v, b, h => by cases b <;> simp_all [Term.beq]
  | .hole n, b, h => by cases b <;> simp_all [Term.beq]
  | .uidh n t, b, h => by cases b <;> simp_all [Term.beq]
  | .orec n fs, b, h => by
    cases b <;> simp only [Term.beq, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1, Term.eq_of_beqFields h2]
  | .record fs, b, h => by
    cases b <;> simp only [Term.beq, reduceCtorEq] at h
    rw [Term.eq_of_beqFields h]
  | .set ts, b, h => by
    cases b <;> simp only [Term.beq, reduceCtorEq] at h
    rw [Term.eq_of_beqList h]
  | .app o ts, b, h => by
    cases b <;> simp only [Term.beq, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1, Term.eq_of_beqList h2]
  | .fails o ts e, b, h => by
    cases b <;> simp only [Term.beq, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1, Term.eq_of_beqList h2, h3]
  | .ite a b c, d, h => by
    cases d <;> simp only [Term.beq, Bool.and_eq_true, reduceCtorEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [Term.eq_of_beq h1, Term.eq_of_beq h2, Term.eq_of_beq h3]
  | .not a, b, h => by
    cases b <;> simp only [Term.beq, reduceCtorEq] at h
    rw [Term.eq_of_beq h]
  | .and a b, c, h => by
    cases c <;> simp only [Term.beq, Bool.and_eq_true, reduceCtorEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [Term.eq_of_beq h1, Term.eq_of_beq h2]
  | .or a b, c, h => by
    cases c <;> simp only [Term.beq, Bool.and_eq_true, reduceCtorEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [Term.eq_of_beq h1, Term.eq_of_beq h2]

public theorem Term.eq_of_beqList : ∀ {a b : List Term}, Term.beqList a b = true → a = b
  | [], b, h => by cases b <;> simp_all [Term.beqList]
  | t :: ts, b, h => by
    cases b with
    | nil => simp [Term.beqList] at h
    | cons u us =>
      simp only [Term.beqList, Bool.and_eq_true] at h
      rw [Term.eq_of_beq h.1, Term.eq_of_beqList h.2]

public theorem Term.eq_of_beqFields : ∀ {a b : List (String × Term)},
    Term.beqFields a b = true → a = b
  | [], b, h => by cases b <;> simp_all [Term.beqFields]
  | (k, t) :: ts, b, h => by
    cases b with
    | nil => simp [Term.beqFields] at h
    | cons f us =>
      obtain ⟨l, u⟩ := f
      simp only [Term.beqFields, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rw [h1, Term.eq_of_beq h2, Term.eq_of_beqFields h3]
end

public theorem beq_eq {a b : Term} (h : (a == b) = true) : a = b := Term.eq_of_beq h

mutual
public theorem Term.beq_refl : ∀ (a : Term), Term.beq a a = true
  | .lit _ | .hole _ | .uidh _ _ => by simp [Term.beq]
  | .orec _ fs => by simp [Term.beq, Term.beqFields_refl fs]
  | .record fs => by simp [Term.beq, Term.beqFields_refl fs]
  | .set ts => by simp [Term.beq, Term.beqList_refl ts]
  | .app _ ts => by simp [Term.beq, Term.beqList_refl ts]
  | .fails _ ts _ => by simp [Term.beq, Term.beqList_refl ts]
  | .ite a b c => by simp [Term.beq, Term.beq_refl a, Term.beq_refl b, Term.beq_refl c]
  | .not a => by simp [Term.beq, Term.beq_refl a]
  | .and a b => by simp [Term.beq, Term.beq_refl a, Term.beq_refl b]
  | .or a b => by simp [Term.beq, Term.beq_refl a, Term.beq_refl b]

public theorem Term.beqList_refl : ∀ (a : List Term), Term.beqList a a = true
  | [] => by simp [Term.beqList]
  | t :: ts => by simp [Term.beqList, Term.beq_refl t, Term.beqList_refl ts]

public theorem Term.beqFields_refl : ∀ (a : List (String × Term)), Term.beqFields a a = true
  | [] => by simp [Term.beqFields]
  | (_, t) :: ts => by simp [Term.beqFields, Term.beq_refl t, Term.beqFields_refl ts]
end

public instance : LawfulBEq Term where
  eq_of_beq := Term.eq_of_beq
  rfl := Term.beq_refl _

/-! ### Booleans -/

@[simp] public theorem valBool_bool (b : Bool) : valBool (.prim (.bool b)) = b := by
  simp [valBool]

public theorem eq_of_valBool_true {v : Value} (h : valBool v = true) : v = .prim (.bool true) := by
  unfold valBool at h; split at h <;> simp_all

@[simp] public theorem eval_bool (b : Bool) : (Term.bool b).eval σ es = .prim (.bool b) := by
  simp [Term.bool, Term.eval]

public theorem asBool?_eval {t : Term} {b : Bool} (h : t.asBool? = some b) :
    t.eval σ es = .prim (.bool b) := by
  unfold Term.asBool? at h; split at h <;> simp_all [Term.eval]

end Cedarz.Thm
