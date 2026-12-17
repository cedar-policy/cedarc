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
  CedarxSpec.Thm.VM.NameEnc — `encName` (Exec/Arena.lean) is
  injective, so comparing encoded entity-type strings in the arena and the store
  is the same as comparing the `EntityType`s.

  On characters, the encoding is `escChars c₁ ++ ":/" ++ … ++ escChars id`, where
  `escChars` doubles every `:`. Inside an escaped component a `:` is always
  followed by another `:`, so the first `:/` marks the end of the first
  component.

  `decName` (Exec/Arena.lean) inverts `encName` (`decName_encName`).
-/
module

public import CedarxSpec.Exec.Arena
import all CedarxSpec.Exec.Arena

namespace Cedarx.Packed

open Cedar.Spec

/-- `encComps` on characters. -/
public def encL : List (List Char) → List Char → List Char
  | [], i => escChars i
  | p :: ps, i => escChars p ++ ':' :: '/' :: encL ps i

public theorem escChars_of_not_mem : ∀ {l : List Char}, ':' ∉ l → escChars l = l
  | [], _ => rfl
  | c :: cs, h => by
    have hc : c ≠ ':' := fun e => h (e ▸ List.mem_cons_self)
    have hcs : ':' ∉ cs := fun m => h (List.mem_cons_of_mem _ m)
    simp [escChars, hc, escChars_of_not_mem hcs]

public theorem escComp_toList (s : String) : (escComp s).toList = escChars s.toList := by
  unfold escComp
  split
  · simp [String.toList_ofList]
  · next h =>
    have : ':' ∉ s.toList := by simpa using h
    rw [escChars_of_not_mem this]

public theorem encComps_toList : ∀ (ps : List String) (i : String),
    (encComps ps i).toList = encL (ps.map String.toList) i.toList
  | [], i => by simp [encComps, encL, escComp_toList]
  | p :: ps, i => by
    simp [encComps, encL, String.toList_append, escComp_toList, encComps_toList ps i]

/-- An escaped component followed by `:/` is never a bare escaped component. -/
theorem escChars_sep_ne : ∀ (a b : List Char) (x : List Char),
    escChars a ++ ':' :: '/' :: x ≠ escChars b
  | [], [], _ => by simp [escChars]
  | [], d :: bs, x => by
    by_cases hd : d = ':' <;> simp [escChars, hd]
    grind
  | c :: as, [], x => by
    by_cases hc : c = ':' <;> simp [escChars, hc]
  | c :: as, d :: bs, x => by
    have ih := escChars_sep_ne as bs x
    by_cases hc : c = ':' <;> by_cases hd : d = ':' <;> simp [escChars, hc, hd] <;> grind

/-- The first `:/` after an escaped component splits uniquely. -/
theorem escChars_sep_inj : ∀ (a b x y : List Char),
    escChars a ++ ':' :: '/' :: x = escChars b ++ ':' :: '/' :: y → a = b ∧ x = y
  | [], [], x, y, h => by simpa [escChars] using h
  | [], d :: bs, x, y, h => by
    by_cases hd : d = ':' <;> simp [escChars, hd] at h
    grind
  | c :: as, [], x, y, h => by
    by_cases hc : c = ':' <;> simp [escChars, hc] at h
  | c :: as, d :: bs, x, y, h => by
    have ih := escChars_sep_inj as bs x y
    by_cases hc : c = ':' <;> by_cases hd : d = ':' <;> simp [escChars, hc, hd] at h <;> grind

theorem escChars_inj : ∀ (a b : List Char), escChars a = escChars b → a = b
  | [], [], _ => rfl
  | [], d :: bs, h => by by_cases hd : d = ':' <;> simp [escChars, hd] at h
  | c :: as, [], h => by by_cases hc : c = ':' <;> simp [escChars, hc] at h
  | c :: as, d :: bs, h => by
    have ih := escChars_inj as bs
    by_cases hc : c = ':' <;> by_cases hd : d = ':' <;> simp [escChars, hc, hd] at h <;> grind

theorem encL_inj : ∀ (ps qs : List (List Char)) (i j : List Char),
    encL ps i = encL qs j → ps = qs ∧ i = j
  | [], [], i, j, h => ⟨rfl, escChars_inj i j h⟩
  | [], q :: qs, i, j, h => absurd h.symm (escChars_sep_ne q i _)
  | p :: ps, [], i, j, h => absurd h (escChars_sep_ne p j _)
  | p :: ps, q :: qs, i, j, h => by
    obtain ⟨hpq, hrest⟩ := escChars_sep_inj p q _ _ h
    obtain ⟨h1, h2⟩ := encL_inj ps qs i j hrest
    exact ⟨by rw [hpq, h1], h2⟩

/-- `encName` is injective. -/
public theorem encName_inj {n m : Name} (h : encName n = encName m) : n = m := by
  have hl := congrArg String.toList h
  simp only [encName, encComps_toList] at hl
  obtain ⟨hp, hi⟩ := encL_inj _ _ _ _ hl
  have hp' : n.path = m.path := (List.map_inj_right (fun _ _ e => String.toList_injective e)).mp hp
  have hi' : n.id = m.id := String.toList_injective hi
  cases n; cases m; simp_all

public theorem encName_eq_iff {n m : Name} : encName n = encName m ↔ n = m :=
  ⟨encName_inj, fun h => h ▸ rfl⟩

/-! ### `decName` inverts `encName` -/

theorem go_escChars (tail : List Char) (acc : List String) :
    ∀ (cs cur : List Char), decName.go (escChars cs ++ tail) cur acc = decName.go tail (cs.reverse ++ cur) acc
  | [], cur => by simp [escChars]
  | c :: cs, cur => by
    by_cases hc : c = ':'
    · subst hc
      simp only [escChars, ite_true, List.cons_append]
      rw [decName.go, go_escChars tail acc cs]
      simp
    · simp only [escChars, hc, ite_false, List.cons_append]
      have : decName.go (c :: (escChars cs ++ tail)) cur acc =
          decName.go (escChars cs ++ tail) (c :: cur) acc := by
        rw [decName.go.eq_def]; split <;> simp_all
      rw [this, go_escChars tail acc cs]
      simp

theorem go_encL (i : List Char) :
    ∀ (ps : List (List Char)) (acc : List String),
      decName.go (encL ps i) [] acc =
        some { id := String.ofList i, path := acc.reverse ++ ps.map String.ofList }
  | [], acc => by
    simp only [encL]
    rw [← List.append_nil (escChars i), go_escChars]
    simp [decName.go]
  | p :: ps, acc => by
    simp only [encL]
    rw [go_escChars]
    rw [decName.go, go_encL i ps]
    simp

public theorem decName_encName (n : Name) : decName (encName n) = some n := by
  simp only [decName, encName, encComps_toList, go_encL]
  simp [String.ofList_toList]

end Cedarx.Packed
