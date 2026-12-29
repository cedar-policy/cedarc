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
import CedarcProofs.Complete.Encoder.LeanOk
import CedarcProofs.ArtifactH

/-!
# Success of the Lean writer of the link types section

`Wire.encodeLinkTypes` fails only when a number it writes as a `u32` does not fit: the number
of entries, the byte length of a slot id or of a type name, or the number of distinct
signatures of an entry. We prove that it returns under the bounds `LinkTypesFit`
(`encodeLinkTypes_ok`), and derive the success of `linkTypesSection` (`linkTypesSection_ok`).
The number of distinct signatures is bounded by the number of signatures
(`dedupAdj_length_le`).
-/
open Cedar.Validation (Schema)
open Cedarx Cedarx.Packed
open Cedarc
namespace CedarcProofs

theorem dedupAdj_cons2 (a b : List UInt8) (r : List (List UInt8)) :
    (wire% dedupAdj) (a :: b :: r) =
      if a == b then (wire% dedupAdj) (b :: r) else a :: (wire% dedupAdj) (b :: r) := rfl

theorem dedupAdj_length_le : ∀ (l : List (List UInt8)), ((wire% dedupAdj) l).length ≤ l.length
  | [] => by decide
  | [_] => Nat.le_refl _
  | a :: b :: r => by
    rw [dedupAdj_cons2]
    have := dedupAdj_length_le (b :: r)
    split <;> simp only [List.length_cons] at * <;> omega

theorem except_bind_ok_dep {ε α β : Type} {x : Except ε α} {f : α → Except ε β}
    (Q : α → Prop) (R : β → Prop)
    (hx : ∃ a, x = .ok a ∧ Q a) (hf : ∀ a, Q a → ∃ y, f a = .ok y ∧ R y) :
    ∃ y, (x >>= f) = .ok y ∧ R y := by
  obtain ⟨a, rfl, ha⟩ := hx
  exact hf a ha

theorem forIn_except_ok {ε α β : Type} (f : α → β → Except ε (ForInStep β)) :
    ∀ (l : List α) (b : β), (∀ x ∈ l, ∀ b, ∃ c, f x b = .ok (.yield c)) →
      ∃ c, forIn l b f = .ok c ∧ True
  | [], b, _ => ⟨b, rfl, trivial⟩
  | x :: l, b, h => by
    obtain ⟨c, hc⟩ := h x (by simp) b
    rw [List.forIn_cons, hc]
    exact forIn_except_ok f l c (fun y hy => h y (by simp [hy]))

theorem forIn_bind_ok {ε α β γ : Type} {l : List α} {b : β} {f : α → β → Except ε (ForInStep β)}
    {g : β → Except ε γ} (hg : ∀ c, ∃ y, g c = .ok y)
    (hf : ∀ x ∈ l, ∀ b, ∃ c, f x b = .ok (.yield c)) :
    ∃ y, (forIn l b f >>= g) = .ok y := by
  obtain ⟨c, hc, -⟩ := forIn_except_ok f l b hf
  rw [hc]; exact hg c

theorem forIn_bind_okR {ε α β γ : Type} {l : List α} {b : β} {f : α → β → Except ε (ForInStep β)}
    {g : β → Except ε γ} {R : γ → Prop} (hg : ∀ c, ∃ y, g c = .ok y ∧ R y)
    (hf : ∀ x ∈ l, ∀ b, ∃ c, f x b = .ok (.yield c)) :
    ∃ y, (forIn l b f >>= g) = .ok y ∧ R y := by
  obtain ⟨c, hc, -⟩ := forIn_except_ok f l b hf
  rw [hc]; exact hg c

theorem yield_of_ok {ε β : Type} {x : Except ε (ForInStep β)}
    (h : ∃ y, x = .ok y ∧ ∃ c, y = .yield c) : ∃ c, x = .ok (.yield c) := by
  obtain ⟨_, rfl, c, rfl⟩ := h; exact ⟨c, rfl⟩

/-- The bounds under which the Lean writer of the link types section returns: the number of
    entries, each slot id, the number of signatures of each entry and each type name of a
    signature fit in a `u32`. -/
def LinkTypesFit (es : List (List String × List (List String))) : Prop :=
  es.length < 4294967296 ∧ ∀ e ∈ es,
    (∀ s ∈ e.1, s.toUTF8.size < 4294967296) ∧ e.2.length < 4294967296 ∧
    ∀ sig ∈ e.2, ∀ s ∈ sig, s.toUTF8.size < 4294967296

theorem str_ok (b : ByteArray) {s : String} (h : s.toUTF8.size < 4294967296) :
    ∃ y, (wire% str) b s = .ok y := by
  wire_delta str
  dsimp only
  rw [u32_fit _ h]
  exact ⟨_, rfl⟩

theorem foldlM_str_ok : ∀ (l : List String) (b : ByteArray),
    (∀ s ∈ l, s.toUTF8.size < 4294967296) → ∃ y, l.foldlM (wire% str) b = .ok y
  | [], b, _ => ⟨b, rfl⟩
  | s :: l, b, h => by
    obtain ⟨y, hy⟩ := str_ok b (h s (by simp))
    simp only [List.foldlM_cons, hy, bind, Except.bind]
    exact foldlM_str_ok l y (fun t ht => h t (by simp [ht]))

theorem mapM_sigs_ok : ∀ (sigs : List (List String)),
    (∀ sig ∈ sigs, ∀ s ∈ sig, s.toUTF8.size < 4294967296) →
    ∃ bs, sigs.mapM (fun tys => tys.foldlM (wire% str) ByteArray.empty) = .ok bs ∧
      bs.length = sigs.length
  | [], _ => ⟨[], rfl, rfl⟩
  | sig :: sigs, h => by
    obtain ⟨y, hy⟩ := foldlM_str_ok sig ByteArray.empty (h sig (by simp))
    obtain ⟨bs, hbs, hl⟩ := mapM_sigs_ok sigs (fun t ht => h t (by simp [ht]))
    refine ⟨y :: bs, ?_, by simp [hl]⟩
    simp only [List.mapM_cons, hy, hbs, bind, Except.bind, pure, Except.pure]

/-- **Success of the Lean writer of the link types section.** For every list of entries `es`
    that satisfies `LinkTypesFit es`, `Wire.encodeLinkTypes es` returns bytes. -/
theorem encodeLinkTypes_ok (es : List (List String × List (List String)))
    (hfit : LinkTypesFit es) : ∃ y, Wire.encodeLinkTypes es = .ok y := by
  obtain ⟨hn, he⟩ := hfit
  unfold Wire.encodeLinkTypes
  rw [u32_fit _ hn]
  apply forIn_bind_ok
  · intro c; exact ⟨c, rfl⟩
  intro e hmem b
  obtain ⟨slots, sigs⟩ := e
  obtain ⟨hsl, hlen, hsig⟩ := he _ hmem
  simp only at hsl hlen hsig
  dsimp only
  apply yield_of_ok
  apply forIn_bind_okR
  · intro c1
    apply except_bind_ok_dep (fun bs => bs.length = sigs.length)
    · exact mapM_sigs_ok sigs hsig
    intro bs hbs
    have hl := dedupAdj_length_le ((List.map (fun x => x.data.toList) bs).mergeSort Wire.bytesLe)
    simp only [List.length_mergeSort, List.length_map, hbs] at hl
    rw [u32_fit _ (by omega)]
    apply forIn_bind_okR
    · intro c; exact ⟨_, rfl, c, rfl⟩
    · intro x _ b; exact ⟨_, rfl⟩
  · intro s hs b
    obtain ⟨y, hy⟩ := str_ok b (hsl s hs)
    rw [hy]; exact ⟨y, rfl⟩

/-- Returns the largest size of the UTF-8 encoding of a string of `ss`, and 0 if `ss` is empty. -/
def strsMax (ss : List String) : Nat := ss.foldr (fun s n => max s.toUTF8.size n) 0

/-- Returns the largest of the numbers that the Lean writer of the link types section of `inp`
    against `schema` writes as a `u32`: the number of templates and, for each template, the
    number of its signatures, the size of each slot id and the size of each type name of each
    signature, written by `encName`. -/
def linkTypesFitMeas (inp : TInput) (schema : Schema) : Nat :=
  let es := linkTypesEntries inp.templates schema
  max es.length (es.foldr (fun e n => max (max (strsMax e.1)
    (max e.2.length (e.2.foldr (fun sig n => max (strsMax sig) n) 0))) n) 0)

theorem linkTypesFit_of_meas {inp : TInput} {schema : Schema}
    (h : linkTypesFitMeas inp schema ≤ 2^32 - 1) :
    LinkTypesFit (linkTypesEntries inp.templates schema) := by
  unfold linkTypesFitMeas at h
  dsimp only at h
  refine ⟨by omega, fun e he => ?_⟩
  have h1 := le_foldr_max_of_mem (fun e : List String × List (List String) => max (strsMax e.1)
    (max e.2.length (e.2.foldr (fun sig n => max (strsMax sig) n) 0))) he
  refine ⟨fun s hs => ?_, by omega, fun sig hsig s hs => ?_⟩
  · have := le_foldr_max_of_mem (fun s : String => s.toUTF8.size) hs
    unfold strsMax at h h1; omega
  · have h2 := le_foldr_max_of_mem (fun sig => strsMax sig) hsig
    have h3 := le_foldr_max_of_mem (fun s : String => s.toUTF8.size) hs
    unfold strsMax at h h1 h2; omega

/-- **Success of the Lean `linkTypesSection`.** For every input `inp` and schema `schema` such
    that the numbers the writer of the link types section writes as a `u32` are below `2^32`
    (`linkTypesFitMeas`), `linkTypesSection inp schema` returns a list of sections, each with
    the id `Wire.sectionLinkTypes`; the list is empty when `inp` has no templates. -/
theorem linkTypesSection_ok (inp : TInput) (schema : Schema)
    (hfit : linkTypesFitMeas inp schema ≤ 2^32 - 1) :
    ∃ lt, linkTypesSection inp schema = .ok lt ∧ ∀ x ∈ lt, x.1 = Wire.sectionLinkTypes := by
  unfold linkTypesSection
  split
  · exact ⟨[], rfl, by simp⟩
  · obtain ⟨y, hy⟩ := encodeLinkTypes_ok _ (linkTypesFit_of_meas hfit)
    unfold linkTypesEntries at hy
    rw [hy]
    exact ⟨_, rfl, by simp⟩

end CedarcProofs
