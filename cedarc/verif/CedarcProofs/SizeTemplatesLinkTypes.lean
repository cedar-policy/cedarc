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
import CedarcProofs.SizeTemplatesBasic
import CedarcProofs.CompleteTemplatesLinkTypes
import CedarcProofs.CompleteEncoderLinkTypes
import CedarcProofs.CompleteEncoderLeanSize

/-!
# Sizes of the link types section

We bound the two measures of the link types section by sizes of the input. Let `T` be the number
of templates, `C = (slotCandidates s).length` and `A = schemaAtomMax s`.

* Every signature of `linkTypes t s` has at most as many types as `t` has slots, and each type is
  the type of a uid of `typeCandidates s`, so its atom is at most `A` (`linkTypes_sig_le`). There
  are at most `max 1 (C * C)` signatures (`linkTypes_length_le_C`).
* The bytes of `Wire.encodeLinkTypes es` are at most `4 + Σ ltW e` over the entries
  (`encodeLinkTypes_size_le`), where `ltW e` counts the slot ids, the count of signatures and the
  types of every signature, with their 4-byte lengths.
* `linkTypesMeas inp s ≤ linkTypesBound inp s` (`linkTypesMeas_le`) and
  `linkTypesFitMeas inp s ≤ linkTypesFitBound inp s` (`linkTypesFitMeas_le`), two explicit
  functions of `T`, `C`, `A`, `schemaSize s`, the `templateSize` of each template and the sizes of
  the slot ids of each template.
-/

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarx Cedarx.Packed Cedarc

namespace CedarcProofs

namespace SzT

theorem option_mapM_ok {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys →
      ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; simp
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some ys' =>
        simp only [hx, hxs, bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        obtain ⟨e1, e2⟩ := option_mapM_ok f xs ys' hxs
        refine ⟨by simp [e1], fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨x, by simp, hx⟩
        · obtain ⟨w, hw, hw'⟩ := e2 z hz
          exact ⟨w, List.mem_cons_of_mem _ hw, hw'⟩

/-- Every uid bound in a slot environment of `candidateEnvs t cs` is a uid of `cs`. -/
theorem candidateEnvs_find {t : Template} {cs : List EntityUID} {σ : SlotEnv}
    (hσ : σ ∈ candidateEnvs t cs) {k : SlotID} {u : EntityUID} (h : σ.find? k = some u) :
    u ∈ cs := by
  unfold candidateEnvs at hσ
  split at hσ
  split at hσ
  · simp only [List.mem_singleton] at hσ; subst hσ
    have := Map.find?_mem_toList h
    simp [Map.empty, Map.toList] at this
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hσ
    have := Map.mem_make_mem_list (Map.find?_mem_toList h)
    simp only [List.mem_singleton, Prod.mk.injEq] at this
    rw [this.2]; exact hv
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hσ
    have := Map.mem_make_mem_list (Map.find?_mem_toList h)
    simp only [List.mem_singleton, Prod.mk.injEq] at this
    rw [this.2]; exact hv
  · obtain ⟨v, hv, hσ⟩ := List.mem_flatMap.1 hσ
    obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hσ
    have := Map.mem_make_mem_list (Map.find?_mem_toList h)
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hv
    · exact hv'

theorem slotIds_length_le (t : Template) : (slotIds t).length ≤ 2 := by
  unfold slotIds
  split
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

end SzT

open SzT

/-- For every template `t` and schema `s`, `linkTypes t s` has at most
    `(candidateEnvs t (typeCandidates s)).length` signatures. -/
theorem linkTypes_length_le (t : Template) (s : Schema) :
    (linkTypes t s).length ≤ (candidateEnvs t (typeCandidates s)).length := by
  unfold linkTypes linkTypesWith
  exact List.length_filterMap_le _ _

/-- For every template `t` and schema `s`, `linkTypes t s` has at most
    `max 1 (C * C)` signatures, where `C = (slotCandidates s).length`. -/
theorem linkTypes_length_le_C (t : Template) (s : Schema) :
    (linkTypes t s).length ≤ max 1 ((slotCandidates s).length * (slotCandidates s).length) := by
  have h1 := linkTypes_length_le t s
  have h2 := candidateEnvs_length_le t (typeCandidates s)
  have h3 := typeCandidates_length_le s
  have h4 := Nat.mul_le_mul h3 h3
  omega

/-- For every template `t`, schema `s` and signature `l` of `linkTypes t s`, `l` has at most as
    many entity types as `t` has slots, and every entity type `e` of `l` has
    `tyAtom e ≤ schemaAtomMax s`. -/
theorem linkTypes_sig_le {t : Template} {s : Schema} {l : List EntityType}
    (hl : l ∈ linkTypes t s) :
    l.length ≤ (slotIds t).length ∧ ∀ e ∈ l, tyAtom e ≤ schemaAtomMax s := by
  unfold linkTypes linkTypesWith at hl
  obtain ⟨σ, hσ, hsome⟩ := List.mem_filterMap.1 hl
  split at hsome
  · obtain ⟨e1, e2⟩ := option_mapM_ok _ _ _ hsome
    refine ⟨by omega, fun e he => ?_⟩
    obtain ⟨k, -, hk⟩ := e2 e he
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact (typeCandidate_atoms_le (candidateEnvs_find hσ hu)).1
  · cases hsome

/-! ### Size of the bytes of `encodeLinkTypes` -/

/-- Returns the wire measure of an entry of the link types section: the slot ids with their
    4-byte lengths, 4 bytes for the count of signatures, and the type names of every signature
    with their 4-byte lengths. -/
def ltW (e : List String × List (List String)) : Nat :=
  (e.1.map wStr).sum + 4 + (e.2.map fun sig => (sig.map wStr).sum).sum

namespace SzT

theorem dedupAdj_sum_le : ∀ (l : List (List UInt8)),
    (((wire% dedupAdj) l).map List.length).sum ≤ (l.map List.length).sum
  | [] => by decide
  | [_] => Nat.le_refl _
  | a :: b :: r => by
    rw [dedupAdj_cons2]
    have := dedupAdj_sum_le (b :: r)
    split <;> simp only [List.map_cons, List.sum_cons] at * <;> omega

theorem mapM_sum_le {α β : Type} {F : α → Except String β} (g : β → Nat) (h : α → Nat)
    (hF : ∀ x y, F x = .ok y → g y ≤ h x) :
    ∀ (l : List α) (ys : List β), l.mapM F = .ok ys → (ys.map g).sum ≤ (l.map h).sum
  | [], ys, hl => by
    have h' : (Except.ok [] : Except String (List β)) = .ok ys := hl
    cases h'; simp
  | x :: l, ys, hl => by
    rw [List.mapM_cons] at hl
    cases hx : F x with
    | error e => rw [hx] at hl; cases hl
    | ok y =>
      cases hls : l.mapM F with
      | error e => rw [hx, hls] at hl; cases hl
      | ok ys' =>
        rw [hx, hls] at hl
        have h' : (Except.ok (y :: ys') : Except String (List β)) = .ok ys := hl
        cases h'
        have := mapM_sum_le g h hF l ys' hls
        have := hF x y hx
        simp only [List.map_cons, List.sum_cons]; omega

theorem foldl_pushBytes_size : ∀ (l : List (List UInt8)) (b : ByteArray),
    (l.foldl (fun b x => pushBytes b ⟨x.toArray⟩) b).size = b.size + (l.map List.length).sum
  | [], b => by simp
  | x :: l, b => by
    rw [List.foldl_cons, foldl_pushBytes_size l, size_pushBytes]
    have : (⟨x.toArray⟩ : ByteArray).size = x.length := by
      rw [size_eq_length]
    simp only [List.map_cons, List.sum_cons, this]; omega

theorem ltStep_sizeLe : SizeLe ltStep ltW := by
  intro b e y h
  obtain ⟨slots, sigs⟩ := e
  simp only [ltStep] at h
  obtain ⟨b1, hb1, h⟩ := ebind_ok h
  obtain ⟨bs, hbs, h⟩ := ebind_ok h
  obtain ⟨b2, hb2, h⟩ := ebind_ok h
  simp only [Except.ok.injEq] at h; subst h
  have e1 := foldE_size str_sizeLe hb1
  have e2 := u32_size_eq hb2
  have e3 := mapM_sum_le (fun x : ByteArray => x.size) (fun sig : List String => (sig.map wStr).sum)
    (fun sig x hx => by
      rw [foldlM_foldE] at hx
      have := foldE_size str_sizeLe hx
      simpa using this) sigs bs hbs
  have e4 := dedupAdj_sum_le ((bs.map (·.data.toList)).mergeSort Wire.bytesLe)
  have e5 : (((bs.map (·.data.toList)).mergeSort Wire.bytesLe).map List.length).sum =
      (bs.map fun x : ByteArray => x.size).sum := by
    rw [((List.mergeSort_perm _ Wire.bytesLe).map List.length).sum_eq, List.map_map]
    congr 1
  rw [foldl_pushBytes_size]
  simp only [ltW]
  omega

end SzT

/-- For every list of entries `es`, if `Wire.encodeLinkTypes es` returns the bytes `y`, then
    `y.size ≤ 4 + Σ ltW e` over the entries `e` of `es`. -/
theorem encodeLinkTypes_size_le {es : List (List String × List (List String))} {y : ByteArray}
    (h : Wire.encodeLinkTypes es = .ok y) : y.size ≤ 4 + (es.map ltW).sum := by
  rw [encodeLinkTypes_eq] at h
  obtain ⟨b, hb, h⟩ := ebind_ok h
  have e1 := u32_size_eq hb
  have e2 := foldE_size ltStep_sizeLe h
  simp only [ByteArray.size_empty] at e1
  omega

/-! ### The two measures of the link types section -/

/-- Returns the bytes of the slot ids of the template `t`, each with its 4-byte length. -/
def slotIdsW (t : Template) : Nat := ((slotIds t).map wStr).sum

/-- Returns the bound of the bytes of the link types section of the templates `ts` over the
    schema `s`: 4 bytes for the number of entries, and for each template its slot ids
    (`slotIdsW`), 4 bytes for its count of signatures, and at most `max 1 (C * C)` signatures of
    at most two types of at most `schemaAtomMax s + 4` bytes each, where
    `C = (slotCandidates s).length`. -/
def linkTypesBytesBound (ts : List (TemplateID × Template)) (s : Schema) : Nat :=
  4 + (ts.map fun p => slotIdsW p.2 + 4 +
    max 1 ((slotCandidates s).length * (slotCandidates s).length) * (2 * (schemaAtomMax s + 4))).sum

theorem ltW_le (t : Template) (s : Schema) :
    ltW (slotIds t, (linkTypes t s).map (·.map encName)) ≤ slotIdsW t + 4 +
      max 1 ((slotCandidates s).length * (slotCandidates s).length) * (2 * (schemaAtomMax s + 4)) := by
  simp only [ltW, slotIdsW, List.map_map]
  have hsig : ∀ l ∈ linkTypes t s,
      ((fun sig : List String => (sig.map wStr).sum) ∘ fun l : List EntityType => l.map encName) l ≤
        2 * (schemaAtomMax s + 4) := by
    intro l hl
    obtain ⟨e1, e2⟩ := linkTypes_sig_le hl
    have e0 := slotIds_length_le t
    simp only [Function.comp_apply, List.map_map]
    have := sum_le_length_mul (wStr ∘ encName) (schemaAtomMax s + 4) l (fun e he => by
      have := e2 e he
      simp only [Function.comp_apply, wStr, tyAtom] at *; omega)
    have := Nat.mul_le_mul_right (schemaAtomMax s + 4) (show l.length ≤ 2 by omega)
    omega
  have := sum_le_length_mul _ _ _ hsig
  have := Nat.mul_le_mul_right (2 * (schemaAtomMax s + 4)) (linkTypes_length_le_C t s)
  omega

/-- For all templates `ts` and schema `s`, if `Wire.encodeLinkTypes (linkTypesEntries ts s)`
    returns the bytes `y`, then `y.size ≤ linkTypesBytesBound ts s`. -/
theorem encodeLinkTypes_entries_size_le {ts : List (TemplateID × Template)} {s : Schema}
    {y : ByteArray} (h : Wire.encodeLinkTypes (linkTypesEntries ts s) = .ok y) :
    y.size ≤ linkTypesBytesBound ts s := by
  have := encodeLinkTypes_size_le h
  unfold linkTypesBytesBound
  refine Nat.le_trans this (Nat.add_le_add_left ?_ 4)
  simp only [linkTypesEntries, List.map_map]
  apply List.sum_le_sum
  intro p _
  exact ltW_le p.2 s

/-- Returns the bound of `linkTypesMeas inp s`: `0` without templates; with templates, the
    maximum of the largest `templateSize` of a template, `schemaSize s + 1`, `max 1 (C * C)`
    with `C = (slotCandidates s).length`, `schemaAtomMax s`, and
    `linkTypesBytesBound inp.templates s`. -/
def linkTypesBound (inp : TInput) (s : Schema) : Nat :=
  if inp.templates = [] then 0 else
  max (inp.templates.foldr (fun p n => max (templateSize p.2) n) 0)
  (max (SchOk.schemaSize s + 1)
  (max (max 1 ((slotCandidates s).length * (slotCandidates s).length))
  (max (schemaAtomMax s) (linkTypesBytesBound inp.templates s))))

/-- For every input `inp` and schema `s`, `linkTypesMeas inp s ≤ linkTypesBound inp s`. -/
theorem linkTypesMeas_le (inp : TInput) (s : Schema) : linkTypesMeas inp s ≤ linkTypesBound inp s := by
  unfold linkTypesMeas linkTypesBound
  split
  · exact Nat.le_refl _
  have h1 := foldr_max_mono (fun p : TemplateID × Template => trueified_size default p.2) inp.templates
  have h2 := freshEid_length_le s
  have h3 := slotCandidates_length_le s
  have h4 : inp.templates.foldr (fun p n => max (candidateEnvs p.2 (typeCandidates s)).length n) 0 ≤
      max 1 ((slotCandidates s).length * (slotCandidates s).length) := by
    refine (foldr_max_le _ _ _).2 (fun p _ => ?_)
    have := candidateEnvs_length_le p.2 (typeCandidates s)
    have h3 := typeCandidates_length_le s
    have := Nat.mul_le_mul h3 h3
    omega
  have h5 : inp.templates.foldr (fun p n => max ((linkTypes p.2 s).foldr (fun l n =>
      max (l.foldr (fun e n => max (encName e).toUTF8.size n) 0) n) 0) n) 0 ≤ schemaAtomMax s := by
    refine (foldr_max_le _ _ _).2 (fun p _ => ?_)
    refine (foldr_max_le _ _ _).2 (fun l hl => ?_)
    refine (foldr_max_le _ _ _).2 (fun e he => ?_)
    exact (linkTypes_sig_le hl).2 e he
  split
  · rename_i y hy
    have := encodeLinkTypes_entries_size_le hy
    omega
  · omega

/-- Returns the largest `strsMax` of the slot ids of a template of `inp`. -/
def slotIdsMax (inp : TInput) : Nat := inp.templates.foldr (fun p n => max (strsMax (slotIds p.2)) n) 0

/-- Returns the bound of `linkTypesFitMeas inp s`: the maximum of the number of templates,
    `slotIdsMax inp`, `max 1 (C * C)` with `C = (slotCandidates s).length`, and
    `schemaAtomMax s`. -/
def linkTypesFitBound (inp : TInput) (s : Schema) : Nat :=
  max inp.templates.length (max (slotIdsMax inp)
    (max (max 1 ((slotCandidates s).length * (slotCandidates s).length)) (schemaAtomMax s)))

/-- For every input `inp` and schema `s`, `linkTypesFitMeas inp s ≤ linkTypesFitBound inp s`. -/
theorem linkTypesFitMeas_le (inp : TInput) (s : Schema) :
    linkTypesFitMeas inp s ≤ linkTypesFitBound inp s := by
  unfold linkTypesFitMeas linkTypesFitBound
  dsimp only
  have hl : (linkTypesEntries inp.templates s).length = inp.templates.length := by
    simp [linkTypesEntries]
  rw [hl]
  refine Nat.max_le.2 ⟨Nat.le_max_left _ _, (foldr_max_le _ _ _).2 (fun e he => ?_)⟩
  simp only [linkTypesEntries, List.mem_map] at he
  obtain ⟨p, hp, rfl⟩ := he
  have h1 : strsMax (slotIds p.2) ≤ slotIdsMax inp :=
    le_foldr_max_of_mem (fun p : TemplateID × Template => strsMax (slotIds p.2)) hp
  have h2 := linkTypes_length_le_C p.2 s
  have h3 : ((linkTypes p.2 s).map (·.map encName)).foldr (fun sig n => max (strsMax sig) n) 0 ≤
      schemaAtomMax s := by
    refine (foldr_max_le _ _ _).2 (fun sig hsig => ?_)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hsig
    unfold strsMax
    refine (foldr_max_le _ _ _).2 (fun x hx => ?_)
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact (linkTypes_sig_le hl).2 e he
  simp only [List.length_map]
  omega

end CedarcProofs
