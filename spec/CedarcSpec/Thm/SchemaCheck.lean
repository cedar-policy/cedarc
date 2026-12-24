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
  CedarcSpec.Thm.SchemaCheck — the compiled schema
  (`Exec/SchemaCheck.lean`) agrees with Cedar's validation of requests and
  entities.

  * `checkRequest_iff`: `checkRequest cs req` holds iff
    `validateRequest schema req = .ok ()`;
  * `checkEntities_iff`: `checkEntities cs es` holds iff
    `entitiesMatchEnvironment env es = .ok ()`, for every environment `env` of
    the schema;
  * `checked_instance`: together they give `InstanceOfWellFormedEnvironment`,
    the hypothesis of `authorization_correct`;
  * `checked_authorization_correct`: the checked inputs, run by the VM, get
    Cedar's response or run out of memory.

  for `cs` with `compileSchema schema = .ok cs`, on canonical inputs
  (`InputsCanonical`: records sorted by key; the merge in `checkFields` relies
  on it).

  Not a `module`: Cedar's validation theorems are in non-module files.
-/
import CedarcSpec.Exec.SchemaCheck
import Cedar.Thm.Data.Map
import Cedar.Thm.Data.Set
import Cedar.Thm.Data.List
import Cedar.Thm.Validation.RequestEntityValidation
import CedarxSpec.Thm.VM.ValCorrBasic
import CedarcSpec.Thm.Compiler.EraseOps

namespace Cedarc.Schema.Thm
open Cedar.Spec Cedar.Validation Cedar.Data Cedarc.Schema
open Cedarx.Packed (Canonical CanonicalList CanonicalFields CanonicalList_iff CanonicalFields_iff)

/-! ### Lists sorted by key -/

/-- Strictly increasing keys. -/
abbrev KeySorted {β} (l : List (Attr × β)) : Prop := l.Pairwise (fun a b => a.1 < b.1)

theorem str_lt_irrefl (a : String) : ¬ a < a := StrictLT.irreflexive a

theorem str_lt_trans {a b c : String} (h₁ : a < b) (h₂ : b < c) : a < c :=
  StrictLT.transitive a b c h₁ h₂

theorem keysSorted_iff {β} : ∀ (l : List (Attr × β)), keysSorted l = true ↔ KeySorted l
  | [] => by simp [keysSorted]
  | [_] => by simp [keysSorted]
  | (k₁, b₁) :: (k₂, b₂) :: rest => by
    have ih := keysSorted_iff ((k₂, b₂) :: rest)
    simp only [keysSorted, Bool.and_eq_true, decide_eq_true_eq, ih, KeySorted,
      List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at *
    constructor
    · rintro ⟨h, h₂, h₃⟩
      exact ⟨⟨h, fun a ha => str_lt_trans h (h₂ a ha)⟩, h₂, h₃⟩
    · rintro ⟨⟨h, _⟩, h₂, h₃⟩
      exact ⟨h, h₂, h₃⟩

theorem sortedBy_keySorted {β} : ∀ {l : List (Attr × β)}, l.SortedBy Prod.fst → KeySorted l
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    refine List.Pairwise.cons (fun y hy => List.sortedBy_implies_head_lt_tail h y hy) ?_
    exact sortedBy_keySorted (List.tail_sortedBy h)

/-- In a list with distinct keys, `find?` by key returns the entry with that key. -/
theorem find?_key {β} {l : List (Attr × β)} (h : KeySorted l) (k : Attr) (x : Attr × β) :
    l.find? (fun p => p.1 == k) = some x ↔ x ∈ l ∧ x.1 = k := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [KeySorted, List.pairwise_cons] at h
    simp only [List.find?_cons, List.mem_cons]
    by_cases hy : y.1 = k
    · simp only [hy, beq_self_eq_true, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨Or.inl rfl, hy⟩
      · rintro ⟨rfl | hx, hk⟩
        · rfl
        · exact absurd (hk ▸ hy ▸ h.1 x hx) (str_lt_irrefl _)
    · have : (y.1 == k) = false := by simpa using hy
      rw [this, ih h.2]
      constructor
      · rintro ⟨hx, hk⟩; exact ⟨Or.inr hx, hk⟩
      · rintro ⟨rfl | hx, hk⟩
        · exact absurd hk hy
        · exact ⟨hx, hk⟩

theorem map_find?_key {β} {m : Map Attr β} (h : KeySorted m.toList) (k : Attr) (v : β) :
    m.find? k = some v ↔ (k, v) ∈ m.toList := by
  simp only [Map.find?]
  cases hf : m.toList.find? (fun p => p.1 == k) with
  | none =>
    simp only [reduceCtorEq, false_iff]
    intro hm
    have := List.find?_eq_none.mp hf (k, v) hm
    simp at this
  | some x =>
    obtain ⟨hx, hk⟩ := (find?_key h k x).mp hf
    obtain ⟨k', v'⟩ := x
    simp only at hk; subst hk
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact hx
    · intro hm
      have := (find?_key h k' (k', v)).mpr ⟨hm, rfl⟩
      rw [hf] at this
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at this
      exact this

theorem map_contains_iff {α β} [BEq α] [LawfulBEq α] (m : Map α β) (k : α) :
    m.contains k = true ↔ ∃ v, (k, v) ∈ m.toList := by
  simp only [Map.contains, Map.find?]
  constructor
  · intro h
    cases hf : m.toList.find? (fun p => p.1 == k) with
    | none => simp [hf] at h
    | some x =>
      have hm := List.mem_of_find?_eq_some hf
      have hk := List.find?_some hf
      obtain ⟨k', v⟩ := x
      simp only [beq_iff_eq] at hk; subst hk
      exact ⟨v, hm⟩
  · rintro ⟨v, hv⟩
    cases hf : m.toList.find? (fun p => p.1 == k) with
    | none =>
      have := List.find?_eq_none.mp hf (k, v) hv
      simp at this
    | some x => simp

/-! ### The merge of `checkFields` -/

/-- `checkFields` on lists sorted by key: every field of the value is a field
    of the type, whose check holds, and every required field of the type is a
    field of the value. -/
theorem checkFields_iff (chk : Nat → Value → Bool) :
    ∀ (fs : List (Attr × Bool × Nat)) (r : List (Attr × Value)),
    KeySorted fs → KeySorted r →
    (checkFields chk fs r = true ↔
      (∀ kv ∈ r, ∃ f ∈ fs, f.1 = kv.1 ∧ chk f.2.2 kv.2 = true) ∧
      (∀ f ∈ fs, f.2.1 = true → ∃ kv ∈ r, kv.1 = f.1))
  | fs, [], _, _ => by
    cases fs <;> simp [checkFields]
  | [], kv :: _, _, _ => by
    simp only [checkFields, Bool.false_eq_true, false_iff, not_and]
    intro h
    obtain ⟨_, hf, _⟩ := h kv (by simp)
    simp at hf
  | (f, req, i) :: fs, (k, v) :: rs, hf, hr => by
    have hf' := hf; have hr' := hr
    rw [KeySorted, List.pairwise_cons] at hf' hr'
    have ihs := checkFields_iff chk fs rs hf'.2 hr'.2
    have ihf := checkFields_iff chk fs ((k, v) :: rs) hf'.2 hr
    have h1 := hf'.1
    have h2 := hr'.1
    simp only [checkFields]
    by_cases hkf : k = f
    · subst hkf
      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, ihs, List.mem_cons,
        forall_eq_or_imp, exists_eq_or_imp, true_and, true_or, implies_true]
      constructor
      · rintro ⟨hc, h₁, h₂⟩
        exact ⟨⟨Or.inl hc, fun kv hkv => Or.inr (h₁ kv hkv)⟩, fun g hg hq => Or.inr (h₂ g hg hq)⟩
      · rintro ⟨⟨h₀, h₁⟩, h₂⟩
        refine ⟨?_, fun kv hkv => ?_, fun g hg hreq => ?_⟩
        · rcases h₀ with h | ⟨g, hg, hk, _⟩
          · exact h
          · exact absurd (hk ▸ h1 g hg) (str_lt_irrefl _)
        · rcases h₁ kv hkv with ⟨hk, _⟩ | h
          · exact absurd (hk ▸ h2 kv hkv) (str_lt_irrefl _)
          · exact h
        · rcases h₂ g hg hreq with h | h
          · exact absurd (h ▸ h1 g hg) (str_lt_irrefl _)
          · exact h
    · have hb : (k == f) = false := by simpa using hkf
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : f < k
      · simp only [hlt, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
          Bool.not_true, ihf, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
        have hgt : ∀ a ∈ rs, f < a.1 := fun a ha => str_lt_trans hlt (h2 a ha)
        constructor
        · rintro ⟨hreq, ⟨h₀, h₁⟩, h₃⟩
          exact ⟨⟨Or.inr h₀, fun a ha => Or.inr (h₁ a ha)⟩, fun h => by simp [hreq] at h, h₃⟩
        · rintro ⟨⟨h₀, h₁⟩, h₂, h₃⟩
          refine ⟨?_, ⟨?_, fun a ha => ?_⟩, h₃⟩
          · cases req
            · rfl
            · rcases h₂ rfl with h | ⟨a, ha, h⟩
              · exact absurd h hkf
              · exact absurd (h ▸ hgt a ha) (str_lt_irrefl _)
          · rcases h₀ with ⟨h, _⟩ | h
            · exact absurd h.symm hkf
            · exact h
          · rcases h₁ a ha with ⟨h, _⟩ | h
            · exact absurd (h ▸ hgt a ha) (str_lt_irrefl _)
            · exact h
      · have hkl : k < f := by
          rcases StrictLT.connected k f hkf with h' | h'
          · exact h'
          · exact absurd h' hlt
        simp only [hlt, Bool.false_eq_true, ↓reduceIte, false_iff, not_and,
          List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
        rintro ⟨h₀, _⟩ _ _
        rcases h₀ with ⟨h, _⟩ | ⟨g, hg, hk, _⟩
        · exact hkf h.symm
        · exact str_lt_irrefl _ (str_lt_trans hkl (hk ▸ h1 g hg))

/-! ### What the nodes denote -/

/-- Node `i` of `ns` checks the type `t` of schema `s`. Children have smaller
    indices. -/
inductive Den (s : Schema) (ns : Array Node) : Nat → CedarType → Prop where
  | boolAny {i} : ns[i]? = some .boolAny → Den s ns i (.bool .anyBool)
  | boolTrue {i} : ns[i]? = some .boolTrue → Den s ns i (.bool .tt)
  | boolFalse {i} : ns[i]? = some .boolFalse → Den s ns i (.bool .ff)
  | long {i} : ns[i]? = some .long → Den s ns i .int
  | string {i} : ns[i]? = some .string → Den s ns i .string
  | entity {i t} : ns[i]? = some (.entity t (eidsOf s t)) → Den s ns i (.entity t)
  | decimal {i} : ns[i]? = some .decimal → Den s ns i (.ext .decimal)
  | datetime {i} : ns[i]? = some .datetime → Den s ns i (.ext .datetime)
  | duration {i} : ns[i]? = some .duration → Den s ns i (.ext .duration)
  | ipaddr {i} : ns[i]? = some .ipaddr → Den s ns i (.ext .ipAddr)
  | set {i j t} : ns[i]? = some (.set j) → j < i → Den s ns j t → Den s ns i (.set t)
  | record {i fs} {rty : RecordType} : ns[i]? = some (.record fs) → KeySorted rty.toList →
      fs.length = rty.toList.length →
      (∀ p ∈ fs.zip rty.toList, p.1.1 = p.2.1 ∧ p.1.2.1 = p.2.2.isRequired ∧ p.1.2.2 < i) →
      (∀ p ∈ fs.zip rty.toList, Den s ns p.1.2.2 p.2.2.getType) →
      Den s ns i (.record rty)

/-- `ns'` extends `ns`. -/
def Grows (ns ns' : Array Node) : Prop := ∀ (k : Nat) (x : Node), ns[k]? = some x → ns'[k]? = some x

theorem Grows.refl (ns : Array Node) : Grows ns ns := fun _ _ h => h

theorem Grows.trans {a b c : Array Node} (h₁ : Grows a b) (h₂ : Grows b c) : Grows a c :=
  fun k x h => h₂ k x (h₁ k x h)

theorem Grows.push (ns : Array Node) (n : Node) : Grows ns (ns.push n) := by
  intro k x h
  rw [Array.getElem?_push]
  have hk : k < ns.size := by
    rcases Nat.lt_or_ge k ns.size with hk | hk
    · exact hk
    · simp [Array.getElem?_eq_none hk] at h
  simp [Nat.ne_of_lt hk, h]

theorem Den.mono {s : Schema} {ns ns' : Array Node} (hg : Grows ns ns') :
    ∀ {i t}, Den s ns i t → Den s ns' i t := by
  intro i t h
  induction h with
  | boolAny h => exact .boolAny (hg _ _ h)
  | boolTrue h => exact .boolTrue (hg _ _ h)
  | boolFalse h => exact .boolFalse (hg _ _ h)
  | long h => exact .long (hg _ _ h)
  | string h => exact .string (hg _ _ h)
  | entity h => exact .entity (hg _ _ h)
  | decimal h => exact .decimal (hg _ _ h)
  | datetime h => exact .datetime (hg _ _ h)
  | duration h => exact .duration (hg _ _ h)
  | ipaddr h => exact .ipaddr (hg _ _ h)
  | set h hj _ ih => exact .set (hg _ _ h) hj ih
  | record h hs hl hz _ ih => exact .record (hg _ _ h) hs hl hz ih

theorem Grows.lt {ns ns' : Array Node} (hg : Grows ns ns') {i : Nat} (h : i < ns.size) :
    i < ns'.size := by
  have := hg i ns[i] (by simp [h])
  exact (Array.getElem?_eq_some_iff.mp this).1

/-! ### Compilation -/

/-- `push` appends `n`. -/
theorem push_ok (t : Tbl) (n : Node) :
    Grows t.nodes (push t n).1.nodes ∧ (push t n).2 = t.nodes.size ∧
    (push t n).2 < (push t n).1.nodes.size ∧ (push t n).1.nodes[(push t n).2]? = some n :=
  ⟨Grows.push _ _, rfl, by simp [push], by simp [push]⟩

/-- `intern` returns a node equal to `n` whose children are below it, whether it
    finds one or appends `n`. -/
theorem intern_ok (t : Tbl) (n : Node) (hb : n.below t.nodes.size = true) :
    Grows t.nodes (intern t n).1.nodes ∧ (intern t n).2 < (intern t n).1.nodes.size ∧
    (intern t n).1.nodes[(intern t n).2]? = some n ∧ n.below (intern t n).2 = true := by
  have hp : Grows t.nodes (push t n).1.nodes ∧ (push t n).2 < (push t n).1.nodes.size ∧
      (push t n).1.nodes[(push t n).2]? = some n ∧ n.below (push t n).2 = true := by
    obtain ⟨g, e, lt, get⟩ := push_ok t n
    exact ⟨g, lt, get, e ▸ hb⟩
  unfold intern
  split
  · rename_i j _
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨Grows.refl _, (Array.getElem?_eq_some_iff.mp hc.1).1, hc.1, hc.2⟩
    · exact hp
  · exact hp

/-- What `compileType` returns. -/
def TypeOk (s : Schema) (ns : Tbl) (t : CedarType) (r : Tbl × Nat) : Prop :=
  Grows ns.nodes r.1.nodes ∧ r.2 < r.1.nodes.size ∧ Den s r.1.nodes r.2 t

/-- What `compileFields` returns. -/
def FieldsOk (s : Schema) (ns : Tbl) (l : List (Attr × QualifiedType))
    (r : Tbl × List (Attr × Bool × Nat)) : Prop :=
  Grows ns.nodes r.1.nodes ∧ r.2.length = l.length ∧
  (∀ p ∈ r.2.zip l, p.1.1 = p.2.1 ∧ p.1.2.1 = p.2.2.isRequired ∧ p.1.2.2 < r.1.nodes.size) ∧
  (∀ p ∈ r.2.zip l, Den s r.1.nodes p.1.2.2 p.2.2.getType) ∧
  (∀ f ∈ r.2, f.2.2 < r.1.nodes.size)

theorem compileFields_ok_of {s : Schema} {d : Nat}
    (hT : ∀ ns t r, compileType s ns d t = .ok r → TypeOk s ns t r) :
    ∀ l ns r, compileFields s ns d l = .ok r → FieldsOk s ns l r
  | [], ns, r, h => by
    simp only [compileFields, Except.ok.injEq] at h
    subst h
    exact ⟨Grows.refl ns.nodes, rfl, by simp, by simp, by simp⟩
  | (k, q) :: l, ns, r, h => by
    simp only [compileFields, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r₁ h₁
      split at h
      · cases h
      · rename_i r₂ h₂
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨g₁, lt₁, d₁⟩ := hT ns q.getType r₁ h₁
        obtain ⟨g₂, len₂, z₂, dz₂, lt₂⟩ := compileFields_ok_of hT l r₁.1 r₂ h₂
        refine ⟨g₁.trans g₂, by simp [len₂], ?_, ?_, ?_⟩
        · intro p hp
          simp only [List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact ⟨rfl, rfl, g₂.lt lt₁⟩
          · exact z₂ p hp
        · intro p hp
          simp only [List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact d₁.mono g₂
          · exact dz₂ p hp
        · intro f hf
          simp only [List.mem_cons] at hf
          rcases hf with rfl | hf
          · exact g₂.lt lt₁
          · exact lt₂ f hf

theorem compileType_ok {s : Schema} :
    ∀ d ns t r, compileType s ns d t = .ok r → TypeOk s ns t r
  | 0, ns, t, r, h => by simp [compileType] at h
  | d + 1, ns, t, r, h => by
    have leaf : ∀ (n : Node), n.below ns.nodes.size = true → r = intern ns n →
        Grows ns.nodes r.1.nodes ∧ r.2 < r.1.nodes.size ∧ r.1.nodes[r.2]? = some n := by
      rintro n hb rfl
      obtain ⟨g, lt, e, -⟩ := intern_ok ns n hb
      exact ⟨g, lt, e⟩
    cases t with
    | bool b =>
      cases b <;> simp only [compileType, Except.ok.injEq] at h <;>
        obtain ⟨g, lt, e⟩ := leaf _ rfl h.symm
      · exact ⟨g, lt, .boolAny e⟩
      · exact ⟨g, lt, .boolTrue e⟩
      · exact ⟨g, lt, .boolFalse e⟩
    | int =>
      simp only [compileType, Except.ok.injEq] at h
      obtain ⟨g, lt, e⟩ := leaf _ rfl h.symm
      exact ⟨g, lt, .long e⟩
    | string =>
      simp only [compileType, Except.ok.injEq] at h
      obtain ⟨g, lt, e⟩ := leaf _ rfl h.symm
      exact ⟨g, lt, .string e⟩
    | entity ety =>
      simp only [compileType, Except.ok.injEq] at h
      obtain ⟨g, lt, e⟩ := leaf _ rfl h.symm
      exact ⟨g, lt, .entity e⟩
    | ext x =>
      cases x <;> simp only [compileType, Except.ok.injEq] at h <;>
        obtain ⟨g, lt, e⟩ := leaf _ rfl h.symm
      · exact ⟨g, lt, .ipaddr e⟩
      · exact ⟨g, lt, .decimal e⟩
      · exact ⟨g, lt, .datetime e⟩
      · exact ⟨g, lt, .duration e⟩
    | set t =>
      simp only [compileType, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i r₁ h₁
        simp only [Except.ok.injEq] at h
        obtain ⟨g₁, lt₁, d₁⟩ := compileType_ok d ns t r₁ h₁
        obtain ⟨g, lt, e, hb⟩ := intern_ok r₁.1 (.set r₁.2) (by simpa [Node.below] using lt₁)
        subst h
        exact ⟨g₁.trans g, lt, .set e (by simpa [Node.below] using hb) (d₁.mono g)⟩
    | record rty =>
      simp only [compileType, bind, Except.bind] at h
      split at h
      · rename_i hsort
        split at h
        · cases h
        · rename_i r₁ h₁
          simp only [Except.ok.injEq] at h
          obtain ⟨g₁, len₁, z₁, dz₁, lt₁⟩ :=
            compileFields_ok_of (fun ns t r h => compileType_ok d ns t r h) rty.toList ns r₁ h₁
          obtain ⟨g, lt, e, hb⟩ := intern_ok r₁.1 (.record r₁.2)
            (by simpa [Node.below, List.all_eq_true] using lt₁)
          subst h
          simp only [Node.below, List.all_eq_true, decide_eq_true_eq] at hb
          refine ⟨g₁.trans g, lt, .record e ((keysSorted_iff _).mp hsort) len₁ ?_ ?_⟩
          · intro p hp
            obtain ⟨a, b, _⟩ := z₁ p hp
            exact ⟨a, b, hb p.1 (List.of_mem_zip hp).1⟩
          · intro p hp
            exact (dz₁ p hp).mono g
      · cases h

theorem zip_exists {α β} : ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length →
    ∀ {A : α → Prop} {B : β → Prop}, (∀ p ∈ l₁.zip l₂, (A p.1 ↔ B p.2)) →
    ((∃ a ∈ l₁, A a) ↔ (∃ b ∈ l₂, B b))
  | [], [], _, _, _, _ => by simp
  | a :: l₁, b :: l₂, hl, A, B, h => by
    have ih := zip_exists (l₁ := l₁) (l₂ := l₂) (by simpa using hl) (A := A) (B := B)
      (fun p hp => h p (by simp [hp]))
    have h₀ := h (a, b) (by simp)
    simp only [List.mem_cons, exists_eq_or_imp, h₀, ih]
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl

theorem zip_forall {α β} {l₁ : List α} {l₂ : List β} (hl : l₁.length = l₂.length)
    {A : α → Prop} {B : β → Prop} (h : ∀ p ∈ l₁.zip l₂, (A p.1 ↔ B p.2)) :
    (∀ a ∈ l₁, A a) ↔ (∀ b ∈ l₂, B b) := by
  have := zip_exists hl (A := fun a => ¬ A a) (B := fun b => ¬ B b)
    (fun p hp => not_congr (h p hp))
  constructor
  · intro ha b hb
    by_contra hn
    obtain ⟨a, hm, hna⟩ := this.mpr ⟨b, hb, hn⟩
    exact hna (ha a hm)
  · intro hb a ha
    by_contra hn
    obtain ⟨b, hm, hnb⟩ := this.mp ⟨a, ha, hn⟩
    exact hnb (hb b hm)

theorem zip_keys {β γ} : ∀ {l₁ : List (Attr × β)} {l₂ : List (Attr × γ)},
    l₁.length = l₂.length → (∀ p ∈ l₁.zip l₂, p.1.1 = p.2.1) → l₁.map Prod.fst = l₂.map Prod.fst
  | [], [], _, _ => rfl
  | a :: l₁, b :: l₂, hl, h => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨h (a, b) (by simp), zip_keys (by simpa using hl) (fun p hp => h p (by simp [hp]))⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem keySorted_iff_map {β} (l : List (Attr × β)) :
    KeySorted l ↔ (l.map Prod.fst).Pairwise (· < ·) := by
  simp [KeySorted, List.pairwise_map]

theorem instanceOfType_record_iff (s : Schema) (r : Map Attr Value) (rty : RecordType)
    (hs : KeySorted rty.toList) :
    instanceOfType (.record r) (.record rty) s = true ↔
      (∀ kv ∈ r.toList, ∃ x ∈ rty.toList, x.1 = kv.1 ∧ instanceOfType kv.2 x.2.getType s = true) ∧
      (∀ x ∈ rty.toList, x.2.isRequired = true → ∃ kv ∈ r.toList, kv.1 = x.1) := by
  rw [instanceOfType.eq_def (.record r) (.record rty)]
  simp only [Bool.and_eq_true, List.all_eq_true]
  have hfind : ∀ k, ∀ q, rty.find? k = some q ↔ (k, q) ∈ rty.toList := map_find?_key hs
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    refine ⟨fun kv hkv => ?_, fun x hx hreq => ?_⟩
    · obtain ⟨q, hq⟩ := (map_contains_iff rty kv.1).mp (h₁ kv hkv)
      have := h₂ _ (List.mem_pmap.mpr ⟨kv, hkv, rfl⟩)
      simp only at this
      rw [(hfind kv.1 q).mpr hq] at this
      exact ⟨(kv.1, q), hq, rfl, this⟩
    · have := h₃ x hx
      simp only [requiredAttributePresent, (hfind x.1 x.2).mpr hx, hreq, ↓reduceIte] at this
      obtain ⟨v, hv⟩ := (map_contains_iff r x.1).mp this
      exact ⟨(x.1, v), hv, rfl⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨fun kv hkv => ?_, fun kv hkv => ?_⟩, fun x hx => ?_⟩
    · obtain ⟨x, hx, hk, _⟩ := h₁ kv hkv
      exact (map_contains_iff rty kv.1).mpr ⟨x.2, hk ▸ hx⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_pmap.mp hkv
      obtain ⟨x, hx, hk, hi⟩ := h₁ y hy
      simp only
      rw [(hfind y.1 x.2).mpr (hk ▸ hx)]
      exact hi
    · simp only [requiredAttributePresent, (hfind x.1 x.2).mpr hx]
      cases hreq : x.2.isRequired
      · simp
      · obtain ⟨kv, hkv, hk⟩ := h₂ x hx hreq
        simp only [↓reduceIte]
        exact (map_contains_iff r x.1).mpr ⟨kv.2, hk ▸ hkv⟩

theorem acts_contains (s : Schema) (ety : EntityType) (eid : String) :
    s.acts.contains ⟨ety, eid⟩ =
      (s.acts.toList.filterMap fun (u, _) => if u.ty == ety then some u.eid else none).contains eid := by
  rw [Bool.eq_iff_iff, ActionSchema.contains, List.contains_iff_mem, List.mem_filterMap,
    ← Map.contains, map_contains_iff]
  constructor
  · rintro ⟨a, hm⟩
    exact ⟨_, hm, by simp⟩
  · rintro ⟨⟨u, a⟩, hm, h⟩
    have hu : u = ⟨ety, eid⟩ := by
      by_cases ht : u.ty = ety
      · simp only [ht, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        cases u; simp_all
      · simp [ht] at h
    subst hu
    exact ⟨a, hm⟩

/-- The eids `cedarc` computes for a type are those `instanceOfEntityType` accepts. -/
theorem eidOk_eidsOf (s : Schema) (ety : EntityType) (eid : String) :
    eidOk (eidsOf s ety) eid = (s.ets.isValidEntityUID ⟨ety, eid⟩ || s.acts.contains ⟨ety, eid⟩) := by
  simp only [eidsOf, EntitySchema.isValidEntityUID]
  cases hf : s.ets.find? ety with
  | none => simp [eidOk, acts_contains]
  | some e =>
    cases e with
    | standard _ => simp [eidOk, EntitySchemaEntry.isValidEntityEID]
    | enum es =>
      simp only [eidOk, EntitySchemaEntry.isValidEntityEID, List.contains_append, acts_contains,
        Set.contains, Set.toList]

theorem instanceOfEntityType_eq (s : Schema) (ety : EntityType) (u : EntityUID) :
    instanceOfEntityType u ety s = (u.ty == ety && eidOk (eidsOf s ety) u.eid) := by
  simp only [instanceOfEntityType, eidOk_eidsOf]
  by_cases h : u.ty = ety
  · subst h
    simp only [beq_self_eq_true, Bool.true_and]
  · have h₁ : (ety == u.ty) = false := by rw [beq_eq_false_iff_ne]; exact fun e => h e.symm
    have h₂ : (u.ty == ety) = false := by rw [beq_eq_false_iff_ne]; exact h
    simp only [h₁, h₂, Bool.false_and]

/-- A node checks the type it denotes, on canonical values. -/
theorem checkValue_correct {s : Schema} {ns : Array Node} :
    ∀ fuel i t v, Den s ns i t → i < fuel → Canonical v →
    checkValue ns fuel i v = instanceOfType v t s
  | 0, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, i, t, v, hd, hi, hc => by
    cases hd with
    | boolAny h => rcases v with ⟨_|_|_|_⟩ | _ | _ | _ <;> simp [checkValue, h, instanceOfType, instanceOfBoolType]
    | boolTrue h => rcases v with ⟨⟨_|_⟩|_|_|_⟩ | _ | _ | _ <;> simp [checkValue, h, instanceOfType, instanceOfBoolType]
    | boolFalse h => rcases v with ⟨⟨_|_⟩|_|_|_⟩ | _ | _ | _ <;> simp [checkValue, h, instanceOfType, instanceOfBoolType]
    | long h => rcases v with ⟨_|_|_|_⟩ | _ | _ | _ <;> simp [checkValue, h, instanceOfType]
    | string h => rcases v with ⟨_|_|_|_⟩ | _ | _ | _ <;> simp [checkValue, h, instanceOfType]
    | decimal h => rcases v with ⟨_|_|_|_⟩ | _ | _ | ⟨_|_|_|_⟩ <;> simp [checkValue, h, instanceOfType, instanceOfExtType]
    | datetime h => rcases v with ⟨_|_|_|_⟩ | _ | _ | ⟨_|_|_|_⟩ <;> simp [checkValue, h, instanceOfType, instanceOfExtType]
    | duration h => rcases v with ⟨_|_|_|_⟩ | _ | _ | ⟨_|_|_|_⟩ <;> simp [checkValue, h, instanceOfType, instanceOfExtType]
    | ipaddr h => rcases v with ⟨_|_|_|_⟩ | _ | _ | ⟨_|_|_|_⟩ <;> simp [checkValue, h, instanceOfType, instanceOfExtType]
    | entity h =>
      rcases v with ⟨_|_|_|u⟩ | _ | _ | _ <;> simp [checkValue, h, instanceOfType]
      rw [instanceOfEntityType_eq]
    | set h hj hd =>
      rcases v with ⟨_|_|_|_⟩ | ⟨⟨vs⟩⟩ | _ | _ <;> (simp only [checkValue, h, instanceOfType]; try rfl)
      rw [Set.all₁_eq_all (f := (instanceOfType · _ s))]
      simp only [Set.toList, Set.all]
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      have hcs : CanonicalList vs := hc.2
      apply forall₂_congr
      intro x hx
      rw [checkValue_correct fuel _ _ x hd (by omega) (CanonicalList_iff.mp hcs x hx)]
    | @record _ fs rty h hs hl hz hd =>
      rcases v with ⟨_|_|_|_⟩ | _ | ⟨⟨kvs⟩⟩ | ⟨_|_|_|_⟩
      case' prim.bool | prim.int | prim.string | prim.entityUID | set | ext.decimal | ext.ipaddr | ext.datetime | ext.duration =>
        simp [checkValue, h, instanceOfType]
      have hks : KeySorted kvs := sortedBy_keySorted (Map.wf_iff_sorted.mp hc.1)
      have hcf : CanonicalFields kvs := hc.2
      have hfs : KeySorted fs := by
        rw [keySorted_iff_map, zip_keys hl (fun p hp => (hz p hp).1)]
        exact (keySorted_iff_map _).mp hs
      simp only [checkValue, h]
      rw [Bool.eq_iff_iff, Map.toList, checkFields_iff _ fs _ hfs hks, instanceOfType_record_iff s _ rty hs]
      apply and_congr
      · apply forall₂_congr
        intro kv hkv
        apply zip_exists hl
        intro p hp
        obtain ⟨hk, _, hlt⟩ := hz p hp
        rw [hk, checkValue_correct fuel _ _ _ (hd p hp) (by omega)
          (CanonicalFields_iff.mp hcf kv hkv)]
      · apply zip_forall hl
        intro p hp
        obtain ⟨hk, hr, _⟩ := hz p hp
        rw [hr, hk]
        rfl

theorem Den.lt {s : Schema} {ns : Array Node} {i : Nat} {t : CedarType} (h : Den s ns i t) :
    i < ns.size := by
  have get : ∀ {n : Node}, ns[i]? = some n → i < ns.size := fun h =>
    (Array.getElem?_eq_some_iff.mp h).1
  cases h <;> exact get (by assumption)

/-! ### The entries of entity types and actions -/

/-- Entity nodes for a list of types. -/
def EntNodes (s : Schema) (ns : Array Node) (is : List Nat) (ts : List EntityType) : Prop :=
  List.Forall₂ (fun i t => ns[i]? = some (.entity t (eidsOf s t))) is ts

def eidsOfEntry : EntitySchemaEntry → Eids
  | .standard _ => .any
  | .enum es => .oneOf es.toList

def TagsRel (s : Schema) (ns : Array Node) : Option Nat → Option CedarType → Prop
  | some i, some t => Den s ns i t
  | none, none => True
  | _, _ => False

def EntryRel (s : Schema) (ns : Array Node) (x : EntityEntry) (p : EntityType × EntitySchemaEntry) : Prop :=
  x.ety = p.1 ∧ x.eids = eidsOfEntry p.2 ∧ Den s ns x.attrs (.record p.2.attrs) ∧
  EntNodes s ns x.ancestors p.2.ancestors.toList ∧ TagsRel s ns x.tags p.2.tags?

def ActRel (s : Schema) (ns : Array Node) (x : ActionEntry) (p : EntityUID × ActionSchemaEntry) : Prop :=
  x.uid = p.1 ∧ x.ancestors = p.2.ancestors.toList ∧
  EntNodes s ns x.principals p.2.appliesToPrincipal.toList ∧
  EntNodes s ns x.resources p.2.appliesToResource.toList ∧
  Den s ns x.context (.record p.2.context) ∧ p.2.ancestors.WellFormed

theorem forall₂_imp {α β} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ S l₁ l₂
  | _, _, .nil => .nil
  | _, _, .cons hr hs => .cons (h _ _ hr) (forall₂_imp h hs)

theorem EntNodes.mono {s ns ns'} (hg : Grows ns ns') {is ts} (h : EntNodes s ns is ts) :
    EntNodes s ns' is ts :=
  forall₂_imp (fun _ _ h => hg _ _ h) h

theorem TagsRel.mono {s ns ns'} (hg : Grows ns ns') :
    ∀ {i t}, TagsRel s ns i t → TagsRel s ns' i t
  | some _, some _, h => Den.mono hg h
  | none, none, _ => trivial
  | some _, none, h => h.elim
  | none, some _, h => h.elim

theorem EntryRel.mono {s ns ns'} (hg : Grows ns ns') {x p} (h : EntryRel s ns x p) :
    EntryRel s ns' x p :=
  ⟨h.1, h.2.1, h.2.2.1.mono hg, h.2.2.2.1.mono hg, TagsRel.mono hg h.2.2.2.2⟩

theorem ActRel.mono {s ns ns'} (hg : Grows ns ns') {x p} (h : ActRel s ns x p) :
    ActRel s ns' x p :=
  ⟨h.1, h.2.1, h.2.2.1.mono hg, h.2.2.2.1.mono hg, h.2.2.2.2.1.mono hg, h.2.2.2.2.2⟩

theorem entityNodes_ok (s : Schema) : ∀ (ns : Tbl) (ts : List EntityType),
    Grows ns.nodes (entityNodes s ns ts).1.nodes ∧
    EntNodes s (entityNodes s ns ts).1.nodes (entityNodes s ns ts).2 ts
  | ns, [] => ⟨Grows.refl _, List.Forall₂.nil⟩
  | ns, t :: ts => by
    obtain ⟨g, -, e, -⟩ := intern_ok ns (.entity t (eidsOf s t)) rfl
    have ih := entityNodes_ok s (intern ns (.entity t (eidsOf s t))).1 ts
    simp only [entityNodes]
    exact ⟨g.trans ih.1, List.Forall₂.cons (ih.1 _ _ e) ih.2⟩

theorem compileEntry_ok {s : Schema} {ns : Tbl} {ety : EntityType} {e : EntitySchemaEntry}
    {r : Tbl × EntityEntry} (h : compileEntry s ns ety e = .ok r) :
    Grows ns.nodes r.1.nodes ∧ EntryRel s r.1.nodes r.2 (ety, e) := by
  simp only [compileEntry, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r₁ h₁
    obtain ⟨g₁, _, d₁⟩ := compileType_ok _ _ _ _ h₁
    obtain ⟨g₂, n₂⟩ := entityNodes_ok s r₁.1 e.ancestors.toList
    split at h
    · cases h
    · rename_i r₃ h₃
      simp only [Except.ok.injEq] at h
      subst h
      have hr₃ : Grows (entityNodes s r₁.1 e.ancestors.toList).1.nodes r₃.1.nodes ∧
          TagsRel s r₃.1.nodes r₃.2 e.tags? := by
        revert h₃
        cases e.tags? with
        | some t =>
          simp only [compileTags, bind, Except.bind]
          intro h₃
          split at h₃
          · cases h₃
          · rename_i r₄ h₄
            simp only [pure, Except.pure, Except.ok.injEq] at h₃
            subst h₃
            obtain ⟨g₄, _, d₄⟩ := compileType_ok _ _ _ _ h₄
            exact ⟨g₄, d₄⟩
        | none =>
          simp only [compileTags, pure, Except.pure, Except.ok.injEq]
          rintro rfl
          exact ⟨Grows.refl _, trivial⟩
      refine ⟨g₁.trans (g₂.trans hr₃.1), rfl, ?_, ?_, ?_, hr₃.2⟩
      · cases e <;> rfl
      · exact d₁.mono (g₂.trans hr₃.1)
      · exact n₂.mono hr₃.1

theorem compileAction_ok {s : Schema} {ns : Tbl} {u : EntityUID} {a : ActionSchemaEntry}
    {r : Tbl × ActionEntry} (h : compileAction s ns u a = .ok r) :
    Grows ns.nodes r.1.nodes ∧ ActRel s r.1.nodes r.2 (u, a) := by
  simp only [compileAction, bind, Except.bind] at h
  obtain ⟨g₁, n₁⟩ := entityNodes_ok s ns a.appliesToPrincipal.toList
  obtain ⟨g₂, n₂⟩ := entityNodes_ok s (entityNodes s ns a.appliesToPrincipal.toList).1
    a.appliesToResource.toList
  split at h
  · cases h
  · rename_i r₃ h₃
    split at h
    · rename_i hw
      simp only [Except.ok.injEq] at h
      subst h
      obtain ⟨g₃, _, d₃⟩ := compileType_ok _ _ _ _ h₃
      exact ⟨g₁.trans (g₂.trans g₃), rfl, rfl, (n₁.mono g₂).mono g₃, n₂.mono g₃, d₃,
        Set.wellFormed_correct.mp hw⟩
    · cases h

theorem compileEntries_ok (s : Schema) : ∀ (ns : Tbl) (l : List (EntityType × EntitySchemaEntry))
    (r : Tbl × List EntityEntry), compileEntries s ns l = .ok r →
    Grows ns.nodes r.1.nodes ∧ List.Forall₂ (EntryRel s r.1.nodes) r.2 l
  | ns, [], r, h => by
    simp only [compileEntries, Except.ok.injEq] at h
    subst h
    exact ⟨Grows.refl _, List.Forall₂.nil⟩
  | ns, (ety, e) :: l, r, h => by
    simp only [compileEntries, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r₁ h₁
      split at h
      · cases h
      · rename_i r₂ h₂
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨g₁, e₁⟩ := compileEntry_ok h₁
        obtain ⟨g₂, e₂⟩ := compileEntries_ok s _ l r₂ h₂
        exact ⟨g₁.trans g₂, List.Forall₂.cons (e₁.mono g₂) e₂⟩

theorem compileActions_ok (s : Schema) : ∀ (ns : Tbl) (l : List (EntityUID × ActionSchemaEntry))
    (r : Tbl × List ActionEntry), compileActions s ns l = .ok r →
    Grows ns.nodes r.1.nodes ∧ List.Forall₂ (ActRel s r.1.nodes) r.2 l
  | ns, [], r, h => by
    simp only [compileActions, Except.ok.injEq] at h
    subst h
    exact ⟨Grows.refl _, List.Forall₂.nil⟩
  | ns, (u, a) :: l, r, h => by
    simp only [compileActions, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r₁ h₁
      split at h
      · cases h
      · rename_i r₂ h₂
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨g₁, e₁⟩ := compileAction_ok h₁
        obtain ⟨g₂, e₂⟩ := compileActions_ok s _ l r₂ h₂
        exact ⟨g₁.trans g₂, List.Forall₂.cons (e₁.mono g₂) e₂⟩

/-- **A schema is non-vacuous iff it has a request environment.** -/
theorem nonVacuous_iff {s : Schema} : NonVacuous s ↔ ∃ env, env ∈ s.environments :=
  ⟨fun h => List.exists_mem_of_ne_nil _ h, fun ⟨_, he⟩ h => by simp [h] at he⟩

/-- **The checks of `compileSchema`.** If `compileSchema s = .ok cs`, then `s` is well formed,
    `s` is non-vacuous, and `cs` is the tables of `s`. -/
theorem compileSchema_eq {s : Schema} {cs : CompiledSchema} (h : compileSchema s = .ok cs) :
    s.validateWellFormed = .ok () ∧ NonVacuous s ∧ compileTables s = .ok cs := by
  simp only [compileSchema, bind, Except.bind, Except.mapError] at h
  split at h
  · cases h
  · rename_i hwf
    split at hwf
    · cases hwf
    · rename_i u hv
      cases u
      by_cases he : s.environments.isEmpty
      · simp [he, throw, throwThe, MonadExceptOf.throw] at h
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨hv, by simpa [NonVacuous, List.isEmpty_iff] using he, h⟩

/-- **A compiled schema is non-vacuous.** If `compileSchema s = .ok cs`, then `s` is
    non-vacuous. -/
theorem compileSchema_nonVacuous {s : Schema} {cs : CompiledSchema}
    (h : compileSchema s = .ok cs) : NonVacuous s :=
  (compileSchema_eq h).2.1

/-- `compileSchema` on a well-formed, non-vacuous schema is `compileTables`. -/
theorem compileSchema_of_nonVacuous {s : Schema} (hwf : s.validateWellFormed = .ok ())
    (hnv : NonVacuous s) : compileSchema s = compileTables s := by
  have he : s.environments.isEmpty = false := by simpa [NonVacuous, List.isEmpty_iff] using hnv
  simp [compileSchema, hwf, he, bind, Except.bind, Except.mapError, pure, Except.pure]

/-- What `compileSchema` returns. -/
theorem compileSchema_ok {s : Schema} {cs : CompiledSchema} (h : compileSchema s = .ok cs) :
    s.validateWellFormed = .ok () ∧
    List.Forall₂ (EntryRel s cs.nodes) cs.ets s.ets.toList ∧
    List.Forall₂ (ActRel s cs.nodes) cs.acts s.acts.toList := by
  obtain ⟨hv, _, h⟩ := compileSchema_eq h
  simp only [compileTables, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r₁ h₁
    split at h
    · cases h
    · rename_i r₂ h₂
      simp only [Except.ok.injEq] at h
      subst h
      obtain ⟨_, e₁⟩ := compileEntries_ok s _ _ _ h₁
      obtain ⟨g₂, e₂⟩ := compileActions_ok s _ _ _ h₂
      exact ⟨hv, forall₂_imp (fun _ _ h => h.mono g₂) e₁, e₂⟩

/-! ### Requests -/

theorem forall₂_any {α β} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ x y, R x y → p x = q y) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → xs.any p = ys.any q
  | _, _, .nil => rfl
  | _, _, .cons hr hs => by simp only [List.any_cons, hpq _ _ hr, forall₂_any hpq hs]

theorem forall₂_all {α β} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ x y, R x y → p x = q y) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → xs.all p = ys.all q
  | _, _, .nil => rfl
  | _, _, .cons hr hs => by simp only [List.all_cons, hpq _ _ hr, forall₂_all hpq hs]

theorem forall₂_find? {α β} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ x y, R x y → p x = q y) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
    (xs.find? p = none ∧ ys.find? q = none) ∨
    ∃ x y, xs.find? p = some x ∧ ys.find? q = some y ∧ R x y
  | _, _, .nil => Or.inl ⟨rfl, rfl⟩
  | a :: _, b :: _, .cons hr hs => by
    simp only [List.find?_cons, hpq _ _ hr]
    cases q b
    · exact forall₂_find? hpq hs
    · exact Or.inr ⟨a, b, rfl, rfl, hr⟩

theorem chk_correct {s : Schema} {cs : CompiledSchema} {i : Nat} {t : CedarType} {v : Value}
    (hd : Den s cs.nodes i t) (hc : Canonical v) : chk cs i v = instanceOfType v t s :=
  checkValue_correct _ _ _ _ hd hd.lt hc

theorem entNodes_any {s : Schema} {cs : CompiledSchema} {is : List Nat} {ts : List EntityType}
    (h : EntNodes s cs.nodes is ts) (u : EntityUID) :
    is.any (chk cs · (.prim (.entityUID u))) = ts.any (fun t => instanceOfEntityType u t s) :=
  forall₂_any (fun _ t hi => by
    rw [chk_correct (Den.entity hi) (by simp [Canonical])]
    simp [instanceOfType]) h

theorem mem_environments_of {s : Schema} {u : EntityUID} {a : ActionSchemaEntry}
    {p r : EntityType} (hu : (u, a) ∈ s.acts.toList) (hp : p ∈ a.appliesToPrincipal.toList)
    (hr : r ∈ a.appliesToResource.toList) :
    ({ ets := s.ets, acts := s.acts,
       reqty := { principal := p, action := u, resource := r, context := a.context } } : TypeEnv)
      ∈ s.environments := by
  simp only [Schema.environments, List.mem_map, List.mem_flatMap, TypeEnv.mk.injEq, true_and,
    exists_eq_right]
  refine ⟨(u, a), hu, ?_⟩
  show { principal := p, action := u, resource := r, context := a.context : RequestType } ∈
    (a.appliesToPrincipal.toList.product a.appliesToResource.toList |>.map
      (λ (principal, resource) => {
        principal, action := u, resource, context := a.context }))
  simp only [List.mem_map, Prod.exists, List.pair_mem_product]
  exact ⟨p, r, ⟨hp, hr⟩, rfl⟩

theorem environments_any (s : Schema) (req : Request) :
    s.environments.any (requestMatchesEnvironment · req) = s.acts.toList.any (fun p =>
      p.1 == req.action &&
      p.2.appliesToPrincipal.toList.any (instanceOfEntityType req.principal · s) &&
      p.2.appliesToResource.toList.any (instanceOfEntityType req.resource · s) &&
      instanceOfType (.record req.context) (.record p.2.context) s) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, requestMatchesEnvironment,
    instanceOfRequestType]
  constructor
  · rintro ⟨env, henv, ⟨⟨hp, ha⟩, hr⟩, hc⟩
    obtain ⟨hets, hacts, entry, hmem, hpm, hrm, hctx⟩ := Cedar.Thm.mem_environments henv
    have hs : env.schema = s := by simp [TypeEnv.schema, hets, hacts]
    rw [hs] at hp hr hc
    refine ⟨(env.reqty.action, entry), hmem, ⟨⟨⟨ha.symm, ?_⟩, ?_⟩, hctx ▸ hc⟩⟩
    · exact ⟨_, (Set.mem_elts_iff_mem_set _ _).mpr hpm, hp⟩
    · exact ⟨_, (Set.mem_elts_iff_mem_set _ _).mpr hrm, hr⟩
  · rintro ⟨⟨u, a⟩, hu, ⟨⟨hua, ⟨p, hp, hpi⟩⟩, ⟨r, hr, hri⟩⟩, hc⟩
    simp only at hua hc
    exact ⟨_, mem_environments_of hu hp hr, ⟨⟨hpi, hua.symm⟩, hri⟩, hc⟩

/-- The request check is Cedar's `validateRequest`. -/
theorem checkRequest_iff {s : Schema} {cs : CompiledSchema} {req : Request}
    (hcs : compileSchema s = .ok cs) (hc : Canonical (.record req.context)) :
    checkRequest cs req = true ↔ validateRequest s req = .ok () := by
  obtain ⟨_, _, hacts⟩ := compileSchema_ok hcs
  have h₁ : checkRequest cs req = s.acts.toList.any (fun p =>
      p.1 == req.action &&
      p.2.appliesToPrincipal.toList.any (instanceOfEntityType req.principal · s) &&
      p.2.appliesToResource.toList.any (instanceOfEntityType req.resource · s) &&
      instanceOfType (.record req.context) (.record p.2.context) s) :=
    forall₂_any (fun x p hr => by
      obtain ⟨hu, _, hp, hr', hctx, -⟩ := hr
      rw [hu, entNodes_any hp, entNodes_any hr', chk_correct hctx hc]) hacts
  rw [h₁, ← environments_any s req]
  simp only [validateRequest]
  split
  · rename_i h; simp only [h]
  · rename_i h; simp only [Bool.not_eq_true] at h; simp [h]

/-! ### Entities -/

theorem map_find?_eq {α β} [BEq α] (m : Map α β) (k : α) :
    m.find? k = (m.toList.find? (fun p => p.1 == k)).map Prod.snd := by
  show (match m.toList.find? (fun p => p.1 == k) with | some (_, v) => some v | _ => none) = _
  cases m.toList.find? (fun p => p.1 == k) <;> rfl

theorem ite_ok {ε} {c : Prop} [Decidable c] {x : Except ε Unit} {e : ε} :
    (if c then x else .error e) = .ok () ↔ c ∧ x = .ok () := by
  by_cases h : c <;> simp [h]

theorem bind_ok {ε} {a b : Except ε Unit} : (a >>= fun _ => b) = .ok () ↔ a = .ok () ∧ b = .ok () := by
  cases a <;> simp [bind, Except.bind]

theorem forM_ok_iff {α ε : Type} (xs : List α) (f : α → Except ε Unit) :
    xs.forM f = .ok () ↔ ∀ x ∈ xs, f x = .ok () :=
  ⟨List.forM_ok_implies_all_ok xs f, List.all_ok_implies_forM_ok xs f⟩

theorem map_isEmpty {α β} [DecidableEq α] [DecidableEq β] (m : Map α β) :
    m.toList.isEmpty = (m == Map.empty) := by
  obtain ⟨l⟩ := m
  cases l <;> simp [Map.toList, Map.empty]

theorem set_toList_inj {α} {a b : Set α} : a.toList = b.toList ↔ a = b := by
  cases a; cases b; simp [Set.toList]

theorem eidOk_entry (e : EntitySchemaEntry) (eid : String) :
    eidOk (eidsOfEntry e) eid = e.isValidEntityEID eid := by
  cases e <;> simp [eidsOfEntry, eidOk, EntitySchemaEntry.isValidEntityEID, Set.contains, Set.toList]

theorem ancestor_ok (s : Schema) (anc : Set EntityType) (a : EntityUID) :
    anc.toList.any (instanceOfEntityType a · s) =
      (anc.contains a.ty && instanceOfEntityType a a.ty s) := by
  rw [Bool.eq_iff_iff]
  simp only [instanceOfEntityType_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    beq_self_eq_true, true_and, Set.contains, Set.toList, List.elem_iff]
  constructor
  · rintro ⟨t, ht, rfl, h⟩; exact ⟨ht, h⟩
  · rintro ⟨ht, h⟩; exact ⟨a.ty, ht, rfl, h⟩

/-- One entity: the entity check is Cedar's `instanceOfSchemaEntry`. -/
theorem checkEntity_iff {s : Schema} {cs : CompiledSchema} {env : TypeEnv}
    (hcs : compileSchema s = .ok cs) (hets : env.ets = s.ets) (hacts : env.acts = s.acts)
    {uid : EntityUID} {d : EntityData}
    (ha : Canonical (.record d.attrs)) (ht : Canonical (.record d.tags)) :
    checkEntity cs uid d = true ↔ instanceOfSchema.instanceOfSchemaEntry env uid d = .ok () := by
  obtain ⟨_, hE, hA⟩ := compileSchema_ok hcs
  have hsch : env.schema = s := by simp [TypeEnv.schema, hets, hacts]
  simp only [checkEntity, instanceOfSchema.instanceOfSchemaEntry, hets, map_find?_eq]
  rcases forall₂_find? (p := (·.ety == uid.ty)) (q := fun p => p.1 == uid.ty)
      (fun x p h => by rw [h.1]) hE with ⟨h₁, h₂⟩ | ⟨x, ⟨ety, e⟩, h₁, h₂, hr⟩
  · -- not an entity type: an action
    rw [h₁, h₂]
    simp only [Option.map_none, instanceOfSchema.instanceOfActionSchemaEntry, ite_ok, hacts,
      map_find?_eq, Bool.and_eq_true, map_isEmpty]
    rcases forall₂_find? (p := (·.uid == uid)) (q := fun p => p.1 == uid)
        (fun x p h => by rw [h.1]) hA with ⟨h₃, h₄⟩ | ⟨y, ⟨u, a⟩, h₃, h₄, hr'⟩
    · simp [h₃, h₄]
    · rw [h₃, h₄]
      simp only [Option.map_some, ite_ok, and_true, hr'.2.1, beq_iff_eq]
      constructor
      · rintro ⟨⟨h₅, h₆⟩, h₇⟩
        exact ⟨h₅, h₆, set_toList_inj.mp h₇⟩
      · rintro ⟨h₅, h₆, h₇⟩
        exact ⟨⟨h₅, h₆⟩, by rw [h₇]⟩
  · rw [h₁, h₂]
    obtain ⟨_, heids, hattrs, hanc, htags⟩ := hr
    simp only [Option.map_some, instanceOfSchema.instanceOfEntitySchemaEntry, ite_ok, and_true,
      hsch, Bool.and_eq_true, heids, eidOk_entry, chk_correct hattrs ha]
    have hanc' : (d.ancestors.toList.all fun a => x.ancestors.any (chk cs · (.prim (.entityUID a)))) =
        d.ancestors.all (fun a => e.ancestors.contains a.ty && instanceOfEntityType a a.ty s) := by
      simp only [Set.all, Set.toList]
      apply List.all_congr rfl
      intro a
      rw [entNodes_any hanc, ancestor_ok]
    rw [hanc']
    simp only [instanceOfSchema.instanceOfEntityTags, hsch]
    revert htags
    cases x.tags <;> cases e.tags? <;>
      simp only [TagsRel, false_implies, map_isEmpty, imp_self, and_assoc]
    rename_i i t
    intro hd
    have hcf : CanonicalFields d.tags.toList := ht.2
    have hT : (d.tags.toList.all fun x => chk cs i x.2) =
        (d.tags.values.all fun x => instanceOfType x t s) := by
      simp only [Map.values, List.all_map]
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      apply forall₂_congr
      intro kv hkv
      simp only [Function.comp_apply]
      rw [chk_correct hd (CanonicalFields_iff.mp hcf kv hkv)]
    rw [hT]

/-- The entity check is Cedar's `entitiesMatchEnvironment`, in any environment
    of the schema, on entities whose attributes and tags are canonical. -/
theorem checkEntities_iff {s : Schema} {cs : CompiledSchema} {env : TypeEnv} {es : Entities}
    (hcs : compileSchema s = .ok cs) (henv : env ∈ s.environments)
    (hes : ∀ x ∈ es.toList, Canonical (.record x.2.attrs) ∧ Canonical (.record x.2.tags)) :
    checkEntities cs es = true ↔ entitiesMatchEnvironment env es = .ok () := by
  obtain ⟨hets, hacts, -⟩ := Cedar.Thm.mem_environments henv
  obtain ⟨_, _, hA⟩ := compileSchema_ok hcs
  have hall : (cs.acts.all fun a => es.contains a.uid) = s.acts.toList.all (fun p => es.contains p.1) :=
    forall₂_all (fun x p h => by rw [h.1]) hA
  simp only [checkEntities, hall, entitiesMatchEnvironment, instanceOfSchema, bind_ok, forM_ok_iff,
    Bool.and_eq_true, List.all_eq_true, hacts]
  apply and_congr
  · apply forall₂_congr
    rintro ⟨u, d⟩ hm
    exact checkEntity_iff hcs hets hacts (hes _ hm).1 (hes _ hm).2
  · apply forall₂_congr
    rintro ⟨u, a⟩ _
    simp only [instanceOfSchema.actionExists, ite_ok, and_true]

/-- Canonical inputs have canonical entity attributes and tags. -/
theorem entities_canonical {es : Entities} (hc : Cedarc.Compiler.EsCanonical es)
    (hwf : es.WellFormed) :
    ∀ x ∈ es.toList, Canonical (.record x.2.attrs) ∧ Canonical (.record x.2.tags) := by
  rintro ⟨u, d⟩ hm
  exact hc u d ((Map.in_list_iff_find?_some hwf).mp hm)

/-- Inputs the two checks accept are an instance of an environment of the
    schema: the hypothesis of `authorization_correct`. -/
theorem checked_instance {s : Schema} {cs : CompiledSchema} {req : Request} {es : Entities}
    (hcs : compileSchema s = .ok cs) (hreq : checkRequest cs req = true)
    (hent : checkEntities cs es = true) (hin : Cedarc.Compiler.InputsCanonical req es) :
    ∃ env ∈ s.environments, Cedar.Thm.InstanceOfWellFormedEnvironment req es env := by
  obtain ⟨hwf, _, _⟩ := compileSchema_ok hcs
  have hes := entities_canonical hin.2.1 hin.2.2
  apply Cedar.Thm.request_and_entities_validate_implies_instance_of_wf_schema s req es hwf
  · exact (checkRequest_iff hcs hin.1).mp hreq
  · exact List.all_ok_implies_forM_ok _ _ fun env henv => (checkEntities_iff hcs henv hes).mp hent

end Cedarc.Schema.Thm
