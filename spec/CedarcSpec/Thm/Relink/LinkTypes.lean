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
  CedarcSpec.Thm.Relink.LinkTypes — `decodeLinkTypes` reads back the link types
  section that `Wire.encodeLinkTypes` writes (`decodeLinkTypes_encode`).

  For template `j`, the decoder returns its slot ids, and signatures that are,
  as a set, the template's `linkTypes`. The encoder sorts the encoded
  signatures with `List.mergeSort` on `Wire.bytesLe` and drops adjacent
  duplicates, so they are strictly increasing (`dedupAdj_strict`), which the
  decoder checks; membership is kept (`List.mem_mergeSort`, `mem_dedupAdj`). A
  signature decodes to the types it encodes (`name_reads`, `decName_encName`), so
  encodings of two signatures are equal only if the signatures are
  (`sig_inj`).
-/
module

public import CedarcSpec.Exec.Relink
public import CedarcSpec.Exec.Template
public import CedarcSpec.Thm.Read
import all CedarcSpec.Exec.Relink
import all CedarcSpec.Exec.Template
import all CedarcSpec.Exec.Read
import all CedarcSpec.Thm.Read
import all CedarcSpec.Exec.SchemaCheck
import all CedarcSpec.Exec.SchemaDecode
import all CedarcSpec.Thm.SchemaDecode.RoundTrip
import all CedarxSpec.Exec.Wire
import all CedarxSpec.Exec.Bytes
import all CedarcSpec.Thm.Relink.Shift
import all CedarcSpec.Thm.Relink.Split
import CedarxSpec.Thm.VM.ByteLemmas
import CedarxSpec.Thm.VM.NameEnc

namespace Cedarc.Proof
open Cedar.Spec Cedarx.Packed Cedarc.Read Cedarc.Schema

/-! ### The order on bytes -/

public theorem u8_cases (a b : UInt8) : a < b ∨ b < a ∨ a = b := by
  rcases Nat.lt_trichotomy a.toNat b.toNat with h | h | h
  · exact .inl (UInt8.lt_iff_toNat_lt.2 h)
  · exact .inr (.inr (UInt8.toNat_inj.1 h))
  · exact .inr (.inl (UInt8.lt_iff_toNat_lt.2 h))

public theorem u8_lt_trans {a b c : UInt8} (h₁ : a < b) (h₂ : b < c) : a < c := by
  rw [UInt8.lt_iff_toNat_lt] at *; omega

public theorem u8_lt_asymm {a b : UInt8} (h₁ : a < b) (h₂ : b < a) : False := by
  rw [UInt8.lt_iff_toNat_lt] at *; omega

public theorem u8_lt_irrefl {a : UInt8} (h : a < a) : False := by
  rw [UInt8.lt_iff_toNat_lt] at *; omega

public theorem bytesLe_total : ∀ (x y : List UInt8), (Wire.bytesLe x y || Wire.bytesLe y x) = true
  | [], _ => by simp [Wire.bytesLe]
  | _ :: _, [] => by simp [Wire.bytesLe]
  | a :: as, b :: bs => by
    simp only [Wire.bytesLe]
    rcases u8_cases a b with h | h | rfl
    · simp [h]
    · simp [h]
    · have := bytesLe_total as bs
      simp only [Bool.or_eq_true] at this
      rcases this with h | h <;> simp [h]

public theorem bytesLe_trans : ∀ (x y z : List UInt8), Wire.bytesLe x y = true → Wire.bytesLe y z = true →
    Wire.bytesLe x z = true
  | [], _, _, _, _ => by simp [Wire.bytesLe]
  | _ :: _, [], _, h, _ => by simp [Wire.bytesLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [Wire.bytesLe] at h
  | a :: as, b :: bs, c :: cs, h₁, h₂ => by
    simp only [Wire.bytesLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      at h₁ h₂ ⊢
    rcases h₁ with h₁ | ⟨rfl, h₁⟩ <;> rcases h₂ with h₂ | ⟨rfl, h₂⟩
    · exact .inl (u8_lt_trans h₁ h₂)
    · exact .inl h₁
    · exact .inl h₂
    · exact .inr ⟨rfl, bytesLe_trans as bs cs h₁ h₂⟩

public theorem bytesLe_antisymm : ∀ (x y : List UInt8), Wire.bytesLe x y = true → Wire.bytesLe y x = true →
    x = y
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [Wire.bytesLe] at h
  | _ :: _, [], h, _ => by simp [Wire.bytesLe] at h
  | a :: as, b :: bs, h₁, h₂ => by
    simp only [Wire.bytesLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      at h₁ h₂
    rcases h₁ with h₁ | ⟨rfl, h₁⟩ <;> rcases h₂ with h₂ | ⟨h₂e, h₂⟩
    · exact (u8_lt_asymm h₁ h₂).elim
    · subst h₂e; exact (u8_lt_irrefl h₁).elim
    · exact (u8_lt_irrefl h₂).elim
    · rw [bytesLe_antisymm as bs h₁ h₂]

/-! ### Sorted and deduplicated -/

/-- Each byte string is strictly above the one before it, the first above
    `prev`. -/
def StrictFrom : Option (List UInt8) → List (List UInt8) → Prop
  | _, [] => True
  | none, x :: xs => StrictFrom (some x) xs
  | some p, x :: xs => Wire.bytesLe x p = false ∧ StrictFrom (some x) xs

theorem mem_dedupAdj : ∀ (l : List (List UInt8)) (x : List UInt8), x ∈ Wire.dedupAdj l ↔ x ∈ l
  | a :: b :: r, x => by
    simp only [Wire.dedupAdj]
    split
    · rename_i h
      rw [mem_dedupAdj (b :: r) x]
      have : a = b := by simpa using h
      subst this
      simp
    · simp only [List.mem_cons]
      rw [mem_dedupAdj (b :: r) x]
      simp
  | [a], x => by simp [Wire.dedupAdj]
  | [], x => by simp [Wire.dedupAdj]

theorem dedupAdj_some : ∀ (l : List (List UInt8)) (p : List UInt8),
    l.Pairwise (fun a b => Wire.bytesLe a b = true) →
    (∀ x ∈ l, Wire.bytesLe p x = true ∧ Wire.bytesLe x p = false) →
    StrictFrom (some p) (Wire.dedupAdj l)
  | [], _, _, _ => by simp [Wire.dedupAdj, StrictFrom]
  | [a], p, _, h => by
    simp only [Wire.dedupAdj, StrictFrom, and_true]
    exact (h a (by simp)).2
  | a :: b :: r, p, hs, h => by
    simp only [Wire.dedupAdj]
    split
    · exact dedupAdj_some (b :: r) p (List.pairwise_cons.1 hs).2
        (fun x hx => h x (List.mem_cons_of_mem _ hx))
    · rename_i hab
      have hab : a ≠ b := by simpa using hab
      refine ⟨(h a (by simp)).2, dedupAdj_some (b :: r) a (List.pairwise_cons.1 hs).2 ?_⟩
      intro x hx
      have hax : Wire.bytesLe a x = true := (List.pairwise_cons.1 hs).1 x hx
      refine ⟨hax, ?_⟩
      cases hxa : Wire.bytesLe x a
      · rfl
      · exfalso
        have hxe := bytesLe_antisymm x a hxa hax
        rcases List.mem_cons.1 hx with hxb | hxr
        · exact hab (hxb ▸ hxe).symm
        · have hab' : Wire.bytesLe a b = true := (List.pairwise_cons.1 hs).1 b (by simp)
          have hbx : Wire.bytesLe b x = true :=
            (List.pairwise_cons.1 (List.pairwise_cons.1 hs).2).1 x hxr
          rw [hxe] at hbx
          exact hab (bytesLe_antisymm a b hab' hbx)

theorem dedupAdj_strict : ∀ (l : List (List UInt8)),
    l.Pairwise (fun a b => Wire.bytesLe a b = true) → StrictFrom none (Wire.dedupAdj l)
  | [], _ => by simp [Wire.dedupAdj, StrictFrom]
  | [a], _ => by simp [Wire.dedupAdj, StrictFrom]
  | a :: b :: r, hs => by
    simp only [Wire.dedupAdj]
    split
    · exact dedupAdj_strict (b :: r) (List.pairwise_cons.1 hs).2
    · rename_i hab
      have hab : a ≠ b := by simpa using hab
      simp only [StrictFrom]
      refine dedupAdj_some (b :: r) a (List.pairwise_cons.1 hs).2 fun x hx => ?_
      have hax : Wire.bytesLe a x = true := (List.pairwise_cons.1 hs).1 x hx
      refine ⟨hax, ?_⟩
      cases hxa : Wire.bytesLe x a
      · rfl
      · exfalso
        have hxe := bytesLe_antisymm x a hxa hax
        rcases List.mem_cons.1 hx with hxb | hxr
        · exact hab (hxb ▸ hxe).symm
        · have hab' : Wire.bytesLe a b = true := (List.pairwise_cons.1 hs).1 b (by simp)
          have hbx : Wire.bytesLe b x = true :=
            (List.pairwise_cons.1 (List.pairwise_cons.1 hs).2).1 x hxr
          rw [hxe] at hbx
          exact hab (bytesLe_antisymm a b hab' hbx)

theorem sorted_strict (l : List (List UInt8)) :
    StrictFrom none (Wire.dedupAdj (l.mergeSort Wire.bytesLe)) :=
  dedupAdj_strict _ (List.pairwise_mergeSort bytesLe_trans bytesLe_total l)

theorem mem_sorted (l : List (List UInt8)) (x : List UInt8) :
    x ∈ Wire.dedupAdj (l.mergeSort Wire.bytesLe) ↔ x ∈ l := by
  rw [mem_dedupAdj, List.mem_mergeSort]

/-! ### The encoder as a fold -/

/-- The bytes of a signature's encoding, sorted and deduplicated. -/
def sortedOf (bs : List ByteArray) : List (List UInt8) :=
  Wire.dedupAdj ((bs.map (·.data.toList)).mergeSort Wire.bytesLe)

/-- One entry of the link types section. -/
def entStep (b : ByteArray) (e : List String × List (List String)) : Except String ByteArray := do
  let b ← e.1.foldlM Wire.str b
  let bs ← e.2.mapM fun tys => tys.foldlM Wire.str ByteArray.empty
  let b ← Wire.u32 b (sortedOf bs).length
  pure ((sortedOf bs).foldl (fun b x => pushBytes b ⟨x.toArray⟩) b)

theorem forIn_push : ∀ (xs : List (List UInt8)) (b : ByteArray),
    (forIn xs b fun x s => (pure (ForInStep.yield (pushBytes s ⟨x.toArray⟩)) :
      Except String (ForInStep ByteArray))) = .ok (xs.foldl (fun b x => pushBytes b ⟨x.toArray⟩) b)
  | [], b => rfl
  | x :: xs, b => by
    rw [List.forIn_cons]
    exact forIn_push xs _

theorem encodeLinkTypes_fold (es : List (List String × List (List String))) :
    Wire.encodeLinkTypes es = (do
      let b ← Wire.u32 ByteArray.empty es.length
      es.foldlM entStep b) := by
  unfold Wire.encodeLinkTypes
  cases Wire.u32 ByteArray.empty es.length with
  | error e => rfl
  | ok b0 =>
    rw [ok_bind, ok_bind]
    dsimp only
    rw [forIn_foldlM entStep _ ?hg]
    · cases es.foldlM entStep b0 <;> rfl
    case hg =>
      intro x s
      obtain ⟨slots, sigs⟩ := x
      dsimp only
      rw [forIn_foldlM (fun (b : ByteArray) (s : String) => Wire.str b s) _ ?hg2]
      case hg2 =>
        intro a s
        cases Wire.str s a <;> rfl
      simp only [entStep, sortedOf]
      cases slots.foldlM (fun (b : ByteArray) (s : String) => Wire.str b s) s with
      | error e => rfl
      | ok c =>
        rw [ok_bind, ok_bind]
        cases sigs.mapM (fun tys => List.foldlM Wire.str ByteArray.empty tys) with
        | error e => rfl
        | ok bs =>
          rw [ok_bind, ok_bind]
          cases Wire.u32 c (Wire.dedupAdj ((List.map (fun x => x.data.toList) bs).mergeSort
            Wire.bytesLe)).length with
          | error e => rfl
          | ok d =>
            rw [ok_bind, ok_bind, forIn_push]
            rfl

/-! ### Reading the signatures -/

/-- An entity type, as a signature holds it. -/
def wname (b : ByteArray) (n : Name) : Except String ByteArray := wstr b (encName n)

theorem witems_shift : ∀ (tys : List Name) (X b : ByteArray),
    witems wname (X ++ b) tys = (X ++ ·) <$> witems wname b tys
  | [], X, b => rfl
  | t :: tys, X, b => by
    simp only [witems, wname, ← wire_str, str_shift, Bind.bind, bind_map_except, map_bind_except]
    congr 1; funext a; exact witems_shift tys X a

theorem foldlM_str_map : ∀ (tys : List Name) (b : ByteArray),
    (tys.map encName).foldlM Wire.str b = witems wname b tys
  | [], b => rfl
  | t :: tys, b => by
    simp only [List.map_cons, List.foldlM_cons, witems, wname, wire_str]
    cases wstr b (encName t) with
    | error e => rfl
    | ok c => exact foldlM_str_map tys c

theorem extract_ext {b c B : ByteArray} (h : Ext (pushBytes b c) B) :
    B.extract b.size (pushBytes b c).size = c := by
  have := bytes_ext h
  simp only [StateT.run, bytes] at this
  split at this
  · simp only [Except.ok.injEq, Prod.mk.injEq] at this
    rw [size_pushBytes]; exact this.1
  · cases this

theorem foldl_push_ext : ∀ (xs : List (List UInt8)) (b : ByteArray),
    Ext b (xs.foldl (fun b x => pushBytes b ⟨x.toArray⟩) b)
  | [], b => Ext.refl b
  | _ :: xs, _ => (Ext.pushBytes _ _).trans (foldl_push_ext xs _)

theorem sig_inj {Y Z : List Name} {c : ByteArray} (hY : witems wname ByteArray.empty Y = .ok c)
    (hZ : witems wname ByteArray.empty Z = .ok c) (hl : Y.length = Z.length) : Y = Z := by
  have hn : ∀ n ∈ Y, Reads wname rdName n := fun n _ => name_reads n
  have hn' : ∀ n ∈ Z, Reads wname rdName n := fun n _ => name_reads n
  have h1 := items_step hn hY (Ext.refl c)
  have h2 := items_step hn' hZ (Ext.refl c)
  rw [hl, h2] at h1
  injection h1 with h1
  injection h1 with h1
  exact h1.symm

theorem sigs_read (k : Nat) : ∀ (xs : List (List UInt8)) (prev : Option (List UInt8)) (b B : ByteArray),
    (∀ x ∈ xs, ∃ tys : List Name, tys.length = k ∧ witems wname ByteArray.empty tys = .ok ⟨x.toArray⟩) →
    StrictFrom prev xs →
    Ext (xs.foldl (fun b x => pushBytes b ⟨x.toArray⟩) b) B →
    ∃ ys, (rdSigs B k xs.length prev).run b.size =
        .ok (ys, (xs.foldl (fun b x => pushBytes b ⟨x.toArray⟩) b).size) ∧
      List.Forall₂ (fun x tys => tys.length = k ∧
        witems wname ByteArray.empty tys = .ok ⟨x.toArray⟩) xs ys
  | [], prev, b, B, _, _, _ => ⟨[], rfl, .nil⟩
  | x :: xs, prev, b, B, hx, hs, hB => by
    obtain ⟨tys, hk, htys⟩ := hx x List.mem_cons_self
    have hw : witems wname b tys = .ok (pushBytes b ⟨x.toArray⟩) := by
      have := witems_shift tys b ByteArray.empty
      rw [ByteArray.append_empty, htys] at this
      exact this
    have hB' : Ext (pushBytes b ⟨x.toArray⟩) B := (foldl_push_ext xs _).trans hB
    have hn : ∀ n ∈ tys, Reads wname rdName n := fun n _ => name_reads n
    have hread := items_step hn hw hB'
    rw [hk] at hread
    have hcur : (B.extract b.size (pushBytes b ⟨x.toArray⟩).size).data.toList = x := by
      rw [extract_ext hB']
    have hs' : StrictFrom (some x) xs := by
      cases prev with
      | none => exact hs
      | some p => exact hs.2
    obtain ⟨ys, hys, hF⟩ := sigs_read k xs (some x) _ B (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      hs' hB
    refine ⟨tys :: ys, ?_, .cons ⟨hk, htys⟩ hF⟩
    simp only [List.length_cons, rdSigs]
    rw [run_bind_ok (run_get _), run_bind_ok hread, run_bind_ok (run_get _)]
    rw [hcur]
    cases prev with
    | none =>
      rw [run_bind_ok hys]
      rfl
    | some p =>
      dsimp only
      rw [hs.1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [run_bind_ok hys]
      rfl

/-! ### Reading the entries -/

theorem mapM_mem_left {α β : Type} {f : α → Except String β} :
    ∀ {l : List α} {bs : List β}, l.mapM f = .ok bs → ∀ x ∈ l, ∃ y ∈ bs, f x = .ok y
  | [], _, _, x, hx => by simp at hx
  | a :: l, bs, h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨bs', hbs, h⟩ := bind_ok h
    cases h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, List.mem_cons_self, hb⟩
    · obtain ⟨y, hy, hfy⟩ := mapM_mem_left hbs x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

theorem mapM_mem_right {α β : Type} {f : α → Except String β} :
    ∀ {l : List α} {bs : List β}, l.mapM f = .ok bs → ∀ y ∈ bs, ∃ x ∈ l, f x = .ok y
  | [], bs, h, y, hy => by cases h; simp at hy
  | a :: l, bs, h, y, hy => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨bs', hbs, h⟩ := bind_ok h
    cases h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨x, hx, hfx⟩ := mapM_mem_right hbs y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem forall₂_mem_right' {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {x : α}, x ∈ xs → ∃ y ∈ ys, R x y
  | [], [], .nil, _, h => by simp at h
  | a :: xs, b :: ys, .cons hab hr, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨b, by simp, hab⟩
    · obtain ⟨y, hy, hxy⟩ := forall₂_mem_right' hr h
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem ba_toList (ba : ByteArray) : (⟨ba.data.toList.toArray⟩ : ByteArray) = ba := by
  apply ByteArray.ext; simp

/-- What an entry of the section needs: its slot count is the template's, and
    each signature is the encoding of that many types. -/
def EntryOf (t : RawTemplate) (e : List String × List (List String)) : Prop :=
  testCount t.ptest + testCount t.rtest = e.1.length ∧
    ∀ sig ∈ e.2, ∃ tys : List Name, sig = tys.map encName ∧ tys.length = e.1.length

/-- What an entry decodes to: the slot ids, and the signatures whose encodings
    are those of the entry. -/
def DecodedOf (e : List String × List (List String)) (d : List SlotID × List (List EntityType)) :
    Prop :=
  d.1 = e.1 ∧ ∀ Y : List Name, Y ∈ d.2 ↔ Y.map encName ∈ e.2

theorem entStep_ext {b c : ByteArray} {e : List String × List (List String)}
    (h : entStep b e = .ok c) : Ext b c := by
  simp only [entStep] at h
  obtain ⟨b1, h1, h⟩ := bind_ok h
  obtain ⟨bs, -, h⟩ := bind_ok h
  obtain ⟨b2, h2, h⟩ := bind_ok h
  cases h
  rw [foldlM_witems, wire_str] at h1
  rw [wire_u32] at h2
  exact (items_ext (fun s _ => str_reads s) h1).trans ((wu32_ext h2).trans (foldl_push_ext _ _))

theorem entry_read {t : RawTemplate} {e : List String × List (List String)} {b c B : ByteArray}
    (he : EntryOf t e) (h : entStep b e = .ok c) (hB : Ext c B) :
    ∃ d, (rdTypesEntry B t).run b.size = .ok (d, c.size) ∧ DecodedOf e d := by
  obtain ⟨slots, sigs⟩ := e
  obtain ⟨hk, hsig⟩ := he
  dsimp only at hk hsig
  simp only [entStep] at h
  obtain ⟨b1, h1, h⟩ := bind_ok h
  obtain ⟨bs, hbs, h⟩ := bind_ok h
  obtain ⟨b2, h2, h⟩ := bind_ok h
  cases h
  rw [foldlM_witems, wire_str] at h1
  rw [wire_u32] at h2
  have hs : ∀ s ∈ slots, Reads wstr str s := fun s _ => str_reads s
  have e2 := wu32_ext h2
  have e3 := foldl_push_ext (sortedOf bs) b2
  have hsrc : ∀ x ∈ sortedOf bs, ∃ ba ∈ bs, ba.data.toList = x ∧ ∃ tys : List Name,
      tys.map encName ∈ sigs ∧ tys.length = slots.length ∧ witems wname ByteArray.empty tys = .ok ba := by
    intro x hx
    rw [sortedOf, mem_sorted] at hx
    obtain ⟨ba, hba, rfl⟩ := List.mem_map.1 hx
    obtain ⟨sig, hsg, hsb⟩ := mapM_mem_right hbs ba hba
    obtain ⟨tys, rfl, hl⟩ := hsig sig hsg
    refine ⟨ba, hba, rfl, tys, hsg, hl, ?_⟩
    rw [← foldlM_str_map]; exact hsb
  have hx : ∀ x ∈ sortedOf bs, ∃ tys : List Name, tys.length = slots.length ∧
      witems wname ByteArray.empty tys = .ok ⟨x.toArray⟩ := by
    intro x hx
    obtain ⟨ba, -, rfl, tys, -, hl, hw⟩ := hsrc x hx
    exact ⟨tys, hl, by rw [ba_toList]; exact hw⟩
  obtain ⟨ys, hys, hF⟩ := sigs_read slots.length (sortedOf bs) none b2 B hx
    (sorted_strict _) hB
  refine ⟨(slots, ys), ?_, rfl, fun Y => ⟨fun hY => ?_, fun hY => ?_⟩⟩
  · simp only [rdTypesEntry]
    rw [hk, run_bind_ok (items_step hs h1 (e2.trans (e3.trans hB))),
      run_bind_ok ((u32_reads _).step h2 (e3.trans hB)), run_bind_ok hys]
    rfl
  · obtain ⟨x, hx', hlY, hwY⟩ := forall₂_mem_left' hF hY
    obtain ⟨ba, -, rfl, tys, hsg, hl, hw⟩ := hsrc x hx'
    rw [ba_toList] at hwY
    rw [sig_inj hwY hw (by rw [hlY, hl])]
    exact hsg
  · obtain ⟨ba, hba, hsb⟩ := mapM_mem_left hbs _ hY
    rw [foldlM_str_map] at hsb
    have hxs : ba.data.toList ∈ sortedOf bs := by
      rw [sortedOf, mem_sorted]; exact List.mem_map_of_mem hba
    obtain ⟨Z, hZ, hlZ, hwZ⟩ := forall₂_mem_right' hF hxs
    rw [ba_toList] at hwZ
    obtain ⟨tys, htys, hl⟩ := hsig _ hY
    have hlY : Y.length = slots.length := by
      rw [← hl, ← List.length_map (f := encName), htys, List.length_map]
    rw [← sig_inj hwZ hsb (by rw [hlZ, hlY])]
    exact hZ

theorem foldlM_entStep_ext : ∀ (es : List (List String × List (List String))) (b c : ByteArray),
    es.foldlM entStep b = .ok c → Ext b c
  | [], b, c, h => by cases h; exact Ext.refl _
  | e :: es, b, c, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨c1, h1, h⟩ := bind_ok h
    exact (entStep_ext h1).trans (foldlM_entStep_ext es c1 c h)

theorem entries_read : ∀ {ts : List RawTemplate} {es : List (List String × List (List String))},
    List.Forall₂ EntryOf ts es → ∀ {b c B : ByteArray}, es.foldlM entStep b = .ok c → Ext c B →
    ∃ lt, (ts.mapM (rdTypesEntry B)).run b.size = .ok (lt, c.size) ∧ List.Forall₂ DecodedOf es lt
  | [], [], .nil, b, c, B, h, _ => by cases h; exact ⟨[], rfl, .nil⟩
  | t :: ts, e :: es, .cons he hr, b, c, B, h, hB => by
    rw [List.foldlM_cons] at h
    obtain ⟨c1, h1, h⟩ := bind_ok h
    have hext : Ext c1 c := foldlM_entStep_ext es c1 c h
    obtain ⟨d, hd, hD⟩ := entry_read he h1 (hext.trans hB)
    obtain ⟨lt, hlt, hF⟩ := entries_read hr h hB
    refine ⟨d :: lt, ?_, .cons hD hF⟩
    rw [List.mapM_cons, run_bind_ok hd, run_bind_ok hlt]
    rfl

theorem decodeLinkTypes_gen {es : List (List String × List (List String))} {ltb : ByteArray}
    {ts : List RawTemplate} (henc : Wire.encodeLinkTypes es = .ok ltb)
    (hrel : List.Forall₂ EntryOf ts es) :
    ∃ lt, decodeLinkTypes ltb ts = .ok lt ∧ List.Forall₂ DecodedOf es lt := by
  rw [encodeLinkTypes_fold, wire_u32] at henc
  obtain ⟨b0, h0, h⟩ := bind_ok henc
  obtain ⟨lt, hlt, hF⟩ := entries_read hrel h (Ext.refl _)
  refine ⟨lt, ?_, hF⟩
  have hu := (u32_reads _).step h0 (foldlM_entStep_ext es b0 ltb h)
  have hlen : es.length = ts.length := (forall₂_length hrel).symm
  have hend : (atEnd ltb).run ltb.size = .ok ((), ltb.size) := by simp [atEnd, StateT.run]
  unfold decodeLinkTypes
  show Prod.fst <$> (StateT.run _ 0) = _
  rw [run_zero, run_bind_ok hu]
  simp only [hlen, beq_self_eq_true, ↓reduceIte]
  rw [run_bind_ok hlt, run_bind_ok hend]
  rfl

/-! ### The link types of the templates -/

theorem mapM_option_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = some ys → ys.length = l.length
  | [], ys, h => by cases h; rfl
  | a :: l, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, bs, hbs, rfl⟩ := h
    simp [mapM_option_length hbs]

theorem linkTypes_length {t : Template} {schema : Cedar.Validation.Schema} {Y : List EntityType}
    (h : Y ∈ linkTypes t schema) : Y.length = (slotIds t).length := by
  unfold linkTypes linkTypesWith at h
  obtain ⟨σ, -, hσ⟩ := List.mem_filterMap.1 h
  split at hσ
  · exact mapM_option_length hσ
  · cases hσ

theorem map_encName_inj : ∀ {Y Z : List Name}, Y.map encName = Z.map encName → Y = Z
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | y :: Y, z :: Z, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [encName_inj h.1, map_encName_inj h.2]

/-- `decodeLinkTypes` on the link types section of the templates `tps`
    (`linkTypesSection`), with the templates `ts` of the links section: for
    each template, its slot ids, and signatures that are, as a set, its
    `linkTypes`. -/
public theorem decodeLinkTypes_encode {tps : List (TemplateID × Template)} {schema : Cedar.Validation.Schema}
    {ltb : ByteArray} {ts : List RawTemplate}
    (henc : Wire.encodeLinkTypes (tps.map fun x =>
      (slotIds x.2, (linkTypes x.2 schema).map (·.map encName))) = .ok ltb)
    (hts : List.Forall₂ (fun x r => (if r.ptest = .none then 0 else 1) +
      (if r.rtest = .none then 0 else 1) = (slotIds x.2).length) tps ts) :
    ∃ lt, decodeLinkTypes ltb ts = .ok lt ∧ List.Forall₂ (fun x d =>
      d.1 = slotIds x.2 ∧ ∀ Y, Y ∈ d.2 ↔ Y ∈ linkTypes x.2 schema) tps lt := by
  have hrel : ∀ {tps : List (TemplateID × Template)} {ts : List RawTemplate},
      List.Forall₂ (fun x r => (if r.ptest = .none then 0 else 1) +
        (if r.rtest = .none then 0 else 1) = (slotIds x.2).length) tps ts →
      List.Forall₂ EntryOf ts (tps.map fun x =>
        (slotIds x.2, (linkTypes x.2 schema).map (·.map encName))) := by
    intro tps ts h
    induction h with
    | nil => exact .nil
    | cons hxr _ ih =>
      refine .cons ⟨?_, fun sig hsig => ?_⟩ ih
      · rw [testCount_eq, testCount_eq]; exact hxr
      · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hsig
        exact ⟨Y, rfl, linkTypes_length hY⟩
  obtain ⟨lt, hlt, hF⟩ := decodeLinkTypes_gen henc (hrel hts)
  refine ⟨lt, hlt, ?_⟩
  clear hlt henc hts hrel
  induction tps generalizing lt with
  | nil => cases hF; exact .nil
  | cons x tps ih =>
    cases hF with
    | cons hd hr =>
      refine .cons ⟨hd.1, fun Y => ?_⟩ (ih _ hr)
      rw [hd.2 Y]
      constructor
      · intro h
        obtain ⟨Z, hZ, hZY⟩ := List.mem_map.1 h
        rw [← map_encName_inj hZY]; exact hZ
      · intro h; exact List.mem_map_of_mem h

end Cedarc.Proof
