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
  CedarxSpec.Thm.VM.ValCorrCopy — the VM's value builders produce refs
  related by `VCorr` to the Cedar values they stand for.

  Every builder lemma assumes only that the arena it produces has `UInt32`
  offsets, which is what `Fits` gives in the simulation (Thm/VM/SimFrame.lean).
  An up-front bound on the bytes a builder might append is not available there:
  `ensureRef` on a bool, `dedupRefs`, and keys dropped by `keepFirst` append
  less than the worst case. The `_extends` lemmas say each builder only appends,
  with no bound at all.

  * `ensureRef_vcorr`, `collectRefsP_vcorr`: materializing stack cells related by
    `CellCorr` gives refs holding the same values, in stack order.
  * `dedupRefs_vcorr`, `mkSet_vcorr` (`mkset_`): at the VM's fuel
    `a.size * a.size + 1`, `dedupRefs` keeps one ref per distinct value and
    `pushSet` then holds `Set.make vs`. The values must be `Canonical`, because
    duplicates are found with `refEq` (`refEq_vcorr_vmFuel`).
  * `buildRecFieldsP_vcorr`, `mkRec_vcorr` (`mkrec_`): `toPInstr` compiles
    `.mkRecord keys` to `.mkrec_ (keepFirst [] keys)`, which replaces every
    repeated key by `none`; `buildRecFieldsP` drops the cell under a `none` key.
    So the VM keeps the first binding of each key (`firstBinds`), as `Map.make`
    does (`Map.make_find?_eq_list_find?`), and `pushRec` holds
    `Map.make (keys.zip vs)`. No condition on the keys is needed.
  * `copyValue_vcorr`, `copyValue_vcorr_sq`: `copyValue` succeeds with fuel
    `need v + 1` and the copy holds `v`. `VCorr` only bounds element refs by
    their container's ref, which gives the quadratic `src.size * src.size + 1`
    (`copyValue_vcorr_sq`); that is the fuel the VM passes (`go` in
    Exec/VM.lean, `step` in Semantics/PackedSem.lean).
-/
module

public import CedarxSpec.Thm.VM.ValCorrEq
public import CedarxSpec.Exec.Load
import all CedarxSpec.Thm.VM.ValCorrEq
import all CedarxSpec.Thm.VM.ValCorrBasic
import CedarxSpec.Thm.VM.NameEnc
import all CedarxSpec.Thm.VM.ValCorr
import all CedarxSpec.Thm.VM.ArenaWF
import all CedarxSpec.Thm.VM.ByteLemmas
import all CedarxSpec.Exec.Arena
import all CedarxSpec.Exec.Bytes
import all CedarxSpec.Exec.VM
import all CedarxSpec.Exec.Load
import all Cedar.Data.List
import all Cedar.Thm.Data.List.Canonical

namespace Cedarx.Packed

open Cedar.Spec
open Cedar.Data

/-! ### Stack cells -/

theorem ListRel.reverse {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListRel R xs ys → ListRel R xs.reverse ys.reverse
  | [], [], _ => by simp [ListRel]
  | x :: xs, y :: ys, h => by
    simp only [ListRel] at h
    simp only [List.reverse_cons]
    exact ListRel.append (ListRel.reverse h.2) (by simp [ListRel, h.1])
  | [], _ :: _, h => by simp only [ListRel] at h
  | _ :: _, [], h => by simp only [ListRel] at h

/-- Stack cells `start, start+1, …` hold the values `vs` in order. -/
public def CellsCorr (a : Arena) (tags : ByteArray) (pays : Array UInt64) :
    Nat → List Value → Prop
  | _, [] => True
  | start, v :: vs =>
    CellCorr a v (tags.get! start) (pays[start]!) ∧ CellsCorr a tags pays (start + 1) vs

public theorem CellCorr.extend {a a' : Arena} (he : Extends a a') {v : Value} {t : UInt8} {p : UInt64}
    (h : CellCorr a v t p) : CellCorr a' v t p := by
  rcases v with ⟨q⟩ | _ | _ | ⟨x⟩
  · cases q
    · simpa [CellCorr] using h
    · simpa [CellCorr] using h
    all_goals (simp only [CellCorr] at h ⊢; exact ⟨h.1, VCorr.extend he _ _ h.2⟩)
  · simp only [CellCorr] at h ⊢; exact ⟨h.1, VCorr.extend he _ _ h.2⟩
  · simp only [CellCorr] at h ⊢; exact ⟨h.1, VCorr.extend he _ _ h.2⟩
  · cases x
    case ipaddr => simp only [CellCorr] at h ⊢; exact ⟨h.1, VCorr.extend he _ _ h.2⟩
    all_goals simpa [CellCorr] using h

theorem CellsCorr.extend {a a' : Arena} (he : Extends a a') {tags : ByteArray}
    {pays : Array UInt64} : ∀ {start : Nat} {vs : List Value},
      CellsCorr a tags pays start vs → CellsCorr a' tags pays start vs
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨h.1.extend he, CellsCorr.extend he h.2⟩

/-- `ensureRef` only appends. -/
public theorem ensureRef_extends (a : Arena) (t : UInt8) (p : UInt64) :
    Extends a (ensureRef a t p).1 := by
  unfold ensureRef
  split
  · exact pushBool_extends _ _
  · split
    · exact pushNum_extends _ _ _
    · exact Extends.refl a

/-- `ensureRef` materializes a related cell as a ref holding the same value,
    with the cell's tag, if the arena it produces has `UInt32` offsets. -/
public theorem ensureRef_vcorr {a : Arena} {v : Value} {t : UInt8} {p : UInt64}
    (h : CellCorr a v t p) (hsz : (ensureRef a t p).1.size < UInt32.size) :
    VCorr (ensureRef a t p).1 v (ensureRef a t p).2 ∧
    (ensureRef a t p).1.tag (ensureRef a t p).2 = t := by
  by_cases hb : valTag v = TAG_BOOL
  · obtain ⟨b, rfl⟩ := tagOf_bool hb
    simp only [CellCorr] at h
    obtain ⟨rfl, rfl⟩ := h
    have hE : ensureRef a TAG_BOOL (if b then 1 else 0) = a.pushBool b := by cases b <;> rfl
    rw [hE] at hsz ⊢
    have hc := pushBool_corr a b (by simp only [Arena.size, pushBool_size] at hsz; omega)
    exact ⟨hc, hc.tag⟩
  have ht := h.tag
  have e1 : (t == TAG_BOOL) = false := by simp [ht, hb]
  cases hn : isNum (valTag v)
  case true =>
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (isNum_valTag.mp hn)
    have hp := h.num hi
    have hE : ensureRef a t p = a.pushNum (valTag v) i := by
      rw [← ht] at hn ⊢
      simp only [ensureRef, e1, hn, hp, Int64.toInt64_toUInt64, Bool.false_eq_true, ite_false,
        ite_true]
    rw [hE] at hsz ⊢
    have hc := pushNum_numOf a hi (by simp only [Arena.size, pushNum_size] at hsz; omega)
    exact ⟨hc, by rw [hc.tag, ht]⟩
  · have hv := h.vcorr hb hn
    have e2 : isNum t = false := by rw [ht]; exact hn
    simp only [ensureRef, e1, e2, Bool.false_eq_true, ite_false]
    exact ⟨hv, by rw [ht, hv.tag]⟩

/-- `collectRefsP` only appends. -/
public theorem collectRefsP_extends (tags : ByteArray) (pays : Array UInt64) :
    ∀ (n : Nat) (a : Arena) (start : Nat) (acc : List Ref),
      Extends a (collectRefsP a tags pays start n acc).1
  | 0, a, _, _ => Extends.refl a
  | n + 1, a, start, acc => by
    simp only [collectRefsP]
    exact Extends.trans (ensureRef_extends _ _ _) (collectRefsP_extends tags pays n _ _ _)

/-- `collectRefsP` materializes `cnt` related cells, in stack order, if the
    arena it produces has `UInt32` offsets. -/
public theorem collectRefsP_vcorr {tags : ByteArray} {pays : Array UInt64} :
    ∀ (vs : List Value) (a : Arena) (start : Nat) (acc : List Ref) (accV : List Value),
      ListRel (VCorr a) accV acc → CellsCorr a tags pays start vs →
      (collectRefsP a tags pays start vs.length acc).1.size < UInt32.size →
      ListRel (VCorr (collectRefsP a tags pays start vs.length acc).1) (accV.reverse ++ vs)
        (collectRefsP a tags pays start vs.length acc).2
  | [], a, start, acc, accV, hacc, _, _ => by
    simp only [List.length_nil, collectRefsP, List.append_nil]
    exact hacc.reverse
  | v :: vs, a, start, acc, accV, hacc, hc, hsz => by
    simp only [List.length_cons] at hsz ⊢
    simp only [collectRefsP] at hsz ⊢
    have hfin := collectRefsP_extends tags pays vs.length
      (ensureRef a (tags.get! start) (pays[start]!)).1 (start + 1)
      ((ensureRef a (tags.get! start) (pays[start]!)).2 :: acc)
    obtain ⟨hv, -⟩ := ensureRef_vcorr hc.1 (Nat.lt_of_le_of_lt hfin.1 hsz)
    have he := ensureRef_extends a (tags.get! start) (pays[start]!)
    generalize ensureRef a (tags.get! start) (pays[start]!) = E at he hv hsz ⊢
    obtain ⟨a₁, r⟩ := E
    simp only at he hv hsz ⊢
    have hacc' : ListRel (VCorr a₁) (v :: accV) (r :: acc) :=
      ⟨hv, hacc.imp (fun x y h => VCorr.extend he x y h)⟩
    simpa using collectRefsP_vcorr vs a₁ (start + 1) (r :: acc) (v :: accV)
      hacc' (hc.2.extend he) hsz

/-! ### `dedupRefs` and `mkset_` -/

theorem nodup_reverse' {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup := by
  rw [List.nodup_iff_pairwise_ne] at h ⊢
  rw [List.pairwise_reverse]
  exact h.imp (fun h e => h e.symm)

theorem seen_vcorr {a : Arena} {fuel : Nat} (hf : a.size * a.size + 1 ≤ fuel) {w : Value} {y : Ref}
    (hw : VCorr a w y) (hcw : Canonical w) :
    ∀ (accV : List Value) (acc : List Ref), ListRel (VCorr a) accV acc →
      (∀ v ∈ accV, Canonical v) →
      ∃ b, dedupRefs.seen fuel a y acc = .ofBool b ∧ (b = true ↔ w ∈ accV)
  | [], [], _, _ => ⟨false, rfl, by simp⟩
  | x :: xs, e :: es, h, hc => by
    simp only [ListRel] at h
    have hr := refEq_vcorr_vmFuel (hc x List.mem_cons_self) hcw h.1 hw hf
    obtain ⟨b, hb, hiff⟩ := seen_vcorr hf hw hcw xs es h.2
      (fun v hv => hc v (List.mem_cons_of_mem _ hv))
    by_cases hxw : x = w
    · refine ⟨true, ?_, by simp [hxw]⟩
      show (match refEq fuel a (a.tag e) e (a.tag y) y with
        | .no => dedupRefs.seen fuel a y es | r => r) = _
      rw [hr]; simp [hxw, FBool.ofBool]
    · refine ⟨b, ?_, ?_⟩
      · show (match refEq fuel a (a.tag e) e (a.tag y) y with
          | .no => dedupRefs.seen fuel a y es | r => r) = _
        rw [hr]; simp [hxw, FBool.ofBool, hb]
      · rw [hiff]; simp only [List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (e | e)
          · exact absurd e.symm hxw
          · exact e
  | [], _ :: _, h, _ => by simp only [ListRel] at h
  | _ :: _, [], h, _ => by simp only [ListRel] at h

theorem dedup_go_vcorr {a : Arena} {fuel : Nat} (hf : a.size * a.size + 1 ≤ fuel) :
    ∀ (vs : List Value) (refs acc : List Ref) (accV : List Value),
      ListRel (VCorr a) vs refs → ListRel (VCorr a) accV acc → accV.Nodup →
      (∀ v ∈ vs, Canonical v) → (∀ v ∈ accV, Canonical v) →
      ∃ refs' ws, dedupRefs.go fuel a refs acc = some refs' ∧ ListRel (VCorr a) ws refs' ∧
        ws.Nodup ∧ (∀ x, x ∈ ws ↔ x ∈ accV ∨ x ∈ vs)
  | [], [], acc, accV, _, hacc, hn, _, _ =>
    ⟨acc.reverse, accV.reverse, rfl, hacc.reverse, nodup_reverse' hn, by simp⟩
  | v :: vs, r :: rs, acc, accV, h, hacc, hn, hc, hca => by
    simp only [ListRel] at h
    obtain ⟨b, hb, hiff⟩ := seen_vcorr hf h.1 (hc v List.mem_cons_self) accV acc hacc hca
    have hc' : ∀ x ∈ vs, Canonical x := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    cases b with
    | false =>
      have hv : v ∉ accV := fun hm => absurd (hiff.mpr hm) (by simp)
      obtain ⟨refs', ws, hgo, hrel, hwn, hmem⟩ := dedup_go_vcorr hf vs rs (r :: acc)
        (v :: accV) h.2 ⟨h.1, hacc⟩ (List.nodup_cons.mpr ⟨hv, hn⟩) hc'
        (fun x hx => by
          rcases List.mem_cons.mp hx with e | e
          · subst e; exact hc x List.mem_cons_self
          · exact hca x e)
      refine ⟨refs', ws, ?_, hrel, hwn, ?_⟩
      · show (match dedupRefs.seen fuel a r acc with
          | .no => dedupRefs.go fuel a rs (r :: acc) | .yes => dedupRefs.go fuel a rs acc
          | .outOfFuel => none) = _
        rw [hb]; exact hgo
      · intro x; rw [hmem]; simp only [List.mem_cons]
        constructor
        · rintro ((e | e) | e)
          · exact Or.inr (Or.inl e)
          · exact Or.inl e
          · exact Or.inr (Or.inr e)
        · rintro (e | e | e)
          · exact Or.inl (Or.inr e)
          · exact Or.inl (Or.inl e)
          · exact Or.inr e
    | true =>
      have hv : v ∈ accV := hiff.mp rfl
      obtain ⟨refs', ws, hgo, hrel, hwn, hmem⟩ := dedup_go_vcorr hf vs rs acc accV
        h.2 hacc hn hc' hca
      refine ⟨refs', ws, ?_, hrel, hwn, ?_⟩
      · show (match dedupRefs.seen fuel a r acc with
          | .no => dedupRefs.go fuel a rs (r :: acc) | .yes => dedupRefs.go fuel a rs acc
          | .outOfFuel => none) = _
        rw [hb]; exact hgo
      · intro x; rw [hmem]; simp only [List.mem_cons]
        constructor
        · rintro (e | e)
          · exact Or.inl e
          · exact Or.inr (Or.inr e)
        · rintro (e | e | e)
          · exact Or.inl e
          · subst e; exact Or.inl hv
          · exact Or.inr e
  | [], _ :: _, _, _, h, _, _, _, _ => by simp only [ListRel] at h
  | _ :: _, [], _, _, h, _, _, _, _ => by simp only [ListRel] at h

/-- `dedupRefs` at the VM's fuel keeps one ref per distinct value, in order. -/
public theorem dedupRefs_vcorr {a : Arena} {vs : List Value} {refs : List Ref} {fuel : Nat}
    (hrel : ListRel (VCorr a) vs refs) (hc : ∀ v ∈ vs, Canonical v)
    (hf : a.size * a.size + 1 ≤ fuel) :
    ∃ refs' ws, dedupRefs fuel a refs = some refs' ∧ ListRel (VCorr a) ws refs' ∧
      ws.Nodup ∧ (∀ x, x ∈ ws ↔ x ∈ vs) := by
  obtain ⟨refs', ws, hgo, hr, hn, hmem⟩ :=
    dedup_go_vcorr hf vs refs [] [] hrel trivial List.nodup_nil hc (by simp)
  exact ⟨refs', ws, hgo, hr, hn, fun x => by rw [hmem]; simp⟩

theorem canonical_make {vs : List Value} (hc : ∀ v ∈ vs, Canonical v) :
    Canonical (.set (Set.make vs)) := by
  have hwf := Set.make_wf vs
  generalize hm : Set.make vs = s at hwf
  rcases s with ⟨ws⟩
  simp only [Canonical]
  refine ⟨hwf, CanonicalList_iff.mpr ?_⟩
  intro x hx
  have : x ∈ Set.make vs := by rw [hm]; exact (Set.mem_set_iff_mem_mk x ws).mp hx
  exact hc x ((Set.mem_make x vs).mp this)

/-- `mkset_`: after `dedupRefs`, `pushSet` holds `Set.make vs` (canonical) if
    the arena it produces has `UInt32` offsets. -/
public theorem mkSet_vcorr {a : Arena} {vs : List Value} {refs : List Ref} {fuel : Nat}
    (hrel : ListRel (VCorr a) vs refs) (hc : ∀ v ∈ vs, Canonical v)
    (hf : a.size * a.size + 1 ≤ fuel) :
    ∃ refs', dedupRefs fuel a refs = some refs' ∧ Extends a (a.pushSet refs').1 ∧
      ((a.pushSet refs').1.size < UInt32.size →
        VCorr (a.pushSet refs').1 (.set (Set.make vs)) (a.pushSet refs').2) ∧
      Canonical (.set (Set.make vs)) := by
  obtain ⟨refs', ws, hd, hr, hn, hmem⟩ := dedupRefs_vcorr hrel hc hf
  refine ⟨refs', hd, pushSet_extends a refs', fun hsz => ?_, canonical_make hc⟩
  have hmk : ∀ x, x ∈ (Set.make vs).elts ↔ x ∈ ws := by
    intro x; rw [Set.mem_elts_iff_mem_set, Set.mem_make, hmem]
  have hnm : (Set.make vs).elts.Nodup :=
    nodup_of_sortedBy ((Set.wf_iff_sorted _).mp (Set.make_wf vs))
  have hl : ws.length = (Set.make vs).elts.length :=
    nodup_length_eq hn hnm (fun x => (hmk x).symm)
  generalize hm : Set.make vs = s at hmk hnm hl
  rcases s with ⟨us⟩
  exact pushSet_corr_of_rel a refs' ws us
    (by simp only [Arena.size, pushSet_size] at hsz; omega) hr (fun x => hmk x) hl

/-! ### `buildRecFieldsP` and `mkrec_` -/

/-- The bindings of `l` whose key is not in `seen` and does not occur earlier in
    `l`: the bindings `buildRecFieldsP` keeps under `keepFirst seen`. -/
public def firstBinds (seen : List String) : List (String × Value) → List (String × Value)
  | [] => []
  | (k, v) :: l => if seen.contains k then firstBinds seen l else (k, v) :: firstBinds (k :: seen) l

/-- A binding is kept iff its key is not in `seen` and it is the first binding of
    its key in `l`. -/
theorem mem_firstBinds : ∀ (seen : List String) (l : List (String × Value)) (x : String × Value),
    x ∈ firstBinds seen l ↔ x.1 ∉ seen ∧ l.find? (fun p => p.1 == x.1) = some x
  | _, [], x => by simp [firstBinds]
  | seen, (k, v) :: l, x => by
    simp only [firstBinds]
    by_cases hk : k ∈ seen
    · simp only [List.contains_iff_mem.mpr hk, ↓reduceIte]
      rw [mem_firstBinds seen l x]
      by_cases hx : x.1 = k
      · subst hx; simp [hk]
      · rw [List.find?_cons_of_neg (by simpa using Ne.symm hx)]
    · have hk' : seen.contains k = false := by simpa [List.contains_iff_mem] using hk
      simp only [hk', Bool.false_eq_true, ↓reduceIte]
      rw [List.mem_cons, mem_firstBinds (k :: seen) l x]
      by_cases hx : x.1 = k
      · rw [List.find?_cons_of_pos (by simp [hx])]
        obtain ⟨xk, xv⟩ := x
        simp only at hx
        subst hx
        simp only [List.mem_cons, not_true_eq_false, false_and, or_false,
          Option.some.injEq, hk, not_false_eq_true, true_and]
        exact eq_comm
      · rw [List.find?_cons_of_neg (by simpa using Ne.symm hx)]
        simp only [List.mem_cons, hx, false_or]
        constructor
        · rintro (rfl | h)
          · exact absurd rfl hx
          · exact h
        · exact Or.inr

theorem nodup_firstBinds : ∀ (seen : List String) (l : List (String × Value)),
    (firstBinds seen l).Nodup
  | _, [] => List.nodup_nil
  | seen, (k, v) :: l => by
    simp only [firstBinds]
    split
    · exact nodup_firstBinds seen l
    · refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_firstBinds (k :: seen) l⟩
      have := ((mem_firstBinds (k :: seen) l (k, v)).mp hm).1
      simp at this

/-- `Map.make` keeps the first binding of each key. -/
theorem mem_make_iff (l : List (String × Value)) (x : String × Value) :
    x ∈ (Map.make l).toList ↔ l.find? (fun p => p.1 == x.1) = some x := by
  obtain ⟨k, v⟩ := x
  rw [Map.in_list_iff_find?_some (Map.make_wf l), Map.make_find?_eq_list_find?,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨k', v'⟩, hf, rfl⟩
    have := List.find?_some hf
    simp only [beq_iff_eq] at this
    subst this; exact hf
  · intro hf; exact ⟨(k, v), hf, rfl⟩

/-- `buildRecFieldsP` only appends. -/
public theorem buildRecFieldsP_extends (tags : ByteArray) (pays : Array UInt64) :
    ∀ (keys : List (Option String)) (a : Arena) (start : Nat),
      Extends a (buildRecFieldsP a tags pays keys start).1
  | [], a, _ => Extends.refl a
  | none :: ks, a, start => buildRecFieldsP_extends tags pays ks a (start + 1)
  | some k :: ks, a, start => by
    simp only [buildRecFieldsP]
    exact Extends.trans (pushStr_extends _ _)
      (Extends.trans (ensureRef_extends _ _ _) (buildRecFieldsP_extends tags pays ks _ _))

/-- `buildRecFieldsP` on `keepFirst seen keys` relates its fields, in order, to
    the bindings `firstBinds seen (keys.zip vs)`, if the arena it produces has
    `UInt32` offsets. -/
public theorem buildRecFieldsP_vcorr {tags : ByteArray} {pays : Array UInt64} :
    ∀ (keys : List String) (vs : List Value) (seen : List String) (a : Arena) (start : Nat),
      keys.length = vs.length → CellsCorr a tags pays start vs →
      (buildRecFieldsP a tags pays (keepFirst seen keys) start).1.size < UInt32.size →
      ListRel (fun kv f =>
          StrAt (buildRecFieldsP a tags pays (keepFirst seen keys) start).1 f.1 kv.1 ∧
          VCorr (buildRecFieldsP a tags pays (keepFirst seen keys) start).1 kv.2 f.2)
        (firstBinds seen (keys.zip vs)) (buildRecFieldsP a tags pays (keepFirst seen keys) start).2
  | [], [], _, a, start, _, _, _ => by
    simp only [keepFirst, buildRecFieldsP, List.zip_nil_left, firstBinds]
    trivial
  | k :: ks, v :: vs, seen, a, start, hl, hc, hsz => by
    simp only [List.length_cons] at hl
    simp only [keepFirst, List.zip_cons_cons, firstBinds] at hsz ⊢
    by_cases hk : seen.contains k = true
    · simp only [hk, ite_true, buildRecFieldsP] at hsz ⊢
      exact buildRecFieldsP_vcorr ks vs seen a (start + 1) (by omega) hc.2 hsz
    · simp only [hk, Bool.false_eq_true, ite_false, buildRecFieldsP] at hsz ⊢
      have hek := pushStr_extends a k
      have hks := pushStr_size a k
      have hkc := pushStr_corr a k
      generalize a.pushStr k = S at hsz hek hks hkc ⊢
      obtain ⟨a₁, kr⟩ := S
      simp only at hsz hek hks hkc ⊢
      have hev := ensureRef_extends a₁ (tags.get! start) (pays[start]!)
      have hE := ensureRef_vcorr (hc.1.extend hek)
      generalize ensureRef a₁ (tags.get! start) (pays[start]!) = E at hsz hev hE ⊢
      obtain ⟨a₂, vr⟩ := E
      simp only at hsz hev hE ⊢
      have hrec := buildRecFieldsP_vcorr ks vs (k :: seen) a₂ (start + 1) (by omega)
        ((hc.2.extend hek).extend hev)
      have her := buildRecFieldsP_extends tags pays (keepFirst (k :: seen) ks) a₂ (start + 1)
      generalize buildRecFieldsP a₂ tags pays (keepFirst (k :: seen) ks) (start + 1) = B
        at hsz hrec her ⊢
      obtain ⟨a₃, rest⟩ := B
      simp only at hsz hrec her ⊢
      have hrel := hrec hsz
      have h₂ : a₂.size < UInt32.size := Nat.lt_of_le_of_lt her.1 hsz
      have hv := (hE h₂).1
      have h₁ : a₁.size < UInt32.size := Nat.lt_of_le_of_lt hev.1 h₂
      have hk' := hkc (by simp only [Arena.size] at h₁; omega)
      have he₂₃ := Extends.trans hev her
      refine ⟨⟨?_, ?_⟩, hrel⟩
      · simp only [VCorr] at hk'; exact StrAt.extend he₂₃ hk'.2
      · exact VCorr.extend her _ _ hv
  | [], _ :: _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _ => by simp at hl

/-- `mkrec_` as `toPInstr` emits it for `.mkRecord keys`: `buildRecFieldsP` on
    `keepFirst [] keys`, then `pushRec`, holds `Map.make (keys.zip vs)`, which
    keeps the first binding of a repeated key, if the arena `pushRec` produces
    has `UInt32` offsets. The record is canonical when the values are. -/
public theorem mkRec_vcorr {tags : ByteArray} {pays : Array UInt64}
    {a a₁ : Arena} {fs : List (Ref × Ref)} {keys : List String} {vs : List Value} {start : Nat}
    (hl : keys.length = vs.length) (hc : CellsCorr a tags pays start vs)
    (hcv : ∀ v ∈ vs, Canonical v)
    (hB : buildRecFieldsP a tags pays (keepFirst [] keys) start = (a₁, fs))
    (hsz : (a₁.pushRec fs).1.size < UInt32.size) :
    Extends a (a₁.pushRec fs).1 ∧
    VCorr (a₁.pushRec fs).1 (.record (Map.make (keys.zip vs))) (a₁.pushRec fs).2 ∧
    Canonical (.record (Map.make (keys.zip vs))) := by
  have ha₁ : a₁.size < UInt32.size := Nat.lt_of_le_of_lt (pushRec_extends a₁ fs).1 hsz
  have he := buildRecFieldsP_extends tags pays (keepFirst [] keys) a start
  have hb := buildRecFieldsP_vcorr keys vs [] a start hl hc
  rw [hB] at he hb
  simp only at he hb
  have hrel := hb ha₁
  have hcan : Canonical (.record (Map.make (keys.zip vs))) := by
    apply canonical_make_rec
    rintro ⟨k, v⟩ hkv
    exact hcv v (List.of_mem_zip hkv).2
  refine ⟨Extends.trans he (pushRec_extends a₁ fs), ?_, hcan⟩
  have hmem : ∀ x, x ∈ firstBinds [] (keys.zip vs) ↔ x ∈ (Map.make (keys.zip vs)).toList := by
    intro x
    rw [mem_firstBinds, mem_make_iff]
    simp
  have hnm : (Map.make (keys.zip vs)).toList.Nodup :=
    nodup_of_sortedBy (Map.wf_iff_sorted.mp (Map.make_wf (keys.zip vs)))
  have hlm := nodup_length_eq (nodup_firstBinds [] _) hnm hmem
  generalize Map.make (keys.zip vs) = M at hmem hnm hlm ⊢
  rcases M with ⟨kvs'⟩
  simp only [Map.toList_mk_id] at hmem hnm hlm
  apply pushRec_corr a₁ fs kvs' (by simp only [Arena.size, pushRec_size] at hsz; omega)
    (by rw [← hlm]; exact hrel.length_eq.symm)
  · intro f hf
    obtain ⟨_, _, h1, h2⟩ := hrel.mem_right f hf
    have := h1.lt_size
    exact ⟨by omega, h2.lt_size⟩
  · rw [FieldsIn_iff]
    intro kv hkv
    exact hrel.mem_left kv ((hmem kv).mpr hkv)
  · intro f hf
    rw [InFields_iff]
    obtain ⟨kv, hkv, h⟩ := hrel.mem_right f hf
    exact ⟨kv, (hmem kv).mp hkv, h⟩

/-! ### `copyValue` -/

/-- `copyValue` succeeds on `y` with enough fuel, and the copy holds `y` if the
    result arena has `UInt32` offsets. -/
def CopyOk (src : Arena) (y : Value) : Prop :=
  ∀ e d g, VCorr src y e → need y + 1 ≤ g →
    ∃ d' r', copyValue g src e d = some (d', r') ∧ Extends d d' ∧
      (d'.size < UInt32.size → VCorr d' y r')

theorem copySetLoop_spec {src : Arena} {sr : Ref} {vs : List Value}
    (hv : VCorr src (.set (.mk vs)) sr) (IH : ∀ y ∈ vs, CopyOk src y) :
    ∀ k i g d acc, src.setCount sr - i = k →
      (src.setCount sr - i) + 1 + needMax vs ≤ g →
      ∃ d' rs, copySetLoop g src sr (src.setCount sr) i d acc = some (d', acc.reverse ++ rs) ∧
        Extends d d' ∧
        (d'.size < UInt32.size →
          ListRel (fun e r => ∀ y ∈ vs, VCorr src y e → VCorr d' y r)
            ((List.range' i (src.setCount sr - i)).map (src.setElem sr)) rs) := by
  obtain ⟨-, -, hel, -⟩ := hv.set_inv
  intro k
  induction k with
  | zero =>
    intro i g d acc hk hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    refine ⟨d, [], ?_, Extends.refl d, ?_⟩
    · rw [copySetLoop.eq_2]; simp [show i ≥ src.setCount sr by omega]
    · intro _; rw [hk]; simp [ListRel]
  | succ k ih =>
    intro i g d acc hk hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hi : i < src.setCount sr := by omega
    obtain ⟨y, hy, hye⟩ := hel i hi
    have hN : need y ≤ needMax vs := le_needMax hy
    obtain ⟨d₁, r, hc, he₁, hv₁⟩ := IH y hy _ d g hye (by omega)
    have hall : ∀ y' ∈ vs, VCorr src y' (src.setElem sr i) → d₁.size < UInt32.size →
        VCorr d₁ y' r := by
      intro y' hy' hy'e hb
      obtain ⟨d₂, r₂, hc₂, -, hv₂⟩ := IH y' hy' _ d g hy'e
        (by have := le_needMax hy'; omega)
      rw [hc] at hc₂
      cases hc₂; exact hv₂ hb
    have hk' : src.setCount sr - (i + 1) = k := by omega
    obtain ⟨d', rs, hloop, he', hrel⟩ := ih (i + 1) g d₁ (r :: acc) hk' (by omega)
    refine ⟨d', r :: rs, ?_, Extends.trans he₁ he', ?_⟩
    · rw [copySetLoop.eq_2]
      simp only [show ¬ (i ≥ src.setCount sr) by omega, ite_false, hc]
      rw [hloop]; simp
    · intro hb
      have hb₁ : d₁.size < UInt32.size := Nat.lt_of_le_of_lt he'.1 hb
      rw [show src.setCount sr - i = (src.setCount sr - (i + 1)) + 1 by omega, List.range'_succ]
      simp only [List.map_cons]
      exact ⟨fun y' hy' hy'e => VCorr.extend he' _ _ (hall y' hy' hy'e hb₁), hrel hb⟩

theorem copyRecLoop_spec {src : Arena} {sr : Ref} {kvs : List (Attr × Value)}
    (hv : VCorr src (.record (.mk kvs)) sr) (IH : ∀ kv ∈ kvs, CopyOk src kv.2) :
    ∀ k i g d acc, src.recCount sr - i = k →
      (src.recCount sr - i) + 1 + needMaxF kvs ≤ g →
      ∃ d' rs, copyRecLoop g src sr (src.recCount sr) i d acc = some (d', acc.reverse ++ rs) ∧
        Extends d d' ∧
        (d'.size < UInt32.size →
          ListRel (fun f p => ∀ kv ∈ kvs, StrAt src f.1 kv.1 → VCorr src kv.2 f.2 →
              StrAt d' p.1 kv.1 ∧ VCorr d' kv.2 p.2)
            ((List.range' i (src.recCount sr - i)).map (src.recField sr)) rs) := by
  obtain ⟨-, -, hel, -⟩ := hv.rec_inv
  intro k
  induction k with
  | zero =>
    intro i g d acc hk hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    refine ⟨d, [], ?_, Extends.refl d, ?_⟩
    · rw [copyRecLoop.eq_2]; simp [show i ≥ src.recCount sr by omega]
    · intro _; rw [hk]; simp [ListRel]
  | succ k ih =>
    intro i g d acc hk hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hi : i < src.recCount sr := by omega
    obtain ⟨⟨kk, y⟩, hy, hks, hye⟩ := hel i hi
    simp only at hks hye
    have hN : need y ≤ needMaxF kvs := le_needMaxF hy
    have hrs : src.readStr (src.recField sr i).1 = kk := hks.2
    have hke := pushStr_extends d kk
    have hks' : (d.pushStr kk).1.size = d.size + 5 + kk.toUTF8.size := pushStr_size d kk
    have hkc : (d.pushStr kk).1.size < UInt32.size →
        VCorr (d.pushStr kk).1 (.prim (.string kk)) (d.pushStr kk).2 := fun hb =>
      pushStr_corr d kk (by simp only [Arena.size] at hks' hb; omega)
    generalize hS : d.pushStr kk = S at hkc hke hks'
    obtain ⟨d₀, kr⟩ := S
    simp only at hkc hke hks'
    obtain ⟨d₁, vr, hc, he₁, hv₁⟩ := IH (kk, y) hy _ d₀ g hye (by simp only; omega)
    have hall : ∀ kv ∈ kvs, StrAt src (src.recField sr i).1 kv.1 →
        VCorr src kv.2 (src.recField sr i).2 → d₁.size < UInt32.size →
        StrAt d₁ kr kv.1 ∧ VCorr d₁ kv.2 vr := by
      intro kv hkv hk' hv' hb
      have hkk : kv.1 = kk := hk'.eq hks
      have hn' := le_needMaxF (k := kv.1) (x := kv.2) hkv
      obtain ⟨d₂, r₂, hc₂, -, hv₂⟩ := IH kv hkv _ d₀ g hv' (by omega)
      rw [hc] at hc₂
      cases hc₂
      refine ⟨?_, hv₂ hb⟩
      rw [hkk]
      have := hkc (Nat.lt_of_le_of_lt he₁.1 hb)
      simp only [VCorr] at this
      exact StrAt.extend he₁ this.2
    have hk' : src.recCount sr - (i + 1) = k := by omega
    obtain ⟨d', rs, hloop, he', hrel⟩ := ih (i + 1) g d₁ ((kr, vr) :: acc) hk' (by omega)
    refine ⟨d', (kr, vr) :: rs, ?_, Extends.trans hke (Extends.trans he₁ he'), ?_⟩
    · rw [copyRecLoop.eq_2]
      simp only [show ¬ (i ≥ src.recCount sr) by omega, ite_false]
      generalize hF : src.recField sr i = F at hrs hc
      obtain ⟨kf, vf⟩ := F
      simp only at hrs hc ⊢
      rw [hrs, hS]
      simp only [hc]
      rw [hloop]; simp
    · intro hb
      have hb₁ : d₁.size < UInt32.size := Nat.lt_of_le_of_lt he'.1 hb
      rw [show src.recCount sr - i = (src.recCount sr - (i + 1)) + 1 by omega, List.range'_succ]
      simp only [List.map_cons]
      refine ⟨fun kv hkv hk' hv' => ?_, hrel hb⟩
      obtain ⟨h1, h2⟩ := hall kv hkv hk' hv' hb₁
      exact ⟨StrAt.extend he' h1, VCorr.extend he' _ _ h2⟩

theorem copyValue_aux (src : Arena) :
    ∀ n (v : Value), sizeOf v < n → CopyOk src v := by
  intro n
  induction n with
  | zero => intro v h; omega
  | succ n ih =>
  intro v hsz sr dst fuel hv hf
  obtain ⟨f, rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by have := need_pos v; omega⟩
  have ht := hv.tag
  rw [copyValue.eq_2, ht]
  rcases v with ⟨p⟩ | ⟨⟨vs⟩⟩ | ⟨⟨kvs⟩⟩ | ⟨x⟩
  · cases p with
    | bool b =>
      simp only [VCorr] at hv
      simp (config := { decide := true }) only [valTag, ite_true, hv.2.2]
      refine ⟨(dst.pushBool b).1, (dst.pushBool b).2, rfl, pushBool_extends dst b, fun hb => ?_⟩
      apply pushBool_corr
      rw [Arena.size, pushBool_size] at hb; omega
    | int i =>
      simp only [VCorr] at hv
      simp (config := { decide := true }) only [valTag, ite_true, ite_false, hv.2.2, isNum_int]
      refine ⟨(dst.pushInt i).1, (dst.pushInt i).2, rfl, pushInt_extends dst i, fun hb => ?_⟩
      apply pushInt_corr
      rw [Arena.size, pushInt_size] at hb; omega
    | string s =>
      simp only [VCorr, StrAt] at hv
      simp (config := { decide := true }) only [valTag, ite_true, ite_false, hv.2.2]
      refine ⟨(dst.pushStr s).1, (dst.pushStr s).2, rfl, pushStr_extends dst s, fun hb => ?_⟩
      apply pushStr_corr
      rw [Arena.size, pushStr_size] at hb; omega
    | entityUID u =>
      simp only [VCorr, UidAt] at hv
      simp (config := { decide := true }) only [valTag, ite_true, ite_false, hv.2.2.2.1,
        hv.2.2.2.2]
      refine ⟨(dst.pushUid (encName u.ty) u.eid).1, (dst.pushUid (encName u.ty) u.eid).2, rfl,
        pushUid_extends dst _ _, fun hb => ?_⟩
      apply pushUid_corr
      rw [Arena.size, pushUid_size] at hb; omega
  · -- set
    simp (config := { decide := true }) only [valTag, ite_true, ite_false]
    simp only [Value.set.sizeOf_spec, Set.mk.sizeOf_spec] at hsz
    have IH : ∀ y ∈ vs, CopyOk src y := fun y hy =>
      ih y (by have := List.sizeOf_lt_of_mem hy; omega)
    obtain ⟨-, hc, hel, hcov⟩ := hv.set_inv
    simp only [need] at hf
    obtain ⟨d', rs, hloop, he, hrel⟩ := copySetLoop_spec hv IH _ 0 f dst [] rfl
      (by rw [hc, Nat.sub_zero]; omega)
    simp only [List.reverse_nil, List.nil_append, Nat.sub_zero] at hloop hrel
    rw [hloop]
    simp only
    refine ⟨(d'.pushSet rs).1, (d'.pushSet rs).2, rfl, Extends.trans he (pushSet_extends d' rs),
      fun hb => ?_⟩
    have hps := pushSet_size d' rs
    have hb' : d'.size < UInt32.size := by simp only [Arena.size] at hb ⊢; omega
    have hrel := hrel hb'
    have hlen : rs.length = vs.length := by rw [← hrel.length_eq]; simp [hc]
    have hmemE : ∀ e, e ∈ (List.range' 0 (src.setCount sr)).map (src.setElem sr) ↔
        ∃ j, j < src.setCount sr ∧ src.setElem sr j = e := by
      intro e; simp [List.mem_range']
    apply pushSet_corr d' rs vs (by simp only [Arena.size] at hb; omega) hlen
    · intro r hr
      obtain ⟨e, hme, hR⟩ := hrel.mem_right r hr
      obtain ⟨j, hj, rfl⟩ := (hmemE e).mp hme
      obtain ⟨y, hy, hye⟩ := hel j hj
      exact (hR y hy hye).lt_size
    · rw [AllIn_iff]
      intro y hy
      obtain ⟨j, hj, hye⟩ := hcov y hy
      obtain ⟨r, hr, hR⟩ := hrel.mem_left _ ((hmemE _).mpr ⟨j, hj, rfl⟩)
      exact ⟨r, hr, hR y hy hye⟩
    · intro r hr
      rw [InVals_iff]
      obtain ⟨e, hme, hR⟩ := hrel.mem_right r hr
      obtain ⟨j, hj, rfl⟩ := (hmemE e).mp hme
      obtain ⟨y, hy, hye⟩ := hel j hj
      exact ⟨y, hy, hR y hy hye⟩
  · -- record
    simp (config := { decide := true }) only [valTag, ite_true, ite_false]
    simp only [Value.record.sizeOf_spec, Map.mk.sizeOf_spec] at hsz
    have IH : ∀ kv ∈ kvs, CopyOk src kv.2 := fun kv hkv =>
      ih kv.2 (by
        have := List.sizeOf_lt_of_mem hkv
        rcases kv with ⟨k, x⟩
        simp only [Prod.mk.sizeOf_spec] at this ⊢; omega)
    obtain ⟨-, hc, hel, hcov⟩ := hv.rec_inv
    simp only [need] at hf
    obtain ⟨d', rs, hloop, he, hrel⟩ := copyRecLoop_spec hv IH _ 0 f dst [] rfl
      (by rw [hc, Nat.sub_zero]; omega)
    simp only [List.reverse_nil, List.nil_append, Nat.sub_zero] at hloop hrel
    rw [hloop]
    simp only
    refine ⟨(d'.pushRec rs).1, (d'.pushRec rs).2, rfl, Extends.trans he (pushRec_extends d' rs),
      fun hb => ?_⟩
    have hps := pushRec_size d' rs
    have hb' : d'.size < UInt32.size := by simp only [Arena.size] at hb ⊢; omega
    have hrel := hrel hb'
    have hlen : rs.length = kvs.length := by rw [← hrel.length_eq]; simp [hc]
    have hmemE : ∀ f, f ∈ (List.range' 0 (src.recCount sr)).map (src.recField sr) ↔
        ∃ j, j < src.recCount sr ∧ src.recField sr j = f := by
      intro f; simp [List.mem_range']
    apply pushRec_corr d' rs kvs (by simp only [Arena.size] at hb; omega) hlen
    · intro p hp
      obtain ⟨f, hmf, hR⟩ := hrel.mem_right p hp
      obtain ⟨j, hj, rfl⟩ := (hmemE f).mp hmf
      obtain ⟨kv, hkv, hk, hkv'⟩ := hel j hj
      obtain ⟨h1, h2⟩ := hR kv hkv hk hkv'
      have := h1.lt_size
      exact ⟨by omega, h2.lt_size⟩
    · rw [FieldsIn_iff]
      intro kv hkv
      obtain ⟨j, hj, hk, hkv'⟩ := hcov kv hkv
      obtain ⟨p, hp, hR⟩ := hrel.mem_left _ ((hmemE _).mpr ⟨j, hj, rfl⟩)
      exact ⟨p, hp, hR kv hkv hk hkv'⟩
    · intro p hp
      rw [InFields_iff]
      obtain ⟨f, hmf, hR⟩ := hrel.mem_right p hp
      obtain ⟨j, hj, rfl⟩ := (hmemE f).mp hmf
      obtain ⟨kv, hkv, hk, hkv'⟩ := hel j hj
      exact ⟨kv, hkv, hR kv hkv hk hkv'⟩
  · -- ext
    cases x
    case ipaddr ip =>
      simp only [VCorr] at hv
      obtain ⟨-, -, hfld⟩ := hv
      simp (config := { decide := true }) only [valTag, ite_true, ite_false]
      have hp : dst.pushIp (src.ipIsV6 sr) (src.ipPre sr) (src.ipHi sr) (src.ipLo sr)
          = dst.pushIpNet ip := by
        show _ = dst.pushIp (ipFields ip).1 (ipFields ip).2.1 (ipFields ip).2.2.1 (ipFields ip).2.2.2
        rw [← hfld]
      rw [hp]
      refine ⟨(dst.pushIpNet ip).1, (dst.pushIpNet ip).2, rfl, pushIpNet_extends dst ip,
        fun hb => ?_⟩
      apply pushIpNet_corr
      rw [Arena.size, pushIpNet_size] at hb; omega
    case decimal y =>
      have hi : numOf (.ext (.decimal y)) = some (src.readInt sr) := by
        simp only [VCorr] at hv; simp [numOf, hv.2.2]
      have hv' : valTag (.ext (.decimal y)) = TAG_DEC := rfl
      simp (config := { decide := true }) only [hv', ite_true, ite_false]
      refine ⟨(dst.pushNum TAG_DEC (src.readInt sr)).1, (dst.pushNum TAG_DEC (src.readInt sr)).2, rfl,
        pushNum_extends dst _ _, fun hb => ?_⟩
      have := pushNum_numOf dst hi (by rw [Arena.size, pushNum_size] at hb; omega)
      rw [hv'] at this; exact this
    case datetime y =>
      have hi : numOf (.ext (.datetime y)) = some (src.readInt sr) := by
        simp only [VCorr] at hv; simp [numOf, hv.2.2]
      have hv' : valTag (.ext (.datetime y)) = TAG_DT := rfl
      simp (config := { decide := true }) only [hv', ite_true, ite_false]
      refine ⟨(dst.pushNum TAG_DT (src.readInt sr)).1, (dst.pushNum TAG_DT (src.readInt sr)).2, rfl,
        pushNum_extends dst _ _, fun hb => ?_⟩
      have := pushNum_numOf dst hi (by rw [Arena.size, pushNum_size] at hb; omega)
      rw [hv'] at this; exact this
    case duration y =>
      have hi : numOf (.ext (.duration y)) = some (src.readInt sr) := by
        simp only [VCorr] at hv; simp [numOf, hv.2.2]
      have hv' : valTag (.ext (.duration y)) = TAG_DUR := rfl
      simp (config := { decide := true }) only [hv', ite_true, ite_false]
      refine ⟨(dst.pushNum TAG_DUR (src.readInt sr)).1, (dst.pushNum TAG_DUR (src.readInt sr)).2, rfl,
        pushNum_extends dst _ _, fun hb => ?_⟩
      have := pushNum_numOf dst hi (by rw [Arena.size, pushNum_size] at hb; omega)
      rw [hv'] at this; exact this

/-- `copyValue` from a ref of `src` holding `v` succeeds with fuel `need v + 1`,
    only appends to `dst`, and the copy holds `v` if the result arena has
    `UInt32` offsets. No canonicity is needed. -/
public theorem copyValue_vcorr {src dst : Arena} {v : Value} {sr : Ref} {fuel : Nat}
    (h : VCorr src v sr) (hf : need v + 1 ≤ fuel) :
    ∃ dst' r', copyValue fuel src sr dst = some (dst', r') ∧ Extends dst dst' ∧
      (dst'.size < UInt32.size → VCorr dst' v r') :=
  copyValue_aux src (sizeOf v + 1) v (by omega) sr dst fuel h hf

/-- The quadratic fuel `src.size * src.size + 1`, which the VM passes, suffices
    for `copyValue`. -/
public theorem copyValue_vcorr_sq {src dst : Arena} {v : Value} {sr : Ref} {fuel : Nat}
    (h : VCorr src v sr) (hf : src.size * src.size + 1 ≤ fuel) :
    ∃ dst' r', copyValue fuel src sr dst = some (dst', r') ∧ Extends dst dst' ∧
      (dst'.size < UInt32.size → VCorr dst' v r') := by
  apply copyValue_vcorr h
  have b := h.need_le
  have s := h.size
  have m₁ := Nat.mul_le_mul_right src.size (show sr.toNat + 1 ≤ src.size by omega)
  have m₃ := Nat.mul_le_mul (show 2 ≤ src.size by omega) (show 2 ≤ src.size by omega)
  omega

end Cedarx.Packed
