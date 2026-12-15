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

import KernelProofs.ProtoExpr
import CedarxProto.Thm.Sort
import CedarcSpec.Thm.Compiler.EraseOps

/-!
# Sets and records in the protobuf loader

`bytes_lt` and `insert_field` (`kernel/src/proto.rs`): the fields of a record are kept strictly
sorted by the bytes of their keys, which is Lean's order on the strings (`Rec.utf8_lt_iff`).
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel

namespace KernelProofs.ProtoRec

open KernelProofs.ProtoWire

/-- The bytes of a key. -/
abbrev kb (v : alloc.vec.Vec Std.U8) : List UInt8 := v.val.map toU8

theorem bytes_lt_loop_ok (a c : alloc.vec.Vec Std.U8) (n : Std.Usize) (hn : n.val ≤ a.length)
    (hc : n.val ≤ c.length) (hmin : n.val = a.length ∨ n.val = c.length) :
    ∀ (i : Std.Usize) (r : Bool), i.val ≤ n.val → proto.bytes_lt_loop a c n i = ok r →
      (r = true ↔ (kb a).drop i.val < (kb c).drop i.val) := by
  intro i r hi h
  have hal : a.length = a.val.length := rfl
  have hcl : c.length = c.val.length := rfl
  unfold proto.bytes_lt_loop at h
  split at h
  · have hia : i.val < a.val.length := by scalar_tac
    have hic : i.val < c.val.length := by scalar_tac
    obtain ⟨x, hx, h⟩ := bind_eq_ok.mp h
    have hx' := ok_of_spec (alloc.vec.Vec.index_usize_spec a i (by scalar_tac)) hx
    obtain ⟨y, hy, h⟩ := bind_eq_ok.mp h
    have hy' := ok_of_spec (alloc.vec.Vec.index_usize_spec c i (by scalar_tac)) hy
    have da : (kb a).drop i.val = toU8 a.val[i.val] :: (kb a).drop (i.val + 1) := by
      simp only [kb, ← List.map_drop]
      rw [List.drop_eq_getElem_cons (by scalar_tac)]; rfl
    have dc : (kb c).drop i.val = toU8 c.val[i.val] :: (kb c).drop (i.val + 1) := by
      simp only [kb, ← List.map_drop]
      rw [List.drop_eq_getElem_cons (by scalar_tac)]; rfl
    rw [da, dc, List.cons_lt_cons_iff]
    split at h
    · rename_i hne
      have := ok_inj h; subst this
      have hne' : x ≠ y := by simpa using hne
      rw [← hx', ← hy']
      have hne'' : toU8 x ≠ toU8 y := fun e => hne' (toU8_inj e)
      simp only [hne'', false_and, or_false, decide_eq_true_eq]
      show x < y ↔ toU8 x < toU8 y
      rw [UScalar.lt_equiv]; rfl
    · rename_i heq
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
      have hi3' := ok_of_spec (UScalar.add_spec (by scalar_tac)) hi3
      have hxy : x = y := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq; exact heq
      rw [bytes_lt_loop_ok a c n hn hc hmin i3 r (by scalar_tac) h, ← hx', ← hy', hxy,
        show i3.val = i.val + 1 by scalar_tac]
      have : ¬ toU8 y < toU8 y := fun h => absurd h (UInt8.lt_irrefl _)
      simp only [this, true_and, false_or]
  · have := ok_inj h; subst this
    have hin : i.val = n.val := by scalar_tac
    rw [hin]
    rcases hmin with h1 | h1
    · have : (kb a).drop n.val = [] := by simp [kb, h1]
      rw [this]
      simp only [decide_eq_true_eq]
      constructor
      · intro hl
        have : (kb c).drop n.val ≠ [] := by simp [kb]; scalar_tac
        obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil this
        rw [hz]; exact List.nil_lt_cons _ _
      · intro hl
        have : (kb c).drop n.val ≠ [] := fun e => by rw [e] at hl; exact List.not_lt_nil _ hl
        simp [kb] at this; scalar_tac
    · have : (kb c).drop n.val = [] := by simp [kb, h1]
      rw [this]
      simp only [decide_eq_true_eq, List.not_lt_nil, iff_false]
      scalar_tac
termination_by i => n.val - i.val
decreasing_by scalar_tac

/-- `bytes_lt` is the lexicographic order of the bytes. -/
theorem bytes_lt_ok {a c : alloc.vec.Vec Std.U8} {r : Bool} (h : proto.bytes_lt a c = ok r) :
    (r = true ↔ kb a < kb c) := by
  unfold proto.bytes_lt at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok.mp h
  have hn' : n.val = min a.length c.length ∧ (n.val = a.length ∨ n.val = c.length) := by
    split at hn <;> (have := ok_inj hn; subst this; simp; scalar_tac)
  have := bytes_lt_loop_ok a c n (by omega) (by omega) hn'.2 0#usize r (by simp) h
  simpa using this

abbrev Fld := alloc.vec.Vec Std.U8 × pack.PValue

theorem insert_field_loop_aux (fs : alloc.vec.Vec Fld) (n : Nat) :
    ∀ (kv : Fld) (i : Std.Usize) (kv' : Fld) (j : Std.Usize), i.val ≤ n → i.val ≤ fs.length →
      proto.insert_field_loop fs kv i = ok (kv', j) →
      kv' = kv ∧ j.val ≤ i.val ∧
      (∀ f, 0 < j.val → fs.val[j.val - 1]? = some f → ¬ kb kv.1 < kb f.1) ∧
      ∀ k f, j.val ≤ k → k < i.val → fs.val[k]? = some f → kb kv.1 < kb f.1 := by
  induction n with
  | zero =>
    intro kv i kv' j hn hi h
    unfold proto.insert_field_loop at h
    rw [ite_eq_right_iff.mpr (fun hh => absurd hh (by scalar_tac))] at h
    have := ok_inj h; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl⟩ := this
    refine ⟨rfl, le_refl _, fun _ h _ => absurd h (by scalar_tac), fun k _ h1 h2 => absurd h2 (by omega)⟩
  | succ n ih =>
  intro kv i kv' j hn hi h
  have hfl : fs.length = fs.val.length := rfl
  unfold proto.insert_field_loop at h
  split at h
  · obtain ⟨kv0, kvr⟩ := kv
    simp only [uncurry_apply_pair] at h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
    have hi1' := ok_of_spec (UScalar.sub_spec (by scalar_tac)) hi1
    obtain ⟨⟨v1, pv1⟩, hv1, h⟩ := bind_eq_ok.mp h
    have hv1' := ok_of_spec (alloc.vec.Vec.index_usize_spec fs i1 (by scalar_tac)) hv1
    have hget : fs.val[i1.val]? = some (v1, pv1) := by
      rw [List.getElem?_eq_getElem (by scalar_tac), hv1']
    obtain ⟨bb, hb, h⟩ := bind_eq_ok.mp h
    have hbb := bytes_lt_ok hb
    split at h
    · rename_i hbt
      obtain ⟨h1, h2, h3, h4⟩ := ih (kv0, kvr) i1 kv' j (by scalar_tac) (by scalar_tac) h
      refine ⟨h1, by scalar_tac, h3, fun k f hjk hki hk => ?_⟩
      by_cases e : k = i1.val
      · subst e
        rw [hget] at hk; cases hk
        exact hbb.mp hbt
      · exact h4 k f hjk (by scalar_tac) hk
    · rename_i hbf
      have := ok_inj h; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl⟩ := this
      refine ⟨rfl, le_refl _, fun f _ hf => ?_, fun k _ h1 h2 => absurd h2 (by omega)⟩
      have e : i.val - 1 = i1.val := by scalar_tac
      rw [e, hget] at hf; cases hf
      intro hl; exact hbf (hbb.mpr hl)
  · have := ok_inj h; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl⟩ := this
    refine ⟨rfl, le_refl _, fun _ h _ => absurd h (by scalar_tac), fun k _ h1 h2 => absurd h2 (by omega)⟩

theorem insert_field_loop_ok (fs : alloc.vec.Vec Fld) (kv : Fld) (i : Std.Usize) (kv' : Fld)
    (j : Std.Usize) (hi : i.val ≤ fs.length) (h : proto.insert_field_loop fs kv i = ok (kv', j)) :
    kv' = kv ∧ j.val ≤ i.val ∧
      (∀ f, 0 < j.val → fs.val[j.val - 1]? = some f → ¬ kb kv.1 < kb f.1) ∧
      ∀ k f, j.val ≤ k → k < i.val → fs.val[k]? = some f → kb kv.1 < kb f.1 :=
  insert_field_loop_aux fs i.val kv i kv' j (le_refl _) hi h

theorem insertIdx_len {α} (l : List α) (x : α) : l.insertIdx l.length x = l ++ [x] := by
  simp

theorem insert_or_push {fs fs' : alloc.vec.Vec Fld} {kv : Fld} {i1 : Std.Usize} {r : Bool}
    (hf : (if i1 = alloc.vec.Vec.len fs then (do
        let fs1 ← alloc.vec.Vec.push fs kv
        ok (true, fs1))
      else (do
        let fs1 ← alloc.vec.Vec.insert fs i1 kv
        ok (true, fs1))) = ok (r, fs')) :
    fs'.val = fs.val.insertIdx i1.val kv := by
  split at hf
  · rename_i he
    obtain ⟨fs1, hf1, hf⟩ := bind_eq_ok.mp hf
    have := ok_inj hf; simp only [Prod.mk.injEq] at this; obtain ⟨-, rfl⟩ := this
    have := push_ok hf1
    rw [this, show i1.val = fs.val.length by rw [he]; rfl, insertIdx_len]
  · obtain ⟨fs1, hf1, hf⟩ := bind_eq_ok.mp hf
    have := ok_inj hf; simp only [Prod.mk.injEq] at this; obtain ⟨-, rfl⟩ := this
    unfold alloc.vec.Vec.insert at hf1
    split at hf1
    · split at hf1
      · have := ok_inj hf1; subst this; simp [alloc.vec.Vec.from_val]
      · simp at hf1
    · simp at hf1

/-- `insert_field`: the field goes in at a position `j` where the key before is below its key
    and every key from there is above it. -/
theorem insert_field_ok {fs fs' : alloc.vec.Vec Fld} {kv : Fld}
    (h : proto.insert_field fs kv = ok (true, fs')) :
    ∃ j ≤ fs.val.length, fs'.val = fs.val.insertIdx j kv ∧
      (∀ f, 0 < j → fs.val[j - 1]? = some f → kb f.1 < kb kv.1) ∧
      ∀ k f, j ≤ k → fs.val[k]? = some f → kb kv.1 < kb f.1 := by
  unfold proto.insert_field at h
  obtain ⟨⟨kv1, i1⟩, hl, h'⟩ := bind_eq_ok.mp h
  clear h
  have h := h'
  clear h'
  have hfl : fs.length = fs.val.length := rfl
  obtain ⟨hkv, hle, -, hnext⟩ := insert_field_loop_ok fs kv _ kv1 i1 (by simp) hl
  subst hkv
  simp only [uncurry_apply_pair] at h
  simp only [alloc.vec.Vec.len_val] at hle hnext
  have hnext' : ∀ k f, i1.val ≤ k → fs.val[k]? = some f → kb kv1.1 < kb f.1 := by
    intro k f h1 h2
    have : k < fs.val.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at h2; cases h2
    exact hnext k f h1 (by scalar_tac) h2
  split at h
  · rename_i hpos
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
    have hi2' := ok_of_spec (UScalar.sub_spec (by scalar_tac)) hi2
    have hi2l : i2.val < fs.val.length := by scalar_tac
    have e : i1.val - 1 = i2.val := by scalar_tac
    obtain ⟨⟨v, pv⟩, hv, h⟩ := bind_eq_ok.mp h
    have hv' := ok_of_spec (alloc.vec.Vec.index_usize_spec fs i2 (by rw [hfl]; exact hi2l)) hv
    obtain ⟨bb, hb, h⟩ := bind_eq_ok.mp h
    have hbb := bytes_lt_ok hb
    split at h
    · rename_i hbt
      refine ⟨i1.val, by rw [← hfl]; exact hle, insert_or_push h, fun f _ hf => ?_, hnext'⟩
      rw [e, List.getElem?_eq_getElem hi2l, ← hv'] at hf
      cases hf
      exact hbb.mp hbt
    · simp at h
  · rename_i hz
    refine ⟨i1.val, by rw [← hfl]; exact hle, insert_or_push h, fun f h0 _ => absurd h0 (by scalar_tac), hnext'⟩

/-! ### The Cedar values of sets and records -/

open Cedar.Spec (Value Attr)
open KernelProofs.Pack
open Cedarx.Packed (Canonical CanonicalList_iff CanonicalFields_iff)

theorem eraseList_eq : ∀ (vs : List Value), Cedarx.InstrSem.eraseList vs = vs.map Cedarx.InstrSem.erase
  | [] => rfl
  | v :: vs => by simp [Cedarx.InstrSem.eraseList, eraseList_eq vs]

theorem eraseFields_eq : ∀ (kvs : List (Attr × Value)),
    Cedarx.InstrSem.eraseFields kvs = kvs.map (fun kv => (kv.1, Cedarx.InstrSem.erase kv.2))
  | [] => rfl
  | (k, v) :: kvs => by simp [Cedarx.InstrSem.eraseFields, eraseFields_eq kvs]

/-- A Cedar value and the kernel value that stands for its erasure. -/
def VRel (v : Value) (pv : pack.PValue) : Prop :=
  VR (Cedarx.InstrSem.erase v) pv ∧ Cedarx.Packed.RecSorted v ∧ Canonical v

/-- A record field and the kernel field that stands for it. -/
def FRel (kv : Attr × Value) (f : Fld) : Prop := kb f.1 = utf8 kv.1 ∧ VRel kv.2 f.2

theorem recSortedList_iff : ∀ {vs : List Value},
    Cedarx.Packed.RecSortedList vs ↔ ∀ x ∈ vs, Cedarx.Packed.RecSorted x
  | [] => by simp [Cedarx.Packed.RecSortedList]
  | v :: vs => by simp [Cedarx.Packed.RecSortedList, recSortedList_iff (vs := vs)]

theorem recSortedFields_iff : ∀ {kvs : List (Attr × Value)},
    Cedarx.Packed.RecSortedFields kvs ↔ ∀ kv ∈ kvs, Cedarx.Packed.RecSorted kv.2
  | [] => by simp [Cedarx.Packed.RecSortedFields]
  | (_, v) :: kvs => by simp [Cedarx.Packed.RecSortedFields, recSortedFields_iff (kvs := kvs)]

theorem sortedBy_of_pairwise : ∀ {ls : List (Attr × Value)},
    ls.Pairwise (fun x y => x.1 < y.1) → List.SortedBy Prod.fst ls
  | [], _ => .nil
  | [_], _ => .cons_nil
  | _ :: y :: ys, h => by
    rw [List.pairwise_cons] at h
    exact .cons_cons (h.1 y (by simp)) (sortedBy_of_pairwise h.2)

theorem vr_set {ls : List Value} {es : alloc.vec.Vec pack.PValue} (h : List.Forall₂ VRel ls es.val) :
    VRel (.set (Cedar.Data.setOfArray ls.toArray)) (.Set es) := by
  unfold VRel
  have hmem0 : ∀ y, y ∈ (Cedar.Data.setOfArray ls.toArray).elts ↔ y ∈ ls := by
    intro y
    simpa [Cedar.Data.Set.elts] using Cedarx.Proto.Thm.mem_setOfArray ls.toArray y
  have hrs : ∀ y ∈ ls, Cedarx.Packed.RecSorted y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact (List.Forall₂.get h hi (by rw [← h.length_eq]; exact hi)).2.1
  have hcn : ∀ y ∈ ls, Canonical y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact (List.Forall₂.get h hi (by rw [← h.length_eq]; exact hi)).2.2
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · generalize hS : Cedar.Data.setOfArray ls.toArray = S at hmem0
    obtain ⟨L⟩ := S
    rw [Cedarx.Packed.RecSorted, recSortedList_iff]
    intro x hx
    exact hrs x ((hmem0 x).mp hx)
  · have hwf := Cedarx.Proto.Thm.setOfArray_wf_value ls.toArray
    generalize hS : Cedar.Data.setOfArray ls.toArray = S at hmem0 hwf
    obtain ⟨L⟩ := S
    simp only [Canonical]
    exact ⟨hwf, CanonicalList_iff.mpr fun x hx => hcn x ((hmem0 x).mp hx)⟩
  generalize hS : Cedar.Data.setOfArray ls.toArray = S
  obtain ⟨L⟩ := S
  rw [Cedarx.InstrSem.erase]
  generalize hT : Cedar.Data.Set.make (Cedarx.InstrSem.eraseList L) = T
  obtain ⟨vs⟩ := T
  refine VR.set vs (ls.map Cedarx.InstrSem.erase) es ?_ ?_ ?_
  · simp [h.length_eq]
  · intro i h1 h2
    simp only [List.getElem_map]
    exact (List.Forall₂.get h (by simpa using h1) h2).1
  · intro x
    have hmem : ∀ y, y ∈ L ↔ y ∈ ls := by
      intro y
      have := Cedarx.Proto.Thm.mem_setOfArray ls.toArray y
      rw [hS] at this
      simpa [Cedar.Data.Set.elts] using this
    rw [show x ∈ vs ↔ x ∈ Cedar.Data.Set.mk vs from (Cedar.Data.Set.mem_set_iff_mem_mk x vs).symm, ← hT,
      Cedar.Data.Set.mem_make, eraseList_eq]
    simp only [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, (hmem y).mpr hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, (hmem y).mp hy, rfl⟩

theorem vr_record {items : Array (Attr × Value)} {ls : List (Attr × Value)}
    {fs : alloc.vec.Vec Fld} (hp : ls.Perm items.toList) (hs : ls.Pairwise (fun x y => x.1 < y.1))
    (h : List.Forall₂ FRel ls fs.val) :
    VRel (.record (Cedar.Data.mapOfArray items)) (.Record fs) := by
  unfold VRel
  rw [Cedarx.Proto.Thm.mapOfArray_of_perm (String.strictLT.asymmetric) (fun a b h1 h2 => by
      by_contra hne; rcases String.strictLT.connected a b hne with h | h <;> contradiction)
    String.strictLT.transitive items ls hp hs]
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · rw [Cedarx.Packed.RecSorted, recSortedFields_iff]
    refine ⟨sortedBy_of_pairwise hs, fun kv hkv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hkv
    exact (List.Forall₂.get h hi (by rw [← h.length_eq]; exact hi)).2.2.1
  · simp only [Canonical]
    refine ⟨Cedar.Data.Map.wf_iff_sorted.mpr (sortedBy_of_pairwise hs), CanonicalFields_iff.mpr ?_⟩
    intro kv hkv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hkv
    exact (List.Forall₂.get h hi (by rw [← h.length_eq]; exact hi)).2.2.2
  rw [Cedarx.InstrSem.erase, eraseFields_eq]
  refine VR.record _ fs (by simp [h.length_eq]) (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
  · have := (List.Forall₂.get h (by simpa using h2) h1).1
    simpa [kb] using this
  · have := (List.Forall₂.get h (by simpa using h2) h1).2.1
    simpa using this

theorem mapM_attach_eq {α β ε} (l : List α) (f : α → Except ε β) :
    l.attach.mapM (fun x => f x.1) = l.mapM f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.attach_cons, List.mapM_cons, List.mapM_cons, List.mapM_map]
    have : ((fun x : {x // x ∈ a :: l} => f x.1) ∘ fun x : {x // x ∈ l} =>
        match x with | ⟨y, h⟩ => ⟨y, List.mem_cons_of_mem a h⟩) = fun x : {x // x ∈ l} => f x.1 := by
      funext x; rcases x; rfl
    rw [this, ih]

theorem exprToValue_set (es : List Cedar.Spec.Expr) (ls : List Value)
    (h : es.mapM Cedarx.Proto.exprToValue = .ok ls) :
    Cedarx.Proto.exprToValue (.set es) = .ok (.set (Cedar.Data.setOfArray ls.toArray)) := by
  rw [Cedarx.Proto.exprToValue]
  have : (fun x : {x // x ∈ es} => match x with | ⟨e, _⟩ => Cedarx.Proto.exprToValue e) =
      fun x => Cedarx.Proto.exprToValue x.1 := by funext x; rcases x; rfl
  rw [this, mapM_attach_eq, h]
  rfl

theorem exprToValue_record (es : List (Attr × Cedar.Spec.Expr)) (ls : List (Attr × Value))
    (h : es.mapM (fun ae => do .ok (ae.1, ← Cedarx.Proto.exprToValue ae.2)) = .ok ls) :
    Cedarx.Proto.exprToValue (.record es) = .ok (.record (Cedar.Data.mapOfArray ls.toArray)) := by
  rw [Cedarx.Proto.exprToValue]
  have : (fun x : {x // x ∈ es} => match x with | ⟨(attr, e), _⟩ => (do .ok (attr, ← Cedarx.Proto.exprToValue e) : Except String (Attr × Value))) =
      fun x => (fun ae => do .ok (ae.1, ← Cedarx.Proto.exprToValue ae.2)) x.1 := by
    funext x; rcases x with ⟨⟨a, e⟩, _⟩; rfl
  rw [this, mapM_attach_eq (l := es)
    (f := fun ae => (do .ok (ae.1, ← Cedarx.Proto.exprToValue ae.2) : Except String (Attr × Value))), h]
  rfl

/-! ### Inserting a field -/

theorem forall2_insertIdx {α β} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β} {a : α} {b : β} (j : Nat), List.Forall₂ R l l' → R a b →
      j ≤ l.length → List.Forall₂ R (l.insertIdx j a) (l'.insertIdx j b)
  | l, l', a, b, 0, h, hab, _ => by simp only [List.insertIdx_zero]; exact .cons hab h
  | [], l', a, b, j + 1, h, hab, hj => by simp at hj
  | x :: l, l', a, b, j + 1, h, hab, hj => by
    cases h with
    | cons hxy h' =>
      simp only [List.insertIdx_succ_cons]
      exact .cons hxy (forall2_insertIdx j h' hab (by simp at hj; omega))

theorem insertIdx_take_drop {α} : ∀ (l : List α) (j : Nat) (a : α), j ≤ l.length →
    l.insertIdx j a = l.take j ++ a :: l.drop j
  | l, 0, a, _ => by simp [List.insertIdx_zero]
  | [], j + 1, a, h => by simp at h
  | x :: l, j + 1, a, h => by
    simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    rw [insertIdx_take_drop l j a (by simp at h; omega)]

theorem perm_insertIdx' {α} (l : List α) (j : Nat) (a : α) (h : j ≤ l.length) :
    (l.insertIdx j a).Perm (l ++ [a]) := by
  rw [insertIdx_take_drop l j a h]
  have h1 : (l.take j ++ a :: l.drop j).Perm (a :: (l.take j ++ l.drop j)) := List.perm_middle
  rw [List.take_append_drop] at h1
  exact h1.trans (List.perm_append_singleton a l).symm

theorem lt_of_utf8 {s1 s2 : String} (h : utf8 s1 < utf8 s2) : s1 < s2 := utf8_lt_iff.mpr h

/-- Inserting a field into the strictly sorted list of the fields, at the position
    `insert_field` chose, keeps it strictly sorted. -/
theorem pairwise_insert {ls : List (Attr × Value)} {fs : alloc.vec.Vec Fld} {kv : Fld}
    {a : Attr × Value} {j : Nat} (h : List.Forall₂ FRel ls fs.val) (hs : ls.Pairwise (fun x y => x.1 < y.1))
    (ha : kb kv.1 = utf8 a.1) (hj : j ≤ fs.val.length)
    (hprev : ∀ f, 0 < j → fs.val[j - 1]? = some f → kb f.1 < kb kv.1)
    (hnext : ∀ k f, j ≤ k → fs.val[k]? = some f → kb kv.1 < kb f.1) :
    (ls.insertIdx j a).Pairwise (fun x y => x.1 < y.1) := by
  have hlen : ls.length = fs.val.length := h.length_eq
  rw [insertIdx_take_drop ls j a (by omega)]
  rw [List.pairwise_append, List.pairwise_cons]
  have hget : ∀ i (hi : i < ls.length), FRel ls[i] (fs.val[i]'(by omega)) := fun i hi =>
    List.Forall₂.get h hi (by omega)
  -- keys from `j` on are above `a`
  have hdrop : ∀ y ∈ ls.drop j, a.1 < y.1 := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    simp only [List.length_drop] at hi
    rw [List.getElem_drop]
    have hf := hget (j + i) (by omega)
    have := hnext (j + i) _ (by omega) (List.getElem?_eq_getElem (by omega))
    rw [hf.1, ha] at this
    exact lt_of_utf8 this
  -- keys before `j` are below `a`
  have htake : ∀ x ∈ ls.take j, x.1 < a.1 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take] at hi
    rw [List.getElem_take]
    have hj0 : 0 < j := by omega
    have hlast : ls[j - 1].1 < a.1 := by
      have hf := hget (j - 1) (by omega)
      have := hprev _ hj0 (List.getElem?_eq_getElem (by omega))
      rw [hf.1, ha] at this
      exact lt_of_utf8 this
    by_cases hij : i = j - 1
    · subst hij; exact hlast
    · have : ls[i].1 < ls[j - 1].1 := List.pairwise_iff_getElem.mp hs i (j - 1) (by omega) (by omega) (by omega)
      exact String.strictLT.transitive _ _ _ this hlast
  refine ⟨hs.sublist (List.take_sublist _ _), ⟨hdrop, hs.sublist (List.drop_sublist _ _)⟩, ?_⟩
  intro x hx y hy
  simp only [List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact htake x hx
  · exact String.strictLT.transitive _ _ _ (htake x hx) (hdrop y hy)

end KernelProofs.ProtoRec
