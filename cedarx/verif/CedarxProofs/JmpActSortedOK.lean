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
import CedarxProofs.JmpActSorted
import CedarxProofs.DecodeProgComplete

/-!
# The tables of the compiler's `jmpact` are sorted in the kernel's order

`SortOK` (`DecodeProgComplete.lean`) for the instructions of a compiled program: `keyIn_uid`
(the key of a UID literal read in any arena that extends the seeded one), `sortOK_of_canon` (a
table whose literal indices are those of `canonTbl`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec
open CedarxProofs CedarxProofs.DecodeInstr CedarxProofs.DecodeComplete
open CedarxProofs.DecodeLits (litBytes readU8_split readU32_split bytesAt_split toBytes_toList)
open CedarxProofs.JmpAct CedarxProofs.JmpActSorted

namespace CedarxProofs.JmpActSortedOK

theorem keyIn_uid {l : alloc.vec.Vec Std.U8} {P Q : List UInt8} {u : EntityUID}
    (hb : l.val.map toU8 = P ++ (litBytes (.uid u) ++ Q))
    (hsl : (utf8 (encName u.ty)).length < 2^32) (hse : (utf8 u.eid).length < 2^32)
    {r : Std.U32} (hr : (r.val % 2^30) = P.length) :
    KeyIn l r (IR.uidKey u) := by
  have hbl : (toBytes l).data.toList = P ++ (litBytes (.uid u) ++ Q) := by rw [toBytes_toList, hb]
  set ty := encName u.ty with hty
  have hX : litBytes (.uid u) = TAG_UID :: (le32 (utf8 ty).length.toUInt32 ++ utf8 ty ++
      le32 (utf8 u.eid).length.toUInt32 ++ utf8 u.eid) := rfl
  have hL : (litBytes (.uid u)).length = 9 + (utf8 ty).length + (utf8 u.eid).length := by
    rw [hX]; simp [le32_length]; omega
  have hlenL : l.val.length = P.length + (9 + (utf8 ty).length + (utf8 u.eid).length) + Q.length := by
    have := congrArg List.length hb; simp [hL] at this; omega
  have hll : l.length = l.val.length := rfl
  have htl32 : readU32 (toBytes l) (P.length + 1) = (utf8 ty).length.toUInt32 := by
    have : (toBytes l).data.toList = (P ++ [TAG_UID]) ++ (le32 (utf8 ty).length.toUInt32 ++
        (utf8 ty ++ le32 (utf8 u.eid).length.toUInt32 ++ utf8 u.eid ++ Q)) := by
      rw [hbl, hX]; simp
    have e := readU32_split this
    simpa using e
  have hel32 : readU32 (toBytes l) (P.length + 5 + (utf8 ty).length) =
      (utf8 u.eid).length.toUInt32 := by
    have : (toBytes l).data.toList = (P ++ [TAG_UID] ++ le32 (utf8 ty).length.toUInt32 ++ utf8 ty) ++
        (le32 (utf8 u.eid).length.toUInt32 ++ (utf8 u.eid ++ Q)) := by
      rw [hbl, hX]; simp
    have e := readU32_split this
    have hidx : (P ++ [TAG_UID] ++ le32 (utf8 ty).length.toUInt32 ++ utf8 ty).length =
        P.length + 5 + (utf8 ty).length := by simp [le32_length]; omega
    rw [hidx] at e; exact e
  have htl : uidTl l P.length = (utf8 ty).length := by
    simp only [uidTl, htl32]; exact DecodeLits.toUInt32_toNat_of_lt hsl
  have hel : uidEl l P.length = (utf8 u.eid).length := by
    simp only [uidEl, htl, hel32]; exact DecodeLits.toUInt32_toNat_of_lt hse
  obtain ⟨o, hof, ho⟩ := off_eq r
  have hoP : o.val = P.length := by rw [ho, hr]
  refine ⟨o, hof, ?_, ?_⟩
  · rw [hoP, htl, hel]; omega
  · rw [hoP, htl, hel, uidKey_eq]
    unfold vbytes
    have hdrop : l.val.map toU8 = P ++ (litBytes (.uid u) ++ Q) := hb
    rw [List.map_take, List.map_drop, hdrop]
    have e : P ++ (litBytes (.uid u) ++ Q) = (P ++ [TAG_UID]) ++ (uidKeyBytes ty u.eid ++ Q) := by
      rw [hX]; simp [uidKeyBytes]
    rw [e, List.drop_left' (by simp), List.take_left' (by simp [uidKeyBytes, le32_length]; omega)]

open DecodeProgComplete in
/-- The key of a UID literal of the seeded arena, read in an arena that extends it. -/
theorem keyIn_of_seeded {c : Compiled} {l : alloc.vec.Vec Std.U8}
    (hl : (seedLits c.lits).1.data.data.toList <+: l.val.map toU8)
    (hsz : (c.lits.toList.flatMap litBytes).length ≤ 2^30) {e : Nat} {u : EntityUID}
    (hu : c.lits[e]? = some (.uid u)) {r : Std.U32}
    (hr : toU32 r = ((2 : UInt32) <<< 30) ||| (seedLits c.lits).2[e]!) :
    KeyIn l r (IR.uidKey u) := by
  have harena := (DecodeLits.seedLits_toList c.lits (arena := (seedLits c.lits).1)
    (refs := (seedLits c.lits).2) rfl).1
  have hlt := (Array.getElem?_eq_some_iff.mp hu).1
  have hrefs := refs_toNat c.lits hsz hlt
  have hsplit := list_split (lit_get hu)
  obtain ⟨R, hR⟩ := hl
  rw [harena] at hR
  have hb : l.val.map toU8 = (c.lits.toList.take e).flatMap litBytes ++
      (litBytes (.uid u) ++ ((c.lits.toList.drop (e + 1)).flatMap litBytes ++ R)) := by
    rw [← hR]
    conv_lhs => rw [hsplit]
    simp [List.flatMap_append, List.append_assoc]
  have hstart := lits_start_lt hu
  have hoff : r.val % 2^30 = ((c.lits.toList.take e).flatMap litBytes).length := by
    have := lit_off (a := r) (x := (seedLits c.lits).2[e]!) hr (by rw [hrefs]; omega)
    rw [this, hrefs]
  have hlenA : (litBytes (.uid u)).length ≤ (c.lits.toList.flatMap litBytes).length := by
    have := congrArg List.length (show c.lits.toList.flatMap litBytes = _ from
      (by conv_lhs => rw [hsplit]; simp [List.flatMap_append]))
    simp only [List.length_append] at this
    omega
  have hLb : (litBytes (.uid u)).length = 9 + (utf8 (encName u.ty)).length + (utf8 u.eid).length := by
    simp [DecodeLits.litBytes, uidKeyBytes, le32_length]; omega
  exact keyIn_uid hb (by omega) (by omega) hoff

/-- The table `tbl` has the literal indices of `canonTbl lits0 tbl0` for some table of UIDs and
    some earlier version `lits0` of the literal table. -/
def CanonTbl (L : Array Lit) (tbl : List (Nat × Nat)) : Prop :=
  ∃ (tbl0 : List (Nat × Nat)) (lits0 : Array Lit), lits0.toList <+: L.toList ∧
    (∀ e ∈ tbl0, (IR.entryUid lits0 e).isSome = true) ∧
    tbl.map Prod.fst = (IR.canonTbl lits0 tbl0).map Prod.fst

theorem entryKey_of_get {L L' : Array Lit} {e e' : Nat × Nat} (h : L[e.1]? = L'[e'.1]?) :
    IR.entryKey L e = IR.entryKey L' e' := by
  simp only [IR.entryKey, IR.entryUid, h]

theorem uid_lens {c : Compiled} (hsz : (c.lits.toList.flatMap litBytes).length ≤ 2^30) {e : Nat}
    {u : EntityUID} (hu : c.lits[e]? = some (.uid u)) :
    (utf8 (encName u.ty)).length < 2^32 ∧ (utf8 u.eid).length < 2^32 := by
  have hsplit := DecodeProgComplete.list_split (DecodeProgComplete.lit_get hu)
  have : (c.lits.toList.flatMap litBytes).length =
      ((c.lits.toList.take e).flatMap litBytes).length + (litBytes (.uid u)).length +
        ((c.lits.toList.drop (e + 1)).flatMap litBytes).length := by
    conv_lhs => rw [hsplit]
    simp [List.flatMap_append]; omega
  have hLb : (litBytes (.uid u)).length = 9 + (utf8 (encName u.ty)).length + (utf8 u.eid).length := by
    simp [DecodeLits.litBytes, uidKeyBytes, le32_length]; omega
  omega

open DecodeProgComplete in
theorem sortOK_of_canon {c : Compiled} (hsz : (c.lits.toList.flatMap litBytes).length ≤ 2^30)
    {vv : Var} {tbl : List (Nat × Nat)} {d : Nat}
    (hk : Decode.LitKind c.lits (.jmpAct vv tbl d)) (hc : CanonTbl c.lits tbl) :
    SortOK (seedLits c.lits).2 (seedLits c.lits).1.data.data.toList (.jmpAct vv tbl d) := by
  simp only [SortOK]
  intro l hl ys hys hfp
  rw [List.forall₂_map_left_iff] at hys
  refine ⟨tbl.map (IR.entryKey c.lits), ?_, ?_⟩
  · have hk' : ∀ e ∈ tbl, ∃ u, c.lits[e.1]? = some (.uid u) := hk
    clear hfp hc hk
    induction hys with
    | nil => exact .nil
    | @cons e y tl ys' hy _ ih =>
      obtain ⟨u, hu⟩ := hk' e (List.mem_cons_self)
      have hek : IR.entryKey c.lits e = IR.uidKey u := by simp [IR.entryKey, IR.entryUid, hu]
      refine .cons ?_ (ih (fun x hx => hk' x (List.mem_cons_of_mem _ hx)))
      rw [hek]
      exact keyIn_of_seeded hl hsz hu hy.1
  · obtain ⟨tbl0, lits0, hpre, hall, hfst⟩ := hc
    have hk' : ∀ e ∈ tbl, ∃ u, c.lits[e.1]? = some (.uid u) := hk
    have hget : ∀ e ∈ IR.canonTbl lits0 tbl0, ∃ u, lits0[e.1]? = some (.uid u) ∧
        c.lits[e.1]? = some (.uid u) := by
      intro e he
      have he0 := IR.mem_canonTbl he
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hall e he0)
      have h1 : lits0[e.1]? = some (.uid u) := by
        simp only [IR.entryUid] at hu
        cases hh : lits0[e.1]? with
        | none => rw [hh] at hu; simp at hu
        | some x =>
          rw [hh] at hu
          cases x <;> simp at hu
          subst hu; rfl
      exact ⟨u, h1, Cedarc.Compiler.lit_of_prefix h1 hpre⟩
    have hb : ∀ e ∈ tbl0, ∀ u, IR.entryUid lits0 e = some u →
        (utf8 (encName u.ty)).length < 2^32 := by
      intro e he u hu
      have h1 : lits0[e.1]? = some (.uid u) := by
        simp only [IR.entryUid] at hu
        cases hh : lits0[e.1]? with
        | none => rw [hh] at hu; simp at hu
        | some x =>
          rw [hh] at hu
          cases x <;> simp at hu
          subst hu; rfl
      exact (uid_lens hsz (Cedarc.Compiler.lit_of_prefix h1 hpre)).1
    have hs := canonTbl_sorted lits0 tbl0 hall hb
    set es := IR.canonTbl lits0 tbl0 with hes
    have hlen : tbl.length = es.length := by
      have := congrArg List.length hfst; simpa using this
    intro j hj
    rw [List.length_map] at hj
    have hjs : j + 1 < es.length := by omega
    have hfst' : ∀ i (h1 : i < tbl.length) (h2 : i < es.length), tbl[i].1 = es[i].1 := by
      intro i h1 h2
      have := congrArg (fun x => x[i]?) hfst
      simpa [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this
    have key : ∀ i (h1 : i < tbl.length) (h2 : i < es.length),
        IR.entryKey c.lits tbl[i] = IR.entryKey lits0 es[i] := by
      intro i h1 h2
      obtain ⟨u, hu0, hu⟩ := hget es[i] (List.getElem_mem h2)
      apply entryKey_of_get
      rw [hfst' i h1 h2, hu, hu0]
    have hlt := List.pairwise_iff_getElem.1 hs j (j + 1) (by omega) hjs (by omega)
    simp only [List.getElem_map]
    rw [key j (by omega) (by omega), key (j + 1) (by omega) (by omega)]
    exact hlt

end CedarxProofs.JmpActSortedOK
