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

import CedarxProofs.CorrectOnBytes
import CedarxProofs.Rec
import CedarcSpec.Thm.SchemaCheck
import CedarcSpec.Thm.CheckedAuthorization
import CedarcSpec.Thm.InsertActions

/-!
# The compiled schema of the kernel

`schema.check_request` and `schema.check_entities` (`kernel/src/schema.rs`) check a packed
request and an indexed store against the tables `decode_schema` reads from the bytes
`Cedarc.Schema.encodeSchema` writes. This file proves them sound against the Lean checker
(`CedarcSpec/Exec/SchemaCheck.lean`): when they return `true`, `checkRequest` holds of the
request, and `checkEntities` of the entities the memory holds with the schema's actions they
lack (`insertActions`), and so (by `Cedarc.Schema.Thm.checked_instance`) the inputs are an
instance of an environment of the schema. The actions are found by bisection
(`find_action_sorted_ok`). `end_to_end_checked` is `CorrectOnBytes.end_to_end` with the two checks
in place of that hypothesis.

The store loaders and `CompiledSchema::check_entities` run `schema.check_entities_closed` instead
of `schema.check_entities`. The theorem `StoreCheck.check_entities_closed_sound` states that if
`check_entities_closed` returns `true`, then `checkEntities` accepts `addActions cs es`: the
entities `es` of the store, with the ancestors of their action entities closed over the schema's
action hierarchy and with the schema's actions they lack. `StoreCheck.check_entities_closed_iff`
states the converse as well.

The proofs are of partial correctness, from `= ok true`: what the checks establish when they
accept. Verus proves that they do not panic and terminate (`verus/verify.sh`).

* `KSR ks cs`: the kernel tables `ks` are the tables `cs` (`NodeR`, `EntryR`, `ActR`).
* `check_value_sound`: `check_value` on node `i`, which denotes the type `t` (`Den`), accepts
  only values (held at the address, `OCorr`) that are instances of `t`. Tags decide the kind of a
  value: a `decimal` is not a `Long`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Data
open Cedarc.Schema Cedarc.Schema.Thm

namespace CedarxProofs.SchemaCheck

open CedarxProofs
open CedarxProofs.Index (ukb kb N st klen ast anc hasData IxOK IndexSem)

/-! ### Results -/

theorem ok_spec {α : Type} {m : Std.Result α} {P : α → Prop} {x : α} (hs : m ⦃ P ⦄)
    (h : m = Result.ok x) : P x := by
  rw [h] at hs; simpa using hs

/-! ### The tables -/

/-- The prefix `[u32 tlen][type]` of the keys of the UIDs of type `ety`. -/
def tyKey (ety : EntityType) : List UInt8 :=
  le32 (utf8 (encName ety)).length.toUInt32 ++ utf8 (encName ety)

/-- The bytes of the span `k` of `bf`. -/
abbrev sb (bf : alloc.vec.Vec Std.U8) (k : schema.Span) : List UInt8 := vbytes bf k.o.val k.n.val

/-- The span `k` is in `bf`, and its bytes are `l`. -/
def SpR (bf : alloc.vec.Vec Std.U8) (k : schema.Span) (l : List UInt8) : Prop :=
  k.o.val + k.n.val ≤ bf.length ∧ sb bf k = l

/-- `[u32 elen][eid]`, the part of a key after the type prefix. -/
def eidKey (e : String) : List UInt8 := le32 (utf8 e).length.toUInt32 ++ utf8 e

theorem uidKeyBytes_eq (ety : EntityType) (e : String) :
    uidKeyBytes (encName ety) e = tyKey ety ++ eidKey e := by
  simp [uidKeyBytes, tyKey, eidKey, List.append_assoc]

theorem SpR.len {bf : alloc.vec.Vec Std.U8} {k : schema.Span} {l : List UInt8} (h : SpR bf k l) :
    k.n.val = l.length := by
  rw [← h.2, vbytes_len h.1]

/-- The eids of a decoded list: `decode_schema` returns `OneOf` only for a list strictly
    increasing in Lean's order on `String` (the order of the UTF-8 bytes, `utf8_lt_iff`), and
    rejects any other list. -/
def EidsR (bf : alloc.vec.Vec Std.U8) (ety : EntityType) : schema.SEids → Eids → Prop
  | .Any, .any => True
  | .OneOf ks, .oneOf es =>
    List.Forall₂ (fun k e => SpR bf k (eidKey e)) ks.val es ∧ es.Pairwise (· < ·)
  | _, _ => False

/-- The eids of the spans of a decoded list. -/
theorem EidsR.spans {bf : alloc.vec.Vec Std.U8} {ety : EntityType} {ke : schema.SEids}
    {es : List String} (h : EidsR bf ety ke (.oneOf es)) :
    ∃ ks, ke = .OneOf ks ∧
      List.Forall₂ (fun k e => SpR bf k (eidKey e)) ks.val es := by
  cases ke with
  | Any => exact h.elim
  | OneOf ks => exact ⟨ks, rfl, h.1⟩

def FieldR (bf : alloc.vec.Vec Std.U8) (f : schema.SField) (g : Attr × Bool × Nat) : Prop :=
  SpR bf f.key (utf8 g.1) ∧ f.req = g.2.1 ∧ f.node.val = g.2.2

variable (bf : alloc.vec.Vec Std.U8) in
def NodeR : schema.SNode → Node → Prop
  | .BoolAny, .boolAny => True
  | .BoolTrue, .boolTrue => True
  | .BoolFalse, .boolFalse => True
  | .Long, .long => True
  | .Str, .string => True
  | .Entity tyk ke, .entity ety eids =>
    (utf8 (encName ety)).length < 2^32 ∧ SpR bf tyk (tyKey ety) ∧ EidsR bf ety ke eids
  | .Set j, .set j' => j.val = j'
  | .Record fs, .record fs' => List.Forall₂ (FieldR bf) fs.val fs'
  | .Decimal, .decimal => True
  | .Datetime, .datetime => True
  | .Duration, .duration => True
  | .Ip, .ipaddr => True
  | _, _ => False

def NodesR (bf : alloc.vec.Vec Std.U8) (ns : alloc.vec.Vec schema.SNode) (ns' : Array Node) : Prop :=
  List.Forall₂ (NodeR bf) ns.val ns'.toList

theorem NodesR.get {bf : alloc.vec.Vec Std.U8} {ns : alloc.vec.Vec schema.SNode} {ns' : Array Node}
    (h : NodesR bf ns ns') {i : Nat} {x : schema.SNode} (hx : ns.val[i]? = some x) :
    ∃ y, ns'[i]? = some y ∧ NodeR bf x y := by
  have hl := h.length_eq
  have hi : i < ns.val.length := (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨_, hxe⟩ := List.getElem?_eq_some_iff.mp hx
  refine ⟨ns'.toList[i]'(by omega), ?_, ?_⟩
  · rw [← Array.getElem?_toList]; exact List.getElem?_eq_getElem _
  · rw [← hxe]; exact List.forall₂_iff_get.mp h |>.2 i hi (by omega)

/-! ### Keys -/

theorem le32_toUInt32_inj {a b : Nat} (ha : a < 2^32) (hb : b < 2^32)
    (h : le32 a.toUInt32 = le32 b.toUInt32) : a = b := by
  have := le32_inj h
  have h1 := congrArg UInt32.toNat this
  simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat'] at h1
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1

/-- A key that starts with the prefix of a type is a key of that type. -/
theorem tyKey_prefix {ty : EntityType} {t e : String} (ht : (utf8 t).length < 2^32)
    (hty : (utf8 (encName ty)).length < 2^32)
    (h : (uidKeyBytes t e).take (tyKey ty).length = tyKey ty) : t = encName ty := by
  simp only [uidKeyBytes, tyKey, List.append_assoc, List.length_append, le32_length] at h
  rw [List.take_append, List.take_of_length_le (by simp only [le32_length]; omega),
    le32_length, Nat.add_sub_cancel_left] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [le32_length])
  have hl := le32_toUInt32_inj ht hty h1
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at h2
  exact utf8_inj h2


section KeyLemmas

/-- `same_slices` is the slice `==` of `core` (a `memcmp`). -/
theorem same_slices_spec (a b : Slice Std.U8) :
    schema.same_slices a b ⦃ r => (r = true ↔ a.val = b.val) ⦄ := by
  unfold schema.same_slices
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ a b (fun x y => by
    simp [liftFun2]))
  intro r hr
  rw [← Slice.eq_iff]
  simpa using hr

/-- `same_bytes`, a copy of `mem.bytes_eq` (`Readers.bytes_eq_spec`) on slices. -/
theorem same_bytes_spec (s1 : alloc.vec.Vec Std.U8) (o1 : Std.Usize)
    (s2 : alloc.vec.Vec Std.U8) (o2 : Std.Usize) (n : Std.Usize) :
    schema.same_bytes s1 o1 s2 o2 n ⦃ b => (b = true ↔
      (o1.val + n.val ≤ s1.length ∧ o2.val + n.val ≤ s2.length ∧
        (s1.val.drop o1.val).take n.val = (s2.val.drop o2.val).take n.val)) ⦄ := by
  unfold schema.same_bytes
  dsimp only
  split
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]; intro h; scalar_tac
  step as ⟨i2, hi2⟩
  split
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]; intro h; scalar_tac
  split
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]; intro _ h; scalar_tac
  step as ⟨i5, hi5⟩
  split
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]; intro _ h; scalar_tac
  have hr1 : o1.val + n.val ≤ s1.length := by scalar_tac
  have hr2 : o2.val + n.val ≤ s2.length := by scalar_tac
  step with alloc.vec.Vec.as_slice_spec alloc.alloc.Global s1 as ⟨t1, ht1⟩
  step as ⟨i6, hi6⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := o1, «end» := i6 } t1 (by scalar_tac) (by simp [Slice.length, ht1]; scalar_tac)
    as ⟨a, ha, ha'⟩
  step with alloc.vec.Vec.as_slice_spec alloc.alloc.Global s2 as ⟨t2, ht2⟩
  step as ⟨i7, hi7⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := o2, «end» := i7 } t2 (by scalar_tac) (by simp [Slice.length, ht2]; scalar_tac)
    as ⟨b, hb, hb'⟩
  apply WP.spec_mono (same_slices_spec a b)
  intro r hr
  rw [hr, ha, hb, ht1, ht2]
  simp only [List.slice, hi6, hi7, Nat.add_sub_cancel_left]
  exact ⟨fun h => ⟨hr1, hr2, h⟩, fun h => h.2.2⟩

/-- `key_is`: the range is the span. -/
theorem key_is_ok {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize} {bf : alloc.vec.Vec Std.U8}
    {k : schema.Span} (h : schema.key_is s ko kl bf k = Result.ok true) :
    kl.val = k.n.val ∧ ko.val + kl.val ≤ s.length ∧ vbytes s ko.val kl.val = sb bf k := by
  unfold schema.key_is at h
  split at h
  · rename_i he
    have hb := ok_spec (same_bytes_spec s ko bf k.o kl) h
    obtain ⟨h1, -, h3⟩ := hb.mp rfl
    refine ⟨by rw [he], h1, ?_⟩
    simp only [sb, vbytes]; rw [h3, he]
  · simp at h

/-- `key_starts`: the range starts with the span. -/
theorem key_starts_ok {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize} {bf : alloc.vec.Vec Std.U8}
    {p : schema.Span} (h : schema.key_starts s ko kl bf p = Result.ok true) :
    p.n.val ≤ kl.val ∧ ko.val + p.n.val ≤ s.length ∧ vbytes s ko.val p.n.val = sb bf p := by
  unfold schema.key_starts at h
  split at h
  · rename_i hle
    have hb := ok_spec (same_bytes_spec s ko bf p.o p.n) h
    obtain ⟨h1, -, h3⟩ := hb.mp rfl
    refine ⟨by scalar_tac, h1, ?_⟩
    simp only [sb, vbytes]; rw [h3]
  · simp at h

/-- `key_in_loop` from `i`: the range is one of the spans at `i` or after. -/
theorem key_in_loop_ok {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize} {bf : alloc.vec.Vec Std.U8}
    {ks : alloc.vec.Vec schema.Span} (i : Std.Usize)
    (h : schema.key_in_loop s ko kl bf ks i = Result.ok true) :
    ∃ j, i.val ≤ j ∧ ∃ (hj : j < ks.length), kl.val = (ks.val[j]'(by scalar_tac)).n.val ∧
      ko.val + kl.val ≤ s.length ∧ vbytes s ko.val kl.val = sb bf (ks.val[j]'(by scalar_tac)) := by
  unfold schema.key_in_loop at h
  dsimp only at h
  split at h
  · rename_i hi
    obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
    have hv' := idx_ok hv
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    have hij : i.val < ks.val.length := (List.getElem?_eq_some_iff.mp hv').1
    have hve : ks.val[i.val] = v := (List.getElem?_eq_some_iff.mp hv').2
    split at h
    · obtain ⟨h1, h2, h3⟩ := key_is_ok (by rw [hb]; subst_vars; rfl)
      exact ⟨i.val, le_refl _, by scalar_tac, by rw [hve]; exact h1, h2, by rw [hve]; exact h3⟩
    · obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
      have e2 : i2.val = i.val + 1 := by have := add_ok hi2; simpa using this
      obtain ⟨j, hj1, hj⟩ := key_in_loop_ok i2 h
      exact ⟨j, by omega, hj⟩
  · simp at h
termination_by ks.length - i.val
decreasing_by
  have := add_ok ‹i + 1#usize = Result.ok _›
  simp at this; scalar_tac

/-- `eid_in_sorted_loop` between `lo` and `hi`: the range is one of the spans. -/
theorem eid_in_sorted_loop_ok {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize}
    {bf : alloc.vec.Vec Std.U8} {ks : alloc.vec.Vec schema.Span} (lo hi : Std.Usize)
    (h : schema.eid_in_sorted_loop s ko kl bf ks lo hi = Result.ok true) :
    ∃ j, ∃ (hj : j < ks.length), kl.val = (ks.val[j]'(by scalar_tac)).n.val ∧
      ko.val + kl.val ≤ s.length ∧ vbytes s ko.val kl.val = sb bf (ks.val[j]'(by scalar_tac)) := by
  unfold schema.eid_in_sorted_loop at h
  split at h
  · rename_i hlh
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok.mp h
    obtain ⟨mid, hmid, h⟩ := bind_eq_ok.mp h
    have e3 := (sub_ok hi3).1
    have e4 : i4.val = i3.val / 2 := Pack.div_ok (by simp) hi4
    have em : mid.val = lo.val + i4.val := add_ok hmid
    have hm1 : mid.val < hi.val := by scalar_tac
    obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
    have hv' := idx_ok hv
    have hij : mid.val < ks.val.length := (List.getElem?_eq_some_iff.mp hv').1
    have hve : ks.val[mid.val] = v := (List.getElem?_eq_some_iff.mp hv').2
    obtain ⟨c, -, h⟩ := bind_eq_ok.mp h
    split at h
    · obtain ⟨h1, h2, h3⟩ := key_is_ok h
      exact ⟨mid.val, by scalar_tac, by rw [hve]; exact h1, h2, by rw [hve]; exact h3⟩
    · split at h
      · exact eid_in_sorted_loop_ok lo mid h
      · split at h
        · obtain ⟨lo1, hlo1, h⟩ := bind_eq_ok.mp h
          have elo : lo1.val = mid.val + 1 := add_ok hlo1
          exact eid_in_sorted_loop_ok lo1 hi h
        · simp at h
  · simp at h
termination_by hi.val - lo.val
decreasing_by all_goals scalar_tac

theorem vbytes_take (s : alloc.vec.Vec Std.U8) (o n m : Nat) (h : m ≤ n) :
    vbytes s o m = (vbytes s o n).take m := by
  simp only [vbytes, ← List.map_take, List.take_take, Nat.min_eq_left h]

theorem vbytes_split (s : alloc.vec.Vec Std.U8) (o a b : Nat) :
    vbytes s o (a + b) = vbytes s o a ++ vbytes s (o + a) b := by
  simp only [vbytes, List.take_add, List.map_append, List.drop_drop]

/-- `key_ok` on a range that holds the key of `(T, E)`: `T` is the type of the node and `E` one
    of its valid eids. -/
theorem key_ok_sound {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize} {bf : alloc.vec.Vec Std.U8}
    {tyk : schema.Span} {ke : schema.SEids} {ety : EntityType} {eids : Eids} {T E : String}
    (h : schema.key_ok s ko kl bf tyk ke = Result.ok true)
    (hty : (utf8 (encName ety)).length < 2^32) (htyk : SpR bf tyk (tyKey ety))
    (hE : EidsR bf ety ke eids)
    (hk : vbytes s ko.val kl.val = uidKeyBytes T E) (hT : (utf8 T).length < 2^32) :
    T = encName ety ∧ eidOk eids E = true := by
  unfold schema.key_ok at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
  split at h
  · subst_vars
    obtain ⟨h1, -, h3⟩ := key_starts_ok hb
    have hlen : tyk.n.val = (tyKey ety).length := htyk.len
    have hT' : T = encName ety := by
      rw [vbytes_take s ko.val kl.val _ h1, hk, htyk.2, hlen] at h3
      exact tyKey_prefix hT hty h3
    refine ⟨hT', ?_⟩
    cases ke with
    | Any =>
      cases eids with
      | any => rfl
      | oneOf _ => exact hE.elim
    | OneOf ks =>
      cases eids with
      | any => exact hE.elim
      | oneOf es =>
        replace hE := hE.1
        simp only at h
        obtain ⟨m, hm, h⟩ := bind_eq_ok.mp h
        split at h
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
          obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
          have e1 : i1.val = ko.val + tyk.n.val := by have := add_ok hi1; simpa using this
          have e2 : i2.val = kl.val - tyk.n.val := (sub_ok hi2).1
          obtain ⟨j, hj, -, -, h3'⟩ : ∃ j, ∃ (hj : j < ks.length),
              i2.val = (ks.val[j]'(by scalar_tac)).n.val ∧ i1.val + i2.val ≤ s.length ∧
              vbytes s i1.val i2.val = sb bf (ks.val[j]'(by scalar_tac)) := by
            unfold schema.eid_in_sorted at h; exact eid_in_sorted_loop_ok _ _ h
          have hl := hE.length_eq
          have hf := (List.forall₂_iff_get.mp hE).2 j (by scalar_tac) (by scalar_tac)
          simp only [List.get_eq_getElem] at hf
          rw [hf.2, e1, e2] at h3'
          have hsplit := vbytes_split s ko.val tyk.n.val (kl.val - tyk.n.val)
          rw [Nat.add_sub_cancel' h1, hk, h3, htyk.2, h3'] at hsplit
          rw [← uidKeyBytes_eq] at hsplit
          obtain ⟨-, e2⟩ := uidKeyBytes_inj hT hty hsplit
          simp only [eidOk, e2, List.contains_iff_mem]
          exact List.getElem_mem _
        · simp at h
  · simp at h

/-- **The loop of `slice_cmp`.** For slices `a` and `b`, `n` the smaller of their lengths and
    `i ≤ n`, the loop from `i` returns the comparison (`cmpBytes`) of the bytes of `a` from `i` with
    the bytes of `b` from `i`. -/
theorem slice_cmp_loop_spec (a b : Slice Std.U8) (n i : Std.Usize)
    (hn : n.val = min a.val.length b.val.length) (hi : i.val ≤ n.val) :
    schema.slice_cmp_loop a b n i ⦃ r =>
      r.val = cmpBytes ((a.val.drop i.val).map toU8) ((b.val.drop i.val).map toU8) ⦄ := by
  unfold schema.slice_cmp_loop
  dsimp only
  split
  · have hia : i.val < a.val.length := by scalar_tac
    have hib : i.val < b.val.length := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    rw [List.drop_eq_getElem_cons hia, List.drop_eq_getElem_cons hib, List.map_cons,
      List.map_cons, ← hx, ← hy, cmpBytes_cons]
    simp only [toU8_lt_iff]
    split
    · simp [*]
    split
    · rename_i hxy hyx
      simp only [WP.spec_ok]; rfl
    · step as ⟨i3, hi3⟩
      apply WP.spec_mono (slice_cmp_loop_spec a b n i3 hn (by scalar_tac))
      intro r hr
      rw [hr, hi3]
  · rename_i hge
    have hin : n.val ≤ i.val := by scalar_tac
    split
    · rename_i hlt
      have e1 : a.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
      have hib : i.val < b.val.length := by scalar_tac
      rw [e1, List.drop_eq_getElem_cons hib]
      simp [cmpBytes]
      omega
    split
    · rename_i _ heq
      have e1 : a.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
      have e2 : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
      rw [e1, e2]
      simp [cmpBytes]
    · rename_i hlt hne
      have e2 : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
      have hia : i.val < a.val.length := by scalar_tac
      rw [e2, List.drop_eq_getElem_cons hia]
      simp [cmpBytes]
      omega
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- **The comparison of slices.** For all slices `a` and `b`, `slice_cmp a b` returns the
    comparison (`cmpBytes`) of the bytes of `a` with the bytes of `b`: 0 if `a` is before `b` in
    lexicographic order, 1 if they are equal, 2 if `a` is after `b`. -/
theorem slice_cmp_spec (a b : Slice Std.U8) :
    schema.slice_cmp a b ⦃ r => r.val = cmpBytes (a.val.map toU8) (b.val.map toU8) ⦄ := by
  unfold schema.slice_cmp
  dsimp only
  split <;> simp only [Aeneas.Std.bind_ok]
  · apply WP.spec_mono (slice_cmp_loop_spec a b _ 0#usize (by scalar_tac) (by simp))
    intro r hr; simpa using hr
  · apply WP.spec_mono (slice_cmp_loop_spec a b _ 0#usize (by scalar_tac) (by simp))
    intro r hr; simpa using hr

/-- `eid_cmp` compares the bytes after the length words, when both ranges hold one. -/
theorem eid_cmp_spec (s : alloc.vec.Vec Std.U8) (ko kl : Std.Usize) (bf : alloc.vec.Vec Std.U8)
    (k : schema.Span) :
    schema.eid_cmp s ko kl bf k ⦃ r =>
      (4 ≤ kl.val → 4 ≤ k.n.val → ko.val + kl.val ≤ s.length → k.o.val + k.n.val ≤ bf.length →
        r.val = cmpBytes (vbytes s (ko.val + 4) (kl.val - 4))
          (vbytes bf (k.o.val + 4) (k.n.val - 4))) ⦄ := by
  have hs := s.property
  have hb := bf.property
  unfold schema.eid_cmp
  dsimp only
  split
  · simp only [WP.spec_ok]; intro h; scalar_tac
  split
  · simp only [WP.spec_ok]; intro _ h; scalar_tac
  split
  · simp only [WP.spec_ok]; intro _ _ h; scalar_tac
  step as ⟨i2, hi2⟩
  split
  · simp only [WP.spec_ok]; intro _ _ h; scalar_tac
  split
  · simp only [WP.spec_ok]; intro _ _ _ h; scalar_tac
  step as ⟨i5, hi5⟩
  split
  · simp only [WP.spec_ok]; intro _ _ _ h; scalar_tac
  step with alloc.vec.Vec.as_slice_spec alloc.alloc.Global s as ⟨t1, ht1⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := i6, «end» := i7 } t1 (by scalar_tac) (by simp [Slice.length, ht1]; scalar_tac)
    as ⟨a, ha, ha'⟩
  step with alloc.vec.Vec.as_slice_spec alloc.alloc.Global bf as ⟨t2, ht2⟩
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := i8, «end» := i9 } t2 (by scalar_tac) (by simp [Slice.length, ht2]; scalar_tac)
    as ⟨b, hb', hb''⟩
  have hea : a.val.map toU8 = vbytes s (ko.val + 4) (kl.val - 4) := by
    have e : i7.val - (ko.val + 4) = kl.val - 4 := by scalar_tac
    rw [ha, ht1]; simp only [List.slice, hi6, e]; rfl
  have heb : b.val.map toU8 = vbytes bf (k.o.val + 4) (k.n.val - 4) := by
    have e : i9.val - (k.o.val + 4) = k.n.val - 4 := by scalar_tac
    rw [hb', ht2]; simp only [List.slice, hi8, e]; rfl
  apply WP.spec_mono (slice_cmp_spec a b)
  intro r hr _ _ _ _
  rw [hr, hea, heb]

/-- The bytes after the length word of the span of an eid are the eid's. -/
theorem eid_bytes {bf : alloc.vec.Vec Std.U8} {k : schema.Span} {e : String}
    (h : SpR bf k (eidKey e)) :
    4 ≤ k.n.val ∧ vbytes bf (k.o.val + 4) (k.n.val - 4) = utf8 e := by
  have hl := h.len
  simp only [eidKey, List.length_append, le32_length] at hl
  refine ⟨by omega, ?_⟩
  rw [← drop_vbytes, show vbytes bf k.o.val k.n.val = eidKey e from h.2]
  simp [eidKey, List.drop_append, le32_length]

end KeyLemmas

/-! ### Canonical values are erased -/

mutual
theorem erase_of_canonical : ∀ (v : Value), Canonical v → InstrSem.erase v = v
  | .prim p, _ => by simp [InstrSem.erase]
  | .ext x, _ => by simp [InstrSem.erase]
  | .set (.mk vs), hc => by
    simp only [Canonical] at hc
    rw [InstrSem.erase, eraseList_of_canonical vs hc.2]
    exact congrArg Value.set (Set.make_elts hc.1)
  | .record (.mk kvs), hc => by
    simp only [Canonical] at hc
    rw [InstrSem.erase, eraseFields_of_canonical kvs hc.2]

theorem eraseList_of_canonical : ∀ (vs : List Value), CanonicalList vs →
    InstrSem.eraseList vs = vs
  | [], _ => by simp [InstrSem.eraseList]
  | v :: vs, hc => by
    simp only [CanonicalList] at hc
    rw [InstrSem.eraseList, erase_of_canonical v hc.1, eraseList_of_canonical vs hc.2]

theorem eraseFields_of_canonical : ∀ (kvs : List (Attr × Value)), CanonicalFields kvs →
    InstrSem.eraseFields kvs = kvs
  | [], _ => by simp [InstrSem.eraseFields]
  | (k, v) :: kvs, hc => by
    simp only [CanonicalFields] at hc
    rw [InstrSem.eraseFields, erase_of_canonical v hc.1, eraseFields_of_canonical kvs hc.2]
end

/-! ### The loops of `check_value` -/

section Loops
variable (st rq li wk bf : alloc.vec.Vec Std.U8) (nodes : alloc.vec.Vec schema.SNode)

/-- `check_set_loop` from `k` returns `true` only if `check_value` returned `true` on every
    element from `k`. -/
theorem check_set_loop_ok (hplat : System.Platform.numBits = 64) {j n : Std.U32}
    {s : alloc.vec.Vec Std.U8} {o : Std.Usize} (ho : o.val < 2^30) (k : Std.U32)
    (h : schema.check_set_loop st rq li wk bf nodes j n s o k = Result.ok true) :
    ∀ k', k.val ≤ k' → k' < n.val → ∃ e : Std.U32,
      (o.val + 5 + k' * 4 + 4 ≤ s.length → toU32 e = readU32 (toBytes s) (o.val + 5 + k' * 4)) ∧
      schema.check_value st rq li wk bf nodes e j = Result.ok true := by
  unfold schema.check_set_loop at h
  split at h
  · rename_i hk
    obtain ⟨e, he, h⟩ := bind_eq_ok.mp h
    have he' := ok_spec (set_elem_spec hplat s o k ho) he
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    split at h
    · obtain ⟨k1, hk1, h⟩ := bind_eq_ok.mp h
      have e1 : k1.val = k.val + 1 := by have := add_ok hk1; simpa using this
      have ih := check_set_loop_ok hplat ho k1 h
      intro k' h1 h2
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · subst e; exact ⟨e, he', by rw [hb]; simp_all⟩
      · exact ih k' (by omega) h2
    · simp at h
  · intro k' h1 h2; scalar_tac
termination_by n.val - k.val
decreasing_by
  have := add_ok ‹k + 1#u32 = Result.ok _›
  simp at this; scalar_tac

/-- `find_field_loop` finds a field whose key is the range. -/
theorem find_field_loop_ok {fs : alloc.vec.Vec schema.SField} {s : alloc.vec.Vec Std.U8}
    {p n len : Std.Usize} (x k : Std.Usize) {y : Std.Usize}
    (h : schema.find_field_loop fs bf s p n len x k = Result.ok (some y)) :
    ∃ f, fs.val[y.val]? = some f ∧ n.val = f.key.n.val ∧ p.val + n.val ≤ s.length ∧
      vbytes s p.val n.val = sb bf f.key := by
  unfold schema.find_field_loop at h
  split at h
  · obtain ⟨f, hf, h⟩ := bind_eq_ok.mp h
    have hf' := idx_ok hf
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    split at h
    · have hy : y = x := by simp at h; exact h.symm
      subst hy
      obtain ⟨h1, h2, h3⟩ := key_is_ok (by rw [hb]; simp_all)
      exact ⟨f, hf', h1, h2, h3⟩
    · obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
      obtain ⟨x1, hx1, h⟩ := bind_eq_ok.mp h
      obtain ⟨k1, hk1, h⟩ := bind_eq_ok.mp h
      exact find_field_loop_ok x1 k1 h
  · simp at h
termination_by len.val - k.val
decreasing_by
  have := add_ok ‹k + 1#usize = Result.ok _›
  simp at this; scalar_tac

/-- `find_field` finds a field whose key is the range. -/
theorem find_field_ok {fs : alloc.vec.Vec schema.SField} {s : alloc.vec.Vec Std.U8}
    {p n hint : Std.Usize} {y : Std.Usize}
    (h : schema.find_field fs bf s p n hint = Result.ok (some y)) :
    ∃ f, fs.val[y.val]? = some f ∧ n.val = f.key.n.val ∧ p.val + n.val ≤ s.length ∧
      vbytes s p.val n.val = sb bf f.key := by
  unfold schema.find_field at h
  obtain ⟨x, -, h⟩ := bind_eq_ok.mp h
  exact find_field_loop_ok bf x 0#usize h

/-- `check_fields_loop` from `k` returns `true` only if every field from `k` has a key that is
    the key of a field of `fs` whose node is below `i`, and `check_value` returned `true` on its
    value with that node. -/
theorem check_fields_loop_ok (hplat : System.Platform.numBits = 64) {i n : Std.U32}
    {fs : alloc.vec.Vec schema.SField} {s : alloc.vec.Vec Std.U8} {o : Std.Usize}
    (ho : o.val < 2^30) (k : Std.U32) (hint : Std.Usize)
    (h : schema.check_fields_loop st rq li wk bf nodes i fs n s o k hint = Result.ok true) :
    ∀ k', k.val ≤ k' → k' < n.val → ∃ (ka va : Std.U32) (f : schema.SField),
      (o.val + 5 + k' * 8 + 8 ≤ s.length →
        toU32 ka = readU32 (toBytes s) (o.val + 5 + k' * 8) ∧
        toU32 va = readU32 (toBytes s) (o.val + 5 + k' * 8 + 4)) ∧
      (∃ y : Std.Usize, fs.val[y.val]? = some f) ∧
      (ka.val % 2^30 + 5 ≤ (segOf st rq li wk ka).length →
        (readU32 (toBytes (segOf st rq li wk ka)) (ka.val % 2^30 + 1)).toNat = f.key.n.val ∧
        ka.val % 2^30 + 5 + f.key.n.val ≤ (segOf st rq li wk ka).length ∧
        vbytes (segOf st rq li wk ka) (ka.val % 2^30 + 5) f.key.n.val = sb bf f.key) ∧
      f.node.val < i.val ∧ schema.check_value st rq li wk bf nodes va f.node = Result.ok true := by
  unfold schema.check_fields_loop at h
  split at h
  · obtain ⟨⟨ka, va⟩, hkv, h⟩ := bind_eq_ok.mp h
    have hkv' := ok_spec (rec_field_spec hplat s o k ho) hkv
    obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
    have hv' := ok_spec (seg_spec st rq li wk ka) hv
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
    have hi1' := ok_spec (off_spec ka) hi1
    have hi1b : i1.val < 2^30 := by rw [hi1']; exact CedarxProofs.mod_lt30 ka
    obtain ⟨⟨p, len⟩, hpl, h⟩ := bind_eq_ok.mp h
    have hpl' := ok_spec (str_view_spec v i1 hi1b) hpl
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok.mp h
    cases o1 with
    | none => simp at h
    | some y =>
      obtain ⟨f, hfy, hlen, hin, hby⟩ := find_field_ok bf ho1
      obtain ⟨f', hf', h⟩ := bind_eq_ok.mp h
      have hf'' := idx_ok hf'
      rw [hfy] at hf''
      cases hf''
      split at h
      · simp at h
      · rename_i hlt
        obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
        split at h
        · obtain ⟨h1', -, h⟩ := bind_eq_ok.mp h
          obtain ⟨k1, hk1, h⟩ := bind_eq_ok.mp h
          have e1 : k1.val = k.val + 1 := by have := add_ok hk1; simpa using this
          have ih := check_fields_loop_ok hplat ho k1 h1' h
          intro k' h1 h2
          rcases Nat.eq_or_lt_of_le h1 with e | e
          · subst e
            subst hv'
            refine ⟨ka, va, f, hkv', ⟨y, hfy⟩, fun h5 => ?_, by scalar_tac, by rw [hb]; simp_all⟩
            obtain ⟨hp, hn⟩ := hpl'
            have hn' := hn (by rw [hi1']; exact h5)
            rw [hi1'] at hn' hp
            rw [hp] at hin hby
            refine ⟨by rw [← hn', hlen], by rw [← hlen]; exact hin, by rw [← hlen]; exact hby⟩
          · exact ih k' (by omega) h2
        · simp at h
  · intro k' h1 h2; scalar_tac
termination_by n.val - k.val
decreasing_by
  have := add_ok ‹k + 1#u32 = Result.ok _›
  simp at this; scalar_tac

/-- `check_required_loop` from `x` returns `true` only if `rec_find` finds the key of every
    required field from `x`. -/
theorem check_required_loop_ok {a : Std.U32} {fs : alloc.vec.Vec schema.SField} (x : Std.Usize)
    (h : schema.check_required_loop st rq li wk bf a fs x = Result.ok true) :
    ∀ x' f, x.val ≤ x' → fs.val[x']? = some f → f.req = true →
      ∃ r, mem.rec_find st rq li wk a bf f.key.o f.key.n = Result.ok (some r) := by
  unfold schema.check_required_loop at h
  dsimp only at h
  split at h
  · rename_i hlt
    obtain ⟨f, hf, h⟩ := bind_eq_ok.mp h
    have hf' := idx_ok hf
    have hfe : fs.val[x.val] = f := (List.getElem?_eq_some_iff.mp hf').2
    split at h
    · rename_i hreq
      obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
      cases o with
      | none => simp at h
      | some r =>
        obtain ⟨x1, hx1, h⟩ := bind_eq_ok.mp h
        have e1 : x1.val = x.val + 1 := by have := add_ok hx1; simpa using this
        have ih := check_required_loop_ok x1 h
        intro x' g h1 h2 hr
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · subst e; rw [hf'] at h2; cases h2; exact ⟨r, ho⟩
        · exact ih x' g (by omega) h2 hr
    · obtain ⟨x1, hx1, h⟩ := bind_eq_ok.mp h
      have e1 : x1.val = x.val + 1 := by have := add_ok hx1; simpa using this
      have ih := check_required_loop_ok x1 h
      intro x' g h1 h2 hr
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · subst e; rw [hf'] at h2; cases h2; simp_all
      · exact ih x' g (by omega) h2 hr
  · intro x' g h1 h2
    have := (List.getElem?_eq_some_iff.mp h2).1
    scalar_tac
termination_by fs.length - x.val
decreasing_by
  all_goals (have := add_ok ‹x + 1#usize = Result.ok _›; simp at this; scalar_tac)

end Loops

/-! ### `check_value` -/

section Value
variable (st rq li wk bf : alloc.vec.Vec Std.U8) (nodes : alloc.vec.Vec schema.SNode)

/-- What node `y` at `i` denotes. -/
def DenOf (s : Schema) (ns : Array Node) (i : Nat) : Node → CedarType → Prop
  | .boolAny, t => t = .bool .anyBool
  | .boolTrue, t => t = .bool .tt
  | .boolFalse, t => t = .bool .ff
  | .long, t => t = .int
  | .string, t => t = .string
  | .entity ety eids, t => t = .entity ety ∧ eids = eidsOf s ety
  | .set j, t => ∃ t', t = .set t' ∧ j < i ∧ Den s ns j t'
  | .record fs, t => ∃ rty : RecordType, t = .record rty ∧ KeySorted rty.toList ∧
      fs.length = rty.toList.length ∧
      (∀ p ∈ fs.zip rty.toList, p.1.1 = p.2.1 ∧ p.1.2.1 = p.2.2.isRequired ∧ p.1.2.2 < i) ∧
      (∀ p ∈ fs.zip rty.toList, Den s ns p.1.2.2 p.2.2.getType)
  | .decimal, t => t = .ext .decimal
  | .datetime, t => t = .ext .datetime
  | .duration, t => t = .ext .duration
  | .ipaddr, t => t = .ext .ipAddr

theorem den_inv {s : Schema} {ns : Array Node} {i : Nat} {t : CedarType} {y : Node}
    (hd : Den s ns i t) (hy : ns[i]? = some y) : DenOf s ns i y t := by
  cases hd with
  | set h hj hd' => rw [hy] at h; cases h; exact ⟨_, rfl, hj, hd'⟩
  | record h hs hl hz hd' => rw [hy] at h; cases h; exact ⟨_, rfl, hs, hl, hz, hd'⟩
  | _ h => rw [hy] at h; cases h; first | rfl | exact ⟨rfl, rfl⟩

theorem tag_eq {a : Std.U32} {v : Value} (hv : OCorr (Mem.ofVecs st rq li wk) v (toU32 a))
    {t : Std.U8} (ht : toU8 t = readU8 (toBytes (segOf st rq li wk a)) (a.val % 2^30)) :
    toU8 t = valTag v := by
  rw [ht, ← hv.tag]; simp only [Mem.tag, seg_ofVecs, off_toU32]

/-- If `check_value` accepts the canonical value `v` at the node `i` that denotes `t`, then
    `v` is an instance of `t`. -/
theorem check_value_sound (hplat : System.Platform.numBits = 64) {s : Schema}
    {cs : CompiledSchema} (hN : NodesR bf nodes cs.nodes) :
    ∀ (n : Nat) (i : Std.U32), i.val < n → ∀ (a : Std.U32) (v : Value) (t : CedarType),
    schema.check_value st rq li wk bf nodes a i = Result.ok true →
    Den s cs.nodes i.val t → OCorr (Mem.ofVecs st rq li wk) v (toU32 a) → Canonical v →
    instanceOfType v t s = true
  | 0, i, hi, _, _, _, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, a, v, t, h, hd, hv, hc => by
    rw [schema.check_value] at h
    simp only [lift, Std.bind_ok] at h
    split at h
    · simp at h
    rename_i hlen
    obtain ⟨sg, hsg, hA⟩ := bind_eq_ok.mp h
    clear h
    have hsg' := ok_spec (seg_spec st rq li wk a) hsg
    obtain ⟨o, ho, hB⟩ := bind_eq_ok.mp hA
    clear hA
    have ho' := ok_spec (off_spec a) ho
    obtain ⟨tg, htg, hC⟩ := bind_eq_ok.mp hB
    clear hB
    have htg' := (ok_spec (tag_at_spec sg o) htg).1
    subst hsg'
    rw [ho'] at htg'
    have htv := tag_eq st rq li wk hv htg'
    obtain ⟨x, hx, h⟩ := bind_eq_ok.mp hC
    clear hC
    have hx' := idx_ok hx
    rw [U32.cast_Usize_val_eq] at hx'
    obtain ⟨y, hy, hxy⟩ := hN.get hx'
    have hD := den_inv hd hy
    have hob : o.val < 2^30 := by rw [ho']; exact mod_lt30 a
    have hsz := hv.off_lt
    simp only [Mem.off, Mem.size, seg_ofVecs, toU32_toNat, toBytes_size] at hsz
    rw [← ho'] at hsz
    cases x with
    | BoolAny =>
      cases y <;> simp only [NodeR] at hxy
      dsimp only at h
      simp only [DenOf] at hD; subst hD
      have e := ok_inj h; simp only [decide_eq_true_eq] at e; subst e
      rw [toU8_TAG_BOOL] at htv
      obtain ⟨b, rfl⟩ := valTag_bool htv.symm
      simp [instanceOfType, instanceOfBoolType]
    | BoolTrue =>
      cases y <;> simp only [NodeR] at hxy
      dsimp only at h
      simp only [DenOf] at hD; subst hD
      split at h
      · rename_i e; subst e
        rw [toU8_TAG_BOOL] at htv
        obtain ⟨b, rfl⟩ := valTag_bool htv.symm
        have hr := ok_spec (read_bool_spec _ o hob) h
        have hm := hv.mcorr
        simp only [MCorr, Mem.readBool, seg_ofVecs, off_toU32] at hm
        rw [← ho'] at hm
        have : b = true := by rw [← hm.2.2, ← hr]
        subst this
        simp [instanceOfType, instanceOfBoolType]
      · simp at h
    | BoolFalse =>
      cases y <;> simp only [NodeR] at hxy
      dsimp only at h
      simp only [DenOf] at hD; subst hD
      split at h
      · rename_i e; subst e
        rw [toU8_TAG_BOOL] at htv
        obtain ⟨b, rfl⟩ := valTag_bool htv.symm
        obtain ⟨c, hcr, h⟩ := bind_eq_ok.mp h
        have hr := ok_spec (read_bool_spec _ o hob) hcr
        have hm := hv.mcorr
        simp only [MCorr, Mem.readBool, seg_ofVecs, off_toU32] at hm
        rw [← ho'] at hm
        have e2 := ok_inj h
        simp only [decide_eq_true_eq] at e2
        have : b = false := by rw [← hm.2.2, ← hr]; simpa using e2
        subst this
        simp [instanceOfType, instanceOfBoolType]
      · simp at h
    | Long =>
      cases y <;> simp only [NodeR] at hxy
      dsimp only at h
      simp only [DenOf] at hD; subst hD
      have e := ok_inj h; simp only [decide_eq_true_eq] at e; subst e
      rw [toU8_TAG_INT] at htv
      obtain ⟨_, rfl⟩ := valTag_int htv.symm
      simp [instanceOfType]
    | Str =>
      cases y <;> simp only [NodeR] at hxy
      dsimp only at h
      simp only [DenOf] at hD; subst hD
      have e := ok_inj h; simp only [decide_eq_true_eq] at e; subst e
      rw [toU8_TAG_STR] at htv
      obtain ⟨_, rfl⟩ := valTag_str htv.symm
      simp [instanceOfType]
    | Decimal =>
      cases y <;> simp only [NodeR] at hxy
      dsimp only at h
      simp only [DenOf] at hD; subst hD
      have e := ok_inj h; simp only [decide_eq_true_eq] at e; subst e
      rw [toU8_TAG_DEC] at htv
      rcases v with ⟨_|_|_|_⟩ | _ | _ | ⟨_|_|_|_⟩ <;>
        (simp only [valTag] at htv; try exact absurd htv (by decide))
      simp [instanceOfType, instanceOfExtType]
    | Datetime =>
      cases y <;> simp only [NodeR] at hxy
      dsimp only at h
      simp only [DenOf] at hD; subst hD
      have e := ok_inj h; simp only [decide_eq_true_eq] at e; subst e
      rw [toU8_TAG_DT] at htv
      rcases v with ⟨_|_|_|_⟩ | _ | _ | ⟨_|_|_|_⟩ <;>
        (simp only [valTag] at htv; try exact absurd htv (by decide))
      simp [instanceOfType, instanceOfExtType]
    | Duration =>
      cases y <;> simp only [NodeR] at hxy
      dsimp only at h
      simp only [DenOf] at hD; subst hD
      have e := ok_inj h; simp only [decide_eq_true_eq] at e; subst e
      rw [toU8_TAG_DUR] at htv
      rcases v with ⟨_|_|_|_⟩ | _ | _ | ⟨_|_|_|_⟩ <;>
        (simp only [valTag] at htv; try exact absurd htv (by decide))
      simp [instanceOfType, instanceOfExtType]
    | Ip =>
      cases y <;> simp only [NodeR] at hxy
      dsimp only at h
      simp only [DenOf] at hD; subst hD
      have e := ok_inj h; simp only [decide_eq_true_eq] at e; subst e
      rw [toU8_TAG_IP] at htv
      obtain ⟨_, rfl⟩ := valTag_ip htv.symm
      simp [instanceOfType, instanceOfExtType]
    | Entity tyk ke =>
      cases y <;> simp only [NodeR] at hxy
      dsimp only at h
      rename_i ety eids
      obtain ⟨hty, htyk, hE⟩ := hxy
      obtain ⟨rfl, rfl⟩ := hD
      split at h
      · simp at h
      rename_i htu
      have htu' : tg = mem.TAG_UID := UScalar.eq_of_val_eq (by simpa using htu)
      subst htu'
      rw [toU8_TAG_UID] at htv
      obtain ⟨u, rfl⟩ := valTag_uid htv.symm
      obtain ⟨⟨ko, kl⟩, hk, h⟩ := bind_eq_ok.mp h
      have hm := hv.mcorr
      have hK := ok_spec (uid_key_at st rq li wk hplat a o u ho' hm) hk
      have hT : (utf8 (encName u.ty)).length < 2^32 := by
        simp only [MCorr, MUidAt] at hm
        rw [← hm.2.2.1]; exact UInt32.toNat_lt _
      obtain ⟨e1, e2⟩ := key_ok_sound h hty htyk hE hK.2 hT
      have e3 : u.ty = ety := encName_inj e1
      simp only [instanceOfType, instanceOfEntityType_eq, e3, beq_self_eq_true, Bool.true_and]
      exact e2
    | Set j =>
      cases y <;> simp only [NodeR] at hxy
      dsimp only at h
      rename_i j'
      obtain ⟨t', rfl, hj, hdj⟩ := hD
      split at h
      · simp at h
      rename_i hts
      have hts' : tg = mem.TAG_SET := UScalar.eq_of_val_eq (by simpa using hts)
      subst hts'
      rw [toU8_TAG_SET] at htv
      obtain ⟨vs, rfl⟩ := valTag_set htv.symm
      split at h
      · simp at h
      rename_i hji
      obtain ⟨c, hcn, hS⟩ := bind_eq_ok.mp h
      clear h
      have hcv := hv
      simp only [OCorr] at hcv
      obtain ⟨-, hb, hcnt, -, hall, -⟩ := hcv
      simp only [Mem.off, Mem.size, Mem.count, seg_ofVecs, toU32_toNat, toBytes_size] at hb hcnt
      rw [← ho'] at hb hcnt
      have hc' := ok_spec (count_spec _ o hob) hcn (by omega)
      have hcval : c.val = vs.length := by rw [← hcnt, ← hc', toU32_toNat]
      rw [schema.check_set] at hS
      obtain ⟨sg2, hsg2, hS2⟩ := bind_eq_ok.mp hS
      have := ok_spec (seg_spec st rq li wk a) hsg2; subst this
      obtain ⟨o2, ho2, hS3⟩ := bind_eq_ok.mp hS2
      have := ok_spec (off_spec a) ho2
      have ho2e : o2 = o := by apply UScalar.eq_of_val_eq; rw [this, ho']
      subst ho2e
      have hL := check_set_loop_ok st rq li wk bf nodes hplat hob 0#u32 hS3
      have hcs : CanonicalList vs := hc.2
      simp only [instanceOfType]
      rw [Set.all₁_eq_all (f := (instanceOfType · _ s))]
      simp only [Set.all, List.all_eq_true]
      intro x hx
      obtain ⟨e, he, hxe⟩ := OAllIn_iff.mp hall x hx
      obtain ⟨k, hk, rfl⟩ := mem_setElems.mp he
      simp only [Mem.count, seg_ofVecs, off_toU32] at hk
      rw [← ho'] at hk
      obtain ⟨e', he', hce⟩ := hL k (Nat.zero_le _) (by rw [hcval, ← hcnt]; exact hk)
      have he'' := he' (by rw [hcval] at *; omega)
      rw [setElem_ofVecs, ← ho', ← he''] at hxe
      have hjv : j.val = j' := hxy
      have hjn : j.val < n := by scalar_tac
      exact check_value_sound hplat hN n j hjn e' x t' hce (hjv ▸ hdj) hxe
        (CanonicalList_iff.mp hcs x hx)
    | Record fs =>
      cases y <;> simp only [NodeR] at hxy
      dsimp only at h
      rename_i fs'
      obtain ⟨rty, rfl, hks, hfl, hz, hdz⟩ := hD
      split at h
      · simp at h
      rename_i htr
      have htr' : tg = mem.TAG_REC := UScalar.eq_of_val_eq (by simpa using htr)
      subst htr'
      rw [toU8_TAG_REC] at htv
      obtain ⟨kvs, rfl⟩ := valTag_rec htv.symm
      obtain ⟨c, hcn, hR1⟩ := bind_eq_ok.mp h
      clear h
      obtain ⟨b, hb, hR2⟩ := bind_eq_ok.mp hR1
      clear hR1
      have hcv := hv
      simp only [OCorr] at hcv
      obtain ⟨-, hbd, hcnt, -, hflds⟩ := hcv
      obtain ⟨hlr, hfl1⟩ := OFields_iff.mp hflds
      simp only [Mem.off, Mem.size, Mem.count, seg_ofVecs, toU32_toNat, toBytes_size] at hbd hcnt
      rw [← ho'] at hbd hcnt
      have hc' := ok_spec (count_spec _ o hob) hcn (by omega)
      have hcval : c.val = kvs.length := by rw [← hcnt, ← hc', toU32_toNat]
      split at hR2
      · rename_i hbt
        subst hbt
        rw [schema.check_fields] at hb
        obtain ⟨sg2, hsg2, hF2⟩ := bind_eq_ok.mp hb
        have := ok_spec (seg_spec st rq li wk a) hsg2; subst this
        obtain ⟨o2, ho2, hF3⟩ := bind_eq_ok.mp hF2
        have := ok_spec (off_spec a) ho2
        have ho2e : o2 = o := by apply UScalar.eq_of_val_eq; rw [this, ho']
        subst ho2e
        have hL := check_fields_loop_ok st rq li wk bf nodes hplat hob 0#u32 0#usize hF3
        have hQ := check_required_loop_ok st rq li wk bf 0#usize hR2
        have hcf : CanonicalFields kvs := hc.2
        have hwf : (Map.mk kvs).WellFormed := hc.1
        have hlz : fs'.length = rty.toList.length := hfl
        have hl2 := hxy.length_eq
        rw [instanceOfType_record_iff s _ rty hks]
        refine ⟨fun kv hkv => ?_, fun xr hxr hreq => ?_⟩
        · -- every field of the value is a field of the type, of its type
          simp only [Map.toList] at hkv
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hkv
          obtain ⟨ka, va, f, hkav, ⟨yy, hfy⟩, hkey, hfn, hcvf⟩ :=
            hL k (Nat.zero_le _) (by rw [hcval]; exact hk)
          obtain ⟨hka, hva⟩ := hkav (by omega)
          have hrf := recField_ofVecs st rq li wk a k
          rw [← ho', ← hka, ← hva] at hrf
          have hf1 := hfl1 k hk
          rw [getElem_recFields _ _ _ (by rw [hlr]; exact hk), hrf] at hf1
          obtain ⟨hstr, hval⟩ := hf1
          -- the key bytes
          have hstr' := hstr
          simp only [MStrAt, Mem.strLen, Mem.off, Mem.size, seg_ofVecs, toU32_toNat, toBytes_size,
            bytesAt_toBytes] at hstr'
          obtain ⟨hk1, hk2, hk3⟩ := hkey (by have := hstr'.1; omega)
          rw [hk1] at hstr'
          have hkb : sb bf f.key = utf8 kvs[k].1 := by rw [← hk3, ← hstr'.2]; rfl
          -- the field of the node
          have hyl : yy.val < fs.val.length := (List.getElem?_eq_some_iff.mp hfy).1
          have hfe : fs.val[yy.val] = f := (List.getElem?_eq_some_iff.mp hfy).2
          have hFR := (List.forall₂_iff_get.mp hxy).2 yy.val hyl (by omega)
          simp only [List.get_eq_getElem, hfe] at hFR
          obtain ⟨hFk, -, hFn⟩ := hFR
          have hmz : (fs'[yy.val]'(by omega), rty.toList[yy.val]'(by omega)) ∈ fs'.zip rty.toList := by
            rw [List.mem_iff_getElem]
            exact ⟨yy.val, by simp; omega, by simp⟩
          obtain ⟨hz1, -, -⟩ := hz _ hmz
          have hdy := hdz _ hmz
          refine ⟨rty.toList[yy.val]'(by omega), List.getElem_mem _, ?_, ?_⟩
          · simp only at hz1 ⊢
            rw [← hz1]
            exact (utf8_inj (hFk.2.symm.trans hkb))
          · simp only at hdy
            rw [← hFn] at hdy
            exact check_value_sound hplat hN n f.node (by scalar_tac) va _ _ hcvf hdy hval
              (CanonicalFields_iff.mp hcf _ (List.getElem_mem _))
        · -- every required field of the type is a field of the value
          obtain ⟨yy, hyy, rfl⟩ := List.mem_iff_getElem.mp hxr
          have hyf : yy < fs.val.length := by omega
          have hmz : (fs'[yy]'(by omega), rty.toList[yy]) ∈ fs'.zip rty.toList := by
            rw [List.mem_iff_getElem]
            exact ⟨yy, by simp; omega, by simp⟩
          obtain ⟨hz1, hz2, -⟩ := hz _ hmz
          have hFR := (List.forall₂_iff_get.mp hxy).2 yy hyf (by omega)
          simp only [List.get_eq_getElem] at hFR
          obtain ⟨hFk, hFr, -⟩ := hFR
          simp only at hz1 hz2
          obtain ⟨r, hr⟩ := hQ yy (fs.val[yy]) (Nat.zero_le _) (List.getElem?_eq_getElem hyf)
            (by rw [hFr, hz2]; exact hreq)
          unfold mem.rec_find at hr
          have hkey : vbytes bf (fs.val[yy]).key.o.val (fs.val[yy]).key.n.val =
              utf8 (rty.toList[yy]).1 := by
            rw [← hz1, ← hFk.2]
          have hsp := ok_spec (rec_find_at_corr st rq li wk hplat bf (fs.val[yy]).key.o
            (fs.val[yy]).key.n core.num.U32.MAX (rty.toList[yy]).1 hv hwf
            hFk.1 hkey) hr
          obtain ⟨w, hw, -⟩ := hsp
          exact ⟨_, Map.find?_mem_toList hw, rfl⟩
      · simp at hR2

end Value

/-! ### The whole tables -/

def EntryR (bf : alloc.vec.Vec Std.U8) (x : schema.SEntry) (e : Cedarc.Schema.EntityEntry) : Prop :=
  (utf8 (encName e.ety)).length < 2^32 ∧ SpR bf x.tyk (tyKey e.ety) ∧ EidsR bf e.ety x.eids e.eids ∧
  x.attrs.val = e.attrs ∧ x.ancestors.val.map (·.val) = e.ancestors ∧
  x.tags.map (·.val) = e.tags

def ActR (bf : alloc.vec.Vec Std.U8) (x : schema.SAction) (a : ActionEntry) : Prop :=
  (utf8 (encName a.uid.ty)).length < 2^32 ∧ SpR bf x.key (ukb a.uid) ∧
  List.Forall₂ (fun k u => SpR bf k (ukb u) ∧ (utf8 (encName u.ty)).length < 2^32)
    x.ancestors.val a.ancestors ∧
  x.principals.val.map (·.val) = a.principals ∧ x.resources.val.map (·.val) = a.resources ∧
  x.context.val = a.context

/-- The kernel tables `ks` are the tables `cs`. -/
def KSR (ks : schema.KSchema) (cs : CompiledSchema) : Prop :=
  NodesR ks.bytes ks.nodes cs.nodes ∧ List.Forall₂ (EntryR ks.bytes) ks.ets.val cs.ets ∧
  List.Forall₂ (ActR ks.bytes) ks.acts.val cs.acts

/-- Two UIDs with the same key bytes, whose types have fewer than `2^32` bytes, are equal. -/
theorem uid_of_key {u v : EntityUID} (hu : (utf8 (encName u.ty)).length < 2^32)
    (hv : (utf8 (encName v.ty)).length < 2^32) (h : ukb u = ukb v) : u = v := by
  obtain ⟨e1, e2⟩ := uidKeyBytes_inj hu hv h
  have := encName_inj e1
  cases u; cases v; simp_all

theorem forall₂_get {α β} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂)
    {i : Nat} {x : α} (hx : l₁[i]? = some x) : ∃ y, l₂[i]? = some y ∧ R x y := by
  have hl := h.length_eq
  have hi : i < l₁.length := (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨_, hxe⟩ := List.getElem?_eq_some_iff.mp hx
  refine ⟨l₂[i]'(by omega), List.getElem?_eq_getElem _, ?_⟩
  rw [← hxe]; exact (List.forall₂_iff_get.mp h).2 i hi (by omega)

/-- The actions of `cs` have distinct UIDs. -/
def ActsDistinct (cs : CompiledSchema) : Prop :=
  ∀ (i j : Nat) (hi : i < cs.acts.length) (hj : j < cs.acts.length),
    (cs.acts[i]).uid = (cs.acts[j]).uid → i = j

theorem sortedBy_pairwise {α β} [LT α] [DecidableLT α] [StrictLT α] :
    ∀ {l : List (α × β)}, l.SortedBy Prod.fst → l.Pairwise (fun a b => a.1 < b.1)
  | [], _ => List.Pairwise.nil
  | _ :: _, h =>
    List.Pairwise.cons (fun y hy => List.sortedBy_implies_head_lt_tail h y hy)
      (sortedBy_pairwise (List.tail_sortedBy h))

/-- When the schema has an environment, the actions of `cs` have distinct UIDs:
    `validateWellFormed` holds in it, so the action schema is a well-formed map. -/
theorem acts_distinct_env {s : Schema} {cs : CompiledSchema} (hcs : compileSchema s = .ok cs)
    {env : TypeEnv} (henv : env ∈ s.environments) : ActsDistinct cs := by
  obtain ⟨hwfS, -, hA⟩ := compileSchema_ok hcs
  unfold Schema.validateWellFormed at hwfS
  have hok := (forM_ok_iff _ _).mp hwfS env henv
  have hwfE := Cedar.Thm.env_validate_well_formed_is_sound hok
  have hwf : Map.WellFormed s.acts := by
    have := hwfE.2.1.1
    rwa [(Cedar.Thm.mem_environments henv).2.1] at this
  have hsrt := sortedBy_pairwise (Map.wf_iff_sorted.mp hwf)
  have hl := hA.length_eq
  rw [List.pairwise_iff_getElem] at hsrt
  have hu : ∀ (i : Nat) (hi : i < cs.acts.length),
      (cs.acts[i]).uid = (s.acts.toList[i]'(by omega)).1 := by
    intro i hi
    exact ((List.forall₂_iff_get.mp hA).2 i hi (by omega)).1
  intro i j hi hj e
  rw [hu i hi, hu j hj] at e
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact absurd e (by have := hsrt i j (by omega) (by omega) hij; intro e'; rw [e'] at this; exact StrictLT.irreflexive _ this)
  · rfl
  · exact absurd e.symm (by have := hsrt j i (by omega) (by omega) hij; intro e'; rw [e'] at this; exact StrictLT.irreflexive _ this)

/-- A request the Lean checker accepts is in some environment of the schema. -/
theorem env_of_checkRequest {s : Schema} {cs : CompiledSchema} (hcs : compileSchema s = .ok cs)
    {req : Request} (hc : Canonical (.record req.context)) (h : checkRequest cs req = true) :
    ∃ env, env ∈ s.environments := by
  have hv := (checkRequest_iff hcs hc).mp h
  have hany : s.environments.any (requestMatchesEnvironment · req) = true := by
    unfold validateRequest at hv
    split at hv
    · assumption
    · cases hv
  obtain ⟨env, henv, -⟩ := List.any_eq_true.mp hany
  exact ⟨env, henv⟩

section Request
variable (st rq li wk bf : alloc.vec.Vec Std.U8)

theorem check_any_loop_ok {nodes : alloc.vec.Vec schema.SNode} {a : Std.U32}
    {is : alloc.vec.Vec Std.U32} (j : Std.Usize)
    (h : schema.check_any_loop st rq li wk bf nodes a is j = Result.ok true) :
    ∃ (j' : Nat) (c : Std.U32), is.val[j']? = some c ∧
      schema.check_value st rq li wk bf nodes a c = Result.ok true := by
  unfold schema.check_any_loop at h
  dsimp only at h
  split at h
  · obtain ⟨c, hc, h1⟩ := bind_eq_ok.mp h
    obtain ⟨b, hb, h2⟩ := bind_eq_ok.mp h1
    split at h2
    · exact ⟨j.val, c, idx_ok hc, by rw [hb]; simp_all⟩
    · obtain ⟨j1, -, h3⟩ := bind_eq_ok.mp h2
      exact check_any_loop_ok j1 h3
  · simp at h
termination_by is.length - j.val
decreasing_by
  have := add_ok ‹j + 1#usize = Result.ok _›
  simp at this; scalar_tac

/-- The bisection of `find_action_sorted` returns only a position of `acts` whose key is the
    searched key. Where it looks does not matter. -/
theorem find_action_sorted_loop_ok {acts : alloc.vec.Vec schema.SAction}
    {order : alloc.vec.Vec Std.U32} {s bf : alloc.vec.Vec Std.U8} {ko kl : Std.Usize}
    (lo hi : Std.Usize) {r : Option Std.Usize}
    (h : schema.find_action_sorted_loop acts order s ko kl bf lo hi = Result.ok r) :
    ∀ y, r = some y → ∃ act, acts.val[y.val]? = some act ∧
      schema.key_is s ko kl bf act.key = Result.ok true := by
  unfold schema.find_action_sorted_loop at h
  dsimp only at h
  split at h
  · rename_i hlh
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok.mp h
    obtain ⟨mid, hmid, h⟩ := bind_eq_ok.mp h
    obtain ⟨i5, -, h⟩ := bind_eq_ok.mp h
    simp only [lift, Std.bind_ok] at h
    have e3 := (sub_ok hi3).1
    have e4 : i4.val = i3.val / 2 := Pack.div_ok (by simp) hi4
    have em : mid.val = lo.val + i4.val := add_ok hmid
    have hm1 : mid.val < hi.val := by scalar_tac
    split at h
    · intro y hy; cases ok_inj h; cases hy
    obtain ⟨act, hact, h⟩ := bind_eq_ok.mp h
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    split at h
    · intro y hy
      cases ok_inj h
      cases hy
      subst_vars
      exact ⟨act, idx_ok hact, hb⟩
    · obtain ⟨c, -, h⟩ := bind_eq_ok.mp h
      split at h
      · exact find_action_sorted_loop_ok lo mid h
      · split at h
        · obtain ⟨lo1, hlo1, h⟩ := bind_eq_ok.mp h
          have elo : lo1.val = mid.val + 1 := add_ok hlo1
          exact find_action_sorted_loop_ok lo1 hi h
        · intro y hy; cases ok_inj h; cases hy
  · intro y hy; cases ok_inj h; cases hy
termination_by hi.val - lo.val
decreasing_by all_goals scalar_tac

/-- **`find_action_sorted` is sound.** It returns only a position of `ks.acts` whose key is the
    searched key. -/
theorem find_action_sorted_ok {ks : schema.KSchema} {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize}
    {r : Option Std.Usize} (h : schema.find_action_sorted ks s ko kl = Result.ok r) :
    ∀ y, r = some y → ∃ act, ks.acts.val[y.val]? = some act ∧
      schema.key_is s ko kl ks.bytes act.key = Result.ok true := by
  unfold schema.find_action_sorted at h
  exact find_action_sorted_loop_ok _ _ h

/-- An entity node of an action's list, checked by `check_value` on a UID. -/
theorem chk_entNodes (hplat : System.Platform.numBits = 64) {s : Schema} {cs : CompiledSchema}
    {nodes : alloc.vec.Vec schema.SNode} (hN : NodesR bf nodes cs.nodes) {is : List Nat}
    {ts : List EntityType} (he : EntNodes s cs.nodes is ts) {kis : alloc.vec.Vec Std.U32}
    (hk : kis.val.map (·.val) = is) {a : Std.U32} {u : EntityUID}
    (hu : OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) (toU32 a))
    (h : schema.check_any st rq li wk bf nodes a kis = Result.ok true) :
    is.any (chk cs · (.prim (.entityUID u))) = true := by
  obtain ⟨j, c, hc, hv⟩ := check_any_loop_ok st rq li wk bf 0#usize h
  have hj : j < kis.val.length := (List.getElem?_eq_some_iff.mp hc).1
  have hci : is[j]? = some c.val := by rw [← hk]; simp [hc]
  obtain ⟨t, -, hnt⟩ := forall₂_get he hci
  have hd : Den s cs.nodes c.val (.entity t) := .entity hnt
  have hi := check_value_sound st rq li wk bf nodes hplat hN (c.val + 1) c (by omega) a _ _ hv hd hu
    (by simp [Canonical])
  rw [List.any_eq_true]
  refine ⟨c.val, List.mem_of_getElem? hci, ?_⟩
  rw [chk_correct hd (by simp [Canonical])]
  exact hi

/-- **The request check is sound.** If `check_request` accepts the packed request, the Lean
    checker accepts the request. -/
theorem check_request_sound (hplat : System.Platform.numBits = 64) {s : Schema}
    {cs : CompiledSchema} (hcs : compileSchema s = .ok cs) {ks : schema.KSchema} (hK : KSR ks cs)
    {req : Request} {vars : exec.Vars} (hR : Pack.ReqR rq req vars)
    (hc : Canonical (.record req.context))
    (h : schema.check_request ks st rq li wk vars = Result.ok true) :
    checkRequest cs req = true := by
  obtain ⟨-, -, hA⟩ := compileSchema_ok hcs
  unfold schema.check_request at h
  obtain ⟨sa, hsa, h1⟩ := bind_eq_ok.mp h
  have := ok_spec (seg_spec st rq li wk vars.action) hsa; subst this
  obtain ⟨o, ho, h2⟩ := bind_eq_ok.mp h1
  have ho' := ok_spec (off_spec vars.action) ho
  obtain ⟨⟨ko, kl⟩, hk, h3⟩ := bind_eq_ok.mp h2
  have hRa := (hR.action st li wk).mcorr
  have hK' := ok_spec (uid_key_at st rq li wk hplat vars.action o req.action ho' hRa) hk
  have hTa : (utf8 (encName req.action.ty)).length < 2^32 := by
    simp only [MCorr, MUidAt] at hRa
    rw [← hRa.2.2.1]; exact UInt32.toNat_lt _
  obtain ⟨o1, ho1, h4⟩ := bind_eq_ok.mp h3
  cases o1 with
  | none => simp at h4
  | some x0 =>
  obtain ⟨act, hact, hkey⟩ := find_action_sorted_ok ho1 x0 rfl
  dsimp only at h4
  obtain ⟨act', hact', h5⟩ := bind_eq_ok.mp h4
  have := idx_ok hact'; rw [hact] at this; cases this
  obtain ⟨b1, hp, h6⟩ := bind_eq_ok.mp h5
  split at h6
  swap
  · simp at h6
  obtain ⟨b2, hr, h7⟩ := bind_eq_ok.mp h6
  split at h7
  swap
  · simp at h7
  have hctx := h7
  subst_vars
  generalize hxv : x0.val = x at hact
  obtain ⟨a, ha, hAR⟩ := forall₂_get hK.2.2 hact
  obtain ⟨hTu, hkb, -, hpr, hrs, hcx⟩ := hAR
  have hl := hA.length_eq
  have hx : x < cs.acts.length := (List.getElem?_eq_some_iff.mp ha).1
  obtain ⟨p, hp', hrel⟩ := forall₂_get hA ha
  obtain ⟨hu, -, hpN, hrN, hcD, -⟩ := hrel
  obtain ⟨-, -, hkb'⟩ := key_is_ok hkey
  have hua : a.uid = req.action := by
    apply uid_of_key hTu hTa
    rw [← hkb.2, ← hkb', hK'.2]
  simp only [checkRequest, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  refine ⟨a, List.mem_of_getElem? ha, ⟨⟨⟨hua, ?_⟩, ?_⟩, ?_⟩⟩
  · exact List.any_eq_true.mp (chk_entNodes st rq li wk _ hplat hK.1 hpN hpr (hR.principal st li wk) hp)
  · exact List.any_eq_true.mp (chk_entNodes st rq li wk _ hplat hK.1 hrN hrs (hR.resource st li wk) hr)
  · have hcv := check_value_sound st rq li wk _ ks.nodes hplat hK.1 (act.context.val + 1)
      act.context (by omega) vars.context _ _ hctx (hcx ▸ hcD) (hR.context st li wk)
      hR.ctxCanon
    rw [erase_of_canonical _ hc] at hcv
    rw [chk_correct hcD hc]
    exact hcv

end Request

/-! ### Key tests, exactly -/

theorem vbytes_inj {s1 s2 : alloc.vec.Vec Std.U8} {o1 o2 n : Nat} :
    vbytes s1 o1 n = vbytes s2 o2 n ↔ (s1.val.drop o1).take n = (s2.val.drop o2).take n := by
  constructor
  · intro h
    simp only [vbytes] at h
    exact List.map_injective_iff.mpr (fun x y h => toU8_inj h) h
  · intro h; simp only [vbytes, h]

theorem key_starts_eq (s : alloc.vec.Vec Std.U8) (ko kl : Std.Usize) (bf : alloc.vec.Vec Std.U8)
    (p : schema.Span) :
    ∃ b, schema.key_starts s ko kl bf p = Result.ok b ∧
      (b = true ↔ p.n.val ≤ kl.val ∧ ko.val + p.n.val ≤ s.length ∧ p.o.val + p.n.val ≤ bf.length ∧
        vbytes s ko.val p.n.val = sb bf p) := by
  unfold schema.key_starts
  split
  · rename_i hle
    obtain ⟨b, hb, hP⟩ := of_spec (same_bytes_spec s ko bf p.o p.n)
    refine ⟨b, hb, ?_⟩
    rw [hP, sb, vbytes_inj]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by scalar_tac, h1, h2, h3⟩
    · rintro ⟨-, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro h; scalar_tac

theorem key_is_eq (s : alloc.vec.Vec Std.U8) (ko kl : Std.Usize) (bf : alloc.vec.Vec Std.U8)
    (k : schema.Span) :
    ∃ b, schema.key_is s ko kl bf k = Result.ok b ∧
      (b = true ↔ kl.val = k.n.val ∧ ko.val + kl.val ≤ s.length ∧ k.o.val + k.n.val ≤ bf.length ∧
        vbytes s ko.val kl.val = sb bf k) := by
  unfold schema.key_is
  split
  · rename_i he
    subst he
    obtain ⟨b, hb, hP⟩ := of_spec (same_bytes_spec s ko bf k.o k.n)
    refine ⟨b, hb, ?_⟩
    rw [hP, sb, vbytes_inj]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨rfl, h1, h2, h3⟩
    · rintro ⟨-, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rename_i hne
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro h
    exact absurd (UScalar.eq_of_val_eq h) hne

/-- On a range holding the key of `u`, `key_starts` with the prefix of `ety` decides
    `u.ty = ety`. -/
theorem key_starts_uid {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize} {bf : alloc.vec.Vec Std.U8}
    {tyk : schema.Span} {ety : EntityType} {u : EntityUID}
    (hty : (utf8 (encName ety)).length < 2^32)
    (htyk : SpR bf tyk (tyKey ety)) (hT : (utf8 (encName u.ty)).length < 2^32)
    (hin : ko.val + kl.val ≤ s.length) (hk : vbytes s ko.val kl.val = ukb u) {b : Bool}
    (h : schema.key_starts s ko kl bf tyk = Result.ok b) : (b = true ↔ u.ty = ety) := by
  obtain ⟨b', hb', hP⟩ := key_starts_eq s ko kl bf tyk
  rw [h] at hb'; cases ok_inj hb'
  rw [hP]
  have hlen : tyk.n.val = (tyKey ety).length := htyk.len
  have hkl : kl.val = (ukb u).length := by rw [← hk, vbytes_len hin]
  constructor
  · rintro ⟨h1, -, -, h3⟩
    rw [vbytes_take s ko.val kl.val _ h1, hk, hlen, htyk.2] at h3
    exact encName_inj (tyKey_prefix hT hty h3)
  · intro he
    subst he
    have hle : tyk.n.val ≤ kl.val := by
      rw [hlen, hkl]; simp only [tyKey, ukb, uidKeyBytes, List.length_append]; omega
    refine ⟨hle, by omega, htyk.1, ?_⟩
    rw [vbytes_take s ko.val kl.val _ hle, hk, hlen, htyk.2]
    simp only [tyKey, ukb, uidKeyBytes]
    rw [show ∀ (A B C D : List UInt8), A ++ B ++ C ++ D = (A ++ B) ++ (C ++ D) by
      intros; simp [List.append_assoc]]
    exact List.take_left' rfl

/-- On a range holding the key of `u`, `key_is` with the key of `v` decides `u = v`. -/
theorem key_is_uid {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize} {bf : alloc.vec.Vec Std.U8}
    {k : schema.Span} {u v : EntityUID} (hu : (utf8 (encName u.ty)).length < 2^32)
    (hv : (utf8 (encName v.ty)).length < 2^32) (hkv : SpR bf k (ukb v))
    (hin : ko.val + kl.val ≤ s.length) (hk : vbytes s ko.val kl.val = ukb u) {b : Bool}
    (h : schema.key_is s ko kl bf k = Result.ok b) : (b = true ↔ u = v) := by
  obtain ⟨b', hb', hP⟩ := key_is_eq s ko kl bf k
  rw [h] at hb'; cases ok_inj hb'
  rw [hP]
  constructor
  · rintro ⟨-, -, -, h3⟩
    exact uid_of_key hu hv (by rw [← hk, h3, hkv.2])
  · intro he
    subst he
    have hkl : kl.val = k.n.val := by
      rw [hkv.len, ← hk, vbytes_len hin]
    exact ⟨hkl, hin, hkv.1, by rw [hk, hkv.2]⟩

/-! ### First matches -/

/-- A kernel search for the first element passing a test, related to `List.find?`. -/
theorem find?_of_first {α β} {R : α → β → Prop} {ks : List α} {ls : List β}
    (hR : List.Forall₂ R ks ls) {P : α → Prop} {q : β → Bool}
    (hpq : ∀ k l, R k l → (P k ↔ q l = true)) {y : Nat} (hy : y < ks.length)
    (hP : P ks[y]) (hb : ∀ z (hz : z < y), ¬ P (ks[z]'(by omega))) :
    ∃ (hy' : y < ls.length), ls.find? q = some ls[y] ∧ R ks[y] ls[y] := by
  have hl := hR.length_eq
  have hr : ∀ z (h1 : z < ks.length) (h2 : z < ls.length), R ks[z] ls[z] :=
    fun z h1 h2 => (List.forall₂_iff_get.mp hR).2 z h1 h2
  refine ⟨by omega, ?_, hr y hy (by omega)⟩
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨(hpq _ _ (hr y hy (by omega))).mp hP, y, by omega, rfl, fun z hz => ?_⟩
  have := hb z hz
  rw [hpq _ _ (hr z (by omega) (by omega))] at this
  simpa using this

theorem find?_none_of {α β} {R : α → β → Prop} {ks : List α} {ls : List β}
    (hR : List.Forall₂ R ks ls) {P : α → Prop} {q : β → Bool}
    (hpq : ∀ k l, R k l → (P k ↔ q l = true)) (hn : ∀ z (hz : z < ks.length), ¬ P ks[z]) :
    ls.find? q = none := by
  have hl := hR.length_eq
  rw [List.find?_eq_none]
  intro l hl'
  obtain ⟨z, hz, rfl⟩ := List.mem_iff_getElem.mp hl'
  have := hn z (by omega)
  have hr := (List.forall₂_iff_get.mp hR).2 z (by omega) hz
  simp only [List.get_eq_getElem] at hr
  rw [hpq _ _ hr] at this
  simpa using this

theorem find_entry_loop_ok {ets : alloc.vec.Vec schema.SEntry} {bf s : alloc.vec.Vec Std.U8}
    {ko kl : Std.Usize} (x : Std.Usize) {r : Option Std.Usize}
    (h : schema.find_entry_loop ets bf s ko kl x = Result.ok r) :
    (∀ y, r = some y → x.val ≤ y.val ∧ ∃ e, ets.val[y.val]? = some e ∧
      schema.key_starts s ko kl bf e.tyk = Result.ok true ∧
      ∀ z e', x.val ≤ z → z < y.val → ets.val[z]? = some e' →
        schema.key_starts s ko kl bf e'.tyk = Result.ok false) ∧
    (r = none → ∀ z e', x.val ≤ z → ets.val[z]? = some e' →
        schema.key_starts s ko kl bf e'.tyk = Result.ok false) := by
  unfold schema.find_entry_loop at h
  dsimp only at h
  split at h
  · obtain ⟨e, he, h1⟩ := bind_eq_ok.mp h
    have he' := idx_ok he
    obtain ⟨b, hb, h2⟩ := bind_eq_ok.mp h1
    split at h2
    · subst_vars
      cases ok_inj h2
      constructor
      · intro y hy
        cases hy
        exact ⟨le_refl _, e, he', hb, fun z e' h1 h2 => by omega⟩
      · intro hn; cases hn
    · rename_i hbf
      obtain ⟨x1, hx1, h3⟩ := bind_eq_ok.mp h2
      have e1 : x1.val = x.val + 1 := by have := add_ok hx1; simpa using this
      obtain ⟨ih1, ih2⟩ := find_entry_loop_ok x1 h3
      have hbf' : b = false := by simpa using hbf
      subst hbf'
      refine ⟨fun y hy => ?_, fun hn z e' h1 h2 => ?_⟩
      · obtain ⟨h1, e, hey, hk, hbef⟩ := ih1 y hy
        refine ⟨by omega, e, hey, hk, fun z e' hz1 hz2 hz3 => ?_⟩
        rcases Nat.eq_or_lt_of_le hz1 with q | q
        · subst q; rw [he'] at hz3; cases hz3; exact hb
        · exact hbef z e' (by omega) hz2 hz3
      · rcases Nat.eq_or_lt_of_le h1 with q | q
        · subst q; rw [he'] at h2; cases h2; exact hb
        · exact ih2 hn z e' (by omega) h2
  · cases ok_inj h
    constructor
    · intro y hy; cases hy
    · intro _ z e' h1 h2
      have := (List.getElem?_eq_some_iff.mp h2).1
      scalar_tac
termination_by ets.length - x.val
decreasing_by
  have := add_ok ‹x + 1#usize = Result.ok _›
  simp at this; scalar_tac

/-! ### The loops of `check_entities` -/

theorem key_node_ok {bf : alloc.vec.Vec Std.U8} {nodes : alloc.vec.Vec schema.SNode} {i : Std.U32}
    {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize}
    (h : schema.key_node bf nodes i s ko kl = Result.ok true) :
    ∃ tyk ke, nodes.val[i.val]? = some (.Entity tyk ke) ∧
      schema.key_ok s ko kl bf tyk ke = Result.ok true := by
  unfold schema.key_node at h
  simp only [lift, Std.bind_ok] at h
  split at h
  · simp at h
  obtain ⟨x, hx, h1⟩ := bind_eq_ok.mp h
  have hx' := idx_ok hx
  rw [U32.cast_Usize_val_eq] at hx'
  cases x <;> (dsimp only at h1) <;> try simp at h1
  exact ⟨_, _, hx', h1⟩

theorem key_any_loop_ok {bf : alloc.vec.Vec Std.U8} {nodes : alloc.vec.Vec schema.SNode}
    {is : alloc.vec.Vec Std.U32} {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize} (j : Std.Usize)
    (h : schema.key_any_loop bf nodes is s ko kl j = Result.ok true) :
    ∃ (j' : Nat) (c : Std.U32), is.val[j']? = some c ∧
      schema.key_node bf nodes c s ko kl = Result.ok true := by
  unfold schema.key_any_loop at h
  dsimp only at h
  split at h
  · obtain ⟨c, hc, h1⟩ := bind_eq_ok.mp h
    obtain ⟨b, hb, h2⟩ := bind_eq_ok.mp h1
    split at h2
    · exact ⟨j.val, c, idx_ok hc, by rw [hb]; simp_all⟩
    · obtain ⟨j1, -, h3⟩ := bind_eq_ok.mp h2
      exact key_any_loop_ok j1 h3
  · simp at h
termination_by is.length - j.val
decreasing_by
  have := add_ok ‹j + 1#usize = Result.ok _›
  simp at this; scalar_tac

/-- The key of the ancestor at position `j` of `ancs`. -/
abbrev ancKey (ix : index.SortedIndex) (j : Nat) : Std.U32 := ix.ancs.val.getD j 0#u32

theorem ancestors_ok_loop_ok {bf : alloc.vec.Vec Std.U8} {nodes : alloc.vec.Vec schema.SNode}
    {ix : index.SortedIndex} {is : alloc.vec.Vec Std.U32} {hi : Std.Usize} (j : Std.Usize)
    (h : schema.ancestors_ok_loop bf nodes ix.keys ix.starts ix.fps ix.has_data ix.attrs ix.tags
      ix.anc_start ix.ancs is hi j = Result.ok true) :
    ∀ j', j.val ≤ j' → j' < hi.val → ∃ (c : Std.Usize) (ko kl : Std.Usize),
      c.val = (ancKey ix j').val ∧ index.SortedIndex.key ix c = Result.ok (ko, kl) ∧
      schema.key_any_loop bf nodes is ix.keys ko kl 0#usize = Result.ok true := by
  unfold schema.ancestors_ok_loop at h
  split at h
  · obtain ⟨a, ha, h1⟩ := bind_eq_ok.mp h
    have ha' := ok_spec (Index.rd_at_spec ix.ancs j) ha
    simp only [lift, Std.bind_ok] at h1
    obtain ⟨⟨ko, kl⟩, hk, h2⟩ := bind_eq_ok.mp h1
    obtain ⟨b, hb, h3⟩ := bind_eq_ok.mp h2
    split at h3
    · obtain ⟨j1, hj1, h4⟩ := bind_eq_ok.mp h3
      have e1 : j1.val = j.val + 1 := by have := add_ok hj1; simpa using this
      have ih := ancestors_ok_loop_ok j1 h4
      intro j' h5 h6
      rcases Nat.eq_or_lt_of_le h5 with q | q
      · subst q
        refine ⟨_, ko, kl, by rw [U32.cast_Usize_val_eq, ha'], hk,
          hb.trans (congrArg _ ‹b = true›)⟩
      · exact ih j' (by omega) h6
    · simp at h3
  · intro j' h5 h6; scalar_tac
termination_by hi.val - j.val
decreasing_by
  have := add_ok ‹j + 1#usize = Result.ok _›
  simp at this; scalar_tac

theorem ancestors_in_loop_ok {ix : index.SortedIndex} {hi : Std.Usize} {bf : alloc.vec.Vec Std.U8}
    {ks : alloc.vec.Vec schema.Span} (j : Std.Usize)
    (h : schema.ancestors_in_loop ix hi bf ks j = Result.ok true) :
    ∀ j', j.val ≤ j' → j' < hi.val → ∃ (c : Std.Usize) (ko kl : Std.Usize),
      c.val = (ancKey ix j').val ∧ index.SortedIndex.key ix c = Result.ok (ko, kl) ∧
      schema.key_in_loop ix.keys ko kl bf ks 0#usize = Result.ok true := by
  unfold schema.ancestors_in_loop at h
  split at h
  · obtain ⟨a, ha, h1⟩ := bind_eq_ok.mp h
    have ha' := ok_spec (Index.rd_at_spec ix.ancs j) ha
    simp only [lift, Std.bind_ok] at h1
    obtain ⟨⟨ko, kl⟩, hk, h2⟩ := bind_eq_ok.mp h1
    obtain ⟨b, hb, h3⟩ := bind_eq_ok.mp h2
    split at h3
    · obtain ⟨j1, hj1, h4⟩ := bind_eq_ok.mp h3
      have e1 : j1.val = j.val + 1 := by have := add_ok hj1; simpa using this
      have ih := ancestors_in_loop_ok j1 h4
      intro j' h5 h6
      rcases Nat.eq_or_lt_of_le h5 with q | q
      · subst q
        refine ⟨_, ko, kl, by rw [U32.cast_Usize_val_eq, ha'], hk,
          hb.trans (congrArg _ ‹b = true›)⟩
      · exact ih j' (by omega) h6
    · simp at h3
  · intro j' h5 h6; scalar_tac
termination_by hi.val - j.val
decreasing_by
  have := add_ok ‹j + 1#usize = Result.ok _›
  simp at this; scalar_tac

theorem has_ancestor_loop_ok {ix : index.SortedIndex} {hi : Std.Usize} {bf : alloc.vec.Vec Std.U8}
    {k : schema.Span} (j : Std.Usize) (h : schema.has_ancestor_loop ix hi bf k j = Result.ok true) :
    ∃ j', j.val ≤ j' ∧ j' < hi.val ∧ ∃ (c : Std.Usize) (ko kl : Std.Usize),
      c.val = (ancKey ix j').val ∧ index.SortedIndex.key ix c = Result.ok (ko, kl) ∧
      schema.key_is ix.keys ko kl bf k = Result.ok true := by
  unfold schema.has_ancestor_loop at h
  split at h
  · obtain ⟨a, ha, h1⟩ := bind_eq_ok.mp h
    have ha' := ok_spec (Index.rd_at_spec ix.ancs j) ha
    simp only [lift, Std.bind_ok] at h1
    obtain ⟨⟨ko, kl⟩, hk, h2⟩ := bind_eq_ok.mp h1
    obtain ⟨b, hb, h3⟩ := bind_eq_ok.mp h2
    split at h3
    · exact ⟨j.val, le_refl _, by scalar_tac, _, ko, kl, by rw [U32.cast_Usize_val_eq, ha'], hk,
        hb.trans (congrArg _ ‹b = true›)⟩
    · obtain ⟨j1, hj1, h4⟩ := bind_eq_ok.mp h3
      have e1 : j1.val = j.val + 1 := by have := add_ok hj1; simpa using this
      obtain ⟨j', h5, h6, hrest⟩ := has_ancestor_loop_ok j1 h4
      exact ⟨j', by omega, h6, hrest⟩
  · simp at h
termination_by hi.val - j.val
decreasing_by
  have := add_ok ‹j + 1#usize = Result.ok _›
  simp at this; scalar_tac

theorem ancestors_cover_loop_ok {ix : index.SortedIndex} {lo hi : Std.Usize}
    {bf : alloc.vec.Vec Std.U8} {ks : alloc.vec.Vec schema.Span} (x : Std.Usize)
    (h : schema.ancestors_cover_loop ix lo hi bf ks x = Result.ok true) :
    ∀ x' k, x.val ≤ x' → ks.val[x']? = some k →
      schema.has_ancestor_loop ix hi bf k lo = Result.ok true := by
  unfold schema.ancestors_cover_loop at h
  dsimp only at h
  split at h
  · obtain ⟨v, hv, h1⟩ := bind_eq_ok.mp h
    have hv' := idx_ok hv
    obtain ⟨b, hb, h2⟩ := bind_eq_ok.mp h1
    split at h2
    · obtain ⟨x1, hx1, h3⟩ := bind_eq_ok.mp h2
      have e1 : x1.val = x.val + 1 := by have := add_ok hx1; simpa using this
      have ih := ancestors_cover_loop_ok x1 h3
      intro x' k h4 h5
      rcases Nat.eq_or_lt_of_le h4 with q | q
      · subst q; rw [hv'] at h5; cases h5; exact hb.trans (congrArg _ ‹b = true›)
      · exact ih x' k (by omega) h5
    · simp at h2
  · intro x' k h4 h5
    have := (List.getElem?_eq_some_iff.mp h5).1
    scalar_tac
termination_by ks.length - x.val
decreasing_by
  have := add_ok ‹x + 1#usize = Result.ok _›
  simp at this; scalar_tac

theorem tags_ok_loop_ok (st rq li wk bf : alloc.vec.Vec Std.U8) (hplat : System.Platform.numBits = 64)
    {nodes : alloc.vec.Vec schema.SNode} {t n : Std.U32} {s : alloc.vec.Vec Std.U8} {o : Std.Usize}
    (ho : o.val < 2^30) (k : Std.U32)
    (h : schema.tags_ok_loop st rq li wk bf nodes t n s o k = Result.ok true) :
    ∀ k', k.val ≤ k' → k' < n.val → ∃ va : Std.U32,
      (o.val + 5 + k' * 8 + 8 ≤ s.length →
        toU32 va = readU32 (toBytes s) (o.val + 5 + k' * 8 + 4)) ∧
      schema.check_value st rq li wk bf nodes va t = Result.ok true := by
  unfold schema.tags_ok_loop at h
  split at h
  · obtain ⟨⟨ka, va⟩, hkv, h1⟩ := bind_eq_ok.mp h
    have hkv' := ok_spec (rec_field_spec hplat s o k ho) hkv
    obtain ⟨b, hb, h2⟩ := bind_eq_ok.mp h1
    split at h2
    · obtain ⟨k1, hk1, h3⟩ := bind_eq_ok.mp h2
      have e1 : k1.val = k.val + 1 := by have := add_ok hk1; simpa using this
      have ih := tags_ok_loop_ok st rq li wk bf hplat ho k1 h3
      intro k' h4 h5
      rcases Nat.eq_or_lt_of_le h4 with q | q
      · subst q
        exact ⟨va, fun hb' => (hkv' hb').2, hb.trans (congrArg _ ‹b = true›)⟩
      · exact ih k' (by omega) h5
    · simp at h2
  · intro k' h4 h5; scalar_tac
termination_by n.val - k.val
decreasing_by
  have := add_ok ‹k + 1#u32 = Result.ok _›
  simp at this; scalar_tac

theorem entries_ok_loop_ok {ks : schema.KSchema} {st rq li wk : alloc.vec.Vec Std.U8}
    {ix : index.SortedIndex} {n : Std.Usize} (i : Std.Usize)
    (h : schema.entries_ok_loop ks st rq li wk ix.keys ix.starts ix.fps ix.has_data ix.attrs
      ix.tags ix.anc_start ix.ancs n i = Result.ok true) :
    ∀ (i' : Std.Usize), i.val ≤ i'.val → i'.val < n.val → ix.has_data.val.getD i'.val false = true →
      schema.check_entity ks st rq li wk ix i' = Result.ok true := by
  unfold schema.entries_ok_loop at h
  split at h
  · have hlt : i.val < n.val := ‹i < n›
    obtain ⟨f, hf, h1⟩ := bind_eq_ok.mp h
    have hf' := ok_spec (Index.flag_at_spec ix.has_data i) hf
    split at h1
    · obtain ⟨b, hb, h2⟩ := bind_eq_ok.mp h1
      split at h2
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok.mp h2
        have e1 : i1.val = i.val + 1 := by have := add_ok hi1; simpa using this
        have ih := entries_ok_loop_ok i1 h3
        intro i' h4 h5 h6
        rcases Nat.eq_or_lt_of_le h4 with q | q
        · have : i' = i := UScalar.eq_of_val_eq q.symm
          subst this; exact hb.trans (congrArg _ ‹b = true›)
        · exact ih i' (by omega) h5 h6
      · simp at h2
    · rename_i hfl
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok.mp h1
      have e1 : i1.val = i.val + 1 := by have := add_ok hi1; simpa using this
      have ih := entries_ok_loop_ok i1 h3
      intro i' h4 h5 h6
      rcases Nat.eq_or_lt_of_le h4 with q | q
      · have : i' = i := UScalar.eq_of_val_eq q.symm
        subst this
        exact absurd (hf'.trans h6) hfl
      · exact ih i' (by omega) h5 h6
  · intro i' h4 h5; scalar_tac
termination_by n.val - i.val
decreasing_by all_goals omega

/-! ### `check_entity` -/

/-- The count of a record held at an address is its number of fields. -/
theorem count_rec (st rq li wk : alloc.vec.Vec Std.U8) {a : Std.U32} {kvs : List (Attr × Value)}
    (hv : OCorr (Mem.ofVecs st rq li wk) (.record (.mk kvs)) (toU32 a)) {o : Std.Usize}
    (ho : mem.off a = Result.ok o) {c : Std.U32} (hc : mem.count (segOf st rq li wk a) o = Result.ok c) :
    c.val = kvs.length := by
  have ho' := ok_spec (off_spec a) ho
  have hob : o.val < 2^30 := by rw [ho']; exact mod_lt30 a
  have hcv := hv
  simp only [OCorr] at hcv
  obtain ⟨-, hb, hcnt, -, -⟩ := hcv
  simp only [Mem.off, Mem.size, Mem.count, seg_ofVecs, toU32_toNat, toBytes_size] at hb hcnt
  rw [← ho'] at hb hcnt
  have hc' := ok_spec (count_spec _ o hob) hc (by omega)
  rw [← hcnt, ← hc', toU32_toNat]

theorem rec_bound {m : Mem} {kvs : List (Attr × Value)} {a : UInt32}
    (h : OCorr m (.record (.mk kvs)) a) {kk : Nat} (hk : kk < kvs.length) :
    Mem.off a + 5 + kk * 8 + 8 ≤ m.size a := by
  simp only [OCorr] at h
  obtain ⟨-, hb, hc, -⟩ := h
  rw [hc] at hb
  have : kk * 8 + 8 ≤ 8 * kvs.length := by omega
  omega

theorem set_eq_of_mem {s₁ s₂ : Cedar.Data.Set EntityUID} (h₁ : s₁.WellFormed) (h₂ : s₂.WellFormed)
    (h : ∀ u, u ∈ s₁ ↔ u ∈ s₂) : s₁ = s₂ := by
  rw [Set.wf_iff_sorted] at h₁ h₂
  have : s₁.elts = s₂.elts := List.sortedBy_equiv_implies_eq id h₁ h₂
    ⟨fun u hu => (Set.mem_elts_iff_mem_set _ _).mp ((h u).mp ((Set.mem_elts_iff_mem_set _ _).mpr hu)),
     fun u hu => (Set.mem_elts_iff_mem_set _ _).mp ((h u).mpr ((Set.mem_elts_iff_mem_set _ _).mpr hu))⟩
  cases s₁; cases s₂; simp_all [Set.elts]

theorem utf8_ty_lt {u : EntityUID} (h : (ukb u).length < 2^32) : (utf8 (encName u.ty)).length < 2^32 := by
  simp only [ukb, uidKeyBytes, List.length_append, le32_length] at h; omega

/-- The value at `a` held in the store, with the attribute or tag record of an entity. -/
theorem held {st rq li wk : alloc.vec.Vec Std.U8} {v : Value} {a : Std.U32}
    (h : Pack.Holds 0 (toBytes st) v (toU32 a)) : OCorr (Mem.ofVecs st rq li wk) v (toU32 a) :=
  h _ (Pack.segIs_st st rq li wk)

/-- **One entry, any segment.** If `check_entity` accepts entry `i` of an index with the
    invariant of `check` without the order (`IxOK0`), whose key is that of `u` and whose
    attribute and tag addresses `aa`, `ta` hold the records of `d` in the memory the check reads,
    with the ancestors of `d` the keys of its ancestor run, the Lean checker accepts `(u, d)`. The
    store's entries (`check_entity_sound`) and the overlay's (segment 1) are instances. -/
theorem check_entity_sound_at (hplat : System.Platform.numBits = 64) {s : Schema}
    {cs : CompiledSchema} (hcs : compileSchema s = .ok cs) {ks : schema.KSchema} (hK : KSR ks cs)
    {ix : index.SortedIndex} (hix : Index.IxOK0 ix)
    {st rq li wk : alloc.vec.Vec Std.U8}
    {i : Std.Usize} (hi : i.val < N ix) {u : EntityUID} {d : EntityData}
    (hku : kb ix i.val = ukb u) (hancwf : d.ancestors.WellFormed)
    (hcan : Canonical (.record d.attrs) ∧ Canonical (.record d.tags))
    {aa ta : Std.U32} (hat : ix.attrs.val.getD i.val 0#u32 = aa)
    (htg : ix.tags.val.getD i.val 0#u32 = ta)
    (hA : OCorr (Mem.ofVecs st rq li wk) (.record d.attrs) (toU32 aa))
    (hT : OCorr (Mem.ofVecs st rq li wk) (.record d.tags) (toU32 ta))
    (hanc' : ∀ u', u' ∈ d.ancestors ↔
      ∃ j, ast ix i.val ≤ j ∧ j < ast ix (i.val + 1) ∧ kb ix (anc ix j) = ukb u')
    (hdist : ActsDistinct cs)
    (h : schema.check_entity ks st rq li wk ix i = Result.ok true) :
    checkEntity cs u d = true := by
  obtain ⟨-, hER, hAR⟩ := compileSchema_ok hcs
  obtain ⟨hca, hct⟩ := hcan
  have hsmall := hix.small
  have hTu : (utf8 (encName u.ty)).length < 2^32 := utf8_ty_lt (hku ▸ IndexBuild.kb_length_lt ix i.val)
  have hin : Index.st ix i.val + klen ix i.val ≤ ix.keys.length :=
    Index.key_in_of hix.starts_mono hix.starts_end hi
  unfold schema.check_entity at h
  obtain ⟨⟨ko, kl⟩, hkey, h1⟩ := bind_eq_ok.mp h
  clear h
  obtain ⟨hko, hkl⟩ := ok_spec (Index.key_spec ix i (by omega)) hkey
  have hreg : vbytes ix.keys ko.val kl.val = ukb u := by rw [hko, hkl, ← hku]; rfl
  have hin' : ko.val + kl.val ≤ ix.keys.length := by rw [hko, hkl]; exact hin
  obtain ⟨at', hat', h2⟩ := bind_eq_ok.mp h1
  clear h1
  have hat'' := ok_spec (Index.rd_at_spec ix.attrs i) hat'
  rw [hat] at hat''
  subst at'
  obtain ⟨tg, htg', h3⟩ := bind_eq_ok.mp h2
  clear h2
  have htg'' := ok_spec (Index.rd_at_spec ix.tags i) htg'
  rw [htg] at htg''
  subst tg
  obtain ⟨sv, hsv, h4⟩ := bind_eq_ok.mp h3
  clear h3
  have := ok_spec (seg_spec st rq li wk _) hsv; subst this
  obtain ⟨tof, hto, h5⟩ := bind_eq_ok.mp h4
  clear h4
  obtain ⟨nt, hnt, h6⟩ := bind_eq_ok.mp h5
  clear h5
  have hnt' : nt.val = d.tags.toList.length := count_rec st rq li wk hT hto hnt
  obtain ⟨o, ho, h7⟩ := bind_eq_ok.mp h6
  clear h6
  obtain ⟨hfe1, hfe2⟩ := find_entry_loop_ok 0#usize ho
  -- the entity types: kernel test and Lean test agree entry by entry
  have hpq : ∀ (en : schema.SEntry) (e : Cedarc.Schema.EntityEntry), EntryR ks.bytes en e →
      (schema.key_starts ix.keys ko kl ks.bytes en.tyk = Result.ok true ↔
        (e.ety == u.ty) = true) := by
    intro en e hr
    obtain ⟨b, hb, -⟩ := key_starts_eq ix.keys ko kl ks.bytes en.tyk
    rw [hb, beq_iff_eq]
    rw [show (Result.ok b = Result.ok true) ↔ b = true by simp]
    rw [key_starts_uid hr.1 hr.2.1 hTu hin' hreg hb]
    exact eq_comm
  cases o with
  | some x =>
    obtain ⟨-, en, hen, hks, hbef⟩ := hfe1 x rfl
    have hxl : x.val < ks.ets.val.length := (List.getElem?_eq_some_iff.mp hen).1
    have hene : ks.ets.val[x.val] = en := (List.getElem?_eq_some_iff.mp hen).2
    obtain ⟨hxl', hfind, hER'⟩ := find?_of_first hK.2.1 hpq hxl (by rw [hene]; exact hks)
      (fun z hz hP => by
        have := hbef z (ks.ets.val[z]'(by omega)) (Nat.zero_le _) hz (List.getElem?_eq_getElem _)
        rw [this] at hP; simp at hP)
    rw [hene] at hER'
    have hel := hER.length_eq
    obtain ⟨p, hp, hrel⟩ := forall₂_get hER (List.getElem?_eq_getElem hxl')
    generalize (cs.ets[x.val]'hxl') = e at hfind hER' hrel
    obtain ⟨hety, htyk, hEids, hattrs, hancs, htags⟩ := hER'
    obtain ⟨hpe, -, hDa, hEN, hTR⟩ := hrel
    simp only [checkEntity, hfind]
    simp only [Bool.and_eq_true]
    dsimp only at h7
    obtain ⟨en', hen', h8⟩ := bind_eq_ok.mp h7
    have := idx_ok hen'; rw [hen] at this; cases this
    obtain ⟨b, hb, h9⟩ := bind_eq_ok.mp h8
    split at h9
    swap
    · simp at h9
    rename_i hbt
    have hbt' : b = true := by simpa using hbt
    subst hbt'
    obtain ⟨hty_eq, heid⟩ := key_ok_sound hb hety htyk hEids hreg hTu
    obtain ⟨b1, hb1, h10⟩ := bind_eq_ok.mp h9
    split at h10
    swap
    · simp at h10
    rename_i hb1t
    have hb1t' : b1 = true := by simpa using hb1t
    subst hb1t'
    obtain ⟨b2, hb2, h11⟩ := bind_eq_ok.mp h10
    split at h11
    swap
    · simp at h11
    rename_i hb2t
    have hb2t' : b2 = true := by simpa using hb2t
    subst hb2t'
    refine ⟨⟨⟨heid, ?_⟩, ?_⟩, ?_⟩
    · -- the attributes
      rw [chk_correct hDa hca]
      exact check_value_sound st rq li wk ks.bytes ks.nodes hplat hK.1 (en.attrs.val + 1) en.attrs
        (by omega) _ _ _ hb1 (hattrs ▸ hDa) hA hca
    · -- the ancestors
      rw [List.all_eq_true]
      intro a ha
      have ha' : a ∈ d.ancestors := by exact (Set.mem_elts_iff_mem_set _ _).mp ha
      obtain ⟨j, hj1, hj2, hjk⟩ := (hanc' a).mp ha'
      unfold schema.ancestors_ok at hb2
      obtain ⟨lo, hlo, hb3⟩ := bind_eq_ok.mp hb2
      simp only [lift, Std.bind_ok] at hb3
      obtain ⟨i2, hi2, hb4⟩ := bind_eq_ok.mp hb3
      obtain ⟨hi', hhi, hb5⟩ := bind_eq_ok.mp hb4

      have hlo' := ok_spec (Index.rd_at_spec ix.anc_start i) hlo
      have hhi' := ok_spec (Index.rd_at_spec ix.anc_start i2) hhi
      have e2 : i2.val = i.val + 1 := by have := add_ok hi2; simpa using this
      obtain ⟨c, ko', kl', hc, hkey', hany⟩ := ancestors_ok_loop_ok _ hb5 j
        (by rw [U32.cast_Usize_val_eq, hlo']; exact hj1)
        (by rw [U32.cast_Usize_val_eq, hhi', e2]; exact hj2)
      have hancN := (hix.ancs_ok i.val hi j hj1 hj2).1
      obtain ⟨hko', hkl'⟩ := ok_spec (Index.key_spec ix c (by rw [hc]; have : (ancKey ix j).val = anc ix j := rfl; omega)) hkey'
      have hreg' : vbytes ix.keys ko'.val kl'.val = ukb a := by
        rw [hko', hkl', hc, ← hjk]; rfl
      have hin2 : ko'.val + kl'.val ≤ ix.keys.length := by
        rw [hko', hkl', hc]; exact Index.key_in_of hix.starts_mono hix.starts_end hancN
      have hTa : (utf8 (encName a.ty)).length < 2^32 :=
        utf8_ty_lt (hjk ▸ IndexBuild.kb_length_lt ix _)
      obtain ⟨j', c', hc', hkn⟩ := key_any_loop_ok 0#usize hany
      obtain ⟨tyk', ke', hnode, hkok⟩ := key_node_ok hkn
      obtain ⟨y, hy, hny⟩ := hK.1.get hnode
      have hcm : c'.val ∈ e.ancestors := by
        rw [← hancs]; exact List.mem_map.mpr ⟨c', List.mem_of_getElem? hc', rfl⟩
      obtain ⟨jj, hjj, hjje⟩ := List.mem_iff_getElem.mp hcm
      obtain ⟨t, -, hnt⟩ := forall₂_get hEN (by rw [List.getElem?_eq_getElem hjj, hjje])
      rw [hy] at hnt; cases hnt
      obtain ⟨hty', htyk', hE'⟩ := hny
      obtain ⟨e1, e2'⟩ := key_ok_sound hkok hty' htyk' hE' hreg' hTa
      rw [List.any_eq_true]
      refine ⟨c'.val, hcm, ?_⟩
      have hden : Den s cs.nodes c'.val (.entity t) := .entity hy
      rw [chk_correct hden (by simp [Canonical])]
      simp only [instanceOfType, instanceOfEntityType_eq, encName_inj e1, beq_self_eq_true,
        Bool.true_and]
      exact e2'
    · -- the tags
      cases hent : en.tags with
      | none =>
        rw [hent] at h11
        have hnone : e.tags = none := by rw [← htags, hent]; rfl
        rw [hnone]
        dsimp only at h11 ⊢
        have := ok_inj h11
        simp only [decide_eq_true_eq] at this
        subst this
        rw [List.isEmpty_iff_length_eq_zero, ← hnt']
        rfl
      | some t =>
        rw [hent] at h11
        have hsome : e.tags = some t.val := by rw [← htags, hent]; rfl
        rw [hsome]
        dsimp only at h11 ⊢
        rw [hsome] at hTR
        cases hptags : p.2.tags? with
        | none => rw [hptags] at hTR; exact hTR.elim
        | some ty =>
          rw [hptags] at hTR
          have hDt : Den s cs.nodes t.val ty := hTR
          unfold schema.tags_ok at h11
          obtain ⟨sg, hsg, h12⟩ := bind_eq_ok.mp h11
          have := ok_spec (seg_spec st rq li wk _) hsg; subst this
          obtain ⟨o2, ho2, h13⟩ := bind_eq_ok.mp h12
          have ho2' := ok_spec (off_spec _) ho2
          have hob : o2.val < 2^30 := by rw [ho2']; exact mod_lt30 _
          have hL := tags_ok_loop_ok st rq li wk ks.bytes hplat hob 0#u32 h13
          have hcv := hT
          simp only [OCorr] at hcv
          obtain ⟨-, hbd, hcnt3, -, hflds⟩ := hcv
          obtain ⟨hlr, hfl1⟩ := OFields_iff.mp hflds
          simp only [Mem.off, Mem.size, seg_ofVecs, toU32_toNat, toBytes_size] at hbd
          rw [← ho2'] at hbd
          have hcf : CanonicalFields d.tags.toList := hct.2
          rw [List.all_eq_true]
          intro kv hkv
          obtain ⟨kk, hkk, rfl⟩ := List.mem_iff_getElem.mp hkv
          obtain ⟨va, hva, hcva⟩ := hL kk (Nat.zero_le _) (by rw [hnt']; exact hkk)
          have hva' := hva (by
            have := rec_bound hT hkk
            simp only [Mem.off, Mem.size, seg_ofVecs, toU32_toNat, toBytes_size] at this
            rw [← ho2'] at this
            omega)
          have hrf := recField_ofVecs st rq li wk ta kk
          rw [← ho2', ← hva'] at hrf
          have hf1 := hfl1 kk hkk
          rw [getElem_recFields _ _ _ (by rw [hlr]; exact hkk), hrf] at hf1
          rw [chk_correct hDt (CanonicalFields_iff.mp hcf _ (List.getElem_mem _))]
          exact check_value_sound st rq li wk ks.bytes ks.nodes hplat hK.1 (t.val + 1) t (by omega) va _ _
            hcva hDt hf1.2 (CanonicalFields_iff.mp hcf _ (List.getElem_mem _))
  | none =>
    have hnone := find?_none_of hK.2.1 hpq (fun z hz hP => by
      have := hfe2 rfl z (ks.ets.val[z]'hz) (Nat.zero_le _) (List.getElem?_eq_getElem _)
      rw [this] at hP; simp at hP)
    simp only [checkEntity, hnone, Bool.and_eq_true]
    dsimp only at h7
    obtain ⟨sa, hsa, h8⟩ := bind_eq_ok.mp h7
    have := ok_spec (seg_spec st rq li wk _) hsa; subst this
    obtain ⟨oa, hoa, h9⟩ := bind_eq_ok.mp h8
    obtain ⟨na, hna, h10⟩ := bind_eq_ok.mp h9
    have hna' : na.val = d.attrs.toList.length := count_rec st rq li wk hA hoa hna
    split at h10
    · simp at h10
    rename_i hna0
    split at h10
    · simp at h10
    rename_i hnt0
    have hna0' : na.val = 0 := by simpa using hna0
    have hnt0' : nt.val = 0 := by simpa using hnt0
    refine ⟨⟨by rw [List.isEmpty_iff_length_eq_zero, ← hna', hna0'],
      by rw [List.isEmpty_iff_length_eq_zero, ← hnt', hnt0']⟩, ?_⟩
    obtain ⟨o1, ho1, h11⟩ := bind_eq_ok.mp h10
    cases o1 with
    | none => simp at h11
    | some x =>
      obtain ⟨act, hact, hkis⟩ := find_action_sorted_ok ho1 x rfl
      have hxl : x.val < ks.acts.val.length := (List.getElem?_eq_some_iff.mp hact).1
      have hacte : ks.acts.val[x.val] = act := (List.getElem?_eq_some_iff.mp hact).2
      have hpqa : ∀ (ka : schema.SAction) (a : Cedarc.Schema.ActionEntry), ActR ks.bytes ka a →
          (schema.key_is ix.keys ko kl ks.bytes ka.key = Result.ok true ↔ (a.uid == u) = true) := by
        intro ka a hr
        obtain ⟨b, hb, -⟩ := key_is_eq ix.keys ko kl ks.bytes ka.key
        rw [hb, beq_iff_eq]
        rw [show (Result.ok b = Result.ok true) ↔ b = true by simp]
        rw [key_is_uid hTu hr.1 hr.2.1 hin' hreg hb]
        exact eq_comm
      have hlK := hK.2.2.length_eq
      have huid : ∀ z (hz : z < ks.acts.val.length),
          schema.key_is ix.keys ko kl ks.bytes (ks.acts.val[z]'hz).key = Result.ok true →
          (cs.acts[z]'(by omega)).uid = u := by
        intro z hz hP
        have hr := (List.forall₂_iff_get.mp hK.2.2).2 z hz (by omega)
        simp only [List.get_eq_getElem] at hr
        simpa using (hpqa _ _ hr).mp hP
      obtain ⟨hxl', hfind, hAR'⟩ := find?_of_first hK.2.2 hpqa hxl (by rw [hacte]; exact hkis)
        (fun z hz hP => by
          have e1 := huid z (by omega) hP
          have e2 := huid x.val hxl (by rw [hacte]; exact hkis)
          have := hdist z x.val (by omega) (by omega) (e1.trans e2.symm)
          omega)
      rw [hacte] at hAR'
      obtain ⟨-, -, hAanc, -, -, -⟩ := hAR'
      obtain ⟨p, hp, hrel⟩ := forall₂_get hAR (List.getElem?_eq_getElem hxl')
      obtain ⟨-, hpa, -, -, -, hpwf⟩ := hrel
      rw [hfind]
      dsimp only
      obtain ⟨act', hact', h12⟩ := bind_eq_ok.mp h11
      have := idx_ok hact'; rw [hact] at this; cases this
      unfold schema.ancestors_are at h12
      obtain ⟨lo, hlo, h13⟩ := bind_eq_ok.mp h12
      simp only [lift, Std.bind_ok] at h13
      obtain ⟨i2, hi2, h14⟩ := bind_eq_ok.mp h13
      obtain ⟨hi', hhi, h15⟩ := bind_eq_ok.mp h14

      have hlo' := ok_spec (Index.rd_at_spec ix.anc_start i) hlo
      have hhi' := ok_spec (Index.rd_at_spec ix.anc_start i2) hhi
      have e2 : i2.val = i.val + 1 := by have := add_ok hi2; simpa using this
      obtain ⟨b, hb, h16⟩ := bind_eq_ok.mp h15
      split at h16
      swap
      · simp at h16
      rename_i hbt
      have hbt' : b = true := by simpa using hbt
      subst hbt'
      have hIn := ancestors_in_loop_ok _ hb
      have hCov := ancestors_cover_loop_ok 0#usize h16
      -- the ancestors of `d` are the action's
      have heq : d.ancestors = p.2.ancestors := by
        apply set_eq_of_mem (hancwf) hpwf
        intro w
        constructor
        · intro hw
          obtain ⟨j, hj1, hj2, hjk⟩ := (hanc' w).mp hw
          obtain ⟨c, ko', kl', hc, hkey', hkin⟩ := hIn j
            (by rw [U32.cast_Usize_val_eq, hlo']; exact hj1)
            (by rw [U32.cast_Usize_val_eq, hhi', e2]; exact hj2)
          have hancN := (hix.ancs_ok i.val hi j hj1 hj2).1
          obtain ⟨hko', hkl'⟩ := ok_spec (Index.key_spec ix c (by rw [hc]; have : (ancKey ix j).val = anc ix j := rfl; omega)) hkey'
          have hreg' : vbytes ix.keys ko'.val kl'.val = ukb w := by
            rw [hko', hkl', hc, ← hjk]; rfl
          have hTw : (utf8 (encName w.ty)).length < 2^32 :=
            utf8_ty_lt (hjk ▸ IndexBuild.kb_length_lt ix _)
          obtain ⟨q, -, hq, -, -, hqb⟩ := key_in_loop_ok 0#usize hkin
          have hal := hAanc.length_eq
          have hq' : q < act.ancestors.val.length := hq
          have hrq := (List.forall₂_iff_get.mp hAanc).2 q hq' (by omega)
          simp only [List.get_eq_getElem] at hrq
          have hwq : w = (cs.acts[x.val]'hxl').ancestors[q]'(by omega) :=
            uid_of_key hTw hrq.2 (by rw [← hreg', hqb, hrq.1.2])
          have hmem : w ∈ (cs.acts[x.val]'hxl').ancestors := by rw [hwq]; exact List.getElem_mem _
          rw [hpa] at hmem
          exact (Set.mem_elts_iff_mem_set _ _).mp hmem
        · intro hw
          have hmem : w ∈ (cs.acts[x.val]'hxl').ancestors := by
            rw [hpa]; exact (Set.mem_elts_iff_mem_set _ _).mpr hw
          obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.mp hmem
          have hal := hAanc.length_eq
          have hrq := (List.forall₂_iff_get.mp hAanc).2 q (by omega) hq
          simp only [List.get_eq_getElem, hqe] at hrq
          have hha := hCov q (act.ancestors.val[q]'(by omega)) (Nat.zero_le _)
            (List.getElem?_eq_getElem _)
          obtain ⟨j, hj1, hj2, c, ko', kl', hc, hkey', hkis'⟩ := has_ancestor_loop_ok _ hha
          rw [U32.cast_Usize_val_eq, hlo'] at hj1
          rw [U32.cast_Usize_val_eq, hhi', e2] at hj2
          have hancN := (hix.ancs_ok i.val hi j hj1 hj2).1
          obtain ⟨hko', hkl'⟩ := ok_spec (Index.key_spec ix c (by rw [hc]; have : (ancKey ix j).val = anc ix j := rfl; omega)) hkey'
          obtain ⟨-, -, hkb⟩ := key_is_ok hkis'
          rw [hko', hkl', hc] at hkb
          exact (hanc' w).mpr ⟨j, hj1, hj2, hkb.trans hrq.1.2⟩
      rw [heq, ← hpa]
      exact beq_self_eq_true _

/-- **One entity.** If `check_entity` accepts entry `i` of the index, which holds the entity
    `u` with data `d`, the Lean checker accepts `(u, d)`. -/
theorem check_entity_sound (hplat : System.Platform.numBits = 64) {s : Schema}
    {cs : CompiledSchema} (hcs : compileSchema s = .ok cs) {ks : schema.KSchema} (hK : KSR ks cs)
    {ix : index.SortedIndex} (hix : IxOK ix) {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} (hS : IndexSem ix es ds addrs)
    {st rq li wk : alloc.vec.Vec Std.U8} (hE : List.Forall₂ (Pack.EntAt 0 (toBytes st)) addrs ds)
    (hcan : Cedarc.Compiler.EsCanonical es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed)
    {i : Std.Usize} (hi : i.val < N ix) (hd : hasData ix i.val = true) {u : EntityUID}
    {d : EntityData} (hku : kb ix i.val = ukb u) (hf : es.find? u = some d)
    (hdist : ActsDistinct cs)
    (h : schema.check_entity ks st rq li wk ix i = Result.ok true) :
    checkEntity cs u d = true := by
  obtain ⟨k, hk, hk', hfk, hat, htg, hanc'⟩ := hS.sound i.val hi hd u hku
  have hdk : ds[k] = d := by rw [hf] at hfk; exact (Option.some.inj hfk).symm
  have hEk := Forall₂.getElem' hE k hk' hk
  rw [hdk] at hEk
  obtain ⟨hca, hct⟩ := hcan u d hf
  have hA : OCorr (Mem.ofVecs st rq li wk) (.record d.attrs) (toU32 addrs[k].1) := by
    have := held (rq := rq) (li := li) (wk := wk) hEk.1; rwa [erase_of_canonical _ hca] at this
  have hT : OCorr (Mem.ofVecs st rq li wk) (.record d.tags) (toU32 addrs[k].2) := by
    have := held (rq := rq) (li := li) (wk := wk) hEk.2; rwa [erase_of_canonical _ hct] at this
  rw [hdk] at hanc'
  exact check_entity_sound_at hplat hcs hK hix.ixOK0 hi hku (hanc u d hf) ⟨hca, hct⟩ hat htg hA hT
    hanc' hdist h

/-- **The entity check is sound.** If `check_entities` accepts the indexed store, the Lean
    checker accepts the entities the store holds with the schema's actions it lacks
    (`insertActions`), when the schema has an environment (`henv`). -/
theorem check_entities_sound (hplat : System.Platform.numBits = 64) {s : Schema}
    {cs : CompiledSchema} (hcs : compileSchema s = .ok cs) {ks : schema.KSchema} (hK : KSR ks cs)
    {ix : index.SortedIndex} (hix : IxOK ix) {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} (hS : IndexSem ix es ds addrs)
    {st : alloc.vec.Vec Std.U8} (hE : List.Forall₂ (Pack.EntAt 0 (toBytes st)) addrs ds)
    (hcan : Cedarc.Compiler.EsCanonical es) (hwf : Map.WellFormed es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed)
    {env : TypeEnv} (henv : env ∈ s.environments)
    (h : schema.check_entities ks st ix = Result.ok true) :
    Cedarc.Schema.checkEntities cs (Cedarc.Schema.insertActions cs es) = true := by
  unfold schema.check_entities at h
  unfold schema.entries_ok at h
  have hEnt := entries_ok_loop_ok 0#usize h
  have hsmall := hix.small
  have hdist := acts_distinct_env hcs henv
  apply checkEntities_insertActions hcs henv hwf
  rintro ⟨u, d⟩ hm
  have hf : es.find? u = some d := (Map.in_list_iff_find?_some hwf).mp hm
  obtain ⟨i, hi, hki, hdi⟩ := hS.complete u d hf
  have hib : i < 2^UScalarTy.Usize.numBits := by
    simp only [UScalarTy.numBits, hplat]; omega
  let iu : Std.Usize := UScalar.ofNatCore i hib
  have hiu : iu.val = i := UScalar.ofNatCore_val_eq hib
  have hce := hEnt iu (Nat.zero_le _) (by rw [hiu]; simp [N] at hi ⊢; exact hi)
    (by rw [hiu]; exact hdi)
  exact check_entity_sound hplat hcs hK hix hS hE hcan hanc (by rw [hiu]; exact hi)
    (by rw [hiu]; exact hdi) (by rw [hiu]; exact hki) hf hdist hce

end CedarxProofs.SchemaCheck
