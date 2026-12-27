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

import CedarxProofs.Eq
import CedarxProofs.Step
import CedarcSpec.Thm.Compiler.EraseOps
import Cedar.Thm.Data.Map
import Cedar.Thm.Data.Set

/-!
# Record lookup in the Rust VM

`mem.rec_find` finds a field of a record by binary search on its keys, comparing the UTF-8
bytes of the keys with `mem.bytes_cmp`. The fields of a record are sorted by Lean's `String`
order (`Map.WellFormed`), which is the lexicographic order of `List Char`; `utf8_lt_iff` shows
it is also the lexicographic order of the UTF-8 bytes, so the binary search is correct
(`rec_find_corr`).

The attribute instructions `op_get_attr`, `op_has_attr` and `op_has_attrs` get the record
they read from `exec.attr_record`, which returns the record of a record cell, or the attribute
record of an entity from the store. `AttrR` is what `attr_record` returns for a value; the
theorems about the instructions (`op_get_attr_of`, `op_has_attr_of`, `op_has_attrs_of`) take
it as a hypothesis, which `attr_record_rec` and `attr_record_other` prove for every value but
a UID, and `Store.lean` for UIDs.

The relations on the results (`GetR`, `HasR`) relate Cedar's `typeError` to any result of
the Rust, as `InstrSem.finish` maps it to a fault: where the Rust `attr_record` returns
`Err(Cedar(TypeError))`, and `op_has_attrs` returns `Ok(false)` for a chain that reaches a
value that is neither a record nor a UID, Cedar returns `typeError`.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed
open Cedarx.InstrSem Cedarc.Compiler
open Cedar.Spec
open Cedar.Data

namespace CedarxProofs

/-! ### The order of strings is the order of their UTF-8 bytes -/

theorem lex_of_toNat {a b : UInt8} {l1 l2 : List UInt8}
    (h : a.toNat ≤ b.toNat) (h' : a.toNat = b.toNat → List.Lex (· < ·) l1 l2) :
    List.Lex (· < ·) (a :: l1) (b :: l2) := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact List.Lex.rel (UInt8.lt_iff_toNat_lt.mpr h)
  · have : a = b := UInt8.toNat_inj.mp h
    subst this; exact List.Lex.cons (h' h)

theorem char_toNat_lt (c : Char) : c.val.toNat < 0x110000 := by
  have := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at this
  omega

/-- The encoding of a smaller character is smaller, whatever follows the two encodings. -/
theorem utf8EncodeChar_lt {c1 c2 : Char} (h : c1 < c2) (x y : List UInt8) :
    List.Lex (· < ·) (String.utf8EncodeChar c1 ++ x) (String.utf8EncodeChar c2 ++ y) := by
  have h1 := char_toNat_lt c1
  have h2 := char_toNat_lt c2
  have hlt : c1.val.toNat < c2.val.toNat := h
  simp only [String.utf8EncodeChar]
  generalize c1.val.toNat = v1 at *
  generalize c2.val.toNat = v2 at *
  split_ifs <;> simp only [List.cons_append, List.nil_append] <;>
  repeat' (apply lex_of_toNat <;> simp only [UInt8.toNat_ofNat', Nat.reducePow] <;> try intro)
  all_goals omega

/-- The UTF-8 bytes of a list of characters. -/
def encChars (l : List Char) : List UInt8 := l.flatMap String.utf8EncodeChar

theorem utf8_eq_encChars (s : String) : utf8 s = encChars s.toList := by
  simp only [utf8, encChars, String.toUTF8]
  rw [← String.utf8Encode_toList]
  simp [List.utf8Encode]

theorem utf8EncodeChar_ne_nil (c : Char) : String.utf8EncodeChar c ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [String.length_utf8EncodeChar] at this
  have := Char.utf8Size_pos c
  simp_all

theorem encChars_lt : ∀ {l1 l2 : List Char}, l1 < l2 → encChars l1 < encChars l2
  | [], c :: l, _ => by
    obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil (utf8EncodeChar_ne_nil c)
    simp only [encChars, List.flatMap_nil, List.flatMap_cons, hb, List.cons_append]
    exact List.nil_lt_cons _ _
  | c1 :: l1, c2 :: l2, h => by
    rcases List.cons_lt_cons_iff.mp h with h' | ⟨rfl, h'⟩
    · exact utf8EncodeChar_lt h' _ _
    · simp only [encChars, List.flatMap_cons]
      exact List.append_left_lt (encChars_lt h')
  | _ :: _, [], h => absurd h (List.not_lt_nil _)

/-- Lean's order on strings is the lexicographic order of their UTF-8 bytes. -/
theorem utf8_lt_iff {s1 s2 : String} : s1 < s2 ↔ utf8 s1 < utf8 s2 := by
  rw [← String.toList_lt_toList_iff, utf8_eq_encChars, utf8_eq_encChars]
  constructor
  · exact encChars_lt
  · intro h
    by_contra hn
    rcases List.le_iff_lt_or_eq.mp (List.not_lt.mp hn) with h' | h'
    · exact List.lt_asymm h (encChars_lt h')
    · rw [h'] at h; exact List.lt_irrefl _ h

/-! ### `bytes_cmp` -/

/-- The result of `bytes_cmp` on two byte strings in range: 0 if the first is smaller,
    1 if they are equal, 2 if it is greater. -/
def cmpBytes (l1 l2 : List UInt8) : Nat := if l1 < l2 then 0 else if l1 = l2 then 1 else 2

theorem cmpBytes_cons (a b : UInt8) (l1 l2 : List UInt8) :
    cmpBytes (a :: l1) (b :: l2) =
      if a < b then 0 else if b < a then 2 else cmpBytes l1 l2 := by
  simp only [cmpBytes, List.cons_lt_cons_iff, List.cons.injEq]
  by_cases hab : a < b
  · simp [hab]
  · by_cases hba : b < a
    · have : a ≠ b := fun e => by subst e; exact UInt8.lt_irrefl _ hba
      simp [hab, hba, this]
    · have : a = b := UInt8.le_antisymm (UInt8.not_lt.mp hba) (UInt8.not_lt.mp hab)
      simp [this]

theorem cmpBytes_eq_zero {l1 l2 : List UInt8} : cmpBytes l1 l2 = 0 ↔ l1 < l2 := by
  unfold cmpBytes; split_ifs <;> simp_all

theorem cmpBytes_eq_one {l1 l2 : List UInt8} : cmpBytes l1 l2 = 1 ↔ l1 = l2 := by
  unfold cmpBytes
  split_ifs with h1 h2
  · simp only [false_iff]; intro e; subst e; exact List.lt_irrefl _ h1
  · simp [h2]
  · simp [h2]

theorem cmpBytes_eq_two {l1 l2 : List UInt8} : cmpBytes l1 l2 = 2 ↔ l2 < l1 := by
  unfold cmpBytes
  split_ifs with h1 h2
  · simp only [false_iff]; exact List.lt_asymm h1
  · simp only [OfNat.one_ne_ofNat, false_iff]; subst h2; exact List.lt_irrefl _
  · simp only [true_iff]
    rcases List.le_iff_lt_or_eq.mp (List.not_lt.mp h1) with h | h
    · exact h
    · exact absurd h.symm h2

theorem cmpBytes_lt (l1 l2 : List UInt8) : cmpBytes l1 l2 < 3 := by
  unfold cmpBytes; split_ifs <;> omega

theorem toU8_lt_iff (x y : Std.U8) : toU8 x < toU8 y ↔ x < y := by
  rw [UInt8.lt_iff_toNat_lt, toU8_toNat, toU8_toNat]; rfl

/-- The `n` bytes of `s` from `o`. -/
def vbytes (s : alloc.vec.Vec Std.U8) (o n : Nat) : List UInt8 :=
  ((s.val.drop o).take n).map toU8

theorem vbytes_len {s : alloc.vec.Vec Std.U8} {o n : Nat} (h : o + n ≤ s.length) :
    (vbytes s o n).length = n := by
  simp only [alloc.vec.Vec.length] at h
  simp [vbytes]; omega

theorem vbytes_eq_bytesAt (s : alloc.vec.Vec Std.U8) (o n : Nat) :
    vbytes s o n = bytesAt (toBytes s) o n := (bytesAt_toBytes s o n).symm

theorem drop_vbytes (s : alloc.vec.Vec Std.U8) (o n i : Nat) :
    (vbytes s o n).drop i = vbytes s (o + i) (n - i) := by
  simp only [vbytes, ← List.map_drop, List.drop_take, List.drop_drop]

theorem vbytes_cons (s : alloc.vec.Vec Std.U8) (o n : Nat) (h : o < s.length) (hn : 0 < n) :
    vbytes s o n = toU8 s.val[o]! :: vbytes s (o + 1) (n - 1) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have ho : o < s.val.length := by scalar_tac
  simp only [vbytes, List.drop_eq_getElem_cons ho, List.take_succ_cons, List.map_cons,
    Nat.add_sub_cancel, getElem!_pos s.val o ho]

theorem vbytes_zero (s : alloc.vec.Vec Std.U8) (o : Nat) : vbytes s o 0 = [] := by
  simp [vbytes]

theorem vbytes_ne_nil (s : alloc.vec.Vec Std.U8) (o n : Nat) (h : o < s.length) (hn : 0 < n) :
    vbytes s o n ≠ [] := by
  rw [vbytes_cons s o n h hn]; simp

theorem bytes_cmp_loop_spec (s1 : alloc.vec.Vec Std.U8) (o1 n1 : Std.Usize)
    (s2 : alloc.vec.Vec Std.U8) (o2 n2 : Std.Usize) (n i : Std.Usize)
    (h1 : o1.val + n1.val ≤ s1.length) (h2 : o2.val + n2.val ≤ s2.length)
    (hn : n.val = min n1.val n2.val) (hi : i.val ≤ n.val) :
    mem.bytes_cmp_loop s1 o1 n1 s2 o2 n2 n i ⦃ r =>
      r.val = cmpBytes (vbytes s1 (o1.val + i.val) (n1.val - i.val))
        (vbytes s2 (o2.val + i.val) (n2.val - i.val)) ⦄ := by
  rw [mem.bytes_cmp_loop.eq_1]
  split
  · step as ⟨j1, hj1⟩
    step as ⟨x, hx⟩
    step as ⟨j2, hj2⟩
    step as ⟨y, hy⟩
    have e1 := vbytes_cons s1 (o1.val + i.val) (n1.val - i.val) (by scalar_tac) (by scalar_tac)
    have e2 := vbytes_cons s2 (o2.val + i.val) (n2.val - i.val) (by scalar_tac) (by scalar_tac)
    rw [e1, e2, cmpBytes_cons]
    have ex : toU8 s1.val[o1.val + i.val]! = toU8 x := by
      rw [hx, ← hj1, getElem!_pos s1.val _ (by scalar_tac)]
    have ey : toU8 s2.val[o2.val + i.val]! = toU8 y := by
      rw [hy, ← hj2, getElem!_pos s2.val _ (by scalar_tac)]
    simp only [ex, ey, toU8_lt_iff]
    split
    · simp [*]
    split
    · rename_i hxy hyx
      simp only [WP.spec_ok]; rfl
    · step as ⟨i3, hi3⟩
      apply WP.spec_mono (bytes_cmp_loop_spec s1 o1 n1 s2 o2 n2 n i3 h1 h2 hn (by scalar_tac))
      intro r hr
      rw [hr, hi3]
      simp only [Nat.sub_sub, Nat.add_assoc]
  · rename_i hge
    have hin : n.val ≤ i.val := by scalar_tac
    split
    · rename_i hlt
      have e1 : n1.val - i.val = 0 := by scalar_tac
      rw [e1, vbytes_zero]
      obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil
        (vbytes_ne_nil s2 (o2.val + i.val) (n2.val - i.val) (by scalar_tac) (by scalar_tac))
      rw [hb]
      simp [cmpBytes]
    split
    · rename_i _ heq
      have e1 : n1.val - i.val = 0 := by scalar_tac
      have e2 : n2.val - i.val = 0 := by scalar_tac
      rw [e1, e2, vbytes_zero, vbytes_zero]
      simp [cmpBytes]
    · rename_i hlt hne
      have e2 : n2.val - i.val = 0 := by scalar_tac
      rw [e2, vbytes_zero]
      obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil
        (vbytes_ne_nil s1 (o1.val + i.val) (n1.val - i.val) (by scalar_tac) (by scalar_tac))
      rw [hb]
      simp [cmpBytes]
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- `bytes_cmp` compares `s1[o1..o1+n1]` and `s2[o2..o2+n2]` lexicographically, and returns 3
    when a range is not in its segment. -/
@[step]
theorem bytes_cmp_spec (s1 : alloc.vec.Vec Std.U8) (o1 n1 : Std.Usize)
    (s2 : alloc.vec.Vec Std.U8) (o2 n2 : Std.Usize) :
    mem.bytes_cmp s1 o1 n1 s2 o2 n2 ⦃ r =>
      if o1.val + n1.val ≤ s1.length ∧ o2.val + n2.val ≤ s2.length then
        r.val = cmpBytes (vbytes s1 o1.val n1.val) (vbytes s2 o2.val n2.val)
      else r.val = 3 ⦄ := by
  unfold mem.bytes_cmp
  by_cases hr : o1.val + n1.val ≤ s1.length ∧ o2.val + n2.val ≤ s2.length
  case neg =>
    simp only [hr, ↓reduceIte]
    simp only [alloc.vec.Vec.len, gt_iff_lt]
    split
    · simp
    step as ⟨i2, hi2⟩
    split
    · simp
    split
    · simp
    step as ⟨i5, hi5⟩
    split
    · simp
    exfalso; apply hr; constructor <;> scalar_tac
  simp only [hr]
  obtain ⟨h1, h2⟩ := hr
  simp only [alloc.vec.Vec.len, gt_iff_lt]
  rw [ite_eq_right (by scalar_tac)]
  step as ⟨i2, hi2⟩
  rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
  step as ⟨i5, hi5⟩
  rw [ite_eq_right (by scalar_tac)]
  split <;> simp only [bind_ok]
  · apply WP.spec_mono (bytes_cmp_loop_spec s1 o1 n1 s2 o2 n2 n1 0#usize h1 h2
      (by scalar_tac) (by scalar_tac))
    intro r hr; simpa using hr
  · apply WP.spec_mono (bytes_cmp_loop_spec s1 o1 n1 s2 o2 n2 n2 0#usize h1 h2
      (by scalar_tac) (by scalar_tac))
    intro r hr; simpa using hr

/-! ### `rec_find` -/

theorem sortedBy_pairwise {α β} [LT β] [StrictLT β] {f : α → β} :
    ∀ {l : List α}, l.SortedBy f → l.Pairwise (fun x y => f x < f y)
  | [], _ => List.Pairwise.nil
  | _ :: _, h => List.Pairwise.cons (List.sortedBy_implies_head_lt_tail h)
      (sortedBy_pairwise (List.tail_sortedBy h))

/-- The keys of a well-formed map are strictly increasing. -/
theorem wf_keys_lt {kvs : List (Attr × Value)} (hwf : (Map.mk kvs).WellFormed)
    (i j : Nat) (hij : i < j) (hj : j < kvs.length) :
    (kvs[i]'(by omega)).1 < kvs[j].1 := by
  have h := sortedBy_pairwise (Map.wf_iff_sorted.mp hwf)
  simp only [Map.toList] at h
  exact List.pairwise_iff_getElem.mp h i j (by omega) hj hij

theorem string_ne_of_lt {s t : String} (h : s < t) : s ≠ t := by
  rintro rfl; exact Std.lt_irrefl h

/-- The field `rec_find_at_loop` compares is between the bounds. -/
theorem probe_spec (lo hi g : Std.U32) (h : lo.val < hi.val) :
    mem.probe lo hi g ⦃ mid => lo.val ≤ mid.val ∧ mid.val < hi.val ⦄ := by
  unfold mem.probe
  split
  · split
    · simp only [WP.spec_ok]; constructor <;> scalar_tac
    · step as ⟨d, hd⟩; step as ⟨d2, hd2⟩; step as ⟨mid, hmid⟩; constructor <;> scalar_tac
  · step as ⟨d, hd⟩; step as ⟨d2, hd2⟩; step as ⟨mid, hmid⟩; constructor <;> scalar_tac

section RecFind
variable (st rq li wk : alloc.vec.Vec Std.U8)

/-- The binary search of `rec_find_at_loop` between `lo` and `hi`, on a record whose `N` keys
    `K` are sorted, finds the field with key `k` when there is one: the keys before `lo` and
    from `hi` are not `k`. The guess `g` does not matter: any field between the bounds can be
    compared (`probe_spec`). -/
theorem rec_find_loop_spec (hplat : System.Platform.numBits = 64) (ks : alloc.vec.Vec Std.U8)
    (ko kl : Std.Usize) (g : Std.U32) (r : Std.U32) (or : Std.Usize) (N : Nat) (K : Nat → String) (k : String)
    (hor : or.val = r.val % 2^30)
    (hN : or.val + 5 + 8 * N ≤ (segOf st rq li wk r).length)
    (hK : ∀ i < N, MStrAt (Mem.ofVecs st rq li wk)
      ((Mem.ofVecs st rq li wk).recField (toU32 r) i).1 (K i))
    (hsort : ∀ i j, i < j → j < N → K i < K j)
    (hk : ko.val + kl.val ≤ ks.length) (hkb : vbytes ks ko.val kl.val = utf8 k)
    (lo hi : Std.U32) (hlh : lo.val ≤ hi.val) (hhi : hi.val ≤ N)
    (Hlo : ∀ i < lo.val, K i ≠ k) (Hhi : ∀ i, hi.val ≤ i → i < N → K i ≠ k) :
    mem.rec_loop_loop st rq li wk ks ko kl g (segOf st rq li wk r) or lo hi ⦃ o =>
      match o with
      | none => ∀ i < N, K i ≠ k
      | some v => ∃ i < N, K i = k ∧ toU32 v = ((Mem.ofVecs st rq li wk).recField (toU32 r) i).2 ⦄ := by
  rw [mem.rec_loop_loop.eq_1]
  split
  · rename_i hlt
    have hor' : or.val < 2^30 := by rw [hor]; exact mod_lt30 r
    step with probe_spec lo hi g (by scalar_tac) as ⟨mid, hm1, hm2⟩
    step with rec_field_spec hplat _ or mid hor' as ⟨kk, v, hkv⟩
    obtain ⟨hkk, hvv⟩ := hkv (by scalar_tac)
    have hf := recField_ofVecs st rq li wk r mid.val
    rw [← hor] at hf
    have ekk : toU32 kk = ((Mem.ofVecs st rq li wk).recField (toU32 r) mid.val).1 := by
      rw [hf, hkk]
    have evv : toU32 v = ((Mem.ofVecs st rq li wk).recField (toU32 r) mid.val).2 := by
      rw [hf, hvv]
    have hS := hK mid.val (by omega)
    rw [← ekk] at hS
    simp only [MStrAt, Mem.strLen, seg_ofVecs, off_toU32, size_ofVecs] at hS
    obtain ⟨hSr, hSb⟩ := hS
    step as ⟨sk, hsk⟩
    step as ⟨i2, hi2⟩
    subst hsk
    have hi2' : i2.val < 2^30 := by rw [hi2]; exact mod_lt30 kk
    step with str_view_spec _ i2 hi2' as ⟨p, n, hp, hn⟩
    have hn' := hn (by rw [hi2]; omega)
    step as ⟨c, hc⟩
    have hrange : p.val + n.val ≤ (segOf st rq li wk kk).length ∧ ko.val + kl.val ≤ ks.length := by
      refine ⟨?_, hk⟩; rw [hp, hn', hi2]; omega
    simp only [hrange, and_self, ↓reduceIte] at hc
    rw [hkb, vbytes_eq_bytesAt, hp, hn', hi2, hSb] at hc
    have hc3 := cmpBytes_lt (utf8 (K mid.val)) (utf8 k)
    split
    · rename_i h1
      have : c.val = 1 := by rw [h1]; rfl
      rw [this, eq_comm, cmpBytes_eq_one] at hc
      simp only [WP.spec_ok]
      exact ⟨mid.val, by omega, utf8_inj hc, evv⟩
    split
    · rename_i _ h0
      have : c.val = 0 := by rw [h0]; rfl
      rw [this, eq_comm, cmpBytes_eq_zero, ← utf8_lt_iff] at hc
      step as ⟨lo1, hlo1⟩
      apply rec_find_loop_spec hplat ks ko kl g r or N K k hor hN hK hsort hk hkb lo1 hi
        (by omega) hhi _ Hhi
      intro i hi'
      rcases Nat.lt_or_ge i lo.val with h | h
      · exact Hlo i h
      rcases Nat.lt_or_eq_of_le (show i ≤ mid.val by omega) with h' | h'
      · exact string_ne_of_lt (Std.lt_trans (hsort i mid.val h' (by omega)) hc)
      · subst h'; exact string_ne_of_lt hc
    split
    · rename_i _ _ h2
      have : c.val = 2 := by rw [h2]; rfl
      rw [this, eq_comm, cmpBytes_eq_two, ← utf8_lt_iff] at hc
      apply rec_find_loop_spec hplat ks ko kl g r or N K k hor hN hK hsort hk hkb lo mid
        (by omega) (by omega) Hlo
      intro i hi1 hi2
      rcases Nat.lt_or_ge i hi.val with h | h
      · rcases Nat.lt_or_eq_of_le hi1 with h' | h'
        · exact (string_ne_of_lt (Std.lt_trans hc (hsort mid.val i h' hi2))).symm
        · subst h'; exact (string_ne_of_lt hc).symm
      · exact Hhi i h hi2
    · rename_i h1 h0 h2
      exfalso
      have : c.val ≠ 0 ∧ c.val ≠ 1 ∧ c.val ≠ 2 := by
        refine ⟨fun e => h0 ?_, fun e => h1 ?_, fun e => h2 ?_⟩ <;> scalar_tac
      omega
  · simp only [WP.spec_ok]
    intro i hi'
    rcases Nat.lt_or_ge i lo.val with h | h
    · exact Hlo i h
    · exact Hhi i (by scalar_tac) hi'
termination_by hi.val - lo.val
decreasing_by all_goals scalar_decr_tac

/-- `rec_hit` finds the field `g` when its key is `k`. -/
theorem rec_hit_spec (hplat : System.Platform.numBits = 64) (ks : alloc.vec.Vec Std.U8)
    (ko kl : Std.Usize) (g : Std.U32) (r : Std.U32) (or : Std.Usize) (N : Nat) (K : Nat → String)
    (k : String)
    (hor : or.val = r.val % 2^30)
    (hN : or.val + 5 + 8 * N ≤ (segOf st rq li wk r).length)
    (hK : ∀ i < N, MStrAt (Mem.ofVecs st rq li wk)
      ((Mem.ofVecs st rq li wk).recField (toU32 r) i).1 (K i))
    (hk : ko.val + kl.val ≤ ks.length) (hkb : vbytes ks ko.val kl.val = utf8 k)
    (hi : Std.U32) (hhi : hi.val ≤ N) :
    mem.rec_hit st rq li wk ks ko kl g (segOf st rq li wk r) or hi ⦃ o =>
      match o with
      | none => True
      | some v => ∃ i < N, K i = k ∧ toU32 v = ((Mem.ofVecs st rq li wk).recField (toU32 r) i).2 ⦄ := by
  unfold mem.rec_hit
  split
  · rename_i hg
    have hgv : g.val < hi.val := by scalar_tac
    have hor' : or.val < 2^30 := by rw [hor]; exact mod_lt30 r
    step with rec_field_spec hplat _ or g hor' as ⟨kk, v, hkv⟩
    obtain ⟨hkk, hvv⟩ := hkv (by omega)
    have hf := recField_ofVecs st rq li wk r g.val
    rw [← hor] at hf
    have ekk : toU32 kk = ((Mem.ofVecs st rq li wk).recField (toU32 r) g.val).1 := by
      rw [hf, hkk]
    have evv : toU32 v = ((Mem.ofVecs st rq li wk).recField (toU32 r) g.val).2 := by
      rw [hf, hvv]
    have hS := hK g.val (by omega)
    rw [← ekk] at hS
    simp only [MStrAt, Mem.strLen, seg_ofVecs, off_toU32, size_ofVecs] at hS
    obtain ⟨hSr, hSb⟩ := hS
    step as ⟨sk, hsk⟩
    step as ⟨i2, hi2⟩
    subst hsk
    have hi2' : i2.val < 2^30 := by rw [hi2]; exact mod_lt30 kk
    step with str_view_spec _ i2 hi2' as ⟨p, n, hp, hn⟩
    have hn' := hn (by rw [hi2]; omega)
    split
    · rename_i hnk
      step as ⟨b, hb⟩
      split
      · rename_i hbt
        simp only [WP.spec_ok]
        have hb' := hb.mp hbt
        obtain ⟨-, -, hlist⟩ := hb'
        refine ⟨g.val, by omega, ?_, evv⟩
        have hnkv : n.val = kl.val := by scalar_tac
        have hv : vbytes (segOf st rq li wk kk) p.val kl.val = vbytes ks ko.val kl.val := by
          simp only [vbytes]
          rw [hlist]
        rw [hkb, vbytes_eq_bytesAt, hp, ← hnkv, hn', hi2, hSb] at hv
        exact utf8_inj hv
      · simp only [WP.spec_ok]
    · simp only [WP.spec_ok]
  · simp only [WP.spec_ok]

/-- The `i`-th key of a list of fields, `""` out of range. -/
def keyAt (kvs : List (Attr × Value)) (i : Nat) : String :=
  if h : i < kvs.length then kvs[i].1 else ""

theorem find?_mk_of_getElem {kvs : List (Attr × Value)} (hwf : (Map.mk kvs).WellFormed)
    {k : Attr} (i : Nat) (hi : i < kvs.length) (hk : kvs[i].1 = k) :
    (Map.mk kvs).find? k = some kvs[i].2 := by
  have hf : kvs.find? (fun x => x.1 == k) = some kvs[i] := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [hk], i, hi, rfl, fun j hj => ?_⟩
    have := wf_keys_lt hwf j i hj hi
    rw [hk] at this
    simp [string_ne_of_lt this]
  simp only [Map.find?, Map.toList, hf]

theorem find?_mk_none {kvs : List (Attr × Value)} {k : Attr}
    (h : ∀ i (hi : i < kvs.length), kvs[i].1 ≠ k) : (Map.mk kvs).find? k = none := by
  have hf : kvs.find? (fun x => x.1 == k) = none := by
    rw [List.find?_eq_none]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp [h i hi]
  simp only [Map.find?, Map.toList, hf]

/-- `rec_find_at r ks ko kl g` on a record with sorted keys and a key `k` at `ks[ko..ko+kl]`
    finds the field of key `k`, for any guess `g`: it returns the address of the value of `k`
    in the record, or `none` when `k` is not a key. -/
theorem rec_find_at_corr (hplat : System.Platform.numBits = 64) {kvs : List (Attr × Value)}
    {r : Std.U32} (ks : alloc.vec.Vec Std.U8) (ko kl : Std.Usize) (g : Std.U32) (k : String)
    (hr : OCorr (Mem.ofVecs st rq li wk) (.record (.mk kvs)) (toU32 r))
    (hwf : (Map.mk kvs).WellFormed)
    (hk : ko.val + kl.val ≤ ks.length) (hkb : vbytes ks ko.val kl.val = utf8 k) :
    mem.rec_find_at st rq li wk r ks ko kl g ⦃ o =>
      match o with
      | none => (Map.mk kvs).find? k = none
      | some a => ∃ v, (Map.mk kvs).find? k = some v ∧
          OCorr (Mem.ofVecs st rq li wk) v (toU32 a) ⦄ := by
  have hr' := hr
  simp only [OCorr] at hr'
  obtain ⟨-, hb, hcnt, -, hfl⟩ := hr'
  rw [size_ofVecs, off_toU32] at hb
  obtain ⟨hlen, hfs⟩ := OFields_iff.mp hfl
  rw [length_recFields] at hlen
  have hfld : ∀ i (hi : i < kvs.length),
      MStrAt (Mem.ofVecs st rq li wk) ((Mem.ofVecs st rq li wk).recField (toU32 r) i).1 kvs[i].1 ∧
      OCorr (Mem.ofVecs st rq li wk) kvs[i].2
        ((Mem.ofVecs st rq li wk).recField (toU32 r) i).2 := by
    intro i hi
    have := hfs i hi
    rwa [getElem_recFields] at this
  have hK : ∀ i < kvs.length, MStrAt (Mem.ofVecs st rq li wk)
      ((Mem.ofVecs st rq li wk).recField (toU32 r) i).1 (keyAt kvs i) := by
    intro i hi; simp only [keyAt, hi, ↓reduceDIte]; exact (hfld i hi).1
  have hsort : ∀ i j, i < j → j < kvs.length → keyAt kvs i < keyAt kvs j := by
    intro i j hij hj
    simp only [keyAt, hj, show i < kvs.length by omega, ↓reduceDIte]
    exact wf_keys_lt hwf i j hij hj
  unfold mem.rec_find_at
  step as ⟨sr, hsr⟩
  step as ⟨or, hor⟩
  subst hsr
  have hor' : or.val < 2^30 := by rw [hor]; exact mod_lt30 r
  step as ⟨hi, hhi⟩
  have ehi : hi.val = kvs.length := by
    rw [← hcnt, ← toU32_toNat, hhi (by omega), hor]
    simp only [Mem.count, seg_ofVecs, off_toU32]
  have fin : ∀ o : Option Std.U32, (match o with
      | none => ∀ i < kvs.length, keyAt kvs i ≠ k
      | some v => ∃ i < kvs.length, keyAt kvs i = k ∧
          toU32 v = ((Mem.ofVecs st rq li wk).recField (toU32 r) i).2) →
      (match o with
      | none => (Map.mk kvs).find? k = none
      | some a => ∃ v, (Map.mk kvs).find? k = some v ∧
          OCorr (Mem.ofVecs st rq li wk) v (toU32 a)) := by
    intro o ho
    cases o with
    | none =>
      apply find?_mk_none
      intro i hi
      have := ho i hi
      simpa [keyAt, hi] using this
    | some a =>
      obtain ⟨i, hi, hki, ha⟩ := ho
      simp only [keyAt, hi, ↓reduceDIte] at hki
      refine ⟨kvs[i].2, find?_mk_of_getElem hwf i hi hki, ?_⟩
      rw [ha]; exact (hfld i hi).2
  step with rec_hit_spec st rq li wk hplat ks ko kl g r or kvs.length (keyAt kvs) k
    hor (by rw [hor]; omega) hK hk hkb hi (by omega) as ⟨o, ho⟩
  cases o with
  | some a => simp only [WP.spec_ok]; exact fin (some a) ho
  | none =>
    unfold mem.rec_loop
    apply WP.spec_mono (rec_find_loop_spec st rq li wk hplat ks ko kl g r or kvs.length (keyAt kvs) k
      hor (by rw [hor]; omega) hK hsort hk hkb 0#u32 hi (by scalar_tac) (by omega)
      (by intro i hi; simp at hi) (by intro i h1 h2; omega))
    exact fin

/-- `rec_find` is `rec_find_at` with no guess. -/
theorem rec_find_corr (hplat : System.Platform.numBits = 64) {kvs : List (Attr × Value)}
    {r : Std.U32} (ks : alloc.vec.Vec Std.U8) (ko kl : Std.Usize) (k : String)
    (hr : OCorr (Mem.ofVecs st rq li wk) (.record (.mk kvs)) (toU32 r))
    (hwf : (Map.mk kvs).WellFormed)
    (hk : ko.val + kl.val ≤ ks.length) (hkb : vbytes ks ko.val kl.val = utf8 k) :
    mem.rec_find st rq li wk r ks ko kl ⦃ o =>
      match o with
      | none => (Map.mk kvs).find? k = none
      | some a => ∃ v, (Map.mk kvs).find? k = some v ∧
          OCorr (Mem.ofVecs st rq li wk) v (toU32 a) ⦄ := by
  unfold mem.rec_find
  exact rec_find_at_corr st rq li wk hplat ks ko kl _ k hr hwf hk hkb

end RecFind

/-! ### Cells read from memory, with `OCorr` -/

/-! ### A value held in memory is erased -/

mutual
/-- A canonical value held in memory is its own erasure: its sets are sorted. -/
theorem OCorr.erase_self (m : Mem) :
    ∀ (v : Value) (a : UInt32), OCorr m v a → Canonical v → erase v = v
  | .prim p, _, _, _ => by simp [erase]
  | .ext (.ipaddr ip), _, _, _ => by simp [erase]
  | .ext (.decimal _), _, _, _ => by simp [erase]
  | .ext (.datetime _), _, _, _ => by simp [erase]
  | .ext (.duration _), _, _, _ => by simp [erase]
  | .set (.mk vs), a, h, hc => by
    simp only [Canonical] at hc
    have hall : OAllIn m vs (m.setElems a) := by simp only [OCorr] at h; exact h.2.2.2.2.1
    rw [erase, OAllIn.eraseList_self m vs _ hall hc.2]
    exact congrArg Value.set (Set.make_elts hc.1)
  | .record (.mk kvs), a, h, hc => by
    simp only [Canonical] at hc
    have hf : OFields m kvs (m.recFields a) := by simp only [OCorr] at h; exact h.2.2.2.2
    rw [erase, OFields.eraseFields_self m kvs _ hf hc.2]

theorem OAllIn.eraseList_self (m : Mem) :
    ∀ (vs : List Value) (refs : List UInt32), OAllIn m vs refs → CanonicalList vs →
      eraseList vs = vs
  | [], _, _, _ => by simp [eraseList]
  | v :: vs, refs, h, hc => by
    simp only [OAllIn] at h
    simp only [CanonicalList] at hc
    obtain ⟨e, _, he⟩ := h.1
    rw [eraseList, OCorr.erase_self m v e he hc.1, OAllIn.eraseList_self m vs refs h.2 hc.2]

theorem OFields.eraseFields_self (m : Mem) :
    ∀ (kvs : List (Attr × Value)) (fs : List (UInt32 × UInt32)), OFields m kvs fs →
      CanonicalFields kvs → eraseFields kvs = kvs
  | [], _, _, _ => by simp [eraseFields]
  | (k, v) :: kvs, f :: fs, h, hc => by
    simp only [OFields] at h
    simp only [CanonicalFields] at hc
    rw [eraseFields, OCorr.erase_self m v f.2 h.1.2 hc.1,
      OFields.eraseFields_self m kvs fs h.2 hc.2]
  | (_, _) :: _, [], h, _ => by simp [OFields] at h
end

/-! ### The record `attr_record` reads -/

/-- The record the attribute instructions read for `v`: `v` itself if it is a record, the
    attributes of the entity `v` if it is a UID of `es`. -/
def AttrsOf (es : Entities) (v : Value) (mp : Map Attr Value) : Prop :=
  v = .record mp ∨ ∃ u d, v = .prim (.entityUID u) ∧ es.find? u = some d ∧ d.attrs = mp

/-- The result of `attr_record` for the value `v`: the address of the erased record `AttrsOf`
    gives, `none` for a UID not in `es`, and an error only for a value that is neither a
    record nor a UID. The erased record is canonical, so that `rec_find` can search it. -/
def AttrR (m : Mem) (es : Entities) (v : Value) :
    core.result.Result (Option Std.U32) exec.Stop → Prop
  | .Ok (some a) => ∃ mp, AttrsOf es v mp ∧ Canonical (erase (.record mp)) ∧
      OCorr m (erase (.record mp)) (toU32 a)
  | .Ok none => ∃ u, v = .prim (.entityUID u) ∧ es.find? u = none
  | .Err _ => valTag v ≠ TAG_REC ∧ valTag v ≠ TAG_UID

/-- The tag `t` and the address `a` represent `v`: `t` is the tag of `v`, and a record or a
    UID is held at `a`. -/
def RepR (m : Mem) (v : Value) (t : Std.U8) (a : Std.U32) : Prop :=
  toU8 t = valTag v ∧ (valTag v = TAG_REC ∨ valTag v = TAG_UID → OCorr m v (toU32 a))

theorem CellO.repR {m : Mem} {v : Value} {c : prog.Cell} (h : CellO m v c) :
    RepR m v c.tag (UScalar.cast .U32 c.pay) := by
  refine ⟨h.tag, fun hv => ?_⟩
  have hb : valTag v ≠ TAG_BOOL := by rcases hv with hv | hv <;> rw [hv] <;> decide
  have hi : isNum (valTag v) = false := by rcases hv with hv | hv <;> rw [hv] <;> decide
  obtain ⟨hp, ho⟩ := h.ref hb hi
  rwa [toU32_addr hp]

theorem tag_rec_iff {t : Std.U8} {v : Value} (h : toU8 t = valTag v) :
    t = mem.TAG_REC ↔ valTag v = TAG_REC := by
  rw [← h]
  constructor
  · rintro rfl; exact toU8_TAG_REC
  · intro e; exact toU8_inj (e.trans toU8_TAG_REC.symm)

theorem tag_uid_iff {t : Std.U8} {v : Value} (h : toU8 t = valTag v) :
    t = mem.TAG_UID ↔ valTag v = TAG_UID := by
  rw [← h]
  constructor
  · rintro rfl; exact toU8_TAG_UID
  · intro e; exact toU8_inj (e.trans toU8_TAG_UID.symm)

theorem attrsOf_other {v : Value} (h1 : valTag v ≠ TAG_REC) (h2 : valTag v ≠ TAG_UID)
    (f : EntityUID → Cedar.Spec.Result (Map Attr Value)) : attrsOf v f = .error .typeError := by
  rcases v with ⟨p⟩ | _ | _ | _
  · cases p <;> simp_all [attrsOf, valTag]
  all_goals simp_all [attrsOf, valTag]

section AttrRecord
variable (st rq li wk : alloc.vec.Vec Std.U8)

/-- `attr_record` on a record returns its address. -/
theorem attr_record_rec {E : Type} (EI : exec.Entities E) (ents : E) (es : Entities)
    (mp : Map Attr Value) (t : Std.U8) (a : Std.U32)
    (hc : Canonical (.record mp)) (hr : RepR (Mem.ofVecs st rq li wk) (.record mp) t a) :
    exec.attr_record EI st rq li wk ents t a ⦃ r =>
      AttrR (Mem.ofVecs st rq li wk) es (.record mp) r ⦄ := by
  obtain ⟨ht, ho⟩ := hr
  have hv : valTag (.record mp) = TAG_REC := by rcases mp with ⟨kvs⟩; rfl
  have htr : t = mem.TAG_REC := (tag_rec_iff ht).mpr hv
  have ho := ho (.inl hv)
  unfold exec.attr_record
  simp only [htr, ↓reduceIte, WP.spec_ok, AttrR]
  refine ⟨mp, .inl rfl, ?_⟩
  rw [OCorr.erase_self _ _ _ ho hc]
  exact ⟨hc, ho⟩

/-- `attr_record` on a value that is neither a record nor a UID returns an error. -/
theorem attr_record_other {E : Type} (EI : exec.Entities E) (ents : E) (es : Entities)
    (v : Value) (t : Std.U8) (a : Std.U32)
    (h1 : valTag v ≠ TAG_REC) (h2 : valTag v ≠ TAG_UID)
    (hr : RepR (Mem.ofVecs st rq li wk) v t a) :
    exec.attr_record EI st rq li wk ents t a ⦃ r =>
      AttrR (Mem.ofVecs st rq li wk) es v r ⦄ := by
  have hnr : ¬ t = mem.TAG_REC := fun e => h1 ((tag_rec_iff hr.1).mp e)
  have hnu : ¬ t = mem.TAG_UID := fun e => h2 ((tag_uid_iff hr.1).mp e)
  unfold exec.attr_record
  simp only [hnr, hnu, ↓reduceIte, WP.spec_ok, AttrR]
  exact ⟨h1, h2⟩

/-- `attr_record` on a value that is not a UID. -/
theorem attr_record_nonuid {E : Type} (EI : exec.Entities E) (ents : E) (es : Entities)
    (v : Value) (t : Std.U8) (a : Std.U32) (hc : Canonical v)
    (h2 : valTag v ≠ TAG_UID) (hr : RepR (Mem.ofVecs st rq li wk) v t a) :
    exec.attr_record EI st rq li wk ents t a ⦃ r =>
      AttrR (Mem.ofVecs st rq li wk) es v r ⦄ := by
  by_cases h1 : valTag v = TAG_REC
  · obtain ⟨kvs, rfl⟩ := valTag_rec h1
    exact attr_record_rec st rq li wk EI ents es _ t a hc hr
  · exact attr_record_other st rq li wk EI ents es v t a h1 h2 hr

end AttrRecord

/-! ### The attribute instructions -/

/-- The result of a Rust instruction returning a cell, and the result of the Cedar operation
    it computes: `Ok` of a cell holding the erased value (which is canonical, as the stack
    relation asks), or the same Cedar error. Cedar's
    `typeError` relates to any result (`InstrSem.finish` maps it to a fault). -/
def GetR (m : Mem) : Cedar.Spec.Result Value → core.result.Result prog.Cell exec.Stop → Prop
  | .ok v, .Ok c => CellO m (erase v) c ∧ Canonical (erase v)
  | .error .typeError, _ => True
  | .error .entityDoesNotExist, .Err (.Cedar .EntityDoesNotExist) => True
  | .error .attrDoesNotExist, .Err (.Cedar .AttrDoesNotExist) => True
  | .error .tagDoesNotExist, .Err (.Cedar .TagDoesNotExist) => True
  | _, _ => False

/-- The result of a Rust instruction returning a boolean, and the result of the Cedar
    operation it computes: `Ok b` and the boolean `b`. Cedar's `typeError` relates to any
    result (`InstrSem.finish` maps it to a fault). -/
def HasR : Cedar.Spec.Result Value → core.result.Result Bool exec.Stop → Prop
  | .ok v, .Ok b => v = .prim (.bool b)
  | .error .typeError, _ => True
  | _, _ => False

theorem vbytes_all (s : alloc.vec.Vec Std.U8) : vbytes s 0 s.length = s.val.map toU8 := by
  simp [vbytes]

theorem canonical_erase_record {mp : Map Attr Value} (hc : Canonical (erase (.record mp))) :
    ∃ kvs, mp = Map.mk kvs ∧ (Map.mk (eraseFields kvs)).WellFormed ∧
      CanonicalFields (eraseFields kvs) := by
  rcases mp with ⟨kvs⟩
  simp only [erase, Canonical] at hc
  exact ⟨kvs, rfl, hc⟩

theorem find?_empty (a : Attr) : (Map.empty : Map Attr Value).find? a = none := by
  simp [Map.find?, Map.empty, Map.toList]

section Instrs
variable (st rq li wk : alloc.vec.Vec Std.U8)

/-- `rec_find` with the bytes of `a` at `ks[ko..ko+kl]` on the erased record of `mp` finds the
    erasure of the value of `a` in `mp`. -/
theorem rec_find_at_erased_at (hplat : System.Platform.numBits = 64) {mp : Map Attr Value}
    {r : Std.U32} (ks : alloc.vec.Vec Std.U8) (ko kl : Std.Usize) (g : Std.U32) (a : Attr)
    (hc : Canonical (erase (.record mp)))
    (ho : OCorr (Mem.ofVecs st rq li wk) (erase (.record mp)) (toU32 r))
    (hk : ko.val + kl.val ≤ ks.length) (hkb : vbytes ks ko.val kl.val = utf8 a) :
    mem.rec_find_at st rq li wk r ks ko kl g ⦃ o =>
      match o with
      | none => mp.find? a = none
      | some x => ∃ w, mp.find? a = some w ∧ Canonical (erase w) ∧
          OCorr (Mem.ofVecs st rq li wk) (erase w) (toU32 x) ⦄ := by
  obtain ⟨kvs, rfl, hwf, hcf⟩ := canonical_erase_record hc
  simp only [erase] at ho
  apply WP.spec_mono (rec_find_at_corr st rq li wk hplat ks ko kl g a ho hwf hk hkb)
  intro o ho'
  rw [find?_eraseFields] at ho'
  cases o with
  | none => simpa using ho'
  | some x =>
    obtain ⟨v, hv, hov⟩ := ho'
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
    refine ⟨w, hw, ?_, hov⟩
    have hm : (a, erase w) ∈ eraseFields kvs := by
      apply Map.find?_mem_toList (m := Map.mk (eraseFields kvs))
      rw [find?_eraseFields, hw]; rfl
    exact CanonicalFields_iff.mp hcf _ hm

/-- `rec_find_at_erased_at` with no guess. -/
theorem rec_find_erased_at (hplat : System.Platform.numBits = 64) {mp : Map Attr Value}
    {r : Std.U32} (ks : alloc.vec.Vec Std.U8) (ko kl : Std.Usize) (a : Attr)
    (hc : Canonical (erase (.record mp)))
    (ho : OCorr (Mem.ofVecs st rq li wk) (erase (.record mp)) (toU32 r))
    (hk : ko.val + kl.val ≤ ks.length) (hkb : vbytes ks ko.val kl.val = utf8 a) :
    mem.rec_find st rq li wk r ks ko kl ⦃ o =>
      match o with
      | none => mp.find? a = none
      | some x => ∃ w, mp.find? a = some w ∧ Canonical (erase w) ∧
          OCorr (Mem.ofVecs st rq li wk) (erase w) (toU32 x) ⦄ := by
  unfold mem.rec_find
  exact rec_find_at_erased_at st rq li wk hplat ks ko kl _ a hc ho hk hkb

/-- `rec_find_at` with the bytes of `attr` on the erased record of `mp` finds the erasure of
    the value of `a` in `mp`, for any guess `g`. -/
theorem rec_find_at_erased (hplat : System.Platform.numBits = 64) {mp : Map Attr Value}
    {r : Std.U32} (attr : alloc.vec.Vec Std.U8) (g : Std.U32) (a : Attr)
    (hc : Canonical (erase (.record mp)))
    (ho : OCorr (Mem.ofVecs st rq li wk) (erase (.record mp)) (toU32 r))
    (hattr : attr.val.map toU8 = utf8 a) :
    mem.rec_find_at st rq li wk r attr 0#usize (alloc.vec.Vec.len attr) g ⦃ o =>
      match o with
      | none => mp.find? a = none
      | some x => ∃ w, mp.find? a = some w ∧ Canonical (erase w) ∧
          OCorr (Mem.ofVecs st rq li wk) (erase w) (toU32 x) ⦄ :=
  rec_find_at_erased_at st rq li wk hplat attr 0#usize (alloc.vec.Vec.len attr) g a hc ho
    (by simp)
    (by
      show vbytes attr 0 (alloc.vec.Vec.len attr).val = utf8 a
      rw [alloc.vec.Vec.len_val, vbytes_all, hattr])

/-- `rec_find` with the bytes of `attr` on the erased record of `mp` finds the erasure of the
    value of `a` in `mp`. -/
theorem rec_find_erased (hplat : System.Platform.numBits = 64) {mp : Map Attr Value}
    {r : Std.U32} (attr : alloc.vec.Vec Std.U8) (a : Attr)
    (hc : Canonical (erase (.record mp)))
    (ho : OCorr (Mem.ofVecs st rq li wk) (erase (.record mp)) (toU32 r))
    (hattr : attr.val.map toU8 = utf8 a) :
    mem.rec_find st rq li wk r attr 0#usize (alloc.vec.Vec.len attr) ⦃ o =>
      match o with
      | none => mp.find? a = none
      | some x => ∃ w, mp.find? a = some w ∧ Canonical (erase w) ∧
          OCorr (Mem.ofVecs st rq li wk) (erase w) (toU32 x) ⦄ := by
  unfold mem.rec_find
  exact rec_find_at_erased st rq li wk hplat attr _ a hc ho hattr

theorem branch_ok {T : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok x : core.result.Result T exec.Stop) =
      ok (core.ops.control_flow.ControlFlow.Continue x) := rfl

theorem branch_err {T : Type} (e : exec.Stop) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T exec.Stop) =
      ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) := rfl

/-- `op_get_attr` is Cedar's `getAttr`, given what `attr_record` returns for the value of the
    cell. -/
theorem op_get_attr_of (hplat : System.Platform.numBits = 64) {E : Type} (EI : exec.Entities E)
    (ents : E) (es : Entities) (c : prog.Cell) (v : Value) (attr : alloc.vec.Vec Std.U8)
    (g : Std.U32) (a : Attr)
    (hA : exec.attr_record EI st rq li wk ents c.tag (UScalar.cast .U32 c.pay) ⦃ r =>
      AttrR (Mem.ofVecs st rq li wk) es v r ⦄)
    (hattr : attr.val.map toU8 = utf8 a) :
    exec.op_get_attr EI st rq li wk ents c attr g ⦃ r =>
      GetR (Mem.ofVecs st rq li wk) (getAttr v a es) r ⦄ := by
  unfold exec.op_get_attr
  simp only [exec.addr_of, bind_ok]
  step with hA as ⟨r, hr⟩
  rcases r with (_ | ⟨r1⟩) | e
  · obtain ⟨u, rfl, hu⟩ := hr
    simp only [branch_ok, bind_ok]
    simp [getAttr, attrsOf, Entities.attrs, Map.findOrErr, hu, GetR]
  · obtain ⟨mp, hmp, hc, ho⟩ := hr
    have hatt : attrsOf v es.attrs = .ok mp := by
      rcases hmp with rfl | ⟨u, d, rfl, hd, rfl⟩
      · rfl
      · simp [attrsOf, Entities.attrs, Map.findOrErr, hd]
    simp only [branch_ok, bind_ok]
    step with rec_find_at_erased st rq li wk hplat attr g a hc ho hattr as ⟨o, ho'⟩
    cases o with
    | none =>
      simp [getAttr, hatt, Map.findOrErr, ho', GetR]
    | some x =>
      obtain ⟨w, hw, hcw, how⟩ := ho'
      step with cell_from_ocorr st rq li wk x (erase w) how as ⟨c1, hc1⟩
      simp [getAttr, hatt, Map.findOrErr, hw, GetR, hc1, hcw]
  · simp only [branch_err, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rw [show getAttr v a es = .error .typeError by
      simp [getAttr, attrsOf_other hr.1 hr.2]]
    simp [GetR]

/-- `op_has_attr` is Cedar's `hasAttr`, given what `attr_record` returns for the value of the
    cell. -/
theorem op_has_attr_of (hplat : System.Platform.numBits = 64) {E : Type} (EI : exec.Entities E)
    (ents : E) (es : Entities) (c : prog.Cell) (v : Value) (attr : alloc.vec.Vec Std.U8)
    (a : Attr)
    (hA : exec.attr_record EI st rq li wk ents c.tag (UScalar.cast .U32 c.pay) ⦃ r =>
      AttrR (Mem.ofVecs st rq li wk) es v r ⦄)
    (hattr : attr.val.map toU8 = utf8 a) :
    exec.op_has_attr EI st rq li wk ents c attr ⦃ r => HasR (hasAttr v a es) r ⦄ := by
  unfold exec.op_has_attr
  simp only [exec.addr_of, bind_ok]
  step with hA as ⟨r, hr⟩
  rcases r with (_ | ⟨r1⟩) | e
  · obtain ⟨u, rfl, hu⟩ := hr
    simp only [branch_ok, bind_ok]
    simp [hasAttr, attrsOf, Entities.attrsOrEmpty, hu, HasR, Map.contains]
  · obtain ⟨mp, hmp, hc, ho⟩ := hr
    have hatt : attrsOf v (fun uid => .ok (es.attrsOrEmpty uid)) = .ok mp := by
      rcases hmp with rfl | ⟨u, d, rfl, hd, rfl⟩
      · rfl
      · simp [attrsOf, Entities.attrsOrEmpty, hd]
    simp only [branch_ok, bind_ok]
    step with rec_find_erased st rq li wk hplat attr a hc ho hattr as ⟨o, ho'⟩
    cases o with
    | none => simp [hasAttr, hatt, Map.contains, ho', HasR]
    | some x =>
      obtain ⟨w, hw, -, -⟩ := ho'
      simp [hasAttr, hatt, Map.contains, hw, HasR]
  · simp only [branch_err, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rw [show hasAttr v a es = .error .typeError by
      simp [hasAttr, attrsOf_other hr.1 hr.2]]
    simp [HasR]

/-- `attr_record` returns `AttrR` on every canonical value its arguments represent. -/
def AttrRecOK {E : Type} (EI : exec.Entities E) (ents : E) (es : Entities) : Prop :=
  ∀ (w : Value) (t : Std.U8) (a : Std.U32), Canonical w → RepR (Mem.ofVecs st rq li wk) w t a →
    exec.attr_record EI st rq li wk ents t a ⦃ r => AttrR (Mem.ofVecs st rq li wk) es w r ⦄

theorem hasAttrs_loop_nil (w : Value) (es : Entities) :
    hasAttrs.loop w [] es = .ok (.prim (.bool true)) := by
  simp [hasAttrs.loop]

/-- `op_has_attrs_loop` from `i` is Cedar's `hasAttrs.loop` on the attributes from `i`. -/
theorem op_has_attrs_loop_of (hplat : System.Platform.numBits = 64) {E : Type}
    (EI : exec.Entities E) (ents : E) (es : Entities)
    (HA : AttrRecOK st rq li wk EI ents es)
    (chain : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (rest : List Attr)
    (hch : chain.val.map (fun x => x.val.map toU8) = rest.map utf8)
    (w : Value) (t : Std.U8) (a : Std.U32) (i : Std.Usize)
    (hw : Canonical w) (hr : RepR (Mem.ofVecs st rq li wk) w t a) :
    exec.op_has_attrs_loop EI st rq li wk ents chain t a i ⦃ r =>
      HasR (hasAttrs.loop w (rest.drop i.val) es) r ⦄ := by
  have hlen : chain.length = rest.length := by
    have := congrArg List.length hch; simpa using this
  rw [exec.op_has_attrs_loop.eq_1]
  simp only [alloc.vec.Vec.len]
  split
  · rename_i hi
    have hi' : i.val < rest.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi']
    step with HA w t a hw hr as ⟨r, hr'⟩
    rcases r with (_ | ⟨r2⟩) | e
    · obtain ⟨u, rfl, hu⟩ := hr'
      simp [hasAttrs.loop, attrsOf, Entities.attrsOrEmpty, hu, HasR]
    · obtain ⟨mp, hmp, hc, ho⟩ := hr'
      have hatt : attrsOf w (fun uid => .ok (es.attrsOrEmpty uid)) = .ok mp := by
        rcases hmp with rfl | ⟨u, d, rfl, hd, rfl⟩
        · rfl
        · simp [attrsOf, Entities.attrsOrEmpty, hd]
      simp only
      step as ⟨attr, hattr⟩
      have hattr' : attr.val.map toU8 = utf8 rest[i.val] := by
        have := congrArg (fun l => l[i.val]?) hch
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi',
          List.getElem?_eq_getElem (show i.val < chain.val.length by scalar_tac)] at this
        simp only [Option.map_some, Option.some.injEq] at this
        rw [hattr]; exact this
      step with rec_find_erased st rq li wk hplat attr rest[i.val] hc ho hattr' as ⟨o, ho'⟩
      cases o with
      | none => simp [hasAttrs.loop, hatt, ho', HasR]
      | some x =>
        obtain ⟨w1, hw1, hcw1, how1⟩ := ho'
        simp only
        step as ⟨sv, hsv⟩
        step as ⟨ov, hov⟩
        subst hsv
        step as ⟨t1, ht1, _⟩
        step as ⟨i4, hi4⟩
        have hr1 : RepR (Mem.ofVecs st rq li wk) (erase w1) t1 x := by
          refine ⟨?_, fun _ => how1⟩
          rw [ht1, hov, ← tag_ofVecs, how1.tag]
        apply WP.spec_mono (op_has_attrs_loop_of hplat EI ents es HA chain rest hch
          (erase w1) t1 x i4 hcw1 hr1)
        intro r hr2
        rw [show i4.val = i.val + 1 by scalar_tac] at hr2
        simp only [hasAttrs.loop, hatt, hw1]
        rw [← hasAttrs_loop_erase]
        exact hr2
    · have : hasAttrs.loop w (rest[i.val] :: rest.drop (i.val + 1)) es = .error .typeError := by
        simp [hasAttrs.loop, attrsOf_other hr'.1 hr'.2]
      rw [this]
      rcases e with _ | _ <;> simp [HasR]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac), hasAttrs_loop_nil]
    rfl
termination_by chain.length - i.val
decreasing_by scalar_decr_tac

/-- `op_has_attrs` is Cedar's `hasAttrs`, given what `attr_record` returns. -/
theorem op_has_attrs_of (hplat : System.Platform.numBits = 64) {E : Type}
    (EI : exec.Entities E) (ents : E) (es : Entities)
    (HA : AttrRecOK st rq li wk EI ents es)
    (c : prog.Cell) (v : Value) (hv : Canonical v) (hc : CellO (Mem.ofVecs st rq li wk) v c)
    (chain : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a : Attr) (rest : List Attr)
    (hch : chain.val.map (fun x => x.val.map toU8) = (a :: rest).map utf8) :
    exec.op_has_attrs EI st rq li wk ents c chain ⦃ r =>
      HasR (Cedar.Spec.hasAttrs v a rest es) r ⦄ := by
  unfold exec.op_has_attrs
  simp only [exec.addr_of, bind_ok]
  apply WP.spec_mono (op_has_attrs_loop_of st rq li wk hplat EI ents es HA chain (a :: rest)
    hch v c.tag _ 0#usize hv hc.repR)
  intro r hr
  simpa [Cedar.Spec.hasAttrs] using hr

/-! #### On a value that is not a UID -/

end Instrs

end CedarxProofs
