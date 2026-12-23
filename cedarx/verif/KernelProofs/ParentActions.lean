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

import KernelProofs.WithActions
import KernelProofs.IndexReach
import KernelProofs.IndexBuildComplete
import KernelProofs.DecodeInstr
import KernelProofs.PackComplete

/-!
# The schema actions a store names as parents

`actions::add_parent_actions` (`kernel/src/actions.rs`) packs the record with no fields into the
store buffer, collects the schema actions whose keys are keys of index entries without data, and,
when there are any, builds the index again from the entities of the old index and these actions,
each with the schema's ancestors as parents. This file proves what it returns, on the Aeneas
translation.

* `parentActions cs es`: the actions of `cs` that `es` lacks and names as ancestors.
  `withActs P es`: `es` with the action entity (`actionData`) of each action of `P` it lacks.
  `ParentSet cs es P`: `P` holds actions of `cs` that `es` lacks, among them every action of
  `parentActions cs es`. `ParentClosure cs es es1`: `es1` is the transitive closure
  (`IndexReach.ClosureOf`) of `withActs P es` for such a `P`.
* `add_parent_actions_storeR`: when `add_parent_actions` returns an index on the store that
  `Store::new` built, the index holds such a closure `es1` (`IxOK`, `IndexSem`, `StoreR` on the
  extended buffer), and the address it returns holds the record with no fields. With no action to
  add, the index and the entities are unchanged.
* `add_parent_actions_total`: `add_parent_actions` returns, with an index or `TooLarge`.
* `parentClosure_insertActions`: with an environment, when `checkEntities` accepts
  `insertActions cs es1`, `insertActions cs es1` is `addActions cs es`.
* `parentClosure_esCanonical`: the closure keeps the attribute and tag records canonical.

The set `P` is bounded on both sides rather than equal to `parentActions cs es`: the kernel adds the
actions that are keys of entries without data, and `IndexBuild.KRel` does not state that every item
of a `KEntities` is the key of an entity or of a parent, so an entry without data need not be an
ancestor of an entity of `es`.
-/
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Thm
open Cedar.Data
open Cedarc.Schema

namespace KernelProofs.ParentActions

open KernelProofs KernelProofs.Index KernelProofs.IndexBuild KernelProofs.SchemaCheck
open KernelProofs.SchemaComplete

/-! ### Item buffers -/

/-- `buf` and `off` hold the items `L`, each of at least 8 bytes: item `t` is
    `buf[off[t]..off[t+1]]`, and the buffer has at most `u32::MAX` bytes. -/
structure Items (buf : alloc.vec.Vec Std.U8) (off : alloc.vec.Vec Std.U32)
    (L : List (List UInt8)) : Prop where
  len : off.length = L.length + 1
  bytes : buf.val.map toU8 = L.flatten
  offs : ∀ t ≤ L.length, gv off t = (L.take t).flatten.length
  small : buf.length ≤ 2^32 - 1
  key8 : ∀ x ∈ L, 8 ≤ x.length

theorem flatten_length_le {L : List (List UInt8)} (h : ∀ x ∈ L, 8 ≤ x.length) :
    8 * L.length ≤ L.flatten.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    have := h x List.mem_cons_self
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem Items.count {buf off L} (h : Items buf off L) : 8 * L.length ≤ buf.length := by
  have e : buf.length = L.flatten.length := by
    rw [← h.bytes]; simp [alloc.vec.Vec.length]
  rw [e]; exact flatten_length_le h.key8

theorem items_empty (off : alloc.vec.Vec Std.U32) (h : off.val = [0#u32]) :
    Items (alloc.vec.Vec.new Std.U8) off [] := by
  refine ⟨by simp [alloc.vec.Vec.length, h], by simp [alloc.vec.Vec.new], fun t ht => ?_,
    by simp [alloc.vec.Vec.new, alloc.vec.Vec.length], fun x hx => by cases hx⟩
  simp at ht; subst ht; simp [gv, h]

theorem take_succ_flatten_length (L : List (List UInt8)) {t : Nat} (ht : t < L.length) :
    (L.take (t + 1)).flatten.length = (L.take t).flatten.length + (L[t]).length := by
  simp only [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]

theorem flatten_split (L : List (List UInt8)) {t : Nat} (ht : t < L.length) :
    L.flatten = (L.take t).flatten ++ L[t] ++ (L.drop (t + 1)).flatten := by
  have e := List.take_append_drop t L
  calc L.flatten = (L.take t ++ L.drop t).flatten := by rw [e]
    _ = _ := by rw [List.flatten_append, List.drop_eq_getElem_cons ht, List.flatten_cons,
      List.append_assoc]

/-- Item `t` of the buffer is `L[t]`. -/
theorem Items.ib {buf off L} (h : Items buf off L) {t : Nat} (ht : t < L.length) :
    ib buf off t = L[t] := by
  unfold IndexBuild.ib vbytes
  rw [h.offs t (by omega), h.offs (t + 1) (by omega), take_succ_flatten_length L ht,
    Nat.add_sub_cancel_left, List.map_take, List.map_drop, h.bytes, flatten_split L ht,
    List.append_assoc, List.drop_left, List.take_left']
  rfl

theorem Items.validOff {buf off L} (h : Items buf off L) : ValidOff buf off (off.length - 1) := by
  have hl := h.len
  have hb : buf.length = L.flatten.length := by rw [← h.bytes]; simp [alloc.vec.Vec.length]
  refine ⟨by omega, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [h.offs t (by omega), h.offs (t + 1) (by omega), take_succ_flatten_length L (by omega)]
    omega
  · rw [h.offs (t + 1) (by omega), hb]
    have := List.take_append_drop (t + 1) L
    have e : L.flatten.length = (L.take (t + 1)).flatten.length + (L.drop (t + 1)).flatten.length := by
      conv_lhs => rw [← this]
      simp
    omega
  · rw [h.offs t (by omega), h.offs (t + 1) (by omega), take_succ_flatten_length L (by omega)]
    have := h.key8 _ (List.getElem_mem (by omega : t < L.length))
    omega

theorem Items.push {buf off L} (h : Items buf off L) {buf1 : alloc.vec.Vec Std.U8}
    {off1 : alloc.vec.Vec Std.U32} {xs : List Std.U8} {x : Std.U32} (hb : buf1.val = buf.val ++ xs)
    (ho : off1.val = off.val ++ [x]) (hx : x.val = buf1.length) (hs : buf1.length ≤ 2^32 - 1)
    (h8 : 8 ≤ xs.length) : Items buf1 off1 (L ++ [xs.map toU8]) := by
  have hl := h.len
  have hb' : buf.length = L.flatten.length := by rw [← h.bytes]; simp [alloc.vec.Vec.length]
  have hb1 : buf1.length = buf.length + xs.length := by
    simp [alloc.vec.Vec.length, hb]
  refine ⟨?_, ?_, fun t ht => ?_, hs, fun y hy => ?_⟩
  · simp [alloc.vec.Vec.length, ho] at hl ⊢; omega
  · rw [hb]; simp [h.bytes]
  · rw [gv_push off off1 x ho t]
    simp only [List.length_append, List.length_singleton] at ht
    by_cases ht' : t ≤ L.length
    · rw [List.take_append_of_le_length ht']
      rcases Nat.lt_or_ge t L.length with ht2 | ht2
      · rw [ite_eq_left (by omega)]; exact h.offs t ht'
      · have : t = L.length := by omega
        subst this
        rw [ite_eq_left (by omega)]; exact h.offs _ (le_refl _)
    · have : t = L.length + 1 := by omega
      subst this
      rw [ite_eq_right (by omega), ite_eq_left (by omega), hx, List.take_of_length_le (by simp)]
      simp only [List.flatten_append, List.flatten_singleton, List.length_append, List.length_map]
      omega
  · rcases List.mem_append.mp hy with hy | hy
    · exact h.key8 y hy
    · simp at hy; subst hy; simpa using h8

theorem usize_max_ge (hplat : System.Platform.numBits = 64) : 2^63 ≤ Std.Usize.max := by
  rw [usize_max_of_64 hplat]; omega

/-! ### `push_item`, `push_run`, `spans` -/

theorem push_item_spec (hplat : System.Platform.numBits = 64) {buf : alloc.vec.Vec Std.U8}
    {off : alloc.vec.Vec Std.U32} {L : List (List UInt8)} (hI : Items buf off L)
    (src : alloc.vec.Vec Std.U8) (o n : Std.Usize) (hin : o.val + n.val ≤ src.length)
    (hn : n.val < 2^34) (h8 : 8 ≤ n.val) :
    actions.push_item buf off src o n ⦃ r =>
      (r.1 = .Ok () ∧ Items r.2.1 r.2.2 (L ++ [vbytes src o.val n.val])) ∨
        r.1 = .Err build_index.IndexError.TooLarge ⦄ := by
  have hm := usize_max_ge hplat
  have hbs := hI.small
  have hcount := hI.count
  have hl := hI.len
  have es : src.length = src.val.length := rfl
  have eb : buf.length = buf.val.length := rfl
  have eo : off.length = off.val.length := rfl
  unfold actions.push_item
  have h1 : ¬ (o > alloc.vec.Vec.len src) := by
    simp only [gt_iff_lt, UScalar.lt_equiv, alloc.vec.Vec.len_val, not_lt]
    simp only [alloc.vec.Vec.length] at hin; omega
  rw [ite_eq_right h1]
  dsimp only
  obtain ⟨i2, hi2, hi2v⟩ := of_spec (Usize.sub_spec (x := alloc.vec.Vec.len src) (y := o)
    (by simp only [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length] at hin; omega))
  rw [hi2, bind_ok]
  have h2 : ¬ (n > i2) := by
    simp only [gt_iff_lt, UScalar.lt_equiv, not_lt, hi2v, alloc.vec.Vec.len_val]
    simp only [alloc.vec.Vec.length] at hin; omega
  rw [ite_eq_right h2]
  obtain ⟨buf1, hb1, hb1v⟩ := of_spec (DecodeInstr.push_bytes_spec buf src o n hin
    (by simp only [alloc.vec.Vec.length] at hbs ⊢; omega))
  rw [hb1, bind_ok]
  have hU32 : (core.num.U32.MAX : Std.U32).val = 2^32 - 1 := by simp [core.num.U32.MAX]; rfl
  simp only [lift, bind_ok]
  have hc : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32 - 1 := by
    rw [U32.cast_Usize_val_eq, hU32]
  have hlen1 : buf1.length = buf.length + n.val := by
    have : buf1.val.length = buf.val.length + n.val := by
      rw [hb1v]; simp only [List.length_append, List.length_take, List.length_drop]; omega
    exact this
  split
  · simp
  · rename_i hsm
    have hsm' : buf1.length ≤ 2^32 - 1 := by
      simp only [gt_iff_lt, UScalar.lt_equiv, alloc.vec.Vec.len_val, hc, not_lt] at hsm
      simpa [alloc.vec.Vec.length] using hsm
    have hcv : (UScalar.cast .U32 (alloc.vec.Vec.len buf1)).val = buf1.length := by
      simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, alloc.vec.Vec.len_val]
      have h' : buf1.val.length ≤ 2^32 - 1 := hsm'
      exact Nat.mod_eq_of_lt (by scalar_tac)
    obtain ⟨off1, ho1, ho1v⟩ := of_spec (alloc.vec.Vec.push_spec off
      (UScalar.cast .U32 (alloc.vec.Vec.len buf1)) (by
        simp only [alloc.vec.Vec.length] at hl hcount hbs ⊢; omega))
    rw [ho1, bind_ok, WP.spec_ok]
    refine Or.inl ⟨rfl, ?_⟩
    have := hI.push (xs := (src.val.drop o.val).take n.val) hb1v ho1v hcv hsm' (by
      simp only [List.length_take, List.length_drop]; simp only [alloc.vec.Vec.length] at hin; omega)
    simpa [vbytes] using this

theorem push_run_spec (hplat : System.Platform.numBits = 64) (off pst : alloc.vec.Vec Std.U32)
    (h1 : 1 ≤ off.length) (hp : pst.length < 2^62) :
    actions.push_run off pst ⦃ r =>
      (r.1 = .Ok () ∧ ∃ x : Std.U32, x.val = off.length - 1 ∧ r.2.val = pst.val ++ [x]) ∨
        r.1 = .Err build_index.IndexError.TooLarge ⦄ := by
  have hm := usize_max_ge hplat
  unfold actions.push_run
  dsimp only
  obtain ⟨i1, hi1, hi1v⟩ := of_spec (Usize.sub_spec (x := alloc.vec.Vec.len off) (y := 1#usize)
    (by simp only [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length] at h1; simpa using h1))
  rw [hi1, bind_ok]
  have hU32 : (core.num.U32.MAX : Std.U32).val = 2^32 - 1 := by simp [core.num.U32.MAX]; rfl
  simp only [lift, bind_ok]
  have hc : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32 - 1 := by
    rw [U32.cast_Usize_val_eq, hU32]
  split
  · simp
  · rename_i hsm
    have hsm' : i1.val ≤ 2^32 - 1 := by
      simp only [gt_iff_lt, UScalar.lt_equiv, hc, not_lt] at hsm; exact hsm
    have hcv : (UScalar.cast .U32 i1).val = off.length - 1 := by
      simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
      rw [Nat.mod_eq_of_lt (by omega), hi1v.1]; simp [alloc.vec.Vec.length]
    obtain ⟨pst1, hp1, hp1v⟩ := of_spec (alloc.vec.Vec.push_spec pst (UScalar.cast .U32 i1) (by
      simp only [alloc.vec.Vec.length] at hp ⊢; omega))
    rw [hp1, bind_ok, WP.spec_ok]
    exact Or.inl ⟨rfl, _, hcv, hp1v⟩


/-- A span of `bf` that `push_item` takes: in `bf`, of at least 8 and fewer than `2^34` bytes. -/
def SpanOK (bf : alloc.vec.Vec Std.U8) (s : schema.Span) : Prop :=
  s.o.val + s.n.val ≤ bf.length ∧ 8 ≤ s.n.val ∧ s.n.val < 2^34

theorem spans_loop_spec (hplat : System.Platform.numBits = 64) (bf : alloc.vec.Vec Std.U8)
    (ss : alloc.vec.Vec schema.Span) (hs : ∀ s ∈ ss.val, SpanOK bf s)
    (j : Std.Usize) (buf : alloc.vec.Vec Std.U8) (off : alloc.vec.Vec Std.U32)
    (L : List (List UInt8)) (hI : Items buf off L) (_hj : j.val ≤ ss.length) :
    actions.spans_loop bf ss buf off j ⦃ r =>
      (r.1 = .Ok () ∧ Items r.2.1 r.2.2 (L ++ (ss.val.drop j.val).map (sb bf))) ∨
        r.1 = .Err build_index.IndexError.TooLarge ⦄ := by
  have hm := usize_max_ge hplat
  rw [actions.spans_loop]
  split
  · rename_i hlt
    have hlt' : j.val < ss.val.length := by
      have := (UScalar.lt_equiv j (alloc.vec.Vec.len ss)).mp hlt
      simpa [alloc.vec.Vec.len_val] using this
    rw [idx_some (List.getElem?_eq_getElem hlt'), bind_ok]
    have hsj := hs _ (List.getElem_mem hlt')
    obtain ⟨⟨r, buf1, off1⟩, hp, hP⟩ := of_spec (push_item_spec hplat hI bf _ _ hsj.1 hsj.2.2 hsj.2.1)
    rw [hp, bind_ok]
    rcases hP with ⟨rfl, hI1⟩ | rfl
    · simp only at hI1
      qsimp
      obtain ⟨j1, hj1, hj1v⟩ := of_spec (Usize.add_spec (x := j) (y := 1#usize) (by
        have : ss.val.length ≤ Std.Usize.max := ss.property; scalar_tac))
      rw [hj1, bind_ok]
      have hj1' : j1.val = j.val + 1 := by rw [hj1v]; rfl
      apply WP.spec_mono (spans_loop_spec hplat bf ss hs j1 buf1 off1 _ hI1 (by
        simp only [alloc.vec.Vec.length]; omega))
      intro r hr
      rcases hr with ⟨h1, h2⟩ | h
      · refine Or.inl ⟨h1, ?_⟩
        rw [hj1', List.append_assoc] at h2
        rw [List.drop_eq_getElem_cons hlt', List.map_cons]
        simpa using h2
      · exact Or.inr h
    · qsimp; simp
  · rename_i hlt
    have : ss.val.length ≤ j.val := by
      have : ¬ j.val < (alloc.vec.Vec.len ss).val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
      simpa [alloc.vec.Vec.len_val] using this
    simp only [WP.spec_ok]
    refine Or.inl ⟨trivial, ?_⟩
    rw [List.drop_of_length_le this]; simpa using hI
termination_by ss.length - j.val
decreasing_by scalar_tac


/-! ### The index side: entity keys and ancestor runs -/

/-- The entries with data among `i, .., n - 1`, in order. -/
def dataFrom (ix : index.SortedIndex) (i n : Nat) : List Nat :=
  (List.range' i (n - i)).filter (fun j => hasData ix j)

theorem dataFrom_step (ix : index.SortedIndex) {i n : Nat} (h : i < n) :
    dataFrom ix i n = (if hasData ix i then [i] else []) ++ dataFrom ix (i + 1) n := by
  simp only [dataFrom]
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.filter_cons]
  split <;> simp_all

theorem dataFrom_end (ix : index.SortedIndex) {i n : Nat} (h : n ≤ i) : dataFrom ix i n = [] := by
  simp [dataFrom, show n - i = 0 by omega]

/-- The key bytes of the ancestors of entry `i`: the ids of `ancs[ast i..ast (i+1)]`. -/
def runKeys (ix : index.SortedIndex) (i : Nat) : List (List UInt8) :=
  (List.range' (ast ix i) (ast ix (i + 1) - ast ix i)).map (fun j => kb ix (anc ix j))

theorem hasData_eq {ix : index.SortedIndex} {i : Nat} (h : i < ix.has_data.val.length) :
    hasData ix i = ix.has_data.val[i] := by
  simp [hasData, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem lt_len_of_lt {α : Type} {i : Std.Usize} {v : alloc.vec.Vec α}
    (h : i < alloc.vec.Vec.len v) : i.val < v.val.length := by
  have := (UScalar.lt_equiv i (alloc.vec.Vec.len v)).mp h
  simpa [alloc.vec.Vec.len_val] using this

theorem ge_len_of_not_lt {α : Type} {i : Std.Usize} {v : alloc.vec.Vec α}
    (h : ¬ i < alloc.vec.Vec.len v) : v.val.length ≤ i.val := by
  have : ¬ i.val < (alloc.vec.Vec.len v).val := fun h' => h ((UScalar.lt_equiv _ _).mpr h')
  simpa [alloc.vec.Vec.len_val] using this

/-- An entry `id` of the index is a key that `push_item` takes. -/
theorem key_push_ok {ix : index.SortedIndex} (hok : IxOK ix) {id : Nat} (hid : id < N ix) :
    st ix id + klen ix id ≤ ix.keys.length ∧ klen ix id < 2^34 ∧ 8 ≤ klen ix id := by
  refine ⟨hok.key_in hid, ?_, hok.key8 id hid⟩
  have := toU32_lt (ix.starts.val.getD (id + 1) 0#u32)
  simp only [klen, st]; omega

theorem anc_keys_loop_spec (hplat : System.Platform.numBits = 64) (ix : index.SortedIndex)
    (hok : IxOK ix) (b : Std.Usize) (hb : b.val ≤ ix.ancs.length)
    (j : Std.Usize) (hids : ∀ j', j.val ≤ j' → j' < b.val → anc ix j' < N ix)
    (buf : alloc.vec.Vec Std.U8) (off : alloc.vec.Vec Std.U32)
    (L : List (List UInt8)) (hI : Items buf off L) (hj : j.val ≤ b.val) :
    actions.anc_keys_loop ix b buf off j ⦃ r =>
      (r.1 = .Ok () ∧ Items r.2.1 r.2.2
        (L ++ (List.range' j.val (b.val - j.val)).map (fun j => kb ix (anc ix j)))) ∨
        r.1 = .Err build_index.IndexError.TooLarge ⦄ := by
  have hm := usize_max_ge hplat
  rw [actions.anc_keys_loop]
  split
  · rename_i hlt
    have hlt' : j.val < b.val := (UScalar.lt_equiv j b).mp hlt
    have hjl : j.val < ix.ancs.val.length := by
      have : ix.ancs.length = ix.ancs.val.length := rfl; omega
    rw [idx_some (List.getElem?_eq_getElem hjl), bind_ok]
    simp only [lift, bind_ok]
    have hav : (UScalar.cast .Usize (ix.ancs.val[j.val]'hjl)).val = anc ix j.val := by
      rw [U32.cast_Usize_val_eq]; simp [anc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
    have hidN := hids j.val (le_refl _) hlt'
    have hnot : ¬ (UScalar.cast .Usize (ix.ancs.val[j.val]'hjl) >= alloc.vec.Vec.len ix.has_data) := by
      simp only [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val, not_le, hav]
      simpa [N] using hidN
    rw [ite_eq_right hnot]
    obtain ⟨⟨o, l⟩, hkey, ho, hl⟩ := of_spec (key_spec ix (UScalar.cast .Usize (ix.ancs.val[j.val]'hjl))
      (by rw [hav]; have := hok.small; omega))
    rw [hkey, bind_ok]
    simp only at ho hl
    rw [hav] at ho hl
    obtain ⟨hin, hn34, h8⟩ := key_push_ok hok hidN
    obtain ⟨⟨r, buf1, off1⟩, hp, hP⟩ := of_spec (push_item_spec hplat hI ix.keys o l
      (by rw [ho, hl]; exact hin) (by rw [hl]; exact hn34) (by rw [hl]; exact h8))
    qsimp
    rw [hp, bind_ok]
    rcases hP with ⟨rfl, hI1⟩ | rfl
    · simp only at hI1
      qsimp
      obtain ⟨j1, hj1, hj1v⟩ := of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      rw [hj1, bind_ok]
      have hj1' : j1.val = j.val + 1 := by rw [hj1v]; rfl
      apply WP.spec_mono (anc_keys_loop_spec hplat ix hok b hb j1 (fun j' h1 h2 => hids j' (by omega) h2) buf1 off1 _ hI1 (by omega))
      intro r hr
      rcases hr with ⟨h1, h2⟩ | h
      · refine Or.inl ⟨h1, ?_⟩
        rw [hj1'] at h2
        rw [show b.val - j.val = (b.val - (j.val + 1)) + 1 by omega, List.range'_succ, List.map_cons]
        rw [ho, hl] at h2
        simpa [kb, vbytes] using h2
      · exact Or.inr h
    · qsimp; simp
  · rename_i hlt
    have : b.val ≤ j.val := by
      have : ¬ j.val < b.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
      omega
    simp only [WP.spec_ok]
    refine Or.inl ⟨trivial, ?_⟩
    rw [show b.val - j.val = 0 by omega]; simpa using hI
termination_by b.val - j.val
decreasing_by scalar_tac

/-- The parent runs `R` follow the key items, `base` of them: `pst[m]` is the start of run `m`. -/
structure PstOK (pst : alloc.vec.Vec Std.U32) (base : Nat) (R : List (List (List UInt8))) : Prop where
  len : pst.length = R.length + 1
  val : ∀ m ≤ R.length, gv pst m = base + (R.take m).flatten.length

theorem PstOK.push {pst pst1 : alloc.vec.Vec Std.U32} {base : Nat} {R : List (List (List UInt8))}
    (h : PstOK pst base R) (r : List (List UInt8)) {x : Std.U32} (hx : x.val = base + (R ++ [r]).flatten.length)
    (hp : pst1.val = pst.val ++ [x]) : PstOK pst1 base (R ++ [r]) := by
  have hl := h.len
  refine ⟨?_, fun m hm => ?_⟩
  · simp [alloc.vec.Vec.length, hp] at hl ⊢; omega
  · rw [gv_push pst pst1 x hp m]
    simp only [List.length_append, List.length_singleton] at hm
    by_cases hm' : m ≤ R.length
    · rw [List.take_append_of_le_length hm', ite_eq_left (by omega)]; exact h.val m hm'
    · have : m = R.length + 1 := by omega
      subst this
      rw [ite_eq_right (by omega), ite_eq_left (by omega), hx, List.take_of_length_le (by simp)]

/-- The number of items is the base and the length of the runs. -/
theorem items_count_runs {buf off K} {R : List (List (List UInt8))} (h : Items buf off (K ++ R.flatten)) :
    off.length - 1 = K.length + R.flatten.length := by
  have := h.len; simp only [List.length_append] at this; omega

theorem entity_parents_loop_spec (hplat : System.Platform.numBits = 64) (ix : index.SortedIndex)
    (hok : IxOK ix) (n : Std.Usize) (hn : n.val = N ix) (K : List (List UInt8))
    (i : Std.Usize) (buf : alloc.vec.Vec Std.U8) (off : alloc.vec.Vec Std.U32)
    (pst : alloc.vec.Vec Std.U32) (R : List (List (List UInt8)))
    (hI : Items buf off (K ++ R.flatten)) (hP : PstOK pst K.length R)
    (hpl : R.length + (n.val - i.val) < 2^62) (hi : i.val ≤ n.val) :
    actions.entity_parents_loop ix.keys ix.starts ix.fps ix.has_data ix.attrs ix.tags ix.anc_start
      ix.ancs buf off pst n i ⦃ r =>
      (r.1 = .Ok () ∧
        Items r.2.1 r.2.2.1 (K ++ (R ++ (dataFrom ix i.val n.val).map (runKeys ix)).flatten) ∧
        PstOK r.2.2.2 K.length (R ++ (dataFrom ix i.val n.val).map (runKeys ix))) ∨
        r.1 = .Err build_index.IndexError.TooLarge ⦄ := by
  have hm := usize_max_ge hplat
  have hsm := hok.small
  rw [actions.entity_parents_loop]
  split
  · rename_i hlt
    have hlt' : i.val < n.val := (UScalar.lt_equiv i n).mp hlt
    have hiN : i.val < ix.has_data.val.length := by
      have : N ix = ix.has_data.val.length := rfl; omega
    rw [idx_some (List.getElem?_eq_getElem hiN), bind_ok]
    obtain ⟨i1, hi1, hi1v⟩ := of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi1' : i1.val = i.val + 1 := by rw [hi1v]; rfl
    have hds := dataFrom_step ix hlt'
    split
    · rename_i hd
      have hd' : hasData ix i.val = true := by rw [hasData_eq hiN]; exact hd
      rw [hi1, bind_ok]
      have hal : ix.anc_start.val.length = N ix + 1 := hok.ast_len
      have hNd : N ix = ix.has_data.val.length := rfl
      have eal : ix.anc_start.length = ix.anc_start.val.length := rfl
      have eac : ix.ancs.length = ix.ancs.val.length := rfl
      have hnot1 : ¬ (i1 >= alloc.vec.Vec.len ix.anc_start) := by
        simp only [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val, not_le, hi1']; omega
      rw [ite_eq_right hnot1]
      have hia : i.val < ix.anc_start.val.length := by omega
      have hia1 : i1.val < ix.anc_start.val.length := by omega
      rw [idx_some (List.getElem?_eq_getElem hia), bind_ok]
      simp only [lift, bind_ok]
      rw [idx_some (List.getElem?_eq_getElem hia1), bind_ok]
      have hav : (UScalar.cast .Usize (ix.anc_start.val[i.val]'hia)).val = ast ix i.val := by
        rw [U32.cast_Usize_val_eq]; simp [ast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia]
      have hbv : (UScalar.cast .Usize (ix.anc_start.val[i1.val]'hia1)).val = ast ix (i.val + 1) := by
        rw [U32.cast_Usize_val_eq]; have e : i.val + 1 = i1.val := hi1'.symm
        rw [e]; simp [ast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia1]
      have hmono := hok.ast_mono i.val (by omega)
      have hend : ast ix (i.val + 1) ≤ ix.ancs.length :=
        le_trans (hok.ast_le (by omega) (by omega)) hok.ast_end
      have hnot2 : ¬ (UScalar.cast .Usize (ix.anc_start.val[i.val]'hia) >
          UScalar.cast .Usize (ix.anc_start.val[i1.val]'hia1)) := by
        simp only [gt_iff_lt, UScalar.lt_equiv, not_lt, hav, hbv]; exact hmono
      rw [ite_eq_right hnot2]
      have hnot3 : ¬ (UScalar.cast .Usize (ix.anc_start.val[i1.val]'hia1) > alloc.vec.Vec.len ix.ancs) := by
        simp only [gt_iff_lt, UScalar.lt_equiv, not_lt, hbv, alloc.vec.Vec.len_val]
        exact hend
      rw [ite_eq_right hnot3]
      obtain ⟨⟨r, buf1, off1⟩, hp, hPr⟩ := of_spec (anc_keys_loop_spec hplat ix hok
        (UScalar.cast .Usize (ix.anc_start.val[i1.val]'hia1)) (by rw [hbv]; exact hend)
        (UScalar.cast .Usize (ix.anc_start.val[i.val]'hia))
        (fun j hj1 hj2 => by
          rw [hav] at hj1; rw [hbv] at hj2
          exact (hok.ancs_ok i.val (by omega) j hj1 hj2).1)
        buf off _ hI (by rw [hav, hbv]; exact hmono))
      have hp' : actions.anc_keys (⟨ix.keys, ix.starts, ix.fps, ix.has_data, ix.attrs, ix.tags,
          ix.anc_start, ix.ancs⟩ : index.SortedIndex) (UScalar.cast .Usize (ix.anc_start.val[i.val]'hia))
          (UScalar.cast .Usize (ix.anc_start.val[i1.val]'hia1)) buf off = Result.ok (r, buf1, off1) := hp
      rw [hp', bind_ok]
      rcases hPr with ⟨rfl, hI1⟩ | rfl
      · simp only at hI1
        rw [hav, hbv] at hI1
        have hI1' : Items buf1 off1 (K ++ (R ++ [runKeys ix i.val]).flatten) := by
          simpa [runKeys, List.append_assoc] using hI1
        qsimp
        have hpl1 : pst.length < 2^62 := by have := hP.len; omega
        obtain ⟨⟨r1, pst1⟩, hpr, hPR⟩ := of_spec (push_run_spec hplat off1 pst
          (by have := hI1'.len; omega) hpl1)
        rw [hpr, bind_ok]
        rcases hPR with ⟨rfl, x, hx, hpst⟩ | rfl
        · qsimp
          have hP1 : PstOK pst1 K.length (R ++ [runKeys ix i.val]) := by
            refine hP.push _ ?_ hpst
            rw [hx, items_count_runs hI1']
          apply WP.spec_mono (entity_parents_loop_spec hplat ix hok n hn K i1 buf1 off1 pst1 _ hI1' hP1
            (by simp only [List.length_append, List.length_singleton]; omega) (by omega))
          intro r hr
          rw [hi1'] at hr
          rw [hds, ite_eq_left hd']
          rcases hr with ⟨h1, h2, h3⟩ | h
          · exact Or.inl ⟨h1, by simpa [List.append_assoc] using h2, by simpa [List.append_assoc] using h3⟩
          · exact Or.inr h
        · qsimp; simp
      · qsimp; simp
    · rename_i hd
      have hd' : hasData ix i.val = false := by rw [hasData_eq hiN]; simpa using hd
      rw [hi1, bind_ok]
      apply WP.spec_mono (entity_parents_loop_spec hplat ix hok n hn K i1 buf off pst R hI hP
        (by omega) (by omega))
      intro r hr
      rw [hi1'] at hr
      rw [hds, ite_eq_right (by simp [hd'])]
      simpa using hr
  · rename_i hlt
    have : n.val ≤ i.val := by
      have : ¬ i.val < n.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
      omega
    simp only [WP.spec_ok]
    refine Or.inl ⟨trivial, ?_⟩
    rw [dataFrom_end ix this]; simpa using ⟨hI, hP⟩
termination_by n.val - i.val
decreasing_by all_goals scalar_tac


theorem entity_keys_loop_spec (hplat : System.Platform.numBits = 64) (ix : index.SortedIndex)
    (hok : IxOK ix) (n : Std.Usize) (hn : n.val = N ix)
    (i : Std.Usize) (buf : alloc.vec.Vec Std.U8) (off : alloc.vec.Vec Std.U32)
    (attrs tags : alloc.vec.Vec Std.U32) (L : List (List UInt8)) (A T : List Std.U32)
    (hI : Items buf off L) (hA : attrs.val = A) (hT : tags.val = T)
    (hAl : A.length + (n.val - i.val) < 2^62) (hTl : T.length + (n.val - i.val) < 2^62)
    (hi : i.val ≤ n.val) :
    actions.entity_keys_loop ix.keys ix.starts ix.fps ix.has_data ix.attrs ix.tags ix.anc_start
      ix.ancs buf off attrs tags n i ⦃ r =>
      (r.1 = .Ok () ∧ Items r.2.1 r.2.2.1 (L ++ (dataFrom ix i.val n.val).map (kb ix)) ∧
        r.2.2.2.1.val = A ++ (dataFrom ix i.val n.val).map (fun j => ix.attrs.val.getD j 0#u32) ∧
        r.2.2.2.2.val = T ++ (dataFrom ix i.val n.val).map (fun j => ix.tags.val.getD j 0#u32)) ∨
        r.1 = .Err build_index.IndexError.TooLarge ⦄ := by
  have hm := usize_max_ge hplat
  have hsm := hok.small
  rw [actions.entity_keys_loop]
  split
  · rename_i hlt
    have hlt' : i.val < n.val := (UScalar.lt_equiv i n).mp hlt
    have hNd : N ix = ix.has_data.val.length := rfl
    have hiN : i.val < ix.has_data.val.length := by omega
    rw [idx_some (List.getElem?_eq_getElem hiN), bind_ok]
    have hds := dataFrom_step ix hlt'
    have hatl : ix.attrs.val.length = N ix := hok.attrs_len
    have htgl : ix.tags.val.length = N ix := hok.tags_len
    have e1 : ix.attrs.length = ix.attrs.val.length := rfl
    have e2 : ix.tags.length = ix.tags.val.length := rfl
    have e3 : attrs.length = A.length := by simp [alloc.vec.Vec.length, hA]
    have e4 : tags.length = T.length := by simp [alloc.vec.Vec.length, hT]
    have e5 : attrs.length = attrs.val.length := rfl
    have e6 : tags.length = tags.val.length := rfl
    split
    · rename_i hd
      have hd' : hasData ix i.val = true := by rw [hasData_eq hiN]; exact hd
      have hn1 : ¬ (i >= alloc.vec.Vec.len ix.attrs) := by
        simp only [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val, not_le]; omega
      rw [ite_eq_right hn1]
      have hn2 : ¬ (i >= alloc.vec.Vec.len ix.tags) := by
        simp only [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val, not_le]; omega
      rw [ite_eq_right hn2]
      obtain ⟨⟨o, l⟩, hkey, ho, hl⟩ := of_spec (key_spec ix i (by omega))
      have hkey' : index.SortedIndex.key (⟨ix.keys, ix.starts, ix.fps, ix.has_data, ix.attrs, ix.tags,
          ix.anc_start, ix.ancs⟩ : index.SortedIndex) i = Result.ok (o, l) := hkey
      rw [hkey', bind_ok]
      simp only at ho hl
      obtain ⟨hin, hn34, h8⟩ := key_push_ok hok (show i.val < N ix by omega)
      obtain ⟨⟨r, buf1, off1⟩, hp, hP⟩ := of_spec (push_item_spec hplat hI ix.keys o l
        (by rw [ho, hl]; exact hin) (by rw [hl]; exact hn34) (by rw [hl]; exact h8))
      qsimp
      rw [hp, bind_ok]
      rcases hP with ⟨rfl, hI1⟩ | rfl
      · simp only at hI1
        qsimp
        have hia : i.val < ix.attrs.val.length := by omega
        have hit : i.val < ix.tags.val.length := by omega
        rw [idx_some (List.getElem?_eq_getElem hia), bind_ok]
        obtain ⟨attrs1, ha1, ha1v⟩ := of_spec (alloc.vec.Vec.push_spec attrs (ix.attrs.val[i.val]'hia)
          (by have : attrs.length = A.length := by simp [alloc.vec.Vec.length, hA]
              omega))
        rw [ha1, bind_ok]
        rw [idx_some (List.getElem?_eq_getElem hit), bind_ok]
        obtain ⟨tags1, ht1, ht1v⟩ := of_spec (alloc.vec.Vec.push_spec tags (ix.tags.val[i.val]'hit)
          (by have : tags.length = T.length := by simp [alloc.vec.Vec.length, hT]
              omega))
        rw [ht1, bind_ok]
        obtain ⟨i5, hi5, hi5v⟩ := of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        rw [hi5, bind_ok]
        have hi5' : i5.val = i.val + 1 := by rw [hi5v]; rfl
        apply WP.spec_mono (entity_keys_loop_spec hplat ix hok n hn i5 buf1 off1 attrs1 tags1 _ _ _
          hI1 ha1v ht1v (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega) (by omega))
        intro r hr
        rw [hi5'] at hr
        rw [hds, ite_eq_left hd']
        rcases hr with ⟨h1, h2, h3, h4⟩ | h
        · refine Or.inl ⟨h1, ?_, ?_, ?_⟩
          · rw [ho, hl] at h2; simpa [kb, vbytes, List.append_assoc] using h2
          · rw [h3, hA]; simp [List.getElem?_eq_getElem hia]
          · rw [h4, hT]; simp [List.getElem?_eq_getElem hit]
        · exact Or.inr h
      · qsimp; simp
    · rename_i hd
      have hd' : hasData ix i.val = false := by rw [hasData_eq hiN]; simpa using hd
      obtain ⟨i1, hi1, hi1v⟩ := of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      rw [hi1, bind_ok]
      have hi1' : i1.val = i.val + 1 := by rw [hi1v]; rfl
      apply WP.spec_mono (entity_keys_loop_spec hplat ix hok n hn i1 buf off attrs tags L A T
        hI hA hT (by omega) (by omega) (by omega))
      intro r hr
      rw [hi1'] at hr
      rw [hds, ite_eq_right (by simp [hd'])]
      simpa using hr
  · rename_i hlt
    have : n.val ≤ i.val := by
      have : ¬ i.val < n.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
      omega
    simp only [WP.spec_ok]
    refine Or.inl ⟨trivial, ?_⟩
    rw [dataFrom_end ix this]; simpa using ⟨hI, hA, hT⟩
termination_by n.val - i.val
decreasing_by all_goals scalar_tac

/-! ### The schema side: action keys and their ancestors -/

/-- The actions at the positions `found`. -/
def actsOf (ks : schema.KSchema) (found : List Std.Usize) : List schema.SAction :=
  found.filterMap (fun x => ks.acts.val[x.val]?)

/-- The positions `found` are actions whose key and ancestor spans are spans `push_item` takes. -/
def FoundOK (ks : schema.KSchema) (found : alloc.vec.Vec Std.Usize) : Prop :=
  ∀ x ∈ found.val, ∃ s, ks.acts.val[x.val]? = some s ∧ SpanOK ks.bytes s.key ∧
    ∀ sp ∈ s.ancestors.val, SpanOK ks.bytes sp

theorem actsOf_drop {ks : schema.KSchema} {found : alloc.vec.Vec Std.Usize} {j : Nat}
    (hj : j < found.val.length) {s : schema.SAction}
    (hs : ks.acts.val[(found.val[j]'hj).val]? = some s) :
    actsOf ks (found.val.drop j) = s :: actsOf ks (found.val.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hj]
  simp only [actsOf, List.filterMap_cons, hs]

theorem action_keys_loop_spec (hplat : System.Platform.numBits = 64) (ks : schema.KSchema)
    (found : alloc.vec.Vec Std.Usize) (hf : FoundOK ks found) (empty : Std.U32)
    (j : Std.Usize) (buf : alloc.vec.Vec Std.U8) (off : alloc.vec.Vec Std.U32)
    (attrs tags : alloc.vec.Vec Std.U32) (L : List (List UInt8)) (A T : List Std.U32)
    (hI : Items buf off L) (hA : attrs.val = A) (hT : tags.val = T)
    (hAl : A.length + (found.length - j.val) < 2^62) (hTl : T.length + (found.length - j.val) < 2^62)
    (hj : j.val ≤ found.length) :
    actions.action_keys_loop ks found empty buf off attrs tags j ⦃ r =>
      (r.1 = .Ok () ∧
        Items r.2.1 r.2.2.1 (L ++ (actsOf ks (found.val.drop j.val)).map (fun s => sb ks.bytes s.key)) ∧
        r.2.2.2.1.val = A ++ List.replicate (found.length - j.val) empty ∧
        r.2.2.2.2.val = T ++ List.replicate (found.length - j.val) empty) ∨
        r.1 = .Err build_index.IndexError.TooLarge ⦄ := by
  have hm := usize_max_ge hplat
  rw [actions.action_keys_loop]
  split
  · rename_i hlt
    have hlt' := lt_len_of_lt hlt
    rw [idx_some (List.getElem?_eq_getElem hlt'), bind_ok]
    obtain ⟨s, hs, hsk, -⟩ := hf _ (List.getElem_mem hlt')
    rw [idx_some hs, bind_ok]
    obtain ⟨⟨r, buf1, off1⟩, hp, hP⟩ := of_spec (push_item_spec hplat hI ks.bytes s.key.o s.key.n
      hsk.1 hsk.2.2 hsk.2.1)
    rw [hp, bind_ok]
    rcases hP with ⟨rfl, hI1⟩ | rfl
    · simp only at hI1
      qsimp
      have hfl : found.length = found.val.length := rfl
      have e5 : attrs.length = attrs.val.length := rfl
      have e6 : tags.length = tags.val.length := rfl
      have e7 : attrs.val.length = A.length := by rw [hA]
      have e8 : tags.val.length = T.length := by rw [hT]
      obtain ⟨attrs1, ha1, ha1v⟩ := of_spec (alloc.vec.Vec.push_spec attrs empty
        (by have : attrs.length = A.length := by simp [alloc.vec.Vec.length, hA]
            omega))
      rw [ha1, bind_ok]
      obtain ⟨tags1, ht1, ht1v⟩ := of_spec (alloc.vec.Vec.push_spec tags empty
        (by have : tags.length = T.length := by simp [alloc.vec.Vec.length, hT]
            omega))
      rw [ht1, bind_ok]
      obtain ⟨j1, hj1, hj1v⟩ := of_spec (Usize.add_spec (x := j) (y := 1#usize) (by
        have : found.val.length ≤ Std.Usize.max := found.property; scalar_tac))
      rw [hj1, bind_ok]
      have hj1' : j1.val = j.val + 1 := by rw [hj1v]; rfl
      apply WP.spec_mono (action_keys_loop_spec hplat ks found hf empty j1 buf1 off1 attrs1 tags1 _ _ _
        hI1 ha1v ht1v (by simp only [List.length_append, List.length_singleton]; omega)
        (by simp only [List.length_append, List.length_singleton]; omega) (by omega))
      intro r hr
      rw [hj1'] at hr
      rw [actsOf_drop hlt' hs]
      have hrep : found.length - j.val = (found.length - (j.val + 1)) + 1 := by omega
      rcases hr with ⟨h1, h2, h3, h4⟩ | h
      · refine Or.inl ⟨h1, ?_, ?_, ?_⟩
        · simpa [List.append_assoc] using h2
        · rw [h3, hrep, List.replicate_succ]; simp [hA]
        · rw [h4, hrep, List.replicate_succ]; simp [hT]
      · exact Or.inr h
    · qsimp; simp
  · rename_i hlt
    have := ge_len_of_not_lt hlt
    have hfl : found.length = found.val.length := rfl
    simp only [WP.spec_ok]
    refine Or.inl ⟨trivial, ?_⟩
    rw [List.drop_of_length_le this, show found.length - j.val = 0 by omega]
    simpa [actsOf] using ⟨hI, hA, hT⟩
termination_by found.length - j.val
decreasing_by scalar_tac

theorem action_parents_loop_spec (hplat : System.Platform.numBits = 64) (ks : schema.KSchema)
    (found : alloc.vec.Vec Std.Usize) (hf : FoundOK ks found) (K : List (List UInt8))
    (j : Std.Usize) (buf : alloc.vec.Vec Std.U8) (off : alloc.vec.Vec Std.U32)
    (pst : alloc.vec.Vec Std.U32) (R : List (List (List UInt8)))
    (hI : Items buf off (K ++ R.flatten)) (hP : PstOK pst K.length R)
    (hpl : R.length + (found.length - j.val) < 2^62) (_hj : j.val ≤ found.length) :
    actions.action_parents_loop ks found buf off pst j ⦃ r =>
      (r.1 = .Ok () ∧
        Items r.2.1 r.2.2.1 (K ++ (R ++ (actsOf ks (found.val.drop j.val)).map
          (fun s => s.ancestors.val.map (sb ks.bytes))).flatten) ∧
        PstOK r.2.2.2 K.length (R ++ (actsOf ks (found.val.drop j.val)).map
          (fun s => s.ancestors.val.map (sb ks.bytes)))) ∨
        r.1 = .Err build_index.IndexError.TooLarge ⦄ := by
  have hm := usize_max_ge hplat
  have hfl : found.length = found.val.length := rfl
  rw [actions.action_parents_loop]
  split
  · rename_i hlt
    have hlt' := lt_len_of_lt hlt
    rw [idx_some (List.getElem?_eq_getElem hlt'), bind_ok]
    obtain ⟨s, hs, -, hsa⟩ := hf _ (List.getElem_mem hlt')
    rw [idx_some hs, bind_ok]
    obtain ⟨⟨r, buf1, off1⟩, hp, hPs⟩ := of_spec (spans_loop_spec hplat ks.bytes s.ancestors hsa
      0#usize buf off _ hI (by simp))
    have hp' : actions.spans ks.bytes s.ancestors buf off = Result.ok (r, buf1, off1) := hp
    rw [hp', bind_ok]
    rcases hPs with ⟨rfl, hI1⟩ | rfl
    · simp only at hI1
      have hI1' : Items buf1 off1 (K ++ (R ++ [s.ancestors.val.map (sb ks.bytes)]).flatten) := by
        simpa [List.append_assoc] using hI1
      qsimp
      have hpl1 : pst.length < 2^62 := by have := hP.len; omega
      obtain ⟨⟨r1, pst1⟩, hpr, hPR⟩ := of_spec (push_run_spec hplat off1 pst
        (by have := hI1'.len; omega) hpl1)
      rw [hpr, bind_ok]
      rcases hPR with ⟨rfl, x, hx, hpst⟩ | rfl
      · qsimp
        have hP1 : PstOK pst1 K.length (R ++ [s.ancestors.val.map (sb ks.bytes)]) := by
          refine hP.push _ ?_ hpst
          rw [hx, items_count_runs hI1']
        have hfl : found.length = found.val.length := rfl
        obtain ⟨j1, hj1, hj1v⟩ := of_spec (Usize.add_spec (x := j) (y := 1#usize) (by
          have : found.val.length ≤ Std.Usize.max := found.property; scalar_tac))
        rw [hj1, bind_ok]
        have hj1' : j1.val = j.val + 1 := by rw [hj1v]; rfl
        have hdec : found.length - j1.val < found.length - j.val := by omega
        apply WP.spec_mono (action_parents_loop_spec hplat ks found hf K j1 buf1 off1 pst1 _ hI1' hP1
          (by simp only [List.length_append, List.length_singleton]; omega) (by omega))
        intro r hr
        rw [hj1'] at hr
        rw [actsOf_drop hlt' hs]
        rcases hr with ⟨h1, h2, h3⟩ | h
        · exact Or.inl ⟨h1, by simpa [List.append_assoc] using h2, by simpa [List.append_assoc] using h3⟩
        · exact Or.inr h
      · qsimp; simp
    · qsimp; simp
  · rename_i hlt
    have := ge_len_of_not_lt hlt
    simp only [WP.spec_ok]
    refine Or.inl ⟨trivial, ?_⟩
    rw [List.drop_of_length_le this]
    simpa [actsOf] using ⟨hI, hP⟩
termination_by found.length - j.val
decreasing_by assumption


/-! ### The positions of the actions to add -/

/-- The positions `found`, after the entries below `i`: distinct positions of actions of `cs`, each
    the key of an entry without data below `i`, and every action whose key is that of an entry
    without data below `i` is at one of them. -/
structure FoundInv (cs : CompiledSchema) (ix : index.SortedIndex) (i : Nat)
    (found : List Std.Usize) : Prop where
  len : found.length ≤ i
  nd : found.Nodup
  src : ∀ x ∈ found, x.val < cs.acts.length ∧ ∃ i' < i, i' < N ix ∧ hasData ix i' = false ∧
    kb ix i' = ukb (cs.acts.getD x.val default).uid
  cmp : ∀ i' < i, i' < N ix → hasData ix i' = false → ∀ p < cs.acts.length,
    ukb (cs.acts.getD p default).uid = kb ix i' → ∃ x ∈ found, x.val = p

theorem FoundInv.skip {cs : CompiledSchema} {ix : index.SortedIndex} {i : Nat}
    {found : List Std.Usize} (h : FoundInv cs ix i found) (hd : hasData ix i = true) :
    FoundInv cs ix (i + 1) found := by
  refine ⟨by have := h.len; omega, h.nd, fun x hx => ?_, fun i' hi' hN hd' p hp hk => ?_⟩
  · obtain ⟨h1, i', hi', h2⟩ := h.src x hx
    exact ⟨h1, i', by omega, h2⟩
  · rcases Nat.lt_or_ge i' i with hlt | hge
    · exact h.cmp i' hlt hN hd' p hp hk
    · have : i' = i := by omega
      subst this; rw [hd] at hd'; cases hd'

theorem getD_acts {cs : CompiledSchema} {p : Nat} (hp : p < cs.acts.length) :
    cs.acts.getD p default = cs.acts[p] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]

theorem parent_actions_loop_spec (hplat : System.Platform.numBits = 64) {cs : CompiledSchema}
    {ks : schema.KSchema} (hK : KSR ks cs) (hO : OrderR ks cs) (hdist : ActsDistinct cs)
    (ix : index.SortedIndex) (hok : IxOK ix) (n : Std.Usize) (hn : n.val = N ix)
    (i : Std.Usize) (found : alloc.vec.Vec Std.Usize) (hF : FoundInv cs ix i.val found.val)
    (hi : i.val ≤ n.val) :
    actions.parent_actions_loop ks ix.keys ix.starts ix.fps ix.has_data ix.attrs ix.tags
      ix.anc_start ix.ancs found n i ⦃ r => FoundInv cs ix n.val r.val ⦄ := by
  have hm := usize_max_ge hplat
  have hsm := hok.small
  have hlK := hK.2.2.length_eq
  rw [actions.parent_actions_loop]
  split
  · rename_i hlt
    have hlt' : i.val < n.val := (UScalar.lt_equiv i n).mp hlt
    have hNd : N ix = ix.has_data.val.length := rfl
    have hiN : i.val < ix.has_data.val.length := by omega
    rw [idx_some (List.getElem?_eq_getElem hiN), bind_ok]
    obtain ⟨i1, hi1, hi1v⟩ := of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi1' : i1.val = i.val + 1 := by rw [hi1v]; rfl
    split
    · rename_i hd
      have hd' : hasData ix i.val = true := by rw [hasData_eq hiN]; exact hd
      rw [bind_ok, hi1, bind_ok]
      have hdec : n.val - i1.val < n.val - i.val := by omega
      exact parent_actions_loop_spec hplat hK hO hdist ix hok n hn i1 found
        (by rw [hi1']; exact hF.skip hd') (by omega)
    · rename_i hd
      have hd' : hasData ix i.val = false := by rw [hasData_eq hiN]; simpa using hd
      obtain ⟨⟨o, l⟩, hkey, ho, hl⟩ := of_spec (key_spec ix i (by omega))
      have hkey' : index.SortedIndex.key (⟨ix.keys, ix.starts, ix.fps, ix.has_data, ix.attrs, ix.tags,
          ix.anc_start, ix.ancs⟩ : index.SortedIndex) i = Result.ok (o, l) := hkey
      rw [hkey', bind_ok]
      simp only at ho hl
      have hiNN : i.val < N ix := by omega
      obtain ⟨hin, -, -⟩ := key_push_ok hok hiNN
      have hin' : o.val + l.val ≤ ix.keys.length := by rw [ho, hl]; exact hin
      have hkb : vbytes ix.keys o.val l.val = kb ix i.val := by rw [ho, hl]; rfl
      obtain ⟨r, hr, -⟩ := of_spec (WithActions.find_action_sorted_total hK hin')
      simp only [uncurry_apply_pair]
      rw [hr, bind_ok]
      -- the actions whose key is that of entry `i`
      have hcmp : ∀ p < cs.acts.length, ukb (cs.acts.getD p default).uid = kb ix i.val →
          ∃ y, r = some y ∧ y.val = p := by
        intro p hp hk
        rw [getD_acts hp] at hk
        have H := find_action_sorted_true hK hO hdist hin' hp (by rw [hk, hkb])
        rw [hr, WP.spec_ok] at H
        exact H
      cases r with
      | none =>
        qsimp
        rw [hi1, bind_ok]
        have hdec : n.val - i1.val < n.val - i.val := by omega
        refine parent_actions_loop_spec hplat hK hO hdist ix hok n hn i1 found ?_ (by omega)
        rw [hi1']
        refine ⟨by have := hF.len; omega, hF.nd, fun x hx => ?_, fun i' hi' hN hd2 p hp hk => ?_⟩
        · obtain ⟨h1, i'', hi'', h2⟩ := hF.src x hx
          exact ⟨h1, i'', by omega, h2⟩
        · rcases Nat.lt_or_ge i' i.val with hlt2 | hge
          · exact hF.cmp i' hlt2 hN hd2 p hp hk
          · have : i' = i.val := by omega
            subst this
            obtain ⟨y, hy, -⟩ := hcmp p hp hk
            cases hy
      | some x =>
        obtain ⟨act, hact, hkey2⟩ := find_action_sorted_ok hr x rfl
        obtain ⟨-, -, hkv⟩ := key_is_ok hkey2
        have hxl : x.val < cs.acts.length := by
          have := (List.getElem?_eq_some_iff.mp hact).1
          have : ks.acts.length = ks.acts.val.length := rfl
          omega
        have hxa : ks.acts.val[x.val]'(by have : ks.acts.length = ks.acts.val.length := rfl; omega) = act :=
          (List.getElem?_eq_some_iff.mp hact).2
        have hR := (List.forall₂_iff_get.mp hK.2.2).2 x.val
          (by have : ks.acts.length = ks.acts.val.length := rfl; omega) hxl
        simp only [List.get_eq_getElem] at hR
        rw [hxa] at hR
        have hkx : kb ix i.val = ukb (cs.acts.getD x.val default).uid := by
          rw [getD_acts hxl, ← hkb, hkv, hR.2.1.2]
        have hfl : found.length = found.val.length := rfl
        obtain ⟨found1, hf1, hf1v⟩ := of_spec (alloc.vec.Vec.push_spec found x (by
          have := hF.len; omega))
        simp only
        rw [hf1, bind_ok, hi1, bind_ok]
        have hdec : n.val - i1.val < n.val - i.val := by omega
        refine parent_actions_loop_spec hplat hK hO hdist ix hok n hn i1 found1 ?_ (by omega)
        rw [hi1', hf1v]
        have hnew : x ∉ found.val := by
          intro hx
          obtain ⟨-, i', hi', hN, -, hk'⟩ := hF.src x hx
          have := kb_inj hok hN hiNN (hk'.trans hkx.symm)
          omega
        refine ⟨by simp; have := hF.len; omega, List.nodup_append.mpr ⟨hF.nd, by simp, by
          intro a ha b hb e; simp at hb; subst hb; subst e; exact hnew ha⟩,
          fun y hy => ?_, fun i' hi' hN hd2 p hp hk => ?_⟩
        · rcases List.mem_append.mp hy with hy | hy
          · obtain ⟨h1, i'', hi'', h2⟩ := hF.src y hy
            exact ⟨h1, i'', by omega, h2⟩
          · simp at hy; subst hy
            exact ⟨hxl, i.val, by omega, hiNN, hd', hkx⟩
        · rcases Nat.lt_or_ge i' i.val with hlt2 | hge
          · obtain ⟨y, hy, e⟩ := hF.cmp i' hlt2 hN hd2 p hp hk
            exact ⟨y, List.mem_append_left _ hy, e⟩
          · have : i' = i.val := by omega
            subst this
            have hpx : cs.acts[p].uid = cs.acts[x.val].uid := by
              rw [getD_acts hp] at hk; rw [getD_acts hxl] at hkx
              exact ukb_inj (by rw [← hkx]; exact kb_length_lt ix _) (hk.trans hkx)
            exact ⟨x, by simp, (hdist _ _ hp hxl hpx).symm⟩
  · rename_i hlt
    have : n.val ≤ i.val := by
      have : ¬ i.val < n.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
      omega
    simp only [WP.spec_ok]
    have e : i.val = n.val := by omega
    rw [← e]; exact hF
termination_by n.val - i.val
decreasing_by all_goals assumption


/-! ### The compositions -/

theorem parent_actions_spec (hplat : System.Platform.numBits = 64) {cs : CompiledSchema}
    {ks : schema.KSchema} (hK : KSR ks cs) (hO : OrderR ks cs) (hdist : ActsDistinct cs)
    (ix : index.SortedIndex) (hok : IxOK ix) :
    actions.parent_actions ks ix ⦃ r => FoundInv cs ix (N ix) r.val ⦄ := by
  unfold actions.parent_actions
  have hn : (alloc.vec.Vec.len ix.has_data).val = N ix := by simp [N]
  have := parent_actions_loop_spec hplat hK hO hdist ix hok (alloc.vec.Vec.len ix.has_data) hn
    0#usize (alloc.vec.Vec.new Std.Usize)
    ⟨by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new], fun x hx => by simp [alloc.vec.Vec.new] at hx,
      fun i' hi' => by simp at hi'⟩ (by simp)
  rw [hn] at this
  exact this

theorem dataFrom_length_le (ix : index.SortedIndex) (i n : Nat) : (dataFrom ix i n).length ≤ n - i := by
  simp only [dataFrom]
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem entity_keys_spec (hplat : System.Platform.numBits = 64) (ix : index.SortedIndex)
    (hok : IxOK ix) (buf : alloc.vec.Vec Std.U8) (off : alloc.vec.Vec Std.U32)
    (attrs tags : alloc.vec.Vec Std.U32) (L : List (List UInt8)) (A T : List Std.U32)
    (hI : Items buf off L) (hA : attrs.val = A) (hT : tags.val = T)
    (hAl : A.length + N ix < 2^62) (hTl : T.length + N ix < 2^62) :
    actions.entity_keys ix buf off attrs tags ⦃ r =>
      (r.1 = .Ok () ∧ Items r.2.1 r.2.2.1 (L ++ (dataFrom ix 0 (N ix)).map (kb ix)) ∧
        r.2.2.2.1.val = A ++ (dataFrom ix 0 (N ix)).map (fun j => ix.attrs.val.getD j 0#u32) ∧
        r.2.2.2.2.val = T ++ (dataFrom ix 0 (N ix)).map (fun j => ix.tags.val.getD j 0#u32)) ∨
        r.1 = .Err build_index.IndexError.TooLarge ⦄ := by
  unfold actions.entity_keys
  have hn : (alloc.vec.Vec.len ix.has_data).val = N ix := by simp [N]
  have := entity_keys_loop_spec hplat ix hok (alloc.vec.Vec.len ix.has_data) hn 0#usize buf off
    attrs tags L A T hI hA hT (by rw [hn]; simp; omega) (by rw [hn]; simp; omega) (by simp)
  rw [hn] at this
  exact this

theorem entity_parents_spec (hplat : System.Platform.numBits = 64) (ix : index.SortedIndex)
    (hok : IxOK ix) (K : List (List UInt8)) (buf : alloc.vec.Vec Std.U8) (off : alloc.vec.Vec Std.U32)
    (pst : alloc.vec.Vec Std.U32) (R : List (List (List UInt8)))
    (hI : Items buf off (K ++ R.flatten)) (hP : PstOK pst K.length R)
    (hpl : R.length + N ix < 2^62) :
    actions.entity_parents ix buf off pst ⦃ r =>
      (r.1 = .Ok () ∧
        Items r.2.1 r.2.2.1 (K ++ (R ++ (dataFrom ix 0 (N ix)).map (runKeys ix)).flatten) ∧
        PstOK r.2.2.2 K.length (R ++ (dataFrom ix 0 (N ix)).map (runKeys ix))) ∨
        r.1 = .Err build_index.IndexError.TooLarge ⦄ := by
  unfold actions.entity_parents
  have hn : (alloc.vec.Vec.len ix.has_data).val = N ix := by simp [N]
  have := entity_parents_loop_spec hplat ix hok (alloc.vec.Vec.len ix.has_data) hn K 0#usize buf off
    pst R hI hP (by rw [hn]; simp; omega) (by simp)
  rw [hn] at this
  exact this

/-- The `KEntities` that `parent_entities` builds: the keys of the entries with data in index
    order, then the keys of the actions at `found`; the ancestor runs of the entries with data,
    then the ancestor spans of the actions; the attributes and tags of the entries, then `empty`
    for each action. -/
structure PE (ix : index.SortedIndex) (ks : schema.KSchema) (found : List Std.Usize) (empty : Std.U32)
    (fe : build_index.KEntities) : Prop where
  items : Items fe.buf fe.off ((dataFrom ix 0 (N ix)).map (kb ix) ++
    (actsOf ks found).map (fun s => sb ks.bytes s.key) ++
    ((dataFrom ix 0 (N ix)).map (runKeys ix) ++
      (actsOf ks found).map (fun s => s.ancestors.val.map (sb ks.bytes))).flatten)
  pst : PstOK fe.pst ((dataFrom ix 0 (N ix)).length + (actsOf ks found).length)
    ((dataFrom ix 0 (N ix)).map (runKeys ix) ++
      (actsOf ks found).map (fun s => s.ancestors.val.map (sb ks.bytes)))
  attrs : fe.attrs.val = (dataFrom ix 0 (N ix)).map (fun j => ix.attrs.val.getD j 0#u32) ++
    List.replicate found.length empty
  tags : fe.tags.val = (dataFrom ix 0 (N ix)).map (fun j => ix.tags.val.getD j 0#u32) ++
    List.replicate found.length empty

theorem parent_entities_spec (hplat : System.Platform.numBits = 64) (ix : index.SortedIndex)
    (hok : IxOK ix) (ks : schema.KSchema) (found : alloc.vec.Vec Std.Usize) (hf : FoundOK ks found)
    (hfl : found.length ≤ N ix) (empty : Std.U32) :
    actions.parent_entities ks ix found empty ⦃ r =>
      (∃ fe, r = .Ok fe ∧ PE ix ks found.val empty fe) ∨ r = .Err build_index.IndexError.TooLarge ⦄ := by
  have hm := usize_max_ge hplat
  have hsm := hok.small
  have hfl' : found.length = found.val.length := rfl
  have hDl := dataFrom_length_le ix 0 (N ix)
  unfold actions.parent_entities
  obtain ⟨off, ho, hov⟩ := of_spec (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.U32) 0#u32
    (by simp [alloc.vec.Vec.new]; omega))
  rw [ho, bind_ok]
  have hI0 : Items (alloc.vec.Vec.new Std.U8) off [] := items_empty off (by simpa [alloc.vec.Vec.new] using hov)
  obtain ⟨⟨r, buf, off1, attrs, tags⟩, hp, hP⟩ := of_spec (entity_keys_spec hplat ix hok _ off
    (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new Std.U32) [] [] [] hI0 rfl rfl (by simp; omega)
    (by simp; omega))
  rw [hp, bind_ok]
  rcases hP with ⟨rfl, hI1, hA1, hT1⟩ | rfl
  swap
  · qsimp; simp
  simp only at hI1 hA1 hT1
  qsimp
  obtain ⟨⟨r1, buf1, off2, attrs1, tags1⟩, hp1, hP1⟩ := of_spec (action_keys_loop_spec hplat ks found hf
    empty 0#usize buf off1 attrs tags _ _ _ hI1 hA1 hT1 (by simp; omega) (by simp; omega) (by simp))
  have hp1' : actions.action_keys ks found empty buf off1 attrs tags =
      Result.ok (r1, buf1, off2, attrs1, tags1) := hp1
  rw [hp1', bind_ok]
  rcases hP1 with ⟨rfl, hI2, hA2, hT2⟩ | rfl
  swap
  · qsimp; simp
  have h0 : (0#usize : Std.Usize).val = 0 := rfl
  simp only [h0, List.drop_zero, Nat.sub_zero, List.nil_append] at hI2 hA2 hT2
  qsimp
  have eo2 : off2.length = off2.val.length := rfl
  obtain ⟨⟨r2, pst⟩, hp2, hP2⟩ := of_spec (push_run_spec hplat off2 (alloc.vec.Vec.new Std.U32)
    (by have := hI2.len; omega) (by simp [alloc.vec.Vec.new, alloc.vec.Vec.length]))
  rw [hp2, bind_ok]
  rcases hP2 with ⟨rfl, x, hx, hpst⟩ | rfl
  swap
  · qsimp; simp
  qsimp
  -- the keys, as the base of the runs
  set KE := (dataFrom ix 0 (N ix)).map (kb ix)
  set KA := (actsOf ks found.val).map (fun s => sb ks.bytes s.key)
  have hI2' : Items buf1 off2 ((KE ++ KA) ++ ([] : List (List (List UInt8))).flatten) := by
    simpa using hI2
  have hKAl : KA.length = (actsOf ks found.val).length := by simp [KA]
  have hP0 : PstOK pst (KE ++ KA).length [] := by
    refine ⟨by simp [alloc.vec.Vec.length, hpst, alloc.vec.Vec.new], fun m hm => ?_⟩
    simp at hm; subst hm
    have := hI2.len
    simp [gv, hpst, alloc.vec.Vec.new, hx]
    simp only [List.length_append] at this ⊢; omega
  have hactl : (actsOf ks found.val).length ≤ found.val.length := List.length_filterMap_le _ _
  obtain ⟨⟨r3, buf2, off3, pst1⟩, hp3, hP3⟩ := of_spec (entity_parents_spec hplat ix hok (KE ++ KA)
    buf1 off2 pst [] hI2' hP0 (by simp; omega))
  rw [hp3, bind_ok]
  rcases hP3 with ⟨rfl, hI3, hPs3⟩ | rfl
  swap
  · qsimp; simp
  simp only [List.nil_append] at hI3 hPs3
  qsimp
  obtain ⟨⟨r4, buf3, off4, pst2⟩, hp4, hP4⟩ := of_spec (action_parents_loop_spec hplat ks found hf
    (KE ++ KA) 0#usize buf2 off3 pst1 _ hI3 hPs3 (by simp; omega) (by simp))
  have hp4' : actions.action_parents ks found buf2 off3 pst1 = Result.ok (r4, buf3, off4, pst2) := hp4
  rw [hp4', bind_ok]
  rcases hP4 with ⟨rfl, hI4, hPs4⟩ | rfl
  swap
  · qsimp; simp
  simp only [h0, List.drop_zero] at hI4 hPs4
  qsimp
  simp only [WP.spec_ok]
  refine Or.inl ⟨_, rfl, ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa [List.append_assoc] using hI4
  · simpa [KE, KA, List.length_append] using hPs4
  · simpa using hA2
  · simpa using hT2


/-! ### The actions to add, on the Cedar side -/

/-- The actions of `cs` that `es` lacks and that are ancestors of some entity of `es`. -/
def parentActions (cs : CompiledSchema) (es : Entities) : List ActionEntry :=
  cs.acts.filter fun a => !es.contains a.uid && es.toList.any (fun p => p.2.ancestors.contains a.uid)

/-- `es` with the action entity (`actionData`) of each action of `P` it lacks, inserted as
    `insertActions` inserts them. -/
def withActs (P : List ActionEntry) (es : Entities) : Entities :=
  P.foldl Cedarc.Schema.Thm.insStep es

/-- `es` with the actions it names as ancestors and lacks. -/
def withParentActions (cs : CompiledSchema) (es : Entities) : Entities :=
  withActs (parentActions cs es) es

theorem withActs_find? (P : List ActionEntry) (es : Entities) (u : EntityUID) :
    (withActs P es).find? u = (es.find? u).or ((P.find? (·.uid == u)).map actionData) :=
  Cedarc.Schema.Thm.foldl_insStep_find? P u es

theorem withActs_wf (P : List ActionEntry) {es : Entities} (h : Map.WellFormed es) :
    Map.WellFormed (withActs P es) :=
  Cedarc.Schema.Thm.foldl_insStep_wf P h

/-- `P` is a set of actions of `cs` that `es` lacks, with every action of `parentActions cs es`. -/
structure ParentSet (cs : CompiledSchema) (es : Entities) (P : List ActionEntry) : Prop where
  sub : ∀ a ∈ P, a ∈ cs.acts ∧ es.contains a.uid = false
  sup : ∀ a ∈ parentActions cs es, ∃ b ∈ P, b.uid = a.uid

/-- `es1` is the transitive closure of `es` with some set of actions it lacks, among them the
    actions it names as ancestors (`ParentSet`). -/
def ParentClosure (cs : CompiledSchema) (es es1 : Entities) : Prop :=
  ∃ P, ParentSet cs es P ∧ IndexReach.ClosureOf (withActs P es) es1

theorem parentSet_parentActions (cs : CompiledSchema) (es : Entities) :
    ParentSet cs es (parentActions cs es) := by
  refine ⟨fun a ha => ?_, fun a ha => ⟨a, ha, rfl⟩⟩
  simp only [parentActions, List.mem_filter, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true] at ha
  exact ⟨ha.1, ha.2.1⟩

theorem parentClosure_of_withParentActions {cs : CompiledSchema} {es es1 : Entities}
    (h : IndexReach.ClosureOf (withParentActions cs es) es1) : ParentClosure cs es es1 :=
  ⟨_, parentSet_parentActions cs es, h⟩

/-! ### Runs of items -/

theorem flatten_split' {α : Type} (L : List (List α)) {t : Nat} (ht : t < L.length) :
    L.flatten = (L.take t).flatten ++ L[t] ++ (L.drop (t + 1)).flatten := by
  have e := List.take_append_drop t L
  calc L.flatten = (L.take t ++ L.drop t).flatten := by rw [e]
    _ = _ := by rw [List.flatten_append, List.drop_eq_getElem_cons ht, List.flatten_cons,
      List.append_assoc]

theorem take_succ_flatten_length' {α : Type} (L : List (List α)) {t : Nat} (ht : t < L.length) :
    (L.take (t + 1)).flatten.length = (L.take t).flatten.length + (L[t]).length := by
  simp only [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]

theorem flatten_getElem_mid {α : Type} (L : List (List α)) {k : Nat} (hk : k < L.length) {t : Nat}
    (ht : t < (L[k]).length) :
    ∃ h, L.flatten[(L.take k).flatten.length + t]'h = (L[k])[t] := by
  have e := flatten_split' L hk
  have hl : (L.take k).flatten.length + t < L.flatten.length := by
    rw [e]; simp only [List.length_append]; omega
  refine ⟨hl, ?_⟩
  simp only [e, List.append_assoc]
  rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp; omega)]
  simp

theorem flatten_getElem_of_mid {α : Type} (L : List (List α)) {k : Nat} (hk : k < L.length) {s : Nat}
    (h1 : (L.take k).flatten.length ≤ s) (h2 : s < (L.take (k + 1)).flatten.length) :
    ∃ h, L.flatten[s]'h ∈ L[k] := by
  rw [take_succ_flatten_length' L hk] at h2
  obtain ⟨h, e⟩ := flatten_getElem_mid L hk (t := s - (L.take k).flatten.length) (by omega)
  have : (L.take k).flatten.length + (s - (L.take k).flatten.length) = s := by omega
  refine ⟨by rw [← this]; exact h, ?_⟩
  simp only [this] at e
  rw [e]; exact List.getElem_mem _

/-- The items of run `k` are the items between `pst[k]` and `pst[k+1]`. -/
theorem runs_mem {buf : alloc.vec.Vec Std.U8} {off pst : alloc.vec.Vec Std.U32}
    {Keys : List (List UInt8)} {Runs : List (List (List UInt8))}
    (hI : Items buf off (Keys ++ Runs.flatten)) (hP : PstOK pst Keys.length Runs) {k : Nat}
    (hk : k < Runs.length) :
    (∀ t, gv pst k ≤ t → t < gv pst (k + 1) → ib buf off t ∈ Runs[k]) ∧
    (∀ y ∈ Runs[k], ∃ t, gv pst k ≤ t ∧ t < gv pst (k + 1) ∧ ib buf off t = y) := by
  have hv1 := hP.val k (by omega)
  have hv2 := hP.val (k + 1) (by omega)
  have hfl : (Runs.take (k + 1)).flatten.length ≤ Runs.flatten.length := by
    have e := List.take_append_drop (k + 1) Runs
    have : Runs.flatten.length = (Runs.take (k + 1)).flatten.length +
        (Runs.drop (k + 1)).flatten.length := by
      conv_lhs => rw [← e]
      simp
    omega
  constructor
  · intro t ht1 ht2
    rw [hv1] at ht1; rw [hv2] at ht2
    have htl : t < (Keys ++ Runs.flatten).length := by simp only [List.length_append]; omega
    rw [hI.ib htl, List.getElem_append_right (by omega)]
    obtain ⟨h, hm⟩ := flatten_getElem_of_mid Runs hk (s := t - Keys.length) (by omega) (by omega)
    exact hm
  · intro y hy
    obtain ⟨t', ht', rfl⟩ := List.getElem_of_mem hy
    obtain ⟨h, e⟩ := flatten_getElem_mid Runs hk ht'
    refine ⟨Keys.length + (Runs.take k).flatten.length + t', by rw [hv1]; omega, ?_, ?_⟩
    · rw [hv2, take_succ_flatten_length' Runs hk]; omega
    · have htl : Keys.length + (Runs.take k).flatten.length + t' < (Keys ++ Runs.flatten).length := by
        simp only [List.length_append]; omega
      rw [hI.ib htl, List.getElem_append_right (by omega)]
      simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
      exact e


/-! ### The new `KEntities` holds the store with the parent actions -/

theorem forall₂_map_eq {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    (hfg : ∀ a b, R a b → f a = g b) :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → l1.map f = l2.map g
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp [hfg _ _ h, forall₂_map_eq hfg t]

theorem actsOf_cs {cs : CompiledSchema} {ks : schema.KSchema} (hK : KSR ks cs) :
    ∀ {F : List Std.Usize}, (∀ x ∈ F, x.val < cs.acts.length) →
      (actsOf ks F).map (fun s => sb ks.bytes s.key) =
        F.map (fun x => ukb (cs.acts.getD x.val default).uid) ∧
      (actsOf ks F).map (fun s => s.ancestors.val.map (sb ks.bytes)) =
        F.map (fun x => (cs.acts.getD x.val default).ancestors.map ukb) ∧
      (actsOf ks F).length = F.length
  | [], _ => by simp [actsOf]
  | x :: F, hF => by
    have hlK := hK.2.2.length_eq
    have hx := hF x List.mem_cons_self
    have hxk : x.val < ks.acts.val.length := by omega
    have ih := actsOf_cs hK (F := F) (fun y hy => hF y (List.mem_cons_of_mem _ hy))
    have hR := (List.forall₂_iff_get.mp hK.2.2).2 x.val hxk hx
    simp only [List.get_eq_getElem] at hR
    have e : actsOf ks (x :: F) = ks.acts.val[x.val] :: actsOf ks F := by
      simp [actsOf, List.getElem?_eq_getElem hxk]
    rw [e]
    simp only [List.map_cons, List.length_cons, ih.1, ih.2.1, ih.2.2, getD_acts hx, hR.2.1.2,
      List.cons.injEq, and_true]
    exact ⟨trivial, forall₂_map_eq (fun k u h => h.1.2) hR.2.2.1⟩

theorem mem_dataFrom {ix : index.SortedIndex} {i n : Nat} :
    i ∈ dataFrom ix 0 n ↔ i < n ∧ hasData ix i = true := by
  simp [dataFrom, List.mem_filter, List.mem_range']

theorem dataFrom_nodup (ix : index.SortedIndex) (n : Nat) : (dataFrom ix 0 n).Nodup :=
  (List.nodup_range' ..).filter _

/-- The facts the store relation needs of the addresses of the new `KEntities`: an entity of the
    old index keeps its addresses, an action gets `empty`. -/
def AddrOK (ix0 : index.SortedIndex) (es : Entities) (empty : Std.U32) (ad : Std.U32 × Std.U32)
    (d : EntityData) : Prop :=
  (∃ i < N ix0, hasData ix0 i = true ∧ ad = (ix0.attrs.val.getD i 0#u32, ix0.tags.val.getD i 0#u32) ∧
    ∃ u, kb ix0 i = ukb u ∧ es.find? u = some d) ∨
  (ad = (empty, empty) ∧ d.attrs = Map.empty ∧ d.tags = Map.empty)

/-- The actions at the positions `found`. -/
def foundActs (cs : CompiledSchema) (found : List Std.Usize) : List ActionEntry :=
  found.map fun x => cs.acts.getD x.val default

theorem found_not_in_es {cs : CompiledSchema} {es : Entities} {ix0 : index.SortedIndex}
    {ds0 : List EntityData} {addrs0 : List (Std.U32 × Std.U32)} (hok0 : IxOK ix0)
    (hS0 : IndexSem ix0 es ds0 addrs0) {found : List Std.Usize}
    (hF : FoundInv cs ix0 (N ix0) found) {x : Std.Usize} (hx : x ∈ found) :
    es.find? (cs.acts.getD x.val default).uid = none := by
  obtain ⟨-, i', -, hN, hd, hk⟩ := hF.src x hx
  cases hf : es.find? (cs.acts.getD x.val default).uid with
  | none => rfl
  | some d =>
    obtain ⟨i, hi, hki, hdi⟩ := hS0.complete _ d hf
    have := kb_inj hok0 hi hN (hki.trans hk.symm)
    subst this; rw [hd] at hdi; cases hdi

theorem krel_of_pe {cs : CompiledSchema} {ks : schema.KSchema} (hK : KSR ks cs)
    (hdist : ActsDistinct cs) {es : Entities} {ix0 : index.SortedIndex} {ds0 : List EntityData}
    {addrs0 : List (Std.U32 × Std.U32)} (hok0 : IxOK ix0) (hS0 : IndexSem ix0 es ds0 addrs0)
    (hk0 : IndexKeyed ix0 es) {found : alloc.vec.Vec Std.Usize}
    (hF : FoundInv cs ix0 (N ix0) found.val) {empty : Std.U32} {fe : build_index.KEntities}
    (hpe : PE ix0 ks found.val empty fe) :
    ∃ us ds addrs, IndexBuild.KRel fe (withActs (foundActs cs found.val) es) ds addrs us ∧ us.Nodup ∧
      ∀ k (h1 : k < ds.length) (h2 : k < addrs.length), AddrOK ix0 es empty addrs[k] ds[k] := by
  classical
  have hlt : ∀ x ∈ found.val, x.val < cs.acts.length := fun x hx => (hF.src x hx).1
  obtain ⟨hKA, hRA, hAl⟩ := actsOf_cs hK hlt
  -- a UID for each entry with data
  have hUex : ∀ i, ∃ u, (i < N ix0 ∧ hasData ix0 i = true) →
      kb ix0 i = ukb u ∧ ∃ d, es.find? u = some d := by
    intro i
    by_cases h : i < N ix0 ∧ hasData ix0 i = true
    · obtain ⟨u, d, h1, h2⟩ := hk0.ent i h.1 h.2
      exact ⟨u, fun _ => ⟨h1, d, h2⟩⟩
    · exact ⟨default, fun h' => absurd h' h⟩
  choose U hU using hUex
  let DI := dataFrom ix0 0 (N ix0)
  let F := found.val
  let A : Std.Usize → ActionEntry := fun x => cs.acts.getD x.val default
  let dflt : EntityData := ⟨Map.empty, Set.empty, Map.empty⟩
  let D : Nat → EntityData := fun i => (es.find? (U i)).getD dflt
  have hDIl : DI.length = (dataFrom ix0 0 (N ix0)).length := rfl
  have hFl : F.length = found.val.length := rfl
  have hD : ∀ i ∈ DI, kb ix0 i = ukb (U i) ∧ es.find? (U i) = some (D i) := by
    intro i hi
    obtain ⟨h1, d, h2⟩ := hU i (mem_dataFrom.mp hi)
    exact ⟨h1, by simp [D, h2]⟩
  let us := DI.map U ++ F.map (fun x => (A x).uid)
  let ds := DI.map D ++ F.map (fun x => actionData (A x))
  let addrs := DI.map (fun i => (ix0.attrs.val.getD i 0#u32, ix0.tags.val.getD i 0#u32)) ++
    F.map (fun _ => (empty, empty))
  have hal : fe.attrs.length = DI.length + F.length := by
    have := congrArg List.length hpe.attrs
    simpa [alloc.vec.Vec.length] using this
  have htl : fe.tags.length = DI.length + F.length := by
    have := congrArg List.length hpe.tags
    simpa [alloc.vec.Vec.length] using this
  -- the actions the new store holds
  have hfindA : ∀ x ∈ F, (foundActs cs F).find? (·.uid == (A x).uid) = some (A x) := by
    intro x hx
    have hmem : A x ∈ foundActs cs F := List.mem_map_of_mem hx
    cases hf : (foundActs cs F).find? (·.uid == (A x).uid) with
    | none => rw [List.find?_eq_none] at hf; exact absurd (by simp) (hf _ hmem)
    | some b =>
      have hp : b.uid = (A x).uid := by simpa using List.find?_some hf
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
      have hxl := hlt x hx
      have hyl := hlt y hy
      simp only [A, getD_acts hxl, getD_acts hyl] at hp ⊢
      have := hdist _ _ hyl hxl hp
      congr 1
      simp only [this]
  have hW : ∀ u, (withActs (foundActs cs F) es).find? u =
      (es.find? u).or (((foundActs cs F).find? (·.uid == u)).map actionData) := withActs_find? _ es
  -- the keys and the runs of the items
  have hkeys : (dataFrom ix0 0 (N ix0)).map (kb ix0) ++ (actsOf ks F).map (fun s => sb ks.bytes s.key) =
      us.map ukb := by
    rw [hKA]
    simp only [us, List.map_append, List.map_map]
    congr 1
    exact List.map_congr_left fun i hi => (hD i hi).1
  have hKl : ((dataFrom ix0 0 (N ix0)).map (kb ix0) ++
      (actsOf ks F).map (fun s => sb ks.bytes s.key)).length = DI.length + F.length := by
    simp only [List.length_append, List.length_map]; rw [hAl]
  have hItems := hpe.items
  rw [hkeys] at hItems
  have hPst := hpe.pst
  rw [show (dataFrom ix0 0 (N ix0)).length + (actsOf ks F).length = (us.map ukb).length by
    simp [us, hAl, DI, F]] at hPst
  rw [hRA] at hItems hPst
  set Runs := (dataFrom ix0 0 (N ix0)).map (runKeys ix0) ++
    F.map (fun x => (A x).ancestors.map ukb) with hRuns
  have hRl : Runs.length = DI.length + F.length := by simp [Runs, DI]
  refine ⟨us, ds, addrs, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [ds, hal]
  · simp [addrs, hal]
  · simp [us, hal]
  · -- the key bytes of item `k` are those of `us[k]`
    intro k hk
    have hkl : k < (us.map ukb ++ Runs.flatten).length := by
      simp only [List.length_append, List.length_map]; simp [us]; omega
    rw [hItems.ib hkl, List.getElem_append_left (by simp [us]; omega), List.getElem_map]
  · -- each `us[k]` is an entity of the new store, of data `ds[k]`
    intro k hk
    rw [hal] at hk
    by_cases hkD : k < (dataFrom ix0 0 (N ix0)).length
    · have hi := List.getElem_mem (l := dataFrom ix0 0 (N ix0)) hkD
      simp only [us, ds, DI, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD]
      rw [hW, (hD _ hi).2]; rfl
    · have hkF : k - DI.length < F.length := by omega
      have hx := List.getElem_mem (l := F) hkF
      simp only [us, ds, DI, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD]
      rw [hW, found_not_in_es hok0 hS0 hF hx, hfindA _ hx]; rfl
  · -- every entity of the new store is some `us[k]`
    intro u d hf
    rw [hW] at hf
    cases hfe : es.find? u with
    | some d' =>
      obtain ⟨i, hi, hki, hdi⟩ := hS0.complete u d' hfe
      have hiD : i ∈ DI := mem_dataFrom.mpr ⟨hi, hdi⟩
      have hu : U i = u := ukb_inj (by rw [← hki]; exact kb_length_lt ix0 i)
        ((hD i hiD).1.symm.trans hki)
      exact List.mem_append_left _ (List.mem_map.mpr ⟨i, hiD, hu⟩)
    | none =>
      rw [hfe] at hf
      simp only [Option.none_or, Option.map_eq_some_iff] at hf
      obtain ⟨b, hb, -⟩ := hf
      have hbu : b.uid = u := by simpa using List.find?_some hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hb)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, hbu⟩)
  · -- attribute addresses
    intro k hk
    have e := congrArg (fun l => l[k]?) hpe.attrs
    rw [List.getElem?_eq_getElem (by simpa [alloc.vec.Vec.length] using hk)] at e
    rw [hal] at hk
    by_cases hkD : k < (dataFrom ix0 0 (N ix0)).length
    · rw [List.getElem?_append_left (by simpa using hkD), List.getElem?_map,
        List.getElem?_eq_getElem hkD] at e
      simp only [Option.map_some, Option.some.injEq] at e
      simp only [addrs, DI, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD]
      exact e
    · rw [List.getElem?_append_right (by simpa using hkD), List.getElem?_replicate] at e
      simp only [List.length_map] at e
      rw [ite_eq_left (by omega)] at e
      replace e := Option.some.inj e
      simp only [addrs, DI, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD]
      exact e
  · -- tag addresses
    intro k hk
    have hk' : k < fe.tags.val.length := by
      have : fe.tags.length = fe.tags.val.length := rfl; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    have e := congrArg (fun l => l[k]?) hpe.tags
    rw [List.getElem?_eq_getElem hk'] at e
    rw [hal] at hk
    by_cases hkD : k < (dataFrom ix0 0 (N ix0)).length
    · rw [List.getElem?_append_left (by simpa using hkD), List.getElem?_map,
        List.getElem?_eq_getElem hkD] at e
      simp only [Option.map_some, Option.some.injEq] at e
      simp only [addrs, DI, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD]
      exact e
    · rw [List.getElem?_append_right (by simpa using hkD), List.getElem?_replicate] at e
      simp only [List.length_map] at e
      rw [ite_eq_left (by omega)] at e
      replace e := Option.some.inj e
      simp only [addrs, DI, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD]
      exact e
  · -- the parents of `k` are keys of ancestors of `ds[k]`
    intro k hk t ht1 ht2
    rw [hal] at hk
    have hm := (runs_mem hItems hPst (k := k) (by omega)).1 t ht1 ht2
    by_cases hkD : k < (dataFrom ix0 0 (N ix0)).length
    · have hi := List.getElem_mem (l := dataFrom ix0 0 (N ix0)) hkD
      simp only [Runs, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD] at hm
      obtain ⟨j, hj, he⟩ := List.mem_map.mp hm
      simp only [List.mem_range'] at hj
      have hiN := (mem_dataFrom.mp hi)
      have hmono := hok0.ast_mono _ hiN.1
      obtain ⟨u, hu⟩ := hk0.run _ hiN.1 hiN.2 j (by omega) (by omega)
      obtain ⟨k0, hk1, hk2, hf0, -, -, hanc⟩ := hS0.sound _ hiN.1 hiN.2 _ (hD _ hi).1
      have hD0 : D (dataFrom ix0 0 (N ix0))[k] = ds0[k0] := by
        have := (hD _ hi).2; rw [hf0] at this; exact (Option.some.inj this).symm
      refine ⟨u, ?_, ?_⟩
      · simp only [ds, DI, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD, hD0]
        exact (hanc u).mpr ⟨j, by omega, by omega, hu⟩
      · rw [← he]; exact hu.symm ▸ rfl
    · have hkF : k - DI.length < F.length := by omega
      simp only [Runs, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD] at hm
      obtain ⟨w, hw, he⟩ := List.mem_map.mp (by simpa using hm)
      refine ⟨w, ?_, he.symm⟩
      simp only [ds, DI, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD, actionData]
      exact (Set.mem_make _ _).mpr hw
  · -- every ancestor of `ds[k]` has its key among the parents of `k`
    intro k hk u hu
    rw [hal] at hk
    have hmem := (runs_mem hItems hPst (k := k) (by omega)).2
    by_cases hkD : k < (dataFrom ix0 0 (N ix0)).length
    · have hi := List.getElem_mem (l := dataFrom ix0 0 (N ix0)) hkD
      have hiN := (mem_dataFrom.mp hi)
      have hmono := hok0.ast_mono _ hiN.1
      obtain ⟨k0, hk1, hk2, hf0, -, -, hanc⟩ := hS0.sound _ hiN.1 hiN.2 _ (hD _ hi).1
      have hD0 : D (dataFrom ix0 0 (N ix0))[k] = ds0[k0] := by
        have := (hD _ hi).2; rw [hf0] at this; exact (Option.some.inj this).symm
      simp only [ds, DI, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD, hD0] at hu
      obtain ⟨j, hj1, hj2, hj3⟩ := (hanc u).mp hu
      obtain ⟨t, h1, h2, h3⟩ := hmem (kb ix0 (anc ix0 j)) (by
        simp only [Runs, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD]
        exact List.mem_map.mpr ⟨j, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)
      exact ⟨t, h1, h2, h3.trans hj3⟩
    · simp only [ds, DI, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD, actionData] at hu
      have hw := (Set.mem_make _ _).mp hu
      obtain ⟨t, h1, h2, h3⟩ := hmem (ukb u) (by
        simp only [Runs, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD]
        simpa using List.mem_map_of_mem hw)
      exact ⟨t, h1, h2, h3⟩
  · -- the UIDs are distinct
    have hFnd : F.Nodup := hF.nd
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · refine (dataFrom_nodup ix0 _).map_on fun i hi j hj e => ?_
      have h1 := hD i hi; have h2 := hD j hj
      have hiN := mem_dataFrom.mp hi; have hjN := mem_dataFrom.mp hj
      exact kb_inj hok0 hiN.1 hjN.1 (h1.1.trans (e ▸ h2.1.symm))
    · refine hFnd.map_on fun x hx y hy e => ?_
      have hxl := hlt x hx; have hyl := hlt y hy
      simp only [A, getD_acts hxl, getD_acts hyl] at e
      exact UScalar.eq_of_val_eq (hdist _ _ hxl hyl e)
    · intro a ha b hb e
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      have := (hD i hi).2
      rw [e, found_not_in_es hok0 hS0 hF hx] at this
      cases this
  · -- the addresses
    intro k h1 h2
    by_cases hkD : k < (dataFrom ix0 0 (N ix0)).length
    · have hi := List.getElem_mem (l := dataFrom ix0 0 (N ix0)) hkD
      have hiN := mem_dataFrom.mp hi
      left
      refine ⟨DI[k], hiN.1, hiN.2, ?_, U DI[k], (hD _ hi).1, ?_⟩
      · simp only [addrs, DI, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD]
      · simp only [ds, DI, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD]
        exact (hD _ hi).2
    · right
      refine ⟨?_, ?_, ?_⟩
      · simp only [addrs, DI, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD]
      · simp only [ds, DI, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD, actionData]
      · simp only [ds, DI, F, List.getElem_append, List.length_map, ↓reduceDIte, List.getElem_map, hkD, actionData]


/-! ### The record with no fields -/

theorem room_false {buf : alloc.vec.Vec Std.U8} {n : Std.Usize} (h : 2^30 < buf.length + n.val) :
    pack.room buf n = Result.ok false := by
  have hex : ∃ b, pack.room buf n = Result.ok b := by
    unfold pack.room
    rw [Pack.seg_max_eq]
    simp only [bind_ok]
    split
    · rename_i hle
      obtain ⟨i3, h3, -⟩ := of_spec (Usize.sub_spec (x := 1073741824#usize) (y := alloc.vec.Vec.len buf)
        (by simpa [UScalar.le_equiv] using hle))
      rw [h3, bind_ok]; exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hex
  cases b
  · exact hb
  · have := Pack.room_true hb; omega

/-- Packing the record with no fields returns an address, or `TooLarge` when the segment has no
    room for its 5 bytes. -/
theorem pack_empty_total (hplat : System.Platform.numBits = 64) (bf : alloc.vec.Vec Std.U8) :
    pack.pack_record_in bf 0#u32 (alloc.vec.Vec.new _) 0#u32 (alloc.vec.Vec.new Std.U32) ⦃ r =>
      (∃ a bf' st', r = (.Ok a, bf', st')) ∨ r.1 = .Err pack.PackError.TooLarge ⦄ := by
  by_cases hsz : bf.length + 5 ≤ 2^30
  · have hm : Pack.Meas (.record Map.empty) (.Record (alloc.vec.Vec.new _)) 1 5 :=
      ⟨WithActions.vr_empty_record, by
        have := Pack.MeasP.record (alloc.vec.Vec.new (alloc.vec.Vec Std.U8 × pack.PValue)) []
          rfl (fun i h1 _ => by simp at h1)
        simpa using this⟩
    have hU := usize_max_ge hplat
    apply WP.spec_mono (Pack.pack_record_in_complete hplat WithActions.vr_empty_record
      Cedarc.Schema.Thm.canonical_empty_record hm bf 0#u32 0#u32 (alloc.vec.Vec.new Std.U32)
      (by decide) (Or.inr (by decide)) hsz (by simp [alloc.vec.Vec.new, alloc.vec.Vec.length]; omega))
    rintro r ⟨a, buf', rfl, -⟩
    exact Or.inl ⟨a, buf', _, rfl⟩
  · apply WP.spec_mono (P₀ := fun r => r.1 = .Err pack.PackError.TooLarge)
    · rw [pack.pack_record_in]
      have hd : ¬ ((0#u32 : Std.U32) >= pack.MAX_DEPTH) := by simp [pack.MAX_DEPTH]
      rw [ite_eq_right hd]
      rw [pack.pack_record_in_loop]
      simp only [alloc.vec.Vec.len, alloc.vec.Vec.new]
      step*
      rw [room_false (by simp at m_post i4_post; omega)]
      simp
    · intro r hr; exact Or.inr hr

/-! ### The positions found are the parent actions -/

theorem foundOK_of {cs : CompiledSchema} {ks : schema.KSchema} (hK : KSR ks cs)
    (hE : ∀ a ∈ cs.acts, ∀ w ∈ a.ancestors, (utf8 w.eid).length < 2^32)
    {ix : index.SortedIndex} {found : alloc.vec.Vec Std.Usize} (hF : FoundInv cs ix (N ix) found.val) :
    FoundOK ks found := by
  have hlK := hK.2.2.length_eq
  intro x hx
  obtain ⟨hxl, i', -, -, -, hk⟩ := hF.src x hx
  have hxk : x.val < ks.acts.val.length := by omega
  have hR := (List.forall₂_iff_get.mp hK.2.2).2 x.val hxk hxl
  simp only [List.get_eq_getElem] at hR
  refine ⟨ks.acts.val[x.val], List.getElem?_eq_getElem hxk, ?_, fun sp hsp => ?_⟩
  · obtain ⟨-, ⟨h1, h2⟩, -⟩ := hR
    have hn : (ks.acts.val[x.val]).key.n.val = (ukb cs.acts[x.val].uid).length := by
      rw [← h2, vbytes_len h1]
    refine ⟨h1, by rw [hn]; exact ukb_length _, ?_⟩
    rw [hn, ← getD_acts hxl, ← hk]
    have := kb_length_lt ix i'; omega
  · obtain ⟨w, hw, ⟨h1, h2⟩, hty⟩ := Cedarc.Schema.Thm.forall₂_mem hR.2.2.1 hsp
    have hn : sp.n.val = (ukb w).length := by rw [← h2, vbytes_len h1]
    have hew := hE _ (List.getElem_mem hxl) w hw
    refine ⟨h1, by rw [hn]; exact ukb_length _, ?_⟩
    rw [hn]
    simp only [ukb, uidKeyBytes, List.length_append, le32_length]
    omega

/-- Every action of `parentActions cs es` is at a position the search found. -/
theorem parentActions_found {cs : CompiledSchema} {es : Entities} (hwf : Map.WellFormed es)
    {ix0 : index.SortedIndex} {ds0 : List EntityData} {addrs0 : List (Std.U32 × Std.U32)}
    (hok0 : IxOK ix0) (hS0 : IndexSem ix0 es ds0 addrs0) (hk0 : IndexKeyed ix0 es)
    {found : List Std.Usize} (hF : FoundInv cs ix0 (N ix0) found) :
    ∀ a ∈ parentActions cs es, ∃ x ∈ found, cs.acts.getD x.val default = a := by
  intro a ha
  simp only [parentActions, List.mem_filter, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.any_eq_true] at ha
  obtain ⟨hmem, hnc, ⟨u, d⟩, hud, hcont⟩ := ha
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hmem
  have hf : es.find? u = some d := (Map.in_list_iff_find?_some hwf).mp hud
  obtain ⟨i, hi, hki, hdi⟩ := hS0.complete u d hf
  obtain ⟨k0, hk1, hk2, hf0, -, -, hanc⟩ := hS0.sound i hi hdi u hki
  rw [hf] at hf0; cases hf0
  have hin : cs.acts[p].uid ∈ ds0[k0].ancestors := Set.contains_prop_bool_equiv.mp hcont
  obtain ⟨j, hj1, hj2, hj3⟩ := (hanc _).mp hin
  have hjN := (hok0.ancs_ok i hi j hj1 hj2).1
  have hnd : hasData ix0 (anc ix0 j) = false := by
    cases hd : hasData ix0 (anc ix0 j) with
    | false => rfl
    | true =>
      obtain ⟨u', d', hku', hfu'⟩ := hk0.ent _ hjN hd
      have : u' = cs.acts[p].uid := ukb_inj (by rw [← hj3]; exact kb_length_lt ix0 _) (hku'.symm.trans hj3)
      subst this
      rw [Map.contains_iff_some_find?.mpr ⟨d', hfu'⟩] at hnc; cases hnc
  obtain ⟨x, hx, hxp⟩ := hF.cmp _ hjN hjN hnd p hp (by rw [getD_acts hp]; exact hj3.symm)
  exact ⟨x, hx, by rw [hxp, getD_acts hp]⟩

/-! ### The store relation on the new index -/

theorem storeR_of_sem_at {ix : index.SortedIndex}
    {es : Entities} {ds : List EntityData} {addrs : List (Std.U32 × Std.U32)}
    {bf : alloc.vec.Vec Std.U8} (h : IxOK ix) (hs : IndexSem ix es ds addrs)
    (hat : ∀ k (h1 : k < ds.length) (h2 : k < addrs.length),
      Pack.EntAt 0 (toBytes bf) addrs[k] ds[k] ∧ Canonical (InstrSem.erase (.record ds[k].attrs)) ∧
        Canonical (InstrSem.erase (.record ds[k].tags)))
    (rq li wk : alloc.vec.Vec Std.U8) :
    StoreR (Mem.ofVecs bf rq li wk) Index.EI ix es := by
  have hidx := indexR_of_sem h hs
  intro a u s o n _ hk
  obtain ⟨r, hr, hm⟩ := hidx u s o n hk
  refine ⟨r, hr a, ?_⟩
  cases r with
  | none => exact hm
  | some id =>
    obtain ⟨k, hk1, hk2, hf, ha, ht, hanc⟩ := hm
    obtain ⟨⟨h1, h2⟩, hca, hct⟩ := hat k hk1 hk2
    exact ⟨ds[k], hf, ⟨⟨_, ha, hca, h1 _ (Pack.segIs_st bf rq li wk)⟩,
      ⟨_, ht, hct, h2 _ (Pack.segIs_st bf rq li wk)⟩, hanc⟩⟩


theorem forall₂_of_getElem {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (hl : l1.length = l2.length) (h : ∀ k (h1 : k < l1.length) (h2 : k < l2.length), R l1[k] l2[k]) :
    List.Forall₂ R l1 l2 :=
  List.forall₂_iff_get.mpr ⟨hl, fun k h1 h2 => h k h1 h2⟩

theorem entAt_congr {seg : Nat} {b : ByteArray} {ad : Std.U32 × Std.U32} {d d' : EntityData}
    (ha : d'.attrs = d.attrs) (ht : d'.tags = d.tags) (h : Pack.EntAt seg b ad d) :
    Pack.EntAt seg b ad d' := by
  simp only [Pack.EntAt, ha, ht] at h ⊢; exact h

theorem parentSet_found {cs : CompiledSchema} {es : Entities} (hwf : Map.WellFormed es)
    {ix0 : index.SortedIndex} {ds0 : List EntityData} {addrs0 : List (Std.U32 × Std.U32)}
    (hok0 : IxOK ix0) (hS0 : IndexSem ix0 es ds0 addrs0) (hk0 : IndexKeyed ix0 es)
    {found : List Std.Usize} (hF : FoundInv cs ix0 (N ix0) found) :
    ParentSet cs es (foundActs cs found) := by
  refine ⟨fun b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    have hxl := (hF.src x hx).1
    refine ⟨by rw [getD_acts hxl]; exact List.getElem_mem hxl, ?_⟩
    rw [Map.contains_eq_isSome_find?, found_not_in_es hok0 hS0 hF hx]; rfl
  · obtain ⟨x, hx, e⟩ := parentActions_found hwf hok0 hS0 hk0 hF a ha
    exact ⟨_, List.mem_map_of_mem hx, by rw [e]⟩

/-- **The store `add_parent_actions` returns.** Let `es` be a well-formed, transitively closed
    store with well-formed ancestor sets, packed into `bf` and indexed into `ix0` by `Store::new`
    (`MainCrateStore`, `build_index`), and let `ks` be the tables of `cs` (`KSR`) in the order
    `cedarc` writes (`OrderR`), with distinct action UIDs and ancestor ids of fewer than `2^32`
    bytes (`hE`). When `add_parent_actions ks bf ix0` returns the index `ix`, the address `empty`
    and the buffer `bf'`, there is a set `P` of actions of `cs` that `es` lacks, with every action
    `es` names as an ancestor (`ParentSet`), such that `ix` holds the transitive closure `es1` of
    `es` with the action entities of `P` (`ClosureOf`): `ix` satisfies `IxOK` and `IndexSem`, and
    the store relation `StoreR` holds for `ix` and `es1` on the buffer `bf'`. `bf'` extends `bf`
    and holds the record with no fields at `empty`. When `P` is empty, `ix` is `ix0` and `es1` is
    `es`. Every entry of `ix` with data has the key of a UID of `es1`, and every id of its
    ancestor run has the key of a UID (`IndexKeyed`). -/
theorem add_parent_actions_storeR (hplat : System.Platform.numBits = 64) {cs : CompiledSchema}
    {ks : schema.KSchema} (hK : KSR ks cs) (hO : OrderR ks cs) (hdist : ActsDistinct cs)
    (hE : ∀ a ∈ cs.acts, ∀ w ∈ a.ancestors, (utf8 w.eid).length < 2^32)
    {es : Entities} {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hstore : EndToEnd.MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix0)) (hwf : Map.WellFormed es)
    (htr : es.Transitive) (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed)
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (h : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf')) :
    ∃ P es1, ParentSet cs es P ∧ IndexReach.ClosureOf (withActs P es) es1 ∧ es1.Transitive ∧
      Map.WellFormed es1 ∧ IxOK ix ∧
      (∃ ds1 addrs1, IndexSem ix es1 ds1 addrs1 ∧ List.Forall₂ (Pack.EntAt 0 (toBytes bf')) addrs1 ds1) ∧
      (∀ rq li wk, StoreR (Mem.ofVecs bf' rq li wk) Index.EI ix es1) ∧
      BExt (toBytes bf) (toBytes bf') ∧
      Pack.Holds 0 (toBytes bf') (.record Map.empty) (toU32 empty) ∧
      (P = [] → ix = ix0 ∧ es1 = es) ∧ IndexBuild.IndexKeyed ix es1 := by
  obtain ⟨st, stf, items, addrs, ds, us, hpk, hargs, hrel⟩ := hstore.pack
  obtain ⟨hok0, ds0, hfa0, hS0, hk0⟩ :=
    IndexBuild.build_index_reach hplat hix hrel (IndexReach.closureOf_self hwf htr hanc)
  have hs : (0#u32 : Std.U32).val < 4 := by decide
  obtain ⟨-, -, hall⟩ := Pack.pack_store_spec hplat hs hpk hargs
  have hs0 : (0#u32 : Std.U32).val = 0 := by decide
  rw [hs0] at hall
  have hlds := hfa0.length_eq
  have hlad := hall.length_eq
  have hlarg := hargs.length_eq
  have hcanE := Cedarc.Schema.Thm.canonical_empty_record
  have herE : InstrSem.erase (.record (Map.empty : Map Attr Value)) = .record Map.empty :=
    erase_of_canonical _ hcanE
  unfold actions.add_parent_actions at h
  obtain ⟨⟨r, bf1, st1⟩, hp, h⟩ := bind_eq_ok.mp h
  qsimp at h
  cases r with
  | Err e => simp at h
  | Ok a =>
  simp only at h
  obtain ⟨hext, hhold⟩ := WithActions.mainCrateEmpty_facts hplat ⟨_, _, hp⟩
  -- the entities of `es` keep their records, in the extended buffer
  have hold : ∀ k (h1 : k < ds0.length) (h2 : k < addrs.length),
      Pack.EntAt 0 (toBytes bf1) addrs[k] ds0[k] ∧ Canonical (InstrSem.erase (.record ds0[k].attrs)) ∧
        Canonical (InstrSem.erase (.record ds0[k].tags)) := by
    intro k h1 h2
    have hkd : k < ds.length := by omega
    obtain ⟨hA, hT⟩ := Forall₂.getElem' hfa0 k hkd h1
    obtain ⟨-, hca, -, hct⟩ := Forall₂.getElem' hargs k (by omega) hkd
    have hEA := Forall₂.getElem' hall k h2 hkd
    refine ⟨entAt_congr hA hT (hEA.extend (by decide) hext), by rw [hA]; exact hca, by rw [hT]; exact hct⟩
  have hatOld : ∀ i < N ix0, hasData ix0 i = true → ∀ u d, kb ix0 i = ukb u → es.find? u = some d →
      Pack.EntAt 0 (toBytes bf1) (ix0.attrs.val.getD i 0#u32, ix0.tags.val.getD i 0#u32) d ∧
        Canonical (InstrSem.erase (.record d.attrs)) ∧ Canonical (InstrSem.erase (.record d.tags)) := by
    intro i hi hd u d hku hf
    obtain ⟨k0, hk1, hk2, hf0, ha, ht, -⟩ := hS0.sound i hi hd u hku
    rw [hf] at hf0; cases hf0
    rw [ha, ht]
    exact hold k0 hk1 hk2
  obtain ⟨found, hfd, h⟩ := bind_eq_ok.mp h
  have hF : FoundInv cs ix0 (N ix0) found.val := by
    have := parent_actions_spec hplat hK hO hdist ix0 hok0
    rw [hfd, WP.spec_ok] at this; exact this
  have hPS := parentSet_found hwf hok0 hS0 hk0 hF
  split at h
  · -- no action to add
    rename_i h0
    have h' := ok_inj h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
    have hfe : found.val = [] := by
      have : found.val.length = 0 := by
        have := congrArg UScalar.val h0; simpa [alloc.vec.Vec.len_val] using this
      exact List.eq_nil_of_length_eq_zero this
    refine ⟨[], es, ?_, IndexReach.closureOf_self hwf htr hanc, htr, hwf, hok0,
      ⟨ds0, addrs, hS0, forall₂_of_getElem (by omega) fun k h1 h2 => (hold k h2 h1).1⟩,
      fun rq li wk => storeR_of_sem_at hok0 hS0 hold rq li wk, hext, hhold, fun _ => ⟨rfl, rfl⟩, hk0⟩
    simpa [foundActs, hfe] using hPS
  · rename_i h0
    obtain ⟨r1, hpe, h⟩ := bind_eq_ok.mp h
    cases r1 with
    | Err e => simp at h
    | Ok fe' =>
    simp only at h
    obtain ⟨r2, hb, h⟩ := bind_eq_ok.mp h
    cases r2 with
    | Err e => simp at h
    | Ok ix2 =>
    simp only at h
    have h' := ok_inj h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
    have hfOK := foundOK_of hK hE hF
    have hPE : PE ix0 ks found.val a fe' := by
      have := parent_entities_spec hplat ix0 hok0 ks found hfOK hF.len a
      rw [hpe, WP.spec_ok] at this
      rcases this with ⟨fe'', he, hP⟩ | he
      · cases he; exact hP
      · cases he
    obtain ⟨us', ds', addrs', hrel', -, hat'⟩ := krel_of_pe hK hdist hok0 hS0 hk0 hF hPE
    obtain ⟨es1, hc⟩ := IndexReach.closureOf_exists (withActs_wf (foundActs cs found.val) hwf)
    obtain ⟨hok, ds'', hfa', hS, hk⟩ := IndexBuild.build_index_reach hplat hb hrel' hc
    have hl'' := hfa'.length_eq
    have hla := hrel'.len_addrs
    have hld := hrel'.len_ds
    have hat : ∀ k (h1 : k < ds''.length) (h2 : k < addrs'.length),
        Pack.EntAt 0 (toBytes bf1) addrs'[k] ds''[k] ∧
          Canonical (InstrSem.erase (.record ds''[k].attrs)) ∧
          Canonical (InstrSem.erase (.record ds''[k].tags)) := by
      intro k h1 h2
      obtain ⟨hA, hT⟩ := Forall₂.getElem' hfa' k (by omega) h1
      rcases hat' k (by omega) h2 with ⟨i, hi, hd, had, u, hku, hf⟩ | ⟨had, hea, het⟩
      · obtain ⟨hE1, hc1, hc2⟩ := hatOld i hi hd u _ hku hf
        rw [had]
        exact ⟨entAt_congr hA hT hE1, by rw [hA]; exact hc1, by rw [hT]; exact hc2⟩
      · rw [had]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · show Pack.Holds 0 _ (InstrSem.erase (.record ds''[k].attrs)) (toU32 a)
          rw [hA, hea, herE]; exact hhold
        · show Pack.Holds 0 _ (InstrSem.erase (.record ds''[k].tags)) (toU32 a)
          rw [hT, het, herE]; exact hhold
        · rw [hA, hea, herE]; exact hcanE
        · rw [hT, het, herE]; exact hcanE
    refine ⟨foundActs cs found.val, es1, hPS, hc, IndexReach.closureOf_transitive hc, hc.wf, hok,
      ⟨ds'', addrs', hS, forall₂_of_getElem (by omega) fun k h1 h2 => (hat k h2 h1).1⟩,
      fun rq li wk => storeR_of_sem_at hok hS hat rq li wk, hext, hhold, fun hP => ?_, hk⟩
    · exfalso; apply h0
      have : found.val = [] := by simpa [foundActs] using hP
      apply UScalar.eq_of_val_eq
      simp [this]


/-- **`add_parent_actions` terminates without panic.** On the store `Store::new` packs and indexes
    (`MainCrateStore`, `build_index`) and the tables `ks` of `cs`, `add_parent_actions` returns
    (the Aeneas translation returns `ok`: no panic, no overflow, termination), with an index and
    an address, or `TooLarge` from the packer or from `build_index`; it never returns another
    error. -/
theorem add_parent_actions_total (hplat : System.Platform.numBits = 64) {cs : CompiledSchema}
    {ks : schema.KSchema} (hK : KSR ks cs) (hO : OrderR ks cs) (hdist : ActsDistinct cs)
    (hE : ∀ a ∈ cs.acts, ∀ w ∈ a.ancestors, (utf8 w.eid).length < 2^32)
    {es : Entities} {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hstore : EndToEnd.MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix0)) (hwf : Map.WellFormed es) :
    actions.add_parent_actions ks bf ix0 ⦃ r =>
      (∃ ix empty, r.1 = .Ok (ix, empty)) ∨
      r.1 = .Err (.Pack pack.PackError.TooLarge) ∨
      r.1 = .Err (.Index build_index.IndexError.TooLarge) ⦄ := by
  obtain ⟨st, stf, items, addrs, ds, us, hpk, hargs, hrel⟩ := hstore.pack
  obtain ⟨es', hc0⟩ := IndexReach.closureOf_exists hwf
  obtain ⟨hok0, ds0, -, hS0, hk0⟩ := IndexBuild.build_index_reach hplat hix hrel hc0
  unfold actions.add_parent_actions
  obtain ⟨r, hr, hP⟩ := of_spec (pack_empty_total hplat bf)
  rw [hr, bind_ok]
  obtain ⟨r0, bf1, st1⟩ := r
  qsimp
  rcases hP with ⟨a, bf', st', he⟩ | hTL
  swap
  · simp only at hTL; subst hTL; simp
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  simp only
  obtain ⟨found, hfd, hF⟩ := of_spec (parent_actions_spec hplat hK hO hdist ix0 hok0)
  rw [hfd, bind_ok]
  split
  · simp
  have hfOK := foundOK_of hK hE hF
  obtain ⟨r1, hpe, hPE⟩ := of_spec (parent_entities_spec hplat ix0 hok0 ks found hfOK hF.len a)
  rw [hpe, bind_ok]
  rcases hPE with ⟨fe', rfl, hPE⟩ | rfl
  swap
  · simp
  simp only
  obtain ⟨us', ds', addrs', hrel', hnd', -⟩ := krel_of_pe hK hdist hok0 hS0 hk0 hF hPE
  have hlt : ∀ x ∈ found.val, x.val < cs.acts.length := fun x hx => (hF.src x hx).1
  have hAl := (actsOf_cs hK hlt).2.2
  have hal : fe'.attrs.length = (dataFrom ix0 0 (N ix0)).length + found.val.length := by
    have := congrArg List.length hPE.attrs
    simpa [alloc.vec.Vec.length] using this
  have htl : fe'.tags.length = fe'.attrs.length := by
    have := congrArg List.length hPE.tags
    rw [hal]; simpa [alloc.vec.Vec.length] using this
  have hpst : fe'.pst.length = fe'.attrs.length + 1 := by
    rw [hPE.pst.len, hal]; simp [hAl]
  rcases IndexBuild.build_index_complete_ok hplat hrel' hnd' hPE.items.validOff hpst htl with
    ⟨ix, hb⟩ | ⟨hb, -⟩
  · rw [hb, bind_ok]; simp
  · rw [hb, bind_ok]; simp


/-! ### With an environment and the check, the store is that of `addActions` -/

section Spec
open Cedarc.Schema.Thm

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {y}, y ∈ ys → ∃ x ∈ xs, R x y
  | _, _, .nil, _, hy => absurd hy List.not_mem_nil
  | x :: _, _ :: _, .cons hr hs, _, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, hr⟩
    · obtain ⟨x', hx', hr'⟩ := forall₂_mem_right hs hy
      exact ⟨x', List.mem_cons_of_mem _ hx', hr'⟩

theorem env_wf {sch : Schema} {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {env : TypeEnv} (henv : env ∈ sch.environments) :
    env.WellFormed ∧ env.ets = sch.ets ∧ env.acts = sch.acts := by
  obtain ⟨hwfS, -, -⟩ := compileSchema_ok hcs
  unfold Schema.validateWellFormed at hwfS
  have hok := (forM_ok_iff _ _).mp hwfS env henv
  obtain ⟨hets, hacts, -⟩ := Cedar.Thm.mem_environments henv
  exact ⟨Cedar.Thm.env_validate_well_formed_is_sound hok, hets, hacts⟩

/-- The ancestors of an action of the schema are actions of the schema. -/
theorem act_anc_act {sch : Schema} {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {env : TypeEnv} (henv : env ∈ sch.environments) {a : ActionEntry} (ha : a ∈ cs.acts)
    {w : EntityUID} (hw : w ∈ a.ancestors) : ∃ b ∈ cs.acts, b.uid = w := by
  obtain ⟨-, -, hA⟩ := compileSchema_ok hcs
  obtain ⟨hwfE, hets, hacts⟩ := env_wf hcs henv
  obtain ⟨p, hmem, -, hanc, -⟩ := forall₂_mem hA ha
  have hfp : env.acts.find? p.1 = some p.2 := by
    rw [hacts]; exact (Map.in_list_iff_find?_some (hacts ▸ hwfE.2.1.1)).mp hmem
  have hwfp := hwfE.2.1.2.1 p.1 p.2 hfp
  have hw' : w ∈ p.2.ancestors := by
    rw [hanc] at hw; exact (Set.mem_elts_iff_mem_set _ _).mp hw
  have hc := hwfp.2.2.2.2.2.1 w hw'
  rw [hacts] at hc
  obtain ⟨v, hv⟩ := Map.contains_iff_some_find?.mp hc
  obtain ⟨b, hb, hr⟩ := forall₂_mem_right hA (Map.find?_mem_toList hv)
  exact ⟨b, hb, hr.1⟩

/-- An ancestor of an entity of an entity type, which `checkEntity` accepts, has an entity type. -/
theorem ets_anc_ty {sch : Schema} {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {env : TypeEnv} (henv : env ∈ sch.environments) {x : Cedarc.Schema.EntityEntry} (hx : x ∈ cs.ets)
    {w : EntityUID} (hchk : x.ancestors.any (chk cs · (.prim (.entityUID w))) = true) :
    ∃ y ∈ cs.ets, y.ety = w.ty := by
  obtain ⟨-, hE, -⟩ := compileSchema_ok hcs
  obtain ⟨hwfE, hets, hacts⟩ := env_wf hcs henv
  obtain ⟨p, hmem, -, -, -, hanc, -⟩ := forall₂_mem hE hx
  rw [entNodes_any hanc w] at hchk
  obtain ⟨t, ht, hi⟩ := List.any_eq_true.mp hchk
  rw [instanceOfEntityType_eq] at hi
  have hwt : w.ty = t := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hi; exact hi.1
  have hfp : env.ets.find? p.1 = some p.2 := by
    rw [hets]; exact (Map.in_list_iff_find?_some (hets ▸ hwfE.1.1)).mp hmem
  have hwfp := hwfE.1.2 p.1 p.2 hfp
  have ht' : t ∈ p.2.ancestors := (Set.mem_elts_iff_mem_set _ _).mp ht
  obtain ⟨pe, p2⟩ := p
  cases p2 with
  | standard e =>
    simp only [EntitySchemaEntry.WellFormed] at hwfp
    simp only [EntitySchemaEntry.ancestors] at ht'
    obtain ⟨e', he'⟩ := hwfp.2.1 t ht'
    rw [hets] at he'
    obtain ⟨y, hy, hr⟩ := forall₂_mem_right hE (Map.find?_mem_toList he')
    exact ⟨y, hy, hr.1.trans hwt.symm⟩
  | enum es =>
    simp only [EntitySchemaEntry.ancestors] at ht'
    exact absurd ht' (by simp [Set.empty, Membership.mem, Set.elts]; exact List.not_mem_nil)

theorem act_no_ets {sch : Schema} {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {env : TypeEnv} (henv : env ∈ sch.environments) {b : ActionEntry} (hb : b ∈ cs.acts)
    {y : Cedarc.Schema.EntityEntry} (hy : y ∈ cs.ets) : y.ety ≠ b.uid.ty := by
  have h := (env_action_facts hcs henv hb).1
  rw [List.find?_eq_none] at h
  intro e; exact h y hy (by simp [e])

theorem check_ets {cs : CompiledSchema} {u : EntityUID} {d : EntityData}
    (h : checkEntity cs u d = true) {x : Cedarc.Schema.EntityEntry}
    (hx : cs.ets.find? (·.ety == u.ty) = some x) :
    ∀ w ∈ d.ancestors, x.ancestors.any (chk cs · (.prim (.entityUID w))) = true := by
  simp only [checkEntity, hx, Bool.and_eq_true, List.all_eq_true] at h
  intro w hw
  exact h.1.2 w ((Set.mem_elts_iff_mem_set _ _).mpr hw)

theorem check_act {cs : CompiledSchema} {u : EntityUID} {d : EntityData}
    (h : checkEntity cs u d = true) (hx : cs.ets.find? (·.ety == u.ty) = none) :
    d.attrs = Map.empty ∧ d.tags = Map.empty ∧
      ∃ a, cs.acts.find? (·.uid == u) = some a ∧ d.ancestors.toList = a.ancestors := by
  simp only [checkEntity, hx, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · cases hd : d.attrs with
    | mk l => rw [hd] at h1; simp only [Map.toList_mk_id, List.isEmpty_iff] at h1; subst h1; rfl
  · cases hd : d.tags with
    | mk l => rw [hd] at h2; simp only [Map.toList_mk_id, List.isEmpty_iff] at h2; subst h2; rfl
  · split at h3
    · rename_i a ha; exact ⟨a, ha, by simpa using h3⟩
    · cases h3

/-- The parents `closeActions` gives an action entity. -/
def closeAnc (cs : CompiledSchema) (u : EntityUID) : List EntityUID :=
  match cs.acts.find? (·.uid == u) with
  | some a => a.ancestors
  | none => []

/-- What `closeActions` gives the entity `d` of `u`. -/
def closeFn (cs : CompiledSchema) (u : EntityUID) (d : EntityData) : EntityData :=
  if cs.acts.any (·.uid == u) then
    { d with ancestors := Set.make (d.ancestors.toList ++ d.ancestors.toList.flatMap (closeAnc cs)) }
  else d

theorem mk_map_find? {f : EntityUID × EntityData → EntityUID × EntityData} (hf : ∀ p, (f p).1 = p.1)
    (l : List (EntityUID × EntityData)) (u : EntityUID) :
    (Map.mk (l.map f)).find? u = (l.find? (·.1 == u)).map (fun p => (f p).2) := by
  rw [Map.find?_eq_toList_find?]
  simp only [Map.toList_mk_id, List.find?_map]
  have : ((fun x : EntityUID × EntityData => x.fst == u) ∘ f) = (·.fst == u) := by
    funext p; simp [hf p]
  rw [this, Option.map_map]; rfl

theorem closeActions_find? (cs : CompiledSchema) (es : Entities) (u : EntityUID) :
    (closeActions cs es).find? u = (es.find? u).map (closeFn cs u) := by
  unfold closeActions
  rw [mk_map_find? (fun ⟨a, b⟩ => rfl), Map.find?_eq_toList_find?, Option.map_map]
  cases hf : es.toList.find? (·.fst == u) with
  | none => rfl
  | some p =>
    obtain ⟨a, b⟩ := p
    have hp : a = u := by simpa using List.find?_some hf
    subst hp
    rfl

theorem closeActions_wf (cs : CompiledSchema) {es : Entities} (hwf : Map.WellFormed es) :
    Map.WellFormed (closeActions cs es) := by
  rw [Map.wf_iff_sorted] at hwf ⊢
  simp only [closeActions, Map.toList_mk_id]
  refine (List.map_eq_implies_sortedBy ?_).mp hwf
  simp only [List.map_map]
  apply List.map_congr_left
  intro ⟨a, b⟩ _; rfl

/-- **With an environment and the check, the store with the parent actions is the store of
    `addActions`.** Let `cs` be the compiled schema of `sch`, with an environment `env`, and `es` a
    well-formed, transitively closed store with well-formed ancestor sets. For every `es1` that is
    the transitive closure of `es` with a set of actions it lacks among which those it names as
    ancestors (`ParentClosure`), if `checkEntities` accepts `insertActions cs es1`, then
    `insertActions cs es1` is `addActions cs es`, the entities of `checkStore` and
    `checked_store_authorization_correct`. -/
theorem parentClosure_insertActions {sch : Schema} {cs : CompiledSchema}
    (hcs : compileSchema sch = .ok cs) {env : TypeEnv} (henv : env ∈ sch.environments)
    {es es1 : Entities} (hwf : Map.WellFormed es) (htr : es.Transitive)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed)
    (hpc : ParentClosure cs es es1) (hchk : checkEntities cs (insertActions cs es1) = true) :
    insertActions cs es1 = addActions cs es := by
  obtain ⟨P, hP, hc⟩ := hpc
  have hwf1 := hc.wf
  have hW := withActs_find? P es
  have hchk1 : ∀ u d1, es1.find? u = some d1 → checkEntity cs u d1 = true := fun u d1 hf =>
    checkEntity_of_insertActions hwf1 hchk (u, d1) (Map.find?_mem_toList hf)
  -- an ancestor of an entity of `es` that is an action is an entity of the new store
  have hinW : ∀ u d, es.find? u = some d → ∀ p ∈ d.ancestors, ∀ b ∈ cs.acts, b.uid = p →
      ∃ dp, (withActs P es).find? p = some dp := by
    intro u d hf p hp b hb hbp
    rw [hW]
    cases hfe : es.find? p with
    | some dp => exact ⟨dp, rfl⟩
    | none =>
      have hpa : b ∈ parentActions cs es := by
        simp only [parentActions, List.mem_filter, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
          Bool.not_true, List.any_eq_true]
        refine ⟨hb, by rw [Map.contains_eq_isSome_find?, hbp, hfe]; rfl, (u, d),
          Map.find?_mem_toList hf, ?_⟩
        rw [hbp]; exact Set.contains_prop_bool_equiv.mpr hp
      obtain ⟨b', hb', hu'⟩ := hP.sup b hpa
      cases hfi : P.find? (·.uid == p) with
      | none =>
        rw [List.find?_eq_none] at hfi
        exact absurd (by simp [hu', hbp]) (hfi b' hb')
      | some c => exact ⟨actionData c, by simp⟩
  -- an action entity of `es1` has the schema's ancestors
  have hact : ∀ p dp, es1.find? p = some dp → ∀ b ∈ cs.acts, b.uid = p →
      dp.attrs = Map.empty ∧ dp.tags = Map.empty ∧
      ∃ a, cs.acts.find? (·.uid == p) = some a ∧ dp.ancestors.toList = a.ancestors := by
    intro p dp hf b hb hbp
    have hno := (env_action_facts hcs henv hb).1
    rw [hbp] at hno
    exact check_act (hchk1 p dp hf) hno
  -- the UIDs reached from an action `p` of the new store are the schema's ancestors of `p`
  have hreachA : ∀ p, (∃ dp, (withActs P es).find? p = some dp) → ∀ b ∈ cs.acts, b.uid = p →
      ∀ w, IndexReach.Reach (withActs P es) p w ↔ w ∈ closeAnc cs p := by
    intro p ⟨dp0, hdp0⟩ b hb hbp w
    obtain ⟨dp, hfp, -, -⟩ := hc.of_es p dp0 hdp0
    obtain ⟨-, -, -, -, -, hm⟩ := hc.to_es p dp hfp
    obtain ⟨-, -, a, ha, htl⟩ := hact p dp hfp b hb hbp
    simp only [closeAnc, ha]
    rw [← hm, ← htl]
    exact (Set.mem_elts_iff_mem_set _ _).symm
  apply Map.find?_ext (insertActions_wf cs hwf1) (insertActions_wf cs (closeActions_wf cs hwf))
  intro u
  rw [insertActions_find?, insertActions_find?, closeActions_find?]
  cases hfe : es.find? u with
  | some d =>
    have hWu : (withActs P es).find? u = some d := by rw [hW, hfe]; rfl
    obtain ⟨d1, hf1, ha1, ht1⟩ := hc.of_es u d hWu
    obtain ⟨d0', hd', -, -, hw1, hm1⟩ := hc.to_es u d1 hf1
    rw [hWu] at hd'; cases hd'
    rw [hf1]
    simp only [Option.map_some, Option.some_or, Option.some.injEq]
    simp only [closeFn]
    by_cases hua : cs.acts.any (·.uid == u) = true
    · -- an action of `es`: its ancestors and the schema's ancestors of each of them
      rw [ite_eq_left hua]
      obtain ⟨b, hb, hbu⟩ := List.any_eq_true.mp hua
      have hbu' : b.uid = u := by simpa using hbu
      refine IndexReach.entityData_eq ?_ ?_ ?_
      · exact ha1
      swap
      · exact ht1
      apply IndexReach.set_eq_of_mem hw1 (Set.make_wf _)
      intro w
      rw [hm1, Set.mem_make, List.mem_append, List.mem_flatMap]
      constructor
      · intro hR
        obtain ⟨p, hs, hp⟩ := Relation.TransGen.head'_iff.mp hR
        obtain ⟨d', hd', hpd⟩ := hs
        rw [hWu] at hd'; cases hd'
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨q, hq, hqw⟩
        · exact Or.inl hpd
        · -- `p` is an ancestor of the action `u`: an action of the schema
          have hRp : IndexReach.Reach (withActs P es) u p := Relation.TransGen.single ⟨d, hWu, hpd⟩
          obtain ⟨-, -, a, ha, htl⟩ := hact u d1 hf1 b hb hbu'
          have hpa : p ∈ a.ancestors := by
            rw [← htl]; exact (Set.mem_elts_iff_mem_set _ _).mpr ((hm1 p).mpr hRp)
          obtain ⟨c, hc', hcp⟩ := act_anc_act hcs henv (find?_mem ha) hpa
          have hpW := hinW u d hfe p hpd c hc' hcp
          refine Or.inr ⟨p, (Set.mem_elts_iff_mem_set _ _).mpr hpd, ?_⟩
          exact (hreachA p hpW c hc' hcp w).mp
            (Relation.TransGen.head' hq hqw)
      · rintro (hw | ⟨p, hp, hw⟩)
        · exact Relation.TransGen.single ⟨d, hWu, (Set.mem_elts_iff_mem_set _ _).mp hw⟩
        · have hp' := (Set.mem_elts_iff_mem_set _ _).mp hp
          cases hfa : cs.acts.find? (·.uid == p) with
          | none => simp [closeAnc, hfa] at hw
          | some c =>
            have hcp : c.uid = p := by simpa using List.find?_some hfa
            have hc' := find?_mem hfa
            have hpW := hinW u d hfe p hp' c hc' hcp
            exact Relation.TransGen.head ⟨d, hWu, hp'⟩ ((hreachA p hpW c hc' hcp w).mpr hw)
    · -- not an action: the closure adds no ancestor
      rw [ite_eq_right hua]
      refine IndexReach.entityData_eq ?_ ?_ ?_
      · exact ha1
      swap
      · exact ht1
      apply IndexReach.set_eq_of_mem hw1 (hanc u d hfe)
      intro w
      rw [hm1]
      constructor
      · intro hR
        induction hR with
        | single hs =>
          obtain ⟨d', hd', hw⟩ := hs
          rw [hWu] at hd'; cases hd'; exact hw
        | @tail y x hRy hs ih =>
          obtain ⟨dy, hdy, hx⟩ := hs
          cases hey : es.find? y with
          | some dy' =>
            rw [hW, hey] at hdy; cases hdy
            exact Set.mem_subset_mem hx (htr _ _ _ _ hfe hey ih)
          | none =>
            exfalso
            rw [hW, hey] at hdy
            simp only [Option.none_or, Option.map_eq_some_iff] at hdy
            obtain ⟨c, hcP, -⟩ := hdy
            have hcy : c.uid = y := by simpa using List.find?_some hcP
            have hc' := (hP.sub c (List.mem_of_find?_eq_some hcP)).1
            -- `y` is an action ancestor of `u` in `es1`
            have hy1 : y ∈ d1.ancestors := (hm1 y).mpr hRy
            have hck := hchk1 u d1 hf1
            cases hx' : cs.ets.find? (·.ety == u.ty) with
            | some xe =>
              obtain ⟨ye, hye, hyt⟩ := ets_anc_ty hcs henv (find?_mem hx') (check_ets hck hx' y hy1)
              exact act_no_ets hcs henv hc' hye (by rw [hyt, hcy])
            | none =>
              obtain ⟨-, -, a, ha, -⟩ := check_act hck hx'
              exact hua (List.any_eq_true.mpr ⟨a, find?_mem ha, by simpa using List.find?_some ha⟩)
      · intro hw; exact Relation.TransGen.single ⟨d, hWu, hw⟩
  | none =>
    simp only [Option.map_none, Option.none_or]
    cases hf1 : es1.find? u with
    | none => rfl
    | some d1 =>
      obtain ⟨d0, hd0, ha0, ht0, -, -⟩ := hc.to_es u d1 hf1
      rw [hW, hfe] at hd0
      simp only [Option.none_or, Option.map_eq_some_iff] at hd0
      obtain ⟨c, hcP, -⟩ := hd0
      have hcu : c.uid = u := by simpa using List.find?_some hcP
      have hc' := (hP.sub c (List.mem_of_find?_eq_some hcP)).1
      obtain ⟨hae, hte, a, ha, htl⟩ := hact u d1 hf1 c hc' hcu
      rw [ha]
      simp only [Option.some_or, Option.map_some, Option.some.injEq]
      have hak := (env_action_facts hcs henv (find?_mem ha)).2
      refine IndexReach.entityData_eq ?_ ?_ ?_
      · exact hae
      swap
      · exact hte
      simp only [actionData]
      exact (set_toList_inj).mp (htl.trans hak.symm)

end Spec


/-- **The closure with the parent actions keeps the records canonical.** Its attribute and tag
    records are those of `es` or the record with no fields. -/
theorem parentClosure_esCanonical {cs : CompiledSchema} {es es1 : Entities}
    (hcan : Cedarc.Compiler.EsCanonical es) (hpc : ParentClosure cs es es1) :
    Cedarc.Compiler.EsCanonical es1 := by
  obtain ⟨P, -, hc⟩ := hpc
  intro u d1 hf
  obtain ⟨d, hd, ha, ht, -, -⟩ := hc.to_es u d1 hf
  rw [ha, ht]
  rw [withActs_find?] at hd
  cases hfe : es.find? u with
  | some d' =>
    rw [hfe] at hd
    simp only [Option.some_or, Option.some.injEq] at hd
    subst hd
    exact hcan u d' hfe
  | none =>
    rw [hfe] at hd
    simp only [Option.none_or, Option.map_eq_some_iff] at hd
    obtain ⟨a, -, rfl⟩ := hd
    exact ⟨Cedarc.Schema.Thm.canonical_empty_record, Cedarc.Schema.Thm.canonical_empty_record⟩

end KernelProofs.ParentActions
