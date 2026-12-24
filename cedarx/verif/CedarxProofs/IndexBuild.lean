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

import CedarxProofs.Index
import Cedar.Thm.SymCC.Data.Hierarchy

/-!
# Building the sorted entity index

`kernel/src/build_index.rs` builds the `SortedIndex` of a store from one `KEntities`: the key
bytes of the entities and of their parents in one buffer (item `t` is `buf[off[t]..off[t+1]]`,
`ib`), the range of parent items of each entity, and the attribute and tag addresses of each
entity. Its hash table of the distinct keys (`first_items`), its sorts and its deduplication are
not proved: `build_index` checks their results (`check`, `check_ents`, `check_ids`,
`check_parents`, and the marks in `closure`) against its input, and this file proves what the
checks give.

* `check_ents_true`, `check_ids_true`, `check_parents_true`: what each check gives when it
  returns `true`, on an index satisfying `IxOK`.
* `closure_ok`: the ancestor runs `closure` returns are sound for any family `Gd` of sets of ids
  closed under the parents (`H1`, `H2`): each id of the run of an entity `e` is in `Gd e`. The
  search, its stack, and the marks are proved; the sort of each run (`sort_run`) is not, and
  `append_run` checks that its result holds marked ids only.
* `build_index_ok`: `build_index fe = ok (.Ok ix)` gives `IxOK ix` and the facts above.
* `build_index_sem`: on a `KEntities` that holds the Cedar entities `es` (`KRel`), with `es`
  transitively closed (`Transitive`, Cedar's `Entities.Transitive`), the index satisfies
  `IndexSem ix es ds addrs`, the hypothesis of `indexR_of_sem` and `storeR_of_check`.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace CedarxProofs.IndexBuild

open CedarxProofs.Index

/-! ### Inverting the primitives -/

/-- `v[i]` as a number, or 0 out of range (`index::rd_at`). -/
def gv (v : alloc.vec.Vec Std.U32) (i : Nat) : Nat := (v.val.getD i 0#u32).val

theorem lift_eq {α : Type} {x y : α} (h : lift x = ok y) : y = x := (ok_inj h).symm

theorem rd_at_eq {v : alloc.vec.Vec Std.U32} {i : Std.Usize} {r : Std.U32}
    (h : index.rd_at v i = ok r) : r.val = gv v i.val := by
  obtain ⟨r', e, p⟩ := of_spec (rd_at_spec v i)
  rw [h] at e; obtain rfl := ok_inj e; rw [p]; rfl

theorem flag_at_eq {v : alloc.vec.Vec Bool} {i : Std.Usize} {r : Bool}
    (h : index.flag_at v i = ok r) : r = v.val.getD i.val false := by
  obtain ⟨r', e, p⟩ := of_spec (flag_at_spec v i)
  rw [h] at e; obtain rfl := ok_inj e; exact p

theorem fingerprint_eq {s : alloc.vec.Vec Std.U8} {o n : Std.Usize} {q : Std.U64}
    (hq : o.val + n.val ≤ s.length) (h : index.fingerprint s o n = ok q) :
    q.val = (fpOf (vbytes s o.val n.val)).toNat := by
  obtain ⟨r', e, p⟩ := of_spec (fingerprint_spec s o n hq)
  rw [h] at e; obtain rfl := ok_inj e; exact p

theorem gv_of_idx {v : alloc.vec.Vec Std.U32} {i : Std.Usize} {c : Std.U32}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i = ok c) :
    i.val < v.length ∧ c.val = gv v i.val := by
  obtain ⟨hi, e⟩ := idx_eq h
  refine ⟨hi, ?_⟩
  simp only [gv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac : i.val < v.val.length), Option.getD_some, e]

/-! ### Comparisons on an index that satisfies `IxOK` -/

theorem cmp_at_eq {ix : index.SortedIndex} (h : IxOK ix) {i : Std.Usize} (hi : i.val < N ix)
    {q : Std.U64} {s : alloc.vec.Vec Std.U8} {o n : Std.Usize} (hq : o.val + n.val ≤ s.length)
    (hq8 : 8 ≤ n.val) (hqf : q.val = (fpOf (vbytes s o.val n.val)).toNat) {r : Std.U8}
    (hr : index.SortedIndex.cmp_at ix i q s o n = ok r) :
    r.val = cmpN (kview (kb ix i.val)) (kview (vbytes s o.val n.val)) := by
  have hs := h.small
  obtain ⟨r', e, p⟩ := of_spec (cmp_at_spec ix i q s o n (by omega) (h.key_in hi) (h.fp_ok _ hi)
    hq hq8 hqf)
  rw [hr] at e; obtain rfl := ok_inj e; exact p

/-! ### Items -/

/-- The key bytes of item `t` (`item_range`): `buf[off[t]..off[t+1]]`, empty if the offsets
    decrease. -/
def ib (buf : alloc.vec.Vec Std.U8) (off : alloc.vec.Vec Std.U32) (t : Nat) : List UInt8 :=
  vbytes buf (gv off t) (gv off (t + 1) - gv off t)

/-- The length of item `t`. -/
def il (off : alloc.vec.Vec Std.U32) (t : Nat) : Nat := gv off (t + 1) - gv off t

theorem item_off_eq {ks : build_index.Keys} {t : Std.U32} {o : Std.Usize}
    (h : build_index.item_off ks t = ok o) : o.val = gv ks.off t.val := by
  unfold build_index.item_off at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
  have ei : i.val = t.val := by rw [lift_eq hi]; simp
  rw [← ok_inj h]; simp only [U32.cast_Usize_val_eq]; rw [rd_at_eq hi1, ei]

theorem item_len_eq {ks : build_index.Keys} {t : Std.U32} {m : Std.Usize}
    (h : build_index.item_len ks t = ok m) : m.val = il ks.off t.val := by
  unfold build_index.item_len at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
  obtain ⟨a, ha, h⟩ := bind_eq_ok.mp h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
  obtain ⟨i4, hi4, h⟩ := bind_eq_ok.mp h
  obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
  have ei : i.val = t.val := by rw [lift_eq hi]; simp
  have ei2 : i2.val = t.val := by rw [lift_eq hi2]; simp
  have ei3 : i3.val = t.val + 1 := by rw [add_ok hi3, ei2]; simp
  have ea : a.val = gv ks.off t.val := by
    rw [lift_eq ha]; simp only [U32.cast_Usize_val_eq]; rw [rd_at_eq hi1, ei]
  have eb : b.val = gv ks.off (t.val + 1) := by
    rw [lift_eq hb]; simp only [U32.cast_Usize_val_eq]; rw [rd_at_eq hi4, ei3]
  simp only [il]; rw [← ea, ← eb]
  split at h
  · exact (sub_ok h).1
  · rename_i hab
    rw [← ok_inj h]
    have : ¬ (a.val ≤ b.val) := by scalar_tac
    simp; omega

/-- `cmp_at` returned 1: the key of entry `i` is the query's bytes. -/
theorem kb_of_cmp_at {ix : index.SortedIndex} (h : IxOK ix) {i : Std.Usize} (hi : i.val < N ix)
    {s : alloc.vec.Vec Std.U8} {o n : Std.Usize} (hq : o.val + n.val ≤ s.length) (hq8 : 8 ≤ n.val)
    {q : Std.U64} (hf : index.fingerprint s o n = ok q) {r : Std.U8}
    (hr : index.SortedIndex.cmp_at ix i q s o n = ok r) (h1 : r = 1#u8) :
    kb ix i.val = vbytes s o.val n.val := by
  have e := cmp_at_eq h hi hq hq8 (fingerprint_eq hq hf) hr
  rw [h1] at e
  have e1 : cmpN (kview (kb ix i.val)) (kview (vbytes s o.val n.val)) = 1 := by rw [← e]; rfl
  exact kview_inj (by rw [h.kb_length hi]; exact h.key8 _ hi) (cmpN_eq_one.mp e1)

/-! ### `check_ents` -/

/-- Entry `i` of `ix` is item `e` of `ks` with the data `a`, `g`: it has data, the key bytes of
    item `e` (at least 8, in the buffer), and the attribute and tag addresses `a` and `g`. -/
structure EntOK (ix : index.SortedIndex) (i : Nat) (ks : build_index.Keys) (e : Nat)
    (a g : Std.U32) : Prop where
  key8 : 8 ≤ il ks.off e
  inb : gv ks.off e + il ks.off e ≤ ks.buf.length
  key : kb ix i = ib ks.buf ks.off e
  data : hasData ix i = true
  attrs : ix.attrs.val.getD i 0#u32 = a
  tags : ix.tags.val.getD i 0#u32 = g

theorem ent_ok_true {ix : index.SortedIndex} (h : IxOK ix) {i : Std.Usize} (hi : i.val < N ix)
    {ks : build_index.Keys} {e a g : Std.U32} (hr : build_index.ent_ok ix i ks e a g = ok true) :
    EntOK ix i.val ks e.val a g := by
  unfold build_index.ent_ok at hr
  try simp only at hr
  obtain ⟨o, ho, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨m, hm, hr⟩ := bind_eq_ok.mp hr
  have eo := item_off_eq ho
  have em := item_len_eq hm
  split at hr
  case isFalse => simp at hr
  rename_i h8
  split at hr
  case isFalse => simp at hr
  split at hr
  case isFalse => simp at hr
  rename_i hob
  obtain ⟨i3, hi3, hr⟩ := bind_eq_ok.mp hr
  split at hr
  case isFalse => simp at hr
  rename_i hmb
  obtain ⟨f, hf, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨c, hc, hr⟩ := bind_eq_ok.mp hr
  split at hr
  case isFalse => simp at hr
  rename_i hc1
  obtain ⟨b, hb, hr⟩ := bind_eq_ok.mp hr
  split at hr
  case isFalse => simp at hr
  rename_i hbt
  obtain ⟨a', ha, hr⟩ := bind_eq_ok.mp hr
  split at hr
  case isFalse => simp at hr
  rename_i hae
  obtain ⟨t, ht, hr⟩ := bind_eq_ok.mp hr
  have hte : t = g := by simpa using hr
  have ei3 := (sub_ok hi3).1
  have hq : o.val + m.val ≤ ks.buf.length := by
    have : m.val ≤ i3.val := by scalar_tac
    simp only [alloc.vec.Vec.length] at *; scalar_tac
  have h8' : 8 ≤ m.val := by scalar_tac
  have hkb := kb_of_cmp_at h hi hq h8' hf hc hc1
  refine ⟨by rw [← em]; exact h8', by rw [← eo, ← em]; exact hq, ?_, ?_, ?_, ?_⟩
  · rw [hkb]; show _ = vbytes ks.buf (gv ks.off e.val) (il ks.off e.val); rw [← eo, ← em]
  · rw [flag_at_eq hb] at hbt; exact hbt
  · obtain ⟨r', e', p⟩ := of_spec (rd_at_spec ix.attrs i)
    rw [ha] at e'; obtain rfl := ok_inj e'; rw [← p, hae]
  · obtain ⟨r', e', p⟩ := of_spec (rd_at_spec ix.tags i)
    rw [ht] at e'; obtain rfl := ok_inj e'; rw [← p, hte]

/-- The facts `check_ents` gives for entry `i`: with `e = ent[i]`, entry `i` is item `e` with the
    data `attrs[e]`, `tags[e]` when `e` is an entity, and has no data otherwise. -/
def EntRow (ix : index.SortedIndex) (ent : alloc.vec.Vec Std.U32) (ks : build_index.Keys)
    (attrs tags : alloc.vec.Vec Std.U32) (i : Nat) : Prop :=
  (∀ (he : gv ent i < attrs.length), EntOK ix i ks (gv ent i)
      (attrs.val[gv ent i]'(by scalar_tac)) (tags.val.getD (gv ent i) 0#u32)) ∧
  (attrs.length ≤ gv ent i → hasData ix i = false)

theorem check_ents_loop_true {ix : index.SortedIndex} (h : IxOK ix)
    (ent : alloc.vec.Vec Std.U32) (ks : build_index.Keys) (attrs tags : alloc.vec.Vec Std.U32)
    (n ne : Std.Usize) (hn : n.val = N ix) (hne : ne.val = attrs.length)
    (htl : tags.length = attrs.length) :
    ∀ ok1 i r, build_index.check_ents_loop ix.keys ix.starts ix.fps ix.has_data ix.attrs ix.tags
        ix.anc_start ix.ancs ent ks attrs tags n ne ok1 i = ok r → r = true →
      ok1 = true ∧ ∀ j, i.val ≤ j → j < N ix → EntRow ix ent ks attrs tags j := by
  refine build_index.check_ents_loop.fixpoint_induct ix.keys ix.starts ix.fps ix.has_data ix.attrs
    ix.tags ix.anc_start ix.ancs ent ks attrs tags n ne
    (fun f => ∀ ok1 i r, f ok1 i = ok r → r = true →
      ok1 = true ∧ ∀ j, i.val ≤ j → j < N ix → EntRow ix ent ks attrs tags j)
    (adm2 _) ?_
  intro f ih ok1 i r hr hrt
  beta_reduce at hr
  split at hr
  case isFalse =>
    rename_i hin
    obtain rfl := ok_inj hr
    exact ⟨hrt, fun j hij hj => by scalar_tac⟩
  rename_i hin
  split at hr
  case isFalse => obtain rfl := ok_inj hr; simp_all
  rename_i hok1
  refine ⟨hok1, ?_⟩
  obtain ⟨i1, hi1, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨e, he, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨ok2, hok2, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨i2, hi2, hr⟩ := bind_eq_ok.mp hr
  have ei2 := add_ok hi2
  have ee : e.val = gv ent i.val := by
    rw [lift_eq he]; simp only [U32.cast_Usize_val_eq]; exact (gv_of_idx hi1).2
  obtain ⟨hok2t, hrest⟩ := ih ok2 i2 r hr hrt
  intro j hij hj
  rcases Nat.eq_or_lt_of_le hij with hji | hlt
  · subst hji hok2t
    split at hok2
    · rename_i hlt'
      obtain ⟨e32, he32, hok⟩ := bind_eq_ok.mp hok2
      obtain ⟨av, hav, hok⟩ := bind_eq_ok.mp hok
      obtain ⟨tv, htv, hok⟩ := bind_eq_ok.mp hok
      obtain ⟨hal, havv⟩ := idx_eq hav
      obtain ⟨htl', htvv⟩ := idx_eq htv
      have hix : index.SortedIndex.mk ix.keys ix.starts ix.fps ix.has_data ix.attrs ix.tags
          ix.anc_start ix.ancs = ix := rfl
      rw [hix] at hok
      have he32' : e.val < 2^32 := by
        rw [lift_eq he]; simp only [U32.cast_Usize_val_eq]; scalar_tac
      have ee32 : e32.val = e.val := by
        rw [lift_eq he32]; simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
        exact Nat.mod_eq_of_lt he32'
      have hE := ent_ok_true h (by scalar_tac) hok
      refine ⟨fun hel => ?_, fun hge => ?_⟩
      · rw [ee32, ee] at hE
        have h1 : (attrs.val[gv ent i.val]'(by scalar_tac)) = av := by
          rw [← havv]; congr 1; omega
        have h2 : tags.val.getD (gv ent i.val) 0#u32 = tv := by
          rw [← htvv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac)]
          simp only [Option.getD_some]; congr 1; omega
        rw [h1, h2]; exact hE
      · scalar_tac
    · rename_i hge
      unfold build_index.no_data at hok2
      obtain ⟨b, hb, hok⟩ := bind_eq_ok.mp hok2
      have hbf : b = false := by simpa using hok
      refine ⟨fun hel => by scalar_tac, fun _ => ?_⟩
      rw [flag_at_eq hb] at hbf
      exact hbf
  · exact hrest j (by scalar_tac) hj

/-- `check_ents` returned `true`: `ent` has one element per entry, `tags` one per entity, and every
    entry satisfies `EntRow`. -/
theorem check_ents_true {ix : index.SortedIndex} (h : IxOK ix) {ent : alloc.vec.Vec Std.U32}
    {ks : build_index.Keys} {attrs tags : alloc.vec.Vec Std.U32}
    (hr : build_index.check_ents ix ent ks attrs tags = ok true) :
    ent.length = N ix ∧ tags.length = attrs.length ∧ ∀ j < N ix, EntRow ix ent ks attrs tags j := by
  unfold build_index.check_ents at hr
  dsimp only at hr
  split at hr
  · simp at hr
  rename_i hl
  split at hr
  · simp at hr
  rename_i htl
  have hl' : ent.length = N ix := by simp [N] at hl ⊢; scalar_tac
  have htl' : tags.length = attrs.length := by simp at htl ⊢; scalar_tac
  refine ⟨hl', htl', fun j hj => ?_⟩
  exact (check_ents_loop_true h ent ks attrs tags _ _ (by simp [N]) (by simp) htl' true 0#usize
    true hr rfl).2 j (by simp) hj

/-! ### `check_ids` -/

theorem check_ids_loop_true (ent item_id : alloc.vec.Vec Std.U32) (ne n : Std.Usize) :
    ∀ k r, build_index.check_ids_loop ent item_id ne n k = ok r → r = true →
      ∀ j, k.val ≤ j → j < ne.val → gv item_id j < n.val ∧ gv ent (gv item_id j) = j := by
  refine build_index.check_ids_loop.fixpoint_induct ent item_id ne n
    (fun f => ∀ k r, f k = ok r → r = true →
      ∀ j, k.val ≤ j → j < ne.val → gv item_id j < n.val ∧ gv ent (gv item_id j) = j)
    (adm_fun _) ?_
  intro f ih k r hr hrt j hkj hj
  beta_reduce at hr
  split at hr
  case isFalse => scalar_tac
  obtain ⟨i, hi, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨i1, hi1, hr⟩ := bind_eq_ok.mp hr
  split at hr
  · obtain rfl := ok_inj hr; simp at hrt
  rename_i hlt
  obtain ⟨i2, hi2, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨i3, hi3, hr⟩ := bind_eq_ok.mp hr
  split at hr
  · obtain rfl := ok_inj hr; simp at hrt
  rename_i heq
  obtain ⟨k1, hk1, hr⟩ := bind_eq_ok.mp hr
  have ek1 := add_ok hk1
  rcases Nat.eq_or_lt_of_le hkj with hjk | hlt'
  · subst hjk
    have e1 : i1.val = gv item_id k.val := by
      rw [lift_eq hi1]; simp only [U32.cast_Usize_val_eq]; exact rd_at_eq hi
    have e3 : i3.val = gv ent i1.val := by
      rw [lift_eq hi3]; simp only [U32.cast_Usize_val_eq]; exact rd_at_eq hi2
    have h3 : i3.val = k.val := by simpa using heq
    have hlt1 : i1.val < n.val := by clear * - hlt; scalar_tac
    refine ⟨by rw [← e1]; exact hlt1, ?_⟩
    rw [← e1, ← e3, h3]
  · exact ih k1 r hr hrt j (by scalar_tac) hj

/-- `check_ids` returned `true`: entity `k` is the entity `ent[item_id[k]]` of an entry. -/
theorem check_ids_true {ix : index.SortedIndex} {ent item_id : alloc.vec.Vec Std.U32} {ne : Std.Usize}
    (hr : build_index.check_ids ix ent item_id ne = ok true) :
    ∀ k < ne.val, gv item_id k < N ix ∧ gv ent (gv item_id k) = k := by
  unfold build_index.check_ids at hr
  intro k hk
  have := check_ids_loop_true ent item_id ne _ 0#usize true hr rfl k (by simp) hk
  simpa [N] using this

/-! ### `check_parents` -/

theorem u32max_val : build_index.U32MAX.val = 2^32 - 1 := by simp [build_index.U32MAX]

/-- `anc_find` on an entry of an index satisfying `IxOK`: is the query's key the key of an id of
    its ancestor run? -/
theorem anc_find_eq {ix : index.SortedIndex} (h : IxOK ix) {id : Std.U32} (hid : id.val < N ix)
    {s : alloc.vec.Vec Std.U8} {o n : Std.Usize} (hq : o.val + n.val ≤ s.length) (hq8 : 8 ≤ n.val)
    {b : Bool} (hb : index.SortedIndex.anc_find ix id s o n = ok b) :
    b = true ↔ ∃ j, ast ix id.val ≤ j ∧ j < ast ix (id.val + 1) ∧ kb ix (anc ix j) = vbytes s o.val n.val := by
  obtain ⟨b', e, p⟩ := of_spec (is_ancestor_spec ix h id hid s o n hq hq8)
  have e' : index.SortedIndex.Insts.Cedarx_kernelExecEntities.is_ancestor ix id s o n =
      index.SortedIndex.anc_find ix id s o n := rfl
  rw [e', hb] at e; obtain rfl := ok_inj e; exact p

/-- The facts `par_ok` gives for item `t`, a parent of an entity whose entry is `id`. -/
def ParRow (ix : index.SortedIndex) (ks : build_index.Keys) (item_id : alloc.vec.Vec Std.U32)
    (id t : Nat) : Prop :=
  8 ≤ il ks.off t ∧ gv item_id t < N ix ∧ kb ix (gv item_id t) = ib ks.buf ks.off t ∧
    ∃ j', ast ix id ≤ j' ∧ j' < ast ix (id + 1) ∧ kb ix (anc ix j') = ib ks.buf ks.off t

theorem par_ok_true {ix : index.SortedIndex} (h : IxOK ix) {ks : build_index.Keys}
    {item_id : alloc.vec.Vec Std.U32} {t id : Std.U32} (hid : id.val < N ix)
    (hr : build_index.par_ok ix ks item_id t id = ok true) : ParRow ix ks item_id id.val t.val := by
  unfold build_index.par_ok at hr
  try simp only at hr
  obtain ⟨o, ho, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨m, hm, hr⟩ := bind_eq_ok.mp hr
  have eo := item_off_eq ho
  have em := item_len_eq hm
  obtain ⟨i, hi, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨i1, hi1, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨q, hq, hr⟩ := bind_eq_ok.mp hr
  have ei : i.val = t.val := by rw [lift_eq hi]; simp
  have eq1 : q.val = gv item_id t.val := by
    rw [lift_eq hq]; simp only [U32.cast_Usize_val_eq]; rw [rd_at_eq hi1, ei]
  split at hr
  case isFalse => simp at hr
  rename_i h8
  split at hr
  case isFalse => simp at hr
  rename_i hob
  obtain ⟨i3, hi3, hr⟩ := bind_eq_ok.mp hr
  split at hr
  case isFalse => simp at hr
  rename_i hmb
  split at hr
  case isFalse => simp at hr
  rename_i hqn
  obtain ⟨f, hf, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨c, hc, hr⟩ := bind_eq_ok.mp hr
  split at hr
  case isFalse => simp at hr
  rename_i hc1
  have ei3 := (sub_ok hi3).1
  have hqb : o.val + m.val ≤ ks.buf.length := by
    have : m.val ≤ i3.val := by scalar_tac
    simp only [alloc.vec.Vec.length] at *; scalar_tac
  have h8' : 8 ≤ m.val := by scalar_tac
  have hqN : q.val < N ix := by simp only [N]; scalar_tac
  have hkb := kb_of_cmp_at h hqN hqb h8' hf hc hc1
  have hanc := (anc_find_eq h hid hqb h8' hr).mp rfl
  have hib : vbytes ks.buf o.val m.val = ib ks.buf ks.off t.val := by
    show _ = vbytes ks.buf (gv ks.off t.val) (il ks.off t.val); rw [← eo, ← em]
  refine ⟨by rw [← em]; exact h8', by rw [← eq1]; exact hqN, by rw [← eq1, hkb, hib], ?_⟩
  obtain ⟨j', h1, h2, h3⟩ := hanc
  exact ⟨j', h1, h2, h3.trans hib⟩

theorem parents_ok_loop_true {ix : index.SortedIndex} (h : IxOK ix) (ks : build_index.Keys)
    (item_id : alloc.vec.Vec Std.U32) (hi : Std.Usize) (id : Std.U32) (hid : id.val < N ix)
    (hhi : hi.val < 2^32) :
    ∀ ok1 t r, build_index.parents_ok_loop ix ks item_id hi id ok1 t = ok r → r = true →
      ok1 = true ∧ ∀ t', t.val ≤ t' → t' < hi.val → ParRow ix ks item_id id.val t' := by
  refine build_index.parents_ok_loop.fixpoint_induct ix ks item_id hi id
    (fun f => ∀ ok1 t r, f ok1 t = ok r → r = true →
      ok1 = true ∧ ∀ t', t.val ≤ t' → t' < hi.val → ParRow ix ks item_id id.val t')
    (adm2 _) ?_
  intro f ih ok1 t r hr hrt
  beta_reduce at hr
  split at hr
  case isFalse =>
    obtain rfl := ok_inj hr
    exact ⟨hrt, fun t' ht' ht'l => by scalar_tac⟩
  rename_i hthi
  split at hr
  case isFalse => obtain rfl := ok_inj hr; simp_all
  rename_i hok1
  refine ⟨hok1, ?_⟩
  obtain ⟨i, hi', hr⟩ := bind_eq_ok.mp hr
  obtain ⟨ok2, hok2, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨t1, ht1, hr⟩ := bind_eq_ok.mp hr
  have et1 := add_ok ht1
  obtain ⟨hok2t, hrest⟩ := ih ok2 t1 r hr hrt
  intro t' htt' ht'
  rcases Nat.eq_or_lt_of_le htt' with htt | hlt
  · subst htt hok2t
    have ei : i.val = t.val := by
      rw [lift_eq hi']; simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; scalar_tac
    have := par_ok_true h hid hok2
    rw [ei] at this; exact this
  · exact hrest t' (by scalar_tac) ht'

theorem parents_ok_true {ix : index.SortedIndex} (h : IxOK ix) {ks : build_index.Keys}
    {item_id : alloc.vec.Vec Std.U32} {lo hi : Std.Usize} {id : Std.U32} (hid : id.val < N ix)
    (hr : build_index.parents_ok ix ks item_id lo hi id = ok true) :
    ∀ t, lo.val ≤ t → t < hi.val → ParRow ix ks item_id id.val t := by
  unfold build_index.parents_ok at hr
  split at hr
  · simp at hr
  rename_i hhi
  have hhi' : hi.val < 2^32 := by
    have := u32max_val; simp only [gt_iff_lt, not_lt] at hhi; scalar_tac
  exact (parents_ok_loop_true h ks item_id hi id hid hhi' true lo true hr rfl).2

/-- The facts `check_parents` gives for entity `k`: each of its parents, the items
    `pst[k]..pst[k+1]`, satisfies `ParRow` with `id = item_id[k]`. -/
def PstRow (ix : index.SortedIndex) (ks : build_index.Keys) (item_id pst : alloc.vec.Vec Std.U32)
    (ne k : Nat) : Prop :=
  k < ne → ∀ t, gv pst k ≤ t → t < gv pst (k + 1) → ParRow ix ks item_id (gv item_id k) t

theorem check_parents_loop_true {ix : index.SortedIndex} (h : IxOK ix) (ks : build_index.Keys)
    (item_id pst : alloc.vec.Vec Std.U32) (ne : Std.Usize) (hpl : pst.length = ne.val + 1)
    (hids : ∀ k < ne.val, gv item_id k < N ix) :
    ∀ ok1 k r, build_index.check_parents_loop ix ks item_id pst ne ok1 k = ok r → r = true →
      ok1 = true ∧ ∀ k', k.val ≤ k' → PstRow ix ks item_id pst ne.val k' := by
  refine build_index.check_parents_loop.fixpoint_induct ix ks item_id pst ne
    (fun f => ∀ ok1 k r, f ok1 k = ok r → r = true →
      ok1 = true ∧ ∀ k', k.val ≤ k' → PstRow ix ks item_id pst ne.val k')
    (adm2 _) ?_
  intro f ih ok1 k r hr hrt
  beta_reduce at hr
  split at hr
  case isFalse =>
    obtain rfl := ok_inj hr
    exact ⟨hrt, fun k' hk' hk'l => by scalar_tac⟩
  rename_i hkn
  split at hr
  case isFalse => obtain rfl := ok_inj hr; simp_all
  rename_i hok1
  refine ⟨hok1, ?_⟩
  obtain ⟨i, hi, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨i1, hi1, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨i2, hi2, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨i3, hi3, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨i4, hi4, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨i5, hi5, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨ok2, hok2, hr⟩ := bind_eq_ok.mp hr
  have ek2 := add_ok hi2
  obtain ⟨hok2t, hrest⟩ := ih ok2 i2 r hr hrt
  intro k' hkk'
  rcases Nat.eq_or_lt_of_le hkk' with hkk | hlt
  · subst hkk hok2t
    intro hkl t ht1 ht2
    have e1 : i1.val = gv pst k.val := by
      rw [lift_eq hi1]; simp only [U32.cast_Usize_val_eq]; exact (gv_of_idx hi).2
    have e4 : i4.val = gv pst (k.val + 1) := by
      rw [lift_eq hi4]; simp only [U32.cast_Usize_val_eq]; rw [(gv_of_idx hi3).2, ek2]; simp
    have e5 : i5.val = gv item_id k.val := rd_at_eq hi5
    have hid : i5.val < N ix := by rw [e5]; exact hids _ (by scalar_tac)
    have := parents_ok_true h hid hok2 t (by rw [e1]; exact ht1) (by rw [e4]; exact ht2)
    rw [e5] at this; exact this
  · exact hrest k' (by scalar_tac)

/-- `check_parents` returned `true`: every entity satisfies `PstRow`. -/
theorem check_parents_true {ix : index.SortedIndex} (h : IxOK ix) {ks : build_index.Keys}
    {item_id pst : alloc.vec.Vec Std.U32} {ne : Std.Usize}
    (hids : ∀ k < ne.val, gv item_id k < N ix)
    (hr : build_index.check_parents ix ks item_id pst ne = ok true) :
    pst.length = ne.val + 1 ∧ ∀ k, PstRow ix ks item_id pst ne.val k := by
  unfold build_index.check_parents at hr
  dsimp only at hr
  split at hr
  · simp at hr
  rename_i h0
  obtain ⟨i2, hi2, hr⟩ := bind_eq_ok.mp hr
  split at hr
  · simp at hr
  rename_i hne
  have hpl : pst.length = ne.val + 1 := by
    have := (sub_ok hi2); simp only [alloc.vec.Vec.length] at *; scalar_tac
  refine ⟨hpl, fun k => ?_⟩
  exact (check_parents_loop_true h ks item_id pst ne hpl hids true 0#usize true hr rfl).2 k
    (by simp)

/-! ### The search (`visit_parents`, `search`) -/

section Search
variable (G : Nat → Prop) (me : Std.U32)

/-- Every id marked by `me` is in `G`. -/
def MarkOK (mark : alloc.vec.Vec Std.U32) : Prop := ∀ x < mark.length, gv mark x = me.val → G x

/-- Every id on the stack is below `n` and in `G`. -/
def StackOK (n : Nat) (stack : alloc.vec.Vec Std.U32) : Prop := ∀ p ∈ stack.val, p.val < n ∧ G p.val

/-- `mark'` is `mark` with some ids marked by `me`. -/
def MarkStep (mark mark' : alloc.vec.Vec Std.U32) : Prop :=
  mark'.length = mark.length ∧ ∀ x < mark.length, gv mark' x = gv mark x ∨ gv mark' x = me.val

theorem MarkStep.refl (mark : alloc.vec.Vec Std.U32) : MarkStep me mark mark :=
  ⟨rfl, fun _ _ => Or.inl rfl⟩

theorem MarkStep.trans {m1 m2 m3 : alloc.vec.Vec Std.U32} (h1 : MarkStep me m1 m2)
    (h2 : MarkStep me m2 m3) : MarkStep me m1 m3 := by
  refine ⟨h2.1.trans h1.1, fun x hx => ?_⟩
  rcases h2.2 x (by rw [h1.1]; exact hx) with e | e
  · rw [e]; exact h1.2 x hx
  · exact Or.inr e

end Search

theorem gv_set (v : alloc.vec.Vec Std.U32) (q : Std.Usize) (y : Std.U32) (x : Nat) :
    gv (alloc.vec.Vec.set v q y) x = if x = q.val ∧ q.val < v.length then y.val else gv v x := by
  simp only [gv, alloc.vec.Vec.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : q.val = x
  · subst h1
    by_cases h2 : q.val < v.length
    · have : q.val < v.val.length := by scalar_tac
      simp [this]
    · have : ¬ q.val < v.val.length := by scalar_tac
      simp [this]
  · have : ¬ (x = q.val ∧ q.val < v.length) := fun h => h1 h.1.symm
    simp [h1, this]

theorem visit_parents_loop_ok (G : Nat → Prop) (item_id : alloc.vec.Vec Std.U32) (me : Std.U32)
    (hi : Std.Usize) :
    ∀ mark stack anc t r, build_index.visit_parents_loop mark stack anc item_id me hi t = ok r →
      MarkOK G me mark → StackOK G mark.length stack →
      (∀ t', t.val ≤ t' → t' < hi.val → G (gv item_id t')) →
      MarkOK G me r.1 ∧ StackOK G mark.length r.2.1 ∧ MarkStep me mark r.1 := by
  refine build_index.visit_parents_loop.fixpoint_induct item_id me hi
    (fun f => ∀ mark stack anc t r, f mark stack anc t = ok r →
      MarkOK G me mark → StackOK G mark.length stack →
      (∀ t', t.val ≤ t' → t' < hi.val → G (gv item_id t')) →
      MarkOK G me r.1 ∧ StackOK G mark.length r.2.1 ∧ MarkStep me mark r.1)
    (adm4 _) ?_
  intro f ih mark stack anc t r hr hm hs hp
  beta_reduce at hr
  split at hr
  case isFalse => obtain rfl := ok_inj hr; exact ⟨hm, hs, MarkStep.refl me mark⟩
  rename_i ht
  obtain ⟨i, hi', hr⟩ := bind_eq_ok.mp hr
  obtain ⟨q, hq, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨⟨mark1, stack1, anc1⟩, h1, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨t1, ht1, hr⟩ := bind_eq_ok.mp hr
  have et1 := add_ok ht1
  have eq : q.val = gv item_id t.val := by
    rw [lift_eq hq]; simp only [U32.cast_Usize_val_eq]; exact rd_at_eq hi'
  have hGq : G q.val := by rw [eq]; exact hp t.val (le_refl _) (by scalar_tac)
  -- one step: mark `q` if it is in range and not marked by `me`
  have hstep : MarkOK G me mark1 ∧ StackOK G mark.length stack1 ∧ MarkStep me mark mark1 := by
    split at h1
    case isFalse => obtain ⟨⟩ := ok_inj h1; exact ⟨hm, hs, MarkStep.refl me mark⟩
    rename_i hql
    obtain ⟨i2, hi2, h1⟩ := bind_eq_ok.mp h1
    split at h1
    case isFalse => obtain ⟨⟩ := ok_inj h1; exact ⟨hm, hs, MarkStep.refl me mark⟩
    obtain ⟨⟨_, back⟩, hb, h1⟩ := bind_eq_ok.mp h1
    obtain ⟨hql', hback⟩ := idx_mut_ok hb
    simp only at hback
    obtain ⟨i3, hi3, h1⟩ := bind_eq_ok.mp h1
    obtain ⟨anc2, hanc2, h1⟩ := bind_eq_ok.mp h1
    obtain ⟨i4, hi4, h1⟩ := bind_eq_ok.mp h1
    obtain ⟨stack2, hstack2, h1⟩ := bind_eq_ok.mp h1
    obtain ⟨⟩ := ok_inj h1
    have hql2 : q.val < mark.length := by scalar_tac
    have ei4 : i4.val = q.val := by
      rw [lift_eq hi4]; simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
      have : q.val < 2^32 := by rw [eq]; simp only [gv]; scalar_tac
      omega
    have hlen : (alloc.vec.Vec.set mark q me).length = mark.length := by simp
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hxm
      rw [hback] at hxm hx
      rw [gv_set] at hxm
      split at hxm
      · rename_i hxq; rw [hxq.1]; exact hGq
      · exact hm x (by rw [hlen] at hx; exact hx) hxm
    · intro p hpm
      rw [(push_ok_len hstack2).1] at hpm
      simp only [List.mem_append, List.mem_singleton] at hpm
      rcases hpm with hpm | rfl
      · exact hs p hpm
      · rw [ei4]; exact ⟨hql2, hGq⟩
    · refine ⟨by rw [hback, hlen], fun x hx => ?_⟩
      rw [hback, gv_set]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
  obtain ⟨hm1, hs1, hst1⟩ := hstep
  have hl1 : mark1.length = mark.length := hst1.1
  obtain ⟨hm2, hs2, hst2⟩ := ih mark1 stack1 anc1 t1 r hr hm1 (by rw [hl1]; exact hs1)
    (fun t' h1 h2 => hp t' (by scalar_tac) h2)
  exact ⟨hm2, by rw [← hl1]; exact hs2, hst1.trans me hst2⟩

/-- `visit_parents` for entity `e`, when the ids `item_id[pst[e]..pst[e+1]]` are in `G`. -/
theorem visit_parents_ok (G : Nat → Prop) {mark stack anc item_id pst : alloc.vec.Vec Std.U32}
    {e : Std.Usize} {me : Std.U32} {r}
    (hr : build_index.visit_parents mark stack anc item_id pst e me = ok r)
    (hm : MarkOK G me mark) (hs : StackOK G mark.length stack)
    (hp : ∀ t, gv pst e.val ≤ t → t < gv pst (e.val + 1) → G (gv item_id t)) :
    MarkOK G me r.1 ∧ StackOK G mark.length r.2.1 ∧ MarkStep me mark r.1 := by
  unfold build_index.visit_parents at hr
  obtain ⟨i, hi, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨lo, hlo, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨i1, hi1, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨i2, hi2, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨hi', hhi, hr⟩ := bind_eq_ok.mp hr
  have elo : lo.val = gv pst e.val := by
    rw [lift_eq hlo]; simp only [U32.cast_Usize_val_eq]; exact rd_at_eq hi
  have ehi : hi'.val = gv pst (e.val + 1) := by
    rw [lift_eq hhi]; simp only [U32.cast_Usize_val_eq]; rw [rd_at_eq hi2, add_ok hi1]; simp
  exact visit_parents_loop_ok G item_id me hi' mark stack anc lo r hr hm hs
    (fun t h1 h2 => hp t (by omega) (by omega))

theorem search_loop_ok (G : Nat → Prop) (ent item_id pst : alloc.vec.Vec Std.U32) (ne : Std.Usize)
    (me : Std.U32) (L : Nat)
    (hc : ∀ p < L, G p → gv ent p < ne.val →
      ∀ t, gv pst (gv ent p) ≤ t → t < gv pst (gv ent p + 1) → G (gv item_id t)) :
    ∀ mark stack anc fuel r,
      build_index.search_loop mark stack anc ent item_id pst ne me fuel = ok r →
      mark.length = L → MarkOK G me mark → StackOK G L stack →
      MarkOK G me r.1 ∧ MarkStep me mark r.1 := by
  refine build_index.search_loop.fixpoint_induct ent item_id pst ne me
    (fun f => ∀ mark stack anc fuel r, f mark stack anc fuel = ok r →
      mark.length = L → MarkOK G me mark → StackOK G L stack →
      MarkOK G me r.1 ∧ MarkStep me mark r.1)
    (adm4 _) ?_
  intro f ih mark stack anc fuel r hr hL hm hs
  beta_reduce at hr
  dsimp only at hr
  split at hr
  case isFalse => obtain rfl := ok_inj hr; exact ⟨hm, MarkStep.refl me mark⟩
  split at hr
  case isFalse => obtain rfl := ok_inj hr; exact ⟨hm, MarkStep.refl me mark⟩
  obtain ⟨fuel1, -, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨top, htop, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨p, hp, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨stack1, hstack1, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨i2, hi2, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨i3, hi3, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨fe, hfe, hr⟩ := bind_eq_ok.mp hr
  -- the popped id is on the stack; the rest of the stack is a prefix
  obtain ⟨hpl, hpv⟩ := idx_eq hp
  have hpin : p ∈ stack.val := by rw [← hpv]; exact List.getElem_mem _
  obtain ⟨hpL, hGp⟩ := hs p hpin
  have hs1 : StackOK G L stack1 := by
    obtain ⟨v, ev, pv⟩ := of_spec (alloc.vec.Vec.truncate_spec alloc.alloc.Global stack top)
    rw [hstack1] at ev; obtain rfl := ok_inj ev
    intro x hx; rw [pv] at hx; exact hs x (List.mem_of_mem_take hx)
  have ei2 : i2.val = p.val := by rw [lift_eq hi2]; simp
  have efe : fe.val = gv ent p.val := by
    rw [lift_eq hfe]; simp only [U32.cast_Usize_val_eq]; rw [rd_at_eq hi3, ei2]
  split at hr
  · rename_i hfne
    obtain ⟨⟨mark1, stack2, anc1⟩, hv, hr⟩ := bind_eq_ok.mp hr
    obtain ⟨hm1, hs2, hst1⟩ := visit_parents_ok G hv hm (by rw [hL]; exact hs1)
      (fun t h1 h2 => hc p.val hpL hGp (by scalar_tac) t (by rw [← efe]; exact h1)
        (by rw [← efe]; exact h2))
    have hl1 : mark1.length = L := by rw [hst1.1, hL]
    obtain ⟨hm2, hst2⟩ := ih mark1 stack2 anc1 fuel1 r hr hl1 hm1 (by rw [← hL]; exact hs2)
    exact ⟨hm2, hst1.trans me hst2⟩
  · exact ih mark stack1 anc fuel1 r hr hL hm hs1

/-- `search` from entity `e` keeps the marks of `me` in `G`, when the parents of `e` are in `G`
    and `G` is closed under the parents of the entities of its ids (`hc`). -/
theorem search_ok (G : Nat → Prop) {mark stack anc ent item_id pst : alloc.vec.Vec Std.U32}
    {ne e : Std.Usize} {me : Std.U32} {r}
    (hr : build_index.search mark stack anc ent item_id pst ne e me = ok r)
    (hm : MarkOK G me mark)
    (hp : ∀ t, gv pst e.val ≤ t → t < gv pst (e.val + 1) → G (gv item_id t))
    (hc : ∀ p < mark.length, G p → gv ent p < ne.val →
      ∀ t, gv pst (gv ent p) ≤ t → t < gv pst (gv ent p + 1) → G (gv item_id t)) :
    MarkOK G me r.2.1 ∧ MarkStep me mark r.2.1 := by
  unfold build_index.search at hr
  obtain ⟨stack1, hstack1, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨⟨mark1, stack2, anc1⟩, hv, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨⟨mark2, stack3, anc2⟩, hl, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨⟩ := ok_inj hr
  have hs1 : StackOK G mark.length stack1 := by
    obtain ⟨v, ev, pv⟩ := of_spec (alloc.vec.Vec.clear_spec alloc.alloc.Global stack)
    rw [hstack1] at ev; obtain rfl := ok_inj ev
    intro x hx; rw [pv] at hx; simp at hx
  obtain ⟨hm1, hs2, hst1⟩ := visit_parents_ok G hv hm hs1 hp
  obtain ⟨hm2, hst2⟩ := search_loop_ok G ent item_id pst ne me mark.length hc mark1 stack2 anc1 _ _
    hl hst1.1 hm1 hs2
  exact ⟨hm2, hst1.trans me hst2⟩

/-! ### `append_run` -/

theorem append_run_loop_ok (run mark : alloc.vec.Vec Std.U32) (me : Std.U32) (m : Std.Usize) :
    ∀ ancs ok1 j r, build_index.append_run_loop ancs run mark me m ok1 j = ok r → r.1 = true →
      ok1 = true ∧ ∃ l, r.2.val = ancs.val ++ l ∧
        ∀ x ∈ l, x.val < mark.length ∧ gv mark x.val = me.val := by
  refine build_index.append_run_loop.fixpoint_induct run mark me m
    (fun f => ∀ ancs ok1 j r, f ancs ok1 j = ok r → r.1 = true →
      ok1 = true ∧ ∃ l, r.2.val = ancs.val ++ l ∧
        ∀ x ∈ l, x.val < mark.length ∧ gv mark x.val = me.val)
    (adm3 _) ?_
  intro f ih ancs ok1 j r hr hrt
  beta_reduce at hr
  split at hr
  case isFalse => obtain rfl := ok_inj hr; exact ⟨hrt, [], by simp, by simp⟩
  split at hr
  case isFalse => obtain rfl := ok_inj hr; simp_all
  rename_i _ hok1
  refine ⟨hok1, ?_⟩
  obtain ⟨x, hx, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨i, hi, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨⟨ancs1, ok2⟩, h1, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨j1, hj1, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨hok2, l, hl, hlp⟩ := ih ancs1 ok2 j1 r hr hrt
  split at h1
  case isFalse => obtain ⟨⟩ := ok_inj h1; simp at hok2
  rename_i hxl
  obtain ⟨i2, hi2, h1⟩ := bind_eq_ok.mp h1
  obtain ⟨i3, hi3, h1⟩ := bind_eq_ok.mp h1
  split at h1
  case isFalse => obtain ⟨⟩ := ok_inj h1; simp at hok2
  rename_i hme
  obtain ⟨ancs2, hancs2, h1⟩ := bind_eq_ok.mp h1
  obtain ⟨⟩ := ok_inj h1
  have ei : i.val = x.val := by rw [lift_eq hi]; simp
  have ei2 : i2.val = x.val := by rw [lift_eq hi2]; simp
  refine ⟨x :: l, ?_, ?_⟩
  · rw [hl, (push_ok_len hancs2).1]; simp
  · intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · refine ⟨by scalar_tac, ?_⟩
      rw [← ei2, ← (gv_of_idx hi3).2, hme]
    · exact hlp y hy

theorem append_run_ok {ancs run mark : alloc.vec.Vec Std.U32} {me : Std.U32} {r}
    (hr : build_index.append_run ancs run mark me = ok r) (hrt : r.1 = true) :
    ∃ l, r.2.val = ancs.val ++ l ∧ ∀ x ∈ l, x.val < mark.length ∧ gv mark x.val = me.val := by
  unfold build_index.append_run at hr
  exact (append_run_loop_ok run mark me _ ancs true 0#usize r hr hrt).2

/-! ### `closure` -/

section Closure
variable (Gd : Nat → Nat → Prop) (ent item_id pst : alloc.vec.Vec Std.U32) (ne : Nat)

/-- The parents of every entity `e` are in `Gd e`. -/
def H1 : Prop :=
  ∀ e < ne, ∀ t, gv pst e ≤ t → t < gv pst (e + 1) → Gd e (gv item_id t)

/-- `Gd e` is closed under the parents of the entities of its ids. -/
def H2 : Prop :=
  ∀ e < ne, ∀ p < ent.length, Gd e p → gv ent p < ne →
    ∀ t, gv pst (gv ent p) ≤ t → t < gv pst (gv ent p + 1) → Gd e (gv item_id t)

/-- The id `x` may be in the ancestor run of id `i`: `i` is an entity `e` and `x` is in `Gd e`. -/
def RunOK (i x : Nat) : Prop := x < ent.length ∧ gv ent i < ne ∧ Gd (gv ent i) x

/-- The runs of the ids below `i` (`ancs[as[i']..as[i'+1]]`, the last one up to the end of
    `ancs`) hold ids allowed by `RunOK`. -/
structure RunsInv (sa an : alloc.vec.Vec Std.U32) (i : Nat) : Prop where
  len : sa.length = i
  le_end : ∀ i' < i, gv sa i' ≤ an.length
  mono : ∀ i', i' + 1 < i → gv sa i' ≤ gv sa (i' + 1)
  ok : ∀ i' < i, ∀ j, gv sa i' ≤ j → j < an.length → (i' + 1 < i → j < gv sa (i' + 1)) →
    RunOK Gd ent ne i' (gv an j)

end Closure

theorem gv_push (v v' : alloc.vec.Vec Std.U32) (x : Std.U32) (h : v'.val = v.val ++ [x]) (k : Nat) :
    gv v' k = if k < v.length then gv v k else if k = v.length then x.val else 0 := by
  simp only [gv, h, List.getD_eq_getElem?_getD]
  by_cases h1 : k < v.length
  · have : k < v.val.length := by scalar_tac
    simp [List.getElem?_append_left this, h1]
  · by_cases h2 : k = v.length
    · have : k = v.val.length := by scalar_tac
      simp [this]
    · have : v.val.length + 1 ≤ k := by scalar_tac
      simp [List.getElem?_append_right (by omega : v.val.length ≤ k), h1, h2]
      rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem gv_append (v v' : alloc.vec.Vec Std.U32) (l : List Std.U32) (h : v'.val = v.val ++ l)
    (k : Nat) (hk : k < v.length) : gv v' k = gv v k := by
  simp only [gv, h, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by scalar_tac)]

theorem gv_append_mem (v v' : alloc.vec.Vec Std.U32) (l : List Std.U32) (h : v'.val = v.val ++ l)
    (k : Nat) (hk : v.length ≤ k) (hk' : k < v'.length) : ∃ x ∈ l, gv v' k = x.val := by
  have hl : v'.length = v.length + l.length := by
    simp only [alloc.vec.Vec.length, h, List.length_append]
  have hk2 : k - v.length < l.length := by omega
  refine ⟨l[k - v.length], List.getElem_mem _, ?_⟩
  have e : (v.val ++ l)[k]? = l[k - v.length]? := List.getElem?_append_right (by scalar_tac)
  simp only [gv, h, List.getD_eq_getElem?_getD, e, List.getElem?_eq_getElem hk2, Option.getD_some]

/-- `NONE`, the mark of no entity. -/
theorem none_val : build_index.NONE.val = 2^32 - 1 := by simp [build_index.NONE]

theorem closure_loop_ok (Gd : Nat → Nat → Prop) (ent item_id pst : alloc.vec.Vec Std.U32)
    (ne : Std.Usize) (ks : build_index.Keys) (n : Std.Usize) (hn : n.val = ent.length)
    (hn32 : n.val < 2^32 - 1)
    (h1 : H1 Gd item_id pst ne.val) (h2 : H2 Gd ent item_id pst ne.val) :
    ∀ sa an mark stack ok1 big i r,
      build_index.closure_loop ent item_id pst ne ks n sa an mark stack ok1 big i = ok r →
      r.2.2.1 = true → r.2.2.2 = false →
      ok1 = true ∧ big = false ∧
      (RunsInv Gd ent ne.val sa an i.val → i.val ≤ n.val → mark.length = n.val →
        (∀ x < n.val, gv mark x = build_index.NONE.val ∨ gv mark x < i.val) →
        RunsInv Gd ent ne.val r.1 r.2.1 n.val) := by
  refine build_index.closure_loop.fixpoint_induct ent item_id pst ne ks n
    (fun f => ∀ sa an mark stack ok1 big i r, f sa an mark stack ok1 big i = ok r →
      r.2.2.1 = true → r.2.2.2 = false →
      ok1 = true ∧ big = false ∧
      (RunsInv Gd ent ne.val sa an i.val → i.val ≤ n.val → mark.length = n.val →
        (∀ x < n.val, gv mark x = build_index.NONE.val ∨ gv mark x < i.val) →
        RunsInv Gd ent ne.val r.1 r.2.1 n.val))
    (adm7 _) ?_
  intro f ih sa an mark stack ok1 big i r hr hok hbig
  beta_reduce at hr
  split at hr
  case isFalse =>
    rename_i hin
    obtain rfl := ok_inj hr
    refine ⟨hok, hbig, fun hinv hi _ _ => ?_⟩
    have : i.val = n.val := by scalar_tac
    rw [← this]; exact hinv
  rename_i hin
  split at hr
  case isFalse => obtain rfl := ok_inj hr; simp_all
  rename_i hok1
  split at hr
  case isTrue => obtain rfl := ok_inj hr; simp_all
  rename_i hbig1
  refine ⟨hok1, by simpa using hbig1, ?_⟩
  intro hinv hi hml hmk
  obtain ⟨⟨sa1, an1, mark1, stack1, ok2, big1⟩, hst, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨i2, hi2, hr⟩ := bind_eq_ok.mp hr
  have ei2 := add_ok hi2
  obtain ⟨hok2, hbig2, hrec⟩ := ih sa1 an1 mark1 stack1 ok2 big1 i2 r hr hok hbig
  subst hok2 hbig2
  split at hst
  case isTrue => obtain ⟨⟩ := ok_inj hst
  rename_i hsmall
  have hsmall' : an.length ≤ 2^32 - 1 := by
    have := u32max_val; simp only [gt_iff_lt, not_lt] at hsmall; scalar_tac
  obtain ⟨i3, hi3, hst⟩ := bind_eq_ok.mp hst
  obtain ⟨sa2, hsa2, hst⟩ := bind_eq_ok.mp hst
  obtain ⟨i4, hi4, hst⟩ := bind_eq_ok.mp hst
  obtain ⟨e, he, hst⟩ := bind_eq_ok.mp hst
  obtain ⟨⟨v, v1, v2, b⟩, hv, hst⟩ := bind_eq_ok.mp hst
  have hst' := ok_inj hst
  simp only [Prod.mk.injEq] at hst'
  obtain ⟨e1, e2, e3, -, e5, -⟩ := hst'
  rw [← e1, ← e2, ← e3] at hrec
  subst e5
  have ei3 : i3.val = an.length := by
    rw [lift_eq hi3]; simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; scalar_tac
  have hsa2v := (push_ok_len hsa2).1
  have ee : e.val = gv ent i.val := by
    rw [lift_eq he]; simp only [U32.cast_Usize_val_eq]; exact (gv_of_idx hi4).2
  have hsa2_old : ∀ k < i.val, gv sa2 k = gv sa k := fun k hk => by
    rw [gv_push sa sa2 i3 hsa2v k, ite_eq_left (by rw [hinv.len]; exact hk)]
  have hsa2_new : gv sa2 i.val = an.length := by
    rw [gv_push sa sa2 i3 hsa2v i.val, ite_eq_right (by rw [hinv.len]; omega), ite_eq_left hinv.len.symm, ei3]
  have hsa2_len : sa2.length = i.val + 1 := by
    simp only [alloc.vec.Vec.length, hsa2v, List.length_append, List.length_singleton]
    have := hinv.len; simp only [alloc.vec.Vec.length] at this; omega
  -- the new state: `an1 = an ++ l` with every id of `l` allowed for `i`, `mark1` marks by `i`
  have hnew : ∃ l, v.val = an.val ++ l ∧ (∀ x ∈ l, RunOK Gd ent ne.val i.val x.val) ∧
      v1.length = n.val ∧ ∀ x < n.val, gv v1 x = build_index.NONE.val ∨ gv v1 x < i.val + 1 := by
    split at hv
    case isFalse =>
      have hv' := ok_inj hv
      simp only [Prod.mk.injEq] at hv'
      obtain ⟨f1, f2, -, -⟩ := hv'
      rw [← f1, ← f2]
      exact ⟨[], by simp, by simp, hml, fun x hx => by rcases hmk x hx with h | h <;> omega⟩
    rename_i hene
    obtain ⟨me, hme, hv⟩ := bind_eq_ok.mp hv
    obtain ⟨⟨b1, mark2, stack2, anc⟩, hs, hv⟩ := bind_eq_ok.mp hv
    obtain ⟨⟨v3, b2⟩, hb, hv⟩ := bind_eq_ok.mp hv
    have hv' := ok_inj hv
    simp only [Prod.mk.injEq] at hv'
    obtain ⟨f1, f2, -, f4⟩ := hv'
    rw [← f1, ← f2]
    have eme : me.val = i.val := by
      rw [lift_eq hme]; simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; scalar_tac
    have he' : gv ent i.val < ne.val := by rw [← ee]; scalar_tac
    -- the marks of `me = i` before the search: none
    have hm0 : MarkOK (Gd (gv ent i.val)) me mark := by
      intro x hx hxm
      rcases hmk x (by omega) with h | h
      · rw [none_val] at h; omega
      · omega
    obtain ⟨hm2, hst2⟩ := search_ok (Gd (gv ent i.val)) hs hm0
      (fun t h1' h2' => h1 _ he' t (by rw [← ee]; exact h1') (by rw [← ee]; exact h2'))
      (fun p hp hG hpe t h1' h2' => h2 _ he' p (by rw [← hn, ← hml]; exact hp) hG hpe t h1' h2')
    simp only at hm2 hst2
    split at hb
    case isFalse =>
      have hb' := ok_inj hb
      simp only [Prod.mk.injEq] at hb'
      rw [← hb'.2] at f4; simp at f4
    obtain ⟨run, hrun, hb⟩ := bind_eq_ok.mp hb
    obtain ⟨⟨ok3, an2⟩, ha, hb⟩ := bind_eq_ok.mp hb
    have hb' := ok_inj hb
    simp only [Prod.mk.injEq] at hb'
    obtain ⟨g1, g2⟩ := hb'
    rw [← g2] at f4
    obtain ⟨l, hl, hlp⟩ := append_run_ok ha f4
    rw [← g1]
    refine ⟨l, hl, fun x hx => ?_, by rw [hst2.1, hml], fun x hx => ?_⟩
    · obtain ⟨hxl, hxm⟩ := hlp x hx
      refine ⟨by rw [← hn, ← hml, ← hst2.1]; exact hxl, he', hm2 x.val hxl hxm⟩
    · rcases hst2.2 x (by rw [hml]; exact hx) with h | h
      · rw [h]; rcases hmk x hx with h' | h' <;> omega
      · rw [h, eme]; omega
  obtain ⟨l, hl, hlp, hml1, hmk1⟩ := hnew
  have hlen1 : v.length = an.length + l.length := by
    simp only [alloc.vec.Vec.length, hl, List.length_append]
  apply hrec _ (by scalar_tac) hml1 (fun x hx => by rw [ei2]; simpa using hmk1 x hx)
  have ei2' : i2.val = i.val + 1 := by rw [ei2]; simp
  rw [ei2']
  refine ⟨hsa2_len, fun i' hi' => ?_, fun i' hi' => ?_, fun i' hi' j hj1 hj2 hj3 => ?_⟩
  · rcases Nat.lt_or_ge i' i.val with h | h
    · rw [hsa2_old i' h]; exact le_trans (hinv.le_end i' h) (by omega)
    · have : i' = i.val := by omega
      rw [this, hsa2_new]; omega
  · rcases Nat.lt_or_ge (i' + 1) i.val with h | h
    · rw [hsa2_old i' (by omega), hsa2_old (i' + 1) h]; exact hinv.mono i' h
    · have : i' + 1 = i.val := by omega
      rw [hsa2_old i' (by omega), this, hsa2_new]; exact hinv.le_end i' (by omega)
  · rcases Nat.lt_or_ge i' i.val with h | h
    · -- an old run: `j` is below the start of the run of `i`, in the old part of `ancs`
      have hj3' := hj3 (by omega)
      have hjs : j < an.length := by
        rcases Nat.lt_or_ge (i' + 1) i.val with h' | h'
        · rw [hsa2_old (i' + 1) h'] at hj3'; exact lt_of_lt_of_le hj3' (hinv.le_end _ h')
        · have : i' + 1 = i.val := by omega
          rw [this, hsa2_new] at hj3'; exact hj3'
      rw [gv_append an v l hl j hjs]
      refine hinv.ok i' h j (by rw [← hsa2_old i' h]; exact hj1) hjs (fun h' => ?_)
      rw [← hsa2_old (i' + 1) h']; exact hj3'
    · have : i' = i.val := by omega
      subst this
      rw [hsa2_new] at hj1
      obtain ⟨x, hx, hxv⟩ := gv_append_mem an v l hl j hj1 hj2
      rw [hxv]; exact hlp x hx

/-- `closure` returned the runs `ancs[sa[i]..sa[i+1]]`: each id of the run of `i` is allowed by
    `RunOK` (`i` is an entity `e`, and the id is in `Gd e`), for any `Gd` closed under the
    parents (`H1`, `H2`). -/
theorem closure_ok (Gd : Nat → Nat → Prop) {ent item_id pst : alloc.vec.Vec Std.U32}
    {ne : Std.Usize} {ks : build_index.Keys} {sa an : alloc.vec.Vec Std.U32}
    (hr : build_index.closure ent item_id pst ne ks = ok (.Ok (sa, an)))
    (h1 : H1 Gd item_id pst ne.val) (h2 : H2 Gd ent item_id pst ne.val) :
    sa.length = ent.length + 1 ∧
      ∀ i < ent.length, ∀ j, gv sa i ≤ j → j < gv sa (i + 1) → RunOK Gd ent ne.val i (gv an j) := by
  unfold build_index.closure at hr
  dsimp only at hr
  split at hr
  · simp at hr
  rename_i hn
  have hn' : ent.length < 2^32 - 1 := by have := u32max_val; scalar_tac
  obtain ⟨i, hi, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨mark, hmark, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨⟨sa1, an1, ok1, big⟩, hl, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨hmv, hml⟩ : mark.val = List.replicate ent.length build_index.NONE ∧ mark.length = ent.length := by
    obtain ⟨m', e, p⟩ := of_spec (alloc.vec.from_elem_spec core.clone.CloneU32 build_index.NONE
      (alloc.vec.Vec.len ent) (by rfl))
    rw [hmark] at e; obtain rfl := ok_inj e
    simpa using p
  cases big
  case true => simp at hr
  cases ok1
  case false => simp at hr; split at hr <;> simp at hr
  have hbig : (false : Bool) = false := rfl
  have hok : (true : Bool) = true := rfl
  simp at hr
  split at hr
  · simp at hr
  rename_i hsmall
  obtain ⟨i3, hi3, hr⟩ := bind_eq_ok.mp hr
  obtain ⟨sa2, hsa2, hr⟩ := bind_eq_ok.mp hr
  have hr' := ok_inj hr
  simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hr'
  obtain ⟨e1, e2⟩ := hr'
  rw [← e1, ← e2]
  have hinv := (closure_loop_ok Gd ent item_id pst ne ks (alloc.vec.Vec.len ent) (by simp)
    (by simpa using hn') h1 h2 _ _ _ _ true false 0#usize _ hl (by simp) (by simp)).2.2
    ⟨by simp [alloc.vec.Vec.with_capacity], fun i' hi' => by simp at hi',
      fun i' hi' => by simp at hi', fun i' hi' => by simp at hi'⟩ (by simp) (by simpa using hml)
    (fun x hx => Or.inl (by
      have hx' : x < ent.val.length := by scalar_tac
      simp [gv, hmv, List.getD_eq_getElem?_getD, hx']))
  simp only at hinv
  have ei3 : i3.val = an1.length := by
    rw [lift_eq hi3]; simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
    have := u32max_val; simp only [not_lt] at hsmall; scalar_tac
  have hsav := (push_ok_len hsa2).1
  have hlen0 : sa1.length = ent.length := by simpa using hinv.len
  refine ⟨?_, fun i' hi' j hj1 hj2 => ?_⟩
  · simp only [alloc.vec.Vec.length, hsav, List.length_append, List.length_singleton]
    simp only [alloc.vec.Vec.length] at hlen0; omega
  · rw [gv_push sa1 sa2 i3 hsav i', ite_eq_left (by omega)] at hj1
    rw [gv_push sa1 sa2 i3 hsav (i' + 1)] at hj2
    have hlt : j < an1.length := by
      split at hj2
      · rename_i h'; exact lt_of_lt_of_le hj2 (hinv.le_end _ (by rw [hlen0] at h'; simpa using h'))
      · split at hj2
        · rw [ei3] at hj2; exact hj2
        · omega
    refine hinv.ok i' (by simpa using hi') j hj1 hlt (fun h' => ?_)
    rw [ite_eq_left (by rw [hlen0]; simpa using h')] at hj2; exact hj2

/-! ### `build_index` -/

/-- `flat_keys` returned the keys `ks`: their buffer and offsets are its arguments. -/
theorem flat_keys_ok {buf : alloc.vec.Vec Std.U8} {off : alloc.vec.Vec Std.U32}
    {ks : build_index.Keys} (h : build_index.flat_keys buf off = ok (.Ok ks)) :
    ks.buf = buf ∧ ks.off = off := by
  unfold build_index.flat_keys at h
  obtain ⟨ni, -, h⟩ := bind_eq_ok.mp h
  simp only at h
  split at h
  · simp at h
  obtain ⟨i2, -, h⟩ := bind_eq_ok.mp h
  split at h
  · simp at h
  split at h
  · simp at h
  obtain ⟨r, -, h⟩ := bind_eq_ok.mp h
  split at h
  · simp at h
  split at h
  · simp at h
  obtain ⟨fp, -, h⟩ := bind_eq_ok.mp h
  have e := ok_inj h
  simp only [core.result.Result.Ok.injEq] at e
  subst e
  exact ⟨rfl, rfl⟩

/-- What `build_index fe = ok (.Ok ix)` gives, with `ks` its keys and `ent`, `item_id` the
    vectors it computed: the invariant `IxOK`, the rows of the three checks, and the soundness of
    the ancestor runs for every `Gd` closed under the parents. -/
structure BuildFacts (fe : build_index.KEntities) (ix : index.SortedIndex)
    (ks : build_index.Keys) (ent item_id : alloc.vec.Vec Std.U32) : Prop where
  buf : ks.buf = fe.buf
  off : ks.off = fe.off
  ixok : IxOK ix
  ent_len : ent.length = N ix
  tags_len : fe.tags.length = fe.attrs.length
  ents : ∀ j < N ix, EntRow ix ent ks fe.attrs fe.tags j
  ids : ∀ k < fe.attrs.length, gv item_id k < N ix ∧ gv ent (gv item_id k) = k
  pst_len : fe.pst.length = fe.attrs.length + 1
  pars : ∀ k, PstRow ix ks item_id fe.pst fe.attrs.length k
  runs : ∀ Gd, H1 Gd item_id fe.pst fe.attrs.length → H2 Gd ent item_id fe.pst fe.attrs.length →
    ∀ i < N ix, ∀ j, ast ix i ≤ j → j < ast ix (i + 1) → RunOK Gd ent fe.attrs.length i (anc ix j)

theorem build_index_ok {fe : build_index.KEntities} {ix : index.SortedIndex}
    (h : build_index.build_index fe = ok (.Ok ix)) :
    ∃ ks ent item_id, BuildFacts fe ix ks ent item_id := by
  unfold build_index.build_index at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok.mp h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    obtain rfl := ok_inj hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  | Ok ks =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  obtain rfl := ok_inj hcf
  obtain ⟨hbuf, hoff⟩ := flat_keys_ok hr
  dsimp only at h
  split at h
  · simp at h
  obtain ⟨first, -, h⟩ := bind_eq_ok.mp h
  obtain ⟨r1, -, h⟩ := bind_eq_ok.mp h
  obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok.mp h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
    obtain rfl := ok_inj hcf1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  | Ok val1 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
  obtain rfl := ok_inj hcf1
  obtain ⟨item_id, rep, ent⟩ := val1
  dsimp only at h
  obtain ⟨r2, -, h⟩ := bind_eq_ok.mp h
  obtain ⟨cf2, hcf2, h⟩ := bind_eq_ok.mp h
  cases r2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
    obtain rfl := ok_inj hcf2
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  | Ok val2 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
  obtain rfl := ok_inj hcf2
  dsimp only at h
  obtain ⟨r3, hr3, h⟩ := bind_eq_ok.mp h
  obtain ⟨cf3, hcf3, h⟩ := bind_eq_ok.mp h
  cases r3 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
    obtain rfl := ok_inj hcf3
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  | Ok val3 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
  obtain rfl := ok_inj hcf3
  obtain ⟨sa, an⟩ := val3
  dsimp only at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
  split at h
  case isFalse => simp at h
  rename_i hbt
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
  split at h
  case isFalse => simp at h
  rename_i hb1t
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok.mp h
  split at h
  case isFalse => simp at h
  rename_i hb2t
  obtain ⟨b3, hb3, h⟩ := bind_eq_ok.mp h
  split at h
  case isFalse => simp at h
  rename_i hb3t
  have hix := ok_inj h
  simp only [core.result.Result.Ok.injEq] at hix
  subst hix hbt hb1t hb2t hb3t
  have hok := ixOK_of_check hb
  obtain ⟨hel, htl, hents⟩ := check_ents_true hok hb1
  have hids := check_ids_true hb2
  have hne : (alloc.vec.Vec.len fe.attrs).val = fe.attrs.length := by simp
  rw [hne] at hids
  obtain ⟨hpl, hpars⟩ := check_parents_true hok (fun k hk => (hids k (by rw [hne] at hk; exact hk)).1)
    hb3
  rw [hne] at hpl hpars
  refine ⟨ks, ent, item_id, hbuf, hoff, hok, hel, htl, hents, hids, hpl, hpars, ?_⟩
  intro Gd hh1 hh2 i hi j hj1 hj2
  rw [← hne] at hh1 hh2
  have hc := (closure_ok Gd hr3 hh1 hh2).2 i (by rw [hel]; exact hi) j hj1 hj2
  rw [hne] at hc
  exact hc

/-! ### The index of Cedar entities -/

/-- `fe` holds the Cedar entities `es`: entity `k` is `us[k]` of data `ds[k]`
    (`es.find? us[k] = some ds[k]`), every entity of `es` is some `us[k]`, the key bytes of item `k`
    are those of `us[k]`, its attribute and tag addresses are `addrs[k]` (the addresses
    `Pack.PackStore` returns for `ds[k]`), and its parents, the items `pst[k]..pst[k+1]`, are the
    key bytes of the ancestors of `ds[k]`: each parent key is the key of an ancestor, and each
    ancestor has its key among the parent keys. -/
structure KRel (fe : build_index.KEntities) (es : Entities) (ds : List EntityData)
    (addrs : List (Std.U32 × Std.U32)) (us : List EntityUID) : Prop where
  len_ds : ds.length = fe.attrs.length
  len_addrs : addrs.length = fe.attrs.length
  len_us : us.length = fe.attrs.length
  key : ∀ k (hk : k < fe.attrs.length), ib fe.buf fe.off k = ukb (us[k]'(by omega))
  find : ∀ k (hk : k < fe.attrs.length), es.find? (us[k]'(by omega)) = some (ds[k]'(by omega))
  all : ∀ u d, es.find? u = some d → u ∈ us
  attrs : ∀ k (hk : k < fe.attrs.length),
    (fe.attrs.val[k]'(by scalar_tac)) = (addrs[k]'(by omega)).1
  tags : ∀ k (hk : k < fe.attrs.length), fe.tags.val.getD k 0#u32 = (addrs[k]'(by omega)).2
  par_anc : ∀ k (hk : k < fe.attrs.length) t, gv fe.pst k ≤ t → t < gv fe.pst (k + 1) →
    ∃ u ∈ (ds[k]'(by omega)).ancestors, ib fe.buf fe.off t = ukb u
  anc_par : ∀ k (hk : k < fe.attrs.length) u, u ∈ (ds[k]'(by omega)).ancestors →
    ∃ t, gv fe.pst k ≤ t ∧ t < gv fe.pst (k + 1) ∧ ib fe.buf fe.off t = ukb u

/-- Key bytes of fewer than `2^32` bytes determine the UID (the length prefixes of `uid_key` are
    `u32`s). -/
theorem ukb_inj {u v : EntityUID} (hl : (ukb v).length < 2^32) (h : ukb u = ukb v) : u = v := by
  have hl' : (ukb u).length < 2^32 := by rw [h]; exact hl
  simp only [ukb, uidKeyBytes, List.length_append, le32_length] at hl hl'
  obtain ⟨e1, e2⟩ := uidKeyBytes_inj (by omega) (by omega) h
  have := encName_inj e1
  cases u; cases v; simp_all

theorem kb_length_lt (ix : index.SortedIndex) (i : Nat) : (kb ix i).length < 2^32 := by
  have h1 : (kb ix i).length ≤ klen ix i := by simp [kb, vbytes]
  have h2 : st ix (i + 1) < 2^32 := toU32_lt _
  simp only [klen] at h1; omega

/-- Two entries of an index satisfying `IxOK` with the same key bytes are the same entry. -/
theorem kb_inj {ix : index.SortedIndex} (h : IxOK ix) {i j : Nat} (hi : i < N ix) (hj : j < N ix)
    (e : kb ix i = kb ix j) : i = j := by
  rcases Nat.lt_trichotomy i j with hl | rfl | hl
  · exact absurd e (kview_ne (h.lt_of_lt hl hj))
  · rfl
  · exact absurd e.symm (kview_ne (h.lt_of_lt hl hi))

theorem EntRow.ok {ix : index.SortedIndex} {ent : alloc.vec.Vec Std.U32} {ks : build_index.Keys}
    {attrs tags : alloc.vec.Vec Std.U32} {i k : Nat} (h : EntRow ix ent ks attrs tags i)
    (hk : gv ent i = k) (hkl : k < attrs.length) :
    EntOK ix i ks k (attrs.val[k]'(by scalar_tac)) (tags.val.getD k 0#u32) := by
  subst hk; exact h.1 hkl

/-- On a `KEntities` that holds the Cedar entities `es` (`KRel`), with `es` transitively closed
    (Cedar's `Entities.Transitive`: the ancestors of an ancestor are ancestors), the index
    `build_index` returns satisfies the invariant `IxOK` and holds the entities `es` (`IndexSem`).
    Without transitivity the closure `build_index` computes can have more ancestors than `ds[k]`. -/
theorem build_index_sem {fe : build_index.KEntities} {ix : index.SortedIndex}
    {es : Entities} {ds : List EntityData} {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID}
    (h : build_index.build_index fe = ok (.Ok ix)) (hrel : KRel fe es ds addrs us)
    (htr : es.Transitive) : IxOK ix ∧ IndexSem ix es ds addrs := by
  obtain ⟨ks, ent, item_id, F⟩ := build_index_ok h
  have hok := F.ixok
  have hib : ∀ t, ib ks.buf ks.off t = ib fe.buf fe.off t := by intro t; rw [F.buf, F.off]
  -- the ids allowed in the run of entity `e`: the keys of the ancestors of `ds[e]`
  let Gd : Nat → Nat → Prop := fun e x =>
    ∃ (he : e < ds.length), ∃ u ∈ (ds[e]'he).ancestors, kb ix x = ukb u
  -- the parents of entity `f` are keys of ancestors of `ds[f]`
  have hpar : ∀ f (hf : f < fe.attrs.length), ∀ t, gv fe.pst f ≤ t → t < gv fe.pst (f + 1) →
      ∃ v ∈ (ds[f]'(by rw [hrel.len_ds]; exact hf)).ancestors, kb ix (gv item_id t) = ukb v := by
    intro f hf t ht1 ht2
    obtain ⟨-, -, hkb, -⟩ := F.pars f hf t ht1 ht2
    obtain ⟨v, hv, hvk⟩ := hrel.par_anc f hf t ht1 ht2
    exact ⟨v, hv, hkb.trans ((hib t).trans hvk)⟩
  have h1 : H1 Gd item_id fe.pst fe.attrs.length := by
    intro e he t ht1 ht2
    obtain ⟨v, hv, hk⟩ := hpar e he t ht1 ht2
    exact ⟨by rw [hrel.len_ds]; exact he, v, hv, hk⟩
  have h2 : H2 Gd ent item_id fe.pst fe.attrs.length := by
    intro e he p hp hG hpe t ht1 ht2
    obtain ⟨hed, u, hu, hku⟩ := hG
    have hE := (F.ents p (by rw [← F.ent_len]; exact hp)).ok rfl hpe
    have hkf : kb ix p = ukb (us[gv ent p]'(by rw [hrel.len_us]; exact hpe)) :=
      hE.key.trans ((hib _).trans (hrel.key _ hpe))
    have hu' : u = us[gv ent p]'(by rw [hrel.len_us]; exact hpe) :=
      ukb_inj (by rw [← hkf]; exact kb_length_lt ix p) (hku.symm.trans hkf)
    subst hu'
    have hsub := htr _ _ _ _ (hrel.find e he) (hrel.find _ hpe) hu
    obtain ⟨v, hv, hkv⟩ := hpar _ hpe t ht1 ht2
    exact ⟨hed, v, Cedar.Data.Set.mem_subset_mem hv hsub, hkv⟩
  refine ⟨hok, ⟨?_, ?_⟩⟩
  · -- every entity of `es` has an entry with data and its key
    intro u d hf
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hrel.all u d hf)
    have hk' : k < fe.attrs.length := by rw [← hrel.len_us]; exact hk
    obtain ⟨hi, he⟩ := F.ids k hk'
    have hE := (F.ents _ hi).ok he hk'
    exact ⟨gv item_id k, hi, hE.key.trans ((hib k).trans (hrel.key k hk')), hE.data⟩
  · -- an entry with data whose key is that of `u` is the entity `ds[k] = es[u]`
    intro i hi hd u hku
    have hrow := F.ents i hi
    have hkl : gv ent i < fe.attrs.length := by
      by_contra hc
      rw [hrow.2 (by omega)] at hd; exact absurd hd (by simp)
    have hE := hrow.ok rfl hkl
    have hkey : kb ix i = ukb (us[gv ent i]'(by rw [hrel.len_us]; exact hkl)) :=
      hE.key.trans ((hib _).trans (hrel.key _ hkl))
    have hu : u = us[gv ent i]'(by rw [hrel.len_us]; exact hkl) :=
      ukb_inj (by rw [← hkey]; exact kb_length_lt ix i) (hku.symm.trans hkey)
    subst hu
    refine ⟨gv ent i, by rw [hrel.len_ds]; exact hkl, by rw [hrel.len_addrs]; exact hkl,
      hrel.find _ hkl, hE.attrs.trans (hrel.attrs _ hkl), hE.tags.trans (hrel.tags _ hkl), ?_⟩
    -- the entry of entity `gv ent i` is `i`
    have hid : gv item_id (gv ent i) = i := by
      obtain ⟨hi', he'⟩ := F.ids _ hkl
      have hE' := (F.ents _ hi').ok he' hkl
      exact kb_inj hok hi' hi (hE'.key.trans hE.key.symm)
    intro u'
    constructor
    · intro hu'
      obtain ⟨t, ht1, ht2, hkp⟩ := hrel.anc_par _ hkl u' hu'
      obtain ⟨-, -, -, j', hj1, hj2, hj3⟩ := F.pars _ hkl t ht1 ht2
      rw [hid] at hj1 hj2
      exact ⟨j', hj1, hj2, hj3.trans ((hib t).trans hkp)⟩
    · rintro ⟨j, hj1, hj2, hj3⟩
      obtain ⟨hx, -, hed, u'', hu'', hk''⟩ := F.runs Gd h1 h2 i hi j hj1 hj2
      have : u' = u'' := ukb_inj (by rw [← hk'']; exact kb_length_lt ix _) (hj3.symm.trans hk'')
      subst this; exact hu''

/-- `Store::new` with the index `build_index` returns: the packed attributes and tags, and a
    `KEntities` that holds the transitively closed Cedar entities `es`, give the store hypothesis
    `StoreR` of the VM proofs. -/
theorem storeR_of_build (hplat : System.Platform.numBits = 64)
    {fe : build_index.KEntities} {ix : index.SortedIndex} {es : Entities}
    {ds : List EntityData} {us : List EntityUID} {st : alloc.vec.Vec Std.U32} {items} {bf stf addrs}
    (hp : Pack.PackStore 0#u32 (alloc.vec.Vec.new Std.U8) st items bf stf addrs)
    (hargs : List.Forall₂ Pack.EntArgs items ds)
    (h : build_index.build_index fe = ok (.Ok ix)) (hrel : KRel fe es ds addrs us)
    (htr : es.Transitive) (rq li wk : alloc.vec.Vec Std.U8) :
    StoreR (Mem.ofVecs bf rq li wk) EI ix es :=
  have hs := build_index_sem h hrel htr
  storeR_of_index hplat hp hargs hs.1 hs.2 rq li wk

end CedarxProofs.IndexBuild
