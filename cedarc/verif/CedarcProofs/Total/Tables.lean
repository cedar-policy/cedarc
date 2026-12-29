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
import CedarcProofs.Total.SchemaWrite

/-!
# Totality of `tables_of`

The merge sort of `kernel/src/sort.rs` returns on any comparator that returns, and `action_order`
returns when the key of every action fits in a `Vec`. `tables_of_total` composes the compilation
(`compile_tables_total`) and the writers: the bounds they need on the node table and on the keys
of the actions follow from the bound on the bytes of `tablesOf`, since these bytes hold every
node and every action.
-/
open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx.Packed
namespace CedarcProofs
open cedarc_kernel

/-! ### Merge sort -/

section
variable {T L : Type} (inst : sort.Le L T) (le : L)
  (hle : ∀ x y, inst.le le x y ⦃ _ => True ⦄) (hdup : ∀ x, inst.dup le x ⦃ _ => True ⦄)
include hle hdup

theorem merge_loop0_total (xs ys : alloc.vec.Vec T) (hn : xs.val.length + ys.val.length ≤ Usize.max) :
    ∀ (out : alloc.vec.Vec T) (i j : Usize), i.val ≤ xs.val.length → j.val ≤ ys.val.length →
      out.val.length = i.val + j.val →
      sort.merge_loop0 inst le xs ys out i j ⦃ r => r.1.val.length = r.2.1.val + r.2.2.val ∧
        r.2.1.val ≤ xs.val.length ∧ r.2.2.val ≤ ys.val.length ⦄ := by
  intro out i j hi hj ho
  induction hm : (xs.val.length - i.val) + (ys.val.length - j.val) generalizing out i j with
  | zero =>
    rw [sort.merge_loop0.eq_1]
    split
    · dsimp only; split
      · rename_i h1 h2; rw [usize_lt_len] at h1 h2; omega
      · simp_all
    · simp_all
  | succ m ih =>
    rw [sort.merge_loop0.eq_1]
    split
    · rename_i h1; rw [usize_lt_len] at h1
      dsimp only; split
      · rename_i h2; rw [usize_lt_len] at h2
        rw [index_ok _ _ h1, Std.bind_ok, index_ok _ _ h2, Std.bind_ok]
        obtain ⟨b, hb, -⟩ := spec_ok_exists (hle xs.val[i.val] ys.val[j.val])
        rw [hb, Std.bind_ok]
        split
        · obtain ⟨t, ht, -⟩ := spec_ok_exists (hdup xs.val[i.val])
          obtain ⟨o1, ho1, eo1⟩ := push_ok out t (by omega)
          obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
          simp only [ht, ho1, hi1, Std.bind_ok]
          exact ih o1 i1 j (by omega) hj (by rw [eo1]; simp; omega) (by omega)
        · obtain ⟨t, ht, -⟩ := spec_ok_exists (hdup ys.val[j.val])
          obtain ⟨o1, ho1, eo1⟩ := push_ok out t (by omega)
          obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
          simp only [ht, ho1, hj1, Std.bind_ok]
          exact ih o1 i j1 hi (by omega) (by rw [eo1]; simp; omega) (by omega)
      · simp_all
    · simp_all

omit hle in
theorem merge_loop1_total (xs : alloc.vec.Vec T) :
    ∀ (out : alloc.vec.Vec T) (i : Usize), out.val.length + (xs.val.length - i.val) ≤ Usize.max →
      sort.merge_loop1 inst le xs out i ⦃ r => r.val.length = out.val.length + (xs.val.length - i.val) ⦄ := by
  intro out i hb
  have := vec_len_le xs
  induction hm : xs.val.length - i.val generalizing out i with
  | zero =>
    rw [sort.merge_loop1.eq_1]
    split
    · rename_i h1; rw [usize_lt_len] at h1; omega
    · simp
  | succ m ih =>
    rw [sort.merge_loop1.eq_1]
    split
    · rename_i h1; rw [usize_lt_len] at h1
      rw [index_ok _ _ h1, Std.bind_ok]
      obtain ⟨t, ht, -⟩ := spec_ok_exists (hdup xs.val[i.val])
      obtain ⟨o1, ho1, eo1⟩ := push_ok out t (by omega)
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      simp only [ht, ho1, hi1, Std.bind_ok]
      refine WP.spec_mono (ih o1 i1 (by rw [eo1]; simp; omega) (by omega)) ?_
      intro r hr; rw [hr, eo1]; simp; omega
    · rename_i h1; rw [usize_lt_len] at h1; omega

omit hle in
theorem merge_loop2_total (ys : alloc.vec.Vec T) :
    ∀ (out : alloc.vec.Vec T) (j : Usize), out.val.length + (ys.val.length - j.val) ≤ Usize.max →
      sort.merge_loop2 inst le ys out j ⦃ r => r.val.length = out.val.length + (ys.val.length - j.val) ⦄ := by
  intro out i hb
  have := vec_len_le ys
  induction hm : ys.val.length - i.val generalizing out i with
  | zero =>
    rw [sort.merge_loop2.eq_1]
    split
    · rename_i h1; rw [usize_lt_len] at h1; omega
    · simp
  | succ m ih =>
    rw [sort.merge_loop2.eq_1]
    split
    · rename_i h1; rw [usize_lt_len] at h1
      rw [index_ok _ _ h1, Std.bind_ok]
      obtain ⟨t, ht, -⟩ := spec_ok_exists (hdup ys.val[i.val])
      obtain ⟨o1, ho1, eo1⟩ := push_ok out t (by omega)
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      simp only [ht, ho1, hi1, Std.bind_ok]
      refine WP.spec_mono (ih o1 i1 (by rw [eo1]; simp; omega) (by omega)) ?_
      intro r hr; rw [hr, eo1]; simp; omega
    · rename_i h1; rw [usize_lt_len] at h1; omega

theorem merge_total (xs ys : alloc.vec.Vec T) (hn : xs.val.length + ys.val.length ≤ Usize.max) :
    sort.merge inst le xs ys ⦃ r => r.val.length = xs.val.length + ys.val.length ⦄ := by
  unfold sort.merge
  obtain ⟨⟨o, i, j⟩, h0, e0, ei, ej⟩ := spec_ok_exists
    (merge_loop0_total inst le hle hdup xs ys hn (alloc.vec.Vec.new _) 0#usize 0#usize (by simp) (by simp) (by simp))
  simp only at e0 ei ej
  obtain ⟨o1, h1, e1⟩ := spec_ok_exists (merge_loop1_total inst le hdup xs o i (by omega))
  obtain ⟨o2, h2, e2⟩ := spec_ok_exists (merge_loop2_total inst le hdup ys o1 j (by omega))
  simp only [h0, Std.bind_ok]
  show (do let out1 ← sort.merge_loop1 inst le xs o i; sort.merge_loop2 inst le ys out1 j) ⦃ _ ⦄
  simp only [h1, h2, Std.bind_ok, WP.spec_ok]
  omega

theorem sort_range_total (xs : alloc.vec.Vec T) :
    ∀ n (lo hi : Usize), hi.val - lo.val = n → lo.val ≤ hi.val → hi.val ≤ xs.val.length →
      sort.sort_range inst le xs lo hi ⦃ r => r.val.length = hi.val - lo.val ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo hi hn hlo hhi
    have hxl := vec_len_le xs
    rw [sort.sort_range.eq_1]
    obtain ⟨i, hi1, ei⟩ := spec_ok_exists (UScalar.sub_spec (x := hi) (y := lo) (by omega))
    rw [hi1, Std.bind_ok]
    split
    · rename_i hle1
      have : i.val ≤ 1 := by rw [UScalar.le_equiv] at hle1; simpa using hle1
      split
      · rename_i hlt
        have hlt' : lo.val < hi.val := (UScalar.lt_equiv lo hi).mp hlt
        rw [index_ok _ _ (by omega), Std.bind_ok]
        obtain ⟨t, ht, -⟩ := spec_ok_exists (hdup xs.val[lo.val])
        obtain ⟨o, ho, eo⟩ := push_ok (alloc.vec.Vec.new T) t (by simp; scalar_tac)
        simp only [ht, ho, Std.bind_ok, WP.spec_ok, eo]
        simp; omega
      · rename_i hlt
        have : ¬ lo.val < hi.val := fun h => hlt ((UScalar.lt_equiv lo hi).mpr h)
        simp; omega
    · rename_i hle1
      have hgt : 1 < i.val := by
        have : ¬ i.val ≤ 1 := fun h => hle1 ((UScalar.le_equiv _ _).mpr (by simpa using h))
        omega
      obtain ⟨i1, hd, ed⟩ := UScalar.div_spec i (y := 2#usize) (by simp)
      obtain ⟨i2, hs, es⟩ := spec_ok_exists (UScalar.sub_spec (x := i) (y := i1) (by simp at ed; omega))
      obtain ⟨mid, hmid, emid⟩ := spec_ok_exists (UScalar.add_spec (x := lo) (y := i2) (by simp at ed es; scalar_tac))
      simp at ed es emid
      obtain ⟨l, hl, el⟩ := spec_ok_exists (ih (mid.val - lo.val) (by omega) lo mid rfl (by omega) (by omega))
      obtain ⟨r, hr, er⟩ := spec_ok_exists (ih (hi.val - mid.val) (by omega) mid hi rfl (by omega) (by omega))
      simp only [hd, hs, hmid, hl, hr, Std.bind_ok]
      refine WP.spec_mono (merge_total inst le hle hdup l r (by omega)) ?_
      intro o ho; omega

theorem merge_sort_total (xs : alloc.vec.Vec T) :
    sort.merge_sort inst le xs ⦃ r => r.val.length = xs.val.length ⦄ := by
  unfold sort.merge_sort
  refine WP.spec_mono (sort_range_total inst le hle hdup xs _ 0#usize (alloc.vec.Vec.len xs) rfl
    (by simp) (by simp [alloc.vec.Vec.len])) ?_
  intro r hr; simpa [alloc.vec.Vec.len] using hr

end

/-! ### The order of the actions -/

theorem bytes_le_loop_spec (a b : alloc.vec.Vec Std.U8) (i : Usize) :
    wire.bytes_le_loop a b i ⦃ _ => True ⦄ := by
  induction hm : a.val.length - i.val generalizing i with
  | zero => rw [wire.bytes_le_loop.eq_1]; tot
  | succ k ih => rw [wire.bytes_le_loop.eq_1]; tot

theorem order_le_spec (o : schema_check.OrderLe) (x y : Usize) :
    schema_check.OrderLe.Insts.Cedarc_kernelSortLeUsize.le o x y ⦃ _ => True ⦄ := by
  have hk : ∀ i, ∃ v, schema_check.key_at o.ks o.empty i = ok v := by
    intro i
    unfold schema_check.key_at
    dsimp only
    split
    · rename_i h; rw [usize_lt_len] at h; exact ⟨_, index_ok _ _ h⟩
    · exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := hk x
  obtain ⟨v1, hv1⟩ := hk y
  unfold schema_check.OrderLe.Insts.Cedarc_kernelSortLeUsize.le schema_check.key_le wire.bytes_le
  simp only [hv, hv1, Std.bind_ok]
  split
  · simp
  · split
    · exact bytes_le_loop_spec _ _ _
    · simp

theorem range_loop_spec (n : Usize) (out : alloc.vec.Vec Usize) (i : Usize) (ho : out.val.length = i.val) :
    schema_check.range_loop n out i ⦃ _ => True ⦄ := by
  have := vec_len_le out
  induction hm : n.val - i.val generalizing out i with
  | zero =>
    rw [schema_check.range_loop.eq_1]
    split
    · rename_i h; have := (UScalar.lt_equiv i n).mp h; omega
    · simp
  | succ m ih =>
    rw [schema_check.range_loop.eq_1]
    split
    · rename_i h; have := (UScalar.lt_equiv i n).mp h
      obtain ⟨o1, ho1, eo1⟩ := push_ok out i (by scalar_tac)
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by scalar_tac)
      simp only [ho1, hi1, Std.bind_ok]
      exact ih o1 i1 (by rw [eo1]; simp; omega) (vec_len_le o1) (by omega)
    · simp

theorem uid_key_total {u : types.Uid} {u' : EntityUID} (hu : RUid u u')
    (hb : 8 + (encName u'.ty).toUTF8.size + u'.eid.toUTF8.size ≤ Usize.max) :
    ∃ r, assemble.uid_key u = ok r := by
  obtain ⟨c, hc⟩ := enc_name_total hu.1 (by omega)
  have hcl := size_of_rstr (enc_name_rel hu.1 hc)
  have hel := size_of_rstr hu.2
  unfold assemble.uid_key
  simp only [hc, Std.bind_ok, lift]
  obtain ⟨b1, hb1, e1⟩ := spec_ok_exists (push_u32_spec (alloc.vec.Vec.new Std.U8)
    (UScalar.cast .U32 (alloc.vec.Vec.len c)) (by simp; scalar_tac))
  simp only [vec_new_val, List.length_nil] at e1
  obtain ⟨b2, hb2, e2⟩ := spec_ok_exists (push_bytes_spec b1 c (by omega))
  obtain ⟨b3, hb3, e3⟩ := spec_ok_exists (push_u32_spec b2 (UScalar.cast .U32 (alloc.vec.Vec.len u.eid))
    (by omega))
  obtain ⟨b4, hb4, -⟩ := spec_ok_exists (push_bytes_spec b3 u.eid (by omega))
  exact ⟨b4, by simp [hb1, hb2, hb3, hb4]⟩

theorem action_keys_loop_total {acts : alloc.vec.Vec schema_tables.ActionEntry}
    {acts' : List Cedarc.Schema.ActionEntry} (ha : List.Forall₂ RActionEntry acts.val acts')
    (hb : ∀ a ∈ acts', 8 + (encName a.uid.ty).toUTF8.size + a.uid.eid.toUTF8.size ≤ Usize.max) :
    ∀ (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Usize), out.val.length = i.val →
      ∃ r, schema_check.action_keys_loop acts out i = ok r := by
  intro out i ho
  have hl := ha.length_eq
  have := vec_len_le acts
  induction hm : acts.val.length - i.val generalizing out i with
  | zero =>
    rw [schema_check.action_keys_loop.eq_1]
    split
    · rename_i h; rw [usize_lt_len] at h; omega
    · exact ⟨_, rfl⟩
  | succ m ih =>
    rw [schema_check.action_keys_loop.eq_1]
    split
    · rename_i h; rw [usize_lt_len] at h
      have hil : i.val < acts'.length := by omega
      rw [index_ok _ _ h, Std.bind_ok]
      have ea := ha.get h hil
      simp only [List.get_eq_getElem] at ea
      obtain ⟨k, hk⟩ := uid_key_total ea.1 (hb _ (List.getElem_mem hil))
      obtain ⟨o1, ho1, eo1⟩ := push_ok out k (by omega)
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      obtain ⟨r, hr⟩ := ih o1 i1 (by rw [eo1]; simp; omega) (by omega)
      exact ⟨r, by simp [hk, ho1, hi1, hr]⟩
    · rename_i h; rw [usize_lt_len] at h; omega

theorem action_order_total {acts : alloc.vec.Vec schema_tables.ActionEntry}
    {acts' : List Cedarc.Schema.ActionEntry} (ha : List.Forall₂ RActionEntry acts.val acts')
    (hb : ∀ a ∈ acts', 8 + (encName a.uid.ty).toUTF8.size + a.uid.eid.toUTF8.size ≤ Usize.max) :
    ∃ r, schema_check.action_order acts = ok r := by
  unfold schema_check.action_order
  obtain ⟨ks, hks⟩ := action_keys_loop_total ha hb (alloc.vec.Vec.new _) 0#usize (by simp)
  obtain ⟨rg, hrg, -⟩ := spec_ok_exists (range_loop_spec (alloc.vec.Vec.len acts) (alloc.vec.Vec.new _)
    0#usize (by simp))
  obtain ⟨r, hr, -⟩ := spec_ok_exists (merge_sort_total schema_check.OrderLe.Insts.Cedarc_kernelSortLeUsize
    { ks := ks, empty := alloc.vec.Vec.new Std.U8 } (fun x y => order_le_spec _ x y)
    (fun x => by simp [schema_check.OrderLe.Insts.Cedarc_kernelSortLeUsize.dup]) rg)
  exact ⟨r, by simp [schema_check.action_keys, hks, schema_check.range, hrg, hr]⟩

/-! ### The tables -/

theorem witems_mem {β : Type} {lw : ByteArray → β → Except String ByteArray} (hg : Grows lw) :
    ∀ (l : List β) b y, Cedarc.Schema.witems lw b l = .ok y → ∀ x ∈ l,
      ∃ b0 y0, lw b0 x = .ok y0 ∧ y0.size ≤ y.size
  | [], b, y, h, x, hx => by simp at hx
  | z :: l, b, y, h, x, hx => by
    simp only [Cedarc.Schema.witems, Bind.bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i v hv
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, v, hv, witems_grows hg l v y h⟩
      · exact witems_mem hg l v y h x hx

theorem witems_len {β : Type} {lw : ByteArray → β → Except String ByteArray}
    (h1 : ∀ b x y, lw b x = .ok y → b.size + 1 ≤ y.size) :
    ∀ (l : List β) b y, Cedarc.Schema.witems lw b l = .ok y → b.size + l.length ≤ y.size
  | [], b, y, h => by simp only [Cedarc.Schema.witems, Except.ok.injEq] at h; subst h; simp
  | z :: l, b, y, h => by
    simp only [Cedarc.Schema.witems, Bind.bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i v hv
      have := h1 _ _ _ hv
      have := witems_len h1 l v y h
      simp; omega

theorem wlist_items {β : Type} {lw : ByteArray → β → Except String ByteArray} {b y : ByteArray}
    {l : List β} (h : Cedarc.Schema.wlist b l lw = .ok y) :
    ∃ v, v.size = b.size + 4 ∧ Cedarc.Schema.witems lw v l = .ok y := by
  simp only [Cedarc.Schema.wlist] at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  exact ⟨v, wu32_size hv, h⟩

theorem wnode_fits {b y : ByteArray} {n : Cedarc.Schema.Node} (h : Cedarc.Schema.wnode b n = .ok y)
    (hy : y.size ≤ Usize.max) : NodeFits n := by
  cases n with
  | entity t e =>
    cases e with
    | any => trivial
    | oneOf l =>
      simp only [Cedarc.Schema.wnode] at h
      obtain ⟨v, -, h⟩ := bind_ok_ex h
      simp only [Cedarc.Schema.weids] at h
      obtain ⟨w, -, h⟩ := wlist_items h
      have := witems_len (fun b x y h => by rw [wstr_size h]; omega) l w y h
      simp only [NodeFits]; omega
  | _ => trivial

theorem wnode_adds {b y : ByteArray} {n : Cedarc.Schema.Node} (h : Cedarc.Schema.wnode b n = .ok y) :
    b.size + 1 ≤ y.size := by
  cases n <;> simp only [Cedarc.Schema.wnode] at h
  case entity t e =>
    obtain ⟨v, hv, h⟩ := bind_ok_ex h
    have := weids_grows _ _ _ h
    rw [wstr_size hv, size_pushU8] at this; omega
  case set i => rw [wu32_size h, size_pushU8]; omega
  case record fs => have := wlist_grows wfield_grows fs _ () y h; rw [size_pushU8] at this; omega
  all_goals (simp only [Except.ok.injEq] at h; subst h; rw [size_pushU8])

theorem waction_key {b y : ByteArray} {a : Cedarc.Schema.ActionEntry}
    (h : Cedarc.Schema.waction b a = .ok y) :
    8 + (encName a.uid.ty).toUTF8.size + a.uid.eid.toUTF8.size ≤ y.size := by
  have hg := waction_grows _ _ _ h
  unfold Cedarc.Schema.waction at h
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  unfold Cedarc.Schema.wuid at hv1
  obtain ⟨w, hw, hv1⟩ := bind_ok_ex hv1
  have e1 := wstr_size hw
  have e2 := wstr_size hv1
  obtain ⟨v2, hv2, h⟩ := bind_ok_ex h
  have g2 := wlist_grows wuid_grows _ _ () _ hv2
  obtain ⟨v3, hv3, h⟩ := bind_ok_ex h
  have g3 := wlist_grows wu32_grows _ _ () _ hv3
  obtain ⟨v4, hv4, h⟩ := bind_ok_ex h
  have g4 := wlist_grows wu32_grows _ _ () _ hv4
  have g5 := wu32_size h
  omega

theorem encode_tables_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {cs : schema_tables.CompiledSchema} {cs' : Cedarc.Schema.CompiledSchema}
    (hc : RCompiledSchema cs cs') {y : ByteArray} (h : Cedarc.Schema.encodeTables b' cs' = .ok y)
    (hy : y.size ≤ Usize.max) : ∃ r, schema_check.encode_tables b cs = ok (.Ok r) := by
  obtain ⟨h1, h2, h3⟩ := hc
  unfold Cedarc.Schema.encodeTables at h
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  obtain ⟨v2, hv2, h⟩ := bind_ok_ex h
  obtain ⟨v3, hv3, h⟩ := bind_ok_ex h
  have g2 := wlist_grows wentry_grows _ _ () _ hv2
  have g3 := wlist_grows waction_grows _ _ () _ hv3
  have g4 := wlist_grows wu32_grows _ _ () _ h
  unfold schema_check.encode_tables
  obtain ⟨r1, hr1⟩ := wlist_total wnode_wtot wnode_wr wnode_grows h1 hb hv1 (by omega)
  have hr1' := wrel_of_total (wlist_rel wnode_wr h1 hb hr1) hv1
  obtain ⟨r2, hr2⟩ := wlist_total wentry_wtot wentry_wr wentry_grows h2 hr1' hv2 (by omega)
  have hr2' := wrel_of_total (wlist_rel wentry_wr h2 hr1' hr2) hv2
  obtain ⟨r3, hr3⟩ := wlist_total waction_wtot waction_wr waction_grows h3 hr2' hv3 (by omega)
  have hr3' := wrel_of_total (wlist_rel waction_wr h3 hr2' hr3) hv3
  obtain ⟨w, -, hw⟩ := wlist_items hv3
  obtain ⟨ord, hord⟩ := action_order_total h3 (fun a ha => by
    obtain ⟨b0, y0, h0, hle⟩ := witems_mem waction_grows _ _ _ hw a ha
    have := waction_key h0; omega)
  have ho := action_order_rel h3 hord
  obtain ⟨r, hr⟩ := wlist_total wu32_wtot wu32_wr wu32_grows ho hr3' h hy
  exact ⟨r, by simp [hr1, hr2, hr3, hord, hr]⟩

/-- `tables_of s` returns the bytes of `tablesOf s'` when these fit in a `Vec`. -/
theorem tables_of_total {s : types.Schema} {s' : Schema} (hs : RSchema s s') {y : ByteArray}
    (h : Cedarc.Schema.tablesOf s' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, schema_check.tables_of s = ok (.Ok r) ∧ RBytes r y := by
  unfold Cedarc.Schema.tablesOf at h
  obtain ⟨cs', hc, h⟩ := bind_ok_ex h
  have hF : cs'.nodes.size ≤ Usize.max ∧ ∀ n ∈ cs'.nodes.toList, NodeFits n := by
    unfold Cedarc.Schema.encodeTables at h
    obtain ⟨v1, hv1, h'⟩ := bind_ok_ex h
    obtain ⟨v2, hv2, h'⟩ := bind_ok_ex h'
    have g := wlist_grows wentry_grows _ _ () _ hv2
    obtain ⟨v3, hv3, h'⟩ := bind_ok_ex h'
    have g3 := wlist_grows waction_grows _ _ () _ hv3
    have g4 := wlist_grows wu32_grows _ _ () _ h'
    obtain ⟨w, -, hw⟩ := wlist_items hv1
    have hl := witems_len (fun b x y h => wnode_adds h) _ _ _ hw
    refine ⟨by simp at hl; omega, fun n hn => ?_⟩
    obtain ⟨b0, y0, h0, hle⟩ := witems_mem wnode_grows _ _ _ hw n hn
    exact wnode_fits h0 (by omega)
  obtain ⟨cs, hcs⟩ := compile_tables_total hs hc hF
  obtain ⟨cs'', e, hrc⟩ := compile_tables_rel hs hcs
  rw [hc] at e; simp only [Except.ok.injEq] at e; subst e
  obtain ⟨r, hr⟩ := encode_tables_total (b := alloc.vec.Vec.new _) (b' := .empty)
    (by simp [RBytes]) hrc h hy
  exact ⟨r, by simp [schema_check.tables_of, hcs, hr],
    wrel_of_total (encode_tables_rel (by simp [RBytes]) hrc hr) h⟩

end CedarcProofs
