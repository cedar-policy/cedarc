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
import CedarcProofs.Total.WireSet
import CedarcProofs.Total.Tables
import CedarcProofs.Total.Clone

/-!
# Totality of the link types writer

`dedup_adj`, `sigs_bytes`, `push_all`, `link_types_entry` and `encode_link_types` (`wire.rs`):
when the Lean writer `encodeLinkTypes` returns bytes of at most `Usize.max` bytes, the Rust
writer on related operands returns `ok (.Ok _)`. The signatures of an entry are written once
each in the output (a duplicate is dropped but its bytes equal the one kept), so the size of
every signature is bounded by the size of the output.
-/
open Aeneas Aeneas.Std Result
open Cedarx Cedarx.Packed
namespace CedarcProofs

theorem dedup_adj_loop_total (xs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    ∀ (n : Nat) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Usize),
      xs.val.length - i.val = n → i.val ≤ xs.val.length → out.val.length ≤ i.val →
      ∃ r, cedarc_kernel.wire.dedup_adj_loop xs out i = ok r := by
  have hxl := vec_len_le xs
  intro n
  induction n with
  | zero =>
    intro out i hn hi ho
    rw [cedarc_kernel.wire.dedup_adj_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte]
    exact ⟨out, rfl⟩
  | succ m ih =>
    intro out i hn hi ho
    rw [cedarc_kernel.wire.dedup_adj_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    have hlt' : i.val < xs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
    rw [hi2, Std.bind_ok]
    by_cases hn2 : i2 < alloc.vec.Vec.len xs
    · have hn2' : i2.val < xs.val.length := by rw [usize_lt_len] at hn2; exact hn2
      simp only [hn2, ↓reduceIte]
      rw [index_ok _ _ hlt', Std.bind_ok, index_ok _ _ (by omega), Std.bind_ok]
      obtain ⟨c, hc, -⟩ := spec_ok_exists (bytes_eq_spec xs.val[i.val] xs.val[i2.val])
      rw [hc, Std.bind_ok]
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [clone_bytes_total, Std.bind_ok]
        obtain ⟨o1, ho1, eo1⟩ := push_ok out xs.val[i.val] (by omega)
        rw [ho1, Std.bind_ok]
        exact ih o1 i2 (by omega) (by omega) (by rw [eo1]; simp; omega)
      · simp only [↓reduceIte, Std.bind_ok]
        exact ih out i2 (by omega) (by omega) (by omega)
    · simp only [hn2, ↓reduceIte]
      rw [index_ok _ _ hlt', Std.bind_ok, clone_bytes_total, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out xs.val[i.val] (by omega)
      rw [ho1, Std.bind_ok]
      exact ih o1 i2 (by omega) (by omega) (by rw [eo1]; simp; omega)

theorem dedup_adj_total (xs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    ∃ r, cedarc_kernel.wire.dedup_adj xs = ok r := by
  unfold cedarc_kernel.wire.dedup_adj
  exact dedup_adj_loop_total xs _ _ 0#usize rfl (by simp) (by simp)

theorem mapM_get {α β : Type} (f : α → Except String β) : ∀ (l : List α) (bs : List β),
    l.mapM f = .ok bs → bs.length = l.length ∧
      ∀ j (hj : j < l.length), ∃ h : j < bs.length, f l[j] = .ok bs[j]
  | [], bs, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | a :: l, bs, h => by
    simp only [List.mapM_cons, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hfa : f a with
    | error e => simp [hfa] at h
    | ok b =>
      rw [hfa] at h
      cases hl : l.mapM f with
      | error e => simp [hl] at h
      | ok bs' =>
        rw [hl] at h
        simp only [Except.ok.injEq] at h; subst h
        obtain ⟨e1, e2⟩ := mapM_get f l bs' hl
        refine ⟨by simp [e1], fun j hj => ?_⟩
        cases j with
        | zero => exact ⟨by simp, by simpa using hfa⟩
        | succ j =>
          obtain ⟨hj', hf⟩ := e2 j (by simpa using hj)
          exact ⟨by simpa using hj', by simpa using hf⟩

theorem mem_dedupAdj : ∀ (l : List (List UInt8)) (x : List UInt8), x ∈ l → x ∈ (wire% dedupAdj) l
  | [], x, h => by simp at h
  | [a], x, h => by
    have d : (wire% dedupAdj) [a] = [a] := rfl
    rw [d]; exact h
  | a :: b :: r, x, h => by
    have d1 : (wire% dedupAdj) (a :: b :: r) =
        if a == b then (wire% dedupAdj) (b :: r) else a :: (wire% dedupAdj) (b :: r) := rfl
    rw [d1]
    by_cases hab : (a == b) = true
    · simp only [hab, ↓reduceIte]
      have e : a = b := by simpa using hab
      rcases List.mem_cons.mp h with rfl | hx
      · exact mem_dedupAdj (b :: r) _ (by simp [e])
      · exact mem_dedupAdj (b :: r) x hx
    · simp only [hab]
      rcases List.mem_cons.mp h with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dedupAdj (b :: r) x hx)

theorem foldl_pushBytes_size (l : List (List UInt8)) :
    ∀ b : ByteArray, (l.foldl (fun b x => pushBytes b ⟨x.toArray⟩) b).size =
      b.size + (l.map List.length).sum := by
  induction l with
  | nil => intro b; simp
  | cons x l ih =>
    intro b
    have hsz : (⟨x.toArray⟩ : ByteArray).size = x.length := by
      show x.toArray.size = x.length
      simp
    rw [List.foldl_cons, ih, size_pushBytes, hsz, List.map_cons, List.sum_cons]
    omega

theorem sigs_bytes_loop_total {sigs : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))}
    {sigs' : List (List String)}
    (hs : List.Forall₂ (fun (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) l => List.Forall₂ RStr v.val l)
      sigs.val sigs')
    (hb : ∀ j (hj : j < sigs'.length), ∃ y : ByteArray,
      sigs'[j].foldlM (wire% str) ByteArray.empty = .ok y ∧ y.size ≤ Usize.max) :
    ∀ (n : Nat) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Usize),
      sigs.val.length - i.val = n → i.val ≤ sigs.val.length → out.val.length ≤ i.val →
      ∃ r, cedarc_kernel.wire.sigs_bytes_loop sigs out i = ok (.Ok r) := by
  have hxl := vec_len_le sigs
  have hlen := hs.length_eq
  intro n
  induction n with
  | zero =>
    intro out i hn hi ho
    rw [cedarc_kernel.wire.sigs_bytes_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sigs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte]
    exact ⟨out, rfl⟩
  | succ m ih =>
    intro out i hn hi ho
    rw [cedarc_kernel.wire.sigs_bytes_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sigs := by rw [usize_lt_len]; omega
    have hlt' : i.val < sigs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨y, hy, hys⟩ := hb i.val (by omega)
    have hsi := hs.get hlt' (by omega)
    simp only [List.get_eq_getElem] at hsi
    rw [foldlM_foldE] at hy
    obtain ⟨r1, hr1⟩ := strs_body_total (b := alloc.vec.Vec.new Std.U8) (b' := ByteArray.empty)
      (by simp [RBytes, alloc.vec.Vec.new]) hsi hy hys
    simp only [hr1, Std.bind_ok]
    obtain ⟨o1, ho1, eo1⟩ := push_ok out r1 (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rw [ho1, Std.bind_ok, hi1, Std.bind_ok]
    exact ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega)

theorem sigs_bytes_total {sigs : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))}
    {sigs' : List (List String)}
    (hs : List.Forall₂ (fun (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) l => List.Forall₂ RStr v.val l)
      sigs.val sigs')
    (hb : ∀ j (hj : j < sigs'.length), ∃ y : ByteArray,
      sigs'[j].foldlM (wire% str) ByteArray.empty = .ok y ∧ y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.sigs_bytes sigs = ok (.Ok r) := by
  unfold cedarc_kernel.wire.sigs_bytes
  exact sigs_bytes_loop_total hs hb _ _ 0#usize rfl (by simp) (by simp)

theorem push_all_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {xs : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {xl : List (List UInt8)}
    (hx : List.Forall₂ RBL xs.val xl)
    (hy : (xl.foldl (fun b x => pushBytes b ⟨x.toArray⟩) b').size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.push_all b xs = ok r := by
  have := loop_total hx (fun b x => .ok (pushBytes b ⟨x.toArray⟩)) (by
      intro b x y h
      simp only [Except.ok.injEq] at h; subst h; rw [size_pushBytes]; omega)
    id (fun b i => cedarc_kernel.wire.push_all_loop xs b i) (by
      intro b i b' hi y z hb hy hz hzs
      rw [cedarc_kernel.wire.push_all_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; exact hi
      rw [ite_eq_left hlt, index_ok _ _ hi, Std.bind_ok]
      simp only [Except.ok.injEq] at hz; subst hz
      rw [size_pushBytes] at hzs
      have hbs := rbytes_size hb
      generalize xs.val[i.val] = xi at hy ⊢
      have hyl : xi.val.length = y.length := by
        have h2 := congrArg List.length hy
        simp only [List.length_map] at h2
        exact h2
      have hsz : (⟨y.toArray⟩ : ByteArray).size = y.length := by simp [ByteArray.size]
      obtain ⟨b1, hb1, -⟩ := spec_ok_exists (push_bytes_spec b xi (by omega))
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le xs; omega)
      refine ⟨b1, i1, rbytes_push_bytes hb (by simp only [RBytes]; exact hy) hb1, ei1, ?_⟩
      rw [hb1, Std.bind_ok, hi1, Std.bind_ok])
    (by
      intro b i hi
      rw [cedarc_kernel.wire.push_all_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
      simp only [this, ↓reduceIte]; rfl) b 0#usize b' _ hb (by simp)
      (by simpa using foldE_ok_foldl (fun b x => pushBytes b ⟨x.toArray⟩) xl b') hy
  obtain ⟨r, hr, -⟩ := this
  exact ⟨r, by unfold cedarc_kernel.wire.push_all; exact hr⟩

theorem bytes_le_leTot : (∀ x y, cedarc_kernel.wire.BytesLe.Insts.Cedarc_kernelSortLeVecU8.le () x y ⦃ _ => True ⦄) ∧
    (∀ x, cedarc_kernel.wire.BytesLe.Insts.Cedarc_kernelSortLeVecU8.dup () x ⦃ _ => True ⦄) := by
  constructor
  · intro x y
    simp only [cedarc_kernel.wire.BytesLe.Insts.Cedarc_kernelSortLeVecU8.le]
    unfold cedarc_kernel.wire.bytes_le
    exact bytes_le_loop_spec _ _ _
  · intro x
    simp only [cedarc_kernel.wire.BytesLe.Insts.Cedarc_kernelSortLeVecU8.dup]
    rw [clone_bytes_total, WP.spec_ok]; trivial

theorem link_types_entry_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {slots : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {sigs : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))}
    {e : List String × List (List String)} (he : RLTEntry (slots, sigs) e) {y : ByteArray}
    (h : ltStep b' e = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.link_types_entry b slots sigs = ok (.Ok r) := by
  obtain ⟨h1, h2⟩ := he
  simp only [ltStep] at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_ex h
  obtain ⟨bs, hbs, h⟩ := bind_ok_ex h
  obtain ⟨y2, hy2, h⟩ := bind_ok_ex h
  simp only [Except.ok.injEq] at h
  generalize hsd : (wire% dedupAdj) ((bs.map (·.data.toList)).mergeSort Wire.bytesLe) = sorted at hy2 h
  subst h
  have hsz := foldl_pushBytes_size sorted y2
  have g2 := (wire_u32_size hy2).2
  have g1 : y1.size + 4 = y2.size := by rw [g2, size_pushU32]
  have g0 := foldE_grows_art wire_str_grows _ _ _ hy1
  -- the slot ids
  obtain ⟨r1, hr1⟩ := strs_body_total hb h1 hy1 (by omega)
  obtain ⟨y1', he1, hr1'⟩ := strs_body_wrel hb h1 hr1
  rw [hy1] at he1
  simp only [Except.ok.injEq] at he1; subst he1
  -- the signatures
  obtain ⟨hlenbs, hget⟩ := mapM_get _ _ _ hbs
  obtain ⟨bsr, hbsr⟩ := sigs_bytes_total h2 (by
    intro j hj
    obtain ⟨hj', hf⟩ := hget j hj
    refine ⟨bs[j], hf, ?_⟩
    have hmem : bs[j].data.toList ∈ sorted := by
      rw [← hsd]
      apply mem_dedupAdj
      rw [List.mem_mergeSort]
      exact List.mem_map.mpr ⟨bs[j], List.getElem_mem hj', rfl⟩
    have h3 : bs[j].data.toList.length ≤ (sorted.map List.length).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    have h4 : bs[j].size = bs[j].data.toList.length := by rw [Array.length_toList]; rfl
    omega)
  obtain ⟨bs0, hbs0, ebs⟩ := sigs_bytes_rel h2 hbsr
  rw [hbs] at hbs0
  simp only [Except.ok.injEq] at hbs0; subst hbs0
  have ebl : List.Forall₂ RBL bsr.val (bs.map (·.data.toList)) := by
    rw [List.forall₂_map_right_iff]
    exact ebs.imp (fun a b hab => hab)
  obtain ⟨v, hv, -⟩ := spec_ok_exists (merge_sort_total cedarc_kernel.wire.BytesLe.Insts.Cedarc_kernelSortLeVecU8 () bytes_le_leTot.1 bytes_le_leTot.2 bsr)
  obtain ⟨sr, hsr⟩ := dedup_adj_total v
  have es := dedup_adj_rel (merge_sort_rel bytes_le_lerel ebl hv) hsr
  rw [hsd] at es
  have hl : (alloc.vec.Vec.len sr).val = sorted.length := by
    simp [alloc.vec.Vec.len, es.length_eq]
  obtain ⟨r2, hr2⟩ := wire_u32_total hr1' (n := alloc.vec.Vec.len sr) (by rw [hl]; exact hy2) (by omega)
  obtain ⟨_, he2, hr2'⟩ := u32_wrel hr1' hl hr2
  rw [hy2] at he2
  simp only [Except.ok.injEq] at he2; subst he2
  obtain ⟨r3, hr3⟩ := push_all_total hr2' es hy
  refine ⟨r3, ?_⟩
  unfold cedarc_kernel.wire.link_types_entry
  simp only [hr1, hbsr, hv, hsr, hr2, hr3, Std.bind_ok]

theorem ltStep_grows : Grows ltStep := by
  intro b e y h
  simp only [ltStep] at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_ex h
  obtain ⟨bs, hbs, h⟩ := bind_ok_ex h
  obtain ⟨y2, hy2, h⟩ := bind_ok_ex h
  simp only [Except.ok.injEq] at h
  generalize hsd : (wire% dedupAdj) ((bs.map (·.data.toList)).mergeSort Wire.bytesLe) = sorted at hy2 h
  subst h
  have hsz := foldl_pushBytes_size sorted y2
  have g2 := (wire_u32_size hy2).2
  have g1 : y1.size + 4 = y2.size := by rw [g2, size_pushU32]
  have g0 := foldE_grows_art wire_str_grows _ _ _ hy1
  omega

theorem encode_link_types_total
    {es : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8) ×
      alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))}
    {es' : List (List String × List (List String))} (he : List.Forall₂ RLTEntry es.val es')
    {y : ByteArray} (h : Wire.encodeLinkTypes es' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.encode_link_types es = ok (.Ok r) := by
  rw [encodeLinkTypes_eq] at h
  obtain ⟨v, hv, hf⟩ := bind_ok_ex h
  have hl : (alloc.vec.Vec.len es).val = es'.length := by simp [alloc.vec.Vec.len, he.length_eq]
  have hgy := foldE_grows_art ltStep_grows _ _ _ hf
  rw [← hl] at hv
  have hb0 : RBytes (alloc.vec.Vec.new Std.U8) ByteArray.empty := by simp [RBytes, alloc.vec.Vec.new]
  obtain ⟨r0, hr0⟩ := wire_u32_total hb0 hv (by omega)
  obtain ⟨_, he0, hr0'⟩ := u32_wrel hb0 rfl hr0
  rw [hv] at he0
  simp only [Except.ok.injEq] at he0; subst he0
  have := loop_total he ltStep ltStep_grows core.result.Result.Ok
    (fun b i => cedarc_kernel.wire.encode_link_types_loop es b i) (by
      intro b i b' hi y z hb hy hz hzs
      rw [cedarc_kernel.wire.encode_link_types_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len es := by rw [usize_lt_len]; exact hi
      rw [ite_eq_left hlt, index_ok _ _ hi, Std.bind_ok]
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le es; omega)
      generalize es.val[i.val] = x at hy ⊢
      obtain ⟨sl, sg⟩ := x
      obtain ⟨r1, hr1⟩ := link_types_entry_total hb hy hz hzs
      obtain ⟨_, he1, hr1'⟩ := link_types_entry_wrel hb hy hr1
      rw [hz] at he1
      simp only [Except.ok.injEq] at he1; subst he1
      refine ⟨r1, i1, hr1', ei1, ?_⟩
      change (do let r ← cedarc_kernel.wire.link_types_entry b sl sg; _) = _
      simp [hr1, hi1])
    (by
      intro b i hi
      rw [cedarc_kernel.wire.encode_link_types_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len es := by rw [usize_lt_len]; omega
      simp only [this, ↓reduceIte]) r0 0#usize v y hr0' (by simp) (by simpa using hf) hy
  obtain ⟨r, hr, -⟩ := this
  refine ⟨r, ?_⟩
  unfold cedarc_kernel.wire.encode_link_types
  simp only [hr0, hr, Std.bind_ok]

end CedarcProofs
