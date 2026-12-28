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

import CedarcProofs.Total.RelinkLinks

/-!
# Totality of the link types reader of `relink.rs`

The converse of `Relink.lean` for `extract_range`, `rd_sigs`, `rd_types_entry`,
`rd_types_entries` and `decode_link_types`.
-/
open Aeneas Aeneas.Std Result
open CommonProofs (usub_ok uadd_ok)
open Cedarx.Packed
open Cedarc Cedarc.Read Cedarc.Proof Cedarc.Schema

namespace CedarcProofs

theorem extract_range_ex (s : alloc.vec.Vec Std.U8) (p q : Usize) :
    ∃ r, cedarc_kernel.relink.extract_range s p q = ok r := by
  unfold cedarc_kernel.relink.extract_range
  dsimp only
  have hmax := vec_len_le s
  obtain ⟨stop, hstop, es⟩ : ∃ stop : Usize, (if q ≤ alloc.vec.Vec.len s then ok q else ok (alloc.vec.Vec.len s) :
      Std.Result Usize) = ok stop ∧ stop.val = min q.val s.val.length := by
    split
    · rename_i hq; rw [UScalar.le_equiv] at hq
      exact ⟨q, rfl, by simp at hq ⊢; omega⟩
    · rename_i hq; rw [UScalar.le_equiv] at hq
      exact ⟨alloc.vec.Vec.len s, rfl, by simp at hq ⊢; omega⟩
  simp only [hstop, Std.bind_ok]
  split
  · rename_i hp; rw [UScalar.lt_equiv] at hp
    obtain ⟨n, hn, en⟩ := usub_ex stop p (by omega)
    simp only [hn, Std.bind_ok]
    unfold cedarc_kernel.read.extract
    obtain ⟨r, hr, -⟩ := spec_ok_exists (extract_loop_spec s p n (by omega) (alloc.vec.Vec.new Std.U8)
      0#usize (by simp) (by simp))
    exact ⟨r, hr⟩
  · exact ⟨_, rfl⟩

theorem rd_sigs_loop_tot {s : alloc.vec.Vec Std.U8} {s' : ByteArray} (hs : RBytes s s') (k n : Usize) :
    ∀ (m : Nat) (sigs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Name)) prev prev' (q i : Usize)
      (y : List (List Cedar.Spec.EntityType)) q', n.val - i.val = m → ROpt RBL prev prev' →
      sigs.val.length ≤ i.val →
      ((rl% rdSigs) s' k.val m prev').run q.val = .ok (y, q') →
      ∃ x q'', cedarc_kernel.relink.rd_sigs_loop s k n sigs prev q i = ok (.Ok (x, q'')) := by
  intro m
  induction m with
  | zero =>
    intro sigs prev prev' q i y q' hm hp hl h
    rw [cedarc_kernel.relink.rd_sigs_loop.eq_1]
    split
    · rename_i hlt; have : i.val < n.val := hlt; omega
    · exact ⟨_, _, rfl⟩
  | succ m ih =>
    intro sigs prev prev' q i y q' hm hp hl h
    rw [cedarc_kernel.relink.rd_sigs_loop.eq_1]
    split
    swap
    · rename_i hlt; have : ¬ i.val < n.val := hlt; omega
    rename_i hlt
    have hlt' : i.val < n.val := hlt
    rl_unfold_at rdSigs at h
    obtain ⟨p0, q0, h0, hA⟩ := run_bind_ok_inv h
    obtain ⟨sig, q1, h1, hB⟩ := run_bind_ok_inv hA
    obtain ⟨q1x, q2, h2, hC⟩ := run_bind_ok_inv hB
    clear h hA hB
    rw [run_get] at h0
    simp only [Except.ok.injEq, Prod.mk.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    obtain ⟨sig', q1', hsig, hq1, rsig⟩ := items_tot_rel
      cedarc_kernel.relink.RdName.Insts.Cedarc_kernelReadRdName () ((sd% rdName) s') RName
      (rd_name_inst_tot hs) (rd_name_inst_rel hs) k h1
    rw [← hq1] at h2
    rw [run_get] at h2
    simp only [Except.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨cur, hcur⟩ := extract_range_ex s q q1'
    have rc := extract_range_ok hs hcur
    have hn := n.hBounds
    obtain ⟨sigs1, hs1, es1⟩ := push_ok sigs sig' (by scalar_tac)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by scalar_tac)
    cases prev with
    | none =>
      cases prev' with
      | some _ => exact absurd hp id
      | none =>
      obtain ⟨r, qr, hr, -⟩ := run_bind_ok_inv hC
      obtain ⟨x, q'', hx⟩ := ih sigs1 (some cur) (some _) q1' i1 r qr (by omega)
        (show ROpt RBL (some cur) (some _) from rc) (by rw [es1]; simp; omega) hr
      exact ⟨x, q'', by simp only [hsig, hcur, hs1, hi1, Std.bind_ok, Std.uncurry_apply_pair, hx]⟩
    | some pr =>
      cases prev' with
      | none => exact absurd hp id
      | some pr' =>
      simp only [ROpt] at hp
      obtain ⟨c, hc, -⟩ := spec_ok_exists (bytes_le_loop_spec cur pr 0#usize)
      have ec := bytes_le_loop_ok cur pr 0#usize c hc
      simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at ec
      rw [rc, hp] at ec
      by_cases hle : Wire.bytesLe (s'.extract q.val q1'.val).data.toList pr' = true
      · exfalso
        simp only [hle, ↓reduceIte] at hC
        exact throw_bind_run _ _ _ _ hC
      simp only [hle, Bool.false_eq_true, ↓reduceIte] at hC
      have hcf : c = false := by rw [ec]; simpa using hle
      obtain ⟨r, qr, hr, -⟩ := run_bind_ok_inv hC
      obtain ⟨x, q'', hx⟩ := ih sigs1 (some cur) (some _) q1' i1 r qr (by omega)
        (show ROpt RBL (some cur) (some _) from rc) (by rw [es1]; simp; omega) hr
      exact ⟨x, q'', by
        simp only [hsig, hcur, hc, hcf, hs1, hi1, Std.bind_ok, Std.uncurry_apply_pair, hx,
          Bool.false_eq_true, ↓reduceIte, cedarc_kernel.wire.bytes_le]⟩

theorem run'_inv {α : Type} {x : R α} {a : α} (h : x.run' 0 = .ok a) : ∃ q, x.run 0 = .ok (a, q) := by
  show ∃ q, x 0 = _
  simp only [StateT.run'] at h
  cases hr : x 0 with
  | error e => rw [hr] at h; simp [Functor.map, Except.map] at h
  | ok v =>
    obtain ⟨a', q0⟩ := v
    rw [hr] at h
    simp [Functor.map, Except.map] at h
    exact ⟨q0, by rw [h]⟩

theorem rd_types_entry_tot {s : alloc.vec.Vec Std.U8} {s' : ByteArray} (hs : RBytes s s')
    {t : cedarc_kernel.relink.RawTemplate} {t' : RawTemplate} (ht : RRawTemplate t t') :
    RdTot (cedarc_kernel.relink.rd_types_entry s t) ((rl% rdTypesEntry) s' t') := by
  intro p y q h
  rl_unfold_at rdTypesEntry at h
  obtain ⟨slots, q1, h1, hA⟩ := run_bind_ok_inv h
  obtain ⟨m, q2, h2, hB⟩ := run_bind_ok_inv hA
  obtain ⟨sigs, q3, h3, hC⟩ := run_bind_ok_inv hB
  clear h hA hB
  obtain ⟨-, -, hp, hr, -⟩ := ht
  obtain ⟨k, hk⟩ := slot_count_tot t.ptest t.rtest
  have ek := slot_count_ok hk
  rw [hp, hr] at ek
  obtain ⟨slots', q1', hsl, hq1, rsl⟩ := items_tot_rel cedarc_kernel.read.RdStr.Insts.Cedarc_kernelReadRdVecU8
    () (str s') RStr (rd_str_inst_tot hs) (rd_str_inst_rel hs) k (p := p) (by rw [ek]; exact h1)
  rw [← hq1] at h2
  obtain ⟨m', q2', hm, hq2, rm⟩ := u32_tot_rel hs h2
  rw [← hq2, ← rm, ← ek] at h3
  obtain ⟨x, q3', hx⟩ := rd_sigs_loop_tot hs k m' m'.val (alloc.vec.Vec.new _) none none q2' 0#usize sigs q3
    (by simp) trivial (by simp) h3
  unfold cedarc_kernel.relink.rd_types_entry
  exact ⟨_, _, by simp only [hk, Std.bind_ok, hsl, hm, Std.uncurry_apply_pair]; exact (by
    unfold cedarc_kernel.relink.rd_sigs; simp only [hx, Std.bind_ok, Std.uncurry_apply_pair]; rfl)⟩

theorem rd_types_entries_loop_tot {s : alloc.vec.Vec Std.U8} {s' : ByteArray} (hs : RBytes s s')
    {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts') :
    ∀ (m : Nat) es (q i : Usize) y q', ts.val.length - i.val = m → es.val.length ≤ i.val →
      ((ts'.drop i.val).mapM ((rl% rdTypesEntry) s')).run q.val = .ok (y, q') →
      ∃ x q'', cedarc_kernel.relink.rd_types_entries_loop s ts es q i = ok (.Ok (x, q'')) := by
  have hlen := ht.length_eq
  have hmax := vec_len_le ts
  intro m
  induction m with
  | zero =>
    intro es q i y q' hm hl h
    rw [cedarc_kernel.relink.rd_types_entries_loop.eq_1]
    split
    · rename_i hlt; rw [usize_lt_len] at hlt; omega
    · exact ⟨_, _, rfl⟩
  | succ m ih =>
    intro es q i y q' hm hl h
    rw [cedarc_kernel.relink.rd_types_entries_loop.eq_1]
    split
    swap
    · rename_i hlt; rw [usize_lt_len] at hlt; omega
    rename_i hlt
    rw [usize_lt_len] at hlt
    rw [List.drop_eq_getElem_cons (by omega), List.mapM_cons] at h
    obtain ⟨e, q1, h1, hA⟩ := run_bind_ok_inv h
    obtain ⟨es', q2, h2, hB⟩ := run_bind_ok_inv hA
    clear h hA
    have hrt := ht.get hlt (by omega)
    simp only [List.get_eq_getElem] at hrt
    obtain ⟨e', q1', he, hq1, re⟩ := tot_rel (rd_types_entry_tot hs hrt) (rd_types_entry_rel hs hrt) h1
    obtain ⟨es1, hes1, ees1⟩ := push_ok es e' (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    obtain ⟨x, q'', hx⟩ := ih es1 q1' i1 es' q2 (by omega) (by rw [ees1]; simp; omega)
      (by rw [hq1, ei1]; exact h2)
    exact ⟨x, q'', by
      simp only [index_ok ts i hlt, Std.bind_ok, he, Std.uncurry_apply_pair, hes1, hi1, hx]⟩

theorem decode_link_types_tot {s : alloc.vec.Vec Std.U8} {s' : ByteArray} (hs : RBytes s s')
    {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts') {es' : List (List Cedar.Spec.SlotID × List (List Cedar.Spec.EntityType))}
    (h : decodeLinkTypes s' ts' = .ok es') :
    ∃ es, cedarc_kernel.relink.decode_link_types s ts = ok (.Ok es) ∧
      List.Forall₂ RTypesEntry es.val es' := by
  have h' : ∃ q, ((do
      let nt ← u32 s'
      unless nt == ts'.length do throw s!"link types: {nt} entries for {ts'.length} templates"
      let es ← ts'.mapM ((rl% rdTypesEntry) s')
      atEnd s'
      pure es : R (List (List Cedar.Spec.SlotID × List (List Cedar.Spec.EntityType))))).run 0 = .ok (es', q) :=
    run'_inv h
  obtain ⟨q, hq⟩ := h'
  obtain ⟨nt, q1, h1, hA⟩ := run_bind_ok_inv hq
  by_cases hnt : (nt == ts'.length) = true
  swap
  · exfalso
    simp only [hnt, Bool.false_eq_true, ↓reduceIte] at hA
    exact throw_bind_run _ _ _ _ hA
  simp only [hnt, ↓reduceIte] at hA
  obtain ⟨es0, q2, h2, hB⟩ := run_bind_ok_inv hA
  obtain ⟨u, q3, h3, hC⟩ := run_bind_ok_inv hB
  clear hq hA hB
  obtain ⟨nt', q1', hnt1, hq1, rnt⟩ := u32_tot_rel hs (p := 0#usize) (by simpa using h1)
  have hnt' : nt' = alloc.vec.Vec.len ts := by
    apply UScalar.eq_of_val_eq
    rw [rnt, len_val, ht.length_eq]
    exact (by simpa using hnt)
  rw [← hq1] at h2
  obtain ⟨x, q2', hx⟩ := rd_types_entries_loop_tot hs ht ts.val.length (alloc.vec.Vec.new _) q1' 0#usize es0 q2
    (by simp) (by simp) (by simpa using h2)
  have hx' : cedarc_kernel.relink.rd_types_entries_loop s ts (alloc.vec.Vec.new _) q1' 0#usize =
      ok (.Ok (x, q2')) := hx
  obtain ⟨ys, zs, hz, hv, hf⟩ := rd_types_entries_loop_rel hs ht _ _ q1' 0#usize x q2' rfl hx'
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hz
  rw [h2] at hz
  simp only [Except.ok.injEq, Prod.mk.injEq] at hz
  obtain ⟨rfl, hq2⟩ := hz
  rw [hq2] at h3
  obtain ⟨u', q3', hu, hq3, -⟩ := tot_rel (at_end_tot hs) (read_at_end_rel hs) h3
  have hdec : cedarc_kernel.relink.decode_link_types s ts = ok (.Ok x) := by
    unfold cedarc_kernel.relink.decode_link_types
    have hx2 : cedarc_kernel.relink.rd_types_entries s ts q1' = ok (.Ok (x, q2')) := hx
    simp only [hnt1, hnt', ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair, hx2, hu]
  obtain ⟨es'', hes'', res''⟩ := decode_link_types_rel hs ht hdec
  rw [h] at hes''
  cases hes''
  exact ⟨x, hdec, res''⟩

end CedarcProofs
