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

import CedarcProofs.TotalRelinkName

/-!
# Totality of the links section and the header of `relink.rs`

The converse of `Relink.lean` for `rd_row`, `rd_rows`, `rd_forbids`, `rd_links`, `header_links_ok`,
`rd_split` and `split_policy_set`: when the Lean reader returns, the kernel reader returns `Ok`.
-/
open Aeneas Aeneas.Std Result
open CommonProofs (usub_ok uadd_ok)
open Cedar.Spec
open Cedarx.Packed
open Cedarc Cedarc.Read Cedarc.Proof Cedarc.Schema

namespace CedarcProofs

theorem bytes_eq_true (a b : alloc.vec.Vec Std.U8) (h : a.val = b.val) :
    cedarc_kernel.eq.bytes_eq a b = ok true := by
  obtain ⟨r, hr, -⟩ := spec_ok_exists (bytes_eq_spec a b)
  rw [hr, (bytes_eq_ok a b r hr).mpr h]

theorem rd_row_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts') :
    RdTot (cedarc_kernel.relink.rd_row b ts) ((rl% rdRow) b' ts') := by
  intro p y q h
  rl_unfold_at rdRow at h
  obtain ⟨id, q1, h1, hA⟩ := run_bind_ok_inv h
  obtain ⟨i, q2, h2, hB⟩ := run_bind_ok_inv hA
  clear h hA
  obtain ⟨id', q1', hid, hq1, rid⟩ := str_tot_rel hb h1
  rw [← hq1] at h2
  obtain ⟨i', q2', hi, hq2, ri⟩ := u32_tot_rel hb h2
  rw [← hq2] at hB
  subst ri
  have hlen := ht.length_eq
  cases hts : ts'[i'.val]? with
  | none =>
    rw [hts] at hB
    simp [throw, throwThe, MonadExceptOf.throw] at hB
  | some t =>
    rw [hts] at hB
    simp only at hB
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hts
    obtain ⟨uids, q3, h3, hC⟩ := run_bind_ok_inv hB
    have hlt : i' < alloc.vec.Vec.len ts := by rw [usize_lt_len]; omega
    have hlt' : i'.val < ts.val.length := by omega
    have hrt := ht.get hlt' (by omega)
    simp only [List.get_eq_getElem] at hrt
    obtain ⟨-, -, hp, hr, -⟩ := hrt
    obtain ⟨k, hk⟩ := slot_count_tot ts.val[i'.val].ptest ts.val[i'.val].rtest
    have ek := slot_count_ok hk
    rw [hp, hr] at ek
    obtain ⟨us, q3', hus⟩ := items_tot cedarc_kernel.schema_decode.RdUid.Insts.Cedarc_kernelReadRdUid () b ((sd% rdUid) b') RUid (rd_uid_inst_tot hb)
      (rd_uid_inst_rel hb) k q2' uids q3 (by rw [ek]; exact h3)
    unfold cedarc_kernel.relink.rd_row
    exact ⟨_, _, by simp only [hid, hi, hlt, index_ok ts i' hlt', hk, hus, Std.bind_ok,
      Std.uncurry_apply_pair, ↓reduceIte]; rfl⟩

theorem rd_rows_loop_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts') (n : Usize) :
    ∀ (k : Nat) (out : alloc.vec.Vec cedarc_kernel.bytecode.PLink) (q0 i : Usize) y q,
      n.val - i.val = k → out.val.length = i.val →
      (items ((rl% rdRow) b' ts') k).run q0.val = .ok (y, q) →
      ∃ x q', cedarc_kernel.relink.rd_rows_loop b ts n out q0 i = ok (.Ok (x, q')) := by
  intro k
  induction k with
  | zero =>
    intro out q0 i y q hk ho h
    rw [cedarc_kernel.relink.rd_rows_loop.eq_1]
    split
    · rename_i hlt; have : i.val < n.val := hlt; omega
    · exact ⟨_, _, rfl⟩
  | succ k ih =>
    intro out q0 i y q hk ho h
    rw [cedarc_kernel.relink.rd_rows_loop.eq_1]
    split
    · rename_i hlt
      have hlt' : i.val < n.val := hlt
      simp only [items] at h
      obtain ⟨x1, q1, h1, hA⟩ := run_bind_ok_inv h
      obtain ⟨xs, q2, h2, hB⟩ := run_bind_ok_inv hA
      clear h hA
      obtain ⟨x, r1, hx, hq, rx⟩ := tot_rel (rd_row_tot hb ht) (rd_row_rel hb ht) h1
      obtain ⟨o1, ho1, eo1⟩ := push_ok out x (by have := n.hBounds; scalar_tac)
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by scalar_tac)
      obtain ⟨z, q', hz⟩ := ih o1 r1 i1 xs q2 (by omega) (by rw [eo1]; simp; omega)
        (by rw [hq]; exact h2)
      exact ⟨z, q', by simp only [hx, ho1, hi1, hz, Std.bind_ok, Std.uncurry_apply_pair]⟩
    · rename_i hlt; have : ¬ i.val < n.val := hlt; omega

theorem rd_rows_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts') (n : Usize) :
    RdTot (cedarc_kernel.relink.rd_rows b ts n) (items ((rl% rdRow) b' ts') n.val) := by
  intro p y q h
  exact rd_rows_loop_tot hb ht n n.val _ p 0#usize y q (by simp) (by simp) h

theorem rest_len_ex {b : alloc.vec.Vec Std.U8} (p : Usize) :
    ∃ n, cedarc_kernel.relink.rest_len b p = ok n := by
  unfold cedarc_kernel.relink.rest_len
  dsimp only
  split
  · obtain ⟨z, hz, -⟩ := usub_ex (alloc.vec.Vec.len b) p (by
      rename_i h; rw [UScalar.le_equiv] at h; simpa using h)
    exact ⟨z, by rw [hz]⟩
  · exact ⟨_, rfl⟩

/-- The forbids program of `rdLinks`. -/
def forbidsR (s : ByteArray) (kind : Kind) : R ByteArray :=
  match kind with
  | .full => do atEnd s; pure ByteArray.empty
  | .decision => do let p ← get; bytes s (s.size - p)

theorem rd_forbids_tot {s : alloc.vec.Vec Std.U8} {s' : ByteArray} (hs : RBytes s s')
    (kind : cedarc_kernel.bytecode.Kind) :
    RdTot (cedarc_kernel.relink.rd_forbids s kind) (forbidsR s' (absProgKind kind)) := by
  intro p y q h
  unfold cedarc_kernel.relink.rd_forbids
  cases kind with
  | Full =>
    simp only [forbidsR, absProgKind] at h
    obtain ⟨u, q1, h1, hA⟩ := run_bind_ok_inv h
    obtain ⟨u', q1', hu, hq, -⟩ := tot_rel (at_end_tot hs) (read_at_end_rel hs) h1
    exact ⟨alloc.vec.Vec.new Std.U8, q1', by simp only [hu, Std.bind_ok, Std.uncurry_apply_pair]⟩
  | Decision =>
    simp only [forbidsR, absProgKind] at h
    obtain ⟨p0, q0, h0, hA⟩ := run_bind_ok_inv h
    rw [run_get] at h0
    simp only [Except.ok.injEq, Prod.mk.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    obtain ⟨n, hn⟩ := rest_len_ex (b := s) p
    have en := rest_len_ok hs hn
    obtain ⟨x, q', hx, hq, rx⟩ := bytes_tot_rel hs (n := n) (p := p) (by rw [en]; exact hA)
    exact ⟨x, q', by simp only [hn, hx, Std.bind_ok]⟩

theorem rd_template_inst_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.relink.RdTemplate.Insts.Cedarc_kernelReadRdRawTemplate.rd () b)
      ((rl% rdTemplate) b') :=
  rd_template_tot hb

theorem items_tot_rel {T β : Type} {F : Type} (RdInst : cedarc_kernel.read.Rd F T) (f : F)
    {b : alloc.vec.Vec Std.U8} (Fl : R β) (Rl : T → β → Prop) (hf : RdTot (RdInst.rd f b) Fl)
    (hr : RdOk (RdInst.rd f b) Fl Rl) (n : Usize) {p : Usize} {y : List β} {q : Nat}
    (h : (items Fl n.val).run p.val = .ok (y, q)) :
    ∃ x q', cedarc_kernel.read.items RdInst f b n p = ok (.Ok (x, q')) ∧ q'.val = q ∧
      List.Forall₂ Rl x.val y :=
  tot_rel (items_tot RdInst f b Fl Rl hf hr n) (read_items_rel RdInst f b Fl Rl hr n) h

theorem rd_links_tot {s : alloc.vec.Vec Std.U8} {s' : ByteArray} (hs : RBytes s s')
    (kind : cedarc_kernel.bytecode.Kind) (np : Usize) :
    RdTot (cedarc_kernel.relink.rd_links s kind np) ((rl% rdLinks) s' (absProgKind kind) np.val) := by
  intro p y q h
  rl_unfold_at rdLinks at h
  obtain ⟨d, q1, h1, hA⟩ := run_bind_ok_inv h
  obtain ⟨nt, q2, h2, hB⟩ := run_bind_ok_inv hA
  clear h hA
  have hd : cedarc_kernel.wire.HASH_SIZE.val = Wire.hashSize := by
    simp [cedarc_kernel.wire.HASH_SIZE, Wire.hashSize]
  obtain ⟨d', q1', hd1, hq1, rd⟩ :=
    bytes_tot_rel hs (n := cedarc_kernel.wire.HASH_SIZE) (p := p) (by rw [hd]; exact h1)
  rw [← hq1] at h2
  obtain ⟨nt', q2', hnt, hq2, rnt⟩ := u32_tot_rel hs h2
  rw [← hq2] at hB
  by_cases hnt0 : nt = 0
  · exfalso
    simp only [hnt0, ↓reduceIte] at hB
    exact throw_bind_run _ _ _ _ hB
  simp only [hnt0, ↓reduceIte] at hB
  obtain ⟨ts, q3, h3, hC⟩ := run_bind_ok_inv hB
  obtain ⟨nl, q4, h4, hD⟩ := run_bind_ok_inv hC
  clear hB hC
  have hnt' : ¬ nt' = 0#usize := by
    intro e; apply hnt0; rw [← rnt, e]; rfl
  obtain ⟨ts', q3', hts, hq3, rts⟩ := items_tot_rel
    cedarc_kernel.relink.RdTemplate.Insts.Cedarc_kernelReadRdRawTemplate () ((rl% rdTemplate) s')
    RRawTemplate (rd_template_inst_tot hs) (rd_template_inst_rel hs) nt' (p := q2')
    (by rw [rnt]; exact h3)
  rw [← hq3] at h4
  obtain ⟨nl', q4', hnl, hq4, rnl⟩ := u32_tot_rel hs h4
  rw [← hq4] at hD
  by_cases hnl0 : nl > np.val
  · exfalso
    simp only [hnl0, ↓reduceIte] at hD
    exact throw_bind_run _ _ _ _ hD
  simp only [hnl0, ↓reduceIte] at hD
  obtain ⟨rows, q5, h5, hE⟩ := run_bind_ok_inv hD
  clear hD
  have hnl' : ¬ nl' > np := by
    rw [GT.gt, UScalar.lt_equiv]; omega
  obtain ⟨rs', q5', hrs, hq5, rrs⟩ := tot_rel (rd_rows_tot hs rts nl') (rd_rows_rel hs rts nl') (p := q4')
    (by rw [rnl]; exact h5)
  rw [← hq5] at hE
  have hnl' : ¬ nl' > np := by
    rw [GT.gt, UScalar.lt_equiv]; omega
  have fin : ∀ (fb' : alloc.vec.Vec Std.U8) (q6' : Usize),
      cedarc_kernel.relink.rd_forbids s kind q5' = ok (.Ok (fb', q6')) →
      ∃ x q', cedarc_kernel.relink.rd_links s kind np p = ok (.Ok (x, q')) := by
    intro fb' q6' hfb
    exact ⟨_, _, by
      unfold cedarc_kernel.relink.rd_links
      simp only [hd1, hnt, hnt', ↓reduceIte, hts, hnl, hnl', hrs, hfb, Std.bind_ok,
        Std.uncurry_apply_pair]; rfl⟩
  cases kind with
  | Full =>
    simp only [absProgKind] at hE
    obtain ⟨u, q6, h6, hF⟩ := run_bind_ok_inv hE
    have hf : (forbidsR s' (absProgKind .Full)).run q5'.val = .ok (ByteArray.empty, q6) := by
      simp only [forbidsR, absProgKind]; rw [run_bind_ok h6]; rfl
    obtain ⟨fb', q6', hfb⟩ := rd_forbids_tot hs .Full q5' _ _ hf
    exact fin fb' q6' hfb
  | Decision =>
    simp only [absProgKind] at hE
    obtain ⟨p0, q0, h0, hF⟩ := run_bind_ok_inv hE
    obtain ⟨fb, q6, h6, hF2⟩ := run_bind_ok_inv hF
    have hf : (forbidsR s' (absProgKind .Decision)).run q5'.val = .ok (fb, q6) := by
      simp only [forbidsR, absProgKind]; rw [run_bind_ok h0]; exact h6
    obtain ⟨fb', q6', hfb⟩ := rd_forbids_tot hs .Decision q5' _ _ hf
    exact fin fb' q6' hfb

theorem row_effect_ex (ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate)
    (r : cedarc_kernel.bytecode.PLink) : ∃ e, cedarc_kernel.relink.row_effect ts r = ok e := by
  unfold cedarc_kernel.relink.row_effect
  dsimp only
  split
  · rename_i hi
    rw [usize_lt_len] at hi
    simp only [index_ok ts r.tpl hi, Std.bind_ok]
    cases ts.val[r.tpl.val].effect <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem effect_eq_true {a c : cedarc_kernel.types.Effect} (h : absEffect a = absEffect c) :
    cedarc_kernel.relink.effect_eq a c = ok true := by
  cases a <;> cases c <;> simp_all [absEffect, cedarc_kernel.relink.effect_eq]

theorem header_loop_tot {v : alloc.vec.Vec cedarc_kernel.relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate v.val ts')
    {rows : alloc.vec.Vec cedarc_kernel.bytecode.PLink} {rows' : List PLink}
    (hr : List.Forall₂ RPLink rows.val rows')
    {P : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Effect)}
    {P' : List (PolicyID × Effect)} (hP : List.Forall₂ RHeader P.val P') (ns : Usize)
    (hns : ns.val + rows.val.length ≤ P.val.length)
    (hall : ∀ m (hm : m < rows'.length) (hm' : ns.val + m < P'.length),
      P'[ns.val + m] = ((rows'[m]).id, (rl% rowEffect) ts' rows'[m])) :
    ∀ (k : Nat) (j : Usize), rows.val.length - j.val = k → j.val ≤ rows.val.length →
      cedarc_kernel.relink.header_links_ok_loop P v rows ns true j = ok true := by
  have hlr := hr.length_eq
  have hlP := hP.length_eq
  have hmax := vec_len_le P
  intro k
  induction k with
  | zero =>
    intro j hk hj
    rw [cedarc_kernel.relink.header_links_ok_loop.eq_1]
    simp only [↓reduceIte]
    split
    · rename_i hjl; rw [usize_lt_len] at hjl; omega
    · rfl
  | succ k ih =>
    intro j hk hj
    rw [cedarc_kernel.relink.header_links_ok_loop.eq_1]
    simp only [↓reduceIte]
    have hjl : j.val < rows.val.length := by omega
    have hjl' : j < alloc.vec.Vec.len rows := by rw [usize_lt_len]; exact hjl
    simp only [hjl', ↓reduceIte, index_ok rows j hjl, Std.bind_ok]
    obtain ⟨e, he⟩ := row_effect_ex v (rows.val[j.val]'hjl)
    obtain ⟨i1, hi1, ei1⟩ := uadd_ex' ns j (by omega)
    have hi1' : i1.val < P.val.length := by omega
    have hrel : P'[i1.val]'(by omega) = (rows'[j.val].id, (rl% rowEffect) ts' rows'[j.val]) := by
      have := hall j.val (by omega) (by omega)
      simpa [ei1] using this
    have hPj := hP.get (i := i1.val) hi1' (by omega)
    have hRj := hr.get (i := j.val) hjl (by omega)
    simp only [List.get_eq_getElem] at hPj hRj
    rw [hrel] at hPj
    obtain ⟨hs1, hs2⟩ := hPj
    obtain ⟨v2, e2, hpr⟩ : ∃ v2 e2, P.val[i1.val] = (v2, e2) := ⟨_, _, rfl⟩
    rw [hpr] at hs1 hs2
    have hbe : v2.val = (rows.val[j.val]'hjl).id.val := (RStr_eq hs1 hRj.1).mpr rfl
    have hee := row_effect_ok ht hRj he
    obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
    have hef := effect_eq_true (a := e2) (c := e) (by rw [hs2, hee])
    have hbt := bytes_eq_true v2 (rows.val[j.val]'hjl).id hbe
    rw [he]
    simp only [Std.bind_ok, hi1, index_ok P i1 hi1', hpr, Std.uncurry_apply_pair, hbt,
      ↓reduceIte, hef, hj1]
    exact ih j1 (by omega) (by omega)

theorem nat_sub_ex (a c : Usize) : ∃ r, cedarc_kernel.relink.nat_sub a c = ok r ∧ r.val = a.val - c.val := by
  unfold cedarc_kernel.relink.nat_sub
  split
  · rename_i h
    rw [UScalar.le_equiv] at h
    obtain ⟨z, hz, ez⟩ := usub_ex a c h
    exact ⟨z, by simp only [hz], ez⟩
  · rename_i h
    rw [UScalar.le_equiv] at h
    exact ⟨0#usize, rfl, by simp; omega⟩

theorem header_links_ok_tot
    {P : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Effect)} {P' : List (PolicyID × Effect)}
    (hP : List.Forall₂ RHeader P.val P') {ls : cedarc_kernel.relink.RawLinks} {ls' : RawLinks}
    (hl : RRawLinks ls ls')
    (h : (P'.drop (P'.length - ls'.rows.length) ==
      ls'.rows.map (fun r => (r.id, (rl% rowEffect) ls'.templates r))) = true) :
    cedarc_kernel.relink.header_links_ok P ls = ok true := by
  obtain ⟨-, ht, hr, -⟩ := hl
  rw [beq_iff_eq] at h
  have hlP := hP.length_eq
  have hlr := hr.length_eq
  have hlen := congrArg List.length h
  simp only [List.length_drop, List.length_map] at hlen
  have hle : ls'.rows.length ≤ P'.length := by omega
  unfold cedarc_kernel.relink.header_links_ok
  obtain ⟨ns, hns, ens⟩ := nat_sub_ex (alloc.vec.Vec.len P) (alloc.vec.Vec.len ls.rows)
  have e1 : (alloc.vec.Vec.len P).val = P.val.length := by simp [len_val]
  have e2 : (alloc.vec.Vec.len ls.rows).val = ls.rows.val.length := by simp [len_val]
  obtain ⟨i3, hi3, ei3⟩ := usub_ex (alloc.vec.Vec.len P) ns (by omega)
  have hne : (i3 != alloc.vec.Vec.len ls.rows) = false := by
    rw [bne_eq_false_iff_eq]
    apply UScalar.eq_of_val_eq
    omega
  simp only [hns, Std.bind_ok, hi3, hne, Bool.false_eq_true, ↓reduceIte]
  refine header_loop_tot ht hr hP ns (by omega) ?_ ls.rows.val.length 0#usize (by simp) (by simp)
  intro m hm hm'
  have := List.ext_getElem_iff.mp h
  obtain ⟨-, hh⟩ := this
  have := hh m (by simp; omega) (by simp; omega)
  simp only [List.getElem_drop, List.getElem_map] at this
  have hidx : P'.length - ls'.rows.length + m = ns.val + m := by omega
  simpa [hidx] using this

theorem cepa_magic_ex : ∃ m, cedarc_kernel.relink.cepa_magic = ok m := by
  unfold cedarc_kernel.relink.cepa_magic
  have hm : 10 < Usize.max := by scalar_tac
  obtain ⟨m1, h1, e1⟩ := push_ok (alloc.vec.Vec.new Std.U8) 67#u8 (by simp; omega)
  obtain ⟨m2, h2, e2⟩ := push_ok m1 69#u8 (by simp [e1]; omega)
  obtain ⟨m3, h3, e3⟩ := push_ok m2 80#u8 (by simp [e1, e2]; omega)
  obtain ⟨m4, h4, -⟩ := push_ok m3 65#u8 (by simp [e1, e2, e3]; omega)
  exact ⟨m4, by simp only [h1, h2, h3, h4, Std.bind_ok]⟩

theorem lift_run'_inv {α : Type} {x : R α} {a : α} {p q : Nat}
    (h : (StateT.lift (x.run' 0) : R α).run p = .ok (a, q)) : ∃ q0, x.run 0 = .ok (a, q0) := by
  show ∃ q0, x 0 = _
  simp only [StateT.run, StateT.lift, StateT.run', Functor.map] at h
  cases hx : x 0 with
  | error e => rw [hx] at h; simp [Except.map] at h
  | ok v =>
    obtain ⟨a', q0⟩ := v
    rw [hx] at h
    simp [Except.map] at h
    exact ⟨q0, by rw [h.1]⟩

theorem rd_sections_tot_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') (n : Usize)
    {p : Usize} {y : List (UInt32 × ByteArray) × Option ByteArray} {q : Nat}
    (h : ((rl% rdSections) b' n.val 0).run p.val = .ok (y, q)) :
    ∃ x q', cedarc_kernel.relink.rd_sections b n p = ok (.Ok (x, q')) ∧ q'.val = q ∧
      ROpt RBytes x.2 y.2 := by
  obtain ⟨x, q', hx⟩ := rd_sections_tot hb n p y q h
  refine ⟨x, q', hx, ?_⟩
  obtain ⟨ss, ls⟩ := x
  have hx' : cedarc_kernel.relink.rd_sections_loop b n (alloc.vec.Vec.new _) none 0#usize p 0#usize
      = ok (.Ok ((ss, ls), q')) := hx
  obtain ⟨ys, l, zs, hr, -, -, hn, -⟩ := rd_sections_loop_rel hb n n.val _ none 0#usize p 0#usize ss ls q'
    (by simp) hx'
  simp only [show (0#usize : Usize).val = 0 from rfl] at hr
  rw [h] at hr
  simp only [Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨hy, hq⟩ := hr
  exact ⟨hq.symm, by rw [hy]; exact hn rfl⟩

theorem rd_split_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.relink.rd_split b) ((rl% rdSplit) b') := by
  intro p y q h
  rl_unfold_at rdSplit at h
  obtain ⟨m, q1, h1, hA⟩ := run_bind_ok_inv h
  clear h
  obtain ⟨m', q1', hm1, hq1, rm⟩ := bytes_tot_rel hb (n := 4#usize) (p := p) (by simpa using h1)
  by_cases hm : (m.data == "CEPA".toUTF8.data) = true
  · simp only [hm, ↓reduceIte] at hA
    obtain ⟨v, q2, h2, hB⟩ := run_bind_ok_inv hA
    clear hA
    rw [← hq1] at h2
    obtain ⟨v', q2', hv, hq2, rv⟩ := u32_tot_rel hb h2
    by_cases hver : (v == Wire.version.toNat) = true
    · simp only [hver, ↓reduceIte] at hB
      obtain ⟨hs, q3, h3, hC⟩ := run_bind_ok_inv hB
      obtain ⟨sid, q4, h4, hD⟩ := run_bind_ok_inv hC
      obtain ⟨pl, q5, h5, hE⟩ := run_bind_ok_inv hD
      obtain ⟨n, q6, h6, hF⟩ := run_bind_ok_inv hE
      obtain ⟨sec, q7, h7, hG⟩ := run_bind_ok_inv hF
      clear hB hC hD hE hF
      have hd : cedarc_kernel.wire.HASH_SIZE.val = Wire.hashSize := by
        simp [cedarc_kernel.wire.HASH_SIZE, Wire.hashSize]
      rw [← hq2] at h3
      obtain ⟨hs', q3', hh, hq3, rh⟩ := bytes_tot_rel hb (n := cedarc_kernel.wire.HASH_SIZE) (p := q2')
        (by rw [hd]; exact h3)
      rw [← hq3] at h4
      obtain ⟨sid', q4', hsi, hq4, rsi⟩ := bytes_tot_rel hb (n := cedarc_kernel.wire.HASH_SIZE) (p := q3')
        (by rw [hd]; exact h4)
      rw [← hq4] at h5
      obtain ⟨pl', q5', hpl, hq5, rpl⟩ := str_tot_rel hb h5
      rw [← hq5] at h6
      obtain ⟨n', q6', hn, hq6, rn⟩ := u32_tot_rel hb h6
      rw [← hq6, ← rn] at h7
      obtain ⟨sec', q7', hsec, hq7, rsec⟩ := rd_sections_tot_rel hb n' h7
      rw [← hq7] at hG
      obtain ⟨ss, lsec⟩ := sec'
      cases hsl : sec.2 with
      | none =>
        exfalso
        simp only [hsl] at hG
        simp [throw, throwThe, MonadExceptOf.throw] at hG
      | some ls =>
        simp only [hsl] at hG rsec
        cases hlr : lsec with
        | none => rw [hlr] at rsec; exact absurd rsec id
        | some ls_r =>
        rw [hlr] at rsec
        simp only [ROpt] at rsec
        obtain ⟨np, q8, h8, hH⟩ := run_bind_ok_inv hG
        obtain ⟨pol, q9, h9, hI⟩ := run_bind_ok_inv hH
        obtain ⟨kind, q10, h10, hJ⟩ := run_bind_ok_inv hI
        obtain ⟨p0, q0, h11, hK⟩ := run_bind_ok_inv hJ
        obtain ⟨prog, q11, h12, hL⟩ := run_bind_ok_inv hK
        obtain ⟨links, q12, h13, hM⟩ := run_bind_ok_inv hL
        clear hG hH hI hJ hK hL
        obtain ⟨np', q8', hnp, hq8, rnp⟩ := u32_tot_rel hb h8
        rw [← hq8, ← rnp] at h9
        obtain ⟨pol', q9', hpol, hq9, rpol⟩ := items_tot_rel
          cedarc_kernel.relink.RdPolicy.Insts.Cedarc_kernelReadRdPairVecU8Effect () ((rl% rdPolicy) b')
          RHeader (rd_policy_inst_tot hb) (rd_policy_inst_rel hb) np' h9
        rw [← hq9] at h10
        obtain ⟨kind', q10', hk, hq10, rk⟩ := tot_rel (rd_kind_tot hb) (rd_kind_rel hb) h10
        rw [← hq10] at h11
        rw [run_get] at h11
        simp only [Except.ok.injEq, Prod.mk.injEq] at h11
        obtain ⟨hp0, hq0⟩ := h11
        rw [← hp0, ← hq0] at h12
        obtain ⟨rl, hrl⟩ := rest_len_ex (b := b) q10'
        have erl := rest_len_ok hb hrl
        obtain ⟨prog', q11', hprog, hq11, rprog⟩ := bytes_tot_rel hb (n := rl) (p := q10')
          (by rw [erl]; exact h12)
        have hls : RBytes ls_r ls := rsec
        have hlen : (alloc.vec.Vec.len pol').val = pol.length := by
          rw [len_val]; exact rpol.length_eq
        obtain ⟨hl0, hl1⟩ := lift_run'_inv h13
        obtain ⟨links', q12', hlinks, hq12, rlinks⟩ := tot_rel (rd_links_tot hls kind' (alloc.vec.Vec.len pol'))
          (rd_links_rel hls kind' _) (p := 0#usize)
          (by rw [rk, hlen]; simpa using hl1)
        by_cases hchk : (List.drop (pol.length - links.rows.length) pol ==
            List.map (fun r => (r.id, (rl% rowEffect) links.templates r)) links.rows) = true
        swap
        · exfalso
          simp only [hchk] at hM
          exact throw_bind_run _ _ _ _ hM
        have hhead := header_links_ok_tot rpol rlinks hchk
        obtain ⟨cm, hcm⟩ := cepa_magic_ex
        have hmagic : cedarc_kernel.eq.bytes_eq m' cm = ok true := by
          apply bytes_eq_true
          have e1 : m'.val.map toU8 = "CEPA".toUTF8.data.toList := by
            have rm' : m'.val.map toU8 = m.data.toList := rm
            rw [rm']
            have : m.data = "CEPA".toUTF8.data := by simpa using hm
            rw [this]
          have e2 := cepa_magic_ok hcm
          have : m'.val.map toU8 = cm.val.map toU8 := by rw [e1, e2]
          exact List.map_injective_iff.mpr toU8_inj this
        have hveq : v' = UScalar.cast .Usize cedarc_kernel.wire.VERSION := by
          apply UScalar.eq_of_val_eq
          have : v = Wire.version.toNat := by simpa using hver
          rw [rv, this]
          simp [cedarc_kernel.wire.VERSION, Wire.version]
        have hbody : cedarc_kernel.relink.rd_split_body b hs' sid' q4' =
            ok (core.result.Result.Ok (cedarc_kernel.relink.Split.mk
              (cedarc_kernel.bytecode.Metadata.mk hs' sid' pl' ss) pol' kind' prog' links', q11')) := by
          unfold cedarc_kernel.relink.rd_split_body
          simp only [hpl, hn, hsec, hnp, hpol, hk, hrl, hprog, hlinks, hhead, Std.bind_ok,
            Std.uncurry_apply_pair, ↓reduceIte, hlr]
        exact ⟨_, _, by
          unfold cedarc_kernel.relink.rd_split
          simp only [hm1, hcm, hmagic, hv, hveq, hh, hsi, hbody, lift, Std.bind_ok,
            Std.uncurry_apply_pair, ↓reduceIte]
          rfl⟩
    · exfalso
      simp only [hver, Bool.false_eq_true, ↓reduceIte] at hB
      exact throw_bind_run _ _ _ _ hB
  · exfalso
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at hA
    exact throw_bind_run _ _ _ _ hA

theorem split_policy_set_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') {sp' : Split}
    (h : splitPolicySet b' = .ok sp') :
    ∃ sp, cedarc_kernel.relink.split_policy_set b = ok (.Ok sp) ∧ RSplit sp sp' := by
  have h' : ∃ q, ((rl% rdSplit) b').run 0 = .ok (sp', q) := by
    unfold splitPolicySet at h
    simp only [StateT.run'] at h
    show ∃ q, (rl% rdSplit) b' 0 = _
    cases hr : (rl% rdSplit) b' 0 with
    | error e => rw [hr] at h; simp [Functor.map, Except.map] at h
    | ok v =>
      obtain ⟨a, q0⟩ := v
      rw [hr] at h
      simp [Functor.map, Except.map] at h
      exact ⟨q0, by rw [h]⟩
  obtain ⟨q, hq⟩ := h'
  obtain ⟨x, q', hx, hq', rx⟩ := tot_rel (rd_split_tot hb) (rd_split_rel hb) (p := 0#usize) (by simpa using hq)
  exact ⟨x, by unfold cedarc_kernel.relink.split_policy_set; simp only [hx, Std.bind_ok, Std.uncurry_apply_pair], rx⟩

end CedarcProofs
