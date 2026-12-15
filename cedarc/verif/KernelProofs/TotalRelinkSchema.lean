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

import KernelProofs.TotalRelinkFinal

/-!
# Totality of `decode_schema`

The converse of `SchemaDecode.lean`: when the Lean decoder `decodeSchema` returns the schema id
and the tables of a compiled schema, `decode_schema` returns them too.
-/
open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec
open Cedarx.Packed
open Cedarc Cedarc.Read Cedarc.Proof Cedarc.Schema
open cedarc_kernel

namespace KernelProofs

theorem list_tot_rel {T β : Type} {F : Type} (RdInst : cedarc_kernel.read.Rd F T) (f : F)
    {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') (Fl : R β) (Rl : T → β → Prop)
    (hf : RdTot (RdInst.rd f b) Fl) (hr : RdOk (RdInst.rd f b) Fl Rl) {p : Usize} {y : List β} {q : Nat}
    (h : (list b' Fl).run p.val = .ok (y, q)) :
    ∃ x q', cedarc_kernel.read.list RdInst b f p = ok (.Ok (x, q')) ∧ q'.val = q ∧
      List.Forall₂ Rl x.val y :=
  tot_rel (list_tot RdInst f hb Fl Rl hf hr) (read_list_rel RdInst f hb Fl Rl hr) h

theorem throw_run_ne {α : Type} (e : String) (p : Nat) (y : α × Nat) :
    ¬ ((throw e : R α).run p = .ok y) := by
  intro h
  cases h

theorem rd_u32_inst_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.read.RdU32.Insts.Cedarc_kernelReadRdUsize.rd () b) (u32 b') :=
  u32_tot hb

theorem rd_eids_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.schema_decode.rd_eids b) ((sd% rdEids) b') := by
  intro p y q h
  sd_unfold_at rdEids at h
  obtain ⟨c, q1, h1, h⟩ := run_bind_ok_inv h
  obtain ⟨x, q', hx, hq, hc⟩ := u8_tot_rel hb h1
  unfold cedarc_kernel.schema_decode.rd_eids
  rw [hx]
  simp only [Std.bind_ok]
  subst hc
  split at h
  · rename_i e
    have : x = 0#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 0) (by omega) e)
    subst this; exact ⟨_, _, rfl⟩
  · rename_i e
    have : x = 1#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 1) (by omega) e)
    subst this
    obtain ⟨es, q2, h2, h⟩ := run_bind_ok_inv h
    rw [← hq] at h2
    obtain ⟨es', q2', hes, hq2, res⟩ := list_tot_rel cedarc_kernel.read.RdStr.Insts.Cedarc_kernelReadRdVecU8 () hb _ _ (rd_str_inst_tot hb) (rd_str_inst_rel hb) h2
    exact ⟨cedarc_kernel.schema_tables.Eids.OneOf es', q2', by
      simp only [Std.uncurry_apply_pair, hes, Std.bind_ok]; rfl⟩
  · exact absurd h (throw_run_ne _ _ _)

theorem rd_req_0 (b : alloc.vec.Vec Std.U8) (p q' : Usize)
    (hx : cedarc_kernel.read.u8 b p = ok (.Ok (0#uscalar, q'))) :
    cedarc_kernel.schema_decode.rd_req b p = ok (.Ok (false, q')) := by
  unfold cedarc_kernel.schema_decode.rd_req
  rw [hx]; simp only [Std.bind_ok]; rfl

theorem rd_req_1 (b : alloc.vec.Vec Std.U8) (p q' : Usize)
    (hx : cedarc_kernel.read.u8 b p = ok (.Ok (1#uscalar, q'))) :
    cedarc_kernel.schema_decode.rd_req b p = ok (.Ok (true, q')) := by
  unfold cedarc_kernel.schema_decode.rd_req
  rw [hx]; simp only [Std.bind_ok]; rfl

theorem rd_field_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.schema_decode.rd_field b) ((sd% rdField) b') := by
  intro p y q h
  sd_unfold_at rdField at h
  obtain ⟨k, q1, h1, hA⟩ := run_bind_ok_inv h
  obtain ⟨c, q2, h2, hB⟩ := run_bind_ok_inv hA
  clear h hA
  obtain ⟨k', q1', hk, hq1, rk⟩ := str_tot_rel hb h1
  rw [← hq1] at h2
  obtain ⟨x, q2', hx, hq2, hc⟩ := u8_tot_rel hb h2
  unfold cedarc_kernel.schema_decode.rd_field
  rw [hk]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  subst hc
  split at hB
  · rename_i e
    have : x = 0#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 0) (by omega) e)
    subst this
    dsimp only at hB
    obtain ⟨r, qr, hr, hC⟩ := run_bind_ok_inv hB
    obtain ⟨i, q3, h3, hD⟩ := run_bind_ok_inv hC
    simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rw [← hq2] at h3
    obtain ⟨i', q3', hi, hq3, ri⟩ := u32_tot_rel hb h3
    rw [rd_req_0 b q1' q2' hx]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, hi]
    exact ⟨_, _, rfl⟩
  · rename_i e
    have : x = 1#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 1) (by omega) e)
    subst this
    dsimp only at hB
    obtain ⟨r, qr, hr, hC⟩ := run_bind_ok_inv hB
    obtain ⟨i, q3, h3, hD⟩ := run_bind_ok_inv hC
    simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rw [← hq2] at h3
    obtain ⟨i', q3', hi, hq3, ri⟩ := u32_tot_rel hb h3
    rw [rd_req_1 b q1' q2' hx]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, hi]
    exact ⟨_, _, rfl⟩
  · dsimp only at hB
    exact absurd hB (throw_bind_run _ _ _ _)

theorem rd_field_inst_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.schema_decode.RdField.Insts.Cedarc_kernelReadRdTupleVecU8BoolUsize.rd () b)
      ((sd% rdField) b') :=
  rd_field_tot hb

theorem rd_entity_node_ex {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') {p : Usize}
    {t : Name} {q1 : Nat} {es : Eids} {q2 : Nat}
    (h1 : ((sd% rdName) b').run p.val = .ok (t, q1)) (h2 : ((sd% rdEids) b').run q1 = .ok (es, q2)) :
    ∃ x q', cedarc_kernel.schema_decode.rd_entity_node b p = ok (.Ok (x, q')) := by
  obtain ⟨t', q1', ht, hq1, rt⟩ := tot_rel (rd_name_tot hb) (rd_name_rel hb) h1
  rw [← hq1] at h2
  obtain ⟨e', q2', he, hq2, re⟩ := tot_rel (rd_eids_tot hb) (rd_eids_rel hb) h2
  unfold cedarc_kernel.schema_decode.rd_entity_node
  exact ⟨_, _, by simp only [ht, he, Std.bind_ok, Std.uncurry_apply_pair]; rfl⟩

theorem rd_node_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.schema_decode.rd_node b) ((sd% rdNode) b') := by
  intro p y q h
  sd_unfold_at rdNode at h
  obtain ⟨c, q1, h1, h⟩ := run_bind_ok_inv h
  obtain ⟨x, q', hx, hq, hc⟩ := u8_tot_rel hb h1
  unfold cedarc_kernel.schema_decode.rd_node
  rw [hx]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  subst hc
  split at h
  · rename_i e
    have : x = 0#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 0) (by omega) e)
    subst this
    exact ⟨_, _, rfl⟩
  · rename_i e
    have : x = 1#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 1) (by omega) e)
    subst this
    exact ⟨_, _, rfl⟩
  · rename_i e
    have : x = 2#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 2) (by omega) e)
    subst this
    exact ⟨_, _, rfl⟩
  · rename_i e
    have : x = 3#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 3) (by omega) e)
    subst this
    exact ⟨_, _, rfl⟩
  · rename_i e
    have : x = 4#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 4) (by omega) e)
    subst this
    exact ⟨_, _, rfl⟩
  · rename_i e
    have : x = 5#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 5) (by omega) e)
    subst this
    obtain ⟨t, q2, h2, h⟩ := run_bind_ok_inv h
    obtain ⟨es, q3, h3, h⟩ := run_bind_ok_inv h
    rw [← hq] at h2
    obtain ⟨x2, q3', hx2⟩ := rd_entity_node_ex hb (p := q') h2 h3
    exact ⟨_, _, by simp only [hx2]; rfl⟩
  · rename_i e
    have : x = 6#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 6) (by omega) e)
    subst this
    obtain ⟨i, q2, h2, h⟩ := run_bind_ok_inv h
    rw [← hq] at h2
    obtain ⟨i', q2', hi, hq2, ri⟩ := u32_tot_rel hb h2
    exact ⟨_, _, by simp only [hi, Std.bind_ok, Std.uncurry_apply_pair]; rfl⟩
  · rename_i e
    have : x = 7#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 7) (by omega) e)
    subst this
    obtain ⟨fs, q2, h2, h⟩ := run_bind_ok_inv h
    rw [← hq] at h2
    obtain ⟨fs', q2', hfs, hq2, rfs⟩ := list_tot_rel
      cedarc_kernel.schema_decode.RdField.Insts.Cedarc_kernelReadRdTupleVecU8BoolUsize () hb _ _
      (rd_field_inst_tot hb) (rd_field_inst_rel hb) h2
    exact ⟨_, _, by simp only [hfs, Std.bind_ok, Std.uncurry_apply_pair]; rfl⟩
  · rename_i e
    have : x = 8#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 8) (by omega) e)
    subst this
    exact ⟨_, _, rfl⟩
  · rename_i e
    have : x = 9#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 9) (by omega) e)
    subst this
    exact ⟨_, _, rfl⟩
  · rename_i e
    have : x = 10#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 10) (by omega) e)
    subst this
    exact ⟨_, _, rfl⟩
  · rename_i e
    have : x = 11#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 11) (by omega) e)
    subst this
    exact ⟨_, _, rfl⟩
  · exact absurd h (throw_run_ne _ _ _)

theorem rd_node_inst_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.schema_decode.RdNode.Insts.Cedarc_kernelReadRdNode.rd () b) ((sd% rdNode) b') :=
  rd_node_tot hb

theorem rd_tags_0 (b : alloc.vec.Vec Std.U8) (p q' : Usize)
    (hx : cedarc_kernel.read.u8 b p = ok (.Ok (0#uscalar, q'))) :
    cedarc_kernel.schema_decode.rd_tags b p = ok (.Ok (none, q')) := by
  unfold cedarc_kernel.schema_decode.rd_tags
  rw [hx]; simp only [Std.bind_ok, Std.uncurry_apply_pair]; rfl

theorem rd_tags_1 (b : alloc.vec.Vec Std.U8) (p q' : Usize) (i q2 : Usize)
    (hx : cedarc_kernel.read.u8 b p = ok (.Ok (1#uscalar, q')))
    (hi : cedarc_kernel.read.u32 b q' = ok (.Ok (i, q2))) :
    cedarc_kernel.schema_decode.rd_tags b p = ok (.Ok (some i, q2)) := by
  unfold cedarc_kernel.schema_decode.rd_tags
  rw [hx]; simp only [Std.bind_ok, Std.uncurry_apply_pair, hi]; rfl

theorem rd_entry_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.schema_decode.rd_entry b) ((sd% rdEntry) b') := by
  intro p y q h
  sd_unfold_at rdEntry at h
  obtain ⟨ety, q1, h1, hA⟩ := run_bind_ok_inv h
  obtain ⟨eids, q2, h2, hB⟩ := run_bind_ok_inv hA
  obtain ⟨attrs, q3, h3, hC⟩ := run_bind_ok_inv hB
  obtain ⟨anc, q4, h4, hD⟩ := run_bind_ok_inv hC
  obtain ⟨c, q5, h5, hE⟩ := run_bind_ok_inv hD
  clear h hA hB hC hD
  obtain ⟨ety', q1', hety, hq1, rety⟩ := tot_rel (rd_name_tot hb) (rd_name_rel hb) h1
  rw [← hq1] at h2
  obtain ⟨eids', q2', heids, hq2, reids⟩ := tot_rel (rd_eids_tot hb) (rd_eids_rel hb) h2
  rw [← hq2] at h3
  obtain ⟨attrs', q3', hattrs, hq3, rattrs⟩ := u32_tot_rel hb h3
  rw [← hq3] at h4
  obtain ⟨anc', q4', hanc, hq4, ranc⟩ := list_tot_rel cedarc_kernel.read.RdU32.Insts.Cedarc_kernelReadRdUsize ()
    hb _ _ (rd_u32_inst_tot hb) (rd_u32_inst_rel hb) h4
  rw [← hq4] at h5
  obtain ⟨x, q5', hx, hq5, hc⟩ := u8_tot_rel hb h5
  unfold cedarc_kernel.schema_decode.rd_entry
  rw [hety]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  rw [heids]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  rw [hattrs]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  rw [hanc]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  subst hc
  split at hE
  · rename_i e
    have : x = 0#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 0) (by omega) e)
    subst this
    rw [rd_tags_0 b q4' q5' hx]
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
    exact ⟨_, _, rfl⟩
  · rename_i e
    have : x = 1#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 1) (by omega) e)
    subst this
    dsimp only at hE
    obtain ⟨t, q6, h6, hF⟩ := run_bind_ok_inv hE
    rw [← hq5] at h6
    obtain ⟨t', q6', ht, hq6, rt⟩ := u32_tot_rel hb h6
    rw [rd_tags_1 b q4' q5' t' q6' hx ht]
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
    exact ⟨_, _, rfl⟩
  · dsimp only at hE
    exact absurd hE (throw_bind_run _ _ _ _)

theorem rd_entry_inst_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.schema_decode.RdEntry.Insts.Cedarc_kernelReadRdEntityEntry.rd () b)
      ((sd% rdEntry) b') :=
  rd_entry_tot hb

theorem rd_uid_inst_tot' {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.schema_decode.RdUid.Insts.Cedarc_kernelReadRdUid.rd () b) ((sd% rdUid) b') :=
  rd_uid_tot hb

theorem rd_action_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.schema_decode.rd_action b) ((sd% rdAction) b') := by
  intro p y q h
  sd_unfold_at rdAction at h
  obtain ⟨uid, q1, h1, hA⟩ := run_bind_ok_inv h
  obtain ⟨anc, q2, h2, hB⟩ := run_bind_ok_inv hA
  obtain ⟨pr, q3, h3, hC⟩ := run_bind_ok_inv hB
  obtain ⟨rs, q4, h4, hD⟩ := run_bind_ok_inv hC
  obtain ⟨cx, q5, h5, hE⟩ := run_bind_ok_inv hD
  clear h hA hB hC hD
  obtain ⟨uid', q1', huid, hq1, ruid⟩ := tot_rel (rd_uid_tot hb) (rd_uid_rel hb) h1
  rw [← hq1] at h2
  obtain ⟨anc', q2', hanc, hq2, ranc⟩ := list_tot_rel cedarc_kernel.schema_decode.RdUid.Insts.Cedarc_kernelReadRdUid ()
    hb _ _ (rd_uid_inst_tot hb) (rd_uid_inst_rel hb) h2
  rw [← hq2] at h3
  obtain ⟨pr', q3', hpr, hq3, rpr⟩ := list_tot_rel cedarc_kernel.read.RdU32.Insts.Cedarc_kernelReadRdUsize ()
    hb _ _ (rd_u32_inst_tot hb) (rd_u32_inst_rel hb) h3
  rw [← hq3] at h4
  obtain ⟨rs', q4', hrs, hq4, rrs⟩ := list_tot_rel cedarc_kernel.read.RdU32.Insts.Cedarc_kernelReadRdUsize ()
    hb _ _ (rd_u32_inst_tot hb) (rd_u32_inst_rel hb) h4
  rw [← hq4] at h5
  obtain ⟨cx', q5', hcx, hq5, rcx⟩ := u32_tot_rel hb h5
  unfold cedarc_kernel.schema_decode.rd_action
  rw [huid]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  rw [hanc]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  rw [hpr]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  rw [hrs]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  rw [hcx]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  exact ⟨_, _, rfl⟩

theorem rd_action_inst_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.schema_decode.RdAction.Insts.Cedarc_kernelReadRdActionEntry.rd () b)
      ((sd% rdAction) b') :=
  rd_action_tot hb

theorem nats_eq_loop_true (xs ys : alloc.vec.Vec Usize) (h : xs.val = ys.val) :
    ∀ (k : Nat) (i : Usize), xs.val.length - i.val = k → i.val ≤ xs.val.length →
      cedarc_kernel.schema_decode.nats_eq_loop xs ys i = ok true := by
  have hmax := vec_len_le xs
  intro k
  induction k with
  | zero =>
    intro i hk hi
    rw [cedarc_kernel.schema_decode.nats_eq_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    intro i hk hi
    rw [cedarc_kernel.schema_decode.nats_eq_loop.eq_1]
    have hlt : i.val < xs.val.length := by omega
    have hlt' : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; exact hlt
    have hlty : i.val < ys.val.length := by rw [← h]; exact hlt
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    have hsame : xs.val[i.val]'hlt = ys.val[i.val]'hlty := by simp [h]
    simp only [hlt', ↓reduceIte, index_ok xs i hlt, index_ok ys i hlty, Std.bind_ok, hsame, bne_self_eq_false,
      Bool.false_eq_true, hi1]
    exact ih i1 (by omega) (by omega)

theorem nats_eq_true (xs ys : alloc.vec.Vec Usize) (h : xs.val = ys.val) :
    cedarc_kernel.schema_decode.nats_eq xs ys = ok true := by
  unfold cedarc_kernel.schema_decode.nats_eq
  have : alloc.vec.Vec.len xs = alloc.vec.Vec.len ys := by
    apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, h]
  simp only [this, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact nats_eq_loop_true xs ys h xs.val.length 0#usize (by simp) (by simp)

theorem forall₂_rnat_inj {l1 l2 : List Usize} {a : List Nat}
    (h1 : List.Forall₂ RNat l1 a) (h2 : List.Forall₂ RNat l2 a) : l1 = l2 := by
  induction h1 generalizing l2 with
  | nil => cases h2; rfl
  | cons h t ih =>
    cases h2 with
    | cons h' t' =>
      rw [ih t']
      simp only [RNat] at h h'
      have : _ = _ := UScalar.eq_of_val_eq (h.trans h'.symm)
      rw [this]

theorem cesc_magic_ex : ∃ m, cedarc_kernel.schema_decode.cesc_magic = ok m := by
  unfold cedarc_kernel.schema_decode.cesc_magic
  have hm : 10 < Usize.max := by scalar_tac
  obtain ⟨m1, h1, e1⟩ := push_ok (alloc.vec.Vec.new Std.U8) 67#u8 (by simp; omega)
  obtain ⟨m2, h2, e2⟩ := push_ok m1 69#u8 (by simp [e1]; omega)
  obtain ⟨m3, h3, e3⟩ := push_ok m2 83#u8 (by simp [e1, e2]; omega)
  obtain ⟨m4, h4, -⟩ := push_ok m3 67#u8 (by simp [e1, e2, e3]; omega)
  exact ⟨m4, by simp only [h1, h2, h3, h4, Std.bind_ok]⟩

theorem rd_tables_ex {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') {p : Usize}
    {nodes : List Cedarc.Schema.Node} {ets : List Cedarc.Schema.EntityEntry} {acts : List Cedarc.Schema.ActionEntry} {order : List Nat}
    {q1 q2 q3 q4 q5 : Nat}
    (h1 : (list b' ((sd% rdNode) b')).run p.val = .ok (nodes, q1))
    (h2 : (list b' ((sd% rdEntry) b')).run q1 = .ok (ets, q2))
    (h3 : (list b' ((sd% rdAction) b')).run q2 = .ok (acts, q3))
    (h4 : (list b' (u32 b')).run q3 = .ok (order, q4))
    (hord : (order == actionOrder acts) = true)
    (hbnd : ∀ a ∈ acts, 8 + (encName a.uid.ty).toUTF8.size + a.uid.eid.toUTF8.size ≤ Usize.max)
    (h5 : (atEnd b').run q4 = .ok ((), q5)) :
    ∃ x q', cedarc_kernel.schema_decode.rd_tables b p = ok (.Ok (x, q')) := by
  obtain ⟨nodes', q1', hn, hq1, rn⟩ := list_tot_rel
    cedarc_kernel.schema_decode.RdNode.Insts.Cedarc_kernelReadRdNode () hb _ _
    (rd_node_inst_tot hb) (rd_node_inst_rel hb) h1
  rw [← hq1] at h2
  obtain ⟨ets', q2', he, hq2, re⟩ := list_tot_rel
    cedarc_kernel.schema_decode.RdEntry.Insts.Cedarc_kernelReadRdEntityEntry () hb _ _
    (rd_entry_inst_tot hb) (rd_entry_inst_rel hb) h2
  rw [← hq2] at h3
  obtain ⟨acts', q3', ha, hq3, ra⟩ := list_tot_rel
    cedarc_kernel.schema_decode.RdAction.Insts.Cedarc_kernelReadRdActionEntry () hb _ _
    (rd_action_inst_tot hb) (rd_action_inst_rel hb) h3
  rw [← hq3] at h4
  obtain ⟨order', q4', ho, hq4, ro⟩ := list_tot_rel cedarc_kernel.read.RdU32.Insts.Cedarc_kernelReadRdUsize ()
    hb _ _ (rd_u32_inst_tot hb) (rd_u32_inst_rel hb) h4
  rw [← hq4] at h5
  obtain ⟨u', q5', hend, hq5, -⟩ := tot_rel (at_end_tot hb) (read_at_end_rel hb) h5
  obtain ⟨ord, hord_k⟩ := action_order_total ra hbnd
  have hao := action_order_rel ra hord_k
  have hoe : order = actionOrder acts := by simpa using hord
  rw [hoe] at ro
  have hv : order'.val = ord.val := forall₂_rnat_inj ro hao
  have hne := nats_eq_true order' ord hv
  unfold cedarc_kernel.schema_decode.rd_tables
  simp only [hn, he, ha, ho, hord_k, hne, hend, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
  exact ⟨_, _, rfl⟩

theorem rd_schema_tot0 {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {y : ByteArray × Cedarc.Schema.CompiledSchema} {q : Nat}
    (h : ((sd% rdSchema) b').run 0 = .ok (y, q))
    (hbnd : ∀ a ∈ y.2.acts, 8 + (encName a.uid.ty).toUTF8.size + a.uid.eid.toUTF8.size ≤ Usize.max) :
    ∃ x q', cedarc_kernel.schema_decode.rd_schema b 0#usize = ok (.Ok (x, q')) := by
  sd_unfold_at rdSchema at h
  obtain ⟨m, q1, h1, hA⟩ := run_bind_ok_inv h
  clear h
  obtain ⟨m', q1', hm1, hq1, rm⟩ := bytes_tot_rel hb (n := 4#usize) (p := 0#usize) (by simpa using h1)
  by_cases hm : (m.data == "CESC".toUTF8.data) = true
  swap
  · exfalso
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at hA
    exact throw_bind_run _ _ _ _ hA
  simp only [hm, ↓reduceIte] at hA
  obtain ⟨v, q2, h2, hB⟩ := run_bind_ok_inv hA
  clear hA
  rw [← hq1] at h2
  obtain ⟨v', q2', hv, hq2, rv⟩ := u32_tot_rel hb h2
  by_cases hver : (v == version) = true
  swap
  · exfalso
    simp only [hver, Bool.false_eq_true, ↓reduceIte] at hB
    exact throw_bind_run _ _ _ _ hB
  simp only [hver, ↓reduceIte] at hB
  obtain ⟨id, q3, h3, hC⟩ := run_bind_ok_inv hB
  obtain ⟨nodes, q4, h4, hD⟩ := run_bind_ok_inv hC
  obtain ⟨ets, q5, h5, hE⟩ := run_bind_ok_inv hD
  obtain ⟨acts, q6, h6, hF⟩ := run_bind_ok_inv hE
  obtain ⟨order, q7, h7, hG⟩ := run_bind_ok_inv hF
  clear hB hC hD hE hF
  have hsz : cedarc_kernel.schema_check.ID_SIZE.val = idSize := by
    simp [cedarc_kernel.schema_check.ID_SIZE, idSize]
  rw [← hq2] at h3
  obtain ⟨id', q3', hid, hq3, rid⟩ := bytes_tot_rel hb (n := cedarc_kernel.schema_check.ID_SIZE) (p := q2')
    (by rw [hsz]; exact h3)
  by_cases hord : (order == actionOrder acts) = true
  swap
  · exfalso
    simp only [hord, Bool.false_eq_true, ↓reduceIte] at hG
    exact throw_bind_run _ _ _ _ hG
  simp only [hord, ↓reduceIte] at hG
  obtain ⟨u, q8, h8, hH⟩ := run_bind_ok_inv hG
  simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at hH
  obtain ⟨rfl, rfl⟩ := hH
  rw [← hq3] at h4
  obtain ⟨x, q', hx⟩ := rd_tables_ex hb (p := q3') h4 h5 h6 h7 hord hbnd h8
  obtain ⟨cm, hcm⟩ := cesc_magic_ex
  have hmagic : cedarc_kernel.eq.bytes_eq m' cm = ok true := by
    apply bytes_eq_true
    have e1 : m'.val.map toU8 = "CESC".toUTF8.data.toList := by
      have rm' : m'.val.map toU8 = m.data.toList := rm
      rw [rm']
      have : m.data = "CESC".toUTF8.data := by simpa using hm
      rw [this]
    have e2 := cesc_magic_ok hcm
    have : m'.val.map toU8 = cm.val.map toU8 := by rw [e1, e2]
    exact List.map_injective_iff.mpr toU8_inj this
  have hveq : v' = cedarc_kernel.schema_check.VERSION := by
    apply UScalar.eq_of_val_eq
    have : v = version := by simpa using hver
    rw [rv, this]
    simp [cedarc_kernel.schema_check.VERSION, version]
  exact ⟨_, _, by
    unfold cedarc_kernel.schema_decode.rd_schema
    simp only [hm1, hcm, hmagic, hv, hveq, hid, hx, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    rfl⟩

/-- `decode_schema` returns when `decodeSchema` does, if the keys of the actions fit in a `Vec`. -/
theorem decode_schema_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {x' : ByteArray × Cedarc.Schema.CompiledSchema} (h : decodeSchema b' = .ok x')
    (hbnd : ∀ a ∈ x'.2.acts, 8 + (encName a.uid.ty).toUTF8.size + a.uid.eid.toUTF8.size ≤ Usize.max) :
    ∃ x, cedarc_kernel.schema_decode.decode_schema b = ok (.Ok x) := by
  have h' : ∃ q, ((sd% rdSchema) b').run 0 = .ok (x', q) := by
    unfold decodeSchema at h
    simp only [StateT.run'] at h
    show ∃ q, (sd% rdSchema) b' 0 = _
    cases hr : (sd% rdSchema) b' 0 with
    | error e => rw [hr] at h; simp [Functor.map, Except.map] at h
    | ok v =>
      obtain ⟨a, q0⟩ := v
      rw [hr] at h
      simp only [Functor.map, Except.map, Except.ok.injEq] at h
      subst h
      exact ⟨q0, rfl⟩
  obtain ⟨q, hq⟩ := h'
  obtain ⟨x, q', hx⟩ := rd_schema_tot0 hb hq hbnd
  exact ⟨x, by unfold cedarc_kernel.schema_decode.decode_schema; simp only [hx, Std.bind_ok, Std.uncurry_apply_pair]⟩

/-- When `compileRelink` returns `b` with at most `Usize.max` bytes, `compile_relink_1` returns
the split artifact, the rows and the input `di` of `H`, and for every digest `d` that holds `H`
of the bytes of `di`, `compile_relink_2` returns the bytes `b`.

Hypotheses beyond the size of `b`, each a bound on a buffer of the kernel: the input of `H`
fits in a `Vec`, and the key of every action of the compiled schema fits in a `Vec`. -/
theorem compile_relink_total_of_bound {art cesc : alloc.vec.Vec Std.U8} {art' cesc' : ByteArray}
    (hart : RBytes art art') (hc : RBytes cesc cesc')
    {a : alloc.vec.Vec tinput.TemplateLinkedPolicy} {A : Cedar.Spec.TemplateLinkedPolicies}
    (ha : List.Forall₂ RLink a.val A) {rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {R : List String} (hR : List.Forall₂ RStr rm.val R) (H : ByteArray → ByteArray)
    {b : ByteArray} (hb : compileRelink H art' cesc' A R = .ok b) (hbsz : b.size ≤ Usize.max)
    (hbnd : ∀ x, decodeSchema cesc' = .ok x → ∀ a ∈ x.2.acts,
      8 + (encName a.uid.ty).toUTF8.size + a.uid.eid.toUTF8.size ≤ Usize.max)
    (hdisz : ∀ x, relinkStage1 art' cesc' A R = .ok x → x.2.2.size ≤ Usize.max) :
    ∃ sp rows di, relink.compile_relink_1 art cesc a rm = ok (.Ok (sp, rows, di)) ∧
      ∀ d : alloc.vec.Vec Std.U8, (∀ y, RBytes di y → RBytes d (H y)) →
        ∃ r, relink.compile_relink_2 sp rows d = ok (.Ok r) ∧ RBytes r b := by
  obtain ⟨sp', rows', di', y, y1, y2, h1, -⟩ := compileRelink_ok_inv hb
  obtain ⟨sec, lt, sid, cs, added, drows, hsp, hsec, hlt, hds, -⟩ := relinkStage1_inv h1
  have hdec := decode_schema_tot hc hds (hbnd _ hds)
  exact compile_relink_total_of_decode hart hc ha hR H hb hbsz hdec hdisz

end KernelProofs
