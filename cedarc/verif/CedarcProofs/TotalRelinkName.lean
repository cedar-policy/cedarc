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

import CedarcProofs.TotalRelinkRead

/-!
# Totality of the readers of names and uids

The converse of `SchemaDecode.lean` for `dec_name`, `rd_name` and `rd_uid`: when the Lean decoder
`decName` returns a name, the byte loop of `dec_name` returns it too. The loop pushes at most one
byte or one component per byte of the string, so it needs no bound beyond the length of the
string.
-/
open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec
open Cedarx.Packed
open Cedarc Cedarc.Read Cedarc.Proof Cedarc.Schema

namespace CedarcProofs

theorem usub_ex (x y : Usize) (h : y.val ≤ x.val) : ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, e⟩ := spec_ok_exists (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, e.1⟩

/-- The converse of `decB_enc`: where `decName.go` returns a name, `decB` on the bytes returns. -/
theorem go_decB : ∀ (n : Nat) (cs cur' : List Char) (acc' : List String) n', cs.length < n →
    (go%) cs cur' acc' = some n' →
    ∃ r, decB (enc cs) (enc cur'.reverse) (acc'.reverse.map (enc ·.toList)) = some r := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
    intro cs cur' acc' n' hn h
    match cs with
    | [] => exact ⟨_, by simp only [enc_nil, decB]; rfl⟩
    | c :: rest =>
      by_cases hc : c = ':'
      · subst hc
        match rest with
        | [] =>
          exfalso
          have e : (go%) [':'] cur' acc' = none := by go_rw; rfl
          rw [e] at h; cases h
        | c2 :: rest2 =>
          by_cases h2 : c2 = ':'
          · subst h2
            have e : (go%) (':' :: ':' :: rest2) cur' acc' = (go%) rest2 (':' :: cur') acc' := by
              go_rw; rfl
            rw [e] at h
            obtain ⟨r, hr⟩ := ih rest2 _ acc' n' (by simp at hn; omega) h
            exact ⟨r, by simpa [decB, String.utf8EncodeChar] using hr⟩
          · by_cases h3 : c2 = '/'
            · subst h3
              have e : (go%) (':' :: '/' :: rest2) cur' acc' =
                  (go%) rest2 [] (String.ofList cur'.reverse :: acc') := by
                go_rw; rfl
              rw [e] at h
              obtain ⟨r, hr⟩ := ih rest2 _ _ n' (by simp at hn; omega) h
              exact ⟨r, by simpa [decB, String.utf8EncodeChar, String.toList_ofList] using hr⟩
            · exfalso
              have e : (go%) (':' :: c2 :: rest2) cur' acc' = none := by
                clear h ih hn; go_rw
                split <;> first | rfl | (exfalso; simp_all; done) | (rename_i hx heq; injection heq with h1; exact absurd h1.symm hx)
              rw [e] at h; cases h
      · have e : (go%) (c :: rest) cur' acc' = (go%) rest (c :: cur') acc' := by
          go_rw; split <;> simp_all
        rw [e] at h
        obtain ⟨r, hr⟩ := ih rest _ acc' n' (by simp at hn; omega) h
        refine ⟨r, ?_⟩
        rw [enc_cons, decB_nosep _ (char_enc_ne_colon hc)]
        simpa using hr

theorem uadd_ex' (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, e⟩ := spec_ok_exists (UScalar.add_spec (x := x) (y := y) (by scalar_tac))
  exact ⟨z, hz, e⟩

theorem decB_colon_other {x : UInt8} (h1 : x ≠ 58) (h2 : x ≠ 47) (r cur acc) :
    decB (58 :: x :: r) cur acc = none := by
  rw [decB.eq_def]; split <;> simp_all

theorem usize_two : (2#usize).val = 2 := by simp

theorem vbs_push {cur cur1 : alloc.vec.Vec Std.U8} {x : Std.U8}
    (h : cur1.val = cur.val ++ [x]) : vbs cur1 = vbs cur ++ [toU8 x] := by
  simp [vbs, h]

theorem dec_name_loop_tot (s : alloc.vec.Vec Std.U8) : ∀ (n : Nat) (cur : alloc.vec.Vec Std.U8)
    (acc : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Usize), s.val.length - i.val < n →
    i.val ≤ s.val.length → cur.val.length ≤ i.val → acc.val.length ≤ i.val →
    (∃ r, decB ((vbs s).drop i.val) (vbs cur) (acc.val.map vbs) = some r) →
    ∃ r, cedarc_kernel.schema_decode.dec_name_loop s cur acc i = ok (some r) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
    intro cur acc i hn hi hc ha hd
    obtain ⟨r, hd⟩ := hd
    have hmax := vec_len_le s
    rw [cedarc_kernel.schema_decode.dec_name_loop.eq_1]
    dsimp only
    split
    · rename_i hlt
      have hlt' : i.val < s.val.length := (usize_lt_len i s).mp hlt
      simp only [index_ok s i hlt', Std.bind_ok]
      rw [bs_drop_cons hlt'] at hd
      split
      · rename_i h58
        have e58 : toU8 s.val[i.val] = 58 := toU8_eq_of h58
        rw [e58] at hd
        have hl1 : i.val + 1 < s.val.length := by
          by_contra hh
          have : (vbs s).drop (i.val + 1) = [] := List.drop_eq_nil_of_le (by simp [vbs]; omega)
          rw [this] at hd; simp [decB] at hd
        obtain ⟨i4, hi4, e4⟩ := usub_ex (alloc.vec.Vec.len s) i (by simp [len_val]; omega)
        have hgt : (1#usize) < i4 := by rw [UScalar.lt_equiv]; simp [len_val] at e4 ⊢; omega
        obtain ⟨i5, hi5, e5⟩ := add1_ok i (by omega)
        have hi5' : i5.val < s.val.length := by omega
        rw [bs_drop_cons hl1] at hd
        simp only [hi4, Std.bind_ok, gt_iff_lt, hgt, ↓reduceIte, hi5, index_ok s i5 hi5']
        by_cases h58' : s.val[i5.val] = 58#u8
        · have e : toU8 s.val[i.val + 1] = 58 := by
            have := toU8_eq_of h58'; simp only [e5] at this; exact this
          rw [e] at hd
          simp only [decB] at hd
          obtain ⟨cur1, hc1, ec1⟩ := push_ok cur 58#u8 (by omega)
          obtain ⟨i7, hi7, e7⟩ := uadd_ex' i 2#usize (by rw [usize_two]; omega)
          rw [usize_two] at e7
          obtain ⟨r', hr'⟩ := ih cur1 acc i7 (by omega) (by omega)
            (by rw [ec1]; simp; omega) (by omega)
            ⟨r, by
              rw [show i7.val = i.val + 1 + 1 by omega, vbs_push ec1]
              exact hd⟩
          exact ⟨r', by simp only [h58', ↓reduceIte, hc1, hi7, Std.bind_ok, hr']⟩
        · by_cases h47 : s.val[i5.val] = 47#u8
          · have e : toU8 s.val[i.val + 1] = 47 := by
              have := toU8_eq_of h47; simp only [e5] at this; exact this
            rw [e] at hd
            simp only [decB] at hd
            obtain ⟨acc1, ha1, ea1⟩ := push_ok acc cur (by omega)
            obtain ⟨i10, hi10, e10⟩ := uadd_ex' i 2#usize (by rw [usize_two]; omega)
            rw [usize_two] at e10
            obtain ⟨r', hr'⟩ := ih (alloc.vec.Vec.new Std.U8) acc1 i10 (by omega) (by omega)
              (by simp) (by rw [ea1]; simp; omega)
              ⟨r, by
                rw [show i10.val = i.val + 1 + 1 by omega, ea1]
                simpa [vbs] using hd⟩
            have n4758 : ¬ ((47#u8 : Std.U8) = 58#u8) := by decide
            exact ⟨r', by simp only [h58', ↓reduceIte, hi4, Std.bind_ok, gt_iff_lt, hgt, h47, ha1,
              hi10, hr', n4758]⟩
          · exfalso
            have n58 : toU8 s.val[i.val + 1] ≠ 58 := by
              intro e; apply h58'; apply toU8_inj; simp only [e5]; exact e
            have n47 : toU8 s.val[i.val + 1] ≠ 47 := by
              intro e; apply h47; apply toU8_inj; simp only [e5]; exact e
            rw [decB_colon_other n58 n47] at hd
            cases hd
      · rename_i h58
        have n58 := toU8_ne_of h58
        rw [decB_other n58] at hd
        obtain ⟨cur1, hc1, ec1⟩ := push_ok cur s.val[i.val] (by omega)
        obtain ⟨i3, hi3, e3⟩ := add1_ok i (by omega)
        obtain ⟨r', hr'⟩ := ih cur1 acc i3 (by omega) (by omega) (by rw [ec1]; simp; omega)
          (by omega) ⟨r, by rw [e3, vbs_push ec1]; exact hd⟩
        exact ⟨r', by simp only [h58, ↓reduceIte, hc1, hi3, Std.bind_ok, hr']⟩
    · exact ⟨{ id := cur, path := acc }, by simp only [rc_new_bind]⟩

theorem dec_name_tot {s : alloc.vec.Vec Std.U8} {str : String} (hs : RStr s str) {n' : Name}
    (h : Cedarx.Packed.decName str = some n') :
    ∃ r, cedarc_kernel.schema_decode.dec_name s = ok (some r) ∧ RName r n' := by
  have h0 : (go%) str.toList [] [] = some n' := h
  obtain ⟨r, hr⟩ := go_decB (str.toList.length + 1) str.toList [] [] n' (by omega) h0
  have e : vbs s = enc str.toList := (rstr_iff s str).mp hs
  obtain ⟨r', hr'⟩ := dec_name_loop_tot s (s.val.length + 1) (alloc.vec.Vec.new Std.U8)
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) 0#usize (by simp) (by simp) (by simp) (by simp)
    ⟨r, by
      have e0 : vbs (alloc.vec.Vec.new Std.U8) = [] := rfl
      rw [e0, e]
      simpa [enc_nil] using hr⟩
  have hd : cedarc_kernel.schema_decode.dec_name s = ok (some r') := hr'
  obtain ⟨n'', hn'', hrel⟩ := dec_name_rel hs hd
  rw [h] at hn''
  cases hn''
  exact ⟨r', hd, hrel⟩

open Lean Elab Tactic in
elab "sd_unfold_at" i:ident "at" h:ident : tactic => do
  let n := (Lean.Name.mkNum `_private.CedarcSpec.Exec.SchemaDecode 0) ++ `Cedarc.Schema ++ i.getId
  evalTactic (← `(tactic| unfold $(mkIdent n):ident at $h:ident))

theorem rd_name_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.schema_decode.rd_name b) ((sd% rdName) b') := by
  intro p y q h
  sd_unfold_at rdName at h
  obtain ⟨p0, q0, h0, hA⟩ := run_bind_ok_inv h
  obtain ⟨s, q1, h1, hB⟩ := run_bind_ok_inv hA
  clear h hA
  rw [run_get] at h0
  simp only [Except.ok.injEq, Prod.mk.injEq] at h0
  obtain ⟨rfl, rfl⟩ := h0
  obtain ⟨s', q1', hs, hq1, rs⟩ := tot_rel (str_tot hb) (read_str_rel hb) h1
  cases hdn : Cedarx.Packed.decName s with
  | none =>
    rw [hdn] at hB
    simp [throw, throwThe, MonadExceptOf.throw] at hB
  | some n' =>
    obtain ⟨r, hr, -⟩ := dec_name_tot rs hdn
    unfold cedarc_kernel.schema_decode.rd_name
    exact ⟨r, q1', by simp only [hs, hr, Std.bind_ok, Std.uncurry_apply_pair]⟩

theorem rd_name_inst_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.relink.RdName.Insts.Cedarc_kernelReadRdName.rd () b) ((sd% rdName) b') :=
  rd_name_tot hb

theorem rd_uid_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.schema_decode.rd_uid b) ((sd% rdUid) b') := by
  intro p y q h
  sd_unfold_at rdUid at h
  obtain ⟨ty, q1, h1, hA⟩ := run_bind_ok_inv h
  obtain ⟨eid, q2, h2, hB⟩ := run_bind_ok_inv hA
  clear h hA
  obtain ⟨t', q1', ht, hq1, rt⟩ := tot_rel (rd_name_tot hb) (rd_name_rel hb) h1
  rw [← hq1] at h2
  obtain ⟨e', q2', he, hq2, re⟩ := str_tot_rel hb h2
  unfold cedarc_kernel.schema_decode.rd_uid
  exact ⟨_, q2', by simp only [ht, he, Std.bind_ok, Std.uncurry_apply_pair, rc_new_bind]; rfl⟩

theorem rd_uid_inst_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.schema_decode.RdUid.Insts.Cedarc_kernelReadRdUid.rd () b) ((sd% rdUid) b') :=
  rd_uid_tot hb

theorem rd_str_inst_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.read.RdStr.Insts.Cedarc_kernelReadRdVecU8.rd () b) (str b') :=
  str_tot hb

end CedarcProofs
