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
import CedarcProofs.CompleteEncoderCompTot
import CommonProofs.Complete

/-!
# Completeness of the helpers of the expression compiler with a size condition

The helpers of `compiler.rs` that can return `Overflow` or push into a `Vec`: the leftmost
path (`left_path_len`, `cands`, `splits`, which return `Ok` when the leftmost path of the Lean
expression has at most `Usize.max` nodes), the shared values (`shift`, `bind_ctx`, which return
`Ok` when every depth plus one fits), the slots and the holes of the jumping code, and the
constructors (`ctor_arg`, `fold_ctor`), whose `InvalidDecimal`, `InvalidDatetime`,
`InvalidDuration`, `InvalidIp` and `CtorNeedsLiteral` are excluded by the success of the Lean
`ctorL`.
-/
open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec Cedar.Data
open Cedarc Cedarc.IR

namespace CedarcProofs

theorem tot_bind_push {α β : Type} (out : alloc.vec.Vec α) (x : α) (h : out.val.length < Usize.max)
    {k : alloc.vec.Vec α → Std.Result β}
    (hk : ∀ o : alloc.vec.Vec α, o.val.length = out.val.length + 1 → k o ⦃ _ => True ⦄) :
    (do let o ← alloc.vec.Vec.push out x; k o) ⦃ _ => True ⦄ := by
  obtain ⟨o, ho, eo⟩ := push_ok out x h
  rw [ho, Std.bind_ok]
  exact hk o (by rw [eo]; simp)

theorem left_path_len_fwd : ∀ (n : Nat) {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr},
    (Compiler.leftPath m').length = n → RMExpr m m' → n ≤ Usize.max →
    ∃ r, cedarc_kernel.compiler.left_path_len m = ok (.Ok r) := by
  intro n
  induction n with
  | zero =>
    intro m m' hn hm hb
    rw [cedarc_kernel.compiler.left_path_len.eq_1]
    obtain ⟨o, ho, -⟩ := spec_ok_exists (left_child_spec m)
    rcases left_child_rel hm ho with ⟨rfl, -⟩ | ⟨a, a', rfl, -, he⟩
    · rw [ho, Std.bind_ok]; exact ⟨_, rfl⟩
    · rw [he] at hn; simp at hn
  | succ n ih =>
    intro m m' hn hm hb
    rw [cedarc_kernel.compiler.left_path_len.eq_1]
    obtain ⟨o, ho, -⟩ := spec_ok_exists (left_child_spec m)
    rcases left_child_rel hm ho with ⟨rfl, he⟩ | ⟨a, a', rfl, ha, he⟩
    · rw [he] at hn; simp at hn
    · rw [he] at hn
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hn
      obtain ⟨r1, hr1⟩ := ih hn ha (by omega)
      have e1 := left_path_len_rel n hn ha hr1
      rw [ho, Std.bind_ok]
      simp only [hr1, Std.bind_ok]
      obtain ⟨k, hk, -⟩ := add_nat_fwd r1 1#usize (by simp; omega)
      exact ⟨k, hk⟩

theorem cand_ok (s m : cedarc_kernel.types.MTypedExpr) :
    ∃ b, cedarc_kernel.compiler.cand s m = ok (.Ok b) := by
  unfold cedarc_kernel.compiler.cand
  obtain ⟨b, hb, -⟩ := spec_ok_exists (worth_spec s)
  rw [hb, Std.bind_ok]
  cases b
  · exact ⟨_, rfl⟩
  obtain ⟨b1, hb1, -⟩ := spec_ok_exists (dead_everywhere_spec s)
  simp only [↓reduceIte, hb1, Std.bind_ok]
  cases b1
  · obtain ⟨o, ho, -⟩ := spec_ok_exists (fold_b_spec s)
    simp only [Bool.false_eq_true, ↓reduceIte, ho, Std.bind_ok]
    cases o
    · obtain ⟨c, hc, -⟩ := spec_ok_exists (occ_ge2_spec s m)
      simp [hc]
    · simp
  · simp

/-- `cands ctx m` returns `Ok` when the leftmost path of the related Lean expression fits. -/
theorem cands_fwd {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    (ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared) (hb : (Compiler.leftPath m').length ≤ Usize.max) :
    ∃ r, cedarc_kernel.compiler.cands ctx m = ok (.Ok r) := by
  unfold cedarc_kernel.compiler.cands
  obtain ⟨n, hn⟩ := left_path_len_fwd _ rfl hm hb
  rw [hn, Std.bind_ok]
  dsimp only
  obtain ⟨k, hk, -⟩ := spec_ok_exists (unshared_len_spec ctx m n)
  rw [hk, Std.bind_ok]
  have : ∀ q (kept : alloc.vec.Vec Usize) (i : Usize), k.val - i.val = q → kept.val.length ≤ i.val →
      ∃ r, cedarc_kernel.compiler.cands_loop m k kept i = ok (.Ok r) := by
    intro q
    induction q with
    | zero =>
      intro kept i hq hk
      rw [cedarc_kernel.compiler.cands_loop.eq_1]
      have : ¬ i < k := by rw [UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte]
      obtain ⟨v, hv, -⟩ := spec_ok_exists (rev_idx_spec kept)
      rw [hv, Std.bind_ok]; exact ⟨_, rfl⟩
    | succ q ih =>
      intro kept i hq hk
      rw [cedarc_kernel.compiler.cands_loop.eq_1]
      have hi : i < k := by rw [UScalar.lt_equiv]; omega
      simp only [hi, ↓reduceIte]
      have hkm := k.hBounds
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by scalar_tac)
      obtain ⟨o, ho, -⟩ := spec_ok_exists (left_at_spec m i)
      rw [ho, Std.bind_ok]
      cases o with
      | none => simp only [hi1, Std.bind_ok]; exact ih kept i1 (by omega) (by omega)
      | some s =>
        obtain ⟨b, hb⟩ := cand_ok s m
        simp only [hb, Std.bind_ok]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hi1]
          exact ih kept i1 (by omega) (by omega)
        · obtain ⟨k1, hk1, ek1⟩ := push_ok kept i (by scalar_tac)
          simp only [↓reduceIte, hk1, Std.bind_ok, hi1]
          exact ih k1 i1 (by omega) (by rw [ek1]; simp; omega)
  exact this _ _ 0#usize rfl (by simp)

theorem splits_shape_spec (m : cedarc_kernel.types.MTypedExpr) :
    cedarc_kernel.compiler.splits_shape m ⦃ _ => True ⦄ := by
  unfold cedarc_kernel.compiler.splits_shape
  cases m <;> tot2

theorem splits_shape_ex (m : cedarc_kernel.types.MTypedExpr) :
    ∃ b, cedarc_kernel.compiler.splits_shape m = ok b := by
  obtain ⟨b, hb, -⟩ := spec_ok_exists (splits_shape_spec m); exact ⟨b, hb⟩

/-- `splits ctx m` returns `Ok` when the leftmost path of the related Lean expression fits. -/
theorem splits_fwd {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    (ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared) (hb : (Compiler.leftPath m').length ≤ Usize.max) :
    ∃ r, cedarc_kernel.compiler.splits ctx m = ok (.Ok r) := by
  unfold cedarc_kernel.compiler.splits
  obtain ⟨d, hd, -⟩ := spec_ok_exists (dead_everywhere_spec m)
  rw [hd, Std.bind_ok]
  cases d
  · obtain ⟨o, ho, -⟩ := spec_ok_exists (fold_b_spec m)
    simp only [ho, Std.bind_ok]
    cases o
    · obtain ⟨l, hl, -⟩ := spec_ok_exists (lookup_m_spec ctx m)
      simp only [hl, Std.bind_ok]
      cases l
      · obtain ⟨cs, hcs⟩ := cands_fwd hm ctx hb
        simp only [hcs, Std.bind_ok]
        obtain ⟨b, hb'⟩ := splits_shape_ex m
        simp only [hb', Std.bind_ok]
        simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte, Option.isNone_none]
        by_cases hc : cs.len = 0#usize
        · simp only [hc, ↓reduceIte]; exact ⟨_, rfl⟩
        · simp only [hc, ↓reduceIte]; exact ⟨_, rfl⟩
      · simp
    · simp
  · simp

/-- `shift ctx` returns `Ok` when every depth of `ctx` plus one fits. -/
theorem shift_fwd (ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared)
    (hd : ∀ s ∈ ctx.val, s.depth.val + 1 ≤ Usize.max) :
    ∃ r, cedarc_kernel.compiler.shift ctx = ok (.Ok r) := by
  unfold cedarc_kernel.compiler.shift
  have hl := vec_len_le ctx
  have : ∀ q (out : alloc.vec.Vec cedarc_kernel.compiler.Shared) (i : Usize), ctx.val.length - i.val = q →
      out.val.length ≤ i.val → ∃ r, cedarc_kernel.compiler.shift_loop ctx out i = ok (.Ok r) := by
    intro q
    induction q with
    | zero =>
      intro out i hq ho
      rw [cedarc_kernel.compiler.shift_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len ctx := by rw [usize_lt_len]; omega
      simp [this]
    | succ q ih =>
      intro out i hq ho
      rw [cedarc_kernel.compiler.shift_loop.eq_1]
      have hi : i < alloc.vec.Vec.len ctx := by rw [usize_lt_len]; omega
      have hi' : i.val < ctx.val.length := by omega
      simp only [hi, ↓reduceIte, index_ok _ _ hi', Std.bind_ok]
      obtain ⟨d, hdd, -⟩ := add_nat_fwd (ctx.val[i.val]).depth 1#usize
        (by have := hd _ (List.getElem_mem hi'); simpa using this)
      simp only [hdd, Std.bind_ok]
      simp only [alloc.rc.Rc.Insts.CoreCloneClone.clone, Std.bind_ok]
      apply push_bind_ex out _ (by omega)
      intro o1 eo1
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      rw [hi1, Std.bind_ok]
      exact ih o1 i1 (by omega) (by omega)
  exact this _ _ 0#usize rfl (by simp)

/-- `bind_ctx e ctx` returns `Ok` when every depth of `ctx` plus one fits and `ctx` has fewer
    than `Usize.max` entries. -/
theorem bind_ctx_fwd (e : alloc.rc.Rc cedarc_kernel.types.Expr)
    (ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared)
    (hd : ∀ s ∈ ctx.val, s.depth.val + 1 ≤ Usize.max) (hl : ctx.val.length < Usize.max) :
    ∃ r, cedarc_kernel.compiler.bind_ctx e ctx = ok (.Ok r) := by
  unfold cedarc_kernel.compiler.bind_ctx
  obtain ⟨o0, ho0, eo0⟩ := push_ok (alloc.vec.Vec.new cedarc_kernel.compiler.Shared)
    ({ e := e, depth := 0#usize } : cedarc_kernel.compiler.Shared) (by simp; omega)
  rw [ho0, Std.bind_ok]
  have : ∀ q (out : alloc.vec.Vec cedarc_kernel.compiler.Shared) (i : Usize), ctx.val.length - i.val = q →
      out.val.length ≤ i.val + 1 → ∃ r, cedarc_kernel.compiler.bind_ctx_loop ctx out i = ok (.Ok r) := by
    intro q
    induction q with
    | zero =>
      intro out i hq ho
      rw [cedarc_kernel.compiler.bind_ctx_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len ctx := by rw [usize_lt_len]; omega
      simp [this]
    | succ q ih =>
      intro out i hq ho
      rw [cedarc_kernel.compiler.bind_ctx_loop.eq_1]
      have hi : i < alloc.vec.Vec.len ctx := by rw [usize_lt_len]; omega
      have hi' : i.val < ctx.val.length := by omega
      simp only [hi, ↓reduceIte, index_ok _ _ hi', Std.bind_ok]
      obtain ⟨d, hdd, -⟩ := add_nat_fwd (ctx.val[i.val]).depth 1#usize
        (by have := hd _ (List.getElem_mem hi'); simpa using this)
      simp only [hdd, Std.bind_ok]
      simp only [alloc.rc.Rc.Insts.CoreCloneClone.clone, Std.bind_ok]
      apply push_bind_ex out _ (by omega)
      intro o1 eo1
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      rw [hi1, Std.bind_ok]
      exact ih o1 i1 (by omega) (by omega)
  exact this _ _ 0#usize rfl (by rw [eo0]; simp)

theorem clone_sctx_ex (ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared) :
    ∃ r, cedarc_kernel.compiler.clone_sctx ctx = ok r := by
  unfold cedarc_kernel.compiler.clone_sctx
  have hl := vec_len_le ctx
  obtain ⟨r, hr, -⟩ := spec_ok_exists (wloop ctx.val.length
    (fun out i => cedarc_kernel.compiler.clone_sctx_loop ctx out i)
    (fun out i => out.val.length ≤ i.val) (fun out i _ hi => by
      rw [cedarc_kernel.compiler.clone_sctx_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len ctx := by rw [usize_lt_len]; omega
      simp [this]) (fun out i ho hi ih => by
      rw [cedarc_kernel.compiler.clone_sctx_loop.eq_1]
      have hi1 : i < alloc.vec.Vec.len ctx := by rw [usize_lt_len]; omega
      simp only [hi1, ↓reduceIte, index_ok _ _ hi, Std.bind_ok]
      simp only [alloc.rc.Rc.Insts.CoreCloneClone.clone, Std.bind_ok]
      refine tot_bind_push out _ (by omega) (fun o1 eo1 => ?_)
      obtain ⟨i1, hi1', ei1⟩ := add1_ok i (by omega)
      rw [hi1', Std.bind_ok]
      exact ih o1 i1 (by omega) ei1) (alloc.vec.Vec.new _) 0#usize (by simp))
  exact ⟨r, hr⟩

theorem rec_keys_ex (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.MTypedExpr)) :
    ∃ r, cedarc_kernel.compiler.rec_keys axs = ok r := by
  unfold cedarc_kernel.compiler.rec_keys
  have hl := vec_len_le axs
  obtain ⟨r, hr, -⟩ := spec_ok_exists (wloop axs.val.length
    (fun out i => cedarc_kernel.compiler.rec_keys_loop axs out i)
    (fun out i => out.val.length ≤ i.val) (fun out i _ hi => by
      rw [cedarc_kernel.compiler.rec_keys_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len axs := by rw [usize_lt_len]; omega
      simp [this]) (fun out i ho hi ih => by
      rw [cedarc_kernel.compiler.rec_keys_loop.eq_1]
      have hi1 : i < alloc.vec.Vec.len axs := by rw [usize_lt_len]; omega
      simp only [hi1, ↓reduceIte]
      have hidx := index_ok axs i hi
      generalize (axs.val[i.val]'hi) = q at hidx
      obtain ⟨v, me⟩ := q
      rw [hidx, Std.bind_ok]
      simp only [Std.uncurry_apply_pair, clone_bytes_total, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out v (by omega)
      rw [ho1, Std.bind_ok]
      obtain ⟨i1, hi1', ei1⟩ := add1_ok i (by omega)
      rw [hi1', Std.bind_ok]
      exact ih o1 i1 (by rw [eo1]; simp; omega) ei1) (alloc.vec.Vec.new _) 0#usize (by simp))
  exact ⟨r, hr⟩

theorem ins_slots_fwd (xs : alloc.vec.Vec cedarc_kernel.bytecode.Instr) :
    ∃ r, cedarc_kernel.compiler.ins_slots xs = ok r := by
  unfold cedarc_kernel.compiler.ins_slots
  have hl := vec_len_le xs
  obtain ⟨r, hr, -⟩ := spec_ok_exists (wloop xs.val.length
    (fun out i => cedarc_kernel.compiler.ins_slots_loop xs out i)
    (fun out i => out.val.length ≤ i.val) (fun out i _ hi => by
      rw [cedarc_kernel.compiler.ins_slots_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
      simp [this]) (fun out i ho hi ih => by
      rw [cedarc_kernel.compiler.ins_slots_loop.eq_1]
      have hi1 : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
      simp only [hi1, ↓reduceIte]
      have hidx := index_ok xs i hi
      generalize (xs.val[i.val]'hi) = x at hidx
      rw [hidx, Std.bind_ok, clone_instr_total, Std.bind_ok]
      refine tot_bind_push out _ (by omega) (fun o1 eo1 => ?_)
      obtain ⟨i1, hi1', ei1⟩ := add1_ok i (by omega)
      rw [hi1', Std.bind_ok]
      exact ih o1 i1 (by omega) ei1) (alloc.vec.Vec.new _) 0#usize (by simp))
  exact ⟨r, hr⟩

theorem push_slots_fwd (out xs : alloc.vec.Vec cedarc_kernel.compiler.Slot)
    (h : out.val.length + xs.val.length ≤ Usize.max) :
    ∃ r, cedarc_kernel.compiler.push_slots out xs = ok r := by
  unfold cedarc_kernel.compiler.push_slots
  have hl := vec_len_le xs
  obtain ⟨r, hr, -⟩ := spec_ok_exists (wloop xs.val.length
    (fun out i => cedarc_kernel.compiler.push_slots_loop out xs i)
    (fun o i => o.val.length + (xs.val.length - i.val) ≤ Usize.max ∧ i.val ≤ xs.val.length)
    (fun out i _ hi => by
      rw [cedarc_kernel.compiler.push_slots_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
      simp [this]) (fun o i ho hi ih => by
      rw [cedarc_kernel.compiler.push_slots_loop.eq_1]
      have hi1 : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
      simp only [hi1, ↓reduceIte]
      have hidx := index_ok xs i hi
      generalize (xs.val[i.val]'hi) = x at hidx
      rw [hidx, Std.bind_ok]
      have hc : cedarc_kernel.compiler.clone_slot x = ok x := by
        unfold cedarc_kernel.compiler.clone_slot
        cases x <;> simp [clone_instr_total]
      rw [hc, Std.bind_ok]
      refine tot_bind_push o _ (by omega) (fun o1 eo1 => ?_)
      obtain ⟨i1, hi1', ei1⟩ := add1_ok i (by omega)
      rw [hi1', Std.bind_ok]
      exact ih o1 i1 ⟨by omega, by omega⟩ ei1) out 0#usize ⟨by simpa using h, by simp⟩)
  exact ⟨r, hr⟩

theorem fill_fwd (l : Usize) (xs : alloc.vec.Vec cedarc_kernel.compiler.Slot) :
    ∃ r, cedarc_kernel.compiler.fill l xs = ok r := by
  unfold cedarc_kernel.compiler.fill
  have hl := vec_len_le xs
  obtain ⟨r, hr, -⟩ := spec_ok_exists (wloop xs.val.length
    (fun out i => cedarc_kernel.compiler.fill_loop l xs out i)
    (fun out i => out.val.length ≤ i.val) (fun out i _ hi => by
      rw [cedarc_kernel.compiler.fill_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
      simp [this]) (fun out i ho hi ih => by
      rw [cedarc_kernel.compiler.fill_loop.eq_1]
      have hi1 : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
      simp only [hi1, ↓reduceIte]
      have hidx := index_ok xs i hi
      generalize (xs.val[i.val]'hi) = x at hidx
      rw [hidx, Std.bind_ok]
      cases x <;> dsimp only <;> (try simp only [clone_instr_total, Std.bind_ok]) <;>
        refine tot_bind_push out _ (by omega) (fun o1 eo1 => ?_) <;>
        (obtain ⟨i1, hi1', ei1⟩ := add1_ok i (by omega)) <;>
        (rw [hi1', Std.bind_ok]) <;>
        exact ih o1 i1 (by omega) ei1) (alloc.vec.Vec.new _) 0#usize (by simp))
  exact ⟨r, hr⟩

theorem push_instrs_fwd (out xs : alloc.vec.Vec cedarc_kernel.bytecode.Instr)
    (h : out.val.length + xs.val.length ≤ Usize.max) :
    ∃ r, cedarc_kernel.compiler.push_instrs out xs = ok r := by
  unfold cedarc_kernel.compiler.push_instrs alloc.vec.Vec.append
  have h' : out.length + xs.length ≤ Usize.max := by simpa [alloc.vec.Vec.length] using h
  simp only [h', ↓reduceDIte, Std.bind_ok]
  exact ⟨_, rfl⟩

theorem patch_holes_fwd (out : alloc.vec.Vec cedarc_kernel.bytecode.Instr) (p l : Usize)
    (xs : alloc.vec.Vec cedarc_kernel.compiler.Slot) (hp : p.val + xs.val.length ≤ out.val.length) :
    ∃ r, cedarc_kernel.compiler.patch_holes out p l xs = ok (.Ok r) := by
  unfold cedarc_kernel.compiler.patch_holes
  have hol := vec_len_le out
  have : ∀ q (o : alloc.vec.Vec cedarc_kernel.bytecode.Instr) (k : Usize), xs.val.length - k.val = q →
      o.val.length = out.val.length →
      ∃ r, cedarc_kernel.compiler.patch_holes_loop p l xs o k = ok (.Ok r) := by
    intro q
    induction q with
    | zero =>
      intro o k hq ho
      rw [cedarc_kernel.compiler.patch_holes_loop.eq_1]
      have : ¬ k < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
      simp [this]
    | succ q ih =>
      intro o k hq ho
      rw [cedarc_kernel.compiler.patch_holes_loop.eq_1]
      have hk : k < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
      have hk' : k.val < xs.val.length := by omega
      simp only [hk, ↓reduceIte, index_ok _ _ hk', Std.bind_ok]
      obtain ⟨k1, hk1, ek1⟩ := add1_ok k (by have := vec_len_le xs; omega)
      generalize xs.val[k.val] = s
      cases s with
      | Ins x => simp only [Std.bind_ok, hk1]; exact ih o k1 (by omega) ho
      | Jf =>
        simp only [Std.bind_ok]
        obtain ⟨pk, hpk, epk⟩ := add_nat_fwd p k (by omega)
        simp only [hpk, Std.bind_ok]
        obtain ⟨o1, ho1⟩ := set_instr_fwd o pk (.JmpIfFalse l) (by omega)
        simp only [ho1, Std.bind_ok, hk1]
        exact ih o1 k1 (by omega) (by rw [set_instr_ok ho1, List.length_set]; exact ho)
      | Jt =>
        simp only [Std.bind_ok]
        obtain ⟨pk, hpk, epk⟩ := add_nat_fwd p k (by omega)
        simp only [hpk, Std.bind_ok]
        obtain ⟨o1, ho1⟩ := set_instr_fwd o pk (.JmpIfTrue l) (by omega)
        simp only [ho1, Std.bind_ok, hk1]
        exact ih o1 k1 (by omega) (by rw [set_instr_ok ho1, List.length_set]; exact ho)
  exact this _ out 0#usize rfl rfl

theorem patch_holes_len {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {p l : Usize}
    {xs : alloc.vec.Vec cedarc_kernel.compiler.Slot} {r}
    (h : cedarc_kernel.compiler.patch_holes out p l xs = ok (.Ok r)) : r.val.length = out.val.length := by
  unfold cedarc_kernel.compiler.patch_holes at h
  have : ∀ q (o : alloc.vec.Vec cedarc_kernel.bytecode.Instr) (k : Usize) r, xs.val.length - k.val = q →
      cedarc_kernel.compiler.patch_holes_loop p l xs o k = ok (.Ok r) → r.val.length = o.val.length := by
    intro q
    induction q with
    | zero =>
      intro o k r hq h
      rw [cedarc_kernel.compiler.patch_holes_loop.eq_1] at h
      split at h
      · rename_i hk; rw [usize_lt_len] at hk; omega
      · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h; rfl
    | succ q ih =>
      intro o k r hq h
      rw [cedarc_kernel.compiler.patch_holes_loop.eq_1] at h
      split at h
      · rename_i hk; rw [usize_lt_len] at hk
        obtain ⟨s, hs, h1⟩ := bind_eq_ok h
        obtain ⟨x, hx, h2⟩ := bind_eq_ok h1
        cases x with
        | none =>
          obtain ⟨k1, hk1, h3⟩ := bind_eq_ok h2
          exact ih o k1 r (by have := add1_eq_ok hk1; omega) h3
        | some i1 =>
          obtain ⟨r1, hr1, h3⟩ := bind_eq_ok h2
          cases r1 with
          | Err _ => simp at h3
          | Ok pk =>
            obtain ⟨r2, hr2, h4⟩ := bind_eq_ok h3
            cases r2 with
            | Err _ => simp at h4
            | Ok o1 =>
              obtain ⟨k1, hk1, h5⟩ := bind_eq_ok h4
              rw [ih o1 k1 r (by have := add1_eq_ok hk1; omega) h5, set_instr_ok hr2, List.length_set]
      · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h; rfl
  exact this _ out 0#usize r rfl h

/-- `short_end out off p ai v` returns `Ok` when the two instructions it pushes fit and the
    holes of `ai`, pushed at `p`, are in `out`. -/
theorem short_end_fwd (out : alloc.vec.Vec cedarc_kernel.bytecode.Instr) (off p : Usize)
    (ai : alloc.vec.Vec cedarc_kernel.compiler.Slot) (v : Bool)
    (h : off.val + out.val.length + 2 ≤ Usize.max) (hp : p.val + ai.val.length ≤ out.val.length) :
    ∃ r, cedarc_kernel.compiler.short_end out off p ai v = ok (.Ok r) := by
  unfold cedarc_kernel.compiler.short_end
  obtain ⟨a1, ha1, ea1⟩ := add_nat_fwd off (alloc.vec.Vec.len out) (by rw [len_val]; omega)
  simp only [ha1, Std.bind_ok]
  obtain ⟨l1, hl1, el1⟩ := add_nat_fwd a1 1#usize (by simp; rw [len_val] at ea1; omega)
  simp only [hl1, Std.bind_ok]
  obtain ⟨le, hle, ele⟩ := add_nat_fwd l1 1#usize (by simp; rw [len_val] at ea1; simp at el1; omega)
  simp only [hle, Std.bind_ok]
  obtain ⟨o1, ho1⟩ := patch_holes_fwd out p l1 ai hp
  simp only [ho1, Std.bind_ok]
  have eo1 := patch_holes_len ho1
  obtain ⟨o2, ho2, eo2⟩ := push_instr_fwd o1 (.Jmp le) (by omega)
  simp only [ho2, Std.bind_ok]
  obtain ⟨o3, ho3, -⟩ := push_instr_fwd o2 (.PushBool v) (by rw [eo2]; simp; omega)
  simp only [ho3, Std.bind_ok]
  exact ⟨_, rfl⟩

end CedarcProofs
