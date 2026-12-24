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

import CedarcProofs.TotalRead

/-!
# Totality of the readers of `relink.rs`

The converse of `Relink.lean` for the readers of the compiled policy set: when a Lean reader returns
a value from an offset, the Rust reader returns `Ok` from the same offset, with a related value and
the same next offset. The vectors the readers build hold at most one item per byte or per count read
from the buffer, so they need no bound beyond the length of the buffer.
-/
open Aeneas Aeneas.Std Result
open CommonProofs (usub_ok uadd_ok)
open Cedarx.Packed
open Cedarc Cedarc.Read Cedarc.Proof Cedarc.Schema

namespace CedarcProofs

open Lean Elab Tactic in
elab "rl_unfold_at" i:ident "at" h:ident : tactic => do
  let n := (Lean.Name.mkNum `_private.CedarcSpec.Exec.Relink 0) ++ `Cedarc ++ i.getId
  evalTactic (← `(tactic| unfold $(mkIdent n):ident at $h:ident))

/-- A total Rust reader that is related to the Lean reader returns the related value at the same
    offset. -/
theorem tot_rel {T β : Type} {g : Usize → Result (core.result.Result (T × Usize) cedarc_kernel.err.ReadErr)}
    {F : R β} {Rl : T → β → Prop} (ht : RdTot g F) (hr : RdOk g F Rl) {p : Usize} {y : β} {q : Nat}
    (h : F.run p.val = .ok (y, q)) : ∃ x q', g p = ok (.Ok (x, q')) ∧ q'.val = q ∧ Rl x y := by
  obtain ⟨x, q', hx⟩ := ht p y q h
  obtain ⟨y', hy', r⟩ := hr p x q' hx
  rw [h] at hy'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hy'
  obtain ⟨rfl, hq⟩ := hy'
  exact ⟨x, q', hx, hq.symm, r⟩

theorem u8_tot_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') {p : Usize}
    {y : UInt8} {q : Nat} (h : (u8 b').run p.val = .ok (y, q)) :
    ∃ x q', cedarc_kernel.read.u8 b p = ok (.Ok (x, q')) ∧ q'.val = q ∧ toU8 x = y :=
  tot_rel (u8_tot hb) (read_u8_rel hb) h

theorem u32_tot_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') {p : Usize}
    {y : Nat} {q : Nat} (h : (u32 b').run p.val = .ok (y, q)) :
    ∃ x q', cedarc_kernel.read.u32 b p = ok (.Ok (x, q')) ∧ q'.val = q ∧ x.val = y :=
  tot_rel (u32_tot hb) (read_u32_rel hb) h

theorem str_tot_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') {p : Usize}
    {y : String} {q : Nat} (h : (str b').run p.val = .ok (y, q)) :
    ∃ x q', cedarc_kernel.read.str b p = ok (.Ok (x, q')) ∧ q'.val = q ∧ RStr x y :=
  tot_rel (str_tot hb) (read_str_rel hb) h

theorem bytes_tot_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') {n : Usize}
    {p : Usize} {y : ByteArray} {q : Nat} (h : (bytes b' n.val).run p.val = .ok (y, q)) :
    ∃ x q', cedarc_kernel.read.bytes b n p = ok (.Ok (x, q')) ∧ q'.val = q ∧ RBytes x y :=
  tot_rel (bytes_tot hb n) (read_bytes_rel hb n) h

/-! ### Codes -/

/-- `x : U8` is `n` when its `UInt8` is. -/
theorem u8_eq_of_toU8 {x : Std.U8} {n : Nat} (hn : n < 256) (e : toU8 x = n.toUInt8) : x.val = n := by
  have := congrArg UInt8.toNat e
  simpa [toU8, Nat.mod_eq_of_lt hn] using this

theorem rd_effect_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.relink.rd_effect b) ((rl% rdEffect) b') := by
  intro p y q h
  rl_unfold_at rdEffect at h
  obtain ⟨c, q1, h1, h⟩ := run_bind_ok_inv h
  obtain ⟨x, q', hx, hq, hc⟩ := u8_tot_rel hb h1
  unfold cedarc_kernel.relink.rd_effect
  rw [hx]
  simp only [Std.bind_ok]
  subst hc
  split at h
  · rename_i e
    have : x = 0#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 0) (by omega) e)
    subst this; exact ⟨_, _, rfl⟩
  · rename_i e
    have : x = 1#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 1) (by omega) e)
    subst this; exact ⟨_, _, rfl⟩
  · simp at h

theorem rd_test_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.relink.rd_test b) ((rl% rdTest) b') := by
  intro p y q h
  rl_unfold_at rdTest at h
  obtain ⟨c, q1, h1, h⟩ := run_bind_ok_inv h
  obtain ⟨x, q', hx, hq, hc⟩ := u8_tot_rel hb h1
  unfold cedarc_kernel.relink.rd_test
  rw [hx]
  simp only [Std.bind_ok]
  subst hc
  split at h
  · rename_i e
    have : x = 0#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 0) (by omega) e)
    subst this; exact ⟨_, _, rfl⟩
  · rename_i e
    have : x = 1#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 1) (by omega) e)
    subst this; exact ⟨_, _, rfl⟩
  · rename_i e
    have : x = 2#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 2) (by omega) e)
    subst this; exact ⟨_, _, rfl⟩
  · simp at h

theorem rd_kind_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.relink.rd_kind b) ((rl% rdKind) b') := by
  intro p y q h
  rl_unfold_at rdKind at h
  obtain ⟨c, q1, h1, h⟩ := run_bind_ok_inv h
  obtain ⟨x, q', hx, hq, hc⟩ := u8_tot_rel hb h1
  unfold cedarc_kernel.relink.rd_kind
  rw [hx]
  simp only [Std.bind_ok]
  subst hc
  split at h
  · rename_i e
    have : x = 0#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 0) (by omega) e)
    subst this; exact ⟨_, _, rfl⟩
  · rename_i e
    have : x = 1#uscalar := UScalar.eq_of_val_eq (u8_eq_of_toU8 (n := 1) (by omega) e)
    subst this; exact ⟨_, _, rfl⟩
  · simp at h

theorem rd_policy_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.relink.rd_policy b) ((rl% rdPolicy) b') := by
  intro p y q h
  rl_unfold_at rdPolicy at h
  obtain ⟨id, q1, h1, h⟩ := run_bind_ok_inv h
  obtain ⟨e, q2, h2, h⟩ := run_bind_ok_inv h
  obtain ⟨x1, q1', hx1, hq1, r1⟩ := str_tot_rel hb h1
  rw [← hq1] at h2
  obtain ⟨x2, q2', hx2, hq2, r2⟩ :=
    tot_rel (rd_effect_tot hb) (rd_effect_rel hb) h2
  unfold cedarc_kernel.relink.rd_policy
  rw [hx1]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  rw [hx2]
  simp only [Std.bind_ok]
  exact ⟨_, _, rfl⟩

theorem rd_policy_inst_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.relink.RdPolicy.Insts.Cedarc_kernelReadRdPairVecU8Effect.rd () b)
      ((rl% rdPolicy) b') :=
  rd_policy_tot hb

/-- Rewrite the call that returned `hx` in a goal about a Rust reader. -/
macro "rrw " hx:ident : tactic =>
  `(tactic| (rw [$hx:ident]; simp only [Std.bind_ok, Std.uncurry_apply_pair]))

theorem lift_error_bind_run {α β : Type} (e : String) (f : α → R β) (p : Nat) (y : β × Nat) :
    ¬ ((StateT.lift (Except.error e : Except String α) >>= f : R β).run p = .ok y) := by
  intro h
  simp only [StateT.run, StateT.bind, StateT.lift, Except.bind] at h
  cases h

theorem rd_sections_loop_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') (n : Usize) :
    ∀ (k : Nat) (ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)) lsec (last q i : Usize) y q',
      n.val - i.val = k → ss.val.length ≤ i.val →
      ((rl% rdSections) b' k last.val).run q.val = .ok (y, q') →
      ∃ x q'', cedarc_kernel.relink.rd_sections_loop b n ss lsec last q i = ok (.Ok (x, q'')) := by
  intro k
  induction k with
  | zero =>
    intro ss lsec last q i y q' hk hss h
    rw [cedarc_kernel.relink.rd_sections_loop.eq_1]
    split
    · rename_i hlt; have : i.val < n.val := hlt; omega
    · exact ⟨_, _, rfl⟩
  | succ k ih =>
    intro ss lsec last q i y q' hk hss h
    rw [cedarc_kernel.relink.rd_sections_loop.eq_1]
    split
    swap
    · rename_i hlt; have : ¬ i.val < n.val := hlt; omega
    rename_i hlt
    have hlt' : i.val < n.val := hlt
    rl_unfold_at rdSections at h
    obtain ⟨p0, q0, h0, hA⟩ := run_bind_ok_inv h
    obtain ⟨id, q1, h1, hB⟩ := run_bind_ok_inv hA
    obtain ⟨len, q2, h2, hC⟩ := run_bind_ok_inv hB
    obtain ⟨s, q3, h3, h⟩ := run_bind_ok_inv hC
    clear hA hB hC
    rw [run_get] at h0
    simp only [Except.ok.injEq, Prod.mk.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    obtain ⟨id', q1', hid, hq1, rid⟩ := u32_tot_rel hb h1
    rw [← hq1] at h2
    obtain ⟨len', q2', hlen, hq2, rlen⟩ := u32_tot_rel hb h2
    rw [← rlen, ← hq2] at h3
    obtain ⟨s', q3', hs, hq3, rs⟩ := bytes_tot_rel hb h3
    rw [← hq3] at h
    by_cases hle : id ≤ last.val
    · exfalso
      simp only [hle, ↓reduceIte] at h
      simp [StateT.run_bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, StateT.run] at h
      exact lift_error_bind_run _ _ _ _ h
    simp only [hle, ↓reduceIte] at h
    have hle' : ¬ id' ≤ last := by rw [UScalar.le_equiv]; omega
    have hlt32 := u32_run_lt h1
    have hbv := cast_u32_bv rid hlt32
    have hn := n.hBounds
    have hi1 := (add1_ok i (by scalar_tac))
    obtain ⟨i1, hi1, ei1⟩ := hi1
    have hbv32 : ((UScalar.cast .U32 id').bv = id.toUInt32.toBitVec) := cast_u32_bv rid hlt32
    split at h
    · rename_i hsl
      have hsl' : (UScalar.cast .U32 id' : Std.U32) = cedarc_kernel.wire.SECTION_LINKS :=
        (u32_eq_iff (c' := Wire.sectionLinks) hbv (by simp [cedarc_kernel.wire.SECTION_LINKS, Wire.sectionLinks])).mpr
          (by simpa using hsl)
      obtain ⟨r, qr, hr, -⟩ := run_bind_ok_inv h
      cases lsec with
      | none =>
        obtain ⟨x, q'', hx⟩ := ih ss (some s') id' q3' i1 r qr (by omega) (by omega)
          (by rw [rid]; exact hr)
        exact ⟨x, q'', by
          simp only [hid, hlen, hs, hle', ↓reduceIte, lift, Std.bind_ok, Std.uncurry_apply_pair,
            hsl', hi1, hx]⟩
      | some l =>
        obtain ⟨x, q'', hx⟩ := ih ss (some l) id' q3' i1 r qr (by omega) (by omega)
          (by rw [rid]; exact hr)
        exact ⟨x, q'', by
          simp only [hid, hlen, hs, hle', ↓reduceIte, lift, Std.bind_ok, Std.uncurry_apply_pair,
            hsl', hi1, hx]⟩
    · rename_i hsl
      have hsl' : ¬ (UScalar.cast .U32 id' : Std.U32) = cedarc_kernel.wire.SECTION_LINKS := fun e =>
        hsl (by simpa using (u32_eq_iff (c' := Wire.sectionLinks) hbv (by simp [cedarc_kernel.wire.SECTION_LINKS,
          Wire.sectionLinks])).mp e)
      split at h
      · simp at h
      rename_i hc
      have hc' : (((UScalar.cast .U32 id' : Std.U32) &&& cedarc_kernel.wire.SECTION_CRITICAL) != 0#u32) =
          false := by
        have : id.toUInt32 &&& Wire.sectionCritical = 0 := by simpa using hc
        rw [bne_eq_false_iff_eq]
        apply UScalar.eq_of_val_eq
        have := congrArg UInt32.toBitVec this
        rw [UInt32.toBitVec_and] at this
        have e2 : ((UScalar.cast .U32 id' : Std.U32) &&& cedarc_kernel.wire.SECTION_CRITICAL).bv = 0#32 := by
          rw [UScalar.bv_and, hbv32]
          simpa [cedarc_kernel.wire.SECTION_CRITICAL, Wire.sectionCritical] using this
        have := congrArg BitVec.toNat e2
        simpa using this
      obtain ⟨r, qr, hr, -⟩ := run_bind_ok_inv h
      obtain ⟨o1, ho1, eo1⟩ := push_ok ss ((UScalar.cast .U32 id' : Std.U32), s')
        (by have := hn; scalar_tac)
      obtain ⟨x, q'', hx⟩ := ih o1 lsec id' q3' i1 r qr (by omega) (by rw [eo1]; simp; omega)
        (by rw [rid]; exact hr)
      exact ⟨x, q'', by
        simp only [hid, hlen, hs, hle', ↓reduceIte, lift, Std.bind_ok, Std.uncurry_apply_pair,
          hsl', hc', Bool.false_eq_true, ho1, hi1, hx]⟩

theorem rd_sections_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') (n : Usize) :
    ∀ (p : Usize) y q, ((rl% rdSections) b' n.val 0).run p.val = .ok (y, q) →
      ∃ x q', cedarc_kernel.relink.rd_sections b n p = ok (.Ok (x, q')) := by
  intro p y q h
  exact rd_sections_loop_tot hb n n.val _ none 0#usize p 0#usize y q (by simp) (by simp) h

theorem uadd_ex (x y : Usize) (h : x.val + y.val ≤ Usize.max) : ∃ z, x + y = ok z := by
  obtain ⟨z, hz, -⟩ := spec_ok_exists (UScalar.add_spec (x := x) (y := y) (by scalar_tac))
  exact ⟨z, hz⟩

theorem slot_count_tot (t u : cedarc_kernel.bytecode.SlotTest) :
    ∃ n, cedarc_kernel.relink.slot_count t u = ok n := by
  unfold cedarc_kernel.relink.slot_count cedarc_kernel.relink.test_count
  have h2 : (2 : Nat) < Usize.max := by scalar_tac
  cases t <;> cases u <;> simp <;> exact uadd_ex _ _ (by simp <;> omega)

theorem throw_bind_run {α β : Type} (e : String) (f : α → R β) (p : Nat) (y : β × Nat) :
    ¬ (((throw e : R α) >>= f).run p = .ok y) := by
  intro h
  simp [throw, throwThe, MonadExceptOf.throw] at h

theorem rd_template_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (cedarc_kernel.relink.rd_template b) ((rl% rdTemplate) b') := by
  intro p y q h
  rl_unfold_at rdTemplate at h
  obtain ⟨id, q1, h1, hA⟩ := run_bind_ok_inv h
  obtain ⟨e, q2, h2, hB⟩ := run_bind_ok_inv hA
  obtain ⟨pt, q3, h3, hC⟩ := run_bind_ok_inv hB
  obtain ⟨rt, q4, h4, hD⟩ := run_bind_ok_inv hC
  clear h hA hB hC
  obtain ⟨id', q1', hid, hq1, rid⟩ := str_tot_rel hb h1
  rw [← hq1] at h2
  obtain ⟨e', q2', he, hq2, re⟩ := tot_rel (rd_effect_tot hb) (rd_effect_rel hb) h2
  rw [← hq2] at h3
  obtain ⟨pt', q3', hpt, hq3, rpt⟩ := tot_rel (rd_test_tot hb) (rd_test_rel hb) h3
  rw [← hq3] at h4
  obtain ⟨rt', q4', hrt, hq4, rrt⟩ := tot_rel (rd_test_tot hb) (rd_test_rel hb) h4
  rw [← hq4] at hD
  by_cases hk0 : (rl% testCount) pt + (rl% testCount) rt = 0
  · exfalso
    simp only [hk0, ↓reduceIte] at hD
    exact throw_bind_run _ _ _ _ hD
  simp only [hk0, ↓reduceIte] at hD
  obtain ⟨n, q5, h5, hE⟩ := run_bind_ok_inv hD
  obtain ⟨blk, q6, h6, hF⟩ := run_bind_ok_inv hE
  obtain ⟨n', q5', hn, hq5, rn⟩ := u32_tot_rel hb h5
  rw [← rn, ← hq5] at h6
  obtain ⟨blk', q6', hblk, hq6, rblk⟩ := bytes_tot_rel hb h6
  obtain ⟨k, hk⟩ := slot_count_tot pt' rt'
  have ek := slot_count_ok hk
  have hk0' : ¬ k = 0#usize := by
    intro e0
    apply hk0
    rw [← rpt, ← rrt, ← ek, e0]; rfl
  unfold cedarc_kernel.relink.rd_template
  exact ⟨_, _, by simp only [hid, he, hpt, hrt, hk, hk0', ↓reduceIte, hn, hblk, Std.bind_ok,
    Std.uncurry_apply_pair]; rfl⟩

end CedarcProofs
