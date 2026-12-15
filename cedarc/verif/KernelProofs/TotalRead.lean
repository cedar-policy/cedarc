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
import KernelProofs.TotalSchemaArtifact
import KernelProofs.Relink

/-!
# Totality of the byte reader

The converse of `RdOk` (`Read.lean`): `RdTot g F` says that the Rust reader `g` returns `Ok`
from every offset where the Lean reader `F` returns a value; `RdOk` then relates the two values.
The readers push at most one item per byte or per count read from the buffer, so they need no
bound beyond the length of the buffer. `utf8_at_zero` is the case `utf8_at` returns `0`: the
byte at `i` does not start a valid UTF-8 sequence.
-/
open Aeneas Aeneas.Std Result
open CommonProofs (usub_ok uadd_ok)
open Cedarc.Read Cedarc.Proof
namespace KernelProofs
open cedarc_kernel

/-- A Rust reader `g` returns `Ok` wherever the Lean reader `F` returns a value. -/
def RdTot {T β : Type} (g : Usize → Result (core.result.Result (T × Usize) err.ReadErr))
    (F : R β) : Prop :=
  ∀ (p : Usize) y q, F.run p.val = .ok (y, q) → ∃ x q', g p = ok (.Ok (x, q'))

section
open ByteArray.utf8DecodeChar?

theorem utf8_at_zero {s : alloc.vec.Vec Std.U8} {d : ByteArray} (hs : RBytes s d) {i k : Usize}
    (h : cedarc_kernel.read.utf8_at s i = ok k) (hk : k.val = 0) (hj : i.val < d.size) :
    d.validateUTF8At i.val = false := by
  unfold cedarc_kernel.read.utf8_at at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨w, hw, h⟩ := bind_eq_ok h
  obtain ⟨hlt, rfl⟩ := index_eq_ok hw
  have hsz := rbytes_size hs
  have hW : d[i.val] = toU8 s.val[i.val] := rbytes_get hs hlt
  split at h
  · simp only [Result.ok.injEq] at h; subst h; simp at hk
  · rename_i h1
    split at h
    · rename_i h2
      obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
      have e4 := usub_ok hi4; simp only [len_val] at e4
      split at h
      · rename_i g4
        have g4' : 1 < i4.val := g4
        obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
        have e5 := add1_eq_ok hi5
        obtain ⟨x, hx, h⟩ := bind_eq_ok h
        obtain ⟨l5, rfl⟩ := index_eq_ok hx
        obtain ⟨c, hc, h⟩ := bind_eq_ok h
        have ec := is_cont_ok hc
        have hW1 : ∀ hj1 : i.val + 1 < d.size, d[i.val + 1] = toU8 s.val[i5.val] := by
          intro hj1; rw [rbytes_get hs (by omega)]; simp only [e5]
        refine vat_two_false hj (by rw [hW]; exact mask_of_ne h1) (by rw [hW]; exact mask_of h2) ?_
        intro hj1
        rw [hW, hW1 hj1]
        split at h
        · rename_i hc'
          obtain ⟨i9, hi9, h⟩ := bind_eq_ok h
          rw [shl_ok' _ _ (by decide) (by decide)] at hi9
          simp only [Result.ok.injEq] at hi9; subst hi9
          obtain ⟨y, hy, h⟩ := bind_eq_ok h
          obtain ⟨_, rfl⟩ := index_eq_ok hy
          split at h
          · simp only [Result.ok.injEq] at h; subst h; simp at hk
          · rename_i hr
            simp only [verify₂, ← ec, hc', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [toU32_le] at hr
            exact decide_eq_false hr
        · rename_i hc'
          simp only [verify₂, ← ec, hc', Bool.not_false, ↓reduceIte]
      · rename_i g4
        refine vat_two_false hj (by rw [hW]; exact mask_of_ne h1) (by rw [hW]; exact mask_of h2) ?_
        intro hj1; exfalso; have : ¬ 1 < i4.val := g4; omega
    · rename_i h2
      split at h
      · rename_i h3
        obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
        have e5 := usub_ok hi5; simp only [len_val] at e5
        split at h
        · rename_i g5
          have g5' : 2 < i5.val := g5
          obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
          have e6 := add1_eq_ok hi6
          obtain ⟨x, hx, h⟩ := bind_eq_ok h
          obtain ⟨_, rfl⟩ := index_eq_ok hx
          obtain ⟨c, hc, h⟩ := bind_eq_ok h
          have ec := is_cont_ok hc
          refine vat_three_false hj (by rw [hW]; exact mask_of_ne h1) (by rw [hW]; exact mask_of_ne h2)
            (by rw [hW]; exact mask_of h3) ?_
          intro hj2
          have hW1 : d[i.val + 1] = toU8 s.val[i6.val] := by
            rw [rbytes_get hs (by omega)]; simp only [e6]
          split at h
          · rename_i hc'
            obtain ⟨i8, hi8, h⟩ := bind_eq_ok h
            have e8 : i8.val = i.val + 2 := by have := uadd_ok hi8; simpa using this
            obtain ⟨y, hy, h⟩ := bind_eq_ok h
            obtain ⟨_, rfl⟩ := index_eq_ok hy
            obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
            have ec1 := is_cont_ok hc1
            have hW2 : d[i.val + 2] = toU8 s.val[i8.val] := by
              rw [rbytes_get hs (by omega)]; simp only [e8]
            rw [hW, hW1, hW2]
            split at h
            · rename_i hc1'
              obtain ⟨i12, hi12, h⟩ := bind_eq_ok h
              rw [shl_ok' _ _ (by decide) (by decide)] at hi12
              simp only [Result.ok.injEq] at hi12; subst hi12
              obtain ⟨y1, hy1, h⟩ := bind_eq_ok h
              obtain ⟨_, rfl⟩ := index_eq_ok hy1
              obtain ⟨i16, hi16, h⟩ := bind_eq_ok h
              rw [shl_ok' _ _ (by decide) (by decide)] at hi16
              simp only [Result.ok.injEq] at hi16; subst hi16
              obtain ⟨y2, hy2, h⟩ := bind_eq_ok h
              obtain ⟨_, rfl⟩ := index_eq_ok hy2
              simp only [verify₃, ← ec, ← ec1, hc', hc1', Bool.not_true, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte]
              split at h
              · rename_i hr
                split at h
                · simp only [Result.ok.injEq] at h; subst h; simp at hk
                · rename_i hr2
                  split at h
                  · simp only [Result.ok.injEq] at h; subst h; simp at hk
                  · rename_i hr3
                    rw [toU32_lt] at hr2 hr3
                    apply decide_eq_false
                    rintro ⟨-, h4 | h4⟩
                    · exact hr2 h4
                    · exact hr3 h4
              · rename_i hr
                rw [toU32_le] at hr
                apply decide_eq_false
                rintro ⟨h4, -⟩; exact hr h4
            · rename_i hc1'
              simp only [verify₃, ← ec, ← ec1, hc1', Bool.not_false, Bool.or_true, ↓reduceIte]
          · rename_i hc'
            rw [hW, hW1]
            simp only [verify₃, ← ec, hc', Bool.not_false, Bool.true_or, ↓reduceIte]
        · rename_i g5
          refine vat_three_false hj (by rw [hW]; exact mask_of_ne h1) (by rw [hW]; exact mask_of_ne h2)
            (by rw [hW]; exact mask_of h3) ?_
          intro hj2; exfalso; have : ¬ 2 < i5.val := g5; omega
      · rename_i h3
        split at h
        · rename_i h4
          obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
          have e6 := usub_ok hi6; simp only [len_val] at e6
          split at h
          · rename_i g6
            have g6' : 3 < i6.val := g6
            obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
            have e7 := add1_eq_ok hi7
            obtain ⟨x, hx, h⟩ := bind_eq_ok h
            obtain ⟨_, rfl⟩ := index_eq_ok hx
            obtain ⟨c, hc, h⟩ := bind_eq_ok h
            have ec := is_cont_ok hc
            refine vat_four_false hj (by rw [hW]; exact mask_of_ne h1) (by rw [hW]; exact mask_of_ne h2)
              (by rw [hW]; exact mask_of_ne h3) (by rw [hW]; exact mask_of h4) ?_
            intro hj3
            have hW1 : d[i.val + 1] = toU8 s.val[i7.val] := by
              rw [rbytes_get hs (by omega)]; simp only [e7]
            split at h
            · rename_i hc'
              obtain ⟨i9, hi9, h⟩ := bind_eq_ok h
              have e9 : i9.val = i.val + 2 := by have := uadd_ok hi9; simpa using this
              obtain ⟨y, hy, h⟩ := bind_eq_ok h
              obtain ⟨_, rfl⟩ := index_eq_ok hy
              obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
              have ec1 := is_cont_ok hc1
              have hW2 : d[i.val + 2] = toU8 s.val[i9.val] := by
                rw [rbytes_get hs (by omega)]; simp only [e9]
              split at h
              · rename_i hc1'
                obtain ⟨i11, hi11, h⟩ := bind_eq_ok h
                have e11 : i11.val = i.val + 3 := by have := uadd_ok hi11; simpa using this
                obtain ⟨z, hz, h⟩ := bind_eq_ok h
                obtain ⟨_, rfl⟩ := index_eq_ok hz
                obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
                have ec2 := is_cont_ok hc2
                have hW3 : d[i.val + 3] = toU8 s.val[i11.val] := by
                  rw [rbytes_get hs (by omega)]; simp only [e11]
                rw [hW, hW1, hW2, hW3]
                split at h
                · rename_i hc2'
                  obtain ⟨i15, hi15, h⟩ := bind_eq_ok h
                  rw [shl_ok' _ _ (by decide) (by decide)] at hi15
                  simp only [Result.ok.injEq] at hi15; subst hi15
                  obtain ⟨y1, hy1, h⟩ := bind_eq_ok h
                  obtain ⟨_, rfl⟩ := index_eq_ok hy1
                  obtain ⟨i19, hi19, h⟩ := bind_eq_ok h
                  rw [shl_ok' _ _ (by decide) (by decide)] at hi19
                  simp only [Result.ok.injEq] at hi19; subst hi19
                  obtain ⟨y2, hy2, h⟩ := bind_eq_ok h
                  obtain ⟨_, rfl⟩ := index_eq_ok hy2
                  obtain ⟨i24, hi24, h⟩ := bind_eq_ok h
                  rw [shl_ok' _ _ (by decide) (by decide)] at hi24
                  simp only [Result.ok.injEq] at hi24; subst hi24
                  obtain ⟨y3, hy3, h⟩ := bind_eq_ok h
                  obtain ⟨_, rfl⟩ := index_eq_ok hy3
                  simp only [verify₄, ← ec, ← ec1, ← ec2, hc', hc1', hc2', Bool.not_true,
                    Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                  split at h
                  · rename_i hr
                    split at h
                    · simp only [Result.ok.injEq] at h; subst h; simp at hk
                    · rename_i hr2
                      rw [toU32_le] at hr2
                      apply decide_eq_false; rintro ⟨-, h5⟩; exact hr2 h5
                  · rename_i hr
                    rw [toU32_le] at hr
                    apply decide_eq_false; rintro ⟨h5, -⟩; exact hr h5
                · rename_i hc2'
                  simp only [verify₄, ← ec, ← ec1, ← ec2, hc2', Bool.not_false, Bool.or_true, ↓reduceIte]
              · rename_i hc1'
                rw [hW, hW1, hW2]
                simp only [verify₄, ← ec, ← ec1, hc1', Bool.not_false, Bool.or_true, Bool.true_or,
                  ↓reduceIte]
            · rename_i hc'
              rw [hW, hW1]
              simp only [verify₄, ← ec, hc', Bool.not_false, Bool.true_or, ↓reduceIte]
          · rename_i g6
            refine vat_four_false hj (by rw [hW]; exact mask_of_ne h1) (by rw [hW]; exact mask_of_ne h2)
              (by rw [hW]; exact mask_of_ne h3) (by rw [hW]; exact mask_of h4) ?_
            intro hj3; exfalso; have : ¬ 3 < i6.val := g6; omega
        · rename_i h4
          exact vat_none hj (by rw [hW]; exact mask_of_ne h1) (by rw [hW]; exact mask_of_ne h2)
            (by rw [hW]; exact mask_of_ne h3) (by rw [hW]; exact mask_of_ne h4)

end

theorem utf8_at_spec (s : alloc.vec.Vec Std.U8) (i : Usize) (hi : i.val < s.val.length) :
    read.utf8_at s i ⦃ r => r.val ≤ s.val.length - i.val ⦄ := by
  unfold read.utf8_at read.is_cont
  step*

theorem validate_utf8_loop_spec (s : alloc.vec.Vec Std.U8) (i : Usize) (hi : i.val ≤ s.val.length) :
    read.validate_utf8_loop s i ⦃ _ => True ⦄ := by
  induction hm : s.val.length - i.val using Nat.strong_induction_on generalizing i with
  | _ m ih =>
    rw [read.validate_utf8_loop.eq_1]
    split
    · rename_i h; rw [usize_lt_len] at h
      obtain ⟨k, hk, ek⟩ := spec_ok_exists (utf8_at_spec s i h)
      rw [hk, Std.bind_ok]
      split
      · simp
      · rename_i hk0
        have hk0' : k.val ≠ 0 := fun e => hk0 (UScalar.eq_of_val_eq (by simpa using e))
        obtain ⟨i2, hi2, ei2⟩ := spec_ok_exists (UScalar.add_spec (x := i) (y := k)
          (by have := vec_len_le s; scalar_tac))
        rw [hi2, Std.bind_ok]
        exact ih (s.val.length - i2.val) (by omega) i2 (by omega) rfl
    · simp

theorem u8_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (read.u8 b) (u8 b') := by
  intro p y q h
  simp only [StateT.run, u8] at h
  split at h
  · rename_i hp
    rw [rbytes_size hb] at hp
    unfold read.u8
    have hp' : p < alloc.vec.Vec.len b := by rw [usize_lt_len]; exact hp
    obtain ⟨i2, hi2, -⟩ := add1_ok p (by have := vec_len_le b; omega)
    exact ⟨b.val[p.val], i2, by simp only [hp', ↓reduceIte, index_ok _ _ hp, hi2, Std.bind_ok]; rfl⟩
  · simp at h

theorem u32_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (read.u32 b) (u32 b') := by
  intro p y q h
  simp only [StateT.run, u32] at h
  split at h
  · rename_i hp
    rw [rbytes_size hb] at hp
    have : read.u32 b p ⦃ r => ∃ x q, r = .Ok (x, q) ⦄ := by
      unfold read.u32; have := vec_len_le b; step*
    obtain ⟨r, hr, x, q', rfl⟩ := spec_ok_exists this
    exact ⟨x, q', hr⟩
  · simp at h

theorem extract_loop_spec (b : alloc.vec.Vec Std.U8) (p n : Usize) (hpn : p.val + n.val ≤ b.val.length) :
    ∀ (out : alloc.vec.Vec Std.U8) (i : Usize), out.val.length = i.val → i.val ≤ n.val →
      read.extract_loop b p n out i ⦃ _ => True ⦄ := by
  intro out i ho hi
  have := vec_len_le b
  induction hm : n.val - i.val generalizing out i with
  | zero =>
    rw [read.extract_loop.eq_1]; split
    · rename_i h; have := (UScalar.lt_equiv i n).mp h; omega
    · simp
  | succ m ih =>
    rw [read.extract_loop.eq_1]; split
    · rename_i h; have := (UScalar.lt_equiv i n).mp h
      obtain ⟨j, hj, ej⟩ := spec_ok_exists (UScalar.add_spec (x := p) (y := i) (by scalar_tac))
      obtain ⟨o1, ho1, eo1⟩ := push_ok out b.val[j.val] (by omega)
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      simp only [hj, index_ok _ _ (show j.val < b.val.length by omega), ho1, hi1, Std.bind_ok]
      exact ih o1 i1 (by rw [eo1]; simp; omega) (by omega) (by omega)
    · simp

theorem bytes_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') (n : Usize) :
    RdTot (read.bytes b n) (bytes b' n.val) := by
  intro p y q h
  simp only [StateT.run, bytes] at h
  split at h
  · rename_i hp
    rw [rbytes_size hb] at hp
    unfold read.bytes
    have h1 : p ≤ alloc.vec.Vec.len b := by rw [UScalar.le_equiv]; simp; omega
    obtain ⟨i2, hi2, ei2⟩ := spec_ok_exists (UScalar.sub_spec (x := alloc.vec.Vec.len b) (y := p)
      (by simp; scalar_tac))
    simp at ei2
    have h2 : n ≤ i2 := by rw [UScalar.le_equiv]; omega
    obtain ⟨v, hv, -⟩ := spec_ok_exists (extract_loop_spec b p n (by omega) (alloc.vec.Vec.new _) 0#usize
      (by simp) (by simp))
    obtain ⟨i3, hi3, -⟩ := spec_ok_exists (UScalar.add_spec (x := p) (y := n)
      (by have := vec_len_le b; scalar_tac))
    exact ⟨v, i3, by simp only [h1, ↓reduceIte, hi2, Std.bind_ok, h2, read.extract, hv, hi3]⟩
  · simp at h

theorem validate_utf8_loop_true {s : alloc.vec.Vec Std.U8} {d : ByteArray} (hs : RBytes s d) :
    ∀ (n : Nat) (i : Usize), d.size - i.val < n → ∀ (hi : i.val ≤ d.size),
      ByteArray.validateUTF8.go d i.val hi = true → read.validate_utf8_loop s i = ok true := by
  have hsz := rbytes_size hs
  intro n
  induction n with
  | zero => intro i hn; omega
  | succ m ih =>
    intro i hn hi hg
    rw [read.validate_utf8_loop.eq_1]
    split
    · rename_i h; rw [usize_lt_len] at h
      obtain ⟨k, hk, ek⟩ := spec_ok_exists (utf8_at_spec s i h)
      rw [hk, Std.bind_ok]
      have hj : i.val < d.size := by omega
      by_cases hk0 : k.val = 0
      · have := utf8_at_zero hs hk hk0 hj
        rw [go_bad hj this hi] at hg; cases hg
      · have hk0' : k ≠ 0#usize := fun e => hk0 (by simp [e])
        simp only [hk0', ↓reduceIte]
        obtain ⟨hj', hv, ek'⟩ := utf8_at_ok hs hk hk0
        obtain ⟨i2, hi2, ei2⟩ := spec_ok_exists (UScalar.add_spec (x := i) (y := k)
          (by have := vec_len_le s; scalar_tac))
        rw [hi2, Std.bind_ok]
        have hle := vat_le hv
        rw [go_step_eq hj hv ek' (by rw [ek']; exact hle) hi] at hg
        exact ih i2 (by omega) (by omega) (by simp only [ei2]; exact hg)
    · rfl

theorem run_bind_ok_inv {α β : Type} {r : R α} {f : α → R β} {p : Nat} {y : β} {q : Nat}
    (h : (r >>= f).run p = .ok (y, q)) : ∃ x q1, r.run p = .ok (x, q1) ∧ (f x).run q1 = .ok (y, q) := by
  simp only [StateT.run_bind] at h
  cases hr : r.run p with
  | error e => rw [hr] at h; cases h
  | ok v => obtain ⟨x, q1⟩ := v; rw [hr] at h; exact ⟨x, q1, rfl, h⟩

theorem str_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (read.str b) (str b') := by
  intro p y q h
  simp only [str] at h
  obtain ⟨n, q1, h1, h⟩ := run_bind_ok_inv h
  obtain ⟨x1, q1', hx1⟩ := u32_tot hb p n q1 h1
  obtain ⟨y1, hy1, e1⟩ := read_u32_rel hb p x1 q1' hx1
  rw [h1] at hy1; simp only [Except.ok.injEq, Prod.mk.injEq] at hy1
  obtain ⟨rfl, hq1⟩ := hy1
  obtain ⟨_, _, h2, h⟩ := run_bind_ok_inv h
  rw [run_get] at h2; simp only [Except.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨z, q2, h3, h⟩ := run_bind_ok_inv h
  rw [← e1, hq1] at h3
  obtain ⟨v, q2', hv⟩ := bytes_tot hb x1 q1' z q2 h3
  obtain ⟨z', hz', ez⟩ := read_bytes_rel hb x1 q1' v q2' hv
  rw [h3] at hz'; simp only [Except.ok.injEq, Prod.mk.injEq] at hz'; obtain ⟨rfl, -⟩ := hz'
  have hu : z.validateUTF8 = true := by
    cases hf : String.fromUTF8? z with
    | none => rw [hf] at h; cases h
    | some s' =>
      unfold String.fromUTF8? at hf
      split at hf
      · rename_i hvl; exact ByteArray.validateUTF8_eq_true_iff.mpr hvl
      · cases hf
  have hvt := validate_utf8_loop_true ez (z.size + 1) 0#usize (by omega) (by simp) hu
  unfold read.str
  exact ⟨v, q2', by simp [hx1, hv, hvt]⟩

theorem items_tot {T β : Type} {F : Type} (RdInst : read.Rd F T) (f : F) (b : alloc.vec.Vec Std.U8)
    (Fl : R β) (Rl : T → β → Prop) (hf : RdTot (RdInst.rd f b) Fl) (hr : RdOk (RdInst.rd f b) Fl Rl)
    (n : Usize) : RdTot (read.items RdInst f b n) (items Fl n.val) := by
  have loop : ∀ (k : Nat) (out : alloc.vec.Vec T) (q0 i : Usize), n.val - i.val = k →
      out.val.length = i.val → ∀ y q, (items Fl k).run q0.val = .ok (y, q) →
      ∃ x q', read.items_loop RdInst f b n out q0 i = ok (.Ok (x, q')) := by
    intro k
    induction k with
    | zero =>
      intro out q0 i hk ho y q h
      rw [read.items_loop.eq_1]
      split
      · rename_i hlt; have : i.val < n.val := hlt; omega
      · exact ⟨_, _, rfl⟩
    | succ k ih =>
      intro out q0 i hk ho y q h
      rw [read.items_loop.eq_1]
      split
      · rename_i hlt
        have hlt' : i.val < n.val := hlt
        simp only [items] at h
        obtain ⟨x1, q1, h1, h⟩ := run_bind_ok_inv h
        obtain ⟨xs, q2, h2, h⟩ := run_bind_ok_inv h
        obtain ⟨x, r1, hx⟩ := hf q0 x1 q1 h1
        obtain ⟨y1, hy1, -⟩ := hr q0 x r1 hx
        rw [h1] at hy1; simp only [Except.ok.injEq, Prod.mk.injEq] at hy1
        obtain ⟨rfl, hq⟩ := hy1
        obtain ⟨o1, ho1, eo1⟩ := push_ok out x (by have := n.hBounds; scalar_tac)
        obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by scalar_tac)
        obtain ⟨z, q', hz⟩ := ih o1 r1 i1 (by omega) (by rw [eo1]; simp; omega) xs q2 (by rw [← hq]; exact h2)
        exact ⟨z, q', by simp [hx, ho1, hi1, hz]⟩
      · rename_i hlt; have : ¬ i.val < n.val := hlt; omega
  intro p y q h
  exact loop n.val _ p 0#usize (by simp) (by simp) y q h

theorem list_tot {T β : Type} {F : Type} (RdInst : read.Rd F T) (f : F) {b : alloc.vec.Vec Std.U8}
    {b' : ByteArray} (hb : RBytes b b') (Fl : R β) (Rl : T → β → Prop) (hf : RdTot (RdInst.rd f b) Fl)
    (hr : RdOk (RdInst.rd f b) Fl Rl) : RdTot (read.list RdInst b f) (list b' Fl) := by
  intro p y q h
  simp only [list] at h
  obtain ⟨n, q1, h1, h⟩ := run_bind_ok_inv h
  obtain ⟨x1, q1', hx1⟩ := u32_tot hb p n q1 h1
  obtain ⟨y1, hy1, e1⟩ := read_u32_rel hb p x1 q1' hx1
  rw [h1] at hy1; simp only [Except.ok.injEq, Prod.mk.injEq] at hy1
  obtain ⟨rfl, hq1⟩ := hy1
  rw [← e1, hq1] at h
  obtain ⟨z, q', hz⟩ := items_tot RdInst f b Fl Rl hf hr x1 q1' y q h
  exact ⟨z, q', by simp [read.list, hx1, hz]⟩

theorem at_end_tot {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdTot (read.at_end b) (atEnd b') := by
  intro p y q h
  simp only [StateT.run, atEnd] at h
  split at h
  · rename_i hp
    rw [rbytes_size hb] at hp
    have : p = alloc.vec.Vec.len b := UScalar.eq_of_val_eq (by simp [hp])
    exact ⟨(), p, by simp [read.at_end, this]⟩
  · simp at h

end KernelProofs
