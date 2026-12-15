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

import KernelProofs.ProtoStrictWire
import KernelProofs.ProtoName

/-!
# Names and UIDs in the strict decoder

The strict counterparts of `push_range`, `push_esc`, `name_into`, `uid_parts` and `uid_key`
(`kernel/src/proto.rs`): the bytes appended to the output buffer. The completeness theorems have a
bound on the length of the buffer as hypothesis, since Aeneas models `Vec::push` as failing at
`Usize.max`; the callers get it from the 64-bit platform and the `2^32` limit on the input.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Proto.Thm
open _root_.Proto

namespace KernelProofs.ProtoStrict

open KernelProofs.ProtoWire KernelProofs.Utf8 KernelProofs.ProtoUtf8 KernelProofs.ProtoName

/-- The bytes `d[o..q]`. -/
def slc (d : ByteArray) (o q : Nat) : List UInt8 := (d.extract o q).data.toList

theorem slc_sBytes (b : Slice Std.U8) (o q : Nat) : slc (sBytes b) o q = bs b o q :=
  extract_bs b o q

theorem find_loop_total (b : Slice Std.U8) (q : Std.Usize) (c : Std.U8) (hq : q.val ≤ b.length) :
    ∀ (n : Nat) (i : Std.Usize), q.val - i.val = n → i.val ≤ q.val →
      proto.find_loop b q c i ⦃ r => i.val ≤ r.val ∧ r.val ≤ q.val ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i hn hi
  unfold proto.find_loop
  by_cases hlt : i < q
  · simp only [hlt, ↓reduceIte]
    step as ⟨x, hx⟩
    split
    · step as ⟨i2, hi2⟩
      step with ih (q.val - i2.val) (by scalar_tac) i2 rfl (by scalar_tac)
      scalar_tac
    · simp only [WP.spec_ok]; scalar_tac
  · simp only [hlt, ↓reduceIte, WP.spec_ok]; scalar_tac

@[step]
theorem push_range_total (out : alloc.vec.Vec Std.U8) (b : Slice Std.U8) (o q : Std.Usize)
    (hoq : o.val ≤ q.val) (hq : q.val ≤ b.length) (hl : out.length + (q.val - o.val) ≤ Usize.max) :
    proto.push_range out b o q ⦃ r => r.val.map toU8 = out.val.map toU8 ++ bs b o.val q.val ∧
      r.length = out.length + (q.val - o.val) ⦄ := by
  unfold proto.push_range
  step*
  refine ⟨?_, by simp only [alloc.vec.Vec.length, r_post, List.length_append]; simp [Slice.length] at s_post1 ⊢; omega⟩
  rw [r_post, s_post, List.map_append]
  rfl

theorem push_esc_loop_total (b : Slice Std.U8) (q : Std.Usize) (hq : q.val ≤ b.length) :
    ∀ (n : Nat) (out : alloc.vec.Vec Std.U8) (i : Std.Usize), q.val - i.val ≤ n → i.val ≤ q.val →
      out.length + 2 * (q.val - i.val) ≤ Usize.max →
      proto.push_esc_loop out b q i ⦃ r => r.val.map toU8 = out.val.map toU8 ++ escB (bs b i.val q.val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro out i hn hi hl
    unfold proto.push_esc_loop
    have : ¬ i < q := by scalar_tac
    have h2 : i.val = q.val := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, h2, bs_empty, escB]
    simp
  | succ n ih =>
    intro out i hn hi hl
    unfold proto.push_esc_loop
    by_cases hlt : i < q
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < q.val := by scalar_tac
      obtain ⟨c, hc, hic, hcq⟩ := of_spec (find_loop_total b q 58#u8 hq _ i rfl hi)
      obtain ⟨hic', hcq', hne, heq⟩ := find_loop_ok b q 58#u8 hq i c hi hc
      simp only [proto.find, hc, Std.bind_ok]
      step*
      all_goals try (simp only [alloc.vec.Vec.length] at *; scalar_tac)
      · have hbl : b.length = b.val.length := rfl
        have hnm : 58 ∉ bs b i.val c.val := not_mem_bs hne
        have hc58 : toU8 (b.val[c.val]'(by scalar_tac)) = 58 := by
          rw [heq (by scalar_tac) (by scalar_tac)]; rfl
        rw [r_post, out3_post, out2_post, List.map_append, List.map_append, out1_post,
          bs_split b hic hcq, bs_cons b (c := c.val) (q := q.val) (by scalar_tac) (by scalar_tac),
          hc58, escB_append, escB_of_not_mem hnm, show c.val + 1 = i1.val by scalar_tac]
        simp [escB, toU8]
      · have hcq' : c.val = q.val := by scalar_tac
        have hnm : 58 ∉ bs b i.val c.val := not_mem_bs hne
        rw [hcq'] at hnm
        rw [r_post, out1_post, bs_empty, escB_of_not_mem hnm, hcq']
        simp [escB]
    · have h2 : i.val = q.val := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok, h2, bs_empty, escB]
      simp

/-- The bytes `name_into` appends: the model of the loop with `n` steps left, the bytes
    appended so far, the id at `io..iq` and the position `p`. -/
def nameGo (d : ByteArray) (e : Nat) : Nat → List UInt8 → Nat → Nat → Bool → Nat →
    Option (List UInt8)
  | 0, acc, io, iq, _, p => if p < e then none else some (acc ++ escB (slc d io iq))
  | n + 1, acc, io, iq, seen, p =>
    if p < e then
      match tag d p e with
      | none => none
      | some (f, wt, q) =>
        if f = 1 then
          if seen then none
          else match string d q e wt with
            | none => none
            | some (o, q2) => nameGo d e n acc o q2 true q2
        else if f = 2 then
          match string d q e wt with
          | none => none
          | some (o, q2) => nameGo d e n (acc ++ escB (slc d o q2) ++ [58, 47]) io iq seen q2
        else
          match skip d q e wt with
          | none => none
          | some p' => nameGo d e n acc io iq seen p'
    else some (acc ++ escB (slc d io iq))

def nameInto (d : ByteArray) (s e : Nat) : Option (List UInt8) :=
  nameGo d e (e - s) [] s s false s

theorem string_bound {d : ByteArray} {p e wt o q : Nat} (h : string d p e wt = some (o, q)) :
    p < o ∧ o ≤ q ∧ q ≤ e :=
  len_bound (sub_some (string_some h).1).2

theorem skip_bound {d : ByteArray} {p e wt q : Nat} (h : skip d p e wt = some q) :
    p ≤ q ∧ q ≤ e := by
  unfold skip at h
  by_cases h0 : wt = 0
  · simp only [h0, ↓reduceIte] at h
    obtain ⟨⟨v, q1⟩, hm, hq⟩ := Option.map_eq_some_iff.mp h
    have := varint_bound hm
    simp at hq; omega
  by_cases h1 : wt = 1
  · simp only [h1, one_ne_zero, ↓reduceIte] at h
    by_cases hl : e - p < 8
    · simp [hl] at h
    · simp only [hl, ↓reduceIte, Option.some.injEq] at h; omega
  by_cases h5 : wt = 5
  · simp only [h5, ↓reduceIte, show (5 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 1 by omega] at h
    by_cases hl : e - p < 4
    · simp [hl] at h
    · simp only [hl, ↓reduceIte, Option.some.injEq] at h; omega
  by_cases h2 : wt = 2
  · simp only [h2, ↓reduceIte, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
      show (2 : Nat) ≠ 5 by omega] at h
    obtain ⟨⟨o1, q1⟩, hm, hq⟩ := Option.map_eq_some_iff.mp h
    have := len_bound hm
    simp at hq; omega
  · simp [h0, h1, h5, h2] at h

theorem bs_length (b : Slice Std.U8) {o q : Nat} (hq : q ≤ b.length) :
    (bs b o q).length = q - o := by
  simp only [bs, List.slice, List.length_map, List.length_take, List.length_drop]
  have : q ≤ b.val.length := hq
  omega

theorem escB_length_le : ∀ l : List UInt8, (escB l).length ≤ 2 * l.length
  | [] => by simp [escB]
  | x :: xs => by
    have := escB_length_le xs
    simp only [escB]; split <;> simp <;> omega

theorem name_into_loop_complete (b : Slice Std.U8) (e : Std.Usize) (he : e.val ≤ b.length) :
    ∀ (n : Nat) (out : alloc.vec.Vec Std.U8) (io iq p : Std.Usize) (seen : Bool)
      (base acc r : List UInt8), p.val ≤ e.val → io.val ≤ iq.val → iq.val ≤ e.val →
      out.val.map toU8 = base ++ acc →
      out.length + 2 * (e.val - p.val) + 2 * (iq.val - io.val) ≤ Usize.max →
      nameGo (sBytes b) e.val n acc io.val iq.val seen p.val = some r →
      proto.name_into_loop b e out io iq seen p ⦃ res =>
        ∃ out', res = (.Ok (), out') ∧ out'.val.map toU8 = base ++ r ∧
          out'.length ≤ out.length + 2 * (e.val - p.val) + 2 * (iq.val - io.val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro out io iq p seen base acc r hpe hio hiq hout hl h
    unfold proto.name_into_loop
    simp only [nameGo] at h
    have hp : ¬ p < e := by
      intro hh; have : p.val < e.val := hh; simp [this] at h
    simp only [hp, ↓reduceIte]
    simp only [show ¬ p.val < e.val from hp, ↓reduceIte, Option.some.injEq] at h
    subst h
    unfold proto.push_esc
    apply WP.spec_bind (push_esc_loop_total b iq (by scalar_tac) (iq.val - io.val) out io le_rfl hio
      (by scalar_tac))
    intro out1 ho1
    show (ok (core.result.Result.Ok (), out1) : Result _) ⦃ _ ⦄
    rw [WP.spec_ok]
    refine ⟨out1, rfl, ?_, ?_⟩
    · rw [ho1, hout, slc_sBytes, List.append_assoc]
    · have hel := escB_length_le (bs b io.val iq.val)
      rw [bs_length b (by omega)] at hel
      have := congrArg List.length ho1
      simp only [List.length_map, List.length_append] at this
      simp only [alloc.vec.Vec.length]; omega
  | succ n ih =>
    intro out io iq p seen base acc r hpe hio hiq hout hl h
    unfold proto.name_into_loop
    by_cases hp : p < e
    · simp only [hp, ↓reduceIte]
      have hpv : p.val < e.val := hp
      simp only [nameGo, hpv, ↓reduceIte] at h
      rcases htag : tag (sBytes b) p.val e.val with _ | ⟨f, wt, q⟩
      · simp [htag] at h
      · simp only [htag] at h
        apply WP.spec_bind (tag_ok b p e he htag)
        rintro (⟨f', wt', q'⟩ | err) hv
        · obtain ⟨f1, wt1, q1, heq, hf, hwt, hq⟩ := hv
          obtain ⟨rfl, rfl, rfl⟩ : f' = f1 ∧ wt' = wt1 ∧ q' = q1 := by
            simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq; exact heq
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
          have hqp : p.val < q'.val := by
            obtain ⟨v, hv1, -⟩ := tag_some htag
            have := varint_bound hv1
            omega
          have hqe : q'.val ≤ e.val := by
            obtain ⟨v, hv1, -⟩ := tag_some htag
            have := varint_bound hv1
            omega
          by_cases hf1 : f = 1
          · have hk : f' = 1#u32 := UScalar.eq_of_val_eq (by rw [hf, hf1]; rfl)
            simp only [hk, ↓reduceIte]
            simp only [hf1, ↓reduceIte] at h
            cases seen
            · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              rcases hs : string (sBytes b) q e wt with _ | ⟨o, q2⟩
              · simp [hs] at h
              · simp only [hs] at h
                apply WP.spec_bind (string_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
                rintro (⟨o', q2'⟩ | err) hv
                · obtain ⟨o1, q1, heq2, ho, hq2⟩ := hv
                  obtain ⟨rfl, rfl⟩ : o' = o1 ∧ q2' = q1 := by
                    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq2; exact heq2
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                    uncurry_apply_pair]
                  obtain ⟨hb1, hb2, hb3⟩ := string_bound hs
                  rw [← ho, ← hq2] at h
                  refine WP.spec_mono (ih out o' q2' q2' true base acc r (by omega) (by omega)
                    (by omega) hout (by omega) h) ?_
                  rintro _ ⟨o1, h1, h2, h3⟩
                  refine ⟨o1, h1, h2, ?_⟩
                  simp only [alloc.vec.Vec.length] at h3 ⊢; omega
                · exfalso; simp at hv
            · simp at h
          · have hk : ¬ f' = 1#u32 := fun hh => hf1 (by rw [← hf, hh]; rfl)
            simp only [hk, ↓reduceIte]
            simp only [hf1, ↓reduceIte] at h
            by_cases hf2 : f = 2
            · have hk2 : f' = 2#u32 := UScalar.eq_of_val_eq (by rw [hf, hf2]; rfl)
              simp only [hk2, ↓reduceIte]
              simp only [hf2, ↓reduceIte] at h
              rcases hs : string (sBytes b) q e wt with _ | ⟨o, q2⟩
              · simp [hs] at h
              · simp only [hs] at h
                apply WP.spec_bind (string_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
                rintro (⟨o', q2'⟩ | err) hv
                · obtain ⟨o1, q1, heq2, ho, hq2⟩ := hv
                  obtain ⟨rfl, rfl⟩ : o' = o1 ∧ q2' = q1 := by
                    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq2; exact heq2
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                    uncurry_apply_pair]
                  subst ho; subst hq2
                  obtain ⟨hb1, hb2, hb3⟩ := string_bound hs
                  have hel := escB_length_le (bs b o'.val q2'.val)
                  rw [bs_length b (by omega)] at hel
                  apply WP.spec_bind (push_esc_loop_total b q2' (by omega) (q2'.val - o'.val) out o'
                    (by omega) hb2 (by omega))
                  intro out1 ho1
                  have hl1 : out1.length = out.length + (escB (bs b o'.val q2'.val)).length := by
                    have := congrArg List.length ho1
                    simp only [List.length_map, List.length_append] at this
                    exact this
                  simp only [alloc.vec.Vec.length] at hl hl1
                  apply WP.spec_bind (alloc.vec.Vec.push_spec out1 58#u8 (by omega))
                  intro out2 ho2
                  apply WP.spec_bind (alloc.vec.Vec.push_spec out2 47#u8 (by simp only [ho2, List.length_append, List.length_singleton]; omega))
                  intro out3 ho3
                  have hl3 : out3.length = out1.length + 2 := by
                    simp [alloc.vec.Vec.length, ho3, ho2]
                  simp only [alloc.vec.Vec.length] at hl3
                  refine WP.spec_mono (ih out3 io iq q2' seen base _ r (by omega) hio hiq
                    (by rw [ho3, ho2, List.map_append, List.map_append, ho1, hout, slc_sBytes]; simp [toU8]) (by simp only [alloc.vec.Vec.length]; omega) h) ?_
                  rintro _ ⟨o1, h1, h2, h3⟩
                  refine ⟨o1, h1, h2, ?_⟩
                  simp only [alloc.vec.Vec.length] at h3 ⊢; omega
                · exfalso; simp at hv
            · have hk2 : ¬ f' = 2#u32 := fun hh => hf2 (by rw [← hf, hh]; rfl)
              simp only [hk2, ↓reduceIte]
              simp only [hf2, ↓reduceIte] at h
              rcases hs : skip (sBytes b) q e wt with _ | p'
              · simp [hs] at h
              · simp only [hs] at h
                apply WP.spec_bind (skip_complete b q' e wt' he hqe (by rw [hq, hwt]; exact hs))
                rintro (p1 | err) hv
                · obtain ⟨p2, heq2, hp2⟩ := hv
                  obtain rfl : p1 = p2 := by
                    simp only [core.result.Result.Ok.injEq] at heq2; exact heq2
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                    uncurry_apply_pair]
                  obtain ⟨hb1, hb2⟩ := skip_bound hs
                  rw [← hp2] at h
                  refine WP.spec_mono (ih out io iq p1 seen base acc r (by omega) hio hiq hout
                    (by omega) h) ?_
                  rintro _ ⟨o1, h1, h2, h3⟩
                  refine ⟨o1, h1, h2, ?_⟩
                  simp only [alloc.vec.Vec.length] at h3 ⊢; omega
                · exfalso; simp at hv
        · exfalso; simp at hv
    · have hpv : ¬ p.val < e.val := hp
      simp only [hp, ↓reduceIte]
      simp only [nameGo, hpv, ↓reduceIte, Option.some.injEq] at h
      subst h
      unfold proto.push_esc
      apply WP.spec_bind (push_esc_loop_total b iq (by scalar_tac) (iq.val - io.val) out io le_rfl hio
        (by scalar_tac))
      intro out1 ho1
      show (ok (core.result.Result.Ok (), out1) : Result _) ⦃ _ ⦄
      rw [WP.spec_ok]
      refine ⟨out1, rfl, ?_, ?_⟩
      · rw [ho1, hout, slc_sBytes, List.append_assoc]
      · have hel := escB_length_le (bs b io.val iq.val)
        rw [bs_length b (by omega)] at hel
        have := congrArg List.length ho1
        simp only [List.length_map, List.length_append] at this
        simp only [alloc.vec.Vec.length]; omega

theorem name_into_complete (b : Slice Std.U8) (s e : Std.Usize) (he : e.val ≤ b.length)
    (hse : s.val ≤ e.val) (out : alloc.vec.Vec Std.U8) {r : List UInt8}
    (hl : out.length + 2 * (e.val - s.val) ≤ Usize.max)
    (h : nameInto (sBytes b) s.val e.val = some r) :
    proto.name_into b s e out ⦃ res => ∃ out', res = (.Ok (), out') ∧
      out'.val.map toU8 = out.val.map toU8 ++ r ∧ out'.length ≤ out.length + 2 * (e.val - s.val) ⦄ := by
  unfold proto.name_into
  refine WP.spec_mono (name_into_loop_complete b e he (e.val - s.val) out s s s false
    (out.val.map toU8) [] r hse le_rfl hse (by simp) (by scalar_tac) h) ?_
  rintro _ ⟨o1, h1, h2, h3⟩
  exact ⟨o1, h1, by simpa using h2, by scalar_tac⟩

end KernelProofs.ProtoStrict
