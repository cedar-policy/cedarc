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

import KernelProofs.ProtoStrictUid
import KernelProofs.ProtoValues

/-!
# Literals in the strict decoder

`literal` (`kernel/src/proto.rs`): a `Expr.Literal` message holds one of a boolean (0 or 1), an
integer, a string or a UID. The strict decoder accepts the message when it has exactly one such
field and the field is well formed; the value is not tracked here, only the decision.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Proto.Thm
open _root_.Proto

namespace KernelProofs.ProtoStrict

open KernelProofs.ProtoWire KernelProofs.Utf8 KernelProofs.ProtoUtf8 KernelProofs.ProtoName

/-- The loop of `literal`: `n` steps left, whether the one field was seen, the position. -/
def litGo (d : ByteArray) (e : Nat) : Nat → Bool → Nat → Option Unit
  | 0, seen, p => if p < e then none else if seen then some () else none
  | n + 1, seen, p =>
    if p < e then
      match tag d p e with
      | none => none
      | some (f, wt, q) =>
        if 1 ≤ f ∧ f ≤ 4 then
          if seen then none
          else if f = 1 then
            if wt ≠ 0 then none
            else match varint d q e with
              | none => none
              | some (m, q2) =>
                if (lo32 m).toNat = 1 ∨ (lo32 m).toNat = 0 then litGo d e n true q2 else none
          else if f = 2 then
            if wt ≠ 0 then none
            else match varint d q e with
              | none => none
              | some (_, q2) => litGo d e n true q2
          else if f = 3 then
            match string d q e wt with
            | none => none
            | some (_, q2) => litGo d e n true q2
          else
            match sub d q e wt with
            | none => none
            | some (o, q2) =>
              match uidParts d o q2 with
              | none => none
              | some _ => litGo d e n true q2
        else
          match skip d q e wt with
          | none => none
          | some p' => litGo d e n seen p'
    else if seen then some () else none

def literalS (d : ByteArray) (s e : Nat) : Option Unit := litGo d e (e - s) false s

theorem lit_cast_u32 {n : Std.U64} {w : Std.U32} (hw : w = UScalar.cast .U32 n) :
    w.val = (lo32 (toU64 n)).toNat := by
  rw [hw, toU32_cast_val]; rfl

theorem not_bne_varint {wt : Std.U8} (h : wt.val = 0) : ¬ (wt != proto.VARINT) = true := by
  simp only [proto.VARINT, bne_iff_ne, ne_eq, UScalar.eq_equiv, Decidable.not_not]
  exact h

theorem literal_loop_complete (b : Slice Std.U8) (s e : Std.Usize) (he : e.val ≤ b.length)
    (hsz : 4 * b.length + 2 ≤ Usize.max) :
    ∀ (n : Nat) (v : pack.PValue) (seen : Bool) (p : Std.Usize), p.val ≤ e.val →
      litGo (sBytes b) e.val n seen p.val = some () →
      proto.literal_loop b s e v seen p ⦃ res => ∃ v', res = .Ok v' ⦄ := by
  intro n
  induction n with
  | zero =>
    intro v seen p hpe h
    unfold proto.literal_loop
    simp only [litGo] at h
    have hp : ¬ p < e := by
      intro hh; have : p.val < e.val := hh; simp [this] at h
    simp only [hp, ↓reduceIte]
    simp only [show ¬ p.val < e.val from hp, ↓reduceIte] at h
    cases seen
    · simp at h
    · simp only [↓reduceIte]
      show (ok (core.result.Result.Ok v) : Result _) ⦃ _ ⦄
      rw [WP.spec_ok]
      exact ⟨v, rfl⟩
  | succ n ih =>
    intro v seen p hpe h
    unfold proto.literal_loop
    by_cases hp : p < e
    · simp only [hp, ↓reduceIte]
      have hpv : p.val < e.val := hp
      simp only [litGo, hpv, ↓reduceIte] at h
      rcases htag : tag (sBytes b) p.val e.val with _ | ⟨f, wt, q⟩
      · simp [htag] at h
      · simp only [htag] at h
        apply WP.spec_bind (tag_ok b p e he htag)
        rintro (⟨f', wt', q'⟩ | err) hv
        · obtain ⟨f1, wt1, q1, heq1, hf, hwt, hq⟩ := hv
          obtain ⟨rfl, rfl, rfl⟩ : f' = f1 ∧ wt' = wt1 ∧ q' = q1 := by
            simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq1; exact heq1
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
          have hqp : p.val < q'.val := by
            obtain ⟨v, hv1, -⟩ := tag_some htag
            have := varint_bound hv1
            omega
          have hqe : q'.val ≤ e.val := by
            obtain ⟨v, hv1, -⟩ := tag_some htag
            have := varint_bound hv1
            omega
          by_cases hr : 1 ≤ f ∧ f ≤ 4
          · have hg1 : f' >= 1#u32 := by scalar_tac
            have hg2 : f' <= 4#u32 := by scalar_tac
            simp only [hg1, hg2, ↓reduceIte]
            simp only [hr, and_self, ↓reduceIte] at h
            cases seen
            · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hf1 : f = 1
              · have hk : f' = 1#u32 := UScalar.eq_of_val_eq (by rw [hf, hf1]; rfl)
                simp only [hk, ↓reduceIte]
                simp only [hf1, ↓reduceIte] at h
                by_cases hw : wt = 0
                · have hw' : wt'.val = 0 := by rw [hwt, hw]
                  simp only [hw, ne_eq, not_true_eq_false, ↓reduceIte] at h
                  simp only [not_bne_varint hw', Bool.false_eq_true, ↓reduceIte]
                  rcases hvi : varint (sBytes b) q e with _ | ⟨m, q2⟩
                  · simp [hvi] at h
                  · simp only [hvi] at h
                    apply WP.spec_bind (varint_ok b q' e he (by rw [hq]; exact hvi))
                    rintro (⟨n', q2'⟩ | err) hv'
                    · obtain ⟨n1, q3, heq2, h1, h2⟩ := hv'
                      obtain ⟨rfl, rfl⟩ : n' = n1 ∧ q2' = q3 := by
                        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq2; exact heq2
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                        uncurry_apply_pair, hk, ↓reduceIte]
                      step as ⟨w, hw2⟩
                      have hwv := lit_cast_u32 hw2
                      rw [h1] at hwv
                      obtain ⟨hb1, hb2⟩ := (varint_bound hvi)
                      by_cases hw1 : w = 1#u32
                      · simp only [hw1, ↓reduceIte]
                        refine ih _ true q2' (by omega) ?_
                        rw [h2]; split at h <;> simp_all
                      · by_cases hw0 : w = 0#u32
                        · simp only [hw1, hw0, ↓reduceIte]
                          refine ih _ true q2' (by omega) ?_
                          rw [h2]; split at h <;> simp_all
                        · exfalso
                          have : (lo32 m).toNat = 1 ∨ (lo32 m).toNat = 0 := by
                            by_contra hc; simp only [hc, ↓reduceIte] at h; simp at h
                          rcases this with t | t
                          · exact hw1 (UScalar.eq_of_val_eq (by rw [hwv, t]; rfl))
                          · exact hw0 (UScalar.eq_of_val_eq (by rw [hwv, t]; rfl))
                    · exfalso; simp at hv'
                · simp [hw] at h

              · have hk1 : ¬ f' = 1#u32 := fun hh => hf1 (by rw [← hf, hh]; rfl)
                simp only [hk1, ↓reduceIte]
                simp only [hf1, ↓reduceIte] at h
                by_cases hf2 : f = 2
                · have hk : f' = 2#u32 := UScalar.eq_of_val_eq (by rw [hf, hf2]; rfl)
                  simp only [hk, ↓reduceIte]
                  simp only [hf2, ↓reduceIte] at h
                  by_cases hw : wt = 0
                  · have hw' : wt'.val = 0 := by rw [hwt, hw]
                    simp only [hw, ne_eq, not_true_eq_false, ↓reduceIte] at h
                    simp only [not_bne_varint hw', Bool.false_eq_true, ↓reduceIte]
                    rcases hvi : varint (sBytes b) q e with _ | ⟨m, q2⟩
                    · simp [hvi] at h
                    · simp only [hvi] at h
                      apply WP.spec_bind (varint_ok b q' e he (by rw [hq]; exact hvi))
                      rintro (⟨n', q2'⟩ | err) hv'
                      · obtain ⟨n1, q3, heq2, h1, h2⟩ := hv'
                        obtain ⟨rfl, rfl⟩ : n' = n1 ∧ q2' = q3 := by
                          simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq2; exact heq2
                        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                          uncurry_apply_pair, hk1, ↓reduceIte]
                        step as ⟨w, hw2⟩
                        obtain ⟨hb1, hb2⟩ := (varint_bound hvi)
                        refine ih _ true q2' (by omega) ?_
                        rw [h2]; exact h
                      · exfalso; simp at hv'
                  · simp [hw] at h
                · have hk2 : ¬ f' = 2#u32 := fun hh => hf2 (by rw [← hf, hh]; rfl)
                  simp only [hk2, ↓reduceIte]
                  simp only [hf2, ↓reduceIte] at h
                  by_cases hf3 : f = 3
                  · have hk : f' = 3#u32 := UScalar.eq_of_val_eq (by rw [hf, hf3]; rfl)
                    simp only [hk, ↓reduceIte]
                    simp only [hf3, ↓reduceIte] at h
                    rcases hs : string (sBytes b) q e wt with _ | ⟨o, q2⟩
                    · simp [hs] at h
                    · simp only [hs] at h
                      apply WP.spec_bind (string_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
                      rintro (⟨o', q2'⟩ | err) hv'
                      · obtain ⟨o1, q1, heq2, ho, hq2⟩ := hv'
                        obtain ⟨rfl, rfl⟩ : o' = o1 ∧ q2' = q1 := by
                          simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq2; exact heq2
                        subst ho; subst hq2
                        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                          uncurry_apply_pair]
                        obtain ⟨hb1, hb2, hb3⟩ := string_bound hs
                        step*
                        all_goals first
                          | exact ih _ true q2' (by omega) h
                          | (simp [alloc.vec.Vec.length, alloc.vec.Vec.with_capacity]; omega)
                      · exfalso; simp at hv'
                  · have hk3 : ¬ f' = 3#u32 := fun hh => hf3 (by rw [← hf, hh]; rfl)
                    simp only [hk3, ↓reduceIte]
                    simp only [hf3, ↓reduceIte] at h
                    rcases hs : sub (sBytes b) q e wt with _ | ⟨o, q2⟩
                    · simp [hs] at h
                    · simp only [hs] at h
                      rcases hu : uidParts (sBytes b) o q2 with _ | ⟨t, eo, eq⟩
                      · simp [hu] at h
                      · simp only [hu] at h
                        apply WP.spec_bind (sub_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
                        rintro (⟨o', q2'⟩ | err) hv'
                        · obtain ⟨o1, q1, heq2, ho, hq2⟩ := hv'
                          obtain ⟨rfl, rfl⟩ : o' = o1 ∧ q2' = q1 := by
                            simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq2; exact heq2
                          subst ho; subst hq2
                          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                            uncurry_apply_pair]
                          obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
                          apply WP.spec_bind (uid_parts_complete b o' q2' (by omega) hb2
                            (alloc.vec.Vec.new Std.U8) (by simp [alloc.vec.Vec.length, alloc.vec.Vec.new]; omega) hu)
                          rintro ⟨r2, ty⟩ ⟨a, c, ty', heq3, ha, hc, hout, hlen⟩
                          obtain ⟨rfl, rfl⟩ : r2 = .Ok (a, c) ∧ ty = ty' := by
                            simp only [Prod.mk.injEq] at heq3; exact heq3
                          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                            uncurry_apply_pair]
                          have hb := uidGo_bound (sBytes b) q2'.val (q2'.val - o'.val) [] o'.val o'.val false false o'.val t eo eq le_rfl hb2 hu
                          step*
                          all_goals first
                            | exact ih _ true q2' (by omega) h
                            | (simp [alloc.vec.Vec.length, alloc.vec.Vec.with_capacity]; omega)
                        · exfalso; simp at hv'
            · simp at h
          · have hg : ¬ (f' >= 1#u32 ∧ f' <= 4#u32) := by
              intro ⟨a1, a2⟩; apply hr; constructor <;> scalar_tac
            simp only [hr, ↓reduceIte] at h
            rcases hs : skip (sBytes b) q e wt with _ | p'
            · simp [hs] at h
            · simp only [hs] at h
              by_cases hg1 : f' >= 1#u32
              · have hg2 : ¬ f' <= 4#u32 := fun a2 => hg ⟨hg1, a2⟩
                simp only [hg1, hg2, ↓reduceIte]
                apply WP.spec_bind (skip_complete b q' e wt' he hqe (by rw [hq, hwt]; exact hs))
                rintro (p1 | err) hv
                · obtain ⟨p2, heq2, hp2⟩ := hv
                  obtain rfl : p1 = p2 := by
                    simp only [core.result.Result.Ok.injEq] at heq2; exact heq2
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                    uncurry_apply_pair]
                  obtain ⟨hb1, hb2⟩ := skip_bound hs
                  rw [← hp2] at h
                  exact ih v seen p1 (by omega) h
                · exfalso; simp at hv
              · simp only [hg1, ↓reduceIte]
                apply WP.spec_bind (skip_complete b q' e wt' he hqe (by rw [hq, hwt]; exact hs))
                rintro (p1 | err) hv
                · obtain ⟨p2, heq2, hp2⟩ := hv
                  obtain rfl : p1 = p2 := by
                    simp only [core.result.Result.Ok.injEq] at heq2; exact heq2
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                    uncurry_apply_pair]
                  obtain ⟨hb1, hb2⟩ := skip_bound hs
                  rw [← hp2] at h
                  exact ih v seen p1 (by omega) h
                · exfalso; simp at hv
        · exfalso; simp at hv
    · have hpv : ¬ p.val < e.val := hp
      simp only [hp, ↓reduceIte]
      simp only [litGo, hpv, ↓reduceIte] at h
      cases seen
      · simp at h
      · simp only [↓reduceIte]
        show (ok (core.result.Result.Ok v) : Result _) ⦃ _ ⦄
        rw [WP.spec_ok]
        exact ⟨v, rfl⟩

/-- `literalS` with the loop result. -/
theorem literal_complete (b : Slice Std.U8) (s e : Std.Usize) (he : e.val ≤ b.length)
    (hse : s.val ≤ e.val) (hsz : 4 * b.length + 2 ≤ Usize.max)
    (h : literalS (sBytes b) s.val e.val = some ()) :
    proto.literal b s e ⦃ res => ∃ v', res = .Ok v' ⦄ := by
  unfold proto.literal
  exact literal_loop_complete b s e he hsz (e.val - s.val) _ false s hse h

/-- The loop of `lit_str`: the range of the string of an extension argument that is a literal
    with a string. -/
def litStrGo (d : ByteArray) (q : Nat) : Nat → Nat → Nat → Bool → Nat → Option (Nat × Nat)
  | 0, o1, o2, seen, p => if p < q then none else if seen then some (o1, o2) else none
  | n + 1, o1, o2, seen, p =>
    if p < q then
      match tag d p q with
      | none => none
      | some (f, wt, p1) =>
        if 1 ≤ f ∧ f ≤ 4 then
          if seen then none
          else if f ≠ 3 then none
          else match string d p1 q wt with
            | none => none
            | some (x, y) => litStrGo d q n x y true y
        else
          match skip d p1 q wt with
          | none => none
          | some p' => litStrGo d q n o1 o2 seen p'
    else if seen then some (o1, o2) else none

def litStr (d : ByteArray) (o q : Nat) : Option (Nat × Nat) := litStrGo d q (q - o) o o false o

theorem lit_str_loop_complete (b : Slice Std.U8) (o q : Std.Usize) (he : q.val ≤ b.length) :
    ∀ (n : Nat) (o1 o2 p : Std.Usize) (seen : Bool) (x y : Nat), p.val ≤ q.val →
      litStrGo (sBytes b) q.val n o1.val o2.val seen p.val = some (x, y) →
      proto.lit_str_loop b o q o1 o2 seen p ⦃ res => ∃ a c, res = .Ok (a, c) ∧ a.val = x ∧
        c.val = y ⦄ := by
  intro n
  induction n with
  | zero =>
    intro o1 o2 p seen x y hpe h
    unfold proto.lit_str_loop
    simp only [litStrGo] at h
    have hp : ¬ p < q := by
      intro hh; have : p.val < q.val := hh; simp [this] at h
    simp only [hp, ↓reduceIte]
    simp only [show ¬ p.val < q.val from hp, ↓reduceIte] at h
    cases seen
    · simp at h
    · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      show (ok (core.result.Result.Ok (o1, o2)) : Result _) ⦃ _ ⦄
      rw [WP.spec_ok]
      exact ⟨o1, o2, rfl, h.1, h.2⟩
  | succ n ih =>
    intro o1 o2 p seen x y hpe h
    unfold proto.lit_str_loop
    by_cases hp : p < q
    · simp only [hp, ↓reduceIte]
      have hpv : p.val < q.val := hp
      simp only [litStrGo, hpv, ↓reduceIte] at h
      rcases htag : tag (sBytes b) p.val q.val with _ | ⟨f, wt, p1⟩
      · simp [htag] at h
      · simp only [htag] at h
        apply WP.spec_bind (tag_ok b p q he htag)
        rintro (⟨f', wt', p1'⟩ | err) hv
        · obtain ⟨f1, wt1, q1, heq1, hf, hwt, hq⟩ := hv
          obtain ⟨rfl, rfl, rfl⟩ : f' = f1 ∧ wt' = wt1 ∧ p1' = q1 := by
            simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq1; exact heq1
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
          have hqp : p.val < p1'.val := by
            obtain ⟨v, hv1, -⟩ := tag_some htag
            have := varint_bound hv1
            omega
          have hqe : p1'.val ≤ q.val := by
            obtain ⟨v, hv1, -⟩ := tag_some htag
            have := varint_bound hv1
            omega
          by_cases hr : 1 ≤ f ∧ f ≤ 4
          · have hg1 : f' >= 1#u32 := by scalar_tac
            have hg2 : f' <= 4#u32 := by scalar_tac
            simp only [hg1, hg2, ↓reduceIte]
            simp only [hr, and_self, ↓reduceIte] at h
            cases seen
            · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hf3 : f = 3
              · have hk : ¬ (f' != 3#u32) = true := by
                  have : f' = 3#u32 := UScalar.eq_of_val_eq (by rw [hf, hf3]; rfl)
                  simp [this]
                simp only [hk, Bool.false_eq_true, ↓reduceIte]
                simp only [hf3, ne_eq, not_true_eq_false, ↓reduceIte] at h
                rcases hs : string (sBytes b) p1 q wt with _ | ⟨x1, y1⟩
                · simp [hs] at h
                · simp only [hs] at h
                  apply WP.spec_bind (string_complete b p1' q wt' he (by rw [hq, hwt]; exact hs))
                  rintro (⟨x', y'⟩ | err) hv'
                  · obtain ⟨o3, q3, heq2, ho, hq2⟩ := hv'
                    obtain ⟨rfl, rfl⟩ : x' = o3 ∧ y' = q3 := by
                      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq2; exact heq2
                    subst ho; subst hq2
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                      uncurry_apply_pair]
                    obtain ⟨hb1, hb2, hb3⟩ := string_bound hs
                    exact ih x' y' y' true x y (by omega) h
                  · exfalso; simp at hv'
              · exfalso
                simp [hf3] at h
            · simp at h
          · have hg : ¬ (f' >= 1#u32 ∧ f' <= 4#u32) := by
              intro ⟨a1, a2⟩; apply hr; constructor <;> scalar_tac
            simp only [hr, ↓reduceIte] at h
            rcases hs : skip (sBytes b) p1 q wt with _ | p'
            · simp [hs] at h
            · simp only [hs] at h
              have hsk : proto.skip b p1' q wt' ⦃ r => ∃ q', r = .Ok q' ∧ q'.val = p' ⦄ :=
                skip_complete b p1' q wt' he hqe (by rw [hq, hwt]; exact hs)
              by_cases hg1 : f' >= 1#u32
              · have hg2 : ¬ f' <= 4#u32 := fun a2 => hg ⟨hg1, a2⟩
                simp only [hg1, hg2, ↓reduceIte]
                apply WP.spec_bind hsk
                rintro (p3 | err) hv'
                · obtain ⟨p2, heq2, hp2⟩ := hv'
                  obtain rfl : p3 = p2 := by
                    simp only [core.result.Result.Ok.injEq] at heq2; exact heq2
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                    uncurry_apply_pair]
                  obtain ⟨hb1, hb2⟩ := skip_bound hs
                  rw [← hp2] at h
                  exact ih o1 o2 p3 seen x y (by omega) h
                · exfalso; simp at hv'
              · simp only [hg1, ↓reduceIte]
                apply WP.spec_bind hsk
                rintro (p3 | err) hv'
                · obtain ⟨p2, heq2, hp2⟩ := hv'
                  obtain rfl : p3 = p2 := by
                    simp only [core.result.Result.Ok.injEq] at heq2; exact heq2
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                    uncurry_apply_pair]
                  obtain ⟨hb1, hb2⟩ := skip_bound hs
                  rw [← hp2] at h
                  exact ih o1 o2 p3 seen x y (by omega) h
                · exfalso; simp at hv'
        · exfalso; simp at hv
    · have hpv : ¬ p.val < q.val := hp
      simp only [hp, ↓reduceIte]
      simp only [litStrGo, hpv, ↓reduceIte] at h
      cases seen
      · simp at h
      · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        show (ok (core.result.Result.Ok (o1, o2)) : Result _) ⦃ _ ⦄
        rw [WP.spec_ok]
        exact ⟨o1, o2, rfl, h.1, h.2⟩

theorem lit_str_complete (b : Slice Std.U8) (o q : Std.Usize) (he : q.val ≤ b.length)
    (hoq : o.val ≤ q.val) {x y : Nat} (h : litStr (sBytes b) o.val q.val = some (x, y)) :
    proto.lit_str b o q ⦃ res => ∃ a c, res = .Ok (a, c) ∧ a.val = x ∧ c.val = y ⦄ := by
  unfold proto.lit_str
  exact lit_str_loop_complete b o q he (q.val - o.val) o o o false x y hoq h

end KernelProofs.ProtoStrict
