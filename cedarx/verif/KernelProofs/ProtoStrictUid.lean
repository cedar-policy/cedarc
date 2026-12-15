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

import KernelProofs.ProtoStrictName
import KernelProofs.Build

/-!
# UIDs in the strict decoder

`uid_parts` (the type name appended to a buffer, and the range of the id) and `uid_key` (the key
of an entity in the store).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Proto.Thm
open _root_.Proto

namespace KernelProofs.ProtoStrict

open KernelProofs.ProtoWire KernelProofs.Utf8 KernelProofs.ProtoUtf8 KernelProofs.ProtoName

/-- The loop of `uid_parts`: the bytes appended and the range of the id. -/
def uidGo (d : ByteArray) (e : Nat) : Nat → List UInt8 → Nat → Nat → Bool → Bool → Nat →
    Option (List UInt8 × Nat × Nat)
  | 0, acc, eo, eq, ty, _, p =>
    if p < e then none else if ty then some (acc, eo, eq) else none
  | n + 1, acc, eo, eq, ty, eid, p =>
    if p < e then
      match tag d p e with
      | none => none
      | some (f, wt, q) =>
        if f = 1 then
          if ty then none
          else match sub d q e wt with
            | none => none
            | some (o, q2) =>
              match nameInto d o q2 with
              | none => none
              | some r1 => uidGo d e n (acc ++ r1) eo eq true eid q2
        else if f = 2 then
          if eid then none
          else match string d q e wt with
            | none => none
            | some (o, q2) => uidGo d e n acc o q2 ty true q2
        else
          match skip d q e wt with
          | none => none
          | some p' => uidGo d e n acc eo eq ty eid p'
    else if ty then some (acc, eo, eq) else none

def uidParts (d : ByteArray) (s e : Nat) : Option (List UInt8 × Nat × Nat) :=
  uidGo d e (e - s) [] s s false false s

theorem uid_parts_loop_complete (b : Slice Std.U8) (s e : Std.Usize) (he : e.val ≤ b.length) :
    ∀ (n : Nat) (out : alloc.vec.Vec Std.U8) (eo eq p : Std.Usize) (ty eid : Bool)
      (base acc r : List UInt8) (eo' eq' : Nat), p.val ≤ e.val → eo.val ≤ eq.val →
      eq.val ≤ e.val → out.val.map toU8 = base ++ acc →
      out.length + 2 * (e.val - p.val) ≤ Usize.max →
      uidGo (sBytes b) e.val n acc eo.val eq.val ty eid p.val = some (r, eo', eq') →
      proto.uid_parts_loop b s e out eo eq ty eid p ⦃ res =>
        ∃ a c out', res = (.Ok (a, c), out') ∧ a.val = eo' ∧ c.val = eq' ∧
          out'.val.map toU8 = base ++ r ∧ out'.length ≤ out.length + 2 * (e.val - p.val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro out eo eq p ty eid base acc r eo' eq' hpe heo heq hout hl h
    unfold proto.uid_parts_loop
    simp only [uidGo] at h
    have hp : ¬ p < e := by
      intro hh; have : p.val < e.val := hh; simp [this] at h
    simp only [hp, ↓reduceIte]
    simp only [show ¬ p.val < e.val from hp, ↓reduceIte] at h
    cases ty
    · simp at h
    · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      show (ok (core.result.Result.Ok (eo, eq), out) : Result _) ⦃ _ ⦄
      rw [WP.spec_ok]
      exact ⟨eo, eq, out, rfl, rfl, rfl, hout, by omega⟩
  | succ n ih =>
    intro out eo eq p ty eid base acc r eo' eq' hpe heo heq hout hl h
    unfold proto.uid_parts_loop
    by_cases hp : p < e
    · simp only [hp, ↓reduceIte]
      have hpv : p.val < e.val := hp
      simp only [uidGo, hpv, ↓reduceIte] at h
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
          by_cases hf1 : f = 1
          · have hk : f' = 1#u32 := UScalar.eq_of_val_eq (by rw [hf, hf1]; rfl)
            simp only [hk, ↓reduceIte]
            simp only [hf1, ↓reduceIte] at h
            cases ty
            · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              rcases hs : sub (sBytes b) q e wt with _ | ⟨o, q2⟩
              · simp [hs] at h
              · simp only [hs] at h
                rcases hn : nameInto (sBytes b) o q2 with _ | r1
                · simp [hn] at h
                · simp only [hn] at h
                  apply WP.spec_bind (sub_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
                  rintro (⟨o', q2'⟩ | err) hv
                  · obtain ⟨o1, q1, heq2, ho, hq2⟩ := hv
                    obtain ⟨rfl, rfl⟩ : o' = o1 ∧ q2' = q1 := by
                      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq2; exact heq2
                    subst ho; subst hq2
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                      uncurry_apply_pair]
                    obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
                    apply WP.spec_bind (name_into_complete b o' q2' (by omega) hb2 out (by omega) hn)
                    rintro x ⟨out2, rfl, ho2, hl2⟩
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                      uncurry_apply_pair]
                    refine WP.spec_mono (ih out2 eo eq q2' true eid base (acc ++ r1) r eo' eq' (by omega) heo heq
                      (by rw [ho2, hout]; simp) (by simp only [alloc.vec.Vec.length] at hl2 hl ⊢; omega) h) ?_
                    rintro _ ⟨a, c, out3, h1, h2, h3, h4, h5⟩
                    exact ⟨a, c, out3, h1, h2, h3, h4, by simp only [alloc.vec.Vec.length] at h5 hl2 hl ⊢; omega⟩
                  · exfalso; simp at hv
            · simp at h
          · have hk : ¬ f' = 1#u32 := fun hh => hf1 (by rw [← hf, hh]; rfl)
            simp only [hk, ↓reduceIte]
            simp only [hf1, ↓reduceIte] at h
            by_cases hf2 : f = 2
            · have hk2 : f' = 2#u32 := UScalar.eq_of_val_eq (by rw [hf, hf2]; rfl)
              simp only [hk2, ↓reduceIte]
              simp only [hf2, ↓reduceIte] at h
              cases eid
              · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
                rcases hs : string (sBytes b) q e wt with _ | ⟨o, q2⟩
                · simp [hs] at h
                · simp only [hs] at h
                  apply WP.spec_bind (string_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
                  rintro (⟨o', q2'⟩ | err) hv
                  · obtain ⟨o1, q1, heq2, ho, hq2⟩ := hv
                    obtain ⟨rfl, rfl⟩ : o' = o1 ∧ q2' = q1 := by
                      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq2; exact heq2
                    subst ho; subst hq2
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                      uncurry_apply_pair]
                    obtain ⟨hb1, hb2, hb3⟩ := string_bound hs
                    refine WP.spec_mono (ih out o' q2' q2' ty true base acc r eo' eq' (by omega)
                      (by omega) (by omega) hout (by omega) h) ?_
                    rintro _ ⟨a, c, out3, h1, h2, h3, h4, h5⟩
                    exact ⟨a, c, out3, h1, h2, h3, h4, by omega⟩
                  · exfalso; simp at hv
              · simp at h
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
                  refine WP.spec_mono (ih out eo eq p1 ty eid base acc r eo' eq' (by omega) heo heq
                    hout (by omega) h) ?_
                  rintro _ ⟨a, c, out3, h1, h2, h3, h4, h5⟩
                  exact ⟨a, c, out3, h1, h2, h3, h4, by omega⟩
                · exfalso; simp at hv
        · exfalso; simp at hv
    · have hpv : ¬ p.val < e.val := hp
      simp only [hp, ↓reduceIte]
      simp only [uidGo, hpv, ↓reduceIte] at h
      cases ty
      · simp at h
      · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        show (ok (core.result.Result.Ok (eo, eq), out) : Result _) ⦃ _ ⦄
        rw [WP.spec_ok]
        exact ⟨eo, eq, out, rfl, rfl, rfl, hout, by omega⟩

theorem uidGo_bound (d : ByteArray) (e : Nat) :
    ∀ (n : Nat) (acc : List UInt8) (eo eq : Nat) (ty eid : Bool) (p : Nat) (r : List UInt8)
      (eo' eq' : Nat), eo ≤ eq → eq ≤ e → uidGo d e n acc eo eq ty eid p = some (r, eo', eq') →
      eo' ≤ eq' ∧ eq' ≤ e := by
  intro n
  induction n with
  | zero =>
    intro acc eo eq ty eid p r eo' eq' h1 h2 h
    simp only [uidGo] at h
    split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        omega
      · simp at h
  | succ n ih =>
    intro acc eo eq ty eid p r eo' eq' h1 h2 h
    simp only [uidGo] at h
    split at h
    · rcases ht : tag d p e with _ | ⟨f, wt, q⟩
      · simp [ht] at h
      · simp only [ht] at h
        by_cases hf1 : f = 1
        · simp only [hf1, ↓reduceIte] at h
          cases ty
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            rcases hs : sub d q e wt with _ | ⟨o, q2⟩
            · simp [hs] at h
            · simp only [hs] at h
              rcases hn : nameInto d o q2 with _ | r1
              · simp [hn] at h
              · simp only [hn] at h
                exact ih _ _ _ _ _ _ _ _ _ h1 h2 h
          · simp at h
        · simp only [hf1, ↓reduceIte] at h
          by_cases hf2 : f = 2
          · simp only [hf2, ↓reduceIte] at h
            cases eid
            · simp only [Bool.false_eq_true, ↓reduceIte] at h
              rcases hs : string d q e wt with _ | ⟨o, q2⟩
              · simp [hs] at h
              · simp only [hs] at h
                have := string_bound hs
                exact ih _ _ _ _ _ _ _ _ _ (by omega) (by omega) h
            · simp at h
          · simp only [hf2, ↓reduceIte] at h
            rcases hs : skip d q e wt with _ | p'
            · simp [hs] at h
            · simp only [hs] at h
              exact ih _ _ _ _ _ _ _ _ _ h1 h2 h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        omega
      · simp at h

theorem uid_parts_complete (b : Slice Std.U8) (s e : Std.Usize) (he : e.val ≤ b.length)
    (hse : s.val ≤ e.val) (out : alloc.vec.Vec Std.U8) {r : List UInt8} {eo' eq' : Nat}
    (hl : out.length + 2 * (e.val - s.val) ≤ Usize.max)
    (h : uidParts (sBytes b) s.val e.val = some (r, eo', eq')) :
    proto.uid_parts b s e out ⦃ res => ∃ a c out', res = (.Ok (a, c), out') ∧ a.val = eo' ∧
      c.val = eq' ∧ out'.val.map toU8 = out.val.map toU8 ++ r ∧
      out'.length ≤ out.length + 2 * (e.val - s.val) ⦄ := by
  unfold proto.uid_parts
  exact uid_parts_loop_complete b s e he (e.val - s.val) out s s s false false
    (out.val.map toU8) [] r eo' eq' hse le_rfl hse (by simp) hl h

/-- The key bytes of a UID: `[u32 tlen][type][u32 elen][eid]`, from the type bytes `t` and the
    id at `eo..eq`. -/
def uidKey (d : ByteArray) (s e : Nat) : Option (List UInt8) :=
  match uidParts d s e with
  | none => none
  | some (t, eo, eq) =>
    if 0xFFFFFFFF < t.length then none
    else if 0xFFFFFFFF < eq - eo then none
    else some (KernelProofs.le32 t.length.toUInt32 ++ t ++ KernelProofs.le32 (eq - eo).toUInt32 ++
      slc d eo eq)

theorem toU32_cast_usize (x : Std.Usize) (n : Nat) (hx : x.val = n) :
    toU32 (UScalar.cast .U32 x) = n.toUInt32 := by
  apply UInt32.toNat_inj.mp
  have h1 : (toU32 (UScalar.cast .U32 x)).toNat = (UScalar.cast .U32 x).val := rfl
  rw [h1, UScalar.cast_val_eq, hx]
  simp [UScalarTy.numBits, Nat.toUInt32, UInt32.toNat_ofNat]

theorem uid_key_complete (b : Slice Std.U8) (s e : Std.Usize) (he : e.val ≤ b.length)
    (hse : s.val ≤ e.val) (key tmp : alloc.vec.Vec Std.U8) {kb : List UInt8}
    (hl : key.length + 4 * (e.val - s.val) + 2 ^ 33 ≤ Usize.max)
    (h : uidKey (sBytes b) s.val e.val = some kb) :
    proto.uid_key b s e key tmp ⦃ res => ∃ key' tmp', res = (.Ok (), key', tmp') ∧
      key'.val.map toU8 = key.val.map toU8 ++ kb ∧ key'.length = key.length + kb.length ⦄ := by
  unfold uidKey at h
  rcases hu : uidParts (sBytes b) s.val e.val with _ | ⟨t, eo, eq⟩
  · simp [hu] at h
  · simp only [hu] at h
    by_cases h1 : 0xFFFFFFFF < t.length
    · simp [h1] at h
    by_cases h2 : 0xFFFFFFFF < eq - eo
    · simp [h1, h2] at h
    simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hb : eo ≤ eq ∧ eq ≤ e.val := by
      have := uidGo_bound (sBytes b) e.val (e.val - s.val) [] s.val s.val false false s.val t eo eq
        le_rfl hse hu
      exact this
    unfold proto.uid_key
    have hsz : 2 * (e.val - s.val) ≤ Usize.max := by omega
    step*
    have htl : tmp1.length = 0 := by simp [alloc.vec.Vec.length, tmp1_post]
    apply WP.spec_bind (uid_parts_complete b s e he hse tmp1 (by omega) hu)
    rintro ⟨r, tmp2⟩ ⟨a, c, tmp3, heq, ha, hc, hout, hlen⟩
    obtain ⟨rfl, rfl⟩ : r = .Ok (a, c) ∧ tmp2 = tmp3 := by
      simp only [Prod.mk.injEq] at heq; exact heq
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
    have hlen2 : tmp2.length = t.length := by
      have := congrArg List.length hout
      simp only [List.length_map, List.length_append] at this
      simp only [alloc.vec.Vec.length, htl] at *
      omega
    have hlv : (alloc.vec.Vec.len tmp2).val = t.length := by
      simp only [alloc.vec.Vec.len, alloc.vec.Vec.length] at hlen2 ⊢; exact hlen2
    have hn1 : ¬ alloc.vec.Vec.len tmp2 > 4294967295#usize := by scalar_tac
    have hn2 : ¬ (c.val - a.val) > 4294967295 := by omega
    simp only [hn1, ↓reduceIte]
    step*
    have hi3 : toU32 i3 = t.length.toUInt32 := by
      rw [i3_post]; exact toU32_cast_usize _ _ hlv
    step with push_u32_spec key i3 (by simp only [alloc.vec.Vec.length] at hl ⊢; omega) as
      ⟨key1, xs1, hk1, hx1⟩
    have hx1l : xs1.length = 4 := by
      have := congrArg List.length hx1; simpa [le32] using this
    have hd : tmp2.deref.length = t.length := by
      simpa [alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.length] using hlen2
    have hk1l : key1.length = key.length + 4 := by
      simp only [alloc.vec.Vec.length, hk1, List.length_append, hx1l]
    step with extend_from_slice_spec key1 tmp2.deref (by omega) as ⟨key2, hk2⟩
    step as ⟨i4, hi4⟩
    have hi4v : toU32 i4 = (eq - eo).toUInt32 := by
      rw [hi4]; exact toU32_cast_usize _ _ (by omega)
    have hdv : (tmp2.deref).val.length = t.length := by
      simpa [alloc.vec.Vec.deref, alloc.vec.Vec.length] using hlen2
    have hk2l : key2.length = key.length + 4 + t.length := by
      have := congrArg List.length hk2
      simp only [alloc.vec.Vec.length, List.length_append, hdv] at this hk1l ⊢
      omega
    step with push_u32_spec key2 i4 (by simp only [alloc.vec.Vec.length] at hl hk2l ⊢; omega) as
      ⟨key3, xs3, hk3, hx3⟩
    have hx3l : xs3.length = 4 := by
      have := congrArg List.length hx3; simpa [le32] using this
    have hk3l : key3.length = key.length + 4 + t.length + 4 := by
      have := congrArg List.length hk3
      simp only [alloc.vec.Vec.length, List.length_append, hx3l] at this hk2l ⊢
      omega
    step with push_range_total key3 b a c (by omega) (by omega)
      (by simp only [alloc.vec.Vec.length] at hl hk3l hlen hlen2 htl ⊢; omega) as ⟨key4, hk4, hk4l⟩
    have hdm : tmp2.deref.val.map toU8 = t := by
      have : tmp2.deref.val = tmp2.val := by simp [alloc.vec.Vec.deref]
      rw [this, hout, tmp1_post]; rfl
    refine ⟨key4, tmp2, rfl, rfl, ?_, ?_⟩
    · rw [hk4, hk3, hk2, hk1]
      simp only [List.map_append, hx1, hx3, hi3, hi4v, hdm, slc_sBytes, ← ha, ← hc, List.append_assoc]
    · have hs : (bs b eo eq).length = eq - eo := bs_length b (by omega)
      simp only [alloc.vec.Vec.length, List.length_append] at hk4l hk3l ⊢
      rw [slc_sBytes]
      simp only [hk4l, hk3l, hs, le32_length]
      omega

end KernelProofs.ProtoStrict
