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

import CedarxProofs.ProtoStrictExtApp
import CedarxProofs.ProtoRec
import CedarxProofs.ProtoStrictRec

/-!
# Values in the strict decoder

`value`, `set_value`, `record_value` and `map_entry` (`kernel/src/proto.rs`) call each other, one
level deeper at each set element and record entry. The strict decoder accepts a value that is a
literal, an extension call, a set of values or a record of values whose keys are all different.
It tracks the decision and the keys of a record, not the value.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Proto.Thm
open _root_.Proto

namespace CedarxProofs.ProtoStrict

open CedarxProofs.ProtoWire CedarxProofs.Utf8 CedarxProofs.ProtoUtf8 CedarxProofs.ProtoName
open CedarxProofs.ProtoRec (kb Fld)
open CedarxProofs.ProtoExpr

/-- A kind of expression that is a value: a literal, an extension call, a set or a record. -/
def isValueKind (f : Nat) : Prop := f = 1 ∨ f = 9 ∨ f = 14 ∨ f = 15

instance (f : Nat) : Decidable (isValueKind f) := by unfold isValueKind; infer_instance

/-- A kind of expression. -/
def isKind (f : Nat) : Prop := f = 1 ∨ f = 2 ∨ (4 ≤ f ∧ f ≤ 16)

instance (f : Nat) : Decidable (isKind f) := by unfold isKind; infer_instance

mutual

/-- The loop of `value`. -/
def valGo (d : ByteArray) (e depth : Nat) : Nat → Bool → Nat → Option Unit
  | 0, seen, p => if p < e then none else if seen then some () else none
  | n + 1, seen, p =>
    if hd : depth < 128 then
      if p < e then
        match tag d p e with
        | none => none
        | some (f, wt, q) =>
          if isKind f then
            if seen then none
            else if ¬ isValueKind f then none
            else match sub d q e wt with
              | none => none
              | some (o, q2) =>
                if f = 1 then
                  match literalS d o q2 with
                  | none => none
                  | some _ => valGo d e depth n true q2
                else if f = 9 then
                  match extApp d o q2 depth with
                  | none => none
                  | some _ => valGo d e depth n true q2
                else if f = 14 then
                  match setVal d o q2 depth with
                  | none => none
                  | some _ => valGo d e depth n true q2
                else
                  match recVal d o q2 depth with
                  | none => none
                  | some _ => valGo d e depth n true q2
          else
            match skip d q e wt with
            | none => none
            | some p' => valGo d e depth n seen p'
      else if seen then some () else none
    else none
termination_by n _ _ => (128 - depth, 5, n)

/-- The loop of `set_value`. -/
def setGo (d : ByteArray) (e depth : Nat) : Nat → Nat → Option Unit
  | 0, p => if p < e then none else some ()
  | n + 1, p =>
    if hd : depth < 128 then
      if p < e then
        match tag d p e with
        | none => none
        | some (f, wt, q) =>
          if f = 1 then
            match sub d q e wt with
            | none => none
            | some (x, y) =>
              match value d x y (depth + 1) with
              | none => none
              | some _ => setGo d e depth n y
          else
            match skip d q e wt with
            | none => none
            | some p' => setGo d e depth n p'
      else some ()
    else none
termination_by n _ => (128 - depth, 3, n)

/-- The loop of `record_value`: the keys read so far. -/
def recGo (d : ByteArray) (e depth : Nat) : Nat → List (List UInt8) → Nat → Option Unit
  | 0, _, p => if p < e then none else some ()
  | n + 1, keys, p =>
    if hd : depth < 128 then
      if p < e then
        match tag d p e with
        | none => none
        | some (f, wt, q) =>
          if f = 1 then
            match sub d q e wt with
            | none => none
            | some (x, y) =>
              match mapEntry d x y (depth + 1) with
              | none => none
              | some k => if k ∈ keys then none else recGo d e depth n (k :: keys) y
          else
            match skip d q e wt with
            | none => none
            | some p' => recGo d e depth n keys p'
      else some ()
    else none
termination_by n _ _ => (128 - depth, 3, n)

/-- The loop of `map_entry`: the bytes of the key. -/
def meGo (d : ByteArray) (e depth : Nat) : Nat → Nat → Nat → Bool → Bool → Nat →
    Option (List UInt8)
  | 0, s1, s2, _, vseen, p => if p < e then none else if vseen then some (slc d s1 s2) else none
  | n + 1, s1, s2, kseen, vseen, p =>
    if p < e then
      match tag d p e with
      | none => none
      | some (f, wt, q) =>
        if f = 1 then
          if kseen then none
          else match string d q e wt with
            | none => none
            | some (i, p1) => meGo d e depth n i p1 true vseen p1
        else if f = 2 then
          if vseen then none
          else match sub d q e wt with
            | none => none
            | some (o, q2) =>
              match value d o q2 depth with
              | none => none
              | some _ => meGo d e depth n s1 s2 kseen true q2
        else none
    else if vseen then some (slc d s1 s2) else none
termination_by n _ _ _ _ _ => (128 - depth, 7, n)

def value (d : ByteArray) (s e depth : Nat) : Option Unit :=
  if 128 ≤ depth then none else valGo d e depth (e - s) false s
termination_by (128 - depth, 6, 0)

def setVal (d : ByteArray) (s e depth : Nat) : Option Unit := setGo d e depth (e - s) s
termination_by (128 - depth, 4, 0)

def recVal (d : ByteArray) (s e depth : Nat) : Option Unit := recGo d e depth (e - s) [] s
termination_by (128 - depth, 4, 0)

def mapEntry (d : ByteArray) (s e depth : Nat) : Option (List UInt8) :=
  meGo d e depth (e - s) s s false false s
termination_by (128 - depth, 8, 0)

end

/-- `value` at depth `depth` is complete on the input `b`. -/
def ValComplete (b : Slice Std.U8) (depth : Nat) : Prop :=
  ∀ (s e : Std.Usize) (dp : Std.U32), dp.val = depth → e.val ≤ b.length → s.val ≤ e.val →
    value (sBytes b) s.val e.val depth = some () →
    proto.value b s e dp ⦃ res => ∃ pv, res = .Ok pv ⦄

/-- `set_value` at depth `depth` is complete on the input `b`. -/
def SetComplete (b : Slice Std.U8) (depth : Nat) : Prop :=
  ∀ (s e : Std.Usize) (dp : Std.U32), dp.val = depth → e.val ≤ b.length → s.val ≤ e.val →
    setVal (sBytes b) s.val e.val depth = some () →
    proto.set_value b s e dp ⦃ res => ∃ pv, res = .Ok pv ⦄

/-- `record_value` at depth `depth` is complete on the input `b`. -/
def RecComplete (b : Slice Std.U8) (depth : Nat) : Prop :=
  ∀ (s e : Std.Usize) (dp : Std.U32), dp.val = depth → e.val ≤ b.length → s.val ≤ e.val →
    recVal (sBytes b) s.val e.val depth = some () →
    proto.record_value b s e dp ⦃ res => ∃ pv, res = .Ok pv ⦄

/-- `map_entry` at depth `depth` is complete on the input `b`. -/
def MapComplete (b : Slice Std.U8) (depth : Nat) : Prop :=
  ∀ (s e : Std.Usize) (dp : Std.U32) (k : List UInt8), dp.val = depth → e.val ≤ b.length →
    s.val ≤ e.val → mapEntry (sBytes b) s.val e.val depth = some k →
    proto.map_entry b s e dp ⦃ res => ∃ kv, res = .Ok kv ∧ kb kv.1 = k ⦄

theorem set_value_loop_complete (b : Slice Std.U8) (e : Std.Usize) (depth : Std.U32)
    (hdep : depth.val < 128) (he : e.val ≤ b.length) (hsz : 2 * b.length + 2 ≤ Usize.max)
    (hVal : ValComplete b (depth.val + 1)) :
    ∀ (n : Nat) (vs : alloc.vec.Vec pack.PValue) (p : Std.Usize), p.val ≤ e.val →
      vs.length ≤ p.val → setGo (sBytes b) e.val depth.val n p.val = some () →
      proto.set_value_loop b e depth vs p ⦃ res => ∃ pv, res = .Ok pv ⦄ := by
  intro n
  induction n with
  | zero =>
    intro vs p hpe hvs h
    unfold proto.set_value_loop
    simp only [setGo] at h
    have hp : ¬ p < e := by
      intro hh; have : p.val < e.val := hh; simp [this] at h
    simp only [hp, ↓reduceIte]
    show (ok (core.result.Result.Ok (pack.PValue.Set vs)) : Result _) ⦃ _ ⦄
    rw [WP.spec_ok]
    exact ⟨_, rfl⟩
  | succ n ih =>
    intro vs p hpe hvs h
    unfold proto.set_value_loop
    by_cases hp : p < e
    · simp only [hp, ↓reduceIte]
      have hpv : p.val < e.val := hp
      simp only [setGo, hdep, hpv, ↓reduceDIte, ↓reduceIte] at h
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
            rcases hs : sub (sBytes b) q e wt with _ | ⟨x, y⟩
            · simp [hs] at h
            · simp only [hs] at h
              apply WP.spec_bind (sub_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
              rintro (⟨x', y'⟩ | err) hv'
              · obtain ⟨o1, q1, heq2, ho, hq2⟩ := hv'
                obtain ⟨rfl, rfl⟩ : x' = o1 ∧ y' = q1 := by
                  simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq2; exact heq2
                subst ho; subst hq2
                simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                  uncurry_apply_pair]
                obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
                rcases hx : value (sBytes b) x'.val y'.val (depth.val + 1) with _ | u
                · simp [hx] at h
                · simp only [hx] at h
                  step as ⟨i, hi⟩
                  apply WP.spec_bind (hVal x' y' i (by scalar_tac) (by omega) hb2 hx)
                  rintro (pv | err) hv''
                  · obtain ⟨pv1, heq3⟩ := hv''
                    obtain rfl : pv = pv1 := by
                      simp only [core.result.Result.Ok.injEq] at heq3; exact heq3
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
                    step with alloc.vec.Vec.push_spec vs pv (by simp only [alloc.vec.Vec.length] at hvs; omega) as ⟨vs1, hvs1⟩
                    exact ih vs1 y' (by omega)
                      (by simp only [alloc.vec.Vec.length, hvs1, List.length_append] at hvs ⊢; simp; omega) h
                  · exfalso; simp at hv''
              · exfalso; simp at hv'
          · have hk : ¬ f' = 1#u32 := fun hh => hf1 (by rw [← hf, hh]; rfl)
            simp only [hk, ↓reduceIte]
            simp only [hf1, ↓reduceIte] at h
            rcases hs : skip (sBytes b) q e wt with _ | p'
            · simp [hs] at h
            · simp only [hs] at h
              apply WP.spec_bind (skip_complete b q' e wt' he hqe (by rw [hq, hwt]; exact hs))
              rintro (p1 | err) hv'
              · obtain ⟨p2, heq2, hp2⟩ := hv'
                obtain rfl : p1 = p2 := by
                  simp only [core.result.Result.Ok.injEq] at heq2; exact heq2
                simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                  uncurry_apply_pair]
                obtain ⟨hb1, hb2⟩ := skip_bound hs
                rw [← hp2] at h
                exact ih vs p1 (by omega) (by omega) h
              · exfalso; simp at hv'
        · exfalso; simp at hv
    · have hpv : ¬ p.val < e.val := hp
      simp only [hp, ↓reduceIte]
      simp only [setGo, hdep, hpv, ↓reduceDIte, ↓reduceIte] at h
      show (ok (core.result.Result.Ok (pack.PValue.Set vs)) : Result _) ⦃ _ ⦄
      rw [WP.spec_ok]
      exact ⟨_, rfl⟩

theorem map_entry_loop_complete (b : Slice Std.U8) (e : Std.Usize) (depth : Std.U32)
    (he : e.val ≤ b.length) (hsz : 2 * b.length + 2 ≤ Usize.max)
    (hVal : ValComplete b depth.val) :
    ∀ (n : Nat) (s s1 s2 p : Std.Usize) (kseen vseen : Bool) (v : pack.PValue) (k : List UInt8),
      p.val ≤ e.val → s1.val ≤ s2.val → s2.val ≤ e.val →
      meGo (sBytes b) e.val depth.val n s1.val s2.val kseen vseen p.val = some k →
      proto.map_entry_loop b s e depth s1 s2 kseen v vseen p ⦃ res =>
        ∃ kv, res = .Ok kv ∧ kb kv.1 = k ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s s1 s2 p kseen vseen v k hpe h12 h2e h
    unfold proto.map_entry_loop
    simp only [meGo] at h
    have hp : ¬ p < e := by
      intro hh; have : p.val < e.val := hh; simp [this] at h
    simp only [hp, ↓reduceIte]
    simp only [show ¬ p.val < e.val from hp, ↓reduceIte] at h
    cases vseen
    · simp at h
    · simp only [↓reduceIte, Option.some.injEq] at h
      simp only [↓reduceIte]
      step*
      all_goals first
        | (simp [alloc.vec.Vec.length, alloc.vec.Vec.with_capacity]; omega)
        | (refine ⟨(key1, v), rfl, ?_⟩
           show List.map toU8 key1.val = k
           rw [key1_post, ← h, slc_sBytes]
           simp [alloc.vec.Vec.with_capacity])
  | succ n ih =>
    intro s s1 s2 p kseen vseen v k hpe h12 h2e h
    unfold proto.map_entry_loop
    by_cases hp : p < e
    · simp only [hp, ↓reduceIte]
      have hpv : p.val < e.val := hp
      simp only [meGo, hpv, ↓reduceIte] at h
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
            cases kseen
            · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              rcases hs : string (sBytes b) q e wt with _ | ⟨i0, p1⟩
              · simp [hs] at h
              · simp only [hs] at h
                apply WP.spec_bind (string_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
                rintro (⟨i', p1'⟩ | err) hv'
                · obtain ⟨o1, q1, heq2, ho, hq2⟩ := hv'
                  obtain ⟨rfl, rfl⟩ : i' = o1 ∧ p1' = q1 := by
                    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq2; exact heq2
                  subst ho; subst hq2
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                    uncurry_apply_pair]
                  obtain ⟨hb1, hb2, hb3⟩ := string_bound hs
                  exact ih s i' p1' p1' true vseen v k (by omega) (by omega) (by omega) h
                · exfalso; simp at hv'
            · simp at h
          · have hk : ¬ f' = 1#u32 := fun hh => hf1 (by rw [← hf, hh]; rfl)
            simp only [hk, ↓reduceIte]
            simp only [hf1, ↓reduceIte] at h
            by_cases hf2 : f = 2
            · have hk2 : f' = 2#u32 := UScalar.eq_of_val_eq (by rw [hf, hf2]; rfl)
              simp only [hk2, ↓reduceIte]
              simp only [hf2, ↓reduceIte] at h
              cases vseen
              · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
                rcases hs : sub (sBytes b) q e wt with _ | ⟨o, q2⟩
                · simp [hs] at h
                · simp only [hs] at h
                  apply WP.spec_bind (sub_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
                  rintro (⟨o', q2'⟩ | err) hv'
                  · obtain ⟨o1, q1, heq2, ho, hq2⟩ := hv'
                    obtain ⟨rfl, rfl⟩ : o' = o1 ∧ q2' = q1 := by
                      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq2; exact heq2
                    subst ho; subst hq2
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                      uncurry_apply_pair]
                    obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
                    rcases hx : value (sBytes b) o'.val q2'.val depth.val with _ | u
                    · simp [hx] at h
                    · simp only [hx] at h
                      apply WP.spec_bind (hVal o' q2' depth rfl (by omega) hb2 hx)
                      rintro (pv | err) hv''
                      · obtain ⟨pv1, heq3⟩ := hv''
                        obtain rfl : pv = pv1 := by
                          simp only [core.result.Result.Ok.injEq] at heq3; exact heq3
                        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
                        exact ih s s1 s2 q2' kseen true pv k (by omega) h12 h2e h
                      · exfalso; simp at hv''
                  · exfalso; simp at hv'
              · simp at h
            · simp [hf2] at h
        · exfalso; simp at hv
    · have hpv : ¬ p.val < e.val := hp
      simp only [hp, ↓reduceIte]
      simp only [meGo, hpv, ↓reduceIte] at h
      cases vseen
      · simp at h
      · simp only [↓reduceIte, Option.some.injEq] at h
        simp only [↓reduceIte]
        step*
        all_goals first
          | (simp [alloc.vec.Vec.length, alloc.vec.Vec.with_capacity]; omega)
          | (refine ⟨(key1, v), rfl, ?_⟩
             show List.map toU8 key1.val = k
             rw [key1_post, ← h, slc_sBytes]
             simp [alloc.vec.Vec.with_capacity])

theorem record_value_loop_complete (b : Slice Std.U8) (e : Std.Usize) (depth : Std.U32)
    (hdep : depth.val < 128) (he : e.val ≤ b.length) (hsz : 2 * b.length + 2 ≤ Usize.max)
    (hMap : MapComplete b (depth.val + 1)) :
    ∀ (n : Nat) (fs : alloc.vec.Vec CedarxProofs.ProtoRec.Fld) (keys : List (List UInt8))
      (p : Std.Usize), p.val ≤ e.val → fs.length ≤ p.val →
      (keysOf fs).Pairwise (· < ·) → (∀ k, k ∈ keysOf fs ↔ k ∈ keys) →
      recGo (sBytes b) e.val depth.val n keys p.val = some () →
      proto.record_value_loop b e depth fs p ⦃ res => ∃ pv, res = .Ok pv ⦄ := by
  intro n
  induction n with
  | zero =>
    intro fs keys p hpe hfs hsort hmem h
    unfold proto.record_value_loop
    simp only [recGo] at h
    have hp : ¬ p < e := by
      intro hh; have : p.val < e.val := hh; simp [this] at h
    simp only [hp, ↓reduceIte]
    show (ok (core.result.Result.Ok (pack.PValue.Record fs)) : Result _) ⦃ _ ⦄
    rw [WP.spec_ok]
    exact ⟨_, rfl⟩
  | succ n ih =>
    intro fs keys p hpe hfs hsort hmem h
    unfold proto.record_value_loop
    by_cases hp : p < e
    · simp only [hp, ↓reduceIte]
      have hpv : p.val < e.val := hp
      simp only [recGo, hdep, hpv, ↓reduceDIte, ↓reduceIte] at h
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
            rcases hs : sub (sBytes b) q e wt with _ | ⟨x, y⟩
            · simp [hs] at h
            · simp only [hs] at h
              apply WP.spec_bind (sub_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
              rintro (⟨x', y'⟩ | err) hv'
              · obtain ⟨o1, q1, heq2, ho, hq2⟩ := hv'
                obtain ⟨rfl, rfl⟩ : x' = o1 ∧ y' = q1 := by
                  simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq2; exact heq2
                subst ho; subst hq2
                simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                  uncurry_apply_pair]
                obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
                rcases hx : mapEntry (sBytes b) x'.val y'.val (depth.val + 1) with _ | k
                · simp [hx] at h
                · simp only [hx] at h
                  by_cases hkm : k ∈ keys
                  · simp [hkm] at h
                  · simp only [hkm, ↓reduceIte] at h
                    step as ⟨i, hi⟩
                    apply WP.spec_bind (hMap x' y' i k (by scalar_tac) (by omega) hb2 hx)
                    rintro (kv | err) hv''
                    · obtain ⟨kv1, heq3, hkv⟩ := hv''
                      obtain rfl : kv = kv1 := by
                        simp only [core.result.Result.Ok.injEq] at heq3; exact heq3
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
                      have hnew : kb kv.1 ∉ keysOf fs := by
                        rw [hkv, hmem]; exact hkm
                      apply WP.spec_bind (insert_field_complete fs kv hsort hnew (by
                        simp only [alloc.vec.Vec.length] at hfs ⊢; omega))
                      rintro ⟨b1, fs1⟩ ⟨hb1', hl1, hs1, hm1⟩
                      try simp only at hb1' hl1
                      subst hb1'
                      try simp only [↓reduceIte]
                      exact ih fs1 (k :: keys) y' (by omega)
                        (by simp only [alloc.vec.Vec.length] at hfs hl1 ⊢; omega) hs1
                        (by intro k'; rw [hm1, hkv, hmem]; simp) h
                    · exfalso; simp at hv''
              · exfalso; simp at hv'
          · have hk : ¬ f' = 1#u32 := fun hh => hf1 (by rw [← hf, hh]; rfl)
            simp only [hk, ↓reduceIte]
            simp only [hf1, ↓reduceIte] at h
            rcases hs : skip (sBytes b) q e wt with _ | p'
            · simp [hs] at h
            · simp only [hs] at h
              apply WP.spec_bind (skip_complete b q' e wt' he hqe (by rw [hq, hwt]; exact hs))
              rintro (p1 | err) hv'
              · obtain ⟨p2, heq2, hp2⟩ := hv'
                obtain rfl : p1 = p2 := by
                  simp only [core.result.Result.Ok.injEq] at heq2; exact heq2
                simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                  uncurry_apply_pair]
                obtain ⟨hb1, hb2⟩ := skip_bound hs
                rw [← hp2] at h
                exact ih fs keys p1 (by omega) (by omega) hsort hmem h
              · exfalso; simp at hv'
        · exfalso; simp at hv
    · have hpv : ¬ p.val < e.val := hp
      simp only [hp, ↓reduceIte]
      simp only [recGo, hdep, hpv, ↓reduceDIte, ↓reduceIte] at h
      show (ok (core.result.Result.Ok (pack.PValue.Record fs)) : Result _) ⦃ _ ⦄
      rw [WP.spec_ok]
      exact ⟨_, rfl⟩

theorem is_value_kind_eq (f : Std.U32) :
    proto.is_value_kind f = ok (decide (f.val = 1 ∨ f.val = 9 ∨ f.val = 14 ∨ f.val = 15)) := by
  unfold proto.is_value_kind
  by_cases h1 : f = 1#u32
  · simp [h1]
  by_cases h2 : f = 9#u32
  · simp [h2]
  by_cases h3 : f = 14#u32
  · simp [h3]
  have e1 : ¬ f.val = 1 := fun hh => h1 (UScalar.eq_of_val_eq hh)
  have e2 : ¬ f.val = 9 := fun hh => h2 (UScalar.eq_of_val_eq hh)
  have e3 : ¬ f.val = 14 := fun hh => h3 (UScalar.eq_of_val_eq hh)
  simp only [h1, h2, h3, ↓reduceIte, e1, e2, e3, false_or]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  constructor
  · intro hh; rw [hh]; rfl
  · intro hh; exact UScalar.eq_of_val_eq (by rw [hh]; rfl)

theorem value_loop_complete (b : Slice Std.U8) (e : Std.Usize) (depth : Std.U32)
    (hdep : depth.val < 128) (he : e.val ≤ b.length) (hsz : 4 * b.length + 2 ≤ Usize.max)
    (hApp : AppComplete b depth.val) (hSet : SetComplete b depth.val)
    (hRec : RecComplete b depth.val) :
    ∀ (n : Nat) (s : Std.Usize) (v : pack.PValue) (seen : Bool) (p : Std.Usize),
      p.val ≤ e.val → valGo (sBytes b) e.val depth.val n seen p.val = some () →
      proto.value_loop b s e depth v seen p ⦃ res => ∃ pv, res = .Ok pv ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s v seen p hpe h
    unfold proto.value_loop
    simp only [valGo] at h
    have hp : ¬ p < e := by
      intro hh; have : p.val < e.val := hh; simp [this] at h
    simp only [hp, ↓reduceIte]
    simp only [show ¬ p.val < e.val from hp, ↓reduceIte] at h
    cases seen
    · simp at h
    · simp only [↓reduceIte]
      show (ok (core.result.Result.Ok v) : Result _) ⦃ _ ⦄
      rw [WP.spec_ok]
      exact ⟨_, rfl⟩
  | succ n ih =>
    intro s v seen p hpe h
    unfold proto.value_loop
    by_cases hp : p < e
    · simp only [hp, ↓reduceIte]
      have hpv : p.val < e.val := hp
      simp only [valGo, hdep, hpv, ↓reduceDIte, ↓reduceIte] at h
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
          rw [is_kind_eq]
          simp only [Std.bind_ok]
          by_cases hk : isKind f
          · have hk' : f'.val = 1 ∨ f'.val = 2 ∨ (4 ≤ f'.val ∧ f'.val ≤ 16) := by
              rw [hf]; exact hk
            simp only [hk', decide_true, ↓reduceIte]
            simp only [hk, ↓reduceIte] at h
            cases seen
            · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              rw [is_value_kind_eq]
              simp only [Std.bind_ok]
              by_cases hvk : isValueKind f
              · have hvk' : f'.val = 1 ∨ f'.val = 9 ∨ f'.val = 14 ∨ f'.val = 15 := by
                  rw [hf]; exact hvk
                simp only [hvk', decide_true, ↓reduceIte]
                simp only [hvk, not_true_eq_false, ↓reduceIte] at h
                rcases hs : sub (sBytes b) q e wt with _ | ⟨o, q2⟩
                · simp [hs] at h
                · simp only [hs] at h
                  apply WP.spec_bind (sub_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
                  rintro (⟨o', q2'⟩ | err) hv'
                  · obtain ⟨o1, q1, heq2, ho, hq2⟩ := hv'
                    obtain ⟨rfl, rfl⟩ : o' = o1 ∧ q2' = q1 := by
                      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq2; exact heq2
                    subst ho; subst hq2
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                      uncurry_apply_pair]
                    obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
                    by_cases hf1 : f = 1
                    · have hk1 : f' = 1#u32 := UScalar.eq_of_val_eq (by rw [hf, hf1]; rfl)
                      simp only [hk1, ↓reduceIte]
                      simp only [hf1, ↓reduceIte] at h
                      rcases hl : literalS (sBytes b) o'.val q2'.val with _ | u
                      · simp [hl] at h
                      · simp only [hl] at h
                        apply WP.spec_bind (literal_complete b o' q2' (by omega) hb2 hsz hl)
                        rintro (pv | err) hv''
                        · obtain ⟨pv1, heq3⟩ := hv''
                          obtain rfl : pv = pv1 := by
                            simp only [core.result.Result.Ok.injEq] at heq3; exact heq3
                          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
                          exact ih s pv true q2' (by omega) h
                        · exfalso; simp at hv''
                    · have hk1 : ¬ f' = 1#u32 := fun hh => hf1 (by rw [← hf, hh]; rfl)
                      simp only [hk1, ↓reduceIte]
                      simp only [hf1, ↓reduceIte] at h
                      by_cases hf9 : f = 9
                      · have hk9 : f' = 9#u32 := UScalar.eq_of_val_eq (by rw [hf, hf9]; rfl)
                        simp only [hk9, ↓reduceIte]
                        simp only [hf9, ↓reduceIte] at h
                        rcases hx : extApp (sBytes b) o'.val q2'.val depth.val with _ | u
                        · simp [hx] at h
                        · simp only [hx] at h
                          apply WP.spec_bind (hApp o' q2' depth u rfl (by omega) hb2 hx)
                          rintro (x | err) hv''
                          · obtain ⟨x1, heq3, hrel3⟩ := hv''
                            obtain rfl : x = x1 := by
                              simp only [core.result.Result.Ok.injEq] at heq3; exact heq3
                            simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
                            rcases x with _ | _ | _ | _ <;> exact ih s _ true q2' (by omega) h
                          · exfalso; simp at hv''
                      · have hk9 : ¬ f' = 9#u32 := fun hh => hf9 (by rw [← hf, hh]; rfl)
                        simp only [hk9, ↓reduceIte]
                        simp only [hf9, ↓reduceIte] at h
                        by_cases hf14 : f = 14
                        · have hk14 : f' = 14#u32 := UScalar.eq_of_val_eq (by rw [hf, hf14]; rfl)
                          simp only [hk14, ↓reduceIte]
                          simp only [hf14, ↓reduceIte] at h
                          rcases hx : setVal (sBytes b) o'.val q2'.val depth.val with _ | u
                          · simp [hx] at h
                          · simp only [hx] at h
                            apply WP.spec_bind (hSet o' q2' depth rfl (by omega) hb2 hx)
                            rintro (x | err) hv''
                            · obtain ⟨x1, heq3⟩ := hv''
                              obtain rfl : x = x1 := by
                                simp only [core.result.Result.Ok.injEq] at heq3; exact heq3
                              simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
                              exact ih s _ true q2' (by omega) h
                            · exfalso; simp at hv''
                        · have hk14 : ¬ f' = 14#u32 := fun hh => hf14 (by rw [← hf, hh]; rfl)
                          simp only [hk14, ↓reduceIte]
                          simp only [hf14, ↓reduceIte] at h
                          rcases hx : recVal (sBytes b) o'.val q2'.val depth.val with _ | u
                          · simp [hx] at h
                          · simp only [hx] at h
                            apply WP.spec_bind (hRec o' q2' depth rfl (by omega) hb2 hx)
                            rintro (x | err) hv''
                            · obtain ⟨x1, heq3⟩ := hv''
                              obtain rfl : x = x1 := by
                                simp only [core.result.Result.Ok.injEq] at heq3; exact heq3
                              simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
                              exact ih s _ true q2' (by omega) h
                            · exfalso; simp at hv''
                  · exfalso; simp at hv'
              · exfalso
                simp [hvk] at h
            · simp at h
          · have hk' : ¬ (f'.val = 1 ∨ f'.val = 2 ∨ (4 ≤ f'.val ∧ f'.val ≤ 16)) := by
              rw [hf]; exact hk
            simp only [hk', decide_false, Bool.false_eq_true, ↓reduceIte]
            simp only [hk, ↓reduceIte] at h
            rcases hs : skip (sBytes b) q e wt with _ | p'
            · simp [hs] at h
            · simp only [hs] at h
              apply WP.spec_bind (skip_complete b q' e wt' he hqe (by rw [hq, hwt]; exact hs))
              rintro (p1 | err) hv'
              · obtain ⟨p2, heq2, hp2⟩ := hv'
                obtain rfl : p1 = p2 := by
                  simp only [core.result.Result.Ok.injEq] at heq2; exact heq2
                simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                  uncurry_apply_pair]
                obtain ⟨hb1, hb2⟩ := skip_bound hs
                rw [← hp2] at h
                exact ih s v seen p1 (by omega) h
              · exfalso; simp at hv'
        · exfalso; simp at hv
    · have hpv : ¬ p.val < e.val := hp
      simp only [hp, ↓reduceIte]
      simp only [valGo, hdep, hpv, ↓reduceDIte, ↓reduceIte] at h
      cases seen
      · simp at h
      · simp only [↓reduceIte]
        show (ok (core.result.Result.Ok v) : Result _) ⦃ _ ⦄
        rw [WP.spec_ok]
        exact ⟨_, rfl⟩

theorem set_value_complete (b : Slice Std.U8) (depth : Nat) (hdep : depth < 128)
    (hsz : 2 * b.length + 2 ≤ Usize.max) (hVal : ValComplete b (depth + 1)) :
    SetComplete b depth := by
  intro s e dp hdp he hse h
  subst hdp
  unfold setVal at h
  unfold proto.set_value
  exact set_value_loop_complete b e dp hdep he hsz hVal (e.val - s.val) (alloc.vec.Vec.new _) s hse
    (by simp [alloc.vec.Vec.length, alloc.vec.Vec.new]) h

theorem record_value_complete (b : Slice Std.U8) (depth : Nat) (hdep : depth < 128)
    (hsz : 2 * b.length + 2 ≤ Usize.max) (hMap : MapComplete b (depth + 1)) :
    RecComplete b depth := by
  intro s e dp hdp he hse h
  subst hdp
  unfold recVal at h
  unfold proto.record_value
  exact record_value_loop_complete b e dp hdep he hsz hMap (e.val - s.val) (alloc.vec.Vec.new _) []
    s hse (by simp [alloc.vec.Vec.length, alloc.vec.Vec.new])
    (by simp [keysOf, alloc.vec.Vec.new]) (by simp [keysOf, alloc.vec.Vec.new]) h

theorem map_entry_complete (b : Slice Std.U8) (depth : Nat) (hsz : 2 * b.length + 2 ≤ Usize.max)
    (hVal : ValComplete b depth) : MapComplete b depth := by
  intro s e dp k hdp he hse h
  subst hdp
  unfold mapEntry at h
  unfold proto.map_entry
  exact map_entry_loop_complete b e dp he hsz hVal (e.val - s.val) s s s s false false _ k hse le_rfl
    (by omega) h

theorem value_complete (b : Slice Std.U8) (depth : Nat) (hdep : depth < 128)
    (hsz : 4 * b.length + 2 ≤ Usize.max) (hApp : AppComplete b depth) (hSet : SetComplete b depth)
    (hRec : RecComplete b depth) : ValComplete b depth := by
  intro s e dp hdp he hse h
  subst hdp
  unfold value at h
  have h128 : ¬ 128 ≤ dp.val := by omega
  simp only [h128, ↓reduceIte] at h
  unfold proto.value
  have hnd : ¬ dp ≥ proto.MAX_NEST := by
    intro hh
    have := (UScalar.le_equiv _ _).mp hh
    rw [max_nest_val] at this
    omega
  simp only [hnd, ↓reduceIte]
  exact value_loop_complete b e dp hdep he hsz hApp hSet hRec (e.val - s.val) s _ false s hse h

theorem val_both_complete (b : Slice Std.U8) (hsz : 4 * b.length + 2 ≤ Usize.max) :
    ∀ (k depth : Nat), 128 - depth ≤ k → depth ≤ 128 →
      ValComplete b depth ∧ (depth < 128 → SetComplete b depth ∧ RecComplete b depth) ∧
        MapComplete b depth := by
  have hsz2 : 2 * b.length + 2 ≤ Usize.max := by omega
  intro k
  induction k with
  | zero =>
    intro depth hk hd
    have h128 : depth = 128 := by omega
    subst h128
    have hv : ValComplete b 128 := by
      intro s e dp hdp he hse h
      unfold value at h
      simp at h
    exact ⟨hv, fun h => absurd h (by omega), map_entry_complete b 128 hsz2 hv⟩
  | succ k ih =>
    intro depth hk hd
    by_cases h128 : depth < 128
    · obtain ⟨hv1, hsr1, hm1⟩ := ih (depth + 1) (by omega) (by omega)
      have hset := set_value_complete b depth h128 hsz2 hv1
      have hrec := record_value_complete b depth h128 hsz2 hm1
      have happ := (ext_both_complete b hsz2 (128 - depth) depth le_rfl).1
      have hv := value_complete b depth h128 hsz happ hset hrec
      exact ⟨hv, fun _ => ⟨hset, hrec⟩, map_entry_complete b depth hsz2 hv⟩
    · have h128' : depth = 128 := by omega
      subst h128'
      have hv : ValComplete b 128 := by
        intro s e dp hdp he hse h
        unfold value at h
        simp at h
      exact ⟨hv, fun h => absurd h (by omega), map_entry_complete b 128 hsz2 hv⟩

end CedarxProofs.ProtoStrict
