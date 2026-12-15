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

import CommonProofs.DurTotal

/-!
# The kernel's `datetime` parser returns

`datetime::parse` returns `ok` for every `b[o..q]` in range. `WfF` states the ranges of the fields the
`date_*` functions produce: `build` needs them for `to_epoch_day` and the offset arithmetic.
-/
open Aeneas Aeneas.Std Result
namespace CommonProofs

open cedar_common_kernel.ext.datetime in
/-- The fields of a datetime the kernel's `date_part`, `time_part`, `millis_part` and
`offset_part` produce lie in the ranges `build` relies on. -/
def WfF (f : Fields) : Prop :=
  f.year.val ≤ 9999 ∧ 1 ≤ f.month.val ∧ f.month.val ≤ 12 ∧ 1 ≤ f.day.val ∧ f.day.val ≤ 31 ∧
  f.hour.val ≤ 23 ∧ f.minute.val ≤ 59 ∧ f.second.val ≤ 59 ∧ f.milli.val ≤ 999 ∧
  -86340 ≤ f.offset.val ∧ f.offset.val ≤ 86340

@[step]
theorem digit_total (s : Slice Std.U8) (i : Usize) :
    cedar_common_kernel.ext.datetime.digit s i ⦃ r =>
      ∀ d, r = some d → i.val < s.len.val ∧ d.val ≤ 9 ⦄ := by
  unfold cedar_common_kernel.ext.datetime.digit
  step*

@[step]
theorem num2_total (s : Slice Std.U8) (i : Usize) :
    cedar_common_kernel.ext.datetime.num2 s i ⦃ r =>
      ∀ d, r = some d → i.val + 1 < s.len.val ∧ d.val ≤ 99 ⦄ := by
  unfold cedar_common_kernel.ext.datetime.num2
  step*

@[step]
theorem num3_total (s : Slice Std.U8) (i : Usize) :
    cedar_common_kernel.ext.datetime.num3 s i ⦃ r =>
      ∀ d, r = some d → i.val + 2 < s.len.val ∧ d.val ≤ 999 ⦄ := by
  unfold cedar_common_kernel.ext.datetime.num3
  step*

@[step]
theorem num4_total (s : Slice Std.U8) (i : Usize) :
    cedar_common_kernel.ext.datetime.num4 s i ⦃ r =>
      ∀ d, r = some d → i.val + 3 < s.len.val ∧ d.val ≤ 9999 ⦄ := by
  unfold cedar_common_kernel.ext.datetime.num4
  step*

@[step]
theorem lit_total (s : Slice Std.U8) (i : Usize) (c : Std.U8) :
    cedar_common_kernel.ext.datetime.lit s i c ⦃ r => r = true → i.val < s.len.val ⦄ := by
  unfold cedar_common_kernel.ext.datetime.lit
  step*

@[step]
theorem bounded2_total (s : Slice Std.U8) (i : Usize) (lo hi : Std.U32) :
    cedar_common_kernel.ext.datetime.bounded2 s i lo hi ⦃ r =>
      ∀ d, r = some d → lo.val ≤ d.val ∧ d.val ≤ hi.val ∧ d.val ≤ 99 ⦄ := by
  unfold cedar_common_kernel.ext.datetime.bounded2
  step*

@[step]
theorem date_part_total (s : Slice Std.U8) :
    cedar_common_kernel.ext.datetime.date_part s ⦃ r =>
      ∀ v, r = some v → v.1.val ≤ 9999 ∧ 1 ≤ v.2.1.val ∧ v.2.1.val ≤ 12 ∧
        1 ≤ v.2.2.val ∧ v.2.2.val ≤ 31 ⦄ := by
  unfold cedar_common_kernel.ext.datetime.date_part
  step*
  have h1 := o_post y ‹_›
  have h2 := o1_post m ‹_›
  have h3 := o2_post d ‹_›
  intro v hv
  simp only [Option.some.injEq] at hv
  subst hv
  simp only
  omega

@[step]
theorem time_part_total (s : Slice Std.U8) :
    cedar_common_kernel.ext.datetime.time_part s ⦃ r =>
      ∀ v, r = some v → v.1.val ≤ 23 ∧ v.2.1.val ≤ 59 ∧ v.2.2.val ≤ 59 ⦄ := by
  unfold cedar_common_kernel.ext.datetime.time_part
  step*

@[step]
theorem millis_part_total (s : Slice Std.U8) :
    cedar_common_kernel.ext.datetime.millis_part s ⦃ r => ∀ v, r = some v → v.val ≤ 999 ⦄ := by
  unfold cedar_common_kernel.ext.datetime.millis_part
  step*

@[step]
theorem one_or_two_total (s : Slice Std.U8) (i : Usize) :
    cedar_common_kernel.ext.datetime.one_or_two s i ⦃ r =>
      ∀ v, r = some v → v.1.val ≤ 99 ⦄ := by
  unfold cedar_common_kernel.ext.datetime.one_or_two
  step*

theorem hcast_i64 (x : Std.U32) : (UScalar.hcast IScalarTy.I64 x).val = (x.val : Int) := by
  have := x.hBounds
  simp at this
  rw [UScalar.hcast_val_eq, Int.bmod_eq_of_le]
  all_goals simp [IScalarTy.numBits]
  omega

@[step]
theorem lift_hcast_i64 (x : Std.U32) : lift (UScalar.hcast IScalarTy.I64 x) ⦃ r => r.val = (x.val : Int) ⦄ := by
  simp [lift, hcast_i64]

@[step]
theorem offset_part_total (s : Slice Std.U8) (i : Usize) :
    cedar_common_kernel.ext.datetime.offset_part s i ⦃ r =>
      ∀ v, r = some v → -86340 ≤ v.1.val ∧ v.1.val ≤ 86340 ⦄ := by
  unfold cedar_common_kernel.ext.datetime.offset_part
  step*
  all_goals
    obtain ⟨i2, i3⟩ := h
    step*
    obtain ⟨i4, i5⟩ := m
    step*
    intro v hv
    simp only [Option.some.injEq] at hv
    subst hv
    simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at *
    simp at *
    omega

@[step]
theorem fields_of_total (d t : Std.U32 × Std.U32 × Std.U32) (milli : Std.U32) (offset : Std.I64) :
    cedar_common_kernel.ext.datetime.fields_of d t milli offset ⦃ f =>
      f.year = d.1 ∧ f.month = d.2.1 ∧ f.day = d.2.2 ∧ f.hour = t.1 ∧ f.minute = t.2.1 ∧
        f.second = t.2.2 ∧ f.milli = milli ∧ f.offset = offset ⦄ := by
  unfold cedar_common_kernel.ext.datetime.fields_of
  obtain ⟨a, b, c⟩ := d
  obtain ⟨e, f, g⟩ := t
  simp [WP.spec_ok]

@[step]
theorem date_only_total (s : Slice Std.U8) :
    cedar_common_kernel.ext.datetime.date_only s ⦃ r => ∀ f, r = some f → WfF f ⦄ := by
  unfold cedar_common_kernel.ext.datetime.date_only
  step*
  have h1 := o_post d ‹_›
  intro f' hf
  simp only [Option.some.injEq] at hf
  subst hf
  simp_all [WfF]

@[step]
theorem date_utc_total (s : Slice Std.U8) :
    cedar_common_kernel.ext.datetime.date_utc s ⦃ r => ∀ f, r = some f → WfF f ⦄ := by
  unfold cedar_common_kernel.ext.datetime.date_utc
  step*
  have h1 := o_post d ‹_›
  have h2 := o1_post t ‹_›
  intro f' hf
  simp only [Option.some.injEq] at hf
  subst hf
  simp_all [WfF]

@[step]
theorem date_utc_millis_total (s : Slice Std.U8) :
    cedar_common_kernel.ext.datetime.date_utc_millis s ⦃ r => ∀ f, r = some f → WfF f ⦄ := by
  unfold cedar_common_kernel.ext.datetime.date_utc_millis
  step*
  have h1 := o_post d ‹_›
  have h2 := o1_post t ‹_›
  have h3 := o2_post ms ‹_›
  intro f' hf
  simp only [Option.some.injEq] at hf
  subst hf
  simp_all [WfF]

@[step]
theorem date_offset_total (s : Slice Std.U8) :
    cedar_common_kernel.ext.datetime.date_offset s ⦃ r => ∀ f, r = some f → WfF f ⦄ := by
  unfold cedar_common_kernel.ext.datetime.date_offset
  step*
  obtain ⟨i, i1⟩ := o3
  have h1 := o_post d ‹_›
  have h2 := o1_post t ‹_›
  have h3 := o2_post (i, i1) ‹_›
  step*
  intro f' hf
  simp only [Option.some.injEq] at hf
  subst hf
  simp_all [WfF]

@[step]
theorem date_offset_millis_total (s : Slice Std.U8) :
    cedar_common_kernel.ext.datetime.date_offset_millis s ⦃ r => ∀ f, r = some f → WfF f ⦄ := by
  unfold cedar_common_kernel.ext.datetime.date_offset_millis
  step*
  obtain ⟨i, i1⟩ := o4
  have h1 := o_post d ‹_›
  have h2 := o1_post t ‹_›
  have h3 := o2_post ms ‹_›
  have h4 := o3_post (i, i1) ‹_›
  step*
  intro f' hf
  simp only [Option.some.injEq] at hf
  subst hf
  simp_all [WfF]

@[step]
theorem is_leap_total (y : Std.U32) :
    cedar_common_kernel.ext.datetime.is_leap y ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.datetime.is_leap
  step*

@[step]
theorem month_days_total (leap : Bool) (m : Std.U32) :
    cedar_common_kernel.ext.datetime.month_days leap m ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.datetime.month_days
  step*

@[step]
theorem to_epoch_day_total (year month day : Std.U32) (hy : year.val ≤ 9999)
    (hm1 : 1 ≤ month.val) (hm2 : month.val ≤ 12) (hd1 : 1 ≤ day.val) (hd2 : day.val ≤ 31) :
    cedar_common_kernel.ext.datetime.to_epoch_day year month day ⦃ r =>
      -4000000 ≤ r.val ∧ r.val ≤ 4000000 ⦄ := by
  unfold cedar_common_kernel.ext.datetime.to_epoch_day
  by_cases hm : month > 2#u32
  · simp only [hm, ↓reduceIte]
    step*
    rw [gt_iff_lt, UScalar.lt_equiv] at hm
    simp at hm
    omega
  · simp only [hm, ↓reduceIte]
    step*
    rw [gt_iff_lt, UScalar.lt_equiv, not_lt] at hm
    simp at hm
    omega

theorem MAX_OFFSET_val : cedar_common_kernel.ext.datetime.MAX_OFFSET_SECONDS.val = 86400 := by
  unfold cedar_common_kernel.ext.datetime.MAX_OFFSET_SECONDS; rfl

@[step]
theorem build_total (f : cedar_common_kernel.ext.datetime.Fields) (hf : WfF f) :
    cedar_common_kernel.ext.datetime.build f ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.datetime.build
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hf
  step*

@[step]
theorem formats_total (s : Slice Std.U8) :
    cedar_common_kernel.ext.datetime.formats s ⦃ r => ∀ f, r = some f → WfF f ⦄ := by
  unfold cedar_common_kernel.ext.datetime.formats
  step*

theorem datetime_parse_total (b : Slice Std.U8) (o q : Usize) (h1 : o.val ≤ q.val)
    (h2 : q.val ≤ b.val.length) :
    cedar_common_kernel.ext.datetime.parse b o q ⦃ _ => True ⦄ := by
  unfold cedar_common_kernel.ext.datetime.parse
  step*

end CommonProofs
