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

module

public import CedarxSpec.Exec.VM
public import Cedar.Spec.Ext.Datetime
import all CedarxSpec.Exec.VM
import all Cedar.Spec.Ext.Datetime
import all Cedar.Data.Int64

/-!
# Datetime/duration extension opcodes match the Cedar spec

The packed VM erases `Duration` and `Datetime` values to their `Int64`
millisecond payload. These theorems show that each extension opcode in
`Exec/VM.lean` computes exactly the corresponding Cedar spec function
(`Cedar/Spec/Ext/Datetime.lean`) on that erased value:

* `toMilliseconds` compiles to no instruction: `toMilliseconds_eq`.
* `dusecs`, `dumins`, `duhour`, `dudays` divide by a single constant
  (`1000`, `60000`, `3600000`, `86400000`), while the spec nests the
  divisions `/ 1000 / 60 / 60 / 24`: `toSeconds_eq` … `toDays_eq`. The
  collapse holds because Int64 `/` by a positive divisor never overflows and
  truncating division satisfies `(a / b) / c = a / (b * c)` for `b, c > 0`.
* `dttime` is `timeOfDay`, equal to the spec's `toTime`: `timeOfDay_eq`.
* `dtdate` is `dateFloor?`, equal to the spec's `toDate` (including `none` on
  `Int64` overflow): `dateFloor?_eq`.
-/

namespace Cedarx.Packed
open Cedar.Spec.Ext.Datetime

private theorem tdiv_bounds (a b : Int) (hb : 0 ≤ b) :
    (0 ≤ a → 0 ≤ a.tdiv b ∧ a.tdiv b ≤ a) ∧ (a < 0 → a ≤ a.tdiv b ∧ a.tdiv b ≤ 0) := by
  refine ⟨fun ha => ⟨Int.tdiv_nonneg ha hb, Int.tdiv_le_self b ha⟩, fun ha => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, a = -n := ⟨-a, by omega⟩
  rw [Int.neg_tdiv]
  have := Int.tdiv_nonneg (a := n) (b := b) (by omega) hb
  have := Int.tdiv_le_self (a := n) b (by omega)
  omega

/-- Int64 `/` by a positive divisor never overflows, so it is `Int.tdiv`. -/
private theorem toInt_div_pos (a b : Int64) (hb : 0 < b.toInt) :
    (a / b).toInt = a.toInt.tdiv b.toInt := by
  rw [Int64.toInt_div]
  have := tdiv_bounds a.toInt b.toInt (by omega)
  have := Int64.le_toInt a
  have := Int64.toInt_lt a
  apply Int.bmod_eq_of_le <;> by_cases a.toInt < 0 <;> omega

private theorem tdiv_tdiv (a : Int) {b c : Int} (hb : 0 ≤ b) :
    (a.tdiv b).tdiv c = a.tdiv (b * c) := by
  have pos : ∀ n : Int, 0 ≤ n → (n.tdiv b).tdiv c = n.tdiv (b * c) := by
    intro n hn
    rw [Int.tdiv_eq_ediv_of_nonneg hn, Int.tdiv_eq_ediv_of_nonneg (Int.ediv_nonneg hn hb),
      Int.tdiv_eq_ediv_of_nonneg hn, Int.ediv_ediv_of_nonneg hb]
  by_cases ha : 0 ≤ a
  · exact pos a ha
  · obtain ⟨n, rfl⟩ : ∃ n, a = -n := ⟨-a, by omega⟩
    rw [Int.neg_tdiv, Int.neg_tdiv, Int.neg_tdiv, pos n (by omega)]

private theorem div_div (a b c : Int64) (hb : 0 < b.toInt) (hc : 0 < c.toInt)
    (hbc : (b * c).toInt = b.toInt * c.toInt) : a / b / c = a / (b * c) := by
  apply Int64.toInt_inj.mp
  rw [toInt_div_pos _ _ hc, toInt_div_pos _ _ hb, toInt_div_pos _ _ (by rw [hbc]; exact Int.mul_pos hb hc),
    hbc, tdiv_tdiv _ (by omega)]

public theorem toMilliseconds_eq (v : Int64) : Duration.toMilliseconds ⟨v⟩ = v := by
  rfl

public theorem toSeconds_eq (v : Int64) : Duration.toSeconds ⟨v⟩ = v / 1000 := by
  rfl

public theorem toMinutes_eq (v : Int64) : Duration.toMinutes ⟨v⟩ = v / 60000 := by
  show v / 1000 / 60 = v / 60000
  rw [div_div v 1000 60 (by decide) (by decide) (by decide)]
  rfl

public theorem toHours_eq (v : Int64) : Duration.toHours ⟨v⟩ = v / 3600000 := by
  show v / 1000 / 60 / 60 = v / 3600000
  rw [div_div v 1000 60 (by decide) (by decide) (by decide),
    div_div v (1000 * 60) 60 (by decide) (by decide) (by decide)]
  rfl

public theorem toDays_eq (v : Int64) : Duration.toDays ⟨v⟩ = v / 86400000 := by
  show v / 1000 / 60 / 60 / 24 = v / 86400000
  rw [div_div v 1000 60 (by decide) (by decide) (by decide),
    div_div v (1000 * 60) 60 (by decide) (by decide) (by decide),
    div_div v (1000 * 60 * 60) 24 (by decide) (by decide) (by decide)]
  rfl

private theorem msPerDay_toInt : msPerDay.toInt = 86400000 := by decide

private theorem ofIntChecked_day (h) : Int64.ofIntChecked MILLISECONDS_PER_DAY h = msPerDay :=
  rfl

private theorem mod_eq (a b : Int64) : a.mod b = a % b := rfl
private theorem div_eq (a b : Int64) : a.div b = a / b := rfl

/-- Sign and magnitude of the truncating remainder by `msPerDay`, and the
    `Int` decomposition `m = D * q + r`. -/
private theorem tmod_day (m : Int) :
    m.tmod 86400000 = m - 86400000 * m.tdiv 86400000 ∧
    (0 ≤ m → 0 ≤ m.tmod 86400000 ∧ m.tmod 86400000 < 86400000) ∧
    (m < 0 → -86400000 < m.tmod 86400000 ∧ m.tmod 86400000 ≤ 0) := by
  refine ⟨Int.tmod_def _ _, fun hm => ?_, fun hm => ?_⟩
  · rw [Int.tmod_eq_emod_of_nonneg hm]; omega
  · obtain ⟨n, rfl⟩ : ∃ n, m = -n := ⟨-m, by omega⟩
    rw [Int.neg_tmod, Int.tmod_eq_emod_of_nonneg (by omega)]; omega

private theorem lt_zero_iff (a : Int64) : a < 0 ↔ a.toInt < 0 := by
  rw [Int64.lt_iff_toInt_lt]; rfl

private theorem ge_zero_iff (a : Int64) : a ≥ 0 ↔ 0 ≤ a.toInt := by
  show (0 : Int64) ≤ a ↔ _
  rw [Int64.le_iff_toInt_le]; rfl

private theorem beq_zero_iff (a : Int64) : (a == 0) = true ↔ a.toInt = 0 := by
  rw [beq_iff_eq, ← Int64.toInt_inj]; rfl

public theorem timeOfDay_eq (v : Int64) : timeOfDay v = (toTime ⟨v⟩).val := by
  simp only [timeOfDay, toTime, ofIntChecked_day, mod_eq, lt_zero_iff, ge_zero_iff, beq_zero_iff]
  have hr := Int64.toInt_mod v msPerDay
  rw [msPerDay_toInt] at hr
  have := tmod_day v.toInt
  generalize v % msPerDay = r at *
  by_cases h1 : 0 ≤ v.toInt <;> by_cases h2 : r.toInt < 0 <;> simp only [h1, h2, ite_true, ite_false]
  · omega
  · have h3 : r.toInt ≠ 0 := by omega
    simp only [h3, ite_false]
  · have h3 : r.toInt = 0 := by omega
    simp only [h3, ite_true]

private theorem datetime?_map (i : Int) : (datetime? i).map Cedar.Spec.Ext.Datetime.val = Int64.ofInt? i := by
  simp only [datetime?]
  cases Int64.ofInt? i <;> rfl

public theorem dateFloor?_eq (v : Int64) : dateFloor? v = (toDate ⟨v⟩).map Cedar.Spec.Ext.Datetime.val := by
  simp only [dateFloor?, toDate, ofIntChecked_day, mod_eq, div_eq, lt_zero_iff, ge_zero_iff,
    beq_zero_iff, msPerDay_toInt]
  have hr := Int64.toInt_mod v msPerDay
  have hq := toInt_div_pos v msPerDay (by rw [msPerDay_toInt]; decide)
  rw [msPerDay_toInt] at hr hq
  simp only [hq]
  have := tmod_day v.toInt
  have := Int64.le_toInt v
  have := Int64.toInt_lt v
  have ht := Int64.toInt_sub v (v % msPerDay)
  generalize v % msPerDay = r at *
  generalize v.toInt.tdiv 86400000 = q at *
  rw [Int.bmod_eq_of_le (by omega) (by omega)] at ht
  generalize v - r = t at *
  by_cases h1 : 0 ≤ v.toInt <;> by_cases h2 : r.toInt < 0 <;> simp only [h1, h2, ite_true, ite_false]
  · omega
  · rw [datetime?_map, show 86400000 * q = t.toInt by omega, Int64.ofInt?_toInt]
  · by_cases h3 : r.toInt = 0
    · omega
    · simp only [h3, ite_false, datetime?_map, Int64.sub?, msPerDay_toInt]
      congr 1; omega
  · by_cases h3 : r.toInt = 0
    · simp only [h3, ite_true, Option.map_some]
      congr 1; apply Int64.toInt_inj.mp; omega
    · omega

end Cedarx.Packed
