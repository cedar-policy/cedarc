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

import CommonProofs.Total
import CommonProofs.Decimal
import CommonProofs.IpTotal
import CommonProofs.IpAddr
import CommonProofs.DurTotal
import CommonProofs.DatetimeTotal
import CommonProofs.DatetimeFmt

/-!
# The kernel parsers return a value on every string Cedar's parser accepts

If `Decimal.parse`, `IPAddr.ip`, `Datetime.parse` or `Duration.parse` returns a value on `str`, the kernel's
parser on `b[o..q]` with the bytes of `str` returns `ok (some w)` and `w` is that value. The proof
combines the totality theorems (`Total.lean`, `IpTotal.lean`, `DurTotal.lean`, `DatetimeTotal.lean`)
with the `*_rel` theorems. The hypotheses `o ≤ q` and `q ≤ b.len` are the range the kernel's
entry points require.
-/
open Aeneas Aeneas.Std Result
open Cedar.Spec.Ext

namespace CommonProofs

theorem ok_of_total {α : Type} {m : Result α} (h : m ⦃ _ => True ⦄) : ∃ x, m = ok x := by
  cases m with
  | ret x => exact ⟨x, rfl⟩
  | vis e k => exact absurd h (by rw [WP.spec_vis]; exact id)
  | div => exact absurd h (by rw [WP.spec_div]; exact id)

theorem decimal_parse_complete {b : Slice Std.U8} {o q : Usize} {str : String}
    (hv : (b.val.slice o.val q.val).map toU8 = str.toUTF8.data.toList)
    (ho : o.val ≤ q.val) (hq : q.val ≤ b.val.length) {d : Cedar.Spec.Ext.Decimal}
    (hd : Decimal.parse str = some d) :
    ∃ w, cedar_common_kernel.ext.decimal.parse b o q = ok (some w) ∧ w.val = d.toInt := by
  obtain ⟨w, hw⟩ := ok_of_total (decimal_parse_total b o q ho hq)
  have := decimal_parse_rel hv hw
  rw [hd] at this
  cases w with
  | none => simp at this
  | some w => exact ⟨w, hw, by simpa using this⟩

theorem ip_complete {b : Slice Std.U8} {o q : Usize} {str : String}
    (hv : (b.val.slice o.val q.val).map toU8 = str.toUTF8.data.toList)
    (ho : o.val ≤ q.val) (hq : q.val ≤ b.val.length) {n : Cedar.Spec.Ext.IPAddr.IPNet}
    (hn : IPAddr.ip str = some n) :
    ∃ w, cedar_common_kernel.ext.ipaddr.ip b o q = ok (some w) ∧ absIp w = absIP n := by
  obtain ⟨w, hw⟩ := ok_of_total (ip_total b o q ho hq)
  have := ip_rel hv hw
  rw [hn] at this
  cases w with
  | none => simp at this
  | some w => exact ⟨w, hw, by simpa using this⟩

theorem duration_parse_complete {b : Slice Std.U8} {o q : Usize} {str : String}
    (hv : (b.val.slice o.val q.val).map toU8 = str.toUTF8.data.toList)
    (ho : o.val ≤ q.val) (hq : q.val ≤ b.val.length) {d : Cedar.Spec.Ext.Datetime.Duration}
    (hd : Cedar.Spec.Ext.Datetime.Duration.parse str = some d) :
    ∃ w, cedar_common_kernel.ext.datetime.duration_parse b o q = ok (some w) ∧
      w.val = d.val.toInt := by
  obtain ⟨w, hw⟩ := ok_of_total (duration_parse_total b o q ho hq)
  have := duration_parse_rel hv hw
  rw [hd] at this
  cases w with
  | none => simp at this
  | some w => exact ⟨w, hw, by simpa using this⟩

theorem datetime_parse_complete {b : Slice Std.U8} {o q : Usize} {str : String}
    (hv : (b.val.slice o.val q.val).map toU8 = str.toUTF8.data.toList)
    (ho : o.val ≤ q.val) (hq : q.val ≤ b.val.length) {d : Cedar.Spec.Ext.Datetime}
    (hd : Cedar.Spec.Ext.Datetime.parse str = some d) :
    ∃ w, cedar_common_kernel.ext.datetime.parse b o q = ok (some w) ∧ w.val = d.val.toInt := by
  obtain ⟨w, hw⟩ := ok_of_total (datetime_parse_total b o q ho hq)
  have := datetime_parse_rel hv hw
  rw [hd] at this
  cases w with
  | none => simp at this
  | some w => exact ⟨w, hw, by simpa using this⟩

end CommonProofs
