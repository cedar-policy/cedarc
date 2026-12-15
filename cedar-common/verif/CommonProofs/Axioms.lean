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

/-
  CommonProofs.Axioms — the axioms of the parser theorems of `cedar-common-kernel`, checked when
  the library is built: `#guard_msgs` fails the build if one of them depends on an axiom other
  than `propext`, `Classical.choice` and `Quot.sound` (`sorryAx` from a `sorry`,
  `Lean.ofReduceBool` from `native_decide`).
-/
import CommonProofs.IpAddr
import CommonProofs.DatetimeFmt
import CommonProofs.Complete

/-- info: 'CommonProofs.find_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.find_split

/-- info: 'CommonProofs.find_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.find_pieces

/-- info: 'CommonProofs.to_nat_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.to_nat_rel

/-- info: 'CommonProofs.to_int_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.to_int_rel

/-- info: 'CommonProofs.toNat?'_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.toNat?'_eq

/-- info: 'CommonProofs.toInt?'_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.toInt?'_eq

/-- info: 'CommonProofs.decimal_parse_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.decimal_parse_eq

/-- info: 'CommonProofs.decimal_parse_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.decimal_parse_rel

/-- info: 'CommonProofs.splitOn_dcolon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.splitOn_dcolon

/-- info: 'CommonProofs.dcP_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.dcP_found

/-- info: 'CommonProofs.find_dcolon_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.find_dcolon_pieces

/-- info: 'CommonProofs.ip_eq_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.ip_eq_L

/-- info: 'CommonProofs.parse_ipv4_net_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.parse_ipv4_net_rel

/-- info: 'CommonProofs.parse_ipv6_net_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.parse_ipv6_net_rel

/-- info: 'CommonProofs.ip_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.ip_rel

/-- info: 'CommonProofs.enc_suffix_ascii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.enc_suffix_ascii

/-- info: 'CommonProofs.duration_parse_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.duration_parse_eq

/-- info: 'CommonProofs.parse_unit_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.parse_unit_rel

/-- info: 'CommonProofs.parse_duration_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.parse_duration_rel

/-- info: 'CommonProofs.duration_parse_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.duration_parse_rel

/-- info: 'CommonProofs.DtC.parse_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.DtC.parse_eq

/-- info: 'CommonProofs.checkOffsetLen_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.checkOffsetLen_eq

/-- info: 'CommonProofs.formats_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.formats_ok

/-- info: 'CommonProofs.to_epoch_day_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.to_epoch_day_ok

/-- info: 'CommonProofs.build_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.build_ok

/-- info: 'CommonProofs.buildL_Fc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.buildL_Fc

/-- info: 'CommonProofs.formatsL_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.formatsL_complete

/-- info: 'CommonProofs.formatsL_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.formatsL_sound

/-- info: 'CommonProofs.formatsN_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.formatsN_sound

/-- info: 'CommonProofs.formatsN_of_formatsL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.formatsN_of_formatsL

/-- info: 'CommonProofs.datetime_parse_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.datetime_parse_rel

/-- info: 'CommonProofs.ip_fields_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.ip_fields_rel

/-- info: 'CommonProofs.find_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.find_loop_total

/-- info: 'CommonProofs.find_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.find_total

/-- info: 'CommonProofs.find_dcolon_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.find_dcolon_loop_total

/-- info: 'CommonProofs.find_dcolon_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.find_dcolon_total

/-- info: 'CommonProofs.starts_with_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.starts_with_total

/-- info: 'CommonProofs.nat_step_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.nat_step_total

/-- info: 'CommonProofs.to_nat_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.to_nat_loop_total

/-- info: 'CommonProofs.to_nat_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.to_nat_total

/-- info: 'CommonProofs.to_int_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.to_int_total

/-- info: 'CommonProofs.frac_part_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.frac_part_total

/-- info: 'CommonProofs.is_minus_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.is_minus_total

/-- info: 'CommonProofs.decimal_of_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.decimal_of_total

/-- info: 'CommonProofs.decimal_parse_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.decimal_parse_total

/-- info: 'CommonProofs.prefix_of_nat_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.prefix_of_nat_total

/-- info: 'CommonProofs.is_zero_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.is_zero_total

/-- info: 'CommonProofs.parse_prefix_nat_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.parse_prefix_nat_total

/-- info: 'CommonProofs.parse_num_v4_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.parse_num_v4_total

/-- info: 'CommonProofs.ipv4_mk_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.ipv4_mk_total

/-- info: 'CommonProofs.parse_segs_v4_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.parse_segs_v4_total

/-- info: 'CommonProofs.net_prefix_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.net_prefix_total

/-- info: 'CommonProofs.parse_ipv4_net_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.parse_ipv4_net_total

/-- info: 'CommonProofs.hexv_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.hexv_le

/-- info: 'CommonProofs.hex_val_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.hex_val_total

/-- info: 'CommonProofs.seg_digits_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.seg_digits_total

/-- info: 'CommonProofs.lim_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.lim_succ

/-- info: 'CommonProofs.lim_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.lim_le

/-- info: 'CommonProofs.parse_num_segs_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.parse_num_segs_loop_total

/-- info: 'CommonProofs.AccB_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.AccB_zero

/-- info: 'CommonProofs.parse_num_segs_v6_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.parse_num_segs_v6_total

/-- info: 'CommonProofs.pad_segs_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.pad_segs_loop_total

/-- info: 'CommonProofs.pad_segs_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.pad_segs_total

/-- info: 'CommonProofs.parse_segs_v6_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.parse_segs_v6_total

/-- info: 'CommonProofs.parse_ipv6_net_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.parse_ipv6_net_total

/-- info: 'CommonProofs.ip_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.ip_total

/-- info: 'CommonProofs.ulen_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.ulen_le

/-- info: 'CommonProofs.is_digit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.is_digit_total

/-- info: 'CommonProofs.unit_len_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.unit_len_total

/-- info: 'CommonProofs.ends_with_unit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.ends_with_unit_total

/-- info: 'CommonProofs.mul_unit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.mul_unit_total

/-- info: 'CommonProofs.dur_step_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.dur_step_total

/-- info: 'CommonProofs.dur_nat_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.dur_nat_loop_total

/-- info: 'CommonProofs.trailing_digits_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.trailing_digits_loop_total

/-- info: 'CommonProofs.trailing_digits_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.trailing_digits_total

/-- info: 'CommonProofs.dur_nat_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.dur_nat_total

/-- info: 'CommonProofs.hcast_i128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.hcast_i128

/-- info: 'CommonProofs.duration_units_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.duration_units_total

/-- info: 'CommonProofs.parse_unit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.parse_unit_total

/-- info: 'CommonProofs.duration_of_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.duration_of_total

/-- info: 'CommonProofs.parse_duration_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.parse_duration_total

/-- info: 'CommonProofs.duration_parse_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.duration_parse_total

/-- info: 'CommonProofs.digit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.digit_total

/-- info: 'CommonProofs.num2_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.num2_total

/-- info: 'CommonProofs.num3_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.num3_total

/-- info: 'CommonProofs.num4_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.num4_total

/-- info: 'CommonProofs.lit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.lit_total

/-- info: 'CommonProofs.bounded2_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.bounded2_total

/-- info: 'CommonProofs.date_part_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.date_part_total

/-- info: 'CommonProofs.time_part_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.time_part_total

/-- info: 'CommonProofs.millis_part_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.millis_part_total

/-- info: 'CommonProofs.one_or_two_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.one_or_two_total

/-- info: 'CommonProofs.hcast_i64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.hcast_i64

/-- info: 'CommonProofs.lift_hcast_i64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.lift_hcast_i64

/-- info: 'CommonProofs.offset_part_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.offset_part_total

/-- info: 'CommonProofs.fields_of_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.fields_of_total

/-- info: 'CommonProofs.date_only_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.date_only_total

/-- info: 'CommonProofs.date_utc_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.date_utc_total

/-- info: 'CommonProofs.date_utc_millis_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.date_utc_millis_total

/-- info: 'CommonProofs.date_offset_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.date_offset_total

/-- info: 'CommonProofs.date_offset_millis_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.date_offset_millis_total

/-- info: 'CommonProofs.is_leap_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.is_leap_total

/-- info: 'CommonProofs.month_days_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.month_days_total

/-- info: 'CommonProofs.to_epoch_day_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.to_epoch_day_total

/-- info: 'CommonProofs.MAX_OFFSET_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.MAX_OFFSET_val

/-- info: 'CommonProofs.build_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.build_total

/-- info: 'CommonProofs.formats_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.formats_total

/-- info: 'CommonProofs.datetime_parse_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.datetime_parse_total

/-- info: 'CommonProofs.ok_of_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.ok_of_total

/-- info: 'CommonProofs.decimal_parse_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.decimal_parse_complete

/-- info: 'CommonProofs.ip_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.ip_complete

/-- info: 'CommonProofs.duration_parse_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.duration_parse_complete

/-- info: 'CommonProofs.datetime_parse_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.datetime_parse_complete

/-- info: 'CommonProofs.prefix_to_u8_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.prefix_to_u8_total

/-- info: 'CommonProofs.ip_fields_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CommonProofs.ip_fields_total
