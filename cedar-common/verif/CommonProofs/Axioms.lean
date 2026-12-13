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
