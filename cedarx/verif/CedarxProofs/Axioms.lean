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
  CedarxProofs.Axioms — the axioms of the end-to-end theorems of `CorrectOnBytes`,
  `CorrectOnBytesChecked`, `ProtoLoad` (with the `_t` variants), `CorrectOnBytesMany`, `SliceEnd`
  and `SliceDecision`, and of the kernel lemmas they compose, checked when the library is built:
  `#guard_msgs` fails the build if one of them depends on an axiom other than `propext`,
  `Classical.choice` and `Quot.sound` (`sorryAx` from a `sorry`, `Lean.ofReduceBool` from
  `native_decide`, or a new `axiom`).
-/
import CedarxProofs.CorrectOnBytes
import CedarxProofs.WithActions
import CedarxProofs.StoreCheck
import CedarxProofs.JmpAct
import CedarxProofs.Artifact
import CedarxProofs.LinksComplete
import CedarxProofs.IndexBuild
import CedarxProofs.IndexItems
import CedarxProofs.IndexFirst
import CedarxProofs.IndexSort
import CedarxProofs.IndexDedup
import CedarxProofs.IndexClosure
import CedarxProofs.IndexFlat
import CedarxProofs.IndexCheck
import CedarxProofs.IndexKeyIndex
import CedarxProofs.IndexChecks
import CedarxProofs.IndexBuildComplete
import CedarxProofs.Authz
import CedarxProofs.ProgRun
import CedarxProofs.PackExists
import CedarxProofs.ProtoWire
import CedarxProofs.ProtoName
import CedarxProofs.ProtoValue
import CedarxProofs.ProtoLoad
import CedarxProofs.ProtoRequest
import CedarxProto.Agree
import CedarxProofs.CorrectOnBytesChecked
import CedarxProofs.SchemaComplete
import CedarxProofs.PackComplete
import CedarxProofs.Index
import CedarxProofs.IndexClosureFit
import CedarxProofs.IndexAncSum
import CedarxProofs.LinksDecode
import CedarxProofs.LinksRun
-- BEGIN decode imports
import CedarxProofs.HeightsComplete
import CedarxProofs.HeightsBlk
import CedarxProofs.HeightsCompile
import CedarxProofs.HeightsAsm
import CedarxProofs.HeightsGen
import CedarxProofs.HeightsReloc
import CedarxProofs.HeightsVerify
import CedarxProofs.HeightsFinal
import CedarxProofs.HeightsArity
import CedarxProofs.HeightsArityCode
import CedarxProofs.HeightsDischarge
import CedarxProofs.DecodeComplete
import CedarxProofs.DecodeProgComplete
import CedarxProofs.ArtifactComplete
-- END decode imports
import CedarxProofs.Many
import CedarxProofs.CorrectOnBytesMany
import CedarxProofs.OverlayAgree
import CedarxProofs.SliceEnd
import CedarxProofs.SliceDecision
import CedarxProofs.ProtoStrict
import CedarxProofs.ProtoStrictWire
import CedarxProofs.ProtoStrictName
import CedarxProofs.ProtoStrictUid
import CedarxProofs.ProtoStrictExt
import CedarxProofs.ProtoStrictExtApp
import CedarxProofs.ProtoStrictVal
import CedarxProofs.ProtoStrictAgree
import CedarxProofs.ProtoStrictRec
import CedarxProofs.ProtoStrictValue
import CedarxProofs.ProtoPackSize
import CedarxProofs.ProtoStrictEnt
import CedarxProofs.ProtoStrictReq
import CedarxProofs.ProtoLoadValid

/-- info: 'CedarxProofs.CorrectOnBytes.end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytes.end_to_end

/-- info: 'CedarxProofs.CorrectOnBytes.end_to_end_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytes.end_to_end_decision

/-- info: 'CedarxProofs.JmpAct.stepSim_jmpAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpAct.stepSim_jmpAct

/-- info: 'CedarxProofs.JmpAct.stepSim_jmpUid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpAct.stepSim_jmpUid

/-- info: 'CedarxProofs.Artifact.decode_policy_set_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Artifact.decode_policy_set_correct

/-- info: 'CedarxProofs.IndexBuild.storeR_of_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.storeR_of_build

/-- info: 'CedarxProofs.Authz.is_authorized_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Authz.is_authorized_correct

/-- info: 'CedarxProofs.Authz.is_authorized_correct_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Authz.is_authorized_correct_f

/-- info: 'CedarxProofs.Authz.decide_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Authz.decide_correct

/-- info: 'CedarxProofs.ProgRun.exec_prog_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProgRun.exec_prog_correct

/-- info: 'CedarxProofs.ProgRun.exec_prog_f_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProgRun.exec_prog_f_correct

/-- info: 'CedarxProofs.exec_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.exec_correct

/-- info: 'CedarxProofs.ProtoWire.varint_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoWire.varint_spec

/-- info: 'CedarxProofs.ProtoWire.tag_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoWire.tag_spec

/-- info: 'CedarxProofs.ProtoWire.len_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoWire.len_spec

/-- info: 'CedarxProofs.ProtoWire.sub_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoWire.sub_spec

/-- info: 'CedarxProofs.ProtoWire.skip_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoWire.skip_spec

/-- info: 'CedarxProofs.ProtoUtf8.string_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoUtf8.string_ok

/-- info: 'CedarxProofs.ProtoName.name_into_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoName.name_into_ok

/-- info: 'CedarxProofs.ProtoName.uid_key_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoName.uid_key_ok

/-- info: 'CedarxProofs.ProtoValue.literal_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoValue.literal_loop_ok

/-- info: 'CedarxProofs.ProtoExpr.ext_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoExpr.ext_agree

/-- info: 'CedarxProofs.ProtoExpr.ext_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoExpr.ext_complete

/-- info: 'CedarxProofs.ProtoExpr.ext_app_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoExpr.ext_app_ok

/-- info: 'CedarxProofs.ProtoValues.value_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoValues.value_ok

/-- info: 'CedarxProofs.ProtoValues.map_entry_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoValues.map_entry_ok

/-- info: 'CedarxProofs.ProtoEntity.load_entities_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoEntity.load_entities_ok

/-- info: 'CedarxProofs.ProtoLoad.load_entities_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.load_entities_correct

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_decision

/-- info: 'CedarxProofs.CorrectOnBytesChecked.end_to_end_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesChecked.end_to_end_checked

/-- info: 'CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_decision

/-- info: 'CedarxProofs.CorrectOnBytesChecked.decode_schema_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesChecked.decode_schema_correct

/-- info: 'CedarxProofs.CorrectOnBytesChecked.decode_schema_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesChecked.decode_schema_complete

/-- info: 'CedarxProofs.CorrectOnBytesChecked.checked_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesChecked.checked_store

/-- info: 'CedarxProofs.SchemaCheck.EidsR.spans' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.SchemaCheck.EidsR.spans

/-- info: 'CedarxProofs.SchemaCheck.eid_in_sorted_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaCheck.eid_in_sorted_loop_ok

/-- info: 'CedarxProofs.SchemaCheck.slice_cmp_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaCheck.slice_cmp_loop_spec

/-- info: 'CedarxProofs.SchemaCheck.slice_cmp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaCheck.slice_cmp_spec

/-- info: 'CedarxProofs.SchemaCheck.eid_cmp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaCheck.eid_cmp_spec

/-- info: 'CedarxProofs.SchemaCheck.eid_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaCheck.eid_bytes

/-- info: 'CedarxProofs.SchemaComplete.eid_in_sorted_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaComplete.eid_in_sorted_loop_total

/-- info: 'CedarxProofs.SchemaComplete.eid_in_sorted_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaComplete.eid_in_sorted_loop_true

/-- info: 'CedarxProofs.SchemaDecode.pairwise_iff_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaDecode.pairwise_iff_succ

/-- info: 'CedarxProofs.SchemaDecode.eids_sorted_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaDecode.eids_sorted_loop_spec

/-- info: 'CedarxProofs.SchemaDecode.decode_schema_enc_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaDecode.decode_schema_enc_complete

/-- info: 'CedarxProofs.SchemaDecode.ok_both' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.SchemaDecode.ok_both

/-- info: 'CedarxProofs.SchemaDecode.err_both' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.SchemaDecode.err_both

/-- info: 'CedarxProofs.SchemaDecode.rd_eids_enc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaDecode.rd_eids_enc

/-- info: 'CedarxProofs.SchemaDecode.rd_node_enc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaDecode.rd_node_enc

/-- info: 'CedarxProofs.SchemaDecode.rd_nodes_loop_enc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaDecode.rd_nodes_loop_enc

/-- info: 'CedarxProofs.SchemaDecode.rd_entry_enc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaDecode.rd_entry_enc

/-- info: 'CedarxProofs.SchemaDecode.rd_entries_loop_enc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaDecode.rd_entries_loop_enc

/-- info: 'CedarxProofs.SchemaDecode.decode_tables_enc_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaDecode.decode_tables_enc_both

/-- info: 'CedarxProofs.SchemaDecode.decode_tables_enc_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaDecode.decode_tables_enc_complete

/-- info: 'CedarxProofs.SchemaCheck.check_request_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaCheck.check_request_sound

/-- info: 'CedarxProofs.SchemaCheck.check_entities_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaCheck.check_entities_sound

/-- info: 'CedarxProofs.SchemaCheck.check_value_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaCheck.check_value_sound

/-- info: 'CedarxProofs.SchemaComplete.check_value_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaComplete.check_value_complete

/-- info: 'CedarxProofs.SchemaComplete.check_request_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaComplete.check_request_complete

/-- info: 'CedarxProofs.SchemaComplete.check_entity_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaComplete.check_entity_complete

/-- info: 'CedarxProofs.SchemaComplete.check_entities_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaComplete.check_entities_complete

/-- info: 'CedarxProofs.SchemaComplete.build_index_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaComplete.build_index_keys

/-- info: 'CedarxProofs.SchemaComplete.check_request_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaComplete.check_request_iff

/-- info: 'CedarxProofs.SchemaComplete.check_request_iff_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaComplete.check_request_iff_validate

/-- info: 'CedarxProofs.SchemaComplete.check_entities_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaComplete.check_entities_iff

/-- info: 'CedarxProofs.SchemaComplete.check_entities_iff_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaComplete.check_entities_iff_env

/-- info: 'CedarxProofs.SchemaCheck.find_action_sorted_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaCheck.find_action_sorted_loop_ok

/-- info: 'CedarxProofs.SchemaCheck.find_action_sorted_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaCheck.find_action_sorted_ok

/-- info: 'CedarxProofs.SchemaCheck.acts_distinct_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaCheck.acts_distinct_env

/-- info: 'CedarxProofs.SchemaCheck.env_of_checkRequest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaCheck.env_of_checkRequest

/-- info: 'CedarxProofs.SchemaComplete.find_action_sorted_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaComplete.find_action_sorted_loop_true

/-- info: 'CedarxProofs.SchemaComplete.find_action_sorted_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaComplete.find_action_sorted_true

/-- info: 'CedarxProofs.Index.entity_hint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Index.entity_hint_eq

/-- info: 'CedarxProofs.CorrectOnBytes.end_to_end_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytes.end_to_end_t

/-- info: 'CedarxProofs.CorrectOnBytes.end_to_end_decision_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytes.end_to_end_decision_t

/-- info: 'CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_t

/-- info: 'CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_decision_t' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_decision_t

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_t

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_decision_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_decision_t

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_checked

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_checked_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_checked_decision

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_checked_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_checked_t

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_checked_decision_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_checked_decision_t

/-- info: 'CedarxProofs.LinksDecode.decode_policy_set_correct_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.LinksDecode.decode_policy_set_correct_t

/-- info: 'CedarxProofs.Links.link_holds_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Links.link_holds_spec

/-- info: 'CedarxProofs.Links.link_statuses_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Links.link_statuses_spec

/-- info: 'CedarxProofs.LinksIndex.uid_eq_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.LinksIndex.uid_eq_hash

/-- info: 'CedarxProofs.LinksIndex.link_index_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.LinksIndex.link_index_spec

/-- info: 'CedarxProofs.LinksIndex.holds_in_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.LinksIndex.holds_in_index

/-- info: 'CedarxProofs.Links.sat_in_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Links.sat_in_spec

/-- info: 'CedarxProofs.Links.any_link_sat_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Links.any_link_sat_spec

/-- info: 'CedarxProofs.Links.is_authorized_run_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Links.is_authorized_run_t

/-- info: 'CedarxProofs.Links.decide_correct_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Links.decide_correct_t

/-- info: 'CedarxProofs.Many.is_authorized_many_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Many.is_authorized_many_run

/-- info: 'CedarxProofs.CorrectOnBytesMany.partRun_of_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesMany.partRun_of_from

/-- info: 'CedarxProofs.CorrectOnBytesMany.end_to_end_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesMany.end_to_end_many

/-- info: 'CedarxProofs.CorrectOnBytesMany.end_to_end_many_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesMany.end_to_end_many_union

/-- info: 'CedarxProofs.CorrectOnBytesMany.end_to_end_many_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesMany.end_to_end_many_checked

/-- info: 'CedarxProofs.LinksEnd.progRunG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.LinksEnd.progRunG

/-- info: 'CedarxProofs.Overlay.ov_find_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.ov_find_spec

/-- info: 'CedarxProofs.Overlay.ov_is_ancestor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.ov_is_ancestor_spec

/-- info: 'CedarxProofs.Overlay.fe_shape_ok_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.fe_shape_ok_spec

/-- info: 'CedarxProofs.Overlay.validate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.validate_spec

/-- info: 'CedarxProofs.Overlay.close_direct_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.close_direct_loop_spec

/-- info: 'CedarxProofs.Overlay.close_one_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.close_one_spec

/-- info: 'CedarxProofs.SchemaCheck.check_entity_sound_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaCheck.check_entity_sound_at

/-- info: 'CedarxProofs.Overlay.prepare_overlay_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.prepare_overlay_facts

/-- info: 'CedarxProofs.Overlay.prepare_overlay_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.prepare_overlay_spec

/-- info: 'CedarxProofs.Overlay.overlay_transitive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.overlay_transitive

/-- info: 'CedarxProofs.Overlay.reqR_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.reqR_extend

/-- info: 'CedarxProofs.Overlay.overlaid_storeR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.overlaid_storeR

/-- info: 'CedarxProofs.Overlay.end_to_end_overlay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.end_to_end_overlay

/-- info: 'CedarxProofs.Overlay.end_to_end_overlay_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.end_to_end_overlay_decision

/-- info: 'CedarxProofs.Overlay.check_overlay_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.check_overlay_sound

/-- info: 'CedarxProofs.Overlay.checkEntities_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.checkEntities_union

/-- info: 'CedarxProofs.Overlay.closeDirect_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.closeDirect_mem

/-- info: 'CedarxProofs.Overlay.closeFn_eq_of_checkEntity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.closeFn_eq_of_checkEntity

/-- info: 'CedarxProofs.Overlay.prepare_overlay_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.prepare_overlay_nodup

/-- info: 'CedarxProofs.Overlay.overlay_checked_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.overlay_checked_facts

/-- info: 'CedarxProofs.Overlay.end_to_end_overlay_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.end_to_end_overlay_checked

/-- info: 'CedarxProofs.Overlay.end_to_end_overlay_checked_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.end_to_end_overlay_checked_decision

/-- info: 'CedarxProofs.Overlay.overlay_agrees_with_rebuild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.overlay_agrees_with_rebuild

/-- info: 'CedarxProofs.Overlay.overlay_agrees_with_rebuild_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.overlay_agrees_with_rebuild_decision

/-- info: 'CedarxProofs.Overlay.end_to_end_overlay_proto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.end_to_end_overlay_proto

/-- info: 'CedarxProofs.Overlay.end_to_end_overlay_proto_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.end_to_end_overlay_proto_decision

/-- info: 'CedarxProofs.Overlay.OverlayRunProtoChecked.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.OverlayRunProtoChecked.run

/-- info: 'CedarxProofs.Overlay.end_to_end_overlay_checked_proto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.end_to_end_overlay_checked_proto

/-- info: 'CedarxProofs.Overlay.end_to_end_overlay_checked_decision_proto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Overlay.end_to_end_overlay_checked_decision_proto

-- Slicing to fixed request variables (experimental, `SLICING_DESIGN.md` §7.3).

/-- info: 'CedarxProofs.SliceAbs.rewrite_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceAbs.rewrite_sim

/-- info: 'CedarxProofs.SliceAbs.compact_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceAbs.compact_sim

/-- info: 'CedarxProofs.SliceRust.slice_program_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceRust.slice_program_facts

/-- info: 'CedarxProofs.SliceLink.slice_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceLink.slice_run

/-- info: 'CedarxProofs.SliceEnd.isAuthorized_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.isAuthorized_drop

/-- info: 'CedarxProofs.SliceEnd.end_to_end_sliced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.end_to_end_sliced

/-- info: 'CedarxProofs.SliceEnd.end_to_end_sliced_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.end_to_end_sliced_checked

/-- info: 'CedarxProofs.SliceEnd.end_to_end_sliced_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.end_to_end_sliced_t

/-- info: 'CedarxProofs.SliceEnd.slice_matches_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.slice_matches_sound

/-- info: 'CedarxProofs.SliceEnd.slice_matches_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.slice_matches_complete

/-- info: 'CedarxProofs.SliceEnd.slice_hier_matches_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.slice_hier_matches_sound
/-- info: 'CedarxProofs.SliceEnd.pins_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.pins_nodup
/-- info: 'CedarxProofs.SliceEnd.pinned_in_loop_ps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.pinned_in_loop_ps
/-- info: 'CedarxProofs.SliceEnd.ancestorsOrEmpty_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.ancestorsOrEmpty_congr
/-- info: 'CedarxProofs.SliceEnd.action_ancestors_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.action_ancestors_nodup
/-- info: 'CedarxProofs.SliceEnd.var_hier_matches_ps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.var_hier_matches_ps
/-- info: 'CedarxProofs.SliceEnd.checked_hier_matches_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.checked_hier_matches_zero
/-- info: 'CedarxProofs.SliceEnd.checked_hier_matches_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.checked_hier_matches_sound
/-- info: 'CedarxProofs.SliceEnd.checked_hier_matches_sound_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.checked_hier_matches_sound_sem
/-- info: 'CedarxProofs.SliceEnd.index_ok'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.index_ok'
/-- info: 'CedarxProofs.SliceEnd.ancs_have_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.ancs_have_loop_true
/-- info: 'CedarxProofs.SliceEnd.pinned_in_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.pinned_in_loop_true
/-- info: 'CedarxProofs.SliceEnd.build_index_runKeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.build_index_runKeys
/-- info: 'CedarxProofs.SliceEnd.build_index_runKeys_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.build_index_runKeys_of_rel
/-- info: 'CedarxProofs.SliceEnd.run_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.run_count
/-- info: 'CedarxProofs.SliceEnd.var_is_uid_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.var_is_uid_true
/-- info: 'CedarxProofs.SliceEnd.pin_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.pin_keys
/-- info: 'CedarxProofs.SliceEnd.hier_var_matches_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.hier_var_matches_complete
/-- info: 'CedarxProofs.SliceEnd.var_hier_matches_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.var_hier_matches_complete
/-- info: 'CedarxProofs.SliceEnd.checked_hier_matches_of_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.checked_hier_matches_of_true
/-- info: 'CedarxProofs.SliceEnd.checked_hier_matches_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.checked_hier_matches_complete
/-- info: 'CedarxProofs.SliceEnd.checked_hier_matches_complete_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.checked_hier_matches_complete_build
/-- info: 'CedarxProofs.SliceEnd.runKeys_of_has_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.runKeys_of_has_data
/-- info: 'CedarxProofs.SliceEnd.checked_hier_matches_complete_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.checked_hier_matches_complete_store
/-- info: 'CedarxProofs.SliceEnd.slice_hier_matches_of_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.slice_hier_matches_of_true
/-- info: 'CedarxProofs.SliceEnd.slice_hier_matches_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.slice_hier_matches_complete

/-- info: 'CedarxProofs.SliceDecision.end_to_end_sliced_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceDecision.end_to_end_sliced_decision

/-- info: 'CedarxProofs.loadProg_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.loadProg_correct

/-- info: 'CedarxProofs.Pack.pack_value_in_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Pack.pack_value_in_complete

/-- info: 'CedarxProofs.Pack.pack_set_in_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Pack.pack_set_in_complete

/-- info: 'CedarxProofs.Pack.pack_record_in_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Pack.pack_record_in_complete

/-- info: 'CedarxProofs.Pack.pack_value_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Pack.pack_value_complete

/-- info: 'CedarxProofs.Pack.pack_record_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Pack.pack_record_complete

/-- info: 'CedarxProofs.Pack.pack_uid_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Pack.pack_uid_complete

/-- info: 'CedarxProofs.Pack.pack_str_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Pack.pack_str_complete

/-- info: 'CedarxProofs.IndexBuild.build_index_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.build_index_sem

-- BEGIN decode completeness
/-- info: 'CedarxProofs.Heights.join_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Heights.join_ok

/-- info: 'CedarxProofs.Heights.join_table_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Heights.join_table_loop_ok

/-- info: 'CedarxProofs.Heights.join_extra_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Heights.join_extra_ok

/-- info: 'CedarxProofs.Heights.mkrec_ok_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Heights.mkrec_ok_loop_ok

/-- info: 'CedarxProofs.Heights.mkrec_ok_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Heights.mkrec_ok_ok

/-- info: 'CedarxProofs.Heights.pre_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Heights.pre_ok

/-- info: 'CedarxProofs.Heights.effN_net' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Heights.effN_net

/-- info: 'CedarxProofs.Heights.icons_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Heights.icons_next

/-- info: 'CedarxProofs.Heights.Chg.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.Heights.Chg.refl

/-- info: 'CedarxProofs.Heights.Chg.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.Heights.Chg.trans

/-- info: 'CedarxProofs.Heights.Chg.mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.Heights.Chg.mono

/-- info: 'CedarxProofs.Heights.join_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Heights.join_agree

/-- info: 'CedarxProofs.Heights.body_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Heights.body_ok

/-- info: 'CedarxProofs.Heights.icons_skip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Heights.icons_skip

/-- info: 'CedarxProofs.Heights.heights_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Heights.heights_loop_ok

/-- info: 'CedarxProofs.Heights.verify_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Heights.verify_complete

/-- info: 'CedarxProofs.HBlk.Straight.fall' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Straight.fall

/-- info: 'CedarxProofs.HBlk.HOk_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.HOk_append

/-- info: 'CedarxProofs.HBlk.HOk.congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.HOk.congr

/-- info: 'CedarxProofs.HBlk.Closed.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Closed.append

/-- info: 'CedarxProofs.HBlk.Closed.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Closed.mono

/-- info: 'CedarxProofs.HBlk.Closed.absorb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Closed.absorb

/-- info: 'CedarxProofs.HBlk.Closed.nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Closed.nil

/-- info: 'CedarxProofs.HBlk.Closed.single' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Closed.single

/-- info: 'CedarxProofs.HBlk.Hw.ofNone' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Hw.ofNone

/-- info: 'CedarxProofs.HBlk.HwC.ofNone' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.HwC.ofNone

/-- info: 'CedarxProofs.HBlk.Hw.nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Hw.nil

/-- info: 'CedarxProofs.HBlk.Hw.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Hw.seq

/-- info: 'CedarxProofs.HBlk.Hw.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Hw.step

/-- info: 'CedarxProofs.HBlk.Hw.term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Hw.term

/-- info: 'CedarxProofs.HBlk.HwC.jmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.HwC.jmp

/-- info: 'CedarxProofs.HBlk.HwC.jmpO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.HwC.jmpO

/-- info: 'CedarxProofs.HBlk.HwC.jf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.HwC.jf

/-- info: 'CedarxProofs.HBlk.HwC.jt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.HwC.jt

/-- info: 'CedarxProofs.HBlk.Hw.toC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Hw.toC

/-- info: 'CedarxProofs.HBlk.HwC.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.HwC.seq

/-- info: 'CedarxProofs.HBlk.HwC.seq_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.HwC.seq_end

/-- info: 'CedarxProofs.HBlk.Hw.join_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Hw.join_end

/-- info: 'CedarxProofs.HBlk.branchCode_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.branchCode_length

/-- info: 'CedarxProofs.HBlk.Closed.branch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Closed.branch

/-- info: 'CedarxProofs.HBlk.Hw.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Hw.branch

/-- info: 'CedarxProofs.HBlk.Hw.jmpNext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Hw.jmpNext

/-- info: 'CedarxProofs.HBlk.or_comm_compat' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.or_comm_compat

/-- info: 'CedarxProofs.HBlk.Hw.branchNil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Hw.branchNil

/-- info: 'CedarxProofs.HBlk.Hw.branchAny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Hw.branchAny

/-- info: 'CedarxProofs.HBlk.Hw.jfNext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.Hw.jfNext

/-- info: 'CedarxProofs.HBlk.HwC.tryBeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HBlk.HwC.tryBeg

/-- info: 'CedarxProofs.HCompile.CtxOk.shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.CtxOk.shift

/-- info: 'CedarxProofs.HCompile.CtxOk.cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.CtxOk.cons

/-- info: 'CedarxProofs.HCompile.CtxOk.lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.CtxOk.lookup

/-- info: 'CedarxProofs.HCompile.fill_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.fill_length

/-- info: 'CedarxProofs.HCompile.EH.opt' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.EH.opt

/-- info: 'CedarxProofs.HCompile.EH.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.EH.push

/-- info: 'CedarxProofs.HCompile.EH.raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.EH.raise

/-- info: 'CedarxProofs.HCompile.EH.unary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.EH.unary

/-- info: 'CedarxProofs.HCompile.EH.pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.EH.pair

/-- info: 'CedarxProofs.HCompile.EH.binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.EH.binary

/-- info: 'CedarxProofs.HCompile.CondHw.leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.CondHw.leaf

/-- info: 'CedarxProofs.HCompile.compat_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.compat_of

/-- info: 'CedarxProofs.HCompile.or_opt' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.or_opt

/-- info: 'CedarxProofs.HCompile.compat_of'' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.compat_of'

/-- info: 'CedarxProofs.HCompile.CondHw.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.CondHw.append

/-- info: 'CedarxProofs.HCompile.CondHw.appendEnd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.CondHw.appendEnd

/-- info: 'CedarxProofs.HCompile.EH.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.EH.branch

/-- info: 'CedarxProofs.HCompile.ArityOkL.mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.ArityOkL.mem

/-- info: 'CedarxProofs.HCompile.ArityOkR.mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.ArityOkR.mem

/-- info: 'CedarxProofs.HCompile.ArityOkR.snd' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.HCompile.ArityOkR.snd

/-- info: 'CedarxProofs.HCompile.ArityOk.leftPath' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.ArityOk.leftPath

/-- info: 'CedarxProofs.HCompile.extOps_eff' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.extOps_eff

/-- info: 'CedarxProofs.HCompile.unaryOp_eff' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.unaryOp_eff

/-- info: 'CedarxProofs.HCompile.binaryOp_eff' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.binaryOp_eff

/-- info: 'CedarxProofs.HCompile.EH.listOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.EH.listOp

/-- info: 'CedarxProofs.HCompile.compileListL_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.compileListL_hw

/-- info: 'CedarxProofs.HCompile.compileAtL_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.compileAtL_hw

/-- info: 'CedarxProofs.HCompile.condAtL_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.condAtL_hw

/-- info: 'CedarxProofs.HCompile.bindThenL_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.bindThenL_hw

/-- info: 'CedarxProofs.HCompile.nodeL_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HCompile.nodeL_hw

/-- info: 'CedarxProofs.HAsm.AsmHw.ofNone' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.AsmHw.ofNone

/-- info: 'CedarxProofs.HAsm.Cht.setRes_inv' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.HAsm.Cht.setRes_inv

/-- info: 'CedarxProofs.HAsm.Cht.seq_inv' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.HAsm.Cht.seq_inv

/-- info: 'CedarxProofs.HAsm.Cht.cond_inv' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.HAsm.Cht.cond_inv

/-- info: 'CedarxProofs.HAsm.Cht.uidIn_inv' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.HAsm.Cht.uidIn_inv

/-- info: 'CedarxProofs.HAsm.Cht.typeIs_inv' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.HAsm.Cht.typeIs_inv

/-- info: 'CedarxProofs.HAsm.Cht.handle_inv' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.HAsm.Cht.handle_inv

/-- info: 'CedarxProofs.HAsm.Cht.guard_inv' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.HAsm.Cht.guard_inv

/-- info: 'CedarxProofs.HAsm.withHead_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.withHead_hw

/-- info: 'CedarxProofs.HAsm.or_some_of_compat' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.or_some_of_compat

/-- info: 'CedarxProofs.HAsm.dmH_arm1' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.HAsm.dmH_arm1

/-- info: 'CedarxProofs.HAsm.dmH_jmp' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.HAsm.dmH_jmp

/-- info: 'CedarxProofs.HAsm.dmH_arm2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.dmH_arm2

/-- info: 'CedarxProofs.HAsm.dmH_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.dmH_end

/-- info: 'CedarxProofs.HAsm.diamond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.diamond

/-- info: 'CedarxProofs.HAsm.AsmHw.ofHw' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.AsmHw.ofHw

/-- info: 'CedarxProofs.HAsm.AsmShape.of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.AsmShape.of_closed

/-- info: 'CedarxProofs.HAsm.Hw.stepO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.Hw.stepO

/-- info: 'CedarxProofs.HAsm.Closed.straight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.Closed.straight

/-- info: 'CedarxProofs.HAsm.Closed.straights' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.Closed.straights

/-- info: 'CedarxProofs.HAsm.Hw.seqZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.Hw.seqZ

/-- info: 'CedarxProofs.HAsm.Hw.seqZ'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.Hw.seqZ'

/-- info: 'CedarxProofs.HAsm.or_z' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.or_z

/-- info: 'CedarxProofs.HAsm.compat_z' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.compat_z

/-- info: 'CedarxProofs.HAsm.guard_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.guard_hw

/-- info: 'CedarxProofs.HAsm.Closed.diamond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.Closed.diamond

/-- info: 'CedarxProofs.HAsm.diamond_asm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.diamond_asm

/-- info: 'CedarxProofs.HAsm.uid_merged_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.uid_merged_shape

/-- info: 'CedarxProofs.HAsm.uid_merged_hw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.uid_merged_hw

/-- info: 'CedarxProofs.HAsm.uid_plain_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.uid_plain_shape

/-- info: 'CedarxProofs.HAsm.uid_plain_hw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.uid_plain_hw

/-- info: 'CedarxProofs.HAsm.asmX_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.asmX_hw

/-- info: 'CedarxProofs.HAsm.asm_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HAsm.asm_nf

/-- info: 'CedarxProofs.HGen.cht_seqs' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.cht_seqs

/-- info: 'CedarxProofs.HGen.cht_dispatchIn' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.cht_dispatchIn

/-- info: 'CedarxProofs.HGen.cht_typeChain' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.cht_typeChain

/-- info: 'CedarxProofs.HGen.cht_uidChain' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.cht_uidChain

/-- info: 'CedarxProofs.HGen.lowerTree_cht' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HGen.lowerTree_cht

/-- info: 'CedarxProofs.HGen.lowerClasses_cht' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HGen.lowerClasses_cht

/-- info: 'CedarxProofs.HGen.lowerCases_cht' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HGen.lowerCases_cht

/-- info: 'CedarxProofs.HGen.lowerGroups_cht' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HGen.lowerGroups_cht

/-- info: 'CedarxProofs.HGen.cht_peel' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.cht_peel

/-- info: 'CedarxProofs.HGen.cht_stop' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.HGen.cht_stop

/-- info: 'CedarxProofs.HGen.cht_seqStore' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.HGen.cht_seqStore

/-- info: 'CedarxProofs.HGen.block_cht' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.block_cht

/-- info: 'CedarxProofs.HGen.fullBlock_cht' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.fullBlock_cht

/-- info: 'CedarxProofs.HGen.classBlock_cht' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.classBlock_cht

/-- info: 'CedarxProofs.HGen.cht_testStop' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.HGen.cht_testStop

/-- info: 'CedarxProofs.HGen.decisionBlock_cht' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.decisionBlock_cht

/-- info: 'CedarxProofs.HGen.chainOf_nonUid' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.chainOf_nonUid

/-- info: 'CedarxProofs.HGen.chain_cht' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HGen.chain_cht

/-- info: 'CedarxProofs.HGen.chain_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HGen.chain_nf

/-- info: 'CedarxProofs.HGen.cht_chainBuild' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.cht_chainBuild

/-- info: 'CedarxProofs.HGen.nf_chainBuild' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.nf_chainBuild

/-- info: 'CedarxProofs.HGen.mergeEq_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HGen.mergeEq_sub

/-- info: 'CedarxProofs.HGen.cht_mergeChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HGen.cht_mergeChain

/-- info: 'CedarxProofs.HGen.nf_mergeChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HGen.nf_mergeChain

/-- info: 'CedarxProofs.HGen.cht_mergeAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HGen.cht_mergeAction

/-- info: 'CedarxProofs.HGen.nf_mergeAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HGen.nf_mergeAction

/-- info: 'CedarxProofs.HGen.nf_dispatchIn' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.nf_dispatchIn

/-- info: 'CedarxProofs.HGen.nf_typeChain' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.nf_typeChain

/-- info: 'CedarxProofs.HGen.nf_lowerTree' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.nf_lowerTree

/-- info: 'CedarxProofs.HGen.nf_lowerClasses' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.nf_lowerClasses

/-- info: 'CedarxProofs.HGen.nf_lowerCases' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.nf_lowerCases

/-- info: 'CedarxProofs.HGen.tnfL_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.tnfL_map

/-- info: 'CedarxProofs.HGen.tnfT_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.tnfT_map

/-- info: 'CedarxProofs.HGen.tnf_splitTree' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.tnf_splitTree

/-- info: 'CedarxProofs.HGen.tnf_branchTree' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HGen.tnf_branchTree

/-- info: 'CedarxProofs.HGen.tnf_decisionTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HGen.tnf_decisionTree

/-- info: 'CedarxProofs.HGen.decisionCodeOfItems_cht_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HGen.decisionCodeOfItems_cht_nf

/-- info: 'CedarxProofs.HGen.decisionCode_cht_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HGen.decisionCode_cht_nf

/-- info: 'CedarxProofs.HGen.fullCodeOf_cht_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HGen.fullCodeOf_cht_nf

/-- info: 'CedarxProofs.HGen.fullCode_cht_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HGen.fullCode_cht_nf

/-- info: 'CedarxProofs.HReloc.okI_remap' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HReloc.okI_remap

/-- info: 'CedarxProofs.HReloc.eff_remap' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HReloc.eff_remap

/-- info: 'CedarxProofs.HReloc.succs_remap' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HReloc.succs_remap

/-- info: 'CedarxProofs.HReloc.exists_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HReloc.exists_kept

/-- info: 'CedarxProofs.HReloc.kept_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HReloc.kept_inj

/-- info: 'CedarxProofs.HReloc.reloc_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HReloc.reloc_hw

/-- info: 'CedarxProofs.HVerify.shape_eff_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HVerify.shape_eff_succ

/-- info: 'CedarxProofs.HVerify.opOk_of_oprel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HVerify.opOk_of_oprel

/-- info: 'CedarxProofs.HVerify.hcons_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HVerify.hcons_of

/-- info: 'CedarxProofs.HVerify.verify_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HVerify.verify_accepts

/-- info: 'CedarxProofs.HFinal.nopAt_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HFinal.nopAt_get

/-- info: 'CedarxProofs.HFinal.nopAt_end' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HFinal.nopAt_end

/-- info: 'CedarxProofs.HFinal.dropNopJumps_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HFinal.dropNopJumps_hw

/-- info: 'CedarxProofs.HFinal.assembleProg_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HFinal.assembleProg_hw

/-- info: 'CedarxProofs.HFinal.resolveHint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HFinal.resolveHint_eq

/-- info: 'CedarxProofs.HFinal.hok_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HFinal.hok_map

/-- info: 'CedarxProofs.HFinal.closed_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HFinal.closed_map

/-- info: 'CedarxProofs.HFinal.resolveHints_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HFinal.resolveHints_hw

/-- info: 'CedarxProofs.HFinal.decisionCode_assembled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HFinal.decisionCode_assembled

/-- info: 'CedarxProofs.HFinal.fullCode_assembled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HFinal.fullCode_assembled

/-- info: 'CedarxProofs.HFinal.decisionCodeOf_assembled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HFinal.decisionCodeOf_assembled

/-- info: 'CedarxProofs.HFinal.fullCodeOf_assembled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HFinal.fullCodeOf_assembled

-- END decode completeness

/-- info: 'CedarxProofs.IndexBuild.KeysOK.range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.KeysOK.range

/-- info: 'CedarxProofs.IndexBuild.KeysOK.ib_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.KeysOK.ib_length

/-- info: 'CedarxProofs.IndexBuild.KeysOK.ib_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.KeysOK.ib_8

/-- info: 'CedarxProofs.IndexBuild.item_range_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.item_range_spec

/-- info: 'CedarxProofs.IndexBuild.item_cmp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.item_cmp_spec

/-- info: 'CedarxProofs.IndexBuild.item_cmp_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.item_cmp_eq_one

/-- info: 'CedarxProofs.IndexBuild.item_cmp_total_preorder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.item_cmp_total_preorder

/-- info: 'CedarxProofs.IndexBuild.item_cmp_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.item_cmp_check

/-- info: 'CedarxProofs.IndexBuild.toU64_wmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.toU64_wmul

/-- info: 'CedarxProofs.IndexBuild.item_hash_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.item_hash_loop_spec

/-- info: 'CedarxProofs.IndexBuild.item_hash_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.item_hash_spec

/-- info: 'CedarxProofs.IndexBuild.item_hash_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.item_hash_eq

/-- info: 'CedarxProofs.IndexBuild.succ_mod_cyc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.succ_mod_cyc

/-- info: 'CedarxProofs.IndexBuild.probe_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.probe_zero

/-- info: 'CedarxProofs.IndexBuild.probe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.probe_spec

/-- info: 'CedarxProofs.IndexBuild.FirstInv.rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.FirstInv.rep

/-- info: 'CedarxProofs.IndexBuild.FirstInv.rep_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.FirstInv.rep_unique

/-- info: 'CedarxProofs.IndexBuild.FirstInv.exists_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.FirstInv.exists_none

/-- info: 'CedarxProofs.IndexBuild.FirstInv.none_of_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.FirstInv.none_of_probe

/-- info: 'CedarxProofs.IndexBuild.FirstInv.match_of_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.FirstInv.match_of_probe

/-- info: 'CedarxProofs.IndexBuild.gv_listset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.gv_listset

/-- info: 'CedarxProofs.IndexBuild.FirstInv.step_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.FirstInv.step_none

/-- info: 'CedarxProofs.IndexBuild.FirstInv.step_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.FirstInv.step_match

/-- info: 'CedarxProofs.IndexBuild.usize_max_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.usize_max_lt

/-- info: 'CedarxProofs.IndexBuild.exists_probe_index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.exists_probe_index

/-- info: 'CedarxProofs.IndexBuild.first_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.first_loop_spec

/-- info: 'CedarxProofs.IndexBuild.usize_max_of_64' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.usize_max_of_64

/-- info: 'CedarxProofs.IndexBuild.first_items_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.first_items_spec

/-- info: 'CedarxProofs.IndexBuild.leB_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.leB_trans

/-- info: 'CedarxProofs.IndexBuild.leB_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.leB_total

/-- info: 'CedarxProofs.IndexBuild.seg_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.seg_nil

/-- info: 'CedarxProofs.IndexBuild.seg_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.seg_length

/-- info: 'CedarxProofs.IndexBuild.seg_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.seg_cons

/-- info: 'CedarxProofs.IndexBuild.merge_inner_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.merge_inner_spec

/-- info: 'CedarxProofs.IndexBuild.mpass_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.mpass_nil

/-- info: 'CedarxProofs.IndexBuild.mpass_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.mpass_cons

/-- info: 'CedarxProofs.IndexBuild.sc_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.sc_nil

/-- info: 'CedarxProofs.IndexBuild.sc_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.sc_cons

/-- info: 'CedarxProofs.IndexBuild.mpass_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.mpass_length

/-- info: 'CedarxProofs.IndexBuild.mpass_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.mpass_perm

/-- info: 'CedarxProofs.IndexBuild.sc_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.sc_one

/-- info: 'CedarxProofs.IndexBuild.sc_whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.sc_whole

/-- info: 'CedarxProofs.IndexBuild.sc_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.sc_drop

/-- info: 'CedarxProofs.IndexBuild.sc_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.sc_first

/-- info: 'CedarxProofs.IndexBuild.sc_mpass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.sc_mpass

/-- info: 'CedarxProofs.IndexBuild.mpass_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.mpass_step

/-- info: 'CedarxProofs.IndexBuild.merge_mid_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.merge_mid_spec

/-- info: 'CedarxProofs.IndexBuild.merge_outer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.merge_outer_spec

/-- info: 'CedarxProofs.IndexBuild.merge_sort_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.merge_sort_spec

/-- info: 'CedarxProofs.IndexBuild.merge_sort_spec_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.merge_sort_spec_key

/-- info: 'CedarxProofs.IndexBuild.merge_sort_spec_num' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.merge_sort_spec_num

/-- info: 'CedarxProofs.IndexBuild.set_mid' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.set_mid

/-- info: 'CedarxProofs.IndexBuild.set_mid'' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.set_mid'

/-- info: 'CedarxProofs.IndexBuild.shift_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.shift_eq

/-- info: 'CedarxProofs.IndexBuild.sort_inner_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.sort_inner_spec

/-- info: 'CedarxProofs.IndexBuild.insert_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.insert_sorted

/-- info: 'CedarxProofs.IndexBuild.usize_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.usize_succ_le

/-- info: 'CedarxProofs.IndexBuild.vec_set_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.vec_set_length

/-- info: 'CedarxProofs.IndexBuild.sort_outer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.sort_outer_spec

/-- info: 'CedarxProofs.IndexBuild.sort_run_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.sort_run_spec

/-- info: 'CedarxProofs.IndexBuild.gv_eq_getElem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.gv_eq_getElem

/-- info: 'CedarxProofs.IndexBuild.set_at_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.set_at_ok

/-- info: 'CedarxProofs.IndexBuild.gv_rep_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.gv_rep_inj

/-- info: 'CedarxProofs.IndexBuild.dedup_fill_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.dedup_fill_spec

/-- info: 'CedarxProofs.IndexBuild.dedup_ids_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.dedup_ids_spec

/-- info: 'CedarxProofs.IndexBuild.IsFirst.rep_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.IsFirst.rep_self

/-- info: 'CedarxProofs.IndexBuild.IsFirst.rep_key_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.IsFirst.rep_key_ne

/-- info: 'CedarxProofs.IndexBuild.repNats_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.repNats_succ

/-- info: 'CedarxProofs.IndexBuild.dedup_tail_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.dedup_tail_spec

/-- info: 'CedarxProofs.IndexBuild.lt_usize_max' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.lt_usize_max

/-- info: 'CedarxProofs.IndexBuild.dedup_scan_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.dedup_scan_spec

/-- info: 'CedarxProofs.IndexBuild.dedup_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.dedup_spec

/-- info: 'CedarxProofs.IndexBuild.lt_usize_max64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.lt_usize_max64

/-- info: 'CedarxProofs.IndexBuild.visit_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.visit_one

/-- info: 'CedarxProofs.IndexBuild.visit_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.visit_loop_spec

/-- info: 'CedarxProofs.IndexBuild.SInv.anc_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.SInv.anc_len

/-- info: 'CedarxProofs.IndexBuild.visit_parents_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.visit_parents_spec

/-- info: 'CedarxProofs.IndexBuild.SInv.visit_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.SInv.visit_step

/-- info: 'CedarxProofs.IndexBuild.SInv.skip_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.SInv.skip_step

/-- info: 'CedarxProofs.IndexBuild.search_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.search_loop_spec

/-- info: 'CedarxProofs.IndexBuild.search_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.search_spec

/-- info: 'CedarxProofs.IndexBuild.append_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.append_loop_spec

/-- info: 'CedarxProofs.IndexBuild.RunP.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.RunP.append

/-- info: 'CedarxProofs.IndexBuild.closure_loop_big' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.closure_loop_big

/-- info: 'CedarxProofs.IndexBuild.closure_entity_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.closure_entity_spec

/-- info: 'CedarxProofs.IndexBuild.RunP.of_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.RunP.of_ext

/-- info: 'CedarxProofs.IndexBuild.CInv.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.CInv.step

/-- info: 'CedarxProofs.IndexBuild.pairwise_lt_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.pairwise_lt_length

/-- info: 'CedarxProofs.IndexBuild.closure_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.closure_loop_spec

/-- info: 'CedarxProofs.IndexBuild.closure_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.closure_complete

/-- info: 'CedarxProofs.IndexBuild.items_ok_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.items_ok_loop_spec

/-- info: 'CedarxProofs.IndexBuild.item_fps_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.item_fps_loop_spec

/-- info: 'CedarxProofs.IndexBuild.flat_keys_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.flat_keys_complete

/-- info: 'CedarxProofs.Index.runs_ok_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Index.runs_ok_loop_true

/-- info: 'CedarxProofs.Index.runs_ok_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Index.runs_ok_true

/-- info: 'CedarxProofs.Index.run_sorted_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Index.run_sorted_loop_true

/-- info: 'CedarxProofs.Index.run_sorted_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Index.run_sorted_true

/-- info: 'CedarxProofs.Index.keys_sorted_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Index.keys_sorted_loop_true

/-- info: 'CedarxProofs.Index.ancs_sorted_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Index.ancs_sorted_loop_true

/-- info: 'CedarxProofs.Index.check_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Index.check_complete

/-- info: 'CedarxProofs.IndexBuild.KI.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.KI.start

/-- info: 'CedarxProofs.IndexBuild.rawk_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.rawk_length

/-- info: 'CedarxProofs.IndexBuild.flat_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.flat_length

/-- info: 'CedarxProofs.IndexBuild.KI.succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.KI.succ

/-- info: 'CedarxProofs.IndexBuild.key_index_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.key_index_loop_spec

/-- info: 'CedarxProofs.IndexBuild.key_index_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.key_index_spec

/-- info: 'CedarxProofs.IndexBuild.usize_max_ge' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.usize_max_ge

/-- info: 'CedarxProofs.IndexBuild.item_off_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.item_off_spec

/-- info: 'CedarxProofs.IndexBuild.item_len_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.item_len_spec

/-- info: 'CedarxProofs.IndexBuild.ent_ok_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.ent_ok_complete

/-- info: 'CedarxProofs.IndexBuild.no_data_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.no_data_complete

/-- info: 'CedarxProofs.IndexBuild.check_ents_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.check_ents_loop_complete

/-- info: 'CedarxProofs.IndexBuild.check_ents_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.check_ents_complete

/-- info: 'CedarxProofs.IndexBuild.check_ids_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.check_ids_loop_complete

/-- info: 'CedarxProofs.IndexBuild.check_ids_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.check_ids_complete

/-- info: 'CedarxProofs.IndexBuild.anc_find_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.anc_find_spec

/-- info: 'CedarxProofs.IndexBuild.par_ok_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.par_ok_complete

/-- info: 'CedarxProofs.IndexBuild.parents_ok_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.parents_ok_loop_complete

/-- info: 'CedarxProofs.IndexBuild.parents_ok_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.parents_ok_complete

/-- info: 'CedarxProofs.IndexBuild.check_parents_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.check_parents_loop_complete

/-- info: 'CedarxProofs.IndexBuild.check_parents_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.check_parents_complete

/-- info: 'CedarxProofs.IndexBuild.psum_succ' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.psum_succ

/-- info: 'CedarxProofs.IndexBuild.psum_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.psum_mono

/-- info: 'CedarxProofs.IndexBuild.flat_length'' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.flat_length'

/-- info: 'CedarxProofs.IndexBuild.flat_drop_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.flat_drop_take

/-- info: 'CedarxProofs.IndexBuild.getD32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.getD32

/-- info: 'CedarxProofs.IndexBuild.getD64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.getD64

/-- info: 'CedarxProofs.IndexBuild.getDb' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.getDb

/-- info: 'CedarxProofs.IndexBuild.KIFields.N_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.KIFields.N_eq

/-- info: 'CedarxProofs.IndexBuild.kst_eq_psum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.kst_eq_psum

/-- info: 'CedarxProofs.IndexBuild.KIFields.st_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.KIFields.st_eq

/-- info: 'CedarxProofs.IndexBuild.KIFields.kb_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.KIFields.kb_eq

/-- info: 'CedarxProofs.IndexBuild.KIFields.fp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.KIFields.fp_eq

/-- info: 'CedarxProofs.IndexBuild.KIFields.hasData_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.KIFields.hasData_eq

/-- info: 'CedarxProofs.IndexBuild.KIFields.attrs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.KIFields.attrs_eq

/-- info: 'CedarxProofs.IndexBuild.KIFields.tags_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.KIFields.tags_eq

/-- info: 'CedarxProofs.IndexBuild.KIFields.klen_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.KIFields.klen_eq

/-- info: 'CedarxProofs.IndexBuild.ixOK_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.ixOK_of_parts

/-- info: 'CedarxProofs.IndexBuild.ent_rows_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.ent_rows_of_parts

/-- info: 'CedarxProofs.IndexBuild.ids_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.ids_of_parts

/-- info: 'CedarxProofs.IndexBuild.par_rows_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.par_rows_of_parts

/-- info: 'CedarxProofs.IndexBuild.ib_item_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.ib_item_lt

/-- info: 'CedarxProofs.IndexBuild.ib_length_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.ib_length_lt

/-- info: 'CedarxProofs.IndexBuild.flat_keys_dich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.flat_keys_dich

/-- info: 'CedarxProofs.IndexBuild.build_index_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.build_index_complete

/-- info: 'CedarxProofs.IndexBuild.build_index_complete_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.build_index_complete_ok

/-- info: 'CedarxProofs.IndexBuild.kst_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.kst_succ

/-- info: 'CedarxProofs.IndexBuild.kst_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.kst_mono

/-- info: 'CedarxProofs.IndexBuild.sum_il' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.sum_il

/-- info: 'CedarxProofs.IndexBuild.sum_il_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.sum_il_le

/-- info: 'CedarxProofs.IndexBuild.kst_le_buf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.kst_le_buf

/-- info: 'CedarxProofs.IndexBuild.rep_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.rep_inj

/-- info: 'CedarxProofs.IndexBuild.RunP.strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.RunP.strict

/-- info: 'CedarxProofs.IndexBuild.RunP.len_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.RunP.len_eq_card

/-- info: 'CedarxProofs.IndexBuild.RunP.len_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.RunP.len_eq

/-- info: 'CedarxProofs.IndexBuild.CInv.len_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.CInv.len_le

/-- info: 'CedarxProofs.IndexBuild.ClosureFacts.le_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.ClosureFacts.le_last

/-- info: 'CedarxProofs.IndexBuild.closure_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.closure_fits

/-- info: 'CedarxProofs.IndexBuild.build_index_complete_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.build_index_complete_fits

/-- info: 'CedarxProofs.IndexBuild.reach_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.reach_keys

/-- info: 'CedarxProofs.IndexBuild.reachSet_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.reachSet_card_le

/-- info: 'CedarxProofs.IndexBuild.reach_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.reach_sum_le

/-- info: 'CedarxProofs.IndexBuild.krel_ne_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.krel_ne_le

/-- info: 'CedarxProofs.IndexBuild.krel_hdist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.krel_hdist

/-- info: 'CedarxProofs.IndexBuild.closureFits_of_ancestors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.closureFits_of_ancestors

/-- info: 'CedarxProofs.IndexBuild.build_index_complete_sized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.build_index_complete_sized

/-- info: 'CedarxProofs.IndexBuild.CInv.len_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.CInv.len_eq_sum

/-- info: 'CedarxProofs.IndexBuild.closure_fits_of_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.IndexBuild.closure_fits_of_sum
/-- info: 'CedarxProofs.HArity.typeOfIsInRange_arity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.typeOfIsInRange_arity

/-- info: 'CedarxProofs.HArity.typeOfCall_arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.typeOfCall_arity

/-- info: 'CedarxProofs.HArity.forall₂_len' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArity.forall₂_len

/-- info: 'CedarxProofs.HArity.arityOkR_of_snd' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.HArity.arityOkR_of_snd

/-- info: 'CedarxProofs.HArity.arityOkL_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.arityOkL_of

/-- info: 'CedarxProofs.HArity.arityOk_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.arityOk_merge

/-- info: 'CedarxProofs.HArity.arityOk_mergedIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.arityOk_mergedIn

/-- info: 'CedarxProofs.HArity.AF.id' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.HArity.AF.id

/-- info: 'CedarxProofs.HArity.andM_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.andM_ar

/-- info: 'CedarxProofs.HArity.notM_ar' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArity.notM_ar

/-- info: 'CedarxProofs.HArity.andR_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.andR_ar

/-- info: 'CedarxProofs.HArity.notR_ar' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArity.notR_ar

/-- info: 'CedarxProofs.HArity.rotR_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.rotR_ar

/-- info: 'CedarxProofs.HArity.rotN_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.rotN_ar

/-- info: 'CedarxProofs.HArity.rassocAtM_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.rassocAtM_ar

/-- info: 'CedarxProofs.HArity.rassocBodyM_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.rassocBodyM_ar

/-- info: 'CedarxProofs.HArity.condM_ar' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArity.condM_ar

/-- info: 'CedarxProofs.HArity.condsM_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.condsM_ar

/-- info: 'CedarxProofs.HArity.policyM_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.policyM_ar

/-- info: 'CedarxProofs.HArity.rassocPolicyM_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.rassocPolicyM_ar

/-- info: 'CedarxProofs.HArity.splitPolicyM_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.splitPolicyM_ar

/-- info: 'CedarxProofs.HArity.normMerged_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.normMerged_ar

/-- info: 'CedarxProofs.HArity.retypeWith_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.retypeWith_ar

/-- info: 'CedarxProofs.HArity.fullPolicy_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.fullPolicy_ar

/-- info: 'CedarxProofs.HArity.decisionPolicy_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArity.decisionPolicy_ar

/-- info: 'CedarxProofs.HArityCode.pick_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.pick_mem

/-- info: 'CedarxProofs.HArityCode.restrictList_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.restrictList_length

/-- info: 'CedarxProofs.HArityCode.restrictList_snd' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.restrictList_snd

/-- info: 'CedarxProofs.HArityCode.restrictList_ar' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.restrictList_ar

/-- info: 'CedarxProofs.HArityCode.arityOkR_snd_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.arityOkR_snd_iff

/-- info: 'CedarxProofs.HArityCode.sizeOf_snd_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.sizeOf_snd_lt

/-- info: 'CedarxProofs.HArityCode.restrict_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.restrict_ar

/-- info: 'CedarxProofs.HArityCode.car_seqs' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_seqs

/-- info: 'CedarxProofs.HArityCode.car_dispatchIn' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_dispatchIn

/-- info: 'CedarxProofs.HArityCode.car_typeChain' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_typeChain

/-- info: 'CedarxProofs.HArityCode.car_uidChain' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_uidChain

/-- info: 'CedarxProofs.HArityCode.car_indexTree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_indexTree

/-- info: 'CedarxProofs.HArityCode.car_splitTree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_splitTree

/-- info: 'CedarxProofs.HArityCode.car_chainBuild' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_chainBuild

/-- info: 'CedarxProofs.HArityCode.car_mergeChain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_mergeChain

/-- info: 'CedarxProofs.HArityCode.car_mergeAction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_mergeAction

/-- info: 'CedarxProofs.HArityCode.peel_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.peel_ar

/-- info: 'CedarxProofs.HArityCode.car_stop' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_stop

/-- info: 'CedarxProofs.HArityCode.car_handledRes' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_handledRes

/-- info: 'CedarxProofs.HArityCode.car_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_block

/-- info: 'CedarxProofs.HArityCode.car_fullBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_fullBlock

/-- info: 'CedarxProofs.HArityCode.car_classBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_classBlock

/-- info: 'CedarxProofs.HArityCode.car_decBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_decBlock

/-- info: 'CedarxProofs.HArityCode.liveRefine_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.liveRefine_eq

/-- info: 'CedarxProofs.HArityCode.car_splitFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_splitFull

/-- info: 'CedarxProofs.HArityCode.car_arrange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_arrange

/-- info: 'CedarxProofs.HArityCode.restrictItem_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.restrictItem_ar

/-- info: 'CedarxProofs.HArityCode.cut_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.cut_mem

/-- info: 'CedarxProofs.HArityCode.runForbids_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.runForbids_mem

/-- info: 'CedarxProofs.HArityCode.runPermits_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.runPermits_mem

/-- info: 'CedarxProofs.HArityCode.sortByCost_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.sortByCost_mem

/-- info: 'CedarxProofs.HArityCode.addToClass_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.addToClass_mem

/-- info: 'CedarxProofs.HArityCode.foldl_addToClass_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.foldl_addToClass_mem

/-- info: 'CedarxProofs.HArityCode.groupByKey_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.groupByKey_mem

/-- info: 'CedarxProofs.HArityCode.largestLast_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.largestLast_mem

/-- info: 'CedarxProofs.HArityCode.perAction_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.perAction_ar

/-- info: 'CedarxProofs.HArityCode.classList_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.classList_ar

/-- info: 'CedarxProofs.HArityCode.classItems_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.classItems_ar

/-- info: 'CedarxProofs.HArityCode.car_branchTree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_branchTree

/-- info: 'CedarxProofs.HArityCode.car_branchFall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_branchFall

/-- info: 'CedarxProofs.HArityCode.car_splitBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_splitBranch

/-- info: 'CedarxProofs.HArityCode.car_splitFall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_splitFall

/-- info: 'CedarxProofs.HArityCode.car_decisionTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_decisionTree

/-- info: 'CedarxProofs.HArityCode.itemAr_index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.itemAr_index

/-- info: 'CedarxProofs.HArityCode.car_codeOfItems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.car_codeOfItems

/-- info: 'CedarxProofs.HArityCode.decisionCodeOf_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.decisionCodeOf_ar

/-- info: 'CedarxProofs.HArityCode.fullCodeOf_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.fullCodeOf_ar

/-- info: 'CedarxProofs.HArityCode.dropDom_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.dropDom_mem

/-- info: 'CedarxProofs.HArityCode.policiesAll_ar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.policiesAll_ar

/-- info: 'CedarxProofs.HArityCode.decisionCode_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.decisionCode_ar

/-- info: 'CedarxProofs.HArityCode.fullCode_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HArityCode.fullCode_ar

/-- info: 'CedarxProofs.HDischarge.forall₂_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.HDischarge.forall₂_right

/-- info: 'CedarxProofs.HDischarge.typePolicies_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HDischarge.typePolicies_ar

/-- info: 'CedarxProofs.HDischarge.decisionProg_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HDischarge.decisionProg_heights

/-- info: 'CedarxProofs.HDischarge.fullProg_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HDischarge.fullProg_heights

/-- info: 'CedarxProofs.HDischarge.templateBlock_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HDischarge.templateBlock_heights

/-- info: 'CedarxProofs.HDischarge.templateDecisionBlock_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HDischarge.templateDecisionBlock_heights

/-- info: 'CedarxProofs.HDischarge.forbidsProg_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.HDischarge.forbidsProg_heights

/-- info: 'CedarxProofs.DecodeComplete.rd_count_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.rd_count_complete

/-- info: 'CedarxProofs.DecodeComplete.rd_str_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.rd_str_complete

/-- info: 'CedarxProofs.DecodeComplete.rd_string_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.rd_string_complete

/-- info: 'CedarxProofs.DecodeComplete.rd_pattern_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.rd_pattern_loop_complete

/-- info: 'CedarxProofs.DecodeComplete.strsL_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.strsL_size

/-- info: 'CedarxProofs.DecodeComplete.rd_strings_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.rd_strings_loop_complete

/-- info: 'CedarxProofs.DecodeComplete.rd_chain_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.rd_chain_complete

/-- info: 'CedarxProofs.DecodeComplete.rd_ref_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.rd_ref_complete

/-- info: 'CedarxProofs.DecodeComplete.patL_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.patL_size

/-- info: 'CedarxProofs.DecodeComplete.var_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.var_complete

/-- info: 'CedarxProofs.DecodeComplete.cedar_error_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.cedar_error_complete

/-- info: 'CedarxProofs.DecodeComplete.decode_instr_core_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.decode_instr_core_complete

/-- info: 'CedarxProofs.DecodeComplete.rd_keys_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.rd_keys_loop_complete

/-- info: 'CedarxProofs.DecodeComplete.optL_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.optL_size

/-- info: 'CedarxProofs.DecodeComplete.rd_mkrec_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.rd_mkrec_complete

/-- info: 'CedarxProofs.DecodeComplete.decode_instr_mk_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.decode_instr_mk_complete

/-- info: 'CedarxProofs.DecodeComplete.uid_key_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.uid_key_exact

/-- info: 'CedarxProofs.DecodeComplete.act_sorted_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.act_sorted_loop_complete

/-- info: 'CedarxProofs.DecodeComplete.lit_addr'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.lit_addr'

/-- info: 'CedarxProofs.DecodeComplete.rd_table_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.rd_table_loop_complete

/-- info: 'CedarxProofs.DecodeComplete.entries_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.entries_size

/-- info: 'CedarxProofs.DecodeComplete.rd_table_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.rd_table_complete

/-- info: 'CedarxProofs.DecodeComplete.decode_instr_jmp_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.decode_instr_jmp_complete

/-- info: 'CedarxProofs.DecodeComplete.decode_instr_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.decode_instr_complete

/-- info: 'CedarxProofs.DecodeComplete.decode_instrs_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.decode_instrs_loop_complete

/-- info: 'CedarxProofs.DecodeComplete.lit_end_str' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.lit_end_str

/-- info: 'CedarxProofs.DecodeComplete.lit_end_uid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.lit_end_uid

/-- info: 'CedarxProofs.DecodeComplete.ipFields_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.ipFields_range

/-- info: 'CedarxProofs.DecodeComplete.tagIp_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.tagIp_ne

/-- info: 'CedarxProofs.DecodeComplete.lit_end_ip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.lit_end_ip

/-- info: 'CedarxProofs.DecodeComplete.lit_end_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.lit_end_complete

/-- info: 'CedarxProofs.DecodeComplete.scan_lits_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.scan_lits_loop_complete

/-- info: 'CedarxProofs.DecodeComplete.scan_lits_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.scan_lits_complete

/-- info: 'CedarxProofs.DecodeComplete.grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.grow

/-- info: 'CedarxProofs.DecodeComplete.encodeInstr_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.encodeInstr_pos

/-- info: 'CedarxProofs.DecodeComplete.instrsL_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeComplete.instrsL_size

/-- info: 'CedarxProofs.DecodeProgComplete.litBytes_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeProgComplete.litBytes_head

/-- info: 'CedarxProofs.DecodeProgComplete.list_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.DecodeProgComplete.list_split

/-- info: 'CedarxProofs.DecodeProgComplete.tag_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeProgComplete.tag_at

/-- info: 'CedarxProofs.DecodeProgComplete.refs_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeProgComplete.refs_toNat

/-- info: 'CedarxProofs.DecodeProgComplete.scan_tag_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeProgComplete.scan_tag_at

/-- info: 'CedarxProofs.DecodeProgComplete.lit_get' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.DecodeProgComplete.lit_get

/-- info: 'CedarxProofs.DecodeProgComplete.lits_start_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeProgComplete.lits_start_lt

/-- info: 'CedarxProofs.DecodeProgComplete.tagOk_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeProgComplete.tagOk_of

/-- info: 'CedarxProofs.DecodeProgComplete.jmp_hE_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeProgComplete.jmp_hE_of

/-- info: 'CedarxProofs.DecodeProgComplete.decode_program_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.DecodeProgComplete.decode_program_complete

/-- info: 'CedarxProofs.ArtifactComplete.rd_policies_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ArtifactComplete.rd_policies_loop_complete

/-- info: 'CedarxProofs.ArtifactComplete.rd_sections_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ArtifactComplete.rd_sections_loop_complete

/-- info: 'CedarxProofs.ArtifactComplete.rd_prog_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ArtifactComplete.rd_prog_complete

/-- info: 'CedarxProofs.ArtifactComplete.sectionsBody_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ArtifactComplete.sectionsBody_size

/-- info: 'CedarxProofs.ArtifactComplete.foldEx_pairF_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ArtifactComplete.foldEx_pairF_size

/-- info: 'CedarxProofs.ArtifactComplete.decode_gen_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ArtifactComplete.decode_gen_complete

/-- info: 'CedarxProofs.ArtifactComplete.pathOK_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ArtifactComplete.pathOK_heights

/-- info: 'CedarxProofs.ArtifactComplete.decode_policy_set_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ArtifactComplete.decode_policy_set_complete

/-- info: 'CedarxProofs.LinksComplete.decode_policy_set_complete_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.LinksComplete.decode_policy_set_complete_t

/-- info: 'CedarxProofs.ArtifactComplete.artifact_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ArtifactComplete.artifact_roundtrip

/-- info: 'CedarxProofs.JmpActSorted.or_shl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSorted.or_shl

/-- info: 'CedarxProofs.JmpActSorted.w64_toNat_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSorted.w64_toNat_8

/-- info: 'CedarxProofs.JmpActSorted.w64_le64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSorted.w64_le64

/-- info: 'CedarxProofs.JmpActSorted.words_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSorted.words_map

/-- info: 'CedarxProofs.JmpActSorted.kview_keyView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSorted.kview_keyView

/-- info: 'CedarxProofs.JmpActSorted.natsLe_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSorted.natsLe_iff

/-- info: 'CedarxProofs.JmpActSorted.natsLe_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSorted.natsLe_total

/-- info: 'CedarxProofs.JmpActSorted.natsLe_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSorted.natsLe_trans

/-- info: 'CedarxProofs.JmpActSorted.uidKey_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSorted.uidKey_eq

/-- info: 'CedarxProofs.JmpActSorted.firstEntries_notin' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSorted.firstEntries_notin

/-- info: 'CedarxProofs.JmpActSorted.firstEntries_pairwise'' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSorted.firstEntries_pairwise'

/-- info: 'CedarxProofs.JmpActSorted.uidKey_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSorted.uidKey_length

/-- info: 'CedarxProofs.JmpActSorted.uidKey_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSorted.uidKey_inj

/-- info: 'CedarxProofs.JmpActSorted.canonTbl_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSorted.canonTbl_sorted

/-- info: 'CedarxProofs.JmpActSortedOK.keyIn_uid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSortedOK.keyIn_uid

/-- info: 'CedarxProofs.JmpActSortedOK.keyIn_of_seeded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSortedOK.keyIn_of_seeded

/-- info: 'CedarxProofs.JmpActSortedOK.entryKey_of_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSortedOK.entryKey_of_get

/-- info: 'CedarxProofs.JmpActSortedOK.uid_lens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSortedOK.uid_lens

/-- info: 'CedarxProofs.JmpActSortedOK.sortOK_of_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActSortedOK.sortOK_of_canon

/-- info: 'CedarxProofs.NoJA.extOps_noJA'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.NoJA.extOps_noJA'

/-- info: 'CedarxProofs.NoJA.compileListL_noJA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.NoJA.compileListL_noJA

/-- info: 'CedarxProofs.NoJA.compileAtL_noJA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.NoJA.compileAtL_noJA

/-- info: 'CedarxProofs.NoJA.condAtL_noJA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.NoJA.condAtL_noJA

/-- info: 'CedarxProofs.NoJA.bindThenL_noJA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.NoJA.bindThenL_noJA

/-- info: 'CedarxProofs.NoJA.nodeL_noJA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.NoJA.nodeL_noJA

/-- info: 'CedarxProofs.JmpActAsm.CanonTbl.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActAsm.CanonTbl.mono

/-- info: 'CedarxProofs.JmpActAsm.CanonI.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActAsm.CanonI.mono

/-- info: 'CedarxProofs.JmpActAsm.withHead_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActAsm.withHead_canon

/-- info: 'CedarxProofs.JmpActAsm.asmX_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActAsm.asmX_canon

/-- info: 'CedarxProofs.JmpActAsm.asm_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActAsm.asm_canon

/-- info: 'CedarxProofs.JmpActAsm.assemble_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActAsm.assemble_canon

/-- info: 'CedarxProofs.JmpActAsm.remapInstr_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActAsm.remapInstr_canon

/-- info: 'CedarxProofs.JmpActAsm.deleteAt_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActAsm.deleteAt_canon

/-- info: 'CedarxProofs.JmpActAsm.assembleProg_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActAsm.assembleProg_canon

/-- info: 'CedarxProofs.JmpActAsm.resolveHints_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActAsm.resolveHints_canon

/-- info: 'CedarxProofs.JmpActAsm.sortOK_of_assembled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.JmpActAsm.sortOK_of_assembled
/-- info: 'CedarxProofs.ProtoStrict.varintGo_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.varintGo_bound

/-- info: 'CedarxProofs.ProtoStrict.varint_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.varint_bound

/-- info: 'CedarxProofs.ProtoStrict.rd_sBytes' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.rd_sBytes


/-- info: 'CedarxProofs.ProtoStrict.varint_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.varint_loop_complete

/-- info: 'CedarxProofs.ProtoStrict.varint_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.varint_complete

/-- info: 'CedarxProofs.ProtoStrict.tag_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.tag_some

/-- info: 'CedarxProofs.ProtoStrict.wt_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.wt_of_parts

/-- info: 'CedarxProofs.ProtoStrict.tag_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.tag_complete

/-- info: 'CedarxProofs.ProtoStrict.len_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.len_some

/-- info: 'CedarxProofs.ProtoStrict.len_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.len_bound

/-- info: 'CedarxProofs.ProtoStrict.len_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.len_complete

/-- info: 'CedarxProofs.ProtoStrict.varint_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.varint_ok

/-- info: 'CedarxProofs.ProtoStrict.sub_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.sub_some

/-- info: 'CedarxProofs.ProtoStrict.sub_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.sub_complete

/-- info: 'CedarxProofs.ProtoStrict.string_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.string_some

/-- info: 'CedarxProofs.ProtoStrict.string_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.string_complete

/-- info: 'CedarxProofs.ProtoStrict.skip_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.skip_complete


/-- info: 'CedarxProofs.ProtoStrict.slc_sBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.slc_sBytes

/-- info: 'CedarxProofs.ProtoStrict.find_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.find_loop_total

/-- info: 'CedarxProofs.ProtoStrict.push_range_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.push_range_total

/-- info: 'CedarxProofs.ProtoStrict.push_esc_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.push_esc_loop_total

/-- info: 'CedarxProofs.ProtoStrict.string_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.string_bound

/-- info: 'CedarxProofs.ProtoStrict.skip_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.skip_bound

/-- info: 'CedarxProofs.ProtoStrict.bs_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.bs_length

/-- info: 'CedarxProofs.ProtoStrict.escB_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.escB_length_le

/-- info: 'CedarxProofs.ProtoStrict.name_into_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.name_into_loop_complete

/-- info: 'CedarxProofs.ProtoStrict.name_into_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.name_into_complete


/-- info: 'CedarxProofs.ProtoStrict.uid_parts_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.uid_parts_loop_complete

/-- info: 'CedarxProofs.ProtoStrict.uidGo_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.uidGo_bound

/-- info: 'CedarxProofs.ProtoStrict.uid_parts_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.uid_parts_complete

/-- info: 'CedarxProofs.ProtoStrict.toU32_cast_usize' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.toU32_cast_usize

/-- info: 'CedarxProofs.ProtoStrict.uid_key_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.uid_key_complete


/-- info: 'CedarxProofs.ProtoStrict.lit_cast_u32' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.lit_cast_u32

/-- info: 'CedarxProofs.ProtoStrict.not_bne_varint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.not_bne_varint

/-- info: 'CedarxProofs.ProtoStrict.literal_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.literal_loop_complete

/-- info: 'CedarxProofs.ProtoStrict.literal_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.literal_complete

/-- info: 'CedarxProofs.ProtoStrict.lit_str_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.lit_str_loop_complete

/-- info: 'CedarxProofs.ProtoStrict.lit_str_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.lit_str_complete


/-- info: 'CedarxProofs.ProtoStrict.is_word_loop_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.is_word_loop_iff

/-- info: 'CedarxProofs.ProtoStrict.is_word_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.is_word_iff

/-- info: 'CedarxProofs.ProtoStrict.words_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.words_check

/-- info: 'CedarxProofs.ProtoStrict.usize_lits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.usize_lits

/-- info: 'CedarxProofs.ProtoStrict.ext_fn_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.ext_fn_complete


/-- info: 'CedarxProofs.ProtoStrict.ext_arg_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.ext_arg_loop_complete

/-- info: 'CedarxProofs.ProtoStrict.litStrGo_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.litStrGo_bound

/-- info: 'CedarxProofs.ProtoStrict.litStr_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.litStr_bound

/-- info: 'CedarxProofs.ProtoStrict.extArgGo_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.extArgGo_wf

/-- info: 'CedarxProofs.ProtoStrict.ext_arg_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.ext_arg_complete

/-- info: 'CedarxProofs.ProtoStrict.checked_add_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.checked_add_complete

/-- info: 'CedarxProofs.ProtoStrict.exists_i64' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.exists_i64

/-- info: 'CedarxProofs.ProtoStrict.pdec_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.pdec_complete

/-- info: 'CedarxProofs.ProtoStrict.pdt_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.pdt_complete

/-- info: 'CedarxProofs.ProtoStrict.pdur_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.pdur_complete

/-- info: 'CedarxProofs.ProtoStrict.pip_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.pip_complete

/-- info: 'CedarxProofs.ProtoStrict.app_end_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.app_end_complete

/-- info: 'CedarxProofs.ProtoStrict.ext_app_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.ext_app_loop_complete

/-- info: 'CedarxProofs.ProtoStrict.ext_app_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.ext_app_complete

/-- info: 'CedarxProofs.ProtoStrict.ext_both_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.ext_both_complete


/-- info: 'CedarxProofs.ProtoStrict.lt_total_u8' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.lt_total_u8

/-- info: 'CedarxProofs.ProtoStrict.bytes_lt_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.bytes_lt_loop_total

/-- info: 'CedarxProofs.ProtoStrict.bytes_lt_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.bytes_lt_total

/-- info: 'CedarxProofs.ProtoStrict.insert_field_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.insert_field_loop_total

/-- info: 'CedarxProofs.ProtoStrict.pairwise_insert_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.pairwise_insert_keys

/-- info: 'CedarxProofs.ProtoStrict.push_or_insert_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.push_or_insert_complete

/-- info: 'CedarxProofs.ProtoStrict.keysOf_insertIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.keysOf_insertIdx

/-- info: 'CedarxProofs.ProtoStrict.insert_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.insert_post

/-- info: 'CedarxProofs.ProtoStrict.insert_field_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.insert_field_complete


/-- info: 'CedarxProofs.ProtoStrict.set_value_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.set_value_loop_complete

/-- info: 'CedarxProofs.ProtoStrict.map_entry_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.map_entry_loop_complete

/-- info: 'CedarxProofs.ProtoStrict.record_value_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.record_value_loop_complete

/-- info: 'CedarxProofs.ProtoStrict.is_value_kind_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.is_value_kind_eq

/-- info: 'CedarxProofs.ProtoStrict.value_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.value_loop_complete

/-- info: 'CedarxProofs.ProtoStrict.set_value_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.set_value_complete

/-- info: 'CedarxProofs.ProtoStrict.record_value_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.record_value_complete

/-- info: 'CedarxProofs.ProtoStrict.map_entry_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.map_entry_complete

/-- info: 'CedarxProofs.ProtoStrict.value_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.value_complete

/-- info: 'CedarxProofs.ProtoStrict.val_both_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.val_both_complete



/-- info: 'Cedarx.Proto.Thm.within_refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.within_refl

/-- info: 'Cedarx.Proto.Thm.within_trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.within_trans

/-- info: 'Cedarx.Proto.Thm.within_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.within_mono

/-- info: 'Cedarx.Proto.Thm.within_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.within_swap

/-- info: 'Cedarx.Proto.Thm.partOK_of_within' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.partOK_of_within

/-- info: 'Cedarx.Proto.Thm.qpartition_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.qpartition_loop_spec

/-- info: 'Cedarx.Proto.Thm.qpartition_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.qpartition_eq

/-- info: 'Cedarx.Proto.Thm.med3_within' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.med3_within

/-- info: 'Cedarx.Proto.Thm.med3_witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.med3_witness

/-- info: 'Cedarx.Proto.Thm.qpartition_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.qpartition_spec

/-- info: 'Cedarx.Proto.Thm.sort_combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.sort_combine

/-- info: 'Cedarx.Proto.Thm.sort_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.sort_sorted

/-- info: 'Cedarx.Proto.Thm.qsort_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.qsort_sorted

/-- info: 'Cedarx.Proto.Thm.eraseReps_fold_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.eraseReps_fold_sorted

/-- info: 'Cedarx.Proto.Thm.eraseReps_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.eraseReps_sorted

/-- info: 'Cedarx.Proto.Thm.eraseRepsBy_loop_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.eraseRepsBy_loop_mem

/-- info: 'Cedarx.Proto.Thm.eraseRepsBy_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.eraseRepsBy_mem

/-- info: 'Cedarx.Proto.Thm.eraseRepsBy_loop_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.eraseRepsBy_loop_sorted

/-- info: 'Cedarx.Proto.Thm.eraseRepsBy_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.eraseRepsBy_sorted

/-- info: 'Cedarx.Proto.Thm.sortedBy_of_pairwise_gen' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.sortedBy_of_pairwise_gen

/-- info: 'Cedarx.Proto.Thm.mem_mapOfArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.mem_mapOfArray

/-- info: 'Cedarx.Proto.Thm.mapOfArray_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.mapOfArray_wf

/-- info: 'Cedarx.Proto.Thm.setOfArray_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.setOfArray_wf

/-- info: 'Cedarx.Proto.Thm.setOfArray_wf_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.setOfArray_wf_value

/-- info: 'Cedarx.Proto.Thm.setOfArray_wf_uid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.setOfArray_wf_uid

/-- info: 'Cedarx.Proto.Thm.mapOfArray_wf_uid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.mapOfArray_wf_uid

/-- info: 'CedarxProofs.ProtoEntity.load_entities_ok_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoEntity.load_entities_ok_canon

/-- info: 'CedarxProofs.ProtoEntity.canonical_of_fieldsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoEntity.canonical_of_fieldsOf

/-- info: 'CedarxProofs.ProtoLoad.load_entities_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.load_entities_canonical

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_ctx

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_decision_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_decision_ctx

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_t_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_t_ctx

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_decision_t_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_decision_t_ctx

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_checked_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_checked_ctx

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_checked_decision_ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_checked_decision_ctx

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_checked_t_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_checked_t_ctx

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_checked_decision_t_ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_checked_decision_t_ctx

/-- info: 'CedarxProofs.Pack.pack_set_loop_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Pack.pack_set_loop_sorted

/-- info: 'CedarxProofs.Pack.pack_record_loop_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Pack.pack_record_loop_sorted

/-- info: 'CedarxProofs.Pack.pack_value_in_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Pack.pack_value_in_sorted

/-- info: 'CedarxProofs.Pack.natToUInt8_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.Pack.natToUInt8_eq

/-- info: 'CedarxProofs.Pack.natToUInt64_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.Pack.natToUInt64_eq

/-- info: 'CedarxProofs.Pack.ip_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Pack.ip_exists

/-- info: 'CedarxProofs.Pack.VR.record_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Pack.VR.record_inv

/-- info: 'CedarxProofs.Pack.sortedBy_of_consec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Pack.sortedBy_of_consec

/-- info: 'CedarxProofs.Pack.vr_exists_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Pack.vr_exists_aux

/-- info: 'CedarxProofs.Pack.vr_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.Pack.vr_exists

/-- info: 'CedarxProofs.CorrectOnBytes.request_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytes.request_exists

/-- info: 'CedarxProofs.CorrectOnBytes.packStore_length'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytes.packStore_length'

/-- info: 'CedarxProofs.CorrectOnBytes.packStore_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytes.packStore_sorted

/-- info: 'CedarxProofs.CorrectOnBytes.entdata_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytes.entdata_exists

/-- info: 'CedarxProofs.CorrectOnBytes.anc_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytes.anc_exists

/-- info: 'CedarxProofs.CorrectOnBytes.forall₂_of_getElem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytes.forall₂_of_getElem

/-- info: 'CedarxProofs.CorrectOnBytes.uids_distinct'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytes.uids_distinct'

/-- info: 'CedarxProofs.CorrectOnBytes.find_mapOfArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytes.find_mapOfArray

/-- info: 'CedarxProofs.CorrectOnBytes.store_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytes.store_exists

/-- info: 'CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_packed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_packed

/-- info: 'CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_decision_packed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_decision_packed

/-- info: 'CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_t_packed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_t_packed

/-- info: 'CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_decision_t_packed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_decision_t_packed

/-- info: 'CedarxProofs.CorrectOnBytesMany.end_to_end_many_checked_packed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesMany.end_to_end_many_checked_packed

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_checked_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_checked_packed

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_checked_decision_packed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_checked_decision_packed

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_checked_t_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_checked_t_packed

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_checked_decision_t_packed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_checked_decision_t_packed

/-- info: 'CedarxProofs.ProtoRequest.map_entry_expr_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoRequest.map_entry_expr_loop_ok

/-- info: 'CedarxProofs.ProtoRequest.map_entry_expr_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoRequest.map_entry_expr_ok

/-- info: 'CedarxProofs.ProtoRequest.request_uid_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoRequest.request_uid_ok

/-- info: 'CedarxProofs.ProtoRequest.toRequest_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoRequest.toRequest_eq

/-- info: 'CedarxProofs.ProtoRequest.ctxOf_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoRequest.ctxOf_empty

/-- info: 'CedarxProofs.ProtoRequest.ctxOf_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoRequest.ctxOf_insert

/-- info: 'CedarxProofs.ProtoRequest.request_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoRequest.request_loop_ok

/-- info: 'CedarxProofs.ProtoRequest.load_request_ok_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoRequest.load_request_ok_canon

/-- info: 'CedarxProofs.ProtoRequest.load_request_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoRequest.load_request_correct

/-- info: 'CedarxProofs.ProtoRequest.load_request_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoRequest.load_request_canonical

/-- info: 'CedarxProofs.ProtoRequest.load_request_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoRequest.load_request_exists

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_checked_preq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_checked_preq

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_checked_decision_preq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_checked_decision_preq

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_checked_t_preq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_checked_t_preq

/-- info: 'CedarxProofs.ProtoLoad.end_to_end_proto_checked_decision_t_preq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.end_to_end_proto_checked_decision_t_preq

/-- info: 'CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_preq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_preq

/-- info: 'CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_decision_preq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_decision_preq

/-- info: 'CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_t_preq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_t_preq

/-- info: 'CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_decision_t_preq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesChecked.end_to_end_checked_decision_t_preq

/-- info: 'CedarxProofs.CorrectOnBytesMany.end_to_end_many_checked_preq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesMany.end_to_end_many_checked_preq

/-- info: 'Cedarx.Proto.Thm.runs_request_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.runs_request_principal

/-- info: 'Cedarx.Proto.Thm.runs_request_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.runs_request_action

/-- info: 'Cedarx.Proto.Thm.runs_request_resource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.runs_request_resource

/-- info: 'Cedarx.Proto.Thm.runs_request_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.runs_request_context

/-- info: 'Cedarx.Proto.Thm.runs_request_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.Thm.runs_request_skip

/-- info: 'Cedarx.Proto.requestMsgWith_cedarProto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.requestMsgWith_cedarProto

/-- info: 'Cedarx.Proto.requestOf_cedarProto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.requestOf_cedarProto

/-- info: 'Cedarx.Proto.request_cedarProto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.request_cedarProto

/-- info: 'Cedarx.Proto.request_eq_requestWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Proto.request_eq_requestWith

/-- info: 'CedarxProofs.ProtoStrict.uidGo_lb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.uidGo_lb

/-- info: 'CedarxProofs.ProtoStrict.uidParts_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.uidParts_bound

/-- info: 'CedarxProofs.ProtoStrict.uidKey_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.uidKey_length

/-- info: 'CedarxProofs.ProtoStrict.len_not_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.len_not_gt

/-- info: 'CedarxProofs.ProtoStrict.cast_u32_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.cast_u32_of

/-- info: 'CedarxProofs.ProtoStrict.entity_end_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.entity_end_complete

/-- info: 'CedarxProofs.ProtoStrict.tag_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.tag_pos

/-- info: 'CedarxProofs.ProtoSize.sb_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.sb_mono

/-- info: 'CedarxProofs.ProtoSize.sb_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.sb_bool

/-- info: 'CedarxProofs.ProtoSize.sb_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.sb_long

/-- info: 'CedarxProofs.ProtoSize.sb_str' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.sb_str

/-- info: 'CedarxProofs.ProtoSize.sb_uid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.sb_uid

/-- info: 'CedarxProofs.ProtoSize.sb_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.sb_ext

/-- info: 'CedarxProofs.ProtoSize.foldr_max_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.foldr_max_le

/-- info: 'CedarxProofs.ProtoSize.meas_list_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.meas_list_le

/-- info: 'CedarxProofs.ProtoSize.sb_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.sb_set

/-- info: 'CedarxProofs.ProtoSize.sb_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.sb_record

/-- info: 'CedarxProofs.ProtoSize.sum_insertIdx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.sum_insertIdx

/-- info: 'CedarxProofs.ProtoSize.push_esc_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.push_esc_size

/-- info: 'CedarxProofs.ProtoSize.name_into_loop_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.name_into_loop_size

/-- info: 'CedarxProofs.ProtoSize.uid_parts_loop_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.uid_parts_loop_size

/-- info: 'CedarxProofs.ProtoSize.uid_parts_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.uid_parts_size

/-- info: 'CedarxProofs.ProtoSize.literal_loop_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.literal_loop_size

/-- info: 'CedarxProofs.ProtoSize.literal_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.literal_size

/-- info: 'CedarxProofs.ProtoSize.map_insertIdx'' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.map_insertIdx'

/-- info: 'CedarxProofs.ProtoSize.value_loop_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.value_loop_size

/-- info: 'CedarxProofs.ProtoSize.value_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.value_size

/-- info: 'CedarxProofs.ProtoSize.set_value_loop_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.set_value_loop_size

/-- info: 'CedarxProofs.ProtoSize.set_value_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.set_value_size

/-- info: 'CedarxProofs.ProtoSize.record_value_loop_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.record_value_loop_size

/-- info: 'CedarxProofs.ProtoSize.record_value_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.record_value_size

/-- info: 'CedarxProofs.ProtoSize.map_entry_loop_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.map_entry_loop_size

/-- info: 'CedarxProofs.ProtoSize.map_entry_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoSize.map_entry_size

/-- info: 'CedarxProofs.ProtoStrict.entity_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.entity_loop_complete

/-- info: 'CedarxProofs.ProtoStrict.entity_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.entity_complete

/-- info: 'CedarxProofs.ProtoStrict.bi_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.bi_mono

/-- info: 'CedarxProofs.ProtoStrict.fb_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.fb_insert

/-- info: 'CedarxProofs.ProtoStrict.map_entry_mb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.map_entry_mb

/-- info: 'CedarxProofs.ProtoStrict.collE_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.collE_size

/-- info: 'CedarxProofs.ProtoStrict.collE_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.collE_fit

/-- info: 'CedarxProofs.ProtoStrict.entities_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.entities_loop_complete

/-- info: 'CedarxProofs.ProtoStrict.push_shifted_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.push_shifted_loop_total

/-- info: 'CedarxProofs.ProtoStrict.load_entities_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.load_entities_complete

/-- info: 'CedarxProofs.ProtoStrict.collR_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.collR_size

/-- info: 'CedarxProofs.ProtoStrict.reqFits_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.reqFits_of

/-- info: 'CedarxProofs.ProtoStrict.pack_uid_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.pack_uid_total

/-- info: 'CedarxProofs.ProtoStrict.request_uid_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.request_uid_complete

/-- info: 'CedarxProofs.ProtoStrict.request_end_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.request_end_complete

/-- info: 'CedarxProofs.ProtoStrict.request_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.request_loop_complete

/-- info: 'CedarxProofs.ProtoStrict.load_request_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoStrict.load_request_complete

/-- info: 'CedarxProofs.ProtoLoad.gv_of_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.gv_of_ends

/-- info: 'CedarxProofs.ProtoLoad.validOff_of_kcat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.validOff_of_kcat

/-- info: 'CedarxProofs.ProtoLoad.load_entities_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.load_entities_valid

/-- info: 'CedarxProofs.ProtoLoad.load_entities_ok_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.load_entities_ok_parse

/-- info: 'CedarxProofs.ProtoLoad.load_entities_krel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.load_entities_krel

/-- info: 'CedarxProofs.ProtoLoad.load_entities_build_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.ProtoLoad.load_entities_build_complete

/-! ### The schema's actions as a fallback of a store (`WithActions.lean`) and the generic end-to-end theorems -/

/-- info: 'CedarxProofs.WithActions.ukb_inj_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.ukb_inj_short

/-- info: 'CedarxProofs.WithActions.key_in_uids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.key_in_uids

/-- info: 'CedarxProofs.WithActions.find_action_sorted_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.find_action_sorted_loop_total

/-- info: 'CedarxProofs.WithActions.find_action_sorted_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.find_action_sorted_total

/-- info: 'CedarxProofs.WithActions.acts_find_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.acts_find_at

/-- info: 'CedarxProofs.WithActions.acts_find_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.acts_find_none

/-- info: 'CedarxProofs.WithActions.uid_ty_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.uid_ty_lt

/-- info: 'CedarxProofs.WithActions.wa_attrs_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.wa_attrs_inner

/-- info: 'CedarxProofs.WithActions.wa_tags_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.wa_tags_inner

/-- info: 'CedarxProofs.WithActions.wa_anc_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.wa_anc_inner

/-- info: 'CedarxProofs.WithActions.wa_attrs_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.wa_attrs_table

/-- info: 'CedarxProofs.WithActions.wa_tags_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.wa_tags_table

/-- info: 'CedarxProofs.WithActions.wa_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.wa_large

/-- info: 'CedarxProofs.WithActions.withActions_storeR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.withActions_storeR

/-- info: 'CedarxProofs.WithActions.vr_empty_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.vr_empty_record

/-- info: 'CedarxProofs.WithActions.decode_schema_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.decode_schema_full

/-- info: 'CedarxProofs.WithActions.waI_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.waI_large

/-- info: 'CedarxProofs.WithActions.indexEI_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.indexEI_large

/-- info: 'CedarxProofs.WithActions.end_to_end_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.end_to_end_on

/-- info: 'CedarxProofs.WithActions.end_to_end_decision_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.end_to_end_decision_on

/-- info: 'CedarxProofs.WithActions.end_to_end_t_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.end_to_end_t_on

/-- info: 'CedarxProofs.WithActions.end_to_end_decision_t_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.WithActions.end_to_end_decision_t_on

/-- info: 'CedarxProofs.SchemaDecode.decode_schema_enc_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaDecode.decode_schema_enc_order

/-- info: 'CedarxProofs.SchemaDecode.witems_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.SchemaDecode.witems_mem

/-- info: 'CedarxProofs.SchemaDecode.wlist_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaDecode.wlist_mem

/-- info: 'CedarxProofs.SchemaDecode.encodeSchema_anc_eid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaDecode.encodeSchema_anc_eid

/-- info: 'CedarxProofs.LinksEnd.linkFacts_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.LinksEnd.linkFacts_on

/-- info: 'CedarxProofs.LinksEnd.linkStatuses_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.LinksEnd.linkStatuses_on

/-- info: 'CedarxProofs.CorrectOnBytesMany.partRun_of_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesMany.partRun_of_on

/-- info: 'CedarxProofs.CorrectOnBytesMany.end_to_end_many_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesMany.end_to_end_many_on

/-- info: 'CedarxProofs.SliceEnd.progRun_sliced_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.progRun_sliced_on

/-- info: 'CedarxProofs.SliceEnd.end_to_end_sliced_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SliceEnd.end_to_end_sliced_on

/-- info: 'CedarxProofs.CorrectOnBytesChecked.checked_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesChecked.checked_env

/-- info: 'CedarxProofs.CorrectOnBytesChecked.checked_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.CorrectOnBytesChecked.checked_facts

/-! ### The closed store check (`StoreCheck.lean`) -/

/-- info: 'CedarxProofs.SchemaCheck.set_eq_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.SchemaCheck.set_eq_of_mem

/-- info: 'CedarxProofs.StoreCheck.forall₂_mem_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.forall₂_mem_right

/-- info: 'CedarxProofs.StoreCheck.env_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.env_wf

/-- info: 'CedarxProofs.StoreCheck.act_anc_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.act_anc_act

/-- info: 'CedarxProofs.StoreCheck.act_anc_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.act_anc_trans

/-- info: 'CedarxProofs.StoreCheck.entityData_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.entityData_eq

/-- info: 'CedarxProofs.StoreCheck.ets_anc_ty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.ets_anc_ty

/-- info: 'CedarxProofs.StoreCheck.act_no_ets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.act_no_ets

/-- info: 'CedarxProofs.StoreCheck.check_ets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_ets

/-- info: 'CedarxProofs.StoreCheck.check_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_act

/-- info: 'CedarxProofs.StoreCheck.mk_map_find?' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.mk_map_find?

/-- info: 'CedarxProofs.StoreCheck.closeActions_find?' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.closeActions_find?

/-- info: 'CedarxProofs.StoreCheck.closeActions_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.closeActions_wf

/-- info: 'CedarxProofs.StoreCheck.closeFn_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.closeFn_off

/-- info: 'CedarxProofs.StoreCheck.closeFn_attrs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.closeFn_attrs

/-- info: 'CedarxProofs.StoreCheck.closeFn_tags' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.closeFn_tags

/-- info: 'CedarxProofs.StoreCheck.closeFn_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.closeFn_mem

/-- info: 'CedarxProofs.StoreCheck.closeAnc_of_find?' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.closeAnc_of_find?

/-- info: 'CedarxProofs.StoreCheck.checkEntity_closeFn_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.checkEntity_closeFn_act

/-- info: 'CedarxProofs.StoreCheck.closeFn_act_of_checkEntity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.closeFn_act_of_checkEntity

/-- info: 'CedarxProofs.StoreCheck.dropActions_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.dropActions_wf

/-- info: 'CedarxProofs.StoreCheck.dropActions_find?' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.dropActions_find?

/-- info: 'CedarxProofs.StoreCheck.insertActions_dropActions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.insertActions_dropActions

/-- info: 'CedarxProofs.StoreCheck.room_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.room_false

/-- info: 'CedarxProofs.StoreCheck.pack_empty_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.pack_empty_total

/-- info: 'CedarxProofs.StoreCheck.storeR_of_sem_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.storeR_of_sem_at

/-- info: 'CedarxProofs.StoreCheck.forall₂_of_getElem' does not depend on any axioms -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.forall₂_of_getElem

/-- info: 'CedarxProofs.StoreCheck.entAt_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.entAt_congr

/-- info: 'CedarxProofs.StoreCheck.has_ancestor_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.has_ancestor_loop_total

/-- info: 'CedarxProofs.StoreCheck.ancestors_in_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.ancestors_in_loop_total

/-- info: 'CedarxProofs.StoreCheck.ancestors_cover_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.ancestors_cover_loop_total

/-- info: 'CedarxProofs.StoreCheck.action_has_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.action_has_ok

/-- info: 'CedarxProofs.StoreCheck.action_has_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.action_has_total

/-- info: 'CedarxProofs.StoreCheck.action_has_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.action_has_true

/-- info: 'CedarxProofs.StoreCheck.parent_has_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.parent_has_loop_ok

/-- info: 'CedarxProofs.StoreCheck.parent_has_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.parent_has_loop_total

/-- info: 'CedarxProofs.StoreCheck.parent_has_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.parent_has_loop_true

/-- info: 'CedarxProofs.StoreCheck.ancestors_cover_closed_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.ancestors_cover_closed_loop_ok

/-- info: 'CedarxProofs.StoreCheck.ancestors_cover_closed_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.ancestors_cover_closed_loop_true

/-- info: 'CedarxProofs.StoreCheck.ancestors_cover_closed_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.ancestors_cover_closed_loop_total

/-- info: 'CedarxProofs.StoreCheck.entries_closed_ok_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.entries_closed_ok_loop_ok

/-- info: 'CedarxProofs.StoreCheck.entries_closed_ok_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.entries_closed_ok_loop_true

/-- info: 'CedarxProofs.StoreCheck.entries_closed_ok_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.entries_closed_ok_loop_total

/-- info: 'CedarxProofs.StoreCheck.spec_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.spec_true

/-- info: 'CedarxProofs.StoreCheck.check_set_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_set_loop_total

/-- info: 'CedarxProofs.StoreCheck.check_set_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_set_total

/-- info: 'CedarxProofs.StoreCheck.find_field_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.find_field_loop_total

/-- info: 'CedarxProofs.StoreCheck.find_field_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.find_field_total

/-- info: 'CedarxProofs.StoreCheck.check_fields_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_fields_loop_total

/-- info: 'CedarxProofs.StoreCheck.check_required_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_required_loop_total

/-- info: 'CedarxProofs.StoreCheck.check_value_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_value_total

/-- info: 'CedarxProofs.StoreCheck.find_entry_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.find_entry_loop_total

/-- info: 'CedarxProofs.StoreCheck.key_any_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.key_any_loop_total

/-- info: 'CedarxProofs.StoreCheck.ancestors_ok_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.ancestors_ok_loop_total

/-- info: 'CedarxProofs.StoreCheck.tags_ok_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.tags_ok_loop_total

/-- info: 'CedarxProofs.StoreCheck.check_entity_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_entity_total

/-- info: 'CedarxProofs.StoreCheck.action_closed_sound_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.action_closed_sound_at

/-- info: 'CedarxProofs.StoreCheck.action_closed_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.action_closed_true

/-- info: 'CedarxProofs.StoreCheck.action_closed_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.action_closed_total

/-- info: 'CedarxProofs.StoreCheck.checkEntity_closeFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.checkEntity_closeFn

/-- info: 'CedarxProofs.StoreCheck.entry_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.entry_facts

/-- info: 'CedarxProofs.StoreCheck.check_entity_closed_sound_of_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_entity_closed_sound_of_canonical

/-- info: 'CedarxProofs.StoreCheck.check_entity_closed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_entity_closed_sound

/-- info: 'CedarxProofs.StoreCheck.check_entity_closed_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_entity_closed_complete

/-- info: 'CedarxProofs.StoreCheck.check_entity_closed_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_entity_closed_total

/-- info: 'CedarxProofs.StoreCheck.check_entities_closed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_entities_closed_sound

/-- info: 'CedarxProofs.StoreCheck.check_entities_closed_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_entities_closed_complete

/-- info: 'CedarxProofs.StoreCheck.check_entities_closed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_entities_closed_iff

/-- info: 'CedarxProofs.StoreCheck.check_entities_closed_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_entities_closed_total

/-- info: 'CedarxProofs.StoreCheck.getD_set_bool' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.getD_set_bool

/-- info: 'CedarxProofs.StoreCheck.idx_mut_usize_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.idx_mut_usize_of

/-- info: 'CedarxProofs.StoreCheck.drop_actions_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.drop_actions_loop_spec

/-- info: 'CedarxProofs.StoreCheck.ixOK_has_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.ixOK_has_data

/-- info: 'CedarxProofs.StoreCheck.drop_actions_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.drop_actions_sem

/-- info: 'CedarxProofs.StoreCheck.drop_actions_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.drop_actions_total

/-- info: 'CedarxProofs.StoreCheck.pack_empty_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.pack_empty_facts

/-- info: 'CedarxProofs.StoreCheck.check_store_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_store_run

/-- info: 'CedarxProofs.StoreCheck.store_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.store_facts

/-- info: 'CedarxProofs.StoreCheck.check_store_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_store_sound

/-- info: 'CedarxProofs.StoreCheck.check_store_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_store_total

/-- info: 'CedarxProofs.StoreCheck.check_store_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarxProofs.StoreCheck.check_store_complete
