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
  KernelProofs.Axioms — the axioms of the end-to-end theorems of `EndToEnd`,
  `CheckedEndToEnd`, `ProtoLoad` (with the `_t` variants), `ManyEndToEnd`, `SliceEnd` and `SliceDecision`, and of
  the kernel lemmas they compose, checked when the library is built: `#guard_msgs` fails
  the build if one of them depends on an axiom other than `propext`, `Classical.choice`
  and `Quot.sound` (`sorryAx` from a `sorry`, `Lean.ofReduceBool` from `native_decide`,
  or a new `axiom`).
-/
import KernelProofs.EndToEnd
import KernelProofs.WithActions
import KernelProofs.IndexReach
import KernelProofs.ParentActions
import KernelProofs.JmpAct
import KernelProofs.Artifact
import KernelProofs.IndexBuild
import KernelProofs.IndexItems
import KernelProofs.IndexFirst
import KernelProofs.IndexSort
import KernelProofs.IndexDedup
import KernelProofs.IndexClosure
import KernelProofs.IndexFlat
import KernelProofs.IndexCheck
import KernelProofs.IndexKeyIndex
import KernelProofs.IndexChecks
import KernelProofs.IndexBuildComplete
import KernelProofs.Authz
import KernelProofs.ProgRun
import KernelProofs.PackExists
import KernelProofs.ProtoWire
import KernelProofs.ProtoName
import KernelProofs.ProtoValue
import KernelProofs.ProtoLoad
import KernelProofs.ProtoRequest
import CedarxProto.Agree
import KernelProofs.CheckedEndToEnd
import KernelProofs.SchemaComplete
import KernelProofs.PackComplete
import KernelProofs.Index
import KernelProofs.IndexClosureFit
import KernelProofs.IndexAncSum
import KernelProofs.LinksDecode
import KernelProofs.LinksRun
-- BEGIN decode imports
import KernelProofs.HeightsComplete
import KernelProofs.HeightsBlk
import KernelProofs.HeightsCompile
import KernelProofs.HeightsAsm
import KernelProofs.HeightsGen
import KernelProofs.HeightsReloc
import KernelProofs.HeightsVerify
import KernelProofs.HeightsFinal
import KernelProofs.HeightsArity
import KernelProofs.HeightsArityCode
import KernelProofs.HeightsDischarge
import KernelProofs.DecodeComplete
import KernelProofs.DecodeProgComplete
import KernelProofs.ArtifactComplete
-- END decode imports
import KernelProofs.Many
import KernelProofs.ManyEndToEnd
import KernelProofs.OverlayAgree
import KernelProofs.SliceEnd
import KernelProofs.SliceDecision
import KernelProofs.ProtoStrict
import KernelProofs.ProtoStrictWire
import KernelProofs.ProtoStrictName
import KernelProofs.ProtoStrictUid
import KernelProofs.ProtoStrictExt
import KernelProofs.ProtoStrictExtApp
import KernelProofs.ProtoStrictVal
import KernelProofs.ProtoStrictAgree
import KernelProofs.ProtoStrictRec
import KernelProofs.ProtoStrictValue
import KernelProofs.ProtoPackSize
import KernelProofs.ProtoStrictEnt
import KernelProofs.ProtoStrictReq
import KernelProofs.ProtoLoadValid

/-- info: 'KernelProofs.EndToEnd.end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.EndToEnd.end_to_end

/-- info: 'KernelProofs.EndToEnd.end_to_end_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.EndToEnd.end_to_end_decision

/-- info: 'KernelProofs.JmpAct.stepSim_jmpAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpAct.stepSim_jmpAct

/-- info: 'KernelProofs.JmpAct.stepSim_jmpUid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpAct.stepSim_jmpUid

/-- info: 'KernelProofs.Artifact.decode_policy_set_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Artifact.decode_policy_set_correct

/-- info: 'KernelProofs.IndexBuild.storeR_of_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.storeR_of_build

/-- info: 'KernelProofs.Authz.is_authorized_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Authz.is_authorized_correct

/-- info: 'KernelProofs.Authz.is_authorized_correct_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Authz.is_authorized_correct_f

/-- info: 'KernelProofs.Authz.decide_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Authz.decide_correct

/-- info: 'KernelProofs.ProgRun.exec_prog_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProgRun.exec_prog_correct

/-- info: 'KernelProofs.ProgRun.exec_prog_f_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProgRun.exec_prog_f_correct

/-- info: 'KernelProofs.exec_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.exec_correct

/-- info: 'KernelProofs.ProtoWire.varint_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoWire.varint_spec

/-- info: 'KernelProofs.ProtoWire.tag_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoWire.tag_spec

/-- info: 'KernelProofs.ProtoWire.len_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoWire.len_spec

/-- info: 'KernelProofs.ProtoWire.sub_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoWire.sub_spec

/-- info: 'KernelProofs.ProtoWire.skip_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoWire.skip_spec

/-- info: 'KernelProofs.ProtoUtf8.string_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoUtf8.string_ok

/-- info: 'KernelProofs.ProtoName.name_into_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoName.name_into_ok

/-- info: 'KernelProofs.ProtoName.uid_key_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoName.uid_key_ok

/-- info: 'KernelProofs.ProtoValue.literal_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoValue.literal_loop_ok

/-- info: 'KernelProofs.ProtoExpr.ext_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoExpr.ext_agree

/-- info: 'KernelProofs.ProtoExpr.ext_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoExpr.ext_complete

/-- info: 'KernelProofs.ProtoExpr.ext_app_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoExpr.ext_app_ok

/-- info: 'KernelProofs.ProtoValues.value_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoValues.value_ok

/-- info: 'KernelProofs.ProtoValues.map_entry_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoValues.map_entry_ok

/-- info: 'KernelProofs.ProtoEntity.load_entities_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoEntity.load_entities_ok

/-- info: 'KernelProofs.ProtoLoad.load_entities_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.load_entities_correct

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_decision

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_decision

/-- info: 'KernelProofs.CheckedEndToEnd.decode_schema_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.decode_schema_correct

/-- info: 'KernelProofs.CheckedEndToEnd.decode_schema_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.decode_schema_complete

/-- info: 'KernelProofs.SchemaCheck.EidsR.spans' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.SchemaCheck.EidsR.spans

/-- info: 'KernelProofs.SchemaCheck.eid_in_sorted_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaCheck.eid_in_sorted_loop_ok

/-- info: 'KernelProofs.SchemaCheck.eid_cmp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaCheck.eid_cmp_spec

/-- info: 'KernelProofs.SchemaCheck.eid_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaCheck.eid_bytes

/-- info: 'KernelProofs.SchemaComplete.eid_in_sorted_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaComplete.eid_in_sorted_loop_total

/-- info: 'KernelProofs.SchemaComplete.eid_in_sorted_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaComplete.eid_in_sorted_loop_true

/-- info: 'KernelProofs.SchemaDecode.pairwise_iff_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaDecode.pairwise_iff_succ

/-- info: 'KernelProofs.SchemaDecode.eids_sorted_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaDecode.eids_sorted_loop_spec

/-- info: 'KernelProofs.CheckedEndToEnd.eidsR_not_unsorted' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.eidsR_not_unsorted

/-- info: 'KernelProofs.CheckedEndToEnd.decode_schema_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.decode_schema_sorted

/-- info: 'KernelProofs.SchemaDecode.decode_schema_enc_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaDecode.decode_schema_enc_complete

/-- info: 'KernelProofs.SchemaCheck.check_request_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaCheck.check_request_sound

/-- info: 'KernelProofs.SchemaCheck.check_entities_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaCheck.check_entities_sound

/-- info: 'KernelProofs.SchemaCheck.check_value_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaCheck.check_value_sound

/-- info: 'KernelProofs.SchemaComplete.check_value_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaComplete.check_value_complete

/-- info: 'KernelProofs.SchemaComplete.check_request_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaComplete.check_request_complete

/-- info: 'KernelProofs.SchemaComplete.check_entity_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaComplete.check_entity_complete

/-- info: 'KernelProofs.SchemaComplete.check_entities_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaComplete.check_entities_complete

/-- info: 'KernelProofs.SchemaComplete.build_index_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaComplete.build_index_keys

/-- info: 'KernelProofs.SchemaComplete.check_request_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaComplete.check_request_iff

/-- info: 'KernelProofs.SchemaComplete.check_request_iff_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaComplete.check_request_iff_validate

/-- info: 'KernelProofs.SchemaComplete.check_entities_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaComplete.check_entities_iff

/-- info: 'KernelProofs.SchemaComplete.check_entities_iff_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaComplete.check_entities_iff_env

/-- info: 'KernelProofs.SchemaCheck.find_action_sorted_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaCheck.find_action_sorted_loop_ok

/-- info: 'KernelProofs.SchemaCheck.find_action_sorted_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaCheck.find_action_sorted_ok

/-- info: 'KernelProofs.SchemaCheck.acts_distinct_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaCheck.acts_distinct_env

/-- info: 'KernelProofs.SchemaCheck.env_of_checkRequest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaCheck.env_of_checkRequest

/-- info: 'KernelProofs.SchemaComplete.find_action_sorted_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaComplete.find_action_sorted_loop_true

/-- info: 'KernelProofs.SchemaComplete.find_action_sorted_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaComplete.find_action_sorted_true

/-- info: 'KernelProofs.Index.entity_hint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Index.entity_hint_eq

/-- info: 'KernelProofs.EndToEnd.end_to_end_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.EndToEnd.end_to_end_t

/-- info: 'KernelProofs.EndToEnd.end_to_end_decision_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.EndToEnd.end_to_end_decision_t

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_t

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_t

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_t

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_decision_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_decision_t

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_decision

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_t

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_t

/-- info: 'KernelProofs.LinksDecode.decode_policy_set_correct_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.LinksDecode.decode_policy_set_correct_t

/-- info: 'KernelProofs.Links.link_holds_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Links.link_holds_spec

/-- info: 'KernelProofs.Links.link_statuses_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Links.link_statuses_spec

/-- info: 'KernelProofs.LinksIndex.uid_eq_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.LinksIndex.uid_eq_hash

/-- info: 'KernelProofs.LinksIndex.link_index_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.LinksIndex.link_index_spec

/-- info: 'KernelProofs.LinksIndex.holds_in_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.LinksIndex.holds_in_index

/-- info: 'KernelProofs.Links.sat_in_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Links.sat_in_spec

/-- info: 'KernelProofs.Links.any_link_sat_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Links.any_link_sat_spec

/-- info: 'KernelProofs.Links.is_authorized_run_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Links.is_authorized_run_t

/-- info: 'KernelProofs.Links.decide_correct_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Links.decide_correct_t

/-- info: 'KernelProofs.Many.is_authorized_many_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Many.is_authorized_many_run

/-- info: 'KernelProofs.ManyEndToEnd.partRun_of_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ManyEndToEnd.partRun_of_from

/-- info: 'KernelProofs.ManyEndToEnd.end_to_end_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ManyEndToEnd.end_to_end_many

/-- info: 'KernelProofs.ManyEndToEnd.end_to_end_many_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ManyEndToEnd.end_to_end_many_union

/-- info: 'KernelProofs.ManyEndToEnd.end_to_end_many_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ManyEndToEnd.end_to_end_many_checked

/-- info: 'KernelProofs.LinksEnd.progRunG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.LinksEnd.progRunG

/-- info: 'KernelProofs.Overlay.ov_find_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.ov_find_spec

/-- info: 'KernelProofs.Overlay.ov_is_ancestor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.ov_is_ancestor_spec

/-- info: 'KernelProofs.Overlay.fe_shape_ok_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.fe_shape_ok_spec

/-- info: 'KernelProofs.Overlay.validate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.validate_spec

/-- info: 'KernelProofs.Overlay.close_direct_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.close_direct_loop_spec

/-- info: 'KernelProofs.Overlay.close_one_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.close_one_spec

/-- info: 'KernelProofs.SchemaCheck.check_entity_sound_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaCheck.check_entity_sound_at

/-- info: 'KernelProofs.Overlay.prepare_overlay_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.prepare_overlay_facts

/-- info: 'KernelProofs.Overlay.prepare_overlay_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.prepare_overlay_spec

/-- info: 'KernelProofs.Overlay.overlay_transitive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.overlay_transitive

/-- info: 'KernelProofs.Overlay.reqR_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.reqR_extend

/-- info: 'KernelProofs.Overlay.overlaid_storeR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.overlaid_storeR

/-- info: 'KernelProofs.Overlay.end_to_end_overlay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.end_to_end_overlay

/-- info: 'KernelProofs.Overlay.end_to_end_overlay_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.end_to_end_overlay_decision

/-- info: 'KernelProofs.Overlay.check_overlay_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.check_overlay_sound

/-- info: 'KernelProofs.Overlay.checkEntities_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.checkEntities_union

/-- info: 'KernelProofs.Overlay.end_to_end_overlay_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.end_to_end_overlay_checked

/-- info: 'KernelProofs.Overlay.end_to_end_overlay_checked_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.end_to_end_overlay_checked_decision

/-- info: 'KernelProofs.Overlay.overlay_agrees_with_rebuild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.overlay_agrees_with_rebuild

/-- info: 'KernelProofs.Overlay.overlay_agrees_with_rebuild_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.overlay_agrees_with_rebuild_decision

/-- info: 'KernelProofs.Overlay.end_to_end_overlay_proto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.end_to_end_overlay_proto

/-- info: 'KernelProofs.Overlay.end_to_end_overlay_proto_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.end_to_end_overlay_proto_decision

/-- info: 'KernelProofs.Overlay.end_to_end_overlay_checked_proto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.end_to_end_overlay_checked_proto

/-- info: 'KernelProofs.Overlay.end_to_end_overlay_checked_decision_proto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.end_to_end_overlay_checked_decision_proto

-- Slicing to fixed request variables (experimental, `SLICING_DESIGN.md` §7.3).

/-- info: 'KernelProofs.SliceAbs.rewrite_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceAbs.rewrite_sim

/-- info: 'KernelProofs.SliceAbs.compact_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceAbs.compact_sim

/-- info: 'KernelProofs.SliceRust.slice_program_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceRust.slice_program_facts

/-- info: 'KernelProofs.SliceLink.slice_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceLink.slice_run

/-- info: 'KernelProofs.SliceEnd.isAuthorized_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.isAuthorized_drop

/-- info: 'KernelProofs.SliceEnd.end_to_end_sliced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.end_to_end_sliced

/-- info: 'KernelProofs.SliceEnd.end_to_end_sliced_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.end_to_end_sliced_checked

/-- info: 'KernelProofs.SliceEnd.end_to_end_sliced_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.end_to_end_sliced_t

/-- info: 'KernelProofs.SliceEnd.slice_matches_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.slice_matches_sound

/-- info: 'KernelProofs.SliceEnd.slice_matches_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.slice_matches_complete

/-- info: 'KernelProofs.SliceEnd.slice_hier_matches_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.slice_hier_matches_sound
/-- info: 'KernelProofs.SliceEnd.pins_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.pins_nodup
/-- info: 'KernelProofs.SliceEnd.pinned_in_loop_ps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.pinned_in_loop_ps
/-- info: 'KernelProofs.SliceEnd.ancestorsOrEmpty_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.ancestorsOrEmpty_congr
/-- info: 'KernelProofs.SliceEnd.action_ancestors_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.action_ancestors_nodup
/-- info: 'KernelProofs.SliceEnd.var_hier_matches_ps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.var_hier_matches_ps
/-- info: 'KernelProofs.SliceEnd.checked_hier_matches_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.checked_hier_matches_zero
/-- info: 'KernelProofs.SliceEnd.checked_hier_matches_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.checked_hier_matches_sound
/-- info: 'KernelProofs.SliceEnd.checked_hier_matches_sound_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.checked_hier_matches_sound_sem
/-- info: 'KernelProofs.SliceEnd.index_ok'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.index_ok'
/-- info: 'KernelProofs.SliceEnd.ancs_have_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.ancs_have_loop_true
/-- info: 'KernelProofs.SliceEnd.pinned_in_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.pinned_in_loop_true
/-- info: 'KernelProofs.SliceEnd.build_index_runKeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.build_index_runKeys
/-- info: 'KernelProofs.SliceEnd.build_index_runKeys_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.build_index_runKeys_of_rel
/-- info: 'KernelProofs.SliceEnd.run_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.run_count
/-- info: 'KernelProofs.SliceEnd.var_is_uid_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.var_is_uid_true
/-- info: 'KernelProofs.SliceEnd.pin_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.pin_keys
/-- info: 'KernelProofs.SliceEnd.hier_var_matches_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.hier_var_matches_complete
/-- info: 'KernelProofs.SliceEnd.var_hier_matches_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.var_hier_matches_complete
/-- info: 'KernelProofs.SliceEnd.checked_hier_matches_of_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.checked_hier_matches_of_true
/-- info: 'KernelProofs.SliceEnd.checked_hier_matches_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.checked_hier_matches_complete
/-- info: 'KernelProofs.SliceEnd.checked_hier_matches_complete_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.checked_hier_matches_complete_build

/-- info: 'KernelProofs.SliceDecision.end_to_end_sliced_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceDecision.end_to_end_sliced_decision

/-- info: 'KernelProofs.loadProg_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.loadProg_correct

/-- info: 'KernelProofs.Pack.pack_value_in_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Pack.pack_value_in_complete

/-- info: 'KernelProofs.Pack.pack_set_in_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Pack.pack_set_in_complete

/-- info: 'KernelProofs.Pack.pack_record_in_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Pack.pack_record_in_complete

/-- info: 'KernelProofs.Pack.pack_value_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Pack.pack_value_complete

/-- info: 'KernelProofs.Pack.pack_record_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Pack.pack_record_complete

/-- info: 'KernelProofs.Pack.pack_uid_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Pack.pack_uid_complete

/-- info: 'KernelProofs.Pack.pack_str_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Pack.pack_str_complete

/-- info: 'KernelProofs.IndexBuild.build_index_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.build_index_sem

-- BEGIN decode completeness
/-- info: 'KernelProofs.Heights.join_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Heights.join_ok

/-- info: 'KernelProofs.Heights.join_table_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Heights.join_table_loop_ok

/-- info: 'KernelProofs.Heights.join_extra_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Heights.join_extra_ok

/-- info: 'KernelProofs.Heights.mkrec_ok_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Heights.mkrec_ok_loop_ok

/-- info: 'KernelProofs.Heights.mkrec_ok_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Heights.mkrec_ok_ok

/-- info: 'KernelProofs.Heights.pre_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Heights.pre_ok

/-- info: 'KernelProofs.Heights.effN_net' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Heights.effN_net

/-- info: 'KernelProofs.Heights.icons_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Heights.icons_next

/-- info: 'KernelProofs.Heights.Chg.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.Heights.Chg.refl

/-- info: 'KernelProofs.Heights.Chg.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.Heights.Chg.trans

/-- info: 'KernelProofs.Heights.Chg.mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.Heights.Chg.mono

/-- info: 'KernelProofs.Heights.join_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Heights.join_agree

/-- info: 'KernelProofs.Heights.body_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Heights.body_ok

/-- info: 'KernelProofs.Heights.icons_skip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Heights.icons_skip

/-- info: 'KernelProofs.Heights.heights_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Heights.heights_loop_ok

/-- info: 'KernelProofs.Heights.verify_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Heights.verify_complete

/-- info: 'KernelProofs.HBlk.Straight.fall' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Straight.fall

/-- info: 'KernelProofs.HBlk.HOk_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.HOk_append

/-- info: 'KernelProofs.HBlk.HOk.congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HBlk.HOk.congr

/-- info: 'KernelProofs.HBlk.Closed.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Closed.append

/-- info: 'KernelProofs.HBlk.Closed.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Closed.mono

/-- info: 'KernelProofs.HBlk.Closed.absorb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Closed.absorb

/-- info: 'KernelProofs.HBlk.Closed.nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Closed.nil

/-- info: 'KernelProofs.HBlk.Closed.single' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Closed.single

/-- info: 'KernelProofs.HBlk.Hw.ofNone' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Hw.ofNone

/-- info: 'KernelProofs.HBlk.HwC.ofNone' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HBlk.HwC.ofNone

/-- info: 'KernelProofs.HBlk.Hw.nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Hw.nil

/-- info: 'KernelProofs.HBlk.Hw.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Hw.seq

/-- info: 'KernelProofs.HBlk.Hw.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Hw.step

/-- info: 'KernelProofs.HBlk.Hw.term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Hw.term

/-- info: 'KernelProofs.HBlk.HwC.jmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.HwC.jmp

/-- info: 'KernelProofs.HBlk.HwC.jmpO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.HwC.jmpO

/-- info: 'KernelProofs.HBlk.HwC.jf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.HwC.jf

/-- info: 'KernelProofs.HBlk.HwC.jt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.HwC.jt

/-- info: 'KernelProofs.HBlk.Hw.toC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Hw.toC

/-- info: 'KernelProofs.HBlk.HwC.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.HwC.seq

/-- info: 'KernelProofs.HBlk.HwC.seq_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.HwC.seq_end

/-- info: 'KernelProofs.HBlk.Hw.join_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Hw.join_end

/-- info: 'KernelProofs.HBlk.branchCode_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.branchCode_length

/-- info: 'KernelProofs.HBlk.Closed.branch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Closed.branch

/-- info: 'KernelProofs.HBlk.Hw.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Hw.branch

/-- info: 'KernelProofs.HBlk.Hw.jmpNext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Hw.jmpNext

/-- info: 'KernelProofs.HBlk.or_comm_compat' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HBlk.or_comm_compat

/-- info: 'KernelProofs.HBlk.Hw.branchNil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Hw.branchNil

/-- info: 'KernelProofs.HBlk.Hw.branchAny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Hw.branchAny

/-- info: 'KernelProofs.HBlk.Hw.jfNext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.Hw.jfNext

/-- info: 'KernelProofs.HBlk.HwC.tryBeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HBlk.HwC.tryBeg

/-- info: 'KernelProofs.HCompile.CtxOk.shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.CtxOk.shift

/-- info: 'KernelProofs.HCompile.CtxOk.cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.CtxOk.cons

/-- info: 'KernelProofs.HCompile.CtxOk.lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.CtxOk.lookup

/-- info: 'KernelProofs.HCompile.fill_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HCompile.fill_length

/-- info: 'KernelProofs.HCompile.EH.opt' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HCompile.EH.opt

/-- info: 'KernelProofs.HCompile.EH.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.EH.push

/-- info: 'KernelProofs.HCompile.EH.raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.EH.raise

/-- info: 'KernelProofs.HCompile.EH.unary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.EH.unary

/-- info: 'KernelProofs.HCompile.EH.pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.EH.pair

/-- info: 'KernelProofs.HCompile.EH.binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.EH.binary

/-- info: 'KernelProofs.HCompile.CondHw.leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.CondHw.leaf

/-- info: 'KernelProofs.HCompile.compat_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HCompile.compat_of

/-- info: 'KernelProofs.HCompile.or_opt' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HCompile.or_opt

/-- info: 'KernelProofs.HCompile.compat_of'' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HCompile.compat_of'

/-- info: 'KernelProofs.HCompile.CondHw.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.CondHw.append

/-- info: 'KernelProofs.HCompile.CondHw.appendEnd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.CondHw.appendEnd

/-- info: 'KernelProofs.HCompile.EH.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.EH.branch

/-- info: 'KernelProofs.HCompile.ArityOkL.mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HCompile.ArityOkL.mem

/-- info: 'KernelProofs.HCompile.ArityOkR.mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HCompile.ArityOkR.mem

/-- info: 'KernelProofs.HCompile.ArityOkR.snd' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.HCompile.ArityOkR.snd

/-- info: 'KernelProofs.HCompile.ArityOk.leftPath' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HCompile.ArityOk.leftPath

/-- info: 'KernelProofs.HCompile.extOps_eff' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HCompile.extOps_eff

/-- info: 'KernelProofs.HCompile.unaryOp_eff' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HCompile.unaryOp_eff

/-- info: 'KernelProofs.HCompile.binaryOp_eff' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HCompile.binaryOp_eff

/-- info: 'KernelProofs.HCompile.EH.listOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.EH.listOp

/-- info: 'KernelProofs.HCompile.compileListL_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.compileListL_hw

/-- info: 'KernelProofs.HCompile.compileAtL_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.compileAtL_hw

/-- info: 'KernelProofs.HCompile.condAtL_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.condAtL_hw

/-- info: 'KernelProofs.HCompile.bindThenL_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.bindThenL_hw

/-- info: 'KernelProofs.HCompile.nodeL_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HCompile.nodeL_hw

/-- info: 'KernelProofs.HAsm.AsmHw.ofNone' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HAsm.AsmHw.ofNone

/-- info: 'KernelProofs.HAsm.Cht.setRes_inv' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.HAsm.Cht.setRes_inv

/-- info: 'KernelProofs.HAsm.Cht.seq_inv' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.HAsm.Cht.seq_inv

/-- info: 'KernelProofs.HAsm.Cht.cond_inv' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.HAsm.Cht.cond_inv

/-- info: 'KernelProofs.HAsm.Cht.uidIn_inv' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.HAsm.Cht.uidIn_inv

/-- info: 'KernelProofs.HAsm.Cht.typeIs_inv' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.HAsm.Cht.typeIs_inv

/-- info: 'KernelProofs.HAsm.Cht.handle_inv' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.HAsm.Cht.handle_inv

/-- info: 'KernelProofs.HAsm.Cht.guard_inv' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.HAsm.Cht.guard_inv

/-- info: 'KernelProofs.HAsm.withHead_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.withHead_hw

/-- info: 'KernelProofs.HAsm.or_some_of_compat' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HAsm.or_some_of_compat

/-- info: 'KernelProofs.HAsm.dmH_arm1' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.HAsm.dmH_arm1

/-- info: 'KernelProofs.HAsm.dmH_jmp' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.HAsm.dmH_jmp

/-- info: 'KernelProofs.HAsm.dmH_arm2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.dmH_arm2

/-- info: 'KernelProofs.HAsm.dmH_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.dmH_end

/-- info: 'KernelProofs.HAsm.diamond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.diamond

/-- info: 'KernelProofs.HAsm.AsmHw.ofHw' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HAsm.AsmHw.ofHw

/-- info: 'KernelProofs.HAsm.AsmShape.of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.AsmShape.of_closed

/-- info: 'KernelProofs.HAsm.Hw.stepO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.Hw.stepO

/-- info: 'KernelProofs.HAsm.Closed.straight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.Closed.straight

/-- info: 'KernelProofs.HAsm.Closed.straights' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.Closed.straights

/-- info: 'KernelProofs.HAsm.Hw.seqZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.Hw.seqZ

/-- info: 'KernelProofs.HAsm.Hw.seqZ'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.Hw.seqZ'

/-- info: 'KernelProofs.HAsm.or_z' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HAsm.or_z

/-- info: 'KernelProofs.HAsm.compat_z' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HAsm.compat_z

/-- info: 'KernelProofs.HAsm.guard_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.guard_hw

/-- info: 'KernelProofs.HAsm.Closed.diamond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.Closed.diamond

/-- info: 'KernelProofs.HAsm.diamond_asm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.diamond_asm

/-- info: 'KernelProofs.HAsm.uid_merged_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.uid_merged_shape

/-- info: 'KernelProofs.HAsm.uid_merged_hw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.uid_merged_hw

/-- info: 'KernelProofs.HAsm.uid_plain_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.uid_plain_shape

/-- info: 'KernelProofs.HAsm.uid_plain_hw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.uid_plain_hw

/-- info: 'KernelProofs.HAsm.asmX_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.asmX_hw

/-- info: 'KernelProofs.HAsm.asm_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HAsm.asm_nf

/-- info: 'KernelProofs.HGen.cht_seqs' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.cht_seqs

/-- info: 'KernelProofs.HGen.cht_dispatchIn' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.cht_dispatchIn

/-- info: 'KernelProofs.HGen.cht_typeChain' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.cht_typeChain

/-- info: 'KernelProofs.HGen.cht_uidChain' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.cht_uidChain

/-- info: 'KernelProofs.HGen.lowerTree_cht' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HGen.lowerTree_cht

/-- info: 'KernelProofs.HGen.lowerClasses_cht' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HGen.lowerClasses_cht

/-- info: 'KernelProofs.HGen.lowerCases_cht' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HGen.lowerCases_cht

/-- info: 'KernelProofs.HGen.lowerGroups_cht' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HGen.lowerGroups_cht

/-- info: 'KernelProofs.HGen.cht_peel' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.cht_peel

/-- info: 'KernelProofs.HGen.cht_stop' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.HGen.cht_stop

/-- info: 'KernelProofs.HGen.cht_seqStore' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.HGen.cht_seqStore

/-- info: 'KernelProofs.HGen.block_cht' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.block_cht

/-- info: 'KernelProofs.HGen.fullBlock_cht' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.fullBlock_cht

/-- info: 'KernelProofs.HGen.classBlock_cht' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.classBlock_cht

/-- info: 'KernelProofs.HGen.cht_testStop' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.HGen.cht_testStop

/-- info: 'KernelProofs.HGen.decisionBlock_cht' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.decisionBlock_cht

/-- info: 'KernelProofs.HGen.chainOf_nonUid' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.chainOf_nonUid

/-- info: 'KernelProofs.HGen.chain_cht' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HGen.chain_cht

/-- info: 'KernelProofs.HGen.chain_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HGen.chain_nf

/-- info: 'KernelProofs.HGen.cht_chainBuild' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.cht_chainBuild

/-- info: 'KernelProofs.HGen.nf_chainBuild' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.nf_chainBuild

/-- info: 'KernelProofs.HGen.mergeEq_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HGen.mergeEq_sub

/-- info: 'KernelProofs.HGen.cht_mergeChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HGen.cht_mergeChain

/-- info: 'KernelProofs.HGen.nf_mergeChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HGen.nf_mergeChain

/-- info: 'KernelProofs.HGen.cht_mergeAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HGen.cht_mergeAction

/-- info: 'KernelProofs.HGen.nf_mergeAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HGen.nf_mergeAction

/-- info: 'KernelProofs.HGen.nf_dispatchIn' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.nf_dispatchIn

/-- info: 'KernelProofs.HGen.nf_typeChain' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.nf_typeChain

/-- info: 'KernelProofs.HGen.nf_lowerTree' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.nf_lowerTree

/-- info: 'KernelProofs.HGen.nf_lowerClasses' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.nf_lowerClasses

/-- info: 'KernelProofs.HGen.nf_lowerCases' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.nf_lowerCases

/-- info: 'KernelProofs.HGen.tnfL_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.tnfL_map

/-- info: 'KernelProofs.HGen.tnfT_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.tnfT_map

/-- info: 'KernelProofs.HGen.tnf_splitTree' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.tnf_splitTree

/-- info: 'KernelProofs.HGen.tnf_branchTree' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HGen.tnf_branchTree

/-- info: 'KernelProofs.HGen.tnf_decisionTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HGen.tnf_decisionTree

/-- info: 'KernelProofs.HGen.decisionCodeOfItems_cht_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HGen.decisionCodeOfItems_cht_nf

/-- info: 'KernelProofs.HGen.decisionCode_cht_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HGen.decisionCode_cht_nf

/-- info: 'KernelProofs.HGen.fullCodeOf_cht_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HGen.fullCodeOf_cht_nf

/-- info: 'KernelProofs.HGen.fullCode_cht_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HGen.fullCode_cht_nf

/-- info: 'KernelProofs.HReloc.okI_remap' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HReloc.okI_remap

/-- info: 'KernelProofs.HReloc.eff_remap' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HReloc.eff_remap

/-- info: 'KernelProofs.HReloc.succs_remap' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HReloc.succs_remap

/-- info: 'KernelProofs.HReloc.exists_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HReloc.exists_kept

/-- info: 'KernelProofs.HReloc.kept_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HReloc.kept_inj

/-- info: 'KernelProofs.HReloc.reloc_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HReloc.reloc_hw

/-- info: 'KernelProofs.HVerify.shape_eff_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HVerify.shape_eff_succ

/-- info: 'KernelProofs.HVerify.opOk_of_oprel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HVerify.opOk_of_oprel

/-- info: 'KernelProofs.HVerify.hcons_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HVerify.hcons_of

/-- info: 'KernelProofs.HVerify.verify_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HVerify.verify_accepts

/-- info: 'KernelProofs.HFinal.nopAt_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HFinal.nopAt_get

/-- info: 'KernelProofs.HFinal.nopAt_end' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HFinal.nopAt_end

/-- info: 'KernelProofs.HFinal.dropNopJumps_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HFinal.dropNopJumps_hw

/-- info: 'KernelProofs.HFinal.assembleProg_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HFinal.assembleProg_hw

/-- info: 'KernelProofs.HFinal.resolveHint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HFinal.resolveHint_eq

/-- info: 'KernelProofs.HFinal.hok_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HFinal.hok_map

/-- info: 'KernelProofs.HFinal.closed_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HFinal.closed_map

/-- info: 'KernelProofs.HFinal.resolveHints_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HFinal.resolveHints_hw

/-- info: 'KernelProofs.HFinal.decisionCode_assembled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HFinal.decisionCode_assembled

/-- info: 'KernelProofs.HFinal.fullCode_assembled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HFinal.fullCode_assembled

/-- info: 'KernelProofs.HFinal.decisionCodeOf_assembled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HFinal.decisionCodeOf_assembled

/-- info: 'KernelProofs.HFinal.fullCodeOf_assembled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HFinal.fullCodeOf_assembled

-- END decode completeness

/-- info: 'KernelProofs.IndexBuild.KeysOK.range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.KeysOK.range

/-- info: 'KernelProofs.IndexBuild.KeysOK.ib_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.KeysOK.ib_length

/-- info: 'KernelProofs.IndexBuild.KeysOK.ib_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.KeysOK.ib_8

/-- info: 'KernelProofs.IndexBuild.item_range_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.item_range_spec

/-- info: 'KernelProofs.IndexBuild.item_cmp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.item_cmp_spec

/-- info: 'KernelProofs.IndexBuild.item_cmp_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.item_cmp_eq_one

/-- info: 'KernelProofs.IndexBuild.item_cmp_total_preorder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.item_cmp_total_preorder

/-- info: 'KernelProofs.IndexBuild.item_cmp_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.item_cmp_check

/-- info: 'KernelProofs.IndexBuild.toU64_wmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.toU64_wmul

/-- info: 'KernelProofs.IndexBuild.item_hash_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.item_hash_loop_spec

/-- info: 'KernelProofs.IndexBuild.item_hash_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.item_hash_spec

/-- info: 'KernelProofs.IndexBuild.item_hash_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.item_hash_eq

/-- info: 'KernelProofs.IndexBuild.succ_mod_cyc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.succ_mod_cyc

/-- info: 'KernelProofs.IndexBuild.probe_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.probe_zero

/-- info: 'KernelProofs.IndexBuild.probe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.probe_spec

/-- info: 'KernelProofs.IndexBuild.FirstInv.rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.FirstInv.rep

/-- info: 'KernelProofs.IndexBuild.FirstInv.rep_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.FirstInv.rep_unique

/-- info: 'KernelProofs.IndexBuild.FirstInv.exists_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.FirstInv.exists_none

/-- info: 'KernelProofs.IndexBuild.FirstInv.none_of_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.FirstInv.none_of_probe

/-- info: 'KernelProofs.IndexBuild.FirstInv.match_of_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.FirstInv.match_of_probe

/-- info: 'KernelProofs.IndexBuild.gv_listset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.gv_listset

/-- info: 'KernelProofs.IndexBuild.FirstInv.step_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.FirstInv.step_none

/-- info: 'KernelProofs.IndexBuild.FirstInv.step_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.FirstInv.step_match

/-- info: 'KernelProofs.IndexBuild.usize_max_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.usize_max_lt

/-- info: 'KernelProofs.IndexBuild.exists_probe_index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.exists_probe_index

/-- info: 'KernelProofs.IndexBuild.first_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.first_loop_spec

/-- info: 'KernelProofs.IndexBuild.usize_max_of_64' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.usize_max_of_64

/-- info: 'KernelProofs.IndexBuild.first_items_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.first_items_spec

/-- info: 'KernelProofs.IndexBuild.leB_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.leB_trans

/-- info: 'KernelProofs.IndexBuild.leB_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.leB_total

/-- info: 'KernelProofs.IndexBuild.seg_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.seg_nil

/-- info: 'KernelProofs.IndexBuild.seg_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.seg_length

/-- info: 'KernelProofs.IndexBuild.seg_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.seg_cons

/-- info: 'KernelProofs.IndexBuild.merge_inner_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.merge_inner_spec

/-- info: 'KernelProofs.IndexBuild.mpass_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.mpass_nil

/-- info: 'KernelProofs.IndexBuild.mpass_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.mpass_cons

/-- info: 'KernelProofs.IndexBuild.sc_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.sc_nil

/-- info: 'KernelProofs.IndexBuild.sc_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.sc_cons

/-- info: 'KernelProofs.IndexBuild.mpass_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.mpass_length

/-- info: 'KernelProofs.IndexBuild.mpass_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.mpass_perm

/-- info: 'KernelProofs.IndexBuild.sc_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.sc_one

/-- info: 'KernelProofs.IndexBuild.sc_whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.sc_whole

/-- info: 'KernelProofs.IndexBuild.sc_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.sc_drop

/-- info: 'KernelProofs.IndexBuild.sc_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.sc_first

/-- info: 'KernelProofs.IndexBuild.sc_mpass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.sc_mpass

/-- info: 'KernelProofs.IndexBuild.mpass_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.mpass_step

/-- info: 'KernelProofs.IndexBuild.merge_mid_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.merge_mid_spec

/-- info: 'KernelProofs.IndexBuild.merge_outer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.merge_outer_spec

/-- info: 'KernelProofs.IndexBuild.merge_sort_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.merge_sort_spec

/-- info: 'KernelProofs.IndexBuild.merge_sort_spec_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.merge_sort_spec_key

/-- info: 'KernelProofs.IndexBuild.merge_sort_spec_num' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.merge_sort_spec_num

/-- info: 'KernelProofs.IndexBuild.set_mid' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.set_mid

/-- info: 'KernelProofs.IndexBuild.set_mid'' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.set_mid'

/-- info: 'KernelProofs.IndexBuild.shift_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.shift_eq

/-- info: 'KernelProofs.IndexBuild.sort_inner_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.sort_inner_spec

/-- info: 'KernelProofs.IndexBuild.insert_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.insert_sorted

/-- info: 'KernelProofs.IndexBuild.usize_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.usize_succ_le

/-- info: 'KernelProofs.IndexBuild.vec_set_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.vec_set_length

/-- info: 'KernelProofs.IndexBuild.sort_outer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.sort_outer_spec

/-- info: 'KernelProofs.IndexBuild.sort_run_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.sort_run_spec

/-- info: 'KernelProofs.IndexBuild.gv_eq_getElem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.gv_eq_getElem

/-- info: 'KernelProofs.IndexBuild.set_at_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.set_at_ok

/-- info: 'KernelProofs.IndexBuild.gv_rep_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.gv_rep_inj

/-- info: 'KernelProofs.IndexBuild.dedup_fill_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.dedup_fill_spec

/-- info: 'KernelProofs.IndexBuild.dedup_ids_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.dedup_ids_spec

/-- info: 'KernelProofs.IndexBuild.IsFirst.rep_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.IsFirst.rep_self

/-- info: 'KernelProofs.IndexBuild.IsFirst.rep_key_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.IsFirst.rep_key_ne

/-- info: 'KernelProofs.IndexBuild.repNats_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.repNats_succ

/-- info: 'KernelProofs.IndexBuild.dedup_tail_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.dedup_tail_spec

/-- info: 'KernelProofs.IndexBuild.lt_usize_max' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.lt_usize_max

/-- info: 'KernelProofs.IndexBuild.dedup_scan_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.dedup_scan_spec

/-- info: 'KernelProofs.IndexBuild.dedup_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.dedup_spec

/-- info: 'KernelProofs.IndexBuild.lt_usize_max64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.lt_usize_max64

/-- info: 'KernelProofs.IndexBuild.visit_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.visit_one

/-- info: 'KernelProofs.IndexBuild.visit_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.visit_loop_spec

/-- info: 'KernelProofs.IndexBuild.SInv.anc_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.SInv.anc_len

/-- info: 'KernelProofs.IndexBuild.visit_parents_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.visit_parents_spec

/-- info: 'KernelProofs.IndexBuild.SInv.visit_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.SInv.visit_step

/-- info: 'KernelProofs.IndexBuild.SInv.skip_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.SInv.skip_step

/-- info: 'KernelProofs.IndexBuild.search_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.search_loop_spec

/-- info: 'KernelProofs.IndexBuild.search_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.search_spec

/-- info: 'KernelProofs.IndexBuild.append_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.append_loop_spec

/-- info: 'KernelProofs.IndexBuild.RunP.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.RunP.append

/-- info: 'KernelProofs.IndexBuild.closure_loop_big' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.closure_loop_big

/-- info: 'KernelProofs.IndexBuild.closure_entity_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.closure_entity_spec

/-- info: 'KernelProofs.IndexBuild.RunP.of_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.RunP.of_ext

/-- info: 'KernelProofs.IndexBuild.CInv.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.CInv.step

/-- info: 'KernelProofs.IndexBuild.pairwise_lt_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.pairwise_lt_length

/-- info: 'KernelProofs.IndexBuild.closure_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.closure_loop_spec

/-- info: 'KernelProofs.IndexBuild.closure_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.closure_complete

/-- info: 'KernelProofs.IndexBuild.items_ok_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.items_ok_loop_spec

/-- info: 'KernelProofs.IndexBuild.item_fps_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.item_fps_loop_spec

/-- info: 'KernelProofs.IndexBuild.flat_keys_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.flat_keys_complete

/-- info: 'KernelProofs.Index.runs_ok_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Index.runs_ok_loop_true

/-- info: 'KernelProofs.Index.runs_ok_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Index.runs_ok_true

/-- info: 'KernelProofs.Index.run_sorted_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Index.run_sorted_loop_true

/-- info: 'KernelProofs.Index.run_sorted_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Index.run_sorted_true

/-- info: 'KernelProofs.Index.keys_sorted_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Index.keys_sorted_loop_true

/-- info: 'KernelProofs.Index.ancs_sorted_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Index.ancs_sorted_loop_true

/-- info: 'KernelProofs.Index.check_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Index.check_complete

/-- info: 'KernelProofs.IndexBuild.KI.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.KI.start

/-- info: 'KernelProofs.IndexBuild.rawk_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.rawk_length

/-- info: 'KernelProofs.IndexBuild.flat_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.flat_length

/-- info: 'KernelProofs.IndexBuild.KI.succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.KI.succ

/-- info: 'KernelProofs.IndexBuild.key_index_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.key_index_loop_spec

/-- info: 'KernelProofs.IndexBuild.key_index_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.key_index_spec

/-- info: 'KernelProofs.IndexBuild.usize_max_ge' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.usize_max_ge

/-- info: 'KernelProofs.IndexBuild.item_off_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.item_off_spec

/-- info: 'KernelProofs.IndexBuild.item_len_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.item_len_spec

/-- info: 'KernelProofs.IndexBuild.ent_ok_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.ent_ok_complete

/-- info: 'KernelProofs.IndexBuild.no_data_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.no_data_complete

/-- info: 'KernelProofs.IndexBuild.check_ents_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.check_ents_loop_complete

/-- info: 'KernelProofs.IndexBuild.check_ents_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.check_ents_complete

/-- info: 'KernelProofs.IndexBuild.check_ids_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.check_ids_loop_complete

/-- info: 'KernelProofs.IndexBuild.check_ids_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.check_ids_complete

/-- info: 'KernelProofs.IndexBuild.anc_find_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.anc_find_spec

/-- info: 'KernelProofs.IndexBuild.par_ok_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.par_ok_complete

/-- info: 'KernelProofs.IndexBuild.parents_ok_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.parents_ok_loop_complete

/-- info: 'KernelProofs.IndexBuild.parents_ok_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.parents_ok_complete

/-- info: 'KernelProofs.IndexBuild.check_parents_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.check_parents_loop_complete

/-- info: 'KernelProofs.IndexBuild.check_parents_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.check_parents_complete

/-- info: 'KernelProofs.IndexBuild.psum_succ' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.psum_succ

/-- info: 'KernelProofs.IndexBuild.psum_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.psum_mono

/-- info: 'KernelProofs.IndexBuild.flat_length'' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.flat_length'

/-- info: 'KernelProofs.IndexBuild.flat_drop_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.flat_drop_take

/-- info: 'KernelProofs.IndexBuild.getD32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.getD32

/-- info: 'KernelProofs.IndexBuild.getD64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.getD64

/-- info: 'KernelProofs.IndexBuild.getDb' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.getDb

/-- info: 'KernelProofs.IndexBuild.KIFields.N_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.KIFields.N_eq

/-- info: 'KernelProofs.IndexBuild.kst_eq_psum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.kst_eq_psum

/-- info: 'KernelProofs.IndexBuild.KIFields.st_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.KIFields.st_eq

/-- info: 'KernelProofs.IndexBuild.KIFields.kb_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.KIFields.kb_eq

/-- info: 'KernelProofs.IndexBuild.KIFields.fp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.KIFields.fp_eq

/-- info: 'KernelProofs.IndexBuild.KIFields.hasData_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.KIFields.hasData_eq

/-- info: 'KernelProofs.IndexBuild.KIFields.attrs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.KIFields.attrs_eq

/-- info: 'KernelProofs.IndexBuild.KIFields.tags_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.KIFields.tags_eq

/-- info: 'KernelProofs.IndexBuild.KIFields.klen_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.KIFields.klen_eq

/-- info: 'KernelProofs.IndexBuild.ixOK_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.ixOK_of_parts

/-- info: 'KernelProofs.IndexBuild.ent_rows_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.ent_rows_of_parts

/-- info: 'KernelProofs.IndexBuild.ids_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.ids_of_parts

/-- info: 'KernelProofs.IndexBuild.par_rows_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.par_rows_of_parts

/-- info: 'KernelProofs.IndexBuild.ib_item_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.ib_item_lt

/-- info: 'KernelProofs.IndexBuild.ib_length_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.ib_length_lt

/-- info: 'KernelProofs.IndexBuild.flat_keys_dich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.flat_keys_dich

/-- info: 'KernelProofs.IndexBuild.build_index_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.build_index_complete

/-- info: 'KernelProofs.IndexBuild.build_index_complete_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.build_index_complete_ok

/-- info: 'KernelProofs.IndexBuild.kst_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.kst_succ

/-- info: 'KernelProofs.IndexBuild.kst_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.kst_mono

/-- info: 'KernelProofs.IndexBuild.sum_il' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.sum_il

/-- info: 'KernelProofs.IndexBuild.sum_il_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.sum_il_le

/-- info: 'KernelProofs.IndexBuild.kst_le_buf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.kst_le_buf

/-- info: 'KernelProofs.IndexBuild.rep_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.rep_inj

/-- info: 'KernelProofs.IndexBuild.RunP.strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.RunP.strict

/-- info: 'KernelProofs.IndexBuild.RunP.len_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.RunP.len_eq_card

/-- info: 'KernelProofs.IndexBuild.RunP.len_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.RunP.len_eq

/-- info: 'KernelProofs.IndexBuild.CInv.len_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.CInv.len_le

/-- info: 'KernelProofs.IndexBuild.ClosureFacts.le_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.ClosureFacts.le_last

/-- info: 'KernelProofs.IndexBuild.closure_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.closure_fits

/-- info: 'KernelProofs.IndexBuild.build_index_complete_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.build_index_complete_fits

/-- info: 'KernelProofs.IndexBuild.reach_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.reach_keys

/-- info: 'KernelProofs.IndexBuild.reachSet_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.reachSet_card_le

/-- info: 'KernelProofs.IndexBuild.reach_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.reach_sum_le

/-- info: 'KernelProofs.IndexBuild.krel_ne_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.krel_ne_le

/-- info: 'KernelProofs.IndexBuild.krel_hdist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.krel_hdist

/-- info: 'KernelProofs.IndexBuild.closureFits_of_ancestors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.closureFits_of_ancestors

/-- info: 'KernelProofs.IndexBuild.build_index_complete_sized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.build_index_complete_sized

/-- info: 'KernelProofs.IndexBuild.CInv.len_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.CInv.len_eq_sum

/-- info: 'KernelProofs.IndexBuild.closure_fits_of_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.closure_fits_of_sum
/-- info: 'KernelProofs.HArity.typeOfIsInRange_arity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.typeOfIsInRange_arity

/-- info: 'KernelProofs.HArity.typeOfCall_arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.typeOfCall_arity

/-- info: 'KernelProofs.HArity.forall₂_len' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArity.forall₂_len

/-- info: 'KernelProofs.HArity.arityOkR_of_snd' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.HArity.arityOkR_of_snd

/-- info: 'KernelProofs.HArity.arityOkL_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.arityOkL_of

/-- info: 'KernelProofs.HArity.arityOk_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.arityOk_merge

/-- info: 'KernelProofs.HArity.arityOk_mergedIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.arityOk_mergedIn

/-- info: 'KernelProofs.HArity.AF.id' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.HArity.AF.id

/-- info: 'KernelProofs.HArity.andM_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.andM_ar

/-- info: 'KernelProofs.HArity.notM_ar' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArity.notM_ar

/-- info: 'KernelProofs.HArity.andR_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.andR_ar

/-- info: 'KernelProofs.HArity.notR_ar' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArity.notR_ar

/-- info: 'KernelProofs.HArity.rotR_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.rotR_ar

/-- info: 'KernelProofs.HArity.rotN_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.rotN_ar

/-- info: 'KernelProofs.HArity.rassocAtM_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.rassocAtM_ar

/-- info: 'KernelProofs.HArity.rassocBodyM_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.rassocBodyM_ar

/-- info: 'KernelProofs.HArity.condM_ar' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArity.condM_ar

/-- info: 'KernelProofs.HArity.condsM_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.condsM_ar

/-- info: 'KernelProofs.HArity.policyM_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.policyM_ar

/-- info: 'KernelProofs.HArity.rassocPolicyM_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.rassocPolicyM_ar

/-- info: 'KernelProofs.HArity.splitPolicyM_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.splitPolicyM_ar

/-- info: 'KernelProofs.HArity.normMerged_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.normMerged_ar

/-- info: 'KernelProofs.HArity.retypeWith_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.retypeWith_ar

/-- info: 'KernelProofs.HArity.fullPolicy_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.fullPolicy_ar

/-- info: 'KernelProofs.HArity.decisionPolicy_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArity.decisionPolicy_ar

/-- info: 'KernelProofs.HArityCode.pick_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.pick_mem

/-- info: 'KernelProofs.HArityCode.restrictList_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.restrictList_length

/-- info: 'KernelProofs.HArityCode.restrictList_snd' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.restrictList_snd

/-- info: 'KernelProofs.HArityCode.restrictList_ar' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.restrictList_ar

/-- info: 'KernelProofs.HArityCode.arityOkR_snd_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.arityOkR_snd_iff

/-- info: 'KernelProofs.HArityCode.sizeOf_snd_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.sizeOf_snd_lt

/-- info: 'KernelProofs.HArityCode.restrict_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.restrict_ar

/-- info: 'KernelProofs.HArityCode.car_seqs' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_seqs

/-- info: 'KernelProofs.HArityCode.car_dispatchIn' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_dispatchIn

/-- info: 'KernelProofs.HArityCode.car_typeChain' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_typeChain

/-- info: 'KernelProofs.HArityCode.car_uidChain' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_uidChain

/-- info: 'KernelProofs.HArityCode.car_indexTree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_indexTree

/-- info: 'KernelProofs.HArityCode.car_splitTree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_splitTree

/-- info: 'KernelProofs.HArityCode.car_chainBuild' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_chainBuild

/-- info: 'KernelProofs.HArityCode.car_mergeChain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_mergeChain

/-- info: 'KernelProofs.HArityCode.car_mergeAction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_mergeAction

/-- info: 'KernelProofs.HArityCode.peel_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.peel_ar

/-- info: 'KernelProofs.HArityCode.car_stop' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_stop

/-- info: 'KernelProofs.HArityCode.car_handledRes' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_handledRes

/-- info: 'KernelProofs.HArityCode.car_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_block

/-- info: 'KernelProofs.HArityCode.car_fullBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_fullBlock

/-- info: 'KernelProofs.HArityCode.car_classBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_classBlock

/-- info: 'KernelProofs.HArityCode.car_decBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_decBlock

/-- info: 'KernelProofs.HArityCode.liveRefine_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.liveRefine_eq

/-- info: 'KernelProofs.HArityCode.car_splitFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_splitFull

/-- info: 'KernelProofs.HArityCode.car_arrange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_arrange

/-- info: 'KernelProofs.HArityCode.restrictItem_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.restrictItem_ar

/-- info: 'KernelProofs.HArityCode.cut_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.cut_mem

/-- info: 'KernelProofs.HArityCode.runForbids_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.runForbids_mem

/-- info: 'KernelProofs.HArityCode.runPermits_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.runPermits_mem

/-- info: 'KernelProofs.HArityCode.sortByCost_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.sortByCost_mem

/-- info: 'KernelProofs.HArityCode.addToClass_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.addToClass_mem

/-- info: 'KernelProofs.HArityCode.foldl_addToClass_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.foldl_addToClass_mem

/-- info: 'KernelProofs.HArityCode.groupByKey_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.groupByKey_mem

/-- info: 'KernelProofs.HArityCode.largestLast_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.largestLast_mem

/-- info: 'KernelProofs.HArityCode.perAction_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.perAction_ar

/-- info: 'KernelProofs.HArityCode.classList_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.classList_ar

/-- info: 'KernelProofs.HArityCode.classItems_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.classItems_ar

/-- info: 'KernelProofs.HArityCode.car_branchTree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_branchTree

/-- info: 'KernelProofs.HArityCode.car_branchFall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_branchFall

/-- info: 'KernelProofs.HArityCode.car_splitBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_splitBranch

/-- info: 'KernelProofs.HArityCode.car_splitFall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_splitFall

/-- info: 'KernelProofs.HArityCode.car_decisionTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_decisionTree

/-- info: 'KernelProofs.HArityCode.itemAr_index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.itemAr_index

/-- info: 'KernelProofs.HArityCode.car_codeOfItems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.car_codeOfItems

/-- info: 'KernelProofs.HArityCode.decisionCodeOf_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.decisionCodeOf_ar

/-- info: 'KernelProofs.HArityCode.fullCodeOf_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.fullCodeOf_ar

/-- info: 'KernelProofs.HArityCode.dropDom_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.dropDom_mem

/-- info: 'KernelProofs.HArityCode.policiesAll_ar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.policiesAll_ar

/-- info: 'KernelProofs.HArityCode.decisionCode_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.decisionCode_ar

/-- info: 'KernelProofs.HArityCode.fullCode_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HArityCode.fullCode_ar

/-- info: 'KernelProofs.HDischarge.forall₂_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.HDischarge.forall₂_right

/-- info: 'KernelProofs.HDischarge.typePolicies_ar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HDischarge.typePolicies_ar

/-- info: 'KernelProofs.HDischarge.decisionProg_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HDischarge.decisionProg_heights

/-- info: 'KernelProofs.HDischarge.fullProg_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HDischarge.fullProg_heights

/-- info: 'KernelProofs.HDischarge.templateBlock_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HDischarge.templateBlock_heights

/-- info: 'KernelProofs.HDischarge.templateDecisionBlock_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HDischarge.templateDecisionBlock_heights

/-- info: 'KernelProofs.HDischarge.forbidsProg_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.HDischarge.forbidsProg_heights

/-- info: 'KernelProofs.DecodeComplete.rd_count_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.rd_count_complete

/-- info: 'KernelProofs.DecodeComplete.rd_str_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.rd_str_complete

/-- info: 'KernelProofs.DecodeComplete.rd_string_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.rd_string_complete

/-- info: 'KernelProofs.DecodeComplete.rd_pattern_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.rd_pattern_loop_complete

/-- info: 'KernelProofs.DecodeComplete.strsL_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.strsL_size

/-- info: 'KernelProofs.DecodeComplete.rd_strings_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.rd_strings_loop_complete

/-- info: 'KernelProofs.DecodeComplete.rd_chain_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.rd_chain_complete

/-- info: 'KernelProofs.DecodeComplete.rd_ref_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.rd_ref_complete

/-- info: 'KernelProofs.DecodeComplete.patL_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.patL_size

/-- info: 'KernelProofs.DecodeComplete.var_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.var_complete

/-- info: 'KernelProofs.DecodeComplete.cedar_error_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.cedar_error_complete

/-- info: 'KernelProofs.DecodeComplete.decode_instr_core_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.decode_instr_core_complete

/-- info: 'KernelProofs.DecodeComplete.rd_keys_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.rd_keys_loop_complete

/-- info: 'KernelProofs.DecodeComplete.optL_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.optL_size

/-- info: 'KernelProofs.DecodeComplete.rd_mkrec_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.rd_mkrec_complete

/-- info: 'KernelProofs.DecodeComplete.decode_instr_mk_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.decode_instr_mk_complete

/-- info: 'KernelProofs.DecodeComplete.uid_key_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.uid_key_exact

/-- info: 'KernelProofs.DecodeComplete.act_sorted_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.act_sorted_loop_complete

/-- info: 'KernelProofs.DecodeComplete.lit_addr'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.lit_addr'

/-- info: 'KernelProofs.DecodeComplete.rd_table_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.rd_table_loop_complete

/-- info: 'KernelProofs.DecodeComplete.entries_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.entries_size

/-- info: 'KernelProofs.DecodeComplete.rd_table_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.rd_table_complete

/-- info: 'KernelProofs.DecodeComplete.decode_instr_jmp_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.decode_instr_jmp_complete

/-- info: 'KernelProofs.DecodeComplete.decode_instr_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.decode_instr_complete

/-- info: 'KernelProofs.DecodeComplete.decode_instrs_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.decode_instrs_loop_complete

/-- info: 'KernelProofs.DecodeComplete.lit_end_str' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.lit_end_str

/-- info: 'KernelProofs.DecodeComplete.lit_end_uid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.lit_end_uid

/-- info: 'KernelProofs.DecodeComplete.ipFields_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.ipFields_range

/-- info: 'KernelProofs.DecodeComplete.tagIp_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.tagIp_ne

/-- info: 'KernelProofs.DecodeComplete.lit_end_ip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.lit_end_ip

/-- info: 'KernelProofs.DecodeComplete.lit_end_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.lit_end_complete

/-- info: 'KernelProofs.DecodeComplete.scan_lits_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.scan_lits_loop_complete

/-- info: 'KernelProofs.DecodeComplete.scan_lits_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.scan_lits_complete

/-- info: 'KernelProofs.DecodeComplete.grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.grow

/-- info: 'KernelProofs.DecodeComplete.encodeInstr_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.encodeInstr_pos

/-- info: 'KernelProofs.DecodeComplete.instrsL_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeComplete.instrsL_size

/-- info: 'KernelProofs.DecodeProgComplete.litBytes_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeProgComplete.litBytes_head

/-- info: 'KernelProofs.DecodeProgComplete.list_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.DecodeProgComplete.list_split

/-- info: 'KernelProofs.DecodeProgComplete.tag_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeProgComplete.tag_at

/-- info: 'KernelProofs.DecodeProgComplete.refs_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeProgComplete.refs_toNat

/-- info: 'KernelProofs.DecodeProgComplete.scan_tag_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeProgComplete.scan_tag_at

/-- info: 'KernelProofs.DecodeProgComplete.lit_get' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.DecodeProgComplete.lit_get

/-- info: 'KernelProofs.DecodeProgComplete.lits_start_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeProgComplete.lits_start_lt

/-- info: 'KernelProofs.DecodeProgComplete.tagOk_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeProgComplete.tagOk_of

/-- info: 'KernelProofs.DecodeProgComplete.jmp_hE_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeProgComplete.jmp_hE_of

/-- info: 'KernelProofs.DecodeProgComplete.decode_program_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.DecodeProgComplete.decode_program_complete

/-- info: 'KernelProofs.ArtifactComplete.rd_policies_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ArtifactComplete.rd_policies_loop_complete

/-- info: 'KernelProofs.ArtifactComplete.rd_sections_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ArtifactComplete.rd_sections_loop_complete

/-- info: 'KernelProofs.ArtifactComplete.rd_prog_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ArtifactComplete.rd_prog_complete

/-- info: 'KernelProofs.ArtifactComplete.sectionsBody_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ArtifactComplete.sectionsBody_size

/-- info: 'KernelProofs.ArtifactComplete.foldEx_pairF_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ArtifactComplete.foldEx_pairF_size

/-- info: 'KernelProofs.ArtifactComplete.decode_gen_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ArtifactComplete.decode_gen_complete

/-- info: 'KernelProofs.ArtifactComplete.pathOK_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ArtifactComplete.pathOK_heights

/-- info: 'KernelProofs.ArtifactComplete.decode_policy_set_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ArtifactComplete.decode_policy_set_complete

/-- info: 'KernelProofs.ArtifactComplete.artifact_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ArtifactComplete.artifact_roundtrip

/-- info: 'KernelProofs.JmpActSorted.or_shl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActSorted.or_shl

/-- info: 'KernelProofs.JmpActSorted.w64_toNat_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActSorted.w64_toNat_8

/-- info: 'KernelProofs.JmpActSorted.w64_le64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActSorted.w64_le64

/-- info: 'KernelProofs.JmpActSorted.words_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActSorted.words_map

/-- info: 'KernelProofs.JmpActSorted.kview_keyView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActSorted.kview_keyView

/-- info: 'KernelProofs.JmpActSorted.natsLe_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActSorted.natsLe_iff

/-- info: 'KernelProofs.JmpActSorted.natsLe_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActSorted.natsLe_total

/-- info: 'KernelProofs.JmpActSorted.natsLe_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActSorted.natsLe_trans

/-- info: 'KernelProofs.JmpActSorted.uidKey_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActSorted.uidKey_eq

/-- info: 'KernelProofs.JmpActSorted.firstEntries_notin' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.JmpActSorted.firstEntries_notin

/-- info: 'KernelProofs.JmpActSorted.firstEntries_pairwise'' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.JmpActSorted.firstEntries_pairwise'

/-- info: 'KernelProofs.JmpActSorted.uidKey_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActSorted.uidKey_length

/-- info: 'KernelProofs.JmpActSorted.uidKey_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActSorted.uidKey_inj

/-- info: 'KernelProofs.JmpActSorted.canonTbl_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActSorted.canonTbl_sorted

/-- info: 'KernelProofs.JmpActSortedOK.keyIn_uid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActSortedOK.keyIn_uid

/-- info: 'KernelProofs.JmpActSortedOK.keyIn_of_seeded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActSortedOK.keyIn_of_seeded

/-- info: 'KernelProofs.JmpActSortedOK.entryKey_of_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActSortedOK.entryKey_of_get

/-- info: 'KernelProofs.JmpActSortedOK.uid_lens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActSortedOK.uid_lens

/-- info: 'KernelProofs.JmpActSortedOK.sortOK_of_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActSortedOK.sortOK_of_canon

/-- info: 'KernelProofs.NoJA.extOps_noJA'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.NoJA.extOps_noJA'

/-- info: 'KernelProofs.NoJA.compileListL_noJA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.NoJA.compileListL_noJA

/-- info: 'KernelProofs.NoJA.compileAtL_noJA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.NoJA.compileAtL_noJA

/-- info: 'KernelProofs.NoJA.condAtL_noJA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.NoJA.condAtL_noJA

/-- info: 'KernelProofs.NoJA.bindThenL_noJA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.NoJA.bindThenL_noJA

/-- info: 'KernelProofs.NoJA.nodeL_noJA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.NoJA.nodeL_noJA

/-- info: 'KernelProofs.JmpActAsm.CanonTbl.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActAsm.CanonTbl.mono

/-- info: 'KernelProofs.JmpActAsm.CanonI.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActAsm.CanonI.mono

/-- info: 'KernelProofs.JmpActAsm.withHead_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActAsm.withHead_canon

/-- info: 'KernelProofs.JmpActAsm.asmX_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActAsm.asmX_canon

/-- info: 'KernelProofs.JmpActAsm.asm_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActAsm.asm_canon

/-- info: 'KernelProofs.JmpActAsm.assemble_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActAsm.assemble_canon

/-- info: 'KernelProofs.JmpActAsm.remapInstr_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActAsm.remapInstr_canon

/-- info: 'KernelProofs.JmpActAsm.deleteAt_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActAsm.deleteAt_canon

/-- info: 'KernelProofs.JmpActAsm.assembleProg_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActAsm.assembleProg_canon

/-- info: 'KernelProofs.JmpActAsm.resolveHints_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActAsm.resolveHints_canon

/-- info: 'KernelProofs.JmpActAsm.sortOK_of_assembled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.JmpActAsm.sortOK_of_assembled
/-- info: 'KernelProofs.ProtoStrict.varintGo_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.varintGo_bound

/-- info: 'KernelProofs.ProtoStrict.varint_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.varint_bound

/-- info: 'KernelProofs.ProtoStrict.rd_sBytes' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.rd_sBytes


/-- info: 'KernelProofs.ProtoStrict.varint_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.varint_loop_complete

/-- info: 'KernelProofs.ProtoStrict.varint_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.varint_complete

/-- info: 'KernelProofs.ProtoStrict.tag_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.tag_some

/-- info: 'KernelProofs.ProtoStrict.wt_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.wt_of_parts

/-- info: 'KernelProofs.ProtoStrict.tag_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.tag_complete

/-- info: 'KernelProofs.ProtoStrict.len_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.len_some

/-- info: 'KernelProofs.ProtoStrict.len_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.len_bound

/-- info: 'KernelProofs.ProtoStrict.len_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.len_complete

/-- info: 'KernelProofs.ProtoStrict.varint_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.varint_ok

/-- info: 'KernelProofs.ProtoStrict.sub_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.sub_some

/-- info: 'KernelProofs.ProtoStrict.sub_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.sub_complete

/-- info: 'KernelProofs.ProtoStrict.string_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.string_some

/-- info: 'KernelProofs.ProtoStrict.string_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.string_complete

/-- info: 'KernelProofs.ProtoStrict.skip_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.skip_complete


/-- info: 'KernelProofs.ProtoStrict.slc_sBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.slc_sBytes

/-- info: 'KernelProofs.ProtoStrict.find_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.find_loop_total

/-- info: 'KernelProofs.ProtoStrict.push_range_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.push_range_total

/-- info: 'KernelProofs.ProtoStrict.push_esc_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.push_esc_loop_total

/-- info: 'KernelProofs.ProtoStrict.string_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.string_bound

/-- info: 'KernelProofs.ProtoStrict.skip_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.skip_bound

/-- info: 'KernelProofs.ProtoStrict.bs_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.bs_length

/-- info: 'KernelProofs.ProtoStrict.escB_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.escB_length_le

/-- info: 'KernelProofs.ProtoStrict.name_into_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.name_into_loop_complete

/-- info: 'KernelProofs.ProtoStrict.name_into_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.name_into_complete


/-- info: 'KernelProofs.ProtoStrict.uid_parts_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.uid_parts_loop_complete

/-- info: 'KernelProofs.ProtoStrict.uidGo_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.uidGo_bound

/-- info: 'KernelProofs.ProtoStrict.uid_parts_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.uid_parts_complete

/-- info: 'KernelProofs.ProtoStrict.toU32_cast_usize' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.toU32_cast_usize

/-- info: 'KernelProofs.ProtoStrict.uid_key_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.uid_key_complete


/-- info: 'KernelProofs.ProtoStrict.lit_cast_u32' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.lit_cast_u32

/-- info: 'KernelProofs.ProtoStrict.not_bne_varint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.not_bne_varint

/-- info: 'KernelProofs.ProtoStrict.literal_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.literal_loop_complete

/-- info: 'KernelProofs.ProtoStrict.literal_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.literal_complete

/-- info: 'KernelProofs.ProtoStrict.lit_str_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.lit_str_loop_complete

/-- info: 'KernelProofs.ProtoStrict.lit_str_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.lit_str_complete


/-- info: 'KernelProofs.ProtoStrict.is_word_loop_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.is_word_loop_iff

/-- info: 'KernelProofs.ProtoStrict.is_word_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.is_word_iff

/-- info: 'KernelProofs.ProtoStrict.words_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.words_check

/-- info: 'KernelProofs.ProtoStrict.usize_lits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.usize_lits

/-- info: 'KernelProofs.ProtoStrict.ext_fn_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.ext_fn_complete


/-- info: 'KernelProofs.ProtoStrict.ext_arg_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.ext_arg_loop_complete

/-- info: 'KernelProofs.ProtoStrict.litStrGo_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.litStrGo_bound

/-- info: 'KernelProofs.ProtoStrict.litStr_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.litStr_bound

/-- info: 'KernelProofs.ProtoStrict.extArgGo_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.extArgGo_wf

/-- info: 'KernelProofs.ProtoStrict.ext_arg_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.ext_arg_complete

/-- info: 'KernelProofs.ProtoStrict.checked_add_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.checked_add_complete

/-- info: 'KernelProofs.ProtoStrict.exists_i64' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.exists_i64

/-- info: 'KernelProofs.ProtoStrict.pdec_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.pdec_complete

/-- info: 'KernelProofs.ProtoStrict.pdt_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.pdt_complete

/-- info: 'KernelProofs.ProtoStrict.pdur_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.pdur_complete

/-- info: 'KernelProofs.ProtoStrict.pip_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.pip_complete

/-- info: 'KernelProofs.ProtoStrict.app_end_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.app_end_complete

/-- info: 'KernelProofs.ProtoStrict.ext_app_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.ext_app_loop_complete

/-- info: 'KernelProofs.ProtoStrict.ext_app_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.ext_app_complete

/-- info: 'KernelProofs.ProtoStrict.ext_both_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.ext_both_complete


/-- info: 'KernelProofs.ProtoStrict.lt_total_u8' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.lt_total_u8

/-- info: 'KernelProofs.ProtoStrict.bytes_lt_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.bytes_lt_loop_total

/-- info: 'KernelProofs.ProtoStrict.bytes_lt_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.bytes_lt_total

/-- info: 'KernelProofs.ProtoStrict.insert_field_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.insert_field_loop_total

/-- info: 'KernelProofs.ProtoStrict.pairwise_insert_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.pairwise_insert_keys

/-- info: 'KernelProofs.ProtoStrict.push_or_insert_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.push_or_insert_complete

/-- info: 'KernelProofs.ProtoStrict.keysOf_insertIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.keysOf_insertIdx

/-- info: 'KernelProofs.ProtoStrict.insert_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.insert_post

/-- info: 'KernelProofs.ProtoStrict.insert_field_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.insert_field_complete


/-- info: 'KernelProofs.ProtoStrict.set_value_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.set_value_loop_complete

/-- info: 'KernelProofs.ProtoStrict.map_entry_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.map_entry_loop_complete

/-- info: 'KernelProofs.ProtoStrict.record_value_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.record_value_loop_complete

/-- info: 'KernelProofs.ProtoStrict.is_value_kind_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.is_value_kind_eq

/-- info: 'KernelProofs.ProtoStrict.value_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.value_loop_complete

/-- info: 'KernelProofs.ProtoStrict.set_value_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.set_value_complete

/-- info: 'KernelProofs.ProtoStrict.record_value_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.record_value_complete

/-- info: 'KernelProofs.ProtoStrict.map_entry_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.map_entry_complete

/-- info: 'KernelProofs.ProtoStrict.value_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.value_complete

/-- info: 'KernelProofs.ProtoStrict.val_both_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.val_both_complete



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

/-- info: 'KernelProofs.ProtoEntity.load_entities_ok_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoEntity.load_entities_ok_canon

/-- info: 'KernelProofs.ProtoEntity.canonical_of_fieldsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoEntity.canonical_of_fieldsOf

/-- info: 'KernelProofs.ProtoLoad.load_entities_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.load_entities_canonical

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_ctx

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_decision_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_decision_ctx

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_t_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_t_ctx

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_decision_t_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_decision_t_ctx

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_ctx

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_ctx

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_t_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_t_ctx

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_t_ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_t_ctx

/-- info: 'KernelProofs.Pack.pack_set_loop_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Pack.pack_set_loop_sorted

/-- info: 'KernelProofs.Pack.pack_record_loop_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Pack.pack_record_loop_sorted

/-- info: 'KernelProofs.Pack.pack_value_in_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Pack.pack_value_in_sorted

/-- info: 'KernelProofs.Pack.natToUInt8_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.Pack.natToUInt8_eq

/-- info: 'KernelProofs.Pack.natToUInt64_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.Pack.natToUInt64_eq

/-- info: 'KernelProofs.Pack.ip_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Pack.ip_exists

/-- info: 'KernelProofs.Pack.VR.record_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Pack.VR.record_inv

/-- info: 'KernelProofs.Pack.sortedBy_of_consec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Pack.sortedBy_of_consec

/-- info: 'KernelProofs.Pack.vr_exists_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Pack.vr_exists_aux

/-- info: 'KernelProofs.Pack.vr_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Pack.vr_exists

/-- info: 'KernelProofs.EndToEnd.request_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.EndToEnd.request_exists

/-- info: 'KernelProofs.EndToEnd.packStore_length'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.EndToEnd.packStore_length'

/-- info: 'KernelProofs.EndToEnd.packStore_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.EndToEnd.packStore_sorted

/-- info: 'KernelProofs.EndToEnd.entdata_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.EndToEnd.entdata_exists

/-- info: 'KernelProofs.EndToEnd.anc_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.EndToEnd.anc_exists

/-- info: 'KernelProofs.EndToEnd.forall₂_of_getElem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.EndToEnd.forall₂_of_getElem

/-- info: 'KernelProofs.EndToEnd.uids_distinct'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.EndToEnd.uids_distinct'

/-- info: 'KernelProofs.EndToEnd.find_mapOfArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.EndToEnd.find_mapOfArray

/-- info: 'KernelProofs.EndToEnd.store_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.EndToEnd.store_exists

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_packed

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_packed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_packed

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_t_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_t_packed

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_t_packed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_t_packed

/-- info: 'KernelProofs.ManyEndToEnd.end_to_end_many_checked_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ManyEndToEnd.end_to_end_many_checked_packed

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_packed

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_packed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_packed

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_t_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_t_packed

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_t_packed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_t_packed

/-- info: 'KernelProofs.ProtoRequest.map_entry_expr_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoRequest.map_entry_expr_loop_ok

/-- info: 'KernelProofs.ProtoRequest.map_entry_expr_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoRequest.map_entry_expr_ok

/-- info: 'KernelProofs.ProtoRequest.request_uid_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoRequest.request_uid_ok

/-- info: 'KernelProofs.ProtoRequest.toRequest_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoRequest.toRequest_eq

/-- info: 'KernelProofs.ProtoRequest.ctxOf_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoRequest.ctxOf_empty

/-- info: 'KernelProofs.ProtoRequest.ctxOf_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoRequest.ctxOf_insert

/-- info: 'KernelProofs.ProtoRequest.request_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoRequest.request_loop_ok

/-- info: 'KernelProofs.ProtoRequest.load_request_ok_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoRequest.load_request_ok_canon

/-- info: 'KernelProofs.ProtoRequest.load_request_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoRequest.load_request_correct

/-- info: 'KernelProofs.ProtoRequest.load_request_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoRequest.load_request_canonical

/-- info: 'KernelProofs.ProtoRequest.load_request_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoRequest.load_request_exists

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_preq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_preq

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_preq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_preq

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_t_preq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_t_preq

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_t_preq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_t_preq

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_preq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_preq

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_preq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_preq

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_t_preq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_t_preq

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_t_preq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_t_preq

/-- info: 'KernelProofs.ManyEndToEnd.end_to_end_many_checked_preq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ManyEndToEnd.end_to_end_many_checked_preq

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

/-- info: 'KernelProofs.ProtoStrict.uidGo_lb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.uidGo_lb

/-- info: 'KernelProofs.ProtoStrict.uidParts_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.uidParts_bound

/-- info: 'KernelProofs.ProtoStrict.uidKey_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.uidKey_length

/-- info: 'KernelProofs.ProtoStrict.len_not_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.len_not_gt

/-- info: 'KernelProofs.ProtoStrict.cast_u32_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.cast_u32_of

/-- info: 'KernelProofs.ProtoStrict.entity_end_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.entity_end_complete

/-- info: 'KernelProofs.ProtoStrict.tag_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.tag_pos

/-- info: 'KernelProofs.ProtoSize.sb_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.sb_mono

/-- info: 'KernelProofs.ProtoSize.sb_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.sb_bool

/-- info: 'KernelProofs.ProtoSize.sb_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.sb_long

/-- info: 'KernelProofs.ProtoSize.sb_str' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.sb_str

/-- info: 'KernelProofs.ProtoSize.sb_uid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.sb_uid

/-- info: 'KernelProofs.ProtoSize.sb_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.sb_ext

/-- info: 'KernelProofs.ProtoSize.foldr_max_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.foldr_max_le

/-- info: 'KernelProofs.ProtoSize.meas_list_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.meas_list_le

/-- info: 'KernelProofs.ProtoSize.sb_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.sb_set

/-- info: 'KernelProofs.ProtoSize.sb_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.sb_record

/-- info: 'KernelProofs.ProtoSize.sum_insertIdx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.sum_insertIdx

/-- info: 'KernelProofs.ProtoSize.push_esc_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.push_esc_size

/-- info: 'KernelProofs.ProtoSize.name_into_loop_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.name_into_loop_size

/-- info: 'KernelProofs.ProtoSize.uid_parts_loop_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.uid_parts_loop_size

/-- info: 'KernelProofs.ProtoSize.uid_parts_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.uid_parts_size

/-- info: 'KernelProofs.ProtoSize.literal_loop_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.literal_loop_size

/-- info: 'KernelProofs.ProtoSize.literal_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.literal_size

/-- info: 'KernelProofs.ProtoSize.map_insertIdx'' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.map_insertIdx'

/-- info: 'KernelProofs.ProtoSize.value_loop_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.value_loop_size

/-- info: 'KernelProofs.ProtoSize.value_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.value_size

/-- info: 'KernelProofs.ProtoSize.set_value_loop_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.set_value_loop_size

/-- info: 'KernelProofs.ProtoSize.set_value_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.set_value_size

/-- info: 'KernelProofs.ProtoSize.record_value_loop_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.record_value_loop_size

/-- info: 'KernelProofs.ProtoSize.record_value_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.record_value_size

/-- info: 'KernelProofs.ProtoSize.map_entry_loop_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.map_entry_loop_size

/-- info: 'KernelProofs.ProtoSize.map_entry_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoSize.map_entry_size

/-- info: 'KernelProofs.ProtoStrict.entity_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.entity_loop_complete

/-- info: 'KernelProofs.ProtoStrict.entity_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.entity_complete

/-- info: 'KernelProofs.ProtoStrict.bi_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.bi_mono

/-- info: 'KernelProofs.ProtoStrict.fb_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.fb_insert

/-- info: 'KernelProofs.ProtoStrict.map_entry_mb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.map_entry_mb

/-- info: 'KernelProofs.ProtoStrict.collE_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.collE_size

/-- info: 'KernelProofs.ProtoStrict.collE_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.collE_fit

/-- info: 'KernelProofs.ProtoStrict.entities_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.entities_loop_complete

/-- info: 'KernelProofs.ProtoStrict.push_shifted_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.push_shifted_loop_total

/-- info: 'KernelProofs.ProtoStrict.load_entities_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.load_entities_complete

/-- info: 'KernelProofs.ProtoStrict.collR_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.collR_size

/-- info: 'KernelProofs.ProtoStrict.reqFits_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.reqFits_of

/-- info: 'KernelProofs.ProtoStrict.pack_uid_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.pack_uid_total

/-- info: 'KernelProofs.ProtoStrict.request_uid_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.request_uid_complete

/-- info: 'KernelProofs.ProtoStrict.request_end_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.request_end_complete

/-- info: 'KernelProofs.ProtoStrict.request_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.request_loop_complete

/-- info: 'KernelProofs.ProtoStrict.load_request_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoStrict.load_request_complete

/-- info: 'KernelProofs.ProtoLoad.gv_of_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.gv_of_ends

/-- info: 'KernelProofs.ProtoLoad.validOff_of_kcat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.validOff_of_kcat

/-- info: 'KernelProofs.ProtoLoad.load_entities_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.load_entities_valid

/-- info: 'KernelProofs.ProtoLoad.load_entities_ok_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.load_entities_ok_parse

/-- info: 'KernelProofs.ProtoLoad.load_entities_krel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.load_entities_krel

/-- info: 'KernelProofs.ProtoLoad.load_entities_build_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.load_entities_build_complete

/-! ### The schema's actions as a fallback of a store (`WithActions.lean`) and the generic end-to-end theorems -/

/-- info: 'KernelProofs.WithActions.ukb_inj_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.ukb_inj_short

/-- info: 'KernelProofs.WithActions.key_in_uids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.key_in_uids

/-- info: 'KernelProofs.WithActions.find_action_sorted_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.find_action_sorted_loop_total

/-- info: 'KernelProofs.WithActions.find_action_sorted_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.find_action_sorted_total

/-- info: 'KernelProofs.WithActions.acts_find_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.acts_find_at

/-- info: 'KernelProofs.WithActions.acts_find_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.acts_find_none

/-- info: 'KernelProofs.WithActions.uid_ty_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.uid_ty_lt

/-- info: 'KernelProofs.WithActions.wa_attrs_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.wa_attrs_inner

/-- info: 'KernelProofs.WithActions.wa_tags_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.wa_tags_inner

/-- info: 'KernelProofs.WithActions.wa_anc_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.wa_anc_inner

/-- info: 'KernelProofs.WithActions.wa_attrs_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.wa_attrs_table

/-- info: 'KernelProofs.WithActions.wa_tags_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.wa_tags_table

/-- info: 'KernelProofs.WithActions.wa_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.wa_large

/-- info: 'KernelProofs.WithActions.withActions_storeR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.withActions_storeR

/-- info: 'KernelProofs.WithActions.vr_empty_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.vr_empty_record

/-- info: 'KernelProofs.WithActions.mainCrateEmpty_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.mainCrateEmpty_facts

/-- info: 'KernelProofs.WithActions.storeR_of_build_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.storeR_of_build_ext

/-- info: 'KernelProofs.WithActions.decode_schema_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.decode_schema_full

/-- info: 'KernelProofs.WithActions.checked_storeR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.checked_storeR

/-- info: 'KernelProofs.WithActions.waI_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.waI_large

/-- info: 'KernelProofs.WithActions.indexEI_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.indexEI_large

/-- info: 'KernelProofs.WithActions.end_to_end_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.end_to_end_on

/-- info: 'KernelProofs.WithActions.end_to_end_decision_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.end_to_end_decision_on

/-- info: 'KernelProofs.WithActions.end_to_end_t_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.end_to_end_t_on

/-- info: 'KernelProofs.WithActions.end_to_end_decision_t_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.WithActions.end_to_end_decision_t_on

/-- info: 'KernelProofs.SchemaDecode.decode_schema_enc_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaDecode.decode_schema_enc_order

/-- info: 'KernelProofs.SchemaDecode.witems_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.SchemaDecode.witems_mem

/-- info: 'KernelProofs.SchemaDecode.wlist_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaDecode.wlist_mem

/-- info: 'KernelProofs.SchemaDecode.encodeSchema_anc_eid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SchemaDecode.encodeSchema_anc_eid

/-- info: 'KernelProofs.LinksEnd.linkFacts_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.LinksEnd.linkFacts_on

/-- info: 'KernelProofs.LinksEnd.linkStatuses_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.LinksEnd.linkStatuses_on

/-- info: 'KernelProofs.ManyEndToEnd.partRun_of_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ManyEndToEnd.partRun_of_on

/-- info: 'KernelProofs.ManyEndToEnd.end_to_end_many_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ManyEndToEnd.end_to_end_many_on

/-- info: 'KernelProofs.SliceEnd.progRun_sliced_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.progRun_sliced_on

/-- info: 'KernelProofs.SliceEnd.end_to_end_sliced_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.end_to_end_sliced_on

/-- info: 'KernelProofs.CheckedEndToEnd.checked_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.checked_env

/-- info: 'KernelProofs.CheckedEndToEnd.checked_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.checked_facts

/-- info: 'KernelProofs.Overlay.overlayRun_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.overlayRun_ext

/-- info: 'KernelProofs.Overlay.overlay_checked_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.overlay_checked_instance

/-! ### `build_index` on entities with unclosed ancestor sets (`IndexReach.lean`) -/

/-- info: 'KernelProofs.IndexReach.reach_mem_ancUids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexReach.reach_mem_ancUids

/-- info: 'KernelProofs.IndexReach.closure_find?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexReach.closure_find?

/-- info: 'KernelProofs.IndexReach.closure_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexReach.closure_wf

/-- info: 'KernelProofs.IndexReach.closureOf_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexReach.closureOf_exists

/-- info: 'KernelProofs.IndexReach.set_eq_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexReach.set_eq_of_mem

/-- info: 'KernelProofs.IndexReach.entityData_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.IndexReach.entityData_eq

/-- info: 'KernelProofs.IndexReach.closureOf_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexReach.closureOf_unique

/-- info: 'KernelProofs.IndexReach.closureOf_transitive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexReach.closureOf_transitive

/-- info: 'KernelProofs.IndexReach.reach_iff_of_transitive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexReach.reach_iff_of_transitive

/-- info: 'KernelProofs.IndexReach.closureOf_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexReach.closureOf_self

/-- info: 'KernelProofs.IndexReach.closureOf_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexReach.closureOf_eq_self

/-- info: 'KernelProofs.IndexBuild.build_index_ok_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.build_index_ok_runs

/-- info: 'KernelProofs.IndexBuild.reach_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.reach_sound

/-- info: 'KernelProofs.IndexBuild.reach_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.reach_complete

/-- info: 'KernelProofs.IndexBuild.build_index_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.IndexBuild.build_index_reach

/-! ### The schema actions a store names as parents (`ParentActions.lean`) -/

/-- info: 'KernelProofs.ParentActions.flatten_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.flatten_length_le

/-- info: 'KernelProofs.ParentActions.Items.count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.Items.count

/-- info: 'KernelProofs.ParentActions.items_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.items_empty

/-- info: 'KernelProofs.ParentActions.take_succ_flatten_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.take_succ_flatten_length

/-- info: 'KernelProofs.ParentActions.flatten_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.flatten_split

/-- info: 'KernelProofs.ParentActions.Items.ib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.Items.ib

/-- info: 'KernelProofs.ParentActions.Items.validOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.Items.validOff

/-- info: 'KernelProofs.ParentActions.Items.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.Items.push

/-- info: 'KernelProofs.ParentActions.usize_max_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.usize_max_ge

/-- info: 'KernelProofs.ParentActions.push_item_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.push_item_spec

/-- info: 'KernelProofs.ParentActions.push_run_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.push_run_spec

/-- info: 'KernelProofs.ParentActions.spans_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.spans_loop_spec

/-- info: 'KernelProofs.ParentActions.dataFrom_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.dataFrom_step

/-- info: 'KernelProofs.ParentActions.dataFrom_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.dataFrom_end

/-- info: 'KernelProofs.ParentActions.hasData_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.hasData_eq

/-- info: 'KernelProofs.ParentActions.lt_len_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.lt_len_of_lt

/-- info: 'KernelProofs.ParentActions.ge_len_of_not_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.ge_len_of_not_lt

/-- info: 'KernelProofs.ParentActions.key_push_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.key_push_ok

/-- info: 'KernelProofs.ParentActions.anc_keys_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.anc_keys_loop_spec

/-- info: 'KernelProofs.ParentActions.PstOK.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.PstOK.push

/-- info: 'KernelProofs.ParentActions.items_count_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.items_count_runs

/-- info: 'KernelProofs.ParentActions.entity_parents_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.entity_parents_loop_spec

/-- info: 'KernelProofs.ParentActions.entity_keys_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.entity_keys_loop_spec

/-- info: 'KernelProofs.ParentActions.actsOf_drop' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.actsOf_drop

/-- info: 'KernelProofs.ParentActions.action_keys_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.action_keys_loop_spec

/-- info: 'KernelProofs.ParentActions.action_parents_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.action_parents_loop_spec

/-- info: 'KernelProofs.ParentActions.FoundInv.skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.FoundInv.skip

/-- info: 'KernelProofs.ParentActions.getD_acts' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.getD_acts

/-- info: 'KernelProofs.ParentActions.parent_actions_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.parent_actions_loop_spec

/-- info: 'KernelProofs.ParentActions.parent_actions_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.parent_actions_spec

/-- info: 'KernelProofs.ParentActions.dataFrom_length_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.dataFrom_length_le

/-- info: 'KernelProofs.ParentActions.entity_keys_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.entity_keys_spec

/-- info: 'KernelProofs.ParentActions.entity_parents_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.entity_parents_spec

/-- info: 'KernelProofs.ParentActions.parent_entities_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.parent_entities_spec

/-- info: 'KernelProofs.ParentActions.withActs_find?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.withActs_find?

/-- info: 'KernelProofs.ParentActions.withActs_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.withActs_wf

/-- info: 'KernelProofs.ParentActions.parentSet_parentActions' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.parentSet_parentActions

/-- info: 'KernelProofs.ParentActions.parentClosure_of_withParentActions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.parentClosure_of_withParentActions

/-- info: 'KernelProofs.ParentActions.flatten_split'' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.flatten_split'

/-- info: 'KernelProofs.ParentActions.take_succ_flatten_length'' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.take_succ_flatten_length'

/-- info: 'KernelProofs.ParentActions.flatten_getElem_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.flatten_getElem_mid

/-- info: 'KernelProofs.ParentActions.flatten_getElem_of_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.flatten_getElem_of_mid

/-- info: 'KernelProofs.ParentActions.runs_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.runs_mem

/-- info: 'KernelProofs.ParentActions.forall₂_map_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.forall₂_map_eq

/-- info: 'KernelProofs.ParentActions.actsOf_cs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.actsOf_cs

/-- info: 'KernelProofs.ParentActions.mem_dataFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.mem_dataFrom

/-- info: 'KernelProofs.ParentActions.dataFrom_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.dataFrom_nodup

/-- info: 'KernelProofs.ParentActions.found_not_in_es' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.found_not_in_es

/-- info: 'KernelProofs.ParentActions.krel_of_pe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.krel_of_pe

/-- info: 'KernelProofs.ParentActions.room_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.room_false

/-- info: 'KernelProofs.ParentActions.pack_empty_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.pack_empty_total

/-- info: 'KernelProofs.ParentActions.foundOK_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.foundOK_of

/-- info: 'KernelProofs.ParentActions.parentActions_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.parentActions_found

/-- info: 'KernelProofs.ParentActions.storeR_of_sem_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.storeR_of_sem_at

/-- info: 'KernelProofs.ParentActions.entAt_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.entAt_congr

/-- info: 'KernelProofs.ParentActions.forall₂_of_getElem' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.ParentActions.forall₂_of_getElem

/-- info: 'KernelProofs.ParentActions.parentSet_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.parentSet_found

/-- info: 'KernelProofs.ParentActions.add_parent_actions_storeR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.add_parent_actions_storeR

/-- info: 'KernelProofs.ParentActions.add_parent_actions_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.add_parent_actions_total

/-- info: 'KernelProofs.ParentActions.forall₂_mem_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.forall₂_mem_right

/-- info: 'KernelProofs.ParentActions.env_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.env_wf

/-- info: 'KernelProofs.ParentActions.act_anc_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.act_anc_act

/-- info: 'KernelProofs.ParentActions.ets_anc_ty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.ets_anc_ty

/-- info: 'KernelProofs.ParentActions.act_no_ets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.act_no_ets

/-- info: 'KernelProofs.ParentActions.check_ets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.check_ets

/-- info: 'KernelProofs.ParentActions.check_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.check_act

/-- info: 'KernelProofs.ParentActions.mk_map_find?' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.mk_map_find?

/-- info: 'KernelProofs.ParentActions.closeActions_find?' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.closeActions_find?

/-- info: 'KernelProofs.ParentActions.closeActions_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.closeActions_wf

/-- info: 'KernelProofs.ParentActions.parentClosure_insertActions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.parentClosure_insertActions

/-- info: 'KernelProofs.ParentActions.parentClosure_esCanonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ParentActions.parentClosure_esCanonical

/-! The theorems on the store `add_parent_actions` returns (`_loaded`). -/

/-- info: 'KernelProofs.CheckedEndToEnd.loaded_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.loaded_store

/-- info: 'KernelProofs.CheckedEndToEnd.checked_facts_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.checked_facts_loaded

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_loaded

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_packed_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_packed_loaded

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_loaded

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_packed_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_packed_loaded

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_preq_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_preq_loaded

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_preq_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_preq_loaded

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_loaded

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_ctx_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_ctx_loaded

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_ctx_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_ctx_loaded

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_packed_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_packed_loaded

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_preq_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_preq_loaded

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_preq_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_preq_loaded

/-- info: 'KernelProofs.ManyEndToEnd.end_to_end_many_checked_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ManyEndToEnd.end_to_end_many_checked_loaded

/-- info: 'KernelProofs.ManyEndToEnd.end_to_end_many_checked_packed_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ManyEndToEnd.end_to_end_many_checked_packed_loaded

/-- info: 'KernelProofs.ManyEndToEnd.end_to_end_many_checked_preq_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ManyEndToEnd.end_to_end_many_checked_preq_loaded

/-- info: 'KernelProofs.Overlay.closeOver_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.closeOver_mem

/-- info: 'KernelProofs.Overlay.closureOf_anc_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.closureOf_anc_sub

/-- info: 'KernelProofs.Overlay.act_anc_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.act_anc_trans

/-- info: 'KernelProofs.Overlay.overlay_loaded_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.overlay_loaded_facts

/-- info: 'KernelProofs.Overlay.end_to_end_overlay_checked_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.end_to_end_overlay_checked_loaded

/-- info: 'KernelProofs.SliceEnd.end_to_end_sliced_checked_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.end_to_end_sliced_checked_loaded

/-! The `_loaded` forms of the template, decision and overlay theorems, and the completeness of
`checked_hier_matches` on the store `add_parent_actions` returns. -/

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_t_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_t_loaded

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_t_packed_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_t_packed_loaded

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_t_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_t_loaded

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_t_packed_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_t_packed_loaded

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_t_preq_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_t_preq_loaded

/-- info: 'KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_t_preq_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.CheckedEndToEnd.end_to_end_checked_decision_t_preq_loaded

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_loaded

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_t_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_t_loaded

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_t_ctx_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_t_ctx_loaded

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_t_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_t_loaded

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_t_ctx_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_t_ctx_loaded

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_packed_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_packed_loaded

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_t_packed_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_t_packed_loaded

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_t_packed_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_t_packed_loaded

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_t_preq_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_t_preq_loaded

/-- info: 'KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_t_preq_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ProtoLoad.end_to_end_proto_checked_decision_t_preq_loaded

/-- info: 'KernelProofs.Overlay.end_to_end_overlay_checked_decision_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.end_to_end_overlay_checked_decision_loaded

/-- info: 'KernelProofs.Overlay.OverlayRunProtoLoaded.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.OverlayRunProtoLoaded.run

/-- info: 'KernelProofs.Overlay.end_to_end_overlay_checked_proto_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.end_to_end_overlay_checked_proto_loaded

/-- info: 'KernelProofs.Overlay.end_to_end_overlay_checked_decision_proto_loaded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Overlay.end_to_end_overlay_checked_decision_proto_loaded

/-- info: 'KernelProofs.SliceEnd.checked_hier_matches_complete_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.SliceEnd.checked_hier_matches_complete_loaded
