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
import KernelProofs.JmpAct
import KernelProofs.Artifact
import KernelProofs.IndexBuild
import KernelProofs.Authz
import KernelProofs.ProgRun
import KernelProofs.ProtoWire
import KernelProofs.ProtoName
import KernelProofs.ProtoValue
import KernelProofs.ProtoLoad
import KernelProofs.CheckedEndToEnd
import KernelProofs.SchemaComplete
import KernelProofs.PackComplete
import KernelProofs.Index
import KernelProofs.LinksDecode
import KernelProofs.LinksRun
import KernelProofs.Many
import KernelProofs.ManyEndToEnd
import KernelProofs.OverlayAgree
import KernelProofs.SliceEnd
import KernelProofs.SliceDecision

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
