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
  CedarcProofs.Axioms — the axioms of the refinement theorems of the kernel, checked when
  the library is built: `#guard_msgs` fails the build if one of them depends on an axiom
  other than `propext`, `Classical.choice` and `Quot.sound` (`sorryAx` from a `sorry`,
  `Lean.ofReduceBool` from `native_decide`, or a new `axiom`). Each unit of the port adds
  the line of its top-level theorem.
-/
import CedarcKernel
import CedarcProofs.Rewrite
import CedarcProofs.Steps
import CedarcProofs.Pipeline
import CedarcProofs.Order
import CedarcProofs.Canon
import CedarcProofs.Subst
import CedarcProofs.CombUnary
import CedarcProofs.CombBinary
import CedarcProofs.CombAttr
import CedarcProofs.CombSet
import CedarcProofs.Template
import CedarcProofs.Templates
import CedarcProofs.ArtifactH
import CedarcProofs.CombCall
import CedarcProofs.Walk
import CedarcProofs.AtypeAll
import CedarcProofs.Classes
import CedarcProofs.AtypeAllC
import CedarcProofs.Validate
import CedarcProofs.WellFormed
import CedarcProofs.Typing
import CedarcProofs.Bytecode
import CedarcProofs.Sort
import CedarcProofs.CompilerBasic
import CedarcProofs.Compiler
import CedarcProofs.Arena
import CedarcProofs.Assemble
import CedarcProofs.Authorizer
import CedarcProofs.Wire
import CedarcProofs.Restrict
import CedarcProofs.Normalize
import CedarcProofs.NormalizeM
import CedarcProofs.ActionHolds
import CedarcProofs.IR
import CedarcProofs.Simplify
import CedarcProofs.Tree
import CedarcProofs.Schedule
import CedarcProofs.Structure
import CedarcProofs.Cost
import CedarcProofs.FullPath
import CedarcProofs.DecisionPath
import CedarcProofs.SchemaDecode
import CedarcProofs.Relink
import CedarcProofs.RelinkCheck
import CedarcProofs.SchemaIntern
import CedarcProofs.SchemaCompile
import CedarcProofs.SchemaWrite
import CedarcProofs.SchemaDecompile
import CedarcProofs.RustCompilerSoundness
import CedarcProofs.RustCompilerTotalitySchema
import CedarcProofs.Total.RelinkWire
import CedarcProofs.Total.RelinkRead
import CedarcProofs.Total.RelinkName
import CedarcProofs.Total.RelinkLinks
import CedarcProofs.Total.RelinkTypes
import CedarcProofs.Total.RelinkCheck
import CedarcProofs.Total.RelinkRows
import CedarcProofs.Total.RelinkStage1
import CedarcProofs.Total.RelinkStage2
import CedarcProofs.Total.RelinkFinal
import CedarcProofs.Total.RelinkSchema
import CedarcProofs.TotalRelinkNameEnc
import CedarcProofs.Total.Clone
import CedarcProofs.Total.Wire
import CedarcProofs.Total.ArtifactH
import CedarcProofs.Total.WireSet
import CedarcProofs.Total.WireTypes
import CedarcProofs.Total.WireLinks
import CedarcProofs.Total.Load
import CedarcProofs.Total.LoadSeed
import CedarcProofs.Total.Prog
import CedarcProofs.Total.Assemble
import CedarcProofs.Total.Canon
import CedarcProofs.Total.Eq
import CedarcProofs.Total.Lub
import CedarcProofs.Total.Caps
import CedarcProofs.TotalTypingBound
import CedarcProofs.Total.Subst
import CedarcProofs.Total.Validate
import CedarcProofs.Total.CombCall
import CedarcProofs.Total.Walk
import CedarcProofs.TotalAtypeAll
import CedarcProofs.Total.Classes
import CedarcProofs.TotalWalkC
import CedarcProofs.TotalTyping
import CedarcProofs.RustCompilerCompleteness
import CedarcProofs.RustCompilerCompletenessSchema
import CedarcProofs.RustCompilerCompletenessSchemaSize
import CedarcProofs.CompletenessInput
import CedarcProofs.RustCompilerCompletenessWire

/-- info: 'CedarcProofs.string_lt_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.string_lt_iff

/-- info: 'CedarcProofs.bytes_lt_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.bytes_lt_rel

/-- info: 'CedarcProofs.insert_canonical_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.insert_canonical_rel

/-- info: 'CedarcProofs.canonicalize_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.canonicalize_rel

/-- info: 'CedarcProofs.canonicalize_make_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.canonicalize_make_rel

/-- info: 'CedarcProofs.policy_to_expr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.policy_to_expr_rel

/-- info: 'CedarcProofs.substitute_action_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.substitute_action_rel

/-- info: 'CedarcProofs.ch_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ch_loop

/-- info: 'CedarcProofs.sub_action_list_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sub_action_list_rel

/-- info: 'CedarcProofs.sub_action_rec_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sub_action_rec_rel

/-- info: 'CedarcProofs.sub_action_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sub_action_rel_n

/-- info: 'CedarcProofs.subst_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.subst_rel

/-- info: 'CedarcProofs.elems_e_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.elems_e_rel

/-- info: 'CedarcProofs.subty_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.subty_rel

/-- info: 'CedarcProofs.act_descendent_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.act_descendent_of_rel

/-- info: 'CedarcProofs.env_descendent_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.env_descendent_of_rel

/-- info: 'CedarcProofs.entity_uid_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entity_uid_rel

/-- info: 'CedarcProofs.entity_uids_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entity_uids_rel

/-- info: 'CedarcProofs.action_uid_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.action_uid_rel

/-- info: 'CedarcProofs.type_of_in_e_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_in_e_rel

/-- info: 'CedarcProofs.type_of_in_s_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_in_s_rel

/-- info: 'CedarcProofs.type_of_unary_app_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_unary_app_rel

/-- info: 'CedarcProofs.typeOfBinaryApp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.typeOfBinaryApp_eq

/-- info: 'CedarcProofs.type_of_has_tag_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_has_tag_rel

/-- info: 'CedarcProofs.type_of_get_tag_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_get_tag_rel

/-- info: 'CedarcProofs.if_lub_then_bool_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.if_lub_then_bool_rel

/-- info: 'CedarcProofs.binary_ty_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.binary_ty_rel

/-- info: 'CedarcProofs.type_of_binary_app_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_binary_app_rel

/-- info: 'CedarcProofs.type_of_or_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_or_rel

/-- info: 'CedarcProofs.typeOfHasAttr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.typeOfHasAttr_eq

/-- info: 'CedarcProofs.typeOfGetAttr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.typeOfGetAttr_eq

/-- info: 'CedarcProofs.typeOfExtHasAttr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.typeOfExtHasAttr_eq

/-- info: 'CedarcProofs.has_attr_in_record_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.has_attr_in_record_rel

/-- info: 'CedarcProofs.type_of_has_attr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_has_attr_rel

/-- info: 'CedarcProofs.get_attr_ty_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.get_attr_ty_rel

/-- info: 'CedarcProofs.type_of_ext_has_attr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_ext_has_attr_rel

/-- info: 'CedarcProofs.type_of_ext_has_attr_node_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_ext_has_attr_node_rel

/-- info: 'CedarcProofs.type_of_set_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_set_rel

/-- info: 'CedarcProofs.type_of_record_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_record_rel

/-- info: 'CedarcProofs.type_of_constructor_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_constructor_ok

/-- info: 'CedarcProofs.safe_call_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.safe_call_ok

/-- info: 'CedarcProofs.type_of_is_in_range_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_is_in_range_ok

/-- info: 'CedarcProofs.typeOfCall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.typeOfCall_eq

/-- info: 'CedarcProofs.call_ty_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.call_ty_ok

/-- info: 'CedarcProofs.call_slim_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.call_slim_rel

/-- info: 'CedarcProofs.type_of_call_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_call_rel

/-- info: 'CedarcProofs.or_outs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.or_outs_rel

/-- info: 'CedarcProofs.unary_outs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.unary_outs_rel

/-- info: 'CedarcProofs.binary_outs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.binary_outs_rel

/-- info: 'CedarcProofs.has_attr_outs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.has_attr_outs_rel

/-- info: 'CedarcProofs.ext_has_attr_outs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ext_has_attr_outs_rel

/-- info: 'CedarcProofs.imap_loop_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.imap_loop_st

/-- info: 'CedarcProofs.take_out_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.take_out_from

/-- info: 'CedarcProofs.kid_ref_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.kid_ref_rel

/-- info: 'CedarcProofs.imap_loop_st2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.imap_loop_st2

/-- info: 'CedarcProofs.index_mut_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.index_mut_from

/-- info: 'CedarcProofs.take_out_from'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.take_out_from'

/-- info: 'CedarcProofs.take_opt_outs_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.take_opt_outs_from

/-- info: 'CedarcProofs.RColsAt.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.RColsAt.step

/-- info: 'CedarcProofs.column_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.column_rel

/-- info: 'CedarcProofs.list_rss_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.list_rss_rel

/-- info: 'CedarcProofs.rec_column_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rec_column_rel

/-- info: 'CedarcProofs.rec_rss_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rec_rss_rel

/-- info: 'CedarcProofs.take_exprs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.take_exprs_rel

/-- info: 'CedarcProofs.res_ofs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.res_ofs_rel

/-- info: 'CedarcProofs.set_outs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.set_outs_rel

/-- info: 'CedarcProofs.record_outs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.record_outs_rel

/-- info: 'CedarcProofs.call_outs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.call_outs_rel

/-- info: 'CedarcProofs.atypeAll_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atypeAll_len

/-- info: 'CedarcProofs.atype_all_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_all_rel

/-- info: 'CedarcProofs.request_types_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.request_types_rel

/-- info: 'CedarcProofs.environments_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.environments_rel

/-- info: 'CedarcProofs.check_entities_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.check_entities_rel

/-- info: 'CedarcProofs.name_lt_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.name_lt_rel

/-- info: 'CedarcProofs.uid_lt_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uid_lt_rel

/-- info: 'CedarcProofs.schema_wf_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.schema_wf_rel

/-- info: 'CedarcProofs.type_all_in_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_all_in_rel

/-- info: 'CedarcProofs.merged_in_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.merged_in_rel

/-- info: 'CedarcProofs.type_policies_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_policies_rel

/-- info: 'CedarcProofs.type_in_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_in_rel

/-- info: 'CedarcProofs.is_ff_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.is_ff_rel

/-- info: 'CedarcProofs.is_bool_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.is_bool_rel

/-- info: 'CedarcProofs.lit_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lit_eq_rel

/-- info: 'CedarcProofs.merge_sort_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.merge_sort_rel

/-- info: 'CedarcProofs.intern_lit_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.intern_lit_rel

/-- info: 'CedarcProofs.ext_op_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ext_op_of_rel

/-- info: 'CedarcProofs.unary_instr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.unary_instr_rel

/-- info: 'CedarcProofs.binary_instr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.binary_instr_rel

/-- info: 'CedarcProofs.fold_parsed_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fold_parsed_rel

/-- info: 'CedarcProofs.fold_parsed_dt_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fold_parsed_dt_rel

/-- info: 'CedarcProofs.fold_parsed_dur_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fold_parsed_dur_rel

/-- info: 'CedarcProofs.fold_parsed_ip_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fold_parsed_ip_rel

/-- info: 'CedarcProofs.hint_of_type_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.hint_of_type_rel

/-- info: 'CedarcProofs.attr_hint_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.attr_hint_rel

/-- info: 'CedarcProofs.dead_everywhere_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dead_everywhere_rel

/-- info: 'CedarcProofs.ann_is_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ann_is_rel

/-- info: 'CedarcProofs.fold_b_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fold_b_rel

/-- info: 'CedarcProofs.is_true_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.is_true_rel

/-- info: 'CedarcProofs.is_false_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.is_false_rel

/-- info: 'CedarcProofs.worth_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.worth_rel

/-- info: 'CedarcProofs.fill_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fill_rel

/-- info: 'CedarcProofs.untyped_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.untyped_rel

/-- info: 'CedarcProofs.shift_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.shift_rel

/-- info: 'CedarcProofs.expr_ne_of_mctor' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.expr_ne_of_mctor

/-- info: 'CedarcProofs.lookup_s_m_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lookup_s_m_loop_rel

/-- info: 'CedarcProofs.lookup_s_m_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lookup_s_m_rel

/-- info: 'CedarcProofs.lookup_m_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lookup_m_rel

/-- info: 'CedarcProofs.occ_e_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.occ_e_rel

/-- info: 'CedarcProofs.mexpr_eq_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.mexpr_eq_rel_n

/-- info: 'CedarcProofs.mexpr_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.mexpr_eq_rel

/-- info: 'CedarcProofs.vec_eq_rel_het' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vec_eq_rel_het

/-- info: 'CedarcProofs.expr_mexpr_eq_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.expr_mexpr_eq_rel_n

/-- info: 'CedarcProofs.expr_mexpr_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.expr_mexpr_eq_rel

/-- info: 'CedarcProofs.sat_inc_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sat_inc_ok

/-- info: 'CedarcProofs.occ_ar1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.occ_ar1

/-- info: 'CedarcProofs.occ_ar2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.occ_ar2

/-- info: 'CedarcProofs.occ_ar3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.occ_ar3

/-- info: 'CedarcProofs.occ_c_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.occ_c_rel_n

/-- info: 'CedarcProofs.occ_ge2_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.occ_ge2_rel

/-- info: 'CedarcProofs.left_path_len_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.left_path_len_rel

/-- info: 'CedarcProofs.left_at_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.left_at_rel

/-- info: 'CedarcProofs.cands_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cands_rel

/-- info: 'CedarcProofs.splits_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.splits_rel

/-- info: 'CedarcProofs.compile_at_acc_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_at_acc_rel

/-- info: 'CedarcProofs.compile_expr_acc_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_expr_acc_rel

/-- info: 'CedarcProofs.compile_list_acc_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_list_acc_rel

/-- info: 'CedarcProofs.compile_rec_acc_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_rec_acc_rel

/-- info: 'CedarcProofs.bind_ctx_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.bind_ctx_rel

/-- info: 'CedarcProofs.fold_ctor_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fold_ctor_rel

/-- info: 'CedarcProofs.enc_name_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.enc_name_rel

/-- info: 'CedarcProofs.push_u32_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_u32_ok

/-- info: 'CedarcProofs.push_bytes_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_bytes_ok

/-- info: 'CedarcProofs.uid_key_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uid_key_rel

/-- info: 'CedarcProofs.key_view_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.key_view_ok

/-- info: 'CedarcProofs.nats_le_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.nats_le_ok

/-- info: 'CedarcProofs.first_entries_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.first_entries_rel

/-- info: 'CedarcProofs.key_le_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.key_le_rel

/-- info: 'CedarcProofs.canon_tbl_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.canon_tbl_rel

/-- info: 'CedarcProofs.intern_uids_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.intern_uids_rel

/-- info: 'CedarcProofs.asm_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.asm_rel

/-- info: 'CedarcProofs.assemble_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.assemble_rel

/-- info: 'CedarcProofs.push_u64_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_u64_ok

/-- info: 'CedarcProofs.push_str_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_str_rel

/-- info: 'CedarcProofs.push_uid_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_uid_rel

/-- info: 'CedarcProofs.push_ip_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_ip_rel

/-- info: 'CedarcProofs.push_ip_net_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_ip_net_rel

/-- info: 'CedarcProofs.seed_lits_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.seed_lits_rel

/-- info: 'CedarcProofs.keep_first_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.keep_first_rel

/-- info: 'CedarcProofs.lit_ref_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lit_ref_rel

/-- info: 'CedarcProofs.act_tbl_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.act_tbl_rel

/-- info: 'CedarcProofs.to_p_instr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.to_p_instr_rel

/-- info: 'CedarcProofs.to_packed_prog_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.to_packed_prog_rel

/-- info: 'CedarcProofs.entry_hint_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entry_hint_rel

/-- info: 'CedarcProofs.ety_hint_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ety_hint_rel

/-- info: 'CedarcProofs.resolve_hint_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.resolve_hint_rel

/-- info: 'CedarcProofs.resolve_hints_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.resolve_hints_rel

/-- info: 'CedarcProofs.compile_prog_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_prog_rel

/-- info: 'CedarcProofs.u32_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.u32_rel

/-- info: 'CedarcProofs.str_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.str_wrel

/-- info: 'CedarcProofs.pattern_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.pattern_wrel

/-- info: 'CedarcProofs.strs_cons_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.strs_cons_wrel

/-- info: 'CedarcProofs.opt_strs_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.opt_strs_wrel

/-- info: 'CedarcProofs.entries_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entries_wrel

/-- info: 'CedarcProofs.jmpact_ops_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.jmpact_ops_wrel

/-- info: 'CedarcProofs.getatr_ops_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.getatr_ops_wrel

/-- info: 'CedarcProofs.encode_instr_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_instr_wrel

/-- info: 'CedarcProofs.encode_program_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_program_wrel

/-- info: 'CedarcProofs.encode_prog_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_prog_wrel

/-- info: 'CedarcProofs.encode_metadata_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_metadata_wrel

/-- info: 'CedarcProofs.any_critical_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.any_critical_false

/-- info: 'CedarcProofs.encode_policies_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_policies_wrel

/-- info: 'CedarcProofs.magic_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.magic_rel

/-- info: 'CedarcProofs.clone_mexpr_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_mexpr_ok

/-- info: 'CedarcProofs.restrict_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.restrict_rel

/-- info: 'CedarcProofs.cost_e_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cost_e_rel

/-- info: 'CedarcProofs.share_idx_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.share_idx_rel

/-- info: 'CedarcProofs.rassoc_body_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rassoc_body_rel

/-- info: 'CedarcProofs.rassoc_policy_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rassoc_policy_rel

/-- info: 'CedarcProofs.merged_and_slim_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.merged_and_slim_rel

/-- info: 'CedarcProofs.merged_not_slim_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.merged_not_slim_rel

/-- info: 'CedarcProofs.safe_anns_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.safe_anns_rel

/-- info: 'CedarcProofs.conds_m_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.conds_m_rel

/-- info: 'CedarcProofs.policy_m_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.policy_m_rel

/-- info: 'CedarcProofs.rassoc_policy_m_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rassoc_policy_m_rel

/-- info: 'CedarcProofs.policy_cut_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.policy_cut_rel

/-- info: 'CedarcProofs.split_policy_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.split_policy_rel

/-- info: 'CedarcProofs.split_policy_m_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.split_policy_m_rel

/-- info: 'CedarcProofs.norm_merged_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.norm_merged_rel

/-- info: 'CedarcProofs.may_hold_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.may_hold_rel

/-- info: 'CedarcProofs.must_hold_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.must_hold_rel

/-- info: 'CedarcProofs.has_action_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.has_action_rel

/-- info: 'CedarcProofs.take_code_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.take_code_ok

/-- info: 'CedarcProofs.take_code_in_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.take_code_in_ok

/-- info: 'CedarcProofs.seqs_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.seqs_loop_rel

/-- info: 'CedarcProofs.seqs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.seqs_rel

/-- info: 'CedarcProofs.dispatch_in_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dispatch_in_loop_rel

/-- info: 'CedarcProofs.dispatch_in_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dispatch_in_rel

/-- info: 'CedarcProofs.uid_chain_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uid_chain_loop_rel

/-- info: 'CedarcProofs.uid_chain_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uid_chain_rel

/-- info: 'CedarcProofs.type_chain_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_chain_loop_rel

/-- info: 'CedarcProofs.type_chain_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_chain_rel

/-- info: 'CedarcProofs.pin_vars_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.pin_vars_rel

/-- info: 'CedarcProofs.split_vars_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.split_vars_rel

/-- info: 'CedarcProofs.pin_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.pin_of_rel

/-- info: 'CedarcProofs.var_type_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.var_type_rel

/-- info: 'CedarcProofs.test_cost_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.test_cost_rel

/-- info: 'CedarcProofs.pays_pinned_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.pays_pinned_rel

/-- info: 'CedarcProofs.envs_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.envs_of_rel

/-- info: 'CedarcProofs.env_actions_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.env_actions_rel

/-- info: 'CedarcProofs.groups_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.groups_of_rel

/-- info: 'CedarcProofs.largest_last_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.largest_last_rel

/-- info: 'CedarcProofs.group_by_key_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.group_by_key_rel

/-- info: 'CedarcProofs.pinned_groups_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.pinned_groups_rel

/-- info: 'CedarcProofs.code_same_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.code_same_rel

/-- info: 'CedarcProofs.chain_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.chain_of_rel

/-- info: 'CedarcProofs.chain_build_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.chain_build_rel

/-- info: 'CedarcProofs.pairwise_disj_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.pairwise_disj_rel

/-- info: 'CedarcProofs.merge_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.merge_eq_rel

/-- info: 'CedarcProofs.merge_chain_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.merge_chain_rel

/-- info: 'CedarcProofs.merge_action_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.merge_action_rel

/-- info: 'CedarcProofs.index_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.index_rel

/-- info: 'CedarcProofs.lower_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lower_tree_rel

/-- info: 'CedarcProofs.item_class_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.item_class_rel

/-- info: 'CedarcProofs.index_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.index_tree_rel

/-- info: 'CedarcProofs.split_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.split_tree_rel

/-- info: 'CedarcProofs.schedule_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.schedule_rel

/-- info: 'CedarcProofs.cut_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cut_rel

/-- info: 'CedarcProofs.run_forbids_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.run_forbids_rel

/-- info: 'CedarcProofs.run_permits_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.run_permits_rel

/-- info: 'CedarcProofs.scope_only_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.scope_only_rel

/-- info: 'CedarcProofs.needs_handler_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.needs_handler_rel

/-- info: 'CedarcProofs.peel_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.peel_rel

/-- info: 'CedarcProofs.block_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.block_rel

/-- info: 'CedarcProofs.full_block_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.full_block_rel

/-- info: 'CedarcProofs.class_typing_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.class_typing_rel

/-- info: 'CedarcProofs.class_block_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.class_block_rel

/-- info: 'CedarcProofs.stops_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.stops_rel

/-- info: 'CedarcProofs.allow_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.allow_of_rel

/-- info: 'CedarcProofs.decision_block_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decision_block_rel

/-- info: 'CedarcProofs.scope_ff_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.scope_ff_rel

/-- info: 'CedarcProofs.live_for_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.live_for_rel

/-- info: 'CedarcProofs.block_min_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.block_min_rel

/-- info: 'CedarcProofs.skipped_cost_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.skipped_cost_rel

/-- info: 'CedarcProofs.pays_full_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.pays_full_rel

/-- info: 'CedarcProofs.full_split_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.full_split_rel

/-- info: 'CedarcProofs.full_lower_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.full_lower_rel

/-- info: 'CedarcProofs.false_everywhere_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.false_everywhere_rel

/-- info: 'CedarcProofs.full_path_code_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.full_path_code_of_rel

/-- info: 'CedarcProofs.holds_positions_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.holds_positions_rel

/-- info: 'CedarcProofs.action_key_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.action_key_rel

/-- info: 'CedarcProofs.live_acts_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.live_acts_rel

/-- info: 'CedarcProofs.any_holds_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.any_holds_rel

/-- info: 'CedarcProofs.live_in_acts_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.live_in_acts_rel

/-- info: 'CedarcProofs.live_in_envs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.live_in_envs_rel

/-- info: 'CedarcProofs.live_in_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.live_in_rel

/-- info: 'CedarcProofs.action_classes_sa_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.action_classes_sa_rel

/-- info: 'CedarcProofs.class_tree_sa_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.class_tree_sa_rel

/-- info: 'CedarcProofs.dispatch_tree_sa_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dispatch_tree_sa_rel

/-- info: 'CedarcProofs.full_tree_sa_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.full_tree_sa_rel

/-- info: 'CedarcProofs.arrange_sa_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.arrange_sa_rel

/-- info: 'CedarcProofs.full_path_code_of_sa_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.full_path_code_of_sa_rel

/-- info: 'CedarcProofs.restrict_item_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.restrict_item_rel

/-- info: 'CedarcProofs.profile_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.profile_rel

/-- info: 'CedarcProofs.conjuncts_m_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.conjuncts_m_rel

/-- info: 'CedarcProofs.kept_conj_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.kept_conj_rel

/-- info: 'CedarcProofs.saving_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.saving_rel

/-- info: 'CedarcProofs.exec_order_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.exec_order_rel

/-- info: 'CedarcProofs.pays_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.pays_rel

/-- info: 'CedarcProofs.block_cost_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.block_cost_rel

/-- info: 'CedarcProofs.sort_by_cost_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sort_by_cost_rel

/-- info: 'CedarcProofs.decision_phase_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decision_phase_rel

/-- info: 'CedarcProofs.branch_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.branch_tree_rel

/-- info: 'CedarcProofs.branch_fall_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.branch_fall_rel

/-- info: 'CedarcProofs.branch_split_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.branch_split_rel

/-- info: 'CedarcProofs.raw_split_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.raw_split_rel

/-- info: 'CedarcProofs.fall_split_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fall_split_rel

/-- info: 'CedarcProofs.split_branch_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.split_branch_rel

/-- info: 'CedarcProofs.raw_branch_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.raw_branch_rel

/-- info: 'CedarcProofs.split_fall_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.split_fall_rel

/-- info: 'CedarcProofs.decision_lower_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decision_lower_rel

/-- info: 'CedarcProofs.class_items_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.class_items_rel

/-- info: 'CedarcProofs.per_action_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.per_action_rel

/-- info: 'CedarcProofs.class_key_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.class_key_rel

/-- info: 'CedarcProofs.action_key_class_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.action_key_class_rel

/-- info: 'CedarcProofs.action_class_size_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.action_class_size_rel

/-- info: 'CedarcProofs.class_list_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.class_list_rel

/-- info: 'CedarcProofs.hoistable_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.hoistable_rel

/-- info: 'CedarcProofs.hoistable_last_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.hoistable_last_rel

/-- info: 'CedarcProofs.in_every_leaf_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.in_every_leaf_rel

/-- info: 'CedarcProofs.shared_positions_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.shared_positions_rel

/-- info: 'CedarcProofs.factored_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.factored_tree_rel

/-- info: 'CedarcProofs.decision_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decision_tree_rel

/-- info: 'CedarcProofs.decision_path_code_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decision_path_code_of_rel

/-- info: 'CedarcProofs.mem_expr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.mem_expr_rel

/-- info: 'CedarcProofs.cond_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cond_eq_rel

/-- info: 'CedarcProofs.mem_cond_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.mem_cond_rel

/-- info: 'CedarcProofs.conds_sub_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.conds_sub_rel

/-- info: 'CedarcProofs.conds_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.conds_eq_rel

/-- info: 'CedarcProofs.seen_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.seen_mem

/-- info: 'CedarcProofs.dedup_list_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dedup_list_rel

/-- info: 'CedarcProofs.fold_l_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fold_l_rel

/-- info: 'CedarcProofs.dedup_body_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dedup_body_rel

/-- info: 'CedarcProofs.cond_seen_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cond_seen_rel

/-- info: 'CedarcProofs.dedup_cond_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dedup_cond_rel

/-- info: 'CedarcProofs.dedup_conds_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dedup_conds_rel

/-- info: 'CedarcProofs.dedup_policy_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dedup_policy_rel

/-- info: 'CedarcProofs.scope_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.scope_eq_rel

/-- info: 'CedarcProofs.action_scope_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.action_scope_eq_rel

/-- info: 'CedarcProofs.effect_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.effect_eq_rel

/-- info: 'CedarcProofs.dominates_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dominates_rel

/-- info: 'CedarcProofs.dominated_before_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dominated_before_rel

/-- info: 'CedarcProofs.drop_dom_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.drop_dom_rel

/-- info: 'CedarcProofs.dedup_conj_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dedup_conj_rel

/-- info: 'CedarcProofs.norm_step_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.norm_step_rel

/-- info: 'CedarcProofs.drop_dominated_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.drop_dominated_rel

/-- info: 'CedarcProofs.Refines.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.Refines.seq

/-- info: 'CedarcProofs.dedup_conj_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dedup_conj_refines

/-- info: 'CedarcProofs.norm_step_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.norm_step_refines

/-- info: 'CedarcProofs.drop_dominated_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.drop_dominated_refines

/-- info: 'CedarcProofs.full_policy_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.full_policy_seq

/-- info: 'CedarcProofs.decision_policy_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decision_policy_seq

/-- info: 'CedarcProofs.full_policy_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.full_policy_rel

/-- info: 'CedarcProofs.decision_policy_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decision_policy_rel

/-- info: 'CedarcProofs.decision_items_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decision_items_rel

/-- info: 'CedarcProofs.full_policies_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.full_policies_rel

/-- info: 'CedarcProofs.decision_policies_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decision_policies_rel

/-- info: 'CedarcProofs.merge_action_step_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.merge_action_step_refines

/-- info: 'CedarcProofs.nop_at_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.nop_at_rel

/-- info: 'CedarcProofs.prefix_counts_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.prefix_counts_rel

/-- info: 'CedarcProofs.new_pos_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.new_pos_rel

/-- info: 'CedarcProofs.remap_tbl_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.remap_tbl_rel

/-- info: 'CedarcProofs.remap_instr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.remap_instr_rel

/-- info: 'CedarcProofs.drop_nop_jumps_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.drop_nop_jumps_rel

/-- info: 'CedarcProofs.drop_nop_jumps_step_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.drop_nop_jumps_step_refines

/-- info: 'CedarcProofs.prog_code_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.prog_code_rel

/-- info: 'CedarcProofs.decision_code3_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decision_code3_rel

/-- info: 'CedarcProofs.full_code3_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.full_code3_rel

/-- info: 'CedarcProofs.decision_path_lower_items_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decision_path_lower_items_rel

/-- info: 'CedarcProofs.drop_empty_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.drop_empty_rel_n

/-- info: 'CedarcProofs.drop_empty_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.drop_empty_rel

/-- info: 'CedarcProofs.phase_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.phase_tree_rel

/-- info: 'CedarcProofs.is_empty_leaf_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.is_empty_leaf_rel

/-- info: 'CedarcProofs.full_code_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.full_code_rel

/-- info: 'CedarcProofs.full_code_rel_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.full_code_rel_steps

/-- info: 'CedarcProofs.decision_code_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decision_code_rel

/-- info: 'CedarcProofs.decision_code_rel_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decision_code_rel_steps

/-- info: 'CedarcProofs.decision_path_code_of_items_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decision_path_code_of_items_rel

/-- info: 'CedarcProofs.decision_prog_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decision_prog_rel

/-- info: 'CedarcProofs.full_prog_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.full_prog_rel

/-- info: 'CedarcProofs.policy_heads_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.policy_heads_rel

/-- info: 'CedarcProofs.kind_prog_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.kind_prog_rel

/-- info: 'CedarcProofs.compile_typed_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_typed_rel

/-- info: 'CedarcProofs.template_link_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.template_link_rel

/-- info: 'CedarcProofs.link_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.link_with_rel

/-- info: 'CedarcProofs.link_all_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.link_all_rel

/-- info: 'CedarcProofs.tinput_linked_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.tinput_linked_rel

/-- info: 'CedarcProofs.trueified_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.trueified_rel

/-- info: 'CedarcProofs.slot_uid_valid_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.slot_uid_valid_rel

/-- info: 'CedarcProofs.slots_valid_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.slots_valid_rel

/-- info: 'CedarcProofs.slot_test_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.slot_test_rel

/-- info: 'CedarcProofs.slot_ff_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.slot_ff_rel

/-- info: 'CedarcProofs.fail_envs_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fail_envs_of_rel

/-- info: 'CedarcProofs.root_types_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.root_types_rel

/-- info: 'CedarcProofs.link_valid_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.link_valid_with_rel

/-- info: 'CedarcProofs.fresh_eid_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fresh_eid_rel

/-- info: 'CedarcProofs.slot_candidates_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.slot_candidates_rel

/-- info: 'CedarcProofs.candidate_envs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.candidate_envs_rel

/-- info: 'CedarcProofs.has_valid_link_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.has_valid_link_with_rel

/-- info: 'CedarcProofs.too_many_candidates_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.too_many_candidates_rel

/-- info: 'CedarcProofs.slot_types_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.slot_types_rel

/-- info: 'CedarcProofs.type_candidates_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_candidates_rel

/-- info: 'CedarcProofs.link_types_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.link_types_with_rel

/-- info: 'CedarcProofs.live_envs_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.live_envs_of_rel

/-- info: 'CedarcProofs.template_info_live_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.template_info_live_rel

/-- info: 'CedarcProofs.template_block_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.template_block_with_rel

/-- info: 'CedarcProofs.template_decision_block_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.template_decision_block_with_rel

/-- info: 'CedarcProofs.forbids_prog_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.forbids_prog_rel

/-- info: 'CedarcProofs.compile_template_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_template_with_rel

/-- info: 'CedarcProofs.link_row_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.link_row_rel

/-- info: 'CedarcProofs.link_rows_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.link_rows_rel

/-- info: 'CedarcProofs.compile_templates_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_templates_with_rel

/-- info: 'CedarcProofs.template_infos_live_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.template_infos_live_rel

/-- info: 'CedarcProofs.check_templates_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.check_templates_rel

/-- info: 'CedarcProofs.check_links_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.check_links_rel

/-- info: 'CedarcProofs.link_heads_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.link_heads_rel

/-- info: 'CedarcProofs.compile_set_t_i_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_set_t_i_rel

/-- info: 'CedarcProofs.links_digest_input_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.links_digest_input_rel

/-- info: 'CedarcProofs.bytes_le_lerel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.bytes_le_lerel

/-- info: 'CedarcProofs.dedup_adj_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dedup_adj_rel

/-- info: 'CedarcProofs.encode_link_types_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_link_types_wrel

/-- info: 'CedarcProofs.encode_links_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_links_wrel

/-- info: 'CedarcProofs.encode_policy_set_t_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_policy_set_t_rel

/-- info: 'CedarcProofs.link_types_section_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.link_types_section_with_rel

/-- info: 'CedarcProofs.compile_policy_set_encoded_h_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_policy_set_encoded_h_rel

/-- info: 'CedarcProofs.read_u32_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.read_u32_rel

/-- info: 'CedarcProofs.read_bytes_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.read_bytes_rel

/-- info: 'CedarcProofs.validate_utf8_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.validate_utf8_ok

/-- info: 'CedarcProofs.read_str_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.read_str_rel

/-- info: 'CedarcProofs.read_list_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.read_list_rel

/-- info: 'CedarcProofs.read_at_end_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.read_at_end_rel

/-- info: 'CedarcProofs.dec_name_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dec_name_rel

/-- info: 'CedarcProofs.rd_node_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_node_rel

/-- info: 'CedarcProofs.rd_entry_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_entry_rel

/-- info: 'CedarcProofs.rd_action_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_action_rel

/-- info: 'CedarcProofs.action_order_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.action_order_rel

/-- info: 'CedarcProofs.rd_schema_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_schema_rel

/-- info: 'CedarcProofs.decode_schema_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decode_schema_rel

/-- info: 'CedarcProofs.eid_ok_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.eid_ok_rel

/-- info: 'CedarcProofs.uid_valid_in_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uid_valid_in_rel

/-- info: 'CedarcProofs.rd_sections_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_sections_loop_rel

/-- info: 'CedarcProofs.rd_template_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_template_rel

/-- info: 'CedarcProofs.rd_row_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_row_rel

/-- info: 'CedarcProofs.rd_rows_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_rows_rel

/-- info: 'CedarcProofs.rd_links_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_links_rel

/-- info: 'CedarcProofs.header_links_ok_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.header_links_ok_ok

/-- info: 'CedarcProofs.rd_split_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_split_rel

/-- info: 'CedarcProofs.split_policy_set_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.split_policy_set_rel

/-- info: 'CedarcProofs.extract_range_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.extract_range_ok

/-- info: 'CedarcProofs.rd_sigs_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_sigs_loop_rel

/-- info: 'CedarcProofs.rd_types_entry_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_types_entry_rel

/-- info: 'CedarcProofs.decode_link_types_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decode_link_types_rel

/-- info: 'CedarcProofs.contains_bytes_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.contains_bytes_rel

/-- info: 'CedarcProofs.fresh_check_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fresh_check_ok

/-- info: 'CedarcProofs.removed_check_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.removed_check_ok

/-- info: 'CedarcProofs.relink_check_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.relink_check_ok

/-- info: 'CedarcProofs.added_row_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.added_row_rel

/-- info: 'CedarcProofs.added_rows_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.added_rows_rel

/-- info: 'CedarcProofs.new_rows_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.new_rows_rel

/-- info: 'CedarcProofs.relink_digest_rows_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.relink_digest_rows_ok

/-- info: 'CedarcProofs.find_section_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.find_section_rel

/-- info: 'CedarcProofs.enc_raw_templates_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.enc_raw_templates_wrel

/-- info: 'CedarcProofs.encode_raw_links_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_raw_links_wrel

/-- info: 'CedarcProofs.encode_header_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_header_wrel

/-- info: 'CedarcProofs.relink_header_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.relink_header_rel

/-- info: 'CedarcProofs.compile_relink_rows_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_relink_rows_ok

/-- info: 'CedarcProofs.compile_relink_1_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_relink_1_ok

/-- info: 'CedarcProofs.compile_relink_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_relink_rel

/-- info: 'CedarcProofs.tblInv_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.tblInv_empty

/-- info: 'CedarcProofs.tblInv_intern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.tblInv_intern

/-- info: 'CedarcProofs.intern_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.intern_rel

/-- info: 'CedarcProofs.rebuild_loop0_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rebuild_loop0_rel

/-- info: 'CedarcProofs.rebuild_loop1_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rebuild_loop1_rel

/-- info: 'CedarcProofs.rebuild_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rebuild_rel

/-- info: 'CedarcProofs.grow_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.grow_rel

/-- info: 'CedarcProofs.best_in_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.best_in_loop_rel

/-- info: 'CedarcProofs.lookup_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lookup_rel

/-- info: 'CedarcProofs.push_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_rel

/-- info: 'CedarcProofs.compile_type_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_type_rel

/-- info: 'CedarcProofs.compile_tables_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_tables_rel

/-- info: 'CedarcProofs.compile_schema_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_schema_rel

/-- info: 'CedarcProofs.witems_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.witems_rel

/-- info: 'CedarcProofs.wlist_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wlist_rel

/-- info: 'CedarcProofs.wnode_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wnode_rel

/-- info: 'CedarcProofs.wentry_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wentry_rel

/-- info: 'CedarcProofs.waction_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.waction_rel

/-- info: 'CedarcProofs.encode_tables_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_tables_rel

/-- info: 'CedarcProofs.encode_schema_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_schema_rel

/-- info: 'CedarcProofs.compile_schema_encoded_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_schema_encoded_rel

/-- info: 'CedarcProofs.tables_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.tables_of_rel

/-- info: 'CedarcProofs.compile_schema_encoded_h_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_schema_encoded_h_rel

/-- info: 'CedarcProofs.rust_cedarc_policy_set_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_policy_set_encoded

/-- info: 'CedarcProofs.rust_cedarc_policy_set_encoded_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_policy_set_encoded_complete

/-- info: 'CedarcProofs.rust_cedarc_accepted_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_accepted_complete

/-- info: 'CedarcProofs.rust_cedarc_policy_set_encoded_c_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_policy_set_encoded_c_complete

/-- info: 'CedarcProofs.rust_cedarc_accepted_c_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_accepted_c_complete

/-- info: 'CedarcProofs.rust_cedarc_accepted_complete_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_accepted_complete_wire

/-- info: 'CedarcProofs.rust_cedarc_accepted_c_complete_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_accepted_c_complete_wire

/-- info: 'CedarcProofs.rust_cedarc_policy_set_encoded_complete_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_policy_set_encoded_complete_wire

/-- info: 'CedarcProofs.rust_cedarc_policy_set_encoded_c_complete_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_policy_set_encoded_c_complete_wire

/-- info: 'CedarcProofs.cedarcCompileMeasS_le_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cedarcCompileMeasS_le_I

/-- info: 'CedarcProofs.cedarcCompileMeasS_le_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cedarcCompileMeasS_le_B

/-- info: 'CedarcProofs.cedarcCompileMeas_le_cedarcCompileMeasS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cedarcCompileMeas_le_cedarcCompileMeasS

/-- info: 'CedarcProofs.cedarcCompileMeasS_le_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cedarcCompileMeasS_le_U

/-- info: 'CedarcProofs.cedarcFormatMeas_le_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cedarcFormatMeas_le_P


/-- info: 'CedarcProofs.SzP.wProg_le_of_PA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzP.wProg_le_of_PA

/-- info: 'CedarcProofs.SzLI.compileProg_arena_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzLI.compileProg_arena_le_sum

/-- info: 'CedarcProofs.SzLI.fullCode_lits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzLI.fullCode_lits

/-- info: 'CedarcProofs.SzLI.decisionCode_lits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzLI.decisionCode_lits

/-- info: 'CedarcProofs.SzLI.forbidsCode_lits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzLI.forbidsCode_lits

/-- info: 'CedarcProofs.SzI.forbidsItems_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzI.forbidsItems_sum_le

/-- info: 'CedarcProofs.SzI.forbidsCode_bound_uids_le_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzI.forbidsCode_bound_uids_le_F

/-- info: 'Cedarc.FullPath.codeOf_boundW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.FullPath.codeOf_boundW

/-- info: 'Cedarc.Pass.dispatchTree_boundW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Pass.dispatchTree_boundW

/-- info: 'Cedarc.Pass.classes_width_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Pass.classes_width_le

/-- info: 'CedarcProofs.fullPolicy_actionScope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fullPolicy_actionScope

/-- info: 'CedarcProofs.fullCode_bound_le_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fullCode_bound_le_W

/-- info: 'CedarcProofs.TypingFF.atype_policy_ff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.TypingFF.atype_policy_ff

/-- info: 'CedarcProofs.TypingFF.mergedIn_annFF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.TypingFF.mergedIn_annFF

/-- info: 'CedarcProofs.TypingFF.environments_acts_contains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.TypingFF.environments_acts_contains

/-- info: 'Cedarc.Pass.classList_width_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Pass.classList_width_le

/-- info: 'Cedarc.Pass.lowerItems_boundW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Pass.lowerItems_boundW

/-- info: 'CedarcProofs.SzDW.decisionLower_boundW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzDW.decisionLower_boundW

/-- info: 'CedarcProofs.SzDW.forbidsLower_boundW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzDW.forbidsLower_boundW

/-- info: 'CedarcProofs.SzU.decisionCode_UW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzU.decisionCode_UW

/-- info: 'CedarcProofs.SzU.forbidsCode_UW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzU.forbidsCode_UW

/-- info: 'CedarcProofs.SzDW.blockLower_boundW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzDW.blockLower_boundW

/-- info: 'CedarcProofs.SzI.tplFullCode_BW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzI.tplFullCode_BW

/-- info: 'CedarcProofs.SzI.tplDecLower_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzI.tplDecLower_le

/-- info: 'CedarcProofs.SzU.tplFullCode_UW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzU.tplFullCode_UW

/-- info: 'CedarcProofs.SzU.tplDecCode_UW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzU.tplDecCode_UW

/-- info: 'CedarcProofs.SzI.decisionLower_le_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzI.decisionLower_le_W

/-- info: 'CedarcProofs.SzI.forbidsLower_le_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzI.forbidsLower_le_W

/-- info: 'CedarcProofs.SzU.lowerItems_mergeMeas_le_Ub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzU.lowerItems_mergeMeas_le_Ub

/-- info: 'CedarcProofs.SzI.compileSetT_templates_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzI.compileSetT_templates_sum

/-- info: 'CedarcProofs.SzA.compileAtL_litsS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzA.compileAtL_litsS

/-- info: 'CedarcProofs.SzA.asmX_litsS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzA.asmX_litsS

/-- info: 'CedarcProofs.SzA.asm_lits_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzA.asm_lits_sub

/-- info: 'CedarcProofs.SzU.codeLits_inCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzU.codeLits_inCount

/-- info: 'CedarcProofs.SzU.codeOf_lits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzU.codeOf_lits_le

/-- info: 'CedarcProofs.SzU.codeOfItems_lits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzU.codeOfItems_lits_le

/-- info: 'CedarcProofs.SzU.codeLits_mergeAction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzU.codeLits_mergeAction_le

/-- info: 'CedarcProofs.SzU.fullCode_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzU.fullCode_L

/-- info: 'CedarcProofs.SzU.decisionCode_LW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzU.decisionCode_LW

/-- info: 'CedarcProofs.SzU.forbidsCode_LW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzU.forbidsCode_LW

/-- info: 'CedarcProofs.SzU.tplFullCode_LW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzU.tplFullCode_LW

/-- info: 'CedarcProofs.SzU.tplDecCode_LW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzU.tplDecCode_LW

/-- info: 'CedarcProofs.SzA.seedLitsList_size_le5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzA.seedLitsList_size_le5

/-- info: 'CedarcProofs.seedLits_size_le5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.seedLits_size_le5

/-- info: 'CedarcProofs.SzI.compileProg_arena_le_lits5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzI.compileProg_arena_le_lits5

/-- info: 'CedarcProofs.SzQ.asm_psum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzQ.asm_psum_le

/-- info: 'CedarcProofs.SzP.psum_progCode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzP.psum_progCode

/-- info: 'CedarcProofs.SzP.wInstr_toP_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzP.wInstr_toP_Q

/-- info: 'CedarcProofs.SzP.sum_wire_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzP.sum_wire_Q

/-- info: 'CedarcProofs.SzP.wProg_LQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzP.wProg_LQ

/-- info: 'CedarcProofs.slotCandidates_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.slotCandidates_length_le

/-- info: 'CedarcProofs.candidateEnvs_length_usize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.candidateEnvs_length_usize

/-- info: 'CedarcProofs.rust_cedarc_decompile_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_decompile_complete

/-- info: 'CedarcProofs.rust_cedarc_decompile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_decompile

/-- info: 'CedarcProofs.rust_cedarc_policy_set_encoded_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_policy_set_encoded_c

/-- info: 'CedarcProofs.rust_cedarc_schema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_schema

/-- info: 'CedarcProofs.rust_cedarc_schema_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_schema_sorted

/-- info: 'CedarcProofs.rust_cedarc_relink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_relink

/-- info: 'CedarcProofs.compilePolicySetEncodedH_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compilePolicySetEncodedH_set

/-- info: 'CedarcProofs.rust_cedarc_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_accepted

/-- info: 'CedarcProofs.rust_cedarc_authorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_authorization

/-- info: 'CedarcProofs.rust_cedarc_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_decision

/-- info: 'CedarcProofs.rust_cedarc_accepted_compiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_accepted_compiles

/-- info: 'CedarcProofs.isAuthorizedP_linksDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.isAuthorizedP_linksDigest

/-- info: 'CedarcProofs.decideP_linksDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decideP_linksDigest

/-- info: 'CedarcProofs.rust_tables_of_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_tables_of_total

/-- info: 'CedarcProofs.rust_tables_of_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_tables_of_ok_iff

/-- info: 'CedarcProofs.rust_tables_of_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_tables_of_fails

/-- info: 'CedarcProofs.environments_le_usize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.environments_le_usize

/-- info: 'CedarcProofs.applies_le_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.applies_le_encoded

/-- info: 'CedarcProofs.rust_cedarc_schema_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_schema_total

/-- info: 'CedarcProofs.rust_cedarc_schema_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_schema_complete

/-- info: 'CedarcProofs.rust_cedarc_schema_complete_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rust_cedarc_schema_complete_size

/-- info: 'CedarcProofs.SchOk.schemaMeas_le_schemaSize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SchOk.schemaMeas_le_schemaSize

/-- info: 'CedarcProofs.encodePolicySet_size_le_wireMeasL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encodePolicySet_size_le_wireMeasL

/-- info: 'CedarcProofs.compilePolicySetEncodedH_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compilePolicySetEncodedH_ok

/-- info: 'CedarcProofs.utf8_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.utf8_at_zero

/-- info: 'CedarcProofs.utf8_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.utf8_at_spec

/-- info: 'CedarcProofs.u8_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.u8_tot

/-- info: 'CedarcProofs.u32_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.u32_tot

/-- info: 'CedarcProofs.extract_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.extract_loop_spec

/-- info: 'CedarcProofs.bytes_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.bytes_tot

/-- info: 'CedarcProofs.validate_utf8_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.validate_utf8_loop_true

/-- info: 'CedarcProofs.run_bind_ok_inv' does not depend on any axioms -/
#guard_msgs in #print axioms CedarcProofs.run_bind_ok_inv

/-- info: 'CedarcProofs.str_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.str_tot

/-- info: 'CedarcProofs.items_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.items_tot

/-- info: 'CedarcProofs.list_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.list_tot

/-- info: 'CedarcProofs.at_end_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.at_end_tot

/-- info: 'CedarcProofs.spec_ok_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.spec_ok_exists

/-- info: 'CedarcProofs.vec_len_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vec_len_le

/-- info: 'CedarcProofs.push_bytes_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_bytes_loop_spec

/-- info: 'CedarcProofs.bytes_eq_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.bytes_eq_loop_spec

/-- info: 'CedarcProofs.path_eq_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.path_eq_loop_spec

/-- info: 'CedarcProofs.bytes_lt_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.bytes_lt_loop_spec

/-- info: 'CedarcProofs.clone_path_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_path_loop_spec

/-- info: 'CedarcProofs.spec_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.spec_of_ok

/-- info: 'CedarcProofs.clone_uids_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_uids_loop_spec

/-- info: 'CedarcProofs.path_lt_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.path_lt_loop_spec

/-- info: 'CedarcProofs.uids_sorted_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uids_sorted_loop_spec

/-- info: 'CedarcProofs.keys_sorted_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.keys_sorted_loop_spec

/-- info: 'CedarcProofs.hash_bytes_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.hash_bytes_loop_spec

/-- info: 'CedarcProofs.hash_path_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.hash_path_loop_spec

/-- info: 'CedarcProofs.hash_fields_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.hash_fields_loop_spec

/-- info: 'CedarcProofs.node_fields_eq_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.node_fields_eq_loop_spec

/-- info: 'CedarcProofs.fields_below_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fields_below_loop_spec

/-- info: 'CedarcProofs.best_in_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.best_in_loop_spec

/-- info: 'CedarcProofs.rebuild_loop0_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rebuild_loop0_spec

/-- info: 'CedarcProofs.forall_mem_set' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.forall_mem_set

/-- info: 'CedarcProofs.getElem_len_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.getElem_len_le

/-- info: 'CedarcProofs.rebuild_loop1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rebuild_loop1_spec

/-- info: 'CedarcProofs.push_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_size

/-- info: 'CedarcProofs.intern_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.intern_total

/-- info: 'CedarcProofs.index_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.index_ok

/-- info: 'CedarcProofs.add1_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.add1_ok

/-- info: 'CedarcProofs.push_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_ok

/-- info: 'CedarcProofs.actEids_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.actEids_cons

/-- info: 'CedarcProofs.action_eids_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.action_eids_loop_total

/-- info: 'CedarcProofs.find_ets_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.find_ets_loop_spec

/-- info: 'CedarcProofs.eids_of_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.eids_of_total

/-- info: 'CedarcProofs.fits_of_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fits_of_prefix

/-- info: 'CedarcProofs.intern_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.intern_prefix

/-- info: 'CedarcProofs.intern_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.intern_mem

/-- info: 'CedarcProofs.prefix_of_intern_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.prefix_of_intern_eq

/-- info: 'CedarcProofs.compileType_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compileType_prefix

/-- info: 'CedarcProofs.compileFields_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compileFields_prefix

/-- info: 'CedarcProofs.intern_ok_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.intern_ok_total

/-- info: 'CedarcProofs.compile_fields_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_fields_loop_total

/-- info: 'CedarcProofs.compile_record_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_record_total

/-- info: 'CedarcProofs.compile_type_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_type_total

/-- info: 'CedarcProofs.entityNodes_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entityNodes_prefix

/-- info: 'CedarcProofs.compileTags_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compileTags_prefix

/-- info: 'CedarcProofs.compileEntry_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compileEntry_prefix

/-- info: 'CedarcProofs.compileAction_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compileAction_prefix

/-- info: 'CedarcProofs.compileEntries_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compileEntries_prefix

/-- info: 'CedarcProofs.compileActions_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compileActions_prefix

/-- info: 'CedarcProofs.entity_nodes_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entity_nodes_loop_total

/-- info: 'CedarcProofs.entity_nodes_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entity_nodes_total

/-- info: 'CedarcProofs.max_depth_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.max_depth_ok

/-- info: 'CedarcProofs.compile_tags_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_tags_total

/-- info: 'CedarcProofs.compile_std_entry_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_std_entry_total

/-- info: 'CedarcProofs.compile_enum_entry_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_enum_entry_total

/-- info: 'CedarcProofs.compile_entry_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_entry_total

/-- info: 'CedarcProofs.compile_action_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_action_total

/-- info: 'CedarcProofs.compile_entries_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_entries_loop_total

/-- info: 'CedarcProofs.compile_actions_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_actions_loop_total

/-- info: 'CedarcProofs.compile_tables_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_tables_total

/-- info: 'CedarcProofs.size_eq_length' does not depend on any axioms -/
#guard_msgs in #print axioms CedarcProofs.size_eq_length

/-- info: 'CedarcProofs.size_pushU8' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.size_pushU8

/-- info: 'CedarcProofs.size_pushU32' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.size_pushU32

/-- info: 'CedarcProofs.size_pushBytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.size_pushBytes

/-- info: 'CedarcProofs.wu32_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wu32_grows

/-- info: 'CedarcProofs.wu32_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wu32_total

/-- info: 'CedarcProofs.wstr_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wstr_grows

/-- info: 'CedarcProofs.wstr_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wstr_total

/-- info: 'CedarcProofs.witems_grows' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.witems_grows

/-- info: 'CedarcProofs.wlist_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wlist_grows

/-- info: 'CedarcProofs.witems_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.witems_total

/-- info: 'CedarcProofs.wlist_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wlist_total

/-- info: 'CedarcProofs.esc_comp_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.esc_comp_loop_total

/-- info: 'CedarcProofs.enc_name_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.enc_name_total

/-- info: 'CedarcProofs.bind_ok_ex' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.bind_ok_ex

/-- info: 'CedarcProofs.wu32_size' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.wu32_size

/-- info: 'CedarcProofs.wstr_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wstr_size

/-- info: 'CedarcProofs.wstr_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wstr_wtot

/-- info: 'CedarcProofs.wu32_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wu32_wtot

/-- info: 'CedarcProofs.weids_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.weids_grows

/-- info: 'CedarcProofs.weids_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.weids_total

/-- info: 'CedarcProofs.wrel_of_total' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.wrel_of_total

/-- info: 'CedarcProofs.wfield_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wfield_grows

/-- info: 'CedarcProofs.wfield_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wfield_total

/-- info: 'CedarcProofs.wfield_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wfield_wtot

/-- info: 'CedarcProofs.wnode_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wnode_grows

/-- info: 'CedarcProofs.push_u8_ok_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_u8_ok_ex

/-- info: 'CedarcProofs.wnode_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wnode_total

/-- info: 'CedarcProofs.wnode_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wnode_wtot

/-- info: 'CedarcProofs.wentry_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wentry_grows

/-- info: 'CedarcProofs.wentry_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wentry_total

/-- info: 'CedarcProofs.wentry_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wentry_wtot

/-- info: 'CedarcProofs.wuid_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wuid_grows

/-- info: 'CedarcProofs.wuid_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wuid_total

/-- info: 'CedarcProofs.wuid_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wuid_wtot

/-- info: 'CedarcProofs.waction_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.waction_grows

/-- info: 'CedarcProofs.waction_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.waction_total

/-- info: 'CedarcProofs.waction_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.waction_wtot

/-- info: 'CedarcProofs.usize_max_ge' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.usize_max_ge

/-- info: 'CedarcProofs.encodeTables_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encodeTables_fits

/-- info: 'CedarcProofs.encode_tables_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_tables_grows

/-- info: 'CedarcProofs.compile_schema_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_schema_total

/-- info: 'CedarcProofs.encode_schema_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_schema_total

/-- info: 'CedarcProofs.compile_schema_encoded_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_schema_encoded_total

/-- info: 'CedarcProofs.wu32_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wu32_shift

/-- info: 'CedarcProofs.wstr_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wstr_shift

/-- info: 'CedarcProofs.witems_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.witems_shift

/-- info: 'CedarcProofs.wlist_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wlist_shift

/-- info: 'CedarcProofs.pushU8_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.pushU8_shift

/-- info: 'CedarcProofs.weids_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.weids_shift

/-- info: 'CedarcProofs.wfield_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wfield_shift

/-- info: 'CedarcProofs.wnode_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wnode_shift

/-- info: 'CedarcProofs.wentry_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wentry_shift

/-- info: 'CedarcProofs.wuid_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wuid_shift

/-- info: 'CedarcProofs.waction_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.waction_shift

/-- info: 'CedarcProofs.encodeTables_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encodeTables_shift

/-- info: 'CedarcProofs.tablesOf_size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.tablesOf_size_le

/-- info: 'CedarcProofs.merge_loop0_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.merge_loop0_total

/-- info: 'CedarcProofs.merge_loop1_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.merge_loop1_total

/-- info: 'CedarcProofs.merge_loop2_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.merge_loop2_total

/-- info: 'CedarcProofs.merge_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.merge_total

/-- info: 'CedarcProofs.sort_range_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sort_range_total

/-- info: 'CedarcProofs.merge_sort_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.merge_sort_total

/-- info: 'CedarcProofs.bytes_le_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.bytes_le_loop_spec

/-- info: 'CedarcProofs.order_le_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.order_le_spec

/-- info: 'CedarcProofs.range_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.range_loop_spec

/-- info: 'CedarcProofs.uid_key_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uid_key_total

/-- info: 'CedarcProofs.action_keys_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.action_keys_loop_total

/-- info: 'CedarcProofs.action_order_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.action_order_total

/-- info: 'CedarcProofs.witems_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.witems_mem

/-- info: 'CedarcProofs.witems_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.witems_len

/-- info: 'CedarcProofs.wlist_items' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.wlist_items

/-- info: 'CedarcProofs.wnode_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wnode_fits

/-- info: 'CedarcProofs.wnode_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wnode_adds

/-- info: 'CedarcProofs.waction_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.waction_key

/-- info: 'CedarcProofs.encode_tables_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_tables_total

/-- info: 'CedarcProofs.tables_of_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.tables_of_total

/-- info: 'CedarcProofs.uid_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uid_eq_spec

/-- info: 'CedarcProofs.uids_contain_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uids_contain_loop_spec

/-- info: 'CedarcProofs.find_acts_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.find_acts_loop_spec

/-- info: 'CedarcProofs.names_contain_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.names_contain_loop_spec

/-- info: 'CedarcProofs.action_type_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.action_type_loop_spec

/-- info: 'CedarcProofs.acts_contain_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.acts_contain_loop_spec

/-- info: 'CedarcProofs.fields_sorted_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fields_sorted_loop_spec

/-- info: 'CedarcProofs.names_sorted_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.names_sorted_loop_spec

/-- info: 'CedarcProofs.eids_sorted_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.eids_sorted_loop_spec

/-- info: 'CedarcProofs.ets_sorted_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ets_sorted_loop_spec

/-- info: 'CedarcProofs.acts_sorted_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.acts_sorted_loop_spec

/-- info: 'CedarcProofs.uids_subset_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uids_subset_loop_spec

/-- info: 'CedarcProofs.transitive_from_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.transitive_from_loop_spec

/-- info: 'CedarcProofs.transitive_action_hierarchy_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.transitive_action_hierarchy_loop_spec

/-- info: 'CedarcProofs.acyclic_action_hierarchy_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.acyclic_action_hierarchy_loop_spec

/-- info: 'CedarcProofs.ancestors_actions_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ancestors_actions_loop_spec

/-- info: 'CedarcProofs.ancestors_declared_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ancestors_declared_loop_spec

/-- info: 'CedarcProofs.entity_type_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entity_type_wf_spec

/-- info: 'CedarcProofs.entity_types_wf_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entity_types_wf_loop_spec

/-- info: 'CedarcProofs.fields_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fields_loop_total

/-- info: 'CedarcProofs.cedar_type_lifted_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cedar_type_lifted_total

/-- info: 'CedarcProofs.cedar_type_wf_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cedar_type_wf_total

/-- info: 'CedarcProofs.entity_schema_wf_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entity_schema_wf_loop_spec

/-- info: 'CedarcProofs.action_schema_wf_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.action_schema_wf_loop_spec

/-- info: 'CedarcProofs.cty_eq_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cty_eq_total

/-- info: 'CedarcProofs.names_contain_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.names_contain_spec

/-- info: 'CedarcProofs.find_acts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.find_acts_spec

/-- info: 'CedarcProofs.schema_wf_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.schema_wf_loop_spec

/-- info: 'CedarcProofs.clone_cty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_cty_spec

/-- info: 'CedarcProofs.push_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_loop_total

/-- info: 'CedarcProofs.request_types_loop0_loop0_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.request_types_loop0_loop0_total

/-- info: 'CedarcProofs.request_types_loop0_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.request_types_loop0_total

/-- info: 'CedarcProofs.environments_loop0_loop0_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.environments_loop0_loop0_total

/-- info: 'CedarcProofs.environments_loop0_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.environments_loop0_total

/-- info: 'CedarcProofs.environments_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.environments_total

/-- info: 'CedarcProofs.schema_wf_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.schema_wf_total

/-- info: 'CedarcProofs.product_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.product_length

/-- info: 'CedarcProofs.envCount_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.envCount_rel

/-- info: 'CedarcProofs.envCount_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.envCount_eq

/-- info: 'CedarcProofs.anyLinkSatIn_linksDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.anyLinkSatIn_linksDigest

/-- info: 'CedarcProofs.vec_new_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.vec_new_val

/-- info: 'CedarcProofs.push_u8_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_u8_spec

/-- info: 'CedarcProofs.push_u32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_u32_spec

/-- info: 'CedarcProofs.push_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_bytes_spec

/-- info: 'CedarcProofs.bytes_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.bytes_eq_spec

/-- info: 'CedarcProofs.path_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.path_eq_spec

/-- info: 'CedarcProofs.name_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.name_eq_spec

/-- info: 'CedarcProofs.clone_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_bytes_spec

/-- info: 'CedarcProofs.clone_path_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_path_spec

/-- info: 'CedarcProofs.clone_name_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_name_spec

/-- info: 'CedarcProofs.clone_uid_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_uid_spec

/-- info: 'CedarcProofs.clone_uids_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_uids_spec

/-- info: 'CedarcProofs.name_lt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.name_lt_spec

/-- info: 'CedarcProofs.uid_lt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uid_lt_spec

/-- info: 'CedarcProofs.uids_sorted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uids_sorted_spec

/-- info: 'CedarcProofs.hash_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.hash_word_spec

/-- info: 'CedarcProofs.hash_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.hash_bytes_spec

/-- info: 'CedarcProofs.hash_path_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.hash_path_spec

/-- info: 'CedarcProofs.hash_fields_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.hash_fields_spec

/-- info: 'CedarcProofs.node_hash_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.node_hash_spec

/-- info: 'CedarcProofs.node_fields_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.node_fields_eq_spec

/-- info: 'CedarcProofs.eids_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.eids_eq_spec

/-- info: 'CedarcProofs.node_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.node_eq_spec

/-- info: 'CedarcProofs.node_below_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.node_below_spec

/-- info: 'CedarcProofs.lookup_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lookup_spec

/-- info: 'CedarcProofs.rebuild_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rebuild_spec

/-- info: 'CedarcProofs.grow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.grow_spec

/-- info: 'CedarcProofs.push_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_spec

/-- info: 'CedarcProofs.rc_deref_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rc_deref_spec

/-- info: 'CedarcProofs.rc_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rc_new_spec

/-- info: 'CedarcProofs.rc_clone_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rc_clone_spec

/-- info: 'CedarcProofs.find_ets_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.find_ets_spec

/-- info: 'CedarcProofs.action_type_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.action_type_spec

/-- info: 'CedarcProofs.ets_contain_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ets_contain_spec

/-- info: 'CedarcProofs.acts_contain_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.acts_contain_spec

/-- info: 'CedarcProofs.fields_sorted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fields_sorted_spec

/-- info: 'CedarcProofs.names_sorted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.names_sorted_spec

/-- info: 'CedarcProofs.eids_sorted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.eids_sorted_spec

/-- info: 'CedarcProofs.ets_sorted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ets_sorted_spec

/-- info: 'CedarcProofs.acts_sorted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.acts_sorted_spec

/-- info: 'CedarcProofs.cedar_type_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cedar_type_wf_spec

/-- info: 'CedarcProofs.cedar_type_lifted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cedar_type_lifted_spec

/-- info: 'CedarcProofs.record_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.record_wf_spec

/-- info: 'CedarcProofs.fields_lifted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fields_lifted_spec

/-- info: 'CedarcProofs.record_wf_lifted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.record_wf_lifted_spec

/-- info: 'CedarcProofs.acyclic_action_hierarchy_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.acyclic_action_hierarchy_spec

/-- info: 'CedarcProofs.transitive_action_hierarchy_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.transitive_action_hierarchy_spec

/-- info: 'CedarcProofs.ancestors_actions_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ancestors_actions_spec

/-- info: 'CedarcProofs.ancestors_declared_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ancestors_declared_spec

/-- info: 'CedarcProofs.entity_types_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entity_types_wf_spec

/-- info: 'CedarcProofs.standard_entry_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.standard_entry_wf_spec

/-- info: 'CedarcProofs.entry_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entry_wf_spec

/-- info: 'CedarcProofs.entity_schema_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entity_schema_wf_spec

/-- info: 'CedarcProofs.action_entry_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.action_entry_wf_spec

/-- info: 'CedarcProofs.action_schema_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.action_schema_wf_spec

/-- info: 'CedarcProofs.fields_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fields_eq_spec

/-- info: 'CedarcProofs.request_type_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.request_type_wf_spec

/-- info: 'CedarcProofs.clone_fields_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_fields_spec

/-- info: 'CedarcProofs.clone_names_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_names_spec

/-- info: 'CedarcProofs.clone_entry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_entry_spec

/-- info: 'CedarcProofs.clone_act_entry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_act_entry_spec

/-- info: 'CedarcProofs.clone_ets_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_ets_spec

/-- info: 'CedarcProofs.clone_acts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_acts_spec

/-- info: 'CedarcProofs.names_eq_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.names_eq_loop_spec

/-- info: 'CedarcProofs.names_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.names_eq_spec

/-- info: 'CedarcProofs.contains_bytes_from_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.contains_bytes_from_loop_spec

/-- info: 'CedarcProofs.contains_bytes_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.contains_bytes_loop_spec

/-- info: 'CedarcProofs.any_row_id_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.any_row_id_loop_spec

/-- info: 'CedarcProofs.find_raw_template_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.find_raw_template_loop_spec

/-- info: 'CedarcProofs.sigs_contain_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sigs_contain_loop_spec

/-- info: 'CedarcProofs.find_ety_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.find_ety_loop_spec

/-- info: 'CedarcProofs.any_action_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.any_action_loop_spec

/-- info: 'CedarcProofs.slot_env_find_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.slot_env_find_loop_spec

/-- info: 'CedarcProofs.eid_ok_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.eid_ok_spec

/-- info: 'CedarcProofs.find_ety_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.find_ety_spec

/-- info: 'CedarcProofs.any_action_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.any_action_spec

/-- info: 'CedarcProofs.entity_valid_in_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entity_valid_in_spec

/-- info: 'CedarcProofs.uid_valid_in_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uid_valid_in_spec

/-- info: 'CedarcProofs.slot_env_find_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.slot_env_find_spec

/-- info: 'CedarcProofs.sigs_contain_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sigs_contain_spec

/-- info: 'CedarcProofs.contains_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.contains_bytes_spec

/-- info: 'CedarcProofs.contains_bytes_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.contains_bytes_from_spec

/-- info: 'CedarcProofs.any_row_id_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.any_row_id_spec

/-- info: 'CedarcProofs.find_raw_template_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.find_raw_template_spec

/-- info: 'CedarcProofs.fresh_check_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fresh_check_loop_tot

/-- info: 'CedarcProofs.policy_ids_take_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.policy_ids_take_loop_spec

/-- info: 'CedarcProofs.policy_ids_take_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.policy_ids_take_spec

/-- info: 'CedarcProofs.raw_template_ids_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.raw_template_ids_loop_spec

/-- info: 'CedarcProofs.raw_template_ids_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.raw_template_ids_spec

/-- info: 'CedarcProofs.kept_ids_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.kept_ids_loop_spec

/-- info: 'CedarcProofs.kept_ids_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.kept_ids_spec

/-- info: 'CedarcProofs.added_ids_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.added_ids_loop_spec

/-- info: 'CedarcProofs.added_ids_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.added_ids_spec

/-- info: 'CedarcProofs.removed_check_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.removed_check_loop_tot

/-- info: 'CedarcProofs.forM_ok_all' does not depend on any axioms -/
#guard_msgs in #print axioms CedarcProofs.forM_ok_all

/-- info: 'CedarcProofs.relink_check_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.relink_check_tot

/-- info: 'CedarcProofs.encode_header_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_header_grows

/-- info: 'CedarcProofs.compile_relink_2_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_relink_2_tot

/-- info: 'CedarcProofs.mapM_length_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.mapM_length_ok

/-- info: 'CedarcProofs.relinkStage1_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.relinkStage1_inv

/-- info: 'CedarcProofs.compileRelink_ok_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compileRelink_ok_inv

/-- info: 'CedarcProofs.u32_eq_size' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.u32_eq_size

/-- info: 'CedarcProofs.foldE_uidStep_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.foldE_uidStep_size

/-- info: 'CedarcProofs.rowStep_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rowStep_size

/-- info: 'CedarcProofs.linkStep_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.linkStep_size

/-- info: 'CedarcProofs.digest_rows_size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.digest_rows_size_le

/-- info: 'CedarcProofs.encodeRawLinks_size_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encodeRawLinks_size_inv

/-- info: 'CedarcProofs.relinkStage1_input_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.relinkStage1_input_le

/-- info: 'CedarcProofs.compile_relink_total_of_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_relink_total_of_decode

/-- info: 'CedarcProofs.bytes_eq_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.bytes_eq_true

/-- info: 'CedarcProofs.rd_row_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_row_tot

/-- info: 'CedarcProofs.rd_rows_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_rows_loop_tot

/-- info: 'CedarcProofs.rd_rows_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_rows_tot

/-- info: 'CedarcProofs.rest_len_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rest_len_ex

/-- info: 'CedarcProofs.rd_forbids_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_forbids_tot

/-- info: 'CedarcProofs.rd_template_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_template_inst_tot

/-- info: 'CedarcProofs.items_tot_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.items_tot_rel

/-- info: 'CedarcProofs.rd_links_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_links_tot

/-- info: 'CedarcProofs.row_effect_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.row_effect_ex

/-- info: 'CedarcProofs.effect_eq_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.effect_eq_true

/-- info: 'CedarcProofs.header_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.header_loop_tot

/-- info: 'CedarcProofs.nat_sub_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.nat_sub_ex

/-- info: 'CedarcProofs.header_links_ok_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.header_links_ok_tot

/-- info: 'CedarcProofs.cepa_magic_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cepa_magic_ex

/-- info: 'CedarcProofs.lift_run'_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lift_run'_inv

/-- info: 'CedarcProofs.rd_sections_tot_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_sections_tot_rel

/-- info: 'CedarcProofs.rd_split_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_split_tot

/-- info: 'CedarcProofs.split_policy_set_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.split_policy_set_tot

/-- info: 'CedarcProofs.usub_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.usub_ex

/-- info: 'CedarcProofs.go_decB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.go_decB

/-- info: 'CedarcProofs.uadd_ex'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uadd_ex'

/-- info: 'CedarcProofs.decB_colon_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.decB_colon_other

/-- info: 'CedarcProofs.usize_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.usize_two

/-- info: 'CedarcProofs.vbs_push' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.vbs_push

/-- info: 'CedarcProofs.dec_name_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dec_name_loop_tot

/-- info: 'CedarcProofs.dec_name_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dec_name_tot

/-- info: 'CedarcProofs.rd_name_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_name_tot

/-- info: 'CedarcProofs.rd_name_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_name_inst_tot

/-- info: 'CedarcProofs.rd_uid_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_uid_tot

/-- info: 'CedarcProofs.rd_uid_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_uid_inst_tot

/-- info: 'CedarcProofs.rd_str_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_str_inst_tot

/-- info: 'CedarcProofs.tot_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.tot_rel

/-- info: 'CedarcProofs.u8_tot_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.u8_tot_rel

/-- info: 'CedarcProofs.u32_tot_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.u32_tot_rel

/-- info: 'CedarcProofs.str_tot_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.str_tot_rel

/-- info: 'CedarcProofs.bytes_tot_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.bytes_tot_rel

/-- info: 'CedarcProofs.u8_eq_of_toU8' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.u8_eq_of_toU8

/-- info: 'CedarcProofs.rd_effect_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_effect_tot

/-- info: 'CedarcProofs.rd_test_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_test_tot

/-- info: 'CedarcProofs.rd_kind_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_kind_tot

/-- info: 'CedarcProofs.rd_policy_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_policy_tot

/-- info: 'CedarcProofs.rd_policy_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_policy_inst_tot

/-- info: 'CedarcProofs.lift_error_bind_run' does not depend on any axioms -/
#guard_msgs in #print axioms CedarcProofs.lift_error_bind_run

/-- info: 'CedarcProofs.rd_sections_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_sections_loop_tot

/-- info: 'CedarcProofs.rd_sections_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_sections_tot

/-- info: 'CedarcProofs.uadd_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uadd_ex

/-- info: 'CedarcProofs.slot_count_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.slot_count_tot

/-- info: 'CedarcProofs.throw_bind_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.throw_bind_run

/-- info: 'CedarcProofs.rd_template_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_template_tot

/-- info: 'CedarcProofs.mapM_ok_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.mapM_ok_mem

/-- info: 'CedarcProofs.slot_uids_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.slot_uids_loop_tot

/-- info: 'CedarcProofs.uids_valid_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uids_valid_loop_tot

/-- info: 'CedarcProofs.uid_types_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uid_types_loop_spec

/-- info: 'CedarcProofs.uid_types_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uid_types_spec

/-- info: 'CedarcProofs.added_row_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.added_row_tot

/-- info: 'CedarcProofs.added_rows_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.added_rows_loop_tot

/-- info: 'CedarcProofs.added_rows_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.added_rows_tot

/-- info: 'CedarcProofs.clone_plink_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_plink_spec

/-- info: 'CedarcProofs.new_rows_loop1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.new_rows_loop1_spec

/-- info: 'CedarcProofs.relink_digest_rows_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.relink_digest_rows_loop_tot

/-- info: 'CedarcProofs.relink_digest_rows_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.relink_digest_rows_tot

/-- info: 'CedarcProofs.find_section_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.find_section_loop_spec

/-- info: 'CedarcProofs.find_section_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.find_section_spec

/-- info: 'CedarcProofs.vec_eq_of_rbytes' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.vec_eq_of_rbytes

/-- info: 'CedarcProofs.compile_relink_rows_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_relink_rows_tot

/-- info: 'CedarcProofs.compile_relink_1_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_relink_1_tot

/-- info: 'CedarcProofs.effect_code_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.effect_code_ex

/-- info: 'CedarcProofs.kind_code_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.kind_code_ex

/-- info: 'CedarcProofs.slot_test_code_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.slot_test_code_ex

/-- info: 'CedarcProofs.foldE_len_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.foldE_len_le

/-- info: 'CedarcProofs.foldE_mem_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.foldE_mem_le

/-- info: 'CedarcProofs.polStep_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.polStep_ge

/-- info: 'CedarcProofs.polStep_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.polStep_grows

/-- info: 'CedarcProofs.secStep_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.secStep_ge

/-- info: 'CedarcProofs.secStep_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.secStep_grows

/-- info: 'CedarcProofs.encode_policies_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_policies_total_w

/-- info: 'CedarcProofs.sections_body_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sections_body_total_w

/-- info: 'CedarcProofs.encode_sections_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_sections_total_w

/-- info: 'CedarcProofs.encode_metadata_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_metadata_total_w

/-- info: 'CedarcProofs.str_eq_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.str_eq_size

/-- info: 'CedarcProofs.encRawTemplate_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encRawTemplate_ge

/-- info: 'CedarcProofs.encRawTemplate_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encRawTemplate_grows

/-- info: 'CedarcProofs.enc_raw_template_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.enc_raw_template_total_w

/-- info: 'CedarcProofs.linkStep_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.linkStep_ge

/-- info: 'CedarcProofs.linkStep_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.linkStep_grows

/-- info: 'CedarcProofs.encode_link_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_link_total_w

/-- info: 'CedarcProofs.encode_link_rows_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_link_rows_total_w

/-- info: 'CedarcProofs.enc_raw_templates_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.enc_raw_templates_total_w

/-- info: 'CedarcProofs.encode_raw_links_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_raw_links_total_w

/-- info: 'CedarcProofs.encode_header_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_header_total_w

/-- info: 'CedarcProofs.encode_header_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_header_ge

/-- info: 'CedarcProofs.relink_header_loop0_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.relink_header_loop0_spec

/-- info: 'CedarcProofs.relink_header_loop1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.relink_header_loop1_spec

/-- info: 'CedarcProofs.relink_header_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.relink_header_total

/-- info: 'CedarcProofs.clone_sections_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_sections_loop_spec

/-- info: 'CedarcProofs.with_section_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.with_section_ex

/-- info: 'CedarcProofs.secStep_ge8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.secStep_ge8

/-- info: 'CedarcProofs.encodeMetadata_sections_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encodeMetadata_sections_le

/-- info: 'CedarcProofs.extract_range_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.extract_range_ex

/-- info: 'CedarcProofs.rd_sigs_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_sigs_loop_tot

/-- info: 'CedarcProofs.run'_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.run'_inv

/-- info: 'CedarcProofs.rd_types_entry_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_types_entry_tot

/-- info: 'CedarcProofs.rd_types_entries_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_types_entries_loop_tot

/-- info: 'CedarcProofs.decode_link_types_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decode_link_types_tot

/-- info: 'CedarcProofs.clone_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_loop_total

/-- info: 'CedarcProofs.clone_bytes_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_bytes_total

/-- info: 'CedarcProofs.clone_path_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_path_total

/-- info: 'CedarcProofs.clone_name_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_name_total

/-- info: 'CedarcProofs.clone_uid_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_uid_total

/-- info: 'CedarcProofs.clone_prim_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_prim_total

/-- info: 'CedarcProofs.clone_var_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_var_total

/-- info: 'CedarcProofs.clone_pat_elem_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_pat_elem_total

/-- info: 'CedarcProofs.clone_pattern_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_pattern_total

/-- info: 'CedarcProofs.clone_unary_op_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_unary_op_total

/-- info: 'CedarcProofs.clone_binary_op_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_binary_op_total

/-- info: 'CedarcProofs.clone_ext_fun_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_ext_fun_total

/-- info: 'CedarcProofs.clone_bt_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_bt_total

/-- info: 'CedarcProofs.clone_ext_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_ext_total

/-- info: 'CedarcProofs.clone_expr_total_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_expr_total_n

/-- info: 'CedarcProofs.clone_expr_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_expr_total

/-- info: 'CedarcProofs.clone_cty_total_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_cty_total_n

/-- info: 'CedarcProofs.clone_cty_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_cty_total

/-- info: 'CedarcProofs.clone_fields_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_fields_total

/-- info: 'CedarcProofs.clone_key_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_key_total

/-- info: 'CedarcProofs.clone_cap_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_cap_total

/-- info: 'CedarcProofs.clone_caps_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_caps_total

/-- info: 'CedarcProofs.clone_read_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_read_total

/-- info: 'CedarcProofs.clone_reads_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_reads_total

/-- info: 'CedarcProofs.clone_reads_opt_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_reads_opt_total

/-- info: 'CedarcProofs.clone_slim_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_slim_total

/-- info: 'CedarcProofs.clone_names_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_names_total

/-- info: 'CedarcProofs.clone_uids_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_uids_total

/-- info: 'CedarcProofs.clone_cty_opt_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_cty_opt_total

/-- info: 'CedarcProofs.clone_entry_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_entry_total

/-- info: 'CedarcProofs.clone_ets_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_ets_total

/-- info: 'CedarcProofs.clone_act_entry_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_act_entry_total

/-- info: 'CedarcProofs.clone_acts_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_acts_total

/-- info: 'CedarcProofs.clone_scope_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_scope_total

/-- info: 'CedarcProofs.clone_action_scope_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_action_scope_total

/-- info: 'CedarcProofs.clone_condition_kind_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_condition_kind_total

/-- info: 'CedarcProofs.clone_effect_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_effect_total

/-- info: 'CedarcProofs.clone_condition_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_condition_total

/-- info: 'CedarcProofs.clone_conditions_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_conditions_total

/-- info: 'CedarcProofs.with_conditions_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.with_conditions_total

/-- info: 'CedarcProofs.clone_policy_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_policy_total

/-- info: 'CedarcProofs.clone_env_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_env_total

/-- info: 'CedarcProofs.clone_ext_op_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_ext_op_total

/-- info: 'CedarcProofs.clone_attr_hint_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_attr_hint_total

/-- info: 'CedarcProofs.clone_num_kind_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_num_kind_total

/-- info: 'CedarcProofs.clone_error_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_error_total

/-- info: 'CedarcProofs.clone_jmp_tbl_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_jmp_tbl_total

/-- info: 'CedarcProofs.clone_instr_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_instr_total

/-- info: 'CedarcProofs.push_str_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_str_total

/-- info: 'CedarcProofs.push_uid_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_uid_total

/-- info: 'CedarcProofs.push_ip_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_ip_total

/-- info: 'CedarcProofs.push_ip_net_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_ip_net_total

/-- info: 'CedarcProofs.map_push_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.map_push_loop_total

/-- info: 'CedarcProofs.enc_names_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.enc_names_total

/-- info: 'CedarcProofs.enc_sigs_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.enc_sigs_total

/-- info: 'CedarcProofs.policy_heads_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.policy_heads_total

/-- info: 'CedarcProofs.sections_increasing_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sections_increasing_total

/-- info: 'CedarcProofs.has_link_types_section_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.has_link_types_section_total

/-- info: 'CedarcProofs.insert_sections_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.insert_sections_total

/-- info: 'CedarcProofs.input_size_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.input_size_spec

/-- info: 'CedarcProofs.env_count_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.env_count_spec

/-- info: 'CedarcProofs.input_size_gt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.input_size_gt_iff

/-- info: 'CedarcProofs.env_count_gt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.env_count_gt_iff

/-- info: 'CedarcProofs.wire_u32_size' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.wire_u32_size

/-- info: 'CedarcProofs.wire_u32_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wire_u32_grows

/-- info: 'CedarcProofs.wire_u32_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wire_u32_total

/-- info: 'CedarcProofs.wire_str_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wire_str_size

/-- info: 'CedarcProofs.wire_str_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wire_str_grows

/-- info: 'CedarcProofs.wire_str_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wire_str_total

/-- info: 'CedarcProofs.foldE_grows_art' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.foldE_grows_art

/-- info: 'CedarcProofs.u32_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.u32_grows

/-- info: 'CedarcProofs.str_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.str_grows

/-- info: 'CedarcProofs.u32_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.u32_total_w

/-- info: 'CedarcProofs.str_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.str_total_w

/-- info: 'CedarcProofs.loop_tot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.loop_tot

/-- info: 'CedarcProofs.str_size_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.str_size_ge
/-- info: 'CedarcProofs.loop_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.loop_total

/-- info: 'CedarcProofs.strs_body_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.strs_body_total

/-- info: 'CedarcProofs.foldE_str_cons_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.foldE_str_cons_size

/-- info: 'CedarcProofs.strs_cons_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.strs_cons_total

/-- info: 'CedarcProofs.patStep_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.patStep_grows

/-- info: 'CedarcProofs.pattern_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.pattern_total

/-- info: 'CedarcProofs.optStep_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.optStep_grows

/-- info: 'CedarcProofs.opt_strs_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.opt_strs_total

/-- info: 'CedarcProofs.entStep_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entStep_grows

/-- info: 'CedarcProofs.entries_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entries_total

/-- info: 'CedarcProofs.jmpact_ops_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.jmpact_ops_total

/-- info: 'CedarcProofs.getatr_ops_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.getatr_ops_total

/-- info: 'CedarcProofs.jmpact_ops_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.jmpact_ops_size

/-- info: 'CedarcProofs.var_code_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.var_code_total

/-- info: 'CedarcProofs.encode_jmpact_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_jmpact_total

/-- info: 'CedarcProofs.wire_pattern_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wire_pattern_grows

/-- info: 'CedarcProofs.wire_strs_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wire_strs_grows

/-- info: 'CedarcProofs.wire_optStrs_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.wire_optStrs_grows

/-- info: 'CedarcProofs.size_pushU64' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.size_pushU64

/-- info: 'CedarcProofs.size_pushI64' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.size_pushI64

/-- info: 'CedarcProofs.encodeInstr_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encodeInstr_size

/-- info: 'CedarcProofs.tot_push_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.tot_push_then

/-- info: 'CedarcProofs.bool_code_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.bool_code_total

/-- info: 'CedarcProofs.err_code_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.err_code_total

/-- info: 'CedarcProofs.encode_instr_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_instr_total

/-- info: 'CedarcProofs.encodeInstr_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encodeInstr_grows

/-- info: 'CedarcProofs.encode_instrs_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_instrs_total

/-- info: 'CedarcProofs.encode_program_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_program_total

/-- info: 'CedarcProofs.encodeProgram_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encodeProgram_grows

/-- info: 'CedarcProofs.encode_prog_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_prog_total

/-- info: 'CedarcProofs.effect_code_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.effect_code_total

/-- info: 'CedarcProofs.slot_test_code_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.slot_test_code_total

/-- info: 'CedarcProofs.polStep_grows_art' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.polStep_grows_art

/-- info: 'CedarcProofs.encode_policies_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_policies_total

/-- info: 'CedarcProofs.encode_template_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_template_total

/-- info: 'CedarcProofs.tplStep_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.tplStep_grows

/-- info: 'CedarcProofs.encode_templates_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_templates_total

/-- info: 'CedarcProofs.dedup_adj_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dedup_adj_loop_total

/-- info: 'CedarcProofs.dedup_adj_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.dedup_adj_total

/-- info: 'CedarcProofs.mapM_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.mapM_get

/-- info: 'CedarcProofs.mem_dedupAdj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.mem_dedupAdj

/-- info: 'CedarcProofs.foldl_pushBytes_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.foldl_pushBytes_size

/-- info: 'CedarcProofs.sigs_bytes_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sigs_bytes_loop_total

/-- info: 'CedarcProofs.sigs_bytes_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sigs_bytes_total

/-- info: 'CedarcProofs.push_all_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_all_total

/-- info: 'CedarcProofs.bytes_le_leTot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.bytes_le_leTot

/-- info: 'CedarcProofs.link_types_entry_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.link_types_entry_total

/-- info: 'CedarcProofs.ltStep_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ltStep_grows

/-- info: 'CedarcProofs.encode_link_types_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_link_types_total

/-- info: 'CedarcProofs.uidStep_grows_art' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uidStep_grows_art

/-- info: 'CedarcProofs.encode_uid_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_uid_total_w

/-- info: 'CedarcProofs.encode_uids_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_uids_total_w

/-- info: 'CedarcProofs.rowStep_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rowStep_grows

/-- info: 'CedarcProofs.digest_row_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.digest_row_total_w

/-- info: 'CedarcProofs.links_digest_input_rows_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.links_digest_input_rows_total_w

/-- info: 'CedarcProofs.list_tot_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.list_tot_rel

/-- info: 'CedarcProofs.throw_run_ne' does not depend on any axioms -/
#guard_msgs in #print axioms CedarcProofs.throw_run_ne

/-- info: 'CedarcProofs.rd_u32_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_u32_inst_tot

/-- info: 'CedarcProofs.rd_eids_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_eids_tot

/-- info: 'CedarcProofs.rd_req_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_req_0

/-- info: 'CedarcProofs.rd_req_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_req_1

/-- info: 'CedarcProofs.rd_field_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_field_tot

/-- info: 'CedarcProofs.rd_field_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_field_inst_tot

/-- info: 'CedarcProofs.rd_entity_node_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_entity_node_ex

/-- info: 'CedarcProofs.rd_node_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_node_tot

/-- info: 'CedarcProofs.rd_node_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_node_inst_tot

/-- info: 'CedarcProofs.rd_tags_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_tags_0

/-- info: 'CedarcProofs.rd_tags_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_tags_1

/-- info: 'CedarcProofs.rd_entry_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_entry_tot

/-- info: 'CedarcProofs.rd_entry_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_entry_inst_tot

/-- info: 'CedarcProofs.rd_action_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_action_tot

/-- info: 'CedarcProofs.rd_action_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_action_inst_tot

/-- info: 'CedarcProofs.nats_eq_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.nats_eq_loop_true

/-- info: 'CedarcProofs.nats_eq_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.nats_eq_true

/-- info: 'CedarcProofs.forall₂_rnat_inj' does not depend on any axioms -/
#guard_msgs in #print axioms CedarcProofs.forall₂_rnat_inj

/-- info: 'CedarcProofs.cesc_magic_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cesc_magic_ex

/-- info: 'CedarcProofs.rd_tables_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_tables_ex

/-- info: 'CedarcProofs.rd_schema_tot0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rd_schema_tot0

/-- info: 'CedarcProofs.decode_schema_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decode_schema_tot

/-- info: 'CedarcProofs.compile_relink_total_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_relink_total_of_bound

/-- info: 'CedarcProofs.new_rows_loop0_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.new_rows_loop0_ex

/-- info: 'CedarcProofs.new_rows_tot'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.new_rows_tot'

/-- info: 'CedarcProofs.encodeRawLinks_rows_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encodeRawLinks_rows_le

/-- info: 'CedarcProofs.escChars_append'' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.escChars_append'

/-- info: 'CedarcProofs.go_enc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.go_enc

/-- info: 'CedarcProofs.encName_of_decName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encName_of_decName

/-- info: 'CedarcProofs.u32_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.u32_run

/-- info: 'CedarcProofs.bytes_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.bytes_run

/-- info: 'CedarcProofs.str_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.str_run

/-- info: 'CedarcProofs.SMono.mono' does not depend on any axioms -/
#guard_msgs in #print axioms CedarcProofs.SMono.mono

/-- info: 'CedarcProofs.smono_u32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.smono_u32

/-- info: 'CedarcProofs.mono_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.mono_items

/-- info: 'CedarcProofs.mono_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.mono_list

/-- info: 'CedarcProofs.items_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.items_mem

/-- info: 'CedarcProofs.list_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.list_mem

/-- info: 'CedarcProofs.rdName_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rdName_run

/-- info: 'CedarcProofs.rdUid_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rdUid_run

/-- info: 'CedarcProofs.smono_rdUid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.smono_rdUid

/-- info: 'CedarcProofs.rdAction_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rdAction_run

/-- info: 'CedarcProofs.smono_rdAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.smono_rdAction

/-- info: 'CedarcProofs.decodeSchema_acts_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.decodeSchema_acts_bound

/-- info: 'CedarcProofs.compile_relink_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compile_relink_total
/-- info: 'CedarcProofs.encode_uid_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_uid_wtot

/-- info: 'CedarcProofs.encode_uids_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_uids_wtot

/-- info: 'CedarcProofs.linkStep_grows_art' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.linkStep_grows_art

/-- info: 'CedarcProofs.encode_link_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_link_wtot

/-- info: 'CedarcProofs.encode_link_rows_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_link_rows_wtot

/-- info: 'CedarcProofs.encodeProg_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encodeProg_grows

/-- info: 'CedarcProofs.linksTail_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.linksTail_grows

/-- info: 'CedarcProofs.encode_links_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encode_links_wtot

/-- info: 'CedarcProofs.act_tbl_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.act_tbl_loop_spec

/-- info: 'CedarcProofs.eids_contain_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.eids_contain_loop_spec

/-- info: 'CedarcProofs.keep_first_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.keep_first_loop_spec

/-- info: 'CedarcProofs.to_p_instr_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.to_p_instr_spec

/-- info: 'CedarcProofs.to_packed_prog_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.to_packed_prog_loop_spec

/-- info: 'CedarcProofs.size_pushStr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.size_pushStr

/-- info: 'CedarcProofs.size_pushUid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.size_pushUid

/-- info: 'CedarcProofs.size_pushIpNet' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.size_pushIpNet

/-- info: 'CedarcProofs.seedOne_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.seedOne_size

/-- info: 'CedarcProofs.seedLitsList_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.seedLitsList_size

/-- info: 'CedarcProofs.seed_lit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.seed_lit_total

/-- info: 'CedarcProofs.seed_lits_list_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.seed_lits_list_loop_total

/-- info: 'CedarcProofs.seed_lits_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.seed_lits_total

/-- info: 'CedarcProofs.to_packed_prog_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.to_packed_prog_total

/-- info: 'CedarcProofs.usize_max_gt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.usize_max_gt_zero

/-- info: 'CedarcProofs.find_field_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.find_field_loop_spec

/-- info: 'CedarcProofs.find_ets_loop_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.find_ets_loop_lt

/-- info: 'CedarcProofs.find_ets_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.find_ets_lt

/-- info: 'CedarcProofs.resolve_hints_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.resolve_hints_loop_spec

/-- info: 'CedarcProofs.prefix_counts_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.prefix_counts_loop_spec

/-- info: 'CedarcProofs.prefix_counts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.prefix_counts_spec

/-- info: 'CedarcProofs.remap_tbl_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.remap_tbl_loop_spec

/-- info: 'CedarcProofs.drop_nop_jumps_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.drop_nop_jumps_loop_spec

/-- info: 'CedarcProofs.drop_nop_jumps_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.drop_nop_jumps_spec

/-- info: 'CedarcProofs.push_u64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.push_u64_spec

/-- info: 'CedarcProofs.lit_ref_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lit_ref_spec

/-- info: 'CedarcProofs.act_tbl_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.act_tbl_spec

/-- info: 'CedarcProofs.eids_contain_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.eids_contain_spec

/-- info: 'CedarcProofs.keep_first_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.keep_first_spec

/-- info: 'CedarcProofs.clone_var_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_var_spec

/-- info: 'CedarcProofs.clone_pattern_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_pattern_spec

/-- info: 'CedarcProofs.clone_error_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_error_spec

/-- info: 'CedarcProofs.num_kind_tag_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.num_kind_tag_spec

/-- info: 'CedarcProofs.attr_hint_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.attr_hint_word_spec

/-- info: 'CedarcProofs.ext_p_instr_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ext_p_instr_spec

/-- info: 'CedarcProofs.find_field_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.find_field_spec

/-- info: 'CedarcProofs.entry_hint_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entry_hint_spec

/-- info: 'CedarcProofs.ety_hint_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ety_hint_spec

/-- info: 'CedarcProofs.nop_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.nop_at_spec

/-- info: 'CedarcProofs.clone_instr_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_instr_spec

/-- info: 'CedarcProofs.resolve_hint_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.resolve_hint_spec

/-- info: 'CedarcProofs.resolve_hints_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.resolve_hints_spec

/-- info: 'CedarcProofs.new_pos_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.new_pos_spec

/-- info: 'CedarcProofs.remap_tbl_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.remap_tbl_spec

/-- info: 'CedarcProofs.remap_instr_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.remap_instr_spec

/-- info: 'CedarcProofs.le64_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.le64_loop_tot

/-- info: 'CedarcProofs.le64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.le64_spec

/-- info: 'CedarcProofs.words64_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.words64_loop_tot

/-- info: 'CedarcProofs.words64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.words64_spec

/-- info: 'CedarcProofs.key_view_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.key_view_loop_tot

/-- info: 'CedarcProofs.key_view_loop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.key_view_loop_step

/-- info: 'CedarcProofs.key_view_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.key_view_spec

/-- info: 'CedarcProofs.nats_le_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.nats_le_loop_tot

/-- info: 'CedarcProofs.nats_le_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.nats_le_spec

/-- info: 'CedarcProofs.clone_u64s_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_u64s_eq

/-- info: 'CedarcProofs.clone_tbl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_tbl_eq

/-- info: 'CedarcProofs.entry_uid_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entry_uid_spec

/-- info: 'CedarcProofs.uid_mem_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uid_mem_loop_tot

/-- info: 'CedarcProofs.uid_mem_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uid_mem_spec

/-- info: 'CedarcProofs.is_uid_entry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.is_uid_entry_spec

/-- info: 'CedarcProofs.all_uids_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.all_uids_loop_tot

/-- info: 'CedarcProofs.all_uids_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.all_uids_spec

/-- info: 'CedarcProofs.first_entry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.first_entry_spec

/-- info: 'CedarcProofs.first_entries_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.first_entries_loop_tot

/-- info: 'CedarcProofs.first_entries_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.first_entries_spec

/-- info: 'CedarcProofs.uid_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uid_key_spec

/-- info: 'CedarcProofs.entry_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.entry_key_spec

/-- info: 'CedarcProofs.sort_tbl_loop0_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sort_tbl_loop0_tot

/-- info: 'CedarcProofs.sort_tbl_loop1_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sort_tbl_loop1_tot

/-- info: 'CedarcProofs.key_le_spec_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.key_le_spec_le

/-- info: 'CedarcProofs.key_le_spec_dup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.key_le_spec_dup

/-- info: 'CedarcProofs.sort_tbl_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sort_tbl_spec

/-- info: 'CedarcProofs.canon_tbl_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.canon_tbl_spec

/-- info: 'CedarcProofs.clone_field_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_field_spec

/-- info: 'CedarcProofs.clone_field_spec_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_field_spec_eq

/-- info: 'CedarcProofs.canon_bytes_lt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.canon_bytes_lt_spec

/-- info: 'CedarcProofs.canon_pos_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.canon_pos_loop_tot

/-- info: 'CedarcProofs.canon_pos_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.canon_pos_spec

/-- info: 'CedarcProofs.insert_canonical_loop0_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.insert_canonical_loop0_tot

/-- info: 'CedarcProofs.insert_canonical_loop1_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.insert_canonical_loop1_tot

/-- info: 'CedarcProofs.insert_canonical_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.insert_canonical_spec

/-- info: 'CedarcProofs.canonicalize_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.canonicalize_loop_tot

/-- info: 'CedarcProofs.canonicalize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.canonicalize_spec

/-- info: 'CedarcProofs.uids_eq_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uids_eq_loop_tot

/-- info: 'CedarcProofs.uids_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.uids_eq_spec

/-- info: 'CedarcProofs.prim_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.prim_eq_spec

/-- info: 'CedarcProofs.var_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.var_eq_spec

/-- info: 'CedarcProofs.pat_elem_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.pat_elem_eq_spec

/-- info: 'CedarcProofs.bt_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.bt_eq_spec

/-- info: 'CedarcProofs.ext_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ext_eq_spec

/-- info: 'CedarcProofs.opt_u8_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.opt_u8_eq_spec

/-- info: 'CedarcProofs.names_eq_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.names_eq_loop_tot

/-- info: 'CedarcProofs.names_eq_spec_art' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.names_eq_spec_art

/-- info: 'CedarcProofs.pattern_eq_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.pattern_eq_loop_tot

/-- info: 'CedarcProofs.pattern_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.pattern_eq_spec

/-- info: 'CedarcProofs.unary_op_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.unary_op_eq_spec

/-- info: 'CedarcProofs.binary_op_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.binary_op_eq_spec

/-- info: 'CedarcProofs.ext_fun_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ext_fun_eq_spec

/-- info: 'CedarcProofs.ip_net_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ip_net_eq_spec

/-- info: 'CedarcProofs.lit_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lit_eq_spec

/-- info: 'CedarcProofs.exprs_eq_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.exprs_eq_loop_tot

/-- info: 'CedarcProofs.exprs_eq_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.exprs_eq_tot

/-- info: 'CedarcProofs.attr_exprs_eq_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.attr_exprs_eq_loop_tot

/-- info: 'CedarcProofs.attr_exprs_eq_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.attr_exprs_eq_tot

/-- info: 'CedarcProofs.rc_deref_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rc_deref_eq

/-- info: 'CedarcProofs.expr_eq_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.expr_eq_tot

/-- info: 'CedarcProofs.expr_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.expr_eq_spec

/-- info: 'CedarcProofs.key_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.key_eq_spec

/-- info: 'CedarcProofs.cap_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cap_eq_spec

/-- info: 'CedarcProofs.read_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.read_eq_spec

/-- info: 'CedarcProofs.cty_eq_spec_lub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cty_eq_spec_lub

/-- info: 'CedarcProofs.lub_bool_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lub_bool_spec

/-- info: 'CedarcProofs.lub_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lub_eq_spec

/-- info: 'CedarcProofs.lub_fields_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lub_fields_loop_tot

/-- info: 'CedarcProofs.lub_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lub_tot

/-- info: 'CedarcProofs.lub_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lub_spec

/-- info: 'CedarcProofs.subty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.subty_spec

/-- info: 'CedarcProofs.as_bool_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.as_bool_spec

/-- info: 'CedarcProofs.is_record_ty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.is_record_ty_spec

/-- info: 'CedarcProofs.is_entity_ty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.is_entity_ty_spec

/-- info: 'CedarcProofs.clone_cap_spec_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_cap_spec_step

/-- info: 'CedarcProofs.clone_read_spec_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_read_spec_step

/-- info: 'CedarcProofs.cap_mem_from_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cap_mem_from_loop_tot

/-- info: 'CedarcProofs.cap_mem_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cap_mem_from_spec

/-- info: 'CedarcProofs.cap_is_attr_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cap_is_attr_spec

/-- info: 'CedarcProofs.cap_is_tag_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cap_is_tag_spec

/-- info: 'CedarcProofs.caps_has_attr_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.caps_has_attr_loop_tot

/-- info: 'CedarcProofs.caps_has_attr_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.caps_has_attr_spec

/-- info: 'CedarcProofs.caps_has_tag_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.caps_has_tag_loop_tot

/-- info: 'CedarcProofs.caps_has_tag_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.caps_has_tag_spec

/-- info: 'CedarcProofs.reads_contains_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.reads_contains_loop_tot

/-- info: 'CedarcProofs.reads_contains_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.reads_contains_spec

/-- info: 'CedarcProofs.caps_inter_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.caps_inter_loop_tot

/-- info: 'CedarcProofs.caps_inter_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.caps_inter_spec

/-- info: 'CedarcProofs.unguarded_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.unguarded_loop_tot

/-- info: 'CedarcProofs.unguarded_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.unguarded_spec

/-- info: 'CedarcProofs.caps_union_loop0_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.caps_union_loop0_tot

/-- info: 'CedarcProofs.caps_union_loop1_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.caps_union_loop1_tot

/-- info: 'CedarcProofs.caps_union_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.caps_union_spec

/-- info: 'CedarcProofs.append_reads_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.append_reads_loop_tot

/-- info: 'CedarcProofs.append_reads_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.append_reads_spec

/-- info: 'CedarcProofs.cat_reads_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cat_reads_spec

/-- info: 'CedarcProofs.and_reads_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.and_reads_spec

/-- info: 'CedarcProofs.esz_le_xsz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.esz_le_xsz

/-- info: 'CedarcProofs.xsz_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.xsz_rel

/-- info: 'CedarcProofs.policy_to_expr_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.policy_to_expr_size

/-- info: 'CedarcProofs.typingMeas_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.typingMeas_eq

/-- info: 'CedarcProofs.sub_action_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sub_action_spec

/-- info: 'CedarcProofs.sub_action_vt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sub_action_vt_spec

/-- info: 'CedarcProofs.check_entities_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.check_entities_spec

/-- info: 'CedarcProofs.type_of_if_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_if_spec

/-- info: 'CedarcProofs.type_of_and_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_and_spec

/-- info: 'CedarcProofs.type_of_or_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_or_spec

/-- info: 'CedarcProofs.type_of_get_attr_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_get_attr_spec

/-- info: 'CedarcProofs.type_of_binary_app_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_binary_app_spec

/-- info: 'CedarcProofs.ext_has_attr_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ext_has_attr_tot

/-- info: 'CedarcProofs.type_of_ext_has_attr_node_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_ext_has_attr_node_spec

/-- info: 'CedarcProofs.outs_reads_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.outs_reads_spec

/-- info: 'CedarcProofs.type_of_set_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_set_spec

/-- info: 'CedarcProofs.type_of_record_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_record_spec

/-- info: 'CedarcProofs.type_of_call_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_call_spec

/-- info: 'CedarcProofs.type_of_if_outLe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_if_outLe

/-- info: 'CedarcProofs.type_of_ext_has_attr_node_outLe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_of_ext_has_attr_node_outLe

/-- info: 'CedarcProofs.take_out_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.take_out_le

/-- info: 'CedarcProofs.and_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.and_outs_le

/-- info: 'CedarcProofs.or_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.or_outs_le

/-- info: 'CedarcProofs.ite_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ite_outs_le

/-- info: 'CedarcProofs.unary_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.unary_outs_le

/-- info: 'CedarcProofs.binary_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.binary_outs_le

/-- info: 'CedarcProofs.get_attr_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.get_attr_outs_le

/-- info: 'CedarcProofs.has_attr_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.has_attr_outs_le

/-- info: 'CedarcProofs.ext_has_attr_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ext_has_attr_outs_le

/-- info: 'CedarcProofs.ff_ins_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ff_ins_le

/-- info: 'CedarcProofs.tt_ins_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.tt_ins_le

/-- info: 'CedarcProofs.down_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.down_le

/-- info: 'CedarcProofs.elem_ins_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.elem_ins_le

/-- info: 'CedarcProofs.lit_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lit_outs_le

/-- info: 'CedarcProofs.var_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.var_outs_le

/-- info: 'CedarcProofs.anns_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.anns_of_le

/-- info: 'CedarcProofs.column_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.column_le

/-- info: 'CedarcProofs.rec_column_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rec_column_le

/-- info: 'CedarcProofs.list_rss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.list_rss_le

/-- info: 'CedarcProofs.rec_rss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.rec_rss_le

/-- info: 'CedarcProofs.call_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.call_outs_le

/-- info: 'CedarcProofs.set_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.set_outs_le

/-- info: 'CedarcProofs.record_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.record_outs_le

/-- info: 'CedarcProofs.atype_all_list_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_all_list_le

/-- info: 'CedarcProofs.atype_all_rec_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_all_rec_le

/-- info: 'CedarcProofs.atype_all_total_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_all_total_n

/-- info: 'CedarcProofs.atype_all_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_all_spec

/-- info: 'CedarcProofs.vtree_of_total_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vtree_of_total_n

/-- info: 'CedarcProofs.vtree_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vtree_of_spec

/-- info: 'CedarcProofs.env_ids_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.env_ids_spec

/-- info: 'CedarcProofs.canon_row_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.canon_row_spec

/-- info: 'CedarcProofs.canon_tab_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.canon_tab_spec

/-- info: 'CedarcProofs.group_first_fit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.group_first_fit_spec

/-- info: 'CedarcProofs.take_in_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.take_in_le

/-- info: 'CedarcProofs.select_reps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.select_reps_le

/-- info: 'CedarcProofs.expand_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.expand_outs_le

/-- info: 'CedarcProofs.atype_all_list_c_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_all_list_c_le

/-- info: 'CedarcProofs.atype_all_rec_c_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_all_rec_c_le

/-- info: 'CedarcProofs.atype_node_c_of_ih' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_node_c_of_ih

/-- info: 'CedarcProofs.atype_all_c_of_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_all_c_of_node

/-- info: 'CedarcProofs.atype_all_c_total_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_all_c_total_n

/-- info: 'CedarcProofs.atype_all_c_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_all_c_spec

/-- info: 'CedarcProofs.root_ins_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.root_ins_spec

/-- info: 'CedarcProofs.res_ofs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.res_ofs_spec

/-- info: 'CedarcProofs.range_idx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.range_idx_spec

/-- info: 'CedarcProofs.raw_ins_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.raw_ins_spec

/-- info: 'CedarcProofs.root_ins_c_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.root_ins_c_spec

/-- info: 'CedarcProofs.root_envs_c_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.root_envs_c_spec

/-- info: 'CedarcProofs.type_all_in_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_all_in_spec

/-- info: 'CedarcProofs.type_all_in_c_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_all_in_c_spec

/-- info: 'CedarcProofs.merged_in_c_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.merged_in_c_spec

/-- info: 'CedarcProofs.merged_in_all_c_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.merged_in_all_c_spec

/-- info: 'CedarcProofs.type_policies_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_policies_total

/-- info: 'CedarcProofs.type_policies_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_policies_complete

/-- info: 'CedarcProofs.act_descendent_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.act_descendent_of_spec

/-- info: 'CedarcProofs.env_descendent_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.env_descendent_of_spec

/-- info: 'CedarcProofs.conditions_to_expr_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.conditions_to_expr_spec

-- The classes of environments (`Classes.lean`), the class walk (`AtypeAllC.lean`) and the
-- typing pass by classes (`Typing.lean`).

/-- info: 'CedarcProofs.VarSet_union_assoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.VarSet_union_assoc

/-- info: 'CedarcProofs.VarSet_union_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.VarSet_union_empty

/-- info: 'CedarcProofs.vs_empty_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vs_empty_ok

/-- info: 'CedarcProofs.vs_union_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vs_union_ok

/-- info: 'CedarcProofs.vs_union_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vs_union_abs

/-- info: 'CedarcProofs.vs_empty_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vs_empty_abs

/-- info: 'CedarcProofs.usize_add_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.usize_add_ok

/-- info: 'CedarcProofs.usize_sub_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.usize_sub_ok

/-- info: 'CedarcProofs.usize_div_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.usize_div_ok

/-- info: 'CedarcProofs.usize_rem_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.usize_rem_ok

/-- info: 'CedarcProofs.vs_code_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vs_code_abs

/-- info: 'CedarcProofs.fold_loop_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fold_loop_abs

/-- info: 'CedarcProofs.vs_of_var_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vs_of_var_abs

/-- info: 'CedarcProofs.RVT_vs' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.RVT_vs

/-- info: 'CedarcProofs.RVTs_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.RVTs_iff

/-- info: 'CedarcProofs.RVTr_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.RVTr_iff

/-- info: 'CedarcProofs.foldl_vs_kids' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.foldl_vs_kids

/-- info: 'CedarcProofs.foldl_vs_kids_rec' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.foldl_vs_kids_rec

/-- info: 'CedarcProofs.vs_of_kids_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vs_of_kids_abs

/-- info: 'CedarcProofs.vt_node_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vt_node_spec

/-- info: 'CedarcProofs.vt_leaf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vt_leaf_spec

/-- info: 'CedarcProofs.vt_one_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vt_one_spec

/-- info: 'CedarcProofs.vt_two_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vt_two_spec

/-- info: 'CedarcProofs.vt_three_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vt_three_spec

/-- info: 'CedarcProofs.vtrees_of_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vtrees_of_rel_n

/-- info: 'CedarcProofs.vtrees_of_rec_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vtrees_of_rec_rel_n

/-- info: 'CedarcProofs.vtree_of_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vtree_of_rel_n

/-- info: 'CedarcProofs.vtree_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vtree_of_rel

/-- info: 'CedarcProofs.fields_eq_dec_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fields_eq_dec_rel

/-- info: 'CedarcProofs.field_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.field_eq_rel

/-- info: 'CedarcProofs.intern_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.intern_loop_spec

/-- info: 'CedarcProofs.getD_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.getD_snoc

/-- info: 'CedarcProofs.intern_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.intern_spec

/-- info: 'CedarcProofs.invF_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.invF_iff

/-- info: 'CedarcProofs.env_ids_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.env_ids_loop_spec

/-- info: 'CedarcProofs.env_ids_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.env_ids_rel

/-- info: 'CedarcProofs.get0_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.get0_val

/-- info: 'CedarcProofs.PAk.refl' does not depend on any axioms -/
#guard_msgs in #print axioms CedarcProofs.PAk.refl

/-- info: 'CedarcProofs.PAk.symm' does not depend on any axioms -/
#guard_msgs in #print axioms CedarcProofs.PAk.symm

/-- info: 'CedarcProofs.PAk.trans' does not depend on any axioms -/
#guard_msgs in #print axioms CedarcProofs.PAk.trans

/-- info: 'CedarcProofs.projAgree_iff_fk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.projAgree_iff_fk

/-- info: 'CedarcProofs.ids_agree_one_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ids_agree_one_val

/-- info: 'CedarcProofs.ids_agree_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ids_agree_val

/-- info: 'CedarcProofs.vs_of_code_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vs_of_code_abs

/-- info: 'CedarcProofs.fF_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fF_spec

/-- info: 'CedarcProofs.fF_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fF_le

/-- info: 'CedarcProofs.fF_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fF_min

/-- info: 'CedarcProofs.fF_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.fF_idem

/-- info: 'CedarcProofs.canon_row_inner_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.canon_row_inner_spec

/-- info: 'CedarcProofs.filter_range_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.filter_range_pairwise

/-- info: 'CedarcProofs.canon_row_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.canon_row_loop_spec

/-- info: 'CedarcProofs.map_range_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.map_range_getD

/-- info: 'CedarcProofs.canon_row_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.canon_row_rel

/-- info: 'CedarcProofs.forall₂_map_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.forall₂_map_eq

/-- info: 'CedarcProofs.canon_tab_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.canon_tab_rel

/-- info: 'CedarcProofs.canon_of_envs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.canon_of_envs_rel

/-- info: 'CedarcProofs.caps_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.caps_eq_rel

/-- info: 'CedarcProofs.lf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lf_spec

/-- info: 'CedarcProofs.lf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lf_le

/-- info: 'CedarcProofs.lf_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lf_min

/-- info: 'CedarcProofs.lf_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.lf_idem

/-- info: 'CedarcProofs.firstOcc_getD'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.firstOcc_getD'

/-- info: 'CedarcProofs.ffFold_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ffFold_inv

/-- info: 'CedarcProofs.ffFold_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ffFold_eq

/-- info: 'CedarcProofs.keysOf_eq_keysI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.keysOf_eq_keysI

/-- info: 'CedarcProofs.RIn.toK' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.RIn.toK

/-- info: 'CedarcProofs.keysI_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.keysI_len

/-- info: 'CedarcProofs.keysI_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.keysI_getD

/-- info: 'CedarcProofs.canon_getD' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.canon_getD

/-- info: 'CedarcProofs.canon_at_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.canon_at_val

/-- info: 'CedarcProofs.same_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.same_key_spec

/-- info: 'CedarcProofs.scan_classes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.scan_classes_spec

/-- info: 'CedarcProofs.find_hit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.find_hit_spec

/-- info: 'CedarcProofs.getD_snoc_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.getD_snoc_lt

/-- info: 'CedarcProofs.slotInv_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.slotInv_push

/-- info: 'CedarcProofs.slotInv_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.slotInv_set

/-- info: 'CedarcProofs.deadInv_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.deadInv_push

/-- info: 'CedarcProofs.findIdx?_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.findIdx?_first

/-- info: 'CedarcProofs.findIdx?_none'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.findIdx?_none'

/-- info: 'CedarcProofs.class_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.class_of_spec

/-- info: 'CedarcProofs.ffFold_reps_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.ffFold_reps_lt

/-- info: 'CedarcProofs.gff_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.gff_loop_spec

/-- info: 'CedarcProofs.gff_loop0_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.gff_loop0_spec

/-- info: 'CedarcProofs.slotInv_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.slotInv_empty

/-- info: 'CedarcProofs.group_first_fit_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.group_first_fit_rel

/-- info: 'CedarcProofs.union_action' does not depend on any axioms -/
#guard_msgs in #print axioms CedarcProofs.union_action

/-- info: 'CedarcProofs.varsOfList_action_cons' does not depend on any axioms -/
#guard_msgs in #print axioms CedarcProofs.varsOfList_action_cons

/-- info: 'CedarcProofs.mapOnVars_noact_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.mapOnVars_noact_n

/-- info: 'CedarcProofs.vt_at_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vt_at_eq

/-- info: 'CedarcProofs.vt_kid_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vt_kid_eq

/-- info: 'CedarcProofs.leaf_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.leaf_ok

/-- info: 'CedarcProofs.sub_action_list_vt_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sub_action_list_vt_rel

/-- info: 'CedarcProofs.sub_action_rec_vt_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sub_action_rec_vt_rel

/-- info: 'CedarcProofs.vt_kid0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vt_kid0

/-- info: 'CedarcProofs.vt_kid1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vt_kid1

/-- info: 'CedarcProofs.vt_kid2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.vt_kid2

/-- info: 'CedarcProofs.sub_action_vt_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sub_action_vt_rel_n

/-- info: 'CedarcProofs.subst_vt_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.subst_vt_rel

/-- info: 'CedarcProofs.atypeC_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atypeC_split

/-- info: 'CedarcProofs.group_own_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.group_own_len

/-- info: 'CedarcProofs.atypeC_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atypeC_len

/-- info: 'CedarcProofs.atypeCList_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atypeCList_len

/-- info: 'CedarcProofs.atypeCRec_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atypeCRec_len

/-- info: 'CedarcProofs.nodeC_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.nodeC_len

/-- info: 'CedarcProofs.gff_reps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.gff_reps

/-- info: 'CedarcProofs.gff_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.gff_own

/-- info: 'CedarcProofs.gff_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.gff_sorted

/-- info: 'CedarcProofs.gff_reps_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.gff_reps_lt

/-- info: 'CedarcProofs.gff_own_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.gff_own_len

/-- info: 'CedarcProofs.gff_own_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.gff_own_lt

/-- info: 'CedarcProofs.findIdx_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.findIdx_sorted

/-- info: 'CedarcProofs.gff_own_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.gff_own_rep

/-- info: 'CedarcProofs.gff_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.gff_ident

/-- info: 'CedarcProofs.gff_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.gff_small

/-- info: 'CedarcProofs.nats_len' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.nats_len

/-- info: 'CedarcProofs.mem_below_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.mem_below_rel

/-- info: 'CedarcProofs.get0_nats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.get0_nats

/-- info: 'CedarcProofs.compose_mem_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compose_mem_rel

/-- info: 'CedarcProofs.anns_via_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.anns_via_rel

/-- info: 'CedarcProofs.clone_out_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.clone_out_ok

/-- info: 'CedarcProofs.take_in_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.take_in_ok

/-- info: 'CedarcProofs.take_succ_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.take_succ_map

/-- info: 'CedarcProofs.select_reps_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.select_reps_loop_spec

/-- info: 'CedarcProofs.select_reps_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.select_reps_rel

/-- info: 'CedarcProofs.expand_loop0_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.expand_loop0_spec

/-- info: 'CedarcProofs.mem_take_succ' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.mem_take_succ

/-- info: 'CedarcProofs.expand_loop1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.expand_loop1_spec

/-- info: 'CedarcProofs.expand_outs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.expand_outs_eq

/-- info: 'CedarcProofs.classRes_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.classRes_rel

/-- info: 'CedarcProofs.atypeC_len'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atypeC_len'

/-- info: 'CedarcProofs.atype_all_list_c_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_all_list_c_loop_rel

/-- info: 'CedarcProofs.atype_all_list_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_all_list_c_rel

/-- info: 'CedarcProofs.atype_all_rec_c_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_all_rec_c_loop_rel

/-- info: 'CedarcProofs.atype_all_rec_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_all_rec_c_rel

/-- info: 'CedarcProofs.nodeC_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.nodeC_var

/-- info: 'CedarcProofs.atype_node_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_node_c_rel

/-- info: 'CedarcProofs.keysOf_len'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.keysOf_len'

/-- info: 'CedarcProofs.map_range_getD'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.map_range_getD'

/-- info: 'CedarcProofs.map_range_getD0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.map_range_getD0

/-- info: 'CedarcProofs.map_getD_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.map_getD_range

/-- info: 'CedarcProofs.classRes_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.classRes_range

/-- info: 'CedarcProofs.group_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.group_ident

/-- info: 'CedarcProofs.rin_k' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.rin_k

/-- info: 'CedarcProofs.atype_all_c_grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_all_c_grouped

/-- info: 'CedarcProofs.atype_all_c_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_all_c_rel_n

/-- info: 'CedarcProofs.atype_all_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.atype_all_c_rel

/-- info: 'CedarcProofs.range_idx_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.range_idx_rel

/-- info: 'CedarcProofs.raw_ins_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.raw_ins_rel

/-- info: 'CedarcProofs.canon_row_act' depends on axioms: [propext] -/
#guard_msgs in #print axioms CedarcProofs.canon_row_act

/-- info: 'CedarcProofs.subst_canon_act' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.subst_canon_act

/-- info: 'CedarcProofs.root_expr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.root_expr_rel

/-- info: 'CedarcProofs.root_ins_c_loop0_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.root_ins_c_loop0_spec

/-- info: 'CedarcProofs.root_ins_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.root_ins_c_rel

/-- info: 'CedarcProofs.root_envs_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.root_envs_c_rel

/-- info: 'CedarcProofs.sameEA_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.sameEA_small

/-- info: 'CedarcProofs.map_const_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.map_const_range

/-- info: 'CedarcProofs.type_all_in_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.type_all_in_c_rel

/-- info: 'CedarcProofs.typeAllInC_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.typeAllInC_len

/-- info: 'CedarcProofs.merged_in_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.merged_in_c_rel

/-- info: 'CedarcProofs.merged_in_all_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.merged_in_all_c_rel

/-- info: 'CedarcProofs.cedarcCompileMeas_le_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cedarcCompileMeas_le_written

/-- info: 'CedarcProofs.digestMeas_le_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.digestMeas_le_written

/-- info: 'CedarcProofs.cedarcCompileMeasN_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cedarcCompileMeasN_le

/-- info: 'CedarcProofs.cedarcCompileMeasS_le_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.cedarcCompileMeasS_le_N

/-- info: 'CedarcProofs.arenaMax_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.arenaMax_le

/-- info: 'CedarcProofs.encodePolicySet_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encodePolicySet_lower

/-- info: 'CedarcProofs.encodeLinks_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.encodeLinks_lower

/-- info: 'CedarcProofs.linksDigestInput_size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.linksDigestInput_size_le

/-- info: 'CedarcProofs.SzLim.templateSize_le_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzLim.templateSize_le_limits

/-- info: 'CedarcProofs.SzLim.templateAtomMax_le_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzLim.templateAtomMax_le_limits

/-- info: 'CedarcProofs.SzLim.schemaSize_eq_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzLim.schemaSize_eq_limits

/-- info: 'CedarcProofs.SzLim.schemaAtomMax_le_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.SzLim.schemaAtomMax_le_limits

/-- info: 'CedarcProofs.compileSetT_links_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CedarcProofs.compileSetT_links_length
