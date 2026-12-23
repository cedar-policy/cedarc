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
  KernelProofs.Axioms — the axioms of the refinement theorems of the kernel, checked when
  the library is built: `#guard_msgs` fails the build if one of them depends on an axiom
  other than `propext`, `Classical.choice` and `Quot.sound` (`sorryAx` from a `sorry`,
  `Lean.ofReduceBool` from `native_decide`, or a new `axiom`). Each unit of the port adds
  the line of its top-level theorem.
-/
import Kernel
import KernelProofs.Rewrite
import KernelProofs.Steps
import KernelProofs.Pipeline
import KernelProofs.Order
import KernelProofs.Canon
import KernelProofs.Subst
import KernelProofs.CombUnary
import KernelProofs.CombBinary
import KernelProofs.CombAttr
import KernelProofs.CombSet
import KernelProofs.Template
import KernelProofs.Templates
import KernelProofs.ArtifactH
import KernelProofs.CombCall
import KernelProofs.Walk
import KernelProofs.AtypeAll
import KernelProofs.Classes
import KernelProofs.AtypeAllC
import KernelProofs.Validate
import KernelProofs.WellFormed
import KernelProofs.Typing
import KernelProofs.Bytecode
import KernelProofs.Sort
import KernelProofs.CompilerBasic
import KernelProofs.Compiler
import KernelProofs.Arena
import KernelProofs.Assemble
import KernelProofs.Authorizer
import KernelProofs.Wire
import KernelProofs.Restrict
import KernelProofs.Normalize
import KernelProofs.NormalizeM
import KernelProofs.ActionHolds
import KernelProofs.IR
import KernelProofs.Simplify
import KernelProofs.Tree
import KernelProofs.Schedule
import KernelProofs.Structure
import KernelProofs.Cost
import KernelProofs.FullPath
import KernelProofs.DecisionPath
import KernelProofs.SchemaDecode
import KernelProofs.Relink
import KernelProofs.RelinkCheck
import KernelProofs.SchemaIntern
import KernelProofs.SchemaCompile
import KernelProofs.SchemaWrite
import KernelProofs.SchemaDecompile
import KernelProofs.EndToEnd
import KernelProofs.Totality
import KernelProofs.TotalRelinkWire
import KernelProofs.TotalRelinkRead
import KernelProofs.TotalRelinkName
import KernelProofs.TotalRelinkLinks
import KernelProofs.TotalRelinkTypes
import KernelProofs.TotalRelinkCheck
import KernelProofs.TotalRelinkRows
import KernelProofs.TotalRelinkStage1
import KernelProofs.TotalRelinkStage2
import KernelProofs.TotalRelinkCompose
import KernelProofs.TotalRelinkFinal
import KernelProofs.TotalRelinkSchema
import KernelProofs.TotalRelinkNameEnc
import KernelProofs.TotalClone
import KernelProofs.TotalArena
import KernelProofs.TotalArtifactH
import KernelProofs.TotalWire
import KernelProofs.TotalWireSet
import KernelProofs.TotalWireTypes
import KernelProofs.TotalWireLinks
import KernelProofs.TotalLoad
import KernelProofs.TotalLoadSeed
import KernelProofs.TotalProg
import KernelProofs.TotalAssemble
import KernelProofs.TotalCanon
import KernelProofs.TotalEq
import KernelProofs.TotalLub
import KernelProofs.TotalCaps
import KernelProofs.TotalTypingBound
import KernelProofs.TotalSubst
import KernelProofs.TotalValidate
import KernelProofs.TotalCombCall
import KernelProofs.TotalWalk
import KernelProofs.TotalAtypeAll
import KernelProofs.TotalClasses
import KernelProofs.TotalWalkC
import KernelProofs.TotalTyping

/-- info: 'KernelProofs.string_lt_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.string_lt_iff

/-- info: 'KernelProofs.bytes_lt_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.bytes_lt_rel

/-- info: 'KernelProofs.insert_canonical_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.insert_canonical_rel

/-- info: 'KernelProofs.canonicalize_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.canonicalize_rel

/-- info: 'KernelProofs.canonicalize_make_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.canonicalize_make_rel

/-- info: 'KernelProofs.policy_to_expr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.policy_to_expr_rel

/-- info: 'KernelProofs.substitute_action_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.substitute_action_rel

/-- info: 'KernelProofs.ch_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ch_loop

/-- info: 'KernelProofs.sub_action_list_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sub_action_list_rel

/-- info: 'KernelProofs.sub_action_rec_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sub_action_rec_rel

/-- info: 'KernelProofs.sub_action_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sub_action_rel_n

/-- info: 'KernelProofs.subst_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.subst_rel

/-- info: 'KernelProofs.elems_e_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.elems_e_rel

/-- info: 'KernelProofs.subty_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.subty_rel

/-- info: 'KernelProofs.act_descendent_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.act_descendent_of_rel

/-- info: 'KernelProofs.env_descendent_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.env_descendent_of_rel

/-- info: 'KernelProofs.entity_uid_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entity_uid_rel

/-- info: 'KernelProofs.entity_uids_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entity_uids_rel

/-- info: 'KernelProofs.action_uid_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.action_uid_rel

/-- info: 'KernelProofs.type_of_in_e_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_in_e_rel

/-- info: 'KernelProofs.type_of_in_s_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_in_s_rel

/-- info: 'KernelProofs.type_of_unary_app_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_unary_app_rel

/-- info: 'KernelProofs.typeOfBinaryApp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.typeOfBinaryApp_eq

/-- info: 'KernelProofs.type_of_has_tag_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_has_tag_rel

/-- info: 'KernelProofs.type_of_get_tag_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_get_tag_rel

/-- info: 'KernelProofs.if_lub_then_bool_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.if_lub_then_bool_rel

/-- info: 'KernelProofs.binary_ty_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.binary_ty_rel

/-- info: 'KernelProofs.type_of_binary_app_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_binary_app_rel

/-- info: 'KernelProofs.type_of_or_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_or_rel

/-- info: 'KernelProofs.typeOfHasAttr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.typeOfHasAttr_eq

/-- info: 'KernelProofs.typeOfGetAttr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.typeOfGetAttr_eq

/-- info: 'KernelProofs.typeOfExtHasAttr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.typeOfExtHasAttr_eq

/-- info: 'KernelProofs.has_attr_in_record_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.has_attr_in_record_rel

/-- info: 'KernelProofs.type_of_has_attr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_has_attr_rel

/-- info: 'KernelProofs.get_attr_ty_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.get_attr_ty_rel

/-- info: 'KernelProofs.type_of_ext_has_attr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_ext_has_attr_rel

/-- info: 'KernelProofs.type_of_ext_has_attr_node_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_ext_has_attr_node_rel

/-- info: 'KernelProofs.type_of_set_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_set_rel

/-- info: 'KernelProofs.type_of_record_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_record_rel

/-- info: 'KernelProofs.type_of_constructor_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_constructor_ok

/-- info: 'KernelProofs.safe_call_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.safe_call_ok

/-- info: 'KernelProofs.type_of_is_in_range_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_is_in_range_ok

/-- info: 'KernelProofs.typeOfCall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.typeOfCall_eq

/-- info: 'KernelProofs.call_ty_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.call_ty_ok

/-- info: 'KernelProofs.call_slim_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.call_slim_rel

/-- info: 'KernelProofs.type_of_call_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_call_rel

/-- info: 'KernelProofs.or_outs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.or_outs_rel

/-- info: 'KernelProofs.unary_outs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.unary_outs_rel

/-- info: 'KernelProofs.binary_outs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.binary_outs_rel

/-- info: 'KernelProofs.has_attr_outs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.has_attr_outs_rel

/-- info: 'KernelProofs.ext_has_attr_outs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ext_has_attr_outs_rel

/-- info: 'KernelProofs.imap_loop_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.imap_loop_st

/-- info: 'KernelProofs.take_out_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.take_out_from

/-- info: 'KernelProofs.kid_ref_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.kid_ref_rel

/-- info: 'KernelProofs.imap_loop_st2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.imap_loop_st2

/-- info: 'KernelProofs.index_mut_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.index_mut_from

/-- info: 'KernelProofs.take_out_from'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.take_out_from'

/-- info: 'KernelProofs.take_opt_outs_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.take_opt_outs_from

/-- info: 'KernelProofs.RColsAt.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.RColsAt.step

/-- info: 'KernelProofs.column_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.column_rel

/-- info: 'KernelProofs.list_rss_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.list_rss_rel

/-- info: 'KernelProofs.rec_column_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rec_column_rel

/-- info: 'KernelProofs.rec_rss_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rec_rss_rel

/-- info: 'KernelProofs.take_exprs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.take_exprs_rel

/-- info: 'KernelProofs.res_ofs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.res_ofs_rel

/-- info: 'KernelProofs.set_outs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.set_outs_rel

/-- info: 'KernelProofs.record_outs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.record_outs_rel

/-- info: 'KernelProofs.call_outs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.call_outs_rel

/-- info: 'KernelProofs.atypeAll_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atypeAll_len

/-- info: 'KernelProofs.atype_all_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_all_rel

/-- info: 'KernelProofs.request_types_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.request_types_rel

/-- info: 'KernelProofs.environments_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.environments_rel

/-- info: 'KernelProofs.check_entities_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.check_entities_rel

/-- info: 'KernelProofs.name_lt_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.name_lt_rel

/-- info: 'KernelProofs.uid_lt_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uid_lt_rel

/-- info: 'KernelProofs.schema_wf_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.schema_wf_rel

/-- info: 'KernelProofs.type_all_in_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_all_in_rel

/-- info: 'KernelProofs.merged_in_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.merged_in_rel

/-- info: 'KernelProofs.type_policies_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_policies_rel

/-- info: 'KernelProofs.type_in_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_in_rel

/-- info: 'KernelProofs.is_ff_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.is_ff_rel

/-- info: 'KernelProofs.is_bool_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.is_bool_rel

/-- info: 'KernelProofs.lit_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lit_eq_rel

/-- info: 'KernelProofs.merge_sort_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.merge_sort_rel

/-- info: 'KernelProofs.intern_lit_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.intern_lit_rel

/-- info: 'KernelProofs.ext_op_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ext_op_of_rel

/-- info: 'KernelProofs.unary_instr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.unary_instr_rel

/-- info: 'KernelProofs.binary_instr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.binary_instr_rel

/-- info: 'KernelProofs.fold_parsed_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fold_parsed_rel

/-- info: 'KernelProofs.fold_parsed_dt_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fold_parsed_dt_rel

/-- info: 'KernelProofs.fold_parsed_dur_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fold_parsed_dur_rel

/-- info: 'KernelProofs.fold_parsed_ip_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fold_parsed_ip_rel

/-- info: 'KernelProofs.hint_of_type_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.hint_of_type_rel

/-- info: 'KernelProofs.attr_hint_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.attr_hint_rel

/-- info: 'KernelProofs.dead_everywhere_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dead_everywhere_rel

/-- info: 'KernelProofs.ann_is_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ann_is_rel

/-- info: 'KernelProofs.fold_b_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fold_b_rel

/-- info: 'KernelProofs.is_true_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.is_true_rel

/-- info: 'KernelProofs.is_false_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.is_false_rel

/-- info: 'KernelProofs.worth_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.worth_rel

/-- info: 'KernelProofs.fill_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fill_rel

/-- info: 'KernelProofs.untyped_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.untyped_rel

/-- info: 'KernelProofs.shift_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.shift_rel

/-- info: 'KernelProofs.expr_ne_of_mctor' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.expr_ne_of_mctor

/-- info: 'KernelProofs.lookup_s_m_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lookup_s_m_loop_rel

/-- info: 'KernelProofs.lookup_s_m_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lookup_s_m_rel

/-- info: 'KernelProofs.lookup_m_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lookup_m_rel

/-- info: 'KernelProofs.occ_e_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.occ_e_rel

/-- info: 'KernelProofs.mexpr_eq_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.mexpr_eq_rel_n

/-- info: 'KernelProofs.mexpr_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.mexpr_eq_rel

/-- info: 'KernelProofs.vec_eq_rel_het' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vec_eq_rel_het

/-- info: 'KernelProofs.expr_mexpr_eq_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.expr_mexpr_eq_rel_n

/-- info: 'KernelProofs.expr_mexpr_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.expr_mexpr_eq_rel

/-- info: 'KernelProofs.sat_inc_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sat_inc_ok

/-- info: 'KernelProofs.occ_ar1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.occ_ar1

/-- info: 'KernelProofs.occ_ar2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.occ_ar2

/-- info: 'KernelProofs.occ_ar3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.occ_ar3

/-- info: 'KernelProofs.occ_c_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.occ_c_rel_n

/-- info: 'KernelProofs.occ_ge2_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.occ_ge2_rel

/-- info: 'KernelProofs.left_path_len_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.left_path_len_rel

/-- info: 'KernelProofs.left_at_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.left_at_rel

/-- info: 'KernelProofs.cands_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cands_rel

/-- info: 'KernelProofs.splits_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.splits_rel

/-- info: 'KernelProofs.compile_at_acc_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_at_acc_rel

/-- info: 'KernelProofs.compile_expr_acc_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_expr_acc_rel

/-- info: 'KernelProofs.compile_list_acc_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_list_acc_rel

/-- info: 'KernelProofs.compile_rec_acc_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_rec_acc_rel

/-- info: 'KernelProofs.bind_ctx_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.bind_ctx_rel

/-- info: 'KernelProofs.fold_ctor_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fold_ctor_rel

/-- info: 'KernelProofs.enc_name_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.enc_name_rel

/-- info: 'KernelProofs.push_u32_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_u32_ok

/-- info: 'KernelProofs.push_bytes_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_bytes_ok

/-- info: 'KernelProofs.uid_key_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uid_key_rel

/-- info: 'KernelProofs.key_view_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.key_view_ok

/-- info: 'KernelProofs.nats_le_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.nats_le_ok

/-- info: 'KernelProofs.first_entries_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.first_entries_rel

/-- info: 'KernelProofs.key_le_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.key_le_rel

/-- info: 'KernelProofs.canon_tbl_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.canon_tbl_rel

/-- info: 'KernelProofs.intern_uids_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.intern_uids_rel

/-- info: 'KernelProofs.asm_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.asm_rel

/-- info: 'KernelProofs.assemble_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.assemble_rel

/-- info: 'KernelProofs.push_u64_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_u64_ok

/-- info: 'KernelProofs.push_str_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_str_rel

/-- info: 'KernelProofs.push_uid_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_uid_rel

/-- info: 'KernelProofs.push_ip_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_ip_rel

/-- info: 'KernelProofs.push_ip_net_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_ip_net_rel

/-- info: 'KernelProofs.seed_lits_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.seed_lits_rel

/-- info: 'KernelProofs.keep_first_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.keep_first_rel

/-- info: 'KernelProofs.lit_ref_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lit_ref_rel

/-- info: 'KernelProofs.act_tbl_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.act_tbl_rel

/-- info: 'KernelProofs.to_p_instr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.to_p_instr_rel

/-- info: 'KernelProofs.to_packed_prog_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.to_packed_prog_rel

/-- info: 'KernelProofs.entry_hint_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entry_hint_rel

/-- info: 'KernelProofs.ety_hint_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ety_hint_rel

/-- info: 'KernelProofs.resolve_hint_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.resolve_hint_rel

/-- info: 'KernelProofs.resolve_hints_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.resolve_hints_rel

/-- info: 'KernelProofs.compile_prog_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_prog_rel

/-- info: 'KernelProofs.u32_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.u32_rel

/-- info: 'KernelProofs.str_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.str_wrel

/-- info: 'KernelProofs.pattern_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.pattern_wrel

/-- info: 'KernelProofs.strs_cons_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.strs_cons_wrel

/-- info: 'KernelProofs.opt_strs_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.opt_strs_wrel

/-- info: 'KernelProofs.entries_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entries_wrel

/-- info: 'KernelProofs.jmpact_ops_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.jmpact_ops_wrel

/-- info: 'KernelProofs.getatr_ops_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.getatr_ops_wrel

/-- info: 'KernelProofs.encode_instr_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_instr_wrel

/-- info: 'KernelProofs.encode_program_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_program_wrel

/-- info: 'KernelProofs.encode_prog_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_prog_wrel

/-- info: 'KernelProofs.encode_metadata_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_metadata_wrel

/-- info: 'KernelProofs.any_critical_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.any_critical_false

/-- info: 'KernelProofs.encode_policies_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_policies_wrel

/-- info: 'KernelProofs.magic_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.magic_rel

/-- info: 'KernelProofs.clone_mexpr_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_mexpr_ok

/-- info: 'KernelProofs.restrict_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.restrict_rel

/-- info: 'KernelProofs.cost_e_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cost_e_rel

/-- info: 'KernelProofs.share_idx_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.share_idx_rel

/-- info: 'KernelProofs.rassoc_body_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rassoc_body_rel

/-- info: 'KernelProofs.rassoc_policy_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rassoc_policy_rel

/-- info: 'KernelProofs.merged_and_slim_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.merged_and_slim_rel

/-- info: 'KernelProofs.merged_not_slim_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.merged_not_slim_rel

/-- info: 'KernelProofs.safe_anns_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.safe_anns_rel

/-- info: 'KernelProofs.conds_m_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.conds_m_rel

/-- info: 'KernelProofs.policy_m_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.policy_m_rel

/-- info: 'KernelProofs.rassoc_policy_m_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rassoc_policy_m_rel

/-- info: 'KernelProofs.policy_cut_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.policy_cut_rel

/-- info: 'KernelProofs.split_policy_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.split_policy_rel

/-- info: 'KernelProofs.split_policy_m_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.split_policy_m_rel

/-- info: 'KernelProofs.norm_merged_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.norm_merged_rel


/-- info: 'KernelProofs.may_hold_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.may_hold_rel

/-- info: 'KernelProofs.must_hold_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.must_hold_rel

/-- info: 'KernelProofs.has_action_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.has_action_rel

/-- info: 'KernelProofs.take_code_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.take_code_ok

/-- info: 'KernelProofs.take_code_in_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.take_code_in_ok

/-- info: 'KernelProofs.seqs_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.seqs_loop_rel

/-- info: 'KernelProofs.seqs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.seqs_rel

/-- info: 'KernelProofs.dispatch_in_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dispatch_in_loop_rel

/-- info: 'KernelProofs.dispatch_in_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dispatch_in_rel

/-- info: 'KernelProofs.uid_chain_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uid_chain_loop_rel

/-- info: 'KernelProofs.uid_chain_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uid_chain_rel

/-- info: 'KernelProofs.type_chain_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_chain_loop_rel

/-- info: 'KernelProofs.type_chain_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_chain_rel

/-- info: 'KernelProofs.pin_vars_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.pin_vars_rel

/-- info: 'KernelProofs.split_vars_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.split_vars_rel

/-- info: 'KernelProofs.pin_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.pin_of_rel

/-- info: 'KernelProofs.var_type_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.var_type_rel

/-- info: 'KernelProofs.test_cost_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.test_cost_rel

/-- info: 'KernelProofs.pays_pinned_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.pays_pinned_rel

/-- info: 'KernelProofs.envs_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.envs_of_rel

/-- info: 'KernelProofs.env_actions_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.env_actions_rel

/-- info: 'KernelProofs.groups_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.groups_of_rel

/-- info: 'KernelProofs.largest_last_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.largest_last_rel

/-- info: 'KernelProofs.group_by_key_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.group_by_key_rel

/-- info: 'KernelProofs.pinned_groups_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.pinned_groups_rel

/-- info: 'KernelProofs.code_same_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.code_same_rel

/-- info: 'KernelProofs.chain_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.chain_of_rel

/-- info: 'KernelProofs.chain_build_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.chain_build_rel

/-- info: 'KernelProofs.pairwise_disj_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.pairwise_disj_rel

/-- info: 'KernelProofs.merge_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.merge_eq_rel

/-- info: 'KernelProofs.merge_chain_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.merge_chain_rel

/-- info: 'KernelProofs.merge_action_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.merge_action_rel

/-- info: 'KernelProofs.index_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.index_rel

/-- info: 'KernelProofs.lower_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lower_tree_rel

/-- info: 'KernelProofs.item_class_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.item_class_rel

/-- info: 'KernelProofs.index_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.index_tree_rel

/-- info: 'KernelProofs.split_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.split_tree_rel

/-- info: 'KernelProofs.schedule_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.schedule_rel

/-- info: 'KernelProofs.cut_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cut_rel

/-- info: 'KernelProofs.run_forbids_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.run_forbids_rel

/-- info: 'KernelProofs.run_permits_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.run_permits_rel

/-- info: 'KernelProofs.scope_only_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.scope_only_rel

/-- info: 'KernelProofs.needs_handler_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.needs_handler_rel

/-- info: 'KernelProofs.peel_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.peel_rel

/-- info: 'KernelProofs.block_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.block_rel

/-- info: 'KernelProofs.full_block_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.full_block_rel

/-- info: 'KernelProofs.class_typing_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.class_typing_rel

/-- info: 'KernelProofs.class_block_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.class_block_rel

/-- info: 'KernelProofs.stops_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.stops_rel

/-- info: 'KernelProofs.allow_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.allow_of_rel

/-- info: 'KernelProofs.decision_block_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decision_block_rel

/-- info: 'KernelProofs.scope_ff_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.scope_ff_rel

/-- info: 'KernelProofs.live_for_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.live_for_rel

/-- info: 'KernelProofs.block_min_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.block_min_rel

/-- info: 'KernelProofs.skipped_cost_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.skipped_cost_rel

/-- info: 'KernelProofs.pays_full_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.pays_full_rel

/-- info: 'KernelProofs.full_split_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.full_split_rel

/-- info: 'KernelProofs.full_lower_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.full_lower_rel

/-- info: 'KernelProofs.false_everywhere_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.false_everywhere_rel

/-- info: 'KernelProofs.full_path_code_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.full_path_code_of_rel

/-- info: 'KernelProofs.holds_positions_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.holds_positions_rel

/-- info: 'KernelProofs.action_key_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.action_key_rel

/-- info: 'KernelProofs.live_acts_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.live_acts_rel

/-- info: 'KernelProofs.any_holds_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.any_holds_rel

/-- info: 'KernelProofs.live_in_acts_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.live_in_acts_rel

/-- info: 'KernelProofs.live_in_envs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.live_in_envs_rel

/-- info: 'KernelProofs.live_in_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.live_in_rel

/-- info: 'KernelProofs.action_classes_sa_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.action_classes_sa_rel

/-- info: 'KernelProofs.class_tree_sa_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.class_tree_sa_rel

/-- info: 'KernelProofs.dispatch_tree_sa_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dispatch_tree_sa_rel

/-- info: 'KernelProofs.full_tree_sa_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.full_tree_sa_rel

/-- info: 'KernelProofs.arrange_sa_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.arrange_sa_rel

/-- info: 'KernelProofs.full_path_code_of_sa_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.full_path_code_of_sa_rel

/-- info: 'KernelProofs.restrict_item_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.restrict_item_rel

/-- info: 'KernelProofs.profile_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.profile_rel

/-- info: 'KernelProofs.conjuncts_m_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.conjuncts_m_rel

/-- info: 'KernelProofs.kept_conj_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.kept_conj_rel

/-- info: 'KernelProofs.saving_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.saving_rel

/-- info: 'KernelProofs.exec_order_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.exec_order_rel

/-- info: 'KernelProofs.pays_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.pays_rel

/-- info: 'KernelProofs.block_cost_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.block_cost_rel

/-- info: 'KernelProofs.sort_by_cost_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sort_by_cost_rel

/-- info: 'KernelProofs.decision_phase_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decision_phase_rel

/-- info: 'KernelProofs.branch_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.branch_tree_rel

/-- info: 'KernelProofs.branch_fall_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.branch_fall_rel

/-- info: 'KernelProofs.branch_split_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.branch_split_rel

/-- info: 'KernelProofs.raw_split_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.raw_split_rel

/-- info: 'KernelProofs.fall_split_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fall_split_rel

/-- info: 'KernelProofs.split_branch_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.split_branch_rel

/-- info: 'KernelProofs.raw_branch_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.raw_branch_rel

/-- info: 'KernelProofs.split_fall_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.split_fall_rel

/-- info: 'KernelProofs.decision_lower_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decision_lower_rel

/-- info: 'KernelProofs.class_items_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.class_items_rel

/-- info: 'KernelProofs.per_action_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.per_action_rel

/-- info: 'KernelProofs.class_key_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.class_key_rel

/-- info: 'KernelProofs.action_key_class_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.action_key_class_rel

/-- info: 'KernelProofs.action_class_size_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.action_class_size_rel

/-- info: 'KernelProofs.class_list_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.class_list_rel

/-- info: 'KernelProofs.hoistable_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.hoistable_rel

/-- info: 'KernelProofs.hoistable_last_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.hoistable_last_rel

/-- info: 'KernelProofs.in_every_leaf_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.in_every_leaf_rel

/-- info: 'KernelProofs.shared_positions_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.shared_positions_rel

/-- info: 'KernelProofs.factored_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.factored_tree_rel

/-- info: 'KernelProofs.decision_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decision_tree_rel

/-- info: 'KernelProofs.decision_path_code_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decision_path_code_of_rel

/-- info: 'KernelProofs.mem_expr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.mem_expr_rel

/-- info: 'KernelProofs.cond_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cond_eq_rel

/-- info: 'KernelProofs.mem_cond_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.mem_cond_rel

/-- info: 'KernelProofs.conds_sub_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.conds_sub_rel

/-- info: 'KernelProofs.conds_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.conds_eq_rel

/-- info: 'KernelProofs.seen_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.seen_mem

/-- info: 'KernelProofs.dedup_list_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dedup_list_rel

/-- info: 'KernelProofs.fold_l_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fold_l_rel

/-- info: 'KernelProofs.dedup_body_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dedup_body_rel

/-- info: 'KernelProofs.cond_seen_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cond_seen_rel

/-- info: 'KernelProofs.dedup_cond_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dedup_cond_rel

/-- info: 'KernelProofs.dedup_conds_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dedup_conds_rel

/-- info: 'KernelProofs.dedup_policy_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dedup_policy_rel

/-- info: 'KernelProofs.scope_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.scope_eq_rel

/-- info: 'KernelProofs.action_scope_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.action_scope_eq_rel

/-- info: 'KernelProofs.effect_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.effect_eq_rel

/-- info: 'KernelProofs.dominates_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dominates_rel

/-- info: 'KernelProofs.dominated_before_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dominated_before_rel

/-- info: 'KernelProofs.drop_dom_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.drop_dom_rel

/-- info: 'KernelProofs.dedup_conj_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dedup_conj_rel

/-- info: 'KernelProofs.norm_step_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.norm_step_rel

/-- info: 'KernelProofs.drop_dominated_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.drop_dominated_rel

/-- info: 'KernelProofs.Refines.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.Refines.seq

/-- info: 'KernelProofs.dedup_conj_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dedup_conj_refines

/-- info: 'KernelProofs.norm_step_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.norm_step_refines

/-- info: 'KernelProofs.drop_dominated_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.drop_dominated_refines

/-- info: 'KernelProofs.full_policy_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.full_policy_seq

/-- info: 'KernelProofs.decision_policy_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decision_policy_seq

/-- info: 'KernelProofs.full_policy_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.full_policy_rel

/-- info: 'KernelProofs.decision_policy_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decision_policy_rel

/-- info: 'KernelProofs.decision_items_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decision_items_rel

/-- info: 'KernelProofs.full_policies_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.full_policies_rel

/-- info: 'KernelProofs.decision_policies_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decision_policies_rel

/-- info: 'KernelProofs.merge_action_step_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.merge_action_step_refines

/-- info: 'KernelProofs.nop_at_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.nop_at_rel

/-- info: 'KernelProofs.prefix_counts_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.prefix_counts_rel

/-- info: 'KernelProofs.new_pos_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.new_pos_rel

/-- info: 'KernelProofs.remap_tbl_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.remap_tbl_rel

/-- info: 'KernelProofs.remap_instr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.remap_instr_rel

/-- info: 'KernelProofs.drop_nop_jumps_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.drop_nop_jumps_rel

/-- info: 'KernelProofs.drop_nop_jumps_step_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.drop_nop_jumps_step_refines

/-- info: 'KernelProofs.prog_code_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.prog_code_rel

/-- info: 'KernelProofs.decision_code3_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decision_code3_rel

/-- info: 'KernelProofs.full_code3_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.full_code3_rel

/-- info: 'KernelProofs.decision_path_lower_items_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decision_path_lower_items_rel

/-- info: 'KernelProofs.drop_empty_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.drop_empty_rel_n

/-- info: 'KernelProofs.drop_empty_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.drop_empty_rel

/-- info: 'KernelProofs.phase_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.phase_tree_rel

/-- info: 'KernelProofs.is_empty_leaf_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.is_empty_leaf_rel

/-- info: 'KernelProofs.full_code_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.full_code_rel

/-- info: 'KernelProofs.full_code_rel_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.full_code_rel_steps

/-- info: 'KernelProofs.decision_code_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decision_code_rel

/-- info: 'KernelProofs.decision_code_rel_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decision_code_rel_steps

/-- info: 'KernelProofs.decision_path_code_of_items_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decision_path_code_of_items_rel

/-- info: 'KernelProofs.decision_prog_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decision_prog_rel

/-- info: 'KernelProofs.full_prog_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.full_prog_rel

/-- info: 'KernelProofs.policy_heads_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.policy_heads_rel

/-- info: 'KernelProofs.kind_prog_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.kind_prog_rel

/-- info: 'KernelProofs.compile_typed_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_typed_rel

/-- info: 'KernelProofs.template_link_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.template_link_rel

/-- info: 'KernelProofs.link_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_with_rel

/-- info: 'KernelProofs.link_all_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_all_rel

/-- info: 'KernelProofs.tinput_linked_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.tinput_linked_rel

/-- info: 'KernelProofs.trueified_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.trueified_rel

/-- info: 'KernelProofs.slot_uid_valid_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.slot_uid_valid_rel

/-- info: 'KernelProofs.slots_valid_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.slots_valid_rel

/-- info: 'KernelProofs.slot_test_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.slot_test_rel

/-- info: 'KernelProofs.slot_ff_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.slot_ff_rel

/-- info: 'KernelProofs.fail_envs_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fail_envs_of_rel

/-- info: 'KernelProofs.root_types_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.root_types_rel

/-- info: 'KernelProofs.link_valid_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_valid_with_rel

/-- info: 'KernelProofs.fresh_eid_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fresh_eid_rel

/-- info: 'KernelProofs.slot_candidates_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.slot_candidates_rel

/-- info: 'KernelProofs.candidate_envs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.candidate_envs_rel

/-- info: 'KernelProofs.has_valid_link_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.has_valid_link_with_rel

/-- info: 'KernelProofs.slot_types_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.slot_types_rel

/-- info: 'KernelProofs.type_candidates_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_candidates_rel

/-- info: 'KernelProofs.link_types_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_types_with_rel

/-- info: 'KernelProofs.live_envs_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.live_envs_of_rel

/-- info: 'KernelProofs.template_info_live_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.template_info_live_rel

/-- info: 'KernelProofs.template_block_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.template_block_with_rel

/-- info: 'KernelProofs.template_decision_block_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.template_decision_block_with_rel

/-- info: 'KernelProofs.forbids_prog_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.forbids_prog_rel

/-- info: 'KernelProofs.compile_template_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_template_with_rel

/-- info: 'KernelProofs.link_row_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_row_rel

/-- info: 'KernelProofs.link_rows_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_rows_rel

/-- info: 'KernelProofs.compile_templates_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_templates_with_rel

/-- info: 'KernelProofs.template_infos_live_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.template_infos_live_rel

/-- info: 'KernelProofs.check_templates_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.check_templates_rel

/-- info: 'KernelProofs.check_links_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.check_links_rel

/-- info: 'KernelProofs.link_heads_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_heads_rel

/-- info: 'KernelProofs.compile_set_t_i_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_set_t_i_rel

/-- info: 'KernelProofs.links_digest_input_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.links_digest_input_rel

/-- info: 'KernelProofs.bytes_le_lerel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.bytes_le_lerel

/-- info: 'KernelProofs.dedup_adj_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dedup_adj_rel

/-- info: 'KernelProofs.encode_link_types_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_link_types_wrel

/-- info: 'KernelProofs.encode_links_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_links_wrel

/-- info: 'KernelProofs.encode_policy_set_t_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_policy_set_t_rel

/-- info: 'KernelProofs.link_types_section_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_types_section_with_rel

/-- info: 'KernelProofs.compile_artifact_h_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_artifact_h_rel

/-- info: 'KernelProofs.read_u32_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.read_u32_rel

/-- info: 'KernelProofs.read_bytes_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.read_bytes_rel

/-- info: 'KernelProofs.validate_utf8_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.validate_utf8_ok

/-- info: 'KernelProofs.read_str_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.read_str_rel

/-- info: 'KernelProofs.read_list_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.read_list_rel

/-- info: 'KernelProofs.read_at_end_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.read_at_end_rel

/-- info: 'KernelProofs.dec_name_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dec_name_rel

/-- info: 'KernelProofs.rd_node_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_node_rel

/-- info: 'KernelProofs.rd_entry_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_entry_rel

/-- info: 'KernelProofs.rd_action_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_action_rel

/-- info: 'KernelProofs.action_order_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.action_order_rel

/-- info: 'KernelProofs.rd_schema_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_schema_rel

/-- info: 'KernelProofs.decode_schema_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decode_schema_rel

/-- info: 'KernelProofs.eid_ok_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.eid_ok_rel

/-- info: 'KernelProofs.uid_valid_in_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uid_valid_in_rel

/-- info: 'KernelProofs.rd_sections_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_sections_loop_rel

/-- info: 'KernelProofs.rd_template_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_template_rel

/-- info: 'KernelProofs.rd_row_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_row_rel

/-- info: 'KernelProofs.rd_rows_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_rows_rel

/-- info: 'KernelProofs.rd_links_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_links_rel

/-- info: 'KernelProofs.header_links_ok_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.header_links_ok_ok

/-- info: 'KernelProofs.rd_split_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_split_rel

/-- info: 'KernelProofs.split_artifact_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.split_artifact_rel

/-- info: 'KernelProofs.extract_range_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.extract_range_ok

/-- info: 'KernelProofs.rd_sigs_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_sigs_loop_rel

/-- info: 'KernelProofs.rd_types_entry_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_types_entry_rel

/-- info: 'KernelProofs.decode_link_types_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decode_link_types_rel

/-- info: 'KernelProofs.contains_bytes_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.contains_bytes_rel

/-- info: 'KernelProofs.fresh_check_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fresh_check_ok

/-- info: 'KernelProofs.removed_check_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.removed_check_ok

/-- info: 'KernelProofs.relink_check_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.relink_check_ok

/-- info: 'KernelProofs.added_row_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.added_row_rel

/-- info: 'KernelProofs.added_rows_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.added_rows_rel

/-- info: 'KernelProofs.new_rows_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.new_rows_rel

/-- info: 'KernelProofs.relink_digest_rows_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.relink_digest_rows_ok

/-- info: 'KernelProofs.find_section_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.find_section_rel

/-- info: 'KernelProofs.enc_raw_templates_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.enc_raw_templates_wrel

/-- info: 'KernelProofs.encode_raw_links_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_raw_links_wrel

/-- info: 'KernelProofs.encode_header_wrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_header_wrel

/-- info: 'KernelProofs.relink_header_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.relink_header_rel

/-- info: 'KernelProofs.compile_relink_rows_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_relink_rows_ok

/-- info: 'KernelProofs.compile_relink_1_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_relink_1_ok

/-- info: 'KernelProofs.compile_relink_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_relink_rel

/-- info: 'KernelProofs.tblInv_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.tblInv_empty

/-- info: 'KernelProofs.tblInv_intern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.tblInv_intern

/-- info: 'KernelProofs.intern_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.intern_rel

/-- info: 'KernelProofs.rebuild_loop0_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rebuild_loop0_rel

/-- info: 'KernelProofs.rebuild_loop1_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rebuild_loop1_rel

/-- info: 'KernelProofs.rebuild_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rebuild_rel

/-- info: 'KernelProofs.grow_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.grow_rel

/-- info: 'KernelProofs.best_in_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.best_in_loop_rel

/-- info: 'KernelProofs.lookup_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lookup_rel

/-- info: 'KernelProofs.push_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_rel

/-- info: 'KernelProofs.compile_type_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_type_rel

/-- info: 'KernelProofs.compile_tables_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_tables_rel

/-- info: 'KernelProofs.compile_schema_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_schema_rel

/-- info: 'KernelProofs.witems_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.witems_rel

/-- info: 'KernelProofs.wlist_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wlist_rel

/-- info: 'KernelProofs.wnode_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wnode_rel

/-- info: 'KernelProofs.wentry_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wentry_rel

/-- info: 'KernelProofs.waction_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.waction_rel

/-- info: 'KernelProofs.encode_tables_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_tables_rel

/-- info: 'KernelProofs.encode_schema_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_schema_rel

/-- info: 'KernelProofs.compile_schema_artifact_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_schema_artifact_rel

/-- info: 'KernelProofs.tables_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.tables_of_rel

/-- info: 'KernelProofs.schema_artifact_h_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.schema_artifact_h_rel

/-- info: 'KernelProofs.rust_cedarc_artifact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rust_cedarc_artifact

/-- info: 'KernelProofs.rust_cedarc_decompile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rust_cedarc_decompile

/-- info: 'KernelProofs.rust_cedarc_artifact_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rust_cedarc_artifact_c

/-- info: 'KernelProofs.rust_cedarc_schema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rust_cedarc_schema

/-- info: 'KernelProofs.rust_cedarc_schema_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rust_cedarc_schema_sorted

/-- info: 'KernelProofs.rust_cedarc_relink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rust_cedarc_relink

/-- info: 'KernelProofs.compileArtifactH_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compileArtifactH_set

/-- info: 'KernelProofs.rust_cedarc_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rust_cedarc_accepted

/-- info: 'KernelProofs.rust_cedarc_authorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rust_cedarc_authorization

/-- info: 'KernelProofs.rust_cedarc_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rust_cedarc_decision

/-- info: 'KernelProofs.rust_cedarc_accepted_compiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rust_cedarc_accepted_compiles

/-- info: 'KernelProofs.isAuthorizedP_linksDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.isAuthorizedP_linksDigest

/-- info: 'KernelProofs.decideP_linksDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decideP_linksDigest

/-- info: 'KernelProofs.rust_tables_of_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rust_tables_of_total

/-- info: 'KernelProofs.rust_tables_of_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rust_tables_of_ok_iff

/-- info: 'KernelProofs.rust_tables_of_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rust_tables_of_fails

/-- info: 'KernelProofs.rust_cedarc_schema_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rust_cedarc_schema_total

/-- info: 'KernelProofs.utf8_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.utf8_at_zero

/-- info: 'KernelProofs.utf8_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.utf8_at_spec

/-- info: 'KernelProofs.u8_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.u8_tot

/-- info: 'KernelProofs.u32_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.u32_tot

/-- info: 'KernelProofs.extract_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.extract_loop_spec

/-- info: 'KernelProofs.bytes_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.bytes_tot

/-- info: 'KernelProofs.validate_utf8_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.validate_utf8_loop_true

/-- info: 'KernelProofs.run_bind_ok_inv' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.run_bind_ok_inv

/-- info: 'KernelProofs.str_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.str_tot

/-- info: 'KernelProofs.items_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.items_tot

/-- info: 'KernelProofs.list_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.list_tot

/-- info: 'KernelProofs.at_end_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.at_end_tot

/-- info: 'KernelProofs.spec_ok_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.spec_ok_exists

/-- info: 'KernelProofs.vec_len_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vec_len_le

/-- info: 'KernelProofs.push_bytes_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_bytes_loop_spec

/-- info: 'KernelProofs.bytes_eq_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.bytes_eq_loop_spec

/-- info: 'KernelProofs.path_eq_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.path_eq_loop_spec

/-- info: 'KernelProofs.bytes_lt_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.bytes_lt_loop_spec

/-- info: 'KernelProofs.clone_path_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_path_loop_spec

/-- info: 'KernelProofs.spec_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.spec_of_ok

/-- info: 'KernelProofs.clone_uids_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_uids_loop_spec

/-- info: 'KernelProofs.path_lt_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.path_lt_loop_spec

/-- info: 'KernelProofs.uids_sorted_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uids_sorted_loop_spec

/-- info: 'KernelProofs.keys_sorted_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.keys_sorted_loop_spec

/-- info: 'KernelProofs.hash_bytes_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.hash_bytes_loop_spec

/-- info: 'KernelProofs.hash_path_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.hash_path_loop_spec

/-- info: 'KernelProofs.hash_fields_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.hash_fields_loop_spec

/-- info: 'KernelProofs.node_fields_eq_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.node_fields_eq_loop_spec

/-- info: 'KernelProofs.fields_below_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fields_below_loop_spec

/-- info: 'KernelProofs.best_in_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.best_in_loop_spec

/-- info: 'KernelProofs.rebuild_loop0_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rebuild_loop0_spec

/-- info: 'KernelProofs.forall_mem_set' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.forall_mem_set

/-- info: 'KernelProofs.getElem_len_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.getElem_len_le

/-- info: 'KernelProofs.rebuild_loop1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rebuild_loop1_spec

/-- info: 'KernelProofs.push_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_size

/-- info: 'KernelProofs.intern_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.intern_total

/-- info: 'KernelProofs.index_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.index_ok

/-- info: 'KernelProofs.add1_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.add1_ok

/-- info: 'KernelProofs.push_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_ok

/-- info: 'KernelProofs.actEids_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.actEids_cons

/-- info: 'KernelProofs.action_eids_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.action_eids_loop_total

/-- info: 'KernelProofs.find_ets_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.find_ets_loop_spec

/-- info: 'KernelProofs.eids_of_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.eids_of_total

/-- info: 'KernelProofs.fits_of_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fits_of_prefix

/-- info: 'KernelProofs.intern_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.intern_prefix

/-- info: 'KernelProofs.intern_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.intern_mem

/-- info: 'KernelProofs.prefix_of_intern_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.prefix_of_intern_eq

/-- info: 'KernelProofs.compileType_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compileType_prefix

/-- info: 'KernelProofs.compileFields_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compileFields_prefix

/-- info: 'KernelProofs.intern_ok_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.intern_ok_total

/-- info: 'KernelProofs.compile_fields_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_fields_loop_total

/-- info: 'KernelProofs.compile_record_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_record_total

/-- info: 'KernelProofs.compile_type_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_type_total

/-- info: 'KernelProofs.entityNodes_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entityNodes_prefix

/-- info: 'KernelProofs.compileTags_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compileTags_prefix

/-- info: 'KernelProofs.compileEntry_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compileEntry_prefix

/-- info: 'KernelProofs.compileAction_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compileAction_prefix

/-- info: 'KernelProofs.compileEntries_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compileEntries_prefix

/-- info: 'KernelProofs.compileActions_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compileActions_prefix

/-- info: 'KernelProofs.entity_nodes_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entity_nodes_loop_total

/-- info: 'KernelProofs.entity_nodes_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entity_nodes_total

/-- info: 'KernelProofs.max_depth_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.max_depth_ok

/-- info: 'KernelProofs.compile_tags_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_tags_total

/-- info: 'KernelProofs.compile_std_entry_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_std_entry_total

/-- info: 'KernelProofs.compile_enum_entry_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_enum_entry_total

/-- info: 'KernelProofs.compile_entry_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_entry_total

/-- info: 'KernelProofs.compile_action_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_action_total

/-- info: 'KernelProofs.compile_entries_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_entries_loop_total

/-- info: 'KernelProofs.compile_actions_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_actions_loop_total

/-- info: 'KernelProofs.compile_tables_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_tables_total

/-- info: 'KernelProofs.size_eq_length' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.size_eq_length

/-- info: 'KernelProofs.size_pushU8' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.size_pushU8

/-- info: 'KernelProofs.size_pushU32' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.size_pushU32

/-- info: 'KernelProofs.size_pushBytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.size_pushBytes

/-- info: 'KernelProofs.wu32_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wu32_grows

/-- info: 'KernelProofs.wu32_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wu32_total

/-- info: 'KernelProofs.wstr_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wstr_grows

/-- info: 'KernelProofs.wstr_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wstr_total

/-- info: 'KernelProofs.witems_grows' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.witems_grows

/-- info: 'KernelProofs.wlist_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wlist_grows

/-- info: 'KernelProofs.witems_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.witems_total

/-- info: 'KernelProofs.wlist_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wlist_total

/-- info: 'KernelProofs.esc_comp_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.esc_comp_loop_total

/-- info: 'KernelProofs.enc_name_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.enc_name_total

/-- info: 'KernelProofs.bind_ok_ex' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.bind_ok_ex

/-- info: 'KernelProofs.wu32_size' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.wu32_size

/-- info: 'KernelProofs.wstr_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wstr_size

/-- info: 'KernelProofs.wstr_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wstr_wtot

/-- info: 'KernelProofs.wu32_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wu32_wtot

/-- info: 'KernelProofs.weids_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.weids_grows

/-- info: 'KernelProofs.weids_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.weids_total

/-- info: 'KernelProofs.wrel_of_total' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.wrel_of_total

/-- info: 'KernelProofs.wfield_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wfield_grows

/-- info: 'KernelProofs.wfield_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wfield_total

/-- info: 'KernelProofs.wfield_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wfield_wtot

/-- info: 'KernelProofs.wnode_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wnode_grows

/-- info: 'KernelProofs.push_u8_ok_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_u8_ok_ex

/-- info: 'KernelProofs.wnode_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wnode_total

/-- info: 'KernelProofs.wnode_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wnode_wtot

/-- info: 'KernelProofs.wentry_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wentry_grows

/-- info: 'KernelProofs.wentry_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wentry_total

/-- info: 'KernelProofs.wentry_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wentry_wtot

/-- info: 'KernelProofs.wuid_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wuid_grows

/-- info: 'KernelProofs.wuid_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wuid_total

/-- info: 'KernelProofs.wuid_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wuid_wtot

/-- info: 'KernelProofs.waction_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.waction_grows

/-- info: 'KernelProofs.waction_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.waction_total

/-- info: 'KernelProofs.waction_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.waction_wtot

/-- info: 'KernelProofs.usize_max_ge' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.usize_max_ge

/-- info: 'KernelProofs.encodeTables_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encodeTables_fits

/-- info: 'KernelProofs.encode_tables_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_tables_grows

/-- info: 'KernelProofs.compile_schema_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_schema_total

/-- info: 'KernelProofs.encode_schema_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_schema_total

/-- info: 'KernelProofs.compile_schema_artifact_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_schema_artifact_total

/-- info: 'KernelProofs.wu32_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wu32_shift

/-- info: 'KernelProofs.wstr_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wstr_shift

/-- info: 'KernelProofs.witems_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.witems_shift

/-- info: 'KernelProofs.wlist_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wlist_shift

/-- info: 'KernelProofs.pushU8_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.pushU8_shift

/-- info: 'KernelProofs.weids_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.weids_shift

/-- info: 'KernelProofs.wfield_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wfield_shift

/-- info: 'KernelProofs.wnode_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wnode_shift

/-- info: 'KernelProofs.wentry_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wentry_shift

/-- info: 'KernelProofs.wuid_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wuid_shift

/-- info: 'KernelProofs.waction_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.waction_shift

/-- info: 'KernelProofs.encodeTables_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encodeTables_shift

/-- info: 'KernelProofs.tablesOf_size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.tablesOf_size_le

/-- info: 'KernelProofs.merge_loop0_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.merge_loop0_total

/-- info: 'KernelProofs.merge_loop1_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.merge_loop1_total

/-- info: 'KernelProofs.merge_loop2_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.merge_loop2_total

/-- info: 'KernelProofs.merge_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.merge_total

/-- info: 'KernelProofs.sort_range_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sort_range_total

/-- info: 'KernelProofs.merge_sort_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.merge_sort_total

/-- info: 'KernelProofs.bytes_le_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.bytes_le_loop_spec

/-- info: 'KernelProofs.order_le_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.order_le_spec

/-- info: 'KernelProofs.range_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.range_loop_spec

/-- info: 'KernelProofs.uid_key_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uid_key_total

/-- info: 'KernelProofs.action_keys_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.action_keys_loop_total

/-- info: 'KernelProofs.action_order_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.action_order_total

/-- info: 'KernelProofs.witems_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.witems_mem

/-- info: 'KernelProofs.witems_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.witems_len

/-- info: 'KernelProofs.wlist_items' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.wlist_items

/-- info: 'KernelProofs.wnode_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wnode_fits

/-- info: 'KernelProofs.wnode_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wnode_adds

/-- info: 'KernelProofs.waction_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.waction_key

/-- info: 'KernelProofs.encode_tables_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_tables_total

/-- info: 'KernelProofs.tables_of_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.tables_of_total

/-- info: 'KernelProofs.uid_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uid_eq_spec

/-- info: 'KernelProofs.uids_contain_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uids_contain_loop_spec

/-- info: 'KernelProofs.find_acts_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.find_acts_loop_spec

/-- info: 'KernelProofs.names_contain_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.names_contain_loop_spec

/-- info: 'KernelProofs.action_type_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.action_type_loop_spec

/-- info: 'KernelProofs.acts_contain_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.acts_contain_loop_spec

/-- info: 'KernelProofs.fields_sorted_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fields_sorted_loop_spec

/-- info: 'KernelProofs.names_sorted_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.names_sorted_loop_spec

/-- info: 'KernelProofs.eids_sorted_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.eids_sorted_loop_spec

/-- info: 'KernelProofs.ets_sorted_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ets_sorted_loop_spec

/-- info: 'KernelProofs.acts_sorted_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.acts_sorted_loop_spec

/-- info: 'KernelProofs.uids_subset_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uids_subset_loop_spec

/-- info: 'KernelProofs.transitive_from_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.transitive_from_loop_spec

/-- info: 'KernelProofs.transitive_action_hierarchy_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.transitive_action_hierarchy_loop_spec

/-- info: 'KernelProofs.acyclic_action_hierarchy_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.acyclic_action_hierarchy_loop_spec

/-- info: 'KernelProofs.ancestors_actions_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ancestors_actions_loop_spec

/-- info: 'KernelProofs.ancestors_declared_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ancestors_declared_loop_spec

/-- info: 'KernelProofs.entity_type_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entity_type_wf_spec

/-- info: 'KernelProofs.entity_types_wf_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entity_types_wf_loop_spec

/-- info: 'KernelProofs.fields_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fields_loop_total

/-- info: 'KernelProofs.cedar_type_lifted_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cedar_type_lifted_total

/-- info: 'KernelProofs.cedar_type_wf_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cedar_type_wf_total

/-- info: 'KernelProofs.entity_schema_wf_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entity_schema_wf_loop_spec

/-- info: 'KernelProofs.action_schema_wf_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.action_schema_wf_loop_spec

/-- info: 'KernelProofs.cty_eq_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cty_eq_total

/-- info: 'KernelProofs.names_contain_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.names_contain_spec

/-- info: 'KernelProofs.find_acts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.find_acts_spec

/-- info: 'KernelProofs.schema_wf_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.schema_wf_loop_spec

/-- info: 'KernelProofs.clone_cty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_cty_spec

/-- info: 'KernelProofs.push_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_loop_total

/-- info: 'KernelProofs.request_types_loop0_loop0_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.request_types_loop0_loop0_total

/-- info: 'KernelProofs.request_types_loop0_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.request_types_loop0_total

/-- info: 'KernelProofs.environments_loop0_loop0_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.environments_loop0_loop0_total

/-- info: 'KernelProofs.environments_loop0_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.environments_loop0_total

/-- info: 'KernelProofs.environments_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.environments_total

/-- info: 'KernelProofs.schema_wf_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.schema_wf_total

/-- info: 'KernelProofs.product_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.product_length

/-- info: 'KernelProofs.envCount_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.envCount_rel

/-- info: 'KernelProofs.envCount_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.envCount_eq

/-- info: 'KernelProofs.anyLinkSatIn_linksDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.anyLinkSatIn_linksDigest

/-- info: 'KernelProofs.vec_new_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.vec_new_val

/-- info: 'KernelProofs.push_u8_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_u8_spec

/-- info: 'KernelProofs.push_u32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_u32_spec

/-- info: 'KernelProofs.push_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_bytes_spec

/-- info: 'KernelProofs.bytes_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.bytes_eq_spec

/-- info: 'KernelProofs.path_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.path_eq_spec

/-- info: 'KernelProofs.name_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.name_eq_spec

/-- info: 'KernelProofs.clone_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_bytes_spec

/-- info: 'KernelProofs.clone_path_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_path_spec

/-- info: 'KernelProofs.clone_name_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_name_spec

/-- info: 'KernelProofs.clone_uid_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_uid_spec

/-- info: 'KernelProofs.clone_uids_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_uids_spec

/-- info: 'KernelProofs.name_lt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.name_lt_spec

/-- info: 'KernelProofs.uid_lt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uid_lt_spec

/-- info: 'KernelProofs.uids_sorted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uids_sorted_spec

/-- info: 'KernelProofs.hash_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.hash_word_spec

/-- info: 'KernelProofs.hash_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.hash_bytes_spec

/-- info: 'KernelProofs.hash_path_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.hash_path_spec

/-- info: 'KernelProofs.hash_fields_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.hash_fields_spec

/-- info: 'KernelProofs.node_hash_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.node_hash_spec

/-- info: 'KernelProofs.node_fields_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.node_fields_eq_spec

/-- info: 'KernelProofs.eids_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.eids_eq_spec

/-- info: 'KernelProofs.node_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.node_eq_spec

/-- info: 'KernelProofs.node_below_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.node_below_spec

/-- info: 'KernelProofs.lookup_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lookup_spec

/-- info: 'KernelProofs.rebuild_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rebuild_spec

/-- info: 'KernelProofs.grow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.grow_spec

/-- info: 'KernelProofs.push_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_spec

/-- info: 'KernelProofs.rc_deref_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rc_deref_spec

/-- info: 'KernelProofs.rc_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rc_new_spec

/-- info: 'KernelProofs.rc_clone_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rc_clone_spec

/-- info: 'KernelProofs.find_ets_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.find_ets_spec

/-- info: 'KernelProofs.action_type_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.action_type_spec

/-- info: 'KernelProofs.ets_contain_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ets_contain_spec

/-- info: 'KernelProofs.acts_contain_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.acts_contain_spec

/-- info: 'KernelProofs.fields_sorted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fields_sorted_spec

/-- info: 'KernelProofs.names_sorted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.names_sorted_spec

/-- info: 'KernelProofs.eids_sorted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.eids_sorted_spec

/-- info: 'KernelProofs.ets_sorted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ets_sorted_spec

/-- info: 'KernelProofs.acts_sorted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.acts_sorted_spec

/-- info: 'KernelProofs.cedar_type_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cedar_type_wf_spec

/-- info: 'KernelProofs.cedar_type_lifted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cedar_type_lifted_spec

/-- info: 'KernelProofs.record_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.record_wf_spec

/-- info: 'KernelProofs.fields_lifted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fields_lifted_spec

/-- info: 'KernelProofs.record_wf_lifted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.record_wf_lifted_spec

/-- info: 'KernelProofs.acyclic_action_hierarchy_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.acyclic_action_hierarchy_spec

/-- info: 'KernelProofs.transitive_action_hierarchy_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.transitive_action_hierarchy_spec

/-- info: 'KernelProofs.ancestors_actions_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ancestors_actions_spec

/-- info: 'KernelProofs.ancestors_declared_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ancestors_declared_spec

/-- info: 'KernelProofs.entity_types_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entity_types_wf_spec

/-- info: 'KernelProofs.standard_entry_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.standard_entry_wf_spec

/-- info: 'KernelProofs.entry_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entry_wf_spec

/-- info: 'KernelProofs.entity_schema_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entity_schema_wf_spec

/-- info: 'KernelProofs.action_entry_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.action_entry_wf_spec

/-- info: 'KernelProofs.action_schema_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.action_schema_wf_spec

/-- info: 'KernelProofs.fields_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fields_eq_spec

/-- info: 'KernelProofs.request_type_wf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.request_type_wf_spec

/-- info: 'KernelProofs.clone_fields_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_fields_spec

/-- info: 'KernelProofs.clone_names_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_names_spec

/-- info: 'KernelProofs.clone_entry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_entry_spec

/-- info: 'KernelProofs.clone_act_entry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_act_entry_spec

/-- info: 'KernelProofs.clone_ets_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_ets_spec

/-- info: 'KernelProofs.clone_acts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_acts_spec

/-- info: 'KernelProofs.names_eq_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.names_eq_loop_spec

/-- info: 'KernelProofs.names_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.names_eq_spec

/-- info: 'KernelProofs.contains_bytes_from_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.contains_bytes_from_loop_spec

/-- info: 'KernelProofs.contains_bytes_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.contains_bytes_loop_spec

/-- info: 'KernelProofs.any_row_id_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.any_row_id_loop_spec

/-- info: 'KernelProofs.find_raw_template_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.find_raw_template_loop_spec

/-- info: 'KernelProofs.sigs_contain_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sigs_contain_loop_spec

/-- info: 'KernelProofs.find_ety_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.find_ety_loop_spec

/-- info: 'KernelProofs.any_action_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.any_action_loop_spec

/-- info: 'KernelProofs.slot_env_find_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.slot_env_find_loop_spec

/-- info: 'KernelProofs.eid_ok_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.eid_ok_spec

/-- info: 'KernelProofs.find_ety_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.find_ety_spec

/-- info: 'KernelProofs.any_action_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.any_action_spec

/-- info: 'KernelProofs.entity_valid_in_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entity_valid_in_spec

/-- info: 'KernelProofs.uid_valid_in_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uid_valid_in_spec

/-- info: 'KernelProofs.slot_env_find_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.slot_env_find_spec

/-- info: 'KernelProofs.sigs_contain_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sigs_contain_spec

/-- info: 'KernelProofs.contains_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.contains_bytes_spec

/-- info: 'KernelProofs.contains_bytes_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.contains_bytes_from_spec

/-- info: 'KernelProofs.any_row_id_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.any_row_id_spec

/-- info: 'KernelProofs.find_raw_template_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.find_raw_template_spec

/-- info: 'KernelProofs.fresh_check_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fresh_check_loop_tot

/-- info: 'KernelProofs.policy_ids_take_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.policy_ids_take_loop_spec

/-- info: 'KernelProofs.policy_ids_take_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.policy_ids_take_spec

/-- info: 'KernelProofs.raw_template_ids_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.raw_template_ids_loop_spec

/-- info: 'KernelProofs.raw_template_ids_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.raw_template_ids_spec

/-- info: 'KernelProofs.kept_ids_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.kept_ids_loop_spec

/-- info: 'KernelProofs.kept_ids_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.kept_ids_spec

/-- info: 'KernelProofs.added_ids_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.added_ids_loop_spec

/-- info: 'KernelProofs.added_ids_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.added_ids_spec

/-- info: 'KernelProofs.removed_check_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.removed_check_loop_tot

/-- info: 'KernelProofs.forM_ok_all' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.forM_ok_all

/-- info: 'KernelProofs.relink_check_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.relink_check_tot

/-- info: 'KernelProofs.encode_header_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_header_grows

/-- info: 'KernelProofs.compile_relink_2_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_relink_2_tot

/-- info: 'KernelProofs.mapM_length_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.mapM_length_ok

/-- info: 'KernelProofs.relinkStage1_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.relinkStage1_inv

/-- info: 'KernelProofs.compileRelink_ok_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compileRelink_ok_inv

/-- info: 'KernelProofs.compile_relink_total_of_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_relink_total_of_decode

/-- info: 'KernelProofs.bytes_eq_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.bytes_eq_true

/-- info: 'KernelProofs.rd_row_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_row_tot

/-- info: 'KernelProofs.rd_rows_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_rows_loop_tot

/-- info: 'KernelProofs.rd_rows_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_rows_tot

/-- info: 'KernelProofs.rest_len_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rest_len_ex

/-- info: 'KernelProofs.rd_forbids_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_forbids_tot

/-- info: 'KernelProofs.rd_template_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_template_inst_tot

/-- info: 'KernelProofs.items_tot_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.items_tot_rel

/-- info: 'KernelProofs.rd_links_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_links_tot

/-- info: 'KernelProofs.row_effect_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.row_effect_ex

/-- info: 'KernelProofs.effect_eq_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.effect_eq_true

/-- info: 'KernelProofs.header_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.header_loop_tot

/-- info: 'KernelProofs.nat_sub_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.nat_sub_ex

/-- info: 'KernelProofs.header_links_ok_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.header_links_ok_tot

/-- info: 'KernelProofs.cepa_magic_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cepa_magic_ex

/-- info: 'KernelProofs.lift_run'_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lift_run'_inv

/-- info: 'KernelProofs.rd_sections_tot_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_sections_tot_rel

/-- info: 'KernelProofs.rd_split_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_split_tot

/-- info: 'KernelProofs.split_artifact_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.split_artifact_tot

/-- info: 'KernelProofs.usub_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.usub_ex

/-- info: 'KernelProofs.go_decB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.go_decB

/-- info: 'KernelProofs.uadd_ex'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uadd_ex'

/-- info: 'KernelProofs.decB_colon_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.decB_colon_other

/-- info: 'KernelProofs.usize_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.usize_two

/-- info: 'KernelProofs.vbs_push' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.vbs_push

/-- info: 'KernelProofs.dec_name_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dec_name_loop_tot

/-- info: 'KernelProofs.dec_name_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dec_name_tot

/-- info: 'KernelProofs.rd_name_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_name_tot

/-- info: 'KernelProofs.rd_name_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_name_inst_tot

/-- info: 'KernelProofs.rd_uid_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_uid_tot

/-- info: 'KernelProofs.rd_uid_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_uid_inst_tot

/-- info: 'KernelProofs.rd_str_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_str_inst_tot

/-- info: 'KernelProofs.tot_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.tot_rel

/-- info: 'KernelProofs.u8_tot_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.u8_tot_rel

/-- info: 'KernelProofs.u32_tot_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.u32_tot_rel

/-- info: 'KernelProofs.str_tot_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.str_tot_rel

/-- info: 'KernelProofs.bytes_tot_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.bytes_tot_rel

/-- info: 'KernelProofs.u8_eq_of_toU8' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.u8_eq_of_toU8

/-- info: 'KernelProofs.rd_effect_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_effect_tot

/-- info: 'KernelProofs.rd_test_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_test_tot

/-- info: 'KernelProofs.rd_kind_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_kind_tot

/-- info: 'KernelProofs.rd_policy_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_policy_tot

/-- info: 'KernelProofs.rd_policy_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_policy_inst_tot

/-- info: 'KernelProofs.lift_error_bind_run' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.lift_error_bind_run

/-- info: 'KernelProofs.rd_sections_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_sections_loop_tot

/-- info: 'KernelProofs.rd_sections_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_sections_tot

/-- info: 'KernelProofs.uadd_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uadd_ex

/-- info: 'KernelProofs.slot_count_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.slot_count_tot

/-- info: 'KernelProofs.throw_bind_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.throw_bind_run

/-- info: 'KernelProofs.rd_template_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_template_tot

/-- info: 'KernelProofs.mapM_ok_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.mapM_ok_mem

/-- info: 'KernelProofs.slot_uids_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.slot_uids_loop_tot

/-- info: 'KernelProofs.uids_valid_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uids_valid_loop_tot

/-- info: 'KernelProofs.uid_types_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uid_types_loop_spec

/-- info: 'KernelProofs.uid_types_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uid_types_spec

/-- info: 'KernelProofs.added_row_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.added_row_tot

/-- info: 'KernelProofs.added_rows_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.added_rows_loop_tot

/-- info: 'KernelProofs.added_rows_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.added_rows_tot

/-- info: 'KernelProofs.clone_plink_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_plink_spec

/-- info: 'KernelProofs.new_rows_loop1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.new_rows_loop1_spec

/-- info: 'KernelProofs.relink_digest_rows_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.relink_digest_rows_loop_tot

/-- info: 'KernelProofs.relink_digest_rows_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.relink_digest_rows_tot

/-- info: 'KernelProofs.find_section_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.find_section_loop_spec

/-- info: 'KernelProofs.find_section_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.find_section_spec

/-- info: 'KernelProofs.vec_eq_of_rbytes' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.vec_eq_of_rbytes

/-- info: 'KernelProofs.compile_relink_rows_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_relink_rows_tot

/-- info: 'KernelProofs.compile_relink_1_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_relink_1_tot

/-- info: 'KernelProofs.effect_code_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.effect_code_ex

/-- info: 'KernelProofs.kind_code_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.kind_code_ex

/-- info: 'KernelProofs.slot_test_code_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.slot_test_code_ex

/-- info: 'KernelProofs.foldE_len_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.foldE_len_le

/-- info: 'KernelProofs.foldE_mem_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.foldE_mem_le

/-- info: 'KernelProofs.polStep_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.polStep_ge

/-- info: 'KernelProofs.polStep_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.polStep_grows

/-- info: 'KernelProofs.secStep_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.secStep_ge

/-- info: 'KernelProofs.secStep_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.secStep_grows

/-- info: 'KernelProofs.encode_policies_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_policies_total_w

/-- info: 'KernelProofs.sections_body_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sections_body_total_w

/-- info: 'KernelProofs.encode_sections_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_sections_total_w

/-- info: 'KernelProofs.encode_metadata_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_metadata_total_w

/-- info: 'KernelProofs.str_eq_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.str_eq_size

/-- info: 'KernelProofs.encRawTemplate_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encRawTemplate_ge

/-- info: 'KernelProofs.encRawTemplate_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encRawTemplate_grows

/-- info: 'KernelProofs.enc_raw_template_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.enc_raw_template_total_w

/-- info: 'KernelProofs.linkStep_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.linkStep_ge

/-- info: 'KernelProofs.linkStep_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.linkStep_grows

/-- info: 'KernelProofs.encode_link_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_link_total_w

/-- info: 'KernelProofs.encode_link_rows_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_link_rows_total_w

/-- info: 'KernelProofs.enc_raw_templates_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.enc_raw_templates_total_w

/-- info: 'KernelProofs.encode_raw_links_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_raw_links_total_w

/-- info: 'KernelProofs.encode_header_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_header_total_w

/-- info: 'KernelProofs.encode_header_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_header_ge

/-- info: 'KernelProofs.relink_header_loop0_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.relink_header_loop0_spec

/-- info: 'KernelProofs.relink_header_loop1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.relink_header_loop1_spec

/-- info: 'KernelProofs.relink_header_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.relink_header_total

/-- info: 'KernelProofs.clone_sections_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_sections_loop_spec

/-- info: 'KernelProofs.with_section_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.with_section_ex

/-- info: 'KernelProofs.secStep_ge8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.secStep_ge8

/-- info: 'KernelProofs.encodeMetadata_sections_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encodeMetadata_sections_le

/-- info: 'KernelProofs.extract_range_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.extract_range_ex

/-- info: 'KernelProofs.rd_sigs_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_sigs_loop_tot

/-- info: 'KernelProofs.run'_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.run'_inv

/-- info: 'KernelProofs.rd_types_entry_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_types_entry_tot

/-- info: 'KernelProofs.rd_types_entries_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_types_entries_loop_tot

/-- info: 'KernelProofs.decode_link_types_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decode_link_types_tot

/-- info: 'KernelProofs.clone_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_loop_total

/-- info: 'KernelProofs.clone_bytes_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_bytes_total

/-- info: 'KernelProofs.clone_path_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_path_total

/-- info: 'KernelProofs.clone_name_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_name_total

/-- info: 'KernelProofs.clone_uid_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_uid_total

/-- info: 'KernelProofs.clone_prim_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_prim_total

/-- info: 'KernelProofs.clone_var_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_var_total

/-- info: 'KernelProofs.clone_pat_elem_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_pat_elem_total

/-- info: 'KernelProofs.clone_pattern_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_pattern_total

/-- info: 'KernelProofs.clone_unary_op_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_unary_op_total

/-- info: 'KernelProofs.clone_binary_op_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_binary_op_total

/-- info: 'KernelProofs.clone_ext_fun_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_ext_fun_total

/-- info: 'KernelProofs.clone_bt_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_bt_total

/-- info: 'KernelProofs.clone_ext_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_ext_total

/-- info: 'KernelProofs.clone_expr_total_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_expr_total_n

/-- info: 'KernelProofs.clone_expr_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_expr_total

/-- info: 'KernelProofs.clone_cty_total_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_cty_total_n

/-- info: 'KernelProofs.clone_cty_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_cty_total

/-- info: 'KernelProofs.clone_fields_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_fields_total

/-- info: 'KernelProofs.clone_key_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_key_total

/-- info: 'KernelProofs.clone_cap_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_cap_total

/-- info: 'KernelProofs.clone_caps_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_caps_total

/-- info: 'KernelProofs.clone_read_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_read_total

/-- info: 'KernelProofs.clone_reads_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_reads_total

/-- info: 'KernelProofs.clone_reads_opt_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_reads_opt_total

/-- info: 'KernelProofs.clone_slim_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_slim_total

/-- info: 'KernelProofs.clone_names_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_names_total

/-- info: 'KernelProofs.clone_uids_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_uids_total

/-- info: 'KernelProofs.clone_cty_opt_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_cty_opt_total

/-- info: 'KernelProofs.clone_entry_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_entry_total

/-- info: 'KernelProofs.clone_ets_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_ets_total

/-- info: 'KernelProofs.clone_act_entry_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_act_entry_total

/-- info: 'KernelProofs.clone_acts_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_acts_total

/-- info: 'KernelProofs.clone_scope_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_scope_total

/-- info: 'KernelProofs.clone_action_scope_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_action_scope_total

/-- info: 'KernelProofs.clone_condition_kind_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_condition_kind_total

/-- info: 'KernelProofs.clone_effect_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_effect_total

/-- info: 'KernelProofs.clone_condition_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_condition_total

/-- info: 'KernelProofs.clone_conditions_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_conditions_total

/-- info: 'KernelProofs.with_conditions_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.with_conditions_total

/-- info: 'KernelProofs.clone_policy_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_policy_total

/-- info: 'KernelProofs.clone_env_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_env_total

/-- info: 'KernelProofs.clone_ext_op_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_ext_op_total

/-- info: 'KernelProofs.clone_attr_hint_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_attr_hint_total

/-- info: 'KernelProofs.clone_num_kind_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_num_kind_total

/-- info: 'KernelProofs.clone_error_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_error_total

/-- info: 'KernelProofs.clone_jmp_tbl_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_jmp_tbl_total

/-- info: 'KernelProofs.clone_instr_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_instr_total

/-- info: 'KernelProofs.push_str_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_str_total

/-- info: 'KernelProofs.push_uid_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_uid_total

/-- info: 'KernelProofs.push_ip_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_ip_total

/-- info: 'KernelProofs.push_ip_net_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_ip_net_total

/-- info: 'KernelProofs.map_push_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.map_push_loop_total

/-- info: 'KernelProofs.enc_names_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.enc_names_total

/-- info: 'KernelProofs.enc_sigs_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.enc_sigs_total

/-- info: 'KernelProofs.policy_heads_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.policy_heads_total

/-- info: 'KernelProofs.append_sections_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.append_sections_total

/-- info: 'KernelProofs.wire_u32_size' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.wire_u32_size

/-- info: 'KernelProofs.wire_u32_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wire_u32_grows

/-- info: 'KernelProofs.wire_u32_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wire_u32_total

/-- info: 'KernelProofs.wire_str_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wire_str_size

/-- info: 'KernelProofs.wire_str_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wire_str_grows

/-- info: 'KernelProofs.wire_str_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wire_str_total

/-- info: 'KernelProofs.foldE_grows_art' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.foldE_grows_art

/-- info: 'KernelProofs.u32_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.u32_grows

/-- info: 'KernelProofs.str_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.str_grows

/-- info: 'KernelProofs.u32_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.u32_total_w

/-- info: 'KernelProofs.str_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.str_total_w

/-- info: 'KernelProofs.loop_tot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.loop_tot

/-- info: 'KernelProofs.str_size_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.str_size_ge
/-- info: 'KernelProofs.loop_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.loop_total

/-- info: 'KernelProofs.strs_body_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.strs_body_total

/-- info: 'KernelProofs.foldE_str_cons_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.foldE_str_cons_size

/-- info: 'KernelProofs.strs_cons_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.strs_cons_total

/-- info: 'KernelProofs.patStep_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.patStep_grows

/-- info: 'KernelProofs.pattern_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.pattern_total

/-- info: 'KernelProofs.optStep_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.optStep_grows

/-- info: 'KernelProofs.opt_strs_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.opt_strs_total

/-- info: 'KernelProofs.entStep_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entStep_grows

/-- info: 'KernelProofs.entries_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entries_total

/-- info: 'KernelProofs.jmpact_ops_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.jmpact_ops_total

/-- info: 'KernelProofs.getatr_ops_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.getatr_ops_total

/-- info: 'KernelProofs.jmpact_ops_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.jmpact_ops_size

/-- info: 'KernelProofs.var_code_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.var_code_total

/-- info: 'KernelProofs.encode_jmpact_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_jmpact_total

/-- info: 'KernelProofs.wire_pattern_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wire_pattern_grows

/-- info: 'KernelProofs.wire_strs_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wire_strs_grows

/-- info: 'KernelProofs.wire_optStrs_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.wire_optStrs_grows

/-- info: 'KernelProofs.size_pushU64' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.size_pushU64

/-- info: 'KernelProofs.size_pushI64' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.size_pushI64

/-- info: 'KernelProofs.encodeInstr_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encodeInstr_size

/-- info: 'KernelProofs.tot_push_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.tot_push_then

/-- info: 'KernelProofs.bool_code_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.bool_code_total

/-- info: 'KernelProofs.err_code_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.err_code_total

/-- info: 'KernelProofs.encode_instr_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_instr_total

/-- info: 'KernelProofs.encodeInstr_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encodeInstr_grows

/-- info: 'KernelProofs.encode_instrs_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_instrs_total

/-- info: 'KernelProofs.encode_program_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_program_total

/-- info: 'KernelProofs.encodeProgram_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encodeProgram_grows

/-- info: 'KernelProofs.encode_prog_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_prog_total

/-- info: 'KernelProofs.effect_code_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.effect_code_total

/-- info: 'KernelProofs.slot_test_code_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.slot_test_code_total

/-- info: 'KernelProofs.polStep_grows_art' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.polStep_grows_art

/-- info: 'KernelProofs.encode_policies_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_policies_total

/-- info: 'KernelProofs.encode_template_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_template_total

/-- info: 'KernelProofs.tplStep_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.tplStep_grows

/-- info: 'KernelProofs.encode_templates_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_templates_total

/-- info: 'KernelProofs.dedup_adj_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dedup_adj_loop_total

/-- info: 'KernelProofs.dedup_adj_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dedup_adj_total

/-- info: 'KernelProofs.mapM_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.mapM_get

/-- info: 'KernelProofs.mem_dedupAdj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.mem_dedupAdj

/-- info: 'KernelProofs.foldl_pushBytes_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.foldl_pushBytes_size

/-- info: 'KernelProofs.sigs_bytes_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sigs_bytes_loop_total

/-- info: 'KernelProofs.sigs_bytes_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sigs_bytes_total

/-- info: 'KernelProofs.push_all_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_all_total

/-- info: 'KernelProofs.bytes_le_leTot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.bytes_le_leTot

/-- info: 'KernelProofs.link_types_entry_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_types_entry_total

/-- info: 'KernelProofs.ltStep_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ltStep_grows

/-- info: 'KernelProofs.encode_link_types_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_link_types_total

/-- info: 'KernelProofs.uidStep_grows_art' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uidStep_grows_art

/-- info: 'KernelProofs.encode_uid_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_uid_total_w

/-- info: 'KernelProofs.encode_uids_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_uids_total_w

/-- info: 'KernelProofs.rowStep_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rowStep_grows

/-- info: 'KernelProofs.digest_row_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.digest_row_total_w

/-- info: 'KernelProofs.links_digest_input_rows_total_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.links_digest_input_rows_total_w

/-- info: 'KernelProofs.list_tot_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.list_tot_rel

/-- info: 'KernelProofs.throw_run_ne' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.throw_run_ne

/-- info: 'KernelProofs.rd_u32_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_u32_inst_tot

/-- info: 'KernelProofs.rd_eids_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_eids_tot

/-- info: 'KernelProofs.rd_req_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_req_0

/-- info: 'KernelProofs.rd_req_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_req_1

/-- info: 'KernelProofs.rd_field_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_field_tot

/-- info: 'KernelProofs.rd_field_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_field_inst_tot

/-- info: 'KernelProofs.rd_entity_node_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_entity_node_ex

/-- info: 'KernelProofs.rd_node_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_node_tot

/-- info: 'KernelProofs.rd_node_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_node_inst_tot

/-- info: 'KernelProofs.rd_tags_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_tags_0

/-- info: 'KernelProofs.rd_tags_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_tags_1

/-- info: 'KernelProofs.rd_entry_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_entry_tot

/-- info: 'KernelProofs.rd_entry_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_entry_inst_tot

/-- info: 'KernelProofs.rd_action_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_action_tot

/-- info: 'KernelProofs.rd_action_inst_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_action_inst_tot

/-- info: 'KernelProofs.nats_eq_loop_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.nats_eq_loop_true

/-- info: 'KernelProofs.nats_eq_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.nats_eq_true

/-- info: 'KernelProofs.forall₂_rnat_inj' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.forall₂_rnat_inj

/-- info: 'KernelProofs.cesc_magic_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cesc_magic_ex

/-- info: 'KernelProofs.rd_tables_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_tables_ex

/-- info: 'KernelProofs.rd_schema_tot0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rd_schema_tot0

/-- info: 'KernelProofs.decode_schema_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decode_schema_tot

/-- info: 'KernelProofs.compile_relink_total_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_relink_total_of_bound


/-- info: 'KernelProofs.new_rows_loop0_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.new_rows_loop0_ex

/-- info: 'KernelProofs.new_rows_tot'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.new_rows_tot'

/-- info: 'KernelProofs.encodeRawLinks_rows_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encodeRawLinks_rows_le

/-- info: 'KernelProofs.escChars_append'' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.escChars_append'

/-- info: 'KernelProofs.go_enc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.go_enc

/-- info: 'KernelProofs.encName_of_decName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encName_of_decName

/-- info: 'KernelProofs.u32_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.u32_run

/-- info: 'KernelProofs.bytes_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.bytes_run

/-- info: 'KernelProofs.str_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.str_run

/-- info: 'KernelProofs.SMono.mono' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.SMono.mono

/-- info: 'KernelProofs.smono_u32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.smono_u32

/-- info: 'KernelProofs.mono_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.mono_items

/-- info: 'KernelProofs.mono_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.mono_list

/-- info: 'KernelProofs.items_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.items_mem

/-- info: 'KernelProofs.list_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.list_mem

/-- info: 'KernelProofs.rdName_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rdName_run

/-- info: 'KernelProofs.rdUid_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rdUid_run

/-- info: 'KernelProofs.smono_rdUid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.smono_rdUid

/-- info: 'KernelProofs.rdAction_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rdAction_run

/-- info: 'KernelProofs.smono_rdAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.smono_rdAction

/-- info: 'KernelProofs.decodeSchema_acts_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.decodeSchema_acts_bound

/-- info: 'KernelProofs.compile_relink_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_relink_total
/-- info: 'KernelProofs.encode_uid_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_uid_wtot

/-- info: 'KernelProofs.encode_uids_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_uids_wtot

/-- info: 'KernelProofs.linkStep_grows_art' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.linkStep_grows_art

/-- info: 'KernelProofs.encode_link_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_link_wtot

/-- info: 'KernelProofs.encode_link_rows_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_link_rows_wtot

/-- info: 'KernelProofs.encodeProg_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encodeProg_grows

/-- info: 'KernelProofs.linksTail_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.linksTail_grows

/-- info: 'KernelProofs.encode_links_wtot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_links_wtot

/-- info: 'KernelProofs.act_tbl_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.act_tbl_loop_spec

/-- info: 'KernelProofs.eids_contain_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.eids_contain_loop_spec

/-- info: 'KernelProofs.keep_first_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.keep_first_loop_spec

/-- info: 'KernelProofs.to_p_instr_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.to_p_instr_spec

/-- info: 'KernelProofs.to_packed_prog_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.to_packed_prog_loop_spec

/-- info: 'KernelProofs.size_pushStr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.size_pushStr

/-- info: 'KernelProofs.size_pushUid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.size_pushUid

/-- info: 'KernelProofs.size_pushIpNet' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.size_pushIpNet

/-- info: 'KernelProofs.seedOne_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.seedOne_size

/-- info: 'KernelProofs.seedLitsList_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.seedLitsList_size

/-- info: 'KernelProofs.seed_lit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.seed_lit_total

/-- info: 'KernelProofs.seed_lits_list_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.seed_lits_list_loop_total

/-- info: 'KernelProofs.seed_lits_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.seed_lits_total

/-- info: 'KernelProofs.to_packed_prog_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.to_packed_prog_total

/-- info: 'KernelProofs.usize_max_gt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.usize_max_gt_zero

/-- info: 'KernelProofs.find_field_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.find_field_loop_spec

/-- info: 'KernelProofs.find_ets_loop_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.find_ets_loop_lt

/-- info: 'KernelProofs.find_ets_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.find_ets_lt

/-- info: 'KernelProofs.resolve_hints_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.resolve_hints_loop_spec

/-- info: 'KernelProofs.prefix_counts_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.prefix_counts_loop_spec

/-- info: 'KernelProofs.prefix_counts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.prefix_counts_spec

/-- info: 'KernelProofs.remap_tbl_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.remap_tbl_loop_spec

/-- info: 'KernelProofs.drop_nop_jumps_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.drop_nop_jumps_loop_spec

/-- info: 'KernelProofs.drop_nop_jumps_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.drop_nop_jumps_spec

/-- info: 'KernelProofs.push_u64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.push_u64_spec

/-- info: 'KernelProofs.lit_ref_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lit_ref_spec

/-- info: 'KernelProofs.act_tbl_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.act_tbl_spec

/-- info: 'KernelProofs.eids_contain_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.eids_contain_spec

/-- info: 'KernelProofs.keep_first_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.keep_first_spec

/-- info: 'KernelProofs.clone_var_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_var_spec

/-- info: 'KernelProofs.clone_pattern_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_pattern_spec

/-- info: 'KernelProofs.clone_error_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_error_spec

/-- info: 'KernelProofs.num_kind_tag_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.num_kind_tag_spec

/-- info: 'KernelProofs.attr_hint_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.attr_hint_word_spec

/-- info: 'KernelProofs.ext_p_instr_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ext_p_instr_spec

/-- info: 'KernelProofs.find_field_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.find_field_spec

/-- info: 'KernelProofs.entry_hint_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entry_hint_spec

/-- info: 'KernelProofs.ety_hint_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ety_hint_spec

/-- info: 'KernelProofs.nop_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.nop_at_spec

/-- info: 'KernelProofs.clone_instr_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_instr_spec

/-- info: 'KernelProofs.resolve_hint_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.resolve_hint_spec

/-- info: 'KernelProofs.resolve_hints_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.resolve_hints_spec

/-- info: 'KernelProofs.new_pos_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.new_pos_spec

/-- info: 'KernelProofs.remap_tbl_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.remap_tbl_spec

/-- info: 'KernelProofs.remap_instr_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.remap_instr_spec

/-- info: 'KernelProofs.le64_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.le64_loop_tot

/-- info: 'KernelProofs.le64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.le64_spec

/-- info: 'KernelProofs.words64_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.words64_loop_tot

/-- info: 'KernelProofs.words64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.words64_spec

/-- info: 'KernelProofs.key_view_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.key_view_loop_tot

/-- info: 'KernelProofs.key_view_loop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.key_view_loop_step

/-- info: 'KernelProofs.key_view_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.key_view_spec

/-- info: 'KernelProofs.nats_le_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.nats_le_loop_tot

/-- info: 'KernelProofs.nats_le_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.nats_le_spec

/-- info: 'KernelProofs.clone_u64s_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_u64s_eq

/-- info: 'KernelProofs.clone_tbl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_tbl_eq

/-- info: 'KernelProofs.entry_uid_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entry_uid_spec

/-- info: 'KernelProofs.uid_mem_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uid_mem_loop_tot

/-- info: 'KernelProofs.uid_mem_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uid_mem_spec

/-- info: 'KernelProofs.is_uid_entry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.is_uid_entry_spec

/-- info: 'KernelProofs.all_uids_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.all_uids_loop_tot

/-- info: 'KernelProofs.all_uids_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.all_uids_spec

/-- info: 'KernelProofs.first_entry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.first_entry_spec

/-- info: 'KernelProofs.first_entries_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.first_entries_loop_tot

/-- info: 'KernelProofs.first_entries_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.first_entries_spec

/-- info: 'KernelProofs.uid_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uid_key_spec

/-- info: 'KernelProofs.entry_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.entry_key_spec

/-- info: 'KernelProofs.sort_tbl_loop0_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sort_tbl_loop0_tot

/-- info: 'KernelProofs.sort_tbl_loop1_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sort_tbl_loop1_tot

/-- info: 'KernelProofs.key_le_spec_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.key_le_spec_le

/-- info: 'KernelProofs.key_le_spec_dup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.key_le_spec_dup

/-- info: 'KernelProofs.sort_tbl_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sort_tbl_spec

/-- info: 'KernelProofs.canon_tbl_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.canon_tbl_spec

/-- info: 'KernelProofs.clone_field_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_field_spec

/-- info: 'KernelProofs.clone_field_spec_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_field_spec_eq

/-- info: 'KernelProofs.canon_bytes_lt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.canon_bytes_lt_spec

/-- info: 'KernelProofs.canon_pos_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.canon_pos_loop_tot

/-- info: 'KernelProofs.canon_pos_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.canon_pos_spec

/-- info: 'KernelProofs.insert_canonical_loop0_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.insert_canonical_loop0_tot

/-- info: 'KernelProofs.insert_canonical_loop1_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.insert_canonical_loop1_tot

/-- info: 'KernelProofs.insert_canonical_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.insert_canonical_spec

/-- info: 'KernelProofs.canonicalize_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.canonicalize_loop_tot

/-- info: 'KernelProofs.canonicalize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.canonicalize_spec

/-- info: 'KernelProofs.uids_eq_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uids_eq_loop_tot

/-- info: 'KernelProofs.uids_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uids_eq_spec

/-- info: 'KernelProofs.prim_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.prim_eq_spec

/-- info: 'KernelProofs.var_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.var_eq_spec

/-- info: 'KernelProofs.pat_elem_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.pat_elem_eq_spec

/-- info: 'KernelProofs.bt_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.bt_eq_spec

/-- info: 'KernelProofs.ext_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ext_eq_spec

/-- info: 'KernelProofs.opt_u8_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.opt_u8_eq_spec

/-- info: 'KernelProofs.names_eq_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.names_eq_loop_tot

/-- info: 'KernelProofs.names_eq_spec_art' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.names_eq_spec_art

/-- info: 'KernelProofs.pattern_eq_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.pattern_eq_loop_tot

/-- info: 'KernelProofs.pattern_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.pattern_eq_spec

/-- info: 'KernelProofs.unary_op_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.unary_op_eq_spec

/-- info: 'KernelProofs.binary_op_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.binary_op_eq_spec

/-- info: 'KernelProofs.ext_fun_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ext_fun_eq_spec

/-- info: 'KernelProofs.ip_net_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ip_net_eq_spec

/-- info: 'KernelProofs.lit_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lit_eq_spec

/-- info: 'KernelProofs.exprs_eq_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.exprs_eq_loop_tot

/-- info: 'KernelProofs.exprs_eq_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.exprs_eq_tot

/-- info: 'KernelProofs.attr_exprs_eq_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.attr_exprs_eq_loop_tot

/-- info: 'KernelProofs.attr_exprs_eq_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.attr_exprs_eq_tot

/-- info: 'KernelProofs.rc_deref_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rc_deref_eq

/-- info: 'KernelProofs.expr_eq_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.expr_eq_tot

/-- info: 'KernelProofs.expr_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.expr_eq_spec

/-- info: 'KernelProofs.key_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.key_eq_spec

/-- info: 'KernelProofs.cap_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cap_eq_spec

/-- info: 'KernelProofs.read_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.read_eq_spec

/-- info: 'KernelProofs.cty_eq_spec_lub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cty_eq_spec_lub

/-- info: 'KernelProofs.lub_bool_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lub_bool_spec

/-- info: 'KernelProofs.lub_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lub_eq_spec

/-- info: 'KernelProofs.lub_fields_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lub_fields_loop_tot

/-- info: 'KernelProofs.lub_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lub_tot

/-- info: 'KernelProofs.lub_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lub_spec

/-- info: 'KernelProofs.subty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.subty_spec

/-- info: 'KernelProofs.as_bool_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.as_bool_spec

/-- info: 'KernelProofs.is_record_ty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.is_record_ty_spec

/-- info: 'KernelProofs.is_entity_ty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.is_entity_ty_spec

/-- info: 'KernelProofs.clone_cap_spec_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_cap_spec_step

/-- info: 'KernelProofs.clone_read_spec_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_read_spec_step

/-- info: 'KernelProofs.cap_mem_from_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cap_mem_from_loop_tot

/-- info: 'KernelProofs.cap_mem_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cap_mem_from_spec

/-- info: 'KernelProofs.cap_is_attr_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cap_is_attr_spec

/-- info: 'KernelProofs.cap_is_tag_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cap_is_tag_spec

/-- info: 'KernelProofs.caps_has_attr_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.caps_has_attr_loop_tot

/-- info: 'KernelProofs.caps_has_attr_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.caps_has_attr_spec

/-- info: 'KernelProofs.caps_has_tag_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.caps_has_tag_loop_tot

/-- info: 'KernelProofs.caps_has_tag_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.caps_has_tag_spec

/-- info: 'KernelProofs.reads_contains_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.reads_contains_loop_tot

/-- info: 'KernelProofs.reads_contains_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.reads_contains_spec

/-- info: 'KernelProofs.caps_inter_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.caps_inter_loop_tot

/-- info: 'KernelProofs.caps_inter_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.caps_inter_spec

/-- info: 'KernelProofs.unguarded_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.unguarded_loop_tot

/-- info: 'KernelProofs.unguarded_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.unguarded_spec

/-- info: 'KernelProofs.caps_union_loop0_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.caps_union_loop0_tot

/-- info: 'KernelProofs.caps_union_loop1_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.caps_union_loop1_tot

/-- info: 'KernelProofs.caps_union_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.caps_union_spec

/-- info: 'KernelProofs.append_reads_loop_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.append_reads_loop_tot

/-- info: 'KernelProofs.append_reads_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.append_reads_spec

/-- info: 'KernelProofs.cat_reads_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cat_reads_spec

/-- info: 'KernelProofs.and_reads_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.and_reads_spec

/-- info: 'KernelProofs.esz_le_xsz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.esz_le_xsz

/-- info: 'KernelProofs.xsz_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.xsz_rel

/-- info: 'KernelProofs.policy_to_expr_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.policy_to_expr_size

/-- info: 'KernelProofs.typingMeas_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.typingMeas_eq

/-- info: 'KernelProofs.sub_action_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sub_action_spec

/-- info: 'KernelProofs.sub_action_vt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sub_action_vt_spec

/-- info: 'KernelProofs.check_entities_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.check_entities_spec

/-- info: 'KernelProofs.type_of_if_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_if_spec

/-- info: 'KernelProofs.type_of_and_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_and_spec

/-- info: 'KernelProofs.type_of_or_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_or_spec

/-- info: 'KernelProofs.type_of_get_attr_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_get_attr_spec

/-- info: 'KernelProofs.type_of_binary_app_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_binary_app_spec

/-- info: 'KernelProofs.ext_has_attr_tot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ext_has_attr_tot

/-- info: 'KernelProofs.type_of_ext_has_attr_node_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_ext_has_attr_node_spec

/-- info: 'KernelProofs.outs_reads_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.outs_reads_spec

/-- info: 'KernelProofs.type_of_set_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_set_spec

/-- info: 'KernelProofs.type_of_record_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_record_spec

/-- info: 'KernelProofs.type_of_call_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_call_spec

/-- info: 'KernelProofs.type_of_if_outLe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_if_outLe

/-- info: 'KernelProofs.type_of_ext_has_attr_node_outLe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_ext_has_attr_node_outLe

/-- info: 'KernelProofs.take_out_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.take_out_le

/-- info: 'KernelProofs.and_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.and_outs_le

/-- info: 'KernelProofs.or_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.or_outs_le

/-- info: 'KernelProofs.ite_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ite_outs_le

/-- info: 'KernelProofs.unary_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.unary_outs_le

/-- info: 'KernelProofs.binary_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.binary_outs_le

/-- info: 'KernelProofs.get_attr_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.get_attr_outs_le

/-- info: 'KernelProofs.has_attr_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.has_attr_outs_le

/-- info: 'KernelProofs.ext_has_attr_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ext_has_attr_outs_le

/-- info: 'KernelProofs.ff_ins_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ff_ins_le

/-- info: 'KernelProofs.tt_ins_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.tt_ins_le

/-- info: 'KernelProofs.down_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.down_le

/-- info: 'KernelProofs.elem_ins_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.elem_ins_le

/-- info: 'KernelProofs.lit_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lit_outs_le

/-- info: 'KernelProofs.var_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.var_outs_le

/-- info: 'KernelProofs.anns_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.anns_of_le

/-- info: 'KernelProofs.column_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.column_le

/-- info: 'KernelProofs.rec_column_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rec_column_le

/-- info: 'KernelProofs.list_rss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.list_rss_le

/-- info: 'KernelProofs.rec_rss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.rec_rss_le

/-- info: 'KernelProofs.call_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.call_outs_le

/-- info: 'KernelProofs.set_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.set_outs_le

/-- info: 'KernelProofs.record_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.record_outs_le

/-- info: 'KernelProofs.atype_all_list_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_all_list_le

/-- info: 'KernelProofs.atype_all_rec_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_all_rec_le

/-- info: 'KernelProofs.atype_all_total_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_all_total_n

/-- info: 'KernelProofs.atype_all_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_all_spec

/-- info: 'KernelProofs.vtree_of_total_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vtree_of_total_n

/-- info: 'KernelProofs.vtree_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vtree_of_spec

/-- info: 'KernelProofs.env_ids_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.env_ids_spec

/-- info: 'KernelProofs.canon_row_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.canon_row_spec

/-- info: 'KernelProofs.canon_tab_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.canon_tab_spec

/-- info: 'KernelProofs.group_first_fit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.group_first_fit_spec

/-- info: 'KernelProofs.take_in_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.take_in_le

/-- info: 'KernelProofs.select_reps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.select_reps_le

/-- info: 'KernelProofs.expand_outs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.expand_outs_le

/-- info: 'KernelProofs.atype_all_list_c_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_all_list_c_le

/-- info: 'KernelProofs.atype_all_rec_c_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_all_rec_c_le

/-- info: 'KernelProofs.atype_node_c_of_ih' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_node_c_of_ih

/-- info: 'KernelProofs.atype_all_c_of_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_all_c_of_node

/-- info: 'KernelProofs.atype_all_c_total_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_all_c_total_n

/-- info: 'KernelProofs.atype_all_c_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_all_c_spec

/-- info: 'KernelProofs.root_ins_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.root_ins_spec

/-- info: 'KernelProofs.res_ofs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.res_ofs_spec

/-- info: 'KernelProofs.range_idx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.range_idx_spec

/-- info: 'KernelProofs.raw_ins_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.raw_ins_spec

/-- info: 'KernelProofs.root_ins_c_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.root_ins_c_spec

/-- info: 'KernelProofs.root_envs_c_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.root_envs_c_spec

/-- info: 'KernelProofs.type_all_in_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_all_in_spec

/-- info: 'KernelProofs.type_all_in_c_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_all_in_c_spec

/-- info: 'KernelProofs.merged_in_c_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.merged_in_c_spec

/-- info: 'KernelProofs.merged_in_all_c_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.merged_in_all_c_spec

/-- info: 'KernelProofs.type_policies_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_policies_total

/-- info: 'KernelProofs.type_policies_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_policies_complete

/-- info: 'KernelProofs.act_descendent_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.act_descendent_of_spec

/-- info: 'KernelProofs.env_descendent_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.env_descendent_of_spec

/-- info: 'KernelProofs.conditions_to_expr_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.conditions_to_expr_spec

-- The classes of environments (`Classes.lean`), the class walk (`AtypeAllC.lean`) and the
-- typing pass by classes (`Typing.lean`).

/-- info: 'KernelProofs.VarSet_union_assoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.VarSet_union_assoc

/-- info: 'KernelProofs.VarSet_union_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.VarSet_union_empty

/-- info: 'KernelProofs.vs_empty_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vs_empty_ok

/-- info: 'KernelProofs.vs_union_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vs_union_ok

/-- info: 'KernelProofs.vs_union_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vs_union_abs

/-- info: 'KernelProofs.vs_empty_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vs_empty_abs

/-- info: 'KernelProofs.usize_add_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.usize_add_ok

/-- info: 'KernelProofs.usize_sub_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.usize_sub_ok

/-- info: 'KernelProofs.usize_div_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.usize_div_ok

/-- info: 'KernelProofs.usize_rem_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.usize_rem_ok

/-- info: 'KernelProofs.vs_code_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vs_code_abs

/-- info: 'KernelProofs.fold_loop_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fold_loop_abs

/-- info: 'KernelProofs.vs_of_var_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vs_of_var_abs

/-- info: 'KernelProofs.RVT_vs' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.RVT_vs

/-- info: 'KernelProofs.RVTs_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.RVTs_iff

/-- info: 'KernelProofs.RVTr_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.RVTr_iff

/-- info: 'KernelProofs.foldl_vs_kids' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.foldl_vs_kids

/-- info: 'KernelProofs.foldl_vs_kids_rec' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.foldl_vs_kids_rec

/-- info: 'KernelProofs.vs_of_kids_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vs_of_kids_abs

/-- info: 'KernelProofs.vt_node_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vt_node_spec

/-- info: 'KernelProofs.vt_leaf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vt_leaf_spec

/-- info: 'KernelProofs.vt_one_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vt_one_spec

/-- info: 'KernelProofs.vt_two_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vt_two_spec

/-- info: 'KernelProofs.vt_three_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vt_three_spec

/-- info: 'KernelProofs.vtrees_of_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vtrees_of_rel_n

/-- info: 'KernelProofs.vtrees_of_rec_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vtrees_of_rec_rel_n

/-- info: 'KernelProofs.vtree_of_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vtree_of_rel_n

/-- info: 'KernelProofs.vtree_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vtree_of_rel

/-- info: 'KernelProofs.fields_eq_dec_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fields_eq_dec_rel

/-- info: 'KernelProofs.field_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.field_eq_rel

/-- info: 'KernelProofs.intern_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.intern_loop_spec

/-- info: 'KernelProofs.getD_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.getD_snoc

/-- info: 'KernelProofs.intern_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.intern_spec

/-- info: 'KernelProofs.invF_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.invF_iff

/-- info: 'KernelProofs.env_ids_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.env_ids_loop_spec

/-- info: 'KernelProofs.env_ids_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.env_ids_rel

/-- info: 'KernelProofs.get0_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.get0_val

/-- info: 'KernelProofs.PAk.refl' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.PAk.refl

/-- info: 'KernelProofs.PAk.symm' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.PAk.symm

/-- info: 'KernelProofs.PAk.trans' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.PAk.trans

/-- info: 'KernelProofs.projAgree_iff_fk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.projAgree_iff_fk

/-- info: 'KernelProofs.ids_agree_one_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ids_agree_one_val

/-- info: 'KernelProofs.ids_agree_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ids_agree_val

/-- info: 'KernelProofs.vs_of_code_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vs_of_code_abs

/-- info: 'KernelProofs.fF_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fF_spec

/-- info: 'KernelProofs.fF_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fF_le

/-- info: 'KernelProofs.fF_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fF_min

/-- info: 'KernelProofs.fF_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fF_idem

/-- info: 'KernelProofs.canon_row_inner_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.canon_row_inner_spec

/-- info: 'KernelProofs.filter_range_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.filter_range_pairwise

/-- info: 'KernelProofs.canon_row_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.canon_row_loop_spec

/-- info: 'KernelProofs.map_range_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.map_range_getD

/-- info: 'KernelProofs.canon_row_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.canon_row_rel

/-- info: 'KernelProofs.forall₂_map_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.forall₂_map_eq

/-- info: 'KernelProofs.canon_tab_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.canon_tab_rel

/-- info: 'KernelProofs.canon_of_envs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.canon_of_envs_rel

/-- info: 'KernelProofs.caps_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.caps_eq_rel

/-- info: 'KernelProofs.lf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lf_spec

/-- info: 'KernelProofs.lf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lf_le

/-- info: 'KernelProofs.lf_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lf_min

/-- info: 'KernelProofs.lf_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lf_idem

/-- info: 'KernelProofs.firstOcc_getD'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.firstOcc_getD'

/-- info: 'KernelProofs.ffFold_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ffFold_inv

/-- info: 'KernelProofs.ffFold_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ffFold_eq

/-- info: 'KernelProofs.keysOf_eq_keysI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.keysOf_eq_keysI

/-- info: 'KernelProofs.RIn.toK' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.RIn.toK

/-- info: 'KernelProofs.keysI_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.keysI_len

/-- info: 'KernelProofs.keysI_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.keysI_getD

/-- info: 'KernelProofs.canon_getD' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.canon_getD

/-- info: 'KernelProofs.canon_at_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.canon_at_val

/-- info: 'KernelProofs.same_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.same_key_spec

/-- info: 'KernelProofs.scan_classes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.scan_classes_spec

/-- info: 'KernelProofs.find_hit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.find_hit_spec

/-- info: 'KernelProofs.getD_snoc_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.getD_snoc_lt

/-- info: 'KernelProofs.slotInv_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.slotInv_push

/-- info: 'KernelProofs.slotInv_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.slotInv_set

/-- info: 'KernelProofs.deadInv_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.deadInv_push

/-- info: 'KernelProofs.findIdx?_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.findIdx?_first

/-- info: 'KernelProofs.findIdx?_none'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.findIdx?_none'

/-- info: 'KernelProofs.class_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.class_of_spec

/-- info: 'KernelProofs.ffFold_reps_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.ffFold_reps_lt

/-- info: 'KernelProofs.gff_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.gff_loop_spec

/-- info: 'KernelProofs.gff_loop0_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.gff_loop0_spec

/-- info: 'KernelProofs.slotInv_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.slotInv_empty

/-- info: 'KernelProofs.group_first_fit_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.group_first_fit_rel

/-- info: 'KernelProofs.union_action' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.union_action

/-- info: 'KernelProofs.varsOfList_action_cons' does not depend on any axioms -/
#guard_msgs in #print axioms KernelProofs.varsOfList_action_cons

/-- info: 'KernelProofs.mapOnVars_noact_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.mapOnVars_noact_n

/-- info: 'KernelProofs.vt_at_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vt_at_eq

/-- info: 'KernelProofs.vt_kid_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vt_kid_eq

/-- info: 'KernelProofs.leaf_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.leaf_ok

/-- info: 'KernelProofs.sub_action_list_vt_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sub_action_list_vt_rel

/-- info: 'KernelProofs.sub_action_rec_vt_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sub_action_rec_vt_rel

/-- info: 'KernelProofs.vt_kid0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vt_kid0

/-- info: 'KernelProofs.vt_kid1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vt_kid1

/-- info: 'KernelProofs.vt_kid2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.vt_kid2

/-- info: 'KernelProofs.sub_action_vt_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sub_action_vt_rel_n

/-- info: 'KernelProofs.subst_vt_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.subst_vt_rel

/-- info: 'KernelProofs.atypeC_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atypeC_split

/-- info: 'KernelProofs.group_own_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.group_own_len

/-- info: 'KernelProofs.atypeC_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atypeC_len

/-- info: 'KernelProofs.atypeCList_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atypeCList_len

/-- info: 'KernelProofs.atypeCRec_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atypeCRec_len

/-- info: 'KernelProofs.nodeC_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.nodeC_len

/-- info: 'KernelProofs.gff_reps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.gff_reps

/-- info: 'KernelProofs.gff_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.gff_own

/-- info: 'KernelProofs.gff_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.gff_sorted

/-- info: 'KernelProofs.gff_reps_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.gff_reps_lt

/-- info: 'KernelProofs.gff_own_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.gff_own_len

/-- info: 'KernelProofs.gff_own_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.gff_own_lt

/-- info: 'KernelProofs.findIdx_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.findIdx_sorted

/-- info: 'KernelProofs.gff_own_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.gff_own_rep

/-- info: 'KernelProofs.gff_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.gff_ident

/-- info: 'KernelProofs.gff_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.gff_small

/-- info: 'KernelProofs.nats_len' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.nats_len

/-- info: 'KernelProofs.mem_below_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.mem_below_rel

/-- info: 'KernelProofs.get0_nats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.get0_nats

/-- info: 'KernelProofs.compose_mem_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compose_mem_rel

/-- info: 'KernelProofs.anns_via_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.anns_via_rel

/-- info: 'KernelProofs.clone_out_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_out_ok

/-- info: 'KernelProofs.take_in_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.take_in_ok

/-- info: 'KernelProofs.take_succ_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.take_succ_map

/-- info: 'KernelProofs.select_reps_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.select_reps_loop_spec

/-- info: 'KernelProofs.select_reps_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.select_reps_rel

/-- info: 'KernelProofs.expand_loop0_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.expand_loop0_spec

/-- info: 'KernelProofs.mem_take_succ' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.mem_take_succ

/-- info: 'KernelProofs.expand_loop1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.expand_loop1_spec

/-- info: 'KernelProofs.expand_outs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.expand_outs_eq

/-- info: 'KernelProofs.classRes_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.classRes_rel

/-- info: 'KernelProofs.atypeC_len'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atypeC_len'

/-- info: 'KernelProofs.atype_all_list_c_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_all_list_c_loop_rel

/-- info: 'KernelProofs.atype_all_list_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_all_list_c_rel

/-- info: 'KernelProofs.atype_all_rec_c_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_all_rec_c_loop_rel

/-- info: 'KernelProofs.atype_all_rec_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_all_rec_c_rel

/-- info: 'KernelProofs.nodeC_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.nodeC_var

/-- info: 'KernelProofs.atype_node_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_node_c_rel

/-- info: 'KernelProofs.keysOf_len'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.keysOf_len'

/-- info: 'KernelProofs.map_range_getD'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.map_range_getD'

/-- info: 'KernelProofs.map_range_getD0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.map_range_getD0

/-- info: 'KernelProofs.map_getD_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.map_getD_range

/-- info: 'KernelProofs.classRes_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.classRes_range

/-- info: 'KernelProofs.group_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.group_ident

/-- info: 'KernelProofs.rin_k' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.rin_k

/-- info: 'KernelProofs.atype_all_c_grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_all_c_grouped

/-- info: 'KernelProofs.atype_all_c_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_all_c_rel_n

/-- info: 'KernelProofs.atype_all_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.atype_all_c_rel

/-- info: 'KernelProofs.range_idx_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.range_idx_rel

/-- info: 'KernelProofs.raw_ins_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.raw_ins_rel

/-- info: 'KernelProofs.canon_row_act' depends on axioms: [propext] -/
#guard_msgs in #print axioms KernelProofs.canon_row_act

/-- info: 'KernelProofs.subst_canon_act' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.subst_canon_act

/-- info: 'KernelProofs.root_expr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.root_expr_rel

/-- info: 'KernelProofs.root_ins_c_loop0_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.root_ins_c_loop0_spec

/-- info: 'KernelProofs.root_ins_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.root_ins_c_rel

/-- info: 'KernelProofs.root_envs_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.root_envs_c_rel

/-- info: 'KernelProofs.sameEA_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.sameEA_small

/-- info: 'KernelProofs.map_const_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.map_const_range

/-- info: 'KernelProofs.type_all_in_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_all_in_c_rel

/-- info: 'KernelProofs.typeAllInC_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.typeAllInC_len

/-- info: 'KernelProofs.merged_in_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.merged_in_c_rel

/-- info: 'KernelProofs.merged_in_all_c_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.merged_in_all_c_rel
