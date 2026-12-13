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

/-- info: 'KernelProofs.subst_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.subst_rel

/-- info: 'KernelProofs.elems_e_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.elems_e_rel

/-- info: 'KernelProofs.fields_e_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fields_e_rel

/-- info: 'KernelProofs.head_e_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.head_e_rel

/-- info: 'KernelProofs.head_re_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.head_re_rel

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

/-- info: 'KernelProofs.type_of_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_of_eq_rel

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

/-- info: 'KernelProofs.is_tt_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.is_tt_rel

/-- info: 'KernelProofs.is_ff_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.is_ff_rel

/-- info: 'KernelProofs.is_bool_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.is_bool_rel

/-- info: 'KernelProofs.lit_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lit_eq_rel

/-- info: 'KernelProofs.clone_instrs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_instrs_ok

/-- info: 'KernelProofs.clone_lits_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.clone_lits_ok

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

/-- info: 'KernelProofs.lookup_s_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lookup_s_rel

/-- info: 'KernelProofs.lookup_m_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.lookup_m_rel

/-- info: 'KernelProofs.occ_e_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.occ_e_rel

/-- info: 'KernelProofs.mexpr_eq_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.mexpr_eq_rel_n

/-- info: 'KernelProofs.mexpr_eq_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.mexpr_eq_rel

/-- info: 'KernelProofs.occ_m_rel_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.occ_m_rel_n

/-- info: 'KernelProofs.occ_m_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.occ_m_rel

/-- info: 'KernelProofs.left_path_len_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.left_path_len_rel

/-- info: 'KernelProofs.left_at_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.left_at_rel

/-- info: 'KernelProofs.cands_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cands_rel

/-- info: 'KernelProofs.cands_e_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cands_e_rel

/-- info: 'KernelProofs.splits_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.splits_rel

/-- info: 'KernelProofs.compile_at_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_at_rel

/-- info: 'KernelProofs.cond_at_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.cond_at_rel

/-- info: 'KernelProofs.compile_node_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_node_rel

/-- info: 'KernelProofs.bind_then_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.bind_then_rel

/-- info: 'KernelProofs.compile_one_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_one_rel

/-- info: 'KernelProofs.compile_expr_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_expr_rel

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

/-- info: 'KernelProofs.compile_list_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_list_rel

/-- info: 'KernelProofs.compile_rec_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_rec_rel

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

/-- info: 'KernelProofs.with_head_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.with_head_rel

/-- info: 'KernelProofs.intern_uids_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.intern_uids_rel

/-- info: 'KernelProofs.asm_x_acc_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.asm_x_acc_rel

/-- info: 'KernelProofs.asm_head_acc_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.asm_head_acc_rel

/-- info: 'KernelProofs.asm_x_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.asm_x_rel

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

/-- info: 'KernelProofs.encode_policy_set_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.encode_policy_set_rel

/-- info: 'KernelProofs.compile_encode_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_encode_rel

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

/-- info: 'KernelProofs.seqs_loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.seqs_loop_rel

/-- info: 'KernelProofs.seqs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.seqs_rel

/-- info: 'KernelProofs.dispatch_in_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dispatch_in_rel

/-- info: 'KernelProofs.uid_chain_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.uid_chain_rel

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

/-- info: 'KernelProofs.leaf_items_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.leaf_items_rel

/-- info: 'KernelProofs.item_class_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.item_class_rel

/-- info: 'KernelProofs.index_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.index_tree_rel

/-- info: 'KernelProofs.split_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.split_tree_rel

/-- info: 'KernelProofs.map_leaves_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.map_leaves_rel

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

/-- info: 'KernelProofs.dropped_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dropped_rel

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

/-- info: 'KernelProofs.action_classes_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.action_classes_rel

/-- info: 'KernelProofs.full_split_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.full_split_rel

/-- info: 'KernelProofs.class_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.class_tree_rel

/-- info: 'KernelProofs.dispatch_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.dispatch_tree_rel

/-- info: 'KernelProofs.full_tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.full_tree_rel

/-- info: 'KernelProofs.full_lower_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.full_lower_rel

/-- info: 'KernelProofs.arrange_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.arrange_rel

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

/-- info: 'KernelProofs.compile_policy_set_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_policy_set_rel

/-- info: 'KernelProofs.compile_artifact_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_artifact_rel

/-- info: 'KernelProofs.template_link_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.template_link_rel

/-- info: 'KernelProofs.link_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_with_rel

/-- info: 'KernelProofs.link_all_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_all_rel

/-- info: 'KernelProofs.tinput_linked_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.tinput_linked_rel

/-- info: 'KernelProofs.tinput_of_lists_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.tinput_of_lists_rel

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

/-- info: 'KernelProofs.fail_envs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fail_envs_rel

/-- info: 'KernelProofs.template_info_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.template_info_rel

/-- info: 'KernelProofs.link_valid_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_valid_with_rel

/-- info: 'KernelProofs.link_valid_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_valid_rel

/-- info: 'KernelProofs.fresh_eid_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.fresh_eid_rel

/-- info: 'KernelProofs.slot_candidates_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.slot_candidates_rel

/-- info: 'KernelProofs.candidate_envs_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.candidate_envs_rel

/-- info: 'KernelProofs.has_valid_link_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.has_valid_link_with_rel

/-- info: 'KernelProofs.has_valid_link_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.has_valid_link_rel

/-- info: 'KernelProofs.slot_types_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.slot_types_rel

/-- info: 'KernelProofs.type_candidates_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.type_candidates_rel

/-- info: 'KernelProofs.link_types_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_types_with_rel

/-- info: 'KernelProofs.link_types_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_types_rel

/-- info: 'KernelProofs.link_type_check_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_type_check_rel

/-- info: 'KernelProofs.live_envs_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.live_envs_of_rel

/-- info: 'KernelProofs.envs_live_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.envs_live_rel

/-- info: 'KernelProofs.template_info_live_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.template_info_live_rel

/-- info: 'KernelProofs.template_block_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.template_block_with_rel

/-- info: 'KernelProofs.template_decision_block_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.template_decision_block_with_rel

/-- info: 'KernelProofs.template_block_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.template_block_rel

/-- info: 'KernelProofs.template_decision_block_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.template_decision_block_rel

/-- info: 'KernelProofs.forbids_prog_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.forbids_prog_rel

/-- info: 'KernelProofs.compile_template_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_template_rel

/-- info: 'KernelProofs.compile_template_with_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_template_with_rel

/-- info: 'KernelProofs.link_row_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_row_rel

/-- info: 'KernelProofs.link_rows_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_rows_rel

/-- info: 'KernelProofs.compile_templates_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_templates_rel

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

/-- info: 'KernelProofs.compile_set_t_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.compile_set_t_rel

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

/-- info: 'KernelProofs.link_types_section_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KernelProofs.link_types_section_rel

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
