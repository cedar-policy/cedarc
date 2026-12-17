#!/usr/bin/env bash
# Copyright Cedar Contributors
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#      https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

# Translate the kernel crate (../kernel) to Lean with Charon and Aeneas, into
# Kernel/{Types,Funs}.lean. Kernel/{Types,Funs}External.lean (the models of the
# standard-library types and functions Aeneas has no model for) are hand-written;
# the script checks that they define every type and function Aeneas lists as
# external.
# Copied from cedarx/verif/scripts/extract.sh.
#
# The translation calls the extension parsers of cedar-common-kernel. Aeneas re-emits the
# types of that crate it uses and lists its functions as external; the script drops the
# types from Types.lean (they come from `CommonKernel.Types` of ../../cedar-common/verif) and
# checks that every external function is defined, either by ../../cedar-common/verif
# (`CommonKernel.Funs`) or by Kernel/FunsExternal.lean.
#
# Needs `charon` and `aeneas` on PATH, or AENEAS_DIR pointing at a build of
# https://github.com/AeneasVerif/aeneas at the revision pinned in lakefile.lean
# (charon in $AENEAS_DIR/charon/bin, aeneas in $AENEAS_DIR/bin).
set -euo pipefail
# Aeneas peaks near 12 GB on the cedarx kernel with OCaml's default GC; o=40 (a
# smaller space overhead) keeps the heap from growing until the OOM killer stops it.
export OCAMLRUNPARAM="${OCAMLRUNPARAM:-o=40}"

here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
common="$here/../../cedar-common/verif"
if [ -n "${AENEAS_DIR:-}" ]; then export PATH="$AENEAS_DIR/charon/bin:$AENEAS_DIR/bin:$PATH"; fi
command -v charon >/dev/null || { echo "charon not found (set AENEAS_DIR)" >&2; exit 1; }
command -v aeneas >/dev/null || { echo "aeneas not found (set AENEAS_DIR)" >&2; exit 1; }

# The entry points of the translation; each unit of the port adds its own.
starts=(
  cedarc_kernel::walk::atype_all
  cedarc_kernel::walk_c::atype_all_c
  cedarc_kernel::classes::vars_of
  cedarc_kernel::classes::vtree_of
  cedarc_kernel::classes::canon_of_envs
  cedarc_kernel::classes::group_first_fit
  cedarc_kernel::walk::elems_e
  cedarc_kernel::walk::fields_e
  cedarc_kernel::walk::head_e
  cedarc_kernel::walk::head_re
  cedarc_kernel::policy::policy_to_expr
  cedarc_kernel::subst::subst
  cedarc_kernel::comb::type_of_unary_app
  cedarc_kernel::comb::type_of_eq
  cedarc_kernel::comb::type_of_in_e
  cedarc_kernel::comb::type_of_in_s
  cedarc_kernel::comb::safe_op1
  cedarc_kernel::comb::safe_op2
  cedarc_kernel::lub::subty
  cedarc_kernel::comb::type_of_has_tag
  cedarc_kernel::comb::type_of_get_tag
  cedarc_kernel::comb::if_lub_then_bool
  cedarc_kernel::comb::type_of_binary_app
  cedarc_kernel::comb_attr::type_of_or
  cedarc_kernel::comb_attr::has_attr_in_record
  cedarc_kernel::comb_attr::type_of_has_attr
  cedarc_kernel::comb_attr::type_of_ext_has_attr
  cedarc_kernel::comb_attr::type_of_ext_has_attr_node
  cedarc_kernel::comb_attr::type_of_set
  cedarc_kernel::comb_attr::type_of_record
  cedarc_kernel::comb_call::lit_str
  cedarc_kernel::comb_call::safe_call
  cedarc_kernel::comb_call::type_of_constructor
  cedarc_kernel::comb_call::type_of_is_in_range
  cedarc_kernel::comb_call::type_of_call
  cedarc_kernel::canon::insert_canonical
  cedarc_kernel::canon::canonicalize
  cedarc_kernel::validate::request_types
  cedarc_kernel::validate::environments
  cedarc_kernel::validate::check_entities
  cedarc_kernel::wellformed::schema_wf
  cedarc_kernel::wellformed::type_env_wf
  cedarc_kernel::wellformed::request_type_wf
  cedarc_kernel::typing::type_policies
  cedarc_kernel::typing::type_in
  cedarc_kernel::typing::type_all_in_c
  cedarc_kernel::typing::merged_in_c
  cedarc_kernel::typing::merged_in_all_c
  cedarc_kernel::typing::is_tt
  cedarc_kernel::typing::is_ff
  cedarc_kernel::typing::is_bool
  cedarc_kernel::types::Policy
  cedarc_kernel::types::Schema
  cedarc_kernel::err::Err
  cedarc_kernel::clone::clone_instrs
  cedarc_kernel::clone::clone_lits
  cedarc_kernel::eq::lit_eq
  cedarc_kernel::bytecode::Compiled
  cedarc_kernel::bytecode::CompiledProg
  cedarc_kernel::bytecode::PCompiledPolicySet
  cedarc_kernel::bytecode::Metadata
  cedarc_kernel::ir::Code
  cedarc_kernel::compiler::intern_lit
  cedarc_kernel::compiler::ext_op_of
  cedarc_kernel::compiler::unary_instr
  cedarc_kernel::compiler::binary_instr
  cedarc_kernel::compiler::fold_parsed
  cedarc_kernel::compiler::fold_parsed_dt
  cedarc_kernel::compiler::fold_parsed_dur
  cedarc_kernel::compiler::fold_parsed_ip
  cedarc_kernel::compiler::hint_of_type
  cedarc_kernel::compiler::attr_hint
  cedarc_kernel::compiler::dead_everywhere
  cedarc_kernel::compiler::ann_is
  cedarc_kernel::compiler::fold_b
  cedarc_kernel::compiler::untyped
  cedarc_kernel::compiler::occ_e
  cedarc_kernel::compiler::left_path_len
  cedarc_kernel::compiler::left_at
  cedarc_kernel::compiler::worth
  cedarc_kernel::compiler::is_true
  cedarc_kernel::compiler::is_false
  cedarc_kernel::compiler::shift
  cedarc_kernel::compiler::lookup_s
  cedarc_kernel::compiler::lookup_m
  cedarc_kernel::compiler::cands
  cedarc_kernel::compiler::cands_e
  cedarc_kernel::compiler::fill
  cedarc_kernel::compiler::splits
  cedarc_kernel::compiler::Ctx
  cedarc_kernel::compiler::Slot
  cedarc_kernel::compiler::compile_at
  cedarc_kernel::compiler::cond_at
  cedarc_kernel::compiler::bind_then
  cedarc_kernel::compiler::compile_node
  cedarc_kernel::compiler::compile_one
  cedarc_kernel::compiler::compile_list
  cedarc_kernel::compiler::compile_rec
  cedarc_kernel::compiler::compile_expr
  cedarc_kernel::compiler::intern_lit_a
  cedarc_kernel::compiler::St
  cedarc_kernel::err::CompileErr
  cedarc_kernel::sort::merge
  cedarc_kernel::sort::merge_sort
  cedarc_kernel::arena::push_u32
  cedarc_kernel::arena::push_bytes
  cedarc_kernel::arena::enc_name
  cedarc_kernel::assemble::intern_uids
  cedarc_kernel::assemble::uid_key
  cedarc_kernel::assemble::le64
  cedarc_kernel::assemble::words64
  cedarc_kernel::assemble::key_view
  cedarc_kernel::assemble::nats_le
  cedarc_kernel::assemble::entry_uid
  cedarc_kernel::assemble::first_entries
  cedarc_kernel::assemble::entry_key
  cedarc_kernel::assemble::canon_tbl
  cedarc_kernel::assemble::head_len
  cedarc_kernel::assemble::head_var_is
  cedarc_kernel::assemble::with_head
  cedarc_kernel::assemble::asm_x
  cedarc_kernel::assemble::asm
  cedarc_kernel::assemble::assemble
  cedarc_kernel::arena::push_u64
  cedarc_kernel::arena::push_str
  cedarc_kernel::arena::push_uid
  cedarc_kernel::arena::push_ip
  cedarc_kernel::arena::push_ip_net
  cedarc_kernel::load::seed_lit
  cedarc_kernel::load::seed_lits_list
  cedarc_kernel::load::seed_lits
  cedarc_kernel::load::keep_first
  cedarc_kernel::load::lit_ref
  cedarc_kernel::load::act_tbl
  cedarc_kernel::load::num_kind_tag
  cedarc_kernel::load::attr_hint_word
  cedarc_kernel::load::to_p_instr
  cedarc_kernel::load::to_packed_prog
  cedarc_kernel::prog::resolve_hint
  cedarc_kernel::prog::resolve_hints
  cedarc_kernel::prog::nop_at
  cedarc_kernel::prog::prefix_counts
  cedarc_kernel::prog::new_pos
  cedarc_kernel::prog::remap_tbl
  cedarc_kernel::prog::remap_instr
  cedarc_kernel::prog::drop_nop_jumps
  cedarc_kernel::prog::compile_prog
  cedarc_kernel::arena::push_u8
  cedarc_kernel::wire::u32
  cedarc_kernel::wire::str
  cedarc_kernel::wire::var_code
  cedarc_kernel::wire::err_code
  cedarc_kernel::wire::pattern
  cedarc_kernel::wire::strs_body
  cedarc_kernel::wire::strs_cons
  cedarc_kernel::wire::opt_str
  cedarc_kernel::wire::opt_strs_body
  cedarc_kernel::wire::opt_strs
  cedarc_kernel::wire::entries
  cedarc_kernel::wire::jmpact_ops
  cedarc_kernel::wire::encode_jmpact
  cedarc_kernel::wire::getatr_ops
  cedarc_kernel::wire::bool_code
  cedarc_kernel::wire::encode_instr
  cedarc_kernel::wire::encode_instrs
  cedarc_kernel::wire::encode_program
  cedarc_kernel::wire::effect_code
  cedarc_kernel::wire::encode_prog
  cedarc_kernel::wire::kind_code
  cedarc_kernel::wire::sections_body
  cedarc_kernel::wire::encode_sections
  cedarc_kernel::wire::encode_metadata
  cedarc_kernel::wire::any_critical
  cedarc_kernel::wire::encode_policies
  cedarc_kernel::wire::magic
  cedarc_kernel::wire::encode_policy_set
  cedarc_kernel::restrict::pick
  cedarc_kernel::restrict::restrict
  cedarc_kernel::restrict::clone_mexpr
  cedarc_kernel::clone::clone_policy
  cedarc_kernel::structure::ann_safe
  cedarc_kernel::structure::safe_anns
  cedarc_kernel::normalize::cost_e
  cedarc_kernel::normalize::share_idx
  cedarc_kernel::normalize::rassoc_at
  cedarc_kernel::normalize::rassoc_body
  cedarc_kernel::normalize::rassoc_policy
  cedarc_kernel::normalize::merged_and_slim
  cedarc_kernel::normalize::merged_not_slim
  cedarc_kernel::normalize::and_m
  cedarc_kernel::normalize::not_m
  cedarc_kernel::normalize::rot_n
  cedarc_kernel::normalize::rassoc_count
  cedarc_kernel::normalize::rassoc_policy_m
  cedarc_kernel::normalize::norm_merged_share
  cedarc_kernel::normalize::spine_safe
  cedarc_kernel::normalize::cut_idx
  cedarc_kernel::normalize::policy_cut
  cedarc_kernel::normalize::split_policy
  cedarc_kernel::normalize::split_policy_m
  cedarc_kernel::normalize::norm_merged
  cedarc_kernel::irhelp::clone_code
  cedarc_kernel::irhelp::seqs
  cedarc_kernel::irhelp::dispatch_in
  cedarc_kernel::irhelp::uid_chain
  cedarc_kernel::irhelp::pin_vars
  cedarc_kernel::irhelp::pays_pinned
  cedarc_kernel::irhelp::add_to_class
  cedarc_kernel::irhelp::group_by_key
  cedarc_kernel::irhelp::largest_last
  cedarc_kernel::irhelp::pin_of
  cedarc_kernel::irhelp::pinned_groups
  cedarc_kernel::irhelp::var_type
  cedarc_kernel::irhelp::groups_of
  cedarc_kernel::irhelp::env_actions
  cedarc_kernel::irhelp::envs_of
  cedarc_kernel::irhelp::split_vars
  cedarc_kernel::irhelp::test_cost
  cedarc_kernel::irhelp::type_chain
  cedarc_kernel::simplify::code_same
  cedarc_kernel::simplify::chain_of
  cedarc_kernel::simplify::chain_build
  cedarc_kernel::simplify::pairwise_disj
  cedarc_kernel::simplify::merge_eq
  cedarc_kernel::simplify::merge_chain
  cedarc_kernel::simplify::merge_action
  cedarc_kernel::action_holds::scope_holds
  cedarc_kernel::action_holds::action_holds
  cedarc_kernel::action_holds::may_hold
  cedarc_kernel::action_holds::must_hold
  cedarc_kernel::tree::Item
  cedarc_kernel::tree::clone_item
  cedarc_kernel::tree::clone_items
  cedarc_kernel::tree::index
  cedarc_kernel::tree::Tree
  cedarc_kernel::tree::lower_tree
  cedarc_kernel::tree::leaf_items
  cedarc_kernel::tree::index_tree
  cedarc_kernel::tree::phase_tree
  cedarc_kernel::tree::split_tree
  cedarc_kernel::schedule::schedule
  cedarc_kernel::schedule::cut
  cedarc_kernel::schedule::run_forbids
  cedarc_kernel::schedule::run_permits
  cedarc_kernel::structure::scope_only
  cedarc_kernel::structure::drop_action
  cedarc_kernel::structure::needs_handler
  cedarc_kernel::structure::peel
  cedarc_kernel::structure::handled_res
  cedarc_kernel::structure::block
  cedarc_kernel::structure::full_block
  cedarc_kernel::structure::class_typing
  cedarc_kernel::structure::class_block
  cedarc_kernel::structure::ann_ff
  cedarc_kernel::structure::dropped
  cedarc_kernel::structure::safe_item
  cedarc_kernel::structure::stops
  cedarc_kernel::structure::allow_of
  cedarc_kernel::structure::stop
  cedarc_kernel::structure::handled_stop
  cedarc_kernel::structure::decision_block
  cedarc_kernel::cost::scope_ff
  cedarc_kernel::cost::live_for
  cedarc_kernel::cost::block_min
  cedarc_kernel::cost::pays_full
  cedarc_kernel::full_path::Mode
  cedarc_kernel::full_path::any_action
  cedarc_kernel::full_path::action_classes
  cedarc_kernel::full_path::live_in
  cedarc_kernel::full_path::live_refine
  cedarc_kernel::full_path::class_tree
  cedarc_kernel::full_path::dispatch_tree
  cedarc_kernel::full_path::full_tree
  cedarc_kernel::full_path::arrange
  cedarc_kernel::full_path::false_everywhere
  cedarc_kernel::full_path::code_of
  cedarc_kernel::decision_path::restrict_item
  cedarc_kernel::decision_path::refine_item
  cedarc_kernel::decision_path::node_profile
  cedarc_kernel::decision_path::profile
  cedarc_kernel::decision_path::class_key
  cedarc_kernel::decision_path::mflat
  cedarc_kernel::decision_path::conjuncts_m
  cedarc_kernel::decision_path::kept_conj
  cedarc_kernel::decision_path::saved
  cedarc_kernel::decision_path::saving
  cedarc_kernel::decision_path::exec_order
  cedarc_kernel::decision_path::covers
  cedarc_kernel::decision_path::pays
  cedarc_kernel::decision_path::block_cost
  cedarc_kernel::decision_path::sort_by_cost
  cedarc_kernel::decision_path::branch_tree
  cedarc_kernel::decision_path::branch_fall
  cedarc_kernel::decision_path::split_branch
  cedarc_kernel::decision_path::per_action
  cedarc_kernel::decision_path::class_items
  cedarc_kernel::decision_path::class_list
  cedarc_kernel::decision_path::hoistable
  cedarc_kernel::decision_path::hoistable_last
  cedarc_kernel::decision_path::code_key
  cedarc_kernel::decision_path::raw_branch
  cedarc_kernel::decision_path::shared_positions
  cedarc_kernel::decision_path::split_fall
  cedarc_kernel::decision_path::factored_tree
  cedarc_kernel::decision_path::decision_tree
  cedarc_kernel::decision_path::code_of
  cedarc_kernel::rewrite::mem_expr
  cedarc_kernel::rewrite::dedup_list
  cedarc_kernel::rewrite::fold_l
  cedarc_kernel::rewrite::dedup_body
  cedarc_kernel::rewrite::cond_seen
  cedarc_kernel::rewrite::dedup_cond
  cedarc_kernel::rewrite::dedup_conds
  cedarc_kernel::rewrite::dedup_policy
  cedarc_kernel::rewrite::kind_eq
  cedarc_kernel::rewrite::cond_eq
  cedarc_kernel::rewrite::conds_eq
  cedarc_kernel::rewrite::dedup_conj
  cedarc_kernel::rewrite::scope_eq
  cedarc_kernel::rewrite::action_scope_eq
  cedarc_kernel::rewrite::effect_eq
  cedarc_kernel::rewrite::mem_cond
  cedarc_kernel::rewrite::conds_sub
  cedarc_kernel::rewrite::dominates
  cedarc_kernel::rewrite::dominated_before
  cedarc_kernel::rewrite::drop_dom
  cedarc_kernel::steps::norm_step
  cedarc_kernel::steps::drop_dominated
  cedarc_kernel::steps::full_policy
  cedarc_kernel::steps::decision_policy
  cedarc_kernel::steps::decision_items
  cedarc_kernel::steps::full_policies
  cedarc_kernel::steps::decision_policies
  cedarc_kernel::steps::full_code
  cedarc_kernel::steps::decision_code
  cedarc_kernel::steps::merge_action_step
  cedarc_kernel::steps::decision_code3
  cedarc_kernel::steps::full_code3
  cedarc_kernel::steps::drop_nop_jumps_step
  cedarc_kernel::steps::prog_code
  cedarc_kernel::decision_path::lower_items
  cedarc_kernel::decision_path::code_of_items
  cedarc_kernel::authorizer::decision_prog
  cedarc_kernel::authorizer::compile_decision
  cedarc_kernel::authorizer::full_prog
  cedarc_kernel::authorizer::policy_heads
  cedarc_kernel::authorizer::kind_prog
  cedarc_kernel::authorizer::compile_typed
  cedarc_kernel::authorizer::compile_policy_set
  cedarc_kernel::authorizer::compile_artifact
  cedarc_kernel::tinput::TInput
  cedarc_kernel::tinput::tinput_linked
  cedarc_kernel::tinput::tinput_of_lists
  cedarc_kernel::err::LinkErr
  cedarc_kernel::typing::root_types
  cedarc_kernel::template::trueify_scope
  cedarc_kernel::template::trueified
  cedarc_kernel::template::slot_uid_valid
  cedarc_kernel::template::scope_slot
  cedarc_kernel::template::scope_slot_valid
  cedarc_kernel::template::slots_valid
  cedarc_kernel::template::slot_test
  cedarc_kernel::template::test_ff
  cedarc_kernel::template::slot_ff
  cedarc_kernel::template::fail_envs_of
  cedarc_kernel::template::fail_envs
  cedarc_kernel::template::TemplateInfo
  cedarc_kernel::template::template_info
  cedarc_kernel::template::link_valid_with
  cedarc_kernel::template::link_valid
  cedarc_kernel::template::fresh_eid
  cedarc_kernel::template::slot_candidates
  cedarc_kernel::template::candidate_envs
  cedarc_kernel::template::has_valid_link_with
  cedarc_kernel::template::has_valid_link
  cedarc_kernel::template::slot_ids
  cedarc_kernel::template::slot_types
  cedarc_kernel::template::type_candidates
  cedarc_kernel::template::link_types_with
  cedarc_kernel::template::link_types
  cedarc_kernel::template::link_type_check
  cedarc_kernel::authorizer::slot_test_of
  cedarc_kernel::authorizer::has_slot
  cedarc_kernel::authorizer::live_envs_of
  cedarc_kernel::authorizer::envs_live
  cedarc_kernel::authorizer::template_block
  cedarc_kernel::authorizer::template_decision_block
  cedarc_kernel::authorizer::forbids_prog
  cedarc_kernel::authorizer::compile_template
  cedarc_kernel::authorizer::compile_templates
  cedarc_kernel::authorizer::link_row
  cedarc_kernel::authorizer::compile_set_t
  cedarc_kernel::authorizer::compile_artifact_t
  cedarc_kernel::wire::links_digest_input_rows
  cedarc_kernel::wire::links_digest_input
  cedarc_kernel::wire::bytes_le
  cedarc_kernel::wire::dedup_adj
  cedarc_kernel::wire::encode_link_types
  cedarc_kernel::wire::slot_test_code
  cedarc_kernel::wire::encode_links
  cedarc_kernel::wire::encode_set_body
  cedarc_kernel::authorizer::link_types_entries
  cedarc_kernel::authorizer::link_types_section
  cedarc_kernel::authorizer::compile_artifact_h_1
  cedarc_kernel::authorizer::compile_artifact_h_2
  cedarc_kernel::read::u8
  cedarc_kernel::read::u32
  cedarc_kernel::read::bytes
  cedarc_kernel::read::validate_utf8
  cedarc_kernel::read::str
  cedarc_kernel::read::items
  cedarc_kernel::read::list
  cedarc_kernel::read::at_end
  cedarc_kernel::schema_tables::CompiledSchema
  cedarc_kernel::schema_tables::eid_ok
  cedarc_kernel::schema_check::key_le
  cedarc_kernel::schema_check::action_order
  cedarc_kernel::schema_check::eids_of
  cedarc_kernel::schema_check::node_eq
  cedarc_kernel::schema_check::intern
  cedarc_kernel::schema_check::keys_sorted
  cedarc_kernel::schema_check::compile_schema
  cedarc_kernel::schema_check::compile_schema_artifact
  cedarc_kernel::schema_check::tables_of
  cedarc_kernel::schema_decode::dec_name
  cedarc_kernel::schema_decode::rd_name
  cedarc_kernel::schema_decode::rd_eids
  cedarc_kernel::schema_decode::rd_field
  cedarc_kernel::schema_decode::rd_node
  cedarc_kernel::schema_decode::rd_entry
  cedarc_kernel::schema_decode::rd_uid
  cedarc_kernel::schema_decode::rd_action
  cedarc_kernel::schema_decode::rd_schema
  cedarc_kernel::schema_decode::decode_schema
  cedarc_kernel::schema_decode::uid_valid_in
  cedarc_kernel::schema_decompile::decompile_schema
  cedarc_kernel::err::ReadErr
  cedarc_kernel::relink::rd_effect
  cedarc_kernel::relink::rd_test
  cedarc_kernel::relink::rd_kind
  cedarc_kernel::relink::test_count
  cedarc_kernel::relink::rd_policy
  cedarc_kernel::relink::rd_sections
  cedarc_kernel::relink::rd_template
  cedarc_kernel::relink::rd_row
  cedarc_kernel::relink::rd_links
  cedarc_kernel::relink::row_effect
  cedarc_kernel::relink::rd_split
  cedarc_kernel::relink::split_artifact
  cedarc_kernel::relink::rd_sigs
  cedarc_kernel::relink::rd_types_entry
  cedarc_kernel::relink::decode_link_types
  cedarc_kernel::relink::fresh_check
  cedarc_kernel::relink::relink_check
  cedarc_kernel::relink::added_row
  cedarc_kernel::relink::enc_raw_template
  cedarc_kernel::relink::encode_raw_links
  cedarc_kernel::relink::encode_header
  cedarc_kernel::relink::compile_relink_1
  cedarc_kernel::relink::compile_relink_2
)
[ "${#starts[@]}" -gt 0 ] || { echo "no entry points in scripts/extract.sh" >&2; exit 1; }
args=()
for s in "${starts[@]}"; do args+=(--start-from "$s"); done

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

(cd "$here/../kernel" && charon cargo --preset=aeneas "${args[@]}" \
   --dest-file "$work/kernel.llbc")
aeneas -backend lean "$work/kernel.llbc" -split-files -loops-to-rec -dest "$work/out" 2>&1 \
  | sed 's/\x1b\[[0-9;?]*[a-zA-Z]//g' | tr '\r' '\n' | tee "$work/log" | grep -E "Error|Warn|Generated" || true
if grep -q "Error" "$work/log"; then
  echo "aeneas reported errors; Kernel/ not updated" >&2
  exit 1
fi
# Drop the re-emitted cedar-common-kernel types; import them from ../../cedar-common/verif.
python3 - "$work/out/Types.lean" <<'EOF'
import re, sys
p = sys.argv[1]
s = open(p).read()
head, sep, body = s.partition('namespace cedarc_kernel\n')
chunks = re.split(r'\n(?=/-- )', body)
kept = [c for c in chunks
        if not re.match(r'/-- (Trait declaration: )?\[cedar_common_kernel::', c)]
s = head.replace('public import Aeneas\n', 'public import Aeneas\npublic import CommonKernel.Types\n') \
    + sep + '\n'.join(kept)
open(p, 'w').write(s)
EOF
mkdir -p "$here/Kernel"
# The source paths of crates outside the kernel are absolute; write them from the repository root.
repo="$(cd "$here/../.." && pwd)"
repo_phys="$(cd "$here/../.." && pwd -P)"
sed -i -e "s|Source: '$repo/|Source: '|" -e "s|Source: '$repo_phys/|Source: '|" "$work/out/Types.lean" "$work/out/Funs.lean"
cp "$work/out/Types.lean" "$work/out/Funs.lean" "$here/Kernel/"
# Aeneas leaves a space at the end of some wrapped lines.
sed -i 's/[[:space:]]*$//' "$here/Kernel/Types.lean" "$here/Kernel/Funs.lean"
for kind in Types Funs; do
  if [ -f "$work/out/${kind}External_Template.lean" ]; then
    for name in $(grep '^axiom' "$work/out/${kind}External_Template.lean" | awk '{print $2}'); do
      short="${name#cedar_common_kernel.}"
      grep -q "def $name\b" "$here/Kernel/${kind}External.lean" && continue
      [ "$short" != "$name" ] && grep -qE "def $short\b" "$common/CommonKernel/${kind}.lean" && continue
      echo "Kernel/${kind}External.lean has no definition of $name" >&2; exit 1
    done
  fi
done
echo "Kernel/ updated"
