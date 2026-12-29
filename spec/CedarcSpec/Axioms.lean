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
  CedarcSpec.Axioms — the axioms of the top-level theorems of `CedarcSpec/Thm.lean`
  and `CedarxSpec/Thm/VM.lean`, and of `IR.assemble_correct`, checked when the
  library is built: `#guard_msgs` fails the build if one of them depends on an
  axiom other than `propext`, `Classical.choice` and `Quot.sound` (`sorryAx` from
  a `sorry`, `Lean.ofReduceBool` from `native_decide`, or a new `axiom`).
-/
import CedarcSpec.Thm
import CedarxSpec.Thm
import CedarcSpec.OptPassesFacts
import CedarcSpec.OptPassesTree
import CedarcSpec.OptPassesBytecode

/-- info: 'Cedarc.Thm.authorization_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.authorization_correct

/-- info: 'Cedarc.Thm.decision_only_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.decision_only_correct

/-- info: 'Cedarc.Thm.decision_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.decision_correct

/-- info: 'Cedarc.Thm.authorization_wrongKind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.authorization_wrongKind

/-- info: 'Cedarc.Thm.decision_wrongKind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.decision_wrongKind

/-- info: 'Cedarc.Thm.validated_compiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.validated_compiles

/-- info: 'Cedarc.Thm.validated_compiles_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.validated_compiles_decision

/-- info: 'Cedarc.Thm.accepted_compiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.accepted_compiles

/-- info: 'Cedarc.Thm.accepted_compiles_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.accepted_compiles_decision

/-- info: 'Cedarc.Thm.compiles_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compiles_accepted

/-- info: 'Cedarc.Thm.compileDecision_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compileDecision_accepted

/-- info: 'Cedarc.Thm.validatePolicy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.validatePolicy_iff

/-- info: 'Cedarc.Thm.failEnvs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.failEnvs_spec

/-- info: 'Cedarc.Thm.typecheck_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.typecheck_link

/-- info: 'Cedarc.Thm.linkValid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.linkValid_iff

/-- info: 'Cedarc.Thm.linkValid_iff_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.linkValid_iff_validate

/-- info: 'Cedarc.Thm.compiler_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compiler_correct

/-- info: 'Cedarc.Thm.vm_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.vm_correct

/-- info: 'Cedarc.IR.assemble_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.IR.assemble_correct

/-- info: 'Cedarx.Thm.executable_eq_semantics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Thm.executable_eq_semantics

/-- info: 'Cedarx.Thm.vm_simulates_prog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Thm.vm_simulates_prog

/-- info: 'Cedarx.Thm.vm_simulates_isa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Thm.vm_simulates_isa

/-- info: 'Cedarc.Thm.checked_authorization_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.checked_authorization_correct

/-- info: 'Cedarc.Thm.checked_decision_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.checked_decision_correct

/-- info: 'Cedarc.Schema.Thm.checkRequest_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.checkRequest_iff

/-- info: 'Cedarc.Schema.Thm.checkEntities_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.checkEntities_iff

/-- info: 'Cedarc.Thm.decodeSchema_encodeSchema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.decodeSchema_encodeSchema

/-- info: 'Cedarc.Proof.decodeLinkTypes_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.decodeLinkTypes_encode

/-- info: 'Cedarc.Thm.uidValidIn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.uidValidIn_iff

/-- info: 'Cedarc.Thm.cesc_uidValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.cesc_uidValid

/-- info: 'Cedarc.Thm.checked_store_authorization_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.checked_store_authorization_correct

/-- info: 'Cedarc.Thm.checked_store_decision_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.checked_store_decision_correct

/-- info: 'Cedarc.Schema.Thm.insertActions_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.insertActions_wf

/-- info: 'Cedarc.Schema.Thm.insertActions_find?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.insertActions_find?

/-- info: 'Cedarc.Schema.Thm.insertActions_of_contains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.insertActions_of_contains

/-- info: 'Cedarc.Schema.Thm.insertActions_eq_cedar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.insertActions_eq_cedar

/-- info: 'Cedarc.Schema.Thm.checkEntities_insertActions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.checkEntities_insertActions

/-- info: 'Cedarc.Schema.Thm.checkEntity_of_insertActions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.checkEntity_of_insertActions

/-- info: 'Cedarc.Schema.Thm.insertActions_esCanonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.insertActions_esCanonical

/-- info: 'Cedarx.Packed.ofEntities_acts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Packed.ofEntities_acts

/-- info: 'Cedarx.Packed.storeCorr_withActs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.Packed.storeCorr_withActs

/-- info: 'Cedarc.Proof.isAuthorizedP_correct_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.isAuthorizedP_correct_corr

/-- info: 'Cedarc.Proof.decideP_correct_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.decideP_correct_corr

/-- info: 'Cedarc.Schema.Thm.insertActions_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.insertActions_mem

/-- info: 'Cedarc.Thm.checkStore_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.checkStore_ok

/-- info: 'Cedarc.Thm.checkStore_storeCorr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.checkStore_storeCorr

/-- info: 'Cedarc.Schema.Thm.insertActions_find?_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.insertActions_find?_action

/-- info: 'Cedarc.Schema.Thm.insertActions_insensitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.insertActions_insensitive

/-- info: 'Cedarc.Schema.Thm.EntInv.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.EntInv.push

/-- info: 'Cedarc.Schema.Thm.intern_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.intern_inv

/-- info: 'Cedarc.Schema.Thm.compileFields_inv_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.compileFields_inv_of

/-- info: 'Cedarc.Schema.Thm.compileType_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.compileType_inv

/-- info: 'Cedarc.Schema.Thm.entityNodes_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.entityNodes_inv

/-- info: 'Cedarc.Schema.Thm.compileEntry_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.compileEntry_inv

/-- info: 'Cedarc.Schema.Thm.compileAction_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.compileAction_inv

/-- info: 'Cedarc.Schema.Thm.compileEntries_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.compileEntries_inv

/-- info: 'Cedarc.Schema.Thm.compileActions_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.compileActions_inv

/-- info: 'Cedarc.Schema.Thm.compileSchema_entInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.compileSchema_entInv

/-- info: 'Cedarc.Schema.Thm.sortedBy_pairwise'' does not depend on any axioms -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.sortedBy_pairwise'

/-- info: 'Cedarc.Schema.Thm.set_toList_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.set_toList_pairwise

/-- info: 'Cedarc.Schema.Thm.eidsOf_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.eidsOf_sorted

/-- info: 'Cedarc.Schema.Thm.compileSchema_eids_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.compileSchema_eids_sorted

/-- info: 'Cedarc.Schema.Thm.compileSchema_nonVacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.compileSchema_nonVacuous

/-- info: 'Cedarc.Proof.typePolicies_nonVacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.typePolicies_nonVacuous

/-- info: 'Cedarc.Schema.Thm.checked_response_insensitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.checked_response_insensitive

/-- info: 'Cedarc.Schema.Thm.closeActions_find?_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.closeActions_find?_off

/-- info: 'Cedarc.Schema.Thm.closeActions_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.closeActions_wf

/-- info: 'Cedarc.Schema.Thm.addActions_insensitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.addActions_insensitive

/-- info: 'Cedarc.Schema.Thm.checked_store_insensitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.checked_store_insensitive

/-- info: 'Cedarc.Schema.Thm.checked_store_decision_insensitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.checked_store_decision_insensitive

/-- info: 'Cedarc.Schema.Thm.insertActions_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.insertActions_eq

/-- info: 'Cedarc.Schema.Thm.insStep_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.insStep_wf

/-- info: 'Cedarc.Schema.Thm.insStep_find?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.insStep_find?

/-- info: 'Cedarc.Schema.Thm.foldl_insStep_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.foldl_insStep_wf

/-- info: 'Cedarc.Schema.Thm.foldl_insStep_find?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.foldl_insStep_find?

/-- info: 'Cedarc.Schema.Thm.forall₂_find?_actionData' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.forall₂_find?_actionData

/-- info: 'Cedarc.Schema.Thm.forall₂_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.forall₂_mem

/-- info: 'Cedarc.Schema.Thm.env_action_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.env_action_facts

/-- info: 'Cedarc.Schema.Thm.find?_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.find?_mem

/-- info: 'Cedarc.Schema.Thm.canonical_empty_record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.canonical_empty_record

/-- info: 'Cedarc.Schema.Thm.insertCanonical_superset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.insertCanonical_superset

/-- info: 'Cedarc.Schema.Thm.insStep_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Schema.Thm.insStep_mem

/-- info: 'Cedarc.Proof.envRel_prog_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.envRel_prog_corr

/-- info: 'Cedarc.Proof.runProg_of_code_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.runProg_of_code_corr

/-- info: 'Cedarc.Proof.decideProg_correct_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.decideProg_correct_corr

/-- info: 'Cedarc.Proof.entities_inputOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.entities_inputOK

/-- info: 'Cedarc.Proof.envRel_of_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.envRel_of_corr

/-- info: 'Cedarc.Proof.storeCorr_of_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.storeCorr_of_instance

/-- info: 'Cedarc.Thm.full_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.full_size

/-- info: 'Cedarc.Thm.decision_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.decision_size

/-- info: 'Cedarc.Thm.environments_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.environments_le

/-- info: 'Cedarc.Thm.authorization_correct_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.authorization_correct_t

/-- info: 'Cedarc.Thm.decision_correct_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.decision_correct_t

/-- info: 'Cedarc.Thm.checked_authorization_correct_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.checked_authorization_correct_t

/-- info: 'Cedarc.Thm.checked_decision_correct_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.checked_decision_correct_t

/-- info: 'Cedarc.Thm.hasValidLink_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.hasValidLink_iff

/-- info: 'Cedarc.Thm.hasValidLink_iff_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.hasValidLink_iff_validate

/-- info: 'Cedarc.Thm.linkTypes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.linkTypes_iff

/-- info: 'Cedarc.Thm.linkTypes_iff_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.linkTypes_iff_validate

/-- info: 'Cedarc.Thm.compileSetT_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compileSetT_static

/-- info: 'Cedarc.Thm.compilePolicySetEncodedT_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compilePolicySetEncodedT_static

/-- info: 'Cedarc.Thm.compilePolicySetEncodedH_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compilePolicySetEncodedH_static

/-- info: 'Cedarc.Thm.compilePolicySetEncodedH_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compilePolicySetEncodedH_T

/-- info: 'Cedarc.Thm.compilePolicySetEncodedH_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compilePolicySetEncodedH_sections

/-- info: 'Cedarc.Thm.compilePolicySetEncodedH_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compilePolicySetEncodedH_limits

/-- info: 'Cedarc.Proof.environmentCount_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.environmentCount_eq

/-- info: 'Cedarc.Thm.compileRelink_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compileRelink_eq

/-- info: 'Cedarc.Thm.relinked_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.relinked_ok_iff

/-- info: 'Cedarc.Thm.compileRelink_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compileRelink_unknown

/-- info: 'Cedarc.Thm.compileRelink_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compileRelink_collision

/-- info: 'Cedarc.Thm.compileRelink_noLinkTypes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compileRelink_noLinkTypes

/-- info: 'Cedarc.Thm.compileRelink_schemaId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compileRelink_schemaId

/-- info: 'Cedarc.Thm.compileRelink_compiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compileRelink_compiles

/-- info: 'Cedarc.Thm.compileSetT_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compileSetT_main

/-- info: 'Cedarc.Thm.compilesT_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compilesT_accepted

/-- info: 'Cedarc.Thm.acceptedT_compiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.acceptedT_compiles

/-- info: 'Cedarc.Proof.compileSetT_slotCandidatesFit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.compileSetT_slotCandidatesFit

/-- info: 'Cedarc.Thm.link_stat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.link_stat

/-- info: 'Cedarc.Thm.live_not_failEnvs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.live_not_failEnvs

/-- info: 'Cedarc.Thm.satisfiedPolicies_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.satisfiedPolicies_append

/-- info: 'Cedarc.Thm.errorPolicies_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.errorPolicies_append

/-- info: 'Cedarc.Thm.satisfiedPolicies_flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.satisfiedPolicies_flatten

/-- info: 'Cedarc.Thm.errorPolicies_flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.errorPolicies_flatten

/-- info: 'Cedarc.Thm.isAuthorized_flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.isAuthorized_flatten

/-- info: 'Cedarc.Thm.isAuthorized_flatten_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.isAuthorized_flatten_decision

/-- info: 'Cedarc.Thm.decompileSchema_compileSchema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.decompileSchema_compileSchema

/-- info: 'Cedarc.Thm.typePoliciesC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.typePoliciesC_eq

/-- info: 'Cedarc.Thm.compilePolicySetEncodedHC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.compilePolicySetEncodedHC_eq

/-- info: 'Cedarc.Thm.idIsTablesHash_tablesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Thm.idIsTablesHash_tablesOf

/-- info: 'Cedarc.OptPasses.decides_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.decides_transfer

/-- info: 'Cedarc.OptPasses.branchOK_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.branchOK_transfer

/-- info: 'Cedarc.OptPasses.branchOK_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.branchOK_step

/-- info: 'Cedarc.OptPasses.obs_decision_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.obs_decision_iff

/-- info: 'Cedarc.OptPasses.bOps_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.bOps_exists_iff

/-- info: 'Cedarc.OptPasses.itemsSim_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.itemsSim_exists

/-- info: 'Cedarc.OptPasses.faithful_iff_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.faithful_iff_transfer

/-- info: 'Cedarc.OptPasses.over_of_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.over_of_inv

/-- info: 'Cedarc.OptPasses.sane_of_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.sane_of_inv

/-- info: 'Cedarc.OptPasses.faithful_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.faithful_transfer

/-- info: 'Cedarc.OptPasses.target_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.target_transfer

/-- info: 'Cedarc.OptPasses.item_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.item_target

/-- info: 'Cedarc.OptPasses.item_facts_of_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.item_facts_of_inv

/-- info: 'Cedarc.OptPasses.dedupPolicy_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.dedupPolicy_eval

/-- info: 'Cedarc.OptPasses.dedupConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.dedupConj

/-- info: 'Cedarc.OptPasses.Dominates.refl' does not depend on any axioms -/
#guard_msgs in #print axioms Cedarc.OptPasses.Dominates.refl

/-- info: 'Cedarc.OptPasses.Dominates.trans' does not depend on any axioms -/
#guard_msgs in #print axioms Cedarc.OptPasses.Dominates.trans

/-- info: 'Cedarc.OptPasses.Dominates.sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.Dominates.sat

/-- info: 'Cedarc.OptPasses.dropDom_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.dropDom_cover

/-- info: 'Cedarc.OptPasses.dropDominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.dropDominated

/-- info: 'Cedarc.OptPasses.dedupPolicy_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.dedupPolicy_sim

/-- info: 'Cedarc.OptPasses.nodes_dedupPolicy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.nodes_dedupPolicy

/-- info: 'Cedarc.OptPasses.nodes_dedupConds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.nodes_dedupConds

/-- info: 'Cedarc.OptPasses.nodes_dedupCond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.nodes_dedupCond

/-- info: 'Cedarc.OptPasses.nodes_dedupBody' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.nodes_dedupBody

/-- info: 'Cedarc.OptPasses.nodes_foldL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.nodes_foldL

/-- info: 'Cedarc.OptPasses.nodes_foldAnd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.nodes_foldAnd

/-- info: 'Cedarc.OptPasses.exprNodes_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.exprNodes_pos

/-- info: 'Cedarc.OptPasses.sublist_sum_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.sublist_sum_nodes

/-- info: 'Cedarc.OptPasses.dedupList_sublist' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.OptPasses.dedupList_sublist

/-- info: 'Cedarc.OptPasses.dominates_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.dominates_iff

/-- info: 'Cedarc.OptPasses.dropDom_sublist' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.OptPasses.dropDom_sublist

/-- info: 'Cedarc.OptPasses.fullPolicySteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.fullPolicySteps

/-- info: 'Cedarc.OptPasses.decisionPolicySteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.decisionPolicySteps

/-- info: 'Cedarc.OptPasses.decisionItemSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.decisionItemSteps

/-- info: 'Cedarc.OptPasses.fullPolicySteps_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.fullPolicySteps_run

/-- info: 'Cedarc.OptPasses.decisionPolicySteps_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.decisionPolicySteps_run

/-- info: 'Cedarc.OptPasses.decisionItemSteps_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.decisionItemSteps_run

/-- info: 'Cedarc.OptPasses.fullPolicySteps_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.fullPolicySteps_sim

/-- info: 'Cedarc.OptPasses.decisionPolicySteps_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.decisionPolicySteps_sim

/-- info: 'Cedarc.OptPasses.decisionItemSteps_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.decisionItemSteps_sim

/-- info: 'Cedarc.OptPasses.policiesAll_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.policiesAll_inv

/-- info: 'Cedarc.OptPasses.normStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.normStep

/-- info: 'Cedarc.OptPasses.mapItems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.mapItems

/-- info: 'Cedarc.Proof.decisionProg_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.decisionProg_inv

/-- info: 'Cedarc.Proof.fullProg_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.fullProg_inv

/-- info: 'Cedarc.Proof.fullProg_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.fullProg_det

/-- info: 'Cedarc.Proof.decisionProg_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.decisionProg_det

/-- info: 'Cedarc.Proof.compilePolicySet_full_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.compilePolicySet_full_inv

/-- info: 'Cedarc.Proof.simLength' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.Proof.simLength

/-- info: 'Cedarc.Proof.policies_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.policies_sim

/-- info: 'Cedarc.Proof.stats_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.stats_sim

/-- info: 'Cedarc.Proof.isAuthorized_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.isAuthorized_sim

/-- info: 'Cedarc.Proof.policyNodes_le_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.policyNodes_le_sim

/-- info: 'Cedarc.OptPasses.forall₂_exists_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.OptPasses.forall₂_exists_left

/-- info: 'Cedarc.OptPasses.forall₂_exists_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.OptPasses.forall₂_exists_right

/-- info: 'Cedarc.OptPasses.cedarSat_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.cedarSat_sim

/-- info: 'Cedarc.OptPasses.decision_eq_of_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.decision_eq_of_sat

/-- info: 'Cedarc.OptPasses.branchOK_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.branchOK_congr

/-- info: 'Cedarc.OptPasses.lowerItems_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.lowerItems_ok

/-- info: 'Cedarc.OptPasses.decisionCodeSteps_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.decisionCodeSteps_run

/-- info: 'Cedarc.OptPasses.fullCodeSteps_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.fullCodeSteps_run

/-- info: 'Cedarc.OptPasses.codeOfItems_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.codeOfItems_ok

/-- info: 'Cedarc.OptPasses.decisionCode_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.decisionCode_ok

/-- info: 'Cedarc.OptPasses.indexTree_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.indexTree_inv

/-- info: 'Cedarc.OptPasses.branchTree_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.branchTree_shape

/-- info: 'Cedarc.OptPasses.mapTree_holds' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.OptPasses.mapTree_holds

/-- info: 'Cedarc.OptPasses.mapClasses_holds' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.OptPasses.mapClasses_holds

/-- info: 'Cedarc.OptPasses.mapCases_holds' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.OptPasses.mapCases_holds

/-- info: 'Cedarc.OptPasses.mapGroups_holds' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.OptPasses.mapGroups_holds

/-- info: 'Cedarc.OptPasses.mapTree_phased' does not depend on any axioms -/
#guard_msgs in #print axioms Cedarc.OptPasses.mapTree_phased

/-- info: 'Cedarc.OptPasses.mapGroups_phased' does not depend on any axioms -/
#guard_msgs in #print axioms Cedarc.OptPasses.mapGroups_phased

/-- info: 'Cedarc.OptPasses.dropEmptyLeaf_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.dropEmptyLeaf_holds

/-- info: 'Cedarc.OptPasses.dropEmptyLeaf_phased' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.OptPasses.dropEmptyLeaf_phased

/-- info: 'Cedarc.OptPasses.dropEmptyLeaves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.dropEmptyLeaves

/-- info: 'Cedarc.Pass.dropEmptyLeaf' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.Pass.dropEmptyLeaf

/-- info: 'Cedarc.Pass.dropEmpty' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.Pass.dropEmpty

/-- info: 'Cedarc.Pass.phaseTree' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.Pass.phaseTree

/-- info: 'Cedarc.Pass.dropEmptyGroups_leaf' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.Pass.dropEmptyGroups_leaf

/-- info: 'Cedarc.Pass.dropEmpty_indexTree' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.Pass.dropEmpty_indexTree

/-- info: 'Cedarc.Pass.phaseTree_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.Pass.phaseTree_eq

/-- info: 'Cedarc.OptPasses.mapTree_dropEmptyLeaf' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.OptPasses.mapTree_dropEmptyLeaf

/-- info: 'Cedarc.OptPasses.phaseSteps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.phaseSteps

/-- info: 'Cedarc.OptPasses.phaseSteps_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.phaseSteps_run

/-- info: 'Cedarc.OptPasses.phaseTree_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.phaseTree_inv

/-- info: 'Cedarc.OptPasses.pexec_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.pexec_mono

/-- info: 'Cedarc.OptPasses.pstepI_prog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.pstepI_prog

/-- info: 'Cedarc.OptPasses.pexec_replace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.pexec_replace

/-- info: 'Cedarc.IR.exec1_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.IR.exec1_agree

/-- info: 'Cedarc.OptPasses.relStep_raise' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.OptPasses.relStep_raise

/-- info: 'Cedarc.OptPasses.relStep_lift' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.OptPasses.relStep_lift

/-- info: 'Cedarc.OptPasses.actTarget_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.OptPasses.actTarget_map

/-- info: 'Cedarc.OptPasses.exec1_prog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.exec1_prog

/-- info: 'Cedarc.OptPasses.pstepI_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.pstepI_plain

/-- info: 'Cedarc.OptPasses.pstepI_reloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.pstepI_reloc

/-- info: 'Cedarc.OptPasses.pexec_reloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.pexec_reloc

/-- info: 'Cedarc.OptPasses.keptList_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.keptList_get

/-- info: 'Cedarc.IR.keptList_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.IR.keptList_length

/-- info: 'Cedarc.OptPasses.prefixCounts_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.prefixCounts_eq

/-- info: 'Cedarc.OptPasses.newPos_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.newPos_eq

/-- info: 'Cedarc.OptPasses.dropNopJumps_reloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.dropNopJumps_reloc

/-- info: 'Cedarc.OptPasses.refines_dropNopJumps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.refines_dropNopJumps

/-- info: 'Cedarc.OptPasses.dropNopJumpsStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.dropNopJumpsStep

/-- info: 'Cedarc.IR.prun_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.IR.prun_fwd

/-- info: 'Cedarc.IR.compileAtL_seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.IR.compileAtL_seg

/-- info: 'Cedarc.IR.asmX_seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.IR.asmX_seg

/-- info: 'Cedarc.IR.step_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.IR.step_fwd

/-- info: 'Cedarc.IR.assemble_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.IR.assemble_forward

/-- info: 'Cedarc.IR.progCode_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.IR.progCode_size

/-- info: 'Cedarc.OptPasses.reloc_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.reloc_refines

/-- info: 'Cedarc.OptPasses.reloc_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.reloc_fwd

/-- info: 'Cedarc.OptPasses.deleteAt_reloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.deleteAt_reloc

/-- info: 'Cedarc.OptPasses.nopAt_noOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.nopAt_noOp

/-- info: 'Cedarc.OptPasses.dropNopJumps_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.dropNopJumps_fwd

/-- info: 'Cedarc.OptPasses.progSteps_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.progSteps_run

/-- info: 'Cedarc.OptPasses.progCode_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.progCode_ok

/-- info: 'Cedarc.OptPasses.assembleProg_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.OptPasses.assembleProg_correct

/-- info: 'Cedarc.DecisionPath.codeOfItems_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.DecisionPath.codeOfItems_bound

/-- info: 'Cedarc.DecisionPath.codeOf_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.DecisionPath.codeOf_bound

/-- info: 'Cedarx.evaluate_error_isAst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarx.evaluate_error_isAst

/-- info: 'Cedarc.Proof.Merged.typeOfLit_env_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.typeOfLit_env_congr

/-- info: 'Cedarc.Proof.Merged.typeOfVar_proj_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.typeOfVar_proj_congr

/-- info: 'Cedarc.Proof.Merged.typeOfBinaryApp_env_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.typeOfBinaryApp_env_congr

/-- info: 'Cedarc.Proof.Merged.typeOfHasAttr_env_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.typeOfHasAttr_env_congr

/-- info: 'Cedarc.Proof.Merged.typeOfGetAttr_env_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.typeOfGetAttr_env_congr

/-- info: 'Cedarc.Proof.Merged.typeOfExtHasAttr_env_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.typeOfExtHasAttr_env_congr

/-- info: 'Cedarc.Proof.Merged.subst_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.subst_congr

/-- info: 'Cedarc.Proof.Merged.subst_congr_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.subst_congr_list

/-- info: 'Cedarc.Proof.Merged.subst_congr_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.subst_congr_rec

/-- info: 'Cedarc.Proof.Merged.atype_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.atype_congr

/-- info: 'Cedarc.Proof.Merged.atypeList_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.atypeList_congr

/-- info: 'Cedarc.Proof.Merged.atypeRec_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.atypeRec_congr

/-- info: 'Cedarc.Proof.Merged.groupFirstFit_len' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.groupFirstFit_len

/-- info: 'Cedarc.Proof.Merged.groupFirstFit_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.groupFirstFit_agree

/-- info: 'Cedarc.Proof.Merged.canonTab_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.canonTab_iff

/-- info: 'Cedarc.Proof.Merged.atypeC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.atypeC_eq

/-- info: 'Cedarc.Proof.Merged.atypeCList_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.atypeCList_eq

/-- info: 'Cedarc.Proof.Merged.atypeCRec_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.atypeCRec_eq

/-- info: 'Cedarc.Proof.Merged.typeAllC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.Merged.typeAllC_eq

/-- info: 'Cedarc.Proof.sameEA_environments' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.sameEA_environments

/-- info: 'Cedarc.Proof.typeAllInC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.typeAllInC_eq

/-- info: 'Cedarc.Proof.mergedInC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.mergedInC_eq

/-- info: 'Cedarc.Proof.typePolicies_eq_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.Proof.typePolicies_eq_ref

/-- info: 'Cedarc.DecisionPath.typeOf_constOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.DecisionPath.typeOf_constOK

/-- info: 'Cedarc.DecisionPath.safeTC_noErr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.DecisionPath.safeTC_noErr

/-- info: 'Cedarc.DecisionPath.safeTC_noErr_of_typeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarc.DecisionPath.safeTC_noErr_of_typeOf
