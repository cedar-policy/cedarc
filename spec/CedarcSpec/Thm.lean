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
  CedarcSpec.Thm — the top-level correctness theorems.

  Each file below states its theorems in full, in namespace
  `Cedarc.Thm`, and proves each one by citing a lemma from the
  directory of the same name (e.g. `Thm/Authorization.lean` and
  `Thm/Authorization/`). Read these files to know what is proven; the
  directories hold the proofs.

  A policy set is compiled once for a schema, for its decision only
  (`compileDecision ps schema`, or `compilePolicySet ps schema .decision`) or
  for the whole response (`compilePolicySet ps schema .full mode`). Every theorem about a compiled set or policy
  holds for every environment `env` of the schema (`env ∈ schema.environments`)
  and every request and entity store that are an instance of `env` and canonical
  (`InputsCanonical`: their sets and maps sorted and duplicate-free).

  * `Thm/Authorization.lean`: the VM's run of a program compiled for the
    decision returns Cedar's decision (`decision_only_correct`); the run of a
    compiled set of kind `.full` returns Cedar's `isAuthorized` response, with
    the determining and erroring policies (`authorization_correct`), and of
    kind `.decision` the decision (`decision_correct`); each unless the VM runs
    out of memory, in every mode. On a set of the other kind each
    entry point fails with `wrongKind` (`authorization_wrongKind`,
    `decision_wrongKind`). The Rust VM runs the same programs; its proofs are
    in `cedarx/verif` (`CedarxProofs.CorrectOnBytes.end_to_end`,
    `end_to_end_decision`, and `end_to_end_t`, `end_to_end_decision_t` with
    templates).
  * `Thm/CheckedAuthorization.lean`: the same with the conformance hypothesis
    replaced by the run-time checks of a compiled schema
    (`checked_authorization_correct`, `checked_decision_correct`), and of the
    entry points that run them (`checked_store_authorization_correct`,
    `checked_store_decision_correct`, `Exec/Checked.lean`); the checks
    agree with Cedar's `validateRequest` and `entitiesMatchEnvironment`
    (`Thm/SchemaCheck.lean`: `checkRequest_iff`, `checkEntities_iff`).
  * `Thm/SchemaDecode.lean`: the reference decoder of the compiled schema
    (`.cesc`) inverts its encoder (`decodeSchema_encodeSchema`), and on the
    tables of a schema the uid check `uidValidIn` is `slotUIDValid`, the check of
    the uids of a link (`uidValidIn_iff`, `cesc_uidValid`).
  * `Thm/SchemaDecompile.lean`: on the tables of `compileSchema s`, `decompileSchema` returns
    `s`, so typing policies from a `.cesc` is typing them with `s` (`typePoliciesC_eq`,
    `compilePolicySetEncodedHC_eq`), under `FromCompileSchema` (`Exec/Provenance.lean`).
  * `Thm/Evaluation.lean`: the executable VM computes Cedar's `evaluate` on an
    expression compiled from its merged typing (`vm_correct`); the VM's input
    relation follows from schema conformance (`inputs_related`).
  * `Thm/Compiler.lean`: the compiler is correct against the readable semantics
    `InstrSem` (`compiler_correct`).
  * `CedarxSpec/Thm/VM.lean` (namespace `Cedarx.Thm`, in the library
    `CedarxSpec`): the executable VM implements the program machine
    `ProgSem` (`vm_simulates_prog`) and, on a single expression, `InstrSem`
    (`vm_simulates_isa`); its loop computes the packed single-step semantics
    (`executable_eq_semantics`).
  * `Thm/Compilation.lean`: the merged typing compiles when the expression
    typechecks in each environment (`compile_total`). A policy set compiles,
    with a well-formed, non-vacuous schema, for the whole response and for the decision,
    exactly when `validatePolicies` accepts it (`accepted_compiles`,
    `accepted_compiles_decision`, `compiles_accepted`,
    `compileDecision_accepted`): Cedar's validator with `impossiblePolicy`
    accepted (`validatePolicy_iff`). Every policy set the validator accepts
    compiles (`validated_compiles`, `validated_compiles_decision`). The compiler
    does not run the validator: its one typing pass, `typePolicies`, accepts the
    same sets (`typePolicies_ok_of_accepted`, `typePolicies_accepted` in
    `Thm/Compilation/Validated.lean`); `validatePolicy` and `validatePolicies`
    are defined for the statements, in `Thm/Compilation/Spec.lean`.
  * `Thm/Template.lean`: a link of a template is valid (`linkValid`, checked
    from data computed once per template) iff the linked static policy passes
    `validatePolicy` (`linkValid_iff`, `linkValid_iff_validate`); `failEnvs` is
    the set of environments in which the trueified template does not typecheck
    (`failEnvs_spec`), and a link typechecks in an environment iff the trueified
    template does or a slot test makes it `false` (`typecheck_link`).
    `hasValidLink`, which `compileSetT` requires of every template, holds iff
    some slot environment passes `linkValid` (`hasValidLink_iff`,
    `hasValidLink_iff_validate`). The link types table of section 2 and the uid
    validity of the slots decide `linkValid` (`linkTypes_iff`,
    `linkTypes_iff_validate`). A link evaluates as the trueified template
    guarded by its slot tests (`link_stat`), and a request whose valid link's
    tests hold is in an environment outside `failEnvs` (`live_not_failEnvs`).
  * Sets with templates (`TInput`, compiled by `compileSetT`): without templates
    and links the result and the compiled policy set are those of `compilePolicySet` and
    `compilePolicySetEncoded` (`compileSetT_static`, `compilePolicySetEncodedT_static`,
    `compilePolicySetEncodedH_static`); what `cedarc` writes, `compilePolicySetEncodedH`, is
    `compilePolicySetEncodedT` with the link types section (`compilePolicySetEncodedH_T`); the
    main program is always that of the static policies (`compileSetT_main`);
    acceptance is `validatePolicies` on the static policies, `hasSlot` and
    `hasValidLink` on each template and `validatePolicy` on each linked policy
    (`compilesT_accepted`, `acceptedT_compiles`, in `Thm/Compilation.lean`); the
    VM returns Cedar's response or decision on the static policies followed by
    the linked policies (`authorization_correct_t`, `decision_correct_t` in
    `Thm/Authorization.lean`, and `checked_authorization_correct_t`,
    `checked_decision_correct_t` in `Thm/CheckedAuthorization.lean`).
  * `Thm/Relink.lean`: relinking a compiled policy set without compiling again
    (`compileRelink`, `cedarc relink`):
    - `compileRelink_eq`: it writes the bytes of a compile of the relinked input;
    - `relinked_ok_iff`: that input compiles iff the added links are valid;
    - `compileRelink_unknown`: it fails if a removed id is not a link;
    - `compileRelink_collision`: it fails if an added id is not fresh;
    - `compileRelink_schemaId`: it fails on the compiled schema of another schema;
    - `compileRelink_noLinkTypes`: it fails on a compiled policy set without section 2;
    - `compileRelink_compiles`: its output is `compilePolicySetEncodedT`'s, so the `_t`
      theorems apply.
  * `Thm/Union.lean`: Cedar's response on a concatenation of policy lists, the
    Cedar side of `MultiPolicySet` (docs/MULTI_POLICY_SET.md):
    - `satisfiedPolicies_append`, `errorPolicies_append`,
      `satisfiedPolicies_flatten`, `errorPolicies_flatten`: each set of the
      concatenation is the union of the parts' sets (`unionAll`);
    - `isAuthorized_flatten`: the response is built from those unions;
    - `isAuthorized_flatten_decision`: it allows iff no part has a satisfied
      forbid and some part has a satisfied permit.
  * `Thm/MergedTyping.lean`: the merged typing computes Cedar's `typeOf` in
    every environment (`atype_agrees`, `merged_root_anns`), and
    `mergedIn` only accepts policies that typecheck in every environment it
    types (`mergedIn_typechecks`); `typePolicies` calls it with the environments
    of the schema.
  * `Thm/Size.lean`: worst-case bounds: a compiled program has a number of
    instructions at most linear in the number of nodes of the policies times
    `E` (`full_size`, `decision_size`). `E` is `schema.environments.length`,
    the sum over the action UIDs of the schema of the number of principal
    entity types times the number of resource entity types in the action's
    `appliesTo`; it is at most the square of the sum of these numbers of types
    (`environments_le`).

  The proof chain is
      evaluate —compiler_correct→ InstrSem.run —vm_simulates_isa→ runFull
  for one expression, and for a policy set
      isAuthorized —responseOf_stat— statuses —codeOf_exec→ Code.exec
        —assembleProg_correct→ ProgSem.prun —vm_simulates_prog→ runProgFull,
  and for the decision
      decision —codeOf_exec (Thm/Pass/Decision.lean)→ Code.exec —assembleProg_correct→ …,
  in three independent layers: the paths against Cedar (`Thm/Pass/`, by
  `Code.exec`, no program counters), the assembler against the program machine
  (`Thm/Program/`, once for all codes, then the level 4 steps of
  `OptPassesBytecode.lean`), and the VM against the program machine
  (`CedarxSpec/Thm/VM/`, no policies). A new pass or optimization changes only the first
  layer; a new VM loop only the last.
-/
import CedarcSpec.Thm.Compilation
import CedarcSpec.Thm.Compiler
import CedarxSpec.Thm.VM
import CedarcSpec.Thm.Evaluation
import CedarcSpec.Thm.Authorization
import CedarcSpec.Thm.MergedTyping
import CedarcSpec.Thm.SchemaCheck
import CedarcSpec.Thm.InsertActions
import CedarcSpec.Thm.SchemaSorted
import CedarcSpec.Thm.SchemaDecode
import CedarcSpec.Thm.SchemaDecompile
import CedarcSpec.Thm.CheckedAuthorization
import CedarcSpec.Thm.Insensitive
import CedarcSpec.Thm.Size
import CedarcSpec.Thm.Template
import CedarcSpec.Thm.Relink
import CedarcSpec.Thm.Union
