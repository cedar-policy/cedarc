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
  CedarcSpec.Exec — the compiler. None of these files contain theorems or
  import a semantics or proof file.

  Compile a policy set, once per schema (`Cedar.Validation.Schema`), for its
  decision only, or for Cedar's whole response:

      compileDecision ps schema : Except String PProg                     -- Exec/Authorizer.lean
      compilePolicySet ps schema kind mode : Except String PCompiledPolicySet

  It first runs one typing pass (`typePolicies`, Exec/Policy.lean): the schema is well formed,
  every policy names only declared entity types and actions, and every policy typechecks as a
  boolean in every request environment of the schema. The pass returns the merged typing of each
  policy (`mergedIn`, the merged typing of Exec/MergedTyping.lean), and no later pass checks
  typing again. A policy typed `false` in every environment (`impossiblePolicy`) is accepted.
  The compiler then goes through two intermediate forms:

  * a compilation path writes the set as structured code (`IR.Code`, Exec/IR.lean).
    The decision path (Exec/DecisionPath.lean) writes a program that leaves
    the decision in its one result slot; it dispatches on the request's action
    and restricts the typing of each policy to the environments of each class
    of actions, to drop policies and error handlers and fold what the typing decides. The full path (Exec/FullPath.lean) writes
    the full program, which leaves the status of policy `i` in result slot `i`,
    in a `mode` (`plain`, `dispatch`). `compilePolicySet` returns one of them,
    by `kind` (`.full`, `.decision`);
  * the assembler (Exec/Assemble.lean) lowers structured code to flat bytecode
    (`Instr`, `CedarxSpec/Exec/Bytecode.lean`), with forward jumps, an error
    handler per `handle`, and `compileExpr` (Exec/Compiler.lean) for each
    expression.

  The program is packed for the VM (`toPackedProg`, `CedarxSpec/Exec/Load.lean`),
  refers to policies by position only, and is correct for requests of every
  environment of the schema; the compiled set keeps its kind and the id and
  effect of each position. `CedarxSpec.Exec` runs it.

      compilePolicySetEncoded ps schema kind md : Except String ByteArray   -- Exec/Authorizer.lean, `cedarc`

  is `compilePolicySet` followed by the byte encoding of the compiled set with
  the metadata `md` (`CedarxSpec/Exec/Wire.lean`), which both runtimes read.

  `Tests/Differential.lean` (`packedDecisionAgrees`) and `Bench/Main.lean`
  (`mkFixture`) show the calls in context.

  Files, in dependency order:
  * `Exec/MergedTyping.lean`: the typing of an expression in every environment
    of a schema, as one tree (`atype`, `merge`, `MTypedExpr`).
  * `Exec/Compiler.lean`: expressions to bytecode (`compileExpr`, and `compile`
    for a single expression).
  * `Exec/IR.lean`: structured code, the output of the paths, and dispatch on
    classes of actions (`dispatchIn`, `groupByKey`, `largestLast`).
  * `Exec/Assemble.lean`: structured code to bytecode (`asm`, `assemble`).
  * `Exec/Tree.lean`: the dispatch tree of a policy set (`Tree`) and its lowering to
    structured code (`lowerTree`).
  * `Exec/Schedule.lean`: the order of the items of each leaf of a tree (`schedule`,
    the identity for the full program).
  * `Exec/ActionHolds.lean`: whether an action scope holds for an action, from the
    schema's hierarchy (`actionHolds`, `mayHold`, `mustHold`).
  * `Exec/Structure.lean`: the code of an item: its block, the store of its result
    slot and the decision of whether it has an error handler (`needsHandler`, `block`,
    `fullBlock`, `classBlock`).
  * `Exec/Normalize.lean`: the conjuncts of a condition nested to the right where a later
    conjunct repeats a node of an earlier one's leftmost path (`rassocBody`, `normMerged`).
  * `Exec/Rewrite.lean`: the rewrites of the optimization passes `dedupConj` (a repeated conjunct of
    a `when` body deleted, `dedupPolicy`, `retypeWith`) and `dropDominated` (`dropDom`).
  * `Exec/Cost.lean`: the cost model of the split of the full program (`paysFull`,
    `blockMin`, `liveFor`).
  * `Exec/FullPath.lean`: a policy set as structured code for the whole response
    (`codeOf`, `fullTree`, modes).
  * `Exec/Policy.lean`: the typing pass (`typePolicies`) and the merged typing of a policy
    over some environments (`mergedIn`).
  * `Exec/Template.lean`: link validity for templates, decided per link from
    data computed once per template (`linkValid`, `templateInfo`, `failEnvs`),
    and the check that a template has a valid link (`hasValidLink`).
  * `Exec/TInput.lean`: the input with templates: static policies, templates
    and links (`TInput`, `TInput.ofLists`, `TInput.linked`).
  * `Exec/DecisionPath.lean`: a policy set, with its merged typings, as structured code for its
    decision only (`codeOf`).
  * `Exec/Steps.lean`: the fixed sequences of optimization passes the compiler runs, and the code they
    give to the two paths (`fullCode`, `decisionCode`).
  * `Exec/Limits.lean`: the limits on the input of `cedarc --policies` (`inputSize`,
    `environmentCount`, `withinLimits`).
  * `Exec/Authorizer.lean`: compiled policy sets (`compileDecision`,
    `compilePolicySet`, `compilePolicySetEncoded`), and with templates (`compileSetT`,
    `compilePolicySetEncodedT`: one block per template, one row per link).
  * `Exec/SchemaCheck.lean`: a schema compiled to tables that check requests
    and entities (`compileSchema`, `checkRequest`, `checkEntities`).
  * `Exec/SchemaDecompile.lean`: the schema of the tables of a compiled schema
    (`decompileSchema`), and the typing pass and the compiled policy set from tables
    (`typePoliciesC`, `compilePolicySetEncodedHC`).
  * `Exec/Provenance.lean`: the assumptions under which tables are those of a schema
    (`ProvenanceHypotheses`).
  * `Exec/Read.lean`: a byte reader for the formats `cedarc` writes.
  * `Exec/SchemaDecode.lean`: the reference decoder of the compiled schema
    (`decodeSchema`) and the uid check on its tables (`uidValidIn`).
  * `Exec/Relink.lean`: relinking a compiled policy set, removing and adding links without
    compiling again (`compileRelink`, `cedarc relink`).
  * `Exec/Checked.lean`: the entry points that run those checks before they
    authorize (`checkStore`, `isAuthorizedChecked`, `decideChecked`), and
    `addActions`, which adds to a store the schema's action entities it lacks.
-/
module

public import CedarxSpec.Exec
public import CedarcSpec.Exec.MergedTyping
public import CedarcSpec.Exec.Compiler
public import CedarcSpec.Exec.IR
public import CedarcSpec.Exec.Assemble
public import CedarcSpec.Exec.Tree
public import CedarcSpec.Exec.Schedule
public import CedarcSpec.Exec.ActionHolds
public import CedarcSpec.Exec.Structure
public import CedarcSpec.Exec.Cost
public import CedarcSpec.Exec.Normalize
public import CedarcSpec.Exec.Rewrite
public import CedarcSpec.Exec.FullPath
public import CedarcSpec.Exec.DecisionPath
public import CedarcSpec.Exec.Steps
public import CedarcSpec.Exec.Policy
public import CedarcSpec.Exec.Template
public import CedarcSpec.Exec.TInput
public import CedarcSpec.Exec.Limits
public import CedarcSpec.Exec.Authorizer
public import CedarcSpec.Exec.SchemaCheck
public import CedarcSpec.Exec.SchemaDecompile
public import CedarcSpec.Exec.Provenance
public import CedarcSpec.Exec.Read
public import CedarcSpec.Exec.SchemaDecode
public import CedarcSpec.Exec.Relink
public import CedarcSpec.Exec.Checked
