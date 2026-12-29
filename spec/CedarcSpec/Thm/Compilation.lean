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
  CedarcSpec.Thm.Compilation — top-level theorems: compilation
  succeeds.

  A policy set is compiled once for a schema (`compilePolicySet ps schema kind`);
  each policy is compiled from its typing in every environment of the schema
  merged into one tree. The merged typing compiles whenever the expression
  typechecks in each of the environments (`compile_total`). A policy set
  compiles, with a well-formed, non-vacuous schema (`Cedarc.Schema.NonVacuous`: the
  schema has a request environment), exactly when `validatePolicies` accepts
  it (`accepted_compiles`, `accepted_compiles_decision`, `compiles_accepted`,
  `compileDecision_accepted`): Cedar's validator, except that a policy typed
  `false` in every environment (`impossiblePolicy`) is accepted
  (`validatePolicy_iff`). In particular every policy set the Cedar validator
  accepts compiles (`validated_compiles`). Lemmas: `Thm/Compilation/`.

  A policy set with templates (`TInput`) is compiled by `compileSetT`. Without templates and links
  it is `compilePolicySet` on the static policies, and its compiled policy set is
  `compilePolicySetEncoded`'s, byte for byte (`compileSetT_static`,
  `compilePolicySetEncodedT_static`); so is the compiled policy set `cedarc` writes,
  `compilePolicySetEncodedH` (`compilePolicySetEncodedH_static`), which is
  `compilePolicySetEncodedT` with the link types section in its metadata
  (`compilePolicySetEncodedH_T`). With templates its main program is that of `compilePolicySet` on
  the static policies (`compileSetT_main`). It compiles exactly when the schema is well formed and
  non-vacuous, `validatePolicies` accepts the static policies, every template has a slot (`hasSlot`)
  and a valid link (`hasValidLink`) and every link links to a policy `validatePolicy` accepts, which
  is what `linkValid` decides (`compilesT_accepted`, `acceptedT_compiles`). Lemmas:
  `Thm/Template/Compile.lean`.
-/
import CedarcSpec.Thm.Compilation.Validated
import CedarcSpec.Thm.Template.Compile

open Cedarx

namespace Cedarc.Thm
open Cedar.Spec Cedar.Validation
open Cedarx.Packed Cedarc.Merged

/-- The merged typing of `x` over environments in which `x` typechecks compiles
    (`Thm/Compilation/CompileTotal.lean`). -/
theorem compile_total {x : Expr} {envs : List TypeEnv}
    (h : ∀ env ∈ envs, ∃ r, typeOf (substituteAction env.reqty.action x) ∅ env = .ok r) :
    ∃ c, compile (merge x (envs.map fun env => atype env x ∅)) = .ok c :=
  Cedarc.Compiler.compile_total h

/-- Every policy set the Cedar validator accepts, with a well-formed, non-vacuous
    schema, compiles, to either kind and in every mode
    (`Thm/Compilation/Validated.lean`). -/
theorem validated_compiles {ps : Policies} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    (hw : schema.validateWellFormed = .ok ())
    (hnv : Cedarc.Schema.NonVacuous schema) (h : validate ps schema = .ok ()) :
    ∃ cps, compilePolicySet ps schema kind mode = .ok cps :=
  Proof.compilePolicySet_ok_of_validate hw hnv h

/-- Every policy set the Cedar validator accepts, with a well-formed, non-vacuous
    schema, compiles for its decision (`Thm/Compilation/Validated.lean`). -/
theorem validated_compiles_decision {ps : Policies} {schema : Schema}
    (hw : schema.validateWellFormed = .ok ())
    (hnv : Cedarc.Schema.NonVacuous schema) (h : validate ps schema = .ok ()) :
    ∃ p, compileDecision ps schema = .ok p :=
  Proof.compileDecision_ok_of_validate hw hnv h

/-- Every policy set `validatePolicies` accepts (Cedar's validator, with
    `impossiblePolicy` accepted), with a well-formed, non-vacuous schema, compiles, to either
    kind and in every mode (`Thm/Compilation/Validated.lean`). -/
theorem accepted_compiles {ps : Policies} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    (hw : schema.validateWellFormed = .ok ())
    (hnv : Cedarc.Schema.NonVacuous schema) (h : validatePolicies ps schema = .ok ()) :
    ∃ cps, compilePolicySet ps schema kind mode = .ok cps :=
  Proof.compilePolicySet_ok_of_accepted hw hnv h

/-- Every policy set `validatePolicies` accepts, with a well-formed, non-vacuous
    schema, compiles for its decision (`Thm/Compilation/Validated.lean`). -/
theorem accepted_compiles_decision {ps : Policies} {schema : Schema}
    (hw : schema.validateWellFormed = .ok ())
    (hnv : Cedarc.Schema.NonVacuous schema) (h : validatePolicies ps schema = .ok ()) :
    ∃ p, compileDecision ps schema = .ok p :=
  Proof.compileDecision_ok_of_accepted hw hnv h

/-- A policy set compiles only if its schema is well formed and `validatePolicies`
    accepts it. -/
theorem compiles_accepted {ps : Policies} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (h : compilePolicySet ps schema kind mode = .ok cps) :
    schema.validateWellFormed = .ok () ∧ validatePolicies ps schema = .ok () :=
  Proof.compilePolicySet_accepted h

/-- A policy set compiles for its decision only if its schema is well formed and
    `validatePolicies` accepts it. -/
theorem compileDecision_accepted {ps : Policies} {schema : Schema} {p : PProg}
    (h : compileDecision ps schema = .ok p) :
    schema.validateWellFormed = .ok () ∧ validatePolicies ps schema = .ok () :=
  Proof.compileDecision_accepted h

/-- `validatePolicy` accepts a policy exactly when Cedar's validator accepts it or
    rejects it only because it is typed `false` in every environment. -/
theorem validatePolicy_iff (p : Policy) (schema : Schema) :
    validatePolicy p schema = .ok () ↔
      validate [p] schema = .ok () ∨ validate [p] schema = .error (.impossiblePolicy p.id) :=
  Proof.validatePolicy_ok_iff p schema

/-- Without templates and links, `compileSetT` is `compilePolicySet` on the static
    policies. -/
theorem compileSetT_static {inp : TInput} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    (ht : inp.templates = []) (hl : inp.links = []) :
    compileSetT inp schema kind mode = compilePolicySet inp.statics schema kind mode :=
  Proof.compileSetT_static ht hl

/-- Without templates and links, the compiled policy set of `compilePolicySetEncodedT` is that of
    `compilePolicySetEncoded` on the static policies. -/
theorem compilePolicySetEncodedT_static {inp : TInput} {schema : Schema} {kind : Kind}
    {md : Wire.Metadata} {ld : ByteArray} (ht : inp.templates = []) (hl : inp.links = []) :
    compilePolicySetEncodedT inp schema kind md ld = compilePolicySetEncoded inp.statics schema kind md :=
  Proof.compilePolicySetEncodedT_static ht hl

/-- If `cedarc` writes a compiled policy set (`compilePolicySetEncodedH`) for the metadata `md`,
    the ids of the sections of `md` are strictly increasing from 1 and none is the id 2 of the
    link types section. -/
theorem compilePolicySetEncodedH_sections {inp : TInput} {schema : Schema} {kind : Kind}
    {md : Wire.Metadata} {H : ByteArray → ByteArray} {b : ByteArray}
    (h : compilePolicySetEncodedH inp schema kind md H = .ok b) :
    sectionsIncreasing md.sections = true ∧ ∀ x ∈ md.sections, x.1 ≠ Wire.sectionLinkTypes :=
  Proof.compilePolicySetEncodedH_sections h

/-- If `cedarc` writes a compiled policy set (`compilePolicySetEncodedH`) for the input `inp` and
    the schema `schema`, the input is within the limits of `cedarc --policies`
    (`Limits.withinLimits`): its size is at most `Limits.inputSizeMax` and the schema has at most
    `Limits.environmentsMax` request environments. -/
theorem compilePolicySetEncodedH_limits {inp : TInput} {schema : Schema} {kind : Kind}
    {md : Wire.Metadata} {H : ByteArray → ByteArray} {b : ByteArray}
    (h : compilePolicySetEncodedH inp schema kind md H = .ok b) :
    Limits.withinLimits inp schema = true :=
  Proof.compilePolicySetEncodedH_limits h

/-- Without templates and links, for an input within the limits of `cedarc --policies`
    (`Limits.withinLimits`) and metadata `md` whose section ids are strictly increasing from 1
    and differ from the id 2 of the link types section, the compiled policy set `cedarc` writes
    (`compilePolicySetEncodedH`) is that of `compilePolicySetEncoded` on the static policies. -/
theorem compilePolicySetEncodedH_static {inp : TInput} {schema : Schema} {kind : Kind}
    {md : Wire.Metadata} {H : ByteArray → ByteArray} (ht : inp.templates = []) (hl : inp.links = [])
    (hlim : Limits.withinLimits inp schema = true)
    (hinc : sectionsIncreasing md.sections = true)
    (hno : ∀ x ∈ md.sections, x.1 ≠ Wire.sectionLinkTypes) :
    compilePolicySetEncodedH inp schema kind md H = compilePolicySetEncoded inp.statics schema kind md :=
  Proof.compilePolicySetEncodedH_static ht hl hlim hinc hno

/-- The compiled policy set `cedarc` writes (`compilePolicySetEncodedH`) is that of
    `compilePolicySetEncodedT` with the link types section inserted into the sections of the
    metadata (`withLinkTypes`), for some links digest, so the theorems on
    `compilePolicySetEncodedT` apply to it. -/
theorem compilePolicySetEncodedH_T {inp : TInput} {schema : Schema} {kind : Kind}
    {md : Wire.Metadata} {H : ByteArray → ByteArray} {b : ByteArray}
    (h : compilePolicySetEncodedH inp schema kind md H = .ok b) :
    ∃ lt ld, linkTypesSection inp schema = .ok lt ∧
      compilePolicySetEncodedT inp schema kind
        { md with sections := withLinkTypes md.sections lt } ld = .ok b :=
  Proof.compilePolicySetEncodedH_T h

/-- The main program of a set compiled with templates is the program
    `compilePolicySet` compiles from its static policies alone, of the same kind;
    the header lists the static policies, then the linked policies. -/
theorem compileSetT_main {inp : TInput} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (h : compileSetT inp schema kind mode = .ok cps) :
    ∃ c lps, compilePolicySet inp.statics schema kind mode = .ok c ∧ inp.linked = .ok lps ∧
      cps.kind = c.kind ∧ cps.prog = c.prog ∧
      cps.policies = c.policies ++ lps.map fun p => (p.id, p.effect) :=
  Proof.compileSetT_main h

/-- A set with templates compiles only if its schema is well formed,
    `validatePolicies` accepts its static policies, every template has a slot
    (`hasSlot`) and a valid link, and every link links to a policy that `validatePolicy` accepts (which
    is `linkValid`, `linkValid_iff`). -/
theorem compilesT_accepted {inp : TInput} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (h : compileSetT inp schema kind mode = .ok cps) :
    schema.validateWellFormed = .ok () ∧ validatePolicies inp.statics schema = .ok () ∧
      (∀ x ∈ inp.templates, hasSlot x.2 = true ∧ hasValidLink x.2 schema = true) ∧
      ∃ lps, inp.linked = .ok lps ∧ ∀ p ∈ lps, validatePolicy p schema = .ok () :=
  Proof.compileSetT_accepted h

/-- We say that the input `inp` is *accepted* for the schema `schema` if the following hold:
    `schema` is well formed and non-vacuous (it has a request environment); `validatePolicies`
    accepts the static policies of `inp`; every template of `inp` has a slot (`hasSlot`) and a
    valid link (`hasValidLink`), and has at most `slotCandidatesMax` slot candidates when it has
    two slots (`slotCandidatesFit`, the limit that `compileSetT` checks); and the links of `inp`
    give policies `lps` (`inp.linked = .ok lps`) that `validatePolicy` accepts. These are the
    hypotheses of `acceptedT_compiles`, in one conjunction. -/
abbrev AcceptedInput (inp : TInput) (schema : Schema) : Prop :=
  schema.validateWellFormed = .ok () ∧ Cedarc.Schema.NonVacuous schema ∧
    validatePolicies inp.statics schema = .ok () ∧
    (∀ x ∈ inp.templates, hasSlot x.2 = true ∧ hasValidLink x.2 schema = true ∧
      slotCandidatesFit x.2 schema = true) ∧
    ∃ lps, inp.linked = .ok lps ∧ ∀ p ∈ lps, validatePolicy p schema = .ok ()

/-- A set with templates compiles, to either kind and in every mode, if
    its schema is well formed and non-vacuous, `validatePolicies` accepts its static policies,
    every template has a slot and a valid link, every template with two slots has a schema with
    at most `slotCandidatesMax` slot candidates (`hcand`, the limit that `compileSetT` checks),
    and every link links to a policy that `validatePolicy` accepts. -/
theorem acceptedT_compiles {inp : TInput} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    {lps : Policies} (hw : schema.validateWellFormed = .ok ())
    (hnv : Cedarc.Schema.NonVacuous schema) (hs : validatePolicies inp.statics schema = .ok ())
    (ht : ∀ x ∈ inp.templates, hasSlot x.2 = true ∧ hasValidLink x.2 schema = true)
    (hcand : ∀ x ∈ inp.templates, slotCandidatesFit x.2 schema = true)
    (hl : inp.linked = .ok lps) (hv : ∀ p ∈ lps, validatePolicy p schema = .ok ()) :
    ∃ cps, compileSetT inp schema kind mode = .ok cps :=
  Proof.compileSetT_ok_of_accepted hw hnv hs ht hcand hl hv

end Cedarc.Thm