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
  CedarcSpec.Exec.Authorizer — compiled policy sets and authorization.

  A policy set is compiled once for a schema, to one program of one of two
  kinds (`Kind`), by `compilePolicySet ps schema kind mode`:

  * `.full`, for the whole response: the full program (`Exec/FullPath.lean`,
    built in `mode`), which leaves in result slot `i` the status of policy
    `i`: `0` (the condition is false), `1` (true) or `errStatus e` (it raised
    the Cedar error `e`);
  * `.decision`, for the decision only: the decision program
    (`Exec/DecisionPath.lean`), with one result slot, `1` for allow and `0` for
    deny. `compileDecision ps schema` returns the same program alone, and
    `decideProg` runs it.

  The program is assembled (`Exec/Assemble.lean`) and packed for the VM. It
  refers to policies by their position only; the header kept next to it maps a
  position to the policy's id and effect.

  `isAuthorizedP` runs a full program on a request and builds Cedar's
  `Response` from the result slots and the header: the decision (forbid
  overrides permit, default deny), the determining policies (the satisfied
  forbids on `deny`, the satisfied permits on `allow`) and the erroring
  policies. `decideP` runs a decision program. Each fails with `wrongKind` on
  a set of the other kind. A VM failure is an error, never a decision.

  There is no check that the request is in a request environment of the
  schema: the programs are correct for requests of every environment
  (`docs/COMPILER_DESIGN.md` §3), and the correctness theorems (`Thm/Authorization.lean`) take
  "the request is in one of them" as a hypothesis, as they do for the entities.

  A policy set with templates (`TInput`: static policies, templates, links) is
  compiled by `compileSetT`: the static policies as above, one block per
  template, one row per link (section "Templates" below).

  This file holds the executable functions only.
-/
module

public import CedarcSpec.Exec.Policy
public import CedarcSpec.Exec.Steps
public import CedarxSpec.Exec.Load
public import CedarcSpec.Exec.FullPath
public import CedarcSpec.Exec.DecisionPath
public import CedarcSpec.Exec.Normalize
public import CedarcSpec.Exec.Assemble
public import Cedar.Spec.Authorizer
public import CedarxSpec.Exec.Wire
public import CedarcSpec.Exec.Template
public import CedarcSpec.Exec.TInput
public import CedarcSpec.Exec.Limits

namespace Cedarc

open Cedarx Cedarx.Packed
open Cedar.Spec Cedar.Data Cedar.Validation

/-- The hint of a `getAttr` on an entity of type `t` (`AttrHint.ety t`, from
    the compiler), made from the attributes of `t` in `ets`. Only hints change. -/
public def resolveHint (ets : EntitySchema) : Instr → Instr
  | .getAttr a (.ety t) =>
    .getAttr a (match ets.attrs? t with
      | some rty => Compiler.hintOfType a (.record rty)
      | none => .none)
  | i => i

/-- `resolveHint` on every instruction of a program. -/
public def resolveHints (ets : EntitySchema) (cp : CompiledProg) : CompiledProg :=
  { cp with instrs := cp.instrs.map (resolveHint ets) }

/-- Assemble structured code with `nres` result slots and run the level 4 steps on it
    (`Steps.progCode`). -/
public def assembleProg (nres : Nat) (c : IR.Code) : Except String CompiledProg := do
  let cp ← IR.assemble nres c
  .ok (Steps.progCode cp)

/-- Assemble structured code with `nres` result slots, run the level 4 steps, make the
    attribute hints of entities from `ets`, and pack it. -/
public def compileProg (ets : EntitySchema) (nres : Nat) (c : IR.Code) : Except String PProg := do
  let cp ← assembleProg nres c
  let (prog, arena) := toPackedProg (resolveHints ets cp)
  .ok { prog, arena, nres }

/-- The decision program of a policy set with its merged typings `ms` (`typePolicies`), after
    the fixed sequence of steps (`Exec/Steps.lean`). -/
public def decisionProg (ps : Policies) (ms : List Merged.MTypedExpr) (schema : Schema) :
    Except String PProg :=
  compileProg schema.ets 1
    (Steps.decisionCode schema.environments ps ms)

/-- Compile a policy set once for a schema, for its decision only. Fails if the typing pass
    rejects the set (`typePolicies`: the schema is not well formed or has no request
    environment, a policy names an unknown
    entity type or action or does not typecheck as a boolean in some environment, a policy
    typed `false` in every environment (`impossiblePolicy`) being accepted); the code construction
    and the assembler then succeed (`accepted_compiles_decision`). -/
public def compileDecision (ps : Policies) (schema : Schema) : Except String PProg := do
  let ms ← typePolicies ps schema
  decisionProg ps ms schema

/-- The full program of a policy set with its merged typings `ms` (`typePolicies`), built in
    `mode` after the fixed sequence of steps (`Exec/Steps.lean`): one result slot per policy. -/
public def fullProg (ps : Policies) (ms : List Merged.MTypedExpr) (schema : Schema)
    (mode : FullPath.Mode) : Except String PProg :=
  compileProg schema.ets ps.length
    (Steps.fullCode schema.environments mode ps ms)

/-- The compiled policy set of `kind` from the policies `ps` and their merged typings `ms`
    (`typePolicies`); `mode` is the mode of the full program. -/
public def compileTyped (ps : Policies) (ms : List Merged.MTypedExpr) (schema : Schema) (kind : Kind)
    (mode : FullPath.Mode) : Except String PCompiledPolicySet := do
  let prog ← match kind with
    | .full => fullProg ps ms schema mode
    | .decision => decisionProg ps ms schema
  .ok { kind, prog, policies := ps.map fun p => (p.id, p.effect) }

/-- Compile a policy set once for a schema, to the program of `kind`; `mode`
    is the mode of the full program. Fails if the typing pass rejects the set
    (`typePolicies`, which accepts a policy typed `false` in every environment
    (`impossiblePolicy`)); the code construction and the assembler then succeed
    (`accepted_compiles`). -/
public def compilePolicySet (ps : Policies) (schema : Schema) (kind : Kind)
    (mode : FullPath.Mode := .dispatch) : Except String PCompiledPolicySet := do
  let ms ← typePolicies ps schema
  compileTyped ps ms schema kind mode

/-- Compile a policy set for a schema to the program of `kind` and encode it
    with the metadata `md`: the compiled policy set `cedarc` writes. -/
public def compilePolicySetEncoded (ps : Policies) (schema : Schema) (kind : Kind)
    (md : Wire.Metadata) : Except String ByteArray :=
  compilePolicySet ps schema kind >>= Wire.encodePolicySet md

/-! ### Templates (`docs/DESIGN.md` §9)

A template is compiled to one block: the program of its trueified form
(`trueified`, each slot test replaced by `true`), typed and built over the
environments in which that form typechecks (`envsLive`). A link is a row: its
template and the uids of its slots. At run time the slot tests of a link are
evaluated on the request (`Cedarx.Packed.linkHolds`), and the block runs only
if some link of its template holds. The static policies are compiled by
`compilePolicySet`, as without templates. -/

/-- The slot test of a scope of a template (`SlotTest`). -/
public def slotTestOf : ScopeTemplate → SlotTest
  | .eq (.slot _) => .eq
  | .mem (.slot _) | .isMem _ (.slot _) => .mem
  | _ => .none

/-- Does the template have a slot (in its principal or its resource scope)? The
    links section has no encoding for a template without one: both decoders
    reject a template whose two slot tests are `none`, so `compileSetT` rejects
    it. -/
public def hasSlot (t : Template) : Bool :=
  let .principalScope ps := t.principalScope
  let .resourceScope rs := t.resourceScope
  slotTestOf ps != .none || slotTestOf rs != .none

/-- The environments, in the order of `envs`, whose root result passes
    `checkRoot`: the complement of `failEnvsOf`. -/
public def liveEnvsOf (p : Policy) (envs : List TypeEnv) (rs : List ResultType) : List TypeEnv :=
  ((envs.zip rs).filter fun er => (checkRoot p er.1 er.2).isOk).map Prod.fst

/-- The environments of the schema in which the trueified template typechecks:
    those not in `failEnvs t schema`. -/
public def envsLive (t : Template) (schema : Schema) : List TypeEnv :=
  liveEnvsOf (trueified default t) schema.environments
    (rootTypes (trueified default t) schema.environments)

/-- The block of a template in a full set: the full program, with one result
    slot, of the trueified template over `envsLive`, built in `mode` after `normMerged`, as
    `fullProg` builds the static policies. -/
public def templateBlock (id : String) (t : Template) (schema : Schema) (mode : FullPath.Mode) :
    Except String PProg := do
  let envs := envsLive t schema
  let p := trueified id t
  let m ← mergedIn p envs
  compileProg schema.ets 1 (FullPath.codeOf envs mode [Normalize.normMerged p m])

/-- The block of a template in a decision set: the decision program of the
    trueified template with effect `permit` over `envsLive`, after `normMerged`, as
    `decisionProg` builds the static policies: `1` iff it is satisfied. -/
public def templateDecisionBlock (id : String) (t : Template) (schema : Schema) :
    Except String PProg := do
  let envs := envsLive t schema
  let p := { trueified id t with effect := .permit }
  let m ← mergedIn p envs
  compileProg schema.ets 1 (DecisionPath.codeOf envs [Normalize.normMerged p m])

/-- The forbids program of a decision set with templates: the decision program
    of the static forbids with effect `permit`, with the merged typings `ms` of the static
    policies (`typePolicies`), over every environment: `1` iff one of them is satisfied. -/
public def forbidsProg (ps : Policies) (ms : List Merged.MTypedExpr) (schema : Schema) :
    Except String PProg :=
  compileProg schema.ets 1 (DecisionPath.codeOf schema.environments
    (((ps.zip ms).filter (·.1.effect == .forbid)).map fun (p, m) => ({ p with effect := .permit }, m)))

/-- The compiled template `id`: its effect, slot tests and block. -/
public def compileTemplate (id : String) (t : Template) (schema : Schema) (kind : Kind)
    (mode : FullPath.Mode) : Except String PTemplate := do
  let prog ← match kind with
    | .full => templateBlock id t schema mode
    | .decision => templateDecisionBlock id t schema
  let .principalScope ps := t.principalScope
  let .resourceScope rs := t.resourceScope
  .ok { id, effect := t.effect, ptest := slotTestOf ps, rtest := slotTestOf rs, prog }

/-- The row of a link: the index of its template in `ts` and the uids of the
    template's slots, principal first. -/
public def linkRow (ts : List (TemplateID × Template)) (l : TemplateLinkedPolicy) :
    Except String PLink := do
  let some i := ts.findIdx? (·.1 == l.templateId)
    | .error s!"templateId {l.templateId} not found"
  let some (_, t) := ts[i]? | .error s!"templateId {l.templateId} not found"
  let .principalScope ps := t.principalScope
  let .resourceScope rs := t.resourceScope
  let uids ← [scopeSlot ps, scopeSlot rs].filterMap id |>.mapM fun s =>
    match l.slotEnv.find? s with
    | some u => .ok u
    | none => .error s!"link {l.id}: missing binding for slot {s}"
  .ok { id := l.id, tpl := i, uids }

/-- Compile a policy set with templates for a schema, to the program of `kind`.
    The static policies are typed once (`typePolicies`) and compiled as `compilePolicySet`
    does (`compileTyped`; its errors first). Then it fails if a template has no slot (`hasSlot`),
    has two slots over a schema with more than `slotCandidatesMax` slot candidates
    (`slotCandidatesFit`), or has no valid link (`hasValidLink`), if a link
    does not link (`TInput.linked`: a missing template or an unbound slot) or is
    not valid (`linkValid`). Without templates the result is
    `compilePolicySet`'s. With templates it adds a block per template, a row per
    link, the links to the header after the static policies with the effect of
    their template, and on `.decision` the forbids program (`forbidsProg`). -/
public def compileSetT (inp : TInput) (schema : Schema) (kind : Kind)
    (mode : FullPath.Mode := .dispatch) : Except String PCompiledPolicySet := do
  let ms ← typePolicies inp.statics schema
  let cps ← compileTyped inp.statics ms schema kind mode
  let infos := inp.templates.map fun (id, t) => (id, t, templateInfo t schema)
  infos.forM fun (id, t, info) =>
    if !hasSlot t then .error s!"template {id} has no slot"
    else if !slotCandidatesFit t schema then .error s!"template {id} has two slots and the schema has {(slotCandidates schema).length} slot candidates, above the limit of 65535"
    else if hasValidLinkWith info t schema then .ok () else .error s!"template {id} has no valid link"
  let _ ← inp.linked
  inp.links.forM fun l => match infos.find? (·.1 == l.templateId) with
    | some (_, t, info) =>
      if linkValidWith info t l.slotEnv schema then .ok () else .error s!"link {l.id} is not valid"
    | none => .error s!"templateId {l.templateId} not found"
  if inp.templates.isEmpty then return cps
  let templates ← inp.templates.mapM fun (id, t) => compileTemplate id t schema kind mode
  let links ← inp.links.mapM (linkRow inp.templates)
  let forbids ← match kind with
    | .full => pure none
    | .decision => some <$> forbidsProg inp.statics ms schema
  .ok { cps with
        policies := cps.policies ++ links.map fun l =>
          (l.id, (templates[l.tpl]?.map (·.effect)).getD .permit),
        templates, links, forbids }

/-- Compile a policy set with templates and encode it with the metadata `md`;
    with templates, `ld` is the links digest written in the links section
    (`Wire.linksDigestInput`). Without templates and links it is
    `compilePolicySetEncoded inp.statics schema kind md`. -/
public def compilePolicySetEncodedT (inp : TInput) (schema : Schema) (kind : Kind)
    (md : Wire.Metadata) (ld : ByteArray) : Except String ByteArray := do
  let cps ← compileSetT inp schema kind
  Wire.encodePolicySet md (if cps.templates.isEmpty then cps else { cps with linksDigest := ld })

/-- The link types section (`Wire.encodeLinkTypes`): for each template, in input
    order, its slot ids and its `linkTypes`. `[]` without templates. -/
public def linkTypesSection (inp : TInput) (schema : Schema) :
    Except String (List (UInt32 × ByteArray)) :=
  if inp.templates = [] then .ok [] else do
    let bytes ← Wire.encodeLinkTypes (inp.templates.map fun (_, t) =>
      (slotIds t, (linkTypes t schema).map (·.map encName)))
    .ok [(Wire.sectionLinkTypes, bytes)]

/-- Checks that the ids of the sections `ss` are strictly increasing and that the first is above
    `last`. -/
public def sectionsIncreasingFrom (last : Nat) : List (UInt32 × ByteArray) → Bool
  | [] => true
  | (i, _) :: ss => decide (last < i.toNat) && sectionsIncreasingFrom i.toNat ss

/-- Checks that the ids of the sections `ss` are strictly increasing from 1, the order in which
    the decoder of a compiled policy set accepts the sections. -/
public def sectionsIncreasing (ss : List (UInt32 × ByteArray)) : Bool :=
  sectionsIncreasingFrom 0 ss

/-- Inserts the sections `lt` into the sections `ss` after the longest prefix of `ss` whose ids
    are below `Wire.sectionLinkTypes`. If the ids of `ss` are increasing and none is
    `Wire.sectionLinkTypes`, and `lt` is empty or one section of id `Wire.sectionLinkTypes`, the
    ids of the result are increasing. -/
public def withLinkTypes (ss lt : List (UInt32 × ByteArray)) : List (UInt32 × ByteArray) :=
  ss.takeWhile (·.1 < Wire.sectionLinkTypes) ++ lt ++ ss.dropWhile (·.1 < Wire.sectionLinkTypes)

/-- Compiles a policy set with templates for a schema and encodes it with the metadata `md`, as
    `cedarc` writes it. It fails if the size of the static policies, the templates and the schema
    is above `Limits.inputSizeMax` (`Limits.inputSize`), if the schema has more than
    `Limits.environmentsMax` request environments (`Limits.environmentCount`), if the ids of the
    sections of `md` are not strictly increasing from 1 (`sectionsIncreasing`) or if a section of
    `md` has the id `Wire.sectionLinkTypes` of the link types section. Otherwise the set is
    compiled by `compileSetT`, the link types section is inserted into the sections of `md` at its
    place in the order of the ids (`withLinkTypes`), and with templates the links digest is
    `H (Wire.linksDigestInput cps)`. `H` is the hash of the links digest (SHA-256 in `cedarc`). -/
public def compilePolicySetEncodedH (inp : TInput) (schema : Schema) (kind : Kind)
    (md : Wire.Metadata) (H : ByteArray → ByteArray) : Except String ByteArray := do
  if Limits.inputSize inp schema > Limits.inputSizeMax then
    .error "the size of the policies, templates and schema is above the limit of 1073741824"
  if Limits.environmentCount schema > Limits.environmentsMax then
    .error "the number of request environments of the schema is above the limit of 1048576"
  if !sectionsIncreasing md.sections then
    .error "the section ids of the metadata are not increasing from 1"
  if md.sections.any (·.1 == Wire.sectionLinkTypes) then
    .error "a section of the metadata has the id 2 of the link types section"
  let cps ← compileSetT inp schema kind
  let lt ← linkTypesSection inp schema
  let md := { md with sections := withLinkTypes md.sections lt }
  if cps.templates.isEmpty then Wire.encodePolicySet md cps
  else Wire.encodePolicySet md { cps with linksDigest := H (← Wire.linksDigestInput cps) }

end Cedarc