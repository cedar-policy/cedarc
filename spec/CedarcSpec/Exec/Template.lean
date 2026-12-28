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
  CedarcSpec.Exec.Template — link validity, against the static validator
  (`docs/DESIGN.md` §9.3).

  A link of a template is valid iff the static policy it links to passes
  `validatePolicy` (Cedar's validator with `impossiblePolicy` accepted,
  `Exec/Policy.lean`); `linkValid_iff` (`Thm/Template.lean`) proves that
  `linkValid` decides exactly this. The check is split so that most of the work
  is done once per template:

  * per template (`templateInfo`): `checkEntities` on the trueified template
    (each slot test replaced by `true`, `trueified`), and `failEnvs`, the
    environments in which the trueified template does not typecheck;
  * per link (`linkValidWith`): every slot uid passes `checkEntities`
    (`slotsValid`), and in every environment of `failEnvs` a slot test of the
    link is typed `false` (`slotFF`), which depends on the entity types of the
    slot uids only.

  `linkValid` itself never rejects a template, whatever its `failEnvs`.
  `hasValidLink` decides whether some link of the template passes `linkValid`,
  over `slotCandidates`: a uid passes `linkValid` or not by its entity type and
  `slotUIDValid` only, and the candidates hold a valid uid of every type that has
  one. `compileSetT` (`Exec/Authorizer.lean`) rejects a template without a valid
  link (`docs/DESIGN.md` §9.6).
-/
module

public import CedarcSpec.Exec.Policy
public import Cedar.Spec.Template

namespace Cedarc

open Cedar.Spec Cedar.Validation

/-- A scope with its slot test replaced by `true` (`== ?s`, `in ?s` →
    unconstrained; `is E in ?s` → `is E`); a scope without a slot is kept. -/
public def trueifyScope : ScopeTemplate → Scope
  | .any => .any
  | .eq (.entityUID u) => .eq u
  | .eq (.slot _) => .any
  | .mem (.entityUID u) => .mem u
  | .mem (.slot _) => .any
  | .is ety => .is ety
  | .isMem ety (.entityUID u) => .isMem ety u
  | .isMem ety (.slot _) => .is ety

/-- The trueified template: the static policy `id` with each slot test replaced by
    `true`. Its id does not change its typing (`typecheckPolicy` reads `p.toExpr`,
    and uses the id in its errors only). -/
public def trueified (id : PolicyID) (t : Template) : Policy :=
  { id, effect := t.effect,
    principalScope := .principalScope (match t.principalScope with | .principalScope s => trueifyScope s),
    actionScope := t.actionScope,
    resourceScope := .resourceScope (match t.resourceScope with | .resourceScope s => trueifyScope s),
    condition := t.condition }

/-- A slot uid is valid: the check `checkEntities` makes on a uid literal (an action of
    the schema, or a uid of a declared entity type, a member of it if it is an
    enumeration). -/
public def slotUIDValid (u : EntityUID) (schema : Schema) : Bool :=
  (Cedar.Validation.checkEntities schema (.lit (.entityUID u))).isOk

/-- The slot of a scope, if it has one. -/
public def scopeSlot : ScopeTemplate → Option SlotID
  | .eq (.slot s) | .mem (.slot s) | .isMem _ (.slot s) => some s
  | _ => none

/-- The slot of the scope, if any, is bound in `σ` to a valid uid. -/
public def scopeSlotValid (σ : SlotEnv) (schema : Schema) (st : ScopeTemplate) : Bool :=
  match scopeSlot st with
  | some s => match σ.find? s with
    | some u => slotUIDValid u schema
    | none => false
  | none => true

/-- Every slot of the template is bound in `σ` to a valid uid. -/
public def slotsValid (t : Template) (σ : SlotEnv) (schema : Schema) : Bool :=
  match t.principalScope, t.resourceScope with
  | .principalScope ps, .resourceScope rs => scopeSlotValid σ schema ps && scopeSlotValid σ schema rs

/-- The slot test of a scope of the link, for the variable `v`: `v == u` for `== ?s`,
    `v in u` for `in ?s` and for the `in` of `is E in ?s`; `none` without a slot or if
    the slot is unbound. -/
public def slotTest (v : Var) (σ : SlotEnv) : ScopeTemplate → Option Expr
  | .eq (.slot s) => (σ.find? s).map v.eqEntityUID
  | .mem (.slot s) | .isMem _ (.slot s) => (σ.find? s).map v.inEntityUID
  | _ => none

/-- The slot test is typed `false` in `env`. -/
public def testFF (env : TypeEnv) : Option Expr → Bool
  | some x => Merged.isFF (Merged.typeIn env x)
  | none => false

/-- `slotFF env t σ`: a slot test of the link makes the linked policy typed `false` in
    `env`. That is the principal's slot test typed `false`, or the resource's, provided
    the principal scope and the action scope of the trueified template are typed as
    booleans: the resource scope comes after them in `Policy.toExpr`, and an error
    there is not short-circuited by a `false` resource scope. It depends on the slot
    uids through their entity types only. -/
public def slotFF (env : TypeEnv) (t : Template) (σ : SlotEnv) : Bool :=
  match t.principalScope, t.resourceScope with
  | .principalScope ps, .resourceScope rs =>
    testFF env (slotTest .principal σ ps) ||
      (testFF env (slotTest .resource σ rs) &&
        Merged.isBool (Merged.typeIn env (.and ((trueifyScope ps).toExpr .principal) t.actionScope.toExpr)))

/-- The environments, in the order of `envs`, whose root result fails `checkRoot`. -/
public def failEnvsOf (p : Policy) (envs : List TypeEnv) (rs : List ResultType) : List TypeEnv :=
  ((envs.zip rs).filter fun er => !(checkRoot p er.1 er.2).isOk).map Prod.fst

/-- failEnvs: the environments in which the trueified template does not typecheck, from
    its root result in each environment (`rootTypes`). -/
public def failEnvs (t : Template) (schema : Schema) : List TypeEnv :=
  failEnvsOf (trueified default t) schema.environments
    (rootTypes (trueified default t) schema.environments)

/-- What the link check needs from the template, computed once per template:
    `checkEntities` on the trueified template, and `failEnvs`. -/
public structure TemplateInfo where
  entitiesOk : Bool
  failEnvs : List TypeEnv

public def templateInfo (t : Template) (schema : Schema) : TemplateInfo :=
  { entitiesOk := (Cedar.Validation.checkEntities schema (trueified default t).toExpr).isOk,
    failEnvs := failEnvs t schema }

/-- The link check from the template's data: the template's entities, the slot uids,
    and a slot test that makes the link typed `false` in every environment of
    `failEnvs`. -/
public def linkValidWith (info : TemplateInfo) (t : Template) (σ : SlotEnv) (schema : Schema) : Bool :=
  info.entitiesOk && slotsValid t σ schema && info.failEnvs.all (slotFF · t σ)

/-- Link validity (§9.3): the linked policy passes `validatePolicy` (`linkValid_iff`). -/
public def linkValid (t : Template) (σ : SlotEnv) (schema : Schema) : Bool :=
  linkValidWith (templateInfo t schema) t σ schema

/-- An entity id used by no enumeration member and no action of the schema: `x`
    repeated one more time than the longest of them. -/
public def freshEid (schema : Schema) : String :=
  let eids := schema.acts.toList.map (·.1.eid) ++
    schema.ets.toList.flatMap fun (_, e) => match e with
      | .enum eids => eids.toList
      | .standard _ => []
  String.ofList (List.replicate (eids.foldl (fun n s => max n s.length) 0 + 1) 'x')

/-- Returns the slot uids that `hasValidLink` substitutes for a slot: one uid of
    each declared entity type that is not an enumeration, with the eid `freshEid`;
    every member of each enumeration; every action. Each passes `slotUIDValid`. -/
public def slotCandidates (schema : Schema) : List EntityUID :=
  let fresh := freshEid schema
  schema.ets.toList.flatMap (fun (ty, e) => match e with
    | .standard _ => [({ ty, eid := fresh } : EntityUID)]
    | .enum eids => eids.toList.map fun eid => ({ ty, eid } : EntityUID)) ++
  schema.acts.toList.map (·.1)

/-- The slot environments over the candidates `cs` for the slots of the template:
    the empty one without a slot, one per candidate with one slot, one per pair of
    candidates with two. -/
public def candidateEnvs (t : Template) (cs : List EntityUID) : List SlotEnv :=
  match t.principalScope, t.resourceScope with
  | .principalScope ps, .resourceScope rs =>
    match scopeSlot ps, scopeSlot rs with
    | none, none => [Cedar.Data.Map.empty]
    | some s, none | none, some s => cs.map fun u => Cedar.Data.Map.make [(s, u)]
    | some s, some s' => cs.flatMap fun u => cs.map fun u' => Cedar.Data.Map.make [(s, u), (s', u')]

/-- `hasValidLink` from the template's data (`templateInfo`). -/
public def hasValidLinkWith (info : TemplateInfo) (t : Template) (schema : Schema) : Bool :=
  info.entitiesOk && (candidateEnvs t (slotCandidates schema)).any (linkValidWith info t · schema)

/-- The template has a valid link: some slot environment over `slotCandidates`
    passes `linkValidWith`. `templateInfo` is computed once. -/
public def hasValidLink (t : Template) (schema : Schema) : Bool :=
  hasValidLinkWith (templateInfo t schema) t schema

/-! ### The link types table (`docs/BYTECODE_DESIGN.md` §4.4, section 2) -/

/-- The slots of the template, principal first (the order of `linkRow`). -/
public def slotIds (t : Template) : List SlotID :=
  match t.principalScope, t.resourceScope with
  | .principalScope ps, .resourceScope rs => [scopeSlot ps, scopeSlot rs].filterMap id

/-- The largest number of slot candidates (`slotCandidates`) of the schema of a template with
    two slots. It bounds the `candidateEnvs` of such a template by `65535 * 65535 < 2^32 - 1`. -/
public def slotCandidatesMax : Nat := 65535

/-- Checks that the template has fewer than two slots or that the schema has at most
    `slotCandidatesMax` slot candidates. -/
public def slotCandidatesFit (t : Template) (schema : Schema) : Bool :=
  (slotIds t).length != 2 || decide ((slotCandidates schema).length ≤ slotCandidatesMax)

/-- The entity types of the uids bound to `slotIds t`; `none` if one is unbound. -/
public def slotTypes (t : Template) (σ : SlotEnv) : Option (List EntityType) :=
  (slotIds t).mapM fun s => (σ.find? s).map (·.ty)

/-- One valid uid of each entity type that has one: the first uid of each type in
    `slotCandidates` that passes `slotUIDValid`. -/
public def typeCandidates (schema : Schema) : List EntityUID :=
  ((slotCandidates schema).filter (slotUIDValid · schema)).eraseDupsBy fun a b => a.ty == b.ty

/-- `linkTypes` from the template's data: the slot types of the environments over
    `typeCandidates` that pass `linkValidWith`, in order, with duplicates. -/
public def linkTypesWith (info : TemplateInfo) (t : Template) (schema : Schema) :
    List (List EntityType) :=
  (candidateEnvs t (typeCandidates schema)).filterMap fun σ =>
    if linkValidWith info t σ schema then slotTypes t σ else none

/-- The link types of a template: a list of slot types is in it iff a link whose
    slot uids have those types passes the template and type parts of the link
    check (`linkTypes_iff`). -/
public def linkTypes (t : Template) (schema : Schema) : List (List EntityType) :=
  linkTypesWith (templateInfo t schema) t schema

/-- The link check from the table `tys` of the template: the slot uids are valid
    and their types are in `tys`. -/
public def linkTypeCheck (tys : List (List EntityType)) (t : Template) (σ : SlotEnv)
    (schema : Schema) : Bool :=
  slotsValid t σ schema && match slotTypes t σ with
    | some ts => tys.contains ts
    | none => false

end Cedarc
