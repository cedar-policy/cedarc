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
  cedarx-template-check — check link validity (`CedarcSpec/Exec/Template.lean`)
  against `validatePolicy` on the linked policies.

      cedarx-template-check <input.pb>...
      cedarx-template-check --templates <vr.pb> <ps.pb> [<uid>...]

  In the first form each `input.pb` is a protobuf `ValidationRequest`, as
  `cedarx/tests/templates.rs` writes them from the fixtures and the bench tasks.
  From each static policy whose principal or resource scope is `==`, `in` or
  `is … in` a uid, it makes templates by replacing that uid by a slot (each scope
  alone, and both if the schema has at most 40 candidates). The candidates are one
  uid per entity type (for an enumeration, its first member and a non-member), every
  action, and one uid of an undeclared type.

  In the second form the schema is that of the `ValidationRequest` `vr.pb`, the
  templates those of the protobuf `PolicySet` `ps.pb`, and the candidates the uids
  given, written `A::B::"eid"` (with `\"` and `\\` escaped), or those of the first
  form if none is given. It also prints, per template,
  `template <id> entitiesOk=<b> failEnvs=<n>`, and per link
  `link <id> <slot>=<uid>... uidsValid=<b> validate=<b> validatePolicy=<b> accepted=<b>`,
  where `validate` is Cedar's `validate [link]` and `accepted` is `linkValid`.

  For each template it checks `failEnvs` against the filter of the environments by
  `typecheckPolicy` failing on the trueified template, and for each link over the
  candidates `linkValid` against `validatePolicy` on the result of `Template.link?`.
  Prints one line per case and
  `summary <cases> <templates> <nonempty-failEnvs> <no-valid-link> <links> <valid> <mismatches>`;
  exits with 1 on a mismatch.
-/
import CedarcSpec.Exec.Template
import CedarcSpec.Thm.Compilation.Spec
import CedarProto
import Cedar.Spec.Template

open Cedar.Spec Cedar.Data Cedar.Validation

/-! ### Templates from static policies -/

def toTpl (slot : SlotID) (s : Scope) (yes : Bool) : ScopeTemplate :=
  match s, yes with
  | .eq _, true => .eq (.slot slot)
  | .mem _, true => .mem (.slot slot)
  | .isMem e _, true => .isMem e (.slot slot)
  | .any, _ => .any
  | .eq u, _ => .eq (.entityUID u)
  | .mem u, _ => .mem (.entityUID u)
  | .is e, _ => .is e
  | .isMem e u, _ => .isMem e (.entityUID u)

def slottable : Scope → Bool
  | .eq _ | .mem _ | .isMem _ _ => true
  | _ => false

def templateOf (p : Policy) (sp sr : Bool) : Template :=
  let .principalScope ps := p.principalScope
  let .resourceScope rs := p.resourceScope
  { effect := p.effect, principalScope := .principalScope (toTpl "?principal" ps sp),
    actionScope := p.actionScope, resourceScope := .resourceScope (toTpl "?resource" rs sr),
    condition := p.condition }

/-- One uid per entity type (an enumeration: its first member, and a non-member), the
    actions, and an undeclared type. -/
def schemaCandidates (schema : Schema) : List EntityUID :=
  (schema.ets.toList.flatMap fun (ty, e) => match e with
    | .enum eids => (match eids.toList with
        | m :: _ => [{ ty, eid := m }]
        | [] => []) ++ [{ ty, eid := "not-a-member-zz" }]
    | .standard _ => [{ ty, eid := "x" }]) ++
  schema.acts.keys.toList ++ [{ ty := { id := "UndeclaredZz", path := [] }, eid := "x" }]

def slotsOf (t : Template) : List SlotID :=
  let f : ScopeTemplate → List SlotID
    | .eq (.slot id) | .mem (.slot id) | .isMem _ (.slot id) => [id]
    | _ => []
  let .principalScope ps := t.principalScope
  let .resourceScope rs := t.resourceScope
  f ps ++ f rs

/-- Every slot environment of the slots over the candidates. -/
def slotEnvs (cands : List EntityUID) : List SlotID → List SlotEnv
  | [] => [Map.empty]
  | id :: ids => (slotEnvs cands ids).flatMap fun se =>
      cands.map fun u => Map.make ((id, u) :: se.toList)

/-! ### Uids in Cedar syntax -/

def escape (s : String) : String :=
  s.foldl (fun acc c => if c == '"' then acc ++ "\\\"" else if c == '\\' then acc ++ "\\\\" else acc.push c) ""

def showUID (u : EntityUID) : String :=
  "::".intercalate (u.ty.path ++ [u.ty.id]) ++ "::\"" ++ escape u.eid ++ "\""

/-- Parse `A::B::"eid"`. -/
def parseUID (s : String) : Option EntityUID := do
  let cs := s.toList
  let i ← cs.findIdx? (· == '"')
  let ty := String.ofList (cs.take i)
  guard (ty.endsWith "::")
  let names := ((ty.dropEnd 2).toString.splitOn "::")
  let id ← names.getLast?
  let rec unesc : List Char → Option (List Char)
    | ['"'] => some []
    | '\\' :: c :: rest => (c :: ·) <$> unesc rest
    | '"' :: _ => none
    | c :: rest => (c :: ·) <$> unesc rest
    | [] => none
  let eid ← unesc (cs.drop (i + 1))
  some { ty := { id, path := names.dropLast }, eid := String.ofList eid }

/-! ### The checks -/

def envKey (env : TypeEnv) : EntityType × EntityUID × EntityType :=
  (env.reqty.principal, env.reqty.action, env.reqty.resource)

structure Counts where
  templates : Nat := 0
  nonempty : Nat := 0
  noValid : Nat := 0
  links : Nat := 0
  valid : Nat := 0
  bad : Nat := 0

def Counts.add (a b : Counts) : Counts :=
  { templates := a.templates + b.templates, nonempty := a.nonempty + b.nonempty,
    noValid := a.noValid + b.noValid, links := a.links + b.links, valid := a.valid + b.valid,
    bad := a.bad + b.bad }

/-- Check one template on every link over the candidates; print the lines of the
    `--templates` form if `verbose`. -/
def checkTemplate (name : String) (schema : Schema) (cands : List EntityUID) (t : Template)
    (verbose : Bool) : IO Counts := do
  let info := Cedarc.templateInfo t schema
  let spec := (schema.environments.filter fun env =>
    !(typecheckPolicy (Cedarc.trueified default t) env).isOk).map envKey
  let mut c : Counts := { templates := 1, nonempty := if info.failEnvs.isEmpty then 0 else 1 }
  if info.failEnvs.map envKey != spec then
    c := { c with bad := c.bad + 1 }
    IO.println s!"MISMATCH {name}: failEnvs {info.failEnvs.length}, typecheckPolicy filter {spec.length}"
  if verbose then
    IO.println s!"template {name} entitiesOk={info.entitiesOk} failEnvs={info.failEnvs.length}"
  let mut anyValid := false
  for se in slotEnvs cands (slotsOf t) do
    let acc := Cedarc.linkValidWith info t se schema
    let (vp, v) := match t.link? "l" se with
      | .ok p => (some (Cedarc.validatePolicy p schema).isOk, (validate [p] schema).isOk)
      | .error _ => (none, false)
    let slots := " ".intercalate (se.toList.map fun (k, u) => s!"{k}={showUID u}")
    c := { c with links := c.links + 1 }
    if acc then
      c := { c with valid := c.valid + 1 }
      anyValid := true
    if some acc != vp || acc != Cedarc.linkValid t se schema then
      c := { c with bad := c.bad + 1 }
      IO.println s!"MISMATCH {name} {slots}: accepted {acc}, validatePolicy {vp}"
    if verbose then
      IO.println s!"link {name} {slots} uidsValid={Cedarc.slotsValid t se schema} validate={v} validatePolicy={vp.getD false} accepted={acc}"
  if !anyValid then c := { c with noValid := 1 }
  return c

def decodeVR (f : String) : IO (Option Proto.ValidationRequest) := do
  let bytes ← IO.FS.readBinFile f
  match (Proto.Message.interpret? bytes : Except String Proto.ValidationRequest) with
  | .ok v => return some v
  | .error e => IO.eprintln s!"cedarx-template-check: {f}: {e}"; return none

def summary (cases : Nat) (c : Counts) : IO UInt32 := do
  IO.println s!"summary {cases} {c.templates} {c.nonempty} {c.noValid} {c.links} {c.valid} {c.bad}"
  return (if c.bad == 0 then 0 else 1)

def benchMode (files : List String) : IO UInt32 := do
  let mut total : Counts := {}
  for f in files do
    let some v ← decodeVR f | return 1
    let schema := v.schema
    let cands := schemaCandidates schema
    let mut c : Counts := {}
    for p in v.policies do
      let .principalScope sp := p.principalScope
      let .resourceScope sr := p.resourceScope
      let choices := (if slottable sp then [(true, false)] else []) ++
        (if slottable sr then [(false, true)] else []) ++
        (if slottable sp && slottable sr && cands.length ≤ 40 then [(true, true)] else [])
      for (a, b) in choices do
        c := c.add (← checkTemplate s!"{p.id}/{a}/{b}" schema cands (templateOf p a b) false)
    IO.println s!"case {f} templates={c.templates} nonempty-failEnvs={c.nonempty} no-valid-link={c.noValid} links={c.links} valid={c.valid} mismatches={c.bad}"
    total := total.add c
  summary files.length total

def templatesMode (vr ps : String) (uids : List String) : IO UInt32 := do
  let some v ← decodeVR vr | return 1
  let bytes ← IO.FS.readBinFile ps
  let pset ← match (Proto.Message.interpret? bytes : Except String Proto.PolicySet) with
    | .ok s => pure s
    | .error e => IO.eprintln s!"cedarx-template-check: {ps}: {e}"; return 1
  let mut cands := []
  for s in uids do
    match parseUID s with
    | some u => cands := cands ++ [u]
    | none => IO.eprintln s!"cedarx-template-check: not a uid: {s}"; return 1
  if cands.isEmpty then cands := schemaCandidates v.schema
  let mut c : Counts := {}
  let ts : Array Proto.Template := pset.templates
  for pt in ts do
    let (id, t) := Proto.Template.toIdAndTemplate pt
    c := c.add (← checkTemplate id v.schema cands t true)
  summary 1 c

def main (args : List String) : IO UInt32 := do
  match args with
  | "--templates" :: vr :: ps :: uids => templatesMode vr ps uids
  | [] | "--templates" :: _ =>
    IO.eprintln "usage: cedarx-template-check <input.pb>... | --templates <vr.pb> <ps.pb> [<uid>...]"
    return 1
  | files => benchMode files
