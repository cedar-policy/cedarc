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
  Tests of link validity (`CedarcSpec/Exec/Template.lean`). On a small schema with
  an enumeration and two actions, for templates T1–T8 and every link of them over
  ten candidate uids (declared, undeclared, an enumeration member and a
  non-member, an action and an undeclared action):

  * `failEnvs` is the filter of the schema's environments by `typecheckPolicy` of
    the trueified template failing (`failEnvs_spec`, run);
  * `linkValid` agrees with `validatePolicy` on the linked policy
    (`linkValid_iff`, run);
  * the cases of the comparison with cedar-policy 4.16 of `docs/DESIGN.md`
    §9.3, from the Lean side: T1 linked to `Admin::"a"` is valid; T4 and T5
    linked to `Color::"green"` or `Action::"nope"` are not (cedar-policy
    accepts the links to `Action::"nope"` and rejects T1);
  * T6 has no valid link: its trueified form fails `checkEntities`;
  * `linkTypeCheck` of the table `linkTypes` agrees with `linkValid`
    (`linkTypes_iff`, run), and the table of T6 is empty.

  The comparison with cedar-policy is `cedarx/tests/templates.rs`.
-/
import Tests.Util
import CedarcSpec.Exec.Template
import CedarcSpec.Thm.Compilation.Spec
import Cedar.Spec.Template
import UnitTest.Run

namespace Tests.Template

open Cedar.Spec Cedar.Data Cedar.Validation
open UnitTest
open Tests.Util

def readA := uid "Action" "read"
def paintA := uid "Action" "paint"

/-- `Group`, `User in [Group] {age}`, `Admin {level}`, `Folder`, `Doc in [Folder] {owner}`,
    enum `Color {red, blue}`; `read` (principals `User`, `Admin`; resources `Doc`,
    `Folder`) and `paint` (`User`, `Color`). -/
def schema : Schema :=
  { ets := Map.make [
      (ety "User", stdEntry ["Group"] [("age", .required .int)]),
      (ety "Admin", stdEntry [] [("level", .required .int)]),
      (ety "Group", stdEntry [] []),
      (ety "Doc", stdEntry ["Folder"] [("owner", .required (.entity (ety "User")))]),
      (ety "Folder", stdEntry [] []),
      (ety "Color", .enum (Set.make ["red", "blue"]))],
    acts := Map.make [
      (readA, { appliesToPrincipal := Set.make [ety "User", ety "Admin"],
                appliesToResource := Set.make [ety "Doc", ety "Folder"],
                ancestors := Set.empty, context := Map.empty }),
      (paintA, { appliesToPrincipal := Set.make [ety "User"],
                 appliesToResource := Set.make [ety "Color"],
                 ancestors := Set.empty, context := Map.empty })] }

def tmpl (ps : ScopeTemplate) (as : ActionScope) (rs : ScopeTemplate) (body : Expr) : Template :=
  { effect := .permit, principalScope := .principalScope ps, actionScope := as,
    resourceScope := .resourceScope rs, condition := [{ kind := .when, body }] }

def gt (x : Expr) (a : Attr) (n : Int64) : Expr :=
  .binaryApp .less (.lit (.int n)) (.getAttr x a)

def anyA := ActionScope.actionScope .any
def rd := ActionScope.actionScope (.eq readA)
def slot := EntityUIDOrSlot.slot

def templates : List (String × Template) := [
  ("T1 principal == ?principal, read, principal.level > 1",
    tmpl (.eq (slot "?principal")) rd .any (gt (.var .principal) "level" 1)),
  ("T2 principal in ?principal, principal.age > 3",
    tmpl (.mem (slot "?principal")) anyA .any (gt (.var .principal) "age" 3)),
  ("T3 principal == ?principal, resource in ?resource, resource.owner == principal",
    tmpl (.eq (slot "?principal")) anyA (.mem (slot "?resource"))
      (.binaryApp .eq (.getAttr (.var .resource) "owner") (.var .principal))),
  ("T4 principal is User in ?principal, true",
    tmpl (.isMem (ety "User") (slot "?principal")) anyA .any (.lit (.bool true))),
  ("T5 resource == ?resource, false",
    tmpl .any anyA (.eq (slot "?resource")) (.lit (.bool false))),
  ("T6 principal == ?principal, read, true || Bogus::\"x\" == resource",
    tmpl (.eq (slot "?principal")) rd .any
      (.or (.lit (.bool true)) (.binaryApp .eq (eUid "Bogus" "x") (.var .resource)))),
  ("T7 principal in ?principal, resource in ?resource, principal.age > 3 && resource.owner == principal",
    tmpl (.mem (slot "?principal")) anyA (.mem (slot "?resource"))
      (.and (gt (.var .principal) "age" 3)
        (.binaryApp .eq (.getAttr (.var .resource) "owner") (.var .principal)))),
  ("T8 principal == ?principal, read, principal.age > 3 && false",
    tmpl (.eq (slot "?principal")) rd .any (.and (gt (.var .principal) "age" 3) (.lit (.bool false))))
]

def candidates : List EntityUID :=
  [uid "User" "u", uid "Admin" "a", uid "Group" "g", uid "Doc" "d", uid "Folder" "f",
   uid "Color" "red", uid "Color" "green", readA, uid "Action" "nope", uid "Bogus" "x"]

def slotsOf (t : Template) : List SlotID :=
  let f : ScopeTemplate → List SlotID
    | .eq (.slot id) | .mem (.slot id) | .isMem _ (.slot id) => [id]
    | _ => []
  let .principalScope ps := t.principalScope
  let .resourceScope rs := t.resourceScope
  f ps ++ f rs

/-- Every slot environment over the candidates. -/
def slotEnvs : List SlotID → List SlotEnv
  | [] => [Map.empty]
  | id :: ids => (slotEnvs ids).flatMap fun se =>
      candidates.map fun u => Map.make ((id, u) :: se.toList)

def showUID (u : EntityUID) : String := s!"{u.ty.id}::\"{u.eid}\""

def showEnv (se : SlotEnv) : String :=
  ", ".intercalate (se.toList.map fun (k, u) => s!"{k}={showUID u}")

def envKey (env : TypeEnv) : EntityType × EntityUID × EntityType :=
  (env.reqty.principal, env.reqty.action, env.reqty.resource)

/-- `validatePolicy` on the link, `none` if `link?` fails. -/
def linkedValid (t : Template) (se : SlotEnv) : Option Bool :=
  match t.link? "l" se with
  | .ok p => some (Cedarc.validatePolicy p schema).isOk
  | .error _ => none

def accepted (t : Template) (us : List (SlotID × EntityUID)) : Bool :=
  Cedarc.linkValid t (Map.make us) schema

/-- The number of valid links of each template over the candidates. Impossible links
    count as valid (`validatePolicy` accepts them). -/
def validCounts : List Nat := [6, 6, 46, 7, 7, 0, 43, 6]

def find (n : String) : Template :=
  match templates.find? (·.1.startsWith n) with
  | some (_, t) => t
  | none => tmpl .any anyA .any (.lit (.bool true))

def tests : List (TestSuite IO) := [
  suite "templates: failEnvs ≡ typecheckPolicy filter" (templates.map fun (n, t) =>
    test n ⟨fun _ =>
      checkEq ((Cedarc.failEnvs t schema).map envKey)
        ((schema.environments.filter fun env =>
          !(typecheckPolicy (Cedarc.trueified default t) env).isOk).map envKey)⟩),
  suite "templates: linkValid ≡ validatePolicy on every link" ((templates.zip validCounts).map
    fun ((n, t), k) => test n ⟨fun _ => do
      let ses := slotEnvs (slotsOf t)
      let bad := ses.filter fun se => some (Cedarc.linkValid t se schema) != linkedValid t se
      let valid := (ses.filter fun se => Cedarc.linkValid t se schema).length
      IO.println s!"  {n.takeWhile (· != ' ')}: {valid} valid links of {ses.length}"
      checkEq (bad.map showEnv, valid) ([], k)⟩),
  suite "templates: the cases compared with cedar-policy 4.16" [
    test "T1 linked to Admin::\"a\" is valid" ⟨fun _ =>
      checkEq (accepted (find "T1") [("?principal", uid "Admin" "a")]) true⟩,
    test "T1's failEnvs are the User/read environments" ⟨fun _ =>
      checkEq ((Cedarc.failEnvs (find "T1") schema).map envKey)
        [(ety "User", readA, ety "Doc"), (ety "User", readA, ety "Folder")]⟩,
    test "T4 linked to Color::\"green\" is invalid" ⟨fun _ =>
      checkEq (accepted (find "T4") [("?principal", uid "Color" "green")]) false⟩,
    test "T4 linked to Action::\"nope\" is invalid" ⟨fun _ =>
      checkEq (accepted (find "T4") [("?principal", uid "Action" "nope")]) false⟩,
    test "T5 linked to Color::\"green\" is invalid" ⟨fun _ =>
      checkEq (accepted (find "T5") [("?resource", uid "Color" "green")]) false⟩,
    test "T5 linked to Action::\"nope\" is invalid" ⟨fun _ =>
      checkEq (accepted (find "T5") [("?resource", uid "Action" "nope")]) false⟩,
    test "T5 linked to Color::\"red\" is valid (impossible, accepted)" ⟨fun _ =>
      checkEq (accepted (find "T5") [("?resource", uid "Color" "red")]) true⟩,
    test "T6's trueified form fails checkEntities" ⟨fun _ =>
      checkEq (Cedarc.templateInfo (find "T6") schema).entitiesOk false⟩
  ],
  -- `action in []` does not typecheck (`emptySetErr`), and comes before the resource
  -- scope: a resource slot test typed `false` in every environment (`Group::"g"`)
  -- does not make the link valid. `slotFF` checks the scopes in front of it.
  suite "templates: a resource slot test behind a failing action scope" [
    test "T9 resource == ?resource, action in [], linked to Group::\"g\"" ⟨fun _ =>
      let t := tmpl .any (.actionInAny []) (.eq (slot "?resource")) (.lit (.bool true))
      let se : SlotEnv := Map.make [("?resource", uid "Group" "g")]
      checkEq (Cedarc.linkValid t se schema, linkedValid t se) (false, some false)⟩
  ],
  suite "templates: linkTypeCheck of linkTypes ≡ linkValid on every link"
    (templates.map fun (n, t) => test n ⟨fun _ =>
      let tys := Cedarc.linkTypes t schema
      let bad := (slotEnvs (slotsOf t)).filter fun se =>
        Cedarc.linkTypeCheck tys t se schema != Cedarc.linkValid t se schema
      checkEq (bad.map showEnv, n.startsWith "T6" == tys.isEmpty) ([], true)⟩)
]

end Tests.Template
