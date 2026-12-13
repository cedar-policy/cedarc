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
  Cedarc — extended end-to-end coverage: extension functions
  (datetime/duration/decimal), nested sets/records, transitive hierarchy,
  context, `unless`/`extHasAttr`, and more authorization scenarios. Every case
  typechecks under a request environment its request and entities conform to,
  and checks compile+run agrees with the Cedar reference spec.
-/

import Tests.Differential
import Tests.Util
import Cedar.Spec
import UnitTest.Run

namespace Tests.ExtAndMore

open Cedar.Spec
open Cedar.Data
open Cedarx Cedarc
open UnitTest
open Tests.Util

def dt (s : String) : Expr := .call .datetime [eStr s]
def dur (s : String) : Expr := .call .duration [eStr s]
def dec (s : String) : Expr := .call .decimal [eStr s]

-- A 3-level group hierarchy for transitive `in`: superadmins ⊃ admins ⊃ alice.

def superadmins : EntityUID := uid "Group" "superadmins"
def admins : EntityUID := uid "Group" "admins"
def alice : EntityUID := uid "User" "alice"
def readAct : EntityUID := uid "Action" "read"
def doc : EntityUID := uid "Doc" "d"

/-- `Action::"read"` is listed because the schemas below declare it and
    `entitiesMatchEnvironment` requires every declared action to exist. -/
def hierEntities : Entities := Map.make [
  entity "User" "alice" [admins, superadmins] [("dept", .prim (.string "eng"))] [],
  entity "Group" "admins" [superadmins] [] [],
  entity "Group" "superadmins" [] [] [],
  entity "Doc" "d" [] [
    ("tags", .set (Set.make [.prim (.string "x"), .prim (.string "y")])),
    ("meta", .record (Map.make [("v", .prim (.int 1))])),
    ("owner", .prim (.entityUID alice))
  ] [],
  entity "Action" "read" [] [] []
]

open Cedar.Validation in
def hierEts : List (String × EntitySchemaEntry) := [
  ("User", stdEntry ["Group"] [("dept", .required .string)]),
  ("Group", stdEntry ["Group"] []),
  ("Doc", stdEntry [] [("tags", .required (.set .string)),
                       ("meta", .required (.record (Map.make [("v", .required .int)]))),
                       ("owner", .required (.entity (ety "User")))])
]

open Cedar.Validation in
/-- `User` reads a `Doc` over `hierEts`, with context type `ctx`. -/
def hierEnvWith (ctx : List (Attr × QualifiedType)) : TypeEnv :=
  mkEnv hierEts [readAct] "User" readAct "Doc" ctx

/-- Environment for `req` / `reqNoMfa`. -/
def hierEnv : Cedar.Validation.TypeEnv :=
  hierEnvWith [("mfa", .required (.bool .anyBool)), ("count", .required .int)]

def req : Request := mkRequest alice readAct doc [
  ("mfa", .prim (.bool true)),
  ("count", .prim (.int 3))
]

/-- Two entity types that Cedar's `toString` prints identically (`A::B`). -/
def flatAB : EntityType := { id := "A::B", path := [] }
def nsAB : EntityType := { id := "B", path := ["A"] }
def uidAB (t : EntityType) : Expr := .lit (.entityUID { ty := t, eid := "x" })

open Cedar.Validation in
/-- `hierEnv` plus the two `A::B` types. -/
def nameEnv : TypeEnv :=
  { hierEnv with ets := Map.make (hierEnv.ets.toList ++ [(flatAB, stdEntry [] []), (nsAB, stdEntry [] [])]) }

private def exprCase (name : String) (e : Expr) (r : Request := req) (es : Entities := hierEntities)
    (env : Cedar.Validation.TypeEnv := hierEnv) : TestCase IO :=
  test name ⟨fun _ => checkEq (Tests.Differential.packedAgreesWithSpec env e r es) true⟩

def extTests : TestSuite IO :=
  suite "extensions ≡ Cedar.Spec.evaluate" [
    exprCase "datetime offset by duration"
      (.binaryApp .eq (.call .offset [dt "2024-01-01", dur "1d"]) (dt "2024-01-02")),
    exprCase "datetime less"
      (.binaryApp .less (dt "2024-01-01") (dt "2024-01-02")),
    exprCase "datetime lessEq equal"
      (.binaryApp .lessEq (dt "2024-01-01") (dt "2024-01-01")),
    exprCase "durationSince"
      (.binaryApp .eq (.call .durationSince [dt "2024-01-02", dt "2024-01-01"]) (dur "1d")),
    exprCase "duration less"
      (.binaryApp .less (dur "1h") (dur "2h")),
    exprCase "decimal lessThan"
      (.call .lessThan [dec "1.5", dec "2.5"]),
    exprCase "decimal greaterThanOrEqual"
      (.call .greaterThanOrEqual [dec "2.5", dec "2.5"]),
    exprCase "decimal equal via eq"
      (.binaryApp .eq (dec "1.50") (dec "1.5"))
  ]

/-- 2024-01-01T12:00:00Z, and a 2023 expiry, as context values. -/
def ctxNow : Value := .ext (.datetime { val := 1704110400000 })
def ctxExpiry : Value := .ext (.datetime { val := 1700000000000 })
def ctxGrace : Value := .ext (.duration { val := 3600000 })
def reqDt : Request := mkRequest alice readAct doc [
  ("now", ctxNow), ("expires", ctxExpiry), ("grace", ctxGrace)
]
def ctxAttr (a : String) : Expr := .getAttr (.var .context) a
/-- Environment for `reqDt` and the other datetime-context requests. -/
def dtEnv : Cedar.Validation.TypeEnv :=
  hierEnvWith [("now", .required (.ext .datetime)), ("expires", .required (.ext .datetime)),
               ("grace", .required (.ext .duration))]
/-- Near the bottom of the `Int64` range: in range itself, but its `toDate`
    underflows. -/
def nearMin : Expr := .call .offset [dt "1970-01-01", dur "-106751991167d1ms"]

-- Each `to*` conversion, with negative inputs (truncating division, pre-1970 `toTime`/`toDate`),
-- the `toDate` overflow, `toMilliseconds` inside control flow, and datetimes from the context.
def datetimeExprs : List (String × Expr) := [
  ("toMilliseconds",            .call .toMilliseconds [dur "1d2h3m4s5ms"]),
  ("toSeconds",                 .call .toSeconds [dur "1d2h3m4s5ms"]),
  ("toMinutes",                 .call .toMinutes [dur "1d2h3m4s5ms"]),
  ("toHours",                   .call .toHours [dur "1d2h3m4s5ms"]),
  ("toDays",                    .call .toDays [dur "3d23h59m59s999ms"]),
  ("toSeconds negative truncates", .call .toSeconds [dur "-1h30m1ms"]),
  ("toMinutes negative",        .call .toMinutes [dur "-59s999ms"]),
  ("toHours negative",          .call .toHours [dur "-1d1h1ms"]),
  ("toDays negative",           .call .toDays [dur "-1d23h"]),
  ("toTime",                    .call .toTime [dt "2024-03-15T13:45:30.250Z"]),
  ("toTime midnight",           .call .toTime [dt "2024-03-15"]),
  ("toTime pre-1970",           .call .toTime [dt "1969-12-31T23:00:00Z"]),
  ("toTime pre-1970 midnight",  .call .toTime [dt "1969-12-31"]),
  ("toDate",                    .call .toDate [dt "2024-03-15T13:45:30.250Z"]),
  ("toDate midnight",           .call .toDate [dt "2024-03-15"]),
  ("toDate pre-1970",           .call .toDate [dt "1969-12-31T23:00:00Z"]),
  ("toDate pre-1970 midnight",  .call .toDate [dt "1969-12-31"]),
  ("toDate underflow → extensionError", .call .toDate [nearMin]),
  ("toTime near Int64 min",     .call .toTime [nearMin]),
  ("toDate eq datetime",
    .binaryApp .eq (.call .toDate [dt "2024-03-15T23:59:59.999Z"]) (dt "2024-03-15")),
  ("toTime eq duration",
    .binaryApp .eq (.call .toTime [dt "2024-03-15T01:02:03Z"]) (dur "1h2m3s")),
  ("offset then toDate",
    .call .toDate [.call .offset [dt "2024-02-28T20:00:00Z", dur "6h"]]),
  ("offset overflow → extensionError",
    .call .offset [nearMin, dur "-1d"]),
  ("durationSince then toHours",
    .call .toHours [.call .durationSince [dt "2024-01-02T06:00:00Z", dt "2024-01-01"]]),
  ("toMilliseconds inside ite",
    .ite (.binaryApp .eq (.call .toMilliseconds [dur "1s"]) (eInt 1000))
         (.call .toSeconds [dur "90s"]) (eInt 0)),
  ("toMilliseconds inside and",
    .and (.binaryApp .less (.call .toMilliseconds [dur "1s"]) (eInt 1001))
         (.binaryApp .eq (.call .toMilliseconds [dur "2s"]) (eInt 2000))),
  ("context toTime business hours",
    .and (.binaryApp .lessEq (dur "9h") (.call .toTime [ctxAttr "now"]))
         (.binaryApp .less (.call .toTime [ctxAttr "now"]) (dur "17h"))),
  ("context toDate",
    .binaryApp .eq (.call .toDate [ctxAttr "now"]) (dt "2024-01-01")),
  ("context expiry plus grace",
    .binaryApp .less (.call .offset [ctxAttr "expires", ctxAttr "grace"]) (ctxAttr "now")),
  ("context duration toMinutes",
    .call .toMinutes [ctxAttr "grace"])
]

def datetimeTests : TestSuite IO :=
  suite "datetime/duration conversions ≡ spec" <|
    datetimeExprs.map fun (n, e) => exprCase n e reqDt hierEntities dtEnv

def ip (s : String) : Expr := .call .ip [eStr s]
def ipVal (s : String) : Value :=
  match Cedar.Spec.Ext.IPAddr.ip s with
  | some v => .ext (.ipaddr v)
  | none => .prim (.bool false)

def ipEntities : Entities := Map.make [
  entity "User" "alice" [] [("home", ipVal "192.168.1.7"),
    ("nets", .set (Set.make [ipVal "10.0.0.0/8", ipVal "fe80::/10"]))] [("tagip", ipVal "::1")],
  entity "Action" "read" [] [] []
]
def reqIp : Request := mkRequest alice readAct doc [("src", ipVal "10.1.2.3"), ("src6", ipVal "2001:db8::42")]

/-- The schema declares the one action `read`, so it has one environment, and
    `ipEntities` holds the action entity. `Doc` is declared for the request's
    resource type; no `Doc` entity is in the store. -/
def ipEnv : Cedar.Validation.TypeEnv :=
  mkEnv [("User", stdEntry [] [("home", .required (.ext .ipAddr)),
                               ("nets", .required (.set (.ext .ipAddr)))] (some (.ext .ipAddr))),
         ("Doc", stdEntry [] [])]
    [readAct] "User" readAct "Doc" [("src", .required (.ext .ipAddr)), ("src6", .required (.ext .ipAddr))]

-- The five predicates on IPv4 and IPv6 (prefixes on both sides of the 64-bit word, `/0`, full
-- width), equality (`/32` equals no prefix), mixed-version `isInRange`, IPs in sets, records, the
-- context and the store.
def ipExprs : List (String × Expr) := [
  ("ip literal v4",                 ip "192.168.0.1"),
  ("ip literal v6 prefix",          ip "2001:db8::/32"),
  ("isIpv4 v4",                     .call .isIpv4 [ip "10.0.0.1"]),
  ("isIpv4 v6",                     .call .isIpv4 [ip "::1"]),
  ("isIpv6 v6",                     .call .isIpv6 [ip "fe80::1"]),
  ("isLoopback 127.0.0.1",          .call .isLoopback [ip "127.0.0.1"]),
  ("isLoopback 127.255.255.255",    .call .isLoopback [ip "127.255.255.255"]),
  ("isLoopback 128.0.0.1",          .call .isLoopback [ip "128.0.0.1"]),
  ("isLoopback 127.0.0.0/7",        .call .isLoopback [ip "127.0.0.0/7"]),
  ("isLoopback ::1",                .call .isLoopback [ip "::1"]),
  ("isLoopback ::2",                .call .isLoopback [ip "::2"]),
  ("isLoopback ::1/127",            .call .isLoopback [ip "::1/127"]),
  ("isMulticast 224.0.0.1",         .call .isMulticast [ip "224.0.0.1"]),
  ("isMulticast 239.255.255.255",   .call .isMulticast [ip "239.255.255.255"]),
  ("isMulticast 240.0.0.0",         .call .isMulticast [ip "240.0.0.0"]),
  ("isMulticast ff02::1",           .call .isMulticast [ip "ff02::1"]),
  ("isMulticast fe00::1",           .call .isMulticast [ip "fe00::1"]),
  ("inRange v4 /24 in /16",         .call .isInRange [ip "10.0.1.0/24", ip "10.0.0.0/16"]),
  ("inRange v4 /16 in /24",         .call .isInRange [ip "10.0.0.0/16", ip "10.0.1.0/24"]),
  ("inRange v4 in /0",              .call .isInRange [ip "8.8.8.8", ip "0.0.0.0/0"]),
  ("inRange v4 /0 in /1",           .call .isInRange [ip "0.0.0.0/0", ip "0.0.0.0/1"]),
  ("inRange v4 host in itself",     .call .isInRange [ip "10.0.0.1", ip "10.0.0.1/32"]),
  ("inRange v4 unaligned net",      .call .isInRange [ip "10.0.0.200", ip "10.0.0.130/25"]),
  ("inRange v4 below net",          .call .isInRange [ip "10.0.0.127", ip "10.0.0.130/25"]),
  ("inRange v6 /64",                .call .isInRange [ip "2001:db8::1", ip "2001:db8::/64"]),
  ("inRange v6 /65 miss",           .call .isInRange [ip "2001:db8::8000:0:0:1", ip "2001:db8::/65"]),
  ("inRange v6 /63 hit",            .call .isInRange [ip "2001:db8:0:1::1", ip "2001:db8::/63"]),
  ("inRange v6 /63 miss",           .call .isInRange [ip "2001:db8:0:2::1", ip "2001:db8::/63"]),
  ("inRange v6 in ::/0",            .call .isInRange [ip "ffff::1", ip "::/0"]),
  ("inRange v6 /1",                 .call .isInRange [ip "8000::", ip "::/1"]),
  ("inRange v6 /128 self",          .call .isInRange [ip "::5/128", ip "::5"]),
  ("inRange mixed versions",        .call .isInRange [ip "10.0.0.1", ip "::/0"]),
  ("ip eq /32 and no prefix",       .binaryApp .eq (ip "10.0.0.1/32") (ip "10.0.0.1")),
  ("ip eq different prefix",        .binaryApp .eq (ip "10.0.0.0/8") (ip "10.0.0.0/9")),
  ("ip eq v4 vs v6",                .binaryApp .eq (ip "0.0.0.1") (ip "::1")),
  ("ip set dedup",                  .set [ip "10.0.0.1", ip "10.0.0.1/32", ip "::1"]),
  ("ip set contains",               .binaryApp .contains (.set [ip "10.0.0.1", ip "::1"]) (ip "::1")),
  ("ip record",                     .record [("a", ip "1.2.3.4"), ("b", ip "::/0")]),
  ("context ip in range",           .call .isInRange [ctxAttr "src", ip "10.0.0.0/8"]),
  ("context ip v6",                 .call .isIpv6 [ctxAttr "src6"]),
  ("context ip eq",                 .binaryApp .eq (ctxAttr "src6") (ip "2001:0db8::0042")),
  ("entity ip attr",                .getAttr (eUid "User" "alice") "home"),
  ("entity ip attr in range",       .call .isInRange [.getAttr (eUid "User" "alice") "home", ip "192.168.0.0/16"]),
  ("entity ip set attr",            .getAttr (eUid "User" "alice") "nets"),
  ("entity ip tag loopback",
    .and (.binaryApp .hasTag (eUid "User" "alice") (eStr "tagip"))
         (.call .isLoopback [.binaryApp .getTag (eUid "User" "alice") (eStr "tagip")])),
  ("ite over ip",                   .ite (.call .isIpv4 [ctxAttr "src"]) (ip "1.1.1.1") (ip "::"))
]

def ipTests : TestSuite IO :=
  suite "ip addresses ≡ spec" <|
    ipExprs.map fun (n, e) => exprCase n e reqIp ipEntities ipEnv

def moreTests : TestSuite IO :=
  suite "composites / hierarchy / context ≡ spec" [
    -- transitive in: alice in superadmins (two hops)
    exprCase "transitive in"
      (.binaryApp .mem (.var .principal) (eUid "Group" "superadmins")),
    exprCase "in via set, deep"
      (.binaryApp .mem (.var .principal) (.set [eUid "Group" "nope", eUid "Group" "superadmins"])),
    -- nested set/record attribute access
    exprCase "entity set attr contains"
      (.binaryApp .contains (.getAttr (.var .resource) "tags") (eStr "x")),
    exprCase "entity record attr getAttr"
      (.getAttr (.getAttr (.var .resource) "meta") "v"),
    exprCase "nested set literal eq"
      (.binaryApp .eq
        (.set [.set [eInt 1], .set [eInt 2]])
        (.set [.set [eInt 2], .set [eInt 1]])),   -- Set.make canonicalizes order
    exprCase "nested record literal"
      (.getAttr (.record [("a", .record [("b", eInt 7)])]) "a"),
    -- set dedup: Cedar sets are duplicate-free
    exprCase "set dedup eq"
      (.binaryApp .eq (.set [eInt 1, eInt 1]) (.set [eInt 1])),
    exprCase "set dedup isEmpty false"
      (.unaryApp .isEmpty (.set [eInt 1, eInt 1])),
    -- context
    exprCase "context getAttr bool"
      (.getAttr (.var .context) "mfa"),
    exprCase "context getAttr int compare"
      (.binaryApp .less (.getAttr (.var .context) "count") (eInt 10)),
    exprCase "context hasAttr"
      (.hasAttr (.var .context) "mfa"),
    -- `context.absent` is ill-typed; the absent attribute is observed with `has`
    exprCase "context missing attr → has false"
      (.hasAttr (.var .context) "absent"),
    exprCase "missing entity attr → entityDoesNotExist"
      (.getAttr (eUid "User" "nobody") "dept"),
    -- extHasAttr chained existence
    exprCase "extHasAttr present chain"
      (.extHasAttr (.var .resource) "meta" ["v"]),
    exprCase "extHasAttr broken chain"
      (.extHasAttr (.var .resource) "meta" ["missing"]),
    -- regression: a duplicate key in a record literal keeps the first binding (`Map.make`)
    exprCase "record literal duplicate key eq"
      (.binaryApp .eq (.record [("a", eInt 1), ("a", eInt 2)]) (.record [("a", eInt 1)])),
    exprCase "record literal duplicate key getAttr"
      (.getAttr (.record [("a", eInt 1), ("a", eInt 2)]) "a"),
    -- regression: the chain continues through an entity-valued store attribute
    exprCase "extHasAttr through entity attr"
      (.extHasAttr (.var .resource) "owner" ["dept"]),
    -- regression: entity types that Cedar's `toString` prints identically
    exprCase "uid eq: A::B vs namespaced A::B" (.binaryApp .eq (uidAB flatAB) (uidAB nsAB)) req hierEntities nameEnv,
    exprCase "uid eq: same namespaced type" (.binaryApp .eq (uidAB nsAB) (uidAB nsAB)) req hierEntities nameEnv,
    exprCase "is: flat A::B is not namespaced A::B" (.unaryApp (.is nsAB) (uidAB flatAB)) req hierEntities nameEnv,
    exprCase "is: namespaced A::B" (.unaryApp (.is nsAB) (uidAB nsAB)) req hierEntities nameEnv,
    -- is / isMem style
    exprCase "is type true"  (.unaryApp (.is (ety "User")) (.var .principal)),
    exprCase "is type false" (.unaryApp (.is (ety "Doc")) (.var .principal)),
    -- string ops
    exprCase "string eq via attr"
      (.binaryApp .eq (.getAttr (.var .principal) "dept") (eStr "eng")),
    -- sub (via neg + add is spec's path; sub is a direct binop)
    exprCase "sub"
      (.binaryApp .eq (.binaryApp .sub (eInt 10) (eInt 3)) (eInt 7)),
    -- deeply-nested boolean short circuit that would error on the right
    exprCase "and chain short-circuit"
      (.and (.and (eBool true) (eBool false)) (.getAttr (eInt 1) "boom"))
  ]

def permitAdmins : Policy := {
  id := "permit-admins", effect := .permit,
  principalScope := .principalScope (.mem admins),   -- principal in Group::"admins"
  actionScope := .actionScope (.eq readAct),
  resourceScope := .resourceScope .any,
  condition := []
}

def permitMfa : Policy := {
  id := "permit-mfa", effect := .permit,
  principalScope := .principalScope .any,
  actionScope := .actionScope .any,
  resourceScope := .resourceScope .any,
  condition := [{ kind := .when, body := .getAttr (.var .context) "mfa" }]
}

def forbidNoMfa : Policy := {
  id := "forbid-no-mfa", effect := .forbid,
  principalScope := .principalScope .any,
  actionScope := .actionScope .any,
  resourceScope := .resourceScope .any,
  condition := [{ kind := .unless, body := .getAttr (.var .context) "mfa" }]
}

private def authCase (name : String) (r : Request) (es : Entities) (ps : Policies)
    (env : Cedar.Validation.TypeEnv := hierEnv) : TestCase IO :=
  test name ⟨fun _ => checkEq (Tests.Differential.packedDecisionAgrees env r es ps) true⟩

def reqNoMfa : Request := mkRequest alice readAct doc [("mfa", .prim (.bool false)), ("count", .prim (.int 3))]

def authTests : TestSuite IO :=
  suite "authorization scenarios ≡ spec" [
    authCase "in-admins permit → allow" req hierEntities [permitAdmins],
    authCase "mfa when-clause → allow" req hierEntities [permitMfa],
    authCase "mfa false → deny" reqNoMfa hierEntities [permitMfa],
    authCase "forbid unless-mfa, mfa true → allow" req hierEntities [permitAdmins, forbidNoMfa],
    authCase "forbid unless-mfa, mfa false → deny" reqNoMfa hierEntities [permitAdmins, forbidNoMfa],
    authCase "multiple permits, one matches" req hierEntities [permitAdmins, permitMfa],
    authCase "all policies combined, mfa false" reqNoMfa hierEntities [permitAdmins, permitMfa, forbidNoMfa]
  ]

/-- Permit during business hours, forbid if the (graced) expiry has passed. -/
def businessHours : Expr :=
  .and (.binaryApp .lessEq (dur "9h") (.call .toTime [ctxAttr "now"]))
       (.binaryApp .less (.call .toTime [ctxAttr "now"]) (dur "17h"))

def expired : Expr :=
  .binaryApp .less (.call .offset [ctxAttr "expires", ctxAttr "grace"]) (ctxAttr "now")

def permitBusinessHours : Policy := {
  id := "permit-business-hours", effect := .permit,
  principalScope := .principalScope .any,
  actionScope := .actionScope .any,
  resourceScope := .resourceScope .any,
  condition := [{ kind := .when, body := businessHours }]
}

def forbidExpired : Policy := {
  id := "forbid-expired", effect := .forbid,
  principalScope := .principalScope .any,
  actionScope := .actionScope .any,
  resourceScope := .resourceScope .any,
  condition := [{ kind := .when, body := expired }]
}

def reqNight : Request := mkRequest alice readAct doc [
  ("now", .ext (.datetime { val := 1704067200000 + 22 * 3600000 })),
  ("expires", ctxExpiry), ("grace", ctxGrace)
]
def reqFresh : Request := mkRequest alice readAct doc [
  ("now", ctxNow), ("expires", .ext (.datetime { val := 1704200000000 })), ("grace", ctxGrace)
]

def datetimeAuthTests : TestSuite IO :=
  suite "datetime authorization ≡ spec" [
    authCase "business hours, not expired → allow" reqFresh hierEntities [permitBusinessHours, forbidExpired] dtEnv,
    authCase "business hours, expired → deny" reqDt hierEntities [permitBusinessHours, forbidExpired] dtEnv,
    authCase "outside business hours → deny" reqNight hierEntities [permitBusinessHours] dtEnv
  ]

-- `deadDecimal` typechecks although it contains `decimal(context.s)`: the typechecker types
-- `false && e` as `false` without checking `e`, and `compilePolicySet` compiles `e` to `errhlt`.

def flagEnv : Cedar.Validation.TypeEnv := hierEnvWith [("flag", .required (.bool .anyBool))]

def deadDecimalBody : Expr :=
  .or (ctxAttr "flag")
      (.and (eBool false) (.binaryApp .eq (.call .decimal [ctxAttr "s"]) (dec "1.0")))

def deadDecimal : Policy := {
  id := "dead-decimal", effect := .permit,
  principalScope := .principalScope .any,
  actionScope := .actionScope .any,
  resourceScope := .resourceScope .any,
  condition := [{ kind := .when, body := deadDecimalBody }]
}

def reqFlag (b : Bool) : Request := mkRequest alice readAct doc [("flag", .prim (.bool b))]

def typedDecisionAgrees (r : Request) (es : Entities) (p : Policy) (env : Cedar.Validation.TypeEnv) : Bool :=
  Tests.Differential.packedDecisionAgrees env r es [p]

def typedFrontTests : TestSuite IO :=
  suite "typed front end" [
    test "dead decimal typechecks" ⟨fun _ =>
      checkEq (Cedar.Validation.typecheckPolicy deadDecimal flagEnv).isOk true⟩,
    test "dead decimal: typed compile, flag true ≡ spec" ⟨fun _ =>
      checkEq (typedDecisionAgrees (reqFlag true) hierEntities deadDecimal flagEnv) true⟩,
    test "dead decimal: typed compile, flag false ≡ spec" ⟨fun _ =>
      checkEq (typedDecisionAgrees (reqFlag false) hierEntities deadDecimal flagEnv) true⟩,
    test "dead decimal: spec allows on flag true" ⟨fun _ =>
      checkEq (isAuthorized (reqFlag true) hierEntities [deadDecimal]).decision .allow⟩
  ]

-- The compiler does not emit `raise`, so these programs are built from `Bytecode.Instr`; the
-- spec-side policies evaluate to the same error (`toDate` underflow).

open Cedarx Cedarc in
def runInstrs (is : List Instr) : Cedarx.Packed.POutcome :=
  let (prog, arena) := Cedarx.Packed.toPacked { instrs := is.toArray, lits := #[] }
  match Cedarx.Packed.Store.ofEntities hierEntities with
  | some store => Cedarx.Packed.run prog req store arena
  | none => .fault

def isErr (o : Cedarx.Packed.POutcome) (e : Error) : Bool :=
  match o with | .err e' => e' == e | _ => false

def isInt (o : Cedarx.Packed.POutcome) (i : Int64) : Bool :=
  match o with
  | .ok t p => t == Cedarx.Packed.TAG_INT && p.toInt64 == i
  | _ => false

open Cedarx Cedarc in
/-- `if c then <raise e> else 7`, as the compiler lays out `ite`. -/
def guardedRaise (c : Bool) (e : Error) : List Instr :=
  [.pushBool c, .jmpIfFalse 4, .raise e, .jmp 5, .pushInt 7, .ret]

def erroringBody : Expr := .binaryApp .eq (.call .toDate [nearMin]) (dt "1970-01-01")

def specPolicy (id : String) (eff : Effect) (body : Expr) : Policy := {
  id := id, effect := eff,
  principalScope := .principalScope .any, actionScope := .actionScope .any,
  resourceScope := .resourceScope .any,
  condition := [{ kind := .when, body := body }]
}

open Cedarx.Packed in
/-- The set `cps` with blocks added for policies of effects `effs`, each
    hand-folded to raise the error `erroringBody` raises, before the final
    `haltpg` of the full program. A block is what the assembler writes for
    `fullBlock`: `trybeg H`, `errhlt`, `setres i`, `tryend`, `jmpalw End`,
    `H: seterr i`. -/
def withRaising (cps : PCompiledPolicySet) (effs : List Effect) : PCompiledPolicySet :=
  let n := cps.policies.length
  let blocks := effs.zipIdx.foldl (fun (prog : PProgram) (_, k) =>
    let b := prog.size
    prog ++ #[PInstr.trybeg (b + 5), .errhlt .extensionError, .setres (n + k), .tryend,
              .jmpalw (b + 6), .seterr (n + k)]) cps.prog.prog.pop
  { cps with prog := { cps.prog with prog := blocks.push .haltpg, nres := n + effs.length },
             policies := cps.policies ++ effs.zipIdx.map fun (eff, k) => (s!"err{k}", eff) }

/-- Response with hand-folded raising policies of effects `effs` added to the
    `ps` compiled for the schema of `hierEnv`, against the spec with the same
    policies whose body is `erroringBody`. -/
def raiseDecisionAgrees (ps : Policies) (effs : List Effect) : Bool :=
  Tests.Differential.conformsTo hierEnv req hierEntities &&
  match Cedarx.Packed.Store.ofEntities hierEntities,
        Cedarc.compilePolicySet ps (Tests.Differential.schemaOf hierEnv) .full with
  | some store, .ok cps =>
    let packed := withRaising cps effs
    let spec := ps ++ effs.zipIdx.map fun (eff, i) => specPolicy s!"err{i}" eff erroringBody
    let r := isAuthorized req hierEntities spec
    r.erroringPolicies.isEmpty == effs.isEmpty &&
    Cedarx.Packed.isAuthorizedP packed req store == .ok r
  | _, _ => false

def errorOpTests : TestSuite IO :=
  suite "error opcode" [
    test "raise halts with its error" ⟨fun _ =>
      checkEq (isErr (runInstrs [.raise .arithBoundsError, .ret]) .arithBoundsError) true⟩,
    test "raise after pushes" ⟨fun _ =>
      checkEq (isErr (runInstrs [.pushInt 1, .pushInt 2, .raise .extensionError, .add, .ret]) .extensionError) true⟩,
    test "raise in taken branch" ⟨fun _ =>
      checkEq (isErr (runInstrs (guardedRaise true .extensionError)) .extensionError) true⟩,
    test "raise in untaken branch is not executed" ⟨fun _ =>
      checkEq (isInt (runInstrs (guardedRaise false .extensionError)) 7) true⟩,
    test "spec: erroringBody raises extensionError" ⟨fun _ =>
      checkEq (evaluate erroringBody req hierEntities == .error .extensionError) true⟩,
    test "erroring permit alone → deny ≡ spec" ⟨fun _ =>
      checkEq (raiseDecisionAgrees [] [.permit]) true⟩,
    test "erroring permit skipped, other permit allows ≡ spec" ⟨fun _ =>
      checkEq (raiseDecisionAgrees [permitAdmins] [.permit]) true⟩,
    test "erroring forbid skipped, permit allows ≡ spec" ⟨fun _ =>
      checkEq (raiseDecisionAgrees [permitAdmins] [.forbid]) true⟩,
    test "no erroring policy ≡ spec" ⟨fun _ =>
      checkEq (raiseDecisionAgrees [permitAdmins] []) true⟩
  ]

def tests : List (TestSuite IO) := [extTests, datetimeTests, ipTests, moreTests, authTests, datetimeAuthTests, typedFrontTests, errorOpTests]

end Tests.ExtAndMore
