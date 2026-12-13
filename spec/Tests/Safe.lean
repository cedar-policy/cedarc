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
  Cedarc — expressions that raise none of the errors Cedar's typing allows
  (`safeT`, COMPILER_DESIGN.md Definition 4), and the code the compiler writes
  for decided conditions.

  A policy whose conjuncts are all safe has no error handler in the decision
  program, and one that is not safe has one. Every policy also agrees with
  `Cedar.Spec.isAuthorized` on requests that make it true, false and, where a
  context attribute is optional, absent.
-/

import Tests.ExtAndMore
import Tests.Differential
import Cedar.Spec
import UnitTest.Run

namespace Tests.Safe

open Cedar.Spec
open Cedar.Data
open Cedarx Cedarc
open UnitTest
open Tests.Util
open Tests.ExtAndMore

open Cedar.Validation in
def geoTy : QualifiedType :=
  .required (.record (Map.make [("country", .required .string), ("region", .optional .string)]))

open Cedar.Validation in
def netTy : QualifiedType :=
  .required (.record (Map.make [("ip", .required (.ext .ipAddr)), ("geo", geoTy)]))

open Cedar.Validation in
def safeEts : List (String × EntitySchemaEntry) := [
  ("User", stdEntry ["Group"] [("dept", .required .string)]),
  ("Group", stdEntry [] []),
  ("Doc", stdEntry [] [("owner", .required (.entity (ety "User")))])
]

def safeEnv : Cedar.Validation.TypeEnv :=
  mkEnv safeEts [readAct] "User" readAct "Doc"
    [("net", netTy), ("flags", .required (.set .string)), ("count", .required .int)]

def safeEntities : Entities := Map.make [
  entity "User" "alice" [uid "Group" "g"] [("dept", .prim (.string "eng"))] [],
  entity "Group" "g" [] [] [],
  entity "Doc" "d" [] [("owner", .prim (.entityUID alice))] [],
  entity "Action" "read" [] [] []
]

def ctxVal (country : String) (region : Option String) (ip : String) (flags : List String)
    (count : Int) : List (Attr × Value) :=
  let geo : List (Attr × Value) :=
    ("country", .prim (.string country)) ::
      (match region with | some r => [("region", .prim (.string r))] | none => [])
  [("net", .record (Map.make [("ip", ipVal ip), ("geo", .record (Map.make geo))])),
   ("flags", .set (Set.make (flags.map fun f => .prim (.string f)))),
   ("count", .prim (.int (Int64.ofInt count)))]

def safeReqs : List Request := [
  mkRequest alice readAct doc (ctxVal "US" none "10.1.2.3" ["a"] 3),
  mkRequest alice readAct doc (ctxVal "FR" (some "eu") "192.168.0.1" [] 1),
  mkRequest alice readAct doc (ctxVal "CA" (some "na") "10.255.0.1" ["a", "b"] 3)
]

def ctxAt (path : List Attr) : Expr := path.foldl (fun e a => .getAttr e a) (.var .context)
def ipLit (s : String) : Expr := .call .ip [eStr s]

def policy (id : String) (body : Expr) : Policy := {
  id := id, effect := .permit,
  principalScope := .principalScope .any, actionScope := .actionScope .any,
  resourceScope := .resourceScope .any,
  condition := [{ kind := .when, body := body }]
}

/-- The number of error handlers of the decision program of `p`. -/
def handlers (p : Policy) : Option Nat :=
  match compileDecision [p] (Tests.Differential.schemaOf safeEnv) with
  | .ok prog => some (prog.prog.filter fun | .trybeg .. => true | _ => false).size
  | .error _ => none

def agrees (p : Policy) : Bool :=
  safeReqs.all fun r => Tests.Differential.packedDecisionAgrees safeEnv r safeEntities [p]

/-- Policies that are safe: the decision program has no handler. -/
def safePolicies : List (String × Expr) := [
  ("nested context attribute", .binaryApp .eq (ctxAt ["net", "geo", "country"]) (eStr "US")),
  ("extension constructor on a literal",
    .call .isInRange [ctxAt ["net", "ip"], ipLit "10.0.0.0/8"]),
  ("optional attribute under a has guard",
    .and (.hasAttr (ctxAt ["net", "geo"]) "region")
         (.binaryApp .eq (ctxAt ["net", "geo", "region"]) (eStr "eu"))),
  ("set literal",
    .binaryApp .contains (.set [eStr "US", eStr "CA"]) (ctxAt ["net", "geo", "country"])),
  ("in over a set literal",
    .or (.binaryApp .mem (.var .principal) (.set [eUid "Group" "g", eUid "Group" "h"]))
        (.binaryApp .contains (ctxAt ["flags"]) (eStr "a"))),
  ("decimal comparison of literals",
    .call .lessThan [dec "1.5", dec "2.0"]),
  ("record literal attribute",
    .binaryApp .eq (.getAttr (.record [("a", ctxAt ["count"])]) "a") (eInt 3))
]

/-- Policies that can raise an error the typing allows: the decision program
    has a handler. -/
def unsafePolicies : List (String × Expr) := [
  ("entity attribute", .binaryApp .eq (.getAttr (.var .resource) "owner") (.var .principal)),
  ("arithmetic", .binaryApp .eq (.binaryApp .add (ctxAt ["count"]) (eInt 1)) (eInt 4)),
  ("datetime offset", .binaryApp .eq (.call .offset [dt "2024-01-01", dur "1d"]) (dt "2024-01-02"))
]

/-- Policies with a decided condition, `false || b` and `if` among them. -/
def decidedPolicies : List (String × Expr) := [
  ("false || b", .or (eBool false) (.binaryApp .contains (ctxAt ["flags"]) (eStr "a"))),
  ("b || false", .or (.binaryApp .contains (ctxAt ["flags"]) (eStr "a")) (eBool false)),
  ("if true", .ite (.unaryApp (.is (ety "User")) (.var .principal))
                (.binaryApp .less (ctxAt ["count"]) (eInt 2)) (.binaryApp .less (eInt 9) (ctxAt ["count"]))),
  ("if false", .ite (.unaryApp (.is (ety "Doc")) (.var .principal))
                (.binaryApp .less (ctxAt ["count"]) (eInt 2)) (.binaryApp .less (eInt 2) (ctxAt ["count"]))),
  ("if decided, else unsafe",
    .ite (.unaryApp (.is (ety "User")) (.var .principal)) (eBool true)
      (.binaryApp .eq (.getAttr (.var .resource) "owner") (.var .principal))),
  ("true && b, b && true",
    .and (.and (eBool true) (.binaryApp .contains (ctxAt ["flags"]) (eStr "b"))) (eBool true))
]

def safeTests : TestSuite IO :=
  suite "safe expressions: no error handler" (
    safePolicies.map (fun (n, e) =>
      test s!"safe: {n}" ⟨fun _ => checkEq (handlers (policy n e)) (some 0)⟩) ++
    unsafePolicies.map (fun (n, e) =>
      test s!"unsafe: {n}" ⟨fun _ => checkEq ((handlers (policy n e)).any (· ≥ 1)) true⟩))

def agreeTests : TestSuite IO :=
  suite "safe and decided policies ≡ spec" (
    (safePolicies ++ unsafePolicies ++ decidedPolicies).map fun (n, e) =>
      test n ⟨fun _ => checkEq (agrees (policy n e)) true⟩)

def tests : List (TestSuite IO) := [safeTests, agreeTests]

end Tests.Safe
