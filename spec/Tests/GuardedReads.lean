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
  Tests of the entity reads that an earlier conjunct guards (`CedarcSpec/Exec/Safe.lean`, `safeTC`).

  An attribute of an entity can be absent (an optional attribute, or an entity missing from the
  store). `resource has title && resource.title == "a"` reads `title` only where `has` is true,
  so the policy cannot raise an error and its block has no error handler, in the decision and the
  full program. A read with no guard before it, or with a guard of another attribute, keeps its
  handler.

  * the number of `trybeg` instructions of the decision program and of the full program (both
    modes) of each policy: none if every entity read is guarded, one or more if not;
  * every policy agrees with `isAuthorized` on requests whose resource has the attribute with each
    value, lacks it, or is not in the store (`Tests.Differential.packedDecisionAgrees`).
-/
import Tests.Safe
import CedarcSpec.Exec.Authorizer
import UnitTest.Run

namespace Tests.GuardedReads

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarx Cedarc
open UnitTest
open Tests.Util Tests.ExtAndMore

def ets : List (String × EntitySchemaEntry) := [
  ("User", stdEntry [] []),
  ("Doc", stdEntry [] [("title", .optional .string), ("owner", .required (.entity (ety "User")))])
]

def env : TypeEnv := mkEnv ets [readAct] "User" readAct "Doc"

def schema : Schema := Tests.Differential.schemaOf env

def policy (id : String) (body : Expr) : Policy := {
  id := id, effect := .permit,
  principalScope := .principalScope .any, actionScope := .actionScope .any,
  resourceScope := .resourceScope .any,
  condition := [{ kind := .when, body := body }]
}

def res : Expr := .var .resource
def title : Expr := .getAttr res "title"
def hasTitle : Expr := .hasAttr res "title"
def titleIsA : Expr := .binaryApp .eq title (eStr "a")
def ownerIsP : Expr := .binaryApp .eq (.getAttr res "owner") (.var .principal)

/-- Policies whose entity reads are all guarded: no handler. -/
def guarded : List (String × Expr) := [
  ("has && read", .and hasTitle titleIsA),
  ("has && (read && read)", .and hasTitle (.and titleIsA (.binaryApp .eq title title))),
  ("if has then read else false", .ite hasTitle titleIsA (eBool false))
]

/-- Policies with an entity read that no `has` of the same attribute guards: a handler. -/
def unguarded : List (String × Expr) := [
  ("read of a required attribute", ownerIsP),
  ("guard of another attribute", .and hasTitle ownerIsP),
  ("read before the guard", .and ownerIsP hasTitle)
]

def alice : EntityUID := uid "User" "alice"
def d1 : EntityUID := uid "Doc" "d1"
def d2 : EntityUID := uid "Doc" "d2"
def d3 : EntityUID := uid "Doc" "d3"

def entities : Entities := mkEntities [
  entity "User" "alice" [] [] [],
  entity "Doc" "d1" [] [("title", .prim (.string "a")), ("owner", .prim (.entityUID alice))] [],
  entity "Doc" "d2" [] [("title", .prim (.string "b")), ("owner", .prim (.entityUID alice))] [],
  entity "Doc" "d3" [] [("owner", .prim (.entityUID alice))] [],
  entity "Action" "read" [] [] []
]

/-- The documents with the title `a`, another title, no title, and a document not in the store. -/
def requests : List Request :=
  [d1, d2, d3, uid "Doc" "d4"].map fun d => mkRequest alice readAct d

def handlersDecision (p : Policy) : Option Nat :=
  match compileDecision [p] schema with
  | .ok prog => some (prog.prog.filter fun | .trybeg .. => true | _ => false).size
  | .error _ => none

def handlersFull (mode : FullPath.Mode) (p : Policy) : Option Nat :=
  match compilePolicySet [p] schema .full mode with
  | .ok cps => some (cps.prog.prog.filter fun | .trybeg .. => true | _ => false).size
  | .error _ => none

def agrees (p : Policy) : Bool :=
  requests.all fun r => Tests.Differential.packedDecisionAgrees env r entities [p]

/-- `k` nested `if true then _ else false` around `body`. `typeOf` types the `then` branch only and
    puts it in both slots of the typed `if`, so a tree traversal sees `2^k` copies of `body`. -/
def constIfs : Nat → Expr → Expr
  | 0, body => body
  | k + 1, body => .ite (eBool true) (constIfs k body) (eBool false)

/-- The length of `readsT` of the typed expression of `e`. -/
def readsLen (e : Expr) : Option Nat :=
  match Cedar.Validation.typeOf e ∅ env with
  | .ok (tx, _) => (readsT tx).map List.length
  | .error _ => none

def tests : List (TestSuite IO) := [
  suite "entity reads guarded by a has of the same attribute" (
    guarded.flatMap (fun (n, e) =>
      [test s!"guarded, decision: {n}" ⟨fun _ => checkEq (handlersDecision (policy n e)) (some 0)⟩,
       test s!"guarded, full plain: {n}" ⟨fun _ =>
         checkEq (handlersFull .plain (policy n e)) (some 0)⟩,
       test s!"guarded, full dispatch: {n}" ⟨fun _ =>
         checkEq (handlersFull .dispatch (policy n e)) (some 0)⟩]) ++
    unguarded.flatMap (fun (n, e) =>
      [test s!"unguarded, decision: {n}" ⟨fun _ =>
         checkEq ((handlersDecision (policy n e)).any (· ≥ 1)) true⟩,
       test s!"unguarded, full: {n}" ⟨fun _ =>
         checkEq ((handlersFull .dispatch (policy n e)).any (· ≥ 1)) true⟩]) ++
    (guarded ++ unguarded).map fun (n, e) =>
      test s!"agrees with isAuthorized: {n}" ⟨fun _ => checkEq (agrees (policy n e)) true⟩),
  suite "constant conditions: the unreachable branch has no reads" [
    test "40 nested `if true`: one read, found at once" ⟨fun _ =>
      checkEq (readsLen (constIfs 40 ownerIsP)) (some 1)⟩,
    test "`if false then read else true`: no reads" ⟨fun _ =>
      checkEq (readsLen (.ite (eBool false) ownerIsP (eBool true))) (some 0)⟩
  ]
]

end Tests.GuardedReads
