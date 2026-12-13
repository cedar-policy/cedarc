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
  Tests of the leading conjuncts of a policy that are tested before its error handler
  (`CedarcSpec/Exec/Structure.lean`, `Pass.peel`; `docs/COMPILER_PASSES.md` §3).

  A policy is a conjunction: its scopes, then its conditions. The conjuncts that cannot raise an
  error and come first (`principal == User::"alice"`, `context.level < 3`, a `has` test) are
  evaluated outside the error handler, and the handler covers the rest, where an error can come
  from (an entity read of an entity that may be missing from the store). On a request where one
  of the leading conjuncts is false the handler is not entered.

  The policies have a prefix of one, two or three safe conjuncts and then an entity read, some
  with a safe conjunct after the read and the body nested to the left (`Normalize.cutIdx`), one
  with the read first, and one that is all safe. For each, in the
  decision program and in the full program (both modes):

  * shape: the first `jmpfal` comes before the first `trybeg` where there is a safe prefix, and
    there is one `trybeg` where the policy needs a handler, none where it is all safe; a
    policy with the read first has its `trybeg` before any `jmpfal`;
  * the program agrees with `isAuthorized` (decision, determining policies and erroring policies)
    on requests of each principal, with the document in the store, absent from the store, and
    each value of the context: the requests where the prefix is true and the document is
    missing raise an error, and those where the prefix is false do not.
-/
import Tests.Safe
import CedarcSpec.Exec.Authorizer
import UnitTest.Run

namespace Tests.GuardBlocks

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarx Cedarx.Packed Cedarc
open UnitTest
open Tests.Util Tests.ExtAndMore

def ets : List (String × EntitySchemaEntry) := [
  ("User", stdEntry [] [("dept", .optional .string)]),
  ("Doc", stdEntry [] [("owner", .required (.entity (ety "User")))])
]

def env : TypeEnv :=
  mkEnv ets [readAct] "User" readAct "Doc" [("level", .required .int)]

def schema : Schema := Tests.Differential.schemaOf env

def alice : EntityUID := uid "User" "alice"
def bob : EntityUID := uid "User" "bob"

def pr : Expr := .var .principal
def res : Expr := .var .resource
def ownerIsP : Expr := .binaryApp .eq (.getAttr res "owner") pr
def levelLt3 : Expr := .binaryApp .less (.getAttr (.var .context) "level") (eInt 3)
def isAlice : Expr := .binaryApp .eq pr (eUid "User" "alice")
def hasDept : Expr := .hasAttr pr "dept"
def deptEng : Expr := .binaryApp .eq (.getAttr pr "dept") (eStr "eng")

def policy (id : String) (scope : PrincipalScope) (body : Expr) : Policy := {
  id := id, effect := .permit,
  principalScope := scope, actionScope := .actionScope .any,
  resourceScope := .resourceScope .any,
  condition := [{ kind := .when, body := body }]
}

def anyP : PrincipalScope := .principalScope .any
def aliceP : PrincipalScope := .principalScope (.eq (uid "User" "alice"))

/-- Policies with a safe prefix and then an entity read: name, policy. -/
def prefixed : List (String × Policy) := [
  ("scope, then read", policy "scope" aliceP ownerIsP),
  ("one safe conjunct, then read", policy "one" anyP (.and levelLt3 ownerIsP)),
  ("two safe conjuncts, then read", policy "two" anyP (.and levelLt3 (.and isAlice ownerIsP))),
  ("scope and two conjuncts, then read",
    policy "three" aliceP (.and levelLt3 (.and hasDept ownerIsP))),
  ("has, guarded read, then read", policy "guard" anyP (.and hasDept (.and deptEng ownerIsP))),
  -- bodies nested to the left, as `a && b && c` parses: `normMerged` cuts them after the prefix
  ("safe, read, safe (nested to the left)",
    policy "mid" anyP (.and (.and levelLt3 ownerIsP) isAlice)),
  ("two safe, read, safe (nested to the left)",
    policy "mid2" anyP (.and (.and (.and levelLt3 hasDept) ownerIsP) isAlice))
]

/-- Policies where the entity read comes first, or the only conjunct: the handler is entered first. -/
def readFirst : List (String × Policy) := [
  ("read, then safe conjunct", policy "after" anyP (.and ownerIsP levelLt3)),
  ("only the read", policy "only" anyP ownerIsP)
]

/-- A safe policy: no handler. -/
def allSafe : List (String × Policy) := [
  ("all safe", policy "safe" aliceP (.and levelLt3 hasDept))
]

def d1 : EntityUID := uid "Doc" "d1"
def d2 : EntityUID := uid "Doc" "d2"

def entities : Entities := mkEntities [
  entity "User" "alice" [] [("dept", .prim (.string "eng"))] [],
  entity "User" "bob" [] [] [],
  entity "Doc" "d1" [] [("owner", .prim (.entityUID alice))] [],
  entity "Action" "read" [] [] []
]

/-- Both principals, a document in the store and one that is not, a context that holds the safe
    conjuncts and one that does not. -/
def requests : List Request :=
  [alice, bob].flatMap fun p => [d1, d2].flatMap fun d =>
    [2, 5].map fun l => mkRequest p readAct d [("level", .prim (.int l))]

def isJmp : PInstr → Bool
  | .jmpfal .. => true
  | _ => false

def isTry : PInstr → Bool
  | .trybeg .. => true
  | _ => false

/-- The index of the first instruction with the property `f`, and the number of them. -/
def firstAndCount (f : PInstr → Bool) (is : Array PInstr) :
    Option Nat × Nat :=
  (is.findIdx? f, (is.filter f).size)

/-- The instructions of the program of `p` in `kind`: the decision program, or the full program
    in a mode. -/
def instrs (p : Policy) : List (String × Option (Array PInstr)) :=
  let get (r : Except String PCompiledPolicySet) := match r with
    | .ok cps => some cps.prog.prog
    | .error _ => none
  [("decision", get (compilePolicySet [p] schema .decision)),
   ("full plain", get (compilePolicySet [p] schema .full .plain)),
   ("full dispatch", get (compilePolicySet [p] schema .full .dispatch))]

/-- The handler is entered after a test: one `trybeg`, and a `jmpfal` before it. -/
def jumpThenTry (is : Array PInstr) : Bool :=
  match (firstAndCount isJmp is).1, firstAndCount isTry is with
  | some j, (some t, 1) => decide (j < t)
  | _, _ => false

/-- The handler is entered first: one `trybeg`, and no `jmpfal` before it. -/
def tryFirst (is : Array PInstr) : Bool :=
  match (firstAndCount isJmp is).1, firstAndCount isTry is with
  | some j, (some t, 1) => decide (t < j)
  | none, (some _, 1) => true
  | _, _ => false

def noTry (is : Array PInstr) : Bool := (firstAndCount isTry is).2 == 0

def agrees (p : Policy) : Bool :=
  requests.all fun r => Tests.Differential.packedDecisionAgrees env r entities [p]

/-- On the requests where the document is missing, the policy raises an error exactly when its
    safe conjuncts hold: the programs report the policy as erroring then, and not otherwise. -/
def errorsAgree (p : Policy) : Bool :=
  requests.all fun r =>
    let spec := isAuthorized r entities [p]
    match Store.ofEntities entities, compilePolicySet [p] schema .full .dispatch with
    | some store, .ok cps => isAuthorizedP cps r store == .ok spec
    | _, _ => false

def hasErrors (p : Policy) : Bool :=
  requests.any fun r => !(isAuthorized r entities [p]).erroringPolicies.isEmpty

def hasNoErrors (p : Policy) : Bool :=
  requests.any fun r => (isAuthorized r entities [p]).erroringPolicies.isEmpty

def tests : List (TestSuite IO) := [
  suite "safe leading conjuncts are tested before the error handler" (
    prefixed.flatMap (fun (n, p) =>
      (instrs p).map fun (k, is) =>
        test s!"{k}: {n}: the first jmpfal comes before the only trybeg" ⟨fun _ =>
          checkEq (is.map jumpThenTry) (some true)⟩) ++
    readFirst.flatMap (fun (n, p) =>
      (instrs p).map fun (k, is) =>
        test s!"{k}: {n}: the only trybeg comes first" ⟨fun _ =>
          checkEq (is.map tryFirst) (some true)⟩) ++
    allSafe.flatMap (fun (n, p) =>
      (instrs p).map fun (k, is) =>
        test s!"{k}: {n}: no trybeg" ⟨fun _ => checkEq (is.map noTry) (some true)⟩) ++
    (prefixed ++ readFirst ++ allSafe).map (fun (n, p) =>
      test s!"agrees with isAuthorized: {n}" ⟨fun _ => checkEq (agrees p) true⟩) ++
    (prefixed ++ readFirst).map (fun (n, p) =>
      test s!"requests with an error and without one: {n}" ⟨fun _ =>
        checkEq (hasErrors p && hasNoErrors p && errorsAgree p) true⟩))
]

end Tests.GuardBlocks
