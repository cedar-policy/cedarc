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
  Cedarc — end-to-end examples.

  Cedar ASTs are built directly in Lean (no parser). Each case typechecks an
  expression (or a policy) under a request environment (`TypeEnv`), compiles it
  to bytecode, runs it on the VM, and checks the result agrees with the Cedar
  reference spec (`evaluate` / `isAuthorized`). The request and entities of each
  case must conform to the environment. Uses the
  cedar-lean `UnitTest` harness (`suite` / `test` / `checkEq`), driven from
  `Tests.Main`.
-/

import Tests.Differential
import Tests.Util
import CedarxSpec.Exec.Wire
import CedarcSpec.Exec.Authorizer
import Cedar.Spec
import UnitTest.Run

namespace Tests.Examples

open Cedar.Spec
open Cedar.Data
open Cedarx Cedarc
open UnitTest
open Tests.Util

/-- The action tests of a packed program: the entries of its largest `jmpact`
    table (the dispatch; the head of a dispatch holds the tables of the heads
    after it) and its loads of `action` (scopes and conditions that read it). -/
def actionTestCount (prog : Packed.PProgram) : Nat :=
  (prog.foldl (fun n i => match i with | .jmpact .action tbl _ => max n tbl.length | _ => n) 0) +
    (prog.filter fun | .ldvar_ .action => true | _ => false).size

def admins : EntityUID := uid "Group" "admins"
def alice  : EntityUID := uid "User" "alice"
def bob    : EntityUID := uid "User" "bob"
def readAct : EntityUID := uid "Action" "read"
def writeAct : EntityUID := uid "Action" "write"
def doc : EntityUID := uid "Doc" "readme"

/-- alice is in admins; bob is not. alice has an `age` attr; doc has an `owner`.
    The action entities are listed because the schema declares both actions and
    `entitiesMatchEnvironment` requires every declared action to exist. -/
def sampleEntities : Entities := mkEntities [
  entity "User" "alice" [admins] [("age", .prim (.int 30))] [],
  entity "User" "bob" [] [("age", .prim (.int 17))] [],
  entity "Group" "admins" [] [] [],
  entity "Doc" "readme" [] [("owner", .prim (.entityUID alice))] [("public", .prim (.bool true))],
  entity "Action" "read" [] [] [],
  entity "Action" "write" [] [] []
]

open Cedar.Validation in
/-- Users (with `age`) are members of groups; docs have an `owner` and boolean tags. -/
def sampleEts : List (String × EntitySchemaEntry) := [
  ("User", stdEntry ["Group"] [("age", .required .int)]),
  ("Group", stdEntry [] []),
  ("Doc", stdEntry [] [("owner", .required (.entity (ety "User")))] (some (.bool .anyBool)))
]

open Cedar.Validation in
/-- Environment for `User` reading a `Doc`, empty context. -/
def readEnv (ctx : List (Attr × QualifiedType) := []) : TypeEnv :=
  mkEnv sampleEts [readAct, writeAct] "User" readAct "Doc" ctx

/-- Environment for `User` writing a `Doc`, empty context. -/
def writeEnv : Cedar.Validation.TypeEnv := mkEnv sampleEts [readAct, writeAct] "User" writeAct "Doc"

/-- `principal in Group::"admins"` -/
def inAdmins : Expr := .binaryApp .mem (.var .principal) (eUid "Group" "admins")

/-- The policy expression (principal/action/resource scope + when-clause),
    built via the spec's `Policy.toExpr` for faithfulness. -/
def samplePolicy : Policy := {
  id := "p0",
  effect := .permit,
  principalScope := .principalScope .any,
  actionScope := .actionScope (.eq readAct),
  resourceScope := .resourceScope .any,
  condition := [{ kind := .when, body := inAdmins }]
}

/-- A test that compile+run agrees with `evaluate` for `e` under a request/store
    conforming to `env` (default: `readEnv`). -/
private def exprCase (name : String) (e : Expr) (req : Request) (es : Entities)
    (env : Cedar.Validation.TypeEnv := readEnv) : TestCase IO :=
  test name ⟨fun _ => checkEq (Tests.Differential.packedAgreesWithSpec env e req es) true⟩

def aliceReadDoc : Request := mkRequest alice readAct doc
def bobReadDoc   : Request := mkRequest bob readAct doc
def aliceWriteDoc : Request := mkRequest alice writeAct doc

/-- A request whose context carries an empty set: the typechecker rejects the
    empty set literal `[]`, so `isEmpty` on an empty set reads it from here. -/
def aliceReadDocEmptySet : Request := mkRequest alice readAct doc [("none", .set Set.empty)]
def emptySetEnv : Cedar.Validation.TypeEnv := readEnv [("none", .required (.set .int))]

def exprTests : TestSuite IO :=
  suite "expression ≡ Cedar.Spec.evaluate" [
    -- literals and arithmetic
    exprCase "int literal"        (eInt 42) aliceReadDoc sampleEntities,
    exprCase "add"                (.binaryApp .add (eInt 2) (eInt 3)) aliceReadDoc sampleEntities,
    exprCase "add overflow→error"
      (.binaryApp .add (eInt 9223372036854775807) (eInt 1)) aliceReadDoc sampleEntities,
    exprCase "mul"                (.binaryApp .mul (eInt 6) (eInt 7)) aliceReadDoc sampleEntities,
    exprCase "neg"                (.unaryApp .neg (eInt 5)) aliceReadDoc sampleEntities,
    -- booleans and control flow
    exprCase "and short-circuit false"
      (.and (eBool false) (.binaryApp .add (eInt 1) (eStr "boom"))) aliceReadDoc sampleEntities,
    exprCase "or short-circuit true"
      (.or (eBool true) (.binaryApp .add (eInt 1) (eStr "boom"))) aliceReadDoc sampleEntities,
    exprCase "ite then"           (.ite (eBool true) (eInt 1) (eInt 2)) aliceReadDoc sampleEntities,
    exprCase "ite else"           (.ite (eBool false) (eInt 1) (eInt 2)) aliceReadDoc sampleEntities,
    exprCase "not"                (.unaryApp .not (eBool false)) aliceReadDoc sampleEntities,
    -- comparison and equality
    exprCase "less"               (.binaryApp .less (eInt 3) (eInt 5)) aliceReadDoc sampleEntities,
    exprCase "eq ints"            (.binaryApp .eq (eInt 5) (eInt 5)) aliceReadDoc sampleEntities,
    exprCase "eq uids"            (.binaryApp .eq (.var .action) (eUid "Action" "read")) aliceReadDoc sampleEntities,
    exprCase "eq strings"         (.binaryApp .eq (eStr "a") (eStr "b")) aliceReadDoc sampleEntities,
    -- vars
    exprCase "var principal eq"   (.binaryApp .eq (.var .principal) (eUid "User" "alice")) aliceReadDoc sampleEntities,
    -- hierarchy
    exprCase "in (member)"        inAdmins aliceReadDoc sampleEntities,
    exprCase "in (non-member)"    inAdmins bobReadDoc sampleEntities,
    exprCase "in set"
      (.binaryApp .mem (.var .principal) (.set [eUid "Group" "admins", eUid "Group" "other"]))
      aliceReadDoc sampleEntities,
    -- type check
    exprCase "is type"           (.unaryApp (.is (ety "User")) (.var .principal)) aliceReadDoc sampleEntities,
    -- attributes
    exprCase "getAttr entity"    (.getAttr (.var .principal) "age") aliceReadDoc sampleEntities,
    -- `principal.nope` is ill-typed; a well-typed `getAttr` errors only on a missing entity
    exprCase "getAttr missing entity→error" (.getAttr (eUid "User" "carol") "age") aliceReadDoc sampleEntities,
    exprCase "hasAttr present"   (.hasAttr (.var .principal) "age") aliceReadDoc sampleEntities,
    exprCase "hasAttr absent"    (.hasAttr (.var .principal) "nope") aliceReadDoc sampleEntities,
    exprCase "getAttr then compare"
      (.binaryApp .less (.getAttr (.var .principal) "age") (eInt 18)) bobReadDoc sampleEntities,
    exprCase "getAttr owner uid"
      (.binaryApp .eq (.getAttr (.var .resource) "owner") (.var .principal)) aliceReadDoc sampleEntities,
    -- tags
    exprCase "hasTag"            (.binaryApp .hasTag (.var .resource) (eStr "public")) aliceReadDoc sampleEntities,
    -- `getTag` typechecks only under a `hasTag` guard
    exprCase "getTag"
      (.and (.binaryApp .hasTag (.var .resource) (eStr "public"))
            (.binaryApp .getTag (.var .resource) (eStr "public"))) aliceReadDoc sampleEntities,
    -- sets and records
    exprCase "set contains"
      (.binaryApp .contains (.set [eInt 1, eInt 2, eInt 3]) (eInt 2)) aliceReadDoc sampleEntities,
    exprCase "set containsAll"
      (.binaryApp .containsAll (.set [eInt 1, eInt 2, eInt 3]) (.set [eInt 1, eInt 2])) aliceReadDoc sampleEntities,
    exprCase "set containsAny"
      (.binaryApp .containsAny (.set [eInt 1, eInt 2]) (.set [eInt 2, eInt 9])) aliceReadDoc sampleEntities,
    exprCase "isEmpty"          (.unaryApp .isEmpty (.getAttr (.var .context) "none"))
      aliceReadDocEmptySet sampleEntities emptySetEnv,
    exprCase "record getAttr"
      (.getAttr (.record [("x", eInt 1), ("y", eInt 2)]) "y") aliceReadDoc sampleEntities,
    exprCase "record eq"
      (.binaryApp .eq (.record [("x", eInt 1)]) (.record [("x", eInt 1)])) aliceReadDoc sampleEntities,
    -- like
    exprCase "like match"
      (.unaryApp (.like ([.justChar 'a', .star] : Pattern)) (eStr "abc")) aliceReadDoc sampleEntities
  ]

private def authCase (name : String) (env : Cedar.Validation.TypeEnv) (req : Request)
    (es : Entities) (ps : Policies) : TestCase IO :=
  test name ⟨fun _ => checkEq (Tests.Differential.packedDecisionAgrees env req es ps) true⟩

def authTests : TestSuite IO :=
  suite "authorization ≡ Cedar.Spec.isAuthorized" [
    authCase "alice read → allow" readEnv aliceReadDoc sampleEntities [samplePolicy],
    authCase "bob read → deny (not admin)" readEnv bobReadDoc sampleEntities [samplePolicy],
    authCase "alice write → deny (action≠read)" writeEnv aliceWriteDoc sampleEntities [samplePolicy],
    authCase "empty policy set → deny" readEnv aliceReadDoc sampleEntities [],
    authCase "forbid overrides permit" readEnv aliceReadDoc sampleEntities [
      samplePolicy,
      { id := "f0", effect := .forbid,
        principalScope := .principalScope .any,
        actionScope := .actionScope .any,
        resourceScope := .resourceScope .any,
        condition := [] }
    ]
  ]

-- `sampleSchema` has two environments, `readEnv` and `writeEnv`, which differ in their action.
-- Each policy below has a subexpression dead in one environment, or in both (COMPILER_DESIGN.md §3).

def actionIs (a : EntityUID) : Expr := .binaryApp .eq (.var .action) (.lit (.entityUID a))
def ageAtLeast (n : Int) : Expr :=
  .binaryApp .lessEq (.lit (.int (Int64.ofInt n))) (.getAttr (.var .principal) "age")

def whenPolicy (id : String) (body : Expr) : Policy := {
  id := id, effect := .permit,
  principalScope := .principalScope .any, actionScope := .actionScope .any,
  resourceScope := .resourceScope .any,
  condition := [{ kind := .when, body := body }]
}

/-- `action == read && 18 <= principal.age`: the age check is dead under
    `writeEnv` (the typechecker types `write == read` as `ff`). -/
def readAdults : Policy := whenPolicy "read-adults" (.and (actionIs readAct) (ageAtLeast 18))

/-- `action == write || 100 <= principal.age`: the age check is dead under
    `writeEnv` (`write == write` is `tt`) and live under `readEnv`. -/
def writeOrOld : Policy := whenPolicy "write-or-old" (.or (actionIs writeAct) (ageAtLeast 100))

/-- `if 1 + 1 == 2 || true then 1000 <= principal.age
    else decimal(context.s) == decimal("1.0")`: the condition is typed `true`
    in every environment, so the `else` branch is dead in all of them, and
    `decimal(context.s)` does not compile (non-literal argument; `context` has
    no `s`). The arithmetic keeps the condition from being safe, so the
    compiler does not decide it (`foldB`) and compiles the dead branch to
    `raise`. The age check keeps the policy from being typed `false`
    everywhere, which the validator rejects (`impossiblePolicy`); it is false
    for every principal of the tests. -/
def deadEverywhere : Policy := whenPolicy "dead-everywhere"
  (.ite (.or (.binaryApp .eq (.binaryApp .add (.lit (.int 1)) (.lit (.int 1))) (.lit (.int 2)))
             (.lit (.bool true)))
        (ageAtLeast 1000)
        (.binaryApp .eq (.call .decimal [.getAttr (.var .context) "s"])
                        (.call .decimal [.lit (.string "1.0")])))

/-- The schema whose environments are `readEnv` and `writeEnv`. -/
def sampleSchema : Cedar.Validation.Schema := Tests.Differential.schemaOf readEnv

open Cedar.Validation in
/-- `read` has a context attribute `flag`, `write` has an empty context. -/
def flagSchema : Schema :=
  let entry (ctx : RecordType) : ActionSchemaEntry :=
    { appliesToPrincipal := Set.singleton (ety "User"), appliesToResource := Set.singleton (ety "Doc"),
      ancestors := Set.empty, context := ctx }
  { ets := (readEnv).ets,
    acts := Map.make [(readAct, entry (Map.make [("flag", .required (.bool .anyBool))])),
                      (writeAct, entry (Map.make []))] }

/-- Compile `ps` once for `sampleSchema` and compare the packed decision with
    `isAuthorized` on `req`, which must conform to one of its environments. -/
def mergedAgrees (ps : Policies) (req : Request) : Bool :=
  sampleSchema.environments.length == 2 &&
  sampleSchema.environments.any (Tests.Differential.conformsTo · req sampleEntities) &&
  match Packed.Store.ofEntities sampleEntities, Cedarc.compilePolicySet ps sampleSchema .full,
    Cedarc.compilePolicySet ps sampleSchema .decision with
  | some store, .ok cps, .ok dps =>
    let spec := isAuthorized req sampleEntities ps
    Packed.isAuthorizedP cps req store == .ok spec &&
    Packed.decideP dps req store == .ok spec.decision &&
    (match Cedarc.compileDecision ps sampleSchema with
     | .ok p => Packed.decideProg p req store == .ok spec.decision
     | .error _ => false)
  | _, _, _ => false

def mergedCase (name : String) (ps : Policies) (req : Request) (expect : Decision) : TestCase IO :=
  test name ⟨fun _ =>
    checkEq (mergedAgrees ps req && (isAuthorized req sampleEntities ps).decision == expect) true⟩

def mergedTests : TestSuite IO :=
  suite "one compilation, two environments" [
    mergedCase "read-adults: alice reads" [readAdults] aliceReadDoc .allow,
    mergedCase "read-adults: bob reads" [readAdults] bobReadDoc .deny,
    mergedCase "read-adults: alice writes" [readAdults] aliceWriteDoc .deny,
    mergedCase "write-or-old: alice reads" [writeOrOld] aliceReadDoc .deny,
    mergedCase "write-or-old: alice writes" [writeOrOld] aliceWriteDoc .allow,
    mergedCase "dead-everywhere: alice reads" [deadEverywhere] aliceReadDoc .deny,
    mergedCase "dead-everywhere: alice writes" [deadEverywhere] aliceWriteDoc .deny,
    mergedCase "all three: alice reads" [readAdults, writeOrOld, deadEverywhere] aliceReadDoc .allow,
    mergedCase "all three: bob reads" [readAdults, writeOrOld, deadEverywhere] bobReadDoc .deny,
    mergedCase "all three: alice writes" [readAdults, writeOrOld, deadEverywhere] aliceWriteDoc .allow,
    test "dead-everywhere: Cedar's typechecker accepts it in both environments" ⟨fun _ =>
      checkEq (sampleSchema.environments.all
        (Cedar.Validation.typecheckPolicy deadEverywhere · |>.isOk)) true⟩,
    test "a policy that does not typecheck in one environment is rejected" ⟨fun _ =>
      -- `context.flag` exists only in the context of `read`
      checkEq ((Cedarc.compilePolicySet [whenPolicy "flag" (.getAttr (.var .context) "flag")]
                 flagSchema .full).isOk) false⟩,
    test "dead-everywhere: the dead conjunct compiles to errhlt" ⟨fun _ =>
      checkEq (match Cedarc.compilePolicySet [deadEverywhere] sampleSchema .full with
        | .ok cps => cps.prog.prog.any fun | .errhlt _ => true | _ => false
        | .error _ => false) true⟩,
    test "read-adults: the merged program loads `action` from the request" ⟨fun _ =>
      checkEq (match Cedarc.compilePolicySet [readAdults] sampleSchema .full with
        | .ok cps => cps.prog.prog.any fun | .ldvar_ .action => true | _ => false
        | .error _ => false) true⟩
  ]

/-- The block of slot `i` with expression code `body`, placed at `base`:
    `trybeg H`, the body, `setres i`, `tryend`, `jmpalw End`, `H: seterr i`,
    `End:`. This is what the assembler writes for `fullBlock`. -/
def handBlock (i : Nat) (body : Array Packed.PInstr) (base : Nat) : Array Packed.PInstr :=
  let n := body.size
  #[.trybeg (base + n + 4)] ++ body ++ #[.setres i, .tryend, .jmpalw (base + n + 5), .seterr i]

/-- A full program from blocks, ending in `haltpg`. -/
def handProg (bodies : List (Array Packed.PInstr)) : Packed.PProg :=
  let prog := bodies.zipIdx.foldl (fun (p : Packed.PProgram) (b, i) => p ++ handBlock i b p.size) #[]
  { prog := prog.push .haltpg, arena := {}, nres := bodies.length }

/-- A full policy set from hand-written blocks. -/
def handSet (bodies : List (Array Packed.PInstr)) (hdr : List (PolicyID × Effect)) :
    Packed.PCompiledPolicySet :=
  { kind := .full, prog := handProg bodies, policies := hdr }

def vmFailureTests : TestSuite IO :=
  let run (cps : Packed.PCompiledPolicySet) :=
    match Packed.Store.ofEntities sampleEntities with
    | some store => some (Packed.isAuthorizedP cps aliceReadDoc store)
    | none => none
  suite "authorization on VM failures and Cedar errors" [
    test "a program that does not end with haltpg is a VM fault, not a decision" ⟨fun _ =>
      let cps := handSet [#[.pshbol true]] [("p", .forbid)]
      checkEq (run { cps with prog := { cps.prog with prog := cps.prog.prog.pop } } ==
        some (.error .fault)) true⟩,
    test "a block that raises a Cedar error is recorded as an erroring policy" ⟨fun _ =>
      checkEq (run (handSet [#[.errhlt .extensionError]] [("p", .permit)]) ==
        some (.ok { decision := .deny, determiningPolicies := Cedar.Data.Set.empty,
                    erroringPolicies := Cedar.Data.Set.singleton "p" })) true⟩,
    test "a block that returns true is satisfied" ⟨fun _ =>
      checkEq (run (handSet [#[.pshbol true]] [("p", .permit)]) ==
        some (.ok { decision := .allow, determiningPolicies := Cedar.Data.Set.singleton "p",
                    erroringPolicies := Cedar.Data.Set.empty })) true⟩,
    test "an error in one policy does not stop the others" ⟨fun _ =>
      -- `p` raises, `q` is a satisfied permit
      checkEq (run (handSet [#[.errhlt .arithBoundsError], #[.pshbol true]] [("p", .forbid), ("q", .permit)]) ==
        some (.ok { decision := .allow, determiningPolicies := Cedar.Data.Set.singleton "q",
                    erroringPolicies := Cedar.Data.Set.singleton "p" })) true⟩,
    test "an error with no handler ends the run" ⟨fun _ =>
      let cps := handSet [] [("p", .permit)]
      checkEq (run { cps with prog := { prog := #[.errhlt .arithBoundsError, .haltpg], arena := {}, nres := 1 } } ==
        some (.error .fault)) true⟩,
    test "pickst reads a cell from the bottom of the stack" ⟨fun _ =>
      -- push true, then a block whose body is `pickst 0`
      let blk := handBlock 0 #[.pickst 0] 1
      let cps := handSet [] [("p", .permit)]
      checkEq (run { cps with prog := { prog := #[.pshbol true] ++ blk ++ #[.haltpg], arena := {}, nres := 1 } } ==
        some (.ok { decision := .allow, determiningPolicies := Cedar.Data.Set.singleton "p",
                    erroringPolicies := Cedar.Data.Set.empty })) true⟩
  ]

/-- A `User` that is not in `sampleEntities`. -/
def carol : EntityUID := uid "User" "carol"
def carolReadDoc : Request := mkRequest carol readAct doc

/-- `18 <= principal.age && false`: typed `false` in every environment, so Cedar's
    validator rejects it (`impossiblePolicy`), but the typing is not safe: on a request
    whose principal is not in the entities, `principal.age` raises
    `entityDoesNotExist`, and `isAuthorized` lists the policy as erroring. -/
def errFalse : Policy := whenPolicy "err-false" (.and (ageAtLeast 18) (.lit (.bool false)))

/-- `compilePolicySet` accepts what Cedar's `validate` accepts, and the policies it
    rejects only with `impossiblePolicy`. -/
def compilePolicySetTests : TestSuite IO :=
  let impossible := whenPolicy "never" (.lit (.bool false))
  let noActions : Cedar.Validation.Schema := { ets := sampleSchema.ets, acts := Map.empty }
  let nTry (prog : Packed.PProgram) := (prog.filter fun | .trybeg .. => true | _ => false).size
  suite "compilePolicySet runs the validator, impossible policies accepted" [
    test "a validated set compiles" ⟨fun _ =>
      checkEq ((Cedarc.compilePolicySet [readAdults, writeOrOld] sampleSchema .full).isOk &&
               (Cedarc.compilePolicySet [readAdults, writeOrOld] sampleSchema .decision).isOk) true⟩,
    test "a policy false in every environment is accepted (impossiblePolicy)" ⟨fun _ =>
      checkEq ((Cedarc.mergedIn impossible sampleSchema.environments).isOk,
               (Cedar.Validation.validate [impossible] sampleSchema).isOk,
               (Cedarc.compilePolicySet [impossible] sampleSchema .full).isOk) (true, false, true)⟩,
    test "a policy safely false in every environment keeps its slot and has no block" ⟨fun _ =>
      checkEq (match Cedarc.compilePolicySet [impossible] sampleSchema .full,
                     Cedarc.compilePolicySet [impossible] sampleSchema .decision with
        | .ok cps, .ok dps => cps.prog.nres == 1 && cps.policies.length == 1 &&
                              nTry cps.prog.prog == 0 && dps.prog.nres == 1
        | _, _ => false) true⟩,
    test "a schema without environments: a policy compiles to the end alone" ⟨fun _ =>
      -- `read-adults` names `Action::"read"`, which `checkEntities` rejects here;
      -- `adults` names no entity, and with no environment it is dropped
      let adults := whenPolicy "adults" (ageAtLeast 18)
      checkEq ((Cedarc.mergedIn readAdults noActions.environments).isOk,
               (Cedarc.compilePolicySet [readAdults] noActions .full).isOk,
               match Cedarc.compilePolicySet [adults] noActions .full with
               | .ok cps => cps.prog.nres == 1 && cps.prog.prog.size == 1
               | .error _ => false) (true, false, true)⟩,
    test "err-false: impossiblePolicy for the validator, accepted by compilePolicySet" ⟨fun _ =>
      checkEq ((match Cedar.Validation.validate [errFalse] sampleSchema with
                | .error (.impossiblePolicy _) => true | _ => false),
               (Cedarc.compilePolicySet [errFalse, readAdults] sampleSchema .full).isOk) (true, true)⟩,
    test "err-false: the typing is not safe, so the full program keeps its block" ⟨fun _ =>
      checkEq (match Cedarc.compilePolicySet [errFalse] sampleSchema .full with
        | .ok cps => cps.prog.nres == 1 && nTry cps.prog.prog == 1
        | .error _ => false) true⟩,
    test "err-false: on an absent principal, the response is isAuthorized's, with err-false erroring" ⟨fun _ =>
      checkEq (Tests.Differential.packedDecisionAgrees readEnv carolReadDoc sampleEntities
                 [errFalse, readAdults] &&
               (isAuthorized carolReadDoc sampleEntities [errFalse, readAdults]).erroringPolicies.contains
                 "err-false") true⟩,
    test "the empty set compiles to a program that is just the end" ⟨fun _ =>
      checkEq (match Cedarc.compilePolicySet [] sampleSchema .full with
        | .ok cps => cps.policies.isEmpty && cps.prog.prog.size == 1
        | .error _ => false) true⟩,
    test "a set of n policies is one full program: n handlers and the end" ⟨fun _ =>
      checkEq (match Cedarc.compilePolicySet [readAdults, writeOrOld, deadEverywhere] sampleSchema .full with
        | .ok cps => (cps.prog.prog.filter fun | .trybeg .. => true | _ => false).size == 3 &&
                     (cps.prog.prog.filter fun | .haltpg => true | _ => false).size == 1
        | .error _ => false) true⟩,
    test "the decision program has one result slot, the full program one per policy" ⟨fun _ =>
      let ps := [readAdults, writeOrOld, deadEverywhere]
      checkEq (match Cedarc.compilePolicySet ps sampleSchema .decision,
                     Cedarc.compilePolicySet ps sampleSchema .full with
        | .ok dps, .ok cps => dps.kind == .decision && dps.prog.nres == 1 &&
                              cps.kind == .full && cps.prog.nres == 3
        | _, _ => false) true⟩,
    test "a set of the wrong kind fails with wrongKind" ⟨fun _ =>
      let ps := [readAdults, writeOrOld]
      checkEq (match Packed.Store.ofEntities sampleEntities,
                     Cedarc.compilePolicySet ps sampleSchema .decision,
                     Cedarc.compilePolicySet ps sampleSchema .full with
        | some store, .ok dps, .ok cps =>
          Packed.isAuthorizedP dps aliceReadDoc store == .error .wrongKind &&
          Packed.decideP cps aliceReadDoc store == .error .wrongKind
        | _, _, _ => false) true⟩,
    test "decision only: a scope-only policy needs no handler and no evaluation" ⟨fun _ =>
      let readAll : Policy :=
        { whenPolicy "read-all" (.lit (.bool true)) with
          actionScope := .actionScope (.eq readAct), condition := [] }
      checkEq (match Cedarc.compileDecision [readAll] sampleSchema with
        | .ok p => (p.prog.filter fun | .trybeg .. => true | _ => false).size == 0 &&
                   -- only the dispatch on the action (`jmpact`) reads a request variable
                   (p.prog.filter fun | .ldvar_ _ => true | _ => false).size == 0 &&
                   (p.prog.filter fun | .jmpact .action .. => true | _ => false).size == 1
        | .error _ => false) true⟩,
    test "decision only: the action test of a condition is dropped in its branch" ⟨fun _ =>
      let nAct (prog : Packed.PProgram) := actionTestCount prog
      -- `sampleSchema` has two actions, so the program tests the action once to
      -- dispatch; `action == read` in the condition is typed `true` in the read
      -- branch and is not evaluated, and the write branch drops the policy.
      checkEq (match Cedarc.compileDecision [readAdults] sampleSchema with
        | .ok p => nAct p.prog == 1 &&
                   (p.prog.filter fun | .trybeg .. => true | _ => false).size == 1
        | .error _ => false) true⟩,
    test "the artifact of a compiled set" ⟨fun _ =>
      checkEq (match Cedarc.compilePolicySetEncoded [readAdults, writeOrOld] sampleSchema .full
          { hash := ByteArray.mk (Array.replicate 32 0) } with
        | .ok b => b.extract 0 8 == ByteArray.mk #[67, 69, 80, 65, 1, 0, 0, 0]
        | .error _ => false) true⟩
  ]

-- The decision path puts the actions of `threeSchema` whose branches have the same items in
-- one class, and the largest class last, with no test (COMPILER_DESIGN.md §8).

def delAct : EntityUID := uid "Action" "delete"
def threeSchema : Cedar.Validation.Schema :=
  Tests.Differential.schemaOf (mkEnv sampleEts [readAct, writeAct, delAct] "User" readAct "Doc")
/-- `sampleEntities` with the `delete` action entity, which `threeSchema`
    declares. -/
def threeEntities : Entities := mkEntities [
  entity "User" "alice" [admins] [("age", .prim (.int 30))] [],
  entity "User" "bob" [] [("age", .prim (.int 17))] [],
  entity "Group" "admins" [] [] [],
  entity "Doc" "readme" [] [("owner", .prim (.entityUID alice))] [("public", .prim (.bool true))],
  entity "Action" "read" [] [] [],
  entity "Action" "write" [] [] [],
  entity "Action" "delete" [] [] []
]
def aliceDeleteDoc : Request := mkRequest alice delAct doc
def bobDeleteDoc : Request := mkRequest bob delAct doc

/-- `permit(principal, action in [read, delete], resource)`. -/
def readOrDelete : Policy :=
  { whenPolicy "read-or-delete" (.lit (.bool true)) with
    actionScope := .actionInAny [readAct, delAct], condition := [] }

/-- The decision of the decision-only program for `threeSchema` is Cedar's on
    `req`, which must conform to one of its environments. -/
def threeAgrees (ps : Policies) (req : Request) : Bool :=
  threeSchema.environments.any (Tests.Differential.conformsTo · req threeEntities) &&
  match Packed.Store.ofEntities threeEntities, Cedarc.compileDecision ps threeSchema with
  | some store, .ok p => Packed.decideProg p req store == .ok (isAuthorized req threeEntities ps).decision
  | _, _ => false

/-- The number of action tests of the decision program of `ps`. -/
def actionTests (ps : Policies) : Option Nat :=
  match Cedarc.compileDecision ps threeSchema with
  | .ok p => some (actionTestCount p.prog)
  | .error _ => none

def classTests : TestSuite IO :=
  let reqs := [aliceReadDoc, bobReadDoc, aliceWriteDoc, aliceDeleteDoc, bobDeleteDoc]
  let sets : List Policies :=
    [[readOrDelete], [readAdults], [writeOrOld], [readAdults, writeOrOld, deadEverywhere],
     [readOrDelete, readAdults, writeOrOld]]
  suite "decision only: classes of actions" [
    test "every set agrees with Cedar on every action" ⟨fun _ =>
      checkEq (sets.all fun ps => reqs.all (threeAgrees ps)) true⟩,
    test "read and delete get the same branch: one test, for write" ⟨fun _ =>
      checkEq (actionTests [readOrDelete]) (some 1)⟩,
    test "write and delete drop read-adults: one test, for read" ⟨fun _ =>
      checkEq (actionTests [readAdults]) (some 1)⟩,
    test "the same code for every action: no test" ⟨fun _ =>
      checkEq (actionTests [whenPolicy "all" (ageAtLeast 18)]) (some 0)⟩,
    test "three different branches: two tests" ⟨fun _ =>
      -- no condition reads the action, so every `ldvar_ action` is a test
      let writeOld := { whenPolicy "write-old" (ageAtLeast 100) with
        actionScope := .actionScope (.eq writeAct) }
      let readYoung := { whenPolicy "read-any" (ageAtLeast 10) with
        actionScope := .actionScope (.eq readAct) }
      checkEq (actionTests [readYoung, writeOld]) (some 2)⟩
  ]

-- In `groupSchema`, `delete` is a member of the action group `write` (COMPILER_DESIGN.md §7).

open Cedar.Validation in
def groupSchema : Schema :=
  let entry (anc : List EntityUID) : ActionSchemaEntry :=
    { appliesToPrincipal := Set.singleton (ety "User"), appliesToResource := Set.singleton (ety "Doc"),
      ancestors := Set.make anc, context := Map.make [] }
  { ets := (readEnv).ets,
    acts := Map.make [(readAct, entry []), (writeAct, entry []), (delAct, entry [writeAct])] }

/-- `threeEntities`, with `delete` in `write`. -/
def groupEntities : Entities := mkEntities [
  entity "User" "alice" [admins] [("age", .prim (.int 30))] [],
  entity "User" "bob" [] [("age", .prim (.int 17))] [],
  entity "Group" "admins" [] [] [],
  entity "Doc" "readme" [] [("owner", .prim (.entityUID alice))] [("public", .prim (.bool true))],
  entity "Action" "read" [] [] [],
  entity "Action" "write" [] [] [],
  entity "Action" "delete" [writeAct] [] []
]

/-- The full response and the decision of the VM for `groupSchema` are Cedar's
    on `req`, which must conform to one of its environments. -/
def groupAgrees (ps : Policies) (req : Request) : Bool :=
  groupSchema.environments.any (Tests.Differential.conformsTo · req groupEntities) &&
  match Packed.Store.ofEntities groupEntities, Cedarc.compilePolicySet ps groupSchema .full,
    Cedarc.compilePolicySet ps groupSchema .decision with
  | some store, .ok cps, .ok dps =>
    let spec := isAuthorized req groupEntities ps
    Packed.isAuthorizedP cps req store == .ok spec && Packed.decideP dps req store == .ok spec.decision
  | _, _, _ => false

/-- The number of action tests of the full program of `ps`. -/
def fullActionLoads (ps : Policies) : Option Nat :=
  match Cedarc.compilePolicySet ps groupSchema .full with
  | .ok cps => some (actionTestCount cps.prog.prog)
  | .error _ => none

/-- `permit(principal, action in Action::"write", resource) when { 18 <= principal.age }`. -/
def inWriteAdults : Policy :=
  { whenPolicy "in-write-adults" (ageAtLeast 18) with actionScope := .actionScope (.mem writeAct) }
/-- `forbid(principal, action in [write], resource) when { principal.age < 18 }`, as
    `!(18 <= principal.age)`. -/
def noMinorWrites : Policy :=
  { whenPolicy "no-minor-writes" (.unaryApp .not (ageAtLeast 18)) with
    effect := .forbid, actionScope := .actionInAny [writeAct] }
/-- `permit(principal, action == Action::"delete", resource)`. -/
def anyDelete : Policy :=
  { whenPolicy "any-delete" (.lit (.bool true)) with
    actionScope := .actionScope (.eq delAct), condition := [] }

def hierarchyTests : TestSuite IO :=
  let reqs := [aliceReadDoc, bobReadDoc, aliceWriteDoc, mkRequest bob writeAct doc,
    aliceDeleteDoc, bobDeleteDoc]
  let sets : List Policies :=
    [[inWriteAdults], [noMinorWrites], [readOrDelete], [anyDelete, noMinorWrites],
     [inWriteAdults, noMinorWrites, readOrDelete, anyDelete, whenPolicy "all" (ageAtLeast 100)]]
  suite "full: the action hierarchy" [
    test "every set agrees with Cedar on every action" ⟨fun _ =>
      checkEq (sets.all fun ps => reqs.all (groupAgrees ps)) true⟩,
    test "write and delete share a class: one test, for read" ⟨fun _ =>
      -- the load of the test only: the scope holds for both actions of the
      -- class, so the policy's block there has its typing over the class
      -- (`classTyping`), where the scope is typed `true` and is not compiled
      checkEq (fullActionLoads [inWriteAdults]) (some 1)⟩,
    test "three classes: two tests, no scope evaluated" ⟨fun _ =>
      -- `action in [read, delete]` holds for read and delete, `action in
      -- [write]` for write and delete: the classes are {read}, {write} and
      -- {delete}, and in each the scopes of its policies hold, so only the two
      -- tests load the action
      checkEq (fullActionLoads [readOrDelete, noMinorWrites]) (some 2)⟩,
    test "a policy scoped to every action is not dispatched" ⟨fun _ =>
      checkEq (fullActionLoads [whenPolicy "all" (ageAtLeast 18)]) (some 0)⟩
  ]

-- A node whose first-evaluated descendant occurs again in it evaluates that descendant once and
-- copies its value (`dup`, COMPILER_DESIGN.md §4.4).

/-- `principal.age < 100 && 18 <= principal.age`: `principal.age` is evaluated
    first and occurs twice. -/
def ageBetween : Policy :=
  whenPolicy "age-between"
    (.and (.binaryApp .less (.getAttr (.var .principal) "age") (.lit (.int 100))) (ageAtLeast 18))

/-- `principal.age < 100 && (principal in admins || principal.age < 0)` with
    the second occurrence under a branch. -/
def ageOrAdmin : Policy :=
  whenPolicy "age-or-admin"
    (.and (.binaryApp .less (.getAttr (.var .principal) "age") (.lit (.int 100)))
      (.or (.binaryApp .mem (.var .principal) (.lit (.entityUID admins)))
        (.binaryApp .less (.getAttr (.var .principal) "age") (.lit (.int 0)))))

/-- The number of `dup` instructions of the full program of `ps`. -/
def dups (ps : Policies) : Option Nat :=
  match Cedarc.compilePolicySet ps sampleSchema .full with
  | .ok cps => some (cps.prog.prog.filter fun | .dupcel _ => true | _ => false).size
  | .error _ => none

def sharingTests : TestSuite IO :=
  let reqs := [aliceReadDoc, bobReadDoc, aliceWriteDoc]
  suite "shared subexpressions" [
    test "the sets agree with Cedar" ⟨fun _ =>
      checkEq ([[ageBetween], [ageOrAdmin], [ageBetween, ageOrAdmin, readAdults]].all fun ps =>
        reqs.all (mergedAgrees ps)) true⟩,
    -- `principal.age` is evaluated once, before the node, and each of its two
    -- occurrences is a copy
    test "principal.age is read once" ⟨fun _ => checkEq (dups [ageBetween]) (some 2)⟩,
    test "a copy under a branch" ⟨fun _ => checkEq (dups [ageOrAdmin]) (some 2)⟩,
    test "nothing to share" ⟨fun _ => checkEq (dups [readAdults]) (some 0)⟩
  ]

-- Policies pinned to a principal or a resource (`principal == User::"u3"`) run in a chain on the
-- request's UID, one `jmpact` on `principal` or `resource` (COMPILER_DESIGN.md §9).

def pinUsers : List EntityUID := (List.range 10).map fun i => uid "User" s!"u{i}"
def pinDocs : List EntityUID := (List.range 10).map fun i => uid "Doc" s!"d{i}"

/-- `sampleEntities` with the users `u0` to `u9` and the docs `d0` to `d9`. -/
def pinEntities : Entities := mkEntities (
  [ entity "User" "alice" [admins] [("age", .prim (.int 30))] [],
    entity "User" "bob" [] [("age", .prim (.int 17))] [],
    entity "Group" "admins" [] [] [],
    entity "Doc" "readme" [] [("owner", .prim (.entityUID alice))] [("public", .prim (.bool true))],
    entity "Action" "read" [] [] [],
    entity "Action" "write" [] [] [] ] ++
  (List.range 10).map (fun i =>
    entity "User" s!"u{i}" [] [("age", .prim (.int (Int64.ofNat (10 * i))))] []) ++
  (List.range 10).map (fun i =>
    entity "Doc" s!"d{i}" [] [("owner", .prim (.entityUID alice))] [("public", .prim (.bool true))]))

/-- `permit(principal == User::"u_i", action == read, resource) when { 20 <= principal.age }`,
    ten of them. -/
def pinnedPermits : Policies := pinUsers.zipIdx.map fun (u, i) =>
  { whenPolicy s!"permit-{i}" (ageAtLeast 20) with
    principalScope := .principalScope (.eq u), actionScope := .actionScope (.eq readAct) }

/-- `forbid(principal, action, resource == Doc::"d_j") when { principal.age < 18 }`, ten of them,
    as `!(18 <= principal.age)`. -/
def pinnedForbids : Policies := pinDocs.zipIdx.map fun (d, i) =>
  { whenPolicy s!"forbid-{i}" (.unaryApp .not (ageAtLeast 18)) with
    effect := .forbid, resourceScope := .resourceScope (.eq d) }

/-- The full response and the decision of the VM for `sampleSchema` are Cedar's on `req`. -/
def pinAgrees (ps : Policies) (req : Request) : Bool :=
  sampleSchema.environments.any (Tests.Differential.conformsTo · req pinEntities) &&
  match Packed.Store.ofEntities pinEntities, Cedarc.compilePolicySet ps sampleSchema .full,
    Cedarc.compilePolicySet ps sampleSchema .decision with
  | some store, .ok cps, .ok dps =>
    let spec := isAuthorized req pinEntities ps
    Packed.isAuthorizedP cps req store == .ok spec && Packed.decideP dps req store == .ok spec.decision
  | _, _, _ => false

/-- The number of `jmpact` on `v` in the full and the decision program of `ps`. -/
def pinChains (ps : Policies) (v : Var) : Option (Nat × Nat) :=
  let count (prog : Packed.PProgram) :=
    (prog.filter fun | .jmpact w .. => w == v | _ => false).size
  match Cedarc.compilePolicySet ps sampleSchema .full, Cedarc.compilePolicySet ps sampleSchema .decision with
  | .ok cps, .ok dps => some (count cps.prog.prog, count dps.prog.prog)
  | _, _ => none

def pinnedTests : TestSuite IO :=
  let reqs : List Request := [alice, bob, uid "User" "u0", uid "User" "u3", uid "User" "u9"].flatMap fun p =>
    [readAct, writeAct].flatMap fun a =>
      [doc, uid "Doc" "d0", uid "Doc" "d7"].map fun r => mkRequest p a r
  suite "policies pinned to a principal or a resource" [
    test "ten permits and ten forbids agree with Cedar" ⟨fun _ =>
      checkEq (reqs.all (pinAgrees (pinnedPermits ++ pinnedForbids))) true⟩,
    test "the permits alone, and the forbids alone, agree with Cedar" ⟨fun _ =>
      checkEq ([pinnedPermits, pinnedForbids].all fun ps => reqs.all (pinAgrees ps)) true⟩,
    test "the permits are one chain on the principal" ⟨fun _ =>
      checkEq ((pinChains pinnedPermits .principal).map fun c => c.1 == 1 && c.2 == 1) (some true)⟩,
    test "the forbids are a chain on the resource in each action's branch" ⟨fun _ =>
      checkEq ((pinChains pinnedForbids .resource).map fun c => decide (1 ≤ c.1 ∧ 1 ≤ c.2)) (some true)⟩,
    test "seven pinned policies are not indexed" ⟨fun _ =>
      checkEq (pinChains (pinnedPermits.take 7) .principal) (some (0, 0))⟩,
    test "a set with policies not pinned agrees with Cedar" ⟨fun _ =>
      let ps := pinnedPermits ++ [readAdults, writeOrOld] ++ pinnedForbids
      checkEq (reqs.all (pinAgrees ps)) true⟩
  ]

def tests : List (TestSuite IO) :=
  [exprTests, authTests, mergedTests, vmFailureTests, compilePolicySetTests, classTests,
   hierarchyTests, sharingTests, pinnedTests]

end Tests.Examples
