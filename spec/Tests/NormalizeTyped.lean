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
  Tests of the typing that `normMerged` rewrites along with the policy
  (`CedarcSpec/Exec/Normalize.lean`, `rassocPolicyM`, `splitPolicyM`;
  `Thm/Authorization/NormalizeTyped.lean`, `normMerged_typed`).

  For each policy, over the two environments of `sampleSchema` (`read`, `write`): the typing
  `normMerged` returns is, node by node and environment by environment, the one `mergedIn`
  computes on the policy it returns (`sameTyping`), the policy is rewritten where the case
  expects it, and the compiled set agrees with `isAuthorized` on the four requests of alice and
  bob reading and writing the document (`mergedAgrees`). The cases:

  * a condition whose conjuncts repeat a read (`principal.age`), nested to the right from the
    second conjunct; its first conjunct, `action == read`, is typed `tt` in `read` and `ff` in
    `write`, where the other conjuncts are dead;
  * a condition whose conjuncts repeat nothing, left as it is;
  * a safe prefix of two conjuncts then two entity reads, cut after the prefix (`splitPolicy`);
  * an `unless` condition that repeats a read;
  * three conditions, the first and the last rewritten;
  * a conjunct that does not typecheck in `write` (`context.flag` of `flagSchema`): the typing
    pass rejects the policy, so `normMerged` never sees it.
-/
import Tests.Examples
import CedarcSpec.Exec.Authorizer
import UnitTest.Run

namespace Tests.NormalizeTyped

open Cedar.Spec Cedar.Validation
open Cedarx Cedarc Cedarc.Merged
open UnitTest
open Tests.Util Tests.Examples

mutual

/-- The annotations of a typing, node by node in preorder. -/
def flat : MTypedExpr → List (List Merged.Ann)
  | .lit _ as | .var _ as => [as]
  | .ite a b c as => as :: (flat a ++ flat b ++ flat c)
  | .and a b as | .or a b as | .binaryApp _ a b as => as :: (flat a ++ flat b)
  | .unaryApp _ a as | .getAttr a _ as | .hasAttr a _ as | .extHasAttr a _ _ as => as :: flat a
  | .set xs as | .call _ xs as => as :: flatList xs
  | .record axs as => as :: flatFields axs

def flatList : List MTypedExpr → List (List Merged.Ann)
  | [] => []
  | x :: xs => flat x ++ flatList xs

def flatFields : List (Attr × MTypedExpr) → List (List Merged.Ann)
  | [] => []
  | (_, x) :: axs => flat x ++ flatFields axs

end

/-- The two typings are of the same expression and have the same annotations. -/
def sameTyping (m₁ m₂ : MTypedExpr) : Bool :=
  MTypedExpr.untyped m₁ == MTypedExpr.untyped m₂ && flat m₁ == flat m₂

def envs : List TypeEnv := sampleSchema.environments

def pr : Expr := .var .principal
def age : Expr := .getAttr pr "age"
def ageLt (n : Int64) : Expr := .binaryApp .less age (eInt n)
def isAlice : Expr := .binaryApp .eq pr (eUid "User" "alice")
def ownerIsP : Expr := .binaryApp .eq (.getAttr (.var .resource) "owner") pr

/-- `action == read && principal.age < 60 && principal in admins && 18 <= principal.age`. -/
def sharedBody : Expr := .and (.and (.and (actionIs readAct) (ageLt 60)) inAdmins) (ageAtLeast 18)

/-- `action == read && 18 <= principal.age`. -/
def plainBody : Expr := .and (actionIs readAct) (ageAtLeast 18)

/-- `principal == alice && action == read && 18 <= principal.age && resource.owner == principal`:
    two safe conjuncts, then two that read an entity. -/
def prefixBody : Expr := .and (.and (.and isAlice (actionIs readAct)) (ageAtLeast 18)) ownerIsP

/-- `action == write && principal.age < 10 && principal in admins && 90 <= principal.age`. -/
def unlessBody : Expr := .and (.and (.and (actionIs writeAct) (ageLt 10)) inAdmins) (ageAtLeast 90)

def withConds (id : String) (cs : List Condition) : Policy :=
  { whenPolicy id (eBool true) with condition := cs }

def shared : Policy := whenPolicy "shared" sharedBody
def plain : Policy := whenPolicy "plain" plainBody
def prefixed : Policy := whenPolicy "prefixed" prefixBody
def unlessP : Policy := withConds "unless" [{ kind := .unless, body := unlessBody }]
def several : Policy := withConds "several"
  [{ kind := .when, body := sharedBody }, { kind := .when, body := plainBody },
   { kind := .unless, body := unlessBody }]

/-- `principal.age < 60 && context.flag && 18 <= principal.age`: `context.flag` does not
    typecheck in `write`, where the context of `flagSchema` is empty. -/
def flagged : Policy :=
  whenPolicy "flagged" (.and (.and (ageLt 60) (.getAttr (.var .context) "flag")) (ageAtLeast 18))

/-- `normMerged` on `p` with its typing over `envs`: the policy returned, whether its typing is
    the one `mergedIn` computes for it, and whether the policy changed. -/
def check (p : Policy) : Option (Policy × Bool × Bool) :=
  match mergedIn p envs with
  | .error _ => none
  | .ok m =>
    let (q, m') := Normalize.normMerged p m
    match mergedIn q envs with
    | .ok m'' => some (q, sameTyping m' m'', q.toExpr != p.toExpr)
    | .error _ => none

def bodies (p : Policy) : List Expr := p.condition.map (·.body)

def requests : List Request := [aliceReadDoc, bobReadDoc, aliceWriteDoc, mkRequest bob writeAct doc]

def agrees (p : Policy) : Bool := requests.all (mergedAgrees [p] ·)

def caseTests (name : String) (p : Policy) (rewritten : Bool) (expect : List Expr) : TestCase IO :=
  test name ⟨fun _ =>
    checkEq ((check p).map fun (q, same, changed) => (same, changed, bodies q == expect), agrees p)
      (some (true, rewritten, true), true)⟩

def tests : List (TestSuite IO) := [
  suite "normMerged rewrites the typing with the policy" [
    caseTests "a repeated read: nested to the right from the second conjunct" shared true
      [.and (actionIs readAct) (.and (ageLt 60) (.and inAdmins (ageAtLeast 18)))],
    caseTests "no repeated read: left as it is" plain false [plainBody],
    caseTests "a safe prefix of two conjuncts: cut after it" prefixed true
      [.and (.and isAlice (actionIs readAct)) (.and (ageAtLeast 18) ownerIsP)],
    caseTests "an unless condition with a repeated read" unlessP true
      [.and (actionIs writeAct) (.and (ageLt 10) (.and inAdmins (ageAtLeast 90)))],
    caseTests "three conditions, the first and the last rewritten" several true
      [.and (actionIs readAct) (.and (ageLt 60) (.and inAdmins (ageAtLeast 18))), plainBody,
       .and (actionIs writeAct) (.and (ageLt 10) (.and inAdmins (ageAtLeast 90)))],
    test "sameTyping tells the typing of the policy from that of the rewritten one" ⟨fun _ =>
      checkEq (match mergedIn shared envs with
        | .ok m => sameTyping m (Normalize.normMerged shared m).2
        | .error _ => true) false⟩,
    test "the first conjunct is typed tt in read and ff in write" ⟨fun _ =>
      checkEq (envs.map fun env => typeIn env (actionIs readAct))
        [some (.bool .tt), some (.bool .ff)]⟩,
    test "a conjunct that does not typecheck in write is rejected by the typing pass" ⟨fun _ =>
      checkEq ((mergedIn flagged flagSchema.environments).isOk,
        (typePolicies [flagged] flagSchema).isOk,
        (compilePolicySet [flagged] flagSchema .full).isOk) (false, false, false)⟩
  ]
]

end Tests.NormalizeTyped
