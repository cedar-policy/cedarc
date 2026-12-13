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
  Tests of the conditions whose conjuncts are nested to the right (`CedarcSpec/Exec/Normalize.lean`).

  A condition `P && A && B && C` is nested to the left, so `compileAt` shares only what `P`
  evaluates first. If a later conjunct repeats a node of the leftmost path of one that is not
  the first (here `context.net.geo.country`, read by `A` and by `C`), `normMerged` nests the
  conjuncts from that one to the right, `P && (A && (B && C))`, and the node that holds `A` and
  what follows shares the read.

  * `normMerged` rewrites the policy with the shared read to `P && (A && (B && C))`, and leaves a policy
    whose conjuncts share nothing, and one whose shared node is cheap, as it is;
  * the decision code of the rewritten policy reads `country` once and has a `dup`, and that of
    the policy as given reads it twice and has none;
  * the compiled programs agree with `isAuthorized` on requests that make each conjunct true and
    false (`Tests.Differential.packedDecisionAgrees`: both kinds, both modes).
-/
import Tests.Safe
import CedarcSpec.Exec.Authorizer
import UnitTest.Run

namespace Tests.Normalize

open Cedar.Spec
open Cedarx Cedarc
open UnitTest
open Tests.Util Tests.ExtAndMore Tests.Safe

def country : Expr := ctxAt ["net", "geo", "country"]

def conjP : Expr := .binaryApp .contains (ctxAt ["flags"]) (eStr "a")
def conjA : Expr := .binaryApp .eq country (eStr "US")
def conjB : Expr := .binaryApp .less (ctxAt ["count"]) (eInt 5)
def conjC : Expr := .binaryApp .eq country (eStr "FR")

/-- `P && A && B && C`, nested to the left, with a node shared by `A` and `C`. -/
def shared : Expr := .and (.and (.and conjP conjA) conjB) conjC

/-- `P && A && B` where no conjunct repeats a node of another. -/
def disjoint : Expr := .and (.and conjP conjA) conjB

/-- The conjuncts repeat only `context.count`, which costs three. -/
def cheap : Expr :=
  .and (.and (.and conjP (.binaryApp .less (ctxAt ["count"]) (eInt 5))) conjA)
    (.binaryApp .less (eInt 0) (ctxAt ["count"]))

def envs : List Cedar.Validation.TypeEnv := (Tests.Differential.schemaOf safeEnv).environments

/-- The policy `normMerged` returns for `p`. -/
def normed (p : Policy) : Option Policy :=
  match mergedIn p envs with
  | .ok m => some (Normalize.normMerged p m).1
  | .error _ => none

/-- The body of the first condition of the policy `normMerged` returns. -/
def bodyAfter (e : Expr) : Option Expr :=
  (normed (policy "p" e)).bind fun q => q.condition.head?.map (·.body)

/-- The instructions of the decision code of `ps`. -/
def instrs (ps : Policies) : Except String (Array Instr) := do
  let ms ← ps.mapM (mergedIn · envs)
  let cp ← IR.assemble 1 (DecisionPath.codeOf envs (ps.zip ms))
  .ok cp.instrs

def countOf (ps : Policies) (f : Instr → Bool) : Option Nat :=
  match instrs ps with
  | .ok is => some (is.filter f).size
  | .error _ => none

def isCountry : Instr → Bool | .getAttr "country" _ => true | _ => false
def isDup : Instr → Bool | .dup _ => true | _ => false

def given : Policies := [policy "p" shared]
def rewritten : Policies := given.filterMap normed

def tests : List (TestSuite IO) := [
  suite "conjuncts that repeat a node are nested to the right" [
    test "P && A && B && C, with a node of A in C, becomes P && (A && (B && C))" ⟨fun _ =>
      checkEq (bodyAfter shared == some (.and conjP (.and conjA (.and conjB conjC)))) true⟩,
    test "conjuncts that share nothing are left as they are" ⟨fun _ =>
      checkEq (bodyAfter disjoint == some disjoint) true⟩,
    test "a repeated node that costs three is not shared" ⟨fun _ =>
      checkEq (bodyAfter cheap == some cheap) true⟩,
    test "the code of the policy as given reads country twice and has no dup" ⟨fun _ =>
      checkEq (countOf given isCountry, countOf given isDup) (some 2, some 0)⟩,
    test "the code of the rewritten policy reads country once and has a dup" ⟨fun _ =>
      checkEq ((countOf rewritten isCountry), (countOf rewritten isDup).any (· ≥ 1)) (some 1, true)⟩,
    test "the compiled policy set agrees with isAuthorized" ⟨fun _ =>
      checkEq (safeReqs.all fun r =>
        Tests.Differential.packedDecisionAgrees safeEnv r safeEntities given) true⟩
  ]
]

end Tests.Normalize
