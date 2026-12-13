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
  CedarcSpec.Thm.Authorization.ResponseP — Cedar's response is read
  off the status array.

  The full program leaves `stat p.toExpr req es` in slot `i` for policy `i`
  (`Thm/Pass/Full.lean`). `responseOf` (`CedarxSpec/Exec/Authorizer.lean`) turns
  the header and the statuses into a `Response`. `responseOf_stat` says that on
  those statuses it is `isAuthorized`: the lists of satisfied forbids, satisfied
  permits and erroring policies that `isAuthorized` filters out of `ps` are the
  ones `statusLists` reads off the statuses.

  A module, so that it can unfold `responseOf` and Cedar's authorizer.
-/
module

public import CedarcSpec.Exec.Authorizer
public import CedarxSpec.Exec.Authorizer
public import CedarcSpec.Semantics.IRSem
public import Cedar.Spec.Authorizer
import all CedarxSpec.Exec.Bytecode
import all CedarcSpec.Exec.Authorizer
import all CedarxSpec.Exec.Authorizer
import all CedarcSpec.Semantics.IRSem
import all Cedar.Spec.Authorizer

open Cedarx

namespace Cedarc.Proof
open Cedar.Spec Cedar.Data
open Cedarx.Packed Cedarx.InstrSem Cedarc.Compiler Cedarc.IR

theorem errStatus_ne (e : Error) : errStatus e ≠ 0 ∧ errStatus e ≠ 1 := by
  cases e <;> simp [errStatus]

/-- The lists of `isAuthorized`, read off the statuses of the policies. -/
public theorem statusLists_stat (req : Request) (es : Entities) :
    ∀ ps : Policies,
    statusLists (ps.map fun p => (p.id, p.effect)) (ps.map fun p => stat p.toExpr req es) =
      (ps.filterMap (satisfiedWithEffect .forbid · req es),
       ps.filterMap (satisfiedWithEffect .permit · req es),
       ps.filterMap (errored · req es))
  | [] => rfl
  | p :: ps => by
    have ih := statusLists_stat req es ps
    rw [List.map_cons, List.map_cons, statusLists, ih]
    simp only [List.filterMap_cons, satisfiedWithEffect, satisfied, errored, hasError]
    by_cases ht : evaluate p.toExpr req es = .ok (.prim (.bool true))
    · have hs : stat p.toExpr req es = 1 := by simp [stat, ht]
      cases hef : p.effect <;> simp [hs, ht]
    · by_cases hr : ∃ e, evaluate p.toExpr req es = .error e
      · obtain ⟨e, he⟩ := hr
        obtain ⟨h0, h1⟩ := errStatus_ne e
        have hs : stat p.toExpr req es = errStatus e := by simp [stat, he]
        simp [hs, he, h0, h1]
      · have hs : stat p.toExpr req es = 0 := by
          unfold stat
          split
          · rename_i h; exact absurd h ht
          · rfl
          · rename_i e h; exact absurd ⟨e, h⟩ hr
        have hok : ∃ v, evaluate p.toExpr req es = .ok v := by
          cases h : evaluate p.toExpr req es with
          | error e => exact absurd ⟨e, h⟩ hr
          | ok v => exact ⟨v, rfl⟩
        obtain ⟨v, hv⟩ := hok
        have hvn : v ≠ Value.prim (Prim.bool true) := fun h => ht (hv ▸ h ▸ rfl)
        simp [hs, hv, hvn]

/-- On the statuses of the policies of `ps`, `responseOf` is `isAuthorized`. -/
public theorem responseOf_stat (req : Request) (es : Entities) (ps : Policies) :
    responseOf (ps.map fun p => (p.id, p.effect)) (ps.map fun p => stat p.toExpr req es) =
      isAuthorized req es ps := by
  unfold responseOf
  rw [statusLists_stat]
  unfold isAuthorized satisfiedPolicies errorPolicies
  rfl

/-- Without templates, `isAuthorizedP` runs the main program only. -/
@[simp] public theorem isAuthorizedP_noTemplates {cps : PCompiledPolicySet} {req : Request}
    {store : Store} (h : cps.templates = []) :
    isAuthorizedP cps req store =
      match cps.kind with
      | .full => (runProg cps.prog req store).map fun res => responseOf cps.policies res.toList
      | .decision => .error .wrongKind := by
  unfold isAuthorizedP
  cases cps.kind <;> simp [h]

/-- Without templates, `decideP` runs the main program only. -/
@[simp] public theorem decideP_noTemplates {cps : PCompiledPolicySet} {req : Request}
    {store : Store} (h : cps.templates = []) :
    decideP cps req store =
      match cps.kind with
      | .decision => decideProg cps.prog req store
      | .full => .error .wrongKind := by
  unfold decideP
  cases cps.kind <;> simp [h]

end Cedarc.Proof