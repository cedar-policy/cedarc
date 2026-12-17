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
  CedarcSpec.Thm.MergedTyping — top-level theorems: the merged
  typing computes Cedar's `typeOf` in every environment (`docs/COMPILER_DESIGN.md` §3, §11.1).

  `atype env x c` is the walk of `Exec/MergedTyping.lean`. Its root annotation
  is what Cedar's typechecker returns on `x` with `env`'s action substituted,
  errors included (`atype_agrees`). `mergedIn p envs` merges the trees of
  the environments `envs` (`policyTypings p schema` is those of a schema); their root
  annotations are the slim forms (`slimAnn`) of those results (`merged_root_anns`). The policy-level check that `mergedIn`
  performs succeeds exactly when `typecheckPolicy` does (`checkTyping_agrees`), so it
  only accepts policies that typecheck in every environment (`mergedIn_typechecks`);
  `typePolicies` calls `mergedInC`, which types each node once per class of environments and is
  `mergedIn` over the environments of the schema (`mergedInC_eq`, `typePolicies_eq_ref`;
  `Thm/MergedTyping/Classes.lean`). Lemmas: `Thm/MergedTyping/Agree.lean`.
-/
import CedarcSpec.Thm.MergedTyping.Agree
import CedarcSpec.Thm.MergedTyping.Classes

open Cedarx

namespace Cedarc.Thm
open Cedar.Spec Cedar.Validation
open Cedarc.Merged Cedarx.Packed

/-- The walk records `typeOf` at its root: on `x` with `env`'s action
    substituted, under capabilities `c`, in `env`. -/
theorem atype_agrees (env : TypeEnv) (x : Expr) (c : Capabilities) :
    (atype env x c).ann = some (typeOf (substituteAction env.reqty.action x) c env) :=
  Proof.Merged.atype_ann env x c

/-- The root of the merged typing of `p` holds, for each environment of the
    schema in order, the slim form (`slimAnn`) of `typeOf` on `p.toExpr` with that
    environment's action substituted: the expression `typecheckPolicy p env` types. -/
theorem merged_root_anns (p : Policy) (schema : Schema) :
    (merge p.toExpr (policyTypings p schema)).anns =
      schema.environments.map fun env =>
        slimAnn (some (typeOf (substituteAction env.reqty.action p.toExpr) ∅ env)) := by
  rw [Proof.Merged.merge_anns]
  simp only [Proof.policyTypings_eq, List.map_map]
  congr 1
  funext env
  exact Proof.Merged.atype_sann env p.toExpr ∅

/-- The check `mergedIn` performs on `p`'s typing in `env` succeeds iff
    `typecheckPolicy p env` does. -/
theorem checkTyping_agrees (p : Policy) (env : TypeEnv) :
    checkTyping p env (atype env p.toExpr ∅) = .ok () ↔ ∃ tx, typecheckPolicy p env = .ok tx :=
  Proof.Merged.checkTyping_ok_iff p env

/-- The merged typing of a policy over some environments exists only if the policy typechecks
    in every one of them; with the environments of the schema, this is the check of
    `typePolicies`. -/
theorem mergedIn_typechecks {p : Policy} {envs : List TypeEnv} {m : MTypedExpr}
    (h : mergedIn p envs = .ok m) :
    ∀ env ∈ envs, ∃ tx, typecheckPolicy p env = .ok tx :=
  Proof.Merged.mergedIn_typechecks h

end Cedarc.Thm
