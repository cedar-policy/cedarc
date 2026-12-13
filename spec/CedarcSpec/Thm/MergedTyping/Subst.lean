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
  CedarcSpec.Thm.MergedTyping.Subst — substituting the action once per environment.

  `substituteAction` commutes with every constructor except `var .action` (`subst_*`). The
  compiler's walk `atypeAll` substitutes once per environment at the root and splits the
  substituted expression in step with `x`; `Thm/MergedTyping/All.lean` uses these lemmas to
  show that it hands each combinator what `atype` hands it, `subst env xᵢ`.
  `policyTypings_eq` states `policyTypings` with `atype`, the form the other proofs use.
-/
module

public import CedarcSpec.Exec.Policy
import all CedarcSpec.Exec.MergedTyping
import all CedarcSpec.Exec.Policy
import all Cedar.Validation.Validator
import Cedar.Thm.Data.List

namespace Cedarc.Proof.Merged
open Cedar.Spec Cedar.Validation
open Cedarc.Merged

/-! ### `substituteAction` commutes with the constructors -/

public theorem subst_lit (env : TypeEnv) (p : Prim) : subst env (.lit p) = .lit p := by
  simp [subst, substituteAction, mapOnVars]

public theorem subst_action (env : TypeEnv) :
    subst env (.var .action) = .lit (.entityUID env.reqty.action) := by
  simp [subst, substituteAction, mapOnVars]

public theorem subst_var (env : TypeEnv) (v : Var) (h : v ≠ .action) : subst env (.var v) = .var v := by
  cases v <;> simp_all [subst, substituteAction, mapOnVars]

public theorem subst_ite (env : TypeEnv) (x₁ x₂ x₃ : Expr) :
    subst env (.ite x₁ x₂ x₃) = .ite (subst env x₁) (subst env x₂) (subst env x₃) := by
  simp [subst, substituteAction, mapOnVars]

public theorem subst_and (env : TypeEnv) (x₁ x₂ : Expr) :
    subst env (.and x₁ x₂) = .and (subst env x₁) (subst env x₂) := by
  simp [subst, substituteAction, mapOnVars]

public theorem subst_or (env : TypeEnv) (x₁ x₂ : Expr) :
    subst env (.or x₁ x₂) = .or (subst env x₁) (subst env x₂) := by
  simp [subst, substituteAction, mapOnVars]

public theorem subst_unaryApp (env : TypeEnv) (op : UnaryOp) (x₁ : Expr) :
    subst env (.unaryApp op x₁) = .unaryApp op (subst env x₁) := by
  simp [subst, substituteAction, mapOnVars]

public theorem subst_binaryApp (env : TypeEnv) (op : BinaryOp) (x₁ x₂ : Expr) :
    subst env (.binaryApp op x₁ x₂) = .binaryApp op (subst env x₁) (subst env x₂) := by
  simp [subst, substituteAction, mapOnVars]

public theorem subst_hasAttr (env : TypeEnv) (x₁ : Expr) (a : Attr) :
    subst env (.hasAttr x₁ a) = .hasAttr (subst env x₁) a := by
  simp [subst, substituteAction, mapOnVars]

public theorem subst_extHasAttr (env : TypeEnv) (x₁ : Expr) (a : Attr) (as : List Attr) :
    subst env (.extHasAttr x₁ a as) = .extHasAttr (subst env x₁) a as := by
  simp [subst, substituteAction, mapOnVars]

public theorem subst_getAttr (env : TypeEnv) (x₁ : Expr) (a : Attr) :
    subst env (.getAttr x₁ a) = .getAttr (subst env x₁) a := by
  simp [subst, substituteAction, mapOnVars]

public theorem subst_set (env : TypeEnv) (xs : List Expr) :
    subst env (.set xs) = .set (xs.map (subst env)) := by
  simp only [subst, substituteAction]
  rw [mapOnVars]
  congr 1
  exact List.map₁_eq_map (mapOnVars _) xs

public theorem subst_call (env : TypeEnv) (xfn : ExtFun) (xs : List Expr) :
    subst env (.call xfn xs) = .call xfn (xs.map (subst env)) := by
  simp only [subst, substituteAction]
  rw [mapOnVars]
  congr 1
  exact List.map₁_eq_map (mapOnVars _) xs

public theorem subst_record (env : TypeEnv) (axs : List (Attr × Expr)) :
    subst env (.record axs) = .record (axs.map fun (a, x) => (a, subst env x)) := by
  simp only [subst, substituteAction]
  rw [mapOnVars]
  congr 1
  exact List.map₂_eq_map (fun (ax : Attr × Expr) => (ax.1, mapOnVars _ ax.2))

end Cedarc.Proof.Merged

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation
open Cedarc.Merged Cedarc.Proof.Merged

/-- `policyTypings` is the `atype` tree of each environment. -/
public theorem policyTypings_eq (p : Policy) (schema : Schema) :
    policyTypings p schema = schema.environments.map fun env => atype env p.toExpr ∅ := by
  rw [policyTypings]

end Cedarc.Proof
