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
  CedarcSpec.Thm.MergedTyping.Classes — typing by classes of environments.

  The combinators of Cedar's typechecker read of an environment only `ets`, `acts` and, in
  `typeOfVar`, the field of `reqty` that the variable names (`typeOfLit_env_congr` and the
  lemmas after it). So `atype env x c` is the same tree for two environments with equal `ets` and
  `acts` that agree on the fields `varsOf x` (`atype_congr`). `atypeC` types each node once per
  class of environments that agree in this sense. Its `MTypedExpr` is that of `atypeAll` on the
  environments (`atypeC_eq`), so `mergedInC p schema` is `mergedIn p schema.environments`
  (`mergedInC_eq`) and `typePolicies` is unchanged in meaning (`typePolicies_eq_ref`).
-/
module

public import CedarcSpec.Thm.MergedTyping.All
import all CedarcSpec.Thm.MergedTyping.All
import all CedarcSpec.Exec.MergedTyping
import all CedarcSpec.Exec.Policy
import all Cedar.Validation.Typechecker
import all Cedar.Validation.Types
import all Cedar.Validation.Validator

namespace Cedarc.Proof.Merged
open Cedar.Spec Cedar.Validation
open Cedarc.Merged

/-! ### Environments that agree -/

/-- The environments have the same entity and action schema. -/
public def EA (env env' : TypeEnv) : Prop := env.ets = env'.ets ∧ env.acts = env'.acts

/-- The environments agree on the fields of `reqty` named by `vs`. -/
public def PA (vs : VarSet) (env env' : TypeEnv) : Prop :=
  (vs.principal = true → env.reqty.principal = env'.reqty.principal) ∧
  (vs.action = true → env.reqty.action = env'.reqty.action) ∧
  (vs.resource = true → env.reqty.resource = env'.reqty.resource) ∧
  (vs.context = true → env.reqty.context = env'.reqty.context)

theorem projAgree_iff (vs : VarSet) (env env' : TypeEnv) :
    projAgree vs env env' = true ↔ PA vs env env' := by
  simp only [projAgree, PA, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases h1 with h1 | h1; · simp [h1] at h
      · exact h1
    · rcases h2 with h2 | h2; · simp [h2] at h
      · exact h2
    · rcases h3 with h3 | h3; · simp [h3] at h
      · exact h3
    · rcases h4 with h4 | h4; · simp [h4] at h
      · exact h4
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · cases hv : vs.principal
      · exact Or.inl rfl
      · exact Or.inr (h1 hv)
    · cases hv : vs.action
      · exact Or.inl rfl
      · exact Or.inr (h2 hv)
    · cases hv : vs.resource
      · exact Or.inl rfl
      · exact Or.inr (h3 hv)
    · cases hv : vs.context
      · exact Or.inl rfl
      · exact Or.inr (h4 hv)

theorem PA.refl (vs : VarSet) (env : TypeEnv) : PA vs env env :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem PA.symm {vs : VarSet} {env env' : TypeEnv} (h : PA vs env env') : PA vs env' env :=
  ⟨fun hv => (h.1 hv).symm, fun hv => (h.2.1 hv).symm, fun hv => (h.2.2.1 hv).symm,
    fun hv => (h.2.2.2 hv).symm⟩

theorem PA.trans {vs : VarSet} {a b c : TypeEnv} (h : PA vs a b) (h' : PA vs b c) :
    PA vs a c :=
  ⟨fun hv => (h.1 hv).trans (h'.1 hv), fun hv => (h.2.1 hv).trans (h'.2.1 hv),
    fun hv => (h.2.2.1 hv).trans (h'.2.2.1 hv), fun hv => (h.2.2.2 hv).trans (h'.2.2.2 hv)⟩

theorem PA.left {vs vs' : VarSet} {env env' : TypeEnv} (h : PA (vs.union vs') env env') :
    PA vs env env' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun hv => h1 ?_, fun hv => h2 ?_, fun hv => h3 ?_, fun hv => h4 ?_⟩ <;>
    simp [VarSet.union, hv]

theorem PA.right {vs vs' : VarSet} {env env' : TypeEnv} (h : PA (vs.union vs') env env') :
    PA vs' env env' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun hv => h1 ?_, fun hv => h2 ?_, fun hv => h3 ?_, fun hv => h4 ?_⟩ <;>
    simp [VarSet.union, hv]

theorem EA.refl (env : TypeEnv) : EA env env := ⟨rfl, rfl⟩

/-! ### The combinators read `ets` and `acts` -/

public theorem typeOfLit_env_congr (p : Prim) {env env' : TypeEnv} (h : EA env env') :
    typeOfLit p env = typeOfLit p env' := by
  rcases env with ⟨a, b, c⟩; rcases env' with ⟨a', b', c'⟩
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := h
  rfl

public theorem typeOfVar_proj_congr (v : Var) {env env' : TypeEnv}
    (h : PA (varsOf (.var v)) env env') : typeOfVar v env = typeOfVar v env' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases v <;> simp_all [typeOfVar, varsOf]

theorem typeOfInₑ_env_congr (ety₁ ety₂ : EntityType) (x₁ x₂ : Expr) {env env' : TypeEnv}
    (h : EA env env') : typeOfInₑ ety₁ ety₂ x₁ x₂ env = typeOfInₑ ety₁ ety₂ x₁ x₂ env' := by
  rcases env with ⟨a, b, c⟩; rcases env' with ⟨a', b', c'⟩
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := h
  rfl

theorem typeOfInₛ_env_congr (ety₁ ety₂ : EntityType) (x₁ x₂ : Expr) {env env' : TypeEnv}
    (h : EA env env') : typeOfInₛ ety₁ ety₂ x₁ x₂ env = typeOfInₛ ety₁ ety₂ x₁ x₂ env' := by
  rcases env with ⟨a, b, c⟩; rcases env' with ⟨a', b', c'⟩
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := h
  rfl

theorem typeOfHasTag_env_congr (ety : EntityType) (x t : Expr) (c : Capabilities)
    {env env' : TypeEnv} (h : EA env env') :
    typeOfHasTag ety x t c env = typeOfHasTag ety x t c env' := by
  rcases env with ⟨a, b, c⟩; rcases env' with ⟨a', b', c'⟩
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := h
  rfl

theorem typeOfGetTag_env_congr (ety : EntityType) (x t : Expr) (c : Capabilities)
    {env env' : TypeEnv} (h : EA env env') :
    typeOfGetTag ety x t c env = typeOfGetTag ety x t c env' := by
  rcases env with ⟨a, b, c⟩; rcases env' with ⟨a', b', c'⟩
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := h
  rfl

public theorem typeOfBinaryApp_env_congr (op : BinaryOp) (ty₁ ty₂ : TypedExpr) (x₁ x₂ : Expr)
    (c : Capabilities) {env env' : TypeEnv} (h : EA env env') :
    typeOfBinaryApp op ty₁ ty₂ x₁ x₂ c env = typeOfBinaryApp op ty₁ ty₂ x₁ x₂ c env' := by
  unfold typeOfBinaryApp
  simp only [typeOfInₑ_env_congr _ _ _ _ h, typeOfInₛ_env_congr _ _ _ _ h,
    typeOfHasTag_env_congr _ _ _ _ h, typeOfGetTag_env_congr _ _ _ _ h]

public theorem typeOfHasAttr_env_congr (ty : TypedExpr) (x : Expr) (a : Attr) (c : Capabilities)
    {env env' : TypeEnv} (h : EA env env') :
    typeOfHasAttr ty x a c env = typeOfHasAttr ty x a c env' := by
  rcases env with ⟨a', b, c'⟩; rcases env' with ⟨a'', b', c''⟩
  obtain ⟨rfl, rfl⟩ : a' = a'' ∧ b = b' := h
  rfl

public theorem typeOfGetAttr_env_congr (ty : TypedExpr) (x : Expr) (a : Attr) (c : Capabilities)
    {env env' : TypeEnv} (h : EA env env') :
    typeOfGetAttr ty x a c env = typeOfGetAttr ty x a c env' := by
  rcases env with ⟨a', b, c'⟩; rcases env' with ⟨a'', b', c''⟩
  obtain ⟨rfl, rfl⟩ : a' = a'' ∧ b = b' := h
  rfl

theorem typeOfExtHasAttrLoop_env_congr {env env' : TypeEnv} (h : EA env env') :
    ∀ (attrs : List Attr) (curTy : TypedExpr) (curExpr : Expr) (prevAttr : Attr)
      (acc c : Capabilities),
    typeOfExtHasAttrLoop curTy curExpr prevAttr acc c env attrs =
      typeOfExtHasAttrLoop curTy curExpr prevAttr acc c env' attrs
  | [], _, _, _, _, _ => rfl
  | attr :: rest, curTy, curExpr, prevAttr, acc, c => by
    simp only [typeOfExtHasAttrLoop, typeOfGetAttr_env_congr _ _ _ _ h,
      typeOfHasAttr_env_congr _ _ _ _ h]
    simp only [typeOfExtHasAttrLoop_env_congr h rest]

public theorem typeOfExtHasAttr_env_congr {env env' : TypeEnv} (h : EA env env') :
    ∀ (attrs : List Attr) (ty₁ : TypedExpr) (x₁ : Expr) (c : Capabilities),
    typeOfExtHasAttr ty₁ x₁ attrs c env = typeOfExtHasAttr ty₁ x₁ attrs c env'
  | [], _, _, _ => rfl
  | [a], ty₁, x₁, c => by
    simp only [typeOfExtHasAttr, typeOfHasAttr_env_congr _ _ _ _ h]
  | a :: b :: rest, ty₁, x₁, c => by
    simp only [typeOfExtHasAttr, typeOfHasAttr_env_congr _ _ _ _ h,
      typeOfGetAttr_env_congr _ _ _ _ h]
    simp only [typeOfExtHasAttr_env_congr h (b :: rest)]

/-! ### The substituted expression -/

mutual

/-- `subst env x` depends on `env` only through `reqty.action`, and only if `x` has the variable. -/
public theorem subst_congr : ∀ (x : Expr) {env env' : TypeEnv},
    PA (varsOf x) env env' → subst env x = subst env' x
  | .lit p, _, _, _ => by rw [subst_lit, subst_lit]
  | .var .action, env, env', h => by
    rw [subst_action, subst_action, h.2.1 (by simp [varsOf])]
  | .var .principal, env, env', _ => by rw [subst_var _ _ (by decide), subst_var _ _ (by decide)]
  | .var .resource, env, env', _ => by rw [subst_var _ _ (by decide), subst_var _ _ (by decide)]
  | .var .context, env, env', _ => by rw [subst_var _ _ (by decide), subst_var _ _ (by decide)]
  | .ite x₁ x₂ x₃, env, env', h => by
    rw [subst_ite, subst_ite, subst_congr x₁ h.left.left, subst_congr x₂ h.left.right,
      subst_congr x₃ h.right]
  | .and x₁ x₂, env, env', h => by
    rw [subst_and, subst_and, subst_congr x₁ h.left, subst_congr x₂ h.right]
  | .or x₁ x₂, env, env', h => by
    rw [subst_or, subst_or, subst_congr x₁ h.left, subst_congr x₂ h.right]
  | .unaryApp op x₁, env, env', h => by
    rw [subst_unaryApp, subst_unaryApp, subst_congr x₁ h]
  | .binaryApp op x₁ x₂, env, env', h => by
    rw [subst_binaryApp, subst_binaryApp, subst_congr x₁ h.left, subst_congr x₂ h.right]
  | .hasAttr x₁ a, env, env', h => by
    rw [subst_hasAttr, subst_hasAttr, subst_congr x₁ h]
  | .extHasAttr x₁ a as, env, env', h => by
    rw [subst_extHasAttr, subst_extHasAttr, subst_congr x₁ h]
  | .getAttr x₁ a, env, env', h => by
    rw [subst_getAttr, subst_getAttr, subst_congr x₁ h]
  | .set xs, env, env', h => by
    rw [subst_set, subst_set, subst_congr_list xs h]
  | .call xfn xs, env, env', h => by
    rw [subst_call, subst_call, subst_congr_list xs h]
  | .record axs, env, env', h => by
    rw [subst_record, subst_record, subst_congr_rec axs h]

public theorem subst_congr_list : ∀ (xs : List Expr) {env env' : TypeEnv},
    PA (varsOfList xs) env env' → xs.map (subst env) = xs.map (subst env')
  | [], _, _, _ => rfl
  | x :: xs, env, env', h => by
    simp only [List.map_cons, subst_congr x h.left, subst_congr_list xs h.right]

public theorem subst_congr_rec : ∀ (axs : List (Attr × Expr)) {env env' : TypeEnv},
    PA (varsOfRec axs) env env' →
    (axs.map fun (a, x) => (a, subst env x)) = axs.map fun (a, x) => (a, subst env' x)
  | [], _, _, _ => rfl
  | (a, x) :: axs, env, env', h => by
    simp only [List.map_cons, subst_congr x h.left, subst_congr_rec axs h.right]

end

/-! ### The typing tree -/

mutual

/-- The typing tree of `x` is the same in two environments with the same `ets` and `acts` that
    agree on the fields `varsOf x`. -/
public theorem atype_congr : ∀ (x : Expr) (c : Capabilities) {env env' : TypeEnv},
    EA env env' → PA (varsOf x) env env' → atype env x c = atype env' x c
  | .lit p, c, env, env', hE, _ => by
    simp only [atype, typeOfLit_env_congr p hE]
  | .var .action, c, env, env', hE, hP => by
    simp only [atype, typeOfLit_env_congr _ hE, hP.2.1 (by simp [varsOf])]
  | .var .principal, c, env, env', hE, hP => by
    simp only [atype, typeOfVar_proj_congr .principal hP]
  | .var .resource, c, env, env', hE, hP => by
    simp only [atype, typeOfVar_proj_congr .resource hP]
  | .var .context, c, env, env', hE, hP => by
    simp only [atype, typeOfVar_proj_congr .context hP]
  | .ite x₁ x₂ x₃, c, env, env', hE, hP => by
    have h1 := atype_congr x₁ c hE hP.left.left
    have h2 := fun c' => atype_congr x₂ c' hE hP.left.right
    have h3 := fun c' => atype_congr x₃ c' hE hP.right
    simp only [atype, h1, h2, h3]
  | .and x₁ x₂, c, env, env', hE, hP => by
    have h1 := atype_congr x₁ c hE hP.left
    have h2 := fun c' => atype_congr x₂ c' hE hP.right
    simp only [atype, h1, h2]
  | .or x₁ x₂, c, env, env', hE, hP => by
    have h1 := atype_congr x₁ c hE hP.left
    have h2 := fun c' => atype_congr x₂ c' hE hP.right
    simp only [atype, h1, h2]
  | .unaryApp op x₁, c, env, env', hE, hP => by
    have h1 := atype_congr x₁ c hE hP
    simp only [atype, h1]
  | .binaryApp op x₁ x₂, c, env, env', hE, hP => by
    have h1 := atype_congr x₁ c hE hP.left
    have h2 := atype_congr x₂ c hE hP.right
    simp only [atype, h1, h2, subst_congr x₁ hP.left, subst_congr x₂ hP.right,
      typeOfBinaryApp_env_congr _ _ _ _ _ _ hE]
  | .hasAttr x₁ a, c, env, env', hE, hP => by
    have h1 := atype_congr x₁ c hE hP
    simp only [atype, h1, subst_congr x₁ hP, typeOfHasAttr_env_congr _ _ _ _ hE]
  | .extHasAttr x₁ a as, c, env, env', hE, hP => by
    have h1 := atype_congr x₁ c hE hP
    simp only [atype, h1, subst_congr x₁ hP, typeOfExtHasAttr_env_congr hE]
  | .getAttr x₁ a, c, env, env', hE, hP => by
    have h1 := atype_congr x₁ c hE hP
    simp only [atype, h1, subst_congr x₁ hP, typeOfGetAttr_env_congr _ _ _ _ hE]
  | .set xs, c, env, env', hE, hP => by
    simp only [atype, atypeList_congr xs c hE hP]
  | .record axs, c, env, env', hE, hP => by
    simp only [atype, atypeRec_congr axs c hE hP]
  | .call xfn xs, c, env, env', hE, hP => by
    simp only [atype, atypeList_congr xs c hE hP, subst_congr_list xs hP]

public theorem atypeList_congr : ∀ (xs : List Expr) (c : Capabilities) {env env' : TypeEnv},
    EA env env' → PA (varsOfList xs) env env' → atypeList env xs c = atypeList env' xs c
  | [], _, _, _, _, _ => rfl
  | x :: xs, c, env, env', hE, hP => by
    simp only [atypeList, atype_congr x c hE hP.left, atypeList_congr xs c hE hP.right]

public theorem atypeRec_congr : ∀ (axs : List (Attr × Expr)) (c : Capabilities)
    {env env' : TypeEnv},
    EA env env' → PA (varsOfRec axs) env env' → atypeRec env axs c = atypeRec env' axs c
  | [], _, _, _, _, _ => rfl
  | (a, x) :: axs, c, env, env', hE, hP => by
    simp only [atypeRec, atype_congr x c hE hP.left, atypeRec_congr axs c hE hP.right]

end

/-! ### Lookups -/

theorem getD_lt {α : Type} (l : List α) (k : Nat) (d : α) (hk : k < l.length) :
    l.getD k d = l[k] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

theorem getD_map' {α β : Type} (f : α → β) (l : List α) (k : Nat) (d : α) (d' : β)
    (hk : k < l.length) : (l.map f).getD k d' = f (l.getD k d) := by
  rw [getD_lt _ _ _ (by simpa using hk), getD_lt _ _ _ hk]
  simp

theorem getD_mem {α : Type} (l : List α) (k : Nat) (d : α) (hk : k < l.length) :
    l.getD k d ∈ l := by
  rw [getD_lt _ _ _ hk]; exact List.getElem_mem hk

/-- A list is the `map` of `own` over `U`, given pointwise facts. -/
theorem map_eq_own {α β : Type} (l : List α) (own : List Nat) (T : α → β) (U : List β)
    (dl : α) (dU : β) (hlen : own.length = l.length)
    (h : ∀ i, i < l.length → T (l.getD i dl) = U.getD (own.getD i 0) dU) :
    l.map T = own.map fun k => U.getD k dU := by
  apply List.ext_getElem (by simp [hlen])
  intro i h₁ h₂
  have hi : i < l.length := by simpa using h₁
  have hi' : i < own.length := by omega
  simp only [List.getElem_map]
  rw [← getD_lt l i dl hi, h i hi, getD_lt own i 0 hi']

/-! ### First fit -/

theorem ckeyEq_iff (a b : CKey) : ckeyEq a b = true ↔ a = b := by
  rcases a with _ | ⟨n, c⟩ <;> rcases b with _ | ⟨n', c'⟩ <;> simp [ckeyEq, capsEq]

theorem ckeyEq_refl (a : CKey) : ckeyEq a a = true := (ckeyEq_iff a a).2 rfl

/-- For an entry `i`: the first entry of its key is a representative. -/
theorem firstOcc_spec (keys : List CKey) (i : Nat) (hi : i < keys.length) :
    ∃ f, f < keys.length ∧ keys.getD f none = keys.getD i none ∧
      (firstOcc keys).getD i 0 = f ∧ (firstOcc keys).getD f 0 = f := by
  have hlen : (firstOcc keys).length = keys.length := by simp [firstOcc]
  have hex : keys.findIdx (ckeyEq keys[i]) < keys.length :=
    List.findIdx_lt_length_of_exists ⟨keys[i], List.getElem_mem hi, ckeyEq_refl _⟩
  have hkey : keys[keys.findIdx (ckeyEq keys[i])] = keys[i] :=
    ((ckeyEq_iff _ _).1 (by simpa using (List.findIdx_getElem (w := hex)))).symm
  refine ⟨keys.findIdx (ckeyEq keys[i]), hex, ?_, ?_, ?_⟩
  · rw [getD_lt _ _ _ hex, getD_lt _ _ _ hi, hkey]
  · rw [getD_lt _ _ _ (by omega)]; simp [firstOcc]
  · rw [getD_lt _ _ _ (by omega)]; simp only [firstOcc, List.getElem_map, hkey]

theorem firstReps_mem (keys : List CKey) (r : Nat) :
    r ∈ firstReps keys ↔ r < keys.length ∧ (firstOcc keys).getD r 0 = r := by
  simp [firstReps, repsOf, firstOcc, List.mem_filter, List.mem_range]

theorem groupFirstFit_fst (keys : List CKey) : (groupFirstFit keys).1 = firstReps keys := rfl

theorem groupFirstFit_snd (keys : List CKey) :
    (groupFirstFit keys).2 = (firstOcc keys).map fun f => (firstReps keys).findIdx (· == f) := rfl

public theorem groupFirstFit_len (keys : List CKey) :
    (groupFirstFit keys).2.length = keys.length := by
  simp [groupFirstFit_snd, firstOcc]

theorem groupFirstFit_reps_lt (keys : List CKey) :
    ∀ r ∈ (groupFirstFit keys).1, r < keys.length := fun r hr =>
  ((firstReps_mem keys r).1 hr).1

/-- Every entry is at a representative with an equal key. -/
public theorem groupFirstFit_agree (keys : List CKey) (i : Nat) (hi : i < keys.length) :
    (groupFirstFit keys).2.getD i 0 < (groupFirstFit keys).1.length ∧
    keys.getD ((groupFirstFit keys).1.getD ((groupFirstFit keys).2.getD i 0) 0) none =
      keys.getD i none := by
  obtain ⟨f, hf, hk, h1, h2⟩ := firstOcc_spec keys i hi
  have hlen : (firstOcc keys).length = keys.length := by simp [firstOcc]
  have hfm : f ∈ firstReps keys := (firstReps_mem keys f).2 ⟨hf, h2⟩
  have hj : (firstReps keys).findIdx (· == f) < (firstReps keys).length :=
    List.findIdx_lt_length_of_exists ⟨f, hfm, by simp⟩
  have hjf : (firstReps keys)[(firstReps keys).findIdx (· == f)] = f := by
    simpa using (List.findIdx_getElem (w := hj))
  have hown : (groupFirstFit keys).2.getD i 0 = (firstReps keys).findIdx (· == f) := by
    simp only [groupFirstFit_snd]
    rw [getD_lt _ _ _ (by simp only [List.length_map, hlen]; exact hi)]
    simp only [List.getElem_map]
    rw [← getD_lt _ _ _ (by omega), h1]
  rw [hown]
  refine ⟨hj, ?_⟩
  simp only [groupFirstFit_fst]
  rw [getD_lt _ _ _ hj, hjf, hk]

theorem firstOcc_getD (keys : List CKey) (r : Nat) (hr : r < keys.length) :
    (firstOcc keys).getD r 0 = keys.findIdx (ckeyEq (keys.getD r none)) := by
  rw [getD_lt _ _ _ (by simp [firstOcc]; exact hr), getD_lt _ _ _ hr]
  simp [firstOcc]

theorem firstReps_nodup (keys : List CKey) : (firstReps keys).Nodup :=
  List.Pairwise.sublist List.filter_sublist List.nodup_range

/-- Two representatives with equal keys are the same. -/
public theorem groupFirstFit_distinct (keys : List CKey) (j j' : Nat)
    (hj : j < (groupFirstFit keys).1.length) (hj' : j' < (groupFirstFit keys).1.length)
    (h : keys.getD ((groupFirstFit keys).1.getD j 0) none =
      keys.getD ((groupFirstFit keys).1.getD j' 0) none) : j = j' := by
  simp only [groupFirstFit_fst] at hj hj' h
  have hm := (firstReps_mem keys _).1 (getD_mem _ j 0 hj)
  have hm' := (firstReps_mem keys _).1 (getD_mem _ j' 0 hj')
  have e : (firstReps keys).getD j 0 = (firstReps keys).getD j' 0 := by
    rw [← hm.2, ← hm'.2, firstOcc_getD _ _ hm.1, firstOcc_getD _ _ hm'.1, h]
  rw [getD_lt _ _ _ hj, getD_lt _ _ _ hj'] at e
  by_contra hne
  have hp := List.pairwise_iff_getElem.1 (firstReps_nodup keys)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hp j j' hj hj' hlt e
  · exact hp j' j hj' hj hlt e.symm

/-! ### The canonical numbers -/

theorem ofCode_code (vs : VarSet) : VarSet.ofCode vs.code = vs := by
  rcases vs with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem code_lt (vs : VarSet) : vs.code < 16 := by
  rcases vs with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem canonRow_eq (envs : List TypeEnv) (vs : VarSet) :
    canonRow (canonTab envs) vs = envs.map fun env => envs.findIdx (projAgree vs env) := by
  unfold canonRow canonTab
  rw [getD_map' _ _ _ 0 _ (by simpa using code_lt vs), getD_lt _ _ _ (by simpa using code_lt vs)]
  simp [ofCode_code]

theorem projAgree_equiv (vs : VarSet) {a b : TypeEnv} (h : projAgree vs a b = true) (e : TypeEnv) :
    projAgree vs a e = projAgree vs b e := by
  have h' := (projAgree_iff _ _ _).1 h
  apply Bool.eq_iff_iff.2
  rw [projAgree_iff, projAgree_iff]
  exact ⟨fun h2 => h'.symm.trans h2, fun h2 => h'.trans h2⟩

/-- Two environments of `envs` have the same canonical number iff they agree on `vs`. -/
public theorem canonTab_iff (envs : List TypeEnv) (vs : VarSet) (a b : Nat)
    (ha : a < envs.length) (hb : b < envs.length) :
    (canonRow (canonTab envs) vs).getD a 0 = (canonRow (canonTab envs) vs).getD b 0 ↔
      projAgree vs (envs.getD a default) (envs.getD b default) = true := by
  rw [canonRow_eq, getD_lt _ _ _ (by simpa using ha), getD_lt _ _ _ (by simpa using hb)]
  simp only [List.getElem_map]
  rw [← getD_lt _ _ _ ha, ← getD_lt _ _ _ hb]
  have hea : envs.getD a default ∈ envs := getD_mem _ _ _ ha
  have heb : envs.getD b default ∈ envs := getD_mem _ _ _ hb
  have hrefl : ∀ e, projAgree vs e e = true := fun e => (projAgree_iff _ _ _).2 (PA.refl _ _)
  generalize envs.getD a default = ea at hea ⊢
  generalize envs.getD b default = eb at heb ⊢
  constructor
  · intro hEq
    have hw : envs.findIdx (projAgree vs ea) < envs.length :=
      List.findIdx_lt_length_of_exists ⟨ea, hea, hrefl ea⟩
    have h1 : projAgree vs ea envs[envs.findIdx (projAgree vs ea)] = true :=
      List.findIdx_getElem (w := hw)
    have h2 : projAgree vs eb envs[envs.findIdx (projAgree vs ea)] = true := by
      have hw' : envs.findIdx (projAgree vs eb) < envs.length := hEq ▸ hw
      have := List.findIdx_getElem (w := hw')
      simpa [hEq] using this
    exact (projAgree_iff _ _ _).2 (((projAgree_iff _ _ _).1 h1).trans ((projAgree_iff _ _ _).1 h2).symm)
  · intro h
    have : projAgree vs ea = projAgree vs eb := funext (projAgree_equiv vs h)
    rw [this]

/-! ### Grouping a node's entries -/

/-- All environments of `envs` have the same `ets` and `acts`. -/
public def SameEA (envs : List TypeEnv) : Prop := ∀ e ∈ envs, ∀ e' ∈ envs, EA e e'

/-- The entries `T` are at the environments `idx` of `envs`: entry `i` has environment
    `envs[idx[i]]`. -/
public def Wf {α : Type} (envs : List TypeEnv) (T : List (AIn α)) (idx : List Nat) : Prop :=
  T.map (·.1) = idx.map (fun i => envs.getD i default) ∧ ∀ i ∈ idx, i < envs.length

theorem wf_len {α : Type} {envs : List TypeEnv} {T : List (AIn α)} {idx : List Nat}
    (h : Wf envs T idx) : idx.length = T.length := by
  simpa using (congrArg List.length h.1).symm

theorem wf_get {α : Type} {envs : List TypeEnv} {T : List (AIn α)} {idx : List Nat}
    (h : Wf envs T idx) (i : Nat) (hi : i < T.length) (d : AIn α) :
    (T.getD i d).1 = envs.getD (idx.getD i 0) default ∧ idx.getD i 0 < envs.length := by
  have hl := wf_len h
  have e := congrArg (List.getD · i default) h.1
  rw [getD_map' _ T i d _ hi, getD_map' _ idx i 0 _ (by omega)] at e
  exact ⟨e, h.2 _ (getD_mem _ _ _ (by omega))⟩

theorem keysOf_len (row : List Nat) (sts : List (AIn Expr)) (idx : List Nat)
    (h : sts.length ≤ idx.length) : (keysOf row sts idx).length = sts.length := by
  simp [keysOf]; omega

theorem keysOf_getD (row : List Nat) (sts : List (AIn Expr)) (idx : List Nat)
    (h : sts.length ≤ idx.length) (i : Nat) (hi : i < sts.length) :
    (keysOf row sts idx).getD i none =
      (sts.getD i default).2.map fun (_, c) => (row.getD (idx.getD i 0) 0, c) := by
  unfold keysOf
  rw [getD_lt _ _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_zip]
  rw [← getD_lt sts i default hi, ← getD_lt idx i 0 (by omega)]

theorem tr_congr (envs : List TypeEnv) (hEA : SameEA envs) (x : Expr) (s s' : AIn Expr)
    (a b : Nat) (ha : a < envs.length) (hb : b < envs.length)
    (hs : s.1 = envs.getD a default) (hs' : s'.1 = envs.getD b default)
    (hk : (s.2.map fun (_, c) => ((canonRow (canonTab envs) (varsOf x)).getD a 0, c)) =
      (s'.2.map fun (_, c) => ((canonRow (canonTab envs) (varsOf x)).getD b 0, c))) :
    tr x s = tr x s' := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩ <;> rcases s' with ⟨env', _ | ⟨y', c'⟩⟩ <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq] at hk
  · rfl
  · obtain ⟨h1, rfl⟩ := hk
    have hP := (projAgree_iff _ _ _).1 ((canonTab_iff envs (varsOf x) a b ha hb).1 h1)
    simp only at hs hs'
    subst hs hs'
    exact atype_congr x c (hEA _ (getD_mem _ _ _ ha) _ (getD_mem _ _ _ hb)) hP

theorem group_spec (envs : List TypeEnv) (hEA : SameEA envs) (x : Expr) (sts : List (AIn Expr))
    (idx mem : List Nat) (hW : Wf envs sts idx) (hM : ∀ k ∈ mem, k < sts.length) :
    (∀ s ∈ (group (varsOf x) (canonTab envs) sts idx mem).sts, s ∈ sts) ∧
    Wf envs (group (varsOf x) (canonTab envs) sts idx mem).sts
      (group (varsOf x) (canonTab envs) sts idx mem).idx ∧
    (group (varsOf x) (canonTab envs) sts idx mem).mem =
      mem.map ((group (varsOf x) (canonTab envs) sts idx mem).own.getD · 0) ∧
    (group (varsOf x) (canonTab envs) sts idx mem).own.length = sts.length ∧
    (∀ i < sts.length, (group (varsOf x) (canonTab envs) sts idx mem).own.getD i 0 <
      (group (varsOf x) (canonTab envs) sts idx mem).sts.length) ∧
    (∀ i < sts.length, tr x (sts.getD i default) =
      tr x ((group (varsOf x) (canonTab envs) sts idx mem).sts.getD
        ((group (varsOf x) (canonTab envs) sts idx mem).own.getD i 0) default)) ∧
    (∀ k ∈ (group (varsOf x) (canonTab envs) sts idx mem).mem,
      k < (group (varsOf x) (canonTab envs) sts idx mem).sts.length) := by
  have hl : sts.length ≤ idx.length := Nat.le_of_eq (wf_len hW).symm
  have hkl := keysOf_len (canonRow (canonTab envs) (varsOf x)) sts idx hl
  generalize hK : keysOf (canonRow (canonTab envs) (varsOf x)) sts idx = keys at hkl
  have hg : group (varsOf x) (canonTab envs) sts idx mem =
      { sts := (groupFirstFit keys).1.map fun r => sts.getD r default
        idx := (groupFirstFit keys).1.map fun r => idx.getD r 0
        mem := mem.map fun k => (groupFirstFit keys).2.getD k 0
        own := (groupFirstFit keys).2 } := by
    simp only [group, hK]
  rw [hg]
  simp only
  have hrl : ∀ r ∈ (groupFirstFit keys).1, r < sts.length := fun r hr =>
    hkl ▸ groupFirstFit_reps_lt keys r hr
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact getD_mem _ _ _ (hrl r hr)
  · simp only [List.map_map]
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp]
    exact (wf_get hW r (hrl r hr) default).1
  · intro i hi
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
    exact (wf_get hW r (hrl r hr) default).2
  · trivial
  · simp [groupFirstFit_len, hkl]
  · intro i hi
    have := (groupFirstFit_agree keys i (by omega)).1
    simpa using this
  · intro i hi
    obtain ⟨hlt, hkey⟩ := groupFirstFit_agree keys i (by omega)
    have hr : (groupFirstFit keys).1.getD ((groupFirstFit keys).2.getD i 0) 0 < sts.length :=
      hrl _ (getD_mem _ _ _ hlt)
    rw [getD_map' _ _ _ 0 _ hlt]
    have hk1 := keysOf_getD (canonRow (canonTab envs) (varsOf x)) sts idx hl i hi
    have hk2 := keysOf_getD (canonRow (canonTab envs) (varsOf x)) sts idx hl
      ((groupFirstFit keys).1.getD ((groupFirstFit keys).2.getD i 0) 0) hr
    rw [hK] at hk1 hk2
    have hi' := wf_get hW i hi default
    have hr' := wf_get hW _ hr default
    exact tr_congr envs hEA x _ _ _ _ hi'.2 hr'.2 hi'.1 hr'.1 (hk1.symm.trans (hkey.symm.trans hk2))
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    have := (groupFirstFit_agree keys j (by have := hM j hj; omega)).1
    simpa using this

/-! ### Expanding annotations -/

/-- The annotations of the environments `mem` from those of the entries `a`. -/
public def expAnns (mem : List Nat) (a : List Ann) : List Ann := mem.map fun k => a.getD k none

mutual

/-- Every annotation list of `m` replaced by its expansion by `mem`. -/
public def expandM (mem : List Nat) : MTypedExpr → MTypedExpr
  | .lit p a => .lit p (expAnns mem a)
  | .var v a => .var v (expAnns mem a)
  | .ite x y z a => .ite (expandM mem x) (expandM mem y) (expandM mem z) (expAnns mem a)
  | .and x y a => .and (expandM mem x) (expandM mem y) (expAnns mem a)
  | .or x y a => .or (expandM mem x) (expandM mem y) (expAnns mem a)
  | .unaryApp op x a => .unaryApp op (expandM mem x) (expAnns mem a)
  | .binaryApp op x y a => .binaryApp op (expandM mem x) (expandM mem y) (expAnns mem a)
  | .getAttr x at' a => .getAttr (expandM mem x) at' (expAnns mem a)
  | .hasAttr x at' a => .hasAttr (expandM mem x) at' (expAnns mem a)
  | .extHasAttr x at' as a => .extHasAttr (expandM mem x) at' as (expAnns mem a)
  | .set xs a => .set (expandMList mem xs) (expAnns mem a)
  | .record axs a => .record (expandMRec mem axs) (expAnns mem a)
  | .call f xs a => .call f (expandMList mem xs) (expAnns mem a)

public def expandMList (mem : List Nat) : List MTypedExpr → List MTypedExpr
  | [] => []
  | x :: xs => expandM mem x :: expandMList mem xs

public def expandMRec (mem : List Nat) : List (Attr × MTypedExpr) → List (Attr × MTypedExpr)
  | [] => []
  | (a, x) :: axs => (a, expandM mem x) :: expandMRec mem axs

end

theorem expAnns_comp (mem own : List Nat) (a : List Ann) (h : ∀ j ∈ mem, j < own.length) :
    expAnns mem (expAnns own a) = expAnns (mem.map (own.getD · 0)) a := by
  simp only [expAnns, List.map_map]
  apply List.map_congr_left
  intro j hj
  simp only [Function.comp]
  rw [getD_map' _ _ _ 0 _ (h j hj)]

mutual

theorem expandM_comp (mem own : List Nat) (h : ∀ j ∈ mem, j < own.length) :
    ∀ m : MTypedExpr, expandM mem (expandM own m) = expandM (mem.map (own.getD · 0)) m
  | .lit p a => by simp only [expandM, expAnns_comp _ _ _ h]
  | .var v a => by simp only [expandM, expAnns_comp _ _ _ h]
  | .ite x y z a => by
    simp only [expandM, expAnns_comp _ _ _ h, expandM_comp mem own h x, expandM_comp mem own h y,
      expandM_comp mem own h z]
  | .and x y a => by
    simp only [expandM, expAnns_comp _ _ _ h, expandM_comp mem own h x, expandM_comp mem own h y]
  | .or x y a => by
    simp only [expandM, expAnns_comp _ _ _ h, expandM_comp mem own h x, expandM_comp mem own h y]
  | .unaryApp op x a => by
    simp only [expandM, expAnns_comp _ _ _ h, expandM_comp mem own h x]
  | .binaryApp op x y a => by
    simp only [expandM, expAnns_comp _ _ _ h, expandM_comp mem own h x, expandM_comp mem own h y]
  | .getAttr x at' a => by simp only [expandM, expAnns_comp _ _ _ h, expandM_comp mem own h x]
  | .hasAttr x at' a => by simp only [expandM, expAnns_comp _ _ _ h, expandM_comp mem own h x]
  | .extHasAttr x at' as a => by
    simp only [expandM, expAnns_comp _ _ _ h, expandM_comp mem own h x]
  | .set xs a => by simp only [expandM, expAnns_comp _ _ _ h, expandMList_comp mem own h xs]
  | .record axs a => by simp only [expandM, expAnns_comp _ _ _ h, expandMRec_comp mem own h axs]
  | .call f xs a => by simp only [expandM, expAnns_comp _ _ _ h, expandMList_comp mem own h xs]

theorem expandMList_comp (mem own : List Nat) (h : ∀ j ∈ mem, j < own.length) :
    ∀ ms : List MTypedExpr, expandMList mem (expandMList own ms) =
      expandMList (mem.map (own.getD · 0)) ms
  | [] => rfl
  | m :: ms => by simp only [expandMList, expandM_comp mem own h m, expandMList_comp mem own h ms]

theorem expandMRec_comp (mem own : List Nat) (h : ∀ j ∈ mem, j < own.length) :
    ∀ ms : List (Attr × MTypedExpr), expandMRec mem (expandMRec own ms) =
      expandMRec (mem.map (own.getD · 0)) ms
  | [] => rfl
  | (a, m) :: ms => by
    simp only [expandMRec, expandM_comp mem own h m, expandMRec_comp mem own h ms]

end

/-! `merge` of a selection of trees is the expansion of `merge`. -/

theorem sann_expand (ts : List ATree) (mem : List Nat) (h : ∀ k ∈ mem, k < ts.length) :
    (mem.map fun k => ts.getD k ATree.dead).map ATree.sann = expAnns mem (ts.map ATree.sann) := by
  simp only [expAnns, List.map_map]
  apply List.map_congr_left
  intro k hk
  simp only [Function.comp]
  rw [getD_map' _ _ _ ATree.dead _ (h k hk)]

theorem kid_expand (ts : List ATree) (mem : List Nat) (h : ∀ k ∈ mem, k < ts.length) (i : Nat) :
    (mem.map fun k => ts.getD k ATree.dead).map (·.kid i) =
      mem.map fun k => (ts.map (·.kid i)).getD k ATree.dead := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro k hk
  simp only [Function.comp]
  rw [getD_map' _ _ _ ATree.dead _ (h k hk)]

mutual

theorem merge_expand : ∀ (x : Expr) (ts : List ATree) (mem : List Nat),
    (∀ k ∈ mem, k < ts.length) →
    merge x (mem.map fun k => ts.getD k ATree.dead) = expandM mem (merge x ts)
  | .lit p, ts, mem, h => by simp only [merge, expandM, sann_expand ts mem h]
  | .var v, ts, mem, h => by simp only [merge, expandM, sann_expand ts mem h]
  | .ite x₁ x₂ x₃, ts, mem, h => by
    simp only [merge, expandM, sann_expand ts mem h, kid_expand ts mem h,
      merge_expand x₁ (ts.map (·.kid 0)) mem (by simpa using h), merge_expand x₂ (ts.map (·.kid 1)) mem (by simpa using h),
      merge_expand x₃ (ts.map (·.kid 2)) mem (by simpa using h)]
  | .and x₁ x₂, ts, mem, h => by
    simp only [merge, expandM, sann_expand ts mem h, kid_expand ts mem h,
      merge_expand x₁ (ts.map (·.kid 0)) mem (by simpa using h), merge_expand x₂ (ts.map (·.kid 1)) mem (by simpa using h)]
  | .or x₁ x₂, ts, mem, h => by
    simp only [merge, expandM, sann_expand ts mem h, kid_expand ts mem h,
      merge_expand x₁ (ts.map (·.kid 0)) mem (by simpa using h), merge_expand x₂ (ts.map (·.kid 1)) mem (by simpa using h)]
  | .unaryApp op x₁, ts, mem, h => by
    simp only [merge, expandM, sann_expand ts mem h, kid_expand ts mem h,
      merge_expand x₁ (ts.map (·.kid 0)) mem (by simpa using h)]
  | .binaryApp op x₁ x₂, ts, mem, h => by
    simp only [merge, expandM, sann_expand ts mem h, kid_expand ts mem h,
      merge_expand x₁ (ts.map (·.kid 0)) mem (by simpa using h), merge_expand x₂ (ts.map (·.kid 1)) mem (by simpa using h)]
  | .getAttr x₁ a, ts, mem, h => by
    simp only [merge, expandM, sann_expand ts mem h, kid_expand ts mem h,
      merge_expand x₁ (ts.map (·.kid 0)) mem (by simpa using h)]
  | .hasAttr x₁ a, ts, mem, h => by
    simp only [merge, expandM, sann_expand ts mem h, kid_expand ts mem h,
      merge_expand x₁ (ts.map (·.kid 0)) mem (by simpa using h)]
  | .extHasAttr x₁ a as, ts, mem, h => by
    simp only [merge, expandM, sann_expand ts mem h, kid_expand ts mem h,
      merge_expand x₁ (ts.map (·.kid 0)) mem (by simpa using h)]
  | .set xs, ts, mem, h => by
    simp only [merge, expandM, sann_expand ts mem h, mergeList_expand xs ts mem h 0]
  | .record axs, ts, mem, h => by
    simp only [merge, expandM, sann_expand ts mem h, mergeRec_expand axs ts mem h 0]
  | .call f xs, ts, mem, h => by
    simp only [merge, expandM, sann_expand ts mem h, mergeList_expand xs ts mem h 0]

theorem mergeList_expand : ∀ (xs : List Expr) (ts : List ATree) (mem : List Nat),
    (∀ k ∈ mem, k < ts.length) → ∀ i,
    mergeList xs (mem.map fun k => ts.getD k ATree.dead) i = expandMList mem (mergeList xs ts i)
  | [], ts, mem, h, i => by simp only [mergeList, expandMList]
  | x :: xs, ts, mem, h, i => by
    simp only [mergeList, expandMList, kid_expand ts mem h,
      merge_expand x (ts.map (·.kid i)) mem (by simpa using h), mergeList_expand xs ts mem h]

theorem mergeRec_expand : ∀ (axs : List (Attr × Expr)) (ts : List ATree) (mem : List Nat),
    (∀ k ∈ mem, k < ts.length) → ∀ i,
    mergeRec axs (mem.map fun k => ts.getD k ATree.dead) i = expandMRec mem (mergeRec axs ts i)
  | [], ts, mem, h, i => by simp only [mergeRec, expandMRec]
  | (a, x) :: axs, ts, mem, h, i => by
    simp only [mergeRec, expandMRec, kid_expand ts mem h,
      merge_expand x (ts.map (·.kid i)) mem (by simpa using h), mergeRec_expand axs ts mem h]

end

theorem getD_slim (rs : List (Option ResultType)) (k : Nat) :
    (rs.map slimAnn).getD k none = slimAnn (rs.getD k none) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases rs[k]? <;> rfl

theorem expAnns_slim (mem : List Nat) (rs : List (Option ResultType)) :
    expAnns mem (rs.map slimAnn) = classAnns mem rs := by
  simp only [expAnns, classAnns, getD_slim]

/-- Typing a node's entries equals typing the representatives of their groups, expanded. -/
theorem atypeAll_group (envs : List TypeEnv) (hEA : SameEA envs) (x : Expr)
    (sts : List (AIn Expr)) (idx mem : List Nat) (hI : ∀ s ∈ sts, Inv (subst · x) s)
    (hW : Wf envs sts idx) (hM : ∀ k ∈ mem, k < sts.length) :
    expandM mem (atypeAll x sts).1 =
      expandM (group (varsOf x) (canonTab envs) sts idx mem).mem
        (atypeAll x (group (varsOf x) (canonTab envs) sts idx mem).sts).1 ∧
    (atypeAll x sts).2 = classRes (group (varsOf x) (canonTab envs) sts idx mem).own
        (atypeAll x (group (varsOf x) (canonTab envs) sts idx mem).sts).2 := by
  obtain ⟨hm, hWg, hgm, hl, hlt, htr, hMg⟩ := group_spec envs hEA x sts idx mem hW hM
  generalize group (varsOf x) (canonTab envs) sts idx mem = g at *
  rw [atypeAll_merge x sts hI, atypeAll_merge x g.sts (fun s hs => hI s (hm s hs))]
  simp only
  have e : sts.map (tr x) = g.own.map fun k => (g.sts.map (tr x)).getD k ATree.dead :=
    map_eq_own sts g.own (tr x) _ default ATree.dead hl (fun i hi => by
      rw [getD_map' _ _ _ default _ (hlt i hi)]; exact htr i hi)
  have e2 : sts.map (fun s => (tr x s).ann) = classRes g.own (g.sts.map fun s => (tr x s).ann) :=
    map_eq_own sts g.own _ _ default none hl (fun i hi => by
      rw [getD_map' _ _ _ default _ (hlt i hi)]; rw [htr i hi])
  refine ⟨?_, e2⟩
  have hOwn : ∀ k ∈ g.own, k < g.sts.length := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hk
    have := hlt i (by omega)
    rwa [getD_lt _ _ _ hi] at this
  rw [e, merge_expand x _ g.own (by simpa using hOwn), hgm,
    expandM_comp mem g.own (fun j hj => by have := hM j hj; omega)]

/-! ### The tables of the children -/

theorem mem_zipWith' {α β γ : Type} (F : α → β → γ) :
    ∀ (T : List α) (rs : List β) (s : γ), s ∈ List.zipWith F T rs → ∃ a ∈ T, ∃ b, s = F a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: T, b :: rs, s, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, by simp, b, rfl⟩
    · obtain ⟨a', ha', b', rfl⟩ := mem_zipWith' F T rs s h
      exact ⟨a', List.mem_cons_of_mem _ ha', b', rfl⟩

theorem inv_zipWith {sub sub' : TypeEnv → Expr} (F : AIn Expr → Option ResultType → AIn Expr)
    (hF : ∀ s r, Inv sub s → Inv sub' (F s r)) {T : List (AIn Expr)}
    (h : ∀ s ∈ T, Inv sub s) (rs : List (Option ResultType)) :
    ∀ s ∈ List.zipWith F T rs, Inv sub' s := by
  intro s hs
  obtain ⟨a, ha, b, rfl⟩ := mem_zipWith' F T rs s hs
  exact hF a b (h a ha)

theorem map_fst_zipWith {α : Type} (F : AIn α → Option ResultType → AIn α)
    (hF : ∀ s r, (F s r).1 = s.1) :
    ∀ (T : List (AIn α)) (rs : List (Option ResultType)), T.length ≤ rs.length →
    (List.zipWith F T rs).map (·.1) = T.map (·.1)
  | [], _, _ => rfl
  | s :: T, [], h => by simp at h
  | s :: T, r :: rs, h => by
    simp only [List.zipWith_cons_cons, List.map_cons, hF]
    rw [map_fst_zipWith F hF T rs (by simpa using h)]

theorem wf_zipWith {α : Type} {envs : List TypeEnv} {idx : List Nat}
    (F : AIn α → Option ResultType → AIn α) (hF : ∀ s r, (F s r).1 = s.1)
    {T : List (AIn α)} (hW : Wf envs T idx) (rs : List (Option ResultType))
    (h : T.length ≤ rs.length) : Wf envs (List.zipWith F T rs) idx :=
  ⟨by rw [map_fst_zipWith F hF T rs h]; exact hW.1, hW.2⟩

theorem wf_downE {α β : Type} {envs : List TypeEnv} {idx : List Nat} (f : α → β)
    {T : List (AIn α)} (hW : Wf envs T idx) : Wf envs (downE f T) idx := by
  refine ⟨?_, hW.2⟩
  rw [downE_eq, List.map_map]
  exact hW.1

theorem atypeAll_len (x : Expr) (T : List (AIn Expr)) (h : ∀ s ∈ T, Inv (subst · x) s) :
    (atypeAll x T).2.length = T.length := by
  rw [atypeAll_merge x T h]; simp

theorem length_downE {α β : Type} (f : α → β) (T : List (AIn α)) :
    (downE f T).length = T.length := by
  rw [downE_eq]; simp

theorem ffIn_fst (f : Expr → Expr) (s : AIn Expr) (r : Option ResultType) :
    (ffIn f s r).1 = s.1 := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩ <;> rfl

theorem ttIn_fst (f : Expr → Expr) (s : AIn Expr) (r : Option ResultType) :
    (ttIn f s r).1 = s.1 := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩ <;> rfl

/-! ### The equality -/

mutual

/-- Typing by classes is typing each entry, expanded: the `MTypedExpr` of `atypeC` over the
    class table `sts` and the map `mem` from the environments is that of `atypeAll` over `sts`
    with every annotation list expanded by `mem`, and the results are those of `atypeAll`. -/
public theorem atypeC_eq (envs : List TypeEnv) (hEA : SameEA envs) :
    ∀ (x : Expr) (sts : List (AIn Expr)) (idx mem : List Nat),
    (∀ s ∈ sts, Inv (subst · x) s) → Wf envs sts idx → (∀ k ∈ mem, k < sts.length) →
    atypeC (canonTab envs) x sts idx mem = (expandM mem (atypeAll x sts).1, (atypeAll x sts).2)
  | .lit p, sts, idx, mem, hI, hW, hM => by
    obtain ⟨hE1, hE2⟩ := atypeAll_group envs hEA (.lit p) sts idx mem hI hW hM
    rw [hE1, hE2]
    simp only [atypeC, atypeAll, expandM, expAnns_slim]
  | .var .action, sts, idx, mem, hI, hW, hM => by
    obtain ⟨hE1, hE2⟩ := atypeAll_group envs hEA (.var .action) sts idx mem hI hW hM
    rw [hE1, hE2]
    simp only [atypeC, atypeAll, expandM, expAnns_slim]
  | .var .principal, sts, idx, mem, hI, hW, hM => by
    obtain ⟨hE1, hE2⟩ := atypeAll_group envs hEA (.var .principal) sts idx mem hI hW hM
    rw [hE1, hE2]
    simp only [atypeC, atypeAll, expandM, expAnns_slim]
  | .var .resource, sts, idx, mem, hI, hW, hM => by
    obtain ⟨hE1, hE2⟩ := atypeAll_group envs hEA (.var .resource) sts idx mem hI hW hM
    rw [hE1, hE2]
    simp only [atypeC, atypeAll, expandM, expAnns_slim]
  | .var .context, sts, idx, mem, hI, hW, hM => by
    obtain ⟨hE1, hE2⟩ := atypeAll_group envs hEA (.var .context) sts idx mem hI hW hM
    rw [hE1, hE2]
    simp only [atypeC, atypeAll, expandM, expAnns_slim]
  | .ite x₁ x₂ x₃, sts, idx, mem, hI, hW, hM => by
    obtain ⟨hm, hWg, -, -, -, -, hMg⟩ := group_spec envs hEA (.ite x₁ x₂ x₃) sts idx mem hW hM
    obtain ⟨hE1, hE2⟩ := atypeAll_group envs hEA (.ite x₁ x₂ x₃) sts idx mem hI hW hM
    rw [hE1, hE2]
    simp only [atypeC, atypeAll]
    generalize group (varsOf (.ite x₁ x₂ x₃)) (canonTab envs) sts idx mem = g at hm hWg hMg ⊢
    have hIg : ∀ s ∈ g.sts, Inv (subst · (.ite x₁ x₂ x₃)) s := fun s hs => hI s (hm s hs)
    have hI1 : ∀ s ∈ downE kid0E g.sts, Inv (subst · x₁) s :=
      inv_downE kid0E (by simp [subst_ite, kid0E]) hIg
    have hlen1 := atypeAll_len x₁ _ hI1
    rw [length_downE] at hlen1
    rw [atypeC_eq envs hEA x₁ _ g.idx g.mem hI1 (wf_downE _ hWg) (by simpa [length_downE] using hMg)]
    dsimp only
    have hI2 : ∀ s ∈ List.zipWith (ffIn kid1E) g.sts (atypeAll x₁ (downE kid0E g.sts)).2,
        Inv (subst · x₂) s :=
      inv_zipWith _ (fun s r hs => inv_ffIn kid1E (by simp [subst_ite, kid1E]) hs r) hIg _
    have hI3 : ∀ s ∈ List.zipWith (ttIn kid2E) g.sts (atypeAll x₁ (downE kid0E g.sts)).2,
        Inv (subst · x₃) s :=
      inv_zipWith _ (fun s r hs => inv_ttIn kid2E (by simp [subst_ite, kid2E]) hs r) hIg _
    rw [atypeC_eq envs hEA x₂ _ g.idx g.mem hI2
        (wf_zipWith _ (ffIn_fst _) hWg _ (by omega)) (by simpa [List.length_zipWith, hlen1] using hMg),
      atypeC_eq envs hEA x₃ _ g.idx g.mem hI3
        (wf_zipWith _ (ttIn_fst _) hWg _ (by omega)) (by simpa [List.length_zipWith, hlen1] using hMg)]
    generalize atypeAll x₁ (downE kid0E g.sts) = A₁ at hlen1 ⊢
    obtain ⟨m₁, rs₁⟩ := A₁
    dsimp only at hlen1 ⊢
    generalize atypeAll x₂ (List.zipWith (ffIn kid1E) g.sts rs₁) = A₂
    generalize atypeAll x₃ (List.zipWith (ttIn kid2E) g.sts rs₁) = A₃
    obtain ⟨m₂, rs₂⟩ := A₂
    obtain ⟨m₃, rs₃⟩ := A₃
    dsimp only
    simp only [expandM, expAnns_slim]
  | .and x₁ x₂, sts, idx, mem, hI, hW, hM => by
    obtain ⟨hm, hWg, -, -, -, -, hMg⟩ := group_spec envs hEA (.and x₁ x₂) sts idx mem hW hM
    obtain ⟨hE1, hE2⟩ := atypeAll_group envs hEA (.and x₁ x₂) sts idx mem hI hW hM
    rw [hE1, hE2]
    simp only [atypeC, atypeAll]
    generalize group (varsOf (.and x₁ x₂)) (canonTab envs) sts idx mem = g at hm hWg hMg ⊢
    have hIg : ∀ s ∈ g.sts, Inv (subst · (.and x₁ x₂)) s := fun s hs => hI s (hm s hs)
    have hI1 : ∀ s ∈ downE kid0E g.sts, Inv (subst · x₁) s :=
      inv_downE kid0E (by simp [subst_and, kid0E]) hIg
    have hlen1 := atypeAll_len x₁ _ hI1
    rw [length_downE] at hlen1
    rw [atypeC_eq envs hEA x₁ _ g.idx g.mem hI1 (wf_downE _ hWg) (by simpa [length_downE] using hMg)]
    dsimp only
    have hI2 : ∀ s ∈ List.zipWith (ffIn kid1E) g.sts (atypeAll x₁ (downE kid0E g.sts)).2,
        Inv (subst · x₂) s :=
      inv_zipWith _ (fun s r hs => inv_ffIn kid1E (by simp [subst_and, kid1E]) hs r) hIg _
    rw [atypeC_eq envs hEA x₂ _ g.idx g.mem hI2
      (wf_zipWith _ (ffIn_fst _) hWg _ (by omega)) (by simpa [List.length_zipWith, hlen1] using hMg)]
    generalize atypeAll x₁ (downE kid0E g.sts) = A₁ at hlen1 ⊢
    obtain ⟨m₁, rs₁⟩ := A₁
    dsimp only at hlen1 ⊢
    generalize atypeAll x₂ (List.zipWith (ffIn kid1E) g.sts rs₁) = A₂
    obtain ⟨m₂, rs₂⟩ := A₂
    dsimp only
    simp only [expandM, expAnns_slim]
  | .or x₁ x₂, sts, idx, mem, hI, hW, hM => by
    obtain ⟨hm, hWg, -, -, -, -, hMg⟩ := group_spec envs hEA (.or x₁ x₂) sts idx mem hW hM
    obtain ⟨hE1, hE2⟩ := atypeAll_group envs hEA (.or x₁ x₂) sts idx mem hI hW hM
    rw [hE1, hE2]
    simp only [atypeC, atypeAll]
    generalize group (varsOf (.or x₁ x₂)) (canonTab envs) sts idx mem = g at hm hWg hMg ⊢
    have hIg : ∀ s ∈ g.sts, Inv (subst · (.or x₁ x₂)) s := fun s hs => hI s (hm s hs)
    have hI1 : ∀ s ∈ downE kid0E g.sts, Inv (subst · x₁) s :=
      inv_downE kid0E (by simp [subst_or, kid0E]) hIg
    have hlen1 := atypeAll_len x₁ _ hI1
    rw [length_downE] at hlen1
    rw [atypeC_eq envs hEA x₁ _ g.idx g.mem hI1 (wf_downE _ hWg) (by simpa [length_downE] using hMg)]
    dsimp only
    have hI2 : ∀ s ∈ List.zipWith (ttIn kid1E) g.sts (atypeAll x₁ (downE kid0E g.sts)).2,
        Inv (subst · x₂) s :=
      inv_zipWith _ (fun s r hs => inv_ttIn kid1E (by simp [subst_or, kid1E]) hs r) hIg _
    rw [atypeC_eq envs hEA x₂ _ g.idx g.mem hI2
      (wf_zipWith _ (ttIn_fst _) hWg _ (by omega)) (by simpa [List.length_zipWith, hlen1] using hMg)]
    generalize atypeAll x₁ (downE kid0E g.sts) = A₁ at hlen1 ⊢
    obtain ⟨m₁, rs₁⟩ := A₁
    dsimp only at hlen1 ⊢
    generalize atypeAll x₂ (List.zipWith (ttIn kid1E) g.sts rs₁) = A₂
    obtain ⟨m₂, rs₂⟩ := A₂
    dsimp only
    simp only [expandM, expAnns_slim]
  | .unaryApp op x₁, sts, idx, mem, hI, hW, hM => by
    obtain ⟨hm, hWg, -, -, -, -, hMg⟩ := group_spec envs hEA (.unaryApp op x₁) sts idx mem hW hM
    obtain ⟨hE1, hE2⟩ := atypeAll_group envs hEA (.unaryApp op x₁) sts idx mem hI hW hM
    rw [hE1, hE2]
    simp only [atypeC, atypeAll]
    generalize group (varsOf (.unaryApp op x₁)) (canonTab envs) sts idx mem = g at hm hWg hMg ⊢
    have hIg : ∀ s ∈ g.sts, Inv (subst · (.unaryApp op x₁)) s := fun s hs => hI s (hm s hs)
    have hI1 : ∀ s ∈ downE kid0E g.sts, Inv (subst · x₁) s :=
      inv_downE kid0E (by simp [subst_unaryApp, kid0E]) hIg
    rw [atypeC_eq envs hEA x₁ _ g.idx g.mem hI1 (wf_downE _ hWg) (by simpa [length_downE] using hMg)]
    generalize atypeAll x₁ (downE kid0E g.sts) = A₁
    obtain ⟨m₁, rs₁⟩ := A₁
    dsimp only
    simp only [expandM, expAnns_slim]
  | .binaryApp op x₁ x₂, sts, idx, mem, hI, hW, hM => by
    obtain ⟨hm, hWg, -, -, -, -, hMg⟩ := group_spec envs hEA (.binaryApp op x₁ x₂) sts idx mem hW hM
    obtain ⟨hE1, hE2⟩ := atypeAll_group envs hEA (.binaryApp op x₁ x₂) sts idx mem hI hW hM
    rw [hE1, hE2]
    simp only [atypeC, atypeAll]
    generalize group (varsOf (.binaryApp op x₁ x₂)) (canonTab envs) sts idx mem = g at hm hWg hMg ⊢
    have hIg : ∀ s ∈ g.sts, Inv (subst · (.binaryApp op x₁ x₂)) s := fun s hs => hI s (hm s hs)
    have hI1 : ∀ s ∈ downE kid0E g.sts, Inv (subst · x₁) s :=
      inv_downE kid0E (by simp [subst_binaryApp, kid0E]) hIg
    have hI2 : ∀ s ∈ downE kid1E g.sts, Inv (subst · x₂) s :=
      inv_downE kid1E (by simp [subst_binaryApp, kid1E]) hIg
    rw [atypeC_eq envs hEA x₁ _ g.idx g.mem hI1 (wf_downE _ hWg) (by simpa [length_downE] using hMg),
      atypeC_eq envs hEA x₂ _ g.idx g.mem hI2 (wf_downE _ hWg) (by simpa [length_downE] using hMg)]
    generalize atypeAll x₁ (downE kid0E g.sts) = A₁
    generalize atypeAll x₂ (downE kid1E g.sts) = A₂
    obtain ⟨m₁, rs₁⟩ := A₁
    obtain ⟨m₂, rs₂⟩ := A₂
    dsimp only
    simp only [expandM, expAnns_slim]
  | .hasAttr x₁ a, sts, idx, mem, hI, hW, hM => by
    obtain ⟨hm, hWg, -, -, -, -, hMg⟩ := group_spec envs hEA (.hasAttr x₁ a) sts idx mem hW hM
    obtain ⟨hE1, hE2⟩ := atypeAll_group envs hEA (.hasAttr x₁ a) sts idx mem hI hW hM
    rw [hE1, hE2]
    simp only [atypeC, atypeAll]
    generalize group (varsOf (.hasAttr x₁ a)) (canonTab envs) sts idx mem = g at hm hWg hMg ⊢
    have hIg : ∀ s ∈ g.sts, Inv (subst · (.hasAttr x₁ a)) s := fun s hs => hI s (hm s hs)
    have hI1 : ∀ s ∈ downE kid0E g.sts, Inv (subst · x₁) s :=
      inv_downE kid0E (by simp [subst_hasAttr, kid0E]) hIg
    rw [atypeC_eq envs hEA x₁ _ g.idx g.mem hI1 (wf_downE _ hWg) (by simpa [length_downE] using hMg)]
    generalize atypeAll x₁ (downE kid0E g.sts) = A₁
    obtain ⟨m₁, rs₁⟩ := A₁
    dsimp only
    simp only [expandM, expAnns_slim]
  | .extHasAttr x₁ a as, sts, idx, mem, hI, hW, hM => by
    obtain ⟨hm, hWg, -, -, -, -, hMg⟩ := group_spec envs hEA (.extHasAttr x₁ a as) sts idx mem hW hM
    obtain ⟨hE1, hE2⟩ := atypeAll_group envs hEA (.extHasAttr x₁ a as) sts idx mem hI hW hM
    rw [hE1, hE2]
    simp only [atypeC, atypeAll]
    generalize group (varsOf (.extHasAttr x₁ a as)) (canonTab envs) sts idx mem = g at hm hWg hMg ⊢
    have hIg : ∀ s ∈ g.sts, Inv (subst · (.extHasAttr x₁ a as)) s := fun s hs => hI s (hm s hs)
    have hI1 : ∀ s ∈ downE kid0E g.sts, Inv (subst · x₁) s :=
      inv_downE kid0E (by simp [subst_extHasAttr, kid0E]) hIg
    rw [atypeC_eq envs hEA x₁ _ g.idx g.mem hI1 (wf_downE _ hWg) (by simpa [length_downE] using hMg)]
    generalize atypeAll x₁ (downE kid0E g.sts) = A₁
    obtain ⟨m₁, rs₁⟩ := A₁
    dsimp only
    simp only [expandM, expAnns_slim]
  | .getAttr x₁ a, sts, idx, mem, hI, hW, hM => by
    obtain ⟨hm, hWg, -, -, -, -, hMg⟩ := group_spec envs hEA (.getAttr x₁ a) sts idx mem hW hM
    obtain ⟨hE1, hE2⟩ := atypeAll_group envs hEA (.getAttr x₁ a) sts idx mem hI hW hM
    rw [hE1, hE2]
    simp only [atypeC, atypeAll]
    generalize group (varsOf (.getAttr x₁ a)) (canonTab envs) sts idx mem = g at hm hWg hMg ⊢
    have hIg : ∀ s ∈ g.sts, Inv (subst · (.getAttr x₁ a)) s := fun s hs => hI s (hm s hs)
    have hI1 : ∀ s ∈ downE kid0E g.sts, Inv (subst · x₁) s :=
      inv_downE kid0E (by simp [subst_getAttr, kid0E]) hIg
    rw [atypeC_eq envs hEA x₁ _ g.idx g.mem hI1 (wf_downE _ hWg) (by simpa [length_downE] using hMg)]
    generalize atypeAll x₁ (downE kid0E g.sts) = A₁
    obtain ⟨m₁, rs₁⟩ := A₁
    dsimp only
    simp only [expandM, expAnns_slim]
  | .set xs, sts, idx, mem, hI, hW, hM => by
    obtain ⟨hm, hWg, -, -, -, -, hMg⟩ := group_spec envs hEA (.set xs) sts idx mem hW hM
    obtain ⟨hE1, hE2⟩ := atypeAll_group envs hEA (.set xs) sts idx mem hI hW hM
    rw [hE1, hE2]
    simp only [atypeC, atypeAll]
    generalize group (varsOf (.set xs)) (canonTab envs) sts idx mem = g at hm hWg hMg ⊢
    have hIg : ∀ s ∈ g.sts, Inv (subst · (.set xs)) s := fun s hs => hI s (hm s hs)
    have hI1 : ∀ s ∈ downE elemsE g.sts, Inv (fun env => xs.map (subst env)) s :=
      inv_downE elemsE (by simp [subst_set, elemsE]) hIg
    rw [atypeCList_eq envs hEA _ _ g.idx g.mem hI1 (wf_downE _ hWg) (by simpa [length_downE] using hMg)]
    generalize atypeAllList _ (downE elemsE g.sts) = A₁
    obtain ⟨ms, rss⟩ := A₁
    dsimp only
    simp only [expandM, expAnns_slim]
  | .record axs, sts, idx, mem, hI, hW, hM => by
    obtain ⟨hm, hWg, -, -, -, -, hMg⟩ := group_spec envs hEA (.record axs) sts idx mem hW hM
    obtain ⟨hE1, hE2⟩ := atypeAll_group envs hEA (.record axs) sts idx mem hI hW hM
    rw [hE1, hE2]
    simp only [atypeC, atypeAll]
    generalize group (varsOf (.record axs)) (canonTab envs) sts idx mem = g at hm hWg hMg ⊢
    have hIg : ∀ s ∈ g.sts, Inv (subst · (.record axs)) s := fun s hs => hI s (hm s hs)
    have hI1 : ∀ s ∈ downE fieldsE g.sts, Inv (fun env => axs.map fun (a, x) => (a, subst env x)) s :=
      inv_downE fieldsE (by simp [subst_record, fieldsE]) hIg
    rw [atypeCRec_eq envs hEA _ _ g.idx g.mem hI1 (wf_downE _ hWg) (by simpa [length_downE] using hMg)]
    generalize atypeAllRec _ (downE fieldsE g.sts) = A₁
    obtain ⟨ms, rss⟩ := A₁
    dsimp only
    simp only [expandM, expAnns_slim]
  | .call xfn xs, sts, idx, mem, hI, hW, hM => by
    obtain ⟨hm, hWg, -, -, -, -, hMg⟩ := group_spec envs hEA (.call xfn xs) sts idx mem hW hM
    obtain ⟨hE1, hE2⟩ := atypeAll_group envs hEA (.call xfn xs) sts idx mem hI hW hM
    rw [hE1, hE2]
    simp only [atypeC, atypeAll]
    generalize group (varsOf (.call xfn xs)) (canonTab envs) sts idx mem = g at hm hWg hMg ⊢
    have hIg : ∀ s ∈ g.sts, Inv (subst · (.call xfn xs)) s := fun s hs => hI s (hm s hs)
    have hI1 : ∀ s ∈ downE elemsE g.sts, Inv (fun env => xs.map (subst env)) s :=
      inv_downE elemsE (by simp [subst_call, elemsE]) hIg
    rw [atypeCList_eq envs hEA _ _ g.idx g.mem hI1 (wf_downE _ hWg) (by simpa [length_downE] using hMg)]
    generalize atypeAllList _ (downE elemsE g.sts) = A₁
    obtain ⟨ms, rss⟩ := A₁
    dsimp only
    simp only [expandM, expAnns_slim]

public theorem atypeCList_eq (envs : List TypeEnv) (hEA : SameEA envs) :
    ∀ (xs : List Expr) (sts : List (AIn (List Expr))) (idx mem : List Nat),
    (∀ s ∈ sts, Inv (fun env => xs.map (subst env)) s) → Wf envs sts idx →
    (∀ k ∈ mem, k < sts.length) →
    atypeCList (canonTab envs) xs sts idx mem =
      (expandMList mem (atypeAllList xs sts).1, (atypeAllList xs sts).2)
  | [], sts, idx, mem, hI, hW, hM => by
    simp only [atypeCList, atypeAllList, expandMList]
  | x :: xs, sts, idx, mem, hI, hW, hM => by
    have hI1 : ∀ s ∈ downE headE sts, Inv (subst · x) s := inv_downE headE (by simp [headE]) hI
    have hI2 : ∀ s ∈ downE List.tail sts, Inv (fun env => xs.map (subst env)) s :=
      inv_downE List.tail (by simp) hI
    simp only [atypeCList, atypeAllList]
    rw [atypeC_eq envs hEA x _ idx mem hI1 (wf_downE _ hW) (by simpa [length_downE] using hM)]
    dsimp only
    rw [atypeCList_eq envs hEA xs _ idx mem hI2 (wf_downE _ hW) (by simpa [length_downE] using hM)]
    generalize atypeAll x (downE headE sts) = A₁
    generalize atypeAllList xs (downE List.tail sts) = A₂
    obtain ⟨m, rs⟩ := A₁
    obtain ⟨ms, rss⟩ := A₂
    dsimp only
    simp only [expandMList]

public theorem atypeCRec_eq (envs : List TypeEnv) (hEA : SameEA envs) :
    ∀ (axs : List (Attr × Expr)) (sts : List (AIn (List (Attr × Expr)))) (idx mem : List Nat),
    (∀ s ∈ sts, Inv (fun env => axs.map fun (a, x) => (a, subst env x)) s) → Wf envs sts idx →
    (∀ k ∈ mem, k < sts.length) →
    atypeCRec (canonTab envs) axs sts idx mem =
      (expandMRec mem (atypeAllRec axs sts).1, (atypeAllRec axs sts).2)
  | [], sts, idx, mem, hI, hW, hM => by
    simp only [atypeCRec, atypeAllRec, expandMRec]
  | (a, x) :: axs, sts, idx, mem, hI, hW, hM => by
    have hI1 : ∀ s ∈ downE headRE sts, Inv (subst · x) s := inv_downE headRE (by simp [headRE]) hI
    have hI2 : ∀ s ∈ downE List.tail sts, Inv (fun env => axs.map fun (a, x) => (a, subst env x)) s :=
      inv_downE List.tail (by simp) hI
    simp only [atypeCRec, atypeAllRec]
    rw [atypeC_eq envs hEA x _ idx mem hI1 (wf_downE _ hW) (by simpa [length_downE] using hM)]
    dsimp only
    rw [atypeCRec_eq envs hEA axs _ idx mem hI2 (wf_downE _ hW) (by simpa [length_downE] using hM)]
    generalize atypeAll x (downE headRE sts) = A₁
    generalize atypeAllRec axs (downE List.tail sts) = A₂
    obtain ⟨m, rs⟩ := A₁
    obtain ⟨ms, rss⟩ := A₂
    dsimp only
    simp only [expandMRec]

end

/-! ### The root -/

theorem range_getD (envs : List TypeEnv) :
    (List.range envs.length).map (fun i => envs.getD i default) = envs := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_lt _ _ _ h₂]

/-- The root of the typing by classes is the root of the typing in each environment. -/
public theorem typeAllC_eq (envs : List TypeEnv) (hEA : SameEA envs) (x : Expr) :
    typeAllC (canonTab envs) envs x =
      ((atypeAll x (envs.map fun env => (env, some (subst env x, ∅)))).1,
       (atypeAll x (envs.map fun env => (env, some (subst env x, ∅)))).2.map resOf) := by
  rw [atypeAll_root envs x ∅]
  unfold typeAllC
  simp only
  have hWraw : Wf envs (envs.map fun env => ((env, some (x, ∅)) : AIn Expr)) (List.range envs.length) :=
    ⟨by rw [range_getD]; simp [Function.comp_def],
      fun i hi => List.mem_range.mp hi⟩
  have hMraw : ∀ k ∈ List.range envs.length,
      k < (envs.map fun env => ((env, some (x, ∅)) : AIn Expr)).length := fun k hk => by
    simp only [List.mem_range, List.length_map] at hk ⊢; exact hk
  obtain ⟨hm, hWg, hgm, hl, hlt, htr, hMg⟩ := group_spec envs hEA x _ _ _ hWraw hMraw
  generalize group (varsOf x) (canonTab envs) (envs.map fun env => ((env, some (x, ∅)) : AIn Expr))
    (List.range envs.length) (List.range envs.length) = g at hm hWg hgm hl hlt htr hMg ⊢
  -- the entries of `raw` are live with no capabilities
  have hraw : ∀ s ∈ g.sts, ∃ env, s = (env, some (x, ∅)) := by
    intro s hs
    obtain ⟨env, _, rfl⟩ := List.mem_map.mp (hm s hs)
    exact ⟨env, rfl⟩
  have hlenr : (envs.map fun env => ((env, some (x, ∅)) : AIn Expr)).length = envs.length := by simp
  rw [hlenr] at hl hlt
  have hsts : ∀ k, k < g.sts.length → ∃ env,
      g.sts.getD k default = (env, some (x, ∅)) := fun k hk =>
    let ⟨env, h⟩ := hraw _ (getD_mem _ _ _ hk); ⟨env, h⟩
  generalize hs : g.sts.map (fun (s : AIn Expr) => match s with
    | (env, _) => ((env, some (subst env x, ∅)) : AIn Expr)) = sts
  have hslen : sts.length = g.sts.length := by rw [← hs]; simp
  have hIs : ∀ s ∈ sts, Inv (subst · x) s := by
    intro s hs'
    rw [← hs] at hs'
    obtain ⟨s₀, _, rfl⟩ := List.mem_map.mp hs'
    obtain ⟨env, rfl⟩ := hraw s₀ ‹_›
    intro y c hy
    simp only [Option.some.injEq, Prod.mk.injEq] at hy
    exact hy.1.symm
  have hWs : Wf envs sts g.idx := by
    refine ⟨?_, hWg.2⟩
    rw [← hWg.1, ← hs]
    simp only [List.map_map]
    apply List.map_congr_left
    intro s₀ _
    rcases s₀ with ⟨env, o⟩
    rfl
  have hMs : ∀ k ∈ g.mem, k < sts.length := by rw [hslen]; exact hMg
  have hT : ∀ k, k < g.sts.length → tr x (sts.getD k default) = atype (g.sts.getD k default).1 x ∅ := by
    intro k hk
    obtain ⟨env, he⟩ := hsts k hk
    rw [← hs, getD_map' _ _ _ default _ hk, he]
    rfl
  rw [atypeC_eq envs hEA x sts g.idx g.mem hIs hWs hMs, atypeAll_merge x sts hIs]
  have hmemi : ∀ i, i < envs.length → g.mem.getD i 0 = g.own.getD i 0 := by
    intro i hi
    have hr : (List.range envs.length).getD i 0 = i := by
      rw [getD_lt _ _ _ (by simpa using hi)]; simp
    rw [hgm, getD_map' _ _ _ 0 _ (by simpa using hi), hr]
  have hE : envs.map (fun env => atype env x ∅) =
      g.mem.map fun k => (sts.map (tr x)).getD k ATree.dead := by
    apply map_eq_own envs g.mem _ _ default ATree.dead (by rw [hgm]; simp)
    intro i hi
    have hlt' := hlt i hi
    rw [hmemi i hi, getD_map' _ _ _ default _ (by rw [hslen]; exact hlt'), hT _ hlt']
    have h1 := htr i (by simpa using hi)
    rw [getD_map' _ _ _ default _ (by simpa using hi)] at h1
    obtain ⟨env, he⟩ := hsts _ hlt'
    rw [he] at h1 ⊢
    simpa [tr] using h1
  have hE2 : envs.map (fun env => (atype env x ∅).ann) =
      g.mem.map fun k => (sts.map fun s => (tr x s).ann).getD k none := by
    apply map_eq_own envs g.mem _ _ default none (by rw [hgm]; simp)
    intro i hi
    have hlt' := hlt i hi
    rw [hmemi i hi, getD_map' _ _ _ default _ (by rw [hslen]; exact hlt'), hT _ hlt']
    have h1 := htr i (by simpa using hi)
    rw [getD_map' _ _ _ default _ (by simpa using hi)] at h1
    obtain ⟨env, he⟩ := hsts _ hlt'
    rw [he] at h1 ⊢
    have h1' : atype (envs.getD i default) x ∅ = atype env x ∅ := by simpa [tr] using h1
    rw [h1']
  refine Prod.ext ?_ ?_
  · simp only
    rw [hE, merge_expand x _ g.mem (by simpa [hslen] using hMg)]
  · simp only
    rw [hE2, List.map_map]
    apply List.map_congr_left
    intro k hk
    simp only [Function.comp]

end Cedarc.Proof.Merged

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation
open Cedarc.Merged Cedarc.Proof.Merged

/-- The environments of a schema have the same `ets` and `acts`. -/
public theorem sameEA_environments (schema : Schema) : SameEA schema.environments := by
  intro e he e' he'
  simp only [Schema.environments, List.mem_map] at he he'
  obtain ⟨_, _, rfl⟩ := he
  obtain ⟨_, _, rfl⟩ := he'
  exact ⟨rfl, rfl⟩

/-- `typeAllInC` is `typeAllIn` on the environments of a schema. -/
public theorem typeAllInC_eq (p : Policy) (schema : Schema) :
    Cedarc.typeAllInC (canonTab schema.environments) p schema.environments =
      Cedarc.typeAllIn p schema.environments :=
  typeAllC_eq _ (sameEA_environments schema) p.toExpr

/-- Typing by classes of environments is `mergedIn` over the environments of the schema. -/
public theorem mergedInC_eq (p : Policy) (schema : Schema) :
    Cedarc.mergedInC (canonTab schema.environments) p schema =
      Cedarc.mergedIn p schema.environments := by
  simp only [Cedarc.mergedInC, Cedarc.mergedIn, typeAllInC_eq]

/-- `typePolicies` is the typing pass with `mergedIn` over the environments of the schema. -/
public theorem typePolicies_eq_ref (ps : Policies) (schema : Schema) :
    Cedarc.typePolicies ps schema = (do
      schema.validateWellFormed.mapError (s!"schema is not well formed: {·}")
      ps.forM (Cedarc.checkNames schema)
      ps.mapM (Cedarc.mergedIn · schema.environments)) := by
  have : (fun p => Cedarc.mergedInC (canonTab schema.environments) p schema) =
      fun p => Cedarc.mergedIn p schema.environments :=
    funext fun p => mergedInC_eq p schema
  simp only [Cedarc.typePolicies, this]

end Cedarc.Proof
