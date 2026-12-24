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
  CedarcSpec.Thm.Compilation.Validated — every policy set `validatePolicies`
  accepts (Cedar's validator, with `impossiblePolicy` accepted) compiles,
  once, for the schema, to its two programs, and only those compile.

  The compiler runs one typing pass, `typePolicies` (`Exec/Policy.lean`). It accepts a set
  exactly when the schema is well formed and `validatePolicies` accepts the set
  (`typePolicies_ok_of_accepted`, `typePolicies_accepted`): `validatePolicy_ok_iff_typechecks`
  says `validatePolicy` accepts a policy iff `checkEntities` does and `typecheckPolicy` succeeds
  in every environment, and `checkTyping_ok_iff` says the check inside `mergedIn` is the same
  `typecheckPolicy`. After the pass, the merged typing of each policy compiles at any offset
  (`compileAtL_total_typed`), so every expression of the codes compiles and the assembler
  succeeds (`assemble_total`), in every mode.

  This file is not a `module`: it uses Cedar's non-module typing theorems
  through `Thm/Authorization/PolicyCorrect.lean`.
-/
import CedarcSpec.Thm.Compilation.CompileTotal
import CedarcSpec.Thm.Authorization.PolicyCorrect
import CedarcSpec.Thm.Compilation.Spec

open Cedarx

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation
open Cedarx.Packed Cedarc.Merged
open Cedarc.IR Cedarc.Pass Cedarc.FullPath

theorem forM_ok_of_all {α ε : Type} {f : α → Except ε Unit} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = .ok ()) → xs.forM f = .ok ()
  | [], _ => rfl
  | y :: ys, h => by
    unfold List.forM
    rw [h y (by simp)]
    exact forM_ok_of_all (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem mem_zip_map_inv {α β : Type} (f : α → β) :
    ∀ {xs : List α} {x : α} {y : β}, (x, y) ∈ xs.zip (xs.map f) → x ∈ xs ∧ y = f x
  | z :: zs, x, y, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨by simp, rfl⟩
    · obtain ⟨h₁, h₂⟩ := mem_zip_map_inv f h
      exact ⟨List.mem_cons_of_mem _ h₁, h₂⟩

theorem mapM_ok_mem {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y, f x = .ok y
  | [], _, _, x, hx => by cases hx
  | y :: xs, ys, h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    obtain ⟨bs, hbs, -⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    cases hx with
    | head => exact ⟨b, hb⟩
    | tail _ hm => exact mapM_ok_mem hbs x hm

theorem mapM_ok_of_all {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, f x = .ok y) → ∃ ys, xs.mapM f = .ok ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨ys, hys⟩ := mapM_ok_of_all (fun x' hx' => h x' (List.mem_cons_of_mem _ hx'))
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys, bind, Except.bind, pure, Except.pure]⟩

/-- A policy that typechecks in every environment of `envs` has a merged typing over `envs`, and
    its blocks compile from any literal table and base index. -/
theorem mergedIn_ok_of_typechecks {p : Policy} {envs : List TypeEnv}
    (h : ∀ env ∈ envs, ∃ tx, typecheckPolicy p env = .ok tx) :
    ∃ m, mergedIn p envs = .ok m ∧ Compilable p.toExpr m := by
  have hcheck : ((envs.zip (envs.map fun env => Merged.atype env p.toExpr ∅)).forM
      fun (et : TypeEnv × ATree) => checkTyping p et.1 et.2) = .ok () :=
    forM_ok_of_all (fun ⟨env, t⟩ hm => by
      obtain ⟨henv, rfl⟩ := mem_zip_map_inv _ hm
      exact (Merged.checkTyping_ok_iff p env).2 (h env henv))
  refine ⟨Merged.merge p.toExpr (envs.map fun env => Merged.atype env p.toExpr ∅), ?_, ?_⟩
  · rw [Cedarc.Proof.mergedIn_eq]
    simp only [bind, Except.bind]
    rw [hcheck]
  · exact compilable_typed (x := p.toExpr) (envs := envs)
      (fun env henv => by
        obtain ⟨tx, htx⟩ := h env henv
        obtain ⟨c', hty⟩ := typeOf_of_typecheckPolicy htx
        exact ⟨_, hty⟩)

theorem compiles_seqs : ∀ (cs : List Code), (∀ c ∈ cs, LeavesCompile c) → LeavesCompile (seqs cs)
  | [], _ => trivial
  | c :: cs, h => ⟨h c (by simp), compiles_seqs cs (fun x hx => h x (by simp [hx]))⟩

theorem compiles_splitTree {blkIn : List EntityUID → Item → Code} {blk : Item → Code} :
    ∀ (vs : List Var) (cenvs : List TypeEnv) (L : List Item), (∀ it ∈ L, LeavesCompile (blk it)) →
      LeavesCompile (lowerTree blkIn blk (splitFull vs cenvs L))
  | [], cenvs, L, h => by
    simp only [splitFull, splitTree]
    exact compiles_indexTree (fun it : Item => it.2.1) cenvs _ L h
  | v :: vs, cenvs, L, h => by
    simp only [splitFull, splitTree]
    split
    · exact compiles_splitTree vs cenvs L h
    split
    · rw [Pass.lowerTree_typeIs]
      simp only [List.map_map, Function.comp_def, FullPath.filterMap_liveRefine]
      refine Pass.compiles_typeChain _ (fun e he => ?_)
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 he
      exact compiles_splitTree vs g.2 _ (fun it hit => h it (List.mem_filter.1 hit).1)
    · exact compiles_splitTree vs cenvs L h

theorem compiles_arrange (envs : List TypeEnv) (mode : Mode) (blk : Item → Code)
    (blkIn : List EntityUID → Item → Code) (items : List Item)
    (h : ∀ it ∈ items, LeavesCompile (blk it)) (hin : ∀ us, ∀ it ∈ items, LeavesCompile (blkIn us it)) :
    LeavesCompile (arrange envs mode blk blkIn items) := by
  have hs : ∀ L : List Item, (∀ it ∈ L, it ∈ items) → LeavesCompile (seqs (L.map blk)) := fun L hL =>
    compiles_seqs _ (fun c hc => by obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc; exact h it (hL it hit))
  unfold arrange
  rw [schedule_id]
  unfold fullTree
  cases mode with
  | plain =>
    rw [Pass.lowerTree_leaf]
    exact hs items (fun _ h => h)
  | dispatch =>
    rw [Pass.lowerTree_seq]
    refine ⟨?_, compiles_indexTree (fun it : Item => it.2.1) envs _ _
      (fun it hit => h it (List.mem_filter.1 hit).1)⟩
    unfold dispatchTree
    split
    · rw [Pass.lowerTree_leaf]
      exact hs _ (fun _ h => (List.mem_filter.1 h).1)
    · rw [Pass.lowerTree_action, List.map_map]
      refine compiles_dispatchIn _ (fun g hg => ?_)
      obtain ⟨us, -, rfl⟩ := List.mem_map.1 hg
      unfold classTree
      exact compiles_splitTree _ _ _ (fun it hit =>
        hin us it (List.mem_filter.1 (List.mem_filter.1 hit).1).1)

theorem compiles_handledRes (k : Nat) {x : Expr} {m : Merged.MTypedExpr} (h : Compilable x m) :
    LeavesCompile (handledRes k m) := by
  unfold handledRes
  exact ⟨⟨h.total, trivial⟩, trivial⟩

theorem compiles_block {decided : Bool} {it : Item} {m : Merged.MTypedExpr}
    (h : Compilable it.2.1.toExpr m) : LeavesCompile (block decided it m) := by
  unfold block; split
  · exact peel_compiles (tail := handledRes it.1) (fun x m hm => compiles_handledRes _ hm) _ _ h
  · exact ⟨h.total, trivial⟩

theorem compiles_fullBlock {it : Item} (h : Compilable it.2.1.toExpr it.2.2) :
    LeavesCompile (fullBlock it) := compiles_block h

/-- The typing of an item restricted to the environments of a class compiles, if its policy
    typechecks in the environments of `envs` and its typing is the merged typing over them. -/
theorem classTyping_compiles {p : Policy} {envs : List TypeEnv} {m : Merged.MTypedExpr}
    (hm : m = Merged.merge p.toExpr (envs.map fun env => Merged.atype env p.toExpr ∅))
    (hall : ∀ env ∈ envs, ∃ tx, typecheckPolicy p env = .ok tx) (us : List EntityUID) :
    Compilable p.toExpr (classTyping envs us m) := by
  subst hm
  unfold classTyping
  rw [Merged.restrict_merge_filter envs (fun env => us.contains env.reqty.action)
    (fun env => Merged.atype env p.toExpr ∅)]
  exact compilable_typed (x := p.toExpr)
    (envs := envs.filter fun env => us.contains env.reqty.action)
    (fun env henv => by
      obtain ⟨tx, htx⟩ := hall env (List.mem_filter.1 henv).1
      obtain ⟨c', hty⟩ := typeOf_of_typecheckPolicy htx
      exact ⟨_, hty⟩)

theorem compiles_classBlock {envs : List TypeEnv} {us : List EntityUID} {it : Item}
    (h₁ : Compilable it.2.1.toExpr it.2.2)
    (h₂ : Compilable it.2.1.toExpr (classTyping envs us it.2.2)) :
    LeavesCompile (classBlock envs us it) := by
  unfold classBlock
  split
  · exact compiles_block h₂
  · exact compiles_fullBlock h₁

theorem compileProg_total {ets : Cedar.Validation.EntitySchema} {nres : Nat} {c : Code} (h : LeavesCompile c) :
    ∃ p, compileProg ets nres c = .ok p := by
  obtain ⟨cp, hcp⟩ := assemble_total h nres
  exact ⟨{ prog := (toPackedProg (resolveHints ets (Steps.progCode cp))).1,
            arena := (toPackedProg (resolveHints ets (Steps.progCode cp))).2, nres },
    by simp [compileProg, assembleProg, hcp, bind, Except.bind]⟩

theorem mapM_error_mem {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {e : ε}, xs.mapM f = .error e → ∃ x ∈ xs, f x = .error e
  | [], _, h => by cases h
  | y :: xs, e, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h; exact ⟨y, by simp, by assumption⟩
    · split at h
      · cases h
        obtain ⟨x, hx, hfx⟩ := mapM_error_mem (by assumption)
        exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
      · cases h

/-- `typecheckPolicy` fails only with `typeError`. -/
theorem typecheckPolicy_error {p : Policy} {env : TypeEnv} {e : ValidationError}
    (h : typecheckPolicy p env = .error e) : ∃ e', e = .typeError p.id e' := by
  unfold typecheckPolicy at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · cases h; exact ⟨_, rfl⟩
  · cases h; exact ⟨_, rfl⟩

/-- A policy `typecheckPolicyWithEnvironments` accepts, or rejects only because it is
    typed `false` in every environment, typechecks in every environment: both outcomes
    come after its `mapM typecheckPolicy` succeeded. -/
theorem typecheckPolicyWithEnvironments_typechecks {p : Policy} {schema : Schema}
    {r : ValidationResult} (hr : typecheckPolicyWithEnvironments typecheckPolicy p schema = r)
    (hne : ∀ e, r = .error e → ∃ id, e = .impossiblePolicy id) :
    ∀ env ∈ schema.environments, ∃ tx, typecheckPolicy p env = .ok tx := by
  intro env henv
  simp only [typecheckPolicyWithEnvironments, bind, Except.bind] at hr
  split at hr
  · rename_i e he
    obtain ⟨id, rfl⟩ := hne _ hr.symm
    revert he
    unfold Except.mapError
    split <;> simp
  · split at hr
    · rename_i e he
      obtain ⟨id, rfl⟩ := hne _ hr.symm
      obtain ⟨x, -, hx⟩ := mapM_error_mem he
      obtain ⟨e', he'⟩ := typecheckPolicy_error hx
      cases he'
    · rename_i txs htxs
      exact mapM_ok_mem htxs env henv

/-- `typecheckPolicyWithEnvironments` reports `impossiblePolicy` only for its policy. -/
theorem typecheckPolicyWithEnvironments_impossible {p : Policy} {schema : Schema} {id : PolicyID}
    (h : typecheckPolicyWithEnvironments typecheckPolicy p schema = .error (.impossiblePolicy id)) :
    id = p.id := by
  simp only [typecheckPolicyWithEnvironments, bind, Except.bind] at h
  split at h
  · rename_i e he
    cases h
    revert he
    unfold Except.mapError
    split <;> simp
  · split at h
    · rename_i e he
      cases h
      obtain ⟨x, -, hx⟩ := mapM_error_mem he
      obtain ⟨e', he'⟩ := typecheckPolicy_error hx
      cases he'
    · split at h
      · cases h; rfl
      · cases h

/-- `validatePolicy` accepts exactly what Cedar's validator accepts or rejects only
    with `impossiblePolicy`. -/
theorem validatePolicy_ok_iff (p : Policy) (schema : Schema) :
    validatePolicy p schema = .ok () ↔
      validate [p] schema = .ok () ∨ validate [p] schema = .error (.impossiblePolicy p.id) := by
  have hv : validate [p] schema = typecheckPolicyWithEnvironments typecheckPolicy p schema := by
    unfold validate
    show (do typecheckPolicyWithEnvironments typecheckPolicy p schema; [].forM _) = _
    cases typecheckPolicyWithEnvironments typecheckPolicy p schema <;> rfl
  rw [hv]
  unfold validatePolicy
  generalize hr : typecheckPolicyWithEnvironments typecheckPolicy p schema = r
  cases r with
  | ok u => cases u; simp
  | error e =>
    cases e with
    | impossiblePolicy id =>
      have := typecheckPolicyWithEnvironments_impossible hr
      subst this
      simp
    | _ => simp

/-- `validatePolicies` accepts every set Cedar's `validate` accepts. -/
theorem validatePolicies_of_validate {ps : Policies} {schema : Schema}
    (h : validate ps schema = .ok ()) : validatePolicies ps schema = .ok () := by
  refine forM_ok_of_all fun p hp => ?_
  have hpol := Merged.forM_ok_mem h p hp
  unfold validatePolicy
  rw [hpol]

/-- `validatePolicy` accepts a policy iff it names only declared entities and
    typechecks in every environment. -/
theorem validatePolicy_ok_iff_typechecks (p : Policy) (schema : Schema) :
    validatePolicy p schema = .ok () ↔
      checkEntities schema p.toExpr = .ok () ∧
        ∀ env ∈ schema.environments, ∃ tx, typecheckPolicy p env = .ok tx := by
  unfold validatePolicy
  generalize hr : typecheckPolicyWithEnvironments typecheckPolicy p schema = r
  constructor
  · intro h
    have hne : ∀ e, r = .error e → ∃ id, e = .impossiblePolicy id := by
      intro e he
      subst he
      cases e <;> first | exact ⟨_, rfl⟩ | cases h
    refine ⟨?_, typecheckPolicyWithEnvironments_typechecks hr hne⟩
    cases hc : checkEntities schema p.toExpr with
    | ok u => rfl
    | error e =>
      simp only [typecheckPolicyWithEnvironments, hc, Except.mapError, bind, Except.bind] at hr
      obtain ⟨id, hid⟩ := hne _ hr.symm
      cases hid
  · rintro ⟨hc, hty⟩
    obtain ⟨txs, htxs⟩ := mapM_ok_of_all hty
    simp only [typecheckPolicyWithEnvironments, hc, Except.mapError, bind, Except.bind, htxs] at hr
    subst hr
    by_cases ha : allFalse txs = true <;> simp [ha]

/-- The typing pass accepts a set `validatePolicies` accepts, with a well-formed, non-vacuous
    schema. -/
theorem typePolicies_ok_of_accepted {ps : Policies} {schema : Schema}
    (hw : schema.validateWellFormed = .ok ()) (hnv : Cedarc.Schema.NonVacuous schema)
    (h : validatePolicies ps schema = .ok ()) :
    ∃ ms, typePolicies ps schema = .ok ms := by
  have hv : ∀ p ∈ ps, validatePolicy p schema = .ok () := Merged.forM_ok_mem h
  have hm : ∀ p ∈ ps, ∃ m, mergedIn p schema.environments = .ok m := fun p hp => by
    obtain ⟨m, hm, -⟩ := mergedIn_ok_of_typechecks ((validatePolicy_ok_iff_typechecks p schema).1 (hv p hp)).2
    exact ⟨m, hm⟩
  obtain ⟨ms, hms⟩ := mapM_ok_of_all hm
  refine ⟨ms, ?_⟩
  rw [typePolicies_eq_ref]
  simp only [hw, Except.mapError, bind, Except.bind]
  rw [forM_ok_of_all (fun p hp => by
    unfold checkNames
    rw [((validatePolicy_ok_iff_typechecks p schema).1 (hv p hp)).1]; rfl)]
  have hne : schema.environments.isEmpty = false := by
    simpa [Cedarc.Schema.NonVacuous, List.isEmpty_iff] using hnv
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact hms

/-- The typing pass accepts a set only if the schema is well formed and `validatePolicies`
    accepts it. -/
theorem typePolicies_accepted {ps : Policies} {schema : Schema} {ms : List MTypedExpr}
    (h : typePolicies ps schema = .ok ms) :
    schema.validateWellFormed = .ok () ∧ validatePolicies ps schema = .ok () := by
  obtain ⟨hw, he, hF⟩ := typePolicies_inv h
  refine ⟨hw, forM_ok_of_all fun p hp => ?_⟩
  obtain ⟨m, -, hm⟩ := List.forall₂_implies_all_left hF p hp
  exact (validatePolicy_ok_iff_typechecks p schema).2 ⟨he p hp, Merged.mergedIn_typechecks hm⟩

/-- The decision program compiles after the typing pass. -/
theorem decisionProg_total {ps : Policies} {ms : List MTypedExpr} {schema : Schema}
    (hF : List.Forall₂ (fun p m => mergedIn p schema.environments = .ok m) ps ms) :
    ∃ d, decisionProg ps ms schema = .ok d := by
  have hl : LeavesCompile (Steps.decisionCode schema.environments ps ms) :=
    (OptPasses.decisionCode_ok hF).2.2
  obtain ⟨d, hd⟩ := compileProg_total (ets := schema.ets) (nres := 1) hl
  exact ⟨d, hd⟩

theorem forall₂_exists {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : ∀ x ∈ l₁, ∃ y, R x y := by
  induction h with
  | nil => intro x hx; cases hx
  | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, hab⟩
    · exact ih x hx

/-- The full program compiles for policies that all merge their typings and compile. -/
theorem fullProg_total_aux {qs : Policies} {ms : List MTypedExpr} {schema : Schema} {mode : Mode}
    (hF : List.Forall₂ (fun p m => mergedIn p schema.environments = .ok m) qs ms)
    (hty : ∀ p ∈ qs, ∃ m, mergedIn p schema.environments = .ok m ∧ Compilable p.toExpr m) :
    ∃ full : PProg,
      compileProg schema.ets qs.length (codeOf schema.environments mode (qs.zip ms)) = .ok full := by
  have hitems : ∀ it ∈ index 0 (qs.zip ms), Compilable it.2.1.toExpr it.2.2 := by
    intro it hit
    obtain ⟨i, hi, -⟩ := mem_index.1 hit
    have hm := mem_zip_forall₂ hF (List.mem_of_getElem? hi)
    obtain ⟨m', hm', hc⟩ := hty it.2.1 (List.of_mem_zip (List.mem_of_getElem? hi)).1
    rw [hm] at hm'
    cases hm'
    exact hc
  have hclass : ∀ it ∈ index 0 (qs.zip ms), ∀ us : List EntityUID,
      Compilable it.2.1.toExpr (classTyping schema.environments us it.2.2) := by
    intro it hit us
    obtain ⟨i, hi, -⟩ := mem_index.1 hit
    have hm := mem_zip_forall₂ hF (List.mem_of_getElem? hi)
    exact classTyping_compiles (mergedIn_inv hm) (Merged.mergedIn_typechecks hm) us
  exact compileProg_total (ets := schema.ets) (nres := qs.length)
    (c := codeOf schema.environments mode (qs.zip ms))
    ⟨compiles_arrange _ mode _ _ _ (fun it h => compiles_fullBlock (hitems it (List.mem_filter.1 h).1))
      (fun us it h => compiles_classBlock (hitems it (List.mem_filter.1 h).1)
        (hclass it (List.mem_filter.1 h).1 us)), trivial⟩

/-- The full program compiles after the typing pass, in every mode. -/
theorem fullProg_total {ps : Policies} {ms : List MTypedExpr} {schema : Schema} {mode : Mode}
    (hF : List.Forall₂ (fun p m => mergedIn p schema.environments = .ok m) ps ms) :
    ∃ full, fullProg ps ms schema mode = .ok full := by
  obtain ⟨h1, h2, h3⟩ := OptPasses.policiesAll_inv OptPasses.fullPolicySteps
    (fun envs a => (congrFun (congrFun OptPasses.fullPolicySteps_run envs) a).symm) hF
  have hty : ∀ q ∈ (Steps.policiesAll Steps.fullPolicy schema.environments ps ms).map Prod.fst,
      ∃ m, mergedIn q schema.environments = .ok m ∧ Compilable q.toExpr m := by
    intro q hq
    obtain ⟨m, -, hmq⟩ := List.forall₂_implies_all_left h2 q hq
    exact mergedIn_ok_of_typechecks (Merged.mergedIn_typechecks hmq)
  obtain ⟨full, hfull⟩ := fullProg_total_aux (mode := mode) h2 hty
  rw [← h3, ← simLength h1] at hfull
  exact ⟨full, hfull⟩

/-- A policy set `validatePolicies` accepts, with a well-formed, non-vacuous
    schema, compiles for its decision. -/
theorem compileDecision_ok_of_accepted {ps : Policies} {schema : Schema}
    (hw : schema.validateWellFormed = .ok ())
    (hnv : Cedarc.Schema.NonVacuous schema) (h : validatePolicies ps schema = .ok ()) :
    ∃ d, compileDecision ps schema = .ok d := by
  obtain ⟨ms, hms⟩ := typePolicies_ok_of_accepted hw hnv h
  obtain ⟨d, hd⟩ := decisionProg_total (typePolicies_inv hms).2.2
  exact ⟨d, by unfold compileDecision; rw [hms]; exact hd⟩

/-- A policy set the Cedar validator accepts, with a well-formed, non-vacuous
    schema, compiles for its decision. -/
theorem compileDecision_ok_of_validate {ps : Policies} {schema : Schema}
    (hw : schema.validateWellFormed = .ok ())
    (hnv : Cedarc.Schema.NonVacuous schema) (h : validate ps schema = .ok ()) :
    ∃ d, compileDecision ps schema = .ok d :=
  compileDecision_ok_of_accepted hw hnv (validatePolicies_of_validate h)

/-- A policy set `validatePolicies` accepts, with a well-formed, non-vacuous
    schema, compiles, to either kind, in every mode. -/
theorem compilePolicySet_ok_of_accepted {ps : Policies} {schema : Schema} {kind : Kind}
    {mode : Mode} (hw : schema.validateWellFormed = .ok ())
    (hnv : Cedarc.Schema.NonVacuous schema) (h : validatePolicies ps schema = .ok ()) :
    ∃ cps, compilePolicySet ps schema kind mode = .ok cps := by
  obtain ⟨ms, hms⟩ := typePolicies_ok_of_accepted hw hnv h
  have hF := (typePolicies_inv hms).2.2
  unfold compilePolicySet compileTyped
  simp only [hms, bind, Except.bind]
  cases kind with
  | full =>
    obtain ⟨p, hp⟩ := fullProg_total (mode := mode) hF
    simp only [hp]
    exact ⟨_, rfl⟩
  | decision =>
    obtain ⟨p, hp⟩ := decisionProg_total hF
    simp only [hp]
    exact ⟨_, rfl⟩

/-- A policy set the Cedar validator accepts, with a well-formed, non-vacuous
    schema, compiles, to either kind, in every mode. -/
theorem compilePolicySet_ok_of_validate {ps : Policies} {schema : Schema} {kind : Kind}
    {mode : Mode} (hw : schema.validateWellFormed = .ok ())
    (hnv : Cedarc.Schema.NonVacuous schema) (h : validate ps schema = .ok ()) :
    ∃ cps, compilePolicySet ps schema kind mode = .ok cps :=
  compilePolicySet_ok_of_accepted hw hnv (validatePolicies_of_validate h)

/-- A policy set compiles only if its schema is well formed and `validatePolicies`
    accepts it. -/
theorem compilePolicySet_accepted {ps : Policies} {schema : Schema} {kind : Kind} {mode : Mode}
    {cps : PCompiledPolicySet} (h : compilePolicySet ps schema kind mode = .ok cps) :
    schema.validateWellFormed = .ok () ∧ validatePolicies ps schema = .ok () := by
  obtain ⟨-, -, ms, hms, -⟩ := compilePolicySet_inv h
  exact typePolicies_accepted hms

/-- A policy set compiles for its decision only if its schema is well formed and
    `validatePolicies` accepts it. -/
theorem compileDecision_accepted {ps : Policies} {schema : Schema} {p : PProg}
    (h : compileDecision ps schema = .ok p) :
    schema.validateWellFormed = .ok () ∧ validatePolicies ps schema = .ok () := by
  obtain ⟨ms, hms, -⟩ := compileDecision_inv h
  exact typePolicies_accepted hms

end Cedarc.Proof
