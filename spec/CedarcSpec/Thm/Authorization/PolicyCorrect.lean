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
  CedarcSpec.Thm.Authorization.PolicyCorrect — a policy set
  compiled once for a schema computes Cedar's response and decision on
  requests of every environment of the schema.

  The proof composes four independent results:

  * typing (`mergedFacts`): for a policy the validator accepts, the code
    compiled from its merged typing simulates `evaluate` (`compileAt_sim`), and
    `evaluate` returns a boolean or one of Cedar's runtime errors, never
    `typeError` (`typecheck_policy_is_sound`);
  * the two paths (`Thm/Pass/Full.lean`, `Thm/Pass/Decision.lean`): the
    codes, by `Code.exec`, end with the statuses and with the decision;
  * the assembler (`Thm/Program/Assemble.lean`): the program machine runs the
    assembled codes as `Code.exec` says;
  * the VM (`CedarxSpec/Thm/VM/ProgSim.lean`): the executable VM runs a program as the
    program machine does, or runs out of memory.

  Not a `module`: Cedar's typing theorems are in non-module files.
-/
import CedarcSpec.Thm.ListLemmas
import CedarcSpec.Thm.Evaluation.VMCorrect
import CedarcSpec.Thm.Authorization.PolicyP
import CedarcSpec.Thm.Authorization.StepsP
import CedarcSpec.OptPassesTransfer
import CedarcSpec.OptPassesBytecode
import CedarcSpec.Thm.Authorization.ResponseP
import CedarcSpec.Thm.Pass.Full
import CedarcSpec.Thm.Pass.Decision
import CedarcSpec.Thm.Authorization.Normalize
import CedarcSpec.Thm.Program.Assemble
import CedarxSpec.Thm.VM.ProgSim
import CedarcSpec.Thm.Evaluation.InputOK
import Cedar.Thm.Data.List.Lemmas
import CedarcSpec.Thm.MergedTyping.Agree
import Cedar.Thm.Validation.Validator
import Cedar.Thm.WellTyped.Expr.TypeLifting

open Cedarx

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation Cedar.Thm
open Cedarx.Packed Cedarx.InstrSem Cedarc.Compiler Cedarx.Simulate
open Cedarc.IR Cedarc.Pass Cedarc.FullPath Cedarx.ProgSem

/-- `typecheckPolicy` succeeding gives the typing `vm_correct` needs. -/
theorem typeOf_of_typecheckPolicy {p : Policy} {env : TypeEnv} {tx : TypedExpr}
    (h : typecheckPolicy p env = .ok tx) :
    ∃ c', typeOf (substituteAction env.reqty.action p.toExpr) ∅ env = .ok (tx, c') := by
  unfold typecheckPolicy at h
  dsimp only at h
  split at h
  · next tx₀ cap hty =>
    split at h
    · cases h; exact ⟨cap, hty⟩
    · cases h
  · cases h

/-! ### Policy sets -/

/-- The typing of `p` over the environments of a class `us` of the request's action, restricted
    from its typing over `envs` (`Pass.classTyping`), is valid for the request: the class's
    environments include the request's. -/
theorem classValid {p : Policy} {envs : List TypeEnv} {m : Merged.MTypedExpr} {env : TypeEnv}
    {req : Request} {es : Entities}
    (hm : m = Merged.merge p.toExpr (envs.map fun env => Merged.atype env p.toExpr ∅))
    (hall : ∀ env ∈ envs, ∃ tx, typecheckPolicy p env = .ok tx) (hmem : env ∈ envs)
    (henv : InstanceOfWellFormedEnvironment req es env)
    {us : List EntityUID} (hu : req.action ∈ us) :
    Valid req es p.toExpr (classTyping envs us m) := by
  subst hm
  unfold classTyping
  rw [Merged.restrict_merge_filter envs (fun env => us.contains env.reqty.action)
    (fun env => Merged.atype env p.toExpr ∅)]
  have hmem' : env ∈ envs.filter fun env => us.contains env.reqty.action :=
    List.mem_filter.2 ⟨hmem, by simpa [henv.2.1.2.1] using hu⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (List.mem_map_of_mem
    (f := fun env => Merged.atype env p.toExpr ∅) hmem')
  exact valid_of_typing hk (hall env hmem) henv

/-- Where the typing of `p` over `envs` is safe (`safeAnns`), `p` evaluates to a boolean on a
    request of an environment of `envs`: its annotation for that environment is safe
    (`safeT`), so it raises none of the errors the typing allows
    (`DecisionPath.safeTC_noErr_of_typeOf`), and the typing allows no other. -/
theorem merged_safe {p : Policy} {envs : List TypeEnv} {m : Merged.MTypedExpr} {env : TypeEnv}
    {req : Request} {es : Entities}
    (hm : m = Merged.merge p.toExpr (envs.map fun env => Merged.atype env p.toExpr ∅))
    (hall : ∀ env ∈ envs, ∃ tx, typecheckPolicy p env = .ok tx) (hmem : env ∈ envs)
    (henv : InstanceOfWellFormedEnvironment req es env) (hs : safeAnns m = true) :
    ∃ b, evaluate p.toExpr req es = .ok (.prim (.bool b)) := by
  subst hm
  obtain ⟨tx, htc⟩ := hall env hmem
  obtain ⟨c', hty⟩ := typeOf_of_typecheckPolicy htc
  have hann : Merged.slimAnn (some (Except.ok (tx, c'))) ∈
      (Merged.merge p.toExpr (envs.map fun env => Merged.atype env p.toExpr ∅)).anns :=
    Merged.sann_mem_merge (List.mem_map.2 ⟨env, hmem, rfl⟩)
      (by rw [Merged.atype_ann]; exact congrArg some hty)
  have h := List.all_eq_true.1 hs _ hann
  have hn := DecisionPath.safeTC_noErr_of_typeOf henv (empty_capabilities_invariant req es) hty
    (by rwa [Merged.annSafe_ok] at h)
  obtain ⟨b, hb⟩ := typecheck_policy_is_sound henv htc
  unfold EvaluatesTo at hb
  rcases hb with h | h | h | h
  · exact absurd (Or.inl rfl) (hn _ h)
  · exact absurd (Or.inr (Or.inl rfl)) (hn _ h)
  · exact absurd (Or.inr (Or.inr rfl)) (hn _ h)
  · exact ⟨b, h⟩

/-- `merged_safe` for the typing restricted to the environments of a class of actions that
    holds the request's action (`classTyping`). -/
theorem classSafe {p : Policy} {envs : List TypeEnv} {m : Merged.MTypedExpr} {env : TypeEnv}
    {req : Request} {es : Entities}
    (hm : m = Merged.merge p.toExpr (envs.map fun env => Merged.atype env p.toExpr ∅))
    (hall : ∀ env ∈ envs, ∃ tx, typecheckPolicy p env = .ok tx) (hmem : env ∈ envs)
    (henv : InstanceOfWellFormedEnvironment req es env)
    {us : List EntityUID} (hu : req.action ∈ us) (hs : safeAnns (classTyping envs us m) = true) :
    ∃ b, evaluate p.toExpr req es = .ok (.prim (.bool b)) := by
  subst hm
  unfold classTyping at hs
  rw [Merged.restrict_merge_filter envs (fun env => us.contains env.reqty.action)
    (fun env => Merged.atype env p.toExpr ∅)] at hs
  have hmem' : env ∈ envs.filter fun env => us.contains env.reqty.action :=
    List.mem_filter.2 ⟨hmem, by simpa [henv.2.1.2.1] using hu⟩
  exact merged_safe rfl (fun e he => hall e (List.mem_filter.1 he).1) hmem' henv hs

/-- `ItemSafe` for the item of a policy typed over `envs`. -/
theorem itemSafe_of_merged {p : Policy} {envs : List TypeEnv} {m : Merged.MTypedExpr} {env : TypeEnv}
    {req : Request} {es : Entities} {k : Nat}
    (hm : m = Merged.merge p.toExpr (envs.map fun env => Merged.atype env p.toExpr ∅))
    (hall : ∀ env ∈ envs, ∃ tx, typecheckPolicy p env = .ok tx) (hmem : env ∈ envs)
    (henv : InstanceOfWellFormedEnvironment req es env) :
    ItemSafe envs req es (k, p, m) where
  whole hs := merged_safe hm hall hmem henv hs
  cls _ hu hs := classSafe hm hall hmem henv hu hs
  valid := by
    subst hm
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (List.mem_map_of_mem
      (f := fun env => Merged.atype env p.toExpr ∅) hmem)
    exact valid_of_typing hk (hall env hmem) henv
  validCls _ hu := classValid hm hall hmem henv hu

theorem mem_zip_forall₂ {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {x : α × β}, x ∈ l₁.zip l₂ → R x.1 x.2
  | [], [], .nil, _, h => by simp at h
  | a :: xs, b :: ys, .cons hab hr, x, h => by
    simp only [List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact hab
    · exact mem_zip_forall₂ hr h

/-! ### The leaves of the codes -/

theorem leaves_seqs {E : Env} : ∀ (cs : List Code), (∀ c ∈ cs, LeavesOK E c) → LeavesOK E (seqs cs)
  | [], _ => trivial
  | c :: cs, h => ⟨h c (by simp), leaves_seqs cs (fun x hx => h x (by simp [hx]))⟩

/-- The leaves of the blocks of `L` split by type, on a request of an
    environment of `cenvs`. -/
theorem leaves_splitTree {E : Env} {env : TypeEnv} {blkIn : List EntityUID → Item → Code}
    {blk : Item → Code} (henv : InstanceOfWellFormedEnvironment E.req E.es env) :
    ∀ (vs : List Var), (∀ v ∈ vs, v ≠ .context) → ∀ (cenvs : List TypeEnv) (L : List Item),
      env ∈ cenvs → (∀ it ∈ L, LeavesOK E (blk it)) →
      LeavesOK E (lowerTree blkIn blk (splitFull vs cenvs L))
  | [], _, cenvs, L, _, h => by
    simp only [splitFull, splitTree]
    exact leaves_indexTree (fun it : Item => it.2.1) cenvs _ L h
  | v :: vs, hv, cenvs, L, hmem, h => by
    have hvs : ∀ w ∈ vs, w ≠ .context := fun w hw => hv w (by simp [hw])
    simp only [splitFull, splitTree]
    split
    · exact leaves_splitTree henv vs hvs cenvs L hmem h
    split
    · obtain ⟨u, hu, hut⟩ := entityVar_type henv (hv v (by simp))
      obtain ⟨g, hg, hgt⟩ := groupsOf_cover (v := v) hmem
      rw [lowerTree_typeIs]
      simp only [List.map_map, Function.comp_def, filterMap_liveRefine]
      refine typeChain_leaves hu _
        ⟨(g.1, lowerTree blkIn blk (splitFull vs g.2 (L.filter (liveFor g.2)))),
          List.mem_map.2 ⟨g, hg, rfl⟩, by show g.1 = u.ty; rw [hgt, hut]⟩
        (fun e he het => ?_)
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 he
      have het' : g'.1 = u.ty := het
      have hin : env ∈ g'.2 := by
        rw [mem_groupsOf hg']
        exact List.mem_filter.2 ⟨hmem, by simp [het', hut]⟩
      exact leaves_splitTree henv vs hvs g'.2 _ hin (fun it hit => h it (List.mem_filter.1 hit).1)
    · exact leaves_splitTree henv vs hvs cenvs L hmem h

/-- The leaves of the arranged blocks, from those of each block; the block of a
    class is needed only for a class of the request's action, which is an
    action of `envs`. -/
theorem leaves_arrange {E : Env} (envs : List TypeEnv) (mode : Mode) (blk : Item → Code)
    (blkIn : List EntityUID → Item → Code)
    (items : List Item) {env : TypeEnv} (hmem : env ∈ envs)
    (henv : InstanceOfWellFormedEnvironment E.req E.es env) (hact : E.req.action ∈ envActions envs)
    (h : ∀ it ∈ items, LeavesOK E (blk it))
    (hin : ∀ us, E.req.action ∈ us → ∀ it ∈ items, LeavesOK E (blkIn us it)) :
    LeavesOK E (arrange envs mode blk blkIn items) := by
  have hs : ∀ L : List Item, (∀ it ∈ L, it ∈ items) → LeavesOK E (seqs (L.map blk)) := fun L hL =>
    leaves_seqs _ (fun c hc => by obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc; exact h it (hL it hit))
  unfold arrange
  rw [schedule_id]
  unfold fullTree
  cases mode with
  | plain =>
    rw [lowerTree_leaf]
    exact hs items (fun _ h => h)
  | dispatch =>
    rw [lowerTree_seq]
    refine ⟨?_, leaves_indexTree (fun it : Item => it.2.1) envs _ _
      (fun it hit => h it (List.mem_filter.1 hit).1)⟩
    unfold dispatchTree
    split
    · rw [lowerTree_leaf]
      exact hs _ (fun _ h => (List.mem_filter.1 h).1)
    · generalize hL : items.filter (!anyAction ·.2.1) = L
      generalize hcs : actionClasses envs L = cs
      obtain ⟨g, hg, hu⟩ := groupByKey_cover (fun a => (L.filter (mayHold envs a)).map (·.1)) hact
      have hg' := (largestLast_perm (fun g : List Nat × List EntityUID => g.2.length) _).mem_iff.2 hg
      have hus : g.2 ∈ cs := by
        rw [← hcs]; exact List.mem_map.2 ⟨g, hg', rfl⟩
      rw [lowerTree_action, List.map_map]
      simp only [Function.comp_def]
      refine dispatchIn_leaves _ ⟨_, List.mem_map.2 ⟨g.2, hus, rfl⟩, hu⟩ (fun b hb hbu => ?_)
      obtain ⟨us, -, rfl⟩ := List.mem_map.1 hb
      simp only at hbu ⊢
      unfold classTree
      exact leaves_splitTree henv IR.splitVars DecisionPath.splitVars_ne _ _
        (DecisionPath.mem_envsOf henv hmem hbu) (fun it hit => by
          rw [← hL] at hit
          exact hin us hbu it (List.mem_filter.1 (List.mem_filter.1 hit).1).1)

/-- For a request of an environment of `envs` in which the policy typechecks, the code of its
    merged typing over `envs` (`mergedIn`) simulates `evaluate`, which returns a boolean or one
    of Cedar's runtime errors. -/
theorem mergedFacts {p : Policy} {envs : List TypeEnv} {m : Merged.MTypedExpr} {env : TypeEnv}
    {req : Request} {es : Entities} (hm : mergedIn p envs = .ok m) (hmem : env ∈ envs)
    (henv : InstanceOfWellFormedEnvironment req es env) :
    Valid req es p.toExpr m ∧
    (∀ v, evaluate p.toExpr req es = .ok v → ∃ b, v = .prim (.bool b)) ∧
    (∀ e, evaluate p.toExpr req es = .error e → e ≠ .typeError) := by
  have hmerge := mergedIn_inv hm
  subst hmerge
  obtain ⟨tx, htc⟩ := Merged.mergedIn_typechecks hm env hmem
  obtain ⟨c', hty⟩ := typeOf_of_typecheckPolicy htc
  have hk : ∃ k : Nat, (envs.map fun env => Merged.atype env p.toExpr ∅)[k]? =
      some (Merged.atype env p.toExpr ∅) := by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hmem
    exact ⟨k, by simp [hk]⟩
  obtain ⟨k, hk⟩ := hk
  obtain ⟨b, hb⟩ := typecheck_policy_is_sound henv htc
  unfold EvaluatesTo at hb
  refine ⟨valid_of_typing hk ⟨tx, htc⟩ henv, fun v hv => ?_, fun e he => ?_⟩
  · rcases hb with h | h | h | h <;> rw [h] at hv
    · cases hv
    · cases hv
    · cases hv
    · cases hv; exact ⟨b, rfl⟩
  · rcases hb with h | h | h | h <;> rw [h] at he <;> cases he <;> simp

/-- The facts the codes need, for every policy of a compiled set. -/
theorem items_ok {ps : Policies} {schema : Schema} {ms : List Merged.MTypedExpr} {env : TypeEnv}
    {E : Env} (hF : List.Forall₂ (fun p m => mergedIn p schema.environments = .ok m) ps ms)
    (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment E.req E.es env) (hin : InputsCanonical E.req E.es) :
    ∀ it ∈ index 0 (ps.zip ms), Valid E.req E.es it.2.1.toExpr it.2.2 ∧ ItemOK E.req E.es it ∧
      ∀ us, E.req.action ∈ us →
        Valid E.req E.es it.2.1.toExpr (classTyping schema.environments us it.2.2) := by
  intro it hit
  obtain ⟨i, hi, -⟩ := mem_index.1 hit
  have hm := mem_zip_forall₂ hF (List.mem_of_getElem? hi)
  obtain ⟨h1, h2, h3⟩ := mergedFacts hm hmem henv
  exact ⟨h1, ⟨h2, h3⟩, fun us hu =>
    classValid (mergedIn_inv hm) (Merged.mergedIn_typechecks hm) hmem henv hu⟩

/-- The items of a compiled set are safe where their typing is (`ItemSafe`). -/
theorem items_safe {ps : Policies} {schema : Schema} {ms : List Merged.MTypedExpr} {env : TypeEnv}
    {req : Request} {es : Entities}
    (hF : List.Forall₂ (fun p m => mergedIn p schema.environments = .ok m) ps ms)
    (hmem : env ∈ schema.environments) (henv : InstanceOfWellFormedEnvironment req es env) :
    ∀ it ∈ index 0 (ps.zip ms), ItemSafe schema.environments req es it := by
  intro it hit
  obtain ⟨i, hi, -⟩ := mem_index.1 hit
  have hm := mem_zip_forall₂ hF (List.mem_of_getElem? hi)
  exact itemSafe_of_merged (mergedIn_inv hm) (Merged.mergedIn_typechecks hm) hmem henv

/-- A policy of a compiled set that the full code drops (`falseEverywhere`: typed `false`
    by a safe typing in every environment) has status `0` on a request of an environment
    of the schema: it evaluates to `false` (`DecisionPath.bool_value`). -/
theorem items_false {ps : Policies} {schema : Schema} {ms : List Merged.MTypedExpr} {env : TypeEnv}
    {req : Request} {es : Entities}
    (hF : List.Forall₂ (fun p m => mergedIn p schema.environments = .ok m) ps ms)
    (hmem : env ∈ schema.environments) (henv : InstanceOfWellFormedEnvironment req es env) :
    ∀ it ∈ index 0 (ps.zip ms), FullPath.falseEverywhere it = true → stat it.2.1.toExpr req es = 0 := by
  intro it hit hf
  obtain ⟨i, hi, -⟩ := mem_index.1 hit
  have hm := mem_zip_forall₂ hF (List.mem_of_getElem? hi)
  have hmerge := mergedIn_inv hm
  obtain ⟨tx, htc⟩ := Merged.mergedIn_typechecks hm env hmem
  obtain ⟨c', hty⟩ := typeOf_of_typecheckPolicy htc
  have hann : Merged.slimAnn (some (Except.ok (tx, c'))) ∈ it.2.2.anns := by
    rw [hmerge]
    exact Merged.sann_mem_merge (List.mem_map.2 ⟨env, hmem, rfl⟩)
      (by rw [Merged.atype_ann]; exact congrArg some hty)
  have h := List.all_eq_true.1 hf _ hann
  rw [Merged.annIs_slimAnn] at h
  simp only [Merged.annIsR, Bool.and_eq_true] at h
  have htype : tx.typeOf = .bool (if false then .tt else .ff) := by
    have h2 := h.2
    split at h2 <;> simp_all
  have hx := DecisionPath.bool_value henv (empty_capabilities_invariant req es) hty htype h.1
  simp [stat, hx]

/-- The related environments of the program machine and the VM, from typing. -/
theorem envRel_prog_corr {cp : CompiledProg} {req : Request} {es : Entities} {store : Store}
    {env : TypeEnv} (henv : InstanceOfWellFormedEnvironment req es env)
    (hin : InputsCanonical req es) (hsc : StoreCorr store es) :
    EnvRel (ProgSem.Env.ofProg cp req es) (envPP cp req store) := by
  obtain ⟨h1, h2, h3, h4⟩ := envRel_of_corr (c := ⟨#[], #[]⟩) henv hin hsc
  exact ⟨h1, h2, h3, h4⟩

/-- `envRel_prog_corr` on the store `Store.ofEntities` builds. -/
theorem envRel_prog {cp : CompiledProg} {req : Request} {es : Entities} {store : Store} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    EnvRel (ProgSem.Env.ofProg cp req es) (envPP cp req store) := by
  obtain ⟨h1, h2, h3, h4⟩ := envRel_of_instance (c := ⟨#[], #[]⟩) henv hin hs
  exact ⟨h1, h2, h3, h4⟩

/-- `resolveHint` changes only the hint of a `getAttr`, which `pstepI` does not read. -/
theorem pstepI_resolveHint (ets : EntitySchema) (env : Cedarx.InstrSem.Env) (s : ProgSem.PState) (i : Instr) :
    ProgSem.pstepI env s (resolveHint ets i) = ProgSem.pstepI env s i := by
  unfold resolveHint; split <;> rfl

/-- A program and its resolved hints run the same. -/
theorem pexec_resolveHints (ets : EntitySchema) (cp : CompiledProg) (req : Request) (es : Entities) :
    ∀ (n : Nat) (s : ProgSem.PState),
      ProgSem.pexec n (ProgSem.Env.ofProg (resolveHints ets cp) req es) s =
      ProgSem.pexec n (ProgSem.Env.ofProg cp req es) s
  | 0, _ => rfl
  | n + 1, s => by
    have hstep : ProgSem.pstep (ProgSem.Env.ofProg (resolveHints ets cp) req es) s =
        ProgSem.pstep (ProgSem.Env.ofProg cp req es) s := by
      simp only [ProgSem.pstep, ProgSem.Env.ofProg, resolveHints, Array.getElem?_map]
      cases cp.instrs[s.pc]? with
      | none => rfl
      | some i => simp only [Option.map_some]; rw [pstepI_resolveHint]; rfl
    simp only [ProgSem.pexec, hstep]
    split <;> [exact pexec_resolveHints ets cp req es n _; rfl]

theorem prun_resolveHints (ets : EntitySchema) (cp : CompiledProg) (n : Nat) (req : Request)
    (es : Entities) : ProgSem.prun n (resolveHints ets cp) req es = ProgSem.prun n cp req es :=
  pexec_resolveHints ets cp req es n _

/-- A code that halts with `r`, compiled by `compileProg`, makes `runProg`
    return `r` or run out of memory.
    The store is any packed store that holds `es` (`StoreCorr`). -/
theorem runProg_of_code_corr {c : Code} {nres : Nat} {p : PProg} {req : Request} {es : Entities}
    {store : Store} {env : TypeEnv} {ets : EntitySchema} (hc : compileProg ets nres c = .ok p)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hsc : StoreCorr store es)
    (hl : ∀ cp : CompiledProg, LeavesOK (ProgSem.Env.ofProg cp req es) c) {r : Array UInt8}
    (hr : c.exec req es false (Frame.init nres) = .error (.halt r)) :
    runProg p req store = .ok r ∨ runProg p req store = .error .outOfMemory := by
  obtain ⟨cp, hasm, hnres, rfl⟩ := compileProg_inv hc
  have hrun := OptPasses.assembleProg_correct hasm req es hl hr
  rw [← prun_resolveHints ets,
    show cp.instrs.size = (resolveHints ets cp).instrs.size by simp [resolveHints]] at hrun
  have hsim := prog_sim (resolveHints ets cp) req es store (envRel_prog_corr henv hin hsc) _ hrun
    (by simp)
  rw [show (resolveHints ets cp).nres = nres from hnres] at hsim
  unfold runProg
  simp only
  revert hsim
  cases (runProgFull (toPackedProg (resolveHints ets cp)).1 nres req store
    (toPackedProg (resolveHints ets cp)).2).1 <;>
    simp [POutRel]

/-- A code that halts with `r`, compiled by `compileProg`, makes `runProg`
    return `r` or run out of memory. -/
theorem runProg_of_code {c : Code} {nres : Nat} {p : PProg} {req : Request} {es : Entities}
    {store : Store} {env : TypeEnv} {ets : EntitySchema} (hc : compileProg ets nres c = .ok p)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store)
    (hl : ∀ cp : CompiledProg, LeavesOK (ProgSem.Env.ofProg cp req es) c) {r : Array UInt8}
    (hr : c.exec req es false (Frame.init nres) = .error (.halt r)) :
    runProg p req store = .ok r ∨ runProg p req store = .error .outOfMemory :=
  runProg_of_code_corr hc henv hin (storeCorr_of_instance henv hin hs) hl hr

theorem leaves_handledRes {E : Env} (k : Nat) {m : Merged.MTypedExpr} (h : LeafOK E m.untyped m) :
    LeavesOK E (handledRes k m) := by
  unfold handledRes
  exact ⟨⟨h, trivial⟩, trivial⟩

theorem leaves_block {E : Env} {decided : Bool} {it : Item} {m : Merged.MTypedExpr}
    (hin : InputsCanonical E.req E.es) (h : Valid E.req E.es it.2.1.toExpr m) :
    LeavesOK E (block decided it m) := by
  unfold block; split
  · exact peel_leaves hin (tail := handledRes it.1) (fun x m hv => leaves_handledRes _ (hv.leafOK hin)) _ _ h
  · exact ⟨h.leafOK hin, trivial⟩

theorem leaves_fullBlock {E : Env} {it : Item} (hin : InputsCanonical E.req E.es)
    (h : Valid E.req E.es it.2.1.toExpr it.2.2) : LeavesOK E (fullBlock it) := leaves_block hin h

theorem leaves_classBlock {E : Env} {envs : List TypeEnv} {us : List EntityUID}
    {it : Item} (hin : InputsCanonical E.req E.es) (h₁ : Valid E.req E.es it.2.1.toExpr it.2.2)
    (h₂ : Valid E.req E.es it.2.1.toExpr (classTyping envs us it.2.2)) :
    LeavesOK E (classBlock envs us it) := by
  unfold classBlock
  split
  · exact leaves_block hin h₂
  · exact leaves_fullBlock hin h₁

/-- The VM's authorization on a compiled policy set returns Cedar's response,
    unless the VM runs out of memory.
    The store is any packed store that holds `es` (`StoreCorr`). -/
theorem isAuthorizedP_correct_corr {ps : Policies} {schema : Schema} {mode : Mode}
    {cps : PCompiledPolicySet} {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (hcps : compilePolicySet ps schema .full mode = .ok cps) (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hsc : StoreCorr store es) :
    isAuthorizedP cps req store = .ok (isAuthorized req es ps) ∨
    isAuthorizedP cps req store = .error .outOfMemory := by
  obtain ⟨hkind, hpol, qs, ms, hN, hF, hfull⟩ := compilePolicySet_full_inv hcps
  -- the policies compiled are those the fixed sequence of steps returns, which authorize as `ps` does
  have hlen : qs.length = ms.length := forall₂_length hF
  have hok := fun (cp : CompiledProg) =>
    items_ok (E := ProgSem.Env.ofProg cp req es) hF hmem henv hin
  have hact : req.action ∈ envActions schema.environments := by
    simp only [envActions, List.mem_eraseDups, List.mem_map]
    exact ⟨env, hmem, henv.2.1.2.1.symm⟩
  have hexec := codeOf_exec mode (ps := qs.zip ms) hmem henv
    (fun it h => (hok default it h).2.1) (items_safe hF hmem henv) (items_false hF hmem henv)
  rw [List.length_zip, ← hlen, Nat.min_self] at hexec
  have hrun := runProg_of_code_corr hfull henv hin hsc (fun cp =>
    ⟨leaves_arrange _ mode _ _ _ hmem henv hact
      (fun it h => leaves_fullBlock hin (hok cp it (List.mem_filter.1 h).1).1)
      (fun us hu it h => leaves_classBlock hin (hok cp it (List.mem_filter.1 h).1).1
        ((hok cp it (List.mem_filter.1 h).1).2.2 us hu)),
      trivial⟩) hexec
  rw [isAuthorizedP_noTemplates (compilePolicySet_templates hcps), hkind]
  rcases hrun with h | h
  · left
    rw [h, hpol]
    simp only [Except.map]
    congr 1
    have : (qs.zip ms).map (fun pm => stat pm.1.toExpr req es) =
        qs.map fun p => stat p.toExpr req es := by
      rw [show (fun pm : Policy × Merged.MTypedExpr => stat pm.1.toExpr req es) =
        (fun p => stat p.toExpr req es) ∘ Prod.fst from rfl, ← List.map_map,
        List.map_fst_zip (by omega)]
    rw [this, ← policies_sim hN, responseOf_stat req es qs]
    exact isAuthorized_sim hN henv hmem
  · right; rw [h]; rfl

/-- The VM's authorization on a compiled policy set returns Cedar's response,
    unless the VM runs out of memory. -/
theorem isAuthorizedP_correct {ps : Policies} {schema : Schema} {mode : Mode}
    {cps : PCompiledPolicySet} {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (hcps : compilePolicySet ps schema .full mode = .ok cps) (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    isAuthorizedP cps req store = .ok (isAuthorized req es ps) ∨
    isAuthorizedP cps req store = .error .outOfMemory :=
  isAuthorizedP_correct_corr hcps hmem henv hin (storeCorr_of_instance henv hin hs)

/-- The VM's decision on the decision program is Cedar's, unless the VM runs
    out of memory.
    The store is any packed store that holds `es` (`StoreCorr`). -/
theorem decideProg_correct_corr {ps : Policies} {ms : List Merged.MTypedExpr} {schema : Schema}
    {p : PProg} {env : TypeEnv}
    {req : Request} {es : Entities} {store : Store}
    (hty : typePolicies ps schema = .ok ms) (hp : decisionProg ps ms schema = .ok p)
    (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hsc : StoreCorr store es) :
    decideProg p req store = .ok (isAuthorized req es ps).decision ∨
    decideProg p req store = .error .outOfMemory := by
  have hexec := (OptPasses.decisionCode_ok (typePolicies_inv hty).2.2).1 henv hmem
  have hrun := runProg_of_code_corr (decisionProg_det hp) henv hin hsc
    (fun cp => (OptPasses.decisionCode_ok (typePolicies_inv hty).2.2).2.1
      (E := ProgSem.Env.ofProg cp req es) henv hin hmem) hexec
  unfold decideProg
  rcases hrun with h | h
  · left
    rw [h]
    simp only [Except.map]
    congr 1
    cases hd : (isAuthorized req es ps).decision <;> simp
  · right; rw [h]; rfl

/-- The VM's decision on the decision program is Cedar's, unless the VM runs
    out of memory. -/
theorem decideProg_correct {ps : Policies} {ms : List Merged.MTypedExpr} {schema : Schema}
    {p : PProg} {env : TypeEnv}
    {req : Request} {es : Entities} {store : Store}
    (hty : typePolicies ps schema = .ok ms) (hp : decisionProg ps ms schema = .ok p)
    (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    decideProg p req store = .ok (isAuthorized req es ps).decision ∨
    decideProg p req store = .error .outOfMemory :=
  decideProg_correct_corr hty hp hmem henv hin (storeCorr_of_instance henv hin hs)

/-- The VM's decision on the program `compileDecision` returns is Cedar's, unless the VM runs
    out of memory. -/
theorem compileDecision_correct {ps : Policies} {schema : Schema} {p : PProg} {env : TypeEnv}
    {req : Request} {es : Entities} {store : Store}
    (hp : compileDecision ps schema = .ok p) (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    decideProg p req store = .ok (isAuthorized req es ps).decision ∨
    decideProg p req store = .error .outOfMemory := by
  obtain ⟨ms, hty, hdec⟩ := compileDecision_inv hp
  exact decideProg_correct hty hdec hmem henv hin hs

/-- The VM's decision on a compiled policy set is Cedar's, unless the VM runs
    out of memory.
    The store is any packed store that holds `es` (`StoreCorr`). -/
theorem decideP_correct_corr {ps : Policies} {schema : Schema} {mode : Mode}
    {cps : PCompiledPolicySet} {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (hcps : compilePolicySet ps schema .decision mode = .ok cps) (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hsc : StoreCorr store es) :
    decideP cps req store = .ok (isAuthorized req es ps).decision ∨
    decideP cps req store = .error .outOfMemory := by
  obtain ⟨hkind, -, ms, hty, hdec⟩ := compilePolicySet_decision_inv hcps
  rw [decideP_noTemplates (compilePolicySet_templates hcps), hkind]
  exact decideProg_correct_corr hty hdec hmem henv hin hsc

/-- The VM's decision on a compiled policy set is Cedar's, unless the VM runs
    out of memory. -/
theorem decideP_correct {ps : Policies} {schema : Schema} {mode : Mode}
    {cps : PCompiledPolicySet} {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (hcps : compilePolicySet ps schema .decision mode = .ok cps) (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    decideP cps req store = .ok (isAuthorized req es ps).decision ∨
    decideP cps req store = .error .outOfMemory :=
  decideP_correct_corr hcps hmem henv hin (storeCorr_of_instance henv hin hs)

end Cedarc.Proof