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
  CedarcSpec.Thm.Authorization.TemplateCorrect — a policy set with templates,
  compiled by `compileSetT` and run by the VM, computes Cedar's response and
  decision on the static policies followed by the linked policies.

  The main program is that of `compilePolicySet` on the static policies
  (`compileSetT_inv`), so `Thm/Authorization/PolicyCorrect.lean` gives its
  statuses. A template's block is the full code (or the decision code) of the
  trueified template over `envsLive`; it is run only when a link of the
  template holds, and then the request's environment is in `envsLive`
  (`mem_envsLive`), so the theorems of the paths give its status
  (`templateBlock_run`, `templateDecisionBlock_run`). A link's status is its
  template's status if its slot tests hold and `0` otherwise, which is the
  status of the linked policy (`link_stat`).

  Not a `module`: Cedar's typing theorems are in non-module files.
-/
import CedarcSpec.Thm.Authorization.PolicyCorrect
import CedarcSpec.Thm.Template.Compile
import Cedar.Thm.Authorization

open Cedarx

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation Cedar.Thm Cedar.Data
open Cedarx.Packed Cedarx.InstrSem Cedarc.Compiler Cedarx.Simulate
open Cedarc.IR Cedarc.Pass Cedarc.FullPath Cedarx.ProgSem

/-! ### The blocks of the templates -/

/-- Some policy of `ps` with effect `eff` is satisfied. -/
def hasSat (eff : Effect) (ps : Policies) (req : Request) (es : Entities) : Bool :=
  ps.any fun p => p.effect == eff && satisfied p req es

theorem hasSat_iff {eff : Effect} {ps : Policies} {req : Request} {es : Entities} :
    hasSat eff ps req es = true ↔ HasSatisfiedEffect eff req es ps := by
  simp [hasSat, HasSatisfiedEffect]

/-- `items_false` for one policy typed over a list of environments (`mergedIn`). -/
theorem items_false_in {p : Policy} {envs : List TypeEnv} {m : Merged.MTypedExpr} {env : TypeEnv}
    {req : Request} {es : Entities} (hm : mergedIn p envs = .ok m) (hmem : env ∈ envs)
    (henv : InstanceOfWellFormedEnvironment req es env) :
    ∀ it ∈ index 0 [(p, m)], FullPath.falseEverywhere it = true → stat it.2.1.toExpr req es = 0 := by
  intro it hit hf
  simp only [index, List.mem_cons, List.not_mem_nil, or_false] at hit
  subst hit
  have hmerge := mergedIn_inv hm
  obtain ⟨tx, htc⟩ := Merged.mergedIn_typechecks hm env hmem
  obtain ⟨c', hty⟩ := typeOf_of_typecheckPolicy htc
  have hann : Merged.slimAnn (some (Except.ok (tx, c'))) ∈ m.anns := by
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

/-- The block of a template in a full set returns the status of the trueified
    template on a request of a live environment, or runs out of memory. -/
theorem templateBlock_run {id : String} {t : Template} {schema : Schema} {mode : Mode}
    {prog : PProg} {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (hb : templateBlock id t schema mode = .ok prog) (hlive : env ∈ envsLive t schema)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    runProg prog req store = .ok #[stat (trueified id t).toExpr req es] ∨
    runProg prog req store = .error .outOfMemory := by
  unfold templateBlock at hb
  simp only [bind, Except.bind] at hb
  cases hm₀ : mergedIn (trueified id t) (envsLive t schema) with
  | error e => rw [hm₀] at hb; cases hb
  | ok m₀ =>
    rw [hm₀] at hb
    dsimp only at hb
    -- The block compiles the normalized template (`normMerged`): a `Normed` policy `q` with its
    -- merged typing `m`, which evaluates as the trueified template.
    obtain ⟨hN, hm⟩ := normMerged_inv hm₀
    generalize Normalize.normMerged (trueified id t) m₀ = qm at hb hN hm
    obtain ⟨q, m⟩ := qm
    dsimp only at hN hm
    have hok := mergedFacts hm hlive henv
    have hcls : ∀ (us : List EntityUID), req.action ∈ us →
        Valid req es q.toExpr (classTyping (envsLive t schema) us m) :=
      fun us hu => classValid (mergedIn_inv hm)
        (Merged.mergedIn_typechecks hm) hlive henv hu
    have hact : req.action ∈ envActions (envsLive t schema) := by
      simp only [envActions, List.mem_eraseDups, List.mem_map]
      exact ⟨env, hlive, henv.2.1.2.1.symm⟩
    have hitem : ∀ it ∈ index 0 [(q, m)], it = (0, q, m) := by
      intro it hit
      simpa [index] using hit
    have hexec := codeOf_exec mode (ps := [(q, m)]) hlive henv
      (fun it h => by rw [hitem it h]; exact ⟨hok.2.1, hok.2.2⟩)
      (fun it h => by
        rw [hitem it h]
        exact itemSafe_of_merged (mergedIn_inv hm) (Merged.mergedIn_typechecks hm) hlive henv)
      (items_false_in hm hlive henv)
    have hrun := runProg_of_code hb henv hin hs (fun cp =>
      ⟨leaves_arrange _ mode _ _ _ hlive henv hact
        (fun it h => leaves_fullBlock hin (by rw [hitem it (List.mem_filter.1 h).1]; exact hok.1))
        (fun us hu it h => leaves_classBlock hin (by rw [hitem it (List.mem_filter.1 h).1]; exact hok.1)
          (by rw [hitem it (List.mem_filter.1 h).1]; exact hcls us hu)),
        trivial⟩) hexec
    have hstat : stat q.toExpr req es = stat (trueified id t).toExpr req es := by
      simp only [stat, hN.eval]
    rw [← hstat]
    simpa using hrun

/-- A decision code, compiled, returns the decision of its policies on a request
    of one of its environments, or runs out of memory. -/
theorem decisionCode_run {envs : List TypeEnv} {ps : Policies} {ms : List Merged.MTypedExpr}
    {ets : EntitySchema} {prog : PProg} {env : TypeEnv} {req : Request} {es : Entities}
    {store : Store}
    (hF : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms)
    (hp : compileProg ets 1 (DecisionPath.codeOf envs (ps.zip ms)) = .ok prog) (hmem : env ∈ envs)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    runProg prog req store = .ok #[if (isAuthorized req es ps).decision = .allow then 1 else 0] ∨
    runProg prog req store = .error .outOfMemory :=
  runProg_of_code hp henv hin hs
    (fun cp => DecisionPath.codeOf_leaves hF (E := ProgSem.Env.ofProg cp req es) henv hin hmem)
    (DecisionPath.codeOf_exec hF henv hmem)

/-- The decision of one permit: allow iff it is satisfied. -/
theorem decision_permit (req : Request) (es : Entities) (p : Policy) (hp : p.effect = .permit) :
    (isAuthorized req es [p]).decision = .allow ↔ satisfied p req es = true := by
  rw [← allowed_iff_explicitly_permitted_and_not_denied]
  simp only [IsExplicitlyPermitted, IsExplicitlyForbidden, HasSatisfiedEffect, List.mem_singleton]
  constructor
  · rintro ⟨⟨q, rfl, -, hq⟩, -⟩; exact hq
  · intro h
    refine ⟨⟨p, rfl, hp, h⟩, ?_⟩
    rintro ⟨q, rfl, hf, -⟩
    rw [hp] at hf; cases hf

/-- The block of a template in a decision set returns `1` iff the trueified
    template is satisfied, on a request of a live environment, or runs out of
    memory. -/
theorem templateDecisionBlock_run {id : String} {t : Template} {schema : Schema}
    {prog : PProg} {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (hb : templateDecisionBlock id t schema = .ok prog) (hlive : env ∈ envsLive t schema)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    runProg prog req store = .ok #[if satisfied (trueified id t) req es then 1 else 0] ∨
    runProg prog req store = .error .outOfMemory := by
  unfold templateDecisionBlock at hb
  simp only [bind, Except.bind] at hb
  split at hb
  · cases hb
  · rename_i m₀ hm₀
    -- The block compiles the normalized template (`normMerged`), which has the authorization of
    -- the trueified template with effect `permit`.
    obtain ⟨hN, hm⟩ := normMerged_inv hm₀
    generalize Normalize.normMerged { trueified id t with effect := .permit } m₀ = qm at hb hN hm
    obtain ⟨q, m⟩ := qm
    dsimp only at hN hm
    have h := decisionCode_run (ps := [q]) (ms := [m]) (.cons hm .nil) hb hlive henv hin hs
    rw [isAuthorized_normed (.cons hN .nil)] at h
    have hd := decision_permit req es { trueified id t with effect := .permit } rfl
    have hsat : satisfied { trueified id t with effect := .permit } req es =
        satisfied (trueified id t) req es := rfl
    rw [hsat] at hd
    by_cases hx : satisfied (trueified id t) req es = true
    · simp only [hd.2 hx, ite_true, hx] at h ⊢; exact h
    · have hn : ¬ (isAuthorized req es [{ trueified id t with effect := .permit }]).decision = .allow :=
        fun h' => hx (hd.1 h')
      simp only [hn, ite_false, hx] at h ⊢; exact h

/-- The forbids program returns `1` iff a static forbid is satisfied, or runs
    out of memory. -/
theorem forbidsProg_run {ps : Policies} {ms : List Merged.MTypedExpr} {schema : Schema} {prog : PProg}
    {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (hty : typePolicies ps schema = .ok ms) (hb : forbidsProg ps ms schema = .ok prog)
    (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    runProg prog req store =
      .ok #[if hasSat .forbid ps req es then 1 else 0] ∨
    runProg prog req store = .error .outOfMemory := by
  obtain ⟨ms', hF, hz⟩ := forbids_typed (typePolicies_inv hty).2.2
  unfold forbidsProg at hb
  rw [hz] at hb
  have h := decisionCode_run hF hb hmem henv hin hs
  have hd : (isAuthorized req es ((ps.filter (·.effect == .forbid)).map fun p =>
      { p with effect := .permit })).decision = .allow ↔ hasSat .forbid ps req es = true := by
    rw [hasSat_iff, ← allowed_iff_explicitly_permitted_and_not_denied]
    simp only [IsExplicitlyPermitted, IsExplicitlyForbidden, HasSatisfiedEffect, List.mem_map,
      List.mem_filter]
    constructor
    · rintro ⟨⟨q, ⟨f, ⟨hf, hfe⟩, rfl⟩, -, hq⟩, -⟩
      exact ⟨f, hf, by simpa using hfe, hq⟩
    · rintro ⟨f, hf, hfe, hq⟩
      refine ⟨⟨{ f with effect := .permit }, ⟨f, ⟨hf, by simp [hfe]⟩, rfl⟩, rfl, hq⟩, ?_⟩
      rintro ⟨q, ⟨g, -, rfl⟩, hge, -⟩
      cases hge
  by_cases hx : hasSat .forbid ps req es = true
  · simp only [hd.2 hx, ite_true, hx] at h ⊢; exact h
  · have hn : ¬ (isAuthorized req es ((ps.filter (·.effect == .forbid)).map fun p =>
        { p with effect := .permit })).decision = .allow := fun h' => hx (hd.1 h')
    simp only [hn, ↓reduceIte] at h
    simp only [Bool.not_eq_true] at hx
    simp only [hx]; exact h

/-! ### The main program -/

/-- The full program of a compiled set returns the statuses of its policies, or
    runs out of memory (the first half of `isAuthorizedP_correct`). -/
theorem fullSet_run {ps : Policies} {schema : Schema} {mode : Mode}
    {cps : PCompiledPolicySet} {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (hcps : compilePolicySet ps schema .full mode = .ok cps) (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    runProg cps.prog req store = .ok (ps.map fun p => stat p.toExpr req es).toArray ∨
    runProg cps.prog req store = .error .outOfMemory := by
  obtain ⟨-, -, qs, ms, hN, hF, hfull⟩ := compilePolicySet_full_inv hcps
  have hlen : qs.length = ms.length := forall₂_length hF
  have hok := fun (cp : CompiledProg) =>
    items_ok (E := ProgSem.Env.ofProg cp req es) hF hmem henv hin
  have hact : req.action ∈ envActions schema.environments := by
    simp only [envActions, List.mem_eraseDups, List.mem_map]
    exact ⟨env, hmem, henv.2.1.2.1.symm⟩
  have hexec := codeOf_exec mode (ps := qs.zip ms) hmem henv
    (fun it h => (hok default it h).2.1) (items_safe hF hmem henv) (items_false hF hmem henv)
  rw [List.length_zip, ← hlen, Nat.min_self] at hexec
  have hrun := runProg_of_code hfull henv hin hs (fun cp =>
    ⟨leaves_arrange _ mode _ _ _ hmem henv hact
      (fun it h => leaves_fullBlock hin (hok cp it (List.mem_filter.1 h).1).1)
      (fun us hu it h => leaves_classBlock hin (hok cp it (List.mem_filter.1 h).1).1
        ((hok cp it (List.mem_filter.1 h).1).2.2 us hu)),
      trivial⟩) hexec
  have : (qs.zip ms).map (fun pm => stat pm.1.toExpr req es) =
      qs.map fun p => stat p.toExpr req es := by
    rw [show (fun pm : Policy × Merged.MTypedExpr => stat pm.1.toExpr req es) =
      (fun p => stat p.toExpr req es) ∘ Prod.fst from rfl, ← List.map_map,
      List.map_fst_zip (by omega)]
  rw [this, stats_sim hN henv hmem] at hrun
  exact hrun

/-! ### Lists -/

theorem mapM_ok_or {α β ε : Type} {f : α → Except ε β} {g : α → β} {e : ε} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = .ok (g x) ∨ f x = .error e) →
      xs.mapM f = .ok (xs.map g) ∨ xs.mapM f = .error e
  | [], _ => .inl rfl
  | x :: xs, h => by
    rw [List.mapM_cons]
    rcases h x (by simp) with hx | hx
    · rcases mapM_ok_or (xs := xs) (fun y hy => h y (List.mem_cons_of_mem _ hy)) with hr | hr
      · left; simp [hx, hr, bind, Except.bind, pure, Except.pure]
      · right; simp [hx, hr, bind, Except.bind]
    · right; simp [hx, bind, Except.bind]

theorem getD_zipIdx_map {α β : Type} (xs : List α) (g : α × Nat → β) (j : Nat) (d : β) (a : α)
    (h : xs[j]? = some a) : ((xs.zipIdx.map g).getD j d) = g (a, j) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipIdx, h]

/-! ### Templates and rows -/

/-- What a row says about its link: its template, the compiled template, the
    link's validity, and the runtime test. -/
theorem row_facts {inp : TInput} {schema : Schema} {kind : Kind} {mode : Mode}
    {tps : List PTemplate}
    (hF1 : List.Forall₂ (fun x ct => compileTemplate x.1 x.2 schema kind mode = .ok ct)
      inp.templates tps)
    (hlv : ∀ l ∈ inp.links, ∃ x, inp.templates.find? (·.1 == l.templateId) = some x ∧
      linkValid x.2 l.slotEnv schema = true)
    {l : TemplateLinkedPolicy} {row : PLink} (hl : l ∈ inp.links)
    (hrow : linkRow inp.templates l = .ok row) :
    ∃ x ct, inp.templates.find? (·.1 == l.templateId) = some x ∧
      inp.templates[row.tpl]? = some x ∧ tps[row.tpl]? = some ct ∧
      compileTemplate x.1 x.2 schema kind mode = .ok ct ∧ linkValid x.2 l.slotEnv schema = true ∧
      ∀ (store : Store) (es : Entities) (req : Request), StoreCorr store es →
        linkHolds store req ct row = linkTests x.2 l.slotEnv req es := by
  obtain ⟨-, x, hx, hxi, ps, rs, htp, htr, huids, hbp, hbr⟩ := linkRow_inv hrow
  obtain ⟨x', hx', hvalid⟩ := hlv l hl
  rw [hx] at hx'
  cases hx'
  obtain ⟨ct, hct, hcomp⟩ := forall₂_getElem? hF1 hxi
  obtain ⟨-, ps', rs', htp', htr', hpt, hrt, -⟩ := compileTemplate_inv hcomp
  rw [htp] at htp'
  rw [htr] at htr'
  cases htp'
  cases htr'
  exact ⟨x, ct, hx, hxi, hct, hcomp, hvalid, fun store es req hsc =>
    linkHolds_iff hsc req htp htr hpt hrt huids hbp hbr⟩

/-! ### The statuses of the templates and links -/

/-- The block of a template some link of which holds returns the value `V x` of
    the template `x` (`hblock`: its block returns `V x` on a request of a live
    environment), or runs out of memory. -/
theorem block_of_holds {inp : TInput} {schema : Schema} {kind : Kind} {mode : Mode}
    {tps : List PTemplate} {rows : List PLink}
    {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (V : TemplateID × Template → UInt8)
    (hF1 : List.Forall₂ (fun x ct => compileTemplate x.1 x.2 schema kind mode = .ok ct)
      inp.templates tps)
    (hF2 : List.Forall₂ (fun l row => linkRow inp.templates l = .ok row) inp.links rows)
    (hlv : ∀ l ∈ inp.links, ∃ x, inp.templates.find? (·.1 == l.templateId) = some x ∧
      linkValid x.2 l.slotEnv schema = true)
    (hmem : env ∈ schema.environments) (henv : InstanceOfWellFormedEnvironment req es env)
    (hin : InputsCanonical req es) (hs : Store.ofEntities es = some store)
    (hblock : ∀ x ct, compileTemplate x.1 x.2 schema kind mode = .ok ct →
      env ∈ envsLive x.2 schema →
      runProg ct.prog req store = .ok #[V x] ∨ runProg ct.prog req store = .error .outOfMemory) :
    ∀ ci ∈ tps.zipIdx, rows.any (fun l => l.tpl == ci.2 && linkHolds store req ci.1 l) = true →
      runProg ci.1.prog req store = .ok #[(inp.templates[ci.2]?.map V).getD 0] ∨
      runProg ci.1.prog req store = .error .outOfMemory := by
  have hsc : StoreCorr store es := (envRel_of_instance (c := ⟨#[], #[]⟩) henv hin hs).store
  intro ci hci hany
  obtain ⟨ct, i⟩ := ci
  obtain ⟨-, hi, hct⟩ := List.mem_zipIdx hci
  simp only [Nat.sub_zero, Nat.zero_add] at hi hct
  simp only at hany ⊢
  obtain ⟨row, hrow, hr⟩ := List.any_eq_true.1 hany
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨hri, hholds⟩ := hr
  obtain ⟨l, hl, hlrow⟩ := forall₂_mem_right hF2 hrow
  obtain ⟨x, ct', -, hxi, hct', hcomp, hvalid, hlh⟩ := row_facts hF1 hlv hl hlrow
  rw [hri] at hxi hct'
  rw [List.getElem?_eq_getElem hi, ← hct] at hct'
  cases hct'
  rw [hlh store es req hsc] at hholds
  have hlive := mem_envsLive hvalid hmem henv hholds
  rw [hxi]
  simp only [Option.map_some, Option.getD_some]
  exact hblock x ct hcomp hlive

/-- The statuses of the blocks of the templates: the value `V x` of the
    template `x` if a link of it holds (`hblock`: its block returns `V x` on a
    request of a live environment), `0` otherwise. -/
theorem templateStatuses_eq {inp : TInput} {schema : Schema} {kind : Kind} {mode : Mode}
    {cps : PCompiledPolicySet} {tps : List PTemplate} {rows : List PLink}
    {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (V : TemplateID × Template → UInt8)
    (hF1 : List.Forall₂ (fun x ct => compileTemplate x.1 x.2 schema kind mode = .ok ct)
      inp.templates tps)
    (hF2 : List.Forall₂ (fun l row => linkRow inp.templates l = .ok row) inp.links rows)
    (hlv : ∀ l ∈ inp.links, ∃ x, inp.templates.find? (·.1 == l.templateId) = some x ∧
      linkValid x.2 l.slotEnv schema = true)
    (htps : cps.templates = tps) (hrows : cps.links = rows)
    (hmem : env ∈ schema.environments) (henv : InstanceOfWellFormedEnvironment req es env)
    (hin : InputsCanonical req es) (hs : Store.ofEntities es = some store)
    (hblock : ∀ x ct, compileTemplate x.1 x.2 schema kind mode = .ok ct →
      env ∈ envsLive x.2 schema →
      runProg ct.prog req store = .ok #[V x] ∨ runProg ct.prog req store = .error .outOfMemory) :
    templateStatuses cps req store = .ok (tps.zipIdx.map fun ci =>
      if rows.any (fun l => l.tpl == ci.2 && linkHolds store req ci.1 l) then
        (inp.templates[ci.2]?.map V).getD 0
      else 0) ∨
    templateStatuses cps req store = .error .outOfMemory := by
  unfold templateStatuses
  rw [htps, hrows]
  refine mapM_ok_or fun ci hci => ?_
  obtain ⟨ct, i⟩ := ci
  simp only
  split
  · rename_i hany
    rcases block_of_holds V hF1 hF2 hlv hmem henv hin hs hblock (ct, i) hci hany with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  · left; rfl

/-- The status of each link is `W` of its linked policy, if `W p` is `V` of its
    template when the link's slot tests hold and `0` otherwise (`hW`). -/
theorem linkStatuses_eq {inp : TInput} {schema : Schema} {kind : Kind} {mode : Mode}
    {cps : PCompiledPolicySet} {tps : List PTemplate} {rows : List PLink} {lps : Policies}
    {req : Request} {es : Entities} {store : Store}
    (V : TemplateID × Template → UInt8) (W : Policy → UInt8)
    (hF1 : List.Forall₂ (fun x ct => compileTemplate x.1 x.2 schema kind mode = .ok ct)
      inp.templates tps)
    (hF2 : List.Forall₂ (fun l row => linkRow inp.templates l = .ok row) inp.links rows)
    (hF3 : List.Forall₂ (fun l p => linkWith inp.templates l = .ok p) inp.links lps)
    (hlv : ∀ l ∈ inp.links, ∃ x, inp.templates.find? (·.1 == l.templateId) = some x ∧
      linkValid x.2 l.slotEnv schema = true)
    (htps : cps.templates = tps) (hrows : cps.links = rows) (hsc : StoreCorr store es)
    (hW : ∀ (x : TemplateID × Template) (l : TemplateLinkedPolicy) (p : Policy),
      x.2.link? l.id l.slotEnv = .ok p →
      W p = if linkTests x.2 l.slotEnv req es then V x else 0) :
    linkStatuses cps (tps.zipIdx.map fun ci =>
      if rows.any (fun l => l.tpl == ci.2 && linkHolds store req ci.1 l) then
        (inp.templates[ci.2]?.map V).getD 0
      else 0) req store = lps.map W := by
  unfold linkStatuses
  rw [htps, hrows]
  refine forall₂_map_eq hF2 hF3 fun l row p hl hrow hp => ?_
  obtain ⟨x, ct, hx, hxi, hct, -, -, hlh⟩ := row_facts hF1 hlv hl hrow
  obtain ⟨x', hx', hlink⟩ := linkWith_inv hp
  rw [hx] at hx'
  cases hx'
  rw [hW x l p hlink, hct]
  simp only
  rw [hlh store es req hsc]
  split
  · rename_i hh
    have hrowmem : row ∈ rows := by
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
      obtain ⟨r, hr, hlr⟩ := forall₂_getElem? hF2 hj
      rw [hrow] at hlr
      cases hlr
      exact List.mem_of_getElem? hr
    have hany : rows.any (fun l => l.tpl == row.tpl && linkHolds store req ct l) = true :=
      List.any_eq_true.2 ⟨row, hrowmem, by simp [hlh store es req hsc, hh]⟩
    rw [getD_zipIdx_map tps _ row.tpl 0 ct hct]
    simp only [hany, ↓reduceIte, hxi, Option.map_some, Option.getD_some]
  · rfl

/-- The VM's authorization on a set compiled with templates returns Cedar's
    response on the static policies followed by the linked policies, unless the
    VM runs out of memory. -/
theorem isAuthorizedP_correct_t {inp : TInput} {schema : Schema} {mode : Mode}
    {cps : PCompiledPolicySet} {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (hcps : compileSetT inp schema .full mode = .ok cps) (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    ∃ lps, inp.linked = .ok lps ∧
      (isAuthorizedP cps req store = .ok (isAuthorized req es (inp.statics ++ lps)) ∨
       isAuthorizedP cps req store = .error .outOfMemory) := by
  obtain ⟨c, lps, hc', hlps', hkind, -, hpol⟩ := compileSetT_main hcps
  obtain ⟨c₀, hc, -, ⟨lps₀, hlps⟩, hlv, hcases⟩ := compileSetT_inv hcps
  rw [hc] at hc'; cases hc'
  rw [hlps] at hlps'; cases hlps'
  refine ⟨lps, hlps, ?_⟩
  rcases hcases with ⟨ht, rfl⟩ | ⟨hne, tps, rows, fb, hF1, hF2, -, hcpsEq⟩
  · obtain ⟨-, rfl⟩ := linked_noTemplates ht hlps
    rw [List.append_nil]
    exact isAuthorizedP_correct hc hmem henv hin hs
  · have hF3 := List.mapM_ok_iff_forall₂.1 hlps
    have hsc : StoreCorr store es := (envRel_of_instance (c := ⟨#[], #[]⟩) henv hin hs).store
    obtain ⟨hk, hcpol, -⟩ := compilePolicySet_inv hc
    have hk' : cps.kind = .full := by rw [hcpsEq]; exact hk
    have ht' : cps.templates = tps := by rw [hcpsEq]
    have hl' : cps.links = rows := by rw [hcpsEq]
    have hp' : cps.prog = c.prog := by rw [hcpsEq]
    have hpo' : cps.policies = (inp.statics ++ lps).map fun p => (p.id, p.effect) := by
      rw [hpol, hcpol, List.map_append]
    have htne : cps.templates.isEmpty = false := by
      have hlen := forall₂_length hF1
      rw [ht']
      cases tps with
      | nil => exact absurd (List.eq_nil_of_length_eq_zero (by simpa using hlen)) hne
      | cons => rfl
    unfold isAuthorizedP
    simp only [hk', htne, Bool.false_eq_true, ↓reduceIte, hp']
    have hblock : ∀ (x : TemplateID × Template) ct,
        compileTemplate x.1 x.2 schema .full mode = .ok ct → env ∈ envsLive x.2 schema →
        runProg ct.prog req store = .ok #[stat (trueified x.1 x.2).toExpr req es] ∨
        runProg ct.prog req store = .error .outOfMemory := fun x ct hcomp hlive => by
      obtain ⟨-, -, -, -, -, -, -, hprog⟩ := compileTemplate_inv hcomp
      exact templateBlock_run hprog hlive henv hin hs
    rcases fullSet_run hc hmem henv hin hs with hr | hr
    · rcases templateStatuses_eq _ hF1 hF2 hlv ht' hl' hmem henv hin hs hblock with ht | ht
      · left
        simp only [hr, ht, bind, Except.bind]
        rw [linkStatuses_eq _ (fun p => stat p.toExpr req es) hF1 hF2 hF3 hlv ht' hl' hsc
          (fun x l p hlink => link_stat hlink x.1 req es), hpo']
        simp only [Except.ok.injEq]
        rw [← List.map_append]
        exact responseOf_stat req es (inp.statics ++ lps)
      · right
        simp [hr, ht, bind, Except.bind]
    · right
      simp [hr, bind, Except.bind]

/-! ### The decision kind -/

/-- Cedar's decision: deny if a forbid is satisfied, else allow if a permit is. -/
theorem decision_eq (req : Request) (es : Entities) (ps : Policies) :
    (isAuthorized req es ps).decision =
      if hasSat .forbid ps req es then .deny else if hasSat .permit ps req es then .allow else .deny := by
  have h := allowed_iff_explicitly_permitted_and_not_denied req es ps
  simp only [IsExplicitlyPermitted, IsExplicitlyForbidden, ← hasSat_iff] at h
  cases hd : (isAuthorized req es ps).decision <;>
    cases hf : hasSat .forbid ps req es <;> cases hp : hasSat .permit ps req es <;> simp_all

/-- A link is satisfied iff its slot tests hold and the trueified template is
    satisfied. -/
theorem satisfied_link {t : Template} {id : PolicyID} {σ : SlotEnv} {p : Policy}
    (hp : t.link? id σ = .ok p) (id' : PolicyID) (req : Request) (es : Entities) :
    satisfied p req es = (linkTests t σ req es && satisfied (trueified id' t) req es) := by
  unfold satisfied
  rw [link_evaluate hp id' req es]
  cases linkTests t σ req es <;> simp

theorem zip_map_eq {α β : Type} {R : α → β → Prop} {S : α → Policy → Prop}
    {f : β → Option Effect} {g : Policy → Option Effect} (W : Policy → UInt8) :
    ∀ {xs : List α} {ys : List β} {zs : List Policy}, List.Forall₂ R xs ys → List.Forall₂ S xs zs →
      (∀ x y z, x ∈ xs → R x y → S x z → f y = g z) →
      (ys.zip (zs.map W)).map (fun ls => (f ls.1, ls.2)) = zs.map fun p => (g p, W p)
  | [], [], [], .nil, .nil, _ => rfl
  | x :: xs, y :: ys, z :: zs, .cons hr hrs, .cons hs hss, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq, Prod.mk.injEq]
    exact ⟨⟨h x y z (by simp) hr hs, trivial⟩,
      zip_map_eq W hrs hss (fun x' y' z' hx => h x' y' z' (List.mem_cons_of_mem _ hx))⟩

theorem any_status (eff : Effect) (req : Request) (es : Entities) :
    ∀ ps : Policies, (ps.map fun p => (some p.effect, if satisfied p req es then (1 : UInt8) else 0)).any
      (fun es => es.1 == some eff && es.2 == 1) = hasSat eff ps req es
  | [] => rfl
  | p :: ps => by
    have ih := any_status eff req es ps
    simp only [hasSat, List.map_cons, List.any_cons] at ih ⊢
    rw [ih]
    cases satisfied p req es <;> cases p.effect <;> cases eff <;> rfl

theorem hasSat_append (eff : Effect) (S L : Policies) (req : Request) (es : Entities) :
    hasSat eff (S ++ L) req es = (hasSat eff S req es || hasSat eff L req es) := by
  simp [hasSat, List.any_append]

/-- `combineDecision` gives Cedar's decision on the static policies followed by
    the links, from the decision of the static policies, whether a forbid link
    and a permit link hold, and the forbids program. -/
theorem combineDecision_correct {req : Request} {es : Entities} {S L : Policies}
    {fl pl : Unit → Except VmFailure Bool} {forbids : Unit → Except VmFailure Decision}
    (hfl : fl () = .ok (hasSat .forbid L req es) ∨ fl () = .error .outOfMemory)
    (hpl : pl () = .ok (hasSat .permit L req es) ∨ pl () = .error .outOfMemory)
    (hf : forbids () = .ok (if hasSat .forbid S req es then .allow else .deny) ∨
      forbids () = .error .outOfMemory) :
    combineDecision (isAuthorized req es S).decision fl pl forbids =
        .ok (isAuthorized req es (S ++ L)).decision ∨
    combineDecision (isAuthorized req es S).decision fl pl forbids = .error .outOfMemory := by
  rw [decision_eq, decision_eq, hasSat_append, hasSat_append]
  cases hfs : hasSat .forbid S req es <;> cases hps : hasSat .permit S req es <;>
    cases hfL : hasSat .forbid L req es <;> cases hpL : hasSat .permit L req es <;>
    rcases hfl with hfl | hfl <;> rcases hpl with hpl | hpl <;>
    rcases hf with hf | hf <;> simp [combineDecision, hfl, hpl, hf, hfs, hfL, hpL, Except.map]

/-- `anyLinkSatIn` on templates `xs`, when the block of each template of effect
    `eff` some link of which holds returns `V` of its index or runs out of
    memory (`h`). -/
theorem anyLinkSatIn_eq {cps : PCompiledPolicySet} {eff : Effect} {req : Request}
    {store : Store} (V : Nat → UInt8) :
    ∀ {xs : List (PTemplate × Nat)},
      (∀ x ∈ xs, (x.1.effect == eff &&
          cps.links.any (fun l => l.tpl == x.2 && linkHolds store req x.1 l)) = true →
        runProg x.1.prog req store = .ok #[V x.2] ∨
        runProg x.1.prog req store = .error .outOfMemory) →
      anyLinkSatIn cps eff req store xs = .ok (xs.any fun x => (x.1.effect == eff &&
          cps.links.any (fun l => l.tpl == x.2 && linkHolds store req x.1 l)) && V x.2 == 1) ∨
      anyLinkSatIn cps eff req store xs = .error .outOfMemory
  | [], _ => .inl rfl
  | (t, i) :: rest, h => by
    have ih := anyLinkSatIn_eq V (xs := rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [anyLinkSatIn, List.any_cons]
    split
    · rename_i hc
      rcases h (t, i) (by simp) hc with hr | hr
      · rw [hr]
        simp only at hc ⊢
        rw [hc, Bool.true_and]
        by_cases hv : V i = 1
        · simp [hv]
        · have : (#[V i][0]! == 1) = false := by simp [hv]
          simp only [this, Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne.2 hv,
            Bool.false_or]
          exact ih
      · right; rw [hr]
    · rename_i hc
      simp only at hc ⊢
      rw [Bool.eq_false_of_ne_true hc, Bool.false_and, Bool.false_or]
      exact ih

theorem zip_map_self {α β γ : Type} (f : α → β) (g : α × β → γ) :
    ∀ xs : List α, (xs.zip (xs.map f)).map g = xs.map fun x => g (x, f x)
  | [] => rfl
  | x :: xs => by simp [zip_map_self f g xs]

/-- Some template of effect `eff`, some link of which holds, has a block that
    returns `1`, iff a link with effect `eff` has the status `1` (in the form
    `decideP` had before the search stopped at the first satisfied link). -/
theorem anyLink_eq (cps : PCompiledPolicySet) (req : Request) (store : Store)
    (Vd : Nat → UInt8) (eff : Effect) :
    (cps.templates.zipIdx.any fun x => (x.1.effect == eff &&
        cps.links.any (fun l => l.tpl == x.2 && linkHolds store req x.1 l)) && Vd x.2 == 1) =
    ((cps.links.zip (linkStatuses cps (cps.templates.zipIdx.map fun ci =>
        if cps.links.any (fun l => l.tpl == ci.2 && linkHolds store req ci.1 l) then Vd ci.2
        else 0) req store)).map
      fun ls => ((cps.templates[ls.1.tpl]?).map (·.effect), ls.2)).any
      fun es => es.1 == some eff && es.2 == 1 := by
  unfold linkStatuses
  rw [zip_map_self]
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, List.mem_map, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨t, i⟩, hti, ⟨he, hany⟩, hv⟩
    obtain ⟨-, hi, hti'⟩ := List.mem_zipIdx hti
    simp only [Nat.sub_zero, Nat.zero_add] at hi hti'
    simp only at he hany hv
    obtain ⟨l, hl, hli, hh⟩ := hany
    have htl : cps.templates[l.tpl]? = some t := by
      rw [hli, List.getElem?_eq_getElem hi, hti']
    refine ⟨_, ⟨l, hl, rfl⟩, ?_, ?_⟩
    · simp [htl, he]
    · simp only [htl, hh, ↓reduceIte]
      rw [getD_zipIdx_map _ _ l.tpl 0 t htl]
      rw [ite_eq_left ⟨l, hl, rfl, hh⟩]
      simpa [hli] using hv
  · rintro ⟨_, ⟨l, hl, rfl⟩, he, hv⟩
    simp only at he hv
    cases htl : cps.templates[l.tpl]? with
    | none => simp [htl] at he
    | some t =>
      simp only [htl, Option.map_some, Option.some.injEq] at he hv
      split at hv
      · rename_i hh
        rw [getD_zipIdx_map _ _ l.tpl 0 t htl] at hv
        simp only at hv
        split at hv
        · rename_i hany
          refine ⟨(t, l.tpl), ?_, ⟨by simp [he], hany⟩, hv⟩
          exact List.mem_zipIdx_iff_getElem?.2 (by simpa using htl)
        · simp at hv
      · simp at hv

/-- The VM's decision on a set compiled with templates is Cedar's decision on the
    static policies followed by the linked policies, unless the VM runs out of
    memory. -/
theorem decideP_correct_t {inp : TInput} {schema : Schema} {mode : Mode}
    {cps : PCompiledPolicySet} {env : TypeEnv} {req : Request} {es : Entities} {store : Store}
    (hcps : compileSetT inp schema .decision mode = .ok cps) (hmem : env ∈ schema.environments)
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es)
    (hs : Store.ofEntities es = some store) :
    ∃ lps, inp.linked = .ok lps ∧
      (decideP cps req store = .ok (isAuthorized req es (inp.statics ++ lps)).decision ∨
       decideP cps req store = .error .outOfMemory) := by
  obtain ⟨c, hc, -, ⟨lps, hlps⟩, hlv, hcases⟩ := compileSetT_inv hcps
  refine ⟨lps, hlps, ?_⟩
  rcases hcases with ⟨ht, rfl⟩ | ⟨hne, tps, rows, fb, hF1, hF2, hfb, hcpsEq⟩
  · obtain ⟨-, rfl⟩ := linked_noTemplates ht hlps
    rw [List.append_nil]
    exact decideP_correct hc hmem henv hin hs
  · have hF3 := List.mapM_ok_iff_forall₂.1 hlps
    have hsc : StoreCorr store es := (envRel_of_instance (c := ⟨#[], #[]⟩) henv hin hs).store
    obtain ⟨hk, -, ms, hty, hdec⟩ := compilePolicySet_decision_inv hc
    obtain ⟨ms₁, f, hty₁, hf, rfl⟩ := hfb
    rw [hty] at hty₁
    cases hty₁
    have hk' : cps.kind = .decision := by rw [hcpsEq]; exact hk
    have ht' : cps.templates = tps := by rw [hcpsEq]
    have hl' : cps.links = rows := by rw [hcpsEq]
    have hp' : cps.prog = c.prog := by rw [hcpsEq]
    have hfb' : cps.forbids = some f := by rw [hcpsEq]
    have htne : cps.templates.isEmpty = false := by
      have hlen := forall₂_length hF1
      rw [ht']
      cases tps with
      | nil => exact absurd (List.eq_nil_of_length_eq_zero (by simpa using hlen)) hne
      | cons => rfl
    have hblock : ∀ (x : TemplateID × Template) ct,
        compileTemplate x.1 x.2 schema .decision mode = .ok ct → env ∈ envsLive x.2 schema →
        runProg ct.prog req store = .ok #[if satisfied (trueified x.1 x.2) req es then 1 else 0] ∨
        runProg ct.prog req store = .error .outOfMemory := fun x ct hcomp hlive => by
      obtain ⟨-, -, -, -, -, -, -, hprog⟩ := compileTemplate_inv hcomp
      exact templateDecisionBlock_run hprog hlive henv hin hs
    have hW : ∀ (x : TemplateID × Template) (l : TemplateLinkedPolicy) (p : Policy),
        x.2.link? l.id l.slotEnv = .ok p →
        (if satisfied p req es then (1 : UInt8) else 0) =
          if linkTests x.2 l.slotEnv req es then
            (if satisfied (trueified x.1 x.2) req es then 1 else 0) else 0 := by
      intro x l p hlink
      rw [satisfied_link hlink x.1 req es]
      cases linkTests x.2 l.slotEnv req es <;> simp
    have hhs := zip_map_eq (f := fun row => (tps[row.tpl]?).map (·.effect))
      (g := fun p => some p.effect) (fun p => if satisfied p req es then (1 : UInt8) else 0) hF2 hF3
      (fun l row p hl hrow hp => by
        obtain ⟨x, ct, hx, -, hct, hcomp, -, -⟩ := row_facts hF1 hlv hl hrow
        obtain ⟨x', hx', hlink⟩ := linkWith_inv hp
        rw [hx] at hx'
        cases hx'
        simp only [hct, Option.map_some, (compileTemplate_inv hcomp).1, link_effect hlink])
    have hforbids : decideProg f req store = .ok (if hasSat .forbid inp.statics req es then .allow else .deny) ∨
        decideProg f req store = .error .outOfMemory := by
      unfold decideProg
      rcases forbidsProg_run hty hf hmem henv hin hs with h | h <;> rw [h]
      · left
        cases hasSat .forbid inp.statics req es <;> rfl
      · right; rfl
    unfold decideP
    simp only [hk', htne, Bool.false_eq_true, ↓reduceIte, hp']
    rcases decideProg_correct hty hdec hmem henv hin hs with hr | hr
    · simp only [hr, bind, Except.bind]
      have hb := block_of_holds (fun x => if satisfied (trueified x.1 x.2) req es then (1 : UInt8) else 0)
        hF1 hF2 hlv hmem henv hin hs hblock
      have hL : ∀ eff, anyLinkSat cps eff req store = .ok (hasSat eff lps req es) ∨
          anyLinkSat cps eff req store = .error .outOfMemory := by
        intro eff
        unfold anyLinkSat
        rcases anyLinkSatIn_eq (cps := cps) (eff := eff) (fun i => (inp.templates[i]?.map
            fun x => if satisfied (trueified x.1 x.2) req es then (1 : UInt8) else 0).getD 0)
            (xs := cps.templates.zipIdx) (fun x hx hc => by
              rw [ht'] at hx
              rw [hl'] at hc
              simp only [Bool.and_eq_true] at hc
              exact hb x hx hc.2) with h | h
        · left
          have e := anyLink_eq cps req store (fun i => (inp.templates[i]?.map
            fun x => if satisfied (trueified x.1 x.2) req es then (1 : UInt8) else 0).getD 0) eff
          rw [h, e, ht', hl']
          rw [linkStatuses_eq _ (fun p => if satisfied p req es then (1 : UInt8) else 0) hF1 hF2 hF3
            hlv ht' hl' hsc hW, hhs, any_status]
        · right; exact h
      exact combineDecision_correct (hL .forbid) (hL .permit) (by simp only [hfb']; exact hforbids)
    · right
      simp [hr, bind, Except.bind]

end Cedarc.Proof
