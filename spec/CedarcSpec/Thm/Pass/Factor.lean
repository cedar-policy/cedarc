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
  CedarcSpec.Thm.Pass.Factor — the tree with the items every class shares run once
  (`Exec/DecisionPath.lean`, `factoredTree`) computes Cedar's decision, whatever the items.

  The tree is

      seq (forbids of H) (seq (action: classes whose branches fall through) (seq (permits of H) halt))

  with `H` the shared items, and the classes hold the other items (`branchFall`: forbids,
  then permits, no `halt`).

  * Meaning (`MeansWith`): the meaning of a tree (`holds`, `Semantics/TreeSem.lean`), or
    a context `C` that holds on every request, is Cedar's: `C a ∨ holds (sats a) t` iff some
    policy of effect `a` is satisfied. For the dispatch of the classes, `C` is "some item of `H`
    of effect `a` is satisfied". The tree has no `halt` before its last node, so it does not
    matter which of its parts ends the run; `factored_ok` combines the parts by OR.
  * Code (`FallsOK`): the code of a dispatch whose branches fall through, from a frame `f`,
    halts with the decision `deny` if its forbids are satisfied, with `allow` if not and
    its permits are, and otherwise returns a frame with the stack and the slots of `f`
    (`Out2`). The nodes (`typeIs_fsound`, `action_fsound`) pass that of the child the
    request selects. `factored_ok` then shows that the forbids of `H`, then the dispatch,
    then the permits of `H`, then `halt`, halt with Cedar's decision: the forbids
    run before the permits, whichever part holds them.

  The choice of `H` is not part of the statement (`factored_ok` holds for any `H` whose items
  are sane, and the context says what the classes leave to it).

  Not a `module`, like `DecisionTree.lean`.
-/
import CedarcSpec.Thm.Pass.DecisionTree

open Cedarx

namespace Cedarc.DecisionPath
open Cedar.Spec Cedar.Data Cedar.Validation Cedar.Thm
open Cedarc.IR Cedarx.InstrSem Cedarc.Compiler Cedarc.Pass

/-! ### Cedar's pair of booleans -/

/-- Some policy of `ps` of effect `a` (`true`: permit, `false`: forbid) is satisfied. -/
def CedarSat (req : Request) (es : Entities) (ps : Policies) (a : Bool) : Prop :=
  ∃ p ∈ ps, (p.effect == .permit) = a ∧ PSat req es p

/-- Cedar allows exactly when no forbid and some permit is satisfied. -/
theorem allow_iff_sat {req : Request} {es : Entities} {ps : Policies} :
    (isAuthorized req es ps).decision = .allow ↔
      ¬ CedarSat req es ps false ∧ CedarSat req es ps true := by
  rw [allow_iff]
  constructor
  · rintro ⟨h1, p, hp, he, hs⟩
    refine ⟨fun ⟨q, hq, hqe, hqs⟩ => ?_, p, hp, by simp [he], hs⟩
    exact h1 q hq (by cases hqe' : q.effect <;> simp_all) hqs
  · rintro ⟨h1, p, hp, he, hs⟩
    refine ⟨fun q hq hqe hqs => h1 ⟨q, hq, by simp [hqe], hqs⟩, p, hp, ?_, hs⟩
    cases hpe : p.effect <;> simp_all

/-! ### The meaning of a tree, with a context -/

/-- The meaning of the tree `t`, or the context `C`, is Cedar's pair of booleans on the
    requests of `envs`. -/
def MeansWith {α : Type} (O : Ops α) (ps : Policies) (envs : List TypeEnv)
    (C : Request → Entities → Bool → Prop) (t : Tree α) : Prop :=
  ∀ {req es env}, InstanceOfWellFormedEnvironment req es env → env ∈ envs → ∀ a : Bool,
    (C req es a ∨ holds req (O.sats req es a) t) ↔ CedarSat req es ps a

/-- The `typeIs` node whose case for each group of environments means the pair over that
    group means it over the environments. -/
theorem typeIs_means {α : Type} (O : Ops α) {ps : Policies} {v : Var} {envs : List TypeEnv}
    {C : Request → Entities → Bool → Prop} (hv : v ≠ .context) (f : EntityType × List TypeEnv → Tree α)
    (hf : ∀ g ∈ groupsOf v envs, MeansWith O ps g.2 C (f g)) :
    MeansWith O ps envs C (.typeIs v ((groupsOf v envs).map fun g => (g.1, f g))) := by
  intro req es env henv hmem a
  obtain ⟨u, hu, hut⟩ := entityVar_type henv hv
  obtain ⟨g, hg, hgt⟩ := groupsOf_cover (v := v) hmem
  obtain ⟨e, he, het, hiff⟩ := holdsCases_spec (req := req) (ty := u.ty)
    ((groupsOf v envs).map fun g => (g.1, f g))
    ⟨(g.1, f g), List.mem_map.2 ⟨g, hg, rfl⟩, by show g.1 = u.ty; rw [hgt, hut]⟩
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 he
  have hin : env ∈ g'.2 := by
    rw [mem_groupsOf hg']
    have het' : g'.1 = u.ty := het
    exact List.mem_filter.2 ⟨hmem, by simp [het', hut]⟩
  simp only [holds, hu, hiff]
  exact hf g' hg' henv hin a

/-- The `action` node, if every action of `envs` is in a class and each class means the
    pair over the environments of its actions, means it over `envs`. -/
theorem action_means {α : Type} (O : Ops α) {ps : Policies} {envs : List TypeEnv}
    {C : Request → Entities → Bool → Prop} {cs : List (List EntityUID × Tree α)}
    (hcov : ∀ a ∈ envActions envs, ∃ c ∈ cs, a ∈ c.1)
    (hb : ∀ c ∈ cs, MeansWith O ps (envsOf envs c.1) C c.2) : MeansWith O ps envs C (.action cs) := by
  intro req es env henv hmem a
  have hact : ∃ c ∈ cs, req.action ∈ c.1 := by
    apply hcov
    rw [envActions, List.mem_eraseDups, action_matches_env henv]
    exact List.mem_map_of_mem hmem
  obtain ⟨c, hc, hcu, hiff⟩ := holdsClasses_spec (req := req) cs hact
  have hin : env ∈ envsOf envs c.1 :=
    List.mem_filter.2 ⟨hmem, List.contains_iff_mem.2 (action_matches_env henv ▸ hcu)⟩
  simp only [holds, hiff]
  exact hb c hc henv hin a

/-! ### The code of a dispatch whose branches fall through -/

/-- How code that may fall through ends, from the frame `f`: it halts with `deny` if its
    forbids are satisfied (`F`), with `allow` if not and its permits are (`P`), and
    otherwise it returns a frame with the stack and the slots of `f`. -/
def Out2 (F P : Prop) (f : Frame) (r : Except Exit Frame) : Prop :=
  (F ∧ r = .error (.halt (stopRes false f.res))) ∨
  (¬ F ∧ P ∧ r = .error (.halt (stopRes true f.res))) ∨
  (¬ F ∧ ¬ P ∧ ∃ f', r = .ok f' ∧ f'.res = f.res ∧ f'.stack = f.stack)

theorem Out2.congr {F F' P P' : Prop} {f : Frame} {r : Except Exit Frame}
    (hF : F ↔ F') (hP : P ↔ P') (h : Out2 F P f r) : Out2 F' P' f r := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨hF.1 h1, h2⟩
  · exact Or.inr (Or.inl ⟨fun h => h1 (hF.2 h), hP.1 h2, h3⟩)
  · exact Or.inr (Or.inr ⟨fun h => h1 (hF.2 h), fun h => h2 (hP.2 h), h3⟩)

/-- The code of the tree falls through as `Out2` says, from every frame with a result
    slot, on the requests of `envs`; its expressions on the path are compiled correctly,
    and it compiles. -/
def FallsOK {α : Type} (O : Ops α) (envs : List TypeEnv) (cI : List EntityUID → α → Code)
    (t : Tree α) : Prop :=
  (∀ {req es env}, InstanceOfWellFormedEnvironment req es env → env ∈ envs →
    ∀ f : Frame, 0 < f.res.size →
      Out2 (holds req (O.sats req es false) t) (holds req (O.sats req es true) t) f
        ((lowerTree cI O.code t).exec req es false f)) ∧
  (∀ {E : Env} {env}, InstanceOfWellFormedEnvironment E.req E.es env →
    InputsCanonical E.req E.es → env ∈ envs → LeavesOK E (lowerTree cI O.code t)) ∧
  LeavesCompile (lowerTree cI O.code t)

/-- The tree has the meaning with the context, and its code falls through. -/
def FSound {α : Type} (O : Ops α) (ps : Policies) (envs : List TypeEnv)
    (C : Request → Entities → Bool → Prop) (cI : List EntityUID → α → Code) (t : Tree α) : Prop :=
  MeansWith O ps envs C t ∧ FallsOK O envs cI t

theorem typeIs_falls {α : Type} (O : Ops α) {v : Var} {envs : List TypeEnv}
    {cI : List EntityUID → α → Code} (hv : v ≠ .context) (f : EntityType × List TypeEnv → Tree α)
    (hf : ∀ g ∈ groupsOf v envs, FallsOK O g.2 cI (f g)) :
    FallsOK O envs cI (.typeIs v ((groupsOf v envs).map fun g => (g.1, f g))) := by
  have hl : lowerTree cI O.code (.typeIs v ((groupsOf v envs).map fun g => (g.1, f g))) =
      typeChain v ((groupsOf v envs).map fun g => (g.1, lowerTree cI O.code (f g))) := by
    rw [lowerTree_typeIs]
    simp only [List.map_map, Function.comp_def]
  unfold FallsOK
  rw [hl]
  refine ⟨fun {req es env} henv hmem fr h0 => ?_, fun {E env} henv hinp hmem => ?_, ?_⟩
  · obtain ⟨u, hu, hut⟩ := entityVar_type henv hv
    obtain ⟨g, hg, hgt⟩ := groupsOf_cover (v := v) hmem
    obtain ⟨e, he, het, hiff, hx⟩ := typeChain_exec_sel (es := es) hu (lowerTree cI O.code)
      ((groupsOf v envs).map fun g => (g.1, f g))
      ⟨(g.1, f g), List.mem_map.2 ⟨g, hg, rfl⟩, by show g.1 = u.ty; rw [hgt, hut]⟩
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 he
    have hx' := hx false fr
    simp only [List.map_map, Function.comp_def] at hx'
    rw [hx']
    have hin : env ∈ g'.2 := by
      rw [mem_groupsOf hg']
      have het' : g'.1 = u.ty := het
      exact List.mem_filter.2 ⟨hmem, by simp [het', hut]⟩
    refine Out2.congr ?_ ?_ ((hf g' hg').1 henv hin fr h0)
    · simp only [holds, hu, hiff]
    · simp only [holds, hu, hiff]
  · obtain ⟨u, hu, hut⟩ := entityVar_type henv hv
    obtain ⟨g, hg, hgt⟩ := groupsOf_cover (v := v) hmem
    refine typeChain_leaves hu _ ⟨(g.1, lowerTree cI O.code (f g)), List.mem_map.2 ⟨g, hg, rfl⟩,
      by show g.1 = u.ty; rw [hgt, hut]⟩ (fun e he het => ?_)
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 he
    have hin : env ∈ g'.2 := by
      rw [mem_groupsOf hg']
      have het' : g'.1 = u.ty := het
      exact List.mem_filter.2 ⟨hmem, by simp [het', hut]⟩
    exact (hf g' hg').2.1 henv hinp hin
  · exact compiles_typeChain _ fun e he => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 he
      exact (hf g' hg').2.2

theorem action_falls {α : Type} (O : Ops α) {envs : List TypeEnv}
    {cI : List EntityUID → α → Code} (hcI : ∀ us, cI us = O.code)
    {cs : List (List EntityUID × Tree α)}
    (hcov : ∀ a ∈ envActions envs, ∃ c ∈ cs, a ∈ c.1)
    (hb : ∀ c ∈ cs, FallsOK O (envsOf envs c.1) cI c.2) :
    FallsOK O envs cI (.action cs) := by
  have hl : lowerTree cI O.code (.action cs) =
      dispatchIn (cs.map fun g => (g.1, lowerTree cI O.code g.2)) := by
    rw [lowerTree_action]
    simp only [hcI]
  have hact : ∀ {req : Request} {es : Entities} {env : TypeEnv},
      InstanceOfWellFormedEnvironment req es env → env ∈ envs → ∃ c ∈ cs, req.action ∈ c.1 := by
    intro req es env henv hmem
    apply hcov
    rw [envActions, List.mem_eraseDups, action_matches_env henv]
    exact List.mem_map_of_mem hmem
  have hin : ∀ {req : Request} {es : Entities} {env : TypeEnv},
      InstanceOfWellFormedEnvironment req es env → env ∈ envs → ∀ c ∈ cs, req.action ∈ c.1 →
        env ∈ envsOf envs c.1 := by
    intro req es env henv hmem c _ hu
    exact List.mem_filter.2 ⟨hmem, List.contains_iff_mem.2 (action_matches_env henv ▸ hu)⟩
  unfold FallsOK
  rw [hl]
  refine ⟨fun {req es env} henv hmem fr h0 => ?_, fun {E env} henv hinp hmem => ?_, ?_⟩
  · obtain ⟨c, hc, hcu, hiff, hx⟩ := dispatchIn_exec_sel (es := es)
      (fun g => lowerTree cI O.code g.2) cs (hact henv hmem)
    rw [hx false fr]
    refine Out2.congr ?_ ?_ ((hb c hc).1 henv (hin henv hmem c hc hcu) fr h0)
    · simp only [holds]; exact (hiff _).symm
    · simp only [holds]; exact (hiff _).symm
  · obtain ⟨c, hc, hcu⟩ := hact henv hmem
    refine dispatchIn_leaves _ ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, hcu⟩ (fun g hg hgu => ?_)
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hg
    exact (hb c' hc').2.1 henv hinp (hin henv hmem c' hc' hgu)
  · exact compiles_dispatchIn _ fun g hg => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hg
      exact (hb c' hc').2.2

/-! ### The split on types, for any property of trees that the nodes pass on -/

/-- If a property `Q` of a tree over some environments passes from the cases of a `typeIs` node
    to the node, and holds of the leaf over the environments of the items `R` holds of,
    where what a group makes of the items is again `R`, it holds of the split of a branch. -/
theorem splitTree_gen {α : Type} {Q : List TypeEnv → Tree α → Prop}
    (hty : ∀ (v : Var) (envs : List TypeEnv) (f : EntityType × List TypeEnv → Tree α), v ≠ .context →
      (∀ g ∈ groupsOf v envs, Q g.2 (f g)) →
      Q envs (.typeIs v ((groupsOf v envs).map fun g => (g.1, f g))))
    {base : List TypeEnv → List α → Tree α} {refine : List Bool → List TypeEnv → α → Option α}
    {pays : List α → List ((EntityType × List TypeEnv) × List (Option α)) → Bool}
    (R : List TypeEnv → List α → Prop)
    (hbase : ∀ envs L, R envs L → Q envs (base envs L))
    (hrefine : ∀ v envs L (g : EntityType × List TypeEnv), g ∈ groupsOf v envs → R envs L →
      R g.2 ((L.map (refine (envs.map (varType v · == g.1)) g.2)).filterMap id)) :
    ∀ (vs : List Var), (∀ v ∈ vs, v ≠ .context) → ∀ (envs : List TypeEnv) (L : List α),
      R envs L → Q envs (splitTree base refine pays vs envs L)
  | [], _, envs, L, hR => by simpa [splitTree] using hbase envs L hR
  | v :: vs, hv, envs, L, hR => by
    have hvs : ∀ w ∈ vs, w ≠ .context := fun w hw => hv w (by simp [hw])
    simp only [splitTree]
    split
    · exact splitTree_gen hty R hbase hrefine vs hvs envs L hR
    split
    · simp only [List.map_map, Function.comp_def]
      exact hty v envs _ (hv v (by simp))
        (fun g hg => splitTree_gen hty R hbase hrefine vs hvs g.2 _ (hrefine v envs L g hg hR))
    · exact splitTree_gen hty R hbase hrefine vs hvs envs L hR

theorem typeIs_fsound {α : Type} (O : Ops α) {ps : Policies} {C : Request → Entities → Bool → Prop}
    {cI : List EntityUID → α → Code} (v : Var) (envs : List TypeEnv) (f : EntityType × List TypeEnv → Tree α)
    (hv : v ≠ .context) (hf : ∀ g ∈ groupsOf v envs, FSound O ps g.2 C cI (f g)) :
    FSound O ps envs C cI (.typeIs v ((groupsOf v envs).map fun g => (g.1, f g))) :=
  ⟨typeIs_means O hv f fun g hg => (hf g hg).1, typeIs_falls O hv f fun g hg => (hf g hg).2⟩

theorem action_fsound {α : Type} (O : Ops α) {ps : Policies} {C : Request → Entities → Bool → Prop}
    {cI : List EntityUID → α → Code} (hcI : ∀ us, cI us = O.code) {envs : List TypeEnv} {cs : List (List EntityUID × Tree α)}
    (hcov : ∀ a ∈ envActions envs, ∃ c ∈ cs, a ∈ c.1)
    (hb : ∀ c ∈ cs, FSound O ps (envsOf envs c.1) C cI c.2) : FSound O ps envs C cI (.action cs) :=
  ⟨action_means O hcov fun c hc => (hb c hc).1, action_falls O hcI hcov fun c hc => (hb c hc).2⟩

/-! ### A leaf that falls through -/

/-- The leaf means whether some forbid, and whether some permit, of its items is satisfied. -/
theorem holds_branchFall {α : Type} (O : Ops α) {req : Request} {es : Entities}
    (envs : List TypeEnv) (L : List α) (hpin : ∀ it ∈ L, PinOK O req es it)
    (hstp : ∀ it ∈ L, O.stp it = true → O.sat req es it) (a : Bool) :
    holds req (O.sats req es a) (branchFall O.pol O.allow O.stp envs L) ↔
      ∃ it ∈ L, O.allow it = a ∧ O.sat req es it := by
  cases a
  · simp only [branchFall, phaseTree_eq, holds]
    rw [holds_forbids O envs L hpin hstp _ (fun it _ ha => by simp [Ops.sats, ha])]
    have hn := not_holds_indexTree O.pol envs req (O.sats req es false)
      (runPermits O.allow O.stp L) (fun it hit hq => by
        have := (mem_runPermits O hit).2
        have h2 := hq.2
        simp_all)
    exact or_iff_left hn
  · simp only [branchFall, phaseTree_eq, holds]
    rw [holds_permits O envs L hpin hstp _ (fun it _ ha => by simp [Ops.sats, ha])]
    have hn := not_holds_indexTree O.pol envs req (O.sats req es true)
      (runForbids O.allow O.stp L) (fun it hit hq => by
        have := (mem_runForbids O hit).2
        have h2 := hq.2
        simp_all)
    exact or_iff_right hn

/-- The code of a leaf that falls through runs its forbids, then its permits: it halts with
    `deny` if some forbid is satisfied, with `allow` if not and some permit is, and
    otherwise returns the stack and the slots it was given. -/
theorem branchFall_exec {α : Type} (O : Ops α) {req : Request} {es : Entities}
    {codeIn : List EntityUID → α → Code} (envs : List TypeEnv) (L : List α)
    (hblk : ∀ it ∈ L, BlockSpec O req es it) (hpin : ∀ it ∈ L, PinOK O req es it)
    (hstp : ∀ it ∈ L, O.stp it = true → O.sat req es it) (f : Frame) (h0 : 0 < f.res.size) :
    Out2 (holds req (O.sats req es false) (branchFall O.pol O.allow O.stp envs L))
      (holds req (O.sats req es true) (branchFall O.pol O.allow O.stp envs L)) f
      ((lowerTree codeIn O.code (branchFall O.pol O.allow O.stp envs L)).exec req es false f) := by
  have hFp := holds_branchFall O envs L hpin hstp false
  have hPp := holds_branchFall O envs L hpin hstp true
  simp only [branchFall, phaseTree_eq] at hFp hPp
  have hF := lowerTree_phase (req := req) (es := es) O.code codeIn (O.sat req es)
    (fun it => it ∈ runForbids O.allow O.stp L) false
    (fun it h => by
      have := mem_runForbids O h
      have hs := hblk it this.1
      unfold BlockSpec at hs
      rwa [this.2] at hs)
    (indexTree O.pol envs pinVars (runForbids O.allow O.stp L))
    (phased_indexTree O.pol envs _ pinVars pinVars_ok _ (fun it h => h)) f h0
  rw [holds_forbids O envs L hpin hstp _ (fun it _ _ => Iff.rfl)] at hF
  simp only [branchFall, phaseTree_eq, lowerTree_seq, Code.exec]
  rcases hF with ⟨hh, hr⟩ | ⟨hn, f', hr, hres, hst⟩
  · rw [hr]
    exact Or.inl ⟨hFp.2 hh, rfl⟩
  · rw [hr]
    simp only
    have hP := lowerTree_phase (req := req) (es := es) O.code codeIn (O.sat req es)
      (fun it => it ∈ runPermits O.allow O.stp L) true
      (fun it h => by
        have := mem_runPermits O h
        have hs := hblk it this.1
        unfold BlockSpec at hs
        rwa [this.2] at hs)
      (indexTree O.pol envs pinVars (runPermits O.allow O.stp L))
      (phased_indexTree O.pol envs _ pinVars pinVars_ok _ (fun it h => h)) f'
      (by rw [hres]; exact h0)
    rw [holds_permits O envs L hpin hstp _ (fun it _ _ => Iff.rfl)] at hP
    rcases hP with ⟨hh, hr'⟩ | ⟨hn', f'', hr', hres', hst'⟩
    · rw [hr', hres]
      exact Or.inr (Or.inl ⟨fun h => hn (hFp.1 h), hPp.2 hh, rfl⟩)
    · rw [hr']
      exact Or.inr (Or.inr ⟨fun h => hn (hFp.1 h), fun h => hn' (hPp.1 h), f'', rfl,
        by rw [hres', hres], by rw [hst', hst]⟩)

/-- A leaf of items that are sane, which together with the context mean Cedar's pair, has the
    meaning with the context, and falls through. -/
theorem branchFall_ok {α : Type} (O : Ops α) {ps : Policies} {envs : List TypeEnv}
    {C : Request → Entities → Bool → Prop} {cI : List EntityUID → α → Code} {L : List α}
    (S : Sane O envs L)
    (hC : ∀ {req es env}, InstanceOfWellFormedEnvironment req es env → env ∈ envs → ∀ a : Bool,
      (C req es a ∨ ∃ it ∈ L, O.allow it = a ∧ O.sat req es it) ↔ CedarSat req es ps a) :
    FSound O ps envs C cI (branchFall O.pol O.allow O.stp envs L) := by
  refine ⟨fun {req es env} henv hmem a => ?_,
    fun {req es env} henv hmem f h0 => ?_, fun {E env} henv hin hmem => ?_, ?_⟩
  · rw [holds_branchFall O envs L (S.pin henv hmem) (S.stp henv hmem) a]
    exact hC henv hmem a
  · exact branchFall_exec O (codeIn := cI) envs L (S.block henv hmem) (S.pin henv hmem)
      (S.stp henv hmem) f h0
  · simp only [branchFall, phaseTree_eq, lowerTree_seq]
    exact ⟨leaves_indexTree O.pol envs _ _ fun it hit =>
        S.leaves henv hin hmem it (mem_runForbids O hit).1,
      leaves_indexTree O.pol envs _ _ fun it hit =>
        S.leaves henv hin hmem it (mem_runPermits O hit).1⟩
  · simp only [branchFall, phaseTree_eq, lowerTree_seq]
    exact ⟨compiles_indexTree O.pol envs _ _ fun it hit =>
        S.compiles it (mem_runForbids O hit).1,
      compiles_indexTree O.pol envs _ _ fun it hit =>
        S.compiles it (mem_runPermits O hit).1⟩

/-! ### The shared items, then the dispatch, then the shared items -/

/-- The forbids of the items `H`, then a dispatch whose branches fall through, then the
    permits of `H`, then `halt`, is sound over `envs` if the dispatch means Cedar's pair
    together with `H`: its code halts with Cedar's decision. The forbids run before the
    permits, because the forbids of `H` are first, the branches run theirs before their
    permits, and the permits of `H` are last. -/
theorem factored_ok {α : Type} (O : Ops α) {ps : Policies} {envs : List TypeEnv}
    {cI : List EntityUID → α → Code} (H : List α) (SH : Sane O envs H) (A : Tree α)
    (hA : FSound O ps envs (fun req es a => ∃ h ∈ H, O.allow h = a ∧ O.sat req es h) cI A) :
    Sound O ps envs cI
      (.seq (indexTree O.pol envs pinVars (runForbids O.allow O.stp H))
        (.seq A (.seq (indexTree O.pol envs pinVars (runPermits O.allow O.stp H)) .halt))) := by
  have hmeans : ∀ {req es env}, InstanceOfWellFormedEnvironment req es env → env ∈ envs →
      ∀ a : Bool, holds req (O.sats req es a)
        (.seq (indexTree O.pol envs pinVars (runForbids O.allow O.stp H))
          (.seq A (.seq (indexTree O.pol envs pinVars (runPermits O.allow O.stp H)) .halt))) ↔
        CedarSat req es ps a := by
    intro req es env henv hmem a
    have hH := holds_branchFall O envs H (SH.pin henv hmem) (SH.stp henv hmem) a
    simp only [branchFall, phaseTree_eq, holds] at hH
    rw [← hA.1 henv hmem a]
    simp only [holds]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl (hH.1 (Or.inl h))
      · exact Or.inr h
      · exact Or.inl (hH.1 (Or.inr h))
      · exact h.elim
    · rintro (h | h)
      · rcases hH.2 h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inl h)
  refine ⟨fun {req es env} henv hmem => ?_, fun {req es env} henv hmem => ?_,
    fun {E env} henv hin hmem => ?_, ?_⟩
  · rw [hmeans henv hmem false, hmeans henv hmem true, allow_iff_sat]
  · have h0 : 0 < (Frame.init 1).res.size := by simp [Frame.init]
    have hCF := holds_forbids O envs H (SH.pin henv hmem) (SH.stp henv hmem) (O.sat req es)
      (fun _ _ _ => Iff.rfl)
    have hCP := holds_permits O envs H (SH.pin henv hmem) (SH.stp henv hmem) (O.sat req es)
      (fun _ _ _ => Iff.rfl)
    have hmF := hA.1 henv hmem false
    have hmP := hA.1 henv hmem true
    have hF := lowerTree_phase (req := req) (es := es) O.code cI (O.sat req es)
      (fun it => it ∈ runForbids O.allow O.stp H) false
      (fun it h => by
        have := mem_runForbids O h
        have hs := SH.block henv hmem it this.1
        unfold BlockSpec at hs
        rwa [this.2] at hs)
      (indexTree O.pol envs pinVars (runForbids O.allow O.stp H))
      (phased_indexTree O.pol envs _ pinVars pinVars_ok _ (fun it h => h)) (Frame.init 1) h0
    simp only [lowerTree_seq, lowerTree_halt, Code.exec]
    rcases hF with ⟨hh, hr⟩ | ⟨hn, f1, hr, hres1, hst1⟩
    · rw [hr]
      have hcf : CedarSat req es ps false := hmF.1 (Or.inl (hCF.1 hh))
      rw [ite_eq_right (fun hd => (allow_iff_sat.1 hd).1 hcf)]
      simp [stopRes, Frame.init]
    · rw [hr]
      simp only
      have hnCH : ¬ ∃ h ∈ H, O.allow h = false ∧ O.sat req es h := fun h => hn (hCF.2 h)
      have h01 : 0 < f1.res.size := by rw [hres1]; exact h0
      obtain ⟨hA2, -, -⟩ := hA.2
      rcases hA2 henv hmem f1 h01 with ⟨hh, hr2⟩ | ⟨hnF, hh, hr2⟩ | ⟨hnF, hnP, f2, hr2, hres2, hst2⟩
      · rw [hr2]
        have hcf : CedarSat req es ps false := hmF.1 (Or.inr hh)
        rw [ite_eq_right (fun hd => (allow_iff_sat.1 hd).1 hcf)]
        simp [stopRes, hres1, Frame.init]
      · rw [hr2]
        have hncf : ¬ CedarSat req es ps false := fun h =>
          (hmF.2 h).elim hnCH hnF
        have hct : CedarSat req es ps true := hmP.1 (Or.inr hh)
        rw [ite_eq_left (allow_iff_sat.2 ⟨hncf, hct⟩)]
        simp [stopRes, hres1, Frame.init]
      · rw [hr2]
        simp only
        have hncf : ¬ CedarSat req es ps false := fun h =>
          (hmF.2 h).elim hnCH hnF
        have h02 : 0 < f2.res.size := by rw [hres2]; exact h01
        have hP := lowerTree_phase (req := req) (es := es) O.code cI (O.sat req es)
          (fun it => it ∈ runPermits O.allow O.stp H) true
          (fun it h => by
            have := mem_runPermits O h
            have hs := SH.block henv hmem it this.1
            unfold BlockSpec at hs
            rwa [this.2] at hs)
          (indexTree O.pol envs pinVars (runPermits O.allow O.stp H))
          (phased_indexTree O.pol envs _ pinVars pinVars_ok _ (fun it h => h)) f2 h02
        rcases hP with ⟨hh, hr3⟩ | ⟨hn3, f3, hr3, hres3, -⟩
        · rw [hr3]
          have hct : CedarSat req es ps true := hmP.1 (Or.inl (hCP.1 hh))
          rw [ite_eq_left (allow_iff_sat.2 ⟨hncf, hct⟩)]
          simp [stopRes, hres2, hres1, Frame.init]
        · rw [hr3]
          have hnct : ¬ CedarSat req es ps true := fun h =>
            (hmP.2 h).elim (fun h' => hn3 (hCP.2 h')) hnP
          rw [ite_eq_right (fun hd => hnct (allow_iff_sat.1 hd).2)]
          simp [hres3, hres2, hres1, Frame.init]
  · simp only [lowerTree_seq, lowerTree_halt]
    exact ⟨leaves_indexTree O.pol envs _ _ fun it hit =>
        SH.leaves henv hin hmem it (mem_runForbids O hit).1,
      hA.2.2.1 henv hin hmem,
      leaves_indexTree O.pol envs _ _ fun it hit =>
        SH.leaves henv hin hmem it (mem_runPermits O hit).1, trivial⟩
  · simp only [lowerTree_seq, lowerTree_halt]
    exact ⟨compiles_indexTree O.pol envs _ _ fun it hit =>
        SH.compiles it (mem_runForbids O hit).1,
      hA.2.2.2,
      compiles_indexTree O.pol envs _ _ fun it hit =>
        SH.compiles it (mem_runPermits O hit).1, trivial⟩

end Cedarc.DecisionPath
