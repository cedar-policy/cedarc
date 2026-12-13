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
  CedarcSpec.OptPassesTransfer — the statements that the end-to-end proofs consume are
  invariant along the `Sim` of the levels of `OptPasses.lean`.

  A step proved at a level can then be used where the existing theorems take the statement
  about the old value, with no change to them:

  * level 2: `Decides` (`Thm/Pass/DecisionTree.lean`) is invariant along `Sim`;
  * level 3: `BranchOK` is preserved by `CodeSim`;
  * level 1: the `iff` field of `Faithful` transfers along `ItemsSim .decision`. The other
    fields (`Sane`) are statements about each item, and are given again by the invariant
    `Level1.Inv` of the new items (`sane_of_inv`), so `Faithful` and the leaf theorem
    `branchTree_ok` transfer as a whole (`faithful_transfer`, `branchTree_ok_of_sim`);
  * level 0 and the full path: the target of a slot (`FullPath.target`), and the facts of
    `codeOf_exec` about an item (`ItemOK`, `ItemSafe`, `hdrop`), for the items of a step.

  Nothing here is called by the compiler.
-/
import CedarcSpec.OptPasses
import CedarcSpec.Thm.Pass.DecisionTree
import CedarcSpec.Thm.Pass.Decision
import CedarcSpec.Thm.Pass.Full
import CedarcSpec.Thm.Authorization.StepsP

namespace Cedarc.OptPasses
open Cedar.Spec Cedar.Validation Cedar.Thm Cedarc Cedarc.IR Cedarc.Pass
open Cedarc.DecisionPath

/-! ### Level 2: `Decides` -/

/-- `Decides` is a statement about `holds`, so it is the same for trees that are `Sim`. -/
theorem decides_transfer {α : Type} (O : Ops α) (ps : Policies) (envs : List TypeEnv)
    {t t' : Tree α} (h : (Level2 α).Sim () t t') : Decides O ps envs t ↔ Decides O ps envs t' := by
  unfold Decides
  constructor
  · intro hd req es _ henv hmem
    rw [h req (O.sats req es false), h req (O.sats req es true)]
    exact hd henv hmem
  · intro hd req es _ henv hmem
    rw [← h req (O.sats req es false), ← h req (O.sats req es true)]
    exact hd henv hmem

/-- A step of level 2 keeps `Decides`. -/
theorem decides_step {α : Type} (O : Ops α) (ps : Policies) (envs : List TypeEnv)
    (s : Step (Level2 α)) (t : Tree α) (h : Decides O ps envs t) :
    Decides O ps envs (s.run () t) :=
  (decides_transfer O ps envs (s.sim () t trivial)).1 h

/-! ### Level 3: `BranchOK` -/

/-- `CodeSim` keeps the three parts of `BranchOK`: the result of the code, `LeavesOK`
    on the requests of the environments, and `LeavesCompile`. -/
theorem branchOK_transfer {envs : List TypeEnv} {ps : Policies} {c c' : Code}
    (h : CodeSim c c') (hb : BranchOK envs ps c) : BranchOK envs ps c' :=
  ⟨fun {req es _} henv hmem => (h.1 req es false (Frame.init 1)).trans (hb.1 henv hmem),
   fun {E _} henv hin hmem => h.2.2 E (hb.2.1 henv hin hmem),
   h.2.1 hb.2.2⟩

/-- A step of level 3 keeps `BranchOK`. -/
theorem branchOK_step {envs : List TypeEnv} {ps : Policies} (s : Step Level3) (c : Code)
    (h : BranchOK envs ps c) : BranchOK envs ps (s.run () c) :=
  branchOK_transfer (s.sim () c trivial) h

/-! ### Level 1: the items of a leaf

The leaf builders (`branchTree_ok`) take `Faithful bOps ps envs L`: `Sane` (a statement about
each item: its block, its pin, `stop`, its leaves, its compilation) and the `iff` field (for
each effect, some item of the leaf with that effect is satisfied exactly when some policy of
`ps` is). Only the `iff` field is a statement about the set of items, and it is what
`ItemsSim .decision` keeps. `Sane` is not kept by `ItemsSim`: it says things about the typing
of each item (`stops`, `block`), which `ItemsSim` does not mention. The new items give it
through their own invariant `Level1.Inv` (`sane_of_inv`). -/

theorem obs_decision_iff (p : Policy) (req : Request) (es : Entities) :
    Obs.of .decision p req es = 1 ↔ PSat req es p := by
  show (if stat p.toExpr req es = 1 then (1 : UInt8) else 0) = 1 ↔ _
  unfold stat PSat
  rcases hev : evaluate p.toExpr req es with e | v
  · have : Cedarx.errStatus e ≠ 1 := by cases e <;> simp [Cedarx.errStatus]
    simp [this]
  · rcases v with pv | _ | _ | _ <;> try simp
    rcases pv with b | _ | _ | _ | _ <;> try simp
    cases b <;> simp

/-- The "some item of effect `a` is satisfied" statement of `Faithful.iff` for the items of
    `bOps` is the one of `ItemsSim .decision`. -/
theorem bOps_exists_iff (req : Request) (es : Entities) (a : Bool) (L : List Item) :
    (∃ it ∈ L, bOps.allow it = a ∧ bOps.sat req es it) ↔
      ∃ it ∈ L, (it.2.1.effect == .permit) = a ∧ Obs.of .decision it.2.1 req es = 1 := by
  constructor
  · rintro ⟨it, hit, ha, hs⟩
    exact ⟨it, hit, ha, (obs_decision_iff _ _ _).2 hs⟩
  · rintro ⟨it, hit, ha, hs⟩
    exact ⟨it, hit, ha, (obs_decision_iff _ _ _).1 hs⟩

/-- Along `ItemsSim .decision`, for each effect, some item of that effect is satisfied
    exactly when it was before. -/
theorem itemsSim_exists {envs : List TypeEnv} {its its' : List Item}
    (h : ItemsSim .decision envs its its') {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) (hmem : env ∈ envs) (a : Bool) :
    (∃ it ∈ its', bOps.allow it = a ∧ bOps.sat req es it) ↔
      ∃ it ∈ its, bOps.allow it = a ∧ bOps.sat req es it := by
  rw [bOps_exists_iff, bOps_exists_iff]
  exact h henv hmem a

/-- The `iff` field of `Faithful` transfers along `ItemsSim .decision`. -/
theorem faithful_iff_transfer {ps : Policies} {envs : List TypeEnv} {its its' : List Item}
    (F : Faithful bOps ps envs its) (h : ItemsSim .decision envs its its')
    {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) (hmem : env ∈ envs) (a : Bool) :
    (∃ it ∈ its', bOps.allow it = a ∧ bOps.sat req es it) ↔
      ∃ p ∈ ps, (p.effect == .permit) = a ∧ PSat req es p :=
  (itemsSim_exists h henv hmem a).trans (F.iff henv hmem a)

/-- Items with their typings (`Level1.Inv`) are sane: each runs as its policy does. -/
theorem over_of_inv {envs : List TypeEnv} {L : List Item}
    (h : ∀ it ∈ L, mergedIn it.2.1 envs = .ok it.2.2) : Over (L.map (·.2.1)) envs L where
  bool p hp env he := by
    obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hp
    obtain ⟨tx, htx⟩ := Cedarc.Proof.Merged.mergedIn_typechecks (h it hit) env he
    exact typecheck_isBool htx
  typed it hit := ⟨List.mem_map.2 ⟨it, hit, rfl⟩, Cedarc.Proof.mergedIn_inv (h it hit)⟩
  cover p hp := by
    obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hp
    exact Or.inl ⟨it, hit, rfl⟩

theorem sane_of_inv {envs : List TypeEnv} {L : List Item}
    (h : ∀ it ∈ L, mergedIn it.2.1 envs = .ok it.2.2) : Sane bOps envs L :=
  over_sane (over_of_inv h)

/-- `Faithful` transfers along `ItemsSim .decision`, for new items with their typings. -/
theorem faithful_transfer {ps : Policies} {envs : List TypeEnv} {its its' : List Item}
    (F : Faithful bOps ps envs its) (h : ItemsSim .decision envs its its')
    (hi : (Level1 .decision).Inv envs its') : Faithful bOps ps envs its' where
  toSane := sane_of_inv hi
  iff henv hmem a := faithful_iff_transfer F h henv hmem a

/-- The leaf over the new items is sound, with the same `ps`. -/
theorem branchTree_ok_of_sim {ps : Policies} {envs : List TypeEnv} {its its' : List Item}
    {codeIn : List EntityUID → Item → Code}
    (F : Faithful bOps ps envs its) (h : ItemsSim .decision envs its its')
    (hi : (Level1 .decision).Inv envs its') :
    Sound bOps ps envs codeIn (branchTree bOps.pol bOps.allow bOps.stp envs its') :=
  branchTree_ok bOps (faithful_transfer F h hi)

/-- A step of level 1 on items of a faithful leaf keeps it faithful. -/
theorem faithful_step {ps : Policies} {envs : List TypeEnv} {its : List Item}
    (s : Step (Level1 .decision)) (F : Faithful bOps ps envs its)
    (hi : (Level1 .decision).Inv envs its) :
    Faithful bOps ps envs (s.run envs its) :=
  faithful_transfer F (s.sim envs its hi) (s.inv envs its hi)

/-! ### Level 0 and level 1 under `status`: the full path

`FullPath.codeOf_exec` reads, for the items `index 0 ps`, the target of the slot of each
(`FullPath.target`: the status of the policy at that position, `index_facts`), and three facts
of each item: `ItemOK`, `ItemSafe` and `hdrop`. The target transfers along `PolicySim .status`
with the position kept (`target_transfer`) and along `ItemsSim .status` (`item_target`).
The three facts are about the evaluation of the new policy and its typing, which `Sim` does
not see: `PolicySim` relates the status on a request, and `ItemOK` is about the value
(a value that is not a boolean has status `0`, as `false` does). They are given by the
invariant `mergedIn` of the new item (`item_facts_of_inv`). -/

/-- The target of the slot of an item, for a new policy that has the same status and the
    same position. -/
theorem target_transfer {envs : List TypeEnv} {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) (hmem : env ∈ envs)
    {ps : List (Policy × Merged.MTypedExpr)} {it it' : Item} (hit : it ∈ index 0 ps)
    (hpos : it'.1 = it.1) (hs : PolicySim .status envs it.2.1 it'.2.1) :
    FullPath.target req es ps it'.1 = stat it'.2.1.toExpr req es := by
  have h1 := (FullPath.index_facts (req := req) (es := es) hit).2
  have h2 : stat it'.2.1.toExpr req es = stat it.2.1.toExpr req es := hs.2.2.2 henv hmem
  rw [hpos, h1, h2]

/-- For the items `its'` that are `ItemsSim .status` to `index 0 ps`, each has the position
    and effect of an old item, and its slot has as target the status of its policy. -/
theorem item_target {envs : List TypeEnv} {ps : List (Policy × Merged.MTypedExpr)}
    {its' : List Item} (h : ItemsSim .status envs (index 0 ps) its')
    {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) (hmem : env ∈ envs) :
    ∀ it' ∈ its', ∃ it ∈ index 0 ps, it.1 = it'.1 ∧ it.2.1.effect = it'.2.1.effect ∧
      FullPath.target req es ps it'.1 = stat it'.2.1.toExpr req es := by
  intro it' hit'
  have hp := (h henv hmem).subset
  have hmem' : (it'.1, it'.2.1.effect, Obs.of .status it'.2.1 req es) ∈
      obsItems .status req es (index 0 ps) :=
    hp (List.mem_map.2 ⟨it', hit', rfl⟩)
  obtain ⟨it, hit, he⟩ := List.mem_map.1 hmem'
  simp only [Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he
  refine ⟨it, hit, h1, h2, ?_⟩
  have := (FullPath.index_facts (req := req) (es := es) hit).2
  rw [← h1, this]
  exact h3

/-! ### The decision program through the fixed sequences

`Steps.decisionCode` runs the level 0 sequence on each policy, builds the items, runs the
level 1 sequence on them and builds the tree. The leaf theorems need `Over`, which is false
of the items of the sequence for the policies given (a dropped item has no policy in the leaf,
and a rewritten policy is not the one given). They are applied to the policies of the items
themselves (`over_of_inv`), and the result is moved to the policies given by the statement
that the same permits and forbids are satisfied (`CedarSat`). -/

theorem forall₂_exists_left {R : Policy → Policy → Prop} :
    ∀ {ps qs : Policies}, List.Forall₂ R ps qs → ∀ {q}, q ∈ qs → ∃ p ∈ ps, R p q
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab hr, q, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨p, hp, hpq⟩ := forall₂_exists_left hr h'
      exact ⟨p, List.mem_cons_of_mem _ hp, hpq⟩

theorem forall₂_exists_right {R : Policy → Policy → Prop} :
    ∀ {ps qs : Policies}, List.Forall₂ R ps qs → ∀ {p}, p ∈ ps → ∃ q ∈ qs, R p q
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab hr, p, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨q, hq, hpq⟩ := forall₂_exists_right hr h'
      exact ⟨q, List.mem_cons_of_mem _ hq, hpq⟩

/-- Policies that are `PolicySim .decision` to each other satisfy the same permits and
    forbids on the requests of the environments. -/
theorem cedarSat_sim {envs : List TypeEnv} {ps qs : Policies}
    (h : List.Forall₂ (PolicySim .decision envs) ps qs) {req : Request} {es : Entities}
    {env : TypeEnv} (henv : InstanceOfWellFormedEnvironment req es env) (hmem : env ∈ envs)
    (a : Bool) : CedarSat req es qs a ↔ CedarSat req es ps a := by
  have key : ∀ p q, PolicySim .decision envs p q → (q.effect == .permit) = (p.effect == .permit) ∧
      (PSat req es q ↔ PSat req es p) := fun p q hs =>
    ⟨by rw [hs.2.1], by rw [← obs_decision_iff, ← obs_decision_iff, hs.2.2.2 henv hmem]⟩
  constructor
  · rintro ⟨q, hq, ha, hs⟩
    obtain ⟨p, hp, hpq⟩ := forall₂_exists_left h hq
    exact ⟨p, hp, by rw [(key p q hpq).1] at ha; exact ha, (key p q hpq).2.1 hs⟩
  · rintro ⟨p, hp, ha, hs⟩
    obtain ⟨q, hq, hpq⟩ := forall₂_exists_right h hp
    exact ⟨q, hq, by rw [(key p q hpq).1]; exact ha, (key p q hpq).2.2 hs⟩

/-- Policy sets with the same permits and forbids satisfied have the same decision. -/
theorem decision_eq_of_sat {ps ps' : Policies} {req : Request} {es : Entities}
    (h : ∀ a, CedarSat req es ps' a ↔ CedarSat req es ps a) :
    (isAuthorized req es ps').decision = (isAuthorized req es ps).decision := by
  have e : (isAuthorized req es ps').decision = .allow ↔ (isAuthorized req es ps).decision = .allow := by
    rw [allow_iff_sat, allow_iff_sat, h true, h false]
  cases h1 : (isAuthorized req es ps').decision <;> cases h2 : (isAuthorized req es ps).decision <;>
    simp_all

/-- `BranchOK` moves to policies that satisfy the same permits and forbids. -/
theorem branchOK_congr {envs : List TypeEnv} {ps ps' : Policies} {c : Code}
    (h : ∀ {req es env}, InstanceOfWellFormedEnvironment req es env → env ∈ envs →
      ∀ a, CedarSat req es ps' a ↔ CedarSat req es ps a)
    (hb : BranchOK envs ps' c) : BranchOK envs ps c :=
  ⟨fun {req es env} henv hmem => by
    rw [hb.1 henv hmem, decision_eq_of_sat (h henv hmem)], hb.2.1, hb.2.2⟩

/-- The code of the dispatch tree of items with their typings (`Level1.Inv`) that satisfy the same
    permits and forbids as `ps` is a branch over `envs` for `ps`. -/
theorem lowerItems_ok {envs : List TypeEnv} {ps : Policies} {its : List Item}
    (hI : ∀ it ∈ its, mergedIn it.2.1 envs = .ok it.2.2)
    (hS : ∀ {req es env}, InstanceOfWellFormedEnvironment req es env → env ∈ envs →
      ∀ a, CedarSat req es (its.map (·.2.1)) a ↔ CedarSat req es ps a) :
    BranchOK envs ps (lowerItems envs its) :=
  branchOK_congr hS (decisionTree_ok (over_of_inv hI)).2

/-- The decision code of items with their typings (`Level1.Inv`) that satisfy the same permits
    and forbids as `ps` is a branch over `envs` for `ps`. -/
theorem codeOfItems_ok {envs : List TypeEnv} {ps : Policies} {its : List Item}
    (hI : ∀ it ∈ its, mergedIn it.2.1 envs = .ok it.2.2)
    (hS : ∀ {req es env}, InstanceOfWellFormedEnvironment req es env → env ∈ envs →
      ∀ a, CedarSat req es (its.map (·.2.1)) a ↔ CedarSat req es ps a) :
    BranchOK envs ps (codeOfItems envs its) :=
  branchOK_step mergeActionStep _ (lowerItems_ok hI hS)

/-- The decision code of the fixed sequences, on policies with their merged typings, is a branch
    over `envs` for the policies given. -/
theorem decisionCode_ok {envs : List TypeEnv} {ps : Policies} {ms : List Merged.MTypedExpr}
    (hF : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    BranchOK envs ps (Steps.decisionCode envs ps ms) := by
  obtain ⟨h1, h2, h3⟩ := policiesAll_inv decisionPolicySteps
    (fun envs a => (congrFun (congrFun decisionPolicySteps_run envs) a).symm) hF
  unfold Steps.decisionCode
  rw [h3]
  generalize (Steps.policiesAll Steps.decisionPolicy envs ps ms).map Prod.fst = qs at h1 h2 ⊢
  generalize (Steps.policiesAll Steps.decisionPolicy envs ps ms).map Prod.snd = ms' at h2 ⊢
  have hov := over_index h2
  have hIn : ∀ it ∈ index 0 (qs.zip ms'), mergedIn it.2.1 envs = .ok it.2.2 := by
    intro it hit
    obtain ⟨i, hi, -⟩ := mem_index.1 hit
    exact zip_forall₂_mem h2 (List.mem_of_getElem? hi)
  obtain ⟨hsim, hinv⟩ := decisionItemSteps_sim envs _ hIn
  refine branchOK_step decisionCodeSteps _ (lowerItems_ok hinv ?_)
  intro req es env henv hmem a
  rw [← cedarSat_sim h1 henv hmem a]
  have hf := over_faithful hov
  have e1 := hf.iff henv hmem a
  have e2 := itemsSim_exists hsim henv hmem a
  constructor
  · rintro ⟨q, hq, ha, hs⟩
    obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hq
    exact e1.1 (e2.1 ⟨it, hit, ha, hs⟩)
  · intro hc
    obtain ⟨it, hit, ha, hs⟩ := e2.2 (e1.2 hc)
    exact ⟨it.2.1, List.mem_map.2 ⟨it, hit, rfl⟩, ha, hs⟩

end Cedarc.OptPasses
