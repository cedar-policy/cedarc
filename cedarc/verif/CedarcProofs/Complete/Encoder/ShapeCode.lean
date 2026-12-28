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
import CedarcProofs.Complete.Encoder.ShapeAsm

/-!
# Structured code of the Lean compiler without a `uidIn` on the context

The structured code that the Lean compiler builds has no `uidIn` on the context (`Code.noCtx`): the
full code (`fullCode_noCtx`), the decision code (`decisionCode_noCtx`) and the decision code of a
template block or of the forbids program (`decisionCodeOf_noCtx`). A `uidIn` comes from the dispatch
on classes of actions (`dispatchIn`, `mergeAction`), on `.action`, or from a `uid` node of a
dispatch tree (`uidChain`), whose variable is one of `pinVars`, the principal and the resource
(`indexTree`); the other tree functions copy the variables of `uid` nodes.
-/

namespace CedarcProofs
open Cedar.Spec Cedar.Validation Cedarc.IR Cedarc.Pass

/-! ### Structured code -/

theorem seqs_noCtx : ∀ cs : List Code, (∀ c ∈ cs, Code.noCtx c = true) → Code.noCtx (seqs cs) = true
  | [], _ => rfl
  | c :: cs, h => by
    simp only [seqs, Code.noCtx, h c (by simp), seqs_noCtx cs (fun x hx => h x (by simp [hx])),
      Bool.and_self]

theorem dispatchIn_noCtx :
    ∀ bs : List (List EntityUID × Code), (∀ b ∈ bs, Code.noCtx b.2 = true) →
      Code.noCtx (dispatchIn bs) = true
  | [], _ => rfl
  | [(u, c)], h => h (u, c) (by simp)
  | (us, c) :: b :: rest, h => by
    simp only [dispatchIn, Code.noCtx, h (us, c) (by simp),
      dispatchIn_noCtx (b :: rest) (fun x hx => h x (by simp [hx]))]
    decide

theorem typeChain_noCtx (v : Var) :
    ∀ bs : List (EntityType × Code), (∀ b ∈ bs, Code.noCtx b.2 = true) →
      Code.noCtx (typeChain v bs) = true
  | [], _ => rfl
  | [(u, c)], h => h (u, c) (by simp)
  | (t, c) :: b :: rest, h => by
    simp only [typeChain, Code.noCtx, h (t, c) (by simp),
      typeChain_noCtx v (b :: rest) (fun x hx => h x (by simp [hx])), Bool.and_self]

theorem uidChain_noCtx {v : Var} (hv : v ≠ .context) :
    ∀ gs : List (EntityUID × Code), (∀ g ∈ gs, Code.noCtx g.2 = true) →
      Code.noCtx (uidChain v gs) = true
  | [], _ => rfl
  | (u, c) :: rest, h => by
    simp only [uidChain, Code.noCtx, h (u, c) (by simp),
      uidChain_noCtx hv rest (fun x hx => h x (by simp [hx])), Bool.and_true, hv, ne_eq,
      not_false_eq_true, decide_true]

/-! ### Dispatch trees -/

mutual
/-- Checks that no `uid` node of a dispatch tree is on the context. -/
def treeOk {α : Type} : Cedarc.Pass.Tree α → Bool
  | .leaf _ _ => true
  | .action cs => classesOk cs
  | .typeIs _ cs => casesOk cs
  | .uid v gs rest => decide (v ≠ .context) && groupsOk gs && treeOk rest
  | .seq a b => treeOk a && treeOk b
  | .halt => true

/-- `treeOk` on the classes of an `action` node. -/
def classesOk {α : Type} : List (List EntityUID × Cedarc.Pass.Tree α) → Bool
  | [] => true
  | (_, t) :: cs => treeOk t && classesOk cs

/-- `treeOk` on the cases of a `typeIs` node. -/
def casesOk {α : Type} : List (EntityType × Cedarc.Pass.Tree α) → Bool
  | [] => true
  | (_, t) :: cs => treeOk t && casesOk cs

/-- `treeOk` on the groups of a `uid` node. -/
def groupsOk {α : Type} : List (EntityUID × Cedarc.Pass.Tree α) → Bool
  | [] => true
  | (_, t) :: gs => treeOk t && groupsOk gs
end

theorem classesOk_eq {α : Type} :
    ∀ cs : List (List EntityUID × Cedarc.Pass.Tree α), classesOk cs = cs.all (fun c => treeOk c.2)
  | [] => rfl
  | (_, t) :: cs => by simp only [classesOk, List.all_cons, classesOk_eq cs]

theorem casesOk_eq {α : Type} :
    ∀ cs : List (EntityType × Cedarc.Pass.Tree α), casesOk cs = cs.all (fun c => treeOk c.2)
  | [] => rfl
  | (_, t) :: cs => by simp only [casesOk, List.all_cons, casesOk_eq cs]

theorem groupsOk_eq {α : Type} :
    ∀ gs : List (EntityUID × Cedarc.Pass.Tree α), groupsOk gs = gs.all (fun c => treeOk c.2)
  | [] => rfl
  | (_, t) :: gs => by simp only [groupsOk, List.all_cons, groupsOk_eq gs]

mutual
theorem lowerTree_noCtx {α : Type} {codeIn : List EntityUID → α → Code} {code : α → Code}
    (hi : ∀ us x, Code.noCtx (codeIn us x) = true) (hc : ∀ x, Code.noCtx (code x) = true) :
    ∀ t : Cedarc.Pass.Tree α, treeOk t = true → Code.noCtx (lowerTree codeIn code t) = true
  | .leaf _ items, _ => by
    rw [lowerTree]
    exact seqs_noCtx _ (fun c hc' => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc'
      exact hc x)
  | .action cs, h => by
    rw [lowerTree]
    simp only [treeOk] at h
    exact dispatchIn_noCtx _ (lowerClasses_noCtx hi cs h)
  | .typeIs v cs, h => by
    rw [lowerTree]
    simp only [treeOk] at h
    exact typeChain_noCtx v _ (lowerCases_noCtx hi hc cs h)
  | .uid v gs rest, h => by
    rw [lowerTree]
    simp only [treeOk, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Code.noCtx, lowerTree_noCtx hi hc rest h.2,
      uidChain_noCtx h.1.1 _ (lowerGroups_noCtx hi hc gs h.1.2), Bool.and_self]
  | .seq a b, h => by
    rw [lowerTree]
    simp only [treeOk, Bool.and_eq_true] at h
    simp only [Code.noCtx, lowerTree_noCtx hi hc a h.1, lowerTree_noCtx hi hc b h.2,
      Bool.and_self]
  | .halt, _ => by rw [lowerTree]; rfl

theorem lowerClasses_noCtx {α : Type} {codeIn : List EntityUID → α → Code}
    (hi : ∀ us x, Code.noCtx (codeIn us x) = true) :
    ∀ cs : List (List EntityUID × Cedarc.Pass.Tree α), classesOk cs = true →
      ∀ b ∈ lowerClasses codeIn cs, Code.noCtx b.2 = true
  | [], _, b, hb => by simp [lowerClasses] at hb
  | (us, t) :: cs, h, b, hb => by
    simp only [classesOk, Bool.and_eq_true] at h
    rw [lowerClasses] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact lowerTree_noCtx hi (hi us) t h.1
    · exact lowerClasses_noCtx hi cs h.2 b hb

theorem lowerCases_noCtx {α : Type} {codeIn : List EntityUID → α → Code} {code : α → Code}
    (hi : ∀ us x, Code.noCtx (codeIn us x) = true) (hc : ∀ x, Code.noCtx (code x) = true) :
    ∀ cs : List (EntityType × Cedarc.Pass.Tree α), casesOk cs = true →
      ∀ b ∈ lowerCases codeIn code cs, Code.noCtx b.2 = true
  | [], _, b, hb => by simp [lowerCases] at hb
  | (ty, t) :: cs, h, b, hb => by
    simp only [casesOk, Bool.and_eq_true] at h
    rw [lowerCases] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact lowerTree_noCtx hi hc t h.1
    · exact lowerCases_noCtx hi hc cs h.2 b hb

theorem lowerGroups_noCtx {α : Type} {codeIn : List EntityUID → α → Code} {code : α → Code}
    (hi : ∀ us x, Code.noCtx (codeIn us x) = true) (hc : ∀ x, Code.noCtx (code x) = true) :
    ∀ gs : List (EntityUID × Cedarc.Pass.Tree α), groupsOk gs = true →
      ∀ b ∈ lowerGroups codeIn code gs, Code.noCtx b.2 = true
  | [], _, b, hb => by simp [lowerGroups] at hb
  | (u, t) :: gs, h, b, hb => by
    simp only [groupsOk, Bool.and_eq_true] at h
    rw [lowerGroups] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact lowerTree_noCtx hi hc t h.1
    · exact lowerGroups_noCtx hi hc gs h.2 b hb
end

theorem indexTree_ok {α : Type} (pol : α → Policy) (envs : List TypeEnv) :
    ∀ (vs : List Var), (∀ v ∈ vs, v ≠ .context) → ∀ L : List α, treeOk (indexTree pol envs vs L) = true
  | [], _, L => by rw [indexTree]; rfl
  | v :: vs, hv, L => by
    rw [indexTree]
    have ih := indexTree_ok pol envs vs (fun x hx => hv x (by simp [hx]))
    split
    · simp only [treeOk, groupsOk_eq, List.all_map, Bool.and_eq_true, decide_eq_true_eq, ih,
        and_true]
      exact ⟨hv v (by simp), by simp [Function.comp_def, treeOk]⟩
    · exact ih _

theorem pinVars_ok : ∀ v ∈ pinVars, v ≠ .context := by decide

theorem splitTree_ok {α : Type} {base : List TypeEnv → List α → Cedarc.Pass.Tree α}
    (hb : ∀ envs L, treeOk (base envs L) = true) (refine : List Bool → List TypeEnv → α → Option α)
    (pays : List α → List ((EntityType × List TypeEnv) × List (Option α)) → Bool) :
    ∀ (vs : List Var) (envs : List TypeEnv) (L : List α),
      treeOk (splitTree base refine pays vs envs L) = true
  | [], envs, L => by rw [splitTree]; exact hb envs L
  | v :: vs, envs, L => by
    rw [splitTree]
    have ih := splitTree_ok hb refine pays vs
    split
    · exact ih _ _
    · dsimp only
      split
      · simp only [treeOk, casesOk_eq, List.all_map, List.all_eq_true]
        intro x _
        exact ih _ _
      · exact ih _ _

theorem dropEmptyLeaf_ok {α : Type} {t : Cedarc.Pass.Tree α} (h : treeOk t = true) :
    treeOk (dropEmptyLeaf t) = true := by
  unfold dropEmptyLeaf
  split
  · simp only [treeOk, Bool.and_eq_true] at h; exact h.2
  · simp only [treeOk, Bool.and_eq_true] at h; exact h.1
  · exact h

mutual
theorem dropEmpty_ok {α : Type} : ∀ t : Cedarc.Pass.Tree α, treeOk t = true → treeOk (dropEmpty t) = true
  | .leaf _ _, _ => by rw [dropEmpty]; rfl
  | .action cs, h => by
    rw [dropEmpty]; simp only [treeOk] at h ⊢; exact dropEmptyClasses_ok cs h
  | .typeIs v cs, h => by
    rw [dropEmpty]; simp only [treeOk] at h ⊢; exact dropEmptyCases_ok cs h
  | .uid v gs rest, h => by
    rw [dropEmpty]
    simp only [treeOk, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, dropEmptyGroups_ok gs h.1.2⟩, dropEmpty_ok rest h.2⟩
  | .seq a b, h => by
    rw [dropEmpty]
    simp only [treeOk, Bool.and_eq_true] at h
    apply dropEmptyLeaf_ok
    simp only [treeOk, dropEmpty_ok a h.1, dropEmpty_ok b h.2, Bool.and_self]
  | .halt, _ => by rw [dropEmpty]; rfl

theorem dropEmptyClasses_ok {α : Type} :
    ∀ cs : List (List EntityUID × Cedarc.Pass.Tree α), classesOk cs = true → classesOk (dropEmptyClasses cs) = true
  | [], _ => by rw [dropEmptyClasses]; rfl
  | (us, t) :: cs, h => by
    rw [dropEmptyClasses]
    simp only [classesOk, Bool.and_eq_true] at h ⊢
    exact ⟨dropEmpty_ok t h.1, dropEmptyClasses_ok cs h.2⟩

theorem dropEmptyCases_ok {α : Type} :
    ∀ cs : List (EntityType × Cedarc.Pass.Tree α), casesOk cs = true → casesOk (dropEmptyCases cs) = true
  | [], _ => by rw [dropEmptyCases]; rfl
  | (ty, t) :: cs, h => by
    rw [dropEmptyCases]
    simp only [casesOk, Bool.and_eq_true] at h ⊢
    exact ⟨dropEmpty_ok t h.1, dropEmptyCases_ok cs h.2⟩

theorem dropEmptyGroups_ok {α : Type} :
    ∀ gs : List (EntityUID × Cedarc.Pass.Tree α), groupsOk gs = true → groupsOk (dropEmptyGroups gs) = true
  | [], _ => by rw [dropEmptyGroups]; rfl
  | (u, t) :: gs, h => by
    rw [dropEmptyGroups]
    simp only [groupsOk, Bool.and_eq_true] at h ⊢
    exact ⟨dropEmpty_ok t h.1, dropEmptyGroups_ok gs h.2⟩
end

mutual
theorem mapLeaves_ok {α : Type} (f : List TypeEnv → List α → List α) :
    ∀ t : Cedarc.Pass.Tree α, treeOk t = true → treeOk (mapLeaves f t) = true
  | .leaf _ _, _ => by rw [mapLeaves]; rfl
  | .action cs, h => by
    rw [mapLeaves]; simp only [treeOk] at h ⊢; exact mapClasses_ok f cs h
  | .typeIs v cs, h => by
    rw [mapLeaves]; simp only [treeOk] at h ⊢; exact mapCases_ok f cs h
  | .uid v gs rest, h => by
    rw [mapLeaves]
    simp only [treeOk, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, mapGroups_ok f gs h.1.2⟩, mapLeaves_ok f rest h.2⟩
  | .seq a b, h => by
    rw [mapLeaves]
    simp only [treeOk, Bool.and_eq_true] at h ⊢
    exact ⟨mapLeaves_ok f a h.1, mapLeaves_ok f b h.2⟩
  | .halt, _ => by rw [mapLeaves]; rfl

theorem mapClasses_ok {α : Type} (f : List TypeEnv → List α → List α) :
    ∀ cs : List (List EntityUID × Cedarc.Pass.Tree α), classesOk cs = true → classesOk (mapClasses f cs) = true
  | [], _ => by rw [mapClasses]; rfl
  | (us, t) :: cs, h => by
    rw [mapClasses]
    simp only [classesOk, Bool.and_eq_true] at h ⊢
    exact ⟨mapLeaves_ok f t h.1, mapClasses_ok f cs h.2⟩

theorem mapCases_ok {α : Type} (f : List TypeEnv → List α → List α) :
    ∀ cs : List (EntityType × Cedarc.Pass.Tree α), casesOk cs = true → casesOk (mapCases f cs) = true
  | [], _ => by rw [mapCases]; rfl
  | (ty, t) :: cs, h => by
    rw [mapCases]
    simp only [casesOk, Bool.and_eq_true] at h ⊢
    exact ⟨mapLeaves_ok f t h.1, mapCases_ok f cs h.2⟩

theorem mapGroups_ok {α : Type} (f : List TypeEnv → List α → List α) :
    ∀ gs : List (EntityUID × Cedarc.Pass.Tree α), groupsOk gs = true → groupsOk (mapGroups f gs) = true
  | [], _ => by rw [mapGroups]; rfl
  | (u, t) :: gs, h => by
    rw [mapGroups]
    simp only [groupsOk, Bool.and_eq_true] at h ⊢
    exact ⟨mapLeaves_ok f t h.1, mapGroups_ok f gs h.2⟩
end

theorem phaseTree_ok {α : Type} (pol : α → Policy) (envs : List TypeEnv) (L : List α) :
    treeOk (phaseTree pol envs pinVars L) = true :=
  dropEmpty_ok _ (indexTree_ok pol envs pinVars pinVars_ok L)

/-! ### Blocks -/

theorem peel_noCtx {tail : Cedarc.Merged.MTypedExpr → Code} (ht : ∀ m, Code.noCtx (tail m) = true) :
    ∀ m, Code.noCtx (peel tail m) = true
  | .and ml mr _ => by
    rw [peel]
    split
    · exact peel_noCtx ht mr
    · split
      · simp only [Code.noCtx]; exact peel_noCtx ht mr
      · exact ht _
  | .lit _ _ | .var _ _ | .ite _ _ _ _ | .or _ _ _ | .unaryApp _ _ _ | .binaryApp _ _ _ _
  | .getAttr _ _ _ | .hasAttr _ _ _ | .extHasAttr _ _ _ _ | .set _ _ | .record _ _
  | .call _ _ _ => by rw [peel] <;> first | exact ht _ | simp_all

theorem block_noCtx (decided : Bool) (it : Item) (m : Cedarc.Merged.MTypedExpr) :
    Code.noCtx (block decided it m) = true := by
  unfold block
  split
  · exact peel_noCtx (fun _ => rfl) m
  · rfl

theorem fullBlock_noCtx (it : Item) : Code.noCtx (fullBlock it) = true := block_noCtx _ _ _

theorem classBlock_noCtx (envs : List TypeEnv) (us : List EntityUID) (it : Item) :
    Code.noCtx (classBlock envs us it) = true := by
  unfold classBlock
  split
  · exact block_noCtx _ _ _
  · exact fullBlock_noCtx it

theorem stop_noCtx (allow : Bool) : Code.noCtx (Cedarc.DecisionPath.stop allow) = true := by
  unfold Cedarc.DecisionPath.stop; split <;> rfl

theorem decisionBlock_noCtx (it : Item) : Code.noCtx (Cedarc.DecisionPath.block it) = true := by
  unfold Cedarc.DecisionPath.block
  split
  · exact stop_noCtx _
  · split
    · simp only [Code.noCtx, stop_noCtx, Bool.and_self]
    · exact peel_noCtx (fun m => by
        simp only [Cedarc.DecisionPath.handledStop, Code.noCtx, stop_noCtx, Bool.and_self]) _

/-! ### Merging the classes of actions -/

theorem chainOf_noCtx : ∀ c : Code, Code.noCtx c = true →
    (∀ b ∈ (chainOf c).1, Code.noCtx b.2 = true) ∧ Code.noCtx (chainOf c).2 = true := by
  intro c
  induction c with
  | uidIn v us t e iht ihe =>
    intro h
    cases v
    case action =>
      simp only [Code.noCtx, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := ihe h.2
      simp only [chainOf, List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨h.1.2, h1⟩, h2⟩
    all_goals exact ⟨by simp [chainOf], by simpa [chainOf] using h⟩
  | _ => intro h; exact ⟨by simp [chainOf], by simpa [chainOf] using h⟩

theorem chainBuild_noCtx : ∀ (bs : List (List EntityUID × Code)) (f : Code),
    (∀ b ∈ bs, Code.noCtx b.2 = true) → Code.noCtx f = true → Code.noCtx (chainBuild bs f) = true
  | [], f, _, hf => by rw [chainBuild]; exact hf
  | (us, c) :: bs, f, h, hf => by
    rw [chainBuild]
    simp only [Code.noCtx, h (us, c) (by simp),
      chainBuild_noCtx bs f (fun x hx => h x (by simp [hx])) hf]
    decide

theorem mergeEq_noCtx : ∀ (bs : List (List EntityUID × Code)),
    (∀ b ∈ bs, Code.noCtx b.2 = true) → ∀ b ∈ mergeEq bs, Code.noCtx b.2 = true
  | [], _, b, hb => by simp [mergeEq] at hb
  | (us, c) :: rest, h, b, hb => by
    rw [mergeEq] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h (us, c) (by simp)
    · exact mergeEq_noCtx _ (fun x hx => h x (by simp [(List.mem_filter.1 hx).1])) b hb
termination_by bs => bs.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem mergeChain_noCtx {c : Code} (h : Code.noCtx c = true) : Code.noCtx (mergeChain c) = true := by
  unfold mergeChain
  split
  · obtain ⟨h1, h2⟩ := chainOf_noCtx c h
    exact chainBuild_noCtx _ _ (mergeEq_noCtx _ (fun x hx => h1 x (List.mem_filter.1 hx).1)) h2
  · exact h

theorem mergeAction_noCtx : ∀ c : Code, Code.noCtx c = true → Code.noCtx (mergeAction c) = true := by
  intro c
  induction c with
  | seq a b iha ihb =>
    intro h
    simp only [Code.noCtx, Bool.and_eq_true] at h
    simp only [mergeAction, Code.noCtx, iha h.1, ihb h.2, Bool.and_self]
  | uidIn v us t e =>
    intro h
    cases v
    case action => exact mergeChain_noCtx h
    all_goals simpa [mergeAction] using h
  | _ => intro h; simpa [mergeAction] using h

/-! ### The code of the full and the decision programs -/

theorem fullTree_ok (envs : List TypeEnv) (mode : Cedarc.FullPath.Mode) (items : List Item) :
    treeOk (Cedarc.FullPath.fullTree envs mode items) = true := by
  unfold Cedarc.FullPath.fullTree
  split
  · rfl
  · simp only [treeOk, indexTree_ok _ envs pinVars pinVars_ok, Bool.and_true]
    unfold Cedarc.FullPath.dispatchTree
    split
    · rfl
    · simp only [treeOk, classesOk_eq, List.all_map, List.all_eq_true]
      intro us _
      exact splitTree_ok (fun envs L => indexTree_ok _ envs pinVars pinVars_ok L) _ _ _ _ _

/-- The code of the full program has no `uidIn` on the context. -/
theorem fullCodeOf_noCtx (envs : List TypeEnv) (mode : Cedarc.FullPath.Mode)
    (ps : List (Policy × Cedarc.Merged.MTypedExpr)) :
    Code.noCtx (Cedarc.FullPath.codeOf envs mode ps) = true := by
  simp only [Cedarc.FullPath.codeOf, Cedarc.FullPath.arrange, Code.noCtx, Bool.and_true]
  exact lowerTree_noCtx (classBlock_noCtx envs) fullBlock_noCtx _
    (mapLeaves_ok _ _ (fullTree_ok envs mode _))

theorem fullCode_noCtx (envs : List TypeEnv) (mode : Cedarc.FullPath.Mode) (ps : Policies)
    (ms : List Cedarc.Merged.MTypedExpr) :
    Code.noCtx (Cedarc.Steps.fullCode envs mode ps ms) = true :=
  fullCodeOf_noCtx envs mode _

theorem decisionTree_ok (envs : List TypeEnv) (all : List Item) :
    treeOk (Cedarc.DecisionPath.decisionTree envs all) = true := by
  have hbr : ∀ envs L, treeOk (Cedarc.DecisionPath.branchTree (fun it : Item => it.2.1)
      Cedarc.DecisionPath.allowOf Cedarc.DecisionPath.stops envs L) = true := by
    intro envs L
    simp only [Cedarc.DecisionPath.branchTree, treeOk, phaseTree_ok, Bool.and_self]
  unfold Cedarc.DecisionPath.decisionTree
  dsimp only
  split
  · simp only [treeOk, classesOk_eq, List.all_map, List.all_eq_true]
    intro g _
    exact splitTree_ok (fun envs L => hbr envs _) _ _ _ _ _
  · unfold Cedarc.DecisionPath.factoredTree
    simp only [treeOk, phaseTree_ok, classesOk_eq, List.all_map, List.all_eq_true, Bool.and_true,
      Bool.true_and]
    intro g _
    exact splitTree_ok (fun envs L => by
      simp only [Cedarc.DecisionPath.branchFall, treeOk, phaseTree_ok, Bool.and_self]) _ _ _ _ _

theorem lowerItems_noCtx (envs : List TypeEnv) (its : List Item) :
    Code.noCtx (Cedarc.DecisionPath.lowerItems envs its) = true :=
  lowerTree_noCtx (fun _ => decisionBlock_noCtx) decisionBlock_noCtx _ (decisionTree_ok envs its)

theorem decisionCode_noCtx (envs : List TypeEnv) (ps : Policies) (ms : List Cedarc.Merged.MTypedExpr) :
    Code.noCtx (Cedarc.Steps.decisionCode envs ps ms) = true :=
  mergeAction_noCtx _ (lowerItems_noCtx envs _)

/-- The decision code of a list of policies with their typings (a template block or the
    forbids program) has no `uidIn` on the context. -/
theorem decisionCodeOf_noCtx (envs : List TypeEnv) (pm : List (Policy × Cedarc.Merged.MTypedExpr)) :
    Code.noCtx (Cedarc.DecisionPath.codeOf envs pm) = true :=
  mergeAction_noCtx _ (lowerItems_noCtx envs _)

end CedarcProofs
