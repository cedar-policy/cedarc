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
import CedarcProofs.Size.Defs
import CedarcSpec.Thm.Pass.Size

/-!
# Sizes of the code of the decision path: the instruction bound

We bound `IR.bound` of the four codes of the decision path by the sizes of the policies: the
block of an item (`DecisionPath.block`), the code of `Steps.decisionCode` (the decision program
of a policy set), the code of the decision block of a template (`DecisionPath.codeOf envs [pm]`)
and the code of the forbids program (`DecisionPath.codeOf envs (forbidsAsPermits ps ms)`). The
bounds follow `DecisionPath.codeOfItems_bound` of the spec: each environment of `envs` has a
branch, which has every policy at most once.

The second section defines the property `CodeOK` of every node of IR code and derives from it the
bounds on `exprMax` and `codeAtomMax`.
-/

open Cedar.Spec Cedar.Validation
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler Cedarc.Merged

namespace CedarcProofs.SzD

/-- For all lists of policies `ps` and `qs` such that each policy of `qs` is related by
    `PolicySim o envs` to the policy of `ps` at its position, `dsize qs` is at most `dsize ps`. -/
theorem dsize_le_sim {o : OptPasses.Obs} {envs : List TypeEnv} {ps qs : Policies}
    (h : List.Forall₂ (OptPasses.PolicySim o envs) ps qs) : dsize qs ≤ dsize ps := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hpq _ ih =>
    simp only [dsize, List.map_cons, List.sum_cons] at ih ⊢
    have := hpq.2.2.1
    omega

/-- For all environments `envs`, policies `ps` and typings `ms` such that `mergedIn p envs`
    returns the typing at the position of each policy `p`, the code `Steps.decisionCode envs ps
    ms` has `IR.bound` at most `envs.length * (dsize ps + 11) + 1`.

    The proof is that of `compilePolicySet_decision_size` of the spec, without the assembler. -/
theorem decisionCode_bound_le {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    bound (Steps.decisionCode envs ps ms) ≤ envs.length * (dsize ps + 11) + 1 := by
  obtain ⟨h1, h2, h3⟩ := OptPasses.policiesAll_inv OptPasses.decisionPolicySteps
    (fun envs a => (congrFun (congrFun OptPasses.decisionPolicySteps_run envs) a).symm) hT
  have e : Steps.decisionCode envs ps ms = DecisionPath.codeOfItems envs
      (Steps.decisionItems envs (index 0 (Steps.policiesAll Steps.decisionPolicy envs ps ms))) := rfl
  rw [e, h3]
  generalize (Steps.policiesAll Steps.decisionPolicy envs ps ms).map Prod.fst = qs at h1 h2
  generalize (Steps.policiesAll Steps.decisionPolicy envs ps ms).map Prod.snd = ms' at h1 h2
  have hsub : (Steps.decisionItems envs (index 0 (qs.zip ms'))).Sublist (index 0 (qs.zip ms')) :=
    OptPasses.dropDom_sublist _ _
  have hsum := sublist_sum_le (fun it : Item => 5 * mnodes it.2.2 + 12) hsub
  have hdq := dsize_le_sim h1
  exact DecisionPath.codeOfItems_bound
    (Nat.le_trans (Nat.le_trans hsum (Nat.le_of_eq (zip_dsize h2))) hdq)

/-- For every policy `p`, environments `envs` and typing `m` such that `mergedIn p envs` returns
    `m`, the code `DecisionPath.codeOf envs [Normalize.normMerged p m]` of the decision block of
    a template has `IR.bound` at most `envs.length * (5 * exprNodes p.toExpr + 23) + 1`. -/
theorem blockCode_bound_le {p : Policy} {envs : List TypeEnv} {m : MTypedExpr}
    (hm : mergedIn p envs = .ok m) :
    bound (DecisionPath.codeOf envs [Normalize.normMerged p m]) ≤
      envs.length * (5 * exprNodes p.toExpr + 23) + 1 := by
  obtain ⟨hN, hq⟩ := Proof.normMerged_inv hm
  have e : [Normalize.normMerged p m] =
      [(Normalize.normMerged p m).1].zip [(Normalize.normMerged p m).2] := rfl
  rw [e]
  have h := DecisionPath.codeOf_bound (envs := envs) (.cons hq .nil)
  have hn := hN.nodes
  simp only [dsize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [hn] at h
  exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)

end CedarcProofs.SzD

/-!
## Properties of every node of IR code

We define `CodeOK P U T c`: every expression of an `expr` or `guard` node of the IR code `c`
satisfies `P`, the list of uids of every `uidIn v` node satisfies `U v` (and `[u]` satisfies
`U .action` for every `actionEq u` node), and every entity type of a `typeIs` node satisfies
`T`. The property is kept by the constructions of the decision
path (`seqs`, `dispatchIn`, `typeChain`, `uidChain`) and by `mergeAction`, and holds of the block
of an item (`DecisionPath.block`) when `P` holds of its typing and of the conjuncts of every
`&&` node below it. From `CodeOK` we get the bounds on `exprMax` and `codeAtomMax`.
-/

open Cedar.Spec Cedar.Validation
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler Cedarc.Merged

namespace CedarcProofs.SzD
open CedarcProofs

/-- States that every expression of an `expr` or `guard` node of `c` satisfies `P`, the list
    `[u]` of every `actionEq u` node satisfies `U .action`, the list of uids of every `uidIn v`
    node satisfies `U v`, and every entity type of a `typeIs` node satisfies `T`. -/
def CodeOK (P : MTypedExpr → Prop) (U : Var → List EntityUID → Prop) (T : EntityType → Prop) :
    Code → Prop
  | .expr m => P m
  | .actionEq u => U .action [u]
  | .uidIn v us t e => U v us ∧ CodeOK P U T t ∧ CodeOK P U T e
  | .typeIs _ ety t e => T ety ∧ CodeOK P U T t ∧ CodeOK P U T e
  | .cond t e | .seq t e | .handle t e => CodeOK P U T t ∧ CodeOK P U T e
  | .guard m t => P m ∧ CodeOK P U T t
  | .lit _ | .pick _ | .setRes _ | .setErr _ | .halt | .skip => True

section
variable {P : MTypedExpr → Prop} {U : Var → List EntityUID → Prop} {T : EntityType → Prop}

theorem codeOK_seqs : ∀ {cs : List Code}, (∀ c ∈ cs, CodeOK P U T c) → CodeOK P U T (seqs cs)
  | [], _ => trivial
  | c :: cs, h => ⟨h c (List.mem_cons_self ..), codeOK_seqs fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem codeOK_dispatchIn : ∀ {bs : List (List EntityUID × Code)},
    (∀ b ∈ bs, U .action b.1 ∧ CodeOK P U T b.2) → CodeOK P U T (dispatchIn bs)
  | [], _ => trivial
  | [_], h => (h _ (List.mem_singleton_self _)).2
  | b :: b' :: rest, h => by
    simp only [dispatchIn, CodeOK]
    refine ⟨(h b (List.mem_cons_self ..)).1, (h b (List.mem_cons_self ..)).2, ?_⟩
    exact codeOK_dispatchIn fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem codeOK_typeChain (v : Var) : ∀ {cs : List (EntityType × Code)},
    (∀ x ∈ cs, T x.1 ∧ CodeOK P U T x.2) → CodeOK P U T (typeChain v cs)
  | [], _ => trivial
  | [_], h => (h _ (List.mem_singleton_self _)).2
  | x :: x' :: rest, h => by
    simp only [typeChain, CodeOK]
    refine ⟨(h x (List.mem_cons_self ..)).1, (h x (List.mem_cons_self ..)).2, ?_⟩
    exact codeOK_typeChain v fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem codeOK_uidChain (v : Var) : ∀ {gs : List (EntityUID × Code)},
    (∀ g ∈ gs, U v [g.1] ∧ CodeOK P U T g.2) → CodeOK P U T (uidChain v gs)
  | [], _ => trivial
  | g :: gs, h => by
    simp only [uidChain, CodeOK]
    exact ⟨(h g (List.mem_cons_self ..)).1, (h g (List.mem_cons_self ..)).2,
      codeOK_uidChain v fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-! ### `mergeAction` -/

theorem codeOK_chainOf : ∀ {c : Code}, CodeOK P U T c →
    (∀ b ∈ (chainOf c).1, U .action b.1 ∧ CodeOK P U T b.2) ∧
      CodeOK P U T (chainOf c).2
  | .uidIn .action us t e, h => by
    simp only [CodeOK] at h
    have ih := codeOK_chainOf h.2.2
    simp only [chainOf]
    refine ⟨fun b hb => ?_, ih.2⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨h.1, h.2.1⟩
    · exact ih.1 b hb
  | .uidIn .principal _ _ _, h | .uidIn .resource _ _ _, h | .uidIn .context _ _ _, h
  | .expr _, h | .actionEq _, h | .typeIs _ _ _ _, h | .cond _ _, h | .seq _ _, h
  | .handle _ _, h | .guard _ _, h | .lit _, h | .pick _, h | .setRes _, h | .setErr _, h
  | .halt, h | .skip, h => ⟨by simp [chainOf], by simpa [chainOf] using h⟩

theorem codeOK_chainBuild : ∀ {bs : List (List EntityUID × Code)} {f : Code},
    (∀ b ∈ bs, U .action b.1 ∧ CodeOK P U T b.2) → CodeOK P U T f →
      CodeOK P U T (chainBuild bs f)
  | [], _, _, hf => hf
  | b :: bs, f, h, hf => by
    simp only [chainBuild, CodeOK]
    exact ⟨(h b (List.mem_cons_self ..)).1, (h b (List.mem_cons_self ..)).2,
      codeOK_chainBuild (fun x hx => h x (List.mem_cons_of_mem _ hx)) hf⟩

/-- Every class of `mergeEq bs` has the code of a class of `bs`, and every uid of it is a uid of
    a class of `bs`. -/
theorem mergeEq_mem : ∀ (n : Nat) (bs : List (List EntityUID × Code)), bs.length ≤ n →
    ∀ b ∈ mergeEq bs, (∃ b' ∈ bs, b'.2 = b.2) ∧ ∀ u ∈ b.1, ∃ b' ∈ bs, u ∈ b'.1
  | _, [], _, b, hb => by simp [mergeEq] at hb
  | 0, _ :: _, h, _, _ => by simp at h
  | n + 1, (us, c) :: rest, hlen, b, hb => by
    rw [mergeEq] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · refine ⟨⟨(us, c), List.mem_cons_self .., rfl⟩, fun u hu => ?_⟩
      rcases List.mem_append.1 hu with hu | hu
      · exact ⟨(us, c), List.mem_cons_self .., hu⟩
      · obtain ⟨b', hb', hu'⟩ := List.mem_flatMap.1 hu
        exact ⟨b', List.mem_cons_of_mem _ (List.mem_filter.1 hb').1, hu'⟩
    · have hl : (rest.filter fun b => !c.same b.2).length ≤ n := by
        have := List.length_filter_le (fun b => !c.same b.2) rest
        simp only [List.length_cons] at hlen; omega
      obtain ⟨⟨b', hb', e⟩, h2⟩ := mergeEq_mem n _ hl b hb
      refine ⟨⟨b', List.mem_cons_of_mem _ (List.mem_filter.1 hb').1, e⟩, fun u hu => ?_⟩
      obtain ⟨b'', hb'', hu''⟩ := h2 u hu
      exact ⟨b'', List.mem_cons_of_mem _ (List.mem_filter.1 hb'').1, hu''⟩

/-- States that a list of uids satisfies `U .action` when each of its uids is in a list of
    `bs` and every list of `bs` satisfies `U .action`. -/
def UnionClosed (U : Var → List EntityUID → Prop) : Prop :=
  ∀ (bs : List (List EntityUID)) (us : List EntityUID), (∀ b ∈ bs, U .action b) →
    (∀ u ∈ us, ∃ b ∈ bs, u ∈ b) → U .action us

theorem codeOK_mergeEq (hU : UnionClosed U) {bs : List (List EntityUID × Code)}
    (h : ∀ b ∈ bs, U .action b.1 ∧ CodeOK P U T b.2) :
    ∀ b ∈ mergeEq bs, U .action b.1 ∧ CodeOK P U T b.2 := by
  intro b hb
  obtain ⟨⟨b', hb', e⟩, h2⟩ := mergeEq_mem bs.length bs le_rfl b hb
  refine ⟨hU (bs.map Prod.fst) b.1 (fun x hx => ?_) (fun u hu => ?_), e ▸ (h b' hb').2⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (h y hy).1
  · obtain ⟨b'', hb'', hu''⟩ := h2 u hu
    exact ⟨b''.1, List.mem_map_of_mem hb'', hu''⟩

theorem codeOK_mergeChain (hU : UnionClosed U) {c : Code} (h : CodeOK P U T c) :
    CodeOK P U T (mergeChain c) := by
  unfold mergeChain
  split
  · have hc := codeOK_chainOf h
    refine codeOK_chainBuild (codeOK_mergeEq hU fun b hb => hc.1 b (List.mem_filter.1 hb).1) hc.2
  · exact h

/-- For every `U` such that `U .action` holds of a list of uids each of which is in a list
    that satisfies it (`UnionClosed U`), and every code `c` that satisfies `CodeOK P U T`,
    `mergeAction c` satisfies `CodeOK P U T`. -/
theorem codeOK_mergeAction (hU : UnionClosed U) :
    ∀ {c : Code}, CodeOK P U T c → CodeOK P U T (mergeAction c)
  | .seq a b, h => ⟨codeOK_mergeAction hU h.1, codeOK_mergeAction hU h.2⟩
  | .uidIn .action _ _ _, h => codeOK_mergeChain hU h
  | .uidIn .principal _ _ _, h | .uidIn .resource _ _ _, h | .uidIn .context _ _ _, h
  | .expr _, h | .actionEq _, h | .typeIs _ _ _ _, h | .cond _ _, h
  | .handle _ _, h | .guard _ _, h | .lit _, h | .pick _, h | .setRes _, h | .setErr _, h
  | .halt, h | .skip, h => by simpa [mergeAction] using h

/-! ### Blocks -/

/-- States that `P` holds of both conjuncts of every `&&` node that satisfies it. -/
def AndClosed (P : MTypedExpr → Prop) : Prop :=
  ∀ a b x, P (.and a b x) → P a ∧ P b

theorem codeOK_stop (allow : Bool) : CodeOK P U T (DecisionPath.stop allow) := by
  cases allow <;> simp [DecisionPath.stop, CodeOK]

theorem codeOK_peel (hP : AndClosed P) (allow : Bool) :
    ∀ m : MTypedExpr, P m → CodeOK P U T (peel (DecisionPath.handledStop allow) m)
  | .and ml mr x, h => by
    have hc := hP ml mr x h
    have ih := codeOK_peel hP allow mr hc.2
    simp only [peel]
    split
    · exact ih
    · split
      · exact ⟨hc.1, ih⟩
      · exact ⟨⟨h, codeOK_stop allow, trivial⟩, trivial⟩
  | .lit .., h | .var .., h | .ite .., h | .or .., h | .unaryApp .., h | .binaryApp .., h
  | .getAttr .., h | .hasAttr .., h | .extHasAttr .., h | .set .., h | .record .., h
  | .call .., h => by
    simp only [peel, DecisionPath.handledStop, CodeOK]
    exact ⟨⟨h, codeOK_stop allow, trivial⟩, trivial⟩

/-- For every item `it` whose typing satisfies `P`, where `P` holds of both conjuncts of every
    `&&` node that satisfies it, the block `DecisionPath.block it` satisfies `CodeOK P U T`. -/
theorem codeOK_block (hP : AndClosed P) {it : Item} (h : P it.2.2) :
    CodeOK P U T (DecisionPath.block it) := by
  unfold DecisionPath.block
  split
  · exact codeOK_stop _
  · split
    · exact ⟨h, codeOK_stop _, trivial⟩
    · exact codeOK_peel hP _ _ h

end

/-! ### Measures from `CodeOK` -/

/-- For every function `F` on typings, bound `B` and code `c` whose expressions all have `F` at
    most `B`, `exprMax F c` is at most `B`. -/
theorem exprMax_le_of_codeOK {F : MTypedExpr → Nat} {B : Nat} {U : Var → List EntityUID → Prop}
    {T : EntityType → Prop} : ∀ {c : Code}, CodeOK (fun m => F m ≤ B) U T c → exprMax F c ≤ B
  | .expr _, h => h
  | .uidIn _ _ t e, h | .typeIs _ _ t e, h => by
    have := exprMax_le_of_codeOK h.2.1; have := exprMax_le_of_codeOK h.2.2
    simp only [exprMax]; omega
  | .cond t e, h | .seq t e, h | .handle t e, h => by
    have := exprMax_le_of_codeOK h.1; have := exprMax_le_of_codeOK h.2
    simp only [exprMax]; omega
  | .guard _ t, h => by
    have := exprMax_le_of_codeOK h.2
    simp only [exprMax]; have := h.1; omega
  | .actionEq _, _ | .lit _, _ | .pick _, _ | .setRes _, _ | .setErr _, _ | .halt, _
  | .skip, _ => by simp [exprMax]

theorem uidCount_le_uidIn_t (v : Var) (us : List EntityUID) (t e : Code) :
    uidCount t ≤ uidCount (.uidIn v us t e) ∧ uidCount e ≤ uidCount (.uidIn v us t e) := by
  simp only [uidCount]; omega

/-- For every bound `A` and code `c` whose expressions have `mAtomMax` at most `A`, whose uids
    have `uidAtom` at most `A` and whose entity types have `tyAtom` at most `A`,
    `codeAtomMax c` is at most the larger of `A` and `uidCount c`. -/
theorem codeAtomMax_le_of_codeOK {A : Nat} : ∀ {c : Code},
    CodeOK (fun m => mAtomMax m ≤ A) (fun _ us => ∀ u ∈ us, uidAtom u ≤ A)
      (fun ety => tyAtom ety ≤ A) c →
      codeAtomMax c ≤ max A (uidCount c)
  | .expr _, h => by simp only [codeAtomMax, CodeOK] at *; omega
  | .actionEq u, h => by
    have := h u (List.mem_singleton_self u)
    simp only [codeAtomMax]; omega
  | .uidIn v us t e, h => by
    have h1 := codeAtomMax_le_of_codeOK h.2.1
    have h2 := codeAtomMax_le_of_codeOK h.2.2
    have h3 : us.foldr (fun u n => max (uidAtom u) n) 0 ≤ A :=
      (foldr_max_le uidAtom A us).2 h.1
    have := uidCount_le_uidIn_t v us t e
    simp only [codeAtomMax]
    omega
  | .typeIs _ _ t e, h => by
    have h1 := codeAtomMax_le_of_codeOK h.2.1
    have h2 := codeAtomMax_le_of_codeOK h.2.2
    have := h.1
    simp only [codeAtomMax, uidCount] at *
    omega
  | .cond t e, h | .seq t e, h | .handle t e, h => by
    have h1 := codeAtomMax_le_of_codeOK h.1
    have h2 := codeAtomMax_le_of_codeOK h.2
    simp only [codeAtomMax, uidCount] at *
    omega
  | .guard _ t, h => by
    have h1 := codeAtomMax_le_of_codeOK h.2
    have := h.1
    simp only [codeAtomMax, uidCount] at *
    omega
  | .lit _, _ | .pick _, _ | .setRes _, _ | .setErr _, _ | .halt, _ | .skip, _ => by
    simp [codeAtomMax]

end CedarcProofs.SzD
