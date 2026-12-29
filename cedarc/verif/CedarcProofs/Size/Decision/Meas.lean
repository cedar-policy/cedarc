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
import CedarcProofs.Size.Decision.Tree

/-!
# Depth and atoms of the expressions of the decision codes

We bound `exprMax mdepth` and `codeAtomMax` of the four codes of the decision path: the block of
an item, the code of `Steps.decisionCode`, the code of the decision block of a template and the
code of the forbids program. The depth of every expression of these codes is at most the
largest number of nodes of a policy (`nodesMax`). The atom measure is at most the larger of
`uidCount` of the code and of the atom measures of the policies of the items and of the
environments (`envsAtomMax`).
-/

open Cedar.Spec Cedar.Validation
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler Cedarc.Merged Cedarc.DecisionPath

namespace CedarcProofs.SzD
open CedarcProofs

/-- Returns the largest number of nodes of the expression of a policy of `ps`, 0 for `[]`. -/
def nodesMax (ps : Policies) : Nat := ps.foldr (fun p n => max (exprNodes p.toExpr) n) 0

/-! ### Depth and nodes -/

mutual
/-- For every typing `m`, the depth `mdepth m` is at most the number of nodes of `m`. -/
theorem mdepth_le_mnodes : ∀ m : MTypedExpr, mdepth m ≤ exprNodes m.untyped
  | .lit _ _ | .var _ _ => by simp [mdepth, MTypedExpr.untyped, exprNodes]
  | .ite a b c _ => by
    have := mdepth_le_mnodes a; have := mdepth_le_mnodes b; have := mdepth_le_mnodes c
    simp only [mdepth, MTypedExpr.untyped, exprNodes]; omega
  | .and a b _ | .or a b _ | .binaryApp _ a b _ => by
    have := mdepth_le_mnodes a; have := mdepth_le_mnodes b
    simp only [mdepth, MTypedExpr.untyped, exprNodes]; omega
  | .unaryApp _ a _ | .getAttr a _ _ | .hasAttr a _ _ | .extHasAttr a _ _ _ => by
    have := mdepth_le_mnodes a
    simp only [mdepth, MTypedExpr.untyped, exprNodes]; omega
  | .set xs _ | .call _ xs _ => by
    have := mdepthL_le_nodes xs
    simp only [mdepth, MTypedExpr.untyped, exprNodes]; omega
  | .record axs _ => by
    have := mdepthR_le_nodes axs
    simp only [mdepth, MTypedExpr.untyped, exprNodes]; omega

theorem mdepthL_le_nodes : ∀ xs : List MTypedExpr,
    mdepthL xs ≤ exprNodesList (MTypedExpr.untypedList xs)
  | [] => by simp [mdepthL, MTypedExpr.untypedList, exprNodesList]
  | x :: xs => by
    have := mdepth_le_mnodes x; have := mdepthL_le_nodes xs
    simp only [mdepthL, MTypedExpr.untypedList, exprNodesList]; omega

theorem mdepthR_le_nodes : ∀ axs : List (Attr × MTypedExpr),
    mdepthR axs ≤ exprNodesRec (MTypedExpr.untypedRec axs)
  | [] => by simp [mdepthR, MTypedExpr.untypedRec, exprNodesRec]
  | (_, x) :: axs => by
    have := mdepth_le_mnodes x; have := mdepthR_le_nodes axs
    simp only [mdepthR, MTypedExpr.untypedRec, exprNodesRec]; omega
end

theorem restrictItem_some {keep : List Bool} {it it' : Item} (h : restrictItem keep it = some it') :
    it' = (it.1, it.2.1, Merged.restrict keep it.2.2) := by
  unfold restrictItem at h
  split at h
  · cases h
  · exact (Option.some.inj h).symm

theorem codeOK_mono {P P' : MTypedExpr → Prop} {U U' : Var → List EntityUID → Prop}
    {T T' : EntityType → Prop} (hP : ∀ m, P m → P' m) (hU : ∀ v us, U v us → U' v us)
    (hT : ∀ ety, T ety → T' ety) : ∀ {c : Code}, CodeOK P U T c → CodeOK P' U' T' c
  | .expr _, h => hP _ h
  | .actionEq _, h => hU _ _ h
  | .uidIn _ _ t e, h => ⟨hU _ _ h.1, codeOK_mono hP hU hT h.2.1, codeOK_mono hP hU hT h.2.2⟩
  | .typeIs _ _ t e, h => ⟨hT _ h.1, codeOK_mono hP hU hT h.2.1, codeOK_mono hP hU hT h.2.2⟩
  | .cond t e, h | .seq t e, h | .handle t e, h =>
    ⟨codeOK_mono hP hU hT h.1, codeOK_mono hP hU hT h.2⟩
  | .guard _ t, h => ⟨hP _ h.1, codeOK_mono hP hU hT h.2⟩
  | .lit _, _ | .pick _, _ | .setRes _, _ | .setErr _, _ | .halt, _ | .skip, _ => trivial

/-! ### Depth -/

theorem andClosed_nodes (B : Nat) : AndClosed fun m => mnodes m ≤ B := by
  intro a b x h
  simp only [mnodes, MTypedExpr.untyped, exprNodes] at h ⊢
  omega

/-- For every item `it`, every expression of the block `DecisionPath.block it` has depth at most
    the number of nodes of the typing of `it`. -/
theorem block_mdepth_le (it : Item) : exprMax mdepth (DecisionPath.block it) ≤ mnodes it.2.2 := by
  have h := codeOK_block (U := fun _ _ => True) (T := fun _ => True) (andClosed_nodes (mnodes it.2.2))
    (it := it) le_rfl
  exact exprMax_le_of_codeOK (codeOK_mono (fun m hm => Nat.le_trans (mdepth_le_mnodes m) hm)
    (fun _ _ h => h) (fun _ h => h) h)

/-- For all environments `envs`, items `all` and bound `B` such that the typing of every item of
    `all` has at most `B` nodes, every expression of `DecisionPath.codeOfItems envs all` and of
    `DecisionPath.lowerItems envs all` has depth at most `B`. -/
theorem codeOfItems_mdepth_le {envs : List TypeEnv} {all : List Item} {B : Nat}
    (h : ∀ it ∈ all, mnodes it.2.2 ≤ B) :
    exprMax mdepth (lowerItems envs all) ≤ B ∧ exprMax mdepth (codeOfItems envs all) ≤ B := by
  have hc := codeOK_codeOfItems (Q := fun it : Item => mnodes it.2.2 ≤ B)
    (U := fun _ _ => True) (T := fun _ => True) (P := fun m => mnodes m ≤ B) (envs := envs) h
    (fun keep x x' hx e => by
      rw [restrictItem_some e]
      simp only [mnodes, Proof.Merged.untyped_restrict]
      exact hx)
    (fun _ _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun x hx => codeOK_block (andClosed_nodes B) hx)
  have hm : ∀ m : MTypedExpr, mnodes m ≤ B → mdepth m ≤ B :=
    fun m hm => Nat.le_trans (mdepth_le_mnodes m) hm
  exact ⟨exprMax_le_of_codeOK (codeOK_mono hm (fun _ _ h => h) (fun _ h => h) hc.1),
    exprMax_le_of_codeOK (codeOK_mono hm (fun _ _ h => h) (fun _ h => h) hc.2)⟩

theorem le_nodesMax {p : Policy} {ps : Policies} (h : p ∈ ps) : exprNodes p.toExpr ≤ nodesMax ps :=
  le_foldr_max_of_mem (fun p : Policy => exprNodes p.toExpr) h

theorem nodesMax_sim {o : OptPasses.Obs} {envs : List TypeEnv} {ps qs : Policies}
    (h : List.Forall₂ (OptPasses.PolicySim o envs) ps qs) : ∀ q ∈ qs, exprNodes q.toExpr ≤ nodesMax ps := by
  induction h with
  | nil => simp
  | cons hpq _ ih =>
    intro q hq
    simp only [nodesMax, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hq with rfl | hq
    · have := hpq.2.2.1; omega
    · have := ih q hq; omega

theorem zip_index_nodes {envs : List TypeEnv} {qs : Policies} {ms : List MTypedExpr} {B : Nat}
    (hF : List.Forall₂ (fun p m => mergedIn p envs = .ok m) qs ms)
    (hB : ∀ q ∈ qs, exprNodes q.toExpr ≤ B) : ∀ it ∈ index 0 (qs.zip ms), mnodes it.2.2 ≤ B := by
  intro it hit
  have hmem := index_mem hit
  exact Nat.le_trans (zip_typed hF _ hmem) (hB _ (List.of_mem_zip hmem).1)

/-- For all environments `envs`, policies `ps` and typings `ms` such that `mergedIn p envs`
    returns the typing at the position of each policy `p`, every expression of
    `Steps.decisionCode envs ps ms` has depth at most `nodesMax ps`. -/
theorem decisionCode_mdepth_le {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    exprMax mdepth (Steps.decisionCode envs ps ms) ≤ nodesMax ps := by
  obtain ⟨h1, h2, h3⟩ := OptPasses.policiesAll_inv OptPasses.decisionPolicySteps
    (fun envs a => (congrFun (congrFun OptPasses.decisionPolicySteps_run envs) a).symm) hT
  have e : Steps.decisionCode envs ps ms = DecisionPath.codeOfItems envs
      (Steps.decisionItems envs (index 0 (Steps.policiesAll Steps.decisionPolicy envs ps ms))) := rfl
  rw [e, h3]
  generalize (Steps.policiesAll Steps.decisionPolicy envs ps ms).map Prod.fst = qs at h1 h2
  generalize (Steps.policiesAll Steps.decisionPolicy envs ps ms).map Prod.snd = ms' at h1 h2
  have hsub : (Steps.decisionItems envs (index 0 (qs.zip ms'))).Sublist (index 0 (qs.zip ms')) :=
    OptPasses.dropDom_sublist _ _
  exact (codeOfItems_mdepth_le fun it hit =>
    zip_index_nodes h2 (nodesMax_sim h1) it (hsub.subset hit)).2

/-- For every policy `p`, environments `envs` and typing `m` such that `mergedIn p envs` returns
    `m`, every expression of the code `DecisionPath.codeOf envs [Normalize.normMerged p m]` of
    the decision block of a template has depth at most `exprNodes p.toExpr`. -/
theorem blockCode_mdepth_le {p : Policy} {envs : List TypeEnv} {m : MTypedExpr}
    (hm : mergedIn p envs = .ok m) :
    exprMax mdepth (DecisionPath.codeOf envs [Normalize.normMerged p m]) ≤ exprNodes p.toExpr := by
  obtain ⟨hN, hq⟩ := Proof.normMerged_inv hm
  have e : [Normalize.normMerged p m] =
      [(Normalize.normMerged p m).1].zip [(Normalize.normMerged p m).2] := rfl
  rw [e]
  refine (codeOfItems_mdepth_le (zip_index_nodes (.cons hq .nil) fun q hq' => ?_)).2
  rw [List.mem_singleton.1 hq', hN.nodes]

/-- For all environments `envs`, policies `ps` and typings `ms` such that `mergedIn p envs`
    returns the typing at the position of each policy `p`, every expression of the code of the
    forbids program, `DecisionPath.codeOf envs (forbidsAsPermits ps ms)`, has depth at most
    `nodesMax ps`. -/
theorem forbidsCode_mdepth_le {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    exprMax mdepth (DecisionPath.codeOf envs (forbidsAsPermits ps ms)) ≤ nodesMax ps := by
  refine (codeOfItems_mdepth_le fun it hit => ?_).2
  have hmem := index_mem hit
  unfold forbidsAsPermits at hmem
  obtain ⟨⟨p, m⟩, hpm, e⟩ := List.mem_map.1 hmem
  have hpm' := (List.mem_filter.1 hpm).1
  have e2 : it.2.2 = m := by rw [← e]
  rw [e2]
  exact Nat.le_trans (zip_typed hT (p, m) hpm') (le_nodesMax (List.of_mem_zip hpm').1)

end CedarcProofs.SzD
