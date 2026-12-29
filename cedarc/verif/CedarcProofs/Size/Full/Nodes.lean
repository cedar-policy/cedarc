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
import CedarcProofs.Size.Full.Bound
import CedarcProofs.Complete.Encoder.CompNodeHelpers

/-!
# A property of every node of the code of the full path

We define `SzF.CodeOK Pe Pu Pt c`: the expression of every `expr` and `guard` node of `c`
satisfies `Pe`, the uid list of every `uidIn` node (and `[u]` of every `actionEq u` node)
satisfies `Pu`, and the entity type of every `typeIs` node satisfies `Pt`.

We prove that `FullPath.codeOf envs mode pms` satisfies `CodeOK Pe Pu Pt` when (1) `Pe` holds of
the typing of every policy of `pms`, and holds of both operands of an `&&` node whose typing
satisfies it and of every restriction `classTyping envs us m` of a typing `m` that satisfies it;
(2) `Pu [u]` holds of every uid `u` that a scope `principal == u` or `resource == u` of a
policy of `pms` pins; (3) `Pu us` holds of every list `us` of distinct actions of the
environments; (4) `Pt` holds of the type of every variable of every environment of `envs`
(`codeOf_ok`). The three measures `exprMax`, `uidCount` and `codeAtomMax` of a code that
satisfies `CodeOK` are bounded by the bounds that `Pe`, `Pu` and `Pt` state
(`exprMax_le_of_ok`, `uidCount_le_of_ok`, `codeAtomMax_le_of_ok`).
-/

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler Cedarc.FullPath

namespace CedarcProofs.SzF

/-- Checks a property of every node of `c` that carries a value: `Pe` of the expression of every
    `expr` and `guard` node, `Pu` of the uid list of every `uidIn` node and of `[u]` for every
    `actionEq u` node, `Pt` of the entity type of every `typeIs` node. -/
def CodeOK (Pe : Merged.MTypedExpr → Prop) (Pu : List EntityUID → Prop) (Pt : EntityType → Prop) :
    Code → Prop
  | .expr m => Pe m
  | .actionEq u => Pu [u]
  | .uidIn _ us t e => Pu us ∧ CodeOK Pe Pu Pt t ∧ CodeOK Pe Pu Pt e
  | .typeIs _ ety t e => Pt ety ∧ CodeOK Pe Pu Pt t ∧ CodeOK Pe Pu Pt e
  | .seq t e => CodeOK Pe Pu Pt t ∧ CodeOK Pe Pu Pt e
  | .cond t e => CodeOK Pe Pu Pt t ∧ CodeOK Pe Pu Pt e
  | .handle t e => CodeOK Pe Pu Pt t ∧ CodeOK Pe Pu Pt e
  | .guard m t => Pe m ∧ CodeOK Pe Pu Pt t
  | _ => True

/-- Checks that the typing of the item `it` satisfies `Pe` and that every uid `u` that a scope of
    its policy pins (`pinOf`) satisfies `Pu [u]`. -/
def ItemOK (Pe : Merged.MTypedExpr → Prop) (Pu : List EntityUID → Prop) (it : Item) : Prop :=
  Pe it.2.2 ∧ ∀ v u, pinOf v it.2.1 = some u → Pu [u]

section
variable {Pe : Merged.MTypedExpr → Prop} {Pu : List EntityUID → Prop} {Pt : EntityType → Prop}

theorem seqs_ok : ∀ {cs : List Code}, (∀ c ∈ cs, CodeOK Pe Pu Pt c) → CodeOK Pe Pu Pt (seqs cs)
  | [], _ => by simp only [seqs, CodeOK]
  | c :: cs, h => by
    simp only [seqs, CodeOK]
    exact ⟨h c (by simp), seqs_ok fun c' hc' => h c' (List.mem_cons_of_mem _ hc')⟩

theorem dispatchIn_ok : ∀ {bs : List (List EntityUID × Code)},
    (∀ b ∈ bs, Pu b.1 ∧ CodeOK Pe Pu Pt b.2) → CodeOK Pe Pu Pt (dispatchIn bs)
  | [], _ => by simp only [dispatchIn, CodeOK]
  | [(u, c)], h => by simp only [dispatchIn]; exact (h (u, c) (by simp)).2
  | (us, c) :: b :: rest, h => by
    simp only [dispatchIn, CodeOK]
    exact ⟨(h (us, c) (by simp)).1, (h (us, c) (by simp)).2,
      dispatchIn_ok fun b' hb' => h b' (List.mem_cons_of_mem _ hb')⟩

theorem typeChain_ok (v : Var) : ∀ {cs : List (EntityType × Code)},
    (∀ b ∈ cs, Pt b.1 ∧ CodeOK Pe Pu Pt b.2) → CodeOK Pe Pu Pt (typeChain v cs)
  | [], _ => by simp only [typeChain, CodeOK]
  | [(t, c)], h => by simp only [typeChain]; exact (h (t, c) (by simp)).2
  | (t, c) :: b :: rest, h => by
    simp only [typeChain, CodeOK]
    exact ⟨(h (t, c) (by simp)).1, (h (t, c) (by simp)).2,
      typeChain_ok v fun b' hb' => h b' (List.mem_cons_of_mem _ hb')⟩

theorem uidChain_ok (v : Var) : ∀ {gs : List (EntityUID × Code)},
    (∀ g ∈ gs, Pu [g.1] ∧ CodeOK Pe Pu Pt g.2) → CodeOK Pe Pu Pt (uidChain v gs)
  | [], _ => by simp only [uidChain, CodeOK]
  | (u, c) :: gs, h => by
    simp only [uidChain, CodeOK]
    exact ⟨(h (u, c) (by simp)).1, (h (u, c) (by simp)).2,
      uidChain_ok v fun g' hg' => h g' (List.mem_cons_of_mem _ hg')⟩

theorem peel_ok (hC : ∀ a b anns, Pe (.and a b anns) → Pe a ∧ Pe b)
    {tail : Merged.MTypedExpr → Code} (ht : ∀ m, Pe m → CodeOK Pe Pu Pt (tail m)) :
    ∀ m, Pe m → CodeOK Pe Pu Pt (peel tail m)
  | .and ml mr anns, h => by
    obtain ⟨h1, h2⟩ := hC ml mr anns h
    have ih := peel_ok hC ht mr h2
    simp only [peel]
    split
    · exact ih
    · split
      · exact ⟨h1, ih⟩
      · exact ht _ h
  | .lit _ _, h | .var _ _, h | .ite _ _ _ _, h | .or _ _ _, h | .binaryApp _ _ _ _, h
  | .unaryApp _ _ _, h | .getAttr _ _ _, h | .hasAttr _ _ _, h | .extHasAttr _ _ _ _, h
  | .set _ _, h | .call _ _ _, h | .record _ _, h => ht _ h

theorem block_ok (hC : ∀ a b anns, Pe (.and a b anns) → Pe a ∧ Pe b) (decided : Bool) (it : Item)
    {m : Merged.MTypedExpr} (h : Pe m) : CodeOK Pe Pu Pt (block decided it m) := by
  unfold block
  split
  · exact peel_ok hC (fun m' hm' => by simp only [handledRes, CodeOK, and_true]; exact hm') m h
  · simp only [CodeOK, and_true]; exact h

theorem classBlock_ok (hC : ∀ a b anns, Pe (.and a b anns) → Pe a ∧ Pe b) {envs : List TypeEnv}
    (hR : ∀ us m, Pe m → Pe (classTyping envs us m)) (us : List EntityUID) {it : Item}
    (h : Pe it.2.2) : CodeOK Pe Pu Pt (classBlock envs us it) := by
  unfold classBlock fullBlock
  split
  · exact block_ok hC true it (hR us _ h)
  · exact block_ok hC false it h

theorem indexTree_ok {codeIn : List EntityUID → Item → Code} {code : Item → Code}
    (hcode : ∀ it, ItemOK Pe Pu it → CodeOK Pe Pu Pt (code it)) (envs : List TypeEnv) :
    ∀ (vs : List Var) (L : List Item), (∀ it ∈ L, ItemOK Pe Pu it) →
      CodeOK Pe Pu Pt (lowerTree codeIn code (indexTree (fun it : Item => it.2.1) envs vs L))
  | [], L, h => by
    rw [indexTree, lowerTree_leaf]
    exact seqs_ok fun c hc => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc
      exact hcode it (h it hit)
  | v :: vs, L, h => by
    simp only [indexTree]
    split
    · rw [lowerTree_uid]
      simp only [CodeOK]
      refine ⟨indexTree_ok hcode envs vs _ fun it hit => h it (List.mem_filter.1 hit).1,
        uidChain_ok v ?_⟩
      intro g hg
      simp only [List.map_map, List.mem_map, Function.comp_def] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      unfold pinnedGroups at hg'
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hg'
      rw [List.mem_eraseDups, List.mem_filterMap] at hk
      obtain ⟨x, hx, hkx⟩ := hk
      refine ⟨(h x hx).2 v k hkx, ?_⟩
      rw [lowerTree_leaf]
      exact seqs_ok fun c hc => by
        obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc
        exact hcode it (h it (List.mem_filter.1 hit).1)
    · exact indexTree_ok hcode envs vs L h

theorem splitFull_ok {codeIn : List EntityUID → Item → Code} {code : Item → Code}
    (hcode : ∀ it, ItemOK Pe Pu it → CodeOK Pe Pu Pt (code it)) :
    ∀ (vs : List Var) (envs : List TypeEnv) (L : List Item),
      (∀ env ∈ envs, ∀ v, Pt (varType v env)) → (∀ it ∈ L, ItemOK Pe Pu it) →
      CodeOK Pe Pu Pt (lowerTree codeIn code (splitFull vs envs L))
  | [], envs, L, _, h => by
    simp only [splitFull, splitTree]
    exact indexTree_ok hcode envs pinVars L h
  | v :: vs, envs, L, he, h => by
    simp only [splitFull, splitTree]
    split
    · exact splitFull_ok hcode vs envs L he h
    · split
      · rw [lowerTree_typeIs]
        apply typeChain_ok
        intro b hb
        simp only [List.map_map, List.mem_map, Function.comp_def] at hb
        obtain ⟨g, hg, rfl⟩ := hb
        refine ⟨?_, ?_⟩
        · have h' := (largestLast_perm _ _).mem_iff.1 hg
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h'
          rw [List.mem_eraseDups, List.mem_map] at ht
          obtain ⟨env, henv, rfl⟩ := ht
          exact he env henv v
        · rw [filterMap_liveRefine]
          refine splitFull_ok hcode vs g.2 _ ?_ fun it hit => h it (List.mem_filter.1 hit).1
          rw [mem_groupsOf hg]
          intro env henv
          exact he env (List.mem_filter.1 henv).1
      · exact splitFull_ok hcode vs envs L he h

theorem actionClasses_mem {envs : List TypeEnv} {items : List Item} {us : List EntityUID}
    (h : us ∈ actionClasses envs items) : us.Nodup ∧ ∀ u ∈ us, u ∈ envActions envs := by
  unfold actionClasses at h
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
  have hg' := (largestLast_perm _ _).mem_iff.1 hg
  have hperm := groupByKey_perm (fun a => (items.filter (mayHold envs a)).map (·.1))
    (envActions envs)
  have hnd := hperm.nodup_iff.2 (envActions_nodup envs)
  refine ⟨?_, fun u hu => groupByKey_sub _ hg' hu⟩
  exact (List.nodup_flatten.1 hnd).1 g.2 (List.mem_map.2 ⟨g, hg', rfl⟩)

theorem dispatchTree_ok (hC : ∀ a b anns, Pe (.and a b anns) → Pe a ∧ Pe b)
    {envs : List TypeEnv} (hR : ∀ us m, Pe m → Pe (classTyping envs us m))
    (he : ∀ env ∈ envs, ∀ v, Pt (varType v env))
    (hu : ∀ us, us.Nodup → (∀ u ∈ us, u ∈ envActions envs) → Pu us)
    {items : List Item} (h : ∀ it ∈ items, ItemOK Pe Pu it) :
    CodeOK Pe Pu Pt (lowerTree (classBlock envs) fullBlock (dispatchTree envs items)) := by
  unfold dispatchTree
  cases hc : actionClasses envs items with
  | nil =>
    simp only
    rw [lowerTree_leaf]
    exact seqs_ok fun c hc => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc
      exact block_ok hC false it (h it hit).1
  | cons us cs =>
    simp only
    rw [lowerTree_action]
    apply dispatchIn_ok
    intro b hb
    simp only [List.map_map, List.mem_map, Function.comp_def] at hb
    obtain ⟨us', hus', rfl⟩ := hb
    rw [← hc] at hus'
    obtain ⟨hnd, hmem⟩ := actionClasses_mem hus'
    refine ⟨hu us' hnd hmem, ?_⟩
    simp only [classTree]
    exact splitFull_ok (fun it hit => classBlock_ok hC hR us' hit.1) splitVars _ _
      (fun env henv => he env (List.mem_filter.1 henv).1)
      (fun it hit => h it (List.mem_filter.1 hit).1)

/-- **Nodes of the full program.** For all properties `Pe`, `Pu`, `Pt`, environments `envs`,
    modes and policies with typings `pms`, the code `FullPath.codeOf envs mode pms` satisfies
    `CodeOK Pe Pu Pt` if: `Pe` of the typing of an `&&` node gives `Pe` of both operands; `Pe m`
    gives `Pe (classTyping envs us m)`; `Pt` holds of the type of every variable of every
    environment of `envs`; `Pu` holds of every list of distinct actions of `envActions envs`;
    and for every policy with typing `pm` of `pms`, `Pe pm.2` holds and `Pu [u]` holds of every
    uid `u` that a scope of `pm.1` pins. -/
theorem codeOf_ok (hC : ∀ a b anns, Pe (.and a b anns) → Pe a ∧ Pe b) {envs : List TypeEnv}
    (hR : ∀ us m, Pe m → Pe (classTyping envs us m))
    (he : ∀ env ∈ envs, ∀ v, Pt (varType v env))
    (hu : ∀ us, us.Nodup → (∀ u ∈ us, u ∈ envActions envs) → Pu us) (mode : Mode)
    {pms : List (Policy × Merged.MTypedExpr)}
    (h : ∀ pm ∈ pms, Pe pm.2 ∧ ∀ v u, pinOf v pm.1 = some u → Pu [u]) :
    CodeOK Pe Pu Pt (codeOf envs mode pms) := by
  have hitems : ∀ it ∈ (index 0 pms).filter (!falseEverywhere ·), ItemOK Pe Pu it :=
    fun it hit => h it.2 (index_mem (List.mem_filter.1 hit).1)
  simp only [codeOf, arrange, schedule_id, CodeOK, and_true]
  generalize (index 0 pms).filter (!falseEverywhere ·) = items at hitems ⊢
  cases mode with
  | plain =>
    simp only [fullTree]
    rw [lowerTree_leaf]
    exact seqs_ok fun c hc => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc
      exact block_ok hC false it (hitems it hit).1
  | dispatch =>
    simp only [fullTree]
    rw [lowerTree_seq]
    simp only [CodeOK]
    exact ⟨dispatchTree_ok hC hR he hu fun it hit => hitems it (List.mem_filter.1 hit).1,
      indexTree_ok (fun it hit => block_ok hC false it hit.1) envs pinVars _
        fun it hit => hitems it (List.mem_filter.1 hit).1⟩

/-! ### Measures of a code whose nodes satisfy the properties -/

theorem exprMax_le_of_ok {f : Merged.MTypedExpr → Nat} {K : Nat} (hf : ∀ m, Pe m → f m ≤ K) :
    ∀ {c : Code}, CodeOK Pe Pu Pt c → exprMax f c ≤ K := by
  intro c
  induction c with
  | expr m => exact hf m
  | uidIn _ _ t e iht ihe | typeIs _ _ t e iht ihe =>
    intro h; have := iht h.2.1; have := ihe h.2.2; simp only [exprMax]; omega
  | seq t e iht ihe | cond t e iht ihe | handle t e iht ihe =>
    intro h; have := iht h.1; have := ihe h.2; simp only [exprMax]; omega
  | guard m t iht => intro h; have := hf m h.1; have := iht h.2; simp only [exprMax]; omega
  | _ => intro _; simp only [exprMax]; omega

theorem uidCount_le_of_ok {W : Nat} (hW : ∀ us, Pu us → us.length ≤ W) :
    ∀ {c : Code}, CodeOK Pe Pu Pt c → uidCount c ≤ bound c * W := by
  intro c
  induction c with
  | uidIn _ us t e iht ihe =>
    intro h
    have := hW us h.1; have := iht h.2.1; have := ihe h.2.2
    simp only [uidCount, bound, Nat.add_mul]
    omega
  | typeIs _ _ t e iht ihe =>
    intro h; have := iht h.2.1; have := ihe h.2.2
    simp only [uidCount, bound, Nat.add_mul]
    omega
  | seq t e iht ihe | cond t e iht ihe | handle t e iht ihe =>
    intro h; have := iht h.1; have := ihe h.2
    simp only [uidCount, bound, Nat.add_mul]
    omega
  | guard m t iht =>
    intro h
    have := iht h.2
    have : bound t * W ≤ (5 * mnodes m + bound t + 1) * W := Nat.mul_le_mul_right W (by omega)
    simp only [uidCount, bound]
    omega
  | _ => intro _; simp only [uidCount]; omega

theorem foldr_max_le_of {α : Type} {f : α → Nat} {A : Nat} :
    ∀ {l : List α}, (∀ x ∈ l, f x ≤ A) → l.foldr (fun x n => max (f x) n) 0 ≤ A
  | [], _ => by simp
  | x :: l, h => by
    have := h x (by simp)
    have := foldr_max_le_of (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.foldr_cons]
    omega

theorem codeAtomMax_le_of_ok {A : Nat} (he : ∀ m, Pe m → mAtomMax m ≤ A)
    (hu : ∀ us, Pu us → ∀ u ∈ us, uidAtom u ≤ A) (ht : ∀ ety, Pt ety → tyAtom ety ≤ A) :
    ∀ {c : Code}, CodeOK Pe Pu Pt c → codeAtomMax c ≤ max A (uidCount c) := by
  intro c
  induction c with
  | expr m => intro h; have := he m h; simp only [codeAtomMax]; omega
  | actionEq u => intro h; have := hu [u] h u (by simp); simp only [codeAtomMax]; omega
  | uidIn v us t e iht ihe =>
    intro h
    have h1 := foldr_max_le_of (f := uidAtom) (hu us h.1)
    have := iht h.2.1; have := ihe h.2.2
    simp only [codeAtomMax, uidCount] at *
    omega
  | typeIs _ ety t e iht ihe =>
    intro h
    have := ht ety h.1; have := iht h.2.1; have := ihe h.2.2
    simp only [codeAtomMax, uidCount]
    omega
  | seq t e iht ihe | cond t e iht ihe | handle t e iht ihe =>
    intro h; have := iht h.1; have := ihe h.2
    simp only [codeAtomMax, uidCount]
    omega
  | guard m t iht =>
    intro h; have := he m h.1; have := iht h.2
    simp only [codeAtomMax, uidCount]
    omega
  | _ => intro _; simp only [codeAtomMax]; omega

end

/-! ### Depth and nodes of a typing -/

mutual
theorem mdepth_le_nodes : ∀ m : Merged.MTypedExpr, mdepth m ≤ exprNodes m.untyped
  | .lit _ _ | .var _ _ => by simp only [mdepth, Merged.MTypedExpr.untyped, exprNodes]; omega
  | .ite a b c _ => by
    have := mdepth_le_nodes a; have := mdepth_le_nodes b; have := mdepth_le_nodes c
    simp only [mdepth, Merged.MTypedExpr.untyped, exprNodes]; omega
  | .and a b _ | .or a b _ | .binaryApp _ a b _ => by
    have := mdepth_le_nodes a; have := mdepth_le_nodes b
    simp only [mdepth, Merged.MTypedExpr.untyped, exprNodes]; omega
  | .unaryApp _ a _ | .getAttr a _ _ | .hasAttr a _ _ | .extHasAttr a _ _ _ => by
    have := mdepth_le_nodes a
    simp only [mdepth, Merged.MTypedExpr.untyped, exprNodes]; omega
  | .set ls _ | .call _ ls _ => by
    have := mdepthL_le_nodes ls
    simp only [mdepth, Merged.MTypedExpr.untyped, exprNodes]; omega
  | .record ls _ => by
    have := mdepthR_le_nodes ls
    simp only [mdepth, Merged.MTypedExpr.untyped, exprNodes]; omega
theorem mdepthL_le_nodes :
    ∀ ls : List Merged.MTypedExpr, mdepthL ls ≤ exprNodesList (Merged.MTypedExpr.untypedList ls)
  | [] => by simp only [mdepthL, Merged.MTypedExpr.untypedList, exprNodesList]; omega
  | a :: ls => by
    have := mdepth_le_nodes a; have := mdepthL_le_nodes ls
    simp only [mdepthL, Merged.MTypedExpr.untypedList, exprNodesList]; omega
theorem mdepthR_le_nodes : ∀ ls : List (Attr × Merged.MTypedExpr),
    mdepthR ls ≤ exprNodesRec (Merged.MTypedExpr.untypedRec ls)
  | [] => by simp only [mdepthR, Merged.MTypedExpr.untypedRec, exprNodesRec]; omega
  | (_, a) :: ls => by
    have := mdepth_le_nodes a; have := mdepthR_le_nodes ls
    simp only [mdepthR, Merged.MTypedExpr.untypedRec, exprNodesRec]; omega
end

/-- The depth `mdepth m` of a typing is at most its number of nodes `mnodes m`. -/
theorem mdepth_le_mnodes (m : Merged.MTypedExpr) : mdepth m ≤ mnodes m := mdepth_le_nodes m

end CedarcProofs.SzF
