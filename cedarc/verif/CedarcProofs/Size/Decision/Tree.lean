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
import CedarcProofs.Size.Decision.Code

/-!
# Properties of every node of the dispatch tree of the decision path

We define `TreeOK Q U T t`: every item of a leaf of the tree `t` satisfies `Q`, the list of
uids of every class of an `action` node satisfies `U .action`, the list `[u]` of the uid `u` of
every group of a `uid v` node satisfies `U v`, and the type of every case of a `typeIs` node
satisfies `T`. The code of a tree
(`lowerTree`) satisfies `CodeOK P U T` when the code of every item that satisfies `Q` does
(`codeOK_lowerTree`).

The dispatch tree `DecisionPath.decisionTree envs all` satisfies `TreeOK Q U T`
(`treeOK_decisionTree`) when every item of `all` satisfies `Q`, `Q` is kept by
`restrictItem`, the list `[u]` of the uid `u` that `pinOf v` returns on the policy of an item
that satisfies `Q` satisfies `U v`, the actions of every class of `classList envs all` satisfy
`U .action`, and the types of the principal and of the resource of every environment of `envs`
satisfy `T`.
-/

open Cedar.Spec Cedar.Validation
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler Cedarc.Merged Cedarc.DecisionPath

namespace CedarcProofs.SzD
open CedarcProofs

section
variable {α : Type}

mutual
/-- States that every item of a leaf of `t` satisfies `Q`, the uids of every class of an
    `action` node satisfy `U .action`, the list `[u]` of the uid of every group of a `uid v`
    node satisfies `U v`, and the type of every case of a `typeIs` node satisfies `T`. -/
def TreeOK (Q : α → Prop) (U : Var → List EntityUID → Prop) (T : EntityType → Prop) :
    Pass.Tree α → Prop
  | .leaf _ items => ∀ x ∈ items, Q x
  | .action cs => ClassesOK Q U T cs
  | .typeIs _ cs => CasesOK Q U T cs
  | .uid v gs rest => TreeOK Q U T rest ∧ GroupsOK Q U T v gs
  | .seq a b => TreeOK Q U T a ∧ TreeOK Q U T b
  | .halt => True

/-- `TreeOK` on the classes of an `action` node. -/
def ClassesOK (Q : α → Prop) (U : Var → List EntityUID → Prop) (T : EntityType → Prop) :
    List (List EntityUID × Pass.Tree α) → Prop
  | [] => True
  | (us, t) :: cs => U .action us ∧ TreeOK Q U T t ∧ ClassesOK Q U T cs

/-- `TreeOK` on the cases of a `typeIs` node. -/
def CasesOK (Q : α → Prop) (U : Var → List EntityUID → Prop) (T : EntityType → Prop) :
    List (EntityType × Pass.Tree α) → Prop
  | [] => True
  | (ty, t) :: cs => T ty ∧ TreeOK Q U T t ∧ CasesOK Q U T cs

/-- `TreeOK` on the groups of a `uid v` node. -/
def GroupsOK (Q : α → Prop) (U : Var → List EntityUID → Prop) (T : EntityType → Prop) (v : Var) :
    List (EntityUID × Pass.Tree α) → Prop
  | [] => True
  | (u, t) :: gs => U v [u] ∧ TreeOK Q U T t ∧ GroupsOK Q U T v gs
end

variable {Q : α → Prop} {U : Var → List EntityUID → Prop} {T : EntityType → Prop}

theorem classesOK_iff : ∀ {cs : List (List EntityUID × Pass.Tree α)},
    ClassesOK Q U T cs ↔ ∀ b ∈ cs, U .action b.1 ∧ TreeOK Q U T b.2
  | [] => by simp [ClassesOK]
  | (us, t) :: cs => by
    simp only [ClassesOK, List.mem_cons, forall_eq_or_imp, classesOK_iff (cs := cs)]
    tauto

theorem casesOK_iff : ∀ {cs : List (EntityType × Pass.Tree α)},
    CasesOK Q U T cs ↔ ∀ b ∈ cs, T b.1 ∧ TreeOK Q U T b.2
  | [] => by simp [CasesOK]
  | (ty, t) :: cs => by
    simp only [CasesOK, List.mem_cons, forall_eq_or_imp, casesOK_iff (cs := cs)]
    tauto

theorem groupsOK_iff (v : Var) : ∀ {gs : List (EntityUID × Pass.Tree α)},
    GroupsOK Q U T v gs ↔ ∀ b ∈ gs, U v [b.1] ∧ TreeOK Q U T b.2
  | [] => by simp [GroupsOK]
  | (u, t) :: gs => by
    simp only [GroupsOK, List.mem_cons, forall_eq_or_imp, groupsOK_iff v (gs := gs)]
    tauto

/-! ### The code of a tree -/

mutual
/-- For every tree `t` that satisfies `TreeOK Q U T`, where the code of every item that
    satisfies `Q` satisfies `CodeOK P U T`, the code `lowerTree (fun _ => code) code t`
    satisfies `CodeOK P U T`. -/
theorem codeOK_lowerTree {P : MTypedExpr → Prop} (code : α → Code)
    (hc : ∀ x, Q x → CodeOK P U T (code x)) :
    ∀ t : Pass.Tree α, TreeOK Q U T t →
    CodeOK P U T (lowerTree (fun _ => code) code t)
  | .leaf _ items, h => by
    simp only [lowerTree]
    exact codeOK_seqs fun c hc' => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc'
      exact hc x (h x hx)
  | .action cs, h => by
    simp only [lowerTree]
    exact codeOK_dispatchIn (codeOK_lowerClasses code hc cs h)
  | .typeIs v cs, h => by
    simp only [lowerTree]
    exact codeOK_typeChain v (codeOK_lowerCases code hc cs h)
  | .uid v gs rest, h => by
    simp only [lowerTree]
    exact ⟨codeOK_lowerTree code hc rest h.1, codeOK_uidChain v (codeOK_lowerGroups code hc v gs h.2)⟩
  | .seq a b, h => by
    simp only [lowerTree]
    exact ⟨codeOK_lowerTree code hc a h.1, codeOK_lowerTree code hc b h.2⟩
  | .halt, _ => by simp [lowerTree, CodeOK]

theorem codeOK_lowerClasses {P : MTypedExpr → Prop} (code : α → Code)
    (hc : ∀ x, Q x → CodeOK P U T (code x)) :
    ∀ cs : List (List EntityUID × Pass.Tree α), ClassesOK Q U T cs →
    ∀ b ∈ lowerClasses (fun _ => code) cs, U .action b.1 ∧ CodeOK P U T b.2
  | [], _, b, hb => by simp [lowerClasses] at hb
  | (us, t) :: cs, h, b, hb => by
    simp only [lowerClasses, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨h.1, codeOK_lowerTree code hc t h.2.1⟩
    · exact codeOK_lowerClasses code hc cs h.2.2 b hb

theorem codeOK_lowerCases {P : MTypedExpr → Prop} (code : α → Code)
    (hc : ∀ x, Q x → CodeOK P U T (code x)) :
    ∀ cs : List (EntityType × Pass.Tree α), CasesOK Q U T cs →
    ∀ b ∈ lowerCases (fun _ => code) code cs, T b.1 ∧ CodeOK P U T b.2
  | [], _, b, hb => by simp [lowerCases] at hb
  | (ty, t) :: cs, h, b, hb => by
    simp only [lowerCases, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨h.1, codeOK_lowerTree code hc t h.2.1⟩
    · exact codeOK_lowerCases code hc cs h.2.2 b hb

theorem codeOK_lowerGroups {P : MTypedExpr → Prop} (code : α → Code)
    (hc : ∀ x, Q x → CodeOK P U T (code x)) (v : Var) :
    ∀ gs : List (EntityUID × Pass.Tree α), GroupsOK Q U T v gs →
    ∀ b ∈ lowerGroups (fun _ => code) code gs, U v [b.1] ∧ CodeOK P U T b.2
  | [], _, b, hb => by simp [lowerGroups] at hb
  | (u, t) :: gs, h, b, hb => by
    simp only [lowerGroups, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨h.1, codeOK_lowerTree code hc t h.2.1⟩
    · exact codeOK_lowerGroups code hc v gs h.2.2 b hb
end

/-! ### `dropEmpty` and `indexTree` -/

theorem treeOK_dropEmptyLeaf {t : Pass.Tree α} (h : TreeOK Q U T t) : TreeOK Q U T (dropEmptyLeaf t) := by
  unfold dropEmptyLeaf
  split
  · exact h.2
  · exact h.1
  · exact h

mutual
theorem treeOK_dropEmpty : ∀ t : Pass.Tree α, TreeOK Q U T t → TreeOK Q U T (dropEmpty t)
  | .leaf _ _, h => by simpa [dropEmpty] using h
  | .action cs, h => by
    simp only [dropEmpty, TreeOK]
    exact treeOK_dropEmptyClasses cs h
  | .typeIs v cs, h => by
    simp only [dropEmpty, TreeOK]
    exact treeOK_dropEmptyCases cs h
  | .uid v gs rest, h => by
    simp only [dropEmpty, TreeOK]
    exact ⟨treeOK_dropEmpty rest h.1, treeOK_dropEmptyGroups v gs h.2⟩
  | .seq a b, h => by
    simp only [dropEmpty]
    exact treeOK_dropEmptyLeaf ⟨treeOK_dropEmpty a h.1, treeOK_dropEmpty b h.2⟩
  | .halt, h => by simpa [dropEmpty] using h

theorem treeOK_dropEmptyClasses : ∀ cs : List (List EntityUID × Pass.Tree α), ClassesOK Q U T cs →
    ClassesOK Q U T (dropEmptyClasses cs)
  | [], h => by simpa [dropEmptyClasses] using h
  | (us, t) :: cs, h => by
    simp only [dropEmptyClasses, ClassesOK]
    exact ⟨h.1, treeOK_dropEmpty t h.2.1, treeOK_dropEmptyClasses cs h.2.2⟩

theorem treeOK_dropEmptyCases : ∀ cs : List (EntityType × Pass.Tree α), CasesOK Q U T cs →
    CasesOK Q U T (dropEmptyCases cs)
  | [], h => by simpa [dropEmptyCases] using h
  | (ty, t) :: cs, h => by
    simp only [dropEmptyCases, CasesOK]
    exact ⟨h.1, treeOK_dropEmpty t h.2.1, treeOK_dropEmptyCases cs h.2.2⟩

theorem treeOK_dropEmptyGroups (v : Var) : ∀ gs : List (EntityUID × Pass.Tree α), GroupsOK Q U T v gs →
    GroupsOK Q U T v (dropEmptyGroups gs)
  | [], h => by simpa [dropEmptyGroups] using h
  | (u, t) :: gs, h => by
    simp only [dropEmptyGroups, GroupsOK]
    exact ⟨h.1, treeOK_dropEmpty t h.2.1, treeOK_dropEmptyGroups v gs h.2.2⟩
end

theorem mem_pinnedGroups {key : α → Option EntityUID} {xs : List α} {g : EntityUID × List α}
    (hg : g ∈ pinnedGroups key xs) : (∃ x ∈ xs, key x = some g.1) ∧ ∀ x ∈ g.2, x ∈ xs := by
  unfold pinnedGroups at hg
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hg
  rw [List.mem_eraseDups] at hk
  obtain ⟨x, hx, hkx⟩ := List.mem_filterMap.1 hk
  exact ⟨⟨x, hx, hkx⟩, fun y hy => (List.mem_filter.1 hy).1⟩

theorem treeOK_indexTree (pol : α → Policy) (envs : List TypeEnv)
    (hpin : ∀ v x u, Q x → pinOf v (pol x) = some u → U v [u]) :
    ∀ (vs : List Var) (L : List α), (∀ x ∈ L, Q x) → TreeOK Q U T (indexTree pol envs vs L)
  | [], L, h => by simpa [indexTree, TreeOK] using h
  | v :: vs, L, h => by
    simp only [indexTree]
    split
    · simp only [TreeOK]
      refine ⟨treeOK_indexTree pol envs hpin vs _ fun x hx => h x (List.mem_filter.1 hx).1, ?_⟩
      rw [groupsOK_iff]
      intro b hb
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
      obtain ⟨⟨x, hx, hkx⟩, h2⟩ := mem_pinnedGroups hg
      exact ⟨hpin v x g.1 (h x hx) hkx, fun y hy => h y (h2 y hy)⟩
    · exact treeOK_indexTree pol envs hpin vs L h

theorem treeOK_phaseTree (pol : α → Policy) (envs : List TypeEnv)
    (hpin : ∀ v x u, Q x → pinOf v (pol x) = some u → U v [u]) (vs : List Var) {L : List α}
    (h : ∀ x ∈ L, Q x) : TreeOK Q U T (phaseTree pol envs vs L) :=
  treeOK_dropEmpty _ (treeOK_indexTree pol envs hpin vs L h)

theorem mem_runForbids {allow stops : α → Bool} {L : List α} {x : α}
    (h : x ∈ runForbids allow stops L) : x ∈ L :=
  (List.mem_filter.1 ((cut_sublist stops _).subset h)).1

theorem mem_runPermits {allow stops : α → Bool} {L : List α} {x : α}
    (h : x ∈ runPermits allow stops L) : x ∈ L :=
  (List.mem_filter.1 ((cut_sublist stops _).subset h)).1

theorem treeOK_branchTree (pol : α → Policy) (allow stops : α → Bool) (envs : List TypeEnv)
    (hpin : ∀ v x u, Q x → pinOf v (pol x) = some u → U v [u]) {L : List α}
    (h : ∀ x ∈ L, Q x) : TreeOK Q U T (branchTree pol allow stops envs L) :=
  ⟨treeOK_phaseTree pol envs hpin _ fun x hx => h x (mem_runForbids hx),
    treeOK_phaseTree pol envs hpin _ fun x hx => h x (mem_runPermits hx), trivial⟩

theorem treeOK_branchFall (pol : α → Policy) (allow stops : α → Bool) (envs : List TypeEnv)
    (hpin : ∀ v x u, Q x → pinOf v (pol x) = some u → U v [u]) {L : List α}
    (h : ∀ x ∈ L, Q x) : TreeOK Q U T (branchFall pol allow stops envs L) :=
  ⟨treeOK_phaseTree pol envs hpin _ fun x hx => h x (mem_runForbids hx),
    treeOK_phaseTree pol envs hpin _ fun x hx => h x (mem_runPermits hx)⟩

/-! ### `splitTree` -/

theorem mem_groupsOf' {v : Var} {envs : List TypeEnv} {g : EntityType × List TypeEnv}
    (hg : g ∈ groupsOf v envs) : (∃ env ∈ envs, g.1 = varType v env) ∧ ∀ e ∈ g.2, e ∈ envs := by
  have h' := (largestLast_perm _ _).mem_iff.1 hg
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h'
  rw [List.mem_eraseDups] at ht
  obtain ⟨env, he, rfl⟩ := List.mem_map.1 ht
  exact ⟨⟨env, he, rfl⟩, fun e he' => (List.mem_filter.1 he').1⟩

theorem treeOK_splitTree {base : List TypeEnv → List α → Pass.Tree α}
    {refine : List Bool → List TypeEnv → α → Option α}
    {pays : List α → List ((EntityType × List TypeEnv) × List (Option α)) → Bool}
    (envs0 : List TypeEnv)
    (hbase : ∀ envs L, (∀ x ∈ L, Q x) → TreeOK Q U T (base envs L))
    (hrefine : ∀ keep genvs x x', Q x → refine keep genvs x = some x' → Q x') :
    ∀ (vs : List Var) (envs : List TypeEnv) (L : List α),
      (∀ v ∈ vs, ∀ env ∈ envs0, T (varType v env)) → (∀ env ∈ envs, env ∈ envs0) →
      (∀ x ∈ L, Q x) → TreeOK Q U T (splitTree base refine pays vs envs L)
  | [], envs, L, _, _, h => by simpa [splitTree] using hbase envs L h
  | v :: vs, envs, L, hT, he, h => by
    have hT' : ∀ w ∈ vs, ∀ env ∈ envs0, T (varType w env) :=
      fun w hw => hT w (List.mem_cons_of_mem _ hw)
    simp only [splitTree]
    split
    · exact treeOK_splitTree envs0 hbase hrefine vs envs L hT' he h
    · split
      · simp only [TreeOK]
        rw [casesOK_iff]
        intro b hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
        obtain ⟨⟨env, henv, e1⟩, h2⟩ := mem_groupsOf' hg
        refine ⟨?_, treeOK_splitTree envs0 hbase hrefine vs g.2 _ hT'
          (fun e he' => he e (h2 e he')) ?_⟩
        · dsimp only; rw [e1]; exact hT v (List.mem_cons_self ..) env (he env henv)
        · intro x' hx'
          obtain ⟨o, ho, hoe⟩ := List.mem_filterMap.1 hx'
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
          exact hrefine _ _ x x' (h x hx) hoe
      · exact treeOK_splitTree envs0 hbase hrefine vs envs L hT' he h

end

/-! ### The dispatch tree -/

section
variable {Q : Item → Prop} {U : Var → List EntityUID → Prop} {T : EntityType → Prop}

theorem forall_filterMap_restrict (hQr : ∀ keep x x', Q x → restrictItem keep x = some x' → Q x')
    {all : List Item} (hall : ∀ x ∈ all, Q x) (keep : List Bool) :
    ∀ x ∈ all.filterMap (restrictItem keep), Q x := by
  intro x' hx'
  obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.1 hx'
  exact hQr keep x x' (hall x hx) hxe

/-- Every action of a class of `classList envs all` is an action of `envs`. -/
theorem classList_actions {envs : List TypeEnv} {all : List Item} {g : List (EntityUID × List Item)}
    (hg : g ∈ classList envs all) : ∀ u ∈ g.map Prod.fst, u ∈ envActions envs := by
  intro u hu
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
  exact (mem_perAction (Dec.classList_sub hg p hp)).1

/-- For all environments `envs` and items `all` such that every item of `all` satisfies `Q`,
    `Q` is kept by `restrictItem`, the uid that `pinOf v` returns on the policy of an item that
    satisfies `Q` gives a list `[u]` that satisfies `U v`, the actions of every class of
    `classList envs all` satisfy `U .action`, and the types of
    the principal and the resource of every environment of `envs` satisfy `T`, the dispatch
    tree `DecisionPath.decisionTree envs all` satisfies `TreeOK Q U T`. -/
theorem treeOK_decisionTree {envs : List TypeEnv} {all : List Item} (hall : ∀ x ∈ all, Q x)
    (hQr : ∀ keep x x', Q x → restrictItem keep x = some x' → Q x')
    (hpin : ∀ v x u, Q x → pinOf v x.2.1 = some u → U v [u])
    (hRa : ∀ g ∈ classList envs all, U .action (g.map Prod.fst))
    (hT : ∀ v ∈ splitVars, ∀ env ∈ envs, T (varType v env)) :
    TreeOK Q U T (decisionTree envs all) := by
  have hpin' : ∀ v (x : Item) u, Q x → pinOf v ((fun it : Item => it.2.1) x) = some u → U v [u] :=
    hpin
  have hrefine : ∀ keep genvs (x x' : Item), Q x → refineItem keep genvs x = some x' → Q x' :=
    fun keep _ x x' h e => hQr keep x x' h e
  have hcls := hRa
  have hitems : ∀ g ∈ classList envs all, ∀ x ∈ classItems envs all g, Q x := by
    intro g hg
    rw [classList_items envs all g hg]
    exact forall_filterMap_restrict hQr hall _
  have henvs : ∀ (us : List EntityUID), ∀ env ∈ envsOf envs us, env ∈ envs :=
    fun us env he => (List.mem_filter.1 he).1
  dsimp only [decisionTree]
  split
  · simp only [TreeOK]
    rw [classesOK_iff]
    intro b hb
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
    refine ⟨hcls g hg, ?_⟩
    refine treeOK_splitTree envs (fun envs' L hL => ?_) hrefine splitVars _ _ hT
      (henvs _) (hitems g hg)
    exact treeOK_branchTree _ _ _ envs' hpin' fun x hx => hL x ((sortByCost_perm L).mem_iff.1 hx)
  · unfold factoredTree
    have hH : ∀ x ∈ all.filter (fun it => (sharedPositions envs all (classList envs all)).contains it.1),
        Q x := fun x hx => hall x (List.mem_filter.1 hx).1
    refine ⟨treeOK_phaseTree _ envs hpin' _ fun x hx => hH x (mem_runForbids hx), ?_,
      treeOK_phaseTree _ envs hpin' _ fun x hx => hH x (mem_runPermits hx), trivial⟩
    simp only [TreeOK]
    rw [classesOK_iff]
    intro b hb
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
    refine ⟨hcls g hg, ?_⟩
    refine treeOK_splitTree envs (fun envs' L hL => ?_) hrefine splitVars _ _ hT
      (henvs _) (hitems g hg)
    refine treeOK_branchFall _ _ _ envs' hpin' fun x hx => ?_
    exact (List.mem_filter.1 ((sortByCost_perm _).mem_iff.1 hx)).1 |> hL x

/-- For all environments `envs` and items `all` under the hypotheses of `treeOK_decisionTree`,
    where moreover the block of every item that satisfies `Q` satisfies `CodeOK P U T`, the code
    `DecisionPath.lowerItems envs all` satisfies `CodeOK P U T`. -/
theorem codeOK_lowerItems {P : MTypedExpr → Prop} {envs : List TypeEnv} {all : List Item}
    (hall : ∀ x ∈ all, Q x)
    (hQr : ∀ keep x x', Q x → restrictItem keep x = some x' → Q x')
    (hpin : ∀ v x u, Q x → pinOf v x.2.1 = some u → U v [u])
    (hRa : ∀ g ∈ classList envs all, U .action (g.map Prod.fst))
    (hT : ∀ v ∈ splitVars, ∀ env ∈ envs, T (varType v env))
    (hblk : ∀ x, Q x → CodeOK P U T (block x)) :
    CodeOK P U T (lowerItems envs all) :=
  codeOK_lowerTree block hblk _ (treeOK_decisionTree hall hQr hpin hRa hT)

/-- For all environments `envs` and items `all` under the hypotheses of `codeOK_lowerItems`,
    where moreover `U` is `UnionClosed`, the codes `DecisionPath.lowerItems envs all` and
    `DecisionPath.codeOfItems envs all` satisfy `CodeOK P U T`. -/
theorem codeOK_codeOfItems {P : MTypedExpr → Prop} {envs : List TypeEnv} {all : List Item}
    (hall : ∀ x ∈ all, Q x)
    (hQr : ∀ keep x x', Q x → restrictItem keep x = some x' → Q x')
    (hpin : ∀ v x u, Q x → pinOf v x.2.1 = some u → U v [u])
    (hRa : ∀ g ∈ classList envs all, U .action (g.map Prod.fst))
    (hU : UnionClosed U)
    (hT : ∀ v ∈ splitVars, ∀ env ∈ envs, T (varType v env))
    (hblk : ∀ x, Q x → CodeOK P U T (block x)) :
    CodeOK P U T (lowerItems envs all) ∧ CodeOK P U T (codeOfItems envs all) := by
  have h := codeOK_lowerItems hall hQr hpin hRa hT hblk
  exact ⟨h, codeOK_mergeAction hU h⟩

end

end CedarcProofs.SzD
