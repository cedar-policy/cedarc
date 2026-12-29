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
import CedarcProofs.Size.Decision.Uids

/-!
# The measure of the dispatch tree of the decision path

We bound `Dec.decisionTreeMeas M envs all`, the measure of `decision_tree` and `lower_items`,
by `max (decTreeBound E N P) A` (`decisionTreeMeas_le`), where `E` is the number of
environments, `N` the number of items, `P` a bound on the number of nodes of the typing of
every item that the tree is built from, and `A` a bound on the measure `M.asm` of the block of
every such item. An item that the tree is built from is an item of `all` restricted to some of
the environments (`restrictItem`); the hypotheses are stated on a property `Q` of items that
holds of `all` and is kept by `restrictItem`.

The components of the measure are bounded as follows. A profile has one entry per node of the
typing (`profile_length`). A class has at most `max 1 E` leaves and there are at most `E`
classes. The measure `paysMeas L grp` of a split is at most
`max (3 * E) (max (2 * N) (max (2 * N * (3 * (P + 1))) P))`: there are at most `E` groups, each saving
is at most `3 * (P + 1)`, and the list `execOrder L g` has at most `2 * N` pairs. The measure of
`index_tree` in `branchBaseMeas M.asm zeroIT` is 0, and `blocksMeas M.asm L` is at most `A`.
-/

open Cedar.Spec Cedar.Validation
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler Cedarc.Merged Cedarc.DecisionPath

namespace CedarcProofs.SzD
open CedarcProofs

/-! ### Profiles -/

mutual
/-- For every typing `m`, the profile of `m` has one entry per node of `m`. -/
theorem profile_length : ∀ m : MTypedExpr, (profile m).length = exprNodes m.untyped
  | .lit _ _ | .var _ _ => by simp [profile, MTypedExpr.untyped, exprNodes]
  | .ite a b c _ => by
    simp only [profile, MTypedExpr.untyped, exprNodes, List.length_cons, List.length_append,
      profile_length a, profile_length b, profile_length c]; omega
  | .and a b _ | .or a b _ | .binaryApp _ a b _ => by
    simp only [profile, MTypedExpr.untyped, exprNodes, List.length_cons, List.length_append,
      profile_length a, profile_length b]; omega
  | .unaryApp _ a _ | .getAttr a _ _ | .hasAttr a _ _ | .extHasAttr a _ _ _ => by
    simp only [profile, MTypedExpr.untyped, exprNodes, List.length_cons, profile_length a]; omega
  | .set xs _ | .call _ xs _ => by
    simp only [profile, MTypedExpr.untyped, exprNodes, List.length_cons, profileList_length xs]
    omega
  | .record axs _ => by
    simp only [profile, MTypedExpr.untyped, exprNodes, List.length_cons, profileRec_length axs]
    omega

theorem profileList_length : ∀ xs : List MTypedExpr,
    (profileList xs).length = exprNodesList (MTypedExpr.untypedList xs)
  | [] => by simp [profileList, MTypedExpr.untypedList, exprNodesList]
  | x :: xs => by
    simp only [profileList, MTypedExpr.untypedList, exprNodesList, List.length_append,
      profile_length x, profileList_length xs]

theorem profileRec_length : ∀ axs : List (Attr × MTypedExpr),
    (profileRec axs).length = exprNodesRec (MTypedExpr.untypedRec axs)
  | [] => by simp [profileRec, MTypedExpr.untypedRec, exprNodesRec]
  | (_, x) :: axs => by
    simp only [profileRec, MTypedExpr.untypedRec, exprNodesRec, List.length_append,
      profile_length x, profileRec_length axs]
end

/-- For every item `it`, the profile of its typing has at most `mnodes it.2.2` entries. -/
theorem profile_length_le (it : Item) : (profile it.2.2).length ≤ mnodes it.2.2 :=
  Nat.le_of_eq (profile_length _)

/-! ### Elementary bounds -/

theorem lmax_le_of {l : List Nat} {B : Nat} (h : ∀ x ∈ l, x ≤ B) : Dec.lmax l ≤ B := by
  induction l with
  | nil => simp [Dec.lmax]
  | cons y l ih =>
    simp only [Dec.lmax, List.foldr_cons] at ih ⊢
    have := h y (List.mem_cons_self ..)
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

theorem mnodes_pos (m : MTypedExpr) : 1 ≤ mnodes m := by
  cases m <;> simp only [mnodes, MTypedExpr.untyped, exprNodes] <;> omega

theorem mflat_length_le : ∀ m : MTypedExpr, (mflat m).length ≤ mnodes m
  | .and a b _ => by
    have := mflat_length_le a; have := mflat_length_le b
    simp only [mflat, List.length_append, mnodes, MTypedExpr.untyped, exprNodes] at *
    omega
  | .lit .. | .var .. | .ite .. | .or .. | .unaryApp .. | .binaryApp .. | .getAttr ..
  | .hasAttr .. | .extHasAttr .. | .set .. | .record .. | .call .. => by
    simp only [mflat, List.length_singleton]; exact mnodes_pos _

theorem conjunctsM_length_le (m : MTypedExpr) : (conjunctsM m).length ≤ mnodes m := by
  unfold conjunctsM
  split
  · rename_i p a r c _ _ _
    have := mflat_length_le c
    simp only [mnodes, MTypedExpr.untyped, exprNodes, List.length_cons] at *
    omega
  · simp

theorem saved_le (ko ks : List Bool) : saved ko ks ≤ ko.length := by
  unfold saved
  have h1 := List.length_filter_le (fun x : Bool × Bool => x.1) ((ko.zip ks).takeWhile fun x => !x.2)
  have h2 := (List.takeWhile_sublist (fun x : Bool × Bool => !x.2) (l := ko.zip ks)).length_le
  have h3 : (ko.zip ks).length ≤ ko.length := by simp [List.length_zip]
  omega

theorem saving_le {Q : Item → Prop} {P : Nat} (hQP : ∀ x, Q x → mnodes x.2.2 ≤ P) {x : Item}
    (hx : Q x) (s : Option Item) : saving (some x) s ≤ 3 * (P + 1) := by
  cases s with
  | none => simp [saving]
  | some s =>
    simp only [saving]
    have h1 := saved_le (keptConj x) (keptConj s)
    have h2 := conjunctsM_length_le x.2.2
    have h3 := hQP x hx
    have hk : (keptConj x).length = (conjunctsM x.2.2).length := by simp [keptConj]
    omega

theorem optConj_le {Q : Item → Prop} {P : Nat} (hQP : ∀ x, Q x → mnodes x.2.2 ≤ P) :
    ∀ {o : Option Item}, (∀ x, o = some x → Q x) → Dec.optConj o ≤ P
  | none, _ => by simp [Dec.optConj]
  | some x, h => by
    simp only [Dec.optConj]
    exact Nat.le_trans (conjunctsM_length_le _) (hQP x (h x rfl))

theorem mem_execOrder {L : List Item} {l : List (Option Item)} {p : Option Item × Option Item}
    (hp : p ∈ execOrder L l) : ∃ x ∈ L, p.1 = some x ∧ p.2 ∈ l := by
  unfold execOrder at hp
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
  have hz : y ∈ L.zip l := by
    rcases List.mem_append.1 hy with h | h
    · exact (List.mem_filter.1 h).1
    · exact (List.mem_filter.1 h).1
  exact ⟨y.1, (List.of_mem_zip hz).1, rfl, (List.of_mem_zip hz).2⟩

theorem execOrder_length (L : List Item) (l : List (Option Item)) :
    (execOrder L l).length ≤ 2 * L.length := by
  unfold execOrder
  simp only [List.length_map, List.length_append]
  have h1 := List.length_filter_le (fun x : Item × Option Item => !allowOf x.1) (L.zip l)
  have h2 := List.length_filter_le (fun x : Item × Option Item => allowOf x.1) (L.zip l)
  have h3 : (L.zip l).length ≤ L.length := by simp [List.length_zip]
  omega

/-- For every property `Q` of items whose typings have at most `P` nodes, items `L` that
    satisfy `Q`, and groups `grp` at most `E` in number in which every item satisfies `Q`,
    `paysMeas L grp` is at most `max (3 * E) (max (2 * L.length) (max (2 * L.length * (3 * (P + 1)))
    P))`. -/
theorem paysMeas_le {Q : Item → Prop} {P E : Nat} (hQP : ∀ x, Q x → mnodes x.2.2 ≤ P)
    {L : List Item} (hL : ∀ x ∈ L, Q x)
    {grp : List ((EntityType × List TypeEnv) × List (Option Item))} (hE : grp.length ≤ E)
    (hg : ∀ g ∈ grp, ∀ o ∈ g.2, ∀ x, o = some x → Q x) :
    Dec.paysMeas L grp ≤ max (3 * E) (max (2 * L.length) (max (2 * L.length * (3 * (P + 1))) P)) := by
  unfold Dec.paysMeas
  have key : Dec.lmax (grp.map fun g => max (Dec.coversSum (execOrder L g.2))
      (Dec.lmax ((execOrder L g.2).map fun p => max (Dec.optConj p.1) (Dec.optConj p.2)))) ≤
      max (2 * L.length * (3 * (P + 1))) P := by
    refine lmax_le_of fun y hy => ?_
    obtain ⟨g, hgm, rfl⟩ := List.mem_map.1 hy
    have h1 : Dec.coversSum (execOrder L g.2) ≤ 2 * L.length * (3 * (P + 1)) := by
      unfold Dec.coversSum
      have := sum_le_sum (l := execOrder L g.2) (g := fun p => saving p.1 p.2)
        (h := fun _ => 3 * (P + 1)) (fun p hp => by
          obtain ⟨x, hx, e1, -⟩ := mem_execOrder hp
          rw [e1]; exact saving_le hQP (hL x hx) _)
      rw [sum_const] at this
      have h2 := Nat.mul_le_mul_right (3 * (P + 1)) (execOrder_length L g.2)
      omega
    have h2 : Dec.lmax ((execOrder L g.2).map fun p => max (Dec.optConj p.1) (Dec.optConj p.2)) ≤ P := by
      refine lmax_le_of fun z hz => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      obtain ⟨x, hx, e1, e2⟩ := mem_execOrder hp
      have a1 := optConj_le hQP (o := p.1) (fun y hy => by rw [e1] at hy; cases hy; exact hL x hx)
      have a2 := optConj_le hQP (o := p.2) (fun y hy => hg g hgm p.2 e2 y hy)
      omega
    omega
  omega

/-! ### `splitCallsMeas` -/

/-- For every invariant `Inv` of the environments and items of a call of `splitTree` that is
    kept from a call to the calls on its groups, if `mb` and `mp` are at most `B` at the calls
    whose arguments satisfy `Inv`, then `splitCallsMeas` is at most `B`. -/
theorem splitCallsMeas_le {base : List TypeEnv → List Item → Pass.Tree Item}
    {refine : List Bool → List TypeEnv → Item → Option Item}
    {pays : List Item → List LGrp → Bool} {mb : List TypeEnv → List Item → Nat}
    {mp : List Item → List LGrp → Nat} {B : Nat} (Inv : List TypeEnv → List Item → Prop)
    (hmb : ∀ envs L, Inv envs L → mb envs L ≤ B)
    (hmp : ∀ v envs L, Inv envs L →
      mp L ((groupsOf v envs).map fun g => (g, L.map (refine (envs.map (varType v · == g.1)) g.2))) ≤ B)
    (hinv : ∀ v envs L (g : EntityType × List TypeEnv), g ∈ groupsOf v envs → Inv envs L →
      Inv g.2 ((L.map (refine (envs.map (varType v · == g.1)) g.2)).filterMap id)) :
    ∀ vs envs L, Inv envs L → Dec.splitCallsMeas base refine pays mb mp vs envs L ≤ B
  | [], envs, L, h => by simp only [Dec.splitCallsMeas]; exact hmb envs L h
  | v :: vs, envs, L, h => by
    unfold Dec.splitCallsMeas
    split
    · exact splitCallsMeas_le Inv hmb hmp hinv vs envs L h
    · dsimp only
      refine Nat.max_le.2 ⟨hmp v envs L h, ?_⟩
      split
      · refine lmax_le_of fun y hy => ?_
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
        obtain ⟨g, hg, e⟩ := List.mem_map.1 x.2
        have e1 : x.1.1.2 = g.2 := by rw [← e]
        have e2 : x.1.2 = L.map (refine (envs.map (varType v · == g.1)) g.2) := by rw [← e]
        rw [e1, e2]
        exact splitCallsMeas_le Inv hmb hmp hinv vs _ _ (hinv v envs L g hg h)
      · exact splitCallsMeas_le Inv hmb hmp hinv vs envs L h

theorem groupsOf_length (v : Var) (envs : List TypeEnv) :
    (groupsOf v envs).length ≤ envs.length := by
  have h1 := groupsOf_sum v envs
  have h2 : (groupsOf v envs).length ≤ ((groupsOf v envs).map fun g => g.2.length).sum := by
    have := sum_le_sum (l := groupsOf v envs) (g := fun _ => 1) (h := fun g => g.2.length)
      (fun g hg => List.length_pos_iff.2 (groupsOf_mem hg))
    rwa [sum_one_eq_length] at this
  omega

/-! ### Leaves -/

mutual
theorem treeOK_leafItems {α : Type} {Q : α → Prop} {U : Var → List EntityUID → Prop}
    {T : EntityType → Prop} : ∀ t : Pass.Tree α, TreeOK Q U T t →
      ∀ L ∈ leafItems t, ∀ x ∈ L, Q x
  | .leaf _ _, h, L, hL => by
    simp only [leafItems, List.mem_singleton] at hL; subst hL; exact h
  | .action cs, h, L, hL => treeOK_leafItemsClasses cs h L hL
  | .typeIs _ cs, h, L, hL => treeOK_leafItemsCases cs h L hL
  | .uid v gs rest, h, L, hL => by
    simp only [leafItems, List.mem_append] at hL
    rcases hL with hL | hL
    · exact treeOK_leafItems rest h.1 L hL
    · exact treeOK_leafItemsGroups v gs h.2 L hL
  | .seq a b, h, L, hL => by
    simp only [leafItems, List.mem_append] at hL
    rcases hL with hL | hL
    · exact treeOK_leafItems a h.1 L hL
    · exact treeOK_leafItems b h.2 L hL
  | .halt, _, L, hL => by simp [leafItems] at hL

theorem treeOK_leafItemsClasses {α : Type} {Q : α → Prop} {U : Var → List EntityUID → Prop}
    {T : EntityType → Prop} : ∀ cs : List (List EntityUID × Pass.Tree α), ClassesOK Q U T cs →
      ∀ L ∈ leafItemsClasses cs, ∀ x ∈ L, Q x
  | [], _, L, hL => by simp [leafItemsClasses] at hL
  | (_, t) :: cs, h, L, hL => by
    simp only [leafItemsClasses, List.mem_append] at hL
    rcases hL with hL | hL
    · exact treeOK_leafItems t h.2.1 L hL
    · exact treeOK_leafItemsClasses cs h.2.2 L hL

theorem treeOK_leafItemsCases {α : Type} {Q : α → Prop} {U : Var → List EntityUID → Prop}
    {T : EntityType → Prop} : ∀ cs : List (EntityType × Pass.Tree α), CasesOK Q U T cs →
      ∀ L ∈ leafItemsCases cs, ∀ x ∈ L, Q x
  | [], _, L, hL => by simp [leafItemsCases] at hL
  | (_, t) :: cs, h, L, hL => by
    simp only [leafItemsCases, List.mem_append] at hL
    rcases hL with hL | hL
    · exact treeOK_leafItems t h.2.1 L hL
    · exact treeOK_leafItemsCases cs h.2.2 L hL

theorem treeOK_leafItemsGroups {α : Type} {Q : α → Prop} {U : Var → List EntityUID → Prop}
    {T : EntityType → Prop} (v : Var) : ∀ gs : List (EntityUID × Pass.Tree α), GroupsOK Q U T v gs →
      ∀ L ∈ leafItemsGroups gs, ∀ x ∈ L, Q x
  | [], _, L, hL => by simp [leafItemsGroups] at hL
  | (_, t) :: gs, h, L, hL => by
    simp only [leafItemsGroups, List.mem_append] at hL
    rcases hL with hL | hL
    · exact treeOK_leafItems t h.2.1 L hL
    · exact treeOK_leafItemsGroups v gs h.2.2 L hL
end

/-- For all variables `vs`, environments `envs` and items `L`, the tree
    `rawBranch vs envs L` has at most `max 1 envs.length` leaves. -/
theorem rawBranch_leaves : ∀ (vs : List Var) (envs : List TypeEnv) (L : List Item),
    (leafItems (rawBranch vs envs L)).length ≤ max 1 envs.length
  | [], envs, L => by simp [rawBranch, splitTree, leafItems]
  | v :: vs, envs, L => by
    simp only [rawBranch, splitTree]
    split
    · exact rawBranch_leaves vs envs L
    · split
      · simp only [leafItems]
        rw [leafItemsCases_eq, List.length_flatMap]
        simp only [List.map_map, Function.comp_def]
        have h1 := sum_le_sum (l := groupsOf v envs)
          (g := fun g => (leafItems (splitTree (fun envs L => Pass.Tree.leaf envs L) refineItem pays
            vs g.2 ((L.map (refineItem (envs.map (varType v · == g.1)) g.2)).filterMap id))).length)
          (h := fun g => g.2.length) (fun g hg => by
            have h0 := rawBranch_leaves vs g.2
              ((L.map (refineItem (envs.map (varType v · == g.1)) g.2)).filterMap id)
            simp only [rawBranch] at h0
            have := List.length_pos_iff.2 (groupsOf_mem hg)
            omega)
        have h2 := groupsOf_sum v envs
        omega
      · exact rawBranch_leaves vs envs L

theorem length_le_sum_ne {β γ : Type} : ∀ G : List (β × List γ), (∀ g ∈ G, g.2 ≠ []) →
    G.length ≤ (G.map fun g => g.2.length).sum
  | [], _ => by simp
  | g :: G, h => by
    have := length_le_sum_ne G fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := List.length_pos_iff.2 (h g (List.mem_cons_self ..))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- There are at most `envs.length` classes in `classList envs all`. -/
theorem classList_count (envs : List TypeEnv) (all : List Item) :
    (classList envs all).length ≤ envs.length := by
  unfold classList
  rw [List.length_map, (largestLast_perm _ _).length_eq]
  have h1 := length_le_sum_ne (groupByKey (fun p : EntityUID × List Item => classKey p.2)
    (perAction envs all)) fun g hg => groupByKey_ne _ hg
  have hperm := groupByKey_perm (fun p : EntityUID × List Item => classKey p.2) (perAction envs all)
  have h2 := hperm.length_eq
  rw [List.length_flatten, List.map_map] at h2
  simp only [Function.comp_def] at h2
  have h3 : (perAction envs all).length = (envActions envs).length := by simp [perAction]
  have := envActions_length_le envs
  omega

/-! ### The measure of the dispatch tree -/

/-- Returns the bound on the components of `decisionTreeMeas` other than the measures of the
    blocks, for `E` environments, `N` items and items whose typings have at most `P` nodes. -/
def decTreeBound (E N P : Nat) : Nat :=
  max P (max (E * max 1 E) (max (3 * E) (max (2 * N) (2 * N * (3 * (P + 1))))))

/-- `decTreeBound` is monotone in each of its arguments. -/
theorem decTreeBound_mono {E E' N N' P P' : Nat} (hE : E ≤ E') (hN : N ≤ N') (hP : P ≤ P') :
    decTreeBound E N P ≤ decTreeBound E' N' P' := by
  unfold decTreeBound
  have h1 : E * max 1 E ≤ E' * max 1 E' :=
    Nat.mul_le_mul hE (by omega)
  have h2 : 2 * N * (3 * (P + 1)) ≤ 2 * N' * (3 * (P' + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hN) (by omega)
  omega

/-- **The measure of the dispatch tree.** For every measure `M`, environments `envs`, items
    `all`, property `Q` of items and bounds `P` and `A`: if every item of `all` satisfies `Q`,
    `Q` is kept by `restrictItem`, the typing of every item that satisfies `Q` has at most `P`
    nodes, and `M.asm #[] 0 (DecisionPath.block x)` is at most `A` for every item `x` that
    satisfies `Q`, then `Dec.decisionTreeMeas M envs all` is at most
    `max (decTreeBound envs.length all.length P) A`. -/
theorem decisionTreeMeas_le (M : IRMeas) {envs : List TypeEnv} {all : List Item}
    {Q : Item → Prop} {P A : Nat} (hall : ∀ x ∈ all, Q x)
    (hQr : ∀ keep x x', Q x → restrictItem keep x = some x' → Q x')
    (hQP : ∀ x, Q x → mnodes x.2.2 ≤ P) (hA : ∀ x, Q x → M.asm #[] 0 (block x) ≤ A) :
    Dec.decisionTreeMeas M envs all ≤ max (decTreeBound envs.length all.length P) A := by
  generalize hD : decTreeBound envs.length all.length P = D
  have hD1 : P ≤ D := by rw [← hD]; unfold decTreeBound; omega
  have hD2 : envs.length * max 1 envs.length ≤ D := by rw [← hD]; unfold decTreeBound; omega
  have hD3 : max (3 * envs.length) (max (2 * all.length) (max (2 * all.length * (3 * (P + 1))) P)) ≤ D := by
    rw [← hD]; unfold decTreeBound; omega
  have hprof : ∀ x, Q x → (profile x.2.2).length ≤ D :=
    fun x hx => Nat.le_trans (profile_length_le x) (Nat.le_trans (hQP x hx) hD1)
  -- the items of the classes
  have hrestr : ∀ keep, ∀ x ∈ all.filterMap (restrictItem keep), Q x :=
    forall_filterMap_restrict hQr hall
  have hci : ∀ g ∈ classList envs all, ∀ x ∈ classItems envs all g, Q x := by
    intro g hg
    rw [classList_items envs all g hg]
    exact hrestr _
  have hciN : ∀ g ∈ classList envs all, (classItems envs all g).length ≤ all.length := by
    intro g hg
    rw [classList_items envs all g hg]
    exact List.length_filterMap_le _ _
  -- the invariant of the calls of `splitTree`
  let Inv : List TypeEnv → List Item → Prop := fun e L =>
    e.length ≤ envs.length ∧ L.length ≤ all.length ∧ ∀ x ∈ L, Q x
  have hinv : ∀ v e L (g : EntityType × List TypeEnv), g ∈ groupsOf v e → Inv e L →
      Inv g.2 ((L.map (refineItem (e.map (varType v · == g.1)) g.2)).filterMap id) := by
    intro v e L g hg h
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨-, h2⟩ := mem_groupsOf' hg
      have hsub : g.2.length ≤ e.length := by
        have := groupsOf_sum v e
        have := le_sum_of_mem' (List.mem_map_of_mem (f := fun g : EntityType × List TypeEnv => g.2.length) hg)
        omega
      exact Nat.le_trans hsub h.1
    · have := List.length_filterMap_le id (L.map (refineItem (e.map (varType v · == g.1)) g.2))
      simp only [List.length_map] at this
      exact Nat.le_trans this h.2.1
    · intro x' hx'
      obtain ⟨o, ho, hoe⟩ := List.mem_filterMap.1 hx'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
      exact hQr _ x x' (h.2.2 x hx) hoe
  have hmp : ∀ v e L, Inv e L → Dec.paysMeas L ((groupsOf v e).map fun g =>
      (g, L.map (refineItem (e.map (varType v · == g.1)) g.2))) ≤ D := by
    intro v e L h
    have := paysMeas_le hQP h.2.2 (E := envs.length)
      (grp := (groupsOf v e).map fun g => (g, L.map (refineItem (e.map (varType v · == g.1)) g.2)))
      (by rw [List.length_map]; exact Nat.le_trans (groupsOf_length v e) h.1)
      (fun g hg o ho x hox => by
        obtain ⟨g0, -, rfl⟩ := List.mem_map.1 hg
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ho
        exact hQr _ y x (h.2.2 y hy) hox)
    have h2 := h.2.1
    have : max (3 * envs.length) (max (2 * L.length) (max (2 * L.length * (3 * (P + 1))) P)) ≤
        max (3 * envs.length) (max (2 * all.length) (max (2 * all.length * (3 * (P + 1))) P)) := by
      have := Nat.mul_le_mul_right (3 * (P + 1)) (Nat.mul_le_mul_left 2 h2)
      omega
    omega
  have hInv0 : ∀ g ∈ classList envs all, Inv (envsOf envs (g.map Prod.fst)) (classItems envs all g) :=
    fun g hg => ⟨List.length_filter_le _ _, hciN g hg, hci g hg⟩
  have hsplit : ∀ {base : List TypeEnv → List Item → Pass.Tree Item}
      {mb : List TypeEnv → List Item → Nat}, (∀ e L, Inv e L → mb e L ≤ max D A) →
      ∀ g ∈ classList envs all, Dec.splitMeas base mb (envsOf envs (g.map Prod.fst))
        (classItems envs all g) ≤ max D A := by
    intro base mb hmb g hg
    exact splitCallsMeas_le Inv hmb (fun v e L h => Nat.le_trans (hmp v e L h) (Nat.le_max_left _ _))
      hinv splitVars _ _ (hInv0 g hg)
  have hblocks : ∀ L : List Item, (∀ x ∈ L, Q x) → Dec.blocksMeas M.asm L ≤ A := by
    intro L hL
    refine lmax_le_of fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hA x (hL x hx)
  have hphases : ∀ e L, Dec.phasesMeas Dec.zeroIT e L = 0 := by
    intro e L; simp [Dec.phasesMeas, Dec.zeroIT]
  -- the leaves
  have hleafQ : ∀ g ∈ classList envs all, ∀ L ∈ leafItems (rawOf envs all g), ∀ x ∈ L, Q x := by
    intro g hg
    have := treeOK_splitTree (Q := Q) (U := fun _ _ => True) (T := fun _ => True)
      (base := fun e L => Pass.Tree.leaf e L) (refine := refineItem) (pays := pays) envs
      (fun e L hL => hL) (fun keep _ x x' h e => hQr keep x x' h e)
      splitVars (envsOf envs (g.map Prod.fst)) (classItems envs all g) (fun _ _ _ _ => trivial)
      (fun env he => (List.mem_filter.1 he).1) (hci g hg)
    unfold rawOf
    exact treeOK_leafItems _ this
  have hleaves : (classList envs all |>.flatMap fun g => leafItems (rawOf envs all g)).length ≤
      envs.length * max 1 envs.length := by
    rw [List.length_flatMap]
    have h1 := sum_le_sum (l := classList envs all)
      (g := fun g => (leafItems (rawOf envs all g)).length) (h := fun _ => max 1 envs.length)
      (fun g _ => by
        have := rawBranch_leaves splitVars (envsOf envs (g.map Prod.fst)) (classItems envs all g)
        have := List.length_filter_le (fun env : TypeEnv => (g.map Prod.fst).contains env.reqty.action) envs
        unfold rawOf
        unfold envsOf at *
        omega)
    rw [sum_const] at h1
    have h2 := Nat.mul_le_mul_right (max 1 envs.length) (classList_count envs all)
    omega
  unfold Dec.decisionTreeMeas
  dsimp only
  refine lmax_le_of fun y hy => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- classListMeas
    refine Nat.le_trans (lmax_le_of fun z hz => ?_) (Nat.le_max_left _ _)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    refine lmax_le_of fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    rw [(mem_perAction hp).2] at hx
    exact hprof x (hrestr _ x hx)
  · exact Nat.le_trans hleaves (Nat.le_trans hD2 (Nat.le_max_left _ _))
  · refine Nat.le_trans (lmax_le_of fun z hz => ?_) (Nat.le_max_left _ _)
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hz
    obtain ⟨g, hg, hLg⟩ := List.mem_flatMap.1 hL
    refine lmax_le_of fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    exact hprof x (hleafQ g hg L hLg x hx)
  · refine Nat.le_trans (lmax_le_of fun w hw => ?_) (Nat.le_max_left _ _)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    exact hprof x (hall x hx)
  · refine lmax_le_of fun z hz => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hz
    exact hsplit (fun _ _ _ => Nat.zero_le _) g hg
  · refine lmax_le_of fun z hz => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hz
    refine hsplit (fun e L h => ?_) g hg
    simp only [Dec.branchBaseMeas, hphases]
    have := hblocks L h.2.2
    omega
  · refine lmax_le_of fun z hz => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hz
    refine hsplit (fun e L h => ?_) g hg
    simp only [Dec.fallBaseMeas, Dec.branchBaseMeas, hphases]
    refine Nat.le_trans (Nat.max_le.2 ⟨hblocks _ fun x hx => ?_, Nat.zero_le _⟩) (Nat.le_max_right _ _)
    exact h.2.2 x (List.mem_filter.1 hx).1

end CedarcProofs.SzD
