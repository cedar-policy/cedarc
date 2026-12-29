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

import CedarcProofs.TypingActionFF
import CedarcProofs.Size.Decision.Inst

/-!
# Instruction bound of the decision program weighted by the action scopes

The decision path copies an item into each class of actions where its typing, restricted to
the environments of the class, is not `false` everywhere (`restrictItem`). When the typing of
each item is `false` in every environment where its action scope does not hold (`ScopeFF`,
which `TypingFF.mergedIn_annFF` proves for the typings of `mergedIn`), the classes where an
item is kept serve at most `actW envs p` environments, for `p` the policy of the item.

* `lowerItems_boundW`: the code `DecisionPath.lowerItems envs all` of items with distinct ids
  that satisfy `ScopeFF` has at most `Σ (5 * mnodes m + 12) * max 1 (actW envs p) + 11 * E + 2`
  instructions, the sum over the items with policy `p` and typing `m`.
-/

open Cedar.Spec Cedar.Validation

namespace Cedarc.Pass

open Cedarc.IR Cedarc.Compiler Cedarc.Merged

/-- The typing of the item is typed `false` at every environment of `envs` where the action
    scope of its policy does not hold for the action of the environment. -/
def ScopeFF (envs : List TypeEnv) (it : Item) : Prop :=
  ∀ x ∈ envs.zip it.2.2.anns, actionHolds x.1.acts x.1.reqty.action it.2.1.actionScope = false →
    DecisionPath.annFF x.2 = true

/-- The environments of the class `g` among `envs`, as a mask. -/
def keepOf (envs : List TypeEnv) (g : List (EntityUID × List Item)) : List Bool :=
  envs.map fun env => (g.map Prod.fst).contains env.reqty.action

theorem mem_zip_map_left {α β γ : Type} {f : α → β} {b : β} {c : γ} :
    ∀ {l : List α} {l' : List γ}, (b, c) ∈ (l.map f).zip l' → ∃ a, (a, c) ∈ l.zip l' ∧ f a = b
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, c' :: l', h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨a, by simp, rfl⟩
    · obtain ⟨a', h', hf⟩ := mem_zip_map_left h
      exact ⟨a', List.mem_cons_of_mem _ h', hf⟩

theorem zip_map_left_mem {α β γ : Type} {f : α → β} {a : α} {c : γ} :
    ∀ {l : List α} {l' : List γ}, (a, c) ∈ l.zip l' → (f a, c) ∈ (l.map f).zip l'
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a' :: l, c' :: l', h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]
    rcases h with ⟨rfl, rfl⟩ | h
    · exact .inl rfl
    · exact .inr (zip_map_left_mem h)

theorem mem_pick_map {f : TypeEnv → Bool} {a : Ann} {envs : List TypeEnv} {anns : List Ann}
    (h : a ∈ Merged.pick (envs.map f) anns) : ∃ env, (env, a) ∈ envs.zip anns ∧ f env = true := by
  unfold Merged.pick at h
  obtain ⟨⟨b, a'⟩, hm, he⟩ := List.mem_filterMap.1 h
  simp only at he
  split at he
  · rename_i hb
    cases he
    obtain ⟨env, henv, hf⟩ := mem_zip_map_left hm
    exact ⟨env, henv, hf.trans hb⟩
  · cases he

theorem pick_map_mem {f : TypeEnv → Bool} {a : Ann} {env : TypeEnv} {envs : List TypeEnv}
    {anns : List Ann} (h : (env, a) ∈ envs.zip anns) (hf : f env = true) :
    a ∈ Merged.pick (envs.map f) anns := by
  unfold Merged.pick
  refine List.mem_filterMap.2 ⟨(f env, a), zip_map_left_mem h, ?_⟩
  simp [hf]

/-- An item kept on the environments of `envs` where `f` holds has an environment there where
    its typing is not typed `false`. -/
theorem kept_witness {f : TypeEnv → Bool} {envs : List TypeEnv} {it : Item}
    (h : (DecisionPath.restrictItem (envs.map f) it).isSome = true) :
    ∃ env a, (env, a) ∈ envs.zip it.2.2.anns ∧ f env = true ∧ DecisionPath.annFF a = false := by
  unfold DecisionPath.restrictItem at h
  split at h
  · simp at h
  · rename_i hall
    simp only [List.all_eq_true, not_forall] at hall
    obtain ⟨a, ha, hff⟩ := hall
    obtain ⟨env, he, hf⟩ := mem_pick_map ha
    exact ⟨env, a, he, hf, by simpa using hff⟩

theorem kept_of_witness {f : TypeEnv → Bool} {envs : List TypeEnv} {it : Item} {env : TypeEnv}
    {a : Ann} (hm : (env, a) ∈ envs.zip it.2.2.anns) (hf : f env = true)
    (ha : DecisionPath.annFF a = false) :
    (DecisionPath.restrictItem (envs.map f) it).isSome = true := by
  unfold DecisionPath.restrictItem
  split
  · rename_i hall
    have := List.all_eq_true.1 hall a (pick_map_mem hm hf)
    rw [ha] at this
    cases this
  · rfl

theorem restrictItem_fst {keep : List Bool} {it it' : Item}
    (h : DecisionPath.restrictItem keep it = some it') : it'.1 = it.1 := by
  unfold DecisionPath.restrictItem at h
  split at h
  · cases h
  · cases h; rfl

theorem restrictItem_nodes {keep : List Bool} {it it' : Item}
    (h : DecisionPath.restrictItem keep it = some it') : mnodes it'.2.2 = mnodes it.2.2 := by
  unfold DecisionPath.restrictItem at h
  split at h
  · cases h
  · cases h; simp only [mnodes, Proof.Merged.untyped_restrict]

/-- An item kept where `f` holds and that satisfies `ScopeFF` may hold for the action of some
    environment where `f` holds. -/
theorem kept_mayHold {f : TypeEnv → Bool} {envs : List TypeEnv} {it : Item}
    (hff : ScopeFF envs it) (h : (DecisionPath.restrictItem (envs.map f) it).isSome = true) :
    ∃ env ∈ envs, f env = true ∧ mayHold envs env.reqty.action it = true := by
  obtain ⟨env, a, hm, hf, ha⟩ := kept_witness h
  have hh : actionHolds env.acts env.reqty.action it.2.1.actionScope = true := by
    cases hc : actionHolds env.acts env.reqty.action it.2.1.actionScope
    · have := hff (env, a) hm hc
      rw [ha] at this
      cases this
    · rfl
  have he : env ∈ envs := (List.of_mem_zip hm).1
  exact ⟨env, he, hf, List.any_eq_true.2 ⟨env, he, by simp [hh]⟩⟩

/-! ### Classes of actions of the decision path -/

theorem classList_key {envs : List TypeEnv} {all : List Item} {g : List (EntityUID × List Item)}
    (hg : g ∈ DecisionPath.classList envs all) {p q : EntityUID × List Item} (hp : p ∈ g)
    (hq : q ∈ g) : DecisionPath.classKey p.2 = DecisionPath.classKey q.2 := by
  unfold DecisionPath.classList at hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  have hg' := (largestLast_perm _ _).mem_iff.1 hg0
  rw [groupByKey_key _ _ g0 hg' p hp, groupByKey_key _ _ g0 hg' q hq]

theorem classList_mem {envs : List TypeEnv} {all : List Item} {g : List (EntityUID × List Item)}
    (hg : g ∈ DecisionPath.classList envs all) {p : EntityUID × List Item} (hp : p ∈ g) :
    p ∈ DecisionPath.perAction envs all := by
  unfold DecisionPath.classList at hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact groupByKey_sub _ ((largestLast_perm _ _).mem_iff.1 hg0) hp

theorem classList_ne {envs : List TypeEnv} {all : List Item} {g : List (EntityUID × List Item)}
    (hg : g ∈ DecisionPath.classList envs all) :
    ∃ u ∈ g.map Prod.fst, ∃ env ∈ envs, env.reqty.action = u := by
  have hne : g ≠ [] := by
    unfold DecisionPath.classList at hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact groupByKey_ne _ ((largestLast_perm _ _).mem_iff.1 hg0)
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
  have := (DecisionPath.mem_perAction (classList_mem hg hp)).1
  simp only [envActions, List.mem_eraseDups, List.mem_map] at this
  obtain ⟨env, he, hea⟩ := this
  exact ⟨p.1, List.mem_map_of_mem hp, env, he, hea⟩

theorem classList_nodup (envs : List TypeEnv) (all : List Item) :
    ((DecisionPath.classList envs all).map fun g => g.map Prod.fst).flatten.Nodup := by
  unfold DecisionPath.classList
  generalize hper : DecisionPath.perAction envs all = per
  have hfst : per.map Prod.fst = envActions envs := by
    rw [← hper]; simp [DecisionPath.perAction, List.map_map, Function.comp_def]
  generalize hG : groupByKey (fun p : EntityUID × List Item => DecisionPath.classKey p.2) per = G
  have hperm : ((G.map (·.2)).flatten).Perm per := by rw [← hG]; exact groupByKey_perm _ per
  have h1 : (((largestLast (·.2.length) G).map (·.2)).map fun g => g.map Prod.fst).flatten =
      (((largestLast (·.2.length) G).map (·.2)).flatten).map Prod.fst := by
    rw [List.map_flatten]
  rw [h1]
  have hl := largestLast_perm (fun g : _ × List (EntityUID × List Item) => g.2.length) G
  have h2 := (((hl.map Prod.snd).flatten).trans hperm).map Prod.fst
  refine h2.nodup_iff.2 ?_
  rw [hfst]; exact envActions_nodup envs

/-- If an item with an id that no other item of `all` has is kept in a class `g` of
    `classList envs all`, and every item satisfies `ScopeFF`, then it may hold for every action
    of the class. -/
theorem classList_mayHold {envs : List TypeEnv} {all : List Item} (hnd : (all.map (·.1)).Nodup)
    (hff : ∀ it ∈ all, ScopeFF envs it) {g : List (EntityUID × List Item)}
    (hg : g ∈ DecisionPath.classList envs all) {it : Item} (hit : it ∈ all)
    (hk : (DecisionPath.restrictItem (keepOf envs g) it).isSome = true) {a' : EntityUID}
    (ha' : a' ∈ g.map Prod.fst) : mayHold envs a' it = true := by
  obtain ⟨env, a, hm, hf, ha⟩ := kept_witness hk
  simp only [List.contains_iff_mem] at hf
  obtain ⟨p, hp, hpa⟩ := List.mem_map.1 hf
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha'
  have hP := (DecisionPath.mem_perAction (classList_mem hg hp)).2
  have hQ := (DecisionPath.mem_perAction (classList_mem hg hq)).2
  have hkey := classList_key hg hp hq
  -- the item is kept for the action of `p`
  have hkp : (DecisionPath.restrictItem
      (envs.map fun env => [p.1].contains env.reqty.action) it).isSome = true :=
    kept_of_witness hm (by simp [hpa]) ha
  obtain ⟨it1, hit1⟩ := Option.isSome_iff_exists.1 hkp
  have hid : it.1 ∈ p.2.map (·.1) := by
    rw [hP]
    exact List.mem_map.2 ⟨it1, List.mem_filterMap.2 ⟨it, hit, hit1⟩, restrictItem_fst hit1⟩
  have hid' : it.1 ∈ q.2.map (·.1) := by
    have e : ∀ L : List Item, L.map (·.1) = (DecisionPath.classKey L).map (·.1) := by
      intro L; simp [DecisionPath.classKey, List.map_map, Function.comp_def]
    rw [e] at hid ⊢
    rwa [← hkey]
  rw [hQ] at hid'
  obtain ⟨it2, hit2, hid2⟩ := List.mem_map.1 hid'
  obtain ⟨it0, hit0, hr0⟩ := List.mem_filterMap.1 hit2
  have h0 : it0 = it := List.inj_on_of_nodup_map hnd hit0 hit ((restrictItem_fst hr0).symm.trans hid2)
  subst h0
  have hkq : (DecisionPath.restrictItem
      (envs.map fun env => [q.1].contains env.reqty.action) it0).isSome = true := by
    rw [hr0]; rfl
  obtain ⟨env', he', hf', hm'⟩ := kept_mayHold (hff it0 hit) hkq
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf'
  rw [← hf']
  exact hm'

/-- The classes of `classList envs all` where an item is kept serve at most `actW` environments. -/
theorem classList_width_le {envs : List TypeEnv} {all : List Item} (hnd : (all.map (·.1)).Nodup)
    (hff : ∀ it ∈ all, ScopeFF envs it) {it : Item} (hit : it ∈ all) :
    ((DecisionPath.classList envs all).map fun g =>
      if (DecisionPath.restrictItem (keepOf envs g) it).isSome then
        width (IR.envsOf envs (g.map Prod.fst)) else 0).sum ≤ actW envs it.2.1 := by
  let M : TypeEnv → Bool := fun env => mayHold envs env.reqty.action it
  have hW : actW envs it.2.1 = (envs.filter M).length := rfl
  have h1 := sum_le_sum (l := DecisionPath.classList envs all)
    (g := fun g => if (DecisionPath.restrictItem (keepOf envs g) it).isSome then
        width (IR.envsOf envs (g.map Prod.fst)) else 0)
    (h := fun g => ((envs.filter M).filter fun env =>
      (g.map Prod.fst).contains env.reqty.action).length)
    (fun g hg => by
      split
      · rename_i hk
        have hf : ((envs.filter M).filter fun env => (g.map Prod.fst).contains env.reqty.action) =
            IR.envsOf envs (g.map Prod.fst) := by
          rw [List.filter_filter]
          unfold IR.envsOf
          apply List.filter_congr
          intro env _
          cases hcon : (g.map Prod.fst).contains env.reqty.action
          · simp
          · have ha' : env.reqty.action ∈ g.map Prod.fst := by simpa using hcon
            have := classList_mayHold hnd hff hg hit hk ha'
            simp [M, this]
        rw [hf]
        obtain ⟨u, hu, env, he, rfl⟩ := classList_ne hg
        have : env ∈ IR.envsOf envs (g.map Prod.fst) := by simp [IR.envsOf, he, hu]
        have := List.length_pos_of_mem this
        simp only [width]
        exact le_of_eq (Nat.max_eq_right (by omega))
      · exact Nat.zero_le _)
  have h2 := sum_filter_le ((DecisionPath.classList envs all).map fun g env =>
      (g.map Prod.fst).contains env.reqty.action)
    (envs.filter M) (fun env _ => by
      simp only [List.map_map, Function.comp_def]
      have := sum_contains_le_count env.reqty.action
        ((DecisionPath.classList envs all).map fun g => g.map Prod.fst)
      simp only [List.map_map, Function.comp_def] at this
      have := (classList_nodup envs all).count (a := env.reqty.action)
      split at this <;> omega)
  simp only [List.map_map, Function.comp_def] at h2
  rw [hW]
  exact le_trans h1 h2

/-! ### The decision program -/

theorem restrict_filter_sum (keep : List Bool) (Q : Nat → Bool) (c : Item → Nat)
    (hc : ∀ it it', DecisionPath.restrictItem keep it = some it' → c it' = c it) :
    ∀ all : List Item,
      (((all.filterMap (DecisionPath.restrictItem keep)).filter fun it => Q it.1).map c).sum =
        ((all.filter fun it => (DecisionPath.restrictItem keep it).isSome && Q it.1).map c).sum
  | [] => rfl
  | it :: all => by
    have ih := restrict_filter_sum keep Q c hc all
    cases hr : DecisionPath.restrictItem keep it with
    | none => simp [hr, ih]
    | some it' =>
      have h1 := restrictItem_fst hr
      have h2 := hc it it' hr
      cases hq : Q it.1
      · simp [hr, ih, h1, hq]
      · simp [hr, ih, h1, hq, h2]

/-- The dispatch on the classes of actions, whose branches `mk g` have at most `K g` per
    environment of their class. -/
theorem action_boundW {envs : List TypeEnv} {all : List Item}
    (K : List (EntityUID × List Item) → Nat) (mk : List (EntityUID × List Item) → Tree Item)
    (hbr : ∀ g ∈ DecisionPath.classList envs all,
      bound (lowerTree (fun _ => DecisionPath.block) DecisionPath.block (mk g)) ≤
        width (IR.envsOf envs (g.map Prod.fst)) * K g) :
    bound (lowerTree (fun _ => DecisionPath.block) DecisionPath.block
        (.action ((DecisionPath.classList envs all).map fun g => (g.map Prod.fst, mk g)))) ≤
      ((DecisionPath.classList envs all).map fun g =>
        width (IR.envsOf envs (g.map Prod.fst)) * (K g + 2)).sum + 1 := by
  rw [lowerTree_action]
  by_cases hnil : DecisionPath.classList envs all = []
  · rw [hnil]; simp [dispatchIn, bound]
  · refine Nat.le_trans (bound_dispatchIn _ (by simpa using hnil)) ?_
    simp only [List.map_map, Function.comp_def]
    have := sum_le_sum (l := DecisionPath.classList envs all)
      (g := fun g => bound (lowerTree (fun _ => DecisionPath.block) DecisionPath.block (mk g)) + 2)
      (h := fun g => width (IR.envsOf envs (g.map Prod.fst)) * (K g + 2))
      (fun g hg => by
        have := hbr g hg
        have := one_le_width (IR.envsOf envs (g.map Prod.fst))
        rw [Nat.mul_add]
        omega)
    omega

theorem splitBranch_boundK (K : Nat) (vs : List Var) (envs : List TypeEnv) (L : List Item)
    (hL : (L.map fun it => 5 * mnodes it.2.2 + 12).sum ≤ K) :
    bound (lowerTree (fun _ => DecisionPath.block) DecisionPath.block
      (DecisionPath.splitBranch vs envs L)) ≤ width envs * (K + 1 + 4 * vs.length) :=
  splitTree_bound (blkIn := fun _ => DecisionPath.block) (blk := DecisionPath.block)
    (fun _ L => (L.map fun it => 5 * mnodes it.2.2 + 12).sum ≤ K) (K + 1)
    (fun envs L hL => by
      have := branchTree_bound (fun it : Item => it.2.1) DecisionPath.allowOf DecisionPath.stops
        (fun _ => DecisionPath.block) DecisionPath.block (fun it => 5 * mnodes it.2.2 + 8) envs
        (DecisionPath.sortByCost L) (fun it _ => block_bound it)
      show bound (lowerTree (fun _ => DecisionPath.block) DecisionPath.block
        (DecisionPath.branchTree (fun it : Item => it.2.1) DecisionPath.allowOf DecisionPath.stops
          envs (DecisionPath.sortByCost L))) ≤ _
      have hp := ((DecisionPath.sortByCost_perm L).map
        fun it : Item => 5 * mnodes it.2.2 + 12).sum_nat
      have h3 : ((DecisionPath.sortByCost L).map fun it => (5 * mnodes it.2.2 + 8) + 4).sum =
          ((DecisionPath.sortByCost L).map fun it => 5 * mnodes it.2.2 + 12).sum := rfl
      omega)
    (fun v envs L g hg hL => by
      have := restrict_size (envs.map fun env => varType v env == g.1) L
      exact Nat.le_trans this hL)
    vs envs L hL

/-- The weighted sum of the blocks of the items. -/
def wsum (envs : List TypeEnv) (all : List Item) : Nat :=
  (all.map fun it => (5 * mnodes it.2.2 + 12) * max 1 (actW envs it.2.1)).sum

theorem classes_sum_le {envs : List TypeEnv} {all : List Item} (hnd : (all.map (·.1)).Nodup)
    (hff : ∀ it ∈ all, ScopeFF envs it) (Q : Nat → Bool) :
    ((DecisionPath.classList envs all).map fun g => width (IR.envsOf envs (g.map Prod.fst)) *
      ((((DecisionPath.classItems envs all g).filter fun it => Q it.1).map
        fun it => 5 * mnodes it.2.2 + 12).sum)).sum ≤
      ((all.filter fun it => Q it.1).map fun it =>
        (5 * mnodes it.2.2 + 12) * max 1 (actW envs it.2.1)).sum := by
  let c : Item → Nat := fun it => 5 * mnodes it.2.2 + 12
  let P : List (EntityUID × List Item) → Item → Bool := fun g it =>
    (DecisionPath.restrictItem (keepOf envs g) it).isSome
  let w : List (EntityUID × List Item) → Nat := fun g => width (IR.envsOf envs (g.map Prod.fst))
  have e1 : ∀ g ∈ DecisionPath.classList envs all,
      w g * ((((DecisionPath.classItems envs all g).filter fun it => Q it.1).map c).sum) =
        w g * ((((all.filter fun it => Q it.1)).filter (P g)).map c).sum := by
    intro g hg
    rw [DecisionPath.classList_items envs all g hg]
    have := restrict_filter_sum (keepOf envs g) Q c
      (fun it it' h => by simp only [c, restrictItem_nodes h]) all
    unfold keepOf at this
    rw [this]
    simp only [P, keepOf, List.filter_filter]
  rw [List.map_congr_left e1, sum_swap P w c (all.filter fun it => Q it.1)]
  exact sum_le_sum (fun it hit => Nat.mul_le_mul_left _
    (le_trans (classList_width_le hnd hff (List.mem_filter.1 hit).1) (Nat.le_max_right _ _)))

/-- **Weighted instruction bound of the decision program.** For all environments `envs` and
    items `all` with distinct ids whose typings satisfy `ScopeFF`, the code
    `DecisionPath.lowerItems envs all` has at most `wsum envs all + 11 * envs.length + 2`
    instructions. -/
theorem lowerItems_boundW {envs : List TypeEnv} {all : List Item} (hnd : (all.map (·.1)).Nodup)
    (hff : ∀ it ∈ all, ScopeFF envs it) :
    bound (DecisionPath.lowerItems envs all) ≤ wsum envs all + 11 * envs.length + 2 := by
  have hwE := width_classes (envs := envs)
    (cs := (DecisionPath.classList envs all).map fun g => g.map Prod.fst) (classList_nodup envs all)
    (fun c hc => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
      exact classList_ne hg)
  simp only [List.map_map, Function.comp_def] at hwE
  unfold DecisionPath.lowerItems
  dsimp only [DecisionPath.decisionTree]
  split
  · rename_i hS
    have hb := action_boundW (envs := envs) (all := all)
      (fun g => ((DecisionPath.classItems envs all g).map fun it => 5 * mnodes it.2.2 + 12).sum + 9)
      (fun g => DecisionPath.splitBranch IR.splitVars (IR.envsOf envs (g.map Prod.fst))
        (DecisionPath.classItems envs all g))
      (fun g hg => by
        have := splitBranch_boundK _ IR.splitVars (IR.envsOf envs (g.map Prod.fst))
          (DecisionPath.classItems envs all g) (le_refl _)
        simpa [IR.splitVars] using this)
    have hsum := classes_sum_le hnd hff (fun _ => true)
    simp only [List.filter_true] at hsum
    have e : ((DecisionPath.classList envs all).map fun g =>
        width (IR.envsOf envs (g.map Prod.fst)) *
          (((DecisionPath.classItems envs all g).map fun it => 5 * mnodes it.2.2 + 12).sum + 9 + 2)).sum =
        ((DecisionPath.classList envs all).map fun g =>
          width (IR.envsOf envs (g.map Prod.fst)) *
            ((DecisionPath.classItems envs all g).map fun it => 5 * mnodes it.2.2 + 12).sum).sum +
        ((DecisionPath.classList envs all).map fun g =>
          width (IR.envsOf envs (g.map Prod.fst))).sum * 11 := by
      rw [← sum_map_mul, ← sum_map_add]
      congr 1
      apply List.map_congr_left
      intro g _
      rw [Nat.mul_add, Nat.mul_add]
      omega
    unfold wsum
    omega
  · rename_i hS
    generalize hSdef : DecisionPath.sharedPositions envs all (DecisionPath.classList envs all) = S
      at hS ⊢
    have hb := action_boundW (envs := envs) (all := all)
      (fun g => (((DecisionPath.classItems envs all g).filter fun it => !S.contains it.1).map
        fun it => 5 * mnodes it.2.2 + 12).sum + 8)
      (fun g => DecisionPath.splitFall S IR.splitVars (IR.envsOf envs (g.map Prod.fst))
        (DecisionPath.classItems envs all g))
      (fun g hg => by
        have := splitFall_bound S IR.splitVars (IR.envsOf envs (g.map Prod.fst))
          (DecisionPath.classItems envs all g)
          ((((DecisionPath.classItems envs all g).filter fun it => !S.contains it.1).map
            fun it => 5 * mnodes it.2.2 + 12).sum) (le_refl _)
        simpa [IR.splitVars] using this)
    have hH := branchTree_bound (fun it : Item => it.2.1) DecisionPath.allowOf DecisionPath.stops
      (fun _ => DecisionPath.block) DecisionPath.block (fun it => 5 * mnodes it.2.2 + 8) envs
      (all.filter fun it => S.contains it.1) (fun it _ => block_bound it)
    simp only [DecisionPath.branchTree, phaseTree_eq, lowerTree_seq, lowerTree_halt, bound] at hH
    have hH' : ((all.filter fun it => S.contains it.1).map fun it => (5 * mnodes it.2.2 + 8) + 4).sum
        = ((all.filter fun it => S.contains it.1).map fun it => 5 * mnodes it.2.2 + 12).sum := rfl
    unfold DecisionPath.factoredTree
    simp only [phaseTree_eq]
    simp only [lowerTree_seq, lowerTree_halt, bound]
    have hsum := classes_sum_le hnd hff (fun i => !S.contains i)
    have hdH := sum_le_sum (l := all.filter fun it => S.contains it.1)
      (g := fun it => 5 * mnodes it.2.2 + 12)
      (h := fun it => (5 * mnodes it.2.2 + 12) * max 1 (actW envs it.2.1))
      (fun it _ => Nat.le_mul_of_pos_right _ (by omega))
    have hpart := sum_filter_add (fun it : Item => S.contains it.1)
      (fun it => (5 * mnodes it.2.2 + 12) * max 1 (actW envs it.2.1)) all
    have e : ((DecisionPath.classList envs all).map fun g =>
        width (IR.envsOf envs (g.map Prod.fst)) *
          ((((DecisionPath.classItems envs all g).filter fun it => !S.contains it.1).map
            fun it => 5 * mnodes it.2.2 + 12).sum + 8 + 2)).sum =
        ((DecisionPath.classList envs all).map fun g =>
          width (IR.envsOf envs (g.map Prod.fst)) *
            (((DecisionPath.classItems envs all g).filter fun it => !S.contains it.1).map
              fun it => 5 * mnodes it.2.2 + 12).sum).sum +
        ((DecisionPath.classList envs all).map fun g =>
          width (IR.envsOf envs (g.map Prod.fst))).sum * 10 := by
      rw [← sum_map_mul, ← sum_map_add]
      congr 1
      apply List.map_congr_left
      intro g _
      rw [Nat.mul_add, Nat.mul_add]
      omega
    unfold wsum
    omega

end Cedarc.Pass

namespace CedarcProofs.SzDW

open Cedarc Cedarc.IR Cedarc.Pass Cedarc.Compiler Cedarc.Merged

/-- Returns the weighted instruction bound of the decision code of the policies `ps` over the
    environments `envs`: the sum over the policies `p` of `ps` of
    `(5 * exprNodes p.toExpr + 12) * max 1 (actW envs p)`, plus `11 * envs.length + 2`. -/
def decW (envs : List TypeEnv) (ps : Policies) : Nat :=
  (ps.map fun p => (5 * exprNodes p.toExpr + 12) * max 1 (actW envs p)).sum +
    11 * envs.length + 2

theorem scopeFF_of_mergedIn {envs : List TypeEnv}
    (hE : ∀ env ∈ envs, env.acts.contains env.reqty.action = true) {it : Item}
    (h : mergedIn it.2.1 envs = .ok it.2.2) : ScopeFF envs it := by
  intro x hx hH
  exact TypingFF.mergedIn_annFF h x hx (hE _ (List.of_mem_zip hx).1) hH

theorem index_nodup (k : Nat) (ps : List (Policy × MTypedExpr)) :
    ((index k ps).map (·.1)).Nodup := by
  rw [index_ids]; exact List.nodup_range'

theorem wsum_index {envs : List TypeEnv} {qs : Policies} {ms : List MTypedExpr}
    (h : List.Forall₂ (fun p m => mergedIn p envs = .ok m) qs ms) :
    wsum envs (index 0 (qs.zip ms)) =
      (qs.map fun p => (5 * exprNodes p.toExpr + 12) * max 1 (actW envs p)).sum := by
  have := index_sum (fun pm => (5 * mnodes pm.2 + 12) * max 1 (actW envs pm.1)) 0 (qs.zip ms)
  unfold wsum
  rw [this]
  clear this
  induction h with
  | nil => rfl
  | cons hpm _ ih =>
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ih, mergedIn_nodes hpm]

theorem decisionPolicy_actionScope (envs : List TypeEnv) (a : Policy × Merged.MTypedExpr) :
    (Steps.decisionPolicy envs a).1.actionScope = a.1.actionScope :=
  fullPolicy_actionScope envs a

theorem decPolicies_actionScope {envs : List TypeEnv} {ps : Policies}
    {ms : List Merged.MTypedExpr} (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    List.Forall₂ (fun p q => q.actionScope = p.actionScope) ps
      ((Steps.policiesAll Steps.decisionPolicy envs ps ms).map Prod.fst) := by
  induction hT with
  | nil => exact .nil
  | @cons p m ps ms _ _ ih =>
    simp only [Steps.policiesAll, List.zip_cons_cons, List.map_cons] at ih ⊢
    exact .cons (decisionPolicy_actionScope envs (p, m)) ih

theorem actW_congr (envs : List TypeEnv) {p q : Policy} (h : q.actionScope = p.actionScope) :
    actW envs q = actW envs p := by
  unfold actW; rw [h]

/-- **Weighted number of instructions of the decision program.** For all environments `envs`
    whose action schemas contain their actions, policies `ps` and typings `ms` such that
    `mergedIn p envs` returns the typing at the position of each policy `p`, the code
    `DecisionPath.lowerItems envs (SzD.decItems envs ps ms)` has at most `decW envs ps`
    instructions. -/
theorem decisionLower_boundW {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (hE : ∀ env ∈ envs, env.acts.contains env.reqty.action = true)
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    bound (DecisionPath.lowerItems envs (SzD.decItems envs ps ms)) ≤ decW envs ps := by
  obtain ⟨h1, h2, h3⟩ := OptPasses.policiesAll_inv OptPasses.decisionPolicySteps
    (fun envs a => (congrFun (congrFun OptPasses.decisionPolicySteps_run envs) a).symm) hT
  have hA := decPolicies_actionScope hT
  unfold SzD.decItems
  rw [h3]
  generalize (Steps.policiesAll Steps.decisionPolicy envs ps ms).map Prod.fst = qs at h1 h2 hA
  generalize (Steps.policiesAll Steps.decisionPolicy envs ps ms).map Prod.snd = ms' at h1 h2
  have hsub : (Steps.decisionItems envs (index 0 (qs.zip ms'))).Sublist (index 0 (qs.zip ms')) :=
    OptPasses.dropDom_sublist _ _
  have hnd := (index_nodup 0 (qs.zip ms')).sublist (hsub.map _)
  have hff : ∀ it ∈ Steps.decisionItems envs (index 0 (qs.zip ms')), ScopeFF envs it :=
    fun it hit => scopeFF_of_mergedIn hE (DecisionPath.zip_forall₂_mem h2 (index_mem (hsub.subset hit)))
  have hb := lowerItems_boundW hnd hff
  have hw : wsum envs (Steps.decisionItems envs (index 0 (qs.zip ms'))) ≤
      wsum envs (index 0 (qs.zip ms')) := sublist_sum_le _ hsub
  rw [wsum_index h2] at hw
  have hq : (qs.map fun p => (5 * exprNodes p.toExpr + 12) * max 1 (actW envs p)).sum ≤
      (ps.map fun p => (5 * exprNodes p.toExpr + 12) * max 1 (actW envs p)).sum := by
    apply sum_le_of_forall₂
    refine (forall₂_and h1 hA).imp (fun p q hpq => ?_)
    rw [actW_congr envs hpq.2]
    exact Nat.mul_le_mul_right _ (by have := hpq.1.2.2.1; omega)
  unfold decW
  omega

/-- **Weighted number of instructions of the forbids program.** Under the hypotheses of
    `decisionLower_boundW`, the code `DecisionPath.lowerItems envs (index 0 (forbidsAsPermits ps
    ms))` has at most `decW envs (ps.filter (·.effect == .forbid))` instructions. -/
theorem forbidsLower_boundW {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (hE : ∀ env ∈ envs, env.acts.contains env.reqty.action = true)
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    bound (DecisionPath.lowerItems envs (index 0 (forbidsAsPermits ps ms))) ≤
      decW envs (ps.filter (·.effect == .forbid)) := by
  have hff : ∀ it ∈ index 0 (forbidsAsPermits ps ms), ScopeFF envs it := by
    intro it hit
    have hm := index_mem hit
    unfold forbidsAsPermits at hm
    obtain ⟨⟨p, m⟩, hpm, he⟩ := List.mem_map.1 hm
    have hz := DecisionPath.zip_forall₂_mem hT (List.mem_filter.1 hpm).1
    intro x hx hH
    rw [← he] at hx hH
    exact TypingFF.mergedIn_annFF hz x hx (hE _ (List.of_mem_zip hx).1) hH
  have hb := lowerItems_boundW (index_nodup 0 _) hff
  have hw : wsum envs (index 0 (forbidsAsPermits ps ms)) =
      ((ps.filter (·.effect == .forbid)).map fun p =>
        (5 * exprNodes p.toExpr + 12) * max 1 (actW envs p)).sum := by
    have := index_sum (fun pm => (5 * mnodes pm.2 + 12) * max 1 (actW envs pm.1)) 0
      (forbidsAsPermits ps ms)
    unfold wsum
    rw [this]
    clear this hff hb
    unfold forbidsAsPermits
    rw [List.map_map]
    induction hT with
    | nil => rfl
    | cons hpm _ ih =>
      rename_i p m _ _
      have hn := mergedIn_nodes hpm
      simp only [List.zip_cons_cons, List.filter_cons]
      split
      · simp only [List.map_cons, List.sum_cons, Function.comp_def] at ih ⊢
        rw [hn, ih]
        rfl
      · exact ih
  unfold decW
  omega

theorem normMerged_actionScope (p : Policy) (m : Merged.MTypedExpr) :
    (Normalize.normMerged p m).1.actionScope = p.actionScope := by
  simp only [Normalize.normMerged, Normalize.normMergedShare]
  split
  · simp [Normalize.rassocPolicy]
  · unfold Normalize.splitPolicy
    split <;> simp [Normalize.rassocPolicy]

/-- **Weighted number of instructions of a decision block.** For all environments `envs` whose
    action schemas contain their actions, and every policy `p` that `mergedIn` types over `envs`
    with `m`, the code `DecisionPath.lowerItems envs (index 0 [Normalize.normMerged p m])` has at
    most `(5 * exprNodes p.toExpr + 12) * max 1 (actW envs p) + 11 * envs.length + 2`
    instructions. -/
theorem blockLower_boundW {envs : List TypeEnv} {p : Policy} {m : MTypedExpr}
    (hE : ∀ env ∈ envs, env.acts.contains env.reqty.action = true)
    (hm : mergedIn p envs = .ok m) :
    bound (DecisionPath.lowerItems envs (index 0 [Normalize.normMerged p m])) ≤
      (5 * exprNodes p.toExpr + 12) * max 1 (actW envs p) + 11 * envs.length + 2 := by
  obtain ⟨hN, hq⟩ := Proof.normMerged_inv hm
  have hff : ∀ it ∈ index 0 [Normalize.normMerged p m], ScopeFF envs it := by
    intro it hit
    simp only [index, List.mem_singleton] at hit
    subst hit
    exact scopeFF_of_mergedIn hE hq
  have hb := lowerItems_boundW (index_nodup 0 _) hff
  have hw : wsum envs (index 0 [Normalize.normMerged p m]) =
      (5 * exprNodes p.toExpr + 12) * max 1 (actW envs p) := by
    simp only [wsum, index, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, mergedIn_nodes hq, hN.nodes]
    rw [actW_congr envs (normMerged_actionScope p m)]
  omega

end CedarcProofs.SzDW
