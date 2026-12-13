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
  CedarcSpec.Thm.Pass.Order — the dispatch tree has a meaning without early exit
  (`Semantics/TreeSem.lean`, `holds`), and its lowering with early exit computes it.

  Two kinds of lemma, which share no hypothesis about the decision rule:

  * on the tree: `holdsClasses_spec`, `holdsCases_spec`, `holdsGroups_spec` say that the
    meaning of a node is the meaning of the child the request selects, whatever the
    property `q`, and
    `holds_indexTree` that the tree of `indexTree` means "some item of the list has `q`",
    for the items whose pinned UID is the request's (`Exec/IR.lean`, `pinOf`).
    The decision is a statement about these meanings only (`Thm/Pass/DecisionTree.lean`).
  * on the lowering: `lowerTree_phase`. A tree of leaves, `uid` nodes and `seq` nodes
    (`Phased`) whose items end the run if satisfied and otherwise leave the stack and
    the slots runs as its meaning says: it halts with the result of the phase if the tree
    holds, and otherwise leaves the stack and the slots. This is where an OR short-circuits:
    the code of `seq a b` does not run `b` if `a` ends the run, and the meaning
    of `seq a b` is the same either way. Which phase runs first is not here; it is the
    shape of the leaf (`branchTree`, `Thm/Pass/DecisionTree.lean`).

  Not a `module`, like `Blocks.lean`.
-/
import CedarcSpec.Semantics.TreeSem
import CedarcSpec.Exec.Schedule
import CedarcSpec.Thm.Pass.Blocks
import CedarcSpec.Thm.Pass.Pinned
import CedarcSpec.Thm.Pass.Tree

open Cedarx

namespace Cedarc.Pass
open Cedar.Spec Cedar.Data Cedar.Validation Cedar.Thm
open Cedarc.IR Cedarx.InstrSem

/-! ### The selection of a node -/

/-- The meaning of an `action` node is that of the child of the class that holds the
    request's action, if some class does. -/
theorem holdsClasses_spec {α : Type} {req : Request} :
    ∀ (cs : List (List EntityUID × Tree α)), (∃ g ∈ cs, req.action ∈ g.1) →
      ∃ g ∈ cs, req.action ∈ g.1 ∧ ∀ q : α → Prop, (holdsClasses req q cs ↔ holds req q g.2)
  | [], ⟨_, h, _⟩ => by simp at h
  | (us, t) :: cs, ⟨g, hg, hu⟩ => by
    by_cases ha : req.action ∈ us
    · refine ⟨(us, t), by simp, ha, ?_⟩
      have hc : us.contains req.action = true := List.contains_iff_mem.2 ha
      intro q
      simp only [holdsClasses, hc, Bool.or_true, ite_true]
    · have h' : ∃ g ∈ cs, req.action ∈ g.1 := by
        rcases List.mem_cons.1 hg with rfl | hg
        · exact absurd hu ha
        · exact ⟨g, hg, hu⟩
      obtain ⟨g', hg', hu', hiff⟩ := holdsClasses_spec (req := req) cs h'
      have hne : cs.isEmpty = false := by
        cases cs with
        | nil => simp at h'
        | cons => rfl
      have hc : us.contains req.action = false := by simpa using ha
      refine ⟨g', List.mem_cons_of_mem _ hg', hu', fun q => ?_⟩
      simp only [holdsClasses, hne, hc, Bool.or_self, Bool.false_eq_true, ite_false]
      exact hiff q

/-- The meaning of a `typeIs` node is that of the child of the case of the request's
    type, if there is one. -/
theorem holdsCases_spec {α : Type} {req : Request} {ty : EntityType} :
    ∀ (cs : List (EntityType × Tree α)), (∃ g ∈ cs, g.1 = ty) →
      ∃ g ∈ cs, g.1 = ty ∧ ∀ q : α → Prop, (holdsCases req q ty cs ↔ holds req q g.2)
  | [], ⟨_, h, _⟩ => by simp at h
  | (t, c) :: cs, ⟨g, hg, hu⟩ => by
    by_cases ha : t = ty
    · refine ⟨(t, c), by simp, ha, fun q => ?_⟩
      simp [holdsCases, ha]
    · have h' : ∃ g ∈ cs, g.1 = ty := by
        rcases List.mem_cons.1 hg with rfl | hg
        · exact absurd hu ha
        · exact ⟨g, hg, hu⟩
      obtain ⟨g', hg', hu', hiff⟩ := holdsCases_spec (req := req) (ty := ty) cs h'
      have hne : cs.isEmpty = false := by
        cases cs with
        | nil => simp at h'
        | cons => rfl
      have hc : (t == ty) = false := by simpa using ha
      refine ⟨g', List.mem_cons_of_mem _ hg', hu', fun q => ?_⟩
      simp only [holdsCases, hne, hc, Bool.or_self, Bool.false_eq_true, ite_false]
      exact hiff q

/-- The groups of the keys `ks`, each a leaf of the items of `xs` with that key, mean:
    `u` is a key, and some item of `xs` with the key `u` has `q`. -/
theorem holdsGroups_map {α : Type} {req : Request} {q : α → Prop} {u : EntityUID}
    (key : α → Option EntityUID) (xs : List α) (envs : List TypeEnv) :
    ∀ (ks : List EntityUID),
      holdsGroups req q u (ks.map fun k => (k, Tree.leaf envs (xs.filter fun x => key x == some k))) ↔
        u ∈ ks ∧ ∃ it ∈ xs.filter (fun x => key x == some u), q it
  | [] => by simp [holdsGroups]
  | k :: ks => by
    by_cases hk : k = u
    · subst hk
      simp [holdsGroups, holds]
    · have hk' : (k == u) = false := by simpa using hk
      simp only [List.map_cons, holdsGroups, hk', Bool.false_eq_true, ite_false,
        holdsGroups_map key xs envs ks, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1.symm hk
        · exact ⟨h1, h2⟩

/-- The groups of `pinnedGroups`, each a leaf, mean: some item of `xs` pinned to `u` has `q`. -/
theorem holdsGroups_pinned {α : Type} {req : Request} {q : α → Prop} {u : EntityUID}
    (key : α → Option EntityUID) (xs : List α) (envs : List TypeEnv) :
    holdsGroups req q u ((pinnedGroups key xs).map fun g => (g.1, Tree.leaf envs g.2)) ↔
      ∃ it ∈ xs.filter (fun x => key x == some u), q it := by
  have hmap : (pinnedGroups key xs).map (fun g => (g.1, Tree.leaf envs g.2)) =
      ((xs.filterMap key).eraseDups).map
        (fun k => (k, Tree.leaf envs (xs.filter fun x => key x == some k))) := by
    simp [pinnedGroups, List.map_map, Function.comp_def]
  rw [hmap, holdsGroups_map key xs envs]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨it, hit, -⟩ := h
    obtain ⟨hx, hk⟩ := List.mem_filter.1 hit
    rw [List.mem_eraseDups, List.mem_filterMap]
    exact ⟨it, hx, by simpa using hk⟩


/-! ### The code of a node runs the child its meaning selects -/

/-- The code of an `action` node (`dispatchIn` of the code of each class) runs the class
    the meaning of the node selects. -/
theorem dispatchIn_exec_sel {α : Type} {req : Request} {es : Entities} (code : List EntityUID × Tree α → Code) :
    ∀ (cs : List (List EntityUID × Tree α)), (∃ g ∈ cs, req.action ∈ g.1) →
      ∃ g ∈ cs, req.action ∈ g.1 ∧ (∀ q : α → Prop, (holdsClasses req q cs ↔ holds req q g.2)) ∧
        ∀ t f, (dispatchIn (cs.map fun g => (g.1, code g))).exec req es t f =
          (code g).exec req es t f
  | [], ⟨_, h, _⟩ => by simp at h
  | (us, t) :: cs, ⟨g, hg, hu⟩ => by
    by_cases ha : req.action ∈ us
    · have hc : us.contains req.action = true := List.contains_iff_mem.2 ha
      refine ⟨(us, t), by simp, ha, fun q => ?_, fun tt f => ?_⟩
      · simp only [holdsClasses, hc, Bool.or_true, ite_true]
      · cases cs with
        | nil => rfl
        | cons b rest => simp [dispatchIn, Code.exec, entityVar, varUid, ha]
    · have h' : ∃ g ∈ cs, req.action ∈ g.1 := by
        rcases List.mem_cons.1 hg with rfl | hg
        · exact absurd hu ha
        · exact ⟨g, hg, hu⟩
      obtain ⟨g', hg', hu', hiff, hx⟩ := dispatchIn_exec_sel (es := es) code cs h'
      have hc : us.contains req.action = false := by simpa using ha
      refine ⟨g', List.mem_cons_of_mem _ hg', hu', fun q => ?_, fun tt f => ?_⟩
      · cases cs with
        | nil => simp at h'
        | cons b rest =>
          simp only [holdsClasses, List.isEmpty_cons, hc, Bool.or_self, Bool.false_eq_true,
            ite_false]
          exact hiff q
      · cases cs with
        | nil => simp at h'
        | cons b rest =>
          have := hx tt f
          simp only [List.map_cons, dispatchIn, Code.exec, entityVar, varUid, hc,
            Bool.false_eq_true, ite_false] at this ⊢
          exact this

/-- The code of a `typeIs` node (`typeChain` of the code of each case) runs the case the
    meaning of the node selects. -/
theorem typeChain_exec_sel {α : Type} {req : Request} {es : Entities} {v : Var} {u : EntityUID}
    (hu : entityVar req v = some u) (code : Tree α → Code) :
    ∀ (cs : List (EntityType × Tree α)), (∃ g ∈ cs, g.1 = u.ty) →
      ∃ g ∈ cs, g.1 = u.ty ∧ (∀ q : α → Prop, (holdsCases req q u.ty cs ↔ holds req q g.2)) ∧
        ∀ t f, (typeChain v (cs.map fun g => (g.1, code g.2))).exec req es t f =
          (code g.2).exec req es t f
  | [], ⟨_, h, _⟩ => by simp at h
  | (k, c) :: cs, ⟨g, hg, hk⟩ => by
    by_cases ha : k = u.ty
    · refine ⟨(k, c), by simp, ha, fun q => ?_, fun tt f => ?_⟩
      · simp [holdsCases, ha]
      · cases cs with
        | nil => rfl
        | cons b rest => simp [typeChain, Code.exec, hu, ha]
    · have h' : ∃ g ∈ cs, g.1 = u.ty := by
        rcases List.mem_cons.1 hg with rfl | hg
        · exact absurd hk ha
        · exact ⟨g, hg, hk⟩
      obtain ⟨g', hg', hk', hiff, hx⟩ := typeChain_exec_sel (es := es) hu code cs h'
      have hc : (k == u.ty) = false := by simpa using ha
      refine ⟨g', List.mem_cons_of_mem _ hg', hk', fun q => ?_, fun tt f => ?_⟩
      · cases cs with
        | nil => simp at h'
        | cons b rest =>
          simp only [holdsCases, List.isEmpty_cons, hc, Bool.or_self, Bool.false_eq_true,
            ite_false]
          exact hiff q
      · cases cs with
        | nil => simp at h'
        | cons b rest =>
          have := hx tt f
          simp only [List.map_cons, typeChain, Code.exec, hu, hc, Bool.false_eq_true,
            ite_false] at this ⊢
          exact this

/-! ### The tree of the items pinned to a UID -/

/-- The tree `indexTree` builds means "some item of the list has `q`", for the items that
    are satisfied (`q`) only on a request whose `v` is the UID they are pinned to. -/
theorem holds_indexTree {α : Type} (pol : α → Policy) (envs : List TypeEnv) (req : Request)
    (q : α → Prop) :
    ∀ (vs : List Var), (∀ v ∈ vs, v = .principal ∨ v = .resource) → ∀ (L : List α),
      (∀ it ∈ L, q it → ∀ v, (v = .principal ∨ v = .resource) → ∀ k u,
        pinOf v (pol it) = some k → entityVar req v = some u → k = u) →
      (holds req q (indexTree pol envs vs L) ↔ ∃ it ∈ L, q it)
  | [], _, L, _ => by simp [indexTree, holds]
  | v :: vs, hv, L, hP => by
    have hv' : v = .principal ∨ v = .resource := hv v (by simp)
    have hvs : ∀ w ∈ vs, w = .principal ∨ w = .resource := fun w hw => hv w (by simp [hw])
    simp only [indexTree]
    split
    · generalize hL0 : L.filter (fun it => (pinOf v (pol it)).isNone) = L0
      have hm0 : ∀ x, x ∈ L0 ↔ x ∈ L ∧ (pinOf v (pol x)).isNone = true := fun x => by
        rw [← hL0, List.mem_filter]
      have IH := holds_indexTree pol envs req q vs hvs L0
        (fun x hx => hP x ((hm0 x).1 hx).1)
      obtain ⟨u, hu⟩ : ∃ u, entityVar req v = some u := by
        rcases hv' with rfl | rfl
        · exact ⟨req.principal, rfl⟩
        · exact ⟨req.resource, rfl⟩
      simp only [holds, hu]
      rw [IH, holdsGroups_pinned (fun it => pinOf v (pol it)) L envs]
      generalize hLu : L.filter (fun x => pinOf v (pol x) == some u) = Lu
      have hmu : ∀ x, x ∈ Lu ↔ x ∈ L ∧ (pinOf v (pol x) == some u) = true := fun x => by
        rw [← hLu, List.mem_filter]
      constructor
      · rintro (⟨it, hit, hq⟩ | ⟨it, hit, hq⟩)
        · exact ⟨it, ((hm0 it).1 hit).1, hq⟩
        · exact ⟨it, ((hmu it).1 hit).1, hq⟩
      · rintro ⟨it, hit, hq⟩
        cases hp : pinOf v (pol it) with
        | none => exact Or.inl ⟨it, (hm0 it).2 ⟨hit, by simp [hp]⟩, hq⟩
        | some k =>
          have hku : k = u := hP it hit hq v hv' k u hp hu
          subst hku
          exact Or.inr ⟨it, (hmu it).2 ⟨hit, by simp [hp]⟩, hq⟩
    · exact holds_indexTree pol envs req q vs hvs L hP

/-! ### The lowering of a tree without dispatch computes its meaning -/

mutual
/-- A tree of leaves, `uid` nodes on the principal or the resource, and `seq` nodes, whose
    items have `P`. -/
def Phased {α : Type} (P : α → Prop) : Tree α → Prop
  | .leaf _ items => ∀ it ∈ items, P it
  | .action _ => False
  | .typeIs _ _ => False
  | .uid v gs rest => v ≠ .context ∧ Phased P rest ∧ PhasedGroups P gs
  | .seq a b => Phased P a ∧ Phased P b
  | .halt => False

def PhasedGroups {α : Type} (P : α → Prop) : List (EntityUID × Tree α) → Prop
  | [] => True
  | (_, t) :: gs => Phased P t ∧ PhasedGroups P gs
end

/-- A block ends the run with the result of its phase if the item is satisfied, and
    otherwise leaves the stack and the slots. -/
def ItemRuns {α : Type} (blk : α → Code) (sat : α → Prop) (allow : Bool) (req : Request)
    (es : Entities) (it : α) : Prop :=
  ∀ f : Frame, 0 < f.res.size →
    (sat it → (blk it).exec req es false f = .error (.halt (stopRes allow f.res))) ∧
    (¬ sat it → ∃ err, (blk it).exec req es false f =
      .ok { stack := f.stack, res := f.res, err })

/-- How a run ends, given whether its tree holds: it halts with the result of the phase,
    or it leaves the stack and the slots. -/
def PhaseT (allow : Bool) (H : Prop) (f : Frame) (r : Except Exit Frame) : Prop :=
  (H ∧ r = .error (.halt (stopRes allow f.res))) ∨
  (¬ H ∧ ∃ f', r = .ok f' ∧ f'.res = f.res ∧ f'.stack = f.stack)

/-- The blocks of a list of items, in order. -/
theorem seqs_phase {α : Type} {blk : α → Code} {sat : α → Prop} {allow : Bool} {req : Request}
    {es : Entities} :
    ∀ (L : List α), (∀ it ∈ L, ItemRuns blk sat allow req es it) → ∀ (f : Frame),
      0 < f.res.size →
      PhaseT allow (∃ it ∈ L, sat it) f ((seqs (L.map blk)).exec req es false f)
  | [], _, f, _ => by
    rw [List.map_nil, seqs_nil_exec]
    exact Or.inr ⟨by simp, f, rfl, rfl, rfl⟩
  | it :: L, hL, f, h0 => by
    rw [List.map_cons, seqs_cons_exec]
    obtain ⟨hsat, hnsat⟩ := hL it (by simp) f h0
    by_cases hs : sat it
    · rw [hsat hs]
      exact Or.inl ⟨⟨it, by simp, hs⟩, rfl⟩
    · obtain ⟨err, he⟩ := hnsat hs
      rw [he]
      have := seqs_phase L (fun x hx => hL x (by simp [hx]))
        { stack := f.stack, res := f.res, err } h0
      rcases this with ⟨⟨x, hx, hxs⟩, hr⟩ | ⟨hn, f', hr, hres, hst⟩
      · exact Or.inl ⟨⟨x, by simp [hx], hxs⟩, hr⟩
      · refine Or.inr ⟨?_, f', hr, hres, hst⟩
        rintro ⟨x, hx, hxs⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hs hxs
        · exact hn ⟨x, hx, hxs⟩

mutual
/-- The code of a tree of leaves, `uid` nodes and `seq` nodes runs as the meaning of the
    tree says. -/
theorem lowerTree_phase {α : Type} {req : Request} {es : Entities} (blk : α → Code)
    (codeIn : List EntityUID → α → Code) (sat P : α → Prop) (allow : Bool)
    (hb : ∀ it, P it → ItemRuns blk sat allow req es it) :
    ∀ (t : Tree α), Phased P t → ∀ (f : Frame), 0 < f.res.size →
      PhaseT allow (holds req sat t) f ((lowerTree codeIn blk t).exec req es false f)
  | .leaf envs items, h, f, h0 => by
    rw [lowerTree_leaf]
    exact seqs_phase items (fun it hit => hb it (h it hit)) f h0
  | .action _, h, _, _ => h.elim
  | .typeIs _ _, h, _, _ => h.elim
  | .halt, h, _, _ => h.elim
  | .seq a b, ⟨ha, hb'⟩, f, h0 => by
    rw [lowerTree_seq]
    simp only [Code.exec]
    rcases lowerTree_phase blk codeIn sat P allow hb a ha f h0 with ⟨hh, hr⟩ | ⟨hn, f', hr, hres, hst⟩
    · rw [hr]
      exact Or.inl ⟨Or.inl hh, rfl⟩
    · rw [hr]
      simp only
      rcases lowerTree_phase blk codeIn sat P allow hb b hb' f' (by rw [hres]; exact h0) with
        ⟨hh, hr'⟩ | ⟨hn', f'', hr', hres', hst'⟩
      · exact Or.inl ⟨Or.inr hh, by rw [hr', hres]⟩
      · exact Or.inr ⟨fun h => h.elim hn hn', f'', hr', by rw [hres', hres], by rw [hst', hst]⟩
  | .uid v gs rest, ⟨hv, hr, hg⟩, f, h0 => by
    obtain ⟨u, hu⟩ : ∃ u, entityVar req v = some u := by
      cases v
      · exact ⟨req.principal, rfl⟩
      · exact ⟨req.action, rfl⟩
      · exact ⟨req.resource, rfl⟩
      · exact absurd rfl hv
    rw [lowerTree_uid]
    simp only [Code.exec]
    simp only [holds, hu]
    rcases lowerTree_phase blk codeIn sat P allow hb rest hr f h0 with
      ⟨hh, hr1⟩ | ⟨hn, f', hr1, hres, hst⟩
    · rw [hr1]
      exact Or.inl ⟨Or.inl hh, rfl⟩
    · rw [hr1]
      simp only
      rcases lowerGroups_phase blk codeIn sat P allow hb hu gs hg f' (by rw [hres]; exact h0) with
        ⟨hh, hr'⟩ | ⟨hn', f'', hr', hres', hst'⟩
      · exact Or.inl ⟨Or.inr hh, by rw [hr', hres]⟩
      · exact Or.inr ⟨fun h => h.elim hn hn', f'', hr', by rw [hres', hres], by rw [hst', hst]⟩

/-- The chain of the groups of a `uid` node runs the first group whose UID is `u`. -/
theorem lowerGroups_phase {α : Type} {req : Request} {es : Entities} (blk : α → Code)
    (codeIn : List EntityUID → α → Code) (sat P : α → Prop) (allow : Bool)
    (hb : ∀ it, P it → ItemRuns blk sat allow req es it) {v : Var} {u : EntityUID}
    (hu : entityVar req v = some u) :
    ∀ (gs : List (EntityUID × Tree α)), PhasedGroups P gs → ∀ (f : Frame), 0 < f.res.size →
      PhaseT allow (holdsGroups req sat u gs) f
        ((uidChain v (gs.map fun g => (g.1, lowerTree codeIn blk g.2))).exec req es false f)
  | [], _, f, _ => by
    simp only [List.map_nil, uidChain, Code.exec, holdsGroups]
    exact Or.inr ⟨by simp, f, rfl, rfl, rfl⟩
  | (k, t) :: gs, ⟨ht, hgs⟩, f, h0 => by
    simp only [List.map_cons, uidChain, Code.exec, hu, holdsGroups]
    by_cases hk : k = u
    · subst hk
      simpa using lowerTree_phase blk codeIn sat P allow hb t ht f h0
    · have hk' : (k == u) = false := by simpa using hk
      have hc : ([k].contains u) = false := by simpa [eq_comm] using hk
      simp only [hc, hk', Bool.false_eq_true, ite_false]
      exact lowerGroups_phase blk codeIn sat P allow hb hu gs hgs f h0
end

theorem phasedGroups_leaf {α : Type} (P : α → Prop) (envs : List TypeEnv) :
    ∀ (gs : List (EntityUID × List α)), (∀ g ∈ gs, ∀ x ∈ g.2, P x) →
      PhasedGroups P (gs.map fun g => (g.1, Tree.leaf envs g.2))
  | [], _ => trivial
  | g :: gs, h =>
    ⟨fun x hx => h g (by simp) x hx,
      phasedGroups_leaf P envs gs fun g' hg' => h g' (List.mem_cons_of_mem _ hg')⟩

/-- The tree `indexTree` makes of items with `P` is `Phased`. -/
theorem phased_indexTree {α : Type} (pol : α → Policy) (envs : List TypeEnv) (P : α → Prop) :
    ∀ (vs : List Var), (∀ v ∈ vs, v = .principal ∨ v = .resource) → ∀ (L : List α),
      (∀ it ∈ L, P it) → Phased P (indexTree pol envs vs L)
  | [], _, L, h => by simpa [indexTree, Phased] using h
  | v :: vs, hv, L, h => by
    have hv' : v = .principal ∨ v = .resource := hv v (by simp)
    have hvs : ∀ w ∈ vs, w = .principal ∨ w = .resource := fun w hw => hv w (by simp [hw])
    simp only [indexTree]
    split
    · refine ⟨by rcases hv' with rfl | rfl <;> simp, ?_, ?_⟩
      · exact phased_indexTree pol envs P vs hvs _ fun it hit => h it (List.mem_filter.1 hit).1
      · refine phasedGroups_leaf _ envs _ fun g hg x hx => h x ?_
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hg
        exact (List.mem_filter.1 hx).1
    · exact phased_indexTree pol envs P vs hvs L h

end Cedarc.Pass
