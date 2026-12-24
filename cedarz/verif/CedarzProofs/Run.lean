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

import CedarzProofs.Merge

/-!
# The run

`run_sym` against `runSym`. The Rust worklist is a vector of groups `(pc, states)` by
decreasing pc; the Lean worklist is a list of states by increasing pc, where `insertByPc`
puts a state after those of its pc. Read from its end, the vector is the Lean list cut into
its groups.
-/

open Aeneas Aeneas.Std Result
open cedarz_kernel cedarx_kernel
open Cedar.Spec Cedar.Data
open Cedarz (Term)
open Cedarx Cedarx.Packed
open CedarxProofs

namespace CedarzProofs

variable {I : Type} {inst : index.Index I} {view : I → Std.U64 → List Std.U32}

/-! ### The Lean loop without statistics -/

/-- One successor, on the worklist and the leaves. -/
def succStep : List Cedarz.SState × List Cedarz.Leaf → Cedarz.Succ →
    List Cedarz.SState × List Cedarz.Leaf
  | (wl, ls), .next n => (Cedarz.insertByPc n wl, ls)
  | (wl, ls), .leaf l => (wl, l :: ls)
  | (wl, ls), .drop => (wl, ls)

/-- One merged state. -/
def stateStep (ctx : Cedarz.Ctx) (p : List Cedarz.SState × List Cedarz.Leaf) (m : Cedarz.SState) :
    List Cedarz.SState × List Cedarz.Leaf :=
  (Cedarz.step ctx m).foldl succStep p

/-- `Cedarz.loop`, the leaves only. -/
def loopL (ctx : Cedarz.Ctx) : Nat → List Cedarz.SState → List Cedarz.Leaf →
    Option (List Cedarz.Leaf)
  | 0, _, _ => none
  | _ + 1, [], ls => some ls.reverse
  | f + 1, s :: rest, ls =>
    let p := (s :: rest).partition (·.pc == s.pc)
    let r := (Cedarz.mergeAll p.1).foldl (stateStep ctx) (p.2, ls)
    loopL ctx f r.1 r.2

theorem foldl_proj {α β γ X : Type} (F : α × β × γ → X → α × β × γ) (G : α × β → X → α × β)
    (hFG : ∀ t x, ((F t x).1, (F t x).2.1) = G (t.1, t.2.1) x) :
    ∀ (l : List X) (t : α × β × γ),
      ((l.foldl F t).1, (l.foldl F t).2.1) = l.foldl G (t.1, t.2.1)
  | [], _ => rfl
  | x :: l, t => by
    simp only [List.foldl_cons]
    rw [foldl_proj F G hFG l (F t x), hFG]

theorem loop_leaves (ctx : Cedarz.Ctx) :
    ∀ (fuel : Nat) (wl : List Cedarz.SState) (ls : List Cedarz.Leaf) (st : Cedarz.Stats),
      (Cedarz.loop ctx fuel wl ls st).leaves = loopL ctx fuel wl ls := by
  intro fuel
  induction fuel with
  | zero => intro wl ls st; rfl
  | succ f ih =>
    intro wl ls st
    cases wl with
    | nil => rfl
    | cons s rest =>
      simp only [Cedarz.loop, loopL]
      rw [ih]
      let Fi : List Cedarz.SState × List Cedarz.Leaf × Cedarz.Stats → Cedarz.Succ →
          List Cedarz.SState × List Cedarz.Leaf × Cedarz.Stats := fun x r =>
        match r with
        | Cedarz.Succ.next n => (Cedarz.insertByPc n x.1, x.2.1, x.2.2)
        | Cedarz.Succ.leaf l => (x.1, l :: x.2.1, x.2.2)
        | Cedarz.Succ.drop => (x.1, x.2.1, { x.2.2 with drops := x.2.2.drops + 1 })
      let F3 : List Cedarz.SState × List Cedarz.Leaf × Cedarz.Stats → Cedarz.SState →
          List Cedarz.SState × List Cedarz.Leaf × Cedarz.Stats := fun x m =>
        List.foldl Fi (x.1, x.2.1, x.2.2) (Cedarz.step ctx m)
      have hP := foldl_proj F3 (stateStep ctx) (fun t m => by
        simp only [F3, stateStep]
        exact foldl_proj Fi succStep (fun t r => by cases r <;> rfl) _ _)
      have := hP (Cedarz.mergeAll (List.partition (fun x => x.pc == s.pc) (s :: rest)).1)
        ((List.partition (fun x => x.pc == s.pc) (s :: rest)).2, ls,
          { steps := st.steps + (Cedarz.mergeAll (List.partition (fun x => x.pc == s.pc)
              (s :: rest)).1).length,
            merges := st.merges + ((List.partition (fun x => x.pc == s.pc) (s :: rest)).1.length -
              (Cedarz.mergeAll (List.partition (fun x => x.pc == s.pc) (s :: rest)).1).length),
            drops := st.drops, maxLive := max st.maxLive (s :: rest).length })
      simp only [F3, Fi] at this
      rw [← this]
      rfl

/-! ### Groups -/

/-- The states of the groups, in order. -/
def flat (gs : List (Nat × List Cedarz.SState)) : List Cedarz.SState := gs.flatMap (·.2)

/-- Groups of states: each nonempty, its states at its pc, by increasing pc. -/
def GroupsOK (gs : List (Nat × List Cedarz.SState)) : Prop :=
  (∀ g ∈ gs, g.2 ≠ [] ∧ ∀ s ∈ g.2, s.pc = g.1) ∧ (gs.map (·.1)).Pairwise (· < ·)

/-- `insertByPc` on the groups. -/
def insertG (s : Cedarz.SState) : List (Nat × List Cedarz.SState) → List (Nat × List Cedarz.SState)
  | [] => [(s.pc, [s])]
  | (p, l) :: gs =>
    if s.pc < p then (s.pc, [s]) :: (p, l) :: gs
    else if s.pc = p then (p, l ++ [s]) :: gs
    else (p, l) :: insertG s gs

theorem flat_cons (p : Nat) (l : List Cedarz.SState) (gs : List (Nat × List Cedarz.SState)) :
    flat ((p, l) :: gs) = l ++ flat gs := rfl

theorem GroupsOK.tail {g : Nat × List Cedarz.SState} {gs : List (Nat × List Cedarz.SState)}
    (h : GroupsOK (g :: gs)) : GroupsOK gs :=
  ⟨fun g' hg => h.1 g' (List.mem_cons_of_mem _ hg), (List.pairwise_cons.mp h.2).2⟩

/-- Every state after the first group is at a larger pc. -/
theorem GroupsOK.later {p : Nat} {l : List Cedarz.SState} {gs : List (Nat × List Cedarz.SState)}
    (h : GroupsOK ((p, l) :: gs)) : ∀ t ∈ flat gs, p < t.pc := by
  intro t ht
  obtain ⟨g, hg, htg⟩ := List.mem_flatMap.mp ht
  rw [(h.1 g (List.mem_cons_of_mem _ hg)).2 t htg]
  exact (List.pairwise_cons.mp h.2).1 g.1 (List.mem_map.mpr ⟨g, hg, rfl⟩)

theorem insertByPc_append {s : Cedarz.SState} :
    ∀ {l : List Cedarz.SState} (r : List Cedarz.SState), (∀ t ∈ l, ¬ s.pc < t.pc) →
      Cedarz.insertByPc s (l ++ r) = l ++ Cedarz.insertByPc s r
  | [], _, _ => rfl
  | t :: l, r, h => by
    simp only [List.cons_append, Cedarz.insertByPc]
    rw [ite_eq_right (h t (by simp)), insertByPc_append r (fun t' ht' => h t' (by simp [ht']))]

theorem insertByPc_front {s : Cedarz.SState} {r : List Cedarz.SState} (h : ∀ t ∈ r, s.pc < t.pc) :
    Cedarz.insertByPc s r = s :: r := by
  cases r with
  | nil => rfl
  | cons t r => simp only [Cedarz.insertByPc]; rw [ite_eq_left (h t (by simp))]

theorem insertByPc_flat (s : Cedarz.SState) :
    ∀ (gs : List (Nat × List Cedarz.SState)), GroupsOK gs →
      Cedarz.insertByPc s (flat gs) = flat (insertG s gs)
  | [], _ => rfl
  | (p, l) :: gs, h => by
    have hl := h.1 (p, l) (by simp)
    have hlater := h.later
    simp only [insertG, flat_cons]
    by_cases h1 : s.pc < p
    · rw [ite_eq_left h1]
      obtain ⟨t, l', rfl⟩ := List.exists_cons_of_ne_nil hl.1
      simp only [List.cons_append, Cedarz.insertByPc]
      rw [ite_eq_left (by rw [hl.2 t (by simp)]; exact h1)]
      rfl
    · rw [ite_eq_right h1]
      have hn : ∀ t ∈ l, ¬ s.pc < t.pc := fun t ht => by rw [hl.2 t ht]; exact h1
      rw [insertByPc_append _ hn]
      by_cases h2 : s.pc = p
      · rw [ite_eq_left h2, insertByPc_front (fun t ht => by rw [h2]; exact hlater t ht)]
        simp [flat_cons]
      · rw [ite_eq_right h2, insertByPc_flat s gs h.tail]
        rfl

theorem insertG_keys (s : Cedarz.SState) :
    ∀ (gs : List (Nat × List Cedarz.SState)) (q : Nat),
      q ∈ (insertG s gs).map (·.1) → q = s.pc ∨ q ∈ gs.map (·.1)
  | [], q, h => by simp [insertG] at h; exact .inl h
  | (p, l) :: gs, q, h => by
    simp only [insertG] at h
    split at h
    · simp only [List.map_cons, List.mem_cons] at h ⊢; tauto
    · split at h
      · simp only [List.map_cons, List.mem_cons] at h ⊢; tauto
      · simp only [List.map_cons, List.mem_cons] at h ⊢
        rcases h with h | h
        · exact .inr (.inl h)
        · rcases insertG_keys s gs q h with h | h
          · exact .inl h
          · exact .inr (.inr h)

theorem insertG_ok (s : Cedarz.SState) :
    ∀ (gs : List (Nat × List Cedarz.SState)), GroupsOK gs → GroupsOK (insertG s gs)
  | [], _ => ⟨by simp [insertG], by simp [insertG]⟩
  | (p, l) :: gs, h => by
    have hl := h.1 (p, l) (by simp)
    have hp := List.pairwise_cons.mp h.2
    simp only [insertG]
    split
    · rename_i h1
      refine ⟨?_, ?_⟩
      · intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · simp
        · exact h.1 g (by simpa using hg)
      · simp only [List.map_cons] at hp ⊢
        refine List.Pairwise.cons ?_ h.2
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact h1
        · exact Nat.lt_trans h1 (hp.1 q hq)
    · split
      · rename_i h1 h2
        refine ⟨?_, ?_⟩
        · intro g hg
          simp only [List.mem_cons] at hg
          rcases hg with rfl | hg
          · refine ⟨by simp, fun t ht => ?_⟩
            simp only [List.mem_append, List.mem_singleton] at ht
            rcases ht with ht | rfl
            · exact hl.2 t ht
            · exact h2
          · exact h.1 g (List.mem_cons_of_mem _ hg)
        · simpa using h.2
      · rename_i h1 h2
        have ih := insertG_ok s gs h.tail
        refine ⟨?_, ?_⟩
        · intro g hg
          simp only [List.mem_cons] at hg
          rcases hg with rfl | hg
          · exact hl
          · exact ih.1 g hg
        · simp only [List.map_cons]
          refine List.Pairwise.cons ?_ ih.2
          intro q hq
          rcases insertG_keys s gs q hq with rfl | hq
          · omega
          · exact hp.1 q hq

/-- The first group of the Lean worklist is the states at its pc. -/
theorem partition_flat {p : Nat} {l : List Cedarz.SState} {gs : List (Nat × List Cedarz.SState)}
    (h : GroupsOK ((p, l) :: gs)) :
    (flat ((p, l) :: gs)).partition (·.pc == p) = (l, flat gs) := by
  have hl := h.1 (p, l) (by simp)
  have hlater := h.later
  rw [flat_cons, List.partition_eq_filter_filter, List.filter_append, List.filter_append]
  have e1 : l.filter (·.pc == p) = l := List.filter_eq_self.mpr (fun t ht => by simp [hl.2 t ht])
  have e2 : (flat gs).filter (·.pc == p) = [] := List.filter_eq_nil_iff.mpr (fun t ht => by
    have := hlater t ht; simp; omega)
  have e3 : l.filter (fun t => !(t.pc == p)) = [] := List.filter_eq_nil_iff.mpr (fun t ht => by
    simp [hl.2 t ht])
  have e4 : (flat gs).filter (fun t => !(t.pc == p)) = flat gs :=
    List.filter_eq_self.mpr (fun t ht => by have := hlater t ht; simp; omega)
  simp only [Function.comp_def] at e3 e4 ⊢
  rw [e1, e2, e3, e4]; simp

theorem insertIdx_take_drop {α : Type} : ∀ (l : List α) (i : Nat) (a : α), i ≤ l.length →
    l.insertIdx i a = l.take i ++ a :: l.drop i
  | l, 0, a, _ => by simp
  | x :: l, i+1, a, h => by
    simp [insertIdx_take_drop l i a (by simp at h; omega)]
  | [], i+1, a, h => by simp at h

theorem forall₂_append_split {α β : Type} {R : α → β → Prop} :
    ∀ {A B : List α} {u : List β}, List.Forall₂ R (A ++ B) u →
      ∃ u1 u2, u = u1 ++ u2 ∧ List.Forall₂ R A u1 ∧ List.Forall₂ R B u2
  | [], B, u, h => ⟨[], u, rfl, .nil, h⟩
  | a :: A, B, u, h => by
    rcases h with _ | ⟨h1, h2⟩
    obtain ⟨u1, u2, rfl, h3, h4⟩ := forall₂_append_split h2
    exact ⟨_ :: u1, u2, rfl, .cons h1 h3, h4⟩

theorem insertG_skip (s : Cedarz.SState) :
    ∀ (pre post : List (Nat × List Cedarz.SState)), (∀ g ∈ pre, g.1 < s.pc) →
      insertG s (pre ++ post) = pre ++ insertG s post
  | [], _, _ => rfl
  | (p, l) :: pre, post, h => by
    have hp := h (p, l) (by simp)
    simp only [List.cons_append, insertG]
    rw [ite_eq_right (by simp at hp ⊢; omega), ite_eq_right (by simp at hp ⊢; omega),
      insertG_skip s pre post (fun g hg => h g (by simp [hg]))]

theorem vec_insert_ok {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} {w}
    (h : alloc.vec.Vec.insert v i x = ok w) : w.val = v.val.insertIdx i.val x := by
  unfold alloc.vec.Vec.insert at h
  split at h
  · split at h
    · simp only [ok.injEq] at h; subst h; simp [alloc.vec.Vec.from_val]
    · simp at h
  · simp at h

/-- A Rust group and a Lean group. -/
def GR (M : CedarxProofs.Mem) (nodes : List term.Node) (g : Std.Usize × alloc.vec.Vec vm.SState)
    (G : Nat × List Cedarz.SState) : Prop :=
  g.1.val = G.1 ∧ List.Forall₂ (SR M nodes) g.2.val G.2

/-- The Rust worklist and the Lean groups. -/
def WR (M : CedarxProofs.Mem) (nodes : List term.Node)
    (wl : List (Std.Usize × alloc.vec.Vec vm.SState)) (gs : List (Nat × List Cedarz.SState)) : Prop :=
  List.Forall₂ (GR M nodes) wl.reverse gs

theorem insert_by_pc_loop_ok (wl : alloc.vec.Vec (Std.Usize × alloc.vec.Vec vm.SState))
    (s : vm.SState) :
    ∀ (j : Std.Usize) {s' j'}, j.val ≤ wl.val.length →
      vm.insert_by_pc_loop wl s j = ok (s', j') →
      s' = s ∧ j'.val ≤ j.val ∧
      (∀ i (hi : i < wl.val.length), j'.val ≤ i → i < j.val → (wl.val[i]).1 < s.pc) ∧
      (∀ (h0 : 0 < j'.val) (h1 : j'.val - 1 < wl.val.length), ¬ (wl.val[j'.val - 1]).1 < s.pc) := by
  intro j
  induction hk : j.val generalizing j with
  | zero =>
    intro s' j' hj h
    rw [vm.insert_by_pc_loop] at h
    have : ¬ j > 0#usize := by simp [UScalar.lt_equiv]; omega
    rw [ite_eq_right this] at h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, by omega, fun i _ h1 h2 => by omega, fun h0 _ => by omega⟩
  | succ k ih =>
    intro s' j' hj h
    rw [vm.insert_by_pc_loop] at h
    have : j > 0#usize := by simp [UScalar.lt_equiv]; omega
    rw [ite_eq_left this] at h
    obtain ⟨i, hi, hiv⟩ := usize_pred j (by omega)
    rw [hi, bind_ok] at h
    have hil : i.val < wl.val.length := by omega
    rw [index_ok wl i hil, bind_ok] at h
    generalize hwi : wl.val[i.val] = wi at h
    obtain ⟨i1, gv⟩ := wi
    change (if i1 < s.pc then vm.insert_by_pc_loop wl s i else ok (s, j)) = ok (s', j') at h
    split at h
    · rename_i hlt
      have hlt : (wl.val[i.val]).1 < s.pc := by rw [hwi]; exact hlt
      obtain ⟨e1, e2, e3, e4⟩ := ih i (by omega) (by omega) h
      refine ⟨e1, by omega, fun i' hi' h1 h2 => ?_, e4⟩
      rcases Nat.lt_or_eq_of_le (show i' ≤ i.val by omega) with hl | rfl
      · exact e3 i' hi' h1 (by omega)
      · exact hlt
    · rename_i hlt
      have hlt : ¬ (wl.val[i.val]).1 < s.pc := by rw [hwi]; exact hlt
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, by omega, fun i' _ h1 h2 => by omega, fun h0 _ => ?_⟩
      have : j.val - 1 = i.val := by omega
      simp only [this]; exact hlt

theorem insert_by_pc_ok {M : CedarxProofs.Mem} {nodes : List term.Node}
    {wl : alloc.vec.Vec (Std.Usize × alloc.vec.Vec vm.SState)} {gs : List (Nat × List Cedarz.SState)}
    (hw : WR M nodes wl.val gs) {s : vm.SState} {S : Cedarz.SState} (hs : SR M nodes s S)
    {wl'} (h : vm.insert_by_pc wl s = ok wl') : WR M nodes wl'.val (insertG S gs) := by
  unfold vm.insert_by_pc at h
  obtain ⟨⟨s1, j1⟩, hj, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  obtain ⟨hs1, hj1, hsmall, hstop⟩ :=
    insert_by_pc_loop_ok wl s (alloc.vec.Vec.len wl) (by simp) hj
  rw [hs1] at h
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hj1 hsmall
  have hpc := hs.pc
  -- split the worklist at `j1`
  have hsplit : wl.val.reverse = (wl.val.drop j1.val).reverse ++ (wl.val.take j1.val).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  unfold WR at hw
  rw [hsplit] at hw
  obtain ⟨gsA, gsB, rfl, hA, hB⟩ := forall₂_append_split hw
  have hAs : ∀ g ∈ gsA, g.1 < S.pc := by
    intro g hg
    obtain ⟨r, hr, hgr⟩ := forall₂_mem_right hA g hg
    rw [← hgr.1, ← hpc]
    rw [List.mem_reverse] at hr
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hr
    rw [List.getElem_drop] at e
    rw [← e]
    exact hsmall _ (by simp at hi; omega) (by omega) (by simp at hi; omega)
  rw [insertG_skip S gsA gsB hAs]
  -- the new group, or the old one with `s`
  have hnew : ∀ v : alloc.vec.Vec vm.SState, v.val = [s] →
      List.Forall₂ (GR M nodes) [(s.pc, v)] [(S.pc, [S])] :=
    fun v hv => .cons ⟨hpc, by rw [hv]; exact .cons hs .nil⟩ .nil
  by_cases h0 : j1 > 0#usize
  · have h0' : 0 < j1.val := by simpa [UScalar.lt_equiv] using h0
    rw [ite_eq_left h0] at h
    obtain ⟨i, hi, hiv⟩ := usize_pred j1 h0'
    rw [hi, bind_ok] at h
    have hil : i.val < wl.val.length := by omega
    rw [index_ok wl i hil, bind_ok] at h
    have hst := hstop h0' (by omega)
    have e : j1.val - 1 = i.val := by omega
    simp only [e] at hst
    have ht : (wl.val.take j1.val).reverse = wl.val[i.val] :: (wl.val.take i.val).reverse := by
      rw [show j1.val = i.val + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hil]
      simp
    rw [ht] at hB
    rcases hB with _ | ⟨hG, hC⟩
    rename_i G gsC
    have hG1 := hG.1
    have hGge : ¬ G.1 < S.pc := by
      rw [← hG1, ← hpc]; intro e; exact hst (by rw [UScalar.lt_equiv]; exact e)
    generalize hwi : wl.val[i.val] = wi at h hG hG1
    obtain ⟨i1, gv⟩ := wi
    change (if i1 = s.pc then do
        let ((i2, v), index_mut_back) ← alloc.vec.Vec.index_mut
          (core.slice.index.SliceIndexUsizeSlice (Std.Usize × alloc.vec.Vec vm.SState)) wl i
        let v1 ← v.push s
        ok (index_mut_back (i2, v1))
      else do
        let v ← (alloc.vec.Vec.new vm.SState).push s
        if j1 = alloc.vec.Vec.len wl then wl.push (s.pc, v) else wl.insert j1 (s.pc, v)) = ok wl'
      at h
    dsimp only at hG1
    obtain ⟨Gp, Gl⟩ := G
    dsimp only at hG1 hGge
    by_cases heq : i1 = s.pc
    · rw [ite_eq_left heq] at h
      obtain ⟨⟨⟨i2, v⟩, back⟩, hb, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨v1, hv1, h⟩ := bind_eq_ok.mp h
      simp only [ok.injEq] at h; subst h
      have hback := index_mut_ok hb (i2, v1)
      have hfst := index_mut_fst hil hb
      rw [hwi] at hfst
      simp only [Prod.mk.injEq] at hfst
      obtain ⟨rfl, rfl⟩ := hfst
      have hGe : S.pc = Gp := by rw [← hG1, ← hpc, heq]
      simp only [insertG]
      rw [ite_eq_right (by omega), ite_eq_left hGe]
      unfold WR
      rw [hback, List.set_eq_take_append_cons_drop, ite_eq_left hil]
      simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [show i.val + 1 = j1.val by omega]
      refine List.rel_append hA (.cons ⟨hG1, ?_⟩ hC)
      rw [push_ok hv1]
      exact List.rel_append hG.2 (.cons hs .nil)
    · have hne := heq
      rw [ite_eq_right hne] at h
      have hGlt : S.pc < Gp := by
        have hv : i1.val ≠ s.pc.val := fun e => hne (UScalar.eq_of_val_eq e)
        rw [← hG1, ← hpc]; omega
      simp only [insertG]
      rw [ite_eq_left hGlt]
      obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
      have hvv : v.val = [s] := by rw [push_ok hv]; rfl
      unfold WR
      by_cases hlen : j1 = alloc.vec.Vec.len wl
      · rw [ite_eq_left hlen] at h
        have hl : j1.val = wl.val.length := by
          have := congrArg UScalar.val hlen; simpa using this
        rw [push_ok h]
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append]
        rw [List.drop_eq_nil_of_le (by omega)] at hA
        obtain rfl : gsA = [] := by cases hA; rfl
        simp only [List.nil_append]
        have hr : wl.val.reverse = (wl.val.take j1.val).reverse := by
          rw [List.take_of_length_le (by omega)]
        rw [hr, ht, hwi]
        exact .cons ⟨hpc, by rw [hvv]; exact .cons hs .nil⟩ (.cons ⟨hG1, hG.2⟩ hC)
      · rw [ite_eq_right hlen] at h
        have hl : j1.val < wl.val.length := by
          have : j1.val ≠ wl.val.length := fun e => hlen (UScalar.eq_of_val_eq (by simp [e]))
          omega
        rw [vec_insert_ok h, insertIdx_take_drop _ _ _ (by omega)]
        simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
        rw [ht, hwi]
        exact List.rel_append hA (.cons ⟨hpc, by rw [hvv]; exact .cons hs .nil⟩
          (.cons ⟨hG1, hG.2⟩ hC))
  · have hj0 : j1.val = 0 := by simp [UScalar.lt_equiv] at h0; omega
    rw [ite_eq_right h0] at h
    rw [hj0, List.take_zero, List.reverse_nil] at hB
    obtain rfl : gsB = [] := by cases hB; rfl
    simp only [insertG]
    obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
    have hvv : v.val = [s] := by rw [push_ok hv]; rfl
    unfold WR
    by_cases hlen : j1 = alloc.vec.Vec.len wl
    · rw [ite_eq_left hlen] at h
      rw [push_ok h]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append]
      have hl : wl.val.length = 0 := by
        have := congrArg UScalar.val hlen; simp at this; omega
      have hw0 := List.eq_nil_of_length_eq_zero hl
      rw [hw0] at hA ⊢
      obtain rfl : gsA = [] := by simp at hA; cases hA; rfl
      exact .cons ⟨hpc, by rw [hvv]; exact .cons hs .nil⟩ .nil
    · rw [ite_eq_right hlen] at h
      have hl : 0 < wl.val.length := by
        have : 0 ≠ wl.val.length := fun e => hlen (UScalar.eq_of_val_eq (by simp [hj0, e]))
        omega
      rw [vec_insert_ok h, insertIdx_take_drop _ _ _ (by omega), hj0]
      rw [hj0] at hA
      simp only [List.take_zero, List.nil_append, List.drop_zero, List.reverse_cons] at hA ⊢
      exact List.rel_append hA (.cons ⟨hpc, by rw [hvv]; exact .cons hs .nil⟩ .nil)

/-! ### A round -/

/-- The worklist and the leaves of the Rust run, and a Lean worklist and leaves (newest first). -/
def RunSt (M : CedarxProofs.Mem) (nodes : List term.Node)
    (wl : alloc.vec.Vec (Std.Usize × alloc.vec.Vec vm.SState)) (leaves : alloc.vec.Vec vm.Leaf)
    (p : List Cedarz.SState × List Cedarz.Leaf) : Prop :=
  ∃ gs, flat gs = p.1 ∧ WR M nodes wl.val gs ∧ GroupsOK gs ∧
    List.Forall₂ (LeafR M nodes) leaves.val p.2.reverse

theorem RunSt.mono {M M' : CedarxProofs.Mem} {nodes nodes' : List term.Node}
    (hT : ∀ i u, TR M nodes i u → TR M' nodes' i u) {wl leaves p}
    (h : RunSt M nodes wl leaves p) : RunSt M' nodes' wl leaves p := by
  obtain ⟨gs, h1, h2, h3, h4⟩ := h
  exact ⟨gs, h1, h2.imp (fun _ _ hg => ⟨hg.1, hg.2.imp fun _ _ hs => hs.mono hT⟩), h3,
    h4.imp fun _ _ hl => hl.mono hT⟩

theorem round_inner_ok {M : CedarxProofs.Mem} {nodes : List term.Node} :
    ∀ (k : Nat) (wl : alloc.vec.Vec (Std.Usize × alloc.vec.Vec vm.SState))
      (leaves : alloc.vec.Vec vm.Leaf) (st : vm.Stats) (rs : alloc.vec.Vec vm.Succ)
      (p : List Cedarz.SState × List Cedarz.Leaf) (L : List Cedarz.Succ) {wl' leaves' st'},
      rs.val.length = k → RunSt M nodes wl leaves p →
      List.Forall₂ (SuccR M nodes) rs.val.reverse L →
      vm.round_loop0_loop0 wl leaves st rs (alloc.vec.Vec.len rs) = ok (wl', leaves', st') →
      RunSt M nodes wl' leaves' (L.foldl succStep p) := by
  intro k
  induction k with
  | zero =>
    intro wl leaves st rs p L wl' leaves' st' hk hR hL h
    rw [vm.round_loop0_loop0] at h
    have : ¬ alloc.vec.Vec.len rs > 0#usize := by simp [hk]
    rw [ite_eq_right this] at h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [List.eq_nil_of_length_eq_zero hk] at hL
    cases hL
    exact hR
  | succ k ih =>
    intro wl leaves st rs p L wl' leaves' st' hk hR hL h
    rw [vm.round_loop0_loop0] at h
    have : alloc.vec.Vec.len rs > 0#usize := by simp [hk]
    rw [ite_eq_left this] at h
    obtain ⟨⟨o, rs1⟩, hp, h⟩ := bind_eq_ok.mp h
    have hP := spec_ok_imp (alloc.vec.Vec.pop_spec alloc.alloc.Global rs) hp
    simp only [WP.uncurry'] at hP
    obtain ⟨ho, hr1⟩ := hP
    have hne : rs.val ≠ [] := by intro e; rw [e] at hk; simp at hk
    rw [List.getLast?_eq_some_getLast hne] at ho
    subst ho
    have hsp : rs.val.reverse = rs.val.getLast hne :: rs.val.dropLast.reverse := by
      conv => lhs; rw [← List.dropLast_append_getLast hne]
      simp
    rw [hsp] at hL
    rcases hL with _ | ⟨hU, hL1⟩
    rename_i U L1
    have hlen1 : rs1.val.length = k := by rw [hr1]; simp; omega
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨wl1, leaves1, st1, rs2⟩, hstep, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨v, v1, s1⟩, hs, hstep⟩ := bind_eq_ok.mp hstep
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hstep
    simp only [List.foldl_cons]
    refine ih _ _ _ rs1 _ L1 hlen1 ?_ (by rw [hr1]; exact hL1) h
    obtain ⟨gs, hf, hw, hg, hl⟩ := hR
    generalize rs.val.getLast hne = r at hU hs
    cases r <;> cases U <;> simp only [SuccR] at hU
    · -- next
      rename_i s2 S2
      simp only at hs
      obtain ⟨wl2, hwl2, hs⟩ := bind_eq_ok.mp hs
      simp only [ok.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      obtain ⟨p1, p2⟩ := p
      simp only at hf hl
      subst hf
      refine ⟨insertG S2 gs, ?_, insert_by_pc_ok hw hU hwl2, insertG_ok S2 gs hg, hl⟩
      simp only [succStep]
      rw [insertByPc_flat S2 gs hg]
    · -- leaf
      rename_i l Lf
      simp only at hs
      obtain ⟨lv2, hlv2, hs⟩ := bind_eq_ok.mp hs
      simp only [ok.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      obtain ⟨p1, p2⟩ := p
      refine ⟨gs, hf, hw, hg, ?_⟩
      simp only [succStep, List.reverse_cons]
      rw [push_ok hlv2]
      exact List.rel_append hl (.cons hU .nil)
    · -- drop
      simp only at hs
      obtain ⟨i, hi, hs⟩ := bind_eq_ok.mp hs
      simp only [ok.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      obtain ⟨p1, p2⟩ := p
      exact ⟨gs, hf, hw, hg, hl⟩

section Round
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem round_loop_ok {c : vm.Ctx I} {C : Cedarz.Ctx} (hP : ProgR m C c.prog) :
    ∀ (k : Nat) (x : vm.Mach I) (wl : alloc.vec.Vec (Std.Usize × alloc.vec.Vec vm.SState))
      (leaves : alloc.vec.Vec vm.Leaf) (st : vm.Stats) (todo : alloc.vec.Vec vm.SState)
      (MS : List Cedarz.SState) (p : List Cedarz.SState × List Cedarz.Leaf) {x' wl' leaves' st'},
      todo.val.length = k → ArenaOK inst view m x.wk x.t →
      CtxR view m c C (memOf m x.wk) x.t.nodes.val →
      List.Forall₂ (SR (memOf m x.wk) x.t.nodes.val) todo.val.reverse MS →
      RunSt (memOf m x.wk) x.t.nodes.val wl leaves p →
      vm.round_loop0 inst c.prog c.m.st c.m.rq c.m.li c.store c.req x wl leaves st todo
        (alloc.vec.Vec.len todo) = ok (x', wl', leaves', st') →
      MGrows inst view m x x' ∧
        Dec (RunSt (memOf m x'.wk) x'.t.nodes.val wl' leaves') (MOk x') (MS.foldl (stateStep C) p) := by
  intro k
  induction k with
  | zero =>
    intro x wl leaves st todo MS p x' wl' leaves' st' hk hA hctx hT hR h
    rw [vm.round_loop0] at h
    have : ¬ alloc.vec.Vec.len todo > 0#usize := by simp [hk]
    rw [ite_eq_right this] at h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [List.eq_nil_of_length_eq_zero hk] at hT
    cases hT
    exact ⟨MGrows.refl hA, Dec.of hR⟩
  | succ k ih =>
    intro x wl leaves st todo MS p x' wl' leaves' st' hk hA hctx hT hR h
    rw [vm.round_loop0] at h
    have : alloc.vec.Vec.len todo > 0#usize := by simp [hk]
    rw [ite_eq_left this] at h
    obtain ⟨⟨o, todo1⟩, hp, h⟩ := bind_eq_ok.mp h
    have hPp := spec_ok_imp (alloc.vec.Vec.pop_spec alloc.alloc.Global todo) hp
    simp only [WP.uncurry'] at hPp
    obtain ⟨ho, ht1⟩ := hPp
    have hne : todo.val ≠ [] := by intro e; rw [e] at hk; simp at hk
    rw [List.getLast?_eq_some_getLast hne] at ho
    subst ho
    have hsp : todo.val.reverse = todo.val.getLast hne :: todo.val.dropLast.reverse := by
      conv => lhs; rw [← List.dropLast_append_getLast hne]
      simp
    rw [hsp] at hT
    rcases hT with _ | ⟨hm, hT1⟩
    rename_i M1 MS1
    have hlen1 : todo1.val.length = k := by rw [ht1]; simp; omega
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨x1, out⟩, hst, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨rs, hrs, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨wl1, leaves1, st1⟩, hin, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    have E := step_spec hplat hS (c := ⟨c.prog, ⟨c.m.st, c.m.rq, c.m.li⟩, c.store, c.req⟩)
      hctx hP hA hm hst
    obtain ⟨rs0, hrs0, L', hL', eL'⟩ := E.new
    simp only [alloc.vec.Vec.new] at hrs0
    have hR1 := round_inner_ok _ wl leaves st rs p L' rfl (hR.mono E.grows.tr_fun)
      (by rw [reversed_ok hrs, List.reverse_reverse, hrs0]; exact hL') hin
    have := ih x1 wl1 leaves1 st1 todo1 MS1 _ hlen1 E.grows.ok (hctx.mono E.grows.tr_fun)
      (by rw [ht1]; exact hT1.imp fun _ _ h => h.mono E.grows.tr_fun) hR1 h
    refine ⟨E.grows.trans this.1, ?_⟩
    simp only [List.foldl_cons]
    refine Dec.congr (f := fun q => MS1.foldl (stateStep C) q) this.2 (fun hok => ?_)
    simp only [stateStep]
    rw [eL' (this.1.ok_back hok)]

theorem round_ok {c : vm.Ctx I} {C : Cedarz.Ctx} (hP : ProgR m C c.prog) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val)
    {merged : alloc.vec.Vec vm.SState} {MS : List Cedarz.SState}
    (hM : List.Forall₂ (SR (memOf m x.wk) x.t.nodes.val) merged.val MS)
    {wl : alloc.vec.Vec (Std.Usize × alloc.vec.Vec vm.SState)} {leaves : alloc.vec.Vec vm.Leaf}
    {st : vm.Stats} {p : List Cedarz.SState × List Cedarz.Leaf}
    (hR : RunSt (memOf m x.wk) x.t.nodes.val wl leaves p) {x' wl' leaves' st'}
    (h : vm.round inst c x merged wl leaves st = ok (x', wl', leaves', st')) :
    MGrows inst view m x x' ∧
      Dec (RunSt (memOf m x'.wk) x'.t.nodes.val wl' leaves') (MOk x') (MS.foldl (stateStep C) p) := by
  unfold vm.round at h
  obtain ⟨todo, ht, h⟩ := bind_eq_ok.mp h
  exact round_loop_ok hplat hS hP _ x wl leaves st todo MS p rfl hA hctx
    (by rw [reversed_ok ht, List.reverse_reverse]; exact hM) hR h

end Round

/-! ### The loop -/

theorem run_loop_done {c : vm.Ctx I} :
    ∀ (fuel : Std.Usize) (x : vm.Mach I) wl leaves st {r},
      vm.run_sym_loop1 inst c.prog c.m.st c.m.rq c.m.li c.store c.req x wl leaves st fuel true =
        ok r → r = (x, leaves, st, true) := by
  intro fuel x wl leaves st r h
  rw [vm.run_sym_loop1] at h
  split at h
  · simp only [↓reduceIte, ok.injEq] at h; exact h.symm
  · simp only [ok.injEq] at h; exact h.symm

section Loop
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem run_loop_ok {c : vm.Ctx I} {C : Cedarz.Ctx} (hP : ProgR m C c.prog) :
    ∀ (k : Nat) (x : vm.Mach I) (wl : alloc.vec.Vec (Std.Usize × alloc.vec.Vec vm.SState))
      (leaves : alloc.vec.Vec vm.Leaf) (st : vm.Stats) (fuel : Std.Usize)
      (p : List Cedarz.SState × List Cedarz.Leaf) {x' leaves' st' done'},
      fuel.val = k → ArenaOK inst view m x.wk x.t →
      CtxR view m c C (memOf m x.wk) x.t.nodes.val →
      RunSt (memOf m x.wk) x.t.nodes.val wl leaves p →
      vm.run_sym_loop1 inst c.prog c.m.st c.m.rq c.m.li c.store c.req x wl leaves st fuel false =
        ok (x', leaves', st', done') →
      MGrows inst view m x x' ∧ (MOk x' → done' = true →
        ∃ Ls, loopL C k p.1 p.2 = some Ls ∧
          List.Forall₂ (LeafR (memOf m x'.wk) x'.t.nodes.val) leaves'.val Ls) := by
  intro k
  induction k with
  | zero =>
    intro x wl leaves st fuel p x' leaves' st' done' hk hA hctx hR h
    rw [vm.run_sym_loop1] at h
    have : ¬ fuel > 0#usize := by simp [UScalar.lt_equiv]; omega
    rw [ite_eq_right this] at h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨MGrows.refl hA, fun _ h => by cases h⟩
  | succ k ih =>
    intro x wl leaves st fuel p x' leaves' st' done' hk hA hctx hR h
    rw [vm.run_sym_loop1] at h
    have : fuel > 0#usize := by simp [UScalar.lt_equiv]; omega
    rw [ite_eq_left this] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hoom : x.oom = true
    · simp only [hoom, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨MGrows.refl hA, fun _ h => by cases h⟩
    simp only [hoom, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hfull : x.t.full = true
    · simp only [hfull, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨MGrows.refl hA, fun _ h => by cases h⟩
    simp only [hfull, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨fuel1, hf1, hf1v⟩ := usize_pred fuel (by omega)
    rw [hf1, bind_ok] at h
    obtain ⟨⟨o, wl1⟩, hp, h⟩ := bind_eq_ok.mp h
    have hPp := spec_ok_imp (alloc.vec.Vec.pop_spec alloc.alloc.Global wl) hp
    simp only [WP.uncurry'] at hPp
    obtain ⟨ho, hw1⟩ := hPp
    obtain ⟨gs, hf, hw, hg, hl⟩ := hR
    simp only [uncurry_apply_pair] at h
    cases hwl : wl.val with
    | nil =>
      rw [hwl] at ho hw
      simp only [List.getLast?_nil] at ho
      subst ho
      simp only at h
      have := run_loop_done (c := c) fuel1 x wl1 leaves st h
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl, rfl, rfl⟩ := this
      refine ⟨MGrows.refl hA, fun _ _ => ?_⟩
      have hgs : gs = [] := by unfold WR at hw; simpa using hw
      subst hgs
      obtain ⟨p1, p2⟩ := p
      simp only [flat] at hf
      subst hf
      exact ⟨p2.reverse, rfl, hl⟩
    | cons g0 rest0 =>
      have hne : wl.val ≠ [] := by rw [hwl]; simp
      rw [List.getLast?_eq_some_getLast hne] at ho
      subst ho
      have hsp : wl.val.reverse = wl.val.getLast hne :: wl.val.dropLast.reverse := by
        conv => lhs; rw [← List.dropLast_append_getLast hne]
        simp
      unfold WR at hw
      rw [hsp] at hw
      rcases hw with _ | ⟨hG, hW1⟩
      rename_i G gs'
      obtain ⟨Gp, Gl⟩ := G
      generalize hg0 : wl.val.getLast hne = g at hG h
      obtain ⟨gpc, here⟩ := g
      obtain ⟨hGp, hhere⟩ := hG
      simp only at hGp hhere h
      -- the statistics
      obtain ⟨nh, hnh, h⟩ := bind_eq_ok.mp h
      obtain ⟨lw, hlw, h⟩ := bind_eq_ok.mp h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
      obtain ⟨lv, hlv, h⟩ := bind_eq_ok.mp h
      obtain ⟨lv1, hlv1, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨merged, x1⟩, hm, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨nm, hnm, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨x2, i3⟩, hx2, h2⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h2
      clear h
      have hx21 : x2 = x1 := by
        split at hx2
        · obtain ⟨_, _, hx2⟩ := bind_eq_ok.mp hx2
          obtain ⟨_, _, hx2⟩ := bind_eq_ok.mp hx2
          obtain ⟨_, _, hx2⟩ := bind_eq_ok.mp hx2
          simp only [ok.injEq, Prod.mk.injEq] at hx2; exact hx2.1.symm
        · simp only [ok.injEq, Prod.mk.injEq] at hx2; exact hx2.1.symm
      subst hx21
      obtain ⟨i4, hi4, h3⟩ := bind_eq_ok.mp h2
      obtain ⟨i5, hi5, h4⟩ := bind_eq_ok.mp h3
      obtain ⟨⟨x3, wl2, leaves1, st1⟩, hrd, h⟩ := bind_eq_ok.mp h4
      simp only [uncurry_apply_pair] at h
      -- merging and the round
      have hM := merge_all_spec hplat hS (c := ⟨c.prog, ⟨c.m.st, c.m.rq, c.m.li⟩, c.store, c.req⟩)
        hctx.mem hA hhere hm
      obtain ⟨MSd, hMS, eMS⟩ := hM.2
      have hR1 : RunSt (memOf m x2.wk) x2.t.nodes.val wl1 leaves (flat gs', p.2) := by
        refine ⟨gs', rfl, ?_, hg.tail, hl.imp fun _ _ h => h.mono hM.1.tr_fun⟩
        unfold WR
        rw [hw1]
        exact hW1.imp (fun _ _ hg' => ⟨hg'.1, hg'.2.imp fun _ _ hs => hs.mono hM.1.tr_fun⟩)
      have hRd := round_ok hplat hS (c := ⟨c.prog, ⟨c.m.st, c.m.rq, c.m.li⟩, c.store, c.req⟩)
        hP hM.1.ok (hctx.mono hM.1.tr_fun) hMS hR1 hrd
      obtain ⟨q, hq, eq⟩ := hRd.2
      have IH := ih x3 wl2 leaves1 st1 fuel1 q (by omega) hRd.1.ok
        ((hctx.mono hM.1.tr_fun).mono hRd.1.tr_fun) hq h
      refine ⟨(hM.1.trans hRd.1).trans IH.1, fun hok hd => ?_⟩
      obtain ⟨Ls, hLs, hrel⟩ := IH.2 hok hd
      refine ⟨Ls, ?_, hrel⟩
      have ok3 := IH.1.ok_back hok
      have ok1 := hRd.1.ok_back ok3
      rw [eq ok3, eMS ok1] at hLs
      -- the Lean loop takes the first group
      obtain ⟨p1, p2⟩ := p
      simp only at hf hLs ⊢
      subst hf
      have hGl := hg.1 (Gp, Gl) (by simp)
      obtain ⟨s0, l', hl'⟩ := List.exists_cons_of_ne_nil hGl.1
      have hs0 : s0.pc = Gp := hGl.2 s0 (by rw [hl']; simp)
      have hfl : flat ((Gp, Gl) :: gs') = s0 :: (l' ++ flat gs') := by
        rw [flat_cons]; simp only at hl'; rw [hl']; rfl
      rw [hfl]
      simp only [loopL]
      have hpart := partition_flat hg
      rw [hfl] at hpart
      simp only [hs0]
      rw [hpart]
      exact hLs

end Loop

/-! ### `run_sym` -/

theorem run_sym_loop0_ok (nres : Std.Usize) (zero : Std.U32) :
    ∀ (k : Nat) (res : alloc.vec.Vec Std.U32) (i : Std.Usize) {r}, nres.val - i.val = k →
      i.val ≤ nres.val → res.val = List.replicate i.val zero →
      vm.run_sym_loop0 nres zero res i = ok r → r.val = List.replicate nres.val zero := by
  intro k
  induction k with
  | zero =>
    intro res i r hk hi hres h
    rw [vm.run_sym_loop0] at h
    have : ¬ i < nres := by rw [UScalar.lt_equiv]; omega
    rw [ite_eq_right this] at h
    simp only [ok.injEq] at h; subst h
    rw [hres, show i.val = nres.val by omega]
  | succ k ih =>
    intro res i r hk hi hres h
    rw [vm.run_sym_loop0] at h
    have : i < nres := by rw [UScalar.lt_equiv]; omega
    rw [ite_eq_left this] at h
    obtain ⟨res1, hres1, h⟩ := bind_eq_ok.mp h
    obtain ⟨i1, hi1, hiv⟩ := usize_succ i (by have := nres.hBounds; scalar_tac)
    rw [hi1, bind_ok] at h
    refine ih res1 i1 (by omega) (by omega) ?_ h
    rw [push_ok hres1, hres, hiv, List.replicate_succ']

section Top
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

/-- **The simulation.** If `run_sym` returns leaves, `runSym` on the related Lean input
    returns leaves, and they are the decodings of the Rust leaves in the final arena. -/
theorem run_sym_ok {prog : prog.Program} {nres : Std.Usize} {store : input.PStore I}
    {req : input.PRequest} {terms : term.Terms I} {C : Cedarz.Ctx}
    (hA : ArenaOK inst view m (alloc.vec.Vec.new Std.U8) terms)
    (hctx : CtxR view m ⟨prog, m, store, req⟩ C (memOf m (alloc.vec.Vec.new Std.U8)) terms.nodes.val)
    (hP : ProgR m C prog) (hlen : prog.ops.val.length ≤ (Usize.max - 16) / 4)
    {r : vm.Run I} (h : vm.run_sym inst prog nres m store req terms = ok r)
    {ls : alloc.vec.Vec vm.Leaf} (hls : r.leaves = some ls) :
    ∃ Ls, (Cedarz.runSym C.prog C.arena nres.val C.store C.req).leaves = some Ls ∧
      List.Forall₂ (LeafR (memOf m r.wk) r.terms.nodes.val) ls.val Ls := by
  unfold vm.run_sym at h
  obtain ⟨⟨zero, terms1⟩, hz, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  obtain ⟨res, hres, h⟩ := bind_eq_ok.mp h
  obtain ⟨b0, hb0, h⟩ := bind_eq_ok.mp h
  obtain ⟨wl, hwl, h⟩ := bind_eq_ok.mp h
  obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
  obtain ⟨fuel, hfuel, h⟩ := bind_eq_ok.mp h
  obtain ⟨⟨x, leaves, st, done⟩, hloop, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  -- the result
  have hfin : done = true ∧ x.oom = false ∧ x.t.full = false ∧ r.leaves = some leaves ∧
      r.terms = x.t ∧ r.wk = x.wk := by
    cases done <;> simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
    · subst h; simp at hls
    · cases ho : x.oom <;> simp only [ho, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
      · cases hf : x.t.full <;> simp only [hf, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
        · subst h; simp
        · subst h; simp at hls
      · subst h; simp at hls
  obtain ⟨hd, ho, hf, hl, ht, hw⟩ := hfin
  rw [hls] at hl
  simp only [Option.some.injEq] at hl
  subst hl
  rw [ht, hw]
  -- the first machine
  let x0 : vm.Mach I := ⟨terms, alloc.vec.Vec.new Std.U8, false⟩
  have B0 := MBuilt.of_built (x := x0) (tint_spec hplat hS hA _ hz)
  rw [int_lit0] at B0
  obtain ⟨w0, hw0, ew0⟩ := B0.dec
  let x1 : vm.Mach I := ⟨terms1, alloc.vec.Vec.new Std.U8, false⟩
  have hres' := run_sym_loop0_ok nres zero _ _ 0#usize rfl (by simp) (by simp [alloc.vec.Vec.new]) hres
  have hA1 : ArenaOK inst view m x1.wk x1.t := B0.grows.ok
  let S0 : Cedarz.SState := ⟨0, [], Term.bool true, [], Array.replicate nres.val w0, none, w0⟩
  have hs0 : SR (memOf m x1.wk) x1.t.nodes.val
      ⟨0#usize, alloc.vec.Vec.new _, term.TRUE, alloc.vec.Vec.new _, res, none, zero⟩ S0 := by
    refine ⟨rfl, .nil, by simpa [term.TRUE] using hA1.tt, .nil, ?_, trivial, hw0⟩
    simp only [S0, Array.toList_replicate, hres']
    exact List.forall₂_iff_get.mpr ⟨by simp, fun j _ _ => by simpa using hw0⟩
  have hR : RunSt (memOf m x1.wk) x1.t.nodes.val wl (alloc.vec.Vec.new _) ([S0], []) := by
    refine ⟨[(0, [S0])], rfl, ?_, ⟨by simp [S0], by simp⟩, .nil⟩
    unfold WR
    rw [push_ok hwl]
    simp only [alloc.vec.Vec.new]
    refine .cons ⟨rfl, ?_⟩ .nil
    rw [push_ok hb0]
    exact .cons hs0 .nil
  -- the fuel
  have hfv : fuel.val = C.prog.size * 4 + 16 := by
    have hiv : i.val = Usize.max - 16 := by
      have := spec_ok_imp (UScalar.sub_spec (x := core.num.Usize.MAX) (y := 16#usize)
        (by simp [core.num.Usize.MAX]; scalar_tac)) hi
      simpa [core.num.Usize.MAX, UScalar.max_USize_eq] using this.1
    have hi1v : i1.val = (Usize.max - 16) / 4 := by
      obtain ⟨z, hz, hzv⟩ := UScalar.div_spec i (y := 4#usize) (by simp)
      rw [hz] at hi1; simp only [ok.injEq] at hi1; subst hi1
      rw [hzv, hiv]; simp
    have hle : alloc.vec.Vec.len prog.ops ≤ i1 := by
      rw [UScalar.le_equiv, alloc.vec.Vec.len_val, hi1v]; simpa using hlen
    rw [ite_eq_left hle] at hfuel
    obtain ⟨i2, hi2, hfuel⟩ := bind_eq_ok.mp hfuel
    have hi2v := spec_ok_imp (UScalar.mul_spec (x := alloc.vec.Vec.len prog.ops) (y := 4#usize)
      (by simp; scalar_tac)) hi2
    have := spec_ok_imp (UScalar.add_spec (x := i2) (y := 16#usize) (by
      simp [hi2v] ; scalar_tac)) hfuel
    simp at hi2v this
    rw [this, hi2v, hP.size]
  have L := run_loop_ok hplat hS (c := ⟨prog, ⟨m.st, m.rq, m.li⟩, store, req⟩) hP _ x1 wl
    (alloc.vec.Vec.new _) _ fuel ([S0], []) rfl hA1
    (hctx.mono B0.grows.tr_fun) hR hloop
  have hok : MOk x := ⟨hf, ho⟩
  obtain ⟨Ls, hLs, hrel⟩ := L.2 hok hd
  refine ⟨Ls, ?_, hrel⟩
  have ok1 : MOk x1 := L.1.ok_back hok
  have e0 : w0 = Cedarz.Term.int 0 := ew0 ok1
  unfold Cedarz.runSym
  rw [loop_leaves, ← hfv]
  simp only at hLs
  rw [← hLs]
  simp only [S0, e0]

end Top

end CedarzProofs
