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

import CedarzProofs.Step

/-!
# Merging

`merge_into` is the Lean `merge`, and `merge_all` is `mergeAll`: the same groups, in the same
order.
-/

open Aeneas Aeneas.Std Result
open cedarz_kernel cedarx_kernel
open Cedar.Spec Cedar.Data
open Cedarz (Term)
open Cedarx Cedarx.Packed
open CedarxProofs

namespace CedarzProofs

variable {I : Type} {inst : index.Index I} {view : I → Std.U64 → List Std.U32}

/-! ### Facts -/

theorem fact_in_loop_ok (fs : alloc.vec.Vec (Std.U32 × Bool)) (f : Std.U32 × Bool) :
    ∀ (k : Nat) (i : Std.Usize) {b}, fs.val.length - i.val = k → i.val ≤ fs.val.length →
      vm.fact_in_loop fs f i = ok b → (b = true ↔ f ∈ fs.val.drop i.val) := by
  intro k
  induction k with
  | zero =>
    intro i b hk hi h
    rw [vm.fact_in_loop] at h
    have : ¬ i < alloc.vec.Vec.len fs := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ k ih =>
    intro i b hk hi h
    rw [vm.fact_in_loop] at h
    have hil : i.val < fs.val.length := by omega
    have hlt : i < alloc.vec.Vec.len fs := (lt_len _ _).mpr hil
    simp only [hlt, ↓reduceIte, index_ok fs i hil, bind_ok] at h
    obtain ⟨i2, hi2, hiv⟩ := usize_succ i (by have := fs.property; omega)
    rw [List.drop_eq_getElem_cons hil, List.mem_cons]
    generalize hx : fs.val[i.val] = x at h
    obtain ⟨a, ba⟩ := x
    obtain ⟨c, bc⟩ := f
    simp only [uncurry_apply_pair] at h
    have ih' : ∀ {b}, vm.fact_in_loop fs (c, bc) i2 = ok b →
        (b = true ↔ (c, bc) ∈ fs.val.drop (i.val + 1)) := by
      intro b hb; rw [← hiv]; exact ih i2 (by omega) (by omega) hb
    by_cases hac : a = c
    · subst hac
      by_cases hb : ba = bc
      · subst hb
        simp only [↓reduceIte, ok.injEq] at h; subst h; simp
      · simp only [↓reduceIte, hb, hi2, bind_ok] at h
        rw [ih' h]
        simp [Ne.symm hb]
    · simp only [hac, ↓reduceIte, hi2, bind_ok] at h
      rw [ih' h]
      simp [Ne.symm hac]

theorem fact_in_ok {fs : alloc.vec.Vec (Std.U32 × Bool)} {f : Std.U32 × Bool} {b}
    (h : vm.fact_in fs f = ok b) : (b = true ↔ f ∈ fs.val) := by
  have := fact_in_loop_ok fs f _ 0#usize rfl (by simp) h
  simpa using this

/-- Facts of two related lists are equal when their terms are. -/
theorem FactsR.mem_iff {M : CedarxProofs.Mem} {nodes : List term.Node}
    (hC : Canon (TR M nodes)) {fs : List (Std.U32 × Bool)} {lf : List (Term × Bool)}
    (hF : FactsR M nodes fs lf) {f : Std.U32 × Bool} {g : Term × Bool}
    (hfg : TR M nodes f.1.val g.1 ∧ f.2 = g.2) : f ∈ fs ↔ g ∈ lf := by
  induction hF with
  | nil => simp
  | @cons a b l1 l2 h1 _ ih =>
    simp only [List.mem_cons, ih]
    have : f = a ↔ g = b := by
      obtain ⟨fa, fb⟩ := f; obtain ⟨aa, ab⟩ := a; obtain ⟨ga, gb⟩ := g; obtain ⟨ba, bb⟩ := b
      simp only at hfg h1
      have hid := hC.id_iff hfg.1 h1.1
      simp only [Prod.mk.injEq, hid, hfg.2, h1.2]
    rw [this]

theorem filter_facts_loop_ok {M : CedarxProofs.Mem} {nodes : List term.Node}
    (hC : Canon (TR M nodes)) (a b : alloc.vec.Vec (Std.U32 × Bool)) {la lb : List (Term × Bool)}
    (ha : FactsR M nodes a.val la) (hb : FactsR M nodes b.val lb) (keep : Bool) :
    ∀ (k : Nat) (v : alloc.vec.Vec (Std.U32 × Bool)) (i : Std.Usize) {r},
      a.val.length - i.val = k → i.val ≤ a.val.length →
      FactsR M nodes v.val ((la.take i.val).filter (fun f => lb.contains f == keep)) →
      vm.filter_facts_loop a b keep v i = ok r →
      FactsR M nodes r.val (la.filter (fun f => lb.contains f == keep)) := by
  have hl := ha.length_eq
  intro k
  induction k with
  | zero =>
    intro v i r hk hi hv h
    rw [vm.filter_facts_loop] at h
    have : ¬ i < alloc.vec.Vec.len a := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    rwa [List.take_of_length_le (by omega)] at hv
  | succ k ih =>
    intro v i r hk hi hv h
    rw [vm.filter_facts_loop] at h
    have hil : i.val < a.val.length := by omega
    have hlt : i < alloc.vec.Vec.len a := (lt_len _ _).mpr hil
    simp only [hlt, ↓reduceIte, index_ok a i hil, bind_ok] at h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok.mp h
    obtain ⟨i2, hi2, hiv⟩ := usize_succ i (by have := a.property; omega)
    rw [hi2, bind_ok] at h
    have hx := List.Forall₂.get ha hil (by omega)
    simp only [List.get_eq_getElem] at hx
    have hmem := (fact_in_ok hb1).trans (hb.mem_iff hC hx)
    have hcont : lb.contains (la[i.val]'(by omega)) = b1 := by
      cases b1 <;> simp_all [List.contains_iff_mem]
    refine ih v1 i2 (by omega) (by omega) ?_ h
    rw [hiv, List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      List.filter_append]
    simp only [List.filter_cons, List.filter_nil, hcont]
    by_cases hk : b1 = keep
    · simp only [hk, ↓reduceIte] at hv1
      simp only [hk, beq_self_eq_true, ↓reduceIte]
      rw [push_ok hv1]
      exact List.rel_append hv (.cons hx .nil)
    · simp only [hk, ↓reduceIte, ok.injEq] at hv1
      subst hv1
      have : (b1 == keep) = false := by simpa using hk
      simp only [this, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact hv

theorem filter_facts_ok {M : CedarxProofs.Mem} {nodes : List term.Node}
    (hC : Canon (TR M nodes)) {a b : alloc.vec.Vec (Std.U32 × Bool)} {la lb : List (Term × Bool)}
    (ha : FactsR M nodes a.val la) (hb : FactsR M nodes b.val lb) {keep : Bool} {r}
    (h : vm.filter_facts a b keep = ok r) :
    FactsR M nodes r.val (la.filter (fun f => lb.contains f == keep)) :=
  filter_facts_loop_ok hC a b ha hb keep _ _ 0#usize rfl (by simp)
    (by simp [alloc.vec.Vec.new, FactsR]) h

theorem contains_reverse {l : List (Term × Bool)} {f : Term × Bool} :
    l.reverse.contains f = l.contains f := by
  simp

section Part
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

/-- The facts of `s` not in `common`, and the rest of its guard. -/
theorem part_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {s : vm.SState} {S : Cedarz.SState}
    (hs : SR (memOf m x.wk) x.t.nodes.val s S) {common : alloc.vec.Vec (Std.U32 × Bool)}
    {LC : List (Term × Bool)} (hcm : FactsR (memOf m x.wk) x.t.nodes.val common.val LC.reverse)
    {r : Std.U32} {x' : vm.Mach I} (h : vm.part inst c x s common = ok (r, x')) :
    MBuilt inst view m x x' r (Cedarz.guardOf
      (S.facts.filter (fun f => !LC.contains f)) S.rest) := by
  subst hc
  unfold vm.part at h
  obtain ⟨own, hown, h⟩ := bind_eq_ok.mp h
  obtain ⟨⟨f, t⟩, hf, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hO := filter_facts_ok hA.arena.canon hs.facts hcm hown
  have e : S.facts.reverse.filter (fun f => LC.reverse.contains f == false) =
      (S.facts.filter (fun f => !LC.contains f)).reverse := by
    rw [List.filter_reverse]; congr 1; apply List.filter_congr; intro f _
    rw [contains_reverse]; cases LC.contains f <;> rfl
  rw [e] at hO
  have B := facts_and_spec hplat hS hA hO hs.rest hf
  rw [List.reverse_reverse] at B
  exact MBuilt.of_built (x := x) B

omit hplat hS in
theorem hnd_eq_ok {a b : Option (Std.Usize × Std.Usize)} {A B : Option (Nat × Nat)}
    (ha : HndR a A) (hb : HndR b B) {r} (h : vm.hnd_eq a b = ok r) : r = (A == B) := by
  unfold vm.hnd_eq at h
  rcases a with _ | ⟨t1, h1⟩ <;> rcases A with _ | ⟨T1, H1⟩ <;> simp only [HndR] at ha <;>
    rcases b with _ | ⟨t2, h2⟩ <;> rcases B with _ | ⟨T2, H2⟩ <;> simp only [HndR] at hb
  all_goals simp only [uncurry_apply_pair, ok.injEq] at h
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · obtain ⟨e1, e2⟩ := ha; obtain ⟨e3, e4⟩ := hb
    subst e1 e2 e3 e4
    by_cases ht : t1 = t2
    · simp only [ht, ↓reduceIte, ok.injEq] at h; subst h ht
      by_cases e : h1 = h2
      · subst e; simp
      · have : h1.val ≠ h2.val := fun e' => e (UScalar.eq_of_val_eq e')
        simp [e, this]
    · simp only [ht, ↓reduceIte, ok.injEq] at h; subst h
      have : t1.val ≠ t2.val := fun e => ht (UScalar.eq_of_val_eq e)
      simp [this]

omit hplat hS in
theorem mergeable_ok {M : CedarxProofs.Mem} {nodes : List term.Node}
    (hC : Canon (TR M nodes)) {s1 s2 : vm.SState} {S1 S2 : Cedarz.SState}
    (h1 : SR M nodes s1 S1) (h2 : SR M nodes s2 S2) {b} (h : vm.mergeable s1 s2 = ok b) :
    b = Cedarz.mergeable S1 S2 := by
  unfold vm.mergeable at h
  unfold Cedarz.mergeable
  have hp : (s1.pc = s2.pc) ↔ S1.pc = S2.pc := by
    rw [← h1.pc, ← h2.pc]; exact ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq e⟩
  have hl1 := h1.res.length_eq
  have hl2 := h2.res.length_eq
  have hr : (alloc.vec.Vec.len s1.res = alloc.vec.Vec.len s2.res) ↔ S1.res.size = S2.res.size := by
    rw [UScalar.eq_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.len_val]
    simp only [alloc.vec.Vec.length, hl1, hl2, Array.length_toList]
  by_cases e1 : s1.pc = s2.pc
  · simp only [e1, ↓reduceIte] at h
    simp only [hp.mp e1, beq_self_eq_true, Bool.true_and]
    by_cases e2 : alloc.vec.Vec.len s1.res = alloc.vec.Vec.len s2.res
    · simp only [e2, ↓reduceIte] at h
      simp only [hr.mp e2, beq_self_eq_true, Bool.true_and]
      obtain ⟨hb, hhb, h⟩ := bind_eq_ok.mp h
      rw [hnd_eq_ok h1.hnd h2.hnd hhb] at h
      cases e3 : (S1.hnd == S2.hnd)
      · simp only [e3, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; rfl
      · simp only [e3, ↓reduceIte] at h
        have hiff := spec_ok_imp (ids_eq_spec _ _) h
        have hst := IdsR.eq_iff hC h1.stack h2.stack
        have : (b = true) ↔ S1.stack = S2.stack := by
          rw [hiff, ← List.reverse_inj, ← hst]
          exact ⟨fun e => by rw [e], fun e => vec_ext e⟩
        simp only [Bool.true_and]
        cases b <;> cases e4 : (S1.stack == S2.stack) <;> simp_all
    · simp only [e2, ↓reduceIte, ok.injEq] at h; subst h
      have : (S1.res.size == S2.res.size) = false := by simpa [← hr] using e2
      simp [this]
  · simp only [e1, ↓reduceIte, ok.injEq] at h; subst h
    have : (S1.pc == S2.pc) = false := by simpa [← hp] using e1
    simp [this]

end Part

/-! ### `merge_into` -/

section MergeInto
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem merge_into_loop_ok {x0 : vm.Mach I} {v3 v4 : alloc.vec.Vec Std.U32} {GR SR2 : List Term}
    (h3 : IdsR (MTR m x0) v3.val GR) (h4 : IdsR (MTR m x0) v4.val SR2) {d1 : Std.U32} {D : Term}
    (hd : MTR m x0 d1.val D) {n : Std.Usize} (hn : n.val = (GR.zip SR2).length) :
    ∀ (k : Nat) (x : vm.Mach I) (res : alloc.vec.Vec Std.U32) (i : Std.Usize) {x' res'},
      n.val - i.val = k → i.val ≤ n.val → MGrows inst view m x0 x → x.wk = x0.wk →
      (∃ Rs, IdsR (MTR m x) res.val Rs ∧
        (x.t.full = false → Rs = ((GR.zip SR2).take i.val).map fun (a, b) => Cedarz.mkIte D a b)) →
      vm.merge_into_loop inst m.st m.rq m.li x v3 v4 d1 n res i = ok (x', res') →
      MGrows inst view m x0 x' ∧ x'.wk = x0.wk ∧ ∃ Rs, IdsR (MTR m x') res'.val Rs ∧
        (x'.t.full = false → Rs = (GR.zip SR2).map fun (a, b) => Cedarz.mkIte D a b) := by
  have hl3 := h3.length_eq
  have hl4 := h4.length_eq
  intro k
  induction k with
  | zero =>
    intro x res i x' res' hk hi hg hw hinv h
    rw [vm.merge_into_loop] at h
    have : ¬ i < n := by rw [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hg, hw, ?_⟩
    obtain ⟨Rs, h1, h2⟩ := hinv
    exact ⟨Rs, h1, fun hf => by rw [h2 hf, List.take_of_length_le (by omega)]⟩
  | succ k ih =>
    intro x res i x' res' hk hi hg hw hinv h
    rw [vm.merge_into_loop] at h
    have hlt : i < n := by rw [UScalar.lt_equiv]; omega
    have hz : (GR.zip SR2).length = min GR.length SR2.length := List.length_zip
    have hi3 : i.val < v3.val.length := by omega
    have hi4 : i.val < v4.val.length := by omega
    simp only [hlt, ↓reduceIte, index_ok v3 i hi3, index_ok v4 i hi4, bind_ok] at h
    obtain ⟨⟨r, t⟩, hr, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨res1, hres1, h⟩ := bind_eq_ok.mp h
    obtain ⟨i3, hi3', hiv⟩ := usize_succ i (by have := n.hBounds; scalar_tac)
    rw [hi3', bind_ok] at h
    have ha := h3.get hi3 (by omega)
    have hb := h4.get hi4 (by omega)
    simp only [List.get_eq_getElem] at ha hb
    have hA := hg.ok
    rw [hw] at hA
    have hd' : TR (memOf m x0.wk) x.t.nodes.val d1.val D := by rw [← hw]; exact hg.tr hd
    have ha' : TR (memOf m x0.wk) x.t.nodes.val (v3.val[i.val]).val GR[i.val] := by
      rw [← hw]; exact hg.tr ha
    have hb' : TR (memOf m x0.wk) x.t.nodes.val (v4.val[i.val]).val SR2[i.val] := by
      rw [← hw]; exact hg.tr hb
    have B := mk_ite_spec hplat hS hA hd' ha' hb' (by rw [← hw]; exact hr)
    have G : MGrows inst view m x { x with t := t } := by
      have := MBuilt.of_built (x := x) (r := r) (u := Cedarz.mkIte D GR[i.val] SR2[i.val])
        (by rw [hw]; exact B)
      exact this.grows
    obtain ⟨Rs, h1, h2⟩ := hinv
    obtain ⟨w, hw', ew⟩ := B.dec
    refine ih { x with t := t } res1 i3 (by omega) (by omega) (hg.trans G) hw
      ⟨Rs ++ [w], ?_, fun hf => ?_⟩ h
    · rw [push_ok hres1]
      exact IdsR.append (h1.monoT G.tr_fun) (.cons (by simp only [MTR, hw]; exact hw') .nil)
    · rw [h2 (B.grows.not_full hf), ew hf, hiv, List.take_add_one,
        List.getElem?_eq_getElem (by omega)]
      simp

/-- A state built from `x`. -/
structure StBuilt (inst : index.Index I) (view : I → Std.U64 → List Std.U32) (m : term.Mem)
    (x x' : vm.Mach I) (s : vm.SState) (S : Cedarz.SState) : Prop where
  grows : MGrows inst view m x x'
  dec : Dec (SR (memOf m x'.wk) x'.t.nodes.val s) (MOk x') S

theorem merge_into_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {g s2 : vm.SState} {G S2 : Cedarz.SState}
    (hg : SR (memOf m x.wk) x.t.nodes.val g G) (hs2 : SR (memOf m x.wk) x.t.nodes.val s2 S2)
    {x' : vm.Mach I} {g' : vm.SState} (h : vm.merge_into inst c x g s2 = ok (x', g')) :
    StBuilt inst view m x x' g' (Cedarz.merge G S2) := by
  have hC := hA.arena.canon
  unfold vm.merge_into at h
  obtain ⟨common, hcm, h⟩ := bind_eq_ok.mp h
  obtain ⟨⟨d1, x1⟩, hd1, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨d2, x2⟩, hd2, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  -- the common facts
  have hCm := filter_facts_ok hC hg.facts hs2.facts hcm
  have eC : G.facts.reverse.filter (fun f => S2.facts.reverse.contains f == true) =
      (G.facts.filter (fun f => S2.facts.contains f)).reverse := by
    rw [List.filter_reverse]; congr 1; apply List.filter_congr; intro f _
    rw [contains_reverse]; cases S2.facts.contains f <;> rfl
  rw [eC] at hCm
  generalize hLC : G.facts.filter (fun f => S2.facts.contains f) = LC at hCm
  have B1 := part_spec hplat hS hc hA hg hCm hd1
  have B2 := part_spec hplat hS hc B1.grows.ok (hs2.mono B1.grows.tr_fun)
    (hCm.monoT B1.grows.tr_fun) hd2
  have G12 := B1.grows.trans B2.grows
  obtain ⟨w1, hw1, ew1⟩ := B1.dec
  obtain ⟨w2, hw2, ew2⟩ := B2.dec
  have hg2 := hg.mono G12.tr_fun
  have hs22 := hs2.mono G12.tr_fun
  -- the slots
  obtain ⟨n, hnn, h⟩ := bind_eq_ok.mp h
  have hn : n.val = min g.res.val.length s2.res.val.length := by
    split at hnn
    · rename_i hle
      simp only [ok.injEq] at hnn; subst hnn
      rw [UScalar.le_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.len_val] at hle
      simp only [alloc.vec.Vec.length, alloc.vec.Vec.len_val] at hle ⊢; omega
    · rename_i hle
      simp only [ok.injEq] at hnn; subst hnn
      rw [UScalar.le_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.len_val] at hle
      simp only [alloc.vec.Vec.length, alloc.vec.Vec.len_val] at hle ⊢; omega
  obtain ⟨⟨x3, res⟩, hres, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  have hl1 := hg2.res.length_eq
  have hl2 := hs22.res.length_eq
  have L := merge_into_loop_ok hplat hS hg2.res hs22.res (B2.grows.tr hw1)
    (n := n) (by simp [List.length_zip, hn, hl1, hl2]) _ x2 (alloc.vec.Vec.new Std.U32) 0#usize rfl (by simp)
    (MGrows.refl B2.grows.ok) rfl ⟨[], List.Forall₂.nil, by simp⟩
    (by rw [← hc]; exact hres)
  obtain ⟨G3, hw3, Rs, hRs, eRs⟩ := L
  obtain ⟨⟨err, t⟩, herr, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨rest, t1⟩, hrest, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hA3 := G3.ok
  rw [hc] at herr hrest
  have T3 : ∀ i u, MTR m x2 i u → MTR m x3 i u := G3.tr_fun
  have B4 := mk_ite_spec hplat hS hA3 (T3 _ _ (B2.grows.tr hw1)) (T3 _ _ hg2.err) (T3 _ _ hs22.err)
    herr
  obtain ⟨w4, hw4, ew4⟩ := B4.dec
  have B5 := mk_or_spec hplat hS B4.grows.ok (B4.grows.tr (T3 _ _ (B2.grows.tr hw1)))
    (B4.grows.tr (T3 _ _ hw2)) hrest
  obtain ⟨w5, hw5, ew5⟩ := B5.dec
  have G45 : MGrows inst view m x3 { x3 with t := t1 } :=
    MGrows.of_grows (x := x3) (B4.grows.trans B5.grows)
  have T5 := G45.tr_fun
  let G' : Cedarz.SState := { G with facts := LC, rest := w5, res := Rs.toArray, err := w4 }
  refine ⟨(G12.trans G3).trans G45, G', ?_, fun hok => ?_⟩
  · have hg5 := hg2.mono (fun i u h => T5 _ _ (T3 _ _ h))
    refine ⟨hg5.pc, ?_, hw5, hg5.stack, ?_, hg5.hnd, B5.grows.tr hw4⟩
    · exact hCm.monoT (fun i u h => T5 _ _ (T3 _ _ (B2.grows.tr (B1.grows.tr h))))
    · simp only [List.toList_toArray]; exact hRs.monoT T5
  · have f5 : t1.full = false := hok.1
    have f4 := B5.grows.not_full f5
    have f3 := B4.grows.not_full f4
    have ok3 : MOk x3 := G45.ok_back hok
    have ok2 : MOk x2 := G3.ok_back ok3
    have ok1 : MOk x1 := B2.grows.ok_back ok2
    unfold Cedarz.merge
    simp only [hLC, G']
    rw [ew5 f5, ew4 f4, eRs f3, ew1 ok1, ew2 ok2]
    congr 1
    apply Array.ext'
    simp [Array.toList_zip]

end MergeInto

/-! ### `merge_all` -/

theorem reversed_loop_ok {T : Type} :
    ∀ (k : Nat) (a r : alloc.vec.Vec T) {out}, a.val.length = k →
      vm.reversed_loop a r (alloc.vec.Vec.len a) = ok out → out.val = r.val ++ a.val.reverse := by
  intro k
  induction k with
  | zero =>
    intro a r out hk h
    rw [vm.reversed_loop] at h
    have : ¬ alloc.vec.Vec.len a > 0#usize := by
      simp [alloc.vec.Vec.length, hk]
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    have : a.val = [] := List.eq_nil_of_length_eq_zero hk
    simp [this]
  | succ k ih =>
    intro a r out hk h
    rw [vm.reversed_loop] at h
    have : alloc.vec.Vec.len a > 0#usize := by
      simp [alloc.vec.Vec.length, hk]
    simp only [this, ↓reduceIte] at h
    obtain ⟨⟨o, a1⟩, hp, h⟩ := bind_eq_ok.mp h
    have hP := spec_ok_imp (alloc.vec.Vec.pop_spec alloc.alloc.Global a) hp
    simp only [WP.uncurry'] at hP
    obtain ⟨ho, ha1⟩ := hP
    have hne : a.val ≠ [] := by intro e; rw [e] at hk; simp at hk
    rw [List.getLast?_eq_some_getLast hne] at ho
    subst ho
    simp only [uncurry_apply_pair] at h
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
    try simp only at hr1
    rw [ih a1 r1 (by rw [ha1]; simp; omega) h, push_ok hr1, ha1]
    conv => rhs; rw [← List.dropLast_append_getLast hne]
    simp

theorem reversed_ok {T : Type} {v : alloc.vec.Vec T} {r} (h : vm.reversed v = ok r) :
    r.val = v.val.reverse := by
  unfold vm.reversed at h
  have := reversed_loop_ok _ v (alloc.vec.Vec.new T) rfl h
  simpa [alloc.vec.Vec.new] using this

/-- `addToGroups` by the index of the first group `s` merges with. -/
theorem addToGroups_eq (s : Cedarz.SState) :
    ∀ (gs : List Cedarz.SState), Cedarz.addToGroups s gs =
      match gs.findIdx? (Cedarz.mergeable · s) with
      | some j => gs.set j (Cedarz.merge (gs[j]?.getD default) s)
      | none => gs ++ [s]
  | [] => by simp [Cedarz.addToGroups]
  | g :: gs => by
    simp only [Cedarz.addToGroups, List.findIdx?_cons]
    by_cases hm : Cedarz.mergeable g s = true
    · simp [hm]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      rw [addToGroups_eq s gs]
      cases gs.findIdx? (Cedarz.mergeable · s) <;> simp

theorem find_group_loop_ok {M : CedarxProofs.Mem} {nodes : List term.Node}
    (hC : Canon (TR M nodes)) (groups : alloc.vec.Vec vm.SState) {GS : List Cedarz.SState}
    (hG : List.Forall₂ (SR M nodes) groups.val GS) (s : vm.SState) {S : Cedarz.SState}
    (hs : SR M nodes s S) :
    ∀ (k : Nat) (i : Std.Usize) {j}, groups.val.length - i.val = k → i.val ≤ groups.val.length →
      (∀ i' (h : i' < i.val) (h' : i' < GS.length), Cedarz.mergeable GS[i'] S = false) →
      vm.find_group_loop groups s i = ok j →
      (j.val < groups.val.length ∧ GS.findIdx? (Cedarz.mergeable · S) = some j.val) ∨
      (j.val = groups.val.length ∧ GS.findIdx? (Cedarz.mergeable · S) = none) := by
  have hl := hG.length_eq
  intro k
  induction k with
  | zero =>
    intro i j hk hi hpre h
    rw [vm.find_group_loop] at h
    have : ¬ i < alloc.vec.Vec.len groups := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    right
    refine ⟨by simp [alloc.vec.Vec.len_val, alloc.vec.Vec.length], ?_⟩
    rw [List.findIdx?_eq_none_iff]
    intro g hg
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hg
    simpa using hpre i' (by omega) hi'
  | succ k ih =>
    intro i j hk hi hpre h
    rw [vm.find_group_loop] at h
    have hil : i.val < groups.val.length := by omega
    have hlt : i < alloc.vec.Vec.len groups := (lt_len _ _).mpr hil
    simp only [hlt, ↓reduceIte, index_ok groups i hil, bind_ok] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    have hx := List.Forall₂.get hG hil (by omega)
    simp only [List.get_eq_getElem] at hx
    have hb' := mergeable_ok hC hx hs hb
    cases b with
    | true =>
      simp only [↓reduceIte, ok.injEq] at h
      subst h
      left
      refine ⟨hil, ?_⟩
      rw [List.findIdx?_eq_some_iff_getElem]
      refine ⟨by omega, by simpa using hb'.symm, fun i' hi' => ?_⟩
      simpa using hpre i' hi' (by omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i2, hi2, hiv⟩ := usize_succ i (by have := groups.property; omega)
      rw [hi2, bind_ok] at h
      refine ih i2 (by omega) (by omega) (fun i' hi' hi'' => ?_) h
      rcases Nat.lt_or_eq_of_le (show i' ≤ i.val by omega) with hlt' | heq
      · exact hpre i' hlt' hi''
      · subst heq; exact hb'.symm

theorem find_group_ok {M : CedarxProofs.Mem} {nodes : List term.Node}
    (hC : Canon (TR M nodes)) {groups : alloc.vec.Vec vm.SState} {GS : List Cedarz.SState}
    (hG : List.Forall₂ (SR M nodes) groups.val GS) {s : vm.SState} {S : Cedarz.SState}
    (hs : SR M nodes s S) {j} (h : vm.find_group groups s = ok j) :
    (j.val < groups.val.length ∧ GS.findIdx? (Cedarz.mergeable · S) = some j.val) ∨
    (j.val = groups.val.length ∧ GS.findIdx? (Cedarz.mergeable · S) = none) :=
  find_group_loop_ok hC groups hG s hs _ 0#usize rfl (by simp) (fun _ h => by simp at h) h

theorem forall₂_snoc_left {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {a : α} {u : List β}, List.Forall₂ R (l ++ [a]) u →
      ∃ u' b, u = u' ++ [b] ∧ List.Forall₂ R l u' ∧ R a b
  | [], a, u, h => by
    rcases h with _ | ⟨h1, h2⟩
    cases h2
    exact ⟨[], _, rfl, .nil, h1⟩
  | x :: l, a, u, h => by
    rcases h with _ | ⟨h1, h2⟩
    obtain ⟨u', b, rfl, h3, h4⟩ := forall₂_snoc_left h2
    exact ⟨_ :: u', b, rfl, .cons h1 h3, h4⟩

theorem index_mut_fst {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    {back : α → alloc.vec.Vec α} (hi : i.val < v.val.length)
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back)) :
    x = v.val[i.val] := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok.mp h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  have := index_ok v i hi
  rw [alloc.vec.Vec.index_slice_index] at this
  simp_all

section MergeAll
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem merge_all_loop_ok {c : vm.Ctx I} (hc : c.m = m) :
    ∀ (k : Nat) (x : vm.Mach I) (todo groups : alloc.vec.Vec vm.SState)
      (TS GS : List Cedarz.SState) {merged x'},
      todo.val.length = k → ArenaOK inst view m x.wk x.t →
      List.Forall₂ (SR (memOf m x.wk) x.t.nodes.val) todo.val TS →
      List.Forall₂ (SR (memOf m x.wk) x.t.nodes.val) groups.val GS →
      vm.merge_all_loop inst c.prog c.m.st c.m.rq c.m.li c.store c.req x todo groups
        (alloc.vec.Vec.len todo) = ok (merged, x') →
      MGrows inst view m x x' ∧ Dec (List.Forall₂ (SR (memOf m x'.wk) x'.t.nodes.val) merged.val)
        (MOk x') (TS.reverse.foldl (fun gs s => Cedarz.addToGroups s gs) GS) := by
  intro k
  induction k with
  | zero =>
    intro x todo groups TS GS merged x' hk hA hT hG h
    rw [vm.merge_all_loop] at h
    have : ¬ alloc.vec.Vec.len todo > 0#usize := by
      simp [alloc.vec.Vec.length, hk]
    simp only [this, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have : TS = [] := by
      have := hT.length_eq; rw [hk] at this; exact List.eq_nil_of_length_eq_zero this.symm
    subst this
    exact ⟨MGrows.refl hA, Dec.of hG⟩
  | succ k ih =>
    intro x todo groups TS GS merged x' hk hA hT hG h
    rw [vm.merge_all_loop] at h
    have : alloc.vec.Vec.len todo > 0#usize := by
      simp [alloc.vec.Vec.length, hk]
    simp only [this, ↓reduceIte] at h
    obtain ⟨⟨o, todo1⟩, hp, h⟩ := bind_eq_ok.mp h
    have hP := spec_ok_imp (alloc.vec.Vec.pop_spec alloc.alloc.Global todo) hp
    simp only [WP.uncurry'] at hP
    obtain ⟨ho, ht1⟩ := hP
    have hne : todo.val ≠ [] := by intro e; rw [e] at hk; simp at hk
    rw [List.getLast?_eq_some_getLast hne] at ho
    subst ho
    have hT' := hT
    rw [← List.dropLast_append_getLast hne] at hT'
    obtain ⟨TS1, SL, rfl, hT1, hsl⟩ := forall₂_snoc_left hT'
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨x1, todo2, groups1⟩, hstep, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨j, hj, hstep⟩ := bind_eq_ok.mp hstep
    have hF := find_group_ok hA.arena.canon hG hsl hj
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.foldl_cons]
    rw [addToGroups_eq]
    have hlen1 : todo1.val.length = k := by rw [ht1]; simp; omega
    have hT1' : List.Forall₂ (SR (memOf m x.wk) x.t.nodes.val) todo1.val TS1 := by
      rw [ht1]; exact hT1
    have hGl := hG.length_eq
    rcases hF with ⟨hjl, hjf⟩ | ⟨hjl, hjf⟩
    · have hjlt : j < alloc.vec.Vec.len groups := (lt_len _ _).mpr hjl
      rw [if_pos hjlt] at hstep
      obtain ⟨⟨x2, groups2⟩, hm, hstep⟩ := bind_eq_ok.mp hstep
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      obtain ⟨⟨s1, back⟩, hb, hm⟩ := bind_eq_ok.mp hm
      simp only [uncurry_apply_pair] at hm
      obtain ⟨⟨x3, s2⟩, hmi, hm⟩ := bind_eq_ok.mp hm
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have hback := index_mut_ok hb s2
      have hs1 := index_mut_fst hjl hb
      have hgj := List.Forall₂.get hG hjl (by omega)
      simp only [List.get_eq_getElem] at hgj
      rw [← hs1] at hgj
      have M1 := merge_into_spec hplat hS (c := ⟨c.prog, ⟨m.st, m.rq, m.li⟩, c.store, c.req⟩)
        rfl hA hgj hsl (by simpa [hc] using hmi)
      obtain ⟨G', hG', eG'⟩ := M1.dec
      have T := M1.grows.tr_fun
      have := ih _ todo1 _ TS1 (GS.set j.val G') hlen1 M1.grows.ok
        (hT1'.imp fun _ _ h => h.mono T)
        (by rw [hback]; exact List.forall₂_set' j.val (hG.imp fun _ _ h => h.mono T) hG') h
      refine ⟨M1.grows.trans this.1, ?_⟩
      refine Dec.congr (f := fun gs => TS1.reverse.foldl (fun gs s => Cedarz.addToGroups s gs) gs)
        this.2 (fun hok => ?_)
      rw [hjf]
      simp only
      rw [eG' (this.1.ok_back hok), List.getElem?_eq_getElem (by omega)]
      rfl
    · have hjlt : ¬ j < alloc.vec.Vec.len groups := fun e => by
        have := (lt_len _ _).mp e; omega
      rw [if_neg hjlt] at hstep
      obtain ⟨⟨x2, groups2⟩, hm, hstep⟩ := bind_eq_ok.mp hstep
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      obtain ⟨g2, hg2, hm⟩ := bind_eq_ok.mp hm
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have := ih _ todo1 _ TS1 (GS ++ [SL]) hlen1 hA hT1'
        (by rw [push_ok hg2]; exact List.rel_append hG (.cons hsl .nil)) h
      rw [hjf]
      exact this

theorem merge_all_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {ss : alloc.vec.Vec vm.SState} {HS : List Cedarz.SState}
    (hss : List.Forall₂ (SR (memOf m x.wk) x.t.nodes.val) ss.val HS) {merged x'}
    (h : vm.merge_all inst c x ss = ok (merged, x')) :
    MGrows inst view m x x' ∧ Dec (List.Forall₂ (SR (memOf m x'.wk) x'.t.nodes.val) merged.val)
      (MOk x') (Cedarz.mergeAll HS) := by
  unfold vm.merge_all at h
  obtain ⟨todo, ht, h⟩ := bind_eq_ok.mp h
  have hT : List.Forall₂ (SR (memOf m x.wk) x.t.nodes.val) todo.val HS.reverse := by
    rw [reversed_ok ht]; exact List.forall₂_reverse_iff.mpr hss
  have := merge_all_loop_ok hplat hS hc _ x todo (alloc.vec.Vec.new _) HS.reverse [] rfl hA hT
    .nil h
  rw [List.reverse_reverse] at this
  exact this

end MergeAll

end CedarzProofs
