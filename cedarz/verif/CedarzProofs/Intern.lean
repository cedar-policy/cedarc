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

import CedarzProofs.NodeEq

/-!
# The arena is canonical, and `intern` keeps it so

`Arena inst view m wk t` is the invariant of the term arena `t` in the memory `m`, `wk`, for an
index `inst` with view `view`:

- every id decodes to a term (`TR`);
- two ids that decode to the same term are equal;
- every id is among the ids the index has for the hash of its node.

`intern_spec` says that, for every index meeting `IndexSpec`, `intern` returns an id that
decodes to the term of the node it is given, unless it finds the arena full, and keeps the
invariant. This is the canonicity of §12.2 of the design: the VM may compare ids where `runSym`
compares terms.
-/

open Aeneas Aeneas.Std Result
open cedarz_kernel cedarx_kernel
open Cedar.Spec Cedar.Data
open Cedarz (Term)
open Cedarx Cedarx.Packed
open KernelProofs

namespace CedarzProofs

/-! ### `TR` -/

theorem TR.lt {M : KernelProofs.Mem} {nodes : List term.Node} {i : Nat} {t : Term}
    (h : TR M nodes i t) : i < nodes.length := (TR_iff.mp h).1

/-- `TR` on a prefix of the arena: an id below its length decodes the same in both. -/
theorem TR.prefix_iff {M : KernelProofs.Mem} {nodes more : List term.Node} :
    ∀ (i : Nat) {t : Term}, i < nodes.length → (TR M (nodes ++ more) i t ↔ TR M nodes i t) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro t hi
    rw [TR_iff, TR_iff]
    have hget : (nodes ++ more)[i]'(by simp; omega) = nodes[i] := List.getElem_append_left hi
    constructor
    · rintro ⟨_, hn⟩
      refine ⟨hi, ?_⟩
      rw [hget] at hn
      exact hn.mono (fun _ _ h => h) (fun j u ⟨hj, hu⟩ => ⟨hj, (ih j hj (by omega)).mp hu⟩)
    · rintro ⟨_, hn⟩
      refine ⟨by simp; omega, ?_⟩
      rw [hget]
      exact hn.mono (fun _ _ h => h) (fun j u ⟨hj, hu⟩ => ⟨hj, (ih j hj (by omega)).mpr hu⟩)

theorem TR.append {M : KernelProofs.Mem} {nodes more : List term.Node} {i : Nat} {t : Term}
    (h : TR M nodes i t) : TR M (nodes ++ more) i t :=
  (TR.prefix_iff i h.lt).mpr h

/-- `TR` grows with the memory. -/
theorem TR.mono_mem {M M' : KernelProofs.Mem} {nodes : List term.Node}
    (hM : ∀ v c, CellO M v c → CellO M' v c) :
    ∀ (i : Nat) {t : Term}, TR M nodes i t → TR M' nodes i t := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro t h
    obtain ⟨hi, hn⟩ := TR_iff.mp h
    exact TR_iff.mpr ⟨hi, hn.mono hM (fun j u ⟨hj, hu⟩ => ⟨hj, ih j hj hu⟩)⟩

/-- The node at `i` relates to the term of `i`, with the arena as the child relation. -/
theorem TR.node {M : KernelProofs.Mem} {nodes : List term.Node} {i : Nat} {t : Term}
    (h : TR M nodes i t) : NodeR M (TR M nodes) (nodes[i]'h.lt) t := by
  obtain ⟨_, hn⟩ := TR_iff.mp h
  exact hn.mono (fun _ _ h => h) (fun _ _ ⟨_, hu⟩ => hu)

/-- A node whose children decode in the arena decodes at the end of the arena it is pushed
    onto. -/
theorem TR.push {M : KernelProofs.Mem} {nodes : List term.Node} {n : term.Node} {t : Term}
    (h : NodeR M (TR M nodes) n t) : TR M (nodes ++ [n]) nodes.length t := by
  rw [TR_iff]
  refine ⟨by simp, ?_⟩
  simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
  exact h.mono (fun _ _ h => h) (fun j u hu => ⟨hu.lt, hu.append⟩)

/-! ### The invariant -/

/-- The invariant of the arena `t` in the memory `m`, `wk`, for the index `inst` with view
    `view`. -/
structure Arena {I : Type} (inst : index.Index I) (view : I → Std.U64 → List Std.U32)
    (m : term.Mem) (wk : alloc.vec.Vec Std.U8) (t : term.Terms I) : Prop where
  /-- Every id decodes. -/
  wf : ∀ i, i < t.nodes.val.length → ∃ u, TR (memOf m wk) t.nodes.val i u
  /-- One id per term. -/
  inj : ∀ i j u, TR (memOf m wk) t.nodes.val i u → TR (memOf m wk) t.nodes.val j u → i = j
  /-- Every id is in the bucket of its node's hash. -/
  complete : ∀ i (hi : i < t.nodes.val.length) h,
    term.node_hash m wk (t.nodes.val[i]) = ok h → ∃ k : Std.U32, k.val = i ∧ k ∈ view t.idx h
  /-- The arena is below `MAX_TERMS`, so ids are `u32`. -/
  small : t.nodes.val.length ≤ 0x7FFF_FFFF

/-- The invariant is about the nodes and the index only. -/
theorem Arena.congr {I : Type} {inst : index.Index I} {view : I → Std.U64 → List Std.U32}
    {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t t' : term.Terms I} (hn : t'.nodes = t.nodes)
    (hi : t'.idx = t.idx) (hA : Arena inst view m wk t) : Arena inst view m wk t' := by
  obtain ⟨h1, h2, h3, h4⟩ := hA
  exact ⟨by rw [hn]; exact h1, by rw [hn]; exact h2, by rw [hn, hi]; exact h3, by rw [hn]; exact h4⟩

theorem Arena.canon {I : Type} {inst : index.Index I} {view : I → Std.U64 → List Std.U32}
    {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I} (hA : Arena inst view m wk t) :
    Canon (TR (memOf m wk) t.nodes.val) :=
  ⟨fun j _ _ h1 h2 => TR.det j h1 h2, hA.inj⟩

/-! ### `find_in` -/

theorem cast_u32_usize (k : Std.U32) : (UScalar.cast .Usize k).val = k.val :=
  U32.cast_Usize_val_eq k

theorem find_in_loop_spec (hplat : System.Platform.numBits = 64) (m : term.Mem)
    (wk : alloc.vec.Vec Std.U8) (nodes : alloc.vec.Vec term.Node) (cands : alloc.vec.Vec Std.U32)
    (n : term.Node) (u : Term)
    (hwf : ∀ i, i < nodes.val.length → ∃ u', TR (memOf m wk) nodes.val i u')
    (hC : Canon (TR (memOf m wk) nodes.val)) (hn : NodeR (memOf m wk) (TR (memOf m wk) nodes.val) n u) :
    ∀ (k : Nat) (i : Std.Usize), cands.val.length - i.val = k →
      term.find_in_loop m.st m.rq m.li wk nodes cands n i ⦃ r =>
        match r with
        | some j => j ∈ cands.val.drop i.val ∧ TR (memOf m wk) nodes.val j.val u
        | none => ∀ j ∈ cands.val.drop i.val, ¬ TR (memOf m wk) nodes.val j.val u ⦄ := by
  have hc : cands.val.length ≤ Usize.max := cands.property
  intro k
  induction k with
  | zero =>
    intro i hk
    rw [term.find_in_loop]
    have : ¬ i < alloc.vec.Vec.len cands := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    intro j hj
    rw [List.drop_eq_nil_of_le (by omega)] at hj; simp at hj
  | succ k ih =>
    intro i hk
    rw [term.find_in_loop]
    have hlt' : i.val < cands.val.length := by omega
    have hlt : i < alloc.vec.Vec.len cands := (lt_len _ _).mpr hlt'
    simp only [hlt, ↓reduceIte, index_ok cands i hlt', bind_ok, lift]
    have hdrop : cands.val.drop i.val = cands.val[i.val] :: cands.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt'
    generalize hkk : cands.val[i.val] = kk at hdrop
    have hcast := cast_u32_usize kk
    split
    · rename_i hin
      have hin' : kk.val < nodes.val.length := by
        rw [← hcast]; exact (lt_len _ _).mp hin
      simp only [index_ok nodes _ (by rw [hcast]; exact hin'), bind_ok]
      obtain ⟨u', hu'⟩ := hwf kk.val hin'
      have hnode : NodeR (memOf m wk) (TR (memOf m wk) nodes.val)
          (nodes.val[(UScalar.cast .Usize kk).val]'(by rw [hcast]; exact hin')) u' := by
        have := hu'.node; simp only [hcast]; exact this
      step with node_eq_spec hplat m wk hC hnode hn as ⟨b, hb⟩
      split
      · rename_i hbt
        simp only [WP.spec_ok]
        refine ⟨by rw [hdrop]; simp, ?_⟩
        rw [← hb.mp hbt]; exact hu'
      · rename_i hbf
        step as ⟨i5, hi5⟩
        apply WP.spec_mono (ih i5 (by omega))
        intro r hr
        rw [show i5.val = i.val + 1 by omega] at hr
        split at hr
        · exact ⟨by rw [hdrop]; exact List.mem_cons_of_mem _ hr.1, hr.2⟩
        · intro j hj
          rw [hdrop] at hj
          rcases List.mem_cons.mp hj with rfl | hj
          · intro hj'; exact hbf (hb.mpr (TR.det _ hu' hj'))
          · exact hr j hj
    · rename_i hout
      have hout' : ¬ kk.val < nodes.val.length := by
        intro h; exact hout ((lt_len _ _).mpr (by rw [hcast]; exact h))
      step as ⟨i4, hi4⟩
      apply WP.spec_mono (ih i4 (by omega))
      intro r hr
      rw [show i4.val = i.val + 1 by omega] at hr
      split at hr
      · exact ⟨by rw [hdrop]; exact List.mem_cons_of_mem _ hr.1, hr.2⟩
      · intro j hj
        rw [hdrop] at hj
        rcases List.mem_cons.mp hj with rfl | hj
        · intro hj'; exact hout' hj'.lt
        · exact hr j hj

/-! ### `intern` -/

theorem spec_ok_imp {α : Type} {m : Std.Result α} {P : α → Prop} {r : α} (hs : m ⦃ P ⦄)
    (h : m = ok r) : P r := by
  rw [h] at hs; exact (WP.spec_ok r).mp hs

/-- `intern` returns the id of the term of `n`, adding the node if the term is new, and keeps
    the invariant; for every index that meets `IndexSpec`. When it finds the arena full it
    sets `full` and returns `FALSE`; `full` stays set. -/
theorem intern_spec (hplat : System.Platform.numBits = 64) {I : Type} {inst : index.Index I}
    {view : I → Std.U64 → List Std.U32} (hS : IndexSpec inst view) {m : term.Mem}
    {wk : alloc.vec.Vec Std.U8} {t : term.Terms I} {n : term.Node} {u : Term}
    (hA : Arena inst view m wk t) (hn : NodeR (memOf m wk) (TR (memOf m wk) t.nodes.val) n u)
    {k : Std.U32} {t' : term.Terms I} (h : term.intern inst m wk t n = ok (k, t')) :
    (TR (memOf m wk) t'.nodes.val k.val u ∨ (k = term.FALSE ∧ t'.full = true)) ∧
      Arena inst view m wk t' ∧
      (∃ more, t'.nodes.val = t.nodes.val ++ more) ∧ (t.full = true → t'.full = true) := by
  have hC := hA.canon
  unfold term.intern at h
  obtain ⟨h0, hh0, h⟩ := bind_eq_ok.mp h
  obtain ⟨found, hfound, h⟩ := bind_eq_ok.mp h
  unfold term.lookup at hfound
  obtain ⟨o, ho, hfound⟩ := bind_eq_ok.mp hfound
  have hfind := hS.find _ _ _ ho
  -- the candidates found
  have hres : match found with
      | some j => TR (memOf m wk) t.nodes.val j.val u
      | none => ∀ j, TR (memOf m wk) t.nodes.val j u → False := by
    cases o with
    | none =>
      simp only [ok.injEq] at hfound; subst hfound
      simp only at hfind ⊢
      intro j hj
      obtain ⟨kk, hkk, hmem⟩ := hA.complete j hj.lt h0
        (by rw [← hh0]; exact node_hash_eq hplat m wk hC hj.node hn)
      rw [hfind] at hmem; simp at hmem
    | some c =>
      simp only at hfound hfind
      have hsp := spec_ok_imp (find_in_loop_spec hplat m wk t.nodes c n u hA.wf hC hn _ 0#usize rfl)
        hfound
      cases found with
      | some j => exact hsp.2
      | none =>
        intro j hj
        obtain ⟨kk, hkk, hmem⟩ := hA.complete j hj.lt h0
          (by rw [← hh0]; exact node_hash_eq hplat m wk hC hj.node hn)
        rw [← hfind.1] at hmem
        exact hsp kk (by simpa using hmem) (hkk ▸ hj)
  cases found with
  | some j =>
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.inl hres, hA, ⟨[], by simp⟩, id⟩
  | none =>
    simp only at h
    split at h
    · simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨.inr ⟨rfl, rfl⟩, Arena.congr (t := t) rfl rfl hA, ⟨[], by simp⟩, fun _ => rfl⟩
    · rename_i hsmall
      have hsmall' : t.nodes.val.length < 0x7FFF_FFFF := by
        have : ¬ (0x7FFF_FFFF ≤ t.nodes.val.length) := by
          intro e; apply hsmall
          rw [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val]
          simpa [term.MAX_TERMS] using e
        omega
      simp only [lift, bind_ok] at h
      obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
      obtain ⟨t1, ht1, h⟩ := bind_eq_ok.mp h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hval := push_ok hv
      have hkv : (UScalar.cast UScalarTy.U32 (alloc.vec.Vec.len t.nodes)).val = t.nodes.val.length := by
        rw [UScalar.cast_val_eq, alloc.vec.Vec.len_val]
        simp only [UScalarTy.numBits, alloc.vec.Vec.length]
        apply Nat.mod_eq_of_lt; omega
      have hadd := hS.add _ _ _ _ ht1
      simp only
      refine ⟨.inl ?_, ?_, ⟨[n], hval⟩, id⟩
      · rw [hval, hkv]; exact TR.push hn
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro i hi
          rw [hval] at hi ⊢
          simp only [List.length_append, List.length_singleton] at hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · obtain ⟨u', hu'⟩ := hA.wf i hi; exact ⟨u', hu'.append⟩
          · exact ⟨u, TR.push hn⟩
        · intro i j w hi hj
          rw [hval] at hi hj
          have hlen := t.nodes.val.length
          by_cases hi' : i < t.nodes.val.length <;> by_cases hj' : j < t.nodes.val.length
          · exact hA.inj i j w ((TR.prefix_iff i hi').mp hi) ((TR.prefix_iff j hj').mp hj)
          · have hjl : j = t.nodes.val.length := by have := hj.lt; simp at this; omega
            subst hjl
            have := TR.det _ hj (TR.push hn); subst this
            exact (hres i ((TR.prefix_iff i hi').mp hi)).elim
          · have hil : i = t.nodes.val.length := by have := hi.lt; simp at this; omega
            subst hil
            have := TR.det _ hi (TR.push hn); subst this
            exact (hres j ((TR.prefix_iff j hj').mp hj)).elim
          · have := hi.lt; have := hj.lt; simp at *; omega
        · intro i hi hh hhash
          rw [hadd]
          simp only [hval, List.length_append, List.length_singleton] at hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · have e : (t.nodes.val ++ [n])[i]'(by simp; omega) = t.nodes.val[i] :=
              List.getElem_append_left hi'
            simp only [hval, e] at hhash
            obtain ⟨kk, hkk, hmem⟩ := hA.complete i hi' hh hhash
            refine ⟨kk, hkk, ?_⟩
            by_cases e2 : hh = h0
            · subst e2; simp [Function.update, hmem]
            · simp [Function.update, e2, hmem]
          · simp only [hval, List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_cons_zero] at hhash
            rw [hhash] at hh0
            simp only [ok.injEq] at hh0; subst hh0
            refine ⟨_, hkv, ?_⟩
            simp [Function.update]
        · rw [hval]; simp; omega

/-! ### The working arena grows -/

/-- The hash of a node that decodes does not change when the working arena grows. -/
theorem node_hash_grow (hplat : System.Platform.numBits = 64) {m : term.Mem}
    {wk wk' : alloc.vec.Vec Std.U8} {xs : List Std.U8} (hw : wk'.val = wk.val ++ xs)
    {C : Nat → Term → Prop} {n : term.Node} {u : Term} (hn : NodeR (memOf m wk) C n u) :
    term.node_hash m wk' n = term.node_hash m wk n := by
  cases hn
  case lit c v h1 h2 =>
    simp only [term.node_hash]
    rw [(spec_valOf (vhash_spec hplat m wk h2 h1)).1,
      (spec_valOf (vhash_spec hplat m wk' h2 (CellO.push_wk h1 hw))).1,
      (spec_valOf (vhash_spec hplat m wk h2 h1)).2,
      (spec_valOf (vhash_spec hplat m wk' h2 (CellO.push_wk h1 hw))).2]
  all_goals rfl

/-- The invariant holds when the working arena grows. -/
theorem Arena.grow (hplat : System.Platform.numBits = 64) {I : Type} {inst : index.Index I}
    {view : I → Std.U64 → List Std.U32} {m : term.Mem} {wk wk' : alloc.vec.Vec Std.U8}
    {xs : List Std.U8} (hw : wk'.val = wk.val ++ xs) {t : term.Terms I}
    (hA : Arena inst view m wk t) : Arena inst view m wk' t := by
  have hM : ∀ v c, CellO (memOf m wk) v c → CellO (memOf m wk') v c :=
    fun _ _ h => CellO.push_wk h hw
  refine ⟨?_, ?_, ?_, hA.small⟩
  · intro i hi
    obtain ⟨u, hu⟩ := hA.wf i hi
    exact ⟨u, TR.mono_mem hM i hu⟩
  · intro i j u hi hj
    obtain ⟨ui, hui⟩ := hA.wf i hi.lt
    obtain ⟨uj, huj⟩ := hA.wf j hj.lt
    have e1 := TR.det i (TR.mono_mem hM i hui) hi
    have e2 := TR.det j (TR.mono_mem hM j huj) hj
    subst e1; subst e2
    exact hA.inj i j _ hui huj
  · intro i hi h hh
    obtain ⟨u, hu⟩ := hA.wf i hi
    rw [node_hash_grow hplat hw hu.node] at hh
    exact hA.complete i hi h hh

end CedarzProofs
