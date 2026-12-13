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

import CedarzProofs.Ops

/-!
# One step

`step_i` on a Rust instruction emits the successors of `stepI` on the related Lean instruction
(`InstrR`), and `step` those of `step`.
-/

open Aeneas Aeneas.Std Result
open cedarz_kernel cedarx_kernel
open Cedar.Spec Cedar.Data
open Cedarz (Term)
open Cedarx Cedarx.Packed
open KernelProofs

namespace CedarzProofs

set_option hygiene false in
/-- Split `h : (f >>= fun out1 => ok (a, b)) = ok (c, d)` into `hout1 : f = ok out1` and
    `a = c`, `b = d`, substituted. -/
local macro "out_ok" : tactic => `(tactic| (
  obtain ⟨out1, hout1, h⟩ := bind_eq_ok.mp h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h))

variable {I : Type} {inst : index.Index I} {view : I → Std.U64 → List Std.U32}

/-! ### Small facts -/

theorem Dec.congr {α β : Type} {P : β → Prop} {ok : Prop} {f : α → β} {a a' : α}
    (h : Dec P ok (f a')) (e : ok → a' = a) : Dec P ok (f a) := by
  obtain ⟨b, hb, hb2⟩ := h
  exact ⟨b, hb, fun hok => by rw [hb2 hok, e hok]⟩

theorem Emits.congr {m : term.Mem} {x x' : vm.Mach I} {out out' : alloc.vec.Vec vm.Succ}
    {α : Type} {f : α → List Cedarz.Succ} {a a' : α}
    (h : Emits inst view m x x' out out' (f a')) (e : MOk x' → a' = a) :
    Emits inst view m x x' out out' (f a) :=
  ⟨h.grows, by obtain ⟨rs, h1, h2⟩ := h.new; exact ⟨rs, h1, h2.congr e⟩⟩

theorem Emits.drop {m : term.Mem} {x : vm.Mach I} (hA : ArenaOK inst view m x.wk x.t)
    {out out' : alloc.vec.Vec vm.Succ} (h : alloc.vec.Vec.push out vm.Succ.Drop = ok out') :
    Emits inst view m x x out out' [.drop] :=
  Emits.one (SBuilt.of_succ hA (r := .Drop) (U := .drop) trivial) h

theorem usize_sub (i j : Std.Usize) (h : j.val ≤ i.val) :
    ∃ k : Std.Usize, i - j = ok k ∧ k.val = i.val - j.val := by
  obtain ⟨k, hk, hv⟩ := spec_exists (UScalar.sub_spec (x := i) (y := j) h)
  exact ⟨k, hk, hv.1⟩

theorem top_n_loop_ok (stack : alloc.vec.Vec Std.U32) (len : Std.Usize)
    (hlen : len.val = stack.val.length) :
    ∀ (k : Nat) (v : alloc.vec.Vec Std.U32) (i : Std.Usize) {r}, len.val - i.val = k →
      i.val ≤ len.val → vm.top_n_loop stack v len i = ok r →
      r.val = v.val ++ stack.val.drop i.val := by
  intro k
  induction k with
  | zero =>
    intro v i r hk hi h
    rw [vm.top_n_loop] at h
    have : ¬ i < len := by rw [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ k ih =>
    intro v i r hk hi h
    rw [vm.top_n_loop] at h
    have hlt : i < len := by rw [UScalar.lt_equiv]; omega
    have hil : i.val < stack.val.length := by omega
    simp only [hlt, ↓reduceIte, index_ok stack i hil, bind_ok] at h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok.mp h
    obtain ⟨i2, hi2, hiv⟩ := usize_succ i (by have := stack.property; omega)
    rw [hi2, bind_ok] at h
    rw [ih v1 i2 (by omega) (by omega) h, push_ok hv1, hiv, List.append_assoc]
    congr 1
    rw [List.drop_eq_getElem_cons hil]; rfl

theorem top_n_ok {stack : alloc.vec.Vec Std.U32} {n : Std.Usize}
    (hn : n.val ≤ stack.val.length) {r} (h : vm.top_n stack n = ok r) :
    r.val = stack.val.drop (stack.val.length - n.val) := by
  unfold vm.top_n at h
  have hle : n ≤ alloc.vec.Vec.len stack := by
    rw [UScalar.le_equiv, alloc.vec.Vec.len_val]; simpa [alloc.vec.Vec.length] using hn
  simp only [hle, ↓reduceIte] at h
  obtain ⟨i, hi, hiv⟩ := usize_sub (alloc.vec.Vec.len stack) n (by simpa using hn)
  rw [hi, bind_ok] at h
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hiv
  have := top_n_loop_ok stack _ (by simp [alloc.vec.Vec.len_val, alloc.vec.Vec.length]) _ _ i rfl
    (by simp [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega) h
  rw [this, hiv]; simp [alloc.vec.Vec.new]

/-- The top `n` cells of a stack, in evaluation order. -/
theorem IdsR.top {C : Nat → Term → Prop} {ts : List Std.U32} {L : List Term}
    (h : IdsR C ts L.reverse) (n : Nat) (hn : n ≤ L.length) :
    IdsR C (ts.drop (ts.length - n)) (L.take n).reverse := by
  have hl := h.length_eq
  simp only [List.length_reverse] at hl
  have := List.forall₂_drop (ts.length - n) h
  rwa [List.drop_reverse, show L.length - (ts.length - n) = n by omega] at this

section Pure
variable {m : term.Mem}

theorem norm_all_loop_ok {x : vm.Mach I} (hA : ArenaOK inst view m x.wk x.t)
    {facts : alloc.vec.Vec (Std.U32 × Bool)} {lf : List (Term × Bool)}
    (hF : FactsR (memOf m x.wk) x.t.nodes.val facts.val lf.reverse)
    {ts : alloc.vec.Vec Std.U32} {lts : List Term} (hts : IdsR (MTR m x) ts.val lts) :
    ∀ (k : Nat) (v : alloc.vec.Vec Std.U32) (i : Std.Usize) {r}, ts.val.length - i.val = k →
      i.val ≤ ts.val.length → IdsR (MTR m x) v.val ((lts.take i.val).map (Cedarz.norm lf)) →
      vm.norm_all_loop x.t facts ts v i = ok r →
      IdsR (MTR m x) r.val (lts.map (Cedarz.norm lf)) := by
  have hl := hts.length_eq
  intro k
  induction k with
  | zero =>
    intro v i r hk hi hv h
    rw [vm.norm_all_loop] at h
    have : ¬ i < alloc.vec.Vec.len ts := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    rwa [List.take_of_length_le (by omega)] at hv
  | succ k ih =>
    intro v i r hk hi hv h
    rw [vm.norm_all_loop] at h
    have hil : i.val < ts.val.length := by omega
    have hlt : i < alloc.vec.Vec.len ts := (lt_len _ _).mpr hil
    simp only [hlt, ↓reduceIte, index_ok ts i hil, bind_ok] at h
    obtain ⟨y, hy, h⟩ := bind_eq_ok.mp h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok.mp h
    obtain ⟨i2, hi2, hiv⟩ := usize_succ i (by have := ts.property; omega)
    rw [hi2, bind_ok] at h
    have hx := hts.get hil (by omega)
    simp only [List.get_eq_getElem] at hx
    have hy' := norm_x hA hF hx hy
    refine ih v1 i2 (by omega) (by omega) ?_ h
    rw [push_ok hv1, hiv, List.take_add_one, List.getElem?_eq_getElem (by omega)]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
    exact IdsR.append hv (.cons hy' .nil)

theorem norm_all_ok {x : vm.Mach I} (hA : ArenaOK inst view m x.wk x.t)
    {facts : alloc.vec.Vec (Std.U32 × Bool)} {lf : List (Term × Bool)}
    (hF : FactsR (memOf m x.wk) x.t.nodes.val facts.val lf.reverse)
    {ts : alloc.vec.Vec Std.U32} {lts : List Term} (hts : IdsR (MTR m x) ts.val lts) {r}
    (h : vm.norm_all x.t facts ts = ok r) : IdsR (MTR m x) r.val (lts.map (Cedarz.norm lf)) :=
  norm_all_loop_ok hA hF hts _ _ 0#usize rfl (by simp) (by simp [alloc.vec.Vec.new]; exact .nil) h

end Pure

section Steps
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem op_n_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (hA : ArenaOK inst view m x.wk x.t)
    {s : vm.SState} {S : Cedarz.SState} (hs : SR (memOf m x.wk) x.t.nodes.val s S)
    (hpc : s.pc.val < Usize.max) {o : term.SOp} {lo : Cedarz.Op} (ho : OpR o lo) {n : Std.Usize}
    (hn : ∀ k, lo = .ext (.isInRange k) → n.val = k)
    {out : alloc.vec.Vec vm.Succ} {x' : vm.Mach I} {out' : alloc.vec.Vec vm.Succ}
    (h : vm.op_n inst c x s o n out = ok (x', out')) :
    Emits inst view m x x' out out' (Cedarz.opN C S lo n.val) := by
  have hl := hs.stack.length_eq
  simp only [List.length_reverse] at hl
  unfold vm.op_n at h
  unfold Cedarz.opN Cedarz.popN
  by_cases hle : n ≤ alloc.vec.Vec.len s.stack
  · have hle' : n.val ≤ S.stack.length := by
      rw [UScalar.le_equiv, alloc.vec.Vec.len_val] at hle
      simp only [alloc.vec.Vec.length] at hle; omega
    simp only [hle, ↓reduceIte] at h
    simp only [hle', ↓reduceIte]
    obtain ⟨ts, hts, h⟩ := bind_eq_ok.mp h
    obtain ⟨tn, htn, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨r, x1⟩, hr, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨i, hi, hiv⟩ := usize_sub (alloc.vec.Vec.len s.stack) n hle
    rw [hi, bind_ok] at h
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hiv
    have hts' : IdsR (MTR m x) ts.val (S.stack.take n.val).reverse := by
      rw [top_n_ok (by omega) hts]; exact hs.stack.top n.val hle'
    have htn' := norm_all_ok hA hs.facts hts' htn
    have B := sym_op_spec hplat hS hctx hA ho htn'
      (fun k e => by
        rw [List.length_map, List.length_reverse, List.length_take, ← hn k e]; omega) hr
    obtain ⟨R', hR', eR⟩ := B.dec
    have E := finish_op_spec hplat hS hctx.mem B.grows.ok (hs.mono B.grows.tr_fun) hpc
      (n := n.val) (by omega) hR' h
    exact (Emits.of_grows B.grows E).congr (fun hok => eR (E.grows.ok_back hok))
  · simp only [hle, ↓reduceIte] at h
    have hle' : ¬ n.val ≤ S.stack.length := by
      rw [UScalar.le_equiv, alloc.vec.Vec.len_val] at hle
      simp only [alloc.vec.Vec.length] at hle; omega
    simp only [hle', ↓reduceIte]
    out_ok
    exact Emits.drop hA hout1

end Steps

/-! ### Jumps -/

section Jumps
variable {m : term.Mem}

theorem SR.with_pc {M : KernelProofs.Mem} {nodes : List term.Node} {s : vm.SState}
    {S : Cedarz.SState} (hs : SR M nodes s S) {p : Std.Usize} {P : Nat} (hp : p.val = P) :
    SR M nodes { s with pc := p } { S with pc := P } :=
  ⟨hp, hs.facts, hs.rest, hs.stack, hs.res, hs.hnd, hs.err⟩

theorem SR.pop {M : KernelProofs.Mem} {nodes : List term.Node} {s : vm.SState}
    {S : Cedarz.SState} (hs : SR M nodes s S) {c : Term} {rest : List Term}
    (hS : S.stack = c :: rest) {i : Std.Usize} (hi : i.val = s.stack.val.length - 1)
    {v : alloc.vec.Vec Std.U32} (hv : v.val = s.stack.val.take i.val) :
    SR M nodes { s with stack := v } { S with stack := rest } := by
  have hl := hs.stack.length_eq
  simp only [List.length_reverse] at hl
  have hl1 : S.stack.length = rest.length + 1 := by rw [hS]; rfl
  refine ⟨hs.pc, hs.facts, hs.rest, ?_, hs.res, hs.hnd, hs.err⟩
  simp only
  rw [hv, show rest = S.stack.drop 1 by rw [hS]; rfl,
    ← take_reverse_drop S.stack (keep := i.val) (n := 1) (by omega)]
  exact hs.stack.take i.val

/-- The top of a stack. -/
theorem IdsR.last {C : Nat → Term → Prop} {ts : List Std.U32} {L : List Term}
    (h : IdsR C ts L.reverse) {c : Term} {rest : List Term} (hL : L = c :: rest)
    (hi : ts.length - 1 < ts.length) : C (ts[ts.length - 1]'hi).val c := by
  subst hL
  have hl := h.length_eq
  simp only [List.length_reverse, List.length_cons] at hl
  have := h.get (i := ts.length - 1) hi (by simp; omega)
  simp only [List.get_eq_getElem, List.reverse_cons] at this
  rw [List.getElem_append_right (by simp; omega)] at this
  simpa [show ts.length - 1 - rest.reverse.length = 0 by simp; omega] using this

/-- The stack is empty, or its top and the rest. -/
theorem SBuilt.next {x : vm.Mach I} (hA : ArenaOK inst view m x.wk x.t) {s : vm.SState}
    {S : Cedarz.SState} (h : SR (memOf m x.wk) x.t.nodes.val s S) :
    SBuilt inst view m x x (.Next s) (.next S) :=
  SBuilt.of_succ hA h

theorem stack_cases {M : KernelProofs.Mem} {nodes : List term.Node} {s : vm.SState}
    {S : Cedarz.SState} (hs : SR M nodes s S) :
    (alloc.vec.Vec.len s.stack = 0#usize ∧ S.stack = []) ∨
    (¬ alloc.vec.Vec.len s.stack = 0#usize ∧ ∃ c rest, S.stack = c :: rest) := by
  have hl := hs.stack.length_eq
  simp only [List.length_reverse] at hl
  rcases hS : S.stack with _ | ⟨c, rest⟩
  · left; refine ⟨?_, rfl⟩
    rw [UScalar.eq_equiv, alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length, hl, hS]
  · right; refine ⟨?_, c, rest, rfl⟩
    rw [UScalar.eq_equiv, alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length, hl, hS]

theorem jump_if_spec {x : vm.Mach I} (hA : ArenaOK inst view m x.wk x.t) {s : vm.SState}
    {S : Cedarz.SState} (hs : SR (memOf m x.wk) x.t.nodes.val s S) (hpc : s.pc.val < Usize.max)
    (w : Bool) {t : Std.Usize} {out out' : alloc.vec.Vec vm.Succ}
    (h : vm.jump_if inst x s w t out = ok out') :
    Emits inst view m x x out out' (Cedarz.jumpIf S w t.val) := by
  have hl := hs.stack.length_eq
  simp only [List.length_reverse] at hl
  unfold vm.jump_if at h
  unfold Cedarz.jumpIf
  rcases stack_cases hs with ⟨h0, hS⟩ | ⟨h0, c, rest, hS⟩
  · simp only [h0, ↓reduceIte] at h
    rw [hS]; exact Emits.drop hA h
  · simp only [h0, ↓reduceIte] at h
    rw [hS]; simp only
    have hlen : 0 < s.stack.val.length := by rw [hl, hS]; simp
    obtain ⟨i, hi, hiv⟩ := usize_pred (alloc.vec.Vec.len s.stack) (by simpa using hlen)
    rw [hi, bind_ok] at h
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hiv
    have hil : i.val < s.stack.val.length := by omega
    rw [index_ok s.stack i hil, bind_ok] at h
    obtain ⟨v, hv, hvv⟩ := truncate_ok s.stack i
    rw [hv, bind_ok] at h
    obtain ⟨f, hf, h⟩ := bind_eq_ok.mp h
    have hc : MTR m x (s.stack.val[i.val]'hil).val c := by
      have := hs.stack.last hS (by omega)
      simp only [hiv]; exact this
    have hs' := hs.pop hS hiv hvv
    have hF := branch_spec hA hs' hc hf
    have hpc' : ∀ (q : vm.SState) (Q : Cedarz.SState), SR (memOf m x.wk) x.t.nodes.val q Q →
        Q.pc = S.pc → q.pc.val < Usize.max := by
      intro q Q hq e; rw [hq.pc, e, ← hs.pc]; exact hpc
    cases f with
    | Drop =>
      simp only at h
      obtain ⟨v1, hv1, hnb⟩ := hF
      rw [branch_drop hv1 hnb]
      exact Emits.drop hA h
    | One s2 b =>
      simp only at h
      obtain ⟨hb, hs2⟩ := hF
      rw [branch_one hb]
      have hp2 := hpc' _ _ hs2 rfl
      by_cases hbw : b = w
      · simp only [hbw, ↓reduceIte, bind_ok, beq_self_eq_true] at h ⊢
        exact Emits.one (SBuilt.next hA (hs2.with_pc rfl)) h
      · simp only [hbw, ↓reduceIte] at h
        obtain ⟨p, hp, hpv⟩ := next_pc_ok hp2
        rw [hp, bind_ok] at h
        simp only [bind_ok, uncurry_apply_pair] at h
        have : (b == w) = false := by simpa using hbw
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        exact Emits.one (SBuilt.next hA (hs2.with_pc (by rw [hpv, hs2.pc]))) h
    | Two st sf =>
      simp only at h
      obtain ⟨hnl, hst, hsf⟩ := hF
      rw [branch_two hnl]
      have hpt := hpc' _ _ hst rfl
      have hpf := hpc' _ _ hsf rfl
      obtain ⟨pt, hpt1, hptv⟩ := next_pc_ok hpt
      obtain ⟨pf, hpf1, hpfv⟩ := next_pc_ok hpf
      cases w
      · simp only [Bool.false_eq_true, ↓reduceIte, hpt1, bind_ok, uncurry_apply_pair] at h
        obtain ⟨out1, hout1, h⟩ := bind_eq_ok.mp h
        try simp only [ok.injEq, uncurry_apply_pair, bind_ok] at h
        refine (Emits.one (SBuilt.next hA (hst.with_pc ?_)) hout1).trans
          (Emits.one (SBuilt.next hA (hsf.with_pc ?_)) h)
        · simp [hptv, hst.pc]
        · simp
      · simp only [↓reduceIte, hpf1, bind_ok, uncurry_apply_pair] at h
        obtain ⟨out1, hout1, h⟩ := bind_eq_ok.mp h
        try simp only [ok.injEq, uncurry_apply_pair, bind_ok] at h
        refine (Emits.one (SBuilt.next hA (hst.with_pc ?_)) hout1).trans
          (Emits.one (SBuilt.next hA (hsf.with_pc ?_)) h)
        · simp
        · simp [hpfv, hsf.pc]

theorem cref_ok (t : Std.U8) (a : Std.U32) : exec.cref t a = ok ⟨t, UScalar.cast .U64 a⟩ := by
  simp [exec.cref, lift]

/-- The literal of kind `tag` at the ref `r` of the Lean arena `A` is the one the Rust cell
    `⟨t8, a⟩` holds, in every memory of the run. -/
def LitAt (m : term.Mem) (A : Cedarx.Packed.Arena) (tag : UInt8) (r : Cedarx.Packed.Ref)
    (t8 : Std.U8) (a : Std.U32) : Prop :=
  ∃ v, Cedarz.litOfRef A tag r = some v ∧ Canonical v ∧
    ∀ wk, CellO (memOf m wk) v ⟨t8, UScalar.cast .U64 a⟩

variable (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem act_jump_spec {c : vm.Ctx I} (hc : c.m = m) {A : Cedarx.Packed.Arena}
    {tbl : List (Cedarx.Packed.Ref × Nat)} {rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)}
    (htbl : List.Forall₂ (fun e r => r.2.1.val = e.2 ∧ LitAt m A TAG_UID e.1 mem.TAG_UID r.1)
      tbl rt.val) {d : Std.U32} {a : Std.U32} {ua : Term} :
    ∀ (k : Nat) (i : Std.Usize) (x : vm.Mach I) (s : vm.SState) (S : Cedarz.SState)
      (out : alloc.vec.Vec vm.Succ) {x' out'},
      rt.val.length - i.val = k → i.val ≤ rt.val.length →
      ArenaOK inst view m x.wk x.t → SR (memOf m x.wk) x.t.nodes.val s S → MTR m x a.val ua →
      vm.act_jump inst c x a s rt i d out = ok (x', out') →
      Emits inst view m x x' out out' (Cedarz.actJump A ua S (tbl.drop i.val) d.val) := by
  have hlen := htbl.length_eq
  intro k
  induction k with
  | zero =>
    intro i x s S out x' out' hk hi hA hs ha h
    rw [vm.act_jump] at h
    have : i ≥ alloc.vec.Vec.len rt := by
      rw [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val]
      simp only [alloc.vec.Vec.length]; omega
    simp only [this, ↓reduceIte, lift, bind_ok] at h
    out_ok
    rw [List.drop_eq_nil_of_le (by omega)]
    simp only [Cedarz.actJump]
    exact Emits.one (SBuilt.next hA (hs.with_pc (cast_u32_usize d))) hout1
  | succ k ih =>
    intro i x s S out x' out' hk hi hA hs ha h
    rw [vm.act_jump] at h
    have hlt : ¬ i ≥ alloc.vec.Vec.len rt := by
      rw [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val]
      simp only [alloc.vec.Vec.length]; omega
    have hil : i.val < rt.val.length := by omega
    simp only [hlt, ↓reduceIte, index_ok rt i hil, bind_ok] at h
    have hx := htbl.get (by omega) hil
    simp only [List.get_eq_getElem] at hx
    rw [List.drop_eq_getElem_cons (by omega : i.val < tbl.length)]
    generalize rt.val[i.val] = re at hx h
    obtain ⟨rr, rtg, _⟩ := re
    generalize tbl[i.val] = te at hx
    obtain ⟨tr, tt⟩ := te
    obtain ⟨htt, uv, hlit, hcan, hcell⟩ := hx
    simp only at htt hlit hcell h
    simp only [Cedarz.actJump, hlit]
    simp only [uncurry_apply_pair, cref_ok, bind_ok] at h
    obtain ⟨⟨u, x1⟩, hu, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨cond, x2⟩, hcond, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨f, hf, h⟩ := bind_eq_ok.mp h
    have B1 := mk_lit_spec hplat hS hc hA (hcell x.wk) hcan hu
    obtain ⟨w1, hw1, ew1⟩ := B1.dec
    have B2 := eq_t_spec hplat hS hc B1.grows.ok (B1.grows.tr ha) hw1 hcond
    obtain ⟨w2, hw2, ew2⟩ := B2.dec
    have G := B1.grows.trans B2.grows
    have hs2 := hs.mono G.tr_fun
    have hF := branch_spec B2.grows.ok hs2 hw2 hf
    obtain ⟨i2, hi2, hiv⟩ := usize_succ i (by have := rt.property; omega)
    have hpcv : ∀ (q : vm.SState) (Q : Cedarz.SState) (p : Std.U32) (n : Nat), p.val = n →
        SR (memOf m x2.wk) x2.t.nodes.val q Q →
        SR (memOf m x2.wk) x2.t.nodes.val { q with pc := UScalar.cast .Usize p }
          { Q with pc := n } := fun q Q p n e hq => hq.with_pc (by rw [cast_u32_usize, e])
    suffices E : Emits inst view m x2 x' out out' (Cedarz.branch S w2 fun s b =>
        if b then [.next { s with pc := tt }] else Cedarz.actJump A ua s (tbl.drop (i.val + 1)) d.val) by
      refine Emits.of_grows G (Emits.congr (a' := w2) (f := fun c => Cedarz.branch S c _) E
        (fun hok => ?_))
      have ok2 := E.grows.ok_back hok
      rw [ew2 ok2, ew1 (B2.grows.ok_back ok2)]
    cases f with
    | Drop =>
      simp only at h
      out_ok
      obtain ⟨v1, hv1, hnb⟩ := hF
      rw [branch_drop hv1 hnb]
      exact Emits.drop B2.grows.ok hout1
    | One s2 b =>
      simp only at h
      obtain ⟨hb, hs2'⟩ := hF
      rw [branch_one hb]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, hi2, bind_ok] at h ⊢
        have := ih i2 x2 s2 S out (by omega) (by omega) B2.grows.ok hs2' (G.tr ha) h
        rwa [hiv] at this
      · simp only [↓reduceIte, lift, bind_ok] at h ⊢
        out_ok
        exact Emits.one (SBuilt.next B2.grows.ok (hpcv _ _ _ _ htt hs2')) hout1
    | Two st sf =>
      simp only at h
      obtain ⟨hnl, hst, hsf⟩ := hF
      rw [branch_two hnl]
      simp only [↓reduceIte, Bool.false_eq_true, lift, bind_ok] at h ⊢
      obtain ⟨out1, hout1, h⟩ := bind_eq_ok.mp h
      rw [hi2, bind_ok] at h
      have E1 := Emits.one (SBuilt.next B2.grows.ok (hpcv _ _ _ _ htt hst)) hout1
      have := ih i2 x2 sf _ out1 (by omega) (by omega) B2.grows.ok hsf (G.tr ha) h
      rw [hiv] at this
      exact E1.trans this

end Jumps

/-! ### Building values -/

section Build
variable {m : term.Mem}

theorem ArenaOK.grow_wk (hplat : System.Platform.numBits = 64) {wk wk' : alloc.vec.Vec Std.U8}
    {xs : List Std.U8} (hw : wk'.val = wk.val ++ xs) {t : term.Terms I}
    (hA : ArenaOK inst view m wk t) : ArenaOK inst view m wk' t :=
  ⟨hA.arena.grow hplat hw, TR.mono_mem (fun _ _ h => CellO.push_wk h hw) _ hA.tt,
    TR.mono_mem (fun _ _ h => CellO.push_wk h hw) _ hA.ff⟩

theorem MGrows.of_wk (hplat : System.Platform.numBits = 64) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {wk' : alloc.vec.Vec Std.U8} {xs : List Std.U8}
    (hw : wk'.val = x.wk.val ++ xs) (b : Bool) (hb : x.oom = true → b = true) :
    MGrows inst view m x { x with wk := wk', oom := b } :=
  ⟨⟨xs, hw⟩, hA.grow_wk hplat hw, ⟨[], by simp⟩, id, hb⟩

theorem push_built {x x1 : vm.Mach I} {s : vm.SState} {S : Cedarz.SState}
    (hs : SR (memOf m x.wk) x.t.nodes.val s S) (hpc : s.pc.val < Usize.max)
    {keep : Std.Usize} {n : Nat} (hk : keep.val + n = S.stack.length) {y : Std.U32} {u : Term}
    (B : MBuilt inst view m x x1 y u) {r : vm.Succ} (h : vm.push x1 s keep y = ok r) :
    SBuilt inst view m x x1 r (Cedarz.push S (S.stack.drop n) u) := by
  obtain ⟨w, hw, ew⟩ := B.dec
  have := push_spec B.grows.ok (hs.mono B.grows.tr_fun) hpc hk hw h
  exact ⟨B.grows, _, this, fun hok => by rw [ew hok]⟩

theorem build_set_spec (hplat : System.Platform.numBits = 64) {wk : alloc.vec.Vec Std.U8}
    {cs : alloc.vec.Vec prog.Cell} {vs : List Value}
    (hcs : List.Forall₂ (CellO (memOf m wk)) vs cs.val) (hcan : ∀ v ∈ vs, Canonical v)
    (hsmall : cs.val.length < 2^32)
    {f : fold.Folded} {wk' : alloc.vec.Vec Std.U8} (h : fold.build_set m wk cs = ok (f, wk')) :
    ∃ xs, wk'.val = wk.val ++ xs ∧
      match f with
      | .Val c => CellO (memOf m wk') (.set (Set.make vs)) c
      | .Oom => True
      | _ => False := by
  unfold fold.build_set at h
  obtain ⟨⟨r, wk1, refs⟩, hr, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  obtain ⟨f1, hf1, h⟩ := bind_eq_ok.mp h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hl := hcs.length_eq
  have := spec_ok_imp (op_mkset_spec hplat m.st m.rq m.li wk cs 0#usize (alloc.vec.Vec.len cs)
    (alloc.vec.Vec.new Std.U32) (vs := vs) (by simp) (by simp) (by simpa using hsmall)
    (by simp only [CellsO, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; simpa using hcs) hcan) hr
  obtain ⟨xs, hxs, hok, herr⟩ := this
  refine ⟨xs, hxs, ?_⟩
  unfold fold.of_cell at hf1
  rcases r with c | e
  · simp only [ok.injEq] at hf1; subst hf1
    exact hok c rfl
  · obtain rfl := herr e rfl
    simp only [fold.of_stop, ok.injEq] at hf1
    subst hf1; trivial

variable (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem mk_set_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {s : vm.SState} {S : Cedarz.SState}
    (hs : SR (memOf m x.wk) x.t.nodes.val s S) (hpc : s.pc.val < Usize.max) {n : Std.Usize}
    (hn32 : n.val < 2^32) {out : alloc.vec.Vec vm.Succ} {x' : vm.Mach I}
    {out' : alloc.vec.Vec vm.Succ} (h : vm.mk_set inst c x s n out = ok (x', out')) :
    Emits inst view m x x' out out' (Cedarz.stepI C S (.mkset_ n.val)) := by
  have hl := hs.stack.length_eq
  simp only [List.length_reverse] at hl
  unfold vm.mk_set at h
  simp only [Cedarz.stepI, Cedarz.popN]
  by_cases hle : n ≤ alloc.vec.Vec.len s.stack
  · have hle' : n.val ≤ S.stack.length := by
      rw [UScalar.le_equiv, alloc.vec.Vec.len_val] at hle
      simp only [alloc.vec.Vec.length] at hle; omega
    simp only [hle, ↓reduceIte] at h
    simp only [hle', ↓reduceIte]
    obtain ⟨ts, hts, h⟩ := bind_eq_ok.mp h
    have hts' : IdsR (MTR m x) ts.val (S.stack.take n.val).reverse := by
      rw [top_n_ok (by omega) hts]; exact hs.stack.top n.val hle'
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    have hlo := lits_ok hts' ho
    obtain ⟨i, hi, hiv⟩ := usize_sub (alloc.vec.Vec.len s.stack) n hle
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hiv
    cases o with
    | none =>
      simp only at hlo h
      rw [hlo]
      obtain ⟨⟨t, x1⟩, ht, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair, hi, bind_ok] at h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
      out_ok
      have B := mk_spec hplat hS hc hA (.set ts _ hts') ht
      exact Emits.one (push_built hs hpc (n := n.val) (by omega) B hs1) hout1
    | some cs =>
      simp only at hlo h
      obtain ⟨vs, hvs, hcs, hcan⟩ := hlo
      rw [hvs]
      simp only
      obtain ⟨⟨f, v⟩, hf, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      have hsm : cs.val.length < 2^32 := by
        have e1 := hcs.length_eq; have e2 := (lits?_some_iff.mp hvs).length_eq
        simp only [List.length_reverse, List.length_take] at e2
        omega
      rw [hc] at hf
      obtain ⟨xs, hxs, hF⟩ := build_set_spec hplat hcs hcan hsm hf
      have G := MGrows.of_wk hplat hA hxs x.oom id
      cases f with
      | Val c1 =>
        simp only at hF h
        obtain ⟨⟨t, x1⟩, ht, h⟩ := bind_eq_ok.mp h
        simp only [uncurry_apply_pair, hi, bind_ok] at h
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
        out_ok
        have B := mk_lit_spec hplat hS hc G.ok hF
          (Cedarc.Compiler.canonical_set_make hcan) ht
        exact Emits.one (push_built hs hpc (n := n.val) (by omega) (MBuilt.of_grows G B) hs1)
          hout1
      | Oom =>
        simp only at h
        out_ok
        refine ⟨MGrows.of_wk hplat hA hxs true (fun _ => rfl), [.Drop], push_ok hout1,
          [.drop], .cons trivial .nil, fun hok => ?_⟩
        exact absurd hok.2 (by simp)
      | Err e => simp only at hF
      | Fault => simp only at hF
  · simp only [hle, ↓reduceIte] at h
    have hle' : ¬ n.val ≤ S.stack.length := by
      rw [UScalar.le_equiv, alloc.vec.Vec.len_val] at hle
      simp only [alloc.vec.Vec.length] at hle; omega
    simp only [hle', ↓reduceIte]
    out_ok
    exact Emits.drop hA hout1

end Build

/-! ### Records

`RecKeys m mr keys`: the Rust `MkRec` and the Lean keys of `mkrec_` (a key for each popped
cell, `none` for the cells whose key repeats an earlier one). It is what `step_i` needs; it
follows from the decoding of the program (`MkRecW`). -/

/-- The kept bindings of `mkrec_`. -/
def keptOf {β : Type} (l : List (Option String × β)) : List (String × β) :=
  l.filterMap fun (k, t) => k.map (·, t)

theorem keptOf_cons {β : Type} (k : Option String) (t : β) (l : List (Option String × β)) :
    keptOf ((k, t) :: l) = (match k with | some a => [(a, t)] | none => []) ++ keptOf l := by
  cases k <;> rfl

theorem kept_lits_some : ∀ (l : List (Option String × Term)) (vs' : List Value),
    List.Forall₂ (fun kt v => kt.1.isSome → kt.2 = .lit v) l vs' →
    ∃ vs, Cedarz.Term.lits? ((keptOf l).map (·.2)) = some vs ∧
      ((keptOf l).map (·.1)).zip vs = keptOf ((l.map (·.1)).zip vs')
  | [], [], .nil => ⟨[], by simp [keptOf, Cedarz.Term.lits?], rfl⟩
  | (k, t) :: l, v :: vs', .cons h1 h2 => by
    obtain ⟨vs, e1, e2⟩ := kept_lits_some l vs' h2
    cases k with
    | none =>
      refine ⟨vs, ?_, ?_⟩
      · simpa [keptOf_cons] using e1
      · simpa [keptOf_cons] using e2
    | some a =>
      have ht := h1 rfl
      simp only at ht; subst ht
      refine ⟨v :: vs, ?_, ?_⟩
      · simp only [keptOf_cons, List.singleton_append, List.map_cons, Cedarz.Term.lits?, e1,
          Option.map_some]
      · simp only [keptOf_cons, List.singleton_append, List.map_cons, List.zip_cons_cons, e2]

theorem kept_lits_none : ∀ (l : List (Option String × Term)),
    (∃ kt ∈ l, kt.1.isSome ∧ ∀ v, kt.2 ≠ .lit v) →
    Cedarz.Term.lits? ((keptOf l).map (·.2)) = none := by
  intro l ⟨kt, hm, hs, hn⟩
  apply lits?_none_iff.mpr
  obtain ⟨k, t⟩ := kt
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨t, ?_, ?_⟩
  · simp only [List.mem_map]
    exact ⟨(a, t), List.mem_filterMap.mpr ⟨_, hm, rfl⟩, rfl⟩
  · cases t <;> simp_all [Term.isLit]

/-- What `key_at` finds for a position, and its Lean key. -/
def KeyAt (m : term.Mem) : Option Std.U32 → Option String → Prop
  | some k, some a => ∀ wk, MCorr (memOf m wk) (.prim (.string a)) (toU32 k)
  | none, none => True
  | _, _ => False

/-- The result of `build_record`. -/
def RecOut (m : term.Mem) (wk : alloc.vec.Vec Std.U8) (kvs : List (String × Value)) :
    fold.Folded → Prop
  | .Val c => CellO (memOf m wk) (.record (Map.make kvs)) c
  | .Oom => True
  | _ => False

/-- The Rust record operands and the Lean keys. -/
structure RecKeys (m : term.Mem) (mr : prog.MkRec) (keys : List (Option String)) : Prop where
  n : mr.n.val = keys.length
  wf : fold.mkrec_ok mr = Result.ok true
  key : ∀ (p : Std.U32) (hp : p.val < keys.length) r, vm.key_at mr p = ok r →
    KeyAt m r (keys[p.val]'hp)
  make : ∀ (wk : alloc.vec.Vec Std.U8) (cs : alloc.vec.Vec prog.Cell) (vs' : List Value),
    vs'.length = keys.length → List.Forall₂ (CellO (memOf m wk)) vs' cs.val →
    (∀ v ∈ vs', Canonical v) → ∀ f wk', fold.build_record wk cs mr = ok (f, wk') →
    ∃ xs, wk'.val = wk.val ++ xs ∧ RecOut m wk' (keptOf (keys.zip vs')) f

theorem lift_cast_usize_u32 {p : Std.Usize} (h : p.val < 2^32) :
    ∃ a : Std.U32, lift (UScalar.cast .U32 p) = ok a ∧ a.val = p.val := by
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega

theorem take_zip_succ {α β : Type} (a : List α) (b : List β) (p : Nat) (ha : p < a.length)
    (hb : p < b.length) : (a.zip b).take (p + 1) = (a.zip b).take p ++ [(a[p], b[p])] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
  simp

theorem kept_lits_loop_ok {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    {mr : prog.MkRec} {keys : List (Option String)} (hk : RecKeys m mr keys)
    {ts : alloc.vec.Vec Std.U32} {lts : List Term}
    (hts : IdsR (TR (memOf m wk) t.nodes.val) ts.val lts) (hlen : ts.val.length = keys.length) :
    ∀ (k : Nat) (cs : alloc.vec.Vec prog.Cell) (p : Std.Usize) {r}, ts.val.length - p.val = k →
      p.val ≤ ts.val.length →
      (∃ vs', List.Forall₂ (CellO (memOf m wk)) vs' cs.val ∧ (∀ v ∈ vs', Canonical v) ∧
        List.Forall₂ (fun kt v => kt.1.isSome → kt.2 = .lit v) ((keys.zip lts).take p.val) vs') →
      vm.kept_lits_loop t ts mr cs p = ok r →
      match (generalizing := false) r with
      | some cs' => ∃ vs', List.Forall₂ (CellO (memOf m wk)) vs' cs'.val ∧
          (∀ v ∈ vs', Canonical v) ∧
          List.Forall₂ (fun kt v => kt.1.isSome → kt.2 = .lit v) (keys.zip lts) vs'
      | none => ∃ kt ∈ keys.zip lts, kt.1.isSome ∧ ∀ v, kt.2 ≠ .lit v := by
  have hl := hts.length_eq
  have h32 : keys.length < 2^32 := by rw [← hk.n]; exact mr.n.hBounds
  intro k
  induction k with
  | zero =>
    intro cs p r hk' hp hinv h
    rw [vm.kept_lits_loop] at h
    have : ¬ p < alloc.vec.Vec.len ts := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    rwa [List.take_of_length_le (by simp; omega)] at hinv
  | succ k ih =>
    intro cs p r hk' hp hinv h
    rw [vm.kept_lits_loop] at h
    have hpl : p.val < ts.val.length := by omega
    have hlt : p < alloc.vec.Vec.len ts := (lt_len _ _).mpr hpl
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨a, ha, hav⟩ := lift_cast_usize_u32 (p := p) (by omega)
    rw [ha, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    have hK := hk.key a (by omega) o ho
    obtain ⟨p2, hp2, hpv⟩ := usize_succ p (by have := ts.property; omega)
    obtain ⟨vs', h1, h2, h3⟩ := hinv
    have htz := take_zip_succ keys lts p.val (by omega) (by omega)
    have hx := hts.get hpl (by omega)
    simp only [List.get_eq_getElem] at hx
    cases o with
    | none =>
      simp only at h
      obtain ⟨c, hc, h⟩ := bind_eq_ok.mp h
      obtain ⟨cs1, hcs1, h⟩ := bind_eq_ok.mp h
      rw [hp2, bind_ok] at h
      have hcv := spec_ok_imp (cbool_ocorr (memOf m wk) false false rfl) hc
      refine ih cs1 p2 (by omega) (by omega) ⟨vs' ++ [.prim (.bool false)], ?_, ?_, ?_⟩ h
      · rw [push_ok hcs1]; exact List.rel_append h1 (.cons hcv .nil)
      · intro v hv; rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · simp at hv; subst hv; exact canonical_prim _
      · rw [hpv, htz]
        refine List.rel_append h3 (.cons ?_ .nil)
        intro hs
        simp only [hav] at hK
        revert hK hs; generalize keys[p.val] = kp; cases kp <;> simp [KeyAt]
    | some kk =>
      simp only at h
      rw [index_ok ts p hpl, bind_ok] at h
      obtain ⟨o1, ho1, h⟩ := bind_eq_ok.mp h
      have hal := as_lit_spec hx ho1
      have hsome : (keys[p.val]'(by omega)).isSome := by
        simp only [hav] at hK
        revert hK; generalize keys[p.val] = kp; cases kp <;> simp [KeyAt]
      cases o1 with
      | none =>
        simp only [ok.injEq] at h hal; subst h
        refine ⟨(keys[p.val], lts[p.val]), ?_, hsome, hal⟩
        exact List.getElem_zip ▸ List.getElem_mem (by simp; omega)
      | some cell =>
        simp only at h hal
        obtain ⟨v, hv, hcv, hcan⟩ := hal
        obtain ⟨cs1, hcs1, h⟩ := bind_eq_ok.mp h
        rw [hp2, bind_ok] at h
        refine ih cs1 p2 (by omega) (by omega) ⟨vs' ++ [v], ?_, ?_, ?_⟩ h
        · rw [push_ok hcs1]; exact List.rel_append h1 (.cons hcv .nil)
        · intro w hw; rcases List.mem_append.mp hw with hw | hw
          · exact h2 w hw
          · simp at hw; subst hw; exact hcan
        · rw [hpv, htz]
          exact List.rel_append h3 (.cons (fun _ => hv) .nil)

theorem str_bytes_ok {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {a : Std.U32} {str : String}
    (hm : MCorr (memOf m wk) (.prim (.string str)) (toU32 a)) {s : alloc.vec.Vec Std.U8}
    (hs : mem.seg m.st m.rq m.li wk a = ok s) {o : Std.Usize} (hoo : mem.off a = ok o)
    {o1 n : Std.Usize} (hk : mem.str_view s o = ok (o1, n)) {v : alloc.vec.Vec Std.U8}
    (hcp : input.copy_bytes s o1 n = ok v) : BytesR v str := by
  have hs' := spec_ok_imp (seg_spec _ _ _ _ a) hs
  have ho' := spec_ok_imp (off_spec a) hoo
  subst hs'
  simp only [MCorr, MStrAt, Mem.strLen, seg_ofVecs, off_toU32, size_ofVecs,
    bytesAt_toBytes] at hm
  obtain ⟨-, hl, hb⟩ := hm
  have hSl : alloc.vec.Vec.length (segOf m.st m.rq m.li wk a) =
      (segOf m.st m.rq m.li wk a).val.length := rfl
  have h30 : o.val < 2^30 := by rw [ho']; omega
  have hsv := spec_ok_imp (str_view_spec _ o h30) hk
  simp only [WP.uncurry'] at hsv
  obtain ⟨hp1, hn1⟩ := hsv
  rw [← ho'] at hl hb
  have hn1 := hn1 (by omega)
  have hcv := copy_bytes_ok (by rw [hp1, hn1]; omega) hcp
  simp only [BytesR, hcv, hp1, hn1]
  exact hb

theorem keptOf_append {β : Type} (l1 l2 : List (Option String × β)) :
    keptOf (l1 ++ l2) = keptOf l1 ++ keptOf l2 := List.filterMap_append

theorem kept_fields_loop_ok {m : term.Mem} {x : vm.Mach I}
    {mr : prog.MkRec} {keys : List (Option String)} (hk : RecKeys m mr keys)
    {ts : alloc.vec.Vec Std.U32} {lts : List Term}
    (hts : IdsR (MTR m x) ts.val lts) (hlen : ts.val.length = keys.length) :
    ∀ (k : Nat) (fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Std.U32)) (p : Std.Usize) {r},
      ts.val.length - p.val = k → p.val ≤ ts.val.length →
      FieldsR (MTR m x) fs.val (keptOf ((keys.zip lts).take p.val)) →
      vm.kept_fields_loop m.st m.rq m.li x ts mr fs p = ok r →
      FieldsR (MTR m x) r.val (keptOf (keys.zip lts)) := by
  have hl := hts.length_eq
  have h32 : keys.length < 2^32 := by rw [← hk.n]; exact mr.n.hBounds
  intro k
  induction k with
  | zero =>
    intro fs p r hk' hp hinv h
    rw [vm.kept_fields_loop] at h
    have : ¬ p < alloc.vec.Vec.len ts := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    rwa [List.take_of_length_le (by simp; omega)] at hinv
  | succ k ih =>
    intro fs p r hk' hp hinv h
    rw [vm.kept_fields_loop] at h
    have hpl : p.val < ts.val.length := by omega
    have hlt : p < alloc.vec.Vec.len ts := (lt_len _ _).mpr hpl
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨a, ha, hav⟩ := lift_cast_usize_u32 (p := p) (by omega)
    rw [ha, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    have hK := hk.key a (by omega) o ho
    simp only [hav] at hK
    obtain ⟨p2, hp2, hpv⟩ := usize_succ p (by have := ts.property; omega)
    have htz := take_zip_succ keys lts p.val (by omega) (by omega)
    have hx := hts.get hpl (by omega)
    simp only [List.get_eq_getElem] at hx
    obtain ⟨⟨x1, fs1⟩, hfs1, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    rw [hp2, bind_ok] at h
    revert hK
    generalize hkp : keys[p.val] = kp
    intro hK
    cases o with
    | none =>
      cases kp with
      | some _ => exact hK.elim
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at hfs1
        obtain ⟨rfl, rfl⟩ := hfs1
        refine ih fs p2 (by omega) (by omega) ?_ h
        rw [hpv, htz, keptOf_append, hkp]
        simpa [keptOf] using hinv
    | some kk =>
      cases kp with
      | none => exact hK.elim
      | some nm =>
        simp only at hfs1
        obtain ⟨ks, hks, hfs1⟩ := bind_eq_ok.mp hfs1
        obtain ⟨i2, hi2, hfs1⟩ := bind_eq_ok.mp hfs1
        obtain ⟨⟨q, kn⟩, hq, hfs1⟩ := bind_eq_ok.mp hfs1
        simp only [uncurry_apply_pair] at hfs1
        obtain ⟨v3, hv3, hfs1⟩ := bind_eq_ok.mp hfs1
        rw [index_ok ts p hpl, bind_ok] at hfs1
        obtain ⟨fs2, hfs2, hfs1⟩ := bind_eq_ok.mp hfs1
        simp only [ok.injEq, Prod.mk.injEq] at hfs1
        obtain ⟨rfl, rfl⟩ := hfs1
        have hb := str_bytes_ok (hK x.wk) hks hi2 hq hv3
        refine ih fs2 p2 (by omega) (by omega) ?_ h
        rw [hpv, htz, keptOf_append, hkp, push_ok hfs2]
        exact List.rel_append hinv (.cons ⟨hb, hx⟩ .nil)

theorem keptOf_values {β : Type} {l : List (Option String × β)} {kv : String × β}
    (h : kv ∈ keptOf l) : ∃ k, (k, kv.2) ∈ l := by
  obtain ⟨⟨k, t⟩, hm, he⟩ := List.mem_filterMap.mp h
  cases k with
  | none => cases he
  | some a => simp only [Option.map_some, Option.some.injEq] at he; subst he; exact ⟨_, hm⟩

section MkRec
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem mk_rec_spec {c : vm.Ctx I} {C : Cedarz.Ctx} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {s : vm.SState} {S : Cedarz.SState}
    (hs : SR (memOf m x.wk) x.t.nodes.val s S) (hpc : s.pc.val < Usize.max) {mr : prog.MkRec}
    {keys : List (Option String)} (hk : RecKeys m mr keys) {out : alloc.vec.Vec vm.Succ}
    {x' : vm.Mach I} {out' : alloc.vec.Vec vm.Succ}
    (h : vm.mk_rec inst c x s mr out = ok (x', out')) :
    Emits inst view m x x' out out' (Cedarz.stepI C S (.mkrec_ keys)) := by
  have hl := hs.stack.length_eq
  simp only [List.length_reverse] at hl
  unfold vm.mk_rec at h
  simp only [lift, bind_ok, hk.wf, ↓reduceIte] at h
  simp only [Cedarz.stepI, Cedarz.popN]
  have hnv : (UScalar.cast .Usize mr.n).val = keys.length := by rw [cast_u32_usize, hk.n]
  generalize UScalar.cast .Usize mr.n = n at h hnv
  by_cases hle : n ≤ alloc.vec.Vec.len s.stack
  · have hle' : keys.length ≤ S.stack.length := by
      rw [UScalar.le_equiv, alloc.vec.Vec.len_val] at hle
      simp only [alloc.vec.Vec.length] at hle; omega
    simp only [hle, ↓reduceIte] at h
    simp only [hle', ↓reduceIte]
    obtain ⟨ts, hts, h⟩ := bind_eq_ok.mp h
    have hts' : IdsR (MTR m x) ts.val (S.stack.take keys.length).reverse := by
      rw [top_n_ok (by omega) hts, hnv]; exact hs.stack.top keys.length hle'
    have htl : ts.val.length = keys.length := by
      have := hts'.length_eq; simp at this; omega
    have hltl : (S.stack.take keys.length).reverse.length = keys.length := by simp; omega
    obtain ⟨i, hi, hiv⟩ := usize_sub (alloc.vec.Vec.len s.stack) n hle
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hiv
    generalize (S.stack.take keys.length).reverse = lts at hts' hltl
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    have hKL := kept_lits_loop_ok hk hts' htl _ _ 0#usize rfl (by simp)
      ⟨[], .nil, by simp, by simp⟩ ho
    show Emits inst view m x x' out out' (match Cedarz.Term.lits? ((keptOf (keys.zip lts)).map (·.2)) with
      | some vs => [Cedarz.push S (S.stack.drop keys.length)
          (.lit (.record (Map.make (((keptOf (keys.zip lts)).map (·.1)).zip vs))))]
      | none => [Cedarz.push S (S.stack.drop keys.length) (.record (keptOf (keys.zip lts)))])
    cases o with
    | none =>
      simp only at hKL h
      rw [kept_lits_none _ hKL]
      obtain ⟨fs, hfs, h⟩ := bind_eq_ok.mp h
      have hF := kept_fields_loop_ok hk hts' htl _ (alloc.vec.Vec.new _) 0#usize rfl (by simp)
        (by simp [keptOf, FieldsR, alloc.vec.Vec.new])
        (by rw [← hc]; exact hfs)
      obtain ⟨⟨t, x1⟩, ht, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair, hi, bind_ok] at h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
      out_ok
      have B := mk_spec hplat hS hc hA (.record fs _ hF) ht
      exact Emits.one (push_built hs hpc (n := keys.length) (by omega) B hs1) hout1
    | some cs =>
      simp only at hKL h
      obtain ⟨vs', hcs, hcan, hP⟩ := hKL
      obtain ⟨vs, hvs, hzip⟩ := kept_lits_some _ vs' hP
      rw [hvs]
      simp only
      have hvl : vs'.length = keys.length := by
        have := hP.length_eq; simp at this; omega
      rw [List.map_fst_zip (by omega)] at hzip
      rw [hzip]
      obtain ⟨⟨f, v⟩, hf, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨xs, hxs, hF⟩ := hk.make x.wk cs vs' hvl hcs hcan f v hf
      have G := MGrows.of_wk hplat hA hxs x.oom id
      have hcanR : Canonical (.record (Map.make (keptOf (keys.zip vs')))) := by
        apply canonical_make_rec
        intro kv hkv
        obtain ⟨k, hk'⟩ := keptOf_values hkv
        exact hcan _ (List.of_mem_zip hk').2
      cases f with
      | Val c1 =>
        simp only [RecOut] at hF h
        obtain ⟨⟨t, x1⟩, ht, h⟩ := bind_eq_ok.mp h
        simp only [uncurry_apply_pair, hi, bind_ok] at h
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
        out_ok
        have B := mk_lit_spec hplat hS hc G.ok hF hcanR ht
        exact Emits.one (push_built hs hpc (n := keys.length) (by omega) (MBuilt.of_grows G B) hs1)
          hout1
      | Oom =>
        simp only at h
        out_ok
        refine ⟨MGrows.of_wk hplat hA hxs true (fun _ => rfl), [.Drop], push_ok hout1,
          [.drop], .cons trivial .nil, fun hok => ?_⟩
        exact absurd hok.2 (by simp)
      | Err e => simp only [RecOut] at hF
      | Fault => simp only [RecOut] at hF
  · simp only [hle, ↓reduceIte] at h
    have hle' : ¬ keys.length ≤ S.stack.length := by
      rw [UScalar.le_equiv, alloc.vec.Vec.len_val] at hle
      simp only [alloc.vec.Vec.length] at hle; omega
    simp only [hle', ↓reduceIte]
    out_ok
    exact Emits.drop hA hout1

end MkRec

/-! ### The other instructions -/

theorem int_lit0 : Term.lit (.prim (.int (toI64 0#i64))) = Cedarz.Term.int 0 := rfl
theorem int_lit1 : Term.lit (.prim (.int (toI64 1#i64))) = Cedarz.Term.int 1 := rfl

section Misc
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem leaf_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {s : vm.SState} {S : Cedarz.SState}
    (hs : SR (memOf m x.wk) x.t.nodes.val s S) {o : vm.SOut} {O : Cedarz.SOut}
    (ho : SOutR (memOf m x.wk) x.t.nodes.val o O) {r : vm.Succ} {x' : vm.Mach I}
    (h : vm.leaf inst c x s o = ok (r, x')) :
    SBuilt inst view m x x' r (.leaf { guard := S.guard, out := O }) := by
  unfold vm.leaf at h
  obtain ⟨⟨g, x1⟩, hg, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have B := guard_spec hplat hS hc hA hs hg
  obtain ⟨v, hv, ev⟩ := B.dec
  exact ⟨B.grows, .leaf { guard := v, out := O }, ⟨hv, ho.mono B.grows.tr_fun⟩,
    fun hok => by rw [ev hok]⟩

theorem set_res_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {s : vm.SState} {S : Cedarz.SState}
    (hs : SR (memOf m x.wk) x.t.nodes.val s S) (hpc : s.pc.val < Usize.max) {k : Std.Usize}
    {r : vm.Succ} {x' : vm.Mach I} (h : vm.set_res inst c x s k = ok (r, x')) :
    SBuilt inst view m x x' r (match S.stack with
      | c :: rest =>
        let c := Cedarz.norm S.facts c
        let v := match c.asBool? with
          | some b => Term.int (if b then 1 else 0)
          | none => .ite c (Term.int 1) (Term.int 0)
        Cedarz.setSlot S k.val v rest
      | [] => .drop) := by
  have hl := hs.stack.length_eq
  simp only [List.length_reverse] at hl
  unfold vm.set_res at h
  rcases stack_cases hs with ⟨h0, hS'⟩ | ⟨h0, cc, rest, hS'⟩
  · simp only [h0, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hS']; exact SBuilt.of_succ hA (r := .Drop) (U := .drop) trivial
  · simp only [h0, ↓reduceIte] at h
    rw [hS']
    simp only
    have hlen : 0 < s.stack.val.length := by rw [hl, hS']; simp
    obtain ⟨i, hi, hiv⟩ := usize_pred (alloc.vec.Vec.len s.stack) (by simpa using hlen)
    rw [hi, bind_ok] at h
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hiv
    have hil : i.val < s.stack.val.length := by omega
    rw [index_ok s.stack i hil, bind_ok] at h
    have hcc : MTR m x (s.stack.val[i.val]'hil).val cc := by
      have := hs.stack.last hS' (by omega)
      simp only [hiv]; exact this
    obtain ⟨cn, hcn, h⟩ := bind_eq_ok.mp h
    have hcn' := norm_x hA hs.facts hcc hcn
    rw [as_bool_eq hcn', bind_ok] at h
    obtain ⟨⟨x1, v⟩, hv, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hkeep : i.val + 1 = S.stack.length := by rw [hS'] at hl ⊢; simp at hl ⊢; omega
    have hdrop : rest = S.stack.drop 1 := by rw [hS']; rfl
    rw [hc] at hv
    -- the value written
    have B : MBuilt inst view m x x1 v (match (Cedarz.norm S.facts cc).asBool? with
        | some b => Term.int (if b then 1 else 0)
        | none => .ite (Cedarz.norm S.facts cc) (Term.int 1) (Term.int 0)) := by
      cases hb : (Cedarz.norm S.facts cc).asBool? with
      | none =>
        rw [hb] at hv
        simp only at hv
        obtain ⟨⟨one, t⟩, h1, hv⟩ := bind_eq_ok.mp hv
        obtain ⟨⟨zero, t1⟩, h2, hv⟩ := bind_eq_ok.mp hv
        obtain ⟨⟨v1, x2⟩, h3, hv⟩ := bind_eq_ok.mp hv
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        have B1 := tint_spec hplat hS hA _ h1
        have B2 := tint_spec hplat hS B1.grows.ok _ h2
        have G12 := MGrows.of_grows (x := x) (B1.grows.trans B2.grows)
        obtain ⟨w1, hw1, ew1⟩ := B1.dec
        obtain ⟨w2, hw2, ew2⟩ := B2.dec
        have B3 := mk_spec hplat hS hc G12.ok
          (.ite cn one zero _ _ _ (G12.tr hcn') (B2.grows.tr hw1) hw2) h3
        refine ⟨G12.trans B3.grows, ?_⟩
        obtain ⟨w3, hw3, ew3⟩ := B3.dec
        refine ⟨w3, hw3, fun hok => ?_⟩
        have ok2 := B3.grows.ok_back hok
        rw [ew3 hok, ew1 (B2.grows.not_full ok2.1), ew2 ok2.1]
        rfl
      | some b =>
        rw [hb] at hv
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hv
          obtain ⟨⟨v1, t⟩, h1, hv⟩ := bind_eq_ok.mp hv
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          have := MBuilt.of_built (x := x) (tint_spec hplat hS hA _ h1)
          simpa [int_lit0, int_lit1] using this
        · simp only [↓reduceIte] at hv
          obtain ⟨⟨v1, t⟩, h1, hv⟩ := bind_eq_ok.mp hv
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          have := MBuilt.of_built (x := x) (tint_spec hplat hS hA _ h1)
          simpa [int_lit0, int_lit1] using this
    obtain ⟨w, hw, ew⟩ := B.dec
    have := set_slot_spec (hs.mono B.grows.tr_fun) hpc hkeep hw hs1
    rw [← hdrop] at this
    exact ⟨B.grows, _, this, fun hok => by rw [ew hok]⟩

end Misc

/-! ### Instructions -/

/-- A Lean instruction and a Rust instruction: the side conditions each case of `step_i` needs
    (literals in the arena and in memory, the bytes of names, the patterns, the record keys). -/
inductive InstrR (m : term.Mem) (A : Cedarx.Packed.Arena) : Cedarx.Packed.PInstr → prog.Op → Prop
  | pshbol (b : Bool) : InstrR m A (.pshbol b) (.PushBool b)
  | pshint (k : Std.I64) : InstrR m A (.pshint (toI64 k)) (.PushInt k)
  | pshnum (t : Std.U8) (k : Std.I64) : InstrR m A (.pshnum (toU8 t) (toI64 k)) (.PushNum t k)
  | pshref (tag : UInt8) (r : Cedarx.Packed.Ref) (t8 : Std.U8) (a : Std.U32) :
      LitAt m A tag r t8 a → InstrR m A (.pshref tag r) (.PushRef t8 a)
  | ldvar (v : prog.Var) : InstrR m A (.ldvar_ (toVar v)) (.LoadVar v)
  | jmpalw (t : Std.U32) : InstrR m A (.jmpalw t.val) (.Jmp t)
  | jmpfal (t : Std.U32) : InstrR m A (.jmpfal t.val) (.JmpFalse t)
  | jmptru (t : Std.U32) : InstrR m A (.jmptru t.val) (.JmpTrue t)
  | jmpact (tbl : List (Cedarx.Packed.Ref × Nat)) (rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32))
      (d : Std.U32) :
      List.Forall₂ (fun e r => r.2.1.val = e.2 ∧ LitAt m A TAG_UID e.1 mem.TAG_UID r.1) tbl rt.val →
      InstrR m A (.jmpact .action tbl d.val) (.JmpAct rt d)
  | jmpuid (v : prog.Var) (tbl : List (Cedarx.Packed.Ref × Nat))
      (rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (d : Std.U32) :
      List.Forall₂ (fun e r => r.2.1.val = e.2 ∧ LitAt m A TAG_UID e.1 mem.TAG_UID r.1) tbl rt.val →
      InstrR m A (.jmpact (toVar v) tbl d.val) (.JmpUid v rt d)
  | retval : InstrR m A .retval .Ret
  | notbol : InstrR m A .notbol .Not
  | negint : InstrR m A .negint .Neg
  | isempt : InstrR m A .isempt .IsEmpty
  | istype (s : String) (bs : alloc.vec.Vec Std.U8) : BytesR bs s → InstrR m A (.istype s) (.IsType bs)
  | strlik (p : Pattern) (pat : alloc.vec.Vec prog.PatElem) :
      Like.PatCorr pat p → InstrR m A (.strlik p) (.Like pat)
  | eqcell : InstrR m A .eqcell .Eq
  | lssint : InstrR m A .lssint .Lt
  | leqint : InstrR m A .leqint .Le
  | addint : InstrR m A .addint .Add
  | subint : InstrR m A .subint .Sub
  | mulint : InstrR m A .mulint .Mul
  | inuids : InstrR m A .inuids .In
  | setcon : InstrR m A .setcon .Contains
  | setall : InstrR m A .setall .ContainsAll
  | setany : InstrR m A .setany .ContainsAny
  | hastag : InstrR m A .hastag .HasTag
  | gettag : InstrR m A .gettag .GetTag
  | getatr (a : String) (g : Nat) (bs : alloc.vec.Vec Std.U8) (g' : Std.U32) :
      BytesR bs a → InstrR m A (.getatr a g) (.GetAttr bs g')
  | hasatr (a : String) (bs : alloc.vec.Vec Std.U8) : BytesR bs a → InstrR m A (.hasatr a) (.HasAttr bs)
  | hasatc (a : String) (as' : List String) (chain : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
      List.Forall₂ BytesR chain.val (a :: as') → InstrR m A (.hasatc a as') (.HasAttrs chain)
  | mkset (n : Std.U32) : InstrR m A (.mkset_ n.val) (.MkSet n)
  | mkrec (keys : List (Option String)) (mr : prog.MkRec) :
      RecKeys m mr keys → InstrR m A (.mkrec_ keys) (.MkRec mr)
  | dtoffs : InstrR m A .dtoffs .DtOffset
  | dtsinc : InstrR m A .dtsinc .DtSince
  | declss : InstrR m A .declss .DecLt
  | decleq : InstrR m A .decleq .DecLe
  | decgtr : InstrR m A .decgtr .DecGt
  | decgeq : InstrR m A .decgeq .DecGe
  | dumsec : InstrR m A .dumsec .DurMs
  | dusecs : InstrR m A .dusecs .DurSecs
  | dumins : InstrR m A .dumins .DurMins
  | duhour : InstrR m A .duhour .DurHours
  | dudays : InstrR m A .dudays .DurDays
  | dttime : InstrR m A .dttime .DtTime
  | dtdate : InstrR m A .dtdate .DtDate
  | ipisv4 : InstrR m A .ipisv4 .IpV4
  | ipisv6 : InstrR m A .ipisv6 .IpV6
  | iploop : InstrR m A .iploop .IpLoopback
  | ipmcst : InstrR m A .ipmcst .IpMulticast
  | iprnge (n : Std.U32) : InstrR m A (.iprnge n.val) (.IpRange n)
  | errhlt (e : prog.CedarError) : InstrR m A (.errhlt (toCedarError e)) (.Raise e)
  | dupcel (k : Std.U32) : InstrR m A (.dupcel k.val) (.Dup k)
  | nipcel : InstrR m A .nipcel .Nip
  | setres (k : Std.U32) : InstrR m A (.setres k.val) (.SetRes k)
  | seterr (k : Std.U32) : InstrR m A (.seterr k.val) (.SetErr k)
  | trybeg (t : Std.U32) : InstrR m A (.trybeg t.val) (.TryBeg t)
  | tryend : InstrR m A .tryend .TryEnd
  | pickst (d : Std.U32) : InstrR m A (.pickst d.val) (.Pick d)
  | haltpg : InstrR m A .haltpg .Halt

section StepI
variable {m : term.Mem}

theorem var_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (v : prog.Var) {i : Std.U32}
    (h : vm.var c v = ok i) : MTR m x i.val (C.req.var (toVar v)) := by
  cases v <;> simp only [vm.var, ok.injEq] at h <;> subst h <;>
    simp only [toVar, Cedarz.PRequest.var]
  · exact hctx.principal
  · exact hctx.action
  · exact hctx.resource
  · exact hctx.context

theorem push_copy_spec {x : vm.Mach I} (hA : ArenaOK inst view m x.wk x.t) {s : vm.SState}
    {S : Cedarz.SState} (hs : SR (memOf m x.wk) x.t.nodes.val s S) (hpc : s.pc.val < Usize.max)
    {i : Std.Usize} {r : vm.Succ} (h : vm.push_copy x s i = ok r) :
    SuccR (memOf m x.wk) x.t.nodes.val r (match S.stack.reverse[i.val]? with
      | some v => Cedarz.push S S.stack v
      | none => .drop) := by
  have hl := hs.stack.length_eq
  unfold vm.push_copy at h
  by_cases hi : i < alloc.vec.Vec.len s.stack
  · have hi' : i.val < s.stack.val.length := (lt_len _ _).mp hi
    simp only [hi, ↓reduceIte, index_ok s.stack i hi', bind_ok] at h
    rw [List.getElem?_eq_getElem (by omega)]
    have hx := hs.stack.get hi' (by omega)
    simp only [List.get_eq_getElem] at hx
    have := push_spec hA hs hpc (n := 0) (by simp at hl ⊢; simp [alloc.vec.Vec.len_val, hl]) hx h
    simpa using this
  · have hi' : ¬ i.val < s.stack.val.length := fun e => hi ((lt_len _ _).mpr e)
    simp only [hi, ↓reduceIte, ok.injEq] at h
    subst h
    rw [List.getElem?_eq_none (by omega)]
    trivial

end StepI

section StepI2
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

omit hplat hS in
theorem nip_stack {M : KernelProofs.Mem} {nodes : List term.Node} {st : List Std.U32}
    {v w : Term} {rest : List Term} (h : IdsR (TR M nodes) st (v :: w :: rest).reverse)
    (hl : 2 ≤ st.length) :
    IdsR (TR M nodes) ((st.take (st.length - 1)).set (st.length - 2) (st[st.length - 1]'(by omega)))
      (v :: rest).reverse := by
  have hlen := h.length_eq
  simp only [List.reverse_cons, List.length_append, List.length_reverse, List.length_cons,
    List.length_nil] at hlen
  have hg := List.forall₂_iff_get.mp h
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp; omega, ?_⟩
  intro j h1 h2
  simp only [List.length_set, List.length_take] at h1
  simp only [List.get_eq_getElem, List.getElem_set, List.getElem_take]
  by_cases hj : st.length - 2 = j
  · subst hj
    simp only [↓reduceIte]
    have := hg.2 (st.length - 1) (by omega) (by simp; omega)
    simp only [List.get_eq_getElem] at this
    convert this using 1
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append,
      List.nil_append]
    rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp [show st.length - 1 - rest.length = 1 by omega, show st.length - 2 - rest.length = 0 by omega]
  · simp only [hj, ↓reduceIte]
    have := hg.2 j (by omega) (by simp; omega)
    simp only [List.get_eq_getElem] at this
    convert this using 1
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append,
      List.nil_append]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]

omit hplat hS in
/-- `push x s len v` and its Lean push, the stack kept. -/
theorem push_top {x : vm.Mach I} (hA : ArenaOK inst view m x.wk x.t) {s : vm.SState}
    {S : Cedarz.SState} (hs : SR (memOf m x.wk) x.t.nodes.val s S) (hpc : s.pc.val < Usize.max)
    {y : Std.U32} {u : Term} (hy : MTR m x y.val u) {r : vm.Succ}
    (h : vm.push x s (alloc.vec.Vec.len s.stack) y = ok r) :
    SuccR (memOf m x.wk) x.t.nodes.val r (Cedarz.push S S.stack u) := by
  have hl := hs.stack.length_eq
  simp only [List.length_reverse] at hl
  have := push_spec hA hs hpc (n := 0) (by simp [alloc.vec.Vec.len_val, hl]) hy h
  simpa using this

omit hplat hS in
theorem push_top_built {x x1 : vm.Mach I} {s : vm.SState} {S : Cedarz.SState}
    (hs : SR (memOf m x.wk) x.t.nodes.val s S) (hpc : s.pc.val < Usize.max) {y : Std.U32}
    {u : Term} (B : MBuilt inst view m x x1 y u) {r : vm.Succ}
    (h : vm.push x1 s (alloc.vec.Vec.len s.stack) y = ok r) :
    SBuilt inst view m x x1 r (Cedarz.push S S.stack u) := by
  have hl := hs.stack.length_eq
  simp only [List.length_reverse] at hl
  have := push_built hs hpc (n := 0) (by simp [alloc.vec.Vec.len_val, hl]) B h
  simpa using this

set_option maxHeartbeats 4000000 in
theorem step_i_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (hA : ArenaOK inst view m x.wk x.t)
    {s : vm.SState} {S : Cedarz.SState} (hs : SR (memOf m x.wk) x.t.nodes.val s S)
    (hpc : s.pc.val < Usize.max) {pi : Cedarx.Packed.PInstr} {op : prog.Op}
    (hI : InstrR m C.arena pi op) {out : alloc.vec.Vec vm.Succ} {x' : vm.Mach I}
    {out' : alloc.vec.Vec vm.Succ} (h : vm.step_i inst c x s op out = ok (x', out')) :
    Emits inst view m x x' out out' (Cedarz.stepI C S pi) := by
  have hc := hctx.mem
  have hl := hs.stack.length_eq
  simp only [List.length_reverse] at hl
  have hno : ∀ {lo : Cedarz.Op}, (∀ k, lo ≠ .ext (.isInRange k)) →
      ∀ (n : Std.Usize) k, lo = .ext (.isInRange k) → n.val = k :=
    fun hne _ k e => absurd e (hne k)
  cases hI
  case pshbol b =>
    simp only [vm.step_i, tbool_ok, bind_ok] at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
    out_ok
    exact Emits.one (SBuilt.of_succ hA (push_top hA hs hpc (hA.bool b) hs1)) hout1
  case pshint k =>
    simp only [vm.step_i] at h
    obtain ⟨⟨t, t1⟩, ht, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
    out_ok
    rw [hc] at ht
    have B := MBuilt.of_built (x := x) (tint_spec hplat hS hA k ht)
    exact Emits.one (push_top_built hs hpc B hs1) hout1
  case pshnum t k =>
    simp only [vm.step_i] at h
    split at h
    · rename_i e; subst e
      obtain ⟨c1, hc1, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨tt, t1⟩, htt, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
      out_ok
      have hcv := spec_ok_imp (cnum_ocorr (memOf m x.wk) mem.TAG_DEC k
        (by rw [toU8_TAG_DEC]; decide)) hc1
      rw [hc] at htt
      have B := MBuilt.of_built (x := x) (lit_spec hplat hS hA hcv (numVal_canonical _ _) htt)
      rw [toU8_TAG_DEC, numVal_dec] at B
      simp only [Cedarz.stepI, Cedarz.numLit, toU8_TAG_DEC]
      exact Emits.one (push_top_built hs hpc B hs1) hout1
    split at h
    · rename_i _ e; subst e
      obtain ⟨c1, hc1, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨tt, t1⟩, htt, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
      out_ok
      have hcv := spec_ok_imp (cnum_ocorr (memOf m x.wk) mem.TAG_DT k
        (by rw [toU8_TAG_DT]; decide)) hc1
      rw [hc] at htt
      have B := MBuilt.of_built (x := x) (lit_spec hplat hS hA hcv (numVal_canonical _ _) htt)
      rw [toU8_TAG_DT, numVal_dt] at B
      simp only [Cedarz.stepI, Cedarz.numLit, toU8_TAG_DT]
      exact Emits.one (push_top_built hs hpc B hs1) hout1
    split at h
    · rename_i _ _ e; subst e
      obtain ⟨c1, hc1, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨tt, t1⟩, htt, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
      out_ok
      have hcv := spec_ok_imp (cnum_ocorr (memOf m x.wk) mem.TAG_DUR k
        (by rw [toU8_TAG_DUR]; decide)) hc1
      rw [hc] at htt
      have B := MBuilt.of_built (x := x) (lit_spec hplat hS hA hcv (numVal_canonical _ _) htt)
      rw [toU8_TAG_DUR, numVal_dur] at B
      simp only [Cedarz.stepI, Cedarz.numLit, toU8_TAG_DUR]
      exact Emits.one (push_top_built hs hpc B hs1) hout1
    rename_i n1 n2 n3
    out_ok
    have e1 : (toU8 t == TAG_DEC) = false :=
      beq_eq_false_iff_ne.mpr fun e => n1 (toU8_inj (e.trans toU8_TAG_DEC.symm))
    have e2 : (toU8 t == TAG_DT) = false :=
      beq_eq_false_iff_ne.mpr fun e => n2 (toU8_inj (e.trans toU8_TAG_DT.symm))
    have e3 : (toU8 t == TAG_DUR) = false :=
      beq_eq_false_iff_ne.mpr fun e => n3 (toU8_inj (e.trans toU8_TAG_DUR.symm))
    simp only [Cedarz.stepI, Cedarz.numLit, e1, e2, e3, Bool.false_eq_true, ↓reduceIte]
    exact Emits.drop hA hout1
  case pshref tag r t8 a hlit =>
    obtain ⟨v, hv, hcan, hcell⟩ := hlit
    simp only [vm.step_i, cref_ok, bind_ok] at h
    obtain ⟨⟨t, x1⟩, ht, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
    out_ok
    simp only [Cedarz.stepI, hv]
    have B := mk_lit_spec hplat hS hc hA (hcell x.wk) hcan ht
    exact Emits.one (push_top_built hs hpc B hs1) hout1
  case ldvar v =>
    simp only [vm.step_i] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
    out_ok
    exact Emits.one (SBuilt.of_succ hA (push_top hA hs hpc (var_spec hctx v hi) hs1)) hout1
  case jmpalw t =>
    simp only [vm.step_i, lift, bind_ok] at h
    out_ok
    exact Emits.one (SBuilt.next hA (hs.with_pc (cast_u32_usize t))) hout1
  case jmpfal t =>
    simp only [vm.step_i, lift, bind_ok] at h
    out_ok
    have := jump_if_spec hA hs hpc false hout1
    rwa [cast_u32_usize] at this
  case jmptru t =>
    simp only [vm.step_i, lift, bind_ok] at h
    out_ok
    have := jump_if_spec hA hs hpc true hout1
    rwa [cast_u32_usize] at this
  case jmpact tbl rt d htbl =>
    simp only [vm.step_i] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
    obtain ⟨a, ha, h⟩ := bind_eq_ok.mp h
    have hi' := var_spec hctx .Action hi
    have ha' := norm_x hA hs.facts hi' ha
    have := act_jump_spec hplat hS hc htbl _ 0#usize x s S out rfl (by simp) hA hs ha' h
    simpa [Cedarz.stepI, toVar] using this
  case jmpuid v tbl rt d htbl =>
    simp only [vm.step_i] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
    obtain ⟨a, ha, h⟩ := bind_eq_ok.mp h
    have hi' := var_spec hctx v hi
    have ha' := norm_x hA hs.facts hi' ha
    have := act_jump_spec hplat hS hc htbl _ 0#usize x s S out rfl (by simp) hA hs ha' h
    simpa [Cedarz.stepI] using this
  case retval =>
    simp only [vm.step_i, Cedarz.stepI] at h ⊢
    rcases stack_cases hs with ⟨h0, hS'⟩ | ⟨h0, cc, rest, hS'⟩
    · have : ¬ alloc.vec.Vec.len s.stack > 0#usize := by
        rw [h0]; simp
      simp only [this, ↓reduceIte] at h
      out_ok
      rw [hS']; exact Emits.drop hA hout1
    · have hlen : 0 < s.stack.val.length := by rw [hl, hS']; simp
      have : alloc.vec.Vec.len s.stack > 0#usize := by
        rw [gt_iff_lt, UScalar.lt_equiv, alloc.vec.Vec.len_val]; simpa using hlen
      simp only [this, ↓reduceIte] at h
      obtain ⟨i, hi, hiv⟩ := usize_pred (alloc.vec.Vec.len s.stack) (by simpa using hlen)
      rw [hi, bind_ok] at h
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hiv
      have hil : i.val < s.stack.val.length := by omega
      rw [index_ok s.stack i hil, bind_ok] at h
      have hcc : MTR m x (s.stack.val[i.val]'hil).val cc := by
        have := hs.stack.last hS' (by omega)
        simp only [hiv]; exact this
      obtain ⟨⟨s1, x1⟩, hs1, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      out_ok
      rw [hS']
      exact Emits.one (leaf_spec hplat hS hc hA hs (o := .Ok _) (O := .ok cc) hcc hs1) hout1
  case errhlt e =>
    simp only [vm.step_i] at h
    obtain ⟨⟨s1, x1⟩, hs1, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    out_ok
    exact Emits.one (raise_spec hplat hS hc hA hs e hs1) hout1
  case haltpg =>
    simp only [vm.step_i] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rw [clone_vec_ok _ (fun _ => rfl) hr] at h
    obtain ⟨⟨s1, x1⟩, hs1, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    out_ok
    exact Emits.one (leaf_spec hplat hS hc hA hs (o := .Done _) (O := .done S.res) hs.res hs1) hout1
  case tryend =>
    simp only [vm.step_i] at h
    obtain ⟨p, hp, hpv⟩ := next_pc_ok hpc
    rw [hp, bind_ok] at h
    out_ok
    have hsr : SR (memOf m x.wk) x.t.nodes.val { s with pc := p, hnd := none }
        { S with pc := S.pc + 1, hnd := none } :=
      ⟨by simp [hpv, hs.pc], hs.facts, hs.rest, hs.stack, hs.res, trivial, hs.err⟩
    exact Emits.one (SBuilt.next hA hsr) hout1
  case trybeg t =>
    simp only [vm.step_i, Cedarz.stepI] at h ⊢
    have hh := hs.hnd
    cases hsh : s.hnd with
    | none =>
      rw [hsh] at h hh
      cases hSh : S.hnd with
      | some _ => rw [hSh] at hh; exact hh.elim
      | none =>
        simp only [lift, bind_ok] at h
        obtain ⟨p, hp, hpv⟩ := next_pc_ok hpc
        rw [hp, bind_ok] at h
        out_ok
        have hsr : SR (memOf m x.wk) x.t.nodes.val
            { s with pc := p, hnd := some (UScalar.cast .Usize t, alloc.vec.Vec.len s.stack) }
            { S with pc := S.pc + 1, hnd := some (t.val, S.stack.length) } :=
          ⟨by simp [hpv, hs.pc], hs.facts, hs.rest, hs.stack, hs.res,
            ⟨cast_u32_usize t, by simp [alloc.vec.Vec.len_val, hl]⟩, hs.err⟩
        exact Emits.one (SBuilt.next hA hsr) hout1
    | some q =>
      rw [hsh] at h hh
      cases hSh : S.hnd with
      | none => rw [hSh] at hh; exact hh.elim
      | some _ =>
        simp only at h
        out_ok
        exact Emits.drop hA hout1
  case seterr k =>
    simp only [vm.step_i, lift, bind_ok] at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
    out_ok
    have := set_slot_spec hs hpc (n := 0) (by simp [alloc.vec.Vec.len_val, hl]) hs.err hs1
    rw [cast_u32_usize] at this
    simp only [List.drop_zero] at this
    exact Emits.one (SBuilt.of_succ hA this) hout1
  case setres k =>
    simp only [vm.step_i, lift, bind_ok] at h
    obtain ⟨⟨s1, x1⟩, hs1, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    out_ok
    have := Emits.one (set_res_spec hplat hS hc hA hs hpc hs1) hout1
    rw [cast_u32_usize] at this
    simp only [Cedarz.stepI]
    rcases hS' : S.stack with _ | ⟨cc, rest⟩ <;> rw [hS'] at this <;> exact this
  case pickst d =>
    simp only [vm.step_i, lift, bind_ok] at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
    out_ok
    have := push_copy_spec hA hs hpc hs1
    rw [cast_u32_usize] at this
    simp only [Cedarz.stepI]
    cases hv : S.stack.reverse[d.val]? <;> rw [hv] at this <;>
      exact Emits.one (SBuilt.of_succ hA this) hout1
  case dupcel k =>
    simp only [vm.step_i, lift, bind_ok] at h
    simp only [Cedarz.stepI]
    by_cases hk : UScalar.cast .Usize k < alloc.vec.Vec.len s.stack
    · have hk' : k.val < S.stack.length := by
        rw [UScalar.lt_equiv, alloc.vec.Vec.len_val, cast_u32_usize] at hk
        simp only [alloc.vec.Vec.length] at hk; omega
      simp only [hk, ↓reduceIte] at h
      obtain ⟨i, hi, hiv⟩ := usize_pred (alloc.vec.Vec.len s.stack) (by
        simp [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)
      rw [hi, bind_ok] at h
      obtain ⟨i1, hi1, hi1v⟩ := usize_sub i (UScalar.cast .Usize k) (by
        rw [hiv, cast_u32_usize]; simp [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)
      rw [hi1, bind_ok] at h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
      out_ok
      have := push_copy_spec hA hs hpc hs1
      have hi1e : i1.val = S.stack.length - 1 - k.val := by
        rw [hi1v, hiv, cast_u32_usize]; simp [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
      have hlt : i1.val < S.stack.reverse.length := by simp; omega
      have e : S.stack.reverse[i1.val]? = S.stack[k.val]? := by
        rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hk', List.getElem_reverse]
        congr 2
        omega
      rw [e] at this
      cases hv : S.stack[k.val]? <;> rw [hv] at this <;>
        exact Emits.one (SBuilt.of_succ hA this) hout1
    · have hk' : ¬ k.val < S.stack.length := by
        rw [UScalar.lt_equiv, alloc.vec.Vec.len_val, cast_u32_usize] at hk
        simp only [alloc.vec.Vec.length] at hk; omega
      simp only [hk, ↓reduceIte] at h
      out_ok
      rw [List.getElem?_eq_none (by omega)]
      exact Emits.drop hA hout1
  case nipcel =>
    simp only [vm.step_i, Cedarz.stepI]
    by_cases h2 : alloc.vec.Vec.len s.stack >= 2#usize
    · have h2' : 2 ≤ s.stack.val.length := by
        rw [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val] at h2; simpa using h2
      simp only [vm.step_i, h2, ↓reduceIte] at h
      obtain ⟨i, hi, hiv⟩ := usize_pred (alloc.vec.Vec.len s.stack) (by
        simp [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)
      rw [hi, bind_ok] at h
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hiv
      have hil : i.val < s.stack.val.length := by omega
      rw [index_ok s.stack i hil, bind_ok] at h
      obtain ⟨v1, hv1, hv1v⟩ := truncate_ok s.stack i
      rw [hv1, bind_ok] at h
      obtain ⟨i1, hi1, hi1v⟩ := usize_sub (alloc.vec.Vec.len s.stack) 2#usize (by simpa using h2')
      rw [hi1, bind_ok] at h
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hi1v
      have h2v : (2#usize : Std.Usize).val = 2 := by simp
      rw [h2v] at hi1v
      obtain ⟨⟨_, back⟩, hb, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      have hback := index_mut_ok hb (s.stack.val[i.val]'hil)
      obtain ⟨p, hp, hpv⟩ := next_pc_ok hpc
      rw [hp, bind_ok] at h
      out_ok
      obtain ⟨vv, ww, rest, hS'⟩ : ∃ vv ww rest, S.stack = vv :: ww :: rest := by
        rcases hS' : S.stack with _ | ⟨vv, _ | ⟨ww, rest⟩⟩
        · rw [hS'] at hl; simp only [List.length_nil] at hl; omega
        · rw [hS'] at hl; simp only [List.length_cons, List.length_nil] at hl; omega
        · exact ⟨vv, ww, rest, rfl⟩
      rw [hS']
      have hst := hs.stack
      rw [hS'] at hst
      have := nip_stack hst h2'
      have hsr : SR (memOf m x.wk) x.t.nodes.val
          { s with pc := p, stack := back (s.stack.val[i.val]'hil) }
          { S with pc := S.pc + 1, stack := vv :: rest } := by
        refine ⟨by simp [hpv, hs.pc], hs.facts, hs.rest, ?_, hs.res, hs.hnd, hs.err⟩
        simp only
        rw [hback, hv1v, hi1v]
        simp only [show i.val = s.stack.val.length - 1 by omega]
        exact this
      exact Emits.one (SBuilt.next hA hsr) hout1
    · have h2' : ¬ 2 ≤ s.stack.val.length := by
        rw [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val] at h2; simpa using h2
      simp only [vm.step_i, h2, ↓reduceIte] at h
      out_ok
      rcases hS' : S.stack with _ | ⟨vv, _ | ⟨ww, rest⟩⟩
      · exact Emits.drop hA hout1
      · exact Emits.drop hA hout1
      · rw [hS'] at hl; simp at hl; omega
  case hasatc a as' chain hch =>
    simp only [vm.step_i, Cedarz.stepI] at h ⊢
    rcases stack_cases hs with ⟨h0, hS'⟩ | ⟨h0, cc, rest, hS'⟩
    · have : ¬ alloc.vec.Vec.len s.stack > 0#usize := by rw [h0]; simp
      simp only [this, ↓reduceIte] at h
      out_ok
      rw [hS']; exact Emits.drop hA hout1
    · have hlen : 0 < s.stack.val.length := by rw [hl, hS']; simp
      have : alloc.vec.Vec.len s.stack > 0#usize := by
        rw [gt_iff_lt, UScalar.lt_equiv, alloc.vec.Vec.len_val]; simpa using hlen
      simp only [this, ↓reduceIte] at h
      obtain ⟨i, hi, hiv⟩ := usize_pred (alloc.vec.Vec.len s.stack) (by simpa using hlen)
      rw [hi, bind_ok] at h
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hiv
      have hil : i.val < s.stack.val.length := by omega
      rw [index_ok s.stack i hil, bind_ok] at h
      have hcc : MTR m x (s.stack.val[i.val]'hil).val cc := by
        have := hs.stack.last hS' (by omega)
        simp only [hiv]; exact this
      obtain ⟨t, ht, h⟩ := bind_eq_ok.mp h
      have ht' := norm_x hA hs.facts hcc ht
      obtain ⟨⟨r, x1⟩, hr, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
      out_ok
      have B := has_chain_t_spec hplat hS hch _ 0#usize x t _ rfl (by simp) hctx hA ht' hr
      try simp only [List.drop_zero] at B
      rw [hS']
      have := push_built hs hpc (n := 1) (by rw [hS'] at hl ⊢; simp at hl ⊢; omega) B hs1
      rw [hS'] at this
      exact Emits.one this hout1
  case mkset n =>
    simp only [vm.step_i, lift, bind_ok] at h
    have := mk_set_spec hplat hS (C := C) hc hA hs hpc (n := UScalar.cast .Usize n)
      (by rw [cast_u32_usize]; exact n.hBounds) h
    rwa [cast_u32_usize] at this
  case mkrec keys mr hk =>
    simp only [vm.step_i] at h
    exact mk_rec_spec hplat hS hc hA hs hpc hk h
  case istype str bs hb =>
    simp only [vm.step_i] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
    rw [clone_u8_ok hv] at h
    exact op_n_spec hplat hS hctx hA hs hpc (.isType bs str hb) (fun _ e => by cases e) h
  case strlik p pat hp =>
    simp only [vm.step_i] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
    rw [clone_vec_ok _ (fun _ => rfl) hv] at h
    exact op_n_spec hplat hS hctx hA hs hpc (.like pat p hp) (fun _ e => by cases e) h
  case getatr a g bs g' hb =>
    simp only [vm.step_i] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
    rw [clone_u8_ok hv] at h
    exact op_n_spec hplat hS hctx hA hs hpc (.getAttr bs a hb) (fun _ e => by cases e) h
  case hasatr a bs hb =>
    simp only [vm.step_i] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
    rw [clone_u8_ok hv] at h
    exact op_n_spec hplat hS hctx hA hs hpc (.hasAttr bs a hb) (fun _ e => by cases e) h
  case iprnge n =>
    simp only [vm.step_i, lift, bind_ok] at h
    have := op_n_spec hplat hS hctx hA hs hpc (.ipRange n)
      (fun k e => by cases e; rw [cast_u32_usize]) h
    rwa [cast_u32_usize] at this
  all_goals
    simp only [vm.step_i] at h
    first
    | exact op_n_spec hplat hS hctx hA hs hpc .not (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .neg (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .isEmpty (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .eq (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .lt (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .le (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .add (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .sub (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .mul (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .mem (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .contains (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .containsAll (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .containsAny (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .hasTag (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .getTag (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .dtOffset (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .dtSince (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .decLt (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .decLe (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .decGt (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .decGe (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .durMs (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .durSecs (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .durMins (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .durHours (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .durDays (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .dtTime (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .dtDate (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .ipV4 (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .ipV6 (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .ipLoopback (fun _ e => by cases e) h
    | exact op_n_spec hplat hS hctx hA hs hpc .ipMulticast (fun _ e => by cases e) h

/-- The two programs, instruction by instruction. -/
structure ProgR (m : term.Mem) (C : Cedarz.Ctx) (p : prog.Program) : Prop where
  size : C.prog.size = p.ops.val.length
  instr : ∀ pc (h1 : pc < C.prog.size) (h2 : pc < p.ops.val.length),
    InstrR m C.arena C.prog[pc] (p.ops.val[pc])

theorem step_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (hP : ProgR m C c.prog)
    (hA : ArenaOK inst view m x.wk x.t)
    {s : vm.SState} {S : Cedarz.SState} (hs : SR (memOf m x.wk) x.t.nodes.val s S)
    {out : alloc.vec.Vec vm.Succ} {x' : vm.Mach I}
    {out' : alloc.vec.Vec vm.Succ} (h : vm.step inst c x s out = ok (x', out')) :
    Emits inst view m x x' out out' (Cedarz.step C S) := by
  unfold vm.step at h
  unfold Cedarz.step
  by_cases hlt : s.pc < alloc.vec.Vec.len c.prog.ops
  · have hlt' : s.pc.val < c.prog.ops.val.length := (lt_len _ _).mp hlt
    have hlt2 : S.pc < C.prog.size := by rw [← hs.pc, hP.size]; exact hlt'
    simp only [hlt, ↓reduceIte, index_ok c.prog.ops s.pc hlt', bind_ok] at h
    rw [Array.getElem?_eq_getElem hlt2]
    have hpc : s.pc.val < Usize.max := by have := c.prog.ops.property; omega
    have hI := hP.instr S.pc hlt2 (by rw [← hs.pc]; exact hlt')
    have e : c.prog.ops.val[S.pc]'(by rw [← hs.pc]; exact hlt') = c.prog.ops.val[s.pc.val] := by
      simp only [hs.pc]
    rw [e] at hI
    exact step_i_spec hplat hS hctx hA hs hpc hI h
  · have hlt' : ¬ s.pc.val < c.prog.ops.val.length := fun e => hlt ((lt_len _ _).mpr e)
    have hlt2 : ¬ S.pc < C.prog.size := by rw [← hs.pc, hP.size]; exact hlt'
    simp only [hlt, ↓reduceIte] at h
    rw [Array.getElem?_eq_none (by omega)]
    out_ok
    exact Emits.drop hA hout1

end StepI2

end CedarzProofs
