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

import CedarzProofs.Mach

/-!
# The pieces of a step

The functions of `vm.rs` that do not dispatch on the instruction: building a term in the
machine (`mk`, `mk_lit`, `app`, `status`, `guard`), pushing (`push`), writing a slot
(`set_slot`), forking on a condition (`branch`), raising (`raise`), and reading the operands
(`top_n`, `norm_all`).
-/

open Aeneas Aeneas.Std Result
open cedarz_kernel cedarx_kernel
open Cedar.Spec Cedar.Data
open Cedarz (Term)
open Cedarx Cedarx.Packed
open KernelProofs

namespace CedarzProofs

variable {I : Type} {inst : index.Index I} {view : I → Std.U64 → List Std.U32}

/-! ### Small facts -/

theorem next_pc_ok {pc : Std.Usize} (h : pc.val < Usize.max) :
    ∃ p : Std.Usize, vm.next_pc pc = ok p ∧ p.val = pc.val + 1 := by
  have hM : core.num.Usize.MAX.val = Usize.max := by
    simp [core.num.Usize.MAX, UScalar.max_USize_eq]
  obtain ⟨p, hp, hpv⟩ := usize_succ pc (by omega)
  refine ⟨p, ?_, hpv⟩
  unfold vm.next_pc
  have : pc < core.num.Usize.MAX := by rw [UScalar.lt_equiv, hM]; exact h
  simp only [this, ↓reduceIte, hp]

theorem truncate_ok {α : Type} (v : alloc.vec.Vec α) (k : Std.Usize) :
    ∃ w, alloc.vec.Vec.truncate alloc.alloc.Global v k = ok w ∧ w.val = v.val.take k.val :=
  ⟨_, rfl, by simp [alloc.vec.Vec.from_val]⟩

/-- The bottom `keep` cells of a stack whose Lean stack is `S`, when `keep + n` is its height. -/
theorem take_reverse_drop {α : Type} (l : List α) {keep n : Nat} (h : keep + n = l.length) :
    l.reverse.take keep = (l.drop n).reverse := by
  rw [List.take_reverse]; congr 2; omega

/-! ### Building a term in the machine -/

section Build
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem mk_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I} (hA : ArenaOK inst view m x.wk x.t)
    {n : term.Node} {u : Term} (hn : NodeR (memOf m x.wk) (MTR m x) n u) {r : Std.U32}
    {x' : vm.Mach I} (h : vm.mk inst c x n = ok (r, x')) : MBuilt inst view m x x' r u := by
  subst hc
  unfold vm.mk at h
  obtain ⟨⟨i, t⟩, hi, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact MBuilt.of_built (hA.intern hplat hS hn hi)

theorem lit_spec {wk : alloc.vec.Vec Std.U8} {t : term.Terms I} (hA : ArenaOK inst view m wk t)
    {cell : prog.Cell} {v : Value} (hc : CellO (memOf m wk) v cell) (hv : Canonical v)
    {r : Std.U32} {t' : term.Terms I} (h : term.lit inst m wk t cell = ok (r, t')) :
    Built inst view m wk t t' r (.lit v) := by
  unfold term.lit at h
  obtain ⟨c2, hc2, h⟩ := bind_eq_ok.mp h
  have hc2' : CellO (memOf m wk) v c2 := by
    split at hc2
    · rename_i htag
      have hvb : valTag v = 0 := by rw [← hc.tag, htag, toU8_TAG_BOOL]
      obtain ⟨b, rfl⟩ := valTag_bool hvb
      have := spec_ok_imp (cbool_ocorr (memOf m wk) (cell.pay != 0#u64) b ?_) hc2
      · exact this
      · simp only [CellO, CellR] at hc
        cases b <;> simp_all <;> exact UScalar.eq_of_val_eq (by simpa using hc.2)
    · simp only [ok.injEq] at hc2; subst hc2; exact hc
  exact hA.intern hplat hS (.lit c2 v hc2' hv) h

theorem mk_lit_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {cell : prog.Cell} {v : Value}
    (hcv : CellO (memOf m x.wk) v cell) (hv : Canonical v) {r : Std.U32} {x' : vm.Mach I}
    (h : vm.mk_lit inst c x cell = ok (r, x')) : MBuilt inst view m x x' r (.lit v) := by
  subst hc
  unfold vm.mk_lit at h
  obtain ⟨⟨i, t⟩, hi, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact MBuilt.of_built (lit_spec hplat hS hA hcv hv hi)

theorem tint_spec {wk : alloc.vec.Vec Std.U8} {t : term.Terms I} (hA : ArenaOK inst view m wk t)
    (i : Std.I64) {r : Std.U32} {t' : term.Terms I}
    (h : term.tint inst m wk t i = ok (r, t')) :
    Built inst view m wk t t' r (.lit (.prim (.int (toI64 i)))) := by
  unfold term.tint at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok.mp h
  have := spec_ok_imp (cint_ocorr (memOf m wk) i (toI64 i) rfl) hc
  exact lit_spec hplat hS hA this (canonical_prim _) h

theorem app_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I} (hA : ArenaOK inst view m x.wk x.t)
    {o : term.SOp} {lo : Cedarz.Op} (ho : OpR o lo) {ts : alloc.vec.Vec Std.U32} {lts : List Term}
    (hts : IdsR (MTR m x) ts.val lts) {r : Std.U32} {x' : vm.Mach I}
    (h : vm.app inst c x o ts = ok (r, x')) : MBuilt inst view m x x' r (.app lo lts) := by
  unfold vm.app at h
  exact mk_spec hplat hS hc hA (.app o lo ts lts ho hts) h

theorem guard_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {s : vm.SState} {S : Cedarz.SState}
    (hs : SR (memOf m x.wk) x.t.nodes.val s S) {r : Std.U32} {x' : vm.Mach I}
    (h : vm.guard inst c x s = ok (r, x')) : MBuilt inst view m x x' r S.guard := by
  subst hc
  unfold vm.guard at h
  obtain ⟨⟨f, t⟩, hf, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have B := facts_and_spec hplat hS hA hs.facts hs.rest hf
  rw [List.reverse_reverse] at B
  exact MBuilt.of_built (x := x) B

theorem status_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) (e : prog.CedarError) {r : Std.U32} {x' : vm.Mach I}
    (h : vm.status inst c x e = ok (r, x')) :
    MBuilt inst view m x x' r (Cedarz.status (toCedarError e)) := by
  subst hc
  unfold vm.status at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨i2, t⟩, hi2, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have B := tint_spec hplat hS hA _ hi2
  refine MBuilt.of_built (x := x) ⟨B.grows, ?_⟩
  obtain ⟨v, hv, ev⟩ := B.dec
  refine ⟨v, hv, fun hf => ?_⟩
  rw [ev hf]
  cases e <;> (simp only [exec.err_status, ok.injEq] at hi; subst hi; rfl)

end Build

/-! ### Pushing, writing a slot, forking -/

theorem List.forall₂_set' {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β} (k : Nat) {a : α} {b : β}, List.Forall₂ R l1 l2 → R a b →
      List.Forall₂ R (l1.set k a) (l2.set k b)
  | [], [], _, _, _, _, _ => .nil
  | _ :: _, _ :: _, 0, _, _, .cons _ h, hab => .cons hab h
  | _ :: _, _ :: _, k + 1, _, _, .cons h1 h, hab => .cons h1 (List.forall₂_set' k h hab)

section Pure
variable {m : term.Mem}

/-- The facts the machine's arena gives `norm`. -/
theorem norm_x {x : vm.Mach I} (hA : ArenaOK inst view m x.wk x.t) {facts : alloc.vec.Vec (Std.U32 × Bool)}
    {lf : List (Term × Bool)} (hF : FactsR (memOf m x.wk) x.t.nodes.val facts.val lf.reverse)
    {y : Std.U32} {u : Term} (hy : MTR m x y.val u) {r} (h : reduce.norm x.t facts y = ok r) :
    MTR m x r.val (Cedarz.norm lf u) := by
  have := norm_ok hA.arena.canon rfl hA.tt hA.ff hF hy h
  rwa [List.reverse_reverse] at this

theorem push_spec {x : vm.Mach I} (hA : ArenaOK inst view m x.wk x.t) {s : vm.SState}
    {S : Cedarz.SState} (hs : SR (memOf m x.wk) x.t.nodes.val s S) (hpc : s.pc.val < Usize.max)
    {keep : Std.Usize} {n : Nat} (hk : keep.val + n = S.stack.length) {y : Std.U32} {u : Term}
    (hy : MTR m x y.val u) {r : vm.Succ} (h : vm.push x s keep y = ok r) :
    SuccR (memOf m x.wk) x.t.nodes.val r (Cedarz.push S (S.stack.drop n) u) := by
  unfold vm.push at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
  have hv' := norm_x hA hs.facts hy hv
  obtain ⟨p, hp, hpv⟩ := next_pc_ok hpc
  rw [hp, bind_ok] at h
  obtain ⟨w, hw, hwv⟩ := truncate_ok s.stack keep
  rw [hw, bind_ok] at h
  obtain ⟨w2, hw2, h⟩ := bind_eq_ok.mp h
  simp only [ok.injEq] at h; subst h
  simp only [Cedarz.push, SuccR]
  refine ⟨by simp [hpv, hs.pc], hs.facts, hs.rest, ?_, hs.res, hs.hnd, hs.err⟩
  rw [push_ok hw2, hwv]
  simp only [List.reverse_cons]
  refine IdsR.append ?_ (.cons hv' .nil)
  rw [← take_reverse_drop S.stack hk]
  exact hs.stack.take keep.val

theorem set_slot_spec {M : KernelProofs.Mem} {nodes : List term.Node} {s : vm.SState}
    {S : Cedarz.SState} (hs : SR M nodes s S) (hpc : s.pc.val < Usize.max)
    {keep : Std.Usize} {n : Nat} (hk : keep.val + n = S.stack.length) {k : Std.Usize}
    {y : Std.U32} {u : Term} (hy : TR M nodes y.val u) {r : vm.Succ}
    (h : vm.set_slot s k y keep = ok r) :
    SuccR M nodes r (Cedarz.setSlot S k.val u (S.stack.drop n)) := by
  unfold vm.set_slot at h
  have hl := hs.res.length_eq
  unfold Cedarz.setSlot
  dsimp only at h
  split at h
  · rename_i hlt
    have hlt' : k.val < S.res.size := by
      rw [lt_len] at hlt; rw [← Array.length_toList, ← hl]; exact hlt
    simp only [hlt', ↓reduceIte]
    obtain ⟨p, hp, hpv⟩ := next_pc_ok hpc
    rw [hp, bind_ok] at h
    obtain ⟨w, hw, hwv⟩ := truncate_ok s.stack keep
    rw [hw, bind_ok] at h
    obtain ⟨⟨_, back⟩, hb, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair, ok.injEq] at h; subst h
    have hback := index_mut_ok hb y
    simp only [SuccR]
    refine ⟨by simp [hpv, hs.pc], hs.facts, hs.rest, ?_, ?_, hs.hnd, hs.err⟩
    · rw [hwv, ← take_reverse_drop S.stack hk]; exact hs.stack.take keep.val
    · show IdsR _ _ (S.res.set! k.val u).toList
      rw [hback]
      simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
      exact List.forall₂_set' k.val hs.res hy
  · rename_i hlt
    have hlt' : ¬ k.val < S.res.size := by
      rw [lt_len] at hlt; rw [← Array.length_toList, ← hl]; exact hlt
    simp only [hlt', ↓reduceIte]
    simp only [ok.injEq] at h; subst h; trivial

/-- What `branch` gives on a condition that decodes to `c`, in a state that decodes to `S`. -/
def ForkR (M : KernelProofs.Mem) (nodes : List term.Node) (S : Cedarz.SState) (c : Term) :
    vm.Fork → Prop
  | .Drop => ∃ v, Cedarz.norm S.facts c = .lit v ∧ ∀ b, v ≠ .prim (.bool b)
  | .One s b => Cedarz.norm S.facts c = Term.bool b ∧ SR M nodes s S
  | .Two st sf => (∀ v, Cedarz.norm S.facts c ≠ .lit v) ∧
      SR M nodes st { S with facts := (Cedarz.norm S.facts c, true) :: S.facts } ∧
      SR M nodes sf { S with facts := (Cedarz.norm S.facts c, false) :: S.facts }

theorem clone_sstate_ok {s s' : vm.SState} (h : vm.SState.Insts.CoreCloneClone.clone s = ok s') :
    s' = s := by
  unfold vm.SState.Insts.CoreCloneClone.clone at h
  simp only [lift, bind_ok] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
  have e1 := clone_vec_ok _ (fun _ => rfl) hv
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok.mp h
  have e2 := clone_vec_ok _ (fun _ => rfl) hv1
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok.mp h
  have e3 := clone_vec_ok _ (fun _ => rfl) hv2
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have e4 : o = s.hnd := by
    cases hh : s.hnd <;> rw [hh] at ho <;>
      simp [core.option.Option.Insts.CoreCloneClone.clone, BuiltinClone] at ho <;> exact ho.symm
  simp only [ok.injEq] at h
  subst e1 e2 e3 e4 h
  rfl

theorem SR.add_fact {M : KernelProofs.Mem} {nodes : List term.Node} {s : vm.SState}
    {S : Cedarz.SState} (hs : SR M nodes s S) {cn : Std.U32} {b : Bool}
    {v : alloc.vec.Vec (Std.U32 × Bool)} (hv : alloc.vec.Vec.push s.facts (cn, b) = ok v)
    {c : Term} (hc : TR M nodes cn.val c) :
    SR M nodes { s with facts := v } { S with facts := (c, b) :: S.facts } := by
  refine ⟨hs.pc, ?_, hs.rest, hs.stack, hs.res, hs.hnd, hs.err⟩
  rw [push_ok hv]; simp only [List.reverse_cons]
  exact List.rel_append hs.facts (.cons ⟨hc, rfl⟩ .nil)

theorem branch_spec {x : vm.Mach I} (hA : ArenaOK inst view m x.wk x.t) {s : vm.SState}
    {S : Cedarz.SState} (hs : SR (memOf m x.wk) x.t.nodes.val s S) {y : Std.U32} {u : Term}
    (hy : MTR m x y.val u) {f : vm.Fork} (h : vm.branch inst x s y = ok f) :
    ForkR (memOf m x.wk) x.t.nodes.val S u f := by
  unfold vm.branch at h
  obtain ⟨cn, hcn, h⟩ := bind_eq_ok.mp h
  have hc := norm_x hA hs.facts hy hcn
  unfold ForkR
  generalize Cedarz.norm S.facts u = N at hc ⊢
  rw [as_lit_some hc, bind_ok] at h
  have hn := hc.node
  generalize hnd : x.t.nodes.val[cn.val]'hc.lt = nd at hn h
  cases hn
  case lit cell v h1 h2 =>
    simp only at h
    split at h
    · rename_i htag
      have hvb : valTag v = 0 := by rw [← h1.tag, htag, toU8_TAG_BOOL]
      obtain ⟨b, rfl⟩ := valTag_bool hvb
      simp only [ok.injEq] at h; subst h
      refine ⟨?_, hs⟩
      have hp : (cell.pay != 0#u64) = b := by
        simp only [CellO, CellR] at h1
        obtain ⟨-, h1⟩ := h1
        cases b
        · have : cell.pay = 0#u64 := UScalar.eq_of_val_eq (by simpa using h1)
          simp [this]
        · have : cell.pay ≠ 0#u64 := fun e => by rw [e] at h1; simp at h1
          simp [this]
      rw [hp]; rfl
    · rename_i htag
      simp only [ok.injEq] at h; subst h
      refine ⟨v, rfl, fun b e => ?_⟩
      subst e
      exact htag (toU8_inj (h1.tag.trans (by simp [valTag]; exact toU8_TAG_BOOL.symm)))
  all_goals
    simp only at h
    obtain ⟨st, hst, h⟩ := bind_eq_ok.mp h
    have e := clone_sstate_ok hst; subst e
    obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok.mp h
    simp only [ok.injEq] at h; subst h
    exact ⟨(fun _ e => by cases e), SR.add_fact hs hv hc, SR.add_fact hs hv1 hc⟩

end Pure

/-! ### Successors -/

section Succs
variable {m : term.Mem}

/-- A successor built from `x`: `x'` grows from `x`, and `r` decodes, to `U` when `x'` is
    `MOk`. -/
structure SBuilt (inst : index.Index I) (view : I → Std.U64 → List Std.U32) (m : term.Mem)
    (x x' : vm.Mach I) (r : vm.Succ) (U : Cedarz.Succ) : Prop where
  grows : MGrows inst view m x x'
  dec : Dec (SuccR (memOf m x'.wk) x'.t.nodes.val r) (MOk x') U

/-- The successors a function appends to `out`, from `x`: `x'` grows from `x`, `out'` is `out`
    followed by successors that decode, to `L` when `x'` is `MOk`. -/
structure Emits (inst : index.Index I) (view : I → Std.U64 → List Std.U32) (m : term.Mem)
    (x x' : vm.Mach I) (out out' : alloc.vec.Vec vm.Succ) (L : List Cedarz.Succ) : Prop where
  grows : MGrows inst view m x x'
  new : ∃ rs, out'.val = out.val ++ rs ∧
    Dec (List.Forall₂ (SuccR (memOf m x'.wk) x'.t.nodes.val) rs) (MOk x') L

theorem SBuilt.of_succ {x : vm.Mach I} (hA : ArenaOK inst view m x.wk x.t) {r : vm.Succ}
    {U : Cedarz.Succ} (h : SuccR (memOf m x.wk) x.t.nodes.val r U) : SBuilt inst view m x x r U :=
  ⟨MGrows.refl hA, Dec.of h⟩

theorem Emits.one {x x' : vm.Mach I} {r : vm.Succ} {U : Cedarz.Succ}
    (hs : SBuilt inst view m x x' r U) {out out' : alloc.vec.Vec vm.Succ}
    (h : alloc.vec.Vec.push out r = ok out') : Emits inst view m x x' out out' [U] := by
  refine ⟨hs.grows, [r], push_ok h, ?_⟩
  obtain ⟨U', h1, h2⟩ := hs.dec
  exact ⟨[U'], .cons h1 .nil, fun hok => by rw [h2 hok]⟩

theorem Emits.trans {x x1 x2 : vm.Mach I} {out out1 out2 : alloc.vec.Vec vm.Succ}
    {L1 L2 : List Cedarz.Succ} (h1 : Emits inst view m x x1 out out1 L1)
    (h2 : Emits inst view m x1 x2 out1 out2 L2) : Emits inst view m x x2 out out2 (L1 ++ L2) := by
  refine ⟨h1.grows.trans h2.grows, ?_⟩
  obtain ⟨rs1, e1, L1', hr1, hL1⟩ := h1.new
  obtain ⟨rs2, e2, L2', hr2, hL2⟩ := h2.new
  refine ⟨rs1 ++ rs2, by rw [e2, e1, List.append_assoc], L1' ++ L2', ?_, ?_⟩
  · exact List.rel_append (hr1.imp fun _ _ h => h.mono h2.grows.tr_fun) hr2
  · intro hok; rw [hL1 (h2.grows.ok_back hok), hL2 hok]

theorem Emits.of_grows {x0 x x' : vm.Mach I} {out out' : alloc.vec.Vec vm.Succ}
    {L : List Cedarz.Succ} (hg : MGrows inst view m x0 x) (h : Emits inst view m x x' out out' L) :
    Emits inst view m x0 x' out out' L :=
  ⟨hg.trans h.grows, h.new⟩

variable (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem raise_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {s : vm.SState} {S : Cedarz.SState}
    (hs : SR (memOf m x.wk) x.t.nodes.val s S) (e : prog.CedarError) {r : vm.Succ}
    {x' : vm.Mach I} (h : vm.raise inst c x s e = ok (r, x')) :
    SBuilt inst view m x x' r (Cedarz.raise S (toCedarError e)) := by
  unfold vm.raise at h
  unfold Cedarz.raise
  have hh := hs.hnd
  cases hsh : s.hnd with
  | none =>
    rw [hsh] at h hh
    cases hSh : S.hnd with
    | some _ => rw [hSh] at hh; exact hh.elim
    | none =>
      simp only
      obtain ⟨⟨g, x1⟩, hg, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have B := guard_spec hplat hS hc hA hs hg
      refine ⟨B.grows, ?_⟩
      obtain ⟨v, hv, ev⟩ := B.dec
      exact ⟨.leaf { guard := v, out := .err (toCedarError e) }, ⟨hv, rfl⟩,
        fun hok => by rw [ev hok]⟩
  | some p =>
    obtain ⟨tt, hh'⟩ := p
    rw [hsh] at h hh
    cases hSh : S.hnd with
    | none => rw [hSh] at hh; exact hh.elim
    | some q =>
      obtain ⟨tq, hq⟩ := q
      rw [hSh] at hh
      obtain ⟨e1, e2⟩ := hh
      simp only [uncurry_apply_pair] at h ⊢
      have hl := hs.stack.length_eq
      simp only [List.length_reverse] at hl
      split at h
      · rename_i hle
        have hle' : hq ≤ S.stack.length := by
          rw [UScalar.le_equiv, alloc.vec.Vec.len_val] at hle
          simp only [alloc.vec.Vec.length] at hle; omega
        simp only [hle', ↓reduceIte]
        obtain ⟨w, hw, hwv⟩ := truncate_ok s.stack hh'
        rw [hw, bind_ok] at h
        obtain ⟨⟨i1, x1⟩, hi1, h⟩ := bind_eq_ok.mp h
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have B := status_spec hplat hS hc hA e hi1
        refine ⟨B.grows, ?_⟩
        obtain ⟨v, hv, ev⟩ := B.dec
        have hs' := hs.mono B.grows.tr_fun
        let S' : Cedarz.SState :=
          { S with pc := tq, stack := S.stack.drop (S.stack.length - hq), hnd := none, err := v }
        refine ⟨.next S', ?_, fun hok => by simp only [S']; rw [ev hok]⟩
        refine ⟨by simp [S', e1], hs'.facts, hs'.rest, ?_, hs'.res, trivial, hv⟩
        simp only [S']
        rw [hwv, ← take_reverse_drop S.stack (keep := hh'.val) (n := S.stack.length - hq)
          (by omega)]
        exact hs'.stack.take _
      · rename_i hle
        have hle' : ¬ hq ≤ S.stack.length := by
          rw [UScalar.le_equiv, alloc.vec.Vec.len_val] at hle
          simp only [alloc.vec.Vec.length] at hle; omega
        simp only [hle', ↓reduceIte]
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact SBuilt.of_succ hA trivial

/-! ### Finishing an operator -/

/-- The result of an operator. -/
def OpResR (M : KernelProofs.Mem) (nodes : List term.Node) : vm.OpRes → Cedarz.OpRes → Prop
  | .Val t, .val u => TR M nodes t.val u
  | .Split t errs, .split u lerrs => TR M nodes t.val u ∧
      List.Forall₂ (fun ce le => TR M nodes ce.1.val le.1 ∧ toCedarError ce.2 = le.2) errs.val lerrs
  | .Err e, .err le => toCedarError e = le
  | .Fault, .fault => True
  | _, _ => False

omit hplat hS in
theorem OpResR.mono {M M' : KernelProofs.Mem} {nodes nodes' : List term.Node}
    (hT : ∀ i u, TR M nodes i u → TR M' nodes' i u) {r : vm.OpRes} {R : Cedarz.OpRes}
    (h : OpResR M nodes r R) : OpResR M' nodes' r R := by
  cases r <;> cases R <;> simp only [OpResR] at h ⊢
  · exact hT _ _ h
  · exact ⟨hT _ _ h.1, h.2.imp fun _ _ hc => ⟨hT _ _ hc.1, hc.2⟩⟩
  · exact h

omit hplat hS in
theorem branch_one {S : Cedarz.SState} {c : Term} {b : Bool} (h : Cedarz.norm S.facts c = Term.bool b)
    (k : Cedarz.SState → Bool → List Cedarz.Succ) : Cedarz.branch S c k = k S b := by
  unfold Cedarz.branch; rw [h]; rfl

omit hplat hS in
theorem branch_drop {S : Cedarz.SState} {c : Term} {v : Value}
    (h : Cedarz.norm S.facts c = .lit v) (hv : ∀ b, v ≠ .prim (.bool b))
    (k : Cedarz.SState → Bool → List Cedarz.Succ) : Cedarz.branch S c k = [.drop] := by
  unfold Cedarz.branch; rw [h]
  split
  · rename_i b e; cases e; exact absurd rfl (hv b)
  · rfl
  · rename_i hn1 hn2; exact absurd rfl (hn2 v)

omit hplat hS in
theorem branch_two {S : Cedarz.SState} {c : Term} (h : ∀ v, Cedarz.norm S.facts c ≠ .lit v)
    (k : Cedarz.SState → Bool → List Cedarz.Succ) :
    Cedarz.branch S c k =
      k { S with facts := (Cedarz.norm S.facts c, true) :: S.facts } true ++
      k { S with facts := (Cedarz.norm S.facts c, false) :: S.facts } false := by
  unfold Cedarz.branch
  generalize Cedarz.norm S.facts c = N at h ⊢
  cases N <;> first | rfl | exact absurd rfl (h _)

theorem finish_go_spec {c : vm.Ctx I} (hc : c.m = m) {t : Std.U32} {lt : Term}
    {keep : Std.Usize} {n : Nat} {rest : List Term}
    {errs : alloc.vec.Vec (Std.U32 × prog.CedarError)} {lerrs : List (Term × Cedar.Spec.Error)} :
    ∀ (k : Nat) (i : Std.Usize) (x : vm.Mach I) (s : vm.SState) (S : Cedarz.SState)
      (out : alloc.vec.Vec vm.Succ) {x' out'},
      errs.val.length - i.val = k → i.val ≤ errs.val.length →
      ArenaOK inst view m x.wk x.t → SR (memOf m x.wk) x.t.nodes.val s S →
      s.pc.val < Usize.max → keep.val + n = S.stack.length → rest = S.stack.drop n →
      MTR m x t.val lt →
      List.Forall₂ (fun ce le => MTR m x ce.1.val le.1 ∧ toCedarError ce.2 = le.2) errs.val lerrs →
      vm.finish_go inst c x t s keep errs i out = ok (x', out') →
      Emits inst view m x x' out out' (Cedarz.finishGo rest lt S (lerrs.drop i.val)) := by
  intro k
  induction k with
  | zero =>
    intro i x s S out x' out' hk hi hA hs hpc hkeep hrest ht herrs h
    have hl := herrs.length_eq
    unfold vm.finish_go at h
    have : i ≥ alloc.vec.Vec.len errs := by
      rw [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val]
      simp only [alloc.vec.Vec.length]; omega
    simp only [this, ↓reduceIte] at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
    obtain ⟨out1, hout1, h⟩ := bind_eq_ok.mp h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [List.drop_eq_nil_of_le (by omega)]
    simp only [Cedarz.finishGo]
    rw [hrest]
    exact Emits.one (SBuilt.of_succ hA (push_spec hA hs hpc hkeep ht hs1)) hout1
  | succ k ih =>
    intro i x s S out x' out' hk hi hA hs hpc hkeep hrest ht herrs h
    have hl := herrs.length_eq
    unfold vm.finish_go at h
    have hlt : ¬ i ≥ alloc.vec.Vec.len errs := by
      rw [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val]
      simp only [alloc.vec.Vec.length]; omega
    have hil : i.val < errs.val.length := by omega
    simp only [hlt, ↓reduceIte, index_ok errs i hil, bind_ok] at h
    have hx := herrs.get hil (by omega)
    simp only [List.get_eq_getElem] at hx
    rw [List.drop_eq_getElem_cons (by omega : i.val < lerrs.length)]
    generalize hce : errs.val[i.val] = ce at hx h
    obtain ⟨cond, e⟩ := ce
    generalize hle : lerrs[i.val] = le at hx
    obtain ⟨lc, lerr⟩ := le
    simp only at hx
    obtain ⟨hcond, he⟩ := hx
    subst he
    simp only [uncurry_apply_pair] at h
    simp only [Cedarz.finishGo]
    obtain ⟨f, hf, h⟩ := bind_eq_ok.mp h
    have hF := branch_spec hA hs hcond hf
    obtain ⟨i2, hi2, hiv⟩ := usize_succ i (by have := errs.property; omega)
    cases f with
    | Drop =>
      simp only at h
      obtain ⟨out1, hout1, h⟩ := bind_eq_ok.mp h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨v, hv, hnb⟩ := hF
      rw [branch_drop hv hnb]
      exact Emits.one (SBuilt.of_succ hA (r := .Drop) (U := .drop) trivial) hout1
    | One s2 b =>
      simp only at h
      obtain ⟨hb, hs2⟩ := hF
      rw [branch_one hb]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, hi2, bind_ok] at h ⊢
        have := ih i2 x s2 S out (by omega) (by omega) hA hs2 (by have := hs.pc; have := hs2.pc; omega)
          hkeep hrest ht herrs h
        rw [hiv] at this; exact this
      · simp only [↓reduceIte] at h ⊢
        obtain ⟨⟨s1, x1⟩, hs1, h⟩ := bind_eq_ok.mp h
        obtain ⟨out1, hout1, h⟩ := bind_eq_ok.mp h
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Emits.one (raise_spec hplat hS hc hA hs2 e hs1) hout1
    | Two st sf =>
      simp only at h
      obtain ⟨hnl, hst, hsf⟩ := hF
      rw [branch_two hnl]
      simp only [↓reduceIte, Bool.false_eq_true]
      obtain ⟨⟨s1, x1⟩, hs1, h⟩ := bind_eq_ok.mp h
      obtain ⟨out1, hout1, h⟩ := bind_eq_ok.mp h
      rw [hi2, bind_ok] at h
      have E1 := Emits.one (raise_spec hplat hS hc hA hst e hs1) hout1
      have hT := E1.grows.tr_fun
      have := ih i2 x1 sf _ out1 (by omega) (by omega) E1.grows.ok (hsf.mono hT)
        (by have := hs.pc; have h2 := hsf.pc; simp only at h2; omega) hkeep hrest (hT _ _ ht)
        (herrs.imp fun _ _ hc' => ⟨hT _ _ hc'.1, hc'.2⟩) h
      rw [hiv] at this
      exact E1.trans this

theorem finish_op_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {s : vm.SState} {S : Cedarz.SState}
    (hs : SR (memOf m x.wk) x.t.nodes.val s S) (hpc : s.pc.val < Usize.max)
    {keep : Std.Usize} {n : Nat} (hkeep : keep.val + n = S.stack.length)
    {r : vm.OpRes} {R : Cedarz.OpRes} (hr : OpResR (memOf m x.wk) x.t.nodes.val r R)
    {out : alloc.vec.Vec vm.Succ} {x' : vm.Mach I} {out' : alloc.vec.Vec vm.Succ}
    (h : vm.finish_op inst c x s keep r out = ok (x', out')) :
    Emits inst view m x x' out out' (Cedarz.finishOp S (S.stack.drop n) R) := by
  unfold vm.finish_op at h
  cases r <;> cases R <;> simp only [OpResR] at hr
  case Val.val t u =>
    simp only at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
    obtain ⟨out1, hout1, h⟩ := bind_eq_ok.mp h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Emits.one (SBuilt.of_succ hA (push_spec hA hs hpc hkeep hr hs1)) hout1
  case Split.split t errs u lerrs =>
    simp only at h
    have := finish_go_spec hplat hS hc _ 0#usize x s S out rfl (by simp) hA hs hpc hkeep rfl hr.1
      hr.2 h
    simpa [Cedarz.finishOp] using this
  case Err.err e le =>
    simp only at h
    obtain ⟨⟨s1, x1⟩, hs1, h⟩ := bind_eq_ok.mp h
    obtain ⟨out1, hout1, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    subst hr
    exact Emits.one (raise_spec hplat hS hc hA hs e hs1) hout1
  case Fault.fault =>
    simp only at h
    obtain ⟨out1, hout1, h⟩ := bind_eq_ok.mp h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Emits.one (SBuilt.of_succ hA (r := .Drop) (U := .drop) trivial) hout1

end Succs

end CedarzProofs
