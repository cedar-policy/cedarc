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
  CedarzSpec.Thm.Step — one step of the symbolic VM against one step of the
  program machine.

  * `StepOK σ es R rs`: the successors `rs` of a symbolic state against the
    concrete step `R`: a successor whose guard holds evaluates to the
    concrete successor, a leaf whose guard holds to the concrete outcome, and
    some successor or leaf has a guard that holds.
  * `Ext s r`: a successor keeps the `rest` of `s` and its facts, so its guard
    holding implies that of `s` (`step_holds_next`, `step_holds_leaf`).
  * The pieces of a step: `push_ok`, `raise_ok`, `branch_ok` (a fork on a
    boolean), `finishOp_ok` (the error branches of an operator, `OpOK`).
  * `step_ok`: one step, by cases on the instruction (`instr_ok`); the
    operators are `symOp_ok` (`Thm/Ops.lean`).
-/
module

public import CedarzSpec.Thm.Defs
public import CedarzSpec.Thm.Reduce
public import CedarzSpec.Thm.Ops
public import CedarzSpec.Thm.Lits
import CedarxSpec.Thm.VM.NameEnc
import all CedarzSpec.Thm.Defs
import all CedarzSpec.Thm.Ops
import all CedarzSpec.Thm.Lits
import all CedarxSpec.Thm.VM.SimFrame
import all CedarzSpec.Exec.VM
import all CedarzSpec.Exec.Term
import all CedarzSpec.Exec.Reduce
import all CedarxSpec.Semantics.ProgSem
import all CedarxSpec.Semantics.InstrSem
import all CedarxSpec.Exec.Load

namespace Cedarz.Thm

open Cedar.Spec Cedar.Data
open Cedarx Cedarx.Packed Cedarx.InstrSem Cedarx.ProgSem
open Cedarz

variable {σ : Nat → Value} {es : Entities}

/-! ### Successors and guards -/

/-- A successor whose guard holds. -/
@[expose] public def SuccHolds (σ : Nat → Value) (es : Entities) : Succ → Prop
  | .next s => Holds σ es s
  | .leaf l => l.Holds σ es
  | .drop => False

/-- `t` has the `rest` of `s` and at least its facts. -/
public def Extends (s t : SState) : Prop := t.rest = s.rest ∧ ∀ f ∈ s.facts, f ∈ t.facts

public def Ext (s : SState) : Succ → Prop
  | .next s' => Extends s s'
  | .leaf l => ∃ s', Extends s s' ∧ l.guard = s'.guard
  | .drop => True

theorem Extends.refl (s : SState) : Extends s s := ⟨rfl, fun _ h => h⟩

theorem Extends.trans {s t u : SState} (h₁ : Extends s t) (h₂ : Extends t u) : Extends s u :=
  ⟨h₂.1.trans h₁.1, fun f hf => h₂.2 f (h₁.2 f hf)⟩

theorem Extends.holds {s t : SState} (h : Extends s t) (hh : Holds σ es t) : Holds σ es s :=
  ⟨fun f hf => hh.1 f (h.2 f hf), h.1 ▸ hh.2⟩

theorem Ext.trans {s t : SState} {r : Succ} (h₁ : Extends s t) (h₂ : Ext t r) : Ext s r := by
  cases r with
  | next s' => exact h₁.trans h₂
  | leaf l => obtain ⟨s', h, hg⟩ := h₂; exact ⟨s', h₁.trans h, hg⟩
  | drop => trivial

theorem Ext.holds {s : SState} {r : Succ} (h : Ext s r) (hh : SuccHolds σ es r) : Holds σ es s := by
  cases r with
  | next s' => exact Extends.holds h hh
  | leaf l =>
    obtain ⟨s', h, hg⟩ := h
    exact Extends.holds h ((guard_holds s').mp (hg ▸ hh))
  | drop => exact hh.elim

/-- With the facts `fs` instead. -/
theorem extends_facts (s : SState) {fs : List (Term × Bool)} (h : ∀ f ∈ s.facts, f ∈ fs) :
    Extends s { s with facts := fs } := ⟨rfl, h⟩

/-! ### Steps -/

public structure StepOK (σ : Nat → Value) (es : Entities) (R : PStep) (rs : List Succ) : Prop where
  sound_next : ∀ s', .next s' ∈ rs → Holds σ es s' → ∃ cs', R = .next cs' ∧ Rep σ es s' cs'
  sound_leaf : ∀ l, .leaf l ∈ rs → l.Holds σ es → R = .halt (l.evalOut σ es)
  complete : ∃ r ∈ rs, SuccHolds σ es r

theorem StepOK.append_left {R : PStep} {rs₁ rs₂ : List Succ} (h : StepOK σ es R rs₁)
    (h₂ : ∀ r ∈ rs₂, ¬ SuccHolds σ es r) : StepOK σ es R (rs₁ ++ rs₂) := by
  refine ⟨fun s' hm hh => ?_, fun l hm hh => ?_, ?_⟩
  · rcases List.mem_append.mp hm with hm | hm
    · exact h.sound_next s' hm hh
    · exact absurd hh (h₂ _ hm)
  · rcases List.mem_append.mp hm with hm | hm
    · exact h.sound_leaf l hm hh
    · exact absurd hh (h₂ _ hm)
  · obtain ⟨r, hr, hh⟩ := h.complete
    exact ⟨r, List.mem_append_left _ hr, hh⟩

theorem StepOK.append_right {R : PStep} {rs₁ rs₂ : List Succ} (h : StepOK σ es R rs₂)
    (h₁ : ∀ r ∈ rs₁, ¬ SuccHolds σ es r) : StepOK σ es R (rs₁ ++ rs₂) := by
  refine ⟨fun s' hm hh => ?_, fun l hm hh => ?_, ?_⟩
  · rcases List.mem_append.mp hm with hm | hm
    · exact absurd hh (h₁ _ hm)
    · exact h.sound_next s' hm hh
  · rcases List.mem_append.mp hm with hm | hm
    · exact absurd hh (h₁ _ hm)
    · exact h.sound_leaf l hm hh
  · obtain ⟨r, hr, hh⟩ := h.complete
    exact ⟨r, List.mem_append_right _ hr, hh⟩

/-- A single successor state. -/
theorem stepOK_next {s' : SState} {cs' : PState} (hh : Holds σ es s') (hr : Rep σ es s' cs') :
    StepOK σ es (.next cs') [.next s'] := by
  refine ⟨fun x hx _ => ?_, fun l hl _ => by simp at hl, ⟨_, List.mem_singleton_self _, hh⟩⟩
  simp only [List.mem_singleton, Succ.next.injEq] at hx
  subst hx; exact ⟨cs', rfl, hr⟩

/-- `Rep` does not read the guard. -/
theorem rep_facts {s : SState} {cs : PState} (h : Rep σ es s cs) (fs : List (Term × Bool)) :
    Rep σ es { s with facts := fs } cs := ⟨h.pc, h.stack, h.stackWF, h.res, h.hnd, h.err, h.erased⟩

theorem stack_erased {s : SState} {cs : PState} (hr : Rep σ es s cs) :
    ∀ x ∈ s.stack, Erased (x.eval σ es) :=
  fun x hx => hr.erased _ (by rw [hr.stack]; exact List.mem_map_of_mem hx)

theorem push_ok {s : SState} {cs : PState} (hh : Holds σ es s) (hr : Rep σ es s cs)
    {rest : List Term} (hwf : ∀ t ∈ rest, WF σ es t) (hre : ∀ x ∈ rest, Erased (x.eval σ es))
    {t : Term} (ht : WF σ es t) (hte : Erased (t.eval σ es)) :
    StepOK σ es (.next { cs with pc := cs.pc + 1, stack := t.eval σ es :: rest.map (·.eval σ es) })
      [push s rest t] := by
  apply stepOK_next (s' := { s with pc := s.pc + 1, stack := norm s.facts t :: rest }) hh
  refine ⟨by simp [hr.pc], ?_, ?_, hr.res, hr.hnd, hr.err, ?_⟩
  · simp [eval_norm hh.1]
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact wf_norm _ ht
    · exact hwf x hx
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hte
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact hre x hx

theorem raise_ok {s : SState} {cs : PState} (hh : Holds σ es s) (hr : Rep σ es s cs) (e : Error)
    (hnf : ProgSem.raise cs e ≠ .halt .fault) :
    StepOK σ es (ProgSem.raise cs e) [raise s e] := by
  have hlen : cs.stack.length = s.stack.length := by rw [hr.stack, List.length_map]
  unfold raise
  unfold ProgSem.raise at hnf ⊢
  rw [hr.hnd] at hnf ⊢
  cases hs : s.hnd with
  | some p =>
    obtain ⟨t, h⟩ := p
    simp only [hs] at hnf ⊢
    rw [hlen] at hnf ⊢
    by_cases hle : h ≤ s.stack.length
    · simp only [hle, ite_true]
      refine stepOK_next hh ⟨rfl, ?_, ?_, hr.res, rfl, ?_, ?_⟩
      · simp only [hr.stack, List.map_drop, List.length_map]
      · intro x hx; exact hr.stackWF x (List.mem_of_mem_drop hx)
      · simp [status, Term.int, Term.eval, slotV]
      · intro v hv; exact hr.erased v (List.mem_of_mem_drop hv)
    · simp [hle] at hnf
  | none =>
    simp only
    refine ⟨fun x hx _ => by simp at hx, fun l hl hhl => ?_, ⟨_, List.mem_singleton_self _, ?_⟩⟩
    · simp only [List.mem_singleton, Succ.leaf.injEq] at hl
      subst hl; rfl
    · exact (guard_holds s).mpr hh

/-- A fork on `c`, whose value on the concrete input is the boolean `b₀`. The
    continuation `k` must give successors that extend its state, and give the
    right steps on the state with the true facts. -/
theorem branch_ok {s : SState} {c : Term} {b₀ : Bool} {k : SState → Bool → List Succ} {R : PStep}
    (hh : Holds σ es s) (hc : c.eval σ es = .prim (.bool b₀))
    (hext : ∀ s' b, ∀ r ∈ k s' b, Ext s' r)
    (hok : ∀ fs : List (Term × Bool), FactsHold σ es fs → (∀ f ∈ s.facts, f ∈ fs) →
      StepOK σ es R (k { s with facts := fs } b₀)) :
    StepOK σ es R (branch s c k) := by
  have hn : (norm s.facts c).eval σ es = .prim (.bool b₀) := by rw [eval_norm hh.1, hc]
  unfold branch
  split
  next b hb =>
    rw [hb] at hn
    simp only [Term.eval, Value.prim.injEq, Prim.bool.injEq] at hn
    subst hn
    exact hok s.facts hh.1 (fun _ h => h)
  next v h1 h2 =>
    first
    | (rw [h1] at hn; simp only [Term.eval] at hn; subst hn; simp_all)
    | (rw [h2] at hn; simp only [Term.eval] at hn; subst hn; simp_all)
  next c' _ _ =>
    -- the successors of the false side do not hold
    have hfalse : ∀ b, b ≠ b₀ → ∀ r ∈ k { s with facts := (norm s.facts c, b) :: s.facts } b,
        ¬ SuccHolds σ es r := by
      intro b hb r hr hhr
      have := (hext _ _ r hr).holds hhr
      have hf := this.1 _ (List.mem_cons_self ..)
      simp only at hf
      rw [hn] at hf
      simp only [Value.prim.injEq, Prim.bool.injEq] at hf
      exact hb hf.symm
    have htrue : StepOK σ es R (k { s with facts := (norm s.facts c, b₀) :: s.facts } b₀) :=
      hok _ (by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact hn
        · exact hh.1 f hf) (fun f hf => List.mem_cons_of_mem _ hf)
    cases b₀
    · exact htrue.append_right (hfalse true (by decide))
    · exact htrue.append_left (hfalse false (by decide))

theorem branch_ext {s : SState} {c : Term} {k : SState → Bool → List Succ}
    (hext : ∀ s' b, Extends s s' → ∀ r ∈ k s' b, Ext s r) :
    ∀ r ∈ branch s c k, Ext s r := by
  intro r hr
  unfold branch at hr
  split at hr
  · exact hext s _ (Extends.refl s) r hr
  · simp at hr
    subst hr; trivial
  · rcases List.mem_append.mp hr with hr | hr
    · exact hext _ _ (extends_facts s (fun f hf => List.mem_cons_of_mem _ hf)) r hr
    · exact hext _ _ (extends_facts s (fun f hf => List.mem_cons_of_mem _ hf)) r hr

/-! ### Operators -/

/-- The program machine's step after an operator whose result is `r`, with
    `rest` the stack below its operands. -/
public def opRes (cs : PState) (rest : List Value) : Result Value → PStep
  | .ok v => .next { cs with pc := cs.pc + 1, stack := v :: rest }
  | .error .typeError => .halt .fault
  | .error e => ProgSem.raise cs e

/-! ### Successors extend their state -/

theorem push_ext (s : SState) (rest : List Term) (t : Term) : Ext s (push s rest t) :=
  ⟨rfl, fun _ h => h⟩

theorem raise_ext (s : SState) (e : Error) : Ext s (raise s e) := by
  unfold raise; split
  · split
    · exact ⟨rfl, fun _ h => h⟩
    · trivial
  · exact ⟨s, Extends.refl _, rfl⟩

theorem finishOp_go_ext' (rest : List Term) (t : Term) :
    ∀ (errs : List (Term × Error)) (s : SState), ∀ r ∈ finishGo rest t s errs, Ext s r
  | [], s, r, hr => by
    simp only [finishGo, List.mem_singleton] at hr; subst hr; exact push_ext s rest t
  | (c, e) :: more, s, r, hr => by
    simp only [finishGo] at hr
    refine branch_ext (fun s' b hs' r hr => ?_) r hr
    split at hr
    · simp only [List.mem_singleton] at hr; subst hr; exact Ext.trans hs' (raise_ext s' e)
    · exact Ext.trans hs' (finishOp_go_ext' rest t more s' r hr)

theorem finishOp_go_ok {cs : PState} {rest : List Term} {t : Term} {r : Result Value}
    (hwf : ∀ x ∈ rest, WF σ es x) (hre : ∀ x ∈ rest, Erased (x.eval σ es))
    (hrE : ∀ v, r = .ok v → Erased v) (hnt : r ≠ .error .typeError) :
    ∀ (errs : List (Term × Error)) (s : SState), Holds σ es s → Rep σ es s cs →
      SplitOK σ es t r errs →
      opRes cs (rest.map (·.eval σ es)) r ≠ .halt .fault →
      StepOK σ es (opRes cs (rest.map (·.eval σ es)) r) (finishGo rest t s errs)
  | [], s, hh, hr, ⟨hok, hwt⟩, _ => by
    subst hok
    exact push_ok hh hr hwf hre hwt (hrE _ rfl)
  | (c, e) :: more, s, hh, hr, hsplit, hnf => by
    simp only [finishGo]
    rcases hsplit with ⟨hc, rfl⟩ | ⟨hc, hmore⟩
    · apply branch_ok hh hc
      · intro s' b r hr'
        split at hr'
        · simp only [List.mem_singleton] at hr'; subst hr'
          unfold raise; split
          · split
            · exact ⟨rfl, fun _ h => h⟩
            · trivial
          · exact ⟨s', Extends.refl _, rfl⟩
        · exact Ext.trans (Extends.refl _) (finishOp_go_ext' rest t more s' r hr')
      · intro fs hfs hsub
        simp only [ite_true]
        have : opRes cs (rest.map (·.eval σ es)) (.error e) = ProgSem.raise cs e := by
          cases e <;> simp_all [opRes]
        rw [this] at hnf ⊢
        exact raise_ok (s := { s with facts := fs }) ⟨hfs, hh.2⟩ (rep_facts hr fs) e hnf
    · apply branch_ok hh hc
      · intro s' b r hr'
        split at hr'
        · simp only [List.mem_singleton] at hr'; subst hr'
          unfold raise; split
          · split
            · exact ⟨rfl, fun _ h => h⟩
            · trivial
          · exact ⟨s', Extends.refl _, rfl⟩
        · exact Ext.trans (Extends.refl _) (finishOp_go_ext' rest t more s' r hr')
      · intro fs hfs hsub
        simp only [Bool.false_eq_true, ite_false]
        exact finishOp_go_ok hwf hre hrE hnt more _ ⟨hfs, hh.2⟩ (rep_facts hr fs) hmore hnf

theorem finishOp_ext (s : SState) (rest : List Term) (R : OpRes) :
    ∀ r ∈ finishOp s rest R, Ext s r := by
  intro r hr
  cases R with
  | val t => simp only [finishOp, List.mem_singleton] at hr; subst hr; exact push_ext s rest t
  | err e => simp only [finishOp, List.mem_singleton] at hr; subst hr; exact raise_ext s e
  | fault => simp only [finishOp, List.mem_singleton] at hr; subst hr; trivial
  | split t errs => exact finishOp_go_ext' rest t errs s r hr

theorem opN_ext (ctx : Ctx) (s : SState) (o : Op) (n : Nat) : ∀ r ∈ opN ctx s o n, Ext s r := by
  intro r hr
  unfold opN at hr
  split at hr
  · exact finishOp_ext s _ _ r hr
  · simp only [List.mem_singleton] at hr; subst hr; trivial

theorem jumpIf_ext (s : SState) (w : Bool) (t : Nat) : ∀ r ∈ jumpIf s w t, Ext s r := by
  intro r hr
  unfold jumpIf at hr
  split at hr
  next c rest _ =>
    refine Ext.trans (t := { s with stack := rest }) ⟨rfl, fun _ h => h⟩
      (branch_ext (fun s' b hs' r hr => ?_) r hr)
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨hs'.1, hs'.2⟩
  next => simp only [List.mem_singleton] at hr; subst hr; trivial

theorem setSlot_ext (s : SState) (k : Nat) (v : Term) (rest : List Term) :
    Ext s (setSlot s k v rest) := by
  unfold setSlot; split
  · exact ⟨rfl, fun _ h => h⟩
  · trivial

theorem actJump_ext (arena : Arena) (a : Term) :
    ∀ (s : SState) (tbl : List (Ref × Nat)) (d : Nat), ∀ r ∈ actJump arena a s tbl d, Ext s r
  | s, [], d, r, hr => by
    simp only [actJump, List.mem_singleton] at hr; subst hr; exact ⟨rfl, fun _ h => h⟩
  | s, (rf, t) :: tbl, d, r, hr => by
    simp only [actJump] at hr
    split at hr
    · refine branch_ext (fun s' b hs' r hr => ?_) r hr
      split at hr
      · simp only [List.mem_singleton] at hr; subst hr; exact ⟨hs'.1, hs'.2⟩
      · exact Ext.trans hs' (actJump_ext arena a s' tbl d r hr)
    · simp only [List.mem_singleton] at hr; subst hr; trivial

theorem stepI_ext (ctx : Ctx) (s : SState) (i : PInstr) : ∀ r ∈ stepI ctx s i, Ext s r := by
  intro r hr
  cases i <;> (try simp only [stepI] at hr)
  all_goals first
    | exact actJump_ext _ _ s _ _ r hr
    | exact opN_ext ctx s _ _ r hr
    | exact jumpIf_ext s _ _ r hr
    | ((repeat' split at hr) <;> simp only [List.mem_singleton] at hr <;> subst hr <;>
        first
          | exact push_ext _ _ _
          | exact raise_ext _ _
          | exact setSlot_ext _ _ _ _
          | exact ⟨rfl, fun _ h => h⟩
          | trivial
          | exact ⟨_, Extends.refl _, rfl⟩)

theorem step_ext (ctx : Ctx) (s : SState) : ∀ r ∈ step ctx s, Ext s r := by
  intro r hr
  unfold step at hr
  split at hr
  · exact stepI_ext ctx s _ r hr
  · simp only [List.mem_singleton] at hr; subst hr; trivial

public theorem step_holds_next {ctx : Ctx} {s s' : SState} (h : .next s' ∈ step ctx s)
    (hh : Holds σ es s') : Holds σ es s :=
  (step_ext ctx s _ h).holds (r := .next s') hh

public theorem step_holds_leaf {ctx : Ctx} {s : SState} {l : Leaf} (h : .leaf l ∈ step ctx s)
    (hh : l.Holds σ es) : Holds σ es s :=
  (step_ext ctx s _ h).holds (r := .leaf l) hh

/-! ### One step -/

/-! ### Operators on the stack -/

theorem popN_map (n : Nat) (ts : List Term) :
    InstrSem.popN n (ts.map (·.eval σ es)) =
      (Cedarz.popN n ts).map fun p => (p.1.map (·.eval σ es), p.2.map (·.eval σ es)) := by
  unfold InstrSem.popN Cedarz.popN
  simp only [List.length_map]
  split <;> simp [List.map_reverse, List.map_take, List.map_drop]

theorem popN_mem {n : Nat} {l ts rest : List Term} (h : Cedarz.popN n l = some (ts, rest)) :
    (∀ x ∈ ts, x ∈ l) ∧ (∀ x ∈ rest, x ∈ l) := by
  unfold Cedarz.popN at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => List.mem_of_mem_take (List.mem_reverse.mp hx),
      fun x hx => List.mem_of_mem_drop hx⟩
  · simp at h

theorem lift_finish' (cs : PState) (st : State) (h : st.pc = cs.pc) (rest : List Value)
    (r : Result Value) : lift cs (finish st rest r) = opRes cs rest (r.map erase) := by
  obtain ⟨pc, stk⟩ := st
  simp only at h; subst h
  cases r with
  | ok v => rfl
  | error e => cases e <;> rfl

theorem finishOp_ok {s : SState} {cs : PState} (hh : Holds σ es s) (hr : Rep σ es s cs)
    {rest : List Term} (hwf : ∀ x ∈ rest, WF σ es x) (hre : ∀ x ∈ rest, Erased (x.eval σ es))
    {R : OpRes} {r : Result Value} (hrE : ∀ v, r = .ok v → Erased v)
    (hok : OpOK σ es R r) (hnf : opRes cs (rest.map (·.eval σ es)) r ≠ .halt .fault) :
    StepOK σ es (opRes cs (rest.map (·.eval σ es)) r) (finishOp s rest R) := by
  have hnt : r ≠ .error .typeError := by rintro rfl; exact hnf rfl
  have hok := hok hnt
  cases R with
  | val t => obtain ⟨rfl, hwt⟩ := hok; exact push_ok hh hr hwf hre hwt (hrE _ rfl)
  | err e =>
    simp only at hok; subst hok
    have : opRes cs (rest.map (·.eval σ es)) (.error e) = ProgSem.raise cs e := by
      cases e <;> simp_all [opRes]
    rw [this] at hnf ⊢; exact raise_ok hh hr e hnf
  | fault => exact hok.elim
  | split t errs => exact finishOp_go_ok hwf hre hrE hnt errs s hh hr hok hnf

/-- An operator on the top `n` cells, against the program machine's step on
    the top `n` values. -/
theorem opN_ok {ctx : Ctx} (hst : StoreOK σ es ctx.store) {s : SState} {cs : PState}
    (hh : Holds σ es s) (hr : Rep σ es s cs) (o : Op) (n : Nat) {R : PStep}
    (hR : R = match InstrSem.popN n cs.stack with
      | some (vs, rest) => opRes cs rest (evalOp es o vs)
      | none => .halt .fault)
    (hnf : R ≠ .halt .fault) : StepOK σ es R (opN ctx s o n) := by
  subst hR
  unfold opN
  rw [hr.stack, popN_map] at hnf ⊢
  cases hp : Cedarz.popN n s.stack with
  | none => simp [hp] at hnf
  | some p =>
    obtain ⟨ts, rest⟩ := p
    simp only [hp, Option.map_some] at hnf ⊢
    obtain ⟨hts, hrest⟩ := popN_mem hp
    have hok := symOp_ok hst o (ts.map (norm s.facts)) (fun t ht => by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      exact wf_norm _ (hr.stackWF t' (hts t' ht'))) (fun t ht => by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      rw [eval_norm hh.1]; exact stack_erased hr t' (hts t' ht'))
    have heq : (ts.map (norm s.facts)).map (·.eval σ es) = ts.map (·.eval σ es) := by
      simp [eval_norm hh.1]
    rw [heq] at hok
    exact finishOp_ok hh hr (fun x hx => hr.stackWF x (hrest x hx))
      (fun x hx => stack_erased hr x (hrest x hx)) (fun v hv => evalOp_erased hv) hok hnf

theorem push_lit_ok {s : SState} {cs : PState} (hh : Holds σ es s) (hr : Rep σ es s cs) (v : Value)
    (hv : Erased v) :
    StepOK σ es (.next { pc := cs.pc + 1, stack := v :: cs.stack, res := cs.res, hnd := cs.hnd,
                         err := cs.err }) [push s s.stack (.lit v)] := by
  have := push_ok hh hr hr.stackWF (stack_erased hr) (wf_lit v) hv
  simpa [Term.eval, ← hr.stack] using this

theorem toSlot_slotV (k : UInt8) : toSlot (slotV k) = k := by
  have hk := k.toNat_lt
  simp only [toSlot, slotV, Int64.toInt_ofInt]
  have h1 : ((k.toNat : Int)).bmod Int64.size = k.toNat := by
    apply Int.bmod_eq_of_le <;> simp [Int64.size] <;> omega
  rw [h1]
  simp [UInt8.ofNat_toNat]

theorem res_eval {res : Array Term} {cres : Array UInt8}
    (h : res.toList.map (·.eval σ es) = cres.toList.map slotV) :
    res.map (fun t => toSlot (t.eval σ es)) = cres := by
  apply Array.ext'
  have hf : (fun t : Term => toSlot (t.eval σ es)) = toSlot ∘ (fun t : Term => t.eval σ es) := rfl
  rw [Array.toList_map, hf, ← List.map_map, h, List.map_map]
  conv => rhs; rw [← List.map_id cres.toList]
  congr 1; funext k; exact toSlot_slotV k

theorem res_size {res : Array Term} {cres : Array UInt8}
    (h : res.toList.map (·.eval σ es) = cres.toList.map slotV) : res.size = cres.size := by
  have := congrArg List.length h
  simpa using this

theorem res_set {res : Array Term} {cres : Array UInt8}
    (h : res.toList.map (·.eval σ es) = cres.toList.map slotV) (k : Nat) {t : Term} {x : UInt8}
    (hx : t.eval σ es = slotV x) :
    (res.set! k t).toList.map (·.eval σ es) = (cres.set! k x).toList.map slotV := by
  simp only [Array.toList_set!, List.map_set, h, hx]

/-! ### Records -/

public theorem keepFirst_length' : ∀ (seen ks : List String), (keepFirst seen ks).length = ks.length
  | _, [] => rfl
  | seen, k :: ks => by
    simp only [keepFirst]
    split <;> simp [keepFirst_length']

/-- The bindings `keepFirst` keeps are found as in the whole list, except
    those of keys already seen. -/
public theorem find_keepFirst {β : Type} (k : String) :
    ∀ (seen ks : List String) (vs : List β), ks.length = vs.length →
      (((keepFirst seen ks).zip vs).filterMap (fun p => p.1.map (·, p.2))).find? (·.1 == k) =
        if seen.contains k then none else (ks.zip vs).find? (·.1 == k)
  | seen, [], [], _ => by simp [keepFirst]
  | _, [], _ :: _, h | _, _ :: _, [], h => by simp at h
  | seen, k₀ :: ks, v₀ :: vs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [keepFirst]
    by_cases hs : seen.contains k₀ = true
    · simp only [hs, ite_true, List.zip_cons_cons, List.filterMap_cons, Option.map_none]
      rw [find_keepFirst k seen ks vs h]
      have hm : k₀ ∈ seen := by simpa using hs
      by_cases hk : k₀ = k
      · subst hk; simp [hm]
      · have hb : (k₀ == k) = false := by simpa using hk
        simp [hb]
    · simp only [hs, Bool.false_eq_true, ite_false, List.zip_cons_cons, List.filterMap_cons,
        Option.map_some, List.find?_cons]
      rw [find_keepFirst k (k₀ :: seen) ks vs h]
      by_cases hk : k₀ = k
      · subst hk; simp_all
      · have hb : (k₀ == k) = false := by simpa using hk
        simp [hb, List.contains_cons, Ne.symm hk]

/-- A record literal with its repeated keys dropped, as `keepFirst` drops them,
    is the same record. -/
public theorem make_keepFirst {ks : List String} {vs : List Value} (h : ks.length = vs.length) :
    Map.make (ks.zip vs) =
      Map.make (((keepFirst [] ks).zip vs).filterMap (fun p => p.1.map (·, p.2))) := by
  apply Map.find?_ext (Map.make_wf _) (Map.make_wf _)
  intro k
  rw [Map.make_find?_eq_list_find?, Map.make_find?_eq_list_find?, find_keepFirst k [] ks vs h]
  simp

theorem zip_map_fst_snd {α β γ : Type} (f : β → γ) :
    ∀ (l : List (α × β)), (l.map (·.1)).zip ((l.map (·.2)).map f) = l.map fun p => (p.1, f p.2)
  | [] => rfl
  | p :: l => by
    have ih := zip_map_fst_snd f l
    simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq]
    exact ⟨trivial, ih⟩

theorem evalFields_eq : ∀ (fs : List (String × Term)),
    Term.evalFields σ es fs = fs.map fun p => (p.1, p.2.eval σ es)
  | [] => rfl
  | (k, t) :: fs => by simp [Term.evalFields, evalFields_eq fs]

theorem wfFields_of : ∀ {fs : List (String × Term)}, (∀ p ∈ fs, WF σ es p.2) → WFFields σ es fs
  | [], _ => by simp [WFFields]
  | (k, t) :: fs, h => by
    simp only [WFFields]
    exact ⟨h (k, t) (List.mem_cons_self ..), wfFields_of fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

/-- `jmpact`: the symbolic VM forks on the comparisons the concrete one makes
    and reaches its target. -/
theorem actJump_ok {arena : Arena} {lits : Array Lit} {refs : Array Ref}
    (hl : Cedarx.Simulate.LitsRel arena lits refs) {A : Term} {a : EntityUID}
    (hA : A.eval σ es = .prim (.entityUID a)) (hwA : WF σ es A) {cs : PState} :
    ∀ (tbl : List (Nat × Nat)) (d : Nat) (s : SState), Holds σ es s → Rep σ es s cs →
      ∀ t, actTarget lits a tbl d = some t →
        StepOK σ es (.next { cs with pc := t })
          (actJump arena A s (tbl.map fun (l, t) => (refs[l]!, t)) d)
  | [], d, s, hh, hr, t, ht => by
    simp only [actTarget, Option.some.injEq] at ht; subst ht
    exact stepOK_next (s' := { s with pc := d }) hh
      ⟨rfl, hr.stack, hr.stackWF, hr.res, hr.hnd, hr.err, hr.erased⟩
  | (l, t') :: tbl, d, s, hh, hr, t, ht => by
    simp only [actTarget] at ht
    split at ht
    next u hlu =>
      have hlit := litOfRef_ok hl hlu
      simp only [litTag, Cedarx.Simulate.litValue] at hlit
      simp only [List.map_cons, actJump, hlit]
      have hc : (eqT A (.lit (.prim (.entityUID u)))).eval σ es =
          .prim (.bool (Value.prim (.entityUID a) == Value.prim (.entityUID u))) := by
        rw [eqT_eval hwA (wf_lit _), hA]; rfl
      apply branch_ok hh hc
      · intro s' b r hr'
        split at hr'
        · simp only [List.mem_singleton] at hr'; subst hr'; exact ⟨rfl, fun _ h => h⟩
        · exact actJump_ext arena A s' _ d r hr'
      · intro fs hfs _
        by_cases hu : u = a
        · subst hu
          simp only [ite_true, Option.some.injEq] at ht; subst ht
          simp only [beq_self_eq_true, ite_true]
          exact stepOK_next (s' := { s with facts := fs, pc := t' }) ⟨hfs, hh.2⟩
            ⟨rfl, hr.stack, hr.stackWF, hr.res, hr.hnd, hr.err, hr.erased⟩
        · simp only [hu, ite_false] at ht
          have hne : (Value.prim (.entityUID a) == Value.prim (.entityUID u)) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq, Value.prim.injEq, Prim.entityUID.injEq]
            exact fun h => hu h.symm
          simp only [hne, Bool.false_eq_true, ite_false]
          exact actJump_ok hl hA hwA tbl d { s with facts := fs } ⟨hfs, hh.2⟩ (rep_facts hr fs) t ht
    next => simp at ht

/-- One instruction of an assembled program. -/
theorem instr_ok {c : CompiledProg} {req : Request} {ctx : Ctx}
    (hctx : CtxOK σ c req es ctx) {s : SState} (hh : Holds σ es s) {cs : PState}
    (hr : Rep σ es s cs) (i : Instr)
    (hnf : pstepI (Env.ofProg c req es) cs i ≠ .halt .fault) :
    StepOK σ es (pstepI (Env.ofProg c req es) cs i) (stepI ctx s (toPInstr (seedLits c.lits).2 i)) := by
  have hst := hctx.cons.store
  cases i
  case not | neg | isEmpty | like | eq | less | lessEq | add | sub | mul | mem | contains
    | containsAll | containsAny | hasTag | getTag | getAttr | hasAttr =>
    refine opN_ok hst hh hr _ _ ?_ hnf
    rw [pstepI_core rfl]
    simp only [exec1, InstrSem.unary, InstrSem.binary]
    rcases hs : cs.stack with _ | ⟨v₂, _ | ⟨v₁, rest⟩⟩ <;>
      (try simp only [lift_finish']) <;> simp [InstrSem.popN, lift, evalOp, Env.ofProg]
  case ext op =>
    have hconc : pstepI (Env.ofProg c req es) cs (.ext op) =
        match InstrSem.popN (extArity op) cs.stack with
        | some (vs, rest) => opRes cs rest (evalOp es (.ext op) vs)
        | none => .halt .fault := by
      rw [pstepI_core rfl]; simp only [exec1]
      cases InstrSem.popN (extArity op) cs.stack with
      | none => simp [lift]
      | some p => simp only [lift_finish']; simp [evalOp]
    cases op <;> exact opN_ok hst hh hr _ _ hconc hnf
  case pushBool b =>
    have : pstepI (Env.ofProg c req es) cs (.pushBool b) =
        .next { cs with pc := cs.pc + 1,
                        stack := (Term.bool b).eval σ es :: s.stack.map (·.eval σ es) } := by
      rw [pstepI_core rfl]; simp [exec1, InstrSem.push, lift, hr.stack]
    rw [this]; exact push_ok hh hr hr.stackWF (stack_erased hr) (wf_bool b) (erased_prim _)
  case pushInt i =>
    have : pstepI (Env.ofProg c req es) cs (.pushInt i) =
        .next { cs with pc := cs.pc + 1,
                        stack := (Term.lit (.prim (.int i))).eval σ es :: s.stack.map (·.eval σ es) } := by
      rw [pstepI_core rfl]; simp [exec1, InstrSem.push, lift, hr.stack, Term.eval]
    rw [this]; exact push_ok hh hr hr.stackWF (stack_erased hr) (wf_lit _) (erased_prim _)
  case pushNum k i =>
    have : pstepI (Env.ofProg c req es) cs (.pushNum k i) =
        .next { cs with pc := cs.pc + 1,
                        stack := (Term.lit (k.value i)).eval σ es :: s.stack.map (·.eval σ es) } := by
      rw [pstepI_core rfl]; simp [exec1, InstrSem.push, lift, hr.stack, Term.eval]
    simp only [toPInstr, stepI, numLit_tag]
    rw [this]
    exact push_ok hh hr hr.stackWF (stack_erased hr) (wf_lit _) (by cases k <;> exact erased_ext _)
  case loadVar v =>
    have : pstepI (Env.ofProg c req es) cs (.loadVar v) =
        .next { cs with pc := cs.pc + 1,
                        stack := (ctx.req.var v).eval σ es :: s.stack.map (·.eval σ es) } := by
      rw [pstepI_core rfl, hctx.cons.req v]; simp [exec1, InstrSem.push, lift, hr.stack, Env.ofProg]
    rw [this]
    refine push_ok hh hr hr.stackWF (stack_erased hr) (hctx.cons.reqWF v) ?_
    rw [hctx.cons.req v]
    cases v <;> first | exact erased_prim _ | exact erased_erase _
  case jmp t =>
    have : pstepI (Env.ofProg c req es) cs (.jmp t) = .next { cs with pc := t } := by
      rw [pstepI_core rfl]; simp [exec1, lift]
    rw [this]
    exact stepOK_next (s' := { s with pc := t }) hh ⟨rfl, hr.stack, hr.stackWF, hr.res, hr.hnd, hr.err, hr.erased⟩
  case raise e =>
    have : pstepI (Env.ofProg c req es) cs (.raise e) = ProgSem.raise cs e := by
      rw [pstepI_core rfl]; simp [exec1, lift]
    rw [this] at hnf ⊢; exact raise_ok hh hr e hnf
  case ret =>
    rw [pstepI_core rfl] at hnf ⊢
    simp only [toPInstr, stepI]
    rw [hr.stack] at hnf ⊢
    cases hs : s.stack with
    | nil => simp [hs, exec1, lift] at hnf
    | cons t rest =>
      simp only [List.map_cons, exec1, lift]
      refine ⟨fun x hx => by simp at hx, fun l hl hhl => ?_, ⟨_, List.mem_singleton_self _, ?_⟩⟩
      · simp only [List.mem_singleton, Succ.leaf.injEq] at hl; subst hl; rfl
      · exact (guard_holds s).mpr hh
  case dup k =>
    rw [pstepI_core rfl] at hnf ⊢
    simp only [toPInstr, stepI]
    rw [hr.stack] at hnf ⊢
    cases hk : s.stack[k]? with
    | none => simp [exec1, hk, lift] at hnf
    | some t =>
      have hmem : t ∈ s.stack := List.mem_of_getElem? hk
      have : lift cs (exec1 (Env.ofProg c req es) ⟨cs.pc, s.stack.map (·.eval σ es)⟩ (.dup k)) =
          .next { cs with pc := cs.pc + 1, stack := t.eval σ es :: s.stack.map (·.eval σ es) } := by
        simp [exec1, hk, InstrSem.push, lift]
      rw [this]; exact push_ok hh hr hr.stackWF (stack_erased hr) (hr.stackWF t hmem) (stack_erased hr t hmem)
  case nip =>
    rw [pstepI_core rfl] at hnf ⊢
    simp only [toPInstr, stepI]
    rw [hr.stack] at hnf ⊢
    match hs : s.stack with
    | [] => simp [hs, exec1, lift] at hnf
    | [_] => simp [hs, exec1, lift] at hnf
    | t :: _ :: rest =>
      simp only [List.map_cons, exec1, lift]
      refine stepOK_next (s' := { s with pc := s.pc + 1, stack := t :: rest }) hh
        ⟨by simp [hr.pc], by simp, ?_, hr.res, hr.hnd, hr.err, ?_⟩
      · intro x hx; apply hr.stackWF; rw [hs]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
      · intro v hv
        simp only [List.map_cons, List.mem_cons] at hv
        apply hr.erased; rw [hr.stack, hs]
        rcases hv with rfl | hv
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)
  case tryBeg t =>
    simp only [toPInstr, stepI, pstepI] at hnf ⊢
    rw [hr.hnd] at hnf ⊢
    cases hs : s.hnd with
    | some _ => simp [hs] at hnf
    | none =>
      simp only
      refine stepOK_next (s' := { s with pc := s.pc + 1, hnd := some (t, s.stack.length) }) hh
        ⟨by simp [hr.pc], hr.stack, hr.stackWF, hr.res, by simp [hr.stack], hr.err, hr.erased⟩
  case tryEnd =>
    simp only [toPInstr, stepI, pstepI]
    exact stepOK_next (s' := { s with pc := s.pc + 1, hnd := none }) hh
      ⟨by simp [hr.pc], hr.stack, hr.stackWF, hr.res, rfl, hr.err, hr.erased⟩
  case pick d =>
    simp only [toPInstr, stepI, pstepI] at hnf ⊢
    rw [hr.stack] at hnf ⊢
    cases hk : s.stack.reverse[d]? with
    | none => simp [← List.map_reverse, hk] at hnf
    | some t =>
      have hmem : t ∈ s.stack := List.mem_reverse.mp (List.mem_of_getElem? hk)
      simp only [← List.map_reverse, List.getElem?_map, hk, Option.map_some]
      exact push_ok hh hr hr.stackWF (stack_erased hr) (hr.stackWF t hmem) (stack_erased hr t hmem)
  case halt =>
    simp only [toPInstr, stepI, pstepI]
    refine ⟨fun x hx => by simp at hx, fun l hl hhl => ?_, ⟨_, List.mem_singleton_self _, ?_⟩⟩
    · simp only [List.mem_singleton, Succ.leaf.injEq] at hl; subst hl
      simp only [Leaf.evalOut, res_eval hr.res]
    · exact (guard_holds s).mpr hh
  case setErr k =>
    simp only [toPInstr, stepI, pstepI] at hnf ⊢
    unfold setSlot
    rw [← res_size hr.res] at hnf ⊢
    by_cases hk : k < s.res.size
    · simp only [hk, ite_true]
      exact stepOK_next hh
        ⟨by simp [hr.pc], hr.stack, hr.stackWF, res_set hr.res k hr.err, hr.hnd, hr.err, hr.erased⟩
    · simp [hk] at hnf
  case setRes k =>
    simp only [toPInstr, stepI, pstepI] at hnf ⊢
    rw [hr.stack] at hnf
    cases hs : s.stack with
    | nil => simp [hs] at hnf
    | cons c rest =>
      rw [hs] at hnf
      simp only [List.map_cons] at hnf
      obtain ⟨b, hb⟩ : ∃ b, c.eval σ es = .prim (.bool b) := by
        revert hnf; generalize c.eval σ es = v; intro hnf
        match v with
        | .prim (.bool b) => exact ⟨b, rfl⟩
        | .prim (.int _) | .prim (.string _) | .prim (.entityUID _) | .ext _ | .set _ | .record _ =>
          simp at hnf
      rw [hb] at hnf
      simp only at hnf
      rw [hr.stack, hs, List.map_cons, hb]
      simp only
      have hv : (match (norm s.facts c).asBool? with
          | some b => Term.int (if b then 1 else 0)
          | none => Term.ite (norm s.facts c) (Term.int 1) (Term.int 0)).eval σ es =
            slotV (if b then 1 else 0) := by
        have hn : (norm s.facts c).eval σ es = .prim (.bool b) := by rw [eval_norm hh.1, hb]
        split
        next b' hb' =>
          rw [asBool?_eval hb'] at hn
          simp only [Value.prim.injEq, Prim.bool.injEq] at hn; subst hn
          cases b' <;> simp [Term.int, Term.eval, slotV]
        next => cases b <;> simp [Term.eval, hn, Term.int, slotV]
      unfold setSlot
      rw [← res_size hr.res] at hnf ⊢
      by_cases hk : k < s.res.size
      · simp only [hk, ite_true]
        refine stepOK_next hh ⟨by simp [hr.pc], rfl, ?_, res_set hr.res k hv, hr.hnd, hr.err, ?_⟩
        · intro x hx; exact hr.stackWF x (by rw [hs]; exact List.mem_cons_of_mem _ hx)
        · intro v hv; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
          exact stack_erased hr x (by rw [hs]; exact List.mem_cons_of_mem _ hx)
      · simp [hk] at hnf
  case jmpIfFalse t | jmpIfTrue t =>
    rw [pstepI_core rfl] at hnf ⊢
    simp only [toPInstr, stepI, exec1] at hnf ⊢
    unfold Cedarz.jumpIf
    rw [hr.stack] at hnf ⊢
    cases hs : s.stack with
    | nil => simp [hs, InstrSem.jumpIf, lift] at hnf
    | cons c rest =>
      rw [hs] at hnf; simp only [List.map_cons] at hnf ⊢
      obtain ⟨b, hb⟩ : ∃ b, c.eval σ es = .prim (.bool b) := by
        revert hnf; generalize c.eval σ es = v; intro hnf
        match v with
        | .prim (.bool b) => exact ⟨b, rfl⟩
        | .prim (.int _) | .prim (.string _) | .prim (.entityUID _) | .ext _ | .set _ | .record _ =>
          simp [InstrSem.jumpIf, lift] at hnf
      rw [hb]
      apply branch_ok (s := { s with stack := rest }) hh hb
      · intro s' b' r hr'
        simp only [List.mem_singleton] at hr'; subst hr'
        exact ⟨rfl, fun _ h => h⟩
      · intro fs hfs _
        simp only [InstrSem.jumpIf, lift]
        refine stepOK_next ⟨hfs, hh.2⟩ ⟨by simp [hr.pc], rfl, ?_, hr.res, hr.hnd, hr.err, ?_⟩
        · intro x hx; exact hr.stackWF x (by rw [hs]; exact List.mem_cons_of_mem _ hx)
        · intro v hv; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
          exact stack_erased hr x (by rw [hs]; exact List.mem_cons_of_mem _ hx)
  case mkSet n =>
    rw [pstepI_core rfl] at hnf ⊢
    simp only [toPInstr, stepI, exec1] at hnf ⊢
    rw [hr.stack, popN_map] at hnf ⊢
    cases hp : Cedarz.popN n s.stack with
    | none => simp [hp, lift] at hnf
    | some p =>
      obtain ⟨ts, rest⟩ := p
      obtain ⟨hts, hrest⟩ := popN_mem hp
      simp only [Option.map_some, lift]
      have hwr : ∀ x ∈ rest, WF σ es x := fun x hx => hr.stackWF x (hrest x hx)
      have her : ∀ x ∈ rest, Erased (x.eval σ es) := fun x hx => stack_erased hr x (hrest x hx)
      have hes : Erased (.set (Set.make (ts.map (·.eval σ es)))) :=
        erased_set_make fun v hv => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact stack_erased hr x (hts x hx)
      cases hl : Term.lits? ts with
      | some vs =>
        simp only
        have := push_ok hh hr hwr her (wf_lit (.set (Set.make vs))) (by rwa [← lits?_eval hl])
        simpa [Term.eval, lits?_eval hl] using this
      | none =>
        simp only
        have := push_ok hh hr hwr her (t := .set ts) (by simp [WF])
          (by simpa [Term.eval, evalList_eq] using hes)
        simpa [Term.eval, evalList_eq] using this
  case pushStr l | pushUid l | pushIp l =>
    have hlits := Cedarx.Simulate.seedLits_lits c.lits hctx.fits
    rw [pstepI_core rfl] at hnf ⊢
    simp only [toPInstr, stepI, exec1, hctx.arena] at hnf ⊢
    cases hl : c.lits[l]? with
    | none => simp [strLit, uidLit, ipLit, hl, InstrSem.pushLit, lift, Env.ofProg] at hnf
    | some lit =>
      cases lit <;>
        simp [strLit, uidLit, ipLit, hl, InstrSem.pushLit, lift, Env.ofProg] at hnf ⊢
      all_goals first
        | (have h := litOfRef_ok hlits hl
           simp only [litTag, Cedarx.Simulate.litValue] at h
           rw [h]
           exact push_lit_ok hh hr _ (by first | exact erased_prim _ | exact erase_ip _))
  case isType ety =>
    refine opN_ok hst hh hr _ _ ?_ hnf
    rw [pstepI_core rfl]
    simp only [exec1, InstrSem.unary]
    rcases hs : cs.stack with _ | ⟨v, rest⟩
    · simp [InstrSem.popN, lift]
    · simp only [lift_finish']
      simp only [InstrSem.popN, List.length_cons, Nat.le_add_left, ite_true, List.take_succ_cons,
        List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.drop_succ_cons,
        List.drop_zero]
      congr 1
      cases v with
      | prim p =>
        cases p with
        | entityUID u =>
          simp only [evalOp, apply₁, Except.map, erase]
          have : (ety == u.ty) = (encName u.ty == encName ety) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, encName_eq_iff]
            exact ⟨fun h => h.symm, fun h => h.symm⟩
          rw [this]
        | _ => rfl
      | _ => rfl
  case jmpAct v tbl d =>
    rw [pstepI_core rfl] at hnf ⊢
    simp only [toPInstr, stepI, exec1, Env.ofProg] at hnf ⊢
    cases hv : varUid req v with
    | none => simp [hv, lift] at hnf
    | some a =>
      cases ht : actTarget c.lits a tbl d with
      | none => simp [hv, ht, lift] at hnf
      | some t =>
        simp only [lift, hctx.arena, hv, ht]
        have hA : (norm s.facts (ctx.req.var v)).eval σ es = .prim (.entityUID a) := by
          rw [eval_norm hh.1, hctx.cons.req v]
          cases v <;> simp_all [varUid, varValue]
        exact actJump_ok (Cedarx.Simulate.seedLits_lits c.lits hctx.fits) hA
          (wf_norm _ (hctx.cons.reqWF v)) tbl d s hh hr t ht
  case hasAttrs a as =>
    rw [pstepI_core rfl] at hnf ⊢
    simp only [toPInstr, stepI, exec1, Env.ofProg] at hnf ⊢
    rw [hr.stack] at hnf ⊢
    cases hs : s.stack with
    | nil => simp [hs, lift] at hnf
    | cons t rest =>
      simp only [hs, List.map_cons] at hnf ⊢
      simp only [lift_finish'] at hnf ⊢
      have hmem : ∀ x ∈ rest, x ∈ s.stack := fun x hx => by rw [hs]; exact List.mem_cons_of_mem _ hx
      have ht := hr.stackWF t (by rw [hs]; exact List.mem_cons_self ..)
      have hnt : hasAttrs.loop ((norm s.facts t).eval σ es) (a :: as) es ≠ .error .typeError := by
        rw [eval_norm hh.1]; intro h; apply hnf
        simp [Cedar.Spec.hasAttrs, h, opRes, Except.map]
      obtain ⟨b, hb, hc⟩ := hasChainT_ok hctx.cons.store (a :: as) _ (wf_norm _ ht) hnt
      rw [eval_norm hh.1] at hb
      have hv : (Cedar.Spec.hasAttrs (t.eval σ es) a as es).map erase = .ok (.prim (.bool b)) := by
        simp [Cedar.Spec.hasAttrs, hb, Except.map, erase]
      rw [hv]
      have := push_ok hh hr (fun x hx => hr.stackWF x (hmem x hx))
        (fun x hx => stack_erased hr x (hmem x hx)) (wf_hasChainT ctx.store _ _)
        (t := hasChainT ctx.store (norm s.facts t) (a :: as)) (by rw [hc]; exact erased_prim _)
      rw [hc] at this
      exact this
  case mkRecord ks =>
    rw [pstepI_core rfl] at hnf ⊢
    simp only [toPInstr, stepI, exec1, keepFirst_length'] at hnf ⊢
    rw [hr.stack, popN_map] at hnf ⊢
    cases hp : Cedarz.popN ks.length s.stack with
    | none => simp [hp, lift] at hnf
    | some p =>
      obtain ⟨ts, rest⟩ := p
      obtain ⟨hts, hrest⟩ := popN_mem hp
      have hlen : ts.length = ks.length := by
        unfold Cedarz.popN at hp; split at hp
        next hle =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
          simp only [List.length_reverse, List.length_take]; omega
        next => simp at hp
      simp only [Option.map_some, lift]
      have hwr : ∀ x ∈ rest, WF σ es x := fun x hx => hr.stackWF x (hrest x hx)
      have her : ∀ x ∈ rest, Erased (x.eval σ es) := fun x hx => stack_erased hr x (hrest x hx)
      -- the kept bindings, evaluated
      have hkept : ∀ (l : List (Option String × Term)),
          (l.filterMap fun p => p.1.map (·, p.2)).map (fun p => (p.1, p.2.eval σ es)) =
            ((l.map fun p => (p.1, p.2.eval σ es)).filterMap fun p => p.1.map (·, p.2)) := by
        intro l; induction l with
        | nil => rfl
        | cons p l ih => obtain ⟨k, x⟩ := p; cases k <;> simp [ih]
      have hzip : ((keepFirst [] ks).zip ts).map (fun p => (p.1, p.2.eval σ es)) =
          (keepFirst [] ks).zip (ts.map (·.eval σ es)) := by
        rw [List.zip_map_right]; rfl
      have hrec : Value.record (Map.make (ks.zip (ts.map (·.eval σ es)))) =
          .record (Map.make ((((keepFirst [] ks).zip ts).filterMap fun p => p.1.map (·, p.2)).map
            fun p => (p.1, p.2.eval σ es))) := by
        rw [hkept, hzip, ← make_keepFirst (by simp [hlen])]
      have hE : Erased (.record (Map.make (ks.zip (ts.map (·.eval σ es))))) := by
        apply erased_record_make
        intro kv hkv
        obtain ⟨_, hv⟩ := List.of_mem_zip hkv
        obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hv
        rw [← hxe]; exact stack_erased hr x (hts x hx)
      have hkw : ∀ p ∈ (((keepFirst [] ks).zip ts).filterMap fun p => p.1.map (·, p.2)), WF σ es p.2 := by
        intro p hp
        obtain ⟨q, hq, hqp⟩ := List.mem_filterMap.mp hp
        obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hqp
        exact hr.stackWF _ (hts _ (List.of_mem_zip hq).2)
      generalize (((keepFirst [] ks).zip ts).filterMap fun p => p.1.map (·, p.2)) = kept at hrec hkw ⊢
      rw [hrec] at hE ⊢
      cases hl : Term.lits? (kept.map (·.2)) with
      | some vs =>
        simp only
        have hvs : (kept.map (·.2)).map (·.eval σ es) = vs := lits?_eval hl
        have heq : (kept.map (·.1)).zip vs = kept.map fun p => (p.1, p.2.eval σ es) := by
          rw [← hvs]; exact zip_map_fst_snd _ kept
        have := push_ok hh hr hwr her (wf_lit (.record (Map.make ((kept.map (·.1)).zip vs))))
          (by simpa [heq] using hE)
        simpa [Term.eval, heq] using this
      | none =>
        simp only
        have := push_ok hh hr hwr her (t := .record kept) (by simpa [WF] using wfFields_of hkw)
          (by simpa [Term.eval, evalFields_eq] using hE)
        simpa [Term.eval, evalFields_eq] using this

public theorem step_ok {c : CompiledProg} {req : Request} {ctx : Ctx}
    (hctx : CtxOK σ c req es ctx) {s : SState} (hh : Holds σ es s) {cs : PState}
    (hr : Rep σ es s cs) (hnf : ProgSem.pstep (Env.ofProg c req es) cs ≠ .halt .fault) :
    StepOK σ es (ProgSem.pstep (Env.ofProg c req es) cs) (step ctx s) := by
  unfold step
  unfold ProgSem.pstep at hnf ⊢
  rw [hctx.prog, Array.getElem?_map]
  simp only [Env.ofProg] at hnf ⊢
  rw [hr.pc] at hnf ⊢
  cases hi : c.instrs[s.pc]? with
  | none => simp [hi] at hnf
  | some i =>
    simp only [hi, Option.map_some] at hnf ⊢
    exact instr_ok hctx hh hr i hnf

end Cedarz.Thm
