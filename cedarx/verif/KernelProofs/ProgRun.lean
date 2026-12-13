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

import KernelProofs.Fuse
import CedarxSpec.Semantics.ProgSem

/-!
# The Rust program loop against the program machine

`exec.run_prog` iterates `exec.prog_step`: `exec_step` for an expression instruction, the
handler for a Cedar error, and `prog_op` for the program-structure instructions (result
slots, `trybeg`/`tryend`, `pickst`, `haltpg`). This file proves that it simulates
`ProgSem.pexec` (`CedarxSpec/Semantics/ProgSem.lean`) on a program that
`prog.verify` accepted and that pairs with the abstract program instruction by instruction
(`ProgSim`):

* `PHeight`: along a run of the program machine, the Rust heights give the height of the
  stack, and an installed handler was installed at height 0 with a target at height 0
  (`pheight_step`). `verify` puts every `trybeg` at height 0.
* `PRel`: the relation between a state of the program machine and a state of the Rust loop:
  the core (`RRel`, as for one expression), the result slots, the error status and the
  handler.
* `prog_step_sim`: one `prog_step` simulates one `ProgSem.pstep`. Expression instructions are
  the per-instruction theorems of `Step.lean`/`StepMore.lean`; on a caught error the Rust
  loop clears its working arena, and the relation holds again from the facts about an empty
  arena (the stack is empty, since the handler is at height 0).
* `run_prog_sim`, `exec_prog_correct`: the whole run.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec

namespace KernelProofs.ProgRun

/-! ### Stack heights along a run of the program machine -/

/-- At `s`, the Rust heights give the height of the stack, and an installed handler was
    installed at height 0 and has a target at height 0. -/
def PHeight (p : prog.Program) (s : ProgSem.PState) : Prop :=
  s.pc < p.ops.length ∧ Heights.hgt p.heights.val s.pc = s.stack.length ∧
  s.stack.length ≤ p.cap.val ∧
  ∀ t h, s.hnd = some (t, h) → h = 0 ∧ t < p.ops.length ∧ Heights.hgt p.heights.val t = 0

theorem pheight_init {p : prog.Program} (hwf : Heights.WfP p) (nres : Nat) :
    PHeight p (ProgSem.PState.init nres) :=
  ⟨hwf.ne, hwf.h0, Nat.zero_le _, fun _ _ h => by cases h⟩

theorem env_prog (c : Compiled) (req : Request) (es : Entities) :
    (InstrSem.Env.of c req es).prog = c.instrs := rfl

/-- One step of the program machine keeps `PHeight`. -/
theorem pheight_step {c : Compiled} {p : prog.Program} {la : Array UInt32} {req : Request}
    {es : Entities} (hwf : Heights.WfP p) {s s' : ProgSem.PState}
    (hO : ∀ i op, c.instrs[s.pc]? = some i → p.ops.val[s.pc]? = some op → OpRel p.lits la i op)
    (hs : PHeight p s) (hst : ProgSem.pstep (InstrSem.Env.of c req es) s = .next s') :
    PHeight p s' := by
  obtain ⟨hpc, hh, hcap, hhnd⟩ := hs
  unfold ProgSem.pstep at hst
  rw [env_prog] at hst
  cases hi : c.instrs[s.pc]? with
  | none => rw [hi] at hst; cases hst
  | some i =>
  rw [hi] at hst
  simp only at hst
  have hop : p.ops.val[s.pc]? = some p.ops.val[s.pc] := List.getElem?_eq_getElem hpc
  have hrel := hO i _ hi hop
  have hn : Heights.hgt p.heights.val s.pc ≠ Heights.NOH := by have := hwf.cap; omega
  obtain ⟨h1, h2, h3, ⟨hj, hf, htb⟩, hok⟩ := hwf.wfat s.pc hpc _ hop hn
  rw [hh] at h1 h2 h3 hj hf htb hok
  generalize p.ops.val[s.pc] = op at hrel hj hf htb hok h2 h3
  cases hstuck : InstrSem.exec1_stuck i
  case false =>
    rw [ProgSem.pstepI_core hstuck] at hst
    cases he : InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s.pc, s.stack⟩ i with
    | next st' =>
      rw [he] at hst
      simp only [ProgSem.lift, ProgSem.PStep.next.injEq] at hst
      subst hst
      obtain ⟨hsucc, hpop, hlen⟩ := hrel.shape.effect _ ⟨s.pc, s.stack⟩ st' he
      simp only at hsucc hpop hlen
      refine ⟨?_, ?_, ?_, hhnd⟩
      all_goals rcases hsucc with ⟨hj', e⟩ | ⟨hf', e⟩ | htt
      · exact e ▸ (hj hj').2.1
      · exact e ▸ (hf hf').1
      · exact (htb _ htt).2.1
      · obtain ⟨_, _, a3⟩ := hj hj'; rw [e, a3, hlen]
      · obtain ⟨_, a3⟩ := hf hf'; rw [e, a3, hlen]
      · obtain ⟨_, _, a3⟩ := htb _ htt; rw [a3, hlen]
      · rw [hlen]; exact h3
      · rw [hlen]; exact h3
      · rw [hlen]; exact h3
    | halt o =>
      rw [he] at hst
      cases o with
      | err e =>
        simp only [ProgSem.lift, ProgSem.raise] at hst
        cases hhs : s.hnd with
        | none => rw [hhs] at hst; cases hst
        | some th =>
          obtain ⟨t, k⟩ := th
          rw [hhs] at hst
          obtain ⟨hk0, htl, hth⟩ := hhnd t k hhs
          subst hk0
          simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, ProgSem.PStep.next.injEq] at hst
          subst hst
          refine ⟨htl, by simp [hth], by simp, fun _ _ h => by cases h⟩
      | ok v => simp [ProgSem.lift] at hst
      | fault => simp [ProgSem.lift] at hst
      | outOfFuel => simp [ProgSem.lift] at hst
  case true =>
    cases hrel <;> simp [InstrSem.exec1_stuck] at hstuck
    case setRes k =>
      simp only [ProgSem.pstepI] at hst
      split at hst
      · next b rest hsr =>
        split at hst
        · simp only [ProgSem.PStep.next.injEq] at hst
          subst hst
          have hl : s.stack.length = rest.length + 1 := by rw [hsr]; rfl
          obtain ⟨a1, a2⟩ := hf rfl
          simp only [Heights.effN] at a2 h3
          exact ⟨a1, by rw [a2, hl]; simp, by simp; omega, hhnd⟩
        · cases hst
      · cases hst
    case setErr k =>
      simp only [ProgSem.pstepI] at hst
      split at hst
      · simp only [ProgSem.PStep.next.injEq] at hst
        subst hst
        obtain ⟨a1, a2⟩ := hf rfl
        simp only [Heights.effN] at a2 h3
        exact ⟨a1, by rw [a2]; simp, by simpa using h3, hhnd⟩
      · cases hst
    case tryBeg t =>
      simp only [ProgSem.pstepI] at hst
      split at hst
      · simp only [ProgSem.PStep.next.injEq] at hst
        subst hst
        obtain ⟨a1, a2⟩ := hf rfl
        obtain ⟨b1, b2, b3⟩ := hj rfl
        simp only [Heights.effN, Heights.succN, Heights.OpOk] at a2 b2 b3 h3 hok
        refine ⟨a1, by rw [a2]; simp, by simpa using h3, fun t' h' e => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨hok, b2, by rw [b3]; simp [hok]⟩
      · cases hst
    case tryEnd =>
      simp only [ProgSem.pstepI, ProgSem.PStep.next.injEq] at hst
      subst hst
      obtain ⟨a1, a2⟩ := hf rfl
      simp only [Heights.effN] at a2 h3
      exact ⟨a1, by rw [a2]; simp, by simpa using h3, fun _ _ h => by cases h⟩
    case pick d =>
      simp only [ProgSem.pstepI] at hst
      split at hst
      · simp only [ProgSem.PStep.next.injEq] at hst
        subst hst
        obtain ⟨a1, a2⟩ := hf rfl
        simp only [Heights.effN] at a2 h3
        exact ⟨a1, by rw [a2]; simp, by simpa using h3, hhnd⟩
      · cases hst
    case halt =>
      simp [ProgSem.pstepI] at hst

/-! ### The relation -/

/-- The state of the Rust program loop. -/
structure PSt where
  wk : alloc.vec.Vec Std.U8
  stack : alloc.vec.Vec prog.Cell
  refs : alloc.vec.Vec Std.U32
  fields : alloc.vec.Vec (Std.U32 × Std.U32)
  res : alloc.vec.Vec Std.U8
  s : exec.PState

/-- What `prog_step` returns. -/
abbrev PStepOut := exec.PNext × alloc.vec.Vec Std.U8 × alloc.vec.Vec prog.Cell ×
  alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.U32 × Std.U32) × alloc.vec.Vec Std.U8

/-- The loop state after a step returned `x` and `Go s2`. -/
def PSt.after (x : PStepOut) (s2 : exec.PState) : PSt :=
  ⟨x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2, s2⟩

/-- The handler of the program machine against the Rust `hnd` (`0` for none, `t + 1`). -/
def HndR : Option (Nat × Nat) → Std.Usize → Prop
  | none, h => h.val = 0
  | some (t, _), h => h.val = t + 1

/-- The result slots. -/
def ResR (r : alloc.vec.Vec Std.U8) (a : Array UInt8) : Prop := r.val.map toU8 = a.toList

/-- A state of the program machine and a state of the Rust loop. -/
structure PRel {E : Type} (EI : exec.Entities E) (env : InstrSem.Env) (la : Array UInt32)
    (p : prog.Program) (st rq : alloc.vec.Vec Std.U8) (vars : exec.Vars) (ents : E)
    (s : ProgSem.PState) (σ : PSt) : Prop where
  height : PHeight p s
  core : RRel (Mem.ofVecs st rq p.lits σ.wk) ⟨s.pc, s.stack⟩ σ.stack σ.s.pc σ.s.sp
  envR : EnvR (Mem.ofVecs st rq p.lits σ.wk) env la EI vars ents
  store : ∀ wk, StoreR (Mem.ofVecs st rq p.lits wk) EI ents env.es
  cap : p.cap.val ≤ σ.stack.length
  res : ResR σ.res s.res
  err : toU8 σ.s.err = s.err
  hnd : HndR s.hnd σ.s.hnd

/-- A terminal outcome of the program machine against the Rust result and result slots. -/
def POutR : ProgSem.POut → core.result.Result exec.Outcome exec.VmFailure →
    alloc.vec.Vec Std.U8 → Prop
  | .done r, .Ok .Halted, res => ResR res r
  | .err e, .Ok (.Error e'), _ => toCedarError e' = e
  | .ok _, .Ok (.Value _), _ => True
  | _, _, _ => False

/-- A Rust step `x` simulates the program-machine step `sr`. -/
def PStepSim (R : ProgSem.PState → PSt → Prop) (sr : ProgSem.PStep) (x : PStepOut) : Prop :=
  x.1 = .Done (.Err .OutOfMemory) ∨ sr = .halt .fault ∨
  (∃ s' s2, sr = .next s' ∧ x.1 = .Go s2 ∧ R s' (PSt.after x s2)) ∨
  (∃ o r, sr = .halt o ∧ x.1 = .Done r ∧ POutR o r x.2.2.2.2.2)

/-! ### Small facts -/

/-- The cell at depth `d` from the bottom of a related stack. -/
theorem stackR_pick {m : Mem} {cells : List prog.Cell} :
    ∀ {vs : List Value} {d : Nat} {v : Value}, StackR m cells vs → vs.reverse[d]? = some v →
      (∃ c, cells[d]? = some c ∧ CellO m v c) ∧ Canonical v
  | [], d, v, _, h => by simp at h
  | w :: vs, d, v, ⟨hw, hc, hvs⟩, h => by
    rw [List.reverse_cons] at h
    rcases Nat.lt_trichotomy d vs.length with hd | rfl | hd
    · rw [List.getElem?_append_left (by simpa using hd)] at h
      exact stackR_pick hvs h
    · rw [List.getElem?_append_right (by simp)] at h
      simp at h; subst h; exact ⟨hw, hc⟩
    · rw [List.getElem?_append_right (by simp; omega)] at h
      simp only [List.length_reverse, List.getElem?_singleton] at h
      split at h
      · omega
      · cases h

/-- `StackR` of a list of cells only reads its first cells. -/
theorem stackR_set_above {m : Mem} {cells : List prog.Cell} {k : Nat} {c : prog.Cell} :
    ∀ {vs : List Value}, StackR m cells vs → vs.length ≤ k → StackR m (cells.set k c) vs
  | [], _, _ => trivial
  | _ :: vs, ⟨⟨c', h1, h2⟩, hc, hvs⟩, hk => by
    simp only [List.length_cons] at hk
    refine ⟨⟨c', by rw [List.getElem?_set_ne (by omega)]; exact h1, h2⟩, hc,
      stackR_set_above hvs (by omega)⟩

theorem toU8_zero : toU8 0#u8 = 0 := rfl

theorem resR_set {r : alloc.vec.Vec Std.U8} {a : Array UInt8} (h : ResR r a) (k : Std.Usize)
    (hk : k.val < r.length) (x : Std.U8) :
    ResR (r.set k x) (a.set! k.val (toU8 x)) := by
  unfold ResR at h ⊢
  rw [alloc.vec.Vec.set_val_eq, List.map_set, h]
  simp [Array.set!, Array.toList_setIfInBounds]

theorem resR_len {r : alloc.vec.Vec Std.U8} {a : Array UInt8} (h : ResR r a) : r.length = a.size := by
  have := congrArg List.length h
  simp only [List.length_map, Array.length_toList] at this
  exact this

theorem errStatus_toU8 (e : prog.CedarError) :
    exec.err_status e ⦃ x => toU8 x = errStatus (toCedarError e) ⦄ := by
  cases e <;> simp [exec.err_status, toCedarError, errStatus] <;> rfl

/-! ### One step -/

section Step
variable {E : Type} {EI : exec.Entities E} {c : Compiled} {p : prog.Program} {la : Array UInt32}
  {req : Request} {es : Entities} {st rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} {ents : E}

/-- What `prog_step` does with the result `x` of `exec_step` at `s`, with the result slots
    `res`: the generated code, matching on the projections of `x`. -/
def pstepK (p : prog.Program) (res : alloc.vec.Vec Std.U8) (s : exec.PState) (x : Loop.StepOut) :
    Std.Result PStepOut :=
  match x.1 with
  | exec.Next.Go pc2 sp2 => ok (exec.PNext.Go { s with pc := pc2, sp := sp2 }, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, res)
  | exec.Next.Done r =>
    match r with
    | core.result.Result.Ok o =>
      match o with
      | exec.Outcome.Value _ => ok (exec.PNext.Done r, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, res)
      | exec.Outcome.Error e =>
        if s.hnd != 0#usize then do
          let wk2 ← alloc.vec.Vec.clear alloc.alloc.Global x.2.1
          let i ← s.hnd - 1#usize
          let i1 ← exec.err_status e
          ok (exec.PNext.Go { pc := i, sp := 0#usize, hnd := 0#usize, err := i1 }, wk2, x.2.2.1, x.2.2.2.1,
            x.2.2.2.2, res)
        else ok (exec.PNext.Done r, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, res)
      | exec.Outcome.Halted => ok (exec.PNext.Done r, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, res)
    | core.result.Result.Err _ => ok (exec.PNext.Done r, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, res)
  | exec.Next.Prog => do
    let (p1, stack2, res1) ← exec.prog_op p x.2.2.1 res s
    ok (p1, x.2.1, stack2, x.2.2.2.1, x.2.2.2.2, res1)

theorem prog_step_eq (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
    (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
    (res : alloc.vec.Vec Std.U8) (s : exec.PState) :
    exec.prog_step EI p st rq wk stack refs fields vars ents res s =
      Std.bind (exec.exec_step EI p st rq wk stack refs fields vars ents s.pc s.sp)
        (pstepK p res s) := by
  rw [exec.prog_step]
  congr 1

/-- On a program-structure instruction, `exec_step` returns `Next.Prog` and its buffers. -/
theorem exec_step_prog {wk : alloc.vec.Vec Std.U8} {stack : alloc.vec.Vec prog.Cell}
    {refs : alloc.vec.Vec Std.U32} {fields : alloc.vec.Vec (Std.U32 × Std.U32)} {pc sp : Std.Usize}
    {op : prog.Op} (hop : p.ops.val[pc.val]? = some op)
    (h : op matches .SetRes _ | .SetErr _ | .TryBeg _ | .TryEnd | .Pick _ | .Halt | .SetResLit _ _ _) :
    exec.exec_step EI p st rq wk stack refs fields vars ents pc sp =
      ok (.Prog, wk, stack, refs, fields) := by
  cases op <;> simp at h <;>
    simp [exec.exec_step, idx_some hop]

/-- What `prog_step` does after `exec_step` on an expression instruction `i` at the core of
    `s` (whose result slots, error status and handler the Rust state holds): `x` is the result
    of `exec_step`, related by `StepR` to the abstract step. -/
theorem expr_post
    (henv0 : ∀ wk0 : alloc.vec.Vec Std.U8, wk0.val = [] →
      EnvR (Mem.ofVecs st rq p.lits wk0) (InstrSem.Env.of c req es) la EI vars ents)
    (hsto0 : ∀ wk0 : alloc.vec.Vec Std.U8,
      StoreR (Mem.ofVecs st rq p.lits wk0) EI ents es)
    (s : ProgSem.PState) (σ : PSt) (i : Instr)
    (henv : EnvR (Mem.ofVecs st rq p.lits σ.wk) (InstrSem.Env.of c req es) la EI vars ents)
    (hsto : ∀ wk, StoreR (Mem.ofVecs st rq p.lits wk) EI ents (InstrSem.Env.of c req es).es)
    (hcap : p.cap.val ≤ σ.stack.length) (hres : ResR σ.res s.res) (herr : toU8 σ.s.err = s.err)
    (hhnd : HndR s.hnd σ.s.hnd)
    (hhinv : ∀ t h, s.hnd = some (t, h) → h = 0 ∧ t < p.ops.length ∧ Heights.hgt p.heights.val t = 0)
    (hnf : ProgSem.lift s (InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s.pc, s.stack⟩ i) ≠ .halt .fault)
    (hnext : ∀ s', ProgSem.lift s (InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s.pc, s.stack⟩ i) =
      .next s' → PHeight p s')
    (x : Loop.StepOut)
    (hx : StepR st rq p.lits (InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s.pc, s.stack⟩ i) x)
    (hg : Grows σ.wk σ.stack x) :
    pstepK p σ.res σ.s x ⦃ y =>
      PStepSim (PRel EI (InstrSem.Env.of c req es) la p st rq vars ents)
        (ProgSem.lift s (InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s.pc, s.stack⟩ i)) y ⦄ := by
  have hnf1 : InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s.pc, s.stack⟩ i ≠ .halt .fault := by
    intro h; apply hnf; rw [h]; rfl
  obtain ⟨n, wk1, stack1, refs1, fields1⟩ := x
  obtain ⟨⟨xs, hxs⟩, hlen⟩ := hg
  simp only at hlen hxs
  have hext := memExt_ofVecs (st := st) (rq := rq) (li := p.lits) hxs
  revert hx hnf hnf1 hnext
  cases he : InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s.pc, s.stack⟩ i with
  | next st' =>
    intro _ hnext _ hx
    cases n with
    | Go pc2 sp2 =>
      simp only [StepR] at hx
      simp only [pstepK, WP.spec_ok]
      refine Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, ?_⟩))
      exact ⟨hnext _ rfl, hx, henv.mono hext, hsto,
        by simp only [PSt.after]; omega, hres, herr, hhnd⟩
    | Done r =>
      have : r = .Err .OutOfMemory := by
        revert hx; rcases r with (_ | _ | _) | (_ | _ | _) <;> simp [StepR]
      subst this
      simp [pstepK, PStepSim]
    | Prog => simp [StepR] at hx
  | halt o =>
    cases o with
    | ok v =>
      intro _ _ _ hx
      cases n with
      | Go _ _ => simp [StepR] at hx
      | Prog => simp [StepR] at hx
      | Done r =>
        rcases r with (c0 | e0 | _) | f
        · simp [pstepK, ProgSem.lift, PStepSim, POutR]
        · simp [StepR] at hx
        · simp [StepR] at hx
        · cases f <;> simp_all [pstepK, StepR, PStepSim]
    | err e =>
      intro _ hnext _ hx
      cases n with
      | Go _ _ => simp [StepR] at hx
      | Prog => simp [StepR] at hx
      | Done r =>
        rcases r with (c0 | e' | _) | f
        · simp [StepR] at hx
        · simp only [StepR] at hx
          simp only [ProgSem.lift] at hnext ⊢
          simp only [pstepK]
          cases hhs : s.hnd with
          | none =>
            have h0 : σ.s.hnd = 0#usize := by
              simp only [HndR, hhs] at hhnd; exact UScalar.eq_of_val_eq (by simpa using hhnd)
            have hr : ProgSem.raise s e = .halt (.err e) := by simp [ProgSem.raise, hhs]
            simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, hr]
            exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl, hx⟩))
          | some th =>
            obtain ⟨t, k⟩ := th
            obtain ⟨hk0, htl, hth⟩ := hhinv t k hhs
            subst hk0
            have hhv : σ.s.hnd.val = t + 1 := by simpa [HndR, hhs] using hhnd
            have hne : (σ.s.hnd != 0#usize) = true := by
              simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at hhv; simp at hhv
            simp only [hne, ↓reduceIte]
            have hraise : ProgSem.raise s e =
                .next (ProgSem.PState.mk t [] s.res none (errStatus e)) := by
              simp [ProgSem.raise, hhs]
            rw [hraise] at hnext ⊢
            step with alloc.vec.Vec.clear_spec as ⟨wk2, hwk2⟩
            step as ⟨i1, hi1⟩
            step with errStatus_toU8 e' as ⟨i2, hi2⟩
            refine Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, ?_⟩))
            refine ⟨hnext _ rfl, ⟨by simp only [PSt.after]; scalar_tac, by simp [PSt.after],
              by simp [PSt.after], trivial⟩, henv0 wk2 hwk2, hsto0,
              by simp only [PSt.after]; omega, hres, ?_, rfl⟩
            simp only [PSt.after]; rw [hi2, hx]
        · simp [StepR] at hx
        · cases f <;> simp_all [pstepK, StepR, PStepSim]
    | fault => intro _ _ h _; exact absurd rfl h
    | outOfFuel => intro h _ _ _; exact absurd rfl h

/-- `PHeight` after a superinstruction: it continues at its jump target, whose height `verify`
    computed from the superinstruction's effect. -/
theorem pheight_fused (hwf : Heights.WfP p) {s : ProgSem.PState} (hh : PHeight p s)
    {op : prog.Op} (hop : p.ops.val[s.pc]? = some op) (hj1 : (Heights.succN op).1 = true)
    {s' : ProgSem.PState} (hpc' : s'.pc = (Heights.succN op).2.1)
    (hlen' : s'.stack.length = s.stack.length - (Heights.effN op).1 + (Heights.effN op).2)
    (hhnd' : s'.hnd = s.hnd) : PHeight p s' := by
  obtain ⟨hpc, hhg, hcapl, hhinv⟩ := hh
  have hn : Heights.hgt p.heights.val s.pc ≠ Heights.NOH := by have := hwf.cap; omega
  obtain ⟨-, -, h3, ⟨hj, -, -⟩, -⟩ := hwf.wfat s.pc hpc _ hop hn
  obtain ⟨-, a2, a3⟩ := hj hj1
  rw [← hpc'] at a2 a3
  rw [hhg] at h3 a3
  have hl : p.ops.length = p.ops.val.length := rfl
  refine ⟨by rw [hl]; exact a2, by rw [a3, hlen'], by rw [hlen']; exact h3, ?_⟩
  rw [hhnd']; exact hhinv

/-- `PHeight` after a Cedar error caught by the handler. -/
theorem pheight_raise {s : ProgSem.PState} (hhinv : ∀ t h, s.hnd = some (t, h) → h = 0 ∧
      t < p.ops.length ∧ Heights.hgt p.heights.val t = 0)
    {e : Cedar.Spec.Error} {s' : ProgSem.PState} (h : ProgSem.raise s e = .next s') : PHeight p s' := by
  unfold ProgSem.raise at h
  cases hhs : s.hnd with
  | none => rw [hhs] at h; cases h
  | some th =>
    obtain ⟨t, k⟩ := th
    rw [hhs] at h
    obtain ⟨hk0, htl, hth⟩ := hhinv t k hhs
    subst hk0
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, ProgSem.PStep.next.injEq] at h
    subst h
    exact ⟨htl, by simp [hth], by simp, fun _ _ h => by cases h⟩

/-- **One step on a superinstruction.** `prog_step` on the superinstruction at `s.pc` does
    what the program machine does in two steps: either the first one faults, or it continues to
    `s1` and the Rust step simulates the step from `s1`. -/
theorem prog_step_fused (hplat : System.Platform.numBits = 64) (hwf : Heights.WfP p)
    (henv0 : ∀ wk0 : alloc.vec.Vec Std.U8, wk0.val = [] →
      EnvR (Mem.ofVecs st rq p.lits wk0) (InstrSem.Env.of c req es) la EI vars ents)
    (hsto0 : ∀ wk0 : alloc.vec.Vec Std.U8,
      StoreR (Mem.ofVecs st rq p.lits wk0) EI ents es)
    (s : ProgSem.PState) (σ : PSt)
    (hR : PRel EI (InstrSem.Env.of c req es) la p st rq vars ents s σ)
    {i i2 : Instr} {op : prog.Op} (hi : c.instrs[s.pc]? = some i)
    (hi2 : c.instrs[s.pc + 1]? = some i2) (hop : p.ops.val[s.pc]? = some op)
    (hF : FusedRel p.lits la s.pc i i2 op) (hcore : InstrSem.exec1_stuck i2 = false)
    (hnf : ProgSem.pstep (InstrSem.Env.of c req es) s ≠ .halt .fault)
    (hnf2 : ∀ s1, ProgSem.pstep (InstrSem.Env.of c req es) s = .next s1 →
      ProgSem.pstep (InstrSem.Env.of c req es) s1 ≠ .halt .fault) :
    exec.prog_step EI p st rq σ.wk σ.stack σ.refs σ.fields vars ents σ.res σ.s ⦃ x =>
      ∃ s1, ProgSem.pstep (InstrSem.Env.of c req es) s = .next s1 ∧
        PStepSim (PRel EI (InstrSem.Env.of c req es) la p st rq vars ents)
          (ProgSem.pstep (InstrSem.Env.of c req es) s1) x ⦄ := by
  obtain ⟨hh, hrel, henv, hsto, hcap, hres, herr, hhnd⟩ := hR
  have hh' := hh
  obtain ⟨hpc, hhg, hcapl, hhinv⟩ := hh'
  have hpcR : σ.s.pc.val = s.pc := hrel.hpc
  have hop' : p.ops.val[σ.s.pc.val]? = some op := by rw [hpcR]; exact hop
  have hwfS : WfAt op σ.s.sp σ.stack := by
    obtain ⟨pop, push, he, h1, h2⟩ :=
      Heights.InstrHeight.fits (s := ⟨s.pc, s.stack⟩) ⟨hpc, hhg, hcapl⟩ hwf _ hop
    exact ⟨pop, push, he, by rw [hrel.hsp]; exact h1, by rw [hrel.hsp]; omega⟩
  have hstuck1 : InstrSem.exec1_stuck i = false := by cases hF <;> rfl
  have hstuck2 : InstrSem.exec1_stuck i2 = false := hcore
  have hpst : ProgSem.pstep (InstrSem.Env.of c req es) s =
      ProgSem.lift s (InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s.pc, s.stack⟩ i) := by
    simp only [ProgSem.pstep, InstrSem.Env.of]
    rw [show c.instrs[s.pc]? = some i from hi]
    exact ProgSem.pstepI_core hstuck1
  cases h1 : InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s.pc, s.stack⟩ i with
  | halt o =>
    have ho := hF.first_halt _ _ o h1
    subst ho
    exact absurd (by rw [hpst, h1]; rfl) hnf
  | next s1c =>
    obtain ⟨hpc1, -⟩ := hF.first _ _ s1c h1
    let s1 : ProgSem.PState := { s with pc := s1c.pc, stack := s1c.stack }
    have hps1 : ProgSem.pstep (InstrSem.Env.of c req es) s = .next s1 := by rw [hpst, h1]; rfl
    have hpst1 : ProgSem.pstep (InstrSem.Env.of c req es) s1 =
        ProgSem.lift s1 (InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s1.pc, s1.stack⟩ i2) := by
      simp only [ProgSem.pstep, InstrSem.Env.of]
      rw [show c.instrs[s1.pc]? = some i2 by simp only [s1]; rw [hpc1]; exact hi2]
      exact ProgSem.pstepI_core hstuck2
    have hnfL := hnf2 s1 hps1
    rw [hpst1] at hnfL
    have hnf1 : InstrSem.exec1 (InstrSem.Env.of c req es) s1c i2 ≠ .halt .fault := by
      intro h; apply hnfL; simp only [s1]; rw [h]; rfl
    have hnext : ∀ s', ProgSem.lift s1 (InstrSem.exec1 (InstrSem.Env.of c req es)
        ⟨s1.pc, s1.stack⟩ i2) = .next s' → PHeight p s' := by
      intro s' hs'
      cases h2 : InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s1.pc, s1.stack⟩ i2 with
      | next st' =>
        rw [h2] at hs'
        simp only [ProgSem.lift, ProgSem.PStep.next.injEq] at hs'
        subst hs'
        obtain ⟨a1, a2⟩ := hF.second _ _ s1c st' rfl h1 h2
        exact pheight_fused hwf hh hop hF.jumps.1 a1 a2 rfl
      | halt o =>
        rw [h2] at hs'
        cases o with
        | err e => simp only [ProgSem.lift] at hs'; exact pheight_raise (s := s1) hhinv hs'
        | ok v => simp [ProgSem.lift] at hs'
        | fault => simp [ProgSem.lift] at hs'
        | outOfFuel => simp [ProgSem.lift] at hs'
    refine WP.spec_mono (P₀ := fun x => PStepSim (PRel EI (InstrSem.Env.of c req es) la p st rq
      vars ents) (ProgSem.lift s1 (InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s1.pc, s1.stack⟩ i2)) x)
      ?_ (fun x h => ⟨s1, hps1, by rw [hpst1]; exact h⟩)
    rw [prog_step_eq]
    apply spec_bind (fused_sim hplat hF ⟨hsto σ.wk, henv, hop', hwfS, hrel⟩ s1c h1 hnf1)
    rintro x ⟨hx, hg⟩
    exact expr_post henv0 hsto0 s1 σ i2 henv hsto hcap hres herr hhnd hhinv hnfL hnext x hx hg

/-- **One step on `VarEqLit`.** `prog_step` on `VarEqLit v tag a t` at `s.pc` does what the
    program machine does in three steps: `ldvar_ v`, the push of the literal, and `eq`. -/
theorem prog_step_fused3 (hplat : System.Platform.numBits = 64) (hwf : Heights.WfP p)
    (henv0 : ∀ wk0 : alloc.vec.Vec Std.U8, wk0.val = [] →
      EnvR (Mem.ofVecs st rq p.lits wk0) (InstrSem.Env.of c req es) la EI vars ents)
    (hsto0 : ∀ wk0 : alloc.vec.Vec Std.U8,
      StoreR (Mem.ofVecs st rq p.lits wk0) EI ents es)
    (s : ProgSem.PState) (σ : PSt)
    (hR : PRel EI (InstrSem.Env.of c req es) la p st rq vars ents s σ)
    {i i2 i3 : Instr} {op : prog.Op} (hi : c.instrs[s.pc]? = some i)
    (hi2 : c.instrs[s.pc + 1]? = some i2) (hi3 : c.instrs[s.pc + 2]? = some i3)
    (hop : p.ops.val[s.pc]? = some op) (hF : Fused3Rel p.lits la s.pc i i2 i3 op)
    (hnf2 : ∀ s1, ProgSem.pstep (InstrSem.Env.of c req es) s = .next s1 →
      ProgSem.pstep (InstrSem.Env.of c req es) s1 ≠ .halt .fault)
    (hnf3 : ∀ s1 s2, ProgSem.pstep (InstrSem.Env.of c req es) s = .next s1 →
      ProgSem.pstep (InstrSem.Env.of c req es) s1 = .next s2 →
      ProgSem.pstep (InstrSem.Env.of c req es) s2 ≠ .halt .fault) :
    exec.prog_step EI p st rq σ.wk σ.stack σ.refs σ.fields vars ents σ.res σ.s ⦃ x =>
      ∃ s1 s2, ProgSem.pstep (InstrSem.Env.of c req es) s = .next s1 ∧
        ProgSem.pstep (InstrSem.Env.of c req es) s1 = .next s2 ∧
        PStepSim (PRel EI (InstrSem.Env.of c req es) la p st rq vars ents)
          (ProgSem.pstep (InstrSem.Env.of c req es) s2) x ⦄ := by
  have hF0 := hF
  obtain ⟨v, tag, a, t, rfl, rfl, hF2⟩ := hF
  obtain ⟨hh, hrel, henv, hsto, hcap, hres, herr, hhnd⟩ := hR
  have hh' := hh
  obtain ⟨hpc, hhg, hcapl, hhinv⟩ := hh'
  have hpcR : σ.s.pc.val = s.pc := hrel.hpc
  have hop' : p.ops.val[σ.s.pc.val]? = some (.VarEqLit v tag a t) := by rw [hpcR]; exact hop
  have hwfS : WfAt (.VarEqLit v tag a t) σ.s.sp σ.stack := by
    obtain ⟨pop, push, he, h1, h2⟩ :=
      Heights.InstrHeight.fits (s := ⟨s.pc, s.stack⟩) ⟨hpc, hhg, hcapl⟩ hwf _ hop
    exact ⟨pop, push, he, by rw [hrel.hsp]; exact h1, by rw [hrel.hsp]; omega⟩
  have hstuck2 : InstrSem.exec1_stuck i2 = false := by cases hF2 <;> rfl
  have hstuck3 : InstrSem.exec1_stuck i3 = false := by cases hF2 <;> rfl
  let s1c : InstrSem.State :=
    { pc := s.pc + 1, stack := InstrSem.varValue (InstrSem.Env.of c req es).req (toVar v) :: s.stack }
  have h1 : InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s.pc, s.stack⟩ (.loadVar (toVar v)) =
      .next s1c := by simp [InstrSem.exec1, InstrSem.push, s1c]
  let s1 : ProgSem.PState := { s with pc := s1c.pc, stack := s1c.stack }
  have hpst : ProgSem.pstep (InstrSem.Env.of c req es) s =
      ProgSem.lift s (InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s.pc, s.stack⟩
        (.loadVar (toVar v))) := by
    simp only [ProgSem.pstep, InstrSem.Env.of]
    rw [show c.instrs[s.pc]? = some (.loadVar (toVar v)) from hi]
    exact ProgSem.pstepI_core rfl
  have hps1 : ProgSem.pstep (InstrSem.Env.of c req es) s = .next s1 := by rw [hpst, h1]; rfl
  have hpst1 : ProgSem.pstep (InstrSem.Env.of c req es) s1 =
      ProgSem.lift s1 (InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s1.pc, s1.stack⟩ i2) := by
    simp only [ProgSem.pstep, InstrSem.Env.of]
    rw [show c.instrs[s1.pc]? = some i2 from hi2]
    exact ProgSem.pstepI_core hstuck2
  cases h2 : InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s1.pc, s1.stack⟩ i2 with
  | halt o =>
    have ho := hF2.first_halt _ _ o h2
    subst ho
    exact absurd (by rw [hpst1, h2]; rfl) (hnf2 s1 hps1)
  | next s2c =>
    obtain ⟨hpc2, -⟩ := hF2.first _ _ s2c h2
    let s2 : ProgSem.PState := { s1 with pc := s2c.pc, stack := s2c.stack }
    have hps2 : ProgSem.pstep (InstrSem.Env.of c req es) s1 = .next s2 := by rw [hpst1, h2]; rfl
    have hpst2 : ProgSem.pstep (InstrSem.Env.of c req es) s2 =
        ProgSem.lift s2 (InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s2.pc, s2.stack⟩ i3) := by
      simp only [ProgSem.pstep, InstrSem.Env.of]
      rw [show c.instrs[s2.pc]? = some i3 by simp only [s2]; rw [hpc2]; exact hi3]
      exact ProgSem.pstepI_core hstuck3
    have hnfL := hnf3 s1 s2 hps1 hps2
    rw [hpst2] at hnfL
    have hnf1 : InstrSem.exec1 (InstrSem.Env.of c req es) s2c i3 ≠ .halt .fault := by
      intro h; apply hnfL; simp only [s2]; rw [h]; rfl
    have hnext : ∀ s', ProgSem.lift s2 (InstrSem.exec1 (InstrSem.Env.of c req es)
        ⟨s2.pc, s2.stack⟩ i3) = .next s' → PHeight p s' := by
      intro s' hs'
      cases h3 : InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s2.pc, s2.stack⟩ i3 with
      | next st' =>
        rw [h3] at hs'
        simp only [ProgSem.lift, ProgSem.PStep.next.injEq] at hs'
        subst hs'
        obtain ⟨a1, a2⟩ := hF2.second _ ⟨s1.pc, s1.stack⟩ s2c st' rfl h2 h3
        exact pheight_fused hwf hh hop (by simp [Heights.succN])
          (by simpa [Heights.succN] using a1)
          (by simp only [Heights.effN, s1, s1c, List.length_cons] at a2 ⊢; omega) rfl
      | halt o =>
        rw [h3] at hs'
        cases o with
        | err e => simp only [ProgSem.lift] at hs'; exact pheight_raise (s := s2) hhinv hs'
        | ok v => simp [ProgSem.lift] at hs'
        | fault => simp [ProgSem.lift] at hs'
        | outOfFuel => simp [ProgSem.lift] at hs'
    refine WP.spec_mono (P₀ := fun x => PStepSim (PRel EI (InstrSem.Env.of c req es) la p st rq
      vars ents) (ProgSem.lift s2 (InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s2.pc, s2.stack⟩ i3)) x)
      ?_ (fun x h => ⟨s1, s2, hps1, hps2, by rw [hpst2]; exact h⟩)
    rw [prog_step_eq]
    apply spec_bind (fused3_sim hplat hF0 ⟨hsto σ.wk, henv, hop', hwfS, hrel⟩ s1c s2c h1 h2 hnf1)
    rintro x ⟨hx, hg⟩
    exact expr_post henv0 hsto0 s2 σ i3 henv hsto hcap hres herr hhnd hhinv hnfL hnext x hx hg

/-- **One step on `SetResLit k b t`** (`pshbol b; setres k`): `prog_op` writes `b` to the slot `k`
    and continues at `t`, where the program machine is after its two steps. -/
theorem prog_step_setResLit (hwf : Heights.WfP p) (s : ProgSem.PState) (σ : PSt)
    (hR : PRel EI (InstrSem.Env.of c req es) la p st rq vars ents s σ)
    {k : Std.U32} {b : Bool} {t : Std.U32} (hi : c.instrs[s.pc]? = some (.pushBool b))
    (hi2 : c.instrs[s.pc + 1]? = some (.setRes k.val))
    (hop : p.ops.val[s.pc]? = some (.SetResLit k b t)) (ht : t.val = s.pc + 2)
    (hnf2 : ∀ s1, ProgSem.pstep (InstrSem.Env.of c req es) s = .next s1 →
      ProgSem.pstep (InstrSem.Env.of c req es) s1 ≠ .halt .fault) :
    exec.prog_step EI p st rq σ.wk σ.stack σ.refs σ.fields vars ents σ.res σ.s ⦃ x =>
      ∃ s1, ProgSem.pstep (InstrSem.Env.of c req es) s = .next s1 ∧
        PStepSim (PRel EI (InstrSem.Env.of c req es) la p st rq vars ents)
          (ProgSem.pstep (InstrSem.Env.of c req es) s1) x ⦄ := by
  obtain ⟨hh, hrel, henv, hsto, hcap, hres, herr, hhnd⟩ := hR
  have hpcR : σ.s.pc.val = s.pc := hrel.hpc
  have hop' : p.ops.val[σ.s.pc.val]? = some (.SetResLit k b t) := by rw [hpcR]; exact hop
  let s1 : ProgSem.PState := { s with pc := s.pc + 1, stack := .prim (.bool b) :: s.stack }
  have hps1 : ProgSem.pstep (InstrSem.Env.of c req es) s = .next s1 := by
    simp [ProgSem.pstep, InstrSem.Env.of, hi, ProgSem.pstepI, ProgSem.lift, InstrSem.exec1,
      InstrSem.push, s1]
  have hpst1 : ProgSem.pstep (InstrSem.Env.of c req es) s1 =
      ProgSem.pstepI (InstrSem.Env.of c req es) s1 (.setRes k.val) := by
    simp [ProgSem.pstep, InstrSem.Env.of, s1, hi2]
  have hk : k.val < s.res.size := by
    have h := hnf2 s1 hps1
    rw [hpst1] at h
    revert h; simp only [ProgSem.pstepI, s1]; split
    · intro _; assumption
    · intro h; exact absurd rfl h
  have hpI : ProgSem.pstepI (InstrSem.Env.of c req es) s1 (.setRes k.val) =
      .next { s with pc := s.pc + 2, res := s.res.set! k.val (if b then 1 else 0) } := by
    simp [ProgSem.pstepI, s1, hk]
  refine WP.spec_mono (P₀ := fun x => PStepSim (PRel EI (InstrSem.Env.of c req es) la p st rq
    vars ents) (ProgSem.pstep (InstrSem.Env.of c req es) s1) x) ?_ (fun x h => ⟨s1, hps1, h⟩)
  rw [hpst1, hpI, prog_step_eq, exec_step_prog hop' (by simp)]
  simp only [Std.bind_ok, pstepK]
  unfold exec.prog_op
  simp only [idx_some hop', Std.bind_ok, lift]
  have hkr : k.val < σ.res.length := by rw [resR_len hres]; exact hk
  have hkv : (UScalar.cast UScalarTy.Usize k : Std.Usize).val = k.val := U32.cast_Usize_val_eq k
  have hk1 : ¬ ((UScalar.cast .Usize k) ≥ alloc.vec.Vec.len σ.res) := by
    simp only [alloc.vec.Vec.len, ge_iff_le, not_le]; scalar_tac
  simp only [hk1, ↓reduceIte]
  have hb : (if b then ok 1#u8 else ok 0#u8 : Std.Result Std.U8) = ok (if b then 1#u8 else 0#u8) := by
    cases b <;> rfl
  rw [hb, Std.bind_ok]
  step with alloc.vec.Vec.index_mut_usize_spec σ.res (UScalar.cast UScalarTy.Usize k)
    (by rw [hkv]; exact hkr) as ⟨y, back, hyb⟩
  obtain ⟨y0, yb⟩ := y
  simp only at hyb
  subst hyb
  step*
  refine Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, ?_⟩))
  have hres' : ResR (σ.res.set (UScalar.cast UScalarTy.Usize k) (if b then 1#u8 else 0#u8))
      (s.res.set! k.val (if b then 1 else 0)) := by
    have := resR_set hres (UScalar.cast UScalarTy.Usize k) (by scalar_tac) (if b then 1#u8 else 0#u8)
    rw [hkv] at this; cases b <;> exact this
  have hh' : PHeight p { s with pc := s.pc + 2, res := s.res.set! k.val (if b then 1 else 0) } :=
    pheight_fused hwf hh hop (by simp [Heights.succN]) (by simp [Heights.succN, ht])
      (by simp [Heights.effN]) rfl
  refine ⟨hh', ⟨by simp only [PSt.after]; rw [U32.cast_Usize_val_eq, ht], by simpa [PSt.after] using hrel.hsp,
    by simpa [PSt.after] using hrel.hle, hrel.hstack⟩, henv, hsto, hcap, ?_, herr, hhnd⟩
  simp only [PSt.after]; exact hres'

theorem prog_step_sim (hplat : System.Platform.numBits = 64) (hwf : Heights.WfP p)
    (hprog : FProgSim c p la)
    (henv0 : ∀ wk0 : alloc.vec.Vec Std.U8, wk0.val = [] →
      EnvR (Mem.ofVecs st rq p.lits wk0) (InstrSem.Env.of c req es) la EI vars ents)
    (hsto0 : ∀ wk0 : alloc.vec.Vec Std.U8,
      StoreR (Mem.ofVecs st rq p.lits wk0) EI ents es)
    (s : ProgSem.PState) (σ : PSt)
    (hR : PRel EI (InstrSem.Env.of c req es) la p st rq vars ents s σ)
    (hnf : ProgSem.pstep (InstrSem.Env.of c req es) s ≠ .halt .fault)
    (hnf2 : ∀ s1, ProgSem.pstep (InstrSem.Env.of c req es) s = .next s1 →
      ProgSem.pstep (InstrSem.Env.of c req es) s1 ≠ .halt .fault)
    (hnf3 : ∀ s1 s2, ProgSem.pstep (InstrSem.Env.of c req es) s = .next s1 →
      ProgSem.pstep (InstrSem.Env.of c req es) s1 = .next s2 →
      ProgSem.pstep (InstrSem.Env.of c req es) s2 ≠ .halt .fault) :
    exec.prog_step EI p st rq σ.wk σ.stack σ.refs σ.fields vars ents σ.res σ.s ⦃ x =>
      PStepSim (PRel EI (InstrSem.Env.of c req es) la p st rq vars ents)
        (ProgSem.pstep (InstrSem.Env.of c req es) s) x ∨
      (∃ s1, ProgSem.pstep (InstrSem.Env.of c req es) s = .next s1 ∧
        PStepSim (PRel EI (InstrSem.Env.of c req es) la p st rq vars ents)
          (ProgSem.pstep (InstrSem.Env.of c req es) s1) x) ∨
      ∃ s1 s2, ProgSem.pstep (InstrSem.Env.of c req es) s = .next s1 ∧
        ProgSem.pstep (InstrSem.Env.of c req es) s1 = .next s2 ∧
        PStepSim (PRel EI (InstrSem.Env.of c req es) la p st rq vars ents)
          (ProgSem.pstep (InstrSem.Env.of c req es) s2) x ⦄ := by
  have hR0 := hR
  obtain ⟨hh, hrel, henv, hsto, hcap, hres, herr, hhnd⟩ := hR
  have hh' := hh
  obtain ⟨hpc, hhg, hcapl, hhinv⟩ := hh'
  have hpcR : σ.s.pc.val = s.pc := hrel.hpc
  cases hi : c.instrs[s.pc]? with
  | none => exfalso; apply hnf; simp [ProgSem.pstep, InstrSem.Env.of, hi]
  | some i =>
  have hpst : ProgSem.pstep (InstrSem.Env.of c req es) s =
      ProgSem.pstepI (InstrSem.Env.of c req es) s i := by
    simp [ProgSem.pstep, InstrSem.Env.of, hi]
  have hop : p.ops.val[s.pc]? = some p.ops.val[s.pc] := List.getElem?_eq_getElem hpc
  have hop' : p.ops.val[σ.s.pc.val]? = some p.ops.val[s.pc] := by rw [hpcR]; exact hop
  have hwfS : WfAt p.ops.val[s.pc] σ.s.sp σ.stack := by
    obtain ⟨pop, push, he, h1, h2⟩ :=
      Heights.InstrHeight.fits (s := ⟨s.pc, s.stack⟩) ⟨hpc, hhg, hcapl⟩ hwf _ hop
    exact ⟨pop, push, he, by rw [hrel.hsp]; exact h1, by rw [hrel.hsp]; omega⟩
  rcases hprog.ops s.pc i _ hi hop with hrelO | ⟨i2, hi2, hF⟩ | ⟨i2, i3, hi2, hi3, hF3⟩
  rotate_left
  · cases hcore : InstrSem.exec1_stuck i2
    · exact WP.spec_mono
        (prog_step_fused hplat hwf henv0 hsto0 s σ hR0 hi hi2 hop hF hcore hnf hnf2)
        (fun x h => .inr (.inl h))
    · generalize hgop : p.ops.val[s.pc] = op at hF hop
      cases hF <;> simp [InstrSem.exec1_stuck] at hcore
      rename_i k b t ht
      exact WP.spec_mono (prog_step_setResLit hwf s σ hR0 hi hi2 hop ht hnf2)
        (fun x h => .inr (.inl h))
  · exact WP.spec_mono
      (prog_step_fused3 hplat hwf henv0 hsto0 s σ hR0 hi hi2 hi3 hop hF3 hnf2 hnf3)
      (fun x h => .inr (.inr h))
  refine WP.spec_mono (P₀ := fun x => PStepSim (PRel EI (InstrSem.Env.of c req es) la p st rq
    vars ents) (ProgSem.pstep (InstrSem.Env.of c req es) s) x) ?_ (fun x h => .inl h)
  have hO : ∀ i' op, c.instrs[s.pc]? = some i' → p.ops.val[s.pc]? = some op →
      OpRel p.lits la i' op := by
    intro i' op hi' hop2
    rw [hi] at hi'; cases hi'
    rw [hop] at hop2; cases hop2
    exact hrelO
  have hnext : ∀ s', ProgSem.pstepI (InstrSem.Env.of c req es) s i = .next s' → PHeight p s' :=
    fun s' h => pheight_step hwf hO hh (hpst.trans h)
  rw [hpst] at hnf ⊢
  rw [prog_step_eq]
  cases hstuck : InstrSem.exec1_stuck i
  case false =>
    rw [ProgSem.pstepI_core hstuck] at hnf hnext ⊢
    have hnf1 : InstrSem.exec1 (InstrSem.Env.of c req es) ⟨s.pc, s.stack⟩ i ≠ .halt .fault := by
      intro h; apply hnf; rw [h]; rfl
    obtain ⟨W, hW, hsim⟩ := hrelO.sim hplat
    have hspec := hsim EI (InstrSem.Env.of c req es) la ⟨s.pc, s.stack⟩ p st rq σ.wk σ.stack
      σ.refs σ.fields vars ents σ.s.pc σ.s.sp (hsto σ.wk) hW henv hop' hwfS hrel hnf1
    apply spec_bind hspec
    rintro x ⟨hx, hg⟩
    exact expr_post henv0 hsto0 s σ i henv hsto hcap hres herr hhnd hhinv hnf hnext x hx hg
  case true =>
    generalize hgop : p.ops.val[s.pc] = op at hrelO hop' hwfS
    have hpcl : σ.s.pc.val < Usize.max := by
      have := hwf.ne; have := pc_lt hop'; scalar_tac
    have hcap' : (σ.s.sp.val + 1 ≤ σ.stack.length) ∨ True := .inr trivial
    cases hrelO <;> simp [InstrSem.exec1_stuck] at hstuck
    case setRes k =>
      obtain ⟨b, rest, hsr, hk⟩ : ∃ b rest, s.stack = .prim (.bool b) :: rest ∧ k.val < s.res.size := by
        revert hnf; simp only [ProgSem.pstepI]; split
        · next b rest h => split
                           · intro _; exact ⟨b, rest, h, ‹_›⟩
                           · intro h; exact absurd rfl h
        · intro h; exact absurd rfl h
      have hpI : ProgSem.pstepI (InstrSem.Env.of c req es) s (.setRes k.val) =
          .next { s with pc := s.pc + 1, stack := rest,
                         res := s.res.set! k.val (if b then 1 else 0) } := by
        simp [ProgSem.pstepI, hsr, hk]
      rw [hpI] at hnext ⊢
      obtain ⟨hsp1, ⟨c0, hc0, hcv⟩, hrest⟩ := hrel.top (s := ⟨s.pc, s.stack⟩) hsr
      have hcb : c0.tag.val = 0 ∧ c0.pay.val = if b then 1 else 0 := hcv
      rw [exec_step_prog hop' (by simp)]
      simp only [Std.bind_ok, pstepK]
      unfold exec.prog_op
      simp only [idx_some hop', Std.bind_ok, lift]
      have hkr : k.val < σ.res.length := by rw [resR_len hres]; exact hk
      step as ⟨i, hi⟩
      have hc0' : σ.stack.val[i.val]? = some c0 := by rw [hi]; simpa using hc0
      obtain ⟨hil, hci⟩ := List.getElem?_eq_some_iff.mp hc0'
      step as ⟨c1, hc1⟩
      have : c1 = c0 := by rw [hc1, ← hci]
      subst this
      have htag : (c1.tag != mem.TAG_BOOL) = false := by
        simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by rw [hcb.1]; simp [mem.TAG_BOOL])
      simp only [htag, Bool.false_eq_true, ↓reduceIte]
      have hk1 : ¬ ((UScalar.cast .Usize k) ≥ alloc.vec.Vec.len σ.res) := by
        simp only [alloc.vec.Vec.len, ge_iff_le, not_le]; scalar_tac
      simp only [hk1, ↓reduceIte]
      have hkv : (UScalar.cast UScalarTy.Usize k : Std.Usize).val = k.val := U32.cast_Usize_val_eq k
      have hi2 : (if (c1.pay != 0#u64) = true then ok 1#u8 else ok 0#u8 : Std.Result Std.U8) =
          ok (if b then 1#u8 else 0#u8) := by
        cases b
        · have : c1.pay = 0#u64 := UScalar.eq_of_val_eq (by simpa using hcb.2)
          simp [this]
        · have : (c1.pay != 0#u64) = true := by
            simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at hcb; simp at hcb
          simp [this]
      rw [hi2, Std.bind_ok]
      step with alloc.vec.Vec.index_mut_usize_spec σ.res (UScalar.cast UScalarTy.Usize k) (by rw [hkv]; exact hkr) as ⟨y, back, hyb⟩
      obtain ⟨y0, yb⟩ := y
      simp only at hyb
      subst hyb
      step as ⟨i3, hi3⟩
      refine Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, ?_⟩))
      have hres' : ResR (σ.res.set (UScalar.cast UScalarTy.Usize k) (if b then 1#u8 else 0#u8))
          (s.res.set! k.val (if b then 1 else 0)) := by
        have := resR_set hres (UScalar.cast UScalarTy.Usize k) (by scalar_tac) (if b then 1#u8 else 0#u8)
        rw [hkv] at this; cases b <;> exact this
      refine ⟨hnext _ rfl, ⟨by simp [PSt.after]; scalar_tac, by simp [PSt.after]; scalar_tac,
        by simp [PSt.after]; scalar_tac, hrest⟩, henv, hsto, hcap, ?_, herr, hhnd⟩
      simp only [PSt.after]; exact hres'
    case setErr k =>
      have hk : k.val < s.res.size := by
        revert hnf; simp only [ProgSem.pstepI]; split
        · intro _; assumption
        · intro h; exact absurd rfl h
      have hpI : ProgSem.pstepI (InstrSem.Env.of c req es) s (.setErr k.val) =
          .next { s with pc := s.pc + 1, res := s.res.set! k.val s.err } := by
        simp [ProgSem.pstepI, hk]
      rw [hpI] at hnext ⊢
      rw [exec_step_prog hop' (by simp)]
      simp only [Std.bind_ok, pstepK]
      unfold exec.prog_op
      simp only [idx_some hop', Std.bind_ok, lift]
      have hkr : k.val < σ.res.length := by rw [resR_len hres]; exact hk
      have hkv : (UScalar.cast UScalarTy.Usize k : Std.Usize).val = k.val := U32.cast_Usize_val_eq k
      have hk1 : ¬ ((UScalar.cast .Usize k) ≥ alloc.vec.Vec.len σ.res) := by
        simp only [alloc.vec.Vec.len, ge_iff_le, not_le]; scalar_tac
      simp only [hk1, ↓reduceIte]
      step with alloc.vec.Vec.index_mut_usize_spec σ.res (UScalar.cast UScalarTy.Usize k)
        (by rw [hkv]; exact hkr) as ⟨y, _, hyb⟩
      obtain ⟨y0, yb⟩ := y
      simp only at hyb
      subst hyb
      step as ⟨i1, hi1⟩
      refine Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, ?_⟩))
      have hres' := resR_set hres (UScalar.cast UScalarTy.Usize k) (by scalar_tac) σ.s.err
      rw [hkv, herr] at hres'
      refine ⟨hnext _ rfl, ⟨by simp [PSt.after]; scalar_tac, by simpa [PSt.after] using hrel.hsp,
        by simpa [PSt.after] using hrel.hle, hrel.hstack⟩, henv, hsto, hcap, hres', herr, hhnd⟩
    case tryBeg t =>
      have hn0 : s.hnd = none := by
        revert hnf; simp only [ProgSem.pstepI]; split
        · intro _; assumption
        · intro h; exact absurd rfl h
      have hpI : ProgSem.pstepI (InstrSem.Env.of c req es) s (.tryBeg t.val) =
          .next { s with pc := s.pc + 1, hnd := some (t.val, s.stack.length) } := by
        simp [ProgSem.pstepI, hn0]
      rw [hpI] at hnext ⊢
      have h0 : σ.s.hnd = 0#usize := by
        simp only [HndR, hn0] at hhnd; exact UScalar.eq_of_val_eq (by simpa using hhnd)
      rw [exec_step_prog hop' (by simp)]
      simp only [Std.bind_ok, pstepK]
      unfold exec.prog_op
      simp only [idx_some hop', Std.bind_ok, lift, h0, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte]
      have htv : (UScalar.cast UScalarTy.Usize t : Std.Usize).val = t.val := U32.cast_Usize_val_eq t
      have hov : (UScalar.cast UScalarTy.Usize t : Std.Usize).val + 1 ≤ Usize.max := by
        rw [htv]; have := t.hBounds; scalar_tac
      step as ⟨i, hi⟩
      step as ⟨i2, hi2⟩
      refine Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, ?_⟩))
      refine ⟨hnext _ rfl, ⟨by simp [PSt.after]; scalar_tac, by simpa [PSt.after] using hrel.hsp,
        by simpa [PSt.after] using hrel.hle, hrel.hstack⟩, henv, hsto, hcap, hres, herr, ?_⟩
      simp only [HndR, PSt.after]; rw [hi2, htv]
    case tryEnd =>
      have hpI : ProgSem.pstepI (InstrSem.Env.of c req es) s .tryEnd =
          .next { s with pc := s.pc + 1, hnd := none } := by
        simp [ProgSem.pstepI]
      rw [hpI] at hnext ⊢
      rw [exec_step_prog hop' (by simp)]
      simp only [Std.bind_ok, pstepK]
      unfold exec.prog_op
      simp only [idx_some hop', Std.bind_ok]
      step as ⟨i, hi⟩
      refine Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, ?_⟩))
      exact ⟨hnext _ rfl, ⟨by simp [PSt.after]; scalar_tac, by simpa [PSt.after] using hrel.hsp,
        by simpa [PSt.after] using hrel.hle, hrel.hstack⟩, henv, hsto, hcap, hres, herr,
        by simp [HndR, PSt.after]⟩
    case pick d =>
      obtain ⟨v, hv⟩ : ∃ v, s.stack.reverse[d.val]? = some v := by
        revert hnf; simp only [ProgSem.pstepI]; split
        · next v h => intro _; exact ⟨v, h⟩
        · intro h; exact absurd rfl h
      have hpI : ProgSem.pstepI (InstrSem.Env.of c req es) s (.pick d.val) =
          .next { s with pc := s.pc + 1, stack := v :: s.stack } := by
        simp [ProgSem.pstepI, hv]
      rw [hpI] at hnext ⊢
      obtain ⟨⟨c0, hc0, hcv⟩, hcan⟩ := stackR_pick hrel.hstack hv
      obtain ⟨pop, push, he, hp1, hp2⟩ := hwfS
      simp only [prog.effect, ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [UScalar.ofNatCore_val_eq] at hp2
      have hspl : σ.s.sp.val < σ.stack.length := by simp at hp2; omega
      rw [exec_step_prog hop' (by simp)]
      simp only [Std.bind_ok, pstepK]
      unfold exec.prog_op
      simp only [idx_some hop', Std.bind_ok, lift]
      have hdv : (UScalar.cast UScalarTy.Usize d : Std.Usize).val = d.val := U32.cast_Usize_val_eq d
      obtain ⟨hdl, hdc⟩ := List.getElem?_eq_some_iff.mp hc0
      step as ⟨c1, hc1⟩
      have : c1 = c0 := by rw [hc1, ← hdc]; simp [hdv]
      subst this
      step with alloc.vec.Vec.index_mut_usize_spec σ.stack σ.s.sp hspl as ⟨y, _, hyb⟩
      obtain ⟨y0, yb⟩ := y
      simp only at hyb
      subst hyb
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      refine Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, ?_⟩))
      have hsp := hrel.hsp
      have hlen' : (σ.stack.set σ.s.sp c1).length = σ.stack.length := alloc.vec.Vec.set_length _ _ _
      have hst' : StackR (Mem.ofVecs st rq p.lits σ.wk) (σ.stack.set σ.s.sp c1).val (v :: s.stack) := by
        rw [alloc.vec.Vec.set_val_eq]
        have := StackR_push (c := c1) hrel.hstack (by simp only at hsp; rw [← hsp]; exact hspl) hcv hcan
        simp only at hsp
        rwa [← hsp] at this
      have hi1' : i1.val = s.pc + 1 := by rw [hi1, hpcR]
      have hi2' : i2.val = s.stack.length + 1 := by rw [hi2]; simp only at hsp; rw [hsp]
      have hle' : i2.val ≤ (σ.stack.set σ.s.sp c1).length := by
        rw [hlen', hi2]; simp only at hsp; omega
      exact ⟨hnext _ rfl, ⟨hi1', by show i2.val = (v :: s.stack).length; simpa using hi2', hle', hst'⟩,
        henv, hsto, by show p.cap.val ≤ (σ.stack.set σ.s.sp c1).length; rw [hlen']; exact hcap,
        hres, herr, hhnd⟩
    case halt =>
      have hpI : ProgSem.pstepI (InstrSem.Env.of c req es) s .halt = .halt (.done s.res) := by
        simp [ProgSem.pstepI]
      rw [hpI]
      rw [exec_step_prog hop' (by simp)]
      simp only [Std.bind_ok, pstepK]
      unfold exec.prog_op
      simp only [idx_some hop', Std.bind_ok]
      exact (WP.spec_ok _).mpr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl, hres⟩)))
/-! ### The loop -/

theorem run_prog_loop_sim (hplat : System.Platform.numBits = 64) (hwf : Heights.WfP p)
    (hprog : FProgSim c p la)
    (henv0 : ∀ wk0 : alloc.vec.Vec Std.U8, wk0.val = [] →
      EnvR (Mem.ofVecs st rq p.lits wk0) (InstrSem.Env.of c req es) la EI vars ents)
    (hsto0 : ∀ wk0 : alloc.vec.Vec Std.U8,
      StoreR (Mem.ofVecs st rq p.lits wk0) EI ents es) :
    ∀ (n : Nat) (s : ProgSem.PState) (σ : PSt) (fuel : Std.Usize),
      PRel EI (InstrSem.Env.of c req es) la p st rq vars ents s σ → n ≤ fuel.val →
      ProgSem.pexec n (InstrSem.Env.of c req es) s ≠ .outOfFuel →
      ProgSem.pexec n (InstrSem.Env.of c req es) s ≠ .fault →
      exec.run_prog_loop EI p st rq σ.wk σ.stack σ.refs σ.fields vars ents σ.res σ.s fuel ⦃ out =>
        POutR (ProgSem.pexec n (InstrSem.Env.of c req es) s) out.1 out.2.2.2.2.2 ∨
          out.1 = .Err .OutOfMemory ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s σ fuel hR hn hfuel hnf
  cases n with
  | zero => simp [ProgSem.pexec] at hfuel
  | succ n =>
  have hstep : ProgSem.pstep (InstrSem.Env.of c req es) s ≠ .halt .fault := by
    intro h; apply hnf; simp [ProgSem.pexec, h]
  have hnf2 : ∀ s1, ProgSem.pstep (InstrSem.Env.of c req es) s = .next s1 →
      ProgSem.pstep (InstrSem.Env.of c req es) s1 ≠ .halt .fault := by
    intro s1 h1 h2
    cases n with
    | zero => apply hfuel; simp [ProgSem.pexec, h1]
    | succ m => apply hnf; simp [ProgSem.pexec, h1, h2]
  have hnf3 : ∀ s1 s2, ProgSem.pstep (InstrSem.Env.of c req es) s = .next s1 →
      ProgSem.pstep (InstrSem.Env.of c req es) s1 = .next s2 →
      ProgSem.pstep (InstrSem.Env.of c req es) s2 ≠ .halt .fault := by
    intro s1 s2 h1 h2 h3
    cases n with
    | zero => apply hfuel; simp [ProgSem.pexec, h1]
    | succ m =>
      cases m with
      | zero => apply hfuel; simp [ProgSem.pexec, h1, h2]
      | succ m => apply hnf; simp [ProgSem.pexec, h1, h2, h3]
  rw [exec.run_prog_loop]
  have hf0 : ¬ (fuel = 0#usize) := by intro h; rw [h] at hn; simp at hn
  simp only [hf0, ↓reduceIte]
  step as ⟨fuel1, hfuel1⟩
  apply spec_bind (prog_step_sim hplat hwf hprog henv0 hsto0 s σ hR hstep hnf2 hnf3)
  rintro ⟨n1, wk1, stack1, refs1, fields1, res1⟩ (hsim | ⟨s1, hs1, hsim⟩ | ⟨s1, s2, hs1, hs2, hsim⟩)
  · rcases hsim with hoom | hfault | ⟨s', s2, hst, hn1, hR'⟩ | ⟨o, r, hst, hn1, hout⟩
    · simp only at hoom; subst hoom; simp
    · exact absurd hfault hstep
    · simp only at hn1; subst hn1
      have hex : ProgSem.pexec (n + 1) (InstrSem.Env.of c req es) s =
          ProgSem.pexec n (InstrSem.Env.of c req es) s' := by simp [ProgSem.pexec, hst]
      rw [hex] at hfuel hnf ⊢
      exact ih n (by omega) s' _ fuel1 hR' (by scalar_tac) hfuel hnf
    · simp only at hn1; subst hn1
      have hex : ProgSem.pexec (n + 1) (InstrSem.Env.of c req es) s = o := by
        simp [ProgSem.pexec, hst]
      rw [hex]
      exact (WP.spec_ok _).mpr (.inl hout)
  · -- a superinstruction: two steps of the program machine
    have hex1 : ProgSem.pexec (n + 1) (InstrSem.Env.of c req es) s =
        ProgSem.pexec n (InstrSem.Env.of c req es) s1 := by simp [ProgSem.pexec, hs1]
    rw [hex1] at hfuel hnf ⊢
    cases n with
    | zero => simp [ProgSem.pexec] at hfuel
    | succ m =>
    have hstep1 : ProgSem.pstep (InstrSem.Env.of c req es) s1 ≠ .halt .fault := hnf2 s1 hs1
    rcases hsim with hoom | hfault | ⟨s', s2, hst, hn1, hR'⟩ | ⟨o, r, hst, hn1, hout⟩
    · simp only at hoom; subst hoom; simp
    · exact absurd hfault hstep1
    · simp only at hn1; subst hn1
      have hex : ProgSem.pexec (m + 1) (InstrSem.Env.of c req es) s1 =
          ProgSem.pexec m (InstrSem.Env.of c req es) s' := by simp [ProgSem.pexec, hst]
      rw [hex] at hfuel hnf ⊢
      exact ih m (by omega) s' _ fuel1 hR' (by scalar_tac) hfuel hnf
    · simp only at hn1; subst hn1
      have hex : ProgSem.pexec (m + 1) (InstrSem.Env.of c req es) s1 = o := by
        simp [ProgSem.pexec, hst]
      rw [hex]
      exact (WP.spec_ok _).mpr (.inl hout)
  · -- `VarEqLit`: three steps of the program machine
    have hex1 : ProgSem.pexec (n + 1) (InstrSem.Env.of c req es) s =
        ProgSem.pexec n (InstrSem.Env.of c req es) s1 := by simp [ProgSem.pexec, hs1]
    rw [hex1] at hfuel hnf ⊢
    cases n with
    | zero => simp [ProgSem.pexec] at hfuel
    | succ m =>
    have hex2 : ProgSem.pexec (m + 1) (InstrSem.Env.of c req es) s1 =
        ProgSem.pexec m (InstrSem.Env.of c req es) s2 := by simp [ProgSem.pexec, hs2]
    rw [hex2] at hfuel hnf ⊢
    cases m with
    | zero => simp [ProgSem.pexec] at hfuel
    | succ m =>
    have hstep2 : ProgSem.pstep (InstrSem.Env.of c req es) s2 ≠ .halt .fault := hnf3 s1 s2 hs1 hs2
    rcases hsim with hoom | hfault | ⟨s', s3, hst, hn1, hR'⟩ | ⟨o, r, hst, hn1, hout⟩
    · simp only at hoom; subst hoom; simp
    · exact absurd hfault hstep2
    · simp only at hn1; subst hn1
      have hex : ProgSem.pexec (m + 1) (InstrSem.Env.of c req es) s2 =
          ProgSem.pexec m (InstrSem.Env.of c req es) s' := by simp [ProgSem.pexec, hst]
      rw [hex] at hfuel hnf ⊢
      exact ih m (by omega) s' _ fuel1 hR' (by scalar_tac) hfuel hnf
    · simp only at hn1; subst hn1
      have hex : ProgSem.pexec (m + 1) (InstrSem.Env.of c req es) s2 = o := by
        simp [ProgSem.pexec, hst]
      rw [hex]
      exact (WP.spec_ok _).mpr (.inl hout)

/-! ### The store of a run (`exec.Resolved`) -/

/-- The `Entities` instance of `exec.Resolved` on `EI`. -/
abbrev RI {E : Type} (EI : exec.Entities E) : exec.Entities (exec.Resolved E) :=
  exec.Resolved.Insts.Cedarx_kernelExecEntities EI

/-- `attrs`, `tags` and `is_ancestor` of `exec.Resolved` are those of the inner store. -/
theorem entOpt_resolved {E : Type} {EI : exec.Entities E} {m : Mem} {ents : E} {es : Entities}
    {u : EntityUID} {r : Option Std.U32} (w : exec.Resolved E) (hw : w.inner = ents)
    (h : EntOpt m EI ents es u r) : EntOpt m (RI EI) w es u r := by
  subst hw
  cases r with
  | none => exact h
  | some id =>
    obtain ⟨d, hd, he⟩ := h
    exact ⟨d, hd, ⟨he.attrs, he.tags, he.ancestor⟩⟩

/-- Two UIDs at the same address of a memory are equal. -/
theorem uid_at_unique {m : Mem} {a : UInt32} {u u' : EntityUID}
    (h : MCorr m (.prim (.entityUID u)) a) (h' : MCorr m (.prim (.entityUID u')) a) : u = u' := by
  obtain ⟨e1, e2⟩ := MUidAt.unique h.2 h'.2
  have := Cedarx.Packed.encName_inj e1
  cases u; cases u'; simp_all

/-- What `exec.resolve` found for a variable that holds the UID `u`: the entity of `u`, for
    every working arena. -/
def MemoR {E : Type} (EI : exec.Entities E) (ents : E) (es : Entities)
    (st rq li : alloc.vec.Vec Std.U8) (u : EntityUID) (o : Option (Option Std.U32)) : Prop :=
  ∀ r, o = some r → ∀ wk, EntOpt (Mem.ofVecs st rq li wk) EI ents es u r

/-- The address `a` holds `u` with an empty working arena, so with every working arena it holds
    `u` and no other UID. -/
theorem uid_at_wk {st rq li wk0 : alloc.vec.Vec Std.U8} (hwk : wk0.val = []) {a : Std.U32}
    {u : EntityUID} (hm : MCorr (Mem.ofVecs st rq li wk0) (.prim (.entityUID u)) (toU32 a)) :
    ∀ wk u', MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u')) (toU32 a) → u' = u := by
  intro wk u' h'
  have hx : MExt (Mem.ofVecs st rq li wk0) (Mem.ofVecs st rq li wk) :=
    memExt_ofVecs (xs := wk.val) (by rw [hwk]; rfl)
  exact uid_at_unique h' (MCorr.extend_prim hx hm)

theorem resolve_spec (hplat : System.Platform.numBits = 64) {E : Type} (EI : exec.Entities E)
    (ents : E) (es : Entities) {st rq li wk0 : alloc.vec.Vec Std.U8} (hwk : wk0.val = [])
    (hS : ∀ wk, StoreR (Mem.ofVecs st rq li wk) EI ents es) (a : Std.U32) (u : EntityUID)
    (hm : MCorr (Mem.ofVecs st rq li wk0) (.prim (.entityUID u)) (toU32 a)) (find : Bool) :
    exec.resolve EI st rq li wk0 ents a find ⦃ o => MemoR EI ents es st rq li u o ⦄ := by
  unfold exec.resolve
  cases find
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    intro r h; cases h
  · simp only [↓reduceIte]
    step as ⟨s, hs⟩
    step as ⟨i, hi⟩
    subst hs
    step with uid_key_at st rq li wk0 hplat a i u hi hm as ⟨k, n, hk⟩
    obtain ⟨r, hent, hr⟩ := hS wk0 a u _ k n hm hk
    rw [hent]
    simp only [bind_ok, WP.spec_ok]
    rintro r' ⟨⟩ wk
    exact EntOpt.mono (memExt_ofVecs (xs := wk.val) (by rw [hwk]; rfl)) hr

/-- The store of a run is the inner store: on the address of the principal or the resource it
    answers what `exec.resolve` found, which is the entity of the UID there. -/
theorem resolved_storeR {E : Type} {EI : exec.Entities E} {ents : E} {es : Entities}
    {st rq li : alloc.vec.Vec Std.U8} (hS : ∀ wk, StoreR (Mem.ofVecs st rq li wk) EI ents es)
    {pa ra : Std.U32} {up ur : EntityUID} {pid rid : Option (Option Std.U32)}
    (hpu : ∀ wk u', MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u')) (toU32 pa) → u' = up)
    (hpm : MemoR EI ents es st rq li up pid)
    (hru : ∀ wk u', MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u')) (toU32 ra) → u' = ur)
    (hrm : MemoR EI ents es st rq li ur rid) :
    ∀ wk, StoreR (Mem.ofVecs st rq li wk) (RI EI) ⟨ents, pa, pid, ra, rid⟩ es := by
  intro wk a u s o n hm hk
  suffices H : ∃ r, exec.Resolved.Insts.Cedarx_kernelExecEntities.entity EI
      ⟨ents, pa, pid, ra, rid⟩ a s o n = ok r ∧ EntOpt (Mem.ofVecs st rq li wk) EI ents es u r by
    obtain ⟨r, h1, h2⟩ := H
    exact ⟨r, h1, entOpt_resolved _ rfl h2⟩
  have inner : ∃ r, EI.entity ents a s o n = ok r ∧
      EntOpt (Mem.ofVecs st rq li wk) EI ents es u r := hS wk a u s o n hm hk
  have viaP : ∀ r, pid = some r → a = pa → EntOpt (Mem.ofVecs st rq li wk) EI ents es u r := by
    rintro r hr rfl
    rw [hpu wk u hm]
    exact hpm r hr wk
  have viaR : ∀ r, rid = some r → a = ra → EntOpt (Mem.ofVecs st rq li wk) EI ents es u r := by
    rintro r hr rfl
    rw [hru wk u hm]
    exact hrm r hr wk
  unfold exec.Resolved.Insts.Cedarx_kernelExecEntities.entity
  simp only
  by_cases hp : a = pa
  · simp only [hp, ↓reduceIte]
    cases hpid : pid with
    | some r => exact ⟨r, rfl, viaP r hpid hp⟩
    | none =>
      simp only
      by_cases hr : pa = ra
      · simp only [hr, ↓reduceIte]
        cases hrid : rid with
        | some r => exact ⟨r, rfl, viaR r hrid (hp.trans hr)⟩
        | none => simp only; rw [← hr, ← hp]; exact inner
      · simp only [hr, ↓reduceIte]; rw [← hp]; exact inner
  · simp only [hp, ↓reduceIte]
    by_cases hr : a = ra
    · simp only [hr, ↓reduceIte]
      cases hrid : rid with
      | some r => exact ⟨r, rfl, viaR r hrid hr⟩
      | none => simp only; rw [← hr]; exact inner
    · simp only [hr, ↓reduceIte]; exact inner

/-- The environment relation does not depend on the entity store. -/
theorem EnvR.store {E E' : Type} {m : Mem} {env : InstrSem.Env} {la : Array UInt32}
    {EI : exec.Entities E} {EI' : exec.Entities E'} {vars : exec.Vars} {ents : E} {ents' : E'}
    (h : EnvR m env la EI vars ents) : EnvR m env la EI' vars ents' :=
  ⟨h.lits, h.principal, h.action, h.resource, h.context, h.ctxCanon⟩

/-- The run of `run_prog` from the initial state, for any store with the store relation, with the
    fuel `F` and the step count `m` of the program machine (`m ≤ F`). -/
theorem run_prog_init (hplat : System.Platform.numBits = 64) (hwf : Heights.WfP p)
    (hprog : FProgSim c p la) {E' : Type} (EI' : exec.Entities E') (ents' : E')
    (henv0 : ∀ wk0 : alloc.vec.Vec Std.U8, wk0.val = [] →
      EnvR (Mem.ofVecs st rq p.lits wk0) (InstrSem.Env.of c req es) la EI' vars ents')
    (hsto0 : ∀ wk0 : alloc.vec.Vec Std.U8,
      StoreR (Mem.ofVecs st rq p.lits wk0) EI' ents' es)
    (wk1 : alloc.vec.Vec Std.U8) (hwk1 : wk1.val = []) (stack' : alloc.vec.Vec prog.Cell)
    (hl : p.cap.val ≤ stack'.length) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (nres : Std.Usize) (res2 : alloc.vec.Vec Std.U8)
    (hres2 : res2.val = List.replicate nres.val 0#u8) (r : Array UInt8)
    (F : Std.Usize) (m : Nat) (hm : m ≤ F.val)
    (ho : ProgSem.pexec m (InstrSem.Env.of c req es) (ProgSem.PState.init nres.val) =
      .done r) :
    exec.run_prog EI' p st rq wk1 stack' refs fields vars ents' res2 F
      ⦃ out => POutR (.done r) out.1 out.2.2.2.2.2 ∨ out.1 = .Err .OutOfMemory ⦄ := by
  have hR0 : PRel EI' (InstrSem.Env.of c req es) la p st rq vars ents' (ProgSem.PState.init nres.val)
      ⟨wk1, stack', refs, fields, res2, ⟨0#usize, 0#usize, 0#usize, 0#u8⟩⟩ := by
    refine ⟨pheight_init hwf _, ⟨rfl, rfl, by simp, trivial⟩, henv0 wk1 hwk1, hsto0,
      hl, ?_, rfl, rfl⟩
    simp [ResR, hres2, ProgSem.PState.init, toU8_zero]
  have hrun := run_prog_loop_sim hplat hwf hprog henv0 hsto0 m _ _ _ hR0 hm
    (by rw [ho]; simp) (by rw [ho]; simp)
  rw [ho] at hrun
  unfold exec.run_prog
  exact hrun

/-- **The Rust program loop simulates the program machine, with any fuel.** On a program that
    `verify` accepted (`WfP`) and that pairs with the abstract program `c` (`ProgSim`), with the
    environment relation for an empty working arena and the store relation for every working
    arena: when the program machine, from its initial state with `nres` result slots, halts
    with the slots `r` within `m` steps, and the Rust fuel `F` is at least `m`, `exec_prog_f`
    returns `Ok` with the slots `r`, or runs out of memory. On a large store (`large`) the run reads the store through
    `exec.Resolved`, which holds the entities of the principal and the resource. -/
theorem exec_prog_f_correct (hplat : System.Platform.numBits = 64) (hwf : Heights.WfP p)
    (hprog : FProgSim c p la)
    (henv0 : ∀ wk0 : alloc.vec.Vec Std.U8, wk0.val = [] →
      EnvR (Mem.ofVecs st rq p.lits wk0) (InstrSem.Env.of c req es) la EI vars ents)
    (hsto0 : ∀ wk0 : alloc.vec.Vec Std.U8,
      StoreR (Mem.ofVecs st rq p.lits wk0) EI ents es)
    (hlarge : EI.large ents ⦃ _ => True ⦄)
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res : alloc.vec.Vec Std.U8) (nres : Std.Usize)
    (r : Array UInt8) (F : Std.Usize) (m : Nat) (hm : m ≤ F.val)
    (ho : ProgSem.pexec m (InstrSem.Env.of c req es) (ProgSem.PState.init nres.val) =
      .done r) :
    exec.exec_prog_f EI p F nres st rq wk stack refs fields vars ents res ⦃ out =>
      (out.1 = .Ok () ∧ ResR out.2.2.2.2.2 r) ∨ out.1 = .Err .OutOfMemory ⦄ := by
  unfold exec.exec_prog_f
  have hcap : (UScalar.cast .Usize p.cap).val = p.cap.val := U32.cast_Usize_val_eq p.cap
  simp only [lift, Std.bind_ok]
  apply spec_bind (Loop.fill_stack_spec' stack _)
  rintro stack' ⟨hl, -⟩
  apply spec_bind (alloc.vec.Vec.clear_spec _ wk)
  intro wk1 hwk1
  apply spec_bind (alloc.vec.Vec.clear_spec _ res)
  intro res1 hres1
  apply spec_bind (alloc.vec.Vec.resize_spec core.clone.CloneU8 res1 nres 0#u8 rfl)
  intro res2 hres2
  replace hres2 : res2.val = List.replicate nres.val 0#u8 := by
    rw [hres2, hres1]; simp [List.resize]
  have hl' : p.cap.val ≤ stack'.length := hcap ▸ hl
  step with hlarge as ⟨b⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step with run_prog_init hplat hwf hprog EI ents henv0 hsto0 wk1 hwk1 stack' hl' refs
      fields nres res2 hres2 r F m hm ho as ⟨x, h⟩
    rcases x with ⟨r', wk2, stack2, refs2, fields2, res3⟩
    simp only at h ⊢
    rcases h with h | h
    · rcases r' with (_ | _ | _) | f <;> simp [POutR] at h
      simpa using h
    · subst h
      simp
  · simp only [↓reduceIte]
    have henv1 := henv0 wk1 hwk1
    step with resolve_spec hplat EI ents es hwk1 hsto0 vars.principal _ henv1.principal
      p.find_principal as ⟨o, hpm⟩
    step with resolve_spec hplat EI ents es hwk1 hsto0 vars.resource _ henv1.resource
      p.find_resource as ⟨o1, hrm⟩
    have hsto' := resolved_storeR hsto0 (uid_at_wk hwk1 henv1.principal) hpm
      (uid_at_wk hwk1 henv1.resource) hrm
    step with run_prog_init hplat hwf hprog (RI EI) ⟨ents, vars.principal, o, vars.resource, o1⟩
      (fun wk0 h => EnvR.store (henv0 wk0 h)) hsto' wk1 hwk1 stack' hl' refs fields nres res2 hres2
      r F m hm ho as ⟨x, h⟩
    rcases x with ⟨r', wk2, stack2, refs2, fields2, res3⟩
    simp only at h ⊢
    rcases h with h | h
    · rcases r' with (_ | _ | _) | f <;> simp [POutR] at h
      simpa using h
    · subst h
      simp


/-- `exec_prog` and `exec_prog_f` are the same function when the fuel is the length of the program
    (two separate bodies in the kernel). -/
theorem exec_prog_eq_f {E : Type} (EI : exec.Entities E) (p : prog.Program) (nres : Std.Usize)
    (st rq : alloc.vec.Vec Std.U8) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
    (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (vars : exec.Vars)
    (ents : E) (res : alloc.vec.Vec Std.U8) :
    exec.exec_prog EI p nres st rq wk stack refs fields vars ents res =
      exec.exec_prog_f EI p (alloc.vec.Vec.len p.ops) nres st rq wk stack refs fields vars ents res := by
  unfold exec.exec_prog exec.exec_prog_f
  rfl

/-- **The Rust program loop simulates the program machine.** `exec_prog_f_correct` with the fuel
    `exec_prog` uses, the length of the program, and `m = c.instrs.size`. On a large store
    (`large`) the run reads the store through `exec.Resolved`, which holds the entities of the
    principal and the resource. -/
theorem exec_prog_correct (hplat : System.Platform.numBits = 64) (hwf : Heights.WfP p)
    (hprog : FProgSim c p la)
    (henv0 : ∀ wk0 : alloc.vec.Vec Std.U8, wk0.val = [] →
      EnvR (Mem.ofVecs st rq p.lits wk0) (InstrSem.Env.of c req es) la EI vars ents)
    (hsto0 : ∀ wk0 : alloc.vec.Vec Std.U8,
      StoreR (Mem.ofVecs st rq p.lits wk0) EI ents es)
    (hlarge : EI.large ents ⦃ _ => True ⦄)
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res : alloc.vec.Vec Std.U8) (nres : Std.Usize)
    (r : Array UInt8)
    (ho : ProgSem.pexec c.instrs.size (InstrSem.Env.of c req es) (ProgSem.PState.init nres.val) =
      .done r) :
    exec.exec_prog EI p nres st rq wk stack refs fields vars ents res ⦃ out =>
      (out.1 = .Ok () ∧ ResR out.2.2.2.2.2 r) ∨ out.1 = .Err .OutOfMemory ⦄ := by
  rw [exec_prog_eq_f]
  have hm : c.instrs.size ≤ (alloc.vec.Vec.len p.ops).val := by
    simp only [alloc.vec.Vec.len, hprog.size]; rfl
  exact exec_prog_f_correct hplat hwf hprog henv0 hsto0 hlarge wk stack refs fields res
    nres r _ _ hm ho

end Step

end KernelProofs.ProgRun
