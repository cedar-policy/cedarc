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

import CedarxKernel
import CedarxProofs.Readers
import CedarxSpec.Semantics.InstrSem

/-!
# The whole run, parametric in the per-step relation

`exec.run_loop` iterates `exec.exec_step` until it returns `Next.Done`. This file
composes a per-step simulation (`StepSim`, an abstract relation `R` between
`InstrSem.State` and the Rust loop state `LoopSt`) into a simulation of the
whole run against `InstrSem.exec fuel`, and then `exec.exec` (which first runs
`fill_stack` and `wk.clear`) against `InstrSem.run fuel`.

The relations `R` and `Out` are parameters, instantiated in `Run.lean`.

- `R` couples an abstract state with a Rust state.
- `Out` relates an abstract outcome to the Rust result and final buffers.

The theorems are about runs whose abstract outcome is neither `outOfFuel` nor
`fault`. When the abstract run faults the Rust may do anything, including fail
or diverge: Verus proves separately that it does not panic and terminates. So a
step is only simulated from a state where the abstract step does not fault, and
a Rust `Err(OutOfMemory)` relates to every abstract behavior.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel

namespace CedarxProofs.Loop

open Cedarx

/-- The scratch buffers threaded through `exec_step`: `wk`, `stack`, `refs`, `fields`. -/
abbrev Bufs := alloc.vec.Vec Std.U8 × alloc.vec.Vec prog.Cell × alloc.vec.Vec Std.U32 ×
  alloc.vec.Vec (Std.U32 × Std.U32)

/-- What `exec_step` returns. -/
abbrev StepOut := exec.Next × Bufs

/-- What `run_loop` and `exec` return. -/
abbrev RunOut := core.result.Result exec.Outcome exec.VmFailure × Bufs

/-- The mutable state of the Rust loop. -/
structure LoopSt where
  wk : alloc.vec.Vec Std.U8
  stack : alloc.vec.Vec prog.Cell
  refs : alloc.vec.Vec Std.U32
  fields : alloc.vec.Vec (Std.U32 × Std.U32)
  pc : Std.Usize
  sp : Std.Usize

/-- The loop state after a step returned buffers `b` and `Go pc sp`. -/
def LoopSt.after (b : Bufs) (pc sp : Std.Usize) : LoopSt :=
  ⟨b.1, b.2.1, b.2.2.1, b.2.2.2, pc, sp⟩

section
variable {E : Type} (EI : exec.Entities E) (p : prog.Program) (st rq : alloc.vec.Vec Std.U8)
  (vars : exec.Vars) (ents : E)

/-- `exec_step` from a loop state. -/
abbrev stepAt (σ : LoopSt) : Result StepOut :=
  exec.exec_step EI p st rq σ.wk σ.stack σ.refs σ.fields vars ents σ.pc σ.sp

/-- The loop from a loop state. -/
abbrev loopAt (σ : LoopSt) : Result RunOut :=
  exec.run_loop_loop EI σ.sp p st rq σ.wk σ.stack σ.refs σ.fields vars ents σ.pc

end

/-- A Rust step `x` simulates the abstract step `sr`. -/
def StepSim (R : InstrSem.State → LoopSt → Prop) (Out : InstrSem.Outcome → RunOut → Prop)
    (sr : InstrSem.StepResult) (x : StepOut) : Prop :=
  x.1 = .Done (.Err .OutOfMemory) ∨
  sr = .halt .fault ∨
  (∃ s' pc2 sp2, sr = .next s' ∧ x.1 = .Go pc2 sp2 ∧ R s' (LoopSt.after x.2 pc2 sp2)) ∨
  (∃ o r, sr = .halt o ∧ x.1 = .Done r ∧ Out o (r, x.2))

/-- `StepSim` is monotone in `Out`. -/
theorem StepSim.mono {R : InstrSem.State → LoopSt → Prop} {Out Out' : InstrSem.Outcome → RunOut → Prop}
    (h : ∀ o res, Out o res → Out' o res) {sr : InstrSem.StepResult} {x : StepOut}
    (hs : StepSim R Out sr x) : StepSim R Out' sr x := by
  rcases hs with h1 | h2 | h3 | ⟨o, r, h4, h5, h6⟩
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr (.inl h3))
  · exact .inr (.inr (.inr ⟨o, r, h4, h5, h _ _ h6⟩))

/-- A per-step relation `Q` written by cases on the abstract and Rust results
    (like `StepR` in `Step.lean`) gives `StepSim`, with `Out` read off `Q` at
    `halt`/`Done`. The hypotheses are the shapes `Q` must rule out or map to `R`. -/
theorem stepSim_of (R : InstrSem.State → LoopSt → Prop) (Q : InstrSem.StepResult → StepOut → Prop)
    (hgo : ∀ s pc sp b, Q (.next s) (.Go pc sp, b) → R s (LoopSt.after b pc sp))
    (hnd : ∀ s r b, Q (.next s) (.Done r, b) → r = .Err .OutOfMemory)
    (hhg : ∀ o pc sp b, Q (.halt o) (.Go pc sp, b) → o = .fault)
    (hpr : ∀ sr b, Q sr (.Prog, b) → sr = .halt .fault)
    (sr : InstrSem.StepResult) (x : StepOut) (h : Q sr x) :
    StepSim R (fun o res => Q (.halt o) (.Done res.1, res.2)) sr x := by
  obtain ⟨n, b⟩ := x
  cases sr with
  | next s =>
    cases n with
    | Go pc sp => exact Or.inr (Or.inr (Or.inl ⟨s, pc, sp, rfl, rfl, hgo s pc sp b h⟩))
    | Done r => exact Or.inl (by simp [hnd s r b h])
    | Prog => exact absurd (hpr _ b h) (by simp)
  | halt o =>
    cases n with
    | Go pc sp => exact Or.inr (Or.inl (by simp [hhg o pc sp b h]))
    | Done r => exact Or.inr (Or.inr (Or.inr ⟨o, r, rfl, rfl, h⟩))
    | Prog => exact Or.inr (Or.inl (hpr _ b h))

/-! ### Generated code -/

/-- The unfolding equation of the loop. -/
theorem run_loop_loop_unfold {E : Type} (EI : exec.Entities E) (p : prog.Program)
    (st rq : alloc.vec.Vec Std.U8) (vars : exec.Vars) (ents : E) (σ : LoopSt) :
    loopAt EI p st rq vars ents σ =
      Std.bind (stepAt EI p st rq vars ents σ) (fun x =>
        match x.1 with
        | .Go pc2 sp2 => loopAt EI p st rq vars ents (LoopSt.after x.2 pc2 sp2)
        | .Done r => ok (r, x.2)
        | .Prog => ok (.Err .Fault, x.2)) := by
  rw [loopAt, exec.run_loop_loop]
  rfl

theorem fill_stack_loop_spec (cap : Std.Usize) :
    ∀ (stack : alloc.vec.Vec prog.Cell),
    exec.fill_stack_loop stack cap ⦃ s =>
      s.val = stack.val ++ List.replicate (cap.val - stack.length) ⟨0#u8, 0#u64⟩ ⦄ := by
  intro stack
  induction h : cap.val - stack.length generalizing stack with
  | zero =>
    rw [exec.fill_stack_loop]
    have : ¬ (alloc.vec.Vec.len stack < cap) := by
      simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [this, ite_false, spec_ok]
    simp
  | succ n ih =>
    rw [exec.fill_stack_loop]
    have hlt : alloc.vec.Vec.len stack < cap := by
      simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [hlt, ite_true]
    apply spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac))
    intro s1 hs1
    have hl : s1.length = stack.length + 1 := by
      simp [alloc.vec.Vec.length, hs1]
    apply spec_mono (ih s1 (by omega))
    intro s hs
    rw [hs, hs1]
    simp [List.replicate_succ]

/-- `fill_stack` appends zero cells up to length `cap`. -/
theorem fill_stack_spec (stack : alloc.vec.Vec prog.Cell) (cap : Std.Usize) :
    exec.fill_stack stack cap ⦃ s =>
      s.val = stack.val ++ List.replicate (cap.val - stack.length) ⟨0#u8, 0#u64⟩ ⦄ :=
  fill_stack_loop_spec cap stack

/-- The consequence of `fill_stack_spec` the loop uses. -/
theorem fill_stack_spec' (stack : alloc.vec.Vec prog.Cell) (cap : Std.Usize) :
    exec.fill_stack stack cap ⦃ s => cap.val ≤ s.length ∧ s.val.take stack.length = stack.val ⦄ := by
  apply spec_mono (fill_stack_spec stack cap)
  intro s hs
  have hl : s.length = stack.length + (cap.val - stack.length) := by
    simp [alloc.vec.Vec.length, hs]
  refine ⟨by omega, ?_⟩
  rw [hs]; simp [alloc.vec.Vec.length]

/-! ### The loop -/

section
variable {E : Type} {EI : exec.Entities E} {p : prog.Program} {st rq : alloc.vec.Vec Std.U8}
  {vars : exec.Vars} {ents : E}

/-- The whole-loop simulation: from `R`-related states, for every fuel at which
    the abstract run has a verdict other than `fault`, `run_loop` returns `ok`
    with a result that agrees with the verdict or is `Err(OutOfMemory)`. -/
theorem run_loop_loop_sim (env : InstrSem.Env) (R : InstrSem.State → LoopSt → Prop)
    (Out : InstrSem.Outcome → RunOut → Prop)
    (hSim : ∀ s σ, R s σ → InstrSem.step env s ≠ .halt .fault →
      stepAt EI p st rq vars ents σ ⦃ x => StepSim R Out (InstrSem.step env s) x ⦄) :
    ∀ fuel s σ, R s σ → InstrSem.exec fuel env s ≠ .outOfFuel →
      InstrSem.exec fuel env s ≠ .fault →
      loopAt EI p st rq vars ents σ ⦃ res =>
        Out (InstrSem.exec fuel env s) res ∨ res.1 = .Err .OutOfMemory ⦄ := by
  intro fuel
  induction fuel with
  | zero => intro s σ _ h; simp [InstrSem.exec] at h
  | succ fuel ih =>
    intro s σ hR hfuel hnf
    have hstep : InstrSem.step env s ≠ .halt .fault := by
      intro h; apply hnf; simp [InstrSem.exec, h]
    rw [run_loop_loop_unfold]
    apply spec_bind (hSim s σ hR hstep)
    rintro ⟨n, b⟩ hsim
    rcases hsim with hoom | hfault | ⟨s', pc2, sp2, hst, hn, hR'⟩ | ⟨o, r, hst, hn, hout⟩
    · simp only at hoom; subst hoom; simp
    · exact absurd hfault hstep
    · simp only at hn; subst hn
      have hex : InstrSem.exec (fuel + 1) env s = InstrSem.exec fuel env s' := by
        simp [InstrSem.exec, hst]
      rw [hex] at hfuel hnf ⊢
      exact ih s' _ hR' hfuel hnf
    · simp only at hn; subst hn
      have hex : InstrSem.exec (fuel + 1) env s = o := by simp [InstrSem.exec, hst]
      rw [hex]
      simp [hout]

/-- `run_loop_loop_sim` for `exec.run_loop`. -/
theorem run_loop_sim (env : InstrSem.Env) (R : InstrSem.State → LoopSt → Prop)
    (Out : InstrSem.Outcome → RunOut → Prop)
    (hSim : ∀ s σ, R s σ → InstrSem.step env s ≠ .halt .fault →
      stepAt EI p st rq vars ents σ ⦃ x => StepSim R Out (InstrSem.step env s) x ⦄)
    (fuel : Nat) (s : InstrSem.State) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
    (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
    (pc sp : Std.Usize)
    (hR : R s ⟨wk, stack, refs, fields, pc, sp⟩)
    (hfuel : InstrSem.exec fuel env s ≠ .outOfFuel) (hnf : InstrSem.exec fuel env s ≠ .fault) :
    exec.run_loop EI p st rq wk stack refs fields vars ents pc sp
      ⦃ res => Out (InstrSem.exec fuel env s) res ∨ res.1 = .Err .OutOfMemory ⦄ :=
  run_loop_loop_sim env R Out hSim fuel s _ hR hfuel hnf

/-! ### The entry point -/

/-- `exec.exec` against `InstrSem.run`. The initial relation `hInit` may assume
    what `fill_stack` and `wk.clear` establish: `wk` is empty, and the stack
    extends the old one and has at least `cap` cells. -/
theorem exec_sim (c : Compiled) (req : Cedar.Spec.Request) (es : Cedar.Spec.Entities)
    (R : InstrSem.State → LoopSt → Prop) (Out : InstrSem.Outcome → RunOut → Prop)
    (hSim : ∀ s σ, R s σ → InstrSem.step (InstrSem.Env.of c req es) s ≠ .halt .fault →
      stepAt EI p st rq vars ents σ ⦃ x =>
        StepSim R Out (InstrSem.step (InstrSem.Env.of c req es) s) x ⦄)
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
    (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
    (hInit : ∀ (wk' : alloc.vec.Vec Std.U8) (stack' : alloc.vec.Vec prog.Cell),
      wk'.val = [] → p.cap.val ≤ stack'.length → stack'.val.take stack.length = stack.val →
      R ⟨0, []⟩ ⟨wk', stack', refs, fields, 0#usize, 0#usize⟩)
    (fuel : Nat) (hfuel : InstrSem.run fuel c req es ≠ .outOfFuel)
    (hnf : InstrSem.run fuel c req es ≠ .fault) :
    exec.exec EI p st rq wk stack refs fields vars ents
      ⦃ res => Out (InstrSem.run fuel c req es) res ∨ res.1 = .Err .OutOfMemory ⦄ := by
  unfold exec.exec
  have hcap : (UScalar.cast .Usize p.cap).val = p.cap.val := U32.cast_Usize_val_eq p.cap
  simp only [lift, Std.bind_ok]
  apply spec_bind (fill_stack_spec' stack _)
  rintro stack' ⟨hl, ht⟩
  apply spec_bind (alloc.vec.Vec.clear_spec _ wk)
  intro wk' hwk
  exact run_loop_sim _ R Out hSim fuel _ wk' stack' refs fields _ _
    (hInit wk' stack' hwk (hcap ▸ hl) ht) hfuel hnf

end

end CedarxProofs.Loop
