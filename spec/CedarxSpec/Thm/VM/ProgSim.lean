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
  CedarxSpec.Thm.VM.ProgSim — the packed VM implements the program
  machine (`Semantics/ProgSem.lean`).

  * `PRel`: related states: the core (program counter, stack, arena) by `Rel`
    as for single instructions, equal result slots and error status, and the
    handler (`HndRel`).
  * `pstep_sim`: one program step of each from related states gives related
    results, unless the program machine is stuck. The expression-level
    instructions are `simOK` (`Thm/VM/Simulate.lean`); a Cedar error goes to the
    handler in both machines; the program-structure instructions are proved
    here.
  * `pexec_sim`: the same for `n` steps (lockstep).
  * `prog_sim`: for an assembled program, the executable `runProgFull` produces
    the verdict of `prun` at fuel `cp.instrs.size`, or `outOfMemory`.

  Nothing here is about policies.
-/
module

public import CedarxSpec.Thm.VM.Simulate
public import CedarxSpec.Semantics.ProgSem
public import CedarxSpec.Thm.Semantics.Lift
import all CedarxSpec.Thm.Semantics.Lift
import all CedarxSpec.Thm.VM.SimFrame
import all CedarxSpec.Semantics.InstrSem
import all CedarxSpec.Semantics.PackedSem
import all CedarxSpec.Semantics.ProgSem
import all CedarxSpec.Exec.Load
import all CedarxSpec.Exec.VM
import CedarxSpec.Thm.VM.Refines

namespace Cedarx.Simulate

open Cedar.Spec
open Cedarx.Packed
open Cedarx.InstrSem

/-! ### Programs

The program machine (`Semantics/ProgSem.lean`) against the VM's program steps
(`pstep`, `Semantics/PackedSem.lean`). The core of the state is related by
`Rel`, as for expressions; the result slots and the error status are equal;
the handler is `0` for none and `t + 1` (at height `hsp`) for `(t, hsp)`. -/

/-- The handler of the program machine against the VM's `hnd`, `hsp`. -/
public def HndRel : Option (Nat × Nat) → Nat → Nat → Prop
  | none, hnd, _ => hnd = 0
  | some (t, h), hnd, hsp => hnd = t + 1 ∧ hsp = h

/-- Related program states. -/
public structure PRel (cap : Nat) (lits : Array Lit) (refs : Array Ref) (s : ProgSem.PState)
    (c : PConfig) : Prop where
  core : Rel cap lits refs ⟨s.pc, s.stack⟩ c.core
  res  : c.res = s.res
  err  : c.err = s.err
  hnd  : HndRel s.hnd c.hnd c.hsp
  /-- The seed arena holds the literals and has `UInt32` offsets: the VM can
      go back to it when the stack is empty. -/
  seedLits : LitsRel c.seed lits refs
  seedFits : c.seed.data.size < UInt32.size

/-- Related terminal outcomes of a program. A `fault` of the program machine
    relates to anything, and anything to the VM running out of memory. -/
public def POutRel : ProgSem.POut → POutcome → Arena → Prop
  | .ok v,      .ok t p,      a => CellCorr a v t p
  | .done r,    .done r',     _ => r' = r
  | .err e,     .err e',      _ => e = e'
  | .outOfFuel, .outOfFuel,   _ => True
  | .fault,     _,            _ => True
  | _,          .outOfMemory, _ => True
  | _,          _,            _ => False

/-- Related program steps. -/
public def PStepRel (cap : Nat) (lits : Array Lit) (refs : Array Ref) :
    ProgSem.PStep → PStepOut → Prop
  | .next s,      .next c   => PRel cap lits refs s c
  | .halt .fault, _         => True
  | _,            .halt .outOfMemory _ => True
  | .halt o,      .halt o' a => POutRel o o' a
  | _,            _          => False

theorem pStepRel_oom {cap : Nat} {lits : Array Lit} {refs : Array Ref} (r : ProgSem.PStep) (a : Arena) :
    PStepRel cap lits refs r (.halt .outOfMemory a) := by
  cases r with
  | next => simp [PStepRel]
  | halt o => cases o <;> simp [PStepRel]

public theorem pOutRel_oom (o : ProgSem.POut) (a : Arena) : POutRel o .outOfMemory a := by
  cases o <;> exact True.intro

theorem pStepRel_fault {cap : Nat} {lits : Array Lit} {refs : Array Ref} (x : PStepOut) :
    PStepRel cap lits refs (.halt .fault) x := by
  cases x <;> simp [PStepRel]

/-- The cell at depth `d` from the bottom of a related stack. -/
theorem stackRel_pick {a : Arena} {tags : ByteArray} {pays : Array UInt64} :
    ∀ {stk : List Value} {d : Nat} {v : Value}, StackRel a tags pays stk → stk.reverse[d]? = some v →
      CellCorr a v (tags.get! d) pays[d]! ∧ Canonical v
  | [], d, v, _, h => by simp at h
  | w :: vs, d, v, ⟨hw, hc, hvs⟩, h => by
    rw [List.reverse_cons] at h
    rcases Nat.lt_trichotomy d vs.length with hd | rfl | hd
    · rw [List.getElem?_append_left (by simpa using hd)] at h
      exact stackRel_pick hvs h
    · rw [List.getElem?_append_right (by simp)] at h
      simp at h; subst h; exact ⟨hw, hc⟩
    · rw [List.getElem?_append_right (by simp; omega)] at h
      simp only [List.length_reverse, List.getElem?_singleton] at h
      split at h
      · omega
      · cases h

/-- A related stack dropped to a height is related. -/
theorem stackRel_drop {a : Arena} {tags : ByteArray} {pays : Array UInt64} :
    ∀ (k : Nat) {stk : List Value}, StackRel a tags pays stk → StackRel a tags pays (stk.drop k)
  | 0, _, h => h
  | _ + 1, [], _ => trivial
  | k + 1, _ :: _, ⟨_, _, h⟩ => stackRel_drop k h

/-- On an expression-level instruction, `pstepInstr` is `stepInstr` and the
    handler. -/
theorem pstepInstr_core (env : SemEnv) (c : PConfig) (refs : Array Ref) {i : Instr}
    (h : exec1_stuck i = false) :
    pstepInstr env c (toPInstr refs i) = catchErr c (stepInstr env c.core (toPInstr refs i)) := by
  cases i <;> try (cases ‹ExtOp›)
  all_goals first | rfl | (exfalso; simp [exec1_stuck] at h)

theorem catch_fits (c : PConfig) (h : c.core.arena.data.size < UInt32.size)
    (hs : c.seed.data.size < UInt32.size) :
    ∀ (r : StepOut), (Fits r ∨ ∃ a, r = .halt .outOfMemory a) → ∀ c',
      catchErr c r = PStepOut.next c' → c'.core.arena.data.size < UInt32.size
  | .next cc', hf, c', hc => by
    simp only [catchErr, PStepOut.next.injEq] at hc; subst hc
    rcases hf with hf | ⟨_, hf⟩
    · exact hf
    · cases hf
  | .halt o a, _, c', hc => by
    cases o <;> simp only [catchErr] at hc <;> (try split at hc) <;> (try cases hc)
    first | exact h | (dsimp only; split <;> assumption)

/-- From an arena with `UInt32` offsets, a VM program step that continues keeps
    them. -/
public theorem pstep_fits (env : SemEnv) (c : PConfig) (h : c.core.arena.data.size < UInt32.size)
    (hs : c.seed.data.size < UInt32.size) :
    ∀ c', Packed.pstep env c = .next c' → c'.core.arena.data.size < UInt32.size := by
  intro c' hc
  simp only [Packed.pstep] at hc
  split at hc
  · cases hc
  · rename_i instr _
    cases instr
    case setres | seterr | trybeg | pickst =>
      simp only [pstepInstr] at hc; cases hc; exact h
    case tryend =>
      simp only [pstepInstr] at hc; cases hc; dsimp only; split <;> assumption
    case haltpg => simp [pstepInstr] at hc
    all_goals
      simp only [pstepInstr] at hc
      exact catch_fits c h hs _ (stepInstr_fits env c.core _ h) c' hc

/-- One program step from related states, from an arena with `UInt32` offsets. -/
public theorem pstep_sim {cap : Nat} {env : Env} {refs : Array Ref} {envP : SemEnv}
    {s : ProgSem.PState} {c : PConfig}
    (henv : EnvRel env envP) (hprog : envP.prog = env.prog.map (toPInstr refs))
    (hrel : PRel cap env.lits refs s c) (hlen : s.stack.length < cap)
    (harena : c.core.arena.data.size < UInt32.size) :
    PStepRel cap env.lits refs (ProgSem.pstep env s) (Packed.pstep envP c) := by
  obtain ⟨hcore, hres, herr, hhnd, hsl, hsf⟩ := hrel
  have hpc : c.core.pc = s.pc := hcore.pc
  simp only [ProgSem.pstep, Packed.pstep, hprog, hpc, Array.getElem?_map]
  cases hi : env.prog[s.pc]? with
  | none => simp [PStepRel]
  | some i =>
    simp only [Option.map]
    cases hst : exec1_stuck i
    case false =>
      rw [ProgSem.pstepI_core hst, pstepInstr_core envP c refs hst]
      rcases stepInstr_fits envP c.core (toPInstr refs i) harena with hfit | ⟨a, ha⟩
      case inr => rw [ha]; exact pStepRel_oom _ a
      have hsim := simOK i cap env refs envP ⟨s.pc, s.stack⟩ c.core henv hcore hlen hfit
      simp only [catchErr]
      revert hsim
      cases exec1 env ⟨s.pc, s.stack⟩ i with
      | next st' =>
        cases stepInstr envP c.core (toPInstr refs i) with
        | next cc' => intro hsim; exact ⟨hsim, hres, herr, hhnd, hsl, hsf⟩
        | halt o a =>
          intro hsim
          cases o
          case outOfMemory => exact pStepRel_oom _ a
          all_goals simp [StepRel] at hsim
      | halt o =>
        cases o with
        | fault => intro _; exact pStepRel_fault _
        | outOfFuel => intro _; exact pStepRel_fault _
        | ok v =>
          cases stepInstr envP c.core (toPInstr refs i) with
          | next cc' => intro hsim; simp [StepRel] at hsim
          | halt o' a =>
            intro hsim
            cases o'
            case outOfMemory => exact pStepRel_oom _ a
            all_goals simp_all [StepRel, OutRel, ProgSem.lift, PStepRel, POutRel]
        | err e =>
          cases stepInstr envP c.core (toPInstr refs i) with
          | next cc' => intro hsim; simp [StepRel] at hsim
          | halt o' a =>
            intro hsim
            cases o' with
            | outOfMemory => exact pStepRel_oom _ a
            | err e' =>
              simp only [StepRel, OutRel] at hsim
              subst hsim
              simp only [ProgSem.lift, ProgSem.raise]
              cases hh : s.hnd with
              | none =>
                simp only [HndRel, hh] at hhnd
                simp [hhnd, PStepRel, POutRel]
              | some th =>
                obtain ⟨t, h⟩ := th
                simp only [HndRel, hh] at hhnd
                obtain ⟨h1, h2⟩ := hhnd
                have hsp : c.core.sp = s.stack.length := hcore.sp
                by_cases hle : h ≤ s.stack.length
                · simp only [hle, ↓reduceIte, h1, h2, hsp,
                    decide_true,
                    Nat.add_sub_cancel]
                  refine ⟨⟨rfl, by simp; omega, hcore.tsize, hcore.psize, ?_, ?_⟩, hres, rfl, rfl,
                    hsl, hsf⟩
                  · by_cases h0 : h = 0
                    · subst h0
                      simp only [beq_self_eq_true, ↓reduceIte, Nat.sub_zero, List.drop_length]
                      trivial
                    · have : (h == 0) = false := by simpa using h0
                      simp only [this, Bool.false_eq_true, ↓reduceIte]
                      exact stackRel_drop _ hcore.stack
                  · by_cases h0 : h = 0
                    · subst h0; simpa using hsl
                    · have : (h == 0) = false := by simpa using h0
                      simp only [this, Bool.false_eq_true, ↓reduceIte]
                      exact hcore.lits
                · simp only [hle, ↓reduceIte]; exact pStepRel_fault _
            | _ => simp_all [StepRel, OutRel]
    case true =>
      cases i <;> simp [exec1_stuck] at hst
      case setRes k =>
        simp only [ProgSem.pstepI, toPInstr, pstepInstr]
        rcases hs : s.stack with _ | ⟨v, rest⟩
        · exact pStepRel_fault _
        rcases v with ⟨⟨b⟩ | _ | _ | _⟩ | _ | _ | _
        all_goals try exact pStepRel_fault _
        by_cases hk : k < s.res.size
        · simp only [hk, ↓reduceIte]
          have hst' := hcore.stack
          rw [hs] at hst'
          obtain ⟨hb, -, hrest⟩ := hst'
          have hsp : c.core.sp = rest.length + 1 := by rw [hcore.sp, hs]; simp
          simp only [CellCorr] at hb
          refine ⟨⟨by simp [hpc], by simp [hsp], hcore.tsize, hcore.psize, hrest, hcore.lits⟩,
            ?_, herr, hhnd, hsl, hsf⟩
          simp only [hsp, Nat.add_sub_cancel, hb.2, hres]
          cases b <;> rfl
        · simp only [hk, ↓reduceIte]; exact pStepRel_fault _
      case setErr k =>
        simp only [ProgSem.pstepI, toPInstr, pstepInstr]
        by_cases hk : k < s.res.size
        · simp only [hk, ↓reduceIte]
          exact ⟨⟨by simp [hpc], hcore.sp, hcore.tsize, hcore.psize, hcore.stack, hcore.lits⟩,
            by simp [hres, herr], herr, hhnd, hsl, hsf⟩
        · simp only [hk, ↓reduceIte]; exact pStepRel_fault _
      case tryBeg t =>
        simp only [ProgSem.pstepI, toPInstr, pstepInstr]
        cases hh : s.hnd with
        | some _ => exact pStepRel_fault _
        | none =>
          exact ⟨⟨by simp [hpc], hcore.sp, hcore.tsize, hcore.psize, hcore.stack, hcore.lits⟩,
            hres, herr, ⟨rfl, hcore.sp⟩, hsl, hsf⟩
      case tryEnd =>
        simp only [ProgSem.pstepI, toPInstr, pstepInstr]
        refine ⟨⟨by simp [hpc], hcore.sp, hcore.tsize, hcore.psize, ?_, ?_⟩, hres, herr, rfl, hsl, hsf⟩
        · by_cases h0 : c.core.sp = 0
          · have hs0 : s.stack = [] := List.eq_nil_of_length_eq_zero (hcore.sp ▸ h0)
            simp only [h0, beq_self_eq_true, ↓reduceIte, hs0]; trivial
          · have : (c.core.sp == 0) = false := by simpa using h0
            simp only [this, Bool.false_eq_true, ↓reduceIte]; exact hcore.stack
        · by_cases h0 : c.core.sp = 0
          · simp only [h0, beq_self_eq_true, ↓reduceIte]; exact hsl
          · have : (c.core.sp == 0) = false := by simpa using h0
            simp only [this, Bool.false_eq_true, ↓reduceIte]; exact hcore.lits
      case pick d =>
        simp only [ProgSem.pstepI, toPInstr, pstepInstr]
        cases hv : s.stack.reverse[d]? with
        | none => exact pStepRel_fault _
        | some v =>
          have ⟨hcv, hcan⟩ := stackRel_pick hcore.stack hv
          refine ⟨?_, hres, herr, hhnd, hsl, hsf⟩
          have := rel_put (pc := s.pc + 1) hcore.tsize hcore.psize hlen hcore.stack hcore.lits hcv hcan
          rw [hcore.sp]
          simpa [hpc] using this
      case halt =>
        simp only [ProgSem.pstepI, toPInstr, pstepInstr]
        simp [PStepRel, POutRel, hres]

/-- A program step pushes at most one value. -/
public theorem pstep_stack_le {env : Env} {s s' : ProgSem.PState}
    (h : ProgSem.pstep env s = .next s') : s'.stack.length ≤ s.stack.length + 1 := by
  simp only [ProgSem.pstep] at h
  cases hi : env.prog[s.pc]? with
  | none => simp [hi] at h
  | some i =>
    simp only [hi] at h
    cases hst : exec1_stuck i
    case false =>
      rw [ProgSem.pstepI_core hst] at h
      have hstep : InstrSem.step env ⟨s.pc, s.stack⟩ = exec1 env ⟨s.pc, s.stack⟩ i := by
        simp [InstrSem.step, hi]
      revert h
      cases he : exec1 env ⟨s.pc, s.stack⟩ i with
      | next st' =>
        intro h
        simp only [ProgSem.lift, ProgSem.PStep.next.injEq] at h
        subst h
        have := step_stack_le (hstep.trans he)
        simpa using this
      | halt o =>
        cases o with
        | err e =>
          simp only [ProgSem.lift, ProgSem.raise]
          split
          · split
            · intro h; cases h; simp; omega
            · intro h; cases h
          · intro h; cases h
        | _ => simp [ProgSem.lift]
    case true =>
      cases i <;> simp [exec1_stuck] at hst
      all_goals simp only [ProgSem.pstepI] at h
      all_goals (repeat' split at h) <;> (try cases h) <;> simp_all <;> omega

/-- The program run of `n` steps from `s` keeps the stack below `cap` before
    every step. -/
public def PStackBounded (env : Env) (cap : Nat) : Nat → ProgSem.PState → Prop
  | 0, _ => True
  | n + 1, s =>
    s.stack.length < cap ∧
    match ProgSem.pstep env s with
    | .next s' => PStackBounded env cap n s'
    | .halt _ => True

public theorem pStackBounded_of_le (env : Env) (cap : Nat) :
    ∀ (n : Nat) (s : ProgSem.PState), s.stack.length + n ≤ cap → PStackBounded env cap n s
  | 0, _, _ => trivial
  | n + 1, s, h => by
    refine ⟨by omega, ?_⟩
    split
    · next s' hs =>
      have := pstep_stack_le hs
      exact pStackBounded_of_le env cap n s' (by omega)
    · trivial

/-- Lockstep: `n` program steps and `n` VM steps from related states end in
    related outcomes. -/
public theorem pexec_sim {cap : Nat} {env : Env} {refs : Array Ref} {envP : SemEnv}
    (henv : EnvRel env envP) (hprog : envP.prog = env.prog.map (toPInstr refs)) :
    ∀ (n : Nat) (s : ProgSem.PState) (c : PConfig), PRel cap env.lits refs s c →
      PStackBounded env cap n s → c.core.arena.data.size < UInt32.size →
      POutRel (ProgSem.pexec n env s) (Packed.pexec n envP c).1 (Packed.pexec n envP c).2 := by
  intro n
  induction n with
  | zero => intro s c _ _ _; simp [ProgSem.pexec, Packed.pexec, POutRel]
  | succ n ih =>
    intro s c hrel hb ha
    have hstep := pstep_sim henv hprog hrel hb.1 ha
    have hfit := pstep_fits envP c ha hrel.seedFits
    have hb2 := hb.2
    simp only [ProgSem.pexec, Packed.pexec]
    revert hstep hb2 hfit
    cases ProgSem.pstep env s with
    | next s' =>
      cases Packed.pstep envP c with
      | next c' =>
        intro hstep hfit hb2
        exact ih s' c' hstep hb2 (hfit c' rfl)
      | halt o a =>
        intro hstep
        cases o with
        | outOfMemory => intro _ _; exact pOutRel_oom _ _
        | _ => simp [PStepRel] at hstep
    | halt o =>
      cases o with
      | fault => intro _ _ _; simp [POutRel]
      | _ =>
        cases Packed.pstep envP c with
        | next c' => intro hstep; simp [PStepRel] at hstep
        | halt o' a =>
          intro hstep _ _
          cases o'
          case outOfMemory => dsimp only; exact pOutRel_oom _ _
          all_goals simpa [PStepRel] using hstep

/-- More fuel does not change a VM verdict. -/
public theorem pexec_add (env : SemEnv) :
    ∀ (n k : Nat) (c : PConfig), (Packed.pexec n env c).1 ≠ .outOfFuel →
      Packed.pexec (n + k) env c = Packed.pexec n env c := by
  intro n
  induction n with
  | zero => intro k c h; simp [Packed.pexec] at h
  | succ n ih =>
    intro k c h
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [Packed.pexec] at h ⊢
    split
    · next c' hs => rw [hs] at h; simp only at h; exact ih k c' h
    · rfl

/-- The VM's environment of a program on a request and a store. -/
@[expose] public def envPP (cp : CompiledProg) (req : Request) (store : Store) : SemEnv :=
  { prog := (toPackedProg cp).1, req, store }

/-- The executable VM on an assembled program produces the verdict of the
    program machine at fuel `cp.instrs.size`, or `outOfMemory`, unless that
    verdict is a fault. -/
public theorem prog_sim (cp : CompiledProg) (req : Request) (es : Entities) (store : Store)
    (henv : EnvRel (ProgSem.Env.ofProg cp req es) (envPP cp req store))
    (o : ProgSem.POut) (hrun : ProgSem.prun cp.instrs.size cp req es = o) (ho : o ≠ .outOfFuel) :
    POutRel o (runProgFull (toPackedProg cp).1 cp.nres req store (toPackedProg cp).2).1
      (runProgFull (toPackedProg cp).1 cp.nres req store (toPackedProg cp).2).2 := by
  rw [runProgFull_eq_semRunProg]
  simp only [semRunProg]
  by_cases hfits : ((toPackedProg cp).2.fits && withinLimits (toPackedProg cp).1 (toPackedProg cp).2) = true
  case neg => simp only [hfits, Bool.false_eq_true, ↓reduceIte]; exact pOutRel_oom _ _
  simp only [hfits, ↓reduceIte]
  have hseed := Arena.fits_lt (Bool.and_eq_true_iff.mp hfits).1
  have hsize : (toPackedProg cp).1.size = cp.instrs.size := by simp [toPackedProg]
  have hrel : PRel (stackCap (toPackedProg cp).1) cp.lits (seedLits cp.lits).2
      (ProgSem.PState.init cp.nres) (PConfig.init (toPackedProg cp).1 cp.nres (toPackedProg cp).2) := by
    refine ⟨⟨rfl, rfl, by simp [PConfig.init, ByteArray.size], by simp [PConfig.init], trivial, ?_⟩,
      rfl, rfl, rfl, ?_, hseed⟩
    · exact seedLits_lits cp.lits hseed
    · exact seedLits_lits cp.lits hseed
  have hprog : (envPP cp req store).prog =
      (ProgSem.Env.ofProg cp req es).prog.map (toPInstr (seedLits cp.lits).2) := rfl
  have hb : PStackBounded (ProgSem.Env.ofProg cp req es) (stackCap (toPackedProg cp).1)
      cp.instrs.size (ProgSem.PState.init cp.nres) :=
    pStackBounded_of_le _ _ _ _ (by simp [ProgSem.PState.init, stackCap, hsize])
  have hs := pexec_sim (cap := stackCap (toPackedProg cp).1) henv hprog _ _ _ hrel hb hseed
  simp only [ProgSem.prun] at hrun
  rw [hrun] at hs
  by_cases hf : o = .fault
  · subst hf; simp [POutRel]
  have hne : (Packed.pexec cp.instrs.size (envPP cp req store)
      (PConfig.init (toPackedProg cp).1 cp.nres (toPackedProg cp).2)).1 ≠ .outOfFuel := by
    intro h; rw [h] at hs; cases o <;> simp_all [POutRel]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show cp.instrs.size ≤ fuelBound (toPackedProg cp).1 by
    simp only [fuelBound, hsize]; omega)
  have : Packed.pexec (fuelBound (toPackedProg cp).1) { prog := (toPackedProg cp).1, req, store }
      (PConfig.init (toPackedProg cp).1 cp.nres (toPackedProg cp).2) =
      Packed.pexec (fuelBound (toPackedProg cp).1) (envPP cp req store)
        (PConfig.init (toPackedProg cp).1 cp.nres (toPackedProg cp).2) := rfl
  rw [this, hk, pexec_add _ _ k _ hne]
  exact hs

/-! ### Single-expression programs -/

theorem stepsTo_of_exec {env : Env} :
    ∀ (n : Nat) (s : State) {o : Outcome}, InstrSem.exec n env s = o → o ≠ .outOfFuel →
      ∃ m ≤ n, stepsTo env m s = .halt o
  | 0, s, o, h, ho => by simp [InstrSem.exec] at h; exact absurd h.symm ho
  | n + 1, s, o, h, ho => by
    simp only [InstrSem.exec] at h
    cases hs : InstrSem.step env s with
    | next s' =>
      rw [hs] at h
      obtain ⟨m, hm, h'⟩ := stepsTo_of_exec n s' h ho
      exact ⟨m + 1, by omega, by simp [stepsTo, hs, h']⟩
    | halt o' =>
      rw [hs] at h
      exact ⟨1, by omega, by simp [stepsTo, hs, h]⟩

/-- On a single-expression program (`compile`), the executable VM returns the
    verdict of the expression machine at fuel `c.instrs.size`, related by
    `OutRel`, unless that verdict is a fault. The expression run is a program
    run with no handler (`CedarxSpec/Thm/Semantics/Lift.lean`), which `prog_sim` relates to
    the VM. -/
public theorem run_sim_size (c : Compiled) (req : Request) (es : Entities) (store : Store)
    (henv : EnvRel (Env.of c req es) (envP c req store))
    (o : Outcome) (hrun : InstrSem.run c.instrs.size c req es = o) (ho : o ≠ .outOfFuel) :
    OutRel o (runFull (toPacked c).1 req store (toPacked c).2).1
      (runFull (toPacked c).1 req store (toPacked c).2).2 := by
  let cp : CompiledProg := { instrs := c.instrs, lits := c.lits, nres := 0 }
  have hpk : toPacked c = toPackedProg cp := rfl
  have henv' : EnvRel (ProgSem.Env.ofProg cp req es) (envPP cp req store) := by
    obtain ⟨h1, h2, h3, h4⟩ := henv
    exact ⟨h1, h2, h3, h4⟩
  have hfull : runFull (toPacked c).1 req store (toPacked c).2 =
      runProgFull (toPackedProg cp).1 cp.nres req store (toPackedProg cp).2 := by
    rw [hpk]; rfl
  rw [hfull]
  by_cases hf : o = .fault
  · subst hf; simp [OutRel]
  obtain ⟨m, hm, hst⟩ := stepsTo_of_exec _ _ hrun ho
  have hinit : (ProgSem.PState.init cp.nres).pc = (⟨0, []⟩ : State).pc ∧
      (ProgSem.PState.init cp.nres).stack = (⟨0, []⟩ : State).stack ++ [] := ⟨rfl, rfl⟩
  have hp : ∃ po, ProgSem.prun cp.instrs.size cp req es = po ∧ po ≠ .outOfFuel ∧
      ∀ x a, POutRel po x a → OutRel o x a := by
    cases o with
    | fault => exact absurd rfl hf
    | outOfFuel => exact absurd rfl ho
    | ok v =>
      have h := ProgSem.lift_ok (env := Env.of c req es) [] (ProgSem.PState.init cp.nres) hinit.1 hinit.2 hst
      refine ⟨.ok v, ?_, by simp, fun x a hx => ?_⟩
      · simp only [ProgSem.prun]
        rw [show cp.instrs.size = m + (cp.instrs.size - m) by simp [cp]; omega]
        exact ProgSem.pexec_of_pstepsTo_halt _ h
      · cases x <;> simp_all [POutRel, OutRel]
    | err e =>
      obtain ⟨m', hm', s', A, -, -, hh, h⟩ :=
        ProgSem.lift_err (env := Env.of c req es) [] (ProgSem.PState.init cp.nres) hinit.1 hinit.2 hst
      rw [ProgSem.raise_none (by rw [hh]; rfl)] at h
      refine ⟨.err e, ?_, by simp, fun x a hx => ?_⟩
      · simp only [ProgSem.prun]
        rw [show cp.instrs.size = m' + (cp.instrs.size - m') by simp [cp]; omega]
        exact ProgSem.pexec_of_pstepsTo_halt _ h
      · cases x <;> simp_all [POutRel, OutRel]
  obtain ⟨po, hpo, hne, hrel⟩ := hp
  exact hrel _ _ (prog_sim cp req es store henv' po hpo hne)

end Cedarx.Simulate
