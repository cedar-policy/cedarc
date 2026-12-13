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
  CedarxSpec.Thm.Semantics.Lift — running expression code inside a
  program.

  * `exec1_frame`: an instruction of the expression machine that does not get
    stuck on a stack `A` does the same on `A ++ C`, leaving `C` below what it
    pushes. The cells below the ones it pops are not read.
  * `pstepsTo`: run exactly `n` program steps (or stop at a halt).
  * `lift_next`, `lift_err`, `lift_ok`: an expression-machine run (`stepsTo`)
    from `⟨pc, A⟩` is a program-machine run from any state with that program
    counter and the stack `A ++ C`: it reaches the corresponding state, or
    raises the same error at a state whose stack is something on top of `C`,
    or returns the same value. The result slots, the handler and the error
    status do not change on the way.

  These are what lets the assembler's proof (`CedarcSpec/Thm/Program/Assemble.lean`) reuse
  the compiler's correctness for expressions (`CedarcSpec/Thm/Compiler/CompileCorrect.lean`),
  which is about the expression machine and an arbitrary stack below.
-/
module

public import CedarxSpec.Semantics.ProgSem
public import CedarxSpec.Thm.Semantics.Steps
import all CedarxSpec.Semantics.InstrSem
import all CedarxSpec.Semantics.ProgSem

namespace Cedarx.ProgSem

open Cedar.Spec
open Cedarx.InstrSem

/-! ### The frame lemma -/

/-- `r'` is `r` with `C` below the stack, or `r` is stuck. -/
public def Framed (C : List Value) : StepResult → StepResult → Prop
  | .next s, .next s'          => s'.pc = s.pc ∧ s'.stack = s.stack ++ C
  | .halt .fault, _            => True
  | .halt o, .halt o'          => o' = o
  | _, _                       => False

theorem framed_finish (C : List Value) {s s' : State} (h : s'.pc = s.pc) (rest : List Value)
    (r : Result Value) : Framed C (finish s rest r) (finish s' (rest ++ C) r) := by
  cases r with
  | ok v => simp [finish, Framed, h]
  | error e => cases e <;> simp [finish, Framed]

theorem popN_frame {n : Nat} {A C vs rest : List Value} (h : popN n A = some (vs, rest)) :
    popN n (A ++ C) = some (vs, rest ++ C) := by
  simp only [popN] at h ⊢
  split at h
  · rename_i hn
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.length_append, show n ≤ A.length + C.length by omega, ↓reduceIte,
      List.take_append_of_le_length hn, List.drop_append_of_le_length hn]
  · cases h

theorem framed_popN {n : Nat} {A : List Value} (C : List Value)
    (K : List Value → List Value → StepResult)
    (hK : ∀ vs rest, Framed C (K vs rest) (K vs (rest ++ C))) :
    Framed C (match popN n A with | some (vs, rest) => K vs rest | none => .halt .fault)
      (match popN n (A ++ C) with | some (vs, rest) => K vs rest | none => .halt .fault) := by
  cases h : popN n A with
  | none => simp [Framed]
  | some p =>
    obtain ⟨vs, rest⟩ := p
    rw [popN_frame h]
    exact hK vs rest

/-- The frame lemma. -/
public theorem exec1_frame (env : Env) (pc : Nat) (A C : List Value) (i : Instr) :
    Framed C (exec1 env ⟨pc, A⟩ i) (exec1 env ⟨pc, A ++ C⟩ i) := by
  cases i
  case pushStr l | pushUid l | pushIp l =>
    simp only [exec1, pushLit, push]
    split <;> simp [Framed]
  case jmp t => simp [exec1, Framed]
  case jmpAct v tbl d =>
    simp only [exec1]
    split
    · split <;> simp [Framed]
    · simp [Framed]
  case jmpIfFalse t | jmpIfTrue t =>
    simp only [exec1, jumpIf]
    rcases A with _ | ⟨v, A⟩
    · simp [Framed]
    · rcases v with ⟨⟨b⟩ | _ | _ | _⟩ | _ | _ | _ <;> simp [Framed]
  case not | neg | isEmpty | isType | like =>
    simp only [exec1, unary]
    rcases A with _ | ⟨v, A⟩
    · simp [Framed]
    · exact framed_finish C rfl _ _
  case eq | less | lessEq | add | sub | mul | mem | contains | containsAll | containsAny
      | hasTag | getTag =>
    simp only [exec1, binary]
    rcases A with _ | ⟨v₂, _ | ⟨v₁, A⟩⟩
    · simp [Framed]
    · simp [Framed]
    · exact framed_finish C rfl _ _
  case getAttr | hasAttr | hasAttrs =>
    simp only [exec1]
    rcases A with _ | ⟨v, A⟩
    · simp [Framed]
    · exact framed_finish C rfl _ _
  case mkSet n =>
    simp only [exec1]
    exact framed_popN C _ fun vs rest => by simp [Framed]
  case mkRecord ks =>
    simp only [exec1]
    exact framed_popN C _ fun vs rest => by simp [Framed]
  case ext op =>
    simp only [exec1]
    exact framed_popN C _ fun vs rest => framed_finish C rfl _ _
  case ret =>
    simp only [exec1]
    rcases A with _ | ⟨v, A⟩ <;> simp [Framed]
  case dup k =>
    simp only [exec1, push]
    cases h : A[k]? with
    | none => simp [Framed]
    | some v =>
      have hk : k < A.length := (List.getElem?_eq_some_iff.1 h).1
      rw [List.getElem?_append_left hk, h]
      simp [Framed]
  case nip =>
    simp only [exec1]
    rcases A with _ | ⟨v, _ | ⟨w, A⟩⟩ <;> simp [Framed]
  all_goals simp [exec1, push, Framed]

/-! ### Program steps -/

/-- Run exactly `n` program steps, stopping early at a halt. -/
@[expose] public def pstepsTo (env : Env) : Nat → PState → PStep
  | 0, s => .next s
  | n + 1, s =>
    match pstep env s with
    | .next s' => pstepsTo env n s'
    | .halt o => .halt o

public theorem pstepsTo_add (env : Env) :
    ∀ (m n : Nat) (s : PState), pstepsTo env (m + n) s =
      match pstepsTo env m s with
      | .next s' => pstepsTo env n s'
      | .halt o => .halt o
  | 0, n, s => by simp [pstepsTo]
  | m + 1, n, s => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [pstepsTo]
    split
    · exact pstepsTo_add env m n _
    · rfl

public theorem pstepsTo_trans {env : Env} {m n : Nat} {s s₁ : PState} {r : PStep}
    (h₁ : pstepsTo env m s = .next s₁) (h₂ : pstepsTo env n s₁ = r) :
    pstepsTo env (m + n) s = r := by
  rw [pstepsTo_add, h₁]; exact h₂

/-- One instruction, as a program step. -/
public theorem pstepsTo_one {env : Env} {s : PState} {i : Instr} (h : env.prog[s.pc]? = some i) :
    pstepsTo env 1 s = pstepI env s i := by
  simp only [pstepsTo, pstep, h]
  split <;> simp_all

public theorem pexec_of_pstepsTo_halt {env : Env} :
    ∀ {n : Nat} {s : PState} {o : POut} (k : Nat), pstepsTo env n s = .halt o →
      pexec (n + k) env s = o
  | 0, s, o, k, h => by simp [pstepsTo] at h
  | n + 1, s, o, k, h => by
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [pstepsTo] at h
    simp only [pexec]
    split at h
    · rename_i s₁ hs; rw [hs]; exact pexec_of_pstepsTo_halt k h
    · rename_i o' hs; rw [hs]; simpa using h

/-! ### Lifting expression runs -/

/-- The program state `s` with program counter `pc` and stack `A ++ C`. -/
@[expose] public def PState.move (s : PState) (pc : Nat) (stack : List Value) : PState :=
  { s with pc, stack }

theorem lift_step {env : Env} {C : List Value} {st : State} {r : StepResult}
    (h : InstrSem.step env st = r) :
    Framed C r (match env.prog[st.pc]? with
      | some i => exec1 env ⟨st.pc, st.stack ++ C⟩ i | none => .halt .fault) := by
  subst h
  simp only [InstrSem.step]
  cases env.prog[st.pc]? with
  | none => simp [Framed]
  | some i => exact exec1_frame env st.pc st.stack C i

/-- An expression-machine step that does not get stuck is a program step. -/
theorem pstep_of_step {env : Env} {s : PState} {C : List Value} {st : State}
    (hs : s.pc = st.pc ∧ s.stack = st.stack ++ C) :
    match InstrSem.step env st with
    | .next st' => pstep env s = .next (s.move st'.pc (st'.stack ++ C))
    | .halt (.err e) => ∃ s', s'.stack = st.stack ++ C ∧ s'.res = s.res ∧ s'.hnd = s.hnd ∧
        pstep env s = raise s' e
    | .halt (.ok v) => pstep env s = .halt (.ok v)
    | .halt _ => True := by
  have hf := lift_step (C := C) (st := st) (env := env) rfl
  simp only [pstep, hs.1]
  cases hi : env.prog[st.pc]? with
  | none => simp only [InstrSem.step, hi]
  | some i =>
    simp only [hi] at hf
    have hst : InstrSem.step env st = exec1 env st i := by simp [InstrSem.step, hi]
    dsimp only
    rw [hst] at hf ⊢
    cases hstuck : exec1_stuck i
    case true =>
      rw [exec1_of_stuck hstuck]; trivial
    case false =>
      rw [pstepI_core hstuck]
      have hstk : (⟨s.pc, s.stack⟩ : State) = ⟨st.pc, st.stack ++ C⟩ := by rw [hs.1, hs.2]
      rw [hstk]
      revert hf
      cases exec1 env st i with
      | next st' =>
        cases exec1 env ⟨st.pc, st.stack ++ C⟩ i with
        | next st'' =>
          intro hf; obtain ⟨h1, h2⟩ := hf
          simp [lift, PState.move, h1, h2]
        | halt _ => simp [Framed]
      | halt o =>
        cases o with
        | fault => intro _; trivial
        | err e =>
          cases exec1 env ⟨st.pc, st.stack ++ C⟩ i with
          | next _ => simp [Framed]
          | halt o' =>
            intro hf; simp only [Framed] at hf; subst hf
            exact ⟨{ s with stack := st.stack ++ C }, rfl, rfl, rfl, by simp [lift, raise, hs.2]⟩
        | ok v =>
          cases exec1 env ⟨st.pc, st.stack ++ C⟩ i with
          | next _ => simp [Framed]
          | halt o' =>
            intro hf; simp only [Framed] at hf; subst hf
            simp [lift]
        | outOfFuel => intro _; trivial

/-- An expression-machine run to a state is a program run to the corresponding
    state. -/
public theorem lift_next {env : Env} (C : List Value) :
    ∀ {n : Nat} {st st' : State} (s : PState), s.pc = st.pc → s.stack = st.stack ++ C →
      stepsTo env n st = .next st' → pstepsTo env n s = .next (s.move st'.pc (st'.stack ++ C))
  | 0, st, st', s, h1, h2, h => by
    simp only [stepsTo, StepResult.next.injEq] at h; subst h
    simp only [pstepsTo, PState.move]
    rw [← h1, ← h2]
  | n + 1, st, st', s, h1, h2, h => by
    have hp := pstep_of_step (env := env) ⟨h1, h2⟩
    simp only [stepsTo] at h
    simp only [pstepsTo]
    revert hp h
    cases InstrSem.step env st with
    | next st₁ =>
      intro h hp
      simp only at h hp
      rw [hp]
      have := lift_next C (s.move st₁.pc (st₁.stack ++ C)) rfl rfl h
      simpa [PState.move] using this
    | halt o => intro h _; simp at h

/-- An expression-machine run that raises `e` within `n` steps is a program run
    of at most `n` steps that raises `e` at a state whose stack has `C` at the
    bottom. -/
public theorem lift_err {env : Env} (C : List Value) {e : Error} :
    ∀ {n : Nat} {st : State} (s : PState), s.pc = st.pc → s.stack = st.stack ++ C →
      stepsTo env n st = .halt (.err e) →
      ∃ m ≤ n, ∃ s' A, s'.stack = A ++ C ∧ s'.res = s.res ∧ s'.hnd = s.hnd ∧
        pstepsTo env m s = raise s' e
  | 0, st, s, h1, h2, h => by simp [stepsTo] at h
  | n + 1, st, s, h1, h2, h => by
    have hp := pstep_of_step (env := env) ⟨h1, h2⟩
    simp only [stepsTo] at h
    revert hp h
    cases hs : InstrSem.step env st with
    | next st₁ =>
      intro h hp
      simp only at h hp
      obtain ⟨m, hm, s', A, h₁, h₂, h₃, h₄⟩ := lift_err C (s.move st₁.pc (st₁.stack ++ C)) rfl rfl h
      refine ⟨m + 1, by omega, s', A, h₁, h₂, h₃, ?_⟩
      simp only [pstepsTo, hp]
      exact h₄
    | halt o =>
      intro h hp
      simp only [StepResult.halt.injEq] at h
      subst h
      obtain ⟨s', h₁, h₂, h₃, h₄⟩ := hp
      refine ⟨1, by omega, s', st.stack, h₁, h₂, h₃, ?_⟩
      simp only [pstepsTo, h₄]
      cases raise s' e <;> rfl

/-- An expression-machine run that returns `v` is a program run that returns `v`. -/
public theorem lift_ok {env : Env} (C : List Value) {v : Value} :
    ∀ {n : Nat} {st : State} (s : PState), s.pc = st.pc → s.stack = st.stack ++ C →
      stepsTo env n st = .halt (.ok v) → pstepsTo env n s = .halt (.ok v)
  | 0, st, s, h1, h2, h => by simp [stepsTo] at h
  | n + 1, st, s, h1, h2, h => by
    have hp := pstep_of_step (env := env) ⟨h1, h2⟩
    simp only [stepsTo] at h
    simp only [pstepsTo]
    revert hp h
    cases hs : InstrSem.step env st with
    | next st₁ =>
      intro h hp
      simp only at h hp
      rw [hp]
      exact lift_ok C (s.move st₁.pc (st₁.stack ++ C)) rfl rfl h
    | halt o =>
      intro h hp
      simp only [StepResult.halt.injEq] at h
      subst h
      rw [hp]

/-- A raised error with the handler installed at a height not above `C`: the
    stack drops to the stack `C` dropped to that height. -/
public theorem raise_append {s : PState} {A C : List Value} {t h : Nat} {e : Error}
    (hs : s.stack = A ++ C) (hh : s.hnd = some (t, h)) (hle : h ≤ C.length) :
    raise s e = .next { pc := t, stack := C.drop (C.length - h), res := s.res, hnd := none,
                        err := errStatus e } := by
  simp only [raise, hh, hs, List.length_append, show h ≤ A.length + C.length by omega, ↓reduceIte]
  rw [show A.length + C.length - h = A.length + (C.length - h) by omega, List.drop_append]
  simp

/-- A raised error with no handler ends the run. -/
public theorem raise_none {s : PState} {e : Error} (hh : s.hnd = none) : raise s e = .halt (.err e) := by
  simp [raise, hh]

end Cedarx.ProgSem
