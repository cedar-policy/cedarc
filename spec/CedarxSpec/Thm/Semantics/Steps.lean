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
  Steps — runs of a fixed number of steps of the expression machine
  (`stepsTo`) and their relation to `exec`, and the placement of code in a
  program (`CodeAt`).
-/
module

public import CedarxSpec.Semantics.InstrSem
import all CedarxSpec.Semantics.InstrSem

namespace Cedarx.InstrSem

open Cedar.Spec

/-! ### Running a fixed number of steps -/

/-- Run exactly `n` steps, stopping early at a halt. -/
@[expose] public def stepsTo (env : Env) : Nat → State → StepResult
  | 0, s => .next s
  | n + 1, s =>
    match step env s with
    | .next s' => stepsTo env n s'
    | .halt o => .halt o

public theorem stepsTo_zero (env : Env) (s : State) : stepsTo env 0 s = .next s := rfl

public theorem stepsTo_succ (env : Env) (n : Nat) (s : State) :
    stepsTo env (n + 1) s =
      match step env s with
      | .next s' => stepsTo env n s'
      | .halt o => .halt o := rfl

public theorem stepsTo_add (env : Env) :
    ∀ (m n : Nat) (s : State), stepsTo env (m + n) s =
      match stepsTo env m s with
      | .next s' => stepsTo env n s'
      | .halt o => .halt o
  | 0, n, s => by simp [stepsTo]
  | m + 1, n, s => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [stepsTo]
    split
    · exact stepsTo_add env m n _
    · rfl

/-- `m` steps reaching `s₁`, then `n` steps from `s₁`. -/
public theorem stepsTo_trans {env : Env} {m n : Nat} {s s₁ : State} {r : StepResult}
    (h₁ : stepsTo env m s = .next s₁) (h₂ : stepsTo env n s₁ = r) :
    stepsTo env (m + n) s = r := by
  rw [stepsTo_add, h₁]; exact h₂

public theorem exec_of_stepsTo_next {env : Env} :
    ∀ {n : Nat} {s s' : State} (k : Nat), stepsTo env n s = .next s' →
      exec (n + k) env s = exec k env s'
  | 0, s, s', k, h => by
    simp only [stepsTo, StepResult.next.injEq] at h; subst h; simp
  | n + 1, s, s', k, h => by
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [stepsTo] at h
    simp only [exec]
    split at h
    · rename_i s₁ hs; rw [hs]; exact exec_of_stepsTo_next k h
    · cases h

public theorem exec_of_stepsTo_halt {env : Env} :
    ∀ {n : Nat} {s : State} {o : Outcome} (k : Nat), stepsTo env n s = .halt o →
      exec (n + k) env s = o
  | 0, s, o, k, h => by simp [stepsTo] at h
  | n + 1, s, o, k, h => by
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [stepsTo] at h
    simp only [exec]
    split at h
    · rename_i s₁ hs; rw [hs]; exact exec_of_stepsTo_halt k h
    · rename_i o' hs; rw [hs]; simpa using h

public theorem stepsTo_halt_mono {env : Env} {n m : Nat} {s : State} {o : Outcome}
    (h : stepsTo env n s = .halt o) (hle : n ≤ m) : stepsTo env m s = .halt o := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [stepsTo_add, h]

public theorem stepsTo_one {env : Env} {s : State} {i : Instr} (h : env.prog[s.pc]? = some i) :
    stepsTo env 1 s = exec1 env s i := by
  simp only [stepsTo, step, h]
  split <;> simp_all

/-- One step followed by `n` more. -/
public theorem stepsTo_succ_of {env : Env} {n : Nat} {s s₁ : State} {i : Instr}
    (hi : env.prog[s.pc]? = some i) (h₁ : exec1 env s i = .next s₁) :
    stepsTo env (n + 1) s = stepsTo env n s₁ := by
  simp [stepsTo, step, hi, h₁]

/-- A halting step. -/
public theorem stepsTo_succ_halt {env : Env} {n : Nat} {s : State} {i : Instr} {o : Outcome}
    (hi : env.prog[s.pc]? = some i) (h₁ : exec1 env s i = .halt o) :
    stepsTo env (n + 1) s = .halt o := by
  simp [stepsTo, step, hi, h₁]

/-- `run` of a compiled program from a halting `stepsTo`. -/
public theorem run_of_stepsTo_halt {c : Compiled} {req : Request} {es : Entities} {n : Nat}
    {o : Outcome} (k : Nat) (h : stepsTo (Env.of c req es) n { pc := 0, stack := [] } = .halt o) :
    run (n + k) c req es = o :=
  exec_of_stepsTo_halt k h

/-! ### Code placement -/

/-- `code` occupies `prog` from index `base`. -/
@[expose] public def CodeAt (prog : Program) (base : Nat) (code : List Instr) : Prop :=
  ∀ i (h : i < code.length), prog[base + i]? = some code[i]

public theorem CodeAt_nil (p : Program) (b : Nat) : CodeAt p b [] :=
  fun _ h => absurd h (Nat.not_lt_zero _)

public theorem CodeAt_append {p : Program} {b : Nat} {xs ys : List Instr} :
    CodeAt p b (xs ++ ys) ↔ CodeAt p b xs ∧ CodeAt p (b + xs.length) ys := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at this
    · have := h (xs.length + i) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa [Nat.add_assoc] using this
  · rintro ⟨h₁, h₂⟩ i hi
    by_cases hlt : i < xs.length
    · rw [List.getElem_append_left hlt]; exact h₁ i hlt
    · have hi' : i - xs.length < ys.length := by simp at hi; omega
      rw [List.getElem_append_right (by omega)]
      have := h₂ (i - xs.length) hi'
      rwa [show b + xs.length + (i - xs.length) = b + i by omega] at this

public theorem CodeAt_singleton {p : Program} {b : Nat} {i : Instr} :
    CodeAt p b [i] ↔ p[b]? = some i := by
  constructor
  · intro h; simpa using h 0 (by simp)
  · intro h j hj
    have : j = 0 := by simp at hj; omega
    subst this; simpa using h

public theorem CodeAt_cons {p : Program} {b : Nat} {i : Instr} {is : List Instr} :
    CodeAt p b (i :: is) ↔ p[b]? = some i ∧ CodeAt p (b + 1) is := by
  rw [show i :: is = [i] ++ is from rfl, CodeAt_append, CodeAt_singleton]; rfl

/-- A program holds its own instruction list at `0`. -/
public theorem CodeAt_toArray (code : List Instr) : CodeAt code.toArray 0 code := by
  intro i h; simp [h]

/-- Fetching from placed code. -/
public theorem CodeAt.get {p : Program} {b : Nat} {code : List Instr} (h : CodeAt p b code)
    {i : Nat} {x : Instr} (hx : code[i]? = some x) : p[b + i]? = some x := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  exact h i hi

end Cedarx.InstrSem
