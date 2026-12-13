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
  CedarcSpec.OptPassesBytecode — optimization passes on bytecode (`Level4`, `OptPasses.lean`).

  `Level4`'s `Sim` is `Refines` on the program machine (`prun`): wherever the old program has a
  verdict other than a fault, the new one has the same. Its `Inv` is `IR.FwdProg`: every step of
  the run increases the program counter (`Thm/Program/Forward.lean`). A peephole step changes
  instructions, and a deletion moves every later instruction, so the jump targets (`jmp`,
  `jmpIfFalse`, `jmpIfTrue`, the table and default of `jmpAct`) and the handler target of
  `tryBeg` have to be remapped. This file proves what such a step needs, for two cases:

  * `refines_replace`: one instruction replaced in place by another that has the same
    one-step effect at that position (same length, no target moves);
  * `Reloc del c c'`: `c'` is `c` with the positions `del` deleted and every target remapped
    by the number of positions kept below it (`posMap del`, which `Steps.prefixCounts`
    computes), where each deleted instruction is a no-op of the machine (`NoOp`: it steps to the
    next position and changes nothing else). `reloc_refines` and `reloc_fwd`: such a `c'` refines
    `c` and keeps `FwdProg`. `deleteAt_reloc`: `Steps.deleteAt del c` is such a `c'` for every
    `del` whose positions are no-ops, so a new deleting step only proves that its positions are
    no-ops.

  `dropNopJumps` (`Exec/Steps.lean`) is the one deleting step: it deletes every `jmp (pc + 1)`,
  the only instruction of `Instr` that is a no-op in general (`nopAt_noOp`); the assembler emits
  one for `T; jmp End; E:` when the else branch is empty (`Exec/Assemble.lean`). `progSteps` is
  the level 4 sequence of the compiler, `[dropNopJumpsStep]`, and `progSteps_run` says it is
  `Steps.progCode`, which `compileProg` calls between `IR.assemble` and `resolveHints`.

  The relation of the proof (`Rel`): the new program counter is `posMap del` of the old one, the
  stack, the slots and the last error are equal, and the handler target is remapped. A deleted
  instruction is a step of the old run with no step of the new one, so the new run needs no more
  fuel (`pexec_mono`).
-/
import CedarcSpec.OptPasses
import CedarcSpec.Thm.Program.Size

namespace Cedarc.OptPasses
open Cedar.Spec Cedarx Cedarx.ProgSem Cedarx.InstrSem
open Cedarc.Steps (cnt remapInstr keptList prefixCounts newPos deleteAt nopAt dropNopJumps progCode)
open Cedarc.IR (Agree isJump exec1_agree FwdProg keptList_succ keptList_length cnt_le)

/-! ### Fuel -/

/-- A run that ends with a verdict ends with it given more fuel. -/
theorem pexec_mono (env : Env) : ∀ (F : Nat) (s : PState) (o : POut), pexec F env s = o →
    o ≠ .outOfFuel → pexec (F + 1) env s = o
  | 0, s, o, h, ho => by simp [pexec] at h; exact absurd h.symm ho
  | F + 1, s, o, h, ho => by
    simp only [pexec] at h ⊢
    cases hs : pstep env s with
    | halt o' => rw [hs] at h; exact h
    | next s' => rw [hs] at h; exact pexec_mono env F s' o h ho

/-! ### Replacing one instruction by another with the same effect -/

theorem pstepI_prog (env : Env) (q : Program) (s : PState) (i : Instr) :
    pstepI { env with prog := q } s i = pstepI env s i := by
  cases i <;> rfl

/-- The program with the instruction at `p` replaced by `j` runs as the program does, if `j`
    has the same one-step effect as the instruction it replaces, at `p`. -/
theorem pexec_replace (c : CompiledProg) (p : Nat) (j i : Instr) (hi : c.instrs[p]? = some i)
    (h : ∀ (env : Env) (s : PState), s.pc = p → pstepI env s j = pstepI env s i)
    (req : Request) (es : Entities) :
    ∀ (F : Nat) (s : PState),
      pexec F (Env.ofProg { c with instrs := c.instrs.set! p j } req es) s =
        pexec F (Env.ofProg c req es) s
  | 0, _ => rfl
  | F + 1, s => by
    have hstep : pstep (Env.ofProg { c with instrs := c.instrs.set! p j } req es) s =
        pstep (Env.ofProg c req es) s := by
      unfold pstep
      by_cases hp : s.pc = p
      · have hset : (c.instrs.set! p j)[s.pc]? = some j := by
          subst hp
          have : s.pc < c.instrs.size := by
            by_contra hlt
            rw [Array.getElem?_eq_none (by omega)] at hi
            cases hi
          simp [Array.set!, Array.getElem?_set, this]
        have hi' : c.instrs[s.pc]? = some i := by rw [hp]; exact hi
        show (match (c.instrs.set! p j)[s.pc]? with
            | some i => pstepI (Env.ofProg { c with instrs := c.instrs.set! p j } req es) s i
            | none => .halt .fault) =
          match c.instrs[s.pc]? with
          | some i => pstepI (Env.ofProg c req es) s i
          | none => .halt .fault
        rw [hset, hi']
        exact (h _ s hp).trans (pstepI_prog (Env.ofProg c req es) _ s i).symm
      · show (match (c.instrs.set! p j)[s.pc]? with
            | some i => pstepI (Env.ofProg { c with instrs := c.instrs.set! p j } req es) s i
            | none => .halt .fault) =
          match c.instrs[s.pc]? with
          | some i => pstepI (Env.ofProg c req es) s i
          | none => .halt .fault
        have : (c.instrs.set! p j)[s.pc]? = c.instrs[s.pc]? := by
          simp [Array.set!, Array.getElem?_set, Ne.symm hp]
        rw [this]
        cases c.instrs[s.pc]? with
        | none => rfl
        | some i' => exact pstepI_prog (Env.ofProg c req es) _ s i'
    simp only [pexec, hstep]
    cases pstep (Env.ofProg c req es) s with
    | halt _ => rfl
    | next s' => exact pexec_replace c p j i hi h req es F s'

/-- Replacing one instruction by another with the same one-step effect keeps the verdicts. -/
theorem refines_replace (c : CompiledProg) (p : Nat) (j i : Instr) (hi : c.instrs[p]? = some i)
    (h : ∀ (env : Env) (s : PState), s.pc = p → pstepI env s j = pstepI env s i) :
    Level4.Sim () c { c with instrs := c.instrs.set! p j } := by
  intro req es o _ ⟨F, hF, ho⟩
  refine ⟨F, ?_, ho⟩
  unfold prun at hF ⊢
  rw [pexec_replace c p j i hi h req es F]
  exact hF

/-! ### The relocation of the machine state

For a map `f` of positions (`below`): the new state is the old one with the program counter
and the handler target mapped. -/

structure Rel (f : Nat → Nat) (s s' : PState) : Prop where
  pc : s'.pc = f s.pc
  stack : s'.stack = s.stack
  res : s'.res = s.res
  err : s'.err = s.err
  hnd : s'.hnd = s.hnd.map fun x => (f x.1, x.2)

/-- The results of one step of the old and of the new machine: related states, or the same end. -/
def RelStep (f : Nat → Nat) : PStep → PStep → Prop
  | .next t, .next t' => Rel f t t'
  | .halt o, .halt o' => o = o'
  | _, _ => False

theorem relStep_raise {f : Nat → Nat} {s s' : PState} (R : Rel f s s') (e : Error) :
    RelStep f (raise s e) (raise s' e) := by
  unfold raise
  rw [R.hnd, R.stack]
  cases hh : s.hnd with
  | none => exact rfl
  | some x =>
    obtain ⟨t, h⟩ := x
    simp only [Option.map_some]
    split
    · exact ⟨rfl, rfl, by simp [R.res], by simp [R.err], rfl⟩
    · exact rfl

theorem relStep_lift {f : Nat → Nat} {s s' : PState} (R : Rel f s s') (hk : f (s.pc + 1) = f s.pc + 1)
    {pc pc' : Nat} (hpc : pc = s.pc) (hpc' : pc' = s'.pc) {a b : StepResult}
    (hab : Agree pc pc' a b) : RelStep f (lift s a) (lift s' b) := by
  rcases hab with ⟨st, rfl, rfl⟩ | ⟨o, rfl, rfl⟩
  · subst hpc hpc'
    exact ⟨by simp [R.pc, hk], rfl, R.res, R.err, R.hnd⟩
  · cases o with
    | err e => exact relStep_raise R e
    | ok v => exact rfl
    | fault => exact rfl
    | outOfFuel => exact rfl

theorem actTarget_map (f : Nat → Nat) (lits : Array Lit) (a : EntityUID) :
    ∀ (tbl : List (Nat × Nat)) (d : Nat),
      actTarget lits a (tbl.map fun x => (x.1, f x.2)) (f d) = (actTarget lits a tbl d).map f
  | [], d => rfl
  | (l, t) :: tbl, d => by
    simp only [List.map_cons, actTarget]
    cases lits[l]? with
    | none => rfl
    | some lit =>
      cases lit <;> try rfl
      rename_i u
      by_cases hu : u = a
      · simp [hu]
      · simp [hu, actTarget_map f lits a tbl d]

theorem exec1_prog (env : Env) (q : Program) (s : State) (i : Instr) :
    exec1 { env with prog := q } s i = exec1 env s i := by
  cases i <;> rfl

/-- An instruction of the expression machine that is not a jump. -/
theorem pstepI_plain {f : Nat → Nat} {env : Env} (q : Program) {s s' : PState} (R : Rel f s s')
    (hk : f (s.pc + 1) = f s.pc + 1) (i : Instr) (hj : isJump i = false)
    (hst : exec1_stuck i = false) (hid : remapInstr f i = i) :
    RelStep f (pstepI env s i) (pstepI { env with prog := q } s' (remapInstr f i)) := by
  rw [hid, pstepI_core hst, pstepI_core hst]
  refine relStep_lift R hk rfl rfl ?_
  have := exec1_agree env i hj s.pc s'.pc s.stack
  rw [R.stack, exec1_prog env q ⟨s'.pc, s.stack⟩ i]
  exact this

/-- The new instruction does at the new state what the old one did at the old state. -/
theorem pstepI_reloc {f : Nat → Nat} {env : Env} (q : Program) {s s' : PState} (R : Rel f s s')
    (hk : f (s.pc + 1) = f s.pc + 1) (i : Instr) :
    RelStep f (pstepI env s i) (pstepI { env with prog := q } s' (remapInstr f i)) := by
  cases i with
  | jmp t => exact ⟨rfl, R.stack, R.res, R.err, R.hnd⟩
  | jmpIfFalse t =>
    simp only [remapInstr, pstepI, exec1, jumpIf, lift, R.stack]
    cases hs : s.stack with
    | nil => exact rfl
    | cons v rest =>
      match v with
      | .prim (.bool b) =>
        refine ⟨?_, rfl, R.res, R.err, R.hnd⟩
        simp only
        by_cases hb : (b == false) = true <;> simp [hb, R.pc, hk]
      | .prim (.int _) | .prim (.string _) | .prim (.entityUID _) | .set _ | .record _ | .ext _ => exact rfl
  | jmpIfTrue t =>
    simp only [remapInstr, pstepI, exec1, jumpIf, lift, R.stack]
    cases hs : s.stack with
    | nil => exact rfl
    | cons v rest =>
      match v with
      | .prim (.bool b) =>
        refine ⟨?_, rfl, R.res, R.err, R.hnd⟩
        simp only
        by_cases hb : (b == true) = true <;> simp [hb, R.pc, hk]
      | .prim (.int _) | .prim (.string _) | .prim (.entityUID _) | .set _ | .record _ | .ext _ => exact rfl
  | jmpAct v tbl d =>
    simp only [remapInstr, pstepI, exec1, lift]
    cases varUid env.req v with
    | none => exact rfl
    | some a =>
      simp only [actTarget_map]
      cases actTarget env.lits a tbl d with
      | none => exact rfl
      | some t => exact ⟨rfl, R.stack, R.res, R.err, R.hnd⟩
  | setRes k =>
    simp only [remapInstr, pstepI, R.stack, R.res]
    match hst : s.stack with
    | .prim (.bool b) :: rest =>
      simp only
      split
      · exact ⟨by simp [R.pc, hk], rfl, by simp [R.res], R.err, R.hnd⟩
      · exact rfl
    | [] => exact rfl
    | .prim (.int _) :: _ | .prim (.string _) :: _ | .prim (.entityUID _) :: _ | .set _ :: _
    | .record _ :: _ | .ext _ :: _ => exact rfl
  | setErr k =>
    simp only [remapInstr, pstepI, R.res]
    split
    · exact ⟨by simp [R.pc, hk], R.stack, by simp [R.res, R.err], R.err, R.hnd⟩
    · exact rfl
  | tryBeg t =>
    simp only [remapInstr, pstepI, R.hnd, R.stack]
    cases hh : s.hnd with
    | none => exact ⟨by simp [R.pc, hk], rfl, R.res, R.err, rfl⟩
    | some x => exact rfl
  | tryEnd => exact ⟨by simp [pstepI, R.pc, hk], R.stack, R.res, R.err, rfl⟩
  | pick d =>
    simp only [remapInstr, pstepI, R.stack]
    cases s.stack.reverse[d]? with
    | none => exact rfl
    | some v => exact ⟨by simp [R.pc, hk], by simp [R.stack], R.res, R.err, R.hnd⟩
  | halt => exact congrArg POut.done R.res.symm
  | pushBool _ | pushInt _ | pushNum _ _ | pushStr _ | pushUid _ | pushIp _ | loadVar _ | not | neg
  | isEmpty | isType _ | like _ | eq | less | lessEq | add | sub | mul | mem | contains
  | containsAll | containsAny | hasTag | getTag | getAttr _ _ | hasAttr _ | hasAttrs _ _ | mkSet _
  | mkRecord _ | ext _ | raise _ | dup _ | nip | ret =>
    exact pstepI_plain q R hk _ rfl rfl rfl

/-! ### Deleting positions -/

/-- The instruction `i` at `p` steps to the next position and changes nothing else. -/
def NoOp (i : Instr) (p : Nat) : Prop :=
  ∀ (env : Env) (s : PState), s.pc = p → pstepI env s i = .next { s with pc := p + 1 }

/-- The new position of the old position `t` when the positions `del` are deleted: the number of
    positions below `t` that are kept. -/
abbrev posMap (del : Nat → Bool) : Nat → Nat := cnt fun p => !del p

theorem posMap_zero (del : Nat → Bool) : posMap del 0 = 0 := rfl

theorem posMap_del {del : Nat → Bool} {p : Nat} (h : del p = true) :
    posMap del (p + 1) = posMap del p := by
  simp [posMap, cnt, h]

theorem posMap_keep {del : Nat → Bool} {p : Nat} (h : del p = false) :
    posMap del (p + 1) = posMap del p + 1 := by
  simp [posMap, cnt, h]

theorem cnt_mono (keep : Nat → Bool) {p : Nat} : ∀ {q : Nat}, p ≤ q → cnt keep p ≤ cnt keep q
  | 0, h => by rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | q + 1, h => by
    rcases Nat.lt_or_ge p (q + 1) with hl | hl
    · have := cnt_mono keep (p := p) (q := q) (by omega); simp only [cnt]; omega
    · rw [show p = q + 1 by omega]; exact Nat.le_refl _

/-- `c'` is `c` with the positions `del` deleted, each a no-op, and every target remapped. -/
structure Reloc (del : Nat → Bool) (c c' : CompiledProg) : Prop where
  lits : c'.lits = c.lits
  nres : c'.nres = c.nres
  nop : ∀ p, del p = true → ∃ i, c.instrs[p]? = some i ∧ NoOp i p
  get : ∀ q, del q = false →
    c'.instrs[posMap del q]? = c.instrs[q]?.map (remapInstr (posMap del))

theorem env_reloc {del : Nat → Bool} {c c' : CompiledProg} (hr : Reloc del c c') (req : Request)
    (es : Entities) : Env.ofProg c' req es = { Env.ofProg c req es with prog := c'.instrs } := by
  simp [Env.ofProg, hr.lits]

/-- A deleted position: the old machine steps over it, the new one does not move. -/
theorem reloc_skip {del : Nat → Bool} {c c' : CompiledProg} (hr : Reloc del c c') {req : Request}
    {es : Entities} {s s' : PState} (hd : del s.pc = true) (R : Rel (posMap del) s s') :
    pstep (Env.ofProg c req es) s = .next { s with pc := s.pc + 1 } ∧
      Rel (posMap del) { s with pc := s.pc + 1 } s' := by
  obtain ⟨i, hi, hn⟩ := hr.nop s.pc hd
  refine ⟨?_, ⟨by simp [R.pc, posMap_del hd], R.stack, R.res, R.err, R.hnd⟩⟩
  show (match c.instrs[s.pc]? with
    | some i => pstepI (Env.ofProg c req es) s i
    | none => .halt .fault) = _
  rw [hi]
  exact hn _ s rfl

/-- A kept position: the old and the new machine take related steps. -/
theorem reloc_kept {del : Nat → Bool} {c c' : CompiledProg} (hr : Reloc del c c') {req : Request}
    {es : Entities} {s s' : PState} (hd : del s.pc = false) (R : Rel (posMap del) s s') :
    RelStep (posMap del) (pstep (Env.ofProg c req es) s) (pstep (Env.ofProg c' req es) s') := by
  have hnew := hr.get s.pc hd
  rw [← R.pc] at hnew
  show RelStep (posMap del) (match c.instrs[s.pc]? with
      | some i => pstepI (Env.ofProg c req es) s i
      | none => .halt .fault)
    (match c'.instrs[s'.pc]? with
      | some i => pstepI (Env.ofProg c' req es) s' i
      | none => .halt .fault)
  rw [hnew]
  cases c.instrs[s.pc]? with
  | none => exact rfl
  | some i =>
    have := pstepI_reloc (env := Env.ofProg c req es) c'.instrs R (posMap_keep hd) i
    rw [← env_reloc hr] at this
    exact this

theorem pexec_reloc {del : Nat → Bool} {c c' : CompiledProg} (hr : Reloc del c c') (req : Request)
    (es : Entities) :
    ∀ (F : Nat) (s s' : PState) (o : POut), Rel (posMap del) s s' →
      pexec F (Env.ofProg c req es) s = o → o ≠ .outOfFuel → o ≠ .fault →
      pexec F (Env.ofProg c' req es) s' = o
  | 0, s, s', o, _, h, ho, _ => by simp [pexec] at h; exact absurd h.symm ho
  | F + 1, s, s', o, R, h, ho, hf => by
    cases hd : del s.pc
    · have rel := reloc_kept hr (req := req) (es := es) hd R
      simp only [pexec] at h ⊢
      cases hA : pstep (Env.ofProg c req es) s with
      | next t =>
        rw [hA] at h rel
        cases hB : pstep (Env.ofProg c' req es) s' with
        | next t' => rw [hB] at rel; exact pexec_reloc hr req es F t t' o rel h ho hf
        | halt o' => rw [hB] at rel; exact rel.elim
      | halt o1 =>
        rw [hA] at h rel
        cases hB : pstep (Env.ofProg c' req es) s' with
        | next t' => rw [hB] at rel; exact rel.elim
        | halt o' => rw [hB] at rel; simp only at h ⊢; rw [← rel]; exact h
    · obtain ⟨hs, R'⟩ := reloc_skip hr (req := req) (es := es) hd R
      simp only [pexec, hs] at h
      exact pexec_mono _ F s' o (pexec_reloc hr req es F _ s' o R' h ho hf) ho

theorem rel_init {del : Nat → Bool} {c c' : CompiledProg} (hr : Reloc del c c') :
    Rel (posMap del) (PState.init c.nres) (PState.init c'.nres) :=
  ⟨by simp [PState.init, posMap_zero], rfl, by simp [PState.init, hr.nres], rfl, rfl⟩

/-- The program with deleted no-ops has the verdicts of the old one: `Refines`. -/
theorem reloc_refines {del : Nat → Bool} {c c' : CompiledProg} (hr : Reloc del c c') :
    Level4.Sim () c c' := by
  intro req es o hf ⟨F, hF, ho⟩
  exact ⟨F, pexec_reloc hr req es F _ _ o (rel_init hr) hF ho hf, ho⟩

/-- From a state of the invariant of the old run, the old run steps over the deleted positions to
    a kept one, in the invariant and related to the same new state. -/
theorem reloc_advance {del : Nat → Bool} {c c' : CompiledProg} (hr : Reloc del c c')
    {ok : PState → Prop}
    (hok : ∀ (req : Request) (es : Entities) (s s' : PState), ok s →
      pstep (Env.ofProg c req es) s = .next s' → s.pc < s'.pc ∧ ok s')
    (req : Request) (es : Entities) (s' : PState) :
    ∀ (n : Nat) (s : PState), c.instrs.size - s.pc = n → ok s → Rel (posMap del) s s' →
      ∃ u, ok u ∧ Rel (posMap del) u s' ∧ del u.pc = false
  | n, s, hn, hs, R => by
    cases hd : del s.pc
    · exact ⟨s, hs, R, hd⟩
    · obtain ⟨hstep, R'⟩ := reloc_skip hr (req := req) (es := es) hd R
      obtain ⟨i, hi, -⟩ := hr.nop s.pc hd
      have hlt : s.pc < c.instrs.size := by
        by_contra hc
        rw [Array.getElem?_eq_none (by omega)] at hi; cases hi
      have := (hok req es s _ hs hstep).2
      exact reloc_advance hr hok req es s' (c.instrs.size - (s.pc + 1)) _ rfl this R'
  termination_by n => n
  decreasing_by omega

/-- Deleting no-ops keeps `FwdProg`: the new state is related to a state of the old invariant at
    a kept position, and the old step from there moves forward, so the new one does. -/
theorem reloc_fwd {del : Nat → Bool} {c c' : CompiledProg} (hr : Reloc del c c') (hc : FwdProg c) :
    FwdProg c' := by
  obtain ⟨ok, hinit, hok⟩ := hc
  refine ⟨fun s' => ∃ s, ok s ∧ Rel (posMap del) s s', ⟨_, hinit, rel_init hr⟩, ?_⟩
  rintro req es s' t' ⟨s, hs, R⟩ h
  obtain ⟨u, hu, Ru, hd⟩ := reloc_advance hr hok req es s' _ s rfl hs R
  have rel := reloc_kept hr (req := req) (es := es) hd Ru
  rw [h] at rel
  cases hA : pstep (Env.ofProg c req es) u with
  | halt o => rw [hA] at rel; exact rel.elim
  | next t =>
    rw [hA] at rel
    obtain ⟨hlt, ht⟩ := hok req es u t hu hA
    refine ⟨?_, t, ht, rel⟩
    rw [Ru.pc, rel.pc]
    have := cnt_mono (fun p => !del p) (show u.pc + 1 ≤ t.pc by omega)
    have h2 := posMap_keep hd
    simp only [posMap] at h2 ⊢
    omega

/-! ### The function -/

theorem cnt_lt {keep : Nat → Bool} : ∀ {n q : Nat}, q < n → keep q = true → cnt keep q < cnt keep n
  | 0, q, hq, _ => absurd hq (Nat.not_lt_zero _)
  | n + 1, q, hq, hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hlt | rfl
    · have := cnt_lt hlt hk
      simp only [cnt]; omega
    · simp [cnt, hk]

theorem keptList_get {β : Type} (keep : Nat → Bool) (h : Nat → β) :
    ∀ n q, q < n → keep q = true → (keptList keep h n)[cnt keep q]? = some (h q)
  | 0, q, hq, _ => absurd hq (Nat.not_lt_zero _)
  | n + 1, q, hq, hk => by
    rw [keptList_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hlt | rfl
    · rw [List.getElem?_append_left (by rw [keptList_length]; exact cnt_lt hlt hk)]
      exact keptList_get keep h n q hlt hk
    · rw [List.getElem?_append_right (by rw [keptList_length]; exact Nat.le_refl _)]
      simp [keptList_length, hk]

theorem cnt_add {keep : Nat → Bool} {n : Nat} (hn : ∀ p, n ≤ p → keep p = true) :
    ∀ k, cnt keep (n + k) = cnt keep n + k
  | 0 => rfl
  | k + 1 => by
    show cnt keep (n + k) + (if keep (n + k) then 1 else 0) = _
    rw [cnt_add hn k, hn (n + k) (by omega)]
    simp [Nat.add_assoc]

theorem cnt_ge {keep : Nat → Bool} {n : Nat} (hn : ∀ p, n ≤ p → keep p = true) :
    ∀ t, n ≤ t → cnt keep t = cnt keep n + (t - n) := by
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [cnt_add hn k]
  omega

theorem prefixCounts_eq (keep : Nat → Bool) : ∀ k,
    (List.range k).foldl (fun acc p => acc.push (acc.getD p 0 + if keep p then 1 else 0)) #[0] =
      ((List.range (k + 1)).map (cnt keep)).toArray
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, prefixCounts_eq keep k]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [List.range_succ (n := k + 1), List.map_append]
    simp only [List.map_cons, List.map_nil]
    have : (((List.range (k + 1)).map (cnt keep)).toArray).getD k 0 = cnt keep k := by
      simp [Array.getD, List.getElem?_map]
    rw [this, ← List.push_toArray]
    rfl

theorem newPos_eq (keep : Nat → Bool) (n : Nat) (hn : ∀ p, n ≤ p → keep p = true) :
    newPos (prefixCounts keep n) = cnt keep := by
  funext t
  unfold newPos prefixCounts
  rw [prefixCounts_eq keep n]
  by_cases ht : t < n + 1
  · simp [Array.getD, List.getElem?_map, ht]
  · rw [cnt_ge hn t (by omega)]
    simp [Array.getD, List.getElem?_map]
    omega

/-- The positions `del` are deleted from `c` by `deleteAt` if each is a no-op. -/
theorem deleteAt_reloc {del : Nat → Bool} {c : CompiledProg}
    (hnop : ∀ p, del p = true → ∃ i, c.instrs[p]? = some i ∧ NoOp i p) :
    Reloc del c (Steps.deleteAt del c) where
  lits := rfl
  nres := rfl
  nop := hnop
  get q hq := by
    have hge : ∀ p, c.instrs.size ≤ p → (fun p => !del p) p = true := fun p hp => by
      cases hd : del p
      · simp [hd]
      · obtain ⟨i, hi, -⟩ := hnop p hd
        rw [Array.getElem?_eq_none hp] at hi; cases hi
    simp only [Steps.deleteAt, newPos_eq _ _ hge, List.getElem?_toArray]
    by_cases hlt : q < c.instrs.size
    · have := keptList_get (fun p => !del p)
        (fun p => remapInstr (cnt fun p => !del p) (c.instrs.getD p default)) c.instrs.size q hlt
        (by simp [hq])
      rw [this]
      simp [Array.getD, hlt]
    · have hq' := cnt_ge hge q (by omega)
      rw [Array.getElem?_eq_none (by omega : c.instrs.size ≤ q), Option.map_none]
      apply List.getElem?_eq_none
      rw [keptList_length]
      simp only [posMap]
      omega

/-! ### `dropNopJumps` -/

/-- `jmp (p + 1)` at `p` is a no-op. -/
theorem nopAt_noOp {instrs : Array Instr} {p : Nat} (h : nopAt instrs p = true) :
    ∃ i, instrs[p]? = some i ∧ NoOp i p := by
  unfold nopAt at h
  split at h
  · rename_i t ht
    simp only [beq_iff_eq] at h
    subst h
    refine ⟨_, ht, fun env s hs => ?_⟩
    subst hs
    rfl
  · cases h

theorem dropNopJumps_reloc (c : CompiledProg) : Reloc (nopAt c.instrs) c (dropNopJumps c) :=
  deleteAt_reloc fun _ h => nopAt_noOp h

theorem refines_dropNopJumps (c : CompiledProg) : Level4.Sim () c (dropNopJumps c) :=
  reloc_refines (dropNopJumps_reloc c)

theorem dropNopJumps_fwd {c : CompiledProg} (h : FwdProg c) : FwdProg (dropNopJumps c) :=
  reloc_fwd (dropNopJumps_reloc c) h

/-- The step of level 4: delete the no-op jumps. -/
def dropNopJumpsStep : Step Level4 where
  run _ c := dropNopJumps c
  inv _ _ h := dropNopJumps_fwd h
  sim _ c _ := refines_dropNopJumps c

/-- Level 4, both paths: delete the no-op jumps. -/
def progSteps : Step Level4 := Step.pipeline Level4 [dropNopJumpsStep]

theorem progSteps_run (c : CompiledProg) : progSteps.run () c = progCode c := rfl

/-- The program `compileProg` packs: the assembled program after `progCode`. It moves forward
    and has the verdicts of the assembled program. -/
theorem progCode_ok {c : CompiledProg} (h : FwdProg c) :
    FwdProg (progCode c) ∧ Level4.Sim () c (progCode c) :=
  ⟨progSteps.inv () c h, progSteps.sim () c h⟩

/-! ### The assembled program of `compileProg` -/

theorem assembleProg_inv {nres : Nat} {c : IR.Code} {cp : CompiledProg}
    (h : assembleProg nres c = .ok cp) : ∃ cp₀, IR.assemble nres c = .ok cp₀ ∧ cp = progCode cp₀ := by
  unfold assembleProg at h
  simp only [bind, Except.bind] at h
  cases ha : IR.assemble nres c with
  | error e => rw [ha] at h; cases h
  | ok cp₀ => rw [ha] at h; cases h; exact ⟨cp₀, rfl, rfl⟩

/-- `IR.assemble_correct` for the program of `compileProg`: if the code halts with slots `r`
    from the initial frame, the program halts with `r` from the initial state, within as many
    steps as it has instructions. -/
theorem assembleProg_correct {c : IR.Code} {nres : Nat} {cp : CompiledProg}
    (h : assembleProg nres c = .ok cp) (req : Request) (es : Entities)
    (hl : ∀ cp' : CompiledProg, IR.LeavesOK (Env.ofProg cp' req es) c) {r : Array UInt8}
    (hr : c.exec req es false (IR.Frame.init nres) = .error (.halt r)) :
    prun cp.instrs.size cp req es = .done r := by
  obtain ⟨cp₀, ha, rfl⟩ := assembleProg_inv h
  have h₀ := IR.assemble_correct ha req es (hl cp₀) hr cp₀.instrs.size (Nat.le_refl _)
  obtain ⟨hfwd, hsim⟩ := progCode_ok (IR.assemble_forward ha)
  obtain ⟨F, hF, -⟩ := hsim req es _ (by simp) ⟨_, h₀, by simp⟩
  exact IR.prun_fwd hfwd hF (by simp) (by simp)

theorem assembleProg_nres {nres : Nat} {c : IR.Code} {cp : CompiledProg}
    (h : assembleProg nres c = .ok cp) : cp.nres = nres := by
  obtain ⟨cp₀, ha, rfl⟩ := assembleProg_inv h
  simp only [IR.assemble] at ha
  obtain ⟨x, -, ha⟩ := Cedarc.Compiler.except_bind_ok_iff.1 ha
  cases ha; rfl

theorem assembleProg_length {nres : Nat} {c : IR.Code} {cp : CompiledProg}
    (h : assembleProg nres c = .ok cp) : cp.instrs.size ≤ IR.bound c := by
  obtain ⟨cp₀, ha, rfl⟩ := assembleProg_inv h
  exact Nat.le_trans (IR.progCode_size cp₀) (IR.assemble_length ha)

end Cedarc.OptPasses
