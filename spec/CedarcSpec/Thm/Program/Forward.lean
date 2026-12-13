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
  CedarcSpec.Thm.Program.Forward — the assembled program only moves forward, so a run that
  ends ends within as many steps as the program has instructions.

  `FwdProg c` is a property of the run of the program machine on `c`: there is an invariant of
  the states (`ok`), true at the initial state, kept by every step, and every step from a state
  that satisfies it increases the program counter. `prun_fwd`: on such a program a run that ends
  with a verdict other than a fault ends with it at fuel `c.instrs.size`. This is the fuel at
  which `prog_sim` (`CedarxSpec/Thm/VM/ProgSim.lean`) runs the VM against the machine.

  `assemble_forward`: the assembled program is `FwdProg`. The proof is static: `SegOK b e l`
  says that the code `l` placed at `b` jumps forward, to at most `e`, and that every `tryBeg t`
  has its region in `l`, a `tryEnd` at `t - 2` with every jump between them to at most `t - 2`
  (`asm` emits `tryBeg H; b; tryEnd; jmp End; H: h`). The code of an expression is `SegOK`
  (`compileAtL_seg`, by the same induction as `compileAtL_length` of `Thm/Compiler/Size.lean`),
  and so is the code of each node of the structured code (`asmX_seg`). The invariant of the
  run (`InTry`) is that an installed handler `t` belongs to a `tryBeg t` whose region holds the
  program counter.

  Not a `module`, like `OptPasses*.lean`, which use it.
-/
import CedarcSpec.Thm.Program.Assemble
import CedarcSpec.Thm.Compiler.CompileRun

namespace Cedarc.IR
open Cedar.Spec Cedarx Cedarx.InstrSem Cedarx.ProgSem Cedarc.Compiler Cedarc.Merged

/-! ### The property of the run -/

/-- Every step of the run on `c` increases the program counter, from the states of an invariant
    `ok` that holds at the initial state and that every step keeps. -/
def FwdProg (c : CompiledProg) : Prop :=
  ∃ ok : PState → Prop, ok (PState.init c.nres) ∧
    ∀ (req : Request) (es : Entities) (s s' : PState), ok s →
      pstep (Env.ofProg c req es) s = .next s' → s.pc < s'.pc ∧ ok s'

theorem pexec_le (env : Env) : ∀ (F G : Nat) (s : PState) (o : POut), F ≤ G →
    pexec F env s = o → o ≠ .outOfFuel → pexec G env s = o
  | 0, _, s, o, _, h, ho => by simp [pexec] at h; exact absurd h.symm ho
  | F + 1, G + 1, s, o, hle, h, ho => by
    simp only [pexec] at h ⊢
    cases hs : pstep env s with
    | halt o' => rw [hs] at h; exact h
    | next s' => rw [hs] at h; exact pexec_le env F G s' o (by omega) h ho
  | _ + 1, 0, _, _, hle, _, _ => absurd hle (by omega)

/-- From a state of the invariant, a run that ends with a verdict other than a fault ends
    within `size - pc` steps: every step increases the program counter, and a state past the
    end faults. -/
theorem pexec_fwd {c : CompiledProg} {ok : PState → Prop}
    (hok : ∀ (req : Request) (es : Entities) (s s' : PState), ok s →
      pstep (Env.ofProg c req es) s = .next s' → s.pc < s'.pc ∧ ok s')
    (req : Request) (es : Entities) :
    ∀ (F : Nat) (s : PState) (o : POut), ok s → pexec F (Env.ofProg c req es) s = o →
      o ≠ .outOfFuel → o ≠ .fault → pexec (c.instrs.size - s.pc) (Env.ofProg c req es) s = o
  | 0, s, o, _, h, ho, _ => by simp [pexec] at h; exact absurd h.symm ho
  | F + 1, s, o, hs, h, ho, hf => by
    have hstep : pstep (Env.ofProg c req es) s = match c.instrs[s.pc]? with
        | some i => pstepI (Env.ofProg c req es) s i
        | none => .halt .fault := rfl
    have hlt : s.pc < c.instrs.size := by
      by_contra hge
      rw [Array.getElem?_eq_none (by omega)] at hstep
      simp only [pexec, hstep] at h
      exact hf h.symm
    obtain ⟨k, hk⟩ : ∃ k, c.instrs.size - s.pc = k + 1 := ⟨c.instrs.size - s.pc - 1, by omega⟩
    rw [hk]
    simp only [pexec] at h ⊢
    cases hp : pstep (Env.ofProg c req es) s with
    | halt o' => rw [hp] at h; exact h
    | next s' =>
      rw [hp] at h
      obtain ⟨hpc, hs'⟩ := hok req es s s' hs hp
      have := pexec_fwd hok req es F s' o hs' h ho hf
      exact pexec_le _ _ _ s' o (by omega) this ho

/-- On a program that moves forward, a run that ends with a verdict other than a fault ends
    with it at fuel `c.instrs.size`. -/
theorem prun_fwd {c : CompiledProg} (hc : FwdProg c) {F : Nat} {req : Request} {es : Entities}
    {o : POut} (h : prun F c req es = o) (ho : o ≠ .outOfFuel) (hf : o ≠ .fault) :
    prun c.instrs.size c req es = o := by
  obtain ⟨ok, hinit, hok⟩ := hc
  have := pexec_fwd hok req es F _ o hinit h ho hf
  simpa [prun, PState.init] using this

/-! ### Instructions -/

/-- The jump targets of an instruction. The handler target of `tryBeg` is not one. -/
def jumpTargets : Instr → List Nat
  | .jmp t | .jmpIfFalse t | .jmpIfTrue t => [t]
  | .jmpAct _ tbl d => d :: tbl.map (·.2)
  | _ => []

/-- An instruction with no target. -/
def isPlain : Instr → Bool
  | .jmp _ | .jmpIfFalse _ | .jmpIfTrue _ | .jmpAct .. | .tryBeg _ => false
  | _ => true

theorem actTarget_mem {lits : Array Lit} {a : EntityUID} :
    ∀ {tbl : List (Nat × Nat)} {d t : Nat}, actTarget lits a tbl d = some t → t = d ∨ t ∈ tbl.map (·.2)
  | [], d, t, h => by simp [actTarget] at h; exact .inl h.symm
  | (l, t') :: tbl, d, t, h => by
    simp only [actTarget] at h
    split at h
    · split at h
      · cases h; exact .inr (by simp)
      · rcases actTarget_mem h with h | h
        · exact .inl h
        · exact .inr (by simp [h])
    · cases h

/-! ### Code that moves forward -/

/-- The code `l`, with its first instruction at `b`: every jump goes forward, to at most `e`,
    and every `tryBeg t` at `k` has its region in `l`: a `tryEnd` at `t - 2`, and every jump of
    the region to at most `t - 2`. -/
structure SegOK (b e : Nat) (l : List Instr) : Prop where
  fwd : ∀ k i, l[k]? = some i → ∀ x ∈ jumpTargets i, b + k < x ∧ x ≤ e
  try_ : ∀ k t, l[k]? = some (.tryBeg t) → ∃ n, t = b + k + n + 3 ∧ l[k + n + 1]? = some .tryEnd ∧
    ∀ r i, k < r → r ≤ k + n + 1 → l[r]? = some i → ∀ x ∈ jumpTargets i, x ≤ b + k + n + 1

theorem lt_of_getElem? {α : Type} {l : List α} {k : Nat} {a : α} (h : l[k]? = some a) :
    k < l.length := by
  by_contra hk
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

theorem SegOK.nil (b e : Nat) : SegOK b e [] :=
  ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

theorem SegOK.weak {b e e' : Nat} {l : List Instr} (h : SegOK b e l) (he : e ≤ e') : SegOK b e' l :=
  ⟨fun k i hk x hx => let r := h.fwd k i hk x hx; ⟨r.1, by omega⟩, h.try_⟩

theorem SegOK.app {b b' e : Nat} {l₁ l₂ : List Instr} (h₁ : SegOK b e l₁) (h₂ : SegOK b' e l₂)
    (hb : b' = b + l₁.length) : SegOK b e (l₁ ++ l₂) := by
  subst hb
  constructor
  · intro k i hk x hx
    by_cases hl : k < l₁.length
    · rw [List.getElem?_append_left hl] at hk
      exact h₁.fwd k i hk x hx
    · rw [List.getElem?_append_right (by omega)] at hk
      have := h₂.fwd _ i hk x hx
      omega
  · intro k t hk
    by_cases hl : k < l₁.length
    · rw [List.getElem?_append_left hl] at hk
      obtain ⟨n, ht, he, hr⟩ := h₁.try_ k t hk
      have hn := lt_of_getElem? he
      refine ⟨n, ht, by rw [List.getElem?_append_left hn]; exact he, fun r i hr1 hr2 hri => ?_⟩
      rw [List.getElem?_append_left (by omega)] at hri
      exact hr r i hr1 hr2 hri
    · rw [List.getElem?_append_right (by omega)] at hk
      obtain ⟨n, ht, he, hr⟩ := h₂.try_ _ t hk
      refine ⟨n, by omega, ?_, fun r i hr1 hr2 hri => ?_⟩
      · rw [List.getElem?_append_right (by omega)]
        rw [show k + n + 1 - l₁.length = k - l₁.length + n + 1 by omega]; exact he
      · intro x hx
        rw [List.getElem?_append_right (by omega)] at hri
        have := hr (r - l₁.length) i (by omega) (by omega) hri x hx
        omega

theorem SegOK.one {b e : Nat} {i : Instr} (hj : ∀ x ∈ jumpTargets i, b < x ∧ x ≤ e)
    (ht : ∀ t, i ≠ .tryBeg t) : SegOK b e [i] := by
  constructor
  · intro k j hk x hx
    match k, hk with
    | 0, hk => simp at hk; subst hk; simpa using hj x hx
    | _ + 1, hk => simp at hk
  · intro k t hk
    match k, hk with
    | 0, hk => simp at hk; exact absurd hk (ht t)
    | _ + 1, hk => simp at hk

theorem SegOK.plain {b e : Nat} {i : Instr} (h : isPlain i = true) : SegOK b e [i] := by
  refine SegOK.one (fun x hx => ?_) (fun t ht => ?_)
  · cases i <;> simp [isPlain, jumpTargets] at h hx
  · subst ht; simp [isPlain] at h

/-- A `tryBeg` whose region is the code `xi`, then its `tryEnd`, then `rest`. -/
theorem SegOK.try {b e : Nat} {xi rest : List Instr} (hx : SegOK (b + 1) (b + 1 + xi.length) xi)
    (hr : SegOK (b + 1 + xi.length + 1) e rest) (he : b + 1 + xi.length ≤ e) :
    SegOK b e (.tryBeg (b + xi.length + 3) :: (xi ++ (.tryEnd :: rest))) := by
  have htl : SegOK (b + 1) e (xi ++ (.tryEnd :: rest)) :=
    (hx.weak he).app (SegOK.app (SegOK.plain rfl) hr (by simp)) rfl
  constructor
  · intro k i hk x hx'
    match k, hk with
    | 0, hk => simp at hk; subst hk; simp [jumpTargets] at hx'
    | k + 1, hk =>
      have := htl.fwd k i (by simpa using hk) x hx'
      omega
  · intro k t hk
    match k, hk with
    | 0, hk =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Instr.tryBeg.injEq] at hk
      subst hk
      refine ⟨xi.length, by omega, by simp, fun r i hr1 hr2 hri => ?_⟩
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      simp only [List.getElem?_cons_succ] at hri
      by_cases hl : r < xi.length
      · rw [List.getElem?_append_left hl] at hri
        intro x hx'
        have := hx.fwd r i hri x hx'
        omega
      · rw [List.getElem?_append_right (by omega), show r - xi.length = 0 by omega] at hri
        simp at hri; subst hri; simp [jumpTargets]
    | k + 1, hk =>
      simp only [List.getElem?_cons_succ] at hk
      obtain ⟨n, ht, he', hr'⟩ := htl.try_ k t hk
      refine ⟨n, by omega, by simpa [show k + 1 + n + 1 = (k + n + 1) + 1 by omega] using he',
        fun r i hr1 hr2 hri => ?_⟩
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      simp only [List.getElem?_cons_succ] at hri
      intro x hx'
      have := hr' r i (by omega) (by omega) hri x hx'
      omega

/-- Code with no target. -/
theorem SegOK.plains {b e : Nat} : ∀ {l : List Instr}, l.all isPlain = true → SegOK b e l
  | [], _ => SegOK.nil b e
  | i :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact (SegOK.plain (b := b) (e := e) h.1).app (SegOK.plains h.2) rfl

/-- A jump to `x` at `b`, forward to at most `e`. -/
theorem SegOK.jmp {b e x : Nat} (hx : b < x) (he : x ≤ e) : SegOK b e [.jmp x] :=
  SegOK.one (fun y hy => by simp only [jumpTargets, List.mem_singleton] at hy; subst hy; exact ⟨hx, he⟩)
    (fun _ h => by cases h)

theorem SegOK.jmpIfFalse {b e x : Nat} (hx : b < x) (he : x ≤ e) : SegOK b e [.jmpIfFalse x] :=
  SegOK.one (fun y hy => by simp only [jumpTargets, List.mem_singleton] at hy; subst hy; exact ⟨hx, he⟩)
    (fun _ h => by cases h)

/-- Arithmetic on the lengths of the pieces of code. -/
macro "lenω" : tactic => `(tactic| ((try simp only [List.length_append, List.length_cons,
  List.length_nil, List.length_map, fill_length, condLeaf_length, List.length_singleton] at *) <;> omega))

/-! ### The code of an expression -/

/-- The code `l` at `b`, to its end. -/
abbrev Fwd (b : Nat) (l : List Instr) : Prop := SegOK b (b + l.length) l

theorem condLeaf_seg {b l : Nat} {mi : List Instr} {on : Bool} (h : Fwd b mi)
    (hl : b + mi.length + 1 ≤ l) : SegOK b l (Compiler.fill l (condLeaf mi on)) := by
  rw [fill_condLeaf]
  refine (h.weak (by omega)).app (SegOK.one (b := b + mi.length) (fun x hx => ?_) (fun t ht => ?_)) rfl
  · cases on <;> simp [jumpTargets] at hx <;> subst hx <;> omega
  · cases on <;> simp at ht

theorem extOps_plain {f : ExtFun} {n : Nat} {ops : List Instr} (h : extOps f n = some ops) :
    ops.all isPlain = true := by
  cases f <;> simp [extOps] at h <;> subst h <;> rfl

theorem compileListL_seg :
    ∀ {xs : List MTypedExpr} {base : Nat} {lits : Array Lit} {ctx : SCtx} {bodies : List (List Instr)}
      {base' : Nat} {lits' : Array Lit},
      (∀ x ∈ xs, ∀ (lits : Array Lit) base (ctx : SCtx) lits' (code : List Instr),
        compileAtL lits base x ctx = .ok (lits', code) → Fwd base code) →
      compileListL xs base lits ctx = .ok (bodies, base', lits') → Fwd base bodies.flatten
  | [], base, lits, ctx, bodies, base', lits', _, h => by
    rw [compileListL_nil] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    exact SegOK.nil _ _
  | x :: xs, base, lits, ctx, bodies, base', lits', hx, h => by
    obtain ⟨l₁, b, h₁, bs, h₂, rfl⟩ := compileListL_cons_ok.1 h
    have p₁ := hx x (by simp) _ _ _ _ _ h₁
    have p₂ := compileListL_seg (fun y hy => hx y (by simp [hy])) h₂
    simp only [List.flatten_cons]
    exact (p₁.weak (by lenω)).app (p₂.weak (by lenω)) rfl

mutual

theorem compileAtL_seg :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit} {code : List Instr},
      compileAtL lits base m ctx = .ok (lits', code) → Fwd base code
  | m, lits, base, ctx, lits', code, h => by
    by_cases hd : m.deadEverywhere = true
    · rw [compileAtL_dead hd] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact SegOK.plain rfl
    replace hd : m.deadEverywhere = false := by simpa using hd
    cases hf : Compiler.foldB m with
    | some b =>
      rw [compileAtL_fold hd hf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact SegOK.plain rfl
    | none =>
    cases hl : lookupS ctx (MTypedExpr.untyped m) with
    | some k =>
      rw [compileAtL_hit hd hf hl] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact SegOK.plain rfl
    | none =>
      rw [compileAtL_miss hd hf hl] at h
      exact bindThenL_seg (fun s hs => leftPath_lt (candsL_sub hs)) h
  termination_by m => (sizeOf m, 2, 0)

/-- Jumping code: with its holes filled with any `l` at or past its end. -/
theorem condAtL_seg :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {on : Bool} {lits' : Array Lit}
      {code : List Compiler.Slot},
      condAtL lits base m ctx on = .ok (lits', code) →
      ∀ l, base + code.length ≤ l → SegOK base l (Compiler.fill l code)
  | m, lits, base, ctx, on, lits', code, h => by
    match m, h with
    | .and a b _, h =>
      rcases condAtL_and_ok.1 h with ⟨_, _, ai, h₁, bi, h₂, rfl⟩ | ⟨-, _, h₁, rfl⟩
      · intro l hl
        have p₁ := condAtL_seg h₁
        have p₂ := condAtL_seg h₂
        cases on
        · simp only [Bool.false_eq_true, ↓reduceIte, fill_append] at hl ⊢
          exact (p₁ l (by lenω)).app (p₂ l (by lenω)) (by lenω)
        · simp only [↓reduceIte, fill_append, fill_ins] at hl ⊢
          exact ((p₁ _ (by lenω)).weak (by lenω)).app (p₂ l (by lenω)) (by lenω)
      · intro l hl
        exact condLeaf_seg (compileAtL_seg h₁) (by lenω)
    | .or a b _, h =>
      rcases condAtL_or_ok.1 h with ⟨_, _, ai, h₁, bi, h₂, rfl⟩ | ⟨-, _, h₁, rfl⟩
      · intro l hl
        have p₁ := condAtL_seg h₁
        have p₂ := condAtL_seg h₂
        cases on
        · simp only [Bool.false_eq_true, ↓reduceIte, fill_append, fill_ins] at hl ⊢
          exact ((p₁ _ (by lenω)).weak (by lenω)).app (p₂ l (by lenω)) (by lenω)
        · simp only [↓reduceIte, fill_append] at hl ⊢
          exact (p₁ l (by lenω)).app (p₂ l (by lenω)) (by lenω)
      · intro l hl
        exact condLeaf_seg (compileAtL_seg h₁) (by lenω)
    | .lit _ _, h | .var _ _, h | .ite _ _ _ _, h | .unaryApp _ _ _, h | .binaryApp _ _ _ _, h
    | .getAttr _ _ _, h | .hasAttr _ _ _, h | .extHasAttr _ _ _ _, h | .set _ _, h
    | .record _ _, h | .call _ _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := (condAtL_leaf_ok (fun _ _ _ => ⟨by simp, by simp⟩)).1 h
      intro l hl
      exact condLeaf_seg (compileAtL_seg h₁) (by lenω)
  termination_by m => (sizeOf m, 4, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; simp; omega)

theorem bindThenL_seg :
    ∀ {cs : List MTypedExpr} {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx}
      {lits' : Array Lit} {code : List Instr}, (∀ s ∈ cs, sizeOf s < sizeOf m) →
      bindThenL cs lits base m ctx = .ok (lits', code) → Fwd base code
  | [], m, lits, base, ctx, lits', code, _, h => by
    rw [bindThenL_nil] at h
    exact nodeL_seg h
  | s :: ss, m, lits, base, ctx, lits', code, hcs, h => by
    obtain ⟨_, si, h₁, ri, h₂, rfl⟩ := bindThenL_cons_ok.1 h
    have p₁ := compileAtL_seg h₁
    have p₂ := bindThenL_seg (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) h₂
    exact (((p₁.weak (by lenω)).app (p₂.weak (by lenω)) rfl).app (SegOK.plain rfl) rfl)
  termination_by cs m => (sizeOf m, 1, cs.length)
  decreasing_by
    · apply Prod.Lex.right; apply Prod.Lex.left; decide
    · apply Prod.Lex.left; exact hcs s (by simp)
    · apply Prod.Lex.right; apply Prod.Lex.right; simp

theorem nodeL_seg :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit} {code : List Instr},
      nodeL lits base m ctx = .ok (lits', code) → Fwd base code
  | m, lits, base, ctx, lits', code, h => by
    match m, h with
    | .lit (.bool _) _, h =>
      rw [nodeL_lit_bool] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact SegOK.plain rfl
    | .lit (.int _) _, h =>
      rw [nodeL_lit_int] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact SegOK.plain rfl
    | .lit (.string _) _, h =>
      rw [nodeL_lit_string] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact SegOK.plain rfl
    | .lit (.entityUID _) _, h =>
      rw [nodeL_lit_entityUID] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact SegOK.plain rfl
    | .var _ _, h =>
      rw [nodeL_var] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact SegOK.plain rfl
    | .ite a b d _, h =>
      rcases nodeL_ite_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₂⟩ | ⟨-, -, _, ci, h₁, _, ti, h₂, ei, h₃, rfl⟩
      · exact compileAtL_seg h₂
      · exact compileAtL_seg h₂
      · exact ((((condAtL_seg h₁ _ (by lenω)).weak (by lenω)).app
          ((compileAtL_seg h₂).weak (by lenω)) (by lenω)).app
          (SegOK.jmp (b := base + ci.length + ti.length) (by lenω) (by lenω)) (by lenω)).app
          ((compileAtL_seg h₃).weak (by lenω)) (by lenω)
    | .and a b _, h =>
      rcases nodeL_and_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, ai, h₁, bi, h₂, rfl⟩
      · exact compileAtL_seg h₂
      · exact compileAtL_seg h₁
      · exact ((((condAtL_seg h₁ (base + ai.length + bi.length + 1) (by lenω)).weak (by lenω)).app
          ((compileAtL_seg h₂).weak (by lenω)) (by lenω)).app
          (SegOK.jmp (b := base + ai.length + bi.length) (by lenω) (by lenω)) (by lenω)).app
          (SegOK.plain (b := base + ai.length + bi.length + 1) rfl) (by lenω)
    | .or a b _, h =>
      rcases nodeL_or_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, ai, h₁, bi, h₂, rfl⟩
      · exact compileAtL_seg h₂
      · exact compileAtL_seg h₁
      · exact ((((condAtL_seg h₁ (base + ai.length + bi.length + 1) (by lenω)).weak (by lenω)).app
          ((compileAtL_seg h₂).weak (by lenω)) (by lenω)).app
          (SegOK.jmp (b := base + ai.length + bi.length) (by lenω) (by lenω)) (by lenω)).app
          (SegOK.plain (b := base + ai.length + bi.length + 1) rfl) (by lenω)
    | .unaryApp op e _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_unaryApp_ok.1 h
      exact ((compileAtL_seg h₁).weak (by lenω)).app (SegOK.plain (by cases op <;> rfl)) rfl
    | .binaryApp op a b _, h =>
      obtain ⟨_, ai, h₁, bi, h₂, rfl⟩ := nodeL_binaryApp_ok.1 h
      exact (((compileAtL_seg h₁).weak (by lenω)).app ((compileAtL_seg h₂).weak (by lenω)) rfl).app
        (SegOK.plain (by cases op <;> rfl)) rfl
    | .getAttr e _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_getAttr_ok.1 h
      exact ((compileAtL_seg h₁).weak (by lenω)).app (SegOK.plain rfl) rfl
    | .hasAttr e _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_hasAttr_ok.1 h
      exact ((compileAtL_seg h₁).weak (by lenω)).app (SegOK.plain rfl) rfl
    | .extHasAttr e _ _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_extHasAttr_ok.1 h
      exact ((compileAtL_seg h₁).weak (by lenω)).app (SegOK.plain rfl) rfl
    | .set xs _, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_set_ok.1 h
      have := compileListL_seg (fun x hx _ _ _ _ _ hc => compileAtL_seg hc) h₁
      exact (this.weak (by lenω)).app (SegOK.plain rfl) rfl
    | .record axs _, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_record_ok.1 h
      have := compileListL_seg (fun x hx _ _ _ _ _ hc => ?_) h₁
      · exact (this.weak (by lenω)).app (SegOK.plain rfl) rfl
      · obtain ⟨⟨a, x⟩, hp, rfl⟩ := List.mem_map.1 hx
        exact compileAtL_seg hc
    | .call xfn args _, h =>
      cases hops : extOps xfn args.length with
      | some ops =>
        obtain ⟨_, _, h₁, rfl⟩ := (nodeL_call_ext_ok hops).1 h
        have := compileListL_seg (fun x hx _ _ _ _ _ hc => compileAtL_seg hc) h₁
        exact (this.weak (by lenω)).app (SegOK.plains (extOps_plain hops)) rfl
      | none =>
        obtain ⟨s, ty', rfl⟩ := nodeL_call_ctor_args hops h
        cases xfn <;> simp only [extOps, reduceCtorEq] at hops <;>
          first
          | (obtain ⟨_, _, -, rfl⟩ := nodeL_decimal_ok.1 h; exact SegOK.plain rfl)
          | (obtain ⟨_, _, -, rfl⟩ := nodeL_datetime_ok.1 h; exact SegOK.plain rfl)
          | (obtain ⟨_, _, -, rfl⟩ := nodeL_duration_ok.1 h; exact SegOK.plain rfl)
          | (obtain ⟨_, _, -, rfl⟩ := nodeL_ip_ok.1 h; exact SegOK.plain rfl)
  termination_by m => (sizeOf m, 0, 0)
  decreasing_by
    all_goals simp_wf
    all_goals apply Prod.Lex.left
    all_goals
      first
      | omega
      | (have := List.sizeOf_lt_of_mem hx; omega)
      | (have := List.sizeOf_lt_of_mem hp
         simp only [Prod.mk.sizeOf_spec] at this
         omega)

end

theorem compileExpr_seg {lits lits' : Array Lit} {base : Nat} {m : MTypedExpr} {code : List Instr}
    (h : compileExpr lits base m = .ok (lits', code)) : Fwd base code :=
  compileAtL_seg (ctx := []) h

/-! ### The code of the structured code -/

theorem withHead_seg {lits : Array Lit} {c : Code} {tbl : List (Nat × Nat)} {d a e : Nat}
    {body : List Instr} (hb : SegOK (a + headLen c) e body)
    (ht : ∀ x ∈ tbl, a + headLen c ≤ x.2 ∧ x.2 ≤ e) (hd : a + headLen c ≤ d ∧ d ≤ e) :
    SegOK a e (withHead lits c tbl d body) := by
  cases c with
  | uidIn v us t el =>
    simp only [headLen] at hb ht hd
    show SegOK a e ([.jmpAct v (canonTbl lits tbl) d] ++ body)
    refine SegOK.app (SegOK.one (fun x hx => ?_) (fun _ h => by cases h)) hb (by simp)
    simp only [jumpTargets, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · omega
    · have := ht y (mem_canonTbl hy); omega
  | _ => simpa [withHead, headLen] using hb

/-- What `asmX` returns from `b`: its body moves forward, to at most its end, and its table and
    default are in the body or at its end. -/
def AsmXOK (b : Nat) (tbl : List (Nat × Nat)) (d : Nat) (body : List Instr) : Prop :=
  Fwd b body ∧ (∀ x ∈ tbl, b ≤ x.2 ∧ x.2 ≤ b + body.length) ∧ b ≤ d ∧ d ≤ b + body.length

theorem withHead_length (lits : Array Lit) (c : Code) (tbl : List (Nat × Nat)) (d : Nat)
    (body : List Instr) : (withHead lits c tbl d body).length = body.length + headLen c := by
  cases c <;> simp [withHead, headLen]

theorem AsmXOK.head {lits : Array Lit} {c : Code} {a : Nat} {tbl : List (Nat × Nat)} {d : Nat}
    {body : List Instr} (h : AsmXOK (a + headLen c) tbl d body) :
    Fwd a (withHead lits c tbl d body) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [Fwd, withHead_length]
  exact withHead_seg (h1.weak (by omega)) (fun x hx => let r := h2 x hx; ⟨r.1, by have := r.2; omega⟩)
    ⟨h3, by omega⟩

theorem AsmXOK.plain {b : Nat} {body : List Instr} (h : body.all isPlain = true) :
    AsmXOK b [] b body := ⟨SegOK.plains h, by simp, Nat.le_refl _, by omega⟩

theorem asmX_seg :
    ∀ (c : Code) {lits : Array Lit} {b : Nat} {lits' : Array Lit} {tbl : List (Nat × Nat)}
      {d : Nat} {body : List Instr},
      asmX lits b c = .ok (lits', tbl, d, body) → AsmXOK b tbl d body
  | .expr m, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    exact ⟨compileExpr_seg h₁, by simp, Nat.le_refl _, by omega⟩
  | .actionEq uid, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    exact AsmXOK.plain rfl
  | .lit _, _, _, _, _, _, _, h | .pick _, _, _, _, _, _, _, h | .setRes _, _, _, _, _, _, _, h
  | .setErr _, _, _, _, _, _, _, h | .halt, _, _, _, _, _, _, h | .skip, _, _, _, _, _, _, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    exact AsmXOK.plain rfl
  | .seq x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    have p₁ := (asmX_seg x h₁).head (lits := l₁)
    have p₂ := (asmX_seg y h₂).head (lits := l₂)
    exact ⟨(p₁.weak (by lenω)).app (p₂.weak (by lenω)) rfl, by simp, Nat.le_refl _, by omega⟩
  | .guard m t, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, tt, td, tb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    have p₂ := (asmX_seg t h₂).head (lits := l₂)
    refine ⟨(((compileExpr_seg h₁).weak (by lenω)).app
      (SegOK.jmpIfFalse (b := b + ci.length) (by lenω) (by lenω)) rfl).app (p₂.weak (by lenω))
      (by lenω), by simp, Nat.le_refl _, by omega⟩
  | .cond t e, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    have p₁ := (asmX_seg t h₁).head (lits := l₁)
    have p₂ := (asmX_seg e h₂).head (lits := l₂)
    refine ⟨(((SegOK.jmpIfFalse (b := b) (by lenω) (by lenω)).app (p₁.weak (by lenω)) (by lenω)).app
      (SegOK.jmp (b := b + 1 + (withHead l₁ t tt td tb).length) (by lenω) (by lenω)) (by lenω)).app
      (p₂.weak (by lenω)) (by lenω), by simp, Nat.le_refl _, by omega⟩
  | .typeIs v ety t e, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    have p₁ := (asmX_seg t h₁).head (lits := l₁)
    have p₂ := (asmX_seg e h₂).head (lits := l₂)
    refine ⟨((((SegOK.plains (b := b) (l := [.loadVar v, .isType ety]) rfl).app
      (SegOK.jmpIfFalse (b := b + 2) (by lenω) (by lenω)) (by lenω)).app (p₁.weak (by lenω)) (by lenω)).app
      (SegOK.jmp (b := b + 3 + (withHead l₁ t tt td tb).length) (by lenω) (by lenω)) (by lenω)).app
      (p₂.weak (by lenω)) (by lenω), by simp, Nat.le_refl _, by omega⟩
  | .handle x hc, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, ht, hd, hb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    have p₁ := (asmX_seg x h₁).head (lits := l₁)
    have p₂ := (asmX_seg hc h₂).head (lits := l₂)
    refine ⟨?_, by simp, Nat.le_refl _, by omega⟩
    generalize withHead l₁ x xt xd xb = xi at p₁ p₂ ⊢
    generalize withHead l₂ hc ht hd hb = hi at p₂ ⊢
    have e₁ : [Instr.tryBeg (b + 1 + xi.length + 2)] ++ xi ++ [.tryEnd, .jmp (b + 1 + xi.length + 2 + hi.length)] ++ hi =
        .tryBeg (b + xi.length + 3) :: (xi ++ (.tryEnd :: ([.jmp (b + 1 + xi.length + 2 + hi.length)] ++ hi))) := by
      simp only [List.cons_append, List.nil_append, List.append_assoc]
      congr 2; omega
    rw [e₁]
    exact SegOK.try p₁ ((SegOK.jmp (by omega) (by lenω)).app (p₂.weak (by lenω)) (by lenω)) (by lenω)
  | .uidIn v us t e, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    have p₁ := (asmX_seg t h₁).head (lits := l₁)
    generalize withHead l₁ t tt td tb = ti at p₁ h
    by_cases hj : (headVar e == some v) = true
    · simp only [hj, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl, rfl⟩ := h
      obtain ⟨q₁, q₂, q₃, q₄⟩ := asmX_seg e h₂
      refine ⟨((p₁.weak (by lenω)).app (SegOK.jmp (b := b + ti.length) (by lenω) (by lenω)) rfl).app
        (q₁.weak (by lenω)) (by lenω), fun x hx => ?_, by lenω, by lenω⟩
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ⟨r, -, rfl⟩ | hx
      · simp only [List.length_append]; omega
      · have := q₂ x hx; lenω
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl, rfl⟩ := h
      have p₂ := (asmX_seg e h₂).head (lits := l₂)
      refine ⟨((p₁.weak (by lenω)).app (SegOK.jmp (b := b + ti.length) (by lenω) (by lenω)) rfl).app
        (p₂.weak (by lenω)) (by lenω), fun x hx => ?_, by lenω, by lenω⟩
      simp only [List.mem_map] at hx
      obtain ⟨r, -, rfl⟩ := hx
      simp only [List.length_append]; omega

theorem asm_seg (c : Code) {lits : Array Lit} {base : Nat} {lits' : Array Lit} {code : List Instr}
    (h : asm lits base c = .ok (lits', code)) : Fwd base code := by
  simp only [asm] at h
  obtain ⟨⟨l, tbl, d, body⟩, h₁, h⟩ := except_bind_ok_iff.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact (asmX_seg c h₁).head

theorem assemble_seg {c : Code} {nres : Nat} {cp : CompiledProg} (h : assemble nres c = .ok cp) :
    SegOK 0 cp.instrs.size cp.instrs.toList := by
  simp only [assemble] at h
  obtain ⟨⟨l, code⟩, h₁, h⟩ := except_bind_ok_iff.1 h
  simp only [Except.ok.injEq] at h
  subst h
  have := asm_seg c h₁
  simp only [Fwd, Nat.zero_add] at this
  simpa using this

/-! ### From the code to the run -/

/-- `Agree pc pc' a b`: `a` and `b` are the results of the same instruction at the positions `pc`
    and `pc'`: the same stack and one step further, or the same halt. -/
def Agree (pc pc' : Nat) (a b : StepResult) : Prop :=
  (∃ st, a = .next ⟨pc + 1, st⟩ ∧ b = .next ⟨pc' + 1, st⟩) ∨ ∃ o, a = .halt o ∧ b = .halt o

/-- A jump is not an instruction of the expression machine that falls through. -/
def isJump : Instr → Bool
  | .jmp _ | .jmpIfFalse _ | .jmpIfTrue _ | .jmpAct .. => true
  | _ => false

theorem agree_push (pc pc' : Nat) (st : List Value) (v : Value) :
    Agree pc pc' (push ⟨pc, st⟩ v) (push ⟨pc', st⟩ v) := .inl ⟨_, rfl, rfl⟩

theorem agree_pushLit (pc pc' : Nat) (st : List Value) (v : Option Value) :
    Agree pc pc' (pushLit ⟨pc, st⟩ v) (pushLit ⟨pc', st⟩ v) := by
  cases v with
  | none => exact .inr ⟨_, rfl, rfl⟩
  | some v => exact agree_push pc pc' st v

theorem agree_finish (pc pc' : Nat) (st rest : List Value) (r : Result Value) :
    Agree pc pc' (finish ⟨pc, st⟩ rest r) (finish ⟨pc', st⟩ rest r) := by
  cases r with
  | ok v => exact .inl ⟨_, rfl, rfl⟩
  | error e => cases e <;> exact .inr ⟨_, rfl, rfl⟩

theorem agree_unary (pc pc' : Nat) (st : List Value) (op : UnaryOp) :
    Agree pc pc' (unary ⟨pc, st⟩ op) (unary ⟨pc', st⟩ op) := by
  unfold unary
  cases st with
  | nil => exact .inr ⟨_, rfl, rfl⟩
  | cons v rest => exact agree_finish pc pc' _ rest _

theorem agree_binary (env : Env) (pc pc' : Nat) (st : List Value) (op : BinaryOp) :
    Agree pc pc' (binary env ⟨pc, st⟩ op) (binary env ⟨pc', st⟩ op) := by
  unfold binary
  match st with
  | v₂ :: v₁ :: rest => exact agree_finish pc pc' _ rest _
  | [_] => exact .inr ⟨_, rfl, rfl⟩
  | [] => exact .inr ⟨_, rfl, rfl⟩

/-- An instruction that is not a jump has the same effect at every position. -/
theorem exec1_agree (env : Env) (i : Instr) (hj : isJump i = false) (pc pc' : Nat)
    (st : List Value) : Agree pc pc' (exec1 env ⟨pc, st⟩ i) (exec1 env ⟨pc', st⟩ i) := by
  cases i with
  | jmp _ | jmpIfFalse _ | jmpIfTrue _ | jmpAct _ _ _ => simp [isJump] at hj
  | pushBool _ | pushInt _ | pushNum _ _ | loadVar _ => exact agree_push pc pc' st _
  | pushStr _ | pushUid _ | pushIp _ => exact agree_pushLit pc pc' st _
  | not | neg | isEmpty | isType _ | like _ => exact agree_unary pc pc' st _
  | eq | less | lessEq | add | sub | mul | mem | contains | containsAll | containsAny
  | hasTag | getTag => exact agree_binary env pc pc' st _
  | getAttr a h =>
    simp only [exec1]
    cases st with
    | nil => exact .inr ⟨_, rfl, rfl⟩
    | cons v rest => exact agree_finish pc pc' _ rest _
  | hasAttr a =>
    simp only [exec1]
    cases st with
    | nil => exact .inr ⟨_, rfl, rfl⟩
    | cons v rest => exact agree_finish pc pc' _ rest _
  | hasAttrs a as =>
    simp only [exec1]
    cases st with
    | nil => exact .inr ⟨_, rfl, rfl⟩
    | cons v rest => exact agree_finish pc pc' _ rest _
  | mkSet n =>
    simp only [exec1]
    cases popN n st with
    | none => exact .inr ⟨_, rfl, rfl⟩
    | some r => exact .inl ⟨_, rfl, rfl⟩
  | mkRecord ks =>
    simp only [exec1]
    cases popN ks.length st with
    | none => exact .inr ⟨_, rfl, rfl⟩
    | some r => exact .inl ⟨_, rfl, rfl⟩
  | ext op =>
    simp only [exec1]
    cases popN (extArity op) st with
    | none => exact .inr ⟨_, rfl, rfl⟩
    | some r => exact agree_finish pc pc' _ r.2 _
  | raise e => exact .inr ⟨_, rfl, rfl⟩
  | dup k =>
    simp only [exec1]
    cases st[k]? with
    | none => exact .inr ⟨_, rfl, rfl⟩
    | some v => exact agree_push pc pc' st v
  | nip =>
    simp only [exec1]
    match st with
    | v :: _ :: rest => exact .inl ⟨_, rfl, rfl⟩
    | [_] => exact .inr ⟨_, rfl, rfl⟩
    | [] => exact .inr ⟨_, rfl, rfl⟩
  | ret =>
    simp only [exec1]
    match st with
    | v :: _ => exact .inr ⟨_, rfl, rfl⟩
    | [] => exact .inr ⟨_, rfl, rfl⟩
  | setRes _ | setErr _ | tryBeg _ | tryEnd | pick _ | halt => exact .inr ⟨_, rfl, rfl⟩

/-- The handler `t` was installed by a `tryBeg t` at `p` whose region holds `q`. -/
def InTry (L : List Instr) (t q : Nat) : Prop :=
  ∃ p n, t = p + n + 3 ∧ L[p + n + 1]? = some .tryEnd ∧
    (∀ r i, p < r → r ≤ p + n + 1 → L[r]? = some i → ∀ x ∈ jumpTargets i, x ≤ p + n + 1) ∧
    p < q ∧ q ≤ p + n + 1

/-- The invariant of the run: an installed handler is the handler of a region that holds the
    program counter. -/
def HndOK (L : List Instr) (s : PState) : Prop := ∀ t h, s.hnd = some (t, h) → InTry L t s.pc

theorem fwd_next {L : List Instr} {s s' : PState} {i : Instr} (hok : HndOK L s)
    (hi : L[s.pc]? = some i) (hne : i ≠ .tryEnd) (hpc : s'.pc = s.pc + 1) (hh : s'.hnd = s.hnd) :
    s.pc < s'.pc ∧ HndOK L s' := by
  refine ⟨by omega, fun t h hs => ?_⟩
  obtain ⟨p, n, ht, he, hr, h1, h2⟩ := hok t h (hh ▸ hs)
  refine ⟨p, n, ht, he, hr, by omega, ?_⟩
  rw [hpc]
  by_contra hc
  have : s.pc = p + n + 1 := by omega
  rw [this, he] at hi
  exact hne (Option.some.inj hi).symm

theorem fwd_jump {L : List Instr} {s s' : PState} {i : Instr} {x : Nat}
    (hj : ∀ y ∈ jumpTargets i, s.pc < y) (hok : HndOK L s) (hi : L[s.pc]? = some i)
    (hx : x ∈ jumpTargets i) (hpc : s'.pc = x) (hh : s'.hnd = s.hnd) :
    s.pc < s'.pc ∧ HndOK L s' := by
  have hlt := hj x hx
  refine ⟨by omega, fun t h hs => ?_⟩
  obtain ⟨p, n, ht, he, hr, h1, h2⟩ := hok t h (hh ▸ hs)
  have := hr s.pc i h1 h2 hi x hx
  exact ⟨p, n, ht, he, hr, by omega, by omega⟩

theorem fwd_raise {L : List Instr} {s s' : PState} {e : Error} (hok : HndOK L s)
    (h : raise s e = .next s') : s.pc < s'.pc ∧ HndOK L s' := by
  unfold raise at h
  cases hh : s.hnd with
  | none => rw [hh] at h; cases h
  | some x =>
    obtain ⟨t, k⟩ := x
    rw [hh] at h
    simp only at h
    split at h
    · cases h
      obtain ⟨p, n, ht, -, -, h1, h2⟩ := hok t k hh
      exact ⟨by simp; omega, fun _ _ h => by simp at h⟩
    · cases h

theorem fwd_lift {L : List Instr} {s s' : PState} {i : Instr} {r : StepResult} (hok : HndOK L s)
    (hi : L[s.pc]? = some i) (hne : i ≠ .tryEnd)
    (hr : (∃ st, r = .next ⟨s.pc + 1, st⟩) ∨ ∃ o, r = .halt o) (h : lift s r = .next s') :
    s.pc < s'.pc ∧ HndOK L s' := by
  rcases hr with ⟨st, rfl⟩ | ⟨o, rfl⟩
  · simp only [lift, PStep.next.injEq] at h
    subst h
    exact fwd_next hok hi hne rfl rfl
  · cases o with
    | err e => exact fwd_raise hok h
    | ok _ | fault | outOfFuel => cases h

theorem fwd_plain {L : List Instr} {env : Env} {s s' : PState} {i : Instr} (hok : HndOK L s)
    (hi : L[s.pc]? = some i) (hne : i ≠ .tryEnd) (hj : isJump i = false)
    (h : lift s (exec1 env ⟨s.pc, s.stack⟩ i) = .next s') : s.pc < s'.pc ∧ HndOK L s' := by
  refine fwd_lift hok hi hne ?_ h
  rcases exec1_agree env i hj s.pc s.pc s.stack with ⟨st, ha, -⟩ | ⟨o, ha, -⟩
  · exact .inl ⟨st, ha⟩
  · exact .inr ⟨o, ha⟩

/-- One step from a state of the invariant, on a program whose code moves forward. -/
theorem step_fwd {c : CompiledProg} (hs : SegOK 0 c.instrs.size c.instrs.toList) {env : Env}
    (henv : env.prog = c.instrs) {s s' : PState} (hok : HndOK c.instrs.toList s)
    (h : pstep env s = .next s') : s.pc < s'.pc ∧ HndOK c.instrs.toList s' := by
  have hstep : pstep env s = match env.prog[s.pc]? with
      | some i => pstepI env s i | none => .halt .fault := rfl
  rw [hstep, henv] at h
  cases hi : c.instrs[s.pc]? with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    simp only at h
    have hL : c.instrs.toList[s.pc]? = some i := by simpa using hi
    have hj : ∀ y ∈ jumpTargets i, s.pc < y := fun y hy => by
      have := (hs.fwd s.pc i hL y hy).1; omega
    cases i
    case jmp t =>
      simp only [pstepI, exec1, lift, PStep.next.injEq] at h
      subst h
      exact fwd_jump hj hok hL (by simp [jumpTargets]) rfl rfl
    case jmpIfFalse t | jmpIfTrue t =>
      simp only [pstepI, exec1, jumpIf] at h
      split at h
      · simp only [lift, PStep.next.injEq] at h
        subst h
        split
        · exact fwd_jump hj hok hL (by simp [jumpTargets]) rfl rfl
        · exact fwd_next hok hL (by simp) rfl rfl
      · cases h
    case jmpAct v tbl d =>
      simp only [pstepI, exec1] at h
      split at h
      · split at h
        · rename_i t ht
          simp only [lift, PStep.next.injEq] at h
          subst h
          refine fwd_jump hj hok hL (x := t) ?_ rfl rfl
          rcases actTarget_mem ht with rfl | hm
          · simp [jumpTargets]
          · simp only [jumpTargets, List.mem_cons]; exact .inr hm
        · cases h
      · cases h
    case setRes k =>
      simp only [pstepI] at h
      split at h
      · split at h
        · cases h; exact fwd_next hok hL (by simp) rfl rfl
        · cases h
      · cases h
    case setErr k =>
      simp only [pstepI] at h
      split at h
      · cases h; exact fwd_next hok hL (by simp) rfl rfl
      · cases h
    case tryBeg t =>
      simp only [pstepI] at h
      split at h
      · cases h
        refine ⟨by simp, fun t' k hh => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hh
        obtain ⟨rfl, -⟩ := hh
        obtain ⟨n, ht, he, hr⟩ := hs.try_ s.pc t hL
        exact ⟨s.pc, n, by omega, he, fun r i h1 h2 hi x hx => by have := hr r i h1 h2 hi x hx; omega,
          by simp, by simp only []; omega⟩
      · cases h
    case tryEnd =>
      simp only [pstepI, PStep.next.injEq] at h
      subst h
      exact ⟨by simp, fun _ _ h => by simp at h⟩
    case pick d =>
      simp only [pstepI] at h
      split at h
      · cases h; exact fwd_next hok hL (by simp) rfl rfl
      · cases h
    case halt => simp [pstepI] at h
    all_goals
      rw [pstepI_core rfl] at h
      exact fwd_plain hok hL (by simp) rfl h

/-- A program whose code moves forward (`SegOK`) moves forward when it runs. -/
theorem fwd_of_seg {c : CompiledProg} (hs : SegOK 0 c.instrs.size c.instrs.toList) : FwdProg c :=
  ⟨HndOK c.instrs.toList, fun _ _ h => by simp [PState.init] at h,
    fun _ _ _ _ hok h => step_fwd hs rfl hok h⟩

/-- The assembled program moves forward. -/
theorem assemble_forward {c : Code} {nres : Nat} {cp : CompiledProg} (h : assemble nres c = .ok cp) :
    FwdProg cp :=
  fwd_of_seg (assemble_seg h)

end Cedarc.IR
